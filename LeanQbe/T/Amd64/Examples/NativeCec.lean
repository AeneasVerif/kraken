/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.CecCert
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCec.Meta
public import LeanQbe.T.Amd64.Examples.NativeCec.Lit
public import LeanQbe.T.Amd64.Examples.NativeCec.Check0
public import LeanQbe.T.Amd64.Examples.NativeCec.Check1
public import LeanQbe.T.Amd64.Examples.NativeCec.Check2
public import LeanQbe.T.Amd64.Examples.NativeCec.Check3
public import LeanQbe.T.Amd64.Examples.NativeCec.Check4
public import LeanQbe.T.Amd64.Examples.NativeCec.Check5
public import LeanQbe.T.Amd64.Examples.NativeCec.Check6
public import LeanQbe.T.Amd64.Examples.NativeCec.Check7
public import LeanQbe.T.Amd64.Examples.NativeCec.Check8
public import LeanQbe.T.Amd64.Examples.NativeCec.Check9
public import LeanQbe.T.Amd64.Examples.NativeCec.Check10
public import LeanQbe.T.Amd64.Examples.NativeCec.Check11
public import LeanQbe.T.Amd64.Examples.NativeCec.Check12
public import LeanQbe.T.Amd64.Examples.NativeCec.Check13
public import LeanQbe.T.Amd64.Examples.NativeCec.Check14
public import LeanQbe.T.Amd64.Examples.NativeCec.Check15
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Lit
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check0
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check1
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check2
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check3
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check4
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check5
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check6
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check7
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check8
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check9
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check10
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check11
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check12
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check13
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check14
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check15

/-!
# Closed x86-64 Realization of Combinational CEC (`LeanQbe.T.Amd64.Examples.NativeCec`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `cecImg`: kernel-validated `Nat`-literal image of `Cec.Build.Amd64.Linked.cecCert.code`
  (`523` functions, assembled from `16` sharded `ImageCheck` slices).
- `cecRealX64 : Realization byteSem cecUnit`: closed host-free realization for
  `["cec_check_bytes"]`, checked for `abiClean` (`DF`/`MXCSR`/raw-data cleanliness).
- Closed operational `ByteSteps` (`byteSem`) `Returns` and `NativeProc.Returns` witnesses for
  accept (`20#64` on `nvProbBs`) and counterexample (`10#64` on `nvBadProbBs` + `nvCexHintsBs`),
  plus `consistent` and `exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open Std Std.ExtHashMap
open Kraken
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.LinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Amd64
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.CecCert

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image cecImg := Linked.cecCert.code
  from
       [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15
       , ds16, ds17, ds18, ds19, ds20, ds21, ds22, ds23, ds24, ds25, ds26, ds27, ds28, ds29
       , ds30, ds31, ds32, ds33, ds34, ds35, ds36, ds37, ds38, ds39, ds40, ds41, ds42, ds43
       , ds44, ds45, ds46, ds47, ds48, ds49, ds50, ds51, ds52, ds53 ]
  with
       [ chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13
       , chk14, chk15, chk16, chk17, chk18, chk19, chk20, chk21, chk22, chk23, chk24, chk25
       , chk26, chk27, chk28, chk29, chk30, chk31, chk32, chk33, chk34, chk35, chk36, chk37
       , chk38, chk39, chk40, chk41, chk42, chk43, chk44, chk45, chk46, chk47, chk48, chk49
       , chk50, chk51, chk52, chk53 ]
  using cecMeta
  (sorted := cecMetaSorted)
  proof cecCode_eq_flatten

public theorem cec_abiClean : abiClean Linked.cecCert.code = true := by
  rw [cecCode_eq_flatten]
  refine abiClean_flatten fun ds hds => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact abiClean_ds0
  · exact abiClean_ds1
  · exact abiClean_ds2
  · exact abiClean_ds3
  · exact abiClean_ds4
  · exact abiClean_ds5
  · exact abiClean_ds6
  · exact abiClean_ds7
  · exact abiClean_ds8
  · exact abiClean_ds9
  · exact abiClean_ds10
  · exact abiClean_ds11
  · exact abiClean_ds12
  · exact abiClean_ds13
  · exact abiClean_ds14
  · exact abiClean_ds15
  · exact abiClean_ds16
  · exact abiClean_ds17
  · exact abiClean_ds18
  · exact abiClean_ds19
  · exact abiClean_ds20
  · exact abiClean_ds21
  · exact abiClean_ds22
  · exact abiClean_ds23
  · exact abiClean_ds24
  · exact abiClean_ds25
  · exact abiClean_ds26
  · exact abiClean_ds27
  · exact abiClean_ds28
  · exact abiClean_ds29
  · exact abiClean_ds30
  · exact abiClean_ds31
  · exact abiClean_ds32
  · exact abiClean_ds33
  · exact abiClean_ds34
  · exact abiClean_ds35
  · exact abiClean_ds36
  · exact abiClean_ds37
  · exact abiClean_ds38
  · exact abiClean_ds39
  · exact abiClean_ds40
  · exact abiClean_ds41
  · exact abiClean_ds42
  · exact abiClean_ds43
  · exact abiClean_ds44
  · exact abiClean_ds45
  · exact abiClean_ds46
  · exact abiClean_ds47
  · exact abiClean_ds48
  · exact abiClean_ds49
  · exact abiClean_ds50
  · exact abiClean_ds51
  · exact abiClean_ds52
  · exact abiClean_ds53

public theorem cec_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + cecImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (cecImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg Linked.cecCert.code = true
  rw [cecCode_eq_flatten]
  refine noBareRelLabelProg_flatten fun ds hds => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noBareRel_ds0
  · exact noBareRel_ds1
  · exact noBareRel_ds2
  · exact noBareRel_ds3
  · exact noBareRel_ds4
  · exact noBareRel_ds5
  · exact noBareRel_ds6
  · exact noBareRel_ds7
  · exact noBareRel_ds8
  · exact noBareRel_ds9
  · exact noBareRel_ds10
  · exact noBareRel_ds11
  · exact noBareRel_ds12
  · exact noBareRel_ds13
  · exact noBareRel_ds14
  · exact noBareRel_ds15
  · exact noBareRel_ds16
  · exact noBareRel_ds17
  · exact noBareRel_ds18
  · exact noBareRel_ds19
  · exact noBareRel_ds20
  · exact noBareRel_ds21
  · exact noBareRel_ds22
  · exact noBareRel_ds23
  · exact noBareRel_ds24
  · exact noBareRel_ds25
  · exact noBareRel_ds26
  · exact noBareRel_ds27
  · exact noBareRel_ds28
  · exact noBareRel_ds29
  · exact noBareRel_ds30
  · exact noBareRel_ds31
  · exact noBareRel_ds32
  · exact noBareRel_ds33
  · exact noBareRel_ds34
  · exact noBareRel_ds35
  · exact noBareRel_ds36
  · exact noBareRel_ds37
  · exact noBareRel_ds38
  · exact noBareRel_ds39
  · exact noBareRel_ds40
  · exact noBareRel_ds41
  · exact noBareRel_ds42
  · exact noBareRel_ds43
  · exact noBareRel_ds44
  · exact noBareRel_ds45
  · exact noBareRel_ds46
  · exact noBareRel_ds47
  · exact noBareRel_ds48
  · exact noBareRel_ds49
  · exact noBareRel_ds50
  · exact noBareRel_ds51
  · exact noBareRel_ds52
  · exact noBareRel_ds53

public theorem cecImg_ok : ImageOk cecImg ["cec_check_bytes"] :=
  ImageOk.of_checkValidNat cecImg.valid

/-- Closed host-free x86-64 realization of `cecUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def cecRealX64 :
    Realization byteSem cecUnit :=
  realizeLinked cecUnit Linked.cecCert (by decide)
    cecImg ["cec_check_bytes"] cecImg_ok
    cecImg.hostOf cecImg.loaded cec_abiClean cec_noBareRelLabel

/-- Host-pinned x86-64 `CodeImage.Spec` for `cec_check_bytes`. -/
public theorem cecX64_pinned_spec (workCap : Nat := cecWorkCapDefault) :
    cecImg.Spec (pinnedSem cecImg.hostOf) (cecDom workCap) "cec_check_bytes"
      (cecAbi workCap) cecPost :=
  spec_of_linkedCert cecUnit Linked.cecCert (by decide)
    cecImg_ok cecImg.loaded List.mem_cons_self (cec_callSpec workCap)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `cec_check_bytes`. -/
public theorem cecX64_spec (workCap : Nat := cecWorkCapDefault) :
    cecImg.Spec byteSem (cecDom workCap) "cec_check_bytes"
      (cecAbi workCap) cecPost :=
  cecRealX64.lift List.mem_cons_self (cec_callSpec workCap)

/-- Consistency: no contract of `cec_check_bytes` is vacuous on admitted inputs. -/
public theorem cecX64_consistent (workCap : Nat := cecWorkCapDefault) {ins : NativeInputs}
    (hdom : cecDom workCap ins = true) :
    ¬ QbeCallSpec cecUnit "cec_check_bytes" (cecAbi workCap) (cecDom workCap)
        (fun _ _ => False) :=
  cecRealX64.consistent (P := cecProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free x86-64 `byteSem` run satisfying `cecPost`. -/
public theorem cecX64_exists_returns (workCap : Nat := cecWorkCapDefault) {ins : NativeInputs}
    (hdom : cecDom workCap ins = true) :
    ∃ obs, cecImg.Returns byteSem "cec_check_bytes" (cecAbi workCap) ins obs ∧
      (cecProc workCap).Returns ins obs ∧ cecPost ins obs :=
  cecRealX64.exists_returns (P := cecProc workCap) List.mem_cons_self hdom

/-! ## Concrete Accept (`20#64`) & Counterexample (`10#64`) `byteSem` `Returns` Witnesses -/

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

private theorem cecImg_hfit0 :
    (0x400000 : Int64).toUInt64.toNat + cecImg.text.size < 2 ^ 64 := by
  have hsz : cecImg.text.size < 2 ^ 63 := cecImg_ok.size_lt
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsz _) (by decide)

private theorem cecImg_hosts :
    HostsImage cecImg Linked.cecCert.code cecImg.hostOf :=
  cecImg.loaded

private theorem cecImg_hc :
    Linked.cecCert.code.IsInfixAt (cecImg.hostOf 0x400000).prog 0 :=
  (cecImg_hosts 0x400000 cecImg_hfit0).1

private theorem cecImg_hload :
    X64V2CodeLoaded XedKrakenDecodeRel cecImg 0x400000 (cecImg.hostOf 0x400000) :=
  (cecImg_hosts 0x400000 cecImg_hfit0).2

private def acceptInBufs : List (BitVec 64 × List UInt8) :=
  [(nvProbPtr, nvProbBs), (nvHintsPtr, [])]

private def acceptScrBufs : List (BitVec 64 × List UInt8) :=
  [(nvWorkPtr, nvWorkBs)]

private noncomputable def acceptState0 : MachineData :=
  { regs := { rdi := 0x1280, rsi := 28, rdx := 0x129C, rcx := 0,
              r8 := 0x1000, r9 := 0x280, rsp := 0x20008 },
    dmem := nvMem.union (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) }

private theorem acceptBufs_arenaMem :
    (arenaMem acceptInBufs ⋆ arenaMem acceptScrBufs) nvMem := by
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvProbBs.length = 28 := rfl
  have hsep := Mem.At_append_sep nvWorkBs nvProbBs nvWorkPtr (by rw [hl_w, hl_p]; decide)
  have hadr : nvWorkPtr + BitVec.ofNat 64 nvWorkBs.length = nvProbPtr := by
    rw [hl_w]; rfl
  have hself : Eq (nvSlabBytes.At nvWorkPtr) nvMem := rfl
  rw [show nvSlabBytes = nvWorkBs ++ nvProbBs from rfl, hsep, hadr] at hself
  dsimp only [acceptInBufs, acceptScrBufs, arenaMem]
  rw [← eq_nil_At nvHintsPtr, sep_emp, sep_emp, sep_emp]
  exact sep_cast hself (sep_comm _ _)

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

private theorem accept_disj :
    nvMem.inter (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) = ∅ :=
  mem_At_inter_empty nvSlabBytes
    ((stackZeros maxNativeStack ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) ++ [])
    nvWorkPtr (sp0Ptr - BitVec.ofNat 64 maxNativeStack)
    (by
      have hlen : nvSlabBytes.length = 668 := by
        rw [nvSlabBytes, List.length_append, nvWorkBs, List.length_replicate]; rfl
      change nvWorkPtr.toNat + nvSlabBytes.length ≤
        (sp0Ptr - BitVec.ofNat 64 maxNativeStack).toNat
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
  refine ⟨nvMem, x64InitMemAt sp0Ptr maxNativeStack 0x1234 [],
    rfl, accept_disj, acceptBufs_arenaMem, ?_⟩
  rw [sep_emp]; exact x64InitMemAt_entryFrame acceptState0 rfl

private theorem nvAccept_conforming :
    ∃ R, X64ConformingCall cecImg 0x400000 (cecAbi cecWorkCapSmoke) #[nvProbBs, []]
      acceptInBufs acceptScrBufs acceptState0 0x1234 maxNativeStack R := by
  refine ⟨emp,
    { matches_inputs := ⟨rfl, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => rfl⟩
      matches_scratch := ⟨rfl, fun j hj => by match j, hj with | 0, _ => rfl⟩
      no_wrap_in := by
        intro b hb; simp only [acceptInBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> decide
      no_wrap_scr := by
        intro b hb; simp only [acceptScrBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl
        rw [nvWorkBs, List.length_replicate]
        decide
      abi_wf := by
        simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, cecAbi, NativeAbi.ofArgs]
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, hi, h6 with
        | 0, _, _ => rfl
        | 1, _, _ => rfl
        | 2, _, _ => rfl
        | 3, _, _ => rfl
        | 4, _, _ => rfl
        | 5, _, _ =>
          change acceptState0.regs.get64 .r9 = BitVec.ofNat 64 nvWorkBs.length
          rw [nvWorkBs, List.length_replicate]; rfl
      stack_pre := by decide
      mem_sep := accept_dmem_max }⟩

private theorem nvAccept_hev (off : Nat) (hent : cecImg.entry? "cec_check_bytes" = some off) :
    letI := cecImg.hostOf 0x400000
    Eventually (step1 (@Host.exe (cecImg.hostOf 0x400000)))
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = cecAccept64 ∧
        ArenaReadsOuts st.data.dmem acceptScrBufs (cecAbi cecWorkCapSmoke).outs #[])
      ⟨acceptState0, (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := cecImg_hload.entry_label_eq hent
  let h := cecImg.hostOf 0x400000
  have hboundLe : Linked.cecCert.bound "cec_check_bytes" ≤ maxNativeStack :=
    Nat.le_trans cec_x64_bound_le (by decide)
  obtain ⟨Plo, hShrink⟩ := x64Machine.shrink_entryFrame acceptState0 0x1234
    (Linked.cecCert.bound "cec_check_bytes") maxNativeStack hboundLe (by decide)
    (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) (x64InitMemAt_entryFrame acceptState0 rfl)
  have hmem : (acceptState0.dmem =⋆ Eq nvMem ⋆
      x64BenchAbi.entryFrame acceptState0 0x1234
        (Linked.cecCert.bound "cec_check_bytes") ⋆ Plo) := by
    rw [sep_assoc, sep_iff]
    refine ⟨nvMem, x64InitMemAt sp0Ptr maxNativeStack 0x1234 [],
      rfl, accept_disj, rfl, ?_⟩
    exact sep_cast hShrink (sep_comm _ _)
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, _, _, hrax, _⟩ =>
      ⟨hpc, hrax, ArenaReadsOuts.empty⟩)
    (cec_check_bytes_nv_accept_of_host x64BenchAbi Linked.cecCert cec_x64_legalSigAll
      h 0 cecImg_hc cecImg_hload.labels_unique acceptState0 0x1234 Plo
      rfl rfl rfl rfl rfl rfl (by decide) hmem)

private theorem nvAccept_pinned :
    cecImg.Returns (pinnedSem cecImg.hostOf) "cec_check_bytes"
      (cecAbi cecWorkCapSmoke) #[nvProbBs, []] { rc := cecAccept64 } := by
  obtain ⟨off, hent, hoff⟩ := cecImg_ok.entry_ok "cec_check_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvAccept_conforming
  exact x64V2_returns_of_eventually (hostOf := cecImg.hostOf) 0x400000 cecImg_hfit0
    cecImg_hload off hent hoff acceptInBufs acceptScrBufs acceptState0 0x1234 R hconf
    (nvAccept_hev off hent)

/-- Closed host-free x86-64 operational `ByteSteps` `Returns` witness for accepting `CEC2` miter
(`nvProbBs`, `rax = 20#64`). -/
public theorem cecX64_returns_accept :
    cecImg.Returns byteSem "cec_check_bytes" (cecAbi cecWorkCapSmoke)
      #[nvProbBs, []] { rc := cecAccept64 } :=
  returns_byteSem_of_pinned (cecX64_pinned_spec cecWorkCapSmoke)
    cecImg_ok.size_lt cecDom_nvAccept cec_noBareRelLabel nvAccept_pinned

private def cexInBufs : List (BitVec 64 × List UInt8) :=
  [(nvProbPtr, nvBadProbBs), (nvHintsPtr, nvCexHintsBs)]

private def cexScrBufs : List (BitVec 64 × List UInt8) :=
  [(nvWorkPtr, nvWorkBs)]

private noncomputable def cexState0 : MachineData :=
  { regs := { rdi := 0x1280, rsi := 28, rdx := 0x129C, rcx := 24,
              r8 := 0x1000, r9 := 0x280, rsp := 0x20008 },
    dmem := nvCexMem.union (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) }

private theorem cexBufs_arenaMem :
    (arenaMem cexInBufs ⋆ arenaMem cexScrBufs) nvCexMem := by
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvBadProbBs.length = 28 := rfl
  have hl_h : nvCexHintsBs.length = 24 := rfl
  have hl_wp : (nvWorkBs ++ nvBadProbBs).length = 668 := by rw [List.length_append, hl_w, hl_p]
  have hsep1 := Mem.At_append_sep (nvWorkBs ++ nvBadProbBs) nvCexHintsBs nvWorkPtr
    (by rw [hl_wp, hl_h]; decide)
  have hsep2 := Mem.At_append_sep nvWorkBs nvBadProbBs nvWorkPtr (by rw [hl_w, hl_p]; decide)
  have hadr1 : nvWorkPtr + BitVec.ofNat 64 (nvWorkBs ++ nvBadProbBs).length = nvHintsPtr := by
    rw [hl_wp]; rfl
  have hadr2 : nvWorkPtr + BitVec.ofNat 64 nvWorkBs.length = nvProbPtr := by
    rw [hl_w]; rfl
  have hself : Eq (nvCexSlabBytes.At nvWorkPtr) nvCexMem := rfl
  rw [show nvCexSlabBytes = (nvWorkBs ++ nvBadProbBs) ++ nvCexHintsBs from rfl,
    hsep1, hadr1, hsep2, hadr2] at hself
  dsimp only [cexInBufs, cexScrBufs, arenaMem]
  rw [sep_emp, sep_emp]
  exact sep_cast hself (by ac_rfl)

private theorem cex_disj :
    nvCexMem.inter (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) = ∅ :=
  mem_At_inter_empty nvCexSlabBytes
    ((stackZeros maxNativeStack ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) ++ [])
    nvWorkPtr (sp0Ptr - BitVec.ofNat 64 maxNativeStack)
    (by
      have hlen : nvCexSlabBytes.length = 692 := by
        rw [nvCexSlabBytes, List.length_append, List.length_append, nvWorkBs,
          List.length_replicate]
        rfl
      change nvWorkPtr.toNat + nvCexSlabBytes.length ≤
        (sp0Ptr - BitVec.ofNat 64 maxNativeStack).toNat
      have hsp : (sp0Ptr - BitVec.ofNat 64 maxNativeStack).toNat = 0x18008 := by
        unfold sp0Ptr maxNativeStack; decide
      have hwk : nvWorkPtr.toNat = 0x1000 := rfl
      omega)
    (by
      rw [List.length_append, List.length_append, stackZeros_length, Int.toBytes_length,
        List.length_nil]
      unfold sp0Ptr maxNativeStack; decide)

private theorem cex_dmem_max :
    (cexState0.dmem =⋆
      (arenaMem cexInBufs ⋆ arenaMem cexScrBufs) ⋆
      x64BenchAbi.entryFrame cexState0 0x1234 maxNativeStack ⋆ emp) := by
  rw [sep_assoc, sep_iff]
  refine ⟨nvCexMem, x64InitMemAt sp0Ptr maxNativeStack 0x1234 [],
    rfl, cex_disj, cexBufs_arenaMem, ?_⟩
  rw [sep_emp]; exact x64InitMemAt_entryFrame cexState0 rfl

private theorem nvCex_conforming :
    ∃ R, X64ConformingCall cecImg 0x400000 (cecAbi cecWorkCapSmoke) #[nvBadProbBs, nvCexHintsBs]
      cexInBufs cexScrBufs cexState0 0x1234 maxNativeStack R := by
  refine ⟨emp,
    { matches_inputs := ⟨rfl, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => rfl⟩
      matches_scratch := ⟨rfl, fun j hj => by match j, hj with | 0, _ => rfl⟩
      no_wrap_in := by
        intro b hb; simp only [cexInBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> decide
      no_wrap_scr := by
        intro b hb; simp only [cexScrBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl
        rw [nvWorkBs, List.length_replicate]
        decide
      abi_wf := by
        simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, cecAbi, NativeAbi.ofArgs]
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, hi, h6 with
        | 0, _, _ => rfl
        | 1, _, _ => rfl
        | 2, _, _ => rfl
        | 3, _, _ => rfl
        | 4, _, _ => rfl
        | 5, _, _ =>
          change cexState0.regs.get64 .r9 = BitVec.ofNat 64 nvWorkBs.length
          rw [nvWorkBs, List.length_replicate]; rfl
      stack_pre := by decide
      mem_sep := cex_dmem_max }⟩

private theorem nvCex_hev (off : Nat) (hent : cecImg.entry? "cec_check_bytes" = some off) :
    letI := cecImg.hostOf 0x400000
    Eventually (step1 (@Host.exe (cecImg.hostOf 0x400000)))
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = cecSat64 ∧
        ArenaReadsOuts st.data.dmem cexScrBufs (cecAbi cecWorkCapSmoke).outs #[])
      ⟨cexState0, (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := cecImg_hload.entry_label_eq hent
  let h := cecImg.hostOf 0x400000
  have hboundLe : Linked.cecCert.bound "cec_check_bytes" ≤ maxNativeStack :=
    Nat.le_trans cec_x64_bound_le (by decide)
  obtain ⟨Plo, hShrink⟩ := x64Machine.shrink_entryFrame cexState0 0x1234
    (Linked.cecCert.bound "cec_check_bytes") maxNativeStack hboundLe (by decide)
    (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) (x64InitMemAt_entryFrame cexState0 rfl)
  have hmem : (cexState0.dmem =⋆ Eq nvCexMem ⋆
      x64BenchAbi.entryFrame cexState0 0x1234
        (Linked.cecCert.bound "cec_check_bytes") ⋆ Plo) := by
    rw [sep_assoc, sep_iff]
    refine ⟨nvCexMem, x64InitMemAt sp0Ptr maxNativeStack 0x1234 [],
      rfl, cex_disj, rfl, ?_⟩
    exact sep_cast hShrink (sep_comm _ _)
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, _, _, hrax, _⟩ =>
      ⟨hpc, hrax, ArenaReadsOuts.empty⟩)
    (cec_check_bytes_nv_cex_of_host x64BenchAbi Linked.cecCert cec_x64_legalSigAll
      h 0 cecImg_hc cecImg_hload.labels_unique cexState0 0x1234 Plo
      rfl rfl rfl rfl rfl rfl (by decide) hmem)

private theorem nvCex_pinned :
    cecImg.Returns (pinnedSem cecImg.hostOf) "cec_check_bytes"
      (cecAbi cecWorkCapSmoke) #[nvBadProbBs, nvCexHintsBs] { rc := cecSat64 } := by
  obtain ⟨off, hent, hoff⟩ := cecImg_ok.entry_ok "cec_check_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvCex_conforming
  exact x64V2_returns_of_eventually (hostOf := cecImg.hostOf) 0x400000 cecImg_hfit0
    cecImg_hload off hent hoff cexInBufs cexScrBufs cexState0 0x1234 R hconf
    (nvCex_hev off hent)

/-- Closed host-free x86-64 operational `ByteSteps` `Returns` witness for counterexample `CEC2`
miter (`nvBadProbBs` + `nvCexHintsBs`, `rax = 10#64`). -/
public theorem cecX64_returns_cex :
    cecImg.Returns byteSem "cec_check_bytes" (cecAbi cecWorkCapSmoke)
      #[nvBadProbBs, nvCexHintsBs] { rc := cecSat64 } :=
  returns_byteSem_of_pinned (cecX64_pinned_spec cecWorkCapSmoke)
    cecImg_ok.size_lt cecDom_nvCex cec_noBareRelLabel nvCex_pinned

/-- Closed arch-free `NativeProc.Returns` witness for accept (`20#64`) lifted from x86-64. -/
public theorem cecProc_x64_returns_accept :
    (cecProc cecWorkCapSmoke).Returns #[nvProbBs, []] { rc := cecAccept64 } :=
  cecRealX64.returns (P := cecProc cecWorkCapSmoke) List.mem_cons_self
    cecDom_nvAccept cecX64_returns_accept

/-- Closed arch-free `NativeProc.Returns` witness for CEX (`10#64`) lifted from x86-64. -/
public theorem cecProc_x64_returns_cex :
    (cecProc cecWorkCapSmoke).Returns #[nvBadProbBs, nvCexHintsBs] { rc := cecSat64 } :=
  cecRealX64.returns (P := cecProc cecWorkCapSmoke) List.mem_cons_self
    cecDom_nvCex cecX64_returns_cex

end LeanQbe.T.Amd64.Examples.NativeCec
