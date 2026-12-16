/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.Cec.Build.Arm64.Linked
public import LeanQbe.T.Examples.Cec.Proofs.FullNv
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Arm64.BenchAbi
import LeanQbe.T.Examples.Cec.LinkedPlanBridge
import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
import LeanQbe.T.Arm64.Examples.NativeCec.Meta
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.Arm64.Examples.NativeCec.Check0
import LeanQbe.T.Arm64.Examples.NativeCec.Check1
import LeanQbe.T.Arm64.Examples.NativeCec.Check2
import LeanQbe.T.Arm64.Examples.NativeCec.Check3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit
meta import LeanQbe.T.Arm64.Examples.NativeCec.Check0
meta import LeanQbe.T.Arm64.Examples.NativeCec.Check1
meta import LeanQbe.T.Arm64.Examples.NativeCec.Check2
meta import LeanQbe.T.Arm64.Examples.NativeCec.Check3

/-!
# Closed AArch64 Realization of Combinational CEC (`LeanQbe.T.Arm64.Examples.NativeCec`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `cecImg`: kernel-validated `ImageLit` of `Cec.Build.Arm64.Linked.cecCert.code`
  (`520` functions, assembled from coalesced `ImageCheck` shards over `54` slices).
- `cecRealArm64 : Realization byteSem cecUnit`: closed host-free realization for
  `["cec_check_bytes"]`, checked for `abiClean` (`x18`/`d8–d15`/raw-data cleanliness).
- Closed operational `ByteSteps` (`byteSem`) `Returns` and `NativeProc.Returns` witnesses for
  accept (`20#64` on `nvProbBs`) and counterexample (`10#64` on `nvBadProbBs` + `nvCexHintsBs`),
  plus `consistent` and `exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.LinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Arm64
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_chain_image cecImg := Linked.cecCert.code
  from
       [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15
       , ds16, ds17, ds18, ds19, ds20, ds21, ds22, ds23, ds24, ds25, ds26, ds27, ds28, ds29
       , ds30, ds31, ds32, ds33, ds34, ds35, ds36, ds37, ds38, ds39, ds40, ds41, ds42, ds43
       , ds44, ds45, ds46, ds47, ds48, ds49, ds50, ds51, ds52, ds53 ]
  with
       [ wk0, wk1, wk2, wk3, wk4, wk5, wk6, wk7, wk8, wk9, wk10, wk11, wk12, wk13, wk14, wk15
       , wk16, wk17, wk18, wk19, wk20, wk21, wk22, wk23, wk24, wk25, wk26, wk27, wk28, wk29
       , wk30, wk31, wk32, wk33, wk34, wk35, wk36, wk37, wk38, wk39, wk40, wk41, wk42, wk43
       , wk44, wk45, wk46, wk47, wk48, wk49, wk50, wk51, wk52, wk53 ]
  unique cecCode_unique
  proof cecCode_eq_flatten

private theorem clean4 {p : _root_.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 d2 d3 : _root_.Program}
    {rest : List _root_.Program} (h0 : p d0 = true) (h1 : p d1 = true)
    (h2 : p d2 = true) (h3 : p d3 = true) (hr : p rest.flatten = true) :
    p (d0 :: d1 :: d2 :: d3 :: rest).flatten = true := by
  simp only [List.flatten_cons, happ, h0, h1, h2, h3, hr]; rfl

private theorem clean2 {p : _root_.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 : _root_.Program}
    (hnil : p [] = true) (h0 : p d0 = true) (h1 : p d1 = true) :
    p [d0, d1].flatten = true := by
  simp only [List.flatten_cons, List.flatten_nil, happ, h0, h1, hnil]; rfl

public theorem cec_abiClean : abiClean Linked.cecCert.code = true := by
  rw [cecCode_eq_flatten]
  exact clean4 abiClean_append abiClean_ds0 abiClean_ds1 abiClean_ds2 abiClean_ds3
    (clean4 abiClean_append abiClean_ds4 abiClean_ds5 abiClean_ds6 abiClean_ds7
    (clean4 abiClean_append abiClean_ds8 abiClean_ds9 abiClean_ds10 abiClean_ds11
    (clean4 abiClean_append abiClean_ds12 abiClean_ds13 abiClean_ds14 abiClean_ds15
    (clean4 abiClean_append abiClean_ds16 abiClean_ds17 abiClean_ds18 abiClean_ds19
    (clean4 abiClean_append abiClean_ds20 abiClean_ds21 abiClean_ds22 abiClean_ds23
    (clean4 abiClean_append abiClean_ds24 abiClean_ds25 abiClean_ds26 abiClean_ds27
    (clean4 abiClean_append abiClean_ds28 abiClean_ds29 abiClean_ds30 abiClean_ds31
    (clean4 abiClean_append abiClean_ds32 abiClean_ds33 abiClean_ds34 abiClean_ds35
    (clean4 abiClean_append abiClean_ds36 abiClean_ds37 abiClean_ds38 abiClean_ds39
    (clean4 abiClean_append abiClean_ds40 abiClean_ds41 abiClean_ds42 abiClean_ds43
    (clean4 abiClean_append abiClean_ds44 abiClean_ds45 abiClean_ds46 abiClean_ds47
    (clean4 abiClean_append abiClean_ds48 abiClean_ds49 abiClean_ds50 abiClean_ds51
    (clean2 abiClean_append abiClean_nil abiClean_ds52 abiClean_ds53)))))))))))))

public theorem cec_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + cecImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf cecImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog, noLitAddrProg_append, cecCode_eq_flatten]
  simp only [Bool.and_eq_true]
  refine ⟨?_, noLitAddrProg_poolTail cecImg⟩
  exact clean4 noLitAddrProg_append noLitAddr_ds0 noLitAddr_ds1 noLitAddr_ds2 noLitAddr_ds3
    (clean4 noLitAddrProg_append noLitAddr_ds4 noLitAddr_ds5 noLitAddr_ds6 noLitAddr_ds7
    (clean4 noLitAddrProg_append noLitAddr_ds8 noLitAddr_ds9 noLitAddr_ds10 noLitAddr_ds11
    (clean4 noLitAddrProg_append noLitAddr_ds12 noLitAddr_ds13 noLitAddr_ds14 noLitAddr_ds15
    (clean4 noLitAddrProg_append noLitAddr_ds16 noLitAddr_ds17 noLitAddr_ds18 noLitAddr_ds19
    (clean4 noLitAddrProg_append noLitAddr_ds20 noLitAddr_ds21 noLitAddr_ds22 noLitAddr_ds23
    (clean4 noLitAddrProg_append noLitAddr_ds24 noLitAddr_ds25 noLitAddr_ds26 noLitAddr_ds27
    (clean4 noLitAddrProg_append noLitAddr_ds28 noLitAddr_ds29 noLitAddr_ds30 noLitAddr_ds31
    (clean4 noLitAddrProg_append noLitAddr_ds32 noLitAddr_ds33 noLitAddr_ds34 noLitAddr_ds35
    (clean4 noLitAddrProg_append noLitAddr_ds36 noLitAddr_ds37 noLitAddr_ds38 noLitAddr_ds39
    (clean4 noLitAddrProg_append noLitAddr_ds40 noLitAddr_ds41 noLitAddr_ds42 noLitAddr_ds43
    (clean4 noLitAddrProg_append noLitAddr_ds44 noLitAddr_ds45 noLitAddr_ds46 noLitAddr_ds47
    (clean4 noLitAddrProg_append noLitAddr_ds48 noLitAddr_ds49 noLitAddr_ds50 noLitAddr_ds51
    (clean2 noLitAddrProg_append rfl noLitAddr_ds52 noLitAddr_ds53)))))))))))))

public theorem cecImg_ok : ImageOk cecImg.image ["cec_check_bytes"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat cecImg.core)

/-- Closed host-free AArch64 realization of `cecUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def cecRealArm64 :
    Realization byteSem cecUnit :=
  realizeLinked cecUnit Linked.cecCert (by decide)
    cecImg.image ["cec_check_bytes"] cecImg_ok
    (imageHostOf cecImg.core) cecImg.hosts cec_abiClean cec_noLitAddr

/-- Host-pinned AArch64 `CodeImage.Spec` for `cec_check_bytes`. -/
public theorem cecArm64_pinned_spec (workCap : Nat := cecWorkCapDefault) :
    cecImg.image.Spec (pinnedSem (imageHostOf cecImg.core)) (cecDom workCap)
      "cec_check_bytes" (cecAbi workCap) cecPost :=
  spec_of_linkedCert cecUnit Linked.cecCert (by decide)
    cecImg_ok cecImg.hosts List.mem_cons_self (cec_callSpec workCap)

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `cec_check_bytes`. -/
public theorem cecArm64_spec (workCap : Nat := cecWorkCapDefault) :
    cecImg.image.Spec byteSem (cecDom workCap) "cec_check_bytes"
      (cecAbi workCap) cecPost :=
  cecRealArm64.lift List.mem_cons_self (cec_callSpec workCap)

/-- Consistency: no contract of `cec_check_bytes` is vacuous on admitted inputs. -/
public theorem cecArm64_consistent (workCap : Nat := cecWorkCapDefault) {ins : NativeInputs}
    (hdom : cecDom workCap ins = true) :
    ¬ QbeCallSpec cecUnit "cec_check_bytes" (cecAbi workCap) (cecDom workCap)
        (fun _ _ => False) :=
  cecRealArm64.consistent (P := cecProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free AArch64 `byteSem` run satisfying `cecPost`. -/
public theorem cecArm64_exists_returns (workCap : Nat := cecWorkCapDefault) {ins : NativeInputs}
    (hdom : cecDom workCap ins = true) :
    ∃ obs, cecImg.image.Returns byteSem "cec_check_bytes" (cecAbi workCap) ins obs ∧
      (cecProc workCap).Returns ins obs ∧ cecPost ins obs :=
  cecRealArm64.exists_returns (P := cecProc workCap) List.mem_cons_self hdom

/-! ## Concrete Accept (`20#64`) & Counterexample (`10#64`) `byteSem` `Returns` Witnesses -/

private theorem cec_arm64_legalSigAll : LegalSigAll armLegalTarget Linked.cecMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

private def sp0Ptr : BitVec 64 := 0x20000#64

private theorem armInitMemAt_entryFrame (s : MachineData) (hsp : s.regs.SP.toBitVec = sp0Ptr) :
    (arm64BenchAbi.entryFrame s 0x1234 maxNativeStack)
      (armInitMemAt sp0Ptr maxNativeStack []) := by
  have hs := arm64_initMemAt_split_bound sp0Ptr [] maxNativeStack (Nat.le_refl _)
    (by decide) (by unfold maxNativeStack sp0Ptr; decide)
    (by unfold maxNativeArenaBytes sp0Ptr; decide)
  simp only [Nat.sub_self, List.take_zero] at hs
  rw [← eq_nil_At sp0Ptr, ← eq_nil_At (sp0Ptr - BitVec.ofNat 64 maxNativeStack),
    emp_sep, sep_emp] at hs
  dsimp only [arm64BenchAbi]
  rw [hsp]
  exact hs

private theorem cecImg_hfit0 :
    (0x400000 : Int64).toUInt64.toNat + cecImg.image.text.size < 2 ^ 64 := by
  have hsz : cecImg.image.text.size < 2 ^ 63 := cecImg_ok.size_lt
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsz _) (by decide)

private theorem cecImg_hosts :
    HostsImage cecImg.image Linked.cecCert.code (imageHostOf cecImg.core) :=
  cecImg.hosts

private theorem cecImg_hc :
    Linked.cecCert.code.IsInfixAt (imageHostOf cecImg.core 0x400000).prog 0 :=
  (cecImg_hosts 0x400000 cecImg_hfit0).1

private theorem cecImg_hload :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel cecImg.image 0x400000
      (imageHostOf cecImg.core 0x400000) :=
  (cecImg_hosts 0x400000 cecImg_hfit0).2

private def acceptInBufs : List (BitVec 64 × List UInt8) :=
  [(nvProbPtr, nvProbBs), (nvHintsPtr, [])]

private def acceptScrBufs : List (BitVec 64 × List UInt8) :=
  [(nvWorkPtr, nvWorkBs)]

private noncomputable def acceptState0 : MachineData :=
  { regs := { X0 := 0x1280, X1 := 28, X2 := 0x129C, X3 := 0,
              X4 := 0x1000, X5 := 0x280, SP := 0x20000, X30 := (0x1234 : Int64).toUInt64 },
    dmem := nvMem.union (armInitMemAt sp0Ptr maxNativeStack []) }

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
    nvMem.inter (armInitMemAt sp0Ptr maxNativeStack []) = ∅ :=
  mem_At_inter_empty nvSlabBytes (stackZeros maxNativeStack ++ []) nvWorkPtr
    (sp0Ptr - BitVec.ofNat 64 maxNativeStack)
    (by
      have hlen : nvSlabBytes.length = 668 := by
        rw [nvSlabBytes, List.length_append, nvWorkBs, List.length_replicate]; rfl
      change nvWorkPtr.toNat + nvSlabBytes.length ≤
        (sp0Ptr - BitVec.ofNat 64 maxNativeStack).toNat
      have hsp : (sp0Ptr - BitVec.ofNat 64 maxNativeStack).toNat = 0x18000 := by
        unfold sp0Ptr maxNativeStack; decide
      have hwk : nvWorkPtr.toNat = 0x1000 := rfl
      omega)
    (by
      rw [List.length_append, stackZeros_length, List.length_nil]
      unfold sp0Ptr maxNativeStack; decide)

private theorem accept_dmem_max :
    (acceptState0.dmem =⋆
      (arenaMem acceptInBufs ⋆ arenaMem acceptScrBufs) ⋆
      arm64BenchAbi.entryFrame acceptState0 0x1234 maxNativeStack ⋆ emp) := by
  rw [sep_assoc, sep_iff]
  refine ⟨nvMem, armInitMemAt sp0Ptr maxNativeStack [],
    rfl, accept_disj, acceptBufs_arenaMem, ?_⟩
  rw [sep_emp]; exact armInitMemAt_entryFrame acceptState0 rfl

private theorem nvAccept_conforming :
    ∃ R, Arm64ConformingCall cecImg.image 0x400000 (cecAbi cecWorkCapSmoke) #[nvProbBs, []]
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
          change (acceptState0.regs.getXReg .X5).toBitVec = BitVec.ofNat 64 nvWorkBs.length
          rw [nvWorkBs, List.length_replicate]; rfl
      stack_pre := ⟨rfl, by decide⟩
      mem_sep := accept_dmem_max }⟩

private theorem nvAccept_hev (off : Nat)
    (hent : cecImg.image.entry? "cec_check_bytes" = some off) :
    letI := imageHostOf cecImg.core 0x400000
    Eventually (step1 (@Host.exe (imageHostOf cecImg.core 0x400000)))
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = cecAccept64 ∧
        ArenaReadsOuts st.data.dmem acceptScrBufs (cecAbi cecWorkCapSmoke).outs #[])
      ⟨acceptState0, (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := cecImg_hload.entry_label_eq hent
  let h := imageHostOf cecImg.core 0x400000
  have hboundLe : Linked.cecCert.bound "cec_check_bytes" ≤ maxNativeStack :=
    Nat.le_trans Linked.cec_bound_le (by decide)
  obtain ⟨Plo, hShrink⟩ := arm64Machine.shrink_entryFrame acceptState0 0x1234
    (Linked.cecCert.bound "cec_check_bytes") maxNativeStack hboundLe (by decide)
    (armInitMemAt sp0Ptr maxNativeStack []) (armInitMemAt_entryFrame acceptState0 rfl)
  have hmem : (acceptState0.dmem =⋆ Eq nvMem ⋆
      arm64BenchAbi.entryFrame acceptState0 0x1234
        (Linked.cecCert.bound "cec_check_bytes") ⋆ Plo) := by
    rw [sep_assoc, sep_iff]
    refine ⟨nvMem, armInitMemAt sp0Ptr maxNativeStack [],
      rfl, accept_disj, rfl, ?_⟩
    exact sep_cast hShrink (sep_comm _ _)
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, _, _, hx0, _⟩ =>
      ⟨hpc, hx0, ArenaReadsOuts.empty⟩)
    (cec_check_bytes_nv_accept_of_host arm64BenchAbi Linked.cecCert cec_arm64_legalSigAll
      h 0 cecImg_hc cecImg_hload.labels_unique acceptState0 0x1234 Plo
      rfl rfl rfl rfl rfl rfl ⟨rfl, by decide⟩ hmem)

/-- Closed host-free AArch64 operational `ByteSteps` `Returns` witness for accepting `CEC2` miter
(`nvProbBs`, `X0 = 20#64`). -/
public theorem cecArm64_returns_accept :
    cecImg.image.Returns byteSem "cec_check_bytes" (cecAbi cecWorkCapSmoke)
      #[nvProbBs, []] { rc := cecAccept64 } := by
  obtain ⟨off, hent, hoff⟩ := cecImg_ok.entry_ok "cec_check_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvAccept_conforming
  exact returns_byteSem_of_eventually (cecArm64_pinned_spec cecWorkCapSmoke)
    cecImg_ok.size_lt cecDom_nvAccept cec_noLitAddr
    0x400000 (by decide) cecImg_hfit0 off hent hoff acceptInBufs acceptScrBufs
    acceptState0 0x1234 R cecImg_hload hconf (nvAccept_hev off hent)

private def cexInBufs : List (BitVec 64 × List UInt8) :=
  [(nvProbPtr, nvBadProbBs), (nvHintsPtr, nvCexHintsBs)]

private def cexScrBufs : List (BitVec 64 × List UInt8) :=
  [(nvWorkPtr, nvWorkBs)]

private noncomputable def cexState0 : MachineData :=
  { regs := { X0 := 0x1280, X1 := 28, X2 := 0x129C, X3 := 24,
              X4 := 0x1000, X5 := 0x280, SP := 0x20000, X30 := (0x1234 : Int64).toUInt64 },
    dmem := nvCexMem.union (armInitMemAt sp0Ptr maxNativeStack []) }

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
    nvCexMem.inter (armInitMemAt sp0Ptr maxNativeStack []) = ∅ :=
  mem_At_inter_empty nvCexSlabBytes (stackZeros maxNativeStack ++ []) nvWorkPtr
    (sp0Ptr - BitVec.ofNat 64 maxNativeStack)
    (by
      have hlen : nvCexSlabBytes.length = 692 := by
        rw [nvCexSlabBytes, List.length_append, List.length_append, nvWorkBs,
          List.length_replicate]
        rfl
      change nvWorkPtr.toNat + nvCexSlabBytes.length ≤
        (sp0Ptr - BitVec.ofNat 64 maxNativeStack).toNat
      have hsp : (sp0Ptr - BitVec.ofNat 64 maxNativeStack).toNat = 0x18000 := by
        unfold sp0Ptr maxNativeStack; decide
      have hwk : nvWorkPtr.toNat = 0x1000 := rfl
      omega)
    (by
      rw [List.length_append, stackZeros_length, List.length_nil]
      unfold sp0Ptr maxNativeStack; decide)

private theorem cex_dmem_max :
    (cexState0.dmem =⋆
      (arenaMem cexInBufs ⋆ arenaMem cexScrBufs) ⋆
      arm64BenchAbi.entryFrame cexState0 0x1234 maxNativeStack ⋆ emp) := by
  rw [sep_assoc, sep_iff]
  refine ⟨nvCexMem, armInitMemAt sp0Ptr maxNativeStack [],
    rfl, cex_disj, cexBufs_arenaMem, ?_⟩
  rw [sep_emp]; exact armInitMemAt_entryFrame cexState0 rfl

private theorem nvCex_conforming :
    ∃ R, Arm64ConformingCall cecImg.image 0x400000 (cecAbi cecWorkCapSmoke)
      #[nvBadProbBs, nvCexHintsBs] cexInBufs cexScrBufs cexState0 0x1234 maxNativeStack R := by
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
          change (cexState0.regs.getXReg .X5).toBitVec = BitVec.ofNat 64 nvWorkBs.length
          rw [nvWorkBs, List.length_replicate]; rfl
      stack_pre := ⟨rfl, by decide⟩
      mem_sep := cex_dmem_max }⟩

private theorem nvCex_hev (off : Nat)
    (hent : cecImg.image.entry? "cec_check_bytes" = some off) :
    letI := imageHostOf cecImg.core 0x400000
    Eventually (step1 (@Host.exe (imageHostOf cecImg.core 0x400000)))
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = cecSat64 ∧
        ArenaReadsOuts st.data.dmem cexScrBufs (cecAbi cecWorkCapSmoke).outs #[])
      ⟨cexState0, (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := cecImg_hload.entry_label_eq hent
  let h := imageHostOf cecImg.core 0x400000
  have hboundLe : Linked.cecCert.bound "cec_check_bytes" ≤ maxNativeStack :=
    Nat.le_trans Linked.cec_bound_le (by decide)
  obtain ⟨Plo, hShrink⟩ := arm64Machine.shrink_entryFrame cexState0 0x1234
    (Linked.cecCert.bound "cec_check_bytes") maxNativeStack hboundLe (by decide)
    (armInitMemAt sp0Ptr maxNativeStack []) (armInitMemAt_entryFrame cexState0 rfl)
  have hmem : (cexState0.dmem =⋆ Eq nvCexMem ⋆
      arm64BenchAbi.entryFrame cexState0 0x1234
        (Linked.cecCert.bound "cec_check_bytes") ⋆ Plo) := by
    rw [sep_assoc, sep_iff]
    refine ⟨nvCexMem, armInitMemAt sp0Ptr maxNativeStack [],
      rfl, cex_disj, rfl, ?_⟩
    exact sep_cast hShrink (sep_comm _ _)
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, _, _, hx0, _⟩ =>
      ⟨hpc, hx0, ArenaReadsOuts.empty⟩)
    (cec_check_bytes_nv_cex_of_host arm64BenchAbi Linked.cecCert cec_arm64_legalSigAll
      h 0 cecImg_hc cecImg_hload.labels_unique cexState0 0x1234 Plo
      rfl rfl rfl rfl rfl rfl ⟨rfl, by decide⟩ hmem)

/-- Closed host-free AArch64 operational `ByteSteps` `Returns` witness for counterexample `CEC2`
miter (`nvBadProbBs` + `nvCexHintsBs`, `X0 = 10#64`). -/
public theorem cecArm64_returns_cex :
    cecImg.image.Returns byteSem "cec_check_bytes" (cecAbi cecWorkCapSmoke)
      #[nvBadProbBs, nvCexHintsBs] { rc := cecSat64 } := by
  obtain ⟨off, hent, hoff⟩ := cecImg_ok.entry_ok "cec_check_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvCex_conforming
  exact returns_byteSem_of_eventually (cecArm64_pinned_spec cecWorkCapSmoke)
    cecImg_ok.size_lt cecDom_nvCex cec_noLitAddr
    0x400000 (by decide) cecImg_hfit0 off hent hoff cexInBufs cexScrBufs
    cexState0 0x1234 R cecImg_hload hconf (nvCex_hev off hent)

/-- Closed arch-free `NativeProc.Returns` witness for accept (`20#64`) lifted from AArch64. -/
public theorem cecProc_arm64_returns_accept :
    (cecProc cecWorkCapSmoke).Returns #[nvProbBs, []] { rc := cecAccept64 } :=
  cecRealArm64.returns (P := cecProc cecWorkCapSmoke) List.mem_cons_self
    cecDom_nvAccept cecArm64_returns_accept

/-- Closed arch-free `NativeProc.Returns` witness for CEX (`10#64`) lifted from AArch64. -/
public theorem cecProc_arm64_returns_cex :
    (cecProc cecWorkCapSmoke).Returns #[nvBadProbBs, nvCexHintsBs] { rc := cecSat64 } :=
  cecRealArm64.returns (P := cecProc cecWorkCapSmoke) List.mem_cons_self
    cecDom_nvCex cecArm64_returns_cex

end LeanQbe.T.Arm64.Examples.NativeCec
