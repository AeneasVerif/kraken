module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.LratBytes
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.LratBytes
meta import LeanQbe.T.Native.ExecConfig

/-!
# Closed AArch64 Realization of Full-RAT `LratBytes` (`LeanQbe.T.Arm64.Examples.NativeLratBytes`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `lratImg`: kernel-validated `Nat`-literal image of `Arm64.LratBytes.lratCert.code`.
- `lratReal : Realization byteSem lratUnit`: closed host-free realization for
  `["lrat_check_bytes"]`, checked for `abiClean` (`x18`/`d8–d15`/raw-data cleanliness).
- Closed operational `ByteSteps` (`byteSem`) `Returns` witnesses for RUP+deletion accept (`1#64`),
  non-RUP RAT accept (`1#64`), and invalid proof reject (`0#64`), plus `consistent`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeLratBytes

open Std Std.ExtHashMap Std.Sat
open Kraken
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.LratBytes

private theorem lratCode_unique : ∀ (i j : Nat) (l : String),
    LeanQbe.T.Arm64.LratBytes.lratCert.code[i]? = some (.label l) →
    LeanQbe.T.Arm64.LratBytes.lratCert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts LeanQbe.T.Arm64.LratBytes.lratCert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    LeanQbe.T.Arm64.LratBytes.lratCert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lratImg := LeanQbe.T.Arm64.LratBytes.lratCert.code
  exports ["lrat_check_bytes"] unique lratCode_unique

public theorem lrat_abiClean : abiClean LeanQbe.T.Arm64.LratBytes.lratCert.code = true := by
  t_kernel_rfl

public theorem lrat_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + lratImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf lratImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

/-- Closed host-free AArch64 realization of `lratUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runAttested`'s kernel reduction). -/
@[expose, native_realization] public noncomputable def lratReal :
    Realization byteSem lratUnit :=
  realizeLinked lratUnit LeanQbe.T.Arm64.LratBytes.lratCert (by decide)
    lratImg.image ["lrat_check_bytes"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core))
    (imageHostOf lratImg.core) lratImg.hosts lrat_abiClean lrat_noLitAddr

/-- Host-pinned AArch64 `CodeImage.Spec` for `lrat_check_bytes` (used for operational lifting and
reflection tests). -/
public theorem lratArm64_pinned_spec (workLen : Nat := 512) :
    lratImg.image.Spec (pinnedSem (imageHostOf lratImg.core)) (lratDom workLen)
      "lrat_check_bytes" (lratAbi workLen) lratPost :=
  spec_of_linkedCert lratUnit LeanQbe.T.Arm64.LratBytes.lratCert (by decide)
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)) lratImg.hosts
    List.mem_cons_self (lrat_callSpec workLen)

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `lrat_check_bytes`. -/
public theorem lratArm64_spec (workLen : Nat := 512) :
    lratImg.image.Spec byteSem (lratDom workLen) "lrat_check_bytes"
      (lratAbi workLen) lratPost :=
  lratReal.lift List.mem_cons_self (lrat_callSpec workLen)

private def basePtr : BitVec 64 := 0x20000#64
private def sp0Ptr : BitVec 64 := 0x20000#64
private def prfPtr (cnfBytes : List UInt8) : BitVec 64 :=
  basePtr + BitVec.ofNat 64 cnfBytes.length
private def workPtr (cnfBytes prfBytes : List UInt8) : BitVec 64 :=
  prfPtr cnfBytes + BitVec.ofNat 64 prfBytes.length

private def lratPayloadW (cnfBytes prfBytes : List UInt8) (workLen : Nat) : List UInt8 :=
  (cnfBytes ++ prfBytes) ++ List.replicate workLen 0

private def lratArgsW (cnfBytes prfBytes : List UInt8) (workLen : Nat) :
    Tup Val [i64, i64, i64, i64, i64, i64] :=
  (basePtr, BitVec.ofNat 64 cnfBytes.length,
   prfPtr cnfBytes, BitVec.ofNat 64 prfBytes.length,
   workPtr cnfBytes prfBytes, BitVec.ofNat 64 workLen, ())

private def lratInBufs (cnfBytes prfBytes : List UInt8) : List (BitVec 64 × List UInt8) :=
  [(basePtr, cnfBytes), (prfPtr cnfBytes, prfBytes)]

private def lratScrBufs (cnfBytes prfBytes : List UInt8) (workLen : Nat) :
    List (BitVec 64 × List UInt8) :=
  [(workPtr cnfBytes prfBytes, List.replicate workLen 0)]

private theorem lratPayloadW_sep (cnfBytes prfBytes : List UInt8) (workLen : Nat)
    (hcb : cnfBytes.length ≤ 1500) (hpb : prfBytes.length ≤ 1500) (hw : workLen ≤ 2048) :
    (Eq (cnfBytes.At basePtr) ⋆
      Eq (prfBytes.At (prfPtr cnfBytes)) ⋆
      region (workPtr cnfBytes prfBytes) workLen)
      ((lratPayloadW cnfBytes prfBytes workLen).At basePtr) := by
  have hwlen : (List.replicate workLen (0 : UInt8)).length = workLen := List.length_replicate
  have h1 := Mem.At_append_sep (cnfBytes ++ prfBytes) (List.replicate workLen 0) basePtr
    (by simp only [List.length_append, hwlen]; omega)
  rw [show basePtr + BitVec.ofNat 64 (cnfBytes ++ prfBytes).length =
      workPtr cnfBytes prfBytes by
    simp only [workPtr, prfPtr, basePtr, List.length_append]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at h1
  have h2 := Mem.At_append_sep cnfBytes prfBytes basePtr (by omega)
  have h0 : Eq (((cnfBytes ++ prfBytes) ++ List.replicate workLen 0).At basePtr)
      ((lratPayloadW cnfBytes prfBytes workLen).At basePtr) := rfl
  rw [h1] at h0
  exact sep_mono (fun _ hfL => by rwa [h2] at hfL)
    (sep_mono_r (fun _ hfW => ⟨List.replicate workLen 0, hwlen, hfW.symm⟩) h0)

private theorem lratBufs_arenaMem (cnfBytes prfBytes : List UInt8) (workLen : Nat)
    (hcb : cnfBytes.length ≤ 1500) (hpb : prfBytes.length ≤ 1500) (hw : workLen ≤ 2048) :
    (arenaMem (lratInBufs cnfBytes prfBytes) ⋆ arenaMem (lratScrBufs cnfBytes prfBytes workLen))
      ((lratPayloadW cnfBytes prfBytes workLen).At basePtr) := by
  have hwlen : (List.replicate workLen (0 : UInt8)).length = workLen := List.length_replicate
  have h1 := Mem.At_append_sep (cnfBytes ++ prfBytes) (List.replicate workLen 0) basePtr
    (by simp only [List.length_append, hwlen]; omega)
  rw [show basePtr + BitVec.ofNat 64 (cnfBytes ++ prfBytes).length =
      workPtr cnfBytes prfBytes by
    simp only [workPtr, prfPtr, basePtr, List.length_append]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at h1
  have h2 := Mem.At_append_sep cnfBytes prfBytes basePtr (by omega)
  have h0 : Eq (((cnfBytes ++ prfBytes) ++ List.replicate workLen 0).At basePtr)
      ((lratPayloadW cnfBytes prfBytes workLen).At basePtr) := rfl
  rw [h1, h2] at h0; dsimp only [lratInBufs, lratScrBufs, arenaMem, prfPtr]
  simpa only [Std.ExtHashMap.sep_emp] using h0

private theorem lrat_init_mem (cnfBytes prfBytes : List UInt8) (workLen b : Nat)
    (hb : b ≤ maxNativeStack) (hcb : cnfBytes.length ≤ 1500)
    (hpb : prfBytes.length ≤ 1500) (hw : workLen ≤ 2048) :
    let s := armInitStateAt sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
      (lratArgsW cnfBytes prfBytes workLen)
    s.regs.SP.toBitVec = sp0Ptr ∧
    (s.dmem =⋆ Eq ((lratPayloadW cnfBytes prfBytes workLen).At basePtr) ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (sp0Ptr - BitVec.ofNat 64 maxNativeStack))) := by
  let s := armInitStateAt sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
    (lratArgsW cnfBytes prfBytes workLen)
  have hspBv : s.regs.SP.toBitVec = sp0Ptr :=
    armInitStateAt_get_sp sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
      (lratArgsW cnfBytes prfBytes workLen)
  have hpayLen : (lratPayloadW cnfBytes prfBytes workLen).length ≤ maxNativeArenaBytes := by
    simp only [lratPayloadW, List.length_append, List.length_replicate, maxNativeArenaBytes]
    omega
  refine ⟨hspBv, ?_⟩; rw [hspBv]
  exact arm64_initMemAt_split_bound sp0Ptr (lratPayloadW cnfBytes prfBytes workLen) b hb hpayLen
    (by unfold maxNativeStack sp0Ptr; decide) (by unfold maxNativeArenaBytes sp0Ptr; decide)

private theorem lrat_conforming (cnfBytes prfBytes : List UInt8) (workLen : Nat)
    (hcb : cnfBytes.length ≤ 1500) (hpb : prfBytes.length ≤ 1500) (hw : workLen ≤ 2048) :
    ∃ R, Arm64ConformingCall lratImg.image 0x400000 (lratAbi workLen) #[cnfBytes, prfBytes]
      (lratInBufs cnfBytes prfBytes) (lratScrBufs cnfBytes prfBytes workLen)
      (armInitStateAt sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
        (lratArgsW cnfBytes prfBytes workLen)) 0x1234 maxNativeStack R := by
  let s := armInitStateAt sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
    (lratArgsW cnfBytes prfBytes workLen)
  obtain ⟨hspBv, hsplit⟩ := lrat_init_mem cnfBytes prfBytes workLen maxNativeStack
    (Nat.le_refl _) hcb hpb hw
  have hspU64 : s.regs.SP = UInt64.ofBitVec sp0Ptr := UInt64.toBitVec_inj.mp (by simpa using hspBv)
  have hraReg : s.regs.X30 = (0x1234 : Int64).toUInt64 := UInt64.toBitVec_inj.mp
    (armInitStateAt_raReg sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
      (lratArgsW cnfBytes prfBytes workLen))
  have hmemA : s.dmem =⋆
      (arenaMem (lratInBufs cnfBytes prfBytes) ⋆ arenaMem (lratScrBufs cnfBytes prfBytes workLen)) ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
        (sp0Ptr - BitVec.ofNat 64 maxNativeStack)) :=
    sep_mono (fun _ hL =>
      sep_mono (fun _ heq => heq ▸ lratBufs_arenaMem cnfBytes prfBytes workLen hcb hpb hw) hL)
      hsplit
  have hargsIn := armInitStateAt_argsIn sp0Ptr maxNativeStack
    (lratPayloadW cnfBytes prfBytes workLen) (lratArgsW cnfBytes prfBytes workLen) (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : armTarget.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr (.reg .X0), .gpr (.reg .X1), .gpr (.reg .X2),
            .gpr (.reg .X3), .gpr (.reg .X4), .gpr (.reg .X5), ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
  rcases htrel with _ | ⟨hx0, _ | ⟨hx1, _ | ⟨hx2, _ | ⟨hx3, _ | ⟨hx4, _ | ⟨hx5, _⟩⟩⟩⟩⟩⟩
  refine ⟨Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
      (sp0Ptr - BitVec.ofNat 64 maxNativeStack)),
    { matches_inputs := ⟨rfl, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => rfl⟩
      matches_scratch := ⟨rfl, fun j hj => by match j, hj with | 0, _ => rfl⟩
      no_wrap_in := by
        intro b hb; simp only [lratInBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;>
          simp only [prfPtr, basePtr, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
      no_wrap_scr := by
        intro b hb; simp only [lratScrBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl; change (workPtr cnfBytes prfBytes).toNat + _ < 2 ^ 64
        simp only [workPtr, prfPtr, basePtr, List.length_replicate,
          BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      abi_wf := by
        simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, lratAbi, NativeAbi.ofArgs]
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, hi, h6 with
        | 0, _, _ => exact hx0.2 | 1, _, _ => exact hx1.2 | 2, _, _ => exact hx2.2
        | 3, _, _ => exact hx3.2 | 4, _, _ => exact hx4.2
        | 5, _, _ =>
          change (s.regs.getXReg .X5).toBitVec =
            BitVec.ofNat 64 (List.replicate workLen (0 : UInt8)).length
          rw [List.length_replicate]; exact hx5.2
      stack_pre := ⟨hraReg, by rw [hspU64]; unfold sp0Ptr; decide⟩
      mem_sep := hmemA }⟩

private theorem lratArm64_nv_run_core
    {img : CodeImage} {hostOf : Int64 → _root_.Host} {code : _root_.Program}
    (himgOk : ImageOk img ["lrat_check_bytes"])
    (hhost : HostsImage img code hostOf)
    (hfn_of : ∀ h : _root_.Host, code.IsInfixAt h.prog 0 → h.LabelsUnique →
      armTarget.FnSpec h "lrat_check_bytes" lratCheckBytesExactSpec
        (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes") 0)
    (cnfBytes prfBytes : List UInt8) (workLen : Nat)
    (hcb : cnfBytes.length ≤ 1500) (hpb : prfBytes.length ≤ 1500) (hw : workLen ≤ 2048)
    (b : Bool) (hrun : runLratCheckBytes cnfBytes prfBytes workLen = b)
    (hconfEx : ∃ R, Arm64ConformingCall img 0x400000 (lratAbi workLen) #[cnfBytes, prfBytes]
      (lratInBufs cnfBytes prfBytes) (lratScrBufs cnfBytes prfBytes workLen)
      (armInitStateAt sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
        (lratArgsW cnfBytes prfBytes workLen)) 0x1234 maxNativeStack R) :
    img.Returns (pinnedSem hostOf) "lrat_check_bytes" (lratAbi workLen)
      #[cnfBytes, prfBytes] { rc := if b then 1#64 else 0#64 } := by
  obtain ⟨off, hent, hoff⟩ := himgOk.entry_ok "lrat_check_bytes" List.mem_cons_self
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    have hsz := himgOk.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsz _) (by decide)
  obtain ⟨hc, hload⟩ := hhost 0x400000 hfit0
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  let h := hostOf 0x400000
  have hfn := hfn_of h hc hload.labels_unique
  let s := armInitStateAt sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
    (lratArgsW cnfBytes prfBytes workLen)
  have hboundLe : LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes" ≤ maxNativeStack :=
    Nat.le_trans (LeanQbe.T.Arm64.LratBytes.compiled.bound_le "lrat_check_bytes") (by decide)
  obtain ⟨hspBv, hmem⟩ := lrat_init_mem cnfBytes prfBytes workLen
    (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes") hboundLe hcb hpb hw
  have hspU64 : s.regs.SP = UInt64.ofBitVec sp0Ptr := UInt64.toBitVec_inj.mp (by simpa using hspBv)
  have hraReg : s.regs.X30 = (0x1234 : Int64).toUInt64 := UInt64.toBitVec_inj.mp
    (armInitStateAt_raReg sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
      (lratArgsW cnfBytes prfBytes workLen))
  have hargs : armTarget.ArgsIn (lratArgsW cnfBytes prfBytes workLen) s :=
    armInitStateAt_argsIn sp0Ptr maxNativeStack (lratPayloadW cnfBytes prfBytes workLen)
      (lratArgsW cnfBytes prfBytes workLen) (by decide)
  have hspec : lratCheckBytesExactSpec (lratArgsW cnfBytes prfBytes workLen)
      ((lratPayloadW cnfBytes prfBytes workLen).At basePtr)
      (fun rs _ => rs = ((if b then 1#64 else 0#64), ())) (fun _ _ _ _ => False) := by
    refine ⟨basePtr, prfPtr cnfBytes, workPtr cnfBytes prfBytes, cnfBytes, prfBytes,
      workLen, emp, rfl,
      by simp only [basePtr, BitVec.toNat_ofNat]; omega,
      by simp only [prfPtr, basePtr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      by simp only [workPtr, prfPtr, basePtr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      by rw [sep_emp]; exact lratPayloadW_sep cnfBytes prfBytes workLen hcb hpb hw, ?_⟩
    intro r m' hr _
    rw [hrun] at hr
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢ <;> subst hr <;> rfl
  have hev : letI := hostOf 0x400000
      Eventually (step1 (@Host.exe (hostOf 0x400000)))
        (fun st => st.pc = 0x1234 ∧
          (st.data.regs.getXReg .X0).toBitVec = (if b then 1#64 else 0#64) ∧
          ArenaReadsOuts st.data.dmem (lratScrBufs cnfBytes prfBytes workLen)
            (lratAbi workLen).outs #[])
        ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ := by
    letI : _root_.Host := h; rw [← hlbl]
    refine eventually_weaken _ _ _ _ ?_
      (arm64_of_returns (hh := h) hfn hspec s 0x1234 _ hargs hraReg
        (by rw [hspU64]; unfold sp0Ptr; decide) hmem)
    rintro st ⟨hpc, _, _, _, _, rfl, hrets, _⟩
    have hx0 : (st.data.regs.getXReg .X0).toBitVec = (if b then 1#64 else 0#64) := by
      simpa [armInit, get_reg] using
        armInit.retsIn_singleton (if b then 1#64 else 0#64) st.data hrets
    exact ⟨hpc, hx0, ArenaReadsOuts.empty⟩
  obtain ⟨R, hconf⟩ := hconfEx
  exact arm64V2_returns_of_eventually (hostOf := hostOf) 0x400000 hfit0 off
    hent hoff (lratInBufs cnfBytes prfBytes) (lratScrBufs cnfBytes prfBytes workLen) s 0x1234 R
    hload hconf hev

private theorem lratArm64_nv_run_pinned (cnfBytes prfBytes : List UInt8) (workLen : Nat)
    (hcb : cnfBytes.length ≤ 1500) (hpb : prfBytes.length ≤ 1500) (hw : workLen ≤ 2048)
    (b : Bool) (hrun : runLratCheckBytes cnfBytes prfBytes workLen = b) :
    lratImg.image.Returns (pinnedSem (imageHostOf lratImg.core)) "lrat_check_bytes"
      (lratAbi workLen) #[cnfBytes, prfBytes] { rc := if b then 1#64 else 0#64 } :=
  lratArm64_nv_run_core (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core))
    lratImg.hosts
    (fun h hc huniq => by
      simpa [mkLratBytesEnv] using
        (lrat_mk_module_fnspec_abi arm64BenchAbi h LeanQbe.T.Arm64.LratBytes.compiled
          LeanQbe.T.Arm64.LratBytes.lratBytesFns_supportsSource lratCheckBytesExactSpec
          lratBytesExactEnv_sound (fun _ _ _ _ _ h => h) 0 hc huniq
          (f := ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩)
          (by simp [lratBytesModule, lratBytesFns])).2)
    cnfBytes prfBytes workLen hcb hpb hw b hrun
    (lrat_conforming cnfBytes prfBytes workLen hcb hpb hw)

private theorem lratArm64_nv_run (cnfBytes prfBytes : List UInt8) (workLen : Nat)
    (hcb : cnfBytes.length ≤ 1500) (hpb : prfBytes.length ≤ 1500) (hw : workLen ≤ 2048)
    (b : Bool) (hrun : runLratCheckBytes cnfBytes prfBytes workLen = b) :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi workLen)
      #[cnfBytes, prfBytes] { rc := if b then 1#64 else 0#64 } := by
  have hdom : lratDom workLen #[cnfBytes, prfBytes] = true := by
    simp [lratDom, nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed,
      NativeAbi.outsWellFormed, lratAbi, NativeAbi.ofArgs, maxNativeArenaBytes]
    omega
  exact returns_byteSem_of_pinned (lratArm64_pinned_spec workLen)
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)).size_lt
    hdom lrat_noLitAddr (lratArm64_nv_run_pinned cnfBytes prfBytes workLen hcb hpb hw b hrun)

/-- Closed host-free AArch64 operational `ByteSteps` `Returns` witness for accepting RUP+del
(`X0 = 1#64`). -/
public theorem lratArm64_returns_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  lratArm64_nv_run nvDimacsBytes nvLratAcceptBytes 512 (by simp) (by simp) (by decide)
    true nvAccept_run

/-- Closed host-free AArch64 operational `ByteSteps` `Returns` witness for accepting non-RUP RAT
(`X0 = 1#64`). -/
public theorem lratArm64_returns_rat_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lratArm64_nv_run nvRatDimacsBytes nvRatAcceptBytes 1024
    (by rw [nvRatDimacsBytes_eq]; simp) (by rw [nvRatAcceptBytes_eq]; simp) (by decide)
    true nvRatAccept_run

/-- Closed host-free AArch64 operational `ByteSteps` `Returns` witness for rejecting LRAT
(`X0 = 0#64`). -/
public theorem lratArm64_returns_reject :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  lratArm64_nv_run nvDimacsBytes nvLratRejectBytes 512 (by simp) (by simp) (by decide)
    false nvReject_run

/-- Consistency: no contract of `lrat_check_bytes` is vacuous on admitted inputs. -/
public theorem lratArm64_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) := by
  intro h
  have hfn : "lrat_check_bytes" ∈ lratReal.exports := List.mem_cons_self
  exact CodeImage.domOk_not_spec_false lratDom_nvAccept (lratReal.lift hfn h)

/-- Closed arch-free `NativeProc.Returns` witness lifted from the AArch64 realization. -/
public theorem lratProc_arm64_returns_rat_accept :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  let hfn : (lratProc 1024).fn ∈ lratReal.exports := List.mem_cons_self
  lratReal.returns (P := lratProc 1024) hfn lratDom_nvRatAccept lratArm64_returns_rat_accept

end LeanQbe.T.Arm64.Examples.NativeLratBytes
