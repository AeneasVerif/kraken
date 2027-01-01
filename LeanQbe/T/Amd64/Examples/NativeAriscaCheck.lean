/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.AriscaCert
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Native.ExampleKit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AriscaCert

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
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.ExampleKit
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

private noncomputable def ds0 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs0)
private noncomputable def ds1 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs1)
private noncomputable def ds2 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs2)
private noncomputable def ds3 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs3)
private noncomputable def ds4 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs4)
private noncomputable def ds5 : Kraken.X64.Program := chunksCode (SegChunks.allChunks segs5)

private theorem ariscaSegs_eq :
    ariscaX64Segs = segs0 ++ (segs1 ++ (segs2 ++ (segs3 ++ (segs4 ++ segs5)))) := rfl

private theorem ariscaCode_eq_flatten :
    ariscaX64Cert.code = [ds0, ds1, ds2, ds3, ds4, ds5].flatten := by
  change chunksCode (SegChunks.allChunks ariscaX64Segs) =
    ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ (ds4 ++ (ds5 ++ [])))))
  rw [ariscaSegs_eq]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, ds4, ds5, List.append_nil]

x64_sketch_shard sk0 := ds0
x64_sketch_shard sk1 := ds1
x64_sketch_shard sk2 := ds2
x64_sketch_shard sk3 := ds3
x64_sketch_shard sk4 := ds4
x64_sketch_shard sk5 := ds5

x64_img_meta ariscaMeta := [sk0, sk1, sk2, sk3, sk4, sk5]
  exports ["arisca_check_bytes"] (sortSlices := 6)

x64_encode_shard enc0 := ds0 from ariscaMeta at 0
x64_encode_shard enc1 := ds1 from ariscaMeta at 1
x64_encode_shard enc2 := ds2 from ariscaMeta at 2
x64_encode_shard enc3 := ds3 from ariscaMeta at 3
x64_encode_shard enc4 := ds4 from ariscaMeta at 4
x64_encode_shard enc5 := ds5 from ariscaMeta at 5

x64_img_lit ariscaImg := ariscaMeta
  with [enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat, enc4.rawNat, enc5.rawNat]
  exports ["arisca_check_bytes"]

x64_check_shard chk0 := ds0 with enc0 on ariscaImg using ariscaMeta at 0
x64_check_shard chk1 := ds1 with enc1 on ariscaImg using ariscaMeta at 1
x64_check_shard chk2 := ds2 with enc2 on ariscaImg using ariscaMeta at 2
x64_check_shard chk3 := ds3 with enc3 on ariscaImg using ariscaMeta at 3
x64_check_shard chk4 := ds4 with enc4 on ariscaImg using ariscaMeta at 4
x64_check_shard chk5 := ds5 with enc5 on ariscaImg using ariscaMeta at 5

x64_chain_image ariscaImg := ariscaX64Cert.code
  from [ds0, ds1, ds2, ds3, ds4, ds5]
  with [chk0, chk1, chk2, chk3, chk4, chk5]
  using ariscaMeta
  proof ariscaCode_eq_flatten

private theorem clean6 {p : Kraken.X64.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 d2 d3 d4 d5 : Kraken.X64.Program}
    (hnil : p [] = true) (h0 : p d0 = true) (h1 : p d1 = true) (h2 : p d2 = true)
    (h3 : p d3 = true) (h4 : p d4 = true) (h5 : p d5 = true) :
    p [d0, d1, d2, d3, d4, d5].flatten = true := by
  simp only [List.flatten_cons, List.flatten_nil, happ, h0, h1, h2, h3, h4, h5, hnil]; rfl

private theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
private theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
private theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
private theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
private theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
private theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl

public theorem arisca_abiClean : abiClean ariscaX64Cert.code = true := by
  rw [ariscaCode_eq_flatten]
  exact clean6 abiClean_append abiClean_nil
    abiClean_ds0 abiClean_ds1 abiClean_ds2 abiClean_ds3 abiClean_ds4 abiClean_ds5

private theorem noBareRel_ds0 : noBareRelLabelProg ds0 = true := by t_kernel_rfl
private theorem noBareRel_ds1 : noBareRelLabelProg ds1 = true := by t_kernel_rfl
private theorem noBareRel_ds2 : noBareRelLabelProg ds2 = true := by t_kernel_rfl
private theorem noBareRel_ds3 : noBareRelLabelProg ds3 = true := by t_kernel_rfl
private theorem noBareRel_ds4 : noBareRelLabelProg ds4 = true := by t_kernel_rfl
private theorem noBareRel_ds5 : noBareRelLabelProg ds5 = true := by t_kernel_rfl

public theorem arisca_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + ariscaImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (ariscaImg.hostOf base).prog = true := fun _ _ => by
  change noBareRelLabelProg ariscaX64Cert.code = true
  rw [ariscaCode_eq_flatten]
  exact clean6 noBareRelLabelProg_append rfl
    noBareRel_ds0 noBareRel_ds1 noBareRel_ds2 noBareRel_ds3 noBareRel_ds4 noBareRel_ds5

public theorem ariscaImg_ok : ImageOk ariscaImg ["arisca_check_bytes"] :=
  ImageOk.of_checkValidNat ariscaImg.valid

/-- Closed host-free x86-64 realization of `ariscaUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runAttested`'s kernel reduction). -/
@[expose, native_realization] public noncomputable def ariscaReal :
    Realization byteSem ariscaUnit :=
  realizeLinked ariscaUnit ariscaX64Cert (by decide)
    ariscaImg ["arisca_check_bytes"] ariscaImg_ok
    ariscaImg.hostOf ariscaImg.loaded arisca_abiClean arisca_noBareRelLabel

/-- Host-pinned x86-64 `CodeImage.Spec` for `arisca_check_bytes`. -/
public theorem ariscaX64_pinned_spec (workLen : Nat := 16000) :
    ariscaImg.Spec (pinnedSem ariscaImg.hostOf) (ariscaDom workLen) "arisca_check_bytes"
      (ariscaAbi workLen) ariscaPost :=
  spec_of_linkedCert ariscaUnit ariscaX64Cert (by decide)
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
        (fun _ _ => False) := fun h =>
  have hfn : "arisca_check_bytes" ∈ ariscaReal.exports := List.mem_cons_self
  CodeImage.domOk_not_spec_false ariscaDom_nvMul2 (ariscaReal.lift hfn h)

/-! ## Concrete Reject (`0#64`) & Accept (`20#64`) `byteSem` `Returns` Witnesses -/

private noncomputable abbrev x64BenchOps : ArchBenchOps where
  mach := x64Machine
  initOps := x64LowInitOps
  CodeLoaded := X64V2CodeLoaded XedKrakenDecodeRel
  byteSem := byteSem
  ProgClean h := noBareRelLabelProg h.prog = true

private theorem x64BenchOk : ArchBenchOk x64BenchOps where
  hLoaded := x64LoadedOk XedKrakenDecodeRel
  hInit := x64LowInitOk
  loAddr_ge := by unfold x64BenchOps x64LowInitOps maxNativeStack; decide
  returns_byteSem hspec hsz hdom hclean hfit0 hload off hent hoff inBufs scrBufs s R hconf hev :=
    returns_byteSem_of_pinned hspec hsz hdom hclean
      (x64V2_returns_of_eventually 0x400000 hfit0 hload off hent hoff inBufs scrBufs s 0x1234 R
        hconf hev)

private theorem slab3_inFirst_bounds {l0 l1 wLen : Nat} {in0Ptr in1Ptr workPtr : BitVec 64}
    (hptr1 : in0Ptr + BitVec.ofNat 64 l0 = in1Ptr)
    (hptr2 : in0Ptr + BitVec.ofNat 64 (l0 + l1) = workPtr)
    (hfit : in0Ptr.toNat + (l0 + l1 + wLen) ≤ 0x18000) :
    ((l0 + l1) + wLen ≤ 2 ^ 64) ∧ (l0 + l1 ≤ 2 ^ 64) ∧
    (in0Ptr.toNat + l0 < 2 ^ 64) ∧ (in1Ptr.toNat + l1 < 2 ^ 64) ∧
    (workPtr.toNat + wLen < 2 ^ 64) := by
  have hlt : in0Ptr.toNat + (l0 + l1 + wLen) < 2 ^ 64 := Nat.lt_of_le_of_lt hfit (by decide)
  have hl01w : l0 + l1 + wLen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
  have hl01 : l0 + l1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hl01w
  have hl0 : l0 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hl01
  have hin0l0 : in0Ptr.toNat + l0 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.le_trans (Nat.le_add_right l0 l1) (Nat.le_add_right _ wLen)) _) hlt
  have hin0l01 : in0Ptr.toNat + (l0 + l1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ wLen) _) hlt
  have hp1 : in1Ptr.toNat = in0Ptr.toNat + l0 := by
    rw [← hptr1, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl0, Nat.mod_eq_of_lt hin0l0]
  have hp2 : workPtr.toNat = in0Ptr.toNat + (l0 + l1) := by
    rw [← hptr2, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl01, Nat.mod_eq_of_lt hin0l01]
  exact ⟨Nat.le_of_lt hl01w, Nat.le_of_lt hl01, hin0l0,
    by rw [hp1, Nat.add_assoc]; exact hin0l01,
    by rw [hp2, Nat.add_assoc]; exact hlt⟩

private theorem returns_linkedCert_slab2In1Scr_inFirst
    {S : ArchBenchOps} [PostPairOk S.mach.abi.T] (hS : ArchBenchOk S)
    {U : QbeUnit} {nX maxBound : Nat}
    (cert : LinkedCert S.mach.abi.T S.mach.abi.L S.mach.abi.lt S.mach.abi.hcl
      U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exps : List Sym} (himg : ImageOk img exps)
    {hostOf : Int64 → S.mach.abi.T.mach.Host}
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      cert.code.IsInfixAt (S.mach.abi.T.mach.prog (hostOf base)) 0 ∧
      S.CodeLoaded img base (hostOf base))
    (hclean : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      S.ProgClean (hostOf base))
    {fn : Sym} (hfn : fn ∈ exps)
    {workLen : Nat} {dom : NativeDom} {post : NativePost}
    (hcall : QbeCallSpec U fn
      (NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
        #[workLen]) dom post)
    {in0Bs in1Bs : List UInt8}
    (hdom : dom #[in0Bs, in1Bs] = true)
    (slabBytes : List UInt8)
    (in0Ptr in1Ptr workPtr a1 a3 a5 retVal : BitVec 64)
    (hslab : slabBytes = (in0Bs ++ in1Bs) ++ List.replicate workLen 0)
    (hptr1 : in0Ptr + BitVec.ofNat 64 in0Bs.length = in1Ptr)
    (hptr2 : in0Ptr + BitVec.ofNat 64 (in0Bs.length + in1Bs.length) = workPtr)
    (hfit : in0Ptr.toNat + (in0Bs.length + in1Bs.length + workLen) ≤ 0x18000)
    (ha1 : a1 = BitVec.ofNat 64 in0Bs.length)
    (ha3 : a3 = BitVec.ofNat 64 in1Bs.length)
    (ha5 : a5 = BitVec.ofNat 64 workLen)
    (hHostEv : ∀ (h : S.mach.abi.T.mach.Host),
      cert.code.IsInfixAt (S.mach.abi.T.mach.prog h) 0 →
      S.mach.abi.T.LabelsUnique h →
      ∀ (s : S.mach.abi.T.mach.MData) (ra : S.mach.abi.T.mach.Addr) (Plo : Mem 64 → Prop),
        S.mach.abi.argAt 0 s = in0Ptr →
        S.mach.abi.argAt 1 s = a1 →
        S.mach.abi.argAt 2 s = in1Ptr →
        S.mach.abi.argAt 3 s = a3 →
        S.mach.abi.argAt 4 s = workPtr →
        S.mach.abi.argAt 5 s = a5 →
        S.mach.abi.stackPre s ra →
        (S.mach.abi.T.mach.mem s =⋆
          Eq (slabBytes.At in0Ptr) ⋆ S.mach.abi.entryFrame s ra (cert.bound fn) ⋆ Plo) →
        Eventually (S.mach.abi.T.mach.step h)
          (fun st => S.mach.abi.T.mach.pc st = ra ∧
            S.mach.abi.retGpr (S.mach.abi.T.mach.data st) = retVal)
          (S.mach.abi.T.mach.mkState s (S.mach.abi.T.mach.labelAddr h fn))) :
    img.Returns S.byteSem fn
      (NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
        #[workLen]) #[in0Bs, in1Bs] { rc := retVal } := by
  let workBs : List UInt8 := List.replicate workLen 0
  let inBufs : List (BitVec 64 × List UInt8) := [(in0Ptr, in0Bs), (in1Ptr, in1Bs)]
  let scrBufs : List (BitVec 64 × List UInt8) := [(workPtr, workBs)]
  let stackMem : Mem 64 := (S.initOps.memBytes []).At S.initOps.loAddr
  let arenaM : Mem 64 := slabBytes.At in0Ptr
  let s0 := S.initOps.mkInit [] in0Ptr a1 in1Ptr a3 workPtr a5
  let s := S.initOps.setMem s0 (arenaM.union stackMem)
  have hwLen : workBs.length = workLen := List.length_replicate
  have hlen12 : (in0Bs ++ in1Bs).length = in0Bs.length + in1Bs.length := List.length_append
  obtain ⟨hb1, hb2, hnw0, hnw1, hnws⟩ := slab3_inFirst_bounds hptr1 hptr2 hfit
  have hslabLen : slabBytes.length = in0Bs.length + in1Bs.length + workLen := by
    rw [hslab, List.length_append, hlen12, hwLen]
  have harena : (arenaMem inBufs ⋆ arenaMem scrBufs) arenaM := by
    have hsep1 := Mem.At_append_sep (in0Bs ++ in1Bs) workBs in0Ptr
      (by rw [hlen12, hwLen]; exact hb1)
    have hsep2 := Mem.At_append_sep in0Bs in1Bs in0Ptr hb2
    have hpred : Eq arenaM =
        ((Eq (in0Bs.At in0Ptr) ⋆ Eq (in1Bs.At in1Ptr)) ⋆ Eq (workBs.At workPtr)) := by
      change Eq (slabBytes.At in0Ptr) = _
      rw [hslab, hsep1, hlen12, hptr2, hsep2, hptr1]
    have hself : ((Eq (in0Bs.At in0Ptr) ⋆ Eq (in1Bs.At in1Ptr)) ⋆ Eq (workBs.At workPtr))
        arenaM := by rw [← hpred]
    dsimp only [inBufs, scrBufs, arenaMem]
    rw [sep_emp, sep_emp]
    fperm hself
  have hdisj : arenaM.inter stackMem = ∅ :=
    mem_At_inter_empty slabBytes (S.initOps.memBytes []) in0Ptr S.initOps.loAddr
      (Nat.le_trans (hslabLen.symm ▸ hfit) hS.loAddr_ge)
      (Nat.lt_trans (hS.hInit.mem_below_2pow63 (payload := []) (Nat.zero_le _)) (by decide))
  have hframeMax : S.mach.abi.entryFrame s (S.mach.toAddr 0x1234) maxNativeStack stackMem := by
    rw [hS.hInit.entryFrame_setMem]
    have hs := hS.hInit.mem_split (payload := []) (Nat.zero_le _) in0Ptr a1 in1Ptr a3 workPtr a5
    dsimp only at hs
    rw [hS.hInit.mem_eq [] in0Ptr a1 in1Ptr a3 workPtr a5, Nat.sub_self, List.take_zero,
      ← eq_nil_At S.initOps.arenaBase, ← eq_nil_At S.initOps.loAddr, emp_sep, sep_emp] at hs
    exact hs
  have hmemMax : (S.mach.abi.T.mach.mem s =⋆
      (arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      S.mach.abi.entryFrame s (S.mach.toAddr 0x1234) maxNativeStack ⋆ emp) := by
    rw [hS.hInit.mem_setMem, sep_assoc, sep_iff]
    refine ⟨arenaM, stackMem, rfl, hdisj, harena, ?_⟩
    rw [sep_emp]; exact hframeMax
  have hargs0 := hS.hInit.args_eq [] in0Ptr a1 in1Ptr a3 workPtr a5
  have hspPre : S.mach.abi.stackPre s (S.mach.toAddr 0x1234) := by
    rw [hS.hInit.stackPre_setMem]
    exact hS.hInit.stack_pre [] in0Ptr a1 in1Ptr a3 workPtr a5
  have e0 : S.mach.abi.argAt 0 s = in0Ptr := (hS.hInit.argAt_setMem 0 _ _).trans hargs0.1
  have e1 : S.mach.abi.argAt 1 s = a1 := (hS.hInit.argAt_setMem 1 _ _).trans hargs0.2.1
  have e2 : S.mach.abi.argAt 2 s = in1Ptr := (hS.hInit.argAt_setMem 2 _ _).trans hargs0.2.2.1
  have e3 : S.mach.abi.argAt 3 s = a3 := (hS.hInit.argAt_setMem 3 _ _).trans hargs0.2.2.2.1
  have e4 : S.mach.abi.argAt 4 s = workPtr := (hS.hInit.argAt_setMem 4 _ _).trans hargs0.2.2.2.2.1
  have e5 : S.mach.abi.argAt 5 s = a5 := (hS.hInit.argAt_setMem 5 _ _).trans hargs0.2.2.2.2.2
  have hconf : ConformingCall S.mach img 0x400000
      (NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
        #[workLen]) #[in0Bs, in1Bs] inBufs scrBufs s 0x1234 maxNativeStack emp :=
    { matches_inputs := ⟨rfl, fun i =>
        Nat.casesOn i (fun _ => rfl) fun i =>
          Nat.casesOn i (fun _ => rfl) fun i hi =>
            False.elim (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i))) hi)⟩
      matches_scratch := ⟨rfl, fun j =>
        Nat.casesOn j (fun _ => rfl) fun j hj =>
          False.elim (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le j)) hj)⟩
      no_wrap_in := fun _ hb =>
        (List.mem_cons.mp hb).elim (fun h => h ▸ hnw0) fun hb1 =>
          (List.mem_cons.mp hb1).elim (fun h => h ▸ hnw1) fun hn =>
            False.elim (List.not_mem_nil hn)
      no_wrap_scr := fun _ hb =>
        (List.mem_cons.mp hb).elim
          (fun h => h ▸ by dsimp only; rw [hwLen]; exact hnws)
          (fun hn => False.elim (List.not_mem_nil hn))
      abi_wf := hcall.abi_wellFormed_of_dom hdom
      ra_outside := Or.inl (by decide)
      args_in := fun i =>
        Nat.casesOn i (fun _ _ => e0) fun i =>
        Nat.casesOn i (fun _ _ => e1.trans ha1) fun i =>
        Nat.casesOn i (fun _ _ => e2) fun i =>
        Nat.casesOn i (fun _ _ => e3.trans ha3) fun i =>
        Nat.casesOn i (fun _ _ => e4) fun i =>
        Nat.casesOn i (fun _ _ => by
          change S.mach.abi.argAt 5 s = BitVec.ofNat 64 workBs.length
          rw [hwLen]; exact e5.trans ha5) fun i _ h6 =>
          False.elim (Nat.not_lt.mpr
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i))))))) h6)
      stack_pre := hspPre
      mem_sep := hmemMax }
  have hboundLe : cert.bound fn ≤ maxNativeStack := Nat.le_trans (cert.bound_le_max fn) hmax
  obtain ⟨Plo, hShrink⟩ := S.mach.shrink_entryFrame s (S.mach.toAddr 0x1234)
    (cert.bound fn) maxNativeStack hboundLe (by unfold maxNativeStack; decide) stackMem hframeMax
  have hmemBound : (S.mach.abi.T.mach.mem s =⋆
      Eq arenaM ⋆ S.mach.abi.entryFrame s (S.mach.toAddr 0x1234) (cert.bound fn) ⋆ Plo) := by
    rw [hS.hInit.mem_setMem, sep_assoc, sep_iff]
    refine ⟨arenaM, stackMem, rfl, hdisj, rfl, ?_⟩
    fperm hShrink
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left himg.size_lt _) (by decide)
  obtain ⟨hc, hload⟩ := hhost 0x400000 hfit0
  obtain ⟨off, hent, hoff⟩ := himg.entry_ok fn hfn
  obtain ⟨hlbl, _⟩ := hS.hLoaded.entry_label_eq hload hent
  have hev : Eventually (S.mach.abi.T.mach.step (hostOf 0x400000))
      (fun st => S.mach.abi.T.mach.pc st = S.mach.toAddr 0x1234 ∧
        S.mach.abi.retGpr (S.mach.abi.T.mach.data st) = retVal ∧
        ArenaReadsOuts (S.mach.abi.T.mach.mem (S.mach.abi.T.mach.data st)) scrBufs #[] #[])
      (S.mach.abi.T.mach.mkState s
        (S.mach.toAddr ((0x400000 : Int64) + Int64.ofNat off))) := by
    rw [← hlbl]
    exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2, ArenaReadsOuts.empty⟩)
      (hHostEv (hostOf 0x400000) hc (hS.hLoaded.labels_unique hload) s
        (S.mach.toAddr 0x1234) Plo e0 e1 e2 e3 e4 e5 hspPre hmemBound)
  have hspec := S.mach.spec_of_linkedCert (hLoaded := hS.hLoaded) U cert hmax himg hhost hfn hcall
  exact hS.returns_byteSem hspec himg.size_lt hdom hclean hfit0 hload off hent hoff
    inBufs scrBufs s emp hconf hev

/-- Closed host-free x86-64 operational `ByteSteps` `Returns` witness for rejecting header
(`nvArtBytes = [0,0,0,0]`, `rax = 0#64`). -/
public theorem ariscaX64_returns_reject :
    ariscaImg.Returns byteSem "arisca_check_bytes" (ariscaAbi 4096)
      #[nvAigBytes, nvArtBytes] { rc := 0#64 } :=
  returns_linkedCert_slab2In1Scr_inFirst x64BenchOk (U := ariscaUnit) ariscaX64Cert (by decide)
    ariscaImg_ok ariscaImg.loaded arisca_noBareRelLabel List.mem_cons_self
    (arisca_callSpec 4096) ariscaDom_nvReject
    ariscaNvPayload ariscaNvAigPtr ariscaNvArtPtr ariscaNvWorkPtr nvAigLen nvArtLen
    ariscaNvWorkCap 0#64 rfl rfl rfl (by decide) rfl rfl rfl
    fun h hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem =>
      eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩)
        (arisca_check_bytes_reject_nv_host_abi x64BenchAbi ariscaX64Cert ariscaX64_legalSigAll
          h 0 hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem)

/-- Closed host-free x86-64 operational `ByteSteps` `Returns` witness for accepting `2×2` unsigned
multiplier (`nvMul2AigBytes` / `nvMul2ArtBytes`, `rax = 20#64`). -/
public theorem ariscaX64_returns_accept_mul2 :
    ariscaImg.Returns byteSem "arisca_check_bytes" (ariscaAbi 16000)
      #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } :=
  returns_linkedCert_slab2In1Scr_inFirst x64BenchOk (U := ariscaUnit) ariscaX64Cert (by decide)
    ariscaImg_ok ariscaImg.loaded arisca_noBareRelLabel List.mem_cons_self
    (arisca_callSpec 16000) ariscaDom_nvMul2
    nvMul2Payload nvMul2AigPtr nvMul2ArtPtr nvMul2WorkPtr nvMul2AigLen nvMul2ArtLen
    nvMul2WorkCap 20#64 rfl (by rw [nvMul2AigBytes_length]; rfl)
    (by rw [nvMul2AigBytes_length, nvMul2ArtBytes_length]; rfl)
    (by rw [nvMul2AigBytes_length, nvMul2ArtBytes_length]; decide)
    (by rw [nvMul2AigBytes_length]; rfl) (by rw [nvMul2ArtBytes_length]; rfl) rfl
    fun h hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem =>
      eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩)
        (arisca_check_bytes_accept_mul2_abi x64BenchAbi ariscaX64Cert ariscaX64_legalSigAll
          h 0 hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem)

/-- Closed arch-free `NativeProc.Returns` witness for accepting `2×2` unsigned multiplier lifted
from the x86-64 realization. -/
public theorem ariscaProc_x64_returns_accept_mul2 :
    (ariscaProc 16000).Returns #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } :=
  ariscaReal.returns (P := ariscaProc 16000) List.mem_cons_self ariscaDom_nvMul2
    ariscaX64_returns_accept_mul2

/-- Closed arch-free `NativeProc.Returns` witness for rejecting header lifted from the x86-64
realization. -/
public theorem ariscaProc_x64_returns_reject :
    (ariscaProc 4096).Returns #[nvAigBytes, nvArtBytes] { rc := 0#64 } :=
  ariscaReal.returns (P := ariscaProc 4096) List.mem_cons_self ariscaDom_nvReject
    ariscaX64_returns_reject

end LeanQbe.T.Amd64.Examples.NativeAriscaCheck
