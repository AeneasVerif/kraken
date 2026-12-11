/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Spec
import LeanQbe.T.Native.Arena
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertScc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Examples.LeanKernelPrep.Runtime
import LeanQbe.T.Examples.LeanKernelPrep.Ast
import LeanQbe.T.Examples.LeanKernelPrep.Spec
import LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
import LeanQbe.T.Examples.LeanKernelPrep.ProofsBase
import LeanQbe.T.Examples.LeanKernelPrep.Proofs
meta import Lean
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
meta import LeanQbe.T.Examples.LeanKernelPrep.Proofs

/-!
# Closed Host-Free AAPCS64 AArch64 `byteSem` Certificate for C0++ Miniature Lean Kernel

Strictly AArch64 isolated leaf test (`0` `public import`, `0` Amd64/`Kraken.X64` imports,
`<= std3`, `0` `sorry`, `0` `unsafe`):
1. Compiles the 3-chunk mutually recursive C0++ miniature Lean 4 kernel (`tcBudgetMod`:
   Chunk 0 `.acyc [find_type, find]`, Chunk 1 `.recBudgetSCC [whnf, is_def_eq, infer_type]`,
   Chunk 2 `.acyc [check_decl, check_decl_entry, is_def_eq_entry, check_native]`) via
   `compile_linked_budget_scc!` at `maxBound = 8192` (`fuel ≤ 30`).
2. Assembles and validates the closed AAPCS64 AArch64 machine-code image via `arm64_image_check`,
   proves `abiClean`, `noLitAddrProg`, `TcChunksShape`, and lifts `tcCert_checkNative_sem`
   through `arm64Machine.linkedCertScc_native_spec` and `Arm64.Native.spec_byteSem_of_pinned` to a
   host-free `CodeImage.Spec` observing BOTH `obs.rc` AND RAII-restored `Diagnostics` bytes in
   `obs.outs[0][48..63]`.
3. Instantiates concrete closed `CodeImage.Returns` witnesses on AAPCS64 AArch64 `byteSem` for:
   * `Sort 0 : Type 0` (`enabled = 7` restored),
   * mutually recursive delta + beta `idNat Nat.zero : Nat` (`enabled = 7` restored),
   * nested `TRY`-error `TYPE_MISMATCH` (`obs.rc = 0xFFFF000000000005`, `enabled = 7` restored).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanQbeTest.T.LeanKernelPrepArm64Test

open Std Std.ExtHashMap
open LeanQbe.T (Ty Tup TRel Sym Fn BudgetFn BudgetModule Env LinkedCertScc Chunk i64
  legalEnv budgetBound)
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernelPrep.Runtime
open LeanQbe.T.Examples.LeanKernelPrep.Ast
open LeanQbe.T.Examples.LeanKernelPrep.Spec
open LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
open LeanQbe.T.Examples.LeanKernelPrep.Proofs
open scoped LeanQbe.T.FC

-- Arch-isolation guard: zero X64 / Amd64 imports
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "LeanKernelPrepArm64Test leaked X64/Amd64 imports: {x64.toList}"

/-! ## 1. Compile 3-Chunk Budget-SCC Certificate & Closed AAPCS64 AArch64 Machine Image -/

open scoped LeanQbe.T in
compile_linked_budget_scc! tcArm64Cert armTarget armLayout armLegalTarget
  armLabelClean tcBudgetMod 4 (maxBound := tcLinkedMaxBound) (exportBounds := tcExportBounds)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check tcArm64Img := tcArm64Cert.code exports ["lean_kernel_check_native"]

def tcArm64CodeImage : CodeImage := tcArm64Img.image

theorem tcArm64_abiClean : abiClean tcArm64Cert.code = true := by
  t_kernel_rfl

theorem tcArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + tcArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf tcArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

theorem tcArm64_chunksShape : TcChunksShape tcArm64Cert :=
  ⟨_, _, _, _, _, rfl, rfl, rfl⟩

/-! ## 2. Arena Byte-Table Decoding & Scratch Read-Back Helpers -/

private noncomputable def decodeConstList (bs : List UInt8) : List lean__ConstEntry :=
  if h : 32 ≤ bs.length then
    have : (bs.drop 32).length < bs.length := by simp; omega
    lean__ConstEntry.fromBytes (bs.take 32) :: decodeConstList (bs.drop 32)
  else []
termination_by bs.length

private theorem decodeConstList_flatMap (cs : List lean__ConstEntry) :
    decodeConstList (cs.flatMap lean__ConstEntry.toBytes) = cs := by
  induction cs with
  | nil => simp [decodeConstList]
  | cons c rest ih =>
    have hlen : c.toBytes.length = 32 := c.toBytes_length
    have h32 : 32 ≤ (c.toBytes ++ rest.flatMap lean__ConstEntry.toBytes).length := by
      simp [hlen]
    rw [List.flatMap_cons, decodeConstList, dif_pos h32,
      List.take_left' hlen, List.drop_left' hlen, lean__ConstEntry.fromBytes_toBytes, ih]

private theorem decodeConstList_props (bs : List UInt8) (hmod : bs.length % 32 = 0) :
    (decodeConstList bs).flatMap lean__ConstEntry.toBytes = bs ∧
    32 * (decodeConstList bs).length = bs.length := by
  induction hn : bs.length using Nat.strongRecOn generalizing bs with
  | _ n ih =>
    unfold decodeConstList
    by_cases h32 : 32 ≤ bs.length
    · rw [dif_pos h32]
      have hdropLt : (bs.drop 32).length < n := by simp [hn]; omega
      have hdropMod : (bs.drop 32).length % 32 = 0 := by simp; omega
      obtain ⟨hfm, hlen⟩ := ih (bs.drop 32).length hdropLt (bs.drop 32) hdropMod rfl
      have htb : (lean__ConstEntry.fromBytes (bs.take 32)).toBytes = bs.take 32 :=
        lean__ConstEntry.toBytes_fromBytes (bs.take 32) (by simp; omega)
      refine ⟨by simp only [List.flatMap_cons, htb, hfm, List.take_append_drop], ?_⟩
      simp only [List.length_cons, List.length_drop] at hlen ⊢; omega
    · rw [dif_neg h32]
      have h0 : bs.length = 0 := by omega
      cases bs with
      | nil => simp [decodeConstList, decodeNodeList]
      | cons _ _ => simp at h0

private noncomputable def decodeNodeList (bs : List UInt8) : List lean__ExprNode :=
  if h : 32 ≤ bs.length then
    have : (bs.drop 32).length < bs.length := by simp; omega
    lean__ExprNode.fromBytes (bs.take 32) :: decodeNodeList (bs.drop 32)
  else []
termination_by bs.length

private theorem decodeNodeList_flatMap (ns : List lean__ExprNode) :
    decodeNodeList (ns.flatMap lean__ExprNode.toBytes) = ns := by
  induction ns with
  | nil => simp [decodeNodeList]
  | cons n rest ih =>
    have hlen : n.toBytes.length = 32 := n.toBytes_length
    have h32 : 32 ≤ (n.toBytes ++ rest.flatMap lean__ExprNode.toBytes).length := by
      simp [hlen]
    rw [List.flatMap_cons, decodeNodeList, dif_pos h32,
      List.take_left' hlen, List.drop_left' hlen, lean__ExprNode.fromBytes_toBytes, ih]

private theorem decodeNodeList_props (bs : List UInt8) (hmod : bs.length % 32 = 0) :
    (decodeNodeList bs).flatMap lean__ExprNode.toBytes = bs ∧
    32 * (decodeNodeList bs).length = bs.length := by
  induction hn : bs.length using Nat.strongRecOn generalizing bs with
  | _ n ih =>
    unfold decodeNodeList
    by_cases h32 : 32 ≤ bs.length
    · rw [dif_pos h32]
      have hdropLt : (bs.drop 32).length < n := by simp [hn]; omega
      have hdropMod : (bs.drop 32).length % 32 = 0 := by simp; omega
      obtain ⟨hfm, hlen⟩ := ih (bs.drop 32).length hdropLt (bs.drop 32) hdropMod rfl
      have htb : (lean__ExprNode.fromBytes (bs.take 32)).toBytes = bs.take 32 :=
        lean__ExprNode.toBytes_fromBytes (bs.take 32) (by simp; omega)
      refine ⟨by simp only [List.flatMap_cons, htb, hfm, List.take_append_drop], ?_⟩
      simp only [List.length_cons, List.length_drop] at hlen ⊢; omega
    · rw [dif_neg h32]
      have h0 : bs.length = 0 := by omega
      cases bs with
      | nil => simp [decodeConstList, decodeNodeList]
      | cons _ _ => simp at h0

private noncomputable def kernelNativePost (packedReq : UInt64) : NativePost :=
  fun ins obs =>
    let cs := decodeConstList (ins.getD 0 [])
    let nodes := decodeNodeList (ins.getD 1 [])
    let res := checkNative cs nodes packedReq.toBitVec
    obs.rc = res.1 ∧
    obs.outs.size = 1 ∧
    (obs.outs.getD 0 []).length = 64 ∧
    (obs.outs.getD 0 []).drop 48 = res.2.toBytes ∧
    res.2.enabled = BitVec.setWidth 32 ((packedReq.toBitVec >>> 24) &&& 0xFF#64)

private theorem work64_loadBytes (pWork : BitVec 64)
    (env : lean__Environment) (lctx : lean__LocalCtx) (diag' : lean__Diagnostics)
    (F : Mem 64 → Prop) (m' : Mem 64)
    (hm : (Eq (env.At pWork) ⋆ Eq (lctx.At (pWork + 32#64)) ⋆
      DiagAt (pWork + 48#64) diag' ⋆ F) m') :
    let outBs : List UInt8 := env.toBytes ++ lctx.toBytes ++ diag'.toBytes
    outBs.length = 64 ∧
    outBs.drop 48 = diag'.toBytes ∧
    m'.loadBytes pWork 64 = some outBs := by
  intro outBs
  have heLen : env.toBytes.length = 32 := env.toBytes_length
  have hlLen : lctx.toBytes.length = 16 := lctx.toBytes_length
  have hdLen : diag'.toBytes.length = 16 := diag'.toBytes_length
  have houtLen : outBs.length = 64 := by
    simp [outBs, List.length_append, heLen, hlLen, hdLen]
  have houtDrop : outBs.drop 48 = diag'.toBytes := by
    have h48 : (env.toBytes ++ lctx.toBytes).length = 48 := by
      simp [List.length_append, heLen, hlLen]
    dsimp only [outBs]
    exact List.drop_left' h48
  have hAtOut : Eq (outBs.At pWork) =
      (Eq (env.At pWork) ⋆ Eq (lctx.At (pWork + 32#64)) ⋆ Eq (diag'.At (pWork + 48#64))) := by
    have h48 : (env.toBytes ++ lctx.toBytes).length = 48 := by
      simp [List.length_append, heLen, hlLen]
    have h1 := Mem.At_append_sep env.toBytes lctx.toBytes pWork (by omega)
    rw [heLen] at h1
    have h2 := Mem.At_append_sep (env.toBytes ++ lctx.toBytes) diag'.toBytes pWork (by omega)
    rw [h48] at h2
    dsimp only [outBs, lean__Environment.At, lean__LocalCtx.At, lean__Diagnostics.At]
    rw [h2, h1]
  have hmOut : (Eq (outBs.At pWork) ⋆ F) m' := by
    rw [hAtOut]; unfold DiagAt at hm; framecalc
  have hld := LeanQbe.T.loadBytes_sep_At (a := pWork) (bs := outBs) (by omega) hmOut
  rw [houtLen] at hld
  exact ⟨houtLen, houtDrop, hld⟩

/-! ## 3. Closed Host-Free AAPCS64 AArch64 `byteSem` `CodeImage.Spec` & `Returns` -/

private theorem tcArm64_pinned_spec (packedReq : UInt64)
    (hfuel : ((packedReq.toBitVec >>> 16) &&& 0xFF#64).toNat ≤ tcMaxFuel) :
    tcArm64Img.image.Spec (pinnedSem (imageHostOf tcArm64Img.core)) (kernelNativeDom packedReq)
      "lean_kernel_check_native" (kernelNativeAbi packedReq) (kernelNativePost packedReq) := by
  have himg : ImageOk tcArm64Img.image ["lean_kernel_check_native"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat tcArm64Img.core)
  have hent := himg.entry_ok "lean_kernel_check_native" List.mem_cons_self
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + tcArm64Img.image.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt; change 0x400000 + tcArm64Img.image.text.size < 2 ^ 64; omega
  have hwfImg : tcArm64Img.image.WellFormed (pinnedSem (imageHostOf tcArm64Img.core))
      "lean_kernel_check_native" (kernelNativeAbi packedReq) :=
    ⟨(arm64LoadedOk ArmXmlKrakenDecodeRel).arch_eq (tcArm64Img.hosts _ hfit0).2, hent,
      kernelNativeAbi_scratchWellFormed packedReq⟩
  let fnNative : Fn := tcBudgetMod.toModule.fns[8]'(by decide)
  have hfnMem : fnNative ∈ tcBudgetMod.toModule.fns := List.getElem_mem _
  have hboundLe : tcArm64Cert.bound fnNative.name ≤ maxNativeStack :=
    Nat.le_trans (tcArm64Cert.bound_le_max _) (by unfold tcLinkedMaxBound maxNativeStack; omega)
  refine arm64Machine.linkedCertScc_native_spec (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    tcArm64Cert
    (fun base hfit => ⟨(tcArm64Img.hosts base hfit).2, (tcArm64Img.hosts base hfit).1⟩)
    tcBudgetMod_fns_wf hfnMem hboundLe (by unfold maxNativeStack; omega)
    hwfImg (fun _ hdom => kernelNativeAbi_wellFormed_of_dom packedReq hdom)
    (fun _ hdom => conformingCall_of_dom arm64Machine himg.size_lt hent (Nat.zero_le _) hdom)
    rfl ?_
  intro baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
  have hdomP : ins.size = 2 ∧
      (ins.getD 0 []).length % 32 = 0 ∧
      (ins.getD 1 []).length % 32 = 0 ∧
      (ins.toList.map List.length).sum + 64 ≤ maxNativeArenaBytes := by
    unfold kernelNativeDom NativeAbi.guardDom at hdom
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdom
    rcases hdom with ⟨_, ⟨⟨⟨hsz, hm0⟩, hm1⟩, hsum⟩⟩
    have hg0 : ins[0]? = some (ins.getD 0 []) := by
      simp [Array.getElem?_eq_getElem (by omega : 0 < ins.size), Array.getD]
    have hg1 : ins[1]? = some (ins.getD 1 []) := by
      simp [Array.getElem?_eq_getElem (by omega : 1 < ins.size), Array.getD]
    rw [hg0] at hm0; rw [hg1] at hm1
    exact ⟨hsz, by simpa using hm0, by simpa using hm1, hsum⟩
  rcases hdomP with ⟨hinsSz, hmod0, hmod1, hsum⟩
  rcases hconf.matches_inputs with ⟨hinLen, hinGet⟩
  rcases hconf.matches_scratch with ⟨hscrLen, hscrGet⟩
  have hinLen2 : inBufs.length = 2 := hinLen.trans hinsSz
  have hscrLen1 : scrBufs.length = 1 := hscrLen
  match hIB : inBufs, hSB : scrBufs with
  | [(pConsts, bsC), (pNodes, bsN)], [(pWork, bsW)] =>
    have hbsC : bsC = ins.getD 0 [] := by
      have h0 := hinGet 0 (by omega)
      simp only [hIB, List.getElem_cons_zero] at h0
      simp [Array.getD, show 0 < ins.size by omega, h0]
    have hbsN : bsN = ins.getD 1 [] := by
      have h1 := hinGet 1 (by omega)
      simp only [hIB, List.getElem_cons_succ, List.getElem_cons_zero] at h1
      simp [Array.getD, show 1 < ins.size by omega, h1]
    have hbsW : bsW = List.replicate 64 0 := by
      have h0 := hscrGet 0 (by decide)
      simpa [hSB, kernelNativeAbi, NativeAbi.ofArgs] using h0
    have hsum2 : bsC.length + bsN.length + 64 ≤ maxNativeArenaBytes := by
      have htoList : ins.toList = [ins[0]'(by omega), ins[1]'(by omega)] := by
        cases ins with | mk l =>
        simp only [Array.size_mk] at hinsSz
        rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hinsSz ⊢
      rw [htoList] at hsum
      have h0eq : bsC = ins[0]'(by omega) := by
        simpa [Array.getD, show 0 < ins.size by omega] using hbsC
      have h1eq : bsN = ins[1]'(by omega) := by
        simpa [Array.getD, show 1 < ins.size by omega] using hbsN
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      rw [h0eq, h1eq]; omega
    let cs := decodeConstList bsC
    let nodes := decodeNodeList bsN
    obtain ⟨hcsBytes, hcsLen⟩ := decodeConstList_props bsC (hbsC ▸ hmod0)
    obtain ⟨hndBytes, hndLen⟩ := decodeNodeList_props bsN (hbsN ▸ hmod1)
    have hfitC : 32 * cs.length < 2 ^ 64 := by unfold maxNativeArenaBytes at hsum2; omega
    have hfitN : 32 * nodes.length < 2 ^ 64 := by unfold maxNativeArenaBytes at hsum2; omega
    have hargs : armTarget.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
        (pConsts, BitVec.ofNat 64 bsC.length, pNodes, BitVec.ofNat 64 bsN.length,
         pWork, packedReq.toBitVec, ()) s := by
      simpa [kernelNativeAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg,
        hIB, hSB] using hconf.argsIn_nativeArgs (kernelNativeAbi_scratchWellFormed packedReq)
    have hmPre : (ConstTableAt pConsts cs ⋆ ExprDagAt pNodes nodes ⋆ region pWork 64 ⋆ emp) m := by
      simp only [hIB, hSB, arenaMem] at hm
      have hCeq : Eq (bsC.At pConsts) = ConstTableAt pConsts cs := by
        unfold ConstTableAt; rw [hcsBytes]; rfl
      have hNeq : Eq (bsN.At pNodes) = ExprDagAt pNodes nodes := by
        unfold ExprDagAt; rw [hndBytes]; rfl
      have hWreg : ∀ mw, Eq (bsW.At pWork) mw → region pWork 64 mw := by
        intro mw hmw; rw [← hmw]; exact ⟨bsW, by simp [hbsW], rfl⟩
      rw [hCeq, hNeq] at hm
      have hm1 : (ConstTableAt pConsts cs ⋆ ExprDagAt pNodes nodes ⋆
          Eq (bsW.At pWork) ⋆ emp) m := by framecalc
      exact sep_mono_r (sep_mono_r (sep_mono hWreg)) hm1
    have hcBv : (BitVec.ofNat 64 bsC.length).toNat = 32 * cs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hcsLen]
    have hnBv : (BitVec.ofNat 64 bsN.length).toNat = 32 * nodes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hndLen]
    refine ⟨(pConsts, BitVec.ofNat 64 bsC.length, pNodes, BitVec.ofNat 64 bsN.length,
        pWork, packedReq.toBitVec, ()), hargs,
      [i64, i64, i64, i64, i64, i64], [i64], rfl, rfl,
      (pConsts, BitVec.ofNat 64 bsC.length, pNodes, BitVec.ofNat 64 bsN.length,
        pWork, packedReq.toBitVec, ()),
      fun rv m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(pWork, bsW)] (kernelNativeAbi packedReq).outs outs ∧
        kernelNativePost packedReq ins ⟨rv.1, outs⟩,
      fun _ _ _ _ => False,
      rfl, ?_, fun _ _ _ _ h => h,
      ⟨rfl, rfl, rfl, tcCert_checkNative_sem tcArm64Cert tcArm64_chunksShape tcMaxFuel (Nat.le_refl _)
        (pConsts, BitVec.ofNat 64 bsC.length, pNodes, BitVec.ofNat 64 bsN.length,
          pWork, packedReq.toBitVec, ()) m _ _
        ⟨hfuel, cs, nodes, emp, hcBv, hnBv, hfitC, hfitN, hmPre, ?_⟩⟩⟩
    · rintro ⟨rv, ⟨⟩⟩ m' ⟨⟨v, ⟨⟩⟩, h1, outs, hreads, hpost⟩
      have hv : v = rv := (Prod.ext_iff.mp h1).1
      subst hv
      exact ⟨v, outs, rfl, hreads, hpost⟩
    · intro env lctx m' ⟨hEnEq, hm'⟩
      have hmRearr : (Eq (env.At pWork) ⋆ Eq (lctx.At (pWork + 32#64)) ⋆
          DiagAt (pWork + 48#64) (checkNative cs nodes packedReq.toBitVec).2 ⋆
          (ConstTableAt pConsts cs ⋆ ExprDagAt pNodes nodes ⋆ emp)) m' := by framecalc
      obtain ⟨houtLen, houtDrop, hld⟩ :=
        work64_loadBytes pWork env lctx (checkNative cs nodes packedReq.toBitVec).2 _ m' hmRearr
      let outBs : List UInt8 := env.toBytes ++ lctx.toBytes ++
        (checkNative cs nodes packedReq.toBitVec).2.toBytes
      refine ⟨#[outBs], ArenaReadsOuts.singleton (j := 0) (len := 64) (bs := outBs)
        (by simpa using hld), ?_⟩
      dsimp only [kernelNativePost]
      rw [← hbsC, ← hbsN]
      exact ⟨rfl, rfl, houtLen, houtDrop, hEnEq⟩
  | [], _ | [_], _ | _ :: _ :: _ :: _, _ => simp at hinLen2
  | [_, _], [] | [_, _], _ :: _ :: _ => simp at hscrLen1

/-- **Closed Host-Free AAPCS64 AArch64 `byteSem` Spec for the C0++ Miniature Lean 4 Kernel**
(`∀ packedReq` with `fuel ≤ 30` and ALL valid `(ConstEntry[], ExprNode[])` input tables, proving
exact functional equivalence to `Spec.checkNative` AND exact RAII `Diagnostics.enabled`
restoration in `obs.outs[0][48..63]`). -/
theorem tc_arm64_byteSem_spec (packedReq : UInt64)
    (hfuel : ((packedReq.toBitVec >>> 16) &&& 0xFF#64).toNat ≤ tcMaxFuel) :
    tcArm64CodeImage.Spec byteSem (kernelNativeDom packedReq)
      "lean_kernel_check_native" (kernelNativeAbi packedReq) (kernelNativePost packedReq) := by
  have himg : ImageOk tcArm64Img.image ["lean_kernel_check_native"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat tcArm64Img.core)
  exact spec_byteSem_of_pinned himg.size_lt tcArm64_noLitAddr (tcArm64_pinned_spec packedReq hfuel)

/-! ## 4. Concrete Closed AAPCS64 AArch64 `byteSem` `CodeImage.Returns` Witnesses -/

private def sampleNativeConsts : List lean__ConstEntry := [
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 0#8,
    name_raw := 1#64, type_raw := mkSort 0x100#64, val_raw := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 0#8,
    name_raw := 2#64, type_raw := mkNode 0, val_raw := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 1#8,
    name_raw := 3#64, type_raw := mkNode 2, val_raw := mkNode 3 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 0#8,
    name_raw := 6#64, type_raw := mkSort 0#64, val_raw := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 2#8,
    name_raw := 7#64, type_raw := mkNode 6, val_raw := 0#64 }
]

private def sampleNativeNodes : List lean__ExprNode := [
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 4#8, a0 := 1#64, a1 := 0#64, a2 := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 4#8, a0 := 2#64, a1 := 0#64, a2 := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 7#8, a0 := mkNode 0, a1 := mkNode 0, a2 := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 6#8, a0 := mkNode 0, a1 := mkBVar 0#64, a2 := mkNode 2 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 4#8, a0 := 3#64, a1 := 0#64, a2 := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 5#8, a0 := mkNode 4, a1 := mkNode 1, a2 := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 4#8, a0 := 6#64, a1 := 0#64, a2 := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 4#8, a0 := 7#64, a1 := 0#64, a2 := 0#64 },
  { m_rc := 0#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 5#8, a0 := mkNode 4, a1 := mkNode 7, a2 := 0#64 }
]

private noncomputable def sampleNativeInputs : NativeInputs :=
  #[sampleNativeConsts.flatMap lean__ConstEntry.toBytes,
    sampleNativeNodes.flatMap lean__ExprNode.toBytes]

private theorem sampleNativeInputs_dom (req : UInt64) :
    kernelNativeDom req sampleNativeInputs = true := by
  have hcLen : (sampleNativeConsts.flatMap lean__ConstEntry.toBytes).length = 160 := by
    simp [sampleNativeConsts, List.flatMap_cons, List.length_append,
      lean__ConstEntry.toBytes_length]
  have hnLen : (sampleNativeNodes.flatMap lean__ExprNode.toBytes).length = 288 := by
    simp [sampleNativeNodes, List.flatMap_cons, List.length_append,
      lean__ExprNode.toBytes_length]
  unfold kernelNativeDom NativeAbi.guardDom kernelNativeAbi NativeAbi.ofArgs
  simp [sampleNativeInputs, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
    maxNativeArenaBytes, hcLen, hnLen]

private def reqSort0 : UInt64 :=
  (packNativeReq 200#16 20#8 7#8 (BitVec.setWidth 32 (mkSort 0#64))).toNat.toUInt64

private def reqAppIdZero : UInt64 :=
  (packNativeReq 201#16 20#8 7#8 (BitVec.setWidth 32 (mkNode 5))).toNat.toUInt64

private def reqTypeMismatch : UInt64 :=
  (packNativeReq 202#16 20#8 7#8 (BitVec.setWidth 32 (mkNode 8))).toNat.toUInt64

/-- Closed AAPCS64 AArch64 `byteSem` witness: `check_decl (Sort 0) = ok (Type 0)` with RAII
`enabled = 7` restored in `obs.outs[0][48..63]`. -/
theorem tc_arm64_sort0_returns :
    ∃ obs, tcArm64CodeImage.Returns byteSem "lean_kernel_check_native"
        (kernelNativeAbi reqSort0) sampleNativeInputs obs ∧
      obs.rc = mkSort 0x100#64 ∧
      (obs.outs.getD 0 []).drop 48 =
        ({ enabled := 7#32, checks := 3#32, last_err := 0#64 } : lean__Diagnostics).toBytes := by
  obtain ⟨obs, hret, hrc, _, _, hdiag, _⟩ :=
    CodeImage.exists_returns_of_spec (tc_arm64_byteSem_spec reqSort0 (by decide))
      (sampleNativeInputs_dom reqSort0)
  have hdec0 : decodeConstList (sampleNativeInputs.getD 0 []) = sampleNativeConsts := by
    simpa [sampleNativeInputs] using decodeConstList_flatMap sampleNativeConsts
  have hdec1 : decodeNodeList (sampleNativeInputs.getD 1 []) = sampleNativeNodes := by
    simpa [sampleNativeInputs] using decodeNodeList_flatMap sampleNativeNodes
  rw [hdec0, hdec1] at hrc hdiag
  refine ⟨obs, hret, ?_, ?_⟩
  · simpa [show (checkNative sampleNativeConsts sampleNativeNodes reqSort0.toBitVec).1 =
      mkSort 0x100#64 by decide] using hrc
  · simpa [show (checkNative sampleNativeConsts sampleNativeNodes reqSort0.toBitVec).2 =
      ({ enabled := 7#32, checks := 3#32, last_err := 0#64 } : lean__Diagnostics) by decide] using
      hdiag

/-- Closed AAPCS64 AArch64 `byteSem` witness: mutually recursive delta+beta `idNat Nat.zero : Nat`
with RAII `enabled = 7` restored in `obs.outs[0][48..63]`. -/
theorem tc_arm64_appIdZero_returns :
    ∃ obs, tcArm64CodeImage.Returns byteSem "lean_kernel_check_native"
        (kernelNativeAbi reqAppIdZero) sampleNativeInputs obs ∧
      obs.rc = mkNode 0 ∧
      ((obs.outs.getD 0 []).drop 48).take 4 =
        (({ enabled := 7#32, checks := 0#32, last_err := 0#64 } :
          lean__Diagnostics).toBytes).take 4 := by
  obtain ⟨obs, hret, hrc, _, _, hdiag, _⟩ :=
    CodeImage.exists_returns_of_spec (tc_arm64_byteSem_spec reqAppIdZero (by decide))
      (sampleNativeInputs_dom reqAppIdZero)
  have hdec0 : decodeConstList (sampleNativeInputs.getD 0 []) = sampleNativeConsts := by
    simpa [sampleNativeInputs] using decodeConstList_flatMap sampleNativeConsts
  have hdec1 : decodeNodeList (sampleNativeInputs.getD 1 []) = sampleNativeNodes := by
    simpa [sampleNativeInputs] using decodeNodeList_flatMap sampleNativeNodes
  rw [hdec0, hdec1] at hrc hdiag
  refine ⟨obs, hret, ?_, ?_⟩
  · simpa [show (checkNative sampleNativeConsts sampleNativeNodes reqAppIdZero.toBitVec).1 =
      mkNode 0 by decide] using hrc
  · rw [hdiag]
    have hEq : (checkNative sampleNativeConsts sampleNativeNodes reqAppIdZero.toBitVec).2.enabled =
        7#32 := by decide
    have hS := lean__Diagnostics.slice_enabled
      (checkNative sampleNativeConsts sampleNativeNodes reqAppIdZero.toBitVec).2
    have hS0 := lean__Diagnostics.slice_enabled
      ({ enabled := 7#32, checks := 0#32, last_err := 0#64 } : lean__Diagnostics)
    simp only [List.drop_zero] at hS hS0
    rw [hS, hS0, hEq]

/-- Closed AAPCS64 AArch64 `byteSem` witness: nested `TRY`-error `TYPE_MISMATCH` (`err 5`) proving
RAII `ScopedDiagnostics` STILL restores `enabled = 7` on early error unwind! -/
theorem tc_arm64_typeMismatch_raii_returns :
    ∃ obs, tcArm64CodeImage.Returns byteSem "lean_kernel_check_native"
        (kernelNativeAbi reqTypeMismatch) sampleNativeInputs obs ∧
      obs.rc = 0xFFFF000000000005#64 ∧
      ((obs.outs.getD 0 []).drop 48).take 4 =
        (({ enabled := 7#32, checks := 0#32, last_err := 0#64 } :
          lean__Diagnostics).toBytes).take 4 := by
  obtain ⟨obs, hret, hrc, _, _, hdiag, _⟩ :=
    CodeImage.exists_returns_of_spec (tc_arm64_byteSem_spec reqTypeMismatch (by decide))
      (sampleNativeInputs_dom reqTypeMismatch)
  have hdec0 : decodeConstList (sampleNativeInputs.getD 0 []) = sampleNativeConsts := by
    simpa [sampleNativeInputs] using decodeConstList_flatMap sampleNativeConsts
  have hdec1 : decodeNodeList (sampleNativeInputs.getD 1 []) = sampleNativeNodes := by
    simpa [sampleNativeInputs] using decodeNodeList_flatMap sampleNativeNodes
  rw [hdec0, hdec1] at hrc hdiag
  refine ⟨obs, hret, ?_, ?_⟩
  · simpa [show (checkNative sampleNativeConsts sampleNativeNodes reqTypeMismatch.toBitVec).1 =
      0xFFFF000000000005#64 by decide] using hrc
  · rw [hdiag]
    have hEq : (checkNative sampleNativeConsts sampleNativeNodes reqTypeMismatch.toBitVec).2.enabled =
        7#32 := by decide
    have hS := lean__Diagnostics.slice_enabled
      (checkNative sampleNativeConsts sampleNativeNodes reqTypeMismatch.toBitVec).2
    have hS0 := lean__Diagnostics.slice_enabled
      ({ enabled := 7#32, checks := 0#32, last_err := 0#64 } : lean__Diagnostics)
    simp only [List.drop_zero] at hS hS0
    rw [hS, hS0, hEq]

#assert_std3 LeanQbeTest.T.LeanKernelPrepArm64Test.tcArm64CodeImage
#assert_std3 LeanQbeTest.T.LeanKernelPrepArm64Test.tcArm64_abiClean
#assert_std3 LeanQbeTest.T.LeanKernelPrepArm64Test.tcArm64_noLitAddr
#assert_std3 LeanQbeTest.T.LeanKernelPrepArm64Test.tcArm64_chunksShape
#assert_std3 LeanQbeTest.T.LeanKernelPrepArm64Test.tc_arm64_byteSem_spec
#assert_std3 LeanQbeTest.T.LeanKernelPrepArm64Test.tc_arm64_sort0_returns
#assert_std3 LeanQbeTest.T.LeanKernelPrepArm64Test.tc_arm64_appIdZero_returns
#assert_std3 LeanQbeTest.T.LeanKernelPrepArm64Test.tc_arm64_typeMismatch_raii_returns

end LeanQbeTest.T.LeanKernelPrepArm64Test
