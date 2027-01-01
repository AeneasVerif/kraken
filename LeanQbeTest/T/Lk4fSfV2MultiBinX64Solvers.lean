/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.RealizeRo
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.MainCertProof
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeCec.Check0
import LeanQbe.T.Amd64.AriscaCert
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
import LeanQbe.T.Examples.Cec.Build.HybHelpers
import LeanQbe.T.Examples.Cec.Build.Amd64.Linked
import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
import LeanQbe.T.Examples.Native.CecFrontDoorProc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Native.CecFrontDoorProc
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Deduplicated 6-Solver Native Binary Certs & Lifters (`Lk4fSfV2MultiBinX64Solvers`)

Packages the `+116` deduplicated x86-64 solver functions appended after `bvSolveNativeCert`
(`cecCore` `39` + `cecFdPair` `20` + `cecFdWrap` `1` + `ariscaDedup` `44` + `lrat` `8` + `order`
`4` = `116` tail fns; `483 + 116 = 599` total verified 3-`ByteArray` solver fns, all `≤ 4096 B`)
with `abiClean`, `noBareRelLabelProg`, and the closed `CodeSpecOk` lifter over `multi6VerifiedBins`.

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `unsafe`, `0` `maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers

open _root_.Std
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples LeanQbe.T.Amd64.AriscaCert LeanQbe.T.Amd64.LratBytes
open LeanQbe.T.Examples.Native.NativeBvSolveProc LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.CecProc LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Native.AriscaCheck LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Full LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Cec.Src.Module LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Build.HybHelpers LeanQbe.T.Examples.Cec.Build.Amd64
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Arisca.Src.Module LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2MultiBinX64Solvers"

-- Single 1-fn wrapper cert for `cec_fd_check_bytes` (avoids uncached 540-fn `NativeCecFd`).
open scoped LeanQbe.T in
linked_seg_cert! mbCecFdWrapCert
  x64Target x64Layout x64LegalTarget x64LabelClean cecFdWrapMod (hints := live)
  (ext := [(("cec_check_aiger_pair", [i64, i64, i64], [i64]), 2120)])
  (maxBound := 4096) (chunkSize := 1)

private noncomputable def mbAriscaDedupChunks :
    List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  ariscaX64Cert.chunks.take 3 ++ ariscaX64Cert.chunks.drop 4

private def mbAriscaDedupExt0 : List (SigEntry × Nat) :=
  [(("u64_mul128", [i64, i64], [i64, i64]), 0)]

private noncomputable def mbAriscaDedupCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      ariscaDedupMod mbAriscaDedupExt0 [] 0 2048 where
  chunks := mbAriscaDedupChunks
  linkCheck := by
    apply checkLinkList_of_checkChunksExt _ (by t_kernel_rfl)
    exact checkChunksExt_dropAt_of_chunks ariscaX64Cert.chunks 3 (by decide)
      (checkLinkList_parts ariscaX64Cert.linkCheck).1
      (List.nodup_append.mp (checkLinkList_parts ariscaX64Cert.linkCheck).2.2.2.1).1
      mbAriscaDedupExt0 (by t_kernel_rfl)
  fns_eq := by
    dsimp only [ariscaDedupMod, mbAriscaDedupChunks]
    rw [take_drop_chunksFns_eq (k := 3) (by t_kernel_rfl), ← ariscaX64Cert.fns_eq]
    exact arisca_filter_u64_mul128
  supportsAll := fun f hf => ariscaX64Cert.supportsAll f (List.mem_filter.mp hf).1
  maxBound_le := chunksMaxBound_dropAt_le ariscaX64Cert.chunks 3 ariscaX64Cert.maxBound_le

private noncomputable def mbOrderCleanCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean ordC0CleanMod [] [] 0 2048 where
  chunks := NativeGrindLinarith.orderCert.chunks
  linkCheck := NativeGrindLinarith.orderCert.linkCheck
  fns_eq := NativeGrindLinarith.orderCert.fns_eq
  supportsAll := NativeGrindLinarith.orderCert.supportsAll
  maxBound_le := NativeGrindLinarith.orderCert.maxBound_le

public section

/-- Deduplicated `+116` solver tail functions appended after `bvSolveBufUnit.mod.fns` (`cecCore`
`39` + `cecFdPair` `20` + `cecFdWrap` `1` + `ariscaDedup` `44` + `lrat` `8` + `order` `4`). -/
def lkSfV2MultiSolverTailFns : List Fn :=
  cecCoreModule.fns ++ cecFrontDoorPairModule.fns ++ cecFdWrapMod.fns ++
    ariscaDedupFns ++ lratBytesModule.fns ++ ordC0_module.fns

/-- Deduplicated `599`-fn multi-binary solver list (`bvSolve` `483` + `+116` tail fns). -/
def lkSfV2MultiSolverFns : List Fn :=
  bvSolveBufUnit.mod.fns ++ lkSfV2MultiSolverTailFns

/-- Concrete list of the `+116` solver tail function names (literal list for instant `t_kernel_rfl`
and `FastStrBst` checking without unfolding solver ASTs). -/
@[expose] def lkSfV2MultiSolverTailNames : List String := by_elab
  return Lean.toExpr
    (cecCoreModule.fns.map Fn.name ++ cecFrontDoorPairModule.fns.map Fn.name ++
      cecFdWrapMod.fns.map Fn.name ++ ariscaDedupFns.map Fn.name ++
      lratBytesModule.fns.map Fn.name ++ ordC0_module.fns.map Fn.name)

theorem lkSfV2MultiSolverTailFns_map_name :
    lkSfV2MultiSolverTailFns.map Fn.name = lkSfV2MultiSolverTailNames := by
  dsimp only [lkSfV2MultiSolverTailFns]
  simp only [List.map_append]
  t_kernel_rfl

theorem lkSfV2MultiSolverFns_map_name :
    lkSfV2MultiSolverFns.map Fn.name =
      NativeBvSolve.bvSolveNativeCert.bounds.map Prod.fst ++ lkSfV2MultiSolverTailNames := by
  dsimp only [lkSfV2MultiSolverFns]
  rw [List.map_append, ← NativeBvSolve.bvSolveNativeCert.bounds_names,
    lkSfV2MultiSolverTailFns_map_name]

theorem lkSfV2MultiSolverFns_length : lkSfV2MultiSolverFns.length = 599 := by
  have hlen : (NativeBvSolve.bvSolveNativeCert.bounds.map Prod.fst ++
      lkSfV2MultiSolverTailNames).length = 599 := by t_kernel_rfl
  have hm := congrArg List.length lkSfV2MultiSolverFns_map_name
  simp only [List.length_map] at hm; omega

/-- Complete `+116`-fn x86-64 directive tail (`cecCore` + `cecFdPair` + `cecFdWrap` + `ariscaDedup`
+ `lrat` + `order`) appended right after `lkSfV2KissatAllX64Code`. -/
noncomputable def lkSfV2MultiSolverTailCode : List x64Target.Directive :=
  Core.cecCoreLC.code ++ FrontDoor.cecFdLC.code ++ mbCecFdWrapCert.code ++
    mbAriscaDedupCert.code ++ lratCert.code ++ NativeGrindLinarith.orderCert.code

private theorem mb_cecCoreLC_code_eq :
    Core.cecCoreLC.code = NativeCec.ds52 ++ NativeCec.ds53 := by
  have hch : Core.cecCoreLC.chunks = Core.cert.chunks.take 20 ++ Core.cert.chunks.drop 20 := by
    change SegChunks.allChunks [Core.cert] = _
    simp only [SegChunks.allChunks, List.append_nil, List.take_append_drop]
  change chunksCode Core.cecCoreLC.chunks = _; rw [hch, SegChunks.chunksCode_append]; rfl

private noncomputable def mbArD0 : Kraken.X64.Program := chunksCode (mbAriscaDedupChunks.take 8)
private noncomputable def mbArD1 : Kraken.X64.Program :=
  chunksCode ((mbAriscaDedupChunks.drop 8).take 8)
private noncomputable def mbArD2 : Kraken.X64.Program :=
  chunksCode ((mbAriscaDedupChunks.drop 16).take 8)
private noncomputable def mbArD3 : Kraken.X64.Program :=
  chunksCode ((mbAriscaDedupChunks.drop 24).take 8)
private noncomputable def mbArD4 : Kraken.X64.Program :=
  chunksCode ((mbAriscaDedupChunks.drop 32).take 8)
private noncomputable def mbArD5 : Kraken.X64.Program := chunksCode (mbAriscaDedupChunks.drop 40)

private theorem mb_ariscaDedup_code_split :
    mbAriscaDedupCert.code =
      mbArD0 ++ mbArD1 ++ mbArD2 ++ mbArD3 ++ mbArD4 ++ mbArD5 := by
  have hch :
      mbAriscaDedupChunks.take 8 ++
      ((mbAriscaDedupChunks.drop 8).take 8 ++
      ((mbAriscaDedupChunks.drop 16).take 8 ++
      ((mbAriscaDedupChunks.drop 24).take 8 ++
      ((mbAriscaDedupChunks.drop 32).take 8 ++ mbAriscaDedupChunks.drop 40)))) =
      mbAriscaDedupChunks := by
    have hd : ∀ (k : Nat),
        (mbAriscaDedupChunks.drop k).take 8 ++ mbAriscaDedupChunks.drop (k + 8) =
          mbAriscaDedupChunks.drop k := fun k => by
      rw [show mbAriscaDedupChunks.drop (k + 8) = (mbAriscaDedupChunks.drop k).drop 8 by
        rw [List.drop_drop]]
      exact List.take_append_drop 8 _
    rw [hd 32, hd 24, hd 16, hd 8, List.take_append_drop]
  change chunksCode mbAriscaDedupChunks = _
  have hc := congrArg chunksCode hch.symm
  dsimp only [mbArD0, mbArD1, mbArD2, mbArD3, mbArD4, mbArD5]
  rw [SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append] at hc
  simpa only [List.append_assoc] using hc

theorem lkSfV2MultiSolverTailCode_abiClean : abiClean lkSfV2MultiSolverTailCode = true := by
  have hCec : abiClean Core.cecCoreLC.code = true := by
    rw [mb_cecCoreLC_code_eq, abiClean_append, NativeCec.abiClean_ds52, NativeCec.abiClean_ds53]
    rfl
  have hFd : abiClean FrontDoor.cecFdLC.code = true := by t_kernel_rfl
  have hFdw : abiClean mbCecFdWrapCert.code = true := by t_kernel_rfl
  have hA0 : abiClean mbArD0 = true := by t_kernel_rfl
  have hA1 : abiClean mbArD1 = true := by t_kernel_rfl
  have hA2 : abiClean mbArD2 = true := by t_kernel_rfl
  have hA3 : abiClean mbArD3 = true := by t_kernel_rfl
  have hA4 : abiClean mbArD4 = true := by t_kernel_rfl
  have hA5 : abiClean mbArD5 = true := by t_kernel_rfl
  have hLr : abiClean lratCert.code = true := by t_kernel_rfl
  have hOrd : abiClean NativeGrindLinarith.orderCert.code = true := by t_kernel_rfl
  dsimp only [lkSfV2MultiSolverTailCode]; rw [mb_ariscaDedup_code_split]
  simp only [abiClean_append, hCec, hFd, hFdw, hA0, hA1, hA2, hA3, hA4, hA5,
    hLr, hOrd, Bool.and_self]

theorem lkSfV2MultiSolverTailCode_noBareRel :
    noBareRelLabelProg lkSfV2MultiSolverTailCode = true := by
  have hCec : noBareRelLabelProg Core.cecCoreLC.code = true := by
    rw [mb_cecCoreLC_code_eq, noBareRelLabelProg_append,
      NativeCec.noBareRel_ds52, NativeCec.noBareRel_ds53]; rfl
  have hFd : noBareRelLabelProg FrontDoor.cecFdLC.code = true := by t_kernel_rfl
  have hFdw : noBareRelLabelProg mbCecFdWrapCert.code = true := by t_kernel_rfl
  have hA0 : noBareRelLabelProg mbArD0 = true := by t_kernel_rfl
  have hA1 : noBareRelLabelProg mbArD1 = true := by t_kernel_rfl
  have hA2 : noBareRelLabelProg mbArD2 = true := by t_kernel_rfl
  have hA3 : noBareRelLabelProg mbArD3 = true := by t_kernel_rfl
  have hA4 : noBareRelLabelProg mbArD4 = true := by t_kernel_rfl
  have hA5 : noBareRelLabelProg mbArD5 = true := by t_kernel_rfl
  have hLr : noBareRelLabelProg lratCert.code = true := by t_kernel_rfl
  have hOrd : noBareRelLabelProg NativeGrindLinarith.orderCert.code = true := by t_kernel_rfl
  dsimp only [lkSfV2MultiSolverTailCode]; rw [mb_ariscaDedup_code_split]
  simp only [noBareRelLabelProg_append, hCec, hFd, hFdw, hA0, hA1, hA2, hA3, hA4, hA5,
    hLr, hOrd, Bool.and_self]

private theorem mb_cecCore_fnSpec_of_infixes {h : x64Target.mach.Host} {k_kb k_cec : Nat} {Γ : Env}
    (hkbWf : ∀ f ∈ KLinked.kbCoreMod.fns, f.Wf)
    (hkbWp : ∀ f ∈ KLinked.kbCoreMod.fns,
      ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hcecWf : ∀ f ∈ cecCoreModule.fns, f.Wf)
    (hcecWp : ∀ f ∈ cecCoreModule.fns,
      ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hcKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_kb)
    (hcCec : Core.cecCoreLC.code.IsInfixAt (x64Target.mach.prog h) k_cec)
    (hu : x64Target.LabelsUnique h) :
    ∀ f ∈ cecCoreModule.fns,
      x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget (Env.ofModule cecCoreModule Γ) f.name
          (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
        (Core.cecCoreLC.bound f.name) 0 := by
  let kbSigs : List SigEntry :=
    kissatModule.fns.map Fn.sig ++
      LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns.map Fn.sig
  have hdisj : ∀ nm ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext.map (·.1.1),
      nm ∉ cecCoreModule.fns.map Fn.name := by
    have hc : (LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext.map (·.1.1)).all
        (fun s => !(cecCoreModule.fns.map Fn.name).elem s) = true := by t_kernel_rfl
    intro nm hnm hmem; have h1 := List.all_eq_true.mp hc nm hnm
    rw [List.elem_iff.mpr hmem] at h1; cases h1
  have hextSub : ∀ e ∈ cecCoreModule.externs, e.sig ∈ KLinked.kbCoreMod.sigs := by
    have hc : (cecCoreModule.externs.map Extern.sig).all (fun s => kbSigs.elem s) = true := by
      t_kernel_rfl
    intro e he
    have hm : e.sig ∈ kbSigs :=
      List.elem_iff.mp (List.all_eq_true.mp hc e.sig (List.mem_map_of_mem he))
    dsimp only [kbSigs] at hm; rw [← kbCorePlanMod_fns_sigs] at hm; exact List.mem_append_left _ hm
  have hchk : LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext.all (fun p =>
      kbSigs.any (fun s =>
        s.1 == p.1.1 && (x64LegalTarget.legalSig s.2.1 == p.1.2.1) &&
        (x64LegalTarget.legalSig s.2.2 == p.1.2.2)) &&
      Nat.ble (KLinked.kbCoreCert.bound p.1.1) p.2 && Nat.ble p.2 4096) = true := by t_kernel_rfl
  have hkbAll : ∀ f ∈ KLinked.kbCoreMod.fns,
      x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget (Env.ofModule KLinked.kbCoreMod Γ) f.name
          (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
        (KLinked.kbCoreCert.bound f.name) 0 := fun f hf =>
    (KLinked.kbCoreCert.fnSpec h Γ k_kb hcKb hu kbCorePlanMod_checkAcyclic hkbWf hkbWp
      (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      (fun _ hx => nomatch hx) hf).2
  have hExt : ∀ p ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext,
      x64Target.FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.ofModule cecCoreModule Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨h12, hle⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hchk p hp)
    obtain ⟨hany, hble⟩ := Bool.and_eq_true _ _ |>.mp h12
    obtain ⟨s, hsMem, hsEq⟩ := List.any_eq_true.mp hany
    obtain ⟨hnmAs, hrsEq⟩ := Bool.and_eq_true _ _ |>.mp hsEq
    obtain ⟨hnmEq, hasEq⟩ := Bool.and_eq_true _ _ |>.mp hnmAs
    dsimp only [kbSigs] at hsMem; rw [← kbCorePlanMod_fns_sigs] at hsMem
    obtain ⟨f, hf, hfsig⟩ := List.mem_map.mp hsMem
    have hnm : f.name = p.1.1 := by rw [← hfsig] at hnmEq; exact beq_iff_eq.mp hnmEq
    have has : x64LegalTarget.legalSig f.as = p.1.2.1 := by
      rw [← hfsig] at hasEq; exact beq_iff_eq.mp hasEq
    have hrs : x64LegalTarget.legalSig f.rs = p.1.2.2 := by
      rw [← hfsig] at hrsEq; exact beq_iff_eq.mp hrsEq
    have hleN : p.2 ≤ 4096 := Nat.le_of_ble_eq_true hle
    have hbase := (hkbAll f hf).mono_bound (hnm ▸ Nat.le_of_ble_eq_true hble)
      (by change p.2 + 8 ≤ 2 ^ 64; omega)
    rw [hnm, has, hrs] at hbase
    refine fnSpec_legalEnv_ofModule_sub hbase fun as' bs' hsig => ?_
    rcases List.mem_append.mp hsig with hfn | hex
    · obtain ⟨g, hg, hgeq⟩ := List.mem_map.mp hfn
      exact False.elim (hdisj p.1.1 (List.mem_map_of_mem hp)
        ((congrArg Prod.fst hgeq) ▸ List.mem_map_of_mem hg))
    · obtain ⟨e, he, heeq⟩ := List.mem_map.mp hex; exact heeq ▸ hextSub e he
  have hnd : (LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext.map (·.1.1)).Nodup :=
    listNodup_nodup (by decide)
  exact fun f hf =>
    (Core.cecCoreLC.fnSpec h Γ k_cec hcCec hu cecCoreModule_checkAcyclic hcecWf hcecWp hExt
      ⟨fun p hp q hq hnm => congrArg Prod.snd (eq_of_map_nodup_multi hnd p hp q hq hnm),
       fun p hp => hdisj p.1.1 (List.mem_map_of_mem hp)⟩ (fun _ hx => nomatch hx) hf).2

private theorem mb_cec_fnSpecRo {h : x64Target.mach.Host} {ro : RoState} {k_kb k_cec : Nat}
    (hcKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_kb)
    (hcCec : Core.cecCoreLC.code.IsInfixAt (x64Target.mach.prog h) k_cec)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton cecVerifiedBin.unit.mod cecVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep cecVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "cec_check_bytes" (nativeBinRcSpec cecVerifiedBin) 4096 0 := by
  obtain ⟨Γ, hmodOk, hcoreWp⟩ :=
    nativeBinRcSpecCore_of_alignedSlabIndep cecVerifiedBin hpoly cecCheckBytesFn_mem_unit
  let U' : QbeUnit := ⟨cecUnit.mod, Γ, hmodOk⟩
  have hmemCore : (⟨"cec_check_bytes", qbe3Sig, [i64], cec_check_bytes_body⟩ : Fn) ∈
      cecCoreModule.fns := by
    dsimp only [cecCoreModule, cecCoreFns, cec_driver_fns]
    repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
  exact fnSpecRo_nativeBin_of_legalFnSpec cecVerifiedBin rfl rfl
    (by change 4096 + 8 ≤ 2 ^ 64; omega) cecCheckBytesFn_mem_unit hmemCore hmodOk hcoreWp
    (Core.cecCoreLC.bound_le_max "cec_check_bytes")
    (mb_cecCore_fnSpec_of_infixes (Γ := U'.bodyEnv)
      (fun f hf => U'.fn_wf (List.mem_append_left _ hf))
      (fun f hf => U'.bodyEnv_wp (List.mem_append_left _ hf))
      (fun f hf => U'.fn_wf (List.mem_append_right _ hf))
      (fun f hf => U'.bodyEnv_wp (List.mem_append_right _ hf)) hcKb hcCec hu _ hmemCore)

private theorem mb_cecFd_fnSpecRo {h : x64Target.mach.Host} {ro : RoState}
    {k_kb k_cec k_fd k_fdw : Nat}
    (hcKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_kb)
    (hcCec : Core.cecCoreLC.code.IsInfixAt (x64Target.mach.prog h) k_cec)
    (hcFd : FrontDoor.cecFdLC.code.IsInfixAt (x64Target.mach.prog h) k_fd)
    (hcFdw : mbCecFdWrapCert.code.IsInfixAt (x64Target.mach.prog h) k_fdw)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton cecFdVerifiedBin.unit.mod cecFdVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep cecFdVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "cec_fd_check_bytes" (nativeBinRcSpec cecFdVerifiedBin) 4096 0 := by
  obtain ⟨Γ, hmodOk, hcoreWp⟩ :=
    nativeBinRcSpecCore_of_alignedSlabIndep cecFdVerifiedBin hpoly cecFdCheckBytesFn_mem_unit
  let U' : QbeUnit := ⟨cecFdUnit.mod, Γ, hmodOk⟩
  have hmemCec : (⟨"cec_check_bytes", qbe3Sig, [i64], cec_check_bytes_body⟩ : Fn) ∈
      cecCoreModule.fns := by
    dsimp only [cecCoreModule, cecCoreFns, cec_driver_fns]
    repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
  have hCecFn := mb_cecCore_fnSpec_of_infixes (Γ := U'.bodyEnv)
    (fun f hf => U'.fn_wf (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf))))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf))))
    (fun f hf => U'.fn_wf (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hf))))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hf))))
    hcKb hcCec hu _ hmemCec
  have hNoCec : ∀ nm ∈ cecFrontDoorPairModule.fns.map Fn.name, nm ≠ "cec_check_bytes" := by
    have hc : (cecFrontDoorPairModule.fns.map Fn.name).all (· != "cec_check_bytes") = true := by
      t_kernel_rfl
    intro nm hnm heq; have h1 := List.all_eq_true.mp hc nm hnm; rw [heq] at h1; cases h1
  have hmemPair :
      (⟨"cec_check_aiger_pair", [i64, i64, i64], [i64],
        LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter.cec_check_aiger_pair_body⟩ : Fn) ∈
      cecFrontDoorPairModule.fns := by
    dsimp only [cecFrontDoorPairModule, cecFrontDoorPairFns,
      LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter.fd_pair_fns]
    exact List.mem_append_right _ List.mem_cons_self
  have hFdPairFn := (FrontDoor.cecFdLC.fnSpec h U'.bodyEnv k_fd hcFd hu
    cecFrontDoorPairModule_checkAcyclic
    (fun f hf => U'.fn_wf (List.mem_append_left _ (List.mem_append_right _ hf)))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_left _ (List.mem_append_right _ hf)))
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      have hB : Core.cecCoreLC.bound "cec_check_bytes" = 2072 := by t_kernel_rfl
      refine fnSpec_legalEnv_ofModule_sub (M1 := cecCoreModule)
        (hCecFn.mono_bound (Nat.le_of_eq hB) (by change 2072 + 8 ≤ 2 ^ 64; omega))
        fun as' bs' hsig => ?_
      rcases List.mem_append.mp hsig with hfn | hex
      · obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hfn
        exact False.elim (hNoCec f.name (List.mem_map_of_mem hf) (congrArg Prod.fst hfeq))
      · obtain ⟨e, he, heeq⟩ := List.mem_map.mp hex; rcases List.mem_singleton.mp he with rfl
        rw [← heeq]; exact List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmemCec))
    ⟨fun p hp q hq _ => by
        rcases List.mem_singleton.mp hp with rfl; rcases List.mem_singleton.mp hq with rfl; rfl,
     fun p hp hm => by rcases List.mem_singleton.mp hp with rfl; exact hNoCec _ hm rfl⟩
    (fun _ hx => nomatch hx) hmemPair).2
  have hWrapFn := (mbCecFdWrapCert.fnSpec h U'.bodyEnv k_fdw hcFdw hu (by t_kernel_rfl)
    (fun f hf => U'.fn_wf (List.mem_append_right _ hf))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_right _ hf))
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      have hB : FrontDoor.cecFdLC.bound "cec_check_aiger_pair" = 2120 := by t_kernel_rfl
      refine fnSpec_legalEnv_ofModule_sub (M1 := cecFrontDoorPairModule)
        (hFdPairFn.mono_bound (Nat.le_of_eq hB) (by change 2120 + 8 ≤ 2 ^ 64; omega))
        fun as' bs' hsig => ?_
      rcases List.mem_append.mp hsig with hfn | hex
      · obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hfn
        rcases List.mem_singleton.mp hf with rfl; cases (congrArg Prod.fst hfeq)
      · obtain ⟨e, he, heeq⟩ := List.mem_map.mp hex; rcases List.mem_singleton.mp he with rfl
        rw [← heeq]; exact List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmemPair))
    ⟨fun p hp q hq _ => by
        rcases List.mem_singleton.mp hp with rfl; rcases List.mem_singleton.mp hq with rfl; rfl,
     fun p hp hm => by
        rcases List.mem_singleton.mp hp with rfl; simp [cecFdWrapMod, cecFdCheckBytesFn] at hm⟩
    (fun _ hx => nomatch hx) List.mem_cons_self).2
  exact fnSpecRo_nativeBin_of_legalFnSpec cecFdVerifiedBin rfl rfl
    (by change 4096 + 8 ≤ 2 ^ 64; omega) cecFdCheckBytesFn_mem_unit List.mem_cons_self
    hmodOk hcoreWp (mbCecFdWrapCert.bound_le_max "cec_fd_check_bytes") hWrapFn

private theorem mb_list_split_at {α : Type _} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1)
  | [], _, hi => nomatch hi
  | _ :: _, 0, _ => by simp
  | x :: xs, i + 1, hi => by
    have ih := mb_list_split_at xs i (Nat.lt_of_succ_lt_succ hi)
    simp only [List.take, List.drop, List.cons_append, List.getElem_cons_succ]
    exact congrArg (x :: ·) ih

private theorem mb_isInfixAt_of_split {α : Type _} {full pre mid suf p : List α} {k : Nat}
    (hfull : full = pre ++ mid ++ suf) (h : full.IsInfixAt p k) :
    mid.IsInfixAt p (k + pre.length) := by
  obtain ⟨rest, hp⟩ := h
  refine ⟨suf ++ rest, ?_⟩
  rw [← List.drop_drop, ← hp, hfull]
  simp [List.append_assoc]

private theorem mb_chunksFns_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (a b : List (CompiledChunk T lt exits nX)) :
    chunksFns (a ++ b) = chunksFns a ++ chunksFns b := by
  induction a with
  | nil => simp [chunksFns]
  | cons c cs ih => simp [chunksFns, ih, List.append_assoc]

private theorem mb_kbCoreChunks_10_lt : 10 < KLinked.kbCoreCert.chunks.length :=
  Nat.le_of_ble_eq_true (by t_kernel_rfl)

private noncomputable def mbKbMul128Chunk : CompiledChunk x64Target x64LegalTarget [] 0 :=
  KLinked.kbCoreCert.chunks[10]'mb_kbCoreChunks_10_lt

private noncomputable def mbKbMul128Fn : Fn :=
  mbKbMul128Chunk.fs[0]'(by
    have h : mbKbMul128Chunk.fs.length = 1 := by t_kernel_rfl
    omega)

private theorem mb_kbMul128Chunk_fs_eq : mbKbMul128Chunk.fs = [mbKbMul128Fn] := by
  have hlen : mbKbMul128Chunk.fs.length = 1 := by t_kernel_rfl
  cases h : mbKbMul128Chunk.fs with
  | nil => rw [h] at hlen; cases hlen
  | cons a t =>
    cases t with
    | nil => change a :: [] = [mbKbMul128Fn]; unfold mbKbMul128Fn; simp [h]
    | cons _ _ => rw [h] at hlen; cases hlen

private theorem mb_kbMul128Fn_sig :
    mbKbMul128Fn.name = "u64_mul128" ∧
      mbKbMul128Fn.as = [i64, i64] ∧ mbKbMul128Fn.rs = [i64, i64] :=
  ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

private theorem mb_kbMul128Fn_mem_kbCore : mbKbMul128Fn ∈ KLinked.kbCoreMod.fns := by
  rw [KLinked.kbCoreCert.fns_eq]; change mbKbMul128Fn ∈ chunksFns KLinked.kbCoreCert.chunks
  rw [mb_list_split_at KLinked.kbCoreCert.chunks 10 mb_kbCoreChunks_10_lt, mb_chunksFns_append,
    mb_chunksFns_append]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  change mbKbMul128Fn ∈ mbKbMul128Chunk.fs ++ []
  rw [List.append_nil, mb_kbMul128Chunk_fs_eq]; exact List.mem_cons_self

private theorem mb_fn_wp_of_reify_eq {f g : Fn}
    (hnm : f.name = g.name) (has : f.as = g.as) (hrs : f.rs = g.rs)
    (hwfF : f.Wf) (hwfG : g.Wf)
    (hreify : reifyFunc (has ▸ hrs ▸ f.body) = reifyFunc g.body) (Γ : Env)
    (hG : ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X) :
    ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X := by
  cases f with | mk fnm fas frs fbody => cases g with | mk gnm gas grs gbody =>
    dsimp only at hnm has hrs hwfF hwfG hreify hG ⊢
    subst hnm; subst has; subst hrs; intro xs m Q X hΓ
    rw [Func.wp_iff_wpRo_empty, ← Func.renorm_wpRo_iff hwfF]
    dsimp only [Func.renorm]; rw [hreify]
    exact (Func.renorm_wpRo_iff hwfG xs m Q X).mpr
      ((Func.wp_iff_wpRo_empty Γ gbody xs m Q X).mp (hG xs m Q X hΓ))

private theorem mb_arisca_fnSpecRo {h : x64Target.mach.Host} {ro : RoState} {k_kb k_ar : Nat}
    (hcKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_kb)
    (hcAr : mbAriscaDedupCert.code.IsInfixAt (x64Target.mach.prog h) k_ar)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton ariscaVerifiedBin.unit.mod ariscaVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep ariscaVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "arisca_check_bytes" (nativeBinRcSpec ariscaVerifiedBin) 4096 0 := by
  obtain ⟨Γ, hmodOk, hcoreWp⟩ :=
    nativeBinRcSpecCore_of_alignedSlabIndep ariscaVerifiedBin hpoly ariscaCheckBytesFn_mem_unit
  let U' : QbeUnit := ⟨ariscaUnit.mod, Γ, hmodOk⟩
  have hc10Inf : mbKbMul128Chunk.compiled.code.IsInfixAt (x64Target.mach.prog h)
      (k_kb + (chunksCode (KLinked.kbCoreCert.chunks.take 10)).length) := by
    have hcode : KLinked.kbCoreCert.code = chunksCode (KLinked.kbCoreCert.chunks.take 10) ++
        mbKbMul128Chunk.compiled.code ++ chunksCode (KLinked.kbCoreCert.chunks.drop 11) := by
      change chunksCode KLinked.kbCoreCert.chunks = _
      have hc := congrArg chunksCode
        (mb_list_split_at KLinked.kbCoreCert.chunks 10 mb_kbCoreChunks_10_lt)
      rw [SegChunks.chunksCode_append, SegChunks.chunksCode_append] at hc
      change chunksCode KLinked.kbCoreCert.chunks =
        chunksCode (KLinked.kbCoreCert.chunks.take 10) ++
          (mbKbMul128Chunk.compiled.code ++ []) ++
          chunksCode (KLinked.kbCoreCert.chunks.drop 11) at hc
      simpa only [List.append_nil, List.append_assoc] using hc
    exact mb_isInfixAt_of_split hcode hcKb
  have hmulMemAr : LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128 ∈ ariscaUnit.mod.fns := by
    dsimp only [ariscaUnit, ariscaModule, ariscaFns, LeanQbe.T.Examples.Arisca.Src.Header.fns]
    repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
  have hmulWf : mbKbMul128Fn.Wf := by
    refine bvSolveBufUnit.modOk.wf_mem ?_
    rw [NativeBvSolve.bvSolveNativeCert.fns_eq]
    change mbKbMul128Fn ∈ chunksFns ((KLinked.kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) ++
      NativeBvSolve.bvSolveBufWrapCert.chunks)
    rw [mb_chunksFns_append, mb_chunksFns_append, ← KLinked.kbCoreCert.fns_eq]
    exact List.mem_append_left _ (List.mem_append_left _ mb_kbMul128Fn_mem_kbCore)
  let mulMod : Module := { fns := mbKbMul128Chunk.fs, externs := [], exits := [] }
  have hExtNil : mbKbMul128Chunk.extCallees = [] := by t_kernel_rfl
  have hBnd0 : mbKbMul128Chunk.compiled.bound "u64_mul128" = 0 := by t_kernel_rfl
  have hMemMul : mbKbMul128Fn ∈ mulMod.fns := by
    change mbKbMul128Fn ∈ mbKbMul128Chunk.fs; rw [mb_kbMul128Chunk_fs_eq]; exact List.mem_cons_self
  have hmulFn := (mbKbMul128Chunk.compiled.fnSpec mulMod rfl h U'.bodyEnv _ hc10Inf hu
    (by t_kernel_rfl)
    (fun f hf => by
      change f ∈ mbKbMul128Chunk.fs at hf; rw [mb_kbMul128Chunk_fs_eq] at hf
      rcases List.mem_singleton.mp hf with rfl; exact hmulWf)
    (fun f hf => by
      change f ∈ mbKbMul128Chunk.fs at hf; rw [mb_kbMul128Chunk_fs_eq] at hf
      rcases List.mem_singleton.mp hf with rfl
      exact KLinked.kbCoreCert.supportsAll _ mb_kbMul128Fn_mem_kbCore)
    (fun f hf => by
      change f ∈ mbKbMul128Chunk.fs at hf; rw [mb_kbMul128Chunk_fs_eq] at hf
      rcases List.mem_singleton.mp hf with rfl
      exact mb_fn_wp_of_reify_eq (f := mbKbMul128Fn)
        (g := LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128)
        mb_kbMul128Fn_sig.1 rfl rfl hmulWf (ariscaModule_wf _ hmulMemAr) (by t_kernel_rfl)
        U'.bodyEnv (U'.bodyEnv_wp hmulMemAr))
    (fun p hp => (by rw [hExtNil] at hp; exact nomatch hp))
    ⟨fun p hp => (by rw [hExtNil] at hp; exact nomatch hp),
     fun p hp => (by rw [hExtNil] at hp; exact nomatch hp)⟩
    (fun _ hx => nomatch hx) hMemMul).2
  obtain ⟨hnmM, hasM, hrsM⟩ := mb_kbMul128Fn_sig; rw [hnmM, hasM, hrsM, hBnd0] at hmulFn
  have hmemArDedup : (⟨"arisca_check_bytes", qbe3Sig, [i64], arisca_check_bytes_body⟩ : Fn) ∈
      ariscaDedupMod.fns := List.mem_filter.mpr ⟨ariscaCheckBytesFn_mem_unit, by decide⟩
  have hArFn := (mbAriscaDedupCert.fnSpec h U'.bodyEnv k_ar hcAr hu ariscaDedupMod_checkAcyclic
    (fun f hf => U'.fn_wf (List.mem_filter.mp hf).1)
    (fun f hf => U'.bodyEnv_wp (List.mem_filter.mp hf).1)
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      refine fnSpec_legalEnv_ofModule_sub (M1 := mulMod) hmulFn fun as' bs' hsig => ?_
      rcases List.mem_append.mp hsig with hfn | hex
      · obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hfn
        have hne := (List.mem_filter.mp hf).2
        have hnm : f.name = "u64_mul128" := congrArg Prod.fst hfeq
        rw [hnm] at hne; cases hne
      · obtain ⟨e, he, heeq⟩ := List.mem_map.mp hex; rcases List.mem_singleton.mp he with rfl
        rw [← heeq]; dsimp only [Extern.sig]
        rw [show ("u64_mul128", [i64, i64], [i64, i64]) = mbKbMul128Fn.sig by
          dsimp only [Fn.sig]; rw [hnmM, hasM, hrsM]]
        exact List.mem_append_left _ (List.mem_map_of_mem hMemMul))
    ⟨fun p hp q hq _ => by
        rcases List.mem_singleton.mp hp with rfl; rcases List.mem_singleton.mp hq with rfl; rfl,
     fun p hp hm => by
        rcases List.mem_singleton.mp hp with rfl
        obtain ⟨f, hf, hnm⟩ := List.mem_map.mp hm
        have hne := (List.mem_filter.mp hf).2; rw [hnm] at hne; cases hne⟩
    (fun _ hx => nomatch hx) hmemArDedup).2
  exact fnSpecRo_nativeBin_of_legalFnSpec ariscaVerifiedBin rfl rfl
    (by change 4096 + 8 ≤ 2 ^ 64; omega) ariscaCheckBytesFn_mem_unit hmemArDedup hmodOk hcoreWp
    (Nat.le_trans (mbAriscaDedupCert.bound_le_max "arisca_check_bytes") (by omega)) hArFn

private theorem mb_isInfixAt_tail6 {α : Type _} {a b c d e f p : List α} {k : Nat}
    (h : (((((a ++ b) ++ c) ++ d) ++ e) ++ f).IsInfixAt p k) :
    (∃ k1, a.IsInfixAt p k1) ∧ (∃ k2, b.IsInfixAt p k2) ∧ (∃ k3, c.IsInfixAt p k3) ∧
    (∃ k4, d.IsInfixAt p k4) ∧ (∃ k5, e.IsInfixAt p k5) ∧ (∃ k6, f.IsInfixAt p k6) :=
  ⟨⟨k + 0, mb_isInfixAt_of_split (pre := []) (suf := b ++ c ++ d ++ e ++ f)
      (by simp [List.append_assoc]) h⟩,
   ⟨k + a.length, mb_isInfixAt_of_split (pre := a) (suf := c ++ d ++ e ++ f)
      (by simp [List.append_assoc]) h⟩,
   ⟨k + (a ++ b).length, mb_isInfixAt_of_split (pre := a ++ b) (suf := d ++ e ++ f)
      (by simp [List.append_assoc]) h⟩,
   ⟨k + (a ++ b ++ c).length, mb_isInfixAt_of_split (pre := a ++ b ++ c) (suf := e ++ f)
      (by simp [List.append_assoc]) h⟩,
   ⟨k + (a ++ b ++ c ++ d).length, mb_isInfixAt_of_split (pre := a ++ b ++ c ++ d) (suf := f)
      (by simp [List.append_assoc]) h⟩,
   ⟨k + (a ++ b ++ c ++ d ++ e).length, mb_isInfixAt_of_split (pre := a ++ b ++ c ++ d ++ e)
      (suf := []) (by simp [List.append_assoc]) h⟩⟩

/-- **Master 6-Solver `CodeSpecOk` Lifter (`≤ 4096 B`, `<= std3`):**
Given `bvSolveNativeCert.code` and `lkSfV2MultiSolverTailCode` infixes inside `h`'s program,
discharges `CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro multi6VerifiedBins) 4096 0` across ALL 6
statically linked verified 3-`ByteArray` solvers! -/
theorem lkSfV2MultiSolver_codeSpecOk_multi6 {h : x64Target.mach.Host} {ro : RoState}
    {k_bv k_tail : Nat}
    (hca : x64Target.CodeAddrOk h ro) (hu : x64Target.LabelsUnique h)
    (hcBv : NativeBvSolve.bvSolveNativeCert.code.IsInfixAt (x64Target.mach.prog h) k_bv)
    (hcTail : lkSfV2MultiSolverTailCode.IsInfixAt (x64Target.mach.prog h) k_tail)
    (hpolyMulti : ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) :
    x64Target.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro multi6VerifiedBins) 4096 0 := by
  have hcTail' :
      (((((Core.cecCoreLC.code ++ FrontDoor.cecFdLC.code) ++ mbCecFdWrapCert.code) ++
        mbAriscaDedupCert.code) ++ lratCert.code) ++
        NativeGrindLinarith.orderCert.code).IsInfixAt (x64Target.mach.prog h) k_tail := hcTail
  obtain ⟨⟨_, hcCec⟩, ⟨_, hcFd⟩, ⟨_, hcFdw⟩, ⟨_, hcAr⟩, ⟨_, hcLr⟩, ⟨_, hcOrd⟩⟩ :=
    mb_isInfixAt_tail6 hcTail'
  have hcKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_bv := by
    have hcode : NativeBvSolve.bvSolveNativeCert.code = [] ++ KLinked.kbCoreCert.code ++
        (KEntry.kEntryLC.code ++ NativeBvSolve.bvSolveBufWrapCert.code) := by
      change chunksCode ((KLinked.kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) ++
        NativeBvSolve.bvSolveBufWrapCert.chunks) = _
      simp only [SegChunks.chunksCode_append, List.nil_append, List.append_assoc]; rfl
    simpa using mb_isInfixAt_of_split hcode hcBv
  refine codeSpecOk_lkSfNativeBins hca fun bin hmem => ?_
  dsimp only [multi6VerifiedBins] at hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact standalone_bin_fnSpecRo_of_infix bvSolveVerifiedBin rfl rfl
      (by change 4096 + 8 ≤ 2 ^ 64; omega) bvSolveBufFn_mem_unit NativeBvSolve.bvSolveNativeCert
      (by omega) hcBv hu (hpolyMulti _ (by simp [multi6VerifiedBins]))
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact mb_cec_fnSpecRo hcKb hcCec hu (hpolyMulti _ (by simp [multi6VerifiedBins]))
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact mb_cecFd_fnSpecRo hcKb hcCec hcFd hcFdw hu (hpolyMulti _ (by simp [multi6VerifiedBins]))
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact mb_arisca_fnSpecRo hcKb hcAr hu (hpolyMulti _ (by simp [multi6VerifiedBins]))
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact standalone_bin_fnSpecRo_of_infix lratVerifiedBin rfl rfl
      (by change 4096 + 8 ≤ 2 ^ 64; omega) lratCheckBytesFn_mem_unit lratCert
      (by omega) hcLr hu (hpolyMulti _ (by simp [multi6VerifiedBins]))
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact standalone_bin_fnSpecRo_of_infix orderVerifiedBin rfl rfl
      (by change 4096 + 8 ≤ 2 ^ 64; omega) orderCheckUnsatBytesFn_mem_unit mbOrderCleanCert
      (by omega) hcOrd hu (hpolyMulti _ (by simp [multi6VerifiedBins]))
  exact nomatch hmem

end

#assert_std3 mbCecFdWrapCert
#assert_std3 mbCecFdWrapCert.exportedExt
#assert_std3 lkSfV2MultiSolverTailFns
#assert_std3 lkSfV2MultiSolverFns
#assert_std3 lkSfV2MultiSolverTailNames
#assert_std3 lkSfV2MultiSolverTailFns_map_name
#assert_std3 lkSfV2MultiSolverFns_map_name
#assert_std3 lkSfV2MultiSolverFns_length
#assert_std3 lkSfV2MultiSolverTailCode
#assert_std3 lkSfV2MultiSolverTailCode_abiClean
#assert_std3 lkSfV2MultiSolverTailCode_noBareRel
#assert_std3 lkSfV2MultiSolver_codeSpecOk_multi6

end LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
