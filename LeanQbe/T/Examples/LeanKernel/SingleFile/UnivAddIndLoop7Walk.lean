/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Populated-Cache `.inductDecl` Walker & `lk_env_add_decl` Step (`SingleFile/UnivAddIndLoop7Walk`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) walker & step shard lifting
`AddIndFaithfulB` / `AddIndFaithfulB7` + populated-cache freeing-safe `LkIndHeapExtFaithful`
through `lkSfAdAddInductiveSpec` and real compiled `lk_env_add_decl.body` into headroom-7
`DeclAddOutcomeCastB7 GEnvInv` preservation!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Walk

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndLoop7Walk leaked arch imports: {arch.toList}"

public section

private theorem loop7_sfWriteOptU32_mono {p : BitVec 64} {v : BitVec 32} {m : Mem 64}
    {K1 K2 : Mem 64 → Prop} (hK : ∀ m', K1 m' → K2 m')
    (h : sfWriteOptU32 p v m K1) : sfWriteOptU32 p v m K2 := by
  dsimp only [sfWriteOptU32] at h ⊢
  by_cases h0 : p = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hK m h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => hK m' (hk m' hm')⟩

private theorem lkSfAdAddInductiveRunSpec_mono_e {ro : RoState} {S_stDest : Spec [i64] []}
    {S_free : Spec [i64, i64] []} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hSd : SpecMono S_stDest) (hFr : SpecMono S_free) (hAi : SpecMono S_addInd) :
    SpecMono (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd) := by
  rintro ⟨par, ist, icx, iop, dcl, oer, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0, hk1⟩
  refine ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0,
    fun m1 hm1 => lkCps_mono hAi (hk1 m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
      ⟨inE, Ri, hm2, lkCps_mono hSd hd2 fun () _ h3 =>
        lkCps_mono hFr h3 fun () _ h4 =>
          lkCps_mono hFr h4 fun () _ h5 =>
            lkCps_mono hFr h5 fun () _ h6 => loop7_sfWriteOptU32_mono (fun m7 => hi _ m7) h6⟩⟩

private theorem lkSfAdAddInductiveSpec_mono_e {S_mal : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []} {S_stInit : Spec [i64, i64, i64, i64] [i32]}
    {S_run : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSi : SpecMono S_stInit)
    (hRn : SpecMono S_run) :
    SpecMono (lkSfAdAddInductiveSpec S_mal S_free S_stInit S_run) := by
  rintro ⟨tc, rt, pool, env, decl, oer, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfAdAddInductiveSpec] at h ⊢
  by_cases hbad : tc = 0#64 ∨ rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact loop7_sfWriteOptU32_mono (fun m1 => hi _ m1) h
  rw [ite_eq_right hbad] at h ⊢
  refine lkCps_mono hMa h fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact loop7_sfWriteOptU32_mono (fun m2 => hi _ m2) h1
  rw [ite_eq_right hst] at h1 ⊢
  refine lkCps_mono hMa h1 fun ⟨ctxRaw, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact lkCps_mono hFr h2 fun () _ h3 => loop7_sfWriteOptU32_mono (fun m4 => hi _ m4) h3
  rw [ite_eq_right hcx] at h2 ⊢
  refine lkCps_mono hMa h2 fun ⟨opsRaw, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact lkCps_mono hFr h3 fun () _ h4 =>
      lkCps_mono hFr h4 fun () _ h5 => loop7_sfWriteOptU32_mono (fun m6 => hi _ m6) h5
  rw [ite_eq_right hop] at h3 ⊢
  refine lkCps_mono hSi h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact lkCps_mono hFr h4 fun () _ h5 =>
      lkCps_mono hFr h5 fun () _ h6 =>
        lkCps_mono hFr h6 fun () _ h7 => loop7_sfWriteOptU32_mono (fun m8 => hi _ m8) h7
  rw [ite_eq_right hok] at h4 ⊢
  exact lkCps_mono hRn h4 hi

private theorem loop7_cell64_det {a v : BitVec 64} {m1 m2 : Mem 64}
    (h1 : cell64 a v m1) (h2 : cell64 a v m2) : m1 = m2 :=
  h1.symm.trans h2

private theorem loop7_sep_det {P Q : Mem 64 → Prop}
    (hP : ∀ m1 m2, P m1 → P m2 → m1 = m2) (hQ : ∀ m1 m2, Q m1 → Q m2 → m1 = m2)
    {m1 m2 : Mem 64} (h1 : (P ⋆ Q) m1) (h2 : (P ⋆ Q) m2) : m1 = m2 := by
  obtain ⟨a1, b1, hu1, _, hp1, hq1⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, hp2, hq2⟩ := sep_iff.mp h2
  rw [hP a1 a2 hp1 hp2, hQ b1 b2 hq1 hq2] at hu1
  exact hu1.symm.trans hu2

private theorem loop7_sixCells_det (stRaw rt pool envPtr tcCtx pH pM pF : BitVec 64) :
    ∀ m1 m2,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (tcCtx + 8#64) pH ⋆ cell64 (tcCtx + 16#64) pM ⋆ cell64 (tcCtx + 24#64) pF) m1 →
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (tcCtx + 8#64) pH ⋆ cell64 (tcCtx + 16#64) pM ⋆ cell64 (tcCtx + 24#64) pF) m2 →
      m1 = m2 := fun _ _ =>
  loop7_sep_det
    (fun _ _ => loop7_sep_det
      (fun _ _ => loop7_sep_det
        (fun _ _ => loop7_sep_det
          (fun _ _ => loop7_sep_det (fun _ _ => loop7_cell64_det) (fun _ _ => loop7_cell64_det))
          (fun _ _ => loop7_cell64_det))
        (fun _ _ => loop7_cell64_det))
      (fun _ _ => loop7_cell64_det))
    (fun _ _ => loop7_cell64_det)

/-- **Parametric Populated-Cache Freeing-Safe `lkSfAdAddInductiveSpec` Walker
(`lkSfAdAddInductiveSpec_phase1_soundP_ext`, ZERO `SfTcStateFrameOk`!)**:
walks `lkSfAdAddInductiveSpec` across all scratch allocations, populated-cache `stInit`, `S_addInd`,
populated-cache `stDest`, all 3 `free`s, and `writeOptU32`, preserving ANY `PostInd : LkEnv → Prop`
(in particular BOTH `InductWFB InBound7` directly AND `#63`'s `InductWFB InBound8`)! -/
theorem lkSfAdAddInductiveSpec_phase1_soundP_ext {rt : BitVec 64}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StPrivOwn : LkHeapMap → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {PostInd : LkEnv → Prop}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapExtFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad ScratchOwn StLiveMem StPrivOwn pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulP S_addInd
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH StLiveMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H m => StPrivOwn H stRaw m ∧
            SfScratchOwned ScratchOwn
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys PostInd)
    {mw : Mem 64} {Q : Post [i32]}
    (hDenW : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) mw envPtr lkenv)
    (hSpec : lkSfAdAddInductiveSpec S_mal S_free S_stInit
      (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q (fun _ _ _ _ => False)) :
    lkSfAdAddInductiveSpec S_mal S_free S_stInit
      (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
      (fun (rc, ()) m1 =>
        Q (rc, ()) m1 ∧
        (rc = 0#32 →
          ∃ lkenv' : LkEnv,
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned ScratchOwn kept) m1 envPtr lkenv' ∧
            PostInd lkenv'))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m1 =>
    Q (rc, ()) m1 ∧
    (rc = 0#32 →
      ∃ lkenv' : LkEnv,
        sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
          (SfScratchOwned ScratchOwn kept) m1 envPtr lkenv' ∧
        PostInd lkenv')
  have hErr : ∀ (e : BitVec 32) (m0 : Mem 64), e ≠ 0#32 →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q (e, ()) m1) →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q' (e, ()) m1) :=
    fun _ _ hne => loop7_sfWriteOptU32_mono fun _ hq => ⟨hq, fun h0 => absurd h0 hne⟩
  dsimp only [lkSfAdAddInductiveSpec, lkCps] at hSpec ⊢
  by_cases hbad : addrs.tcCtx = 0#64 ∨ rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErr 13#32 mw (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  rcases hDenW with ⟨Hw, Fw, hLew, hOwnW, hsepW⟩
  have hsepW' : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr Hw envPtr lkenv ⋆
      (ExtFrame ⋆ Fw)) mw := by fperm hsepW
  obtain ⟨mCoreW, mRestW, huW, hdW, ⟨eW, pW0, hCoreW⟩, hEFw⟩ := sep_iff.mp hsepW'
  let opsMW : Mem 64 → Prop :=
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eW pW0
  let restW : Mem 64 → Prop := opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv ⋆ ExtFrame ⋆ Fw
  have hmCoreW : (LkLiveHeapExtCore rt Hw ⋆ restW) mw := by
    have t : ((LkLiveHeapExtCore rt Hw ⋆ opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv) ⋆
      (ExtFrame ⋆ Fw)) mw := sep_iff.mpr ⟨mCoreW, mRestW, huW, hdW, hCoreW, hEFw⟩
    dsimp only [restW]; fperm t
  refine hHeap.mheapExt.mal_mono _ _ _ _ _ _
    (hHeap.mheapExt.mal_pres (by decide) hmCoreW hOwnW hSpec)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hst] at h1 ⊢
  obtain ⟨hm1a, hOwnSt1, hOwnK1, hNeSt⟩ := hSt1 hst
  have hOwn1 : SfScratchOwned ScratchOwn ((216#64, stRaw) :: kept) m1 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnSt1
    · exact hOwnK1 bp hmem
  have hm1 : (LkLiveHeapExtCore rt Hw ⋆
      (region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m1 := by fperm hm1a
  refine hHeap.mheapExt.mal_mono _ _ _ _ _ _ (hHeap.mheapExt.mal_pres (by decide) hm1 hOwn1 h1)
    fun ⟨ctxRaw, ⟨⟩⟩ m2 ⟨h2, hCx2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact hHeap.mheapExt.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hcx] at h2 ⊢
  obtain ⟨hm2a, hOwnCx2, hOwnK2, hNeCx⟩ := hCx2 hcx
  have hOwn2 : SfScratchOwned ScratchOwn ((40#64, ctxRaw) :: (216#64, stRaw) :: kept) m2 :=
    fun bp hbp => by
      rcases List.mem_cons.mp hbp with rfl | hmem
      · exact hOwnCx2
      · exact hOwnK2 bp hmem
  have hm2 : (LkLiveHeapExtCore rt Hw ⋆
      (region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m2 := by fperm hm2a
  refine hHeap.mheapExt.mal_mono _ _ _ _ _ _ (hHeap.mheapExt.mal_pres (by decide) hm2 hOwn2 h2)
    fun ⟨opsRaw, ⟨⟩⟩ m3 ⟨h3, hOp3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact hHeap.mheapExt.free_mono _ _ _ _ _ _ h3 fun () _ h4 =>
      hHeap.mheapExt.free_mono _ _ _ _ _ _ h4 fun () m5 h5 => hErr 15#32 m5 (by decide) h5
  rw [ite_eq_right hop] at h3 ⊢
  obtain ⟨hm3a, hOwnOp3, hOwnK3, hNeOp⟩ := hOp3 hop
  let kept3 : List (BitVec 64 × BitVec 64) :=
    (56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept
  have hOwn3 : SfScratchOwned ScratchOwn kept3 m3 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnOp3
    · exact hOwnK3 bp hmem
  have hm3 : (LkLiveHeapExtCore rt Hw ⋆ region stRaw 216 ⋆
      (region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
       region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       ScratchPad 216#64 stRaw ⋆ restW)) m3 := by fperm hm3a
  refine hHeap.tcStateExt.stInit_mono _ _ _ _ _ _
    (hHeap.tcStateExt.stInit_pres hst hm3 hOwn3 h3)
    fun ⟨ok, ⟨⟩⟩ m4 ⟨h4, hOk4⟩ => ?_
  dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact hHeap.mheapExt.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hHeap.mheapExt.free_mono _ _ _ _ _ _ h5 fun () _ h6 =>
        hHeap.mheapExt.free_mono _ _ _ _ _ _ h6 fun () m7 h7 => hErr 15#32 m7 (by decide) h7
  rw [ite_eq_right hok] at h4 ⊢
  obtain ⟨hm4All, hPriv4, hOwn4⟩ := hOk4 hok
  rcases h4 with ⟨rtI, poolI, envI, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
    hW, hI, hC, hS, hT, hD, hm4, hk5⟩
  have hStHdr : ∃ Rst, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
      cell64 (stRaw + 16#64) envPtr ⋆ Rst) m4 := by
    obtain ⟨mS, mRest, hu, hd, hS, _⟩ := sep_iff.mp (by fperm hm4All :
      (StLiveMem Hw stRaw rt pool envPtr ⋆ (LkLiveHeapExtCore rt Hw ⋆
        region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
        region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
        ScratchPad 216#64 stRaw ⋆ restW)) m4)
    obtain ⟨Rs, hRs⟩ := hHeap.tcStateExt.stInit_header hS
    have t := sep_iff.mpr ⟨mS, mRest, hu, hd, hRs, rfl⟩
    exact ⟨Rs ⋆ Eq mRest, by fperm t⟩
  obtain ⟨Rst, hStHdr'⟩ := hStHdr
  have hrtEq : rtI = rt := sfCell64_agree (by fperm hm4) (by fperm hStHdr')
  have hpoolEq : poolI = pool := sfCell64_agree (by fperm hm4) (by fperm hStHdr')
  have henvEq : envI = envPtr := sfCell64_agree (by fperm hm4) (by fperm hStHdr')
  subst rtI; subst poolI; subst envI
  obtain ⟨mBlk4, mRm4, hu4, hd4, hBlk4, hRm4⟩ := sep_iff.mp hm4
  have hm4Eq : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆ lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 ⋆ Eq mRm4) m4 :=
    sep_iff.mpr ⟨mBlk4, mRm4, hu4, hd4, hBlk4, rfl⟩
  refine ⟨rt, pool, envPtr, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Eq mRm4,
    hW, hI, hC, hS, hT, hD, hm4Eq, fun m5 hm5 => ?_⟩
  have hm5Rm := sep_mono_r (fun _ h => h ▸ hRm4) hm5
  have hm4Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) ⋆
      Eq mRm4) m4 := by fperm hm4Eq
  have hm5Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw) ⋆
      Eq mRm4) m5 := by fperm hm5
  have hDom45 : ∀ ma, (region ctxRaw 40 ⋆ region opsRaw 56) ma →
      ∀ k, k ∈ ma ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
    fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h
  have hDom45b : ∀ mb, (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) mb →
      ∀ k, k ∈ mb ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
    fun _ h => sep_dom_iff (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkSfIndTcOpsMem_to_region ho)) h
  obtain ⟨hP5, hOwn5⟩ := sep_fixed_sameDom_replace_extCoreLocal
    (P := StLiveMem Hw stRaw rt pool envPtr ⋆
      ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆ restW)
    (sfScratchOwned_extLocal hHeap.mheapExt.own_local kept3)
    (loop7_sixCells_det stRaw rt pool envPtr addrs.tcCtx pH pM pF)
    hDom45 hDom45b (by fperm hm4All) hm4Grp hm5Grp hOwn4
  have hPriv5 : StPrivOwn Hw stRaw m5 := by
    obtain ⟨mB, mK1, hu1, hd1, hB, hK1⟩ := sep_iff.mp (by fperm hm4Grp :
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) ⋆
        ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
          cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
          cell64 (addrs.tcCtx + 24#64) pF) ⋆ Eq mRm4)) m4)
    obtain ⟨mf1, _, huk1, _, hf1, hreq1⟩ := sep_iff.mp hK1
    obtain ⟨mA, mK2, hu2, hd2, hA, hK2⟩ := sep_iff.mp (by fperm hm5Grp :
      ((lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
        lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw) ⋆
        ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
          cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
          cell64 (addrs.tcCtx + 24#64) pF) ⋆ Eq mRm4)) m5)
    obtain ⟨mf2, _, huk2, _, hf2, hreq2⟩ := sep_iff.mp hK2
    subst hreq1; subst hreq2
    have hfeq := loop7_sixCells_det stRaw rt pool envPtr addrs.tcCtx pH pM pF mf1 mf2 hf1 hf2
    subst hfeq
    have hkeq : mK1 = mK2 := huk1.symm.trans huk2
    subst hkeq
    exact hHeap.tcStateExt.stPrivOwn_local hDom45 hDom45b (by fperm hm4All)
      (sep_iff.mpr ⟨mB, mK1, hu1, hd1, hB, rfl⟩)
      (sep_iff.mpr ⟨mA, mK1, hu2, hd2, hA, rfl⟩) hPriv4
  let scrF := SfIndScratchFrameH StLiveMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
    pW pI pC pS pT pD
  have hDen5 : sfOpsDenEnvFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
      (fun H => scrF H ⋆ ExtFrame)
      (fun H m => StPrivOwn H stRaw m ∧ SfScratchOwned ScratchOwn kept3 m)
      m5 envPtr lkenv := by
    have hCore5 : ((LkLiveHeapExtCore rt Hw ⋆ opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv) ⋆
        (StLiveMem Hw stRaw rt pool envPtr ⋆
         lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
         ExtFrame ⋆ Fw)) m5 := by dsimp only [restW] at hP5; fperm hP5
    have hScr1 : (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
        (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr Hw envPtr lkenv ⋆
         StLiveMem Hw stRaw rt pool envPtr ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
         ExtFrame ⋆ Fw)) m5 := by
      have t1 := sep_mono
        (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr Hw envPtr lkenv)
        (fun _ hc => ⟨eW, pW0, hc⟩) hCore5
      fperm t1
    have hScr2 := sep_mono
      (P' := fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
        lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m)
      (fun _ hc => ⟨pH, pM, pF, 0#32, 0#32, hc⟩) hScr1
    exact ⟨Hw, Fw, hLew, ⟨hPriv5, hOwn5⟩, by dsimp only [scrF, SfIndScratchFrameH]; fperm hScr2⟩
  have hDeclAt5 : SfIndDeclAt rt lps np tys m5 declPtr :=
    ⟨Hw, lkLiveHeapExtCore_to_inv (by fperm hP5),
     liveDeclIn_mono_on hLew (heapClosed_reach H0 Roots) (TwoZoneReach.root hRootDecl) hDecl0⟩
  have hRoM : SfIndOpsRoMatch ro pW pI pC pS pT pD := ⟨hW, hI, hC, hS, hT, hD⟩
  have hAddS := (hIndF stRaw ctxRaw opsRaw pW pI pC pS pT pD hRoM).ind_step_p
    hDen5 hDeclAt5 hNonNest hHook (hk5 m5 hm5Rm)
  refine hHeap.addInd_mono _ _ _ _ _ _ hAddS fun ⟨irc, ⟨⟩⟩ m6 ⟨⟨inE, Ri, hm6, hd6⟩, hRes6⟩ => ?_
  refine ⟨inE, Ri, hm6, ?_⟩
  by_cases hirc : irc = 0#32
  · subst hirc
    obtain ⟨lkenv', ⟨H6, F6, hLe6, ⟨hPriv6, hOwn6⟩, hSep6⟩, hPost6⟩ := hRes6 rfl
    have hSep6' : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H6 envPtr lkenv' ⋆
        ((scrF H6 ⋆ ExtFrame) ⋆ F6)) m6 := by dsimp only [scrF]; fperm hSep6
    obtain ⟨mCore6, mRest6, hu6, hd6s, ⟨e6, p6, hCore6⟩, hEF6⟩ := sep_iff.mp hSep6'
    let opsM6 : Mem 64 → Prop :=
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx e6 p6
    let P6 : Mem 64 → Prop :=
      region opsRaw 56 ⋆ region ctxRaw 40 ⋆
      ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
      opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame
    have hFlat6 : (LkLiveHeapExtCore rt H6 ⋆ StLiveMem H6 stRaw rt pool envPtr ⋆ P6 ⋆ F6) m6 := by
      have t : ((LkLiveHeapExtCore rt H6 ⋆ opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv') ⋆
        ((scrF H6 ⋆ ExtFrame) ⋆ F6)) m6 := sep_iff.mpr ⟨mCore6, mRest6, hu6, hd6s, hCore6, hEF6⟩
      have t1 : ((fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
            lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
          (LkLiveHeapExtCore rt H6 ⋆ StLiveMem H6 stRaw rt pool envPtr ⋆
           lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
           ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
           opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame ⋆ F6)) m6 := by
        dsimp only [scrF, SfIndScratchFrameH] at t; fperm t
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      have t3 := sep_mono (P' := region opsRaw 56) (fun _ ho => lkSfIndTcOpsMem_to_region ho)
        (by fperm t2 : (lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆ _) m6)
      dsimp only [P6]; fperm t3
    have hDisj6 : SfScratchDisjFromTcState stRaw P6 kept3 := by
      intro bp hbp
      simp only [kept3, List.mem_cons] at hbp
      rcases hbp with rfl | rfl | rfl | hmem
      · exact Or.inr fun mP hP =>
          sep_mem_of_left (by
            dsimp only [P6] at hP
            fperm hP : (region opsRaw 56 ⋆ (region ctxRaw 40 ⋆
              ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
              opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame)) mP)
            (fun _ hr => region_mem_base (by decide) hr)
      · exact Or.inr fun mP hP =>
          sep_mem_of_left (by
            dsimp only [P6] at hP
            fperm hP : (region ctxRaw 40 ⋆ (region opsRaw 56 ⋆
              ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
              opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame)) mP)
            (fun _ hr => region_mem_base (by decide) hr)
      · exact Or.inl rfl
      · rcases hKeptIn bp hmem with hOp | hExt
        · exact Or.inr fun mP hP => by
            rw [hOp]
            exact sep_mem_of_left (by
              dsimp only [P6, opsM6] at hP; unfold lkAddDeclTcOpsMem at hP
              fperm hP : (cell64 opsPtr addrs.checkFn ⋆
                (cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
                 cell64 (opsPtr + 16#64) addrs.isPropFn ⋆
                 cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
                 cell64 (opsPtr + 32#64) addrs.addIndFn ⋆
                 cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
                 cell (t := i32) (opsPtr + 48#64) e6 ⋆
                 cell (t := i32) (opsPtr + 52#64) p6 ⋆
                 region opsRaw 56 ⋆ region ctxRaw 40 ⋆
                 ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
                 lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame)) mP) (fun _ => cell64_mem_base)
        · exact Or.inr fun mP hP =>
            sep_mem_of_left (by
              dsimp only [P6] at hP
              fperm hP : (ExtFrame ⋆ (region opsRaw 56 ⋆ region ctxRaw 40 ⋆
                ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
                opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv')) mP) hExt
    refine hHeap.tcStateExt.stDest_mono _ _ _ _ _ _
      (hHeap.tcStateExt.stDest_pres_ext hFlat6 hPriv6 hOwn6 hDisj6 hd6)
      fun () m7 ⟨h7, H7, F7, hLe67, hm7, hOwn7⟩ => ?_
    have hOwnOp7 : ScratchOwn 56#64 opsRaw m7 := hOwn7 (56#64, opsRaw) List.mem_cons_self
    have hOwnK7 : SfScratchOwned ScratchOwn ((40#64, ctxRaw) :: (216#64, stRaw) :: kept) m7 :=
      fun bp hbp => hOwn7 bp (List.mem_cons_of_mem _ hbp)
    have hm7' : (LkLiveHeapExtCore rt H7 ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
        (region stRaw 216 ⋆ region ctxRaw 40 ⋆ ScratchPad 216#64 stRaw ⋆
         ScratchPad 40#64 ctxRaw ⋆ opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆
         ExtFrame ⋆ F7)) m7 := by dsimp only [P6] at hm7; fperm hm7
    refine hHeap.mheapExt.free_mono _ _ _ _ _ _
      (hHeap.mheapExt.free_pres (sz := 56#64) (by decide) hop hm7' hOwnOp7 hOwnK7
        (fun bp hbp => (hNeOp bp hbp).symm) h7)
      fun () m8 ⟨h8, hm8, hOwn8⟩ => ?_
    have hOwnCx8 : ScratchOwn 40#64 ctxRaw m8 := hOwn8 (40#64, ctxRaw) List.mem_cons_self
    have hOwnK8 : SfScratchOwned ScratchOwn ((216#64, stRaw) :: kept) m8 :=
      fun bp hbp => hOwn8 bp (List.mem_cons_of_mem _ hbp)
    have hm8' : (LkLiveHeapExtCore rt H7 ⋆ region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
        (region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆
         opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame ⋆ F7)) m8 := by fperm hm8
    refine hHeap.mheapExt.free_mono _ _ _ _ _ _
      (hHeap.mheapExt.free_pres (sz := 40#64) (by decide) hcx hm8' hOwnCx8 hOwnK8
        (fun bp hbp => (hNeCx bp hbp).symm) h8)
      fun () m9 ⟨h9, hm9, hOwn9⟩ => ?_
    have hOwnSt9 : ScratchOwn 216#64 stRaw m9 := hOwn9 (216#64, stRaw) List.mem_cons_self
    have hOwnK9 : SfScratchOwned ScratchOwn kept m9 :=
      fun bp hbp => hOwn9 bp (List.mem_cons_of_mem _ hbp)
    have hm9' : (LkLiveHeapExtCore rt H7 ⋆ region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆
        (opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame ⋆ F7)) m9 := by fperm hm9
    refine hHeap.mheapExt.free_mono _ _ _ _ _ _
      (hHeap.mheapExt.free_pres (sz := 216#64) (by decide) hst hm9' hOwnSt9 hOwnK9
        (fun bp hbp => (hNeSt bp hbp).symm) h9)
      fun () m10 ⟨h10, hm10, hOwn10⟩ => ?_
    have hD10 : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) m10 envPtr lkenv' := by
      have t0 : (lkEnvLiveMem H6 envPtr lkenv' ⋆
          (LkLiveHeapExtCore rt H7 ⋆ opsM6 ⋆ ExtFrame ⋆ F7)) m10 := by fperm hm10
      have t1 := sep_mono (P' := lkEnvLiveMem H7 envPtr lkenv')
        (fun _ h => lkEnvLiveMem_mono hLe67 h) t0
      have t2 : ((LkLiveHeapExtCore rt H7 ⋆ opsM6 ⋆ lkEnvLiveMem H7 envPtr lkenv') ⋆
        (ExtFrame ⋆ F7)) m10 := by fperm t1
      have t3 := sep_mono
        (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H7 envPtr lkenv')
        (fun _ hc => ⟨e6, p6, hc⟩) t2
      exact ⟨H7, F7, hLe6.trans hLe67.to_on, hOwn10, by fperm t3⟩
    have hfin0 : lkSfResolveIndErr 0#32 inE = 0#32 :=
      (lkSfResolveIndErr_eq_zero_iff 0#32 inE).mpr rfl
    dsimp only at h10 ⊢; rw [hfin0] at h10 ⊢
    refine loop7_sfWriteOptU32_mono (fun m11 ⟨hq, hD11⟩ =>
        ⟨hq, fun _ => ⟨lkenv', hD11, hPost6⟩⟩)
      (sfWriteOptU32_preserves_sfOpsDenEnvFramed_ext
        (sfScratchOwned_extLocal hHeap.mheapExt.own_local kept) hD10 h10)
  · have hfinNe : lkSfResolveIndErr irc inE ≠ 0#32 := lkSfResolveIndErr_ne_zero hirc
    refine hHeap.tcStateExt.stDest_mono _ _ _ _ _ _ hd6 fun () _ h7 =>
      hHeap.mheapExt.free_mono _ _ _ _ _ _ h7 fun () _ h8 =>
        hHeap.mheapExt.free_mono _ _ _ _ _ _ h8 fun () _ h9 =>
          hHeap.mheapExt.free_mono _ _ _ _ _ _ h9 fun () m10 h10 =>
            hErr (lkSfResolveIndErr irc inE) m10 hfinNe h10

/-! ## 5. Headroom-7 `.inductDecl` Payload & Compiled `lk_env_add_decl.body` Soundness -/

/-- Headroom-7 `.inductDecl` staging payload for compiled `lk_env_add_decl.body`:
identical layout/error-slot obligations to `AddDeclPayloadCastB`, but returning a headroom-7
`SfIndLoop7MetaStep` (preserving `WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7
∧ GEnvInv`) on `rc = 0#32`! -/
@[expose] def AddDeclPayloadCastB7Induct
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (isU : Bool)
    (m : Mem 64) : Prop :=
  isTaggedScalar declPtr = false ∧
  (∀ hdr Rh, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ Rh) m → hdr.tag = 6#8) ∧
  (∀ indFn Ri, (cell64 (opsPtr + 32#64) indFn ⋆ Ri) m → indFn = addrs.addIndFn) ∧
  (∀ tcCtx oldE R1, (cell64 (opsPtr + 40#64) tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) oldE ⋆ R1) m →
    tcCtx = addrs.tcCtx) ∧
  (∀ mR mw oldE,
    (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m →
    (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw →
    den.denEnv mw envPtr lkenv) ∧
  ∀ {mw : Mem 64} {Q : Post [i32]},
    den.denEnv mw envPtr lkenv → isU = false →
    Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q (fun _ _ _ _ => False) →
    Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
      (fun (rc, ()) m1 =>
        Q (rc, ()) m1 ∧
        (rc = 0#32 → (∃ R, (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ R) m1) →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl),
            den.denEnv m1 envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            RespectsStdHooks (.induct vd) ∧
            ∃ okInd7 Msem', SfIndLoop7MetaStep GEnvInv budSub bud env oc lkenv' vd okInd7 Msem'))
      (fun _ _ _ _ => False)

/-- Instantiates `AddDeclPayloadCastB7Induct` from populated-cache freeing-safe
`LkIndHeapExtFaithful` + `#63`'s `AddIndFaithfulB` + `SfIndLoop7StepOracle`! -/
theorem addDeclPayloadCastB7_of_induct_phase1_ext
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StPrivOwn : LkHeapMap → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapExtFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad ScratchOwn StLiveMem StPrivOwn pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub S_addInd
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH StLiveMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H m => StPrivOwn H stRaw m ∧
            SfScratchOwned ScratchOwn
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    (hOracle : SfIndLoop7StepOracle GEnvInv budSub bud env oc lkenv lps np tys) :
    AddDeclPayloadCastB7Induct GEnvInv budSub bud oc Ψ ro
      (sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr lps np tys isU m := by
  obtain ⟨_, hns, htag, _, _⟩ := liveDeclIn_induct_layout hinv hdecl
  refine ⟨hns, htag,
    fun indFn Ri hmi => (sfOpsDenEnvFramed_ops_slot hEnv hmi).2.2.2.2.1 rfl,
    fun tcCtx oldE R1 hm1 =>
      (sfOpsDenEnvFramed_ops_slot hEnv (by rw [sep_assoc] at hm1; exact hm1)).2.2.2.2.2 rfl,
    fun mR mw oldE hm hmw => sfOpsDenEnvFramed_ext_err_replace
      (sfScratchOwned_extLocal hHeap.mheapExt.own_local kept) hEnv hm hmw,
    fun {mw} {Q} hDenW hisU hPsi => ?_⟩
  refine hHeap.psi_refines_adAddInd (fun hSpec => ?_) hPsi
  have hS := lkSfAdAddInductiveSpec_phase1_soundP_ext hKeptIn (hdecl0 hisU) hRootDecl hNonNest
    hHook hHeap
    (fun stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo =>
      addIndFaithfulB_to_P hHeap.addInd_mono (hIndF stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo))
    hDenW hSpec
  exact lkSfAdAddInductiveSpec_mono_e hHeap.mheapExt.mal_mono hHeap.mheapExt.free_mono
    hHeap.tcStateExt.stInit_mono
    (lkSfAdAddInductiveRunSpec_mono_e hHeap.tcStateExt.stDest_mono hHeap.mheapExt.free_mono
      hHeap.addInd_mono)
    _ mw _ _ _ _ hS fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hres⟩ =>
      ⟨hq, fun hrc _ => by
        obtain ⟨lkenv', hD', vd, okInd, hA, hDom, hW8, hSh⟩ := hres hrc
        exact ⟨lkenv', vd, hD', hA, hDom, hSh, hOracle lkenv' vd okInd hA hDom hW8 hSh⟩⟩

/-- Direct headroom-7 counterpart (`addDeclPayloadCastB7_of_induct_phase1_ext7`):
instantiates `AddDeclPayloadCastB7Induct` from `LkIndHeapExtFaithful` + direct `AddIndFaithfulB7`
(`InductWFB InBound7`, ZERO downgrade!) + `SfIndLoop7StepOracle7`! -/
theorem addDeclPayloadCastB7_of_induct_phase1_ext7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StLiveMem : LkHeapMap → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StPrivOwn : LkHeapMap → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapExtFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad ScratchOwn StLiveMem StPrivOwn pool envPtr declPtr opsPtr)
    (hIndF7 : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB7 budSub S_addInd
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH StLiveMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H m => StPrivOwn H stRaw m ∧
            SfScratchOwned ScratchOwn
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    (hOracle7 : SfIndLoop7StepOracle7 GEnvInv budSub bud env oc lkenv lps np tys) :
    AddDeclPayloadCastB7Induct GEnvInv budSub bud oc Ψ ro
      (sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr lps np tys isU m := by
  obtain ⟨_, hns, htag, _, _⟩ := liveDeclIn_induct_layout hinv hdecl
  refine ⟨hns, htag,
    fun indFn Ri hmi => (sfOpsDenEnvFramed_ops_slot hEnv hmi).2.2.2.2.1 rfl,
    fun tcCtx oldE R1 hm1 =>
      (sfOpsDenEnvFramed_ops_slot hEnv (by rw [sep_assoc] at hm1; exact hm1)).2.2.2.2.2 rfl,
    fun mR mw oldE hm hmw => sfOpsDenEnvFramed_ext_err_replace
      (sfScratchOwned_extLocal hHeap.mheapExt.own_local kept) hEnv hm hmw,
    fun {mw} {Q} hDenW hisU hPsi => ?_⟩
  refine hHeap.psi_refines_adAddInd (fun hSpec => ?_) hPsi
  have hS := lkSfAdAddInductiveSpec_phase1_soundP_ext hKeptIn (hdecl0 hisU) hRootDecl hNonNest
    hHook hHeap
    (fun stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo =>
      addIndFaithfulB7_to_P hHeap.addInd_mono (hIndF7 stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo))
    hDenW hSpec
  exact lkSfAdAddInductiveSpec_mono_e hHeap.mheapExt.mal_mono hHeap.mheapExt.free_mono
    hHeap.tcStateExt.stInit_mono
    (lkSfAdAddInductiveRunSpec_mono_e hHeap.tcStateExt.stDest_mono hHeap.mheapExt.free_mono
      hHeap.addInd_mono)
    _ mw _ _ _ _ hS fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hres⟩ =>
      ⟨hq, fun hrc _ => by
        obtain ⟨lkenv', hD', vd, okInd, hA, hDom, hW7, hSh⟩ := hres hrc
        exact ⟨lkenv', vd, hD', hA, hDom, hSh, hOracle7 lkenv' vd okInd hA hDom hW7 hSh⟩⟩

/-- **Compiled `lk_env_add_decl.body` Headroom-7 `.inductDecl` Preservation Theorem
(`addDeclStep_induct_castB7_sound`)**:
unwraps `lkAddDeclIndFullEnv_unwrap_add_decl` and executes compiled **`lk_env_add_decl.body`**
inside `600`-fn **`lkAddDeclIndFullMod`** on `.inductDecl lps np tys isU`, preserving the FULL
headroom-7 invariant `WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7 ∧ GEnvInv`
via `DeclAddOutcomeCastB7`! -/
theorem addDeclStep_induct_castB7_sound
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : Env.InductiveCicBridge.LkHeapDen} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {m : Mem 64} {Q : Post [i32]}
    (hState : SfLoop7State GEnvInv budSub bud oc lkenv env Msem)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hpay : AddDeclPayloadCastB7Induct GEnvInv budSub bud oc Ψ ro den addrs env lkenv
      rt pool envPtr declPtr opsPtr lps np tys isU m)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            den.denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc
              (.inductDecl lps np tys isU) budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  obtain ⟨Q2, hDecl, hQ2⟩ := lkAddDeclIndFullEnv_unwrap_add_decl hPre
  refine lk_env_add_decl_full_wpRoInd Γext Ψ hΨm ro hcs (lkAddDeclIndFullEnv_enter_add_decl ?_)
  let Q2' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (if ok then 0#32 else err, ()) m' ∧
    ((if ok then 0#32 else err) = 0#32 →
      ∃ budSub' bud' lkenv' env' oc',
        den.denEnv m' envPtr lkenv' ∧
        DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc
          (.inductDecl lps np tys isU) budSub' bud' lkenv' env' oc')
  have hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m' :=
    fun e m' he hq => ⟨hQ2 false e m' hq, fun h => absurd h he⟩
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; exact hErr 13#32 m (by decide) hDecl
  rw [ite_eq_right h0] at hDecl ⊢
  obtain ⟨hns, htag, hSlot, hCtx, hErrZ, hIndStage⟩ := hpay
  rw [hns] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)] at hbr ⊢
  dsimp only [lkTcAddInductiveSpec] at hbr ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hops] at hbr ⊢
  rcases hbr with ⟨indFn, Ri, hmi, hbr1⟩; refine ⟨indFn, Ri, hmi, ?_⟩
  by_cases hi0 : indFn = 0#64
  · rw [ite_eq_left hi0] at hbr1 ⊢; exact hErr 13#32 m (by decide) hbr1
  rw [ite_eq_right hi0] at hbr1 ⊢
  have rflInd : indFn = addrs.addIndFn := hSlot indFn Ri hmi; subst rflInd
  rcases hbr1 with ⟨tcCtx, oldE, R1, hm1, hk1⟩
  have rflTc : tcCtx = addrs.tcCtx := hCtx tcCtx oldE R1 hm1; subst rflTc
  obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame
    (fun _ _ h1 h2 => h1.symm.trans h2) hm1
  refine ⟨addrs.tcCtx, oldE, Eq mR1, hm1T, fun mw hmw => ?_⟩
  obtain ⟨hmwR, hmwO⟩ := hFrame1 mw hmw
  refine (hΨm ro) _ _ _ _ _ _ _ (hIndStage (hErrZ mO1 mw oldE hmO1 hmwO) hpol (hk1 mw hmwR)) ?_
  rintro ⟨rc, ⟨⟩⟩ m1 ⟨h1, hres⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h1 ⊢; exact hErr rc m1 hrc h1
  rw [ite_eq_right hrc] at h1 ⊢
  have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  rcases h1 with ⟨eb, R2, hm2, hbr2⟩; refine ⟨eb, R2, hm2, ?_⟩
  by_cases heb : eb ≠ 0#32
  · rw [ite_eq_left heb] at hbr2 ⊢; exact hErr eb m1 heb hbr2
  rw [ite_eq_right heb] at hbr2 ⊢
  have heb0 : eb = 0#32 := Classical.not_not.mp heb; subst heb0
  obtain ⟨lkenv', vd, hDen', hadd, hdom, hstd, okInd7, Msem', hstep⟩ := hres rfl ⟨R2, hm2⟩
  obtain ⟨hS', hStep7, hle⟩ := sfLoop7State_step_induct hState hadd hdom hstd hstep
  exact ⟨hQ2 true 0#32 m1 hbr2, fun _ =>
    ⟨_, _, lkenv', vd.addInduct env, _, hDen',
     ⟨hS'.wf7, hS'.tr7, hS'.fresh, ⟨_, hS'.meta7⟩, hS'.genv, hle, vd, rfl, hadd, hStep7⟩⟩⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkSfAdAddInductiveSpec_phase1_soundP_ext
#assert_std3 AddDeclPayloadCastB7Induct
#assert_std3 addDeclPayloadCastB7_of_induct_phase1_ext
#assert_std3 addDeclPayloadCastB7_of_induct_phase1_ext7
#assert_std3 addDeclStep_induct_castB7_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Walk
