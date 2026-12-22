/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDecl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.StepSimp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Single-File Driver — `lk_sf_v2_check_decl_hooks` WP, Total Safety & `WFStd3CastB`
(`SingleFile/UnivV2DriverWpDeclStep`)

`0` ISA imports, `framecalc.check true`, `autoImplicit false`, `XPost := False`, `#assert_std3`,
`0` `sorry`/`axiom`/`unsafe`/`maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev`:
1. Exact `Func.wpRoInd` WPs for `lk_sf_v2_check_decl_hooks` and `lk_sf_v2_check_decl`.
2. Total memory safety (`SfDeclStepTotalSafe`, `0` leaks) + Layer-1 leaf wiring (MR 98 + MR 106).
3. Universal `WFStd3CastB` / `SfDeclLoopInvCastB` preservation (`7/7` decl kinds, policy-free loop).
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpDeclStep

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.StepSimp
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.ProofsLeanObj Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.QuotProofs Env.AddDecl Env.AddDeclProofs
open Env.AddDeclFullCert Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp FullWpCanon FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddIndTotalSafeBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeAddDeclBase UnivDeclStepTotalSafeAddDeclHelpers
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivLeafQuotSafeCore UnivLeafUpdQuotSafeUpd
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivAddDeclCoreWpBase UnivAddDeclCoreWp
open UnivGEnvIndBase UnivGEnvIndQuotStep UnivGEnvIndQuotTop
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileTcBase
open UnivSingleFileDeclLoop UnivV2DriverWpRo
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

set_option framecalc.check true
set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DriverWpDeclStep leaked arch imports: {arch.toList}"

private theorem checkDeclV2_ctxOps_init {rt : BitVec 64} {H : LkHeapMap}
    {P K : Mem 64 → Prop}
    {ctxRaw opsRaw st hooks pChk pES pIP pDE pAI : BitVec 64}
    {c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
    {o0 o1 o2 o3 o4 o5 : BitVec 64} {o6 o7 : BitVec 32} {m2 m3 mRm : Mem 64}
    (hLoc : SfHeapCoreLocal rt K)
    (hP : ((LkLiveHeapInvCore rt H ⋆ P) ⋆ (region ctxRaw 40 ⋆ region opsRaw 56)) m2)
    (hm2 : ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRm) m2)
    (hm3 : ((lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆ Eq mRm) m3)
    (hK : K m2) :
    ((LkLiveHeapInvCore rt H ⋆ P) ⋆ (lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)) m3 ∧ K m3 :=
  sep_sameDom_replace_coreLocal hLoc
    (dom := fun k => (∃ i : Nat, i < 40 ∧ k = ctxRaw + BitVec.ofNat 64 i) ∨
      (∃ i : Nat, i < 56 ∧ k = opsRaw + BitVec.ofNat 64 i))
    (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h)
    (fun _ h => sep_dom_iff
      (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkAddDeclTcOpsMem_to_region ho)) h)
    hP hm2 hm3 hK

private theorem lkSfCtxMem_eq_sfCtxMem_v2 (ctx st hooks mrd fuel : BitVec 64)
    (le pad : BitVec 32) :
    lkSfCtxMem ctx st hooks mrd fuel le pad = sfCtxMem ctx st hooks mrd fuel le pad := rfl

private theorem lkAddDeclTcOpsMem_eq_sfAdOpsMem_v2 (ops f0 f1 f2 f3 f4 f5 : BitVec 64)
    (e0 e1 : BitVec 32) :
    lkAddDeclTcOpsMem ops f0 f1 f2 f3 f4 f5 e0 e1 = sfAdOpsMem ops f0 f1 f2 f3 f4 f5 e0 e1 := rfl

private theorem bagAdd_assoc_l (a b c : Bag) : bagAdd (bagAdd a b) c = bagAdd a (bagAdd b c) := by
  funext q; simp only [bagAdd]; omega

private theorem bagAdd_pull_ex (ex1 ex2 a b c d : Bag) :
    bagAdd ex2 (bagAdd a (bagAdd b (bagAdd c (bagAdd ex1 d)))) =
      bagAdd (bagAdd ex2 ex1) (bagAdd a (bagAdd b (bagAdd c d))) := by
  funext q; simp only [bagAdd]; omega

private theorem sep_tighten_r_v2 {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    ∃ mQ, (P ⋆ Eq mQ) m ∧ Q mQ := by
  obtain ⟨mP, mQ, hu, hd, hP, hQ⟩ := sep_iff.mp h
  exact ⟨mQ, sep_iff.mpr ⟨mP, mQ, hu, hd, hP, rfl⟩, hQ⟩

private theorem region_disj_not_mem {p : BitVec 64} {n : Nat} {mX m : Mem 64} {R : Mem 64 → Prop}
    (hn : 0 < n) (h : (region p n ⋆ Eq mX ⋆ R) m) : p ∉ mX := fun hp =>
  sep_disjoint_mem_ne (by fperm h : (region p n ⋆ (Eq mX ⋆ R)) m)
    (fun _ hr => region_mem_base hn hr) (fun _ hb => sep_mem_of_left hb (fun _ heq => heq ▸ hp)) rfl

private theorem region_not_in_eq3 {p1 p2 : BitVec 64} {n1 n2 : Nat} {mA mB mC m : Mem 64}
    {R : Mem 64 → Prop} (h1 : 0 < n1) (h2 : 0 < n2)
    (h : (region p1 n1 ⋆ region p2 n2 ⋆ Eq mA ⋆ Eq mB ⋆ Eq mC ⋆ R) m) :
    p1 ∉ mA ∧ p1 ∉ mB ∧ p1 ∉ mC ∧ p2 ∉ mA ∧ p2 ∉ mB ∧ p2 ∉ mC :=
  ⟨region_disj_not_mem h1
     (by fperm h : (region p1 n1 ⋆ Eq mA ⋆ (region p2 n2 ⋆ Eq mB ⋆ Eq mC ⋆ R)) m),
   region_disj_not_mem h1
     (by fperm h : (region p1 n1 ⋆ Eq mB ⋆ (region p2 n2 ⋆ Eq mA ⋆ Eq mC ⋆ R)) m),
   region_disj_not_mem h1
     (by fperm h : (region p1 n1 ⋆ Eq mC ⋆ (region p2 n2 ⋆ Eq mA ⋆ Eq mB ⋆ R)) m),
   region_disj_not_mem h2
     (by fperm h : (region p2 n2 ⋆ Eq mA ⋆ (region p1 n1 ⋆ Eq mB ⋆ Eq mC ⋆ R)) m),
   region_disj_not_mem h2
     (by fperm h : (region p2 n2 ⋆ Eq mB ⋆ (region p1 n1 ⋆ Eq mA ⋆ Eq mC ⋆ R)) m),
   region_disj_not_mem h2
     (by fperm h : (region p2 n2 ⋆ Eq mC ⋆ (region p1 n1 ⋆ Eq mA ⋆ Eq mB ⋆ R)) m)⟩

private theorem v2_decl_lift_roots
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop}
    {needRoots hBag restRoots ex : Bag} {rt envRaw stRaw : BitVec 64}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData}
    {st0 st1 st2 : DecodeSt} {R : Mem 64 → Prop} {m : Mem 64}
    (hTcPres : ∀ {sA sB : DecodeSt} {sR eR : BitVec 64} {td : LkDecodeTcStateData},
      TcInv sA sR eR td → lkDecodeModel.PreservesRoots sA sB td.bag → TcInv sB sR eR td)
    (hHookPres : ∀ {sA sB : DecodeSt} {hb : Bag} (mH : Mem 64),
      HookInv sA hb mH → lkDecodeModel.PreservesRoots sA sB hb →
      (∀ q, 0 < needRoots q → ∀ v, lkDecodeModel.den sA q v → lkDecodeModel.den sB q v) →
      HookInv sB hb mH)
    (hEnv : sfSafeEnvInv st0 envRaw envData) (hTc : TcInv st0 stRaw envRaw tcData)
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hp01 : lkDecodeModel.PreservesRoots st0 st1
      (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))))
    (hp12 : lkDecodeModel.PreservesRoots st1 st2
      (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))))
    (hm : (lkDecodeModel.inv rt st2
        (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots)))) ⋆
      envData.mem st1 envRaw ⋆ tcData.mem st1 stRaw rt 0#64 envRaw ⋆ HookInv st1 hBag ⋆ R) m) :
    sfSafeEnvInv st2 envRaw envData ∧ TcInv st2 stRaw envRaw tcData ∧
    (lkDecodeModel.inv rt st2
        (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots)))) ⋆
      envData.mem st2 envRaw ⋆ tcData.mem st2 stRaw rt 0#64 envRaw ⋆ HookInv st2 hBag ⋆ R) m := by
  have hp02 := hp01.trans hp12
  have hwf : LkHeapWf st2.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm)).2.2.1
  have hEnv2 : sfSafeEnvInv st2 envRaw envData :=
    sfSafeEnvInv_preserve hEnv
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
        (hp02.mono fun _ hq => bagAdd_pos_left hq)) hwf
  have hTc2 : TcInv st2 stRaw envRaw tcData :=
    hTcPres hTc (hp02.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
  have hm1 := sep_mono (P := envData.mem st1 envRaw)
    (fun _ he => lkDecodeEnvData_preserve_on he fun q sz tk _ hl => hp12.2 q sz tk hl)
    (by fperm hm)
  have hm2 := sep_mono (P := tcData.mem st1 stRaw rt 0#64 envRaw)
    (fun _ ht => lkDecodeTcStateData_preserve_on ht fun q sz tk _ hl => hp12.2 q sz tk hl)
    (by fperm hm1)
  have hm3 := sep_mono (P := HookInv st1 hBag)
    (fun mH hh => hHookPres mH hh
      (hp12.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
      (fun q hqn v hv =>
        hp12.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (hNeed q hqn)))) hv))
    (by fperm hm2)
  exact ⟨hEnv2, hTc2, by fperm hm3⟩

public section

/-! ## 1. Exact `lk_sf_v2_check_decl_hooks` & `lk_sf_v2_check_decl` Specs & Compiled WPs -/

/-- Symbol-table match predicate for V2's `5` `AddDecl` callbacks (`lk_sf_v2_ad_*`). -/
@[expose] def lkSfV2AdOpsRoMatch (ro : RoState)
    (pChk pES pIP pDE pAI : BitVec 64) : Prop :=
  ro.codeAddr "lk_sf_v2_ad_check" = some pChk ∧
  ro.codeAddr "lk_sf_v2_ad_ensure_sort" = some pES ∧
  ro.codeAddr "lk_sf_v2_ad_is_prop" = some pIP ∧
  ro.codeAddr "lk_sf_v2_ad_is_def_eq" = some pDE ∧
  ro.codeAddr "lk_sf_v2_ad_add_inductive" = some pAI

/-- Exact CPS specification of `lk_sf_v2_check_decl_hooks`:
null & upstream guards → `lk_sf_v2_decl_depth_no_mdata(rt, decl, 64)` →
`lk_sf_v2_check_std3_decl(rt, pool, env, decl)` → allocate `ctx` (`40` B, `(64, 128)`) and `ops`
(`56` B, `lk_sf_v2_ad_*`) → `lk_env_add_decl` → free `ops`, free `ctx`. -/
@[expose] def lkSfV2CheckDeclHooksSpec (ro : RoState)
    (S_gd : Spec [i64, i64, i64] [i32])
    (S_s3 : Spec [i64, i64, i64, i64] [i32])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, st, decl, checkFlag, hooks, ()) m Q _ =>
    if rt = 0#64 ∨ st = 0#64 then Q (13#32, ()) m
    else ∃ (env upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (st + 16#64) env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m ∧
      if env = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64 then Q (13#32, ()) m
      else lkCps S_gd (rt, decl, 64#64, ()) (fun (gd, ()) m0a =>
        if gd = 2#32 then Q (15#32, ()) m0a
        else if gd = 0#32 then Q (13#32, ()) m0a
        else lkCps S_s3 (rt, pool, env, decl, ()) (fun (s3, ()) m0b =>
          if s3 = 2#32 then Q (15#32, ()) m0b
          else if s3 = 0#32 then Q (13#32, ()) m0b
          else lkCps S_mal (rt, 40#64, ()) (fun (ctxRaw, ()) m1 =>
            if ctxRaw = 0#64 then Q (15#32, ()) m1
            else lkCps S_mal (rt, 56#64, ()) (fun (opsRaw, ()) m2 =>
              if opsRaw = 0#64 then
                lkCps S_free (rt, ctxRaw, ()) (fun () m3 => Q (15#32, ()) m3) m2
              else ∃ (pChk pES pIP pDE pAI : BitVec 64)
                  (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
                  (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32) (Rm : Mem 64 → Prop),
                lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI ∧
                (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
                 lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Rm) m2 ∧
                ∀ m3,
                  (lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
                   lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 →
                  lkCps S_addDecl (rt, pool, env, decl, checkFlag, opsRaw, ()) (fun (rc, ()) m4 =>
                    lkCps S_free (rt, opsRaw, ()) (fun () m5 =>
                    lkCps S_free (rt, ctxRaw, ()) (fun () m6 => Q (rc, ()) m6) m5) m4) m3)
              m1) m0b) m0a) m

theorem lkSfV2CheckDeclHooksSpec_mono {ro : RoState}
    {S_gd : Spec [i64, i64, i64] [i32]} {S_s3 : Spec [i64, i64, i64, i64] [i32]}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hGdM : SpecMono S_gd) (hS3M : SpecMono S_s3)
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hAdM : SpecMono S_addDecl) :
    SpecMono (lkSfV2CheckDeclHooksSpec ro S_gd S_s3 S_mal S_free S_addDecl) := by
  rintro ⟨rt, pool, st, decl, cf, hooks, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2CheckDeclHooksSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
    refine ⟨env, upEnv, R0, hm0, ?_⟩
    by_cases he : env = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64
    · rw [ite_eq_left he] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right he] at hbr ⊢
      refine lkCps_mono hGdM hbr fun ⟨gd, ⟨⟩⟩ m0a h0a => ?_
      by_cases hg2 : gd = 2#32
      · rw [ite_eq_left hg2] at h0a ⊢; exact himp _ _ h0a
      · rw [ite_eq_right hg2] at h0a ⊢
        by_cases hg0 : gd = 0#32
        · rw [ite_eq_left hg0] at h0a ⊢; exact himp _ _ h0a
        · rw [ite_eq_right hg0] at h0a ⊢
          refine lkCps_mono hS3M h0a fun ⟨s3, ⟨⟩⟩ m0b h0b => ?_
          by_cases hs2 : s3 = 2#32
          · rw [ite_eq_left hs2] at h0b ⊢; exact himp _ _ h0b
          · rw [ite_eq_right hs2] at h0b ⊢
            by_cases hs0 : s3 = 0#32
            · rw [ite_eq_left hs0] at h0b ⊢; exact himp _ _ h0b
            · rw [ite_eq_right hs0] at h0b ⊢
              refine lkCps_mono hMaM h0b fun ⟨ctxRaw, ⟨⟩⟩ m1 h1 => ?_
              by_cases hc : ctxRaw = 0#64
              · rw [ite_eq_left hc] at h1 ⊢; exact himp _ _ h1
              · rw [ite_eq_right hc] at h1 ⊢
                refine lkCps_mono hMaM h1 fun ⟨opsRaw, ⟨⟩⟩ m2 h2 => ?_
                by_cases ho : opsRaw = 0#64
                · rw [ite_eq_left ho] at h2 ⊢
                  exact lkCps_mono hFrM h2 fun () m3 => himp _ _
                · rw [ite_eq_right ho] at h2 ⊢
                  rcases h2 with ⟨a, b, c, d, e, c0, c1, c2, c3, c4, c5,
                    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hRo, hm2, hk⟩
                  exact ⟨a, b, c, d, e, c0, c1, c2, c3, c4, c5,
                    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hRo, hm2, fun m3 hm3 =>
                      lkCps_mono hAdM (hk m3 hm3) fun ⟨rc, ⟨⟩⟩ m4 h4 =>
                        lkCps_mono hFrM h4 fun () m5 h5 =>
                          lkCps_mono hFrM h5 fun () m6 => himp _ _⟩

/-- Compiled QBE WP (`Func.wpRoInd`) for `lk_sf_v2_check_decl_hooks.body`. -/
theorem lk_sf_v2_check_decl_hooks_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_gd : Spec [i64, i64, i64] [i32]} {S_s3 : Spec [i64, i64, i64, i64] [i32]}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hGdM : SpecMono S_gd) (hS3M : SpecMono S_s3)
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hAdM : SpecMono S_addDecl)
    (hGd : Γ.Has "lk_sf_v2_decl_depth_no_mdata" S_gd)
    (hS3 : Γ.Has "lk_sf_v2_check_std3_decl" S_s3)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hAd : Γ.Has "lk_env_add_decl" S_addDecl) :
    ∀ xs m Q X, lkSfV2CheckDeclHooksSpec ro S_gd S_s3 S_mal S_free S_addDecl xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decl_hooks.body xs m Q X := by
  dsimp [lk_sf_v2_check_decl_hooks]; rintro ⟨rt, pool, st, decl, cf, hooks, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_decl_hooks_body; dsimp only [lkSfV2CheckDeclHooksSpec] at h
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hr : rt = 0#64
      · subst hr; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right h0] at h; have ⟨hrt, hst⟩ := not_or.mp h0
    rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
    by_cases he0 : env = 0#64
    · subst he0; simp only [true_or, ↓reduceIte] at hbr hm0; sym => fsteps
    · simp only [he0, ↓reduceIte, false_or] at hm0 hbr
      by_cases hdc : decl = 0#64
      · subst hdc; simp only [true_or, ↓reduceIte] at hbr; sym => fsteps
      · simp only [hdc, false_or] at hbr
        by_cases hu : upEnv ≠ 0#64
        · rw [ite_eq_left hu] at hbr; sym => fsteps
        · rw [ite_eq_right hu] at hbr
          have hu0 : upEnv = 0#64 := Classical.not_not.mp hu; subst hu0
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hGd hGdM hbr fun ⟨gd, ⟨⟩⟩ m0a h0a => ?_
            by_cases hg2 : gd = 2#32
            · subst hg2; simp only [↓reduceIte] at h0a; sym => fsteps
            · simp only [hg2, ↓reduceIte] at h0a
              by_cases hg0 : gd = 0#32
              · subst hg0; simp only [↓reduceIte] at h0a; sym => fsteps
              · simp only [hg0, ↓reduceIte] at h0a; sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hS3 hS3M h0a fun ⟨s3, ⟨⟩⟩ m0b h0b => ?_
                  by_cases hs2 : s3 = 2#32
                  · subst hs2; simp only [↓reduceIte] at h0b; sym => fsteps
                  · simp only [hs2, ↓reduceIte] at h0b
                    by_cases hs0 : s3 = 0#32
                    · subst hs0; simp only [↓reduceIte] at h0b; sym => fsteps
                    · simp only [hs0, ↓reduceIte] at h0b; sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hMal hMaM h0b fun ⟨ctxRaw, ⟨⟩⟩ m1 h1 => ?_
                        by_cases hc : ctxRaw = 0#64
                        · subst hc; simp only [↓reduceIte] at h1; sym => fsteps
                        · simp only [hc, ↓reduceIte] at h1; sym => fsteps; ftactic =>
                            refine wpRoInd_call_m hMal hMaM h1 fun ⟨opsRaw, ⟨⟩⟩ m2 h2 => ?_
                            by_cases ho : opsRaw = 0#64
                            · subst ho; simp only [↓reduceIte] at h2; sym => fsteps; ftactic =>
                                exact wpRoInd_call_m hFree hFrM h2 fun () m3 h3 => by sym => fsteps
                            · simp only [ho, ↓reduceIte] at h2
                              rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
                                o0, o1, o2, o3, o4, o5, o6, o7, Rm,
                                ⟨hA, hB, hC, hD, hE⟩, hm2, hk⟩
                              dsimp only [lkSfCtxMem, lkAddDeclTcOpsMem] at hm2 hk
                              sym => fsteps; ftactic =>
                                rename_i m3 hm3
                                have h3 := hk m3 (by framecalc using hm3)
                                refine wpRoInd_call_m hAd hAdM h3 fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_
                                refine wpRoInd_call_m hFree hFrM h4 fun () m5 h5 => ?_
                                exact wpRoInd_call_m hFree hFrM h5 fun () _ hq => by sym => fsteps

/-- Specification of the null-hooks wrapper `lk_sf_v2_check_decl`. -/
@[expose] def lkSfV2CheckDeclSpec
    (S_hooks : Spec [i64, i64, i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (rt, pool, st, decl, cf, ()) m Q _ =>
    lkCps S_hooks (rt, pool, st, decl, cf, 0#64, ()) Q m

theorem lkSfV2CheckDeclSpec_mono {S_hooks : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hH : SpecMono S_hooks) : SpecMono (lkSfV2CheckDeclSpec S_hooks) :=
  fun _ _ _ _ _ _ h himp => lkCps_mono hH h himp

theorem lk_sf_v2_check_decl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_hooks : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hHM : SpecMono S_hooks) (hH : Γ.Has "lk_sf_v2_check_decl_hooks" S_hooks) :
    ∀ xs m Q X, lkSfV2CheckDeclSpec S_hooks xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decl.body xs m Q X := by
  dsimp [lk_sf_v2_check_decl]; rintro ⟨rt, pool, st, decl, cf, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_decl_body; dsimp only [lkSfV2CheckDeclSpec] at h
  exact wpRoInd_call_m hH hHM h fun _ _ hq => hq

/-! ## 2. Total Memory Safety (`SfDeclStepTotalSafe`, `XPost := False`, `0` Leaks) -/

/-- **General V2 Decl-Step Total Memory Safety (`lkSfV2CheckDeclHooks_total_safe`):**
proves `SfDeclStepTotalSafe` (`XPost := False`, `0` leaks) for `lkSfV2CheckDeclHooksSpec` over
arbitrary `TcInv`, `HookInv`, `KeepRawHook`, and `needRoots` (covering Plain, Mode-V, and
NativeBin simultaneously!), parameterized cleanly via plain `∀` function-spec arguments for
`lk_sf_v2_decl_depth_no_mdata`, `lk_sf_v2_check_std3_decl`, and `lk_env_add_decl`! -/
theorem lkSfV2CheckDeclHooks_total_safe {ro : RoState}
    {S_gd : Spec [i64, i64, i64] [i32]} {S_s3 : Spec [i64, i64, i64, i64] [i32]}
    {S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {DeclPre : LkDecl → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {needRoots : Bag} {rt hooks pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    (hGdM : SpecMono S_gd) (hS3M : SpecMono S_s3) (hAdM : SpecMono S_addDecl)
    (hRo : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hTcPres : ∀ {st1 st2 : DecodeSt} {stRaw envRaw : BitVec 64} {td : LkDecodeTcStateData},
      TcInv st1 stRaw envRaw td → lkDecodeModel.PreservesRoots st1 st2 td.bag →
      TcInv st2 stRaw envRaw td)
    (hTcPresEx : ∀ {st1 st2 : DecodeSt} {stRaw envRaw bad : BitVec 64} {td : LkDecodeTcStateData},
      TcInv st1 stRaw envRaw td → lkDecodeModel.PreservesRootsExcept st1 st2 td.bag bad →
      TcInv st2 stRaw envRaw td)
    (hHookPres : ∀ {st1 st2 : DecodeSt} {hBag : Bag} (mH : Mem 64),
      HookInv st1 hBag mH → lkDecodeModel.PreservesRoots st1 st2 hBag →
      (∀ q, 0 < needRoots q → ∀ v, lkDecodeModel.den st1 q v → lkDecodeModel.den st2 q v) →
      HookInv st2 hBag mH)
    (hHookPresEx : ∀ {st1 st2 : DecodeSt} {hBag : Bag} {bad : BitVec 64} (mH : Mem 64),
      HookInv st1 hBag mH → lkDecodeModel.PreservesRootsExcept st1 st2 hBag bad →
      bad ∉ mH →
      (∀ q, 0 < needRoots q → ∀ v, lkDecodeModel.den st1 q v → lkDecodeModel.den st2 q v) →
      HookInv st2 hBag mH)
    (hGdSafe : ∀ (st : DecodeSt) (declPtr : BitVec 64) (d : LkDecl) (roots : Bag)
        (R : Mem 64 → Prop) (m : Mem 64),
      rt ≠ 0#64 → lkDecodeModel.denDecl st declPtr d → 0 < roots declPtr →
      (lkDecodeModel.inv rt st roots ⋆ R) m →
      lkCps S_gd (rt, declPtr, 64#64, ()) (fun (_gd, ()) m' =>
        ∃ (st' : DecodeSt) (ex' : Bag),
          lkDecodeModel.PreservesRoots st st' roots ∧
          (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ R) m') m)
    (hS3Safe : ∀ (st : DecodeSt) (envRaw declPtr : BitVec 64) (d : LkDecl)
        (envData : LkDecodeEnvData) (roots : Bag) (R : Mem 64 → Prop) (m : Mem 64),
      rt ≠ 0#64 → envRaw ≠ 0#64 → sfSafeEnvInv st envRaw envData →
      lkDecodeModel.denDecl st declPtr d → 0 < roots declPtr →
      (lkDecodeModel.inv rt st (bagAdd envData.bag roots) ⋆ envData.mem st envRaw ⋆ R) m →
      lkCps S_s3 (rt, 0#64, envRaw, declPtr, ()) (fun (_s3, ()) m' =>
        ∃ (st' : DecodeSt) (ex' : Bag),
          lkDecodeModel.PreservesRoots st st' (bagAdd envData.bag roots) ∧
          (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag roots)) ⋆
            envData.mem st' envRaw ⋆ R) m') m)
    (hAddDecl : ∀ (envRaw stRaw declPtr ctxRaw opsRaw : BitVec 64) (cCap oCap : Nat) (d : LkDecl)
        (st : DecodeSt) (restRoots hBag : Bag)
        (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
        (F_frame : Mem 64 → Prop) (m : Mem 64),
      rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 → SfSupportedDecl d → DeclPre d →
      sfSafeEnvInv st envRaw envData → TcInv st stRaw envRaw tcData →
      (∀ q, 0 < needRoots q → 0 < restRoots q) →
      lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
      lkDecodeModel.rawLive st ctxRaw 40 cCap →
      lkDecodeModel.rawLive st opsRaw 56 oCap →
      ctxRaw ≠ opsRaw →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ HookInv st hBag ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
        lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m →
      lkCps S_addDecl (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) (fun (_rc, ()) m' =>
        ∃ (st' : DecodeSt) (ex' hBag' : Bag)
          (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
          (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
          (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
          LkDecodePreservesOn st st' restRoots
            (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
              KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
          sfSafeEnvInv st' envRaw envData' ∧ TcInv st' stRaw envRaw tcData' ∧
          (lkDecodeModel.inv rt st'
              (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
            envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆ HookInv st' hBag' ⋆
            lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
            lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m') m) :
    SfDeclStepTotalSafe
      (lkSfV2CheckDeclHooksSpec ro S_gd S_s3 c0MheapMallocSpec c0MheapFreeSpec S_addDecl)
      DeclPre sfSafeEnvInv TcInv needRoots rt hooks HookInv KeepRawHook := by
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrtNe henvNe hstNe hSup hPre hEnv hTc hNeed hden hrootD hm
  let KeepAll : BitVec 64 → Prop :=
    fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF
  let roots0 := bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))
  let Rbody := envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
    HookInv st hBag ⋆ F_frame
  -- Reusable helper: transport `(envData, tcData, HookInv)` across any `PreservesRoots`!
  have hLiftPr : ∀ {st1 : DecodeSt} {ex1 : Bag} {m1 : Mem 64},
      lkDecodeModel.PreservesRoots st st1 roots0 →
      (lkDecodeModel.inv rt st1 (bagAdd ex1 roots0) ⋆ Rbody) m1 →
      LkDecodePreservesOn st st1 restRoots KeepAll ∧
      sfSafeEnvInv st1 envRaw envData ∧ TcInv st1 stRaw envRaw tcData ∧
      (lkDecodeModel.inv rt st1 (bagAdd ex1 roots0) ⋆
        envData.mem st1 envRaw ⋆ tcData.mem st1 stRaw rt 0#64 envRaw ⋆
        HookInv st1 hBag ⋆ F_frame) m1 := by
    intro st1 ex1 m1 hp1 hm1
    obtain ⟨hE1, hT1, hm1'⟩ := v2_decl_lift_roots hTcPres hHookPres hEnv hTc hNeed
      (DecodeModel.PreservesRoots.refl _ _) hp1
      (by dsimp only [roots0, Rbody] at hm1; fperm hm1)
    exact ⟨LkDecodePreservesOn.of_preservesRoots
        (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))),
      hE1, hT1, hm1'⟩
  -- Unfold spec & discharge null/upstream checks
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfV2CheckDeclHooksSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hstNe⟩)]
  obtain ⟨mE0, mRest0, hu0, hd0, hE0, hRest0⟩ := sep_iff.mp (by fperm hm :
    (envData.mem st envRaw ⋆ (tcData.mem st stRaw rt 0#64 envRaw ⋆
      (lkDecodeModel.inv rt st roots0 ⋆ HookInv st hBag ⋆ F_frame))) m)
  obtain ⟨mT0, mRest1, hu1, hd1, hT0, hRest1⟩ := sep_iff.mp hRest0
  obtain ⟨R1, hUp⟩ := envData.upEnv_zero (R := emp) (by rw [sep_emp]; exact hE0)
  obtain ⟨R2, hHdr⟩ := tcData.header (R := emp) (by rw [sep_emp]; exact hT0)
  have hmCells : (cell64 (stRaw + 16#64) envRaw ⋆
      (if envRaw = 0#64 then emp else cell64 (envRaw + 48#64) 0#64) ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ R1 ⋆ R2 ⋆ Eq mRest1)) m := by
    rw [ite_eq_right henvNe]
    have t : (Eq mE0 ⋆ (Eq mT0 ⋆ Eq mRest1)) m :=
      sep_iff.mpr ⟨mE0, mRest0, hu0, hd0, rfl, sep_iff.mpr ⟨mT0, mRest1, hu1, hd1, rfl, rfl⟩⟩
    have t1 := sep_mono (P := Eq mE0) (fun _ h => h ▸ hUp) (by fperm t)
    have t2 := sep_mono (P := Eq mT0) (fun _ h => h ▸ hHdr) (by fperm t1)
    fperm t2
  refine ⟨envRaw, 0#64, _, hmCells, ?_⟩
  have hdeclNe : declPtr ≠ 0#64 := lkDecodeModel.den_ne_zero st _ _ hden
  rw [ite_eq_right (not_or.mpr ⟨henvNe, not_or.mpr ⟨hdeclNe, by decide⟩⟩)]
  -- 1. `lk_sf_v2_decl_depth_no_mdata(rt, declPtr, 64)`
  have hDeclR0 : 0 < roots0 declPtr :=
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hrootD))
  refine lkCps_mono hGdM
    (hGdSafe st declPtr d roots0 Rbody m hrtNe hden hDeclR0
      (by dsimp only [roots0, Rbody]; fperm hm))
    fun ⟨gd, ⟨⟩⟩ m0a ⟨stA, exA, hpA, hmA⟩ => ?_
  obtain ⟨hpAR, hEnvA, hTcA, hmA'⟩ := hLiftPr hpA hmA
  by_cases hg2 : gd = 2#32
  · rw [ite_eq_left hg2]; exact ⟨stA, exA, hBag, envData, tcData, hpAR, hEnvA, hTcA, hmA'⟩
  rw [ite_eq_right hg2]
  by_cases hg0 : gd = 0#32
  · rw [ite_eq_left hg0]; exact ⟨stA, exA, hBag, envData, tcData, hpAR, hEnvA, hTcA, hmA'⟩
  rw [ite_eq_right hg0]
  -- 2. `lk_sf_v2_check_std3_decl(rt, 0, envRaw, declPtr)`
  let rootsA := bagAdd exA (bagAdd tcData.bag (bagAdd hBag restRoots))
  have hRootsAEq : bagAdd exA roots0 = bagAdd envData.bag rootsA := by
    funext q; dsimp only [roots0, rootsA, bagAdd]; omega
  have hDeclRA : 0 < rootsA declPtr :=
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hrootD))
  have hdenA : lkDecodeModel.denDecl stA declPtr d := hpA.1 declPtr (.decl d) hDeclR0 hden
  let RbodyA := tcData.mem stA stRaw rt 0#64 envRaw ⋆ HookInv stA hBag ⋆ F_frame
  refine lkCps_mono hS3M
    (hS3Safe stA envRaw declPtr d envData rootsA RbodyA m0a hrtNe henvNe hEnvA hdenA hDeclRA
      (by rw [← hRootsAEq]; dsimp only [RbodyA]; fperm hmA'))
    fun ⟨s3, ⟨⟩⟩ m0b ⟨stB, exB, hpB, hmB⟩ => ?_
  have hpB0 : lkDecodeModel.PreservesRoots stA stB roots0 :=
    hpB.mono fun q hq => by rw [← hRootsAEq]; exact bagAdd_pos_right hq
  have hp0B : lkDecodeModel.PreservesRoots st stB roots0 := hpA.trans hpB0
  have hRootsBEq : bagAdd exB (bagAdd envData.bag rootsA) = bagAdd (bagAdd exB exA) roots0 := by
    rw [← hRootsAEq, bagAdd_assoc_l]
  have hwfB : LkHeapWf stB.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hmB)).2.2.1
  have hEnvB : sfSafeEnvInv stB envRaw envData :=
    sfSafeEnvInv_preserve hEnv
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
        (hp0B.mono fun _ hq => bagAdd_pos_left hq)) hwfB
  have hTcB : TcInv stB stRaw envRaw tcData :=
    hTcPres hTc (hp0B.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
  have hpRestB : lkDecodeModel.PreservesRoots st stB restRoots :=
    hp0B.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))
  have hmB1 := sep_mono (P := tcData.mem stA stRaw rt 0#64 envRaw)
    (fun _ ht => lkDecodeTcStateData_preserve_on ht fun q sz tk _ hl => hpB0.2 q sz tk hl)
    (by dsimp only [RbodyA] at hmB; fperm hmB)
  have hmB2 := sep_mono (P := HookInv stA hBag)
    (fun mH hh => hHookPres mH hh
      (hpB0.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
      (fun q hqn v hv =>
        hpB0.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (hNeed q hqn)))) hv))
    (by fperm hmB1)
  have hmB' : (lkDecodeModel.inv rt stB (bagAdd (bagAdd exB exA) roots0) ⋆
      envData.mem stB envRaw ⋆ tcData.mem stB stRaw rt 0#64 envRaw ⋆
      HookInv stB hBag ⋆ F_frame) m0b := by
    rw [← hRootsBEq]; fperm hmB2
  by_cases hs2 : s3 = 2#32
  · rw [ite_eq_left hs2]
    exact ⟨stB, bagAdd exB exA, hBag, envData, tcData,
      LkDecodePreservesOn.of_preservesRoots hpRestB, hEnvB, hTcB, hmB'⟩
  rw [ite_eq_right hs2]
  by_cases hs0 : s3 = 0#32
  · rw [ite_eq_left hs0]
    exact ⟨stB, bagAdd exB exA, hBag, envData, tcData,
      LkDecodePreservesOn.of_preservesRoots hpRestB, hEnvB, hTcB, hmB'⟩
  rw [ite_eq_right hs0]
  -- 3. `c0_mheap_malloc(rt, 40)` for `ctxRaw`, then `c0_mheap_malloc(rt, 56)` for `opsRaw`
  let exAB := bagAdd exB exA
  let rootsB := bagAdd exAB roots0
  let RbodyB := envData.mem stB envRaw ⋆ tcData.mem stB stRaw rt 0#64 envRaw ⋆
    HookInv stB hBag ⋆ F_frame
  have hLiftB : ∀ {stX : DecodeSt} {R' : Mem 64 → Prop} {mX : Mem 64},
      lkDecodeModel.PreservesRoots stB stX rootsB →
      (lkDecodeModel.inv rt stX rootsB ⋆ envData.mem stB envRaw ⋆
        tcData.mem stB stRaw rt 0#64 envRaw ⋆ HookInv stB hBag ⋆ R') mX →
      LkDecodePreservesOn st stX restRoots KeepAll ∧
      sfSafeEnvInv stX envRaw envData ∧ TcInv stX stRaw envRaw tcData ∧
      (lkDecodeModel.inv rt stX rootsB ⋆
        envData.mem stX envRaw ⋆ tcData.mem stX stRaw rt 0#64 envRaw ⋆
        HookInv stX hBag ⋆ R') mX := by
    intro stX R' mX hpX hmX
    have hpX0 : lkDecodeModel.PreservesRoots stB stX roots0 :=
      hpX.mono fun _ hq => bagAdd_pos_right hq
    obtain ⟨hEX, hTX, hmX'⟩ := v2_decl_lift_roots hTcPres hHookPres hEnv hTc hNeed hp0B hpX0 hmX
    exact ⟨LkDecodePreservesOn.of_preservesRoots
        ((hp0B.trans hpX0).mono fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))),
      hEX, hTX, hmX'⟩
  refine lkDecodeInv_mheap_malloc ⟨by decide, stB, rootsB, RbodyB,
    by dsimp only [rootsB, exAB, RbodyB]; fperm hmB',
    fun stO mO hpO hmO => ?_,
    fun ctxRaw st1 cCap m1 hctxNe hp1 hctxLive hctxFresh hm1 => ?_⟩
  · dsimp only; rw [ite_eq_left rfl]
    obtain ⟨hpOR, hEnvO, hTcO, hmO'⟩ := hLiftB hpO (by dsimp only [RbodyB] at hmO; fperm hmO)
    exact ⟨stO, exAB, hBag, envData, tcData, hpOR, hEnvO, hTcO, hmO'⟩
  · dsimp only; rw [ite_eq_right hctxNe]
    have h40 : (40#64 : BitVec 64).toNat = 40 := rfl
    rw [h40] at hctxLive hm1
    let R1m := region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ RbodyB
    refine lkDecodeInv_mheap_malloc ⟨by decide, st1, rootsB, R1m,
      by dsimp only [R1m]; fperm hm1,
      fun stO mO hpO hmO => ?_,
      fun opsRaw st2 oCap m2 hopsNe hp2 hopsLive hopsFresh hm2 => ?_⟩
    · dsimp only; rw [ite_eq_left rfl]
      refine lkDecodeInv_mheap_free ⟨stO, rootsB, 40, cCap, RbodyB,
        hpO.2 ctxRaw 40 cCap hctxLive, by dsimp only [R1m] at hmO; fperm hmO,
        fun stF mF hpF hmF => ?_⟩
      have hpBF : lkDecodeModel.PreservesRoots stB stF rootsB :=
        lkDecode_preservesRoots_malloc_free_e hp1 hctxFresh hpO hpF
      obtain ⟨hpFR, hEnvF, hTcF, hmF'⟩ := hLiftB hpBF (by dsimp only [RbodyB] at hmF; fperm hmF)
      exact ⟨stF, exAB, hBag, envData, tcData, hpFR, hEnvF, hTcF, hmF'⟩
    · dsimp only; rw [ite_eq_right hopsNe]
      have h56 : (56#64 : BitVec 64).toNat = 56 := rfl
      rw [h56] at hopsLive hm2
      have hctxLive2 : lkDecodeModel.rawLive st2 ctxRaw 40 cCap := hp2.2 ctxRaw 40 cCap hctxLive
      have hctxNeOps : ctxRaw ≠ opsRaw := hopsFresh ctxRaw 40 cCap hctxLive
      obtain ⟨c0, c1, c2, c3, c4, c5, hm2C⟩ :=
        sf_region40_to_ctx (ctx := ctxRaw) (m := m2) (by dsimp only [R1m] at hm2; fperm hm2)
      obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2O⟩ :=
        sf_region56_to_adOps (ops := opsRaw) (m := m2) (by fperm hm2C)
      refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
        o0, o1, o2, o3, o4, o5, o6, o7,
        lkDecodeModel.inv rt st2 rootsB ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
        lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ RbodyB,
        hRo, by rw [lkSfCtxMem_eq_sfCtxMem_v2, lkAddDeclTcOpsMem_eq_sfAdOpsMem_v2]; fperm hm2O,
        fun m3 hm3 => ?_⟩
      have hpB2 : lkDecodeModel.PreservesRoots stB st2 rootsB := hp1.trans hp2
      have hp02 : lkDecodeModel.PreservesRoots st st2 roots0 :=
        hp0B.trans (hpB2.mono fun _ hq => bagAdd_pos_right hq)
      obtain ⟨_, hEnv2, hTc2, hm3L⟩ := hLiftB hpB2 (by dsimp only [RbodyB] at hm3; fperm hm3 :
        (lkDecodeModel.inv rt st2 rootsB ⋆ envData.mem stB envRaw ⋆
          tcData.mem stB stRaw rt 0#64 envRaw ⋆ HookInv stB hBag ⋆
          (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
           lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame)) m3)
      have hm3b : (lkDecodeModel.inv rt st2
            (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd exAB restRoots)))) ⋆
          envData.mem st2 envRaw ⋆ tcData.mem st2 stRaw rt 0#64 envRaw ⋆ HookInv st2 hBag ⋆
          lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
          lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
          lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m3 := by
        have hEqR : rootsB =
            bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd exAB restRoots))) := by
          funext q; dsimp only [rootsB, roots0, bagAdd]; omega
        rw [← hEqR]; fperm hm3L
      have hden2 : lkDecodeModel.denDecl st2 declPtr d := hp02.1 declPtr (.decl d) hDeclR0 hden
      have hCall := hAddDecl envRaw stRaw declPtr ctxRaw opsRaw cCap oCap d st2
        (bagAdd exAB restRoots) hBag envData tcData F_frame m3
        hrtNe henvNe hstNe hSup hPre hEnv2 hTc2
        (fun q hq => bagAdd_pos_right (hNeed q hq)) hden2 (bagAdd_pos_right hrootD)
        hctxLive2 hopsLive hctxNeOps hm3b
      refine lkCps_mono hAdM hCall fun ⟨rc, ⟨⟩⟩ m4
        ⟨st3, ex3, hBag', envData', tcData', c0', c1', c2', c3', c4', c5',
         o0', o1', o2', o3', o4', o5', o6', o7', hp23, hEnv3, hTc3, hm4⟩ => ?_
      have hopsLive3 : lkDecodeModel.rawLive st3 opsRaw 56 oCap :=
        hp23.2 opsRaw 56 oCap (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hopsLive
      have hctxLive3 : lkDecodeModel.rawLive st3 ctxRaw 40 cCap :=
        hp23.2 ctxRaw 40 cCap (Or.inr (Or.inr (Or.inl rfl))) hctxLive2
      let roots3 := bagAdd (bagAdd ex3 exAB)
        (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))
      have hEq3 : bagAdd ex3
          (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' (bagAdd exAB restRoots)))) =
          roots3 := bagAdd_pull_ex exAB ex3 envData'.bag tcData'.bag hBag' restRoots
      rw [hEq3] at hm4
      have hm4O : (lkDecodeModel.inv rt st3 roots3 ⋆
          region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
          region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
          envData'.mem st3 envRaw ⋆ tcData'.mem st3 stRaw rt 0#64 envRaw ⋆
          HookInv st3 hBag' ⋆ F_frame) m4 := by
        have h1 := sf_adOps_to_region56 (ops := opsRaw) (f0 := o0') (f1 := o1') (f2 := o2')
          (f3 := o3') (f4 := o4') (f5 := o5') (e0 := o6') (e1 := o7') (m := m4)
          (R := lkDecodeModel.inv rt st3 roots3 ⋆ envData'.mem st3 envRaw ⋆
            tcData'.mem st3 stRaw rt 0#64 envRaw ⋆ HookInv st3 hBag' ⋆
            lkSfCtxMem ctxRaw c0' c1' c2' c3' c4' c5' ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame)
          (by rw [lkAddDeclTcOpsMem_eq_sfAdOpsMem_v2] at hm4; fperm hm4)
        have h2 := sf_ctx_to_region40 (ctx := ctxRaw) (st := c0') (hooks := c1') (mrd := c2')
          (fuel := c3') (le := c4') (pad := c5') (m := m4)
          (R := lkDecodeModel.inv rt st3 roots3 ⋆ envData'.mem st3 envRaw ⋆
            tcData'.mem st3 stRaw rt 0#64 envRaw ⋆ HookInv st3 hBag' ⋆
            region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ F_frame)
          (by rw [lkSfCtxMem_eq_sfCtxMem_v2] at h1; fperm h1)
        fperm h2
      obtain ⟨mE', hm4E, hE3⟩ := sep_tighten_r_v2 (by fperm hm4O :
        ((lkDecodeModel.inv rt st3 roots3 ⋆ region opsRaw 56 ⋆
          lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ region ctxRaw 40 ⋆
          lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ tcData'.mem st3 stRaw rt 0#64 envRaw ⋆
          HookInv st3 hBag' ⋆ F_frame) ⋆ envData'.mem st3 envRaw) m4)
      obtain ⟨mT', hm4ET, hT3⟩ := sep_tighten_r_v2 (by fperm hm4E :
        ((lkDecodeModel.inv rt st3 roots3 ⋆ region opsRaw 56 ⋆
          lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ region ctxRaw 40 ⋆
          lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ Eq mE' ⋆
          HookInv st3 hBag' ⋆ F_frame) ⋆ tcData'.mem st3 stRaw rt 0#64 envRaw) m4)
      obtain ⟨mH', hm4ETH, hH3⟩ := sep_tighten_r_v2 (by fperm hm4ET :
        ((lkDecodeModel.inv rt st3 roots3 ⋆ region opsRaw 56 ⋆
          lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ region ctxRaw 40 ⋆
          lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ Eq mE' ⋆ Eq mT' ⋆ F_frame) ⋆
         HookInv st3 hBag') m4)
      obtain ⟨hOpsNotE, hOpsNotT, hOpsNotH, hCtxNotE, hCtxNotT, hCtxNotH⟩ :=
        region_not_in_eq3 (by decide) (by decide) (by fperm hm4ETH :
          (region opsRaw 56 ⋆ region ctxRaw 40 ⋆ Eq mE' ⋆ Eq mT' ⋆ Eq mH' ⋆
           (lkDecodeModel.inv rt st3 roots3 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ F_frame)) m4)
      let Rpost := Eq mE' ⋆ Eq mT' ⋆ Eq mH' ⋆ F_frame
      refine lkDecodeInv_mheap_free ⟨st3, roots3, 56, oCap,
        region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ Rpost,
        hopsLive3, by dsimp only [Rpost]; fperm hm4ETH, fun st4 m5 hp34 hm5 => ?_⟩
      have hctxLive4 : lkDecodeModel.rawLive st4 ctxRaw 40 cCap :=
        hp34.2 ctxRaw 40 cCap hctxNeOps hctxLive3
      refine lkDecodeInv_mheap_free ⟨st4, roots3, 40, cCap, Rpost,
        hctxLive4, by fperm hm5, fun st5 m6 hp45 hm6 => ?_⟩
      have hwf5 : LkHeapWf st5.1 := (lkDecodeInv_to_twoZoneExt_rc hm6).2.2.1
      have hp35On : ∀ (r : Bag) (K : BitVec 64 → Prop),
          (∀ q, 0 < r q → 0 < roots3 q) → ¬ K opsRaw → ¬ K ctxRaw →
          LkDecodePreservesOn st3 st5 r K := fun r K hr hno hnc =>
        (LkDecodePreservesOn.of_preservesRootsExcept (hp34.mono hr) hno).trans
          (LkDecodePreservesOn.of_preservesRootsExcept (hp45.mono hr) hnc)
      have hEnv5 : sfSafeEnvInv st5 envRaw envData' :=
        sfSafeEnvInv_preserve hEnv3
          (hp35On envData'.bag (fun _ => False)
            (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) id id) hwf5
      have hTc5 : TcInv st5 stRaw envRaw tcData' :=
        hTcPresEx (hTcPresEx hTc3 (hp34.mono fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
          (hp45.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
      have hE5 : envData'.mem st5 envRaw mE' :=
        lkDecodeEnvData_preserve_on hE3 fun q sz tk hq hl =>
          (hp35On bagEmpty (fun q => q ∈ mE') (fun _ h => by simp [bagEmpty] at h)
            hOpsNotE hCtxNotE).2 q sz tk hq hl
      have hT5 : tcData'.mem st5 stRaw rt 0#64 envRaw mT' :=
        lkDecodeTcStateData_preserve_on hT3 fun q sz tk hq hl =>
          (hp35On bagEmpty (fun q => q ∈ mT') (fun _ h => by simp [bagEmpty] at h)
            hOpsNotT hCtxNotT).2 q sz tk hq hl
      have hH4 : HookInv st4 hBag' mH' :=
        hHookPresEx mH' hH3
          (hp34.mono fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
          hOpsNotH
          (fun q hqn v hv => hp34.1 q v
            (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
              (hNeed q hqn))))) hv)
      have hH5 : HookInv st5 hBag' mH' :=
        hHookPresEx mH' hH4
          (hp45.mono fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
          hCtxNotH
          (fun q hqn v hv => hp45.1 q v
            (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
              (hNeed q hqn))))) hv)
      have hp05 : LkDecodePreservesOn st st5 restRoots KeepAll := by
        refine ⟨fun q v hq hd => ?_, fun q sz tk hk hl => ?_⟩
        · have hd2 := hp02.1 q v
            (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hd
          have hd3 := hp23.1 q v (bagAdd_pos_right hq) hd2
          have hq3 : 0 < roots3 q :=
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
          exact hp45.1 q v hq3 (hp34.1 q v hq3 hd3)
        · have hlB := hp0B.2 q sz tk hl
          have hneC : q ≠ ctxRaw := hctxFresh q sz tk hlB
          have hl1 := hp1.2 q sz tk hlB
          have hneO : q ≠ opsRaw := hopsFresh q sz tk hl1
          have hl2 := hp2.2 q sz tk hl1
          have hk23 : q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
              KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF := by
            rcases hk with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4))))
          have hl3 := hp23.2 q sz tk hk23 hl2
          exact hp45.2 q sz tk hneC (hp34.2 q sz tk hneO hl3)
      refine ⟨st5, bagAdd ex3 exAB, hBag', envData', tcData', hp05, hEnv5, hTc5, ?_⟩
      have hm6a := sep_mono (P := Eq mE') (fun _ h => h ▸ hE5)
        (by dsimp only [Rpost] at hm6; fperm hm6)
      have hm6b := sep_mono (P := Eq mT') (fun _ h => h ▸ hT5) (by fperm hm6a)
      have hm6c := sep_mono (P := Eq mH') (fun _ h => h ▸ hH5) (by fperm hm6b)
      dsimp only [roots3] at hm6c; fperm hm6c

/-- **Layer-1 Leaf-Safe `lk_env_add_decl` Wiring (`sfCanonΓL1_has_v2_addDecl_leaves`):**
packages the three real compiled Layer-1 leaf safety theorems
(`UnivAddDeclLeafTotalSafeStruct`, `UnivLeafUpdQuotSafeUpd` MR 98, `UnivLeafQuotSafeCore` MR 106)
together with `lkEnvAddDeclExtSpec_mono` for V2 `lk_sf_v2_check_decl_hooks`! -/
theorem sfCanonΓL1_has_v2_addDecl_leaves (ro : RoState) (Ψ : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural" lkExprCheckStructuralSafeSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single"
      lkEnvUpdateCleanSingleSafeSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec ∧
    SpecMono (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
      lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) :=
  ⟨sfCanonΓL1_has_expr_check_structural_safe ro hnd,
   sfCanonΓL1_has_env_update_clean_single_safe ro hnd,
   sfCanonΓL1_has_env_add_quot_safe ro hnd,
   lkEnvAddDeclExtSpec_mono Ψ lkExprCheckStructuralSafeSpec_mono
     lkEnvUpdateCleanSingleSafeSpec_mono lkEnvAddQuotSafeSpec_mono⟩

/-- `SpecMono` for V2 `lkSfV2CheckDeclHooksSpec` instantiated with Layer-1 leaf-safe
`lkEnvAddDeclExtSpec` (MR 98 + MR 106). -/
theorem lkSfV2CheckDeclHooksSpec_ext_mono {ro : RoState} {Ψ : CodeSpecEnv}
    {S_gd : Spec [i64, i64, i64] [i32]} {S_s3 : Spec [i64, i64, i64, i64] [i32]}
    (hGdM : SpecMono S_gd) (hS3M : SpecMono S_s3) :
    SpecMono (lkSfV2CheckDeclHooksSpec ro S_gd S_s3 c0MheapMallocSpec c0MheapFreeSpec
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)) :=
  lkSfV2CheckDeclHooksSpec_mono hGdM hS3M c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkEnvAddDeclExtSpec_mono Ψ lkExprCheckStructuralSafeSpec_mono
      lkEnvUpdateCleanSingleSafeSpec_mono lkEnvAddQuotSafeSpec_mono)

/-! ## 3. Universal `WFStd3CastB` / `SfDeclLoopInvCastB` Preservation (`7/7` Decl Kinds) -/

/-- **V2 `7/7`-Decl Soundness Provider (`lkSfV2AddDeclStep_castB_of_core_and_ind`):**
discharges `AddDeclStepFaithfulCastB` + live-env recovery for ALL `7` `LkDecl` kinds on
`lkSfV2AdOpsRoMatch`, reusing:
1. `UnivAddDeclCoreWp.sfOpsDen_addDeclPayloadU` + `sfOpsDenEnvFramedWf_to_liveEnvCore` for all `6`
   non-inductive kinds (including `.quotDecl`, semantically backed by
   `UnivGEnvIndQuotTop.gEnvIndState_addQuot`), parameterized via plain `∀` V2 `TcSoundOpsBCast`,
2. plain `∀` V2 `lk_sf_v2_ad_add_inductive` soundness (`AddDeclPayloadCastB`) for `.inductDecl`! -/
theorem lkSfV2AddDeclStep_castB_of_core_and_ind
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr st hooks ctxRaw opsRaw declPtr : BitVec 64}
    {pChk pES pIP pDE pAI : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {decl : LkDecl} {m3 : Mem 64}
    (hExt3a : AddDeclCoreExtCompat Γext)
    (hKmF : KeepMetaOnFrame rt
      (SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw opsRaw RoFrame)
      (SfScratchOwned ScratchOwn kept))
    (hRo : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDecl : LiveDeclIn H0 declPtr decl)
    (hRoot : Roots declPtr)
    (hOwn3 : SfScratchOwned ScratchOwn kept m3)
    (hm3 : (LkLiveHeapInvCore rt H0 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H0 envPtr lkenv ⋆
      SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw opsRaw RoFrame ⋆
      F0) m3)
    (hEnvWf3a : (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
      opsRaw.toNat % 8 = 0 ∧
      (∃ Fwf, (SfEnvLiveCore rt H0 envPtr lkenv ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw opsRaw RoFrame ⋆
        Fwf) m3) ∧
      (lkDeclPinOn decl = true → lkenv.quotInit = false →
        ∀ regs live rm R, rm.delCap < 2 ^ 64 →
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m3 →
          ExtraLivePinSafe rt H0 rm live m3))
    (hV2Cbs : ∃ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      ((∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
        ∃ okVal, LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
          TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
            (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots
              (SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw opsRaw
                RoFrame)
              (SfScratchOwned ScratchOwn kept) env lkenv (lkDeclLevelParams decl)
              (lkDeclPinOn decl))
            addrs (Ψ ro) lkenv envPtr) ∧
      (∀ lpsI np tys isU, decl = .inductDecl lpsI np tys isU →
        let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
          opsRaw RoFrame
        let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots
          ExtFrame (SfScratchOwned ScratchOwn kept) env lkenv lpsI
        (∃ okVal, LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.inductDecl lpsI np tys isU) ∧
          TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal denInd addrs (Ψ ro) lkenv envPtr) ∧
        AddDeclPayloadCastB budSub Γext Ψ ro denInd addrs env lkenv rt pool envPtr declPtr opsRaw
          (.inductDecl lpsI np tys isU) m3)) :
    let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    ∃ (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs),
      lkSfV2AdOpsRoMatch ro addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn ∧ addrs.tcCtx = ctxRaw ∧
      den.denEnv m3 envPtr lkenv ∧
      (∀ lkenv' m', den.denEnv m' envPtr lkenv' →
        ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
          LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
          SfScratchOwned ScratchOwn kept m' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
            region opsRaw 56 ⋆ ExtFrame ⋆ F') m') ∧
      AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro den addrs env lkenv rt pool envPtr
        declPtr opsRaw decl m3 := by
  intro ExtFrame
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hTcCore, hIndAll⟩ := hV2Cbs
  have hRoA : lkSfV2AdOpsRoMatch ro addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn := by
    rw [h0, h1, h2, h3, h4]; exact hRo
  by_cases hInd : ∃ lpsI np tys isU, decl = .inductDecl lpsI np tys isU
  · obtain ⟨lpsI, np, tys, isU, rfl⟩ := hInd
    obtain ⟨hTcInd, hPayInd⟩ := hIndAll lpsI np tys isU rfl
    have hOps3 : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) m3 envPtr lkenv := by
      have t : ((LkLiveHeapInvCore rt H0 ⋆
          lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
          lkEnvLiveMem H0 envPtr lkenv) ⋆ (ExtFrame ⋆ F0)) m3 := by
        rw [h0, h1, h2, h3, h4, h5]; fperm hm3
      have t' := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsRaw H0 envPtr lkenv)
        (fun _ hc => ⟨0#32, 0#32, hc⟩) t
      exact ⟨H0, F0, LkHeapLeOn.refl _ H0, hOwn3, by fperm t'⟩
    refine ⟨sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) env lkenv lpsI,
      addrs, hRoA, h5, hOps3, ?_, hTcInd, hPayInd⟩
    intro lkenv' m' hDen'
    obtain ⟨H', F', hLe', hOwn', _, _, hCore'⟩ := sfOpsDenEnvFramed_to_liveEnvCore hDen'
    exact ⟨H', F', hLe', hOwn', hCore'⟩
  · have hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU :=
      fun lps np tys isU heq => hInd ⟨lps, np, tys, isU, heq⟩
    obtain ⟨hOpsAl, ⟨Fwf, hSepWf⟩, hPin3⟩ := hEnvWf3a hNotInd
    have hEnv3 : sfOpsDenEnvFramedWf rt addrs opsRaw H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) (lkDeclPinOn decl) m3 envPtr lkenv := by
      have hsep1 : (SfEnvLiveCore rt H0 envPtr lkenv ⋆
          (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ Fwf)) m3 := by
        rw [h0, h1, h2, h3, h4, h5]; fperm hSepWf
      obtain ⟨mS, mR, huS, hdS, ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hS⟩, hR⟩ :=
        sep_iff.mp hsep1
      have hsep2 : (SfEnvLiveCoreAt rt H0 envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ Fwf) m3 := by
        have t : (SfEnvLiveCoreAt rt H0 envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
            (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ Fwf)) m3 :=
          sep_iff.mpr ⟨mS, mR, huS, hdS, hS, hR⟩
        fperm t
      exact ⟨H0, 0#32, 0#32, Fwf, es, cap, len, tomb, ver, upGen, qi, tl, slots,
        LkHeapLeOn.refl _ H0, hOwn3, hsep2, hPin3⟩
    have hPayU := sfOpsDen_addDeclPayloadU (allowNested := false) (Γext := Γext) (Ψ := Ψ) (ro := ro)
      (pool := pool) (env := env) hExt3a hKmF hOpsAl hDecl hRoot hNotInd hEnv3
    have hPayC : AddDeclPayloadCastB budSub Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame
          (SfScratchOwned ScratchOwn kept) env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl))
        addrs env lkenv rt pool envPtr declPtr opsRaw decl m3 := by
      cases decl with
      | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)
      | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ =>
        exact hPayU
    refine ⟨sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl),
      addrs, hRoA, h5, hEnv3, ?_, hTcCore hNotInd, hPayC⟩
    intro lkenv' m' hDen'
    obtain ⟨H', _, F2', hLe', hOwn', _, _, _, hCore'⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
    exact ⟨H', F2', hLe', hOwn', hCore'⟩

/-- Direct quotient-model sanity witness tying `UnivGEnvIndQuotTop.gEnvIndState_addQuot` into V2's
`DeclStep` ambient quotient soundness. -/
theorem lkSfV2_gEnvIndState_addQuot_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    (hp : QuotPrecond env) (hBud : QuotBudOk InBound bud bud' env) :
    GEnvIndState H bud' env.addQuot :=
  gEnvIndState_addQuot S hp hBud

/-- **Universal Single-Step `WFStd3CastB` / `SfDeclLoopInvCastB` Preservation of
`lk_sf_v2_check_decl_hooks` (`lkSfV2CheckDeclHooksSpec_castB_sound`):**
walks `lkSfV2CheckDeclHooksSpec` with **ZERO** external `SfSupportedDecl`/`SfPhase1DeclPolicy`
assumptions on `decl`: runtime `lk_sf_v2_decl_depth_no_mdata` and `lk_sf_v2_check_std3_decl`
dynamically enforce depth/no-mdata and `Std3DeclPolicy` (including `CanonStd3` on axioms &
simple-inductive gate!), then compiled `lk_env_add_decl.body` advances `SfDeclLoopInvCastB`
(hence `WFStd3CastB (fun k => k ≤ 8)` AND `¬ ∃ t, HasTypeCastB ... False`!) on `rc = 0#32`! -/
theorem lkSfV2CheckDeclHooksSpec_castB_sound
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {S_gd : Spec [i64, i64, i64] [i32]} {S_s3 : Spec [i64, i64, i64, i64] [i32]}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool st envPtr declPtr hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hGdM : SpecMono S_gd) (hS3M : SpecMono S_s3)
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem ScratchOwn)
    (hGdSound : ∀ (m0 : Mem 64) (Q0 : Post [i32]),
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
        StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m0 →
      SfScratchOwned ScratchOwn kept m0 →
      lkCps S_gd (rt, declPtr, 64#64, ()) Q0 m0 →
      lkCps S_gd (rt, declPtr, 64#64, ()) (fun (gd, ()) m1 =>
        Q0 (gd, ()) m1 ∧
        (gd ≠ 2#32 → gd ≠ 0#32 →
          ∃ (H1 : LkHeapMap) (F1 : Mem 64 → Prop),
            SfSupportedDecl decl ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H1 ∧
            LiveDeclIn H1 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
              StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F1) m1 ∧
            SfScratchOwned ScratchOwn kept m1)) m0)
    (hS3Sound : ∀ (H1 : LkHeapMap) (F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32]),
      SfSupportedDecl decl → LiveDeclIn H1 declPtr decl →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
        StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F1) m1 →
      SfScratchOwned ScratchOwn kept m1 →
      lkCps S_s3 (rt, pool, envPtr, declPtr, ()) Q1 m1 →
      lkCps S_s3 (rt, pool, envPtr, declPtr, ()) (fun (s3, ()) m2 =>
        Q1 (s3, ()) m2 ∧
        (s3 ≠ 2#32 → s3 ≠ 0#32 →
          ∃ (H2 : LkHeapMap) (F2 : Mem 64 → Prop),
            Std3DeclPolicy env lkenv decl ∧
            LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
            LiveDeclIn H2 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
              StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F2) m2 ∧
            SfScratchOwned ScratchOwn kept m2)) m1)
    (hProvV2 : ∀ (H2 : LkHeapMap) (ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
        (F2 : Mem 64 → Prop) (kept2 : List (BitVec 64 × BitVec 64)) (m3 : Mem 64),
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfSupportedDecl decl → Std3DeclPolicy env lkenv decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfScratchOwned ScratchOwn kept2 m3 →
      let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
        opsRaw RoFrame
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      ∃ (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs),
        den.denEnv m3 envPtr lkenv ∧
        (∀ lkenv' m', den.denEnv m' envPtr lkenv' →
          ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
            LkHeapLeOn (HeapReach H2 Roots) H2 H' ∧
            SfScratchOwned ScratchOwn kept2 m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F') m') ∧
        AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro den addrs env lkenv rt pool envPtr
          declPtr opsRaw decl m3)
    (hInv : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H0 m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m)
    (hOwn0 : SfScratchOwned ScratchOwn kept m)
    (hRootDecl : Roots declPtr)
    (hPre : lkSfV2CheckDeclHooksSpec ro S_gd S_s3 S_mal S_free (lkAddDeclFullEntrySpec Γext Ψ ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m Q (fun _ _ _ _ => False)) :
    lkSfV2CheckDeclHooksSpec ro S_gd S_s3 S_mal S_free (lkAddDeclFullBodySpec Γext Ψ ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
            SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
            SfScratchOwned ScratchOwn kept m' ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            env.LE env' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
        SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
        SfScratchOwned ScratchOwn kept m' ∧
        LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
        env.LE env' ∧
        DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc')
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfV2CheckDeclHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨envP, upEnv, R0, hm0, hbr⟩
  refine ⟨envP, upEnv, R0, hm0, ?_⟩
  have hEqEnv : envP = envPtr := by
    have hStM : (StInitMem st rt pool envPtr ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆ RoFrame ⋆ F0)) m := by fperm hMem
    obtain ⟨mS, mR, hu, hd, hS, _⟩ := sep_iff.mp hStM
    obtain ⟨Rs, hRs⟩ := hTcSt.stInit_header hS
    have h16 : (cell64 (st + 16#64) envPtr ⋆
        (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ Rs ⋆ Eq mR)) m := by
      have t : ((cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rs) ⋆
        Eq mR) m := sep_iff.mpr ⟨mS, mR, hu, hd, hRs, rfl⟩
      fperm t
    have h1 := loadVal_cell64 (by rw [sep_assoc] at hm0; exact hm0)
    have h2 := loadVal_cell64 h16
    rw [h1] at h2; exact Option.some.inj h2
  subst envP
  by_cases hbad : envPtr = 0#64 ∨ declPtr = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  -- 1. `lk_sf_v2_decl_depth_no_mdata(rt, declPtr, 64)`
  refine lkCps_mono hGdM (hGdSound m _ hMem hOwn0 hbr) fun ⟨gd, ⟨⟩⟩ m0a ⟨h0a, hGdOk⟩ => ?_
  dsimp only at h0a ⊢
  by_cases hg2 : gd = 2#32
  · rw [ite_eq_left hg2] at h0a ⊢; exact hErr 15#32 m0a (by decide) h0a
  rw [ite_eq_right hg2] at h0a ⊢
  by_cases hg0 : gd = 0#32
  · rw [ite_eq_left hg0] at h0a ⊢; exact hErr 13#32 m0a (by decide) h0a
  rw [ite_eq_right hg0] at h0a ⊢
  obtain ⟨H1, F1, hSup, hLe01, hDecl1, hMem1, hOwn1⟩ := hGdOk hg2 hg0
  -- 2. `lk_sf_v2_check_std3_decl(rt, pool, envPtr, declPtr)`
  refine lkCps_mono hS3M (hS3Sound H1 F1 m0a _ hSup hDecl1 hMem1 hOwn1 h0a)
    fun ⟨s3, ⟨⟩⟩ m0b ⟨h0b, hS3Ok⟩ => ?_
  dsimp only at h0b ⊢
  by_cases hs2 : s3 = 2#32
  · rw [ite_eq_left hs2] at h0b ⊢; exact hErr 15#32 m0b (by decide) h0b
  rw [ite_eq_right hs2] at h0b ⊢
  by_cases hs0 : s3 = 0#32
  · rw [ite_eq_left hs0] at h0b ⊢; exact hErr 13#32 m0b (by decide) h0b
  rw [ite_eq_right hs0] at h0b ⊢
  obtain ⟨H2, F2, hPol, hLe12, hDecl2, hMem2, hOwn2⟩ := hS3Ok hs2 hs0
  have hLe02 : LkHeapLeOn (HeapReach H0 Roots) H0 H2 :=
    LkHeapLeOn.trans hLe01 (fun p obj hp ho => hLe12 p obj (lkHeapLeOn_reach_mono hLe01 hp) ho)
  -- 3. `c0_mheap_malloc(rt, 40)` → `ctxRaw`, `c0_mheap_malloc(rt, 56)` → `opsRaw`
  have hmCore2 : (LkLiveHeapInvCore rt H2 ⋆
      (lkEnvLiveMem H2 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F2)) m0b := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hMem2; fperm hMem2
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hmCore2 hOwn2 h0b)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hCx1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢
  obtain ⟨hm1a, hOwnCx1, hOwnK1, hNeCx⟩ := hCx1 hcx
  have hOwnC1 : SfScratchOwned ScratchOwn ((40#64, ctxRaw) :: kept) m1 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnCx1
    · exact hOwnK1 bp hmem
  have hm1 : (LkLiveHeapInvCore rt H2 ⋆
      (region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F2)) m1 := by
    fperm hm1a
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hm1 hOwnC1 h1)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨h2, hOp2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢
  obtain ⟨hm2All, hOwnOp2, hOwnK2, hNeOp⟩ := hOp2 hop
  let kept2 : List (BitVec 64 × BitVec 64) := (56#64, opsRaw) :: (40#64, ctxRaw) :: kept
  have hOwnK2All : SfScratchOwned ScratchOwn kept2 m2 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnOp2
    · exact hOwnK2 bp hmem
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hRo, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp hm2
  have hm2Eq : (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Eq mRm2) m2 :=
    sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRm2, hRo, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  obtain ⟨hP3, hOwn3⟩ := checkDeclV2_ctxOps_init
    (P := lkEnvLiveMem H2 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
      ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F2)
    (sfScratchOwned_local hMh.own_local kept2)
    (by fperm hm2All) hm2Eq hm3 hOwnK2All
  let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
    opsRaw RoFrame
  have hExt3 : (LkLiveHeapInvCore rt H2 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 := by
    have t1 : (lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
        (LkLiveHeapInvCore rt H2 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         lkEnvLiveMem H2 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
         ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F2)) m3 := by fperm hP3
    have t2 := sep_mono
      (P' := fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m)
      (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) t1
    dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm t2
  have hLive3 : SfLiveEnvMem (lkConcreteHeapDen rt) H2 envPtr lkenv m3 :=
    ⟨lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F2, by
      dsimp only [lkConcreteHeapDen]; fperm hExt3⟩
  have hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, sfLiveEnvMem_to_heapInv hLive3, hLive3⟩
  obtain ⟨den, addrs, hDen3, hDenOut, hStepF⟩ :=
    hProvV2 H2 ctxRaw opsRaw pChk pES pIP pDE pAI F2 kept2 m3
      hRo hInv3 hSup hPol hDecl2 hRootDecl hOwn3 hExt3
  have hWpAd := addDeclStep_castB_sound hΨm hcs hInv3.2.1 hInv3.2.2.1 hPol hStepF hDen3
    (hk3 m3 hm3Rm)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m3 hWpAd
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨h4, hOut4⟩
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨budSub', bud', lkenv', env', oc', hDen4, hOutC⟩ := hOut4 rfl
    obtain ⟨H4, F4, hLe24, hOwn4, hAll4⟩ := hDenOut lkenv' m4 hDen4
    have hLe04 : LkHeapLeOn (HeapReach H0 Roots) H0 H4 :=
      LkHeapLeOn.trans hLe02 (fun p obj hp ho => hLe24 p obj (lkHeapLeOn_reach_mono hLe02 hp) ho)
    have hOwnOp4 : ScratchOwn 56#64 opsRaw m4 := hOwn4 (56#64, opsRaw) List.mem_cons_self
    have hOwnK4 : SfScratchOwned ScratchOwn ((40#64, ctxRaw) :: kept) m4 :=
      fun bp hbp => hOwn4 bp (List.mem_cons_of_mem _ hbp)
    have hFlat4 : (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
        (region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
         lkEnvLiveMem H4 envPtr lkenv' ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by
      have t1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
          (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
           ScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen, ExtFrame, SfDeclStepExtFrame] at hAll4
        fperm hAll4
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      fperm t2
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 56#64) (by decide) hop hFlat4 hOwnOp4 hOwnK4
        (fun bp hbp => (hNeOp bp hbp).symm) h4)
      fun () m5 ⟨h5, hm5, hOwn5⟩ => ?_
    have hOwnCx5 : ScratchOwn 40#64 ctxRaw m5 := hOwn5 (40#64, ctxRaw) List.mem_cons_self
    have hOwnK5 : SfScratchOwned ScratchOwn kept m5 :=
      fun bp hbp => hOwn5 bp (List.mem_cons_of_mem _ hbp)
    have hm5' : (LkLiveHeapInvCore rt H4 ⋆ region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
        (lkEnvLiveMem H4 envPtr lkenv' ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m5 := by
      fperm hm5
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 40#64) (by decide) hcx hm5' hOwnCx5 hOwnK5
        (fun bp hbp => (hNeCx bp hbp).symm) h5)
      fun () m6 ⟨hq6, hm6, hOwn6⟩ => ?_
    have hCore6 : (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
        StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4) m6 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm6
    have hLive6 : SfLiveEnvMem (lkConcreteHeapDen rt) H4 envPtr lkenv' m6 :=
      sfLiveEnvMem_iff_core.mpr ⟨StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4, by fperm hCore6⟩
    have hInv6 : SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H4 m6 :=
      ⟨hOutC.1, hOutC.2.1, hOutC.2.2.1, Spec.VEnv.le_trans hInv.2.2.2.1 hOutC.2.2.2.1,
        sfLiveEnvMem_to_heapInv hLive6, hLive6⟩
    exact ⟨hq6, fun _ =>
      ⟨budSub', bud', oc', lkenv', env', H4, F4, hInv6, hCore6, hOwn6, hLe04, hOutC.2.2.2.1,
        hOutC⟩⟩
  · refine hMh.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hMh.free_mono _ _ _ _ _ _ h5 fun () m6 h6 => hErr rc m6 hrc h6

/-- **Policy-Free V2 Loop-Step Soundness Predicate (`lkSfV2LoopStepSoundCastB`):**
unlike V1's `SfLoopStepSoundCastB` (which required external `SfSupportedDecl d` and
`SfDeclPolicyOn CanonAxOk env lkenv d`), V2's runtime `lk_sf_v2_decl_depth_no_mdata` and
`lk_sf_v2_check_std3_decl` enforce BOTH dynamically, so the loop advances `SfDeclLoopInvCastB`
for **EVERY** arbitrary decoded declaration `d : LkDecl`! -/
@[expose] def lkSfV2LoopStepSoundCastB
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame KeepMeta : Mem 64 → Prop)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H m →
    SfDeclsLiveIn (p :: ps) (d :: ds) H →
    KeepMeta m →
    (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
     StInitMem st rt pool envPtr ⋆
     SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
     KeepFrame ⋆ F_used) m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
          SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          KeepMeta m' ∧
          env.LE env' ∧
          SfDeclsLiveIn ps ds H' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆
           SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
           KeepFrame ⋆ F_used') m')) m

/-- **Policy-Free Loop-Step Assembly from `lkSfV2CheckDeclHooksSpec_castB_sound`:**
lifts single-step `lk_sf_v2_check_decl_hooks` soundness to `lkSfV2LoopStepSoundCastB` over arbitrary
untrusted declarations (preserving `SfDeclsLiveIn` across the remaining tail `ps`/`ds`). -/
theorem lkSfV2LoopStepSoundCastB_of_checkDeclHooks
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {S_gd : Spec [i64, i64, i64] [i32]} {S_s3 : Spec [i64, i64, i64, i64] [i32]}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hGdM : SpecMono S_gd) (hS3M : SpecMono S_s3)
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem ScratchOwn)
    (hGdSound : ∀ (lkenv : LkEnv) (H0 : LkHeapMap) (declPtr : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F0 : Mem 64 → Prop) (m0 : Mem 64) (Q0 : Post [i32]),
      LiveDeclIn H0 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
        StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m0 →
      SfScratchOwned ScratchOwn kept m0 →
      lkCps S_gd (rt, declPtr, 64#64, ()) Q0 m0 →
      lkCps S_gd (rt, declPtr, 64#64, ()) (fun (gd, ()) m1 =>
        Q0 (gd, ()) m1 ∧
        (gd ≠ 2#32 → gd ≠ 0#32 →
          ∃ (H1 : LkHeapMap) (F1 : Mem 64 → Prop),
            SfSupportedDecl decl ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H1 ∧
            LiveDeclIn H1 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
              StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F1) m1 ∧
            SfScratchOwned ScratchOwn kept m1)) m0)
    (hS3Sound : ∀ (lkenv : LkEnv) (env : Spec.VEnv) (H1 : LkHeapMap) (declPtr : BitVec 64)
        (decl : LkDecl) (Roots : BitVec 64 → Prop) (RoFrame F1 : Mem 64 → Prop)
        (m1 : Mem 64) (Q1 : Post [i32]),
      SfSupportedDecl decl → LiveDeclIn H1 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
        StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F1) m1 →
      SfScratchOwned ScratchOwn kept m1 →
      lkCps S_s3 (rt, pool, envPtr, declPtr, ()) Q1 m1 →
      lkCps S_s3 (rt, pool, envPtr, declPtr, ()) (fun (s3, ()) m2 =>
        Q1 (s3, ()) m2 ∧
        (s3 ≠ 2#32 → s3 ≠ 0#32 →
          ∃ (H2 : LkHeapMap) (F2 : Mem 64 → Prop),
            Std3DeclPolicy env lkenv decl ∧
            LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
            LiveDeclIn H2 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
              StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F2) m2 ∧
            SfScratchOwned ScratchOwn kept m2)) m1)
    (hProvV2 : ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (kept2 : List (BitVec 64 × BitVec 64)) (m3 : Mem 64),
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfSupportedDecl decl → Std3DeclPolicy env lkenv decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfScratchOwned ScratchOwn kept2 m3 →
      let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
        opsRaw RoFrame
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      ∃ (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs),
        den.denEnv m3 envPtr lkenv ∧
        (∀ lkenv' m', den.denEnv m' envPtr lkenv' →
          ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
            LkHeapLeOn (HeapReach H2 Roots) H2 H' ∧
            SfScratchOwned ScratchOwn kept2 m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F') m') ∧
        AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro den addrs env lkenv rt pool envPtr
          declPtr opsRaw decl m3) :
    lkSfV2LoopStepSoundCastB StInitMem KeepFrame (SfScratchOwned ScratchOwn kept)
      (lkSfV2CheckDeclHooksSpec ro S_gd S_s3 S_mal S_free (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfV2CheckDeclHooksSpec ro S_gd S_s3 S_mal S_free (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks := by
  intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hLiveArr hOwn hMem hPre
  have hArrSplit : (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆
      (SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ KeepFrame) ⋆
      (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F_used)) m := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
         StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by fperm hMem
    have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps) (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
    fperm t2
  let Roots : BitVec 64 → Prop := fun q => q ∈ (p :: ps)
  have hStep := lkSfV2CheckDeclHooksSpec_castB_sound (Roots := Roots) hΨm hcs hGdM hS3M hMh hTcSt
    (fun m0 Q0 hm0 ho0 hq0 => hGdSound lkenv H p d Roots _ _ m0 Q0
      (sfDeclsLiveIn_head hLiveArr) List.mem_cons_self hm0 ho0 hq0)
    (fun H1 F1 m1 Q1 hS hD hm1 ho1 hq1 => hS3Sound lkenv env H1 p d Roots _ F1 m1 Q1 hS hD
      List.mem_cons_self hm1 ho1 hq1)
    (fun H2 cx op a b c d' e F2 k2 m3 =>
      hProvV2 budSub bud oc lkenv env H2 p cx op a b c d' e d Roots _ F2 k2 m3)
    hInv hArrSplit hOwn List.mem_cons_self hPre
  refine lkSfV2CheckDeclHooksSpec_mono hGdM hS3M hMh.mal_mono hMh.free_mono
    (lkAddDeclFullBodySpec_mono Γext Ψ ro) _ _ _ _ _ _ hStep fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hrc⟩ => ⟨hq, ?_⟩
  intro hrc0
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hMem', hOwn', hLe, hEnvLe, _⟩ := hrc hrc0
  exact ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hOwn', hEnvLe,
    sfDeclsLiveIn_tail_mono_on hLiveArr hLe, by fperm hMem'⟩

/-- Direct adapter from policy-free `lkSfV2LoopStepSoundCastB` to V1's `SfLoopStepSoundCastB`. -/
theorem lkSfV2LoopStepSoundCastB_to_v1 {CanonAxOk : LkAxiomVal → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (h : lkSfV2LoopStepSoundCastB StInitMem KeepFrame KeepMeta S_declIn S_declOut
      rt pool st envPtr declsPtr hooks) :
    SfLoopStepSoundCastB CanonAxOk StInitMem KeepFrame KeepMeta S_declIn S_declOut
      rt pool st envPtr declsPtr hooks :=
  fun idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv _ _ hLive hOwn hMem hPre =>
    h idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hLive hOwn hMem hPre

end

#assert_std3 lkSfV2AdOpsRoMatch
#assert_std3 lkSfV2CheckDeclHooksSpec
#assert_std3 lkSfV2CheckDeclHooksSpec_mono
#assert_std3 lk_sf_v2_check_decl_hooks_wp
#assert_std3 lkSfV2CheckDeclSpec
#assert_std3 lkSfV2CheckDeclSpec_mono
#assert_std3 lk_sf_v2_check_decl_wp
#assert_std3 lkSfV2CheckDeclHooks_total_safe
#assert_std3 sfCanonΓL1_has_v2_addDecl_leaves
#assert_std3 lkSfV2CheckDeclHooksSpec_ext_mono
#assert_std3 lkSfV2AddDeclStep_castB_of_core_and_ind
#assert_std3 lkSfV2_gEnvIndState_addQuot_ok
#assert_std3 lkSfV2CheckDeclHooksSpec_castB_sound
#assert_std3 lkSfV2LoopStepSoundCastB
#assert_std3 lkSfV2LoopStepSoundCastB_of_checkDeclHooks
#assert_std3 lkSfV2LoopStepSoundCastB_to_v1

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpDeclStep
