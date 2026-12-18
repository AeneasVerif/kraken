/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock Plain SingleFile Arena Driver WPs, `CastB` Bridge & Direct Concrete Witnesses
(`UnivArenaDriverWpPlain`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`/`axiom`/`unsafe`/
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-D Track `SF-D2` Plain driver:

1. **Shared Arena & `CastB` Helpers:** `lkDecodeInv_rt_destroy`, `lkSfArenaBuf_to_region88`,
   `sfWriteOptU64_preserves_frame`, `lkSfRunArenaDecodedSpec_mono_p`, plus
   `sfDriverStreamPolicyOk` & `sfDriverNativePostCastB` (definitionally identical to
   `UnivSingleFileTopWp.{sfUnivStreamPolicyOk,sfUnivNativePostCastB}`).
2. **Unconditional Full-Freeing Plain Drivers (`[P0-1, P0-2, P0-3, P1-3]`):**
   uses `lkTcStateInitExtSpec` + `lkEnvDestroyExtSpec` + `lkTcStateDestroyExtSpec` (`0` legacy
   `LkTwoZoneInv`!) and weakens `Ψ` to `sfAdCodeSpec Γplain Γ`, delivering BOTH legacy 8-bounded
   (`lk_sf_check_arena_native_plain_driver{_ext}_wp`, `_hbody_bridge`) AND 19-rule `CastB`
   (`lk_sf_check_arena_native_plain_driver{_ext}_castB_wp`, `_hbody_castB_bridge`) drivers!
3. **Direct Concrete Finite-`Mem 64` Non-Vacuity Witnesses (`[P1-2]`):**
   `nv_plain_driver_ext_direct_concrete_mem` and `nv_plain_driver_ext_castB_direct_concrete_mem`
   **DIRECTLY instantiate** `lk_sf_check_arena_native_plain_driver_ext{_castB}_wp` on
   `nvPlainArenaMem nvEmptyLksfBytes`, alongside `nv_plain_arena_exact_rc0_defP0_concrete_mem`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Env.Spec Env.ProofsEnv Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy Spec.TcEnvMetaCastCore
open Accel.Qbe3WpKernelSound
open TypeChecker.State TypeChecker.EngineWpState
open Decode Kernel Wp Wp2 ByteSemBridge FullWpEmbed FullWpPlain FullWpBadHdr
open FullWpCanon hiding sfCanonΓ_of_L1
open FullWpL1Env FullWpL1Env2 FullWpL1Check FullWpL1Dec FullWpL2Api FullWpL2Plain FullWpL3Plain
open FullWpDefP0Helpers FullWpDefP0 FullWpTop UnivDecodeSpec UnivDecodeHelpersWp
open UnivDecodeHelpersWp2 UnivDecodeHelpersWp6 UnivDecodeHelpersWp7 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivAddDeclIndWpBase UnivAddDeclIndWp UnivSingleFileDeclLoop
open UnivTcFullCicBase UnivTcFullCicCastEnv
open NativeBinCb NativeBinWpCore NativeBinWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivHeapDen hiding LkHeapDen
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaDriverWpPlain leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

/-! ## 1. Shared Arena & `CastB` Helpers -/

/-- Direct `lkRtDestroySpec` discharge from any `lkDecodeModel.inv rt st roots ⋆ R`! -/
theorem lkDecodeInv_rt_destroy {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    lkRtDestroySpec (rt, ()) m (fun () _ => True) (fun _ _ _ _ => False) := by
  dsimp only [lkDecodeModel, lkDecodeInv] at hm
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hm
  have hmAll : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      (lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
    have t : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    unfold LkDecodeZoneData.mem at t; fperm t
  by_cases hds0 : w.rm.delStack = 0#64
  · refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R, ?_⟩
    rw [ite_eq_left hds0]; exact ⟨by fperm hmAll, fun _ _ => trivial⟩
  · have hcapPos : 0 < w.rm.delCap := by
      cases hc : w.rm.delCap with
      | zero => exact absurd (w.cap0 hc).1 hds0
      | succ _ => exact Nat.zero_lt_succ _
    obtain ⟨_, hlvDs, hleDs, hfitDs, hlenDs⟩ := w.capPos hcapPos
    have hdsReg : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        region w.rm.delStack w.dsCapBytes ⋆
        (lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
      unfold lkDelStackMem at hmAll
      rw [ite_eq_right (by omega : w.rm.delCap ≠ 0)] at hmAll
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmAll hlenDs
      have ha : (region w.rm.delStack (w.rm.delCap * 8) ⋆
          (region (w.rm.delStack + BitVec.ofNat 64 (w.rm.delCap * 8))
            (w.dsCapBytes - w.rm.delCap * 8) ⋆
           MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m :=
        sep_mono (P := array64 w.rm.delStack w.dsRest) (fun _ ha => by
            have h := sf_array64_to_region (vs := w.dsRest) (m := _) (R := emp)
              (by rw [hlenDs]; omega) (by rw [sep_emp]; exact ha)
            rw [hlenDs, sep_emp] at h; exact h)
          (by fperm hmAll)
      have hmg := sf_region_merge (a := w.rm.delStack) (n₁ := w.rm.delCap * 8)
        (n₂ := w.dsCapBytes - w.rm.delCap * 8) (by omega) (m := m) (by framecalc using ha)
      rw [show w.rm.delCap * 8 + (w.dsCapBytes - w.rm.delCap * 8) = w.dsCapBytes by omega] at hmg
      fperm hmg
    refine ⟨w.regs, w.live, w.rm,
      lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R, ?_⟩
    rw [ite_eq_right hds0]
    exact ⟨w.dsCapBytes, hlvDs, by fperm hdsReg, fun _ _ _ _ => trivial⟩

theorem lkSfArenaBuf_to_region88 {ab d0 d1 m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64}
    {m8 m9 : BitVec 32} {m : Mem 64}
    (h : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0 m1 m2 m3 m4 m5 m6 m7 m8 m9) m) :
    region ab 88 m := by
  have h80 : (region ab 80 ⋆ (cell (t := i32) (ab + 80#64) m8 ⋆
      cell (t := i32) (ab + 84#64) m9)) m :=
    sf_array64_to_region (vs := [d0, d1, m0, m1, m2, m3, m4, m5, m6, m7]) (by simp) (by
      unfold lkSfModeVSpecMem at h; simp only [array64, BitVec.add_assoc] at h ⊢; framecalc using h)
  have h4a : (region (ab + 80#64) 4 ⋆ (region ab 80 ⋆ cell (t := i32) (ab + 84#64) m9)) m :=
    sep_mono (fun _ => cell_to_region (b := 4)) (by fperm h80)
  have h4b : (region (ab + 84#64) 4 ⋆ (region ab 80 ⋆ region (ab + 80#64) 4)) m :=
    sep_mono (fun _ => cell_to_region (b := 4)) (by fperm h4a)
  have h84 : (region ab 84 ⋆ region (ab + 84#64) 4) m :=
    sf_region_merge (a := ab) (n₁ := 80) (n₂ := 4) (by decide) (by fperm h4b)
  have h88 : (region ab 88 ⋆ emp) m :=
    sf_region_merge (a := ab) (n₁ := 84) (n₂ := 4) (by decide) (by rw [sep_emp]; exact h84)
  rwa [sep_emp] at h88

theorem sfWriteOptU64_preserves_frame {outPtr v : BitVec 64} {G F : Mem 64 → Prop} {m : Mem 64}
    {K : Mem 64 → Prop}
    (hBuf : (G ⋆ (if outPtr = 0#64 then emp else fun m' => ∃ old : BitVec 64, cell64 outPtr old m')
      ⋆ F) m) (hW : sfWriteOptU64 outPtr v m K) :
    sfWriteOptU64 outPtr v m (fun m' => K m' ∧ ∃ Rf, (G ⋆ Rf) m') := by
  dsimp only [sfWriteOptU64] at hW ⊢
  by_cases h0 : outPtr = 0#64
  · rw [ite_eq_left h0] at hW hBuf ⊢; exact ⟨hW, F, by fperm hBuf⟩
  · rw [ite_eq_right h0] at hW hBuf ⊢
    rcases hW with ⟨old, R, hm, hk⟩; obtain ⟨mC, mR, hu, hd, hC, hR⟩ := sep_iff.mp hm
    refine ⟨old, Eq mR, sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩, fun m' hm' => ?_⟩
    obtain ⟨mC', mR', hu', hd', hC', hR'⟩ := sep_iff.mp hm'; subst hR'
    have hP0 : ((G ⋆ F) ⋆ region outPtr 8) m := by
      have t2 := sep_mono (P' := region outPtr 8) (fun _ ⟨_, hc⟩ => cell_to_region (b := 8) hc)
        (by fperm hBuf : ((fun m1 => ∃ old0 : BitVec 64, cell64 outPtr old0 m1) ⋆ (G ⋆ F)) m)
      fperm t2
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i : Nat, i < 8 ∧ k = outPtr + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff) (fun _ hc => region_mem_iff (cell_to_region (b := 8) hc))
      hP0 (sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩) (sep_iff.mpr ⟨mC', mR, hu', hd', hC', rfl⟩)
    exact ⟨hk m' (sep_iff.mpr ⟨mC', mR, hu', hd', hC', hR⟩), F ⋆ cell64 outPtr v, by fperm hRep⟩

theorem lkSfRunArenaDecodedSpec_mono_p
    {S_modeV S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    (hMvM : SpecMono S_modeV) (hPlM : SpecMono S_plain) :
    SpecMono (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
      S_modeV S_plain
      (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)) := by
  rintro ⟨rt0, fp, fl, mv, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hab : ab = 0#64
  · rw [ite_eq_left hab] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hab] at h1 ⊢
  rcases h1 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, hk2⟩
  refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, fun m2 hm2 => ?_⟩
  refine univDecodeFileSpec_mono lkDecodeModel _ _ _ _ _ _ (hk2 m2 hm2) fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases hdrc : drc ≠ 0#32
  · rw [ite_eq_left hdrc] at h3 ⊢; exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 => hi _ m4
  rw [ite_eq_right hdrc] at h3 ⊢
  let Ktail (Q : Post [i64]) (rc : BitVec 32) (m4 : Mem 64) : Prop :=
    lkCps (univFreeModeVSpecSpec lkDecodeModel) (rt0, ab + 16#64, ()) (fun () m5 =>
      ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m5 ∧
        lkCps (univFreeObjArraySpec lkDecodeModel) (rt0, d5, n5, ()) (fun () m6 =>
          lkCps c0MheapFreeSpec (rt0, ab, ()) (fun () m7 => Q (rc.setWidth 64, ()) m7) m6) m5) m4
  have hTail : ∀ rc m4, Ktail Q1 rc m4 → Ktail Q2 rc m4 := fun rc m4 h4 =>
    univFreeModeVSpecSpec_mono lkDecodeModel _ _ _ _ _ _ h4 fun () _ ⟨d5, n5, Rd5, hm5, h5⟩ =>
      ⟨d5, n5, Rd5, hm5, univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ h5 fun () _ h6 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h6 fun () m7 => hi _ m7⟩
  by_cases hmv : mv ≠ 0#64
  · rw [ite_eq_left hmv] at h3 ⊢
    refine univDecodeModeVBlobSpec_mono lkDecodeModel _ _ _ _ _ _ h3
      fun ⟨mrc, ⟨⟩⟩ m3b ⟨decls, nDecls, Rd, hm3b, h3b⟩ => ⟨decls, nDecls, Rd, hm3b, ?_⟩
    dsimp only at h3b ⊢
    by_cases hmrc : mrc ≠ 0#32
    · rw [ite_eq_left hmrc] at h3b ⊢
      exact univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ h3b fun () _ h4 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 => hi _ m5
    · rw [ite_eq_right hmrc] at h3b ⊢; exact hMvM _ _ _ _ _ _ h3b fun ⟨rc, ⟨⟩⟩ m4 => hTail rc m4
  · rw [ite_eq_right hmv] at h3 ⊢; rcases h3 with ⟨decls, nDecls, Rd, hm3, hPl⟩
    exact ⟨decls, nDecls, Rd, hm3, hPlM _ _ _ _ _ _ hPl fun ⟨rc, ⟨⟩⟩ m4 => hTail rc m4⟩

/-- Stream-level `CanonAxOk` + Phase-1 non-nestedness + hook-safety policy on `bs : List UInt8`
(definitionally identical to `UnivSingleFileTopWp.sfUnivStreamPolicyOk`!). -/
@[expose] def sfDriverStreamPolicyOk (CanonAxOk : LkAxiomVal → Prop) (bs : List UInt8) : Prop :=
  ∀ ds, sfDecodeFilePure bs = some ds →
    ∀ d ∈ ds, ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d

/-- **Universal 19-Rule SingleFile Native Postcondition (`sfDriverNativePostCastB`)**:
definitionally identical (`rfl`) to `UnivSingleFileTopWp.sfUnivNativePostCastB`! -/
@[expose] def sfDriverNativePostCastB (CanonAxOk : LkAxiomVal → Prop) : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | none => True
    | some bs =>
      sfDriverStreamPolicyOk CanonAxOk bs →
      obs.rc = 0#64 →
        ∃ (ds : List LkDecl) (budSub' bud' : VBudget)
          (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv),
          sfDecodeFilePure bs = some ds ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧
          Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some { uvars := 0, type := .sort .zero } →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName []))

/-! ## 2. Unconditional Full-Freeing Plain Drivers (`[P0-1, P0-2, P0-3, P1-3]`) -/

/-- Bounded-8 CIC soundness + False-consistency witness for a decoded declaration stream `ds`. -/
@[expose] def SfStreamSoundB8 (ds : List LkDecl) : Prop :=
  ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
    WFStd3B (fun k => k ≤ 8) bud' env' ∧ WFStd3StdHooks env' ∧ TrEnvStd3 lkenv' env' ∧
    EnvFreshAligned lkenv' env' ∧ LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
    (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (¬ ∃ (e : LkExpr) (t : VExpr), TrExpr env' lkenv' [] .empty e t ∧
        HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t (.const stdFalseName [])))

/-- Bounded-8 CIC soundness + False-consistency witness for raw `LKSF` input bytes `bs`. -/
@[expose] def SfBytesSoundB8 (bs : List UInt8) : Prop :=
  ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundB8 ds

private theorem sfWriteOptU64_mono_p {a v : BitVec 64} {m : Mem 64} {K1 K2 : Mem 64 → Prop}
    (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU64 a v m K1) : sfWriteOptU64 a v m K2 := by
  dsimp only [sfWriteOptU64] at h ⊢
  by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

/-- **Full-Freeing CPS Soundness for `lkSfCheckDeclsHooksSpec`** over unconditional
`lkTcStateInitExtSpec` + ANY `SpecMono S_stDest` (`[P0-2]`, ZERO legacy `LkTwoZoneInv`!). -/
theorem lkSfCheckDeclsHooksSpec_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop}
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declIn (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declOut (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundB8 ds))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundB8 ds) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨upEnv, R0, hm0, hbr⟩
  refine ⟨upEnv, R0, hm0, ?_⟩
  by_cases hu : upEnv ≠ 0#64
  · rw [ite_eq_left hu] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hu] at hbr ⊢
  by_cases hnd : BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hnd] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hnd] at hbr ⊢
  have hmCore0 : (LkLiveHeapInvCore rt H0 ⋆
      (lkEnvLiveMem H0 envPtr {} ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0 := by fperm hEmptyMem
  refine hMh.mal_mono _ _ _ _ _ _
    (hMh.mal_pres (kept := []) (by decide) hmCore0 (fun _ h => by cases h) hbr)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hs : stRaw = 0#64
  · rw [ite_eq_left hs] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hs] at h1 ⊢
  obtain ⟨hm1a, hOwnSt1, _, _⟩ := hSt1 hs
  have hOwn1 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 := fun bp hbp => by
    simp only [List.mem_singleton] at hbp; subst hbp; exact hOwnSt1
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆
      (sfScratchPad 216#64 stRaw ⋆ lkEnvLiveMem H0 envPtr {} ⋆
       SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine lkTcStateInitExtSpec_mono _ _ _ _ _ _ (lkTcStateInitExtSpec_pres hm1 hOwn1 h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢
  obtain ⟨hm2a, hOwn2⟩ := hOk2 hok
  have hm2 : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr {} ⋆
      sfTcStateInitMem stRaw rt pool envPtr ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      sfScratchPad 216#64 stRaw ⋆ F0) m2 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm2a
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hdsLen : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    have hle := (sfDecodeFilePure_supported hDec).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold sfMaxTableItems at hle; omega)]
  have hlenP' : dsP.length = ds.length := hlenP.trans hdsLen
  refine ⟨dsP, hlenP, hfitP, ?_⟩
  have hLpOut := lkSfDeclLoopSpec_sound_bounded hOutM hDec hPol hlenP' (hStep stRaw)
    hLive0 hOwn2 hm2 hlp2
  refine lkSfDeclLoopSpec_mono hOutM hLpOut fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  refine hStDM _ _ _ _ _ _ h3 fun () _ h4 =>
    hMh.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩
  obtain ⟨bud', lkenv', env', _, _, _, _, _, _, _, hwfB', hsh', htr', hal', hSeq', hCons'⟩ :=
    hRes3 hrc0
  exact ⟨bud', lkenv', env', hwfB', hsh', htr', hal', hSeq', hCons'⟩

/-- **Full-Freeing CPS Soundness for `lkSfCheckFileFromEmptySpec`** over unconditional
`lkEnvDestroyExtSpec` + `lkTcStateInitExtSpec` + ANY `SpecMono S_stDest` (`[P0-1, P0-2]`)! -/
theorem lkSfCheckFileFromEmptySpec_sound_bounded_ext {CanonAxOk : LkAxiomVal → Prop}
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
      lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declOut)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundB8 ds))
      (fun _ _ _ _ => False) := by
  have hFileHeap := sfCheckFileEmptyHeapOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundB8 ds) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps] at hPre ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right hrt] at hPre ⊢
  have hm0 : (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0 := by fperm hArr0
  refine hFileHeap.mheap.mal_mono _ _ _ _ _ _
    (hFileHeap.mheap.mal_pres (kept := []) (by decide) hm0 (fun _ h => by cases h) hPre)
    fun ⟨envRaw, ⟨⟩⟩ m1 ⟨h1, hE1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases henv : envRaw = 0#64
  · rw [ite_eq_left henv] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right henv] at h1 ⊢
  obtain ⟨hm1a, _, _, _⟩ := hE1 henv
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region envRaw 64 ⋆
      (sfScratchPad 64#64 envRaw ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine hFileHeap.envInit_mono _ _ _ _ _ _ (hFileHeap.envInit_empty henv hm1 h1)
    fun () m2 ⟨h2, hm2⟩ => ?_
  have hm2' : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ (sfScratchPad 64#64 envRaw ⋆ F0)) m2 := by fperm hm2
  have hDcl := lkSfCheckDeclsHooksSpec_sound_bounded_ext hDec hPol hStDM hOutM (hStep envRaw)
    hLive0 hm2' h2
  refine lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono hStDM hOutM _ _ _ _ _ _ hDcl fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  exact hFileHeap.envDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
    hFileHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, hRes3⟩

/-- Unconditional Plain-mode `lkSfCheckArenaNativeSpec` over `lkEnvDestroyExtSpec` +
`lkTcStateInitExtSpec` (`[P0-1, P0-2]`, ZERO legacy `LkTwoZoneInv`!). -/
abbrev lkSfPlainArenaSpec (S_stDest : Spec [i64] [])
    (S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  lkSfCheckArenaNativeSpec lkRtInitSpec lkRtAddRegionSpec
    (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel) sfModeVBotSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn))
      (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
    lkRtDestroySpec

section PlainDrivers
variable {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
  {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
  (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
include deps api hL2Sub hL1Le hndRt hfl hsc

private theorem lk_sf_check_arena_native_plain_core
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {PRes : List LkDecl → Prop}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hFileSound : ∀ (ds : List LkDecl) (declsPtr : BitVec 64) (ptrs : List (BitVec 64))
      (H0 : LkHeapMap) (F0 : Mem 64 → Prop) (mC : Mem 64) (Kf : Post [i32]),
      sfDecodeFilePure bs = some ds →
      SfDeclsLiveIn ptrs ds H0 →
      (LkLiveHeapInvCore slabPtr H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) mC →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declIn)
        (slabPtr, 0#64, declsPtr, BitVec.ofNat 64 ds.length, 0#64, ()) mC Kf
        (fun _ _ _ _ => False) →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut)
        (slabPtr, 0#64, declsPtr, BitVec.ofNat 64 ds.length, 0#64, ()) mC
        (fun (rc, ()) m' => Kf (rc, ()) m' ∧ (rc = 0#32 → PRes ds)) (fun _ _ _ _ => False))
    (hPre : lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → ∃ ds, sfDecodeFilePure bs = some ds ∧ PRes ds))
      (fun _ _ _ _ => False) := by
  refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono hStDM hOutM)
  have hRunM := lkSfRunArenaDecodedSpec_mono_p sfModeVBotSpec_mono hFileM
  refine lk_sf_check_arena_native_wp ro _ _
    lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 hRunM lkRtDestroySpec_mono_d2
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_init_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _))
      hStDM hStDXf hStD hOutM hDeclOut sfModeVBotSpec_mono sf3b_has_modeV_bot)
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
      (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ ?_
  dsimp only [lkSfPlainArenaSpec, lkSfCheckArenaNativeSpec, lkCps] at hPre ⊢
  refine sfWriteOptU64_mono_p (fun m1 ⟨h1, Rf1, hm1⟩ => ?_)
    (sfWriteOptU64_preserves_frame (G := bytes filePtr bs ⋆ region slabPtr slabLen.toNat)
      (by fperm hFileBuf0) hPre)
  by_cases hsp : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hsp] at h1 ⊢; exact ⟨h1, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hsp] at h1 ⊢
  have ⟨hspNe, hultF⟩ := not_or.mp hsp
  have hultF' : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
  refine lkRtInitSpec_mono_d2 _ _ _ _ _ _
    (sf_rtInit_file_pres (filePtr := filePtr) (bs := bs) hspNe hultF' ⟨Rf1, by fperm hm1⟩ h1)
    fun () m2 ⟨h2, hFile2⟩ =>
    lkRtAddRegionSpec_mono_d2 _ _ _ _ _ _
      (sf_addReg_file_pres (filePtr := filePtr) (bs := bs) hultF' hFile2 h2)
      fun ⟨ok, ⟨⟩⟩ m3 ⟨h3, hOk3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hok : ok = 0#64
  · rw [ite_eq_left hok] at h3 ⊢
    exact lkRtDestroySpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 hq =>
      ⟨hq, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hok] at h3 ⊢
  have hRunS : lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
      (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
      sfModeVBotSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_declOut))
      (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)
      (slabPtr, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m3
      (fun (rc64, ()) m4 =>
        (∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m4 ∧
          lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
            Q (if rc64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc64, ()) m5) m4) ∧
        (rc64 = 0#64 → ∃ ds, sfDecodeFilePure bs = some ds ∧ PRes ds))
      (fun _ _ _ _ => False) := by
    dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h3 ⊢
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ (sf_malAb_file_pres (hOk3 hok) h3)
      fun ⟨ab, ⟨⟩⟩ mA ⟨hA, hAb⟩ => ?_
    dsimp only at hA ⊢
    by_cases hab : ab = 0#64
    · rw [ite_eq_left hab] at hA ⊢; exact ⟨hA, fun h0 => absurd h0 (by decide)⟩
    rw [ite_eq_right hab] at hA ⊢
    obtain ⟨RfA, hmFileA⟩ := hAb hab
    rcases hA with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hmA, hkB⟩
    obtain ⟨mBlkA, mRabA, huA, hdA, hBlkA, hRabA⟩ := sep_iff.mp hmA
    have hmAEq : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
        lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v ⋆ Eq mRabA) mA :=
      sep_iff.mpr ⟨mBlkA, mRabA, huA, hdA, hBlkA, rfl⟩
    refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Eq mRabA, hmAEq,
      fun mB hmB => ?_⟩
    have hmBRab : (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
        lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ Rab)
        mB := sep_mono_r (fun _ h => h ▸ hRabA) hmB
    have hFileB : ∃ RfB, (bytes filePtr bs ⋆ RfB) mB := by
      have hRep := sep_sameDom_replace
        (dom := fun k => ∃ i : Nat, i < 88 ∧ k = ab + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff) (fun _ hb => region_mem_iff (lkSfArenaBuf_to_region88 hb))
        (by fperm hmFileA : ((bytes filePtr bs ⋆ RfA) ⋆ region ab 88) mA) hmAEq hmB
      exact ⟨RfA ⋆ (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
        lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32),
        by fperm hRep⟩
    have hDC := (lk_sf_decode_file_contract slabPtr filePtr ab (ab + 8#64) bs).dec_sound
      hBsFit hFileB (hkB mB hmBRab)
    refine univDecodeFileSpec_mono lkDecodeModel _ _ _ _ _ _ hDC fun ⟨drc, ⟨⟩⟩ mC ⟨hC, hDecR⟩ => ?_
    dsimp only at hC ⊢
    by_cases hdrc : drc ≠ 0#32
    · rw [ite_eq_left hdrc] at hC ⊢
      exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hC fun () mD hD =>
        ⟨hD, fun h0 => absurd ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff drc).mp h0) hdrc⟩
    rw [ite_eq_right hdrc] at hC ⊢
    obtain ⟨ds, declsPtr, ptrs, H0, F0, hPure, _, ⟨RdA, hmA'⟩, hLive0, hArr0⟩ :=
      hDecR (Classical.not_not.mp hdrc)
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)] at hC ⊢
    rcases hC with ⟨decls, nDecls, Rd, hmC, hPlain⟩
    have hdeclsEq : decls = declsPtr :=
      Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmC⟩ ⟨_, by fperm hmA'⟩
    have hnEq : nDecls = BitVec.ofNat 64 ds.length :=
      Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmC⟩ ⟨_, by fperm hmA'⟩
    subst hdeclsEq; subst hnEq
    refine ⟨decls, BitVec.ofNat 64 ds.length, Rd, hmC, ?_⟩
    have hFileOut := hFileSound ds decls ptrs H0 F0 mC _ hPure hLive0 hArr0 hPlain
    refine hFileM _ _ _ _ _ _ hFileOut fun ⟨rc, ⟨⟩⟩ mD ⟨hD, hResD⟩ => ?_
    refine univFreeModeVSpecSpec_mono lkDecodeModel _ _ _ _ _ _ hD
      fun () mE ⟨d5, n5, Rd5, hmE, hE⟩ =>
      ⟨d5, n5, Rd5, hmE, univFreeObjArraySpec_mono lkDecodeModel _ _ _ _ _ _ hE fun () _ hF =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hF fun () mG hqG =>
          ⟨hqG, fun hrc64 =>
            ⟨ds, hPure, hResD ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff rc).mp hrc64)⟩⟩⟩
  refine hRunM _ _ _ _ _ _ hRunS fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨leaked, Rl, hm4, hdest⟩, hRes4⟩ =>
    ⟨leaked, Rl, hm4, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hdest fun () m5 hq5 =>
      ⟨hq5, fun hrc0 => ?_⟩⟩
  by_cases hlk : rc = 0#64 ∧ leaked ≠ 0#64
  · rw [ite_eq_left hlk] at hrc0; exact absurd hrc0 (by decide)
  · rw [ite_eq_right hlk] at hrc0; exact hRes4 hrc0

/-- **Top-Level Zero-Bridge Full-Freeing Plain Arena Driver WP** (`[P0-1, P0-2, P1-3]`):
executes compiled `lk_sf_check_arena_native.body` directly in `sfCanonΓ` with `Ψ := sfAdCodeSpec
Γplain Γ`, `lkTcStateInitExtSpec`, `lkEnvDestroyExtSpec`, and ANY `SpecMono S_stDest`! -/
theorem lk_sf_check_arena_native_plain_driver_wp
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundB8 bs))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_core deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0
    (fun ds declsPtr _ _ _ _ _ hPure hLive hArr hPl =>
      lkSfCheckFileFromEmptySpec_sound_bounded_ext hPure (hStreamPol ds hPure) hStDM hOutM
        (fun eR sR => hStep eR sR declsPtr) hLive hArr hPl) hPre

/-- Specialization of `lk_sf_check_arena_native_plain_driver_wp` with full-freeing
`S_stDest := lkTcStateDestroyExtSpec` (`[P0-1, P0-2, P1-3]`)! -/
theorem lk_sf_check_arena_native_plain_driver_ext_wp
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec lkTcStateDestroyExtSpec S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundB8 bs))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_driver_wp deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _))
    hOutM hDeclOut hBsFit hFileBuf0 hStreamPol hStep hPre

/-- **`[P1-3]` Top-Level 19-Rule `CastB` Full-Freeing Plain Arena Driver WP**:
consumes `SF-C3b`'s `SfLoopStepSoundCastB` directly in `sfCanonΓ` with `Ψ := sfAdCodeSpec Γplain Γ`,
`lkTcStateInitExtSpec`, and `lkEnvDestroyExtSpec`, delivering `SfBytesSoundCastB8 bs`! -/
theorem lk_sf_check_arena_native_plain_driver_castB_wp
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : sfDriverStreamPolicyOk CanonAxOk bs)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec S_stDest S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundCastB8 bs))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_core deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0
    (fun ds declsPtr _ _ _ _ _ hPure hLive hArr hPl =>
      lkSfCheckFileFromEmptySpec_castB_sound_bounded_ext hPure (hStreamPol ds hPure) hStDM hOutM
        (fun eR sR => hStep eR sR declsPtr) hLive hArr hPl) hPre

/-- Full-freeing `lkTcStateDestroyExtSpec` specialization of
`lk_sf_check_arena_native_plain_driver_castB_wp` (`[P0-1, P0-2, P1-3]`)! -/
theorem lk_sf_check_arena_native_plain_driver_ext_castB_wp
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hStreamPol : sfDriverStreamPolicyOk CanonAxOk bs)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec lkTcStateDestroyExtSpec S_declIn
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧ (rc64 = 0#64 → SfBytesSoundCastB8 bs))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_driver_castB_wp deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      hfl hsc (Nat.le_refl _))
    hOutM hDeclOut hBsFit hFileBuf0 hStreamPol hStep hPre

/-- **`lkSfArenaAbi` `hbodySpec` Bridge (Legacy 8-Bounded, `[P1-3]` `sfAdCodeSpec Γplain Γ`)**:
unpacks `arenaMem inBufs ⋆ arenaMem scrBufs` directly from `lkSfArenaAbi slabLen` into
`lk_sf_check_arena_native_plain_driver_wp`! -/
theorem lk_sf_check_arena_native_plain_hbody_bridge
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStreamPol : ∀ ds, sfDecodeFilePure ins[0]! = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfPlainArenaSpec S_stDest S_declIn
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun _ _ => True) (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : Array (List UInt8),
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          LkSingleFileNativePostStd3 (fun xs => (sfDecodeFilePure xs[0]!).getD []) ins
            ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundB8 ins[0]!))
      (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | _⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by
    have h0 := hgi 0 (by omega); rw [getElem!_pos ins 0 (by omega)]; exact h0
  have hsb : sb = List.replicate slabLen 0 := by
    have h0 := hgs 0 (by simp [lkSfArenaAbi, NativeAbi.ofArgs])
    simpa [lkSfArenaAbi, NativeAbi.ofArgs] using h0
  subst hfb; subst hsb
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!)] [(slabPtr, List.replicate slabLen 0)]
      (lkSfArenaAbi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        0#64, 0#64, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl
  rw [hArgs] at hPre ⊢
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  have hFileBuf0 : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp
       else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ emp) m0 := by
    rw [hSlabTn, ite_eq_left rfl, sep_emp, sep_emp]
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp] at hm
    exact sep_mono_r (fun _ hr => ⟨List.replicate slabLen 0, List.length_replicate, hr.symm⟩) hm
  have hDrv := lk_sf_check_arena_native_plain_driver_wp deps api hL2Sub modeV ro hL1Le
    hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0 hStreamPol (hStep slabPtr) hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m0 hDrv
  rintro ⟨rc64, ⟨⟩⟩ m' ⟨_, hRes⟩
  refine ⟨#[], ArenaReadsOuts.empty, lkSingleFileNativePostStd3_of_seq fun hrc0 => ?_, hRes⟩
  obtain ⟨ds, hPure, _, lkenv', env', _, _, _, _, hSeq', _⟩ := hRes hrc0
  exact ⟨lkenv', env', by simpa [hPure] using hSeq'⟩

/-- **`[P1-3]` 19-Rule `CastB` `lkSfArenaAbi` `hbodySpec` Bridge (ZERO Runtime Bridge!):**
delivers the EXACT `hbodySpec` postcondition `sfDriverNativePostCastB CanonAxOk` (definitionally
identical to `UnivSingleFileTopWp.sfUnivNativePostCastB CanonAxOk`!) directly in `sfCanonΓ` with
`Ψ := sfAdCodeSpec Γplain Γ` for EVERY `ins` of size `1` (both policy-abiding & violating)! -/
theorem lk_sf_check_arena_native_plain_hbody_castB_bridge
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_stDest : Spec [i64] []} (hStDM : SpecMono S_stDest) (hStDXf : S_stDest.XFree)
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPrePol : sfDriverStreamPolicyOk CanonAxOk ins[0]! →
      lkSfPlainArenaSpec S_stDest S_declIn
        (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
        (fun _ _ => True) (fun _ _ _ _ => False))
    (hPreNoPol : ¬ sfDriverStreamPolicyOk CanonAxOk ins[0]! →
      lkSfPlainArenaSpec S_stDest S_declOut
        (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
        (fun _ _ => True) (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfDriverNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | _⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfArenaAbi, NativeAbi.ofArgs] using hgs 0 (by simp [lkSfArenaAbi, NativeAbi.ofArgs])
  subst hfb; subst hsb
  have hget0 : ins[0]? = some ins[0]! := by
    rw [Array.getElem?_eq_getElem (by omega), getElem!_pos ins 0 (by omega)]
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!)] [(slabPtr, List.replicate slabLen 0)]
      (lkSfArenaAbi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        0#64, 0#64, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl
  rw [hArgs] at hPrePol hPreNoPol ⊢
  by_cases hPol : sfDriverStreamPolicyOk CanonAxOk ins[0]!
  · have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
    have hFileBuf0 : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp
         else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ emp) m0 := by
      rw [hSlabTn, ite_eq_left rfl, sep_emp, sep_emp]
      dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp] at hm
      exact sep_mono_r (fun _ hr => ⟨List.replicate slabLen 0, List.length_replicate, hr.symm⟩) hm
    have hDrv := lk_sf_check_arena_native_plain_driver_castB_wp deps api hL2Sub modeV ro hL1Le
      hndRt hfl hsc hStDM hStDXf hStD hOutM hDeclOut hBsFit hFileBuf0 hPol (hStep slabPtr)
      (hPrePol hPol)
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hDrv
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨_, hRes⟩
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    unfold sfDriverNativePostCastB; rw [hget0]
    intro _ hrc0
    obtain ⟨ds, hPure, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩ := hRes hrc0
    exact ⟨ds, budSub', bud', oc', lkenv', env', hPure, h1, h2, h3, h4, h5⟩
  · refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
    have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
      (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        lkTcStateInitExtSpec_mono hStDM hOutM)
    have hRunM := lkSfRunArenaDecodedSpec_mono_p sfModeVBotSpec_mono hFileM
    have hWp := lk_sf_check_arena_native_wp ro _
      (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 hRunM lkRtDestroySpec_mono_d2
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
        lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h)
        (sfL2_has_tc_state_init_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
          hfl hsc (Nat.le_refl _))
        hStDM hStDXf hStD hOutM hDeclOut sfModeVBotSpec_mono sf3b_has_modeV_bot)
      (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
        (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ (hPreNoPol hPol)
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' _
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    unfold sfDriverNativePostCastB; rw [hget0]
    exact fun hp _ => absurd hp hPol

end PlainDrivers

/-! ## 3. `[P1-2]` Direct Concrete Finite-`Mem 64` Non-Vacuity Witnesses -/

/-- Concrete finite `Mem 64` holding a `262144`-byte zeroed slab at `0x100000` followed immediately
by `bs` at `0x140000` (contiguous, non-wrapping, zero host pointers!). -/
@[expose] def nvPlainArenaMem (bs : List UInt8) : Mem 64 :=
  (List.replicate sfSlabLen 0 ++ bs).At 0x100000#64

theorem nvPlainArenaMem_split {bs : List UInt8} (hfit : sfSlabLen + bs.length ≤ 2 ^ 64) :
    (region 0x100000#64 sfSlabLen ⋆ bytes 0x140000#64 bs) (nvPlainArenaMem bs) := by
  have hsp := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8)) bs 0x100000#64
    (by simpa [List.length_replicate] using hfit)
  rw [List.length_replicate, show (0x100000#64 : BitVec 64) + BitVec.ofNat 64 sfSlabLen =
    0x140000#64 by decide] at hsp
  have hEq : (Eq ((List.replicate sfSlabLen (0 : UInt8)).At 0x100000#64) ⋆
      bytes 0x140000#64 bs) (nvPlainArenaMem bs) := by
    unfold nvPlainArenaMem bytes; exact hsp ▸ rfl
  exact sep_mono (fun _ hr => ⟨List.replicate sfSlabLen 0, List.length_replicate, hr.symm⟩) hEq

/-- Concrete `lkSfPlainArenaSpec lkTcStateDestroyExtSpec (fun _ _ _ _ => False)` precondition
witness on `nvPlainArenaMem nvEmptyLksfBytes` (directly instantiating `lkEnvDestroyExtSpec` +
`lkTcStateInitExtSpec` + `lkTcStateDestroyExtSpec` via `lkSfCheckFileEmptyExt_decode_witness`!). -/
theorem nv_plain_arena_ext_pre :
    lkSfPlainArenaSpec lkTcStateDestroyExtSpec (fun _ _ _ _ => False)
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140000#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0#64, 0#64, ())
      (nvPlainArenaMem nvEmptyLksfBytes)
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  let slabPtr : BitVec 64 := 0x100000#64
  let filePtr : BitVec 64 := 0x140000#64
  let m0 := nvPlainArenaMem nvEmptyLksfBytes
  have hm0 : (bytes filePtr nvEmptyLksfBytes ⋆ region slabPtr sfSlabLen) m0 := by
    have h := nvPlainArenaMem_split (bs := nvEmptyLksfBytes) (by decide); fperm h
  have hAfterRun : ∀ (st : DecodeSt) (roots : Bag) (R : Mem 64 → Prop)
      (mR : Mem 64), (lkDecodeModel.inv slabPtr st roots ⋆ R) mR →
      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mR ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () _ => True) mR := by
    intro st roots R mR hmR
    obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hmR
    have hm1 : ∃ Rl, (cell64 (slabPtr + 1576#64) (BitVec.ofNat 64 w.rm.liveObjs) ⋆ Rl) mR := by
      have t : (w.mem ⋆ R) mR := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      unfold LkDecodeZoneData.mem lkRtMetaMem at t; exact ⟨_, by fperm t⟩
    obtain ⟨Rl, hml⟩ := hm1
    exact ⟨BitVec.ofNat 64 w.rm.liveObjs, Rl, hml, lkDecodeInv_rt_destroy hmR⟩
  dsimp only [lkSfPlainArenaSpec, lkSfCheckArenaNativeSpec, sfWriteOptU64, lkCps]
  rw [ite_eq_left rfl, ite_eq_right (by decide)]
  have hSp0 : region slabPtr sfSlabLen =
      (region slabPtr 1600 ⋆ region (slabPtr + 1600#64) (sfSlabLen - 1600)) :=
    (region_merge_eq (by decide) (by decide)).symm
  have hmInit : (lkRtSlot slabPtr ⋆
      (region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ bytes filePtr nvEmptyLksfBytes)) m0 := by
    rw [hSp0] at hm0; exact sep_mono (fun _ hr => region_to_lkRtSlot hr) (by fperm hm0)
  refine ⟨_, hmInit, fun m1 hm1 => ?_⟩
  have hSubLen : (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat = sfSlabLen - 1600 := by decide
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }
  refine ⟨[], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr nvEmptyLksfBytes,
    by rw [hSubLen]; fperm hm1, fun ok m2 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
  · refine ⟨[], AllocMap.empty, rm0, region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆
      bytes filePtr nvEmptyLksfBytes, ?_⟩
    rw [ite_eq_left rfl]; exact ⟨by rw [hSubLen] at hm2; fperm hm2, fun _ _ => trivial⟩
  · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    dsimp only [lkSfRunArenaDecodedSpec, lkCps]
    refine ⟨_, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal => ?_⟩
    rcases hmal with ⟨rfl, _, hm3⟩ |
      ⟨regs3, abCap, _, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
    · refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
        [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
           base := slabPtr + 1600#64, cap := (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat,
           live := AllocMap.empty }],
        AllocMap.empty, rm0, bytes filePtr nvEmptyLksfBytes, ?_⟩
      rw [ite_eq_left rfl]; exact ⟨by simp only [List.nil_append] at hm3; fperm hm3,
        fun _ _ => trivial⟩
    · rw [ite_eq_right habNe]
      have hge88' : 88 ≤ abCap := hge88
      have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
        (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
      obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
        region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
      refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1,
        region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
          (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆
          bytes filePtr nvEmptyLksfBytes,
        by unfold sfArenaBufMem FullWpDecode.sfModeVSpecMem at hm3Ab; unfold lkSfModeVSpecMem
           framecalc using hm3Ab,
        fun m4 hm4 => ?_⟩
      have habOffNe : ∀ k : Nat, 1 ≤ k → k ≤ 16 → ab + BitVec.ofNat 64 k ≠ 0#64 :=
        fun k hk1 hk2 hz => by
          have h := congrArg BitVec.toNat hz
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
      have habLive0 : lkDecodeModel.rawLive st0 ab 88 abCap :=
        ⟨AllocMap.insert_self _ _ _, habNe, hge88, hge16, hnwAb⟩
      let zeroMv := lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      have hFreeAb : ∀ (stX : DecodeSt) (rtsX : Bag) (mX : Mem 64),
          lkDecodeModel.rawLive stX ab 88 abCap →
          (lkDecodeModel.inv slabPtr stX rtsX ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv ⋆
           lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr nvEmptyLksfBytes) mX →
          lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mF =>
            ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mF ∧
              lkCps lkRtDestroySpec (slabPtr, ()) (fun () _ => True) mF) mX := by
        intro stX rtsX mX habX hmX
        have hreg := sep_mono (P' := region ab 88) (fun _ h => lkSfArenaBuf_to_region88 h)
          (by fperm hmX : ((cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv) ⋆
            (lkDecodeModel.inv slabPtr stX rtsX ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
             bytes filePtr nvEmptyLksfBytes)) mX)
        exact lkDecodeInv_mheap_free ⟨stX, rtsX, 88, abCap, bytes filePtr nvEmptyLksfBytes, habX,
          by fperm hreg, fun stF mF _ hmF => hAfterRun stF _ _ mF hmF⟩
      have hInv4 : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ bytes filePtr nvEmptyLksfBytes ⋆
          cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆ (zeroMv ⋆ lkDecodeModel.rawSlack ab 88 abCap))
          m4 := by
        have t' : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆
            (bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
             zeroMv ⋆ lkDecodeModel.rawSlack ab 88 abCap)) m4 :=
          sep_mono (fun _ h => lkDecodeInv_of_single_raw h)
            (by fperm hm4 : ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
              lkRtMetaMem slabPtr rm0) ⋆ (bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆
              cell64 (ab + 8#64) 0#64 ⋆ zeroMv ⋆ region (ab + 88#64) (abCap - 88))) m4)
        fperm t'
      refine ⟨by decide, by decide, habNe, habOffNe 8 (by decide) (by decide), nvEmptyLksfBytes,
        st0, bagEmpty, 0#64, 0#64, _, by decide, rfl, hInv4, fun rcE stE exE m5 hrcNe hpE hm5 => ?_,
        fun st5 ex5 declsPtr dPtrs tokD declsM m5 hp5 hdec5 hdLen _ _ hm5 => ?_⟩
      · dsimp only; rw [ite_eq_left hrcNe]
        exact hFreeAb stE (bagAdd exE bagEmpty) m5 (hpE.2 ab 88 abCap habLive0) (by fperm hm5)
      · dsimp only
        rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
          ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        have hEmptyDs : declsM = [] := by
          have he := (univDecodeFilePure_eq_sfDecodeFilePure nvEmptyLksfBytes).trans
            nvEmptyLksfBytes_decode
          rw [he] at hdec5; exact (Option.some.inj hdec5).symm
        subst hEmptyDs
        have hdNil := List.eq_nil_of_length_eq_zero hdLen; subst hdNil
        let rts5 := bagAdd ex5 (bagAdd (bagOfNzList []) bagEmpty)
        let R_ab := bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
          zeroMv ⋆ lkDecodeModel.rawSlack ab 88 abCap
        obtain ⟨hdp0, hm5'⟩ : declsPtr = 0#64 ∧ (lkDecodeModel.inv slabPtr st5 rts5 ⋆ R_ab) m5 := by
          obtain ⟨mA, mB, huA, hdA, hA, hB⟩ := sep_iff.mp (by fperm hm5 :
            (optRawArray64 lkDecodeModel st5 declsPtr [] tokD ⋆
              (lkDecodeModel.inv slabPtr st5 rts5 ⋆ bytes filePtr nvEmptyLksfBytes ⋆
               cell64 ab declsPtr ⋆ cell64 (ab + 8#64) 0#64 ⋆ zeroMv ⋆
               lkDecodeModel.rawSlack ab 88 abCap)) m5)
          dsimp only [optRawArray64] at hA
          simp only [List.length_nil, ↓reduceIte] at hA; rcases hA with ⟨rfl, hEmpA⟩
          have hmEq : mB = m5 := by
            have h1 := sep_iff.mpr ⟨mA, mB, huA, hdA, hEmpA, rfl⟩; rwa [emp_sep] at h1
          exact ⟨rfl, hmEq ▸ by dsimp only [R_ab]; fperm hB⟩
        subst hdp0
        have hab5 : lkDecodeModel.rawLive st5 ab 88 abCap := hp5.2 ab 88 abCap habLive0
        refine ⟨0#64, 0#64, _, by dsimp only [R_ab] at hm5'; fperm hm5',
          lkSfCheckFileEmptyExt_decode_witness (by decide) (R := R_ab) hm5'
            fun rc stC exC mC hpC hmC => ?_⟩
        dsimp only [lkCps, univFreeModeVSpecSpec]
        rw [ite_eq_right (not_or.mpr ⟨by decide, habOffNe 16 (by decide) (by decide)⟩)]
        refine ⟨stC, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [], none,
          bagAdd exC rts5, bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆
          cell64 (ab + 8#64) 0#64 ⋆ lkDecodeModel.rawSlack ab 88 abCap, by simp,
          by
            have hb : bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
                (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
                  (bagAdd (bagOfPins []) (bagAdd exC rts5))))))) = bagAdd exC rts5 := by
              simp [bagOfOpt, bagOfPins, bagAdd_empty_left]
            dsimp only [List.map, Option.elim]; rw [hb]; dsimp only [R_ab, zeroMv] at hmC
            unfold univPinArrayMem FullWpDecode.sfModeVSpecMem
            unfold lkSfModeVSpecMem at hmC; framecalc using hmC,
          fun stD exD mD hpD hmD => ?_⟩
        refine ⟨0#64, 0#64, _, by fperm hmD, ?_⟩
        refine ⟨by decide, by decide, stD, [], none, bagAdd exD (bagAdd exC rts5),
          bytes filePtr nvEmptyLksfBytes ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
          FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap, rfl,
          by
            have hEmp : optRawArray64 lkDecodeModel stD 0#64 [] none = emp := by
              funext x; apply propext; simp [optRawArray64]
            rw [hEmp, show bagOfNzList [] = bagEmpty from rfl, bagAdd_empty_left]
            framecalc using hmD,
          fun stE exE mE _ hstEq hmE => by
            rw [hstEq rfl] at hmE
            exact hFreeAb stD _ mE (hpD.2 ab 88 abCap (hpC.2 ab 88 abCap hab5)) (by
              dsimp only [zeroMv]; unfold FullWpDecode.sfModeVSpecMem at hmE
              unfold lkSfModeVSpecMem; fperm hmE)⟩

section PlainWitnesses
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
include deps api hL2Sub hL1Le hndRt

/-- **`[P1-2]` Direct Driver-Theorem Concrete Finite-`Mem 64` Non-Vacuity Witness (Plain):**
DIRECTLY instantiates **`lk_sf_check_arena_native_plain_driver_ext_wp`** on
`nvPlainArenaMem nvEmptyLksfBytes` (proving `lkSfPlainArenaSpec lkTcStateDestroyExtSpec` is
constructively satisfiable on real finite memory!). -/
theorem nv_plain_driver_ext_direct_concrete_mem (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) :
    let m0 := nvPlainArenaMem nvEmptyLksfBytes
    (bytes 0x140000#64 nvEmptyLksfBytes ⋆ region 0x100000#64 sfSlabLen) m0 ∧
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140000#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0#64, 0#64, ()) m0
      (fun (rc64, ()) _ => True ∧ (rc64 = 0#64 → SfBytesSoundB8 nvEmptyLksfBytes))
      (fun _ _ _ _ => False) := by
  have hm0 : (bytes 0x140000#64 nvEmptyLksfBytes ⋆ region 0x100000#64 sfSlabLen)
      (nvPlainArenaMem nvEmptyLksfBytes) := by
    have h := nvPlainArenaMem_split (bs := nvEmptyLksfBytes) (by decide); fperm h
  refine ⟨hm0, lk_sf_check_arena_native_plain_driver_ext_wp
    (CanonAxOk := fun _ => True) deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    (S_declIn := fun _ _ _ _ => False) (S_declOut := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h) (by decide)
    (F_init := emp) (by
      rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide, ite_eq_left rfl,
        sep_emp, sep_emp]
      exact hm0)
    (fun ds hd => by rw [nvEmptyLksfBytes_decode] at hd; cases hd; exact trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
    nv_plain_arena_ext_pre⟩

/-- **`[P1-2, P1-3]` Direct 19-Rule `CastB` Driver Concrete Finite-`Mem 64` Witness (Plain):**
DIRECTLY instantiates **`lk_sf_check_arena_native_plain_driver_ext_castB_wp`** on
`nvPlainArenaMem nvEmptyLksfBytes`! -/
theorem nv_plain_driver_ext_castB_direct_concrete_mem (hfl : minFloor ≤ maxB)
    (hsc : stepCost ≤ maxB) :
    let m0 := nvPlainArenaMem nvEmptyLksfBytes
    (bytes 0x140000#64 nvEmptyLksfBytes ⋆ region 0x100000#64 sfSlabLen) m0 ∧
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140000#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0#64, 0#64, ()) m0
      (fun (rc64, ()) _ => True ∧ (rc64 = 0#64 → SfBytesSoundCastB8 nvEmptyLksfBytes))
      (fun _ _ _ _ => False) := by
  have hm0 : (bytes 0x140000#64 nvEmptyLksfBytes ⋆ region 0x100000#64 sfSlabLen)
      (nvPlainArenaMem nvEmptyLksfBytes) := by
    have h := nvPlainArenaMem_split (bs := nvEmptyLksfBytes) (by decide); fperm h
  refine ⟨hm0, lk_sf_check_arena_native_plain_driver_ext_castB_wp
    (CanonAxOk := fun _ => True) deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    (S_declIn := fun _ _ _ _ => False) (S_declOut := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h) (by decide)
    (F_init := emp) (by
      rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide, ite_eq_left rfl,
        sep_emp, sep_emp]
      exact hm0)
    (fun ds hd d hmem => by rw [nvEmptyLksfBytes_decode] at hd; cases hd; cases hmem)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
    nv_plain_arena_ext_pre⟩

/-- **Exact `rc = 0#64` Non-Vacuity Witness on `def P0 : Sort 1 := Sort 0`:**
executes compiled `lk_sf_check_arena_native.body` in `sfCanonΓ` on
`nvPlainArenaMem FullWpPlain.sfStreamDefP0` returning **exact `rc = 0#64`**! -/
theorem nv_plain_arena_exact_rc0_defP0_concrete_mem
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB)
    (hAddrs : ∀ s ∈ ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop",
      "lk_sf_ad_is_def_eq", "lk_sf_ad_add_inductive"], ∃ p : BitVec 64,
        ro.codeAddr s = some p ∧ p ≠ 0#64) :
    let m0 := nvPlainArenaMem FullWpPlain.sfStreamDefP0
    (region 0x100000#64 sfSlabLen ⋆ bytes 0x140000#64 FullWpPlain.sfStreamDefP0) m0 ∧
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140000#64,
        BitVec.ofNat 64 FullWpPlain.sfStreamDefP0.length, 0#64, 0#64, ()) m0
      (fun rets _ => rets.1 = 0#64) (fun _ _ _ _ => False) := by
  have hm0 := nvPlainArenaMem_split (bs := FullWpPlain.sfStreamDefP0) (by decide)
  refine ⟨hm0, wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) (fun ⟨_, ⟨⟩⟩ _ ⟨h0, _, _⟩ => h0 (by decide) (by decide))
    (fun _ _ _ _ h => h) _ _
    (sfCanonΓ_check_arena_native_defP0 deps api hL2Sub modeV ro hL1Le hndRt hfl hsc hAddrs
      (slabPtr := 0x100000#64) (filePtr := 0x140000#64) (R := emp)
      (by decide) (by decide) (by rw [sep_emp]; exact hm0))⟩

end PlainWitnesses

/-! ## 3b. Conjunctive `SF-C1` DecodeBridge Embedding -/
/-- X-free pointwise conjunction of two `Spec`s. -/
@[expose] def specConj {as bs : List Ty} (S₁ S₂ : Spec as bs) : Spec as bs :=
  fun xs m Q _ =>
    ∃ Q₁ Q₂, S₁ xs m Q₁ (fun _ _ _ _ => False) ∧ S₂ xs m Q₂ (fun _ _ _ _ => False) ∧
      ∀ r m', Q₁ r m' → Q₂ r m' → Q r m'
theorem specConj_mono {as bs : List Ty} {S₁ S₂ : Spec as bs} : SpecMono (specConj S₁ S₂) :=
  fun _ _ _ _ _ _ ⟨Q₁, Q₂, h₁, h₂, hQ⟩ hi => ⟨Q₁, Q₂, h₁, h₂, fun r m' a b => hi r m' (hQ r m' a b)⟩
private def EnvConj (Γ : Env) : Prop :=
  ∀ f as bs xs m Q₁ Q₂ X₁ X₂, Γ f as bs xs m Q₁ X₁ → Γ f as bs xs m Q₂ X₂ →
    Γ f as bs xs m (fun r m' => Q₁ r m' ∧ Q₂ r m') (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m')
private def ProdPlainD (D : Ctx Cont (ContG (Unit × Unit))) : Prop :=
  ∀ q ∈ D, ∀ xs m, q.2.2 xs m ((), ()) → q.2.1 xs m
private def tupToProdG : {sig : List (List Ty)} → Tup Cont sig → Tup (ContG (Unit × Unit)) sig
  | [], () => ()
  | _ :: _, (j, js) => (fun xs m _ => j xs m, tupToProdG js)
private theorem tupToProdG_get : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    {ts : List Ty} → (i : Member ts sig) → (tupToProdG Js).get i = fun xs m _ => Js.get i xs m
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupToProdG_get js i
private theorem prodPlainD_zip_toProdG : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    ProdPlainD (Tup.zip Js (tupToProdG Js))
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun q hq =>
    (List.mem_cons.mp hq).elim (fun h _ _ hp => h ▸ hp) (prodPlainD_zip_toProdG js q)
private theorem prodPlainD_append {D₁ D₂ : Ctx Cont (ContG (Unit × Unit))}
    (h₁ : ProdPlainD D₁) (h₂ : ProdPlainD D₂) : ProdPlainD (D₁ ++ D₂) := fun q hq =>
  (List.mem_append.mp hq).elim (h₁ q) (h₂ q)
private theorem wp_of_wpGen_prod_plain_aux {Γ₁ Γ₂ Γ : Env}
    (hΓ : ∀ f as bs xs m Q₁ Q₂ X₁ X₂, Γ₁ f as bs xs m Q₁ X₁ → Γ₂ f as bs xs m Q₂ X₂ →
      Γ f as bs xs m (fun r m' => Q₁ r m' ∧ Q₂ r m')
        (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m')) :
    ∀ {rs : List Ty} {G : Ctx Val Val} {D : Ctx Cont (ContG (Unit × Unit))}
      {e₁ : Expr Val Cont rs} {e₂ : Expr Val (ContG (Unit × Unit)) rs},
      Wf G D e₁ e₂ → ∀ {Q : Post rs} {X : XPost}, DiagV G → ProdPlainD D → ∀ m,
        wpGen (ObsSem.plain.prod ObsSem.plain) ((WpEnvG.ofEnv Γ₁).Prod (WpEnvG.ofEnv Γ₂))
          (fun r m' _ => Q r m') (fun g cs ys m' _ => X g cs ys m') e₂ m ((), ()) →
        wp Γ Q X e₁ m := by
  intro rs G D e₁ e₂ hwf
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m h; cases hop with | mk code hargs =>
    simp only [wp, wpGen, Op.wp, ObsSem.prod, ObsSem.plain] at h ⊢; rw [trel_vals hG hargs]
    exact OpCode.wp_mono code _ (fun r hr => ih r r (hG.append r) hD m hr) h
  | roAddr _ _ _ | fnAddr _ _ _ | callInd _ _ _ _ | hlt =>
    intro _ _ _ _ _ h; simp only [wpGen, ObsSem.prod, ObsSem.plain] at h; exact h.1.elim
  | load _ ha _ ih =>
    intro Q X hG hD m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    rcases h with ⟨v, hld, hk⟩; rw [argRel_val hG ha]; exact ⟨v, hld, ih v v (hG.cons v) hD m hk⟩
  | store hv ha _ ih =>
    intro Q X hG hD m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    rw [argRel_val hG hv, argRel_val hG ha]; exact ⟨h.1, ih hG hD _ h.2⟩
  | call _ hargs _ ih =>
    intro Q X hG hD m h
    simp only [wp, wpGen, ObsSem.prod, ObsSem.plain, WpEnvG.Prod, SpecG.Prod,
      WpEnvG.ofEnv, Spec.toG] at h ⊢
    rcases h with ⟨P, E, ⟨P₁, P₂, E₁, E₂, h₁, h₂, hP, hE⟩, hk, hx⟩; rw [trel_vals hG hargs]
    exact ⟨fun r m' => P₁.toPlain r m' ∧ P₂.toPlain r m',
      fun g cs ys m' => E₁.toPlain g cs ys m' ∧ E₂.toPlain g cs ys m', hΓ _ _ _ _ _ _ _ _ _ h₁ h₂,
      fun r m' ⟨a, b⟩ => ih r r (hG.append r) hD m' (hk r m' ((), ()) (hP r m' () () a b)),
      fun g cs ys m' ⟨a, b⟩ => hx g cs ys m' ((), ()) (hE g cs ys m' () () a b)⟩
  | callTable _ hidx hargs _ ih =>
    intro Q X hG hD m h
    simp only [wp, wpGen, ObsSem.prod, ObsSem.plain, WpEnvG.Prod, SpecG.Prod,
      WpEnvG.ofEnv, Spec.toG] at h ⊢
    rcases h with ⟨f, hlu, P, E, ⟨P₁, P₂, E₁, E₂, h₁, h₂, hP, hE⟩, hk, hx⟩
    rw [argRel_val hG hidx, trel_vals hG hargs]
    exact ⟨f, hlu, fun r m' => P₁.toPlain r m' ∧ P₂.toPlain r m',
      fun g cs ys m' => E₁.toPlain g cs ys m' ∧ E₂.toPlain g cs ys m', hΓ _ _ _ _ _ _ _ _ _ h₁ h₂,
      fun r m' ⟨a, b⟩ => ih r r (hG.append r) hD m' (hk r m' ((), ()) (hP r m' () () a b)),
      fun g cs ys m' ⟨a, b⟩ => hx g cs ys m' ((), ()) (hE g cs ys m' () () a b)⟩
  | @stackalloc _ _ size _ ts _ body₂ _ k₂ _ _ ihb ihk =>
    intro Q X hG hD m ⟨hok, h⟩; refine ⟨hok, fun p bs hal hlen m_all hsep done₁ hdone₁ => ?_⟩
    have hdone₂ : ∀ res m_out (w : Unit × Unit),
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wpGen (ObsSem.plain.prod ObsSem.plain) ((WpEnvG.ofEnv Γ₁).Prod (WpEnvG.ofEnv Γ₂))
            (fun r m' _ => Q r m') (fun g cs ys m' _ => X g cs ys m') (k₂ res) m' w) →
        done₁ res m_out := fun res m_out ⟨(), ()⟩ ⟨m', hm', hkr⟩ =>
      hdone₁ res m_out ⟨m', hm', ihk res res (hG.append res) hD m' hkr⟩
    have hRelD : ProdPlainD [⟨ts, done₁, fun xs m _ => done₁ xs m⟩] := fun q hq _ _ h => by
      rcases List.mem_singleton.mp hq with rfl; exact h
    exact ihb p p done₁ (fun xs m _ => done₁ xs m)
      (Q := fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
      (X := fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
      (hG.cons (t := i64) p) hRelD m_all
      (h p bs hal hlen m_all hsep (fun xs m _ => done₁ xs m) hdone₂)
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    rw [argRel_val hG hc]; exact ⟨fun ht => iht hG hD m (h.1 ht), fun hf => ihe hG hD m (h.2 hf)⟩
  | jump hj hargs =>
    intro Q X hG hD m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    rw [trel_vals hG hargs]; exact hD _ hj _ m h
  | ret hvs | exit _ hargs =>
    intro Q X hG _ m h; simp only [wp, wpGen, ObsSem.prod, ObsSem.plain] at h ⊢
    first | rwa [trel_vals hG hvs] | rwa [trel_vals hG hargs]
  | group _ _ ihb ihk =>
    intro Q X hG hD m h Js₁ hcl1; simp only [wpGen] at h
    have hD' : ProdPlainD (Tup.zip Js₁ (tupToProdG Js₁) ++ _) :=
      prodPlainD_append (prodPlainD_zip_toProdG Js₁) hD
    refine ihk Js₁ (tupToProdG Js₁) hG hD' m (h (tupToProdG Js₁) ?_)
    rw [closedG_iff]; rw [closed_iff] at hcl1; intro ts i xs m' ⟨(), ()⟩ hw2; rw [tupToProdG_get]
    exact hcl1 i xs m' (ihb Js₁ (tupToProdG Js₁) i xs xs (hG.append xs) hD' m' hw2)
/-- Per-function conjunction theorem for `Func.wp` (`0` extra hypotheses, `<= std3`)! -/
theorem func_wp_conj_of_env {Γ₁ Γ₂ Γ : Env}
    (hΓ : ∀ f as bs xs m Q₁ Q₂ X₁ X₂, Γ₁ f as bs xs m Q₁ X₁ → Γ₂ f as bs xs m Q₂ X₂ →
      Γ f as bs xs m (fun r m' => Q₁ r m' ∧ Q₂ r m')
        (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m'))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {Q₁ Q₂ : Post rs} {X₁ X₂ : XPost}
    (h₁ : f.wp Γ₁ args m Q₁ X₁) (h₂ : f.wp Γ₂ args m Q₂ X₂) :
    f.wp Γ args m (fun r m' => Q₁ r m' ∧ Q₂ r m')
      (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m') :=
  wp_of_wpGen_prod_plain_aux hΓ (hf Val Val Cont (ContG (Unit × Unit)) args args) (diag_zip args)
    (fun _ h => nomatch h) m
    (Func.wpGen_conj_prod ObsSem.plain_mono ObsSem.plain_mono hf
      ((Func.wp_iff_wpGen hf).mp h₁) ((Func.wp_iff_wpGen hf).mp h₂))
private def foldWpEnv : List Fn → Env
  | [] => fun _ _ _ _ _ _ _ => False
  | f :: fs =>
    let Γ := foldWpEnv fs
    fun g a b xs m Q X =>
      if g = f.name then ∃ (ha : a = f.as) (hb : b = f.rs), f.body.wp Γ (ha ▸ xs) m (hb ▸ Q) X
      else Γ g a b xs m Q X
private theorem foldWpEnv_conj : ∀ (fns : List Fn), (∀ f ∈ fns, f.Wf) → EnvConj (foldWpEnv fns)
  | [], _ => fun _ _ _ _ _ _ _ _ _ h => False.elim h
  | f :: fs, hwf => by
    have hIH := foldWpEnv_conj fs fun g hg => hwf g (List.mem_cons_of_mem _ hg)
    intro g a b xs m Q₁ Q₂ X₁ X₂ h₁ h₂; dsimp only [foldWpEnv] at h₁ h₂ ⊢
    by_cases he : g = f.name
    · rw [ite_eq_left he] at h₁ h₂ ⊢
      rcases h₁ with ⟨rfl, rfl, h1⟩; rcases h₂ with ⟨_, _, h2⟩
      exact ⟨rfl, rfl, func_wp_conj_of_env hIH (hwf f (List.mem_cons_self ..)) h1 h2⟩
    · rw [ite_eq_right he] at h₁ h₂ ⊢; exact hIH g a b xs m Q₁ Q₂ X₁ X₂ h₁ h₂
private theorem foldWpEnv_of_not_mem : ∀ {fns : List Fn} {g : Sym} {a b : List Ty},
    g ∉ fns.map Fn.name → ∀ xs m Q X, foldWpEnv fns g a b xs m Q X → False
  | [], _, _, _, _, _, _, _, _, h => h
  | f :: fs, g, a, b, hnin, xs, m, Q, X, h => by
    have hne : g ≠ f.name := fun heq => hnin (by simp [heq])
    dsimp only [foldWpEnv] at h; rw [ite_eq_right hne] at h
    exact foldWpEnv_of_not_mem (fun hm => hnin (List.mem_cons_of_mem _ hm)) xs m Q X h
private theorem foldWpEnv_le_step {f : Fn} {fs : List Fn} (hnin : f.name ∉ fs.map Fn.name) :
    Env.le (foldWpEnv fs) (foldWpEnv (f :: fs)) := fun g _ _ xs m Q X h => by
  have hne : g ≠ f.name := fun heq => foldWpEnv_of_not_mem hnin xs m Q X (heq ▸ h)
  dsimp only [foldWpEnv]; rw [ite_eq_right hne]; exact h
private theorem foldWpEnv_le_append : ∀ (p q : List Fn), ((p ++ q).map Fn.name).Nodup →
    Env.le (foldWpEnv q) (foldWpEnv (p ++ q))
  | [], _, _ => fun _ _ _ _ _ _ _ h => h
  | _ :: xs, q, hnd =>
    let ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    fun g a b args m Q X h =>
      foldWpEnv_le_step hx g a b args m Q X (foldWpEnv_le_append xs q hxs g a b args m Q X h)
private theorem nodup_reverse_m {α : Type _} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨nodup_reverse_m (List.nodup_cons.mp h).2, by simp, ?_⟩
    intro a ha b hb heq; rcases List.mem_singleton.mp hb with rfl; subst heq
    exact (List.nodup_cons.mp h).1 (List.mem_reverse.mp ha)
private theorem foldWpEnv_mono : ∀ {fns : List Fn} {g a b xs m Q Q' X},
    (∀ r m', Q r m' → Q' r m') → foldWpEnv fns g a b xs m Q X → foldWpEnv fns g a b xs m Q' X
  | [], _, _, _, _, _, _, _, _, _, h => h
  | f :: _, g, _, _, _, m, _, _, _, hQ, h => by
    dsimp only [foldWpEnv] at h ⊢; by_cases he : g = f.name
    · rw [ite_eq_left he] at h ⊢; rcases h with ⟨rfl, rfl, hwp⟩
      exact ⟨rfl, rfl, wp_mono hQ (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right he] at h ⊢; exact foldWpEnv_mono hQ h
private theorem foldWpEnv_moduleOk_rev {Γ : Env} {M : LeanQbe.T.Module}
    (hOk : ModuleOk Γ M) (hExt : M.externs = []) :
    ModuleOk (foldWpEnv M.fns.reverse) M where
  nodup := hOk.nodup
  fnsOk := by
    intro pre f post hsp
    have ⟨hwf, hCk, _⟩ := hOk.fnsOk pre f post hsp
    refine ⟨hwf, hCk, fun xs m Q X h => ?_⟩
    have hndM : (M.fns.map Fn.name).Nodup := by
      have h0 := hOk.nodup; unfold LeanQbe.T.Module.namesNodup LeanQbe.T.Module.names at h0
      simpa [hExt, List.append_nil] using h0
    have hNdRev : (M.fns.reverse.map Fn.name).Nodup := by
      rw [List.map_reverse]; exact nodup_reverse_m hndM
    have hspRev : M.fns.reverse = post.reverse ++ f :: pre.reverse := by
      rw [hsp, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
    have hSub : ∀ (fns p q : List Fn), (fns.map Fn.name).Nodup → fns = p ++ f :: q →
        foldWpEnv fns f.name f.as f.rs xs m Q X → f.body.wp (foldWpEnv q) xs m Q X := by
      intro fns p; induction p generalizing fns with
      | nil =>
        intro q _ heq h0; subst heq; dsimp only [List.nil_append, foldWpEnv] at h0
        rw [ite_eq_left rfl] at h0; rcases h0 with ⟨_, _, hwp⟩; exact hwp
      | cons hd tl ih =>
        intro q hndF heq h0; subst heq; have ⟨hnin, hnd'⟩ := List.nodup_cons.mp hndF
        have hne : f.name ≠ hd.name := fun h1 =>
          hnin (by rw [← h1]; exact List.mem_map_of_mem (by simp))
        dsimp only [List.cons_append, foldWpEnv] at h0; rw [ite_eq_right hne] at h0
        exact ih (tl ++ f :: q) q hnd' rfl h0
    have hwpPost := hSub M.fns.reverse post.reverse pre.reverse hNdRev hspRev h
    have hle : Env.le (foldWpEnv pre.reverse) (foldWpEnv M.fns.reverse) := by
      have hEq2 : (post.reverse ++ [f]) ++ pre.reverse = M.fns.reverse := by
        simp [hspRev, List.append_assoc]
      rw [← hEq2]
      exact foldWpEnv_le_append (post.reverse ++ [f]) pre.reverse (hEq2 ▸ hNdRev)
    exact wp_conseq hle (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwpPost
private theorem moduleOk_into_foldWpEnv_rev {Γ : Env} {M : LeanQbe.T.Module}
    (hOk : ModuleOk Γ M) (hExt : M.externs = []) (hEx : M.exits = []) :
    ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X →
      foldWpEnv M.fns.reverse f.name f.as f.rs xs m Q X := by
  have hndM : (M.fns.map Fn.name).Nodup := by
    have h0 := hOk.nodup; unfold LeanQbe.T.Module.namesNodup LeanQbe.T.Module.names at h0
    simpa [hExt, List.append_nil] using h0
  have hAux : ∀ (rev post : List Fn), M.fns = rev.reverse ++ post →
      ∀ f ∈ rev, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X →
        foldWpEnv rev f.name f.as f.rs xs m Q X := by
    intro rev; induction rev with
    | nil => intro _ _ _ hf; cases hf
    | cons a tl ih =>
      intro post heq f hfRev xs m Q X hg
      have hspFns : M.fns = tl.reverse ++ a :: post := by
        simpa [List.reverse_cons, List.append_assoc] using heq
      have h1 : ((a :: tl).reverse.map Fn.name).Nodup :=
        (List.nodup_append.mp (by rw [← List.map_append, ← heq]; exact hndM)).1
      have hndRev : ((a :: tl).map Fn.name).Nodup := by
        simpa [List.map_reverse] using nodup_reverse_m h1
      have ⟨hninA, _⟩ := List.nodup_cons.mp hndRev
      rcases List.mem_cons.mp hfRev with heqF | hfTl
      · subst f
        have ⟨hwfA, hCk0, hfnA⟩ := hOk.fnsOk tl.reverse a post hspFns
        have hCk : a.callsOk (tl.reverse.map Fn.sig) [] := by
          simpa [hExt, hEx, List.append_nil] using hCk0
        have hAgree : ∀ g ca cb, (g, ca, cb) ∈ tl.reverse.map Fn.sig →
            ∀ ys m' P' E', Γ g ca cb ys m' P' E' → foldWpEnv tl g ca cb ys m' P' E' := by
          intro g ca cb hmem ys m' P' E' hcall
          obtain ⟨c, hcRev, hs⟩ := List.mem_map.mp hmem
          dsimp only [Fn.sig] at hs
          have h1 : c.name = g := congrArg Prod.fst hs
          have h2 : c.as = ca := congrArg (fun x => x.2.1) hs
          have h3 : c.rs = cb := congrArg (fun x => x.2.2) hs
          subst h1; subst h2; subst h3
          exact ih (a :: post) hspFns c (List.mem_reverse.mp hcRev) ys m' P' E' hcall
        dsimp only [foldWpEnv]; rw [ite_eq_left rfl]
        exact ⟨rfl, rfl, wp_env_agree_of_callsOk
          (hwfA Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
          hCk hAgree _ (hfnA xs m Q X hg)⟩
      · exact foldWpEnv_le_step hninA _ _ _ _ _ _ _ (ih (a :: post) hspFns f hfTl xs m Q X hg)
  intro f hfM xs m Q X hg
  exact hAux M.fns.reverse [] (by simp) f (List.mem_reverse.mpr hfM) xs m Q X hg

private theorem lkDecodeBridge_conj_aux :
    ModuleOk (foldWpEnv lkDecodeBridgeMod.fns.reverse) lkDecodeBridgeMod ∧
    EnvConj (foldWpEnv lkDecodeBridgeMod.fns.reverse) ∧
    (∀ f ∈ lkDecodeBridgeMod.fns, ∀ xs m Q X, lkDecodeBridgeEnv f.name f.as f.rs xs m Q X →
      foldWpEnv lkDecodeBridgeMod.fns.reverse f.name f.as f.rs xs m Q X) :=
  ⟨foldWpEnv_moduleOk_rev lkDecodeBridgeMod_moduleOk rfl,
   foldWpEnv_conj lkDecodeBridgeMod.fns.reverse fun g hg =>
     let ⟨pre, post, hsp⟩ := List.append_of_mem (List.mem_reverse.mp hg)
     (lkDecodeBridgeMod_moduleOk.fnsOk pre g post hsp).1,
   moduleOk_into_foldWpEnv_rev lkDecodeBridgeMod_moduleOk rfl rfl⟩

/-- **Conjunctive Layer-1 Embedding (`sfCanonΓL1_embeds_decodeBridge_conj`):**
embeds ANY pair of `lkDecodeBridgeEnv` derivations for ANY live `f ∈ lkDecodeBridgeMod.fns` into a
SINGLE conjoined derivation in `sfCanonΓL1 lkSfRtLiveMod ro`, with ZERO extra hypotheses! -/
theorem sfCanonΓL1_embeds_decodeBridge_conj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ lkDecodeBridgeMod.fns, sfIsLiveName f.name = true →
      ∀ xs m Q₁ Q₂ E₁ E₂ E',
        lkDecodeBridgeEnv f.name f.as f.rs xs m Q₁ E₁ →
        lkDecodeBridgeEnv f.name f.as f.rs xs m Q₂ E₂ →
        sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m
          (fun r m' => Q₁ r m' ∧ Q₂ r m') E' := fun f hfDb hLive xs m Q₁ Q₂ E₁ E₂ E' h1 h2 =>
  sfCanonΓL1_embeds_decodeBridge_of_moduleOk lkDecodeBridge_conj_aux.1 ro hnd f hfDb hLive xs m _ _
    E' (lkDecodeBridge_conj_aux.2.1 f.name f.as f.rs xs m Q₁ Q₂ E₁ E₂
      (lkDecodeBridge_conj_aux.2.2 f hfDb xs m Q₁ E₁ h1)
      (lkDecodeBridge_conj_aux.2.2 f hfDb xs m Q₂ E₂ h2))

private theorem lkDecodeBridgeExtraFns_len_m : lkDecodeBridgeExtraFns.length = 141 := by
  t_kernel_rfl
private theorem lkDecodeBridgeExtraSpecs_len_m : lkDecodeBridgeExtraSpecs.length = 141 := by
  t_kernel_rfl

private theorem sfCanonΓL1_has_db_extra_conj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(lkDecodeBridgeExtraFns_len_m.symm ▸ hk0) = f)
    (hlive : sfIsLiveName f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(lkDecodeBridgeExtraSpecs_len_m.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name (specConj S S) := by
  rintro xs m Q X ⟨Q₁, Q₂, h1, h2, hQ⟩
  have hSat := Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
    (List.mem_append_right _ (hspec ▸ List.getElem_mem (lkDecodeBridgeExtraSpecs_len_m.symm ▸ hk0)))
    rfl
  have hfDb : f ∈ lkDecodeBridgeMod.fns :=
    List.mem_append_right _ (hf ▸ List.getElem_mem (lkDecodeBridgeExtraFns_len_m.symm ▸ hk0))
  exact sfCanonΓL1_embeds_decodeBridge_of_moduleOk lkDecodeBridge_conj_aux.1 ro hnd f hfDb hlive
    xs m Q _ X (foldWpEnv_mono (fun r m' ⟨a, b⟩ => hQ r m' a b)
      (lkDecodeBridge_conj_aux.2.1 f.name f.as f.rs xs m Q₁ Q₂ _ _
        (lkDecodeBridge_conj_aux.2.2 f hfDb xs m Q₁ _ (hSat xs m Q₁ _ h1))
        (lkDecodeBridge_conj_aux.2.2 f hfDb xs m Q₂ _ (hSat xs m Q₂ _ h2))))

theorem sfCanonΓL1_has_decode_file_conj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file"
      (specConj (univDecodeFileSpec lkDecodeModel) (univDecodeFileSpec lkDecodeModel)) :=
  sfCanonΓL1_has_db_extra_conj ro hnd 136 (by decide) lk_sf_decode_file rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_decode_mode_v_blob_conj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
      (specConj (univDecodeModeVBlobSpec lkDecodeModel)
        (univDecodeModeVBlobSpec lkDecodeModel)) :=
  sfCanonΓL1_has_db_extra_conj ro hnd 140 (by decide) lk_sf_decode_mode_v_blob rfl
    (by t_kernel_rfl) rfl


/-! ## 3c. `[P1-1]` 2-Pass `NativeBin` Architecture (`sfNativeBinPlainΓ` & `sfCanonΓWithNb`) -/

/-- Lift ANY Layer-1 capability directly into Pass-1 `sfCanonΓplain` (`0` extra hypotheses!). -/
theorem sfCanonΓplain_of_L1 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {g : Sym} {a b : List Ty} {S : Spec a b}
    (hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has g S) :
    (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro).Has g S := by
  intro xs m Q X hs
  have h1 : sfCanonΓL1 L1Mod ro g a b xs m Q (fun _ _ _ _ => False) := by
    have h1x := hL1Le g a b xs m Q X (hL1 xs m Q X hs)
    have hxf : EnvXFree (sfCanonΓL1 L1Mod ro) := by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
    exact hxf g a b xs m Q X _ h1x
  have hDom1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
    unfold sfCanonΓL1; simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec)
      (fns := L1Mod.fns) envDomSub_bot
  have hg1 : g ∈ L1Mod.fns.map Fn.name := hDom1 g a b xs m Q _ h1
  have hnd := deps.hAllNodup
  have h1234 := (List.nodup_append.mp hnd).1
  have h123 := (List.nodup_append.mp h1234).1
  have h12 := (List.nodup_append.mp h123).1
  have hnin1b : g ∉ lkSfAccHookMod.fns.map Fn.name := fun hm =>
    (List.nodup_append.mp h12).2.2 g hg1 g hm rfl
  have hnin2P : g ∉ L2PlainMod.fns.map Fn.name := fun hm => by
    have hm2 : g ∈ L2Mod.fns.map Fn.name := (deps.hL2PlainNames.trans deps.hL2Names.symm) ▸ hm
    exact (List.nodup_append.mp h123).2.2 g (List.mem_append_left _ hg1) g hm2 rfl
  have hninSy : g ∉ ([lk_sf_sync_ctx_env] : List Fn).map Fn.name := fun hm => by
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
    have hmem3a : "lk_sf_sync_ctx_env" ∈ lkSfIndLayerMod.fns.map Fn.name := by decide
    exact (List.nodup_append.mp h1234).2.2 _ (List.mem_append_left _ (List.mem_append_left _ hg1))
      _ hmem3a rfl
  have hninMv : g ∉ lkSfModeVSrc_fns.map Fn.name := fun hm => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    have hmem3b : f.name ∈ lkSfAdLayerMod.fns.map Fn.name := by
      have hsub : List.Sublist lkSfModeVSrc_fns lkSfAdLayerMod.fns := by
        dsimp only [lkSfAdLayerMod, lkSfAdLayer_fns]
        exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
      exact List.mem_map_of_mem (hsub.subset hf)
    exact (List.nodup_append.mp hnd).2.2 _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg1))) _ hmem3b rfl
  unfold sfCanonΓplain sfCanonΓSyncPlain sfCanonΓ2Plain extendSemEnv sfCanonΓ1bPlain
  rw [foldFnEnv_eq_of_not_mem hninMv, foldFnEnv_eq_of_not_mem hninSy, ite_eq_right hnin2P,
    foldFnEnv_eq_of_not_mem hnin1b]
  exact h1

/-- **Pass-1 `NativeBin` Semantic Environment (`sfNativeBinPlainΓ`, `[P1-1]`):**
folds all `16` functions of `lkSfNativeBinMod` directly over Pass-1 `sfCanonΓplain` using
`SF-4a`'s parametric `lkSfNativeBinsCodeSpec ro bins` (matching `Lk4fSingleFile{NativeBin,
MultiBin}X64Emit` 1-to-1!). -/
@[expose] def sfNativeBinPlainΓ (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (bins : List VerifiedNativeBin) : Env :=
  foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
    (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) lkSfNativeBinMod.fns

/-- Combined Pass-2 Layer-1b `CodeSpecEnv` dispatching BOTH `lk_sf_mode_v_cb` (Pass-1 `Γplain`)
AND `lk_sf_native_bin_cb` (Pass-1 `Γnb`), definitionally identical (`rfl`) to
`Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec`! -/
@[expose] def sfModeVAndNbCodeSpec (Γplain Γnb : RoState → Env) (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    sfModeVCodeSpec Γplain ro p as bs xs m Q X ∨
    (ro.codeAddr "lk_sf_native_bin_cb" = some p ∧
     ∃ (has : [i64, i64, i64, i64] = as) (hbs : [i64] = bs),
       Γnb ro "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64] (has ▸ xs) m (hbs ▸ Q) X)

/-- Pass-2 Layer-1b environment parameterized by `Ψ1b := sfModeVAndNbCodeSpec Γplain Γnb` so
`lk_tc_accel_dispatch` dispatches BOTH `lk_sf_mode_v_cb` AND `lk_sf_native_bin_cb`! -/
@[expose] def sfCanonΓ1bWithNb (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : Env :=
  foldFnEnv ro (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
    (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro)
    (sfCanonΓL1 L1Mod ro) lkSfAccHookMod.fns

@[expose] def sfCanonΓ2WithNb (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : Env :=
  extendSemEnv (L2Mod.fns.map Fn.name) semL2 (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain bins ro)

@[expose] def sfCanonΓ3aPreWithNb (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec (sfCanonΓ2WithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
    lkSfIndHelperSrc_fns

@[expose] def sfCanonΓ3aWithNb (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : Env :=
  foldFnEnv ro
    (sfIndCodeSpec (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
    (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) sf3aPostFns

@[expose] def sfCanonΓ3bPreWithNb (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
    lkSfAdCbSrc_fns

/-- **Pass-2 Master 5-Stage Environment with `NativeBin` Dispatch (`sfCanonΓWithNb`, `[P1-1]`):**
Pass-2 L1 -> L1b (`sfModeVAndNbCodeSpec Γplain Γnb`) -> L2 -> L3a -> L3b! -/
@[expose] def sfCanonΓWithNb (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : Env :=
  foldFnEnv ro
    (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
    (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) sf3bPostFns

attribute [local irreducible] sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb

@[expose] def nbPreZero : List Fn :=
  [lk_sf_nb_ro_str_eq_slice, lk_sf_nb_find_seg_start, lk_sf_nb_ro_name_eq_dotted,
   lk_sf_nb_table_find]
@[expose] def nbPreAllocWork : List Fn :=
  nbPreZero ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger,
    lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type,
    lk_sf_nb_check_proof, lk_sf_nb_alloc_copy_buf]
@[expose] def nbPreRunBin : List Fn := nbPreAllocWork ++ [lk_sf_nb_alloc_zero_work]
@[expose] def nbPreCbGates : List Fn := nbPreRunBin ++ [lk_sf_nb_run_bin]
@[expose] def nbPreNativeBinCb : List Fn := nbPreCbGates ++ [lk_sf_nb_cb_gates]

/-- **`[P1-1]` Discharges `hwpNb` directly for `Lk4fSingleFile{NativeBin,MultiBin}X64Emit`:**
every `g ∈ lkSfNativeBinMod.fns` satisfies `g.Wf` and `Func.wpRoInd` in `sfNativeBinPlainΓ` under
`lkSfNativeBinsCodeSpec ro bins`! -/
theorem sfNativeBinPlainΓ_wpNb {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (ro : RoState) (bins : List VerifiedNativeBin)
    (hNbDisjL1 : ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name, nm ∉ L1Mod.fns.map Fn.name)
    (hNbDisjL2 : ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name, nm ∉ L2PlainMod.fns.map Fn.name) :
    ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
      ∀ xs m P E, sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins g.name g.as g.rs xs m P E →
        Func.wpRoInd ro (sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins)
          (lkSfNativeBinsCodeSpec ro bins) g.body xs m P E := by
  have hDomPlain : EnvDomSub (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro)
      (lkSfModeVSrc_fns.map Fn.name ++ (["lk_sf_sync_ctx_env"] ++
        (L2PlainMod.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)))) := by
    have h1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
      unfold sfCanonΓL1
      simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
    unfold sfCanonΓplain sfCanonΓSyncPlain sfCanonΓ2Plain sfCanonΓ1bPlain
    exact envDomSub_foldFn (envDomSub_foldFn (envDomSub_extendSem (envDomSub_foldFn h1)))
  have hDisj : ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name,
      nm ∉ lkSfModeVSrc_fns.map Fn.name ++ (["lk_sf_sync_ctx_env"] ++
        (L2PlainMod.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name))) := by
    intro nm hnm hm
    have hFixed : ∀ x ∈ lkSfNativeBinMod.fns.map Fn.name,
        x ∉ lkSfModeVSrc_fns.map Fn.name ∧ x ∉ (["lk_sf_sync_ctx_env"] : List Sym) ∧
        x ∉ lkSfAccHookMod.fns.map Fn.name := by decide
    obtain ⟨hmv, hsy, h1b⟩ := hFixed nm hnm
    rcases List.mem_append.mp hm with h1 | hm1
    · exact hmv h1
    · rcases List.mem_append.mp hm1 with h2 | hm2
      · exact hsy h2
      · rcases List.mem_append.mp hm2 with h3 | hm3
        · exact hNbDisjL2 nm hnm h3
        · rcases List.mem_append.mp hm3 with h4 | h5
          · exact h1b h4
          · exact hNbDisjL1 nm hnm h5
  have hxb : EnvXFree (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓplain; exact foldFnEnv_xFree _ _ _ _
  intro g hg
  refine ⟨lkSfNativeBin_fns_wf g hg, fun xs m P E hΓ => ?_⟩
  unfold sfNativeBinPlainΓ at hΓ ⊢
  exact foldFnEnv_wp hxb hDomPlain lkSfNativeBin_fns_nodup hDisj g hg xs m P E hΓ

/-- **`[P1-1]` Discharges `hnbExtAgree` directly for `Lk4fSingleFile{NativeBin,MultiBin}X64Emit`:**
on every external symbol `g ∉ lkSfNativeBinMod.fns.map Fn.name`, `sfNativeBinPlainΓ` agrees with
Pass-1 `sfCanonΓplain`! -/
theorem sfNativeBinPlainΓ_extAgree {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (ro : RoState) (bins : List VerifiedNativeBin) {g : Sym} {as bs : List Ty}
    (hnin : g ∉ lkSfNativeBinMod.fns.map Fn.name) :
    ∀ xs m Q X, sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins g as bs xs m Q X →
      sfCanonΓplain L1Mod L2PlainMod semL2Plain ro g as bs xs m Q X := by
  intro xs m Q X hΓ
  unfold sfNativeBinPlainΓ at hΓ; rw [foldFnEnv_eq_of_not_mem hnin] at hΓ
  have hxb : EnvXFree (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓplain; exact foldFnEnv_xFree _ _ _ _
  exact hxb g as bs xs m Q _ X hΓ

/-- Lift ANY Pass-1 `sfCanonΓplain` capability untouched into a prefix fold over `lkSfNativeBinMod`.
-/
theorem sfNativeBinPlainΓ_of_plain {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (ro : RoState) (bins : List VerifiedNativeBin) {pre : List Fn} {g : Sym} {a b : List Ty}
    {S : Spec a b} (hP : (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro).Has g S)
    (hnin : g ∉ pre.map Fn.name) :
    (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) pre).Has g S := by
  intro xs m Q X hs; rw [foldFnEnv_eq_of_not_mem hnin]
  have hxb : EnvXFree (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓplain; exact foldFnEnv_xFree _ _ _ _
  exact hxb g a b xs m Q X _ (hP xs m Q X hs)

private theorem foldFnEnv_mono_m {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΨ : ∀ p a b x m P E, Ψ₁ p a b x m P E → Ψ₂ p a b x m P E) :
    ∀ {fns : List Fn} {Γ₁ Γ₂ : Env}, Env.le Γ₁ Γ₂ →
      Env.le (foldFnEnv ro Ψ₁ Γ₁ fns) (foldFnEnv ro Ψ₂ Γ₂ fns)
  | [], _, _, hle => fun g a b xs m P _ h => hle g a b xs m P _ h
  | f :: fs, Γ₁, Γ₂, hle => by
    refine foldFnEnv_mono_m hΨ (fns := fs) fun g a b xs m P E h => ?_
    dsimp only [extendFnEnv] at h ⊢
    by_cases he : g = f.name
    · rw [ite_eq_left he] at h ⊢; rcases h with ⟨rfl, rfl, hwp⟩
      exact ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro) hle hΨ (fun _ _ hq => hq)
        (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right he] at h ⊢; exact hle g a b xs m P _ h

/-- **`[P1-1]` Pass-2 Monotonicity (`sfCanonΓ ... true ro ≤ sfCanonΓWithNb ... bins ro`):**
lifts EVERY Mode-V driver derivation from `sfCanonΓ ... true ro` directly into `sfCanonΓWithNb`
(whose Layer-1b dispatches BOTH `lk_sf_mode_v_cb` AND `lk_sf_native_bin_cb`)! -/
theorem sfCanonΓ_le_withNb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) (ro : RoState) :
    Env.le (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
  have h1b : Env.le (sfCanonΓ1b L1Mod L2PlainMod semL2Plain true ro)
      (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain bins ro) := by
    unfold sfCanonΓ1b sfCanonΓ1bWithNb sfCanonΨ1b
    exact foldFnEnv_mono_m (fun _ _ _ _ _ _ _ h => Or.inl h) (Env.le_refl _)
  have h2 : Env.le (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓ2WithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
    intro g a b xs m P E h
    unfold sfCanonΓ2 at h; unfold sfCanonΓ2WithNb; unfold extendSemEnv at h ⊢
    by_cases hm : g ∈ L2Mod.fns.map Fn.name
    · rw [ite_eq_left hm] at h ⊢; exact deps.hSemMono _ _ h1b g a b xs m P _ h
    · rw [ite_eq_right hm] at h ⊢; exact h1b g a b xs m P _ h
  have h3aPre : Env.le (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
    unfold sfCanonΓ3aPre sfCanonΓ3aPreWithNb
    exact foldFnEnv_mono_m (fun _ _ _ _ _ _ _ h => h) h2
  have h3a : Env.le (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
    unfold sfCanonΓ3a sfCanonΓ3aWithNb
    exact foldFnEnv_mono_m (fun _ _ _ _ _ _ _ ⟨f, hf, ha, hb, hca, hG⟩ =>
      ⟨f, hf, ha, hb, hca, h3aPre _ _ _ _ _ _ _ hG⟩) h3aPre
  have h3bPre : Env.le (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
    unfold sfCanonΓ3bPre sfCanonΓ3bPreWithNb
    exact foldFnEnv_mono_m (fun _ _ _ _ _ _ _ h => h) h3a
  unfold sfCanonΓ sfCanonΓWithNb
  refine foldFnEnv_mono_m ?_ h3bPre
  intro p a b x m P E h
  rcases h with ⟨f, hf, ha, hb, hca, hG⟩ | ⟨ha, hb, hca, hG⟩ | ⟨ha, hb, hca, hG⟩ | hMv
  · exact Or.inl ⟨f, hf, ha, hb, hca, h3bPre _ _ _ _ _ _ _ hG⟩
  · exact Or.inr (Or.inl ⟨ha, hb, hca, h3bPre _ _ _ _ _ _ _ hG⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hca, h3bPre _ _ _ _ _ _ _ hG⟩))
  · exact Or.inr (Or.inr (Or.inr hMv))

private theorem list_split_uniq_m {α : Type _} {f : α → Sym}
    {p₁ q₁ p₂ q₂ : List α} {x : α} (hnd : ((p₂ ++ x :: q₂).map f).Nodup)
    (heq : p₁ ++ x :: q₁ = p₂ ++ x :: q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hnd₂ : (p₂.map f ++ f x :: q₂.map f).Nodup := by simpa [List.map_append] using hnd
  have hnd₁ : (p₁.map f ++ f x :: q₁.map f).Nodup := by
    rw [← heq, List.map_append] at hnd; exact hnd
  have hp : p₁ = p₂ := Classical.byContradiction fun hne => by
    have hlen : p₁.length ≠ p₂.length := fun hl => by
      have ht := congrArg (List.take p₂.length) heq
      rw [← hl, List.take_left, hl, List.take_left] at ht; exact hne ht
    rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
    · have hg := congrArg (fun l => l[p₁.length]?) heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hlt] at hg
      exact (List.nodup_append.mp hnd₂).2.2 (f x)
        (List.mem_map_of_mem (List.mem_of_getElem? hg.symm)) (f x) List.mem_cons_self rfl
    · have hg := congrArg (fun l => l[p₂.length]?) heq
      rw [List.getElem?_append_left hgt, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero] at hg
      exact (List.nodup_append.mp hnd₁).2.2 (f x)
        (List.mem_map_of_mem (List.mem_of_getElem? hg)) (f x) List.mem_cons_self rfl
  subst hp; exact ⟨rfl, (List.cons.inj (List.append_cancel_left heq)).2⟩

private theorem sfAdLayerMod_checkCalls_m :
    Module.checkFnsCallsOk lkSfAdLayerMod.exits (lkSfAdLayerMod.externs.map Extern.sig) []
      lkSfAdLayerMod.fns = true := by t_kernel_rfl
private theorem sfAdLayerExt_disj_m :
    (lkSfAdLayerMod.externs.map Extern.name).all
      (fun nm => !(lkSfAdLayerMod.fns.map Fn.name).contains nm) = true := by t_kernel_rfl
private theorem sfAdCb_noCallInd_m : lkSfAdCbSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
private theorem sfSplit3a_m : lkSfIndLayerMod.fns = lkSfIndHelperSrc_fns ++ sf3aPostFns := by
  dsimp only [lkSfIndLayerMod, lkSfIndLayer_fns, sf3aPostFns]; simp only [List.append_assoc]
private theorem sfSplit3b_m : lkSfAdLayerMod.fns = lkSfAdCbSrc_fns ++ sf3bPostFns := by
  dsimp only [lkSfAdLayerMod, lkSfAdLayer_fns, sf3bPostFns]; simp only [List.append_assoc]

/-- **`[P1-1]` Complete 15-Field `Sf5StageCanonOk` Discharge for `sfCanonΓWithNb`:**
directly satisfies `LkSf5StageWpHypWithAddrs` in `Lk4fSingleFile{NativeBin,MultiBin}X64Emit` with
Pass-1 `Γplain := sfCanonΓplain`, Pass-1 `Γnb := sfNativeBinPlainΓ ... bins`, Pass-2
`Ψ1b := sfModeVAndNbCodeSpec Γplain Γnb`, and Pass-2 `Ψ3b := sfAdCodeSpec Γplain ΓWithNb`! -/
theorem sfCanonΓWithNb_ok {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (bins : List VerifiedNativeBin) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
    let Γnb := fun ro => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins
    let Γ := sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins
    Sf5StageCanonOk L1Mod L2PlainMod L2Mod Γplain Γ
      (sfCoreVmCodeSpec Γplain) (sfModeVAndNbCodeSpec Γplain Γnb)
      (sfIndCodeSpec Γ) (sfAdCodeSpec Γplain Γ) semL2Plain semL2 := by
  intro Γplain Γnb Γ
  have base := sf5StageCanonOk_of_deps deps true
  have h1234 := List.nodup_append.mp deps.hAllNodup
  have h123 := List.nodup_append.mp h1234.1
  have h12 := List.nodup_append.mp h123.1
  have h1_1b := List.nodup_append.mp h12.1
  have hnd1 := h1_1b.1; have hnd1b := h1_1b.2.1; have hnd2 := h12.2.1
  have hnd3a := h123.2.1; have hnd3b := h1234.2.1
  obtain ⟨hnd3aPre, hnd3aPost, hdisj3aPP⟩ :=
    List.nodup_append.mp (by simpa [sfSplit3a_m, List.map_append] using hnd3a)
  obtain ⟨hnd3bPre, hnd3bPost, hdisj3bPP⟩ :=
    List.nodup_append.mp (by simpa [sfSplit3b_m, List.map_append] using hnd3b)
  have hdisj1b : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ L1Mod.fns.map Fn.name :=
    fun nm h1 h2 => h1_1b.2.2 nm h2 nm h1 rfl
  have hdisj2 : ∀ nm ∈ L2Mod.fns.map Fn.name,
      nm ∉ lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name := fun nm h2 hm =>
    (List.mem_append.mp hm).elim (fun h => h12.2.2 nm (List.mem_append_right _ h) nm h2 rfl)
      (fun h => h12.2.2 nm (List.mem_append_left _ h) nm h2 rfl)
  have hdisj3a : ∀ nm ∈ lkSfIndLayerMod.fns.map Fn.name,
      nm ∉ L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name) := by
    intro nm h3 hm; rcases List.mem_append.mp hm with h2 | hm2
    · exact h123.2.2 nm (List.mem_append_right _ h2) nm h3 rfl
    · rcases List.mem_append.mp hm2 with h1b | h1
      · exact h123.2.2 nm (List.mem_append_left _ (List.mem_append_right _ h1b)) nm h3 rfl
      · exact h123.2.2 nm (List.mem_append_left _ (List.mem_append_left _ h1)) nm h3 rfl
  have hdisj3aPre : ∀ nm ∈ lkSfIndHelperSrc_fns.map Fn.name,
      nm ∉ L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name) :=
    fun nm h => hdisj3a nm (by rw [sfSplit3a_m, List.map_append]; exact List.mem_append_left _ h)
  have hdisj3aPost : ∀ nm ∈ sf3aPostFns.map Fn.name,
      nm ∉ lkSfIndHelperSrc_fns.map Fn.name ++
        (L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)) :=
    fun nm h hm => (List.mem_append.mp hm).elim (fun hp => hdisj3aPP nm hp nm h rfl)
      (fun hr =>
        hdisj3a nm (by rw [sfSplit3a_m, List.map_append]; exact List.mem_append_right _ h) hr)
  have hdisj3b : ∀ nm ∈ lkSfAdLayerMod.fns.map Fn.name,
      nm ∉ sf3aPostFns.map Fn.name ++ (lkSfIndHelperSrc_fns.map Fn.name ++
        (L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name))) := by
    intro nm h3 hm; rcases List.mem_append.mp hm with hp | hr1
    · have hm3a : nm ∈ lkSfIndLayerMod.fns.map Fn.name := by
        rw [sfSplit3a_m, List.map_append]; exact List.mem_append_right _ hp
      exact h1234.2.2 nm (List.mem_append_right _ hm3a) nm h3 rfl
    · rcases List.mem_append.mp hr1 with hh | hr2
      · have hm3a : nm ∈ lkSfIndLayerMod.fns.map Fn.name := by
          rw [sfSplit3a_m, List.map_append]; exact List.mem_append_left _ hh
        exact h1234.2.2 nm (List.mem_append_right _ hm3a) nm h3 rfl
      · rcases List.mem_append.mp hr2 with h2 | hr3
        · exact h1234.2.2 nm (List.mem_append_left _ (List.mem_append_right _ h2)) nm h3 rfl
        · rcases List.mem_append.mp hr3 with h1b | h1
          · exact h1234.2.2 nm (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ h1b))) nm h3 rfl
          · exact h1234.2.2 nm (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ h1))) nm h3 rfl
  have hdisj3bPre : ∀ nm ∈ lkSfAdCbSrc_fns.map Fn.name, _ :=
    fun nm h => hdisj3b nm (by rw [sfSplit3b_m, List.map_append]; exact List.mem_append_left _ h)
  have hdisj3bPost : ∀ nm ∈ sf3bPostFns.map Fn.name, _ := fun nm h hm =>
    (List.mem_append.mp hm).elim (fun hp => hdisj3bPP nm hp nm h rfl)
      (fun hr =>
        hdisj3b nm (by rw [sfSplit3b_m, List.map_append]; exact List.mem_append_right _ h) hr)
  have hDom1 : ∀ ro, EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := fun ro => by
    unfold sfCanonΓL1; simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec)
      (fns := L1Mod.fns) envDomSub_bot
  have hPass2Le : ∀ ro,
      Env.le (sfCanonΓL1 L1Mod ro) (Γ ro) ∧
      Env.le (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain bins ro) (Γ ro) ∧
      Env.le (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) (Γ ro) ∧
      Env.le (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) (Γ ro) ∧
      Env.le (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) (Γ ro) := by
    intro ro
    have d1b : EnvDomSub (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain bins ro)
        (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name) := by
      unfold sfCanonΓ1bWithNb; exact envDomSub_foldFn (hDom1 ro)
    have d2 : EnvDomSub (sfCanonΓ2WithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
        (L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)) := by
      unfold sfCanonΓ2WithNb; exact envDomSub_extendSem d1b
    have d3ap : EnvDomSub (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
        (lkSfIndHelperSrc_fns.map Fn.name ++ (L2Mod.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name))) := by
      unfold sfCanonΓ3aPreWithNb; exact envDomSub_foldFn d2
    have d3a : EnvDomSub (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
        (sf3aPostFns.map Fn.name ++ (lkSfIndHelperSrc_fns.map Fn.name ++ (L2Mod.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)))) := by
      unfold sfCanonΓ3aWithNb; exact envDomSub_foldFn d3ap
    have d3bp : EnvDomSub (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
        (lkSfAdCbSrc_fns.map Fn.name ++ (sf3aPostFns.map Fn.name ++
          (lkSfIndHelperSrc_fns.map Fn.name ++ (L2Mod.fns.map Fn.name ++
            (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name))))) := by
      unfold sfCanonΓ3bPreWithNb; exact envDomSub_foldFn d3a
    have e1 : Env.le (sfCanonΓL1 L1Mod ro)
        (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain bins ro) := by
      unfold sfCanonΓ1bWithNb
      exact foldFnEnv_le (by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _)
        (hDom1 ro) hnd1b hdisj1b
    have e2 : Env.le (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain bins ro)
        (sfCanonΓ2WithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
      unfold sfCanonΓ2WithNb
      exact extendSemEnv_le (by unfold sfCanonΓ1bWithNb; exact foldFnEnv_xFree _ _ _ _)
        d1b hdisj2
    have e3 : Env.le (sfCanonΓ2WithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
        (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
      unfold sfCanonΓ3aPreWithNb
      exact foldFnEnv_le (by unfold sfCanonΓ2WithNb; exact extendSemEnv_xFree _ _ _)
        d2 hnd3aPre hdisj3aPre
    have e4 : Env.le (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
        (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
      unfold sfCanonΓ3aWithNb
      exact foldFnEnv_le (by unfold sfCanonΓ3aPreWithNb; exact foldFnEnv_xFree _ _ _ _)
        d3ap hnd3aPost hdisj3aPost
    have e5 : Env.le (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
        (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
      unfold sfCanonΓ3bPreWithNb
      exact foldFnEnv_le (by unfold sfCanonΓ3aWithNb; exact foldFnEnv_xFree _ _ _ _)
        d3a hnd3bPre hdisj3bPre
    have e6 : Env.le
        (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) (Γ ro) := by
      dsimp only [Γ]; unfold sfCanonΓWithNb
      exact foldFnEnv_le (by unfold sfCanonΓ3bPreWithNb; exact foldFnEnv_xFree _ _ _ _)
        d3bp hnd3bPost hdisj3bPost
    have g3a : Env.le _ (Γ ro) := fun _ _ _ _ _ _ _ h => e6 _ _ _ _ _ _ _ (e5 _ _ _ _ _ _ _ h)
    have g3ap : Env.le _ (Γ ro) := fun _ _ _ _ _ _ _ h => g3a _ _ _ _ _ _ _ (e4 _ _ _ _ _ _ _ h)
    have g1b : Env.le _ (Γ ro) := fun _ _ _ _ _ _ _ h =>
      g3ap _ _ _ _ _ _ _ (e3 _ _ _ _ _ _ _ (e2 _ _ _ _ _ _ _ h))
    exact ⟨fun _ _ _ _ _ _ _ h => g1b _ _ _ _ _ _ _ (e1 _ _ _ _ _ _ _ h), g1b, g3ap, g3a, e6⟩
  refine
    { hnoexPlain := base.hnoexPlain
      hnoex := fun ro => by dsimp only [Γ]; unfold sfCanonΓWithNb; exact foldFnEnv_xFree _ _ _ _
      hL1Plain := base.hL1Plain
      hL1bPlain := base.hL1bPlain
      hL2PlainRef := base.hL2PlainRef
      hSyncPlain := base.hSyncPlain
      hModeV := base.hModeV
      hL1 := fun ro _ f hf => ⟨deps.hL1Wf f hf, fun xs m P E hΓ => by
        have hf1 := List.mem_map_of_mem (f := Fn.name) hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ hf1)))))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => hdisj3bPre f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ hf1))))
        have h3 : f.name ∉ sf3aPostFns.map Fn.name := fun hm => hdisj3aPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hf1)))
        have h4 : f.name ∉ lkSfIndHelperSrc_fns.map Fn.name := fun hm => hdisj3aPre f.name hm
          (List.mem_append_right _ (List.mem_append_right _ hf1))
        have h5 : f.name ∉ L2Mod.fns.map Fn.name :=
          fun hm => hdisj2 f.name hm (List.mem_append_right _ hf1)
        have h6 : f.name ∉ lkSfAccHookMod.fns.map Fn.name := fun hm => hdisj1b f.name hm hf1
        dsimp only [Γ] at hΓ; unfold sfCanonΓWithNb sfCanonΓ3bPreWithNb sfCanonΓ3aWithNb
          sfCanonΓ3aPreWithNb sfCanonΓ2WithNb sfCanonΓ1bWithNb sfCanonΓL1 extendSemEnv at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2, foldFnEnv_eq_of_not_mem h3,
          foldFnEnv_eq_of_not_mem h4, ite_eq_right h5, foldFnEnv_eq_of_not_mem h6] at hΓ
        have hwp := foldFnEnv_wp (fun _ _ _ _ _ _ _ _ h => False.elim h) envDomSub_bot
          hnd1 (fun _ _ h => nomatch h) f hf xs m P _ hΓ
        have hle1 : Env.le (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) L1Mod.fns)
            (Γ ro) := by have h := (hPass2Le ro).1; unfold sfCanonΓL1 at h; exact h
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hle1
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx) _ m hwp⟩
      hL1b := fun ro _ f hf => ⟨lkSfAccHook_fns_wf f hf, fun xs m P E hΓ => by
        have hf1b := List.mem_map_of_mem (f := Fn.name) hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_left _ hf1b)))))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => hdisj3bPre f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ hf1b))))
        have h3 : f.name ∉ sf3aPostFns.map Fn.name := fun hm => hdisj3aPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hf1b)))
        have h4 : f.name ∉ lkSfIndHelperSrc_fns.map Fn.name := fun hm => hdisj3aPre f.name hm
          (List.mem_append_right _ (List.mem_append_left _ hf1b))
        have h5 : f.name ∉ L2Mod.fns.map Fn.name :=
          fun hm => hdisj2 f.name hm (List.mem_append_left _ hf1b)
        dsimp only [Γ] at hΓ; unfold sfCanonΓWithNb sfCanonΓ3bPreWithNb sfCanonΓ3aWithNb
          sfCanonΓ3aPreWithNb sfCanonΓ2WithNb sfCanonΓ1bWithNb extendSemEnv at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2, foldFnEnv_eq_of_not_mem h3,
          foldFnEnv_eq_of_not_mem h4, ite_eq_right h5] at hΓ
        have hwp := foldFnEnv_wp (by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _)
          (hDom1 ro) hnd1b hdisj1b f hf xs m P _ hΓ
        have hle1b := (hPass2Le ro).2.1; unfold sfCanonΓ1bWithNb at hle1b
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hle1b
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx) _ m hwp⟩
      hL2Ref := fun ro _ f hf xs m P E hΓ => by
        have hf2 := List.mem_map_of_mem (f := Fn.name) hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ hf2))))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => hdisj3bPre f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hf2)))
        have h3 : f.name ∉ sf3aPostFns.map Fn.name := fun hm => hdisj3aPost f.name hm
          (List.mem_append_right _ (List.mem_append_left _ hf2))
        have h4 : f.name ∉ lkSfIndHelperSrc_fns.map Fn.name := fun hm => hdisj3aPre f.name hm
          (List.mem_append_left _ hf2)
        dsimp only [Γ] at hΓ; unfold sfCanonΓWithNb sfCanonΓ3bPreWithNb sfCanonΓ3aWithNb
          sfCanonΓ3aPreWithNb sfCanonΓ2WithNb extendSemEnv at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2, foldFnEnv_eq_of_not_mem h3,
          foldFnEnv_eq_of_not_mem h4, ite_eq_left hf2] at hΓ
        have hxfG : EnvXFree (Γ ro) := by
          dsimp only [Γ]; unfold sfCanonΓWithNb; exact foldFnEnv_xFree _ _ _ _
        exact deps.hSemXMono (Γ ro) (envXFree_to_xMono hxfG) f.name f.as f.rs xs m P _ E
          (fun _ _ _ _ hx => False.elim hx)
          (deps.hSemMono _ _ (hPass2Le ro).2.1 f.name f.as f.rs xs m P _ hΓ)
      hL3aPre := fun ro _ f hf => ⟨lkSfIndHelperSrc_fns_wf f hf, fun xs m P E hΓ => by
        have hf3ap := List.mem_map_of_mem (f := Fn.name) hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hf3ap)))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => hdisj3bPre f.name hm
          (List.mem_append_right _ (List.mem_append_left _ hf3ap))
        have h3 : f.name ∉ sf3aPostFns.map Fn.name := fun hm => hdisj3aPost f.name hm
          (List.mem_append_left _ hf3ap)
        dsimp only [Γ] at hΓ; unfold sfCanonΓWithNb sfCanonΓ3bPreWithNb sfCanonΓ3aWithNb
          sfCanonΓ3aPreWithNb at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2,
          foldFnEnv_eq_of_not_mem h3] at hΓ
        have hwp := foldFnEnv_wp (by unfold sfCanonΓ2WithNb; exact extendSemEnv_xFree _ _ _)
          (by unfold sfCanonΓ2WithNb sfCanonΓ1bWithNb
              exact envDomSub_extendSem (envDomSub_foldFn (hDom1 ro)))
          hnd3aPre hdisj3aPre f hf xs m P _ hΓ
        have hle3ap := (hPass2Le ro).2.2.1; unfold sfCanonΓ3aPreWithNb at hle3ap
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hle3ap
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx) _ m hwp⟩
      hL3aPost := fun ro _ f hf => ⟨lkSfIndLayer_fns_wf f (by
          change f ∈ lkSfIndLayerMod.fns; rw [sfSplit3a_m]; exact List.mem_append_right _ hf),
        fun xs m P E hΓ => by
        have hf3a := List.mem_map_of_mem (f := Fn.name) hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_left _ hf3a))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => hdisj3bPre f.name hm
          (List.mem_append_left _ hf3a)
        dsimp only [Γ] at hΓ; unfold sfCanonΓWithNb sfCanonΓ3bPreWithNb sfCanonΓ3aWithNb at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2] at hΓ
        have hwp := foldFnEnv_wp (by unfold sfCanonΓ3aPreWithNb; exact foldFnEnv_xFree _ _ _ _)
          (by unfold sfCanonΓ3aPreWithNb sfCanonΓ2WithNb sfCanonΓ1bWithNb
              exact envDomSub_foldFn (envDomSub_extendSem (envDomSub_foldFn (hDom1 ro))))
          hnd3aPost hdisj3aPost f hf xs m P _ hΓ
        have hle3a := (hPass2Le ro).2.2.2.1; unfold sfCanonΓ3aWithNb at hle3a
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hle3a
          (fun _ _ _ _ _ _ _ ⟨cb, hcb, ha, hb, hca, hG⟩ =>
            ⟨cb, hcb, ha, hb, hca, (hPass2Le ro).2.2.1 _ _ _ _ _ _ _ hG⟩)
          (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx) _ m hwp⟩
      hL3bPre := fun ro _ f hf => ⟨lkSfAdCbSrc_fns_wf f hf, fun xs m P E hΓ => by
        have hf3bp := List.mem_map_of_mem (f := Fn.name) hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm =>
          hdisj3bPost f.name hm (List.mem_append_left _ hf3bp)
        dsimp only [Γ] at hΓ; unfold sfCanonΓWithNb sfCanonΓ3bPreWithNb at hΓ
        rw [foldFnEnv_eq_of_not_mem h1] at hΓ
        have hwp := foldFnEnv_wp (by unfold sfCanonΓ3aWithNb; exact foldFnEnv_xFree _ _ _ _)
          (by unfold sfCanonΓ3aWithNb sfCanonΓ3aPreWithNb sfCanonΓ2WithNb sfCanonΓ1bWithNb
              exact envDomSub_foldFn (envDomSub_foldFn
                (envDomSub_extendSem (envDomSub_foldFn (hDom1 ro)))))
          hnd3bPre hdisj3bPre f hf xs m P _ hΓ
        have hle3bp := (hPass2Le ro).2.2.2.2; unfold sfCanonΓ3bPreWithNb at hle3bp
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hle3bp
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx) _ m hwp⟩
      hL3bPost := fun ro _ f hf => ⟨lkSfAdLayer_fns_wf f (by
          change f ∈ lkSfAdLayerMod.fns; rw [sfSplit3b_m]; exact List.mem_append_right _ hf),
        fun xs m P E hΓ => by
        dsimp only [Γ] at hΓ; unfold sfCanonΓWithNb at hΓ
        have hwp := foldFnEnv_wp (by unfold sfCanonΓ3bPreWithNb; exact foldFnEnv_xFree _ _ _ _)
          (by unfold sfCanonΓ3bPreWithNb sfCanonΓ3aWithNb sfCanonΓ3aPreWithNb
                sfCanonΓ2WithNb sfCanonΓ1bWithNb
              exact envDomSub_foldFn (envDomSub_foldFn (envDomSub_foldFn
                (envDomSub_extendSem (envDomSub_foldFn (hDom1 ro))))))
          hnd3bPost hdisj3bPost f hf xs m P E hΓ
        have hLeB := (hPass2Le ro).2.2.2.2
        have hleG : Env.le (foldFnEnv ro (sfAdCodeSpec Γplain
              (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
            (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) sf3bPostFns)
            (Γ ro) := by dsimp only [Γ]; unfold sfCanonΓWithNb; exact Env.le_refl _
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hleG
          (fun _ _ _ _ _ _ _ h => by
            rcases h with ⟨cb, hcb, ha, hb, hca, hG⟩ | ⟨ha, hb, hca, hG⟩ | ⟨ha, hb, hca, hG⟩ | hMv
            · exact Or.inl ⟨cb, hcb, ha, hb, hca, hLeB _ _ _ _ _ _ _ hG⟩
            · exact Or.inr (Or.inl ⟨ha, hb, hca, hLeB _ _ _ _ _ _ _ hG⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hca, hLeB _ _ _ _ _ _ _ hG⟩))
            · exact Or.inr (Or.inr (Or.inr hMv)))
          (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
      hbody := fun {fn as body} hmem ro _ xs m Q hwp => by
        let f : Fn := ⟨fn, as, [i64], body⟩
        have hwfF : f.Wf := lkSfAdLayer_fns_wf f hmem
        obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
        have hcalls : f.callsOk (pre.map Fn.sig ++ lkSfAdLayerMod.externs.map Extern.sig) [] := by
          have hEx : lkSfAdLayerMod.exits = [] := rfl; rw [← hEx]
          simpa using Module.checkFnsCallsOk_ok lkSfAdLayerMod.exits
            (lkSfAdLayerMod.externs.map Extern.sig) [] lkSfAdLayerMod.fns pre f post
            sfAdLayerMod_checkCalls_m hsp
        have hndSp : (pre.map Fn.name ++ f.name :: post.map Fn.name).Nodup := by
          simpa [hsp, List.map_append] using hnd3b
        have hnotPost : f.name ∉ post.map Fn.name :=
          (List.nodup_cons.mp (List.nodup_append.mp hndSp).2.1).1
        have hPreNotFPost : ∀ g ∈ pre.map Fn.name, g ∉ f.name :: post.map Fn.name := fun g hg hm =>
          (List.nodup_append.mp hndSp).2.2 g hg g hm rfl
        have hExtNotAd : ∀ g ∈ lkSfAdLayerMod.externs.map Extern.name,
            g ∉ lkSfAdLayerMod.fns.map Fn.name := fun g hg hm => by
          have h1 := List.all_eq_true.mp sfAdLayerExt_disj_m g hg
          rw [List.contains_iff_mem.mpr hm] at h1; cases h1
        have hsp2 : lkSfAdCbSrc_fns ++ sf3bPostFns = pre ++ f :: post := sfSplit3b_m.symm.trans hsp
        by_cases hfPre : f ∈ lkSfAdCbSrc_fns
        · have hnoInd : fnNoCallInd f = true := List.all_eq_true.mp sfAdCb_noCallInd_m f hfPre
          obtain ⟨pre1, post1, hsp1⟩ := List.append_of_mem hfPre
          have hEq1 : pre1 ++ f :: (post1 ++ sf3bPostFns) = pre ++ f :: post := by
            simpa [hsp1, List.append_assoc] using hsp2
          obtain ⟨hpreEq, hpostEq⟩ := list_split_uniq_m (f := Fn.name)
            (by simpa [List.map_append] using hndSp) hEq1
          subst hpreEq
          have hnotPost1 : f.name ∉ post1.map Fn.name := fun hm =>
            hnotPost (by rw [← hpostEq, List.map_append]; exact List.mem_append_left _ hm)
          have hnot3bPost : f.name ∉ sf3bPostFns.map Fn.name := fun hm =>
            hdisj3bPost f.name hm (List.mem_append_left _ (List.mem_map_of_mem hfPre))
          have hx3a : EnvXFree
              (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
            unfold sfCanonΓ3aWithNb; exact foldFnEnv_xFree _ _ _ _
          have hAgree : ∀ g a b,
              (g, a, b) ∈ pre1.map Fn.sig ++ lkSfAdLayerMod.externs.map Extern.sig →
              ∀ x m' P' E', Γ ro g a b x m' P' E' →
                foldFnEnv ro sfBotCodeSpec
                  (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
                  pre1 g a b x m' P' E' := by
            intro g a b hcal x m' P' E' hG
            have hnotAfter : g ∉ (f :: post1).map Fn.name ∧ g ∉ sf3bPostFns.map Fn.name := by
              rcases List.mem_append.mp hcal with hpr | hex
              · obtain ⟨fn0, hfn0, hsig⟩ := List.mem_map.mp hpr
                have hgn : g = fn0.name := (Prod.mk.inj hsig).1.symm; subst hgn
                have hnin := hPreNotFPost fn0.name (List.mem_map_of_mem hfn0)
                rw [← hpostEq, List.map_append] at hnin
                exact ⟨fun hm => hnin ((List.mem_cons.mp hm).elim (fun h => h ▸ List.mem_cons_self)
                    (fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h))),
                  fun hm => hnin (List.mem_cons_of_mem _ (List.mem_append_right _ hm))⟩
              · obtain ⟨ex0, hex0, hsig⟩ := List.mem_map.mp hex
                have hgn : g = ex0.name := (Prod.mk.inj hsig).1.symm; subst hgn
                have hnin := hExtNotAd ex0.name (List.mem_map_of_mem hex0)
                rw [sfSplit3b_m, List.map_append, hsp1, List.map_append] at hnin
                exact ⟨fun hm => hnin (List.mem_append_left _ (List.mem_append_right _ hm)),
                  fun hm => hnin (List.mem_append_right _ hm)⟩
            dsimp only [Γ] at hG; unfold sfCanonΓWithNb sfCanonΓ3bPreWithNb at hG
            rw [foldFnEnv_eq_of_not_mem hnotAfter.2, hsp1, foldFnEnv_append ro sfBotCodeSpec hx3a,
              foldFnEnv_eq_of_not_mem hnotAfter.1] at hG
            exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ hG
          have hwpPre := func_wpRoInd_callsOk_conseq (fn := f) (Ψ₂ := sfBotCodeSpec) hwfF hcalls
            hAgree (fun hf => by rw [hnoInd] at hf; cases hf) hwp
          dsimp only [Γ]; unfold sfCanonΓWithNb sfCanonΓ3bPreWithNb
          rw [foldFnEnv_eq_of_not_mem hnot3bPost, hsp1]
          exact foldFnEnv_intro_split hx3a hnotPost1 hwpPre
        · have hfPost : f ∈ sf3bPostFns :=
            (List.mem_append.mp (sfSplit3b_m ▸ hmem)).resolve_left hfPre
          obtain ⟨pre2, post2, hsp2'⟩ := List.append_of_mem hfPost
          have hEq2 : (lkSfAdCbSrc_fns ++ pre2) ++ f :: post2 = pre ++ f :: post := by
            simpa [hsp2', List.append_assoc] using hsp2
          obtain ⟨hpreEq, hpostEq⟩ := list_split_uniq_m (f := Fn.name)
            (by simpa [List.map_append] using hndSp) hEq2
          subst hpreEq; subst hpostEq
          have hx3bp : EnvXFree
              (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) := by
            unfold sfCanonΓ3bPreWithNb; exact foldFnEnv_xFree _ _ _ _
          have hAgreeΓ : ∀ g a b,
              (g, a, b) ∈ (lkSfAdCbSrc_fns ++ pre2).map Fn.sig ++
                lkSfAdLayerMod.externs.map Extern.sig →
              ∀ x m' P' E', Γ ro g a b x m' P' E' →
                foldFnEnv ro (sfAdCodeSpec Γplain
                  (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
                  (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
                  pre2 g a b x m' P' E' := by
            intro g a b hcal x m' P' E' hG
            have hnotAfter : g ∉ (f :: post2).map Fn.name := by
              rcases List.mem_append.mp hcal with hpr | hex
              · obtain ⟨fn0, hfn0, hsig⟩ := List.mem_map.mp hpr
                have hgn : g = fn0.name := (Prod.mk.inj hsig).1.symm; subst hgn
                exact hPreNotFPost fn0.name (List.mem_map_of_mem hfn0)
              · obtain ⟨ex0, hex0, hsig⟩ := List.mem_map.mp hex
                have hgn : g = ex0.name := (Prod.mk.inj hsig).1.symm; subst hgn
                have hnin := hExtNotAd ex0.name (List.mem_map_of_mem hex0)
                rw [sfSplit3b_m, hsp2', List.map_append, List.map_append] at hnin
                exact fun hm => hnin (List.mem_append_right _ (List.mem_append_right _ hm))
            dsimp only [Γ] at hG; unfold sfCanonΓWithNb at hG
            rw [hsp2', foldFnEnv_append ro _ hx3bp, foldFnEnv_eq_of_not_mem hnotAfter] at hG
            exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ hG
          have hDrop : ∀ sym a0 b0 x m0 P0 E0, sym ∉ sf3bPostFns.map Fn.name →
              Γ ro sym a0 b0 x m0 P0 E0 →
              sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro sym a0 b0
                x m0 P0 E0 := by
            intro sym a0 b0 x m0 P0 E0 hnot hG; dsimp only [Γ] at hG; unfold sfCanonΓWithNb at hG
            rw [foldFnEnv_eq_of_not_mem hnot] at hG; exact hx3bp sym a0 b0 x m0 P0 _ E0 hG
          have hNotAI : "lk_sf_ad_add_inductive" ∉ sf3bPostFns.map Fn.name := by decide
          have hNotCV : "lk_sf_corevm_exec_cb" ∉ sf3bPostFns.map Fn.name := by decide
          have hAgreeΨ : ∀ p a b x m' P' E', sfAdCodeSpec Γplain Γ ro p a b x m' P' E' →
              sfAdCodeSpec Γplain (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins)
                ro p a b x m' P' E' := fun _ _ _ _ _ _ _ h => by
            rcases h with ⟨cb, hcb, ha, hb, hca, hG⟩ | ⟨ha, hb, hca, hG⟩ | ⟨ha, hb, hca, hG⟩ | hMv
            · exact Or.inl ⟨cb, hcb, ha, hb, hca, hDrop _ _ _ _ _ _ _
                (fun hm =>
                  hdisj3bPost cb.name hm (List.mem_append_left _ (List.mem_map_of_mem hcb))) hG⟩
            · exact Or.inr (Or.inl ⟨ha, hb, hca, hDrop _ _ _ _ _ _ _ hNotAI hG⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hca, hDrop _ _ _ _ _ _ _ hNotCV hG⟩))
            · exact Or.inr (Or.inr (Or.inr hMv))
          have hwpPre := func_wpRoInd_callsOk_conseq (fn := f) hwfF hcalls hAgreeΓ
            (fun _ => hAgreeΨ) hwp
          dsimp only [Γ]; unfold sfCanonΓWithNb; rw [hsp2']
          exact foldFnEnv_intro_split hx3bp hnotPost hwpPre }

/-- Pure semantic `SF-4a` composition (`[P2-2]`): combines `lk_sf_native_bin_cb_sound_bounded8` +
`lk_sf_native_bin_whnf_conservative_bounded8` for any registered `bin ∈ bins` (`0` extra hypotheses
beyond `std3`!). -/
theorem sfNativeBin_cb_whnf_conservative_bounded8
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {bins : List VerifiedNativeBin}
    {lkenv : LkEnv} {bud : VBudget} {env : Spec.VEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    {bin : VerifiedNativeBin} (hbin : bin ∈ bins)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap))
    (hrc_exec : ∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem)
    (hhWf : ∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) :
    ∃ (hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem ∧
      LkDefEqRel lkenv (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h) (C.lkUInt64 rc) ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8)
        (budWithQbe3Rules bud (fun df => df = nativeBinWhnfRule C bin b0 b1 workCap h' rc))
        (env.addDefEqs (fun df => df = nativeBinWhnfRule C bin b0 b1 workCap h' rc))
        0 (fun _ => 0) [] t (.const stdFalseName [])) := by
  obtain ⟨hwpSem, h', hrcEq, _, _, hdefLk, hValid⟩ :=
    lk_sf_native_bin_cb_sound_bounded8 hwf hpin hfaith hbin hgate hrc_exec hhWf
  have ⟨_, _, hCons⟩ := lk_sf_native_bin_whnf_conservative_bounded8 hwf hValid hFalse
  exact ⟨hwpSem, h', hrcEq, hdefLk, hCons⟩

/-- Concrete valid 77-byte `LKMV` Mode-V blob (`1` name/level/expr, `1` `quotInfo` pin entry). -/
@[expose] def nvValidLkmvBlob : List UInt8 :=
  [ 77, 0, 0, 0, 0, 0, 0, 0, 0x4C, 0x4B, 0x4D, 0x56
  , 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0
  , 0, 0, 3, 0, 0, 0, 0
  , 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
  , 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
  , 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ]

theorem nvValidLkmvBlob_decode :
    ∃ mvM : UnivModeVBlob, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM :=
  ⟨{ rslWpName := none, evalWpName := none, resOkHead := none, prodMkHead := none,
     csWithinHead := none, csHead := none,
     pins := [{ name := .anonymous,
                expected := .quotInfo ⟨⟨.anonymous, [], .sort .zero⟩, .type⟩, pinKind := 5 }] },
   rfl⟩

/-- Concrete finite `Mem 64` for Mode-V: slab at `0x100000`, `outHits` at `0x140000`, `bs` + `mvBs`.
-/
@[expose] def nvModeVArenaMem (bs mvBs : List UInt8) : Mem 64 :=
  (List.replicate sfSlabLen 0 ++ List.replicate 8 0 ++ bs ++ mvBs).At 0x100000#64

theorem nvModeVArenaMem_split {bs mvBs : List UInt8}
    (hfit : sfSlabLen + 8 + bs.length + mvBs.length ≤ 2 ^ 64) :
    (region 0x100000#64 sfSlabLen ⋆ cell64 0x140000#64 0#64 ⋆
      bytes 0x140008#64 bs ⋆ bytes (0x140008#64 + BitVec.ofNat 64 bs.length) mvBs)
      (nvModeVArenaMem bs mvBs) := by
  have h1 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8) ++ List.replicate 8 0 ++ bs)
    mvBs 0x100000#64 (by simp only [List.length_append, List.length_replicate]; omega)
  have h2 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8) ++ List.replicate 8 0)
    bs 0x100000#64 (by simp only [List.length_append, List.length_replicate]; omega)
  have h3 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8)) (List.replicate 8 0)
    0x100000#64 (by simp only [List.length_replicate]; omega)
  simp only [List.length_append, List.length_replicate] at h1 h2 h3
  have ha1 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 sfSlabLen = 0x140000#64 := by decide
  have ha2 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 (sfSlabLen + 8) = 0x140008#64 := by decide
  have ha3 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 (sfSlabLen + 8 + bs.length) =
      0x140008#64 + BitVec.ofNat 64 bs.length := by rw [BitVec.ofNat_add, ← BitVec.add_assoc, ha2]
  rw [ha1] at h3; rw [ha2] at h2; rw [ha3] at h1
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At 0x140000#64) = cell64 0x140000#64 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At 0x140000#64) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At 0x140000#64)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have h0 : (((Eq ((List.replicate sfSlabLen (0 : UInt8)).At 0x100000#64) ⋆
      cell64 0x140000#64 0#64) ⋆ bytes 0x140008#64 bs) ⋆
      bytes (0x140008#64 + BitVec.ofNat 64 bs.length) mvBs) (nvModeVArenaMem bs mvBs) := by
    unfold nvModeVArenaMem bytes; rw [← hCell0, ← h3, ← h2, ← h1]
  fperm (sep_mono (P' := region 0x100000#64 sfSlabLen)
    (fun _ hr => ⟨List.replicate sfSlabLen 0, List.length_replicate, hr.symm⟩)
    (by fperm h0 : (Eq ((List.replicate sfSlabLen (0 : UInt8)).At 0x100000#64) ⋆
      (cell64 0x140000#64 0#64 ⋆ bytes 0x140008#64 bs ⋆
        bytes (0x140008#64 + BitVec.ofNat 64 bs.length) mvBs)) (nvModeVArenaMem bs mvBs)))


end

/-! ## 4. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkDecodeInv_rt_destroy
#assert_std3 lkSfArenaBuf_to_region88
#assert_std3 sfWriteOptU64_preserves_frame
#assert_std3 lkSfRunArenaDecodedSpec_mono_p
#assert_std3 sfDriverStreamPolicyOk
#assert_std3 sfDriverNativePostCastB
#assert_std3 SfStreamSoundB8
#assert_std3 SfBytesSoundB8
#assert_std3 lkSfCheckDeclsHooksSpec_sound_bounded_ext
#assert_std3 lkSfCheckFileFromEmptySpec_sound_bounded_ext
#assert_std3 lkSfPlainArenaSpec
#assert_std3 lk_sf_check_arena_native_plain_driver_wp
#assert_std3 lk_sf_check_arena_native_plain_driver_ext_wp
#assert_std3 lk_sf_check_arena_native_plain_driver_castB_wp
#assert_std3 lk_sf_check_arena_native_plain_driver_ext_castB_wp
#assert_std3 lk_sf_check_arena_native_plain_hbody_bridge
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB_bridge
#assert_std3 nvPlainArenaMem
#assert_std3 nvPlainArenaMem_split
#assert_std3 nv_plain_arena_ext_pre
#assert_std3 nv_plain_driver_ext_direct_concrete_mem
#assert_std3 nv_plain_driver_ext_castB_direct_concrete_mem
#assert_std3 nv_plain_arena_exact_rc0_defP0_concrete_mem
#assert_std3 specConj
#assert_std3 specConj_mono
#assert_std3 func_wp_conj_of_env
#assert_std3 sfCanonΓL1_embeds_decodeBridge_conj
#assert_std3 sfCanonΓL1_has_decode_file_conj
#assert_std3 sfCanonΓL1_has_decode_mode_v_blob_conj
#assert_std3 sfCanonΓplain_of_L1
#assert_std3 sfNativeBinPlainΓ
#assert_std3 sfModeVAndNbCodeSpec
#assert_std3 sfCanonΓ1bWithNb
#assert_std3 sfCanonΓ2WithNb
#assert_std3 sfCanonΓ3aPreWithNb
#assert_std3 sfCanonΓ3aWithNb
#assert_std3 sfCanonΓ3bPreWithNb
#assert_std3 sfCanonΓWithNb
#assert_std3 nbPreZero
#assert_std3 nbPreAllocWork
#assert_std3 nbPreRunBin
#assert_std3 nbPreCbGates
#assert_std3 nbPreNativeBinCb
#assert_std3 sfNativeBinPlainΓ_wpNb
#assert_std3 sfNativeBinPlainΓ_extAgree
#assert_std3 sfNativeBinPlainΓ_of_plain
#assert_std3 sfCanonΓ_le_withNb
#assert_std3 sfCanonΓWithNb_ok
#assert_std3 sfNativeBin_cb_whnf_conservative_bounded8
#assert_std3 nvValidLkmvBlob
#assert_std3 nvValidLkmvBlob_decode
#assert_std3 nvModeVArenaMem
#assert_std3 nvModeVArenaMem_split

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
