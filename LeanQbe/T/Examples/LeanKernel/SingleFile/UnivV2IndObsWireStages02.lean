/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Walk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Header and Stage 2 (`SingleFile/UnivV2IndObsWireStages02`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Header (`v2ObsWire_header_walk_decl`):**
   lifts `V2IndObsWireEntryInv` → `V2IndObsWireSt0` via `v2Obs_header_walk_decl` + read-only/frame
   env-slot preservation (`v2ObsEnvSlotsMatch`).
2. **Stage 2 (`v2ObsWire_stage2_check_flags_and_elim`):**
   lifts `V2IndObsWireSt1` → `v2Stage2CheckOk ∧ (lkIt.hasLargeElim = false → lkIt.isK = false) ∧
   V2IndObsWireSt2` via `v2Obs_stage2_full_of_mr171` + `lkV2IndCheckFlagsSpec` (`0` env/lctx/TC
   mutations!). (Stage 1 `v2ObsWire_stage1_check_type` lives in `UnivV2IndObsWireStage1`.)
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsWireStages02 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStages02

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgLevel (lkListMemAt)
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage1Walk UnivV2IndObsStage12 UnivV2IndObsStage3Walk
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargeTop UnivV2IndObsDischargePass5Base
open UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Header Walk (`V2IndObsWireEntryInv → V2IndObsWireSt0`) -/

private def ws02_hdrEnv (Γc : Env) (rt pool envRaw : BitVec 64) (lkenv : LkEnv) : Env :=
  fun f as bs xs m Q X =>
    if h : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32] then
      let st : BitVec 64 := (h.2.1 ▸ xs).1
      (∃ (stRaw pfx : BitVec 64) (H1 : LkHeapMap) (ext1 : AllocMap)
        (ed1 : LkDecodeEnvData) (td1 : LkDecodeTcStateData) (Re Rt Rc : Mem 64 → Prop),
        (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 192#64) pfx ⋆
         cell64 (st + 4912#64) stRaw ⋆ Rc) m ∧
        LkLiveHeapInv rt H1 m ∧ sfSafeEnvInv (H1, ext1) envRaw ed1 ∧
        sfSafeTcInv (H1, ext1) stRaw envRaw td1 ∧
        (ed1.mem (H1, ext1) envRaw ⋆ Re) m ∧
        (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ Rt) m ∧
        v2ObsEnvSlotsMatch H1 ed1 lkenv ∧ v2ObsEnvMetaMatch ed1 lkenv ∧
        LiveNameIn H1 pfx lkKernelFreshName ∧
        (∀ tdPfxNm, LiveNameIn H1 td1.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)) ∧
      Γc f as bs xs m Q X
    else Γc f as bs xs m Q X

private theorem ws02_hdrEnv_sub (Γc : Env) (rt pool envRaw : BitVec 64) (lkenv : LkEnv) :
    v2EnvSub (ws02_hdrEnv Γc rt pool envRaw lkenv) Γc := by
  intro f as bs xs m Q X h
  dsimp only [ws02_hdrEnv] at h
  by_cases hf : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
  · rw [dite_eq_left hf] at h; exact h.2
  · rw [dite_eq_right hf] at h; exact h

private theorem ws02_hdrEnv_callees {Γc : Env} {rt pool envRaw : BitVec 64} {lkenv : LkEnv}
    (hCal : V2IndObsHeaderCallees Γc) :
    V2IndObsHeaderCallees (ws02_hdrEnv Γc rt pool envRaw lkenv) := by
  obtain ⟨hMono, hConj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hCal
  have hNe : ∀ {f : Sym} {as bs : List Ty} {S : Spec as bs},
      f ≠ "lk_v2_ind_check_type" → Γc.Has f S →
      (ws02_hdrEnv Γc rt pool envRaw lkenv).Has f S := by
    intro f as bs S hne hH xs m Q X hS
    dsimp only [ws02_hdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact hH xs m Q X hS
  refine ⟨?_, ?_,
    hNe (by decide) h1, hNe (by decide) h2, hNe (by decide) h3, hNe (by decide) h4,
    hNe (by decide) h5, hNe (by decide) h6, hNe (by decide) h7, hNe (by decide) h8,
    hNe (by decide) h9, hNe (by decide) h10, hNe (by decide) h11, hNe (by decide) h12,
    hNe (by decide) h13, hNe (by decide) h14, hNe (by decide) h15⟩
  · intro f as bs xs m P Q X hPQ h
    dsimp only [ws02_hdrEnv] at h ⊢
    by_cases hf : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
    · rw [dite_eq_left hf] at h ⊢; exact ⟨h.1, hMono f as bs xs m P Q X hPQ h.2⟩
    · rw [dite_eq_right hf] at h ⊢; exact hMono f as bs xs m P Q X hPQ h
  · intro f as bs xs m P Q X hP hQ
    dsimp only [ws02_hdrEnv] at hP hQ ⊢
    by_cases hf : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
    · rw [dite_eq_left hf] at hP hQ ⊢; exact ⟨hP.1, hConj hP.2 hQ.2⟩
    · rw [dite_eq_right hf] at hP hQ ⊢; exact hConj hP hQ

private theorem ws02_v2AdStage2_mono {G1 G2 : Env}
    (hG : ∀ f as bs xs m0 Q0 X0, f ≠ "lk_v2_ind_check_type" →
      G1 f as bs xs m0 Q0 X0 → G2 f as bs xs m0 Q0 X0)
    {st rt env outErr : BitVec 64} {Q : Post [i32]} {rc0 : BitVec 32} {m0 : Mem 64}
    (h : v2AdStage2 G1 st rt env outErr Q rc0 m0) :
    v2AdStage2 G2 st rt env outErr Q rc0 m0 := by
  have hFinM : ∀ rcF mF, v2AdFin G1 st rt env outErr Q rcF mF →
      v2AdFin G2 st rt env outErr Q rcF mF := fun rcF mF h1 => by
    unfold v2AdFin at h1 ⊢
    by_cases h0 : rcF = 0#32
    · rw [ite_eq_left h0] at h1 ⊢
      obtain ⟨p1, F1, hm1, nadd, F2, hm2, Q0, hQ0, hk0⟩ := h1
      refine ⟨p1, F1, hm1, nadd, F2, hm2, Q0,
        hG "lk_env_update_clean_induct_block" _ _ _ _ _ _ (by decide) hQ0,
        fun r mU hq => ?_⟩
      obtain ⟨Q1, hQ1, hk1⟩ := hk0 r mU hq
      exact ⟨Q1, hG "lk_v2_ind_destroy" _ _ _ _ _ _ (by decide) hQ1, hk1⟩
    · rw [ite_eq_right h0] at h1 ⊢
      obtain ⟨Q0, hQ0, hk0⟩ := h1
      exact ⟨Q0, hG "lk_v2_ind_destroy" _ _ _ _ _ _ (by decide) hQ0, hk0⟩
  have hS6M : ∀ rc6 m6, v2AdStage6 G1 st rt env outErr Q rc6 m6 →
      v2AdStage6 G2 st rt env outErr Q rc6 m6 := fun rc6 m6 h1 => by
    unfold v2AdStage6 at h1 ⊢
    by_cases h0 : rc6 = 0#32
    · rw [ite_eq_left h0] at h1 ⊢
      obtain ⟨Q0, hQ0, hk0⟩ := h1
      exact ⟨Q0, hG "lk_v2_ind_check_rec" _ _ _ _ _ _ (by decide) hQ0,
        fun r m' hq => hFinM r.1 m' (hk0 r m' hq)⟩
    · rw [ite_eq_right h0] at h1 ⊢; exact hFinM rc6 m6 h1
  have hS5M : ∀ rc5 m5, v2AdStage5 G1 st rt env outErr Q rc5 m5 →
      v2AdStage5 G2 st rt env outErr Q rc5 m5 := fun rc5 m5 h1 => by
    unfold v2AdStage5 at h1 ⊢
    by_cases h0 : rc5 = 0#32
    · rw [ite_eq_left h0] at h1 ⊢
      obtain ⟨Q0, hQ0, hk0⟩ := h1
      exact ⟨Q0, hG "lk_v2_ind_declare_rec" _ _ _ _ _ _ (by decide) hQ0,
        fun r m' hq => hS6M r.1 m' (hk0 r m' hq)⟩
    · rw [ite_eq_right h0] at h1 ⊢; exact hS6M rc5 m5 h1
  have hS4M : ∀ rc4 m4, v2AdStage4 G1 st rt env outErr Q rc4 m4 →
      v2AdStage4 G2 st rt env outErr Q rc4 m4 := fun rc4 m4 h1 => by
    unfold v2AdStage4 at h1 ⊢
    by_cases h0 : rc4 = 0#32
    · rw [ite_eq_left h0] at h1 ⊢
      obtain ⟨Q0, hQ0, hk0⟩ := h1
      exact ⟨Q0, hG "lk_v2_ind_declare_ind_ctors" _ _ _ _ _ _ (by decide) hQ0,
        fun r m' hq => hS5M r.1 m' (hk0 r m' hq)⟩
    · rw [ite_eq_right h0] at h1 ⊢; exact hS5M rc4 m4 h1
  have hS3M : ∀ rc3 m3, v2AdStage3 G1 st rt env outErr Q rc3 m3 →
      v2AdStage3 G2 st rt env outErr Q rc3 m3 := fun rc3 m3 h1 => by
    unfold v2AdStage3 at h1 ⊢
    by_cases h0 : rc3 = 0#32
    · rw [ite_eq_left h0] at h1 ⊢
      obtain ⟨Q0, hQ0, hk0⟩ := h1
      exact ⟨Q0, hG "lk_v2_ind_check_ctors" _ _ _ _ _ _ (by decide) hQ0,
        fun r m' hq => hS4M r.1 m' (hk0 r m' hq)⟩
    · rw [ite_eq_right h0] at h1 ⊢; exact hS4M rc3 m3 h1
  unfold v2AdStage2 at h ⊢
  by_cases h0 : rc0 = 0#32
  · rw [ite_eq_left h0] at h ⊢
    obtain ⟨Q0, hQ0, hk0⟩ := h
    exact ⟨Q0, hG "lk_v2_ind_check_flags_and_elim" _ _ _ _ _ _ (by decide) hQ0,
      fun r m' hq => hS3M r.1 m' (hk0 r m' hq)⟩
  · rw [ite_eq_right h0] at h ⊢; exact hS3M rc0 m0 h

private theorem ws02_v2AdAddInd_mono {G1 G2 : Env} (hSub : v2EnvSub G1 G2)
    {xs m Q X} (h : v2AdAddInductiveSpec G1 xs m Q X) :
    v2AdAddInductiveSpec G2 xs m Q X := by
  have hC1 : ∀ {f as b xs' m' k1 k2}, (∀ r mx, k1 r mx → k2 r mx) →
      v2Call1 G1 f as b xs' k1 m' → v2Call1 G2 f as b xs' k2 m' :=
    fun hk ⟨Q0, hQ0, hk0⟩ => ⟨Q0, hSub _ _ _ _ _ _ _ hQ0, fun r mx hq => hk r.1 mx (hk0 r mx hq)⟩
  have hC0 : ∀ {f as xs' m' k1 k2}, (∀ mx, k1 mx → k2 mx) →
      v2Call0 G1 f as xs' k1 m' → v2Call0 G2 f as xs' k2 m' :=
    fun hk ⟨Q0, hQ0, hk0⟩ => ⟨Q0, hSub _ _ _ _ _ _ _ hQ0, fun _ mx hq => hk mx (hk0 () mx hq)⟩
  have hR64 : ∀ {a m' k1 k2}, (∀ v mx, k1 v mx → k2 v mx) →
      v2Rd64 a k1 m' → v2Rd64 a k2 m' := fun hk ⟨v, F, hm, h1⟩ => ⟨v, F, hm, hk v _ h1⟩
  have hW64 : ∀ {a v m' k1 k2}, (∀ mx, k1 mx → k2 mx) →
      v2Wr64 a v k1 m' → v2Wr64 a v k2 m' :=
    fun hk ⟨old, F, hm, h1⟩ => ⟨old, F, hm, fun mx hmx => hk mx (h1 mx hmx)⟩
  have hW32 : ∀ {a v m' k1 k2}, (∀ mx, k1 mx → k2 mx) →
      v2Wr32 a v k1 m' → v2Wr32 a v k2 m' :=
    fun hk ⟨old, F, hm, h1⟩ => ⟨old, F, hm, fun mx hmx => hk mx (h1 mx hmx)⟩
  have hIte : ∀ {P0 : Prop} [Decidable P0] {A B C : Prop},
      (B → C) → (if P0 then A else B) → (if P0 then A else C) := by
    intro P0 _ A B C hBC h0
    by_cases hp : P0
    · rw [ite_eq_left hp] at h0 ⊢; exact h0
    · rw [ite_eq_right hp] at h0 ⊢; exact hBC h0
  rcases xs with ⟨tcCtx, rt, pool, env, decl, outErr, ⟨⟩⟩
  unfold v2AdAddInductiveSpec at h ⊢; dsimp only at h ⊢
  refine hIte (fun h => ?_) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hC1 (fun _ _ h => hIte (fun h => ?_) h) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hC1 (fun _ _ h => hIte (fun h => ?_) h) h) h
  refine hC1 (fun _ _ h => hC1 (fun _ _ h => hIte (fun h => ?_) h) h) h
  refine hC1 (fun _ _ h => hC1 (fun _ _ h => hC1 (fun _ _ h => hIte (fun h => ?_) h) h) h) h
  refine hR64 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  unfold v2AdInitFields at h ⊢
  refine hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hR64 (fun _ _ h => hW64 (fun _ h =>
    hR64 (fun _ _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h =>
    hC1 (fun _ _ h => hW64 (fun _ h => hC1 (fun _ _ h => hW64 (fun _ h => hW64 (fun _ h =>
    hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h =>
    hW64 (fun _ h => hW32 (fun _ h => hW32 (fun _ h => hW32 (fun _ h => hW32 (fun _ h =>
    hW32 (fun _ h => hW32 (fun _ h => hW32 (fun _ h => hW32 (fun _ h => ?_) h) h) h) h) h) h)
    h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h
  unfold v2AdInitTail at h ⊢
  refine hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h =>
    hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hR64 (fun _ _ h => hW64 (fun _ h =>
    hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW32 (fun _ h => hW32 (fun _ h =>
    hC0 (fun _ h => hC1 (fun _ _ h => ?_) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h
  split
  · rename_i hc; rw [ite_eq_left hc] at h; exact hC0 (fun _ h => hC0 (fun _ h => h) h) h
  · rename_i hc; rw [ite_eq_right hc] at h; unfold v2AdPipeline at h ⊢
    exact hC1 (fun _ _ h2 => ws02_v2AdStage2_mono (fun f as bs xs' m0 Q0 X0 _ => hSub f as bs xs'
      m0 Q0 X0) h2) h

private theorem ws02_call1_conj_lift {Γc Γc' : Env} {f : Sym} {as : List Ty} {b : Ty}
    {xs : Tup Val as} {m : Mem 64} {k1 k2 k3 : Val b → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (h1 : v2Call1 Γc f as b xs k1 m) (h2 : v2Call1 Γc f as b xs k2 m)
    (hEq : ∀ m0 Q0 X0, Γc f as [b] xs m0 Q0 X0 → Γc' f as [b] xs m0 Q0 X0)
    (hK : ∀ r m', k1 r m' → k2 r m' → k3 r m') :
    v2Call1 Γc' f as b xs k3 m := by
  obtain ⟨Q, hQ, hk⟩ := v2Obs_call1_conj hConj h1 h2
  exact ⟨Q, hEq m Q (fun _ _ _ _ => False) hQ, fun r m' hq =>
    let ⟨h1', h2'⟩ := hk r m' hq; hK r.1 m' h1' h2'⟩

private theorem ws02_ro_call1_lift {Γc Γc' : Env} {f : Sym} {as : List Ty} {b : Ty}
    {xs : Tup Val as} {m : Mem 64} {k1 k2 : Val b → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (h1 : v2Call1 Γc f as b xs k1 m)
    (hRo : v2Call1 Γc f as b xs (fun _ m' => m' = m) m)
    (hEq : ∀ m0 Q0 X0, Γc f as [b] xs m0 Q0 X0 → Γc' f as [b] xs m0 Q0 X0)
    (hK : ∀ r, k1 r m → k2 r m) :
    v2Call1 Γc' f as b xs k2 m :=
  ws02_call1_conj_lift hConj h1 hRo hEq fun r _m' h1' h2' => h2' ▸ hK r (h2' ▸ h1')

private theorem ws02_sep_of_subMem {P : Mem 64 → Prop} {m mP : Mem 64}
    (hP : P mP) (hSub : ∀ (p : BitVec 64) (b : UInt8), mP[p]? = some b → m[p]? = some b) :
    (P ⋆ (fun _ => True)) m := by
  let mR : Mem 64 := m.filter (fun p _ => !(p ∈ mP))
  refine sep_iff.mpr ⟨mP, mR, ?_, ?_, hP, trivial⟩
  · apply ExtHashMap.ext_getElem?; intro p
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases hp : mP[p]? with
    | some b =>
      have hmemP : p ∈ mP := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      have hmrNone : mR[p]? = none := by
        refine ExtHashMap.getElem?_eq_none ?_
        intro hmemR; dsimp only [mR] at hmemR
        rw [ExtHashMap.mem_filter] at hmemR; simp [hmemP] at hmemR
      rw [hmrNone, Option.none_or, hSub p b hp]
    | none =>
      have hnm : p ∉ mP := by rw [ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
      rw [Option.or_none]
      by_cases hmem : p ∈ m
      · have hmEq := ExtHashMap.getElem?_eq_some_getElem hmem
        have hmemR : p ∈ mR := by
          dsimp only [mR]; rw [ExtHashMap.mem_filter]; exact ⟨hmem, by simp [hnm]⟩
        rw [ExtHashMap.getElem?_eq_some_getElem hmemR, hmEq]
        dsimp only [mR]; rw [ExtHashMap.getElem_filter]
      · have hnmR : p ∉ mR := fun hr => by
          dsimp only [mR] at hr; exact hmem (ExtHashMap.mem_filter.mp hr).1
        rw [ExtHashMap.getElem?_eq_none hnmR, ExtHashMap.getElem?_eq_none hmem]
  · simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hp1, hp2⟩; dsimp only [mR] at hp2; rw [ExtHashMap.mem_filter] at hp2; simp [hp1] at hp2

private theorem ws02_region_dom {a : BitVec 64} {n : Nat} {mA : Mem 64}
    (hn : n ≤ 8) (hR : region a n mA) :
    ∀ p, p ∈ mA ↔ ∃ i < n, p = a + BitVec.ofNat 64 i := by
  obtain ⟨bs, hlen, hmA⟩ := hR
  intro p
  rw [hmA, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by rw [hlen]; omega)]
  simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, hlen]
  constructor
  · rintro ⟨_, hlt, _⟩
    refine ⟨(p - a).toNat, hlt, ?_⟩
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
  · rintro ⟨i, hi, rfl⟩
    have hsub : (a + BitVec.ofNat 64 i - a).toNat = i := by
      simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    exact ⟨bs[i]'(by omega), by rw [hsub]; exact hi, by simp [hsub]⟩

private theorem ws02_wr_keep {t : Ty} {n : Nat} {a : BitVec 64} {v : Val t}
    {m mKeep : Mem 64} {k1 k2 : Mem 64 → Prop}
    (hn : n = t.bytes) (hSmall : t.bytes ≤ 8)
    (hToReg : ∀ (x : Val t) (mx : Mem 64), cell (t := t) a x mx → region a t.bytes mx)
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < n, p ≠ a + BitVec.ofNat 64 i)
    (h1 : ∃ old F, (cell (t := t) a old ⋆ F) m ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k1 m')
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) → k1 m' → k2 m') :
    ∃ old F, (cell (t := t) a old ⋆ F) m ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k2 m' := by
  subst hn
  obtain ⟨old, F, hm, hk1⟩ := h1
  obtain ⟨mA, mF, hu, hd, hmA, hmF⟩ := sep_iff.mp hm
  have hDomA := ws02_region_dom hSmall (hToReg old mA hmA)
  have hNotA : ∀ p, p ∈ mKeep → p ∉ mA := fun p hp hpa => by
    obtain ⟨i, hi, heq⟩ := (hDomA p).mp hpa; exact hDisj p hp i hi heq
  refine ⟨old, Eq mF, sep_iff.mpr ⟨mA, mF, hu, hd, hmA, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨mA', mF', hu', hd', hmA', rfl⟩ := sep_iff.mp hm'
  have hDomA' := ws02_region_dom hSmall (hToReg v mA' hmA')
  refine hK m' (fun p => by
    rw [← hu', ← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hDomA', hDomA])
    (fun p b hp => ?_) (hk1 m' (sep_iff.mpr ⟨mA', mF, hu', hd', hmA', hmF⟩))
  have hpm : p ∈ mKeep := by rw [ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
  have hNotA' : p ∉ mA' := fun hpa => by
    obtain ⟨i, hi, heq⟩ := (hDomA' p).mp hpa; exact hDisj p hpm i hi heq
  have hmp := hSub p b hp
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hmp
  have hmaNone : mA[p]? = none := ExtHashMap.getElem?_eq_none (hNotA p hpm)
  rw [hmaNone, Option.or_none] at hmp
  have hma'None : mA'[p]? = none := ExtHashMap.getElem?_eq_none hNotA'
  rw [← hu', ExtHashMap.union_eq, ExtHashMap.getElem?_union, hma'None, Option.or_none]
  exact hmp

private theorem ws02_wr64_keep {a v : BitVec 64} {m mKeep : Mem 64} {k1 k2 : Mem 64 → Prop}
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i)
    (h1 : v2Wr64 a v k1 m)
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) → k1 m' → k2 m') :
    v2Wr64 a v k2 m :=
  ws02_wr_keep (t := i64) rfl (by decide) (fun _ _ h => cell_to_region (b := 8) h)
    hSub hDisj h1 hK

private theorem ws02_wr32_keep {a : BitVec 64} {v : BitVec 32} {m mKeep : Mem 64}
    {k1 k2 : Mem 64 → Prop}
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < 4, p ≠ a + BitVec.ofNat 64 i)
    (h1 : v2Wr32 a v k1 m)
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) → k1 m' → k2 m') :
    v2Wr32 a v k2 m :=
  ws02_wr_keep (t := i32) rfl (by decide) (fun _ _ h => cell_to_region (b := 4) h)
    hSub hDisj h1 hK

private theorem ws02_wr64_keep_and_cell {a v : BitVec 64} {m mKeep : Mem 64} {k1 k2 : Mem 64 → Prop}
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i)
    (h1 : v2Wr64 a v k1 m)
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), ((Int.toBytes 8 v.toInt).At a)[p]? = some b →
        m'[p]? = some b) →
      k1 m' → k2 m') :
    v2Wr64 a v k2 m := by
  obtain ⟨old, F, hm, hk1⟩ := h1
  obtain ⟨mA, mF, hu, hd, hmA, hmF⟩ := sep_iff.mp hm
  have hDomA := ws02_region_dom (by decide) (cell_to_region (b := 8) hmA)
  have hNotA : ∀ p, p ∈ mKeep → p ∉ mA := fun p hp hpa => by
    obtain ⟨i, hi, heq⟩ := (hDomA p).mp hpa; exact hDisj p hp i hi heq
  refine ⟨old, Eq mF, sep_iff.mpr ⟨mA, mF, hu, hd, hmA, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨mA', mF', hu', hd', hmA', rfl⟩ := sep_iff.mp hm'
  have hmA'Eq : mA' = (Int.toBytes 8 v.toInt).At a := hmA'.symm
  have hDomA' := ws02_region_dom (by decide) (cell_to_region (b := 8) hmA')
  refine hK m' (fun p => by
    rw [← hu', ← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hDomA', hDomA])
    (fun p b hp => ?_)
    (fun p b hp => by
      have hpA : p ∈ mA' := by rw [hmA'Eq, ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
      have hnf : p ∉ mF := fun hpf => by
        have hi : p ∈ mA'.inter mF := ExtHashMap.mem_inter_iff.mpr ⟨hpA, hpf⟩
        rw [hd'] at hi; exact absurd hi (by simp)
      rw [← hu', ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hnf, Option.none_or, hmA'Eq, hp])
    (hk1 m' (sep_iff.mpr ⟨mA', mF, hu', hd', hmA', hmF⟩))
  have hpm : p ∈ mKeep := by rw [ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
  have hNotA' : p ∉ mA' := fun hpa => by
    obtain ⟨i, hi, heq⟩ := (hDomA' p).mp hpa; exact hDisj p hpm i hi heq
  have hmp := hSub p b hp
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hmp
  have hmaNone : mA[p]? = none := ExtHashMap.getElem?_eq_none (hNotA p hpm)
  rw [hmaNone, Option.or_none] at hmp
  have hma'None : mA'[p]? = none := ExtHashMap.getElem?_eq_none hNotA'
  rw [← hu', ExtHashMap.union_eq, ExtHashMap.getElem?_union, hma'None, Option.or_none]
  exact hmp

private theorem ws02_wr64_keep2 {a v : BitVec 64} {m mKeep mC : Mem 64} {k1 k2 : Mem 64 → Prop}
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hSubC : ∀ (p : BitVec 64) (b : UInt8), mC[p]? = some b → m[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i)
    (hDisjC : ∀ p, p ∈ mC → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i)
    (h1 : v2Wr64 a v k1 m)
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mC[p]? = some b → m'[p]? = some b) → k1 m' → k2 m') :
    v2Wr64 a v k2 m := by
  refine ws02_wr64_keep (mKeep := mKeep.union mC)
    (fun p b hp => by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
      cases hc : mC[p]? with
      | some b0 => rw [hc, Option.some_or] at hp; cases hp; exact hSubC p b hc
      | none => rw [hc, Option.none_or] at hp; exact hSub p b hp)
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h => hDisj p h i hi) (fun h => hDisjC p h i hi))
    h1 fun m' hD hU hk1 =>
      hK m' hD
        (fun p b hp => by
          cases hc : mC[p]? with
          | some b0 =>
            have hm1 := hSub p b hp; have hm2 := hSubC p b0 hc
            rw [hm1] at hm2; cases hm2
            exact hU p b
              (by rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hc, Option.some_or])
          | none =>
            exact hU p b (by
              rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hc, Option.none_or]; exact hp))
        (fun p b hp =>
          hU p b (by rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hp, Option.some_or]))
        hk1

private theorem ws02_wr32_keep2 {a : BitVec 64} {v : BitVec 32} {m mKeep mC : Mem 64}
    {k1 k2 : Mem 64 → Prop}
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hSubC : ∀ (p : BitVec 64) (b : UInt8), mC[p]? = some b → m[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < 4, p ≠ a + BitVec.ofNat 64 i)
    (hDisjC : ∀ p, p ∈ mC → ∀ i < 4, p ≠ a + BitVec.ofNat 64 i)
    (h1 : v2Wr32 a v k1 m)
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mC[p]? = some b → m'[p]? = some b) → k1 m' → k2 m') :
    v2Wr32 a v k2 m := by
  refine ws02_wr32_keep (mKeep := mKeep.union mC)
    (fun p b hp => by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
      cases hc : mC[p]? with
      | some b0 => rw [hc, Option.some_or] at hp; cases hp; exact hSubC p b hc
      | none => rw [hc, Option.none_or] at hp; exact hSub p b hp)
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h => hDisj p h i hi) (fun h => hDisjC p h i hi))
    h1 fun m' hD hU hk1 =>
      hK m' hD
        (fun p b hp => by
          cases hc : mC[p]? with
          | some b0 =>
            have hm1 := hSub p b hp; have hm2 := hSubC p b0 hc
            rw [hm1] at hm2; cases hm2
            exact hU p b
              (by rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hc, Option.some_or])
          | none =>
            exact hU p b (by
              rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hc, Option.none_or]; exact hp))
        (fun p b hp =>
          hU p b (by rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hp, Option.some_or]))
        hk1

private theorem ws02_rd64_lift {a : BitVec 64} {m : Mem 64} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    (h1 : v2Rd64 a k1 m) (hK : ∀ v, k1 v m → k2 v m) : v2Rd64 a k2 m := by
  obtain ⟨v, F, hm, hk⟩ := h1; exact ⟨v, F, hm, hK v hk⟩

private theorem ws02_region_mem {st : BitVec 64} {n : Nat} {mR : Mem 64}
    (hFit : st.toNat + n < 2 ^ 64) (hR : region st n mR) {k : Nat} (hk : k < n) :
    st + BitVec.ofNat 64 k ∈ mR := by
  obtain ⟨bs, hlen, hm⟩ := hR
  rw [hm, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by rw [hlen]; omega)]
  have hsub : (st + BitVec.ofNat 64 k - st).toNat = k := by
    simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  rw [Option.isSome_iff_exists]
  exact ⟨bs[k]'(by omega), by simp [hsub, hlen, hk]⟩

private theorem ws02_disj_off {st : BitVec 64} {stCap off w : Nat} {mKeep mSt : Mem 64}
    (hFit : st.toNat + stCap < 2 ^ 64) (hR : region st stCap mSt)
    (hDisj : mKeep.inter mSt = ∅) (hBounds : off + w ≤ stCap) :
    ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
  intro p hp i hi heq
  have hEq2 : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i = st + BitVec.ofNat 64 (off + i) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : off + i < 2 ^ 64)]; omega
  rw [hEq2] at heq; subst heq
  have hinSt := ws02_region_mem hFit hR (k := off + i) (by omega)
  have hmemI : st + BitVec.ofNat 64 (off + i) ∈ mKeep.inter mSt :=
    ExtHashMap.mem_inter_iff.mpr ⟨hp, hinSt⟩
  rw [hDisj] at hmemI
  exact absurd hmemI (by simp)

private theorem ws02_listRealizes_to_memAt {α : Type} {rt : BitVec 64} {H : LkHeapMap}
    {m : Mem 64} {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs p →
      lkListMemAt (fun _ _ => True) m xs p
  | [], _, h => h
  | _ :: _, p, h => by
    rcases h with ⟨hp, tp, hc, _, hrest⟩
    obtain ⟨hdr, R, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    refine ⟨hc.2.1, hdr, hp, tp, bytes (p + 24#64) [] ⋆ R, htag1, ?_, trivial,
      ws02_listRealizes_to_memAt hinv hrest⟩
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆
        cell64 (p + 8#64 + 8#64) tp ⋆ (bytes (p + 24#64) [] ⋆ R)) m := by
      simp only [array64, List.length_cons, List.length_nil] at hm
      have h24 : BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = 24#64 := by decide
      rw [h24, show (8 : BitVec 64) = 8#64 from rfl] at hm; fperm hm
    rw [BitVec.add_assoc] at hm1
    exact hm1

private theorem ws02_listRealizes_len_det {α : Type} {H : LkHeapMap}
    {P : α → BitVec 64 → Prop} :
    ∀ {xs1 xs2 : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs1 p →
      LkListRealizes H LkPersistMap.empty P xs2 p → xs1.length = xs2.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h1, h2 => by
    subst h1; rcases h2 with ⟨_, _, hc, _, _⟩; exact absurd hc.2.1 (by decide)
  | _ :: _, [], _, h1, h2 => by
    subst h2; rcases h1 with ⟨_, _, hc, _, _⟩; exact absurd hc.2.1 (by decide)
  | _ :: t1, _ :: t2, p, h1, h2 => by
    rcases h1 with ⟨_, tp1, hc1, _, ht1⟩
    rcases h2 with ⟨_, tp2, hc2, _, ht2⟩
    rcases hc1.2.2 with ⟨o1, ho1, _, _, hp1'⟩ | ⟨_, hp1', _⟩
    · rcases hc2.2.2 with ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hp2', _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1'] at hp2'
        injection hp2' with hobjs _
        injection hobjs with _ htail
        injection htail with htpEq _
        subst htpEq
        simp only [List.length_cons, ws02_listRealizes_len_det ht1 ht2]
      · simp [LkPersistMap.empty] at hp2'
    · simp [LkPersistMap.empty] at hp1'

private theorem ws02_listRealizes_ptrs {α : Type} {H : LkHeapMap}
    {P : α → BitVec 64 → Prop} :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs p →
      ∃ ps : List (BitVec 64), ps.length = xs.length ∧ ps.Nodup ∧
        ∀ q ∈ ps, q ≠ 0#64 ∧ ∃ ys : List α, ys.length ≤ xs.length ∧
          LkListRealizes H LkPersistMap.empty P ys q
  | [], _, _ => ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | x :: rest, p, h => by
    rcases h with ⟨hp, tp, hc, hx, hrest⟩
    obtain ⟨ps, hlen, hnd, hall⟩ := ws02_listRealizes_ptrs hrest
    have hp_not : p ∉ ps := fun hmem => by
      obtain ⟨_, ys, hyl, hys⟩ := hall p hmem
      have heq := ws02_listRealizes_len_det (xs1 := x :: rest) (xs2 := ys)
        ⟨hp, tp, hc, hx, hrest⟩ hys
      simp only [List.length_cons] at heq; omega
    refine ⟨p :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hp_not, hnd⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hc.1, x :: rest, Nat.le_refl _, ⟨hp, tp, hc, hx, hrest⟩⟩
    · obtain ⟨hne, ys, hyl, hys⟩ := hall q hq'
      exact ⟨hne, ys, Nat.le_succ_of_le hyl, hys⟩

private theorem ws02_nodup_nat_length_le : ∀ (n : Nat) (L : List Nat),
    L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hb => absurd (hb x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, L, hnd, hb => by
    by_cases hmem : n ∈ L
    · have hnd' : (L.erase n).Nodup := hnd.erase n
      have hNotMem : n ∉ L.erase n := by
        clear hb hnd' hmem
        induction L with
        | nil => simp
        | cons y ys ih =>
          rw [List.nodup_cons] at hnd
          by_cases hy : y == n
          · have hyeq : y = n := eq_of_beq hy
            subst hyeq; simp [List.erase_cons_head, hnd.1]
          · simp only [List.erase_cons_tail hy, List.mem_cons]
            rintro (rfl | h)
            · exact hy (beq_self_eq_true _)
            · exact ih hnd.2 h
      have hb' : ∀ x ∈ L.erase n, x < n := fun x hx => by
        have hlt := hb x (List.mem_of_mem_erase hx)
        have hne : x ≠ n := fun he => hNotMem (he ▸ hx)
        omega
      have hih := ws02_nodup_nat_length_le n (L.erase n) hnd' hb'
      have hlen : (L.erase n).length + 1 = L.length := by
        rw [List.length_erase_of_mem hmem]
        have hpos : 0 < L.length := List.length_pos_of_mem hmem
        omega
      omega
    · have hb' : ∀ x ∈ L, x < n := fun x hx => by
        have hlt := hb x hx; have hne : x ≠ n := fun he => hmem (he ▸ hx); omega
      exact Nat.le_succ_of_le (ws02_nodup_nat_length_le n L hnd hb')

private theorem ws02_listRealizes_len_lt {α : Type} {H : LkHeapMap}
    {P : α → BitVec 64 → Prop} {xs : List α} {p : BitVec 64}
    (h : LkListRealizes H LkPersistMap.empty P xs p) : xs.length < 2 ^ 64 := by
  obtain ⟨ps, hlen, hnd, hall⟩ := ws02_listRealizes_ptrs h
  let L : List Nat := ps.map (fun q => q.toNat - 1)
  have hndL : L.Nodup := by
    have hne0 : ∀ q ∈ ps, q ≠ 0#64 := fun q hq => (hall q hq).1
    clear hall hlen h
    induction ps with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      refine List.nodup_cons.mpr ⟨fun hm => ?_,
        ih hnd.2 (fun q hq => hne0 q (List.mem_cons_of_mem a hq))⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
      dsimp only at hba
      have ha0 : a.toNat ≠ 0 := fun hz => hne0 a (List.mem_cons_self ..) (BitVec.eq_of_toNat_eq hz)
      have hb0 : b.toNat ≠ 0 := fun hz =>
        hne0 b (List.mem_cons_of_mem a hb) (BitVec.eq_of_toNat_eq hz)
      exact hnd.1 ((BitVec.eq_of_toNat_eq (by omega : b.toNat = a.toNat)) ▸ hb)
  have hbound : ∀ x ∈ L, x < 2 ^ 64 - 1 := fun x hx => by
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have hq0 : q.toNat ≠ 0 := fun hz => (hall q hq).1 (BitVec.eq_of_toNat_eq hz)
    have hqLt := q.isLt; omega
  have hle := ws02_nodup_nat_length_le (2 ^ 64 - 1) L hndL hbound
  simp only [L, List.length_map, hlen] at hle; omega

private theorem ws02_region24_to_lctx {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    ∃ (h0 n0 p0 : BitVec 64), (sfLocalCtxMem p h0 n0 p0 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hr1, hR⟩ := sep_iff.mp hm
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hr1
  rcases xs with _ | ⟨h0, _ | ⟨n0, _ | ⟨p0, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨h0, n0, p0, sep_iff.mpr ⟨m1, m2, hu, hd, ?_, hR⟩⟩
  unfold sfLocalCtxMem
  simp only [array64, sep_emp] at hxs
  rw [show (8 : BitVec 64) = 8#64 from rfl, BitVec.add_assoc p 8#64 8#64,
    show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hxs
  fperm hxs

private theorem ws02_initFields_after_lctx {Γc : Env} {lkenv : LkEnv}
    {tcCtx rt pool envRaw outErr stRaw hooks mrdP fuelP st : BitVec 64}
    {errP padP oe0 : BitVec 32} {stCap : Nat}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {R0 : Bag} {F : Mem 64 → Prop} {Q : Post [i32]}
    {mKeep mRestK mRest0 mLo mHi mWr m41 m42 : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (hNgenKf : Γc.Has "lk_ngen_init_kernel_fresh" v2ObsWireNgenInitKfSpec)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hSp0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0
      (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
    (hMatch0 : v2ObsEnvSlotsMatch H0 ed0 lkenv)
    (hMeta0 : v2ObsEnvMetaMatch ed0 lkenv)
    (hTdNg0 : ∀ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hstFit : st.toNat + stCap < 2 ^ 64) (hcap4952 : 4952 ≤ stCap)
    (hstNone : ext0 st = none)
    (hdK : mKeep.inter mRestK = ∅)
    (hmKeep : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) mKeep)
    (huR : mWr.union mRest0 = mRestK) (huW : mLo.union mHi = mWr)
    (hmLo : region st 168 mLo)
    (hmRest0 : ((if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mRest0)
    (hLoD : ∀ off w, off + w ≤ 168 → ∀ p, p ∈ mKeep → ∀ i < w,
      p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    (hHiD : ∀ off w, 208 ≤ off → off + w ≤ 4952 → ∀ p, p ∈ mKeep → ∀ i < w,
      p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    (hSC : ∀ (p : BitVec 64) (b : UInt8),
      ((Int.toBytes 8 envRaw.toInt).At (st + 16#64))[p]? = some b → m41[p]? = some b)
    (hSSR : ∀ (p : BitVec 64) (b : UInt8),
      ((Int.toBytes 8 stRaw.toInt).At (st + 4912#64))[p]? = some b → m41[p]? = some b)
    (hECDisj : ∀ (off w : Nat), 24 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ (Int.toBytes 8 envRaw.toInt).At (st + 16#64) → ∀ i < w,
        p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    (hUnionSub : ∀ {mx mA mB : Mem 64},
      (∀ (p : BitVec 64) (b : UInt8), mA[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mB[p]? = some b → mx[p]? = some b) →
      ∀ (p : BitVec 64) (b : UInt8), (mA.union mB)[p]? = some b → mx[p]? = some b)
    (hmF41Dom : ∀ p, p ∈ mRestK → p ∈ m41.filter (fun p _ => !(p ∈ mKeep)))
    (hm42 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      region (st + 192#64) 16 ⋆
      (ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
       Eq (m41.filter (fun p _ => !(p ∈ mKeep))))) m42)
    (h42 : v2Call1 Γc "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 192#64, ())
      (fun ok m43 =>
        if ok = 0#32 then
          v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 168#64, ())
            (fun m44 => v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ())
              (v2AdRetErr outErr 15#32 Q) m44) m43
        else v2AdPipeline Γc st rt envRaw outErr Q m43) m42) :
    let Γ' := ws02_hdrEnv Γc rt pool envRaw lkenv
    v2Call1 Γ' "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 192#64, ())
      (fun ok m43 =>
        if ok = 0#32 then
          v2Call0 Γ' "lk_lctx_destroy" [i64, i64] (rt, st + 168#64, ())
            (fun m44 => v2Call0 Γ' "c0_mheap_free" [i64, i64] (rt, st, ())
              (v2AdRetErr outErr 15#32 Q) m44) m43
        else v2AdPipeline Γ' st rt envRaw outErr Q m43) m42 := by
  let Γ' := ws02_hdrEnv Γc rt pool envRaw lkenv
  have hEqNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m0 Q0 X0},
      f ≠ "lk_v2_ind_check_type" → Γc f as bs xs m0 Q0 X0 → Γ' f as bs xs m0 Q0 X0 := by
    intro f as bs xs m0 Q0 X0 hne h
    dsimp only [Γ', ws02_hdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  let mF41 : Mem 64 := m41.filter (fun p _ => !(p ∈ mKeep))
  let mEC : Mem 64 := (Int.toBytes 8 envRaw.toInt).At (st + 16#64)
  let mSR : Mem 64 := (Int.toBytes 8 stRaw.toInt).At (st + 4912#64)
  have hExtIns : ∀ p c, ext0 p = some c → (ext0.insert st stCap) p = some c := fun p c hp => by
    unfold AllocMap.insert
    have hne : p ≠ st := fun he => by rw [he, hstNone] at hp; cases hp
    simp [hne, hp]
  have hEnv0' : sfSafeEnvInv (H0, ext0.insert st stCap) envRaw ed0 := hEnv0
  have hTc0' : sfSafeTcInv (H0, ext0.insert st stCap) stRaw envRaw td0 := hTc0
  have hCellBase : ∀ {a v : BitVec 64} {mC : Mem 64}, cell64 a v mC → a ∈ mC := fun hc =>
    region_mem_base (by decide) (cell_to_region (b := 8) hc)
  have hFr42 : LkExtFramed (ext0.insert st stCap)
      (region (st + 192#64) 16 ⋆ (ed0.mem (H0, ext0) envRaw ⋆
        td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
        sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mF41)) := by
    intro q c hq mx hmx
    unfold AllocMap.insert at hq
    by_cases hqs : q = st
    · rw [hqs]
      have hstInLo := ws02_region_mem (by omega) hmLo (k := 0) (by omega)
      simp only [BitVec.add_zero] at hstInLo
      have hstInR : st ∈ mRestK := by
        rw [← huR, ← huW, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
          ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (Or.inl hstInLo)
      exact sep_mem_of_left (by fperm hmx : (Eq mF41 ⋆ _) mx) fun _ h => h ▸ hmF41Dom st hstInR
    · simp only [hqs, ↓reduceIte] at hq
      have hqIn : (∀ mT, td0.mem (H0, ext0) stRaw rt pool envRaw mT → q ∈ mT) ∨
          (∀ mE, ed0.mem (H0, ext0) envRaw mE → q ∈ mE) ∨
          (∀ mC, (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ Eq mF41) mC → q ∈ mC) := by
        rcases hSp0 q c hq with ⟨h0, _⟩ | hqSt | hqEv | ⟨hne, hqEs⟩ | hbuf | hqF
        · exact absurd rfl h0
        · exact Or.inl fun _ hT => hqSt ▸ td0.mem_base hT
        · right; left; intro mE hE'; rw [hqEv]
          unfold LkDecodeEnvData.mem at hE'
          by_cases hes : ed0.es = 0#64
          · rw [ite_eq_left hes] at hE'
            exact sep_mem_of_left (by unfold lkEnvFullMem lkEnvStructMem at hE'
                                      fperm hE'.2.2 : (cell64 envRaw _ ⋆ _) mE) (fun _ => hCellBase)
          · rw [ite_eq_right hes, (hEnv0.2.2 hes).2.2.2.2.2.1] at hE'
            exact sep_mem_of_left (by unfold lkEnvFullMem lkEnvStructMem at hE'
                                      fperm hE'.2.2 : (cell64 envRaw _ ⋆ _) mE) (fun _ => hCellBase)
        · right; left; intro mE hE'; rw [hqEs]
          unfold LkDecodeEnvData.mem at hE'
          rw [ite_eq_right hne, (hEnv0.2.2 hne).2.2.2.2.2.1] at hE'
          have hneSl : ed0.slots ≠ [] := fun hnil => by
            have hl := (hEnv0.2.2 hne).2.2.2.2.2.2.1; have hp := (hEnv0.2.2 hne).1
            rw [hnil] at hl; simp at hl; omega
          exact sep_mem_of_left (by fperm hE'.2.2 : (lkEnvSlots ed0.es ed0.slots ⋆ _) mE)
            fun _ hS => by
              cases hsl : ed0.slots with
              | nil => exact absurd hsl hneSl
              | cons s ss =>
                rw [hsl] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
                exact sep_mem_of_left (by fperm hS : (cell64 ed0.es s.name ⋆ _) _)
                  (fun _ => hCellBase)
        · exact Or.inl fun _ hT => v2_cacheBufs_mem_td hbuf hT
        · right; right; intro mC hmC
          obtain ⟨mCtx, mF, huC, _, hmCtx, rfl⟩ := sep_iff.mp hmC
          have hCtxEq : ∀ {m1 m2 : Mem 64},
              sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP m1 →
              sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP m2 → m1 = m2 := by
            have hC64 : ∀ {a v : BitVec 64} {m1 m2 : Mem 64},
                cell64 a v m1 → cell64 a v m2 → m1 = m2 := fun h1 h2 => h1.symm.trans h2
            have hC32 : ∀ {a : BitVec 64} {v : BitVec 32} {m1 m2 : Mem 64},
                cell (t := i32) a v m1 → cell (t := i32) a v m2 → m1 = m2 :=
              fun h1 h2 => h1.symm.trans h2
            have hSepDet : ∀ {A B : Mem 64 → Prop},
                (∀ {m1 m2}, A m1 → A m2 → m1 = m2) → (∀ {m1 m2}, B m1 → B m2 → m1 = m2) →
                ∀ {m1 m2}, (A ⋆ B) m1 → (A ⋆ B) m2 → m1 = m2 := by
              intro A B hA hB m1 m2 h1 h2
              obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
              obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
              rw [← hu1, ← hu2, hA ha1 ha2, hB hb1 hb2]
            intro m1 m2 h1 h2; unfold sfCtxMem at h1 h2
            exact hSepDet (hSepDet (hSepDet (hSepDet (hSepDet hC64 hC64) hC64) hC64) hC32) hC32
              h1 h2
          have hDisj0 : mCtx.inter mRest0 = ∅ := by
            obtain ⟨mA, mB, hu1, _, hmA, _⟩ := sep_iff.mp (by fperm hmKeep :
              (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ _) mKeep)
            have hEqA : mCtx = mA := hCtxEq hmCtx hmA; subst hEqA
            simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
              ExtHashMap.mem_inter_iff]
            intro p ⟨hp1, hp2⟩
            have hpK : p ∈ mKeep := by
              rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hp1
            have hpR : p ∈ mRestK := by
              rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hp2
            have h0 := congrArg (fun mp => p ∈ mp) hdK
            simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hpK, hpR] at h0
          have hInFull := hqF (mCtx.union mRest0) (by
            have hU : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
                ((if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
                (mCtx.union mRest0) :=
              sep_iff.mpr ⟨mCtx, mRest0, rfl, hDisj0, hmCtx, hmRest0⟩
            fperm hU)
          rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hInFull
          rw [← huC, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact hInFull.imp id fun hqR0 => hmF41Dom q (by
            rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hqR0)
      rcases hqIn with hqT | hqE | hqC
      · exact sep_mem_of_left (by fperm hmx : (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) mx) hqT
      · exact sep_mem_of_left (by fperm hmx : (ed0.mem (H0, ext0) envRaw ⋆ _) mx) hqE
      · exact sep_mem_of_left (by fperm hmx :
          ((sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ Eq mF41) ⋆ _) mx) hqC
  have hNgenRun : v2Call1 Γc "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 192#64, ())
      (fun ok m43 => ok = 0#32 ∨
        ∃ (H' : LkHeapMap) (pfx : BitVec 64),
          H0 ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 (bagAdd td0.bag (bagAdd ed0.bag R0)) pfx) ∧
          LiveNameIn H' pfx lkKernelFreshName ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert st stCap) ⋆
           ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
           (sfNameGenMem (st + 192#64) pfx 0#64 ⋆
            sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
            sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mF41)) m43) m42 :=
    v2Obs_call1_of_has hNgenKf
      ⟨H0, ext0.insert st stCap, bagAdd td0.bag (bagAdd ed0.bag R0),
       ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mF41,
       hInv0, hFr42, hm42, fun _ _ _ _ _ => Or.inl rfl,
       fun pfx H' m43 hSub hInv' hPfxKf hm43 =>
         Or.inr ⟨H', pfx, hSub, hInv', hPfxKf, by fperm hm43⟩⟩
  refine ws02_call1_conj_lift hConj h42 hNgenRun (fun _ _ _ => hEqNe (by decide))
    fun ok m43 h43 hng => ?_
  by_cases hok0 : ok = 0#32
  · rw [ite_eq_left hok0] at h43 ⊢
    obtain ⟨Qa, hQa, hka⟩ := h43
    refine ⟨Qa, hEqNe (by decide) hQa, fun _ m44 ha => ?_⟩
    obtain ⟨Qb, hQb, hkb⟩ := hka () m44 ha
    exact ⟨Qb, hEqNe (by decide) hQb, hkb⟩
  · rw [ite_eq_right hok0] at h43 ⊢
    rcases hng with rfl | ⟨H', pfx, hSub, hInv', hPfxKf, hm43⟩
    · exact absurd rfl hok0
    · have hLh43 : LkLiveHeapInv rt H' m43 :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hm43) hInv'.1.2.2.2.2.2.1
      have hLeE : LkHeapLeOn (HeapReach H0 (rcSupp ed0.bag)) H0 H' :=
        fun q o _ hq => hSub q o trivial hq
      have hLeT : LkHeapLeOn (HeapReach H0 (rcSupp td0.bag)) H0 H' :=
        fun q o _ hq => hSub q o trivial hq
      have hEnv43 : sfSafeEnvInv (H', ext0.insert st stCap) envRaw ed0 :=
        sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv0'
          (lkDecodePreservesOn_of_heapLeOn hLeE (fun _ _ _ h => h)) hInv'.1.1
      have hTc43 : sfSafeTcInv (H', ext0.insert st stCap) stRaw envRaw td0 :=
        sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc0'
          (lkDecodePreservesOn_of_heapLeOn hLeT (fun _ _ _ h => h))
      have hEd01 : ∀ mx, ed0.mem (H0, ext0) envRaw mx →
          ed0.mem (H0, ext0.insert st stCap) envRaw mx := fun mx h => by
        unfold LkDecodeEnvData.mem at h ⊢
        by_cases hes : ed0.es = 0#64
        · rw [ite_eq_left hes] at h ⊢; exact h
        · rw [ite_eq_right hes] at h ⊢
          cases htok : ed0.tokEs with
          | none => simp only [htok] at h ⊢
          | some c => simp only [htok] at h ⊢; exact ⟨h.1, ⟨hExtIns _ _ h.2.1.1, h.2.1.2⟩, h.2.2⟩
      have hTd01 : ∀ mx, td0.mem (H0, ext0) stRaw rt pool envRaw mx →
          td0.mem (H0, ext0.insert st stCap) stRaw rt pool envRaw mx := fun mx h => by
        have hM : ∀ {d : LkDecodeExprMapData} {a : BitVec 64} {my : Mem 64},
            d.mem (H0, ext0) a my → d.mem (H0, ext0.insert st stCap) a my := fun {d a my} h1 => by
          unfold LkDecodeExprMapData.mem at h1 ⊢
          by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes] at h1 ⊢; exact h1
          · rw [ite_eq_right hes] at h1 ⊢
            cases htok : d.tokEs with
            | none => simp only [htok] at h1 ⊢
            | some c =>
              simp only [htok] at h1 ⊢
              exact ⟨h1.1, h1.2.1, ⟨hExtIns _ _ h1.2.2.1.1, h1.2.2.1.2⟩, h1.2.2.2⟩
        have hP : ∀ {d : LkDecodeExprPsetData} {a : BitVec 64} {my : Mem 64},
            d.mem (H0, ext0) a my → d.mem (H0, ext0.insert st stCap) a my := fun {d a my} h1 => by
          unfold LkDecodeExprPsetData.mem at h1 ⊢
          by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes] at h1 ⊢; exact h1
          · rw [ite_eq_right hes] at h1 ⊢
            cases htok : d.tokEs with
            | none => simp only [htok] at h1 ⊢
            | some c =>
              simp only [htok] at h1 ⊢
              exact ⟨h1.1, h1.2.1, ⟨hExtIns _ _ h1.2.2.1.1, h1.2.2.1.2⟩, h1.2.2.2⟩
        unfold LkDecodeTcStateData.mem at h ⊢
        have h1 := sep_mono (fun _ => hM) (by fperm h : (td0.c0.mem (H0, ext0) _ ⋆ _) mx)
        have h2 := sep_mono (fun _ => hM) (by fperm h1 : (td0.c1.mem (H0, ext0) _ ⋆ _) mx)
        have h3 := sep_mono (fun _ => hM) (by fperm h2 : (td0.c2.mem (H0, ext0) _ ⋆ _) mx)
        have h4 := sep_mono (fun _ => hM) (by fperm h3 : (td0.c3.mem (H0, ext0) _ ⋆ _) mx)
        have h5 := sep_mono (fun _ => hM) (by fperm h4 : (td0.c4.mem (H0, ext0) _ ⋆ _) mx)
        have h6 := sep_mono (fun _ => hP) (by fperm h5 : (td0.s0.mem (H0, ext0) _ ⋆ _) mx)
        have h7 := sep_mono (fun _ => hP) (by fperm h6 : (td0.s1.mem (H0, ext0) _ ⋆ _) mx)
        fperm h7
      have hmEd43 : (ed0.mem (H', ext0.insert st stCap) envRaw ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert st stCap) ⋆
           td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
           sfNameGenMem (st + 192#64) pfx 0#64 ⋆
           sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
           sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mF41)) m43 := by
        have h1 := sep_mono (fun _ h => hEd01 _ h)
          (by fperm hm43 : (ed0.mem (H0, ext0) envRaw ⋆ _) m43)
        exact sep_mono (fun _ => v2_pos_env_mem_mono (HA := H0) (HB := H')) (by fperm h1)
      have hmTd43 : (td0.mem (H', ext0.insert st stCap) stRaw rt pool envRaw ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert st stCap) ⋆
           ed0.mem (H0, ext0) envRaw ⋆ sfNameGenMem (st + 192#64) pfx 0#64 ⋆
           sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
           sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mF41)) m43 := by
        have h1 := sep_mono (fun _ h => hTd01 _ h)
          (by fperm hm43 : (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) m43)
        exact sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H0) (HB := H')) (by fperm h1)
      have hMatch43 : v2ObsEnvSlotsMatch H' ed0 lkenv :=
        v2Obs_envSlotsMatch_mono (R := bagEmpty) hEnv0 hInv'.1.1
          (fun q o _ hq => hSub q o trivial hq) hMatch0
      have hTdNg43 : ∀ tdPfxNm, LiveNameIn H' td0.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName := by
        intro tdPfxNm hNm'
        obtain ⟨nm0, _, hNm0⟩ := hTc0.2.2.1
        have hNm0' : LiveNameIn H' td0.ngPfx nm0 :=
          liveNameIn_mono_on (S := HeapReach H0 (rcSupp (bagSingle td0.ngPfx)))
            (fun q o _ hq => hSub q o trivial hq) (heapClosed_reach H0 _)
            (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm0
        exact (liveNameIn_func hInv'.1.1 hNm' hNm0') ▸ hTdNg0 nm0 hNm0
      have hCellF41 : ∀ {a v : BitVec 64} {mC : Mem 64}, mC = (Int.toBytes 8 v.toInt).At a →
          (∀ p, p ∈ mC → p ∉ mKeep) →
          (∀ (p : BitVec 64) (b : UInt8), mC[p]? = some b → m41[p]? = some b) →
          (∀ (p : BitVec 64) (b : UInt8), mC[p]? = some b → mF41[p]? = some b) := by
        intro a v mC _ hNotK hSub41 p b hp
        have hpm : p ∈ mC := by rw [ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
        have hnpK : p ∉ mKeep := hNotK p hpm
        have hm41p := hSub41 p b hp
        have hpm41 : p ∈ m41 := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm41p])
        have hpf41 : p ∈ mF41 := by
          dsimp only [mF41]; rw [ExtHashMap.mem_filter]; exact ⟨hpm41, by simp [hnpK]⟩
        rw [ExtHashMap.getElem?_eq_some_getElem hpf41]
        dsimp only [mF41]; rw [ExtHashMap.getElem_filter]
        have h := ExtHashMap.getElem?_eq_some_getElem hpm41; rw [hm41p] at h; exact h.symm
      have hNotK_EC : ∀ p, p ∈ mEC → p ∉ mKeep := fun p hpm hpK => by
        dsimp only [mEC] at hpm
        rw [ExtHashMap.mem_iff_isSome_getElem?,
          get?_At _ _ _ (by rw [Int.toBytes_length]; decide)] at hpm
        simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length] at hpm
        obtain ⟨_, hlt, _⟩ := hpm
        have heq : p = st + 16#64 + BitVec.ofNat 64 (p - (st + 16#64)).toNat := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
        exact hLoD 16 8 (by omega) p hpK _ hlt heq
      have hNotK_SR : ∀ p, p ∈ mSR → p ∉ mKeep := fun p hpm hpK => by
        dsimp only [mSR] at hpm
        rw [ExtHashMap.mem_iff_isSome_getElem?,
          get?_At _ _ _ (by rw [Int.toBytes_length]; decide)] at hpm
        simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length] at hpm
        obtain ⟨_, hlt, _⟩ := hpm
        have heq : p = st + 4912#64 + BitVec.ofNat 64 (p - (st + 4912#64)).toNat := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
        exact hHiD 4912 8 (by omega) (by omega) p hpK _ hlt heq
      have hF41Cells : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 4912#64) stRaw ⋆
          (fun _ => True)) mF41 := by
        have hDjECSR : mEC.inter mSR = ∅ := by
          simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
            ExtHashMap.mem_inter_iff]
          intro p ⟨h1, h2⟩
          dsimp only [mSR] at h2
          rw [ExtHashMap.mem_iff_isSome_getElem?,
            get?_At _ _ _ (by rw [Int.toBytes_length]; decide)] at h2
          simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length] at h2
          obtain ⟨_, hlt, _⟩ := h2
          have heq : p = st + 4912#64 + BitVec.ofNat 64 (p - (st + 4912#64)).toNat := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
          exact hECDisj 4912 8 (by omega) (by omega) p h1 _ hlt heq
        have hSubU := hUnionSub (hCellF41 rfl hNotK_EC hSC) (hCellF41 rfl hNotK_SR hSSR)
        have hSep := ws02_sep_of_subMem (P := cell64 (st + 16#64) envRaw ⋆
            cell64 (st + 4912#64) stRaw) (mP := mEC.union mSR)
          (sep_iff.mpr ⟨mEC, mSR, rfl, hDjECSR, rfl, rfl⟩) hSubU
        fperm hSep
      have hCells43 : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 192#64) pfx ⋆
          cell64 (st + 4912#64) stRaw ⋆ (fun _ => True)) m43 := by
        have h1 : (Eq mF41 ⋆ (cell64 (st + 192#64) pfx ⋆ (fun _ => True))) m43 :=
          sep_mono_r (fun _ => sep_mono_r (fun _ _ => trivial)) (by
            unfold sfNameGenMem at hm43
            fperm hm43 : (Eq mF41 ⋆ (cell64 (st + 192#64) pfx ⋆
              (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert st stCap) ⋆
               ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
               cell64 (st + 192#64 + 8#64) 0#64 ⋆
               sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
               sfLocalCtxMem (st + 168#64) 1#64 0#64 pool))) m43)
        have h2 := sep_mono (fun mx hmx => hmx ▸ hF41Cells) h1
        exact sep_mono_r (fun _ _ => trivial)
          (by fperm h2 : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 192#64) pfx ⋆
            cell64 (st + 4912#64) stRaw ⋆ ((fun _ => True) ⋆ (fun _ => True))) m43)
      unfold v2AdPipeline at h43 ⊢
      obtain ⟨Qp, hQp, hkp⟩ := h43
      refine ⟨Qp, ?_, fun r m1 hp =>
        ws02_v2AdStage2_mono (fun f as bs xs' m0 Q0 X0 hne => hEqNe hne) (hkp r m1 hp)⟩
      dsimp only [Γ', ws02_hdrEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨⟨stRaw, pfx, H', ext0.insert st stCap, ed0, td0, _, _, _, hCells43, hLh43, hEnv43,
        hTc43, hmEd43, hmTd43, hMatch43, hMeta0, hPfxKf, hTdNg43⟩, hQp⟩

private theorem ws02_initFields_lift_to_hdrEnv {Γc : Env} {lkenv : LkEnv}
    {tcCtx rt pool envRaw outErr stRaw hooks mrdP fuelP lpPtr npPtr itPtr ctPtr ncPtr st :
      BitVec 64}
    {errP padP oe0 : BitVec 32} {stCap : Nat}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {R0 : Bag} {F : Mem 64 → Prop} {Q : Post [i32]}
    {m16 mKeep mRestK mRest0 mLo mHi : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (hInm : Γc.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hIty : Γc.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hLctx : Γc.Has "lk_lctx_init" sfLctxInitSpec)
    (hNgenKf : Γc.Has "lk_ngen_init_kernel_fresh" v2ObsWireNgenInitKfSpec)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hSp0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0
      (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
    (hMatch0 : v2ObsEnvSlotsMatch H0 ed0 lkenv)
    (hMeta0 : v2ObsEnvMetaMatch ed0 lkenv)
    (hTdNg0 : ∀ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    {itNm itTy : BitVec 64}
    (hInmCell : ∀ mx0, LkLiveHeapInv rt H0 mx0 →
      lkFieldGetSpec 0 (itPtr, ()) mx0 (fun r m' => r.1 = itNm ∧ m' = mx0)
        (fun _ _ _ _ => False))
    (hItyCell : ∀ mx0, LkLiveHeapInv rt H0 mx0 →
      lkFieldGetSpec 1 (itPtr, ()) mx0 (fun r m' => r.1 = itTy ∧ m' = mx0)
        (fun _ _ _ _ => False))
    (hcap4952 : 4952 ≤ stCap) (hstFit : st.toNat + stCap < 2 ^ 64)
    (hstNone : ext0 st = none)
    (huK : mKeep.union mRestK = m16) (hdK : mKeep.inter mRestK = ∅)
    (hmKeep : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) mKeep)
    {mWr : Mem 64}
    (huR : mWr.union mRest0 = mRestK) (huW : mLo.union mHi = mWr)
    (hmLo : region st 168 mLo) (hmHi : region (st + 208#64) (stCap - 208) mHi)
    (hmRest0 : ((if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mRest0)
    (hDisjLo : mKeep.inter mLo = ∅) (hDisjHi : mKeep.inter mHi = ∅)
    (hSub16 : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m16[p]? = some b)
    (h16 : v2AdInitFields Γc st tcCtx rt pool envRaw lpPtr npPtr itPtr ctPtr ncPtr outErr Q m16) :
    v2AdInitFields (ws02_hdrEnv Γc rt pool envRaw lkenv) st tcCtx rt pool envRaw lpPtr npPtr itPtr
      ctPtr ncPtr outErr Q m16 := by
  let Γ' := ws02_hdrEnv Γc rt pool envRaw lkenv
  have hEqNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m0 Q0 X0},
      f ≠ "lk_v2_ind_check_type" → Γc f as bs xs m0 Q0 X0 → Γ' f as bs xs m0 Q0 X0 := by
    intro f as bs xs m0 Q0 X0 hne h
    dsimp only [Γ', ws02_hdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  have hLoD : ∀ (off w : Nat), off + w ≤ 168 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i :=
    fun off w hb => ws02_disj_off (by omega) hmLo hDisjLo hb
  have hHiD : ∀ (off w : Nat), 208 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i :=
    fun off w hlo hhi => by
      have hFitHi : (st + 208#64).toNat + (stCap - 208) < 2 ^ 64 := by
        rw [BitVec.toNat_add, show (208#64 : BitVec 64).toNat = 208 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      have h := ws02_disj_off hFitHi hmHi hDisjHi (off := off - 208) (w := w) (by omega)
      intro p hp i hi
      have hEq : st + BitVec.ofNat 64 off = st + 208#64 + BitVec.ofNat 64 (off - 208) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [hEq]; exact h p hp i hi
  have h0D : ∀ p, p ∈ mKeep → ∀ i < 8, p ≠ st + BitVec.ofNat 64 i := by
    have h := hLoD 0 8 (by omega); intro p hp i hi; simpa using h p hp i hi
  have hRoGet : ∀ {mx : Mem 64} {f : Sym} {k : Nat} {v : BitVec 64}
      (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b)
      (hF : Γc.Has f (lkFieldGetSpec k))
      (hCell : ∀ mx0, LkLiveHeapInv rt H0 mx0 →
        lkFieldGetSpec k (itPtr, ()) mx0 (fun r m' => r.1 = v ∧ m' = mx0)
          (fun _ _ _ _ => False)),
      v2Call1 Γc f [i64] i64 (itPtr, ()) (fun _ m' => m' = mx) mx := by
    intro mx f k v hSub hF hCell
    have hmX := ws02_sep_of_subMem hmKeep hSub
    have hLhX : LkLiveHeapInv rt H0 mx :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hmX) hInv0.1.2.2.2.2.2.1
    exact v2Call1_mono (v2Obs_call1_of_has (k := fun r m' => r = v ∧ m' = mx) hF
      (hCell mx hLhX)) fun _ _ h => h.2
  let mEC : Mem 64 := (Int.toBytes 8 envRaw.toInt).At (st + 16#64)
  have hECDisj : ∀ (off w : Nat), 24 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mEC → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hlo hhi p hp i hi heq
    dsimp only [mEC] at hp
    rw [ExtHashMap.mem_iff_isSome_getElem?,
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide)] at hp
    simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length] at hp
    obtain ⟨_, hlt, _⟩ := hp
    have h2 : (p - (st + 16#64)).toNat = off + i - 16 := by
      rw [heq]
      have hsub : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i - (st + 16#64) =
          BitVec.ofNat 64 (off + i - 16) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hDom16 : ∀ p, p ∈ m16 ↔ p ∈ m16 := fun _ => Iff.rfl
  unfold v2AdInitFields at h16 ⊢
  refine ws02_wr64_keep hSub16 h0D h16 fun _ hD hS h => ?_
  have hD := fun p => (hD p).trans (hDom16 p)
  refine ws02_wr64_keep hS (hLoD 8 8 (by omega)) h fun _ hD1 hS h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep_and_cell hS (hLoD 16 8 (by omega)) h fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_rd64_lift h fun _ h => ?_
  refine ws02_wr64_keep2 hS hSC (hLoD 24 8 (by omega)) (hECDisj 24 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_rd64_lift h fun _ h => ?_
  refine ws02_wr64_keep2 hS hSC (hLoD 32 8 (by omega)) (hECDisj 32 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 40 8 (by omega)) (hECDisj 40 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 48 8 (by omega)) (hECDisj 48 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 56 8 (by omega)) (hECDisj 56 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_ro_call1_lift hConj h (hRoGet hS hInm hInmCell) (fun _ _ _ => hEqNe (by decide))
    fun _ h => ?_
  refine ws02_wr64_keep2 hS hSC (hLoD 64 8 (by omega)) (hECDisj 64 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_ro_call1_lift hConj h (hRoGet hS hIty hItyCell) (fun _ _ _ => hEqNe (by decide))
    fun _ h => ?_
  refine ws02_wr64_keep2 hS hSC (hLoD 72 8 (by omega)) (hECDisj 72 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 80 8 (by omega)) (hECDisj 80 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 88 8 (by omega)) (hECDisj 88 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 96 8 (by omega)) (hECDisj 96 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 104 8 (by omega)) (hECDisj 104 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 112 8 (by omega)) (hECDisj 112 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 120 8 (by omega)) (hECDisj 120 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hLoD 128 8 (by omega)) (hECDisj 128 8 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hS hSC (hLoD 136 4 (by omega)) (hECDisj 136 4 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hS hSC (hLoD 140 4 (by omega)) (hECDisj 140 4 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hS hSC (hLoD 144 4 (by omega)) (hECDisj 144 4 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hS hSC (hLoD 148 4 (by omega)) (hECDisj 148 4 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hS hSC (hLoD 152 4 (by omega)) (hECDisj 152 4 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hS hSC (hLoD 156 4 (by omega)) (hECDisj 156 4 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hS hSC (hLoD 160 4 (by omega)) (hECDisj 160 4 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hS hSC (hLoD 164 4 (by omega)) (hECDisj 164 4 (by omega) (by omega)) h
    fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  unfold v2AdInitTail at h ⊢
  refine ws02_wr64_keep2 hS hSC (hHiD 208 8 (by omega) (by omega))
    (hECDisj 208 8 (by omega) (by omega)) h fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hHiD 216 8 (by omega) (by omega))
    (hECDisj 216 8 (by omega) (by omega)) h fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hHiD 224 8 (by omega) (by omega))
    (hECDisj 224 8 (by omega) (by omega)) h fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hHiD 232 8 (by omega) (by omega))
    (hECDisj 232 8 (by omega) (by omega)) h fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hHiD 240 8 (by omega) (by omega))
    (hECDisj 240 8 (by omega) (by omega)) h fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hHiD 248 8 (by omega) (by omega))
    (hECDisj 248 8 (by omega) (by omega)) h fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hHiD 256 8 (by omega) (by omega))
    (hECDisj 256 8 (by omega) (by omega)) h fun _ hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hS hSC (hHiD 264 8 (by omega) (by omega))
    (hECDisj 264 8 (by omega) (by omega)) h fun m35 hD1 hS hSC h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  let mSR : Mem 64 := (Int.toBytes 8 stRaw.toInt).At (st + 4912#64)
  have hUnionSub : ∀ {mx mA mB : Mem 64},
      (∀ (p : BitVec 64) (b : UInt8), mA[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mB[p]? = some b → mx[p]? = some b) →
      ∀ (p : BitVec 64) (b : UInt8), (mA.union mB)[p]? = some b → mx[p]? = some b := by
    intro mx mA mB hA hB p b hp
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
    cases hb : mB[p]? with
    | some b0 => rw [hb, Option.some_or] at hp; cases hp; exact hB p b hb
    | none => rw [hb, Option.none_or] at hp; exact hA p b hp
  have hSRDisj : ∀ (off w : Nat), 4920 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mSR → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hlo hhi p hp i hi heq
    dsimp only [mSR] at hp
    rw [ExtHashMap.mem_iff_isSome_getElem?,
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide)] at hp
    simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length] at hp
    obtain ⟨_, hlt, _⟩ := hp
    have h2 : (p - (st + 4912#64)).toNat = off + i - 4912 := by
      rw [heq]
      have hsub : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i - (st + 4912#64) =
          BitVec.ofNat 64 (off + i - 4912) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨vSt, Fst, hCst, h⟩ := h
  have hvStEq : vSt = stRaw := by
    have hK0 := ws02_sep_of_subMem hmKeep hS
    have hK1 : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ (fun _ => True)) m35 :=
      sep_mono_r (fun _ _ => trivial) (by
        fperm hK0 : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
          (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
           ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
           region (st + 168#64) 24 ⋆ region (st + 192#64) 16 ⋆ (fun _ => True))) m35)
    have hKst : (cell64 tcCtx stRaw ⋆ (fun _ => True)) m35 := by
      unfold sfCtxMem at hK1
      exact sep_mono_r (fun _ _ => trivial) (by
        fperm hK1 : (cell64 tcCtx stRaw ⋆ (cell64 (tcCtx + 8#64) hooks ⋆
          cell64 (tcCtx + 16#64) mrdP ⋆ cell64 (tcCtx + 24#64) fuelP ⋆
          cell (t := i32) (tcCtx + 32#64) errP ⋆ cell (t := i32) (tcCtx + 36#64) padP ⋆
          (fun _ => True))) m35)
    exact Option.some.inj ((loadVal_cell64 hCst).symm.trans (loadVal_cell64 hKst))
  refine ⟨vSt, Fst, hCst, ?_⟩; cases hvStEq
  have hDisjKeepEC : ∀ p, p ∈ mKeep → mEC[p]? = none := fun p hp =>
    ExtHashMap.getElem?_eq_none fun hpe => by
      dsimp only [mEC] at hpe
      rw [ExtHashMap.mem_iff_isSome_getElem?,
        get?_At _ _ _ (by rw [Int.toBytes_length]; decide)] at hpe
      simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length] at hpe
      obtain ⟨_, hlt, _⟩ := hpe
      have heq : p = st + 16#64 + BitVec.ofNat 64 (p - (st + 16#64)).toNat := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
      exact hLoD 16 8 (by omega) p hp _ hlt heq
  refine ws02_wr64_keep_and_cell (mKeep := mKeep.union mEC) (hUnionSub hS hSC)
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h => hHiD 4912 8 (by omega) (by omega) p h i hi)
        (fun h => hECDisj 4912 8 (by omega) (by omega) p h i hi))
    h fun _ hD1 hU hSSR h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hU hSSR
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h => hHiD 4920 8 (by omega) (by omega) p h i hi)
        (fun h => hECDisj 4920 8 (by omega) (by omega) p h i hi))
    (hSRDisj 4920 8 (by omega) (by omega)) h fun _ hD1 hU hSSR h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hU hSSR
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h => hHiD 4928 8 (by omega) (by omega) p h i hi)
        (fun h => hECDisj 4928 8 (by omega) (by omega) p h i hi))
    (hSRDisj 4928 8 (by omega) (by omega)) h fun _ hD1 hU hSSR h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr64_keep2 hU hSSR
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h => hHiD 4936 8 (by omega) (by omega) p h i hi)
        (fun h => hECDisj 4936 8 (by omega) (by omega) p h i hi))
    (hSRDisj 4936 8 (by omega) (by omega)) h fun _ hD1 hU hSSR h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hU hSSR
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h => hHiD 4944 4 (by omega) (by omega) p h i hi)
        (fun h => hECDisj 4944 4 (by omega) (by omega) p h i hi))
    (hSRDisj 4944 4 (by omega) (by omega)) h fun _ hD1 hU hSSR h => ?_
  have hD := fun p => (hD1 p).trans (hD p)
  refine ws02_wr32_keep2 hU hSSR
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h => hHiD 4948 4 (by omega) (by omega) p h i hi)
        (fun h => hECDisj 4948 4 (by omega) (by omega) p h i hi))
    (hSRDisj 4948 4 (by omega) (by omega)) h fun m41 hD1 hU hSSR h41 => ?_
  have hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m41[p]? = some b := fun p b hp =>
    hU p b (by
      have hpm : p ∈ mKeep := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hDisjKeepEC p hpm, Option.none_or, hp])
  have hSC : ∀ (p : BitVec 64) (b : UInt8), mEC[p]? = some b → m41[p]? = some b := fun p b hp =>
    hU p b (by rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hp, Option.some_or])
  have hD41 := fun p => (hD1 p).trans (hD p)
  let mF41 : Mem 64 := m41.filter (fun p _ => !(p ∈ mKeep))
  have hu41 : mKeep.union mF41 = m41 := by
    apply ExtHashMap.ext_getElem?; intro p
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases hp : mKeep[p]? with
    | some b =>
      have hpm : p ∈ mKeep := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      have hnf : mF41[p]? = none := ExtHashMap.getElem?_eq_none fun hr => by
        dsimp only [mF41] at hr; rw [ExtHashMap.mem_filter] at hr; simp [hpm] at hr
      rw [hnf, Option.none_or]; exact (hS p b hp).symm
    | none =>
      have hnm : p ∉ mKeep := by rw [ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
      rw [Option.or_none]
      by_cases hmem : p ∈ m41
      · have hmEq := ExtHashMap.getElem?_eq_some_getElem hmem
        have hmemF : p ∈ mF41 := by
          dsimp only [mF41]; rw [ExtHashMap.mem_filter]; exact ⟨hmem, by simp [hnm]⟩
        rw [ExtHashMap.getElem?_eq_some_getElem hmemF, hmEq]
        dsimp only [mF41]; rw [ExtHashMap.getElem_filter]
      · have hnmF : p ∉ mF41 := fun hr => by
          dsimp only [mF41] at hr; exact hmem (ExtHashMap.mem_filter.mp hr).1
        rw [ExtHashMap.getElem?_eq_none hnmF, ExtHashMap.getElem?_eq_none hmem]
  have hd41 : mKeep.inter mF41 = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hp1, hp2⟩; dsimp only [mF41] at hp2
    rw [ExtHashMap.mem_filter] at hp2; simp [hp1] at hp2
  have hmF41Dom : ∀ p, p ∈ mRestK → p ∈ mF41 := fun p hpR => by
    have hnpK : p ∉ mKeep := fun hpK => by
      have h0 := congrArg (fun mp => p ∈ mp) hdK
      simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hpK, hpR] at h0
    have hp16 : p ∈ m16 := by
      rw [← huK, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hpR
    have hp41 : p ∈ m41 := (hD41 p).mpr hp16
    dsimp only [mF41]; rw [ExtHashMap.mem_filter]; exact ⟨hp41, by simp [hnpK]⟩
  have hm41' : (region (st + 168#64) 24 ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
       ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       region (st + 192#64) 16 ⋆ Eq mF41)) m41 := by
    have t := sep_iff.mpr ⟨mKeep, mF41, hu41, hd41, hmKeep, rfl⟩; fperm t
  obtain ⟨lh0, ln0, lpL0, hmLc41⟩ := ws02_region24_to_lctx hm41'
  have hLctxRun : v2Call0 Γc "lk_lctx_init" [i64, i64] (st + 168#64, pool, ())
      (fun m42 => (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
          region (st + 192#64) 16 ⋆
          (ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
           sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
           sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mF41))
        m42) m41 :=
    v2Obs_call0_of_has hLctx ⟨lh0, ln0, lpL0, _, hmLc41, fun m42 hm42 => by dsimp only; fperm hm42⟩
  obtain ⟨Q42, hQ42, hk42⟩ := v2Obs_call0_conj hConj h41 hLctxRun
  refine ⟨Q42, hEqNe (by decide) hQ42, fun _ m42 hq42 => ?_⟩
  obtain ⟨h42, hm42⟩ := hk42 () m42 hq42
  exact ws02_initFields_after_lctx hConj hNgenKf hEnv0 hTc0 hInv0 hSp0 hMatch0 hMeta0 hTdNg0
    hstFit hcap4952 hstNone hdK hmKeep huR huW hmLo hmRest0 hLoD hHiD hSC hSSR hECDisj hUnionSub
    hmF41Dom hm42 h42

private theorem ws02_header_lift_to_hdrEnv {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsHeaderCallees Γc)
    (hNgenKf : Γc.Has "lk_ngen_init_kernel_fresh" v2ObsWireNgenInitKfSpec)
    (hEntry : V2IndObsWireEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPre : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec (ws02_hdrEnv Γc rt pool envRaw lkenv)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False) := by
  let Γ' := ws02_hdrEnv Γc rt pool envRaw lkenv
  have hEqNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m0 Q0 X0},
      f ≠ "lk_v2_ind_check_type" → Γc f as bs xs m0 Q0 X0 → Γ' f as bs xs m0 Q0 X0 := by
    intro f as bs xs m0 Q0 X0 hne h
    dsimp only [Γ', ws02_hdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  obtain ⟨hMono, hConj, hScal, hDk, hUn, hNp, hTys, hLps, hGet, hDup, hCt, hLen,
    hInm, hIty, hMal, hLctx, _⟩ := hCal
  obtain ⟨hE, _, hSlotE, hTdNgE⟩ := hEntry
  obtain ⟨stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, R0, F,
    hrtNe, htcNe, henvNe, hstRawNe, hdeclNe, hEnv0, hTc0, hAr0, hNg0, hLh0, hPair0,
    hDecl0, hDeclR0, hInv0, hSp0, hFr0, hm0, _, _⟩ := hE
  have ⟨hMatch0, hMeta0⟩ := hSlotE H0 ext0 ed0 _ hLh0 hEnv0 (by fperm hm0)
  have hTdNg0 : ∀ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName :=
    hTdNgE stRaw H0 ext0 td0 _ _ (by unfold sfCtxMem at hm0; fperm hm0) hLh0 hTc0 (by fperm hm0)
  have hNotNull : ¬ (tcCtx = 0#64 ∨ rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64) := by
    rintro (rfl | rfl | rfl | rfl) <;> contradiction
  unfold v2AdAddInductiveSpec at hPre ⊢; dsimp only at hPre ⊢
  rw [ite_eq_right hNotNull] at hPre ⊢
  have hScalD : v2Call1 Γc "lk_is_scalar" [i64] i32 (decl, ())
      (fun scD m1 => scD = (if isTaggedScalar decl then 1#32 else 0#32) ∧ m1 = m) m :=
    v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
  refine ws02_call1_conj_lift hConj hPre hScalD (fun _ _ _ => hEqNe (by decide))
    fun scD m1 h1 ⟨hscD, hm1⟩ => ?_
  cases hm1
  by_cases hsc : scD ≠ 0#32
  · rw [ite_eq_left hsc] at h1 ⊢; exact h1
  · rw [ite_eq_right hsc] at h1 ⊢
    cases declV with
    | quotDecl =>
      have hsc1 : isTaggedScalar decl = true := by rw [hDecl0]; decide
      simp only [hsc1, ↓reduceIte] at hscD; exact False.elim (hsc (hscD ▸ by decide))
    | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
      rcases hDecl0 with ⟨_, hc, _⟩
      obtain ⟨hdr, _, htg, _, _, hmh⟩ := liveCtor_sep hLh0 hc
      have hDkRun : v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ())
          (fun dk m2 => dk = BitVec.setWidth 32 hdr.tag ∧ m2 = m) m :=
        v2Obs_call1_of_has hDk (by
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
          exact ⟨hdr, _, by fperm hmh, rfl, rfl⟩)
      refine ws02_call1_conj_lift hConj h1 hDkRun (fun _ _ _ => hEqNe (by decide))
        fun dk m2 h2 ⟨hdk, hm2⟩ => ?_
      cases hdk; cases hm2
      have hNe6 : BitVec.setWidth 32 hdr.tag ≠ 6#32 := fun he => by
        have := congrArg BitVec.toNat he; simp [htg] at this
      rw [ite_eq_left hNe6] at h2 ⊢; exact h2
    | inductDecl lps np tys isUnsafe =>
      rcases hDecl0 with ⟨lpPtr, npPtr, tpPtr, hcD, hLps0, hNp0, hTys0⟩
      have ⟨_, _, hLpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 0) (by simp) (by simp)
      have ⟨_, _, hNpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 1) (by simp) (by simp)
      have ⟨_, _, hTpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 2) (by simp) (by simp)
      obtain ⟨hdrD, _, htgD, _, _, hmhD⟩ := liveCtor_sep hLh0 hcD
      have hDkRun : v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ())
          (fun dk m2 => dk = 6#32 ∧ m2 = m) m :=
        v2Obs_call1_of_has hDk (by
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcD.2.1]; decide)]
          exact ⟨hdrD, _, by fperm hmhD, BitVec.eq_of_toNat_eq (by simp [htgD]), rfl⟩)
      refine ws02_call1_conj_lift hConj h1 hDkRun (fun _ _ _ => hEqNe (by decide))
        fun dk m2 h2 ⟨hdk, hm2⟩ => ?_
      cases hdk; cases hm2
      rw [ite_eq_right (by decide : ¬ ((6#32 : BitVec 32) ≠ 6#32))] at h2 ⊢
      have htag6 : hdrD.tag = 6#8 := BitVec.eq_of_toNat_eq (by simpa using htgD)
      have hscU8 : ∃ Ru, (bytes (decl + 32#64) [if isUnsafe then 1 else 0] ⋆ Ru) m := by
        have h32 : BitVec.ofNat 64 (8 + [lpPtr, npPtr, tpPtr].length * 8) = 32#64 := rfl
        rw [h32] at hmhD; exact ⟨_, by fperm hmhD⟩
      obtain ⟨RuU8, hRuU8⟩ := hscU8
      have hUnRun : v2Call1 Γc "lk_decl_is_unsafe_induct" [i64] i32 (decl, ())
          (fun iu m3 => iu = (if isUnsafe then 1#32 else 0#32) ∧ m3 = m) m :=
        v2Obs_call1_of_has hUn (by
          refine ⟨hcD.2.1, hdrD, _, by fperm hmhD, ?_⟩
          rw [ite_eq_left htag6]
          refine ⟨if isUnsafe then 1#8 else 0#8, RuU8, ?_, ?_, rfl⟩
          · cases isUnsafe <;> exact hRuU8
          · cases isUnsafe <;> decide)
      refine ws02_call1_conj_lift hConj h2 hUnRun (fun _ _ _ => hEqNe (by decide))
        fun iu m3 h3 ⟨hiu, hm3⟩ => ?_
      cases hm3
      by_cases hiuNe : iu ≠ 0#32
      · rw [ite_eq_left hiuNe] at h3 ⊢; exact h3
      · rw [ite_eq_right hiuNe] at h3 ⊢
        have hNpRun : v2Call1 Γc "lk_decl_induct_nparams" [i64] i64 (decl, ())
            (fun npb m4 => npb = npPtr ∧ m4 = m) m :=
          v2Obs_call1_of_has hNp (hNpCell m hLh0 _ _ ⟨rfl, rfl⟩)
        refine ws02_call1_conj_lift hConj h3 hNpRun (fun _ _ _ => hEqNe (by decide))
          fun npb m4 h4 ⟨hnpb, hm4⟩ => ?_
        cases hnpb; cases hm4
        refine ws02_ro_call1_lift hConj h4
          (v2Obs_call1_of_has hScal rfl) (fun _ _ _ => hEqNe (by decide)) fun scN h5 => ?_
        by_cases hscN : scN = 0#32
        · rw [ite_eq_left hscN] at h5 ⊢; exact h5
        · rw [ite_eq_right hscN] at h5 ⊢
          have hTysRun : v2Call1 Γc "lk_decl_induct_types" [i64] i64 (decl, ())
              (fun tysP m6 => tysP = tpPtr ∧ m6 = m) m :=
            v2Obs_call1_of_has hTys (hTpCell m hLh0 _ _ ⟨rfl, rfl⟩)
          refine ws02_call1_conj_lift hConj h5 hTysRun (fun _ _ _ => hEqNe (by decide))
            fun tysP m6 h6 ⟨htysP, hm6⟩ => ?_
          cases htysP; cases hm6
          by_cases hnpU : (16#64 : BitVec 64).ult (npPtr >>> 1) = true
          · rw [ite_eq_left hnpU] at h6 ⊢; exact h6
          · rw [ite_eq_right hnpU] at h6 ⊢
            have hScTp : v2Call1 Γc "lk_is_scalar" [i64] i32 (tpPtr, ())
                (fun scT m7 => scT = (if isTaggedScalar tpPtr then 1#32 else 0#32) ∧ m7 = m) m :=
              v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
            refine ws02_call1_conj_lift hConj h6 hScTp (fun _ _ _ => hEqNe (by decide))
              fun scT m7 h7 ⟨hscT, hm7⟩ => ?_
            cases hm7
            by_cases hscTne : scT ≠ 0#32
            · rw [ite_eq_left hscTne] at h7 ⊢; exact h7
            · rw [ite_eq_right hscTne] at h7 ⊢
              cases tys with
              | nil =>
                subst hTys0
                have h1sc : isTaggedScalar 1#64 = true := by decide
                simp only [h1sc, ↓reduceIte] at hscT
                exact False.elim (hscTne (hscT ▸ by decide))
              | cons lkIt restTys =>
                rcases hTys0 with ⟨itPtr, tpTail, hcTp, hIndT0, hRestTys⟩
                have ⟨_, _, _, hTpGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcTp (k := 0) (by simp)
                  (by simp)
                have ⟨_, _, _, hTpGet1⟩ := v2_ctor_obj_cell64 (rt := rt) hcTp (k := 1) (by simp)
                  (by simp)
                have hTlRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tpPtr, 1#32, ())
                    (fun tl m8 => tl = tpTail ∧ m8 = m) m :=
                  v2Obs_call1_of_has hGet (hTpGet1 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)
                refine ws02_call1_conj_lift hConj h7 hTlRun (fun _ _ _ => hEqNe (by decide))
                  fun tl m8 h8 ⟨htl, hm8⟩ => ?_
                cases htl; cases hm8
                refine ws02_ro_call1_lift hConj h8
                  (v2Obs_call1_of_has hScal rfl) (fun _ _ _ => hEqNe (by decide)) fun scTl h9 => ?_
                by_cases hscTl : scTl = 0#32
                · rw [ite_eq_left hscTl] at h9 ⊢; exact h9
                · rw [ite_eq_right hscTl] at h9 ⊢
                  have hLpRun : v2Call1 Γc "lk_decl_induct_lparams" [i64] i64 (decl, ())
                      (fun lpsP m10 => lpsP = lpPtr ∧ m10 = m) m :=
                    v2Obs_call1_of_has hLps (hLpCell m hLh0 _ _ ⟨rfl, rfl⟩)
                  refine ws02_call1_conj_lift hConj h9 hLpRun (fun _ _ _ => hEqNe (by decide))
                    fun lpsP m10 h10 ⟨hlpsP, hm10⟩ => ?_
                  cases hlpsP; cases hm10
                  have hDupRo : v2Call1 Γc "lk_v2_ind_check_dup_lparams" [i64, i64] i32
                      (pool, lpPtr, ()) (fun _ m11 => m11 = m) m :=
                    v2Obs_call1_of_has hDup ⟨H0, rt, lps, hLh0, hPair0, hLps0, rfl⟩
                  refine ws02_ro_call1_lift hConj h10 hDupRo (fun _ _ _ => hEqNe (by decide))
                    fun drc h11 => ?_
                  by_cases hdrc : drc ≠ 0#32
                  · rw [ite_eq_left hdrc] at h11 ⊢; exact h11
                  · rw [ite_eq_right hdrc] at h11 ⊢
                    have hItRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tpPtr, 0#32, ())
                        (fun it m12 => it = itPtr ∧ m12 = m) m :=
                      v2Obs_call1_of_has hGet (hTpGet0 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)
                    refine ws02_call1_conj_lift hConj h11 hItRun (fun _ _ _ => hEqNe (by decide))
                      fun it m12 h12 ⟨hit, hm12⟩ => ?_
                    cases hit; cases hm12
                    rcases hIndT0 with ⟨indName, origTy, ctPtr, hcInd, _, _, hCtors0⟩
                    have ⟨_, _, hInmCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 0)
                      (by simp) (by simp)
                    have ⟨_, _, hItyCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 1)
                      (by simp) (by simp)
                    have ⟨_, _, hCtCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 2)
                      (by simp) (by simp)
                    have hCtRun : v2Call1 Γc "lk_indtype_ctors" [i64] i64 (itPtr, ())
                        (fun ct m13 => ct = ctPtr ∧ m13 = m) m :=
                      v2Obs_call1_of_has hCt (hCtCell m hLh0 _ _ ⟨rfl, rfl⟩)
                    refine ws02_call1_conj_lift hConj h12 hCtRun (fun _ _ _ => hEqNe (by decide))
                      fun ct m13 h13c ⟨hct, hm13⟩ => ?_
                    cases hct; cases hm13
                    have hLenRo : v2Call1 Γc "lk_list_len" [i64] i64 (ctPtr, ())
                        (fun _ m14 => m14 = m) m :=
                      v2Obs_call1_of_has hLen
                        ⟨LkConstructor, fun _ _ => True, lkIt.ctors,
                         ws02_listRealizes_len_lt hCtors0,
                         ws02_listRealizes_to_memAt hLh0 hCtors0, rfl⟩
                    refine ws02_ro_call1_lift hConj h13c hLenRo (fun _ _ _ => hEqNe (by decide))
                      fun nc h14 => ?_
                    by_cases hncU : (64#64 : BitVec 64).ult nc = true
                    · rw [ite_eq_left hncU] at h14 ⊢; exact h14
                    · rw [ite_eq_right hncU] at h14 ⊢
                      refine ws02_rd64_lift h14 fun pst h15 => ?_
                      by_cases hpst : pst = 0#64
                      · rw [ite_eq_left hpst] at h15 ⊢; exact h15
                      · rw [ite_eq_right hpst] at h15 ⊢
                        have hMalRun : v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64
                            (rt, 4952#64, ())
                            (fun st m16 => st = 0#64 ∨
                              ∃ stCap, st ≠ 0#64 ∧ 4952 ≤ stCap ∧ st.toNat + stCap < 2 ^ 64 ∧
                                ext0 st = none ∧
                                (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
                                 region st stCap ⋆ ed0.mem (H0, ext0) envRaw ⋆
                                 (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
                                  sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
                                  (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
                                  m16) m :=
                          v2Obs_call1_of_has hMal (lkTwoZoneExt_malloc_buf (by fperm hm0)
                            fun st mx hres => by
                              rcases hres with ⟨rfl, _⟩ |
                                ⟨cap, hne, _, hsz, _, _, _, hfit, hnone, _, hmx⟩
                              · exact Or.inl rfl
                              · exact Or.inr ⟨cap, hne, hsz, hfit, hnone, by fperm hmx⟩)
                        refine ws02_call1_conj_lift hConj h15 hMalRun
                          (fun _ _ _ => hEqNe (by decide)) fun st m16 h16 hmal => ?_
                        by_cases hst0 : st = 0#64
                        · rw [ite_eq_left hst0] at h16 ⊢; exact h16
                        · rw [ite_eq_right hst0] at h16 ⊢
                          rcases hmal with rfl | ⟨stCap, _, hcap4952, hstFit, hstNone, hm16⟩
                          · exact absurd rfl hst0
                          · have hm16a : (LkTwoZoneExtInv rt H0 LkPersistMap.empty
                                (ext0.insert st stCap) ⋆ ed0.mem (H0, ext0) envRaw ⋆
                                region (st + 168#64) 24 ⋆ region (st + 192#64) 16 ⋆
                                (region st 168 ⋆ region (st + 208#64) (stCap - 208) ⋆
                                 td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
                                 sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
                                 (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
                                m16 := by
                              rw [region_split_at (p := st) (a := 168) (b := stCap) (by omega)
                                (by omega)] at hm16
                              rw [region_split_at (p := st + 168#64) (a := 24) (b := stCap - 168)
                                (by omega) (by omega)] at hm16
                              rw [region_split_at (p := st + 168#64 + 24#64) (a := 16)
                                (b := stCap - 168 - 24) (by omega) (by omega)] at hm16
                              have h192 : st + 168#64 + 24#64 = st + 192#64 := by
                                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
                              have h208 : st + 192#64 + 16#64 = st + 208#64 := by
                                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
                              have hsub : stCap - 168 - 24 - 16 = stCap - 208 := by omega
                              rw [h192, h208, hsub] at hm16; fperm hm16
                            obtain ⟨mKeep, mRestK, huK, hdK, hmKeep, hmRestK⟩ := sep_iff.mp
                              (by fperm hm16a :
                                ((LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
                                  ed0.mem (H0, ext0) envRaw ⋆
                                  td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
                                  sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
                                  region (st + 168#64) 24 ⋆ region (st + 192#64) 16) ⋆
                                 ((region st 168 ⋆ region (st + 208#64) (stCap - 208)) ⋆
                                  ((if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆
                                   F))) m16)
                            obtain ⟨mWr, mRest0, huR, _, hmWr, hmRest0⟩ := sep_iff.mp hmRestK
                            obtain ⟨mLo, mHi, huW, _, hmLo, hmHi⟩ := sep_iff.mp hmWr
                            have hDisjLo : mKeep.inter mLo = ∅ := by
                              simp only [ExtHashMap.eq_empty_iff_forall_not_mem,
                                ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                              intro p ⟨hp1, hp2⟩
                              have hpR : p ∈ mRestK := by
                                rw [← huR, ← huW, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
                                  ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
                                exact Or.inl (Or.inl hp2)
                              have h0 := congrArg (fun mp => p ∈ mp) hdK
                              simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp1, hpR] at h0
                            have hDisjHi : mKeep.inter mHi = ∅ := by
                              simp only [ExtHashMap.eq_empty_iff_forall_not_mem,
                                ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                              intro p ⟨hp1, hp2⟩
                              have hpR : p ∈ mRestK := by
                                rw [← huR, ← huW, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
                                  ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
                                exact Or.inl (Or.inr hp2)
                              have h0 := congrArg (fun mp => p ∈ mp) hdK
                              simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp1, hpR] at h0
                            have hSub16 : ∀ (p : BitVec 64) (b : UInt8),
                                mKeep[p]? = some b → m16[p]? = some b := fun p b hp => by
                              have hpm : p ∈ mKeep :=
                                ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
                              have hnr : p ∉ mRestK := fun hpr => by
                                have hi : p ∈ mKeep.inter mRestK :=
                                  ExtHashMap.mem_inter_iff.mpr ⟨hpm, hpr⟩
                                rw [hdK] at hi; exact absurd hi (by simp)
                              rw [← huK, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
                                ExtHashMap.getElem?_eq_none hnr, Option.none_or, hp]
                            exact ws02_initFields_lift_to_hdrEnv hConj hInm hIty hLctx hNgenKf
                              hEnv0 hTc0 hInv0 hSp0 hMatch0 hMeta0 hTdNg0
                              (fun mx0 hLhX => hInmCell mx0 hLhX _ _ ⟨rfl, rfl⟩)
                              (fun mx0 hLhX => hItyCell mx0 hLhX _ _ ⟨rfl, rfl⟩) hcap4952 hstFit
                              hstNone huK hdK hmKeep huR huW hmLo hmHi hmRest0 hDisjLo hDisjHi
                              hSub16 h16

public section

/-- **Strengthened Header Walk (`v2ObsWire_header_walk_decl`):**
lifts `V2IndObsWireEntryInv` → `V2IndObsWireSt0` via `v2Obs_header_walk_decl` + read-only/frame
env-slot & `lkKernelFreshName`/`td.ngPfx` preservation (`ZERO` duplication of `V2IndObsSt0`!). -/
theorem v2ObsWire_header_walk_decl {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    {m : Mem 64} {Q : Post [i32]} {PRes : Prop}
    (hCal : V2IndObsHeaderCallees Γc)
    (hNgenKf : Γc.Has "lk_ngen_init_kernel_fresh" v2ObsWireNgenInitKfSpec)
    (hEntry : V2IndObsWireEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPipeExt : ∀ (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType) (m43 : Mem 64),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      lps.Nodup → V2IndObsWireSt0 env lkenv rt pool st lps lkIt m43 →
      v2AdPipeline Γc st rt envRaw outErr Q m43 →
      v2AdPipeline Γc st rt envRaw outErr
        (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m43)
    (hPre : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) (fun _ _ _ _ => False) := by
  let Γ' := ws02_hdrEnv Γc rt pool envRaw lkenv
  have hPre' := ws02_header_lift_to_hdrEnv hCal hNgenKf hEntry hPre
  have hRes' := v2Obs_header_walk_decl (ws02_hdrEnv_callees hCal) hEntry.1
    (fun st lps lkIt m43 hDecl hNd hSt0 hPipe' => by
      obtain ⟨np, hDeclEq⟩ := hDecl
      unfold v2AdPipeline at hPipe' ⊢
      obtain ⟨Qp, hQp', hkp'⟩ := hPipe'
      dsimp only [Γ', ws02_hdrEnv] at hQp'; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hQp'
      obtain ⟨⟨stRaw1, pfx1, H1, ext1, ed1, td1, Re1, Rt1, Rc1, hCells1, hLh1, hEnv1, hTc1,
        hEd1, hTd1, hMatch1, hMeta1, hPfxKf1, hTdNg1⟩, hQp⟩ := hQp'
      have hPipeReal : v2AdPipeline Γc st rt envRaw outErr Q m43 :=
        ⟨Qp, hQp, fun r m1 hp =>
          ws02_v2AdStage2_mono (fun f as bs xs' m0 Q0 X0 _ =>
            ws02_hdrEnv_sub Γc rt pool envRaw lkenv f as bs xs' m0 Q0 X0) (hkp' r m1 hp)⟩
      have hWireSt0 : V2IndObsWireSt0 env lkenv rt pool st lps lkIt m43 :=
        ⟨hSt0, hEntry.2.1 lps np lkIt hDeclEq,
         fun envRaw' H0 ext0 ed0 R_ed R_e hCell hLh0 hEnv0 hEd0 => by
          have hEq : envRaw' = envRaw :=
            Option.some.inj ((loadVal_cell64 hCell).symm.trans (loadVal_cell64 (by fperm hCells1)))
          subst hEq
          have ⟨hQi, hTl⟩ := v2ObsWire_mem_envMeta_eq hEnv1 hEnv0 hEd1 hEd0
          exact ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh1 hLh0 hEnv1 hEnv0 hEd1 hEd0 hMatch1,
            by unfold v2ObsEnvMetaMatch; rw [← hQi, ← hTl]; exact hMeta1⟩,
         fun envRaw' stRaw' ngPfx' H0 ext0 td0 R_td R_c hCell hLh0 hTc0 hTd0 => by
          have hEqE : envRaw' = envRaw :=
            Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
              (loadVal_cell64 (by fperm hCells1)))
          have hEqP : ngPfx' = pfx1 :=
            Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
              (loadVal_cell64 (by fperm hCells1)))
          have hEqS : stRaw' = stRaw1 :=
            Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
              (loadVal_cell64 (by fperm hCells1)))
          subst hEqE; subst hEqP; subst hEqS
          refine ⟨fun pfxNm hPfx0 => v2ObsWire_liveHeapInv_name_det hLh0 hLh1 hPfx0 hPfxKf1,
            fun tdPfxNm hTdNm0 => ?_⟩
          have hNgEq := v2ObsWire_mem_tdNgPfx_eq hTd1 hTd0
          obtain ⟨nm1, _, hTdNm1⟩ := hTc1.2.2.1
          have hEq := v2ObsWire_liveHeapInv_name_det hLh0 hLh1 hTdNm0 (hNgEq ▸ hTdNm1)
          exact hEq ▸ hTdNg1 nm1 hTdNm1⟩
      obtain ⟨Qout, hQout, hkout⟩ := hPipeExt st lps lkIt m43 ⟨np, hDeclEq⟩ hNd hWireSt0 hPipeReal
      refine ⟨Qout, ?_, fun r m1 hp =>
        ws02_v2AdStage2_mono (fun f as bs xs' m0 Q0 X0 hne h => by
          dsimp only [Γ', ws02_hdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h)
          (hkout r m1 hp)⟩
      dsimp only [Γ', ws02_hdrEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨⟨stRaw1, pfx1, H1, ext1, ed1, td1, Re1, Rt1, Rc1, hCells1, hLh1, hEnv1, hTc1,
        hEd1, hTd1, hMatch1, hMeta1, hPfxKf1, hTdNg1⟩, hQout⟩) hPre'
  exact ws02_v2AdAddInd_mono (ws02_hdrEnv_sub Γc rt pool envRaw lkenv) hRes'

end

/-! ## 2. Stage-2 Walk (`V2IndObsWireSt1 → V2IndObsWireSt2`) -/

public section

/-- **Strengthened Stage-2 Walk (`v2ObsWire_stage2_check_flags_and_elim`):**
lifts `V2IndObsWireSt1` → `v2Stage2CheckOk ∧ (lkIt.hasLargeElim = false → lkIt.isK = false) ∧
V2IndObsWireSt2` via `v2Obs_stage2_full_of_mr171` + `lkV2IndCheckFlagsSpec` (`0` env/lctx/TC
mutations!). -/
theorem v2ObsWire_stage2_check_flags_and_elim {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {m1 : Mem 64} {Q1 : Post [i32]} {Γc : Env}
    (hCal2 : V2IndObsStage2Callees Γc)
    (h1Ok : v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd)
    (hSt1 : V2IndObsWireSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
    (hQ1 : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q1 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun r m2 => Q1 r m2 ∧ (r.1 = 0#32 →
        ∃ isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB,
          v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
            isNotZeroB ∧
          V2IndObsWireSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
            isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2))
      (fun _ _ _ _ => False) := by
  have hMain := v2Obs_stage2_full_of_mr171 hCal2 h1Ok hSt1.1 hQ1
  obtain ⟨hLpsNd, _, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', isNz, isImp0, isK0, hasPrj0, hasEta0,
    hasLE0, isRec0, tmpErr', par', ta, seen0, added0, idx0, min0, H1, ext1, ed1, td1, lctxN',
    pfxNm, uRes, parFids, Δpar, rest, F, h1⟩ := hSt1.1
  rcases h1 with ⟨_, _, _, _, _, hncEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hLps1, hLpsR1, hIndT1, _, hIndNm1, hIndNmR1, _, _, hCtors1, hCtorsR1, hPfx1, _, _, _, _, _,
    hRl1, hRlR1, _, _, _, _, _, _, _, _, _, hPre1, _, _⟩
  let Rown := bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest
  let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
  let Rall := bagAdd td1.bag (bagAdd ed1.bag Rkeep)
  have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
  have hLh1 : LkLiveHeapInv rt H1 m1 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have ⟨hSlot1, hCd1, hVer1, hMeta1, hFd1⟩ :=
    hSt1.2.2.1 envRaw stRaw lh' H1 ext1 ed1 td1 lctxN' _ _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm1; fperm hm1)
    hLh1 hPre1.2.2.2.1 hPre1.2.2.2.2.2.2.2.1
    (by unfold v2IndTcSliceMem at hm1; fperm hm1) (by unfold v2IndTcSliceMem at hm1; fperm hm1)
  have hPfxKf1 : LiveNameIn H1 ngPfx lkKernelFreshName :=
    (hSt1.2.2.2 envRaw stRaw lh' ngPfx H1 ext1 td1 lctxN' _ _
      (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem v2IndPosExtraMem
            sfNameGenMem at hm1; fperm hm1)
      hLh1 hPre1.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.1 (by unfold v2IndTcSliceMem at hm1; fperm hm1)).1
      pfxNm hPfx1 ▸ hPfx1
  have hTdNg1 : v2ObsTdNgenFresh lkKernelFreshName H1 lctxN' td1 :=
    (hSt1.2.2.2 envRaw stRaw lh' ngPfx H1 ext1 td1 lctxN' _ _
      (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem v2IndPosExtraMem
            sfNameGenMem at hm1; fperm hm1)
      hLh1 hPre1.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.1 (by unfold v2IndTcSliceMem at hm1; fperm hm1)).2
  let Frest := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
    sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 104#64) ic' ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
    array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lv' ⋆ cell64 (st + 128#64) rn' ⋆
    cell64 (st + 208#64) nparams ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F ⋆
    td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed1.mem (H1, ext1) envRaw
  have hFrCf : LkExtFramed ext1 (v2CfSliceMem st rt pool lparams nparams indType indName ctors
      nctors rl' 0#64 isNz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 nindices Frest) :=
    fun q c hq mx hmx => hPre1.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
      unfold v2CfSliceMem Frest at hmx; fperm hmx)
  have hSubAll : ∀ p, HeapReach H1 (rcSupp Rkeep) p → HeapReach H1 (rcSupp Rall) p := fun _ =>
    heapReach_mono_roots fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega
  have hSafe2 : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun _ m2 =>
        (∀ envRaw' stRaw' lh2 H2 ext2 ed2 (td2 : LkDecodeTcStateData) lctxN2 R_c R_e R_t,
          (cell64 (st + 16#64) envRaw' ⋆ cell64 (st + 168#64) lh2 ⋆
           cell64 (st + 4912#64) stRaw' ⋆ R_c) m2 →
          LkLiveHeapInv rt H2 m2 → sfSafeEnvInv (H2, ext2) envRaw' ed2 →
          LiveLctxChainMemSafe H2 lctxN2 lh2 →
          (ed2.mem (H2, ext2) envRaw' ⋆ R_e) m2 →
          (td2.mem (H2, ext2) stRaw' rt pool envRaw' ⋆ R_t) m2 →
          v2ObsEnvSlotsMatch H2 ed2 lkenv ∧ v2ObsLctxAllCdeclNoLet H2 lctxN2 ∧
          td2.envVer = lkTcEnvVerTag envRaw' ed2.ver ∧ v2ObsEnvMetaMatch ed2 lkenv ∧
          v2ObsLctxAllForallDom lkIt.type H2 lctxN2) ∧
        (∀ envRaw' stRaw' lh2 ngPfx2 H2 ext2 td2 lctxN2 R_c R_t,
          (cell64 (st + 16#64) envRaw' ⋆ cell64 (st + 168#64) lh2 ⋆
           cell64 (st + 192#64) ngPfx2 ⋆ cell64 (st + 4912#64) stRaw' ⋆ R_c) m2 →
          LkLiveHeapInv rt H2 m2 → sfSafeTcInv (H2, ext2) stRaw' envRaw' td2 →
          LiveLctxChainMemSafe H2 lctxN2 lh2 →
          (td2.mem (H2, ext2) stRaw' rt pool envRaw' ⋆ R_t) m2 →
          (∀ pfxNm2, LiveNameIn H2 ngPfx2 pfxNm2 → pfxNm2 = lkKernelFreshName) ∧
          v2ObsTdNgenFresh lkKernelFreshName H2 lctxN2 td2))
        (fun _ _ _ _ => False) := by
    apply hCal2.2.2.1
    refine ⟨rt, pool, lparams, nparams, indType, indName, ctors, nctors, rl', isNz, isImp0, isK0,
      hasPrj0, hasEta0, hasLE0, isRec0, nindices, H1, ext1, Rall, lps, lkIt, lkIt.name, uRes,
      Frest, hLpsNd, hncEq, hLps1, hSubAll _ hLpsR1, hIndT1, hIndNm1, hSubAll _ hIndNmR1,
      hCtors1, hSubAll _ hCtorsR1, hRl1, hSubAll _ hRlR1, hPre1.2.2.2.2.2.2.2.2.1, hFrCf,
      (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm1
          unfold v2CfSliceMem Frest; fperm hm1),
      fun _ _ _ _ _ _ _ _ H' m2 hLe12 hInv2 _ hm2 => ?_⟩
    have hLeE : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed1.bag Rkeep))) H1 H' :=
      hLe12.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega
    have hLeEd : LkHeapLeOn (HeapReach H1 (rcSupp ed1.bag)) H1 H' :=
      hLeE.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hLh' : LkLiveHeapInv rt H' m2 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv2.1.2.2.2.2.2.1
    have hEnv' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre1.2.2.2.1
      (lkDecodePreservesOn_of_heapLeOn hLeEd (fun _ _ _ h => h)) hInv2.1.1
    have hLhR1 : lh' ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed1.bag Rkeep)) lh' := fun hne => by
      cases hPre1.2.2.2.2.2.2.2.1 with
      | nil => exact absurd rfl hne
      | cons _ hc _ _ =>
        exact TwoZoneReach.root (by
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
          simp only [bagSingle, ↓reduceIte]; omega)
    have hLctx' : LiveLctxChainMemSafe H' lctxN' lh' := by
      have hLc1 := hPre1.2.2.2.2.2.2.2.1
      cases hLc1 with
      | nil => exact .nil
      | cons hnin hc hent htl =>
        exact UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on hLeE (heapClosed_reach H1 _)
          (hLhR1 (by intro h1; rw [h1] at hc; exact absurd hc.2.1 (by decide)))
          (.cons hnin hc hent htl)
    have hSlot' := v2Obs_envSlotsMatch_mono (R := Rkeep) hPre1.2.2.2.1 hInv2.1.1 hLeE hSlot1
    have hCd' := v2Obs_lctxAllCdeclNoLet_mono hLeE hPre1.2.2.2.2.2.2.2.1 hLhR1 hCd1
    have hFd' := v2Obs_lctxAllForallDom_mono hLeE hPre1.2.2.2.2.2.2.2.1 hLhR1 hFd1
    have hmEd' : (ed1.mem (H', ext1) envRaw ⋆ _) m2 :=
      sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H'))
        (by unfold v2CfSliceMem Frest at hm2; fperm hm2 : (ed1.mem (H1, ext1) envRaw ⋆ _) m2)
    have hmTd' : (td1.mem (H', ext1) stRaw rt pool envRaw ⋆ _) m2 :=
      sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H'))
        (by unfold v2CfSliceMem Frest at hm2; fperm hm2 :
          (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ _) m2)
    have hPfxKf' : LiveNameIn H' ngPfx lkKernelFreshName :=
      liveNameIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfxKf1
        simp only [Rall, Rkeep, Rown, v2CtOwnedBag, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne,
          bagSingle, ↓reduceIte]; omega)) hPfxKf1
    have hTdNg' : v2ObsTdNgenFresh lkKernelFreshName H' lctxN' td1 :=
      v2ObsWire_tdNgenFresh_mono (R := bagAdd ed1.bag Rown) hPre1.2.2.2.2.2.2.2.1
        (hLe12.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rall, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hTdNg1
    refine ⟨?_, ?_⟩
    · intro envRaw' stRaw' lh2 H2 ext2 ed2 td2 lctxN2 R_c R_e R_t hCell hLh2 hEnv2 hLc2 hEd2 hTd2
      have hEqEnv : envRaw' = envRaw :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold v2CfSliceMem Frest at hm2; fperm hm2)))
      have hEqLh : lh2 = lh' :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold v2CfSliceMem Frest sfLocalCtxMem at hm2; fperm hm2)))
      have hEqSt : stRaw' = stRaw :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold v2CfSliceMem Frest sfCtxMem at hm2; fperm hm2)))
      subst hEqEnv; subst hEqLh; subst hEqSt
      have hEdEq := v2ObsWire_mem_envData_eq hEnv' hEnv2 hmEd' hEd2
      have ⟨hQi, hTl⟩ := v2ObsWire_mem_envMeta_eq hEnv' hEnv2 hmEd' hEd2
      have hTdEq := v2ObsWire_mem_tdEnvVer_eq hmTd' hTd2
      exact ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh' hLh2 hEnv' hEnv2 hmEd' hEd2 hSlot',
        (v2ObsWire_mem_lctxAllCdeclNoLet_transfer hLh' hLh2 hLctx' hLc2 hCd').2,
        by rw [← hTdEq, ← hEdEq.2.2.1]; exact hVer1,
        by unfold v2ObsEnvMetaMatch; rw [← hQi, ← hTl]; exact hMeta1,
        (v2ObsWire_mem_lctxAllForallDom_transfer hLh' hLh2 hLctx' hLc2 hFd').2⟩
    · intro envRaw' stRaw' lh2 ngPfx2 H2 ext2 td2 lctxN2 R_c R_t hCell hLh2 hTc2 hLc2 hTd2
      have hEqEnv : envRaw' = envRaw :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold v2CfSliceMem Frest at hm2; fperm hm2)))
      have hEqLh : lh2 = lh' :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold v2CfSliceMem Frest sfLocalCtxMem at hm2; fperm hm2)))
      have hEqNg : ngPfx2 = ngPfx :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold v2CfSliceMem Frest sfNameGenMem at hm2; fperm hm2)))
      have hEqSt : stRaw' = stRaw :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold v2CfSliceMem Frest sfCtxMem at hm2; fperm hm2)))
      subst hEqEnv; subst hEqLh; subst hEqNg; subst hEqSt
      exact ⟨fun pfxNm2 hNm2 => v2ObsWire_liveHeapInv_name_det hLh2 hLh' hNm2 hPfxKf',
        v2ObsWire_mem_tdNgenFresh_transfer hLh' hLh2 hTc2 hLctx' hLc2 hmTd' hTd2 hTdNg'⟩
  exact hCal2.1 _ _ _ _ _ _ _ _
    (fun r m2 ⟨⟨hq, hSt2⟩, hTr⟩ => ⟨hq, fun h0 => by
      obtain ⟨a, b, c, d, e, f, g, h2Ok, hFull⟩ := hSt2 h0
      exact ⟨a, b, c, d, e, f, g, h2Ok, hFull, hSt1.2.1, hTr⟩⟩)
    (hCal2.2.1 hMain hSafe2)

end

#assert_std3 v2ObsWire_header_walk_decl
#assert_std3 v2ObsWire_stage2_check_flags_and_elim

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStages02
