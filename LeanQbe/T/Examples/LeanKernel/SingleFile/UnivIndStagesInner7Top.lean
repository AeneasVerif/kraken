/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanBlk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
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
# Wave-E6 Inductive Inner Stages Top-Level Reduction (`SingleFile/UnivIndStagesInner7Top`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
assembly wiring real compiled **Stage 0 (`lk_ind_state_new`)**, **Stage 4
(`lk_ind_init_k_target`)**, **Stage 5 (`lk_ind_check_large_elim`)**, **Stage 6
(`lk_ind_init_elim_level`)**, and **Stage 13 (`lk_env_update_clean_induct_block` in
`sfCanonΓL1 lkSfRtLiveMod ro`)** to reduce MR 99's `SfIndCoreStagesInner7` to ONLY the remaining
mutating C0 loop stages (`Stages 2, 3, 7, 8, 9, 10, 11, 12` in `SfIndCoreRemLoops7`):

1. **Stage 0 (`sfIndStage0_stateNew_compiled`)**: walks real compiled `lkIndStateNewSpec` on
   `lkIndPreK 13` through empty-`MultiHeapInv` OOM short-circuit, `lkIndStateNew_init288_compiled`
   (`288`-byte alloc/init + OOM `self = 0#64`), `lkIndMkAsciiName_frame_pres` (preserving
   `sfIndStateNewPinMem` + OOM `pfx = 0#64`), and extracts Stage 0's `pool`/`env` pin via
   `sfIndStateNewPinMem_pool_env`; caller-supplied `hMid` propagates `sfIndStateNewPinMem` across
   `lk_ngen_init`/`lk_dec`/`lk_decl_induct_types`/`lkIndStateNewTypesLoop`/`lkIndStateNewTail`
   (`StateNew.lkIndStateNewTail_pin_compiled` is provided as a standalone building block).
2. **Stage 4 (`sfIndStage4_initKTarget_inner`)**: walks `lkIndInitKTargetSpec` via `#71`'s
   `sfInd_kTargetSpec_sound`, discharging `cell (self + 124) 0#32 ∨ vd.IsKTarget` (paired with
   `rem_loops`'s `LoopInv 4` carry wrapper).
3. **Stage 5 (`sfIndStage5_largeElim_inner`)**: walks read-only `lkIndCheckLargeElimSpec`
   (`m5 = m4` on every branch!) via `#71`'s `sfInd_largeElimSpec_sound`, automatically plugging
   Stage 4's K-target disjunction into `hKTgt` to discharge `hasLE ≠ 0#32 → vd.CanLargeElim` with
   ZERO Stage-5 transition hypothesis in `rem_loops`!
4. **Stage 6 (`sfIndStage6_initElimLevel_inner`)**: walks `lkIndInitElimLevelSpec` on
   `lkIndPreK 34` (`lk_ind_mk_u_name`, `lk_name_append_index_after`) using Stage 5's
   `CanLargeElim` + `lkIndPickElimNamePure_fresh` + `lkIndRecLParams_nodup` (paired with
   `rem_loops`'s `LoopInv 6` carry wrapper).
5. **Stage 13 (`sfCanonΓL1_empty_conj`, `sfIndStage13_cleanInductBlock_conj_compiled`)**:
   proves `sfCanonΓL1 lkSfRtLiveMod RoState.empty` is unconditionally conjunctive on EVERY function
   in `lkSfRtLiveMod` (`0` `t_kernel_rfl`, `<= std3`) and directly conjoins ANY caller
   postcondition `Q12` with real compiled `sfCanonΓL1_has_env_update_clean_induct_block_safe`!
6. **Reduced Remaining-Loops Bundle (`SfIndCoreRemLoops7`) & Reduction Capstones**:
   `sfIndCoreStagesInner7_of_remLoops7`, `sfIndCoreEntryFaithful_of_remLoops7`,
   `addIndFaithfulB7_of_remLoops7`, and `sfIndPhase1CompiledBridge7_of_remLoops7` assemble MR 99's
   full `SfIndCoreStagesInner7` / `AddIndFaithfulB7` / `SfIndPhase1CompiledBridge7` on
   `Γext := sfCanonΓL1 lkSfRtLiveMod RoState.empty` (for ARBITRARY `Ψ`, `ro`) from the remaining
   mutating C0 loop stages (`Stages 2, 3, 7–12`), Stage-0 `hMid`, `LoopInv 4`/`LoopInv 6` carry
   wrappers, and data-invariant bridges! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Top

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
  (lkCps lkCps_mono SpecMono lkIncSpec_mono lkDecCoreSpec_mono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6 hiding cCall cCall0 cCall1 cDec mRd64 mWr64
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanBlk
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1 lkIndPreK

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesInner7Top leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty5" => ([i64, i64, i64, i64, i64] : List Ty)

private theorem cCall_mono_t {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k1 k2 : Post bs} {m : Mem 64} (h : cCall Γc f as bs xs k1 m)
    (hi : ∀ r m', k1 r m' → k2 r m') : cCall Γc f as bs xs k2 m := by
  rcases h with ⟨Q', hc, hQ⟩; exact ⟨Q', hc, fun r m' hq => hi r m' (hQ r m' hq)⟩

private theorem cCall0_mono_t {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64} (h : cCall0 Γc f as xs k1 m)
    (hi : ∀ m', k1 m' → k2 m') : cCall0 Γc f as xs k2 m :=
  cCall_mono_t h fun () m' h1 => hi m' h1

private theorem cCall1_mono_t {Γc : Env} {f : Sym} {as : List Ty} {t : Ty} {xs : Tup Val as}
    {k1 k2 : Val t → Mem 64 → Prop} {m : Mem 64} (h : cCall1 Γc f as t xs k1 m)
    (hi : ∀ r m', k1 r m' → k2 r m') : cCall1 Γc f as t xs k2 m :=
  cCall_mono_t h fun ⟨r, ⟨⟩⟩ m' h1 => hi r m' h1

private theorem lkIndStateNewTypesLoop_mono_t {Γc : Env} {rt st : BitVec 64}
    {Q1 Q2 : Post ty1} {K1 K2 : Mem 64 → Prop}
    (hQ : ∀ r m', Q1 r m' → Q2 r m') (hK : ∀ m', K1 m' → K2 m') :
    ∀ (n : Nat) (ts : BitVec 64) (m : Mem 64),
      lkIndStateNewTypesLoop Γc rt st Q1 K1 n ts m →
      lkIndStateNewTypesLoop Γc rt st Q2 K2 n ts m
  | 0, _, _, ⟨hs, hk⟩ => ⟨hs, hK _ hk⟩
  | n + 1, _, _, ⟨h1, h2, hHd⟩ =>
    ⟨h1, h2, cCall1_mono_t hHd fun _ _ hP => cCall1_mono_t hP fun ok m1 hbr => by
      by_cases h0 : ok = 0#32
      · rw [ite_eq_left h0] at hbr ⊢
        exact cCall0_mono_t hbr fun m2 hq => hQ (0#64, ()) m2 hq
      · rw [ite_eq_right h0] at hbr ⊢
        exact cCall1_mono_t hbr fun nxt m2 hrec =>
          lkIndStateNewTypesLoop_mono_t hQ hK n nxt m2 hrec⟩

private theorem lkIndPre34_mkUName_mono {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} :
    SpecMono (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1) := by
  rintro ⟨rt, ⟨⟩⟩ m Q1 Q2 _ _ ⟨Qa, hc, hQa⟩ hi
  exact ⟨Qa, hc, fun r m' ha => hi r m' (hQa r m' ha)⟩

private theorem lkIndPre34_appendIdx_mono {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} :
    SpecMono (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro)
      "lk_name_append_index_after" ty3 ty1) := by
  rintro ⟨rt, nm, idx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨Qa, hc, hQa⟩ hi
  exact ⟨Qa, hc, fun r m' ha => hi r m' (hQa r m' ha)⟩

mutual
private theorem wpRoInd_empty_iff_wp {Γ : Env} {rs : List Ty}
    {e : Expr Val Cont rs} (Q : Post rs) (X : XPost) (m : Mem 64) :
    wpRoInd RoState.empty Γ sfBotCodeSpec Q X e m ↔ wp Γ Q X e m := by
  cases e with
  | let_ op k =>
    simp only [wpRoInd, wp]
    exact ⟨fun h => OpCode.wp_mono _ _ (fun r hr => (wpRoInd_empty_iff_wp Q X m).mp hr) h,
           fun h => OpCode.wp_mono _ _ (fun r hr => (wpRoInd_empty_iff_wp Q X m).mpr hr) h⟩
  | roAddr _ _ =>
    simp [wpRoInd, wp, RoState.empty]
  | fnAddr _ _ =>
    simp [wpRoInd, wp, RoState.empty]
  | load _ _ _ =>
    simp only [wpRoInd, wp, RoState.empty, roLoadMem_empty]
    exact exists_congr fun v => and_congr_right fun _ => wpRoInd_empty_iff_wp Q X m
  | store _ _ _ =>
    simp only [wpRoInd, wp]
    exact and_congr_right fun _ => wpRoInd_empty_iff_wp Q X _
  | call _ _ _ _ =>
    simp only [wpRoInd, wp]
    exact exists_congr fun P => exists_congr fun E =>
      and_congr_right fun _ => and_congr_left fun _ =>
        forall₂_congr fun r m' => imp_congr_right fun _ => wpRoInd_empty_iff_wp Q X m'
  | callTable _ _ _ _ =>
    simp only [wpRoInd, wp]
    exact exists_congr fun f => and_congr_right fun _ =>
      exists_congr fun P => exists_congr fun E =>
        and_congr_right fun _ => and_congr_left fun _ =>
          forall₂_congr fun r m' => imp_congr_right fun _ => wpRoInd_empty_iff_wp Q X m'
  | callInd _ _ _ =>
    simp only [wpRoInd, wp, sfBotCodeSpec]
    exact ⟨fun ⟨_, _, h, _, _⟩ => False.elim h, fun h => False.elim h⟩
  | stackalloc sz al body k =>
    simp only [wpRoInd, wp, RoState.empty]
    refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun bs =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    have hdisj : (bs.At p).inter (∅ : Mem 64) = ∅ := by ext k; simp
    constructor
    · intro h m_all hm_all done hdone
      have hdone' : ∀ res m_out,
          (∃ m', (Eq m' ⋆ region p sz) m_out ∧
            wpRoInd RoState.empty Γ sfBotCodeSpec Q X (k res) m') →
          done res m_out := fun res m_out ⟨m', hm', hw⟩ =>
        hdone res m_out ⟨m', hm', (wpRoInd_empty_iff_wp Q X m').mp hw⟩
      exact (wpRoInd_empty_iff_wp _ _ m_all).mp (h hdisj m_all hm_all done hdone')
    · intro h _ m_all hm_all done hdone
      have hdone' : ∀ res m_out,
          (∃ m', (Eq m' ⋆ region p sz) m_out ∧ wp Γ Q X (k res) m') → done res m_out :=
        fun res m_out ⟨m', hm', hw⟩ =>
          hdone res m_out ⟨m', hm', (wpRoInd_empty_iff_wp Q X m').mpr hw⟩
      exact (wpRoInd_empty_iff_wp _ _ m_all).mpr (h m_all hm_all done hdone')
  | jnz _ _ _ =>
    simp only [wpRoInd, wp]
    exact and_congr (imp_congr_right fun _ => wpRoInd_empty_iff_wp Q X m)
      (imp_congr_right fun _ => wpRoInd_empty_iff_wp Q X m)
  | jump _ _ => rfl
  | ret _ => rfl
  | exit _ _ => rfl
  | hlt => rfl
  | group bodies k =>
    simp only [wpRoInd, wp]
    exact forall_congr' fun Js =>
      imp_congr (closedRoInd_empty_iff_closed (bodies Js) Q X Js)
        (wpRoInd_empty_iff_wp Q X m)

private theorem closedRoInd_empty_iff_closed {Γ : Env} {rs : List Ty}
    {sig : List (List Ty)} (bs : Blocks Val Cont rs sig)
    (Q : Post rs) (X : XPost) (Js : Tup Cont sig) :
    ClosedRoInd RoState.empty Γ sfBotCodeSpec Q X bs Js ↔ Closed Γ Q X bs Js := by
  cases bs with
  | nil => rfl
  | cons b bs' =>
    simp only [ClosedRoInd, Closed]
    exact and_congr (forall₂_congr fun xs m' => imp_congr_left (wpRoInd_empty_iff_wp Q X m'))
      (closedRoInd_empty_iff_closed bs' Q X Js.2)
end

private theorem func_wpRoInd_empty_iff_wp {Γ : Env} {as rs : List Ty} {f : Func as rs}
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.wpRoInd RoState.empty Γ sfBotCodeSpec f xs m Q X ↔ Func.wp Γ f xs m Q X :=
  wpRoInd_empty_iff_wp Q X m

private theorem foldFnEnv_empty_conj (fns : List Fn) :
    ∀ (Γ₀ : Env),
      (∀ f ∈ fns, f.Wf) →
      (∀ g a b xs m Q X1 X2, Γ₀ g a b xs m Q X1 → Γ₀ g a b xs m Q X2) →
      (∀ g a b xs m Q1 Q2 X1 X2, Γ₀ g a b xs m Q1 X1 → Γ₀ g a b xs m Q2 X2 →
        Γ₀ g a b xs m (fun r m' => Q1 r m' ∧ Q2 r m')
          (fun h cs ys m' => X1 h cs ys m' ∧ X2 h cs ys m')) →
      ∀ g a b xs m Q1 Q2 X1 X2 X3,
        foldFnEnv RoState.empty sfBotCodeSpec Γ₀ fns g a b xs m Q1 X1 →
        foldFnEnv RoState.empty sfBotCodeSpec Γ₀ fns g a b xs m Q2 X2 →
        foldFnEnv RoState.empty sfBotCodeSpec Γ₀ fns g a b xs m (fun r m' => Q1 r m' ∧ Q2 r m')
          X3 := by
  induction fns with
  | nil =>
    intro Γ₀ _ hxf h0 g a b xs m Q1 Q2 _ _ _ h1 h2
    exact hxf _ _ _ _ _ _ _ _
      (h0 g a b xs m Q1 Q2 (fun _ _ _ _ => False) (fun _ _ _ _ => False) h1 h2)
  | cons f fs ih =>
    intro Γ₀ hall hxf h0
    have hwfF := hall f (List.mem_cons_self ..)
    refine ih (extendFnEnv RoState.empty sfBotCodeSpec Γ₀ f)
      (fun g hg => hall g (List.mem_cons_of_mem _ hg))
      (fun g a b xs m Q _ _ h => h) ?_
    intro g a b xs m Q1 Q2 _ _ h1 h2
    dsimp only [extendFnEnv] at h1 h2 ⊢
    by_cases he : g = f.name
    · rw [ite_eq_left he] at h1 h2 ⊢
      rcases h1 with ⟨rfl, rfl, hw1⟩; rcases h2 with ⟨_, _, hw2⟩
      have hw1' := (func_wpRoInd_empty_iff_wp _ _ _ _).mp hw1
      have hw2' := (func_wpRoInd_empty_iff_wp _ _ _ _).mp hw2
      have hconj := func_wp_conj_of_env h0 hwfF hw1' hw2'
      have hconj' := wp_mono (fun _ _ h => h) (fun _ _ _ _ h => h.1) _ _ hconj
      exact ⟨rfl, rfl, (func_wpRoInd_empty_iff_wp _ _ _ _).mpr hconj'⟩
    · rw [ite_eq_right he] at h1 h2 ⊢
      exact hxf _ _ _ _ _ _ _ _
        (h0 g a b xs m Q1 Q2 (fun _ _ _ _ => False) (fun _ _ _ _ => False) h1 h2)

private theorem mRd64_mono_t {a : BitVec 64} {K1 K2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : mRd64 a K1 m) (hi : ∀ v m', K1 v m' → K2 v m') : mRd64 a K2 m := by
  rcases h with ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, hi v m hk⟩

private theorem mWr64_mono_t {a v : BitVec 64} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : mWr64 a v K1 m) (hi : ∀ m', K1 m' → K2 m') : mWr64 a v K2 m := by
  rcases h with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi m' (hk m' hm')⟩

private theorem mWr8_mono_t {a : BitVec 64} {v : BitVec 8} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : mWr8 a v K1 m) (hi : ∀ m', K1 m' → K2 m') : mWr8 a v K2 m := by
  rcases h with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi m' (hk m' hm')⟩

private theorem mGuard64_mono_t {a : BitVec 64} {p : BitVec 64 → Prop} {K1 K2 : Mem 64 → Prop}
    {m : Mem 64} (h : mGuard64 a p K1 m) (hi : K1 m → K2 m) : mGuard64 a p K2 m := by
  rcases h with ⟨v, R, hm, hp, hk⟩; exact ⟨v, R, hm, hp, hi hk⟩

private theorem lkIndCheckLargeElimSpec_mono_t : SpecMono lkIndCheckLargeElimSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hasLE, isImpred, isNotZ, indSz, R0, hm0, hBr⟩ hi
  refine ⟨hasLE, isImpred, isNotZ, indSz, R0, hm0, ?_⟩
  by_cases h1 : hasLE = 0#32
  · rw [ite_eq_left h1] at hBr ⊢; exact hi _ _ hBr
  rw [ite_eq_right h1] at hBr ⊢
  by_cases h2 : isImpred ≠ 0#32
  · rw [ite_eq_left h2] at hBr ⊢; exact hi _ _ hBr
  rw [ite_eq_right h2] at hBr ⊢
  by_cases h3 : isNotZ ≠ 0#32
  · rw [ite_eq_left h3] at hBr ⊢; exact hi _ _ hBr
  rw [ite_eq_right h3] at hBr ⊢
  by_cases h4 : (1#64 : BitVec 64).ult indSz = true
  · rw [ite_eq_left h4] at hBr ⊢; exact hi _ _ hBr
  rw [ite_eq_right h4] at hBr ⊢
  rcases hBr with ⟨indData, it0, R1, hm1, ctors, Rf, hmCt, α, Elem, xs, hfit, hmem, hA⟩
  refine ⟨indData, it0, R1, hm1, ctors, Rf, hmCt, α, Elem, xs, hfit, hmem, ?_⟩
  dsimp only at hA ⊢
  by_cases hn0 : BitVec.ofNat 64 xs.length = 0#64
  · rw [ite_eq_left hn0] at hA ⊢; exact hi _ _ hA
  rw [ite_eq_right hn0] at hA ⊢
  by_cases hn1 : BitVec.ofNat 64 xs.length = 1#64
  · rw [ite_eq_left hn1] at hA ⊢
    rcases hA with ⟨ep, e0, kt, R2, hm2, hq⟩; exact ⟨ep, e0, kt, R2, hm2, hi _ _ hq⟩
  · rw [ite_eq_right hn1] at hA ⊢; exact hi _ _ hA

private theorem lkIndInitKTargetSpec_mono_t : SpecMono lkIndInitKTargetSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, np, rl, id0, isz, it0, ok0, k0, R, Rk0, hm, hmk, hk⟩ hi
  refine ⟨rt, np, rl, id0, isz, it0, ok0, k0, R, Rk0, hm, hmk, fun m1 hm1 => ?_⟩
  have h1 := hk m1 hm1
  by_cases hk0 : k0 = 0#8
  · rw [ite_eq_left hk0] at h1 ⊢
    rcases h1 with ⟨its, ks, Rarr, a1, a2, a3, a4, a5, a6, hq⟩
    exact ⟨its, ks, Rarr, a1, a2, a3, a4, a5, a6, hi _ _ hq⟩
  rw [ite_eq_right hk0] at h1 ⊢
  by_cases hsz : isz ≠ 1#64
  · rw [ite_eq_left hsz] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hsz] at h1 ⊢
  refine lkCps_mono lkLevelNormalizesToZeroSpec_mono2 h1 fun ⟨nz, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hnz2 : nz = 2#32
  · rw [ite_eq_left hnz2] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hnz2] at h2 ⊢
  by_cases hnz0 : nz = 0#32
  · rw [ite_eq_left hnz0] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hnz0] at h2 ⊢
  rcases h2 with ⟨it0', R2, hm2, ctors, Rf, hmCt, α, Elem, xs, hfit, hmem, h4⟩
  refine ⟨it0', R2, hm2, ctors, Rf, hmCt, α, Elem, xs, hfit, hmem, ?_⟩
  dsimp only at h4 ⊢
  by_cases hnc : BitVec.ofNat 64 xs.length ≠ 1#64
  · rw [ite_eq_left hnc] at h4 ⊢; exact hi _ _ h4
  rw [ite_eq_right hnc] at h4 ⊢
  rcases h4 with ⟨c0, Rc, hmC, ct0, Rct, hmCt0, arity, har, hnp5, hq5⟩
  exact ⟨c0, Rc, hmC, ct0, Rct, hmCt0, arity, har, hnp5, hi _ _ hq5⟩

private theorem lkIndInitElimLevelSpec_mono_t {S_mkU : Spec ty1 ty1} (hMkUM : SpecMono S_mkU)
    {S_app : Spec ty3 ty1} (hAppM : SpecMono S_app) :
    SpecMono (lkIndInitElimLevelSpec S_mkU S_app) := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hasLE, rt, R0, hm0, hBr⟩ hi
  refine ⟨hasLE, rt, R0, hm0, ?_⟩
  by_cases hle0 : hasLE = 0#32
  · rw [ite_eq_left hle0] at hBr ⊢; rcases hBr with ⟨oE, R1, hm1, hD⟩
    exact ⟨oE, R1, hm1, lkCps_mono lkDecCoreSpec_mono hD fun _ m2 ⟨o2, R2, hm2, hk⟩ =>
      ⟨o2, R2, hm2, fun m3 hm3 => hi _ _ (hk m3 hm3)⟩⟩
  rw [ite_eq_right hle0] at hBr ⊢
  refine lkCps_mono hMkUM hBr fun ⟨uB, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hu0 : uB = 0#64
  · rw [ite_eq_left hu0] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hu0] at h2 ⊢; rcases h2 with ⟨hR2, hInc⟩
  refine ⟨hR2, lkCps_mono lkIncSpec_mono hInc fun () m3 ⟨lps', hLp⟩ => ⟨lps', ?_⟩⟩
  have hLMono : ∀ (f : Nat) u idx k m' (Qa Qb : BitVec 64 → LkName → Mem 64 → Prop)
      (Oa Ob : Mem 64 → Prop),
      (∀ u n m'', Qa u n m'' → Qb u n m'') → (∀ m'', Oa m'' → Ob m'') →
      lkIndFreshElimLoop S_app st rt uB lps' (fun m' => ∃ Rk, (cell64 st rt ⋆ Rk) m')
        f u idx k m' Qa Oa →
      lkIndFreshElimLoop S_app st rt uB lps' (fun m' => ∃ Rk, (cell64 st rt ⋆ Rk) m')
        f u idx k m' Qb Ob := by
    intro f; induction f with
    | zero => intro _ _ _ _ _ _ _ _ _ _ h; exact False.elim h
    | succ f' ih =>
      intro u idx k m' Qa Qb Oa Ob hq ho ⟨hK, Na, lp, po, R, hm, hC, hD, hL, hU, hBr'⟩
      refine ⟨hK, Na, lp, po, R, hm, hC, hD, hL, hU, ?_⟩
      by_cases hm' : lps'.contains (lkIndElimCand k) = true
      · rw [ite_eq_left hm'] at hBr' ⊢; rcases hBr' with ⟨h1', h2', hA⟩
        refine ⟨h1', h2', lkCps_mono hAppM hA fun ⟨nu, ⟨⟩⟩ m4 h4 => ?_⟩
        dsimp only at h4 ⊢
        by_cases hnu : nu = 0#64
        · rw [ite_eq_left hnu] at h4 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h4 fun _ _ h5 =>
            lkCps_mono lkDecCoreSpec_mono h5 fun _ m6 => ho m6
        · rw [ite_eq_right hnu] at h4 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h4 fun _ m5 =>
            ih nu (idx + 1#64) (k + 1) m5 _ _ _ _ hq ho
      · rw [ite_eq_right hm'] at hBr' ⊢; exact hq _ _ _ hBr'
  refine hLMono _ _ _ _ _ _ _ _ _ (fun uF _ m4 ⟨hR4, hMp⟩ => ⟨hR4,
    lkCps_mono lkLevelMkParamSpec_mono2 hMp fun ⟨lvl, ⟨⟩⟩ m5 h5 => ?_⟩)
    (fun mO hO => hi _ _ hO) hLp
  dsimp only at h5 ⊢
  by_cases hl0 : lvl = 0#64
  · rw [ite_eq_left hl0] at h5 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h5 fun _ _ hq => hi _ _ hq
  · rw [ite_eq_right hl0] at h5 ⊢; rcases h5 with ⟨oE, R5, hm5, hDo⟩
    exact ⟨oE, R5, hm5, lkCps_mono lkDecCoreSpec_mono hDo fun _ m6 ⟨o6, R6, hm6, hA⟩ =>
      ⟨o6, R6, hm6, fun m7 hm7 => lkCps_mono lkDecCoreSpec_mono (hA m7 hm7) fun _ _ hq =>
        hi _ _ hq⟩⟩

public section

/-! ## 1. Stage 0: Compiled `lk_ind_state_new` Pin Walker on `lkIndPreK 13` -/

/-- Helper monotonicity on `lkIndStateNewTail` (for composing `lkIndStateNewTail_pin_compiled`
with Stage 0's `sfIndStage0_stateNew_compiled`). -/
theorem lkIndStateNewTail_mono_s7 {Γc : Env} {rt st : BitVec 64} {Q1 Q2 : Post ty1} {m : Mem 64}
    (h : lkIndStateNewTail Γc rt st Q1 m) (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkIndStateNewTail Γc rt st Q2 m := by
  dsimp only [lkIndStateNewTail] at h ⊢
  refine mRd64_mono_t h fun sz m0 hbr => ?_
  by_cases h0 : sz = 0#64
  · rw [ite_eq_left h0] at hbr ⊢; exact hi (st, ()) m0 hbr
  · rw [ite_eq_right h0] at hbr ⊢
    refine mRd64_mono_t hbr fun _ _ h1 => cCall1_mono_t h1 fun nraw _ h2 =>
      mRd64_mono_t h2 fun _ _ h3 => cCall1_mono_t h3 fun praw _ h4 =>
        mRd64_mono_t h4 fun _ _ h5 => cCall1_mono_t h5 fun eraw _ h6 =>
          mWr64_mono_t h6 fun _ h7 => mWr64_mono_t h7 fun _ h8 =>
            mWr64_mono_t h8 fun m6 h9 => ?_
    by_cases hoom : nraw = 0#64 ∨ praw = 0#64 ∨ eraw = 0#64
    · rw [ite_eq_left hoom] at h9 ⊢
      exact cCall0_mono_t h9 fun m7 hq7 => hi (0#64, ()) m7 hq7
    · rw [ite_eq_right hoom] at h9 ⊢
      rcases h9 with ⟨fuel, hZ⟩
      have hZMono : ∀ (f : Nat) (j : BitVec 64) (K1 K2 : Mem 64 → Prop) (mx : Mem 64),
          (∀ my, K1 my → K2 my) → lkIndStateNewZeroLoop st K1 f j mx →
          lkIndStateNewZeroLoop st K2 f j mx := by
        intro f; induction f with
        | zero => intro j K1 K2 mx hki hL; exact mGuard64_mono_t hL (hki _)
        | succ f ih =>
          intro j K1 K2 mx hki hL
          exact mGuard64_mono_t hL fun h1 => mRd64_mono_t h1 fun _ _ h2 =>
            mWr64_mono_t h2 fun _ h3 => mRd64_mono_t h3 fun _ _ h4 =>
              mWr8_mono_t h4 fun _ h5 => mRd64_mono_t h5 fun _ _ h6 =>
                mWr8_mono_t h6 fun _ h7 => ih _ K1 K2 _ hki h7
      exact ⟨fuel, hZMono fuel 0#64 _ _ m6 (fun my hq => hi (st, ()) my hq) hZ⟩

/-- **Stage 0 Compiled `lk_ind_state_new` Walker (`sfIndStage0_stateNew_compiled`)**:
walks real compiled `lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)` through empty-`MultiHeapInv` OOM
short-circuit (`self = 0#64`), `lkIndStateNew_init288_compiled` (allocating & initializing all
`288` bytes of `LkIndState` and discharging OOM `self = 0#64`), `lkIndMkAsciiName_frame_pres`
(preserving `sfIndStateNewPinMem` across `lk_ind_mk_ind_fresh_name` and discharging OOM
`pfx = 0#64`), and extracts Stage 0's `pool`/`env` pin via `sfIndStateNewPinMem_pool_env` on
every non-null `self ≠ 0#64`.

The explicit continuation `hMid` propagates `sfIndStateNewPinMem` and `Post0` across
`lk_ngen_init`, `lk_dec`, `lk_decl_induct_types`, `lkIndStateNewTypesLoop`, and
`lkIndStateNewTail` (`StateNew.lkIndStateNewTail_pin_compiled` is provided separately as a
standalone building block for the tail). -/
theorem sfIndStage0_stateNew_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr decl' nnested opsPtr : BitVec 64} {H : LkHeapMap} {OpsEnv : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post ty1}
    {Post0 PostOut : BitVec 64 → Mem 64 → Prop}
    (hCore : (LkLiveHeapExtCore rt H ⋆ OpsEnv) m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hMid : (¬ ∃ R, (MultiHeapInv rt [] AllocMap.empty ⋆ R) m) →
      ∀ (st lpsP npRaw pfx : BitVec 64) (_isU _saf : BitVec 32) (m2 : Mem 64),
      st ≠ 0#64 → pfx ≠ 0#64 →
      (∃ R, (sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆ R) m2) →
      cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ngen_init" ty2 (st + 32#64, pfx, ())
        (cDec (lkIndPreK 13 Γext Ψ ro) rt pfx <|
          cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_induct_types" ty1 i64 (decl', ())
            fun ts0 m3 => ∃ fuelT : Nat,
              lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st Q
                (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st Q) fuelT ts0 m3) m2 →
      cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ngen_init" ty2 (st + 32#64, pfx, ())
        (cDec (lkIndPreK 13 Γext Ψ ro) rt pfx <|
          cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_induct_types" ty1 i64 (decl', ())
            fun ts0 m3 => ∃ fuelT : Nat,
              lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st
                (fun (self, ()) mx => Q (self, ()) mx ∧
                  (self ≠ 0#64 →
                    (∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP
                      (lkUnbox npRaw) ⋆ R) mx) ∧ Post0 self mx))
                (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st
                  (fun (self, ()) mx => Q (self, ()) mx ∧
                    (self ≠ 0#64 →
                      (∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP
                        (lkUnbox npRaw) ⋆ R) mx) ∧ Post0 self mx)))
                fuelT ts0 m3) m2)
    (hOut : ∀ self m', self ≠ 0#64 →
      (∀ p R, (cell64 (self + 8#64) p ⋆ R) m' → p = pool) →
      (∀ e R, (cell64 (self + 16#64) e ⋆ R) m' → e = envPtr) →
      Post0 self m' → PostOut self m')
    (hSpec : lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
      (rt, pool, envPtr, decl', nnested, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
      (rt, pool, envPtr, decl', nnested, opsPtr, ()) m
      (fun (self, ()) m' => Q (self, ()) m' ∧ (self ≠ 0#64 → PostOut self m'))
      (fun _ _ _ _ => False) := by
  by_cases hEmp : ∃ R, (MultiHeapInv rt [] AllocMap.empty ⋆ R) m
  · rcases hEmp with ⟨Rmh, hmMh⟩
    dsimp only [lkIndStateNewSpec, Env.InductiveWp5.cMalloc, Env.InductiveWp5.cCall1,
      Env.InductiveWp5.cCall] at hSpec ⊢
    rcases hSpec with ⟨Qm, hMal, hQm⟩
    obtain ⟨Qm1, hMalS, hQm1⟩ := lkIndPre13_unwrap_malloc hMal
    rcases hMalS with ⟨regs, live, R, hmR, hCont⟩
    obtain ⟨mA1, mB1, hu1, hd1, hA1, _⟩ := sep_iff.mp hmMh
    obtain ⟨mA2, mB2, hu2, hd2, hA2, _⟩ := sep_iff.mp hmR
    have hNil : regs = [] := (multiHeapInv_det_split
      (sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hA1, rfl⟩)
      (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hA2, rfl⟩)).1.symm
    subst hNil
    refine ⟨fun (s, ()) m' => s = 0#64 ∧ Q (0#64, ()) m',
      lkIndPre13_enter_malloc ⟨[], live, R, hmR, fun p m' hres => ?_⟩,
      fun ⟨s, ⟨⟩⟩ m' ⟨hs, hq⟩ => by
        subst s; rw [ite_eq_left rfl]; exact ⟨hq, fun hne => absurd rfl hne⟩⟩
    rcases hres with ⟨rfl, hOom, hm'⟩ | ⟨regs', cap, hGeom, _, _, _, _, _, _, _, _, hm'⟩
    · have h0 := hQm (0#64, ()) m' (hQm1 (0#64, ()) m' (hCont 0#64 m' (Or.inl ⟨rfl, hOom, hm'⟩)))
      rw [ite_eq_left rfl] at h0; exact ⟨rfl, h0⟩
    · obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm'
      obtain ⟨_, _, _, _, ⟨_, _, _, hstLive, _⟩, _⟩ := sep_iff.mp hm1
      have hNil' : regs' = [] := List.eq_nil_of_length_eq_zero hGeom.1
      subst hNil'
      have hEq := congrFun hstLive p
      simp [multiLive, AllocMap.empty, AllocMap.insert] at hEq
  refine lkIndStateNew_init288_compiled hCore hOwn (fun st lpsP npRaw isU saf m1 hst _ _ _ hm1
      ⟨Qmk, hMk, hQmk⟩ => ?_) hSpec
  obtain ⟨Qmk1, hMkS, hQmk1⟩ := lkIndPre13_unwrap_mkIndFreshName hMk
  have hPinM1 : ∃ regs live rm R0, (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆ R0) m1 := by
    have hm1' : (LkLiveHeapExtCore rt H ⋆
        (lkIndState288Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lpsP (lkUnbox npRaw)
          isU saf nnested 1#64 1#64 0#32 0#32 1#64 1#64 0#64 0#64 0#64
          (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
          0#32 0#32 0#64 0#64 ⋆ (sfScratchPad 288#64 st ⋆ OpsEnv))) m1 := by
      fperm hm1
    obtain ⟨mC, mRest, hu, hd, hC, hRest⟩ := sep_iff.mp hm1'
    obtain ⟨regs1, live1, rm1, addrs1, ds1, dsCap, _, _, _, _, _, _, hCmem⟩ := hC
    obtain ⟨Rpin, hmPin⟩ := sfIndState288_to_pin hRest
    have hJoin := sep_iff.mpr ⟨mC, mRest, hu, hd, hCmem, hmPin⟩
    exact ⟨regs1, live1, rm1, lkDelStackMem rm1 [] ds1 dsCap ⋆ lkHeapObjsMem H addrs1 ⋆ Rpin,
      by fperm hJoin⟩
  have hMkF := lkIndMkAsciiName_frame_pres hPinM1 hMkS
  refine ⟨_, lkIndPre13_enter_mkIndFreshName hMkF, fun ⟨pfx, ⟨⟩⟩ m2 ⟨hq1, hpin2⟩ => ?_⟩
  have h2 := hQmk (pfx, ()) m2 (hQmk1 (pfx, ()) m2 hq1)
  dsimp only at h2 ⊢
  by_cases hp0 : pfx = 0#64
  · rw [ite_eq_left hp0] at h2 ⊢
    exact cCall0_mono_t h2 fun m3 hq3 => ⟨hq3, fun hne => absurd rfl hne⟩
  · rw [ite_eq_right hp0] at h2 ⊢
    have h3 := hMid hEmp st lpsP npRaw pfx isU saf m2 hst hp0 (hpin2 hp0) h2
    refine cCall0_mono_t h3 fun m3 hdec => cCall_mono_t hdec fun _ m4 hdt =>
      cCall1_mono_t hdt fun ts0 m5 ⟨fuelT, hLoop⟩ => ⟨fuelT, ?_⟩
    exact lkIndStateNewTypesLoop_mono_t
      (fun ⟨self, ⟨⟩⟩ mx ⟨hqx, hnn⟩ => ⟨hqx, fun hne =>
        let ⟨hpin, hp0'⟩ := hnn hne
        let ⟨hp, he⟩ := sfIndStateNewPinMem_pool_env hpin
        hOut self mx hne hp he hp0'⟩)
      (fun mx hT => lkIndStateNewTail_mono_s7 hT fun ⟨self, ⟨⟩⟩ my ⟨hqy, hnn⟩ => ⟨hqy, fun hne =>
        let ⟨hpin, hp0'⟩ := hnn hne
        let ⟨hp, he⟩ := sfIndStateNewPinMem_pool_env hpin
        hOut self my hne hp he hp0'⟩)
      fuelT ts0 m5 hLoop

/-! ## 2. Stages 4, 5, 6: Compiled `lkIndInitKTargetSpec`, `lkIndCheckLargeElimSpec`, &
`lkIndInitElimLevelSpec` Soundness Walkers -/

/-- **Stage 4 Inner Compiled `lk_ind_init_k_target` Soundness (`sfIndStage4_initKTarget_inner`)**:
walks `lkIndInitKTargetSpec (self, ())` directly via `#71`'s `sfInd_kTargetSpec_sound`, proving
`rc = 0#32 → (∃ R, (cell (t := i32) (self + 124#64) 0#32 ⋆ R) m4) ∨ vd.IsKTarget`! -/
theorem sfIndStage4_initKTarget_inner {self : BitVec 64} {vd : VInductDecl} {m3 : Mem 64}
    {Q3 : Post [i32]}
    (hResLvl : ∀ (rt resLvl : BitVec 64) (m1 : Mem 64) (K : Post [i32]),
      lkLevelNormalizesToZeroSpec (rt, resLvl, ()) m1 K (fun _ _ _ _ => False) →
      lkLevelNormalizesToZeroSpec (rt, resLvl, ()) m1
        (fun (nz, ()) m2 => K (nz, ()) m2 ∧ (nz ≠ 2#32 → nz ≠ 0#32 → vd.level.IsZero))
        (fun _ _ _ _ => False))
    (hTypesLen : ∀ (indSz : BitVec 64) R, (cell64 (self + 176#64) indSz ⋆ R) m3 →
      indSz = 1#64 → ∃ it, vd.types = [it])
    (hCtorLen : ∀ (it : VInductType) (nparams ct0 : BitVec 64) (arity : Nat) (m5 : Mem 64),
      vd.types = [it] → (∃ R, (cell64 (self + 80#64) nparams ⋆ R) m5) →
      lkPiArityAt m5 arity ct0 → ¬ nparams.toNat < arity →
      ∃ c, it.ctors = [c] ∧ c.fields = [])
    (hSpec : lkIndInitKTargetSpec (self, ()) m3 Q3 (fun _ _ _ _ => False)) :
    lkIndInitKTargetSpec (self, ()) m3
      (fun (rc, ()) m4 => Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          (∃ R, (cell (t := i32) (self + 124#64) 0#32 ⋆ R) m4) ∨ vd.IsKTarget))
      (fun _ _ _ _ => False) :=
  sfInd_kTargetSpec_sound hSpec hResLvl hTypesLen hCtorLen

/-- **Stage 5 Inner Compiled `lk_ind_check_large_elim` Soundness (`sfIndStage5_largeElim_inner`)**:
walks read-only `lkIndCheckLargeElimSpec (self, ())` directly via `#71`'s
`sfInd_largeElimSpec_sound`, proving BOTH `m5 = m4` (zero heap mutation!) AND
`rc = 0#32 → ∀ hasLE R, (cell (t := i32) (self + 268#64) hasLE ⋆ R) m5 → hasLE ≠ 0#32 →
vd.CanLargeElim` directly from Stage 4's K-target disjunction `hK4`! -/
theorem sfIndStage5_largeElim_inner {self : BitVec 64} {vd : VInductDecl} {m4 : Mem 64}
    {Q4 : Post [i32]}
    (hNotZ : ∀ (isNotZ : BitVec 32) R, (cell (t := i32) (self + 120#64) isNotZ ⋆ R) m4 →
      isNotZ ≠ 0#32 → vd.level.IsNotZero)
    (hTypesLen : ∀ (indSz : BitVec 64) R, (cell64 (self + 176#64) indSz ⋆ R) m4 →
      indSz.toNat = vd.types.length)
    (hNonEmpty : vd.types ≠ [])
    (hCtorsLen : ∀ (indData it0 ctors nCt : BitVec 64),
      (∃ R, (cell64 (self + 168#64) indData ⋆ cell64 indData it0 ⋆ R) m4) →
      (∀ it, vd.types = [it] →
        (∃ R, (cell64 (it0 + 24#64) ctors ⋆ R) m4) →
        lkListLenSpec (ctors, ()) m4 (fun (x, ()) _ => x = nCt) (fun _ _ _ _ => False) →
        nCt.toNat = it.ctors.length))
    (hEta : ∀ (etaPtr : BitVec 64) (eta0 : BitVec 8),
      (∃ R, (cell64 (self + 280#64) etaPtr ⋆ cell (t := i8) etaPtr eta0 ⋆ R) m4) →
      eta0 ≠ 0#8 → ∀ it c, vd.types = [it] → it.ctors = [c] →
        ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero)
    (hK4 : (∃ R, (cell (t := i32) (self + 124#64) 0#32 ⋆ R) m4) ∨ vd.IsKTarget)
    (hSpec : lkIndCheckLargeElimSpec (self, ()) m4 Q4 (fun _ _ _ _ => False)) :
    lkIndCheckLargeElimSpec (self, ()) m4
      (fun (rc, ()) m5 => Q4 (rc, ()) m5 ∧
        (rc = 0#32 → m5 = m4 ∧
          ∀ (hasLE : BitVec 32) R, (cell (t := i32) (self + 268#64) hasLE ⋆ R) m5 →
            hasLE ≠ 0#32 → vd.CanLargeElim))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨hasLE, isImpred, isNotZ, indSz, R0, hm0, hBr⟩
  have hNotZ' : isNotZ ≠ 0#32 → vd.level.IsNotZero :=
    hNotZ isNotZ _ (by fperm hm0)
  have hTypesLen' : indSz.toNat = vd.types.length :=
    hTypesLen indSz _ (by fperm hm0)
  have hBody :
      if hasLE = 0#32 then Q4 (0#32, ()) m4 ∧ m4 = m4
      else if isImpred ≠ 0#32 then Q4 (18#32, ()) m4 ∧ m4 = m4
      else if isNotZ ≠ 0#32 then Q4 (0#32, ()) m4 ∧ m4 = m4
      else if (1#64 : BitVec 64).ult indSz = true then Q4 (18#32, ()) m4 ∧ m4 = m4
      else
        ∃ (indData it0 : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (self + 168#64) indData ⋆ cell64 indData it0 ⋆ R1) m4 ∧
          lkCps (lkFieldGetSpec 2) (it0, ()) (fun (ctors, ()) =>
          lkCps lkListLenSpec (ctors, ()) (fun (nCt, ()) m1 =>
            (∀ it, vd.types = [it] → nCt.toNat = it.ctors.length) ∧
            if nCt = 0#64 then Q4 (0#32, ()) m1 ∧ m1 = m4
            else if nCt = 1#64 then
              ∃ (etaPtr : BitVec 64) (eta0 : BitVec 8) (kTgt : BitVec 32) (R2 : Mem 64 → Prop),
                (cell64 (self + 280#64) etaPtr ⋆ cell (t := i8) etaPtr eta0 ⋆
                 cell (t := i32) (self + 124#64) kTgt ⋆ R2) m1 ∧
                (eta0 ≠ 0#8 → ∀ it c, vd.types = [it] → it.ctors = [c] →
                  ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero) ∧
                (kTgt ≠ 0#32 → vd.IsKTarget) ∧
                (Q4 (if eta0 ≠ 0#8 ∨ kTgt ≠ 0#32 then 0#32 else 18#32, ()) m1 ∧ m1 = m4)
            else Q4 (18#32, ()) m1 ∧ m1 = m4)) m4 := by
    by_cases h1 : hasLE = 0#32
    · rw [ite_eq_left h1] at hBr ⊢; exact ⟨hBr, rfl⟩
    rw [ite_eq_right h1] at hBr ⊢
    by_cases h2 : isImpred ≠ 0#32
    · rw [ite_eq_left h2] at hBr ⊢; exact ⟨hBr, rfl⟩
    rw [ite_eq_right h2] at hBr ⊢
    by_cases h3 : isNotZ ≠ 0#32
    · rw [ite_eq_left h3] at hBr ⊢; exact ⟨hBr, rfl⟩
    rw [ite_eq_right h3] at hBr ⊢
    by_cases h4 : (1#64 : BitVec 64).ult indSz = true
    · rw [ite_eq_left h4] at hBr ⊢; exact ⟨hBr, rfl⟩
    rw [ite_eq_right h4] at hBr ⊢
    rcases hBr with ⟨indData, it0, R1, hm1, ctors, Rf, hmCt, α, Elem, xs, hfit, hmem, hAfter⟩
    refine ⟨indData, it0, R1, hm1, ctors, Rf, hmCt, α, Elem, xs, hfit, hmem, ?_⟩
    dsimp only at hAfter ⊢
    refine ⟨fun it hit => hCtorsLen indData it0 ctors (BitVec.ofNat 64 xs.length) ⟨R1, hm1⟩ it hit
      ⟨Rf, by simpa using hmCt⟩ ⟨α, Elem, xs, hfit, hmem, rfl⟩, ?_⟩
    by_cases hn0 : BitVec.ofNat 64 xs.length = 0#64
    · rw [ite_eq_left hn0] at hAfter ⊢; exact ⟨hAfter, rfl⟩
    rw [ite_eq_right hn0] at hAfter ⊢
    by_cases hn1 : BitVec.ofNat 64 xs.length = 1#64
    · rw [ite_eq_left hn1] at hAfter ⊢
      rcases hAfter with ⟨etaPtr, eta0, kTgt, R2, hm2, hq2⟩
      have hKTgt : kTgt ≠ 0#32 → vd.IsKTarget := fun hkne => by
        rcases hK4 with ⟨Rk0, hmK0⟩ | hKvd
        · have heq : kTgt = 0#32 := sfCell32_agree
            (by fperm hm2 : (cell (t := i32) (self + 124#64) kTgt ⋆ _) m4) hmK0
          exact absurd heq hkne
        · exact hKvd
      exact ⟨etaPtr, eta0, kTgt, R2, hm2, hEta etaPtr eta0 ⟨_, by fperm hm2⟩, hKTgt, hq2, rfl⟩
    · rw [ite_eq_right hn1] at hAfter ⊢; exact ⟨hAfter, rfl⟩
  have hSnd := sfInd_largeElimSpec_sound (Q := fun r m' => Q4 r m' ∧ m' = m4)
    hm0 hNotZ' hTypesLen' hNonEmpty hBody
  refine lkIndCheckLargeElimSpec_mono_t _ _ _ _ _ _ hSnd fun ⟨rc, ⟨⟩⟩ m5 ⟨⟨hq4, hmEq⟩, hcan⟩ => ?_
  refine ⟨hq4, fun hrc0 => ⟨hmEq, fun v Rv hmv hvne => ?_⟩⟩
  subst hmEq
  have hveq : v = hasLE := sfCell32_agree hmv (by fperm hm0)
  subst hveq; exact hcan hrc0 hvne

/-- **Stage 6 Inner Compiled `lk_ind_init_elim_level` Soundness
(`sfIndStage6_initElimLevel_inner`)**:
walks `lkIndInitElimLevelSpec` directly on `lkIndPreK 34 Γext Ψ ro` (`lk_ind_mk_u_name`,
`lk_name_append_index_after`), wiring Stage 5's `hLargeSound` + `lkIndPickElimNamePure_fresh` +
`lkIndRecLParams_nodup`! -/
theorem sfIndStage6_initElimLevel_inner {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {self : BitVec 64} {vd : VInductDecl} {lps : List LkName} {m5 : Mem 64} {Q5 : Post [i32]}
    (hNodup : lps.Nodup)
    (hLargeSound : ∀ (v : BitVec 32) R, (cell (t := i32) (self + 268#64) v ⋆ R) m5 →
      v ≠ 0#32 → vd.CanLargeElim)
    (hSpec : lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" ty3 ty1)
      (self, ()) m5 Q5 (fun _ _ _ _ => False)) :
    lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" ty3 ty1)
      (self, ()) m5
      (fun (rc, ()) m6 => Q5 (rc, ()) m6 ∧
        (rc = 0#32 →
          (∃ R, (cell64 (self + 128#64) 1#64 ⋆ R) m6) ∨
          (vd.CanLargeElim ∧ lkIndPickElimNamePure lps ∉ lps ∧
            (lkIndPickElimNamePure lps :: lps).Nodup)))
      (fun _ _ _ _ => False) := by
  have hMkUM := lkIndPre34_mkUName_mono (Γext := Γext) (Ψ := Ψ) (ro := ro)
  have hAppM := lkIndPre34_appendIdx_mono (Γext := Γext) (Ψ := Ψ) (ro := ro)
  rcases hSpec with ⟨hasLE, rt, R0, hm0, hBr⟩
  refine ⟨hasLE, rt, R0, hm0, ?_⟩
  by_cases hle0 : hasLE = 0#32
  · rw [ite_eq_left hle0] at hBr ⊢; rcases hBr with ⟨oldE, R1, hm1, hD⟩
    refine ⟨oldE, R1, hm1, lkCps_mono lkDecCoreSpec_mono hD fun _ m2 ⟨o2, R2, hm2, hk⟩ =>
      ⟨o2, R2, hm2, fun m3 hm3 => ⟨hk m3 hm3, fun _ => Or.inl ⟨R2, hm3⟩⟩⟩⟩
  rw [ite_eq_right hle0] at hBr ⊢
  have hCan : vd.CanLargeElim :=
    hLargeSound hasLE (cell64 self rt ⋆ R0) (by rw [← sep_assoc]; exact hm0) hle0
  refine lkCps_mono hMkUM hBr fun ⟨uBase, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hu0 : uBase = 0#64
  · rw [ite_eq_left hu0] at h2 ⊢; exact ⟨h2, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hu0] at h2 ⊢; rcases h2 with ⟨hR2, hIncS⟩
  refine ⟨hR2, lkCps_mono lkIncSpec_mono hIncS fun () m3 ⟨lps', hLp⟩ => ⟨lps', ?_⟩⟩
  have hLMono : ∀ (f : Nat) u idx k m' (Qa Qb : BitVec 64 → LkName → Mem 64 → Prop)
      (Oa Ob : Mem 64 → Prop),
      (∀ u n m'', Qa u n m'' → Qb u n m'') → (∀ m'', Oa m'' → Ob m'') →
      lkIndFreshElimLoop
        (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" ty3 ty1)
        self rt uBase lps' (fun m' => ∃ Rk, (cell64 self rt ⋆ Rk) m') f u idx k m' Qa Oa →
      lkIndFreshElimLoop
        (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" ty3 ty1)
        self rt uBase lps' (fun m' => ∃ Rk, (cell64 self rt ⋆ Rk) m') f u idx k m' Qb Ob := by
    intro f; induction f with
    | zero => intro _ _ _ _ _ _ _ _ _ _ h; exact False.elim h
    | succ f' ih =>
      intro u idx k m' Qa Qb Oa Ob hq ho ⟨hK, Na, lp, po, R, hm, hC, hD, hL, hU, hBr'⟩
      refine ⟨hK, Na, lp, po, R, hm, hC, hD, hL, hU, ?_⟩
      by_cases hm' : lps'.contains (lkIndElimCand k) = true
      · rw [ite_eq_left hm'] at hBr' ⊢; rcases hBr' with ⟨h1', h2', hA⟩
        refine ⟨h1', h2', lkCps_mono hAppM hA fun ⟨nu, ⟨⟩⟩ m4 h4 => ?_⟩
        dsimp only at h4 ⊢
        by_cases hnu : nu = 0#64
        · rw [ite_eq_left hnu] at h4 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h4 fun _ _ h5 =>
            lkCps_mono lkDecCoreSpec_mono h5 fun _ m6 => ho m6
        · rw [ite_eq_right hnu] at h4 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h4 fun _ m5 =>
            ih nu (idx + 1#64) (k + 1) m5 _ _ _ _ hq ho
      · rw [ite_eq_right hm'] at hBr' ⊢; exact hq _ _ _ hBr'
  refine hLMono _ _ _ _ _ _ _ _ _ (fun uF _ m4 ⟨hR4, hMp⟩ => ⟨hR4,
    lkCps_mono lkLevelMkParamSpec_mono2 hMp fun ⟨lvl, ⟨⟩⟩ m5 h5 => ?_⟩)
    (fun mO hO => ⟨hO, fun h => absurd h (by decide)⟩) hLp
  dsimp only at h5 ⊢
  by_cases hl0 : lvl = 0#64
  · rw [ite_eq_left hl0] at h5 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h5 fun _ _ hq => ⟨hq, fun h => absurd h (by decide)⟩
  · rw [ite_eq_right hl0] at h5 ⊢; rcases h5 with ⟨oE, R5, hm5, hDo⟩
    exact ⟨oE, R5, hm5, lkCps_mono lkDecCoreSpec_mono hDo fun _ m6 ⟨o6, R6, hm6, hA⟩ =>
      ⟨o6, R6, hm6, fun m7 hm7 => lkCps_mono lkDecCoreSpec_mono (hA m7 hm7) fun _ _ hq =>
        ⟨hq, fun _ => Or.inr ⟨hCan,
          lkIndPickElimNamePure_fresh lps, lkIndRecLParams_nodup hNodup⟩⟩⟩⟩

/-! ## 3. Stage 13: Conjunctive Real-C0 `lk_env_update_clean_induct_block` in `sfCanonΓL1` -/

/-- **Layer-1 Conjunction Theorem (`sfCanonΓL1_empty_conj`)**:
`sfCanonΓL1 lkSfRtLiveMod RoState.empty` is unconditionally conjunctive on EVERY function in
`lkSfRtLiveMod` (`0` extra hypotheses, `0` `t_kernel_rfl`, `<= std3`)! -/
theorem sfCanonΓL1_empty_conj :
    ∀ g a b xs m Q1 Q2,
      sfCanonΓL1 lkSfRtLiveMod RoState.empty g a b xs m Q1 (fun _ _ _ _ => False) →
      sfCanonΓL1 lkSfRtLiveMod RoState.empty g a b xs m Q2 (fun _ _ _ _ => False) →
      sfCanonΓL1 lkSfRtLiveMod RoState.empty g a b xs m (fun r m' => Q1 r m' ∧ Q2 r m')
        (fun _ _ _ _ => False) := by
  intro g a b xs m Q1 Q2 h1 h2
  unfold sfCanonΓL1 at h1 h2 ⊢
  have hwf : ∀ f ∈ lkSfRtLiveMod.fns, f.Wf := fun f hf => lkSfRtLive_fns_wf f hf
  generalize lkSfRtLiveMod.fns = fns at hwf h1 h2 ⊢
  exact foldFnEnv_empty_conj fns (fun _ _ _ _ _ _ _ => False) hwf
    (fun _ _ _ _ _ _ _ _ h => False.elim h)
    (fun _ _ _ _ _ _ _ _ _ h1' _ => False.elim h1')
    g a b xs m Q1 Q2 (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False) h1 h2

/-- **Stage 13 Compiled Conjunction (`sfIndStage13_cleanInductBlock_conj_compiled`)**:
conjoins ANY caller postcondition `Q12` on real compiled
`sfCanonΓL1 lkSfRtLiveMod RoState.empty "lk_env_update_clean_induct_block"` with
`sfCanonΓL1_has_env_update_clean_induct_block_safe` (`CleanBlk`), unconditionally delivering
`Q12 r m13 ∧ QSafe r m13` (`0` mocks, `0` `Env.override`)! -/
theorem sfIndStage13_cleanInductBlock_conj_compiled
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool2 env2 addD addSz : BitVec 64} {m12 : Mem 64} {Q12 QSafe : Post [i32]}
    (hCall : sfCanonΓL1 lkSfRtLiveMod RoState.empty "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool2, env2, addD, addSz, ()) m12 Q12 (fun _ _ _ _ => False))
    (hSafe : lkEnvUpdateCleanInductBlockSafeSpec
      (rt, pool2, env2, addD, addSz, ()) m12 QSafe (fun _ _ _ _ => False)) :
    sfCanonΓL1 lkSfRtLiveMod RoState.empty "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool2, env2, addD, addSz, ()) m12
      (fun r m13 => Q12 r m13 ∧ QSafe r m13) (fun _ _ _ _ => False) :=
  sfCanonΓL1_empty_conj _ _ _ _ _ _ _ hCall
    (sfCanonΓL1_has_env_update_clean_induct_block_safe RoState.empty hnd _ _ _ _ hSafe)

/-! ## 4. Reduced Remaining-Loops Bundle (`SfIndCoreRemLoops7`) & Reduction to MR 99 -/

/-- **Reduced Remaining-Loops Bundle (`SfIndCoreRemLoops7`)**:
isolates the remaining mutating C0 loop stages (`Stages 2, 3, 7, 8, 9, 10, 11, 12`), the Stage-0
`hMid` continuation propagating `sfIndStateNewPinMem` + `Post0` across `ngen`/`dec`/`typesLoop`/
`Tail`, the `LoopInv 4`/`LoopInv 6` carry wrappers around `lkIndInitKTargetSpec`/
`lkIndInitElimLevelSpec`, and the concrete data-invariant bridges connecting them to our compiled
**Stage 0 (`sfIndStage0_stateNew_compiled`)**, **Stage 1 (`lk_ind_check_dup_lparams`)**, **Stage 4
(`sfIndStage4_initKTarget_inner`)**, **Stage 5 (`sfIndStage5_largeElim_inner`)**, **Stage 6
(`sfIndStage6_initElimLevel_inner`)**, and **Stage 13 (`lk_env_update_clean_induct_block` in
`sfCanonΓL1 lkSfRtLiveMod RoState.empty`)**!

Specifically, `sfIndCoreStagesInner7_of_remLoops7` automatically discharges Stage-0 `init288` +
`mkIndFreshName` framing + OOM + `pool`/`env` extraction from `sfIndStateNewPinMem`, Stage-1 call
wrapping, Stage-4 K-target soundness, Stage-5 completely (`m5 = m4` read-only, ZERO Stage-5
transition hyp), Stage-6 elim-level soundness, and Stage-13 completely (`0` Stage-13 call hyp)! -/
structure SfIndCoreRemLoops7 (budSub : VBudget)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  /-- Initial `LkLiveHeapExtCore` + scratch ownership entering Stage 0 (`lk_ind_state_new`). -/
  stage0_entry_heap :
    ∀ {stWrap decl' : BitVec 64} {m : Mem 64},
      den.denEnv m envPtr lkenv → DenIndDecl m decl' → CorePres stWrap decl' m →
      ∃ (H : LkHeapMap) (OpsEnv : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
        (LkLiveHeapExtCore rt H ⋆ OpsEnv) m ∧ SfScratchOwned (sfScratchOwn rt) kept m
  /-- Remaining loop-stage state family & Stage 0 tail (`ngen`/`dec`/`typesLoop`) into
  `Stages 2, 3, 7, 8, 9, 10, 11, 12` (Stages 0 pin, 1, 4, 5, 6, 13 are discharged automatically
  by `sfIndCoreStagesInner7_of_remLoops7`!). -/
  rem_loops :
    ∀ {stWrap decl' : BitVec 64} {m : Mem 64} {Q : Post ty1}
      (H : LkHeapMap) (OpsEnv : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
      den.denEnv m envPtr lkenv → DenIndDecl m decl' → CorePres stWrap decl' m →
      (LkLiveHeapExtCore rt H ⋆ OpsEnv) m → SfScratchOwned (sfScratchOwn rt) kept m →
      ∃ (Post0 : BitVec 64 → Mem 64 → Prop),
        -- Stage 0 mid-walk (`lk_ngen_init` / `lk_dec` / `lkIndStateNewTypesLoop` -> `Tail`)
        ((¬ ∃ R, (MultiHeapInv rt [] AllocMap.empty ⋆ R) m) →
          ∀ (st lpsP npRaw pfx : BitVec 64) (_isU _saf : BitVec 32) (m2 : Mem 64),
          st ≠ 0#64 → pfx ≠ 0#64 →
          (∃ R, (sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆ R) m2) →
          cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ngen_init" ty2 (st + 32#64, pfx, ())
            (cDec (lkIndPreK 13 Γext Ψ ro) rt pfx <|
              cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_induct_types" ty1 i64 (decl', ())
                fun ts0 m3 => ∃ fuelT : Nat,
                  lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st Q
                    (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st Q) fuelT ts0 m3) m2 →
          cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ngen_init" ty2 (st + 32#64, pfx, ())
            (cDec (lkIndPreK 13 Γext Ψ ro) rt pfx <|
              cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_induct_types" ty1 i64 (decl', ())
                fun ts0 m3 => ∃ fuelT : Nat,
                  lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st
                    (fun (self, ()) mx => Q (self, ()) mx ∧
                      (self ≠ 0#64 →
                        (∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP
                          (lkUnbox npRaw) ⋆ R) mx) ∧ Post0 self mx))
                    (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st
                      (fun (self, ()) mx => Q (self, ()) mx ∧
                        (self ≠ 0#64 →
                          (∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP
                            (lkUnbox npRaw) ⋆ R) mx) ∧ Post0 self mx)))
                    fuelT ts0 m3) m2) ∧
        -- Post-Stage-0 remaining loops (Stages 2, 3, 7, 8, 9, 10, 11, 12) + data hooks for 4,5,6,13
        (∀ {self m0}, self ≠ 0#64 →
          (∀ p R, (cell64 (self + 8#64) p ⋆ R) m0 → p = pool) →
          (∀ e R, (cell64 (self + 16#64) e ⋆ R) m0 → e = envPtr) →
          Post0 self m0 →
          ∃ (vd : VInductDecl) (LoopInv : Fin 14 → Mem 64 → Prop),
            LoopInv 0 m0 ∧
            -- Stage 1 data upgrade (uses `#71` Stage 1 `nms.Nodup`)
            (∀ {m0' lpsP}, LoopInv 0 m0' → (∃ R, (cell64 (self + 72#64) lpsP ⋆ R) m0') →
              (∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
                LkNatPairCompat NatAt m0' ∧ LkNameMemDet NatAt m0' ∧
                lkNameListMemAt NatAt m0' nms lpsP ∧ nms.Nodup) →
              LoopInv 1 m0') ∧
            -- Remaining Mutating Loop Stage 2 (`lkAddIndCheckTypesSpec`)
            (∀ {m1 Q1}, LoopInv 1 m1 →
              lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, self, ()) m1 Q1
                (fun _ _ _ _ => False) →
              lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, self, ()) m1
                (fun (ok, err, ()) m2 => Q1 (ok, err, ()) m2 ∧
                  (ok = false → err ≠ 0#32) ∧ (ok = true → LoopInv 2 m2))
                (fun _ _ _ _ => False)) ∧
            -- Remaining Mutating Loop Stage 3 (`lkAddIndInitProjsEtaSpec`)
            (∀ {m2 Q2}, LoopInv 2 m2 →
              lkAddIndInitProjsEtaSpec
                (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
                  "lean__add_inductive_fn__is_rec" ty2 [.bool, .bool, i32])
                (rt, self, ()) m2 Q2 (fun _ _ _ _ => False) →
              lkAddIndInitProjsEtaSpec
                (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
                  "lean__add_inductive_fn__is_rec" ty2 [.bool, .bool, i32])
                (rt, self, ()) m2
                (fun (ok, err, ()) m3 => Q2 (ok, err, ()) m3 ∧
                  (ok = false → err ≠ 0#32) ∧ (ok = true → LoopInv 3 m3))
                (fun _ _ _ _ => False)) ∧
            -- Stage 4 data hooks feeding `sfIndStage4_initKTarget_inner` + `LoopInv 4` carry
            (∀ {m3}, LoopInv 3 m3 →
              (∀ (rt' resLvl : BitVec 64) (m1 : Mem 64) (K : Post [i32]),
                lkLevelNormalizesToZeroSpec (rt', resLvl, ()) m1 K (fun _ _ _ _ => False) →
                lkLevelNormalizesToZeroSpec (rt', resLvl, ()) m1
                  (fun (nz, ()) m2 => K (nz, ()) m2 ∧ (nz ≠ 2#32 → nz ≠ 0#32 → vd.level.IsZero))
                  (fun _ _ _ _ => False)) ∧
              (∀ (indSz : BitVec 64) R, (cell64 (self + 176#64) indSz ⋆ R) m3 →
                indSz = 1#64 → ∃ it, vd.types = [it]) ∧
              (∀ (it : VInductType) (nparams ct0 : BitVec 64) (arity : Nat) (m5 : Mem 64),
                vd.types = [it] → (∃ R, (cell64 (self + 80#64) nparams ⋆ R) m5) →
                lkPiArityAt m5 arity ct0 → ¬ nparams.toNat < arity →
                ∃ c, it.ctors = [c] ∧ c.fields = []) ∧
              (∀ Q0, lkIndInitKTargetSpec (self, ()) m3 Q0 (fun _ _ _ _ => False) →
                lkIndInitKTargetSpec (self, ()) m3
                  (fun (rc, ()) m4 => Q0 (rc, ()) m4 ∧ (rc = 0#32 → LoopInv 4 m4))
                  (fun _ _ _ _ => False))) ∧
            -- Stage 5 data hooks feeding `sfIndStage5_largeElim_inner` (ZERO transition hyp!)
            (∀ {m4}, LoopInv 4 m4 →
              lps.Nodup ∧
              (∀ (isNotZ : BitVec 32) R, (cell (t := i32) (self + 120#64) isNotZ ⋆ R) m4 →
                isNotZ ≠ 0#32 → vd.level.IsNotZero) ∧
              (∀ (indSz : BitVec 64) R, (cell64 (self + 176#64) indSz ⋆ R) m4 →
                indSz.toNat = vd.types.length) ∧
              vd.types ≠ [] ∧
              (∀ (indData it0 ctors nCt : BitVec 64),
                (∃ R, (cell64 (self + 168#64) indData ⋆ cell64 indData it0 ⋆ R) m4) →
                ∀ it, vd.types = [it] → (∃ R, (cell64 (it0 + 24#64) ctors ⋆ R) m4) →
                  lkListLenSpec (ctors, ()) m4 (fun (x, ()) _ => x = nCt)
                    (fun _ _ _ _ => False) → nCt.toNat = it.ctors.length) ∧
              (∀ (etaPtr : BitVec 64) (eta0 : BitVec 8),
                (∃ R, (cell64 (self + 280#64) etaPtr ⋆ cell (t := i8) etaPtr eta0 ⋆ R) m4) →
                eta0 ≠ 0#8 → ∀ it c, vd.types = [it] → it.ctors = [c] →
                  ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero)) ∧
            -- Stage 6 `LoopInv 6` carry (paired automatically with Stage 6 semantic soundness!)
            (∀ {m5 Q5}, LoopInv 4 m5 →
              (∀ (v : BitVec 32) R, (cell (t := i32) (self + 268#64) v ⋆ R) m5 →
                v ≠ 0#32 → vd.CanLargeElim) →
              lkIndInitElimLevelSpec
                (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
                (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after"
                  ty3 ty1)
                (self, ()) m5 Q5 (fun _ _ _ _ => False) →
              lkIndInitElimLevelSpec
                (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
                (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after"
                  ty3 ty1)
                (self, ()) m5
                (fun (rc, ()) m6 => Q5 (rc, ()) m6 ∧ (rc = 0#32 → LoopInv 6 m6))
                (fun _ _ _ _ => False)) ∧
            -- Remaining Mutating Loop Stages 7..12
            (∀ {m6 Q6}, LoopInv 6 m6 →
              ((∃ R, (cell64 (self + 128#64) 1#64 ⋆ R) m6) ∨
                (vd.CanLargeElim ∧ lkIndPickElimNamePure lps ∉ lps ∧
                  (lkIndPickElimNamePure lps :: lps).Nodup)) →
              lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m6 Q6
                (fun _ _ _ _ => False) →
              lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m6
                (fun (ok, err, ()) m7 => Q6 (ok, err, ()) m7 ∧
                  (ok = false → err ≠ 0#32) ∧ (ok = true → LoopInv 7 m7))
                (fun _ _ _ _ => False)) ∧
            (∀ {m7 Q7}, LoopInv 7 m7 →
              lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, self, ()) m7 Q7
                (fun _ _ _ _ => False) →
              lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, self, ()) m7
                (fun (ok, err, ()) m8 => Q7 (ok, err, ()) m8 ∧
                  (ok = false → err ≠ 0#32) ∧ (ok = true → LoopInv 8 m8))
                (fun _ _ _ _ => False)) ∧
            (∀ {m8 Q8}, LoopInv 8 m8 →
              lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, self, ()) m8 Q8
                (fun _ _ _ _ => False) →
              lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, self, ()) m8
                (fun (ok, err, ()) m9 => Q8 (ok, err, ()) m9 ∧
                  (ok = false → err ≠ 0#32) ∧ (ok = true → LoopInv 9 m9))
                (fun _ _ _ _ => False)) ∧
            (∀ {m9 Q9}, LoopInv 9 m9 →
              lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m9 Q9
                (fun _ _ _ _ => False) →
              lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m9
                (fun (ok, err, ()) m10 => Q9 (ok, err, ()) m10 ∧
                  (ok = false → err ≠ 0#32) ∧ (ok = true → LoopInv 10 m10))
                (fun _ _ _ _ => False)) ∧
            (∀ {m10 Q10}, LoopInv 10 m10 →
              lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m10 Q10
                (fun _ _ _ _ => False) →
              lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m10
                (fun (ok, err, ()) m11 => Q10 (ok, err, ()) m11 ∧
                  (ok = false → err ≠ 0#32) ∧ (ok = true → LoopInv 11 m11))
                (fun _ _ _ _ => False)) ∧
            (∀ {m11 Q11}, LoopInv 11 m11 →
              lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m11 Q11
                (fun _ _ _ _ => False) →
              lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m11
                (fun (ok, err, ()) m12 => Q11 (ok, err, ()) m12 ∧
                  (ok = false → err ≠ 0#32) ∧ (ok = true → LoopInv 12 m12))
                (fun _ _ _ _ => False)) ∧
            -- Stage 12 -> Stage 13 data layout feeding compiled `lk_env_update_clean_induct_block`
            (∀ {m12 pool2 env2 addD addSz}, LoopInv 12 m12 →
              (∃ R, (cell64 (self + 8#64) pool2 ⋆ R) m12) →
              (∃ R, (cell64 (self + 16#64) env2 ⋆ R) m12) →
              (∃ R, (cell64 (self + 240#64) addD ⋆ R) m12) →
              (∃ R, (cell64 (self + 248#64) addSz ⋆ R) m12) →
              ∃ (stD : DecodeSt) (rest : Bag) (d : LkDecodeEnvData) (nms : List (BitVec 64))
                (F : Mem 64 → Prop),
                sfSafeEnvInv stD env2 d ∧
                (addD ≠ 0#64 → addSz ≠ 0#64 →
                  nms.length = addSz.toNat ∧ nms.length * 8 < 2 ^ 64 ∧
                  (∀ p ∈ nms, ∃ nmV : LkName, LiveNameIn stD.1 p nmV)) ∧
                (lkDecodeModel.inv rt stD (bagAdd d.bag rest) ⋆ d.mem stD env2 ⋆
                  (if addD ≠ 0#64 ∧ addSz ≠ 0#64 then array64 addD nms else emp) ⋆ F) m12 ∧
                (∀ (d' : LkDecodeEnvData) (m13 : Mem 64),
                  d'.bag = d.bag → sfSafeEnvInv stD env2 d' →
                  (lkDecodeModel.inv rt stD (bagAdd d'.bag rest) ⋆ d'.mem stD env2 ⋆
                    (if addD ≠ 0#64 ∧ addSz ≠ 0#64 then array64 addD nms else emp) ⋆ F) m13 →
                  SfIndStateOwned den CorePres rt envPtr self m13 ∧
                  ∃ (lkenv' : LkEnv) (okInd : List Nat → Prop),
                    den.denEnv m13 envPtr lkenv' ∧ CorePres stWrap decl' m13 ∧
                    LkIndPhase1RunFacts InBound7 budSub lkenv lkenv' env lps np tys vd okInd ∧
                    (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
                      vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC))))

private def remLoopsStInv (budSub : VBudget)
    (den : Env.InductiveCicBridge.LkHeapDen) (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr stWrap decl' self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType)
    (vd : VInductDecl) (LoopInv : Fin 14 → Mem 64 → Prop) : Fin 14 → Mem 64 → Prop :=
  fun k mx =>
    match k.val with
    | 0 => LoopInv 0 mx ∧
        (∀ p R, (cell64 (self + 8#64) p ⋆ R) mx → p = pool) ∧
        (∀ e R, (cell64 (self + 16#64) e ⋆ R) mx → e = envPtr)
    | 1 => LoopInv 1 mx
    | 2 => LoopInv 2 mx
    | 3 => LoopInv 3 mx
    | 4 => LoopInv 4 mx ∧
        ((∃ R, (cell (t := i32) (self + 124#64) 0#32 ⋆ R) mx) ∨ vd.IsKTarget)
    | 5 => LoopInv 4 mx ∧ lps.Nodup ∧
        (∀ (v : BitVec 32) R, (cell (t := i32) (self + 268#64) v ⋆ R) mx →
          v ≠ 0#32 → vd.CanLargeElim)
    | 6 => LoopInv 6 mx ∧
        ((∃ R, (cell64 (self + 128#64) 1#64 ⋆ R) mx) ∨
          (vd.CanLargeElim ∧ lkIndPickElimNamePure lps ∉ lps ∧
            (lkIndPickElimNamePure lps :: lps).Nodup))
    | 7 => LoopInv 7 mx
    | 8 => LoopInv 8 mx
    | 9 => LoopInv 9 mx
    | 10 => LoopInv 10 mx
    | 11 => LoopInv 11 mx
    | 12 => LoopInv 12 mx
    | _ =>
        SfIndStateOwned den CorePres rt envPtr self mx ∧
        ∃ (lkenv' : LkEnv) (okInd : List Nat → Prop),
          den.denEnv mx envPtr lkenv' ∧ CorePres stWrap decl' mx ∧
          LkIndPhase1RunFacts InBound7 budSub lkenv lkenv' env lps np tys vd okInd ∧
          (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
            vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC)

section Reduction

attribute [local irreducible] lkIndStateNewSpec lkIndStateNewTypesLoop lkIndStateNewTail

/-- Generic inner-stages reduction parameterized over any `Γext : Env` supporting conjunctive
`lkEnvUpdateCleanInductBlockSafeSpec` on `"lk_env_update_clean_induct_block"`. -/
theorem sfIndCoreStagesInner7_of_remLoops7_gen {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hConj13 : ∀ xs m Q1 Q2,
      Γext "lk_env_update_clean_induct_block" ty5 [i32] xs m Q1 (fun _ _ _ _ => False) →
      lkEnvUpdateCleanInductBlockSafeSpec xs m Q2 (fun _ _ _ _ => False) →
      Γext "lk_env_update_clean_induct_block" ty5 [i32] xs m (fun r m' => Q1 r m' ∧ Q2 r m')
        (fun _ _ _ _ => False))
    (hRem : SfIndCoreRemLoops7 budSub Γext Ψ ro den DenIndDecl CorePres env lkenv
      rt pool envPtr opsPtr lps np tys) :
    SfIndCoreStagesInner7 budSub Γext Ψ ro den DenIndDecl
      CorePres env lkenv rt pool envPtr opsPtr lps np tys where
  state_new_body := by
    intro stWrap decl' m Q hDen hDecl hCp hNew
    obtain ⟨H, OpsEnv, kept, hCore, hOwn⟩ := hRem.stage0_entry_heap hDen hDecl hCp
    obtain ⟨Post0, hMid, hAfter0⟩ := hRem.rem_loops (Q := Q) H OpsEnv kept hDen hDecl hCp hCore hOwn
    have hOut : ∀ (self : BitVec 64) (m0 : Mem 64), self ≠ 0#64 →
        (∀ p R, (cell64 (self + 8#64) p ⋆ R) m0 → p = pool) →
        (∀ e R, (cell64 (self + 16#64) e ⋆ R) m0 → e = envPtr) →
        Post0 self m0 →
        ∃ (StInv : Fin 14 → Mem 64 → Prop),
          StInv 0 m0 ∧
          (∀ {m0}, StInv 0 m0 →
            (∀ p R, (cell64 (self + 8#64) p ⋆ R) m0 → p = pool) ∧
            (∀ e R, (cell64 (self + 16#64) e ⋆ R) m0 → e = envPtr)) ∧
          (∀ {m0 lpsP}, StInv 0 m0 → (∃ R, (cell64 (self + 72#64) lpsP ⋆ R) m0) →
            (∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
              LkNatPairCompat NatAt m0 ∧ LkNameMemDet NatAt m0 ∧
              lkNameListMemAt NatAt m0 nms lpsP ∧ nms.Nodup) → StInv 1 m0) ∧
          (∀ {m1 Q1}, StInv 1 m1 →
            lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, self, ()) m1 Q1
              (fun _ _ _ _ => False) →
            lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, self, ()) m1
              (fun (ok, err, ()) m2 => Q1 (ok, err, ()) m2 ∧
                (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 2 m2))
              (fun _ _ _ _ => False)) ∧
          (∀ {m2 Q2}, StInv 2 m2 →
            lkAddIndInitProjsEtaSpec
              (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
                "lean__add_inductive_fn__is_rec" ty2 [.bool, .bool, i32])
              (rt, self, ()) m2 Q2 (fun _ _ _ _ => False) →
            lkAddIndInitProjsEtaSpec
              (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
                "lean__add_inductive_fn__is_rec" ty2 [.bool, .bool, i32])
              (rt, self, ()) m2
              (fun (ok, err, ()) m3 => Q2 (ok, err, ()) m3 ∧
                (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 3 m3))
              (fun _ _ _ _ => False)) ∧
          (∀ {m3 Q3}, StInv 3 m3 →
            lkIndInitKTargetSpec (self, ()) m3 Q3 (fun _ _ _ _ => False) →
            lkIndInitKTargetSpec (self, ()) m3
              (fun (rc, ()) m4 => Q3 (rc, ()) m4 ∧ (rc = 0#32 → StInv 4 m4))
              (fun _ _ _ _ => False)) ∧
          (∀ {m4 Q4}, StInv 4 m4 →
            lkIndCheckLargeElimSpec (self, ()) m4 Q4 (fun _ _ _ _ => False) →
            lkIndCheckLargeElimSpec (self, ()) m4
              (fun (rc, ()) m5 => Q4 (rc, ()) m5 ∧ (rc = 0#32 → StInv 5 m5))
              (fun _ _ _ _ => False)) ∧
          (∀ {m5 Q5}, StInv 5 m5 →
            lkIndInitElimLevelSpec
              (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
              (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after"
                ty3 ty1)
              (self, ()) m5 Q5 (fun _ _ _ _ => False) →
            lkIndInitElimLevelSpec
              (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
              (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after"
                ty3 ty1)
              (self, ()) m5
              (fun (rc, ()) m6 => Q5 (rc, ()) m6 ∧ (rc = 0#32 → StInv 6 m6))
              (fun _ _ _ _ => False)) ∧
          (∀ {m6 Q6}, StInv 6 m6 →
            lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m6 Q6
              (fun _ _ _ _ => False) →
            lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m6
              (fun (ok, err, ()) m7 => Q6 (ok, err, ()) m7 ∧
                (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 7 m7))
              (fun _ _ _ _ => False)) ∧
          (∀ {m7 Q7}, StInv 7 m7 →
            lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, self, ()) m7 Q7
              (fun _ _ _ _ => False) →
            lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, self, ()) m7
              (fun (ok, err, ()) m8 => Q7 (ok, err, ()) m8 ∧
                (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 8 m8))
              (fun _ _ _ _ => False)) ∧
          (∀ {m8 Q8}, StInv 8 m8 →
            lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, self, ()) m8 Q8
              (fun _ _ _ _ => False) →
            lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, self, ()) m8
              (fun (ok, err, ()) m9 => Q8 (ok, err, ()) m9 ∧
                (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 9 m9))
              (fun _ _ _ _ => False)) ∧
          (∀ {m9 Q9}, StInv 9 m9 →
            lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m9 Q9
              (fun _ _ _ _ => False) →
            lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m9
              (fun (ok, err, ()) m10 => Q9 (ok, err, ()) m10 ∧
                (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 10 m10))
              (fun _ _ _ _ => False)) ∧
          (∀ {m10 Q10}, StInv 10 m10 →
            lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m10 Q10
              (fun _ _ _ _ => False) →
            lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m10
              (fun (ok, err, ()) m11 => Q10 (ok, err, ()) m11 ∧
                (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 11 m11))
              (fun _ _ _ _ => False)) ∧
          (∀ {m11 Q11}, StInv 11 m11 →
            lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m11 Q11
              (fun _ _ _ _ => False) →
            lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m11
              (fun (ok, err, ()) m12 => Q11 (ok, err, ()) m12 ∧
                (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 12 m12))
              (fun _ _ _ _ => False)) ∧
          (∀ {m12 pool2 env2 addD addSz Q12}, StInv 12 m12 →
            (∃ R, (cell64 (self + 8#64) pool2 ⋆ R) m12) →
            (∃ R, (cell64 (self + 16#64) env2 ⋆ R) m12) →
            (∃ R, (cell64 (self + 240#64) addD ⋆ R) m12) →
            (∃ R, (cell64 (self + 248#64) addSz ⋆ R) m12) →
            Γext "lk_env_update_clean_induct_block" ty5 [i32]
              (rt, pool2, env2, addD, addSz, ()) m12 Q12 (fun _ _ _ _ => False) →
            Γext "lk_env_update_clean_induct_block" ty5 [i32]
              (rt, pool2, env2, addD, addSz, ()) m12
              (fun r m13 => Q12 r m13 ∧ StInv 13 m13) (fun _ _ _ _ => False)) ∧
          (∀ {m13}, StInv 13 m13 →
            SfIndStateOwned den CorePres rt envPtr self m13 ∧
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den.denEnv m13 envPtr lkenv' ∧ CorePres stWrap decl' m13 ∧
              LkIndPhase1RunFacts InBound7 budSub lkenv lkenv' env lps np tys vd okInd ∧
              (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
                vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC)) := by
      intro self m0 hne hPinP hPinE hp0
      obtain ⟨vd, LoopInv, hL0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12,
        hS13⟩ := hAfter0 hne hPinP hPinE hp0
      exists remLoopsStInv budSub den CorePres env lkenv rt pool envPtr stWrap decl' self lps np tys
        vd LoopInv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨hL0, hPinP, hPinE⟩
      · intro _ ⟨_, hp, he⟩; exact ⟨hp, he⟩
      · intro _ _ ⟨hl0, _, _⟩ hlps hnd1; exact hS1 hl0 hlps hnd1
      · intro _ _ hl1 h2; exact hS2 hl1 h2
      · intro _ _ hl2 h3; exact hS3 hl2 h3
      · intro _ _ hl3 h4
        obtain ⟨hRes, hTL, hCL, hCarry4⟩ := hS4 hl3
        have hA := sfIndStage4_initKTarget_inner hRes hTL hCL h4
        have hB := hCarry4 _ hA
        exact lkIndInitKTargetSpec_mono_t _ _ _ _ _ _ hB
          fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨hq, hk⟩, hl4⟩ => ⟨hq, fun h0 => ⟨hl4 h0, hk h0⟩⟩
      · intro _ _ ⟨hl4, hK4⟩ h5
        obtain ⟨hndL, hNZ, hTL, hNE, hCL, hEta⟩ := hS5 hl4
        have hA := sfIndStage5_largeElim_inner hNZ hTL hNE hCL hEta hK4 h5
        exact lkIndCheckLargeElimSpec_mono_t _ _ _ _ _ _ hA
          fun ⟨rc, ⟨⟩⟩ m5 ⟨hq, h0⟩ => ⟨hq, fun hrc0 =>
            let ⟨hmEq, hcan⟩ := h0 hrc0
            ⟨hmEq ▸ hl4, hndL, hcan⟩⟩
      · intro _ _ ⟨hl4, hndL, hLE5⟩ h6
        have hA := sfIndStage6_initElimLevel_inner hndL hLE5 h6
        have hB := hS6 hl4 hLE5 hA
        exact lkIndInitElimLevelSpec_mono_t
          (lkIndPre34_mkUName_mono (Γext := Γext) (Ψ := Ψ) (ro := ro))
          (lkIndPre34_appendIdx_mono (Γext := Γext) (Ψ := Ψ) (ro := ro)) _ _ _ _ _ _ hB
          fun ⟨rc, ⟨⟩⟩ m6 ⟨⟨hq, hel⟩, hl6⟩ => ⟨hq, fun h0 => ⟨hl6 h0, hel h0⟩⟩
      · intro _ _ ⟨hl6, hElim6⟩ h7; exact hS7 hl6 hElim6 h7
      · intro _ _ hl7 h8; exact hS8 hl7 h8
      · intro _ _ hl8 h9; exact hS9 hl8 h9
      · intro _ _ hl9 h10; exact hS10 hl9 h10
      · intro _ _ hl10 h11; exact hS11 hl10 h11
      · intro _ _ hl11 h12; exact hS12 hl11 h12
      · intro _ _ _ _ _ _ hl12 hp2 he2 ha2 hs2 h13
        obtain ⟨stD, rest, d, nms, F, hEnvD, hNmsD, hmD, hPostD⟩ := hS13 hl12 hp2 he2 ha2 hs2
        exact hConj13 _ _ _ _ h13
          ⟨stD, rest, d, nms, F, hEnvD, hNmsD, hmD,
            fun _ d' m13 _ hbag' hEnv' hm13 => hPostD d' m13 hbag' hEnv' hm13⟩
      · intro _ ⟨hOwn13, lkenv', okInd, hD13, hC13, hF13, hC13'⟩
        exact ⟨hOwn13, lkenv', vd, okInd, hD13, hC13, hF13, hC13'⟩
    have hRes := sfIndStage0_stateNew_compiled (Post0 := Post0) hCore hOwn hMid hOut hNew
    refine Eq.mpr ?_ hRes
    congr 1

/-- **Master Inner-Stages Reduction (`sfIndCoreStagesInner7_of_remLoops7`)**:
discharges MR 99's `SfIndCoreStagesInner7` directly on
`Γext := sfCanonΓL1 lkSfRtLiveMod RoState.empty` (for ARBITRARY `Ψ`, `ro`) from
`SfIndCoreRemLoops7` (ONLY the remaining mutating C0 loop stages `2, 3, 7, 8, 9, 10, 11, 12`)
by wiring real compiled Stage 0 (`sfIndStage0_stateNew_compiled`), Stage 4
(`sfIndStage4_initKTarget_inner`), Stage 5 (`sfIndStage5_largeElim_inner`), Stage 6
(`sfIndStage6_initElimLevel_inner`), and Stage 13
(`sfIndStage13_cleanInductBlock_conj_compiled`)! -/
theorem sfIndCoreStagesInner7_of_remLoops7 {budSub : VBudget}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hRem : SfIndCoreRemLoops7 budSub (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den
      DenIndDecl CorePres env lkenv rt pool envPtr opsPtr lps np tys) :
    SfIndCoreStagesInner7 budSub (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den DenIndDecl
      CorePres env lkenv rt pool envPtr opsPtr lps np tys :=
  sfIndCoreStagesInner7_of_remLoops7_gen
    (fun _ _ _ _ h1 h2 => sfIndStage13_cleanInductBlock_conj_compiled hnd h1 h2) hRem

/-- **Capstone 1 (`sfIndCoreEntryFaithful_of_remLoops7`)**:
discharges `SfIndCoreEntryFaithful InBound7` directly on
`sfCanonΓL1 lkSfRtLiveMod RoState.empty` (for ARBITRARY `Ψ`, `ro`) from `SfIndCoreRemLoops7`
(ONLY remaining loop stages `2, 3, 7–12`)! -/
theorem sfIndCoreEntryFaithful_of_remLoops7 {budSub : VBudget}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hRem : SfIndCoreRemLoops7 budSub (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den
      DenIndDecl CorePres env lkenv rt pool envPtr opsPtr lps np tys) :
    SfIndCoreEntryFaithful InBound7 budSub (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den
      DenIndDecl CorePres (SfIndStateOwned den CorePres rt envPtr) env lkenv rt pool envPtr opsPtr
      lps np tys :=
  sfIndCoreEntryFaithful_compiled (sfIndCoreStagesInner7_of_remLoops7 hnd hRem)

/-- **Capstone 2 (`addIndFaithfulB7_of_remLoops7`)**:
plugs `SfNestedInner7` + `SfIndCoreRemLoops7` directly into MR 99's
`addIndFaithfulB7_of_entry7Bundle`, discharging `AddIndFaithfulB7` on
`sfCanonΓL1 lkSfRtLiveMod RoState.empty` (for ARBITRARY `Ψ`, `ro`)! -/
theorem addIndFaithfulB7_of_remLoops7 {budSub : VBudget}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hNest : SfNestedInner7 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den DenIndDecl
      rt pool envPtr declPtr opsPtr lkenv tys)
    (hRem : SfIndCoreRemLoops7 budSub (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den DenIndDecl
      (SfOwnedIndDecl den rt envPtr) env lkenv rt pool envPtr opsPtr lps np tys) :
    AddIndFaithfulB7 budSub
      (lkAddDeclIndFull_addIndSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro)
      den DenIndDecl env lkenv rt pool envPtr declPtr opsPtr lps np tys :=
  addIndFaithfulB7_of_entry7Bundle
    { nested := hNest
    , stages := sfIndCoreStagesInner7_of_remLoops7 hnd hRem }

/-- **Capstone 3 (`sfIndPhase1CompiledBridge7_of_remLoops7`)**:
discharges `#86`'s direct headroom-7 `SfIndPhase1CompiledBridge7` (`InductWFB InBound7`) on
`sfCanonΓL1 lkSfRtLiveMod RoState.empty` (for ARBITRARY `Ψ`, `ro`) from `hNpSmall`,
`hCbs : SfInd6CbSoundOps`, `SfNestedInner7`, and `SfIndCoreRemLoops7` (ONLY remaining loop
stages `2, 3, 7–12`)! -/
theorem sfIndPhase1CompiledBridge7_of_remLoops7 {budSub : VBudget} {Γalg : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {den : Env.InductiveCicBridge.LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hCbs : SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD)
    (hNest : SfNestedInner7 (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den
      (SfIndDeclAt rt lps np tys) rt pool envPtr declPtr opsPtr lkenv tys)
    (hRem : SfIndCoreRemLoops7 budSub (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro den
      (SfIndDeclAt rt lps np tys) (SfOwnedIndDecl den rt envPtr) env lkenv rt pool envPtr opsPtr
      lps np tys) :
    SfIndPhase1CompiledBridge7 budSub (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Ψ ro Γalg den env
      lkenv rt pool envPtr declPtr opsPtr pW pI pC pS pT pD lps np tys :=
  sfIndPhase1CompiledBridge7_of_entry7Bundle hNpSmall hCbs
    { nested := hNest
    , stages := sfIndCoreStagesInner7_of_remLoops7 hnd hRem }

end Reduction

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkIndStateNewTail_mono_s7
#assert_std3 sfIndStage0_stateNew_compiled
#assert_std3 sfIndStage4_initKTarget_inner
#assert_std3 sfIndStage5_largeElim_inner
#assert_std3 sfIndStage6_initElimLevel_inner
#assert_std3 sfCanonΓL1_empty_conj
#assert_std3 sfIndStage13_cleanInductBlock_conj_compiled
#assert_std3 SfIndCoreRemLoops7
#assert_std3 sfIndCoreStagesInner7_of_remLoops7_gen
#assert_std3 sfIndCoreStagesInner7_of_remLoops7
#assert_std3 sfIndCoreEntryFaithful_of_remLoops7
#assert_std3 addIndFaithfulB7_of_remLoops7
#assert_std3 sfIndPhase1CompiledBridge7_of_remLoops7

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Top
