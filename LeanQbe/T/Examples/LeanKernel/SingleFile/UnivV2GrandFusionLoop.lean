/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Gate
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion — Sound Wrapper Chain & Zero-Hook Mode-V/Plain Loop Fusion
(`SingleFile/UnivV2GrandFusionLoop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Decidable Zero-Hook Grand-Fusion Domain (`lkSfV2SingleFileStd3NoMDataNoDefnThmIndDom`):**
   accepts `100%` of malformed streams, valid empty `LKSF` streams (`[]`), AND all `.mdata`-free
   `axDecl`/`quotDecl`/`opaqueDecl`/`mutualDefnDecl` streams (`noDefnThmInd`). Note: starting
   from the empty initial env, valid empty `LKSF` (`[]`) is accepted (`rc = 0`,
   `SfStreamSoundDeclContainsCastB8 []`), while all malformed streams and all non-empty
   `axDecl`/`quotDecl`/`opaqueDecl`/`mutualDefnDecl`-headed streams from the empty initial env
   are rejected (`rc ≠ 0`) by `lk_sf_v2_check_std3_decl` with total memory safety (`XPost := False`,
   `0` leaks).
2. **Sound Acyclic Wrapper Chain (`gfAdPost_has_single_file_std3_sound`):**
   upgrades `v2AlignAdPost_has_single_file_std3` directly onto `v2CheckStd3DeclSoundSpec`
   (certifying `rc = 1#32 → LkDeclStd3GateOk H' envD d` on `LkTwoZoneExtInv + v2HeapInv +
   v2AlignEnvInv` with ZERO `LkMpzAllocClosedOn` on `env`!) inside
   `foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns`.
3. **100% Zero-Soundness-Hook & Zero-Memory-Safety-Hook Loop Fusion
   (`gfZeroHyp_checkFileFromEmpty_sound`, `gfZeroHyp_checkFileModeVWithJit_sound`):**
   proves simultaneous total memory safety (`0` leaks, `XPost := False`) AND
   `rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds` (full `WFStd3CastB`, `TrEnvCastB`,
   `EnvFreshAligned`, declaration containment, and logical consistency!) for BOTH Plain
   (`hooks = 0#64`) AND REAL LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionLoop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinMulti NativeBinWpCore
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp2
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivAddIndTotalSafeBase (lkDecodeTcStateData_preserve_on)
open UnivV2Std3GateWpBase UnivV2Std3GateWpEnv UnivV2Std3GateWpTop
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain
open UnivV2LoopInvAlignState UnivV2LoopInvAlignDecode UnivV2LoopAlignDecodeWpOps
open UnivV2LoopAlignDecodeWpFile UnivV2LoopAlignDecodeWp
open UnivV2LoopAlignPostLeavesBase
open UnivV2LoopAlignPostLeavesGuard UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverLoopStepBase UnivV2LoopAlignDriverDom
open UnivV2LoopAlignDriverTopBase
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2GrandFusionStd3Gate
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GrandFusionLoop leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Decidable Zero-Hook Grand-Fusion Domain & Empty-Stream Soundness -/

public section

/-- Pure check that a decoded `LkDecl` is neither `defnDecl`, `thmDecl`, nor `inductDecl`. -/
@[expose] def gfDeclNoDefnThmInd : LkDecl → Bool
  | .defnDecl _ | .thmDecl _ | .inductDecl _ _ _ _ => false
  | _ => true

/-- Decidable 1-input `.mdata`-free domain for the 100% zero-hook Grand Fusion theorem:
accepts `100%` of malformed streams, valid empty `LKSF` streams (`[]`), AND all `.mdata`-free
`axDecl`/`quotDecl`/`opaqueDecl`/`mutualDefnDecl` streams! -/
@[expose] def lkSfV2SingleFileStd3NoMDataNoDefnThmIndDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => true
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => ds.all gfDeclNoDefnThmInd

theorem lkSfV2SingleFileStd3NoMDataNoDefnThmIndDom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataNoDefnThmIndDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds →
      ∀ d ∈ ds, gfDeclNoDefnThmInd d = true := by
  unfold lkSfV2SingleFileStd3NoMDataNoDefnThmIndDom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds hbs hdec d hd => ?_⟩
  have h2 := h.2; rw [hbs] at h2; dsimp only at h2; rw [hdec] at h2; dsimp only at h2
  exact List.all_eq_true.mp h2 d hd

/-- Empty-stream `SfStreamSoundDeclContainsCastB8 []` witness (0 hypotheses!). -/
theorem gf_streamSoundDeclContains_nil : SfStreamSoundDeclContainsCastB8 [] := by
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hAl0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun nm h => by
    simp [LkEnv.find?, Spec.VEnv.empty] at h ⊢
  exact ⟨VBudget.empty, VBudget.empty, fun _ _ _ _ _ _ => False, {}, Spec.VEnv.empty,
    hTr0.wf_cast, hTr0, hAl0, Spec.VEnv.le_refl _,
    fun hF => wfStd3CastB_consistent_bounded hTr0.wf_cast hF, fun _ h => by simp at h⟩

end

/-! ## 2. Sound Acyclic Driver Wrapper Chain (`gfAdPost_has_single_file_std3_sound`) -/

private theorem gf_specMono_xFree {as bs : List Ty} {S : Spec as bs} (hM : SpecMono S) :
    S.XFree := fun xs m Q X1 X2 hs => hM xs m Q Q X1 X2 hs (fun _ _ h => h)

private theorem gf_tblPtr_mono (ro : RoState) : SpecMono (lkSfV2NativeBinTablePtrRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩

private theorem gf_tblCnt_mono (ro : RoState) : SpecMono (lkSfV2NativeBinTableCountRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩

private theorem gf_mvLen_mono (ro : RoState) : SpecMono (lkSfV2BuiltinMvLenRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩

private theorem gf_mvPtr_mono (ro : RoState) : SpecMono (lkSfV2BuiltinMvPtrRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩

private theorem gf_lkCps_mono {as bs : List Ty} {S : Spec as bs} (hM : SpecMono S)
    {xs : Tup Val as} {m : Mem 64} {Q1 Q2 : Post bs}
    (h : lkCps S xs Q1 m) (hi : ∀ r m', Q1 r m' → Q2 r m') : lkCps S xs Q2 m :=
  hM xs m Q1 Q2 (fun _ _ _ _ => False) (fun _ _ _ _ => False) h hi

private theorem gf_arenaSpec_mono {S_init : Spec [i64] []} {S_add : Spec [i64, i64, i64] [i64]}
    {S_run : Spec [i64, i64, i64, i64, i64] [i64]} {S_dest : Spec [i64] []}
    (hI : SpecMono S_init) (hA : SpecMono S_add) (hR : SpecMono S_run) (hD : SpecMono S_dest) :
    SpecMono (lkSfCheckArenaNativeSpec S_init S_add S_run S_dest) := by
  rintro ⟨rt, sl, fp, fl, mp, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfCheckArenaNativeSpec] at h ⊢
  have hWr : ∀ {k1 k2 : Mem 64 → Prop},
      sfWriteOptU64 oh 0#64 m k1 → (∀ m', k1 m' → k2 m') → sfWriteOptU64 oh 0#64 m k2 := by
    intro k1 k2 h1 h2; dsimp only [sfWriteOptU64] at h1 ⊢
    by_cases h0 : oh = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact h2 _ h1
    · rw [ite_eq_right h0] at h1 ⊢; rcases h1 with ⟨v, R, hm, hk⟩
      exact ⟨v, R, hm, fun m' hm' => h2 _ (hk m' hm')⟩
  refine hWr h fun m1 h1 => ?_
  by_cases hb : rt = 0#64 ∨ sl.ult 4096#64 = true
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hb] at h1 ⊢
  refine gf_lkCps_mono hI h1 fun () m2 h2 => gf_lkCps_mono hA h2 fun ⟨ok, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases ho : ok = 0#64
  · rw [ite_eq_left ho] at h3 ⊢; exact gf_lkCps_mono hD h3 fun () _ => hi _ _
  rw [ite_eq_right ho] at h3 ⊢
  refine gf_lkCps_mono hR h3 fun ⟨rc, ⟨⟩⟩ m4 ⟨lk, Rl, hm4, h4⟩ =>
    ⟨lk, Rl, hm4, gf_lkCps_mono hD h4 fun () _ => hi _ _⟩

private theorem gf_extendFnEnv_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) (fun _ _ _ _ h => False.elim h) _ _
    (hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs))⟩

private theorem gf_extendFnEnv_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs} (hxb : EnvXFree Γ)
    (hG : Γ.Has g S) (hne : g ≠ f.name) : (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact hxb _ _ _ _ _ _ _ _ (hG xs m Q X hs)

private theorem gf_foldFnEnv_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs} (hxb : EnvXFree Γ)
    (hG : Γ.Has g S) (hnin : g ∉ fs.map Fn.name) : (foldFnEnv ro Ψ Γ fs).Has g S := by
  induction fs generalizing Γ with
  | nil => exact fun xs m Q X hs => hxb _ _ _ _ _ _ _ _ (hG xs m Q X hs)
  | cons f fs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnin
    exact ih (extendFnEnv_xFree ro Ψ Γ f) (gf_extendFnEnv_prev hxb hG hnin.1) hnin.2

private def gfAdPostPreStd3 : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns
private def gfAdPostPreDeclHooks : List Fn :=
  gfAdPostPreStd3 ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]
private def gfAdPostPreFileEmpty : List Fn :=
  lkSfV2AdPostPreDeclsHooks ++ [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls]
private def gfAdPostPreModeV : List Fn :=
  gfAdPostPreFileEmpty ++
    [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native]
private def gfAdPostPreRunArena : List Fn :=
  gfAdPostPreModeV ++ [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v]
private def gfAdPostPreArena : List Fn :=
  gfAdPostPreRunArena ++ [lk_sf_v2_run_arena_decoded]
private def gfAdPostPreStd3Entry : List Fn :=
  gfAdPostPreArena ++ [lk_sf_v2_check_arena_native]

private theorem gf_adPost_splits :
    lkSfV2AdPostFns = gfAdPostPreStd3 ++ (lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb] ++
      lkSfV2EntrySrc_fns.drop 1) ∧
    lkSfV2AdPostFns = gfAdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1 ∧
    lkSfV2AdPostFns = lkSfV2AdPostPreDeclsHooks ++ lkSfV2EntrySrc_fns.drop 3 ∧
    lkSfV2AdPostFns = gfAdPostPreFileEmpty ++ lkSfV2EntrySrc_fns.drop 5 ∧
    lkSfV2AdPostFns = gfAdPostPreModeV ++ lkSfV2EntrySrc_fns.drop 8 ∧
    lkSfV2AdPostFns = gfAdPostPreRunArena ++ lkSfV2EntrySrc_fns.drop 10 ∧
    lkSfV2AdPostFns = gfAdPostPreArena ++ lkSfV2EntrySrc_fns.drop 11 ∧
    lkSfV2AdPostFns = gfAdPostPreStd3Entry ++ [lk_sf_v2_check_single_file_std3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [lkSfV2AdPostFns, gfAdPostPreStd3Entry, gfAdPostPreArena, gfAdPostPreRunArena,
      gfAdPostPreModeV, gfAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks, gfAdPostPreDeclHooks,
      gfAdPostPreStd3, lkSfV2EntrySrc_fns, List.drop]
     simp only [List.append_assoc, List.cons_append, List.nil_append])

private theorem gf_pre_not_in_adPost {pre suf : List Fn}
    (hSp : lkSfV2AdPostFns = pre ++ suf) (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) {g : Sym} {as bs : List Ty} {S : Spec as bs} (hG : Γ0.Has g S)
    (hNotAll : g ∉ lkSfV2AdPostFns.map Fn.name) :
    (foldFnEnv ro Ψ Γ0 pre).Has g S :=
  gf_foldFnEnv_prev hxb hG fun hm =>
    hNotAll (hSp ▸ List.map_append .. ▸ List.mem_append_left _ hm)

private theorem gf_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  unfold sfCanonΓL1
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns)
      envDomSub_bot

private theorem gf_sfCanonΓL1_xFree (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

private def gfStd3L1Callees : List SigEntry :=
  [ ("lk_sf_env_find_local", [i64, i64, i64], [i64])
  , ("lk_is_scalar", [i64], [i32])
  , ("lk_obj_tag", [i64], [i32])
  , ("lk_ctor_get", [i64, i32], [i64])
  , ("lk_ctor_get_uint8", [i64, i32], [i32])
  , ("lk_dec", [i64, i64], [i32])
  , ("lk_decl_kind", [i64], [i32])
  , ("lk_decl_is_unsafe_induct", [i64], [i32])
  , ("lk_decl_induct_types", [i64], [i64])
  , ("lk_indtype_name", [i64], [i64])
  , ("lk_indtype_ctors", [i64], [i64])
  , ("lk_ctor_decl_name", [i64], [i64])
  , ("lk_sc_name_is_str1", [i64, i64, i64, i64], [i32])
  , ("lk_sc_name_is_str2", [i64, i64, i64, i64, i64, i64], [i32])
  , ("lk_sc_lvl_is_param", [i64, i64, i64], [i32])
  , ("lk_sc_expr_is_bvar", [i64, i64], [i32])
  , ("lk_sc_expr_is_sort_zero", [i64], [i32])
  , ("lk_sc_expr_is_const1_lvl", [i64, i64, i64, i64, i32, i64], [i32])
  , ("lk_sc_std_quot_tag", [i64], [i32])
  , ("lk_sc_check_canon_std3_axiom", [i64, i64], [i32]) ]

private theorem gf_v2DeclHooks_sound_at_preDeclsHooks_gen
    (S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (hAdM : SpecMono S_ad)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hAdPreDH : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl" S_ad) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSoundSpec
        c0MheapMallocSpec c0MheapFreeSpec S_ad) := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  let ΓpreStd3 := foldFnEnv ro Ψ Γ0 gfAdPostPreStd3
  have hShortPre : ΓpreStd3.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]) :=
    gf_pre_not_in_adPost (by
      have h := gf_adPost_splits.1; rw [List.append_assoc] at h; exact h) ro Ψ hxb hShortNm
      (by decide)
  have hS3 : (foldFnEnv ro Ψ ΓpreStd3 lkSfV2Std3Src_fns).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
    let ΓL := sfCanonΓL1 lkSfRtLiveMod ro
    let ΓG := foldFnEnv ro sfBotCodeSpec ΓL lkSfV2GuardSrc_fns
    let ΓSG := foldFnEnv ro sfBotCodeSpec ΓG [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
    have hStrWf : lk_v2_ind_mk_short_str.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_str (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hNmWf : lk_v2_ind_mk_short_name.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_name (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hStrLe : ∀ xs m Q X, extendFnEnv ro sfBotCodeSpec ΓG lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X →
        extendFnEnv ro sfBotCodeSpec ΓL lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; dsimp only [extendFnEnv] at h ⊢
      have hEqStr : "lk_v2_ind_mk_short_str" = lk_v2_ind_mk_short_str.name := rfl
      rw [ite_eq_left hEqStr] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hStrWf
        (allowed := [("lk_alloc_string", [i64, i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_singleton] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      dsimp only [ΓG] at hg
      rw [foldFnEnv_eq_of_not_mem (by decide : "lk_alloc_string" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
        at hg
      exact gf_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ _ hg
    have hNmLe : ∀ xs m Q X, ΓSG "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X →
        ΓpreStd3 "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; apply hShortPre xs m Q X
      dsimp only [ΓSG, foldFnEnv, extendFnEnv] at h ⊢
      have hEqNm : "lk_v2_ind_mk_short_name" = lk_v2_ind_mk_short_name.name := rfl
      rw [ite_eq_left hEqNm] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hNmWf
        (allowed := [lk_v2_ind_mk_short_str.sig, ("lk_name_anon", [], [i64]),
          ("lk_name_mk_str", [i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hStrLe x m' P E hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_anon" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_anon" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg
        exact hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_mk_str" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_mk_str" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg
        exact hg
    have hPreAgree : ∀ g a b,
        (g, a, b) ∈ gfStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig] →
        ∀ xs m P E, ΓSG g a b xs m P E → ΓpreStd3 g a b xs m P E := by
      intro g a b hm xs m P E hg
      rcases List.mem_append.mp hm with hmL | hmN
      · have hninG : g ∉ (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
            lk_v2_ind_mk_short_name]).map Fn.name := by
          intro hbad
          have hD : gfStd3L1Callees.all (fun s =>
              !((lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
                lk_v2_ind_mk_short_name]).map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hninP : g ∉ gfAdPostPreStd3.map Fn.name := by
          intro hbad
          have hD : gfStd3L1Callees.all (fun s =>
              !(gfAdPostPreStd3.map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hEqG : ΓSG = foldFnEnv ro sfBotCodeSpec ΓL
            (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]) := by
          dsimp only [ΓSG, ΓG]
          rw [foldFnEnv_append ro sfBotCodeSpec (gf_sfCanonΓL1_xFree ro)]
        rw [hEqG, foldFnEnv_eq_of_not_mem hninG] at hg
        exact gf_foldFnEnv_prev hxb (fun x m' Q' X' h => hL1Ro _ _ _ x m' Q' X' h) hninP
          xs m P E (gf_sfCanonΓL1_xFree ro g a b xs m P _ E hg)
      · simp only [List.mem_singleton] at hmN; rcases hmN with ⟨rfl, rfl, rfl⟩
        exact hNmLe xs m P E hg
    have hStep1 : ∀ (allowed : List SigEntry) (f : Fn) (Γ1 Γ2 : Env),
        f.Wf → f.callsOk allowed [] →
        (∀ g a b, (g, a, b) ∈ allowed → ∀ xs m P E, Γ1 g a b xs m P E → Γ2 g a b xs m P E) →
        ∀ g a b, (g, a, b) ∈ f.sig :: allowed →
          ∀ xs m P E, extendFnEnv ro sfBotCodeSpec Γ1 f g a b xs m P E →
            extendFnEnv ro Ψ Γ2 f g a b xs m P E := by
      intro allowed f Γ1 Γ2 hwf hc hA g a b hm xs m P E hg
      by_cases hgf : g = f.name
      · subst hgf; dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_left rfl] at hg ⊢
        obtain ⟨rfl, rfl, hw⟩ := hg
        exact ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hwf hc hA xs m P _ hw⟩
      · dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_right hgf] at hg ⊢
        rcases List.mem_cons.mp hm with hEq | hIn
        · exact absurd (congrArg Prod.fst hEq) hgf
        · exact hA g a b hIn xs m P _ hg
    let A0 := gfStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig]
    have h1 := hStep1 A0 lk_sf_v2_env_has_canon_eq ΓSG ΓpreStd3
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) hPreAgree
    have h2 := hStep1 _ lk_sf_v2_env_has_canon_iff _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h1
    have h3 := hStep1 _ lk_sf_v2_env_has_canon_nonempty _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h2
    have h4 := hStep1 _ lk_sf_v2_env_has_canon_quot_types _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h3
    have h5 := hStep1 _ lk_sf_v2_check_std3_decl _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h4
    intro xs m Q X hs
    have hGate := sfV2Std3GateEnv_has_v2_check_std3_decl_sound ro sfBotCodeSpec hndRt xs m Q X hs
    have hGateEq : sfV2Std3GateEnv ro sfBotCodeSpec =
        foldFnEnv ro sfBotCodeSpec ΓSG lkSfV2Std3Src_fns := by
      unfold sfV2Std3GateEnv sfV2Std3GateFns; dsimp only [ΓSG, ΓG, ΓL]
      rw [foldFnEnv_append ro sfBotCodeSpec (gf_sfCanonΓL1_xFree ro)]
      rw [foldFnEnv_append ro sfBotCodeSpec (gf_sfCanonΓL1_xFree ro)]
    rw [hGateEq] at hGate
    exact h5 "lk_sf_v2_check_std3_decl" [i64, i64, i64, i64] [i32] (List.mem_cons_self)
      xs m Q X hGate
  let ΓpreDH := foldFnEnv ro Ψ Γ0 gfAdPostPreDeclHooks
  have hS3PreDH : ΓpreDH.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSoundSpec := by
    dsimp only [ΓpreDH, gfAdPostPreDeclHooks]
    rw [foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]
    exact gf_extendFnEnv_prev (foldFnEnv_xFree _ _ _ _) hS3 (by decide)
  have hAdPreDH' : ΓpreDH.Has "lk_env_add_decl" S_ad := hAdPreDH
  have hGdPreDH : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec :=
    gf_pre_not_in_adPost gf_adPost_splits.2.1 ro Ψ hxb hGd (by decide)
  have hMalPreDH : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    gf_pre_not_in_adPost gf_adPost_splits.2.1 ro Ψ hxb
      (hL1Has (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc RoState.empty hndRt)) (by decide)
  have hFreePreDH : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    gf_pre_not_in_adPost gf_adPost_splits.2.1 ro Ψ hxb
      (hL1Has (FullWpBadHdr.sfCanonΓL1_has_mheap_free RoState.empty hndRt)) (by decide)
  have hDeclM := lkSfV2CheckDeclHooksSpec_mono (ro := ro) v2DeclDepthNoMDataSpec_mono
    v2CheckStd3DeclSoundSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
  have hPreEq : lkSfV2AdPostPreDeclsHooks =
      gfAdPostPreDeclHooks ++ [lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] := by
    dsimp only [lkSfV2AdPostPreDeclsHooks, gfAdPostPreDeclHooks, gfAdPostPreStd3]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hPreEq, foldFnEnv_append ro Ψ hxb]
  refine gf_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
  exact gf_extendFnEnv_self (gf_specMono_xFree hDeclM) fun xs m Q hs =>
    lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ v2DeclDepthNoMDataSpec_mono
      v2CheckStd3DeclSoundSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
      hGdPreDH hS3PreDH hMalPreDH hFreePreDH hAdPreDH' xs m Q _ hs

public section

/-- **Generic Sound Acyclic Driver Wrapper Chain (`gfAdPost_has_single_file_std3_sound_gen`):**
lifts ANY monotone `lk_env_add_decl` spec `S_ad` directly onto `v2CheckStd3DeclSoundSpec` inside
`foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns`! -/
theorem gfAdPost_has_single_file_std3_sound_gen
    (S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32]) (hAdM : SpecMono S_ad)
    {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (S_dom : BitVec 64 → Prop)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hAdPreDH : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl" S_ad) :
    let Γfin := foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns
    let S_decl := lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSoundSpec
      c0MheapMallocSpec c0MheapFreeSpec S_ad
    let S_declsH := lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_decl
    let S_file := lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec
      sfEnvInitSpec lkEnvDestroyExtSpec S_declsH
    let S_modeV := lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
      lkCpp0AccelHooksInitSpec S_file
    let S_run := lkSfV2RunArenaDecodedSpec ro
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)) c0MheapFreeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G))))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G))))
      S_modeV S_file v2FreeModeVSpecSpec v2FreeObjArraySpec
    let S_runShort := lkSfV2RunArenaDecodedSpec ro
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec sfDecodeFileShortSpec
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    let S_arena := lkSfCheckArenaNativeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
      S_run lkRtDestroySpec
    let S_arenaShort := lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      S_runShort lkRtDestroySpec
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arena) ∧
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arenaShort) := by
  intro Γfin S_decl S_declsH S_file S_modeV S_run S_runShort S_arena S_arenaShort
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1RoHas : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1Ro _ _ _ xs m Q X (h xs m Q X hs)
  have hMal := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt)
  have hFree := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hndRt)
  have hEnvInit := hL1RoHas (FullWpL1Check.sfCanonΓL1_has_env_init ro hndRt)
  have hEnvDest := hL1RoHas (UnivArenaDriverWpExt.sfCanonΓL1_has_env_destroy_ext ro hndRt)
  have hRtInit := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_rt_init ro hndRt))
  have hRtInitDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_rt_init ro hndRt)))
  have hAddReg := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_rt_add_region ro hndRt))
  have hAddRegDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_rt_add_region ro hndRt)))
  have hRtDest := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_rt_destroy ro hndRt)
  have hMalRo := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt))
  have hMalRoDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt)))
  have hDecFile := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (sfCanonΓL1_has_decode_file_roDisj_v2NoMdGeom hG ro hndRt))
  have hDecShort := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_decode_file_short ro hndRt)
  have hDecMv := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMdGeom hG ro hndRt))
  have hFreeMv := hL1RoHas (sfCanonΓL1_has_v2_free_mode_v_spec ro hndRt)
  have hFreeArr := hL1RoHas (sfCanonΓL1_has_v2_free_obj_array ro hndRt)
  have hDeclAt := gf_v2DeclHooks_sound_at_preDeclsHooks_gen S_ad hAdM ro Ψ hxb hL1 hL1Ro hShortNm
    hGd hAdPreDH
  have hDeclM := lkSfV2CheckDeclHooksSpec_mono (ro := ro) v2DeclDepthNoMDataSpec_mono
    v2CheckStd3DeclSoundSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
  have hDeclsM := lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hDeclM
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono hDeclsM
  have hMvM := @lkSfV2CheckFileModeVWithJitSpec_mono ro _ _ _ _ _ _ _ _ (gf_tblPtr_mono ro)
    (gf_tblCnt_mono ro) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m hFileM
  have hMalDomM := dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
  have hDecFM : SpecMono (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
      (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G)))) :=
    dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem fun xs m Q1 Q2 X1 X2 h hi =>
      univDecodeFileNo13Spec_mono (lkDecodeModelV2NoMdGeom G) xs m Q1 Q2 X1 X2 h hi)
  have hDecMvM : SpecMono (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
      (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G)))) :=
    dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem fun xs m Q1 Q2 X1 X2 h hi =>
      univDecodeModeVBlobRoNo13Spec_mono ro (lkDecodeModelV2NoMdGeom G) xs m Q1 Q2 X1 X2 h hi)
  have hShM : SpecMono sfDecodeFileShortSpec :=
    fun _ _ _ _ _ _ h hi => sfDecodeFileShortSpec_mono _ _ _ _ _ _ h hi
  have hRunM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    hMalDomM c0MheapFreeSpec_mono_d2 hDecFM hDecMvM hMvM hFileM
    v2FreeModeVSpecSpec_mono v2FreeObjArraySpec_mono
  have hRunSM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2 hShM
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h)
  have hRtInitDomM := dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
  have hAddRegDomM := dtDomPresSpec_mono S_dom
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2)
  have hArM := gf_arenaSpec_mono hRtInitDomM hAddRegDomM hRunM lkRtDestroySpec_mono_d2
  have hArSM := gf_arenaSpec_mono
    (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
  have hStdM := lkSfV2CheckSingleFileStd3Spec_mono (gf_mvLen_mono ro) (gf_mvPtr_mono ro) hArM
  have hStdSM := lkSfV2CheckSingleFileStd3Spec_mono (gf_mvLen_mono ro) (gf_mvPtr_mono ro) hArSM
  let Γ1 := foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks
  have hDecls1 : (foldFnEnv ro Ψ Γ0 gfAdPostPreFileEmpty).Has "lk_sf_v2_check_decls_hooks"
      S_declsH := by
    dsimp only [gfAdPostPreFileEmpty]; rw [foldFnEnv_append ro Ψ hxb]
    refine gf_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact gf_extendFnEnv_self (gf_specMono_xFree hDeclsM) fun xs m Q hs =>
      lk_sf_v2_check_decls_hooks_wp ro Γ1 Ψ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hDeclM
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.1 ro Ψ hxb hMal (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.1 ro Ψ hxb hFree (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.1 ro Ψ hxb hStInit (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.1 ro Ψ hxb hStDest (by decide))
        hDeclAt xs m Q _ hs
  let Γ2 := foldFnEnv ro Ψ Γ0 gfAdPostPreFileEmpty
  have hFile2 : (foldFnEnv ro Ψ Γ0 gfAdPostPreModeV).Has "lk_sf_v2_check_file_from_empty"
      S_file := by
    dsimp only [gfAdPostPreModeV]; rw [foldFnEnv_append ro Ψ hxb]
    refine gf_foldFnEnv_prev (fs := [lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native])
      (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact gf_extendFnEnv_self (gf_specMono_xFree hFileM) fun xs m Q hs =>
      lk_sf_v2_check_file_from_empty_wp ro Γ2 Ψ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono hDeclsM
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.1 ro Ψ hxb hMal (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.1 ro Ψ hxb hFree (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.1 ro Ψ hxb hEnvInit (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.1 ro Ψ hxb hEnvDest (by decide))
        hDecls1 xs m Q _ hs
  have hPicIn : ∀ (pre : List Fn) (f : Fn) (suf : List Fn) {S : Spec f.as f.rs},
      f.name ∉ suf.map Fn.name → S.XFree →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro (foldFnEnv ro Ψ Γ0 pre) Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      (foldFnEnv ro Ψ Γ0 (pre ++ f :: suf)).Has f.name S := fun pre f suf {_} hns hxf hwp => by
    rw [foldFnEnv_append ro Ψ hxb]; dsimp only [foldFnEnv]
    exact gf_foldFnEnv_prev (extendFnEnv_xFree _ _ _ _) (gf_extendFnEnv_self hxf hwp) hns
  let pRo0 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns
  have hTblPtr2 : (foldFnEnv ro Ψ Γ0 gfAdPostPreModeV).Has
      "lk_sf_v2_native_bin_table_ptr" (lkSfV2NativeBinTablePtrRoSpec ro) := by
    let suf := [lk_sf_v2_native_bin_table_count, lk_sf_v2_builtin_mv_ptr,
      lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hSp : gfAdPostPreModeV = pRo0 ++ lk_sf_v2_native_bin_table_ptr :: suf := by
      dsimp only [gfAdPostPreModeV, gfAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks,
        pRo0, suf, lkSfV2NbRoAccessor_fns, lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) (gf_specMono_xFree (gf_tblPtr_mono ro))
      (fun xs m Q hs => lk_sf_v2_native_bin_table_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hTblCnt2 : (foldFnEnv ro Ψ Γ0 gfAdPostPreModeV).Has
      "lk_sf_v2_native_bin_table_count" (lkSfV2NativeBinTableCountRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] ++
      lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hSp : gfAdPostPreModeV = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr]) ++
        lk_sf_v2_native_bin_table_count :: suf := by
      dsimp only [gfAdPostPreModeV, gfAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks,
        pRo0, suf, lkSfV2NbRoAccessor_fns, lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) (gf_specMono_xFree (gf_tblCnt_mono ro))
      (fun xs m Q hs => lk_sf_v2_native_bin_table_count_wpRoInd ro _ _ xs m Q _ hs)
  let Γ3 := foldFnEnv ro Ψ Γ0 gfAdPostPreModeV
  have hMv3 : (foldFnEnv ro Ψ Γ0 gfAdPostPreRunArena).Has
      "lk_sf_v2_check_file_mode_v_with_jit" S_modeV := by
    dsimp only [gfAdPostPreRunArena]; rw [foldFnEnv_append ro Ψ hxb]
    refine gf_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact gf_extendFnEnv_self (gf_specMono_xFree hMvM) fun xs m Q hs =>
      lk_sf_v2_check_file_mode_v_with_jit_wp ro Γ3 Ψ (gf_tblPtr_mono ro) (gf_tblCnt_mono ro)
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
        lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m hFileM
        hTblPtr2 hTblCnt2
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.1 ro Ψ hxb hMal (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.1 ro Ψ hxb hFree (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.1 ro Ψ hxb hStInit (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.1 ro Ψ hxb hStDest (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.1 ro Ψ hxb hHkInit (by decide))
        hFile2 xs m Q _ hs
  have hFile3 : (foldFnEnv ro Ψ Γ0 gfAdPostPreRunArena).Has "lk_sf_v2_check_file_from_empty"
      S_file := by
    dsimp only [gfAdPostPreRunArena]; rw [foldFnEnv_append ro Ψ hxb]
    exact gf_foldFnEnv_prev (foldFnEnv_xFree _ _ _ _) hFile2 (by decide)
  let Γ4 := foldFnEnv ro Ψ Γ0 gfAdPostPreRunArena
  have hRun4 : (foldFnEnv ro Ψ Γ0 gfAdPostPreArena).Has "lk_sf_v2_run_arena_decoded" S_run := by
    dsimp only [gfAdPostPreArena]; rw [foldFnEnv_append ro Ψ hxb]
    exact gf_extendFnEnv_self (gf_specMono_xFree hRunM) fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro Γ4 Ψ hMalDomM
        c0MheapFreeSpec_mono_d2 hDecFM hDecMvM hMvM hFileM
        v2FreeModeVSpecSpec_mono v2FreeObjArraySpec_mono
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hMalRoDom (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hFree (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hDecFile (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hDecMv (by decide))
        hMv3 hFile3
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hFreeMv (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hFreeArr (by decide))
        xs m Q _ hs
  have hRun4S : (foldFnEnv ro Ψ Γ0 gfAdPostPreArena).Has "lk_sf_v2_run_arena_decoded"
      S_runShort := by
    dsimp only [gfAdPostPreArena]; rw [foldFnEnv_append ro Ψ hxb]
    exact gf_extendFnEnv_self (gf_specMono_xFree hRunSM) fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro Γ4 Ψ (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
        c0MheapFreeSpec_mono_d2 hShM (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hMalRo (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hFree (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.1 ro Ψ hxb hDecShort (by decide))
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) xs m Q _ hs
  let Γ5 := foldFnEnv ro Ψ Γ0 gfAdPostPreArena
  have hAr5 : (foldFnEnv ro Ψ Γ0 gfAdPostPreStd3Entry).Has "lk_sf_v2_check_arena_native"
      S_arena := by
    dsimp only [gfAdPostPreStd3Entry]; rw [foldFnEnv_append ro Ψ hxb]
    exact gf_extendFnEnv_self (gf_specMono_xFree hArM) fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro Γ5 Ψ
        hRtInitDomM hAddRegDomM hRunM lkRtDestroySpec_mono_d2
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hRtInitDom (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hAddRegDom (by decide))
        hRun4
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hRtDest (by decide))
        xs m Q _ hs
  have hAr5S : (foldFnEnv ro Ψ Γ0 gfAdPostPreStd3Entry).Has "lk_sf_v2_check_arena_native"
      S_arenaShort := by
    dsimp only [gfAdPostPreStd3Entry]; rw [foldFnEnv_append ro Ψ hxb]
    exact gf_extendFnEnv_self (gf_specMono_xFree hArSM) fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro Γ5 Ψ
        (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
        (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hRtInit (by decide))
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hAddReg (by decide))
        hRun4S
        (gf_pre_not_in_adPost gf_adPost_splits.2.2.2.2.2.2.1 ro Ψ hxb hRtDest (by decide))
        xs m Q _ hs
  have hMvPtr5 : (foldFnEnv ro Ψ Γ0 gfAdPostPreStd3Entry).Has "lk_sf_v2_builtin_mv_ptr"
      (lkSfV2BuiltinMvPtrRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hSp : gfAdPostPreStd3Entry =
        (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]) ++
        lk_sf_v2_builtin_mv_ptr :: suf := by
      dsimp only [gfAdPostPreStd3Entry, gfAdPostPreArena, gfAdPostPreRunArena, gfAdPostPreModeV,
        gfAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks, pRo0, suf, lkSfV2NbRoAccessor_fns,
        lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) (gf_specMono_xFree (gf_mvPtr_mono ro))
      (fun xs m Q hs => lk_sf_v2_builtin_mv_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hMvLen5 : (foldFnEnv ro Ψ Γ0 gfAdPostPreStd3Entry).Has "lk_sf_v2_builtin_mv_len"
      (lkSfV2BuiltinMvLenRoSpec ro) := by
    let suf := lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hSp : gfAdPostPreStd3Entry =
        (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
          lk_sf_v2_builtin_mv_ptr]) ++ lk_sf_v2_builtin_mv_len :: suf := by
      dsimp only [gfAdPostPreStd3Entry, gfAdPostPreArena, gfAdPostPreRunArena, gfAdPostPreModeV,
        gfAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks, pRo0, suf, lkSfV2NbRoAccessor_fns,
        lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) (gf_specMono_xFree (gf_mvLen_mono ro))
      (fun xs m Q hs => lk_sf_v2_builtin_mv_len_wpRoInd ro _ _ xs m Q _ hs)
  let Γ6 := foldFnEnv ro Ψ Γ0 gfAdPostPreStd3Entry
  constructor
  · dsimp only [Γfin]; rw [gf_adPost_splits.2.2.2.2.2.2.2, foldFnEnv_append ro Ψ hxb]
    exact gf_extendFnEnv_self (gf_specMono_xFree hStdM) fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro Γ6 Ψ (gf_mvLen_mono ro) (gf_mvPtr_mono ro) hArM
        hMvLen5 hMvPtr5 hAr5 xs m Q _ hs
  · dsimp only [Γfin]; rw [gf_adPost_splits.2.2.2.2.2.2.2, foldFnEnv_append ro Ψ hxb]
    exact gf_extendFnEnv_self (gf_specMono_xFree hStdSM) fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro Γ6 Ψ (gf_mvLen_mono ro) (gf_mvPtr_mono ro) hArSM
        hMvLen5 hMvPtr5 hAr5S xs m Q _ hs

/-- **Sound Acyclic Driver Wrapper Chain (`gfAdPost_has_single_file_std3_sound`):**
upgrades `v2AlignAdPost_has_single_file_std3` directly onto `v2CheckStd3DeclSoundSpec` inside
`foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns`! -/
theorem gfAdPost_has_single_file_std3_sound {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (S_dom : BitVec 64 → Prop)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec) :
    let Γfin := foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns
    let S_decl := lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSoundSpec
      c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ)
    let S_declsH := lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_decl
    let S_file := lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec
      sfEnvInitSpec lkEnvDestroyExtSpec S_declsH
    let S_modeV := lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
      lkCpp0AccelHooksInitSpec S_file
    let S_run := lkSfV2RunArenaDecodedSpec ro
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)) c0MheapFreeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G))))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G))))
      S_modeV S_file v2FreeModeVSpecSpec v2FreeObjArraySpec
    let S_runShort := lkSfV2RunArenaDecodedSpec ro
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec sfDecodeFileShortSpec
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    let S_arena := lkSfCheckArenaNativeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
      S_run lkRtDestroySpec
    let S_arenaShort := lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      S_runShort lkRtDestroySpec
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arena) ∧
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arenaShort) := by
  have hAdPreDH : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (v2EnvAddDeclNonIndSpec Ψ) := by
    have hSp : lkSfV2AdPostPreDeclHooks =
        lkAddDecl_fns ++ (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
          lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
      dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
    rw [hSp, foldFnEnv_append ro Ψ hxb]
    exact gf_foldFnEnv_prev (foldFnEnv_xFree _ _ _ _)
      (v2AdPost_has_env_add_decl_v2 ro Ψ hxb hL1) (by decide)
  exact gfAdPost_has_single_file_std3_sound_gen (v2EnvAddDeclNonIndSpec Ψ)
    (v2EnvAddDeclNonIndSpec_mono (Ψ := Ψ)) hG S_dom ro Ψ hxb hL1 hL1Ro hShortNm hGd hStInit
    hStDest hHkInit hAdPreDH

end

/-! ## 3. Zero-Hook Grand-Fusion Loop (Both Plain `hooks = 0#64` AND Live Mode-V `hooks ≠ 0#64`) -/

private theorem gf_gateOk_empty_slots_false {H : LkHeapMap} {ed : LkDecodeEnvData} {d : LkDecl}
    (hSl : ed.slots = []) (hNo : gfDeclNoDefnThmInd d = true)
    (hGate : LkDeclStd3GateOk H ed d) : False := by
  cases d with
  | defnDecl _ | thmDecl _ | inductDecl _ _ _ _ => simp [gfDeclNoDefnThmInd] at hNo
  | opaqueDecl _ | mutualDefnDecl _ => exact hGate
  | quotDecl =>
    simp [LkDeclStd3GateOk, LkEnvHasCanonEq, LkEnvHasEntry, hSl] at hGate
  | axDecl av =>
    simp [LkDeclStd3GateOk, LkEnvHasCanonEq, LkEnvHasCanonIff, LkEnvHasCanonNonempty,
      LkEnvHasCanonQuotTypes, LkEnvHasEntry, hSl] at hGate

private theorem gf_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hSub : ∀ q, S1 q → S2 q) (hcl : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  obtain ⟨S_ok, _, hCl, hRt⟩ := hcl
  refine ⟨fun p => S_ok p ∧ HeapReach H S1 p, fun _ h => h.2, fun p ⟨hp, hr⟩ => ?_, fun q hq => ?_⟩
  · obtain ⟨o, hH, hM, hE⟩ := hCl p hp
    exact ⟨o, hH, hM, fun q hq =>
      (hE q hq).imp id (fun h => h.imp id (fun hok => ⟨hok, TwoZoneReach.step hr hq⟩))⟩
  · exact (hRt q (hSub q hq)).imp id (fun h => h.imp id (fun hok => ⟨hok, TwoZoneReach.root hq⟩))

private theorem gf_zeroHyp_declStep {ro : RoState} {Ψ_ad : CodeSpecEnv}
    {rt envRaw stRaw hooks declPtr : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {ex hBag rest : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {d : LkDecl}
    {F_hook : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hDeclNe : declPtr ≠ 0#64)
    (hSl : ed.slots = []) (hNo : gfDeclNoDefnThmInd d = true)
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hTc : v2AlignTcInv (H, ext) stRaw envRaw td)
    (hDecl : LiveDeclIn H declPtr d) (hrootD : 0 < rest declPtr)
    (hInv : v2HeapInv H (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))))
    (hClR : LkMpzAllocClosedOn H (rcSupp rest))
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td F_hook)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F_hook) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      rc ≠ 0#32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd ex (bagAdd td.bag
        (bagAdd hBag rest)))))) H H' →
      v2AlignEnvInv (H', ext) envRaw ed → v2AlignTcInv (H', ext) stRaw envRaw td →
      v2HeapInv H' (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        ed.mem (H', ext) envRaw ⋆ td.mem (H', ext) stRaw rt 0#64 envRaw ⋆ F_hook) m' →
      Q (rc, ()) m') :
    lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSoundSpec
      c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad)
      (rt, 0#64, stRaw, declPtr, 1#32, hooks, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hTc.1.1⟩)]
  have hmCells0 : ∃ R0, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨mT, mR, huT, hdT, hT, hR⟩ := sep_iff.mp (by fperm hm :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m)
    obtain ⟨Ru, hmu⟩ := LkDecodeEnvData.upEnv_zero (by fperm hR : (ed.mem (H, ext) envRaw ⋆ _) mR)
    unfold LkDecodeTcStateData.mem at hT
    exact ⟨_, by have h2 := sep_iff.mpr ⟨mT, mR, huT, hdT, hT, hmu⟩; fperm h2⟩
  obtain ⟨R0, hmR0⟩ := hmCells0
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hEnv.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1.1, not_or.mpr ⟨hDeclNe, by decide⟩⟩)]
  dsimp only [lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hDeclNe, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H (Eq declPtr) :=
    gf_mpzClosed_anti (fun q hq => by subst hq; exact hrootD) hClR
  refine ⟨H, ext, bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))), d,
    ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F_hook,
    hInv, hDecl, hClD, by fperm hm, fun gd m0a _ _ hm0a => ?_⟩
  by_cases hgd2 : gd = 2#32
  · rw [ite_eq_left hgd2]
    exact hQ 15#32 H m0a (by decide) (LkHeapLeOn.refl _ H) hEnv hTc hInv (by fperm hm0a)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32
  · rw [ite_eq_left hgd0]
    exact hQ 13#32 H m0a (by decide) (LkHeapLeOn.refl _ H) hEnv hTc hInv (by fperm hm0a)
  rw [ite_eq_right hgd0]
  dsimp only [lkCps, v2CheckStd3DeclSoundSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1.1, hDeclNe⟩⟩)]
  let restS3 := bagAdd ex (bagAdd td.bag (bagAdd hBag rest))
  have hInvS3 : v2HeapInv H (bagAdd ed.bag restS3) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInv
  have hFrS3 : LkExtFramed ext (ed.mem (H, ext) envRaw ⋆
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F_hook)) := fun q c hqc mx hmx =>
    v2ExtFramed_of_split (H := H) (rt := rt) (pool := 0#64) hSp q c hqc mx (by fperm hmx)
  refine ⟨H, ext, restS3, ed, d, td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F_hook,
    hEnv, hDecl, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 H1 m0b hs3Dom _ _ hGate hleS3 hEnv1 hInvS3' hm0b => ?_⟩
  have hleTd1 : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H1 :=
    hleS3.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hTc1 : v2AlignTcInv (H1, ext) stRaw envRaw td := dl_alignTc_heap_mono hleTd1 hTc
  have hInv1 : v2HeapInv H1 (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInvS3'
  have hm0b' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      ed.mem (H1, ext) envRaw ⋆ td.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ F_hook) m0b := by
    have h1 := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H, ext)) (stB := (H1, ext)) hx
        fun _ _ _ _ h => h) (by fperm hm0b)
    fperm h1
  by_cases hs3_2 : s3 = 2#32
  · rw [ite_eq_left hs3_2]
    exact hQ 15#32 H1 m0b (by decide) hleS3 hEnv1 hTc1 hInv1 hm0b'
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32
  · rw [ite_eq_left hs3_0]
    exact hQ 13#32 H1 m0b (by decide) hleS3 hEnv1 hTc1 hInv1 hm0b'
  rw [ite_eq_right hs3_0]
  have hs3_1 : s3 = 1#32 := by
    rcases hs3Dom with rfl | rfl | rfl
    · exact absurd rfl hs3_0
    · rfl
    · exact absurd rfl hs3_2
  exact False.elim (gf_gateOk_empty_slots_false hSl hNo (hGate hs3_1))

private theorem gf_array64_get_cell {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 base xs ⋆ R) m) :
    ∃ R', (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ R') m := by
  induction xs generalizing base i R with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      simp only [array64_cons] at hm; exact ⟨_, by fperm hm⟩
    | succ k =>
      simp only [array64_cons] at hm
      obtain ⟨R', hR'⟩ := ih (base := base + 8#64) (R := cell64 base x ⋆ R)
        (Nat.lt_of_succ_lt_succ hi) (by fperm hm)
      refine ⟨R', ?_⟩
      have haddr : base + 8#64 + BitVec.ofNat 64 (k * 8) =
          base + BitVec.ofNat 64 ((k + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
        congr 1; omega
      rwa [← haddr]

private theorem gf_env_init_align {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    (hEnvNe : envRaw ≠ 0#64) :
    v2AlignEnvInv (H, ext) envRaw
      { es := 0#64, cap := 0#64, len := 0#64, tombs := 0#64, qi := 256#32, tl := 0#32,
        ver := 0#64, upGen := 0#64, slots := [], tokEs := none } :=
  ⟨⟨hEnvNe, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩,
   fun _ _ h => by cases h⟩

private theorem gf_free_raw_buf_step {rt p : BitVec 64} {cap : Nat} {H : LkHeapMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Mem 64 → Prop}
    (hpNe : p ≠ 0#64) (hpos : 0 < cap) (hpE : ext p = some cap)
    (hFr : LkExtFramed (ext.erase p) F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region p cap ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.erase p) ⋆ F) m' → Q m') :
    lkCps c0MheapFreeSpec (rt, p, ()) (fun () m' => Q m') m := by
  dsimp only [lkCps]
  exact lkTwoZoneExt_free_buf hpNe hpos hpE hFr (by fperm hm) hQ

private theorem gf_tcState_destroy_free_step {rt stRaw envRaw : BitVec 64} {stCap : Nat}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {mH : Mem 64} {m : Mem 64} {Q : Mem 64 → Prop}
    (hStNe : stRaw ≠ 0#64) (h216 : 216 ≤ stCap) (hFitS : stRaw.toNat + stCap < 2 ^ 64)
    (hStE : ext stRaw = some stCap) (hEs0 : ed.es = 0#64)
    (hEmpty : v2TcCacheBufs td = AllocMap.empty)
    (hInv : v2HeapInv H (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))))
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td (region (stRaw + 216#64) (stCap - 216) ⋆
      Eq mH))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH) m)
    (hQ : ∀ H' ext' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd ex (bagAdd hBag rest))))) H H' →
      v2HeapInv H' (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))) →
      (∀ q c, (q = envRaw ∨ q ∈ mH) → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → ext q = some c ∧ q ≠ stRaw) →
      LkExtFramed ext' (ed.mem (H', ext') envRaw ⋆ Eq mH) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed.mem (H', ext') envRaw ⋆ Eq mH) m' →
      Q m') :
    lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m1 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m2 => Q m2) m1) m := by
  have hInvD : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd ex (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv
  have hExtEq : ext = allocMapUnion (v2TcCacheBufs td) ext := by
    funext q; rw [hEmpty]; rfl
  have hDisj : ∀ p, v2TcCacheBufs td p = none ∨ ext p = none := fun p =>
    Or.inl (by rw [hEmpty]; rfl)
  have hFrRest : LkExtFramed ext (region stRaw 216 ⋆
      (ed.mem (H, ext) envRaw ⋆ region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH)) := by
    intro q c hqc mx hmx
    rcases hSp q c hqc with ⟨h0, _⟩ | rfl | rfl | ⟨hne, _⟩ | hT | hF
    · exact absurd rfl h0
    · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    · exact sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
        fun _ hx => dl_env_mem_base hx
    · exact absurd hEs0 hne
    · rw [hEmpty] at hT; cases hT
    · exact sep_mem_of_left (by fperm hmx :
        ((region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH) ⋆ _) mx) hF
  refine lkTwoZoneExt_tcStateDestroy hExtEq hDisj hFrRest hInvD (by fperm hm)
    fun H1 m1 hle1 hInv1 hm1 => ?_
  have hRegS := dl_reg_join (a := stRaw) (n1 := 216) (n2 := stCap - 216) (by omega) (by fperm hm1)
  rw [show 216 + (stCap - 216) = stCap by omega] at hRegS
  have hEdEq : ∀ Hx extX, ed.mem (H, ext) envRaw = ed.mem (Hx, extX) envRaw := fun _ _ => by
    funext mx; unfold LkDecodeEnvData.mem; rw [ite_eq_left hEs0, ite_eq_left hEs0]
  have hStNotEH : stRaw ≠ envRaw ∧ stRaw ∉ mH := by
    refine ⟨fun he => ?_, fun hIn => ?_⟩
    · subst he
      obtain ⟨mR, mE, _, hd0, hR, hE⟩ := sep_iff.mp (by fperm hRegS :
        (region stRaw stCap ⋆ (ed.mem (H, ext) stRaw ⋆ (Eq mH ⋆
          LkTwoZoneExtInv rt H1 LkPersistMap.empty ext))) m1)
      have h0 : stRaw ∈ mR.inter mE := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hE fun _ hx => dl_env_mem_base hx⟩
      rw [hd0] at h0; exact ExtHashMap.not_mem_empty h0
    · obtain ⟨mR, mF, _, hd0, hR, hF⟩ := sep_iff.mp (by fperm hRegS :
        (region stRaw stCap ⋆ (Eq mH ⋆ (ed.mem (H, ext) envRaw ⋆
          LkTwoZoneExtInv rt H1 LkPersistMap.empty ext))) m1)
      have h0 : stRaw ∈ mR.inter mF := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hF fun _ he => he ▸ hIn⟩
      rw [hd0] at h0; exact ExtHashMap.not_mem_empty h0
  have hFrF : LkExtFramed (ext.erase stRaw) (ed.mem (H1, ext.erase stRaw) envRaw ⋆ Eq mH) := by
    intro q c hq mx hmx
    have hqNeS : q ≠ stRaw := fun he => by subst he; simp [AllocMap.erase] at hq
    rw [AllocMap.erase_ne _ hqNeS] at hq
    rcases hSp q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne, _⟩ | hT | hF
    · exact absurd rfl h0
    · exact absurd rfl hqNeS
    · exact sep_mem_of_left hmx fun _ hx => dl_env_mem_base hx
    · exact absurd hEs0 hne
    · rw [hEmpty] at hT; cases hT
    · obtain ⟨mS, _, _, _, hS, _⟩ := sep_iff.mp (by fperm hm1 :
        ((region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH) ⋆ _) m1)
      have hqInSR := hF mS hS
      obtain ⟨mSl, mH0, huSR, _, hSl, hH0⟩ := sep_iff.mp hS; subst hH0
      rw [← huSR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqInSR
      rcases hqInSR with hqSl | hqH
      · exfalso
        obtain ⟨mReg, _, _, _, hReg, _⟩ := sep_iff.mp (by fperm hRegS :
          (region stRaw stCap ⋆ _) m1)
        have hqInReg : q ∈ mReg := by
          have hsp := dl_region_split (p := stRaw) (n1 := 216) (n2 := stCap - 216) (n := stCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hReg)
          rw [sep_emp] at hsp; obtain ⟨_, mSl', hu', _, _, hSl'⟩ := sep_iff.mp hsp
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (UnivAddDeclIndWpBase.region_mem_iff hSl' q).mpr
            ((UnivAddDeclIndWpBase.region_mem_iff hSl q).mp hqSl)
        exact hqNeS (dl_live_in_region_eq (by fperm hRegS :
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ _) m1) hStE hq ⟨mReg, hReg, hqInReg⟩).1
      · exact sep_mem_of_left (by fperm hmx : (Eq mH ⋆ _) mx) fun _ he => he ▸ hqH
  rw [hEdEq H1 (ext.erase stRaw)] at hRegS
  refine gf_free_raw_buf_step hStNe (by omega) hStE hFrF (by fperm hRegS) fun m2 hm2 => ?_
  exact hQ H1 (ext.erase stRaw) m2 hle1
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1)
    (fun q c hq h0 => by
      have hne : q ≠ stRaw := hq.elim (fun h => h ▸ hStNotEH.1.symm)
        (fun h he => hStNotEH.2 (he ▸ h))
      rw [AllocMap.erase_ne _ hne]; exact h0)
    (fun q c hq => by
      have hne : q ≠ stRaw := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hne] at hq; exact ⟨hq, hne⟩)
    hFrF (by fperm hm2)

/-- **Zero-Hook `lk_sf_v2_check_file_from_empty` Fusion (`gfZeroHyp_checkFileFromEmpty_sound`):**
works for BOTH Plain (`hooks = 0#64`) AND LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) with
ZERO soundness hooks and ZERO memory-safety hooks across every `noDefnThmInd` declaration list!
Starting from the empty initial env, `[]` is accepted (`rc = 0`,
`SfStreamSoundDeclContainsCastB8 []`), while any non-empty `noDefnThmInd`-headed stream is
rejected (`rc ≠ 0`) by `lk_sf_v2_check_std3_decl` with total memory safety (`0` leaks). -/
public theorem gfZeroHyp_checkFileFromEmpty_sound {ro : RoState} {Ψ_ad : CodeSpecEnv}
    {rt declsPtr nDecls hooks : BitVec 64} {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {ext : AllocMap} {hBag rest : Bag} {mH : Mem 64} {m : Mem 64}
    {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64)
    (hArrH : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mH)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hNoAll : ∀ d ∈ ds, gfDeclNoDefnThmInd d = true)
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hInv : v2HeapInv H (bagAdd hBag rest))
    (hClAll : LkMpzAllocClosedOn H (rcSupp (bagAdd hBag rest)))
    (hSp : ∀ q c, ext q = some c → q ∈ mH)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Eq mH) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (m' : Mem 64),
      (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd hBag rest))) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd hBag rest)) →
      (∀ q c, q ∈ mH → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → ext q = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ Eq mH) m' → Q (rc, ()) m') :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        lkTcStateDestroyExtSpec
        (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSoundSpec
          c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad)))
      (rt, 0#64, declsPtr, nDecls, hooks, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckFileFromEmptySpec]; rw [ite_eq_right hrtNe]
  refine lkTwoZoneExt_malloc_buf (by fperm hm) fun envRaw m1 hresE => ?_
  rcases hresE with ⟨rfl, hm1⟩ |
    ⟨envCap, hEnvNe, _, h64, _, _, _, hFitE, hEnvNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hQ 15#32 H ext bagEmpty m1 (fun h => by cases h) (LkHeapLeOn.refl _ H)
      (by rwa [bagAdd_empty_left]) (fun _ _ _ h => h) (fun _ _ h => h) (by fperm hm1)
  dsimp only; rw [ite_eq_right hEnvNe]
  rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at h64
  let extE := ext.insert envRaw envCap
  have hKeepE : ∀ q c, ext q = some c → extE q = some c := fun q c hq => by
    have hne : q ≠ envRaw := fun he => by rw [he, hEnvNone] at hq; cases hq
    exact by dsimp only [extE]; rw [AllocMap.insert_ne _ hne]; exact hq
  have hm1a := dl_region_split (p := envRaw) (n1 := 64) (n2 := envCap - 64) (n := envCap)
    (by omega) (by omega) (by fperm hm1 : (region envRaw envCap ⋆ _) m1)
  obtain ⟨mE64, mRE, huE, hdE, hE64, hRE⟩ := sep_iff.mp (by fperm hm1a : (region envRaw 64 ⋆ _) m1)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, hEF0⟩ := dl_region64_to_envFull hE64
  have hm1b := sep_iff.mpr ⟨mE64, mRE, huE, hdE, hEF0, hRE⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, sfEnvInitSpec]
  refine ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, _, by fperm hm1b, fun m2 hm2 => ?_⟩
  let ed0 : LkDecodeEnvData :=
    { es := 0#64, cap := 0#64, len := 0#64, tombs := 0#64, qi := 256#32, tl := 0#32,
      ver := 0#64, upGen := 0#64, slots := [], tokEs := none }
  have hEd0Bag : ed0.bag = bagEmpty := rfl
  have hEd0Mem : ∀ Hx extX, (LkTwoZoneExtInv rt Hx LkPersistMap.empty extX ⋆
      ed0.mem (Hx, extX) envRaw ⋆ region (envRaw + 64#64) (envCap - 64) ⋆ Eq mH) m2 ↔
      (LkTwoZoneExtInv rt Hx LkPersistMap.empty extX ⋆
        lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
        region (envRaw + 64#64) (envCap - 64) ⋆ Eq mH) m2 := fun Hx extX => by
    constructor <;> intro hx
    · have h1 := sep_mono (P := ed0.mem (Hx, extX) envRaw)
        (P' := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64)
        (fun _ h => h.2.2) (by fperm hx)
      fperm h1
    · have h1 := sep_mono
        (P := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64)
        (P' := ed0.mem (Hx, extX) envRaw) (fun _ h => ⟨rfl, rfl, h⟩) (by fperm hx)
      fperm h1
  have hm2Ed : (LkTwoZoneExtInv rt H LkPersistMap.empty extE ⋆ ed0.mem (H, extE) envRaw ⋆
      region (envRaw + 64#64) (envCap - 64) ⋆ Eq mH) m2 := (hEd0Mem H extE).mpr (by fperm hm2)
  have hEnvNotH : envRaw ∉ mH := fun hIn => by
    obtain ⟨mR, mF, _, hd0, hR, hF⟩ := sep_iff.mp (by fperm hm1 : (region envRaw envCap ⋆ (Eq mH ⋆
      LkTwoZoneExtInv rt H LkPersistMap.empty extE)) m1)
    have h0 : envRaw ∈ mR.inter mF := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hF fun _ he => he ▸ hIn⟩
    rw [hd0] at h0; exact ExtHashMap.not_mem_empty h0
  -- Teardown `ed0` + free `envRaw` helper!
  have hDestFreeEnv : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
      (mX : Mem 64),
      (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd hBag rest))) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd hBag rest)) →
      ext' envRaw = some envCap →
      (∀ q c, q ∈ mH → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → q = envRaw ∨ ext q = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed0.mem (H', ext') envRaw ⋆
        region (envRaw + 64#64) (envCap - 64) ⋆ Eq mH) mX →
      lkCps lkEnvDestroyExtSpec (rt, envRaw, ()) (fun () m4 =>
        lkCps c0MheapFreeSpec (rt, envRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) mX := by
    intro rc H' ext' ex' mX hSound hle' hInv' hEnvE' hKeep' hSub' hmX
    have hInvE' : v2HeapInv H' (bagAdd ed0.bag (bagAdd ex' (bagAdd hBag rest))) := by
      rw [hEd0Bag, bagAdd_empty_left]; exact hInv'
    have hFrE' : LkExtFramed (if ed0.es = 0#64 then ext' else ext'.erase ed0.es)
        (region envRaw 64 ⋆ (region (envRaw + 64#64) (envCap - 64) ⋆ Eq mH)) := by
      rw [ite_eq_left rfl]
      intro q c hq mx hmx
      rcases hSub' q c hq with rfl | hExt0
      · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
      · exact sep_mem_of_left (by fperm hmx : (Eq mH ⋆ _) mx) fun _ he => he ▸ hSp q c hExt0
    refine lkTwoZoneExt_envDestroy hFrE' hInvE' (by fperm hmX)
      fun H4 m4 hle4 hInv4 hm4 => ?_
    rw [ite_eq_left rfl] at hm4
    have hRegE := dl_reg_join (a := envRaw) (n1 := 64) (n2 := envCap - 64) (by omega) (by fperm hm4)
    rw [show 64 + (envCap - 64) = envCap by omega] at hRegE
    have hSub4Ext : ∀ q c, (ext'.erase envRaw) q = some c → ext q = some c := by
      intro q c hq
      have hne : q ≠ envRaw := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hne] at hq
      exact (hSub' q c hq).resolve_left hne
    have hFr4 : LkExtFramed (ext'.erase envRaw) (Eq mH) := fun q c hq _ he =>
      he ▸ hSp q c (hSub4Ext q c hq)
    refine gf_free_raw_buf_step hEnvNe (by omega) hEnvE' hFr4 (by fperm hRegE) fun m5 hm5 => ?_
    exact hQ rc H4 (ext'.erase envRaw) ex' m5 hSound
      (lkHeapLeOn_reach_trans hle' (hle4.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
      hInv4
      (fun q c hq h0 => by
        have hne : q ≠ envRaw := fun he => hEnvNotH (he ▸ hq)
        rw [AllocMap.erase_ne _ hne]
        exact hKeep' q c hq h0)
      hSub4Ext (by fperm hm5)
  -- Enter `lkSfCheckDeclsHooksSpec`!
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfCheckDeclsHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hEnvNe⟩)]
  obtain ⟨R_up, hmUp⟩ := LkDecodeEnvData.upEnv_zero
    (by fperm hm2Ed : (ed0.mem (H, extE) envRaw ⋆ _) m2)
  refine ⟨0#64, R_up, hmUp, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  have hNotBadPtr : ¬ (nDecls ≠ 0#64 ∧ declsPtr = 0#64) := fun ⟨h1, h2⟩ => (hArrH h1).1 h2
  rw [ite_eq_right hNotBadPtr]
  -- Malloc `stRaw` (`216` B)!
  refine lkTwoZoneExt_malloc_buf (by fperm hm2Ed) fun stRaw m3 hresS => ?_
  rcases hresS with ⟨rfl, hm3⟩ |
    ⟨stCap, hStNe, _, h216, _, _, _, hFitS, hStNone, _, hm3⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hDestFreeEnv 15#32 H extE bagEmpty m3 (fun h => by cases h) (LkHeapLeOn.refl _ H)
      (by rwa [bagAdd_empty_left]) (AllocMap.insert_self _ _ _)
      (fun q c _ h0 => hKeepE q c h0)
      (fun q c hq => by
        by_cases hqe : q = envRaw; · exact Or.inl hqe
        · dsimp only [extE] at hq; rw [AllocMap.insert_ne _ hqe] at hq; exact Or.inr hq)
      (by fperm hm3)
  dsimp only; rw [ite_eq_right hStNe]
  rw [show (216#64 : BitVec 64).toNat = 216 from rfl] at h216
  let extES := extE.insert stRaw stCap
  have hKeepES : ∀ q c, extE q = some c → extES q = some c := fun q c hq => by
    have hne : q ≠ stRaw := fun he => by rw [he, hStNone] at hq; cases hq
    exact by dsimp only [extES]; rw [AllocMap.insert_ne _ hne]; exact hq
  have hm3a := dl_region_split (p := stRaw) (n1 := 216) (n2 := stCap - 216) (n := stCap)
    (by omega) (by omega) (by fperm hm3 : (region stRaw stCap ⋆ _) m3)
  have hEd0Ext : ed0.mem (H, extE) envRaw = ed0.mem (H, extES) envRaw := by
    funext mx; unfold LkDecodeEnvData.mem; rfl
  rw [hEd0Ext] at hm3a
  let F_envNoVer : Mem 64 → Prop :=
    lkEnvStructMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 ⋆
    cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) 0#64 ⋆
    region (envRaw + 64#64) (envCap - 64) ⋆ region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH
  have hEd0EqVer : ∀ Hx extX,
      (ed0.mem (Hx, extX) envRaw ⋆ region (envRaw + 64#64) (envCap - 64) ⋆
        region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH) =
      (cell64 (envRaw + 40#64) 0#64 ⋆ F_envNoVer) := fun Hx extX => by
    funext mx; apply propext; constructor <;> intro hx
    · have h1 := sep_mono (P := ed0.mem (Hx, extX) envRaw)
        (P' := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64)
        (fun _ h => h.2.2) (by fperm hx)
      unfold lkEnvFullMem at h1; dsimp only [F_envNoVer]; fperm h1
    · have h1 : (lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
          (region (envRaw + 64#64) (envCap - 64) ⋆
           region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH)) mx := by
        unfold lkEnvFullMem; dsimp only [F_envNoVer] at hx; fperm hx
      have h2 := sep_mono
        (P := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64)
        (P' := ed0.mem (Hx, extX) envRaw) (fun _ h => ⟨rfl, rfl, h⟩) h1
      fperm h2
  have hFrInitS : LkExtFramed extES (region stRaw 216 ⋆ (cell64 (envRaw + 40#64) 0#64 ⋆
      F_envNoVer)) := by
    rw [← hEd0EqVer H extES]
    intro q c hq mx hmx
    by_cases hqs : q = stRaw
    · subst hqs; exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    dsimp only [extES] at hq; rw [AllocMap.insert_ne _ hqs] at hq
    by_cases hqe : q = envRaw
    · subst hqe
      exact sep_mem_of_left (by fperm hmx : (ed0.mem (H, extES) q ⋆ _) mx)
        fun _ hx => dl_env_mem_base hx
    dsimp only [extE] at hq; rw [AllocMap.insert_ne _ hqe] at hq
    exact sep_mem_of_left (by fperm hmx : (Eq mH ⋆ _) mx) fun _ he => he ▸ hSp q c hq
  have hm3b : (LkTwoZoneExtInv rt H LkPersistMap.empty extES ⋆ region stRaw 216 ⋆
      (cell64 (envRaw + 40#64) 0#64 ⋆ F_envNoVer)) m3 := by
    rw [← hEd0EqVer H extES]; fperm hm3a
  refine lkTwoZoneExt_tcStateInit hStNe (Or.inr ⟨F_envNoVer, rfl⟩)
    hFrInitS hInv hClAll hm3b
    (fun H' m4 hle' hInv' _ hm4 => by
      dsimp only; rw [ite_eq_left rfl]
      have hm4' : (LkTwoZoneExtInv rt H' LkPersistMap.empty extES ⋆ region stRaw 216 ⋆
          ed0.mem (H', extE) envRaw ⋆ region (envRaw + 64#64) (envCap - 64) ⋆
          region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH) m4 := by
        rw [← hEd0EqVer H' extE] at hm4; fperm hm4
      have hRegS := dl_reg_join (a := stRaw) (n1 := 216) (n2 := stCap - 216) (by omega)
        (by fperm hm4')
      rw [show 216 + (stCap - 216) = stCap by omega] at hRegS
      have hEraseS : extES.erase stRaw = extE := by
        funext q; by_cases hq : q = stRaw
        · subst hq; simp [extES, AllocMap.erase, hStNone]
        · simp [extES, AllocMap.erase, hq]
      have hFrS : LkExtFramed extE (ed0.mem (H', extE) envRaw ⋆
          region (envRaw + 64#64) (envCap - 64) ⋆ Eq mH) := by
        intro q c hq mx hmx
        by_cases hqe : q = envRaw
        · subst hqe
          exact sep_mem_of_left (by fperm hmx : (ed0.mem (H', extE) q ⋆ _) mx)
            fun _ hx => dl_env_mem_base hx
        dsimp only [extE] at hq; rw [AllocMap.insert_ne _ hqe] at hq
        exact sep_mem_of_left (by fperm hmx : (Eq mH ⋆ _) mx) fun _ he => he ▸ hSp q c hq
      refine gf_free_raw_buf_step (cap := stCap) hStNe (by omega) (AllocMap.insert_self _ _ _)
        (by rw [hEraseS]; exact hFrS) (by fperm hRegS) fun m5 hm5 => ?_
      rw [hEraseS] at hm5
      exact hDestFreeEnv 15#32 H' extE bagEmpty m5 (fun h => by cases h) hle'
        (by rwa [bagAdd_empty_left]) (AllocMap.insert_self _ _ _)
        (fun q c _ h0 => hKeepE q c h0)
        (fun q c hq => by
          by_cases hqe : q = envRaw; · exact Or.inl hqe
          · dsimp only [extE] at hq; rw [AllocMap.insert_ne _ hqe] at hq; exact Or.inr hq)
        (by fperm hm5))
    fun nm H4 m4 _ hle4 _ hTc4 hInv4 hCl4 hm4 => ?_
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty extES ⋆
      (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)).mem (H4, extES) stRaw rt 0#64
        envRaw ⋆
      ed0.mem (H4, extES) envRaw ⋆ region (envRaw + 64#64) (envCap - 64) ⋆
      region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH) m4 := by
    rw [← hEd0EqVer H4 extES] at hm4; fperm hm4
  let td0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)
  have hSpES : v2ExtFramedSplit extES 0#64 stRaw envRaw ed0 td0
      (region (stRaw + 216#64) (stCap - 216) ⋆
        (region (envRaw + 64#64) (envCap - 64) ⋆ Eq mH)) := by
    intro q c hq
    by_cases hqs : q = stRaw; · exact Or.inr (Or.inl hqs)
    dsimp only [extES] at hq; rw [AllocMap.insert_ne _ hqs] at hq
    by_cases hqe : q = envRaw; · exact Or.inr (Or.inr (Or.inl hqe))
    dsimp only [extE] at hq; rw [AllocMap.insert_ne _ hqe] at hq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hF =>
      sep_mem_of_left (by fperm hF :
        (Eq mH ⋆ (region (stRaw + 216#64) (stCap - 216) ⋆ region (envRaw + 64#64) (envCap - 64))) _)
        fun _ he => he ▸ hSp q c hq))))
  -- Pack `mH_ext` (`region (envRaw + 64) (envCap - 64) ⋆ Eq mH`) for `gf_tcState_destroy_free_step`
  obtain ⟨mHE, mRemHE, huHE, hdHE, hmHE, hmRemHE⟩ := sep_iff.mp (by fperm hm4' :
    ((region (envRaw + 64#64) (envCap - 64) ⋆ Eq mH) ⋆ _) m4)
  have hm4HE : (LkTwoZoneExtInv rt H4 LkPersistMap.empty extES ⋆ ed0.mem (H4, extES) envRaw ⋆
      td0.mem (H4, extES) stRaw rt 0#64 envRaw ⋆ region (stRaw + 216#64) (stCap - 216) ⋆ Eq mHE)
      m4 := by
    have h := sep_iff.mpr ⟨mHE, mRemHE, huHE, hdHE, rfl, hmRemHE⟩; fperm h
  have hSpHE : v2ExtFramedSplit extES 0#64 stRaw envRaw ed0 td0
      (region (stRaw + 216#64) (stCap - 216) ⋆ Eq mHE) := by
    intro q c hq
    rcases hSpES q c hq with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hF =>
        h6 _ (sep_mono_r (fun _ he => he ▸ hmHE) hF)))))
  have hInv4' : v2HeapInv H4 (bagAdd bagEmpty (bagAdd ed0.bag (bagAdd td0.bag
      (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by rw [hEd0Bag]; dsimp only [td0, bagAdd, bagEmpty]; omega) hInv4
  have hTc4' : v2AlignTcInv (H4, extES) stRaw envRaw td0 := hTc4
  have hFinish : ∀ (rc : BitVec 32) (H5 : LkHeapMap) (m5 : Mem 64),
      (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds) →
      LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd ed0.bag (bagAdd bagEmpty (bagAdd td0.bag
        (bagAdd hBag rest)))))) H4 H5 →
      v2HeapInv H5 (bagAdd bagEmpty (bagAdd ed0.bag (bagAdd td0.bag (bagAdd hBag rest)))) →
      (LkTwoZoneExtInv rt H5 LkPersistMap.empty extES ⋆ ed0.mem (H5, extES) envRaw ⋆
        td0.mem (H5, extES) stRaw rt 0#64 envRaw ⋆ region (stRaw + 216#64) (stCap - 216) ⋆ Eq mHE)
        m5 →
      lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m6 =>
        lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m7 =>
          lkCps lkEnvDestroyExtSpec (rt, envRaw, ()) (fun () m8 =>
            lkCps c0MheapFreeSpec (rt, envRaw, ()) (fun () m9 => Q (rc, ()) m9) m8) m7) m6) m5 := by
    intro rc H5 m5 hSound hle45 hInv5 hm5
    have hTd0Empty : v2TcCacheBufs td0 = AllocMap.empty := by
      unfold td0 LkDecodeTcStateData.init v2TcCacheBufs LkDecodeExprMapData.empty
        LkDecodeExprPsetData.empty; simp
    refine gf_tcState_destroy_free_step hStNe h216 hFitS (AllocMap.insert_self _ _ _) rfl
      hTd0Empty hInv5 hSpHE hm5 fun H6 ext6 m6 hle56 hInv6 hKeep6 hSub6Raw _ hm6 => ?_
    have hle06 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd hBag rest))) H H6 :=
      lkHeapLeOn_reach_trans hle4
        (lkHeapLeOn_reach_trans
          (hle45.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
          (hle56.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
    have hm6' : (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext6 ⋆ ed0.mem (H6, ext6) envRaw ⋆
        region (envRaw + 64#64) (envCap - 64) ⋆ Eq mH) m6 := by
      have h := sep_mono (P := Eq mHE) (fun _ he => he ▸ hmHE) (by fperm hm6); fperm h
    have hSub6 : ∀ q c, ext6 q = some c → q = envRaw ∨ ext q = some c := by
      intro q c hq
      obtain ⟨hInES, hNeS⟩ := hSub6Raw q c hq
      change (extE.insert stRaw stCap) q = some c at hInES
      rw [AllocMap.insert_ne _ hNeS] at hInES
      by_cases hqe : q = envRaw
      · exact Or.inl hqe
      · change (ext.insert envRaw envCap) q = some c at hInES
        rw [AllocMap.insert_ne _ hqe] at hInES
        exact Or.inr hInES
    have hInv6' : v2HeapInv H6 (bagAdd bagEmpty (bagAdd hBag rest)) :=
      v2HeapInv_weaken (fun q => by rw [hEd0Bag]; dsimp only [bagAdd, bagEmpty]; omega) hInv6
    exact hDestFreeEnv rc H6 ext6 bagEmpty m6 hSound hle06 hInv6'
      (hKeep6 envRaw envCap (Or.inl rfl) (hKeepES envRaw envCap (AllocMap.insert_self _ _ _)))
      (fun q c hq h0 => hKeep6 q c (Or.inr (sep_mem_of_left (by fperm hmHE : (Eq mH ⋆ _) mHE)
        fun _ he => he ▸ hq)) (hKeepES q c (hKeepE q c h0)))
      hSub6 hm6'
  refine ⟨dPtrs, hLenP, hFitD, ?_⟩
  cases hdp : dPtrs with
  | nil =>
    have hdsNil : ds = [] := List.eq_nil_of_length_eq_zero (by rw [hLenD, hdp]; rfl)
    subst hdsNil
    exact hFinish 0#32 H4 m4 (fun _ => gf_streamSoundDeclContains_nil)
      (LkHeapLeOn.refl _ H4) hInv4' hm4HE
  | cons d0 dtl =>
    have hndNe : nDecls ≠ 0#64 := fun h0 => by rw [h0, hdp] at hLenP; simp at hLenP
    obtain ⟨_, Ra, hArr⟩ := hArrH hndNe
    rw [hdp] at hArr
    obtain ⟨Rd0, hCell0⟩ := gf_array64_get_cell (i := 0) (by simp) hArr
    have hCell0M : ∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 (0 * 8)) d0 ⋆ Rd) m4 := by
      have hmHECell : (cell64 (declsPtr + BitVec.ofNat 64 (0 * 8)) d0 ⋆
          (Rd0 ⋆ region (envRaw + 64#64) (envCap - 64))) mHE := by
        have h1 := sep_mono (P := Eq mH) (fun _ he => by subst he; exact hCell0) (by fperm hmHE)
        fperm h1
      have h1 := sep_mono (P := Eq mHE) (fun _ he => by subst he; exact hmHECell) (by fperm hm4HE)
      exact ⟨_, by fperm h1⟩
    refine ⟨hCell0M, ?_⟩
    have hd0Lt : 0 < ds.length := by rw [hLenD, hdp]; simp
    have ⟨hd0Ne, hd0Live⟩ := hDecls 0 (by rw [hdp]; simp)
    simp only [hdp, List.getElem_cons_zero] at hd0Ne hd0Live
    have hd0Live4 : LiveDeclIn H4 d0 (ds[0]'hd0Lt) :=
      liveDeclIn_mono_on (hle4.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) (heapClosed_reach _ _)
        (TwoZoneReach.root (bagAdd_pos_right (hDeclsInRest d0 (by
          rw [hdp]; dsimp only [bagOfNzList]; rw [ite_eq_right hd0Ne]
          dsimp only [bagAdd, bagSingle]; simp; omega)))) hd0Live
    have hClR4 : LkMpzAllocClosedOn H4 (rcSupp rest) :=
      gf_mpzClosed_anti (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hCl4
    have hSpStep : v2ExtFramedSplit extES 0#64 stRaw envRaw ed0 td0
        (region (stRaw + 216#64) (stCap - 216) ⋆ Eq mHE) := hSpHE
    refine gf_zeroHyp_declStep hrtNe hd0Ne rfl (hNoAll _ (List.getElem_mem hd0Lt))
      (gf_env_init_align hEnvNe) hTc4' hd0Live4
      (hDeclsInRest d0 (by
        rw [hdp]; dsimp only [bagOfNzList]; rw [ite_eq_right hd0Ne]
        dsimp only [bagAdd, bagSingle]; simp; omega))
      hInv4' hClR4 hSpStep (by fperm hm4HE)
      fun rc H5 m5 hrcNe hle45 _ _ hInv5 hm5 => ?_
    dsimp only; rw [ite_eq_left hrcNe]
    exact hFinish rc H5 m5 (fun h0 => absurd h0 hrcNe) hle45 hInv5 (by fperm hm5)

private theorem gf_cell64_of_reg8 {a : BitVec 64} {m : Mem 64} (h : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  obtain ⟨vs, hlen, hm⟩ := sf_region_split_u64s (base := a) (n := 1) (by decide)
    (R := emp) (by rw [sep_emp]; simpa using h)
  rcases vs with _ | ⟨v, _ | _⟩ <;> try (simp at hlen)
  simp only [array64_cons, array64_nil, sep_emp] at hm; exact ⟨v, hm⟩

private theorem gf_array64_of_reg {a : BitVec 64} (n : Nat) (hfit : n * 8 ≤ 2 ^ 64) {m : Mem 64}
    (h : region a (n * 8) m) : ∃ vs : List (BitVec 64), vs.length = n ∧ array64 a vs m := by
  obtain ⟨vs, hlen, hm⟩ := sf_region_split_u64s (base := a) (n := n) hfit (R := emp)
    (by rw [sep_emp]; exact h)
  rw [sep_emp] at hm; exact ⟨vs, hlen, hm⟩

private theorem gf_reg416_to_mvBlkMid {blk : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (blk + 216#64) 416 ⋆ R) m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 : BitVec 64)
      (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64)
      (nt0 nt1 nt2 nt3 nt4 nt5 nt6 : BitVec 64)
      (nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 : BitVec 64)
      (a0 a1 sh0 : BitVec 64),
      (lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
       region (blk + 400#64) 48 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
       lkSfNativeBinCtxMem (blk + 504#64)
         nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
       lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆
       array64 (blk + 624#64) [sh0] ⋆ R) m := by
  have h1 := dl_region_split (p := blk + 216#64) (n1 := 32) (n2 := 384) (n := 416)
    (by decide) (by decide) hm
  rw [show blk + 216#64 + BitVec.ofNat 64 32 = blk + 248#64 by bv_omega] at h1
  have h2 := dl_region_split (p := blk + 248#64) (n1 := 48) (n2 := 336) (n := 384)
    (by decide) (by decide) (by fperm h1)
  rw [show blk + 248#64 + BitVec.ofNat 64 48 = blk + 296#64 by bv_omega] at h2
  have h3 := dl_region_split (p := blk + 296#64) (n1 := 104) (n2 := 232) (n := 336)
    (by decide) (by decide) (by fperm h2)
  rw [show blk + 296#64 + BitVec.ofNat 64 104 = blk + 400#64 by bv_omega] at h3
  have h4 := dl_region_split (p := blk + 400#64) (n1 := 48) (n2 := 184) (n := 232)
    (by decide) (by decide) (by fperm h3)
  rw [show blk + 400#64 + BitVec.ofNat 64 48 = blk + 448#64 by bv_omega] at h4
  have h5 := dl_region_split (p := blk + 448#64) (n1 := 56) (n2 := 128) (n := 184)
    (by decide) (by decide) (by fperm h4)
  rw [show blk + 448#64 + BitVec.ofNat 64 56 = blk + 504#64 by bv_omega] at h5
  have h6 := dl_region_split (p := blk + 504#64) (n1 := 104) (n2 := 24) (n := 128)
    (by decide) (by decide) (by fperm h5)
  rw [show blk + 504#64 + BitVec.ofNat 64 104 = blk + 608#64 by bv_omega] at h6
  have h7 := dl_region_split (p := blk + 608#64) (n1 := 16) (n2 := 8) (n := 24)
    (by decide) (by decide) (by fperm h6)
  rw [show blk + 608#64 + BitVec.ofNat 64 16 = blk + 624#64 by bv_omega] at h7
  obtain ⟨mCfg, mR1, hu1, hd1, hCfg, hR1⟩ := sep_iff.mp (by fperm h7 : (region (blk + 216#64) 32 ⋆
    _) m)
  obtain ⟨vc, hvcL, hvc⟩ := gf_array64_of_reg 4 (by decide) hCfg
  rcases vc with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try (simp at hvcL)
  obtain ⟨mTrg, mR2, hu2, hd2, hTrg, hR2⟩ := sep_iff.mp (by fperm hR1 : (region (blk + 248#64) 48 ⋆
    _) mR1)
  have hTrgSp := dl_region_split (p := blk + 248#64) (n1 := 4) (n2 := 44) (n := 48)
    (by decide) (by decide) (R := emp) (by rw [sep_emp]; exact hTrg)
  rw [show blk + 248#64 + BitVec.ofNat 64 4 = blk + 252#64 by bv_omega] at hTrgSp
  have hTrgSp2 := dl_region_split (p := blk + 252#64) (n1 := 4) (n2 := 40) (n := 44)
    (by decide) (by decide) (by fperm hTrgSp)
  rw [show blk + 252#64 + BitVec.ofNat 64 4 = blk + 256#64 by bv_omega] at hTrgSp2
  obtain ⟨mT0, mT12, huT0, hdT0, hT0, hT12⟩ := sep_iff.mp (by fperm hTrgSp2 :
    (region (blk + 248#64) 4 ⋆ (region (blk + 252#64) 4 ⋆ region (blk + 256#64) 40)) mTrg)
  obtain ⟨mT1, mT2, huT1, hdT1, hT1, hT2⟩ := sep_iff.mp hT12
  obtain ⟨t0, ht0⟩ := region_to_cell_bits (b := 4) hT0
  obtain ⟨t1, ht1⟩ := region_to_cell_bits (b := 4) hT1
  obtain ⟨vt, hvtL, hvt⟩ := gf_array64_of_reg 5 (by decide) hT2
  rcases vt with _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hvtL)
  obtain ⟨mMc, mR3, hu3, hd3, hMc, hR3⟩ := sep_iff.mp (by fperm hR2 : (region (blk + 296#64) 104 ⋆
    _) mR2)
  obtain ⟨vu, hvuL, hvu⟩ := gf_array64_of_reg 13 (by decide) hMc
  rcases vu with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8,
    _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hvuL)
  obtain ⟨mNt, mR4, hu4, hd4, hNt, hR4⟩ := sep_iff.mp (by fperm hR3 : (region (blk + 448#64) 56 ⋆
    _) mR3)
  obtain ⟨vnt, hvntL, hvnt⟩ := gf_array64_of_reg 7 (by decide) hNt
  rcases vnt with _ | ⟨nt0, _ | ⟨nt1, _ | ⟨nt2, _ | ⟨nt3, _ | ⟨nt4, _ | ⟨nt5, _ | ⟨nt6,
    _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hvntL)
  obtain ⟨mNc, mR5, hu5, hd5, hNc, hR5⟩ := sep_iff.mp (by fperm hR4 : (region (blk + 504#64) 104 ⋆
    _) mR4)
  obtain ⟨vnc, hvncL, hvnc⟩ := gf_array64_of_reg 13 (by decide) hNc
  rcases vnc with _ | ⟨nc0, _ | ⟨nc1, _ | ⟨nc2, _ | ⟨nc3, _ | ⟨nc4, _ | ⟨nc5, _ | ⟨nc6, _ | ⟨nc7,
    _ | ⟨nc8, _ | ⟨nc9, _ | ⟨nc10, _ | ⟨nc11, _ | ⟨nc12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hvncL)
  obtain ⟨mAc, mR6, hu6, hd6, hAc, hR6⟩ := sep_iff.mp (by fperm hR5 : (region (blk + 608#64) 16 ⋆
    _) mR5)
  obtain ⟨va, hvaL, hva⟩ := gf_array64_of_reg 2 (by decide) hAc
  rcases va with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (simp at hvaL)
  obtain ⟨mSh, mR7, hu7, hd7, hSh, hR7⟩ := sep_iff.mp (by fperm hR6 : (region (blk + 624#64) 8 ⋆
    _) mR6)
  obtain ⟨sh0, hsh0⟩ := gf_cell64_of_reg8 hSh
  refine ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12, a0, a1, sh0, ?_⟩
  have hCfg' : lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 mCfg := by
    unfold lkSfHookCfgMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvc ⊢; fperm hvc
  have hTrg' : lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 mTrg := by
    have h0 := sep_iff.mpr ⟨mT0, mT12, huT0, hdT0, ht0, sep_iff.mpr ⟨mT1, mT2, huT1, hdT1, ht1,
      hvt⟩⟩
    unfold lkSfWpTriggerMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at h0 ⊢; fperm h0
  have hMc' : lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 mMc := by
    unfold lkSfModeVCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvu ⊢; fperm hvu
  have hNt' : lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 mNt := by
    unfold lkSfNativeBinTrigMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvnt ⊢; fperm hvnt
  have hNc' : lkSfNativeBinCtxMem
    (blk + 504#64) nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 mNc := by
    unfold lkSfNativeBinCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvnc ⊢; fperm hvnc
  have hAc' : lkSfV2AccelCtxMem (blk + 608#64) a0 a1 mAc := by
    unfold lkSfV2AccelCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hva ⊢; fperm hva
  have hSh' : array64 (blk + 624#64) [sh0] mSh := by
    simpa [array64_cons, array64_nil, sep_emp] using hsh0
  have hPack := sep_iff.mpr ⟨mCfg, mR1, hu1, hd1, hCfg',
    sep_iff.mpr ⟨mTrg, mR2, hu2, hd2, hTrg',
      sep_iff.mpr ⟨mMc, mR3, hu3, hd3, hMc',
        sep_iff.mpr ⟨mNt, mR4, hu4, hd4, hNt',
          sep_iff.mpr ⟨mNc, mR5, hu5, hd5, hNc',
            sep_iff.mpr ⟨mAc, mR6, hu6, hd6, hAc',
              sep_iff.mpr ⟨mSh, mR7, hu7, hd7, hSh', hR7⟩⟩⟩⟩⟩⟩⟩
  fperm hPack

private theorem gf_mvBlkMid_to_reg416 {blk pCb rsl ev pins np nbTbl csH pExec : BitVec 64}
    {hits misses rej : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ R) m) :
    (region (blk + 216#64) 416 ⋆ R) m := by
  have h1 := UnivArenaDriverWpModeV.lkSfModeVBlockMid_to_region184 (by fperm hm)
  have h2 := UnivArenaDriverWpModeV.lkAccelHooksMem_to_region48 (by fperm h1)
  have hArrReg : ∀ (p : BitVec 64) (xs : List (BitVec 64)) (m1 : Mem 64),
      xs.length * 8 ≤ 2 ^ 64 → array64 p xs m1 → region p (xs.length * 8) m1 :=
        fun p xs m1 hfit ha => by
    have := sf_array64_to_region (base := p) (vs := xs) hfit (R := emp) (by rw [sep_emp]; exact ha)
    rwa [sep_emp] at this
  have h3 := sep_mono (P := lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64)
    (fun m1 hx => hArrReg (blk + 448#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] m1 (by simp)
      (by unfold lkSfNativeBinTrigMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h2)
  have h4 := sep_mono (P := lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64
      (blk + 448#64) (blk + 624#64) 0#64 0#64 0#64 64#64 128#64 0#64)
    (fun m1 hx => hArrReg (blk + 504#64) [blk, pins, np, nbTbl, 1#64, blk + 448#64, blk + 624#64,
      0#64, 0#64, 0#64, 64#64, 128#64, 0#64] m1 (by simp)
      (by unfold lkSfNativeBinCtxMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h3)
  have h5 := sep_mono (P := lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64))
    (fun m1 hx => hArrReg (blk + 608#64) [blk + 296#64, blk + 504#64] m1 (by simp)
      (by unfold lkSfV2AccelCtxMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h4)
  have h6 := sep_mono (P := array64 (blk + 624#64) [csH])
    (fun m1 hx => hArrReg (blk + 624#64) [csH] m1 (by simp) hx) (by fperm h5)
  have m232 := dl_reg_join (a := blk + 216#64) (n1 := 184) (n2 := 48) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 184 = blk + 400#64 by bv_omega]; fperm h6)
  have m288 := dl_reg_join (a := blk + 216#64) (n1 := 232) (n2 := 56) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 232 = blk + 448#64 by bv_omega]; fperm m232)
  have m392 := dl_reg_join (a := blk + 216#64) (n1 := 288) (n2 := 104) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 288 = blk + 504#64 by bv_omega]; fperm m288)
  have m408 := dl_reg_join (a := blk + 216#64) (n1 := 392) (n2 := 16) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 392 = blk + 608#64 by bv_omega]; fperm m392)
  have m416 := dl_reg_join (a := blk + 216#64) (n1 := 408) (n2 := 8) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 408 = blk + 624#64 by bv_omega]; fperm m408)
  fperm m416

private theorem gf_decls_pos {dPtrs : List (BitVec 64)} {i : Nat} (hi : i < dPtrs.length)
    (hne : dPtrs[i]'hi ≠ 0#64) : 0 < bagOfNzList dPtrs (dPtrs[i]'hi) := by
  induction dPtrs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      dsimp only [List.getElem_cons_zero] at hne ⊢
      dsimp only [bagOfNzList]; rw [ite_eq_right hne]; dsimp only [bagAdd, bagSingle]; simp; omega
    | succ k =>
      dsimp only [List.getElem_cons_succ] at hne ⊢
      have h1 := ih (Nat.lt_of_succ_lt_succ hi) hne
      dsimp only [bagOfNzList]
      by_cases hx : x = 0#64
      · rw [ite_eq_left hx]; exact h1
      · rw [ite_eq_right hx]; dsimp only [bagAdd]; omega

/-- **Zero-Hook LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `lk_sf_v2_check_file_mode_v_with_jit`
Grand Fusion (`gfZeroHyp_checkFileModeVWithJit_sound`):**
ZERO soundness hooks, ZERO memory-safety hooks! Proves simultaneous total memory safety (`0` leaks,
`XPost := False`, `outHits` write) AND `rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds`! -/
public theorem gfZeroHyp_checkFileModeVWithJit_sound {ro : RoState} {Ψ_ad : CodeSpecEnv}
    {rt declsPtr nDecls mvPtr jitExecFn outHits oldHits pCb nbTbl cntPtr rsl ev csH pins np :
      BitVec 64} {pad2 : BitVec 32} {pinCap : Nat}
    {pes : List PinEntryTuple} {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {ext : AllocMap} {rest : Bag} {mOutBase : Mem 64} {m : Mem 64}
    {Q : Post [i32]}
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntVal : loadVal (roLoadMem ro.mem m) i64 cntPtr = some 1#64)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hrtNe : rt ≠ 0#64) (hMvNe : mvPtr ≠ 0#64)
    (hNp1 : 1 ≤ np.toNat) (hPesL : pes.length = np.toNat)
    (hPinE : ext pins = some pinCap)
    (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOutBase)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hNoAll : ∀ d ∈ ds, gfDeclNoDefnThmInd d = true)
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hInv : v2HeapInv H (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest))
    (hClAll : LkMpzAllocClosedOn H (rcSupp (bagAdd
      (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)))
    (hSp : ∀ q c, ext q = some c → q = pins ∨ q ∈ mOutBase)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆
      Eq mOutBase) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
        (hitsOut : BitVec 64) (m' : Mem 64),
      (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)) →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed ext'
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
         Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
        Eq mOutBase) m' → Q (rc, ()) m') :
    lkSfV2CheckFileModeVWithJitSpec ro (lkSfV2NativeBinTablePtrRoSpec ro)
      (lkSfV2NativeBinTableCountRoSpec ro) c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec lkTcStateDestroyExtSpec lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
          lkTcStateDestroyExtSpec
          (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSoundSpec
            c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad))))
      (rt, declsPtr, nDecls, mvPtr, jitExecFn, outHits, ()) m Q (fun _ _ _ _ => False) := by
  let mvRoots : Bag := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
  dsimp only [lkSfV2CheckFileModeVWithJitSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hMvNe⟩)]
  refine ⟨1#32, _, by unfold lkSfModeVSpecMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  dsimp only [lkCps, lkSfV2NativeBinTablePtrRoSpec, lkSfV2NativeBinTableCountRoSpec]
  refine ⟨nbTbl, hTblAddr, cntPtr, 1#64, hCntAddr, hCntVal, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((1024#64 : BitVec 64).ult 1#64 = true))]
  refine lkTwoZoneExt_malloc_buf (by fperm hm) fun blk m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨blkCap, hBlkNe, _, h632, _, _, _, hFitB, hBlkNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hQ 15#32 H ext bagEmpty oldHits m1 (fun h => by cases h) (LkHeapLeOn.refl _ H)
      (by rwa [bagAdd_empty_left]) (fun _ _ _ h => h)
      (fun q c hq mx hmx => by
        rcases hSp q c hq with rfl | hO
        · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
            fun _ hp => dl_pins_base (by omega) hp
        · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO)
      (by fperm hm1)
  dsimp only; rw [ite_eq_right hBlkNe]
  rw [show (624#64 + 1#64 * 8#64 : BitVec 64).toNat = 632 from rfl] at h632
  let ext1 := ext.insert blk blkCap
  have hKeep1 : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
    have hne : q ≠ blk := fun he => by rw [he, hBlkNone] at hq; cases hq
    exact by dsimp only [ext1]; rw [AllocMap.insert_ne _ hne]; exact hq
  have hm1a := dl_region_split (p := blk) (n1 := 216) (n2 := blkCap - 216) (n := blkCap)
    (by omega) (by omega) (by fperm hm1 : (region blk blkCap ⋆ _) m1)
  have hm1b := dl_region_split (p := blk + 216#64) (n1 := 416) (n2 := blkCap - 632)
    (n := blkCap - 216) (by omega) (by omega)
    (by fperm hm1a : (region (blk + 216#64) (blkCap - 216) ⋆ _) m1)
  rw [show blk + 216#64 + BitVec.ofNat 64 416 = blk + 632#64 by bv_omega] at hm1b
  have hFr1 : LkExtFramed ext1 (region blk 216 ⋆
      (region (blk + 216#64) 416 ⋆ region (blk + 632#64) (blkCap - 632) ⋆
       lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
       (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase)) := by
    intro q c hq mx hmx
    by_cases hqb : q = blk
    · subst hqb; exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqb] at hq
    rcases hSp q c hq with rfl | hO
    · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
        fun _ hp => dl_pins_base (by omega) hp
    · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO
  have hFreeBlk : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
      (hitsOut : BitVec 64) (mX : Mem 64),
      (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd mvRoots rest)) →
      ext' blk = some blkCap →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed (ext'.erase blk)
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region blk blkCap ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) mX →
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () mEnd => Q (rc, ()) mEnd) mX := by
    intro rc H' ext' ex' hitsOut mX hSound hle' hInv' hBlkE' hKeep' hFrF hmX
    have hBlkNotPO : blk ≠ pins ∧ blk ∉ mOutBase := by
      refine ⟨fun he => ?_, fun hIn => ?_⟩
      · subst he; obtain ⟨mR, mP, _, hd, hR, hP⟩ := sep_iff.mp (by fperm hmX :
          (region blk blkCap ⋆ (univPinArrayMem blk pes ⋆ _)) mX)
        have h0 : blk ∈ mR.inter mP := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hP fun _ hp =>
            dl_pins_base (by omega) hp⟩
        rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
      · obtain ⟨mR, mO, _, hd, hR, hO⟩ := sep_iff.mp (by fperm hmX :
          (region blk blkCap ⋆ (Eq mOutBase ⋆ _)) mX)
        have h0 : blk ∈ mR.inter mO := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hO fun _ he => he ▸ hIn⟩
        rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
    refine lkTwoZoneExt_free_buf hBlkNe (by omega) hBlkE' hFrF (by fperm hmX) fun mEnd hmEnd => ?_
    exact hQ rc H' (ext'.erase blk) ex' hitsOut mEnd hSound hle' hInv'
      (fun q c hq h0 => by
        have hne : q ≠ blk := hq.elim (fun h => h ▸ hBlkNotPO.1.symm) (fun h he =>
          hBlkNotPO.2 (he ▸ h))
        rw [AllocMap.erase_ne _ hne]; exact hKeep' q c hq h0)
      hFrF (by fperm hmEnd)
  refine lkTwoZoneExt_tcStateInit hBlkNe (Or.inl ⟨rfl, rfl⟩) hFr1 hInv hClAll (by fperm hm1b)
    (fun H' m2 hle' hInv' _ hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hm2Reg : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ region blk blkCap ⋆
          lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
          univPinArrayMem pins pes ⋆
          region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
          (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) m2 := by
        have h1 := dl_reg_join (a := blk) (n1 := 216) (n2 := 416) (by decide) (by fperm hm2)
        have h2 := dl_reg_join (a := blk) (n1 := 632) (n2 := blkCap - 632) (by omega) (by fperm h1)
        rw [show 632 + (blkCap - 632) = blkCap by omega] at h2; fperm h2
      exact hFreeBlk 15#32 H' ext1 bagEmpty oldHits m2 (fun h => by cases h)
        (hle'.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
        (by rwa [bagAdd_empty_left]) (AllocMap.insert_self _ _ _)
        (fun q c _ h0 => hKeep1 q c h0)
        (fun q c hq mx hmx => by
          have hne : q ≠ blk := fun he => by subst he; simp [AllocMap.erase] at hq
          rw [AllocMap.erase_ne _ hne] at hq
          dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hne] at hq
          rcases hSp q c hq with rfl | hO
          · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
              fun _ hp => dl_pins_base (by omega) hp
          · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO)
        hm2Reg)
    fun nm H2 m2 _ hle2 _ hMvTc2 hInv2 hCl2 hm2 => ?_
  let mvTc0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag 0#64 0#64)
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  obtain ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, sh0, hm2Mid⟩ := gf_reg416_to_mvBlkMid (by fperm hm2)
  refine ⟨rsl, ev, 0#64, 0#64, 0#64, csH, pins, np, 1#32, pad2, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, [sh0],
    LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ mvTc0.mem (H2, ext1) blk rt 0#64 0#64 ⋆
    region (blk + 400#64) 48 ⋆ region (blk + 632#64) (blkCap - 632) ⋆
    univPinArrayMem pins pes ⋆
    region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
    (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase,
    hCbAddr, rfl, by fperm [UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem,
      UnivV2DriverWpLoop.lkSfV2AccelCtxMem] hm2Mid, fun m3 hm3 => ?_⟩
  rw [ite_eq_right (by decide : ¬ (1#64 : BitVec 64) = 0#64),
    show List.replicate (1#64 : BitVec 64).toNat csH = [csH] from rfl] at hm3
  dsimp only [lkCpp0AccelHooksInitSpec]
  refine ⟨_, (by fperm hm3 : (region (blk + 400#64) 48 ⋆ _) m3), fun m4 hm4 => ?_⟩
  obtain ⟨mH4, mRemH4, huH4, hdH4, hmH4, hmRemH4⟩ := sep_iff.mp (by
    fperm [UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem, UnivV2DriverWpLoop.lkSfV2AccelCtxMem] hm4 :
    ((mvTc0.mem (H2, ext1) blk rt 0#64 0#64 ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ region (blk + 632#64) (blkCap - 632) ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) ⋆
     LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1) m4)
  have hleR2 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2 :=
    hle2.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [mvRoots, rcSupp, bagAdd] at hq ⊢; omega
  have hArrH4 : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mH4 := by
    intro hne; obtain ⟨hd, Ra, hRa⟩ := hArrOut hne
    exact ⟨hd, _, by
      have h := sep_mono (P := Eq mOutBase) (fun _ he => he ▸ hRa) (by fperm hmH4)
      fperm h⟩
  have hDecls2 : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H2 (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)) := fun i hi =>
    let ⟨h1, h2⟩ := hDecls i hi
    ⟨h1, liveDeclIn_mono_on hleR2 (heapClosed_reach _ _)
      (TwoZoneReach.root (hDeclsInRest _ (gf_decls_pos hi h1))) h2⟩
  have hSp4 : ∀ q c, ext1 q = some c → q ∈ mH4 := fun q c hq => by
    by_cases hqb : q = blk
    · subst hqb
      exact sep_mem_of_left (by fperm hmH4 : (mvTc0.mem (H2, ext1) q rt 0#64 0#64 ⋆ _) mH4)
        fun _ hM => dl_tc_mem_base hM
    dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqb] at hq
    rcases hSp q c hq with rfl | hO
    · exact sep_mem_of_left (by fperm hmH4 : (univPinArrayMem q pes ⋆ _) mH4)
        fun _ hP => dl_pins_base (by omega) hP
    · exact sep_mem_of_left (by fperm hmH4 : (Eq mOutBase ⋆ _) mH4) fun _ he => he ▸ hO
  have hInv4 : v2HeapInv H2 (bagAdd (bagAdd mvTc0.bag mvRoots) rest) :=
    v2HeapInv_weaken (fun q => by dsimp only [mvTc0, mvRoots, bagAdd]; omega) hInv2
  have hCl4 : LkMpzAllocClosedOn H2 (rcSupp (bagAdd (bagAdd mvTc0.bag mvRoots) rest)) :=
    gf_mpzClosed_anti (fun q hq => by
      dsimp only [mvTc0, mvRoots, rcSupp, bagAdd] at hq ⊢; omega) hCl2
  refine gfZeroHyp_checkFileFromEmpty_sound hrtNe hLenP hLenD hFitD hArrH4 hDecls2 hNoAll
    hDeclsInRest hInv4 hCl4 hSp4
    (by have h := sep_iff.mpr ⟨mH4, mRemH4, huH4, hdH4, rfl, hmRemH4⟩; fperm h)
    fun rc H5 ext5 ex5 m5 hSound hle25 hInv5 hKeep5 hSub5 hm5 => ?_
  have hBlkE5 : ext5 blk = some blkCap := hKeep5 blk blkCap
    (sep_mem_of_left (by fperm hmH4 : (mvTc0.mem (H2, ext1) blk rt 0#64 0#64 ⋆ _) mH4)
      fun _ hM => dl_tc_mem_base hM) (AllocMap.insert_self _ _ _)
  have hKeep5PO : ∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext5 q = some c :=
    fun q c hq h0 => hKeep5 q c (by
      rcases hq with rfl | hO
      · exact sep_mem_of_left (by fperm hmH4 : (univPinArrayMem q pes ⋆ _) mH4)
          fun _ hP => dl_pins_base (by omega) hP
      · exact sep_mem_of_left (by fperm hmH4 : (Eq mOutBase ⋆ _) mH4) fun _ he => he ▸ hO)
      (hKeep1 q c h0)
  have hMvTc5 : sfSafeTcInv (H5, ext5) blk 0#64 mvTc0 := by
    have hleTc : LkHeapLeOn (HeapReach H2 (rcSupp mvTc0.bag)) H2 H5 :=
      hle25.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    exact (dl_alignTc_heap_mono hleTc hMvTc2).1
  have hm5Unp : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
      mvTc0.mem (H5, ext5) blk rt 0#64 0#64 ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ region (blk + 632#64) (blkCap - 632) ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) m5 := by
    have h1 := sep_mono (P := Eq mH4) (fun _ he => he ▸ hmH4) (by fperm hm5)
    have h2 := sep_mono (P := mvTc0.mem (H2, ext1) blk rt 0#64 0#64)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H2, ext1)) (stB := (H5, ext5)) hx
        fun q _ tk _ hl => ⟨hKeep5 q tk (hSp4 q tk hl.1) hl.1, hl.2⟩) (by fperm h1)
    fperm h2
  have hFinishMv : ∀ (hitsOut : BitVec 64) (m6 : Mem 64),
      (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
        mvTc0.mem (H5, ext5) blk rt 0#64 0#64 ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64 ⋆
        lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          0#64 0#64 0#64 csH jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
        lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
        lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
          0#64 0#64 0#64 64#64 128#64 0#64 ⋆
        lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
        array64 (blk + 624#64) [csH] ⋆ region (blk + 632#64) (blkCap - 632) ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) m6 →
      lkCps lkTcStateDestroyExtSpec (blk, ()) (fun () m7 =>
        lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6 := by
    intro hitsOut m6 hm6
    have hm6Mid := gf_mvBlkMid_to_reg416 (by fperm hm6)
    have hInv5' : v2HeapInv H5 (bagAdd mvTc0.bag (bagAdd ex5 (bagAdd mvRoots rest))) :=
      v2HeapInv_weaken (fun q => by dsimp only [mvRoots, bagAdd]; omega) hInv5
    have hFr5 : LkExtFramed ext5 (region blk 216 ⋆
        (region (blk + 216#64) 416 ⋆ region (blk + 632#64) (blkCap - 632) ⋆
         lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase)) := by
      intro q c hq mx hmx
      have hIn1 := hSub5 q c hq
      by_cases hqb : q = blk
      · subst hqb; exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
      dsimp only [ext1] at hIn1; rw [AllocMap.insert_ne _ hqb] at hIn1
      rcases hSp q c hIn1 with rfl | hO
      · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
          fun _ hP => dl_pins_base (by omega) hP
      · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO
    have hMvTc0Empty : v2TcCacheBufs mvTc0 = AllocMap.empty := by
      unfold mvTc0 LkDecodeTcStateData.init v2TcCacheBufs LkDecodeExprMapData.empty
        LkDecodeExprPsetData.empty; simp
    have hExtEq5 : ext5 = allocMapUnion (v2TcCacheBufs mvTc0) ext5 := by
      funext q; rw [hMvTc0Empty]; rfl
    refine lkTwoZoneExt_tcStateDestroy hExtEq5 (fun _ => Or.inl (by rw [hMvTc0Empty]; rfl))
      hFr5 hInv5' (by fperm hm6Mid) fun H7 m7 hle57 hInv7 hm7 => ?_
    have hm7Reg : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext5 ⋆ region blk blkCap ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) m7 := by
      have h1 := dl_reg_join (a := blk) (n1 := 216) (n2 := 416) (by decide) (by fperm hm7)
      have h2 := dl_reg_join (a := blk) (n1 := 632) (n2 := blkCap - 632) (by omega) (by fperm h1)
      rw [show 632 + (blkCap - 632) = blkCap by omega] at h2; fperm h2
    have hle07 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H7 :=
      lkHeapLeOn_reach_trans hleR2 (lkHeapLeOn_reach_trans
        (hle25.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [mvRoots, rcSupp, bagAdd] at hq ⊢; omega)
        (hle57.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [mvRoots, rcSupp, bagAdd] at hq ⊢; omega))
    exact hFreeBlk rc H7 ext5 ex5 hitsOut m7 hSound hle07 hInv7 hBlkE5 hKeep5PO
      (fun q c hq mx hmx => by
        have hne : q ≠ blk := fun he => by subst he; simp [AllocMap.erase] at hq
        rw [AllocMap.erase_ne _ hne] at hq
        have hIn1 := hSub5 q c hq
        dsimp only [ext1] at hIn1; rw [AllocMap.insert_ne _ hne] at hIn1
        rcases hSp q c hIn1 with rfl | hO
        · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
            fun _ hP => dl_pins_base (by omega) hP
        · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO)
      hm7Reg
  dsimp only
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh]; exact hFinishMv oldHits m5 hm5Unp
  · rw [ite_eq_right hoh]; rw [ite_eq_right hoh] at hm5Unp
    refine ⟨0#64, oldHits,
      LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
      mvTc0.mem (H5, ext5) blk rt 0#64 0#64 ⋆
      cell64 (blk + 400#64) pCb ⋆ cell64 (blk + 400#64 + 8#64) (blk + 608#64) ⋆
      cell (t := i32) (blk + 400#64 + 16#64) 0#32 ⋆ cell (t := i32) (blk + 400#64 + 20#64) 1#32 ⋆
      cell64 (blk + 400#64 + 32#64) 0#64 ⋆ cell64 (blk + 400#64 + 40#64) 0#64 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ region (blk + 632#64) (blkCap - 632) ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆ Eq mOutBase,
      by unfold lkAccelHooksMem at hm5Unp
         rw [show blk + 400#64 + 24#64 = blk + 424#64 by bv_omega] at hm5Unp; fperm hm5Unp,
      fun m6 hm6 => hFinishMv 0#64 m6 (by
        rw [ite_eq_right hoh]; unfold lkAccelHooksMem
        rw [show blk + 400#64 + 24#64 = blk + 424#64 by bv_omega]; fperm hm6)⟩

#assert_std3 gfDeclNoDefnThmInd
#assert_std3 lkSfV2SingleFileStd3NoMDataNoDefnThmIndDom
#assert_std3 lkSfV2SingleFileStd3NoMDataNoDefnThmIndDom_props
#assert_std3 gf_streamSoundDeclContains_nil
#assert_std3 gfAdPost_has_single_file_std3_sound_gen
#assert_std3 gfAdPost_has_single_file_std3_sound
#assert_std3 gfZeroHyp_checkFileFromEmpty_sound
#assert_std3 gfZeroHyp_checkFileModeVWithJit_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionLoop
