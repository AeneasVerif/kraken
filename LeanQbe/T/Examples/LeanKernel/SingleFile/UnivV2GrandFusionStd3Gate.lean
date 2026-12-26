/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Canon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesGuard
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion — Sound `lk_sf_v2_check_std3_decl` on `LkTwoZoneExtInv + v2HeapInv + Align`
(`SingleFile/UnivV2GrandFusionStd3Gate`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Upgrades MR 201's `v2CheckStd3DeclSpec` directly on `LkTwoZoneExtInv + v2HeapInv + v2AlignEnvInv`
(ZERO `LkMpzAllocClosedOn` required on `env`!) to **`v2CheckStd3DeclSoundSpec`**, certifying BOTH
total memory safety AND exact **`rc = 1#32 → LkDeclStd3GateOk H' envD d`** across ALL `7/7`
declaration kinds (including `.quotDecl` and `.inductDecl`!) inside real compiled
`sfV2Std3GateEnv ro Ψ`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Gate

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.Cert Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsDecl Env.ProofsDeclExtra Env.ProofsUpstreamBase
open Env.QuotProofs (SpecMono)
open Accel.Hook.ProofGateSpec
open Kernel KernelV2 SimpleInductV2 Wp FullWpCanon FullWpBadHdr FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclCoreWpTable UnivModeVTotalSafeRo UnivLeafUpdQuotSafeUpdRo
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivV2AccelTcPlugRo (lkHeapGoodMpz LkMpzAllocClosedOn plug_twoZoneExt_split_goodMpz)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeBase
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpEnv UnivV2Std3GateWpTop
open UnivCanonAxiomsWpBase
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesBase
open UnivV2LoopAlignPostLeavesGuard
open UnivV2GrandFusionStd3Canon
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GrandFusionStd3Gate leaked arch imports: {arch.toList}"

/-! ## 0. Public Sound Spec (`v2CheckStd3DeclSoundSpec`) -/

public section

/-- **Sound Leaf 3 (`lk_sf_v2_check_std3_decl`) over `LkTwoZoneExtInv + v2HeapInv +
v2AlignEnvInv`:**
ZERO `LkMpzAllocClosedOn` needed on `env`; certifies BOTH total memory safety AND exact
`rc = 1#32 → LkDeclStd3GateOk H' envD d` across ALL `7/7` declaration kinds! -/
@[expose] def v2CheckStd3DeclSoundSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, decl, ()) m Q _ =>
    if rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64 then Q (0#32, ()) m
    else
      ∃ (H : LkHeapMap) (ext : AllocMap) (rest : Bag) (envD : LkDecodeEnvData) (d : LkDecl)
        (F : Mem 64 → Prop),
        v2AlignEnvInv (H, ext) envRaw envD ∧ LiveDeclIn H decl d ∧
        v2HeapInv H (bagAdd envD.bag rest) ∧
        LkExtFramed ext (envD.mem (H, ext) envRaw ⋆ F) ∧
        (d ≠ .quotDecl → LkMpzAllocClosedOn H (Eq decl)) ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
        ∀ (rc : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
          (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
          (d ≠ .quotDecl → H' = H ∧ m' = m) →
          (rc ≠ 0#32 → rc ≠ 2#32 → (∀ ov, d ≠ .opaqueDecl ov) ∧ (∀ vs, d ≠ .mutualDefnDecl vs)) →
          (rc = 1#32 → LkDeclStd3GateOk H' envD d) →
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd envD.bag rest))) H H' →
          v2AlignEnvInv (H', ext) envRaw envD →
          v2HeapInv H' (bagAdd envD.bag rest) →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envD.mem (H', ext) envRaw ⋆ F) m' →
          Q (rc, ()) m'

theorem v2CheckStd3DeclSoundSpec_mono : SpecMono v2CheckStd3DeclSoundSpec := by
  rintro ⟨rt, pool, envRaw, decl, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [v2CheckStd3DeclSoundSpec] at h ⊢
  by_cases hbad : rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨H, ext, rest, envD, d, F, hEnv, hDecl, hInv, hFr, hCl, hm, hQ⟩
    exact ⟨H, ext, rest, envD, d, F, hEnv, hDecl, hInv, hFr, hCl, hm,
      fun rc H' m' hrc h1 h1s hGate h2 h3 h4 h5 =>
        hi _ _ (hQ rc H' m' hrc h1 h1s hGate h2 h3 h4 h5)⟩

end

/-! ## 1. Private Helpers -/

private theorem gfs_isScalar_of_ctor {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false := ⟨hc.1, hc.2.1⟩

private theorem gfs_fieldGet_k {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (Eq mObj ⋆ R) m) (k : Nat) (hk : k < objs.length) (hk30 : k < 2 ^ 30)
    (hQ : Q (objs[k]'hk, ()) m) : lkFieldGetSpec k (p, ()) m Q X := by
  have hG := ro_ctor_get (X := X) hRo hc hm k hk (by omega) hQ
  rcases hG with ⟨v, Rg, hmg, hQg⟩
  have haddr : p + 8#64 + ((BitVec.ofNat 32 k).setWidth 64 <<< 3) =
      p + BitVec.ofNat 64 (8 + k * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨v, Rg, by rwa [← haddr], hQg⟩

private theorem gfs_envMem_heap_irrel {HA HB : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {m : Mem 64} (hm : d.mem (HA, ext) envRaw m) :
    d.mem (HB, ext) envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢; revert hm; cases d.tokEs <;> exact fun h => h

private theorem gfs_goodMpz_liveName_to_H {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn (lkHeapGoodMpz H) p nm) : LiveNameIn H p nm := by
  have hSub : lkHeapGoodMpz H ⊆_heap H := fun q o _ hq => by
    unfold lkHeapGoodMpz at hq
    generalize hH : H q = ox at hq
    cases ox with
    | none => cases hq
    | some o0 =>
      dsimp only at hq
      cases hgd : UnivV2AccelTcPlugRo.lkObjGoodMpz o0 with
      | false => rw [hgd] at hq; cases hq
      | true => rw [hgd] at hq; simp at hq; subst hq; exact ⟨o0, rfl, rfl, rfl, rfl, rfl⟩
  exact liveNameIn_mono hSub h

private theorem gfs_ctor_get_u8_defSafety {H : LkHeapMap} {mObj m : Mem 64}
    {p cvp vp hp ap : BitVec 64} {sf : LkDefSafety} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 0 [cvp, vp, hp, ap] [sf.toU8.toNat.toUInt8])
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (sf.toU8.setWidth 32, ()) m) :
    lkCtorGetU8Spec (p, 32#32, ()) m Q X := by
  refine ro_ctor_get_u8 hRo hC hm 0 (by simp) (by simp) (by simp) ?_; cases sf <;> exact hQ

private theorem gfs_v2_decl_is_unsafe_induct {H : LkHeapMap} {mObj m : Mem 64}
    {p lp npp tp : BitVec 64} {iu : Bool} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 6 [lp, npp, tp] [if iu then 1 else 0])
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (if iu then 1#32 else 0#32, ()) m) :
    lkDeclIsUnsafeInductSpec (p, ()) m Q X := by
  have hns : isTaggedScalar p = false := hC.2.1
  have hTag : lkObjTagSpec (p, ()) m (fun r _ => r.1 = 6#32) X := ro_ctor_tag hRo hC hm rfl
  dsimp only [lkObjTagSpec] at hTag; rw [ite_eq_right (by simp [hns])] at hTag
  rcases hTag with ⟨hdr, Rh, hmh, htag6⟩
  have hU8 : lkCtorGetU8Spec (p, 24#32, ()) m Q X :=
    ro_ctor_get_u8 hRo hC hm 0 (by simp) (by simp) (by simp) (by cases iu <;> exact hQ)
  rcases hU8 with ⟨u, Ru, hmu, hQu⟩
  have h32 : p + 8#64 + (24#32 : BitVec 32).setWidth 64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hhdr6 : hdr.tag = 6#8 := by
    apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat htag6
    have h6 : (6#32 : BitVec 32).toNat = 6 := rfl; simp only [BitVec.toNat_setWidth, h6] at h1
    have hlt : hdr.tag.toNat < 256 := hdr.tag.isLt; change hdr.tag.toNat = 6; omega
  exact ⟨hns, hdr, Rh, hmh, by rw [ite_eq_left hhdr6]; exact ⟨u, Ru, by rwa [h32] at hmu, hQu⟩⟩

private theorem gfs_envEntry_mono {H H' : LkHeapMap}
    {envD : LkDecodeEnvData} {nm : LkName} {ci : LkConstInfo}
    (hle : LkHeapLeOn (HeapReach H (rcSupp envD.bag)) H H')
    (he : LkEnvHasEntry H envD nm ci) : LkEnvHasEntry H' envD nm ci := by
  obtain ⟨s, hs, hst, hnm, hci, hnmEq⟩ := he
  have hbagPos : ∀ p, (p = s.name ∨ p = s.cinfo) → 0 < envD.bag p := by
    intro p hp
    unfold LkDecodeEnvData.bag; generalize envD.slots = xs at hs ⊢
    induction xs with
    | nil => cases hs
    | cons y ys ih =>
      rcases List.mem_cons.mp hs with rfl | htl
      · unfold bagOfEnvSlots; rw [ite_eq_left hst]
        dsimp only [bagAdd, bagSingle]
        rcases hp with rfl | rfl <;> simp <;> omega
      · have h1 := ih htl
        unfold bagOfEnvSlots
        by_cases hys : (y.state &&& 3#64) = 1#64
        · rw [ite_eq_left hys]; dsimp only [bagAdd]; omega
        · rw [ite_eq_right hys]; exact h1
  exact ⟨s, hs, hst,
    liveNameIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root (hbagPos _ (Or.inl rfl))) hnm,
    liveCInfoIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root (hbagPos _ (Or.inr rfl))) hci,
    hnmEq⟩

private theorem gfs_envHasCanonEq_mono {H H' : LkHeapMap}
    {envD : LkDecodeEnvData}
    (hle : LkHeapLeOn (HeapReach H (rcSupp envD.bag)) H H')
    (hEq : LkEnvHasCanonEq H envD) : LkEnvHasCanonEq H' envD :=
  ⟨let ⟨iv, he, hok⟩ := hEq.1; ⟨iv, gfs_envEntry_mono hle he, hok⟩,
   let ⟨cv, he, hok⟩ := hEq.2; ⟨cv, gfs_envEntry_mono hle he, hok⟩⟩

/-! ## 2. Sound `lk_sf_v2_check_std3_decl` WP across ALL `7/7` Decl Kinds -/

private theorem gfs_check_std3_decl_ax_sound_wp (Γ : Env)
    (hEq : Γ.Has "lk_sf_v2_env_has_canon_eq" gfEnvHasCanonEqSoundSpec)
    (hIff : Γ.Has "lk_sf_v2_env_has_canon_iff" gfEnvHasCanonIffSoundSpec)
    (hNe : Γ.Has "lk_sf_v2_env_has_canon_nonempty" gfEnvHasCanonNonemptySoundSpec)
    (hQt : Γ.Has "lk_sf_v2_env_has_canon_quot_types" gfEnvHasCanonQuotTypesSoundSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hCanon : Γ.Has "lk_sc_check_canon_std3_axiom" lkScCheckCanonStd3AxiomSoundSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    {rt pool envRaw decl : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {rest : Bag}
    {envD : LkDecodeEnvData} {av : LkAxiomVal} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hevNe : envRaw ≠ 0#64) (hdNe : decl ≠ 0#64)
    (hEnv : v2AlignEnvInv (H, ext) envRaw envD) (hDecl0 : LiveDeclIn H decl (.axDecl av))
    (hInv : v2HeapInv H (bagAdd envD.bag rest)) (hCl : LkMpzAllocClosedOn H (Eq decl))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m)
    (hQro : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) →
      (rc = 1#32 → LkDeclStd3GateOk H envD (.axDecl av)) → Q (rc, ()) m) :
    Func.wp Γ lk_sf_v2_check_std3_decl.body (rt, pool, envRaw, decl, ()) m Q X := by
  dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
  have hZ : Q (0#32, ()) m := hQro 0#32 (Or.inl rfl) (fun h => by cases h)
  have hDecl := plug_liveDecl_to_goodMpz hInv.1.1 hCl rfl hDecl0
  obtain ⟨_, mObj, _, hRo, _, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hInv.1 (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (envD.mem (H, ext) envRaw ⋆ F)) m)
  obtain ⟨Robj, hM⟩ : ∃ Robj, (Eq mObj ⋆ Robj) m := ⟨_, by fperm hmSp⟩
  rcases hDecl with ⟨avp, hCdecl, hAvR⟩
  obtain ⟨_, hdNs⟩ := gfs_isScalar_of_ctor hCdecl
  have hdNe9 : decl ≠ 9#64 := fun h => by rw [h] at hdNs; simp [isTaggedScalar] at hdNs
  c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hdNs])]; c0_hsteps
  apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
  refine ro_ctor_tag hRo hCdecl hM ?_; c0_hsteps
  apply wp_call_of_spec; apply hCanon
  dsimp only [vals, Arg.val, lkScCheckCanonStd3AxiomSoundSpec]
  refine ⟨lkHeapGoodMpz H, mObj, .axInfo av, _, hRo, ⟨avp, hCdecl, hAvR⟩, hM, fun rc hrc hAx => ?_⟩
  rcases hrc with rfl | rfl; · c0_hsteps; exact hZ
  obtain ⟨av', hEqAv, hStd3⟩ := hAx rfl; injection hEqAv with hEqAv; subst hEqAv
  have hStd3Save := hStd3
  rcases av with ⟨⟨nm, lps, ty⟩, isu⟩
  rcases hAvR with ⟨cvp, hCav, nmp, lpp, typ, hCcv, hNmR, _, hTyR⟩
  c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ro_ctor_get0 hRo hCdecl hM ?_
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ro_ctor_get0 hRo hCav hM ?_
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ro_ctor_get0 hRo hCcv hM ?_
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ro_ctor_get2 hRo hCcv hM ?_
  have hNm1 : roNameIsStr1Pure (lkNameToRo (lkStrName1 "propext")) (8 : BitVec 64)
      (0x00747865706F7270 : BitVec 64) (0 : BitVec 64) = true :=
    (sc_roNameIsStr1Pure_iff (s := "propext") (by decide) (by decide) sc_pb_propext).mpr rfl
  have hNmCh : roNameIsStr2Pure (lkNameToRo (lkStrName2 "Classical" "choice")) (10 : BitVec 64)
      (0x6163697373616C43 : BitVec 64) (0x000000000000006C : BitVec 64)
      (7 : BitVec 64) (0x00006563696F6863 : BitVec 64) = true :=
    (sc_roNameIsStr2Pure_iff (p := "Classical") (s := "choice")
      (by decide) (by decide) sc_pb_classical (by decide) (by decide) sc_pb_choice).mpr rfl
  have hPbQ : packedBytes (5#64 : BitVec 64).toNat 0x00000000746F7551#64 0#64 =
      "Quot".toUTF8.toList ++ [0] := by
    rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
  have hNmQs : roNameIsStr2Pure (lkNameToRo (lkStrName2 "Quot" "sound")) (5 : BitVec 64)
      (0x00000000746F7551 : BitVec 64) (0 : BitVec 64)
      (6 : BitVec 64) (0x000000646E756F73 : BitVec 64) = true :=
    (sc_roNameIsStr2Pure_iff (p := "Quot") (s := "sound")
      (by decide) (by decide) hPbQ (by decide) (by decide) sc_pb_sound).mpr rfl
  rcases hStd3 with ⟨_, ⟨hNmEq, _, hPe⟩ | ⟨_, _, hNmEq, _, hQs⟩ | ⟨_, _, hNmEq, _, hCh⟩⟩
  · dsimp only at hNmEq hPe; subst hNmEq
    apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
    refine ⟨lkHeapGoodMpz H, mObj, lkStrName1 "propext", _, hRo, hNmR, hM, ?_⟩
    rw [hNm1]; simp only [↓reduceIte]; c0_hsteps
    rcases hPe with ⟨_, _, _, _, _, _, hTyEq⟩; subst hTyEq
    rcases hTyR with ⟨_, _, _, hCt0, _, _, _, _, _, hCb1, _, _, _, _, _, hCb2, _, hi0, he0⟩
    rcases hi0 with ⟨_, _, hCi0, ⟨_, _, hCi1, ⟨_, _, hCiff, hIffNm, _⟩, _⟩, _⟩
    rcases he0 with ⟨_, _, hCe0, ⟨_, _, hCe1, ⟨_, _, hCe2, ⟨_, _, hCeq, hEqNm, _⟩, _⟩, _⟩, _⟩
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCt0 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCb1 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCb2 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCi0 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCi1 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCb2 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCe0 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCe1 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCe2 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCeq hM ?_
    apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, gfEnvHasCanonEqSoundSpec]
    refine ⟨rt, H, ext, rest, envD, _, F, hEnv.1, hInv, gfs_goodMpz_liveName_to_H hEqNm, hm,
      fun rEq hrEq hCanonEq => ?_⟩
    rcases hrEq with rfl | rfl; · c0_hsteps; exact hZ
    have hCanEq := (hCanonEq rfl).2
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCiff hM ?_
    apply wp_call_of_spec; apply hIff; dsimp only [vals, Arg.val, gfEnvHasCanonIffSoundSpec]
    refine ⟨rt, H, ext, rest, envD, _, F, hEnv.1, hInv, gfs_goodMpz_liveName_to_H hIffNm, hm,
      fun rIff hrIff hCanonIff => hQro rIff hrIff fun h1 =>
        ⟨hStd3Save, Or.inl ⟨rfl, hCanEq, (hCanonIff h1).2⟩⟩⟩
  · dsimp only at hNmEq hQs; subst hNmEq
    have hNotP : roNameIsStr1Pure (lkNameToRo (lkStrName2 "Quot" "sound")) (8 : BitVec 64)
        (0x00747865706F7270 : BitVec 64) (0 : BitVec 64) = false := by
      rw [Bool.eq_false_iff]; intro h
      have he := (sc_roNameIsStr1Pure_iff (s := "propext") (by decide)
        (by decide) sc_pb_propext).mp h
      unfold lkStrName1 lkStrName2 at he; cases he
    have hNotCh : roNameIsStr2Pure (lkNameToRo (lkStrName2 "Quot" "sound")) (10 : BitVec 64)
        (0x6163697373616C43 : BitVec 64) (0x000000000000006C : BitVec 64)
        (7 : BitVec 64) (0x00006563696F6863 : BitVec 64) = false := by
      rw [Bool.eq_false_iff]; intro h
      have he := (sc_roNameIsStr2Pure_iff (p := "Classical") (s := "choice")
        (by decide) (by decide) sc_pb_classical (by decide) (by decide) sc_pb_choice).mp h
      unfold lkStrName2 lkStrName1 at he
      injection he with h1 _; injection h1 with _ h2
      rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList] at h2
      revert h2; decide
    apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
    refine ⟨lkHeapGoodMpz H, mObj, lkStrName2 "Quot" "sound", _, hRo, hNmR, hM, ?_⟩
    rw [hNotP]; simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
    apply wp_call_of_spec; apply hS2; dsimp only [vals, Arg.val, lkScNameIsStr2SoundSpec]
    refine ⟨lkHeapGoodMpz H, mObj, lkStrName2 "Quot" "sound", _, hRo, hNmR, hM, ?_⟩
    rw [hNotCh]; simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
    apply wp_call_of_spec; apply hS2; dsimp only [vals, Arg.val, lkScNameIsStr2SoundSpec]
    refine ⟨lkHeapGoodMpz H, mObj, lkStrName2 "Quot" "sound", _, hRo, hNmR, hM, ?_⟩
    rw [hNmQs]; simp only [↓reduceIte]; c0_hsteps
    rcases hQs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTyEq⟩
    dsimp only at hTyEq; subst hTyEq
    rcases hTyR with ⟨_, _, _, hCq0, _, _, _, _, _, hCq1, _, _, _, _, _, hCq2, _, _,
      _, _, _, hCq3, _, _, _, _, _, hCq4, _, _, _, _, hCret, hEq2R, hQmkR⟩
    rcases hQmkR with ⟨_, _, hCm0, ⟨_, _, hCm1, ⟨_, _, hCm2, ⟨_, _, hCqmk, hQmkNm, _⟩, _⟩, _⟩, _⟩
    rcases hEq2R with ⟨_, _, hCeq2, ⟨_, _, hCeq1, ⟨_, _, hCeq, hEqNm, _⟩,
      ⟨_, _, hCqt0, ⟨_, _, hCqt1, ⟨_, _, hCqt, hQtNm, _⟩, _⟩, _⟩⟩, _⟩
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCq0 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCq1 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCq2 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCq3 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCq4 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCret hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCm0 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCm1 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCm2 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCret hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCeq2 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCeq1 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCeq1 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCqt0 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCqt1 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCeq hM ?_
    apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, gfEnvHasCanonEqSoundSpec]
    refine ⟨rt, H, ext, rest, envD, _, F, hEnv.1, hInv, gfs_goodMpz_liveName_to_H hEqNm, hm,
      fun rEq hrEq hCanonEq => ?_⟩
    rcases hrEq with rfl | rfl; · c0_hsteps; exact hZ
    have hCanEq := (hCanonEq rfl).2
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCqt hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCqmk hM ?_
    apply wp_call_of_spec; apply hQt; dsimp only [vals, Arg.val, gfEnvHasCanonQuotTypesSoundSpec]
    refine ⟨rt, H, ext, rest, envD, _, _, F, hEnv.1, hInv,
      gfs_goodMpz_liveName_to_H hQtNm, gfs_goodMpz_liveName_to_H hQmkNm, hm,
      fun rQt hrQt hCanonQt => hQro rQt hrQt fun h1 =>
        ⟨hStd3Save, Or.inr (Or.inr ⟨rfl, hCanEq, hCanonQt h1⟩)⟩⟩
  · dsimp only at hNmEq hCh; subst hNmEq
    have hNotP : roNameIsStr1Pure (lkNameToRo (lkStrName2 "Classical" "choice")) (8 : BitVec 64)
        (0x00747865706F7270 : BitVec 64) (0 : BitVec 64) = false := by
      rw [Bool.eq_false_iff]; intro h
      have he := (sc_roNameIsStr1Pure_iff (s := "propext") (by decide)
        (by decide) sc_pb_propext).mp h
      unfold lkStrName1 lkStrName2 at he; cases he
    apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
    refine ⟨lkHeapGoodMpz H, mObj, lkStrName2 "Classical" "choice", _, hRo, hNmR, hM, ?_⟩
    rw [hNotP]; simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
    apply wp_call_of_spec; apply hS2; dsimp only [vals, Arg.val, lkScNameIsStr2SoundSpec]
    refine ⟨lkHeapGoodMpz H, mObj, lkStrName2 "Classical" "choice", _, hRo, hNmR, hM, ?_⟩
    rw [hNmCh]; simp only [↓reduceIte]; c0_hsteps
    rcases hCh with ⟨_, _, _, _, hTyEq⟩; subst hTyEq
    rcases hTyR with ⟨_, _, _, hCh0, _, _, _, _, _, hCh1, _,
      ⟨_, _, hCne0, ⟨_, _, hCne, hNeNm, _⟩, _⟩, _⟩
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get2 hRo hCh0 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCh1 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCne0 hM ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCne hM ?_
    apply wp_call_of_spec; apply hNe; dsimp only [vals, Arg.val, gfEnvHasCanonNonemptySoundSpec]
    refine ⟨rt, H, ext, rest, envD, _, F, hEnv.1, hInv, gfs_goodMpz_liveName_to_H hNeNm, hm,
      fun rNe hrNe hCanonNe => hQro rNe hrNe fun h1 =>
        ⟨hStd3Save, Or.inr (Or.inl ⟨rfl, (hCanonNe h1).2⟩)⟩⟩

private theorem gfs_check_std3_decl_defn_sound_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    {rt pool envRaw decl : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {rest : Bag}
    {envD : LkDecodeEnvData} {dv : LkDefinitionVal} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hevNe : envRaw ≠ 0#64) (hdNe : decl ≠ 0#64)
    (hDecl0 : LiveDeclIn H decl (.defnDecl dv))
    (hInv : v2HeapInv H (bagAdd envD.bag rest)) (hCl : LkMpzAllocClosedOn H (Eq decl))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m)
    (hQro : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) →
      (rc = 1#32 → LkDeclStd3GateOk H envD (.defnDecl dv)) → Q (rc, ()) m) :
    Func.wp Γ lk_sf_v2_check_std3_decl.body (rt, pool, envRaw, decl, ()) m Q X := by
  dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
  have hDecl := plug_liveDecl_to_goodMpz hInv.1.1 hCl rfl hDecl0
  obtain ⟨_, mObj, _, hRo, _, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hInv.1 (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (envD.mem (H, ext) envRaw ⋆ F)) m)
  obtain ⟨Robj, hM⟩ : ∃ Robj, (Eq mObj ⋆ Robj) m := ⟨_, by fperm hmSp⟩
  rcases hDecl with ⟨vp, hCdecl, cvp, _, _, _, hCdv, ⟨nmp, _, _, hCcv, hNmR, _, _⟩, _, _, _⟩
  obtain ⟨_, hdNs⟩ := gfs_isScalar_of_ctor hCdecl
  obtain ⟨hv0, hvNs⟩ := gfs_isScalar_of_ctor hCdv
  obtain ⟨hcv0, hcvNs⟩ := gfs_isScalar_of_ctor hCcv
  have hdNe9 : decl ≠ 9#64 := fun h => by rw [h] at hdNs; simp [isTaggedScalar] at hdNs
  have hZ : Q (0#32, ()) m := hQro 0#32 (Or.inl rfl) (fun h => by cases h)
  c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hdNs])]; c0_hsteps
  apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
  refine ro_ctor_tag hRo hCdecl hM ?_; c0_hsteps
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ro_ctor_get0 hRo hCdecl hM ?_; c0_hsteps
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hvNs])]; c0_hsteps
  apply wp_call_of_spec; apply hU8; dsimp only [vals, Arg.val]
  refine gfs_ctor_get_u8_defSafety hRo hCdv hM ?_
  rcases dv with ⟨⟨dvNm, dvLps, dvTy⟩, dvVal, dvHints, dvSaf, dvAll⟩
  cases dvSaf with
  | unsafeDef | partialDef => dsimp only [LkDefSafety.toU8]; c0_hsteps; exact hZ
  | safeDef =>
    dsimp only [LkDefSafety.toU8]; c0_hsteps; apply wp_call_of_spec; apply hGet
    dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCdv hM ?_; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hcvNs])]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCcv hM ?_
    apply wp_call_of_spec; apply hQTag; dsimp only [vals, Arg.val, lkScStdQuotTagSoundSpec]
    refine ⟨lkHeapGoodMpz H, mObj, dvNm, _, hRo, hNmR, hM, fun tag hTagIff => ?_⟩
    by_cases ht0 : tag = 0#32
    · subst ht0; have hNQ : LkNameNotStdQuot dvNm := hTagIff.mp rfl
      have hPbFalse : packedBytes (6 : BitVec 64).toNat 0x00000065736C6146 0 =
          "False".toUTF8.toList ++ [0] := by
        rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
      c0_hsteps; apply wp_call_of_spec; apply hS1
      dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
      refine ⟨lkHeapGoodMpz H, mObj, dvNm, _, hRo, hNmR, hM, ?_⟩
      by_cases hEqB : roNameIsStr1Pure (lkNameToRo dvNm) (3 : BitVec 64)
          (0x0000000000007145 : BitVec 64) (0 : BitVec 64) = true
      · rw [ite_eq_left hEqB]; c0_hsteps; exact hZ
      · rw [ite_eq_right hEqB]
        have hNeEq : dvNm ≠ lkStrName1 "Eq" := fun h =>
          hEqB ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_eq).mpr h)
        c0_hsteps; apply wp_call_of_spec; apply hS1
        dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
        refine ⟨lkHeapGoodMpz H, mObj, dvNm, _, hRo, hNmR, hM, ?_⟩
        by_cases hIffB : roNameIsStr1Pure (lkNameToRo dvNm) (4 : BitVec 64)
            (0x0000000000666649 : BitVec 64) (0 : BitVec 64) = true
        · rw [ite_eq_left hIffB]; c0_hsteps; exact hZ
        · rw [ite_eq_right hIffB]
          have hNeIff : dvNm ≠ lkStrName1 "Iff" := fun h =>
            hIffB ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_iff).mpr h)
          c0_hsteps; apply wp_call_of_spec; apply hS1
          dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
          refine ⟨lkHeapGoodMpz H, mObj, dvNm, _, hRo, hNmR, hM, ?_⟩
          by_cases hNeB : roNameIsStr1Pure (lkNameToRo dvNm) (9 : BitVec 64)
              (0x7974706D656E6F4E : BitVec 64) (0 : BitVec 64) = true
          · rw [ite_eq_left hNeB]; c0_hsteps; exact hZ
          · rw [ite_eq_right hNeB]
            have hNeNe : dvNm ≠ lkStrName1 "Nonempty" := fun h =>
              hNeB ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_nonempty).mpr h)
            c0_hsteps; apply wp_call_of_spec; apply hS1
            dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
            refine ⟨lkHeapGoodMpz H, mObj, dvNm, _, hRo, hNmR, hM, ?_⟩
            by_cases hFlB : roNameIsStr1Pure (lkNameToRo dvNm) (6 : BitVec 64)
                (0x00000065736C6146 : BitVec 64) (0 : BitVec 64) = true
            · rw [ite_eq_left hFlB]; c0_hsteps; exact hZ
            · rw [ite_eq_right hFlB]
              have hNeFl : dvNm ≠ lkStrName1 "False" := fun h =>
                hFlB ((sc_roNameIsStr1Pure_iff (by decide) (by decide) hPbFalse).mpr h)
              c0_hsteps
              exact hQro 1#32 (Or.inr rfl) fun _ => ⟨rfl, hNQ, hNeEq, hNeIff, hNeNe, hNeFl⟩
    · c0_hsteps; exact hZ

private theorem gfs_check_std3_decl_thm_sound_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    {rt pool envRaw decl : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {rest : Bag}
    {envD : LkDecodeEnvData} {tv : LkTheoremVal} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hevNe : envRaw ≠ 0#64) (hdNe : decl ≠ 0#64)
    (hDecl0 : LiveDeclIn H decl (.thmDecl tv))
    (hInv : v2HeapInv H (bagAdd envD.bag rest)) (hCl : LkMpzAllocClosedOn H (Eq decl))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m)
    (hQro : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) →
      (rc = 1#32 → LkDeclStd3GateOk H envD (.thmDecl tv)) → Q (rc, ()) m) :
    Func.wp Γ lk_sf_v2_check_std3_decl.body (rt, pool, envRaw, decl, ()) m Q X := by
  dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
  have hDecl := plug_liveDecl_to_goodMpz hInv.1.1 hCl rfl hDecl0
  obtain ⟨_, mObj, _, hRo, _, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hInv.1 (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (envD.mem (H, ext) envRaw ⋆ F)) m)
  obtain ⟨Robj, hM⟩ : ∃ Robj, (Eq mObj ⋆ Robj) m := ⟨_, by fperm hmSp⟩
  rcases hDecl with ⟨vp, hCdecl, cvp, _, _, hCtv, ⟨nmp, _, _, hCcv, hNmR, _, _⟩, _, _⟩
  obtain ⟨_, hdNs⟩ := gfs_isScalar_of_ctor hCdecl
  obtain ⟨_, hvNs⟩ := gfs_isScalar_of_ctor hCtv
  obtain ⟨_, hcvNs⟩ := gfs_isScalar_of_ctor hCcv
  have hdNe9 : decl ≠ 9#64 := fun h => by rw [h] at hdNs; simp [isTaggedScalar] at hdNs
  have hZ : Q (0#32, ()) m := hQro 0#32 (Or.inl rfl) (fun h => by cases h)
  c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hdNs])]; c0_hsteps
  apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
  refine ro_ctor_tag hRo hCdecl hM ?_; c0_hsteps
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ro_ctor_get0 hRo hCdecl hM ?_; c0_hsteps
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hvNs])]; c0_hsteps
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ro_ctor_get0 hRo hCtv hM ?_; c0_hsteps
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hcvNs])]; c0_hsteps
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ro_ctor_get0 hRo hCcv hM ?_
  apply wp_call_of_spec; apply hQTag; dsimp only [vals, Arg.val, lkScStdQuotTagSoundSpec]
  refine ⟨lkHeapGoodMpz H, mObj, tv.toConstantVal.name, _, hRo, hNmR, hM, fun tag hTagIff => ?_⟩
  by_cases ht0 : tag = 0#32
  · subst ht0; have hNQ : LkNameNotStdQuot tv.toConstantVal.name := hTagIff.mp rfl
    have hPbFalse : packedBytes (6 : BitVec 64).toNat 0x00000065736C6146 0 =
        "False".toUTF8.toList ++ [0] := by
      rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    c0_hsteps; apply wp_call_of_spec; apply hS1
    dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
    refine ⟨lkHeapGoodMpz H, mObj, tv.toConstantVal.name, _, hRo, hNmR, hM, ?_⟩
    by_cases hEqB : roNameIsStr1Pure (lkNameToRo tv.toConstantVal.name) (3 : BitVec 64)
        (0x0000000000007145 : BitVec 64) (0 : BitVec 64) = true
    · rw [ite_eq_left hEqB]; c0_hsteps; exact hZ
    · rw [ite_eq_right hEqB]
      have hNeEq : tv.toConstantVal.name ≠ lkStrName1 "Eq" := fun h =>
        hEqB ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_eq).mpr h)
      c0_hsteps; apply wp_call_of_spec; apply hS1
      dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
      refine ⟨lkHeapGoodMpz H, mObj, tv.toConstantVal.name, _, hRo, hNmR, hM, ?_⟩
      by_cases hIffB : roNameIsStr1Pure (lkNameToRo tv.toConstantVal.name) (4 : BitVec 64)
          (0x0000000000666649 : BitVec 64) (0 : BitVec 64) = true
      · rw [ite_eq_left hIffB]; c0_hsteps; exact hZ
      · rw [ite_eq_right hIffB]
        have hNeIff : tv.toConstantVal.name ≠ lkStrName1 "Iff" := fun h =>
          hIffB ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_iff).mpr h)
        c0_hsteps; apply wp_call_of_spec; apply hS1
        dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
        refine ⟨lkHeapGoodMpz H, mObj, tv.toConstantVal.name, _, hRo, hNmR, hM, ?_⟩
        by_cases hNeB : roNameIsStr1Pure (lkNameToRo tv.toConstantVal.name) (9 : BitVec 64)
            (0x7974706D656E6F4E : BitVec 64) (0 : BitVec 64) = true
        · rw [ite_eq_left hNeB]; c0_hsteps; exact hZ
        · rw [ite_eq_right hNeB]
          have hNeNe : tv.toConstantVal.name ≠ lkStrName1 "Nonempty" := fun h =>
            hNeB ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_nonempty).mpr h)
          c0_hsteps; apply wp_call_of_spec; apply hS1
          dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
          refine ⟨lkHeapGoodMpz H, mObj, tv.toConstantVal.name, _, hRo, hNmR, hM, ?_⟩
          by_cases hFlB : roNameIsStr1Pure (lkNameToRo tv.toConstantVal.name) (6 : BitVec 64)
              (0x00000065736C6146 : BitVec 64) (0 : BitVec 64) = true
          · rw [ite_eq_left hFlB]; c0_hsteps; exact hZ
          · rw [ite_eq_right hFlB]
            have hNeFl : tv.toConstantVal.name ≠ lkStrName1 "False" := fun h =>
              hFlB ((sc_roNameIsStr1Pure_iff (by decide) (by decide) hPbFalse).mpr h)
            c0_hsteps; exact hQro 1#32 (Or.inr rfl) fun _ => ⟨hNQ, hNeEq, hNeIff, hNeNe, hNeFl⟩
  · c0_hsteps; exact hZ

private theorem gfs_check_std3_decl_induct_sound_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hIU : Γ.Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec)
    (hIndT : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hItCs : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hCdNm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    {rt pool envRaw decl : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {rest : Bag}
    {envD : LkDecodeEnvData} {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {iu : Bool} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hevNe : envRaw ≠ 0#64) (hdNe : decl ≠ 0#64)
    (hDecl0 : LiveDeclIn H decl (.inductDecl lps np tys iu))
    (hInv : v2HeapInv H (bagAdd envD.bag rest)) (hCl : LkMpzAllocClosedOn H (Eq decl))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m)
    (hQro : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) →
      (rc = 1#32 → LkDeclStd3GateOk H envD (.inductDecl lps np tys iu)) → Q (rc, ()) m) :
    Func.wp Γ lk_sf_v2_check_std3_decl.body (rt, pool, envRaw, decl, ()) m Q X := by
  dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
  have hDecl := plug_liveDecl_to_goodMpz hInv.1.1 hCl rfl hDecl0
  obtain ⟨_, mObj, _, hRo, _, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hInv.1 (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (envD.mem (H, ext) envRaw ⋆ F)) m)
  obtain ⟨Robj, hM⟩ : ∃ Robj, (Eq mObj ⋆ Robj) m := ⟨_, by fperm hmSp⟩
  rcases hDecl with ⟨lpp, npp, tsp, hCdecl, _, _, hTysR⟩
  obtain ⟨_, hdNs⟩ := gfs_isScalar_of_ctor hCdecl
  have hdNe9 : decl ≠ 9#64 := fun h => by rw [h] at hdNs; simp [isTaggedScalar] at hdNs
  have hZ : Q (0#32, ()) m := hQro 0#32 (Or.inl rfl) (fun h => by cases h)
  c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hdNs])]; c0_hsteps
  apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
  refine ro_ctor_tag hRo hCdecl hM ?_; c0_hsteps
  apply wp_call_of_spec; apply hIU; dsimp only [vals, Arg.val]
  refine gfs_v2_decl_is_unsafe_induct hRo hCdecl hM ?_
  cases iu with
  | true => simp only [↓reduceIte]; c0_hsteps; exact hZ
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
    apply wp_call_of_spec; apply hIndT; dsimp only [vals, Arg.val]
    refine gfs_fieldGet_k hRo hCdecl hM 2 (by simp) (by decide) ?_
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkInductiveType)
      (fun s => (s.1, ())) (fun s => s.2.length)
      (fun s => LkListRealizes (lkHeapGoodMpz H) LkPersistMap.empty
        (LkInductiveType.Realizes (lkHeapGoodMpz H) LkPersistMap.empty) s.2 s.1 ∧
        ((∀ it ∈ s.2, LkNameNotStdQuot it.name ∧ ∀ c ∈ it.ctors, LkNameNotStdQuot c.name) →
          ∀ it ∈ tys, LkNameNotStdQuot it.name ∧ ∀ c ∈ it.ctors, LkNameNotStdQuot c.name))
      (fun _ => Eq m) emp (fun _L hL => hL (tsp, tys) m ⟨hTysR, id⟩ (by rw [sep_emp]))
      fun _L ⟨curTs, curT⟩ mT ⟨hcurT, hContT⟩ hmT ihT => ?_
    rw [sep_emp] at hmT; subst hmT
    cases curT with
    | nil =>
      rw [LkListRealizes] at hcurT; subst hcurT; clear ihT; c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_left (by decide)]; c0_hsteps
      exact hQro 1#32 (Or.inr rfl) fun _ => ⟨rfl, hContT (fun _ h => nomatch h)⟩
    | cons it its =>
      rcases hcurT with ⟨itp, itsp, hCT, ⟨inmp, ityp, icsp, hCit, hinm, _, hics⟩, hitsR⟩
      obtain ⟨_, hTns⟩ := gfs_isScalar_of_ctor hCT
      obtain ⟨_, hitns⟩ := gfs_isScalar_of_ctor hCit
      have hTne : curTs ≠ 0#64 := hCT.1; have hitne : itp ≠ 0#64 := hCit.1
      c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hTns])]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCT hM ?_; c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hitns])]; c0_hsteps
      apply wp_call_of_spec; apply hItNm; dsimp only [vals, Arg.val]
      refine gfs_fieldGet_k hRo hCit hM 0 (by simp) (by decide) ?_
      apply wp_call_of_spec; apply hQTag; dsimp only [vals, Arg.val, lkScStdQuotTagSoundSpec]
      refine ⟨lkHeapGoodMpz H, mObj, it.name, _, hRo, hinm, hM, fun tag hTagIff => ?_⟩
      by_cases ht0 : tag = 0#32
      · subst ht0; have hItOk : LkNameNotStdQuot it.name := hTagIff.mp rfl
        c0_hsteps; apply wp_call_of_spec; apply hItCs; dsimp only [vals, Arg.val]
        refine gfs_fieldGet_k hRo hCit hM 2 (by simp) (by decide) ?_
        refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkConstructor)
          (fun s => (s.1, ())) (fun s => s.2.length)
          (fun s => LkListRealizes (lkHeapGoodMpz H) LkPersistMap.empty
            (LkConstructor.Realizes (lkHeapGoodMpz H) LkPersistMap.empty) s.2 s.1 ∧
            ((∀ c ∈ s.2, LkNameNotStdQuot c.name) →
              ∀ c ∈ it.ctors, LkNameNotStdQuot c.name))
          (fun _ => Eq m) emp (fun _L hL => hL (icsp, it.ctors) m ⟨hics, id⟩ (by rw [sep_emp]))
          fun _L ⟨curCs, curC⟩ mC ⟨hcurC, hContC⟩ hmC ihC => ?_
        rw [sep_emp] at hmC; subst hmC
        cases curC with
        | nil =>
          rw [LkListRealizes] at hcurC; subst hcurC; clear ihC; c0_hsteps
          apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
          rw [ite_eq_left (by decide)]; c0_hsteps
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get1 hRo hCT hM ?_; c0_hsteps
          have hCsOk : ∀ c ∈ it.ctors, LkNameNotStdQuot c.name := hContC (fun _ h => nomatch h)
          exact ihT (itsp, its) m (by simp)
            ⟨hitsR, fun hRest => hContT fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hItOk, hCsOk⟩
              · exact hRest x hx'⟩ (by rw [sep_emp])
        | cons c cs' =>
          rcases hcurC with ⟨cp, csp', hCC, ⟨cnmp, _, hCcd, hcnm, _⟩, hcsR'⟩
          obtain ⟨_, hCns⟩ := gfs_isScalar_of_ctor hCC
          obtain ⟨_, hcdns⟩ := gfs_isScalar_of_ctor hCcd
          have hCne : curCs ≠ 0#64 := hCC.1; have hcdne : cp ≠ 0#64 := hCcd.1
          c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
          rw [ite_eq_right (by simp [hCns])]; c0_hsteps
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get0 hRo hCC hM ?_; c0_hsteps
          apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
          rw [ite_eq_right (by simp [hcdns])]; c0_hsteps
          apply wp_call_of_spec; apply hCdNm; dsimp only [vals, Arg.val]
          refine gfs_fieldGet_k hRo hCcd hM 0 (by simp) (by decide) ?_
          apply wp_call_of_spec; apply hQTag; dsimp only [vals, Arg.val, lkScStdQuotTagSoundSpec]
          refine ⟨lkHeapGoodMpz H, mObj, c.name, _, hRo, hcnm, hM, fun tagC hTagCIff => ?_⟩
          by_cases htc0 : tagC = 0#32
          · subst htc0; have hCOk : LkNameNotStdQuot c.name := hTagCIff.mp rfl
            c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hCC hM ?_; c0_hsteps
            exact ihC (csp', cs') m (by simp)
              ⟨hcsR', fun hRest => hContC fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hCOk
                · exact hRest x hx'⟩ (by rw [sep_emp])
          · clear ihC ihT; c0_hsteps; exact hZ
      · clear ihT; c0_hsteps; exact hZ

private theorem gfs_check_std3_decl_sound_wp (Γ : Env)
    (hMkNm : Γ.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec)
    (hEq : Γ.Has "lk_sf_v2_env_has_canon_eq" gfEnvHasCanonEqSoundSpec)
    (hIff : Γ.Has "lk_sf_v2_env_has_canon_iff" gfEnvHasCanonIffSoundSpec)
    (hNe : Γ.Has "lk_sf_v2_env_has_canon_nonempty" gfEnvHasCanonNonemptySoundSpec)
    (hQt : Γ.Has "lk_sf_v2_env_has_canon_quot_types" gfEnvHasCanonQuotTypesSoundSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hCanon : Γ.Has "lk_sc_check_canon_std3_axiom" lkScCheckCanonStd3AxiomSoundSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hIU : Γ.Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec)
    (hIndT : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hItCs : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hCdNm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0)) :
    ∀ xs m Q X, v2CheckStd3DeclSoundSpec xs m Q X →
      Func.wp Γ lk_sf_v2_check_std3_decl.body xs m Q X := by
  dsimp [lk_sf_v2_check_std3_decl]
  rintro ⟨rt, pool, envRaw, decl, ⟨⟩⟩ m Q X hspec
  dsimp only [v2CheckStd3DeclSoundSpec] at hspec
  by_cases hbad : rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hbad] at hspec; unfold Func.wp lk_sf_v2_check_std3_decl_body
    rcases hbad with rfl | rfl | rfl
    · c0_hsteps; exact hspec
    · by_cases hrt : rt = 0#64 <;> (try subst hrt) <;> (c0_hsteps; exact hspec)
    · by_cases hrt : rt = 0#64 <;> (try subst hrt)
      · c0_hsteps; exact hspec
      · by_cases hev : envRaw = 0#64 <;> (try subst hev) <;> (c0_hsteps; exact hspec)
  rw [ite_eq_right hbad] at hspec
  have hrtNe : rt ≠ 0#64 := fun h => hbad (Or.inl h)
  have hevNe : envRaw ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
  have hdNe : decl ≠ 0#64 := fun h => hbad (Or.inr (Or.inr h))
  rcases hspec with ⟨H, ext, rest, envD, d, F, hEnv, hDecl0, hInv, hFr, hCl, hm, hQ⟩
  have hQro : (d ≠ .quotDecl) →
      ((∀ ov, d ≠ .opaqueDecl ov) ∧ (∀ vs, d ≠ .mutualDefnDecl vs)) →
      ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) →
        (rc = 1#32 → LkDeclStd3GateOk H envD d) → Q (rc, ()) m :=
    fun _ hs rc hrc hGate => hQ rc H m (hrc.imp id Or.inl) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => hs)
      hGate (LkHeapLeOn.refl _ H) hEnv hInv hm
  cases d with
  | quotDecl =>
    unfold Func.wp lk_sf_v2_check_std3_decl_body
    rw [LiveDeclIn, LkDecl.Realizes] at hDecl0; subst hDecl0
    c0_hsteps; apply wp_call_of_spec; apply hMkNm
    dsimp only [vals, Arg.val, lkV2IndMkShortNameSpec]
    refine ⟨H, ext, bagAdd envD.bag rest, envD.mem (H, ext) envRaw ⋆ F, by decide, hInv, hFr,
      by fperm hm, fun H1 m1 hle1 hInv1 hm1 => ?_, fun nm H1 m1 hnmNe hsub1 hInv1 hnm1 hm1 => ?_⟩
    · c0_hsteps
      have hEnv1 : v2AlignEnvInv (H1, ext) envRaw envD :=
        v2AlignEnvInv_mono hEnv hInv1.1.1 (hle1.anti fun _ => heapReach_mono_roots fun q hq =>
          bagAdd_pos_left hq)
      have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ envD.mem (H1, ext) envRaw ⋆ F)
          m1 := by
        have h0 := sep_mono (P := envD.mem (H, ext) envRaw)
          (fun _ hx => gfs_envMem_heap_irrel (HB := H1) hx) (by fperm hm1)
        fperm h0
      exact hQ 2#32 H1 m1 (Or.inr (Or.inr rfl)) (fun h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun h => by cases h) hle1 hEnv1 hInv1 hm1'
    · c0_hsteps
      have hle1 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envD.bag rest))) H H1 := hsub1.to_on
      have hEnv1 : v2AlignEnvInv (H1, ext) envRaw envD :=
        v2AlignEnvInv_mono hEnv hInv1.1.1 (hle1.anti fun _ => heapReach_mono_roots fun q hq =>
          bagAdd_pos_left hq)
      have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ envD.mem (H1, ext) envRaw ⋆ F)
          m1 := by
        have h0 := sep_mono (P := envD.mem (H, ext) envRaw)
          (fun _ hx => gfs_envMem_heap_irrel (HB := H1) hx) (by fperm hm1)
        fperm h0
      have hInv1' : v2HeapInv H1 (bagAdd envD.bag (bagAdd (bagSingle nm) rest)) :=
        v2HeapInv_weaken (fun q => by
          dsimp only [bagAdd, bagSingle, UnivTcWhnfDeepWpBase.rcAdd1]
          by_cases hq : q = nm <;> simp [hq] <;> omega) hInv1
      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, gfEnvHasCanonEqSoundSpec]
      refine ⟨rt, H1, ext, bagAdd (bagSingle nm) rest, envD, _, F, hEnv1.1, hInv1', hnm1, hm1',
        fun ok hok hCanon1 => ?_⟩
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      have hFr1 : LkExtFramed ext (envD.mem (H1, ext) envRaw ⋆ F) := fun q c hqc mx hmx =>
        hFr q c hqc mx (sep_mono (fun _ hx => gfs_envMem_heap_irrel (HB := H) hx) hmx)
      refine v2HeapInv_dec hFr1 hInv1 (by fperm hm1') fun _ H2 m2 hle2 _ hInv2 hm2 => ?_
      have hle02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envD.bag rest))) H H2 :=
        lkHeapLeOn_reach_trans hle1 hle2
      have hleEnv2 : LkHeapLeOn (HeapReach H1 (rcSupp envD.bag)) H1 H2 :=
        hle2.anti fun _ => heapReach_mono_roots fun q hq => bagAdd_pos_left hq
      have hEnv2 : v2AlignEnvInv (H2, ext) envRaw envD :=
        v2AlignEnvInv_mono hEnv hInv2.1.1 (hle02.anti fun _ => heapReach_mono_roots fun q hq =>
          bagAdd_pos_left hq)
      have hm2' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ envD.mem (H2, ext) envRaw ⋆ F)
          m2 := by
        have h0 := sep_mono (P := envD.mem (H1, ext) envRaw)
          (fun _ hx => gfs_envMem_heap_irrel (HB := H2) hx) (by fperm hm2)
        fperm h0
      c0_hsteps; exact hQ ok H2 m2 (hok.imp id Or.inl) (fun h => absurd rfl h)
        (fun _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
        (fun h1 => gfs_envHasCanonEq_mono hleEnv2 (hCanon1 h1).2) hle02 hEnv2 hInv2 hm2'
  | axDecl av =>
    exact gfs_check_std3_decl_ax_sound_wp Γ hEq hIff hNe hQt hSc hDk hCanon hGet hS1 hS2
      hrtNe hevNe hdNe hEnv hDecl0 hInv (hCl (fun h => by cases h)) hm
      (hQro (fun h => by cases h) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
  | defnDecl dv =>
    exact gfs_check_std3_decl_defn_sound_wp Γ hSc hDk hGet hU8 hS1 hQTag hrtNe hevNe hdNe
      hDecl0 hInv (hCl (fun h => by cases h)) hm
      (hQro (fun h => by cases h) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
  | thmDecl tv =>
    exact gfs_check_std3_decl_thm_sound_wp Γ hSc hDk hGet hS1 hQTag hrtNe hevNe hdNe
      hDecl0 hInv (hCl (fun h => by cases h)) hm
      (hQro (fun h => by cases h) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
  | inductDecl lps np tys iu =>
    exact gfs_check_std3_decl_induct_sound_wp Γ hSc hDk hGet hQTag hIU hIndT hItNm hItCs hCdNm
      hrtNe hevNe hdNe hDecl0 hInv (hCl (fun h => by cases h)) hm
      (hQro (fun h => by cases h) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
  | opaqueDecl _ | mutualDefnDecl _ =>
    unfold Func.wp lk_sf_v2_check_std3_decl_body
    have hDecl := plug_liveDecl_to_goodMpz hInv.1.1 (hCl (fun h => by cases h)) rfl hDecl0
    obtain ⟨_, mObj, _, hRo, _, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hInv.1 (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (envD.mem (H, ext) envRaw ⋆ F)) m)
    obtain ⟨Robj, hM⟩ : ∃ Robj, (Eq mObj ⋆ Robj) m := ⟨_, by fperm hmSp⟩
    rcases hDecl with ⟨_, hCdecl, _⟩
    obtain ⟨_, hdNs⟩ := gfs_isScalar_of_ctor hCdecl
    have hdNe9 : decl ≠ 9#64 := fun h => by rw [h] at hdNs; simp [isTaggedScalar] at hdNs
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdNs])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hCdecl hM ?_; c0_hsteps
    exact hQ 0#32 H m (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩) (fun h _ => absurd rfl h)
      (fun h => by cases h) (LkHeapLeOn.refl _ H) hEnv hInv hm

private theorem gfs_sfCanonΓL1_xFree (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

private theorem gfs_foldFnEnv_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {nm : String} {as bs : List Ty} {S : Spec as bs} (hxb : EnvXFree Γ)
    (h : Γ.Has nm S) (hnot : nm ∉ fs.map Fn.name) : (foldFnEnv ro Ψ Γ fs).Has nm S := by
  induction fs generalizing Γ with
  | nil =>
    intro xs m Q X hs; unfold foldFnEnv; exact hxb _ _ _ _ _ _ _ _ (h xs m Q X hs)
  | cons f fs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    refine ih (extendFnEnv_xFree ro Ψ Γ f) (fun xs m Q X hs => ?_) hnot.2
    dsimp only [extendFnEnv]; rw [ite_eq_right hnot.1]
    exact hxb _ _ _ _ _ _ _ _ (h xs m Q X hs)

private theorem gfs_lift_L1 {ro : RoState} {Ψ : CodeSpecEnv} {fs : List Fn}
    {nm : String} {as bs : List Ty} {S : Spec as bs}
    (h : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) (hnot : nm ∉ fs.map Fn.name) :
    (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) fs).Has nm S :=
  gfs_foldFnEnv_prev (gfs_sfCanonΓL1_xFree ro) h hnot

private theorem gfs_lift_pre {ro : RoState} {Ψ : CodeSpecEnv} {pre post : List Fn}
    {nm : String} {as bs : List Ty} {S : Spec as bs}
    (h : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) pre).Has nm S)
    (hnot : nm ∉ post.map Fn.name) :
    (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) (pre ++ post)).Has nm S := by
  rw [foldFnEnv_append ro Ψ (gfs_sfCanonΓL1_xFree ro)]
  exact gfs_foldFnEnv_prev (foldFnEnv_xFree ro Ψ _ pre) h hnot

private theorem gfs_step {ro : RoState} {Ψ : CodeSpecEnv} {pre : List Fn} {f : Fn}
    {S : Spec f.as f.rs} (hMono : SpecMono S)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) pre) f.body xs m Q
        (fun _ _ _ _ => False)) :
    (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) (pre ++ [f])).Has f.name S := by
  rw [foldFnEnv_append ro Ψ (gfs_sfCanonΓL1_xFree ro)]
  intro xs m Q X hs
  dsimp only [foldFnEnv, extendFnEnv]; rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) (fun _ _ _ _ h => False.elim h) _ _
    (func_wp_to_wpRoInd (hwp xs m Q (hMono xs m Q Q X (fun _ _ _ _ => False) hs fun _ _ hq => hq)))⟩

public section

/-- **Sound Leaf 3 (`lk_sf_v2_check_std3_decl`) in `sfV2Std3GateEnv ro Ψ` over `LkTwoZoneExtInv +
v2HeapInv + v2AlignEnvInv` (ZERO `LkMpzAllocClosedOn` needed on `env`!)** -/
theorem sfV2Std3GateEnv_has_v2_check_std3_decl_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfV2Std3GateEnv ro Ψ).Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSoundSpec := by
  have hAllocStr :
      (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_alloc_string"
        Runtime.ProofsLeanObj2.lkAllocStringSpec :=
    sfCanonΓL1_has_rtCore ro hnd (f := lk_alloc_string)
      (by simp [sfRtObjLive_fns, sfHmapPsetLive_fns]) rfl rfl rfl
      (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])
  have hSc := sfCanonΓL1_has_sc_std3_sound ro hnd
  have hScLive := gf_sfCanonΓL1_has_sc_live ro hnd
  have hFind := sfCanonΓL1_has_sf_env_find_local ro hnd
  have hIsSc := sfCanonΓL1_has_is_scalar ro hnd; have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd; have hU8 := sfCanonΓL1_has_ctor_get_u8 ro hnd
  have hSeq : lkSfV2Std3Src_fns = [lk_sf_v2_env_has_canon_eq, lk_sf_v2_env_has_canon_iff,
      lk_sf_v2_env_has_canon_nonempty, lk_sf_v2_env_has_canon_quot_types,
      lk_sf_v2_check_std3_decl] := rfl
  let p0 := lkSfV2GuardSrc_fns; let p1 := p0 ++ [lk_v2_ind_mk_short_str]
  let p2 := p1 ++ [lk_v2_ind_mk_short_name]; let p3 := p2 ++ [lk_sf_v2_env_has_canon_eq]
  let p4 := p3 ++ [lk_sf_v2_env_has_canon_iff]; let p5 := p4 ++ [lk_sf_v2_env_has_canon_nonempty]
  let p6 := p5 ++ [lk_sf_v2_env_has_canon_quot_types]
  have hFull : sfV2Std3GateFns = p6 ++ [lk_sf_v2_check_std3_decl] := by
    simp only [sfV2Std3GateFns, hSeq, p6, p5, p4, p3, p2, p1, p0, List.append_assoc]; rfl
  have hStr : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p1).Has
      "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec :=
    gfs_step lkV2IndMkShortStrSpec_mono fun xs m Q hs =>
      lk_v2_ind_mk_short_str_wp _ (gfs_lift_L1 hAllocStr (by decide)) xs m Q _ hs
  have hNm : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p2).Has
      "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec :=
    gfs_step lkV2IndMkShortNameSpec_mono fun xs m Q hs =>
      lk_v2_ind_mk_short_name_wp _ hStr
        (gfs_lift_L1 (sfCanonΓL1_has_name_anon ro hnd) (by decide))
        (gfs_lift_L1 (UnivArenaDriverWpBase.sfCanonΓL1_has_name_mk_str_ext ro hnd) (by decide))
        xs m Q _ hs
  have hEq : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p3).Has
      "lk_sf_v2_env_has_canon_eq" gfEnvHasCanonEqSoundSpec :=
    gfs_step (fun _ _ _ _ _ _ ⟨rt, H, ext, R, d, nm, F, h1, h2, h3, h4, h5⟩ hi =>
      ⟨rt, H, ext, R, d, nm, F, h1, h2, h3, h4, fun r hr hok => hi _ _ (h5 r hr hok)⟩)
      fun xs m Q hs =>
      gf_env_has_canon_eq_sound_wp _ (gfs_lift_L1 hFind (by decide))
        (gfs_lift_L1 hIsSc (by decide)) (gfs_lift_L1 hTag (by decide))
        (gfs_lift_L1 hGet (by decide)) (gfs_lift_L1 hU8 (by decide))
        (gfs_lift_L1 hScLive.1 (by decide)) (gfs_lift_L1 hScLive.2.1 (by decide))
        (gfs_lift_L1 hScLive.2.2.1 (by decide)) (gfs_lift_L1 hScLive.2.2.2.1 (by decide))
        (gfs_lift_L1 hScLive.2.2.2.2.1 (by decide)) (gfs_lift_L1 hScLive.2.2.2.2.2 (by decide))
        xs m Q _ hs
  have hIff : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p4).Has
      "lk_sf_v2_env_has_canon_iff" gfEnvHasCanonIffSoundSpec :=
    gfs_step (fun _ _ _ _ _ _ ⟨rt, H, ext, R, d, nm, F, h1, h2, h3, h4, h5⟩ hi =>
      ⟨rt, H, ext, R, d, nm, F, h1, h2, h3, h4, fun r hr hok => hi _ _ (h5 r hr hok)⟩)
      fun xs m Q hs =>
      gf_env_has_canon_iff_sound_wp _ (gfs_lift_L1 hFind (by decide))
        (gfs_lift_L1 hIsSc (by decide)) (gfs_lift_L1 hTag (by decide))
        (gfs_lift_L1 hGet (by decide)) (gfs_lift_L1 hU8 (by decide))
        (gfs_lift_L1 hScLive.1 (by decide)) (gfs_lift_L1 hScLive.2.1 (by decide))
        (gfs_lift_L1 hScLive.2.2.2.1 (by decide)) (gfs_lift_L1 hScLive.2.2.2.2.1 (by decide))
        xs m Q _ hs
  have hNe : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p5).Has
      "lk_sf_v2_env_has_canon_nonempty" gfEnvHasCanonNonemptySoundSpec :=
    gfs_step (fun _ _ _ _ _ _ ⟨rt, H, ext, R, d, nm, F, h1, h2, h3, h4, h5⟩ hi =>
      ⟨rt, H, ext, R, d, nm, F, h1, h2, h3, h4, fun r hr hok => hi _ _ (h5 r hr hok)⟩)
      fun xs m Q hs =>
      gf_env_has_canon_nonempty_sound_wp _ (gfs_lift_L1 hFind (by decide))
        (gfs_lift_L1 hIsSc (by decide)) (gfs_lift_L1 hTag (by decide))
        (gfs_lift_L1 hGet (by decide)) (gfs_lift_L1 hU8 (by decide))
        (gfs_lift_L1 hScLive.1 (by decide)) (gfs_lift_L1 hScLive.2.1 (by decide))
        (gfs_lift_L1 hScLive.2.2.1 (by decide)) (gfs_lift_L1 hScLive.2.2.2.1 (by decide))
        (gfs_lift_L1 hScLive.2.2.2.2.1 (by decide)) (gfs_lift_L1 hScLive.2.2.2.2.2 (by decide))
        xs m Q _ hs
  have hQt : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p6).Has
      "lk_sf_v2_env_has_canon_quot_types" gfEnvHasCanonQuotTypesSoundSpec :=
    gfs_step (fun _ _ _ _ _ _ ⟨rt, H, ext, R, d, qn, mn, F, h1, h2, h3, h4, h5, h6⟩ hi =>
      ⟨rt, H, ext, R, d, qn, mn, F, h1, h2, h3, h4, h5, fun r hr hok => hi _ _ (h6 r hr hok)⟩)
      fun xs m Q hs =>
      gf_env_has_canon_quot_types_sound_wp _ (gfs_lift_L1 hFind (by decide))
        (gfs_lift_L1 hIsSc (by decide)) (gfs_lift_L1 hTag (by decide))
        (gfs_lift_L1 hGet (by decide)) (gfs_lift_L1 hU8 (by decide)) xs m Q _ hs
  unfold sfV2Std3GateEnv; rw [hFull]
  exact gfs_step v2CheckStd3DeclSoundSpec_mono fun xs m Q hs => gfs_check_std3_decl_sound_wp _
    (gfs_lift_pre (post := [lk_sf_v2_env_has_canon_eq, lk_sf_v2_env_has_canon_iff,
      lk_sf_v2_env_has_canon_nonempty, lk_sf_v2_env_has_canon_quot_types]) hNm (by decide))
    (gfs_lift_pre (post := [lk_sf_v2_env_has_canon_iff, lk_sf_v2_env_has_canon_nonempty,
      lk_sf_v2_env_has_canon_quot_types]) hEq (by decide))
    (gfs_lift_pre (post := [lk_sf_v2_env_has_canon_nonempty,
      lk_sf_v2_env_has_canon_quot_types]) hIff (by decide))
    (gfs_lift_pre (post := [lk_sf_v2_env_has_canon_quot_types]) hNe (by decide)) hQt
    (gfs_lift_L1 (sfCanonΓL1_has_dec_extCore ro) (by decide))
    (gfs_lift_L1 hIsSc (by decide)) (gfs_lift_L1 (sfCanonΓL1_has_decl_kind ro hnd) (by decide))
    (gfs_lift_L1 hSc.2.2.2.2.2.2.2 (by decide)) (gfs_lift_L1 hGet (by decide))
    (gfs_lift_L1 hU8 (by decide)) (gfs_lift_L1 hSc.1 (by decide))
    (gfs_lift_L1 hSc.2.1 (by decide)) (gfs_lift_L1 hSc.2.2.1 (by decide))
    (gfs_lift_L1 (sfCanonΓL1_has_decl_is_unsafe_induct ro hnd) (by decide))
    (gfs_lift_L1 (sfCanonΓL1_has_decl_induct_types ro hnd) (by decide))
    (gfs_lift_L1 (sfCanonΓL1_has_indtype_name ro hnd) (by decide))
    (gfs_lift_L1 (sfCanonΓL1_has_indtype_ctors ro hnd) (by decide))
    (gfs_lift_L1 (sfCanonΓL1_has_ctor_decl_name ro hnd) (by decide))
    xs m Q _ hs

end

#assert_std3 v2CheckStd3DeclSoundSpec
#assert_std3 v2CheckStd3DeclSoundSpec_mono
#assert_std3 sfV2Std3GateEnv_has_v2_check_std3_decl_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Gate
