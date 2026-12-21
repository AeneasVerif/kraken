/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.Core.Level
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ `lk_level_mk_{max,imax}` Compiled WPs (`SingleFile/UnivMpzBoundLeLvlMk`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) real compiled C0 WPs for
`lk_level_mk_max` and `lk_level_mk_imax` directly over `LkAlgHeapInvLe` + `LkLevelNatsBound`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (liveLevelIn_liveObjAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors (lkLevelGetLevelOffsetLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlMk leaked arch imports: {arch.toList}"

private theorem liveLevel_getOffset_le_depth_lm : ∀ (u : LkLevel), u.getOffset ≤ u.structDepth
  | .zero | .param _ | .mvar _ | .max _ _ | .imax _ _ => Nat.zero_le _
  | .succ v => Nat.succ_le_succ (liveLevel_getOffset_le_depth_lm v)

private theorem liveLevel_depthBounded_offset_lt_lm {u : LkLevel} (hdb : u.DepthBounded) :
    u.getOffset < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (liveLevel_getOffset_le_depth_lm u) hdb) (by decide)

private theorem liveLevel_zero_iff_lm {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : (p = 1#64 ↔ u = .zero) ∧ (p ≠ 1#64 → u ≠ .zero) := by
  have hiff : p = 1#64 ↔ u = .zero := by
    constructor
    · intro hp; subst hp
      cases u with
      | zero => rfl
      | succ _ | param _ | mvar _ =>
        rcases hu with ⟨_, ⟨_, hns, _⟩, _⟩
        exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hns]; decide)
      | max _ _ | imax _ _ =>
        rcases hu with ⟨_, _, ⟨_, hns, _⟩, _⟩
        exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hns]; decide)
    · intro h0; subst h0; exact hu
  exact ⟨hiff, fun hne h0 => hne (hiff.mpr h0)⟩

public section

/-- Inclusive-MPZ specification of `lk_level_mk_max` on `LkTwoZoneExtInv` + `LkAlgHeapInvLe` +
`LkLevelNatsBound`, exposing `LkHeapPin H H'`! -/
@[expose] def lkLevelMkMaxLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (lu lv : LkLevel),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧ lu.DepthBounded ∧ lv.DepthBounded ∧
      LkLevelNatsBound lu ∧ LkLevelNatsBound lv ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveLevelIn H' r (LkLevel.mkMax lu lv) ∧
          (LkLevel.mkMax lu lv).DepthBounded) → Q (r, ()) m'

/-- Inclusive-MPZ specification of `lk_level_mk_imax` on `LkTwoZoneExtInv` + `LkAlgHeapInvLe` +
`LkLevelNatsBound`, exposing `LkHeapPin H H'`! -/
@[expose] def lkLevelMkIMaxLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (lu lv : LkLevel),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧ lu.DepthBounded ∧ lv.DepthBounded ∧
      LkLevelNatsBound lu ∧ LkLevelNatsBound lv ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveLevelIn H' r (LkLevel.mkIMax lu lv) ∧
          (LkLevel.mkIMax lu lv).DepthBounded) → Q (r, ()) m'

theorem lkLevelMkMaxLeSpec_xfree : lkLevelMkMaxLeSpec.XFree := by xfree
theorem lkLevelMkIMaxLeSpec_xfree : lkLevelMkIMaxLeSpec.XFree := by xfree

theorem lkLevelMkMaxLeSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkLevelMkMaxLeSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkLevelMkMaxLeSpec xs m Q2 X2 := by
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, F, lu, lv, hFr, hSt, hu, hv, hdbU, hdbV, hbU, hbV, hm, hQ⟩ himp
  exact ⟨M, H, R, ext, F, lu, lv, hFr, hSt, hu, hv, hdbU, hdbV, hbU, hbV, hm,
    fun r H' m' hP hSt' hm' hr => himp _ _ (hQ r H' m' hP hSt' hm' hr)⟩

theorem lkLevelMkIMaxLeSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkLevelMkIMaxLeSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkLevelMkIMaxLeSpec xs m Q2 X2 := by
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, F, lu, lv, hFr, hSt, hu, hv, hdbU, hdbV, hbU, hbV, hm, hQ⟩ himp
  exact ⟨M, H, R, ext, F, lu, lv, hFr, hSt, hu, hv, hdbU, hdbV, hbU, hbV, hm,
    fun r H' m' hP hSt' hm' hr => himp _ _ (hQ r H' m' hP hSt' hm' hr)⟩

end

private theorem level_le_bool_branch_wp {Γ : Env} {M : Nat} {rt : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {r : BitVec 32} {b : Bool} {lout : LkLevel}
    {onT onF : Expr Val Cont [i64]}
    (hSt : LkAlgHeapInvLe M H R) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hr : r = (if b then 1#32 else 0#32) ∨ r = 2#32)
    (hQ : ∀ res H' m', LkHeapPin H H' →
      LkAlgHeapInvLe M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res lout ∧ lout.DepthBounded) → Q (res, ()) m')
    (hT : b = true → wp Γ Q X onT m) (hF : b = false → wp Γ Q X onF m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (.var r, .imm 2, ())) fun c1 =>
       .jnz (.var c1.1) (.ret (.imm 0, ()))
         (.let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var r, .imm 0, ())) fun c2 =>
          .jnz (.var c2.1) onT onF)) m := by
  rcases hr with rfl | rfl
  · cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun h => absurd h (by decide), fun _ =>
        FC.Head.head_wp_cmp_ne rfl rfl ⟨fun h => absurd h (by decide), fun _ => hF hb⟩⟩
    · simp only [↓reduceIte]
      exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun h => absurd h (by decide), fun _ =>
        FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => hT hb, fun h => absurd h (by decide)⟩⟩
  · exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ =>
      FC.Head.head_wp_ret rfl (hQ 0#64 H m (lkHeapPin_refl H)
        (by rw [ite_eq_left rfl]; exact hSt) hm fun h => absurd rfl h),
      fun h => absurd h (by decide)⟩

private theorem level_le_inc_ret_wp {Γ : Env} {M : Nat} {rt p : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {l1 l2 : LkLevel}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hSt : LkAlgHeapInvLe M H R)
    (hp : LiveLevelIn H p l1) (hdb : l1.DepthBounded) (heq : l2 = l1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ res H' m', LkHeapPin H H' →
      LkAlgHeapInvLe M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res l2 ∧ l2.DepthBounded) → Q (res, ()) m') :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ())
      fun _ => .ret (.var p, ())) m := by
  subst heq
  have hpNe : p ≠ 0#64 := by
    cases l2 with
    | zero => dsimp only [LiveLevelIn, LkLevel.Realizes] at hp; rw [hp]; decide
    | succ _ | param _ | mvar _ => rcases hp with ⟨_, ⟨h0, _⟩, _⟩; exact h0
    | max _ _ | imax _ _ => rcases hp with ⟨_, _, ⟨h0, _⟩, _⟩; exact h0
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgLe_inc hSt (liveLevelIn_liveObjAt hp) hm fun m1 hle hSt1 hm1 =>
    FC.Head.head_wp_ret rfl (hQ p _ m1 (lkHeapPin_incAtN p (lkHeapPin_refl H))
      (by rw [ite_eq_right hpNe]; exact hSt1) hm1 fun _ => ⟨liveLevelIn_mono hle hp, hdb⟩)

private theorem level_le_inc2_bin_wp {Γ : Env} {M : Nat} {rt u v : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {lu lv lout : LkLevel} (isIMax : Bool)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMk : Γ.Has (if isIMax then "lk_level_mk_imax_raw" else "lk_level_mk_max_raw")
      (lkLevelMkBinExtSpec (if isIMax then 3 else 2) (if isIMax then 2267#64 else 2251#64)))
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H R) (hSt : LkAlgHeapInvLe M H R)
    (hu : LiveLevelIn H u lu) (hv : LiveLevelIn H v lv)
    (hdbU : lu.DepthBounded) (hdbV : lv.DepthBounded)
    (heq : lout = if isIMax then .imax lu lv else .max lu lv)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ res H' m', LkHeapPin H H' →
      LkAlgHeapInvLe M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res lout ∧ lout.DepthBounded) → Q (res, ()) m') :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var u, ()) fun _ =>
      .call "lk_inc" (as := [i64]) (bs := []) (.var v, ()) fun _ =>
      .call (if isIMax then "lk_level_mk_imax_raw" else "lk_level_mk_max_raw")
        (as := [i64, i64, i64]) (bs := [i64]) (.var rt, .var u, .var v, ()) fun r =>
        .ret (.var r.1, ())) m := by
  subst heq
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgLe_inc hSt (liveLevelIn_liveObjAt hu) hm fun m1 hle1 hSt1 hm1 => ?_
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgLe_inc hSt1 (liveLevelIn_liveObjAt (liveLevelIn_mono hle1 hv)) hm1
    fun m2 hle2 hSt2 hm2 => ?_
  have h12 := hle1.trans hle2
  have hPin2 : LkHeapPin H ((H.incAtN u 1).incAtN v 1) :=
    lkHeapPin_incAtN v (lkHeapPin_incAtN u (lkHeapPin_refl H))
  apply wp_call_of_spec; apply hMk; dsimp only [vals, Arg.val]
  refine lkAlgLe_level_mk_bin_raw isIMax hFr hPinBase hPin2 (fun _ => Nat.le_refl _) hSt2
    (liveLevelIn_mono h12 hu) (liveLevelIn_mono h12 hv) hdbU hdbV hm2
    fun r H3 m3 hPin3 _ _ hSt3 hm3 hr => ?_
  exact FC.Head.head_wp_ret rfl (hQ r H3 m3 hPin3 hSt3 hm3 fun hr0 =>
    let ⟨_, hrl, hdb⟩ := hr hr0; ⟨hrl, hdb⟩)

public section

/-- Compiled C0 WP for `lk_level_mk_max.body` over `LkAlgHeapInvLe` + `LkLevelNatsBound`! -/
theorem lk_level_mk_max_le_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hSub : Γ.Has "lk_level_subsumes" lkLevelSubsumesSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" (lkLevelMkBinExtSpec 2 2251#64)) :
    ∀ xs m Q X, lkLevelMkMaxLeSpec xs m Q X → Func.wp Γ lk_level_mk_max.body xs m Q X := by
  dsimp [lk_level_mk_max]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨M, H, R0, ext, F, lu, lv, hFr, hSt0, hu, hv, hdbU, hdbV, hbU, hbV, hm0, hQ0'⟩
  obtain ⟨R, hR0Le, hPinBase, hSt, _⟩ := lkPinBase_of_algLe hSt0
  have hQ0 : ∀ res H' m', LkHeapPin H H' →
      LkAlgHeapInvLe M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res (LkLevel.mkMax lu lv) ∧
        (LkLevel.mkMax lu lv).DepthBounded) → Q (res, ()) m' :=
    fun res H' m' hPin hSt' hm' hRes =>
      hQ0' res H' m' hPin (lkAlgLe_weaken_R (fun q => by
        by_cases hr : res = 0#64 <;> simp [hr, rcAdd1, hR0Le q]) hSt') hm' hRes
  unfold Func.wp lk_level_mk_max_body
  have hfu := liveLevel_depthBounded_offset_lt_lm hdbU
  have hfv := liveLevel_depthBounded_offset_lt_lm hdbV
  apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
  refine lkTwoZoneExt_level_eq_le hSt.1 hSt.2.2.2.2.1 hm0 hu hv hbU hbV fun r0 m1 hm1 heq => ?_
  refine level_le_bool_branch_wp hSt hm1 heq hQ0
      (fun h1 => level_le_inc_ret_wp hInc hSt hu hdbU (by unfold LkLevel.mkMax; simp [h1]) hm1 hQ0)
      fun h1 => ?_
  by_cases huZ : u = 1#64
  · have hluZ := (liveLevel_zero_iff_lm hu).1.mp huZ; subst huZ
    exact FC.Head.head_wp_cmp_eq rfl rfl
      ⟨fun _ => level_le_inc_ret_wp hInc hSt hv hdbV (by unfold LkLevel.mkMax; simp [hluZ]) hm1 hQ0,
       fun h => absurd h (by decide)⟩
  · have hluNZ : (lu == .zero) = false :=
      beq_false_of_ne fun h => huZ ((liveLevel_zero_iff_lm hu).1.mpr h)
    have hbfU : (u == 1#64) = false := beq_false_of_ne huZ
    refine FC.Head.head_wp_cmp_eq rfl rfl
      ⟨fun h => absurd (h.symm.trans hbfU) (by decide), fun _ => ?_⟩
    by_cases hvZ : v = 1#64
    · have hlvZ := (liveLevel_zero_iff_lm hv).1.mp hvZ; subst hvZ
      exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun _ => level_le_inc_ret_wp hInc hSt hu hdbU
            (by unfold LkLevel.mkMax; simp [hluNZ, hlvZ]) hm1 hQ0,
         fun h => absurd h (by decide)⟩
    · have hlvNZ : (lv == .zero) = false :=
        beq_false_of_ne fun h => hvZ ((liveLevel_zero_iff_lm hv).1.mpr h)
      have hbfV : (v == 1#64) = false := beq_false_of_ne hvZ
      refine FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun h => absurd (h.symm.trans hbfV) (by decide), fun _ => ?_⟩
      apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_level_subsumes_le hSt.1 hSt.2.2.2.2.1 hm1 hu hv hbU hbV hfu hfv
        fun r1 m2 hm2 hs1r => ?_
      refine level_le_bool_branch_wp hSt hm2 hs1r hQ0
          (fun hs1 => level_le_inc_ret_wp hInc hSt hu hdbU
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1]) hm2 hQ0) fun hs1 => ?_
      apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_level_subsumes_le hSt.1 hSt.2.2.2.2.1 hm2 hv hu hbV hbU hfv hfu
        fun r2 m3 hm3 hs2r => ?_
      refine level_le_bool_branch_wp hSt hm3 hs2r hQ0
          (fun hs2 => level_le_inc_ret_wp hInc hSt hv hdbV
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2]) hm3 hQ0) fun hs2 => ?_
      have hinv3 := lkTwoZoneExt_to_liveHeapInv hm3 hSt.2.2.2.2.2.1
      apply wp_call_of_spec; apply hGLOff; dsimp only [vals, Arg.val, lkLevelGetLevelOffsetLiveSpec]
      refine ⟨rt, H, lu, hinv3, hu, fun bu hbu => ?_⟩
      apply wp_call_of_spec; apply hGLOff; dsimp only [vals, Arg.val, lkLevelGetLevelOffsetLiveSpec]
      refine ⟨rt, H, lv, hinv3, hv, fun bv hbv => ?_⟩
      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_level_eq_le hSt.1 hSt.2.2.2.2.1 hm3 hbu hbv
        (lkLevelNatsBound_getLevelOffset hbU) (lkLevelNatsBound_getLevelOffset hbV)
        fun r3 m4 hm4 hbeq => ?_
      refine level_le_bool_branch_wp hSt hm4 hbeq hQ0 (fun hb => ?_) fun hb =>
          level_le_inc2_bin_wp false hInc hMkMax hFr hPinBase hSt hu hv hdbU hdbV
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb]) hm4 hQ0
      obtain ⟨addrs4, F4, _, hdom4, hwfO4, hObjs4⟩ := lkTwoZoneExt_objs_mem hm4
      apply wp_call_of_spec; apply hGOff; dsimp only [vals, Arg.val, lkLevelGetOffsetSpec]
      refine ⟨LiveNatIn H, lu, hfu, lkHeapObjsMem_to_levelMemAt hdom4 hwfO4 hObjs4 hu, ?_⟩
      apply wp_call_of_spec; apply hGOff; dsimp only [vals, Arg.val, lkLevelGetOffsetSpec]
      refine ⟨LiveNatIn H, lv, hfv, lkHeapObjsMem_to_levelMemAt hdom4 hwfO4 hObjs4 hv, ?_⟩
      by_cases hge : lv.getOffset ≤ lu.getOffset
      · have hule : (BitVec.ofNat 64 lv.getOffset).ule (BitVec.ofNat 64 lu.getOffset) = true := by
          unfold BitVec.ule; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hfu, Nat.mod_eq_of_lt hfv]; exact decide_eq_true hge
        exact FC.Head.head_wp_cmp_uge rfl rfl
          ⟨fun _ => level_le_inc_ret_wp hInc hSt hu hdbU
              (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb, hge]) hm4 hQ0,
           fun h => absurd (hule.symm.trans h) (by decide)⟩
      · have hule : (BitVec.ofNat 64 lv.getOffset).ule (BitVec.ofNat 64 lu.getOffset) = false := by
          unfold BitVec.ule; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hfu, Nat.mod_eq_of_lt hfv]; exact decide_eq_false hge
        exact FC.Head.head_wp_cmp_uge rfl rfl
          ⟨fun h => absurd (h.symm.trans hule) (by decide),
           fun _ => level_le_inc_ret_wp hInc hSt hv hdbV
              (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb, hge]) hm4 hQ0⟩

/-- Compiled C0 WP for `lk_level_mk_imax.body` over `LkAlgHeapInvLe` + `LkLevelNatsBound`! -/
theorem lk_level_mk_imax_le_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hIsOne : Γ.Has "lk_level_is_one" lkLevelIsOneSpec)
    (hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxLeSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax_raw" (lkLevelMkBinExtSpec 3 2267#64)) :
    ∀ xs m Q X, lkLevelMkIMaxLeSpec xs m Q X → Func.wp Γ lk_level_mk_imax.body xs m Q X := by
  dsimp [lk_level_mk_imax]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨M, H, R0, ext, F, lu, lv, hFr, hSt0, hu, hv, hdbU, hdbV, hbU, hbV, hm0, hQ0'⟩
  obtain ⟨R, hR0Le, hPinBase, hSt, _⟩ := lkPinBase_of_algLe hSt0
  have hQ0 : ∀ res H' m', LkHeapPin H H' →
      LkAlgHeapInvLe M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res (LkLevel.mkIMax lu lv) ∧
        (LkLevel.mkIMax lu lv).DepthBounded) → Q (res, ()) m' :=
    fun res H' m' hPin hSt' hm' hRes =>
      hQ0' res H' m' hPin (lkAlgLe_weaken_R (fun q => by
        by_cases hr : res = 0#64 <;> simp [hr, rcAdd1, hR0Le q]) hSt') hm' hRes
  unfold Func.wp lk_level_mk_imax_body
  obtain ⟨regs0, live0, addrs0, mR0, F0, _, hdom0, hwfO0, hLift0, hR0, hRep0⟩ :=
    lkAlgRc_split_multiHeap hm0
  apply wp_call_of_spec; apply hNZ; dsimp only [vals, Arg.val, lkLevelIsNeverZeroSpec]
  refine ⟨LiveNatIn H, lv, regs0, live0, mR0, hLift0,
    lkHeapObjsMem_to_levelMemAt hdom0 hwfO0 hR0 hv, fun res regs1 m1 _ hm1 hnz => ?_⟩
  have hm1TZ := hRep0 regs1 m1 hm1
  refine level_le_bool_branch_wp hSt hm1TZ hnz hQ0 (fun hnzv => ?_) fun hnzv => ?_
  · apply wp_call_of_spec; apply hMkMax; dsimp only [vals, Arg.val, lkLevelMkMaxLeSpec]
    exact ⟨M, H, R, ext, F, lu, lv, hFr, hSt, hu, hv, hdbU, hdbV, hbU, hbV, hm1TZ,
      (by unfold LkLevel.mkIMax; simp [hnzv] : LkLevel.mkIMax lu lv = LkLevel.mkMax lu lv) ▸ hQ0⟩
  · by_cases hvZ : v = 1#64
    · have hlvZ := (liveLevel_zero_iff_lm hv).1.mp hvZ; subst hvZ
      exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun _ => FC.Head.head_wp_ret rfl
            (((by rw [hlvZ]; unfold LkLevel.mkIMax; simp [LkLevel.isNeverZero] :
                LkLevel.mkIMax lu lv = LkLevel.zero) ▸ hQ0) 1#64 H m1 (lkHeapPin_refl H)
              (by rw [ite_eq_right (by decide)]
                  exact lkAlgLe_add_scalar (Or.inr (by decide)) hSt)
              hm1TZ fun _ => ⟨rfl, Nat.zero_le _⟩),
         fun h => absurd h (by decide)⟩
    · have hlvNZ : (lv == .zero) = false :=
        beq_false_of_ne fun h => hvZ ((liveLevel_zero_iff_lm hv).1.mpr h)
      have hbfV : (v == 1#64) = false := beq_false_of_ne hvZ
      refine FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun h => absurd (h.symm.trans hbfV) (by decide), fun _ => ?_⟩
      refine wp_join_state0 (α := Unit)
        (fun _ m' => m' = m1 ∧ (lu == .zero || lu == .succ .zero) = true)
        (fun _ _ _ ⟨hmEq, hu01⟩ => by
          subst hmEq
          exact level_le_inc_ret_wp hInc hSt hv hdbV
            (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hu01]) hm1TZ hQ0)
        fun Jret hJret => ?_
      by_cases huZ : u = 1#64
      · have hluZ := (liveLevel_zero_iff_lm hu).1.mp huZ; subst huZ
        exact FC.Head.head_wp_cmp_eq rfl rfl
          ⟨fun _ => FC.Head.head_wp_jump rfl rfl (hJret () m1 ⟨rfl, by simp [hluZ]⟩),
           fun h => absurd h (by decide)⟩
      · have hluNZ : (lu == .zero) = false :=
          beq_false_of_ne fun h => huZ ((liveLevel_zero_iff_lm hu).1.mpr h)
        have hbfU : (u == 1#64) = false := beq_false_of_ne huZ
        refine FC.Head.head_wp_cmp_eq rfl rfl
          ⟨fun h => absurd (h.symm.trans hbfU) (by decide), fun _ => ?_⟩
        obtain ⟨addrs1, F1, _, hdom1, hwfO1, hObjs1⟩ := lkTwoZoneExt_objs_mem hm1TZ
        apply wp_call_of_spec; apply hIsOne; dsimp only [vals, Arg.val, lkLevelIsOneSpec]
        refine ⟨LiveNatIn H, lu, lkHeapObjsMem_to_levelMemAt hdom1 hwfO1 hObjs1 hu, ?_⟩
        cases h1u : (lu == .succ .zero) with
        | true =>
          simp only [↓reduceIte]
          exact FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun _ => FC.Head.head_wp_jump rfl rfl (hJret () m1 ⟨rfl, by simp [h1u]⟩),
             fun h => absurd h (by decide)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_level_eq_le hSt.1 hSt.2.2.2.2.1 hm1TZ hu hv hbU hbV
            fun res m2 hm2 heq => ?_
          exact level_le_bool_branch_wp hSt hm2 heq hQ0
            (fun h1 => level_le_inc_ret_wp hInc hSt hu hdbU
              (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hluNZ, h1u, h1]) hm2 hQ0)
            fun h1 => level_le_inc2_bin_wp true hInc hMkIMax hFr hPinBase hSt hu hv hdbU hdbV
              (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hluNZ, h1u, h1]) hm2 hQ0

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkLevelMkMaxLeSpec
#assert_std3 lkLevelMkIMaxLeSpec
#assert_std3 lkLevelMkMaxLeSpec_xfree
#assert_std3 lkLevelMkIMaxLeSpec_xfree
#assert_std3 lkLevelMkMaxLeSpec_mono
#assert_std3 lkLevelMkIMaxLeSpec_mono
#assert_std3 lk_level_mk_max_le_wp
#assert_std3 lk_level_mk_imax_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
