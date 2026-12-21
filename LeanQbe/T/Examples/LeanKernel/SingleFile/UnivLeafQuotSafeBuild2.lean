/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety WPs for Quot Type & `ConstantInfo` Builders (`SingleFile/UnivLeafQuotSafeBuild2`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard
discharging total memory safety (`LkReachStep` + `LkOptExprQuot` / `LiveCInfoIn`) for the
remaining `8` `lkQuotBuild_fns` directly inside `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0`
`Env.override`):
- `lk_quot_mk_expected_eq_type`, `lk_quot_mk_expected_eq_refl_type`,
- `lk_quot_mk_type`, `lk_quot_mk_mk_type`,
- `lk_quot_mk_lift_sanity`, `lk_quot_mk_lift_type`, `lk_quot_mk_ind_type`,
- `lk_quot_mk_cinfo`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Quot Env.Spec
open Kernel FullWpCanon FullWpEmbed FullWpL1Env FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeEnvBase UnivAddDeclLeafTotalSafeBase
open UnivLeafQuotSafeBase UnivLeafQuotSafeCtors UnivLeafQuotSafeDecl UnivLeafQuotSafeExpr
open UnivLeafQuotSafeEqv UnivLeafQuotSafeBuild
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafQuotSafeBuild2 leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Compact Reach-Preserving Builder Step Combinators -/

private def bagOfList : List (BitVec 64) → Bag
  | [] => bagEmpty
  | p :: ps => bagAdd (bagSingle p) (bagOfList ps)

private theorem bagOfList_pos {p : BitVec 64} {ps : List (BitVec 64)} (h : p ∈ ps) :
    0 < bagOfList ps p := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    simp only [bagOfList, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact bagAdd_pos_left (bagSingle_pos p)
    · exact bagAdd_pos_right (ih h)

private theorem lkOptExpr_mono_in {Lv : LkLevel → Prop} {st st' : DecodeSt} {r : Bag}
    {p : BitVec 64} (hp : LkOptExprQuotP Lv st p) (hpos : 0 < r p) (hs : LkReachStep st st' r) :
    LkOptExprQuotP Lv st' p := by
  rcases hp with rfl | ⟨e, hd, hsh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨e, hs.1.1 p (.expr e) hpos hd, hsh⟩

/-- Uniform stack-based reach-step accumulator: `ps` tracks live optional exprs with shape `Lv`. -/
private abbrev QInv (Lv : LkLevel → Prop) (rt : BitVec 64) (st0 st : DecodeSt)
    (ps : List (BitVec 64)) (ex rest : Bag) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  LkReachStep st0 st rest ∧
  (∀ p ∈ ps, LkOptExprQuotP Lv st p) ∧
  (lkDecodeModel.inv rt st (bagAdd (bagOfList ps) (bagAdd ex rest)) ⋆ R) m

private theorem qinv_pop_push {Lv : LkLevel → Prop} {rt res : BitVec 64} {st0 st st' : DecodeSt}
    {ps : List (BitVec 64)} {ex ex' rest : Bag} {R : Mem 64 → Prop} {m' : Mem 64}
    (h0 : LkReachStep st0 st rest) (hall : ∀ p ∈ ps, LkOptExprQuotP Lv st p)
    (hs : LkReachStep st st' (bagAdd (bagOfList ps) (bagAdd ex rest)))
    (hopt : LkOptExprQuotP Lv st' res)
    (hm' : (lkDecodeModel.inv rt st' (bagAdd (bagSingle res)
      (bagAdd ex' (bagAdd (bagOfList ps) (bagAdd ex rest)))) ⋆ R) m') :
    QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' :=
  ⟨h0.trans (hs.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)),
   fun p hp => by
     simp only [List.mem_cons] at hp
     rcases hp with rfl | hp
     · exact hopt
     · exact lkOptExpr_mono_in (hall p hp) (bagAdd_pos_left (bagOfList_pos hp)) hs,
   by rwa [show bagAdd (bagOfList (res :: ps)) (bagAdd (bagAdd ex' ex) rest) =
     bagAdd (bagSingle res) (bagAdd ex' (bagAdd (bagOfList ps) (bagAdd ex rest))) by
       funext q; simp only [bagOfList, bagAdd]; omega]⟩

private theorem qinv_swap2 {Lv : LkLevel → Prop} {rt a b : BitVec 64} {st0 st : DecodeSt}
    {ps : List (BitVec 64)} {ex rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : QInv Lv rt st0 st (a :: b :: ps) ex rest R m) :
    QInv Lv rt st0 st (b :: a :: ps) ex rest R m :=
  ⟨hi.1, fun p hp => hi.2.1 p (by
    simp only [List.mem_cons] at hp ⊢
    rcases hp with rfl | rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)),
   by have hm := hi.2.2
      rwa [show bagAdd (bagOfList (a :: b :: ps)) (bagAdd ex rest) =
        bagAdd (bagOfList (b :: a :: ps)) (bagAdd ex rest) by
          funext q; simp only [bagOfList, bagAdd]; omega] at hm⟩

private theorem qinv_rot4 {Lv : LkLevel → Prop} {rt a c b f : BitVec 64} {st0 st : DecodeSt}
    {ps : List (BitVec 64)} {ex rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : QInv Lv rt st0 st (a :: c :: b :: f :: ps) ex rest R m) :
    QInv Lv rt st0 st (c :: b :: a :: f :: ps) ex rest R m :=
  ⟨hi.1, fun p hp => hi.2.1 p (by
    simp only [List.mem_cons] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))),
   by have hm := hi.2.2
      rwa [show bagAdd (bagOfList (a :: c :: b :: f :: ps)) (bagAdd ex rest) =
        bagAdd (bagOfList (c :: b :: a :: f :: ps)) (bagAdd ex rest) by
          funext q; simp only [bagOfList, bagAdd]; omega] at hm⟩

private theorem qstep_bvar {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Lv : LkLevel → Prop}
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hBVar : Γ.Has "lk_expr_mk_bvar"
      (lkCtor1ReachSpec (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n))))
    {rt : BitVec 64} {n : Nat} {st0 st : DecodeSt} {ps : List (BitVec 64)} {ex rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hsm : n ≤ lkMaxSmallNat)
    (hi : QInv Lv rt st0 st ps ex rest R m) {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "lk_box" (Arg.imm n, ()) fun pb =>
      .call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_bvar"
        (Arg.var rt, Arg.var pb.fst, ()) k) m :=
  lkBVar_opt_step hBox hBVar hsm hi.2.2 fun res st' ex' m' hs hopt hm' =>
    hk res st' ex' m' (qinv_pop_push hi.1 hi.2.1 hs hopt hm')

private theorem qstep_sort0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Lv : LkLevel → Prop}
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))))
    (hLv0 : Lv .zero) {rt : BitVec 64} {st0 st : DecodeSt} {ps : List (BitVec 64)} {ex rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : QInv Lv rt st0 st ps ex rest R m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort"
      (Arg.var rt, Arg.imm 1, ()) k) m :=
  lkSort0_opt_step hSort hLv0 hi.2.2 fun res st' ex' m' hs hopt hm' =>
    hk res st' ex' m' (qinv_pop_push hi.1 hi.2.1 hs hopt hm')

private theorem qstep_inc_sort {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Lv : LkLevel → Prop}
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))))
    {rt lvl : BitVec 64} {vLvl : LkLevel} {st0 st : DecodeSt} {ps : List (BitVec 64)}
    {ex rest : Bag} {R : Mem 64 → Prop} {m : Mem 64} (hLv : Lv vLvl) (hpos : 0 < rest lvl)
    (hden : lkDecodeModel.den st0 lvl (.level vLvl)) (hi : QInv Lv rt st0 st ps ex rest R m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "lk_inc" (Arg.var lvl, ()) fun _ =>
      .call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort"
        (Arg.var rt, Arg.var lvl, ()) k) m := by
  have hdCur : lkDecodeModel.den st lvl (.level vLvl) := hi.1.1.1 lvl (.level vLvl) hpos hden
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdCur.2) hi.2.2 fun st1 m1 hs1 hle1 hm1 => ?_
  have hd1 := lkDecodeDenNz_mono hle1 hdCur
  refine lkSort_opt_step hSort hLv hd1 hm1 fun res st2 ex2 m2 hs2 hopt hm2 => ?_
  exact hk res st2 ex2 m2 (qinv_pop_push hi.1 hi.2.1 (hs1.trans hs2) hopt hm2)

private theorem qstep_sort_rest {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Lv : LkLevel → Prop}
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))))
    {rt u : BitVec 64} {vLvl : LkLevel} {st0 st1 st : DecodeSt}
    {ps : List (BitVec 64)} {ex rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hLv : Lv vLvl) (hs01 : LkReachStep st0 st1 rest)
    (hden : lkDecodeModel.den st1 u (.level vLvl))
    (hi : QInv Lv rt st1 st ps ex (bagAdd (bagSingle u) rest) R m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort"
      (Arg.var rt, Arg.var u, ()) k) m := by
  have hdCur : lkDecodeModel.den st u (.level vLvl) :=
    hi.1.1.1 u _ (bagAdd_pos_left (bagSingle_pos u)) hden
  have hm' : (lkDecodeModel.inv rt st
      (bagAdd (bagSingle u) (bagAdd (bagOfList ps) (bagAdd ex rest))) ⋆ R) m := by
    have hm := hi.2.2
    rwa [show bagAdd (bagOfList ps) (bagAdd ex (bagAdd (bagSingle u) rest)) =
      bagAdd (bagSingle u) (bagAdd (bagOfList ps) (bagAdd ex rest)) by
        funext q; simp only [bagAdd]; omega] at hm
  exact lkSort_opt_step hSort hLv hdCur hm' fun res st' ex' m' hs hopt hm'' =>
    hk res st' ex' m' (qinv_pop_push (hs01.trans (hi.1.mono fun _ h => bagAdd_pos_right h))
      hi.2.1 hs hopt hm'')

private theorem qstep_const1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Lv : LkLevel → Prop}
    (hC1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1ReachSpec)
    {rt nm lvl : BitVec 64} {vNm : LkName} {vLvl : LkLevel} {st0 st : DecodeSt}
    {ps : List (BitVec 64)} {ex rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hLv : Lv vLvl) (hpN : 0 < rest nm) (hpL : 0 < rest lvl)
    (hdN : lkDecodeModel.den st0 nm (.name vNm)) (hdL : lkDecodeModel.den st0 lvl (.level vLvl))
    (hi : QInv Lv rt st0 st ps ex rest R m) {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_quot_mk_const1"
      (Arg.var rt, Arg.var nm, Arg.var lvl, ()) k) m := by
  apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, lkQuotMkConst1ReachSpec]
  exact ⟨Lv, st, bagAdd (bagOfList ps) (bagAdd ex rest), vNm, vLvl, R, hLv,
    bagAdd_pos_right (bagAdd_pos_right hpN), bagAdd_pos_right (bagAdd_pos_right hpL),
    hi.1.1.1 nm _ hpN hdN, hi.1.1.1 lvl _ hpL hdL, hi.2.2,
    fun res st' ex' m' hs hopt hm' => hk res st' ex' m' (qinv_pop_push hi.1 hi.2.1 hs hopt hm')⟩

private theorem qstep_relTy {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Lv : LkLevel → Prop}
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTyReachSpec)
    (hLv0 : Lv .zero) {rt : BitVec 64} {st0 st : DecodeSt} {ps : List (BitVec 64)} {ex rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : QInv Lv rt st0 st ps ex rest R m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "lk_quot_mk_rel_ty" (Arg.var rt, ()) k) m := by
  apply wp_call_of_spec; apply hRel; dsimp only [vals, Arg.val, lkQuotMkRelTyReachSpec]
  exact ⟨Lv, st, bagAdd (bagOfList ps) (bagAdd ex rest), R, hLv0, hi.2.2,
    fun res st' ex' m' hs hopt hm' => hk res st' ex' m' (qinv_pop_push hi.1 hi.2.1 hs hopt hm')⟩

private theorem qstep_liftSan {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hSan : Γ.Has "lk_quot_mk_lift_sanity" lkQuotMkLiftSanityReachSpec)
    {rt nmEq lvlV : BitVec 64} {vEq : LkName} {vV : LkLevel} {st0 st : DecodeSt}
    {ps : List (BitVec 64)} {ex rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hpE : 0 < rest nmEq) (hpV : 0 < rest lvlV)
    (hdE : lkDecodeModel.den st0 nmEq (.name vEq)) (hdV : lkDecodeModel.den st0 lvlV (.level vV))
    (hi : QInv (fun _ => True) rt st0 st ps ex rest R m) {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv (fun _ => True) rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_quot_mk_lift_sanity"
      (Arg.var rt, Arg.var nmEq, Arg.var lvlV, ()) k) m := by
  apply wp_call_of_spec; apply hSan; dsimp only [vals, Arg.val, lkQuotMkLiftSanityReachSpec,
    lkQuotMkMkTypeReachSpec]
  exact ⟨st, bagAdd (bagOfList ps) (bagAdd ex rest), vEq, vV, R,
    bagAdd_pos_right (bagAdd_pos_right hpE), bagAdd_pos_right (bagAdd_pos_right hpV),
    hi.1.1.1 nmEq _ hpE hdE, hi.1.1.1 lvlV _ hpV hdV, hi.2.2,
    fun res st' ex' m' hs hopt hm' => hk res st' ex' m' (qinv_pop_push hi.1 hi.2.1 hs hopt hm')⟩

private theorem qstep_app {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Lv : LkLevel → Prop}
    (hApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppReachSpec)
    {rt f a : BitVec 64} {st0 st : DecodeSt} {ps : List (BitVec 64)} {ex rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : QInv Lv rt st0 st (a :: f :: ps) ex rest R m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_quot_mk_app"
      (Arg.var rt, Arg.var f, Arg.var a, ()) k) m := by
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, lkQuotMkAppReachSpec]
  refine ⟨Lv, st, bagAdd (bagOfList ps) (bagAdd ex rest), R,
    hi.2.1 f (by simp), hi.2.1 a (by simp),
    by have hm := hi.2.2
       rwa [show bagAdd (bagOfList (a :: f :: ps)) (bagAdd ex rest) =
         bagAdd (bagSingle f) (bagAdd (bagSingle a) (bagAdd (bagOfList ps) (bagAdd ex rest))) by
           funext q; simp only [bagOfList, bagAdd]; omega] at hm,
    fun res st' ex' m' hs hopt hm' => hk res st' ex' m'
      (qinv_pop_push hi.1 (fun p hp => hi.2.1 p (by simp [hp])) hs hopt hm')⟩

private theorem qstep_app2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Lv : LkLevel → Prop}
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2ReachSpec)
    {rt f a b : BitVec 64} {st0 st : DecodeSt} {ps : List (BitVec 64)} {ex rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : QInv Lv rt st0 st (b :: a :: f :: ps) ex rest R m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "lk_quot_mk_app2"
      (Arg.var rt, Arg.var f, Arg.var a, Arg.var b, ()) k) m := by
  apply wp_call_of_spec; apply hApp2; dsimp only [vals, Arg.val, lkQuotMkApp2ReachSpec]
  refine ⟨Lv, st, bagAdd (bagOfList ps) (bagAdd ex rest), R,
    hi.2.1 f (by simp), hi.2.1 a (by simp), hi.2.1 b (by simp),
    by have hm := hi.2.2
       rwa [show bagAdd (bagOfList (b :: a :: f :: ps)) (bagAdd ex rest) =
         bagAdd (bagSingle f) (bagAdd (bagSingle a) (bagAdd (bagSingle b)
           (bagAdd (bagOfList ps) (bagAdd ex rest)))) by
             funext q; simp only [bagOfList, bagAdd]; omega] at hm,
    fun res st' ex' m' hs hopt hm' => hk res st' ex' m'
      (qinv_pop_push hi.1 (fun p hp => hi.2.1 p (by simp [hp])) hs hopt hm')⟩

private theorem qstep_app3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Lv : LkLevel → Prop}
    (hApp3 : Γ.Has "lk_quot_mk_app3" lkQuotMkApp3ReachSpec)
    {rt f a b c : BitVec 64} {st0 st : DecodeSt} {ps : List (BitVec 64)} {ex rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : QInv Lv rt st0 st (c :: b :: a :: f :: ps) ex rest R m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lk_quot_mk_app3"
      (Arg.var rt, Arg.var f, Arg.var a, Arg.var b, Arg.var c, ()) k) m := by
  apply wp_call_of_spec; apply hApp3; dsimp only [vals, Arg.val, lkQuotMkApp3ReachSpec]
  refine ⟨Lv, st, bagAdd (bagOfList ps) (bagAdd ex rest), R,
    hi.2.1 f (by simp), hi.2.1 a (by simp), hi.2.1 b (by simp), hi.2.1 c (by simp),
    by have hm := hi.2.2
       rwa [show bagAdd (bagOfList (c :: b :: a :: f :: ps)) (bagAdd ex rest) =
         bagAdd (bagSingle f) (bagAdd (bagSingle a) (bagAdd (bagSingle b)
           (bagAdd (bagSingle c) (bagAdd (bagOfList ps) (bagAdd ex rest))))) by
             funext q; simp only [bagOfList, bagAdd]; omega] at hm,
    fun res st' ex' m' hs hopt hm' => hk res st' ex' m'
      (qinv_pop_push hi.1 (fun p hp => hi.2.1 p (by simp [hp])) hs hopt hm')⟩

private theorem qstep_forall {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Lv : LkLevel → Prop}
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallReachSpec)
    {rt nmSpec dom body : BitVec 64} {bi : BitVec 32} {st0 st : DecodeSt} {ps : List (BitVec 64)}
    {ex rest : Bag} {R : Mem 64 → Prop} {m : Mem 64} (hSp : LkQuotNameSpecOk nmSpec)
    (hi : QInv Lv rt st0 st (dom :: body :: ps) ex rest R m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' ex' m', QInv Lv rt st0 st' (res :: ps) (bagAdd ex' ex) rest R m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i32]) (bs := [i64]) "lk_quot_mk_forall"
      (Arg.var rt, Arg.var nmSpec, Arg.var dom, Arg.var body, Arg.var bi, ()) k) m := by
  apply wp_call_of_spec; apply hForall; dsimp only [vals, Arg.val, lkQuotMkForallReachSpec]
  refine ⟨Lv, st, bagAdd (bagOfList ps) (bagAdd ex rest), R, hSp,
    hi.2.1 dom (by simp), hi.2.1 body (by simp),
    by have hm := hi.2.2
       rwa [show bagAdd (bagOfList (dom :: body :: ps)) (bagAdd ex rest) =
         bagAdd (bagSingle dom) (bagAdd (bagSingle body)
           (bagAdd (bagOfList ps) (bagAdd ex rest))) by
             funext q; simp only [bagOfList, bagAdd]; omega] at hm,
    fun res st' ex' m' hs hopt hm' => hk res st' ex' m'
      (qinv_pop_push hi.1 (fun p hp => hi.2.1 p (by simp [hp])) hs hopt hm')⟩

private theorem qinv_finish {Lv : LkLevel → Prop} {rt res : BitVec 64} {st0 st : DecodeSt}
    {ex rest : Bag} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hi : QInv Lv rt st0 st [res] ex rest R m)
    (hq : ∀ (r : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkReachStep st0 st' rest → LkOptExprQuotP Lv st' r →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle r) (bagAdd ex' rest)) ⋆ R) m' → Q (r, ()) m') :
    Q (res, ()) m :=
  hq res st ex m hi.1 (hi.2.1 res (by simp)) (by
    have hm := hi.2.2
    rwa [show bagAdd (bagOfList [res]) (bagAdd ex rest) =
      bagAdd (bagSingle res) (bagAdd ex rest) by
        funext q; simp only [bagOfList, bagEmpty, bagAdd]; omega] at hm)

/-! ## 2. Real-C0 Builder WPs (`9..16`) -/

theorem lk_quot_mk_expected_eq_type_reach_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hParam : Γ.Has "lk_level_mk_param"
      (lkCtor1ReachSpec (fun a b => ∃ nm, a = .name nm ∧ b = .level (.param nm))))
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))))
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTyReachSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallReachSpec) :
    ∀ xs m Q X, lkQuotMkExpEqReachSpec xs m Q X →
      Func.wp Γ lk_quot_mk_expected_eq_type.body xs m Q X := by
  dsimp [lk_quot_mk_expected_eq_type]
  rintro ⟨rt, uName, ⟨⟩⟩ m Q X ⟨st, rest, vU, R, hU, hm, hq⟩
  unfold Func.wp lk_quot_mk_expected_eq_type_body
  have hdU := liveName_den_of_pos hU
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdU.2) hm fun st1 m1 hs1 hle1 hm1 => ?_
  apply wp_call_of_spec; apply hParam; dsimp only [vals, Arg.val, lkCtor1ReachSpec]
  refine ⟨st1, rest, .name vU, .level (.param vU), R, ⟨vU, rfl, rfl⟩, lkDecodeDenNz_mono hle1 hdU,
    hm1,
    fun st2 ex2 m2 hpr2 hle2 hm2 => by
      have hres := hq 0#64 st2 ex2 m2 (hs1.trans ⟨hpr2, hle2⟩) (Or.inl rfl)
        (lkDecodeInv_add_scalar (Or.inl rfl) hm2)
      clear hq; sym => fsteps,
    fun u st2 m2 huNe hpr2 hle2 hdenU hm2 => ?_⟩
  have hs2 : LkReachStep st st2 rest :=
    hs1.trans ⟨hpr2, fun p eo _ ho => hle2 p eo trivial ho⟩
  sym => fsteps_nogrp; ftactic =>
    refine lkSort_opt_step (Lv := LkLevelNoMax) hSort (show LkLevelNoMax (.param vU) from trivial)
      hdenU hm2 fun sortU st3 ex3 m3 hs3 hsu hm3 => ?_
    have hi3 : QInv LkLevelNoMax rt st st3 [sortU] ex3 rest R m3 :=
      ⟨hs2.trans hs3, fun p hp => by simp only [List.mem_singleton] at hp; exact hp ▸ hsu,
       by rwa [show bagAdd (bagOfList [sortU]) (bagAdd ex3 rest) =
         bagAdd (bagSingle sortU) (bagAdd ex3 rest) by
           funext q; simp only [bagOfList, bagEmpty, bagAdd]; omega]⟩
    refine qstep_relTy hRel trivial hi3 fun rel st4 ex4 m4 hi4 => ?_
    refine qstep_forall hForall ⟨by decide, by decide⟩ (qinv_swap2 hi4)
      fun res st5 ex5 m5 hi5 => qinv_finish hi5 hq

theorem lk_quot_mk_expected_eq_refl_type_reach_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hParam : Γ.Has "lk_level_mk_param"
      (lkCtor1ReachSpec (fun a b => ∃ nm, a = .name nm ∧ b = .level (.param nm))))
    (hC1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1ReachSpec)
    (hBVar : Γ.Has "lk_expr_mk_bvar"
      (lkCtor1ReachSpec (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n))))
    (hApp3 : Γ.Has "lk_quot_mk_app3" lkQuotMkApp3ReachSpec)
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))))
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallReachSpec) :
    ∀ xs m Q X, lkQuotMkExpEqReflReachSpec xs m Q X →
      Func.wp Γ lk_quot_mk_expected_eq_refl_type.body xs m Q X := by
  dsimp [lk_quot_mk_expected_eq_refl_type]
  rintro ⟨rt, nmEq, uName, ⟨⟩⟩ m Q X ⟨st, rest, vEq, vU, R, hpEq, hdEq, hU, hm, hq⟩
  unfold Func.wp lk_quot_mk_expected_eq_refl_type_body
  have hdU := liveName_den_of_pos hU
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdU.2) hm fun st1 m1 hs1 hle1 hm1 => ?_
  apply wp_call_of_spec; apply hParam; dsimp only [vals, Arg.val, lkCtor1ReachSpec]
  refine ⟨st1, rest, .name vU, .level (.param vU), R, ⟨vU, rfl, rfl⟩, lkDecodeDenNz_mono hle1 hdU,
    hm1,
    fun st2 ex2 m2 hpr2 hle2 hm2 => by
      have hres := hq 0#64 st2 ex2 m2 (hs1.trans ⟨hpr2, hle2⟩) (Or.inl rfl)
        (lkDecodeInv_add_scalar (Or.inl rfl) hm2)
      clear hq; sym => fsteps,
    fun u st2 m2 huNe hpr2 hle2 hdenU hm2 => ?_⟩
  have hs2 : LkReachStep st st2 rest :=
    hs1.trans ⟨hpr2, fun p eo _ ho => hle2 p eo trivial ho⟩
  have hdEq2 : lkDecodeModel.den st2 nmEq (.name vEq) := hs2.1.1 nmEq _ hpEq hdEq
  let restU := bagAdd (bagSingle u) rest
  have hi2 : QInv LkLevelNoMax rt st2 st2 [] bagEmpty restU R m2 :=
    ⟨LkReachStep.refl _ _, (fun _ hp => nomatch hp),
     by simpa only [bagOfList, bagAdd_empty_left] using hm2⟩
  sym => fsteps_nogrp; ftactic =>
    refine qstep_const1 hC1 (show LkLevelNoMax (.param vU) from trivial) (bagAdd_pos_right hpEq)
      (bagAdd_pos_left (bagSingle_pos u)) hdEq2 hdenU hi2 fun eqU st3 ex3 m3 hi3 => ?_
    refine qstep_bvar hBox hBVar (n := 1) (by decide) hi3 fun b1 st4 ex4 m4 hi4 => ?_
    refine qstep_bvar hBox hBVar (n := 0) (by decide) hi4 fun b0a st5 ex5 m5 hi5 => ?_
    refine qstep_bvar hBox hBVar (n := 0) (by decide) hi5 fun b0b st6 ex6 m6 hi6 => ?_
    refine qstep_app3 hApp3 hi6 fun body st7 ex7 m7 hi7 => ?_
    refine qstep_bvar hBox hBVar (n := 0) (by decide) hi7 fun aTy st8 ex8 m8 hi8 => ?_
    refine qstep_forall hForall ⟨by decide, by decide⟩ hi8 fun piA st9 ex9 m9 hi9 => ?_
    refine qstep_sort_rest hSort (show LkLevelNoMax (.param vU) from trivial) hs2 hdenU hi9
      fun sortU st10 ex10 m10 hi10 => ?_
    refine qstep_forall hForall ⟨by decide, by decide⟩ hi10
      fun res st11 ex11 m11 hi11 => qinv_finish hi11 hq

theorem lk_quot_mk_type_reach_wp (Γ : Env)
    (hOne : Γ.Has "lk_level_mk_one" lkLevelMkOneReachSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMax : Γ.Has "lk_level_mk_max_raw"
      (lkCtor2ReachSpec (fun a b c => ∃ u v, a = .level u ∧ b = .level v ∧ c = .level (.max u v))))
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))))
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTyReachSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallReachSpec) :
    ∀ xs m Q X, lkQuotMkTypeReachSpec xs m Q X → Func.wp Γ lk_quot_mk_type.body xs m Q X := by
  dsimp [lk_quot_mk_type]
  rintro ⟨rt, lvlU, ⟨⟩⟩ m Q X ⟨st, rest, vU, R, hpU, hdU, hm, hq⟩
  unfold Func.wp lk_quot_mk_type_body
  apply wp_call_of_spec; apply hOne; dsimp only [vals, Arg.val, lkLevelMkOneReachSpec]
  refine ⟨st, rest, R, hm,
    fun st1 ex1 m1 hpr1 hle1 hm1 => by
      have hres := hq 0#64 st1 ex1 m1 ⟨hpr1, hle1⟩ (Or.inl rfl)
        (lkDecodeInv_add_scalar (Or.inl rfl) hm1)
      clear hq; sym => fsteps,
    fun one st1 m1 honeNe hpr1 hle1 hdOne hm1 => ?_⟩
  have hs1 : LkReachStep st st1 rest := ⟨hpr1, fun p eo _ ho => hle1 p eo trivial ho⟩
  have hdU1 := lkDecodeDenNz_mono hle1 hdU
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdU1.2) hm1 fun st2 m2 hs2 hle2 hm2 => ?_
    have hdOne2 := lkDecodeDenNz_mono hle2 hdOne
    have hdU2 := lkDecodeDenNz_mono hle2 hdU1
    have hs12 : LkReachStep st st2 rest := hs1.trans (hs2.mono fun _ h => bagAdd_pos_right h)
    apply wp_call_of_spec; apply hMax; dsimp only [vals, Arg.val, lkCtor2ReachSpec]
    refine ⟨st2, rest, .level (.succ .zero), .level vU, .level (.max (.succ .zero) vU), R,
      ⟨.succ .zero, vU, rfl, rfl, rfl⟩, hdOne2, hdU2,
      by rwa [show bagAdd (bagSingle one) (bagAdd (bagSingle lvlU) rest) =
        bagAdd (bagSingle lvlU) (bagAdd (bagSingle one) rest) by
          funext q; simp only [bagAdd]; omega],
      fun st3 ex3 m3 hpr3 hle3 hm3 => by
        have hres := hq 0#64 st3 ex3 m3 (hs12.trans ⟨hpr3, hle3⟩) (Or.inl rfl)
          (lkDecodeInv_add_scalar (Or.inl rfl) hm3)
        clear hq; sym => fsteps,
      fun m1u st3 m3 hm1uNe hpr3 hle3 hdM1u hm3 => ?_⟩
    have hs3 : LkReachStep st st3 rest :=
      hs12.trans ⟨hpr3, fun p eo _ ho => hle3 p eo trivial ho⟩
    sym => fsteps_nogrp; ftactic =>
      refine lkSort_opt_step (Lv := fun _ => True) hSort trivial hdM1u hm3
        fun body st4 ex4 m4 hs4 hbody hm4 => ?_
      have hi4 : QInv (fun _ => True) rt st st4 [body] ex4 rest R m4 :=
        ⟨hs3.trans hs4, fun p hp => by simp only [List.mem_singleton] at hp; exact hp ▸ hbody,
         by rwa [show bagAdd (bagOfList [body]) (bagAdd ex4 rest) =
           bagAdd (bagSingle body) (bagAdd ex4 rest) by
             funext q; simp only [bagOfList, bagEmpty, bagAdd]; omega]⟩
      refine qstep_relTy hRel trivial hi4 fun rel st5 ex5 m5 hi5 => ?_
      refine qstep_forall hForall ⟨by decide, by decide⟩ hi5 fun piR st6 ex6 m6 hi6 => ?_
      refine qstep_inc_sort hInc hSort trivial hpU hdU hi6 fun sortU st7 ex7 m7 hi7 => ?_
      refine qstep_forall hForall ⟨by decide, by decide⟩ hi7
        fun res st8 ex8 m8 hi8 => qinv_finish hi8 hq

theorem lk_quot_mk_mk_type_reach_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hC1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1ReachSpec)
    (hBVar : Γ.Has "lk_expr_mk_bvar"
      (lkCtor1ReachSpec (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n))))
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2ReachSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallReachSpec)
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTyReachSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u)))) :
    ∀ xs m Q X, lkQuotMkMkTypeReachSpec xs m Q X → Func.wp Γ lk_quot_mk_mk_type.body xs m Q X := by
  dsimp [lk_quot_mk_mk_type]
  rintro ⟨rt, nmQ, lvlU, ⟨⟩⟩ m Q X ⟨st, rest, vQ, vU, R, hpQ, hpU, hdQ, hdU, hm, hq⟩
  unfold Func.wp lk_quot_mk_mk_type_body
  have hi0 : QInv (fun _ => True) rt st st [] bagEmpty rest R m :=
    ⟨LkReachStep.refl _ _, (fun _ hp => nomatch hp),
     by simpa only [bagOfList, bagAdd_empty_left] using hm⟩
  refine qstep_const1 hC1 trivial hpQ hpU hdQ hdU hi0 fun qU st1 ex1 m1 hi1 => ?_
  refine qstep_bvar hBox hBVar (n := 2) (by decide) hi1 fun b2 st2 ex2 m2 hi2 => ?_
  refine qstep_bvar hBox hBVar (n := 1) (by decide) hi2 fun b1 st3 ex3 m3 hi3 => ?_
  refine qstep_app2 hApp2 hi3 fun body st4 ex4 m4 hi4 => ?_
  refine qstep_bvar hBox hBVar (n := 1) (by decide) hi4 fun aTy st5 ex5 m5 hi5 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi5 fun piA st6 ex6 m6 hi6 => ?_
  refine qstep_relTy hRel trivial hi6 fun rel st7 ex7 m7 hi7 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi7 fun piR st8 ex8 m8 hi8 => ?_
  refine qstep_inc_sort hInc hSort trivial hpU hdU hi8 fun sortU st9 ex9 m9 hi9 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi9
    fun res st10 ex10 m10 hi10 => qinv_finish hi10 hq

theorem lk_quot_mk_lift_sanity_reach_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hC1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1ReachSpec)
    (hBVar : Γ.Has "lk_expr_mk_bvar"
      (lkCtor1ReachSpec (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n))))
    (hApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppReachSpec)
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2ReachSpec)
    (hApp3 : Γ.Has "lk_quot_mk_app3" lkQuotMkApp3ReachSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallReachSpec) :
    ∀ xs m Q X, lkQuotMkLiftSanityReachSpec xs m Q X →
      Func.wp Γ lk_quot_mk_lift_sanity.body xs m Q X := by
  dsimp [lk_quot_mk_lift_sanity]
  rintro ⟨rt, nmEq, lvlV, ⟨⟩⟩ m Q X ⟨st, rest, vEq, vV, R, hpE, hpV, hdE, hdV, hm, hq⟩
  unfold Func.wp lk_quot_mk_lift_sanity_body
  have hi0 : QInv (fun _ => True) rt st st [] bagEmpty rest R m :=
    ⟨LkReachStep.refl _ _, (fun _ hp => nomatch hp),
     by simpa only [bagOfList, bagAdd_empty_left] using hm⟩
  refine qstep_const1 hC1 trivial hpE hpV hdE hdV hi0 fun eqV st1 ex1 m1 hi1 => ?_
  refine qstep_bvar hBox hBVar (n := 3) (by decide) hi1 fun b3a st2 ex2 m2 hi2 => ?_
  refine qstep_bvar hBox hBVar (n := 2) (by decide) hi2 fun b2a st3 ex3 m3 hi3 => ?_
  refine qstep_app hApp hi3 fun fa st4 ex4 m4 hi4 => ?_
  refine qstep_bvar hBox hBVar (n := 3) (by decide) hi4 fun b3b st5 ex5 m5 hi5 => ?_
  refine qstep_bvar hBox hBVar (n := 1) (by decide) hi5 fun b1b st6 ex6 m6 hi6 => ?_
  refine qstep_app hApp hi6 fun fb st7 ex7 m7 hi7 => ?_
  refine qstep_bvar hBox hBVar (n := 4) (by decide) hi7 fun b4a st8 ex8 m8 hi8 => ?_
  refine qstep_app3 hApp3 (qinv_rot4 hi8) fun eqApp st9 ex9 m9 hi9 => ?_
  refine qstep_bvar hBox hBVar (n := 4) (by decide) hi9 fun b4b st10 ex10 m10 hi10 => ?_
  refine qstep_bvar hBox hBVar (n := 1) (by decide) hi10 fun b1c st11 ex11 m11 hi11 => ?_
  refine qstep_bvar hBox hBVar (n := 0) (by decide) hi11 fun b0c st12 ex12 m12 hi12 => ?_
  refine qstep_app2 hApp2 hi12 fun rAb st13 ex13 m13 hi13 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi13 fun arr st14 ex14 m14 hi14 => ?_
  refine qstep_bvar hBox hBVar (n := 4) (by decide) hi14 fun b4c st15 ex15 m15 hi15 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi15 fun piB st16 ex16 m16 hi16 => ?_
  refine qstep_bvar hBox hBVar (n := 3) (by decide) hi16 fun b3c st17 ex17 m17 hi17 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi17
    fun res st18 ex18 m18 hi18 => qinv_finish hi18 hq

theorem lk_quot_mk_lift_type_reach_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hC1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1ReachSpec)
    (hBVar : Γ.Has "lk_expr_mk_bvar"
      (lkCtor1ReachSpec (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n))))
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2ReachSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallReachSpec)
    (hSan : Γ.Has "lk_quot_mk_lift_sanity" lkQuotMkLiftSanityReachSpec)
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTyReachSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u)))) :
    ∀ xs m Q X, lkQuotMkLiftTypeReachSpec xs m Q X →
      Func.wp Γ lk_quot_mk_lift_type.body xs m Q X := by
  dsimp [lk_quot_mk_lift_type]
  rintro ⟨rt, nmEq, nmQ, lvlU, lvlV, ⟨⟩⟩ m Q X
    ⟨st, rest, vEq, vQ, vU, vV, R, hpE, hpQ, hpU, hpV, hdE, hdQ, hdU, hdV, hm, hq⟩
  unfold Func.wp lk_quot_mk_lift_type_body
  have hi0 : QInv (fun _ => True) rt st st [] bagEmpty rest R m :=
    ⟨LkReachStep.refl _ _, (fun _ hp => nomatch hp),
     by simpa only [bagOfList, bagAdd_empty_left] using hm⟩
  refine qstep_const1 hC1 trivial hpQ hpU hdQ hdU hi0 fun qU st1 ex1 m1 hi1 => ?_
  refine qstep_bvar hBox hBVar (n := 4) (by decide) hi1 fun b4 st2 ex2 m2 hi2 => ?_
  refine qstep_bvar hBox hBVar (n := 3) (by decide) hi2 fun b3a st3 ex3 m3 hi3 => ?_
  refine qstep_app2 hApp2 hi3 fun quotR5 st4 ex4 m4 hi4 => ?_
  refine qstep_bvar hBox hBVar (n := 3) (by decide) hi4 fun b3b st5 ex5 m5 hi5 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ (qinv_swap2 hi5) fun arrQ st6 ex6 m6 hi6 => ?_
  refine qstep_liftSan hSan hpE hpV hdE hdV hi6 fun san st7 ex7 m7 hi7 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi7 fun arrS st8 ex8 m8 hi8 => ?_
  refine qstep_bvar hBox hBVar (n := 2) (by decide) hi8 fun b2 st9 ex9 m9 hi9 => ?_
  refine qstep_bvar hBox hBVar (n := 1) (by decide) hi9 fun b1 st10 ex10 m10 hi10 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ (qinv_swap2 hi10)
    fun fTy st11 ex11 m11 hi11 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi11 fun piF st12 ex12 m12 hi12 => ?_
  refine qstep_inc_sort hInc hSort trivial hpV hdV hi12 fun sortV st13 ex13 m13 hi13 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi13 fun piB st14 ex14 m14 hi14 => ?_
  refine qstep_relTy hRel trivial hi14 fun rel st15 ex15 m15 hi15 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi15 fun piR st16 ex16 m16 hi16 => ?_
  refine qstep_inc_sort hInc hSort trivial hpU hdU hi16 fun sortU st17 ex17 m17 hi17 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi17
    fun res st18 ex18 m18 hi18 => qinv_finish hi18 hq

theorem lk_quot_mk_ind_type_reach_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hC1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1ReachSpec)
    (hBVar : Γ.Has "lk_expr_mk_bvar"
      (lkCtor1ReachSpec (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n))))
    (hApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppReachSpec)
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2ReachSpec)
    (hApp3 : Γ.Has "lk_quot_mk_app3" lkQuotMkApp3ReachSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallReachSpec)
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTyReachSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u)))) :
    ∀ xs m Q X, lkQuotMkIndTypeReachSpec xs m Q X →
      Func.wp Γ lk_quot_mk_ind_type.body xs m Q X := by
  dsimp [lk_quot_mk_ind_type]
  rintro ⟨rt, nmQ, nmMk, lvlU, ⟨⟩⟩ m Q X
    ⟨st, rest, vQ, vMk, vU, R, hpQ, hpMk, hpU, hdQ, hdMk, hdU, hm, hq⟩
  unfold Func.wp lk_quot_mk_ind_type_body
  have hi0 : QInv (fun _ => True) rt st st [] bagEmpty rest R m :=
    ⟨LkReachStep.refl _ _, (fun _ hp => nomatch hp),
     by simpa only [bagOfList, bagAdd_empty_left] using hm⟩
  refine qstep_bvar hBox hBVar (n := 2) (by decide) hi0 fun b2a st1 ex1 m1 hi1 => ?_
  refine qstep_bvar hBox hBVar (n := 0) (by decide) hi1 fun b0a st2 ex2 m2 hi2 => ?_
  refine qstep_app hApp hi2 fun betaQ st3 ex3 m3 hi3 => ?_
  refine qstep_const1 hC1 trivial hpQ hpU hdQ hdU hi3 fun qU4 st4 ex4 m4 hi4 => ?_
  refine qstep_bvar hBox hBVar (n := 3) (by decide) hi4 fun b3a st5 ex5 m5 hi5 => ?_
  refine qstep_bvar hBox hBVar (n := 2) (by decide) hi5 fun b2b st6 ex6 m6 hi6 => ?_
  refine qstep_app2 hApp2 hi6 fun quotR4 st7 ex7 m7 hi7 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi7 fun piQ st8 ex8 m8 hi8 => ?_
  refine qstep_const1 hC1 trivial hpMk hpU hdMk hdU hi8 fun mkU st9 ex9 m9 hi9 => ?_
  refine qstep_bvar hBox hBVar (n := 3) (by decide) hi9 fun b3b st10 ex10 m10 hi10 => ?_
  refine qstep_bvar hBox hBVar (n := 2) (by decide) hi10 fun b2c st11 ex11 m11 hi11 => ?_
  refine qstep_bvar hBox hBVar (n := 0) (by decide) hi11 fun b0b st12 ex12 m12 hi12 => ?_
  refine qstep_app3 hApp3 hi12 fun mkA st13 ex13 m13 hi13 => ?_
  refine qstep_bvar hBox hBVar (n := 1) (by decide) hi13 fun b1a st14 ex14 m14 hi14 => ?_
  refine qstep_app hApp (qinv_swap2 hi14) fun betaMk st15 ex15 m15 hi15 => ?_
  refine qstep_bvar hBox hBVar (n := 2) (by decide) hi15 fun b2d st16 ex16 m16 hi16 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi16 fun allQ st17 ex17 m17 hi17 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi17 fun piMk st18 ex18 m18 hi18 => ?_
  refine qstep_const1 hC1 trivial hpQ hpU hdQ hdU hi18 fun qU2 st19 ex19 m19 hi19 => ?_
  refine qstep_bvar hBox hBVar (n := 1) (by decide) hi19 fun b1b st20 ex20 m20 hi20 => ?_
  refine qstep_bvar hBox hBVar (n := 0) (by decide) hi20 fun b0c st21 ex21 m21 hi21 => ?_
  refine qstep_app2 hApp2 hi21 fun quotR2 st22 ex22 m22 hi22 => ?_
  refine qstep_sort0 hSort trivial hi22 fun prop st23 ex23 m23 hi23 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ (qinv_swap2 hi23)
    fun betaTy st24 ex24 m24 hi24 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi24 fun piB st25 ex25 m25 hi25 => ?_
  refine qstep_relTy hRel trivial hi25 fun rel st26 ex26 m26 hi26 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi26 fun piR st27 ex27 m27 hi27 => ?_
  refine qstep_inc_sort hInc hSort trivial hpU hdU hi27 fun sortU st28 ex28 m28 hi28 => ?_
  refine qstep_forall hForall ⟨by decide, by decide⟩ hi28
    fun res st29 ex29 m29 hi29 => qinv_finish hi29 hq

theorem lk_quot_mk_cinfo_reach_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hCval : Γ.Has "lk_cval_mk"
      (lkCtor3ReachSpec (fun a b c out =>
        ∃ nm lps ty, a = .name nm ∧ b = .nameList lps ∧ c = .expr ty ∧
          out = .cval ⟨nm, lps, ty⟩)))
    (hQval : Γ.Has "lk_quot_val_mk"
      (lkCtor1U32ReachSpec (fun a qk out =>
        ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩)))
    (hCiQ : Γ.Has "lk_cinfo_mk_quot"
      (lkCtor1ReachSpec (fun a b => ∃ qv, a = .quotVal qv ∧ b = .cinfo (.quotInfo qv)))) :
    ∀ xs m Q X, lkQuotMkCinfoReachSpec xs m Q X → Func.wp Γ lk_quot_mk_cinfo.body xs m Q X := by
  dsimp [lk_quot_mk_cinfo]
  rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q X
    ⟨st, rest, vNm, vLps, R, hpNm, hpLps, hdNm, hdLps, hty, hm, hoom, hok⟩
  unfold Func.wp lk_quot_mk_cinfo_body
  by_cases h0 : ty = 0#64
  · subst h0; have hq := hoom st (bagSingle 0#64) m (LkReachStep.refl _ _) hm
    clear hoom hok; sym => fsteps
  · rcases hty with rfl | ⟨eTy, hdTy, _⟩; · exact absurd rfl h0
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdNm.2) hm fun st1 m1 hs1 hle1 hm1 => ?_
      have hdNm1 := lkDecodeDenNz_mono hle1 hdNm
      have hdLps1 := lkDecodeDenNz_mono hle1 hdLps
      have hdTy1 := lkDecodeDenNz_mono hle1 hdTy
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdLps1.2) hm1 fun st2 m2 hs2 hle2 hm2 => ?_
      have hdNm2 := lkDecodeDenNz_mono hle2 hdNm1
      have hdLps2 := lkDecodeDenNz_mono hle2 hdLps1
      have hdTy2 := lkDecodeDenNz_mono hle2 hdTy1
      have hs12 : LkReachStep st st2 rest :=
        (hs1.mono fun _ h => bagAdd_pos_right h).trans
          (hs2.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h))
      apply wp_call_of_spec; apply hCval; dsimp only [vals, Arg.val, lkCtor3ReachSpec]
      refine ⟨st2, rest, .name vNm, .nameList vLps, .expr eTy, .cval ⟨vNm, vLps, eTy⟩, R,
        ⟨vNm, vLps, eTy, rfl, rfl, rfl, rfl⟩, hdNm2, hdLps2, hdTy2,
        by rwa [show bagAdd (bagSingle nm) (bagAdd (bagSingle lps) (bagAdd (bagSingle ty) rest)) =
          bagAdd (bagSingle lps) (bagAdd (bagSingle nm) (bagAdd (bagSingle ty) rest)) by
            funext q; simp only [bagAdd]; omega],
        fun st3 ex3 m3 hpr3 hle3 hm3 => by
          have hq := hoom st3 ex3 m3 (hs12.trans ⟨hpr3, hle3⟩) hm3
          clear hoom hok; sym => fsteps,
        fun cv st3 m3 hcvNe hpr3 hle3 hdCv hm3 => ?_⟩
      have hs3 : LkReachStep st st3 rest :=
        hs12.trans ⟨hpr3, fun p eo _ ho => hle3 p eo trivial ho⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hQval; dsimp only [vals, Arg.val, lkCtor1U32ReachSpec]
        refine ⟨st3, rest, .cval ⟨vNm, vLps, eTy⟩,
          .quotVal ⟨⟨vNm, vLps, eTy⟩, univDecQuotKindClamp kind.toNat⟩, R, ⟨_, rfl, rfl⟩,
          hdCv, hm3,
          fun st4 ex4 m4 hpr4 hle4 hm4 => by
            have hq := hoom st4 ex4 m4 (hs3.trans ⟨hpr4, hle4⟩) hm4
            clear hoom hok; sym => fsteps,
          fun qv st4 m4 hqvNe hpr4 hle4 hdQv hm4 => ?_⟩
        have hs4 : LkReachStep st st4 rest :=
          hs3.trans ⟨hpr4, fun p eo _ ho => hle4 p eo trivial ho⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hCiQ; dsimp only [vals, Arg.val, lkCtor1ReachSpec]
          exact ⟨st4, rest, .quotVal ⟨⟨vNm, vLps, eTy⟩, univDecQuotKindClamp kind.toNat⟩,
            .cinfo (.quotInfo ⟨⟨vNm, vLps, eTy⟩, univDecQuotKindClamp kind.toNat⟩), R,
            ⟨_, rfl, rfl⟩, hdQv, hm4,
            fun st5 ex5 m5 hpr5 hle5 hm5 => hoom st5 ex5 m5 (hs4.trans ⟨hpr5, hle5⟩) hm5,
            fun res st5 m5 hne5 hpr5 hle5 hd5 hm5 => hok res st5 _ m5 hne5
              (hs4.trans ⟨hpr5, fun p eo _ ho => hle5 p eo trivial ho⟩) hd5 hm5⟩

/-! ## 3. Layer-1 `sfCanonΓL1` Lifters for Builders `9..16` -/

theorem sfCanonΓL1_has_quot_mk_expected_eq_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_expected_eq_type" lkQuotMkExpEqReachSpec := by
  have hO : List.Sublist [lk_inc] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_inc") rfl
  have hL : List.Sublist [lk_level_mk_param] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_level_mk_param") rfl
  have hE : List.Sublist [lk_expr_mk_sort] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_expr_mk_sort") rfl
  have hCore : List.Sublist [lk_inc, lk_level_mk_param, lk_expr_mk_sort] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_forall, lk_quot_mk_rel_ty, lk_quot_mk_expected_eq_type]
      lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_rel_ty" ||
      f.name == "lk_quot_mk_expected_eq_type") rfl
  have hSub : List.Sublist ([lk_inc, lk_level_mk_param, lk_expr_mk_sort, lk_quot_mk_forall,
      lk_quot_mk_rel_ty] ++ [lk_quot_mk_expected_eq_type]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_level_mk_param, lk_expr_mk_sort, lk_quot_mk_forall, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_expected_eq_type) hSub (by t_kernel_rfl) lk_quot_mk_expected_eq_type_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_expected_eq_type_reach_wp _ (sfCanonΓL1_has_inc ro hnd)
        (sfCanonΓL1_has_level_mk_param_reach ro hnd) (sfCanonΓL1_has_expr_mk_sort_reach ro hnd)
        (sfCanonΓL1_has_quot_mk_rel_ty ro hnd) (sfCanonΓL1_has_quot_mk_forall ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_expected_eq_refl_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_expected_eq_refl_type"
      lkQuotMkExpEqReflReachSpec := by
  have hO : List.Sublist [lk_box, lk_inc] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_box" || f.name == "lk_inc") rfl
  have hL : List.Sublist [lk_level_mk_param] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_level_mk_param") rfl
  have hE : List.Sublist [lk_expr_mk_bvar, lk_expr_mk_sort] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_bvar" || f.name == "lk_expr_mk_sort") rfl
  have hCore : List.Sublist [lk_box, lk_inc, lk_level_mk_param, lk_expr_mk_bvar, lk_expr_mk_sort]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1,
      lk_quot_mk_expected_eq_refl_type] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_app3" || f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_const1" || f.name == "lk_quot_mk_expected_eq_refl_type") rfl
  have hSub : List.Sublist ([lk_box, lk_inc, lk_level_mk_param, lk_expr_mk_bvar, lk_expr_mk_sort,
      lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1] ++
      [lk_quot_mk_expected_eq_refl_type]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_level_mk_param, lk_expr_mk_bvar, lk_expr_mk_sort,
      lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1])
    (f := lk_quot_mk_expected_eq_refl_type) hSub (by t_kernel_rfl)
    lk_quot_mk_expected_eq_refl_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_expected_eq_refl_type_reach_wp _ (sfCanonΓL1_has_box ro hnd)
        (sfCanonΓL1_has_inc ro hnd)
        (sfCanonΓL1_has_level_mk_param_reach ro hnd) (sfCanonΓL1_has_quot_mk_const1 ro hnd)
        (sfCanonΓL1_has_expr_mk_bvar_reach ro hnd) (sfCanonΓL1_has_quot_mk_app3 ro hnd)
        (sfCanonΓL1_has_expr_mk_sort_reach ro hnd) (sfCanonΓL1_has_quot_mk_forall ro hnd)
        xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_type" lkQuotMkTypeReachSpec := by
  have hO : List.Sublist [lk_inc] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_inc") rfl
  have hL : List.Sublist [lk_level_mk_one, lk_level_mk_max_raw] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_mk_max_raw" || f.name == "lk_level_mk_one") rfl
  have hE : List.Sublist [lk_expr_mk_sort] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_expr_mk_sort") rfl
  have hCore : List.Sublist [lk_inc, lk_level_mk_one, lk_level_mk_max_raw, lk_expr_mk_sort]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_forall, lk_quot_mk_rel_ty, lk_quot_mk_type] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_rel_ty" ||
      f.name == "lk_quot_mk_type") rfl
  have hSub : List.Sublist ([lk_inc, lk_level_mk_one, lk_level_mk_max_raw, lk_expr_mk_sort,
      lk_quot_mk_forall, lk_quot_mk_rel_ty] ++ [lk_quot_mk_type]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_level_mk_one, lk_level_mk_max_raw, lk_expr_mk_sort,
      lk_quot_mk_forall, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_type) hSub (by t_kernel_rfl) lk_quot_mk_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_type_reach_wp _ (sfCanonΓL1_has_level_mk_one_reach ro hnd)
        (sfCanonΓL1_has_inc ro hnd) (sfCanonΓL1_has_level_mk_max_raw_reach ro hnd)
        (sfCanonΓL1_has_expr_mk_sort_reach ro hnd) (sfCanonΓL1_has_quot_mk_rel_ty ro hnd)
        (sfCanonΓL1_has_quot_mk_forall ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_mk_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_mk_type" lkQuotMkMkTypeReachSpec := by
  have hO : List.Sublist [lk_box, lk_inc] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_box" || f.name == "lk_inc") rfl
  have hE : List.Sublist [lk_expr_mk_bvar, lk_expr_mk_sort] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_bvar" || f.name == "lk_expr_mk_sort") rfl
  have hCore : List.Sublist [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_app2, lk_quot_mk_forall, lk_quot_mk_const1,
      lk_quot_mk_rel_ty, lk_quot_mk_mk_type] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_const1" || f.name == "lk_quot_mk_rel_ty" ||
      f.name == "lk_quot_mk_mk_type") rfl
  have hSub : List.Sublist ([lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app2,
      lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty] ++ [lk_quot_mk_mk_type])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app2,
      lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_mk_type) hSub (by t_kernel_rfl) lk_quot_mk_mk_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_mk_type_reach_wp _ (sfCanonΓL1_has_box ro hnd)
        (sfCanonΓL1_has_quot_mk_const1 ro hnd)
        (sfCanonΓL1_has_expr_mk_bvar_reach ro hnd) (sfCanonΓL1_has_quot_mk_app2 ro hnd)
        (sfCanonΓL1_has_quot_mk_forall ro hnd) (sfCanonΓL1_has_quot_mk_rel_ty ro hnd)
        (sfCanonΓL1_has_inc ro hnd) (sfCanonΓL1_has_expr_mk_sort_reach ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_lift_sanity (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_lift_sanity" lkQuotMkLiftSanityReachSpec := by
  have hO : List.Sublist [lk_box] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_box") rfl
  have hE : List.Sublist [lk_expr_mk_bvar] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_expr_mk_bvar") rfl
  have hCore : List.Sublist [lk_box, lk_expr_mk_bvar] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _)
      (List.nil_sublist _) hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3, lk_quot_mk_forall,
      lk_quot_mk_const1, lk_quot_mk_lift_sanity] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_app" || f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_app3" ||
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_const1" ||
      f.name == "lk_quot_mk_lift_sanity") rfl
  have hSub : List.Sublist ([lk_box, lk_expr_mk_bvar, lk_quot_mk_app, lk_quot_mk_app2,
      lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1] ++ [lk_quot_mk_lift_sanity])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_expr_mk_bvar, lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3,
      lk_quot_mk_forall, lk_quot_mk_const1])
    (f := lk_quot_mk_lift_sanity) hSub (by t_kernel_rfl) lk_quot_mk_lift_sanity_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_lift_sanity_reach_wp _ (sfCanonΓL1_has_box ro hnd)
        (sfCanonΓL1_has_quot_mk_const1 ro hnd)
        (sfCanonΓL1_has_expr_mk_bvar_reach ro hnd) (sfCanonΓL1_has_quot_mk_app ro hnd)
        (sfCanonΓL1_has_quot_mk_app2 ro hnd) (sfCanonΓL1_has_quot_mk_app3 ro hnd)
        (sfCanonΓL1_has_quot_mk_forall ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_lift_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_lift_type" lkQuotMkLiftTypeReachSpec := by
  have hO : List.Sublist [lk_box, lk_inc] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_box" || f.name == "lk_inc") rfl
  have hE : List.Sublist [lk_expr_mk_bvar, lk_expr_mk_sort] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_bvar" || f.name == "lk_expr_mk_sort") rfl
  have hCore : List.Sublist [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_app2, lk_quot_mk_forall, lk_quot_mk_const1,
      lk_quot_mk_rel_ty, lk_quot_mk_lift_sanity, lk_quot_mk_lift_type] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_const1" || f.name == "lk_quot_mk_rel_ty" ||
      f.name == "lk_quot_mk_lift_sanity" || f.name == "lk_quot_mk_lift_type") rfl
  have hSub : List.Sublist ([lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app2,
      lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty, lk_quot_mk_lift_sanity] ++
      [lk_quot_mk_lift_type]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app2,
      lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty, lk_quot_mk_lift_sanity])
    (f := lk_quot_mk_lift_type) hSub (by t_kernel_rfl) lk_quot_mk_lift_type_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_lift_type_reach_wp _ (sfCanonΓL1_has_box ro hnd)
        (sfCanonΓL1_has_quot_mk_const1 ro hnd)
        (sfCanonΓL1_has_expr_mk_bvar_reach ro hnd) (sfCanonΓL1_has_quot_mk_app2 ro hnd)
        (sfCanonΓL1_has_quot_mk_forall ro hnd) (sfCanonΓL1_has_quot_mk_lift_sanity ro hnd)
        (sfCanonΓL1_has_quot_mk_rel_ty ro hnd) (sfCanonΓL1_has_inc ro hnd)
        (sfCanonΓL1_has_expr_mk_sort_reach ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_ind_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_ind_type" lkQuotMkIndTypeReachSpec := by
  have hO : List.Sublist [lk_box, lk_inc] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_box" || f.name == "lk_inc") rfl
  have hE : List.Sublist [lk_expr_mk_bvar, lk_expr_mk_sort] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_bvar" || f.name == "lk_expr_mk_sort") rfl
  have hCore : List.Sublist [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3, lk_quot_mk_forall,
      lk_quot_mk_const1, lk_quot_mk_rel_ty, lk_quot_mk_ind_type] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_app" || f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_app3" ||
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_const1" ||
      f.name == "lk_quot_mk_rel_ty" || f.name == "lk_quot_mk_ind_type") rfl
  have hSub : List.Sublist ([lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app,
      lk_quot_mk_app2, lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty] ++
      [lk_quot_mk_ind_type]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app, lk_quot_mk_app2,
      lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_ind_type) hSub (by t_kernel_rfl) lk_quot_mk_ind_type_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_ind_type_reach_wp _ (sfCanonΓL1_has_box ro hnd)
        (sfCanonΓL1_has_quot_mk_const1 ro hnd)
        (sfCanonΓL1_has_expr_mk_bvar_reach ro hnd) (sfCanonΓL1_has_quot_mk_app ro hnd)
        (sfCanonΓL1_has_quot_mk_app2 ro hnd) (sfCanonΓL1_has_quot_mk_app3 ro hnd)
        (sfCanonΓL1_has_quot_mk_forall ro hnd) (sfCanonΓL1_has_quot_mk_rel_ty ro hnd)
        (sfCanonΓL1_has_inc ro hnd) (sfCanonΓL1_has_expr_mk_sort_reach ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_cinfo (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_cinfo" lkQuotMkCinfoReachSpec := by
  have hO : List.Sublist [lk_inc] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_inc") rfl
  have hCore : List.Sublist [lk_inc] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hD : List.Sublist [lk_cval_mk, lk_quot_val_mk, lk_cinfo_mk_quot] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_cval_mk" || f.name == "lk_quot_val_mk" || f.name == "lk_cinfo_mk_quot") rfl
  have hQ : List.Sublist [lk_quot_mk_cinfo] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_quot_mk_cinfo") rfl
  have hSub : List.Sublist ([lk_inc, lk_cval_mk, lk_quot_val_mk, lk_cinfo_mk_quot] ++
      [lk_quot_mk_cinfo]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hD (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_cval_mk, lk_quot_val_mk, lk_cinfo_mk_quot])
    (f := lk_quot_mk_cinfo) hSub (by t_kernel_rfl) lk_quot_mk_cinfo_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_cinfo_reach_wp _ (sfCanonΓL1_has_inc ro hnd)
        (sfCanonΓL1_has_cval_mk_reach ro hnd) (sfCanonΓL1_has_quot_val_mk_reach ro hnd)
        (sfCanonΓL1_has_cinfo_mk_quot_reach ro hnd) xs m Q _ hs)

end

#assert_std3 lk_quot_mk_expected_eq_type_reach_wp
#assert_std3 lk_quot_mk_expected_eq_refl_type_reach_wp
#assert_std3 lk_quot_mk_type_reach_wp
#assert_std3 lk_quot_mk_mk_type_reach_wp
#assert_std3 lk_quot_mk_lift_sanity_reach_wp
#assert_std3 lk_quot_mk_lift_type_reach_wp
#assert_std3 lk_quot_mk_ind_type_reach_wp
#assert_std3 lk_quot_mk_cinfo_reach_wp
#assert_std3 sfCanonΓL1_has_quot_mk_expected_eq_type
#assert_std3 sfCanonΓL1_has_quot_mk_expected_eq_refl_type
#assert_std3 sfCanonΓL1_has_quot_mk_type
#assert_std3 sfCanonΓL1_has_quot_mk_mk_type
#assert_std3 sfCanonΓL1_has_quot_mk_lift_sanity
#assert_std3 sfCanonΓL1_has_quot_mk_lift_type
#assert_std3 sfCanonΓL1_has_quot_mk_ind_type
#assert_std3 sfCanonΓL1_has_quot_mk_cinfo

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild2
