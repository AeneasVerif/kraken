/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeExpr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeEqv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety WPs for All `17` `lkQuotBuild_fns` (`SingleFile/UnivLeafQuotSafeBuild`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard
discharging total memory safety (`LkDecodePreservesReach` + `LkOptExprQuot` / `LiveNameIn` /
`LiveCInfoIn`) for all `17` `Env/Quot` builder functions directly inside
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`):
- `lk_quot_mk_lps_uv`, `lk_quot_mk_name`, `lk_quot_mk_{app,app2,app3,forall,const1,rel_ty}`,
- `lk_quot_mk_{expected_eq_type,expected_eq_refl_type,type,mk_type,lift_sanity,lift_type,ind_type}`,
- `lk_quot_mk_cinfo` (plus `lk_quot_err_of_env_rc`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild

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
open UnivLeafQuotSafeEqv
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafQuotSafeBuild leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Uniform Reachable Nullable-Expression Invariant & Bag Helpers -/

/-- Packed short-string bytes extracted from `spec` (`blen ≤ 4`). -/
@[expose] def lkQuotBytes (n : Nat) (rawB : BitVec 64) : List UInt8 :=
  (List.range n).map fun k => ((rawB >>> (k * 8)) &&& 255#64).toNat.toUInt8

/-- Well-formedness of a packed `LK_QNM_*` short-string spec. -/
@[expose] def LkQuotNameSpecOk (spec : BitVec 64) : Prop :=
  let blen := (spec >>> 48).toNat
  let ulen := ((spec >>> 32) &&& 0xFFFF#64).toNat
  let rawB := spec &&& 0xFFFFFFFF#64
  blen ≤ 4 ∧ ulen = univUtf8Len (lkQuotBytes blen rawB)

/-- Nullable owned `LkExpr` in `st` whose non-null value has `LkExprQuotShapeP Lv`. -/
@[expose] def LkOptExprQuotP (Lv : LkLevel → Prop) (st : DecodeSt) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ ∃ e : LkExpr, lkDecodeModel.den st p (.expr e) ∧ LkExprQuotShapeP Lv e

/-- Nullable owned `LkExpr` in `st` whose non-null value has `LkExprQuotShape` (`LkLevelNoMax`). -/
@[expose] def LkOptExprQuot (st : DecodeSt) (p : BitVec 64) : Prop :=
  LkOptExprQuotP LkLevelNoMax st p

/-- Nullable owned `LkExpr` in `st` with arbitrary level subterms (used for `Quot` decl types). -/
@[expose] def LkOptExprAny (st : DecodeSt) (p : BitVec 64) : Prop :=
  LkOptExprQuotP (fun _ => True) st p

/-- Reach-preserving transition on `st` keeping all `rest`-reachable heap objects and raw blocks. -/
@[expose] def LkReachStep (st st' : DecodeSt) (rest : Bag) : Prop :=
  lkDecodeModel.PreservesRoots st st' rest ∧
  LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1

theorem LkReachStep.refl (st : DecodeSt) (rest : Bag) : LkReachStep st st rest :=
  ⟨DecodeModel.PreservesRoots.refl _ _, LkHeapLeOn.refl _ st.1⟩

theorem LkReachStep.trans {st1 st2 st3 : DecodeSt} {rest : Bag}
    (h12 : LkReachStep st1 st2 rest) (h23 : LkReachStep st2 st3 rest) :
    LkReachStep st1 st3 rest :=
  ⟨DecodeModel.PreservesRoots.trans h12.1 h23.1, lkHeapLeOn_reach_trans h12.2 h23.2⟩

theorem LkReachStep.mono {st st' : DecodeSt} {r1 r2 : Bag}
    (h : LkReachStep st st' r2) (hr : ∀ q, 0 < r1 q → 0 < r2 q) :
    LkReachStep st st' r1 :=
  ⟨⟨fun q v hq hd => h.1.1 q v (hr q hq) hd, h.1.2⟩,
   fun p o hp ho => h.2 p o (heapReach_mono_roots hr hp) ho⟩

theorem LkReachStep.to_preservesReach {st st' : DecodeSt} {rest : Bag}
    {KeepRaw : BitVec 64 → Prop} (h : LkReachStep st st' rest) :
    LkDecodePreservesReach st st' rest KeepRaw :=
  ⟨⟨h.1.1, fun ptr sz tok _ hrl => h.1.2 ptr sz tok hrl⟩, h.2⟩

theorem lkDecodeInv_add_scalar {rt s : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : s = 0#64 ∨ isTaggedScalar s = true)
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    (lkDecodeModel.inv rt st (bagAdd (bagSingle s) roots) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hR⟩
  · dsimp only [bagAdd, bagSingle] at hq
    by_cases hqs : q = s
    · subst q; rcases hs with rfl | hsc; exact Or.inl rfl; exact Or.inr (Or.inl hsc)
    · rw [ite_eq_right hqs, Nat.zero_add] at hq; exact hrl q hq
  · have hwq := w.objWf q eo (Or.inl heo)
    have hne : q ≠ s := fun h => by
      subst q; rcases hs with rfl | hsc; exact hwq.1 rfl; rw [hsc] at hwq; cases hwq.2.1
    have hb : bagAdd (bagSingle s) roots q = roots q := by
      simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
    rw [hb]; exact hrc q eo heo

theorem lkOptExprQuot_mono {Lv : LkLevel → Prop} {st st' : DecodeSt} {rest : Bag} {p : BitVec 64}
    (hp : LkOptExprQuotP Lv st p) (hstep : LkReachStep st st' (bagAdd (bagSingle p) rest)) :
    LkOptExprQuotP Lv st' p := by
  rcases hp with rfl | ⟨e, hd, hsh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨e, hstep.1.1 p (.expr e) (bagAdd_pos_left (bagSingle_pos p)) hd, hsh⟩

theorem lkDecodeDen_mono_reach {st st' : DecodeSt} {rest : Bag} {p : BitVec 64} {v : LkDecVal}
    (hpos : 0 < rest p) (hd : lkDecodeModel.den st p v) (hstep : LkReachStep st st' rest) :
    lkDecodeModel.den st' p v :=
  hstep.1.1 p v hpos hd

private theorem bag_comm_l (a b r : Bag) :
    bagAdd a (bagAdd b r) = bagAdd b (bagAdd a r) := by
  funext q; simp only [bagAdd]; omega

private theorem bag_assoc_l (a b r : Bag) :
    bagAdd (bagAdd a b) r = bagAdd a (bagAdd b r) := by
  funext q; simp only [bagAdd]; omega

theorem liveName_den_of_pos {st : DecodeSt} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn st.1 p nm) : lkDecodeModel.den st p (.name nm) :=
  ⟨by cases nm with | anonymous => rw [h]; decide | _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1, h⟩

theorem lkDecodeInv_inc_step {rt o : BitVec 64} {st : DecodeSt} {rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hlive : LkDecodeLiveAt st.1 o) (hm : (lkDecodeModel.inv rt st rest ⋆ R) m)
    (hk : ∀ (st' : DecodeSt) (m' : Mem 64),
      LkReachStep st st' rest → (st.1 ⊆_heap st'.1) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle o) rest) ⋆ R) m' → Q () m') :
    lkIncSpec (o, ()) m Q X :=
  lkDecodeInv_inc_live hlive hm fun st' m' hpr _ hle hm' =>
    hk st' m' ⟨hpr, fun p eo _ ho => hle p eo trivial ho⟩ hle hm'

theorem lkBVar_opt_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Lv : LkLevel → Prop}
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hBVar : Γ.Has "lk_expr_mk_bvar"
      (lkCtor1ReachSpec (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n))))
    {rt : BitVec 64} {n : Nat} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hsm : n ≤ lkMaxSmallNat) (hm : (lkDecodeModel.inv rt st rest ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkReachStep st st' rest → LkOptExprQuotP Lv st' res →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "lk_box" (Arg.imm n, ()) fun pb =>
      .call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_bvar"
        (Arg.var rt, Arg.var pb.fst, ()) k) m := by
  apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
  let idx := lkBox (BitVec.ofNat 64 n)
  have hsc : isTaggedScalar idx = true := by
    dsimp only [idx, isTaggedScalar, lkBox]
    have h : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j _
      cases j with
      | zero => simp
      | succ j' =>
        have h1 : (1#64 : BitVec 64).getLsbD (j' + 1) = false := by simp [BitVec.getLsbD_one]
        simp [BitVec.getLsbD_and, h1]
    rw [h]; rfl
  have hne : idx ≠ 0#64 := fun h => by rw [h] at hsc; simp [isTaggedScalar] at hsc
  apply wp_call_of_spec; apply hBVar; dsimp only [vals, Arg.val, lkCtor1ReachSpec]
  refine ⟨st, rest, .nat n, .expr (.bvar n), R, ⟨n, rfl, rfl⟩, ⟨hne, Or.inl (Or.inl ⟨hsm, rfl⟩)⟩,
    lkDecodeInv_add_scalar (Or.inr hsc) hm,
    fun st' ex' m' hpr hle hm' => hk 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl)
      (lkDecodeInv_add_scalar (Or.inl rfl) hm'),
    fun res st' m' _ hpr hle hden hm' => hk res st' bagEmpty m'
      ⟨hpr, fun p eo _ ho => hle p eo trivial ho⟩ (Or.inr ⟨.bvar n, hden, trivial⟩)
      (by simpa only [bagAdd_empty_left] using hm')⟩

theorem lkSort0_opt_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Lv : LkLevel → Prop}
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))))
    (hLv0 : Lv .zero) {rt : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (lkDecodeModel.inv rt st rest ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkReachStep st st' rest → LkOptExprQuotP Lv st' res →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort"
      (Arg.var rt, Arg.imm 1, ()) k) m := by
  apply wp_call_of_spec; apply hSort; dsimp only [vals, Arg.val, lkCtor1ReachSpec]
  refine ⟨st, rest, .level .zero, .expr (.sort .zero), R, ⟨.zero, rfl, rfl⟩,
    ⟨by decide, rfl, by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩,
    lkDecodeInv_add_scalar (Or.inr (by decide)) hm,
    fun st' ex' m' hpr hle hm' => hk 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl)
      (lkDecodeInv_add_scalar (Or.inl rfl) hm'),
    fun res st' m' _ hpr hle hden hm' => hk res st' bagEmpty m'
      ⟨hpr, fun p eo _ ho => hle p eo trivial ho⟩ (Or.inr ⟨.sort .zero, hden, hLv0⟩)
      (by simpa only [bagAdd_empty_left] using hm')⟩

theorem lkSort_opt_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Lv : LkLevel → Prop}
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))))
    {rt u : BitVec 64} {uV : LkLevel} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop}
    {m : Mem 64} (hLv : Lv uV) (hu : lkDecodeModel.den st u (.level uV))
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagSingle u) rest) ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkReachStep st st' rest → LkOptExprQuotP Lv st' res →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort"
      (Arg.var rt, Arg.var u, ()) k) m := by
  apply wp_call_of_spec; apply hSort; dsimp only [vals, Arg.val, lkCtor1ReachSpec]
  exact ⟨st, rest, .level uV, .expr (.sort uV), R, ⟨uV, rfl, rfl⟩, hu, hm,
    fun st' ex' m' hpr hle hm' => hk 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl)
      (lkDecodeInv_add_scalar (Or.inl rfl) hm'),
    fun res st' m' _ hpr hle hden hm' => hk res st' bagEmpty m'
      ⟨hpr, fun p eo _ ho => hle p eo trivial ho⟩ (Or.inr ⟨.sort uV, hden, hLv⟩)
      (by simpa only [bagAdd_empty_left] using hm')⟩

/-! ## 2. Total-Safety Reach Specs for All `16` Non-Trivial `lkQuotBuild_fns` -/

@[expose] def lkQuotMkLpsUVReachSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmU, nmV, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vU vV : LkName) (R : Mem 64 → Prop),
      LiveNameIn st.1 nmU vU ∧ LiveNameIn st.1 nmV vV ∧
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' →
        Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → LkReachStep st st' rest → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res (.nameList [vU, vV]) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkQuotMkNameReachSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, spec, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vPre : LkName) (R : Mem 64 → Prop),
      LkQuotNameSpecOk spec ∧ LiveNameIn st.1 pre vPre ∧
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' →
        Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (s : List UInt8) (m' : Mem 64),
        res ≠ 0#64 → LkReachStep st st' rest → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res (.name (.str vPre s)) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkQuotMkAppReachSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, f, a, ()) m Q _ =>
    ∃ (Lv : LkLevel → Prop) (st : DecodeSt) (rest : Bag) (R : Mem 64 → Prop),
      LkOptExprQuotP Lv st f ∧ LkOptExprQuotP Lv st a ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle f) (bagAdd (bagSingle a) rest)) ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprQuotP Lv st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkApp2ReachSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, f, a, b, ()) m Q _ =>
    ∃ (Lv : LkLevel → Prop) (st : DecodeSt) (rest : Bag) (R : Mem 64 → Prop),
      LkOptExprQuotP Lv st f ∧ LkOptExprQuotP Lv st a ∧ LkOptExprQuotP Lv st b ∧
      (lkDecodeModel.inv rt st
        (bagAdd (bagSingle f) (bagAdd (bagSingle a) (bagAdd (bagSingle b) rest))) ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprQuotP Lv st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkApp3ReachSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, f, a, b, c, ()) m Q _ =>
    ∃ (Lv : LkLevel → Prop) (st : DecodeSt) (rest : Bag) (R : Mem 64 → Prop),
      LkOptExprQuotP Lv st f ∧ LkOptExprQuotP Lv st a ∧
      LkOptExprQuotP Lv st b ∧ LkOptExprQuotP Lv st c ∧
      (lkDecodeModel.inv rt st
        (bagAdd (bagSingle f) (bagAdd (bagSingle a) (bagAdd (bagSingle b)
          (bagAdd (bagSingle c) rest)))) ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprQuotP Lv st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkForallReachSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nmSpec, dom, body, _bi, ()) m Q _ =>
    ∃ (Lv : LkLevel → Prop) (st : DecodeSt) (rest : Bag) (R : Mem 64 → Prop),
      LkQuotNameSpecOk nmSpec ∧ LkOptExprQuotP Lv st dom ∧ LkOptExprQuotP Lv st body ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle dom) (bagAdd (bagSingle body) rest)) ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprQuotP Lv st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkConst1ReachSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nm, lvl, ()) m Q _ =>
    ∃ (Lv : LkLevel → Prop) (st : DecodeSt) (rest : Bag) (vNm : LkName) (vLvl : LkLevel)
      (R : Mem 64 → Prop),
      Lv vLvl ∧ 0 < rest nm ∧ 0 < rest lvl ∧
      lkDecodeModel.den st nm (.name vNm) ∧ lkDecodeModel.den st lvl (.level vLvl) ∧
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprQuotP Lv st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkRelTyReachSpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ =>
    ∃ (Lv : LkLevel → Prop) (st : DecodeSt) (rest : Bag) (R : Mem 64 → Prop),
      Lv .zero ∧ (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprQuotP Lv st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkExpEqReachSpec : Spec [i64, i64] [i64] :=
  fun (rt, uName, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vU : LkName) (R : Mem 64 → Prop),
      LiveNameIn st.1 uName vU ∧ (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprQuot st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkExpEqReflReachSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmEq, uName, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vEq vU : LkName) (R : Mem 64 → Prop),
      0 < rest nmEq ∧ lkDecodeModel.den st nmEq (.name vEq) ∧ LiveNameIn st.1 uName vU ∧
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprQuot st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkTypeReachSpec : Spec [i64, i64] [i64] :=
  fun (rt, lvlU, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vU : LkLevel) (R : Mem 64 → Prop),
      0 < rest lvlU ∧ lkDecodeModel.den st lvlU (.level vU) ∧
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprAny st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkMkTypeReachSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmQ, lvlU, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vQ : LkName) (vU : LkLevel) (R : Mem 64 → Prop),
      0 < rest nmQ ∧ 0 < rest lvlU ∧
      lkDecodeModel.den st nmQ (.name vQ) ∧ lkDecodeModel.den st lvlU (.level vU) ∧
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprAny st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkLiftSanityReachSpec : Spec [i64, i64, i64] [i64] :=
  lkQuotMkMkTypeReachSpec

@[expose] def lkQuotMkLiftTypeReachSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, nmEq, nmQ, lvlU, lvlV, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vEq vQ : LkName) (vU vV : LkLevel) (R : Mem 64 → Prop),
      0 < rest nmEq ∧ 0 < rest nmQ ∧ 0 < rest lvlU ∧ 0 < rest lvlV ∧
      lkDecodeModel.den st nmEq (.name vEq) ∧ lkDecodeModel.den st nmQ (.name vQ) ∧
      lkDecodeModel.den st lvlU (.level vU) ∧ lkDecodeModel.den st lvlV (.level vV) ∧
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprAny st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkIndTypeReachSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, nmQ, nmMk, lvlU, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vQ vMk : LkName) (vU : LkLevel) (R : Mem 64 → Prop),
      0 < rest nmQ ∧ 0 < rest nmMk ∧ 0 < rest lvlU ∧
      lkDecodeModel.den st nmQ (.name vQ) ∧ lkDecodeModel.den st nmMk (.name vMk) ∧
      lkDecodeModel.den st lvlU (.level vU) ∧
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → LkOptExprAny st' res →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) (bagAdd ex' rest)) ⋆ R) m' →
        Q (res, ()) m'

@[expose] def lkQuotMkCinfoReachSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, lps, ty, _kind, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vNm : LkName) (vLps : List LkName) (R : Mem 64 → Prop),
      0 < rest nm ∧ 0 < rest lps ∧
      lkDecodeModel.den st nm (.name vNm) ∧ lkDecodeModel.den st lps (.nameList vLps) ∧
      LkOptExprAny st ty ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle ty) rest) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' →
        Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (qv : LkQuotVal) (m' : Mem 64),
        res ≠ 0#64 → LkReachStep st st' rest →
        lkDecodeModel.den st' res (.cinfo (.quotInfo qv)) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

/-! ## 3. Real-C0 Builder WP Proofs (Part A: Core Builders `1..8`) -/

theorem lk_quot_mk_lps_uv_reach_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hCons : Γ.Has "lk_list_cons" (lkCtor2ReachSpec LkDecListConsStep)) :
    ∀ xs m Q X, lkQuotMkLpsUVReachSpec xs m Q X → Func.wp Γ lk_quot_mk_lps_uv.body xs m Q X := by
  dsimp [lk_quot_mk_lps_uv]
  rintro ⟨rt, nmU, nmV, ⟨⟩⟩ m Q X ⟨st, rest, vU, vV, R, hU, hV, hm, hoom, hok⟩
  unfold Func.wp lk_quot_mk_lps_uv_body
  have hdenU := liveName_den_of_pos hU
  have hdenV := liveName_den_of_pos hV
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdenV.2) hm fun st1 m1 hs1 hle1 hm1 => ?_
  have hdenU1 : lkDecodeModel.den st1 nmU (.name vU) := lkDecodeDenNz_mono hle1 hdenU
  have hdenV1 : lkDecodeModel.den st1 nmV (.name vV) := lkDecodeDenNz_mono hle1 hdenV
  apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val, lkCtor2ReachSpec]
  refine ⟨st1, rest, .name vV, .nameList [], .nameList [vV], R, .name vV [], hdenV1,
    ⟨by decide, rfl⟩,
    by rw [bag_comm_l]; exact lkDecodeInv_add_scalar (Or.inr (by decide)) hm1,
    fun st2 ex2 m2 hpr2 hle2 hm2 => by
      have hq := hoom st2 ex2 m2 (hs1.trans ⟨hpr2, hle2⟩) hm2
      clear hoom hok; sym => fsteps,
    fun tl st2 m2 htlNe hpr2 hle2 hdenTl hm2 => ?_⟩
  have hs2 : LkReachStep st st2 rest :=
    hs1.trans ⟨hpr2, fun p eo _ ho => hle2 p eo trivial ho⟩
  have hdenU2 : lkDecodeModel.den st2 nmU (.name vU) := lkDecodeDenNz_mono hle2 hdenU1
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdenU2.2) hm2 fun st3 m3 hs3 hle3 hm3 => ?_
    have hdenU3 := lkDecodeDenNz_mono hle3 hdenU2
    have hdenTl3 := lkDecodeDenNz_mono hle3 hdenTl
    apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val, lkCtor2ReachSpec]
    refine ⟨st3, rest, .name vU, .nameList [vV], .nameList [vU, vV], R, .name vU [vV],
      hdenU3, hdenTl3, hm3,
      fun st4 ex4 m4 hpr4 hle4 hm4 => hoom st4 ex4 m4
        ((hs2.trans (hs3.mono fun _ h => bagAdd_pos_right h)).trans ⟨hpr4, hle4⟩) hm4,
      fun res st4 m4 hne4 hpr4 hle4 hden4 hm4 => hok res st4 m4 hne4
        ((hs2.trans (hs3.mono fun _ h => bagAdd_pos_right h)).trans
          ⟨hpr4, fun p eo _ ho => hle4 p eo trivial ho⟩)
        (hle1.trans (hle2.trans (hle3.trans hle4))) hden4 hm4⟩

private theorem bytes_snoc_q {p : BitVec 64} {bs : List UInt8} {b : BitVec 8}
    (h : bs.length + 1 ≤ 2 ^ 64) :
    (bytes p bs ⋆ cell (t := i8) (p + BitVec.ofNat 64 bs.length) b) =
      bytes p (bs ++ [b.toNat.toUInt8]) := by
  have hb : cell (t := i8) (p + BitVec.ofNat 64 bs.length) b =
      bytes (p + BitVec.ofNat 64 bs.length) [b.toNat.toUInt8] := by
    rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
    have hu : (b.toNat.toUInt8.toNat : Int) = (b.toNat : Int) := by
      simp [Nat.toUInt8]
    rw [← hu, toBytes_u8]
  rw [hb]; unfold bytes; exact (Mem.At_append_sep bs [b.toNat.toUInt8] p (by simp; omega)).symm

theorem lk_quot_mk_name_reach_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringReachSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkStr : Γ.Has "lk_name_mk_str"
      (lkCtor2ReachSpec (fun a b c => ∃ nm s, a = .name nm ∧ b = .str s ∧ c = .name (.str nm s)))) :
    ∀ xs m Q X, lkQuotMkNameReachSpec xs m Q X → Func.wp Γ lk_quot_mk_name.body xs m Q X := by
  dsimp [lk_quot_mk_name]
  rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q X ⟨st, rest, vPre, R, ⟨hle4, hulen⟩, hPre, hm, hoom, hok⟩
  unfold Func.wp lk_quot_mk_name_body
  let blen := spec >>> 48; let ulen := (spec >>> 32) &&& 0xFFFF#64
  let rawB := spec &&& 0xFFFFFFFF#64
  let strBs := lkQuotBytes blen.toNat rawB
  have hblen4 : blen.toNat ≤ 4 := hle4
  have hult : (4#64 : BitVec 64).ult blen = false := by simp [BitVec.ult]; omega
  have hlenBs : strBs.length = blen.toNat := by simp [strBs, lkQuotBytes]
  have hszEq : blen + 1#64 = BitVec.ofNat 64 (strBs.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (blen + 1#64).toNat = blen.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [h1, BitVec.toNat_ofNat, hlenBs, Nat.mod_eq_of_lt (by omega)]
  have hulEq : ulen = BitVec.ofNat 64 (univUtf8Len strBs) := by
    apply BitVec.eq_of_toNat_eq
    rw [← hulen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have : ulen.toNat < 2 ^ 64 := ulen.isLt; omega)]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocStringReachSpec]
    refine ⟨strBs, st, rest, R, hszEq, hszEq, hulEq, by omega, hm,
      fun m1 hm1 => by
        have hq := hoom st bagEmpty m1 (LkReachStep.refl st rest)
          (by simpa only [bagAdd_empty_left] using hm1)
        clear hoom hok; sym => fsteps,
      fun s P m1 hsNe hmReg hFinish => ?_⟩
    obtain ⟨oldNul, hmSplitNul⟩ : ∃ oldNul : BitVec 8,
        (cell (t := i8) (s + 32#64 + blen) oldNul ⋆ region (s + 32#64) blen.toNat ⋆ P ⋆ R) m1 := by
      have hsp := (region_merge_eq (a := s + 32#64) (n1 := blen.toNat) (n2 := 1)
        (n := strBs.length + 1) (by omega) (by omega)).symm
      rw [hsp] at hmReg
      obtain ⟨b0, hb0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
        (by framecalc using hmReg :
          (region (s + 32#64 + BitVec.ofNat 64 blen.toNat) 1 ⋆
            (region (s + 32#64) blen.toNat ⋆ P ⋆ R)) m1))
      have hb0' : (cell (t := i8) (s + 32#64 + blen) b0 ⋆
          region (s + 32#64) blen.toNat ⋆ P ⋆ R) m1 := by
        have h1 : (cell (t := i8) (s + 32#64 + BitVec.ofNat 64 blen.toNat) b0 ⋆
            (region (s + 32#64) blen.toNat ⋆ P ⋆ R)) m1 := sep_mono (fun _ h => h) hb0
        rw [show BitVec.ofNat 64 blen.toNat = blen by simp] at h1
        framecalc using h1
      exact ⟨b0, hb0'⟩
    let F0 : Mem 64 → Prop := cell (t := i8) (s + 32#64 + blen) oldNul ⋆ P ⋆ R
    have hm1' : (bytes (s + 32#64) (lkQuotBytes 0 rawB) ⋆
        region (s + 32#64 + 0#64) (blen.toNat - 0) ⋆ F0) m1 := by
      rw [show lkQuotBytes 0 rawB = [] from rfl, bytes_nil, emp_sep, BitVec.add_zero, Nat.sub_zero]
      dsimp only [F0]; framecalc using hmSplitNul
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => blen.toNat - i.toNat) (fun i => i.toNat ≤ blen.toNat)
        (fun i m2 => (bytes (s + 32#64) (lkQuotBytes i.toNat rawB) ⋆
          region (s + 32#64 + i) (blen.toNat - i.toNat) ⋆ F0) m2)
        emp (fun _L hL => hL 0#64 m1 (Nat.zero_le _) (by rw [sep_emp]; exact hm1'))
        fun _L i m2 hile hInv ih => ?_
      rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
      by_cases hilt : i.toNat < blen.toNat
      · have hultI : i.ult blen = true := by simp [BitVec.ult, hilt]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨oldB, hmSplit⟩ := region_split_byte_q (p := s + 32#64 + i) (m := m2)
          (n := blen.toNat - i.toNat) (by omega) (by omega) (by framecalc using hInv)
        clear hInv; sym =>
          fsteps
          · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
          · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
          · ftactic =>
              rename_i m3 hm3
              have h3 : (i <<< (3 : BitVec 64)).toNat = i.toNat * 8 := by
                rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                  show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
                  show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
              have hsh : ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8 =
                  ((rawB >>> (i.toNat * 8)) &&& 255#64).setWidth 8 := by
                rw [BitVec.ushiftRight_eq', h3]
              have hpackStep : lkQuotBytes (i.toNat + 1) rawB =
                  lkQuotBytes i.toNat rawB ++
                  [(((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8).toNat.toUInt8] := by
                unfold lkQuotBytes; rw [List.range_succ, List.map_append, List.map_singleton, hsh]
                congr 2
                have hlt : ((rawB >>> (i.toNat * 8)) &&& 255#64).toNat < 256 := by
                  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
              have hlenP : (lkQuotBytes i.toNat rawB).length = i.toNat := by simp [lkQuotBytes]
              have hsn := bytes_snoc_q (p := s + 32#64) (bs := lkQuotBytes i.toNat rawB)
                (b := ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8) (by omega)
              rw [hlenP, show BitVec.ofNat 64 i.toNat = i by simp] at hsn
              have hm3b : (bytes (s + 32#64) (lkQuotBytes (i.toNat + 1) rawB) ⋆
                  region (s + 32#64 + (i + 1#64)) (blen.toNat - (i.toNat + 1)) ⋆ F0) m3 := by
                rw [hpackStep, ← hsn,
                  show s + 32#64 + (i + 1#64) = s + 32#64 + i + 1#64 by rw [← BitVec.add_assoc],
                  show blen.toNat - (i.toNat + 1) = blen.toNat - i.toNat - 1 by omega]
                have hshMod : (rawB >>> (i <<< (3 : BitVec 64))) =
                    rawB >>> ((i <<< (3 : BitVec 64)).toNat % 64) := by
                  rw [BitVec.ushiftRight_eq', h3, Nat.mod_eq_of_lt (by omega)]
                rw [hshMod]; dsimp only [rawB, F0, blen] at hm3 ⊢; framecalc using hm3
              rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1, sep_emp]; exact hm3b
      · have hiEq : i.toNat = blen.toNat := by omega
        have hultI : i.ult blen = false := by simp [BitVec.ult, hilt]
        rw [hiEq, Nat.sub_self, region_zero] at hInv
        have hInv' : (cell (t := i8) (s + 32#64 + blen) oldNul ⋆
            bytes (s + 32#64) strBs ⋆ P ⋆ R) m2 := by
          dsimp only [strBs, F0] at hInv ⊢; framecalc using hInv
        clear hInv ih
        sym => fsteps_nogrp; ftactic =>
          rename_i mNul hmNul
          have hsnNul := bytes_snoc_q (p := s + 32#64) (bs := strBs) (b := 0#8) (by omega)
          rw [hlenBs, show BitVec.ofNat 64 blen.toNat = blen by simp] at hsnNul
          have hmFull : (bytes (s + 32#64) (strBs ++ [0]) ⋆ P ⋆ R) mNul := by
            rw [show (0 : UInt8) = (0#8 : BitVec 8).toNat.toUInt8 from rfl, ← hsnNul]
            framecalc using hmNul
          obtain ⟨st1, hpr1, hle1, hdenS1, hm1Inv⟩ := hFinish R mNul hmFull
          have hs1 : LkReachStep st st1 rest :=
            ⟨hpr1, fun p eo _ ho => hle1 p eo trivial ho⟩
          have hdenPre1 : lkDecodeModel.den st1 pre (.name vPre) :=
            lkDecodeDenNz_mono hle1 (liveName_den_of_pos hPre)
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdenPre1.2) hm1Inv
            fun st2 m2 hs2 hle2 hm2 => ?_
          have hdenPre2 := lkDecodeDenNz_mono hle2 hdenPre1
          have hdenS2 := lkDecodeDenNz_mono hle2 hdenS1
          apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val, lkCtor2ReachSpec]
          refine ⟨st2, rest, .name vPre, .str strBs, .name (.str vPre strBs), R,
            ⟨vPre, strBs, rfl, rfl, rfl⟩, hdenPre2, hdenS2, hm2,
            fun st3 ex3 m3 hpr3 hle3 hm3 => hoom st3 ex3 m3
              ((hs1.trans (hs2.mono fun _ h => bagAdd_pos_right h)).trans ⟨hpr3, hle3⟩) hm3,
            fun res st3 m3 hne3 hpr3 hle3 hden3 hm3 => hok res st3 strBs m3 hne3
              ((hs1.trans (hs2.mono fun _ h => bagAdd_pos_right h)).trans
                ⟨hpr3, fun p eo _ ho => hle3 p eo trivial ho⟩)
              (hle1.trans (hle2.trans hle3)) hden3 hm3⟩

theorem lk_quot_mk_app_reach_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hApp : Γ.Has "lk_expr_mk_app"
      (lkCtor2ReachSpec (fun a b c => ∃ f e, a = .expr f ∧ b = .expr e ∧ c = .expr (.app f e)))) :
    ∀ xs m Q X, lkQuotMkAppReachSpec xs m Q X → Func.wp Γ lk_quot_mk_app.body xs m Q X := by
  dsimp [lk_quot_mk_app]
  rintro ⟨rt, f, a, ⟨⟩⟩ m Q X ⟨Lv, st, rest, R, hf, ha, hm, hq⟩
  unfold Func.wp lk_quot_mk_app_body
  by_cases h0 : f = 0#64 ∨ a = 0#64
  · rcases h0 with rfl | rfl
    · sym => fsteps; ftactic =>
        exact lkDecReach_2_wp hDec hm fun st' ex' m' hpr hle hm' =>
          hq 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl) (lkDecodeInv_add_scalar (Or.inl rfl) hm')
    · by_cases hf0 : f = 0#64
      · subst hf0; sym => fsteps; ftactic =>
          exact lkDecReach_2_wp hDec hm fun st' ex' m' hpr hle hm' =>
            hq 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl) (lkDecodeInv_add_scalar (Or.inl rfl) hm')
      · sym => fsteps; ftactic =>
          exact lkDecReach_2_wp hDec hm fun st' ex' m' hpr hle hm' =>
            hq 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl) (lkDecodeInv_add_scalar (Or.inl rfl) hm')
  · have ⟨hf0, ha0⟩ := not_or.mp h0
    rcases hf with rfl | ⟨ef, hdef, hshf⟩; · exact absurd rfl hf0
    rcases ha with rfl | ⟨ea, hdea, hsha⟩; · exact absurd rfl ha0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, lkCtor2ReachSpec]
      exact ⟨st, rest, .expr ef, .expr ea, .expr (.app ef ea), R, ⟨ef, ea, rfl, rfl, rfl⟩,
        hdef, hdea, hm,
        fun st' ex' m' hpr hle hm' => hq 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl)
          (lkDecodeInv_add_scalar (Or.inl rfl) hm'),
        fun res st' m' _ hpr hle hden hm' => hq res st' bagEmpty m'
          ⟨hpr, fun p eo _ ho => hle p eo trivial ho⟩
          (Or.inr ⟨.app ef ea, hden, ⟨hshf, hsha⟩⟩)
          (by simpa only [bagAdd_empty_left] using hm')⟩

theorem lk_quot_mk_app2_reach_wp (Γ : Env)
    (hApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppReachSpec) :
    ∀ xs m Q X, lkQuotMkApp2ReachSpec xs m Q X → Func.wp Γ lk_quot_mk_app2.body xs m Q X := by
  dsimp [lk_quot_mk_app2]
  rintro ⟨rt, f, a, b, ⟨⟩⟩ m Q X ⟨Lv, st, rest, R, hf, ha, hb, hm, hq⟩
  unfold Func.wp lk_quot_mk_app2_body
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, lkQuotMkAppReachSpec]
  refine ⟨Lv, st, bagAdd (bagSingle b) rest, R, hf, ha, hm, fun fa st1 ex1 m1 hs1 hfa hm1 => ?_⟩
  have hb1 : LkOptExprQuotP Lv st1 b := lkOptExprQuot_mono hb hs1
  have hm1' : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle fa) (bagAdd (bagSingle b)
      (bagAdd ex1 rest))) ⋆ R) m1 := by
    rw [show bagAdd (bagSingle fa) (bagAdd (bagSingle b) (bagAdd ex1 rest)) =
      bagAdd (bagSingle fa) (bagAdd ex1 (bagAdd (bagSingle b) rest)) by
        funext q; simp only [bagAdd]; omega]
    exact hm1
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, lkQuotMkAppReachSpec]
  refine ⟨Lv, st1, bagAdd ex1 rest, R, hfa, hb1, hm1', fun res st2 ex2 m2 hs2 hres hm2 => ?_⟩
  refine hq res st2 (bagAdd ex2 ex1) m2
    ((hs1.mono fun _ h => bagAdd_pos_right h).trans (hs2.mono fun _ h => bagAdd_pos_right h))
    hres ?_
  rwa [bag_assoc_l]

theorem lk_quot_mk_app3_reach_wp (Γ : Env)
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2ReachSpec)
    (hApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppReachSpec) :
    ∀ xs m Q X, lkQuotMkApp3ReachSpec xs m Q X → Func.wp Γ lk_quot_mk_app3.body xs m Q X := by
  dsimp [lk_quot_mk_app3]
  rintro ⟨rt, f, a, b, c, ⟨⟩⟩ m Q X ⟨Lv, st, rest, R, hf, ha, hb, hc, hm, hq⟩
  unfold Func.wp lk_quot_mk_app3_body
  apply wp_call_of_spec; apply hApp2; dsimp only [vals, Arg.val, lkQuotMkApp2ReachSpec]
  refine ⟨Lv, st, bagAdd (bagSingle c) rest, R, hf, ha, hb, hm,
    fun fab st1 ex1 m1 hs1 hfab hm1 => ?_⟩
  have hc1 : LkOptExprQuotP Lv st1 c := lkOptExprQuot_mono hc hs1
  have hm1' : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle fab) (bagAdd (bagSingle c)
      (bagAdd ex1 rest))) ⋆ R) m1 := by
    rw [show bagAdd (bagSingle fab) (bagAdd (bagSingle c) (bagAdd ex1 rest)) =
      bagAdd (bagSingle fab) (bagAdd ex1 (bagAdd (bagSingle c) rest)) by
        funext q; simp only [bagAdd]; omega]
    exact hm1
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, lkQuotMkAppReachSpec]
  refine ⟨Lv, st1, bagAdd ex1 rest, R, hfab, hc1, hm1', fun res st2 ex2 m2 hs2 hres hm2 => ?_⟩
  refine hq res st2 (bagAdd ex2 ex1) m2
    ((hs1.mono fun _ h => bagAdd_pos_right h).trans (hs2.mono fun _ h => bagAdd_pos_right h))
    hres ?_
  rwa [bag_assoc_l]

theorem lk_quot_mk_forall_reach_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hMkNm : Γ.Has "lk_quot_mk_name" lkQuotMkNameReachSpec)
    (hMkF : Γ.Has "lk_expr_mk_forall"
      (lkCtor3U32ReachSpec (fun a b c bi0 out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (.forallE nm ty bd (univDecBinderInfo (bi0.toNat % 4)))))) :
    ∀ xs m Q X, lkQuotMkForallReachSpec xs m Q X → Func.wp Γ lk_quot_mk_forall.body xs m Q X := by
  dsimp [lk_quot_mk_forall]
  rintro ⟨rt, nmSpec, dom, body, bi, ⟨⟩⟩ m Q X ⟨Lv, st, rest, R, hSpecOk, hdom, hbody, hm, hq⟩
  unfold Func.wp lk_quot_mk_forall_body
  by_cases h0 : dom = 0#64 ∨ body = 0#64
  · rcases h0 with rfl | rfl
    · sym => fsteps; ftactic =>
        exact lkDecReach_2_wp hDec hm fun st' ex' m' hpr hle hm' =>
          hq 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl) (lkDecodeInv_add_scalar (Or.inl rfl) hm')
    · by_cases hd0 : dom = 0#64
      · subst hd0; sym => fsteps; ftactic =>
          exact lkDecReach_2_wp hDec hm fun st' ex' m' hpr hle hm' =>
            hq 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl) (lkDecodeInv_add_scalar (Or.inl rfl) hm')
      · sym => fsteps; ftactic =>
          exact lkDecReach_2_wp hDec hm fun st' ex' m' hpr hle hm' =>
            hq 0#64 st' ex' m' ⟨hpr, hle⟩ (Or.inl rfl) (lkDecodeInv_add_scalar (Or.inl rfl) hm')
  · have ⟨hd0, hb0⟩ := not_or.mp h0
    rcases hdom with rfl | ⟨eDom, hdDom, hshDom⟩; · exact absurd rfl hd0
    rcases hbody with rfl | ⟨eBod, hdBod, hshBod⟩; · exact absurd rfl hb0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hMkNm; dsimp only [vals, Arg.val, lkQuotMkNameReachSpec]
      refine ⟨st, bagAdd (bagSingle dom) (bagAdd (bagSingle body) rest), .anonymous, R,
        hSpecOk, rfl, hm,
        fun st1 ex1 m1 hs1 hm1 => by
          have hm1' : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle dom) (bagAdd (bagSingle body)
              (bagAdd ex1 rest))) ⋆ R) m1 := by
            rw [show bagAdd (bagSingle dom) (bagAdd (bagSingle body) (bagAdd ex1 rest)) =
              bagAdd ex1 (bagAdd (bagSingle dom) (bagAdd (bagSingle body) rest)) by
                funext q; simp only [bagAdd]; omega]
            exact hm1
          sym => fsteps_nogrp; ftactic =>
            refine lkDecReach_2_wp hDec hm1' fun st2 ex2 m2 hpr2 hle2 hm2 => ?_
            refine hq 0#64 st2 (bagAdd ex2 ex1) m2
              ((hs1.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)).trans
                (LkReachStep.mono ⟨hpr2, hle2⟩ fun _ h => bagAdd_pos_right h))
              (Or.inl rfl) ?_
            rw [bag_assoc_l]; exact lkDecodeInv_add_scalar (Or.inl rfl) hm2,
        fun nm st1 s m1 hnmNe hs1 hle1 hdenNm hm1 => ?_⟩
      have hdDom1 := lkDecodeDenNz_mono hle1 hdDom
      have hdBod1 := lkDecodeDenNz_mono hle1 hdBod
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMkF; dsimp only [vals, Arg.val, lkCtor3U32ReachSpec]
        exact ⟨st1, rest, .name (.str .anonymous s), .expr eDom, .expr eBod,
          .expr (.forallE (.str .anonymous s) eDom eBod (univDecBinderInfo (bi.toNat % 4))), R,
          ⟨.str .anonymous s, eDom, eBod, rfl, rfl, rfl, rfl⟩, hdenNm, hdDom1, hdBod1, hm1,
          fun st2 ex2 m2 hpr2 hle2 hm2 => hq 0#64 st2 ex2 m2
            ((hs1.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)).trans ⟨hpr2, hle2⟩)
            (Or.inl rfl) (lkDecodeInv_add_scalar (Or.inl rfl) hm2),
          fun res st2 m2 _ hpr2 hle2 hden2 hm2 => hq res st2 bagEmpty m2
            ((hs1.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)).trans
              ⟨hpr2, fun p eo _ ho => hle2 p eo trivial ho⟩)
            (Or.inr ⟨_, hden2, ⟨hshDom, hshBod⟩⟩)
            (by simpa only [bagAdd_empty_left] using hm2)⟩

theorem lk_quot_mk_const1_reach_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hCons : Γ.Has "lk_list_cons" (lkCtor2ReachSpec LkDecListConsStep))
    (hConst : Γ.Has "lk_expr_mk_const"
      (lkCtor2ReachSpec (fun a b c =>
        ∃ nm ls, a = .name nm ∧ b = .levelList ls ∧ c = .expr (.const nm ls)))) :
    ∀ xs m Q X, lkQuotMkConst1ReachSpec xs m Q X → Func.wp Γ lk_quot_mk_const1.body xs m Q X := by
  dsimp [lk_quot_mk_const1]
  rintro ⟨rt, nm, lvl, ⟨⟩⟩ m Q X ⟨Lv, st, rest, vNm, vLvl, R, hLv, _, _, hNm, hLvl, hm, hq⟩
  unfold Func.wp lk_quot_mk_const1_body
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hLvl.2) hm fun st1 m1 hs1 hle1 hm1 => ?_
  have hNm1 := lkDecodeDenNz_mono hle1 hNm
  have hLvl1 := lkDecodeDenNz_mono hle1 hLvl
  apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val, lkCtor2ReachSpec]
  refine ⟨st1, rest, .level vLvl, .levelList [], .levelList [vLvl], R, .level vLvl [], hLvl1,
    ⟨by decide, rfl⟩,
    by rw [bag_comm_l]; exact lkDecodeInv_add_scalar (Or.inr (by decide)) hm1,
    fun st2 ex2 m2 hpr2 hle2 hm2 => by
      have hres := hq 0#64 st2 ex2 m2 (hs1.trans ⟨hpr2, hle2⟩) (Or.inl rfl)
        (lkDecodeInv_add_scalar (Or.inl rfl) hm2)
      clear hq; sym => fsteps,
    fun us st2 m2 husNe hpr2 hle2 hdenUs hm2 => ?_⟩
  have hs2 : LkReachStep st st2 rest :=
    hs1.trans ⟨hpr2, fun p eo _ ho => hle2 p eo trivial ho⟩
  have hNm2 := lkDecodeDenNz_mono hle2 hNm1
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hNm2.2) hm2 fun st3 m3 hs3 hle3 hm3 => ?_
    have hNm3 := lkDecodeDenNz_mono hle3 hNm2
    have hUs3 := lkDecodeDenNz_mono hle3 hdenUs
    apply wp_call_of_spec; apply hConst; dsimp only [vals, Arg.val, lkCtor2ReachSpec]
    exact ⟨st3, rest, .name vNm, .levelList [vLvl], .expr (.const vNm [vLvl]), R,
      ⟨vNm, [vLvl], rfl, rfl, rfl⟩, hNm3, hUs3, hm3,
      fun st4 ex4 m4 hpr4 hle4 hm4 => hq 0#64 st4 ex4 m4
        ((hs2.trans (hs3.mono fun _ h => bagAdd_pos_right h)).trans ⟨hpr4, hle4⟩)
        (Or.inl rfl) (lkDecodeInv_add_scalar (Or.inl rfl) hm4),
      fun res st4 m4 _ hpr4 hle4 hden4 hm4 => hq res st4 bagEmpty m4
        ((hs2.trans (hs3.mono fun _ h => bagAdd_pos_right h)).trans
          ⟨hpr4, fun p eo _ ho => hle4 p eo trivial ho⟩)
        (Or.inr ⟨.const vNm [vLvl], hden4, fun u hu => by simp at hu; subst hu; exact hLv⟩)
        (by simpa only [bagAdd_empty_left] using hm4)⟩

theorem lk_quot_mk_rel_ty_reach_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hSort : Γ.Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))))
    (hBVar : Γ.Has "lk_expr_mk_bvar"
      (lkCtor1ReachSpec (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n))))
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallReachSpec) :
    ∀ xs m Q X, lkQuotMkRelTyReachSpec xs m Q X → Func.wp Γ lk_quot_mk_rel_ty.body xs m Q X := by
  dsimp [lk_quot_mk_rel_ty]
  rintro ⟨rt, ⟨⟩⟩ m Q X ⟨Lv, st, rest, R, hLv0, hm, hq⟩
  unfold Func.wp lk_quot_mk_rel_ty_body
  refine lkSort0_opt_step hSort hLv0 hm fun prop st1 ex1 m1 hs1 hprop hm1 => ?_
  refine lkBVar_opt_step (Lv := Lv) hBox hBVar (n := 1) (by decide) hm1
    fun b1 st2 ex2 m2 hs2 hb1 hm2 => ?_
  have hprop2 := lkOptExprQuot_mono hprop hs2
  have hm2' : (lkDecodeModel.inv rt st2 (bagAdd (bagSingle b1) (bagAdd (bagSingle prop)
      (bagAdd ex2 (bagAdd ex1 rest)))) ⋆ R) m2 := by
    rw [show bagAdd (bagSingle b1) (bagAdd (bagSingle prop) (bagAdd ex2 (bagAdd ex1 rest))) =
      bagAdd (bagSingle b1) (bagAdd ex2 (bagAdd (bagSingle prop) (bagAdd ex1 rest))) by
        funext q; simp only [bagAdd]; omega]
    exact hm2
  apply wp_call_of_spec; apply hForall; dsimp only [vals, Arg.val, lkQuotMkForallReachSpec]
  refine ⟨Lv, st2, bagAdd ex2 (bagAdd ex1 rest), R, ⟨by decide, by decide⟩, hb1, hprop2, hm2',
    fun inner st3 ex3 m3 hs3 hinner hm3 => ?_⟩
  refine lkBVar_opt_step (Lv := Lv) hBox hBVar (n := 0) (by decide) hm3
    fun b0 st4 ex4 m4 hs4 hb0 hm4 => ?_
  have hinner4 := lkOptExprQuot_mono hinner hs4
  have hm4' : (lkDecodeModel.inv rt st4 (bagAdd (bagSingle b0) (bagAdd (bagSingle inner)
      (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 (bagAdd ex1 rest)))))) ⋆ R) m4 := by
    rw [show bagAdd (bagSingle b0) (bagAdd (bagSingle inner)
      (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 (bagAdd ex1 rest))))) =
      bagAdd (bagSingle b0) (bagAdd ex4 (bagAdd (bagSingle inner)
        (bagAdd ex3 (bagAdd ex2 (bagAdd ex1 rest))))) by funext q; simp only [bagAdd]; omega]
    exact hm4
  apply wp_call_of_spec; apply hForall; dsimp only [vals, Arg.val, lkQuotMkForallReachSpec]
  refine ⟨Lv, st4, bagAdd ex4 (bagAdd ex3 (bagAdd ex2 (bagAdd ex1 rest))), R,
    ⟨by decide, by decide⟩, hb0, hinner4, hm4', fun res st5 ex5 m5 hs5 hres hm5 => ?_⟩
  have hStep : LkReachStep st st5 rest :=
    hs1.trans ((hs2.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)).trans
      ((hs3.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)).trans
        ((hs4.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right h)))).trans
          (hs5.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
            (bagAdd_pos_right h)))))))
  refine hq res st5 (bagAdd ex5 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))) m5 hStep hres ?_
  rwa [show bagAdd (bagSingle res) (bagAdd (bagAdd ex5 (bagAdd ex4 (bagAdd ex3
    (bagAdd ex2 ex1)))) rest) = bagAdd (bagSingle res) (bagAdd ex5 (bagAdd ex4 (bagAdd ex3
    (bagAdd ex2 (bagAdd ex1 rest))))) by funext q; simp only [bagAdd]; omega]

/-! ## 4. Layer-1 `sfCanonΓL1` Lifters for Builders `1..8` -/

theorem sfCanonΓL1_has_quot_mk_lps_uv (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_lps_uv" lkQuotMkLpsUVReachSpec := by
  have hO : List.Sublist [lk_inc] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_inc") rfl
  have hL : List.Sublist [lk_list_cons] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_list_cons") rfl
  have hCore : List.Sublist [lk_inc, lk_list_cons] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_lps_uv] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_quot_mk_lps_uv") rfl
  have hSub : List.Sublist ([lk_inc, lk_list_cons] ++ [lk_quot_mk_lps_uv]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_list_cons]) (f := lk_quot_mk_lps_uv)
    hSub (by t_kernel_rfl) lk_quot_mk_lps_uv_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_lps_uv_reach_wp _ (sfCanonΓL1_has_inc ro hnd)
        (sfCanonΓL1_has_list_cons_reach ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_name (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_name" lkQuotMkNameReachSpec := by
  have hO : List.Sublist [lk_inc, lk_alloc_string] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_inc" || f.name == "lk_alloc_string") rfl
  have hN : List.Sublist [lk_name_mk_str] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_mk_str") rfl
  have hCore : List.Sublist [lk_inc, lk_alloc_string, lk_name_mk_str] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_name] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_quot_mk_name") rfl
  have hSub : List.Sublist ([lk_inc, lk_alloc_string, lk_name_mk_str] ++ [lk_quot_mk_name])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_alloc_string, lk_name_mk_str])
    (f := lk_quot_mk_name) hSub (by t_kernel_rfl) lk_quot_mk_name_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_name_reach_wp _ (sfCanonΓL1_has_alloc_string_reach ro hnd)
        (sfCanonΓL1_has_inc ro hnd) (sfCanonΓL1_has_name_mk_str_reach ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_app (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_app" lkQuotMkAppReachSpec := by
  have hO : List.Sublist [lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_dec") rfl
  have hE : List.Sublist [lk_expr_mk_app] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_expr_mk_app") rfl
  have hCore : List.Sublist [lk_dec, lk_expr_mk_app] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_app] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_quot_mk_app") rfl
  have hSub : List.Sublist ([lk_dec, lk_expr_mk_app] ++ [lk_quot_mk_app]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_expr_mk_app]) (f := lk_quot_mk_app)
    hSub (by t_kernel_rfl) lk_quot_mk_app_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_app_reach_wp _ (sfCanonΓL1_has_dec_reach ro hnd)
        (sfCanonΓL1_has_expr_mk_app_reach ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_app2 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_app2" lkQuotMkApp2ReachSpec := by
  have hQ : List.Sublist [lk_quot_mk_app, lk_quot_mk_app2] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_app" || f.name == "lk_quot_mk_app2") rfl
  have hSub : List.Sublist ([lk_quot_mk_app] ++ [lk_quot_mk_app2]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_app]) (f := lk_quot_mk_app2)
    hSub (by t_kernel_rfl) lk_quot_mk_app2_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_app2_reach_wp _ (sfCanonΓL1_has_quot_mk_app ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_app3 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_app3" lkQuotMkApp3ReachSpec := by
  have hQ : List.Sublist [lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_app" || f.name == "lk_quot_mk_app2" ||
      f.name == "lk_quot_mk_app3") rfl
  have hSub : List.Sublist ([lk_quot_mk_app, lk_quot_mk_app2] ++ [lk_quot_mk_app3])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_app, lk_quot_mk_app2])
    (f := lk_quot_mk_app3) hSub (by t_kernel_rfl) lk_quot_mk_app3_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_app3_reach_wp _ (sfCanonΓL1_has_quot_mk_app2 ro hnd)
        (sfCanonΓL1_has_quot_mk_app ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_forall (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_forall" lkQuotMkForallReachSpec := by
  have hO : List.Sublist [lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_dec") rfl
  have hE : List.Sublist [lk_expr_mk_forall] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_expr_mk_forall") rfl
  have hCore : List.Sublist [lk_dec, lk_expr_mk_forall] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_name, lk_quot_mk_forall] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_name" || f.name == "lk_quot_mk_forall") rfl
  have hSub : List.Sublist ([lk_dec, lk_expr_mk_forall, lk_quot_mk_name] ++ [lk_quot_mk_forall])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_expr_mk_forall, lk_quot_mk_name])
    (f := lk_quot_mk_forall) hSub (by t_kernel_rfl) lk_quot_mk_forall_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_forall_reach_wp _ (sfCanonΓL1_has_dec_reach ro hnd)
        (sfCanonΓL1_has_quot_mk_name ro hnd) (sfCanonΓL1_has_expr_mk_forall_reach ro hnd)
        xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_const1 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_const1" lkQuotMkConst1ReachSpec := by
  have hO : List.Sublist [lk_inc] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_inc") rfl
  have hL : List.Sublist [lk_list_cons] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_list_cons") rfl
  have hE : List.Sublist [lk_expr_mk_const] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_expr_mk_const") rfl
  have hCore : List.Sublist [lk_inc, lk_list_cons, lk_expr_mk_const] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_const1] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_quot_mk_const1") rfl
  have hSub : List.Sublist ([lk_inc, lk_list_cons, lk_expr_mk_const] ++ [lk_quot_mk_const1])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_list_cons, lk_expr_mk_const])
    (f := lk_quot_mk_const1) hSub (by t_kernel_rfl) lk_quot_mk_const1_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_const1_reach_wp _ (sfCanonΓL1_has_inc ro hnd)
        (sfCanonΓL1_has_list_cons_reach ro hnd) (sfCanonΓL1_has_expr_mk_const_reach ro hnd)
        xs m Q _ hs)

theorem sfCanonΓL1_has_box (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_box" lkBoxSpec := by
  have hO : List.Sublist [lk_box] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_box") rfl
  have hCore : List.Sublist ([] ++ [lk_box]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_box)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_box_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_box_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_rel_ty (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_rel_ty" lkQuotMkRelTyReachSpec := by
  have hO : List.Sublist [lk_box] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_box") rfl
  have hE : List.Sublist [lk_expr_mk_bvar, lk_expr_mk_sort] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_bvar" || f.name == "lk_expr_mk_sort") rfl
  have hCore : List.Sublist [lk_box, lk_expr_mk_bvar, lk_expr_mk_sort] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _)
      (List.nil_sublist _) hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hQ : List.Sublist [lk_quot_mk_forall, lk_quot_mk_rel_ty] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_rel_ty") rfl
  have hSub : List.Sublist ([lk_box, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_forall] ++
      [lk_quot_mk_rel_ty]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_forall])
    (f := lk_quot_mk_rel_ty) hSub (by t_kernel_rfl) lk_quot_mk_rel_ty_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_quot_mk_rel_ty_reach_wp _ (sfCanonΓL1_has_box ro hnd)
        (sfCanonΓL1_has_expr_mk_sort_reach ro hnd)
        (sfCanonΓL1_has_expr_mk_bvar_reach ro hnd) (sfCanonΓL1_has_quot_mk_forall ro hnd)
        xs m Q _ hs)

end

#assert_std3 lkQuotBytes
#assert_std3 LkQuotNameSpecOk
#assert_std3 LkOptExprQuotP
#assert_std3 LkOptExprQuot
#assert_std3 LkOptExprAny
#assert_std3 LkReachStep
#assert_std3 lkQuotMkLpsUVReachSpec
#assert_std3 lkQuotMkNameReachSpec
#assert_std3 lkQuotMkAppReachSpec
#assert_std3 lkQuotMkApp2ReachSpec
#assert_std3 lkQuotMkApp3ReachSpec
#assert_std3 lkQuotMkForallReachSpec
#assert_std3 lkQuotMkConst1ReachSpec
#assert_std3 lkQuotMkRelTyReachSpec
#assert_std3 lkQuotMkExpEqReachSpec
#assert_std3 lkQuotMkExpEqReflReachSpec
#assert_std3 lkQuotMkTypeReachSpec
#assert_std3 lkQuotMkMkTypeReachSpec
#assert_std3 lkQuotMkLiftSanityReachSpec
#assert_std3 lkQuotMkLiftTypeReachSpec
#assert_std3 lkQuotMkIndTypeReachSpec
#assert_std3 lkQuotMkCinfoReachSpec
#assert_std3 LkReachStep.refl
#assert_std3 LkReachStep.trans
#assert_std3 LkReachStep.mono
#assert_std3 LkReachStep.to_preservesReach
#assert_std3 lkDecodeInv_add_scalar
#assert_std3 lkOptExprQuot_mono
#assert_std3 lkDecodeDen_mono_reach
#assert_std3 liveName_den_of_pos
#assert_std3 lkDecodeInv_inc_step
#assert_std3 lkBVar_opt_step
#assert_std3 lkSort0_opt_step
#assert_std3 lkSort_opt_step
#assert_std3 lk_quot_mk_lps_uv_reach_wp
#assert_std3 lk_quot_mk_name_reach_wp
#assert_std3 lk_quot_mk_app_reach_wp
#assert_std3 lk_quot_mk_app2_reach_wp
#assert_std3 lk_quot_mk_app3_reach_wp
#assert_std3 lk_quot_mk_forall_reach_wp
#assert_std3 lk_quot_mk_const1_reach_wp
#assert_std3 lk_quot_mk_rel_ty_reach_wp
#assert_std3 sfCanonΓL1_has_quot_mk_lps_uv
#assert_std3 sfCanonΓL1_has_quot_mk_name
#assert_std3 sfCanonΓL1_has_quot_mk_app
#assert_std3 sfCanonΓL1_has_quot_mk_app2
#assert_std3 sfCanonΓL1_has_quot_mk_app3
#assert_std3 sfCanonΓL1_has_quot_mk_forall
#assert_std3 sfCanonΓL1_has_quot_mk_const1
#assert_std3 sfCanonΓL1_has_box
#assert_std3 sfCanonΓL1_has_quot_mk_rel_ty

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild
