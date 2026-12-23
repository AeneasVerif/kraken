/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` State Predicates & `v2HeapInv` Core Combinators
(`SingleFile/UnivV2SimpleIndSafeState`)

Lightweight, architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct
`#assert_std3`, **ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) state layer for all
`32` functions of `SimpleInductV2`:
1. Flat `LkSimpleIndSt` (`4952` B) spatial predicates (`v2IndStHdrMem`, `v2IndStCtxMem`,
   `v2IndStArrsMem`), `v2NoMDataHeap`, `v2EnvRecArityOk`, `v2BagOfArrPrefix`, `v2ShortStrBytes`;
2. Combined `M = 0` (`no_mdata`) + inclusive-MPZ (`≤ lkMaxMpzLimbs`) + reachable-strict-MPZ
   heap invariant `v2HeapInv H R` matching `SfTcMemSafeInvAtMemReachEx` 1-to-1 (`0` leaks!);
3. Reusable `v2HeapInv` step combinators (`strictSub`, `weaken`, `add_scalar`, `inc`, `dec`,
   `insert_fresh_steal`, `name_eq`, `expr_mk_app`, `name_mk_str`, `alloc_string`);
4. Pass-1 Plain 5-TC-entry contract `v2PlainTc5Safe` (plain `def`, `0` open structures, exact
   1-to-1 match with `sfMpzBoundLe_budgetApi_plain_7entries_rawExt`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeState

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Runtime.ProofsLeanObjDec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsData Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsCoreAlgName Core.ProofsReplaceUpdaters
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpBase (liveCtor_sep liveStrIn_to_lkStringMemAt)
open UnivTcCicEnvWpCtors (lkNameMkStrExtSpec lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_unpack_mh lkDecExtCoreSpec
  lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcInferCoreWpRc (LkHeapNoDanglingH)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivAlgExprWpBase (rcAddList)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach LkHeapStrictSub lkHeapReachPart)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc lkAlgLe_add_scalar lkAlgLe_weaken_R
  lkAlgLe_insert_fresh_steal lkTwoZoneExt_name_eq_sub lkHeapMpzBoundWfOnReach_of_sub_newClosed)
open UnivMpzBoundLePin (lkAlgLe_dec)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeState leaked arch imports: {arch.toList}"

public section

/-! ## 1. Flat `LkSimpleIndSt` (`4952` B) Spatial Predicates & Heap Helpers -/

/-- `M = 0` (`no_mdata`) predicate matching `SfTcMemSafeCfg.M = 0` (`MR 121`). -/
@[expose] def v2NoMDataHeap (H : LkHeapMap) : Prop :=
  ∀ p e, LiveExprIn H p e → lkMDataDepth e = 0 ∧ LkExprEmptyMData e

/-- Recursor arity `< 2^64` across all live recursors in `envData` (matching `SfTcMemSafeCfg`). -/
@[expose] def v2EnvRecArityOk (st : DecodeSt) (envData : LkDecodeEnvData) : Prop :=
  ∀ (s : LkEnvSlot) (rv : LkRecursorVal),
    s ∈ envData.slots → (s.state &&& 3#64) = 1#64 → LiveCInfoIn st.1 s.cinfo (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64

/-- Header slice (`0..167`, `168` B) of `LkSimpleIndSt`. -/
@[expose] def v2IndStHdrMem (p : BitVec 64)
    (rt pool env tcSt hooks lparams nparams indType indName origTy ctors nctors levels indConst
      resLvl elimLvl recNm : BitVec 64)
    (isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32) : Mem 64 → Prop :=
  cell64 p rt ⋆ cell64 (p + 8#64) pool ⋆ cell64 (p + 16#64) env ⋆
  cell64 (p + 24#64) tcSt ⋆ cell64 (p + 32#64) hooks ⋆ cell64 (p + 40#64) lparams ⋆
  cell64 (p + 48#64) nparams ⋆ cell64 (p + 56#64) indType ⋆ cell64 (p + 64#64) indName ⋆
  cell64 (p + 72#64) origTy ⋆ cell64 (p + 80#64) ctors ⋆ cell64 (p + 88#64) nctors ⋆
  cell64 (p + 96#64) levels ⋆ cell64 (p + 104#64) indConst ⋆ cell64 (p + 112#64) resLvl ⋆
  cell64 (p + 120#64) elimLvl ⋆ cell64 (p + 128#64) recNm ⋆
  cell (t := i32) (p + 136#64) isNz ⋆ cell (t := i32) (p + 140#64) isImp ⋆
  cell (t := i32) (p + 144#64) isK ⋆ cell (t := i32) (p + 148#64) hasPrj ⋆
  cell (t := i32) (p + 152#64) hasEta ⋆ cell (t := i32) (p + 156#64) hasLE ⋆
  cell (t := i32) (p + 160#64) isRec ⋆ cell (t := i32) (p + 164#64) tmpErr

/-- Local context, name generator, & counters slice (`168..271`, `104` B) of `LkSimpleIndSt`. -/
@[expose] def v2IndStCtxMem (p : BitVec 64)
    (lh ln lp ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64) :
    Mem 64 → Prop :=
  sfLocalCtxMem (p + 168#64) lh ln lp ⋆ sfNameGenMem (p + 192#64) ngPfx ngIdx ⋆
  cell64 (p + 208#64) nPInit ⋆ cell64 (p + 216#64) nIdx ⋆ cell64 (p + 224#64) nIdxInit ⋆
  cell64 (p + 232#64) mMaj ⋆ cell64 (p + 240#64) mC ⋆ cell64 (p + 248#64) nMin ⋆
  cell64 (p + 256#64) nAdd ⋆ cell64 (p + 264#64) tmpFv

/-- Fixed-capacity arrays + embedded `tc_ctx` (`272..4951`, `4680` B) of `LkSimpleIndSt`. -/
@[expose] def v2IndStArrsMem (p : BitVec 64)
    (params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr :
      List (BitVec 64))
    (tcSt : BitVec 64) : Mem 64 → Prop :=
  array64 (p + 272#64) params ⋆ array64 (p + 400#64) indices ⋆
  array64 (p + 528#64) minors ⋆ array64 (p + 1040#64) added ⋆
  array64 (p + 1584#64) seenCtors ⋆ array64 (p + 2096#64) tmpArgs ⋆
  array64 (p + 2352#64) tmpIdxs ⋆ array64 (p + 2480#64) uIdxs ⋆
  array64 (p + 2608#64) bU ⋆ array64 (p + 3120#64) uVec ⋆
  array64 (p + 3632#64) vVec ⋆ array64 (p + 4144#64) xs ⋆
  array64 (p + 4400#64) rulesArr ⋆
  sfCtxMem (p + 4912#64) tcSt 0#64 64#64 128#64 0#32 0#32

/-- Optional pointer root bag (`0#64 ↦ bagEmpty`, `p ≠ 0#64 ↦ bagSingle p`). -/
@[expose] def v2BagOfOptPtr (p : BitVec 64) : Bag :=
  if p = 0#64 then bagEmpty else bagSingle p

/-- Combined TC temporary root bag (`lctx.head`, `diag.{e1,e2,name}`). -/
@[expose] def v2BagOfTcTmp (lh de1 de2 dnm : BitVec 64) : Bag :=
  bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr de1) (bagAdd (v2BagOfOptPtr de2) (v2BagOfOptPtr dnm)))

/-- Sum of `v2BagOfOptPtr` over the first `n` elements of a `List (BitVec 64)`. -/
@[expose] def v2BagOfArrPrefix : Nat → List (BitVec 64) → Bag
  | 0, _ => bagEmpty
  | _, [] => bagEmpty
  | k + 1, x :: xs => bagAdd (v2BagOfOptPtr x) (v2BagOfArrPrefix k xs)

/-- Little-endian byte list extracted by `lk_v2_ind_mk_short_str(rt, w_le, len)`. -/
@[expose] def v2ShortStrBytes (w : BitVec 64) : Nat → List UInt8
  | 0 => []
  | k + 1 => v2ShortStrBytes w k ++ [((w >>> (k * 8)).setWidth 8).toNat.toUInt8]

/-- Clamped Option-B TC budget (`max_rd ∈ [1, 64]`, `fuel ∈ [1, 128]`). -/
@[expose] def v2ClampMaxRd (mrd : BitVec 64) : BitVec 64 :=
  if mrd = 0#64 ∨ 64 < mrd.toNat then 64#64 else mrd

@[expose] def v2ClampFuel (fl : BitVec 64) : BitVec 64 :=
  if fl = 0#64 ∨ 128 < fl.toNat then 128#64 else fl

theorem v2ClampFuel_le_128 (fl : BitVec 64) : (v2ClampFuel fl).toNat ≤ 128 := by
  unfold v2ClampFuel
  by_cases h : fl = 0#64 ∨ 128 < fl.toNat
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]; have ⟨_, hle⟩ := not_or.mp h; omega

/-! ## 2. `v2HeapInv`: `M = 0` + Inclusive/Reachable-Strict MPZ Heap Invariant & Combinators -/

/-- Combined `M = 0` (`no_mdata`), inclusive-MPZ (`≤ lkMaxMpzLimbs`), reachable-strict-MPZ
(`LkHeapMpzBoundWfOnReach`) heap invariant matching `SfTcMemSafeInvAtMemReachEx` 1-to-1! -/
@[expose] def v2HeapInv (H : LkHeapMap) (R : BitVec 64 → Nat) : Prop :=
  LkAlgHeapInvLe 0 H R ∧ LkHeapMpzBoundWfOnReach H (rcSupp R)

/-- Canonical `LkHeapStrictSub` witness extracted from `v2HeapInv H R`. -/
theorem v2HeapInv_strictSub {H : LkHeapMap} {R : BitVec 64 → Nat} (h : v2HeapInv H R) :
    LkHeapStrictSub (lkHeapReachPart H (rcSupp R)) H (rcSupp R) := by
  refine ⟨fun p o hp => ?_, fun p o a s d ls c hp hpay => ?_,
    fun q o hq c hed oc hoc => ?_, fun p o hr hp => ?_⟩
  · unfold lkHeapReachPart at hp; split at hp; exact hp; cases hp
  · unfold lkHeapReachPart at hp; split at hp
    · exact h.2.2 p o a s d ls c ‹_› hp hpay
    · cases hp
  · unfold lkHeapReachPart at hq ⊢; split at hq
    · rw [ite_eq_left (TwoZoneReach.step ‹_› hed)]; exact hoc
    · cases hq
  · unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hp

/-- Exact `v2HeapInv` weakening along `R1 ≤ R2`. -/
theorem v2HeapInv_weaken {H : LkHeapMap} {R1 R2 : BitVec 64 → Nat}
    (hle : ∀ p, R1 p ≤ R2 p) (h : v2HeapInv H R2) : v2HeapInv H R1 :=
  ⟨lkAlgLe_weaken_R hle h.1, ⟨h.2.1, fun p o a s d ls c hr hp hpay =>
    h.2.2 p o a s d ls c (heapReach_mono_roots (fun q hq => Nat.lt_of_lt_of_le hq (hle q)) hr)
      hp hpay⟩⟩

/-- Adding a tagged scalar or `0#64` to `R` preserves `v2HeapInv`. -/
theorem v2HeapInv_add_scalar {H : LkHeapMap} {R : BitVec 64 → Nat} {s : BitVec 64}
    (h : v2HeapInv H R) (hs : s = 0#64 ∨ isTaggedScalar s = true) : v2HeapInv H (rcAdd1 R s) := by
  refine ⟨lkAlgLe_add_scalar hs h.1, ⟨h.2.1, fun p o a s1 d ls c hr hp hpay => ?_⟩⟩
  have hr0 : HeapReach H (rcSupp R) p := by
    have hnotS : ∀ q, HeapReach H (rcSupp (rcAdd1 R s)) q → (∃ oq, H q = some oq) →
        HeapReach H (rcSupp R) q := by
      intro q hq
      induction hq with
      | @root r hrR =>
        intro ⟨or, hor⟩
        have hrs : r ≠ s := fun heq => by
          subst heq; rcases hs with rfl | hsc
          · exact (h.1.1 0#64 or hor).1 rfl
          · rw [(h.1.1 r or hor).2] at hsc; cases hsc
        exact TwoZoneReach.root (by
          unfold rcSupp rcAdd1 at hrR; rw [ite_eq_right hrs] at hrR; exact hrR)
      | @step x y hx hed ih =>
        intro _
        have hxObj : ∃ ox, H x = some ox := by
          rcases hed with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
            ⟨_, ⟨_, _, ⟨ox, _, hox, _⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
          · exact ⟨ox, hox⟩
          · cases hpe
          · exact ⟨ox, hox⟩
          · cases hpe
        exact TwoZoneReach.step (ih hxObj) hed
    exact hnotS p hr ⟨o, hp⟩
  exact h.2.2 p o a s1 d ls c hr0 hp hpay

/-- `lk_inc` step over `v2HeapInv H R` when `x` is already reachable from `rcSupp R`
(or scalar/`0#64`). -/
theorem v2HeapInv_inc {rt x : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : v2HeapInv H R) (hx : LkLiveObjAtH H x)
    (hxR : x = 0#64 ∨ isTaggedScalar x = true ∨ HeapReach H (rcSupp R) x)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ m', H ⊆_heap H.incAtN x 1 → v2HeapInv (H.incAtN x 1) (rcAdd1 R x) →
      (LkTwoZoneExtInv rt (H.incAtN x 1) LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    lkIncSpec (x, ()) m Q X :=
  lkAlgLe_inc h.1 hx hm fun m' hle hAlg' hm' => by
    refine hQ m' hle ⟨hAlg', lkHeapMpzBoundWfOnReach_of_sub_newClosed (v2HeapInv_strictSub h)
      hle hAlg'.2.2.2.2.1 (fun p o2 hp2 => Or.inl ?_) (fun z oz2 hnone hz2 _ _ _ _ => ?_)
      (fun q o1 hqR hqo1 => ?_)⟩ hm'
    · unfold LkHeapMap.incAtN at hp2; cases hxH : H x with
      | none => rw [hxH] at hp2; exact ⟨o2, hp2, rfl⟩
      | some ox =>
        rw [hxH] at hp2; by_cases hpx : p = x
        · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp2
          subst hp2; exact ⟨ox, hxH, rfl⟩
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp2; exact ⟨o2, hp2, rfl⟩
    · exfalso; unfold LkHeapMap.incAtN at hz2; cases hxH : H x with
      | none => rw [hxH] at hz2; dsimp only at hz2; rw [hnone] at hz2; cases hz2
      | some ox =>
        rw [hxH] at hz2; dsimp only at hz2; by_cases hzx : z = x
        · subst hzx; rw [hxH] at hnone; cases hnone
        · simp only [LkHeapMap.insert, hzx, ↓reduceIte] at hz2; rw [hnone] at hz2; cases hz2
    · unfold lkHeapReachPart
      have hrq : HeapReach H (rcSupp R) q := by
        by_cases hqx : q = x
        · subst hqx; rcases hxR with rfl | hsc | hr
          · exact False.elim ((h.1.1 0#64 o1 hqo1).1 rfl)
          · rw [(h.1.1 q o1 hqo1).2] at hsc; cases hsc
          · exact hr
        · unfold rcSupp rcAdd1 at hqR; rw [ite_eq_right hqx] at hqR
          exact TwoZoneReach.root hqR
      rw [ite_eq_left hrq]; exact hqo1

/-- Unconditional OOM-safe `lk_dec` step over `v2HeapInv H (rcAdd1 R o)`. -/
theorem v2HeapInv_dec {rt o : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F) (h : v2HeapInv H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      v2HeapInv H' R → (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X :=
  lkAlgLe_dec hFr h.1 hm fun r H' m' hle hsub hAlg' hm' => by
    have hWfPay : ∀ q o0, H q = some o0 → o0.pay.Wf o0.hdr o0.cap := by
      rcases sep_pure_l.mp hm with ⟨_, hm1⟩
      obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hm1 :
        (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
      exact fun q o0 hq => (w.objWf q o0 (Or.inl hq)).2.2.2.2.2.1
    have hReachBack : ∀ q, HeapReach H' (rcSupp R) q → HeapReach H (rcSupp (rcAdd1 R o)) q := by
      intro q hq
      induction hq with
      | root hr =>
        exact TwoZoneReach.root (by unfold rcSupp at hr ⊢; unfold rcAdd1; split <;> omega)
      | @step x y hx hed ih =>
        refine TwoZoneReach.step ih ?_
        rcases hed with ⟨_, objs, sc, ⟨hx0, hns, ⟨ox', hox', _, _, hpay'⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
          ⟨es, ⟨hx0, hns, ⟨ox', ac, hox', _, hpay'⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
        · obtain ⟨o0, ho0, hpe⟩ := hsub x ox' hox'
          have hpay0 : o0.pay = .ctor objs sc := hpe.symm.trans hpay'
          have hwf0 := hWfPay x o0 ho0; rw [hpay0] at hwf0
          exact Or.inl ⟨o0.hdr.tag.toNat, objs, sc,
            ⟨hx0, hns, Or.inl ⟨o0, ho0, rfl, hwf0.2.1, hpay0⟩⟩, hmem⟩
        · cases hpe
        · obtain ⟨o0, ho0, hpe⟩ := hsub x ox' hox'
          have hpay0 : o0.pay = .array ac es := hpe.symm.trans hpay'
          have hwf0 := hWfPay x o0 ho0; rw [hpay0] at hwf0
          exact Or.inr ⟨es, ⟨hx0, hns, Or.inl ⟨o0, ac, ho0, hwf0.1, hpay0⟩⟩, hmem⟩
        · cases hpe
    refine hQ r H' m' hle hsub ⟨hAlg', hAlg'.2.2.2.2.1, fun p o' a s d ls c hr' hp' hpay' => ?_⟩ hm'
    obtain ⟨o0, ho0, hpe⟩ := hsub p o' hp'
    exact h.2.2 p o0 a s d ls c (hReachBack p hr') ho0 (hpe.symm.trans hpay')

/-- Insert a fresh non-MPZ `rc = 1` object `eo` stealing `cs` from `v2HeapInv H (rcAddList R cs)`.
-/
theorem v2HeapInv_insert_fresh_steal {H : LkHeapMap} {R : BitVec 64 → Nat}
    {cs : List (BitVec 64)} {p : BitVec 64} {eo : LkHeapObj}
    (h : v2HeapInv H (rcAddList R cs))
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) (hfresh : H p = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = cs)
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c) (hcsEo : LkObjCsSzWf eo)
    (hchLive : ∀ c ∈ cs, LkLiveObjAtH H c)
    (hMdAtP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e) :
    H ⊆_heap H.insert p eo ∧ v2HeapInv (H.insert p eo) (rcAdd1 R p) := by
  have ⟨hle, hAlg'⟩ := lkAlgLe_insert_fresh_steal h.1 hp0 hns hfresh hrc1 hch hnm hcsEo
    hchLive hMdAtP
  refine ⟨hle, hAlg', lkHeapMpzBoundWfOnReach_of_sub_newClosed (v2HeapInv_strictSub h)
    hle hAlg'.2.2.2.2.1 (fun q o2 hq2 => ?_) (fun x ox2 hxN hx2 y oy1 hyMem hy1 => ?_)
    (fun q o1 hqR hqo1 => ?_)⟩
  · by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq2
      subst hq2; exact Or.inr hnm
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq2; exact Or.inl ⟨o2, hq2, rfl⟩
  · have hxp : x = p := Classical.byContradiction fun hne => by
      simp only [LkHeapMap.insert, hne, ↓reduceIte] at hx2; rw [hxN] at hx2; cases hx2
    subst hxp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx2; subst hx2
    rw [hch] at hyMem
    unfold lkHeapReachPart
    have hyPos : 0 < rcAddList R cs y := by
      clear h hle hAlg' hy1 hchLive hMdAtP hch hrc1 hfresh hp0 hns hnm hcsEo
      induction cs with
      | nil => cases hyMem
      | cons c cs' ih =>
        simp only [List.mem_cons] at hyMem
        rw [UnivAlgExprWpBase.rcAddList_cons]
        rcases hyMem with rfl | hm
        · unfold rcAdd1; simp
        · have := ih hm; unfold rcAdd1; split <;> omega
    rw [ite_eq_left (TwoZoneReach.root hyPos)]; exact hy1
  · have hqp : q ≠ p := fun heq => by subst heq; rw [hfresh] at hqo1; cases hqo1
    unfold rcSupp rcAdd1 at hqR; rw [ite_eq_right hqp] at hqR
    unfold lkHeapReachPart
    have hqPos : 0 < rcAddList R cs q :=
      Nat.lt_of_lt_of_le hqR (UnivAlgExprWpBase.rcAddList_ge_base R cs q)
    rw [ite_eq_left (TwoZoneReach.root hqPos)]; exact hqo1

/-- Any `LiveExprIn (H.insert s eo) q e` with `q ≠ s` and `s ∉ dom(H)` is already `LiveExprIn H q
e`. -/
theorem v2_liveExpr_insert_back {H : LkHeapMap} {s : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDanglingH H) (hnone : H s = none) (hs0 : s ≠ 0#64)
    (hsNs : isTaggedScalar s = false) {q : BitVec 64} {e : LkExpr}
    (hqs : q ≠ s) (he : LiveExprIn (H.insert s eo) q e) : LiveExprIn H q e := by
  have hSubBack : LkHeapLeOn (fun x => x ≠ s) (H.insert s eo) H := fun x ox hxne hxo => by
    simp only [LkHeapMap.insert, hxne, ↓reduceIte] at hxo
    exact ⟨ox, hxo, rfl, rfl, rfl, rfl⟩
  have hclBack : HeapClosed (H.insert s eo) (fun x => x ≠ s) := by
    intro x y hxne hedge hyEq; subst hyEq
    rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpayx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
      ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpayx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
    · simp only [LkHeapMap.insert, hxne, ↓reduceIte] at hox
      rcases hnd x ox hox y (by rw [hpayx]; exact hmem) with h0 | hsc | ⟨os, hos⟩
      · exact hs0 h0
      · rw [hsNs] at hsc; cases hsc
      · rw [hnone] at hos; cases hos
    · cases hpe
    · simp only [LkHeapMap.insert, hxne, ↓reduceIte] at hox
      rcases hnd x ox hox y (by rw [hpayx]; exact hmem) with h0 | hsc | ⟨os, hos⟩
      · exact hs0 h0
      · rw [hsNs] at hsc; cases hsc
      · rw [hnone] at hos; cases hos
    · cases hpe
  exact liveExprIn_mono_on hSubBack hclBack hqs he

/-- Extract `lkExprObjDataAt e hdr eE.data m` from `LkLiveHeapInv rt H m` + `LiveExprIn H e eE`. -/
theorem v2_liveExpr_objDataAt {rt e : BitVec 64} {H : LkHeapMap} {eE : LkExpr}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eE) :
    ∃ hdr : LeanObjHdr, lkExprObjDataAt e hdr eE.data m := by
  have mk : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      sc.take 8 = scalarToBytes i64 eE.data → sc.length < 2 ^ 64 →
      ∃ hdr : LeanObjHdr, lkExprObjDataAt e hdr eE.data m := by
    intro tag objs sc hc htake hscLt
    obtain ⟨hdr, R0, _, hoth, _, hm⟩ := liveCtor_sep hinv hc
    have hsb8 : (scalarToBytes i64 eE.data).length = 8 := by rw [scalarToBytes_length]; rfl
    have hsplit : sc = scalarToBytes i64 eE.data ++ sc.drop 8 := by
      rw [← htake]; exact (List.take_append_drop 8 sc).symm
    have htotLe : (scalarToBytes i64 eE.data ++ sc.drop 8).length ≤ 2 ^ 64 := by
      rw [List.length_append, hsb8, List.length_drop]; omega
    rw [hsplit] at hm
    rw [bytes_append_split (e + BitVec.ofNat 64 (8 + objs.length * 8))
      (scalarToBytes i64 eE.data) (sc.drop 8) 8 hsb8 htotLe] at hm
    have hoff : e + BitVec.ofNat 64 (8 + objs.length * 8) =
        e + 8#64 + (hdr.other.setWidth 64 <<< 3) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      have hlen256 : objs.length < 256 := hoth ▸ hdr.other.isLt
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        Nat.shiftLeft_eq, hoth, show 2 ^ 3 = 8 from rfl,
        show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega : objs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : objs.length * 8 < 2 ^ 64)]
    have hcell : bytes (e + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 eE.data) =
        cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) eE.data := by rw [hoff]; rfl
    rw [hcell] at hm; exact ⟨hdr, _, by fperm hm⟩
  have htakeSelf : (scalarToBytes i64 eE.data).take 8 = scalarToBytes i64 eE.data := by
    have h8 : (scalarToBytes i64 eE.data).length = 8 := by rw [scalarToBytes_length]; rfl
    rw [← h8]; exact List.take_length
  have hlen8 : (scalarToBytes i64 eE.data).length < 2 ^ 64 := by
    rw [scalarToBytes_length]; decide
  have htakeApp : ∀ b : UInt8,
      (scalarToBytes i64 eE.data ++ [b]).take 8 = scalarToBytes i64 eE.data := fun b => by
    have h8 : (scalarToBytes i64 eE.data).length = 8 := by rw [scalarToBytes_length]; rfl
    rw [List.take_append_of_le_length (by omega), ← h8, List.take_length]
  have hlen9 : ∀ b : UInt8, (scalarToBytes i64 eE.data ++ [b]).length < 2 ^ 64 := fun b => by
    have h8 : (scalarToBytes i64 eE.data).length = 8 := by rw [scalarToBytes_length]; rfl
    rw [List.length_append, h8, List.length_singleton]; decide
  cases eE with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact mk hc htakeSelf hlen8
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact mk hc htakeSelf hlen8
  | lam _ _ _ bi | forallE _ _ _ bi =>
    rcases he with ⟨_, _, _, hc, _⟩; exact mk hc (htakeApp (UInt8.ofBitVec bi.toU8)) (hlen9 _)
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact mk hc htakeSelf hlen8
  | letE _ _ _ _ nd =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact mk hc (htakeApp (if nd then 1 else 0)) (hlen9 _)

private theorem v2_bytes_scalar64 (p v : BitVec 64) :
    bytes p (scalarToBytes i64 v) = cell64 p v := rfl

/-- Extract `lkNameHashAt p nm.hash m` from `LkLiveHeapInv rt H m` + `LiveNameIn H p nm`. -/
theorem v2_liveName_hashAt {rt p : BitVec 64} {H : LkHeapMap} {nm : LkName} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H p nm) : lkNameHashAt p nm.hash m := by
  cases nm with
  | anonymous =>
    rw [hnm]; unfold lkNameHashAt; simp [isTaggedScalar]; rfl
  | str pre bs =>
    rcases hnm with ⟨a, b, hc, _, _⟩
    obtain ⟨_, _, _, _, _, hm⟩ := liveCtor_sep hinv hc
    unfold lkNameHashAt; rw [hc.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h24 : BitVec.ofNat 64 (8 + [a, b].length * 8) = 24#64 := rfl
    rw [h24, v2_bytes_scalar64] at hm
    exact ⟨_, by fperm hm⟩
  | num pre k =>
    rcases hnm with ⟨a, b, hc, _, _⟩
    obtain ⟨_, _, _, _, _, hm⟩ := liveCtor_sep hinv hc
    unfold lkNameHashAt; rw [hc.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h24 : BitVec.ofNat 64 (8 + [a, b].length * 8) = 24#64 := rfl
    rw [h24, v2_bytes_scalar64] at hm
    exact ⟨_, by fperm hm⟩

/-- Exact `lk_name_eq` step on `v2HeapInv H R` for reachable names `a, b`. -/
theorem v2HeapInv_name_eq_step {rt pool a b : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {na nb : LkName} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : v2HeapInv H R) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveNameIn H a na) (haR : HeapReach H (rcSupp R) a)
    (hb : LiveNameIn H b nb) (hbR : HeapReach H (rcSupp R) b)
    (hQ : Q (if na == nb then 1#32 else 0#32, ()) m) :
    lkNameEqSpec (pool, a, b, ()) m Q X := by
  have hSub := v2HeapInv_strictSub h
  have hSubBack : LkHeapLeOn (HeapReach H (rcSupp R)) H (lkHeapReachPart H (rcSupp R)) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hcl : HeapClosed H (HeapReach H (rcSupp R)) := fun _ _ hx he => TwoZoneReach.step hx he
  exact lkTwoZoneExt_name_eq_sub h.1.1 hSub hm
    (liveNameIn_mono_on hSubBack hcl haR ha) (liveNameIn_mono_on hSubBack hcl hbR hb) hQ

private theorem v2_ctor2_u64_pay_eq (p a b w : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a, b] (scalarToBytes i64 w)).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b ⋆ cell64 (p + 24#64) w ⋆
       region (p + 32#64) (cap - 32)) := by
  funext m0; apply propext
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp]
  have hsc : bytes (p + 24#64) (scalarToBytes i64 w) = cell64 (p + 24#64) w := rfl
  have ha1 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + BitVec.ofNat 64 (8 + [a, b].length * 8) = p + 24#64 := rfl
  have ha3 : p + BitVec.ofNat 64 (8 + [a, b].length * 8 + (scalarToBytes i64 w).length) =
      p + 32#64 := by rw [show [a, b].length = 2 from rfl, scalarToBytes_length]; rfl
  have hs1 : 8 + [a, b].length * 8 + (scalarToBytes i64 w).length = 32 := by
    rw [show [a, b].length = 2 from rfl, scalarToBytes_length]; rfl
  rw [ha1, ha2, ha3, hs1, hsc]

/-- Exact `lk_expr_mk_app` step over `v2HeapInv H (rcAdd1 (rcAdd1 R fnP) argP)`. -/
theorem v2HeapInv_expr_mk_app_step {rt fnP argP : BitVec 64} {fnE argE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F)
    (h : v2HeapInv H (rcAdd1 (rcAdd1 R fnP) argP))
    (hfn : LiveExprIn H fnP fnE) (harg : LiveExprIn H argP argE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m',
      ((r = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        v2HeapInv H' R ∧ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (r ≠ 0#64 ∧ H ⊆_heap H' ∧ H r = none ∧
        v2HeapInv H' (rcAdd1 R r) ∧ LiveExprIn H' r (.app fnE argE) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (r, ()) m') :
    lkExprMkAppExtSpec (rt, fnP, argP, ()) m Q X := by
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm h.1.2.2.2.2.2.1
  obtain ⟨fHdr, hmF⟩ := v2_liveExpr_objDataAt hinvL hfn
  obtain ⟨aHdr, hmA⟩ := v2_liveExpr_objDataAt hinvL harg
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨fHdr, aHdr, fnE.data, argE.data, regs, live, rm, R0, hmF, hmA, hmU,
    fun m1 _ hm1' => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1'
    have hSwap : rcAdd1 (rcAdd1 R fnP) argP = rcAdd1 (rcAdd1 R argP) fnP := by
      clear h hinvL hmF hmA hmU hKeep hIns hm1' hm1TZ hQ
      funext q; unfold rcAdd1; split <;> split <;> omega
    refine v2HeapInv_dec hExtFr (hSwap ▸ h) hm1TZ fun _ H1 m2 hle1 _ h1 hm2 => ?_
    refine v2HeapInv_dec hExtFr h1 hm2 fun _ H2 m3 hle2 _ h2 hm3 => ?_
    have hle1R : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti fun q hq => heapReach_mono_roots
        (fun x hx => by unfold rcSupp at hx ⊢; unfold rcAdd1; split <;> omega) hq
    exact hQ 0#64 H2 m3 (Or.inl ⟨rfl, lkHeapLeOn_reach_trans hle1R hle2, h2, hm3⟩)
  · rcases hres with ⟨regs', cap, hgeom, hp0, hpAl, hpNs, hcap32, hcapEq, hpLiveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    let eo : LkHeapObj := {
      hdr := lkMkCtorHdr 5 2 8, cap := cap,
      pay := .ctor [fnP, argP] (scalarToBytes i64 (LkExpr.app fnE argE).data) }
    have hwfEo : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
      rw [scalarToBytes_length, show [fnP, argP].length = 2 from rfl]
      exact ⟨by decide, by decide, by decide, by omega, hcapLt⟩
    have hcsEo : LkObjCsSzWf eo := fun os sc hp => by
      dsimp only [eo] at hp; cases hp
      dsimp only [eo]; rw [scalarToBytes_length, show [fnP, argP].length = 2 from rfl,
        show (lkMkCtorHdr 5 2 8).csSz.toNat = 32 by decide]
      exact ⟨by decide, by omega⟩
    have hdataEq : lkExprMkAppData fnE.data argE.data = (LkExpr.app fnE argE).data := rfl
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [v2_ctor2_u64_pay_eq, ← hdataEq]; fperm hm'
    obtain ⟨hHnone, hmTZ'⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (show (lkMkCtorHdr 5 2 8).rc ≠ 0#32 by decide) hpLiveNone hwfEo rfl hm1Pay
    have hRlist : rcAddList R [fnP, argP] = rcAdd1 (rcAdd1 R fnP) argP := by
      clear h hinvL hmF hmA hmU hKeep hIns hm' hm1Pay hmTZ' hQ
      funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> omega
    have hfnL : LkLiveObjAtH H fnP :=
      h.1.2.2.2.2.2.2.2 fnP (by
        clear hinvL hmF hmA hmU hKeep hIns hm' hm1Pay hmTZ' hQ
        unfold rcSupp rcAdd1; simp; omega)
    have hargL : LkLiveObjAtH H argP :=
      h.1.2.2.2.2.2.2.2 argP (by
        clear hinvL hmF hmA hmU hKeep hIns hm' hm1Pay hmTZ' hQ
        unfold rcSupp rcAdd1; simp)
    have hMdP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
      intro e he
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, ⟨_, _, ⟨ox, hox, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at ht
        · cases hpe
      | const _ _ | mdata _ _ =>
        rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at ht
        · cases hpe
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at ht
        · cases hpe
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at ht
        · cases hpe
      | app ef ea =>
        rcases he with ⟨fp, ap, ⟨_, _, ⟨ox, hox, _, _, hpayx⟩ | ⟨_, hpe, _⟩⟩, hfp, hap⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          dsimp only [eo] at hpayx; injection hpayx with hobs _
          injection hobs with hfEq haEq1; injection haEq1 with haEq _; subst hfEq; subst haEq
          have hfnNe : fnP ≠ p := fun heq => by
            subst heq; rcases hfnL with h0 | hsc | ⟨o0, ho0⟩
            · exact hp0 h0
            · rw [hpNs] at hsc; cases hsc
            · rw [hHnone] at ho0; cases ho0
          have hargNe : argP ≠ p := fun heq => by
            subst heq; rcases hargL with h0 | hsc | ⟨o0, ho0⟩
            · exact hp0 h0
            · rw [hpNs] at hsc; cases hsc
            · rw [hHnone] at ho0; cases ho0
          have hmf := h.1.2.2.1 fnP ef (v2_liveExpr_insert_back h.1.2.1 hHnone hp0 hpNs hfnNe hfp)
          have hma := h.1.2.2.1 argP ea (v2_liveExpr_insert_back h.1.2.1 hHnone hp0 hpNs hargNe hap)
          exact ⟨Nat.zero_le 0, ⟨hmf.2, hma.2⟩⟩
        · cases hpe
    have ⟨hle, hInv'⟩ := v2HeapInv_insert_fresh_steal (hRlist ▸ h) hp0 hpNs hHnone rfl rfl
      (fun _ _ _ _ _ h => by cases h) hcsEo (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact hfnL
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact hargL
          · cases hc2) hMdP
    have hAppLive : LiveExprIn (H.insert p eo) p (.app fnE argE) :=
      ⟨fnP, argP, ⟨hp0, hpNs, Or.inl ⟨eo, lkHeapMap_insert_self H p eo,
        by dsimp only [eo, lkMkCtorHdr]; decide, rfl, rfl⟩⟩,
        liveExprIn_mono hle hfn, liveExprIn_mono hle harg⟩
    exact hQ p (H.insert p eo) m' (Or.inr ⟨hp0, hle, hHnone, hInv', hAppLive, hmTZ'⟩)

/-- Exact `lk_name_mk_str` step over `v2HeapInv H (rcAdd1 (rcAdd1 R pre) s)`. -/
theorem v2HeapInv_name_mk_str_step {rt pre s : BitVec 64} {preN : LkName} {bs : List UInt8}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F)
    (h : v2HeapInv H (rcAdd1 (rcAdd1 R pre) s))
    (hpre : LiveNameIn H pre preN) (hs : LiveStrIn H s bs)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m',
      ((r = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        v2HeapInv H' R ∧ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (r ≠ 0#64 ∧ H ⊆_heap H' ∧ H r = none ∧
        v2HeapInv H' (rcAdd1 R r) ∧ LiveNameIn H' r (.str preN bs) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (r, ()) m') :
    lkNameMkStrExtSpec (rt, pre, s, ()) m Q X := by
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm h.1.2.2.2.2.2.1
  have hPreH : lkNameHashAt pre preN.hash m := v2_liveName_hashAt hinvL hpre
  have hStrM : lkStringMemAt s bs m := liveStrIn_to_lkStringMemAt hinvL hs
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨preN.hash, bs, regs, live, rm, R0, hPreH, hStrM, hmU,
    fun m1 _ hm1' => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1'
    have hSwap : rcAdd1 (rcAdd1 R pre) s = rcAdd1 (rcAdd1 R s) pre := by
      clear h hinvL hPreH hStrM hmU hKeep hIns hm1' hm1TZ hQ
      funext q; unfold rcAdd1; split <;> split <;> omega
    refine v2HeapInv_dec hExtFr (hSwap ▸ h) hm1TZ fun _ H1 m2 hle1 _ h1 hm2 => ?_
    refine v2HeapInv_dec hExtFr h1 hm2 fun _ H2 m3 hle2 _ h2 hm3 => ?_
    have hle1R : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti fun q hq => heapReach_mono_roots
        (fun x hx => by unfold rcSupp at hx ⊢; unfold rcAdd1; split <;> omega) hq
    exact hQ 0#64 H2 m3 (Or.inl ⟨rfl, lkHeapLeOn_reach_trans hle1R hle2, h2, hm3⟩)
  · rcases hres with ⟨regs', cap, hgeom, hp0, hpAl, hpNs, hcap32, hcapEq, hpLiveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    let eo : LkHeapObj := {
      hdr := lkMkCtorHdr 1 2 8, cap := cap,
      pay := .ctor [pre, s] (scalarToBytes i64 (LkName.str preN bs).hash) }
    have hwfEo : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
      rw [scalarToBytes_length, show [pre, s].length = 2 from rfl]
      exact ⟨by decide, by decide, by decide, by omega, hcapLt⟩
    have hcsEo : LkObjCsSzWf eo := fun os sc hp => by
      dsimp only [eo] at hp; cases hp
      dsimp only [eo]; rw [scalarToBytes_length, show [pre, s].length = 2 from rfl,
        show (lkMkCtorHdr 1 2 8).csSz.toNat = 32 by decide]
      exact ⟨by decide, by omega⟩
    have hHashEq : lkMixHash preN.hash (lkHashStrBytes bs 11#64) = (LkName.str preN bs).hash := rfl
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [v2_ctor2_u64_pay_eq, ← hHashEq]; fperm hm'
    obtain ⟨hHnone, hmTZ'⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (show (lkMkCtorHdr 1 2 8).rc ≠ 0#32 by decide) hpLiveNone hwfEo rfl hm1Pay
    have hRlist : rcAddList R [pre, s] = rcAdd1 (rcAdd1 R pre) s := by
      clear h hinvL hPreH hStrM hmU hKeep hIns hm' hm1Pay hmTZ' hQ
      funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> omega
    have hpreL : LkLiveObjAtH H pre :=
      h.1.2.2.2.2.2.2.2 pre (by
        clear hinvL hPreH hStrM hmU hKeep hIns hm' hm1Pay hmTZ' hQ
        unfold rcSupp rcAdd1; simp; omega)
    have hsL : LkLiveObjAtH H s :=
      h.1.2.2.2.2.2.2.2 s (by
        clear hinvL hPreH hStrM hmU hKeep hIns hm' hm1Pay hmTZ' hQ
        unfold rcSupp rcAdd1; simp)
    have hMdP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
      intro e he
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at hoth
        · cases hpe
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at ht
        · cases hpe
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at hoth
        · cases hpe
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · rw [lkHeapMap_insert_self] at hox; injection hox with hox; subst hox
          simp [eo, lkMkCtorHdr] at hoth
        · cases hpe
    have ⟨hle, hInv'⟩ := v2HeapInv_insert_fresh_steal (hRlist ▸ h) hp0 hpNs hHnone rfl rfl
      (fun _ _ _ _ _ h => by cases h) hcsEo (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact hpreL
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact hsL
          · cases hc2) hMdP
    have hNmLive : LiveNameIn (H.insert p eo) p (.str preN bs) :=
      ⟨pre, s, ⟨hp0, hpNs, Or.inl ⟨eo, lkHeapMap_insert_self H p eo,
        by dsimp only [eo, lkMkCtorHdr]; decide, rfl, rfl⟩⟩,
        liveNameIn_mono hle hpre, liveStrIn_mono hle hs⟩
    exact hQ p (H.insert p eo) m' (Or.inr ⟨hp0, hle, hHnone, hInv', hNmLive, hmTZ'⟩)

/-! ## 3. Pass-1 Plain 5-TC-Entry Contract (`v2PlainTc5Safe`, `0` Open Structures) -/

/-- Exact `LkTwoZoneExtInv` + `v2HeapInv` Pass-1 Plain 5-TC-entry memory-safety contract
(`hooks = 0#64`, `M = 0`, `fuel ≤ 128`, `0` leaks, arbitrary `d = lctxNodes.length`, arbitrary
`ext` raw allocations covering `tcRaw`, `stRaw`, `envRaw`, `envData.es`, `cs.bufLive`, and outer
caller buffers!), matching `sfMpzBoundLe_budgetApi_plain_7entries_rawExt` 1-to-1 with ZERO new
open `structure`s! -/
@[expose] def v2PlainTc5Safe (Γ : Env) (rt pool : BitVec 64) : Prop :=
  let pre := fun (H : LkHeapMap) (ext : AllocMap) (envRaw stRaw tcRaw lh ln mrd fuel : BitVec 64)
      (safety : BitVec 32) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxNodes : List (BitVec 64)) (rest : Bag) (F : Mem 64 → Prop) (m : Mem 64) =>
    rt ≠ 0#64 ∧ tcRaw ≠ 0#64 ∧ fuel.toNat ≤ 128 ∧
    sfSafeEnvInv (H, ext) envRaw envData ∧ sfSafeTcInv (H, ext) stRaw envRaw td ∧
    td.envVer = lkTcEnvVerTag envRaw envData.ver ∧ v2EnvRecArityOk (H, ext) envData ∧
    td.ngIdx.toNat ≤ 0xFFFFFFFF ∧ LiveLctxChainMemSafe H lctxNodes lh ∧
    v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))) ∧
    LkExtFramed ext
      (sfTcMem tcRaw stRaw lh ln pool safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F) ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
     sfTcMem tcRaw stRaw lh ln pool safety 0#32 0#64 0#64 mrd fuel
       0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
     td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F) m
  let postPtr := fun (H H' : LkHeapMap) (ext ext' : AllocMap) (envRaw stRaw tcRaw r : BitVec 64)
      (envData : LkDecodeEnvData) (rest : Bag) (F : Mem 64 → Prop) (m' : Mem 64) =>
    ∃ (lh' ln' lp' : BitVec 64) (ds' er' : BitVec 32) (lps' rd' mrd' fuel' : BitVec 64)
      (err' pad' : BitVec 32) (de1' de2' dnm' hooks' nms' : BitVec 64)
      (td' : LkDecodeTcStateData),
      LkDecodePreservesReach (H, ext) (H', ext') (bagAdd envData.bag rest)
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mF, F mF → q ∈ mF) ∧
      sfSafeEnvInv (H', ext') envRaw envData ∧ sfSafeTcInv (H', ext') stRaw envRaw td' ∧
      v2EnvRecArityOk (H', ext') envData ∧ td'.ngIdx.toNat ≤ 0xFFFFFFFF ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
        (bagAdd td'.bag (bagAdd envData.bag rest)))) ∧
      LkExtFramed ext'
        (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
           de1' de2' dnm' hooks' nms' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ envData.mem (H', ext') envRaw ⋆ F) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td'.mem (H', ext') stRaw rt pool envRaw ⋆ envData.mem (H', ext') envRaw ⋆ F) m'
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel e : BitVec 64}
      {safety : BitVec 32} {eE : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
      {Q : Post [i64]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F m →
    LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
    (∀ r H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw r envData rest F m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γ "lk_tc_whnf" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel e : BitVec 64}
      {safety : BitVec 32} {eE : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
      {Q : Post [i64]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F m →
    LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
    (∀ r H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw r envData rest F m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γ "lk_tc_infer" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel e lp : BitVec 64}
      {safety : BitVec 32} {eE : LkExpr} {lps : List LkName} {envData : LkDecodeEnvData}
      {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop}
      {m : Mem 64} {Q : Post [i64]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F m →
    LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
    LiveLpsIn H lp lps → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) lp →
    (∀ r H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw r envData rest F m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γ "lk_tc_check" [i64, i64, i64] [i64] (tcRaw, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel e s : BitVec 64}
      {safety : BitVec 32} {eE : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
      {Q : Post [i64]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F m →
    LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
    LkLiveObjAtH H s → (s = 0#64 ∨ HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s) →
    (∀ r H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw r envData rest F m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    Γ "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tcRaw, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel t s : BitVec 64}
      {safety : BitVec 32} {tE sE : LkExpr} {envData : LkDecodeEnvData}
      {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop}
      {m : Mem 64} {Q : Post [i32]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F m →
    LiveExprIn H t tE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) t →
    LiveExprIn H s sE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s →
    (∀ res H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw 0#64 envData rest F m' →
      Q (res, ()) m') →
    Γ "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tcRaw, t, s, ()) m Q (fun _ _ _ _ => False))

#assert_std3 v2NoMDataHeap
#assert_std3 v2EnvRecArityOk
#assert_std3 v2IndStHdrMem
#assert_std3 v2IndStCtxMem
#assert_std3 v2IndStArrsMem
#assert_std3 v2BagOfOptPtr
#assert_std3 v2BagOfTcTmp
#assert_std3 v2BagOfArrPrefix
#assert_std3 v2ShortStrBytes
#assert_std3 v2ClampMaxRd
#assert_std3 v2ClampFuel
#assert_std3 v2ClampFuel_le_128
#assert_std3 v2HeapInv
#assert_std3 v2HeapInv_strictSub
#assert_std3 v2HeapInv_weaken
#assert_std3 v2HeapInv_add_scalar
#assert_std3 v2HeapInv_inc
#assert_std3 v2HeapInv_dec
#assert_std3 v2HeapInv_insert_fresh_steal
#assert_std3 v2_liveExpr_insert_back
#assert_std3 v2_liveExpr_objDataAt
#assert_std3 v2_liveName_hashAt
#assert_std3 v2HeapInv_name_eq_step
#assert_std3 v2HeapInv_expr_mk_app_step
#assert_std3 v2HeapInv_name_mk_str_step
#assert_std3 v2PlainTc5Safe

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeState
