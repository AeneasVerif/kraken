/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictBase
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Polymorphic `instantiate_lparams`: Exact-RC `LkHeapPin` Level & Level-List WPs
(`SingleFile/UnivV2Tc4Part2PolyLevel`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) exact-RC `LkTwoZoneExtInv` +
`LkHeapPin` real compiled C0 WP proofs (`0` `LkBaseWorld`, `0` mocks, `0` `Env.override`):

1. **Realization Determinism & Structural Helpers:**
   - `liveLevelsIn_func`, `liveExprIn_bVarRangeBounded`, `lkLevel_isReduced_sub`,
     `lkList_map_substParams_eq_self`.
2. **Real Compiled `lk_level_instantiate.body` (`lkLevelInstantiatePinLeSpec`,
   `lk_level_instantiate_pin_le_wp`):**
   - Exact 3-word iterative DFS over `LkTwoZoneExtInv` + `LkAlgHeapInvLe`, tracking exact owned
     refcounts `lvlFramesOwned` across normal return, `unchanged` sharing, `lk_level_mk_succ`,
     `lk_level_mk_max`, `lk_level_mk_imax`, stack realloc, and zero-leak OOM cleanup (`LkHeapPin`).
3. **Real Compiled `lk_level_list_instantiate.body` (`lkLevelListInstantiatePinLeSpec`,
   `lk_level_list_instantiate_pin_le_wp`):**
   - Exact-RC length pass, element instantiation loop, `changed == 0` sharing path, backward
     `lk_list_cons` construction, and zero-leak OOM cleanup (`LkHeapPin`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyLevel

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (bytes64_append bytes_to_region_sep region_sep_unpack bytes_u64_push_split
   bytes_u64_push_merge bytes_u64_realloc_eq)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
  (bytes64_length_eq bytes64_split_word bytes64_merge_word)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
  (lkLevelMkSuccExtSpec lkListConsExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState (liveCtor_objTag)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp LiveFootprint liveFootprint_reach heapReach_mono_root heapReach_of_heapLeOn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH LiveLevelsIn liveLevelsIn_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps (lkAlgLe_inc lkAlgLe_weaken_R
  lkAlgLe_add_scalar)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin (lkPinBase_of_algLe lkAlgLe_dec_pin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats (LkNameNatsBound LkLevelNatsBound)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk (lkLevelMkMaxLeSpec
  lkLevelMkIMaxLeSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2PolyLevel leaked arch imports: {arch.toList}"

/-! ## 1. Public Specifications & Pure / Realization Helpers -/

public section

/-- Exact-RC `LkHeapPin`-preserving spec for `lk_level_instantiate` (`0` `LkBaseWorld`!). -/
@[expose] def lkLevelInstantiatePinLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u, ps, vs, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (lu : LkLevel) (lps : List LkName) (lvs : List LkLevel),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧
      LiveLevelIn H u lu ∧ LiveLpsIn H ps lps ∧ LiveLevelsIn H vs lvs ∧
      lu.DepthBounded ∧ (∀ v ∈ lvs, v.DepthBounded) ∧
      LkLevelNatsBound lu ∧ (∀ nm ∈ lps, LkNameNatsBound nm) ∧ (∀ v ∈ lvs, LkLevelNatsBound v) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ rL, LiveLevelIn H' r rL ∧ v2LevelInstRel lps lvs lu rL ∧
          rL.DepthBounded) → Q (r, ()) m'

/-- Exact-RC `LkHeapPin`-preserving spec for `lk_level_list_instantiate` (`0` `LkBaseWorld`!). -/
@[expose] def lkLevelListInstantiatePinLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, us, ps, vs, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (lus : List LkLevel) (lps : List LkName) (lvs : List LkLevel),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧
      LiveLevelsIn H us lus ∧ LiveLpsIn H ps lps ∧ LiveLevelsIn H vs lvs ∧
      (∀ u ∈ lus, u.DepthBounded ∧ LkLevelNatsBound u) ∧
      (∀ nm ∈ lps, LkNameNatsBound nm) ∧ (∀ v ∈ lvs, v.DepthBounded ∧ LkLevelNatsBound v) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ rLs, LiveLevelsIn H' r rLs ∧ v2LevelListInstRel lps lvs lus rLs ∧
          (∀ u ∈ rLs, u.DepthBounded)) → Q (r, ()) m'

/-- Functional determinism of `LiveLevelsIn` under `LkHeapWf`. -/
private theorem liveLevelsIn_func {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {us1 us2 : List LkLevel},
      LiveLevelsIn H p us1 → LiveLevelsIn H p us2 → us1 = us2
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h1, ⟨_, _, hc, _, _⟩ => by
    dsimp only [LiveLevelsIn, LkListRealizes] at h1; subst h1
    exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
  | _, _ :: _, [], ⟨_, _, hc, _, _⟩, h2 => by
    dsimp only [LiveLevelsIn, LkListRealizes] at h2; subst h2
    exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
  | _, _ :: _, _ :: _, ⟨_, _, hc1, hu1, ht1⟩, ⟨_, _, hc2, hu2, ht2⟩ => by
    rcases hc1.2.2 with ⟨_, ho1, _, _, hp1⟩ | ⟨_, hp1, _⟩
    · rcases hc2.2.2 with ⟨_, ho2, _, _, hp2⟩ | ⟨_, hp2, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2
        rw [liveLevelIn_func hwf hu1 hu2, liveLevelsIn_func hwf ht1 ht2]
      · cases hp2
    · cases hp1

/-- Every `LiveExprIn H p e` automatically satisfies `e.BVarRangeBounded`! -/
private theorem liveExprIn_bVarRangeBounded {H : LkHeapMap} :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → e.BVarRangeBounded
  | _, .bvar _, ⟨_, _, _, hlt⟩ => hlt
  | _, .fvar _, _ | _, .mvar _, _ | _, .lit _, _ => trivial
  | _, .sort _, ⟨_, _, _, hdb⟩ => hdb
  | _, .const _ _, ⟨_, _, _, _, _, hdb⟩ => hdb
  | _, .app _ _, ⟨_, _, _, hf, ha⟩ =>
    ⟨liveExprIn_bVarRangeBounded hf, liveExprIn_bVarRangeBounded ha⟩
  | _, .lam _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩
  | _, .forallE _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩ =>
    ⟨liveExprIn_bVarRangeBounded ht, liveExprIn_bVarRangeBounded hb⟩
  | _, .letE _ _ _ _ _, ⟨_, _, _, _, _, _, ht, hv, hb⟩ =>
    ⟨liveExprIn_bVarRangeBounded ht, liveExprIn_bVarRangeBounded hv,
      liveExprIn_bVarRangeBounded hb⟩
  | _, .mdata _ e', ⟨_, _, _, _, he⟩ => liveExprIn_bVarRangeBounded (e := e') he
  | _, .proj _ _ e', ⟨_, _, _, _, _, _, he⟩ => liveExprIn_bVarRangeBounded (e := e') he

private theorem v2LevelInstRel_ctors {lps : List LkName} {lvs : List LkLevel}
    (hps : lps ≠ []) (hvs : lvs ≠ []) :
    (∀ nm, v2LevelInstRel lps lvs (.param nm) ((lkLookupParam lps lvs nm).getD (.param nm))) ∧
    (∀ a ra, a.structHasParam = true → v2LevelInstRel lps lvs a ra →
      v2LevelInstRel lps lvs (.succ a) (.succ ra)) ∧
    (∀ a b ra rb, (LkLevel.max a b).structHasParam = true →
      v2LevelInstRel lps lvs a ra → v2LevelInstRel lps lvs b rb →
      v2LevelInstRel lps lvs (.max a b) (LkLevel.mkMax ra rb) ∧
      (ra = a → rb = b → v2LevelInstRel lps lvs (.max a b) (.max a b))) ∧
    (∀ a b ra rb, (LkLevel.imax a b).structHasParam = true →
      v2LevelInstRel lps lvs a ra → v2LevelInstRel lps lvs b rb →
      v2LevelInstRel lps lvs (.imax a b) (LkLevel.mkIMax ra rb) ∧
      (ra = a → rb = b → v2LevelInstRel lps lvs (.imax a b) (.imax a b))) := by
  have hpE : lps.isEmpty = false := List.isEmpty_eq_false_iff.mpr hps
  have hvE : lvs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvs
  refine ⟨fun nm => by unfold v2LevelInstRel; simp [hpE, hvE],
    fun a ra ha hra => by
      unfold v2LevelInstRel; simp only [ha, Bool.not_true, hpE, hvE, Bool.false_or,
        Bool.false_eq_true,
        ↓reduceIte]; exact ⟨ra, hra, rfl⟩,
    fun a b ra rb hab hra hrb => by
      have hcond : ((!a.structHasParam && !b.structHasParam) || lps.isEmpty || lvs.isEmpty) =
        false := by
        simp only [LkLevel.structHasParam, Bool.or_eq_true] at hab
        rcases hab with h1 | h2
        · simp [h1, hpE, hvE]
        · simp [h2, hpE, hvE]
      exact ⟨by unfold v2LevelInstRel; rw [hcond, ite_eq_right (by decide)]
                exact ⟨ra, rb, hra, hrb, Or.inl rfl⟩,
        fun ha hb => by unfold v2LevelInstRel; rw [hcond, ite_eq_right (by decide)]
                        exact ⟨ra, rb, hra, hrb, Or.inr ⟨ha, hb, rfl⟩⟩⟩,
    fun a b ra rb hab hra hrb => by
      have hcond : ((!a.structHasParam && !b.structHasParam) || lps.isEmpty || lvs.isEmpty) =
        false := by
        simp only [LkLevel.structHasParam, Bool.or_eq_true] at hab
        rcases hab with h1 | h2
        · simp [h1, hpE, hvE]
        · simp [h2, hpE, hvE]
      exact ⟨by unfold v2LevelInstRel; rw [hcond, ite_eq_right (by decide)]
                exact ⟨ra, rb, hra, hrb, Or.inl rfl⟩,
        fun ha hb => by unfold v2LevelInstRel; rw [hcond, ite_eq_right (by decide)]
                        exact ⟨ra, rb, hra, hrb, Or.inr ⟨ha, hb, rfl⟩⟩⟩⟩

private theorem v2LevelListInstRel_of_triples {lps : List LkName} {lvs : List LkLevel} :
    ∀ (xs : List (BitVec 64 × LkLevel × LkLevel)),
      (∀ e ∈ xs, v2LevelInstRel lps lvs e.2.1 e.2.2) →
      v2LevelListInstRel lps lvs (xs.map fun e => e.2.1) (xs.map fun e => e.2.2)
  | [], _ => trivial
  | e :: rest, h =>
    ⟨h e List.mem_cons_self,
     v2LevelListInstRel_of_triples rest (fun x hx => h x (List.mem_cons_of_mem e hx))⟩

private theorem v2LevelListInstRel_self_of_nil {lps : List LkName} {lvs : List LkLevel} :
    ∀ {lus : List LkLevel}, (lus = [] ∨ lps = [] ∨ lvs = []) → v2LevelListInstRel lps lvs lus lus
  | [], _ => trivial
  | u :: rest, h => by
    have h2 : lps = [] ∨ lvs = [] := h.resolve_left (by simp)
    exact ⟨v2LevelInstRel_self u (Or.inr h2), v2LevelListInstRel_self_of_nil (Or.inr h2)⟩

end

/-! ## 2. Local C0 Stepper, 3-Word Stack, & Exact-RC Frame Helpers -/

private theorem opEq_eq (t : Ty) : OpCode.eq t = .cmp .eq t t.mask rfl := rfl
private theorem opNe_eq (t : Ty) : OpCode.ne t = .cmp .ne t t.mask rfl := rfl
private theorem opUlt_eq (t : Ty) : OpCode.ult t = .cmp .ult t t.mask rfl := rfl
private theorem opUle_eq (t : Ty) : OpCode.ule t = .cmp .ule t t.mask rfl := rfl
private theorem opUgt_eq (t : Ty) : OpCode.ugt t = .cmp .ugt t t.mask rfl := rfl
private theorem opUge_eq (t : Ty) : OpCode.uge t = .cmp .uge t t.mask rfl := rfl
private theorem lift1_bits {f : ∀ {n}, BitVec n → BitVec n} {g} {n} (a : BitVec n) :
    lift1 f g (.bits n) a = f a := rfl
private theorem lift2_bits {f : ∀ {n}, BitVec n → BitVec n → BitVec n} {g} {n} (a b : BitVec n) :
    lift2 f g (.bits n) a b = f a b := rfl
private theorem liftCmp_bits {f : ∀ {n}, BitVec n → BitVec n → Bool} {g} {n} (a b : BitVec n) :
    liftCmp f g (.bits n) a b = f a b := rfl
private theorem liftCmp_bool {f : ∀ {n}, BitVec n → BitVec n → Bool} {g} (a b : Bool) :
    liftCmp f g .bool a b = g a b := rfl
private theorem wpu_dec_f (p : Prop) [Decidable p] : (decide p = false) = ¬p :=
  propext decide_eq_false_iff_not
private theorem wpu_beq_t {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = true) = (a = b) := propext beq_iff_eq
private theorem wpu_bne_t {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = true) = (a ≠ b) := propext bne_iff_ne
private theorem wpu_beq_f {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = false) = (a ≠ b) := propext beq_eq_false_iff_ne
private theorem wpu_bne_f {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = false) = (a = b) := propext bne_eq_false_iff_eq
private theorem wpu_not_t (b : Bool) : ((!b) = true) = (b = false) := by cases b <;> simp
private theorem wpu_ex_l {α : Sort _} {a' : α} {p : α → Prop} :
    (∃ a, a' = a ∧ p a) = p a' := propext exists_eq_left'

local fc_simp_set! wpl := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq,
  wp_let_select_eq, wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  opEq_eq, opNe_eq, opUlt_eq, opUle_eq, opUgt_eq, opUge_eq,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq,
  evalBits_ugt_eq, evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne,
  lift1_bits, lift2_bits, liftCmp_bits, liftCmp_bool, shl_three,
  cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, wpu_ex_l,
  decide_eq_true_eq, wpu_dec_f, wpu_beq_t, wpu_bne_t, ne_eq,
  wpu_not_t, wpu_beq_f, wpu_bne_f, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩
private theorem jnz_ne_t {α : Type} {a b : α} {A B : Prop} (h : a ≠ b) (ha : A) :
    (¬a = b → A) ∧ (a = b → B) := ⟨fun _ => ha, fun heq => absurd heq h⟩
private theorem jnz_ne_f {α : Type} {a b : α} {A B : Prop} (h : a = b) (hb : B) :
    (¬a = b → A) ∧ (a = b → B) := ⟨fun hne => absurd h hne, fun _ => hb⟩
private theorem wpCall {Γ : Env} {as bs cs : List Ty} {nm : Sym} {S : Spec as bs}
    {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont cs} {m : Mem 64} {Q : Post cs}
    {X : XPost} (h : Γ.Has nm S) (hs : S (vals xs) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (Expr.call nm xs k) m := wp_call_of_spec xs k (h _ _ _ _ hs)
private theorem wp_fwd_join {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private def lkLvlTagP : LkLevel → BitVec 32
  | .zero => 0#32 | .succ _ => 1#32 | .max _ _ => 2#32
  | .imax _ _ => 3#32 | .param _ => 4#32 | .mvar _ => 5#32

private theorem bv64_add_nat_l {a : BitVec 64} {n : Nat} (hlt : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem allocMap_erase_insert_l {m : AllocMap} {p : BitVec 64} {v : Nat}
    (hnone : m p = none) : AllocMap.erase (AllocMap.insert m p v) p = m := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hnone]

private theorem lkExtFramed_insert_bytes_l {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    {bs : List UInt8} {F : Mem 64 → Prop} (hpos : 0 < cap) (hlen : bs.length = cap)
    (hF : LkExtFramed ext F) : LkExtFramed (AllocMap.insert ext p cap) (bytes p bs ⋆ F) :=
  lkExtFramed_insert (fun _ hm => region_mem_base (by omega) (bytes_to_region hm)) hF

private theorem lkTwoZoneExt_free_bytes_l {rt p : BitVec 64} {cap : Nat} {bs : List UInt8}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hp0 : p ≠ 0#64) (hpos : 0 < cap) (hnone : ext p = none) (hlen : bs.length = cap)
    (hFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext p cap) ⋆ bytes p bs ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    c0MheapFreeSpec (rt, p, ()) m Q X :=
  lkTwoZoneExt_free_buf hp0 hpos (AllocMap.insert_self ext p cap)
    (by rw [allocMap_erase_insert_l hnone]; exact hFr)
    (by have h1 := bytes_to_region_sep hlen hm; fperm h1)
    fun m' hm' => hQ m' (by rwa [allocMap_erase_insert_l hnone] at hm')

private theorem liveLevel_ptr_ne0_l {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : p ≠ 0#64 := by
  cases u with
  | zero => dsimp only [LiveLevelIn, LkLevel.Realizes] at hu; rw [hu]; decide
  | succ _ | param _ | mvar _ => rcases hu with ⟨_, ⟨h0, _⟩, _⟩; exact h0
  | max _ _ | imax _ _ => rcases hu with ⟨_, _, ⟨h0, _⟩, _⟩; exact h0

private theorem liveLevel_liveObjAt_l {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero =>
    dsimp only [LiveLevelIn, LkLevel.Realizes] at hu; subst hu
    exact Or.inr (Or.inl (by decide))
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | max _ _ | imax _ _ =>
    rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveLevels_liveObjAt_l {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (hus : LiveLevelsIn H p us) : LkLiveObjAtH H p := by
  cases us with
  | nil =>
    dsimp only [LiveLevelsIn, LkListRealizes] at hus; subst hus
    exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases hus with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveLevels_ptr_ne0_l {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (hus : LiveLevelsIn H p us) : p ≠ 0#64 := by
  cases us with
  | nil => dsimp only [LiveLevelsIn, LkListRealizes] at hus; rw [hus]; decide
  | cons _ _ => rcases hus with ⟨_, _, ⟨h0, _⟩, _, _⟩; exact h0

private theorem liveLevel_objTag_spec_l {M : Nat} {rt p : BitVec 64} {u : LkLevel}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hSt : LkAlgHeapInvLe M H R) (hu : LiveLevelIn H p u)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (lkLvlTagP u, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  cases u with
  | zero =>
    dsimp only [LiveLevelIn, LkLevel.Realizes] at hu; subst hu
    dsimp only [lkObjTagSpec]; rw [ite_eq_left (by decide)]
    have h0 : (lkUnbox 1#64).setWidth 32 = 0#32 := by decide
    rw [h0]; exact hQ
  | succ _ => rcases hu with ⟨_, hc, _⟩; exact liveCtor_objTag hinv hc (by decide) hQ
  | max _ _ => rcases hu with ⟨_, _, hc, _⟩; exact liveCtor_objTag hinv hc (by decide) hQ
  | imax _ _ => rcases hu with ⟨_, _, hc, _⟩; exact liveCtor_objTag hinv hc (by decide) hQ
  | param _ => rcases hu with ⟨_, hc, _⟩; exact liveCtor_objTag hinv hc (by decide) hQ
  | mvar _ => rcases hu with ⟨_, hc, _⟩; exact liveCtor_objTag hinv hc (by decide) hQ

private theorem liveCtor_get0_spec_l {M : Nat} {rt p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSt : LkAlgHeapInvLe M H R) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hi : 0 < objs.length) (hQ : Q (objs[0], ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨F0, hF0⟩ := liveCtor_field_cell64 hinv hc (i := 0) hi
  refine ⟨objs[0], F0, ?_, hQ⟩
  rw [show p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) =
    p + BitVec.ofNat 64 (8 + 0 * 8) by rw [BitVec.add_assoc]; rfl]; exact hF0

private theorem liveCtor_get1_spec_l {M : Nat} {rt p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSt : LkAlgHeapInvLe M H R) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hi : 1 < objs.length) (hQ : Q (objs[1], ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨F1, hF1⟩ := liveCtor_field_cell64 hinv hc (i := 1) hi
  refine ⟨objs[1], F1, ?_, hQ⟩
  rw [show p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) =
    p + BitVec.ofNat 64 (8 + 1 * 8) by rw [BitVec.add_assoc]; rfl]; exact hF1

/-! ## 3. Exact-RC `LkHeapPin` 3-Word DFS Stack & `lk_level_instantiate_pin_le_wp` -/

private structure LkLvlFrame where
  mk :: (orig : LkLevel) (origp : BitVec 64) (st : Nat) (lhs : BitVec 64)

private def LkLvlFrame.words (fr : LkLvlFrame) : List (BitVec 64) :=
  [fr.origp, BitVec.ofNat 64 fr.st, fr.lhs]

private def LkLvlFrame.owned (fr : LkLvlFrame) : List (BitVec 64) :=
  if fr.st = 2 then [fr.lhs] else []

private def lvlFramesWords (frames : List LkLvlFrame) : List (BitVec 64) :=
  frames.flatMap LkLvlFrame.words

private def lvlFramesOwned (frames : List LkLvlFrame) : List (BitVec 64) :=
  frames.flatMap LkLvlFrame.owned

private theorem lvlFramesWords_length (frames : List LkLvlFrame) :
    (lvlFramesWords frames).length = 3 * frames.length := by
  induction frames with
  | nil => rfl
  | cons _ _ ih =>
    simp only [lvlFramesWords, List.flatMap_cons, List.length_append, List.length_cons,
      LkLvlFrame.words, List.length_nil] at ih ⊢; omega

private theorem lvlFramesWords_rev_cons (fr : LkLvlFrame) (rest : List LkLvlFrame) :
    lvlFramesWords (fr :: rest).reverse = lvlFramesWords rest.reverse ++ fr.words := by
  rw [List.reverse_cons]; simp [lvlFramesWords, List.flatMap_append]

private theorem bytes64_lvl_pop {stk : BitVec 64} {fr : LkLvlFrame}
    {rest : List LkLvlFrame} {tail : List UInt8} :
    bytes stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ tail) =
      bytes stk (bytes64 (lvlFramesWords rest.reverse) ++ (bytes64 fr.words ++ tail)) := by
  rw [lvlFramesWords_rev_cons, bytes64_append, List.append_assoc]

private theorem list_set_append_right_p {α : Type} :
    ∀ (a b : List α) (j : Nat) (v : α), (a ++ b).set (a.length + j) v = a ++ b.set j v
  | [], _, _, _ => by simp
  | x :: xs, b, j, v => by
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.set_cons_succ]
    exact congrArg (x :: ·) (list_set_append_right_p xs b j v)

private theorem stk3_split_top_p {stk : BitVec 64} {fr : LkLvlFrame} {rest : List LkLvlFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (j : Nat) (hj : j < 3)
    (hfit : 24 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m) :
    let ws := lvlFramesWords (fr :: rest).reverse; let k := 3 * rest.length + j
    (cell64 (stk + BitVec.ofNat 64 (8 * k)) (fr.words[j]'(by simp [LkLvlFrame.words]; omega)) ⋆
      (bytes stk (bytes64 (ws.take k)) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * (k + 1))) (bytes64 (ws.drop (k + 1)) ++ tail) ⋆ F)) m := by
  have hl : (lvlFramesWords (fr :: rest).reverse).length = 3 * (rest.length + 1) := by
    rw [lvlFramesWords_length, List.length_reverse, List.length_cons]
  have hsp := bytes64_split_word (base := stk) (ws := lvlFramesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 3 * rest.length + j) (by omega) (by omega) hm
  have hval : (lvlFramesWords (fr :: rest).reverse)[3 * rest.length + j]'(by omega) =
      fr.words[j]'(by simp [LkLvlFrame.words]; omega) := by
    simp only [lvlFramesWords_rev_cons]
    rw [List.getElem_append_right (by rw [lvlFramesWords_length, List.length_reverse]; omega)]
    simp [lvlFramesWords_length, List.length_reverse]
  rw [hval] at hsp; dsimp only; fperm hsp

private theorem stk3_load_word_p {stk p : BitVec 64} {fr : LkLvlFrame} {rest : List LkLvlFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 64 → Prop}
    (j : Nat) (v : BitVec 64) (hj : j < 3)
    (hv : fr.words[j]'(by simp [LkLvlFrame.words]; omega) = v)
    (hfit : 24 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (3 * rest.length + j))) (hk : Q v) :
    ∃ x, loadVal m i64 p = some x ∧ Q x := by
  have hsp := stk3_split_top_p j hj hfit hm; rw [hv] at hsp; exact load_cell64_step _ hsp haddr hk

private theorem stk3_store_top_p {stk p v : BitVec 64} {fr fr' : LkLvlFrame}
    {rest : List LkLvlFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (j : Nat) (hj : j < 3) (hupd : fr.words.set j v = fr'.words)
    (hfit : 24 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (3 * rest.length + j)))
    (hk : ∀ m', (bytes stk (bytes64 (lvlFramesWords (fr' :: rest).reverse) ++ tail) ⋆ F) m' →
      Q m') : storeOk m i64 p ∧ Q (storeMem m i64 p v) := by
  have hl : (lvlFramesWords (fr :: rest).reverse).length = 3 * (rest.length + 1) := by
    rw [lvlFramesWords_length, List.length_reverse, List.length_cons]
  refine store_cell64_step _ v (stk3_split_top_p j hj hfit hm) haddr fun m' hm' => ?_
  have hmg := bytes64_merge_word (base := stk) (ws := lvlFramesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 3 * rest.length + j) (v := v) (by omega) (by omega) (by fperm hm')
  rw [show (lvlFramesWords (fr :: rest).reverse).set (3 * rest.length + j) v =
      lvlFramesWords (fr' :: rest).reverse from by
    rw [lvlFramesWords_rev_cons, lvlFramesWords_rev_cons,
      show 3 * rest.length = (lvlFramesWords rest.reverse).length by
        rw [lvlFramesWords_length, List.length_reverse], list_set_append_right_p, hupd]] at hmg
  exact hk m' hmg

private theorem bytes_u64_push1_p {stk p : BitVec 64} (x : BitVec 64) {ws : List (BitVec 64)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (htail : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64) (hm : (bytes stk (bytes64 ws ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * ws.length)) :
    storeOk m i64 p ∧
      (bytes stk (bytes64 (ws ++ [x]) ++ tail.drop 8) ⋆ F) (storeMem m i64 p x) := by
  obtain ⟨_, hsp⟩ := bytes_u64_push_split htail hfit hm
  exact store_cell64_step _ x hsp haddr fun _ hm' =>
    bytes_u64_push_merge (by rw [List.length_drop]; omega) hm'

private theorem lvl_pop_arith_p {tp : BitVec 64} {fr : LkLvlFrame} {rest : List LkLvlFrame}
    {tl : List UInt8} {cap : Nat} (hfl : rest.length + 1 = tp.toNat)
    (htl : 24 * (rest.length + 1) + tl.length = cap) :
    (tp - 1#64).toNat = rest.length ∧
    24 * rest.length + (bytes64 fr.words ++ tl).length = cap := by
  refine ⟨by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
    show (1#64 : BitVec 64).toNat = 1 from rfl]; omega, ?_⟩
  rw [List.length_append, bytes64_length_eq]
  simp only [LkLvlFrame.words, List.length_cons, List.length_nil]; omega

private def LkLvlFrame.expectChild (fr : LkLvlFrame) : LkLevel :=
  match fr.orig with
  | .succ a => a
  | .max a b | .imax a b => if fr.st = 1 then a else b
  | u => u

private abbrev LkLvlFrame.StWf (lps : List LkName) (lvs : List LkLevel)
    (H : LkHeapMap) (fr : LkLvlFrame) : Prop :=
  match fr.orig with
  | .succ _ => fr.st = 0
  | .max a _ | .imax a _ =>
    fr.st = 1 ∨ (fr.st = 2 ∧ ∃ la, LiveLevelIn H fr.lhs la ∧
      v2LevelInstRel lps lvs a la ∧ la.DepthBounded)
  | _ => False

private def LkLvlFrame.Wf (H0 H : LkHeapMap) (lps : List LkName) (lvs : List LkLevel)
    (fr : LkLvlFrame) : Prop :=
  LiveLevelIn H0 fr.origp fr.orig ∧ fr.orig.structHasParam = true ∧ fr.orig.DepthBounded ∧
  fr.StWf lps lvs H

private def LkLvlFramesOk (H0 H : LkHeapMap) (lps : List LkName) (lvs : List LkLevel)
    (u0 : LkLevel) : List LkLvlFrame → LkLevel → Prop
  | [], topL => topL = u0
  | fr :: rest, topL =>
    fr.Wf H0 H lps lvs ∧ fr.expectChild = topL ∧ LkLvlFramesOk H0 H lps lvs u0 rest fr.orig

private theorem lvlFramesOk_mono_on {H0 H H' : LkHeapMap} {lps : List LkName} {lvs : List LkLevel}
    {u0 : LkLevel} {S : BitVec 64 → Prop} (hcl : HeapClosed H S) (hle : LkHeapLeOn S H H') :
    ∀ {frames : List LkLvlFrame} {topL : LkLevel},
      (∀ p ∈ lvlFramesOwned frames, S p) →
      LkLvlFramesOk H0 H lps lvs u0 frames topL →
      LkLvlFramesOk H0 H' lps lvs u0 frames topL
  | [], _, _, hok => hok
  | fr :: rest, _, hS, ⟨⟨h0, hhp, hdb, hst⟩, hexp, hrest⟩ => by
    have hSfr : ∀ p ∈ fr.owned, S p := fun p hp =>
      hS p (List.mem_flatMap.mpr ⟨fr, List.mem_cons_self, hp⟩)
    have hSrest : ∀ p ∈ lvlFramesOwned rest, S p := fun p hp => by
      obtain ⟨f, hf, hpf⟩ := List.mem_flatMap.mp hp
      exact hS p (List.mem_flatMap.mpr ⟨f, List.mem_cons_of_mem fr hf, hpf⟩)
    refine ⟨⟨h0, hhp, hdb, ?_⟩, hexp, lvlFramesOk_mono_on hcl hle hSrest hrest⟩
    cases ho : fr.orig with
    | max a b | imax a b =>
      dsimp only [LkLvlFrame.StWf] at hst ⊢; rw [ho] at hst ⊢
      rcases hst with h1 | ⟨h2, la, hl, hrel, hdbL⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h2, la, liveLevelIn_mono_on hle hcl
          (hSfr fr.lhs (by simp [LkLvlFrame.owned, h2])) hl, hrel, hdbL⟩
    | _ => dsimp only [LkLvlFrame.StWf] at hst ⊢; rw [ho] at hst ⊢; exact hst

private theorem lvlFramesOk_mono {H0 H H' : LkHeapMap} {lps : List LkName} {lvs : List LkLevel}
    {u0 : LkLevel} {frames : List LkLvlFrame} {topL : LkLevel} (hle : H ⊆_heap H')
    (hok : LkLvlFramesOk H0 H lps lvs u0 frames topL) :
    LkLvlFramesOk H0 H' lps lvs u0 frames topL :=
  lvlFramesOk_mono_on (S := fun _ => True) (fun _ _ _ _ => trivial) hle.to_on
    (fun _ _ => trivial) hok

private theorem lvlFramesOk_top_props {H0 H : LkHeapMap} {lps : List LkName} {lvs : List LkLevel}
    {u0 : LkLevel} {frames : List LkLvlFrame} {topL : LkLevel}
    (hdb0 : u0.DepthBounded)
    (hok : LkLvlFramesOk H0 H lps lvs u0 frames topL) :
    topL.DepthBounded := by
  cases frames with
  | nil => subst hok; exact hdb0
  | cons fr _ =>
    rcases hok with ⟨⟨_, _, hdb, _⟩, hexp, _⟩
    dsimp only [LkLvlFrame.expectChild] at hexp
    cases ho : fr.orig with
    | succ a =>
      rw [ho] at hdb hexp; dsimp only at hexp; subst hexp
      exact lkLevel_depthBounded_sub_p.1 a hdb
    | max a b =>
      rw [ho] at hdb hexp; dsimp only at hexp
      have hd := lkLevel_depthBounded_sub_p.2.1 a b hdb
      split at hexp <;> (subst hexp; first | exact hd.1 | exact hd.2)
    | imax a b =>
      rw [ho] at hdb hexp; dsimp only at hexp
      have hd := lkLevel_depthBounded_sub_p.2.2 a b hdb
      split at hexp <;> (subst hexp; first | exact hd.1 | exact hd.2)
    | _ => rw [ho] at hdb hexp; dsimp only at hexp; subst hexp; exact hdb

private abbrev LvlLoopTs : List Ty := [i64, i64, i64, i64, i32, i64, i32]
private abbrev LvlAscTs : List Ty := [i64, i64, i32, i64, i32]

private structure LkLvlPinEnv (Γ : Env) : Prop where
  mk ::
  (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
  (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
  (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
  (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
  (hInc : Γ.Has "lk_inc" lkIncSpec)
  (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
  (hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
  (hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamPinLeSpec)
  (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec)
  (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxLeSpec)
  (hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxLeSpec)

private structure LkLvlLoopSt where
  mk ::
  (cap stk top cur : BitVec 64) (hasRes : BitVec 32) (res : BitVec 64) (oom : BitVec 32)
  (H : LkHeapMap) (stkCap : Nat) (frames : List LkLvlFrame) (tail : List UInt8) (topL : LkLevel)

private def LkLvlLoopSt.proj (st : LkLvlLoopSt) : Tup Val LvlLoopTs :=
  (st.cap, st.stk, st.top, st.cur, st.hasRes, st.res, st.oom, ())

private def LkLvlLoopSt.meas (st : LkLvlLoopSt) : Nat :=
  (if st.oom = 0#32 then 1 else 0) +
  lkLevelStackWorkP (st.frames.map fun fr => (fr.orig, fr.st)) +
  (if st.hasRes = 0#32 then lkLevelDfsWorkP st.topL else 0)

private def LkLvlLoopSt.ownedList (st : LkLvlLoopSt) : List (BitVec 64) :=
  if st.oom = 0#32 ∧ st.hasRes = 1#32 then st.res :: lvlFramesOwned st.frames
  else lvlFramesOwned st.frames

private def LkLvlLoopInv (M : Nat) (H0 : LkHeapMap) (R : BitVec 64 → Nat) (ext0 : AllocMap)
    (u0 : LkLevel) (lps : List LkName) (lvs : List LkLevel) (st : LkLvlLoopSt) : Prop :=
  LkHeapPin H0 st.H ∧ LkAlgHeapInvLe M st.H (rcAddList R st.ownedList) ∧
  st.stk ≠ 0#64 ∧ ext0 st.stk = none ∧
  st.frames.length = st.top.toNat ∧ st.top.toNat ≤ st.cap.toNat ∧
  0 < st.cap.toNat ∧ st.cap.toNat ≤ 0x01000000 ∧
  24 * st.cap.toNat ≤ st.stkCap ∧ st.stkCap < 2 ^ 64 ∧ st.stk.toNat + st.stkCap < 2 ^ 64 ∧
  24 * st.frames.length + st.tail.length = st.stkCap ∧ (st.oom = 0#32 ∨ st.oom = 1#32) ∧
  (∀ fr ∈ st.frames, fr.st ≤ 2) ∧
  (st.oom = 0#32 → (st.hasRes = 0#32 ∨ st.hasRes = 1#32) ∧
    LkLvlFramesOk H0 st.H lps lvs u0 st.frames st.topL ∧
    (st.hasRes = 0#32 → LiveLevelIn H0 st.cur st.topL) ∧
    (st.hasRes = 1#32 → ∃ rL, LiveLevelIn st.H st.res rL ∧
      v2LevelInstRel lps lvs st.topL rL ∧ rL.DepthBounded))

private def LkLvlLoopMem (rt : BitVec 64) (ext0 : AllocMap) (F : Mem 64 → Prop)
    (st : LkLvlLoopSt) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt st.H LkPersistMap.empty (AllocMap.insert ext0 st.stk st.stkCap) ⋆
    bytes st.stk (bytes64 (lvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F

private def LkLvlBrkInv (M : Nat) (H0 : LkHeapMap) (R : BitVec 64 → Nat) (ext0 : AllocMap)
    (u0 : LkLevel) (lps : List LkName) (lvs : List LkLevel) (st : LkLvlLoopSt) : Prop :=
  LkLvlLoopInv M H0 R ext0 u0 lps lvs st ∧
  (st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32 ∧
    ∃ rL, LiveLevelIn st.H st.res rL ∧ v2LevelInstRel lps lvs u0 rL ∧ rL.DepthBounded)

private abbrev LvlContOk (M : Nat) (rt : BitVec 64) (H0 : LkHeapMap) (R : BitVec 64 → Nat)
    (ext0 : AllocMap) (u0 : LkLevel) (lps : List LkName) (lvs : List LkLevel)
    (F : Mem 64 → Prop) (st : LkLvlLoopSt) (K : Cont LvlLoopTs) : Prop :=
  ∀ st' m', st'.meas < st.meas → LkLvlLoopInv M H0 R ext0 u0 lps lvs st' →
    LkLvlLoopMem rt ext0 F st' m' → K st'.proj m'

private abbrev LvlAscContOk (M : Nat) (rt : BitVec 64) (H0 : LkHeapMap) (R : BitVec 64 → Nat)
    (ext0 : AllocMap) (u0 : LkLevel) (lps : List LkName) (lvs : List LkLevel)
    (F : Mem 64 → Prop) (st : LkLvlLoopSt) (K : Cont LvlAscTs) : Prop :=
  ∀ st' m', st'.meas < st.meas → LkLvlLoopInv M H0 R ext0 u0 lps lvs st' →
    LkLvlLoopMem rt ext0 F st' m' → st'.cap = st.cap → st'.stk = st.stk →
    K (st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) m'

private def kLetL {ts : List Ty} (x : Tup Val ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kLoadL (x : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (t := t') _ k => if h : t' = i64 then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kCallL {bs : List Ty} (x : Tup Val bs) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := bs') _ k _ => if h : bs' = bs then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kJnzTL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
private def kJnzEL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e | _ => .ret (.imm 0, ())
private def kGrpB0L {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kGrpEL {ts : List Ty} (J : Cont ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private abbrev kFL (e : Expr Val Cont [i64]) := e |> kLetL (ts := [Ty.bool]) (false, ()) |> kJnzEL
private abbrev kL0L (e : Expr Val Cont [i64]) := e |> kLetL (ts := [i64]) (0#64, ())

section LvlExprs
variable (rt pool u0p psp vsp sraw : BitVec 64)
private def lvlLoopRoot : Expr Val Cont [i64] :=
  lk_level_instantiate_body Val Cont (rt, pool, u0p, psp, vsp, ())
  |> kGrpEL (ts := []) (fun _ _ => True) |> kCallL (bs := [i32]) (1#32, ()) |> kFL
  |> kL0L |> kFL |> kL0L |> kFL |> kL0L |> kCallL (bs := [i64]) (sraw, ()) |> kFL
private def lvlAfterExpr (B : Cont LvlLoopTs) (st : Tup Val LvlLoopTs) :=
  lvlLoopRoot rt pool u0p psp vsp sraw |> kGrpB0L B st
private def lvlIterExpr (B L : Cont LvlLoopTs) (st : Tup Val LvlLoopTs) :=
  lvlLoopRoot rt pool u0p psp vsp sraw |> kGrpEL B |> kGrpB0L L st
private def lvlDescentExpr (B L Jc : Cont LvlLoopTs) (st : Tup Val LvlLoopTs) :=
  lvlIterExpr rt pool u0p psp vsp sraw B L st
  |> kLetL (ts := [Ty.bool]) (true, ()) |> kJnzTL |> kGrpEL Jc
  |> kLetL (ts := [Ty.bool]) (true, ()) |> kJnzTL
private def lvlPushExpr (B L Jc Jd2 : Cont LvlLoopTs) (tag : BitVec 32)
    (st : Tup Val LvlLoopTs) :=
  lvlDescentExpr rt pool u0p psp vsp sraw B L Jc st
  |> kGrpEL (ts := LvlLoopTs) (fun _ _ => True) |> kCallL (bs := [i32]) (1#32, ()) |> kFL
  |> kCallL (bs := [i32]) (tag, ()) |> kGrpEL Jd2 |> kFL
private def lvlAscentExpr (B L Jc : Cont LvlLoopTs) (st : Tup Val LvlLoopTs) :=
  lvlIterExpr rt pool u0p psp vsp sraw B L st
  |> kLetL (ts := [Ty.bool]) (true, ()) |> kJnzTL |> kGrpEL Jc
  |> kLetL (ts := [Ty.bool]) (true, ()) |> kJnzEL
private def lvlAscentBinExpr (B L Jc : Cont LvlLoopTs) (Ja : Cont LvlAscTs)
    (origp fst : BitVec 64) (st : Tup Val LvlLoopTs) :=
  let tm1 := st.snd.snd.fst - (1 : BitVec 64)
  lvlAscentExpr rt pool u0p psp vsp sraw B L Jc st |> kFL
  |> kLetL (ts := [i64]) (tm1, ()) |> kLetL (ts := [i64]) (tm1 * (3 : BitVec 64), ())
  |> kL0L |> kL0L |> kLoadL origp |> kL0L |> kL0L |> kL0L |> kLoadL fst
  |> kGrpEL (ts := LvlAscTs) (fun _ _ => True) |> kFL |> kGrpEL Ja |> kFL
end LvlExprs

private theorem lvl_rc_ge_pin (R : BitVec 64 → Nat) (xs : List (BitVec 64)) (q : BitVec 64) :
    R q ≤ rcAddList R xs q := rcAddList_ge_base R xs q

private theorem lvl_rcSupp_of_mem {R : BitVec 64 → Nat} {xs : List (BitVec 64)} {p : BitVec 64}
    (hmem : p ∈ xs) : rcSupp (rcAddList R xs) p := by
  unfold rcSupp; rw [rcAddList_eval]
  have hc : 0 < xs.count p := List.count_pos_iff.mpr hmem; omega

private theorem lvl_st_framed {st : LkLvlLoopSt} {ext0 : AllocMap} {F : Mem 64 → Prop}
    (hFr0 : LkExtFramed ext0 F) (hcapPos : 0 < st.cap.toNat)
    (hstkCapLe : 24 * st.cap.toNat ≤ st.stkCap)
    (htotLen : 24 * st.frames.length + st.tail.length = st.stkCap) :
    LkExtFramed (AllocMap.insert ext0 st.stk st.stkCap)
      (bytes st.stk (bytes64 (lvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F) := by
  refine lkExtFramed_insert_bytes_l (by omega) ?_ hFr0
  rw [List.length_append, bytes64_length_eq, lvlFramesWords_length, List.length_reverse]; omega

private theorem lk_lvl_inst_after_loop_pin_wp {Γ : Env} {M : Nat}
    {rt pool u0p psp vsp sraw : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext0 : AllocMap} {u0 : LkLevel} {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {B : Cont LvlLoopTs}
    {st : LkLvlLoopSt} {m : Mem 64}
    (env : LkLvlPinEnv Γ) (hFr0 : LkExtFramed ext0 F) (hPinBase : LkPinBase H0 R)
    (hQ0 : ∀ r H' m', LkHeapPin H0 H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ rL, LiveLevelIn H' r rL ∧ v2LevelInstRel lps lvs u0 rL ∧
        rL.DepthBounded) → Q (r, ()) m')
    (hbrk : LkLvlBrkInv M H0 R ext0 u0 lps lvs st) (hm : LkLvlLoopMem rt ext0 F st m) :
    wp Γ Q X (lvlAfterExpr rt pool u0p psp vsp sraw B st.proj) m := by
  rcases hbrk with ⟨⟨hPin, hSt, hstk0, hstkNone, hflen, _, hcapPos, _, hstkCapLe, hstkCapLt,
    _, htotLen, hoom, hstLe, _⟩, hok0⟩
  have hstkPos : 0 < st.stkCap := by omega
  dsimp only [lvlAfterExpr, lvlLoopRoot, kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL,
    kFL, kL0L, LkLvlLoopSt.proj, lk_level_instantiate_body, Blocks.get]
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × LkHeapMap × List LkLvlFrame × List UInt8)
    (fun a => (a.1, a.2.1, ()))
    (fun a m1 => let (_, res', Hc, frs', tl') := a
      LkHeapPin H0 Hc ∧ LkAlgHeapInvLe M Hc (if res' = 0#64 then R else rcAdd1 R res') ∧
      24 * frs'.length + tl'.length = st.stkCap ∧
      (res' ≠ 0#64 → ∃ rL, LiveLevelIn Hc res' rL ∧ v2LevelInstRel lps lvs u0 rL ∧
        rL.DepthBounded) ∧
      (LkTwoZoneExtInv rt Hc LkPersistMap.empty (AllocMap.insert ext0 st.stk st.stkCap) ⋆
        bytes st.stk (bytes64 (lvlFramesWords frs'.reverse) ++ tl') ⋆ F) m1) ?_ ?_
  · rintro _Jd ⟨_, res', Hc, frs', tl'⟩ m1 ⟨hPin1, hSt1, hlen1, hres1, hm1⟩
    dsimp only [Blocks.get]
    have hbsLen : (bytes64 (lvlFramesWords frs'.reverse) ++ tl').length = st.stkCap := by
      rw [List.length_append, bytes64_length_eq, lvlFramesWords_length, List.length_reverse]; omega
    exact wpCall env.hFree <| lkTwoZoneExt_free_bytes_l hstk0 hstkPos hstkNone hbsLen hFr0 hm1
      fun m2 hm2 => hQ0 res' Hc m2 hPin1 hSt1 hm2 hres1
  · intro Jd hJd; rcases hoom with hoom0 | hoom1
    · rw [hoom0]; obtain ⟨hfrNil, hhr1, rL, hresR, hresRel, hresDb⟩ := hok0 hoom0
      have hresNe : st.res ≠ 0#64 := liveLevel_ptr_ne0_l hresR
      have hR1 : rcAddList R st.ownedList = rcAdd1 R st.res := by
        simp [LkLvlLoopSt.ownedList, hoom0, hhr1, hfrNil, lvlFramesOwned, rcAddList]
      fsimp [wpl]
      exact jnz_ne_f rfl (hJd (st.top, st.res, st.H, st.frames, st.tail) m
        ⟨hPin, by rw [ite_eq_right hresNe]; exact hR1 ▸ hSt, htotLen,
          fun _ => ⟨rL, hresR, hresRel, hresDb⟩, hm⟩)
    · rw [hoom1]; fsimp [wpl]; refine jnz_ne_t (by decide) ?_
      have hR0 : rcAddList R st.ownedList = rcAddList R (lvlFramesOwned st.frames) := by
        simp [LkLvlLoopSt.ownedList, hoom1]
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × LkHeapMap × List LkLvlFrame × List UInt8)
        (fun a => (a.1, ())) (fun a => a.2.2.1.length)
        (fun a => let (tp, Hc, frs, tl) := a
          LkHeapPin H0 Hc ∧ LkAlgHeapInvLe M Hc (rcAddList R (lvlFramesOwned frs)) ∧
          frs.length = tp.toNat ∧ 24 * frs.length + tl.length = st.stkCap ∧
          (∀ fr ∈ frs, fr.st ≤ 2))
        (fun a => let (_, Hc, frs, tl) := a
          LkTwoZoneExtInv rt Hc LkPersistMap.empty (AllocMap.insert ext0 st.stk st.stkCap) ⋆
            bytes st.stk (bytes64 (lvlFramesWords frs.reverse) ++ tl) ⋆ F) emp
        (fun _L hL => hL (st.top, st.H, st.frames, st.tail) m
          ⟨hPin, hR0 ▸ hSt, hflen, htotLen, hstLe⟩ (by rw [sep_emp]; exact hm))
        fun _L ⟨tp, Hc, frs, tl⟩ m1 ⟨hPin1, hSt1, hfl1, htl1, hle1⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; dsimp only [Blocks.get] at hm1 ⊢
      cases frs with
      | nil =>
        have htp0 : tp = 0#64 := BitVec.eq_of_toNat_eq (by simp at hfl1; exact hfl1.symm)
        subst htp0; fsimp [wpl]
        exact jnz_f (by decide) (hJd (0#64, 0#64, Hc, [], tl) m1
          ⟨hPin1, by simpa [lvlFramesOwned, rcAddList] using hSt1, htl1,
            fun h => absurd rfl h, hm1⟩)
      | cons fr rest =>
        simp only [List.length_cons] at hfl1 htl1
        obtain ⟨htpSub, htlPop⟩ := lvl_pop_arith_p (fr := fr) hfl1 htl1
        have hgt : (0#64 : BitVec 64).ult tp = true := by unfold BitVec.ult; simp; omega
        have hfitL : 24 * (rest.length + 1) + tl.length < 2 ^ 64 := by omega
        have haddr1 := bv64_word3_off_p st.stk (tp - 1#64) 1; rw [htpSub] at haddr1
        have haddr2 := bv64_word3_off_p st.stk (tp - 1#64) 2; rw [htpSub] at haddr2
        fsimp [wpl]; refine jnz_t hgt ?_
        refine wp_join_state0 (α := LkHeapMap) (fun Hn mn =>
          LkHeapPin H0 Hn ∧ LkAlgHeapInvLe M Hn (rcAddList R (lvlFramesOwned rest)) ∧
          (LkTwoZoneExtInv rt Hn LkPersistMap.empty (AllocMap.insert ext0 st.stk st.stkCap) ⋆
            bytes st.stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ tl) ⋆ F) mn)
          (fun _ Hn mn ⟨hPn, hSn, hmn⟩ => by
            rw [bytes64_lvl_pop] at hmn
            exact ih (tp - 1#64, Hn, rest, bytes64 fr.words ++ tl) mn (by simp)
              ⟨hPn, hSn, htpSub.symm, htlPop, fun f hf => hle1 f (List.mem_cons_of_mem fr hf)⟩
              (by rw [sep_emp]; exact hmn))
          fun J1 hJ1 => ?_
        fsimp [wpl]
        have hm1B : (bytes st.stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ tl) ⋆
            (LkTwoZoneExtInv rt Hc LkPersistMap.empty (AllocMap.insert ext0 st.stk st.stkCap) ⋆ F))
            m1 := by fperm hm1
        refine stk3_load_word_p 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL hm1B haddr1 ?_
        have hfrLe2 := hle1 fr List.mem_cons_self
        by_cases hst2 : fr.st = 2
        · have hbv2 : BitVec.ofNat 64 fr.st = 2#64 := by rw [hst2]
          have hSt2 : LkAlgHeapInvLe M Hc (rcAdd1 (rcAddList R (lvlFramesOwned rest)) fr.lhs) := by
            simpa [lvlFramesOwned, LkLvlFrame.owned, hst2, rcAddList] using hSt1
          refine jnz_p hbv2 ?_
          refine stk3_load_word_p 2 fr.lhs (by decide) rfl hfitL hm1B haddr2 ?_
          have hbsLen2 : (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ tl).length =
              st.stkCap := by
            rw [List.length_append, bytes64_length_eq, lvlFramesWords_length, List.length_reverse]
            simp only [List.length_cons]; omega
          have hFr1 := lkExtFramed_insert_bytes_l (p := st.stk) hstkPos hbsLen2 hFr0
          exact wpCall env.hDec <| lkAlgLe_dec_pin hFr1 hPinBase hPin1
            (lvl_rc_ge_pin R (lvlFramesOwned rest)) hSt2 (by fperm hm1)
            fun _ H2 m2 hPin2 _ _ hSt2' hm2 => hJ1 H2 m2 ⟨hPin2, hSt2', by fperm hm2⟩
        · have hbvNe : BitVec.ofNat 64 fr.st ≠ 2#64 := fun heq => by
            have := congrArg BitVec.toNat heq; simp at this; omega
          have hStRest : LkAlgHeapInvLe M Hc (rcAddList R (lvlFramesOwned rest)) := by
            simpa [lvlFramesOwned, LkLvlFrame.owned, hst2] using hSt1
          exact jnz_np hbvNe (hJ1 Hc m1 ⟨hPin1, hStRest, hm1⟩)

private theorem lk_lvl_inst_push_pin_wp {Γ : Env} {M : Nat}
    {rt pool u0p psp vsp sraw : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext0 : AllocMap} {u0 : LkLevel} {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {B L Jc Jd : Cont LvlLoopTs} {st : LkLvlLoopSt} {m : Mem 64}
    (env : LkLvlPinEnv Γ) (hdb0 : u0.DepthBounded)
    (hinv : LkLvlLoopInv M H0 R ext0 u0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hp : st.topL.structHasParam = true)
    (hcomp : match st.topL with | .succ _ | .max _ _ | .imax _ _ => True | _ => False)
    (hm : LkLvlLoopMem rt ext0 F st m)
    (hL : LvlContOk M rt H0 R ext0 u0 lps lvs F st L)
    (hJd : LvlContOk M rt H0 R ext0 u0 lps lvs F st Jd) :
    wp Γ Q X (lvlPushExpr rt pool u0p psp vsp sraw B L Jc Jd (lkLvlTagP st.topL) st.proj) m := by
  have hinvFull := hinv
  rcases hinv with ⟨hPin, hSt, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, _, hstLe, hok⟩
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hok hoom0; have hcur0 := hhr0Ok hhr0
  have htopDb := lvlFramesOk_top_props hdb0 hfrs
  unfold LkLvlLoopMem at hm; unfold LvlContOk LkLvlLoopMem at hL hJd
  dsimp only [lvlPushExpr, lvlDescentExpr, lvlIterExpr, lvlLoopRoot, kFL, kLetL, kCallL,
    kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kL0L, lk_level_instantiate_body, Blocks.get, LkLvlLoopSt.proj]
  refine wp_join_state (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × Nat × List UInt8) (fun a => (a.1, a.2.1, 0#32, ()))
    (fun a m1 => let (cap', stk', stkCap', tl') := a
      stk' ≠ 0#64 ∧ ext0 stk' = none ∧ st.top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
      cap'.toNat ≤ 0x01000000 ∧ 24 * cap'.toNat ≤ stkCap' ∧ stkCap' < 2 ^ 64 ∧
      stk'.toNat + stkCap' < 2 ^ 64 ∧ 24 * st.frames.length + tl'.length = stkCap' ∧
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty (AllocMap.insert ext0 stk' stkCap') ⋆
        bytes stk' (bytes64 (lvlFramesWords st.frames.reverse) ++ tl') ⋆ F) m1) ?_ ?_
  · rintro _Jr ⟨cap', stk', stkCap', tl'⟩ m1
      ⟨hstk0', hstkNone', htopLt', hcapPos', hcapLe', hstkCapLe', hstkCapLt', hstkFit',
       htotLen', hm1⟩
    dsimp only [Blocks.get]; fsimp [wpl]
    have hwsLen : (lvlFramesWords st.frames.reverse).length = 3 * st.frames.length := by
      rw [lvlFramesWords_length, List.length_reverse]
    obtain ⟨o0, m2⟩ := bytes_u64_push1_p
      (p := stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64))
      (ws := lvlFramesWords st.frames.reverse) (tail := tl')
      st.cur (by omega) (by rw [hwsLen]; omega)
      (by fperm hm1 : (bytes stk' _ ⋆ (LkTwoZoneExtInv rt st.H _ _ ⋆ F)) m1)
      (by rw [hwsLen, hflen]; exact bv64_word3_off0_p stk' st.top)
    refine ⟨o0, ?_⟩
    let stVal : Nat := match st.topL with | .succ _ => 0 | _ => 1
    let frNew : LkLvlFrame := ⟨st.topL, st.cur, stVal, 0#64⟩
    refine wp_fwd_join fun Js4 hJs4 => ?_
    have hpush2 : Js4 (BitVec.ofNat 64 stVal, ()) (storeMem m1 i64
        (stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64)) st.cur) := by
      refine hJs4 _ _ ?_; fsimp [wpl]
      obtain ⟨o1, m3⟩ := bytes_u64_push1_p
        (p := stk' + (st.top * (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64))
        (ws := lvlFramesWords st.frames.reverse ++ [st.cur]) (tail := tl'.drop 8)
        (BitVec.ofNat 64 stVal) (by simp only [List.length_drop]; omega)
        (by simp only [List.length_append, List.length_singleton, List.length_drop, hwsLen]; omega)
        m2 (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
               exact bv64_word3_off_p stk' st.top 1)
      obtain ⟨o2, m4⟩ := bytes_u64_push1_p
        (p := stk' + (st.top * (3 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64))
        (ws := (lvlFramesWords st.frames.reverse ++ [st.cur]) ++ [BitVec.ofNat 64 stVal])
        (tail := (tl'.drop 8).drop 8) 0#64 (by simp only [List.length_drop]; omega)
        (by simp only [List.length_append, List.length_singleton, List.length_drop, hwsLen]; omega)
        m3 (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
               exact bv64_word3_off_p stk' st.top 2)
      rw [show ((lvlFramesWords st.frames.reverse ++ [st.cur]) ++ [BitVec.ofNat 64 stVal]) ++
            [0#64] = lvlFramesWords (frNew :: st.frames).reverse from by
          rw [lvlFramesWords_rev_cons]; simp [frNew, LkLvlFrame.words, List.append_assoc],
        List.drop_drop, List.drop_drop] at m4
      refine ⟨o1, o2, ?_⟩
      have htop1 : (st.top + 1#64).toNat = st.top.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      let m4_val := storeMem
        (storeMem (storeMem m1 i64 (stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64)) st.cur)
          i64 (stk' + (st.top * (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64))
          (BitVec.ofNat 64 stVal))
        i64 (stk' + (st.top * (3 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64)) 0#64
      have hm4_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty (AllocMap.insert ext0 stk' stkCap') ⋆
          (bytes stk' (bytes64 (lvlFramesWords (frNew :: st.frames).reverse) ++ tl'.drop 24) ⋆ F))
          m4_val := by fperm m4
      have hStValLe : stVal ≤ 2 := by dsimp only [stVal]; cases st.topL <;> simp
      have hStValNe2 : stVal ≠ 2 := by dsimp only [stVal]; cases st.topL <;> simp
      have hfin : ∀ (ch : LkLevel) (chp : BitVec 64), LiveLevelIn H0 chp ch →
          frNew.Wf H0 st.H lps lvs → frNew.expectChild = ch →
          lkLevelFrameWorkP st.topL stVal + lkLevelDfsWorkP ch < lkLevelDfsWorkP st.topL →
          Jd (cap', stk', st.top + 1#64, chp, st.hasRes, st.res, 0#32, ()) m4_val := by
        intro ch chp hch0 hfrWf hexp hwk
        let stN : LkLvlLoopSt := ⟨cap', stk', st.top + 1#64, chp, 0#32, st.res, 0#32,
          st.H, stkCap', frNew :: st.frames, tl'.drop 24, ch⟩
        have hOwnEq : stN.ownedList = st.ownedList := by
          simp [stN, LkLvlLoopSt.ownedList, hoom0, hhr0, lvlFramesOwned, frNew,
            LkLvlFrame.owned, hStValNe2]
        rw [hhr0]; refine hJd stN m4_val ?_ ?_ (by dsimp only [stN]; fperm m4)
        · simp only [stN, LkLvlLoopSt.meas, List.map_cons, lkLevelStackWorkP, frNew]
          rw [hoom0, hhr0]; simp only [↓reduceIte]; omega
        · exact ⟨hPin, by rw [hOwnEq]; exact hSt, hstk0', hstkNone', by simp [stN, htop1, hflen],
            by dsimp only [stN]; rw [htop1]; omega, hcapPos', hcapLe', hstkCapLe', hstkCapLt',
            hstkFit', by simp only [stN, List.length_cons, List.length_drop]; omega, Or.inl rfl,
            fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h
              · exact hStValLe
              · exact hstLe f h,
            fun _ => ⟨Or.inl rfl, ⟨hfrWf, hexp, hfrs⟩, fun _ => hch0, (fun h => by cases h)⟩⟩
      have hcurOrig := hcur0
      cases he : st.topL with
      | succ a =>
        rw [he] at hcur0; rcases hcur0 with ⟨chp, hc0, hch0⟩
        exact wpCall env.hGet <| liveCtor_get0_spec_l hSt
          (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono hc0) hm4_w (by simp)
          (hfin a chp hch0 ⟨by dsimp [frNew]; exact hcurOrig, hp, htopDb,
              by dsimp [frNew, stVal]; rw [he]⟩
            (by simp [frNew, LkLvlFrame.expectChild, he])
            (by dsimp [stVal]; rw [he]; simp [lkLevelFrameWorkP, lkLevelDfsWorkP]))
      | max a b =>
        rw [he] at hcur0; rcases hcur0 with ⟨chp, _, hc0, hch0, _⟩
        exact wpCall env.hGet <| liveCtor_get0_spec_l hSt
          (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono hc0) hm4_w (by simp)
          (hfin a chp hch0 ⟨by dsimp [frNew]; exact hcurOrig, hp, htopDb,
              by dsimp [frNew, stVal]; rw [he]; exact Or.inl rfl⟩
            (by simp [frNew, LkLvlFrame.expectChild, stVal, he])
            (by dsimp [stVal]; rw [he]; simp [lkLevelFrameWorkP, lkLevelDfsWorkP]; omega))
      | imax a b =>
        rw [he] at hcur0; rcases hcur0 with ⟨chp, _, hc0, hch0, _⟩
        exact wpCall env.hGet <| liveCtor_get0_spec_l hSt
          (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono hc0) hm4_w (by simp)
          (hfin a chp hch0 ⟨by dsimp [frNew]; exact hcurOrig, hp, htopDb,
              by dsimp [frNew, stVal]; rw [he]; exact Or.inl rfl⟩
            (by simp [frNew, LkLvlFrame.expectChild, stVal, he])
            (by dsimp [stVal]; rw [he]; simp [lkLevelFrameWorkP, lkLevelDfsWorkP]; omega))
      | _ => rw [he] at hcomp; exact False.elim hcomp
    cases he : st.topL with
    | succ _ =>
      have hsv : stVal = 0 := by dsimp [stVal]; rw [he]
      dsimp only [lkLvlTagP]; fsimp [wpl]; exact jnz_p rfl (by simpa [hsv] using hpush2)
    | max _ _ | imax _ _ =>
      have hsv : stVal = 1 := by dsimp [stVal]; rw [he]
      dsimp only [lkLvlTagP]; fsimp [wpl]; exact jnz_np (by decide) (by simpa [hsv] using hpush2)
    | _ => rw [he] at hcomp; exact False.elim hcomp
  · intro Jr hJr; fsimp [wpl]; by_cases hfull : st.top = st.cap
    · refine jnz_p hfull ?_
      obtain ⟨hncap, huleF, hnsz, hnszNe⟩ := bv64_stk3_realloc_p hcapPos hcapLe
      have hoomStep : ∀ m1, (LkTwoZoneExtInv rt st.H LkPersistMap.empty
          (AllocMap.insert ext0 st.stk st.stkCap) ⋆
          bytes st.stk (bytes64 (lvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F) m1 →
          L { st with oom := 1#32 }.proj m1 := fun m1 hm1 =>
        hL { st with oom := 1#32 } m1
          (by dsimp only [LkLvlLoopSt.meas]; rw [hoom0, hhr0]; simp)
          ⟨hPin, by simpa [LkLvlLoopSt.ownedList, hoom0, hhr0] using hSt,
            hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit,
            htotLen, Or.inr rfl, hstLe, fun h => by cases h⟩ hm1
      refine jnz_f huleF ?_
      by_cases hbig : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : BitVec 64)) = true
      · exact jnz_t hbig (hoomStep m hm)
      · have hsm := Bool.eq_false_iff.mpr hbig
        have hncapLe : (st.cap <<< (1 : BitVec 64)).toNat ≤ 0x01000000 := by
          unfold BitVec.ult at hsm; simp at hsm; omega
        refine jnz_f hsm ?_
        have hbsLen : (bytes64 (lvlFramesWords st.frames.reverse) ++ st.tail).length =
            st.stkCap := by
          rw [List.length_append, bytes64_length_eq, lvlFramesWords_length, List.length_reverse]
          omega
        refine wpCall env.hRealloc <| lkTwoZoneExt_realloc_buf hstk0 hnszNe (by omega) hbsLen
          hstkNone hm fun np m1 hresR => ?_
        rcases hresR with ⟨rfl, hm1⟩ | ⟨newCap, bs', hnp0, hnewLe, _, _, hnpFit,
          hnpNone, hbs'Len, hpre', hm1⟩
        · fsimp [wpl]; exact jnz_p rfl (hoomStep m1 hm1)
        · fsimp [wpl]; refine jnz_np hnp0 ?_
          have hwsLen : (lvlFramesWords st.frames.reverse).length = 3 * st.frames.length := by
            rw [lvlFramesWords_length, List.length_reverse]
          have hnewLt : newCap < 2 ^ 64 := by omega
          rw [bytes_u64_realloc_eq hpre' (by rw [hwsLen]; omega) (by
            rw [hwsLen]; change _ ≤ ((st.cap <<< (1 : BitVec 64)) * (24 : BitVec 64)).toNat
            rw [hnsz]; omega)] at hm1
          have hnewLe' : 24 * (2 * st.cap.toNat) ≤ newCap := by
            change ((st.cap <<< (1 : BitVec 64)) * (24 : BitVec 64)).toNat ≤ newCap at hnewLe
            rwa [hnsz] at hnewLe
          rw [hoom0]
          exact hJr (st.cap <<< (1 : BitVec 64), np, newCap,
              bs'.drop (8 * (lvlFramesWords st.frames.reverse).length)) m1
            ⟨hnp0, hnpNone, by rw [hncap]; omega, by rw [hncap]; omega, hncapLe,
              by rw [hncap]; exact hnewLe', hnewLt, hnpFit,
              by rw [List.length_drop, hbs'Len, hwsLen]; omega, hm1⟩
    · refine jnz_np hfull ?_; rw [hoom0]
      exact hJr (st.cap, st.stk, st.stkCap, st.tail) m
        ⟨hstk0, hstkNone,
          by have : st.top.toNat ≠ st.cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h); omega,
          hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hm⟩

private theorem lvlFramesOk_top_nb {H0 H : LkHeapMap} {lps : List LkName} {lvs : List LkLevel}
    {u0 : LkLevel} (hnb0 : LkLevelNatsBound u0) :
    ∀ {frames : List LkLvlFrame} {topL : LkLevel},
      LkLvlFramesOk H0 H lps lvs u0 frames topL → LkLevelNatsBound topL
  | [], _, h => h ▸ hnb0
  | fr :: rest, topL, ⟨⟨_, _, _, hstWf⟩, hexp, hrest⟩ => by
    have hfrNb : LkLevelNatsBound fr.orig := lvlFramesOk_top_nb hnb0 hrest
    dsimp only [LkLvlFrame.StWf, LkLvlFrame.expectChild] at hstWf hexp
    cases ho : fr.orig with
    | succ a => rw [ho] at hexp hfrNb; dsimp only at hexp; rw [← hexp]; exact hfrNb
    | max a b =>
      rw [ho] at hstWf hexp hfrNb; dsimp only at hstWf hexp
      rcases hstWf with h1 | ⟨h2, _, _, _, _⟩
      · simp only [h1, ↓reduceIte] at hexp; rw [← hexp]; exact hfrNb.1
      · simp only [h2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hexp; rw [← hexp]; exact hfrNb.2
    | imax a b =>
      rw [ho] at hstWf hexp hfrNb; dsimp only at hstWf hexp
      rcases hstWf with h1 | ⟨h2, _, _, _, _⟩
      · simp only [h1, ↓reduceIte] at hexp; rw [← hexp]; exact hfrNb.1
      · simp only [h2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hexp; rw [← hexp]; exact hfrNb.2
    | _ => rw [ho] at hstWf; exact False.elim hstWf

private theorem lk_lvl_inst_ascent_bin_pin_wp {Γ : Env} {M : Nat}
    {rt pool u0p psp vsp sraw : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext0 : AllocMap} {u0 : LkLevel} {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {B L Jc : Cont LvlLoopTs} {Ja : Cont LvlAscTs} {st : LkLvlLoopSt}
    {fr : LkLvlFrame} {rest : List LkLvlFrame} {m : Mem 64}
    (env : LkLvlPinEnv Γ) (hFr0 : LkExtFramed ext0 F) (hPinBase : LkPinBase H0 R)
    (hnb0 : LkLevelNatsBound u0) (hlvNb : ∀ v ∈ lvs, LkLevelNatsBound v)
    (hps : lps ≠ []) (hvs : lvs ≠ [])
    (hinv : LkLvlLoopInv M H0 R ext0 u0 lps lvs st)
    (hfrEq : st.frames = fr :: rest) (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hst2 : fr.st = 2) (hm : LkLvlLoopMem rt ext0 F st m)
    (hJa : LvlAscContOk M rt H0 R ext0 u0 lps lvs F st Ja) :
    wp Γ Q X (lvlAscentBinExpr rt pool u0p psp vsp sraw B L Jc Ja
      fr.origp (BitVec.ofNat 64 fr.st) st.proj) m := by
  have hFrSt := lvl_st_framed hFr0 hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.1
    hinv.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hinv with ⟨hPin, hSt, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, _, hstLe, hok⟩
  obtain ⟨_, hfrs, _, hhr1Ok⟩ := hok hoom0
  obtain ⟨r2, hresR, hresRel, hresDb⟩ := hhr1Ok hhr1
  rw [hfrEq] at hfrs hflen htotLen hstLe hFrSt
  rcases hfrs with ⟨⟨horig0, horigHp, horigDb, hstWf⟩, hexp, hrest⟩
  simp only [List.length_cons] at hflen htotLen
  obtain ⟨htpSub, htlPop⟩ := lvl_pop_arith_p (fr := fr) hflen htotLen
  have hfitL : 24 * (rest.length + 1) + st.tail.length < 2 ^ 64 := by omega
  have haddr2 := bv64_word3_off_p st.stk (st.top - 1#64) 2; rw [htpSub] at haddr2
  unfold LkLvlLoopMem at hm; rw [hfrEq] at hm
  unfold LvlAscContOk LkLvlLoopMem at hJa
  dsimp only [lvlAscentBinExpr, lvlAscentExpr, lvlIterExpr, lvlLoopRoot, kFL, kLetL, kCallL,
    kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kLoadL, kL0L, lk_level_instantiate_body, Blocks.get,
    LkLvlLoopSt.proj]
  fsimp [wpl]
  refine stk3_load_word_p 2 fr.lhs (by decide) rfl hfitL
    (by fperm hm : (bytes st.stk _ ⋆ (LkTwoZoneExtInv rt st.H _ _ ⋆ F)) m) haddr2 ?_
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty (AllocMap.insert ext0 st.stk st.stkCap) ⋆
      (bytes st.stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F)) m := by
    fperm hm
  have hbin : ∃ (isMax : Bool) (u1 u2 r1 : LkLevel),
      fr.orig = (if isMax then .max u1 u2 else .imax u1 u2) ∧
      LiveLevelIn st.H fr.lhs r1 ∧ v2LevelInstRel lps lvs u1 r1 ∧
      r1.DepthBounded ∧ st.topL = u2 := by
    dsimp only [LkLvlFrame.StWf, LkLvlFrame.expectChild] at hstWf hexp
    cases ho : fr.orig with
    | max a b =>
      rw [ho] at hstWf hexp; dsimp only at hstWf hexp
      rcases hstWf with h1 | ⟨_, la, hl, hrel, hdbL⟩; · omega
      simp only [hst2] at hexp; exact ⟨true, a, b, la, rfl, hl, hrel, hdbL, hexp.symm⟩
    | imax a b =>
      rw [ho] at hstWf hexp; dsimp only at hstWf hexp
      rcases hstWf with h1 | ⟨_, la, hl, hrel, hdbL⟩; · omega
      simp only [hst2] at hexp; exact ⟨false, a, b, la, rfl, hl, hrel, hdbL, hexp.symm⟩
    | succ _ => rw [ho] at hstWf; dsimp only at hstWf; omega
    | _ => rw [ho] at hstWf; exact False.elim hstWf
  rcases hbin with ⟨isMax, u1, u2, r1, hfrOrigEq, hlhsR, hlhsRel, hlhsDb, htopLEq⟩
  rw [htopLEq] at hresRel
  have hmkRel : v2LevelInstRel lps lvs fr.orig
      (if isMax then LkLevel.mkMax r1 r2 else LkLevel.mkIMax r1 r2) := by
    cases isMax
    · rw [hfrOrigEq] at horigHp ⊢
      exact ((v2LevelInstRel_ctors hps hvs).2.2.2 u1 u2 r1 r2 horigHp hlhsRel hresRel).1
    · rw [hfrOrigEq] at horigHp ⊢
      exact ((v2LevelInstRel_ctors hps hvs).2.2.1 u1 u2 r1 r2 horigHp hlhsRel hresRel).1
  let Rrest := rcAddList R (lvlFramesOwned rest)
  have hOwnEq : rcAddList R st.ownedList = rcAdd1 (rcAdd1 Rrest fr.lhs) st.res := by
    simp only [LkLvlLoopSt.ownedList, hoom0, hhr1, and_self, ↓reduceIte, hfrEq, lvlFramesOwned,
      List.flatMap_cons, LkLvlFrame.owned, hst2, List.singleton_append, rcAddList, Rrest]
  have hStCur : LkAlgHeapInvLe M st.H (rcAdd1 (rcAdd1 Rrest fr.lhs) st.res) := hOwnEq ▸ hSt
  refine wp_join_state1 (t := i32) (α := BitVec 32) id
    (fun unc m1 => m1 = m ∧ (unc = 0#32 ∨ (unc = 1#32 ∧
      v2LevelInstRel lps lvs fr.orig fr.orig))) ?_ ?_
  · rintro _Junc unc m1 ⟨hm1Eq, hunc⟩; subst hm1Eq
    refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap) Prod.fst
      (fun p m2 => LkHeapPin st.H p.2 ∧
        LkAlgHeapInvLe M p.2 (if p.1 = 0#64 then rcAdd1 (rcAdd1 Rrest fr.lhs) st.res
          else rcAdd1 (rcAdd1 (rcAdd1 Rrest fr.lhs) st.res) p.1) ∧
        (LkTwoZoneExtInv rt p.2 LkPersistMap.empty (AllocMap.insert ext0 st.stk st.stkCap) ⋆
          (bytes st.stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F)) m2 ∧
        (p.1 ≠ 0#64 → ∃ rL, LiveLevelIn p.2 p.1 rL ∧ v2LevelInstRel lps lvs fr.orig rL ∧
          rL.DepthBounded)) ?_ ?_
    · rintro _Jout ⟨out', H2⟩ m2 ⟨hPin12, hSt2, hm2, hout2⟩
      have hPin02 : LkHeapPin H0 H2 := lkHeapPin_trans hPin hPin12
      let Rafter : BitVec 64 → Nat := if out' = 0#64 then Rrest else rcAdd1 Rrest out'
      have hSt2Re : LkAlgHeapInvLe M H2 (rcAdd1 (rcAdd1 Rafter st.res) fr.lhs) := by
        have hEq : (if out' = 0#64 then rcAdd1 (rcAdd1 Rrest fr.lhs) st.res
            else rcAdd1 (rcAdd1 (rcAdd1 Rrest fr.lhs) st.res) out') =
            rcAdd1 (rcAdd1 Rafter st.res) fr.lhs := by
          funext q; by_cases ho : out' = 0#64 <;> simp [Rafter, ho, rcAdd1] <;> omega
        exact hEq ▸ hSt2
      have hRge1 : ∀ q, R q ≤ rcAdd1 Rafter st.res q := fun q => by
        have h1 := lvl_rc_ge_pin R (lvlFramesOwned rest) q
        by_cases ho : out' = 0#64 <;> simp [Rafter, Rrest, ho, rcAdd1] at h1 ⊢ <;> omega
      have hRge2 : ∀ q, R q ≤ Rafter q := fun q => by
        have h1 := lvl_rc_ge_pin R (lvlFramesOwned rest) q
        by_cases ho : out' = 0#64 <;> simp [Rafter, Rrest, ho, rcAdd1] at h1 ⊢ <;> omega
      refine wpCall env.hDec <| lkAlgLe_dec_pin hFrSt hPinBase hPin02 hRge1 hSt2Re hm2
        fun _ H3 m3 hPin03 hle23 _ hSt3 hm3 =>
        wpCall env.hDec <| lkAlgLe_dec_pin hFrSt hPinBase hPin03 hRge2 hSt3 hm3
          fun _ H4 m4 hPin04 hle34 _ hSt4 hm4 => wp_fwd_join fun J5 hJ5 => ?_
      have hm4p : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
          (AllocMap.insert ext0 st.stk st.stkCap) ⋆
          bytes st.stk (bytes64 (lvlFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
          F) m4 := by rw [← bytes64_lvl_pop]; fperm hm4
      have hSubR : ∀ q, rcSupp Rafter q → rcSupp (rcAdd1 Rafter st.res) q := fun q hq => by
        unfold rcSupp at hq ⊢; unfold rcAdd1; omega
      have hle23A : LkHeapLeOn (HeapReach H2 (rcSupp Rafter)) H2 H3 :=
        hle23.anti (heapReach_mono_root hSubR)
      have hfp2 : LiveFootprint H2 (HeapReach H2 (rcSupp Rafter)) :=
        liveFootprint_reach hSt2Re.2.1 fun q hq =>
          hSt2Re.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; unfold rcAdd1; omega)
      have hle24 : LkHeapLeOn (HeapReach H2 (rcSupp Rafter)) H2 H4 :=
        hle23A.trans (hle34.anti (heapReach_of_heapLeOn hfp2 hle23A fun _ h => TwoZoneReach.root h))
      have hrest2 := lvlFramesOk_mono hPin12.1 hrest
      have hrest4 : LkLvlFramesOk H0 H4 lps lvs u0 rest fr.orig :=
        lvlFramesOk_mono_on (heapClosed_reach H2 _) hle24 (fun p hp =>
          TwoZoneReach.root (by
            have h1 := lvl_rcSupp_of_mem (R := R) hp
            unfold rcSupp at h1 ⊢
            by_cases ho : out' = 0#64 <;> simp [Rafter, Rrest, ho, rcAdd1] <;>
              omega)) hrest2
      fsimp [wpl]; by_cases ho0 : out' = 0#64
      · have hSt4O : LkAlgHeapInvLe M H4 (rcAddList R (lvlFramesOwned rest)) := by
          simpa [Rafter, Rrest, ho0] using hSt4
        refine jnz_p ho0 (hJ5 _ m4 (hJa { st with
          top := st.top - 1#64, oom := 1#32, H := H4,
          frames := rest, tail := bytes64 fr.words ++ st.tail } m4 ?_
          ⟨hPin04, by simpa [LkLvlLoopSt.ownedList] using hSt4O,
            hstk0, hstkNone, htpSub.symm,
              by change (st.top - 1#64).toNat ≤ st.cap.toNat; rw [htpSub]; omega,
            hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htlPop, Or.inr rfl,
            fun f hf => hstLe f (List.mem_cons_of_mem fr hf), fun h => by cases h⟩
          hm4p rfl rfl))
        simp only [LkLvlLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWorkP, hoom0, hhr1]
        simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]; omega
      · obtain ⟨rL, houtL2, houtRel, houtDb⟩ := hout2 ho0
        have houtL4 : LiveLevelIn H4 out' rL :=
          liveLevelIn_mono_on hle24 (heapClosed_reach H2 _)
            (TwoZoneReach.root (by unfold rcSupp; simp [Rafter, ho0, rcAdd1])) houtL2
        have hSt4Ok : LkAlgHeapInvLe M H4 (rcAddList R (out' :: lvlFramesOwned rest)) := by
          simpa [Rafter, Rrest, ho0, rcAddList] using hSt4
        refine jnz_np ho0 (hJ5 _ m4 (by
          rw [hhr1]
          exact hJa { st with
            top := st.top - 1#64, hasRes := 1#32, res := out', H := H4,
            frames := rest, tail := bytes64 fr.words ++ st.tail, topL := fr.orig } m4
            (by simp only [LkLvlLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWorkP, hoom0, hhr1,
                  hst2, lkLevelFrameWorkP]; cases fr.orig <;> simp <;> omega)
            ⟨hPin04, by simpa [LkLvlLoopSt.ownedList, hoom0] using hSt4Ok,
              hstk0, hstkNone, htpSub.symm,
              by change (st.top - 1#64).toNat ≤ st.cap.toNat; rw [htpSub]; omega,
              hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htlPop, Or.inl hoom0,
              fun f hf => hstLe f (List.mem_cons_of_mem fr hf),
              fun _ => ⟨Or.inr rfl, hrest4, (fun h => by cases h),
                fun _ => ⟨rL, houtL4, houtRel, houtDb⟩⟩⟩
            hm4p rfl rfl))
    · intro Jout hJout
      fsimp [wpl]; rcases hunc with rfl | ⟨rfl, hselfRel⟩
      · refine jnz_ne_f rfl ?_
        have horigH : LiveLevelIn st.H fr.origp fr.orig := liveLevelIn_mono hPin.1 horig0
        refine wpCall env.hTag <| liveLevel_objTag_spec_l hStCur horigH hm_w ?_
        refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap) Prod.fst
          (fun p m2 => LkHeapPin st.H p.2 ∧
            LkAlgHeapInvLe M p.2 (if p.1 = 0#64 then rcAdd1 (rcAdd1 Rrest fr.lhs) st.res
              else rcAdd1 (rcAdd1 (rcAdd1 Rrest fr.lhs) st.res) p.1) ∧
            (LkTwoZoneExtInv rt p.2 LkPersistMap.empty (AllocMap.insert ext0 st.stk st.stkCap) ⋆
              (bytes st.stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F)) m2 ∧
            (p.1 ≠ 0#64 → ∃ rL, LiveLevelIn p.2 p.1 rL ∧ v2LevelInstRel lps lvs fr.orig rL ∧
              rL.DepthBounded))
          (fun _ p m2 hp => hJout p m2 hp) fun Jmk hJmk => ?_
        have hfrNb : LkLevelNatsBound fr.orig := lvlFramesOk_top_nb hnb0 hrest
        have hu12Nb : LkLevelNatsBound u1 ∧ LkLevelNatsBound u2 := by
          cases isMax <;> rw [hfrOrigEq] at hfrNb <;> exact hfrNb
        have hlhsNb : LkLevelNatsBound r1 := v2LevelInstRel_natsBound hlvNb hu12Nb.1 hlhsRel
        have hresNb : LkLevelNatsBound r2 := v2LevelInstRel_natsBound hlvNb hu12Nb.2 hresRel
        cases isMax
        · rw [hfrOrigEq]; dsimp [lkLvlTagP]; fsimp [wpl]; refine jnz_np (by decide) ?_
          exact wpCall env.hMkIMax ⟨M, st.H, rcAdd1 (rcAdd1 Rrest fr.lhs) st.res,
            AllocMap.insert ext0 st.stk st.stkCap, _, r1, r2,
            hFrSt, hStCur, hlhsR, hresR, hlhsDb, hresDb, hlhsNb, hresNb,
            hm_w, fun r H2 m2 hP2 hS2 hm2 hr =>
              hJmk (r, H2) m2 ⟨hP2, hS2, hm2, fun hr0 =>
                let ⟨hl, hd⟩ := hr hr0; ⟨LkLevel.mkIMax r1 r2, hl, by simpa using hmkRel, hd⟩⟩⟩
        · rw [hfrOrigEq]; dsimp [lkLvlTagP]; fsimp [wpl]
          exact wpCall env.hMkMax ⟨M, st.H, rcAdd1 (rcAdd1 Rrest fr.lhs) st.res,
            AllocMap.insert ext0 st.stk st.stkCap, _, r1, r2,
            hFrSt, hStCur, hlhsR, hresR, hlhsDb, hresDb, hlhsNb, hresNb,
            hm_w, fun r H2 m2 hP2 hS2 hm2 hr =>
              hJmk (r, H2) m2 ⟨hP2, hS2, hm2, fun hr0 =>
                let ⟨hl, hd⟩ := hr hr0; ⟨LkLevel.mkMax r1 r2, hl, by simpa using hmkRel, hd⟩⟩⟩
      · refine jnz_ne_t (by decide) ?_
        have horigH : LiveLevelIn st.H fr.origp fr.orig := liveLevelIn_mono hPin.1 horig0
        have horigNe : fr.origp ≠ 0#64 := liveLevel_ptr_ne0_l horigH
        exact wpCall env.hInc <| lkAlgLe_inc hStCur (liveLevel_liveObjAt_l horigH) hm_w
          fun m2 hle2 hSt2 hm2 =>
            hJout (fr.origp, st.H.incAtN fr.origp 1) m2
              ⟨lkHeapPin_incAtN fr.origp (lkHeapPin_refl st.H),
               by rw [ite_eq_right horigNe]; exact hSt2, hm2,
               fun _ => ⟨fr.orig, liveLevelIn_mono hle2 horigH, hselfRel, horigDb⟩⟩
  · intro Junc hJunc
    have horigH : LiveLevelIn st.H fr.origp fr.orig := liveLevelIn_mono hPin.1 horig0
    have getOrig : ∀ (idx : Bool) (Q' : Post [i64]),
        (∀ p, LiveLevelIn st.H p (if idx then u2 else u1) → Q' (p, ()) m) →
        lkCtorGetSpec (fr.origp, if idx then 1#32 else 0#32, ()) m Q' X := fun idx Q' hk => by
      cases isMax <;> rw [hfrOrigEq] at horigH <;> rcases horigH with ⟨p0, p1, hc, hp0, hp1⟩ <;>
        cases idx
      · exact liveCtor_get0_spec_l hStCur hc hm_w (by simp) (hk p0 hp0)
      · exact liveCtor_get1_spec_l hStCur hc hm_w (by simp) (hk p1 hp1)
      · exact liveCtor_get0_spec_l hStCur hc hm_w (by simp) (hk p0 hp0)
      · exact liveCtor_get1_spec_l hStCur hc hm_w (by simp) (hk p1 hp1)
    refine wpCall env.hGet <| getOrig false _ fun u1p hu1p => ?_; fsimp [wpl]
    by_cases hlEq : fr.lhs = u1p
    · refine jnz_p hlEq ?_; subst u1p
      refine wp_join_state1 (t := i32) (α := BitVec 32) id
        (fun unc m1 => m1 = m ∧ (unc = 0#32 ∨ (unc = 1#32 ∧
          v2LevelInstRel lps lvs fr.orig fr.orig)))
        (fun _ unc m1 h => hJunc unc m1 h) fun Junc2 hJunc2 => ?_
      refine wpCall env.hGet <| getOrig true _ fun u2p hu2p => ?_; fsimp [wpl]
      by_cases hrEq : st.res = u2p
      · refine jnz_p hrEq ?_; subst u2p
        have hu1Eq : r1 = u1 := liveLevelIn_func hStCur.1 hlhsR hu1p
        have hu2Eq : r2 = u2 := liveLevelIn_func hStCur.1 hresR hu2p
        have hselfRel : v2LevelInstRel lps lvs fr.orig fr.orig := by
          cases isMax <;> rw [hfrOrigEq] at horigHp ⊢
          · exact ((v2LevelInstRel_ctors hps hvs).2.2.2 u1 u2 r1 r2 horigHp hlhsRel hresRel).2
              hu1Eq hu2Eq
          · exact ((v2LevelInstRel_ctors hps hvs).2.2.1 u1 u2 r1 r2 horigHp hlhsRel hresRel).2
              hu1Eq hu2Eq
        exact hJunc2 1#32 m ⟨rfl, Or.inr ⟨rfl, hselfRel⟩⟩
      · exact jnz_np hrEq (hJunc2 0#32 m ⟨rfl, Or.inl rfl⟩)
    · exact jnz_np hlEq (hJunc 0#32 m ⟨rfl, Or.inl rfl⟩)

private theorem lk_lvl_inst_iter_pin_wp {Γ : Env} {M : Nat}
    {rt pool u0p psp vsp sraw : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext0 : AllocMap} {u0 : LkLevel} {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {B L : Cont LvlLoopTs}
    {st : LkLvlLoopSt} {m : Mem 64}
    (env : LkLvlPinEnv Γ) (hFr0 : LkExtFramed ext0 F) (hPinBase : LkPinBase H0 R)
    (hdb0 : u0.DepthBounded) (hlvDb : ∀ v ∈ lvs, v.DepthBounded)
    (hnb0 : LkLevelNatsBound u0) (hlpsNb : ∀ nm ∈ lps, LkNameNatsBound nm)
    (hlvNb : ∀ v ∈ lvs, LkLevelNatsBound v)
    (hps : lps ≠ []) (hvs : lvs ≠ []) (hps0 : LiveLpsIn H0 psp lps) (hvs0 : LiveLevelsIn H0 vsp lvs)
    (hinv : LkLvlLoopInv M H0 R ext0 u0 lps lvs st) (hm : LkLvlLoopMem rt ext0 F st m)
    (hB : ∀ st' m', LkLvlBrkInv M H0 R ext0 u0 lps lvs st' → LkLvlLoopMem rt ext0 F st' m' →
      B st'.proj m')
    (hL : LvlContOk M rt H0 R ext0 u0 lps lvs F st L) :
    wp Γ Q X (lvlIterExpr rt pool u0p psp vsp sraw B L st.proj) m := by
  have hinvFull := hinv
  have hFrSt := lvl_st_framed hFr0 hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.1
    hinv.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hinv with ⟨hPin, hSt, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, hoomOr, hstLe, hok⟩
  simp only [lvlIterExpr, lvlLoopRoot, kFL, kLetL, kCallL, kJnzEL, kGrpB0L, kGrpEL,
    kL0L, lk_level_instantiate_body, Blocks.get, LkLvlLoopSt.proj, ↓reduceDIte]
  rcases hoomOr with hoom0 | hoom1
  · apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (beq_iff_eq.mpr hoom0) (wp_fwd_join fun Jc hJc => ?_)
    have hJc' : LvlContOk M rt H0 R ext0 u0 lps lvs F st Jc :=
      fun st' m' hmt hi' hm' => hJc _ m' (hL st' m' hmt hi' hm')
    obtain ⟨hhrOr, hfrs, hhr0Ok, hhr1Ok⟩ := hok hoom0
    have htopDb := lvlFramesOk_top_props hdb0 hfrs
    have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
        (AllocMap.insert ext0 st.stk st.stkCap) ⋆
        (bytes st.stk (bytes64 (lvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F)) m := by
      unfold LkLvlLoopMem at hm; fperm hm
    apply FC.Head.head_wp_cmp_eq rfl rfl
    rcases hhrOr with hhr0 | hhr1
    · refine jnz_t (beq_iff_eq.mpr hhr0) (wp_fwd_join fun Jd hJd => ?_)
      have hJd' : LvlContOk M rt H0 R ext0 u0 lps lvs F st Jd :=
        fun st' m' hmt hi' hm' => hJd _ m' (hJc' st' m' hmt hi' hm')
      have hcur0 := hhr0Ok hhr0
      have hcurH := liveLevelIn_mono hPin.1 hcur0
      have hStF : LkAlgHeapInvLe M st.H (rcAddList R (lvlFramesOwned st.frames)) := by
        simpa [LkLvlLoopSt.ownedList, hoom0, hhr0] using hSt
      refine wpCall env.hHasP <| lkAlgRc_level_has_param hcurH htopDb hm_w ?_
      cases hhp : st.topL.structHasParam with
      | false =>
        fsimp [wpl]; refine jnz_p rfl ?_
        exact wpCall env.hInc <| lkAlgLe_inc hStF (liveLevel_liveObjAt_l hcurH) hm_w
          fun m1 hle1 hSt1 hm1 =>
            hJd' { st with hasRes := 1#32, res := st.cur, H := st.H.incAtN st.cur 1 } m1
              (by dsimp only [LkLvlLoopSt.meas]; rw [hoom0, hhr0]
                  have := lkLevelDfsWorkP_ge2 st.topL; simp; omega)
              ⟨lkHeapPin_incAtN st.cur hPin,
               by simpa [LkLvlLoopSt.ownedList, hoom0, rcAddList] using hSt1,
               hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit,
               htotLen, Or.inl hoom0, hstLe, fun _ => ⟨Or.inr rfl, lvlFramesOk_mono hle1 hfrs,
                 (fun h => by cases h), fun _ =>
                   ⟨st.topL, liveLevelIn_mono hle1 hcurH,
                    v2LevelInstRel_self st.topL (Or.inl hhp), htopDb⟩⟩⟩
              (by unfold LkLvlLoopMem; dsimp only; fperm hm1)
      | true =>
        fsimp [wpl]; refine jnz_np (by decide) ?_
        refine wpCall env.hTag <| liveLevel_objTag_spec_l hStF hcurH hm_w
          (wp_fwd_join fun Jd2 hJd2 => ?_)
        have hJd2' : LvlContOk M rt H0 R ext0 u0 lps lvs F st Jd2 :=
          fun st' m' hmt hi' hm' => hJd2 _ m' (hJd' st' m' hmt hi' hm')
        have htagCases :
            (∃ nm, st.topL = .param nm ∧ lkLvlTagP st.topL = 4#32) ∨
            (lkLvlTagP st.topL ≠ 4#32 ∧
              match st.topL with | .succ _ | .max _ _ | .imax _ _ => True | _ => False) := by
          cases he : st.topL with
          | zero | mvar _ => rw [he] at hhp; simp [LkLevel.structHasParam] at hhp
          | param nm => exact Or.inl ⟨nm, rfl, rfl⟩
          | succ _ | max _ _ | imax _ _ => exact Or.inr ⟨by dsimp [lkLvlTagP]; decide, trivial⟩
        apply FC.Head.head_wp_cmp_eq rfl rfl
        rcases htagCases with ⟨nm, he, htag4⟩ | ⟨htagNe, hcomp⟩
        · refine jnz_t (beq_iff_eq.mpr htag4) ?_
          rw [he] at hcurH; rcases hcurH with ⟨nmp, hcP, hnmH⟩
          refine wpCall env.hGet <| liveCtor_get0_spec_l hStF hcP hm_w (by simp) ?_
          have hnmNb : LkNameNatsBound nm := by
            have := lvlFramesOk_top_nb hnb0 hfrs; rw [he] at this; exact this
          refine wpCall env.hLkP <| ⟨rt, M, st.H, rcAddList R (lvlFramesOwned st.frames),
            AllocMap.insert ext0 st.stk st.stkCap, _, lps, lvs, nm, hStF,
            liveLpsIn_mono hPin.1 hps0, liveLevelsIn_mono hPin.1 hvs0, hnmH, hlpsNb, hnmNb,
            hm_w, ?_⟩
          have hparamRel := (v2LevelInstRel_ctors hps hvs).1 nm
          cases hlk : lkLookupParam lps lvs nm with
          | none =>
            refine wp_fwd_join fun Jp hJp => ?_; fsimp [wpl]; refine jnz_ne_f rfl ?_
            have hcurH' : LiveLevelIn st.H st.cur st.topL := liveLevelIn_mono hPin.1 hcur0
            exact wpCall env.hInc <| lkAlgLe_inc hStF (liveLevel_liveObjAt_l hcurH') hm_w
              fun m1 hle1 hSt1 hm1 =>
                hJp _ m1 (hJd2'
                  { st with hasRes := 1#32, res := st.cur, H := st.H.incAtN st.cur 1 } m1
                  (by dsimp only [LkLvlLoopSt.meas]; rw [hoom0, hhr0]
                      have := lkLevelDfsWorkP_ge2 st.topL; simp; omega)
                  ⟨lkHeapPin_incAtN st.cur hPin,
                   by simpa [LkLvlLoopSt.ownedList, hoom0, rcAddList] using hSt1,
                   hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit,
                   htotLen, Or.inl hoom0, hstLe, fun _ => ⟨Or.inr rfl, lvlFramesOk_mono hle1 hfrs,
                     (fun h => by cases h), fun _ => by
                       rw [hlk, Option.getD_none, ← he] at hparamRel
                       exact ⟨st.topL, liveLevelIn_mono hle1 hcurH', hparamRel, htopDb⟩⟩⟩
                  (by unfold LkLvlLoopMem; dsimp only; fperm hm1))
          | some v =>
            intro vp hvp0 hvpH
            refine wp_fwd_join fun Jp hJp => ?_; fsimp [wpl]; refine jnz_ne_t hvp0 ?_
            have hvDb : v.DepthBounded := hlvDb v (lkLookupParam_mem_p hlk)
            exact wpCall env.hInc <| lkAlgLe_inc hStF (liveLevel_liveObjAt_l hvpH) hm_w
              fun m1 hle1 hSt1 hm1 =>
                hJp _ m1 (hJd2' { st with hasRes := 1#32, res := vp, H := st.H.incAtN vp 1 } m1
                  (by dsimp only [LkLvlLoopSt.meas]; rw [hoom0, hhr0]
                      have := lkLevelDfsWorkP_ge2 st.topL; simp; omega)
                  ⟨lkHeapPin_incAtN vp hPin,
                   by simpa [LkLvlLoopSt.ownedList, hoom0, rcAddList] using hSt1,
                   hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit,
                   htotLen, Or.inl hoom0, hstLe, fun _ => ⟨Or.inr rfl, lvlFramesOk_mono hle1 hfrs,
                     (fun h => by cases h), fun _ => by
                       rw [hlk, Option.getD_some] at hparamRel; rw [he]
                       exact ⟨v, liveLevelIn_mono hle1 hvpH, hparamRel, hvDb⟩⟩⟩
                  (by unfold LkLvlLoopMem; dsimp only; fperm hm1))
        · refine jnz_f (beq_false_of_ne htagNe) ?_
          exact lk_lvl_inst_push_pin_wp (pool := pool) (u0p := u0p) (psp := psp) (vsp := vsp)
            (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd := Jd2) env hdb0 hinvFull
            hoom0 hhr0 hhp hcomp hm hL hJd2'
    · refine jnz_f (by dsimp only [Arg.val]; rw [hhr1]; decide) ?_
      obtain ⟨rRes, hresR, hresRel, hresDb⟩ := hhr1Ok hhr1
      fsimp [wpl]; cases hfrEq : st.frames with
      | nil =>
        have htop0 : st.top = 0#64 := BitVec.eq_of_toNat_eq (by
          rw [hfrEq, List.length_nil] at hflen; exact hflen.symm)
        rw [hfrEq] at hfrs; subst hfrs
        exact jnz_p htop0 (hB st m ⟨hinvFull, fun _ => ⟨hfrEq, hhr1, rRes, hresR, hresRel,
          hresDb⟩⟩ hm)
      | cons fr rest =>
        rw [hfrEq] at hfrs hflen htotLen hstLe hFrSt
        rcases hfrs with ⟨⟨horig0, horigHp, horigDb, hstWf⟩, hexp, hrest⟩
        simp only [List.length_cons] at hflen htotLen
        have htopNe0 : st.top ≠ 0#64 := fun h => by
          have := congrArg BitVec.toNat h; simp at this; omega
        obtain ⟨htpSub, htlPop⟩ := lvl_pop_arith_p (fr := fr) hflen htotLen
        have hfitL : 24 * (rest.length + 1) + st.tail.length < 2 ^ 64 := by omega
        have haddr0 := bv64_word3_off0_p st.stk (st.top - 1#64); rw [htpSub] at haddr0
        have haddr1 := bv64_word3_off_p st.stk (st.top - 1#64) 1; rw [htpSub] at haddr1
        have haddr2 := bv64_word3_off_p st.stk (st.top - 1#64) 2; rw [htpSub] at haddr2
        have hmB : (bytes st.stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
            (LkTwoZoneExtInv rt st.H LkPersistMap.empty
              (AllocMap.insert ext0 st.stk st.stkCap) ⋆ F))
            m := by unfold LkLvlLoopMem at hm; rw [hfrEq] at hm; fperm hm
        have hm_w' : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
            (AllocMap.insert ext0 st.stk st.stkCap) ⋆
            (bytes st.stk (bytes64 (lvlFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F)) m := by
          fperm hmB
        refine jnz_np htopNe0 ?_
        refine stk3_load_word_p 0 fr.origp (by decide) rfl hfitL hmB haddr0 ?_
        refine stk3_load_word_p 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL hmB haddr1 ?_
        refine wp_fwd_join fun Ja hJa => ?_
        have hJa' : LvlAscContOk M rt H0 R ext0 u0 lps lvs F st Ja :=
          fun st' m' hmt hi' hm' hce hse => hJa _ m' (by
            dsimp only [wp, vals, Arg.val]; rw [← hce, ← hse]; exact hJc' st' m' hmt hi' hm')
        have hstCases : fr.st = 0 ∨ fr.st = 1 ∨ fr.st = 2 := by
          dsimp only [LkLvlFrame.StWf] at hstWf
          cases ho : fr.orig with
          | succ _ => rw [ho] at hstWf; exact Or.inl hstWf
          | max _ _ | imax _ _ =>
            rw [ho] at hstWf
            rcases hstWf with h1 | ⟨h2, _⟩; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h2)
          | zero | param _ | mvar _ => rw [ho] at hstWf; exact False.elim hstWf
        rcases hstCases with hst0 | hst1 | hst2
        · rw [hst0]; fsimp [wpl]; refine jnz_p rfl (wp_fwd_join fun Js0 hJs0 => ?_)
          have hsucc : ∃ a, fr.orig = .succ a ∧ st.topL = a := by
            dsimp only [LkLvlFrame.StWf, LkLvlFrame.expectChild] at hstWf hexp
            cases ho : fr.orig with
            | succ a => rw [ho] at hexp; exact ⟨a, rfl, hexp.symm⟩
            | max _ _ | imax _ _ => rw [ho] at hstWf; rcases hstWf with h1 | ⟨h2, _⟩ <;> omega
            | zero | param _ | mvar _ => rw [ho] at hstWf; exact False.elim hstWf
          rcases hsucc with ⟨a, hfrOrig, htopL⟩; rw [htopL] at hresRel
          have hsuccRel : v2LevelInstRel lps lvs fr.orig (.succ rRes) := by
            rw [hfrOrig] at horigHp ⊢
            exact (v2LevelInstRel_ctors hps hvs).2.1 a rRes horigHp hresRel
          have hSt0 : LkAlgHeapInvLe M st.H (rcAdd1 (rcAddList R (lvlFramesOwned rest)) st.res)
            := by
            simpa [LkLvlLoopSt.ownedList, hoom0, hhr1, hfrEq, lvlFramesOwned, LkLvlFrame.owned,
              hst0, rcAddList] using hSt
          have horigH : LiveLevelIn st.H fr.origp (.succ a) :=
            hfrOrig ▸ liveLevelIn_mono hPin.1 horig0
          rcases horigH with ⟨ap, hcS, hapH⟩
          refine wpCall env.hGet <| liveCtor_get0_spec_l hSt0 hcS hm_w' (by simp) ?_
          fsimp [wpl]; by_cases hreq : st.res = ap
          · refine jnz_p hreq ?_; subst hreq
            have haEq : rRes = a := liveLevelIn_func hSt0.1 hresR hapH
            refine wpCall env.hDec <| lkAlgLe_dec_pin hFrSt hPinBase hPin
              (lvl_rc_ge_pin R (lvlFramesOwned rest)) hSt0 hm_w'
              fun _ H1 m1 hPin1 hle1 _ hSt1 hm1 => ?_
            have horig1 : LiveLevelIn H1 fr.origp fr.orig := liveLevelIn_mono hPin1.1 horig0
            refine wpCall env.hInc <| lkAlgLe_inc hSt1 (liveLevel_liveObjAt_l horig1) hm1
              fun m2 hle2 hSt2 hm2 => hJs0 _ m2 (by
                have hm2p : (LkTwoZoneExtInv rt (H1.incAtN fr.origp 1) LkPersistMap.empty
                    (AllocMap.insert ext0 st.stk st.stkCap) ⋆
                    bytes st.stk (bytes64 (lvlFramesWords rest.reverse) ++
                      (bytes64 fr.words ++ st.tail)) ⋆ F) m2 := by
                  rw [← bytes64_lvl_pop]; fperm hm2
                have hrest1 := lvlFramesOk_mono_on (heapClosed_reach st.H _) hle1
                  (fun p hp => TwoZoneReach.root (lvl_rcSupp_of_mem hp)) hrest
                rw [hhr1]
                exact hJa' { st with
                  top := st.top - 1#64, hasRes := 1#32, res := fr.origp, H := H1.incAtN fr.origp 1,
                  frames := rest, tail := bytes64 fr.words ++ st.tail, topL := fr.orig } m2
                  (by simp only [LkLvlLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWorkP,
                        hoom0, hhr1, hst0, lkLevelFrameWorkP]; cases fr.orig <;> simp <;> omega)
                  ⟨lkHeapPin_incAtN fr.origp hPin1,
                   by simpa [LkLvlLoopSt.ownedList, hoom0, rcAddList] using hSt2,
                   hstk0, hstkNone, htpSub.symm,
              by change (st.top - 1#64).toNat ≤ st.cap.toNat; rw [htpSub]; omega,
                   hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htlPop, Or.inl hoom0,
                   fun f hf => hstLe f (List.mem_cons_of_mem fr hf),
                   fun _ => ⟨Or.inr rfl, lvlFramesOk_mono hle2 hrest1, (fun h => by cases h),
                     fun _ => by
                       rw [haEq, ← hfrOrig] at hsuccRel
                       exact ⟨fr.orig, liveLevelIn_mono hle2 horig1, hsuccRel, horigDb⟩⟩⟩
                  hm2p rfl rfl)
          · refine jnz_np hreq ?_
            refine wpCall env.hMkSucc <| lkAlgLe_level_mk_succ_pin_db hFrSt hPinBase hPin
              (lvl_rc_ge_pin R (lvlFramesOwned rest)) hSt0 hresR hresDb hm_w'
              fun r H1 m1 hPin1 hle1 hSt1 hm1 hr => wp_fwd_join fun Js0b hJs0b => ?_
            have hm1p : (LkTwoZoneExtInv rt H1 LkPersistMap.empty
                (AllocMap.insert ext0 st.stk st.stkCap) ⋆
                bytes st.stk (bytes64 (lvlFramesWords rest.reverse) ++
                  (bytes64 fr.words ++ st.tail)) ⋆ F) m1 := by
              rw [← bytes64_lvl_pop]; fperm hm1
            fsimp [wpl]; by_cases hr0 : r = 0#64
            · subst hr0; refine jnz_p rfl (hJs0b _ m1 (hJs0 _ m1 (by
                rw [hhr1]
                exact hJa' { st with
                  top := st.top - 1#64, hasRes := 1#32, res := 0#64, oom := 1#32, H := H1,
                  frames := rest, tail := bytes64 fr.words ++ st.tail } m1
                  (by simp only [LkLvlLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWorkP,
                        hoom0, hhr1]; simp only [↓reduceIte,
                        show (1#32 : BitVec 32) ≠ 0#32 by decide]; omega)
                  ⟨hPin1, by simpa [LkLvlLoopSt.ownedList] using hSt1,
                   hstk0, hstkNone, htpSub.symm,
              by change (st.top - 1#64).toNat ≤ st.cap.toNat; rw [htpSub]; omega,
                   hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htlPop, Or.inr rfl,
                   fun f hf => hstLe f (List.mem_cons_of_mem fr hf),
                   fun h => by cases h⟩ hm1p rfl rfl)))
            · obtain ⟨hle01, hrL, hrDb⟩ := hr hr0
              refine jnz_np hr0 (hJs0b _ m1 (hJs0 _ m1 (by
                rw [hhr1]
                exact hJa' { st with
                  top := st.top - 1#64, hasRes := 1#32, res := r, H := H1,
                  frames := rest, tail := bytes64 fr.words ++ st.tail, topL := fr.orig } m1
                  (by simp only [LkLvlLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWorkP,
                        hoom0, hhr1, hst0, lkLevelFrameWorkP]; cases fr.orig <;> simp <;> omega)
                  ⟨hPin1, by simpa [LkLvlLoopSt.ownedList, hoom0, rcAddList, hr0] using hSt1,
                   hstk0, hstkNone, htpSub.symm,
              by change (st.top - 1#64).toNat ≤ st.cap.toNat; rw [htpSub]; omega,
                   hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htlPop, Or.inl hoom0,
                   fun f hf => hstLe f (List.mem_cons_of_mem fr hf),
                   fun _ => ⟨Or.inr rfl, lvlFramesOk_mono hle01 hrest, (fun h => by cases h),
                     fun _ => ⟨.succ rRes, hrL, hsuccRel, hrDb⟩⟩⟩ hm1p rfl rfl)))
        · rw [hst1]; fsimp [wpl]; refine jnz_np (by decide) (wp_fwd_join fun Ja2 hJa2 => ?_)
          fsimp [wpl]; refine jnz_p rfl ?_
          let fr1 : LkLvlFrame := { fr with st := 2 }
          let fr2 : LkLvlFrame := { fr1 with lhs := st.res }
          obtain ⟨o1, m1⟩ := stk3_store_top_p (fr := fr) (fr' := fr1) (v := 2#64) 1 (by decide)
            (by simp [fr1, LkLvlFrame.words]) hfitL hmB haddr1 (fun _ h => h)
          obtain ⟨o2, m2⟩ := stk3_store_top_p (fr := fr1) (fr' := fr2) (v := st.res) 2 (by decide)
            (by simp [fr1, fr2, LkLvlFrame.words]) hfitL m1 haddr2 (fun _ h => h)
          refine ⟨o1, o2, ?_⟩
          let m2_val := storeMem
            (storeMem m i64 (st.stk + ((st.top - 1#64) * 3 + 1#64) * 8) 2#64)
            i64 (st.stk + ((st.top - 1#64) * 3 + 2#64) * 8) st.res
          have hm2_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
              (AllocMap.insert ext0 st.stk st.stkCap) ⋆
              (bytes st.stk (bytes64 (lvlFramesWords (fr2 :: rest).reverse) ++ st.tail) ⋆ F))
              m2_val := by fperm m2
          have hOwnMove : rcAddList R (lvlFramesOwned (fr2 :: rest)) =
              rcAddList R st.ownedList := by
            simp [LkLvlLoopSt.ownedList, hoom0, hhr1, hfrEq, lvlFramesOwned, fr2, fr1,
              LkLvlFrame.owned, hst1]
          have hgo : ∀ (b : LkLevel) (bp : BitVec 64), LiveLevelIn H0 bp b →
              fr2.Wf H0 st.H lps lvs → fr2.expectChild = b →
              lkLevelFrameWorkP fr.orig 2 + lkLevelDfsWorkP b < lkLevelFrameWorkP fr.orig 1 →
              Ja2 (st.top, bp, 0#32, 0#64, st.oom, ()) m2_val := fun b bp hb0 hwf2 hexp2 hwk =>
            hJa2 _ m2_val (hJa' { st with
                cur := bp, hasRes := 0#32, res := 0#64, frames := fr2 :: rest, topL := b } m2_val
                (by simp only [LkLvlLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWorkP,
                      hoom0, hhr1, hst1, fr2, fr1]; simp only [↓reduceIte]; omega)
                ⟨hPin, by simpa [LkLvlLoopSt.ownedList, hoom0, hOwnMove] using hSt,
                  hstk0, hstkNone, by simpa using hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
                  hstkCapLt, hstkFit, by simpa using htotLen, Or.inl hoom0,
                  fun f hf => by
                    rcases List.mem_cons.mp hf with rfl | h
                    · dsimp [fr2, fr1]; omega
                    · exact hstLe f (List.mem_cons_of_mem fr h),
                  fun _ => ⟨Or.inl rfl, ⟨hwf2, hexp2, hrest⟩, fun _ => hb0, (fun h => by cases h)⟩⟩
                (by unfold LkLvlLoopMem; dsimp only; fperm m2) rfl rfl)
          dsimp only [LkLvlFrame.StWf, LkLvlFrame.expectChild] at hstWf hexp
          have horig0Save := horig0
          cases ho : fr.orig with
          | max a b =>
            rw [ho] at horig0 hexp; simp only [hst1] at hexp; rw [← hexp] at hresRel
            rcases horig0 with ⟨_, bp, hc0, _, hb0⟩
            exact wpCall env.hGet <| liveCtor_get1_spec_l hSt
              (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono hc0) hm2_w (by simp)
              (hgo b bp hb0 ⟨by dsimp [fr2, fr1]; exact horig0Save, horigHp, horigDb,
                by dsimp [fr2, fr1, LkLvlFrame.StWf]; rw [ho]; exact Or.inr ⟨rfl, rRes, hresR,
                  hresRel, hresDb⟩⟩
                (by simp [fr2, fr1, LkLvlFrame.expectChild, ho])
                (by rw [ho]; simp [lkLevelFrameWorkP]))
          | imax a b =>
            rw [ho] at horig0 hexp; simp only [hst1] at hexp; rw [← hexp] at hresRel
            rcases horig0 with ⟨_, bp, hc0, _, hb0⟩
            exact wpCall env.hGet <| liveCtor_get1_spec_l hSt
              (lkTwoZoneCtor_mono hPin.1.to_lkHeapMono hc0) hm2_w (by simp)
              (hgo b bp hb0 ⟨by dsimp [fr2, fr1]; exact horig0Save, horigHp, horigDb,
                by dsimp [fr2, fr1, LkLvlFrame.StWf]; rw [ho]; exact Or.inr ⟨rfl, rRes, hresR,
                  hresRel, hresDb⟩⟩
                (by simp [fr2, fr1, LkLvlFrame.expectChild, ho])
                (by rw [ho]; simp [lkLevelFrameWorkP]))
          | succ _ => rw [ho] at hstWf; dsimp only at hstWf; omega
          | zero | param _ | mvar _ => rw [ho] at hstWf; exact False.elim hstWf
        · rw [hst2]; fsimp [wpl]; refine jnz_np (by decide) (wp_fwd_join fun Ja2 hJa2 => ?_)
          fsimp [wpl]; refine jnz_np (by decide) ?_
          have hJa2' : LvlAscContOk M rt H0 R ext0 u0 lps lvs F st Ja2 :=
            fun st' m' hmt hi' hm' hce hse => hJa2 _ m' (hJa' st' m' hmt hi' hm' hce hse)
          exact lk_lvl_inst_ascent_bin_pin_wp (pool := pool) (u0p := u0p) (psp := psp) (vsp := vsp)
            (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Ja :=
              Ja2) env hFr0 hPinBase hnb0 hlvNb hps hvs
            hinvFull hfrEq hoom0 hhr1 hst2 hm hJa2'
  · apply FC.Head.head_wp_cmp_eq rfl rfl
    exact jnz_f (by dsimp only [Arg.val]; rw [hoom1]; decide)
      (hB st m ⟨hinvFull, fun h => by rw [hoom1] at h; cases h⟩ hm)

public section

/-- **Real compiled C0 WP for `lk_level_instantiate.body`** on exact-RC `LkTwoZoneExtInv` +
`LkHeapPin` (`0` `LkBaseWorld`, `0` mocks, `0` `Env.override`)! -/
theorem lk_level_instantiate_pin_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamPinLeSpec)
    (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxLeSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxLeSpec) :
    ∀ xs m Q X, lkLevelInstantiatePinLeSpec xs m Q X →
      Func.wp Γ lk_level_instantiate.body xs m Q X := by
  dsimp [lk_level_instantiate]
  rintro ⟨rt, pool, u0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext0, F, u0, lps, lvs, hFr0, hSt0', hu0, hps0, hvs0, hdb0, hlvDb,
      hnb0, hlpsNb, hlvNb, hm0, hQ0'⟩
  obtain ⟨R, hR0Le, hPinBase, hSt0, _⟩ := lkPinBase_of_algLe hSt0'
  have hQ0 : ∀ r H' m', LkHeapPin H0 H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ rL, LiveLevelIn H' r rL ∧ v2LevelInstRel lps lvs u0 rL ∧
        rL.DepthBounded) → Q (r, ()) m' := fun r H' m' hP hS hm' hr =>
    hQ0' r H' m' hP (lkAlgLe_weaken_R (fun q => by
      by_cases h : r = 0#64 <;> simp [h, rcAdd1, hR0Le q]) hS) hm' hr
  let env : LkLvlPinEnv Γ :=
    ⟨hRealloc, hFree, hTag, hGet, hInc, hDec, hHasP, hLkP, hMkSucc, hMkMax, hMkIMax⟩
  unfold Func.wp lk_level_instantiate_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m' = m0 ∧ (u0.structHasParam = false ∨ lps = [] ∨ lvs = []))
    (fun _ _ _ ⟨hm', hsc⟩ => by
      subst hm'
      have huNe : u0p ≠ 0#64 := liveLevel_ptr_ne0_l hu0
      exact wpCall hInc <| lkAlgLe_inc hSt0 (liveLevel_liveObjAt_l hu0) hm0 fun m1 hle1 hSt1 hm1 =>
        hQ0 u0p (H0.incAtN u0p 1) m1 (lkHeapPin_incAtN u0p (lkHeapPin_refl H0))
          (by rw [ite_eq_right huNe]; exact hSt1) hm1 fun _ =>
          ⟨u0, liveLevelIn_mono hle1 hu0, v2LevelInstRel_self u0 hsc, hdb0⟩)
    fun Jsc hJsc => ?_
  refine wpCall hHasP <| lkAlgRc_level_has_param hu0 hdb0 hm0 ?_
  cases hhp : u0.structHasParam with
  | false => fsimp [wpl]; exact jnz_p rfl (hJsc () m0 ⟨rfl, Or.inl hhp⟩)
  | true =>
    fsimp [wpl]; refine jnz_np (by decide) ?_
    by_cases hpsNil : lps = []
    · have hand : (psp &&& 1#64) ≠ 0#64 := by
        subst hpsNil; rcases hps0 with rfl; decide
      exact jnz_ne_t hand (hJsc () m0 ⟨rfl, Or.inr (Or.inl hpsNil)⟩)
    · have handP : (psp &&& 1#64) = 0#64 := by
        cases lps with
        | nil => exact absurd rfl hpsNil
        | cons _ _ =>
          rcases hps0 with ⟨_, _, hc, _, _⟩
          exact (isTaggedScalar_false_iff_and1_eq psp).mp hc.2.1
      refine jnz_ne_f handP ?_
      by_cases hvsNil : lvs = []
      · have hand : (vsp &&& 1#64) ≠ 0#64 := by
          subst hvsNil; rcases hvs0 with rfl; decide
        exact jnz_ne_t hand (hJsc () m0 ⟨rfl, Or.inr (Or.inr hvsNil)⟩)
      · have handV : (vsp &&& 1#64) = 0#64 := by
          cases lvs with
          | nil => exact absurd rfl hvsNil
          | cons _ _ =>
            rcases hvs0 with ⟨_, _, hc, _, _⟩
            exact (isTaggedScalar_false_iff_and1_eq vsp).mp hc.2.1
        refine jnz_ne_f handV ?_
        refine wpCall hMalloc <| lkTwoZoneExt_malloc_buf hm0 fun sraw m1 hres => ?_
        rcases hres with ⟨rfl, hm1⟩ | ⟨stkCap, hsraw0, _, hszLe, _, _, _, hfit, hnone, _, hm1⟩
        · fsimp [wpl]
          exact jnz_p rfl (hQ0 0#64 H0 m1 (lkHeapPin_refl H0) (by rw [ite_eq_left rfl]; exact hSt0)
            hm1 fun h => absurd rfl h)
        · have hcapGe : 384 ≤ stkCap := by simpa [Arg.val] using hszLe
          obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
            (region sraw stkCap ⋆
              (LkTwoZoneExtInv rt H0 LkPersistMap.empty (AllocMap.insert ext0 sraw stkCap) ⋆ F)) m1)
          fsimp [wpl]; refine jnz_np hsraw0 ?_
          refine wp_join_state (ts := LvlLoopTs) (α := LkLvlLoopSt) LkLvlLoopSt.proj
            (fun st m' => LkLvlBrkInv M H0 R ext0 u0 lps lvs st ∧ LkLvlLoopMem rt ext0 F st m')
            (fun B st m' ⟨hbrk, hm'⟩ => lk_lvl_inst_after_loop_pin_wp (pool := pool) (u0p := u0p)
              (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) env hFr0 hPinBase hQ0 hbrk hm')
            fun B hB => ?_
          refine wp_while_record (ts := LvlLoopTs) (α := LkLvlLoopSt) LkLvlLoopSt.proj
            LkLvlLoopSt.meas (LkLvlLoopInv M H0 R ext0 u0 lps lvs) (LkLvlLoopMem rt ext0 F) emp
            (fun _L hL => hL ⟨16#64, sraw, 0#64, u0p, 0#32, 0#64, 0#32, H0, stkCap, [], bs1, u0⟩
              m1 ⟨lkHeapPin_refl H0,
                by simpa [LkLvlLoopSt.ownedList, lvlFramesOwned, rcAddList] using hSt0,
                hsraw0, hnone, rfl, by dsimp only; decide, by dsimp only; decide,
                by dsimp only; decide, hcapGe, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit,
                hfit, by simp [hbs1Len], Or.inl rfl, (fun _ h => by cases h),
                fun _ => ⟨Or.inl rfl, rfl, fun _ => hu0, (fun h => by cases h)⟩⟩
              (by rw [sep_emp]; unfold LkLvlLoopMem
                  dsimp only [List.reverse_nil, lvlFramesWords, List.flatMap_nil, bytes64,
                    List.nil_append]; fperm hm1r))
            fun L st m' hinv hm' ih => by
              rw [sep_emp] at hm'
              exact lk_lvl_inst_iter_pin_wp (pool := pool) (u0p := u0p) (psp := psp) (vsp := vsp)
                (sraw := sraw) (B := B) (L := L) env hFr0 hPinBase hdb0 hlvDb
                hnb0 hlpsNb hlvNb hpsNil hvsNil
                hps0 hvs0 hinv
                hm' (fun st' m'' hbrk' hm'' => hB st' m'' ⟨hbrk', hm''⟩)
                (fun st' m'' hmt hi' hm'' => ih st' m'' hmt hi' (by rw [sep_emp]; exact hm''))

end

/-! ## 4. Exact-RC `LkHeapPin` `lk_level_list_instantiate_pin_le_wp` -/

private theorem bv64_shl3_eq_l {a : BitVec 64} (hlt : a.toNat ≤ 0x0FFFFFFF) :
    (a <<< (3 : BitVec 64)).toNat = 8 * a.toNat ∧
    a <<< (3 : BitVec 64) = BitVec.ofNat 64 (8 * a.toNat) := by
  have h1 : (a <<< (3 : BitVec 64)).toNat = 8 * a.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (3 : BitVec 64).toNat = 3 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, BitVec.eq_of_toNat_eq (by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])⟩

private theorem bv64_mul8_eq_l {a : BitVec 64} (hlt : a.toNat ≤ 0x0FFFFFFF) :
    a * (8 : BitVec 64) = BitVec.ofNat 64 (8 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem arr_dec_fwd_pin_wp {Γ : Env} {M : Nat} {rt raw n : BitVec 64} {cap : Nat}
    {H0 H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {ws : List (BitVec 64)} {tail : List UInt8} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {body : Expr Val Cont [i64]}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H0 R) (hPin : LkHeapPin H0 H)
    (hSt : LkAlgHeapInvLe M H (rcAddList R ws))
    (hcapPos : 0 < cap) (hlen : ws.length = n.toNat) (hnLe : n.toNat ≤ 0x0FFFFFFF)
    (htot : 8 * ws.length + tail.length = cap) (hcapLt : cap < 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
      bytes raw (bytes64 ws ++ tail) ⋆ F) m)
    (hK : ∀ H' m', LkHeapPin H0 H' → LkAlgHeapInvLe M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
        bytes raw (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X body m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _L =>
        .cons (fun p =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (.var p.1, .var n, ())) fun c =>
          .jnz (.var c.1)
            (.let_ (Op.mk (.mul i64) (.var p.1, .imm 8, ())) fun off =>
             .let_ (Op.mk (.add i64) (.var raw, .var off.1, ())) fun addr =>
             .load (t := i64) (.var addr.1) fun ld =>
             .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ld, ()) fun _ =>
             .let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun j1 =>
             .jump _L.1 (.var j1.1, ()))
            body) .nil)
        fun _L => .jump _L.1 (.imm 0, ())) m := by
  have hbsLen : (bytes64 ws ++ tail).length = cap := by
    rw [List.length_append, bytes64_length_eq]; exact htot
  have hFrArr := lkExtFramed_insert_bytes_l (p := raw) hcapPos hbsLen hFr
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap)
    (fun s => (s.1, ())) (fun s => ws.length - s.1.toNat)
    (fun s => s.1.toNat ≤ ws.length ∧ LkHeapPin H0 s.2 ∧
      LkAlgHeapInvLe M s.2 (rcAddList R (ws.drop s.1.toNat)))
    (fun s => LkTwoZoneExtInv rt s.2 LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
      bytes raw (bytes64 ws ++ tail) ⋆ F) emp
    (fun _L hL => hL (0#64, H) m ⟨Nat.zero_le _, hPin, by simpa using hSt⟩
      (by rw [sep_emp]; exact hm))
    fun _L ⟨j, Hc⟩ m1 ⟨hjLe, hPin1, hSt1⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at hjLe hPin1 hSt1 ⊢
  by_cases hjlt : j.toNat < ws.length
  · have hult : j.ult n = true := by unfold BitVec.ult; rw [← hlen]; exact decide_eq_true hjlt
    have hsp := bytes64_split_word (base := raw) (ws := ws) (tail := tail)
      (F := LkTwoZoneExtInv rt Hc LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆ F)
      (k := j.toNat) hjlt (by omega) (by fperm hm1)
    have haddr : raw + j * (8 : BitVec 64) = raw + BitVec.ofNat 64 (8 * j.toNat) := by
      rw [bv64_mul8_eq_l (by omega)]
    have hdrop : ws.drop j.toNat = ws[j.toNat] :: ws.drop (j.toNat + 1) :=
      List.drop_eq_getElem_cons hjlt
    have hStDrop :
        LkAlgHeapInvLe M Hc (rcAdd1 (rcAddList R (ws.drop (j.toNat + 1))) ws[j.toNat]) := by
      rw [hdrop, rcAddList_cons] at hSt1; exact hSt1
    have hj1 := bv64_add_nat_l (a := j) (n := 1) (by omega)
    fsimp [wpl]; refine jnz_t hult ?_
    refine load_cell64_step _ (by fperm hsp) haddr ?_
    exact wpCall hDec <| by
      dsimp only [vals, Arg.val]
      exact lkAlgLe_dec_pin hFrArr hPinBase hPin1
        (lvl_rc_ge_pin R (ws.drop (j.toNat + 1))) (by simpa using hStDrop) (by fperm hm1)
        fun _ H2 m2 hPin2 _ _ hSt2 hm2 =>
          ih (j + 1#64, H2) m2 (by dsimp only; rw [hj1]; omega)
            ⟨by dsimp only; rw [hj1]; omega, hPin2, by dsimp only; rw [hj1]; exact hSt2⟩
            (by rw [sep_emp]; fperm hm2)
  · have hult : j.ult n = false := by unfold BitVec.ult; rw [← hlen]; exact decide_eq_false hjlt
    have hdropNil : ws.drop j.toNat = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdropNil, rcAddList_nil] at hSt1
    clear ih; fsimp [wpl]; exact jnz_f hult (hK Hc m1 hPin1 hSt1 hm1)

private theorem arr_dec_bwd_pin_wp {Γ : Env} {M : Nat} {rt raw k : BitVec 64} {cap : Nat}
    {H0 H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {ws : List (BitVec 64)} {tail : List UInt8} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {body : Expr Val Cont [i64]}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H0 R) (hPin : LkHeapPin H0 H)
    (hSt : LkAlgHeapInvLe M H (rcAddList R (ws.take k.toNat)))
    (hcapPos : 0 < cap) (hkLe : k.toNat ≤ ws.length) (hwLe : ws.length ≤ 0x0FFFFFFF)
    (htot : 8 * ws.length + tail.length = cap) (hcapLt : cap < 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
      bytes raw (bytes64 ws ++ tail) ⋆ F) m)
    (hK : ∀ H' m', LkHeapPin H0 H' → LkAlgHeapInvLe M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
        bytes raw (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X body m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _L =>
        .cons (fun p =>
          .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var p.1, .imm 0, ())) fun c =>
          .jnz (.var c.1)
            (.let_ (Op.mk (.sub i64) (.var p.1, .imm 1, ())) fun l1 =>
             .let_ (Op.mk (.mul i64) (.var l1.1, .imm 8, ())) fun off =>
             .let_ (Op.mk (.add i64) (.var raw, .var off.1, ())) fun addr =>
             .load (t := i64) (.var addr.1) fun ld =>
             .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ld, ()) fun _ =>
             .jump _L.1 (.var l1.1, ()))
            body) .nil)
        fun _L => .jump _L.1 (.var k, ())) m := by
  have hbsLen : (bytes64 ws ++ tail).length = cap := by
    rw [List.length_append, bytes64_length_eq]; exact htot
  have hFrArr := lkExtFramed_insert_bytes_l (p := raw) hcapPos hbsLen hFr
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap)
    (fun s => (s.1, ())) (fun s => s.1.toNat)
    (fun s => s.1.toNat ≤ ws.length ∧ LkHeapPin H0 s.2 ∧
      LkAlgHeapInvLe M s.2 (rcAddList R (ws.take s.1.toNat)))
    (fun s => LkTwoZoneExtInv rt s.2 LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
      bytes raw (bytes64 ws ++ tail) ⋆ F) emp
    (fun _L hL => hL (k, H) m ⟨hkLe, hPin, hSt⟩ (by rw [sep_emp]; exact hm))
    fun _L ⟨l, Hc⟩ m1 ⟨hlLe, hPin1, hSt1⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at hlLe hPin1 hSt1 ⊢
  by_cases hl0 : 0 < l.toNat
  · have hugt : (0#64 : BitVec 64).ult l = true := by unfold BitVec.ult; simp [hl0]
    have hlSub : (l - 1#64).toNat = l.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hsp := bytes64_split_word (base := raw) (ws := ws) (tail := tail)
      (F := LkTwoZoneExtInv rt Hc LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆ F)
      (k := l.toNat - 1) (by omega) (by omega) (by fperm hm1)
    have haddr : raw + (l - 1#64) * (8 : BitVec 64) =
        raw + BitVec.ofNat 64 (8 * (l.toNat - 1)) := by
      rw [bv64_mul8_eq_l (by rw [hlSub]; omega), hlSub]
    have htake : ws.take l.toNat = ws.take (l.toNat - 1) ++ [ws[l.toNat - 1]'(by omega)] := by
      conv => lhs; rw [show l.toNat = (l.toNat - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem (by omega)
    have hStTake : LkAlgHeapInvLe M Hc (rcAdd1 (rcAddList R (ws.take (l.toNat - 1)))
        (ws[l.toNat - 1]'(by omega))) := by
      have hEq : rcAddList R (ws.take l.toNat) =
          rcAdd1 (rcAddList R (ws.take (l.toNat - 1))) (ws[l.toNat - 1]'(by omega)) := by
        rw [htake, rcAddList_append]; funext q
        simp only [rcAddList_eval, rcAdd1, List.count_cons, List.count_nil, beq_iff_eq]
        by_cases h : q = ws[l.toNat - 1]'(by omega)
        · subst h; simp; omega
        · have hne : ws[l.toNat - 1]'(by omega) ≠ q := Ne.symm h; simp [h, hne]
      exact hEq ▸ hSt1
    fsimp [wpl]; refine jnz_t hugt ?_
    refine load_cell64_step _ (by fperm hsp) haddr ?_
    exact wpCall hDec <| by
      dsimp only [vals, Arg.val]
      exact lkAlgLe_dec_pin hFrArr hPinBase hPin1
        (lvl_rc_ge_pin R (ws.take (l.toNat - 1))) (by simpa using hStTake) (by fperm hm1)
        fun _ H2 m2 hPin2 _ _ hSt2 hm2 =>
          ih (l - 1#64, H2) m2 (by dsimp only; rw [hlSub]; omega)
            ⟨by dsimp only; rw [hlSub]; omega, hPin2, by dsimp only; rw [hlSub]; exact hSt2⟩
            (by rw [sep_emp]; fperm hm2)
  · have hugt : (0#64 : BitVec 64).ult l = false := by unfold BitVec.ult; simp [hl0]
    have hln : l.toNat = 0 := by omega
    rw [hln, List.take_zero, rcAddList_nil] at hSt1
    clear ih; fsimp [wpl]; exact jnz_f hugt (hK Hc m1 hPin1 hSt1 hm1)

public section

/-- **Real compiled C0 WP for `lk_level_list_instantiate.body`** on exact-RC `LkTwoZoneExtInv` +
`LkHeapPin` (`0` `LkBaseWorld`, `0` mocks, `0` `Env.override`)! -/
theorem lk_level_list_instantiate_pin_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsExtSpec)
    (hInst : Γ.Has "lk_level_instantiate" lkLevelInstantiatePinLeSpec) :
    ∀ xs m Q X, lkLevelListInstantiatePinLeSpec xs m Q X →
      Func.wp Γ lk_level_list_instantiate.body xs m Q X := by
  dsimp [lk_level_list_instantiate]
  rintro ⟨rt, pool, us0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext, F, lus0, lps, lvs, hFr0, hSt0', hus0, hps0, hvs0, husProp, hlpsNb, hlvProp,
      hm0, hQ0'⟩
  obtain ⟨R, hR0Le, hPinBase, hSt0, _⟩ := lkPinBase_of_algLe hSt0'
  have hQ0 : ∀ r H' m', LkHeapPin H0 H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → ∃ rLs, LiveLevelsIn H' r rLs ∧ v2LevelListInstRel lps lvs lus0 rLs ∧
        (∀ u ∈ rLs, u.DepthBounded)) → Q (r, ()) m' :=
    fun r H' m' hP hS hm' hr =>
      hQ0' r H' m' hP (lkAlgLe_weaken_R (fun q => by
        by_cases h : r = 0#64 <;> simp [h, rcAdd1, hR0Le q]) hS) hm' hr
  unfold Func.wp lk_level_list_instantiate_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m' = m0 ∧ (lus0 = [] ∨ lps = [] ∨ lvs = []))
    (fun _ _ _ ⟨hm', hsc⟩ => by
      subst hm'
      have husNe : us0p ≠ 0#64 := liveLevels_ptr_ne0_l hus0
      exact wpCall hInc <| lkAlgLe_inc hSt0 (liveLevels_liveObjAt_l hus0) hm0
        fun m1 hle1 hSt1 hm1 =>
        hQ0 us0p (H0.incAtN us0p 1) m1 (lkHeapPin_incAtN us0p (lkHeapPin_refl H0))
          (by rw [ite_eq_right husNe]; exact hSt1) hm1 fun _ =>
          ⟨lus0, liveLevelsIn_mono hle1 hus0, v2LevelListInstRel_self_of_nil hsc,
            fun u hu => (husProp u hu).1⟩)
    fun Jsc hJsc => ?_
  fsimp [wpl]; by_cases husNil : lus0 = []
  · have hand : (us0p &&& 1#64) ≠ 0#64 := by subst husNil; rcases hus0 with rfl; decide
    exact jnz_ne_t hand (hJsc () m0 ⟨rfl, Or.inl husNil⟩)
  · have handU : (us0p &&& 1#64) = 0#64 := by
      cases lus0 with
      | nil => exact absurd rfl husNil
      | cons _ _ =>
        rcases hus0 with ⟨_, _, hc, _, _⟩
        exact (isTaggedScalar_false_iff_and1_eq us0p).mp hc.2.1
    refine jnz_ne_f handU ?_
    by_cases hpsNil : lps = []
    · have hand : (psp &&& 1#64) ≠ 0#64 := by subst hpsNil; rcases hps0 with rfl; decide
      exact jnz_ne_t hand (hJsc () m0 ⟨rfl, Or.inr (Or.inl hpsNil)⟩)
    · have handP : (psp &&& 1#64) = 0#64 := by
        cases lps with
        | nil => exact absurd rfl hpsNil
        | cons _ _ =>
          rcases hps0 with ⟨_, _, hc, _, _⟩
          exact (isTaggedScalar_false_iff_and1_eq psp).mp hc.2.1
      refine jnz_ne_f handP ?_
      by_cases hvsNil : lvs = []
      · have hand : (vsp &&& 1#64) ≠ 0#64 := by subst hvsNil; rcases hvs0 with rfl; decide
        exact jnz_ne_t hand (hJsc () m0 ⟨rfl, Or.inr (Or.inr hvsNil)⟩)
      · have handV : (vsp &&& 1#64) = 0#64 := by
          cases lvs with
          | nil => exact absurd rfl hvsNil
          | cons _ _ =>
            rcases hvs0 with ⟨_, _, hc, _, _⟩
            exact (isTaggedScalar_false_iff_and1_eq vsp).mp hc.2.1
        refine jnz_ne_f handV ?_
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List LkLevel)
          (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.length)
          (fun st => LiveLevelsIn H0 st.2.1 st.2.2 ∧ st.1.toNat + st.2.2.length = lus0.length ∧
            st.1.toNat ≤ 0x0FFFFFFF) (fun _ => Eq m0) emp
          (fun _L hL => hL (0#64, us0p, lus0) m0 ⟨hus0, by dsimp; simp, by dsimp; decide⟩
            (by rw [sep_emp]))
          fun _L ⟨len, cur, rem⟩ m1 ⟨hrem, hsum, hle⟩ hm1 ih1 => ?_
        rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hrem hsum hle ⊢
        cases rem with
        | cons hd tl =>
          rcases hrem with ⟨_, tp, hc, _, htl⟩
          have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hc.2.1
          fsimp [wpl]; refine jnz_p hand ?_
          by_cases hbig : 0x0FFFFFFF ≤ len.toNat
          · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = true := by
              unfold BitVec.ule; simp [hbig]
            clear ih1
            exact jnz_t huge (hQ0 0#64 H0 m0 (lkHeapPin_refl H0)
              (by rw [ite_eq_left rfl]; exact hSt0)
              hm0 fun h => absurd rfl h)
          · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = false := by
              unfold BitVec.ule; simp [hbig]
            refine jnz_f huge (wpCall hGet <| liveCtor_get1_spec_l hSt0 hc hm0 (by simp) ?_)
            have hl1 := bv64_add_nat_l (a := len) (n := 1) (by omega)
            exact ih1 (len + 1#64, tp, tl) m0 (by simp)
              ⟨htl, by dsimp only; simp at hsum; rw [hl1]; omega, by dsimp only; rw [hl1]; omega⟩
              (by rw [sep_emp])
        | nil =>
          dsimp only [LiveLevelsIn, LkListRealizes] at hrem; subst hrem
          have hand : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
          have hlenEq : len.toNat = lus0.length := by simp at hsum; exact hsum
          clear ih1; fsimp [wpl]
          refine jnz_np hand (wpCall hMalloc <| lkTwoZoneExt_malloc_buf hm0 fun raw m1 hres => ?_)
          rcases hres with ⟨rfl, hm1⟩ | ⟨cap, hraw0, _, hszLe, _, h16, _, hcapFit, hnone, _, hm1⟩
          · fsimp [wpl]
            exact jnz_p rfl (hQ0 0#64 H0 m1 (lkHeapPin_refl H0)
              (by rw [ite_eq_left rfl]; exact hSt0)
              hm1 fun h => absurd rfl h)
          · have hcapGe : 8 * lus0.length ≤ cap := by
              dsimp only [Arg.val] at hszLe
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlenEq] at hszLe; exact hszLe
            obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
              (region raw cap ⋆
                (LkTwoZoneExtInv rt H0 LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆ F)) m1)
            fsimp [wpl]; refine jnz_np hraw0 ?_
            refine wp_while_record (ts := [i64, i64, i32])
              (α := BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 64 × LkLevel × LkLevel) ×
                List LkLevel × LkHeapMap × List UInt8)
              (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => st.2.2.2.2.1.length)
              (fun st => let (cur2, i, ch, filled, rem2, Hc, tail2) := st
                LkHeapPin H0 Hc ∧ LkAlgHeapInvLe M Hc (rcAddList R (filled.map Prod.fst)) ∧
                filled.length = i.toNat ∧ i.toNat ≤ lus0.length ∧
                filled.map (fun e => e.2.1) ++ rem2 = lus0 ∧ LiveLevelsIn H0 cur2 rem2 ∧
                (∀ e ∈ filled, LiveLevelIn Hc e.1 e.2.2 ∧
                  v2LevelInstRel lps lvs e.2.1 e.2.2 ∧ e.2.2.DepthBounded) ∧
                (ch = 0#32 → ∀ e ∈ filled, e.2.2 = e.2.1) ∧
                8 * filled.length + tail2.length = cap)
              (fun st => LkTwoZoneExtInv rt st.2.2.2.2.2.1 LkPersistMap.empty
                  (AllocMap.insert ext raw cap) ⋆
                bytes raw (bytes64 (st.2.2.2.1.map Prod.fst) ++ st.2.2.2.2.2.2) ⋆ F) emp
              (fun _L2 hL2 => hL2 (us0p, 0#64, 0#32, [], lus0, H0, bs1) m1
                ⟨lkHeapPin_refl H0, by simpa [rcAddList] using hSt0, rfl, Nat.zero_le _, rfl, hus0,
                  fun _ h => by simp at h, fun _ _ h => by simp at h, by simp [hbs1Len]⟩
                (by rw [sep_emp]; dsimp only [List.map_nil, bytes64, List.nil_append]; fperm hm1r))
              fun _L2 ⟨cur2, i, ch, filled, rem2, Hc, tail2⟩ m2
                ⟨hPin2, hSt2, hflen, hile, hsplit, hrem2, hfReal, hch0, htot⟩ hm2 ih2 => ?_
            rw [sep_emp] at hm2; dsimp only [Blocks.get]
            have hcapPos : 0 < cap := by omega
            have hcapLt : cap < 2 ^ 64 := by omega
            have hbsLen2 : (bytes64 (filled.map Prod.fst) ++ tail2).length = cap := by
              rw [List.length_append, bytes64_length_eq, List.length_map]; exact htot
            have hFr2 := lkExtFramed_insert_bytes_l (p := raw) hcapPos hbsLen2 hFr0
            cases rem2 with
            | cons u rem' =>
              have hilt : i.toNat < lus0.length := by
                have := congrArg List.length hsplit; simp at this; omega
              have hult : i.ult len = true := by
                unfold BitVec.ult; rw [hlenEq]; exact decide_eq_true hilt
              rcases hrem2 with ⟨orig, nxt, hcU, hu0R, hnxt0⟩
              have huMem : u ∈ lus0 := by rw [← hsplit]; simp
              obtain ⟨huDb, huNb⟩ := husProp u huMem
              fsimp [wpl]; refine jnz_t hult ?_
              refine wpCall hGet <| liveCtor_get0_spec_l hSt2
                (lkTwoZoneCtor_mono hPin2.1.to_lkHeapMono hcU) (by fperm hm2) (by simp) ?_
              refine wpCall hInst <| ⟨M, Hc, rcAddList R (filled.map Prod.fst),
                AllocMap.insert ext raw cap, _, u, lps, lvs, hFr2, hSt2,
                liveLevelIn_mono hPin2.1 hu0R, liveLpsIn_mono hPin2.1 hps0,
                liveLevelsIn_mono hPin2.1 hvs0, huDb, fun v hv => (hlvProp v hv).1,
                huNb, hlpsNb, fun v hv => (hlvProp v hv).2, by fperm hm2,
                fun nu H3 m3 hPin23 hSt3 hm3 hnu => ?_⟩
              have hPin03 := lkHeapPin_trans hPin2 hPin23
              fsimp [wpl]; by_cases hnu0 : nu = 0#64
              · subst hnu0; clear ih2; refine jnz_p rfl ?_
                have hSt3' : LkAlgHeapInvLe M H3 (rcAddList R (filled.map Prod.fst)) := by
                  simpa using hSt3
                refine arr_dec_fwd_pin_wp (n := i) (ws := filled.map Prod.fst) (tail := tail2)
                  hDec hFr0 hPinBase hPin03 hSt3' hcapPos (by simp [hflen]) (by omega)
                  (by simp [htot]) hcapLt (by fperm hm3) ?_
                intro H4 m4 hPin04 hSt4 hm4
                exact wpCall hFree <| lkTwoZoneExt_free_bytes_l hraw0 hcapPos hnone hbsLen2
                  hFr0 hm4 fun m5 hm5 => hQ0 0#64 H4 m5 hPin04
                    (by rw [ite_eq_left rfl]; exact hSt4) hm5 fun h => absurd rfl h
              · obtain ⟨ru, hnuL, hnuRel, hnuDb⟩ := hnu hnu0
                have hSt3' :
                    LkAlgHeapInvLe M H3 (rcAddList R ((filled ++ [(nu, u, ru)]).map Prod.fst)) := by
                  have hEq : rcAdd1 (rcAddList R (filled.map Prod.fst)) nu =
                      rcAddList R ((filled ++ [(nu, u, ru)]).map Prod.fst) := by
                    rw [List.map_append, rcAddList_append]; funext q
                    simp only [rcAddList_eval, rcAdd1, List.map_cons, List.map_nil,
                      List.count_cons, List.count_nil, beq_iff_eq]
                    by_cases h : q = nu
                    · subst h; simp; omega
                    · have hne : nu ≠ q := Ne.symm h; simp [h, hne]
                  rw [ite_eq_right hnu0] at hSt3; exact hEq ▸ hSt3
                refine jnz_np hnu0 (wp_join_state1 (t := i32) (α := BitVec 32) id
                  (fun ch' m' => m' = m3 ∧
                    (ch' = 0#32 → ru = u ∧ ch = 0#32)) ?_ ?_)
                · rintro _Jch ch' m' ⟨rfl, hch'⟩; fsimp [wpl]
                  obtain ⟨oS, hmS⟩ := bytes_u64_push1_p (stk := raw)
                    (p := raw + i * (8 : BitVec 64)) nu
                    (ws := filled.map Prod.fst) (tail := tail2) (by omega)
                    (by rw [List.length_map]; omega) (by fperm hm3)
                    (by rw [List.length_map, hflen]
                        exact congrArg (raw + ·) (bv64_mul8_eq_l (by omega)))
                  refine ⟨oS, ?_⟩
                  let m4 := storeMem m' i64 (raw + i * (8 : BitVec 64)) nu
                  have hm4 : (LkTwoZoneExtInv rt H3 LkPersistMap.empty
                      (AllocMap.insert ext raw cap) ⋆
                      (bytes raw (bytes64 ((filled ++ [(nu, u, ru)]).map Prod.fst) ++
                        tail2.drop 8) ⋆ F))
                      m4 := by
                    rw [List.map_append, List.map_singleton]; fperm hmS
                  refine wpCall hGet <| liveCtor_get1_spec_l hSt3'
                    (lkTwoZoneCtor_mono hPin03.1.to_lkHeapMono hcU) hm4 (by simp) ?_
                  have hi1 := bv64_add_nat_l (a := i) (n := 1) (by omega)
                  exact ih2 (nxt, i + 1#64, ch', filled ++ [(nu, u, ru)], rem', H3, tail2.drop 8) m4
                    (by simp)
                    ⟨hPin03, hSt3', by simp [hflen, hi1], by rw [hi1]; omega,
                     by rw [List.map_append, List.map_singleton, List.append_assoc,
                         List.singleton_append]; exact hsplit, hnxt0,
                     fun e he => by
                       rcases List.mem_append.mp he with h1 | h1
                       · obtain ⟨hl, hrl, hd⟩ := hfReal e h1
                         exact ⟨liveLevelIn_mono hPin23.1 hl, hrl, hd⟩
                       · simp at h1; subst h1; exact ⟨hnuL, hnuRel, hnuDb⟩,
                     fun hc0 e he => by
                       obtain ⟨huEq, hcOld⟩ := hch' hc0
                       rcases List.mem_append.mp he with h1 | h1
                       · exact hch0 hcOld e h1
                       · simp at h1; subst h1; exact huEq,
                     by simp only [List.length_append, List.length_singleton, List.length_drop]
                        omega⟩
                    (by rw [sep_emp]; fperm hm4)
                · intro Jch hJch; fsimp [wpl]
                  by_cases hne : nu = orig
                  · refine jnz_ne_f hne (hJch ch m3 ⟨rfl, fun hc0 => ?_⟩)
                    subst hne
                    exact ⟨liveLevelIn_func hSt3'.1 hnuL (liveLevelIn_mono hPin03.1 hu0R), hc0⟩
                  · exact jnz_ne_t hne (hJch 1#32 m3 ⟨rfl, fun h => by cases h⟩)
            | nil =>
              have hilen : i.toNat = lus0.length := by
                have := congrArg List.length hsplit; simp at this; omega
              have hult : i.ult len = false := by
                unfold BitVec.ult; rw [hlenEq, hilen]; exact decide_eq_false (Nat.lt_irrefl _)
              have hmapSnd : filled.map (fun e => e.2.1) = lus0 := by simpa using hsplit
              clear ih2; fsimp [wpl]; refine jnz_f hult ?_
              by_cases hchZ : ch = 0#32
              · refine jnz_p hchZ ?_
                refine arr_dec_fwd_pin_wp (n := len) (ws := filled.map Prod.fst) (tail := tail2)
                  hDec hFr0 hPinBase hPin2 hSt2 hcapPos (by simp [hflen, hilen, hlenEq]) (by omega)
                  (by simp [htot]) hcapLt hm2 ?_
                intro H3 m3 hPin03 hSt3 hm3
                refine wpCall hFree <| lkTwoZoneExt_free_bytes_l hraw0 hcapPos hnone hbsLen2
                  hFr0 hm3 fun m4 hm4 => ?_
                have hus3 : LiveLevelsIn H3 us0p lus0 := liveLevelsIn_mono hPin03.1 hus0
                have husNe : us0p ≠ 0#64 := liveLevels_ptr_ne0_l hus3
                have hselfRel : v2LevelListInstRel lps lvs lus0 lus0 := by
                  have h1 := v2LevelListInstRel_of_triples filled (fun e he => (hfReal e he).2.1)
                  have hEq : filled.map (fun e => e.2.2) = filled.map (fun e => e.2.1) :=
                    List.map_congr_left fun e he => hch0 hchZ e he
                  rw [hEq, hmapSnd] at h1; exact h1
                exact wpCall hInc <| lkAlgLe_inc hSt3 (liveLevels_liveObjAt_l hus3) hm4
                  fun m5 hle5 hSt5 hm5 =>
                    hQ0 us0p (H3.incAtN us0p 1) m5 (lkHeapPin_incAtN us0p hPin03)
                      (by rw [ite_eq_right husNe]; exact hSt5) hm5 fun _ =>
                      ⟨lus0, liveLevelsIn_mono hle5 hus3, hselfRel, fun u hu => (husProp u hu).1⟩
              · refine jnz_np hchZ ?_
                let ws := filled.map Prod.fst
                have hStAcc0 :
                    LkAlgHeapInvLe M Hc (rcAdd1 (rcAddList R (ws.take len.toNat)) 1#64) := by
                  rw [show ws.take len.toNat = ws by
                    exact List.take_of_length_le (by simp [ws, hflen, hilen, hlenEq])]
                  exact lkAlgLe_add_scalar (by decide) hSt2
                refine wp_while_record (ts := [i64, i64])
                  (α := BitVec 64 × BitVec 64 × LkHeapMap)
                  (fun s => (s.1, s.2.1, ())) (fun s => s.1.toNat)
                  (fun s => s.1.toNat ≤ lus0.length ∧ LkHeapPin H0 s.2.2 ∧
                    LkAlgHeapInvLe M s.2.2 (rcAdd1 (rcAddList R (ws.take s.1.toNat)) s.2.1) ∧
                    LiveLevelsIn s.2.2 s.2.1
                      ((filled.drop s.1.toNat).map fun e => e.2.2) ∧
                    (∀ e ∈ filled.take s.1.toNat,
                      LiveLevelIn s.2.2 e.1 e.2.2))
                  (fun s => LkTwoZoneExtInv rt s.2.2 LkPersistMap.empty
                      (AllocMap.insert ext raw cap) ⋆
                    bytes raw (bytes64 ws ++ tail2) ⋆ F) emp
                  (fun _L3 hL3 => hL3 (len, 1#64, Hc) m2
                    ⟨by dsimp only; omega, hPin2, hStAcc0,
                     by dsimp only; rw [List.drop_eq_nil_iff.mpr (by omega)]; rfl,
                     fun e he => (hfReal e (List.mem_of_mem_take he)).1⟩
                    (by rw [sep_emp]; exact hm2))
                  fun _L3 ⟨remL, acc, Hd⟩ m3 ⟨hremLe, hPinD, hStD, haccL, htakeL⟩ hm3 ih3 => ?_
                rw [sep_emp] at hm3; dsimp only [Blocks.get] at hremLe hPinD hStD haccL htakeL ⊢
                by_cases hremPos : 0 < remL.toNat
                · have hugt : (0#64 : BitVec 64).ult remL = true := by
                    unfold BitVec.ult; simp [hremPos]
                  have hsub1 : (remL - 1#64).toNat = remL.toNat - 1 := by
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                      show (1#64 : BitVec 64).toNat = 1 from rfl]
                  have hidxLt : remL.toNat - 1 < ws.length := by simp [ws]; omega
                  have hsp := bytes64_split_word (base := raw) (ws := ws) (tail := tail2)
                    (F := LkTwoZoneExtInv rt Hd LkPersistMap.empty
                      (AllocMap.insert ext raw cap) ⋆ F)
                    (k := remL.toNat - 1) hidxLt (by simp [ws]; omega) (by fperm hm3)
                  have haddr : raw + (remL - 1#64) * (8 : BitVec 64) =
                      raw + BitVec.ofNat 64 (8 * (remL.toNat - 1)) := by
                    rw [bv64_mul8_eq_l (by rw [hsub1]; omega), hsub1]
                  have hekMem : filled[remL.toNat - 1]'(by omega) ∈ filled.take remL.toNat := by
                    have htk : filled.take remL.toNat =
                        filled.take (remL.toNat - 1) ++ [filled[remL.toNat - 1]'(by omega)] := by
                      conv => lhs; rw [show remL.toNat = (remL.toNat - 1) + 1 by omega]
                      exact List.take_succ_eq_append_getElem (by omega)
                    rw [htk]; exact List.mem_append_right _ List.mem_cons_self
                  have hwsGet :
                      ws[remL.toNat - 1]'hidxLt = (filled[remL.toNat - 1]'(by omega)).1 := by
                    simp [ws]
                  have hhdL : LiveLevelIn Hd (ws[remL.toNat - 1]'hidxLt)
                      (filled[remL.toNat - 1]'(by omega)).2.2 :=
                    hwsGet ▸ htakeL _ hekMem
                  have hStCons : LkAlgHeapInvLe M Hd
                      (rcAdd1 (rcAdd1 (rcAddList R (ws.take (remL.toNat - 1)))
                        (ws[remL.toNat - 1]'hidxLt)) acc) := by
                    have htk : ws.take remL.toNat =
                        ws.take (remL.toNat - 1) ++ [ws[remL.toNat - 1]'hidxLt] := by
                      conv => lhs; rw [show remL.toNat = (remL.toNat - 1) + 1 by omega]
                      exact List.take_succ_eq_append_getElem hidxLt
                    have hEq : rcAdd1 (rcAddList R (ws.take remL.toNat)) acc =
                        rcAdd1 (rcAdd1 (rcAddList R (ws.take (remL.toNat - 1)))
                          (ws[remL.toNat - 1]'hidxLt)) acc := by
                      rw [htk, rcAddList_append]
                      funext q; simp only [rcAddList_eval, rcAdd1, List.count_cons, List.count_nil,
                        beq_iff_eq]
                      by_cases h : q = ws[remL.toNat - 1]'hidxLt
                      · subst h; simp; omega
                      · have hne : ws[remL.toNat - 1]'hidxLt ≠ q := Ne.symm h; simp [h, hne]
                    exact hEq ▸ hStD
                  fsimp [wpl]; refine jnz_t hugt ?_
                  refine load_cell64_step _ (by fperm hsp) haddr ?_
                  refine wpCall hCons <| by
                    dsimp only [vals, Arg.val]
                    exact lkAlgLe_list_cons_lvls_pin hFr2 hPinBase hPinD
                      (lvl_rc_ge_pin R (ws.take (remL.toNat - 1))) hStCons hhdL haccL
                      (by fperm hm3) fun node He m4 hPinE _ hStE hm4 hnode => by
                        fsimp [wpl]; by_cases hn0 : node = 0#64
                        · subst hn0; clear ih3; refine jnz_p rfl ?_
                          have hStE' :
                              LkAlgHeapInvLe M He (rcAddList R (ws.take (remL - 1#64).toNat)) := by
                            rw [hsub1]; simpa using hStE
                          refine arr_dec_bwd_pin_wp (k := remL - 1#64) (ws := ws) (tail := tail2)
                            hDec hFr0 hPinBase hPinE hStE' hcapPos
                            (by rw [hsub1]; simp only [ws, List.length_map]; omega)
                            (by simp only [ws, List.length_map]; omega)
                            (by simp [ws, htot]) hcapLt (by fperm hm4) ?_
                          intro Hf m5 hPinF hStF hm5
                          exact wpCall hFree <| lkTwoZoneExt_free_bytes_l hraw0 hcapPos hnone
                            hbsLen2 hFr0 hm5 fun m6 hm6 => hQ0 0#64 Hf m6 hPinF
                              (by rw [ite_eq_left rfl]; exact hStF) hm6 fun h => absurd rfl h
                        · obtain ⟨hleDE, hconsL⟩ := hnode hn0
                          refine jnz_np hn0 ?_
                          have hdropCons : (filled.drop (remL.toNat - 1)).map
                              (fun e => e.2.2) =
                              (filled[remL.toNat - 1]'(by omega)).2.2 ::
                                (filled.drop remL.toNat).map
                                  (fun e => e.2.2) := by
                            rw [List.drop_eq_getElem_cons (by omega),
                              show remL.toNat - 1 + 1 = remL.toNat by omega, List.map_cons]
                          exact ih3 (remL - 1#64, node, He) m4 (by dsimp only; rw [hsub1]; omega)
                            ⟨by dsimp only; rw [hsub1]; omega, hPinE,
                             by dsimp only; rw [hsub1]; rw [ite_eq_right hn0] at hStE; exact hStE,
                             by dsimp only; rw [hsub1, hdropCons]; exact hconsL,
                             fun e he => liveLevelIn_mono hleDE
                               (htakeL e (List.mem_of_mem_take (by
                                 dsimp only at he
                                 have : filled.take (remL - 1#64).toNat =
                                   (filled.take remL.toNat).take (remL - 1#64).toNat := by
                                   rw [List.take_take, Nat.min_eq_left (by rw [hsub1]; omega)]
                                 rwa [this] at he)))⟩
                            (by rw [sep_emp]; fperm hm4)
                · have hugt : (0#64 : BitVec 64).ult remL = false := by
                    unfold BitVec.ult; simp [hremPos]
                  have hr0 : remL.toNat = 0 := by omega
                  clear ih3; fsimp [wpl]; refine jnz_f hugt ?_
                  rw [hr0, List.take_zero, rcAddList_nil] at hStD
                  rw [hr0, List.drop_zero] at haccL
                  have haccNe : acc ≠ 0#64 := liveLevels_ptr_ne0_l haccL
                  have hlistRel : v2LevelListInstRel lps lvs lus0 (filled.map fun e => e.2.2) := by
                    rw [← hmapSnd]
                    exact v2LevelListInstRel_of_triples filled (fun e he => (hfReal e he).2.1)
                  exact wpCall hFree <| lkTwoZoneExt_free_bytes_l hraw0 hcapPos hnone hbsLen2
                    hFr0 hm3 fun m4 hm4 => hQ0 acc Hd m4 hPinD
                      (by rw [ite_eq_right haccNe]; exact hStD) hm4 fun _ =>
                      ⟨filled.map fun e => e.2.2, haccL, hlistRel, fun u hu => by
                        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
                        exact (hfReal e he).2.2⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkLevelInstantiatePinLeSpec
#assert_std3 lkLevelListInstantiatePinLeSpec
#assert_std3 lk_level_instantiate_pin_le_wp
#assert_std3 lk_level_list_instantiate_pin_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyLevel
