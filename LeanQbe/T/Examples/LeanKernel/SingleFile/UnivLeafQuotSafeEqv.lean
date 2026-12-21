/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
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
# Total-Safety Discharge of `lk_expr_eqv` for Quot-Shaped Expressions
(`SingleFile/UnivLeafQuotSafeEqv`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard
proving unconditional memory safety (`XPost := False`, OOM-safe, preserving `lkDecodeModel.inv rt
st roots ⋆ R` with exact `st' = st`!) for real compiled `lk_expr_eqv.body` (`lk_expr_eq_core.body`
at `compare_bi = 0#32`) whenever at least one operand has `LkExprQuotShape` (`bvar`, `sort`,
`const`, `app`, `forallE` only — matching `expEq` and `expR` inside `lean__check_eq_type`), with
ZERO `LkExprEmptyMData` / `LkExprMemDet` / `LkIntPairCompat` restrictions on arbitrary
`sfSafeEnvInv` environments! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeEqv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.Cert
open Runtime.ProofsLeanObj Runtime.ProofsMpzBridge Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Replace Core.Instantiate Core.Abstract
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgCommon Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel
open Core.ProofsCoreAlgLevel2
open Core.ProofsCoreAlgPset Core.ProofsCoreAlgExprEq2Base
open Env.Spec
open Kernel FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivTcCicRuntimeWpBase
open UnivDeclStepTotalSafeBase UnivAddDeclLeafTotalSafeBase UnivLeafQuotSafeBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafQuotSafeEqv leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. `LkExprQuotShape` & `lkExprEqvQuotSafeSpec` -/

/-- A `LkLevel` free of `max`/`imax` nodes (always handled in the stackless fast loop of
`lk_level_eq`, requiring zero heap allocation and zero extra `LkMpz` limb bounds beyond
`limbs.length < 2 ^ 31`). -/
@[expose] def LkLevelNoMax : LkLevel → Prop
  | .zero | .param _ | .mvar _ => True
  | .succ u => LkLevelNoMax u
  | .max _ _ | .imax _ _ => False

/-- Parameterized structural shape (`bvar`, `sort`, `const`, `app`, `forallE` only) with a level
predicate `Lv`. -/
@[expose] def LkExprQuotShapeP (Lv : LkLevel → Prop) : LkExpr → Prop
  | .bvar _ => True
  | .sort u => Lv u
  | .const _ us => ∀ u ∈ us, Lv u
  | .app f a => LkExprQuotShapeP Lv f ∧ LkExprQuotShapeP Lv a
  | .forallE _ t b _ => LkExprQuotShapeP Lv t ∧ LkExprQuotShapeP Lv b
  | _ => False

/-- Structural shape of `expected_eq_type` / `expected_eq_refl_type` and all their subterms
(`bvar`, `sort`, `const`, `app`, `forallE` with `LkLevelNoMax` levels — never touches `mdata`,
`lit`, `proj`, `letE`, `lam`, `fvar`, `mvar`, `max`, or `imax`). -/
@[expose] def LkExprQuotShape : LkExpr → Prop := LkExprQuotShapeP LkLevelNoMax

/-- Read-only view of a `LkLevel` in memory `m` using `Env.ProofsUpstreamBase.UpNameAt`
(requiring only `limbs.length < 2 ^ 31`, matching `lkDecodeModel.inv` with ZERO extra MPZ
bounds). -/
@[expose] def UpLevelAt (m : Mem 64) : BitVec 64 → LkLevel → Prop
  | p, .zero => p = 1#64
  | p, .succ u =>
    ∃ (hdr : LeanObjHdr) (up : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 1#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) (LkLevel.succ u).data ⋆ R) m ∧ UpLevelAt m up u
  | p, .max u v =>
    ∃ (hdr : LeanObjHdr) (up vp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 2#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) (LkLevel.max u v).data ⋆ R) m
  | p, .imax u v =>
    ∃ (hdr : LeanObjHdr) (up vp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 3#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) (LkLevel.imax u v).data ⋆ R) m
  | p, .param n =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 4#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkLevel.param n).data ⋆ R) m ∧ Env.ProofsUpstreamBase.UpNameAt m np n
  | p, .mvar n =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 5#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkLevel.mvar n).data ⋆ R) m ∧ Env.ProofsUpstreamBase.UpNameAt m np n

/-- Read-only cons-list of `LkLevel`s in memory `m`. -/
@[expose] def UpLevelListAt (m : Mem 64) : BitVec 64 → List LkLevel → Prop
  | p, [] => p = 1#64
  | p, u :: us =>
    ∃ (hdr : LeanObjHdr) (hp tp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆ cell64 (p + 16#64) tp ⋆ R) m ∧
      UpLevelAt m hp u ∧ UpLevelListAt m tp us

/-- Read-only total-safety spec for `lk_level_eq` whenever either operand has `LkLevelNoMax`
(allocates nothing, returns `0#32` or `1#32` with unchanged memory `m`). -/
@[expose] def lkLevelEqRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_rt, _pool, a, b, ()) m Q _ =>
    ∃ (la lb : LkLevel),
      (LkLevelNoMax la ∨ LkLevelNoMax lb) ∧ UpLevelAt m a la ∧ UpLevelAt m b lb ∧
      ∀ r, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

/-- Read-only total-safety spec for `lk_level_list_eq` whenever either list has all
`LkLevelNoMax` elements. -/
@[expose] def lkLevelListEqRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_rt, _pool, us, vs, ()) m Q _ =>
    ∃ (lus lvs : List LkLevel),
      ((∀ u ∈ lus, LkLevelNoMax u) ∨ (∀ v ∈ lvs, LkLevelNoMax v)) ∧
      UpLevelListAt m us lus ∧ UpLevelListAt m vs lvs ∧
      ∀ r, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

/-- Unconditional read-only total-safety spec for `lk_expr_eqv` over `lkDecodeModel.inv` whenever
either operand has `LkExprQuotShape`. Preserves `st` and `roots` identically! -/
@[expose] def lkExprEqvQuotSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (st : DecodeSt) (roots : Bag) (ea eb : LkExpr) (R : Mem 64 → Prop),
      LiveExprIn st.1 a ea ∧ LiveExprIn st.1 b eb ∧
      (LkExprQuotShape ea ∨ LkExprQuotShape eb) ∧
      (lkDecodeModel.inv rt st roots ⋆ R) m ∧
      ∀ (res : BitVec 32) (m' : Mem 64),
        (lkDecodeModel.inv rt st roots ⋆ R) m' → Q (res, ()) m'

theorem lkExprEqvQuotSafeSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkExprEqvQuotSafeSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkExprEqvQuotSafeSpec xs m Q2 X2 := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, roots, ea, eb, R, ha, hb, hsh, hm, hq⟩ hi
  exact ⟨st, roots, ea, eb, R, ha, hb, hsh, hm, fun r m' hm' => hi _ _ (hq r m' hm')⟩

private theorem upLevelAt_data {m : Mem 64} {p : BitVec 64} {u : LkLevel}
    (h : UpLevelAt m p u) {Q : Post [i64]} {X : XPost} (hQ : Q (u.data, ()) m) :
    lkLevelDataSpec (p, ()) m Q X := by
  dsimp only [lkLevelDataSpec]
  have ha1 : p + 8#64 + ((1#8 : BitVec 8).setWidth 64 <<< 3) = p + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha2 : p + 8#64 + ((2#8 : BitVec 8).setWidth 64 <<< 3) = p + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  cases u with
  | zero => subst h; rw [ite_eq_left (by decide)]; exact hQ
  | succ _ =>
    rcases h with ⟨hdr, up, R, hns, _, hoth, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    exact ⟨hdr, _, cell64 (p + 8#64) up ⋆ R, by rw [hoth, ha1]; framecalc using hm, hQ⟩
  | max _ _ =>
    rcases h with ⟨hdr, up, vp, R, hns, _, hoth, hm⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    exact ⟨hdr, _, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R,
      by rw [hoth, ha2]; framecalc using hm, hQ⟩
  | imax _ _ =>
    rcases h with ⟨hdr, up, vp, R, hns, _, hoth, hm⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    exact ⟨hdr, _, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R,
      by rw [hoth, ha2]; framecalc using hm, hQ⟩
  | param _ =>
    rcases h with ⟨hdr, np, R, hns, _, hoth, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    exact ⟨hdr, _, cell64 (p + 8#64) np ⋆ R, by rw [hoth, ha1]; framecalc using hm, hQ⟩
  | mvar _ =>
    rcases h with ⟨hdr, np, R, hns, _, hoth, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    exact ⟨hdr, _, cell64 (p + 8#64) np ⋆ R, by rw [hoth, ha1]; framecalc using hm, hQ⟩

private theorem upLevelAt_tag {m : Mem 64} {p : BitVec 64} {u : LkLevel}
    (h : UpLevelAt m p u) {Q : Post [i32]} {X : XPost} (hQ : Q (lkLevelTag u, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  dsimp only [lkObjTagSpec]
  cases u with
  | zero => subst h; rw [ite_eq_left (by decide)]; exact hQ
  | succ _ =>
    rcases h with ⟨hdr, up, R, hns, ht, _, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, by framecalc using hm, ?_⟩; rw [ht]; exact hQ
  | max _ _ =>
    rcases h with ⟨hdr, up, vp, R, hns, ht, _, hm⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, by framecalc using hm, ?_⟩; rw [ht]; exact hQ
  | imax _ _ =>
    rcases h with ⟨hdr, up, vp, R, hns, ht, _, hm⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, by framecalc using hm, ?_⟩; rw [ht]; exact hQ
  | param _ =>
    rcases h with ⟨hdr, np, R, hns, ht, _, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, by framecalc using hm, ?_⟩; rw [ht]; exact hQ
  | mvar _ =>
    rcases h with ⟨hdr, np, R, hns, ht, _, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, by framecalc using hm, ?_⟩; rw [ht]; exact hQ

private theorem lk_level_eq_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, lkLevelEqRoSpec xs m Q X → Func.wp Γ lk_level_eq.body xs m Q X := by
  dsimp [lk_level_eq]
  rintro ⟨rt, pool, a0, b0, ⟨⟩⟩ m0 Q X ⟨la0, lb0, hnm0, ha0, hb0, hQ0⟩
  unfold Func.wp lk_level_eq_body
  refine wp_join_state (ts := [i64, i64]) (α := Unit) (fun _ => (0#64, 0#64, ()))
    (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _Jb _ => ?_
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkLevel × LkLevel)
    (fun s => (s.1, s.2.1, ())) (fun s => lkLevelSize s.2.2.1 + lkLevelSize s.2.2.2)
    (fun s => (LkLevelNoMax s.2.2.1 ∨ LkLevelNoMax s.2.2.2) ∧
      UpLevelAt m0 s.1 s.2.2.1 ∧ UpLevelAt m0 s.2.1 s.2.2.2)
    (fun _ => Eq m0) emp
    (fun _L hL => hL (a0, b0, la0, lb0) m0 ⟨hnm0, ha0, hb0⟩ (by rw [sep_emp]))
    fun _L ⟨ca, cb, la, lb⟩ m1 ⟨hnm, hla, hlb⟩ hm1 ih0 => ?_
  rw [sep_emp] at hm1; subst hm1; simp only [Blocks.get]
  by_cases hptr : ca = cb
  · subst hptr; clear ih0; have hq := hQ0 1#32 (Or.inr rfl); clear hQ0; sym => fsteps
  · sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
    refine upLevelAt_data hla ?_
    apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
    refine upLevelAt_data hlb ?_
    by_cases hdeq : la.data = lb.data
    · rw [hdeq]; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine upLevelAt_tag hla ?_
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine upLevelAt_tag hlb ?_
        by_cases hteq : lkLevelTag la = lkLevelTag lb
        · rw [← hteq]
          by_cases ht1 : lkLevelTag la = 1#32
          · rw [ht1]
            cases la with
            | succ a' =>
              cases lb with
              | succ b' =>
                rcases hla with ⟨_, pa, _, _, _, _, hmA, ha'⟩
                rcases hlb with ⟨_, pb, _, _, _, _, hmB, hb'⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨pa, _, by rw [bv64_add_off0_l]; framecalc using hmA, ?_⟩
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨pb, _, by rw [bv64_add_off0_l]; framecalc using hmB, ?_⟩
                  exact ih0 (pa, pb, a', b') m0 (by simp [lkLevelSize]; omega)
                    ⟨by simpa [LkLevelNoMax] using hnm, ha', hb'⟩ (by rw [sep_emp])
              | _ => simp [lkLevelTag] at hteq
            | _ => simp [lkLevelTag] at ht1
          · sym => fsteps_nogrp; ftactic =>
              refine wp_join_state0 (α := Unit)
                (fun _ m' => m0 = m' ∧ (lkLevelTag la = 4#32 ∨ lkLevelTag la = 5#32)) ?_ ?_
              · rintro _Jn _ _ ⟨rfl, h45⟩
                have hUnp : ∃ (na nb : LkName) (pa pb : BitVec 64) (RA RB : Mem 64 → Prop),
                    (cell64 (ca + 8#64) pa ⋆ RA) m0 ∧ (cell64 (cb + 8#64) pb ⋆ RB) m0 ∧
                    Env.ProofsUpstreamBase.UpNameAt m0 pa na ∧
                    Env.ProofsUpstreamBase.UpNameAt m0 pb nb := by
                  cases la with
                  | param na =>
                    cases lb with
                    | param nb =>
                      rcases hla with ⟨_, pa, _, _, _, _, hmA, hna⟩
                      rcases hlb with ⟨_, pb, _, _, _, _, hmB, hnb⟩
                      exact ⟨na, nb, pa, pb, _, _, by framecalc using hmA, by framecalc using hmB,
                        hna, hnb⟩
                    | _ => simp at hteq
                  | mvar na =>
                    cases lb with
                    | mvar nb =>
                      rcases hla with ⟨_, pa, _, _, _, _, hmA, hna⟩
                      rcases hlb with ⟨_, pb, _, _, _, _, hmB, hnb⟩
                      exact ⟨na, nb, pa, pb, _, _, by framecalc using hmA, by framecalc using hmB,
                        hna, hnb⟩
                    | _ => simp at hteq
                  | _ => simp [lkLevelTag] at h45
                obtain ⟨na, nb, pa, pb, RA, RB, hmA, hmB, hna, hnb⟩ := hUnp
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨pa, RA, by rw [bv64_add_off0_l]; exact hmA, ?_⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨pb, RB, by rw [bv64_add_off0_l]; exact hmB, ?_⟩
                apply wp_call_of_spec; apply hNEq
                dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
                refine ⟨na, nb, hna, hnb, ?_⟩
                by_cases hne : na = nb
                · rw [ite_eq_left hne]; exact hQ0 1#32 (Or.inr rfl)
                · rw [ite_eq_right hne]; exact hQ0 0#32 (Or.inl rfl)
              · intro _Jn hJn
                cases la with
                | zero =>
                  cases lb with
                  | zero => exact absurd (hla.trans hlb.symm) hptr
                  | _ => simp at hteq
                | succ _ => exact absurd rfl ht1
                | max _ _ =>
                  cases lb with
                  | max _ _ => simp [LkLevelNoMax] at hnm
                  | _ => simp at hteq
                | imax _ _ =>
                  cases lb with
                  | imax _ _ => simp [LkLevelNoMax] at hnm
                  | _ => simp at hteq
                | param _ =>
                  have hJ := hJn () m0 ⟨rfl, Or.inl rfl⟩
                  clear ih0; sym => fsteps; tactic => exact hJ
                | mvar _ =>
                  have hJ := hJn () m0 ⟨rfl, Or.inr rfl⟩
                  clear ih0; sym => fsteps; tactic => exact hJ
        · clear ih0; have hq := hQ0 0#32 (Or.inl rfl); clear hQ0; sym => fsteps
    · clear ih0; have hq := hQ0 0#32 (Or.inl rfl); clear hQ0; sym => fsteps

private theorem sfCanonΓL1_has_level_eq_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_eq" lkLevelEqRoSpec := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have hL : List.Sublist [lk_level_data, lk_level_eq] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_level_data" || f.name == "lk_level_eq") rfl
  have hCore : List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_ctor_get, lk_name_eq, lk_level_data] ++ [lk_level_eq]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hMh hO hN hL (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_name_eq, lk_level_data]) (f := lk_level_eq)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_level_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_eq_ro_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_level_data ro hnd)
      (sfCanonΓL1_has_name_eq_ro ro hnd) xs m Q _ hs)

private theorem lk_level_list_eq_ro_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hEq : Γ.Has "lk_level_eq" lkLevelEqRoSpec) :
    ∀ xs m Q X, lkLevelListEqRoSpec xs m Q X → Func.wp Γ lk_level_list_eq.body xs m Q X := by
  dsimp [lk_level_list_eq]
  rintro ⟨rt, pool, us0, vs0, ⟨⟩⟩ m0 Q X ⟨lus0, lvs0, hnm0, hus0, hvs0, hQ0⟩
  unfold Func.wp lk_level_list_eq_body
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkLevel × List LkLevel)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length + s.2.2.2.length)
    (fun s => ((∀ u ∈ s.2.2.1, LkLevelNoMax u) ∨ (∀ v ∈ s.2.2.2, LkLevelNoMax v)) ∧
      UpLevelListAt m0 s.1 s.2.2.1 ∧ UpLevelListAt m0 s.2.1 s.2.2.2)
    (fun _ => Eq m0) emp
    (fun _L hL => hL (us0, vs0, lus0, lvs0) m0 ⟨hnm0, hus0, hvs0⟩ (by rw [sep_emp]))
    fun _L ⟨us, vs, lus, lvs⟩ m1 ⟨hnm, hus, hvs⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; simp only [Blocks.get]
  by_cases hptr : us = vs
  · subst hptr; clear ih; have hq := hQ0 1#32 (Or.inr rfl); clear hQ0; sym => fsteps
  · sym => fsteps_nogrp; ftactic =>
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m' => m0 = m' ∧ v = if lus.isEmpty then 1#32 else 0#32) ?_ ?_
    · rintro _J1 su _ ⟨rfl, rfl⟩
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun v m' => m0 = m' ∧ v = if lvs.isEmpty then 1#32 else 0#32) ?_ ?_
      · rintro _J2 sv _ ⟨rfl, rfl⟩
        cases lus with
        | nil =>
          cases lvs with
          | nil => exact absurd (hus.trans hvs.symm) hptr
          | cons _ _ =>
            clear ih; simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte]; have hq := hQ0 0#32 (Or.inl rfl); clear hQ0; sym => fsteps
        | cons u lus' =>
          rcases hus with ⟨_, huP, tuP, _, _, hmU, huAt, htuAt⟩
          cases lvs with
          | nil =>
            clear ih; simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte]; have hq := hQ0 0#32 (Or.inl rfl); clear hQ0; sym => fsteps
          | cons v lvs' =>
            rcases hvs with ⟨_, hvP, tvP, _, _, hmV, hvAt, htvAt⟩
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨huP, _, by rw [bv64_add_off0_l]; framecalc using hmU, ?_⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨hvP, _, by rw [bv64_add_off0_l]; framecalc using hmV, ?_⟩
              apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkLevelEqRoSpec]
              refine ⟨u, v,
                hnm.elim (fun h => Or.inl (h u (by simp))) (fun h => Or.inr (h v (by simp))),
                huAt, hvAt, fun r hr => ?_⟩
              rcases hr with rfl | rfl
              · clear ih; have hq := hQ0 0#32 (Or.inl rfl); clear hQ0; sym => fsteps
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨tuP, _, by rw [bv64_add_off1_l]; framecalc using hmU, ?_⟩
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨tvP, _, by rw [bv64_add_off1_l]; framecalc using hmV, ?_⟩
                  exact ih (tuP, tvP, lus', lvs') m0 (by simp; omega)
                    ⟨hnm.elim (fun h => Or.inl fun x hx => h x (by simp [hx]))
                      (fun h => Or.inr fun x hx => h x (by simp [hx])),
                     htuAt, htvAt⟩ (by rw [sep_emp])
      · intro _J2 hJ2
        cases lvs with
        | nil =>
          subst hvs; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
          have hJ := hJ2 1#32 m0 ⟨rfl, rfl⟩; clear ih; sym => fsteps; tactic => exact hJ
        | cons _ _ =>
          rcases hvs with ⟨_, _, _, _, hnsV, _⟩
          have hv0 := (isTaggedScalar_false_iff_and1_eq vs).mp hnsV
          have hJ := hJ2 0#32 m0 ⟨rfl, rfl⟩; clear ih; sym => fsteps; tactic => exact hJ
    · intro _J1 hJ1
      cases lus with
      | nil =>
        subst hus; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
        have hJ := hJ1 1#32 m0 ⟨rfl, rfl⟩; clear ih; sym => fsteps; tactic => exact hJ
      | cons _ _ =>
        rcases hus with ⟨_, _, _, _, hnsU, _⟩
        have hu0 := (isTaggedScalar_false_iff_and1_eq us).mp hnsU
        have hJ := hJ1 0#32 m0 ⟨rfl, rfl⟩; clear ih; sym => fsteps; tactic => exact hJ

private theorem sfCanonΓL1_has_level_list_eq_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_list_eq" lkLevelListEqRoSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_ctor_get") rfl
  have hL : List.Sublist [lk_level_eq, lk_level_list_eq] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_eq" || f.name == "lk_level_list_eq") rfl
  have hCore : List.Sublist ([lk_ctor_get, lk_level_eq] ++ [lk_level_list_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get, lk_level_eq]) (f := lk_level_list_eq)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_level_list_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_list_eq_ro_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_level_eq_ro ro hnd) xs m Q _ hs)

/-! ## 2. `sfCanonΓL1_has_pset_insert_strong` & `LiveExprIn` Read-Only Extractors -/

theorem sfCanonΓL1_has_pset_insert_strong (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_pset_insert" lkPsetInsertStrongSpec := by
  have hReh : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_pset_rehash" lkPsetRehashSpec :=
    sfCanonΓL1_has_rtCore ro hnd (f := lk_pset_rehash)
      (by simp [sfRtObjLive_fns, sfHmapPsetLive_fns]) rfl rfl rfl
      (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])
  have hH : List.Sublist [lk_hash_pair, lk_pset_rehash, lk_pset_contains, lk_pset_insert]
      lkHashMap_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_hash_pair" || f.name == "lk_pset_rehash" ||
      f.name == "lk_pset_contains" || f.name == "lk_pset_insert") rfl
  have hCore : List.Sublist ([lk_hash_pair, lk_pset_rehash, lk_pset_contains] ++
      [lk_pset_insert]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hH (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_hash_pair, lk_pset_rehash, lk_pset_contains])
    (f := lk_pset_insert) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_pset_insert_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_pset_insert_strong_wp _ (sfCanonΓL1_has_pset_contains ro hnd)
      hReh (sfCanonΓL1_has_hash_pair ro hnd) xs m Q _ hs)

private theorem liveExpr_ctor_heap {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) :
    ∃ (objs : List (BitVec 64)) (sc : List UInt8) (o : LkHeapObj),
      LkTwoZoneCtor H LkPersistMap.empty p (lkExprTag e).toNat objs sc ∧
      H p = some o ∧ o.hdr.tag.toNat = (lkExprTag e).toNat ∧
      o.hdr.other.toNat = objs.length ∧ o.pay = .ctor objs sc := by
  have hc : ∃ objs sc, LkTwoZoneCtor H LkPersistMap.empty p (lkExprTag e).toNat objs sc := by
    cases e with
    | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact ⟨_, _, hc⟩
    | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
    | sort _ => rcases he with ⟨_, hc, _, _⟩; exact ⟨_, _, hc⟩
    | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact ⟨_, _, hc⟩
    | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact ⟨_, _, hc⟩
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩; exact ⟨_, _, hc⟩
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; exact ⟨_, _, hc⟩
  obtain ⟨objs, sc, hctor⟩ := hc
  rcases hctor.2.2 with ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩
  · exact ⟨objs, sc, o, hctor, ho, ht, hoth, hpay⟩
  · cases hp

private theorem liveExpr_hdr_data_in {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F0 : Mem 64 → Prop} {mR : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) :
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.setWidth 32 = lkExprTag e ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data ⋆ R) mR := by
  obtain ⟨objs, sc, o, hctor, ho, ht, hoth, hpay⟩ := liveExpr_ctor_heap he
  have hsc8 : ∃ rest : List UInt8, sc = scalarToBytes i64 e.data ++ rest := by
    cases e with
    | bvar _ =>
      rcases he with ⟨_, hc, _, _⟩
      rcases hc.2.2 with ⟨o', ho', _, _, hp'⟩ | ⟨_, hp, _⟩
      · rw [ho] at ho'; cases ho'; rw [hpay] at hp'; cases hp'; exact ⟨[], by simp⟩
      · cases hp
    | fvar _ | mvar _ | lit _ =>
      rcases he with ⟨_, hc, _⟩
      rcases hc.2.2 with ⟨o', ho', _, _, hp'⟩ | ⟨_, hp, _⟩
      · rw [ho] at ho'; cases ho'; rw [hpay] at hp'; cases hp'; exact ⟨[], by simp⟩
      · cases hp
    | sort _ =>
      rcases he with ⟨_, hc, _, _⟩
      rcases hc.2.2 with ⟨o', ho', _, _, hp'⟩ | ⟨_, hp, _⟩
      · rw [ho] at ho'; cases ho'; rw [hpay] at hp'; cases hp'; exact ⟨[], by simp⟩
      · cases hp
    | const _ _ =>
      rcases he with ⟨_, _, hc, _, _, _⟩
      rcases hc.2.2 with ⟨o', ho', _, _, hp'⟩ | ⟨_, hp, _⟩
      · rw [ho] at ho'; cases ho'; rw [hpay] at hp'; cases hp'; exact ⟨[], by simp⟩
      · cases hp
    | app _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hc, _, _⟩
      rcases hc.2.2 with ⟨o', ho', _, _, hp'⟩ | ⟨_, hp, _⟩
      · rw [ho] at ho'; cases ho'; rw [hpay] at hp'; cases hp'; exact ⟨[], by simp⟩
      · cases hp
    | lam _ _ _ bi | forallE _ _ _ bi =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩
      rcases hc.2.2 with ⟨o', ho', _, _, hp'⟩ | ⟨_, hp, _⟩
      · rw [ho] at ho'; cases ho'; rw [hpay] at hp'; cases hp'; exact ⟨[_], rfl⟩
      · cases hp
    | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩
      rcases hc.2.2 with ⟨o', ho', _, _, hp'⟩ | ⟨_, hp, _⟩
      · rw [ho] at ho'; cases ho'; rw [hpay] at hp'; cases hp'; exact ⟨[], by simp⟩
      · cases hp
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩
      rcases hc.2.2 with ⟨o', ho', _, _, hp'⟩ | ⟨_, hp, _⟩
      · rw [ho] at ho'; cases ho'; rw [hpay] at hp'; cases hp'; exact ⟨[_], rfl⟩
      · cases hp
  obtain ⟨rest, rfl⟩ := hsc8
  obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
  dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
  have hwf := hwfPay p o ho; rw [hpay] at hwf
  have hsl8 : (scalarToBytes i64 e.data).length = 8 := scalarToBytes_length i64 _
  have hlenR : (scalarToBytes i64 e.data ++ rest).length ≤ 2 ^ 64 := by
    have h1 := hwf.2.2.2.1; have h2 := hwf.2.2.2.2; omega
  have hsplit := univ_bytes_split_at (p + BitVec.ofNat 64 (8 + objs.length * 8))
    (scalarToBytes i64 e.data ++ rest) 8 (by rw [List.length_append, hsl8]; omega) hlenR
  rw [List.take_left' hsl8, List.drop_left' hsl8] at hsplit
  have hc64 : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 e.data) =
      cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) e.data := by
    unfold bytes cell64 scalarToBytes toBits; rfl
  rw [hsplit, hc64] at hF
  have haddr : p + BitVec.ofNat 64 (8 + objs.length * 8) =
      p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have hlt256 : o.hdr.other.toNat < 256 := o.hdr.other.isLt
    change (BitVec.ofNat 64 (8 + objs.length * 8)).toNat =
      (8#64 + (o.hdr.other.setWidth 64 <<< (3 : Nat))).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      hoth, Nat.mod_eq_of_lt (by omega)]
  rw [haddr] at hF
  have htagEq : o.hdr.tag.setWidth 32 = lkExprTag e := by
    apply BitVec.eq_of_toNat_eq
    have hlt : o.hdr.tag.toNat < 256 := o.hdr.tag.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), ht]
  exact ⟨hctor.2.1, o.hdr, _, htagEq, by framecalc using hF⟩

private theorem liveExpr_field_in {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F0 : Mem 64 → Prop} {mR : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (i : Nat) (hi : i < objs.length) :
    ∃ R, (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) (objs[i]'hi) ⋆ R) mR := by
  rcases hc.2.2 with ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩
  · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
    obtain ⟨R, hC⟩ := lkHeapObj_ctor_field_sep hpay hF i hi
    refine ⟨R, ?_⟩
    have haddr : p + 8#64 + BitVec.ofNat 64 (i * 8) = p + BitVec.ofNat 64 (8 + i * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rwa [haddr] at hC
  · cases hp

private theorem eqSafe_wpHash {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 F : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {e : LkExpr}
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) (hm : (F ⋆ Eq mR) m) (he : LiveExprIn H p e)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (lkDataHash e.data, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_expr_hash" (Arg.var p, ()) k) m := by
  obtain ⟨_, hdr, R, _, hmem⟩ := liveExpr_hdr_data_in hdom hwfPay hmR he
  apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec, lkExprDataSpec]
  exact ⟨hdr, e.data, R ⋆ F, sep_eq_lift hmem hm, hk⟩

private theorem eqSafe_wpTag {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 F : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {e : LkExpr}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) (hm : (F ⋆ Eq mR) m) (he : LiveExprIn H p e)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (lkExprTag e, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ()) k) m := by
  obtain ⟨hns, hdr, R, ht, hmem⟩ := liveExpr_hdr_data_in hdom hwfPay hmR he
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hdr, cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data ⋆ R ⋆ F, ?_, ht ▸ hk⟩
  have h1 := sep_eq_lift hmem hm; framecalc using h1

private theorem eqSafe_wpIsExcl {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 F : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {e : LkExpr}
    (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) (hm : (F ⋆ Eq mR) m) (he : LiveExprIn H p e)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : ∀ r, (r = 0#32 ∨ r = 1#32) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_is_exclusive" (Arg.var p, ()) k) m := by
  obtain ⟨_, _, _, hctor, _, _, _, _⟩ := liveExpr_ctor_heap he
  obtain ⟨hns, hdr, R, _, hmem⟩ := liveExpr_hdr_data_in hdom hwfPay hmR he
  apply wp_call_of_spec; apply hExcl; dsimp only [vals, Arg.val, lkIsExclusiveSpec]
  rw [ite_eq_right (not_or.mpr ⟨hctor.1, by rw [hns]; decide⟩)]
  refine ⟨hdr, cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data ⋆ R ⋆ F, ?_, ?_⟩
  · have h1 := sep_eq_lift hmem hm; framecalc using h1
  · cases lkRcIsExcl hdr.rc
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hk 0#32 (Or.inl rfl)
    · simp only [↓reduceIte]; exact hk 1#32 (Or.inr rfl)

private theorem eqSafe_bytes_at16 (p v : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 1 * 8)) (scalarToBytes i64 v) = cell64 (p + 16#64) v := rfl

private theorem eqSafe_bytes_at24 (p v : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 v) = cell64 (p + 24#64) v := rfl

private theorem eqSafe_array64_upCell64 (base : BitVec 64) :
    ∀ (xs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      (array64 base xs ⋆ F) m →
      ∀ (i : Nat) (hi : i < xs.length),
        Env.ProofsUpstreamBase.UpCell64 m (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, F, m, hm, 0, _ => by
    rw [array64_cons] at hm
    have h0 : base + BitVec.ofNat 64 (0 * 8) = base := by rw [Nat.zero_mul]; exact BitVec.add_zero _
    rw [h0]; dsimp only [List.getElem_cons_zero]
    exact ⟨array64 (base + 8#64) xs ⋆ F, by framecalc using hm⟩
  | x :: xs, F, m, hm, i + 1, hi => by
    rw [array64_cons] at hm
    have ih := eqSafe_array64_upCell64 (base + 8#64) xs (cell64 base x ⋆ F) m
      (by framecalc using hm) i (Nat.lt_of_succ_lt_succ hi)
    have haddr : base + 8#64 + BitVec.ofNat 64 (i * 8) =
        base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (8#64 : BitVec 64).toNat = 8 from rfl]
      rw [Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]
    rw [haddr] at ih; exact ih

private theorem eqSafe_liveNat_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR)
    {p : BitVec 64} {n : Nat} (hn : LiveNatIn H p n) :
    Env.ProofsUpstreamBase.UpNatAt mR p n := by
  unfold Env.ProofsUpstreamBase.UpNatAt
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
      hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left hle]
  · rw [ite_eq_right (by omega)]
    have hwf := hwfH p eo ho
    have hmpz := hmpzWf p eo mpA mpS mpD limbs lcap ho hpay
    obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨eo, ho⟩) ho hmR
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
    dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
    have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmpSEq] at hF
    refine ⟨hwf.1, hwf.2, limbs, mpD, hpos, hmpz.1, htop, hval,
      ⟨_, by framecalc using hF⟩, ⟨_, by framecalc using hF⟩,
      eqSafe_array64_upCell64 mpD limbs _ mR (by framecalc using hF)⟩
  · cases hp

private theorem eqSafe_liveStr_at {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) {p : BitVec 64} {bs : List UInt8}
    (hs : LiveStrIn H p bs) : Core.ProofsNameLevelCtors.lkStringMemAt p bs mR := by
  rcases hs with ⟨_, _, hfit, ⟨o, sz, arrCap, ulen, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay, hsz] at hF; dsimp only [LkObjPayload.atPtr] at hF
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
      unfold bytes; exact Mem.At_append_sep bs [0] (p + 32#64) (by simp; omega)
    rw [hsp] at hF; exact ⟨hfit, _, by framecalc using hF⟩
  · cases hp

private theorem eqSafe_liveName_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm → Env.ProofsUpstreamBase.UpNameAt mR p nm
  | _, .anonymous, h => h
  | p, .str pre bs, ⟨pp, sp, hc, hpre, hs⟩ => by
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, sp].length = 2 from rfl, eqSafe_bytes_at24] at hF
      have htag8 : o.hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by framecalc using hF⟩, pp, sp,
        ⟨_, by framecalc using hF⟩, ⟨_, by framecalc using hF⟩, ⟨_, by framecalc using hF⟩,
        eqSafe_liveName_up hdom hwfH hmpzWf hmR hpre, eqSafe_liveStr_at hdom hmR hs⟩
    · cases hp0
  | p, .num pre n, ⟨pp, np, hc, hpre, hn⟩ => by
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, np].length = 2 from rfl, eqSafe_bytes_at24] at hF
      have htag8 : o.hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by framecalc using hF⟩, pp, np,
        ⟨_, by framecalc using hF⟩, ⟨_, by framecalc using hF⟩, ⟨_, by framecalc using hF⟩,
        eqSafe_liveName_up hdom hwfH hmpzWf hmR hpre, eqSafe_liveNat_up hdom hwfH hmpzWf hmR hn⟩
    · cases hp0

private theorem eqSafe_liveLevel_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) :
    ∀ {p : BitVec 64} {u : LkLevel}, LiveLevelIn H p u → UpLevelAt mR p u
  | _, .zero, h => h
  | p, .succ u, ⟨up, hc, hu⟩ => by
    rcases hc with ⟨_, hpNs, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_nil, show [up].length = 1 from rfl, eqSafe_bytes_at16] at hF
      exact ⟨o.hdr, up, _, hpNs, BitVec.eq_of_toNat_eq htag, BitVec.eq_of_toNat_eq hoth,
        by framecalc using hF, eqSafe_liveLevel_up hdom hwfH hmpzWf hmR hu⟩
    · cases hp0
  | p, .max u v, ⟨up, vp, hc, _, _⟩ => by
    rcases hc with ⟨_, hpNs, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [up, vp].length = 2 from rfl, eqSafe_bytes_at24] at hF
      exact ⟨o.hdr, up, vp, _, hpNs, BitVec.eq_of_toNat_eq htag, BitVec.eq_of_toNat_eq hoth,
        by framecalc using hF⟩
    · cases hp0
  | p, .imax u v, ⟨up, vp, hc, _, _⟩ => by
    rcases hc with ⟨_, hpNs, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [up, vp].length = 2 from rfl, eqSafe_bytes_at24] at hF
      exact ⟨o.hdr, up, vp, _, hpNs, BitVec.eq_of_toNat_eq htag, BitVec.eq_of_toNat_eq hoth,
        by framecalc using hF⟩
    · cases hp0
  | p, .param n, ⟨np, hc, hn⟩ => by
    rcases hc with ⟨_, hpNs, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_nil, show [np].length = 1 from rfl, eqSafe_bytes_at16] at hF
      exact ⟨o.hdr, np, _, hpNs, BitVec.eq_of_toNat_eq htag, BitVec.eq_of_toNat_eq hoth,
        by framecalc using hF, eqSafe_liveName_up hdom hwfH hmpzWf hmR hn⟩
    · cases hp0
  | p, .mvar n, ⟨np, hc, hn⟩ => by
    rcases hc with ⟨_, hpNs, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_nil, show [np].length = 1 from rfl, eqSafe_bytes_at16] at hF
      exact ⟨o.hdr, np, _, hpNs, BitVec.eq_of_toNat_eq htag, BitVec.eq_of_toNat_eq hoth,
        by framecalc using hF, eqSafe_liveName_up hdom hwfH hmpzWf hmR hn⟩
    · cases hp0

private theorem eqSafe_liveLevelList_up {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F0 : Mem 64 → Prop} {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfH : LkHeapWf H) (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) :
    ∀ {p : BitVec 64} {us : List LkLevel},
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us p →
      UpLevelListAt mR p us
  | _, [], h => h
  | p, u :: us, ⟨hp, tp, hc, hu, htl⟩ => by
    rcases hc with ⟨_, hpNs, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkHeapObjsMem_focus_lt ((hdom p).mp ⟨o, ho⟩) ho hmR
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hF
      exact ⟨o.hdr, hp, tp, _, hpNs, by framecalc using hF,
        eqSafe_liveLevel_up hdom hwfH hmpzWf hmR hu,
        eqSafe_liveLevelList_up hdom hwfH hmpzWf hmR htl⟩
    · cases hp0

private theorem upNatAt_lift_m {F : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64} {n : Nat}
    (hF : (F ⋆ Eq mR) m) (h : Env.ProofsUpstreamBase.UpNatAt mR p n) :
    Env.ProofsUpstreamBase.UpNatAt m p n := by
  unfold Env.ProofsUpstreamBase.UpNatAt at h ⊢
  by_cases hs : n ≤ lkMaxSmallNat
  · rw [ite_eq_left hs] at h ⊢; exact h
  · rw [ite_eq_right hs] at h ⊢
    rcases h with ⟨h1, h2, ls, d, h3, h4, h5, h6, ⟨R1, h7⟩, ⟨R2, h8⟩, h9⟩
    exact ⟨h1, h2, ls, d, h3, h4, h5, h6, ⟨R1 ⋆ F, sep_eq_lift h7 hF⟩,
      ⟨R2 ⋆ F, sep_eq_lift h8 hF⟩, fun i hi =>
        let ⟨Ri, hRi⟩ := h9 i hi; ⟨Ri ⋆ F, sep_eq_lift hRi hF⟩⟩

private theorem upNameAt_lift_m {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    ∀ {p : BitVec 64} {nm : LkName},
      Env.ProofsUpstreamBase.UpNameAt mR p nm → Env.ProofsUpstreamBase.UpNameAt m p nm
  | _, .anonymous, h => h
  | _, .str _ _, ⟨h1, h2, ⟨hdr, ht, R0, h0⟩, pp, sp, ⟨R1, hR1⟩, ⟨R2, hR2⟩, ⟨R3, hR3⟩, hp, hs⟩ =>
    ⟨h1, h2, ⟨hdr, ht, R0 ⋆ F, sep_eq_lift h0 hF⟩, pp, sp, ⟨R1 ⋆ F, sep_eq_lift hR1 hF⟩,
      ⟨R2 ⋆ F, sep_eq_lift hR2 hF⟩, ⟨R3 ⋆ F, sep_eq_lift hR3 hF⟩,
      upNameAt_lift_m hF hp, let ⟨hl, Rs, hRs⟩ := hs; ⟨hl, Rs ⋆ F, sep_eq_lift hRs hF⟩⟩
  | _, .num _ _, ⟨h1, h2, ⟨hdr, ht, R0, h0⟩, pp, np, ⟨R1, hR1⟩, ⟨R2, hR2⟩, ⟨R3, hR3⟩, hp, hn⟩ =>
    ⟨h1, h2, ⟨hdr, ht, R0 ⋆ F, sep_eq_lift h0 hF⟩, pp, np, ⟨R1 ⋆ F, sep_eq_lift hR1 hF⟩,
      ⟨R2 ⋆ F, sep_eq_lift hR2 hF⟩, ⟨R3 ⋆ F, sep_eq_lift hR3 hF⟩,
      upNameAt_lift_m hF hp, upNatAt_lift_m hF hn⟩

private theorem upLevelAt_lift_m {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    ∀ {p : BitVec 64} {u : LkLevel}, UpLevelAt mR p u → UpLevelAt m p u
  | _, .zero, h => h
  | _, .succ _, ⟨hdr, up, R, h1, h2, h3, hm, hu⟩ =>
    ⟨hdr, up, R ⋆ F, h1, h2, h3, by have t := sep_eq_lift hm hF; framecalc using t,
      upLevelAt_lift_m hF hu⟩
  | _, .max _ _, ⟨hdr, up, vp, R, h1, h2, h3, hm⟩ =>
    ⟨hdr, up, vp, R ⋆ F, h1, h2, h3, by have t := sep_eq_lift hm hF; framecalc using t⟩
  | _, .imax _ _, ⟨hdr, up, vp, R, h1, h2, h3, hm⟩ =>
    ⟨hdr, up, vp, R ⋆ F, h1, h2, h3, by have t := sep_eq_lift hm hF; framecalc using t⟩
  | _, .param _, ⟨hdr, np, R, h1, h2, h3, hm, hn⟩ =>
    ⟨hdr, np, R ⋆ F, h1, h2, h3, by have t := sep_eq_lift hm hF; framecalc using t,
      upNameAt_lift_m hF hn⟩
  | _, .mvar _, ⟨hdr, np, R, h1, h2, h3, hm, hn⟩ =>
    ⟨hdr, np, R ⋆ F, h1, h2, h3, by have t := sep_eq_lift hm hF; framecalc using t,
      upNameAt_lift_m hF hn⟩

private theorem upLevelListAt_lift_m {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    ∀ {p : BitVec 64} {us : List LkLevel}, UpLevelListAt mR p us → UpLevelListAt m p us
  | _, [], h => h
  | _, _ :: _, ⟨hdr, hp, tp, R, hns, hm, hu, htl⟩ =>
    ⟨hdr, hp, tp, R ⋆ F, hns, by have t := sep_eq_lift hm hF; framecalc using t,
      upLevelAt_lift_m hF hu, upLevelListAt_lift_m hF htl⟩

private theorem eqSafe_wpNatBeqRo {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m : Mem 64} {pool pa pb : BitVec 64} {na nb : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec) (hF : (F ⋆ Eq mR) m)
    (ha : Env.ProofsUpstreamBase.UpNatAt mR pa na) (hb : Env.ProofsUpstreamBase.UpNatAt mR pb nb)
    (hk : wp Γ Q X (k (if na = nb then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_nat_beq"
      (Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  apply wp_call_of_spec; apply hNatBeq
  dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNatBeqRoSpec]
  by_cases hab : pa = pb
  · rw [ite_eq_left hab]; subst hab
    have hEq : na = nb := Env.ProofsUpstreamBase.upNatAt_det ha hb
    rwa [ite_eq_left hEq] at hk
  · rw [ite_eq_right hab]; exact ⟨na, nb, upNatAt_lift_m hF ha, upNatAt_lift_m hF hb, hk⟩

private theorem eqSafe_wpNEqRo {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m : Mem 64} {pool pa pb : BitVec 64} {na nb : LkName}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) (hF : (F ⋆ Eq mR) m)
    (ha : Env.ProofsUpstreamBase.UpNameAt mR pa na) (hb : Env.ProofsUpstreamBase.UpNameAt mR pb nb)
    (hk : wp Γ Q X (k (if na = nb then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
      (Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  apply wp_call_of_spec; apply hNEq
  dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
  exact ⟨na, nb, upNameAt_lift_m hF ha, upNameAt_lift_m hF hb, hk⟩

private theorem eqSafe_wpLevelEqRo {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m : Mem 64} {rt pool pa pb : BitVec 64} {ua ub : LkLevel}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hLevEq : Γ.Has "lk_level_eq" lkLevelEqRoSpec) (hF : (F ⋆ Eq mR) m)
    (hnm : LkLevelNoMax ua ∨ LkLevelNoMax ub) (ha : UpLevelAt mR pa ua) (hb : UpLevelAt mR pb ub)
    (hk : ∀ r, (r = 0#32 ∨ r = 1#32) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_level_eq"
      (Arg.var rt, Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  apply wp_call_of_spec; apply hLevEq; dsimp only [vals, Arg.val, lkLevelEqRoSpec]
  exact ⟨ua, ub, hnm, upLevelAt_lift_m hF ha, upLevelAt_lift_m hF hb, hk⟩

private theorem eqSafe_wpLevelListEqRo {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m : Mem 64} {rt pool pa pb : BitVec 64} {ua ub : List LkLevel}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqRoSpec) (hF : (F ⋆ Eq mR) m)
    (hnm : (∀ u ∈ ua, LkLevelNoMax u) ∨ (∀ v ∈ ub, LkLevelNoMax v))
    (ha : UpLevelListAt mR pa ua) (hb : UpLevelListAt mR pb ub)
    (hk : ∀ r, (r = 0#32 ∨ r = 1#32) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_level_list_eq"
      (Arg.var rt, Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  apply wp_call_of_spec; apply hLLEq; dsimp only [vals, Arg.val, lkLevelListEqRoSpec]
  exact ⟨ua, ub, hnm, upLevelListAt_lift_m hF ha, upLevelListAt_lift_m hF hb, hk⟩

private theorem bv64_add1_eqv {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem eqSafe_quotTag_cases {ea eb : LkExpr}
    (ht : lkExprTag ea = lkExprTag eb) (hsh : LkExprQuotShape ea ∨ LkExprQuotShape eb) :
    lkExprTag eb = 0#32 ∨ lkExprTag eb = 3#32 ∨ lkExprTag eb = 4#32 ∨
    lkExprTag eb = 5#32 ∨ lkExprTag eb = 7#32 := by
  rcases hsh with h | h
  · rw [← ht]; cases ea <;> simp [LkExprQuotShape, LkExprQuotShapeP, lkExprTag] at h ⊢
  · cases eb <;> simp [LkExprQuotShape, LkExprQuotShapeP, lkExprTag] at h ⊢

/-! ## 3. Safe Loop State & Modular Loop Step Proofs (`lk_expr_eq_core` at `compare_bi = 0`) -/

private abbrev EqSafeStackOk (H : LkHeapMap) (st : List LkEqItem) : Prop :=
  ∀ item ∈ st, match item with
    | .pair pa pb ea eb =>
      LiveExprIn H pa ea ∧ LiveExprIn H pb eb ∧ (LkExprQuotShape ea ∨ LkExprQuotShape eb)
    | .mark _ _ _ _ => True

private structure EqSafeActive (rt psRaw : BitVec 64) (H : LkHeapMap)
    (regs0 : List RegionEntry) (live0 : AllocMap) (psCap : Nat) (mR : Mem 64)
    (cap stk top ca cb : BitVec 64) (curA curB : LkExpr) (st : List LkEqItem)
    (regs : List RegionEntry) (stkCap : Nat) (pb : EqPsetBuf psRaw psCap)
    (tail : List UInt8) (m : Mem 64) : Prop where
  wf : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail
  liveA : LiveExprIn H ca curA
  liveB : LiveExprIn H cb curB
  shape : LkExprQuotShape curA ∨ LkExprQuotShape curB
  stOk : EqSafeStackOk H st
  mem : eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords st) ++ tail) mR m

private abbrev EqSafeBrkInv (regs0 : List RegionEntry) (live0 : AllocMap) (psRaw : BitVec 64)
    (psCap : Nat) (stk : BitVec 64) (res : BitVec 32) (regs : List RegionEntry) (stkCap : Nat)
    (pb : EqPsetBuf psRaw psCap) (bs : List UInt8) : Prop :=
  ∃ target : Bool, EqBrkInv regs0 live0 psRaw psCap target stk res regs stkCap pb bs

private theorem eqSafe_quotTag_ne {t : BitVec 32}
    (h : t = 0#32 ∨ t = 3#32 ∨ t = 4#32 ∨ t = 5#32 ∨ t = 7#32) :
    t ≠ 1#32 ∧ t ≠ 2#32 ∧ t ≠ 9#32 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem eqStkWf_toSafeBrk {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb : EqPsetBuf psRaw psCap}
    {st : List LkEqItem} {tail : List UInt8}
    (hwf : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    {res : BitVec 32} (hres : res = 0#32 ∨ res = 1#32 ∨ res = 2#32) :
    EqSafeBrkInv regs0 live0 psRaw psCap stk res regs stkCap pb
      (bytes64 (lkTriWords st) ++ tail) := by
  rcases hres with rfl | rfl | rfl
  · exact ⟨false, hwf.toBrk (Or.inl rfl)⟩
  · exact ⟨true, hwf.toBrk (Or.inl rfl)⟩
  · exact ⟨false, hwf.toBrk (Or.inr rfl)⟩

private theorem sameGeom_refl (rs : List RegionEntry) : SameRegionsGeom rs rs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem sameGeom_trans {r1 r2 r3 : List RegionEntry}
    (h1 : SameRegionsGeom r1 r2) (h2 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 :=
  ⟨h2.1.trans h1.1, fun i hi hi3 =>
    let hi2 : i < r2.length := h1.1.symm ▸ hi
    let ⟨a1, b1, c1⟩ := h1.2 i hi hi2
    let ⟨a2, b2, c2⟩ := h2.2 i hi2 hi3
    ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩⟩

private abbrev EqSafeLoopSt (psRaw : BitVec 64) (psCap : Nat) :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
  LkExpr × LkExpr × List LkEqItem × List RegionEntry × Nat × EqPsetBuf psRaw psCap × List UInt8

private def eqSafeLoopMeas {psRaw : BitVec 64} {psCap : Nat} (s : EqSafeLoopSt psRaw psCap) : Nat :=
  if s.2.2.2.2.2.2.1 ≠ 0#32 then 0
  else lkExprSize s.2.2.2.2.2.2.2.1 + lkExprSize s.2.2.2.2.2.2.2.2.1 +
    lkEqStackWeight s.2.2.2.2.2.2.2.2.2.1 + 1

private def EqSafeLoopInv (rt psRaw : BitVec 64) (H : LkHeapMap) (regs0 : List RegionEntry)
    (live0 : AllocMap) (psCap : Nat) (mR : Mem 64) (s : EqSafeLoopSt psRaw psCap)
    (m : Mem 64) : Prop :=
  let (cap, stk, top, ca, cb, res, done, curA, curB, st, regs, stkCap, pb, tl) := s
  if done = 0#32 then
    EqSafeActive rt psRaw H regs0 live0 psCap mR cap stk top ca cb curA curB st regs stkCap pb tl m
  else
    EqSafeBrkInv regs0 live0 psRaw psCap stk res regs stkCap pb tl ∧
    eqStkMem rt psRaw stk regs live0 psCap stkCap pb tl mR m

private abbrev eqSafeP7 {α : Type _} (s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 64 × BitVec 32 × BitVec 32 × α) : Tup Val [i64, i64, i64, i64, i64, i32, i32] :=
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ())

private theorem eqSafe_wp_dead0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Unit → Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (he : ∀ J : Cont [], wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ _ => False)
    (fun _ _ _ h => False.elim h) fun J _ => he J

local macro "eqs_cmp" : tactic =>
  `(tactic| rw [wp] <;> dsimp only [Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [vals, Arg.val])

local macro "eqs_ld3" : tactic =>
  `(tactic| rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [vals, Arg.val])

private theorem eqSafeStackOk_append {H : LkHeapMap} {s1 s2 : List LkEqItem}
    (h1 : EqSafeStackOk H s1) (h2 : EqSafeStackOk H s2) : EqSafeStackOk H (s1 ++ s2) :=
  fun x hx => by rcases List.mem_append.mp hx with h | h; exact h1 x h; exact h2 x h

private theorem eqSafe_popLoop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt psRaw cap stk top0 ca cb : BitVec 64} {res done : BitVec 32} {H : LkHeapMap}
    {regs0 regsInit : List RegionEntry} {live0 : AllocMap} {psCap stkCap wBound : Nat}
    {pbInit : EqPsetBuf psRaw psCap} {stInit : List LkEqItem} {tailInit : List UInt8}
    {curA0 curB0 : LkExpr} {mR m0 : Mem 64}
    {L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hd0 : done = 0#32)
    (hwf0 : EqStkWf regs0 regsInit live0 psRaw cap stk top0 psCap stkCap pbInit stInit tailInit)
    (hstOk0 : EqSafeStackOk H stInit) (hwLt : lkEqStackWeight stInit + 1 < wBound)
    (hm0 : eqStkMem rt psRaw stk regsInit live0 psCap stkCap pbInit
      (bytes64 (lkTriWords stInit) ++ tailInit) mR m0)
    (hL : ∀ s m', eqSafeLoopMeas s < wBound →
      EqSafeLoopInv rt psRaw H regs0 live0 psCap mR s m' → L (eqSafeP7 s) m') :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i32, i32]])
      (fun _ => .cons (fun p => .jump L (Arg.var cap, Arg.var stk, Arg.var p.fst,
        Arg.var p.snd.fst, Arg.var p.snd.snd.fst, Arg.var p.snd.snd.snd.fst,
        Arg.var p.snd.snd.snd.snd.fst, ())) .nil)
      fun Jout => .group (sig := [[i64]])
        (fun Jlp => .cons (fun p => eq2Cmp32 .ne (Arg.imm 1) (Arg.imm 0) fun p1 =>
          .jnz (Arg.var p1.fst)
            (eq2Cmp64 .eq (Arg.var p.fst) (Arg.imm 0) fun p2 =>
             .jnz (Arg.var p2.fst)
               (.jump Jout.fst (Arg.var p.fst, Arg.var ca, Arg.var cb, Arg.imm 1, Arg.imm 1, ()))
               (eq2Op2 (.sub i64) (Arg.var p.fst) (Arg.imm 1) fun p3 =>
                eq2Op2 (.mul i64) (Arg.var p3.fst) (Arg.imm 3) fun p4 =>
                eq2Op2 (.mul i64) (Arg.var p4.fst) (Arg.imm 8) fun p5 =>
                eq2Op2 (.add i64) (Arg.var stk) (Arg.var p5.fst) fun p6 =>
                .load (t := i64) (Arg.var p6.fst) fun ld0 =>
                eq2Op2 (.add i64) (Arg.var p4.fst) (Arg.imm 1) fun p7 =>
                eq2Op2 (.mul i64) (Arg.var p7.fst) (Arg.imm 8) fun p8 =>
                eq2Op2 (.add i64) (Arg.var stk) (Arg.var p8.fst) fun p9 =>
                .load (t := i64) (Arg.var p9.fst) fun ld1 =>
                eq2Op2 (.add i64) (Arg.var p4.fst) (Arg.imm 2) fun p10 =>
                eq2Op2 (.mul i64) (Arg.var p10.fst) (Arg.imm 8) fun p11 =>
                eq2Op2 (.add i64) (Arg.var stk) (Arg.var p11.fst) fun p12 =>
                .load (t := i64) (Arg.var p12.fst) fun ld2 =>
                eq2Cmp64 .eq (Arg.var ld2) (Arg.imm 1) fun p13 =>
                .jnz (Arg.var p13.fst)
                  (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_pset_insert"
                     (Arg.var rt, Arg.var psRaw, Arg.var ld0, Arg.var ld1, ()) fun pr =>
                   eq2Cmp32 .eq (Arg.var pr.fst) (Arg.imm 2) fun pc =>
                   .jnz (Arg.var pc.fst)
                     (.jump Jout.fst (Arg.var p3.fst, Arg.var ca, Arg.var cb, Arg.imm 2, Arg.imm 1,
                       ()))
                     (.jump Jlp.fst (Arg.var p3.fst, ())))
                  (.jump Jout.fst (Arg.var p3.fst, Arg.var ld0, Arg.var ld1, Arg.var res,
                    Arg.var done, ()))))
            (.jump Jout.fst (Arg.var p.fst, Arg.var ca, Arg.var cb, Arg.var res, Arg.var done,
              ()))) .nil)
        fun Jlp => .jump Jlp.fst (Arg.var top0, ())) m0 := by
  refine wp_join_state (ts := [i64, i64, i64, i32, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      LkExpr × LkExpr × List LkEqItem × List RegionEntry × EqPsetBuf psRaw psCap × List UInt8)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
    (fun s m' =>
      let (t, na, nb, r, dn, ea, eb, st, regs, pb, tl) := s
      let stL : EqSafeLoopSt psRaw psCap :=
        (cap, stk, t, na, nb, r, dn, ea, eb, st, regs, stkCap, pb, tl)
      eqSafeLoopMeas stL < wBound ∧ EqSafeLoopInv rt psRaw H regs0 live0 psCap mR stL m')
    ?_ fun Jout hJout => ?_
  · rintro _ ⟨t, na, nb, r, dn, ea, eb, st, regs, pb, tl⟩ m' ⟨hmLt, hinv⟩
    exact hL (cap, stk, t, na, nb, r, dn, ea, eb, st, regs, stkCap, pb, tl) m' hmLt hinv
  · let PopS := BitVec 64 × List LkEqItem × List RegionEntry × EqPsetBuf psRaw psCap × List UInt8
    refine wp_while_record_mem (ts := [i64]) (α := PopS)
      (fun s => (s.1, ())) (fun s => s.2.1.length)
      (fun s m' =>
        let (t, st, regs, pb, tl) := s
        EqStkWf regs0 regs live0 psRaw cap stk t psCap stkCap pb st tl ∧
        EqSafeStackOk H st ∧ lkEqStackWeight st + 1 < wBound ∧
        eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords st) ++ tl) mR m')
      (fun _ hJ => hJ (top0, stInit, regsInit, pbInit, tailInit) m0
        ⟨hwf0, hstOk0, hwLt, hm0⟩) ?_
    rintro _ ⟨t, st, regs, pb, tl⟩ m1 ⟨hwf, hstOk, hwl, hm1⟩ ih
    simp only [Blocks.get]; eqs_cmp; refine eq2_cmp_t (by decide) ?_; eqs_cmp
    by_cases ht0 : t = 0#64
    · subst ht0; refine eq2_cmp_t rfl ?_
      refine hJout (0#64, ca, cb, 1#32, 1#32, curA0, curB0, st, regs, pb,
        bytes64 (lkTriWords st) ++ tl) m1 ⟨by simp [eqSafeLoopMeas]; omega, ?_⟩
      dsimp only [EqSafeLoopInv]; rw [ite_eq_right (by decide)]
      exact ⟨eqStkWf_toSafeBrk hwf (Or.inr (Or.inl rfl)), hm1⟩
    · refine eq2_cmp_f (beq_false_of_ne ht0) ?_
      have htopLt : t.toNat < 2 ^ 59 := by have := hwf.topLe; have := hwf.capLe; omega
      let G := MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ Eq mR
      obtain ⟨stI, xLast, hstEq, htSub, ha0, ha1, ha2, htot', hc0, hc1, hc2, hpopMem⟩ :=
        lkTriBufPopPrep (G := G) (m := m1) ht0 hwf.stLen htopLt hwf.totLen hwf.stkFit
          (by unfold eqStkMem at hm1; dsimp only [G]; framecalc using hm1)
      let tl' := Int.toBytes 8 xLast.w0.toInt ++ Int.toBytes 8 xLast.w1.toInt ++
        Int.toBytes 8 xLast.w2.toInt ++ tl
      have hwfI : EqStkWf regs0 regs live0 psRaw cap stk (t - 1#64) psCap stkCap pb stI tl' :=
        ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.pbWf, by
          have h1 : (t - 1#64).toNat = stI.length := htSub
          exact h1.symm,
         by have h1 : (t - 1#64).toNat = stI.length := htSub
            have h2 := hwf.stLen; rw [hstEq, List.length_append] at h2; simp at h2
            have := hwf.topLe; omega,
         hwf.capPos, hwf.capLe, hwf.stkCapLe, htot', hwf.stkFit⟩
      have hstIOk : EqSafeStackOk H stI := fun x hx =>
        hstOk x (hstEq ▸ List.mem_append_left _ hx)
      have hm1I : eqStkMem rt psRaw stk regs live0 psCap stkCap pb
          (bytes64 (lkTriWords stI) ++ tl') mR m1 := by
        unfold eqStkMem; dsimp only [G] at hpopMem; framecalc using hpopMem
      have hlenDrop : stI.length < st.length := by rw [hstEq, List.length_append]; simp
      have hwtSplit : lkEqStackWeight st = lkEqStackWeight stI + lkEqItemWeight xLast := by
        rw [hstEq, lkEqStackWeight_append]; simp [lkEqStackWeight]
      rw [wp]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val]
      eqs_ld3; rw [ha0]; refine load_cell64_step _ hc0 rfl ?_
      eqs_ld3; rw [ha1]; refine load_cell64_step _ hc1 rfl ?_
      eqs_ld3; rw [ha2]; refine load_cell64_step _ hc2 rfl ?_
      eqs_cmp
      cases xLast with
      | mark pa pb' ea eb =>
        dsimp only [LkEqItem.w0, LkEqItem.w1, LkEqItem.w2, lkEqItemWeight] at hwtSplit ⊢
        refine eq2_cmp_t rfl ?_
        apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
        refine eqPset_insert_step (R := bytes stk (bytes64 (lkTriWords stI) ++ tl') ⋆ Eq mR)
          hwfI.pbWf (by unfold eqStkMem at hm1I; framecalc using hm1I)
          fun r regs' pb' m2 hgeom' hpbWf' hm2' hr => ?_
        have hwf2 := hwfI.withPset hgeom' hpbWf'
        have hm2e : eqStkMem rt psRaw stk regs' live0 psCap stkCap pb'
            (bytes64 (lkTriWords stI) ++ tl') mR m2 := by unfold eqStkMem; framecalc using hm2'
        eqs_cmp
        rcases hr with rfl | ⟨rfl, _, _⟩ | ⟨rfl, _⟩
        · refine eq2_cmp_t rfl ?_
          refine hJout (t - 1#64, ca, cb, 2#32, 1#32, curA0, curB0, stI, regs', pb',
            bytes64 (lkTriWords stI) ++ tl') m2 ⟨by simp [eqSafeLoopMeas]; omega, ?_⟩
          dsimp only [EqSafeLoopInv]; rw [ite_eq_right (by decide)]
          exact ⟨eqStkWf_toSafeBrk hwf2 (Or.inr (Or.inr rfl)), hm2e⟩
        · refine eq2_cmp_f (by decide) ?_
          exact ih (t - 1#64, stI, regs', pb', tl') m2 hlenDrop
            ⟨hwf2, hstIOk, by omega, hm2e⟩
        · refine eq2_cmp_f (by decide) ?_
          exact ih (t - 1#64, stI, regs', pb', tl') m2 hlenDrop
            ⟨hwf2, hstIOk, by omega, hm2e⟩
      | pair pa pb' ea eb =>
        dsimp only [LkEqItem.w0, LkEqItem.w1, LkEqItem.w2, lkEqItemWeight] at hwtSplit ⊢
        refine eq2_cmp_f (show (0#64 == 1#64) = false from rfl) ?_
        obtain ⟨hEa, hEb, hSh⟩ := hstOk (.pair pa pb' ea eb) (hstEq ▸ List.mem_append_right _
          List.mem_cons_self)
        refine hJout (t - 1#64, pa, pb', res, done, ea, eb, stI, regs, pb, tl') m1 ⟨?_, ?_⟩
        · simp only [eqSafeLoopMeas, hd0, ne_eq, not_true_eq_false, ↓reduceIte]; omega
        · dsimp only [EqSafeLoopInv]; rw [ite_eq_left hd0]
          exact ⟨hwfI, hEa, hEb, hSh, hstIOk, hm1I⟩

/-! ## 4. Main `lk_expr_eq_core` & `lk_expr_eqv` Total-Safety WPs -/

private theorem eqSafe_const_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqRoSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {res done memo : BitVec 32}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {na nb : LkName} {usa usb : List LkLevel} {mR m : Mem 64}
    {B Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H) (hmpzWf : LkDecodeMpzWf H)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR)
    (hAct : EqSafeActive rt psRaw H regs0 live0 psCap mR cap stk top ca cb
      (.const na usa) (.const nb usb) st regs stkCap pb tail m)
    (hB : ∀ r regs' pb' m',
      EqSafeBrkInv regs0 live0 psRaw psCap stk r regs' stkCap pb'
        (bytes64 (lkTriWords st) ++ tail) →
      eqStkMem rt psRaw stk regs' live0 psCap stkCap pb' (bytes64 (lkTriWords st) ++ tail) mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hPop : ∀ regs' pb' m',
      EqSafeActive rt psRaw H regs0 live0 psCap mR cap stk top ca cb
        (.const na usa) (.const nb usb) st regs' stkCap pb' tail m' →
      Jpop (cap, stk, top, ca, cb, res, done, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var ca, Arg.imm 0, ()) fun p1 =>
       .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var cb, Arg.imm 0, ()) fun p2 =>
       .call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
         (Arg.var pool, Arg.var p1.fst, Arg.var p2.fst, ()) fun p3 =>
       eq2Cmp32 .eq (Arg.var p3.fst) (Arg.imm 0) fun p4 =>
       .jnz (Arg.var p4.fst)
         (.jump B (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb,
           Arg.imm 0, Arg.imm 1, ()))
         (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var ca, Arg.imm 1, ()) fun p5 =>
          .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var cb, Arg.imm 1, ()) fun p6 =>
          .call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_level_list_eq"
            (Arg.var rt, Arg.var pool, Arg.var p5.fst, Arg.var p6.fst, ()) fun p7 =>
          eq2Cmp32 .ne (Arg.var p7.fst) (Arg.imm 1) fun p8 =>
          .jnz (Arg.var p8.fst)
            (.jump B (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb,
              Arg.var p7.fst, Arg.imm 1, ()))
            (.group (sig := [[i32, i32]])
              (fun _ => .cons (fun pm => .jump Jpop (Arg.var cap, Arg.var stk, Arg.var top,
                Arg.var ca, Arg.var cb, Arg.var pm.fst, Arg.var pm.snd.fst, ())) .nil)
              fun Jm => eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun p9 =>
                .jnz (Arg.var p9.fst)
                  (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_pset_insert"
                     (Arg.var rt, Arg.var psRaw, Arg.var ca, Arg.var cb, ()) fun p10 =>
                   eq2Cmp32 .eq (Arg.var p10.fst) (Arg.imm 2) fun p11 =>
                   .jnz (Arg.var p11.fst)
                     (.jump B (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb,
                       Arg.imm 2, Arg.imm 1, ()))
                     (.jump Jm.fst (Arg.var res, Arg.var done, ())))
                  (.jump Jm.fst (Arg.var res, Arg.var done, ()))))) m := by
  rcases hAct.liveA with ⟨npa, upa, hcA, hna, husa, _⟩
  rcases hAct.liveB with ⟨npb, upb, hcB, hnb, husb, _⟩
  obtain ⟨RA0, hCA0⟩ := liveExpr_field_in hdom hmR hcA 0 (by simp)
  obtain ⟨RB0, hCB0⟩ := liveExpr_field_in hdom hmR hcB 0 (by simp)
  obtain ⟨RA1, hCA1⟩ := liveExpr_field_in hdom hmR hcA 1 (by simp)
  obtain ⟨RB1, hCB1⟩ := liveExpr_field_in hdom hmR hcB 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hCA0 hCB0 hCA1 hCB1
  refine eq2_wpGet hGet (by bv_omega) hCA0 (eqStkMem_R hAct.mem) ?_
  refine eq2_wpGet hGet (by bv_omega) hCB0 (eqStkMem_R hAct.mem) ?_
  have hnmA := eqSafe_liveName_up hdom hwfH hmpzWf hmR hna
  have hnmB := eqSafe_liveName_up hdom hwfH hmpzWf hmR hnb
  refine eqSafe_wpNEqRo hNEq (eqStkMem_R hAct.mem) hnmA hnmB ?_
  eqs_cmp
  by_cases hne : na = nb
  · subst hne; simp only [↓reduceIte]
    refine eq2_cmp_f (by decide) ?_
    refine eq2_wpGet hGet (by bv_omega) hCA1 (eqStkMem_R hAct.mem) ?_
    refine eq2_wpGet hGet (by bv_omega) hCB1 (eqStkMem_R hAct.mem) ?_
    have hlA := eqSafe_liveLevelList_up hdom hwfH hmpzWf hmR husa
    have hlB := eqSafe_liveLevelList_up hdom hwfH hmpzWf hmR husb
    refine eqSafe_wpLevelListEqRo hLLEq (eqStkMem_R hAct.mem) hAct.shape hlA hlB fun r hr => ?_
    eqs_cmp
    by_cases hr1 : r = 1#32
    · subst hr1; refine eq2_cmp_f (by decide) ?_
      refine wp_join_state (ts := [i32, i32]) (α := List RegionEntry × EqPsetBuf psRaw psCap)
        (fun _ => (res, done, ()))
        (fun s m' =>
          EqSafeActive rt psRaw H regs0 live0 psCap mR cap stk top ca cb
            (.const na usa) (.const na usb) st s.1 stkCap s.2 tail m')
        (fun _ s m' hA => hPop s.1 s.2 m' hA) fun Jm hJm => ?_
      eqs_cmp
      by_cases hm0 : memo = 0#32
      · subst hm0
        exact eq2_cmp_f (by decide) (hJm (regs, pb) m ⟨hAct.wf, hAct.liveA, hAct.liveB, hAct.shape,
          hAct.stOk, hAct.mem⟩)
      · refine eq2_cmp_t (bne_iff_ne.mpr hm0) ?_
        apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
        refine eqPset_insert_step (R := bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ Eq mR)
          hAct.wf.pbWf (by have hm := hAct.mem; unfold eqStkMem at hm; framecalc using hm)
          fun rI regs2 pb2 m2 hgeom2 hpbWf2 hm2 hri => ?_
        have hwf2 := hAct.wf.withPset hgeom2 hpbWf2
        have hm2e : eqStkMem rt psRaw stk regs2 live0 psCap stkCap pb2
            (bytes64 (lkTriWords st) ++ tail) mR m2 := by unfold eqStkMem; framecalc using hm2
        eqs_cmp
        rcases hri with rfl | ⟨rfl, _, _⟩ | ⟨rfl, _⟩
        · exact eq2_cmp_t rfl
            (hB 2#32 regs2 pb2 m2 (eqStkWf_toSafeBrk hwf2 (Or.inr (Or.inr rfl))) hm2e)
        · exact eq2_cmp_f (by decide) (hJm (regs2, pb2) m2 ⟨hwf2, hAct.liveA, hAct.liveB,
            hAct.shape, hAct.stOk, hm2e⟩)
        · exact eq2_cmp_f (by decide) (hJm (regs2, pb2) m2 ⟨hwf2, hAct.liveA, hAct.liveB,
            hAct.shape, hAct.stOk, hm2e⟩)
    · refine eq2_cmp_t (bne_iff_ne.mpr hr1) ?_
      have hr02 : r = 0#32 ∨ r = 1#32 ∨ r = 2#32 := by rcases hr with rfl | rfl <;> simp
      exact hB r regs pb m (eqStkWf_toSafeBrk hAct.wf hr02) hAct.mem
  · simp only [hne, ↓reduceIte]
    refine eq2_cmp_t rfl ?_
    exact hB 0#32 regs pb m (eqStkWf_toSafeBrk hAct.wf (Or.inl rfl)) hAct.mem

private abbrev eqSafeJ7 (J : Cont [i64, i64, i64, i64, i64, i32, i32])
    (cap stk top ca cb : BitVec 64) (r dn : Arg Val i32) : Expr Val Cont [i32] :=
  .jump J (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb, r, dn, ())

private theorem eqSafe_appSpine_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    {rt psRaw cap0 stk0 top0 ca0 cb0 : BitVec 64} {res0 done0 memo0 : BitVec 32}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {regs0 regsInit : List RegionEntry} {live0 : AllocMap} {psCap stkCap0 : Nat}
    {pb : EqPsetBuf psRaw psCap} {st0 : List LkEqItem} {tail0 : List UInt8}
    {fa0 aa0 fb0 ab0 : LkExpr} {mR m0 : Mem 64}
    {B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) (hd0 : done0 = 0#32)
    (hAct0 : EqSafeActive rt psRaw H regs0 live0 psCap mR cap0 stk0 top0 ca0 cb0
      (.app fa0 aa0) (.app fb0 ab0) st0 regsInit stkCap0 pb tail0 m0)
    (hB : ∀ cap stk top ca cb r regs stkCap bs m',
      EqSafeBrkInv regs0 live0 psRaw psCap stk r regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap stk top ca cb curA curB st regs stkCap tail m',
      lkExprSize curA + lkExprSize curB + lkEqStackWeight st <
        lkExprSize (.app fa0 aa0) + lkExprSize (.app fb0 ab0) + lkEqStackWeight st0 →
      EqSafeActive rt psRaw H regs0 live0 psCap mR cap stk top ca cb curA curB st regs stkCap
        pb tail m' → L (cap, stk, top, ca, cb, res0, done0, ()) m')
    (hPop : ∀ cap stk top ca cb curA curB st regs stkCap tail m',
      lkEqStackWeight st + 1 <
        lkExprSize (.app fa0 aa0) + lkExprSize (.app fb0 ab0) + lkEqStackWeight st0 + 1 →
      EqSafeActive rt psRaw H regs0 live0 psCap mR cap stk top ca cb curA curB st regs stkCap
        pb tail m' → Jpop (cap, stk, top, ca, cb, res0, done0, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64, i64, i64, i64, i64, i32, i32, i32, i32]])
        (fun _ => .cons (fun p =>
          let jTo J := eqSafeJ7 J p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst
            p.snd.snd.snd.snd.fst (Arg.var p.snd.snd.snd.snd.snd.fst)
            (Arg.var p.snd.snd.snd.snd.snd.snd.fst)
          eq2Cmp32 .ne (Arg.var p.snd.snd.snd.snd.snd.snd.fst) (Arg.imm 0) fun p39 =>
          .jnz (Arg.var p39.fst) (jTo B)
            (eq2Cmp32 .eq (Arg.var p.snd.snd.snd.snd.snd.snd.snd.fst) (Arg.imm 2) fun p40 =>
             .jnz (Arg.var p40.fst) (jTo L) (jTo Jpop))) .nil)
        fun Jout => .group (sig := [[i64, i64, i64, i64, i64, i32, i32]])
          (fun Jsp => .cons (fun p39 =>
            let cap := p39.fst; let stk := p39.snd.fst; let top := p39.snd.snd.fst
            let ca := p39.snd.snd.snd.fst; let cb := p39.snd.snd.snd.snd.fst
            let sd := p39.snd.snd.snd.snd.snd.fst; let cm := p39.snd.snd.snd.snd.snd.snd.fst
            eq2Cmp32 .eq (Arg.var sd) (Arg.imm 0) fun p40 =>
            .jnz (Arg.var p40.fst)
              (.group (sig := [[i64, i64, i32, i32]])
                (fun _ => .cons (fun pg => .group (sig := [[i64]])
                  (fun _ => .cons (fun p41 =>
                    eq2PushPairGetExpr pg.snd.fst p41.fst ca cb 1 fun p53 =>
                    .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var ca, Arg.imm 0, ())
                      fun p54 =>
                    .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var cb, Arg.imm 0, ())
                      fun p55 =>
                    .group (sig := [[i32, i32, i32, i32]])
                      (fun _ => .cons (fun p56 =>
                        .jump Jsp.fst (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var p53.fst,
                          Arg.var p54.fst, Arg.var p55.fst, Arg.var p56.snd.snd.fst,
                          Arg.var p56.snd.snd.snd.fst, ())) .nil)
                      fun Jnext => eq2Cmp64 .eq (Arg.var p54.fst) (Arg.var p55.fst) fun p56 =>
                        .jnz (Arg.var p56.fst)
                          (.jump Jnext.fst (Arg.var pg.snd.snd.fst, Arg.var pg.snd.snd.snd.fst,
                             Arg.imm 1, Arg.var cm, ()))
                          (.call (as := [i64]) (bs := [i32]) "lk_expr_hash" (Arg.var p54.fst, ())
                             fun p57 =>
                           .call (as := [i64]) (bs := [i32]) "lk_expr_hash" (Arg.var p55.fst, ())
                             fun p58 =>
                           eq2Cmp32 .ne (Arg.var p57.fst) (Arg.var p58.fst) fun p59 =>
                           .jnz (Arg.var p59.fst)
                             (.jump Jout.fst (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var p53.fst,
                                Arg.var p54.fst, Arg.var p55.fst, Arg.imm 0, Arg.imm 1,
                                Arg.var sd, Arg.var cm, ()))
                             (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p54.fst, ())
                                fun p60 =>
                              .call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p55.fst, ())
                                fun p61 =>
                              eq2Cmp32 .ne (Arg.var p60.fst) (Arg.var p61.fst) fun p62 =>
                              .jnz (Arg.var p62.fst)
                                (.jump Jout.fst (Arg.var pg.fst, Arg.var pg.snd.fst,
                                   Arg.var p53.fst, Arg.var p54.fst, Arg.var p55.fst,
                                   Arg.imm 0, Arg.imm 1, Arg.var sd, Arg.var cm, ()))
                                (.group (sig := [[i32, i32]])
                                   (fun _ => .cons (fun p63 =>
                                     .jump Jnext.fst (Arg.var pg.snd.snd.fst,
                                       Arg.var pg.snd.snd.snd.fst, Arg.var p63.fst,
                                       Arg.var p63.snd.fst, ())) .nil)
                                   fun Jtag => eq2Cmp32 .ne (Arg.var p60.fst) (Arg.imm 5) fun p63 =>
                                     .jnz (Arg.var p63.fst)
                                       (.jump Jtag.fst (Arg.imm 2, Arg.var cm, ()))
                                       (.group (sig := [[i32]])
                                         (fun _ => .cons (fun p64 => .group (sig := [[i32]])
                                           (fun _ => .cons (fun p65 =>
                                             .jump Jtag.fst (Arg.var p65.fst, Arg.var p64.fst, ()))
                                             .nil)
                                           fun Jsd => eq2Cmp32 .ne (Arg.var p64.fst) (Arg.imm 0)
                                             fun p65 => .jnz (Arg.var p65.fst)
                                               (.call (as := [i64, i64, i64]) (bs := [i32])
                                                  "lk_pset_contains"
                                                  (Arg.var psRaw, Arg.var p54.fst, Arg.var p55.fst,
                                                    ()) fun p66 =>
                                                eq2Cmp32 .ne (Arg.var p66.fst) (Arg.imm 0)
                                                  fun p67 =>
                                                .jnz (Arg.var p67.fst)
                                                  (.jump Jsd.fst (Arg.imm 1, ()))
                                                  (.jump Jsd.fst (Arg.var sd, ())))
                                               (.jump Jsd.fst (Arg.var sd, ()))) .nil)
                                         fun Jcm =>
                                           .call (as := [i64]) (bs := [i32]) "lk_is_exclusive"
                                             (Arg.var p54.fst, ()) fun p1 =>
                                           eq2Cmp32 .eq (Arg.var p1.fst) (Arg.imm 0) fun p2 =>
                                           .jnz (Arg.var p2.fst)
                                             (.call (as := [i64]) (bs := [i32]) "lk_is_exclusive"
                                                (Arg.var p55.fst, ()) fun p3 =>
                                              eq2Cmp32 .eq (Arg.var p3.fst) (Arg.imm 0) fun p4 =>
                                              .jnz (Arg.var p4.fst) (.jump Jcm.fst (Arg.imm 1, ()))
                                                (.jump Jcm.fst (Arg.imm 0, ())))
                                             (.jump Jcm.fst (Arg.imm 0, ()))))))) .nil)
                  fun Jm => eq2Cmp32 .ne (Arg.var cm) (Arg.imm 0) fun pm =>
                    .jnz (Arg.var pm.fst)
                      (eq2PushMarkExpr pg.snd.fst top ca cb fun p =>
                        .jump Jm.fst (Arg.var p.fst, ()))
                      (.jump Jm.fst (Arg.var top, ()))) .nil)
                fun Jg => eq2ReallocAddExpr rt cap stk top 2
                  (.jump Jout.fst (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb,
                    Arg.imm 2, Arg.imm 1, Arg.var sd, Arg.var cm, ()))
                  (Arg.var res0) (Arg.var done0) Jg.fst)
              (.jump Jout.fst (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb,
                Arg.var res0, Arg.var done0, Arg.var sd, Arg.var cm, ()))) .nil)
          fun Jsp => .jump Jsp.fst (Arg.var cap0, Arg.var stk0, Arg.var top0, Arg.var ca0,
            Arg.var cb0, Arg.imm 0, Arg.var memo0, ())) m0 := by
  let w0 := lkExprSize (.app fa0 aa0) + lkExprSize (.app fb0 ab0) + lkEqStackWeight st0
  let OutS := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
    BitVec 32 × BitVec 32 × LkExpr × LkExpr × List LkEqItem × List RegionEntry × Nat × List UInt8
  refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32, i32, i32]) (α := OutS)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, ()))
    (fun s m' =>
      let (cap, stk, top, ca, cb, r, dn, sd, _cm, curA, curB, st, regs, stkCap, tl) := s
      if dn ≠ 0#32 then
        dn = 1#32 ∧ EqSafeBrkInv regs0 live0 psRaw psCap stk r regs stkCap pb tl ∧
        eqStkMem rt psRaw stk regs live0 psCap stkCap pb tl mR m'
      else
        r = res0 ∧ dn = done0 ∧ lkExprSize curA + lkExprSize curB + lkEqStackWeight st < w0 ∧
        (sd = 2#32 ∨ sd = 1#32) ∧
        EqSafeActive rt psRaw H regs0 live0 psCap mR cap stk top ca cb curA curB st regs stkCap
          pb tl m') ?_ fun Jout hJout => ?_
  · rintro _ ⟨cap, stk, top, ca, cb, r, dn, sd, cm, curA, curB, st, regs, stkCap, tl⟩ m' hO
    simp only [Blocks.get] at hO ⊢; eqs_cmp
    by_cases hdn : dn = 0#32
    · subst hdn; rw [ite_eq_right (fun h => h rfl)] at hO
      rcases hO with ⟨rfl, hdn0, hlt, hsd, hAct⟩; rw [← hdn0] at hL hPop
      refine eq2_cmp_f (by decide) ?_; eqs_cmp
      rcases hsd with rfl | rfl
      · exact eq2_cmp_t rfl (hL cap stk top ca cb curA curB st regs stkCap tl m' hlt hAct)
      · refine eq2_cmp_f (by decide) (hPop cap stk top ca cb curA curB st regs stkCap tl m' ?_ hAct)
        have := lkExprSize_pos curA; have := lkExprSize_pos curB; omega
    · rw [ite_eq_left hdn] at hO; rcases hO with ⟨rfl, hbrk, hm'⟩
      exact eq2_cmp_t (by decide) (hB cap stk top ca cb r regs stkCap tl m' hbrk hm')
  · let SpS := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      LkExpr × LkExpr × List LkEqItem × List RegionEntry × Nat × List UInt8
    refine wp_while_record_mem (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := SpS)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ()))
      (fun s => if s.2.2.2.2.2.1 ≠ 0#32 then 0 else lkExprSize s.2.2.2.2.2.2.2.1 + 1)
      (fun s m' =>
        let (cap, stk, top, ca, cb, sd, _cm, curA, curB, st, regs, stkCap, tl) := s
        (sd = 0#32 →
          lkExprSize curA + lkExprSize curB + lkEqStackWeight st ≤ w0 ∧
          (∃ fa aa fb ab, curA = .app fa aa ∧ curB = .app fb ab)) ∧
        (sd ≠ 0#32 →
          (sd = 2#32 ∨ sd = 1#32) ∧
          lkExprSize curA + lkExprSize curB + lkEqStackWeight st < w0) ∧
        EqSafeActive rt psRaw H regs0 live0 psCap mR cap stk top ca cb curA curB st regs stkCap
          pb tl m')
      (fun _ hJ => hJ (cap0, stk0, top0, ca0, cb0, 0#32, memo0, .app fa0 aa0, .app fb0 ab0, st0,
        regsInit, stkCap0, tail0) m0 ⟨fun _ => ⟨Nat.le_refl _, ⟨fa0, aa0, fb0, ab0, rfl, rfl⟩⟩,
        fun h => absurd rfl h, hAct0⟩) ?_
    rintro _ ⟨cap, stk, top, ca, cb, sd, cm, curA, curB, st, regs, stkCap, tl⟩ m1
      ⟨h0, hne0, hAct⟩ ih
    simp only [Blocks.get]; eqs_cmp
    by_cases hsd : sd = 0#32
    · subst hsd; obtain ⟨hwLe, fa, aa, fb, ab, rfl, rfl⟩ := h0 rfl
      refine eq2_cmp_t rfl ?_
      have hShA : (LkExprQuotShape fa ∧ LkExprQuotShape aa) ∨
          (LkExprQuotShape fb ∧ LkExprQuotShape ab) := by
        rcases hAct.shape with h | h
        · exact Or.inl h
        · exact Or.inr h
      have hShFn : LkExprQuotShape fa ∨ LkExprQuotShape fb :=
        hShA.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hShArg : LkExprQuotShape aa ∨ LkExprQuotShape ab :=
        hShA.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
      rcases hAct.liveA with ⟨fpa, apa, hcA, hfa, haa⟩
      rcases hAct.liveB with ⟨fpb, apb, hcB, hfb, hab⟩
      obtain ⟨RA0, hCA0⟩ := liveExpr_field_in hdom hmR hcA 0 (by simp)
      obtain ⟨RB0, hCB0⟩ := liveExpr_field_in hdom hmR hcB 0 (by simp)
      obtain ⟨RA1, hCA1⟩ := liveExpr_field_in hdom hmR hcA 1 (by simp)
      obtain ⟨RB1, hCB1⟩ := liveExpr_field_in hdom hmR hcB 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hCA0 hCB0 hCA1 hCB1
      refine wp_join_state (ts := [i64, i64, i32, i32])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
        (fun s => (s.1, s.2.1, res0, done0, ()))
        (fun s m2 =>
          let (cap', stk', regs', stkCap', tl') := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' top psCap stkCap' pb st tl' ∧
          top.toNat + 2 ≤ cap'.toNat ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords st) ++ tl') mR m2) ?_ fun Jg hJg => ?_
      · rintro _ ⟨cap', stk', regs', stkCap', tl'⟩ m2 ⟨hwf2, htop2, hm2⟩
        refine wp_join_state (ts := [i64]) (α := BitVec 64 × List LkEqItem × List UInt8)
          (fun s => (s.1, ()))
          (fun s m3 =>
            let (topM, stM, tlM) := s
            EqStkWf regs0 regs' live0 psRaw cap' stk' topM psCap stkCap' pb stM tlM ∧
            topM.toNat + 1 ≤ cap'.toNat ∧
            stM = st ++ (if cm != 0#32 then [.mark ca cb (.app fa aa) (.app fb ab)] else []) ∧
            eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
              (bytes64 (lkTriWords stM) ++ tlM) mR m3) ?_ fun Jm hJm => ?_
        · rintro _ ⟨topM, stM, tlM⟩ m3 ⟨hwfM, htop1, hstM, hm3⟩
          have htopLt : topM.toNat < 2 ^ 59 := by have := hwfM.capLe; omega
          have htail24 : 24 ≤ tlM.length := by
            have := hwfM.totLen; have := hwfM.stLen; have := hwfM.stkCapLe; omega
          refine lkTriBufPushPairGetStep (ea := aa) (eb := ab) hGet (by bv_omega) (by bv_omega)
            hCA1 hCB1 hwfM.stLen htopLt htail24 hwfM.totLen hwfM.stkFit hm3 fun m4 hm4 => ?_
          let stN := stM ++ [.pair apa apb aa ab]
          have htopN : (topM + 1#64).toNat = topM.toNat + 1 := bv64_add1_eqv (by omega)
          have hwfN : EqStkWf regs0 regs' live0 psRaw cap' stk' (topM + 1#64) psCap stkCap' pb
              stN (tlM.drop 24) :=
            ⟨hwfM.geom, hwfM.stk0, hwfM.nePS, hwfM.liveStk, hwfM.pbWf,
             by simp [stN, hwfM.stLen, htopN], by rw [htopN]; omega, hwfM.capPos, hwfM.capLe,
             hwfM.stkCapLe, by simp [stN, List.length_drop]; have := hwfM.totLen; omega,
             hwfM.stkFit⟩
          have hstNOk : EqSafeStackOk H stN := by
            refine eqSafeStackOk_append (hstM ▸ eqSafeStackOk_append hAct.stOk ?_) ?_
            · intro x hx; split at hx <;> simp at hx
              subst hx; trivial
            · intro x hx; simp at hx; subst hx; exact ⟨haa, hab, hShArg⟩
          have hActN : EqSafeActive rt psRaw H regs0 live0 psCap mR cap' stk' (topM + 1#64)
              fpa fpb fa fb stN regs' stkCap' pb (tlM.drop 24) m4 :=
            ⟨hwfN, hfa, hfb, hShFn, hstNOk, hm4⟩
          have hWtN : lkExprSize fa + lkExprSize fb + lkEqStackWeight stN < w0 := by
            have hw1 : lkEqStackWeight stM ≤ lkEqStackWeight st + 1 := by
              rw [hstM, lkEqStackWeight_append]; cases (cm != 0#32) <;>
                simp [lkEqStackWeight, lkEqItemWeight]
            have hw2 : lkEqStackWeight stN =
                lkEqStackWeight stM + lkExprSize aa + lkExprSize ab := by
              dsimp only [stN]; rw [lkEqStackWeight_append]; simp [lkEqStackWeight, lkEqItemWeight]
              omega
            simp only [lkExprSize] at hwLe; omega
          refine eq2_wpGet hGet (by bv_omega) hCA0 (eqStkMem_R hm4) ?_
          refine eq2_wpGet hGet (by bv_omega) hCB0 (eqStkMem_R hm4) ?_
          refine wp_join_state (ts := [i32, i32, i32, i32]) (α := BitVec 32 × BitVec 32)
            (fun s => (res0, done0, s.1, s.2, ()))
            (fun s m' => m' = m4 ∧
              ((s.1 = 0#32 ∧ ∃ fa' aa' fb' ab', fa = .app fa' aa' ∧ fb = .app fb' ab') ∨
               s.1 = 2#32 ∨ s.1 = 1#32))
            (fun _ ⟨sd', cm'⟩ m' ⟨hm', hsd'⟩ => by
              subst m'
              refine ih (cap', stk', topM + 1#64, fpa, fpb, sd', cm', fa, fb, stN, regs',
                stkCap', tlM.drop 24) m4 ?_ ⟨?_, ?_, hActN⟩
              · by_cases h0' : sd' = 0#32
                · subst h0'; simp only [ne_eq, not_true_eq_false, ↓reduceIte, lkExprSize]; omega
                · simp only [ne_eq, h0', not_false_eq_true, ↓reduceIte, not_true_eq_false,
                    lkExprSize]; omega
              · intro h0'; rcases hsd' with ⟨_, ex⟩ | h2 | h1
                · exact ⟨Nat.le_of_lt hWtN, ex⟩
                · exact absurd (h0'.symm.trans h2) (by decide)
                · exact absurd (h0'.symm.trans h1) (by decide)
              · intro hne'; rcases hsd' with ⟨h0', _⟩ | rfl | rfl
                · exact absurd h0' hne'
                · exact ⟨Or.inl rfl, hWtN⟩
                · exact ⟨Or.inr rfl, hWtN⟩) fun Jnext hJnext => ?_
          eqs_cmp
          by_cases heqF : fpa = fpb
          · subst heqF; exact eq2_cmp_t (by simp) (hJnext (1#32, cm) m4 ⟨rfl, Or.inr (Or.inr rfl)⟩)
          · refine eq2_cmp_f (beq_false_of_ne heqF) ?_
            refine eqSafe_wpHash hHash hdom hwfPay hmR (eqStkMem_R hm4) hfa ?_
            refine eqSafe_wpHash hHash hdom hwfPay hmR (eqStkMem_R hm4) hfb ?_
            eqs_cmp
            by_cases hh : lkDataHash fa.data = lkDataHash fb.data
            · rw [hh]; refine eq2_cmp_f (by simp) ?_
              refine eqSafe_wpTag hTag hdom hwfPay hmR (eqStkMem_R hm4) hfa ?_
              refine eqSafe_wpTag hTag hdom hwfPay hmR (eqStkMem_R hm4) hfb ?_
              eqs_cmp
              by_cases ht : lkExprTag fa = lkExprTag fb
              · rw [ht]; refine eq2_cmp_f (by simp) ?_
                refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
                  (fun s => (s.1, s.2, ()))
                  (fun s m' => m' = m4 ∧
                    ((s.1 = 0#32 ∧ ∃ fa' aa' fb' ab', fa = .app fa' aa' ∧ fb = .app fb' ab') ∨
                     s.1 = 2#32 ∨ s.1 = 1#32))
                  (fun _ s m' hs => hJnext s m' hs) fun Jtag hJtag => ?_
                eqs_cmp
                by_cases ht5 : lkExprTag fb = 5#32
                · rw [ht5]; refine eq2_cmp_f (by decide) ?_
                  have hfa5 : lkExprTag fa = 5#32 := ht.trans ht5
                  have hApps : ∃ fa' aa' fb' ab', fa = .app fa' aa' ∧ fb = .app fb' ab' := by
                    cases fa <;> try (simp [lkExprTag] at hfa5)
                    cases fb <;> try (simp [lkExprTag] at ht5)
                    exact ⟨_, _, _, _, rfl, rfl⟩
                  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun c => (c, ()))
                    (fun _ m' => m' = m4) ?_ fun Jcm hJcm => ?_
                  · rintro _ cm' m' hm'; subst m'
                    refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
                      (fun s m' => m' = m4 ∧ (s = 0#32 ∨ s = 1#32))
                      (fun _ sd' m' ⟨hm', hsd'⟩ => by
                        subst m'; exact hJtag (sd', cm') m4 ⟨rfl,
                          hsd'.elim (fun h0' => Or.inl ⟨h0', hApps⟩)
                            (fun h1' => Or.inr (Or.inr h1'))⟩)
                      fun Jsd hJsd => ?_
                    eqs_cmp
                    by_cases hcm0 : cm' = 0#32
                    · subst hcm0; exact eq2_cmp_f (by decide) (hJsd 0#32 m4 ⟨rfl, Or.inl rfl⟩)
                    · refine eq2_cmp_t (bne_iff_ne.mpr hcm0) ?_
                      apply wp_call_of_spec; apply hCont; dsimp only [vals, Arg.val]
                      refine eqPset_contains_step (R := MultiHeapInv rt regs' (eqStkLive live0 psRaw
                        psCap stk' stkCap' pb) ⋆
                      bytes stk' (bytes64 (lkTriWords stN) ++ tlM.drop 24)
                        ⋆ Eq mR) hwfN.pbWf (by unfold eqStkMem at hm4; framecalc using hm4)
                        fun rc hrc => ?_
                      eqs_cmp
                      rcases hrc with rfl | ⟨rfl, _⟩
                      · exact eq2_cmp_f (by decide) (hJsd 0#32 m4 ⟨rfl, Or.inl rfl⟩)
                      · exact eq2_cmp_t (by decide) (hJsd 1#32 m4 ⟨rfl, Or.inr rfl⟩)
                  · refine eqSafe_wpIsExcl hExcl hdom hwfPay hmR (eqStkMem_R hm4) hfa
                      fun e1 he1 => ?_
                    eqs_cmp
                    rcases he1 with rfl | rfl
                    · refine eq2_cmp_t rfl ?_
                      refine eqSafe_wpIsExcl hExcl hdom hwfPay hmR (eqStkMem_R hm4) hfb
                        fun e2 he2 => ?_
                      eqs_cmp
                      rcases he2 with rfl | rfl
                      · exact eq2_cmp_t rfl (hJcm 1#32 m4 rfl)
                      · exact eq2_cmp_f (by decide) (hJcm 0#32 m4 rfl)
                    · exact eq2_cmp_f (by decide) (hJcm 0#32 m4 rfl)
                · exact eq2_cmp_t (bne_iff_ne.mpr ht5)
                    (hJtag (2#32, cm) m4 ⟨rfl, Or.inr (Or.inl rfl)⟩)
              · refine eq2_cmp_t (bne_iff_ne.mpr ht) ?_
                refine hJout (cap', stk', topM + 1#64, fpa, fpb, 0#32, 1#32, 0#32, cm, fa, fb,
                  stN, regs', stkCap', bytes64 (lkTriWords stN) ++ tlM.drop 24) m4 ?_
                dsimp only; rw [ite_eq_left (by decide)]
                exact ⟨rfl, eqStkWf_toSafeBrk hwfN (Or.inl rfl), hm4⟩
            · refine eq2_cmp_t (bne_iff_ne.mpr hh) ?_
              refine hJout (cap', stk', topM + 1#64, fpa, fpb, 0#32, 1#32, 0#32, cm, fa, fb,
                stN, regs', stkCap', bytes64 (lkTriWords stN) ++ tlM.drop 24) m4 ?_
              dsimp only; rw [ite_eq_left (by decide)]
              exact ⟨rfl, eqStkWf_toSafeBrk hwfN (Or.inl rfl), hm4⟩
        · exact eq2OptPushMarkAdd_wp (ea := .app fa aa) (eb := .app fb ab) (by decide) htop2
            hwf2 hm2 fun topM stM tlM m3 hwfM htop1 hstM hm3 =>
              hJm (topM, stM, tlM) m3 ⟨hwfM, htop1, hstM, hm3⟩
      · exact lkTriBufReallocAdd hRealloc (by decide) hAct.wf hAct.mem
          (fun m' hm' => hJout (cap, stk, top, ca, cb, 2#32, 1#32, 0#32, cm, .app fa aa,
              .app fb ab, st, regs, stkCap, bytes64 (lkTriWords st) ++ tl) m' (by
            dsimp only; rw [ite_eq_left (by decide)]
            exact ⟨rfl, eqStkWf_toSafeBrk hAct.wf (Or.inr (Or.inr rfl)), hm'⟩))
          fun cap' stk' regs' stkCap' tl' m2 hwf2 htop2 hm2 =>
            hJg (cap', stk', regs', stkCap', tl') m2 ⟨hwf2, htop2, hm2⟩
    · obtain ⟨hsd12, hlt⟩ := hne0 hsd
      refine eq2_cmp_f (beq_false_of_ne hsd) ?_
      refine hJout (cap, stk, top, ca, cb, res0, done0, sd, cm, curA, curB, st, regs, stkCap, tl)
        m1 ?_
      dsimp only; rw [ite_eq_right (fun h => h hd0)]
      exact ⟨rfl, rfl, hlt, hsd12, hAct⟩

private theorem eqSafe_forall_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {res done memo : BitVec 32}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {na nb : LkName} {ta tb ba bb : LkExpr} {bia bib : LkBinderInfo} {mR m : Mem 64}
    {B L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR)
    (hAct : EqSafeActive rt psRaw H regs0 live0 psCap mR cap stk top ca cb
      (.forallE na ta ba bia) (.forallE nb tb bb bib) st regs stkCap pb tail m)
    (hB : ∀ r bs m', EqSafeBrkInv regs0 live0 psRaw psCap stk r regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' pa pb' st' regs' stkCap' tail' m',
      lkExprSize ta + lkExprSize tb + lkEqStackWeight st' <
        lkExprSize (.forallE na ta ba bia) + lkExprSize (.forallE nb tb bb bib) +
          lkEqStackWeight st →
      EqSafeActive rt psRaw H regs0 live0 psCap mR cap' stk' top' pa pb' ta tb st' regs' stkCap'
        pb tail' m' → L (cap', stk', top', pa, pb', res, done, ()) m') :
    wp Γ Q X
      (.group (sig := [[i32, i32]])
        (fun _ => .cons (fun p19 => .group (sig := [[i64, i64, i32, i32]])
          (fun _ => .cons (fun pg => .group (sig := [[i64]])
            (fun _ => .cons (fun p20 =>
              eq2PushPairGetExpr pg.snd.fst p20.fst ca cb 2 fun p32 =>
              .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var ca, Arg.imm 1, ())
                fun p33 =>
              .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var cb, Arg.imm 1, ())
                fun p34 =>
              eqSafeJ7 L pg.fst pg.snd.fst p32.fst p33.fst p34.fst
                (Arg.var pg.snd.snd.fst) (Arg.var pg.snd.snd.snd.fst)) .nil)
            fun Jm => eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun pm =>
              .jnz (Arg.var pm.fst)
                (eq2PushMarkExpr pg.snd.fst top ca cb fun p => .jump Jm.fst (Arg.var p.fst, ()))
                (.jump Jm.fst (Arg.var top, ()))) .nil)
          fun Jg => eq2ReallocAddExpr rt cap stk top 2
            (eqSafeJ7 B cap stk top ca cb (Arg.imm 2) (Arg.imm 1))
            (Arg.var p19.fst) (Arg.var p19.snd.fst) Jg.fst) .nil)
        fun Jbi => eq2Cmp32 .ne (Arg.var (0#32 : BitVec 32)) (Arg.imm 0) fun p19 =>
          .jnz (Arg.var p19.fst)
            (.call (as := [i64]) (bs := [i32]) "lk_expr_binder_info" (Arg.var ca, ()) fun p20 =>
             .call (as := [i64]) (bs := [i32]) "lk_expr_binder_info" (Arg.var cb, ()) fun p21 =>
             eq2Cmp32 .ne (Arg.var p20.fst) (Arg.var p21.fst) fun p22 =>
             .jnz (Arg.var p22.fst) (eqSafeJ7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
               (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var ca, Arg.imm 0, ())
                  fun p23 =>
                .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var cb, Arg.imm 0, ())
                  fun p24 =>
                .call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
                  (Arg.var pool, Arg.var p23.fst, Arg.var p24.fst, ()) fun p25 =>
                eq2Cmp32 .eq (Arg.var p25.fst) (Arg.imm 0) fun p26 =>
                .jnz (Arg.var p26.fst) (eqSafeJ7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
                  (.jump Jbi.fst (Arg.var res, Arg.var done, ()))))
            (.jump Jbi.fst (Arg.var res, Arg.var done, ()))) m := by
  have hShF : (LkExprQuotShape ta ∧ LkExprQuotShape ba) ∨
      (LkExprQuotShape tb ∧ LkExprQuotShape bb) := by
    rcases hAct.shape with h | h; exact Or.inl h; exact Or.inr h
  rcases hAct.liveA with ⟨_, tpa, bpa, hcA, _, hta, hba⟩
  rcases hAct.liveB with ⟨_, tpb, bpb, hcB, _, htb, hbb⟩
  obtain ⟨RA1, hCA1⟩ := liveExpr_field_in hdom hmR hcA 1 (by simp)
  obtain ⟨RB1, hCB1⟩ := liveExpr_field_in hdom hmR hcB 1 (by simp)
  obtain ⟨RA2, hCA2⟩ := liveExpr_field_in hdom hmR hcA 2 (by simp)
  obtain ⟨RB2, hCB2⟩ := liveExpr_field_in hdom hmR hcB 2 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hCA1 hCB1 hCA2 hCB2
  refine wp_join_state (ts := [i32, i32]) (α := Unit) (fun _ => (res, done, ()))
    (fun _ m1 => m1 = m) ?_ fun Jbi hJbi => ?_
  · rintro _ _ m1 rfl
    refine wp_join_state (ts := [i64, i64, i32, i32])
      (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
      (fun s => (s.1, s.2.1, res, done, ()))
      (fun s m2 =>
        let (cap', stk', regs', stkCap', tl') := s
        EqStkWf regs0 regs' live0 psRaw cap' stk' top psCap stkCap' pb st tl' ∧
        top.toNat + 2 ≤ cap'.toNat ∧
        eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
          (bytes64 (lkTriWords st) ++ tl') mR m2) ?_ fun Jg hJg => ?_
    · rintro _ ⟨cap', stk', regs', stkCap', tl'⟩ m2 ⟨hwf2, htop2, hm2⟩
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × List LkEqItem × List UInt8)
        (fun s => (s.1, ()))
        (fun s m3 =>
          let (topM, stM, tlM) := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' topM psCap stkCap' pb stM tlM ∧
          topM.toNat + 1 ≤ cap'.toNat ∧
          stM = st ++ (if memo != 0#32 then
            [.mark ca cb (.forallE na ta ba bia) (.forallE nb tb bb bib)] else []) ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords stM) ++ tlM) mR m3) ?_ fun Jm hJm => ?_
      · rintro _ ⟨topM, stM, tlM⟩ m3 ⟨hwfM, htop1, hstM, hm3⟩
        have htopLt : topM.toNat < 2 ^ 59 := by have := hwfM.capLe; omega
        have htail24 : 24 ≤ tlM.length := by
          have := hwfM.totLen; have := hwfM.stLen; have := hwfM.stkCapLe; omega
        refine lkTriBufPushPairGetStep (ea := ba) (eb := bb) hGet (by bv_omega) (by bv_omega)
          hCA2 hCB2 hwfM.stLen htopLt htail24 hwfM.totLen hwfM.stkFit hm3 fun m4 hm4 => ?_
        let stN := stM ++ [.pair bpa bpb ba bb]
        have htopN : (topM + 1#64).toNat = topM.toNat + 1 := bv64_add1_eqv (by omega)
        have hwfN : EqStkWf regs0 regs' live0 psRaw cap' stk' (topM + 1#64) psCap stkCap' pb
            stN (tlM.drop 24) :=
          ⟨hwfM.geom, hwfM.stk0, hwfM.nePS, hwfM.liveStk, hwfM.pbWf,
           by simp [stN, hwfM.stLen, htopN], by rw [htopN]; omega, hwfM.capPos, hwfM.capLe,
           hwfM.stkCapLe, by simp [stN, List.length_drop]; have := hwfM.totLen; omega,
           hwfM.stkFit⟩
        have hstNOk : EqSafeStackOk H stN := by
          refine eqSafeStackOk_append (hstM ▸ eqSafeStackOk_append hAct.stOk ?_) ?_
          · intro x hx; split at hx <;> simp at hx; subst hx; trivial
          · intro x hx; simp at hx; subst hx
            exact ⟨hba, hbb, hShF.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
        refine eq2_wpGet hGet (by bv_omega) hCA1 (eqStkMem_R hm4) ?_
        refine eq2_wpGet hGet (by bv_omega) hCB1 (eqStkMem_R hm4) ?_
        refine hL cap' stk' (topM + 1#64) tpa tpb stN regs' stkCap' (tlM.drop 24) m4 ?_
          ⟨hwfN, hta, htb, hShF.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1), hstNOk, hm4⟩
        have hw1 : lkEqStackWeight stM ≤ lkEqStackWeight st + 1 := by
          rw [hstM, lkEqStackWeight_append]; cases (memo != 0#32) <;>
            simp [lkEqStackWeight, lkEqItemWeight]
        have hw2 : lkEqStackWeight stN = lkEqStackWeight stM + lkExprSize ba + lkExprSize bb := by
          dsimp only [stN]; rw [lkEqStackWeight_append]; simp [lkEqStackWeight, lkEqItemWeight]
          omega
        simp only [lkExprSize]; omega
      · exact eq2OptPushMarkAdd_wp (ea := .forallE na ta ba bia) (eb := .forallE nb tb bb bib)
          (by decide) htop2 hwf2 hm2 fun topM stM tlM m3 hwfM htop1 hstM hm3 =>
            hJm (topM, stM, tlM) m3 ⟨hwfM, htop1, hstM, hm3⟩
    · exact lkTriBufReallocAdd hRealloc (by decide) hAct.wf hAct.mem
        (fun m' hm' => hB 2#32 (bytes64 (lkTriWords st) ++ tail) m'
          (eqStkWf_toSafeBrk hAct.wf (Or.inr (Or.inr rfl))) hm')
        fun cap' stk' regs' stkCap' tl' m2 hwf2 htop2 hm2 =>
          hJg (cap', stk', regs', stkCap', tl') m2 ⟨hwf2, htop2, hm2⟩
  · eqs_cmp; exact eq2_cmp_f (by decide) (hJbi () m rfl)

theorem lk_expr_eq_core_quotSafe_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hLevEq : Γ.Has "lk_level_eq" lkLevelEqRoSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqRoSpec)
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hPsetInit : Γ.Has "lk_pset_init" Runtime.ProofsContainers.lkPsetInitSpec)
    (hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec) :
    ∀ rt pool a b m Q X, lkExprEqvQuotSafeSpec (rt, pool, a, b, ()) m Q X →
      Func.wp Γ lk_expr_eq_core.body (rt, pool, a, b, 0#32, ()) m Q X := by
  rintro rt pool a b m0 Q X ⟨⟨H, raw⟩, roots, ea0, eb0, R, ha0, hb0, hsh0, hmInv, hQInv⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hmInv
  dsimp only at w hrl hnd hrc hwmem
  have hcomb0 : (MultiHeapInv rt w.regs w.live ⋆
      (lkHeapObjsMem H w.addrs ⋆
        (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ R))) m0 := by
    have t : (w.mem ⋆ R) m0 := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    dsimp only [LkDecodeZoneData.mem] at t; framecalc using t
  obtain ⟨mH0, mR, huR, hdR, hmH0, hmR⟩ := sep_iff.mp hcomb0
  have hm0 : (MultiHeapInv rt w.regs w.live ⋆ Eq mR) m0 :=
    sep_iff.mpr ⟨mH0, mR, huR, hdR, hmH0, rfl⟩
  have hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ w.addrs := w.domH
  have hwfH : LkHeapWf H := (lkDecodeInv_to_twoZoneExt_rc hmInv).2.2.1
  have hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap :=
    fun q o ho => (w.objWf q o (Or.inl ho)).2.2.2.2.2.1
  have hmpzWf : LkDecodeMpzWf H := (lkDecodeInv_to_twoZoneExt_rc hmInv).2.2.2.2.2.1
  have hQ0 : ∀ (r : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom w.regs regs' → (MultiHeapInv rt regs' w.live ⋆ Eq mR) m' → Q (r, ()) m' := by
    intro r regs' m' _ hm'
    have hm1' : (MultiHeapInv rt regs' w.live ⋆
        (lkHeapObjsMem H w.addrs ⋆
          (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ R))) m' :=
      sep_mono_r (fun _ h => h ▸ hmR) hm'
    have hw' : ((LkDecodeZoneData.withRegs w regs').mem ⋆ R) m' := by
      dsimp only [LkDecodeZoneData.withRegs, LkDecodeZoneData.mem]; framecalc using hm1'
    exact hQInv r m' (sep_mono (fun _ hx => ⟨LkDecodeZoneData.withRegs w regs', hrl, hnd, hrc, hx⟩)
      hw')
  change wp Γ Q X _ m0; dsimp only [lk_expr_eq_core, lk_expr_eq_core_body]
  eqs_cmp
  by_cases hptr0 : a = b
  · subst hptr0; exact eq2_cmp_t (by simp) (hQ0 1#32 w.regs m0 (sameGeom_refl w.regs) hm0)
  · refine eq2_cmp_f (beq_false_of_ne hptr0) ?_
    refine eqSafe_wpHash hHash hdom hwfPay hmR hm0 ha0 ?_
    refine eqSafe_wpHash hHash hdom hwfPay hmR hm0 hb0 ?_
    eqs_cmp
    by_cases hh0 : lkDataHash ea0.data = lkDataHash eb0.data
    · rw [hh0]; refine eq2_cmp_f (by simp) ?_
      refine eqSafe_wpTag hTag hdom hwfPay hmR hm0 ha0 ?_
      refine eqSafe_wpTag hTag hdom hwfPay hmR hm0 hb0 ?_
      eqs_cmp
      by_cases ht0 : lkExprTag ea0 = lkExprTag eb0
      · rw [ht0]; refine eq2_cmp_f (by simp) ?_; eqs_cmp
        have htc0 := eqSafe_quotTag_cases ht0 hsh0
        by_cases h0 : lkExprTag eb0 = 0#32
        · rw [h0]; refine eq2_cmp_t rfl ?_; have ha0t : lkExprTag ea0 = 0#32 := ht0.trans h0
          cases ea0 <;> try (simp [lkExprTag] at ha0t)
          cases eb0 <;> try (simp [lkExprTag] at h0)
          rename_i na nb
          rcases ha0 with ⟨ipa, hcA, hna, _⟩; rcases hb0 with ⟨ipb, hcB, hnb, _⟩
          obtain ⟨RA, hCA⟩ := liveExpr_field_in hdom hmR hcA 0 (by simp)
          obtain ⟨RB, hCB⟩ := liveExpr_field_in hdom hmR hcB 0 (by simp)
          simp only [List.getElem_cons_zero] at hCA hCB
          refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
            (fun r m' => m' = m0) (fun _ r m' hm' => by
              subst m'; exact hQ0 r w.regs m0 (sameGeom_refl w.regs) hm0) fun _ hJb => ?_
          refine eq2_wpGet hGet (by bv_omega) hCA hm0 ?_
          refine eq2_wpGet hGet (by bv_omega) hCB hm0 ?_
          refine eqSafe_wpNatBeqRo hNatBeq hm0
            (eqSafe_liveNat_up hdom hwfH hmpzWf hmR hna)
            (eqSafe_liveNat_up hdom hwfH hmpzWf hmR hnb) ?_; eqs_cmp
          by_cases hi : na = nb
          · subst hi; rw [ite_eq_left rfl]; exact eq2_cmp_t (by decide) (hJb 1#32 m0 rfl)
          · rw [ite_eq_right hi]; exact eq2_cmp_f (by decide) (hJb 0#32 m0 rfl)
        · refine eq2_cmp_f (beq_false_of_ne h0) ?_
          have ⟨hne1, hne2, hne9⟩ := eqSafe_quotTag_ne htc0
          refine eqSafe_wp_dead0 fun _ => ?_
          eqs_cmp; refine eq2_cmp_f (beq_false_of_ne hne1) ?_
          eqs_cmp; refine eq2_cmp_f (beq_false_of_ne hne2) ?_
          eqs_cmp
          by_cases h3 : lkExprTag eb0 = 3#32
          · rw [h3]; refine eq2_cmp_t rfl ?_; have ha3 : lkExprTag ea0 = 3#32 := ht0.trans h3
            cases ea0 <;> try (simp [lkExprTag] at ha3)
            cases eb0 <;> try (simp [lkExprTag] at h3)
            rcases ha0 with ⟨upa, hcA, hua, _⟩; rcases hb0 with ⟨upb, hcB, hub, _⟩
            obtain ⟨RA, hCA⟩ := liveExpr_field_in hdom hmR hcA 0 (by simp)
            obtain ⟨RB, hCB⟩ := liveExpr_field_in hdom hmR hcB 0 (by simp)
            simp only [List.getElem_cons_zero] at hCA hCB
            refine eq2_wpGet hGet (by bv_omega) hCA hm0 ?_
            refine eq2_wpGet hGet (by bv_omega) hCB hm0 ?_
            refine eqSafe_wpLevelEqRo hLevEq hm0 hsh0
              (eqSafe_liveLevel_up hdom hwfH hmpzWf hmR hua)
              (eqSafe_liveLevel_up hdom hwfH hmpzWf hmR hub) fun r _ =>
              hQ0 r w.regs m0 (sameGeom_refl w.regs) hm0
          · refine eq2_cmp_f (beq_false_of_ne h3) ?_
            eqs_cmp; refine eq2_cmp_f (beq_false_of_ne hne9) ?_
            eqs_cmp
            by_cases h4 : lkExprTag eb0 = 4#32
            · rw [h4]; refine eq2_cmp_t rfl ?_; have ha4 : lkExprTag ea0 = 4#32 := ht0.trans h4
              cases ea0 <;> try (simp [lkExprTag] at ha4)
              cases eb0 <;> try (simp [lkExprTag] at h4)
              rename_i na usa nb usb
              rcases ha0 with ⟨npa, upa, hcA, hna, husa, _⟩
              rcases hb0 with ⟨npb, upb, hcB, hnb, husb, _⟩
              obtain ⟨RA0, hCA0⟩ := liveExpr_field_in hdom hmR hcA 0 (by simp)
              obtain ⟨RB0, hCB0⟩ := liveExpr_field_in hdom hmR hcB 0 (by simp)
              obtain ⟨RA1, hCA1⟩ := liveExpr_field_in hdom hmR hcA 1 (by simp)
              obtain ⟨RB1, hCB1⟩ := liveExpr_field_in hdom hmR hcB 1 (by simp)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hCA0 hCB0 hCA1 hCB1
              refine eq2_wpGet hGet (by bv_omega) hCA0 hm0 ?_
              refine eq2_wpGet hGet (by bv_omega) hCB0 hm0 ?_
              refine eqSafe_wpNEqRo hNEq hm0
                (eqSafe_liveName_up hdom hwfH hmpzWf hmR hna)
                (eqSafe_liveName_up hdom hwfH hmpzWf hmR hnb) ?_
              eqs_cmp
              by_cases hne : na = nb
              · subst hne; simp only [↓reduceIte]
                refine eq2_cmp_f (by decide) ?_
                refine eq2_wpGet hGet (by bv_omega) hCA1 hm0 ?_
                refine eq2_wpGet hGet (by bv_omega) hCB1 hm0 ?_
                refine eqSafe_wpLevelListEqRo hLLEq hm0 hsh0
                  (eqSafe_liveLevelList_up hdom hwfH hmpzWf hmR husa)
                  (eqSafe_liveLevelList_up hdom hwfH hmpzWf hmR husb) fun r _ =>
                  hQ0 r w.regs m0 (sameGeom_refl w.regs) hm0
              · simp only [hne, ↓reduceIte]
                exact eq2_cmp_t rfl (hQ0 0#32 w.regs m0 (sameGeom_refl w.regs) hm0)
            · refine eq2_cmp_f (beq_false_of_ne h4) ?_
              apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
              refine ⟨w.regs, w.live, Eq mR, hm0, ?_⟩
              rintro psRaw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, psCap, hgeom1, hps0, _, hps24, _, _, _,
                hpsFit, hlivePS, hm1⟩)
              · eqs_cmp; exact eq2_cmp_t rfl (hQ0 2#32 w.regs m1 (sameGeom_refl w.regs) hm1)
              · eqs_cmp; refine eq2_cmp_f (beq_false_of_ne hps0) ?_
                obtain ⟨e0, c0, l0, hm1h⟩ := eq2_region_to_psetHdr (m := m1)
                  (F := MultiHeapInv rt regs1 (AllocMap.insert w.live psRaw psCap) ⋆ Eq mR)
                  hps24 (by omega) (by framecalc using hm1)
                apply wp_call_of_spec; apply hPsetInit
                dsimp only [vals, Arg.val, Runtime.ProofsContainers.lkPsetInitSpec]
                refine ⟨e0, c0, l0, MultiHeapInv rt regs1 (w.live.insert psRaw psCap) ⋆
                  region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, by framecalc using hm1h,
                  fun m2 hm2 => ?_⟩
                rw [wp]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val]
                apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
                refine ⟨regs1, AllocMap.insert w.live psRaw psCap,
                  lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR,
                  by framecalc using hm2, ?_⟩
                rintro stk0 m3 (⟨rfl, _, hm3⟩ | ⟨regs2, stkCap0, hgeom2, hstk0, _, hstkLe, _, _, _,
                  hstkFit, hliveStk0, hm3⟩)
                · eqs_cmp; refine eq2_cmp_t rfl ?_
                  exact eqPset_oom_cleanup hFree hPsetDest hgeom1 hps0 hlivePS hps24 (by omega)
                    (by framecalc using hm3) fun regs' m' hg hm' => hQ0 2#32 regs' m' hg hm'
                · eqs_cmp; refine eq2_cmp_f (beq_false_of_ne hstk0) ?_
                  have hnePS0 : stk0 ≠ psRaw := fun h => by
                    subst h; simp [AllocMap.insert] at hliveStk0
                  have hliveStk : w.live stk0 = none := by
                    simpa [AllocMap.insert, hnePS0] using hliveStk0
                  obtain ⟨tail0, htail0Len, hm3b⟩ := region_sep_unpack
                    (by framecalc using hm3 : (region stk0 stkCap0 ⋆
                      (MultiHeapInv rt regs2 ((AllocMap.insert w.live psRaw psCap).insert
                        stk0 stkCap0) ⋆ lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
                       region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR)) m3)
                  let pb0 : EqPsetBuf psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩
                  have hpb0Wf : pb0.Wf w.live stk0 :=
                    ⟨hps24, by omega, ⟨fun _ => rfl, fun _ => rfl⟩, Nat.le_refl _,
                     by change (0#64 : BitVec 64).toNat < 2 ^ 59; decide,
                     fun h => absurd rfl h⟩
                  have hwf0 : EqStkWf w.regs regs2 w.live psRaw 32#64 stk0 0#64 psCap stkCap0
                      pb0 [] tail0 :=
                    ⟨sameGeom_trans hgeom1 hgeom2, hstk0, hnePS0, hliveStk, hpb0Wf,
                     rfl, by decide, by decide, by decide,
                     by change (32#64 * 24#64).toNat ≤ _ at hstkLe; simpa using hstkLe,
                     by simpa using htail0Len, hstkFit⟩
                  have hm3e : eqStkMem rt psRaw stk0 regs2 w.live psCap stkCap0 pb0
                      (bytes64 (lkTriWords []) ++ tail0) mR m3 := by
                    unfold eqStkMem eqStkLive EqPsetBuf.mem lkSlot24BufFoot
                    simp only [pb0, lkTriWords, bytes64, List.flatMap_nil, List.nil_append,
                      ↓reduceIte]; framecalc using hm3b
                  let BrkS := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                    BitVec 32 × BitVec 32 × List RegionEntry × Nat × EqPsetBuf psRaw psCap ×
                    List UInt8
                  refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := BrkS)
                    eqSafeP7
                    (fun s m' =>
                      let (_, stk, _, _, _, res, _, regs, stkCap, pb, bs) := s
                      EqSafeBrkInv w.regs w.live psRaw psCap stk res regs stkCap pb bs ∧
                      eqStkMem rt psRaw stk regs w.live psCap stkCap pb bs mR m')
                    (fun _ ⟨_, stk, _, _, _, res, _, regs, stkCap, pb, bs⟩ m' ⟨⟨tg, hb⟩, hm'⟩ =>
                      eqPset_brk_wp hFree hPsetDest hps0 hlivePS hb hm' fun r regs' m'' hg hm'' _ =>
                        hQ0 r regs' m'' hg hm'') fun B hB => ?_
                  refine wp_while_record_mem (ts := [i64, i64, i64, i64, i64, i32, i32])
                    (α := EqSafeLoopSt psRaw psCap) eqSafeP7 eqSafeLoopMeas
                    (EqSafeLoopInv rt psRaw H w.regs w.live psCap mR)
                    (fun _ hJ => hJ (32#64, stk0, 0#64, a, b, 1#32, 0#32, ea0, eb0, [],
                      regs2, stkCap0, pb0, tail0) m3
                      (by dsimp only [EqSafeLoopInv]; rw [ite_eq_left rfl]
                          exact ⟨hwf0, ha0, hb0, hsh0, (fun _ h => by cases h), hm3e⟩)) ?_
                  rintro L ⟨cap, stk, top, ca, cb, res, done, curA, curB, st, regs, stkCap,
                    pb, tl⟩ mL hInv ih
                  simp only [Blocks.get]; eqs_cmp
                  by_cases hd0 : done = 0#32
                  · subst hd0; dsimp only [EqSafeLoopInv] at hInv; rw [ite_eq_left rfl] at hInv
                    refine eq2_cmp_t rfl ?_
                    let meas0 := lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1
                    refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32])
                      (α := EqSafeLoopSt psRaw psCap) eqSafeP7
                      (fun s m' =>
                        let (cap', stk', top', ca', cb', _, dn', ea', eb', st', regs',
                          stkCap', pb', tl') := s
                        dn' = 0#32 ∧ lkEqStackWeight st' + 1 < meas0 ∧
                        EqSafeActive rt psRaw H w.regs w.live psCap mR
                          cap' stk' top' ca' cb' ea' eb' st' regs' stkCap' pb' tl' m')
                      ?_ fun Jpop hJpop => ?_
                    · rintro _ ⟨cap', stk', top', ca', cb', r', dn', ea', eb', st', regs',
                        stkCap', pb', tl'⟩ m' ⟨hdn', hwl, hAct'⟩
                      exact eqSafe_popLoop_wp (curA0 := ea') (curB0 := eb') hIns hdn' hAct'.wf
                        hAct'.stOk hwl hAct'.mem fun s' m'' hlt' hinv' =>
                          ih s' m'' (by simpa [eqSafeLoopMeas] using hlt') hinv'
                    · eqs_cmp
                      by_cases hPtrEq : ca = cb
                      · subst hPtrEq; refine eq2_cmp_f (by simp) ?_
                        exact hJpop (cap, stk, top, ca, ca, res, 0#32, curA, curB, st, regs,
                          stkCap, pb, tl) mL ⟨rfl, by have := lkExprSize_pos curA
                                                      have := lkExprSize_pos curB; omega, hInv⟩
                      · refine eq2_cmp_t (bne_iff_ne.mpr hPtrEq) ?_
                        refine eqSafe_wpHash hHash hdom hwfPay hmR (eqStkMem_R hInv.mem)
                          hInv.liveA ?_
                        refine eqSafe_wpHash hHash hdom hwfPay hmR (eqStkMem_R hInv.mem)
                          hInv.liveB ?_
                        eqs_cmp
                        by_cases hhL : lkDataHash curA.data = lkDataHash curB.data
                        · rw [hhL]; refine eq2_cmp_f (by simp) ?_
                          refine eqSafe_wpTag hTag hdom hwfPay hmR (eqStkMem_R hInv.mem)
                            hInv.liveA ?_
                          refine eqSafe_wpTag hTag hdom hwfPay hmR (eqStkMem_R hInv.mem)
                            hInv.liveB ?_
                          eqs_cmp
                          by_cases htL : lkExprTag curA = lkExprTag curB
                          · rw [htL]; refine eq2_cmp_f (by simp) ?_
                            have htcL := eqSafe_quotTag_cases htL hInv.shape
                            refine eq2_wp_pass7 fun J1 hJ1 => ?_; eqs_cmp
                            by_cases hl0 : lkExprTag curB = 0#32
                            · rw [hl0]; refine eq2_cmp_t rfl ?_
                              have ha0L : lkExprTag curA = 0#32 := htL.trans hl0
                              cases curA <;> try (simp [lkExprTag] at ha0L)
                              cases curB <;> try (simp [lkExprTag] at hl0)
                              rename_i na nb
                              rcases hInv.liveA with ⟨ipa, hcA, hna, _⟩
                              rcases hInv.liveB with ⟨ipb, hcB, hnb, _⟩
                              obtain ⟨RA, hCA⟩ := liveExpr_field_in hdom hmR hcA 0 (by simp)
                              obtain ⟨RB, hCB⟩ := liveExpr_field_in hdom hmR hcB 0 (by simp)
                              simp only [List.getElem_cons_zero] at hCA hCB
                              refine eq2_wpGet hGet (by bv_omega) hCA (eqStkMem_R hInv.mem) ?_
                              refine eq2_wpGet hGet (by bv_omega) hCB (eqStkMem_R hInv.mem) ?_
                              refine eqSafe_wpNatBeqRo hNatBeq (eqStkMem_R hInv.mem)
                                (eqSafe_liveNat_up hdom hwfH hmpzWf hmR hna)
                                (eqSafe_liveNat_up hdom hwfH hmpzWf hmR hnb) ?_
                              eqs_cmp
                              by_cases hi : na = nb
                              · subst hi; rw [ite_eq_left rfl]
                                exact eq2_cmp_f (by decide) (hJ1 _ _ _ _ _ _ _ _
                                  (hJpop (cap, stk, top, ca, cb, res, 0#32, _, _, st, regs,
                                    stkCap, pb, tl) mL ⟨rfl, by simp [meas0, lkExprSize], hInv⟩))
                              · rw [ite_eq_right hi]
                                exact eq2_cmp_t rfl (hB (cap, stk, top, ca, cb, 0#32, 1#32, regs,
                                  stkCap, pb, bytes64 (lkTriWords st) ++ tl) mL
                                  ⟨eqStkWf_toSafeBrk hInv.wf (Or.inl rfl), hInv.mem⟩)
                            · refine eq2_cmp_f (beq_false_of_ne hl0) ?_
                              have ⟨hne1, hne2, hne9⟩ := eqSafe_quotTag_ne htcL
                              refine eq2_wp_pass7 fun J2 hJ2 => ?_
                              refine eqSafe_wp_dead0 fun _ => ?_
                              eqs_cmp; refine eq2_cmp_f (beq_false_of_ne hne1) ?_
                              eqs_cmp; refine eq2_cmp_f (beq_false_of_ne hne2) ?_
                              refine eq2_wp_pass7 fun J3 hJ3 => ?_; eqs_cmp
                              by_cases hl3 : lkExprTag curB = 3#32
                              · rw [hl3]; refine eq2_cmp_t rfl ?_
                                have ha3L : lkExprTag curA = 3#32 := htL.trans hl3
                                cases curA <;> try (simp [lkExprTag] at ha3L)
                                cases curB <;> try (simp [lkExprTag] at hl3)
                                rename_i ua ub
                                rcases hInv.liveA with ⟨upa, hcA, hua, _⟩
                                rcases hInv.liveB with ⟨upb, hcB, hub, _⟩
                                obtain ⟨RA, hCA⟩ := liveExpr_field_in hdom hmR hcA 0 (by simp)
                                obtain ⟨RB, hCB⟩ := liveExpr_field_in hdom hmR hcB 0 (by simp)
                                simp only [List.getElem_cons_zero] at hCA hCB
                                refine eq2_wpGet hGet (by bv_omega) hCA (eqStkMem_R hInv.mem) ?_
                                refine eq2_wpGet hGet (by bv_omega) hCB (eqStkMem_R hInv.mem) ?_
                                refine eqSafe_wpLevelEqRo hLevEq (eqStkMem_R hInv.mem) hInv.shape
                                  (eqSafe_liveLevel_up hdom hwfH hmpzWf hmR hua)
                                  (eqSafe_liveLevel_up hdom hwfH hmpzWf hmR hub) fun r hr => ?_
                                eqs_cmp
                                by_cases hr1 : r = 1#32
                                · subst hr1; exact eq2_cmp_f (by decide) (hJ3 _ _ _ _ _ _ _ _
                                    (hJ2 _ _ _ _ _ _ _ _ (hJ1 _ _ _ _ _ _ _ _
                                      (hJpop (cap, stk, top, ca, cb, res, 0#32, .sort ua, .sort ub,
                                        st, regs, stkCap, pb, tl) mL
                                        ⟨rfl, by simp [meas0, lkExprSize], hInv⟩))))
                                · refine eq2_cmp_t (bne_iff_ne.mpr hr1) ?_
                                  have hr02 : r = 0#32 ∨ r = 1#32 ∨ r = 2#32 := by
                                    rcases hr with rfl | rfl <;> simp
                                  exact hB (cap, stk, top, ca, cb, r, 1#32, regs, stkCap, pb,
                                    bytes64 (lkTriWords st) ++ tl) mL
                                    ⟨eqStkWf_toSafeBrk hInv.wf hr02, hInv.mem⟩
                              · refine eq2_cmp_f (beq_false_of_ne hl3) ?_
                                refine eq2_wp_pass7 fun J4 hJ4 => ?_
                                eqs_cmp; refine eq2_cmp_f (beq_false_of_ne hne9) ?_
                                refine wp_join_state (ts := [i32]) (α := BitVec 32)
                                  (fun c => (c, ()))
                                  (fun _ m' => m' = mL) ?_ fun Jmemo hJmemo => ?_
                                · rintro _ memo m' hm'; subst m'
                                  refine wp_join_state (ts := [i32]) (α := BitVec 32)
                                    (fun c => (c, ())) (fun _ m' => m' = mL) ?_ fun Jc hJc => ?_
                                  · rintro _ cached m' hm'; subst m'
                                    refine eq2_wp_pass7 fun J10 hJ10 => ?_; eqs_cmp
                                    by_cases hc0 : cached = 0#32
                                    · subst hc0; refine eq2_cmp_t rfl ?_
                                      refine eq2_wp_pass7 fun J11 hJ11 => ?_
                                      have hPop11 : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap'
                                          pb' tl' m',
                                          lkEqStackWeight st' + 1 < meas0 →
                                          EqSafeActive rt psRaw H w.regs w.live psCap mR cap' stk'
                                            top' ca' cb' ea eb st' regs' stkCap' pb' tl' m' →
                                          J11 (cap', stk', top', ca', cb', res, 0#32, ()) m' :=
                                        fun cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tl'
                                          m'
                                            hw ha =>
                                          hJ11 _ _ _ _ _ _ _ _ (hJ10 _ _ _ _ _ _ _ _
                                            (hJ4 _ _ _ _ _ _ _ _ (hJ3 _ _ _ _ _ _ _ _
                                              (hJ2 _ _ _ _ _ _ _ _ (hJ1 _ _ _ _ _ _ _ _
                                                (hJpop (cap', stk', top', ca', cb', res, 0#32,
                                                  ea, eb, st', regs', stkCap', pb', tl') m'
                                                  ⟨rfl, hw, ha⟩))))))
                                      have hL0 : ∀ cap' stk' top' pa pb' ea eb st' regs' stkCap'
                                          tl' m',
                                          lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
                                            lkExprSize curA + lkExprSize curB + lkEqStackWeight st →
                                          EqSafeActive rt psRaw H w.regs w.live psCap mR cap' stk'
                                            top' pa pb' ea eb st' regs' stkCap' pb tl' m' →
                                          L (cap', stk', top', pa, pb', res, 0#32, ()) m' := by
                                        intro cap' stk' top' pa pb' ea eb st' regs' stkCap' tl' m'
                                          hlt ha
                                        exact ih (cap', stk', top', pa, pb', res, 0#32, ea, eb, st',
                                          regs', stkCap', pb, tl') m'
                                          (by simp [eqSafeLoopMeas]; omega)
                                          (by dsimp only [EqSafeLoopInv]; rw [ite_eq_left rfl]
                                              exact ha)
                                      have hNotLeaf : lkExprTag curB = 4#32 ∨
                                          lkExprTag curB = 5#32 ∨ lkExprTag curB = 7#32 := by
                                        rcases htcL with h | h | h | h | h
                                        · exact absurd h hl0
                                        · exact absurd h hl3
                                        · exact Or.inl h
                                        · exact Or.inr (Or.inl h)
                                        · exact Or.inr (Or.inr h)
                                      rcases hNotLeaf with h4L | h5L | h7L
                                      · have ha4L : lkExprTag curA = 4#32 := htL.trans h4L
                                        cases curA <;> try (simp [lkExprTag] at ha4L)
                                        cases curB <;> try (simp [lkExprTag] at h4L)
                                        eqs_cmp; refine eq2_cmp_t rfl ?_
                                        exact eqSafe_const_wp hGet hNEq hLLEq hIns hdom hwfH hmpzWf
                                          hmR hInv
                                          (fun r regs' pb' m' hb hm' => hB (cap, stk, top, ca, cb,
                                            r, 1#32, regs', stkCap, pb', _) m' ⟨hb, hm'⟩)
                                          fun regs' pb' m' ha => hPop11 cap stk top ca cb _ _ st
                                            regs' stkCap pb' tl m' (by simp [meas0, lkExprSize]) ha
                                      · have ha5L : lkExprTag curA = 5#32 := htL.trans h5L
                                        cases curA <;> try (simp [lkExprTag] at ha5L)
                                        cases curB <;> try (simp [lkExprTag] at h5L)
                                        eqs_cmp; refine eq2_cmp_f (by simp [lkExprTag]) ?_
                                        eqs_cmp; refine eq2_cmp_t rfl ?_
                                        exact eqSafe_appSpine_wp hRealloc hGet hHash hTag hExcl
                                          hCont hdom hwfPay hmR rfl hInv
                                          (fun cap' stk' top' ca' cb' r regs' stkCap' bs m' hb
                                              hm' =>
                                            hB (cap', stk', top', ca', cb', r, 1#32, regs', stkCap',
                                              pb, bs) m' ⟨hb, hm'⟩)
                                          hL0 fun cap' stk' top' ca' cb' ea eb st' regs' stkCap'
                                              tl' m' hw ha =>
                                            hPop11 cap' stk' top' ca' cb' ea eb st' regs' stkCap'
                                              pb tl' m' hw ha
                                      · have ha7L : lkExprTag curA = 7#32 := htL.trans h7L
                                        cases curA <;> try (simp [lkExprTag] at ha7L)
                                        cases curB <;> try (simp [lkExprTag] at h7L)
                                        eqs_cmp; refine eq2_cmp_f (by simp [lkExprTag]) ?_
                                        eqs_cmp; refine eq2_cmp_f (by simp [lkExprTag]) ?_
                                        refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                                          (fun _ m' => m' = mL)
                                          (fun _ _ m' hm' => by
                                            subst m'
                                            exact eqSafe_forall_wp hRealloc hGet hdom hmR hInv
                                              (fun r bs m'' hb hm'' => hB (cap, stk, top, ca, cb, r,
                                                1#32, regs, stkCap, pb, bs) m'' ⟨hb, hm''⟩)
                                              fun cap' stk' top' pa pb' st' regs' stkCap' tl' m''
                                                  hlt ha =>
                                                hL0 cap' stk' top' pa pb' _ _ st' regs' stkCap' tl'
                                                  m'' hlt ha) fun _ hJlf => ?_
                                        eqs_cmp; refine eq2_cmp_f (by simp [lkExprTag]) ?_
                                        eqs_cmp; exact eq2_cmp_t rfl (hJlf () mL rfl)
                                    · refine eq2_cmp_f (beq_false_of_ne hc0) ?_
                                      exact hJ10 _ _ _ _ _ _ _ _ (hJ4 _ _ _ _ _ _ _ _
                                        (hJ3 _ _ _ _ _ _ _ _ (hJ2 _ _ _ _ _ _ _ _
                                          (hJ1 _ _ _ _ _ _ _ _ (hJpop (cap, stk, top, ca, cb, res,
                                            0#32, curA, curB, st, regs, stkCap, pb, tl) mL
                                            ⟨rfl, by have := lkExprSize_pos curA
                                                     have := lkExprSize_pos curB; omega, hInv⟩)))))
                                  · eqs_cmp
                                    by_cases hm0 : memo = 0#32
                                    · subst hm0; exact eq2_cmp_f (by decide) (hJc 0#32 mL rfl)
                                    · refine eq2_cmp_t (bne_iff_ne.mpr hm0) ?_
                                      apply wp_call_of_spec; apply hCont; dsimp only [vals, Arg.val]
                                      refine eqPset_contains_step (R := MultiHeapInv rt regs
                                        (eqStkLive w.live psRaw psCap stk stkCap pb) ⋆
                                        bytes stk (bytes64 (lkTriWords st) ++ tl) ⋆ Eq mR)
                                        hInv.wf.pbWf (by have hm := hInv.mem; unfold eqStkMem at hm
                                                         framecalc using hm) fun rc hrc => ?_
                                      eqs_cmp
                                      rcases hrc with rfl | ⟨rfl, _⟩
                                      · exact eq2_cmp_f (by decide) (hJc 0#32 mL rfl)
                                      · exact eq2_cmp_t (by decide) (hJc 1#32 mL rfl)
                                · refine eqSafe_wpIsExcl hExcl hdom hwfPay hmR (eqStkMem_R hInv.mem)
                                    hInv.liveA fun e1 he1 => ?_; eqs_cmp
                                  rcases he1 with rfl | rfl
                                  · refine eq2_cmp_t rfl ?_
                                    refine eqSafe_wpIsExcl hExcl hdom hwfPay hmR
                                      (eqStkMem_R hInv.mem) hInv.liveB fun e2 he2 => ?_; eqs_cmp
                                    rcases he2 with rfl | rfl
                                    · exact eq2_cmp_t rfl (hJmemo 1#32 mL rfl)
                                    · exact eq2_cmp_f (by decide) (hJmemo 0#32 mL rfl)
                                  · exact eq2_cmp_f (by decide) (hJmemo 0#32 mL rfl)
                          · refine eq2_cmp_t (bne_iff_ne.mpr htL) ?_
                            exact hB (cap, stk, top, ca, cb, 0#32, 1#32, regs, stkCap, pb,
                              bytes64 (lkTriWords st) ++ tl) mL
                              ⟨eqStkWf_toSafeBrk hInv.wf (Or.inl rfl), hInv.mem⟩
                        · refine eq2_cmp_t (bne_iff_ne.mpr hhL) ?_
                          exact hB (cap, stk, top, ca, cb, 0#32, 1#32, regs, stkCap, pb,
                            bytes64 (lkTriWords st) ++ tl) mL
                            ⟨eqStkWf_toSafeBrk hInv.wf (Or.inl rfl), hInv.mem⟩
                  · dsimp only [EqSafeLoopInv] at hInv; rw [ite_eq_right hd0] at hInv
                    exact eq2_cmp_f (beq_false_of_ne hd0)
                      (hB (cap, stk, top, ca, cb, res, done, regs, stkCap, pb, tl) mL hInv)
      · exact eq2_cmp_t (bne_iff_ne.mpr ht0) (hQ0 0#32 w.regs m0 (sameGeom_refl w.regs) hm0)
    · exact eq2_cmp_t (bne_iff_ne.mpr hh0) (hQ0 0#32 w.regs m0 (sameGeom_refl w.regs) hm0)

theorem sfCanonΓL1_has_expr_eqv_quotSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" lkExprEqvQuotSafeSpec := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_is_exclusive, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_is_exclusive" || f.name == "lk_ctor_get") rfl
  have hMpz : List.Sublist [lk_nat_beq] lkMpz_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_nat_beq") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have hL : List.Sublist [lk_level_eq, lk_level_list_eq] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_eq" || f.name == "lk_level_list_eq") rfl
  have hE : List.Sublist [lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq]
      lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_hash" || f.name == "lk_expr_binder_info" ||
      f.name == "lk_expr_let_nondep" || f.name == "lk_lit_eq") rfl
  have hH : List.Sublist [lk_pset_init, lk_pset_destroy, lk_pset_contains, lk_pset_insert]
      lkHashMap_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_pset_init" || f.name == "lk_pset_destroy" ||
      f.name == "lk_pset_contains" || f.name == "lk_pset_insert") rfl
  have hQ1 : List.Sublist [lk_mdata_eq, lk_expr_eq_core] lkExprEq_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_mdata_eq" || f.name == "lk_expr_eq_core") rfl
  have hMb : List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_is_exclusive, lk_ctor_get, lk_nat_beq]) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have h1 := ((hMh.append (List.nil_sublist lkMpzLimbPrims)).append hO).append hMpz
    simpa only [List.append_nil, List.cons_append, List.nil_append] using h1
  have hCore1 : List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_is_exclusive, lk_ctor_get, lk_nat_beq, lk_name_eq, lk_level_eq, lk_level_list_eq,
      lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq, lk_pset_init,
      lk_pset_destroy, lk_pset_contains, lk_pset_insert, lk_mdata_eq] ++ [lk_expr_eq_core])
      lkCoreFullMod.fns := by
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
    have h1 : List.Sublist
        ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_is_exclusive,
          lk_ctor_get, lk_nat_beq] ++ [lk_name_eq] ++ [lk_level_eq, lk_level_list_eq] ++
          [lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq] ++
          [lk_pset_init, lk_pset_destroy, lk_pset_contains, lk_pset_insert] ++
          [lk_mdata_eq, lk_expr_eq_core])
        (lkMpzBridgeMod.fns ++ lkName_fns ++ lkLevel_fns ++ lkExpr_fns ++ lkHashMap_fns ++
          lkExprEq_fns ++ lkReplace_fns ++ lkInstantiate_fns ++ lkAbstract_fns) :=
      (((((hMb.append hN).append hL).append hE).append hH).append hQ1).trans
        ((List.sublist_append_left _ lkReplace_fns).trans
        ((List.sublist_append_left _ lkInstantiate_fns).trans
        (List.sublist_append_left _ lkAbstract_fns)))
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h1
  let S_core : Spec [i64, i64, i64, i64, i32] [i32] :=
    fun (rt, pool, a, b, cbi, ()) m Q _ =>
      cbi = 0#32 ∧ lkExprEqvQuotSafeSpec (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  have hCoreHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eq_core" S_core :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_is_exclusive,
        lk_ctor_get, lk_nat_beq, lk_name_eq, lk_level_eq, lk_level_list_eq, lk_expr_hash,
        lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq, lk_pset_init, lk_pset_destroy,
        lk_pset_contains, lk_pset_insert, lk_mdata_eq])
      (f := lk_expr_eq_core) (lkCore_sub_rtCoreEnv_d2 hCore1) (by t_kernel_rfl) lk_expr_eq_core_wf
      (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, h2⟩) (by
        rintro ⟨rt, pool, a, b, cbi, ⟨⟩⟩ m Q ⟨hcbi, hs⟩; subst hcbi
        exact lk_expr_eq_core_quotSafe_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
          (sfCanonΓL1_has_mheap_realloc ro hnd) (sfCanonΓL1_has_mheap_free ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (sfCanonΓL1_has_is_exclusive ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_nat_beq_ro ro hnd)
          (sfCanonΓL1_has_name_eq_ro ro hnd) (sfCanonΓL1_has_level_eq_ro ro hnd)
          (sfCanonΓL1_has_level_list_eq_ro ro hnd) (sfCanonΓL1_has_expr_hash ro hnd)
          (sfCanonΓL1_has_pset_init ro hnd) (sfCanonΓL1_has_pset_destroy ro hnd)
          (sfCanonΓL1_has_pset_contains ro hnd) (sfCanonΓL1_has_pset_insert_strong ro hnd)
          rt pool a b m Q _ hs)
  have hQ2 : List.Sublist [lk_expr_eq_core, lk_expr_eqv] lkExprEq_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_eq_core" || f.name == "lk_expr_eqv") rfl
  have hCore2 : List.Sublist ([lk_expr_eq_core] ++ [lk_expr_eqv]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ2
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_expr_eq_core]) (f := lk_expr_eqv)
    (lkCore_sub_rtCoreEnv_d2 hCore2) (by t_kernel_rfl) lk_expr_eqv_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (by
      rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q hs
      dsimp [lk_expr_eqv]; unfold Func.wp lk_expr_eqv_body
      apply wp_call_of_spec; apply hCoreHas; dsimp only [vals, Arg.val]; exact ⟨rfl, hs⟩)

end

#assert_std3 LkLevelNoMax
#assert_std3 LkExprQuotShapeP
#assert_std3 LkExprQuotShape
#assert_std3 UpLevelAt
#assert_std3 UpLevelListAt
#assert_std3 lkLevelEqRoSpec
#assert_std3 lkLevelListEqRoSpec
#assert_std3 lkExprEqvQuotSafeSpec
#assert_std3 lkExprEqvQuotSafeSpec_mono
#assert_std3 sfCanonΓL1_has_pset_insert_strong
#assert_std3 lk_expr_eq_core_quotSafe_wp
#assert_std3 sfCanonΓL1_has_expr_eqv_quotSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeEqv
