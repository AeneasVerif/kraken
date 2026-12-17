/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SglGen
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.SglGenAndGroup`: Group Dispatcher WP Proof (`<= std3`)

Re-exports `bwen_ds_sgl_gen_eval_wp` from `SglGen` and proves `bwen_ds_group_eval_wp`
(`bwen_dual_shard.h`) cleanly under `std3` with default heartbeats.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGenAndGroup

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

public abbrev bwen_ds_sgl_gen_eval_wp := SglGen.bwen_ds_sgl_gen_eval_wp

/-! ## 1. Pure Arithmetic, BlockKind, & `BwenDsOutMem` Framing Helpers -/

private def DsGrpPost (probPtr g betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
    (out0 : BwenDsOutStruct) (ab0 : DsAuxBufs) (R : Mem 64 → Prop)
    (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
    DsOutMetaEq out' out0 →
    ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
    ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
    ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
    (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
    (ok = true →
      (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
        ValidatedColMeta pb c ∧ ValidatedColX pb ps.n.toNat c ∧
        ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
      ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
        let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
        let v : RVec P.p := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))
        f64IsFinite out'.partial_conj_hi = true ∧ f64IsFinite out'.partial_reg_hi = true ∧
        P.BlockConjBound ⟨g.toNat, hg⟩ v (f64ValRat out'.partial_conj_hi) ∧
        ∃ s_g : Rat, 0 ≤ s_g ∧
          rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
          P.blockPen ⟨g.toNat, hg⟩ β s_g ≤ f64ValRat out'.partial_reg_hi) →
    Q (ok, ()) m'

private theorem wp_bind_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hm : P m) (h : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m :=
  h m hm

private theorem bv64_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

private theorem bv64_inc_of_lt_58 {j : BitVec 64} {p : Nat} (hj : j.toNat < p) (hp58 : p < 2 ^ 58) :
    (j + 1).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt hj (Nat.lt_trans hp58 (by decide)))

private theorem bv32_zext64_toNat (x : BitVec 32) : (BitVec.zeroExtend 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem le_two_of_decodeBlockKind_isSome {k : Nat}
    (h : (decodeBlockKind k).isSome = true) : k ≤ 2 := by
  dsimp only [decodeBlockKind] at h
  match k with
  | 0 => exact Nat.zero_le 2
  | 1 => exact Nat.le_succ 1
  | 2 => exact Nat.le_refl 2
  | _ + 3 => cases h

private theorem eq_two_of_le_two_ne {k : Nat} (hle : k ≤ 2) (h0 : k ≠ 0) (h1 : k ≠ 1) : k = 2 := by
  match k with
  | 0 => exact absurd rfl h0
  | 1 => exact absurd rfl h1
  | 2 => rfl
  | n + 3 =>
    exact absurd hle (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 n)))

private theorem val_grp_kind_of_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : Nat} {k : BlockKind}
    (hVal : ValidatedProb ps pb P) (hng0 : ps.nGroups ≠ 0#64) (hg : g < P.effNg)
    (hk : decodeBlockKind (pb.gKindWs.getD g 0#32).toNat = some k) :
    P.gKind ⟨g, hg⟩ = k := by
  have h :=
    ((hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hVal.2.2.1 ▸ bv64_pos_of_ne0 hng0)).2 ⟨g, hg⟩).1
  rw [hk] at h; exact Option.some.inj h.symm

private theorem val_grp_weight_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : Nat} (hVal : ValidatedProb ps pb P) (hng0 : ps.nGroups ≠ 0#64) (hg : g < P.effNg) :
    f64ValRat (pb.gWws.getD g 0#64) = P.gWeight ⟨g, hg⟩ :=
  ((hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hVal.2.2.1 ▸ bv64_pos_of_ne0 hng0)).2 ⟨g, hg⟩).2.2

private theorem rat_add_le_trans {a b x y z : Rat}
    (h1 : a ≤ x) (h2 : b ≤ y) (h3 : x + y ≤ z) : a + b ≤ z :=
  Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)) h3

private theorem rat_zero_le_add_one {s : Rat} (hs : 0 ≤ s) : 0 ≤ s + 1 := by
  have h : 0 + (1 : Rat) ≤ s + 1 := Rat.add_le_add_right.mpr hs
  rw [Rat.zero_add] at h
  exact Rat.le_trans (by decide : (0 : Rat) ≤ 1) h

private theorem rat_le_ratSq_add_one {s : Rat} (hs : 0 ≤ s) : s ≤ ratSq (s + 1) := by
  have hmul : 0 ≤ s * (s + 1) := Rat.mul_nonneg hs (rat_zero_le_add_one hs)
  have h1 : s ≤ s * (s + 1) + s := by
    have h := Rat.add_le_add_right (c := s).mpr hmul
    rwa [Rat.zero_add] at h
  have h2 : s * (s + 1) + s ≤ s * (s + 1) + (s + 1) := by
    have h : s + (0 : Rat) ≤ s + 1 := Rat.add_le_add_left.mpr (by decide)
    rw [Rat.add_zero] at h
    exact Rat.add_le_add_left.mpr h
  have heq : ratSq (s + 1) = s * (s + 1) + (s + 1) := by
    dsimp only [ratSq]; rw [Rat.add_mul, Rat.one_mul]
  rw [heq]; exact Rat.le_trans h1 h2

private theorem blockPen_eq_base_of_bwen_or_zero (P : UnifiedProb) (g : Fin P.effNg)
    (β : RVec P.p) (s : Rat) (h : P.gKind g = .bwen ∨ P.gWeight g = 0) :
    P.blockPen g β s = rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) := by
  dsimp only [UnifiedProb.blockPen]
  rcases h with hk | hw
  · rw [hk]
  · cases P.gKind g
    · rfl
    · rw [hw, Rat.div_def, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
    · rw [hw, Rat.zero_mul, Rat.add_zero]

private def DsOutRest (p : BitVec 64) (s : BwenDsOutStruct) : Mem 64 → Prop :=
  array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
    s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi] ⋆
  array64 (p + 88#64) [s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn,
    s.pScreenOut, s.screenBase, s.certified]

private theorem bwenDsOutMem_split_reg_err (p : BitVec 64) (s : BwenDsOutStruct) :
    BwenDsOutMem p s =
      (cell64 (p + 80#64) s.partial_reg_hi ⋆ cell64 (p + 152#64) s.screenedCount ⋆
        cell64 (p + 160#64) s.errCode ⋆ Shield (DsOutRest p s)) := by
  let a0 := [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
    s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi]
  let a1 := [s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn,
    s.pScreenOut, s.screenBase, s.certified]
  let tail := a1 ++ [s.screenedCount, s.errCode]
  have h1 := array64_append p a0 ([s.partial_reg_hi] ++ tail)
  have h2 := array64_append (p + 80#64) [s.partial_reg_hi] tail
  have h3 := array64_append (p + 88#64) a1 [s.screenedCount, s.errCode]
  change array64 p (a0 ++ ([s.partial_reg_hi] ++ tail)) = _
  rw [h1]
  change (array64 p a0 ⋆ array64 (p + 80#64) ([s.partial_reg_hi] ++ tail)) = _
  rw [h2, BitVec.add_assoc]
  change (array64 p a0 ⋆ ((cell64 (p + 80#64) s.partial_reg_hi ⋆ emp) ⋆
    array64 (p + 88#64) (a1 ++ [s.screenedCount, s.errCode]))) = _
  rw [h3, BitVec.add_assoc]
  change (array64 p a0 ⋆ ((cell64 (p + 80#64) s.partial_reg_hi ⋆ emp) ⋆
    (array64 (p + 88#64) a1 ⋆
      (cell64 (p + 152#64) s.screenedCount ⋆ (cell64 (p + 152#64 + 8#64) s.errCode ⋆ emp))))) = _
  rw [BitVec.add_assoc, sep_emp, sep_emp]
  fperm [Shield, DsOutRest]

private theorem sgl_fail_err {Q : Post [.bool]}
    {probPtr g betaPtr thetaPtr outPtr code : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {m' : Mem 64}
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hm' : (array64 betaPtr betaWs ⋆
      cell64 (outPtr + 80#64) out0.partial_reg_hi ⋆
      cell64 (outPtr + 152#64) out0.screenedCount ⋆
      cell64 (outPtr + 160#64) code ⋆
      Shield (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        DsOutRest outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R)) m')
    (hQ : DsGrpPost probPtr g betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q) :
    Q (false, ()) m' := by
  let outE : BwenDsOutStruct := { out0 with errCode := code }
  refine hQ false outE ab0 m' (dsOutMetaEq_refl out0) hs4L0 ha2L0 rfl rfl rfl rfl ?_
    (fun h => nomatch h)
  rw [bwenDsOutMem_split_reg_err outPtr outE,
    show DsOutRest outPtr outE = DsOutRest outPtr out0 from rfl,
    show DsAuxMem outE ab0 = DsAuxMem out0 ab0 from rfl]
  exact fperm% [Shield] hm'

/-! ## 2. Shared BWEN-Slice & Group-SGL Sub-WPs -/

private theorem wp_bwen_slice_dispatch {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g g0Bv g1Bv betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hm : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hscr0 : out0.pScreenOut = 0#64)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat)
    (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Le1 : g0Bv.toNat ≤ g1Bv.toNat) (hg1LeP : g1Bv.toNat ≤ ps.p.toNat)
    (hCond : ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
      P.gKind ⟨g.toNat, hg⟩ = .bwen ∨ P.gWeight ⟨g.toNat, hg⟩ = 0)
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hQ : DsGrpPost probPtr g betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [.bool])
      "bwen_ds_bwen_slice_eval"
      (Arg.var probPtr, Arg.var g0Bv, Arg.var g1Bv, Arg.var betaPtr, Arg.var thetaPtr,
        Arg.var outPtr, ())
      fun p => Expr.ret (Arg.var p.fst, ())) mem := by
  refine head_wp_call (vs := (probPtr, g0Bv, g1Bv, betaPtr, thetaPtr, outPtr, ())) rfl
    (hBwenSlice (probPtr, g0Bv, g1Bv, betaPtr, thetaPtr, outPtr, ()) mem _ X
      ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL,
       hg0Le1, hg1LeP, hs4L0, ha2L0, hCacheL, fun hne => absurd hscr0 hne,
       fun ok out' ab' m' hme hs4' ha2' hv1' hv2' hcn' _ hm' hok => ?_⟩)
  refine head_wp_ret rfl ?_
  have hm'0 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr out' ⋆ DsAuxMem out' { ab' with scrBs := ab0.scrBs } ⋆ R) m' := by
    have h0' : out'.pScreenOut = 0#64 := hme.2.2.2.2.2.2.2.2.1.trans hscr0
    dsimp only [DsAuxMem] at hm' ⊢; simp only [h0', ↓reduceIte] at hm' ⊢; exact hm'
  refine hQ ok out' { ab' with scrBs := ab0.scrBs } m' hme hs4' ha2' hv1' hv2' hcn' rfl hm'0
    fun hokT => ?_
  obtain ⟨_, _, hCols, hSlice⟩ := hok hokT
  refine ⟨fun c hc1 hc2 => hCols c (hg0N.symm ▸ hc1) (hg1N.symm ▸ hc2), fun P hVal hg => ?_⟩
  obtain ⟨hconjF, hregF, ⟨cVec, hbdC, hsumC⟩, hregB⟩ := hSlice P hVal
  have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
  have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
  rw [hg0N, hg1N, hg0Eq, hg1Eq] at hregB hsumC hbdC
  have hcb := blockConjBound_mono
    (P.blockConj_bwen ⟨g.toNat, hg⟩ _ cVec (hCond P hVal hg) hbdC) hsumC
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let s : Rat := rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c))
  have hsqNN : 0 ≤ s :=
    rangeSum_nonneg (p := P.p) (g0 := P.g0 ⟨g.toNat, hg⟩) (g1 := P.g1 ⟨g.toNat, hg⟩)
      (f := fun c => ratSq (β c)) (fun c _ _ => ratSq_nonneg (β c))
  refine ⟨hconjF, hregF, hcb, s + 1, rat_zero_le_add_one hsqNN, rat_le_ratSq_add_one hsqNN, ?_⟩
  rw [blockPen_eq_base_of_bwen_or_zero P ⟨g.toNat, hg⟩ β (s + 1) (hCond P hVal hg)]
  exact hregB

private c0_subexpr! dsGrpSglSub from bwen_ds_group_eval_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private theorem ds_grp_sgl_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr gwW g0Bv g1Bv : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec)
    (hCoordReg : Γ.Has "bwen_ds_coord_reg_hi" bwenDsCoordRegHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hSglPure : Γ.Has "bwen_ds_sgl_pure_eval" bwenDsSglPureEvalSpec)
    (hSglGen : Γ.Has "bwen_ds_sgl_gen_eval" bwenDsSglGenEvalSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hgLt : g.toNat < psEffNg ps) (hng0 : ps.nGroups ≠ 0#64)
    (hkd2 : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl)
    (hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true)
    (hgwNN : 0 ≤ f64ValRat (pb.gWws.getD g.toNat 0#64))
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hm : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem)
    (hQ : DsGrpPost probPtr g betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q) :
    wp Γ Q X (dsGrpSglSub probPtr g betaPtr thetaPtr outPtr gwW g0Bv g1Bv) mem := by
  dsimp only [dsGrpSglSub]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hpM (by decide)
  have hmS : (array64 betaPtr betaWs ⋆
      cell64 (outPtr + 80#64) out0.partial_reg_hi ⋆
      cell64 (outPtr + 152#64) out0.screenedCount ⋆
      cell64 (outPtr + 160#64) out0.errCode ⋆
      Shield (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        DsOutRest outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R)) mem := by
    rw [bwenDsOutMem_split_reg_err outPtr out0] at hm
    exact fperm% [Shield] hm
  clear hm
  refine wp_loop_inv_same (ts := [f64, f64, f64, i64])
    (fun (regHi, l2sqHi, _bn2, j, ()) =>
      g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat ∧
      (∀ c : Nat, g0Bv.toNat ≤ c → c < j.toNat →
        ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
      (f64IsFinite regHi = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          rangeSum (p := P.p) g0Bv.toNat j.toNat
            (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regHi) ∧
      (f64IsFinite l2sqHi = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          rangeSum (p := P.p) g0Bv.toNat j.toNat
            (fun c => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat l2sqHi))
    (fun (_, _, _, j, ()) => g1Bv.toNat - j.toNat)
    (fun Jl hJl => head_wp_jump rfl rfl (hJl (0, 0, 0, g0Bv, ())
      ⟨Nat.le_refl _, Nat.le_of_lt hg0Lt1', fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
       fun _ _ _ => by rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl,
       fun _ _ _ => by rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl⟩))
    (fun Jl xs hinvL ihL => ?_)
  rcases xs with ⟨regHi, l2sqHi, bn2, j, ⟨⟩⟩
  rcases hinvL with ⟨hjLo, hjHi, hColsL, hRegL, hL2L⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : j.toNat < g1Bv.toNat := by assumption
        have hjLtP : j.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjLt hg1LeP'
        have hjLtB : j.toNat < betaWs.length := hbetaL.symm ▸ hjLtP
        have hbjEq : betaWs[j.toNat]'hjLtB = betaWs.getD j.toNat 0#64 :=
          getElem_eq_getD betaWs 0#64 hjLtB rfl
        refine head_wp_call (vs := (probPtr, j, betaWs[j.toNat]'hjLtB, ())) rfl
          (hValCol (probPtr, j, betaWs[j.toNat]'hjLtB, ()) mem _ X ⟨ps, pb, _,
            fperm% [Shield] hmS, hMeta, hjLtP, fun okV hokV => ?_⟩)
        cases okV
        · refine head_wp_jnz rfl (fun h => nomatch h) fun _ => ?_
          sym => fsteps_nogrp; tactic => exact sgl_fail_err hs4L0 ha2L0 (by fperm) hQ
        · refine head_wp_jnz rfl (fun _ => ?_) fun h => nomatch h
          have ⟨hColM, hColB⟩ := hokV rfl
          rw [hbjEq] at hColB
          refine head_wp_call (vs := (probPtr, j, betaWs[j.toNat]'hjLtB, ())) rfl
            (hCoordReg (probPtr, j, betaWs[j.toNat]'hjLtB, ()) mem _ X ⟨ps, pb, _,
              fperm% [Shield] hmS, hMeta, hjLtP, hColM, hbjEq.symm ▸ hColB.1, fun cr hcr => ?_⟩)
          refine head_wp_call rfl (hAddHi (regHi, cr, ()) mem _ X fun regNext hRegNext => ?_)
          refine head_wp_call rfl
            (hMulHi (betaWs[j.toNat]'hjLtB, betaWs[j.toNat]'hjLtB, ()) mem _ X
              fun b2Hi hB2Hi => ?_)
          refine head_wp_call rfl (hAddHi (l2sqHi, b2Hi, ()) mem _ X fun l2Next hL2Next => ?_)
          sym =>
            fsteps_nogrp
            · tactic =>
                have hj1 := bv64_inc_of_lt_58 hjLtP hp58
                exact hj1 ▸ Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)
            · tactic =>
                have hj1 := bv64_inc_of_lt_58 hjLtP hp58
                refine ⟨hj1 ▸ Nat.le_succ_of_le hjLo, hj1 ▸ hjLt, fun c hc1 hc2 => ?_,
                  fun hRN P hVal => ?_, fun hLN P hVal => ?_⟩
                · rw [hj1] at hc2
                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc2) with hlt | rfl
                  · exact hColsL c hc1 hlt
                  · exact ⟨hColM, hColB⟩
                · obtain ⟨hregF, hcrF, haddLe⟩ := hRegNext hRN
                  have hjLtPp : j.toNat < P.p := hVal.2.1 ▸ hjLtP
                  have hStep := hcr hcrF P hVal hjLtPp
                  rw [hbjEq] at hStep
                  rw [hj1, rangeSum_step (p := P.p) hjLo hjLtPp]
                  exact rat_add_le_trans (hRegL hregF P hVal) hStep haddLe
                · obtain ⟨hl2F, hb2F, haddLe⟩ := hL2Next hLN
                  obtain ⟨_, _, hmulLe⟩ := hB2Hi hb2F
                  have hjLtPp : j.toNat < P.p := hVal.2.1 ▸ hjLtP
                  rw [hj1, rangeSum_step (p := P.p) hjLo hjLtPp]
                  rw [hbjEq] at hmulLe
                  exact rat_add_le_trans (hL2L hl2F P hVal) hmulLe haddLe
    · -- Exit loop: `reg_hi += gw * sqrt_hi(l2sq_hi)`, store `partial_reg_hi`, call pure/gen
      ftactic =>
        have hjEq : j.toNat = g1Bv.toNat :=
          Nat.le_antisymm hjHi (Nat.not_lt.mp (by assumption))
        refine head_wp_call rfl (hSqrtHi (l2sqHi, ()) mem _ X fun l2Norm hL2Norm => ?_)
        refine head_wp_call rfl (hMulHi (gwW, l2Norm, ()) mem _ X fun gwL2 hGwL2 => ?_)
        refine head_wp_call rfl (hAddHi (regHi, gwL2, ()) mem _ X fun regTot hRegTot => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hregTotF : f64IsFinite regTot = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hAllCols : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
                  ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64) :=
                fun c hc1 hc2 => hColsL c hc1 (hjEq.symm ▸ hc2)
              have hRegTotBd : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                ∀ hg : g.toNat < P.effNg,
                  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
                  ∃ s_g : Rat, 0 ≤ s_g ∧
                    rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) ≤
                      ratSq s_g ∧
                    P.blockPen ⟨g.toNat, hg⟩ β s_g ≤ f64ValRat regTot := by
                intro P hVal hg
                obtain ⟨hregF, hgwL2F, haddLe⟩ := hRegTot hregTotF
                obtain ⟨_, hl2NF, hmulLe⟩ := hGwL2 hgwL2F
                obtain ⟨hl2sqF, _, hl2NN, hl2Sq⟩ := hL2Norm hl2NF
                have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                have hkdP : P.gKind ⟨g.toNat, hg⟩ = .groupSgl :=
                  val_grp_kind_of_eq hVal hng0 hg (hkd2 ▸ rfl)
                have hgwP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ :=
                  hgwEq ▸ val_grp_weight_eq hVal hng0 hg
                have hbase := hRegL hregF P hVal
                have hl2b := hL2L hl2sqF P hVal
                rw [hjEq, hg0N, hg1N, hg0Eq, hg1Eq] at hbase hl2b
                rw [hgwP] at hmulLe
                refine ⟨f64ValRat l2Norm, hl2NN, Rat.le_trans hl2b hl2Sq, ?_⟩
                dsimp only [UnifiedProb.blockPen]; rw [hkdP]
                exact rat_add_le_trans hbase hmulLe haddLe
              let out1 : BwenDsOutStruct :=
                { out0 with partial_reg_hi := regTot, screenedCount := 0#64 }
              refine wp_bind_mem (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out1 ⋆ DsAuxMem out1 ab0 ⋆ R)
                (by rw [bwenDsOutMem_split_reg_err outPtr out1,
                      show DsOutRest outPtr out1 = DsOutRest outPtr out0 from rfl,
                      show DsAuxMem out1 ab0 = DsAuxMem out0 ab0 from rfl]
                    dsimp only [out1]
                    fperm [Shield])
                fun m1 hm1 => ?_
              refine head_wp_call (vs := (probPtr, g0Bv, g1Bv, ())) rfl
                (hPure (probPtr, g0Bv, g1Bv, ()) m1 _ X ⟨ps, pb, _,
                  fperm% hm1, hMeta, Nat.le_of_lt hg0Lt1', hg1LeP', fun isPure _ => ?_⟩)
              cases isPure
              · -- `bwen_ds_sgl_gen_eval`
                refine head_wp_jnz rfl (fun h => nomatch h) fun _ => ?_
                refine head_wp_call (vs := (probPtr, g, betaPtr, thetaPtr, bn2, outPtr, ())) rfl
                  (hSglGen (probPtr, g, betaPtr, thetaPtr, bn2, outPtr, ()) m1 _ X
                    ⟨ps, pb, betaWs, thetaWs, out1, ab0, R, hm1, hMeta, hCtx, hbetaL,
                     hgLt, hng0, hkd2,
                     fun c hc1 hc2 => hAllCols c (hg0N.symm ▸ hc1) (hg1N.symm ▸ hc2),
                     hs4L0, ha2L0, hCacheL,
                     fun ok out2 ab2 m2 hme2 hreg2 hs4' ha2' hv1' hv2' hcn' hscr' hm2 hok => by
                       refine head_wp_ret rfl
                         (hQ ok out2 ab2 m2 hme2 hs4' ha2' hv1' hv2' hcn' hscr' hm2
                           fun hokT => ?_)
                       obtain ⟨hconjF, hX, hBlk⟩ := hok hokT
                       refine ⟨fun c hc1 hc2 =>
                         let h1 := hAllCols c (hg0N.symm ▸ hc1) (hg1N.symm ▸ hc2)
                         ⟨h1.1, hX c hc1 hc2, h1.2⟩, fun P hVal hg => ?_⟩
                       exact ⟨hconjF, hreg2.symm ▸ hregTotF, hBlk P hVal hg,
                         hreg2.symm ▸ hRegTotBd P hVal hg⟩⟩)
              · -- `bwen_ds_sgl_pure_eval`
                refine head_wp_jnz rfl (fun _ => ?_) fun h => nomatch h
                refine head_wp_call (vs := (probPtr, g0Bv, g1Bv, gwW, thetaPtr, outPtr, ())) rfl
                  (hSglPure (probPtr, g0Bv, g1Bv, gwW, thetaPtr, outPtr, ()) m1 _ X
                    ⟨ps, pb, thetaWs, out1, ab0, array64 betaPtr betaWs ⋆ R,
                     fperm% hm1, hMeta, hCtx, hg0Lt1', hg1LeP',
                     fun c hc1 hc2 => (hAllCols c hc1 hc2).1, hgwEq ▸ hgwF, hgwEq ▸ hgwNN,
                     hs4L0, ha2L0, hCacheL,
                     fun ok out2 ab2 m2 hme2 hreg2 hs4' ha2' hv1' hv2' hcn' hscr' hm2 hok => by
                       refine head_wp_ret rfl
                         (hQ ok out2 ab2 m2 hme2 hs4' ha2' hv1' hv2' hcn' hscr'
                           (fperm% hm2) fun hokT => ?_)
                       obtain ⟨hconj0, hX, hBlk⟩ := hok hokT
                       refine ⟨fun c hc1 hc2 =>
                         let h1 := hAllCols c (hg0N.symm ▸ hc1) (hg1N.symm ▸ hc2)
                         ⟨h1.1, hX c (hg0N.symm ▸ hc1) (hg1N.symm ▸ hc2), h1.2⟩,
                         fun P hVal hg => ?_⟩
                       have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                       have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                       have hkdP : P.gKind ⟨g.toNat, hg⟩ = .groupSgl :=
                         val_grp_kind_of_eq hVal hng0 hg (hkd2 ▸ rfl)
                       have hgwP : P.gWeight ⟨g.toNat, hg⟩ = f64ValRat gwW :=
                         (hgwEq ▸ val_grp_weight_eq hVal hng0 hg).symm
                       refine ⟨by rw [hconj0]; exact f64IsFinite_zero,
                         hreg2.symm ▸ hregTotF, ?_, hreg2.symm ▸ hRegTotBd P hVal hg⟩
                       rw [hconj0, f64ValRat_zero]
                       exact hBlk P hVal ⟨g.toNat, hg⟩ (hg0Eq.symm.trans hg0N.symm)
                         (hg1Eq.symm.trans hg1N.symm) hkdP hgwP⟩)
          · tactic => exact sgl_fail_err hs4L0 ha2L0 (by fperm) hQ

/-! ## 3. `bwen_ds_group_eval_wp` -/

public theorem bwen_ds_group_eval_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec)
    (hCoordReg : Γ.Has "bwen_ds_coord_reg_hi" bwenDsCoordRegHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hElitist : Γ.Has "bwen_ds_elitist_group_eval" bwenDsElitistGroupEvalSpec)
    (hSglPure : Γ.Has "bwen_ds_sgl_pure_eval" bwenDsSglPureEvalSpec)
    (hSglGen : Γ.Has "bwen_ds_sgl_gen_eval" bwenDsSglGenEvalSpec) :
    ∀ xs m Q X, bwenDsGroupEvalSpec xs m Q X →
      Func.wp Γ bwen_ds_group_eval_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL, hgLt, hscr0,
     hs4L0, ha2L0, hCacheL, hQ⟩
  dsimp only [Func.wp, bwen_ds_group_eval_body]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hpM (by decide)
  by_cases hng0 : ps.nGroups = 0#64
  · have hng0Nat : ps.nGroups.toNat = 0 := hng0 ▸ rfl
    have hstart : (0#64 : BitVec 64).toNat = psGrpStart ps pb g.toNat := by
      dsimp only [psGrpStart]; rw [hng0Nat]; rfl
    have hend : ps.p.toNat = psGrpEnd ps pb g.toNat := by
      dsimp only [psGrpEnd]; rw [hng0Nat]; rfl
    have hCall := wp_bwen_slice_dispatch (X := X) hBwenSlice hm hMeta hCtx hbetaL hscr0 hstart hend
      (Nat.zero_le _) (Nat.le_refl _)
      (fun P hVal hg => Or.inl
        ((hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (hVal.2.2.1 ▸ hng0Nat)).2.2 ⟨g.toNat, hg⟩).1)
      hs4L0 ha2L0 hCacheL hQ
    obtain ⟨R', hmHdr⟩ := probMem_view_hdr
      (F := array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) (fperm% hm)
    clear hm
    sym => fsteps; ftactic => exact hCall
  · -- `ps.nGroups ≠ 0#64`
    have hngPos : 0 < ps.nGroups.toNat := bv64_pos_of_ne0 hng0
    have hF0 : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (Nat.ne_of_gt hngPos)
    have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hngPos
    have hgLtN : g.toNat < ps.nGroups.toNat := by
      dsimp only [psEffNg] at hgLt; simp only [hF0, Bool.false_eq_true, ↓reduceIte] at hgLt
      exact hgLt
    have hgpL := hG.2.2.2.1; have hgkL := hG.2.2.2.2.1; have hgwL := hG.2.2.2.2.2.1
    have hgInfo := hG.2.2.2.2.2.2.2.2 ⟨g.toNat, hgLtN⟩
    have hg0Lt1 := hgInfo.1; have hg1LeP := hgInfo.2.1
    have hkdLe2 : (pb.gKindWs.getD g.toNat 0#32).toNat ≤ 2 :=
      le_two_of_decodeBlockKind_isSome hgInfo.2.2.1
    have hgwF := hgInfo.2.2.2.1; have hgwNN := hgInfo.2.2.2.2
    have hgp0 : g.toNat < pb.gPtrWs.length := hgpL.symm ▸ Nat.lt_succ_of_lt hgLtN
    have hgp1 : g.toNat + 1 < pb.gPtrWs.length := hgpL.symm ▸ Nat.succ_lt_succ hgLtN
    have hgwB : g.toNat < pb.gWws.length := hgwL.symm ▸ hgLtN
    have hgkB : g.toNat < pb.gKindWs.length := hgkL.symm ▸ hgLtN
    let g0Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat]'hgp0)
    let g1Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat + 1]'hgp1)
    let gwW := pb.gWws[g.toNat]'hgwB
    let kdW := pb.gKindWs[g.toNat]'hgkB
    have hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat := by
      dsimp only [g0Bv, psGrpStart]; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
      rw [bv32_zext64_toNat, getElem_eq_getD _ 0#32 hgp0 rfl]
    have hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat := by
      dsimp only [g1Bv, psGrpEnd]; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
      rw [bv32_zext64_toNat, getElem_eq_getD _ 0#32 hgp1 rfl]
    have hg0Lt1' : g0Bv.toNat < g1Bv.toNat := by
      rw [hg0N, hg1N]; dsimp only [psGrpStart, psGrpEnd]
      simp only [hF0, Bool.false_eq_true, ↓reduceIte]; exact hg0Lt1
    have hg1LeP' : g1Bv.toNat ≤ ps.p.toNat := by
      rw [hg1N]; dsimp only [psGrpEnd]; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
      exact hg1LeP
    have hgwEq : gwW = pb.gWws.getD g.toNat 0#64 := getElem_eq_getD _ 0#64 hgwB rfl
    have hkdEq : kdW = pb.gKindWs.getD g.toNat 0#32 := getElem_eq_getD _ 0#32 hgkB rfl
    -- Pre-build all 3 dispatch continuations on packed `hm`, then step header reads on `hmGrp`!
    have hBwenDispatch : (kdW = 0#32 ∨ f64ValRat gwW = 0) →
        wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [.bool])
          "bwen_ds_bwen_slice_eval"
          (Arg.var probPtr, Arg.var g0Bv, Arg.var g1Bv, Arg.var betaPtr, Arg.var thetaPtr,
            Arg.var outPtr, ())
          fun p => Expr.ret (Arg.var p.fst, ())) mem := fun hCond =>
      wp_bwen_slice_dispatch hBwenSlice hm hMeta hCtx hbetaL hscr0 hg0N hg1N
        (Nat.le_of_lt hg0Lt1') hg1LeP'
        (fun P hVal hg => by
          rcases hCond with hkd0 | hgw0
          · exact Or.inl (val_grp_kind_of_eq hVal hng0 hg (by rw [← hkdEq, hkd0]; rfl))
          · exact Or.inr ((hgwEq ▸ val_grp_weight_eq hVal hng0 hg).symm.trans hgw0))
        hs4L0 ha2L0 hCacheL hQ
    have hElitistDispatch : fcmpLeaf .eq .d gwW 0#64 = false → kdW = 1#32 →
        wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [.bool])
          "bwen_ds_elitist_group_eval"
          (Arg.var probPtr, Arg.var g, Arg.var betaPtr, Arg.var thetaPtr, Arg.var outPtr, ())
          fun p => Expr.ret (Arg.var p.fst, ())) mem := fun hgwNe hkd1Eq => by
      have hgwPos : 0 < f64ValRat (pb.gWws.getD g.toNat 0#64) :=
        Rat.lt_of_le_of_ne hgwNN fun h0 =>
          Bool.false_ne_true (hgwNe.symm.trans (hgwEq ▸ (fcmpLeaf_eq_zero_iff hgwF).mpr h0.symm))
      have hkd1 : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindElitist := by
        rw [← hkdEq, hkd1Eq]; rfl
      exact head_wp_call (vs := (probPtr, g, betaPtr, thetaPtr, outPtr, ())) rfl
        (hElitist (probPtr, g, betaPtr, thetaPtr, outPtr, ()) mem _ X
          ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL,
           hgLt, hng0, hkd1, hgwPos, hs4L0, ha2L0, hCacheL,
           fun ok out' ab' m' hme hs4' ha2' hv1' hv2' hcn' hscr' hm' hok =>
             head_wp_ret rfl (hQ ok out' ab' m' hme hs4' ha2' hv1' hv2' hcn' hscr' hm' hok)⟩)
    have hSglDispatch : kdW ≠ 0 → kdW ≠ 1 →
        wp Γ Q X (dsGrpSglSub probPtr g betaPtr thetaPtr outPtr gwW g0Bv g1Bv) mem :=
      fun hne0 hne1 =>
        let hkd2 : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl :=
          eq_two_of_le_two_ne hkdLe2
            (fun h0 => hne0 (BitVec.eq_of_toNat_eq (hkdEq ▸ h0)))
            (fun h1 => hne1 (BitVec.eq_of_toNat_eq (hkdEq ▸ h1)))
        ds_grp_sgl_wp hAddHi hMulHi hSqrtHi hValCol hCoordReg hPure hSglPure hSglGen
          hMeta hCtx hbetaL hgLt hng0 hkd2 hgwF hgwNN hgwEq hg0N hg1N hg0Lt1' hg1LeP'
          hs4L0 ha2L0 hCacheL hm hQ
    obtain ⟨R', hmGrp⟩ := probMem_view_grp_pos
      (F := array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) (fperm% hm) hng0
    clear hm
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i32]) (fun (v, ()) m' => m' = mem ∧ v = kdW)
          (fun _ (v, ()) m' ⟨hm', hv⟩ => by
            subst m'; subst v
            refine wp_join_group (ts := [f64]) (fun (v, ()) m' => m' = mem ∧ v = gwW)
              (fun _ (v, ()) m' ⟨hm', hv⟩ => by
                subst m'; subst v
                refine wp_join_group (ts := [i64]) (fun (v, ()) m' => m' = mem ∧ v = g0Bv)
                  (fun _ (v, ()) m' ⟨hm', hv⟩ => by
                    subst m'; subst v
                    refine wp_join_group (ts := [i64]) (fun (v, ()) m' => m' = mem ∧ v = g1Bv)
                      (fun _ (v, ()) m' ⟨hm', hv⟩ => by
                        subst m'; subst v
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := []) (fun _ m' => m' = mem ∧
                              (kdW = 0#32 ∨ f64ValRat gwW = 0))
                              (fun _ _ m' ⟨hm', hCond⟩ => by subst m'; exact hBwenDispatch hCond)
                              (fun Jbw hJbw => by
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact ⟨rfl, Or.inl (by assumption)⟩
                                  · tactic =>
                                      exact ⟨rfl, Or.inr
                                        ((fcmpLeaf_eq_zero_iff (hgwEq ▸ hgwF)).mp (by assumption))⟩
                                  · ftactic =>
                                      exact hElitistDispatch (by assumption) (by assumption)
                                  · ftactic =>
                                      have hne0 : kdW ≠ 0 := by assumption
                                      have hne1 : kdW ≠ 1 := by assumption
                                      fsplit_wp (hSglDispatch hne0 hne1)))
                      (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
                  (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
              (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
          (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)

#assert_std3 bwen_ds_sgl_gen_eval_wp
#assert_std3 bwen_ds_group_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGenAndGroup
