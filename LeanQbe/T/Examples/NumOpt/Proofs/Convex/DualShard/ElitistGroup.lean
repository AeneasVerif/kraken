/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.ElitistGroup`: Elitist L12 Group Evaluator WP Proof (`<= std3`)

Verifies `bwen_ds_elitist_group_eval` (`bwen_dual_shard.h`) completely under the default
heartbeat budget.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ElitistGroup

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
open LeanQbe.T.FC.Index64 (bv64_add_toNat bv64_add1_toNat list_getElem_eq_getD)
open scoped LeanQbe.T.FC

/-! ## 1. Direct WP, `ElMem`, Predicates, & Arithmetic Micro-Helpers -/

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : Nat) % 2 ^ 64 = 8 from rfl, Nat.mul_comm]))

private theorem bv64_addr_idx4 (base j : BitVec 64) :
    base + j * 4#64 = base + BitVec.ofNat 64 (4 * j.toNat) :=
  congrArg (base + ·) (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mul_comm]))

private theorem nat_lt_pow58_of_dim {n : Nat} (h : n ≤ bwenMaxDim) : n < 2 ^ 58 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem nat_lt_pow64_add {a b p : Nat} (h : a + b ≤ p) (hp : p ≤ bwenMaxDim) :
    a + b < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans h hp) (by decide)

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem nat_sub_add_lt {a b c : Nat} (hc : 0 < c) (hab : a + c ≤ b) :
    b - (a + c) < b - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc) hab)
    (Nat.lt_add_of_pos_right hc)

private theorem bv64_eq_of_le_not_ult {j g1 : BitVec 64} (hle : j.toNat ≤ g1.toNat)
    (hF : decide (j.toNat < g1.toNat) = false) : j.toNat = g1.toNat :=
  Nat.le_antisymm hle (Nat.not_lt.mp (decide_eq_false_iff_not.mp hF))

private theorem ng_pos_of_ne0 {ng : BitVec 64} (hne : ng ≠ 0#64) : 0 < ng.toNat :=
  Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)

private theorem ng_beq0_false {ng : BitVec 64} (hne : ng ≠ 0#64) : (ng.toNat == 0) = false :=
  beq_false_of_ne (Nat.ne_of_gt (ng_pos_of_ne0 hne))

private theorem g_lt_ng_of_eff {ps : BwenProbStruct} {g : BitVec 64}
    (hne : ps.nGroups ≠ 0#64) (hg : g.toNat < psEffNg ps) : g.toNat < ps.nGroups.toNat := by
  dsimp only [psEffNg] at hg; simp only [ng_beq0_false hne, Bool.false_eq_true, ↓reduceIte] at hg
  exact hg

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_group_1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [t] → Expr Val Cont rs}
    {body : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t], (∀ v m', wp Γ Q X (cont (v, ())) m' → J (v, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun Js hJs => h Js.1 (fun v m' hm' => hJs.1 (v, ()) m' hm')

private def ElMem (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
    (out0 outL : BwenDsOutStruct) (abL : DsAuxBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
    BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R

private def ElAuxOk (out0 : BwenDsOutStruct) (ab0 : DsAuxBufs)
    (out' : BwenDsOutStruct) (ab' : DsAuxBufs) : Prop :=
  (DsOutMetaEq out' out0 ∧ ab'.s4Ws.length = 4 ∧ ab'.a2Ws.length = 4) ∧
  (ab'.vloWs.length = ab0.vloWs.length ∧ ab'.vhiWs.length = ab0.vhiWs.length ∧
   ab'.cnWs.length = ab0.cnWs.length ∧ ab'.scrBs = ab0.scrBs)

private def ElPureInv (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (g0 hi : Nat) (mHi : BitVec 64) : Prop :=
  ∀ (P : UnifiedProb), ValidatedProb ps pb P →
    ∀ k : Fin P.p, g0 ≤ k.val → k.val < hi →
      let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k
      v - P.lamPos k ≤ f64ValRat mHi ∧ -v - P.lamNeg k ≤ f64ValRat mHi

private def ElGenInv (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (g0 hi : Nat) (uMax h2Hi : BitVec 64) : Prop :=
  f64IsFinite h2Hi = true →
    ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      ∃ uVec cVec : RVec P.p,
        rangeSum g0 hi cVec ≤ f64ValRat h2Hi ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < hi →
          (uVec k).abs ≤ f64ValRat uMax ∧
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k - uVec k) * z ≤
              P.penCoord k z + cVec k)

private def ElRegTotInv (ps : BwenProbStruct) (pb : ProbBufs) (betaWs : List (BitVec 64))
    (g : BitVec 64) (regTot : BitVec 64) : Prop :=
  f64IsFinite regTot = true →
    ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      ∃ s_g : Rat, 0 ≤ s_g ∧
        rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
        P.blockPen ⟨g.toNat, hg⟩ β s_g ≤ f64ValRat regTot

private def ElFail (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
    (out0 : BwenDsOutStruct) (ab0 : DsAuxBufs) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ {out' : BwenDsOutStruct} {ab' : DsAuxBufs} {m' : Mem 64},
    ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 out' ab' R m' →
    ElAuxOk out0 ab0 out' ab' →
    Q (false, ()) m'

private def ElPost (probPtr g betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
    (out0 : BwenDsOutStruct) (ab0 : DsAuxBufs) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
    ElAuxOk out0 ab0 out' ab' →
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

private theorem elFail_of_post {probPtr g betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {Q : Post [.bool]}
    (hQ : ElPost probPtr g betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q) :
    ElFail probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q :=
  fun {out' ab' m'} hm' haux =>
    hQ false out' ab' m' haux
      (by dsimp only [ElMem] at hm'; rw [dsAuxMem_eq_of_meta ab' haux.1.1]; exact hm')
      Bool.noConfusion

private def ElLoop1Inv (ps : BwenProbStruct) (pb : ProbBufs) (betaWs : List (BitVec 64))
    (g0 g1 : Nat) (st : (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64)) : Prop :=
  (g0 ≤ st.2.2.toNat ∧ st.2.2.toNat ≤ g1) ∧
  (∀ c : Nat, g0 ≤ c → c < st.2.2.toNat →
    ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
  (f64IsFinite st.1.1 = true →
    ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      rangeSum g0 st.2.2.toNat
        (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat st.1.1) ∧
  (f64IsFinite st.1.2 = true →
    ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      rangeSum g0 st.2.2.toNat
        (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat st.1.2)

private def ElLoop2Inv (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
    (out0 : BwenDsOutStruct) (ab0 : DsAuxBufs) (R : Mem 64 → Prop)
    (isPure : Bool) (g0 g1 : Nat)
    (st : (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64) × (BwenDsOutStruct × DsAuxBufs))
    (mL : Mem 64) : Prop :=
  ((g0 ≤ st.1.1.toNat ∧ st.1.1.toNat ≤ g1) ∧
   (f64IsFinite st.1.2 = true ∧ 0 ≤ f64ValRat st.1.2) ∧
   (f64IsFinite st.2.1.1 = true ∧ 0 ≤ f64ValRat st.2.1.1)) ∧
  ((∀ c : Nat, g0 ≤ c → c < st.1.1.toNat → ValidatedColX pb ps.n.toNat c) ∧
   (isPure = true → ElPureInv ps pb thetaWs g0 st.1.1.toNat st.1.2) ∧
   (isPure = false → ElGenInv ps pb thetaWs g0 st.1.1.toNat st.2.1.1 st.2.1.2)) ∧
  (ElAuxOk out0 ab0 st.2.2.1 st.2.2.2 ∧
   ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 st.2.2.1 st.2.2.2 R mL)

private def ElDotInv (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
    (out0 outL : BwenDsOutStruct) (abL : DsAuxBufs) (R : Mem 64 → Prop)
    (j2N cntN : Nat) (st : List (BitVec 64) × List (BitVec 64)) (mD : Mem 64) : Prop :=
  (st.1.length = 4 ∧ st.2.length = 4) ∧
  (∀ t : Nat, t < cntN →
    DsColDotNormOk pb ps.n.toNat thetaWs (j2N + t) (st.1.getD t 0#64) (st.2.getD t 0#64)) ∧
  ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL
    { abL with s4Ws := st.1, a2Ws := st.2 } R mD

private def ElKLoopInv (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs s4N a2N : List (BitVec 64))
    (out0 : BwenDsOutStruct) (ab0 : DsAuxBufs) (R : Mem 64 → Prop)
    (isPure : Bool) (g0 j2N cntN : Nat)
    (st : (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64) × (BwenDsOutStruct × DsAuxBufs))
    (m2 : Mem 64) : Prop :=
  (st.2.1.2.toNat ≤ cntN ∧
   (f64IsFinite st.1.1 = true ∧ 0 ≤ f64ValRat st.1.1) ∧
   (f64IsFinite st.1.2 = true ∧ 0 ≤ f64ValRat st.1.2)) ∧
  ((isPure = true → ElPureInv ps pb thetaWs g0 (j2N + st.2.1.2.toNat) st.1.1) ∧
   (isPure = false → ElGenInv ps pb thetaWs g0 (j2N + st.2.1.2.toNat) st.1.2 st.2.1.1)) ∧
  (ElAuxOk out0 ab0 st.2.2.1 st.2.2.2 ∧
   (st.2.2.2.s4Ws = s4N ∧ st.2.2.2.a2Ws = a2N) ∧
   ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 st.2.2.1 st.2.2.2 R m2)

private def ElKBrInv (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (isPure : Bool) (g0 hi : Nat) (st : BitVec 64 × BitVec 64 × BitVec 64) : Prop :=
  ((f64IsFinite st.1 = true ∧ 0 ≤ f64ValRat st.1) ∧
   (f64IsFinite st.2.1 = true ∧ 0 ≤ f64ValRat st.2.1)) ∧
  ((isPure = true → ElPureInv ps pb thetaWs g0 hi st.1) ∧
   (isPure = false → ElGenInv ps pb thetaWs g0 hi st.2.1 st.2.2))

private theorem elMem_prob_tail {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m) :
    (ProbMem probPtr ps pb ⋆
      (array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R)) m := by
  dsimp only [ElMem] at hm; exact fperm% hm

private theorem elMem_out_view {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs} {R : Mem 64 → Prop} {m : Mem 64} :
    ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m ↔
    (array64 outPtr outL.toWords ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        DsAuxMem out0 abL ⋆ R)) m := by
  dsimp only [ElMem, BwenDsOutMem]; constructor <;> exact fun h => fperm% h

private theorem elMem_beta_view {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m) :
    (array64 betaPtr betaWs ⋆
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R)) m := by
  dsimp only [ElMem] at hm; exact fperm% hm

private theorem elMem_aux_view {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m) :
    (array64 out0.pS4 abL.s4Ws ⋆ array64 out0.pA2_4 abL.a2Ws ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr outL ⋆
        (if out0.pCacheVlo = 0#64 then emp
         else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
              array64 out0.pCacheCn abL.cnWs) ⋆
        (if out0.pScreenOut = 0#64 then emp else array (t := i8) out0.pScreenOut abL.scrBs) ⋆
        R)) m := by
  dsimp only [ElMem, DsAuxMem] at hm; exact fperm% hm

private theorem elMem_prob_view {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs} {R : Mem 64 → Prop} {m : Mem 64}
    (hngNe : ps.nGroups ≠ 0#64)
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m) :
    (array64 probPtr ps.toWords ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array64 ps.pGroupW pb.gWws ⋆
      (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R)) m := by
  dsimp only [ElMem, ProbMem, BwenProbMem] at hm
  simp only [hngNe, ↓reduceIte] at hm
  exact fperm% hm

private theorem wp_el_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (hngNe : ps.nGroups ≠ 0#64) (i : Nat) (v : BitVec 64)
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ps.toWords[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (fperm% (elMem_prob_view hngNe hm)), hk⟩

private theorem wp_el_ld_out_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64)
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hv : outL.toWords[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 rfl hi) (elMem_out_view.mp hm), hk⟩

private theorem wp_el_ld_out_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hv : outL.toWords[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 rfl hi) (elMem_out_view.mp hm), hk⟩

private theorem wp_el_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (j : BitVec 64)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = betaPtr + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 betaPtr j)) ▸ loadVal_array64 hj (elMem_beta_view hm), hk⟩

private theorem wp_el_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (hngNe : ps.nGroups ≠ 0#64) (j : BitVec 64)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamPos j)) ▸
      loadVal_array64 hj (fperm% (elMem_prob_view hngNe hm)), hk⟩

private theorem wp_el_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (hngNe : ps.nGroups ≠ 0#64) (j : BitVec 64)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamNeg j)) ▸
      loadVal_array64 hj (fperm% (elMem_prob_view hngNe hm)), hk⟩

private theorem wp_el_ld_gPtr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (hngNe : ps.nGroups ≠ 0#64) (j : BitVec 64)
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = ps.pGroupPtr + j * 4#64) (hj : j.toNat < pb.gPtrWs.length)
    (hk : wp Γ Q X (k (pb.gPtrWs[j.toNat]'hj)) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gPtrWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx4 ps.pGroupPtr j)) ▸
      loadVal_array (t := i32) (by decide) hj (fperm% (elMem_prob_view hngNe hm)), hk⟩

private theorem wp_el_ld_gW {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (hngNe : ps.nGroups ≠ 0#64) (j : BitVec 64)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = ps.pGroupW + j * 8#64) (hj : j.toNat < pb.gWws.length)
    (hk : wp Γ Q X (k (pb.gWws[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.gWws[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pGroupW j)) ▸
      loadVal_array64 hj (fperm% (elMem_prob_view hngNe hm)), hk⟩

private theorem wp_el_ld_s4 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (kIdx : BitVec 64)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = out0.pS4 + kIdx * 8#64) (hkLt : kIdx.toNat < abL.s4Ws.length)
    (hk : wp Γ Q X (k (abL.s4Ws[kIdx.toNat]'hkLt)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨abL.s4Ws[kIdx.toNat]'hkLt,
    (ha.trans (bv64_addr_idx8 out0.pS4 kIdx)) ▸ loadVal_array64 hkLt (fperm% (elMem_aux_view hm)),
    hk⟩

private theorem wp_el_ld_a2 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (kIdx : BitVec 64)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = out0.pA2_4 + kIdx * 8#64) (hkLt : kIdx.toNat < abL.a2Ws.length)
    (hk : wp Γ Q X (k (abL.a2Ws[kIdx.toNat]'hkLt)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨abL.a2Ws[kIdx.toNat]'hkLt,
    (ha.trans (bv64_addr_idx8 out0.pA2_4 kIdx)) ▸ loadVal_array64 hkLt (fperm% (elMem_aux_view hm)),
    hk⟩

private theorem wp_el_st_out_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL out' : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (i : Nat) {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hset : outL.toWords.set i v.val = out'.toWords)
    (hk : ∀ m', ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 out' abL R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let h := store_array64 v.val (list_lt 21 rfl hi) (elMem_out_view.mp hm)
  ⟨ha ▸ h.1, hk _ (elMem_out_view.mpr (hset ▸ ha ▸ h.2))⟩

private theorem wp_el_st_out_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL out' : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} (i : Nat) {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hset : outL.toWords.set i v.val = out'.toWords)
    (hk : ∀ m', ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 out' abL R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let h := store_array64 v.val (list_lt 21 rfl hi) (elMem_out_view.mp hm)
  ⟨ha ▸ h.1, hk _ (elMem_out_view.mpr (hset ▸ ha ▸ h.2))⟩

private theorem wp_el_st_errCode {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenDsOutStruct} {abL : DsAuxBufs}
    {R : Mem 64 → Prop} {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * 20))
    (hk : ∀ m', ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0
      { outL with errCode := v.val } abL R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  wp_el_st_out_i64 20 (out' := { outL with errCode := v.val }) hm ha (by decide) rfl hk

/-! ## 2. Pure `Rat` & Elitist Block-Conjugate Lemmas -/

private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_neg_le_zero {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_neg_le_of_neg_le {a b : Rat} (h : -a ≤ b) : -b ≤ a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_neg] at h1

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_add_le_of_le {a b c d : Rat} (h1 : a ≤ b) (h2 : b + c ≤ d) : a + c ≤ d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) h2

private theorem r_add_le_of_both {a b c d e : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (h3 : b + d ≤ e) :
    a + c ≤ e :=
  Rat.le_trans (r_add_le h1 h2) h3

private theorem r_le_add_of_nonneg_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h

private theorem r_le_add_of_nonneg_left {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  rw [Rat.add_comm]; exact r_le_add_of_nonneg_right ha

private theorem r_div_le_div_left {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  rw [Rat.div_def, Rat.div_def]
  have h1 := rat_one_div_le_one_div hb hbc
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul] at h1
  exact Rat.mul_le_mul_of_nonneg_left h1 ha

private theorem elitist_gKind_gWeight {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g gwW : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hngPos : 0 < ps.nGroups.toNat) (hKindEl : (pb.gKindWs.getD g.toNat 0#32).toNat = 1)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64) :
    P.gKind ⟨g.toNat, hg⟩ = .elitist ∧ f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
  have hG2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hVal.2.2.1 ▸ hngPos)
  have h := (hG2.2 ⟨g.toNat, hg⟩).1
  rw [hKindEl] at h; dsimp only [decodeBlockKind] at h
  exact ⟨(Option.some.inj h).symm, hgwEq ▸ (hG2.2 ⟨g.toNat, hg⟩).2.2⟩

private theorem dot_eq_xtVec {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} {idx : Nat} {c : Fin P.p}
    (hVal : ValidatedProb ps pb P) (heq : c.val = idx) :
    dot (fun i : Fin ps.n.toNat => f64ValRat (pb.xWs.getD (idx * ps.n.toNat + i.val) 0#64))
      (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
      P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c := by
  have hPn := hVal.1
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [dot, UnifiedProb.xtVec, UnifiedProb.col]
  have aux : ∀ {m1 m2 : Nat} (hm : m1 = m2) (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat),
      (∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) → finSum f1 = finSum f2 := by
    intro m1 m2 hm f1 f2 hall; subst hm; exact finSum_congr fun i => hall i.val i.isLt i.isLt
  refine aux hPn _ _ fun i hi1 hi2 => ?_
  dsimp only; rw [hPn, ← heq, (hX ⟨i, hi2⟩ c).2]

private theorem meta_xL {ps : BwenProbStruct} {pb : ProbBufs}
    (h : ValidatedMeta ps pb) : pb.xWs.length = ps.n.toNat * ps.p.toNat :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem meta_lp_ln_len {ps : BwenProbStruct} {pb : ProbBufs}
    (h : ValidatedMeta ps pb) : pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem meta_grp_info {ps : BwenProbStruct} {pb : ProbBufs} {g : BitVec 64}
    (hMeta : ValidatedMeta ps pb) (hngPos : 0 < ps.nGroups.toNat)
    (hgLtN : g.toNat < ps.nGroups.toNat) :
    pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧ pb.gWws.length = ps.nGroups.toNat ∧
    (pb.gPtrWs.getD g.toNat 0#32).toNat < (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat ∧
    (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat ≤ ps.p.toNat :=
  let hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hngPos
  let hi := hG.2.2.2.2.2.2.2.2 ⟨g.toNat, hgLtN⟩
  ⟨hG.2.2.2.1, hG.2.2.2.2.2.1, hi.1, hi.2.1⟩

private theorem val_c_lam {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (c : Fin P.p) :
    f64ValRat (pb.lpWs.getD c.val 0#64) = P.lamPos c ∧
    f64ValRat (pb.lnWs.getD c.val 0#64) = P.lamNeg c :=
  let hCc := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c
  ⟨hCc.2.1, hCc.2.2.2.1⟩

private theorem dsOutMetaEq_cache {a b : BwenDsOutStruct} (h : DsOutMetaEq a b) :
    a.pCacheVlo = b.pCacheVlo ∧ a.pCacheVhi = b.pCacheVhi ∧ a.pCacheCn = b.pCacheCn :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private theorem dualCtxSound_of_metaEq {n : Nat} {thetaWs : List (BitVec 64)}
    {out0 out2 : BwenDsOutStruct} (hCtx : DualCtxSound n thetaWs out0)
    (hme : DsOutMetaEq out2 out0) : DualCtxSound n thetaWs out2 := by
  dsimp only [DualCtxSound] at hCtx ⊢; rwa [← hme.1, ← hme.2.1, ← hme.2.2.1] at hCtx

private theorem elitist_pure_blockConj_ds (P : UnifiedProb) (g : Fin P.effNg)
    (v : RVec P.p) {mHi twoGwLo res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g)
    (hmNN : 0 ≤ mHi)
    (hmBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v j - P.lamPos j ≤ mHi ∧ -v j - P.lamNeg j ≤ mHi)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hres : ratSq mHi / twoGwLo ≤ res) :
    P.BlockConjBound g v res := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (v j)
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    dsimp only [rangeSum]
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => ite_self 0), finSum_zero]
  have hbase := P.blockConj_elitist g v u (fun _ => 0) hkind hgw hmNN
    (fun j h1 h2 => by
      have ⟨hp, hn⟩ := hmBd j h1 h2
      dsimp only [u, ratSoftAsym]
      by_cases hgt : P.lamPos j < v j
      · simp only [hgt, ↓reduceIte]
        have hnn : 0 ≤ v j - P.lamPos j := by
          have h := Rat.add_le_add_right (c := -P.lamPos j).mpr (Rat.le_of_lt hgt)
          rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h
        rw [rat_abs_eq]; simp only [hnn, ↓reduceIte]; exact hp
      · by_cases hlt : v j < -P.lamNeg j
        · simp only [hgt, hlt, ↓reduceIte]; rw [rat_abs_le_iff]
          have hle0 : v j + P.lamNeg j ≤ 0 := by
            have h := Rat.add_le_add_right (c := P.lamNeg j).mpr (Rat.le_of_lt hlt)
            rwa [Rat.neg_add_cancel] at h
          have hneg : -(v j + P.lamNeg j) ≤ mHi := by rwa [Rat.neg_add, ← Rat.sub_eq_add_neg]
          exact ⟨r_neg_le_of_neg_le hneg, Rat.le_trans hle0 hmNN⟩
        · simp only [hgt, hlt, ↓reduceIte]; exact hmNN)
    (fun j _ _ z _ _ => by
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq z :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg z)
      have hvu : -P.lamNeg j ≤ v j - u j ∧ v j - u j ≤ P.lamPos j := by
        dsimp only [u, ratSoftAsym]
        by_cases hgt : P.lamPos j < v j
        · simp only [hgt, ↓reduceIte]
          have heq : v j - (v j - P.lamPos j) = P.lamPos j := by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
              ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          rw [heq]; exact ⟨Rat.le_trans (r_neg_le_zero hln) hlp, Rat.le_refl⟩
        · by_cases hlt : v j < -P.lamNeg j
          · simp only [hgt, hlt, ↓reduceIte]
            have heq : v j - (v j + P.lamNeg j) = -P.lamNeg j := by
              rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel,
                Rat.zero_add]
            rw [heq]; exact ⟨Rat.le_refl, Rat.le_trans (r_neg_le_zero hln) hlp⟩
          · simp only [hgt, hlt, ↓reduceIte, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
            exact ⟨Rat.not_lt.mp hlt, Rat.not_lt.mp hgt⟩
      rw [Rat.add_zero]; dsimp only [UnifiedProb.penCoord]
      by_cases hz : 0 ≤ z
      · have hpos : ratPosPart z = z := by dsimp only [ratPosPart]; simp only [hz, ↓reduceIte]
        rw [hpos]
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hvu.2 hz)
          (Rat.le_trans (r_le_add_of_nonneg_right (Rat.mul_nonneg hln (rat_negPart_nonneg z)))
            (r_le_add_of_nonneg_right hrho_nn))
      · have hz' : z ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hz)
        have hneg : ratNegPart z = -z := by dsimp only [ratNegPart]; simp only [hz', ↓reduceIte]
        rw [hneg]
        have hmul : (v j - u j) * z ≤ P.lamNeg j * -z := by
          have hm := Rat.mul_le_mul_of_nonneg_right (r_neg_le_of_neg_le hvu.1) (r_neg_nonneg hz')
          rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hm
        exact Rat.le_trans hmul
          (Rat.le_trans (r_le_add_of_nonneg_left (Rat.mul_nonneg hlp (rat_posPart_nonneg z)))
            (r_le_add_of_nonneg_right hrho_nn)))
  rw [h0sum, Rat.add_zero] at hbase
  exact blockConjBound_mono hbase
    (Rat.le_trans (r_div_le_div_left (ratSq_nonneg mHi) htwo htwoLe) hres)

private theorem elitist_gen_blockConj_ds (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {uMax twoGwLo h1 h2 res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g)
    (huMaxNN : 0 ≤ uMax)
    (huBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax)
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        (v j - u j) * z ≤ P.penCoord j z + c j)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hh1 : ratSq uMax / twoGwLo ≤ h1)
    (hh2 : rangeSum (P.g0 g) (P.g1 g) c ≤ h2)
    (hres : h1 + h2 ≤ res) :
    P.BlockConjBound g v res :=
  blockConjBound_mono (P.blockConj_elitist g v u c hkind hgw huMaxNN huBd hcBd)
    (r_add_le_of_both
      (Rat.le_trans (r_div_le_div_left (ratSq_nonneg uMax) htwo htwoLe) hh1) hh2 hres)

/-! ## 3. `bwen_ds_elitist_group_eval_wp` Sub-ASTs and Direct WP Proofs -/

private c0_subexpr! dsElitistLoop1Sub from bwen_ds_elitist_group_eval_body at
  [to_group, body 0, to_group, body 0, to_group, body 0,
   after_call "bwen_ds_group_is_pure"]

private c0_subexpr! dsElitistLoop2Sub from dsElitistLoop1Sub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! dsElitistFinSub from dsElitistLoop2Sub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzF]

private theorem ds_elitist_fin_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr g0Bv g1Bv gwW regTot mHi uMax h2Hi : BitVec 64}
    {isPure : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (_hgLt : g.toNat < psEffNg ps) (hngNe : ps.nGroups ≠ 0#64)
    (hKindEl : (pb.gKindWs.getD g.toNat 0#32).toNat = 1)
    (hgwPos : 0 < f64ValRat (pb.gWws.getD g.toNat 0#64))
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hmHiNN : 0 ≤ f64ValRat mHi) (huMaxNN : 0 ≤ f64ValRat uMax)
    (hAllCols1 : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hXdone : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat → ValidatedColX pb ps.n.toNat c)
    (hPureInv : isPure = true → ElPureInv ps pb thetaWs g0Bv.toNat g1Bv.toNat mHi)
    (hGenInv : isPure = false → ElGenInv ps pb thetaWs g0Bv.toNat g1Bv.toNat uMax h2Hi)
    (hRegTotBd : ElRegTotInv ps pb betaWs g regTot)
    (hAuxL : ElAuxOk out0 ab0 outL abL)
    (hmL : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL abL R mL)
    (hQ : ElPost probPtr g betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q) :
    wp Γ Q X (dsElitistFinSub outPtr gwW isPure regTot mHi uMax h2Hi) mL := by
  dsimp only [dsElitistFinSub]
  have hngPos : 0 < ps.nGroups.toNat := ng_pos_of_ne0 hngNe
  have hFail : ElFail probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q :=
    elFail_of_post hQ
  fsteps_straight
  refine head_wp_call rfl (hMulLo _ _ _ X fun twoGwLo h2GwLo => ?_); fsteps_straight
  refine wp_join0_same_unit (fun _ => by
    fsteps_straight
    refine wp_el_st_errCode hmL rfl fun m' hm' => ?_
    fsteps_straight; exact hFail hm' hAuxL)
    fun Jf hJf => ?_
  fsteps_straight
  refine wp_jnz_split (fun h2FinB => ?_) (fun _ => by fsteps_straight; exact hJf)
  fsteps_straight
  refine wp_jnz_split (fun h2GtB => ?_) (fun _ => by fsteps_straight; exact hJf)
  clear Jf hJf
  have h2F : f64IsFinite twoGwLo = true := (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp h2FinB)
  have h2Pos : 0 < f64ValRat twoGwLo := (fcmpLeaf_gt_zero_iff h2F).mp h2GtB
  obtain ⟨_, _, h2Le⟩ := h2GwLo h2F; dsimp only [Arg.val] at h2Le; rw [f64ValRat_two'] at h2Le
  fsteps_straight
  refine wp_join_state_pure (fun conjHi => (conjHi, ()))
    (fun conjHi => f64IsFinite conjHi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
        P.BlockConjBound ⟨g.toNat, hg⟩
          (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))) (f64ValRat conjHi))
    (fun _ conjHi hConjBd => ?_) (fun Jc hJc => ?_)
  · fsteps_straight
    refine wp_join0_same_unit (fun _ => by
      fsteps_straight
      refine wp_el_st_errCode hmL rfl fun m' hm' => ?_
      fsteps_straight; exact hFail hm' hAuxL)
      fun Jf2 hJf2 => ?_
    fsteps_straight
    refine wp_jnz_split (fun hconjFinB => ?_) (fun _ => by fsteps_straight; exact hJf2)
    fsteps_straight
    refine wp_jnz_split (fun hregFinB => ?_) (fun _ => by fsteps_straight; exact hJf2)
    clear Jf2 hJf2
    have hconjF : f64IsFinite conjHi = true :=
      (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hconjFinB)
    have hregF : f64IsFinite regTot = true :=
      (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hregFinB)
    fsteps_straight
    let out1 : BwenDsOutStruct := { outL with partial_conj_hi := conjHi }
    let out2 : BwenDsOutStruct := { out1 with partial_reg_hi := regTot }
    let outF : BwenDsOutStruct := { out2 with screenedCount := 0#64 }
    refine wp_el_st_out_f64 9 (out' := out1) hmL rfl (by decide) rfl fun m1 hm1 => ?_
    fsteps_straight
    refine wp_el_st_out_f64 10 (out' := out2) hm1 rfl (by decide) rfl fun m2 hm2 => ?_
    fsteps_straight
    refine wp_el_st_out_i64 19 (out' := outF) hm2 rfl (by decide) rfl fun m3 hm3 => ?_
    fsteps_straight
    refine hQ true outF abL m3 hAuxL
      (by
        dsimp only [ElMem] at hm3
        rw [dsAuxMem_eq_of_meta (out1 := outF) abL hAuxL.1.1]; exact hm3)
      fun _ =>
      ⟨fun c hc1 hc2 =>
         let h1 := hAllCols1 c (hg0N.symm ▸ hc1) (hg1N.symm ▸ hc2)
         ⟨h1.1, hXdone c (hg0N.symm ▸ hc1) (hg1N.symm ▸ hc2), h1.2⟩,
       fun P hVal hg => ⟨hconjF, hregF, hConjBd hconjF P hVal hg, hRegTotBd hregF P hVal hg⟩⟩
  · fsteps_straight
    cases isPure
    · refine wp_jnz_f rfl ?_; fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ X fun uSq hUSq => ?_); fsteps_straight
      refine head_wp_call rfl (hDivHi _ _ _ X fun h1Hi hH1Hi => ?_); fsteps_straight
      refine head_wp_call rfl (hAddHi _ _ _ X fun conjHi hConjHi => ?_); fsteps_straight
      refine hJc conjHi fun hconjF P hVal hg => ?_
      obtain ⟨hh1F, hh2F, haddLe⟩ := hConjHi hconjF
      obtain ⟨huSqF, _, _, hdivLe⟩ := hH1Hi hh1F
      obtain ⟨_, _, huSqLe⟩ := hUSq huSqF
      obtain ⟨hkdEq, hgwEqP⟩ := elitist_gKind_gWeight hVal hg hngPos hKindEl hgwEq
      have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
      have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
      obtain ⟨uVec, cVec, hsumC, hbdC⟩ := hGenInv rfl hh2F P hVal
      rw [hg0N, hg1N, hg0Eq, hg1Eq] at hsumC hbdC
      exact elitist_gen_blockConj_ds P ⟨g.toNat, hg⟩ _ uVec cVec
        hkdEq (by rw [← hgwEqP, hgwEq]; exact hgwPos) huMaxNN
        (fun c h1 h2 => (hbdC c h1 h2).1) (fun c h1 h2 z hl hh => (hbdC c h1 h2).2 z hl hh)
        h2Pos (hgwEqP ▸ h2Le)
        (Rat.le_trans (rat_div_le_div_of_nonneg_right huSqLe h2Pos) hdivLe) hsumC haddLe
    · refine wp_jnz_t rfl ?_; fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ X fun mSq hMSq => ?_); fsteps_straight
      refine head_wp_call rfl (hDivHi _ _ _ X fun conjHi hConjHi => ?_); fsteps_straight
      refine hJc conjHi fun hconjF P hVal hg => ?_
      obtain ⟨hmSqF, _, _, hdivLe⟩ := hConjHi hconjF
      obtain ⟨_, _, hmSqLe⟩ := hMSq hmSqF
      obtain ⟨hkdEq, hgwEqP⟩ := elitist_gKind_gWeight hVal hg hngPos hKindEl hgwEq
      have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
      have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
      exact elitist_pure_blockConj_ds P ⟨g.toNat, hg⟩ _
        hkdEq (by rw [← hgwEqP, hgwEq]; exact hgwPos) hmHiNN
        (fun c h1 h2 =>
          hPureInv rfl P hVal c (by rw [hg0N, hg0Eq]; exact h1) (by rw [hg1N, hg1Eq]; exact h2))
        h2Pos (hgwEqP ▸ h2Le) (Rat.le_trans (rat_div_le_div_of_nonneg_right hmSqLe h2Pos) hdivLe)

private c0_subexpr! dsElitistKLoopSub from dsElitistLoop2Sub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, body 0]

private c0_subexpr! dsElitistKPureSub from dsElitistKLoopSub at
  [to_group, body 0, to_jnz, jnzT, after_call "bwen_ds_enclose_cache", to_jnz, jnzT, to_group,
    entry, to_jnz, jnzT]

private theorem ds_elitist_kpure_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jbr : Cont [f64, f64, f64]}
    {probPtr betaPtr thetaPtr outPtr g0Bv j2 k2 mK uK h2K : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 out3 : BwenDsOutStruct} {ab0 ab3 : DsAuxBufs} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMeta : ValidatedMeta ps pb) (hngNe : ps.nGroups ≠ 0#64)
    (hjk2 : (j2 + k2).toNat = j2.toNat + k2.toNat) (hjk2Lt : (j2 + k2).toNat < ps.p.toNat)
    (hmKF : f64IsFinite mK = true) (hmKNN : 0 ≤ f64ValRat mK)
    (_huKF : f64IsFinite uK = true) (_huKNN : 0 ≤ f64ValRat uK)
    (hEnc : f64ValRat out3.tmp_lo ≤
      dot (fun i : Fin ps.n.toNat =>
        f64ValRat (pb.xWs.getD ((j2.toNat + k2.toNat) * ps.n.toNat + i.val) 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ∧
      dot (fun i : Fin ps.n.toNat =>
        f64ValRat (pb.xWs.getD ((j2.toNat + k2.toNat) * ps.n.toNat + i.val) 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ≤
      f64ValRat out3.tmp_hi)
    (hPureK : ElPureInv ps pb thetaWs g0Bv.toNat (j2.toNat + k2.toNat) mK)
    (hAux3 : ElAuxOk out0 ab0 out3 ab3)
    (hm3 : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 out3 ab3 R m3)
    (hFail : ElFail probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q)
    (hJbr : ∀ (mN : BitVec 64), f64IsFinite mN = true → 0 ≤ f64ValRat mN →
      ElPureInv ps pb thetaWs g0Bv.toNat (j2.toNat + (k2.toNat + 1)) mN →
      Jbr (mN, uK, h2K, ()) m3) :
    wp Γ Q X (dsElitistKPureSub probPtr outPtr mK uK h2K (j2 + k2) out3.tmp_lo out3.tmp_hi
      (Jbr, ())) m3 := by
  dsimp only [dsElitistKPureSub]
  have ⟨hlpL, hlnL⟩ := meta_lp_ln_len hMeta
  have hjjLp : (j2 + k2).toNat < pb.lpWs.length := hlpL.symm ▸ hjk2Lt
  have hjjLn : (j2 + k2).toNat < pb.lnWs.length := hlnL.symm ▸ hjk2Lt
  fsteps_straight
  refine wp_join_state_pure (fun sj => (sj, ()))
    (fun sj => f64IsFinite sj = true →
      let vLo := out3.tmp_lo
      let vHi := out3.tmp_hi
      let lp := pb.lpWs.getD (j2.toNat + k2.toNat) 0#64
      let ln := pb.lnWs.getD (j2.toNat + k2.toNat) 0#64
      0 ≤ f64ValRat sj ∧
      ∀ v : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
        v - f64ValRat lp ≤ f64ValRat sj ∧ -v - f64ValRat ln ≤ f64ValRat sj)
    (fun _ sj hsjBd => ?_) (fun Jsh hJsh => ?_)
  · fsteps_straight
    refine wp_jnz_split (fun hsjFinB => ?_) (fun _ => ?_)
    · have hsjF : f64IsFinite sj = true := (f64IsFinite_iff_expMask sj).mpr (bne_iff_ne.mp hsjFinB)
      fsteps_straight
      refine wp_join_state_pure (fun mNext => (mNext, ()))
        (fun mNext => f64IsFinite mNext = true ∧ f64ValRat mK ≤ f64ValRat mNext ∧
          f64ValRat sj ≤ f64ValRat mNext)
        (fun _ mNext hst => by
          fsteps_straight
          refine hJbr mNext hst.1 (Rat.le_trans hmKNN hst.2.1) fun P hVal c hc1 hc2 => ?_
          by_cases heq : c.val = j2.toNat + k2.toNat
          · have ⟨hlpEq, hlnEq⟩ := val_c_lam hVal c
            have hdotEq := dot_eq_xtVec (thetaWs := thetaWs) hVal heq
            have hsj2 := (hsjBd hsjF).2 _ (hdotEq ▸ hEnc.1) (hdotEq ▸ hEnc.2)
            rw [← heq, hlpEq, hlnEq] at hsj2
            exact ⟨Rat.le_trans hsj2.1 hst.2.2, Rat.le_trans hsj2.2 hst.2.2⟩
          · rw [← Nat.add_assoc] at hc2
            have hcLt : c.val < j2.toNat + k2.toNat :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc2) heq
            have hprev := hPureK P hVal c hc1 hcLt
            exact ⟨Rat.le_trans hprev.1 hst.2.1, Rat.le_trans hprev.2 hst.2.1⟩)
        (fun Jm hJm => ?_)
      fsteps_straight
      refine wp_jnz_f (decide_eq_false_iff_not.mpr (not_abs_gt_expMask_of_finite hmKF)) ?_
      fsteps_straight
      refine wp_jnz_f (decide_eq_false_iff_not.mpr (not_abs_gt_expMask_of_finite hsjF)) ?_
      fsteps_straight
      refine wp_group_1 fun _ _ => ?_; fsteps_straight
      refine wp_jnz_split (fun hgt => ?_) (fun hngt => ?_)
      · fsteps_straight
        exact hJm mK ⟨hmKF, Rat.le_refl, Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hmKF hsjF).mp hgt)⟩
      · fsteps_straight
        exact hJm sj ⟨hsjF, f64_le_of_not_gt hmKF hsjF hngt, Rat.le_refl⟩
    · fsteps_straight
      refine wp_el_st_errCode hm3 rfl fun m' hm' => ?_
      fsteps_straight; exact hFail hm' hAux3
  · -- Entry of `bwen_ds_soft_hi`
    fsteps_straight
    refine wp_el_ld_prob hngNe 5 ps.pLamPos hm3 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_el_ld_lp hngNe (j2 + k2) hm3 rfl hjjLp ?_; fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ X fun sp hsp => ?_); fsteps_straight
    refine wp_el_ld_prob hngNe 6 ps.pLamNeg hm3 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_el_ld_ln hngNe (j2 + k2) hm3 rfl hjjLn ?_; fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ X fun sn hsn => ?_); fsteps_straight
    refine wp_join0_same_unit (fun _ => by
      fsteps_straight
      exact hJsh ivPInfBits fun h => Bool.noConfusion (f64IsFinite_pinf ▸ h))
      fun Jnf hJnf => ?_
    fsteps_straight
    refine wp_jnz_split (fun hspFinB => ?_) (fun _ => by fsteps_straight; exact hJnf)
    fsteps_straight
    refine wp_jnz_split (fun hsnFinB => ?_) (fun _ => by fsteps_straight; exact hJnf)
    clear Jnf hJnf
    have hspF : f64IsFinite sp = true := (f64IsFinite_iff_expMask sp).mpr (bne_iff_ne.mp hspFinB)
    have hsnF : f64IsFinite sn = true := (f64IsFinite_iff_expMask sn).mpr (bne_iff_ne.mp hsnFinB)
    have hglp : pb.lpWs[(j2 + k2).toNat]'hjjLp = pb.lpWs.getD (j2.toNat + k2.toNat) 0#64 :=
      list_getElem_eq_getD _ 0#64 hjjLp hjk2
    have hgln : pb.lnWs[(j2 + k2).toNat]'hjjLn = pb.lnWs.getD (j2.toNat + k2.toNat) 0#64 :=
      list_getElem_eq_getD _ 0#64 hjjLn hjk2
    dsimp only [Arg.val] at hsp hsn; rw [hglp] at hsp; rw [hgln] at hsn
    fsteps_straight
    refine wp_join_state_pure (fun mx1 => (mx1, ())) (IvMaxSpec sp sn)
      (fun _ mx1 hmx1 => ?_) (fun Jm1 hJm1 => ?_)
    · fsteps_straight
      refine wp_join_state_pure (fun sj => (sj, ())) (IvMaxSpec 0#64 mx1)
        (fun _ sj hsj => by
          fsteps_straight
          refine hJsh sj fun _ => ?_
          have hspLe := (hsp hspF).2.2
          have hsnLe := (hsn hsnF).2.2
          rw [f64ValRat_neg] at hsnLe
          exact ⟨f64ValRat_zero ▸ hsj.2.1, fun v hv1 hv2 =>
            ⟨rat_sub_bracket_hi (Rat.le_trans hspLe (Rat.le_trans hmx1.2.1 hsj.2.2)) hv2,
             rat_sub_bracket_hi (Rat.le_trans hsnLe (Rat.le_trans hmx1.2.2 hsj.2.2))
               (Rat.neg_le_neg hv1)⟩⟩)
        (fun Jm2 hJm2 => ?_)
      fsteps_straight
      refine wp_jnz_f (by decide) ?_; fsteps_straight
      refine wp_jnz_f (decide_eq_false_iff_not.mpr (not_abs_gt_expMask_of_finite hmx1.1)) ?_
      fsteps_straight
      refine wp_group_1 fun _ _ => ?_; fsteps_straight
      refine wp_jnz_split (fun hgt => ?_) (fun hngt => ?_)
      · fsteps_straight
        exact hJm2 0#64 ⟨f64IsFinite_zero, Rat.le_refl,
          Rat.le_of_lt ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp hgt)⟩
      · fsteps_straight
        exact hJm2 mx1 ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero hmx1.1 hngt, Rat.le_refl⟩
    · fsteps_straight
      refine wp_jnz_f (decide_eq_false_iff_not.mpr (not_abs_gt_expMask_of_finite hspF)) ?_
      fsteps_straight
      refine wp_jnz_f (decide_eq_false_iff_not.mpr (not_abs_gt_expMask_of_finite hsnF)) ?_
      fsteps_straight
      refine wp_group_1 fun _ _ => ?_; fsteps_straight
      refine wp_jnz_split (fun hgt => ?_) (fun hngt => ?_)
      · fsteps_straight
        exact hJm1 sp ⟨hspF, Rat.le_refl, Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hspF hsnF).mp hgt)⟩
      · fsteps_straight
        exact hJm1 sn ⟨hsnF, f64_le_of_not_gt hspF hsnF hngt, Rat.le_refl⟩

private theorem ds_elitist_kloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {J2 : Cont [i64, f64, f64, f64]}
    {probPtr betaPtr thetaPtr outPtr g0Bv g1Bv cap j2 mHi uMax h2Hi cnt : BitVec 64}
    {isPure : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs s4N a2N : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mD : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hngNe : ps.nGroups ≠ 0#64)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hAllCols1 : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hj2Lo : g0Bv.toNat ≤ j2.toNat) (hcntCases : cnt = 4#64 ∨ cnt = 1#64)
    (hcntBound : j2.toNat + cnt.toNat ≤ g1Bv.toNat)
    (hmHiF : f64IsFinite mHi = true) (hmHiNN : 0 ≤ f64ValRat mHi)
    (huMaxF : f64IsFinite uMax = true) (huMaxNN : 0 ≤ f64ValRat uMax)
    (hPureInv : isPure = true → ElPureInv ps pb thetaWs g0Bv.toNat j2.toNat mHi)
    (hGenInv : isPure = false → ElGenInv ps pb thetaWs g0Bv.toNat j2.toNat uMax h2Hi)
    (hs4NL : s4N.length = 4) (ha2NL : a2N.length = 4)
    (hDotOk : ∀ t : Nat, t < cnt.toNat →
      DsColDotNormOk pb ps.n.toNat thetaWs (j2.toNat + t) (s4N.getD t 0#64) (a2N.getD t 0#64))
    (hAuxL : ElAuxOk out0 ab0 outL abL)
    (hmD : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 outL
      { abL with s4Ws := s4N, a2Ws := a2N } R mD)
    (hFail : ElFail probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q)
    (hDone : ∀ (mK uK h2K : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs) (m2 : Mem 64),
      f64IsFinite mK = true → 0 ≤ f64ValRat mK →
      f64IsFinite uK = true → 0 ≤ f64ValRat uK →
      (isPure = true → ElPureInv ps pb thetaWs g0Bv.toNat (j2.toNat + cnt.toNat) mK) →
      (isPure = false → ElGenInv ps pb thetaWs g0Bv.toNat (j2.toNat + cnt.toNat) uK h2K) →
      ElAuxOk out0 ab0 out2 ab2 →
      ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 out2 ab2 R m2 →
      J2 (j2 + cnt, mK, uK, h2K, ()) m2) :
    wp Γ Q X (dsElitistKLoopSub probPtr betaPtr outPtr out0.pS4 out0.pA2_4 isPure cap
      (J2, ()) j2 mHi uMax h2Hi cnt) mD := by
  dsimp only [dsElitistKLoopSub]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  let abD : DsAuxBufs := { abL with s4Ws := s4N, a2Ws := a2N }
  refine wp_while_record_mem
    (α := (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64) × (BwenDsOutStruct × DsAuxBufs))
    (fun st => (st.1.1, st.1.2, st.2.1.1, st.2.1.2, ()))
    (fun st => cnt.toNat - st.2.1.2.toNat)
    (ElKLoopInv probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs s4N a2N out0 ab0 R isPure
      g0Bv.toNat j2.toNat cnt.toNat)
    (fun Jk hJk => by
      fsteps_straight
      have h0 : ((0#64 : BitVec 64)).toNat = 0 := rfl
      exact hJk ((mHi, uMax), (h2Hi, 0#64), (outL, abD)) mD
        ⟨⟨Nat.zero_le _, ⟨hmHiF, hmHiNN⟩, ⟨huMaxF, huMaxNN⟩⟩,
          ⟨fun h => by rw [h0, Nat.add_zero]; exact hPureInv h,
           fun h => by rw [h0, Nat.add_zero]; exact hGenInv h⟩,
          ⟨⟨⟨hAuxL.1.1, hs4NL, ha2NL⟩, hAuxL.2⟩, ⟨rfl, rfl⟩, hmD⟩⟩)
    (fun Jk st m2 hinvK ihK => ?_)
  clear hmD
  fsteps_straight
  refine wp_jnz_split (fun hkLtB => ?_) (fun hkGeB => ?_)
  · have hk2Lt : st.2.1.2.toNat < cnt.toNat := decide_eq_true_iff.mp hkLtB
    have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
    have hk2Lt4 : st.2.1.2.toNat < 4 := Nat.lt_of_lt_of_le hk2Lt hcntLe4
    have hk2S4 : st.2.1.2.toNat < st.2.2.2.s4Ws.length := by
      rw [hinvK.2.2.2.1.1, hs4NL]; exact hk2Lt4
    have hk2A2 : st.2.1.2.toNat < st.2.2.2.a2Ws.length := by
      rw [hinvK.2.2.2.1.2, ha2NL]; exact hk2Lt4
    have hjk2LeG1 : j2.toNat + st.2.1.2.toNat < g1Bv.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk2Lt j2.toNat) hcntBound
    have hjk2 : (j2 + st.2.1.2).toNat = j2.toNat + st.2.1.2.toNat :=
      bv64_add_toNat (nat_lt_pow64_add (Nat.le_trans (Nat.le_of_lt hjk2LeG1) hg1LeP') hpM)
    have hjk2Lt : (j2 + st.2.1.2).toNat < ps.p.toNat :=
      hjk2.symm ▸ Nat.lt_of_lt_of_le hjk2LeG1 hg1LeP'
    have hdn := hDotOk st.2.1.2.toNat hk2Lt
    have hcm := (hAllCols1 (j2.toNat + st.2.1.2.toNat) (Nat.le_trans hj2Lo (Nat.le_add_right _ _))
      hjk2LeG1).1
    have hgs4 : st.2.2.2.s4Ws[st.2.1.2.toNat]'hk2S4 = s4N.getD st.2.1.2.toNat 0#64 := by
      rw [list_getElem_eq_getD _ 0#64 hk2S4 rfl, hinvK.2.2.2.1.1]
    have hga2 : st.2.2.2.a2Ws[st.2.1.2.toNat]'hk2A2 = a2N.getD st.2.1.2.toNat 0#64 := by
      rw [list_getElem_eq_getD _ 0#64 hk2A2 rfl, hinvK.2.2.2.1.2]
    fsteps_straight
    refine wp_el_ld_s4 st.2.1.2 hinvK.2.2.2.2 rfl hk2S4 ?_; fsteps_straight
    refine wp_el_ld_a2 st.2.1.2 hinvK.2.2.2.2 rfl hk2A2 ?_; fsteps_straight
    have hme2 := hinvK.2.2.1.1.1
    have ⟨hcVlo, hcVhi, hcCn⟩ := dsOutMetaEq_cache hme2
    have hmEnc : (BwenDsOutMem outPtr st.2.2.1 ⋆
        (if st.2.2.1.pCacheVlo = 0#64 then emp
         else array64 st.2.2.1.pCacheVlo st.2.2.2.vloWs ⋆
              array64 st.2.2.1.pCacheVhi st.2.2.2.vhiWs ⋆
              array64 st.2.2.1.pCacheCn st.2.2.2.cnWs) ⋆
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
         array64 out0.pS4 st.2.2.2.s4Ws ⋆ array64 out0.pA2_4 st.2.2.2.a2Ws ⋆
         (if out0.pScreenOut = 0#64 then emp
          else array (t := i8) out0.pScreenOut st.2.2.2.scrBs) ⋆ R)) m2 := by
      have hm2 := hinvK.2.2.2.2
      dsimp only [ElMem, DsAuxMem] at hm2; rw [← hcVlo, ← hcVhi, ← hcCn] at hm2; exact fperm% hm2
    refine head_wp_call (vs := (st.2.2.2.s4Ws[st.2.1.2.toNat]'hk2S4,
        st.2.2.2.a2Ws[st.2.1.2.toNat]'hk2A2, j2 + st.2.1.2, outPtr, ())) rfl
      (hEncCache (st.2.2.2.s4Ws[st.2.1.2.toNat]'hk2S4, st.2.2.2.a2Ws[st.2.1.2.toNat]'hk2A2,
        j2 + st.2.1.2, outPtr, ()) m2 _ X ⟨st.2.2.1, st.2.2.2.vloWs, st.2.2.2.vhiWs, st.2.2.2.cnWs,
        _, hmEnc, fun hne => by
          have h := hCacheL (fun h0 => hne (hcVlo.trans h0))
          exact ⟨(hinvK.2.2.1.2.1.trans h.1).symm ▸ hjk2Lt,
            (hinvK.2.2.1.2.2.1.trans h.2.1).trans (hinvK.2.2.1.2.1.trans h.1).symm,
            (hinvK.2.2.1.2.2.2.1.trans h.2.2).trans (hinvK.2.2.1.2.1.trans h.1).symm⟩,
        fun okE out3 vlo' vhi' cn' m3 hme3 _ hv1' hv2' hcn' hm3 hokE => ?_⟩)
    clear hmEnc
    let ab3 : DsAuxBufs := { st.2.2.2 with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
    have hAux3 : ElAuxOk out0 ab0 out3 ab3 :=
      ⟨⟨dsOutMetaEq_trans hme3 hme2, by rw [hinvK.2.2.2.1.1, hs4NL],
        by rw [hinvK.2.2.2.1.2, ha2NL]⟩,
        hv1'.trans hinvK.2.2.1.2.1, hv2'.trans hinvK.2.2.1.2.2.1,
        hcn'.trans hinvK.2.2.1.2.2.2.1, hinvK.2.2.1.2.2.2.2⟩
    have hm3Full :
        ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 out3 ab3 R m3 := by
      dsimp only [ElMem, DsAuxMem, ab3]; rw [hcVlo, hcVhi, hcCn] at hm3; exact fperm% hm3
    clear hm3
    fsteps_straight
    cases okE
    · refine wp_jnz_f rfl ?_; fsteps_straight
      exact hFail hm3Full hAux3
    refine wp_jnz_t rfl ?_; fsteps_straight
    have hEnc : f64ValRat out3.tmp_lo ≤
        dot (fun i : Fin ps.n.toNat =>
          f64ValRat (pb.xWs.getD ((j2.toNat + st.2.1.2.toNat) * ps.n.toNat + i.val) 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ∧
        dot (fun i : Fin ps.n.toNat =>
          f64ValRat (pb.xWs.getD ((j2.toNat + st.2.1.2.toNat) * ps.n.toNat + i.val) 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ≤
        f64ValRat out3.tmp_hi := by
      have hCtx2 := dualCtxSound_of_metaEq hCtx hme2
      obtain ⟨_, _, hEncBd⟩ := hokE rfl
      obtain ⟨_, _, _, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩ :=
        hEncBd hCtx2.2.2.2.1 hCtx2.2.2.2.2.2.1
      rw [hgs4] at hloLe hhiGe; rw [hga2] at hcaSq
      exact ds_cs_dot_enclose hCtx2 hcnF hcnNN hdn.2.2.2.2.1 hdn.2.2.2.2.2 hcaSq herrLe hloLe hhiGe
    have hk1 : (st.2.1.2 + 1#64).toNat = st.2.1.2.toNat + 1 :=
      bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hk2Lt4 1) (by decide))
    refine wp_el_ld_out_f64 4 out3.tmp_lo hm3Full rfl (by decide) rfl ?_; fsteps_straight
    refine wp_el_ld_out_f64 5 out3.tmp_hi hm3Full rfl (by decide) rfl ?_; fsteps_straight
    refine wp_join_state_pure (α := BitVec 64 × BitVec 64 × BitVec 64)
      (fun b => (b.1, b.2.1, b.2.2, ()))
      (ElKBrInv ps pb thetaWs isPure g0Bv.toNat (j2.toNat + (st.2.1.2.toNat + 1)))
      (fun _ b hbr => by
        fsteps_straight
        exact ihK ((b.1, b.2.1), (b.2.2, st.2.1.2 + 1#64), (out3, ab3)) m3
          (by dsimp only; rw [hk1]; exact nat_sub_succ_lt hk2Lt)
          ⟨⟨by rw [hk1]; exact hk2Lt, hbr.1.1, hbr.1.2⟩,
            ⟨by rw [hk1]; exact hbr.2.1, by rw [hk1]; exact hbr.2.2⟩,
            ⟨hAux3, hinvK.2.2.2.1, hm3Full⟩⟩)
      (fun Jbr hJbr => ?_)
    fsteps_straight
    cases isPure
    · -- `is_pure = false`: general Elitist infimal convolution
      refine wp_jnz_f rfl ?_; fsteps_straight
      have hjjBeta : (j2 + st.2.1.2).toNat < betaWs.length := hbetaL.symm ▸ hjk2Lt
      refine wp_el_ld_beta (j2 + st.2.1.2) hm3Full rfl hjjBeta ?_; fsteps_straight
      refine wp_join_state_pure (fun uj => (uj, ())) (fun _ => True)
        (fun _ uj _ => ?_) (fun Juj hJuj => ?_)
      · fsteps_straight
        refine wp_join_state_pure (fun uNext => (uNext, ()))
          (fun uNext => f64IsFinite uj = true →
            f64IsFinite uNext = true ∧ f64ValRat st.1.2 ≤ f64ValRat uNext ∧
            (f64ValRat uj).abs ≤ f64ValRat uNext)
          (fun _ uNext huNextBd => ?_) (fun Jum hJum => ?_)
        · fsteps_straight
          refine head_wp_call rfl (hSubLo _ _ _ X fun wLo hwLo => ?_); fsteps_straight
          refine head_wp_call rfl (hSubHi _ _ _ X fun wHi hwHi => ?_); fsteps_straight
          refine head_wp_call (vs := (probPtr, j2 + st.2.1.2, wLo, wHi, ())) rfl
            (hCoordConj (probPtr, j2 + st.2.1.2, wLo, wHi, ()) m3 _ X ⟨ps, pb,
              array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
              BwenDsOutMem outPtr out3 ⋆ DsAuxMem out0 ab3 ⋆ R,
              elMem_prob_tail hm3Full, hMeta, hjk2Lt, hjk2 ▸ hcm, fun cj hcj => ?_⟩)
          fsteps_straight
          refine wp_jnz_split (fun hcjFinB => ?_) (fun _ => ?_)
          · fsteps_straight
            refine head_wp_call rfl (hAddHi _ _ _ X fun h2Next hH2Next => ?_); fsteps_straight
            have hcjF : f64IsFinite cj = true :=
              (f64IsFinite_iff_expMask cj).mpr (bne_iff_ne.mp hcjFinB)
            obtain ⟨hwLoF, hwHiF, hcc⟩ := hcj hcjF
            obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
            obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
            obtain ⟨huNF, huKLe, huAbsLe⟩ := huNextBd hujF
            refine hJbr (st.1.1, uNext, h2Next)
              ⟨⟨hinvK.1.2.1, ⟨huNF, Rat.le_trans hinvK.1.2.2.2 huKLe⟩⟩,
                ⟨Bool.noConfusion, fun _ h2NF P hVal => ?_⟩⟩
            obtain ⟨hh2F, _, haddLe⟩ := hH2Next h2NF
            obtain ⟨uP, cP, hsumP, hbdP⟩ := hinvK.2.1.2 rfl hh2F P hVal
            have hPp := hVal.2.1
            have hjk2LtP : j2.toNat + st.2.1.2.toNat < P.p := hPp ▸ hjk2 ▸ hjk2Lt
            let uN : RVec P.p :=
              fun c => if c.val = j2.toNat + st.2.1.2.toNat then f64ValRat uj else uP c
            let cN : RVec P.p :=
              fun c => if c.val = j2.toNat + st.2.1.2.toNat then f64ValRat cj else cP c
            refine ⟨uN, cN, ?_, fun c hc1 hc2 => ?_⟩
            · rw [← Nat.add_assoc]; dsimp only [cN]
              rw [rangeSum_update (p := P.p) (Nat.le_trans hj2Lo (Nat.le_add_right _ _))
                hjk2LtP cP _]
              exact r_add_le_of_le hsumP haddLe
            · dsimp only [uN, cN]
              by_cases heq : c.val = j2.toNat + st.2.1.2.toNat
              · simp only [heq, ↓reduceIte]
                refine ⟨huAbsLe, fun z hloS hhiS => ?_⟩
                rw [dot_eq_xtVec (thetaWs := thetaWs) hVal heq] at hEnc
                have h1 := hcc P hVal (hPp ▸ hjk2Lt)
                  (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - f64ValRat uj) z
                  (rat_sub_bracket_lo hwLoLe hEnc.1) (rat_sub_bracket_hi hwHiGe hEnc.2)
                have hfin : (⟨(j2 + st.2.1.2).toNat, hPp ▸ hjk2Lt⟩ : Fin P.p) = c :=
                  Fin.ext (hjk2.trans heq.symm)
                rw [hfin] at h1; exact h1 hloS hhiS
              · simp only [heq, ↓reduceIte]
                rw [← Nat.add_assoc] at hc2
                have hcLt : c.val < j2.toNat + st.2.1.2.toNat :=
                  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc2) heq
                have hprev := hbdP c hc1 hcLt
                exact ⟨Rat.le_trans hprev.1 huKLe, hprev.2⟩
          · fsteps_straight
            refine wp_el_st_errCode hm3Full rfl fun m' hm' => ?_
            fsteps_straight; exact hFail hm' hAux3
        · -- `iv_max(u_max, iv_abs(uj))`
          fsteps_straight
          refine wp_jnz_f
            (decide_eq_false_iff_not.mpr (not_abs_gt_expMask_of_finite hinvK.1.2.2.1)) ?_
          fsteps_straight
          refine wp_jnz_split (fun hAbsNan => ?_) (fun _ => ?_)
          · fsteps_straight
            refine hJum 0x7FF8000000000000#64 fun hujF => ?_
            have habsF : f64IsFinite (uj &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
              rwa [f64IsFinite_fabs]
            exact absurd (decide_eq_true_iff.mp hAbsNan) (not_abs_gt_expMask_of_finite habsF)
          fsteps_straight
          refine wp_group_1 fun _ _ => ?_; fsteps_straight
          refine wp_jnz_split (fun hgt => ?_) (fun hngt => ?_)
          · fsteps_straight
            refine hJum st.1.2 fun hujF => ?_
            have habsF : f64IsFinite (uj &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
              rwa [f64IsFinite_fabs]
            have hgt' := (fcmpLeaf_eq_rat_gt hinvK.1.2.2.1 habsF).mp hgt
            rw [f64ValRat_fabs] at hgt'
            exact ⟨hinvK.1.2.2.1, Rat.le_refl, Rat.le_of_lt hgt'⟩
          · fsteps_straight
            refine hJum (uj &&& 0x7FFFFFFFFFFFFFFF#64) fun hujF => ?_
            have habsF : f64IsFinite (uj &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
              rwa [f64IsFinite_fabs]
            have hle := f64_le_of_not_gt hinvK.1.2.2.1 habsF hngt
            rw [f64ValRat_fabs] at hle ⊢
            exact ⟨habsF, hle, Rat.le_refl⟩
      · -- Entry of `uj = (bj > 0) ? cap : ((bj < 0) ? -cap : iv_clamp(0.5*(v_lo+v_hi), -cap, cap))`
        fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJuj cap trivial) (fun _ => ?_)
        fsteps_straight
        refine wp_group_1 fun _ _ => ?_; fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJuj _ trivial) (fun _ => ?_)
        fsteps_straight
        -- `iv_clamp(vmid, -cap, cap)`: inner NaN join + clamp join
        refine wp_join_state_pure (fun v => (v, ())) (fun _ => True)
          (fun _ v _ => by fsteps_straight; exact hJuj v trivial)
          (fun Jcl hJcl => ?_)
        refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hJcl _ trivial)
          fun Jnan hJnan => ?_
        fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJnan) (fun _ => ?_)
        fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJnan) (fun _ => ?_)
        fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJnan) (fun _ => ?_)
        fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJcl _ trivial) (fun _ => ?_)
        fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJcl _ trivial)
          (fun _ => by fsteps_straight; exact hJcl _ trivial)
    · -- `is_pure = true`: hand off to `ds_elitist_kpure_wp`
      refine wp_jnz_t rfl ?_
      fsplit_wp (ds_elitist_kpure_wp (ab3 := ab3) hSubHi hMeta hngNe hjk2 hjk2Lt
        hinvK.1.2.1.1 hinvK.1.2.1.2 hinvK.1.2.2.1 hinvK.1.2.2.2 hEnc (hinvK.2.1.1 rfl)
        hAux3 hm3Full hFail
        (fun mN hmNF hmNNN hPN => hJbr (mN, st.1.2, st.2.1.1)
          ⟨⟨⟨hmNF, hmNNN⟩, hinvK.1.2.2⟩, ⟨fun _ => hPN, Bool.noConfusion⟩⟩))
  · -- Exit inner loop `k2 = cnt`
    have hk2Eq : st.2.1.2.toNat = cnt.toNat := bv64_eq_of_le_not_ult hinvK.1.1 hkGeB
    fsteps_straight
    exact hDone st.1.1 st.1.2 st.2.1.1 st.2.2.1 st.2.2.2 m2 hinvK.1.2.1.1 hinvK.1.2.1.2
      hinvK.1.2.2.1 hinvK.1.2.2.2 (hk2Eq ▸ hinvK.2.1.1) (hk2Eq ▸ hinvK.2.1.2)
      hinvK.2.2.1 hinvK.2.2.2.2

private theorem elitist_reg_tot_bound
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs : List (BitVec 64)}
    {g g0Bv g1Bv gwW regHi l1Hi l1Sq gwL1Sq halfGw regTot : BitVec 64}
    (hKindEl : (pb.gKindWs.getD g.toNat 0#32).toNat = 1)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hReg1 : f64IsFinite regHi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        rangeSum g0Bv.toNat g1Bv.toNat
          (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regHi)
    (hL1 : f64IsFinite l1Hi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        rangeSum g0Bv.toNat g1Bv.toNat
          (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat l1Hi)
    (hL1Sq : f64IsFinite l1Sq = true → f64IsFinite l1Hi = true ∧ f64IsFinite l1Hi = true ∧
      f64ValRat l1Hi * f64ValRat l1Hi ≤ f64ValRat l1Sq)
    (hGwL1Sq : f64IsFinite gwL1Sq = true → f64IsFinite gwW = true ∧ f64IsFinite l1Sq = true ∧
      f64ValRat gwW * f64ValRat l1Sq ≤ f64ValRat gwL1Sq)
    (hHalfGw : f64IsFinite halfGw = true →
      f64IsFinite (4602678819172646912 : BitVec 64) = true ∧ f64IsFinite gwL1Sq = true ∧
      f64ValRat (4602678819172646912 : BitVec 64) * f64ValRat gwL1Sq ≤ f64ValRat halfGw)
    (hRegTot : f64IsFinite regTot = true → f64IsFinite regHi = true ∧ f64IsFinite halfGw = true ∧
      f64ValRat regHi + f64ValRat halfGw ≤ f64ValRat regTot)
    (hngNe : ps.nGroups ≠ 0#64) :
    ElRegTotInv ps pb betaWs g regTot := by
  intro hRTF P hVal hg
  obtain ⟨hregF, hhalfF, haddLe⟩ := hRegTot hRTF
  obtain ⟨_, hgwSqF, hhalfLe⟩ := hHalfGw hhalfF
  obtain ⟨_, hl1SqF, hgwLe⟩ := hGwL1Sq hgwSqF
  obtain ⟨hl1F, _, hl1SqLe⟩ := hL1Sq hl1SqF
  have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
  have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
  have hbase := hReg1 hregF P hVal; have hl1b := hL1 hl1F P hVal
  rw [hg0N, hg1N, hg0Eq, hg1Eq] at hbase hl1b
  obtain ⟨hkdEq, hgwEqP⟩ :=
    elitist_gKind_gWeight hVal hg (ng_pos_of_ne0 hngNe) hKindEl hgwEq
  have hHalfEq : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
  rw [hHalfEq] at hhalfLe; rw [hgwEqP] at hgwLe
  have hl1NN : 0 ≤ rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩)
      (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) :=
    rangeSum_nonneg fun c _ _ => rat_abs_nonneg _
  have hSqLe : ratSq (rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩)
      (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs)) ≤ f64ValRat l1Sq :=
    Rat.le_trans (ratSq_le_of_le_nonneg hl1NN hl1b) hl1SqLe
  have hm1 := Rat.mul_le_mul_of_nonneg_left hSqLe (P.hgWeight ⟨g.toNat, hg⟩)
  have hm2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hm1 hgwLe)
    (rat_div_nonneg (a := (1 : Rat)) (b := (2 : Rat)) (by decide) (by decide))
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let s : Rat := rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c))
  have hsqNN : 0 ≤ s := rangeSum_nonneg fun c _ _ => ratSq_nonneg (β c)
  refine ⟨s + 1, Rat.add_nonneg hsqNN (by decide), ?_, ?_⟩
  · change s ≤ ratSq (s + 1)
    have h3 : s * 1 ≤ (s + 1) * (s + 1) :=
      Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right (r_le_add_of_nonneg_right (by decide)) (by decide))
        (Rat.mul_le_mul_of_nonneg_left (r_le_add_of_nonneg_left hsqNN)
          (Rat.add_nonneg hsqNN (by decide)))
    rwa [Rat.mul_one] at h3
  · dsimp only [UnifiedProb.blockPen]; rw [hkdEq]
    have hmulEq : (P.gWeight ⟨g.toNat, hg⟩ / 2) *
        ratSq (rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun j => (β j).abs)) =
        (1 / 2) * (P.gWeight ⟨g.toNat, hg⟩ *
          ratSq (rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun j => (β j).abs))) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm (P.gWeight _), Rat.mul_assoc]
    rw [hmulEq]
    exact r_add_le_of_both hbase (Rat.le_trans hm2 hhalfLe) haddLe

private theorem len_drop_take_mul {xs : List (BitVec 64)} {j k n p : Nat}
    (hxL : xs.length = n * p) (hjk : j + k ≤ p) :
    ((xs.drop (j * n)).take (k * n)).length = k * n := by
  have h1 : j * n + k * n ≤ xs.length := by
    rw [hxL, ← Nat.add_mul, Nat.mul_comm n p]; exact Nat.mul_le_mul_right n hjk
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h1)]

private theorem ds_elitist_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr g0Bv g1Bv gwW regHi l1Hi sgRn : BitVec 64} {isPure : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hgLt : g.toNat < psEffNg ps) (hngNe : ps.nGroups ≠ 0#64)
    (hKindEl : (pb.gKindWs.getD g.toNat 0#32).toNat = 1)
    (hgwPos : 0 < f64ValRat (pb.gWws.getD g.toNat 0#64))
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (_hPureOk : isPure = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < g1Bv.toNat →
          P.rho k = 0 ∧ P.lo k = none ∧ P.hi k = none)
    (hAllCols1 : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hReg1 : f64IsFinite regHi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        rangeSum g0Bv.toNat g1Bv.toNat
          (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regHi)
    (hL1 : f64IsFinite l1Hi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        rangeSum g0Bv.toNat g1Bv.toNat
          (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat l1Hi)
    (hm0 : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 out0 ab0 R mem)
    (hQ : ElPost probPtr g betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q) :
    wp Γ Q X (dsElitistLoop2Sub probPtr betaPtr thetaPtr outPtr ps.n g0Bv g1Bv gwW
      out0.pS4 out0.pA2_4 isPure regHi l1Hi sgRn) mem := by
  dsimp only [dsElitistLoop2Sub]
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := nat_lt_pow58_of_dim hnM
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hAux0 : ElAuxOk out0 ab0 out0 ab0 :=
    ⟨⟨dsOutMetaEq_refl out0, hs4L0, ha2L0⟩, rfl, rfl, rfl, rfl⟩
  have hFail : ElFail probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q :=
    elFail_of_post hQ
  fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ X fun l1Sq hL1Sq => ?_); fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ X fun gwL1Sq hGwL1Sq => ?_); fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ X fun halfGw hHalfGw => ?_); fsteps_straight
  refine head_wp_call rfl (hAddHi _ _ _ X fun regTot hRegTot => ?_); fsteps_straight
  dsimp only [Arg.val] at hL1Sq hGwL1Sq hHalfGw hRegTot
  have hRegTotBd := elitist_reg_tot_bound hKindEl hg0N hg1N hgwEq hReg1 hL1
    hL1Sq hGwL1Sq hHalfGw hRegTot hngNe
  refine wp_join0_same_unit (fun _ => ?_) (fun Jcap hJcap => ?_)
  · -- Loop 2: `while (j2 < g1)`
    fsteps_straight
    refine wp_while_record_mem
      (α := (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64) × (BwenDsOutStruct × DsAuxBufs))
      (fun st => (st.1.1, st.1.2, st.2.1.1, st.2.1.2, ()))
      (fun st => g1Bv.toNat - st.1.1.toNat)
      (ElLoop2Inv probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R isPure
        g0Bv.toNat g1Bv.toNat)
      (fun J2 hJ2 => by
        fsteps_straight
        have hz0 : f64ValRat 0#64 = 0 := f64ValRat_zero
        exact hJ2 ((g0Bv, 0#64), (0#64, 0#64), (out0, ab0)) mem
          ⟨⟨⟨Nat.le_refl _, Nat.le_of_lt hg0Lt1'⟩,
            ⟨f64IsFinite_zero, by rw [hz0]; decide⟩,
            ⟨f64IsFinite_zero, by rw [hz0]; decide⟩⟩,
            ⟨fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
             fun _ _ _ _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
             fun _ _ P _ => ⟨fun _ => 0, fun _ => 0, by rw [rangeSum_empty, hz0]; decide,
              fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩⟩,
            ⟨hAux0, hm0⟩⟩)
      (fun J2 st mL hinv2 ih2 => ?_)
    clear hm0
    fsteps_straight
    refine wp_jnz_split (fun hj2LtB => ?_) (fun hj2GeB => ?_)
    · have hj2Lt : st.1.1.toNat < g1Bv.toNat := decide_eq_true_iff.mp hj2LtB
      fsteps_straight
      refine wp_join_state_pure (fun cnt => (cnt, ()))
        (fun cnt => (cnt = 4#64 ∨ cnt = 1#64) ∧ st.1.1.toNat + cnt.toNat ≤ g1Bv.toNat)
        (fun _ cnt hcnt => ?_) (fun Jcnt hJcnt => ?_)
      · fsteps_straight
        refine wp_join_state0
          (ElDotInv probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 st.2.2.1 st.2.2.2 R
            st.1.1.toNat cnt.toNat)
          (fun _ dst mD hd => ?_)
          (fun Jdot hJdot => ?_)
        · fsteps_straight
          have hDoneK : ∀ (mK uK h2K : BitVec 64) (out2 : BwenDsOutStruct)
              (ab2 : DsAuxBufs) (m2 : Mem 64),
              f64IsFinite mK = true → 0 ≤ f64ValRat mK →
              f64IsFinite uK = true → 0 ≤ f64ValRat uK →
              (isPure = true →
                ElPureInv ps pb thetaWs g0Bv.toNat (st.1.1.toNat + cnt.toNat) mK) →
              (isPure = false →
                ElGenInv ps pb thetaWs g0Bv.toNat (st.1.1.toNat + cnt.toNat) uK h2K) →
              ElAuxOk out0 ab0 out2 ab2 →
              ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 out2 ab2 R m2 →
              J2 (st.1.1 + cnt, mK, uK, h2K, ()) m2 := by
            intro mK uK h2K out2 ab2 m2 hmKF hmKNN huKF huKNN hPK hGK hAux2 hm2
            have hcntPos : 0 < cnt.toNat := by rcases hcnt.1 with rfl | rfl <;> decide
            have hjNext : (st.1.1 + cnt).toNat = st.1.1.toNat + cnt.toNat :=
              bv64_add_toNat (nat_lt_pow64_add (Nat.le_trans hcnt.2 hg1LeP') hpM)
            refine ih2 ((st.1.1 + cnt, mK), (uK, h2K), (out2, ab2)) m2
              (by dsimp only; rw [hjNext]; exact nat_sub_add_lt hcntPos hcnt.2)
              ⟨⟨⟨by rw [hjNext]; exact Nat.le_trans hinv2.1.1.1 (Nat.le_add_right _ _),
                 by rw [hjNext]; exact hcnt.2⟩, ⟨hmKF, hmKNN⟩, ⟨huKF, huKNN⟩⟩,
                ⟨fun c hc1 hc2 => ?_, by rw [hjNext]; exact hPK, by rw [hjNext]; exact hGK⟩,
                ⟨hAux2, hm2⟩⟩
            rw [hjNext] at hc2
            by_cases hlt : c < st.1.1.toNat
            · exact hinv2.2.1.1 c hc1 hlt
            · have hge : st.1.1.toNat ≤ c := Nat.le_of_not_lt hlt
              have ht : c - st.1.1.toNat < cnt.toNat := Nat.sub_lt_left_of_lt_add hge hc2
              have hdx := (hd.2.1 (c - st.1.1.toNat) ht).1
              rwa [Nat.add_sub_of_le hge] at hdx
          fsplit_wp (ds_elitist_kloop_wp (cap := r) hAddHi hSubLo hSubHi hEncCache hCoordConj
            hMeta hCtx hbetaL hngNe hCacheL hg1LeP' hAllCols1 hinv2.1.1.1 hcnt.1 hcnt.2
            hinv2.1.2.1.1 hinv2.1.2.1.2 hinv2.1.2.2.1 hinv2.1.2.2.2 hinv2.2.1.2.1 hinv2.2.1.2.2
            hd.1.1 hd.1.2 hd.2.1 hinv2.2.2.1 hd.2.2 hFail hDoneK)
        · let Rcs : Mem 64 → Prop :=
            (if out0.pCacheVlo = 0#64 then emp
             else array64 out0.pCacheVlo st.2.2.2.vloWs ⋆ array64 out0.pCacheVhi st.2.2.2.vhiWs ⋆
                  array64 out0.pCacheCn st.2.2.2.cnWs) ⋆
            (if out0.pScreenOut = 0#64 then emp
             else array (t := i8) out0.pScreenOut st.2.2.2.scrBs) ⋆ R
          have hs4L := hinv2.2.2.1.1.2.1; have ha2L := hinv2.2.2.1.1.2.2
          have hxL := meta_xL hMeta
          fsteps_straight
          rcases hcnt.1 with rfl | rfl
          · refine wp_jnz_t rfl ?_; fsteps_straight
            refine wp_el_ld_prob hngNe 3 ps.pX hinv2.2.2.2 rfl (by decide) rfl ?_; fsteps_straight
            have hmD4 : (array64 out0.pS4 st.2.2.2.s4Ws ⋆ array64 out0.pA2_4 st.2.2.2.a2Ws ⋆
                (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                 BwenDsOutMem outPtr st.2.2.1 ⋆ Rcs)) mL := by
              have hmL := hinv2.2.2.2
              dsimp only [ElMem, DsAuxMem] at hmL; dsimp only [Rcs]; exact fperm% hmL
            have hj2_4 : st.1.1.toNat + 4 ≤ ps.p.toNat := Nat.le_trans hcnt.2 hg1LeP'
            refine head_wp_call (vs := (ps.pX + st.1.1 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                out0.pA2_4, ())) rfl
              (hDot4 (ps.pX + st.1.1 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())
                mL _ X
                ⟨(pb.xWs.drop (st.1.1.toNat * ps.n.toNat)).take (4 * ps.n.toNat),
                 thetaWs, st.2.2.2.s4Ws, st.2.2.2.a2Ws, _, hmD4,
                 fun mR hmR =>
                   ⟨probMem_col4_slice (R := array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                      BwenDsOutMem outPtr st.2.2.1 ⋆ Rcs) (fperm% hmR) hMeta hj2_4,
                    ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                      BwenDsOutMem outPtr st.2.2.1 ⋆ Rcs, fperm% hmR⟩⟩,
                 len_drop_take_mul hxL hj2_4, hthL, hs4L, ha2L, hn58,
                 fun ok4 s4' a2' mD hs4' ha2' hmD' hok4 => ?_⟩)
            have hmDFull : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 st.2.2.1
                { st.2.2.2 with s4Ws := s4', a2Ws := a2' } R mD := by
              dsimp only [ElMem, DsAuxMem]; dsimp only [Rcs] at hmD'; exact fperm% hmD'
            fsteps_straight
            cases ok4
            · refine wp_jnz_f rfl ?_; fsteps_straight
              refine wp_el_st_errCode hmDFull rfl fun m' hm' => ?_; fsteps_straight
              exact hFail hm' ⟨⟨hinv2.2.2.1.1.1, hs4', ha2'⟩, hinv2.2.2.1.2⟩
            · refine wp_jnz_t rfl ?_; fsteps_straight
              exact hJdot (s4', a2') mD ⟨⟨hs4', ha2'⟩,
                fun t ht => dsColDotNormOk_of_dot4 (hok4 rfl).2 t ht, hmDFull⟩
          · refine wp_jnz_f (by decide) ?_; fsteps_straight
            refine wp_el_ld_prob hngNe 3 ps.pX hinv2.2.2.2 rfl (by decide) rfl ?_; fsteps_straight
            let R1 := array64 (out0.pS4 + 8#64) (st.2.2.2.s4Ws.drop 1) ⋆
              array64 (out0.pA2_4 + 8#64) (st.2.2.2.a2Ws.drop 1) ⋆ Rcs
            have h1s4 : 1 ≤ st.2.2.2.s4Ws.length := hs4L.symm ▸ (by decide)
            have h1a2 : 1 ≤ st.2.2.2.a2Ws.length := ha2L.symm ▸ (by decide)
            have hmD1 : (cell64 out0.pS4 (st.2.2.2.s4Ws.getD 0 0#64) ⋆
                cell64 out0.pA2_4 (st.2.2.2.a2Ws.getD 0 0#64) ⋆
                (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                 BwenDsOutMem outPtr st.2.2.1 ⋆ R1)) mL := by
              have hmL := hinv2.2.2.2
              dsimp only [ElMem, DsAuxMem] at hmL
              rw [array64_split_head h1s4, array64_split_head h1a2] at hmL
              dsimp only [R1, Rcs]; exact fperm% hmL
            have hj2LtP : st.1.1.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hj2Lt hg1LeP'
            have hlen1 : ((pb.xWs.drop (st.1.1.toNat * ps.n.toNat)).take ps.n.toNat).length =
                ps.n.toNat := by
              have h := len_drop_take_mul hxL (j := st.1.1.toNat) (k := 1) hj2LtP
              rwa [Nat.one_mul] at h
            refine head_wp_call (vs := (ps.pX + st.1.1 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                out0.pA2_4, ())) rfl
              (hDotNorm (ps.pX + st.1.1 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())
                mL _ X
                ⟨(pb.xWs.drop (st.1.1.toNat * ps.n.toNat)).take ps.n.toNat,
                 thetaWs, st.2.2.2.s4Ws.getD 0 0#64, st.2.2.2.a2Ws.getD 0 0#64, _, hmD1,
                 fun mR hmR =>
                   ⟨probMem_col1_slice_meta
                      (R := array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                        BwenDsOutMem outPtr st.2.2.1 ⋆ R1) (fperm% hmR) hMeta hj2LtP,
                    ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                      BwenDsOutMem outPtr st.2.2.1 ⋆ R1, fperm% hmR⟩⟩,
                 hlen1, hthL, hn58, fun ok1 s0 a2_0 mD hmD' hok1 => ?_⟩)
            let s4' := st.2.2.2.s4Ws.set 0 s0
            let a2' := st.2.2.2.a2Ws.set 0 a2_0
            have hs4' : s4'.length = 4 := List.length_set.trans hs4L
            have ha2' : a2'.length = 4 := List.length_set.trans ha2L
            have hmDFull : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 st.2.2.1
                { st.2.2.2 with s4Ws := s4', a2Ws := a2' } R mD := by
              dsimp only [ElMem, DsAuxMem, s4', a2']
              rw [← array64_join_head h1s4, ← array64_join_head h1a2]
              dsimp only [R1, Rcs] at hmD'; exact fperm% hmD'
            fsteps_straight
            cases ok1
            · refine wp_jnz_f rfl ?_; fsteps_straight
              refine wp_el_st_errCode hmDFull rfl fun m' hm' => ?_; fsteps_straight
              exact hFail hm' ⟨⟨hinv2.2.2.1.1.1, hs4', ha2'⟩, hinv2.2.2.1.2⟩
            · refine wp_jnz_t rfl ?_; fsteps_straight
              refine hJdot (s4', a2') mD ⟨⟨hs4', ha2'⟩, fun t ht => ?_, hmDFull⟩
              have ht0 : t = 0 := Nat.lt_one_iff.mp ht
              subst ht0
              rw [list_getD_set_eq h1s4, list_getD_set_eq h1a2]
              exact dsColDotNormOk_of_dot1 (hok1 rfl)
      · -- `cnt = (j2 + 4 <= g1) ? 4 : 1`
        fsteps_straight
        refine wp_jnz_split (fun hLe4B => ?_) (fun _ => ?_)
        · fsteps_straight
          have hj4 : (st.1.1 + 4#64).toNat = st.1.1.toNat + 4 :=
            bv64_add_toNat (Nat.lt_of_le_of_lt
              (Nat.add_le_add_right (Nat.le_trans (Nat.le_trans hinv2.1.1.2 hg1LeP') hpM) 4)
              (by decide))
          exact hJcnt 4#64 ⟨Or.inl rfl, hj4 ▸ decide_eq_true_iff.mp hLe4B⟩
        · fsteps_straight
          exact hJcnt 1#64 ⟨Or.inr rfl, hj2Lt⟩
    · -- Exit Loop 2 (`j2 = g1`): hand off to `ds_elitist_fin_wp`
      have hj2Eq : st.1.1.toNat = g1Bv.toNat := bv64_eq_of_le_not_ult hinv2.1.1.2 hj2GeB
      have hPureInv' : isPure = true → ElPureInv ps pb thetaWs g0Bv.toNat g1Bv.toNat st.1.2 :=
        hj2Eq ▸ hinv2.2.1.2.1
      have hGenInv' :
          isPure = false → ElGenInv ps pb thetaWs g0Bv.toNat g1Bv.toNat st.2.1.1 st.2.1.2 :=
        hj2Eq ▸ hinv2.2.1.2.2
      fsplit_wp (ds_elitist_fin_wp hAddHi hMulLo hMulHi hDivHi hgLt hngNe
        hKindEl hgwPos hg0N hg1N hgwEq hinv2.1.2.1.2 hinv2.1.2.2.2 hAllCols1
        (fun c h1 h2 => hinv2.2.1.1 c h1 (hj2Eq.symm ▸ h2))
        hPureInv' hGenInv' hRegTotBd hinv2.2.2.1 hinv2.2.2.2 hQ)
  · -- Entry of `if (!is_pure && !iv_is_finite(cap)) { out->err_code = ...; return false; }`
    fsteps_straight
    cases isPure
    · refine wp_jnz_f rfl ?_; fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJcap) (fun _ => ?_)
      fsteps_straight
      refine wp_el_st_errCode hm0 rfl fun m' hm' => ?_; fsteps_straight
      exact hFail hm' hAux0
    · refine wp_jnz_t rfl ?_; fsteps_straight; exact hJcap

private theorem ds_elitist_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr g0Bv g1Bv gwW : BitVec 64}
    {isPure : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec)
    (hCoordReg : Γ.Has "bwen_ds_coord_reg_hi" bwenDsCoordRegHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hgLt : g.toNat < psEffNg ps) (hngNe : ps.nGroups ≠ 0#64)
    (hKindEl : (pb.gKindWs.getD g.toNat 0#32).toNat = 1)
    (hgwPos : 0 < f64ValRat (pb.gWws.getD g.toNat 0#64))
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hPureOk : isPure = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < g1Bv.toNat →
          P.rho k = 0 ∧ P.lo k = none ∧ P.hi k = none)
    (hm0 : ElMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 out0 ab0 R mem)
    (hQ : ElPost probPtr g betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q) :
    wp Γ Q X (dsElitistLoop1Sub probPtr betaPtr thetaPtr outPtr ps.n g0Bv g1Bv gwW
      out0.pS4 out0.pA2_4 isPure) mem := by
  dsimp only [dsElitistLoop1Sub]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hAux0 : ElAuxOk out0 ab0 out0 ab0 :=
    ⟨⟨dsOutMetaEq_refl out0, hs4L0, ha2L0⟩, rfl, rfl, rfl, rfl⟩
  have hFail : ElFail probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q :=
    elFail_of_post hQ
  fsteps_straight
  refine wp_while_record_pure (α := (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64))
    (fun st => (st.1.1, st.1.2, st.2.1, st.2.2, ()))
    (fun st => g1Bv.toNat - st.2.2.toNat)
    (ElLoop1Inv ps pb betaWs g0Bv.toNat g1Bv.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      have hz0 : f64ValRat 0#64 = 0 := f64ValRat_zero
      exact hJ1 ((0#64, 0#64), (0#64, g0Bv))
        ⟨⟨Nat.le_refl _, Nat.le_of_lt hg0Lt1'⟩,
          fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
          fun _ _ _ => by rw [rangeSum_empty, hz0]; decide,
          fun _ _ _ => by rw [rangeSum_empty, hz0]; decide⟩)
    (fun J1 st hinv1 ih1 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : st.2.2.toNat < g1Bv.toNat := decide_eq_true_iff.mp hjLtB
    have hjLtP : st.2.2.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjLt hg1LeP'
    have hjB : st.2.2.toNat < betaWs.length := hbetaL.symm ▸ hjLtP
    fsteps_straight
    refine wp_el_ld_beta st.2.2 hm0 rfl hjB ?_; fsteps_straight
    refine head_wp_call (vs := (probPtr, st.2.2, betaWs[st.2.2.toNat]'hjB, ())) rfl
      (hValCol (probPtr, st.2.2, betaWs[st.2.2.toNat]'hjB, ()) mem _ X ⟨ps, pb,
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆
          DsAuxMem out0 ab0 ⋆ R,
        elMem_prob_tail hm0, hMeta, hjLtP, fun okV hokV => ?_⟩)
    fsteps_straight
    cases okV
    · refine wp_jnz_f rfl ?_; fsteps_straight
      refine wp_el_st_errCode hm0 rfl fun m' hm' => ?_; fsteps_straight
      exact hFail hm' hAux0
    refine wp_jnz_t rfl ?_; fsteps_straight
    have hColM := (hokV rfl).1
    have hColB : ColBoxFeas pb st.2.2.toNat (betaWs.getD st.2.2.toNat 0#64) :=
      list_getElem_eq_getD _ 0#64 hjB rfl ▸ (hokV rfl).2
    have hgb : betaWs[st.2.2.toNat]'hjB = betaWs.getD st.2.2.toNat 0#64 :=
      list_getElem_eq_getD _ 0#64 hjB rfl
    refine head_wp_call (vs := (probPtr, st.2.2, betaWs[st.2.2.toNat]'hjB, ())) rfl
      (hCoordReg (probPtr, st.2.2, betaWs[st.2.2.toNat]'hjB, ()) mem _ X ⟨ps, pb,
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆
          DsAuxMem out0 ab0 ⋆ R,
        elMem_prob_tail hm0, hMeta, hjLtP, hColM, hgb.symm ▸ hColB.1, fun cr hcr => ?_⟩)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ X fun regNext hRegNext => ?_); fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ X fun l1Next hL1Next => ?_); fsteps_straight
    have hj1 : (st.2.2 + 1#64).toNat = st.2.2.toNat + 1 :=
      bv64_add1_toNat (nat_lt_pow64_add hjLtP hpM)
    refine ih1 ((regNext, l1Next), (_, st.2.2 + 1#64))
      (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨⟨by rw [hj1]; exact Nat.le_succ_of_le hinv1.1.1, by rw [hj1]; exact hjLt⟩,
        fun c hc1 hc2 => ?_, fun hRN P hVal => ?_, fun hLN P hVal => ?_⟩
    · rw [hj1] at hc2
      by_cases hlt : c < st.2.2.toNat
      · exact hinv1.2.1 c hc1 hlt
      · have hce : c = st.2.2.toNat :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hc2) (Nat.le_of_not_lt hlt)
        exact hce ▸ ⟨hColM, hColB⟩
    · obtain ⟨hregF, hcrF, haddLe⟩ := hRegNext hRN
      have hPp := hVal.2.1
      have hStep := hcr hcrF P hVal (hPp ▸ hjLtP)
      rw [hgb] at hStep
      rw [hj1, rangeSum_step (p := P.p) hinv1.1.1 (hPp ▸ hjLtP)]
      exact r_add_le_of_both (hinv1.2.2.1 hregF P hVal) hStep haddLe
    · obtain ⟨hl1F, _, haddLe⟩ := hL1Next hLN
      dsimp only [Arg.val] at haddLe
      have hPp := hVal.2.1
      rw [hj1, rangeSum_step (p := P.p) hinv1.1.1 (hPp ▸ hjLtP)]
      have habs : f64ValRat (betaWs[st.2.2.toNat]'hjB &&& 9223372036854775807#64) =
          (f64ValRat (betaWs.getD st.2.2.toNat 0#64)).abs := by rw [hgb]; exact f64ValRat_fabs _
      rw [habs] at haddLe
      exact r_add_le_of_le (hinv1.2.2.2 hl1F P hVal) haddLe
  · -- Exit Loop 1: hand off to `ds_elitist_loop2_wp`
    have hj1Eq : st.2.2.toNat = g1Bv.toNat := bv64_eq_of_le_not_ult hinv1.1.2 hjGeB
    have hReg1' : f64IsFinite st.1.1 = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          rangeSum g0Bv.toNat g1Bv.toNat
            (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat st.1.1 :=
      hj1Eq ▸ hinv1.2.2.1
    have hL1' : f64IsFinite st.1.2 = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          rangeSum g0Bv.toNat g1Bv.toNat
            (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat st.1.2 :=
      hj1Eq ▸ hinv1.2.2.2
    fsplit_wp (ds_elitist_loop2_wp hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi
      hDotNorm hDot4 hEncCache hCoordConj hMeta hCtx hbetaL hgLt hngNe
      hKindEl hgwPos hs4L0 ha2L0 hCacheL hg0N hg1N hgwEq hg0Lt1' hg1LeP'
      hPureOk (fun c hc1 hc2 => hinv1.2.1 c hc1 (hj1Eq.symm ▸ hc2))
      hReg1' hL1' hm0 hQ)

public theorem bwen_ds_elitist_group_eval_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec)
    (hCoordReg : Γ.Has "bwen_ds_coord_reg_hi" bwenDsCoordRegHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec) :
    ∀ xs m Q X, bwenDsElitistGroupEvalSpec xs m Q X →
      Func.wp Γ bwen_ds_elitist_group_eval_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL, hgLt, hngNe,
     hKindEl, hgwPos, hs4L0, ha2L0, hCacheL, hQ⟩
  dsimp only [Func.wp, bwen_ds_elitist_group_eval_body]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hngPos : 0 < ps.nGroups.toNat := ng_pos_of_ne0 hngNe
  have hF0 : (ps.nGroups.toNat == 0) = false := ng_beq0_false hngNe
  have hngLeP : ps.nGroups.toNat ≤ ps.p.toNat := hMeta.2.2.2.2.1
  have hgLtN : g.toNat < ps.nGroups.toNat := g_lt_ng_of_eff hngNe hgLt
  have ⟨hgpL, hgwL, hg0Lt1, hg1LeP⟩ := meta_grp_info hMeta hngPos hgLtN
  have hg0Idx : g.toNat < pb.gPtrWs.length := hgpL.symm ▸ Nat.lt_succ_of_lt hgLtN
  have hg1N : (g + 1#64).toNat = g.toNat + 1 :=
    bv64_add1_toNat (nat_lt_pow64_add (Nat.lt_of_lt_of_le hgLtN hngLeP) hpM)
  have hg1Idx : (g + 1#64).toNat < pb.gPtrWs.length :=
    hg1N.symm ▸ hgpL.symm ▸ Nat.add_lt_add_right hgLtN 1
  have hgwIdx : g.toNat < pb.gWws.length := hgwL.symm ▸ hgLtN
  let g0Bv := BitVec.setWidth 64 (pb.gPtrWs[g.toNat]'hg0Idx)
  let g1Bv := BitVec.setWidth 64 (pb.gPtrWs[(g + 1#64).toNat]'hg1Idx)
  let gwW := pb.gWws[g.toNat]'hgwIdx
  have hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat := by
    dsimp only [g0Bv, psGrpStart]; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
    rw [bv32_setWidth64_toNat, list_getElem_eq_getD _ 0#32 hg0Idx rfl]
  have hg1Neq : g1Bv.toNat = psGrpEnd ps pb g.toNat := by
    dsimp only [g1Bv, psGrpEnd]; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
    rw [bv32_setWidth64_toNat, list_getElem_eq_getD _ 0#32 hg1Idx hg1N]
  have hgwEq : gwW = pb.gWws.getD g.toNat 0#64 := list_getElem_eq_getD _ 0#64 hgwIdx rfl
  have hg0Lt1' : g0Bv.toNat < g1Bv.toNat := by
    rw [hg0N, hg1Neq]; dsimp only [psGrpStart, psGrpEnd]
    simp only [hF0, Bool.false_eq_true, ↓reduceIte]; exact hg0Lt1
  have hg1LeP' : g1Bv.toNat ≤ ps.p.toNat := by
    rw [hg1Neq]; dsimp only [psGrpEnd]
    simp only [hF0, Bool.false_eq_true, ↓reduceIte]; exact hg1LeP
  let hQ' : ElPost probPtr g betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R Q :=
    fun ok out' ab' m' h hm' hok =>
      hQ ok out' ab' m' h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hm' hok
  -- Step header loads directly via `wp_el_*`
  fsteps_straight
  refine wp_el_ld_prob hngNe 0 ps.n hm (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  -- `g0 = bwen_ds_grp_start(prob, g)`
  refine wp_group_1 fun Jg0 hJg0 => ?_; fsteps_straight
  refine wp_el_ld_prob hngNe 2 ps.nGroups hm rfl (by decide) rfl ?_; fsteps_straight
  refine wp_jnz_f (beq_false_of_ne hngNe) ?_; fsteps_straight
  refine wp_el_ld_prob hngNe 10 ps.pGroupPtr hm rfl (by decide) rfl ?_; fsteps_straight
  refine wp_el_ld_gPtr hngNe g hm rfl hg0Idx ?_; fsteps_straight
  clear Jg0 hJg0; fsteps_straight
  -- `g1 = bwen_ds_grp_end(prob, g)`
  refine wp_group_1 fun Jg1 hJg1 => ?_; fsteps_straight
  refine wp_el_ld_prob hngNe 2 ps.nGroups hm rfl (by decide) rfl ?_; fsteps_straight
  refine wp_jnz_f (beq_false_of_ne hngNe) ?_; fsteps_straight
  refine wp_el_ld_prob hngNe 10 ps.pGroupPtr hm rfl (by decide) rfl ?_; fsteps_straight
  refine wp_el_ld_gPtr hngNe (g + 1#64) hm rfl hg1Idx ?_; fsteps_straight
  clear Jg1 hJg1; fsteps_straight
  -- `gw = bwen_ds_grp_weight(prob, g)`
  refine wp_group_1 fun Jgw hJgw => ?_; fsteps_straight
  refine wp_el_ld_prob hngNe 2 ps.nGroups hm rfl (by decide) rfl ?_; fsteps_straight
  refine wp_jnz_f (beq_false_of_ne hngNe) ?_; fsteps_straight
  refine wp_el_ld_prob hngNe 12 ps.pGroupW hm rfl (by decide) rfl ?_; fsteps_straight
  refine wp_el_ld_gW hngNe g hm rfl hgwIdx ?_; fsteps_straight
  clear Jgw hJgw; fsteps_straight
  -- `s4 = out->s4; a2_4 = out->a2_4`
  refine wp_el_ld_out_i64 11 out0.pS4 hm rfl (by decide) rfl ?_; fsteps_straight
  refine wp_el_ld_out_i64 12 out0.pA2_4 hm rfl (by decide) rfl ?_; fsteps_straight
  refine head_wp_call (vs := (probPtr, g0Bv, g1Bv, ())) rfl
    (hPure (probPtr, g0Bv, g1Bv, ()) mem _ X ⟨ps, pb,
      array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆
        DsAuxMem out0 ab0 ⋆ R,
      elMem_prob_tail hm, hMeta, Nat.le_of_lt hg0Lt1', hg1LeP',
      fun isPure hPureOk => ?_⟩)
  fsplit_wp (ds_elitist_loop1_wp hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi
    hDotNorm hDot4 hValCol hCoordReg hEncCache hCoordConj hMeta hCtx hbetaL hgLt hngNe
    hKindEl hgwPos hs4L0 ha2L0 hCacheL hg0N hg1Neq hgwEq hg0Lt1' hg1LeP' hPureOk hm hQ')

#assert_std3 bwen_ds_elitist_group_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ElitistGroup
