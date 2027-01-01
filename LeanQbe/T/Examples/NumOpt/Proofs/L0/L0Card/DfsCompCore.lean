/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompInv
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompStepAB
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.DfsCompCore`: Master Completeness WP (`bwen_l0_card_dfs_core_comp_wp`)

Proves `bwen_l0_card_dfs_core_comp_wp` against `bwenL0CardDfsCoreCompSpec` (`M = 1`, BOTH
`.atMost K` & `.exact K`, **unconditional `return true`**, `<= std3`, zero `sorry`, zero
`maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompCore

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompInv
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepC
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepAB
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Zero-Bloat Local Arithmetic, Separation, & Direct WP Helpers -/

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem le_bwenAlign8 (x : Nat) : x ≤ bwenAlign8 x := by
  unfold bwenAlign8
  have hdiv : 8 * ((x + 7) / 8) + (x + 7) % 8 = x + 7 := Nat.div_add_mod (x + 7) 8
  have hmod : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide))
  rw [Nat.mul_comm ((x + 7) / 8) 8]
  exact Nat.le_of_add_le_add_right (hdiv ▸ Nat.add_le_add_left hmod (8 * ((x + 7) / 8)))

private theorem bv64_add1_lt_maxP {j : BitVec 64} {p : Nat}
    (hj : j.toNat < p) (hp : p ≤ l0CardMaxP) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hp) (by decide))

private theorem bv64_add1_le_maxP {k : BitVec 64} {p : Nat}
    (hk : k.toNat ≤ p) (hp : p ≤ l0CardMaxP) : (k + 1#64).toNat = k.toNat + 1 :=
  bv64_add1_toNat k (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hk hp) 1) (by decide))

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm j.toNat 8])

private theorem bv64_addr_idx1 (base j : BitVec 64) :
    base + j = base + BitVec.ofNat 64 (i8.bytes * j.toNat) := by
  have h1 : i8.bytes = 1 := rfl
  rw [h1, Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem nat_lt_of_lt_succ_ne {k j : Nat} (h1 : k < j + 1) (hne : k ≠ j) : k < j :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hne

private theorem eq_of_le_of_not_lt {j n : Nat} (hle : j ≤ n) (hnlt : ¬(j < n)) : j = n :=
  Nat.le_antisymm hle (Nat.not_lt.mp hnlt)

private theorem ult_true_lt {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat :=
  of_decide_eq_true (BitVec.ult_eq_decide ▸ h)

private theorem ult_false_not_lt {a b : BitVec 64} (h : a.ult b = false) : ¬(a.toNat < b.toNat) :=
  of_decide_eq_false (BitVec.ult_eq_decide ▸ h)

private theorem slot_slice_len {sbs : List (BitVec 8)} {p sp : Nat}
    (hlen : sbs.length = (p + 2) * bwenAlign8 p) (hsp : sp < p + 2) :
    ((sbs.drop (sp * bwenAlign8 p)).take (bwenAlign8 p)).length = bwenAlign8 p := by
  rw [List.length_take, List.length_drop, hlen]
  have h1 : bwenAlign8 p + sp * bwenAlign8 p ≤ (p + 2) * bwenAlign8 p := by
    rw [Nat.add_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hsp
  exact Nat.min_eq_left (Nat.le_sub_of_add_le h1)

private theorem l0CardEffLeafIters_bounds (flags : BitVec 64) :
    1 ≤ l0CardEffLeafIters flags ∧ l0CardEffLeafIters flags ≤ l0CardMaxLeafIt := by
  unfold l0CardEffLeafIters; dsimp only
  split
  · exact ⟨by decide, by decide⟩
  · rename_i hne
    exact ⟨Nat.le_min.mpr ⟨Nat.pos_of_ne_zero hne, by decide⟩, Nat.min_le_right _ _⟩

private theorem l0CardEffLeafIters_gt_cap {flags li1 : BitVec 64}
    (hli1 : li1.toNat =
      if ((flags >>> 16) &&& l0CardSweepMask).toNat = 0 then l0CardDefLeafIt
      else ((flags >>> 16) &&& l0CardSweepMask).toNat)
    (hgt : l0CardMaxLeafIt < li1.toNat) : l0CardMaxLeafIt = l0CardEffLeafIters flags := by
  unfold l0CardEffLeafIters; dsimp only
  by_cases hr : ((flags >>> 16) &&& l0CardSweepMask).toNat = 0
  · simp only [hr, ↓reduceIte] at hli1; exact absurd (hli1 ▸ hgt) (by decide)
  · simp only [hr, ↓reduceIte] at hli1 ⊢
    exact (Nat.min_eq_right (Nat.le_of_lt (hli1 ▸ hgt))).symm

private theorem l0CardEffLeafIters_le_cap {flags li1 : BitVec 64}
    (hli1 : li1.toNat =
      if ((flags >>> 16) &&& l0CardSweepMask).toNat = 0 then l0CardDefLeafIt
      else ((flags >>> 16) &&& l0CardSweepMask).toNat)
    (hle : ¬(l0CardMaxLeafIt < li1.toNat)) : li1.toNat = l0CardEffLeafIters flags := by
  unfold l0CardEffLeafIters; dsimp only
  by_cases hr : ((flags >>> 16) &&& l0CardSweepMask).toNat = 0
  · simp only [hr, ↓reduceIte] at hli1 ⊢; exact hli1
  · simp only [hr, ↓reduceIte] at hli1 ⊢
    rw [hli1, Nat.min_eq_left (Nat.not_lt.mp (hli1 ▸ hle))]

private theorem li2_and_sweepMask {li2 : BitVec 64} (hle : li2.toNat ≤ l0CardMaxLeafIt) :
    (li2 &&& l0CardSweepMask).toNat = li2.toNat := by
  rw [BitVec.toNat_and]
  have hM : l0CardSweepMask.toNat = 2 ^ 63 - 1 := by decide
  rw [hM, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle (by decide))]

private theorem li2_and_sweepExact {li2 : BitVec 64} (hle : li2.toNat ≤ l0CardMaxLeafIt) :
    (li2 &&& l0CardSweepExact) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro k hk
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hk63 : k = 63
  · subst hk63
    have hf : li2[63] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hle (by decide))]; rfl
    simp [hf]
  · have hf : l0CardSweepExact[k] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 63) k = false
      rw [Nat.testBit_two_pow]; simp [Ne.symm hk63]
    simp [hf]

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_group_t {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs m', wp Γ Q X (cont xs) m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) entry) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J hJ

private theorem wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) entry) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_stk_split {A K R1 R2 : Mem 64 → Prop} :
    (A ⋆ (K ⋆ R1) ⋆ R2) = (A ⋆ K ⋆ (R1 ⋆ R2)) := by
  simp only [sep_assoc]

private theorem loadVal_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem store_i64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m i64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m i64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := i64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

private theorem store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

private def stWords (st0 st : BwenL0CardStateStruct) : List (BitVec 64) :=
  [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
   st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
   st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
   st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
   st.poolLen, st.minDLo, st.nodesExplored]

private def CoreBaseMem (probPtr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (st0 st : BwenL0CardStateStruct)
    (poolPHiWs betaCandWs : List (BitVec 64)) (curAssignBs : List (BitVec 8))
    (Stk Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr ps.toWords ⋆ array64 stPtr (stWords st0 st) ⋆
    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 st0.pPoolPHi poolPHiWs ⋆ array64 st0.pBetaCand betaCandWs ⋆
    array (t := i8) st0.pCurAssign curAssignBs ⋆ Stk ⋆ Rest

private theorem wp_cm_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ps.toWords[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold CoreBaseMem at hm; simp only [sep_assoc] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) hm, hk⟩

private theorem wp_cm_ld_st_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 24)
    (hv : (stWords st0 st)[i]'(list_lt 24 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold CoreBaseMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 probPtr _)] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 24 rfl hi) hm, hk⟩

private theorem wp_cm_ld_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val f64 → Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 24)
    (hv : (stWords st0 st)[i]'(list_lt 24 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m := by
  unfold CoreBaseMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 probPtr _)] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_f64_array64 (list_lt 24 rfl hi) hm, hk⟩

private theorem wp_cm_st_nodes {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = stPtr + 184#64)
    (hk : ∀ m', CoreBaseMem probPtr stPtr ps pb st0 { st with nodesExplored := v.val }
      pWs bWs cBs Stk Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  unfold CoreBaseMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 probPtr _)] at hm
  have hs := store_i64_array64 (i := 23) v.val (list_lt 24 rfl (by decide)) hm
  have h2 := hs.2; rw [sep_lc (array64 stPtr _)] at h2
  exact ⟨ha ▸ hs.1, hk _ (by unfold CoreBaseMem; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_cm_st_minDLo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = stPtr + 176#64)
    (hk : ∀ m', CoreBaseMem probPtr stPtr ps pb st0 { st with minDLo := v.val }
      pWs bWs cBs Stk Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold CoreBaseMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 probPtr _)] at hm
  have hs := store_f64_array64 (i := 22) v.val (list_lt 24 rfl (by decide)) hm
  have h2 := hs.2; rw [sep_lc (array64 stPtr _)] at h2
  exact ⟨ha ▸ hs.1, hk _ (by unfold CoreBaseMem; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_cm_st_certified {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = stPtr + 48#64)
    (hk : ∀ m', CoreBaseMem probPtr stPtr ps pb st0
      { st with cert := { st.cert with certified := v.val } }
      pWs bWs cBs Stk Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  unfold CoreBaseMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 probPtr _)] at hm
  have hs := store_i64_array64 (i := 6) v.val (list_lt 24 rfl (by decide)) hm
  have h2 := hs.2; rw [sep_lc (array64 stPtr _)] at h2
  exact ⟨ha ▸ hs.1, hk _ (by unfold CoreBaseMem; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_cm_st_errCode {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = stPtr + 64#64)
    (hk : ∀ m', CoreBaseMem probPtr stPtr ps pb st0
      { st with cert := { st.cert with errCode := v.val } }
      pWs bWs cBs Stk Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  unfold CoreBaseMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 probPtr _)] at hm
  have hs := store_i64_array64 (i := 8) v.val (list_lt 24 rfl (by decide)) hm
  have h2 := hs.2; rw [sep_lc (array64 stPtr _)] at h2
  exact ⟨ha ▸ hs.1, hk _ (by unfold CoreBaseMem; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_cm_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = ps.pLo + idx * 8#64) (hi : idx.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold CoreBaseMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 stPtr _), sep_lc (array64 probPtr _)] at hm
  exact ⟨_, (ha.trans (bv64_addr_idx8 ps.pLo idx)) ▸ loadVal_f64_array64 hi hm, hk⟩

private theorem wp_cm_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = ps.pHi + idx * 8#64) (hi : idx.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold CoreBaseMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pLo _), sep_lc (array64 stPtr _), sep_lc (array64 probPtr _)] at hm
  exact ⟨_, (ha.trans (bv64_addr_idx8 ps.pHi idx)) ▸ loadVal_f64_array64 hi hm, hk⟩

private theorem sep_cm_beta_pull {P S L H PH B C K R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ C ⋆ K ⋆ R) = (B ⋆ (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ C ⋆ K ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc PH B, sep_lc H B, sep_lc L B, sep_lc S B, sep_lc P B]

private theorem sep_cm_cur_pull {P S L H PH B C K R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ C ⋆ K ⋆ R) = (C ⋆ (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ K ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc B C, sep_lc PH C, sep_lc H C, sep_lc L C, sep_lc S C, sep_lc P C]

private theorem sep_cm_stk_pull {P S L H PH B C K R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ C ⋆ K ⋆ R) = (K ⋆ (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ C ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc C K, sep_lc B K, sep_lc PH K, sep_lc H K, sep_lc L K, sep_lc S K, sep_lc P K]

private theorem wp_cm_st_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (idx : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = st0.pBetaCand + idx * 8#64) (hi : idx.toNat < bWs.length)
    (hk : ∀ m', CoreBaseMem probPtr stPtr ps pb st0 st pWs (bWs.set idx.toNat v.val) cBs Stk Rest
      m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold CoreBaseMem at hm
  have hs := store_f64_array64 v.val hi (sep_cm_beta_pull ▸ hm)
  have haddr : a.val = st0.pBetaCand + BitVec.ofNat 64 (8 * idx.toNat) :=
    ha.trans (bv64_addr_idx8 st0.pBetaCand idx)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold CoreBaseMem; exact sep_cm_beta_pull.symm ▸ (haddr ▸ hs.2))⟩

private theorem wp_cm_st_cur {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (idx : BitVec 64) {v : Arg Val i8} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = st0.pCurAssign + idx) (hi : idx.toNat < cBs.length)
    (hk : ∀ m', CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs (cBs.set idx.toNat v.val) Stk Rest
      m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m := by
  unfold CoreBaseMem at hm
  have hs := store_array (t := i8) v.val (by decide) hi (sep_cm_cur_pull ▸ hm)
  have haddr : a.val = st0.pCurAssign + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
    ha.trans (bv64_addr_idx1 st0.pCurAssign idx)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold CoreBaseMem; exact sep_cm_cur_pull.symm ▸ (haddr ▸ hs.2))⟩

private theorem wp_cm_ld_stk {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr stkBase : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs sBs : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs (array (t := i8) stkBase sBs) Rest m)
    (ha : a.val = stkBase + idx) (hi : idx.toNat < sBs.length)
    (hk : wp Γ Q X (k (sBs[idx.toNat]'hi)) m) : wp Γ Q X (.load i8 a k) m := by
  unfold CoreBaseMem at hm
  have hld := loadVal_array (t := i8) (by decide) hi (sep_cm_stk_pull ▸ hm)
  exact ⟨_, (ha.trans (bv64_addr_idx1 stkBase idx)) ▸ hld, hk⟩

private theorem wp_cm_st_stk {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr stkBase : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs sBs : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {v : Arg Val i8} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs (array (t := i8) stkBase sBs) Rest m)
    (ha : a.val = stkBase + idx) (hi : idx.toNat < sBs.length)
    (hk : ∀ m', CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs
      (array (t := i8) stkBase (sBs.set idx.toNat v.val)) Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m := by
  unfold CoreBaseMem at hm
  have hs := store_array (t := i8) v.val (by decide) hi (sep_cm_stk_pull ▸ hm)
  have haddr : a.val = stkBase + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
    ha.trans (bv64_addr_idx1 stkBase idx)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold CoreBaseMem; exact sep_cm_stk_pull.symm ▸ (haddr ▸ hs.2))⟩

private theorem sep_primal_pack {P L C S PH PB BC T RC W CJ G CA SK R : Mem 64 → Prop} :
    (P ⋆ L ⋆ ((C ⋆ S) ⋆ PH ⋆ PB ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ CJ ⋆ G ⋆ CA ⋆ SK) ⋆ R) =
      (P ⋆ L ⋆ BC ⋆ W ⋆ C ⋆ (S ⋆ PH ⋆ PB ⋆ T ⋆ RC ⋆ CJ ⋆ G ⋆ CA ⋆ SK ⋆ R)) := by
  simp only [sep_assoc]
  congr 1; congr 1
  rw [sep_lc PB BC, sep_lc PH BC, sep_lc S BC, sep_lc C BC]; congr 1
  rw [sep_lc RC W, sep_lc T W, sep_lc PB W, sep_lc PH W, sep_lc S W, sep_lc C W]

private theorem sep_ins_pack {P L ST PH PB BC T RC W CJ G CA SK R : Mem 64 → Prop} :
    (P ⋆ L ⋆ (ST ⋆ PH ⋆ PB ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ CJ ⋆ G ⋆ CA ⋆ SK) ⋆ R) =
      (ST ⋆ PH ⋆ PB ⋆ BC ⋆ (P ⋆ L ⋆ T ⋆ RC ⋆ W ⋆ CJ ⋆ G ⋆ CA ⋆ SK ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc L ST, sep_lc P ST]; congr 1
  rw [sep_lc L PH, sep_lc P PH]; congr 1
  rw [sep_lc L PB, sep_lc P PB]; congr 1
  rw [sep_lc L BC, sep_lc P BC]

/-! ## 1. Compact Sub-AST Slices (`c0_subexpr_slice!`) -/

private c0_subexpr_slice! dfsPopAndASlice from dfsPopAndASub at []
  cut [kStepA at [body 0, to_jnz 1, jnzF, to_group 1]]

private c0_subexpr_slice! dfsLoopSlice from dfsLoopSub at []
  cut [kPopA at [body 0, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1]]

private c0_subexpr_slice! dfsRootSlice from dfsRootSub at []
  cut [kLoop at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1]]

private c0_subexpr_slice! dfsCoreHeadSlice from bwen_l0_card_dfs_core_body at []
  cut [kRoot at [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

/-! ## 2. Slot Pop & Counting (`dfs_comp_pop_and_A_gen_wp`) -/

private theorem dfs_comp_pop_and_A_gen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters sp sp1 slotPtr : BitVec 64}
    {exactCard screenOn : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {lam0Ws : List (BitVec 64)} {st0 stL : BwenL0CardStateStruct}
    {sbL : L0CardBufs} {R : Mem 64 → Prop} {mL : Mem 64} {budgetCap : Nat}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hLeafClose : DfsLeafCloser Γ probPtr lam0Ptr stPtr tol flags leafIters exactCard screenOn
      ps pb P lam0 loVal hiVal lam0Ws st0 R)
    (hVal : ValidatedProb ps pb P)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hsp1Def : sp1 = sp - 1#64)
    (hslotDef : slotPtr = st0.pStackBuf + sp1 * strideBV)
    (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 1)
    (hNodesLt : stL.nodesExplored.toNat < maxNodes.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hBudg : stL.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat) ≤
      budgetCap)
    (hWfL : L0CardBufsWf P.n P.p 1 sbL) (hPtL : L0CardPtEq stL st0)
    (hPoolLe : stL.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stL.poolLen.toNat sbL.poolPHiWs sbL.poolBetaWs)
    (hMinL : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stL sbL
      (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat))
    (hStkInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stL.poolLen.toNat) (f64ValRat tol)
      (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat))
    (hmLFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stL sbL ⋆ R) mL)
    (hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
      (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
      stN'.nodesExplored.toNat = stL.nodesExplored.toNat + 1 → L0CardPtEq stN' st0 →
      stN'.poolLen.toNat ≤ 1 →
      PoolWordsFinite P.p stN'.poolLen.toNat sbN'.poolPHiWs sbN'.poolBetaWs →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs) spN.toNat →
      stN'.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) ≤
        budgetCap →
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN' sbN'
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stN'.poolLen.toNat) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stN' sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsPopAndASub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 slotPtr) mL := by
  subst hpBV hkBV hmBV hStrDef hCapDef hslotDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := le_bwenAlign8 P.p
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right (hPp.symm ▸ hPpMax) 7) (by decide)), hPp]
  have hsp1ToNat : sp1.toNat = sp.toNat - 1 := hsp1Def ▸ bv64_sub1_pos hspPos
  have hspEq : sp.toNat = sp1.toNat + 1 := (hsp1ToNat.symm ▸ Nat.sub_add_cancel hspPos).symm
  have hsp1Le : sp1.toNat ≤ P.p + 1 :=
    Nat.le_trans (hsp1ToNat ▸ Nat.sub_le sp.toNat 1) hspLe
  have hsp1Lt : sp1.toNat < P.p + 2 :=
    Nat.lt_of_le_of_lt hsp1Le (Nat.lt_succ_self (P.p + 1))
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStkSplit := array_i8_slot_split (base := st0.pStackBuf)
    hWfL.2.2.2.2.2.2.2.2.2 hsp1Lt rfl hPpMax rfl hStrBv
  let slotBs := (sbL.stackBs.drop (sp1.toNat * stride)).take stride
  have hslotLen : slotBs.length = stride := slot_slice_len hWfL.2.2.2.2.2.2.2.2.2 hsp1Lt
  have hslotGet : ∀ q : Fin P.p, slotBs.getD q.val 0#8 =
      sbL.stackBs.getD (sp1.toNat * stride + q.val) 0#8 := fun q => by
    dsimp only [slotBs]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      Nat.lt_of_lt_of_le q.isLt hpLeStr, ↓reduceIte]
  let ν := decodeStackSlot P.p stride sbL.stackBs sp1.toNat
  have hStkCons : decodeStack P.p stride sbL.stackBs sp.toNat =
      ν :: decodeStack P.p stride sbL.stackBs sp1.toNat := by
    rw [hspEq]; rfl
  have hDepthS : StackDepthInv (decodeStackSlot P.p stride sbL.stackBs) sp1.toNat :=
    fun k hk => hDepth k (Nat.lt_trans hk (hspEq ▸ Nat.lt_succ_self sp1.toNat))
  have hDepthA : undecCount ν + sp1.toNat ≤ P.p :=
    hDepth sp1.toNat (hspEq ▸ Nat.lt_succ_self sp1.toNat)
  rw [hStkCons] at hStkInv hMinL hBudg
  let slotBase : BitVec 64 := st0.pStackBuf + sp1 * strideBV
  let RestL : Mem 64 → Prop :=
    (array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
      array (t := i8) (slotBase + BitVec.ofNat 64 stride)
        ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
     CardDfsTail lam0Ptr ps pb lam0Ws st0 sbL.poolBetaWs sbL.thetaCandWs sbL.rCandWs
       sbL.w2nWs sbL.cjWs sbL.gWs R
  have hmLSlot : CoreBaseMem probPtr stPtr ps pb st0 stL sbL.poolPHiWs sbL.betaCandWs
      sbL.curAssignBs (array (t := i8) slotBase slotBs) RestL mL := by
    have hmLExp := (cardDfsFullMem_iff_expMem stL hPtL sbL mL).mp hmLFull
    unfold CardDfsExpMem at hmLExp
    unfold CoreBaseMem; dsimp only [RestL, slotBase, slotBs, stride, strideBV] at hStkSplit ⊢
    rw [hStkSplit] at hmLExp
    exact sep_stk_split ▸ hmLExp
  clear hmLFull
  change wp Γ Q X (dfsPopAndASlice probPtr stPtr ps.p slotBase
    (fun j k1 u zc => dfsStepASub probPtr lam0Ptr stPtr tol ps.p st0.cardK st0.poolM strideBV
      (ps.p + 2#64) exactCard screenOn leafIters (Jtop, ()) sp1 j k1 u zc)) mL
  unfold dfsPopAndASlice
  refine wp_loop_inv (ts := [i64, i64, i64, .bool])
    (fun (j, k1, u, zc, ()) mC =>
      j.toNat ≤ P.p ∧
      k1.toNat = prefixCount (fun q => ν q == .fixed1) j.toNat ∧
      u.toNat = prefixCount (fun q => ν q == .undec) j.toNat ∧
      (zc = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) ∧
      (zc = false → ∀ q : Fin P.p, q.val < j.toNat → ν q = .fixed1 →
        ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
      ∃ curBs : List (BitVec 8),
        curBs.length = stride ∧
        (∀ q : Fin P.p, q.val < j.toNat →
          curBs.getD q.val 0#8 = sbL.stackBs.getD (sp1.toNat * stride + q.val) 0#8) ∧
        CoreBaseMem probPtr stPtr ps pb st0 stL sbL.poolPHiWs sbL.betaCandWs curBs
          (array (t := i8) slotBase slotBs) RestL mC)
    (fun (j, _, _, _, ()) _ => P.p - j.toNat)
    (fun Jc hJc => by
      fsteps_straight
      exact hJc (0#64, 0#64, 0#64, false, ()) mL
        ⟨Nat.zero_le _, rfl, rfl, (fun h => nomatch h),
          (fun _ _ h => absurd h (Nat.not_lt_zero _)),
          sbL.curAssignBs, hWfL.2.2.2.2.2.2.2.2.1,
          (fun _ h => absurd h (Nat.not_lt_zero _)), hmLSlot⟩)
    (fun Jc (j, k1, u, zc, ()) mC ⟨hjLe, hk1, hu, hzcT, hzcF, curBs, hcurL, hcurEq, hmC⟩ ihC => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjUlt => ?_) (fun hjNotUlt => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ ult_true_lt hjUlt
    have hjStr : j.toNat < stride := Nat.lt_of_lt_of_le hjLt hpLeStr
    have hjSlot : j.toNat < slotBs.length := list_lt stride hslotLen hjStr
    have hjCur : j.toNat < curBs.length := list_lt stride hcurL hjStr
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt_maxP hjLt hPpMax
    have hk1Le : k1.toNat ≤ j.toNat := hk1 ▸ prefixCount_le _ _ hjLe
    have huLe : u.toNat ≤ j.toNat := hu ▸ prefixCount_le _ _ hjLe
    fsteps_straight
    refine wp_cm_ld_stk j hmC rfl hjSlot ?_
    let s := slotBs[j.toNat]'hjSlot
    let curBs' := curBs.set j.toNat s
    fsteps_straight
    refine wp_cm_ld_st_i64 17 st0.pCurAssign hmC rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_st_cur j hmC rfl hjCur fun m1 hm1 => ?_
    have hcurL' : curBs'.length = stride := by simp [curBs', hcurL]
    have hsEq : s = sbL.stackBs.getD (sp1.toNat * stride + j.toNat) 0#8 := by
      dsimp only [s]; rw [getElem_eq_getD slotBs 0#8 hjSlot rfl, hslotGet ⟨j.toNat, hjLt⟩]
    have hcurEq' : ∀ q : Fin P.p, q.val < j.toNat + 1 →
        curBs'.getD q.val 0#8 =
          sbL.stackBs.getD (sp1.toNat * stride + q.val) 0#8 := fun q hq => by
      dsimp only [curBs']; rw [list_set_getD_eq curBs 0#8 j.toNat q.val s hjCur]
      by_cases hqj : q.val = j.toNat
      · simp [hqj, hsEq]
      · simp only [hqj, ↓reduceIte]; exact hcurEq q (nat_lt_of_lt_succ_ne hq hqj)
    fsteps_straight
    refine wp_group_t (ts := [i64, i64, .bool]) fun J hJ => ?_
    have hJbody : ∀ (k1n un : BitVec 64) (zcn : Bool) (m2 : Mem 64),
        k1n.toNat = prefixCount (fun q => ν q == .fixed1) (j.toNat + 1) →
        un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
        (zcn = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
        (zcn = false → ∀ q : Fin P.p, q.val < j.toNat + 1 → ν q = .fixed1 →
          ¬(loVal q = 0 ∧ hiVal q = 0)) →
        CoreBaseMem probPtr stPtr ps pb st0 stL sbL.poolPHiWs sbL.betaCandWs curBs'
          (array (t := i8) slotBase slotBs) RestL m2 →
        J (k1n, un, zcn, ()) m2 := fun k1n un zcn m2 hk1n hun hztn hzfn hm2 =>
      hJ (k1n, un, zcn, ()) m2 (by
        fsteps_straight
        exact ihC (j + 1#64, k1n, un, zcn, ()) m2
          (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          ⟨hj1.symm ▸ hjLt, hj1.symm ▸ hk1n, hj1.symm ▸ hun, hztn,
            hj1.symm ▸ hzfn, curBs', hcurL', hj1.symm ▸ hcurEq', hm2⟩)
    clear hJ
    fsteps_straight
    refine wp_jnz_split (fun hsEq2B => ?_) (fun hsNe2B => ?_)
    · have hs2 : s = 2#8 :=
        (bv8_zext32_eq_iff s 2 (by decide)).mp (beq_iff_eq.mp hsEq2B)
      have hνj : ν ⟨j.toNat, hjLt⟩ = .fixed1 := by
        dsimp only [ν]; unfold decodeStackSlot; rw [← hsEq, hs2]; rfl
      have hk1_1 : (k1 + 1#64).toNat = k1.toNat + 1 :=
        bv64_add1_le_maxP (Nat.le_trans hk1Le hjLe) hPpMax
      fsteps_straight
      refine wp_group_t (ts := [.bool]) fun Jzc hJzc => ?_
      have hDoZc : ∀ (zcn : Bool),
          (zcn = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
          (zcn = false → ∀ q : Fin P.p, q.val < j.toNat + 1 → ν q = .fixed1 →
            ¬(loVal q = 0 ∧ hiVal q = 0)) →
          Jzc (zcn, ()) m1 := fun zcn hztn hzfn =>
        hJzc (zcn, ()) m1 (by
          fsteps_straight
          exact hJbody (k1 + 1#64) u zcn m1
            (by rw [hk1_1, hk1, prefixCount_succ _ hjLt, hνj]; rfl)
            (by rw [hu, prefixCount_succ _ hjLt, hνj]; exact (Nat.add_zero _).symm)
            hztn hzfn hm1)
      clear hJzc
      have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
      have hjLo : j.toNat < pb.loWs.length := list_lt P.p hLoL hjLt
      have hjHi : j.toNat < pb.hiWs.length := list_lt P.p hHiL hjLt
      have hloE := getElem_eq_getD pb.loWs 0#64 hjLo rfl
      have hhiE := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
      fsteps_straight
      refine wp_cm_ld_prob 8 ps.pLo hm1 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_cm_ld_lo j hm1 rfl hjLo ?_
      fsteps_straight
      refine wp_jnz_split (fun hlo0 => ?_) (fun hloNe0 => ?_)
      · fsteps_straight
        refine wp_cm_ld_prob 9 ps.pHi hm1 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_cm_ld_hi j hm1 rfl hjHi ?_
        fsteps_straight
        refine wp_jnz_split (fun hhi0 => ?_) (fun hhiNe0 => ?_)
        · fsteps_straight
          exact hDoZc true
            (fun _ => ⟨⟨j.toNat, hjLt⟩, hνj,
              decodeLoBound_eq_some_zero hC.2.2.2.2.2.2.1 (hloE ▸ hlo0),
              decodeHiBound_eq_some_zero hC.2.2.2.2.2.2.2 (hhiE ▸ hhi0)⟩)
            (fun h => nomatch h)
        · fsteps_straight
          exact hDoZc zc hzcT fun hf q hq hqf1 => by
            by_cases hqj : q.val = j.toNat
            · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
              have hd := hC.2.2.2.2.2.2.2; rw [hhi ⟨j.toNat, hjLt⟩] at hd
              exact not_zero_box_of_hi_ne_zero hd (hhiE ▸ hhiNe0)
            · exact hzcF hf q (nat_lt_of_lt_succ_ne hq hqj) hqf1
      · fsteps_straight
        exact hDoZc zc hzcT fun hf q hq hqf1 => by
          by_cases hqj : q.val = j.toNat
          · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
            have hd := hC.2.2.2.2.2.2.1; rw [hlo ⟨j.toNat, hjLt⟩] at hd
            exact not_zero_box_of_lo_ne_zero hd (hloE ▸ hloNe0)
          · exact hzcF hf q (nat_lt_of_lt_succ_ne hq hqj) hqf1
    · have hsNe2 : s ≠ 2#8 := fun h =>
        beq_eq_false_iff_ne.mp hsNe2B ((bv8_zext32_eq_iff s 2 (by decide)).mpr h)
      have hnf1 : (ν ⟨j.toNat, hjLt⟩ == .fixed1) = false := by
        cases hq : (ν ⟨j.toNat, hjLt⟩ == .fixed1)
        · rfl
        · exfalso; dsimp only [ν] at hq; unfold decodeStackSlot at hq
          rw [← hsEq] at hq; exact hsNe2 ((decodeNodeState_eq_fixed1_iff _).mp hq)
      have hzcF' : zc = false → ∀ q : Fin P.p, q.val < j.toNat + 1 → ν q = .fixed1 →
          ¬(loVal q = 0 ∧ hiVal q = 0) := fun hf q hq hqf1 => by
        by_cases hqj : q.val = j.toNat
        · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
          rw [hqf1] at hnf1; cases hnf1
        · exact hzcF hf q (nat_lt_of_lt_succ_ne hq hqj) hqf1
      fsteps_straight
      refine wp_group_t (ts := [i64]) fun Jelse hJelse => ?_
      have hDoElse : ∀ (un : BitVec 64),
          un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
          Jelse (un, ()) m1 := fun un hun =>
        hJelse (un, ()) m1 (by
          fsteps_straight
          exact hJbody k1 un zc m1
            (by rw [hk1, prefixCount_succ _ hjLt, hnf1]; exact (Nat.add_zero _).symm)
            hun hzcT hzcF' hm1)
      clear hJelse
      fsteps_straight
      refine wp_jnz_split (fun hsNe1B => ?_) (fun hsEq1B => ?_)
      · fsteps_straight
        have hsNe1 : s ≠ 1#8 := fun h =>
          bne_iff_ne.mp hsNe1B ((bv8_zext32_eq_iff s 1 (by decide)).mpr h)
        have hνu : ν ⟨j.toNat, hjLt⟩ = .undec := by
          dsimp only [ν]; unfold decodeStackSlot; rw [← hsEq]
          unfold decodeNodeState; simp [hsNe1, hsNe2]
        have hu_1 : (u + 1#64).toNat = u.toNat + 1 :=
          bv64_add1_le_maxP (Nat.le_trans huLe hjLe) hPpMax
        exact hDoElse (u + 1#64) (by rw [hu_1, hu, prefixCount_succ _ hjLt, hνu]; rfl)
      · fsteps_straight
        have hs1 : s = 1#8 :=
          (bv8_zext32_eq_iff s 1 (by decide)).mp (bne_eq_false_iff_eq.mp hsEq1B)
        have hν0 : ν ⟨j.toNat, hjLt⟩ = .fixed0 := by
          dsimp only [ν]; unfold decodeStackSlot; rw [← hsEq, hs1]; rfl
        exact hDoElse u (by rw [hu, prefixCount_succ _ hjLt, hν0]; exact (Nat.add_zero _).symm)
  · have hjEqP : j.toNat = P.p := eq_of_le_of_not_lt hjLe (hPp ▸ ult_false_not_lt hjNotUlt)
    have hCurEqSlot : decodeAssign P.p curBs = ν := by
      funext q; unfold decodeAssign; dsimp only [ν]; unfold decodeStackSlot
      rw [hcurEq q (hjEqP.symm ▸ q.isLt)]
    have hk1All : k1.toNat = nodeFixed1Count ν := by rw [hk1, hjEqP, prefixCount_full]; rfl
    have huAll : u.toNat = nodeUndecCount ν := by rw [hu, hjEqP, prefixCount_full]; rfl
    let sbC : L0CardBufs := { sbL with curAssignBs := curBs }
    have hWfC : L0CardBufsWf P.n P.p 1 sbC :=
      ⟨hWfL.1, hWfL.2.1, hWfL.2.2.1, hWfL.2.2.2.1, hWfL.2.2.2.2.1, hWfL.2.2.2.2.2.1,
        hWfL.2.2.2.2.2.2.1, hWfL.2.2.2.2.2.2.2.1, hcurL, hWfL.2.2.2.2.2.2.2.2.2⟩
    let stN : BwenL0CardStateStruct := { stL with nodesExplored := stL.nodesExplored + 1#64 }
    have hNodesN : stN.nodesExplored.toNat = stL.nodesExplored.toNat + 1 :=
      bv64_add1_toNat stL.nodesExplored (Nat.lt_of_le_of_lt hNodesLt maxNodes.isLt)
    fsteps_straight
    refine wp_cm_ld_st_i64 23 stL.nodesExplored hmC rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_st_nodes hmC rfl fun mN hmN => ?_
    have hmNExp : CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN sbC R mN := by
      unfold CardDfsExpMem; unfold CoreBaseMem at hmN
      dsimp only [stN, sbC, RestL, slotBase, slotBs, stride, strideBV] at hStkSplit hmN ⊢
      rw [hStkSplit]
      exact sep_stk_split.symm ▸ hmN
    have hmNFull := (cardDfsFullMem_iff_expMem stN hPtL sbC mN).mpr hmNExp
    have hMinC : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbC
        (decodeAssign P.p sbC.curAssignBs ::
          decodeStack P.p stride sbC.stackBs sp1.toNat) := by
      dsimp only [stN, sbC]; rw [hCurEqSlot]; exact hMinL
    have hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
        (decodeAssign P.p sbC.curAssignBs ::
          decodeStack P.p stride sbC.stackBs sp1.toNat) := by
      dsimp only [stN, sbC]; rw [hCurEqSlot]; exact hStkInv
    have hBudgN : stN.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (decodeAssign P.p sbC.curAssignBs ::
            decodeStack P.p stride sbC.stackBs sp1.toNat) ≤
        budgetCap + 1 := by
      dsimp only [sbC]; rw [hNodesN, hCurEqSlot, Nat.add_right_comm]
      exact Nat.add_le_add_right hBudg 1
    exact dfs_comp_stepA_gen_wp (Q := Q) (X := X) (hl0 := hl0) (hlo := hlo)
      (hhi := hhi) (sbC := sbC) (leafIters := leafIters) (j := j) (screenOn := screenOn)
      (budgetCap := budgetCap) hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen
      hPropose hLeafClose hVal hM1 hkLeP hlamLen hlamVal htolF htolNN rfl rfl rfl rfl rfl
      hExactDef hsp1Le hDepthS (by dsimp only [sbC]; rw [hCurEqSlot]; exact hDepthA)
      hBudgN hWfC hPtL hPoolLe hPoolFin (by dsimp only [sbC]; rw [hCurEqSlot]; exact hk1All)
      (by dsimp only [sbC]; rw [hCurEqSlot]; exact huAll)
      (fun ht => by dsimp only [sbC]; rw [hCurEqSlot]; exact hzcT ht)
      (fun hf q hq => by
        dsimp only [sbC] at hq; rw [hCurEqSlot] at hq
        exact hzcF hf q (hjEqP.symm ▸ q.isLt) hq)
      hMinC hInvC hmNFull
      (fun jN spN stN' sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hmN' =>
        hLoopBack jN spN stN' sbN' mN' h1 h2 (by rw [h3, hNodesN]) h4 h5 h6 h7 h8 h9 h10 hmN')

/-! ## 3. Generic Main DFS Loop (`dfs_comp_loop_gen_wp`) & Root Push (`dfs_comp_root_gen_wp`) -/

/-- **Generic Failure-Free DFS Loop Completeness WP (`M = 1`, `<= std3`):**
Works for ANY initial stack `[ν_root]` at `sp = 1` and ANY `budgetCap ≤ maxNodes` satisfying
`st2.nodesExplored + cardStackPotential K [ν_root] ≤ budgetCap` — directly enabling BOTH
polynomial `2 * binomSum p K - 1` bounds AND root-screened `p_surv` DFS continuation! -/
public theorem dfs_comp_loop_gen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters jInit : BitVec 64}
    {exactCard screenOn : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {β_feas : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 st2 : BwenL0CardStateStruct}
    {sb1 : L0CardBufs} {R : Mem 64 → Prop} {m2 : Mem 64} {budgetCap : Nat}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hLeafClose : DfsLeafCloser Γ probPtr lam0Ptr stPtr tol flags leafIters exactCard screenOn
      ps pb P lam0 loVal hiVal lam0Ws st0 R)
    (hVal : ValidatedProb ps pb P)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hBudgMax : budgetCap ≤ maxNodes.toNat)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags st0.cardK.toNat) β_feas)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hDepth0 : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs) 1)
    (hBudg0 : st2.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) ≤ budgetCap)
    (hWf1 : L0CardBufsWf P.n P.p 1 sb1) (hPt2 : L0CardPtEq st2 st0)
    (hPoolLe : st2.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p st2.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs)
    (hMin0 : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st2 sb1
      (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1))
    (hInitInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat) (f64ValRat tol)
      (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1))
    (hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st2 sb1 ⋆ R) m2)
    (hQ : ∀ (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
      L0CardBufsWf P.n P.p 1 sb' → L0CardPtEq st' st0 →
      st'.poolLen = 1#64 → PoolWordsFinite P.p 1 sb'.poolPHiWs sb'.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st' sb' ⋆ R) m' →
      f64IsFinite st'.minDLo = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs 1) (f64ValRat tol) [] →
      Q (true, ()) m') :
    wp Γ Q X (dfsLoopSub probPtr lam0Ptr stPtr tol maxNodes pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters jInit) m2 := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  let stride := bwenAlign8 P.p
  change wp Γ Q X (dfsLoopSlice stPtr maxNodes ((ps.p + 7#64) &&& ~~~7#64) jInit
    (fun Js sp1 slotPtr => dfsPopAndASub probPtr lam0Ptr stPtr tol ps.p st0.cardK st0.poolM
      ((ps.p + 7#64) &&& ~~~7#64) (ps.p + 2#64) exactCard screenOn leafIters Js sp1 slotPtr)) m2
  unfold dfsLoopSlice
  refine wp_loop_group (ts := [i64, i64])
    (fun k (_, sp, ()) mD =>
      sp.toNat ≤ P.p + 1 ∧
      ∃ (stL : BwenL0CardStateStruct) (sbL : L0CardBufs),
        L0CardBufsWf P.n P.p 1 sbL ∧
        stL.nodesExplored.toNat ≤ budgetCap ∧
        budgetCap - stL.nodesExplored.toNat = k ∧
        L0CardPtEq stL st0 ∧
        stL.poolLen.toNat ≤ 1 ∧
        PoolWordsFinite P.p stL.poolLen.toNat sbL.poolPHiWs sbL.poolBetaWs ∧
        StackDepthInv (decodeStackSlot P.p stride sbL.stackBs) sp.toNat ∧
        stL.nodesExplored.toNat +
          cardStackPotential st0.cardK.toNat (decodeStack P.p stride sbL.stackBs sp.toNat) ≤
          budgetCap ∧
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stL sbL
          (decodeStack P.p stride sbL.stackBs sp.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stL.poolLen.toNat) (f64ValRat tol)
          (decodeStack P.p stride sbL.stackBs sp.toNat) ∧
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stL sbL ⋆ R) mD)
    (fun Jt k (_, sp, ()) mD ihD hinvD => ?_) (fun Jt hJt => ?_)
  · rcases hinvD with ⟨hspLe, stL, sbL, hWfL, hNodesLe, hkEq, hPtL, hPoolLeL, hPoolFinL,
      hDepthL, hBudgL, hMinL, hStkInv, hmDFull⟩
    have hmD : CoreBaseMem probPtr stPtr ps pb st0 stL sbL.poolPHiWs sbL.betaCandWs
        sbL.curAssignBs (array (t := i8) st0.pStackBuf sbL.stackBs)
        (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbL.poolBetaWs sbL.thetaCandWs sbL.rCandWs
          sbL.w2nWs sbL.cjWs sbL.gWs R) mD :=
      (cardDfsFullMem_iff_expMem stL hPtL sbL mD).mp hmDFull
    refine wp_group_unit fun Jex hJex => ?_
    have hDoExit : (sp = 0#64 ∨ ¬(stL.nodesExplored.toNat < maxNodes.toNat)) → Jex () mD :=
      fun hExitCond => by
        have hsp0 : sp = 0#64 := by
          rcases hExitCond with h0 | hge
          · exact h0
          · exact Classical.byContradiction fun hne => by
              have hspPos : 0 < sp.toNat :=
                Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
              have hneNil : decodeStack P.p stride sbL.stackBs sp.toNat ≠ [] := by
                have h1 : sp.toNat = (sp.toNat - 1) + 1 := (Nat.sub_add_cancel hspPos).symm
                rw [h1]; intro hc; cases hc
              have hpos := cardStackPotential_pos_of_ne_nil st0.cardK.toNat hneNil
              have hltB : stL.nodesExplored.toNat < budgetCap :=
                Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) hBudgL
              exact hge (Nat.lt_of_lt_of_le hltB hBudgMax)
        have hsp0N : sp.toNat = 0 := by rw [hsp0]; rfl
        rw [hsp0N] at hMinL hStkInv
        have hMinFin : f64IsFinite stL.minDLo = true :=
          Classical.byContradiction fun hnf => by
            have hnfB : f64IsFinite stL.minDLo = false := Bool.eq_false_iff.mpr hnf
            exact strictUncoveredInv_empty_false hPoolLeL
              (decodePool_len P.p sbL.poolPHiWs sbL.poolBetaWs stL.poolLen.toNat)
              hStkInv.1 (fun hl1 => by rw [decodePool_pHi (hl1 ▸ Nat.lt_succ_self 0)])
              hFeasBox hFeasCard (hMinL.2.2 hnfB)
        have hLen1 : stL.poolLen = 1#64 := hMinL.2.1 hMinFin
        have hLen1N : stL.poolLen.toNat = 1 := by rw [hLen1]; rfl
        have hMinNotBad := (f64IsFinite_iff_expMask stL.minDLo).mp hMinFin
        refine hJex mD ?_
        fsteps_straight
        refine wp_group_unit fun _ _ => ?_
        fsteps_straight
        refine wp_jnz_t (by simp [hsp0]) ?_
        fsteps_straight
        refine wp_cm_ld_st_i64 21 stL.poolLen hmD rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_jnz_t (by rw [hLen1]; decide) ?_
        fsteps_straight
        refine wp_cm_ld_st_f64 22 stL.minDLo hmD rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_jnz_t (bne_iff_ne.mpr hMinNotBad) ?_
        fsteps_straight
        refine wp_cm_st_certified hmD rfl fun m1 hm1 => ?_
        fsteps_straight
        refine wp_cm_st_errCode hm1 rfl fun m2 hm2 => ?_
        fsteps_straight
        let stOk : BwenL0CardStateStruct :=
          { stL with cert := { stL.cert with certified := 1#64, errCode := 0#64 } }
        rw [hLen1N] at hPoolFinL hStkInv
        exact hQ stOk sbL m2 hWfL hPtL hLen1 hPoolFinL
          ((cardDfsFullMem_iff_expMem stOk hPtL sbL m2).mpr hm2) hMinFin hStkInv
    clear hJex
    fsteps_straight
    refine wp_jnz_split (fun hspPosB => ?_) (fun hspNotPosB => ?_)
    · have hspPos : 0 < sp.toNat := ult_true_lt hspPosB
      fsteps_straight
      refine wp_cm_ld_st_i64 23 stL.nodesExplored hmD rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_split (fun hNodesLtB => ?_) (fun hNodesGeB => ?_)
      · have hNodesLt : stL.nodesExplored.toNat < maxNodes.toNat := ult_true_lt hNodesLtB
        fsteps_straight
        refine wp_cm_ld_st_i64 18 st0.pStackBuf hmD rfl (by decide) rfl ?_
        fsteps_straight
        have hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
            (sbN' : L0CardBufs) (mN' : Mem 64),
            spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
            stN'.nodesExplored.toNat = stL.nodesExplored.toNat + 1 → L0CardPtEq stN' st0 →
            stN'.poolLen.toNat ≤ 1 →
            PoolWordsFinite P.p stN'.poolLen.toNat sbN'.poolPHiWs sbN'.poolBetaWs →
            StackDepthInv (decodeStackSlot P.p stride sbN'.stackBs) spN.toNat →
            stN'.nodesExplored.toNat +
              cardStackPotential st0.cardK.toNat
                (decodeStack P.p stride sbN'.stackBs spN.toNat) ≤
              budgetCap →
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN' sbN'
              (decodeStack P.p stride sbN'.stackBs spN.toNat) →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stN'.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p stride sbN'.stackBs spN.toNat) →
            (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0CardStateMem stPtr stN' sbN' ⋆ R) mN' →
            Jt (jN, spN, ()) mN' :=
          fun jN spN stN' sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hmN' =>
            have hNle : stN'.nodesExplored.toNat ≤ budgetCap :=
              Nat.le_trans (Nat.le_add_right _ _) h8
            have hLlt : stL.nodesExplored.toNat < budgetCap := by rw [h3] at hNle; exact hNle
            ihD (budgetCap - stN'.nodesExplored.toNat) (jN, spN, ()) mN'
              (hkEq ▸ h3.symm ▸ nat_sub_succ_lt hLlt)
              ⟨h1, stN', sbN', h2, hNle, rfl, h4, h5, h6, h7, h8, h9, h10, hmN'⟩
        exact dfs_comp_pop_and_A_gen_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
          (maxNodes := maxNodes) (sp := sp) (budgetCap := budgetCap)
          hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen hPropose hLeafClose
          hVal hM1 hkLeP hlamLen hlamVal htolF htolNN rfl rfl rfl rfl rfl hExactDef rfl rfl
          hspPos hspLe hNodesLt hDepthL hBudgL hWfL hPtL hPoolLeL hPoolFinL hMinL hStkInv
          hmDFull hLoopBack
      · fsteps_straight
        exact hDoExit (Or.inr (ult_false_not_lt hNodesGeB))
    · fsteps_straight
      have h0 : sp.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp (ult_false_not_lt hspNotPosB))
      exact hDoExit (Or.inl (BitVec.eq_of_toNat_eq h0))
  · fsteps_straight
    exact hJt (budgetCap - st2.nodesExplored.toNat) (jInit, 1#64, ()) m2
      ⟨Nat.le_add_left 1 P.p, st2, sb1, hWf1, Nat.le_trans (Nat.le_add_right _ _) hBudg0, rfl,
        hPt2, hPoolLe, hPoolFin, hDepth0, hBudg0, hMin0, hInitInv, hm2Full⟩

private theorem dfs_comp_root_gen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters : BitVec 64}
    {exactCard screenOn : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {β_feas : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stS : BwenL0CardStateStruct}
    {sbS : L0CardBufs} {R : Mem 64 → Prop} {mS : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hLeafClose : DfsLeafCloser Γ probPtr lam0Ptr stPtr tol flags leafIters exactCard screenOn
      ps pb P lam0 loVal hiVal lam0Ws st0 R)
    (hVal : ValidatedProb ps pb P)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hBudgMax : cardTreeBound P.p st0.cardK.toNat ≤ maxNodes.toNat)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags st0.cardK.toNat) β_feas)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hWfS : L0CardBufsWf P.n P.p 1 sbS) (hPtS : L0CardPtEq stS st0)
    (hPoolLe : stS.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stS.poolLen.toNat sbS.poolPHiWs sbS.poolBetaWs)
    (hPoolVal : UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbS.poolPHiWs sbS.poolBetaWs stS.poolLen.toNat))
    (hmSFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stS sbS ⋆ R) mS)
    (hQ : ∀ (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
      L0CardBufsWf P.n P.p 1 sb' → L0CardPtEq st' st0 →
      st'.poolLen = 1#64 → PoolWordsFinite P.p 1 sb'.poolPHiWs sb'.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st' sb' ⋆ R) m' →
      f64IsFinite st'.minDLo = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs 1) (f64ValRat tol) [] →
      Q (true, ()) m') :
    wp Γ Q X (dfsRootSub probPtr lam0Ptr stPtr tol maxNodes pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters) mS := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hmSExp : CoreBaseMem probPtr stPtr ps pb st0 stS sbS.poolPHiWs sbS.betaCandWs
      sbS.curAssignBs (array (t := i8) st0.pStackBuf sbS.stackBs)
      (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbS.poolBetaWs sbS.thetaCandWs sbS.rCandWs
        sbS.w2nWs sbS.cjWs sbS.gWs R) mS :=
    (cardDfsFullMem_iff_expMem stS hPtS sbS mS).mp hmSFull
  clear hmSFull
  change wp Γ Q X (dfsRootSlice stPtr ps.p
    (fun jInit => dfsLoopSub probPtr lam0Ptr stPtr tol maxNodes ps.p st0.cardK st0.poolM
      ((ps.p + 7#64) &&& ~~~7#64) (ps.p + 2#64) exactCard screenOn leafIters jInit)) mS
  unfold dfsRootSlice
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) m1 =>
      j.toNat ≤ P.p ∧
      ∃ sbs : List (BitVec 8),
        sbs.length = (P.p + 2) * bwenAlign8 P.p ∧
        (∀ k : Fin P.p, k.val < j.toNat → sbs.getD k.val 0#8 = 0#8) ∧
        CoreBaseMem probPtr stPtr ps pb st0 stS sbS.poolPHiWs sbS.betaCandWs
          sbS.curAssignBs (array (t := i8) st0.pStackBuf sbs)
          (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbS.poolBetaWs sbS.thetaCandWs sbS.rCandWs
            sbS.w2nWs sbS.cjWs sbS.gWs R) m1)
    (fun (j, ()) _ => P.p - j.toNat)
    (fun Jr hJr => by
      fsteps_straight
      exact hJr (0#64, ()) mS
        ⟨Nat.zero_le _, sbS.stackBs, hWfS.2.2.2.2.2.2.2.2.2,
          fun _ h => absurd h (Nat.not_lt_zero _), hmSExp⟩)
    (fun Jr (j, ()) m1 ⟨hjLe, sbs, hsbsL, hZero, hm1⟩ ih1 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjUlt => ?_) (fun hjNotUlt => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ ult_true_lt hjUlt
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt_maxP hjLt hPpMax
    have hstkGeP : P.p ≤ sbs.length := by
      rw [hsbsL]
      exact Nat.le_trans (Nat.le_add_right P.p 2)
        (Nat.le_mul_of_pos_right (P.p + 2) (Nat.lt_of_lt_of_le P.hp.1 (le_bwenAlign8 P.p)))
    have hjSbs : j.toNat < sbs.length := Nat.lt_of_lt_of_le hjLt hstkGeP
    fsteps_straight
    refine wp_cm_ld_st_i64 18 st0.pStackBuf hm1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_st_stk j hm1 rfl hjSbs fun m1' hm1' => ?_
    fsteps_straight
    let sbs' := sbs.set j.toNat 0#8
    refine ih1 (j + 1#64, ()) m1' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨hj1.symm ▸ hjLt, sbs', by simp [sbs', hsbsL], fun k hk => ?_, hm1'⟩
    rw [hj1] at hk; dsimp only [sbs']
    rw [list_set_getD_eq sbs 0#8 j.toNat k.val 0#8 hjSbs]
    by_cases hkj : k.val = j.toNat
    · simp [hkj]
    · simp only [hkj, ↓reduceIte]; exact hZero k (nat_lt_of_lt_succ_ne hk hkj)
  · have hjEqP : j.toNat = P.p := eq_of_le_of_not_lt hjLe (hPp ▸ ult_false_not_lt hjNotUlt)
    have hRootAll : ∀ k : Fin P.p, sbs.getD k.val 0#8 = 0#8 :=
      fun k => hZero k (hjEqP.symm ▸ k.isLt)
    let sb1 : L0CardBufs := { sbS with stackBs := sbs }
    have hWf1 : L0CardBufsWf P.n P.p 1 sb1 :=
      ⟨hWfS.1, hWfS.2.1, hWfS.2.2.1, hWfS.2.2.2.1, hWfS.2.2.2.2.1, hWfS.2.2.2.2.2.1,
        hWfS.2.2.2.2.2.2.1, hWfS.2.2.2.2.2.2.2.1, hWfS.2.2.2.2.2.2.2.2.1, hsbsL⟩
    let st2 : BwenL0CardStateStruct :=
      { stS with minDLo := ivPInfBits, nodesExplored := 0#64 }
    have hRootEq : decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1 = [fun _ => .undec] :=
      decodeStack_root sbs hRootAll
    have hDepth0 : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs) 1 := by
      intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have hslot : decodeStackSlot P.p (bwenAlign8 P.p) sbs 0 = fun _ => .undec := by
        funext q; unfold decodeStackSlot
        simp only [Nat.zero_mul, Nat.zero_add, hRootAll q]; rfl
      dsimp only [sb1]; rw [hslot, undecCount_all_undec, Nat.add_zero]; exact Nat.le_refl _
    have hBudg0 : st2.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) ≤
        cardTreeBound P.p st0.cardK.toNat := by
      have h0 : st2.nodesExplored.toNat = 0 := rfl
      rw [h0, Nat.zero_add, hRootEq, cardStackPotential_root]; exact Nat.le_refl _
    have hMin0 : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st2 sb1
        (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) := by
      rw [hRootEq]; exact dfsCompPoolMin_root rfl
    have hInitInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) := by
      rw [hRootEq]; exact unifiedL0_topm_init_of_valid hPoolVal
    fsteps_straight
    refine wp_cm_st_minDLo hm1 rfl fun m1a hm1a => ?_
    fsteps_straight
    refine wp_cm_st_nodes hm1a rfl fun m2 hm2 => ?_
    fsteps_straight
    have hm2Full := (cardDfsFullMem_iff_expMem st2 hPtS sb1 m2).mpr hm2
    exact dfs_comp_loop_gen_wp (Q := Q) (X := X) (hl0 := hl0) (hlo := hlo)
      (hhi := hhi) (β_feas := β_feas) (st2 := st2) (jInit := j)
      (budgetCap := cardTreeBound P.p st0.cardK.toNat)
      hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen hPropose hLeafClose
      hVal hM1 hkLeP hlamLen hlamVal htolF htolNN hBudgMax hFeasBox hFeasCard
      rfl rfl rfl rfl rfl hExactDef hDepth0 hBudg0 hWf1 hPtS
      hPoolLe hPoolFin hMin0 hInitInv hm2Full hQ

/-! ## 4. Generic Main Entry (`bwen_l0_card_dfs_core_gen_wp`) & S3-B Wrapper (`<= std3`) -/

/-- **Generic DFS Core Completeness WP (`M = 1`, `<= std3`):** Parameterized by zero-seed primal
discharge (`hZeroPrimal`) and complete-leaf closure (`hLeafClose`), shared verbatim by S3-B &
CR-3! -/
public theorem bwen_l0_card_dfs_core_gen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol maxNodes flags : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {β_feas : RVec P.p} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0CardStateStruct} {sb0 : L0CardBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hZeroPrimal : ∀ (bW : List (BitVec 64)) (mZ : Mem 64) (Q' : Post [.bool]) (R' : Mem 64 → Prop),
      bW.length = P.p → (∀ q : Fin P.p, bW.getD q.val 0#64 = 0#64) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 st0.pBetaCand bW ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
        BwenCertOutMem stPtr st0.cert ⋆ R') mZ →
      (∀ (w2n1 : List (BitVec 64)) (cert1 : BwenCertOutStruct) (m1 : Mem 64),
        w2n1.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 st0.pBetaCand bW ⋆ array64 st0.pWork2n w2n1 ⋆
          BwenCertOutMem stPtr cert1 ⋆ R') m1 →
        f64IsFinite cert1.P_hi = true →
        P.BoxFeas (fun q => f64ValRat (bW.getD q.val 0#64)) →
        unifiedL0Obj P lam0 (fun q => f64ValRat (bW.getD q.val 0#64)) ≤ f64ValRat cert1.P_hi →
        Q' (true, ()) m1) →
      Γ "bwen_l0_card_primal_upper" [i64, i64, i64, i64, i64] [.bool]
        (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mZ Q' X)
    (hLeafClose : ∀ (li3 : BitVec 64) (screenOn : Bool),
      (li3 &&& l0CardSweepMask).toNat = l0CardEffLeafIters flags →
      ((li3 &&& l0CardSweepExact) != 0#64) = ((flags &&& 1#64) != 0#64) →
      DfsLeafCloser Γ probPtr lam0Ptr stPtr tol flags li3 ((flags &&& 1#64) != 0#64) screenOn
        ps pb P lam0 loVal hiVal lam0Ws st0 R)
    (hm : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st0 sb0 ⋆ R) mem)
    (hVal : ValidatedProb ps pb P) (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hPoolLe0 : st0.poolLen.toNat ≤ 1) (hWf0 : L0CardBufsWf P.n P.p 1 sb0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hPoolFin0 : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hPoolVal0 : UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat))
    (hBudgMax : cardTreeBound P.p st0.cardK.toNat ≤ maxNodes.toNat)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags st0.cardK.toNat) β_feas)
    (hQ : ∀ (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
      L0CardBufsWf P.n P.p 1 sb' → L0CardPtEq st' st0 →
      st'.poolLen = 1#64 → PoolWordsFinite P.p 1 sb'.poolPHiWs sb'.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st' sb' ⋆ R) m' →
      f64IsFinite st'.minDLo = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs 1) (f64ValRat tol) [] →
      Q (true, ()) m') :
    Func.wp Γ bwen_l0_card_dfs_core_body (probPtr, lam0Ptr, stPtr, tol, maxNodes, flags, ())
      mem Q X := by
  unfold Func.wp
  change wp Γ Q X (dfsCoreHeadSlice probPtr lam0Ptr stPtr flags
    (fun pBV kBV mBV strideBV stackCap exactCard screenOn leafIters =>
      dfsRootSub probPtr lam0Ptr stPtr tol maxNodes pBV kBV mBV strideBV stackCap
        exactCard screenOn leafIters)) mem
  unfold dfsCoreHeadSlice
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hPt0 : L0CardPtEq st0 st0 := l0CardPtEq_refl st0
  have hm0 : CoreBaseMem probPtr stPtr ps pb st0 st0 sb0.poolPHiWs sb0.betaCandWs
      sb0.curAssignBs (array (t := i8) st0.pStackBuf sb0.stackBs)
      (CardDfsTail lam0Ptr ps pb lam0Ws st0 sb0.poolBetaWs sb0.thetaCandWs sb0.rCandWs
        sb0.w2nWs sb0.cjWs sb0.gWs R) mem :=
    (cardDfsFullMem_iff_expMem st0 hPt0 sb0 mem).mp hm
  let raw := ((flags >>> 16) &&& l0CardSweepMask).toNat
  let exactCard := ((flags &&& 1#64) != 0#64)
  fsteps_straight
  refine wp_cm_ld_prob 1 ps.p hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_cm_ld_st_i64 19 st0.cardK hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_cm_ld_st_i64 20 st0.poolM hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_join_same (ts := [i64])
    (fun (li1, ()) => li1.toNat = if raw = 0 then l0CardDefLeafIt else raw)
    ?_ (fun J1 hJ1 => by
      fsteps_straight
      refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
      · fsteps_straight
        have hr0 : raw = 0 := congrArg BitVec.toNat (beq_iff_eq.mp h0B)
        exact hJ1 (256#64, ()) (by simp only [hr0, ↓reduceIte]; rfl)
      · fsteps_straight
        have hrne : raw ≠ 0 := fun h =>
          beq_eq_false_iff_ne.mp hneB (BitVec.eq_of_toNat_eq h)
        exact hJ1 (_, ()) (by simp only [hrne, ↓reduceIte]; rfl))
  rintro _ ⟨li1, ⟨⟩⟩ hli1
  fsteps_straight
  refine wp_join_same (ts := [i64])
    (fun (li2, ()) => li2.toNat = l0CardEffLeafIters flags)
    ?_ (fun J2 hJ2 => by
      fsteps_straight
      refine wp_jnz_split (fun hgtB => ?_) (fun hleB => ?_)
      · fsteps_straight
        exact hJ2 (4294967296#64, ()) (l0CardEffLeafIters_gt_cap hli1 (ult_true_lt hgtB))
      · fsteps_straight
        exact hJ2 (li1, ()) (l0CardEffLeafIters_le_cap hli1 (ult_false_not_lt hleB)))
  rintro _ ⟨li2, ⟨⟩⟩ hli2
  have hli2Bd : 1 ≤ li2.toNat ∧ li2.toNat ≤ l0CardMaxLeafIt :=
    hli2.symm ▸ l0CardEffLeafIters_bounds flags
  fsteps_straight
  refine wp_join_same (ts := [i64])
    (fun (li3, ()) => (li3 &&& l0CardSweepMask).toNat = l0CardEffLeafIters flags ∧
      ((li3 &&& l0CardSweepExact) != 0#64) = exactCard)
    ?_ (fun J3 hJ3 => by
      have hAndMask := li2_and_sweepMask hli2Bd.2
      have hBit63Zero := li2_and_sweepExact hli2Bd.2
      fsteps_straight
      refine wp_jnz_split (fun hExB => ?_) (fun hExFB => ?_)
      · fsteps_straight
        refine hJ3 (li2 ||| l0CardSweepExact, ()) ?_
        have hEx : exactCard = true := hExB
        rw [hEx]
        refine ⟨?_, ?_⟩
        · change ((li2 ||| l0CardSweepExact) &&& l0CardSweepMask).toNat =
            l0CardEffLeafIters flags
          rw [← hli2, BitVec.and_or_distrib_right,
            show (l0CardSweepExact &&& l0CardSweepMask) = 0#64 by decide,
            BitVec.or_zero, hAndMask]
        · change (((li2 ||| l0CardSweepExact) &&& l0CardSweepExact) != 0#64) = true
          rw [BitVec.and_or_distrib_right, hBit63Zero, BitVec.zero_or]; decide
      · fsteps_straight
        refine hJ3 (li2, ()) ?_
        have hEx : exactCard = false := hExFB
        rw [hEx]
        exact ⟨by rw [← hli2, hAndMask], by rw [hBit63Zero]; rfl⟩)
  rintro _ ⟨li3, ⟨⟩⟩ ⟨hli3Sw, hli3Ex⟩
  fsteps_straight
  refine wp_group_unit fun Jseed hJseed => ?_
  have hDoSeed : ∀ (stS : BwenL0CardStateStruct) (sbS : L0CardBufs) (mS : Mem 64),
      L0CardBufsWf P.n P.p 1 sbS → L0CardPtEq stS st0 →
      stS.poolLen.toNat ≤ 1 →
      PoolWordsFinite P.p stS.poolLen.toNat sbS.poolPHiWs sbS.poolBetaWs →
      UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbS.poolPHiWs sbS.poolBetaWs stS.poolLen.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stS sbS ⋆ R) mS →
      Jseed () mS := fun stS sbS mS hWfS hPtS hLenS hFinS hValS hmS =>
    hJseed mS (dfs_comp_root_gen_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
      (β_feas := β_feas) hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen
      hPropose (hLeafClose li3 _ hli3Sw hli3Ex) hVal hM1 hkLeP hlamLen hlamVal
      htolF htolNN hBudgMax hFeasBox hFeasCard rfl rfl rfl rfl rfl rfl
      hWfS hPtS hLenS hFinS hValS hmS hQ)
  have hSkipSeed : Jseed () mem :=
    hDoSeed st0 sb0 mem hWf0 hPt0 hPoolLe0 hPoolFin0 hPoolVal0 hm
  clear hJseed
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hSkipSeed) fun hExFB => ?_
  have hFlag0 : (flags &&& 1#64) = 0#64 := bne_eq_false_iff_eq.mp hExFB
  have hMode0 : decodeCardMode flags st0.cardK.toNat = .atMost st0.cardK.toNat :=
    decodeCardMode_eq_atMost hFlag0
  fsteps_straight
  refine wp_cm_ld_st_i64 21 st0.poolLen hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hSkipSeed)
  fsteps_straight
  refine wp_loop_inv (ts := [i64])
    (fun (jz, ()) mZ =>
      jz.toNat ≤ P.p ∧
      ∃ bW : List (BitVec 64),
        bW.length = P.p ∧
        (∀ q : Fin P.p, q.val < jz.toNat → bW.getD q.val 0#64 = 0#64) ∧
        CoreBaseMem probPtr stPtr ps pb st0 st0 sb0.poolPHiWs bW
          sb0.curAssignBs (array (t := i8) st0.pStackBuf sb0.stackBs)
          (CardDfsTail lam0Ptr ps pb lam0Ws st0 sb0.poolBetaWs sb0.thetaCandWs sb0.rCandWs
            sb0.w2nWs sb0.cjWs sb0.gWs R) mZ)
    (fun (jz, ()) _ => P.p - jz.toNat)
    (fun Jz hJz => by
      fsteps_straight
      exact hJz (0#64, ()) mem
        ⟨Nat.zero_le _, sb0.betaCandWs, hWf0.2.2.1,
          fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩)
    (fun Jz (jz, ()) mZ ⟨hjzLe, bW, hbWL, hbZ, hmZ⟩ ihZ => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjzUlt => ?_) (fun hjzNotUlt => ?_)
  · have hjLt : jz.toNat < P.p := hPp ▸ ult_true_lt hjzUlt
    have hj1 : (jz + 1#64).toNat = jz.toNat + 1 := bv64_add1_lt_maxP hjLt hPpMax
    have hjB : jz.toNat < bW.length := list_lt P.p hbWL hjLt
    fsteps_straight
    refine wp_cm_ld_st_i64 11 st0.pBetaCand hmZ rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_st_beta jz hmZ rfl hjB fun mZ' hmZ' => ?_
    fsteps_straight
    let bW' := bW.set jz.toNat 0#64
    refine ihZ (jz + 1#64, ()) mZ' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨hj1.symm ▸ hjLt, bW', by simp [bW', hbWL], fun q hq => ?_, hmZ'⟩
    rw [hj1] at hq; dsimp only [bW']
    rw [list_set_getD_eq bW 0#64 jz.toNat q.val 0#64 hjB]
    by_cases hqj : q.val = jz.toNat
    · simp [hqj]
    · simp only [hqj, ↓reduceIte]; exact hbZ q (nat_lt_of_lt_succ_ne hq hqj)
  · have hjzEqP : jz.toNat = P.p := eq_of_le_of_not_lt hjzLe (hPp ▸ ult_false_not_lt hjzNotUlt)
    have hbAll0 : ∀ q : Fin P.p, bW.getD q.val 0#64 = 0#64 :=
      fun q => hbZ q (hjzEqP.symm ▸ q.isLt)
    have hBetaF0 : ∀ q : Fin P.p, f64IsFinite (bW.getD q.val 0#64) = true :=
      fun q => by rw [hbAll0 q]; exact f64IsFinite_zero
    let sbZ : L0CardBufs := { sb0 with betaCandWs := bW }
    have hWfZ : L0CardBufsWf P.n P.p 1 sbZ :=
      ⟨hWf0.1, hWf0.2.1, hbWL, hWf0.2.2.2.1, hWf0.2.2.2.2.1,
        hWf0.2.2.2.2.2.1, hWf0.2.2.2.2.2.2.1, hWf0.2.2.2.2.2.2.2.1,
        hWf0.2.2.2.2.2.2.2.2.1, hWf0.2.2.2.2.2.2.2.2.2⟩
    fsteps_straight
    refine wp_cm_ld_st_i64 11 st0.pBetaCand hmZ rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_ld_st_i64 14 st0.pWork2n hmZ rfl (by decide) rfl ?_
    fsteps_straight
    have hmPrCall :
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 st0.pBetaCand bW ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
          BwenCertOutMem stPtr st0.cert ⋆
          (array64 (stPtr + 72#64)
              [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand,
               st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf,
               st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
               st0.poolM, st0.poolLen, st0.minDLo,
               st0.nodesExplored] ⋆
            array64 st0.pPoolPHi sb0.poolPHiWs ⋆
            array64 st0.pPoolBeta sb0.poolBetaWs ⋆
            array64 st0.pThetaCand sb0.thetaCandWs ⋆
            array64 st0.pRCand sb0.rCandWs ⋆
            array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pGBuf sb0.gWs ⋆
            array (t := i8) st0.pCurAssign sb0.curAssignBs ⋆
            array (t := i8) st0.pStackBuf sb0.stackBs ⋆ R)) mZ := by
      have h1 := (cardDfsFullMem_iff_expMem st0 hPt0 sbZ mZ).mpr hmZ
      unfold L0CardStateMem at h1; rw [cardStateMem_split_cert] at h1
      exact sep_primal_pack ▸ h1
    refine head_wp_call
      (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ())) rfl
      (hZeroPrimal bW mZ _ _ hbWL hbAll0 hmPrCall
        fun w2n1 cert1 m1 hw2nL hm1 hPHiF hBox0 hObj0 => ?_)
    let st1 : BwenL0CardStateStruct := { st0 with cert := cert1 }
    let sb1 : L0CardBufs := { sbZ with w2nWs := w2n1 }
    have hWf1 : L0CardBufsWf P.n P.p 1 sb1 :=
      ⟨hWfZ.1, hWfZ.2.1, hWfZ.2.2.1, hWfZ.2.2.2.1, hWfZ.2.2.2.2.1,
        hw2nL, hWfZ.2.2.2.2.2.2.1, hWfZ.2.2.2.2.2.2.2.1,
        hWfZ.2.2.2.2.2.2.2.2.1, hWfZ.2.2.2.2.2.2.2.2.2⟩
    have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
      unfold L0CardStateMem; rw [cardStateMem_split_cert]
      exact sep_primal_pack.symm ▸ hm1
    clear hm1 hmZ hmPrCall
    have hβ0Eq : (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) =
        fun _ => (0 : Rat) := by
      funext q; rw [hbAll0 q, f64ValRat_zero]
    have hCard0 : CardFeas (decodeCardMode flags st0.cardK.toNat)
        (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) := by
      rw [hMode0, hβ0Eq]; unfold CardFeas; rw [supportCount_zero]
      exact Nat.zero_le _
    have hm1Exp : CoreBaseMem probPtr stPtr ps pb st0 st1 sb1.poolPHiWs sb1.betaCandWs
        sb1.curAssignBs (array (t := i8) st0.pStackBuf sb1.stackBs)
        (CardDfsTail lam0Ptr ps pb lam0Ws st0 sb1.poolBetaWs sb1.thetaCandWs sb1.rCandWs
          sb1.w2nWs sb1.cjWs sb1.gWs R) m1 :=
      (cardDfsFullMem_iff_expMem st1 hPt0 sb1 m1).mp hm1Full
    fsteps_straight
    refine wp_jnz_t rfl ?_
    fsteps_straight
    refine wp_cm_ld_st_i64 11 st0.pBetaCand hm1Exp rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_ld_st_f64 1 cert1.P_hi hm1Exp rfl (by decide) rfl ?_
    fsteps_straight
    have hmInsCall :
        (BwenL0CardStateMem stPtr st1 ⋆
          array64 st1.pPoolPHi sb1.poolPHiWs ⋆
          array64 st1.pPoolBeta sb1.poolBetaWs ⋆
          array64 st0.pBetaCand sb1.betaCandWs ⋆
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            array64 st1.pThetaCand sb1.thetaCandWs ⋆
            array64 st1.pRCand sb1.rCandWs ⋆
            array64 st1.pWork2n sb1.w2nWs ⋆
            array64 st1.pCjBuf sb1.cjWs ⋆
            array64 st1.pGBuf sb1.gWs ⋆
            array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
            array (t := i8) st1.pStackBuf sb1.stackBs ⋆ R)) m1 := by
      unfold L0CardStateMem at hm1Full
      exact sep_ins_pack ▸ hm1Full
    refine head_wp_call
      (vs := (stPtr, st0.pBetaCand, cert1.P_hi, ps.p, st0.poolM, ())) rfl
      (hPoolInsC (stPtr, st0.pBetaCand, cert1.P_hi, ps.p, st0.poolM, ()) m1 _ X
        ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs, sb1.betaCandWs, _,
          hmInsCall, by rw [hPp]; exact P.hp.1,
          by rw [hPp]; exact hPpMax, hM1, hPoolLe0, hWf1.1,
          by rw [hPp]; simpa using hWf1.2.1,
          by rw [hPp]; exact hWf1.2.2.1,
          by rw [hPp]; exact hPoolFin0, hPHiF,
          fun q => hBetaF0 ⟨q.val, by rw [← hPp]; exact q.isLt⟩,
          fun pHiWs2 pBetaWs2 m2 hpHiL2 hpBetaL2 hFin2 _ _ hm2 hPost => ?_⟩)
    let st2 : BwenL0CardStateStruct := { st1 with poolLen := 1#64 }
    let sb2 : L0CardBufs :=
      { sb1 with poolPHiWs := pHiWs2, poolBetaWs := pBetaWs2 }
    have hFin2' : PoolWordsFinite P.p 1 pHiWs2 pBetaWs2 := by
      rw [← hPp]; exact hFin2
    have hVal2 : UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs 1) := by
      have hTr : ∀ pN : Nat, pN = P.p →
          (let pool0 := decodePool pN sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat
           let pool' := decodePool pN pHiWs2 pBetaWs2 1
           let cand : TopMEntry pN :=
             ⟨fun j => f64ValRat (bW.getD j.val 0#64), f64ValRat cert1.P_hi⟩
           (∀ a b : Nat, a ≤ b → b < st1.poolLen.toNat → pool0.pHi a ≤ pool0.pHi b) →
           (∀ a b : Nat, a < st1.poolLen.toNat → b < st1.poolLen.toNat → a ≠ b →
             ¬ suppEq (pool0.beta a) (pool0.beta b)) →
           pool' = pool0 ∨
           (∃ idx : Nat, idx < st1.poolLen.toNat ∧
             suppEq cand.beta (pool0.beta idx) ∧ cand.pHi ≤ pool0.pHi idx ∧
             pool' = poolUpdateSameSupp pool0 idx cand) ∨
           ((∀ a : Nat, a < st1.poolLen.toNat → ¬ suppEq cand.beta (pool0.beta a)) ∧
             (st1.poolLen.toNat < 1 ∨ (st1.poolLen.toNat = 1 ∧ cand.pHi ≤ pool0.pHi 0)) ∧
             pool' = poolInsertDistinct 1 pool0 cand)) →
          UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) 1
            (decodePool P.p pHiWs2 pBetaWs2 1) := by
        rintro _ rfl hP2
        exact pool_valid_of_insert_post (M := 1)
          (pool0 := decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          (pool' := decodePool P.p pHiWs2 pBetaWs2 1)
          (cand := ⟨fun j => f64ValRat (bW.getD j.val 0#64), f64ValRat cert1.P_hi⟩)
          hPoolVal0 (decodePool_len P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          hBox0 hCard0 hObj0 hP2
      exact hTr ps.p.toNat hPp hPost
    fsteps_straight
    refine hDoSeed st2 sb2 m2
      ⟨hpHiL2, by rw [hPp] at hpBetaL2; simpa using hpBetaL2,
        hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
        hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1,
        hWf1.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.2⟩
      hPt0 (by change (1#64 : BitVec 64).toNat ≤ 1; decide) hFin2' hVal2 ?_
    unfold L0CardStateMem; exact sep_ins_pack.symm ▸ hm2

/-- **Master DFS Completeness WP (`bwen_l0_card_dfs_core_comp_wp`, `<= std3`):**
Proves unconditional `return true` + certified `M = 1` global `tol`-optimality for BOTH `.atMost K`
and `.exact K` under `L0CardCompleteRegime` and `cardTreeBound P.p K ≤ maxNodes`. -/
public theorem bwen_l0_card_dfs_core_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPrimalC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hConjC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjCompSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hDualLeafC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerLeafCompSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hProposeC : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeCompSpec) :
    ∀ xs m Q X, bwenL0CardDfsCoreCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_dfs_core_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, tol, maxNodes, flags, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
      lam0Ws, st0, sb0, R, hm, hVal, hl0, hReg, hM1, hkLeP, hPoolLe0, hWf0, hlamLen, hlamVal,
      htolF, htolNN, hPoolFin0, hPoolVal0, hBudgMax, hFloor, hEffIt, hFeasBox, hFeasCard, hQ⟩
  refine bwen_l0_card_dfs_core_gen_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (β_feas := β_feas)
    hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen hPropose ?_ ?_
    hm hVal hM1 hkLeP hPoolLe0 hWf0 hlamLen hlamVal htolF htolNN hPoolFin0 hPoolVal0
    hBudgMax hFeasBox hFeasCard hQ
  · intro bW mZ Q' R' hbWL hbAll0 hmPrCall hPost
    have hBetaF0 : ∀ q : Fin P.p, f64IsFinite (bW.getD q.val 0#64) = true :=
      fun q => by rw [hbAll0 q]; exact f64IsFinite_zero
    have hBBox0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
        (fun q => f64ValRat (bW.getD q.val 0#64)) := fun q => by
      dsimp only; rw [hbAll0 q, f64ValRat_zero]
      have ⟨h1, h2, _⟩ := hl0.2.2.2 q
      rw [hlo q] at h1; rw [hhi q] at h2; exact ⟨h1, h2⟩
    exact hPrimalC (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mZ Q' X
      ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
        lam0Ws, bW, sb0.w2nWs, st0.cert, R', hmPrCall, hVal, hl0, hReg,
        hlamLen, hbWL, hWf0.2.2.2.2.2.1, hlamVal, hBetaF0, hBBox0,
        fun w2n1 cert1 m1 hw2nL hm1 hPHiF hBox0 hObj0 _ _ =>
          hPost w2n1 cert1 m1 hw2nL hm1 hPHiF hBox0 hObj0⟩
  · intro li3 screenOn hli3Sw hli3Ex
    have hSwBd := l0CardEffLeafIters_bounds flags
    exact dfs_comp_leaf_closer (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
      (Rg := Rg) (M_lam0 := M_lam0) hSubHiC hPrimalC hPoolInsC hConjC hDualLeafC hProposeC
      hVal hReg hM1 hkLeP hlamLen hlamVal htolF hFloor
      (by rw [hli3Sw]; exact hSwBd.1) (by rw [hli3Sw]; exact hSwBd.2)
      (by rw [hli3Sw]; exact hEffIt) hli3Ex rfl

#assert_std3 dfs_comp_loop_gen_wp
#assert_std3 bwen_l0_card_dfs_core_gen_wp
#assert_std3 bwen_l0_card_dfs_core_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompCore
