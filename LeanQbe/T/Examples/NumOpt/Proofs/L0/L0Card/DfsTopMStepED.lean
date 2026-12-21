/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.L0Card.DfsTopMStepED`: Step E (Recount/Push) & Step D (Dual/Screen) WP Proofs

Modular sliced WP proofs for Phases 4–6 of `bwen_l0_card_dfs_core`:
`dfs_push_wp`, `dfs_stepE_leaf_wp`, `dfs_stepE_wp`, `dfs_try_close_wp`,
`dfs_prune_screen_wp`, `dfs_dual_lower_wp`, and `dfs_stepD_wp` (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMStepED

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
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

private theorem bwenAlign8_lt_58 {p : Nat} (hp : p ≤ l0CardMaxP) : bwenAlign8 p < 2 ^ 58 := by
  unfold bwenAlign8
  have h1 : (p + 7) / 8 * 8 ≤ p + 7 := Nat.div_mul_le_self (p + 7) 8
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.add_le_add_right hp 7)) (by decide)

private theorem bv64_align8_toNat {pBV : BitVec 64} {p : Nat}
    (hp : pBV.toNat = p) (hpMax : p ≤ l0CardMaxP) :
    ((pBV + 7#64) &&& ~~~7#64).toNat = bwenAlign8 p := by
  rw [bwenAlign8_bv_eq pBV
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right (hp.symm ▸ hpMax) 7) (by decide)), hp]

private theorem bv64_add1_lt_maxP {j : BitVec 64} {p : Nat}
    (hj : j.toNat < p) (hp : p ≤ l0CardMaxP) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hp) (by decide))

private theorem bv64_add1_le_maxP {k : BitVec 64} {p : Nat}
    (hk : k.toNat ≤ p) (hp : p ≤ l0CardMaxP) : (k + 1#64).toNat = k.toNat + 1 :=
  bv64_add1_toNat k (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hk hp) 1) (by decide))

private theorem bv64_add1_le_p1 {sp : BitVec 64} {p : Nat}
    (hsp : sp.toNat ≤ p + 1) (hp : p ≤ l0CardMaxP) : (sp + 1#64).toNat = sp.toNat + 1 :=
  bv64_add1_toNat sp
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hsp (Nat.add_le_add_right hp 1)) 1)
      (by decide))

private theorem bv64_add2_le_p2 {x : BitVec 64} {p : Nat}
    (hx : x.toNat ≤ p + 2) (hp : p ≤ l0CardMaxP) : (x + 2#64).toNat = x.toNat + 2 :=
  bv64_add_toNat x 2#64
    (Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_trans hx (Nat.add_le_add_right hp 2)) 2) (by decide))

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

private theorem ule_true_le {b a : BitVec 64} (h : b.ule a = true) : b.toNat ≤ a.toNat :=
  of_decide_eq_true (BitVec.ule_eq_decide ▸ h)

private theorem ule_false_lt {b a : BitVec 64} (h : b.ule a = false) : a.toNat < b.toNat :=
  Nat.lt_of_not_le (of_decide_eq_false (BitVec.ule_eq_decide ▸ h))

private theorem slot_slice_len {sbs : List (BitVec 8)} {p sp : Nat}
    (hlen : sbs.length = (p + 2) * bwenAlign8 p) (hsp : sp < p + 2) :
    ((sbs.drop (sp * bwenAlign8 p)).take (bwenAlign8 p)).length = bwenAlign8 p := by
  rw [List.length_take, List.length_drop, hlen]
  have h1 : bwenAlign8 p + sp * bwenAlign8 p ≤ (p + 2) * bwenAlign8 p := by
    rw [Nat.add_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hsp
  exact Nat.min_eq_left (Nat.le_sub_of_add_le h1)

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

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

private theorem sep_one_slot_pack {A K R1 R2 : Mem 64 → Prop} :
    (A ⋆ (K ⋆ R1) ⋆ R2) = (A ⋆ K ⋆ (R1 ⋆ R2)) := by
  simp only [sep_assoc]

private theorem sep_two_slot_pack {A CA CB R1 R2 : Mem 64 → Prop} :
    (A ⋆ (CA ⋆ CB ⋆ R1) ⋆ R2) = (A ⋆ (CA ⋆ CB) ⋆ (R1 ⋆ R2)) := by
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

private theorem sep_cm_poolPHi_pull {P S L H PH B C K R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ C ⋆ K ⋆ R) = (PH ⋆ (P ⋆ S ⋆ L ⋆ H ⋆ B ⋆ C ⋆ K ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc H PH, sep_lc L PH, sep_lc S PH, sep_lc P PH]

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

private theorem sep_cm_stk2a_pull {P S L H PH B C KA KB R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ C ⋆ (KA ⋆ KB) ⋆ R) =
      (KA ⋆ (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ C ⋆ KB ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc C KA, sep_lc B KA, sep_lc PH KA, sep_lc H KA, sep_lc L KA, sep_lc S KA, sep_lc P KA]

private theorem sep_cm_stk2b_pull {P S L H PH B C KA KB R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ C ⋆ (KA ⋆ KB) ⋆ R) =
      (KB ⋆ (P ⋆ S ⋆ L ⋆ H ⋆ PH ⋆ B ⋆ C ⋆ KA ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc KA KB, sep_lc C KB, sep_lc B KB, sep_lc PH KB, sep_lc H KB, sep_lc L KB, sep_lc S KB,
    sep_lc P KB]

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

private theorem wp_cm_ld_poolPHi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = st0.pPoolPHi + idx * 8#64) (hi : idx.toNat < pWs.length)
    (hk : wp Γ Q X (k (pWs[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold CoreBaseMem at hm
  have hld := loadVal_f64_array64 hi (sep_cm_poolPHi_pull ▸ hm)
  exact ⟨_, (ha.trans (bv64_addr_idx8 st0.pPoolPHi idx)) ▸ hld, hk⟩

private theorem wp_cm_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = st0.pBetaCand + idx * 8#64) (hi : idx.toNat < bWs.length)
    (hk : wp Γ Q X (k (bWs[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold CoreBaseMem at hm
  have hld := loadVal_f64_array64 hi (sep_cm_beta_pull ▸ hm)
  exact ⟨_, (ha.trans (bv64_addr_idx8 st0.pBetaCand idx)) ▸ hld, hk⟩

private theorem wp_cm_ld_cur {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs : List (BitVec 8)}
    {Stk Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs Stk Rest m)
    (ha : a.val = st0.pCurAssign + idx) (hi : idx.toNat < cBs.length)
    (hk : wp Γ Q X (k (cBs[idx.toNat]'hi)) m) : wp Γ Q X (.load i8 a k) m := by
  unfold CoreBaseMem at hm
  have hld := loadVal_array (t := i8) (by decide) hi (sep_cm_cur_pull ▸ hm)
  exact ⟨_, (ha.trans (bv64_addr_idx1 st0.pCurAssign idx)) ▸ hld, hk⟩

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
  have haddr := ha.trans (bv64_addr_idx1 stkBase idx)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold CoreBaseMem; exact sep_cm_stk_pull.symm ▸ (haddr ▸ hs.2))⟩

private theorem wp_cm_st_stk2a {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr caBase cbBase : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs ca cb : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {v : Arg Val i8} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs
      (array (t := i8) caBase ca ⋆ array (t := i8) cbBase cb) Rest m)
    (ha : a.val = caBase + idx) (hi : idx.toNat < ca.length)
    (hk : ∀ m', CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs
      (array (t := i8) caBase (ca.set idx.toNat v.val) ⋆ array (t := i8) cbBase cb) Rest m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m := by
  unfold CoreBaseMem at hm
  have hs := store_array (t := i8) v.val (by decide) hi (sep_cm_stk2a_pull ▸ hm)
  have haddr := ha.trans (bv64_addr_idx1 caBase idx)
  exact ⟨haddr ▸ hs.1,
    hk _ (by unfold CoreBaseMem; exact sep_cm_stk2a_pull.symm ▸ (haddr ▸ hs.2))⟩

private theorem wp_cm_st_stk2b {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr caBase cbBase : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st0 st : BwenL0CardStateStruct} {pWs bWs : List (BitVec 64)} {cBs ca cb : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {v : Arg Val i8} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs
      (array (t := i8) caBase ca ⋆ array (t := i8) cbBase cb) Rest m)
    (ha : a.val = cbBase + idx) (hi : idx.toNat < cb.length)
    (hk : ∀ m', CoreBaseMem probPtr stPtr ps pb st0 st pWs bWs cBs
      (array (t := i8) caBase ca ⋆ array (t := i8) cbBase (cb.set idx.toNat v.val)) Rest m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m := by
  unfold CoreBaseMem at hm
  have hs := store_array (t := i8) v.val (by decide) hi (sep_cm_stk2b_pull ▸ hm)
  have haddr := ha.trans (bv64_addr_idx1 cbBase idx)
  exact ⟨haddr ▸ hs.1,
    hk _ (by unfold CoreBaseMem; exact sep_cm_stk2b_pull.symm ▸ (haddr ▸ hs.2))⟩

/-! ### Exact O(1) Call-Framing Separation Permutations -/

private theorem sep_try_close_pack {P L ST PH PB BC T RC W CJ G CA SK R : Mem 64 → Prop} :
    (P ⋆ L ⋆ (ST ⋆ PH ⋆ PB ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ CJ ⋆ G ⋆ CA ⋆ SK) ⋆ R) =
      (ST ⋆ PH ⋆ PB ⋆ CA ⋆ (P ⋆ L ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ CJ ⋆ G ⋆ SK ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc L ST, sep_lc P ST]; congr 1
  rw [sep_lc L PH, sep_lc P PH]; congr 1
  rw [sep_lc L PB, sep_lc P PB]; congr 1
  rw [sep_lc G CA, sep_lc CJ CA, sep_lc W CA, sep_lc RC CA, sep_lc T CA, sep_lc BC CA,
    sep_lc L CA, sep_lc P CA]

private theorem sep_screen_pack {P L ST PH PB BC T RC W CJ G CA SK R : Mem 64 → Prop} :
    (P ⋆ L ⋆ (ST ⋆ PH ⋆ PB ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ CJ ⋆ G ⋆ CA ⋆ SK) ⋆ R) =
      (L ⋆ CA ⋆ CJ ⋆ (P ⋆ ST ⋆ PH ⋆ PB ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ G ⋆ SK ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc P L]; congr 1
  rw [sep_lc G CA, sep_lc CJ CA, sep_lc W CA, sep_lc RC CA, sep_lc T CA, sep_lc BC CA,
    sep_lc PB CA, sep_lc PH CA, sep_lc ST CA, sep_lc P CA]; congr 1
  rw [sep_lc W CJ, sep_lc RC CJ, sep_lc T CJ, sep_lc BC CJ, sep_lc PB CJ, sep_lc PH CJ,
    sep_lc ST CJ, sep_lc P CJ]

private theorem sep_dual_pack {P L ST PH PB BC T RC W CJ G CA SK R : Mem 64 → Prop} :
    (P ⋆ L ⋆ (ST ⋆ PH ⋆ PB ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ CJ ⋆ G ⋆ CA ⋆ SK) ⋆ R) =
      (P ⋆ L ⋆ ST ⋆ T ⋆ CJ ⋆ CA ⋆ (PH ⋆ PB ⋆ BC ⋆ RC ⋆ W ⋆ G ⋆ SK ⋆ R)) := by
  simp only [sep_assoc]; congr 1; congr 1; congr 1
  rw [sep_lc BC T, sep_lc PB T, sep_lc PH T]; congr 1
  rw [sep_lc W CJ, sep_lc RC CJ, sep_lc BC CJ, sep_lc PB CJ, sep_lc PH CJ]; congr 1
  rw [sep_lc G CA, sep_lc W CA, sep_lc RC CA, sep_lc BC CA, sep_lc PB CA, sep_lc PH CA]

private theorem sep_conj_pack {P L C S PH PB BC T RC W CJ G CA SK R : Mem 64 → Prop} :
    (P ⋆ L ⋆ ((C ⋆ S) ⋆ PH ⋆ PB ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ CJ ⋆ G ⋆ CA ⋆ SK) ⋆ R) =
      (P ⋆ CA ⋆ T ⋆ CJ ⋆ C ⋆ (S ⋆ L ⋆ PH ⋆ PB ⋆ BC ⋆ RC ⋆ W ⋆ G ⋆ SK ⋆ R)) := by
  simp only [sep_assoc]; congr 1
  rw [sep_lc G CA, sep_lc CJ CA, sep_lc W CA, sep_lc RC CA, sep_lc T CA, sep_lc BC CA,
    sep_lc PB CA, sep_lc PH CA, sep_lc S CA, sep_lc C CA, sep_lc L CA]; congr 1
  rw [sep_lc BC T, sep_lc PB T, sep_lc PH T, sep_lc S T, sep_lc C T, sep_lc L T]; congr 1
  rw [sep_lc W CJ, sep_lc RC CJ, sep_lc BC CJ, sep_lc PB CJ, sep_lc PH CJ, sep_lc S CJ,
    sep_lc C CJ, sep_lc L CJ]; congr 1
  rw [sep_lc L C]; congr 1
  rw [sep_lc L S]

private theorem sep_selmu_pack {P L ST PH PB BC T RC W CJ G CA SK R : Mem 64 → Prop} :
    (P ⋆ L ⋆ (ST ⋆ PH ⋆ PB ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ CJ ⋆ G ⋆ CA ⋆ SK) ⋆ R) =
      (L ⋆ CA ⋆ CJ ⋆ G ⋆ (P ⋆ ST ⋆ PH ⋆ PB ⋆ BC ⋆ T ⋆ RC ⋆ W ⋆ SK ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc P L]; congr 1
  rw [sep_lc G CA, sep_lc CJ CA, sep_lc W CA, sep_lc RC CA, sep_lc T CA, sep_lc BC CA,
    sep_lc PB CA, sep_lc PH CA, sep_lc ST CA, sep_lc P CA]; congr 1
  rw [sep_lc W CJ, sep_lc RC CJ, sep_lc T CJ, sep_lc BC CJ, sep_lc PB CJ, sep_lc PH CJ,
    sep_lc ST CJ, sep_lc P CJ]; congr 1
  rw [sep_lc W G, sep_lc RC G, sep_lc T G, sep_lc BC G, sep_lc PB G, sep_lc PH G,
    sep_lc ST G, sep_lc P G]

/-! ## 1. Compact Sub-AST Slices (`c0_subexpr_slice!`) -/

private c0_subexpr_slice! dfsStepESlice from dfsStepESub at []
  cut [kLeaf at [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
        to_group 1, body 0, to_jnz 1, jnzF, to_group 1, entry,
        to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0],
       kPush at [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
        to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0]]

private c0_subexpr_slice! dfsDualLowerSlice from dfsDualLowerSub at []
  cut [kTryClose at [to_group 1, entry, to_call "bwen_l0_card_node_dual_lower", callSkip 1,
        to_jnz 1, jnzT, to_group 1, body 0],
       kPruneScr at [to_group 1, entry, to_call "bwen_l0_card_node_dual_lower", callSkip 1,
        to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_call "f64_sub_hi", callSkip 1]]

private c0_subexpr_slice! dfsStepDSlice from dfsStepDSub at []
  cut [kDualLower at [to_call "bwen_l0_card_compute_conj", callSkip 1, to_group 1, entry,
        to_jnz 1, jnzT, to_group 1, body 0]]

/-! ## 2. Phase 6: `dfs_push_wp` (Two-Child Copy & Branch Push) -/

public theorem dfs_push_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap bestJ jVal spCur : BitVec 64}
    {pruned : Bool} {JstepE : Cont [i64, i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0CardStateStruct}
    {sbA : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hspLe : spCur.toNat ≤ P.p + 2)
    (hWfA : L0CardBufsWf P.n P.p M sbA) (hPtA : L0CardPtEq stA st0)
    (hInvPr : pruned = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat))
    (hInvUn : pruned = false →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stA sbA ⋆ R) mA)
    (hQfail : pruned = false → ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
      L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stE sbA ⋆ R) mE →
      Q (false, ()) mE)
    (hStepEOut : ∀ (jN spN : BitVec 64) (prN : Bool) (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
      sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
      JstepE (jN, spN, prN, ()) mN') :
    wp Γ Q X (dfsPushSub stPtr pBV strideBV stackCap (JstepE, ()) bestJ jVal spCur pruned) mA := by
  subst hpBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := le_bwenAlign8 P.p
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := bv64_align8_toNat hPp hPpMax
  unfold dfsPushSub
  fsteps_straight
  refine wp_group_t (ts := [i64, i64]) fun Jif hJif => ?_
  have hDoIf : ∀ (jN spN : BitVec 64) (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
      sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p stride sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
      Jif (jN, spN, ()) mN' := fun jN spN sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN' =>
    hJif (jN, spN, ()) mN' (by
      fsteps_straight
      exact hStepEOut jN spN pruned sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN')
  clear hJif
  cases pruned
  · have hInvOpen := hInvUn rfl
    have hmAExp : CoreBaseMem probPtr stPtr ps pb st0 stA sbA.poolPHiWs sbA.betaCandWs
        sbA.curAssignBs (array (t := i8) st0.pStackBuf sbA.stackBs)
        (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs sbA.thetaCandWs sbA.rCandWs
          sbA.w2nWs sbA.cjWs sbA.gWs R) mA :=
      (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
    clear hmAFull
    fsteps_straight
    refine wp_jnz_f rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jfail hJfail => ?_
    have hDoFail : Jfail () mA := hJfail mA (by
      fsteps_straight
      refine wp_group_t (ts := [i64]) fun Jerr hJerr => ?_
      have hDoErr : ∀ (ec : BitVec 64), Jerr (ec, ()) mA := fun ec => hJerr (ec, ()) mA (by
        fsteps_straight
        refine wp_cm_st_errCode hmAExp rfl fun mE hmE => ?_
        fsteps_straight
        let stE : BwenL0CardStateStruct := { stA with cert := { stA.cert with errCode := ec } }
        exact hQfail rfl stE mE hPtA rfl
          ((cardDfsFullMem_iff_expMem stE hPtA sbA mE).mpr hmE))
      clear hJerr
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoErr _)
        (fun _ => by fsteps_straight; exact hDoErr _))
    clear hJfail
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoFail) fun hbjLtB => ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoFail) fun hsp2LeB => ?_
    have hbjLt : bestJ.toNat < P.p := hPp ▸ ule_false_lt hbjLtB
    have hspNext : (spCur + 2#64).toNat = spCur.toNat + 2 := bv64_add2_le_p2 hspLe hPpMax
    have hcapToNat : (ps.p + 2#64).toNat = P.p + 2 :=
      hPp ▸ bv64_add2_le_p2 (hPp.symm ▸ Nat.le_add_right P.p 2) hPpMax
    have hsp2Le : spCur.toNat + 2 ≤ P.p + 2 :=
      Nat.not_lt.mp (hcapToNat ▸ hspNext ▸ ult_false_not_lt hsp2LeB)
    have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.2.2.2.1
    have hbetaLA : sbA.betaCandWs.length = P.p := hWfA.2.2.1
    have hTwo := array_i8_two_slots_split (base := st0.pStackBuf)
      hWfA.2.2.2.2.2.2.2.2.2 hsp2Le rfl hPpMax rfl hStrBv
    let caInit := (sbA.stackBs.drop (spCur.toNat * stride)).take stride
    let cbInit := (sbA.stackBs.drop ((spCur.toNat + 1) * stride)).take stride
    have hspLt1 : spCur.toNat < P.p + 2 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hsp2Le
    have hspLt2 : spCur.toNat + 1 < P.p + 2 :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hsp2Le
    have hcaL0 : caInit.length = stride := slot_slice_len hWfA.2.2.2.2.2.2.2.2.2 hspLt1
    have hcbL0 : cbInit.length = stride := slot_slice_len hWfA.2.2.2.2.2.2.2.2.2 hspLt2
    let caBase : BitVec 64 := st0.pStackBuf + spCur * strideBV
    let cbBase : BitVec 64 := st0.pStackBuf + (spCur + 1#64) * strideBV
    let RestTwo : Mem 64 → Prop :=
      (array (t := i8) st0.pStackBuf (sbA.stackBs.take (spCur.toNat * stride)) ⋆
        array (t := i8) (cbBase + BitVec.ofNat 64 stride)
          (sbA.stackBs.drop ((spCur.toNat + 2) * stride))) ⋆
       CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs sbA.thetaCandWs sbA.rCandWs
         sbA.w2nWs sbA.cjWs sbA.gWs R
    have hmATwo : CoreBaseMem probPtr stPtr ps pb st0 stA sbA.poolPHiWs sbA.betaCandWs
        sbA.curAssignBs (array (t := i8) caBase caInit ⋆ array (t := i8) cbBase cbInit)
        RestTwo mA := by
      unfold CoreBaseMem at hmAExp ⊢
      dsimp only [RestTwo, caBase, cbBase, caInit, cbInit, stride, strideBV] at hTwo ⊢
      rw [hTwo] at hmAExp; exact sep_two_slot_pack ▸ hmAExp
    clear hmAExp
    fsteps_straight
    refine wp_cm_ld_st_i64 18 st0.pStackBuf hmATwo rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_ld_st_i64 18 st0.pStackBuf hmATwo rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_loop_inv (ts := [i64])
      (fun (j2, ()) mP2 =>
        j2.toNat ≤ P.p ∧
        ∃ (ca cb : List (BitVec 8)),
          ca.length = stride ∧ cb.length = stride ∧
          (∀ q : Fin P.p, q.val < j2.toNat →
            ca.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8 ∧
            cb.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8) ∧
          CoreBaseMem probPtr stPtr ps pb st0 stA sbA.poolPHiWs sbA.betaCandWs sbA.curAssignBs
            (array (t := i8) caBase ca ⋆ array (t := i8) cbBase cb) RestTwo mP2)
      (fun (j2, ()) _ => P.p - j2.toNat)
      (fun Jp hJp => by
        fsteps_straight
        exact hJp (0#64, ()) mA
          ⟨Nat.zero_le _, caInit, cbInit, hcaL0, hcbL0,
            fun _ h => absurd h (Nat.not_lt_zero _), hmATwo⟩)
      (fun Jp (j2, ()) mP2 ⟨hjLe2, ca, cb, hcaL, hcbL, hcEq, hmP2⟩ ihP2 => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hj2Ult => ?_) (fun hj2NotUlt => ?_)
    · have hjLt : j2.toNat < P.p := hPp ▸ ult_true_lt hj2Ult
      have hj1 : (j2 + 1#64).toNat = j2.toNat + 1 := bv64_add1_lt_maxP hjLt hPpMax
      have hjStr : j2.toNat < stride := Nat.lt_of_lt_of_le hjLt hpLeStr
      have hjCur : j2.toNat < sbA.curAssignBs.length := list_lt stride hcurLA hjStr
      have hjCa : j2.toNat < ca.length := list_lt stride hcaL hjStr
      have hjCb : j2.toNat < cb.length := list_lt stride hcbL hjStr
      let v := sbA.curAssignBs[j2.toNat]'hjCur
      fsteps_straight
      refine wp_cm_ld_st_i64 17 st0.pCurAssign hmP2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_cm_ld_cur j2 hmP2 rfl hjCur ?_
      fsteps_straight
      refine wp_cm_st_stk2a j2 hmP2 rfl hjCa fun mP2a hmP2a => ?_
      fsteps_straight
      refine wp_cm_st_stk2b j2 hmP2a rfl hjCb fun mP2b hmP2b => ?_
      fsteps_straight
      refine ihP2 (j2 + 1#64, ()) mP2b (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        ⟨hj1.symm ▸ hjLt, ca.set j2.toNat v, cb.set j2.toNat v,
          by simp [hcaL], by simp [hcbL], fun q hq => ?_, hmP2b⟩
      rw [hj1] at hq
      by_cases hqj : q.val = j2.toNat
      · have hvE : v = sbA.curAssignBs.getD q.val 0#8 :=
          getElem_eq_getD sbA.curAssignBs 0#8 hjCur hqj.symm
        rw [← hvE]; simp [List.getD_eq_getElem?_getD, hqj, hjCa, hjCb]
      · have hne : j2.toNat ≠ q.val := Ne.symm hqj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
        exact hcEq q (nat_lt_of_lt_succ_ne hq hqj)
    · have hj2EqP : j2.toNat = P.p := eq_of_le_of_not_lt hjLe2 (hPp ▸ ult_false_not_lt hj2NotUlt)
      have hbjStr : bestJ.toNat < stride := Nat.lt_of_lt_of_le hbjLt hpLeStr
      have hbjCa : bestJ.toNat < ca.length := list_lt stride hcaL hbjStr
      have hbjCb : bestJ.toNat < cb.length := list_lt stride hcbL hbjStr
      have hbjBeta : bestJ.toNat < sbA.betaCandWs.length := list_lt P.p hbetaLA hbjLt
      fsteps_straight
      refine wp_group_unit fun Jfl hJfl => ?_
      have hDoFlip : ∀ (va vb : BitVec 8) (sa sb : NodeState) (mF : Mem 64),
          decodeNodeState va = sa → decodeNodeState vb = sb →
          ((sa = .fixed0 ∧ sb = .fixed1) ∨ (sa = .fixed1 ∧ sb = .fixed0)) →
          CoreBaseMem probPtr stPtr ps pb st0 stA sbA.poolPHiWs sbA.betaCandWs sbA.curAssignBs
            (array (t := i8) caBase (ca.set bestJ.toNat va) ⋆
             array (t := i8) cbBase (cb.set bestJ.toNat vb)) RestTwo mF →
          Jfl () mF := fun va vb sa sb mF hva hvb hord hmF => hJfl mF (by
        fsteps_straight
        let ca' := ca.set bestJ.toNat va
        let cb' := cb.set bestJ.toNat vb
        have hca'L : ca'.length = stride := by simp [ca', hcaL]
        have hcb'L : cb'.length = stride := by simp [cb', hcbL]
        obtain ⟨hStk'L, hPre, hcas, hcbs, hRej⟩ :=
          array_i8_two_slots_rejoin (base := st0.pStackBuf)
            hWfA.2.2.2.2.2.2.2.2.2 hca'L hcb'L hsp2Le rfl hPpMax rfl hStrBv
        let sbs' := sbA.stackBs.take (spCur.toNat * stride) ++ ca' ++ cb' ++
          sbA.stackBs.drop ((spCur.toNat + 2) * stride)
        let sbNext : L0CardBufs := { sbA with stackBs := sbs' }
        have hDecPush :
            decodeStack P.p stride sbs' (spCur + 2#64).toNat =
              setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ sb ::
              setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ sa ::
              decodeStack P.p stride sbA.stackBs spCur.toNat := by
          rw [hspNext]
          refine decodeStack_push2 hpLeStr hPre hcas hcbs (fun q => ?_) (fun q => ?_)
          · unfold setAssign
            by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
            · subst hq; rw [list_set_getD_eq ca 0#8 bestJ.toNat bestJ.toNat va hbjCa]; simp [hva]
            · have hne : q.val ≠ bestJ.toNat := fun h => hq (Fin.ext h)
              rw [list_set_getD_eq ca 0#8 bestJ.toNat q.val va hbjCa]
              simp only [hne, ↓reduceIte, hq]; rw [(hcEq q (hj2EqP.symm ▸ q.isLt)).1]; rfl
          · unfold setAssign
            by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
            · subst hq; rw [list_set_getD_eq cb 0#8 bestJ.toNat bestJ.toNat vb hbjCb]; simp [hvb]
            · have hne : q.val ≠ bestJ.toNat := fun h => hq (Fin.ext h)
              rw [list_set_getD_eq cb 0#8 bestJ.toNat q.val vb hbjCb]
              simp only [hne, ↓reduceIte, hq]; rw [(hcEq q (hj2EqP.symm ▸ q.isLt)).2]; rfl
        have hInvNext : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
            (decodePool P.p sbNext.poolPHiWs sbNext.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
            (decodeStack P.p stride sbNext.stackBs (spCur + 2#64).toNat) := by
          dsimp only [sbNext]; rw [hDecPush]
          have hbr := unifiedL0_topm_branch hInvOpen ⟨bestJ.toNat, hbjLt⟩
          rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hbr.2
          · exact hbr.1
        refine hDoIf j2 (spCur + 2#64) sbNext mF (hspNext.symm ▸ hsp2Le)
          ⟨hWfA.1, hWfA.2.1, hWfA.2.2.1, hWfA.2.2.2.1, hWfA.2.2.2.2.1,
            hWfA.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.2.1,
            hWfA.2.2.2.2.2.2.2.2.1, hStk'L⟩ rfl rfl hInvNext ?_
        refine (cardDfsFullMem_iff_expMem stA hPtA sbNext mF).mpr ?_
        unfold CardDfsExpMem; unfold CoreBaseMem at hmF
        dsimp only [sbNext, RestTwo, caBase, cbBase, stride, strideBV] at hRej hmF ⊢
        rw [hRej]; exact sep_two_slot_pack.symm ▸ hmF)
      clear hJfl
      fsteps_straight
      refine wp_cm_ld_st_i64 11 st0.pBetaCand hmP2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_cm_ld_beta bestJ hmP2 rfl hbjBeta ?_
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
      · fsteps_straight
        refine wp_cm_st_stk2a bestJ hmP2 rfl hbjCa fun mF1 hmF1 => ?_
        fsteps_straight
        refine wp_cm_st_stk2b bestJ hmF1 rfl hbjCb fun mF2 hmF2 => ?_
        fsteps_straight
        exact hDoFlip 1#8 2#8 .fixed0 .fixed1 mF2 rfl rfl (Or.inl ⟨rfl, rfl⟩) hmF2
      · fsteps_straight
        refine wp_cm_st_stk2a bestJ hmP2 rfl hbjCa fun mF1 hmF1 => ?_
        fsteps_straight
        refine wp_cm_st_stk2b bestJ hmF1 rfl hbjCb fun mF2 hmF2 => ?_
        fsteps_straight
        exact hDoFlip 2#8 1#8 .fixed1 .fixed0 mF2 rfl rfl (Or.inr ⟨rfl, rfl⟩) hmF2
  · fsteps_straight
    refine wp_jnz_t rfl ?_
    fsteps_straight
    exact hDoIf jVal spCur sbA mA hspLe hWfA rfl rfl (hInvPr rfl) hmAFull

/-! ## 3a. Phase 5b: `dfs_stepE_leaf_wp` (Complete-Leaf Single-Slot Re-Push) -/

private theorem dfs_stepE_leaf_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap sp1 jVal up : BitVec 64}
    {pruned : Bool} {Jpost : Cont [i64, i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0CardStateStruct}
    {sbA : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64) (hPrF : pruned = false)
    (hsp1Le : sp1.toNat ≤ P.p + 1)
    (hWfA : L0CardBufsWf P.n P.p M sbA) (hPtA : L0CardPtEq stA st0)
    (hInvOpen : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbA.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stA sbA ⋆ R) mA)
    (hQfail : ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
      L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stE sbA ⋆ R) mE →
      Q (false, ()) mE)
    (hOut : ∀ (jO spO : BitVec 64) (prO : Bool) (sbO : L0CardBufs) (mO : Mem 64),
      spO.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbO →
      sbO.poolPHiWs = sbA.poolPHiWs → sbO.poolBetaWs = sbA.poolBetaWs →
      (prO = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbO.stackBs spO.toNat)) →
      (prO = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbO.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sbO.stackBs spO.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbO ⋆ R) mO →
      (prO = false → ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
        L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stE sbO ⋆ R) mE →
        Q (false, ()) mE) →
      Jpost (jO, spO, prO, ()) mO) :
    wp Γ Q X (dfsStepELeafSub stPtr pBV strideBV stackCap sp1 pruned jVal up (Jpost, ())) mA := by
  subst hpBV hStrDef hCapDef hPrF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := le_bwenAlign8 P.p
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := bv64_align8_toNat hPp hPpMax
  have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.2.2.2.1
  have hmAExp : CoreBaseMem probPtr stPtr ps pb st0 stA sbA.poolPHiWs sbA.betaCandWs
      sbA.curAssignBs (array (t := i8) st0.pStackBuf sbA.stackBs)
      (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs sbA.thetaCandWs sbA.rCandWs
        sbA.w2nWs sbA.cjWs sbA.gWs R) mA :=
    (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
  unfold dfsStepELeafSub
  fsteps_straight
  refine wp_group_t (ts := [i64, i64, .bool]) fun Jlf hJlf => ?_
  have hDoLeaf : ∀ (jO spO : BitVec 64) (prO : Bool) (sbO : L0CardBufs) (mO : Mem 64),
      spO.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbO →
      sbO.poolPHiWs = sbA.poolPHiWs → sbO.poolBetaWs = sbA.poolBetaWs →
      (prO = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p stride sbO.stackBs spO.toNat)) →
      (prO = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbO.curAssignBs ::
            decodeStack P.p stride sbO.stackBs spO.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbO ⋆ R) mO →
      (prO = false → ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
        L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stE sbO ⋆ R) mE →
        Q (false, ()) mE) →
      Jlf (jO, spO, prO, ()) mO :=
    fun jO spO prO sbO mO hspO hWfO hPhiO hBetaO hPrO hUnO hmO hQfO =>
      hJlf (jO, spO, prO, ()) mO (by
        fsteps_straight
        exact hOut jO spO prO sbO mO hspO hWfO hPhiO hBetaO hPrO hUnO hmO hQfO)
  clear hJlf
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by
    fsteps_straight
    exact hDoLeaf jVal sp1 false sbA mA (Nat.le_trans hsp1Le (Nat.le_succ _)) hWfA rfl rfl
      (fun h => nomatch h) (fun _ => hInvOpen) hmAFull (fun _ => hQfail))
  -- `u_post == 0`: re-push 1 complete-leaf slot (`sp1 + 1 ≤ stack_cap` from `hsp1Le`)
  have hsp1Next : (sp1 + 1#64).toNat = sp1.toNat + 1 := bv64_add1_le_p1 hsp1Le hPpMax
  have hcapToNat : (ps.p + 2#64).toNat = P.p + 2 :=
    hPp ▸ bv64_add2_le_p2 (hPp.symm ▸ Nat.le_add_right P.p 2) hPpMax
  have hsp1Lt : sp1.toNat < P.p + 2 := Nat.lt_of_le_of_lt hsp1Le (Nat.lt_succ_self _)
  have hNotGt : (ps.p + 2#64).ult (sp1 + 1#64) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hcapToNat, hsp1Next]
    exact Nat.not_lt.mpr (Nat.succ_le_of_lt hsp1Lt)
  fsteps_straight
  refine wp_jnz_f hNotGt ?_
  have hOne := array_i8_slot_split (base := st0.pStackBuf)
    hWfA.2.2.2.2.2.2.2.2.2 hsp1Lt rfl hPpMax rfl hStrBv
  let lfInit := (sbA.stackBs.drop (sp1.toNat * stride)).take stride
  have hlfL0 : lfInit.length = stride := slot_slice_len hWfA.2.2.2.2.2.2.2.2.2 hsp1Lt
  let lfBase : BitVec 64 := st0.pStackBuf + sp1 * strideBV
  let RestOne : Mem 64 → Prop :=
    (array (t := i8) st0.pStackBuf (sbA.stackBs.take (sp1.toNat * stride)) ⋆
      array (t := i8) (lfBase + BitVec.ofNat 64 stride)
        ((sbA.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
     CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs sbA.thetaCandWs sbA.rCandWs
       sbA.w2nWs sbA.cjWs sbA.gWs R
  have hmAOne : CoreBaseMem probPtr stPtr ps pb st0 stA sbA.poolPHiWs sbA.betaCandWs
      sbA.curAssignBs (array (t := i8) lfBase lfInit) RestOne mA := by
    unfold CoreBaseMem at hmAExp ⊢
    dsimp only [RestOne, lfBase, lfInit, stride, strideBV] at hOne ⊢
    rw [hOne] at hmAExp; exact sep_one_slot_pack ▸ hmAExp
  clear hmAExp hmAFull
  fsteps_straight
  refine wp_cm_ld_st_i64 18 st0.pStackBuf hmAOne rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_loop_inv (ts := [i64])
    (fun (jL, ()) mL =>
      jL.toNat ≤ P.p ∧
      ∃ lf : List (BitVec 8),
        lf.length = stride ∧
        (∀ q : Fin P.p, q.val < jL.toNat → lf.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8) ∧
        CoreBaseMem probPtr stPtr ps pb st0 stA sbA.poolPHiWs sbA.betaCandWs sbA.curAssignBs
          (array (t := i8) lfBase lf) RestOne mL)
    (fun (jL, ()) _ => P.p - jL.toNat)
    (fun Jl hJl => by
      fsteps_straight
      exact hJl (0#64, ()) mA
        ⟨Nat.zero_le _, lfInit, hlfL0, fun _ h => absurd h (Nat.not_lt_zero _), hmAOne⟩)
    (fun Jl (jL, ()) mL ⟨hjLLe, lf, hlfL, hlfEq, hmL⟩ ihL => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjLUlt => ?_) (fun hjLNotUlt => ?_)
  · have hjLt : jL.toNat < P.p := hPp ▸ ult_true_lt hjLUlt
    have hj1 : (jL + 1#64).toNat = jL.toNat + 1 := bv64_add1_lt_maxP hjLt hPpMax
    have hjStr : jL.toNat < stride := Nat.lt_of_lt_of_le hjLt hpLeStr
    have hjCur : jL.toNat < sbA.curAssignBs.length := list_lt stride hcurLA hjStr
    have hjLf : jL.toNat < lf.length := list_lt stride hlfL hjStr
    let v := sbA.curAssignBs[jL.toNat]'hjCur
    fsteps_straight
    refine wp_cm_ld_st_i64 17 st0.pCurAssign hmL rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_ld_cur jL hmL rfl hjCur ?_
    fsteps_straight
    refine wp_cm_st_stk jL hmL rfl hjLf fun mL' hmL' => ?_
    fsteps_straight
    refine ihL (jL + 1#64, ()) mL' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨hj1.symm ▸ hjLt, lf.set jL.toNat v, by simp [hlfL], fun q hq => ?_, hmL'⟩
    rw [hj1] at hq
    by_cases hqj : q.val = jL.toNat
    · have hvE : v = sbA.curAssignBs.getD q.val 0#8 :=
        getElem_eq_getD sbA.curAssignBs 0#8 hjCur hqj.symm
      rw [← hvE]; simp [List.getD_eq_getElem?_getD, hqj, hjLf]
    · have hne : jL.toNat ≠ q.val := Ne.symm hqj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
      exact hlfEq q (nat_lt_of_lt_succ_ne hq hqj)
  · have hjLEqP : jL.toNat = P.p := eq_of_le_of_not_lt hjLLe (hPp ▸ ult_false_not_lt hjLNotUlt)
    fsteps_straight
    obtain ⟨hStk'L, hPre, hcs, hRej⟩ :=
      array_i8_slot_rejoin (base := st0.pStackBuf)
        hWfA.2.2.2.2.2.2.2.2.2 hlfL hsp1Lt rfl hPpMax rfl hStrBv
    let sbs' := sbA.stackBs.take (sp1.toNat * stride) ++ lf ++
      (sbA.stackBs.drop (sp1.toNat * stride)).drop stride
    let sbNext : L0CardBufs := { sbA with stackBs := sbs' }
    have hDec1 :
        decodeStack P.p stride sbs' (sp1 + 1#64).toNat =
          decodeAssign P.p sbA.curAssignBs ::
            decodeStack P.p stride sbA.stackBs sp1.toNat := by
      rw [hsp1Next]
      refine decodeStack_push1 hpLeStr hPre hcs
        (fun q => by rw [hlfEq q (hjLEqP.symm ▸ q.isLt)]; rfl)
    refine hDoLeaf jL (sp1 + 1#64) true sbNext mL (hsp1Next.symm ▸ Nat.succ_le_of_lt hsp1Lt)
      ⟨hWfA.1, hWfA.2.1, hWfA.2.2.1, hWfA.2.2.2.1, hWfA.2.2.2.2.1,
        hWfA.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.2.1,
        hWfA.2.2.2.2.2.2.2.2.1, hStk'L⟩
      rfl rfl (fun _ => by dsimp only [sbNext]; rw [hDec1]; exact hInvOpen)
      (fun h => nomatch h)
      ((cardDfsFullMem_iff_expMem stA hPtA sbNext mL).mpr (by
        unfold CardDfsExpMem; unfold CoreBaseMem at hmL
        dsimp only [sbNext, RestOne, lfBase, stride, strideBV] at hRej hmL ⊢
        rw [hRej]; exact sep_one_slot_pack.symm ▸ hmL))
      (fun h => nomatch h)

/-! ## 3b. Phase 5a: `dfs_stepE_wp` (Post-Screening Recount, Infeasibility, & Branching) -/

public theorem dfs_stepE_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV strideBV stackCap sp1 jVal : BitVec 64}
    {exactCard wasLeaf pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0CardStateStruct}
    {sbA : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hsp1Le : sp1.toNat ≤ P.p + 1)
    (hWfA : L0CardBufsWf P.n P.p M sbA) (hPtA : L0CardPtEq stA st0)
    (hInvPr : pruned = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hInvUn : pruned = false →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stA sbA ⋆ R) mA)
    (hQfail : ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
      L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stE sbA ⋆ R) mE →
      Q (false, ()) mE)
    (hLoopBack : ∀ (jN spN : BitVec 64) (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
      sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsStepESub probPtr stPtr pBV kBV strideBV stackCap exactCard (Jtop, ())
      sp1 wasLeaf jVal pruned) mA := by
  subst hpBV hkBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := le_bwenAlign8 P.p
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  change wp Γ Q X (dfsStepESlice probPtr stPtr ps.p st0.cardK exactCard (Jtop, ()) sp1 wasLeaf
    jVal pruned
    (fun jCur up Jpost =>
      dfsStepELeafSub stPtr ps.p strideBV (ps.p + 2#64) sp1 pruned jCur up Jpost)
    (fun JstepE bestJ jCur spCur prCur =>
      dfsPushSub stPtr ps.p strideBV (ps.p + 2#64) JstepE bestJ jCur spCur prCur)) mA
  unfold dfsStepESlice
  fsteps_straight
  refine wp_group_t (ts := [i64, i64, .bool]) fun JstepE hJstepE => ?_
  have hStepEOut : ∀ (jN spN : BitVec 64) (prN : Bool) (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
      sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p stride sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
      JstepE (jN, spN, prN, ()) mN' :=
    fun jN spN prN sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN' =>
      hJstepE (jN, spN, prN, ()) mN' (by
        fsteps_straight
        exact hLoopBack jN spN sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN')
  clear hJstepE
  cases pruned
  · have hInvOpen := hInvUn rfl
    have hmAExp : CoreBaseMem probPtr stPtr ps pb st0 stA sbA.poolPHiWs sbA.betaCandWs
        sbA.curAssignBs (array (t := i8) st0.pStackBuf sbA.stackBs)
        (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs sbA.thetaCandWs sbA.rCandWs
          sbA.w2nWs sbA.cjWs sbA.gWs R) mA :=
      (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
    fsteps_straight
    refine wp_jnz_f rfl ?_
    cases wasLeaf
    · have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.2.2.2.1
      have hbetaLA : sbA.betaCandWs.length = P.p := hWfA.2.2.1
      have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      let ν := decodeAssign P.p sbA.curAssignBs
      fsteps_straight
      refine wp_jnz_f rfl ?_
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, i64, i64, .bool, i64, f64])
        (fun (j, k1p, up, zcp, _, _, ()) =>
          j.toNat ≤ P.p ∧
          k1p.toNat = prefixCount (fun q => ν q == .fixed1) j.toNat ∧
          up.toNat = prefixCount (fun q => ν q == .undec) j.toNat ∧
          (zcp = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0))
        (fun (j, _, _, _, _, _, ()) => P.p - j.toNat)
        (fun Jrc hJrc => by
          fsteps_straight
          exact hJrc (0#64, 0#64, 0#64, false, ps.p, _, ())
            ⟨Nat.zero_le _, rfl, rfl, fun h => nomatch h⟩)
        (fun Jrc (j, k1p, up, zcp, bestJ, bestSc, ()) ⟨hjLe, hk1p, hup, hzcp⟩ ihR => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hjUlt => ?_) (fun hjNotUlt => ?_)
      · have hjLt : j.toNat < P.p := hPp ▸ ult_true_lt hjUlt
        have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt_maxP hjLt hPpMax
        have hjStr : j.toNat < stride := Nat.lt_of_lt_of_le hjLt hpLeStr
        have hjCur : j.toNat < sbA.curAssignBs.length := list_lt stride hcurLA hjStr
        have hjBeta : j.toNat < sbA.betaCandWs.length := list_lt P.p hbetaLA hjLt
        have hcurG : sbA.curAssignBs[j.toNat]'hjCur = sbA.curAssignBs.getD j.toNat 0#8 :=
          getElem_eq_getD sbA.curAssignBs 0#8 hjCur rfl
        have hk1Le : k1p.toNat ≤ j.toNat := hk1p ▸ prefixCount_le _ _ hjLe
        have huLe : up.toNat ≤ j.toNat := hup ▸ prefixCount_le _ _ hjLe
        fsteps_straight
        refine wp_cm_ld_st_i64 17 st0.pCurAssign hmAExp rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_cm_ld_cur j hmAExp rfl hjCur ?_
        let s := sbA.curAssignBs[j.toNat]'hjCur
        fsteps_straight
        refine wp_group_t (ts := [i64, i64, .bool, i64, f64]) fun Jb hJb => ?_
        have hJbody : ∀ (k1n un : BitVec 64) (zcn : Bool) (bjn bsn : BitVec 64),
            k1n.toNat = prefixCount (fun q => ν q == .fixed1) (j.toNat + 1) →
            un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
            (zcn = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
            Jb (k1n, un, zcn, bjn, bsn, ()) mA := fun k1n un zcn bjn bsn hk1n hun hzcn =>
          hJb (k1n, un, zcn, bjn, bsn, ()) mA (by
            fsteps_straight
            exact ihR (j + 1#64, k1n, un, zcn, bjn, bsn, ())
              (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
              ⟨hj1.symm ▸ hjLt, hj1.symm ▸ hk1n, hj1.symm ▸ hun, hzcn⟩)
        clear hJb
        fsteps_straight
        refine wp_jnz_split (fun hsEq2B => ?_) (fun hsNe2B => ?_)
        · have hs2 : s = 2#8 := (bv8_zext32_eq_iff s 2 (by decide)).mp (beq_iff_eq.mp hsEq2B)
          have hνj : ν ⟨j.toNat, hjLt⟩ = .fixed1 := by
            dsimp only [s] at hs2; dsimp only [ν]; unfold decodeAssign; rw [← hcurG, hs2]; rfl
          have hk1_1 : (k1p + 1#64).toNat = k1p.toNat + 1 :=
            bv64_add1_le_maxP (Nat.le_trans hk1Le hjLe) hPpMax
          fsteps_straight
          refine wp_group_t (ts := [.bool]) fun Jzc hJzc => ?_
          have hDoZc : ∀ zcn : Bool,
              (zcn = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
              Jzc (zcn, ()) mA := fun zcn hzcn => hJzc (zcn, ()) mA (by
            fsteps_straight
            exact hJbody (k1p + 1#64) up zcn bestJ bestSc
              (by rw [hk1_1, hk1p, prefixCount_succ _ hjLt, hνj]; rfl)
              (by rw [hup, prefixCount_succ _ hjLt, hνj]; exact (Nat.add_zero _).symm) hzcn)
          clear hJzc
          have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
          have hjLo : j.toNat < pb.loWs.length := list_lt P.p hLoL hjLt
          have hjHi : j.toNat < pb.hiWs.length := list_lt P.p hHiL hjLt
          have hloE := getElem_eq_getD pb.loWs 0#64 hjLo rfl
          have hhiE := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
          fsteps_straight
          refine wp_cm_ld_prob 8 ps.pLo hmAExp rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_cm_ld_lo j hmAExp rfl hjLo ?_
          fsteps_straight
          refine wp_jnz_split (fun hlo0 => ?_) (fun _ => by fsteps_straight; exact hDoZc zcp hzcp)
          fsteps_straight
          refine wp_cm_ld_prob 9 ps.pHi hmAExp rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_cm_ld_hi j hmAExp rfl hjHi ?_
          fsteps_straight
          refine wp_jnz_split (fun hhi0 => ?_) (fun _ => by fsteps_straight; exact hDoZc zcp hzcp)
          fsteps_straight
          exact hDoZc true fun _ => ⟨⟨j.toNat, hjLt⟩, hνj,
            decodeLoBound_eq_some_zero hC.2.2.2.2.2.2.1 (hloE ▸ hlo0),
            decodeHiBound_eq_some_zero hC.2.2.2.2.2.2.2 (hhiE ▸ hhi0)⟩
        · have hsNe2 : s ≠ 2#8 := fun h =>
            beq_eq_false_iff_ne.mp hsNe2B ((bv8_zext32_eq_iff s 2 (by decide)).mpr h)
          have hnf1 : (ν ⟨j.toNat, hjLt⟩ == .fixed1) = false := by
            cases hq : (ν ⟨j.toNat, hjLt⟩ == .fixed1)
            · rfl
            · exfalso; dsimp only [ν] at hq; unfold decodeAssign at hq
              rw [← hcurG] at hq; exact hsNe2 ((decodeNodeState_eq_fixed1_iff _).mp hq)
          fsteps_straight
          refine wp_group_t (ts := [i64, i64, f64]) fun Jelse hJelse => ?_
          have hDoElse : ∀ (un bjn bsn : BitVec 64),
              un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
              Jelse (un, bjn, bsn, ()) mA := fun un bjn bsn hun => hJelse (un, bjn, bsn, ()) mA (by
            fsteps_straight
            exact hJbody k1p un zcp bjn bsn
              (by rw [hk1p, prefixCount_succ _ hjLt, hnf1]; exact (Nat.add_zero _).symm) hun hzcp)
          clear hJelse
          fsteps_straight
          refine wp_jnz_split (fun hsNe1B => ?_) (fun hsEq1B => ?_)
          · have hsNe1 : s ≠ 1#8 := fun h =>
              bne_iff_ne.mp hsNe1B ((bv8_zext32_eq_iff s 1 (by decide)).mpr h)
            have hνu : ν ⟨j.toNat, hjLt⟩ = .undec := by
              dsimp only [s] at hsNe1 hsNe2; dsimp only [ν]; unfold decodeAssign; rw [← hcurG]
              unfold decodeNodeState; simp [hsNe1, hsNe2]
            have hu_1 : (up + 1#64).toNat = up.toNat + 1 :=
              bv64_add1_le_maxP (Nat.le_trans huLe hjLe) hPpMax
            have huEq : (up + 1#64).toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) := by
              rw [hu_1, hup, prefixCount_succ _ hjLt, hνu]; rfl
            fsteps_straight
            refine wp_cm_ld_st_i64 11 st0.pBetaCand hmAExp rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_cm_ld_beta j hmAExp rfl hjBeta ?_
            fsteps_straight
            refine wp_group_t (ts := [f64]) fun Jsc hJsc => ?_
            have hDoSc : ∀ sc : BitVec 64, Jsc (sc, ()) mA := fun sc => hJsc (sc, ()) mA (by
              fsteps_straight
              refine wp_group_t (ts := [i64, f64]) fun Jbest hJbest => ?_
              have hDoBest : ∀ (bjn bsn : BitVec 64), Jbest (bjn, bsn, ()) mA :=
                fun bjn bsn => hJbest (bjn, bsn, ()) mA (by
                  fsteps_straight; exact hDoElse (up + 1#64) bjn bsn huEq)
              clear hJbest
              fsteps_straight
              refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoBest j sc) fun _ => by
                fsteps_straight
                refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoBest j sc)
                  (fun _ => by fsteps_straight; exact hDoBest bestJ bestSc))
            clear hJsc
            fsteps_straight
            refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoSc _)
              (fun _ => by fsteps_straight; exact hDoSc _)
          · fsteps_straight
            have hs1 : s = 1#8 :=
              (bv8_zext32_eq_iff s 1 (by decide)).mp (bne_eq_false_iff_eq.mp hsEq1B)
            have hν0 : ν ⟨j.toNat, hjLt⟩ = .fixed0 := by
              dsimp only [s] at hs1; dsimp only [ν]; unfold decodeAssign; rw [← hcurG, hs1]; rfl
            exact hDoElse up bestJ bestSc
              (by rw [hup, prefixCount_succ _ hjLt, hν0]; exact (Nat.add_zero _).symm)
      · -- Loop exit (`j = p`): post-recount check -> `dfsPushSub`
        have hjEqP : j.toNat = P.p := eq_of_le_of_not_lt hjLe (hPp ▸ ult_false_not_lt hjNotUlt)
        have hk1All : k1p.toNat = nodeFixed1Count ν := by rw [hk1p, hjEqP, prefixCount_full]; rfl
        have huAll : up.toNat = nodeUndecCount ν := by rw [hup, hjEqP, prefixCount_full]; rfl
        fsteps_straight
        refine wp_group_t (ts := [i64, i64, .bool]) fun Jpost hJpost => ?_
        have hDoPost : ∀ (jO spO : BitVec 64) (prO : Bool) (sbO : L0CardBufs) (mO : Mem 64),
            spO.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbO →
            sbO.poolPHiWs = sbA.poolPHiWs → sbO.poolBetaWs = sbA.poolBetaWs →
            (prO = true →
              UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
                (f64ValRat tol) (decodeStack P.p stride sbO.stackBs spO.toNat)) →
            (prO = false →
              UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
                (f64ValRat tol)
                (decodeAssign P.p sbO.curAssignBs ::
                  decodeStack P.p stride sbO.stackBs spO.toNat)) →
            (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0CardStateMem stPtr stA sbO ⋆ R) mO →
            (prO = false → ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
              L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0CardStateMem stPtr stE sbO ⋆ R) mE →
              Q (false, ()) mE) →
            Jpost (jO, spO, prO, ()) mO :=
          fun jO spO prO sbO mO hspO hWfO hPhiO hBetaO hPrO hUnO hmO hQfO =>
            hJpost (jO, spO, prO, ()) mO (dfs_push_wp hVal hL0Val rfl rfl rfl hspO hWfO hPtA
              hPrO hUnO hmO hQfO
              (fun jN spN prN sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN' =>
                hStepEOut jN spN prN sbN' mN' hspN hWfN (hPhiN.trans hPhiO)
                  (hBetaN.trans hBetaO) hInvN hmN'))
        clear hJpost
        have hDoPostPr :
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p stride sbA.stackBs sp1.toNat) →
            Jpost (j, sp1, true, ()) mA := fun hPr =>
          hDoPost j sp1 true sbA mA (Nat.le_trans hsp1Le (Nat.le_succ _)) hWfA rfl rfl
            (fun _ => hPr) (fun h => nomatch h) hmAFull (fun h => nomatch h)
        fsteps_straight
        refine wp_jnz_split (fun hzcpT => ?_) (fun _ => ?_)
        · fsteps_straight
          obtain ⟨q, hqf1, hqlo, hqhi⟩ := hzcp hzcpT
          exact hDoPostPr (unifiedL0_topm_infeasible_zero_box hInvOpen q hqf1 hqlo hqhi)
        · fsteps_straight
          refine wp_jnz_split (fun hk1GtB => ?_) (fun _ => ?_)
          · fsteps_straight
            have hgt : st0.cardK.toNat < k1p.toNat := ult_true_lt hk1GtB
            exact hDoPostPr (unifiedL0_topm_infeasible_gt hInvOpen
              (by rw [decodeCardMode_cap, ← hk1All]; exact hgt))
          · fsteps_straight
            refine wp_group_unit fun Jni hJni => ?_
            have hDoNotInf : Jni () mA := hJni mA
              (dfs_stepE_leaf_wp hVal hL0Val rfl rfl rfl rfl hsp1Le hWfA hPtA hInvOpen hmAFull
                hQfail hDoPost)
            clear hJni
            fsteps_straight
            refine wp_jnz_split (fun hExTrue => ?_) (fun _ => by fsteps_straight; exact hDoNotInf)
            fsteps_straight
            refine wp_jnz_split (fun hSumLtB => ?_) (fun _ => by fsteps_straight; exact hDoNotInf)
            fsteps_straight
            have hNe0 : (flags &&& 1#64) ≠ 0#64 :=
              bne_iff_ne.mp (hExactDef.symm.trans hExTrue)
            have hMode : decodeCardMode flags st0.cardK.toNat = .exact st0.cardK.toNat :=
              decodeCardMode_eq_exact hNe0
            have hk1LeP : k1p.toNat ≤ P.p := hk1All.symm ▸ finCount_le_card _
            have huLeP : up.toNat ≤ P.p := huAll.symm ▸ finCount_le_card _
            have hSumToNat : (k1p + up).toNat = k1p.toNat + up.toNat :=
              bv64_add_toNat k1p up
                (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans hk1LeP hPpMax)
                  (Nat.le_trans huLeP hPpMax)) (by decide))
            have hLt : k1p.toNat + up.toNat < st0.cardK.toNat := hSumToNat ▸ ult_true_lt hSumLtB
            rw [hMode] at hInvOpen hDoPostPr
            dsimp only [ν] at hk1All huAll
            exact hDoPostPr (unifiedL0_topm_exact_infeasible_lt hInvOpen
              (hk1All ▸ huAll ▸ hLt))
    · -- `wasLeaf = true`: `err_code = 6; return false`
      fsteps_straight
      refine wp_jnz_t rfl ?_
      fsteps_straight
      refine wp_cm_st_errCode hmAExp rfl fun mE hmE => ?_
      fsteps_straight
      let stE : BwenL0CardStateStruct := { stA with cert := { stA.cert with errCode := 6#64 } }
      exact hQfail stE mE hPtA rfl ((cardDfsFullMem_iff_expMem stE hPtA sbA mE).mpr hmE)
  · -- `pruned = true`
    fsteps_straight
    refine wp_jnz_t rfl ?_
    fsteps_straight
    exact hStepEOut jVal sp1 true sbA mA (Nat.le_trans hsp1Le (Nat.le_succ _)) hWfA rfl rfl
      (hInvPr rfl) hmAFull

/-! ## 4. Phase 4c: `dfs_try_close_wp` & `dfs_prune_screen_wp` -/

private theorem dfs_try_close_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV uVal sp1 dLoBit muBit : BitVec 64}
    {pr1 : Bool} {Jdl : Cont [.bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws theta0Ws cj0Ws : List (BitVec 64)} {cur0Bs : List (BitVec 8)}
    {st0 st1 : BwenL0CardStateStruct} {sb1 : L0CardBufs} {M : Nat}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM)
    (htolF : f64IsFinite tol = true) (hDloF : f64IsFinite dLoBit = true)
    (hpBV : pBV = ps.p)
    (huCnt : uVal.toNat = nodeUndecCount (decodeAssign P.p cur0Bs))
    (huSame : uVal = 0#64 → sb1.curAssignBs = cur0Bs)
    (hWf1 : L0CardBufsWf P.n P.p M sb1) (hPt1 : L0CardPtEq st1 st0)
    (hPoolLe : st1.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs)
    (hDualCert : L0CardNodeDualCert P lam0 (decodeAssign P.p cur0Bs) st0.cardK.toNat
      (fun i => f64ValRat (theta0Ws.getD i.val 0#64))
      (f64ValRat muBit) (f64ValRat dLoBit)
      (fun j => f64ValRat (cj0Ws.getD j.val 0#64)))
    (hPr1 : pr1 = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat))
    (hUn1 : pr1 = false →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sb1.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat))
    (hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st1 sb1 ⋆ R) m1)
    (hOut : ∀ (pr2 : Bool) (st2 : BwenL0CardStateStruct) (m2 : Mem 64),
      L0CardPtEq st2 st0 → st2.nodesExplored = st1.nodesExplored →
      st2.poolLen = st1.poolLen →
      (pr2 = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat)) →
      (pr2 = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sb1.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st2 sb1 ⋆ R) m2 →
      Jdl (pr2, ()) m2) :
    wp Γ Q X (dfsTryCloseSub stPtr tol pBV uVal (Jdl, ()) dLoBit pr1) m1 := by
  subst hpBV
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := le_bwenAlign8 P.p
  have hStrLt : stride < 2 ^ 58 := bwenAlign8_lt_58 hPpMax
  unfold dfsTryCloseSub
  fsteps_straight
  refine wp_group_t (ts := [.bool]) fun Jlo hJlo => ?_
  have hJleafOut : ∀ (pr2 : Bool) (st2 : BwenL0CardStateStruct) (m2 : Mem 64),
      L0CardPtEq st2 st0 → st2.nodesExplored = st1.nodesExplored →
      st2.poolLen = st1.poolLen →
      (pr2 = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat)) →
      (pr2 = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sb1.curAssignBs ::
            decodeStack P.p stride sb1.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st2 sb1 ⋆ R) m2 →
      Jlo (pr2, ()) m2 := fun pr2 st2 m2 hPt2 hNod2 hLen2 hPr2 hUn2 hm2 =>
    hJlo (pr2, ()) m2 (by fsteps_straight; exact hOut pr2 st2 m2 hPt2 hNod2 hLen2 hPr2 hUn2 hm2)
  clear hJlo
  cases pr1
  · fsteps_straight
    refine wp_jnz_f rfl ?_
    fsteps_straight
    refine wp_jnz_split (fun hu0B => ?_) (fun _ => by
      fsteps_straight
      exact hJleafOut false st1 m1 hPt1 rfl rfl (fun h => nomatch h) hUn1 hm1Full)
    have hu0 : uVal = 0#64 := beq_iff_eq.mp hu0B
    have hCurSame : sb1.curAssignBs = cur0Bs := huSame hu0
    have hLeaf : ∀ j : Fin P.p, decodeAssign P.p sb1.curAssignBs j ≠ .undec := by
      rw [hCurSame]; refine nodeUndecCount_zero_imp ?_; rw [← huCnt, hu0]; rfl
    fsteps_straight
    refine wp_group_t (ts := [.bool]) fun Jtr hJtr => ?_
    have hJtry : ∀ (pr3 : Bool) (st3 : BwenL0CardStateStruct) (m3 : Mem 64),
        L0CardPtEq st3 st0 → st3.nodesExplored = st1.nodesExplored →
        st3.poolLen = st1.poolLen →
        (pr3 = true →
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
            (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st3.poolLen.toNat)
            (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat)) →
        (pr3 = false →
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
            (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st3.poolLen.toNat)
            (f64ValRat tol)
            (decodeAssign P.p sb1.curAssignBs ::
              decodeStack P.p stride sb1.stackBs sp1.toNat)) →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr st3 sb1 ⋆ R) m3 →
        Jtr (pr3, ()) m3 := fun pr3 st3 m3 hPt3 hNod3 hLen3 hPr3 hUn3 hm3 =>
      hJtr (pr3, ()) m3 (by
        fsteps_straight; exact hJleafOut pr3 st3 m3 hPt3 hNod3 hLen3 hPr3 hUn3 hm3)
    clear hJtr
    fsteps_straight
    have hmTryCall :
        (BwenL0CardStateMem stPtr st1 ⋆ array64 st1.pPoolPHi sb1.poolPHiWs ⋆
          array64 st1.pPoolBeta sb1.poolBetaWs ⋆ array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            array64 st1.pBetaCand sb1.betaCandWs ⋆ array64 st1.pThetaCand sb1.thetaCandWs ⋆
            array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
            array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pGBuf sb1.gWs ⋆
            array (t := i8) st1.pStackBuf sb1.stackBs ⋆ R)) m1 := by
      unfold L0CardStateMem at hm1Full; exact sep_try_close_pack ▸ hm1Full
    refine head_wp_call (vs := (stPtr, dLoBit, tol, ps.p, ())) rfl
      (hTryClose (stPtr, dLoBit, tol, ps.p, ()) m1 _ X
        ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs, sb1.curAssignBs, M, _, hmTryCall,
          by rw [hPp]; exact P.hp.1, by rw [hPp]; exact hPpMax,
          hM1, hMMax, hPoolLe, hWf1.1, by rw [hPp]; exact hWf1.2.1,
          by rw [hPp, hWf1.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
          by rw [hWf1.2.2.2.2.2.2.2.2.1]; exact hStrLt,
          by rw [hPp]; exact hPoolFin, hDloF, htolF, fun okCl hokCl => ?_⟩)
    cases okCl
    · fsteps_straight
      refine wp_jnz_f rfl ?_
      fsteps_straight
      exact hJtry false st1 m1 hPt1 rfl rfl (fun h => nomatch h) hUn1 hm1Full
    · obtain ⟨a, ha, hConsA, hGapA⟩ := hokCl rfl
      have hInvClosed :
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
            (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
            (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat) := by
        have hDual1 : L0CardNodeDualCert P lam0 (decodeAssign P.p sb1.curAssignBs)
            (decodeCardMode flags st0.cardK.toNat).cap
            (fun i => f64ValRat (theta0Ws.getD i.val 0#64)) (f64ValRat muBit) (f64ValRat dLoBit)
            (fun j => f64ValRat (cj0Ws.getD j.val 0#64)) := by
          rw [hCurSame, decodeCardMode_cap]; exact hDualCert
        have hConsA' : Consistent (decodeAssign P.p sb1.curAssignBs)
            ((decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat).beta a) := by
          have hpE : ps.p.toNat = P.p := hPp; revert hConsA; rw [hpE]; exact id
        have hGapA' : (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat).pHi a -
            f64ValRat dLoBit ≤ f64ValRat tol := by
          have hpE : ps.p.toNat = P.p := hPp; revert hGapA; rw [hpE]; exact id
        exact unifiedL0_topm_close_leaf (hUn1 rfl) hLeaf a
          (by rw [decodePool_len]; exact ha) hConsA' hDual1 hGapA'
      have hm1Exp : CoreBaseMem probPtr stPtr ps pb st0 st1 sb1.poolPHiWs sb1.betaCandWs
          sb1.curAssignBs (array (t := i8) st0.pStackBuf sb1.stackBs)
          (CardDfsTail lam0Ptr ps pb lam0Ws st0 sb1.poolBetaWs sb1.thetaCandWs sb1.rCandWs
            sb1.w2nWs sb1.cjWs sb1.gWs R) m1 :=
        (cardDfsFullMem_iff_expMem st1 hPt1 sb1 m1).mp hm1Full
      clear hm1Full hmTryCall
      fsteps_straight
      refine wp_jnz_t rfl ?_
      fsteps_straight
      refine wp_group_unit fun Jmn hJmn => ?_
      have hJmin : ∀ (minD : BitVec 64) (mMin : Mem 64),
          CoreBaseMem probPtr stPtr ps pb st0 { st1 with minDLo := minD } sb1.poolPHiWs
            sb1.betaCandWs sb1.curAssignBs (array (t := i8) st0.pStackBuf sb1.stackBs)
            (CardDfsTail lam0Ptr ps pb lam0Ws st0 sb1.poolBetaWs sb1.thetaCandWs sb1.rCandWs
              sb1.w2nWs sb1.cjWs sb1.gWs R) mMin →
          Jmn () mMin := fun minD mMin hmMin => hJmn mMin (by
        fsteps_straight
        let stMin : BwenL0CardStateStruct := { st1 with minDLo := minD }
        exact hJtry true stMin mMin hPt1 rfl rfl (fun _ => hInvClosed) (fun h => nomatch h)
          ((cardDfsFullMem_iff_expMem stMin hPt1 sb1 mMin).mpr hmMin))
      clear hJmn
      fsteps_straight
      refine wp_cm_ld_st_f64 22 st1.minDLo hm1Exp rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by
        fsteps_straight; exact hJmin st1.minDLo m1 hm1Exp)
      fsteps_straight
      refine wp_cm_st_minDLo hm1Exp rfl fun mMin hmMin => ?_
      fsteps_straight
      exact hJmin dLoBit mMin hmMin
  · fsteps_straight
    refine wp_jnz_t rfl ?_
    fsteps_straight
    exact hJleafOut true st1 m1 hPt1 rfl rfl hPr1 (fun h => nomatch h) hm1Full

private theorem dfs_prune_screen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV uVal sp1 muBit dLoBit gapHi uM : BitVec 64}
    {screenOn pruned : Bool} {Jmid : Cont [.bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stD : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mD : Mem 64}
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hPrF : pruned = false)
    (hFullNat : stD.poolLen.toNat = M)
    (huM_val : f64ValRat uM =
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stD.poolLen.toNat).pHi (M - 1))
    (hGapSub : f64IsFinite gapHi = true →
      f64IsFinite uM = true ∧ f64IsFinite dLoBit = true ∧
      f64ValRat uM - f64ValRat dLoBit ≤ f64ValRat gapHi)
    (hWfC : L0CardBufsWf P.n P.p M sbC) (hPtC : L0CardPtEq stD st0)
    (hDualCert : L0CardNodeDualCert P lam0 (decodeAssign P.p sbC.curAssignBs) st0.cardK.toNat
      (fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64))
      (f64ValRat muBit) (f64ValRat dLoBit)
      (fun j => f64ValRat (sbC.cjWs.getD j.val 0#64)))
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stD.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmDFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stD sbC ⋆ R) mD)
    (hOut : ∀ (pr1 : Bool) (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs) (m1 : Mem 64),
      L0CardBufsWf P.n P.p M sb1 → L0CardPtEq st1 st0 →
      st1.nodesExplored = stD.nodesExplored → st1.poolLen = stD.poolLen →
      sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
      sb1.stackBs = sbC.stackBs →
      (uVal = 0#64 → sb1.curAssignBs = sbC.curAssignBs) →
      (pr1 = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat)) →
      (pr1 = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sb1.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st1 sb1 ⋆ R) m1 →
      Jmid (pr1, ()) m1) :
    wp Γ Q X (dfsPruneScreenSub lam0Ptr stPtr tol pBV screenOn uVal pruned muBit dLoBit
      (Jmid, ()) gapHi) mD := by
  subst hpBV hPrF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := le_bwenAlign8 P.p
  have hStrLt : stride < 2 ^ 58 := bwenAlign8_lt_58 hPpMax
  have hPtRW : stD.pPoolPHi = st0.pPoolPHi ∧ stD.pPoolBeta = st0.pPoolBeta ∧
      stD.pBetaCand = st0.pBetaCand ∧ stD.pThetaCand = st0.pThetaCand ∧
      stD.pRCand = st0.pRCand ∧ stD.pWork2n = st0.pWork2n ∧
      stD.pCjBuf = st0.pCjBuf ∧ stD.pGBuf = st0.pGBuf ∧
      stD.pCurAssign = st0.pCurAssign ∧ stD.pStackBuf = st0.pStackBuf :=
    ⟨hPtC.1, hPtC.2.1, hPtC.2.2.1, hPtC.2.2.2.1, hPtC.2.2.2.2.1, hPtC.2.2.2.2.2.1,
      hPtC.2.2.2.2.2.2.1, hPtC.2.2.2.2.2.2.2.1, hPtC.2.2.2.2.2.2.2.2.1,
      hPtC.2.2.2.2.2.2.2.2.2.1⟩
  have hmDExp : CoreBaseMem probPtr stPtr ps pb st0 stD sbC.poolPHiWs sbC.betaCandWs
      sbC.curAssignBs (array (t := i8) st0.pStackBuf sbC.stackBs)
      (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbC.poolBetaWs sbC.thetaCandWs sbC.rCandWs
        sbC.w2nWs sbC.cjWs sbC.gWs R) mD :=
    (cardDfsFullMem_iff_expMem stD hPtC sbC mD).mp hmDFull
  unfold dfsPruneScreenSub
  fsteps_straight
  refine wp_group_t (ts := [.bool]) fun Jpr hJpr => ?_
  have hDoPr : ∀ (pr1 : Bool) (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs) (m1 : Mem 64),
      L0CardBufsWf P.n P.p M sb1 → L0CardPtEq st1 st0 →
      st1.nodesExplored = stD.nodesExplored → st1.poolLen = stD.poolLen →
      sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
      sb1.stackBs = sbC.stackBs →
      (uVal = 0#64 → sb1.curAssignBs = sbC.curAssignBs) →
      (pr1 = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat)) →
      (pr1 = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sb1.curAssignBs ::
            decodeStack P.p stride sb1.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st1 sb1 ⋆ R) m1 →
      Jpr (pr1, ()) m1 :=
    fun pr1 st1 sb1 m1 hWf1 hPt1 hNod1 hLen1 hPhi1 hBeta1 hStk1 huSame hPr1 hUn1 hm1 =>
      hJpr (pr1, ()) m1 (by
        fsteps_straight
        exact hOut pr1 st1 sb1 m1 hWf1 hPt1 hNod1 hLen1 hPhi1 hBeta1 hStk1 huSame hPr1 hUn1 hm1)
  clear hJpr
  fsteps_straight
  refine wp_group_unit fun Jscr hJscr => ?_
  have hDoScr : Jscr () mD := hJscr mD (by
    fsteps_straight
    refine wp_group_unit fun Jsd hJsd => ?_
    have hJscrDone : ∀ (sb1 : L0CardBufs) (m1 : Mem 64),
        L0CardBufsWf P.n P.p M sb1 →
        sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
        sb1.stackBs = sbC.stackBs → (uVal = 0#64 → sb1.curAssignBs = sbC.curAssignBs) →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs stD.poolLen.toNat) (f64ValRat tol)
          (decodeAssign P.p sb1.curAssignBs :: decodeStack P.p stride sb1.stackBs sp1.toNat) →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stD sb1 ⋆ R) m1 →
        Jsd () m1 := fun sb1 m1 hWf1 hPhi1 hBeta1 hStk1 huSame hInv1 hm1 => hJsd m1 (by
      fsteps_straight
      exact hDoPr false stD sb1 m1 hWf1 hPtC rfl rfl hPhi1 hBeta1 hStk1 huSame
        (fun h => nomatch h) (fun _ => hInv1) hm1)
    have hJscrSkip : Jsd () mD :=
      hJscrDone sbC mD hWfC rfl rfl rfl (fun _ => rfl) hInvC hmDFull
    clear hJsd
    fsteps_straight
    refine wp_jnz_split (fun huPosB => ?_) (fun _ => by fsteps_straight; exact hJscrSkip)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJscrSkip)
    fsteps_straight
    refine wp_jnz_split (fun hGapFinB => ?_) (fun _ => by fsteps_straight; exact hJscrSkip)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJscrSkip)
    have huPos : 0 < uVal.toNat := ult_true_lt huPosB
    have hGapF : f64IsFinite gapHi = true :=
      (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hGapFinB)
    obtain ⟨_, _, hGapLe⟩ := hGapSub hGapF
    have hGapPool :
        (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stD.poolLen.toNat).pHi (M - 1) -
          f64ValRat dLoBit ≤ f64ValRat gapHi := by
      rw [← huM_val]; exact hGapLe
    fsteps_straight
    refine wp_cm_ld_st_i64 17 st0.pCurAssign hmDExp rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_ld_st_i64 15 st0.pCjBuf hmDExp rfl (by decide) rfl ?_
    fsteps_straight
    have hmScrCall :
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
          array64 st0.pCjBuf sbC.cjWs ⋆
          (ProbMem probPtr ps pb ⋆ BwenL0CardStateMem stPtr stD ⋆
            array64 st0.pPoolPHi sbC.poolPHiWs ⋆ array64 st0.pPoolBeta sbC.poolBetaWs ⋆
            array64 st0.pBetaCand sbC.betaCandWs ⋆ array64 st0.pThetaCand sbC.thetaCandWs ⋆
            array64 st0.pRCand sbC.rCandWs ⋆ array64 st0.pWork2n sbC.w2nWs ⋆
            array64 st0.pGBuf sbC.gWs ⋆ array (t := i8) st0.pStackBuf sbC.stackBs ⋆ R)) mD := by
      have h1 := hmDFull
      unfold L0CardStateMem at h1
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW
      rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] at h1
      exact sep_screen_pack ▸ h1
    refine head_wp_call
      (vs := (lam0Ptr, st0.pCurAssign, st0.pCjBuf, ps.p, muBit, gapHi, ())) rfl
      (hScreen (lam0Ptr, st0.pCurAssign, st0.pCjBuf, ps.p, muBit, gapHi, ()) mD _ X
        ⟨lam0Ws, sbC.cjWs, sbC.curAssignBs, _, hmScrCall,
          by rw [hPp]; exact P.hp.1, by rw [hPp]; exact hPpMax,
          by rw [hPp]; exact hlamLen, by rw [hPp]; exact hWfC.2.2.2.2.2.2.1,
          by rw [hPp, hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
          by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
          fun j => (hlamVal ⟨j.val, by rw [← hPp]; exact j.isLt⟩).1,
          fun _ curBsS mS hcurSL hmS hScrSound => ?_⟩)
    let sbS : L0CardBufs := { sbC with curAssignBs := curBsS }
    have hInvS : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbS.poolPHiWs sbS.poolBetaWs stD.poolLen.toNat) (f64ValRat tol)
        (decodeAssign P.p sbS.curAssignBs :: decodeStack P.p stride sbS.stackBs sp1.toNat) := by
      dsimp only [sbS]
      refine unifiedL0_topm_screen_partial hInvC hM1
        (by rw [decodePool_len]; exact hFullNat) htolNN
        (by rw [decodeCardMode_cap]; exact hDualCert) hGapPool (fun j => ?_)
      have hstep := hScrSound ⟨j.val, by rw [hPp]; exact j.isLt⟩
      have hlamEq := (hlamVal j).2
      rcases hstep with h1 | ⟨hu, hf0, _, _, _, _, _, hlt⟩ | ⟨hu, hf1, _, _, _, _, _, hlt⟩
      · exact Or.inl h1
      · rw [hlamEq] at hlt; exact Or.inr (Or.inl ⟨hu, hf0, hlt⟩)
      · rw [hlamEq] at hlt; exact Or.inr (Or.inr ⟨hu, hf1, hlt⟩)
    fsteps_straight
    refine hJscrDone sbS mS
      ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1,
        hWfC.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.1,
        by rw [hcurSL]; exact hWfC.2.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.2⟩
      rfl rfl rfl (fun h0 => by rw [h0] at huPos; exact absurd huPos (Nat.lt_irrefl 0)) hInvS ?_
    unfold L0CardStateMem
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW
    rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
    exact sep_screen_pack.symm ▸ hmS)
  clear hJscr
  fsteps_straight
  refine wp_jnz_split (fun hGapFinB => ?_) (fun _ => by fsteps_straight; exact hDoScr)
  fsteps_straight
  refine wp_jnz_split (fun hLeTolB => ?_) (fun _ => by fsteps_straight; exact hDoScr)
  have hGapF : f64IsFinite gapHi = true :=
    (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hGapFinB)
  obtain ⟨_, _, hGapLe⟩ := hGapSub hGapF
  have hLeTol : f64ValRat gapHi ≤ f64ValRat tol :=
    (fcmpLeaf_eq_rat_le hGapF htolF).mp hLeTolB
  have hPruneInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stD.poolLen.toNat)
      (f64ValRat tol) (decodeStack P.p stride sbC.stackBs sp1.toNat) :=
    unifiedL0_topm_prune hInvC hM1 (by rw [decodePool_len]; exact hFullNat)
      (by rw [decodeCardMode_cap]; exact hDualCert)
      (by rw [← huM_val]; exact Rat.le_trans hGapLe hLeTol)
  fsteps_straight
  refine wp_group_unit fun Jmn hJmn => ?_
  have hJmin : ∀ (minD : BitVec 64) (mMin : Mem 64),
      CoreBaseMem probPtr stPtr ps pb st0 { stD with minDLo := minD } sbC.poolPHiWs sbC.betaCandWs
        sbC.curAssignBs (array (t := i8) st0.pStackBuf sbC.stackBs)
        (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbC.poolBetaWs sbC.thetaCandWs sbC.rCandWs
          sbC.w2nWs sbC.cjWs sbC.gWs R) mMin →
      Jmn () mMin := fun minD mMin hmMin => hJmn mMin (by
    fsteps_straight
    let stMin : BwenL0CardStateStruct := { stD with minDLo := minD }
    exact hDoPr true stMin sbC mMin hWfC hPtC rfl rfl rfl rfl rfl (fun _ => rfl)
      (fun _ => hPruneInv) (fun h => nomatch h)
      ((cardDfsFullMem_iff_expMem stMin hPtC sbC mMin).mpr hmMin))
  clear hJmn
  fsteps_straight
  refine wp_cm_ld_st_f64 22 stD.minDLo hmDExp rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by
    fsteps_straight; exact hJmin stD.minDLo mD hmDExp)
  fsteps_straight
  refine wp_cm_st_minDLo hmDExp rfl fun mMin hmMin => ?_
  fsteps_straight
  exact hJmin dLoBit mMin hmMin

/-! ## 5. Phase 4b: `dfs_dual_lower_wp` (`node_dual_lower` + Dispatch) -/

private theorem dfs_dual_lower_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV uVal sp1 muBit : BitVec 64}
    {screenOn pruned : Bool} {JdualOut : Cont [.bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stC : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mC : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM) (hPoolM : st0.poolM.toNat = M)
    (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hPrF : pruned = false)
    (huCnt : uVal.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs))
    (hWfC : L0CardBufsWf P.n P.p M sbC) (hPtC : L0CardPtEq stC st0)
    (hPoolLe : stC.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stC.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs)
    (hThetaF : ∀ i : Fin P.n, f64IsFinite (sbC.thetaCandWs.getD i.val 0#64) = true)
    (hConj : ConjBounds P (decodeAssign P.p sbC.curAssignBs)
      (fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64)) sbC.cjWs)
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stC.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmCFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stC sbC ⋆ R) mC)
    (hOut : ∀ (prOut : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      (prOut = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (prOut = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbA.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      JdualOut (prOut, ()) mA) :
    wp Γ Q X (dfsDualLowerSub probPtr lam0Ptr stPtr tol pBV kBV mBV screenOn uVal pruned
      (JdualOut, ()) muBit) mC := by
  subst hpBV hkBV hmBV hPrF
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := le_bwenAlign8 P.p
  have hStrLt : stride < 2 ^ 58 := bwenAlign8_lt_58 hPpMax
  change wp Γ Q X (dfsDualLowerSlice probPtr lam0Ptr stPtr st0.cardK st0.poolM false
    (JdualOut, ()) muBit
    (fun Jdl dLo pr1 => dfsTryCloseSub stPtr tol ps.p uVal Jdl dLo pr1)
    (fun dLo Jmid gapHi =>
      dfsPruneScreenSub lam0Ptr stPtr tol ps.p screenOn uVal false muBit dLo Jmid gapHi)) mC
  unfold dfsDualLowerSlice
  fsteps_straight
  refine wp_group_t (ts := [.bool]) fun Jdl hJdl => ?_
  have hDoDl : ∀ (prOut : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      (prOut = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p stride sbA.stackBs sp1.toNat)) →
      (prOut = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbA.curAssignBs :: decodeStack P.p stride sbA.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      Jdl (prOut, ()) mA :=
    fun prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA =>
      hJdl (prOut, ()) mA (by
        fsteps_straight
        exact hOut prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA)
  clear hJdl
  fsteps_straight
  have hmDualCall :
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr stC ⋆
        array64 stC.pThetaCand sbC.thetaCandWs ⋆ array64 stC.pCjBuf sbC.cjWs ⋆
        array (t := i8) stC.pCurAssign sbC.curAssignBs ⋆
        (array64 stC.pPoolPHi sbC.poolPHiWs ⋆ array64 stC.pPoolBeta sbC.poolBetaWs ⋆
          array64 stC.pBetaCand sbC.betaCandWs ⋆ array64 stC.pRCand sbC.rCandWs ⋆
          array64 stC.pWork2n sbC.w2nWs ⋆ array64 stC.pGBuf sbC.gWs ⋆
          array (t := i8) stC.pStackBuf sbC.stackBs ⋆ R)) mC := by
    unfold L0CardStateMem at hmCFull; exact sep_dual_pack ▸ hmCFull
  refine head_wp_call (vs := (probPtr, lam0Ptr, stPtr, st0.cardK, muBit, ())) rfl
    (hDual (probPtr, lam0Ptr, stPtr, st0.cardK, muBit, ()) mC _ X
      ⟨ps, pb, P, lam0, lam0Ws, sbC.thetaCandWs, sbC.cjWs, sbC.curAssignBs, stC, _,
        hmDualCall, hVal, hL0Val, hlamLen, hWfC.2.2.2.1, hWfC.2.2.2.2.2.2.1,
        by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
        by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
        hkLeP, hlamVal, hThetaF, hConj, fun okD certD mD hmD hokD => ?_⟩)
  let stD : BwenL0CardStateStruct := { stC with cert := certD }
  have hmDFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stD sbC ⋆ R) mD := by
    unfold L0CardStateMem; exact sep_dual_pack.symm ▸ hmD
  clear hmD hmCFull hmDualCall
  cases okD
  · fsteps_straight
    refine wp_jnz_f rfl ?_
    fsteps_straight
    exact hDoDl false stD sbC mD hWfC hPtC rfl rfl rfl rfl rfl
      (fun h => nomatch h) (fun _ => hInvC) hmDFull
  obtain ⟨hDloF, _, _, hDualCert⟩ := hokD rfl
  have hmDExp : CoreBaseMem probPtr stPtr ps pb st0 stD sbC.poolPHiWs sbC.betaCandWs
      sbC.curAssignBs (array (t := i8) st0.pStackBuf sbC.stackBs)
      (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbC.poolBetaWs sbC.thetaCandWs sbC.rCandWs
        sbC.w2nWs sbC.cjWs sbC.gWs R) mD :=
    (cardDfsFullMem_iff_expMem stD hPtC sbC mD).mp hmDFull
  fsteps_straight
  refine wp_jnz_t rfl ?_
  fsteps_straight
  refine wp_cm_ld_st_f64 0 certD.D_lo hmDExp (by simp) (by decide) rfl ?_
  fsteps_straight
  refine wp_group_t (ts := [.bool]) fun Jmid hJmid => ?_
  have hDoMid : ∀ (pr1 : Bool) (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs) (m1 : Mem 64),
      L0CardBufsWf P.n P.p M sb1 → L0CardPtEq st1 st0 →
      st1.nodesExplored = stC.nodesExplored → st1.poolLen = stC.poolLen →
      sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
      sb1.stackBs = sbC.stackBs →
      (uVal = 0#64 → sb1.curAssignBs = sbC.curAssignBs) →
      (pr1 = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat)) →
      (pr1 = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sb1.curAssignBs :: decodeStack P.p stride sb1.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st1 sb1 ⋆ R) m1 →
      Jmid (pr1, ()) m1 :=
    fun pr1 st1 sb1 m1 hWf1 hPt1 hNod1 hLen1 hPhi1 hBeta1 hStk1 huSame hPr1 hUn1 hm1Full =>
      hJmid (pr1, ()) m1 (by
        have hPoolLe1 : st1.poolLen.toNat ≤ M := hLen1.symm ▸ hPoolLe
        have hPoolFin1 : PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs := by
          rw [hLen1, hPhi1, hBeta1]; exact hPoolFin
        exact dfs_try_close_wp (muBit := muBit) hTryClose hVal hL0Val hM1 hMMax
          htolF hDloF rfl huCnt huSame hWf1 hPt1 hPoolLe1 hPoolFin1 hDualCert hPr1 hUn1 hm1Full
          (fun pr2 st2 m2 hPt2 hNod2 hLen2 hPr2 hUn2 hm2 =>
            hDoDl pr2 st2 sb1 m2 hWf1 hPt2 (hNod2.trans hNod1) (hLen2.trans hLen1)
              hPhi1 hBeta1 hStk1 hPr2 hUn2 hm2))
  clear hJmid
  fsteps_straight
  refine wp_cm_ld_st_i64 21 stD.poolLen hmDExp rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_jnz_split (fun hFullEqB => ?_) (fun _ => by
    fsteps_straight
    exact hDoMid false stD sbC mD hWfC hPtC rfl rfl rfl rfl rfl (fun _ => rfl)
      (fun h => nomatch h) (fun _ => hInvC) hmDFull)
  have hFullEq : stD.poolLen = st0.poolM := beq_iff_eq.mp hFullEqB
  have hFullNat : stD.poolLen.toNat = M := hPoolM ▸ congrArg BitVec.toNat hFullEq
  have hMm1 : (st0.poolM - 1#64).toNat = M - 1 :=
    hPoolM ▸ bv64_sub1_pos (hPoolM.symm ▸ hM1)
  have hPhiLen : sbC.poolPHiWs.length = M := hWfC.1
  have hMm1Lt : (st0.poolM - 1#64).toNat < sbC.poolPHiWs.length :=
    hPhiLen.symm ▸ hMm1.symm ▸ Nat.sub_lt hM1 (by decide)
  fsteps_straight
  refine wp_cm_ld_st_i64 9 st0.pPoolPHi hmDExp rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_cm_ld_poolPHi (st0.poolM - 1#64) hmDExp rfl hMm1Lt ?_
  fsteps_straight
  refine head_wp_call (vs := (sbC.poolPHiWs[(st0.poolM - 1#64).toNat]'hMm1Lt, certD.D_lo, ())) rfl
    (hSubHi (sbC.poolPHiWs[(st0.poolM - 1#64).toNat]'hMm1Lt, certD.D_lo, ()) mD _ X
      fun gapHi hGapSub => ?_)
  have huM_val : f64ValRat (sbC.poolPHiWs[(st0.poolM - 1#64).toNat]'hMm1Lt) =
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stD.poolLen.toNat).pHi (M - 1) := by
    rw [decodePool_pHi (len := stD.poolLen.toNat) (a := M - 1)
      (hFullNat.symm ▸ Nat.sub_lt hM1 (by decide))]
    rw [getElem_eq_getD sbC.poolPHiWs 0#64 hMm1Lt hMm1]
  exact dfs_prune_screen_wp hScreen hVal hL0Val hM1 hlamLen hlamVal htolF htolNN rfl rfl
    hFullNat huM_val hGapSub hWfC hPtC hDualCert hInvC hmDFull hDoMid

/-! ## 6. Phase 4a: `dfs_stepD_wp` (`compute_conj`, `select_mu`, & `dfs_dual_lower_wp`) -/

public theorem dfs_stepD_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV k1Val uVal jVal sp1 : BitVec 64}
    {screenOn pruned : Bool} {Jcd : Cont [i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stC : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mC : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM) (hPoolM : st0.poolM.toNat = M)
    (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hPrF : pruned = false)
    (huCnt : uVal.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs))
    (hWfC : L0CardBufsWf P.n P.p M sbC) (hPtC : L0CardPtEq stC st0)
    (hPoolLe : stC.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stC.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs)
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stC.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmCFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stC sbC ⋆ R) mC)
    (hOut : ∀ (jOut : BitVec 64) (prOut : Bool) (stA : BwenL0CardStateStruct)
      (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      (prOut = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (prOut = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbA.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      Jcd (jOut, prOut, ()) mA) :
    wp Γ Q X (dfsStepDSub probPtr lam0Ptr stPtr tol pBV kBV mBV screenOn k1Val uVal pruned
      (Jcd, ()) jVal) mC := by
  subst hpBV hkBV hmBV hPrF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := le_bwenAlign8 P.p
  have hStrLt : stride < 2 ^ 58 := bwenAlign8_lt_58 hPpMax
  have hPtRW : ∀ (stX : BwenL0CardStateStruct), L0CardPtEq stX st0 →
      stX.pPoolPHi = st0.pPoolPHi ∧ stX.pPoolBeta = st0.pPoolBeta ∧
      stX.pBetaCand = st0.pBetaCand ∧ stX.pThetaCand = st0.pThetaCand ∧
      stX.pRCand = st0.pRCand ∧ stX.pWork2n = st0.pWork2n ∧
      stX.pCjBuf = st0.pCjBuf ∧ stX.pGBuf = st0.pGBuf ∧
      stX.pCurAssign = st0.pCurAssign ∧ stX.pStackBuf = st0.pStackBuf :=
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  have hmCExp : CoreBaseMem probPtr stPtr ps pb st0 stC sbC.poolPHiWs sbC.betaCandWs
      sbC.curAssignBs (array (t := i8) st0.pStackBuf sbC.stackBs)
      (CardDfsTail lam0Ptr ps pb lam0Ws st0 sbC.poolBetaWs sbC.thetaCandWs sbC.rCandWs
        sbC.w2nWs sbC.cjWs sbC.gWs R) mC :=
    (cardDfsFullMem_iff_expMem stC hPtC sbC mC).mp hmCFull
  change wp Γ Q X (dfsStepDSlice probPtr lam0Ptr stPtr ps.p st0.cardK k1Val uVal false
    (Jcd, ()) jVal
    (fun JdualOut muBit =>
      dfsDualLowerSub probPtr lam0Ptr stPtr tol ps.p st0.cardK st0.poolM screenOn uVal false
        JdualOut muBit)) mC
  unfold dfsStepDSlice
  fsteps_straight
  refine wp_cm_ld_st_i64 17 st0.pCurAssign hmCExp rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_cm_ld_st_i64 12 st0.pThetaCand hmCExp rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_cm_ld_st_i64 15 st0.pCjBuf hmCExp rfl (by decide) rfl ?_
  fsteps_straight
  have hmConjCall :
      (ProbMem probPtr ps pb ⋆ array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
        array64 st0.pThetaCand sbC.thetaCandWs ⋆ array64 st0.pCjBuf sbC.cjWs ⋆
        BwenCertOutMem stPtr stC.cert ⋆
        (array64 (stPtr + 72#64)
            [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
             st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
             st0.poolM, stC.poolLen, stC.minDLo, stC.nodesExplored] ⋆
          array64 lam0Ptr lam0Ws ⋆ array64 st0.pPoolPHi sbC.poolPHiWs ⋆
          array64 st0.pPoolBeta sbC.poolBetaWs ⋆ array64 st0.pBetaCand sbC.betaCandWs ⋆
          array64 st0.pRCand sbC.rCandWs ⋆ array64 st0.pWork2n sbC.w2nWs ⋆
          array64 st0.pGBuf sbC.gWs ⋆ array (t := i8) st0.pStackBuf sbC.stackBs ⋆ R)) mC := by
    have h1 := hmCFull
    unfold L0CardStateMem at h1; rw [cardStateMem_split_cert] at h1
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW stC hPtC
    rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtC.2.2.2.2.2.2.2.2.2.2.1,
      hPtC.2.2.2.2.2.2.2.2.2.2.2] at h1
    exact sep_conj_pack ▸ h1
  refine head_wp_call
    (vs := (probPtr, st0.pCurAssign, st0.pThetaCand, st0.pCjBuf, stPtr, ())) rfl
    (hConj (probPtr, st0.pCurAssign, st0.pThetaCand, st0.pCjBuf, stPtr, ()) mC _ X
      ⟨ps, pb, P, sbC.thetaCandWs, sbC.cjWs, sbC.curAssignBs, stC.cert, _, hmConjCall,
        hVal, hPpMax, by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
        by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
        hWfC.2.2.2.1, hWfC.2.2.2.2.2.2.1, fun okCj cjWs1 cert1 m1 hcjL hm1 hokCj => ?_⟩)
  let st1 : BwenL0CardStateStruct := { stC with cert := cert1 }
  let sb1 : L0CardBufs := { sbC with cjWs := cjWs1 }
  have hWf1 : L0CardBufsWf P.n P.p M sb1 :=
    ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1, hWfC.2.2.2.2.2.1, hcjL,
      hWfC.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.2⟩
  have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
    unfold L0CardStateMem; rw [cardStateMem_split_cert]
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtC
    rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtC.2.2.2.2.2.2.2.2.2.2.1,
      hPtC.2.2.2.2.2.2.2.2.2.2.2]
    exact sep_conj_pack.symm ▸ hm1
  clear hm1 hmCExp hmCFull hmConjCall
  fsteps_straight
  refine wp_group_t (ts := [.bool]) fun Jdo hJdo => ?_
  have hJdualOut : ∀ (prOut : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      (prOut = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p stride sbA.stackBs sp1.toNat)) →
      (prOut = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbA.curAssignBs :: decodeStack P.p stride sbA.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      Jdo (prOut, ()) mA :=
    fun prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA =>
      hJdo (prOut, ()) mA (by
        fsteps_straight
        exact hOut jVal prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA)
  clear hJdo
  cases okCj
  · fsteps_straight
    refine wp_jnz_f rfl ?_
    fsteps_straight
    exact hJdualOut false st1 sb1 m1 hWf1 hPtC rfl rfl rfl rfl rfl
      (fun h => nomatch h) (fun _ => hInvC) hm1Full
  · obtain ⟨hThetaF, hConj1⟩ := hokCj rfl
    fsteps_straight
    refine wp_jnz_t rfl ?_
    fsteps_straight
    refine wp_group_t (ts := [f64]) fun Jmu hJmu => ?_
    have hDoMu : ∀ (muBit : BitVec 64) (sb2 : L0CardBufs) (m2 : Mem 64),
        L0CardBufsWf P.n P.p M sb2 →
        sb2.poolPHiWs = sbC.poolPHiWs → sb2.poolBetaWs = sbC.poolBetaWs →
        sb2.thetaCandWs = sbC.thetaCandWs → sb2.cjWs = cjWs1 →
        sb2.curAssignBs = sbC.curAssignBs → sb2.stackBs = sbC.stackBs →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr st1 sb2 ⋆ R) m2 →
        Jmu (muBit, ()) m2 :=
      fun muBit sb2 m2 hWf2 hPhi2 hBeta2 hTh2 hCj2 hCur2 hStk2 hm2 =>
        hJmu (muBit, ()) m2 (by
          have hInv2 : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs st1.poolLen.toNat) (f64ValRat tol)
              (decodeAssign P.p sb2.curAssignBs ::
                decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) := by
            rw [hPhi2, hBeta2, hCur2, hStk2]; exact hInvC
          have huCnt2 : uVal.toNat = nodeUndecCount (decodeAssign P.p sb2.curAssignBs) := by
            rw [hCur2]; exact huCnt
          have hPoolFin2 : PoolWordsFinite P.p st1.poolLen.toNat sb2.poolPHiWs sb2.poolBetaWs := by
            rw [hPhi2, hBeta2]; exact hPoolFin
          have hThetaF2 : ∀ i : Fin P.n, f64IsFinite (sb2.thetaCandWs.getD i.val 0#64) = true := by
            rw [hTh2]; exact hThetaF
          have hConj2 : ConjBounds P (decodeAssign P.p sb2.curAssignBs)
              (fun i => f64ValRat (sb2.thetaCandWs.getD i.val 0#64)) sb2.cjWs := by
            rw [hCur2, hTh2, hCj2]; exact hConj1
          exact dfs_dual_lower_wp (stC := st1) hSubHi hTryClose hDual hScreen
            hVal hL0Val hM1 hMMax hPoolM hkLeP hlamLen hlamVal htolF htolNN rfl rfl rfl rfl
            huCnt2 hWf2 hPtC hPoolLe hPoolFin2 hThetaF2 hConj2 hInv2 hm2
            (fun prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA =>
              hJdualOut prOut stA sbA mA hWfA hPtA hNodA hLenA
                (hPhiA.trans hPhi2) (hBetaA.trans hBeta2) (hStkA.trans hStk2) hPrA hUnA hmA))
    clear hJmu
    have hm1Exp : CoreBaseMem probPtr stPtr ps pb st0 st1 sb1.poolPHiWs sb1.betaCandWs
        sb1.curAssignBs (array (t := i8) st0.pStackBuf sb1.stackBs)
        (CardDfsTail lam0Ptr ps pb lam0Ws st0 sb1.poolBetaWs sb1.thetaCandWs sb1.rCandWs
          sb1.w2nWs sb1.cjWs sb1.gWs R) m1 :=
      (cardDfsFullMem_iff_expMem st1 hPtC sb1 m1).mp hm1Full
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by
      fsteps_straight; exact hDoMu 0#64 sb1 m1 hWf1 rfl rfl rfl rfl rfl rfl hm1Full)
    -- `u > 0`: call `select_mu` & sanitize
    fsteps_straight
    refine wp_cm_ld_st_i64 17 st0.pCurAssign hm1Exp rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_ld_st_i64 15 st0.pCjBuf hm1Exp rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_cm_ld_st_i64 16 st0.pGBuf hm1Exp rfl (by decide) rfl ?_
    fsteps_straight
    have hmSelCall :
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) st0.pCurAssign sb1.curAssignBs ⋆
          array64 st0.pCjBuf sb1.cjWs ⋆ array64 st0.pGBuf sb1.gWs ⋆
          (ProbMem probPtr ps pb ⋆ BwenL0CardStateMem stPtr st1 ⋆
            array64 st0.pPoolPHi sb1.poolPHiWs ⋆ array64 st0.pPoolBeta sb1.poolBetaWs ⋆
            array64 st0.pBetaCand sb1.betaCandWs ⋆ array64 st0.pThetaCand sb1.thetaCandWs ⋆
            array64 st0.pRCand sb1.rCandWs ⋆ array64 st0.pWork2n sb1.w2nWs ⋆
            array (t := i8) st0.pStackBuf sb1.stackBs ⋆ R)) m1 := by
      unfold L0CardStateMem at hm1Full
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtC
      rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] at hm1Full
      exact sep_selmu_pack ▸ hm1Full
    refine head_wp_call
      (vs := (lam0Ptr, st0.pCurAssign, st0.pCjBuf, st0.pGBuf, ps.p, st0.cardK - k1Val, ())) rfl
      (hSelMu (lam0Ptr, st0.pCurAssign, st0.pCjBuf, st0.pGBuf, ps.p, st0.cardK - k1Val, ()) m1 _ X
        ⟨lam0Ws, sb1.cjWs, sb1.gWs, sb1.curAssignBs, _, hmSelCall,
          by rw [hPp]; exact P.hp.1, by rw [hPp]; exact hPpMax,
          by rw [hPp]; exact hlamLen,
          by rw [hPp, hWf1.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
          by rw [hWf1.2.2.2.2.2.2.2.2.1]; exact hStrLt,
          by rw [hPp]; exact hWf1.2.2.2.2.2.2.1,
          by rw [hPp]; exact hWf1.2.2.2.2.2.2.2.1, fun muRaw gWs2 m2 hgL hm2 => ?_⟩)
    let sb2 : L0CardBufs := { sb1 with gWs := gWs2 }
    have hWf2 : L0CardBufsWf P.n P.p M sb2 :=
      ⟨hWf1.1, hWf1.2.1, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
        hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1, by rw [← hPp]; exact hgL,
        hWf1.2.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.2⟩
    have hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st1 sb2 ⋆ R) m2 := by
      unfold L0CardStateMem
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtC
      rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
      exact sep_selmu_pack.symm ▸ hm2
    fsteps_straight
    refine wp_group_t (ts := [f64]) fun Jsan hJsan => ?_
    have hDoSan : ∀ muOut : BitVec 64, Jsan (muOut, ()) m2 := fun muOut => hJsan (muOut, ()) m2 (by
      fsteps_straight; exact hDoMu muOut sb2 m2 hWf2 rfl rfl rfl rfl rfl rfl hm2Full)
    clear hJsan
    fsteps_straight
    refine wp_jnz_split (fun _ => by
        fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoSan muRaw)
          (fun _ => by fsteps_straight; exact hDoSan 0#64))
      (fun _ => by fsteps_straight; exact hDoSan 0#64)

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMStepED
