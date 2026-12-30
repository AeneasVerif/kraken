/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Csc.DotCol`: Verified WP Proof for `bwen_csc_dot_col` (`<= std3`)

Verifies `bwen_csc_dot_col` against `bwenCscDotColSpec`:
1. Handles empty columns (`m = 0`), Rump accumulation (`CscDotAccState`), exact-zero fast path
   (`abs_s == 0.0` with per-entry zero check), and tight per-column `m = c1 - c0 ≤ n` enclosure
   (`cscDotAccState_enclosure`).
2. Connects the slice sum `cscColDotSlice` directly to `P.xtVec v j` via
   `CscHelpers.xtVec_eq_cscColDotSlice` (`WireCsc.finSum_eq_csc_sum_slice`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Csc.DotCol

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 0. Zero-Bloat Local Arithmetic, Separation, & Direct WP Helpers -/

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm j.toNat 8])

private theorem bv64_addr_idx4 (base j : BitVec 64) :
    base + j * 4#64 = base + BitVec.ofNat 64 (4 * j.toNat) :=
  congrArg (base + ·) (by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm j.toNat 4])

private theorem bv64_add1_lt_dim {j : BitVec 64} {n : Nat}
    (hj : j.toNat < n) (hn : n ≤ bwenMaxDim) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hn) (by decide))

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem nat_lt_of_lt_succ_ne {k j : Nat} (h1 : k < j + 1) (hne : k ≠ j) : k < j :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hne

private theorem nat_add_lt_of_lt_sub {c0 c1 t nnz : Nat}
    (hc01 : c0 ≤ c1) (hc1N : c1 ≤ nnz) (ht : t < c1 - c0) : c0 + t < nnz :=
  Nat.lt_of_lt_of_le (Nat.add_sub_of_le hc01 ▸ Nat.add_lt_add_left ht c0) hc1N

private theorem take_drop_len {α : Type} {xs : List α} {c0 c1 n : Nat}
    (hlen : xs.length = n) (hc1N : c1 ≤ n) :
    ((xs.drop c0).take (c1 - c0)).length = c1 - c0 := by
  rw [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left (Nat.sub_le_sub_right hc1N c0)

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs}
    {body : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

private theorem f64IsFinite_of_expMask_bne {w : BitVec 64}
    (h : ((w &&& 0x7FF0000000000000#64) != 0x7FF0000000000000#64) = true) :
    f64IsFinite w = true :=
  (f64IsFinite_iff_expMask w).mpr (bne_iff_ne.mp h)

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_dot_pack {P C Rs R1 R2 Vs V1 V2 Y LP LN RH LO HI G V O R : Mem 64 → Prop} :
    ((P ⋆ C ⋆ (Rs ⋆ (R1 ⋆ R2)) ⋆ (Vs ⋆ (V1 ⋆ V2)) ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆
      V ⋆ O ⋆ R) =
      (P ⋆ C ⋆ Rs ⋆ Vs ⋆ V ⋆ O ⋆
        ((R1 ⋆ R2) ⋆ (V1 ⋆ V2) ⋆ (Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆ R)) := by
  let Rr := R1 ⋆ R2; let Vr := V1 ⋆ V2; let Tl := Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G
  have hL : ((P ⋆ C ⋆ (Rs ⋆ (R1 ⋆ R2)) ⋆ (Vs ⋆ (V1 ⋆ V2)) ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆
      V ⋆ O ⋆ R) =
      (P ⋆ (C ⋆ (Rs ⋆ (Rr ⋆ (Vs ⋆ (Vr ⋆ (Tl ⋆ (V ⋆ (O ⋆ R))))))))) := by
    simp only [Rr, Vr, Tl, sep_assoc]
  have hR : (P ⋆ C ⋆ Rs ⋆ Vs ⋆ V ⋆ O ⋆
      ((R1 ⋆ R2) ⋆ (V1 ⋆ V2) ⋆ (Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆ R)) =
      (P ⋆ (C ⋆ (Rs ⋆ (Vs ⋆ (V ⋆ (O ⋆ (Rr ⋆ (Vr ⋆ (Tl ⋆ R))))))))) := by
    simp only [Rr, Vr, Tl, sep_assoc]
  rw [hL, hR]
  congr 1; congr 1; congr 1
  rw [sep_lc Rr Vs]; congr 1
  rw [sep_lc Tl V, sep_lc Vr V, sep_lc Rr V]; congr 1
  rw [sep_lc Tl O, sep_lc Vr O, sep_lc Rr O]

private theorem store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

private def DotMem (probPtr rOff vOff vPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs)
    (rSlice : List (BitVec 32)) (vSlice vWs : List (BitVec 64))
    (out : BwenCertOutStruct) (Rsh : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr ps.toWords ⋆ array64 ps.pColPtr pb.colPtrWs ⋆
    array (t := i32) rOff rSlice ⋆ array64 vOff vSlice ⋆ array64 vPtr vWs ⋆
    array64 outPtr out.toWords ⋆ Rsh

private theorem wp_dot_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr rOff vOff vPtr outPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {rSlice : List (BitVec 32)} {vSlice vWs : List (BitVec 64)} {out : BwenCertOutStruct}
    {Rsh : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs out Rsh m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 16)
    (hv : ps.toWords[i]'(list_lt 16 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold DotMem at hm; simp only [sep_assoc] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 16 rfl hi) hm, hk⟩

private theorem wp_dot_ld_colPtr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr rOff vOff vPtr outPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {rSlice : List (BitVec 32)} {vSlice vWs : List (BitVec 64)} {out : BwenCertOutStruct}
    {Rsh : Mem 64 → Prop} (idx : Nat) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs out Rsh m)
    (ha : a.val = ps.pColPtr + BitVec.ofNat 64 (8 * idx)) (hi : idx < pb.colPtrWs.length)
    (hk : wp Γ Q X (k (pb.colPtrWs[idx]'hi)) m) : wp Γ Q X (.load i64 a k) m := by
  unfold DotMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 probPtr _)] at hm
  exact ⟨_, ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_dot_ld_ridx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr rOff vOff vPtr outPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {rSlice : List (BitVec 32)} {vSlice vWs : List (BitVec 64)} {out : BwenCertOutStruct}
    {Rsh : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs out Rsh m)
    (ha : a.val = rOff + idx * 4#64) (hi : idx.toNat < rSlice.length)
    (hk : wp Γ Q X (k (rSlice[idx.toNat]'hi)) m) : wp Γ Q X (.load i32 a k) m := by
  unfold DotMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pColPtr _), sep_lc (array64 probPtr _)] at hm
  exact ⟨_, (ha.trans (bv64_addr_idx4 rOff idx)) ▸ loadVal_array (t := i32) (by decide) hi hm, hk⟩

private theorem wp_dot_ld_vals {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr rOff vOff vPtr outPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {rSlice : List (BitVec 32)} {vSlice vWs : List (BitVec 64)} {out : BwenCertOutStruct}
    {Rsh : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs out Rsh m)
    (ha : a.val = vOff + idx * 8#64) (hi : idx.toNat < vSlice.length)
    (hk : wp Γ Q X (k (vSlice[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold DotMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array (t := i32) rOff _), sep_lc (array64 ps.pColPtr _),
    sep_lc (array64 probPtr _)] at hm
  exact ⟨_, (ha.trans (bv64_addr_idx8 vOff idx)) ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_dot_ld_v {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr rOff vOff vPtr outPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {rSlice : List (BitVec 32)} {vSlice vWs : List (BitVec 64)} {out : BwenCertOutStruct}
    {Rsh : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs out Rsh m)
    (ha : a.val = vPtr + idx * 8#64) (hi : idx.toNat < vWs.length)
    (hk : wp Γ Q X (k (vWs[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold DotMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 vOff _), sep_lc (array (t := i32) rOff _),
    sep_lc (array64 ps.pColPtr _), sep_lc (array64 probPtr _)] at hm
  exact ⟨_, (ha.trans (bv64_addr_idx8 vPtr idx)) ▸ loadVal_array64 hi hm, hk⟩

private theorem sep_dot_out_pull {P C Rs Vs V O R : Mem 64 → Prop} :
    (P ⋆ C ⋆ Rs ⋆ Vs ⋆ V ⋆ O ⋆ R) = (O ⋆ (P ⋆ C ⋆ Rs ⋆ Vs ⋆ V ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc V O, sep_lc Vs O, sep_lc Rs O, sep_lc C O, sep_lc P O]

private theorem wp_dot_st_tmp_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr rOff vOff vPtr outPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {rSlice : List (BitVec 32)} {vSlice vWs : List (BitVec 64)} {out : BwenCertOutStruct}
    {Rsh : Mem 64 → Prop} {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs out Rsh m)
    (ha : a.val = outPtr + 32#64)
    (hk : ∀ m', DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs
      { out with tmp_lo := v.val } Rsh m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold DotMem at hm
  have hs := store_f64_array64 (i := 4) v.val (list_lt 9 rfl (by decide)) (sep_dot_out_pull ▸ hm)
  have hset : out.toWords.set 4 v.val = { out with tmp_lo := v.val }.toWords := rfl
  rw [hset] at hs
  exact ⟨ha ▸ hs.1, hk _ (by unfold DotMem; exact sep_dot_out_pull.symm ▸ (ha ▸ hs.2))⟩

private theorem wp_dot_st_tmp_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr rOff vOff vPtr outPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {rSlice : List (BitVec 32)} {vSlice vWs : List (BitVec 64)} {out : BwenCertOutStruct}
    {Rsh : Mem 64 → Prop} {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs out Rsh m)
    (ha : a.val = outPtr + 40#64)
    (hk : ∀ m', DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs
      { out with tmp_hi := v.val } Rsh m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold DotMem at hm
  have hs := store_f64_array64 (i := 5) v.val (list_lt 9 rfl (by decide)) (sep_dot_out_pull ▸ hm)
  have hset : out.toWords.set 5 v.val = { out with tmp_hi := v.val }.toWords := rfl
  rw [hset] at hs
  exact ⟨ha ▸ hs.1, hk _ (by unfold DotMem; exact sep_dot_out_pull.symm ▸ (ha ▸ hs.2))⟩

private theorem cscColDotSlice_eq_foldl {M : CscMat} (hV : CscMatValid M)
    (j : Fin M.p) (v : RVec M.n) :
    let c0 := M.colPtr j.castSucc
    let c1 := M.colPtr j.succ
    let m := c1 - c0
    cscColDotSlice M hV j v =
      (List.range m).foldl
        (fun acc t => acc +
          if h : c0 + t < M.nnz then
            let k : Fin M.nnz := ⟨c0 + t, h⟩
            f64ValRat (M.valsBits k) * v ⟨M.rowIdx k, hV.rowLt k⟩
          else 0) 0 := by
  unfold cscColDotSlice
  have hc01 := hV.ptrMono j
  have hc1 := csc_colPtr_le_nnz hV j.succ
  refine finSum_eq_foldl_range _ _ fun t => ?_
  have hlt : M.colPtr j.castSucc + t.val < M.nnz := nat_add_lt_of_lt_sub hc01 hc1 t.isLt
  simp only [hlt, ↓reduceDIte]

private theorem foldl_range_step (f : Nat → Rat) (k : Nat) :
    (List.range (k + 1)).foldl (fun acc t => acc + f t) 0 =
      (List.range k).foldl (fun acc t => acc + f t) 0 + f k := by
  rw [List.range_succ, List.foldl_append]; rfl

private theorem foldl_range_zero_of_all_zero (f : Nat → Rat) :
    ∀ m : Nat, (∀ t < m, f t = 0) →
      (List.range m).foldl (fun acc t => acc + f t) 0 = 0
  | 0, _ => rfl
  | m + 1, hz => by
    rw [foldl_range_step,
      foldl_range_zero_of_all_zero f m (fun t ht => hz t (Nat.lt_succ_of_lt ht)),
      hz m (Nat.lt_succ_self m), Rat.add_zero]

private theorem csc_rowIdx_slice_split {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {M : CscMat} {P : UnifiedProb} {c0 c1 : Nat}
    (hVal : ValidatedCscProb ps pb M P) (hc01 : c0 ≤ c1) (hc1N : c1 ≤ M.nnz) :
    array (t := i32) ps.pRowIdx pb.rowIdxWs =
      (array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * c0))
        ((pb.rowIdxWs.drop c0).take (c1 - c0)) ⋆
       (array (t := i32) ps.pRowIdx (pb.rowIdxWs.take c0) ⋆
        array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * c1)) (pb.rowIdxWs.drop c1))) := by
  have hc0L : c0 ≤ pb.rowIdxWs.length := hVal.hrowL.symm ▸ Nat.le_trans hc01 hc1N
  have hdropGe : c1 - c0 ≤ (pb.rowIdxWs.drop c0).length := by
    rw [List.length_drop, hVal.hrowL]; exact Nat.sub_le_sub_right hc1N c0
  have h4 : 4 * c0 + 4 * (c1 - c0) = 4 * c1 := by rw [← Nat.mul_add, Nat.add_sub_of_le hc01]
  rw [array_i32_split_at ps.pRowIdx pb.rowIdxWs c0 hc0L,
    array_i32_split_at (ps.pRowIdx + BitVec.ofNat 64 (4 * c0)) (pb.rowIdxWs.drop c0) (c1 - c0)
      hdropGe,
    List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, h4, Nat.add_sub_of_le hc01,
    ← sep_assoc, sep_comm (array (t := i32) ps.pRowIdx _), sep_assoc]

private theorem csc_vals_slice_split {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {M : CscMat} {P : UnifiedProb} {c0 c1 : Nat}
    (hVal : ValidatedCscProb ps pb M P) (hc01 : c0 ≤ c1) (hc1N : c1 ≤ M.nnz) :
    array64 ps.pVals pb.valsWs =
      (array64 (ps.pVals + BitVec.ofNat 64 (8 * c0)) ((pb.valsWs.drop c0).take (c1 - c0)) ⋆
       (array64 ps.pVals (pb.valsWs.take c0) ⋆
        array64 (ps.pVals + BitVec.ofNat 64 (8 * c1)) (pb.valsWs.drop c1))) := by
  have hfit : c0 + (c1 - c0) ≤ pb.valsWs.length := by
    rw [Nat.add_sub_of_le hc01, hVal.hvalL]; exact hc1N
  rw [array64_slice_out ps.pVals pb.valsWs c0 (c1 - c0) hfit, Nat.add_sub_of_le hc01]

private theorem f64ValRat_eq_zero_of_fcmp_ne_false {x : BitVec 64}
    (hcf : fcmpLeaf .ne .d x 0#64 = false) : f64ValRat x = 0 := by
  by_cases hfin : f64IsFinite x = true
  · by_cases h0 : f64ValRat x = 0
    · exact h0
    · exfalso; have hne := (fcmpLeaf_ne_zero_iff hfin).mpr h0; rw [hcf] at hne; cases hne
  · exfalso
    have hnot : f64IsFinite x = false := Bool.eq_false_iff.mpr hfin
    have hne : fcmpLeaf .ne .d x 0#64 = true := by
      have hu := (f64IsFinite_iff_isFinite _).symm.trans hnot
      unfold fcmpLeaf
      cases hup : unpackFloat .d x with
      | notANumber => rfl
      | infinity sgn => cases sgn <;> rfl
      | zero _ | finite _ _ _ _ => rw [hup] at hu; cases hu
    rw [hcf] at hne; cases hne

/-! ## 1. Compact Sub-AST Slices & Post-Loop WP -/

private c0_subexpr_slice! dotColHeadSlice from bwen_csc_dot_col_body at []
  cut [kPost at [to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]]

private c0_subexpr! dotColPostLoopSub from bwen_csc_dot_col_body at
  [to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private theorem dot_col_post_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {probPtr j vPtr uOverDenHi outPtr rOff vOff mBV s absS : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {vWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R Rsh : Mem 64 → Prop}
    {rSlice : List (BitVec 32)} {vSlice : List (BitVec 64)} {mem : Mem 64}
    {c0 c1 : Nat} {termFn : Nat → Rat}
    (hVal : ValidatedCscProb ps pb M P) (hvL : vWs.length = P.n) (hj : j.toNat < P.p)
    (hc01 : c0 ≤ c1) (hc1N : c1 ≤ M.nnz) (hmPos : 1 ≤ c1 - c0) (hmLeN : c1 - c0 ≤ P.n)
    (hmBV : mBV.toNat = c1 - c0)
    (hrSliceDef : rSlice = (pb.rowIdxWs.drop c0).take (c1 - c0))
    (hvSliceDef : vSlice = (pb.valsWs.drop c0).take (c1 - c0))
    (hrSL : rSlice.length = c1 - c0) (hvSL : vSlice.length = c1 - c0)
    (hRowSliceLt : ∀ (idx : Nat) (hidx : idx < c1 - c0),
      (rSlice[idx]'(hrSL.symm ▸ hidx)).toNat < P.n)
    (hTermDef : ∀ t, termFn t =
      if h : c0 + t < M.nnz then
        let k : Fin M.nnz := ⟨c0 + t, h⟩
        f64ValRat (M.valsBits k) *
          f64ValRat (vWs.getD (M.rowIdx k) 0#64)
      else 0)
    (hXtEq : P.xtVec (fun i => f64ValRat (vWs.getD i.val 0#64)) ⟨j.toNat, hj⟩ =
      (List.range (c1 - c0)).foldl (fun acc t => acc + termFn t) 0)
    (hAcc : CscDotAccState s absS (c1 - c0)
      (P.xtVec (fun i => f64ValRat (vWs.getD i.val 0#64)) ⟨j.toNat, hj⟩))
    (hmUnf : DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs out0 Rsh mem)
    (hmBack : ∀ lo' hi' m',
      DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs
        { out0 with tmp_lo := lo', tmp_hi := hi' } Rsh m' →
      (CscProbMem probPtr ps pb ⋆ array64 vPtr vWs ⋆
        BwenCertOutMem outPtr { out0 with tmp_lo := lo', tmp_hi := hi' } ⋆ R) m')
    (hRetOut : ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
      (CscProbMem probPtr ps pb ⋆ array64 vPtr vWs ⋆
        BwenCertOutMem outPtr { out0 with tmp_lo := lo', tmp_hi := hi' } ⋆ R) m' →
      (ok = true →
        f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
        (CscDotDenomCtx P.n uOverDenHi →
          f64ValRat lo' ≤ P.xtVec (fun i => f64ValRat (vWs.getD i.val 0#64)) ⟨j.toNat, hj⟩ ∧
          P.xtVec (fun i => f64ValRat (vWs.getD i.val 0#64)) ⟨j.toNat, hj⟩ ≤ f64ValRat hi')) →
      Q (ok, ()) m') :
    wp Γ Q X (dotColPostLoopSub vPtr uOverDenHi outPtr mBV rOff vOff s absS) mem := by
  unfold dotColPostLoopSub
  have hnM := P.hn.2
  have hmLeDim : c1 - c0 ≤ bwenMaxDim := Nat.le_trans hmLeN hnM
  refine wp_group_unit fun Jfail hJfail => ?_
  have hDoFail : Jfail () mem := by
    apply hJfail mem
    fsteps_straight
    refine wp_dot_st_tmp_lo hmUnf rfl fun m1 hm1 => ?_
    fsteps_straight
    refine wp_dot_st_tmp_hi hm1 rfl fun m2 hm2 => ?_
    fsteps_straight
    exact hRetOut false ivNInfBits ivPInfBits m2 (hmBack ivNInfBits ivPInfBits m2 hm2)
      (fun h => nomatch h)
  clear hJfail
  fsteps_straight
  refine wp_jnz_split (fun hsFinB => ?_) (fun _ => by fsteps_straight; exact hDoFail)
  fsteps_straight
  refine wp_jnz_split (fun haFinB => ?_) (fun _ => by fsteps_straight; exact hDoFail)
  have hsF : f64IsFinite s = true := f64IsFinite_of_expMask_bne hsFinB
  have haF : f64IsFinite absS = true := f64IsFinite_of_expMask_bne haFinB
  refine wp_group_unit fun Jrump hJrump => ?_
  have hDoRump : Jrump () mem := by
    apply hJrump mem
    have hm1bv : (mBV + 1#64).toNat = c1 - c0 + 1 :=
      hmBV ▸ bv64_add1_toNat mBV
        (hmBV.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hmLeDim 1) (by decide))
    fsteps_straight
    refine head_wp_call (vs := (_, uOverDenHi, ())) rfl
      (hMulHi (_, uOverDenHi, ()) mem _ X fun coeffHi hcoeffHi => ?_)
    fsteps_straight
    refine head_wp_call (vs := (_, 1#64, ())) rfl
      (hMulHi (_, 1#64, ()) mem _ X fun mEtaHi hmEtaHi => ?_)
    fsteps_straight
    refine head_wp_call (vs := (coeffHi, absS, ())) rfl
      (hMulHi (coeffHi, absS, ()) mem _ X fun ca hca => ?_)
    fsteps_straight
    refine head_wp_call (vs := (ca, mEtaHi, ())) rfl
      (hAddHi (ca, mEtaHi, ()) mem _ X fun errHi herrHi => ?_)
    fsteps_straight
    refine head_wp_call (vs := (s, errHi, ())) rfl
      (hSubLo (s, errHi, ()) mem _ X fun lo hlo => ?_)
    fsteps_straight
    refine head_wp_call (vs := (s, errHi, ())) rfl
      (hAddHi (s, errHi, ()) mem _ X fun hi hhi => ?_)
    fsteps_straight
    refine wp_group_unit fun Jfail2 hJfail2 => ?_
    have hDoFail2 : Jfail2 () mem := by
      apply hJfail2 mem
      fsteps_straight
      refine wp_dot_st_tmp_lo hmUnf rfl fun m1 hm1 => ?_
      fsteps_straight
      refine wp_dot_st_tmp_hi hm1 rfl fun m2 hm2 => ?_
      fsteps_straight
      exact hRetOut false ivNInfBits ivPInfBits m2 (hmBack ivNInfBits ivPInfBits m2 hm2)
        (fun h => nomatch h)
    clear hJfail2
    fsteps_straight
    refine wp_jnz_split (fun hloFinB => ?_) (fun _ => by fsteps_straight; exact hDoFail2)
    fsteps_straight
    refine wp_jnz_split (fun hhiFinB => ?_) (fun _ => by fsteps_straight; exact hDoFail2)
    fsteps_straight
    refine wp_dot_st_tmp_lo hmUnf rfl fun m1 hm1 => ?_
    fsteps_straight
    refine wp_dot_st_tmp_hi hm1 rfl fun m2 hm2 => ?_
    fsteps_straight
    have hloF : f64IsFinite lo = true := f64IsFinite_of_expMask_bne hloFinB
    have hhiF : f64IsFinite hi = true := f64IsFinite_of_expMask_bne hhiFinB
    refine hRetOut true lo hi m2 (hmBack lo hi m2 hm2) fun _ => ⟨hloF, hhiF, fun hCtx => ?_⟩
    have hmLt53 : c1 - c0 < 2 ^ 53 := Nat.lt_of_le_of_lt hmLeDim (by decide)
    have hm1Lt53 : c1 - c0 + 1 < 2 ^ 53 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hmLeDim 1) (by decide)
    have hm1Ex := uitofp64_exact_lt_2_53 (c1 - c0 + 1) hm1Lt53
    have hmEx := uitofp64_exact_lt_2_53 (c1 - c0) hmLt53
    have hcoeffBd : f64IsFinite coeffHi = true →
        ((c1 - c0 + 1 : Nat) : Rat) * f64ValRat uOverDenHi ≤ f64ValRat coeffHi := fun hf => by
      have h1 := (hcoeffHi hf).2.2
      change f64ValRat (f64OfInt ((mBV + 1#64).toNat : Int)) *
        f64ValRat uOverDenHi ≤ f64ValRat coeffHi at h1
      rw [hm1bv, hm1Ex.2] at h1; exact h1
    have hmetaBd : f64IsFinite mEtaHi = true →
        ((c1 - c0 : Nat) : Rat) * (2 * eta64) ≤ f64ValRat mEtaHi := fun hf => by
      have h1 := (hmEtaHi hf).2.2
      change f64ValRat (f64OfInt (mBV.toNat : Int)) * f64ValRat 1#64 ≤ f64ValRat mEtaHi at h1
      rw [hmBV, hmEx.2, f64ValRat_ivEta] at h1; exact h1
    have hn51 : P.n + 1 < 2 ^ 51 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hnM 1) (by decide)
    exact cscDotAccState_enclosure hmPos hmLeN hn51 hAcc hCtx
      hsF haF hloF hhiF hcoeffBd hmetaBd hca herrHi hlo hhi
  clear hJrump
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hDoRump)
  -- Exact-zero branch (`abs_s == 0.0`)
  refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
    (fun x => x)
    (fun (ez, _, ()) mB => mB = mem ∧
      (ez = true → ∀ t : Nat, t < c1 - c0 → termFn t = 0))
    (fun x => x)
    (fun (t, ()) => (c1 - c0) - t.toNat)
    (fun (t, ()) mL => mL = mem ∧ t.toNat ≤ c1 - c0 ∧
      ∀ q : Nat, q < t.toNat → termFn q = 0)
    (fun _ (ez, _, ()) mB ⟨hmB, hEz⟩ => by
      subst hmB
      fsteps_straight
      refine wp_jnz_split (fun hEzT => ?_) (fun _ => by fsteps_straight; exact hDoRump)
      fsteps_straight
      refine wp_dot_st_tmp_lo hmUnf rfl fun m1 hm1 => ?_
      fsteps_straight
      refine wp_dot_st_tmp_hi hm1 rfl fun m2 hm2 => ?_
      fsteps_straight
      refine hRetOut true 0#64 0#64 m2 (hmBack 0#64 0#64 m2 hm2) fun _ =>
        ⟨f64IsFinite_zero, f64IsFinite_zero, fun _ => ?_⟩
      rw [hXtEq, foldl_range_zero_of_all_zero termFn (c1 - c0) (hEz hEzT), f64ValRat_zero]
      exact ⟨Rat.le_refl, Rat.le_refl⟩)
    (fun Jbrk _ (t, ()) mL hJbrk iht ⟨hmL, htLe, htInv⟩ => ?_)
    (fun _ Jlp _ hJlp => by
      fsteps_straight
      exact hJlp (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  subst hmL
  fsteps_straight
  refine wp_jnz_split (fun htUlt => ?_) (fun htNotUlt => ?_)
  · have htLt : t.toNat < c1 - c0 := hmBV ▸ of_decide_eq_true (BitVec.ult_eq_decide ▸ htUlt)
    have htRSL : t.toNat < rSlice.length := hrSL.symm ▸ htLt
    have htVSL : t.toNat < vSlice.length := hvSL.symm ▸ htLt
    have hrtN : (rSlice[t.toNat]'htRSL).toNat < P.n := hRowSliceLt t.toNat htLt
    have hrtV : (rSlice[t.toNat]'htRSL).toNat < vWs.length := hvL.symm ▸ hrtN
    have hrt64 : ((rSlice[t.toNat]'htRSL).zeroExtend 64).toNat = (rSlice[t.toNat]'htRSL).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (rSlice[t.toNat]'htRSL).isLt
        (by decide))]
    fsteps_straight
    refine wp_dot_ld_ridx t hmUnf rfl htRSL ?_
    fsteps_straight
    refine wp_group_unit fun Jnext hJnext => ?_
    have hDoNext : termFn t.toNat = 0 → Jnext () mL := fun htz => by
      apply hJnext mL
      fsteps_straight
      have ht1 : (t + 1#64).toNat = t.toNat + 1 := bv64_add1_lt_dim htLt hmLeDim
      refine iht (t + 1#64, ()) mL (by dsimp only; rw [ht1]; exact nat_sub_succ_lt htLt)
        ⟨rfl, ht1.symm ▸ htLt, fun q hq => ?_⟩
      rw [ht1] at hq
      by_cases hqt : q = t.toNat
      · subst hqt; exact htz
      · exact htInv q (nat_lt_of_lt_succ_ne hq hqt)
    clear hJnext
    fsteps_straight
    refine wp_dot_ld_vals t hmUnf rfl htVSL ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hvalZero => ?_)
    · fsteps_straight
      refine wp_dot_ld_v ((rSlice[t.toNat]'htRSL).zeroExtend 64) hmUnf rfl (hrt64.symm ▸ hrtV) ?_
      fsteps_straight
      refine wp_jnz_split (fun _ => by
          fsteps_straight
          exact hJbrk (false, t, ()) mL ⟨rfl, fun h => nomatch h⟩)
        fun hvZero => by
        fsteps_straight
        apply hDoNext
        have htNNZ : c0 + t.toNat < M.nnz := nat_add_lt_of_lt_sub hc01 hc1N htLt
        let tf : Fin M.nnz := ⟨c0 + t.toNat, htNNZ⟩
        have hrGet : (rSlice[t.toNat]'htRSL).toNat = M.rowIdx tf := by
          rw [getElem_eq_getD rSlice 0#32 htRSL rfl, hrSliceDef,
            getD_eq_getElem _ _ _ (hrSliceDef ▸ htRSL)]
          simp only [List.getElem_take, List.getElem_drop]
          rw [getElem_eq_getD pb.rowIdxWs 0#32 (hVal.hrowL.symm ▸ htNNZ) rfl]
          exact (hVal.hRowValEq tf).1
        have hcf : fcmpLeaf .ne .d (vWs.getD (M.rowIdx tf) 0#64) 0#64 = false := by
          have h1 : vWs[((rSlice[t.toNat]'htRSL).zeroExtend 64).toNat]'(hrt64.symm ▸ hrtV) =
              vWs.getD (M.rowIdx tf) 0#64 :=
            getElem_eq_getD vWs 0#64 (hrt64.symm ▸ hrtV) (hrt64.trans hrGet)
          exact h1 ▸ hvZero
        rw [hTermDef t.toNat]; simp only [htNNZ, ↓reduceDIte]
        rw [f64ValRat_eq_zero_of_fcmp_ne_false hcf, Rat.mul_zero]
    · fsteps_straight
      apply hDoNext
      have htNNZ : c0 + t.toNat < M.nnz := nat_add_lt_of_lt_sub hc01 hc1N htLt
      let tf : Fin M.nnz := ⟨c0 + t.toNat, htNNZ⟩
      have hvGet : vSlice[t.toNat]'htVSL = M.valsBits tf := by
        rw [getElem_eq_getD vSlice 0#64 htVSL rfl, hvSliceDef,
          getD_eq_getElem _ _ _ (hvSliceDef ▸ htVSL)]
        simp only [List.getElem_take, List.getElem_drop]
        rw [getElem_eq_getD pb.valsWs 0#64 (hVal.hvalL.symm ▸ htNNZ) rfl]
        exact (hVal.hRowValEq tf).2
      have hcf : fcmpLeaf .ne .d (M.valsBits tf) 0#64 = false := hvGet ▸ hvalZero
      rw [hTermDef t.toNat]; simp only [htNNZ, ↓reduceDIte]
      rw [f64ValRat_eq_zero_of_fcmp_ne_false hcf, Rat.zero_mul]
  · fsteps_straight
    have htEq : t.toNat = c1 - c0 :=
      Nat.le_antisymm htLe
        (Nat.not_lt.mp (hmBV ▸ of_decide_eq_false (BitVec.ult_eq_decide ▸ htNotUlt)))
    exact hJbrk (true, t, ()) mL ⟨rfl, fun _ q hq => htInv q (htEq.symm ▸ hq)⟩

/-! ## 2. Top-Level WP: `bwen_csc_dot_col_wp` -/

/-- `bwen_csc_dot_col` satisfies `bwenCscDotColSpec` with zero `sorry`. -/
public theorem bwen_csc_dot_col_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenCscDotColSpec xs m Q X →
      Func.wp Γ bwen_csc_dot_col_body xs m Q X := by
  rintro ⟨probPtr, j, vPtr, uOverDenHi, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, M, P, vWs, out0, R, hm, hVal, hvL, hj, hQ⟩
  unfold Func.wp
  change wp Γ Q X (dotColHeadSlice probPtr j vPtr outPtr
    (fun mBV rOff vOff s absS =>
      dotColPostLoopSub vPtr uOverDenHi outPtr mBV rOff vOff s absS)) mem
  unfold dotColHeadSlice
  have hMn := hVal.hMn; have hMp := hVal.hMp; have hMv := hVal.hMval
  have hcolL := hVal.hcolL; have hrowL := hVal.hrowL; have hvalL := hVal.hvalL
  have hnM := P.hn.2; have hpM := P.hp.2
  let jP : Fin P.p := ⟨j.toNat, hj⟩
  let jM : Fin M.p := ⟨j.toNat, hMp.symm ▸ hj⟩
  let vVec : RVec P.n := fun i => f64ValRat (vWs.getD i.val 0#64)
  let c0 := M.colPtr jM.castSucc
  let c1 := M.colPtr jM.succ
  have hc01 : c0 ≤ c1 := hMv.ptrMono jM
  have hc1N : c1 ≤ M.nnz := csc_colPtr_le_nnz hMv jM.succ
  have hnnzLt50 : M.nnz < 2 ^ 50 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hVal.hnnzLe (Nat.mul_le_mul hnM hpM)) (by decide)
  have hmLeN : c1 - c0 ≤ P.n := by
    by_cases hne : c0 < c1
    · have hmono : ∀ t : Nat, (ht : t < c1 - c0) → t ≤ M.rowIdx ⟨c0 + t,
          nat_add_lt_of_lt_sub hc01 hc1N ht⟩ := by
        intro t
        induction t with
        | zero => intro _; exact Nat.zero_le _
        | succ t ih =>
          intro ht
          have htPrev : t < c1 - c0 := Nat.lt_trans (Nat.lt_succ_self t) ht
          have hprev := ih htPrev
          have hst := hMv.rowStrict jM
            ⟨c0 + t, nat_add_lt_of_lt_sub hc01 hc1N htPrev⟩
            ⟨c0 + (t + 1), nat_add_lt_of_lt_sub hc01 hc1N ht⟩
            (Nat.le_add_right c0 t)
            (Nat.add_lt_add_left (Nat.lt_succ_self t) c0)
            (show c0 + (t + 1) < c1 from Nat.add_sub_of_le hc01 ▸ Nat.add_lt_add_left ht c0)
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hprev hst)
      have hpos : 0 < c1 - c0 := Nat.sub_pos_of_lt hne
      have hsub1 : c1 - c0 - 1 < c1 - c0 := Nat.sub_lt hpos (by decide)
      have hlast := hmono (c1 - c0 - 1) hsub1
      have hlt := hMv.rowLt ⟨c0 + (c1 - c0 - 1), nat_add_lt_of_lt_sub hc01 hc1N hsub1⟩
      have hltP : c1 - c0 - 1 < P.n := hMn ▸ Nat.lt_of_le_of_lt hlast hlt
      exact Nat.sub_add_cancel hpos ▸ Nat.succ_le_of_lt hltP
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hne)]; exact Nat.zero_le _
  have hmLeDim : c1 - c0 ≤ bwenMaxDim := Nat.le_trans hmLeN hnM
  have hRetOut : ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
      (CscProbMem probPtr ps pb ⋆ array64 vPtr vWs ⋆
        BwenCertOutMem outPtr { out0 with tmp_lo := lo', tmp_hi := hi' } ⋆ R) m' →
      (ok = true →
        f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
        (CscDotDenomCtx P.n uOverDenHi →
          f64ValRat lo' ≤ P.xtVec vVec jP ∧ P.xtVec vVec jP ≤ f64ValRat hi')) →
      Q (ok, ()) m' :=
    fun ok lo' hi' m' hm' hok =>
      hQ ok { out0 with tmp_lo := lo', tmp_hi := hi' } m'
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm'⟩ hok
  have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt_dim hj hpM
  have hjCol : j.toNat < pb.colPtrWs.length :=
    hcolL.symm ▸ Nat.lt_succ_of_lt hj
  have hj1Col : j.toNat + 1 < pb.colPtrWs.length :=
    hcolL.symm ▸ Nat.add_lt_add_right hj 1
  have hc0Eq : (pb.colPtrWs[j.toNat]'hjCol).toNat = c0 := by
    rw [getElem_eq_getD pb.colPtrWs 0#64 hjCol rfl]; exact hVal.hColEq jM.castSucc
  have hc1Eq : (pb.colPtrWs[j.toNat + 1]'hj1Col).toNat = c1 := by
    rw [getElem_eq_getD pb.colPtrWs 0#64 hj1Col rfl]; exact hVal.hColEq jM.succ
  have hmSub : (pb.colPtrWs[j.toNat + 1]'hj1Col - pb.colPtrWs[j.toNat]'hjCol).toNat = c1 - c0 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hc0Eq.symm ▸ hc1Eq.symm ▸ hc01)), hc1Eq, hc0Eq]
  let rSlice : List (BitVec 32) := (pb.rowIdxWs.drop c0).take (c1 - c0)
  let vSlice : List (BitVec 64) := (pb.valsWs.drop c0).take (c1 - c0)
  have hrSL : rSlice.length = c1 - c0 := take_drop_len hrowL hc1N
  have hvSL : vSlice.length = c1 - c0 := take_drop_len hvalL hc1N
  let c0W : BitVec 64 := pb.colPtrWs[j.toNat]'hjCol
  let c1W : BitVec 64 := pb.colPtrWs[j.toNat + 1]'hj1Col
  let rOff : BitVec 64 := ps.pRowIdx + c0W * 4#64
  let vOff : BitVec 64 := ps.pVals + c0W * 8#64
  have hc0Lt50 : c0 < 2 ^ 50 := Nat.lt_of_le_of_lt (Nat.le_trans hc01 hc1N) hnnzLt50
  have hrOffEq : ps.pRowIdx + BitVec.ofNat 64 (4 * c0) = rOff := by
    dsimp only [rOff]; rw [bv64_addr_idx4, hc0Eq]
  have hvOffEq : ps.pVals + BitVec.ofNat 64 (8 * c0) = vOff := by
    dsimp only [vOff]; rw [bv64_addr_idx8, hc0Eq]
  let Rrest : Mem 64 → Prop :=
    array (t := i32) ps.pRowIdx (pb.rowIdxWs.take c0) ⋆
      array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * c1)) (pb.rowIdxWs.drop c1)
  let Vrest : Mem 64 → Prop :=
    array64 ps.pVals (pb.valsWs.take c0) ⋆
      array64 (ps.pVals + BitVec.ofNat 64 (8 * c1)) (pb.valsWs.drop c1)
  let Tail : Mem 64 → Prop :=
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws)
  let Rsh : Mem 64 → Prop := Rrest ⋆ Vrest ⋆ Tail ⋆ R
  have hmUnf : DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs out0 Rsh mem := by
    unfold DotMem; dsimp only [Rsh, Rrest, Vrest, Tail, rSlice, vSlice]
    unfold CscProbMem BwenCscProbMem BwenCertOutMem at hm
    rw [csc_rowIdx_slice_split hVal hc01 hc1N, csc_vals_slice_split hVal hc01 hc1N,
      hrOffEq, hvOffEq] at hm
    exact sep_dot_pack ▸ hm
  have hmBack : ∀ lo' hi' m',
      DotMem probPtr rOff vOff vPtr outPtr ps pb rSlice vSlice vWs
        { out0 with tmp_lo := lo', tmp_hi := hi' } Rsh m' →
      (CscProbMem probPtr ps pb ⋆ array64 vPtr vWs ⋆
        BwenCertOutMem outPtr { out0 with tmp_lo := lo', tmp_hi := hi' } ⋆ R) m' := by
    intro lo' hi' m' hm'
    unfold DotMem at hm'; dsimp only [Rsh, Rrest, Vrest, Tail, rSlice, vSlice] at hm'
    unfold CscProbMem BwenCscProbMem BwenCertOutMem
    rw [csc_rowIdx_slice_split hVal hc01 hc1N, csc_vals_slice_split hVal hc01 hc1N,
      hrOffEq, hvOffEq]
    exact sep_dot_pack.symm ▸ hm'
  clear hm
  let termFn : Nat → Rat := fun t =>
    if h : c0 + t < M.nnz then
      let k : Fin M.nnz := ⟨c0 + t, h⟩
      f64ValRat (M.valsBits k) * vVec ⟨M.rowIdx k, hMn ▸ hMv.rowLt k⟩
    else 0
  have hXtEq : P.xtVec vVec jP = (List.range (c1 - c0)).foldl (fun acc t => acc + termFn t) 0 := by
    rw [xtVec_eq_cscColDotSlice hVal jP vVec, cscColDotSlice_eq_foldl]
  have hRowSliceLt : ∀ (idx : Nat) (hidx : idx < c1 - c0),
      (rSlice[idx]'(hrSL.symm ▸ hidx)).toNat < P.n := by
    intro idx hidx
    have hidxNNZ : c0 + idx < M.nnz := nat_add_lt_of_lt_sub hc01 hc1N hidx
    simp only [rSlice, List.getElem_take, List.getElem_drop]
    rw [getElem_eq_getD pb.rowIdxWs 0#32 (hrowL.symm ▸ hidxNNZ) rfl,
      (hVal.hRowValEq ⟨c0 + idx, hidxNNZ⟩).1]
    exact hMn ▸ hMv.rowLt ⟨c0 + idx, hidxNNZ⟩
  fsteps_straight
  refine wp_dot_ld_prob 4 ps.pColPtr hmUnf rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_dot_ld_colPtr j.toNat hmUnf (bv64_addr_idx8 ps.pColPtr j) hjCol ?_
  fsteps_straight
  refine wp_dot_ld_prob 4 ps.pColPtr hmUnf rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_dot_ld_colPtr (j.toNat + 1) hmUnf
    ((bv64_addr_idx8 ps.pColPtr (j + 1#64)).trans (by rw [hj1])) hj1Col ?_
  fsteps_straight
  refine wp_jnz_split (fun hmZeroB => ?_) (fun hmNzB => ?_)
  · -- `m == 0ULL`
    fsteps_straight
    refine wp_dot_st_tmp_lo hmUnf rfl fun m1 hm1 => ?_
    fsteps_straight
    refine wp_dot_st_tmp_hi hm1 rfl fun m2 hm2 => ?_
    fsteps_straight
    have hm0 : c1 - c0 = 0 := by
      have h0 : c1W - c0W = 0#64 := beq_iff_eq.mp hmZeroB
      exact hmSub.symm.trans (congrArg BitVec.toNat h0)
    refine hRetOut true 0#64 0#64 m2 (hmBack 0#64 0#64 m2 hm2) fun _ =>
      ⟨f64IsFinite_zero, f64IsFinite_zero, fun _ => ?_⟩
    rw [hXtEq, hm0, f64ValRat_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  · -- `m > 0`
    have hmPos : 1 ≤ c1 - c0 :=
      Nat.pos_of_ne_zero fun h =>
        beq_eq_false_iff_ne.mp hmNzB (BitVec.eq_of_toNat_eq (hmSub.trans h))
    fsteps_straight
    refine wp_dot_ld_prob 5 ps.pRowIdx hmUnf rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_dot_ld_prob 6 ps.pVals hmUnf rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_loop_inv_same (ts := [f64, f64, i64])
      (fun (s, absS, k, ()) => k.toNat ≤ c1 - c0 ∧
        CscDotAccState s absS k.toNat
          ((List.range k.toNat).foldl (fun acc t => acc + termFn t) 0))
      (fun (_, _, k, ()) => (c1 - c0) - k.toNat)
      (fun J1 hJ1 => by
        fsteps_straight
        exact hJ1 (0#64, 0#64, 0#64, ()) ⟨Nat.zero_le _, cscDotAccState_init⟩)
      (fun J1 (s, absS, k, ()) ⟨hkLe, hAcc⟩ ih1 => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hkUlt => ?_) (fun hkNotUlt => ?_)
    · have hkLt : k.toNat < c1 - c0 := hmSub ▸ of_decide_eq_true (BitVec.ult_eq_decide ▸ hkUlt)
      have hkRSL : k.toNat < rSlice.length := hrSL.symm ▸ hkLt
      have hkVSL : k.toNat < vSlice.length := hvSL.symm ▸ hkLt
      have hrkN : (rSlice[k.toNat]'hkRSL).toNat < P.n := hRowSliceLt k.toNat hkLt
      have hrkV : (rSlice[k.toNat]'hkRSL).toNat < vWs.length := hvL.symm ▸ hrkN
      have hrk64 : ((rSlice[k.toNat]'hkRSL).zeroExtend 64).toNat =
          (rSlice[k.toNat]'hkRSL).toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (rSlice[k.toNat]'hkRSL).isLt
          (by decide))]
      fsteps_straight
      refine wp_dot_ld_ridx k hmUnf rfl hkRSL ?_
      fsteps_straight
      refine wp_dot_ld_vals k hmUnf rfl hkVSL ?_
      fsteps_straight
      refine wp_dot_ld_v ((rSlice[k.toNat]'hkRSL).zeroExtend 64) hmUnf rfl (hrk64.symm ▸ hrkV) ?_
      fsteps_straight
      rename_i pk hpk sNew hsNew haNew
      have hk1 : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_lt_dim hkLt hmLeDim
      refine ih1 (sNew, r, k + 1#64, ()) (by dsimp only; rw [hk1]; exact nat_sub_succ_lt hkLt) ?_
      have hkNNZ : c0 + k.toNat < M.nnz := nat_add_lt_of_lt_sub hc01 hc1N hkLt
      let kf : Fin M.nnz := ⟨c0 + k.toNat, hkNNZ⟩
      have hrGet : (rSlice[k.toNat]'hkRSL).toNat = M.rowIdx kf := by
        simp only [rSlice, List.getElem_take, List.getElem_drop]
        rw [getElem_eq_getD pb.rowIdxWs 0#32 (hrowL.symm ▸ hkNNZ) rfl]
        exact (hVal.hRowValEq kf).1
      have hvGet : vSlice[k.toNat]'hkVSL = M.valsBits kf := by
        simp only [vSlice, List.getElem_take, List.getElem_drop]
        rw [getElem_eq_getD pb.valsWs 0#64 (hvalL.symm ▸ hkNNZ) rfl]
        exact (hVal.hRowValEq kf).2
      have hvElem : vWs[((rSlice[k.toNat]'hkRSL).zeroExtend 64).toNat]'(hrk64.symm ▸ hrkV) =
          vWs.getD (M.rowIdx kf) 0#64 :=
        getElem_eq_getD vWs 0#64 (hrk64.symm ▸ hrkV) (hrk64.trans hrGet)
      rw [hvGet, hvElem] at hpk
      have hstep := cscDotAccState_step hAcc hpk hsNew haNew
      refine ⟨hk1.symm ▸ hkLt, ?_⟩
      rw [hk1, foldl_range_step]
      have htf : termFn k.toNat =
          f64ValRat (M.valsBits kf) * f64ValRat (vWs.getD (M.rowIdx kf) 0#64) := by
        dsimp only [termFn, vVec]; simp only [hkNNZ, ↓reduceDIte]; rfl
      rw [htf]; exact hstep
    · -- Exit Loop 1 (`k = m`)
      have hkEq : k.toNat = c1 - c0 :=
        Nat.le_antisymm hkLe
          (Nat.not_lt.mp (hmSub ▸ of_decide_eq_false (BitVec.ult_eq_decide ▸ hkNotUlt)))
      rw [hkEq, ← hXtEq] at hAcc
      exact dot_col_post_loop_wp hAddHi hSubLo hMulHi hVal hvL hj hc01 hc1N
        hmPos hmLeN hmSub rfl rfl hrSL hvSL hRowSliceLt (fun _ => rfl) hXtEq hAcc
        hmUnf hmBack hRetOut

#assert_std3 bwen_csc_dot_col_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Csc.DotCol
