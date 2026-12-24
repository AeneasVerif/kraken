/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.Solver.SolveEntryPost`: Post-Parse WP Proofs for `SolveEntry` (`<= std3`)

Verifies `epilogue_wp`, `pin_fallback_wp`, `post_solve_wp`, `post_init_wp`, and `post_parse_wp`
for `bwen_vsolv_solve_and_check_bytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common

public section
c0_subexpr! postParseSub from bwen_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0,
   to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
   to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_call "bwen_vsolv_parse_prob_arena", callSkip 1, to_jnz 1, jnzT]

c0_subexpr! postInitSub from postParseSub at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_call "bwen_vsolv_init_state_arena", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! postParseInitSub from postParseSub at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

c0_subexpr! postSolveSub from postInitSub at
  [to_group 1, body 0, to_call "bwen_vsolv_solve_core", callSkip 1]

c0_subexpr! epilogueSub from postSolveSub at
  [to_group 1, body 0]

c0_subexpr! pinFallbackSub from postSolveSub at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_call "bwen_cert_screen", callSkip 1, to_group 1, entry,
   to_call "bwen_vsolv_apply_screen_pins", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry, to_call "bwen_check_cert_validated", callSkip 1, to_jnz 1, jnzF]

end

/-! ## 0. Zero-Bloat Local Arithmetic, Separation, & Direct WP Helpers -/

private c0_subexpr_slice! postParseHeadSlice from postParseSub at []
  cut [kInit at [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! postParseInitSlice from postParseInitSub at []
  cut [kPostInit at [to_call "bwen_vsolv_init_state_arena", callSkip 1, to_jnz 1, jnzT]]

private c0_subexpr_slice! postInitSlice from postInitSub at []
  cut [kPostSolve at [to_group 1, body 0, to_call "bwen_vsolv_solve_core", callSkip 1]]

private c0_subexpr_slice! postSolveSlice from postSolveSub at []
  cut [kEp at [to_group 1, body 0],
       kPinFb at [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
         to_group 1, body 0, to_jnz 1, jnzT,
         to_group 1, body 0, to_jnz 1, jnzF,
         to_call "bwen_cert_screen", callSkip 1, to_group 1, entry,
         to_call "bwen_vsolv_apply_screen_pins", callSkip 1, to_jnz 1, jnzT,
         to_group 1, entry, to_call "bwen_check_cert_validated", callSkip 1, to_jnz 1, jnzF]]

local macro "TailMem" w:term:max a:term:max ab:term:max r:term:max rp:term:max rt:term:max :
    term =>
  `($rp ⋆ array64 $w zeroOutHdr ⋆ $rt ⋆ bytes $a $ab ⋆ $r)

local macro "CfgSt" w:term:max a:term:max pw:term:max cw:term:max sw:term:max ab:term:max
    ps:term:max pb:term:max cfg:term:max st:term:max sb:term:max r:term:max rp:term:max
    rt:term:max m:term:max : term =>
  `((ProbMem $pw $ps $pb ⋆ BwenVsolvCfgMem $cw $cfg ⋆ VsolvStateMem $sw $st $sb ⋆
    ($rp ⋆ array64 $w zeroOutHdr ⋆ $rt ⋆ bytes $a $ab ⋆ $r)) $m)

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_add1_lt_dim {j : BitVec 64} {n : Nat}
    (hj : j.toNat < n) (hn : n ≤ bwenMaxDim) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hn) (by decide))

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

private theorem mul8_le_iff {k n : Nat} (h : 8 * k ≤ 8 * n) : k ≤ n :=
  Nat.le_of_mul_le_mul_left h (by decide)

private theorem mul8_lt_iff {k n : Nat} (h : 8 * k < 8 * n) : k < n :=
  Nat.lt_of_mul_lt_mul_left h

private theorem nat_add24_mul8_toNat {p : BitVec 64} (hpM : p.toNat ≤ bwenMaxDim) :
    (24#64 + p * 8#64).toNat = 24 + p.toNat * 8 := by
  have hp8 : p.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hpM) (by decide)
  have h24 : 24 + p.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpM) 24) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hp8, Nat.mod_eq_of_lt h24]

private theorem nat_add24_p_n_mul8_toNat {p n : BitVec 64}
    (hpM : p.toNat ≤ bwenMaxDim) (hnM : n.toNat ≤ bwenMaxDim) :
    (24#64 + p * 8#64 + n * 8#64).toNat = 24 + p.toNat * 8 + n.toNat * 8 := by
  have h1 := nat_add24_mul8_toNat hpM
  have hn8 : n.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hnM) (by decide)
  have hsum : 24 + p.toNat * 8 + n.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpM) 24)
        (Nat.mul_le_mul_right 8 hnM)) (by decide)
  rw [BitVec.toNat_add, h1, BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt hn8, Nat.mod_eq_of_lt hsum]

private theorem aux_len_ge_3p {alen : BitVec 64} {aws : List (BitVec 64)} {p : Nat}
    (hAlen : alen.toNat = 8 * aws.length) (hge : 24 + p * 8 ≤ alen.toNat) :
    3 + p ≤ aws.length := by
  have h1 : 8 * (3 + p) ≤ 8 * aws.length := by
    rw [Nat.mul_add, Nat.mul_comm 8 p, ← hAlen]; exact hge
  exact mul8_le_iff h1

private theorem aux_len_ge_3pn {alen : BitVec 64} {aws : List (BitVec 64)} {p n : Nat}
    (hAlen : alen.toNat = 8 * aws.length) (hge : 24 + p * 8 + n * 8 ≤ alen.toNat) :
    3 + p + n ≤ aws.length := by
  have h1 : 8 * (3 + p + n) ≤ 8 * aws.length := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm 8 p, Nat.mul_comm 8 n, ← hAlen]; exact hge
  exact mul8_le_iff h1

private theorem aux_len_lt_3p {alen : BitVec 64} {aws : List (BitVec 64)} {p : Nat}
    (hAlen : alen.toNat = 8 * aws.length) (hlt : alen.toNat < 24 + p * 8) :
    aws.length < 3 + p := by
  have h1 : 8 * aws.length < 8 * (3 + p) := by
    rw [Nat.mul_add, Nat.mul_comm 8 p, ← hAlen]; exact hlt
  exact mul8_lt_iff h1

private theorem take_drop_len {α : Type} {xs : List α} {k m : Nat}
    (hfit : k + m ≤ xs.length) : ((xs.drop k).take m).length = m := by
  rw [List.length_take, List.length_drop]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm k m ▸ hfit))

private theorem aux_split_3p (auxPtr : BitVec 64) (aws : List (BitVec 64)) (p : Nat)
    (hfit : 3 + p ≤ aws.length) :
    array64 auxPtr aws =
      (array64 (auxPtr + 24#64) ((aws.drop 3).take p) ⋆
        (array64 auxPtr (aws.take 3) ⋆
          array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + p))) (aws.drop (3 + p)))) := by
  have h3 : 3 ≤ aws.length := Nat.le_trans (Nat.le_add_right 3 p) hfit
  have hdp : p ≤ (aws.drop 3).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm 3 p ▸ hfit)
  rw [array64_split_at auxPtr aws 3 h3,
    array64_split_at (auxPtr + BitVec.ofNat 64 (8 * 3)) (aws.drop 3) p hdp,
    List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl,
    ← sep_assoc, sep_comm (array64 auxPtr _), sep_assoc]

private theorem aux_split_3pn (auxPtr : BitVec 64) (aws : List (BitVec 64)) (p n : Nat)
    (hfit : 3 + p + n ≤ aws.length) :
    array64 auxPtr aws =
      (array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + p))) ((aws.drop (3 + p)).take n) ⋆
        (array64 auxPtr (aws.take (3 + p)) ⋆
          array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + p + n))) (aws.drop (3 + p + n)))) := by
  have h3p : 3 + p ≤ aws.length := Nat.le_trans (Nat.le_add_right (3 + p) n) hfit
  have hdn : n ≤ (aws.drop (3 + p)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm (3 + p) n ▸ hfit)
  rw [array64_split_at auxPtr aws (3 + p) h3p,
    array64_split_at (auxPtr + BitVec.ofNat 64 (8 * (3 + p))) (aws.drop (3 + p)) n hdn,
    List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add,
    ← sep_assoc, sep_comm (array64 auxPtr _), sep_assoc]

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

/-! ### Generic Direct Array & Struct-Field WP Load/Store Helpers -/

private theorem wp_ld_st_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {st : BwenVsolvStateStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base (stWords st) ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hv : (stWords st)[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 rfl hi) hm, hk⟩

private theorem wp_ld_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {st : BwenVsolvStateStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base (stWords st) ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hv : (stWords st)[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_f64_array64 (list_lt 21 rfl hi) hm, hk⟩

private theorem wp_ld_arr_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length) (hv : xs[i]'hi = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_arr_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length) (hv : xs[i]'hi = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_f64_array64 hi hm, hk⟩

private theorem wp_ld_arr_f64_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m)
    (ha : a.val = base + idx * 8#64) (hi : idx.toNat < xs.length)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨_, (ha.trans (bv64_addr_idx8 base idx)) ▸ loadVal_f64_array64 hi hm, hk⟩

private theorem wp_st_arr_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : Nat) {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  have hs := store_i64_array64 v.val hi hm
  exact ⟨ha ▸ hs.1, hk _ (ha ▸ hs.2)⟩

private theorem wp_st_arr_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : Nat) {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  have hs := store_f64_array64 v.val hi hm
  exact ⟨ha ▸ hs.1, hk _ (ha ▸ hs.2)⟩

private theorem wp_st_arr_f64_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    (idx : BitVec 64) {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m)
    (ha : a.val = base + idx * 8#64) (hi : idx.toNat < xs.length)
    (hk : ∀ m', (array64 base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  have hs := store_f64_array64 v.val hi hm
  have haddr := ha.trans (bv64_addr_idx8 base idx)
  exact ⟨haddr ▸ hs.1, hk _ (haddr ▸ hs.2)⟩

private theorem wp_st_arr8_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 8)} {R : Mem 64 → Prop}
    (idx : BitVec 64) {v : Arg Val i8} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array (t := i8) base xs ⋆ R) m)
    (ha : a.val = base + idx) (hi : idx.toNat < xs.length)
    (hk : ∀ m', (array (t := i8) base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m := by
  have hs := store_array (t := i8) v.val (by decide) hi hm
  have haddr := ha.trans (bv64_addr_idx1 base idx)
  exact ⟨haddr ▸ hs.1, hk _ (haddr ▸ hs.2)⟩

/-! ### `BwenVsolvCfgMem` Field Load/Store Helpers -/

private theorem wp_cfg_ld_tol {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cPtr : BitVec 64} {cfg : BwenVsolvCfgStruct} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (BwenVsolvCfgMem cPtr cfg ⋆ R) m) (ha : a.val = cPtr)
    (hk : wp Γ Q X (k cfg.tol) m) : wp Γ Q X (.load f64 a k) m := by
  rw [bwenVsolvCfgMem_eq_cells] at hm; simp only [sep_assoc] at hm
  exact ⟨cfg.tol, ha ▸ loadVal_cell (t := f64) (by decide) hm, hk⟩

private theorem wp_cfg_ld_enableScreen {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cPtr : BitVec 64} {cfg : BwenVsolvCfgStruct} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (BwenVsolvCfgMem cPtr cfg ⋆ R) m) (ha : a.val = cPtr + 16#64)
    (hk : wp Γ Q X (k cfg.enableScreen) m) : wp Γ Q X (.load i32 a k) m := by
  rw [bwenVsolvCfgMem_eq_cells] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (cell64 (cPtr + 8#64) _), sep_lc (cell64 cPtr _)] at hm
  exact ⟨cfg.enableScreen, ha ▸ loadVal_cell (t := i32) (by decide) hm, hk⟩

private theorem wp_cfg_ld_warmStart {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cPtr : BitVec 64} {cfg : BwenVsolvCfgStruct} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (BwenVsolvCfgMem cPtr cfg ⋆ R) m) (ha : a.val = cPtr + 24#64)
    (hk : wp Γ Q X (k cfg.warmStart) m) : wp Γ Q X (.load i32 a k) m := by
  rw [bwenVsolvCfgMem_eq_cells] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (cell (t := i32) (cPtr + 20#64) _), sep_lc (cell (t := i32) (cPtr + 16#64) _),
    sep_lc (cell64 (cPtr + 8#64) _), sep_lc (cell64 cPtr _)] at hm
  exact ⟨cfg.warmStart, ha ▸ loadVal_cell (t := i32) (by decide) hm, hk⟩

private theorem wp_cfg_st_tol {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cPtr : BitVec 64} {cfg : BwenVsolvCfgStruct} {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (BwenVsolvCfgMem cPtr cfg ⋆ R) m) (ha : a.val = cPtr)
    (hk : ∀ m', (BwenVsolvCfgMem cPtr { cfg with tol := v.val } ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  rw [bwenVsolvCfgMem_eq_cells] at hm; simp only [sep_assoc] at hm
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v.val (by decide) hm
  exact ⟨ha ▸ h1, hk _ (by rw [bwenVsolvCfgMem_eq_cells]; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_cfg_st_maxIters {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cPtr : BitVec 64} {cfg : BwenVsolvCfgStruct} {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (BwenVsolvCfgMem cPtr cfg ⋆ R) m) (ha : a.val = cPtr + 8#64)
    (hk : ∀ m', (BwenVsolvCfgMem cPtr { cfg with maxIters := v.val } ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  rw [bwenVsolvCfgMem_eq_cells] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (cell64 cPtr _)] at hm
  obtain ⟨h1, h2⟩ := store_cell (t := i64) v.val (by decide) hm
  rw [sep_lc (cell (t := i64) (cPtr + 8#64) _)] at h2
  exact ⟨ha ▸ h1, hk _ (by rw [bwenVsolvCfgMem_eq_cells]; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_cfg_st_enableScreen {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cPtr : BitVec 64} {cfg : BwenVsolvCfgStruct} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (BwenVsolvCfgMem cPtr cfg ⋆ R) m) (ha : a.val = cPtr + 16#64)
    (hk : ∀ m', (BwenVsolvCfgMem cPtr { cfg with enableScreen := v.val } ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i32) v a cont) m := by
  rw [bwenVsolvCfgMem_eq_cells] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (cell64 (cPtr + 8#64) _), sep_lc (cell64 cPtr _)] at hm
  obtain ⟨h1, h2⟩ := store_cell (t := i32) v.val (by decide) hm
  rw [sep_lc (cell (t := i32) (cPtr + 16#64) _), sep_lc (cell (t := i32) (cPtr + 16#64) _)] at h2
  exact ⟨ha ▸ h1, hk _ (by rw [bwenVsolvCfgMem_eq_cells]; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_cfg_st_checkFreq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cPtr : BitVec 64} {cfg : BwenVsolvCfgStruct} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (BwenVsolvCfgMem cPtr cfg ⋆ R) m) (ha : a.val = cPtr + 20#64)
    (hk : ∀ m', (BwenVsolvCfgMem cPtr { cfg with checkFreq := v.val } ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i32) v a cont) m := by
  rw [bwenVsolvCfgMem_eq_cells] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (cell (t := i32) (cPtr + 16#64) _), sep_lc (cell64 (cPtr + 8#64) _),
    sep_lc (cell64 cPtr _)] at hm
  obtain ⟨h1, h2⟩ := store_cell (t := i32) v.val (by decide) hm
  rw [sep_lc (cell (t := i32) (cPtr + 20#64) _), sep_lc (cell (t := i32) (cPtr + 20#64) _),
    sep_lc (cell (t := i32) (cPtr + 20#64) _)] at h2
  exact ⟨ha ▸ h1, hk _ (by rw [bwenVsolvCfgMem_eq_cells]; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_cfg_st_warmStart {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cPtr : BitVec 64} {cfg : BwenVsolvCfgStruct} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (BwenVsolvCfgMem cPtr cfg ⋆ R) m) (ha : a.val = cPtr + 24#64)
    (hk : ∀ m', (BwenVsolvCfgMem cPtr { cfg with warmStart := v.val } ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i32) v a cont) m := by
  rw [bwenVsolvCfgMem_eq_cells] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (cell (t := i32) (cPtr + 20#64) _), sep_lc (cell (t := i32) (cPtr + 16#64) _),
    sep_lc (cell64 (cPtr + 8#64) _), sep_lc (cell64 cPtr _)] at hm
  obtain ⟨h1, h2⟩ := store_cell (t := i32) v.val (by decide) hm
  rw [sep_lc (cell (t := i32) (cPtr + 24#64) _), sep_lc (cell (t := i32) (cPtr + 24#64) _),
    sep_lc (cell (t := i32) (cPtr + 24#64) _), sep_lc (cell (t := i32) (cPtr + 24#64) _)] at h2
  exact ⟨ha ▸ h1, hk _ (by rw [bwenVsolvCfgMem_eq_cells]; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_cfg_st_reserved {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cPtr : BitVec 64} {cfg : BwenVsolvCfgStruct} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (BwenVsolvCfgMem cPtr cfg ⋆ R) m) (ha : a.val = cPtr + 28#64)
    (hk : ∀ m', (BwenVsolvCfgMem cPtr { cfg with reserved := v.val } ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i32) v a cont) m := by
  rw [bwenVsolvCfgMem_eq_cells] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (cell (t := i32) (cPtr + 24#64) _), sep_lc (cell (t := i32) (cPtr + 20#64) _),
    sep_lc (cell (t := i32) (cPtr + 16#64) _), sep_lc (cell64 (cPtr + 8#64) _),
    sep_lc (cell64 cPtr _)] at hm
  obtain ⟨h1, h2⟩ := store_cell (t := i32) v.val (by decide) hm
  rw [sep_lc (cell (t := i32) (cPtr + 28#64) _), sep_lc (cell (t := i32) (cPtr + 28#64) _),
    sep_lc (cell (t := i32) (cPtr + 28#64) _), sep_lc (cell (t := i32) (cPtr + 28#64) _),
    sep_lc (cell (t := i32) (cPtr + 28#64) _)] at h2
  exact ⟨ha ▸ h1, hk _ (by rw [bwenVsolvCfgMem_eq_cells]; simp only [sep_assoc]; exact ha ▸ h2)⟩

/-! ### Exact O(1) Separation-Algebra Rearrangement Lemmas -/

private theorem sep_assoc3 {A B C : Mem 64 → Prop} : ((A ⋆ B) ⋆ C) = (A ⋆ (B ⋆ C)) :=
  sep_assoc A B C

private theorem sep_pull2 {A B C : Mem 64 → Prop} : ((A ⋆ B) ⋆ C) = (B ⋆ (A ⋆ C)) := by
  rw [sep_assoc, sep_lc A B C]

private theorem sep_assoc4 {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = (A ⋆ (B ⋆ C ⋆ D)) := by
  simp only [sep_assoc]

private theorem sep_cfgSt_bprev_open {P C S1 S2 S3 S4 S5 T : Mem 64 → Prop} :
    (P ⋆ C ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5) ⋆ T) = (C ⋆ (S1 ⋆ (P ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ T))) := by
  simp only [sep_assoc]
  rw [sep_lc P C]; congr 1
  rw [sep_lc P S1]

private theorem sep_ep_pack {P RP W C S RS RT A R : Mem 64 → Prop} :
    (P ⋆ RP ⋆ W ⋆ C ⋆ (S ⋆ RS) ⋆ RT ⋆ A ⋆ R) =
      (W ⋆ (S ⋆ (P ⋆ RP ⋆ C ⋆ RS ⋆ RT ⋆ A ⋆ R))) := by
  simp only [sep_assoc]
  rw [sep_lc RP W, sep_lc P W]; congr 1
  rw [sep_lc C S, sep_lc RP S, sep_lc P S]

private theorem sep_cfgSt_to_post {P C S RP W RT A R : Mem 64 → Prop} :
    (P ⋆ C ⋆ S ⋆ (RP ⋆ W ⋆ RT ⋆ A ⋆ R)) = (P ⋆ RP ⋆ W ⋆ C ⋆ S ⋆ RT ⋆ A ⋆ R) := by
  simp only [sep_assoc]; congr 1
  rw [sep_lc S RP, sep_lc C RP]; congr 1
  rw [sep_lc S W, sep_lc C W]

private theorem sep_cfgSt_split2 {P C S1 S2 S3 S4 T : Mem 64 → Prop} :
    (P ⋆ C ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4) ⋆ T) = (S1 ⋆ (S2 ⋆ (S3 ⋆ (P ⋆ C ⋆ S4 ⋆ T)))) := by
  simp only [sep_assoc]
  rw [sep_lc C S1, sep_lc P S1]; congr 1
  rw [sep_lc C S2, sep_lc P S2]; congr 1
  rw [sep_lc C S3, sep_lc P S3]

private theorem sep_cfgSt_split3 {P C S1 S2 S3 S4 S5 T : Mem 64 → Prop} :
    (P ⋆ C ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5) ⋆ T) = (S1 ⋆ (S2 ⋆ (S3 ⋆ (S4 ⋆ (P ⋆ C ⋆ S5 ⋆ T))))) := by
  simp only [sep_assoc]
  rw [sep_lc C S1, sep_lc P S1]; congr 1
  rw [sep_lc C S2, sep_lc P S2]; congr 1
  rw [sep_lc C S3, sep_lc P S3]; congr 1
  rw [sep_lc C S4, sep_lc P S4]

private theorem sep_cfgSt_refr {P C B R1 Rf T : Mem 64 → Prop} :
    (P ⋆ C ⋆ (B ⋆ R1 ⋆ Rf) ⋆ T) = (P ⋆ B ⋆ R1 ⋆ (Rf ⋆ C ⋆ T)) := by
  simp only [sep_assoc]; congr 1
  rw [sep_lc C B]; congr 1
  rw [sep_lc C R1]; congr 1
  rw [sep_lc C Rf]

private theorem sep_cfgSt_4 {P C A1 A2 A3 A4 Rf T : Mem 64 → Prop} :
    (P ⋆ C ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ Rf) ⋆ T) = (P ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ (Rf ⋆ C ⋆ T)) := by
  simp only [sep_assoc]; congr 1
  rw [sep_lc C A1]; congr 1
  rw [sep_lc C A2]; congr 1
  rw [sep_lc C A3]; congr 1
  rw [sep_lc C A4]; congr 1
  rw [sep_lc C Rf]

private theorem sep_pins_to_cfgSt {P S C T : Mem 64 → Prop} :
    (P ⋆ S ⋆ (C ⋆ T)) = (P ⋆ C ⋆ S ⋆ T) := by
  simp only [sep_assoc]; congr 1; rw [sep_lc S C]

private theorem sep_cfgSt_open_cfg_st {P C S RS T : Mem 64 → Prop} :
    (P ⋆ C ⋆ (S ⋆ RS) ⋆ T) = (C ⋆ (S ⋆ (P ⋆ RS ⋆ T))) := by
  simp only [sep_assoc]
  rw [sep_lc P C]; congr 1
  rw [sep_lc P S]

private theorem sep_init_pack {C S1 S2 S3 A1 A2 Rws : Mem 64 → Prop} :
    (C ⋆ (S1 ⋆ S2 ⋆ S3) ⋆ (A1 ⋆ A2) ⋆ Rws) = (S1 ⋆ (S2 ⋆ (A1 ⋆ (C ⋆ S3 ⋆ A2 ⋆ Rws)))) := by
  simp only [sep_assoc]
  rw [sep_lc C S1]; congr 1
  rw [sep_lc C S2]; congr 1
  rw [sep_lc S3 A1, sep_lc C A1]

private theorem sep_init_to_core {C S A PB BP W RT R : Mem 64 → Prop} :
    (C ⋆ S ⋆ A ⋆ (PB ⋆ BP ⋆ W ⋆ RT ⋆ R)) =
      ((PB ⋆ BP ⋆ emp) ⋆ (C ⋆ S ⋆ W ⋆ RT ⋆ A ⋆ R)) := by
  rw [sep_emp]; simp only [sep_assoc]
  rw [sep_lc A PB, sep_lc S PB, sep_lc C PB]; congr 1
  rw [sep_lc A BP, sep_lc S BP, sep_lc C BP]; congr 1
  congr 1; congr 1
  rw [sep_lc A W, sep_lc A RT]

private theorem sep_core_from_prob {P RP C S W RT A R : Mem 64 → Prop} :
    ((P ⋆ RP) ⋆ (C ⋆ S ⋆ W ⋆ RT ⋆ A ⋆ R)) = (P ⋆ C ⋆ S ⋆ (RP ⋆ W ⋆ RT ⋆ A ⋆ R)) := by
  simp only [sep_assoc]; congr 1
  rw [sep_lc RP C]; congr 1
  rw [sep_lc RP S]

private theorem sep_parse_b6 {PB BP W C S WA RT A R : Mem 64 → Prop} :
    (PB ⋆ BP ⋆ (W ⋆ C ⋆ S ⋆ WA ⋆ RT ⋆ A ⋆ R)) =
      (C ⋆ (A ⋆ (PB ⋆ BP ⋆ W ⋆ S ⋆ WA ⋆ RT ⋆ R))) := by
  simp only [sep_assoc]
  rw [sep_lc W C, sep_lc BP C, sep_lc PB C]; congr 1
  rw [sep_lc RT A, sep_lc WA A, sep_lc S A, sep_lc W A, sep_lc BP A, sep_lc PB A]

private theorem sep_b6_to_init {C A PB BP W S WA RT R : Mem 64 → Prop} :
    (C ⋆ (A ⋆ (PB ⋆ BP ⋆ W ⋆ S ⋆ WA ⋆ RT ⋆ R))) =
      (BP ⋆ S ⋆ (PB ⋆ W ⋆ C ⋆ WA ⋆ RT ⋆ A ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc PB BP, sep_lc A BP, sep_lc C BP]; congr 1
  rw [sep_lc W S, sep_lc PB S, sep_lc A S, sep_lc C S]; congr 1
  rw [sep_lc A PB, sep_lc C PB]; congr 1
  rw [sep_lc A W, sep_lc C W]; congr 1
  congr 1
  rw [sep_lc A WA, sep_lc A RT]

private theorem sep_init_ret0 {BP S PB W C WA RT A R : Mem 64 → Prop} :
    (BP ⋆ S ⋆ (PB ⋆ W ⋆ C ⋆ WA ⋆ RT ⋆ A ⋆ R)) =
      (PB ⋆ A ⋆ W ⋆ BP ⋆ C ⋆ S ⋆ WA ⋆ RT ⋆ R) := by
  simp only [sep_assoc]
  rw [sep_lc S PB, sep_lc BP PB]; congr 1
  rw [sep_lc RT A, sep_lc WA A, sep_lc C A, sep_lc W A, sep_lc S A, sep_lc BP A]; congr 1
  rw [sep_lc S W, sep_lc BP W]; congr 1
  congr 1
  rw [sep_lc S C]

private theorem sep_init_post {BP S PB W C WA RT A R : Mem 64 → Prop} :
    (BP ⋆ S ⋆ (PB ⋆ W ⋆ C ⋆ WA ⋆ RT ⋆ A ⋆ R)) =
      (C ⋆ (S ⋆ WA) ⋆ A ⋆ (PB ⋆ BP ⋆ W ⋆ RT ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc W C, sep_lc PB C, sep_lc S C, sep_lc BP C]; congr 1
  rw [sep_lc BP S]; congr 1
  rw [sep_lc W WA, sep_lc PB WA, sep_lc BP WA]; congr 1
  rw [sep_lc RT A, sep_lc W A, sep_lc PB A, sep_lc BP A]; congr 1
  rw [sep_lc BP PB]

private theorem sep_st_theta_rtmp {S B TH SC C2 CH GF R1 W BP BT RT : Mem 64 → Prop} :
    (S ⋆ B ⋆ TH ⋆ SC ⋆ C2 ⋆ CH ⋆ GF ⋆ R1 ⋆ W ⋆ BP ⋆ BT ⋆ RT) =
      (S ⋆ TH ⋆ RT ⋆ (B ⋆ SC ⋆ C2 ⋆ CH ⋆ GF ⋆ R1 ⋆ W ⋆ BP ⋆ BT)) := by
  simp only [sep_assoc]; congr 1
  rw [sep_lc B TH]; congr 1
  rw [sep_comm BT RT, sep_lc BP RT, sep_lc W RT, sep_lc R1 RT, sep_lc GF RT, sep_lc CH RT,
    sep_lc C2 RT, sep_lc SC RT, sep_lc B RT]

private theorem st_set_cert_6 (st : BwenVsolvStateStruct)
    (dlo phi gap rad cert err : BitVec 64) :
    (((((stWords st |>.set 0 dlo).set 1 phi).set 2 gap).set 3 rad).set 6 cert).set 8 err =
      stWords { st with cert := { st.cert with
        D_lo := dlo, P_hi := phi, gap_hi := gap, rad_hi := rad,
        certified := cert, errCode := err } } := rfl

private theorem ep_hdr_set_8 (flag dlo phi gap iters scr n p : BitVec 64) :
    ((((((((zeroOutHdr.set 0 flag).set 1 dlo).set 2 phi).set 3 gap).set 4 iters).set
        5 scr).set 6 n).set 7 p) =
      [flag, dlo, phi, gap, iters, scr, n, p] := rfl

/-! ## 1. Epilogue WP (`epilogue_wp`) -/

private theorem epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {R RprobTail Rtail : Mem 64 → Prop} {fcF : Bool} {mEp : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZ8 : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hEp : PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
      R RprobTail Rtail fcF mEp) :
    wp Γ Q X (epilogueSub workPtr psP.n psP.p stPtrWork fcF) mEp := by
  unfold epilogueSub
  rcases hPtrs with ⟨hPDef, hCDef, hSDef⟩
  rcases hEp with ⟨stF, sbF, hptrsF, hwfF, hmEp, hCertF, hConvF⟩
  obtain ⟨RstF, hStF⟩ := vsolv_open_hdr stPtrWork stF sbF
  let RestEp : Mem 64 → Prop :=
    ProbMem probPtrWork psP pbP ⋆ RprobTail ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
      OpaqueFrame RstF ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R
  have hmEpOpen : (array64 workPtr zeroOutHdr ⋆
      (array64 stPtrWork (stWords stF) ⋆ RestEp)) mEp := by
    rw [hStF] at hmEp; exact sep_ep_pack ▸ hmEp
  clear hmEp
  have hFinish : ∀ (flag : BitVec 64) (m8 : Mem 64),
      flag = (if fcF then 1#64 else 0#64) →
      (array64 workPtr [flag, stF.cert.D_lo, stF.cert.P_hi, stF.cert.gap_hi,
        stF.iters, stF.cert.screenedCount, psP.n, psP.p] ⋆
        (array64 stPtrWork (stWords stF) ⋆ RestEp)) m8 →
      Q (flag, ()) m8 := fun flag m8 hfl hm8 => by
    subst hfl
    refine finish_solve_and_check hQ hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW.1 hCfgW.2
      hFromProbP hRevStateP hwfF hptrsF ?_ hCertF (fun hne => hConvF (hCDef ▸ hne))
    dsimp only; rw [← hPDef, ← hCDef, ← hSDef, hStF]
    exact sep_ep_pack.symm ▸ hm8
  fsteps_straight
  refine wp_group_t (ts := [i64]) fun Jfl hJfl => ?_
  have hDoFl : ∀ (flag : BitVec 64), flag = (if fcF then 1#64 else 0#64) → Jfl (flag, ()) mEp :=
    fun flag hfl => hJfl (flag, ()) mEp (by
      have h8 : zeroOutHdr.length = 8 := rfl
      fsteps_straight
      refine wp_group_unit fun _ _ => ?_
      fsteps_straight
      refine wp_st_arr_i64 0 hmEpOpen (by simp) (by decide) fun m1 hm1 => ?_
      fsteps_straight
      refine wp_ld_st_f64 0 stF.cert.D_lo (sep_lc (array64 workPtr _) (array64 stPtrWork _) _ ▸ hm1)
        (by simp) (by decide) rfl ?_
      fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_st_arr_i64 1 hm1 (by simp) (by simp only [List.length_set, h8]; decide)
        fun m2 hm2 => ?_
      fsteps_straight
      refine wp_ld_st_f64 1 stF.cert.P_hi (sep_lc (array64 workPtr _) (array64 stPtrWork _) _ ▸ hm2)
        rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_st_arr_i64 2 hm2 (by simp) (by simp only [List.length_set, h8]; decide)
        fun m3 hm3 => ?_
      fsteps_straight
      refine wp_ld_st_f64 2 stF.cert.gap_hi
        (sep_lc (array64 workPtr _) (array64 stPtrWork _) _ ▸ hm3) rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_st_arr_i64 3 hm3 (by simp) (by simp only [List.length_set, h8]; decide)
        fun m4 hm4 => ?_
      fsteps_straight
      refine wp_ld_st_i64 20 stF.iters (sep_lc (array64 workPtr _) (array64 stPtrWork _) _ ▸ hm4)
        rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_st_arr_i64 4 hm4 (by simp) (by simp only [List.length_set, h8]; decide)
        fun m5 hm5 => ?_
      fsteps_straight
      refine wp_ld_st_i64 7 stF.cert.screenedCount
        (sep_lc (array64 workPtr _) (array64 stPtrWork _) _ ▸ hm5) rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_st_arr_i64 5 hm5 (by simp) (by simp only [List.length_set, h8]; decide)
        fun m6 hm6 => ?_
      fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_st_arr_i64 6 hm6 (by simp) (by simp only [List.length_set, h8]; decide)
        fun m7 hm7 => ?_
      fsteps_straight
      refine wp_group_unit fun _ _ => ?_; fsteps_straight
      refine wp_st_arr_i64 7 hm7 (by simp) (by simp only [List.length_set, h8]; decide)
        fun m8 hm8 => ?_
      fsteps_straight
      refine wp_group_t (ts := [i64]) fun Jret hJret => ?_
      have hDoRet : ∀ (rv : BitVec 64), rv = (if fcF then 1#64 else 0#64) → Jret (rv, ()) m8 :=
        fun rv hrv => hJret (rv, ()) m8 (by
          fsteps_straight
          rw [ep_hdr_set_8] at hm8
          rw [hfl.trans hrv.symm] at hm8
          exact hFinish rv m8 hrv hm8)
      clear hJret
      fsteps_straight
      refine wp_jnz_split (fun ht => ?_) (fun hf => ?_)
      · fsteps_straight; exact hDoRet 1#64 (by have h : fcF = true := ht; rw [h]; rfl)
      · fsteps_straight; exact hDoRet 0#64 (by have h : fcF = false := hf; rw [h]; rfl))
  clear hJfl
  fsteps_straight
  refine wp_jnz_split (fun ht => ?_) (fun hf => ?_)
  · fsteps_straight; exact hDoFl 1#64 (by have h : fcF = true := ht; rw [h]; rfl)
  · fsteps_straight; exact hDoFl 0#64 (by have h : fcF = false := hf; rw [h]; rfl)

public abbrev PostSolveInvGen (workPtr auxPtr probPtrW cfgPtrW stPtrW : BitVec 64)
    (ab : List UInt8) (ps : BwenProbStruct) (pbP : ProbBufs) (cfg : BwenVsolvCfgStruct)
    (R RprobTail Rtail : Mem 64 → Prop)
    (Conv : UnifiedProb → BitVec 64 → Nat → List (BitVec 64) → Prop)
    (finalCert : Bool) (m : Mem 64) : Prop :=
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  ∃ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs),
    VsolvPtrsAt workPtr n p ng st' ∧
    VsolvBufsWf n p ng st' sb' ∧
    (ProbMem probPtrW ps pbP ⋆ RprobTail ⋆ array64 workPtr zeroOutHdr ⋆
      BwenVsolvCfgMem cfgPtrW cfg ⋆ VsolvStateMem stPtrW st' sb' ⋆
      Rtail ⋆ bytes auxPtr ab ⋆ R) m ∧
    (finalCert = true →
      ∃ P : UnifiedProb, ValidatedProb ps pbP P ∧
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) ∧
    (cfgPtrW ≠ 0#64 →
      ∀ P : UnifiedProb, ValidatedProb ps pbP P →
        Conv P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs)

/-! ## 2. Pin-Fallback WP (`pin_fallback_wp_gen`) -/

public theorem pin_fallback_wp_gen {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    {workPtr auxPtr probPtrWork cfgPtrWork stPtrWork jExit : BitVec 64}
    {savedDlo savedPhi savedGap savedRad savedCert savedErr : BitVec 64}
    {ab : List UInt8} {psP : BwenProbStruct} {pbP : ProbBufs} {P : UnifiedProb}
    {cfgW : BwenVsolvCfgStruct} {st4 : BwenVsolvStateStruct} {sb2 sb6 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {Js2 : Tup Cont [[i64]]} {m6 : Mem 64}
    (Inv : Mem 64 → Prop)
    (hVal : ValidatedProb psP pbP P)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st4)
    (hwf6 : VsolvBufsWf P.n P.p P.ng st4 sb6)
    (hbp6 : sb6.betaPrevWs = sb2.betaWs) (hsb2L : sb2.betaWs.length = psP.p.toNat)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hm6P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st4 sb6
      R RprobTail Rtail m6)
    (hInvCert : ∀ (stR : BwenVsolvStateStruct) (sbR : VsolvBufs) (mR : Mem 64),
      VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat stR →
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat stR sbR →
      sbR.scrBs = sb6.scrBs →
      CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW stR sbR
        R RprobTail Rtail mR →
      UnifiedCertWitness P sbR.betaWs cfgW.tol stR.cert.D_lo stR.cert.P_hi stR.cert.gap_hi →
      Inv mR)
    (hInvRb : ∀ (stFin : BwenVsolvStateStruct) (sbFin : VsolvBufs) (mFin : Mem 64),
      VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat stFin →
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat stFin sbFin →
      sbFin.betaWs = sb2.betaWs → sbFin.scrBs = sb6.scrBs →
      stFin.cert.D_lo = savedDlo → stFin.cert.P_hi = savedPhi → stFin.cert.gap_hi = savedGap →
      CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW stFin sbFin
        R RprobTail Rtail mFin →
      Inv mFin)
    (hJs2 : ∀ (j' : BitVec 64) (m : Mem 64), Inv m → Js2.1 (j', ()) m) :
    wp Γ Q X (pinFallbackSub psP.n psP.p probPtrWork cfgPtrWork stPtrWork jExit
      savedDlo savedPhi savedGap savedRad savedCert savedErr Js2) m6 := by
  unfold pinFallbackSub
  have hPn : psP.n.toNat = P.n := hVal.1; have hPp : psP.p.toNat = P.p := hVal.2.1
  have hPng : psP.nGroups.toNat = P.ng := hVal.2.2.1
  have hwf6P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st4 sb6 := by
    rwa [hPn, hPp, hPng]
  obtain ⟨Rtr0, hTr0⟩ := vsolv_split_theta_rtmp stPtrWork st4 sb6
  -- Loop A: snapshot `st->theta[0..n)` into `st->r_tmp[0..n)`
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => i.toNat ≤ psP.n.toNat ∧
      ∃ rtL : List (BitVec 64), rtL.length = psP.n.toNat ∧
        CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st4
          { sb6 with rTmpWs := rtL } R RprobTail Rtail ml)
    (fun (i, ()) _ => psP.n.toNat - i.toNat)
    (fun Jt0 hJt0 => by
      fsteps_straight
      exact hJt0 (0#64, ()) m6 ⟨Nat.zero_le _, sb6.rTmpWs, hwf6P.2.2.2.2.2.2.2.2.2.2, hm6P⟩)
    (fun Jt0 (i, ()) ml ⟨hiLe, rtL, hrtL, hml⟩ iht0 => ?_)
  let RestA : Mem 64 → Prop :=
    ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rtr0 ⋆
      TailMem workPtr auxPtr ab R RprobTail Rtail
  have hmlO : (array64 stPtrWork (stWords st4) ⋆
      (array64 st4.pTheta sb6.thetaWs ⋆ (array64 st4.pRTmp rtL ⋆ RestA))) ml := by
    rw [hTr0 sb6.thetaWs rtL] at hml; exact sep_cfgSt_split2 ▸ hml
  clear hml
  have hth6L : sb6.thetaWs.length = psP.n.toNat := hwf6P.2.1
  fsteps_straight
  refine wp_jnz_split (fun hiUlt => ?_) (fun _ => ?_)
  · have hiLt : i.toNat < psP.n.toNat := ult_true_lt hiUlt
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt_dim hiLt hnM
    have hiTh : i.toNat < sb6.thetaWs.length := list_lt psP.n.toNat hth6L hiLt
    have hiRt : i.toNat < rtL.length := list_lt psP.n.toNat hrtL hiLt
    fsteps_straight
    refine wp_ld_st_i64 19 st4.pRTmp hmlO rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_i64 10 st4.pTheta hmlO rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_arr_f64_idx i (sep_lc (array64 stPtrWork _) (array64 st4.pTheta _) _ ▸ hmlO)
      rfl hiTh ?_
    fsteps_straight
    have hmlRt : (array64 st4.pRTmp rtL ⋆
        (array64 stPtrWork (stWords st4) ⋆ (array64 st4.pTheta sb6.thetaWs ⋆ RestA))) ml := by
      rw [sep_lc (array64 st4.pTheta _) (array64 st4.pRTmp _),
        sep_lc (array64 stPtrWork _) (array64 st4.pRTmp _)] at hmlO; exact hmlO
    refine wp_st_arr_f64_idx i hmlRt rfl hiRt fun ml' hml' => ?_
    fsteps_straight
    rw [sep_lc (array64 st4.pRTmp _), sep_lc (array64 st4.pRTmp _)] at hml'
    refine iht0 (i + 1#64, ()) ml' (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
      ⟨hi1.symm ▸ hiLt, rtL.set i.toNat (sb6.thetaWs[i.toNat]'hiTh), by simp [hrtL], ?_⟩
    rw [hTr0 sb6.thetaWs _]; exact sep_cfgSt_split2.symm ▸ hml'
  · let sb6b : VsolvBufs := { sb6 with rTmpWs := rtL }
    have hwf6b : VsolvBufsWf P.n P.p P.ng st4 sb6b :=
      ⟨hwf6.1, hwf6.2.1, hwf6.2.2.1, hwf6.2.2.2.1, hwf6.2.2.2.2.1, hwf6.2.2.2.2.2.1,
       hwf6.2.2.2.2.2.2.1, hwf6.2.2.2.2.2.2.2.1, hwf6.2.2.2.2.2.2.2.2.1,
       hwf6.2.2.2.2.2.2.2.2.2.1, hPn ▸ hrtL⟩
    have hm6bP : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
        st4 sb6b R RprobTail Rtail ml := by
      rw [hTr0 sb6.thetaWs rtL]; exact sep_cfgSt_split2.symm ▸ hmlO
    fsteps_straight
    refine wp_ld_st_i64 9 st4.pBeta hmlO rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_i64 15 st4.pR hmlO rfl (by decide) rfl ?_
    fsteps_straight
    clear hmlO
    obtain ⟨Rrf, hRf⟩ := vsolv_split_refr stPtrWork st4 sb6b
    have hm6Rf : (ProbMem probPtrWork psP pbP ⋆ array64 st4.pBeta sb6b.betaWs ⋆
        array64 st4.pR sb6b.rWs ⋆ (Rrf ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
          TailMem workPtr auxPtr ab R RprobTail Rtail)) ml := by
      rw [hRf sb6b.rWs] at hm6bP; exact sep_cfgSt_refr ▸ hm6bP
    refine head_wp_call (vs := (probPtrWork, st4.pBeta, st4.pR, ())) rfl
      (hRefr (probPtrWork, st4.pBeta, st4.pR, ()) ml _ X
        ⟨psP, pbP, P, sb6b.betaWs, sb6b.rWs, _, hm6Rf, hVal, hwf6b.1,
          hwf6b.2.2.2.2.2.2.1, fun rWs1 m7 hr1L hm7 _ => ?_⟩)
    let sb7 : VsolvBufs := { sb6b with rWs := rWs1 }
    have hwf7 : VsolvBufsWf P.n P.p P.ng st4 sb7 :=
      ⟨hwf6b.1, hwf6b.2.1, hwf6b.2.2.1, hwf6b.2.2.2.1, hwf6b.2.2.2.2.1,
       hwf6b.2.2.2.2.2.1, hr1L, hwf6b.2.2.2.2.2.2.2.1, hwf6b.2.2.2.2.2.2.2.2.1,
       hwf6b.2.2.2.2.2.2.2.2.2.1, hwf6b.2.2.2.2.2.2.2.2.2.2⟩
    have hm7P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
        st4 sb7 R RprobTail Rtail m7 := by
      rw [hRf rWs1]; exact sep_cfgSt_refr.symm ▸ hm7
    clear hm7
    fsteps_straight
    refine wp_join_group
      (fun (xs : Tup Val [.bool]) m =>
        ∃ (stR : BwenVsolvStateStruct) (sbR : VsolvBufs),
          VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat stR ∧
          VsolvBufsWf P.n P.p P.ng stR sbR ∧ sbR.betaPrevWs = sb2.betaWs ∧
          sbR.scrBs = sb6.scrBs ∧
          CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
            stR sbR R RprobTail Rtail m ∧
          (xs.1 = true → UnifiedCertWitness P sbR.betaWs cfgW.tol
            stR.cert.D_lo stR.cert.P_hi stR.cert.gap_hi))
      (fun _ ⟨pc, ⟨⟩⟩ mR ⟨stR, sbR, hptrsR, hwfR, hbpR, hscrR, hmR, hCertR⟩ => ?_)
      (fun _Jr hJr => ?_)
    · have hwfRP : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat stR sbR := by
        rwa [hPn, hPp, hPng]
      cases pc
      rotate_left 1
      · fsteps_straight
        refine wp_group_t (ts := [i64, i64]) fun _ _ => ?_
        fsteps_straight
        refine wp_jnz_t rfl ?_
        fsteps_straight
        exact hJs2 jExit mR (hInvCert stR sbR mR hptrsR hwfRP hscrR hmR (hCertR rfl))
      obtain ⟨Rrb, hRb⟩ := vsolv_split_rollback stPtrWork stR sbR
      fsteps_straight
      refine wp_join_group
        (fun (_ : Tup Val [i64, i64]) m => Inv m)
        (fun _ ⟨jFin, _, ⟨⟩⟩ mFin hFin => by fsteps_straight; exact hJs2 jFin mFin hFin)
        (fun _Jrb hJrb => ?_)
      fsteps_straight
      refine wp_jnz_f rfl ?_
      fsteps_straight
      -- Loop B: restore `st->beta[0..p)` from `st->beta_prev`
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) mlB => j.toNat ≤ psP.p.toNat ∧
          ∃ bL : List (BitVec 64), bL.length = psP.p.toNat ∧
            (∀ k, k < j.toNat → bL.getD k 0#64 = sb2.betaWs.getD k 0#64) ∧
            CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP
              cfgW stR { sbR with betaWs := bL } R RprobTail Rtail mlB)
        (fun (j, ()) _ => psP.p.toNat - j.toNat)
        (fun J4 hJ4 => by
          fsteps_straight
          exact hJ4 (0#64, ()) mR
            ⟨Nat.zero_le _, sbR.betaWs, hwfRP.1, fun _ hk => absurd hk (Nat.not_lt_zero _), hmR⟩)
        (fun J4 (j, ()) mlB ⟨hjLe, bL, hbL, hbEq, hmlB⟩ ih4 => ?_)
      let RestB : Mem 64 → Prop :=
        ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rrb ⋆
          TailMem workPtr auxPtr ab R RprobTail Rtail
      have hmlO : (array64 stPtrWork (stWords stR) ⋆
          (array64 stR.pBeta bL ⋆ (array64 stR.pBetaPrev sb2.betaWs ⋆ RestB))) mlB := by
        rw [hRb bL, hbpR] at hmlB; exact sep_cfgSt_split2 ▸ hmlB
      clear hmlB
      fsteps_straight
      refine wp_jnz_split (fun hjUlt => ?_) (fun hjNotUlt => ?_)
      · have hjLt : j.toNat < psP.p.toNat := ult_true_lt hjUlt
        have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt_dim hjLt hpM
        have hjB2 : j.toNat < sb2.betaWs.length := list_lt psP.p.toNat hsb2L hjLt
        have hjBL : j.toNat < bL.length := list_lt psP.p.toNat hbL hjLt
        fsteps_straight
        refine wp_ld_st_i64 9 stR.pBeta hmlO rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_ld_st_i64 17 stR.pBetaPrev hmlO rfl (by decide) rfl ?_
        fsteps_straight
        have hmlBp : (array64 stR.pBetaPrev sb2.betaWs ⋆
            (array64 stPtrWork (stWords stR) ⋆ (array64 stR.pBeta bL ⋆ RestB))) mlB := by
          rw [sep_lc (array64 stR.pBeta _) (array64 stR.pBetaPrev _),
            sep_lc (array64 stPtrWork _) (array64 stR.pBetaPrev _)] at hmlO; exact hmlO
        refine wp_ld_arr_f64_idx j hmlBp rfl hjB2 ?_
        fsteps_straight
        refine wp_st_arr_f64_idx j
          (sep_lc (array64 stPtrWork _) (array64 stR.pBeta _) _ ▸ hmlO) rfl hjBL
          fun mlB' hmlB' => ?_
        fsteps_straight
        rw [sep_lc (array64 stR.pBeta _)] at hmlB'
        refine ih4 (j + 1#64, ()) mlB' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          ⟨hj1.symm ▸ hjLt, bL.set j.toNat (sb2.betaWs[j.toNat]'hjB2), by simp [hbL], ?_, ?_⟩
        · intro k hk; rw [hj1] at hk
          by_cases hkj : k = j.toNat
          · subst hkj
            rw [GrindCheckers.Common.getD_eq_getElem _ _ _ (by simp [hjBL]),
              List.getElem_set_self, GrindCheckers.Common.getD_eq_getElem sb2.betaWs _ _ hjB2]
          · have hkLt : k < j.toNat := nat_lt_of_lt_succ_ne hk hkj
            have hkL : k < bL.length := list_lt psP.p.toNat hbL (Nat.lt_trans hkLt hjLt)
            rw [GrindCheckers.Common.getD_eq_getElem _ _ _ (by simp [hkL]),
              List.getElem_set_ne (Ne.symm hkj),
              ← GrindCheckers.Common.getD_eq_getElem _ _ _ hkL]
            exact hbEq k hkLt
        · rw [hRb _, hbpR]; exact sep_cfgSt_split2.symm ▸ hmlB'
      · have hjEqP : j.toNat = psP.p.toNat := eq_of_le_of_not_lt hjLe (ult_false_not_lt hjNotUlt)
        have hbFull : bL = sb2.betaWs :=
          list_eq_of_getD (hbL.trans hsb2L.symm) fun k hk => hbEq k (hjEqP.symm ▸ hbL ▸ hk)
        subst hbFull
        let sbRb : VsolvBufs := { sbR with betaWs := sb2.betaWs }
        have hmlRb : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
            stR sbRb R RprobTail Rtail mlB := by
          rw [hRb sb2.betaWs, hbpR]; exact sep_cfgSt_split2.symm ▸ hmlO
        clear hmlO
        let Rtr2 : Mem 64 → Prop :=
          array64 stR.pBeta sbRb.betaWs ⋆ array (t := i8) stR.pScreen sbRb.scrBs ⋆
          array64 stR.pColNorm2 sbRb.cn2Ws ⋆ array64 stR.pColNormHi sbRb.cnhWs ⋆
          array64 stR.pGrpFrob sbRb.gfrobWs ⋆ array64 stR.pR sbRb.rWs ⋆
          array64 stR.pWork2n sbRb.w2nWs ⋆ array64 stR.pBetaPrev sbRb.betaPrevWs ⋆
          array64 stR.pBetaTmp sbRb.betaTmpWs
        have hTr2Cert : ∀ (c' : BwenCertOutStruct) (thWs' rTmpWs' : List (BitVec 64)),
            VsolvStateMem stPtrWork { stR with cert := c' }
              { sbRb with thetaWs := thWs', rTmpWs := rTmpWs' } =
            (array64 stPtrWork (stWords { stR with cert := c' }) ⋆
              array64 stR.pTheta thWs' ⋆ array64 stR.pRTmp rTmpWs' ⋆ OpaqueFrame Rtr2) := by
          intro c' thWs' rTmpWs'
          unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; exact sep_st_theta_rtmp
        -- Loop C: restore `st->theta[0..n)` from `st->r_tmp`
        fsteps_straight
        refine wp_loop_inv (ts := [i64])
          (fun (i2, ()) mlC => i2.toNat ≤ psP.n.toNat ∧
            ∃ thL : List (BitVec 64), thL.length = psP.n.toNat ∧
              CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab
                psP pbP cfgW stR { sbRb with thetaWs := thL }
                R RprobTail Rtail mlC)
          (fun (i2, ()) _ => psP.n.toNat - i2.toNat)
          (fun J5 hJ5 => by
            fsteps_straight
            exact hJ5 (0#64, ()) mlB ⟨Nat.zero_le _, sbRb.thetaWs, hwfRP.2.1, hmlRb⟩)
          (fun J5 (i2, ()) mlC ⟨hi2Le, thL, hthL, hmlC⟩ ih5 => ?_)
        let RestC : Mem 64 → Prop :=
          ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rtr2 ⋆
            TailMem workPtr auxPtr ab R RprobTail Rtail
        have hmlCO : (array64 stPtrWork (stWords stR) ⋆
            (array64 stR.pTheta thL ⋆ (array64 stR.pRTmp sbRb.rTmpWs ⋆ RestC))) mlC := by
          rw [hTr2Cert stR.cert thL sbRb.rTmpWs] at hmlC; exact sep_cfgSt_split2 ▸ hmlC
        clear hmlC
        have hrtRbL : sbRb.rTmpWs.length = psP.n.toNat := hwfRP.2.2.2.2.2.2.2.2.2.2
        fsteps_straight
        refine wp_jnz_split (fun hi2Ult => ?_) (fun _ => ?_)
        · have hi2Lt : i2.toNat < psP.n.toNat := ult_true_lt hi2Ult
          have hi21 : (i2 + 1#64).toNat = i2.toNat + 1 := bv64_add1_lt_dim hi2Lt hnM
          have hi2Rt : i2.toNat < sbRb.rTmpWs.length := list_lt psP.n.toNat hrtRbL hi2Lt
          have hi2Th : i2.toNat < thL.length := list_lt psP.n.toNat hthL hi2Lt
          fsteps_straight
          refine wp_ld_st_i64 10 stR.pTheta hmlCO rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_ld_st_i64 19 stR.pRTmp hmlCO rfl (by decide) rfl ?_
          fsteps_straight
          have hmlRt : (array64 stR.pRTmp sbRb.rTmpWs ⋆
              (array64 stPtrWork (stWords stR) ⋆ (array64 stR.pTheta thL ⋆ RestC))) mlC := by
            rw [sep_lc (array64 stR.pTheta _) (array64 stR.pRTmp _),
              sep_lc (array64 stPtrWork _) (array64 stR.pRTmp _)] at hmlCO; exact hmlCO
          refine wp_ld_arr_f64_idx i2 hmlRt rfl hi2Rt ?_
          fsteps_straight
          refine wp_st_arr_f64_idx i2
            (sep_lc (array64 stPtrWork _) (array64 stR.pTheta _) _ ▸ hmlCO) rfl hi2Th
            fun mlC' hmlC' => ?_
          fsteps_straight
          rw [sep_lc (array64 stR.pTheta _)] at hmlC'
          refine ih5 (i2 + 1#64, ()) mlC' (by dsimp only; rw [hi21]; exact nat_sub_succ_lt hi2Lt)
            ⟨hi21.symm ▸ hi2Lt, thL.set i2.toNat (sbRb.rTmpWs[i2.toNat]'hi2Rt),
              by simp [hthL], ?_⟩
          rw [hTr2Cert stR.cert _ sbRb.rTmpWs]; exact sep_cfgSt_split2.symm ▸ hmlC'
        · -- Exit Loop C: 6 stores restoring `st->cert` fields!
          have h21 : (stWords stR).length = 21 := rfl
          fsteps_straight
          refine wp_st_arr_f64 0 hmlCO (by simp) (list_lt 21 h21 (by decide)) fun mC1 hmC1 => ?_
          fsteps_straight
          refine wp_st_arr_f64 1 hmC1 rfl (by simp only [List.length_set, h21]; decide)
            fun mC2 hmC2 => ?_
          fsteps_straight
          refine wp_st_arr_f64 2 hmC2 rfl (by simp only [List.length_set, h21]; decide)
            fun mC3 hmC3 => ?_
          fsteps_straight
          refine wp_st_arr_f64 3 hmC3 rfl (by simp only [List.length_set, h21]; decide)
            fun mC4 hmC4 => ?_
          fsteps_straight
          refine wp_st_arr_i64 6 hmC4 rfl (by simp only [List.length_set, h21]; decide)
            fun mC5 hmC5 => ?_
          fsteps_straight
          refine wp_st_arr_i64 8 hmC5 rfl (by simp only [List.length_set, h21]; decide)
            fun mC6 hmC6 => ?_
          fsteps_straight
          rw [st_set_cert_6] at hmC6
          let sbFin : VsolvBufs := { sbRb with thetaWs := thL }
          let certFin : BwenCertOutStruct :=
            { stR.cert with
              D_lo := savedDlo, P_hi := savedPhi, gap_hi := savedGap, rad_hi := savedRad,
              certified := savedCert, errCode := savedErr }
          let stFin : BwenVsolvStateStruct := { stR with cert := certFin }
          refine hJrb (j, i2, ()) mC6
            (hInvRb stFin sbFin mC6 hptrsR ⟨hsb2L, hthL, hwfRP.2.2⟩ rfl hscrR rfl rfl rfl ?_)
          rw [hTr2Cert certFin thL sbRb.rTmpWs]; exact sep_cfgSt_split2.symm ▸ hmC6
    · obtain ⟨_, hm7Rd'⟩ := vsolv_open_st_rd hm7P
      fsteps_straight
      refine wp_ld_st_i64 9 st4.pBeta hm7Rd' rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_ld_st_i64 15 st4.pR hm7Rd' rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_ld_st_i64 10 st4.pTheta hm7Rd' rfl (by decide) rfl ?_
      fsteps_straight
      clear hm7Rd'
      obtain ⟨Rrs, hRs⟩ := vsolv_split_rescale stPtrWork st4 sb7
      have hm7Rs : (ProbMem probPtrWork psP pbP ⋆
          (if st4.pBeta = 0#64 then emp else array64 st4.pBeta sb7.betaWs) ⋆
          array64 st4.pR sb7.rWs ⋆ array64 st4.pTheta sb7.thetaWs ⋆
          BwenCertOutMem stPtrWork st4.cert ⋆
          (Rrs ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
            TailMem workPtr auxPtr ab R RprobTail Rtail)) m7 := by
        rw [hRs sb7.thetaWs st4.cert] at hm7P; exact sep_cfgSt_4 ▸ hm7P
      refine head_wp_call
        (vs := (probPtrWork, st4.pBeta, st4.pR, st4.pTheta, stPtrWork, ())) rfl
        (hRescale (probPtrWork, st4.pBeta, st4.pR, st4.pTheta, stPtrWork, ()) m7
          _ X ⟨psP, pbP, P, sb7.betaWs, sb7.rWs, sb7.thetaWs, st4.cert, _, hm7Rs,
            hVal, fun _ => hwf7.1, hwf7.2.2.2.2.2.2.1, hwf7.2.1,
            fun okR th1 out5 m8 hth1L hm8 _ => ?_⟩)
      let st5 : BwenVsolvStateStruct := { st4 with cert := out5 }
      let sb8 : VsolvBufs := { sb7 with thetaWs := th1 }
      have hwf8 : VsolvBufsWf P.n P.p P.ng st5 sb8 :=
        ⟨hwf7.1, hth1L, hwf7.2.2.1, hwf7.2.2.2.1, hwf7.2.2.2.2.1,
         hwf7.2.2.2.2.2.1, hwf7.2.2.2.2.2.2.1, hwf7.2.2.2.2.2.2.2.1,
         hwf7.2.2.2.2.2.2.2.2.1, hwf7.2.2.2.2.2.2.2.2.2.1,
         hwf7.2.2.2.2.2.2.2.2.2.2⟩
      have hm8P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP
          pbP cfgW st5 sb8 R RprobTail Rtail m8 := by
        rw [hRs th1 out5]; exact sep_cfgSt_4.symm ▸ hm8
      clear hm8
      cases okR
      · fsteps_straight
        refine wp_jnz_f rfl ?_
        fsteps_straight
        exact hJr (false, ()) m8 ⟨st5, sb8, hptrs2, hwf8, hbp6, rfl, hm8P, fun h => nomatch h⟩
      obtain ⟨_, hm8Rd⟩ := vsolv_open_cfg_st_rd hm8P
      have hm8St := sep_pull2 ▸ hm8Rd
      fsteps_straight
      refine wp_jnz_t rfl ?_
      fsteps_straight
      refine wp_ld_st_i64 9 st5.pBeta hm8St rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_ld_st_i64 10 st5.pTheta hm8St rfl (by decide) rfl ?_
      fsteps_straight
      refine ⟨cfgW.tol, loadVal_cell (t := f64) (by decide) (sep_assoc3 ▸ hm8Rd), ?_⟩
      fsteps_straight
      refine wp_ld_st_i64 16 st5.pWork2n hm8St rfl (by decide) rfl ?_
      fsteps_straight
      clear hm8Rd hm8St
      obtain ⟨Rcc2, hCc2⟩ := vsolv_split_checkVal stPtrWork st5 sb8
      have hm8CC : (ProbMem probPtrWork psP pbP ⋆
          array64 st5.pBeta sb8.betaWs ⋆ array64 st5.pTheta sb8.thetaWs ⋆
          array64 st5.pWork2n sb8.w2nWs ⋆ BwenCertOutMem stPtrWork st5.cert ⋆ (Rcc2 ⋆
            BwenVsolvCfgMem cfgPtrWork cfgW ⋆ TailMem workPtr auxPtr ab R RprobTail Rtail)) m8 := by
        rw [hCc2 sb8.w2nWs st5.cert] at hm8P; exact sep_cfgSt_4 ▸ hm8P
      refine head_wp_call
        (vs := (probPtrWork, st5.pBeta, st5.pTheta, cfgW.tol, st5.pWork2n, stPtrWork, ())) rfl
        (hCheckVal (probPtrWork, st5.pBeta, st5.pTheta, cfgW.tol, st5.pWork2n, stPtrWork, ()) m8
          _ X ⟨psP, pbP, P, sb8.betaWs, sb8.thetaWs, sb8.w2nWs, st5.cert, _,
            hm8CC, hVal, hwf8.1, hwf8.2.1, hwf8.2.2.2.2.2.2.2.1,
            fun okC2 w2n2 out6 m9 hw2n2L hm9 hokC2 => ?_⟩)
      let st6 : BwenVsolvStateStruct := { st5 with cert := out6 }
      let sb9 : VsolvBufs := { sb8 with w2nWs := w2n2 }
      have hwf9 : VsolvBufsWf P.n P.p P.ng st6 sb9 :=
        ⟨hwf8.1, hwf8.2.1, hwf8.2.2.1, hwf8.2.2.2.1, hwf8.2.2.2.2.1,
         hwf8.2.2.2.2.2.1, hwf8.2.2.2.2.2.2.1, hw2n2L,
         hwf8.2.2.2.2.2.2.2.2.1, hwf8.2.2.2.2.2.2.2.2.2.1,
         hwf8.2.2.2.2.2.2.2.2.2.2⟩
      fsteps_straight
      refine hJr (okC2, ()) m9 ⟨st6, sb9, hptrs2, hwf9, hbp6, rfl, ?_,
        fun h1 => (hokC2 h1).2.2.2.2.2⟩
      rw [hCc2 w2n2 out6]; exact sep_cfgSt_4.symm ▸ hm9

/-! ## 3. Post-Solve Core WP (`post_solve_core_wp_gen` & `post_solve_core_wp`) -/

public theorem post_solve_core_wp_gen {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr auxPtr workPtr probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {ab : List UInt8} {pws : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {st2 : BwenVsolvStateStruct} {sb2 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {fc : Bool} {m3 : Mem 64}
    (Conv : UnifiedProb → BitVec 64 → Nat → List (BitVec 64) → Prop)
    (hConvOfCert : ∀ {P' : UnifiedProb} {bWs : List (BitVec 64)} {Dlo Phi ghi : BitVec 64},
      ValidatedProb psP pbP P' → UnifiedCertWitness P' bWs cfgW.tol Dlo Phi ghi →
      Conv P' cfgW.tol (bwenVsolvMaxItersEff cfgW) bWs)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2)
    (hwf2 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2)
    (hm3 : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st2 sb2
      R RprobTail Rtail m3)
    (hok2 : fc = true →
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P sb2.betaWs cfgW.tol st2.cert.D_lo st2.cert.P_hi st2.cert.gap_hi)
    (hconv2 : cfgPtrWork ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb psP pbP P →
      Conv P cfgW.tol (bwenVsolvMaxItersEff cfgW) sb2.betaWs)
    (hEpQ : ∀ mEp, PostSolveInvGen workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
      R RprobTail Rtail Conv fc mEp →
      wp Γ Q X (epilogueSub workPtr psP.n psP.p stPtrWork fc) mEp) :
    wp Γ Q X (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork fc) m3 := by
  change wp Γ Q X (postSolveSlice psP.p probPtrWork cfgPtrWork stPtrWork fc
    (epilogueSub workPtr psP.n psP.p stPtrWork fc)
    (fun jExit savedDlo savedPhi savedGap savedRad savedCert savedErr Js2 =>
      pinFallbackSub psP.n psP.p probPtrWork cfgPtrWork stPtrWork jExit
        savedDlo savedPhi savedGap savedRad savedCert savedErr Js2)) m3
  unfold postSolveSlice
  fsteps_straight
  refine wp_join0
    (fun m =>
      PostSolveInvGen workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
        R RprobTail Rtail Conv fc m)
    (fun _ mEp hEp => hEpQ mEp hEp) (fun Jep hJep => ?_)
  have hPostInit : PostSolveInvGen workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP
      cfgW R RprobTail Rtail Conv fc m3 :=
    ⟨st2, sb2, hptrs2, hwf2, sep_cfgSt_to_post ▸ hm3, hok2, hconv2⟩
  cases fc
  · fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight; exact hJep m3 hPostInit
  obtain ⟨P, hVal, hwCore⟩ := hok2 rfl
  have hPn : psP.n.toNat = P.n := hVal.1; have hPp : psP.p.toNat = P.p := hVal.2.1
  have hPng : psP.nGroups.toNat = P.ng := hVal.2.2.1
  have hConvCert : ∀ (bWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      UnifiedCertWitness P bWs cfgW.tol Dlo Phi ghi →
      ∀ P', ValidatedProb psP pbP P' →
        Conv P' cfgW.tol (bwenVsolvMaxItersEff cfgW) bWs := by
    intro bWs Dlo Phi ghi hw' P' hVal'
    have h1 := decodeProbWords_of_parsed_validated_eq hLayout hVal
    have h2 := decodeProbWords_of_parsed_validated_eq hLayout hVal'
    rw [h1, Option.some.injEq] at h2; subst h2
    exact hConvOfCert hVal hw'
  obtain ⟨Rst3, hSt3⟩ := vsolv_split_bprev_scr stPtrWork st2 sb2
  have hm3CfgSt : (BwenVsolvCfgMem cfgPtrWork cfgW ⋆
      (array64 stPtrWork (stWords st2) ⋆ (ProbMem probPtrWork psP pbP ⋆
        array64 st2.pBeta sb2.betaWs ⋆ array64 st2.pBetaPrev sb2.betaPrevWs ⋆
        array (t := i8) st2.pScreen sb2.scrBs ⋆ OpaqueFrame Rst3 ⋆
        TailMem workPtr auxPtr ab R RprobTail Rtail))) m3 := by
    have h0 := hm3; rw [hSt3] at h0
    exact sep_cfgSt_bprev_open ▸ h0
  have hm3St := sep_lc (BwenVsolvCfgMem cfgPtrWork cfgW) (array64 stPtrWork (stWords st2)) _ ▸
    hm3CfgSt
  fsteps_straight
  refine wp_jnz_t rfl ?_
  fsteps_straight
  refine wp_cfg_ld_enableScreen hm3CfgSt rfl ?_
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJep m3 hPostInit)
  -- `enable_screen != 0u`: join `!(warm_start == 2u && iters == 0ULL)`
  fsteps_straight
  refine wp_join0_same True (fun _ _ => ?_) (fun Jws hJws => ?_)
  rotate_left 1
  · fsteps_straight
    refine wp_cfg_ld_warmStart hm3CfgSt rfl ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJws trivial)
    fsteps_straight
    refine wp_ld_st_i64 20 st2.iters hm3St rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJep m3 hPostInit)
      (fun _ => by fsteps_straight; exact hJws trivial)
  fsteps_straight
  refine wp_ld_st_f64 3 st2.cert.rad_hi hm3St rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJep m3 hPostInit)
  clear hm3CfgSt hm3St
  -- `iv_is_finite(rad_hi)` is true -> snapshot `beta_prev`, reset `screen`, screen!
  fsteps_straight
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
      ∃ (bpWs : List (BitVec 64)) (scrBs : List (BitVec 8)),
        bpWs.length = psP.p.toNat ∧ scrBs.length = psP.p.toNat ∧
        (∀ k, k < j.toNat → bpWs.getD k 0#64 = sb2.betaWs.getD k 0#64) ∧
        CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st2
          { sb2 with betaPrevWs := bpWs, scrBs := scrBs } R RprobTail Rtail ml)
    (fun (j, ()) _ => psP.p.toNat - j.toNat)
    (fun J3 hJ3 => by
      fsteps_straight
      exact hJ3 (0#64, ()) m3 ⟨Nat.zero_le _, sb2.betaPrevWs, sb2.scrBs,
        hwf2.2.2.2.2.2.2.2.2.1, hwf2.2.2.1, fun _ hk => absurd hk (Nat.not_lt_zero _), hm3⟩)
    (fun J3 (j, ()) ml ⟨hjLe, bpWs, scrBs, hbpL, hscL, hbpEq, hml⟩ ih3 => ?_)
  let Rest3 : Mem 64 → Prop :=
    ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rst3 ⋆
      TailMem workPtr auxPtr ab R RprobTail Rtail
  have hmlO : (array64 stPtrWork (stWords st2) ⋆
      (array64 st2.pBeta sb2.betaWs ⋆
        (array64 st2.pBetaPrev bpWs ⋆ (array (t := i8) st2.pScreen scrBs ⋆ Rest3)))) ml := by
    rw [hSt3] at hml; exact sep_cfgSt_split3 ▸ hml
  clear hml
  have hsb2L : sb2.betaWs.length = psP.p.toNat := hwf2.1
  fsteps_straight
  refine wp_jnz_split (fun hjUlt => ?_) (fun hjNotUlt => ?_)
  · have hjLt : j.toNat < psP.p.toNat := ult_true_lt hjUlt
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt_dim hjLt hpM
    have hjB2 : j.toNat < sb2.betaWs.length := list_lt psP.p.toNat hsb2L hjLt
    have hjBp : j.toNat < bpWs.length := list_lt psP.p.toNat hbpL hjLt
    have hjSc : j.toNat < scrBs.length := list_lt psP.p.toNat hscL hjLt
    fsteps_straight
    refine wp_ld_st_i64 17 st2.pBetaPrev hmlO rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_i64 9 st2.pBeta hmlO rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_arr_f64_idx j
      (sep_lc (array64 stPtrWork _) (array64 st2.pBeta _) _ ▸ hmlO) rfl hjB2 ?_
    fsteps_straight
    have hmlBp : (array64 st2.pBetaPrev bpWs ⋆
        (array64 stPtrWork (stWords st2) ⋆
          (array64 st2.pBeta sb2.betaWs ⋆ (array (t := i8) st2.pScreen scrBs ⋆ Rest3)))) ml := by
      rw [sep_lc (array64 st2.pBeta _) (array64 st2.pBetaPrev _),
        sep_lc (array64 stPtrWork _) (array64 st2.pBetaPrev _)] at hmlO; exact hmlO
    refine wp_st_arr_f64_idx j hmlBp rfl hjBp fun ml1 hml1 => ?_
    fsteps_straight
    rw [sep_lc (array64 st2.pBetaPrev _), sep_lc (array64 st2.pBetaPrev _)] at hml1
    refine wp_ld_st_i64 11 st2.pScreen hml1 rfl (by decide) rfl ?_
    fsteps_straight
    have hmlSc : (array (t := i8) st2.pScreen scrBs ⋆
        (array64 stPtrWork (stWords st2) ⋆
          (array64 st2.pBeta sb2.betaWs ⋆
            (array64 st2.pBetaPrev (bpWs.set j.toNat (sb2.betaWs[j.toNat]'hjB2)) ⋆ Rest3))))
        ml1 := by
      rw [sep_lc (array64 st2.pBetaPrev _), sep_lc (array64 st2.pBeta _),
        sep_lc (array64 stPtrWork _)] at hml1; exact hml1
    refine wp_st_arr8_idx j hmlSc rfl hjSc fun ml2 hml2 => ?_
    fsteps_straight
    rw [sep_lc (array (t := i8) st2.pScreen _), sep_lc (array (t := i8) st2.pScreen _),
      sep_lc (array (t := i8) st2.pScreen _)] at hml2
    refine ih3 (j + 1#64, ()) ml2 (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨hj1.symm ▸ hjLt, bpWs.set j.toNat (sb2.betaWs[j.toNat]'hjB2), scrBs.set j.toNat 0#8,
        by simp [hbpL], by simp [hscL], ?_, ?_⟩
    · intro k hk; rw [hj1] at hk
      by_cases hkj : k = j.toNat
      · subst hkj
        rw [GrindCheckers.Common.getD_eq_getElem _ _ _ (by simp [hjBp]),
          List.getElem_set_self, GrindCheckers.Common.getD_eq_getElem sb2.betaWs _ _ hjB2]
      · have hkLt : k < j.toNat := nat_lt_of_lt_succ_ne hk hkj
        have hkL : k < bpWs.length := list_lt psP.p.toNat hbpL (Nat.lt_trans hkLt hjLt)
        rw [GrindCheckers.Common.getD_eq_getElem _ _ _ (by simp [hkL]),
          List.getElem_set_ne (Ne.symm hkj),
          ← GrindCheckers.Common.getD_eq_getElem _ _ _ hkL]
        exact hbpEq k hkLt
    · rw [hSt3]; exact sep_cfgSt_split3.symm ▸ hml2
  · have hjEqP : j.toNat = psP.p.toNat := eq_of_le_of_not_lt hjLe (ult_false_not_lt hjNotUlt)
    have hbpFull : bpWs = sb2.betaWs :=
      list_eq_of_getD (hbpL.trans hsb2L.symm) fun k hk => hbpEq k (hjEqP.symm ▸ hbpL ▸ hk)
    subst hbpFull
    let sb3 : VsolvBufs := { sb2 with betaPrevWs := sb2.betaWs, scrBs := scrBs }
    have hml3 : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
        st2 sb3 R RprobTail Rtail ml := by
      rw [hSt3]; exact sep_cfgSt_split3.symm ▸ hmlO
    fsteps_straight
    refine wp_ld_st_i64 10 st2.pTheta hmlO rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_i64 13 st2.pColNormHi hmlO rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_i64 11 st2.pScreen hmlO rfl (by decide) rfl ?_
    fsteps_straight
    clear hmlO
    obtain ⟨Rscr, hScr⟩ := vsolv_split_screen stPtrWork st2 sb3
    have hmScr : (ProbMem probPtrWork psP pbP ⋆ array64 st2.pTheta sb3.thetaWs ⋆
        array64 st2.pColNormHi sb3.cnhWs ⋆ array (t := i8) st2.pScreen sb3.scrBs ⋆
        BwenCertOutMem stPtrWork st2.cert ⋆ (Rscr ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
          TailMem workPtr auxPtr ab R RprobTail Rtail)) ml := by
      rw [hScr sb3.scrBs st2.cert] at hml3; exact sep_cfgSt_4 ▸ hml3
    refine head_wp_call
      (vs := (probPtrWork, st2.pTheta, st2.pColNormHi, st2.pScreen, stPtrWork, ())) rfl
      (hScreen (probPtrWork, st2.pTheta, st2.pColNormHi, st2.pScreen, stPtrWork, ()) ml _ X
        ⟨psP, pbP, P, sb3.thetaWs, sb3.cnhWs, sb3.scrBs, st2.cert, _, hmScr,
          hVal, by rw [hwf2.2.1, hPn], by rw [hwf2.2.2.2.2.1, hPp], by rw [hscL, hPp],
          fun cnt scrBs4 out3 m4 hsc4L hDlo3 hPhi3 hGap3 _ _ _ _ hm4 _ => ?_⟩)
    let st3 : BwenVsolvStateStruct := { st2 with cert := out3 }
    let sb4 : VsolvBufs := { sb3 with scrBs := scrBs4 }
    have hwf4 : VsolvBufsWf P.n P.p P.ng st3 sb4 := by
      rcases hwf2 with ⟨h1, h2, _, h4, h5, h6, h7, h8, _, h10, h11⟩
      rw [hPn, hPp, hPng] at *
      exact ⟨h1, h2, hsc4L, h4, h5, h6, h7, h8, h1, h10, h11⟩
    have hm4P : (ProbMem probPtrWork psP pbP ⋆ VsolvStateMem stPtrWork st3 sb4 ⋆
        (BwenVsolvCfgMem cfgPtrWork cfgW ⋆
          TailMem workPtr auxPtr ab R RprobTail Rtail)) m4 := by
      have hm4C : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
          st3 sb4 R RprobTail Rtail m4 := by
        rw [hScr scrBs4 out3]; exact sep_cfgSt_4.symm ▸ hm4
      exact sep_pins_to_cfgSt.symm ▸ hm4C
    clear hm4
    fsteps_straight
    refine wp_join_group
      (fun (_ : Tup Val [i64]) m =>
        PostSolveInvGen workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab
          psP pbP cfgW R RprobTail Rtail Conv true m)
      (fun _ _ m1 h1 => by fsteps_straight; exact hJep m1 h1)
      (fun Js1 hJs1 => ?_)
    fsteps_straight
    refine head_wp_call (vs := (probPtrWork, stPtrWork, ())) rfl
      (hPins (probPtrWork, stPtrWork, ()) m4 _ X
        ⟨psP, pbP, P, st3, sb4, _, hm4P, hVal, hwf4,
          fun ch sb5 m5 _ _ _ _ _ _ hbp5 _ _ hChEq hwf5 hm5 => ?_⟩)
    have hwf5P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st3 sb5 := by
      rwa [hPn, hPp, hPng]
    have hm5C : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
        st3 sb5 R RprobTail Rtail m5 := sep_pins_to_cfgSt ▸ hm5
    cases ch
    · have hb5E : sb5.betaWs = sb2.betaWs := hChEq rfl
      fsteps_straight
      refine wp_jnz_f rfl ?_
      fsteps_straight
      refine hJs1 (j, ()) m5 ⟨st3, sb5, hptrs2, hwf5P, sep_cfgSt_to_post ▸ hm5C, ?_, ?_⟩
      · intro _; refine ⟨P, hVal, ?_⟩
        dsimp only [st3]; rw [hb5E, hDlo3, hPhi3, hGap3]; exact hwCore
      · intro hcfgNe P' hVal'; rw [hb5E]; exact hconv2 hcfgNe P' hVal'
    obtain ⟨_, hm5Rd⟩ := vsolv_open_st_cfg_rd hm5
    have hm5St := sep_pull2 ▸ hm5Rd
    fsteps_straight
    refine wp_jnz_t rfl ?_
    fsteps_straight
    refine wp_ld_st_f64 0 st3.cert.D_lo hm5St (by simp) (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_f64 1 st3.cert.P_hi hm5St rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_f64 2 st3.cert.gap_hi hm5St rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_f64 3 st3.cert.rad_hi hm5St rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_i64 6 st3.cert.certified hm5St rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_i64 8 st3.cert.errCode hm5St rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_join_group
      (fun (_ : Tup Val [i64]) m =>
        PostSolveInvGen workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab
          psP pbP cfgW R RprobTail Rtail Conv true m)
      (fun _ ⟨j2, ⟨⟩⟩ m2 h2 => by fsteps_straight; exact hJs1 (j2, ()) m2 h2)
      (fun Js2 hJs2 => ?_)
    fsteps_straight
    refine wp_ld_st_i64 9 st3.pBeta hm5St rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_ld_st_i64 10 st3.pTheta hm5St rfl (by decide) rfl ?_
    fsteps_straight
    refine ⟨cfgW.tol, loadVal_cell (t := f64) (by decide) (sep_assoc3 ▸ hm5Rd), ?_⟩
    fsteps_straight
    refine wp_ld_st_i64 16 st3.pWork2n hm5St rfl (by decide) rfl ?_
    fsteps_straight
    clear hm5Rd hm5St
    obtain ⟨Rcc1, hCc1⟩ := vsolv_split_checkVal stPtrWork st3 sb5
    have hm5CC : (ProbMem probPtrWork psP pbP ⋆ array64 st3.pBeta sb5.betaWs ⋆
        array64 st3.pTheta sb5.thetaWs ⋆ array64 st3.pWork2n sb5.w2nWs ⋆
        BwenCertOutMem stPtrWork st3.cert ⋆ (Rcc1 ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
          TailMem workPtr auxPtr ab R RprobTail Rtail)) m5 := by
      rw [hCc1 sb5.w2nWs st3.cert] at hm5C; exact sep_cfgSt_4 ▸ hm5C
    refine head_wp_call
      (vs := (probPtrWork, st3.pBeta, st3.pTheta, cfgW.tol, st3.pWork2n, stPtrWork, ())) rfl
      (hCheckVal (probPtrWork, st3.pBeta, st3.pTheta, cfgW.tol, st3.pWork2n, stPtrWork, ()) m5
        _ X ⟨psP, pbP, P, sb5.betaWs, sb5.thetaWs, sb5.w2nWs, st3.cert, _, hm5CC,
          hVal, hwf5.1, hwf5.2.1, hwf5.2.2.2.2.2.2.2.1,
          fun okC1 w2n1 out4 m6 hw2n1L hm6 hokC1 => ?_⟩)
    let st4 : BwenVsolvStateStruct := { st3 with cert := out4 }
    let sb6 : VsolvBufs := { sb5 with w2nWs := w2n1 }
    have hwf6 : VsolvBufsWf P.n P.p P.ng st4 sb6 :=
      ⟨hwf5.1, hwf5.2.1, hwf5.2.2.1, hwf5.2.2.2.1, hwf5.2.2.2.2.1,
       hwf5.2.2.2.2.2.1, hwf5.2.2.2.2.2.2.1, hw2n1L,
       hwf5.2.2.2.2.2.2.2.2.1, hwf5.2.2.2.2.2.2.2.2.2.1, hwf5.2.2.2.2.2.2.2.2.2.2⟩
    have hm6P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
        st4 sb6 R RprobTail Rtail m6 := by
      rw [hCc1 w2n1 out4]; exact sep_cfgSt_4.symm ▸ hm6
    clear hm6
    cases okC1
    · fsteps_straight
      refine wp_jnz_f rfl ?_
      have hwCore3 : UnifiedCertWitness P sb2.betaWs cfgW.tol
          out3.D_lo out3.P_hi out3.gap_hi := by
        rw [hDlo3, hPhi3, hGap3]; exact hwCore
      exact pin_fallback_wp_gen hRefr hRescale hCheckVal
        (PostSolveInvGen workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
          R RprobTail Rtail Conv true)
        hVal (st4 := st4) hptrs2 hwf6 hbp5 hwf2.1 hnM hpM hm6P
        (fun stR sbR _ hptrsR hwfRP _ hmR hwR =>
          ⟨stR, sbR, hptrsR, hwfRP, sep_cfgSt_to_post ▸ hmR,
            fun _ => ⟨P, hVal, hwR⟩, fun _ => hConvCert sbR.betaWs _ _ _ hwR⟩)
        (fun stFin sbFin _ hptrsR hwfFin hbE _ hD hP hG hmFin =>
          ⟨stFin, sbFin, hptrsR, hwfFin, sep_cfgSt_to_post ▸ hmFin,
            fun _ => ⟨P, hVal, hbE ▸ hD ▸ hP ▸ hG ▸ hwCore3⟩, fun hne => hbE ▸ hconv2 hne⟩)
        (Js2 := (Js2, ())) fun j' m' h' => hJs2 (j', ()) m' h'
    · fsteps_straight
      refine wp_jnz_t rfl ?_
      fsteps_straight
      have hwC1 := (hokC1 rfl).2.2.2.2.2
      have hwf6P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st4 sb6 := by
        rwa [hPn, hPp, hPng]
      exact hJs2 (j, ()) m6 ⟨st4, sb6, hptrs2, hwf6P, sep_cfgSt_to_post ▸ hm6P,
        fun _ => ⟨P, hVal, hwC1⟩, fun _ => hConvCert sb6.betaWs _ _ _ hwC1⟩

public theorem post_solve_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr auxPtr workPtr probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {ab : List UInt8} {pws : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {st2 : BwenVsolvStateStruct} {sb2 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {fc : Bool} {m3 : Mem 64}
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2)
    (hwf2 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2)
    (hm3 : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st2 sb2
      R RprobTail Rtail m3)
    (hok2 : fc = true →
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P sb2.betaWs cfgW.tol st2.cert.D_lo st2.cert.P_hi st2.cert.gap_hi)
    (hconv2 : cfgPtrWork ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb psP pbP P →
      Tier1SolveConverges P cfgW.tol (bwenVsolvMaxItersEff cfgW) sb2.betaWs)
    (hEpQ : ∀ mEp, PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
      R RprobTail Rtail fc mEp →
      wp Γ Q X (epilogueSub workPtr psP.n psP.p stPtrWork fc) mEp) :
    wp Γ Q X (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork fc) m3 :=
  post_solve_core_wp_gen hScreen hPins hCheckVal hRefr hRescale Tier1SolveConverges
    (fun hV hw => tier1SolveConverges_of_cert_validated hV hw)
    hLayout hnM hpM hptrs2 hwf2 hm3 hok2 hconv2 hEpQ

private theorem post_solve_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (_hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {st2 : BwenVsolvStateStruct} {sb2 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {fc : Bool} {m3 : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2)
    (hwf2 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2)
    (hm3 : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st2 sb2
      R RprobTail Rtail m3)
    (hok2 : fc = true →
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P sb2.betaWs cfgW.tol st2.cert.D_lo st2.cert.P_hi st2.cert.gap_hi)
    (hconv2 : cfgPtrWork ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb psP pbP P →
      Tier1SolveConverges P cfgW.tol (bwenVsolvMaxItersEff cfgW) sb2.betaWs) :
    wp Γ Q X (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork fc) m3 :=
  post_solve_core_wp hScreen hPins hCheckVal hRefr hRescale hLayout hnM hpM hptrs2 hwf2 hm3
    hok2 hconv2 fun _ hEp =>
      epilogue_wp hQ hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW hPtrs hFromProbP hRevStateP hEp

/-! ## 4. Post-Init & Post-Parse WP (`post_init_wp_cont`, `post_parse_init_wp`, `post_parse_wp*`) -/

public theorem post_init_wp_cont {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr auxPtr alen workPtr probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab : List UInt8} {pws aws : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg3 : BwenVsolvCfgStruct}
    {st1 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m2 : Mem 64}
    (hpwsB : bytes64 pws = pb)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hCfg3 : CfgAfterAuxFull aws psP.p.toNat cfg3)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hwf0 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sb0)
    (hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
      array64 auxPtr aws ⋆ OpaqueFrame (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R)) m2)
    (hCoreK : ∀ (cfgW : BwenVsolvCfgStruct) (sbW : VsolvBufs) (mWS : Mem 64),
      CfgAfterAuxFull aws psP.p.toNat cfgW →
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW →
      CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st1 sbW
        R RprobTail Rtail mWS →
      Γ "bwen_vsolv_solve_core" [i64, i64, i64] [.bool]
        (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS
        (fun rets m3 => wp Γ Q X
          (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork rets.1) m3) X) :
    wp Γ Q X (postInitSub auxPtr alen workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork) m2 := by
  change wp Γ Q X (postInitSlice auxPtr alen psP.n psP.p probPtrWork cfgPtrWork stPtrWork
    (fun fc => postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork fc)) m2
  unfold postInitSlice
  let Rws : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R
  fsteps_straight
  refine wp_join0
    (fun m => ∃ (cfgW : BwenVsolvCfgStruct) (sbW : VsolvBufs),
      CfgAfterAuxFull aws psP.p.toNat cfgW ∧
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW ∧
      (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
        array64 auxPtr aws ⋆ OpaqueFrame Rws) m)
    (fun _ mWS ⟨cfgW, sbW, hCfgW, hwfW, hmWS⟩ => ?_) (fun _Jws hJws => ?_)
  · unfold OpaqueFrame Rws at hmWS
    have hmCore : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st1 sbW
        R RprobTail Rtail mWS := by
      rw [← hAuxArrEq] at hmWS
      have hm1 : ((bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ emp) ⋆
          (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
            array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mWS :=
        sep_init_to_core ▸ hmWS
      exact sep_core_from_prob ▸ sep_mono (fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0)) hm1
    clear hmWS
    fsteps_straight
    exact head_wp_call (vs := (probPtrWork, cfgPtrWork, stPtrWork, ())) rfl
      (hCoreK cfgW sbW mWS hCfgW hwfW hmCore)
  · fsteps_straight
    refine wp_jnz_split (fun hgePB => ?_) (fun _ => by
      fsteps_straight; exact hJws m2 ⟨cfg3, sb0, hCfg3, hwf0, hm2S⟩)
    have hgeP : 24 + psP.p.toNat * 8 ≤ alen.toNat :=
      nat_add24_mul8_toNat hpM ▸ ule_true_le hgePB
    have hfit3p : 3 + psP.p.toNat ≤ aws.length := aux_len_ge_3p hAlenAws hgeP
    have hCfgW1 : CfgAfterAuxFull aws psP.p.toNat { cfg3 with warmStart := 1#32 } :=
      ⟨hCfg3.1, hCfg3.2.1, hCfg3.2.2.1, fun hlt => absurd hlt (Nat.not_lt.mpr hfit3p)⟩
    have hCfgW2 : CfgAfterAuxFull aws psP.p.toNat { cfg3 with warmStart := 2#32 } :=
      ⟨hCfg3.1, hCfg3.2.1, hCfg3.2.2.1, fun hlt => absurd hlt (Nat.not_lt.mpr hfit3p)⟩
    have hSpAux1 := aux_split_3p auxPtr aws psP.p.toNat hfit3p
    let cfgW1 : BwenVsolvCfgStruct := { cfg3 with warmStart := 1#32 }
    have hm2S' : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆
        (VsolvStateMem stPtrWork st1 sb0 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rws)) m2 :=
      sep_assoc4 ▸ hm2S
    fsteps_straight
    refine wp_cfg_st_warmStart hm2S' rfl fun m2a hm2a => ?_
    fsteps_straight
    refine wp_loop_inv (ts := [i64])
      (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
        ∃ betaWsL : List (BitVec 64), betaWsL.length = psP.p.toNat ∧
          (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
            VsolvStateMem stPtrWork st1 { sb0 with betaWs := betaWsL } ⋆
            array64 auxPtr aws ⋆ OpaqueFrame Rws) ml)
      (fun (j, ()) _ => psP.p.toNat - j.toNat)
      (fun J1 hJ1 => by
        fsteps_straight
        exact hJ1 (0#64, ()) m2a ⟨Nat.zero_le _, sb0.betaWs, hwf0.1, sep_assoc4.symm ▸ hm2a⟩)
      (fun J1 (j, ()) ml ⟨hjLe, betaWsL, hbL, hml⟩ ih1 => ?_)
    obtain ⟨RstB, hStB⟩ := vsolv_split_beta stPtrWork st1 sb0
    let AuxRest1 : Mem 64 → Prop :=
      array64 auxPtr (aws.take 3) ⋆
        array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat))) (aws.drop (3 + psP.p.toNat))
    let Rest1 : Mem 64 → Prop :=
      BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆ OpaqueFrame RstB ⋆ AuxRest1 ⋆ OpaqueFrame Rws
    have hmlO : (array64 stPtrWork (stWords st1) ⋆
        (array64 st1.pBeta betaWsL ⋆
          (array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆ Rest1))) ml := by
      rw [hStB, hSpAux1] at hml; exact sep_init_pack ▸ hml
    clear hml
    have hAuxL : ((aws.drop 3).take psP.p.toNat).length = psP.p.toNat := take_drop_len hfit3p
    fsteps_straight
    refine wp_jnz_split (fun hjUlt => ?_) (fun _ => ?_)
    · have hjLt : j.toNat < psP.p.toNat := ult_true_lt hjUlt
      have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt_dim hjLt hpM
      have hjAux : j.toNat < ((aws.drop 3).take psP.p.toNat).length :=
        list_lt psP.p.toNat hAuxL hjLt
      have hjBL : j.toNat < betaWsL.length := list_lt psP.p.toNat hbL hjLt
      fsteps_straight
      refine wp_ld_st_i64 9 st1.pBeta hmlO rfl (by decide) rfl ?_
      fsteps_straight
      have hmlAux : (array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆
          (array64 stPtrWork (stWords st1) ⋆ (array64 st1.pBeta betaWsL ⋆ Rest1))) ml := by
        rw [sep_lc (array64 st1.pBeta _) (array64 (auxPtr + 24#64) _),
          sep_lc (array64 stPtrWork _) (array64 (auxPtr + 24#64) _)] at hmlO; exact hmlO
      refine wp_ld_arr_f64_idx j hmlAux (by simp [BitVec.add_assoc]) hjAux ?_
      fsteps_straight
      refine wp_st_arr_f64_idx j
        (sep_lc (array64 stPtrWork _) (array64 st1.pBeta _) _ ▸ hmlO) rfl hjBL
        fun ml' hml' => ?_
      fsteps_straight
      rw [sep_lc (array64 st1.pBeta _)] at hml'
      refine ih1 (j + 1#64, ()) ml' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        ⟨hj1.symm ▸ hjLt, betaWsL.set j.toNat (((aws.drop 3).take psP.p.toNat)[j.toNat]'hjAux),
          by simp [hbL], ?_⟩
      rw [hStB, hSpAux1]; exact sep_init_pack.symm ▸ hml'
    · let sbW1 : VsolvBufs := { sb0 with betaWs := betaWsL }
      have hwfW1 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW1 :=
        ⟨hbL, hwf0.2.1, hwf0.2.2.1, hwf0.2.2.2.1, hwf0.2.2.2.2.1,
         hwf0.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.1,
         hwf0.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.2⟩
      have hmlB : (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
          VsolvStateMem stPtrWork st1 sbW1 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rws) ml := by
        rw [hStB, hSpAux1]; exact sep_init_pack.symm ▸ hmlO
      clear hmlO
      fsteps_straight
      refine wp_join0
        (fun m => ∃ (cfgW : BwenVsolvCfgStruct) (sbW : VsolvBufs),
          CfgAfterAuxFull aws psP.p.toNat cfgW ∧
          VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW ∧
          (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
            array64 auxPtr aws ⋆ OpaqueFrame Rws) m)
        (fun _ m' h' => by fsteps_straight; exact hJws m' h')
        (fun _J2 hJ2 => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hgeNB => ?_) (fun _ => by
        fsteps_straight; exact hJ2 ml ⟨cfgW1, sbW1, hCfgW1, hwfW1, hmlB⟩)
      have hgeN : 24 + psP.p.toNat * 8 + psP.n.toNat * 8 ≤ alen.toNat :=
        nat_add24_p_n_mul8_toNat hpM hnM ▸ ule_true_le hgeNB
      have hfit3pn : 3 + psP.p.toNat + psP.n.toNat ≤ aws.length := aux_len_ge_3pn hAlenAws hgeN
      have hSpAux2 := aux_split_3pn auxPtr aws psP.p.toNat psP.n.toNat hfit3pn
      let cfgW2 : BwenVsolvCfgStruct := { cfgW1 with warmStart := 2#32 }
      fsteps_straight
      refine wp_cfg_st_warmStart (sep_assoc4 ▸ hmlB) rfl fun mlB2 hmlB2 => ?_
      fsteps_straight
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml2 => i.toNat ≤ psP.n.toNat ∧
          ∃ thWsL : List (BitVec 64), thWsL.length = psP.n.toNat ∧
            (BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆
              VsolvStateMem stPtrWork st1 { sbW1 with thetaWs := thWsL } ⋆
              array64 auxPtr aws ⋆ OpaqueFrame Rws) ml2)
        (fun (i, ()) _ => psP.n.toNat - i.toNat)
        (fun J2 hJ2' => by
          fsteps_straight
          exact hJ2' (0#64, ()) mlB2 ⟨Nat.zero_le _, sbW1.thetaWs, hwfW1.2.1,
            sep_assoc4.symm ▸ hmlB2⟩)
        (fun J2 (i, ()) ml2 ⟨hiLe, thWsL, hthL, hml2⟩ ih2 => ?_)
      obtain ⟨RstT, hStT⟩ := vsolv_split_theta stPtrWork st1 sbW1
      let AuxRest2 : Mem 64 → Prop :=
        array64 auxPtr (aws.take (3 + psP.p.toNat)) ⋆
          array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat + psP.n.toNat)))
            (aws.drop (3 + psP.p.toNat + psP.n.toNat))
      let Rest2 : Mem 64 → Prop :=
        BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆ OpaqueFrame RstT ⋆ AuxRest2 ⋆ OpaqueFrame Rws
      have hml2O : (array64 stPtrWork (stWords st1) ⋆
          (array64 st1.pTheta thWsL ⋆
            (array64 (auxPtr + 24#64 + psP.p * 8#64)
              ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat) ⋆ Rest2))) ml2 := by
        rw [hStT, hSpAux2] at hml2
        rw [aux_theta_base_eq auxPtr psP.p hpM]
        exact sep_init_pack ▸ hml2
      clear hml2
      have hAuxL2 : ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat).length = psP.n.toNat :=
        take_drop_len hfit3pn
      fsteps_straight
      refine wp_jnz_split (fun hiUlt => ?_) (fun _ => ?_)
      · have hiLt : i.toNat < psP.n.toNat := ult_true_lt hiUlt
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt_dim hiLt hnM
        have hiAux : i.toNat < ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat).length :=
          list_lt psP.n.toNat hAuxL2 hiLt
        have hiTh : i.toNat < thWsL.length := list_lt psP.n.toNat hthL hiLt
        fsteps_straight
        refine wp_ld_st_i64 10 st1.pTheta hml2O rfl (by decide) rfl ?_
        fsteps_straight
        have hmlAux : (array64 (auxPtr + 24#64 + psP.p * 8#64)
            ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat) ⋆
            (array64 stPtrWork (stWords st1) ⋆ (array64 st1.pTheta thWsL ⋆ Rest2))) ml2 := by
          rw [sep_lc (array64 st1.pTheta _) (array64 (auxPtr + 24#64 + psP.p * 8#64) _),
            sep_lc (array64 stPtrWork _) (array64 (auxPtr + 24#64 + psP.p * 8#64) _)] at hml2O
          exact hml2O
        refine wp_ld_arr_f64_idx i hmlAux (by simp [BitVec.add_assoc]) hiAux ?_
        fsteps_straight
        refine wp_st_arr_f64_idx i
          (sep_lc (array64 stPtrWork _) (array64 st1.pTheta _) _ ▸ hml2O) rfl hiTh
          fun ml2' hml2' => ?_
        fsteps_straight
        rw [sep_lc (array64 st1.pTheta _)] at hml2'
        refine ih2 (i + 1#64, ()) ml2' (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
          ⟨hi1.symm ▸ hiLt, thWsL.set i.toNat
            (((aws.drop (3 + psP.p.toNat)).take psP.n.toNat)[i.toNat]'hiAux),
            by simp [hthL], ?_⟩
        rw [hStT, hSpAux2, ← aux_theta_base_eq auxPtr psP.p hpM]
        exact sep_init_pack.symm ▸ hml2'
      · fsteps_straight
        let sbW2 : VsolvBufs := { sbW1 with thetaWs := thWsL }
        have hwfW2 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW2 :=
          ⟨hwfW1.1, hthL, hwfW1.2.2.1, hwfW1.2.2.2.1, hwfW1.2.2.2.2.1, hwfW1.2.2.2.2.2.1,
           hwfW1.2.2.2.2.2.2.1, hwfW1.2.2.2.2.2.2.2.1, hwfW1.2.2.2.2.2.2.2.2.1,
           hwfW1.2.2.2.2.2.2.2.2.2.1, hwfW1.2.2.2.2.2.2.2.2.2.2⟩
        refine hJ2 ml2 ⟨cfgW2, sbW2, hCfgW2, hwfW2, ?_⟩
        rw [hStT, hSpAux2, ← aux_theta_base_eq auxPtr psP.p hpM]
        exact sep_init_pack.symm ▸ hml2O

private theorem post_parse_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg3 : BwenVsolvCfgStruct}
    {st0 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {mJ24 : Mem 64}
    (hRet0 : Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwl : wlen.toNat = wb.length) (hwAl : (wlen &&& 7#64) = 0#64)
    (hwwsZ8 : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb)
    (hn1 : 1 ≤ psP.n.toNat) (hnM : psP.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ psP.p.toNat) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hngP : psP.nGroups.toNat ≤ psP.p.toNat)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hCfg3 : CfgAfterAuxFull aws psP.p.toNat cfg3)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64)
    (hwf0 : ∀ st : BwenVsolvStateStruct,
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hSlabRevRaw : SlabRevRawHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hmInit : (BwenProbMem probPtrWork psP ⋆ BwenVsolvStateMem stPtrWork st0 ⋆
      (bytes probPtr pb ⋆ array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg3 ⋆
        VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
        array64 auxPtr aws ⋆ R)) mJ24)
    (hCoreK : ∀ (cfgW : BwenVsolvCfgStruct) (st1 : BwenVsolvStateStruct) (sbW : VsolvBufs)
      (mWS : Mem 64),
      stPtrWork ≠ 0#64 → CfgAfterAuxFull aws psP.p.toNat cfgW →
      VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 →
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW →
      CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st1 sbW
        R RprobTail Rtail mWS →
      Γ "bwen_vsolv_solve_core" [i64, i64, i64] [.bool]
        (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS
        (fun rets m3 => wp Γ Q X
          (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork rets.1) m3) X) :
    wp Γ Q X (postParseInitSub auxPtr alen workPtr wlen psP.n psP.p
      probPtrWork cfgPtrWork stPtrWork) mJ24 := by
  change wp Γ Q X (postParseInitSlice workPtr wlen probPtrWork stPtrWork
    (postInitSub auxPtr alen workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork)) mJ24
  unfold postParseInitSlice
  fsteps_straight
  by_cases hst0 : stPtrWork = 0#64
  · refine head_wp_call (vs := (probPtrWork, workPtr, wlen, stPtrWork, ())) rfl
      (hInit (probPtrWork, workPtr, wlen, stPtrWork, ()) mJ24 _ X
        ⟨fun _ => ?_, fun _ h => absurd hst0 h⟩)
    fsteps_straight
    refine wp_jnz_f rfl ?_
    fsteps_straight
    refine rejoin_slab_ret0_gen hRet0 hwwsZ8 (hwf0 st0) hSlabRevRaw
      (by rw [← hAuxArrEq, hPtrs.1, hPtrs.2.1, hPtrs.2.2] at hmInit
          exact sep_init_ret0 ▸ hmInit)
      fun hwNW _ _ _ _ _ _ _ _ _ =>
        (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hneedP hwNW).2.2 (hPtrs.2.2 ▸ hst0)
  refine head_wp_call (vs := (probPtrWork, workPtr, wlen, stPtrWork, ())) rfl
    (hInit (probPtrWork, workPtr, wlen, stPtrWork, ()) mJ24 _ X
      ⟨fun h => by rcases h with h | h <;> contradiction,
       fun _ _ => ⟨psP, st0, _, hmInit, fun okI st1 m2 hm2 hCompI hokI => ?_⟩⟩)
  cases okI
  · exact absurd (hCompI hwAl hn1 hnM hp1 hpM hngP (hwl.symm ▸ hneedP)) Bool.false_ne_true
  have hptrs1 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 :=
    vsolvPtrsAt_of_initLayout (hokI rfl).2.2.2.2.2.2.2
  have hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
      array64 auxPtr aws ⋆ OpaqueFrame (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R)) m2 := by
    rw [vsolvStateMem_eq_of_ptrs hptrs1]; unfold OpaqueFrame
    exact sep_init_post ▸ hm2
  clear hm2
  fsteps_straight
  refine wp_jnz_t rfl ?_
  exact post_init_wp_cont hpwsB hnM hpM hAlenAws hAuxArrEq hCfg3 hToProb (hwf0 st1) hm2S
    (fun cfgW sbW mWS hCfgW hwfW hmCore =>
      hCoreK cfgW st1 sbW mWS hst0 hCfgW hptrs1 hwfW hmCore)

public theorem post_parse_wp_cont {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg0 : BwenVsolvCfgStruct}
    {st0 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m1 : Mem 64}
    (hRet0 : Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwl : wlen.toNat = wb.length) (hwAl : (wlen &&& 7#64) = 0#64)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb)
    (hn1 : 1 ≤ psP.n.toNat) (hnM : psP.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ psP.p.toNat) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hngP : psP.nGroups.toNat ≤ psP.p.toNat)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64)
    (hwf0 : ∀ st : BwenVsolvStateStruct,
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hSlabRevRaw : SlabRevRawHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hm1 : (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
      (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
        BwenVsolvStateMem stPtrWork st0 ⋆
        VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
        bytes auxPtr ab ⋆ R)) m1)
    (hCoreK : ∀ (cfgW : BwenVsolvCfgStruct) (st1 : BwenVsolvStateStruct) (sbW : VsolvBufs)
      (mWS : Mem 64),
      stPtrWork ≠ 0#64 →
      CfgAfterAuxFull aws psP.p.toNat cfgW →
      VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 →
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW →
      CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st1 sbW
        R RprobTail Rtail mWS →
      Γ "bwen_vsolv_solve_core" [i64, i64, i64] [.bool]
        (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS
        (fun rets m3 => wp Γ Q X
          (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork rets.1) m3) X) :
    wp Γ Q X (postParseSub auxPtr alen workPtr wlen psP.n psP.p probPtrWork cfgPtrWork stPtrWork)
      m1 := by
  change wp Γ Q X (postParseHeadSlice auxPtr alen cfgPtrWork
    (postParseInitSub auxPtr alen workPtr wlen psP.n psP.p probPtrWork cfgPtrWork stPtrWork)) m1
  unfold postParseHeadSlice
  let Rblk6 : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆
    BwenVsolvStateMem stPtrWork st0 ⋆
    VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆ R
  have hmB6 : (BwenVsolvCfgMem cfgPtrWork cfg0 ⋆ (array64 auxPtr aws ⋆ OpaqueFrame Rblk6)) m1 := by
    rw [hAuxArrEq] at hm1; unfold OpaqueFrame Rblk6; exact sep_parse_b6 ▸ hm1
  clear hm1
  fsteps_straight
  refine wp_cfg_st_tol hmB6 rfl fun m1a hm1a => ?_
  fsteps_straight
  refine wp_cfg_st_maxIters hm1a rfl fun m1b hm1b => ?_
  fsteps_straight
  refine wp_cfg_st_enableScreen hm1b rfl fun m1c hm1c => ?_
  fsteps_straight
  refine wp_cfg_st_checkFreq hm1c rfl fun m1d hm1d => ?_
  fsteps_straight
  refine wp_cfg_st_warmStart hm1d rfl fun m1e hm1e => ?_
  fsteps_straight
  refine wp_cfg_st_reserved hm1e rfl fun m1f hm1f => ?_
  let cfgDef : BwenVsolvCfgStruct := ⟨vsolvDefaultTolBits, 5000#64, 1#32, 10#32, 0#32, 0#32⟩
  have hm1f' : (BwenVsolvCfgMem cfgPtrWork cfgDef ⋆
      (array64 auxPtr aws ⋆ OpaqueFrame Rblk6)) m1f := hm1f
  clear hm1f hm1e hm1d hm1c hm1b hm1a hmB6
  fsteps_straight
  refine wp_join0
    (fun m => ∃ cfg1 : BwenVsolvCfgStruct, cfg1.tol = vsolvEffTolBits aws ∧
      cfg1.maxIters = 5000#64 ∧ cfg1.warmStart = 0#32 ∧
      (BwenVsolvCfgMem cfgPtrWork cfg1 ⋆ (array64 auxPtr aws ⋆ OpaqueFrame Rblk6)) m)
    (fun _ mJ8 ⟨cfg1, htol1, hmax1, hws1, hmJ8⟩ => ?_) (fun _J8 hJ8 => ?_)
  rotate_left 1
  · fsteps_straight
    refine wp_jnz_split (fun hge8B => ?_) (fun hlt8B => ?_)
    · have hge8 : 8 ≤ alen.toNat := ule_true_le hge8B
      have h1 : 1 ≤ aws.length := mul8_le_iff (hAlenAws ▸ hge8)
      fsteps_straight
      refine wp_ld_arr_f64 0 (aws[0]'h1) (sep_lc (BwenVsolvCfgMem cfgPtrWork _) _ _ ▸ hm1f')
        (by simp) h1 rfl ?_
      fsteps_straight
      refine wp_cfg_st_tol hm1f' rfl fun m8 hm8 => ?_
      fsteps_straight
      exact hJ8 m8 ⟨{ cfgDef with tol := aws[0]'h1 },
        (GrindCheckers.Common.getD_eq_getElem aws 0 0#64 h1).symm ▸ vsolv_eff_tol_ge8 h1,
        rfl, rfl, hm8⟩
    · have hlt8 : alen.toNat < 8 := ule_false_lt hlt8B
      have h0 : aws.length = 0 := Nat.lt_one_iff.mp (mul8_lt_iff (hAlenAws ▸ hlt8))
      fsteps_straight
      exact hJ8 m1f ⟨cfgDef, vsolv_eff_tol_lt8 h0, rfl, rfl, hm1f'⟩
  fsteps_straight
  refine wp_join0
    (fun m => ∃ cfg2 : BwenVsolvCfgStruct, CfgAfterAux aws cfg2 ∧ cfg2.warmStart = 0#32 ∧
      (BwenVsolvCfgMem cfgPtrWork cfg2 ⋆ (array64 auxPtr aws ⋆ OpaqueFrame Rblk6)) m)
    (fun _ mJ16 ⟨cfg2, hCfg2, hws2, hmJ16⟩ => ?_) (fun _J16 hJ16 => ?_)
  rotate_left 1
  · fsteps_straight
    refine wp_jnz_split (fun hge16B => ?_) (fun hlt16B => ?_)
    · have hge16 : 16 ≤ alen.toNat := ule_true_le hge16B
      have h2 : 2 ≤ aws.length := mul8_le_iff (hAlenAws ▸ hge16)
      have h1lt : 1 < aws.length := Nat.lt_of_lt_of_le (by decide) h2
      have h1E : aws[1]'h1lt = aws.getD 1 0#64 :=
        (GrindCheckers.Common.getD_eq_getElem aws 1 0#64 h1lt).symm
      fsteps_straight
      refine wp_ld_arr_i64 1 (aws[1]'h1lt) (sep_lc (BwenVsolvCfgMem cfgPtrWork _) _ _ ▸ hmJ8)
        (by simp) h1lt rfl ?_
      fsteps_straight
      refine wp_group_unit fun _ _ => ?_
      fsteps_straight
      refine wp_jnz_split (fun hposB => ?_) (fun hzeroB => ?_)
      · have hpos : (0#64 : BitVec 64) < aws.getD 1 0#64 := by
          rw [← h1E, BitVec.lt_def]; exact ult_true_lt hposB
        fsteps_straight
        refine wp_cfg_st_maxIters hmJ8 rfl fun m16 hm16 => ?_
        fsteps_straight
        exact hJ16 m16 ⟨{ cfg1 with maxIters := aws[1]'h1lt },
          ⟨htol1, vsolv_eff_max_ge16_pos _ h2 hpos h1E⟩, hws1, hm16⟩
      · have h0 : aws.getD 1 0#64 = 0#64 := by
          rw [← h1E]
          exact BitVec.eq_of_toNat_eq
            (Nat.eq_zero_of_le_zero (Nat.not_lt.mp (ult_false_not_lt hzeroB)))
        fsteps_straight
        exact hJ16 mJ8 ⟨cfg1, ⟨htol1, vsolv_eff_max_ge16_zero cfg1 h2 h0 hmax1⟩, hws1, hmJ8⟩
    · have hlt16 : alen.toNat < 16 := ule_false_lt hlt16B
      have hlt2 : aws.length < 2 := mul8_lt_iff (hAlenAws ▸ hlt16)
      fsteps_straight
      exact hJ16 mJ8 ⟨cfg1, ⟨htol1, vsolv_eff_max_lt16 cfg1 hlt2 hmax1⟩, hws1, hmJ8⟩
  fsteps_straight
  refine wp_join0
    (fun m => ∃ cfg3 : BwenVsolvCfgStruct, CfgAfterAuxFull aws psP.p.toNat cfg3 ∧
      (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ (array64 auxPtr aws ⋆ OpaqueFrame Rblk6)) m)
    (fun _ mJ24 ⟨cfg3, hCfg3, hmJ24⟩ => ?_) (fun _J24 hJ24 => ?_)
  rotate_left 1
  · fsteps_straight
    refine wp_jnz_split (fun hge24B => ?_) (fun hlt24B => ?_)
    · have hge24 : 24 ≤ alen.toNat := ule_true_le hge24B
      have h3 : 3 ≤ aws.length := mul8_le_iff (hAlenAws ▸ hge24)
      have h2lt : 2 < aws.length := Nat.lt_of_lt_of_le (by decide) h3
      have h2E : aws.getD 2 0#64 = aws[2]'h2lt :=
        GrindCheckers.Common.getD_eq_getElem aws 2 0#64 h2lt
      fsteps_straight
      refine wp_ld_arr_i64 2 (aws[2]'h2lt) (sep_lc (BwenVsolvCfgMem cfgPtrWork _) _ _ ▸ hmJ16)
        (by simp) h2lt rfl ?_
      fsteps_straight
      refine wp_group_t (ts := [i32]) fun Jen hJen => ?_
      have hDoEn : ∀ (en : BitVec 32),
          ((aws.getD 2 0#64 &&& 256#64) ≠ 0#64 → en = 0#32) → Jen (en, ()) mJ16 :=
        fun en hen => hJen (en, ()) mJ16 (by
          fsteps_straight
          refine wp_cfg_st_enableScreen hmJ16 rfl fun m24a hm24a => ?_
          fsteps_straight
          refine wp_group_unit fun Jcf hJcf => ?_
          have hDoCf : ∀ (cf : BitVec 32) (m24b : Mem 64),
              (BwenVsolvCfgMem cfgPtrWork
                { cfg2 with enableScreen := en, checkFreq := cf } ⋆
                (array64 auxPtr aws ⋆ OpaqueFrame Rblk6)) m24b →
              Jcf () m24b := fun cf m24b hm24b => hJcf m24b (by
            fsteps_straight
            exact hJ24 m24b ⟨{ cfg2 with enableScreen := en, checkFreq := cf },
              ⟨hCfg2.1, hCfg2.2, fun _ => hen, fun _ => hws2⟩, hm24b⟩)
          clear hJcf
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun _ => by
            fsteps_straight; exact hDoCf cfg2.checkFreq m24a hm24a)
          fsteps_straight
          refine wp_cfg_st_checkFreq hm24a rfl fun m24b hm24b => ?_
          fsteps_straight
          exact hDoCf _ m24b hm24b)
      clear hJen
      fsteps_straight
      refine wp_jnz_split (fun hZeroB => ?_) (fun _ => by
        fsteps_straight; exact hDoEn 0#32 (fun _ => rfl))
      fsteps_straight
      exact hDoEn 1#32 fun hne => absurd (h2E.symm ▸ beq_iff_eq.mp hZeroB) hne
    · have hlt24 : alen.toNat < 24 := ule_false_lt hlt24B
      fsteps_straight
      refine hJ24 mJ16 ⟨cfg2, ⟨hCfg2.1, hCfg2.2, fun h3 => ?_, fun _ => hws2⟩, hmJ16⟩
      have hge24 : 24 ≤ alen.toNat := hAlenAws.symm ▸ Nat.mul_le_mul_left 8 h3
      exact absurd hge24 (Nat.not_le.mpr hlt24)
  unfold OpaqueFrame Rblk6 at hmJ24
  have hmInit : (BwenProbMem probPtrWork psP ⋆ BwenVsolvStateMem stPtrWork st0 ⋆
      (bytes probPtr pb ⋆ array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg3 ⋆
        VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
        array64 auxPtr aws ⋆ R)) mJ24 := sep_b6_to_init ▸ hmJ24
  clear hmJ24
  exact post_parse_init_wp hInit hRet0 hwl hwAl hwwsZ8 hpwsB hn1 hnM hp1 hpM hngP hneedP
    hAlenAws hAuxArrEq hCfg3 hPtrs hprobWorkNe hwf0 hToProb hSlabRevRaw hmInit hCoreK

public theorem post_parse_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg0 : BwenVsolvCfgStruct}
    {st0 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m1 : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwl : wlen.toNat = wb.length) (hwAl : (wlen &&& 7#64) = 0#64)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hn1 : 1 ≤ psP.n.toNat) (hnM : psP.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ psP.p.toNat) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hngP : psP.nGroups.toNat ≤ psP.p.toNat)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64)
    (hwf0 : ∀ st : BwenVsolvStateStruct,
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hSlabRevRaw : SlabRevRawHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hm1 : (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
      (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
        BwenVsolvStateMem stPtrWork st0 ⋆
        VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
        bytes auxPtr ab ⋆ R)) m1) :
    wp Γ Q X (postParseSub auxPtr alen workPtr wlen psP.n psP.p probPtrWork cfgPtrWork stPtrWork)
      m1 := by
  have hBufLens := parsedProbLayout_buf_lens hLayout
  refine post_parse_wp_cont hInit (ret0PostQ_of_solvePostQ hQ) hwl hwAl hwwsZ8 hpwsB
    hn1 hnM hp1 hpM hngP hneedP hAlenAws hAuxArrEq hPtrs hprobWorkNe hwf0 hToProb hSlabRevRaw hm1
    fun cfgW st1 sbW mWS hst0 hCfgW hptrs1 hwfW hmCore =>
      hCore (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS _ X
        ⟨psP, pbP, cfgW, st1, sbW, _, hmCore, hprobWorkNe, hst0, fun _ _ => hBufLens, hwfW,
          fun fc st2 sb2 m3 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11'
            hwf2 hm3 hok2 hconv2 =>
            post_solve_wp hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ
              hwwsZ8 hpwsB hawsB hLayout hneedP hnM hpM ⟨hCfgW.1, hCfgW.2.1⟩ hPtrs hFromProbP
              hRevStateP (vsolvPtrsAt_of_eq hptrs1 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9'
                hp10' hp11')
              hwf2 hm3
              (fun hfc => let ⟨P, hVal, _, _, _, _, _, _, hw⟩ := hok2 hfc; ⟨P, hVal, hw⟩) hconv2⟩

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
