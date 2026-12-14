/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.TopoName
public import LeanQbe.T.Examples.BRep.Spec.TopoName
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs, TNP-Immunity Theorems, & Closed `QbeUnit` for Stage 3 `TopoName`
  (`BRep/Proofs/TopoNameWp.lean`)

Complete `<= std3`, `0 sorry`, `0` externs verification of `BRep/Src/TopoName.lean`:
* Pure strict total-order theorems for `topoKeyCmp` / `topoKeyLt` (`topoKeyCmp_values`,
  `topoKeyCmp_eq_one_iff`, `topoKeyLt_irrefl`, `topoKeyLt_trans`, `topoMapSorted_unique_keys`,
  `topoMapSorted_of_adj`, and the FreeCAD/SolveSpace/Dune3D **TNP-Immunity Stability Theorem**
  `toponame_bsearch_tnp_immune`).
* FrameCalc V2 WP proofs for all `4` pure-GPR C0 functions:
  `brep_toponame_cmp_wp`, `brep_toponame_map_check_sorted_wp`,
  `brep_toponame_bsearch_wp`, `brep_toponame_check_lineage_wp`.
* Closed `brepTopoNameSegCert`, `brepTopoNameMod_ok`, and `brepTopoNameUnit : QbeUnit`
  (immediately dual-arch `Amd64` + `Arm64` `Realization byteSem`-ready!).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.TopoName
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Strict Total-Order & TNP-Immunity Theorems (`<= std3`) -/

private def lexStep (a b tail : Nat) : Nat :=
  let c := natCmp3 a b
  if c != 1 then c else tail

private theorem topoKeyCmp_eq_lex (a b : TopoKey) :
    topoKeyCmp a b =
      lexStep a.entityKind b.entityKind
        (lexStep a.creatorFeature b.creatorFeature
          (lexStep a.toolFeature b.toolFeature
            (lexStep a.surfKind b.surfKind
              (lexStep a.originFace b.originFace
                (lexStep a.cellRank b.cellRank
                  (natCmp3 a.orientBit b.orientBit)))))) := rfl

private theorem natCmp3_values (a b : Nat) :
    natCmp3 a b = 0 ∨ natCmp3 a b = 1 ∨ natCmp3 a b = 2 := by
  unfold natCmp3
  by_cases h1 : a < b
  · exact Or.inl (by simp [h1])
  · by_cases h2 : a > b
    · exact Or.inr (Or.inr (by simp [h1, h2]))
    · exact Or.inr (Or.inl (by simp [h1, h2]))

private theorem lexStep_values {a b t : Nat} (ht : t = 0 ∨ t = 1 ∨ t = 2) :
    lexStep a b t = 0 ∨ lexStep a b t = 1 ∨ lexStep a b t = 2 := by
  unfold lexStep
  rcases natCmp3_values a b with h | h | h <;> simp [h, ht]

private theorem natCmp3_eq_one_iff (a b : Nat) : natCmp3 a b = 1 ↔ a = b := by
  unfold natCmp3
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : a > b
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

private theorem lexStep_eq_one_iff (a b t : Nat) :
    lexStep a b t = 1 ↔ a = b ∧ t = 1 := by
  unfold lexStep
  rcases natCmp3_values a b with h | h | h
  · have hne : a ≠ b := by intro he; subst he; simp [natCmp3] at h
    simp [h, hne]
  · have heq : a = b := (natCmp3_eq_one_iff a b).mp h
    subst heq; simp [natCmp3]
  · have hne : a ≠ b := by intro he; subst he; simp [natCmp3] at h
    simp [h, hne]

private theorem natCmp3_gt_iff_lt (a b : Nat) : natCmp3 a b = 2 ↔ natCmp3 b a = 0 := by
  unfold natCmp3
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    have h3 : b > a := by omega
    simp [h1, h2]
  · by_cases h2 : a > b
    · simp [h1, h2]
    · simp [h1, h2]

private theorem lexStep_gt_iff_lt {a b t1 t2 : Nat} (ht : t1 = 2 ↔ t2 = 0) :
    lexStep a b t1 = 2 ↔ lexStep b a t2 = 0 := by
  unfold lexStep
  rcases natCmp3_values a b with h | h | h
  · have hba : natCmp3 b a = 2 := (natCmp3_gt_iff_lt b a).mpr h
    simp [h, hba]
  · have heq : a = b := (natCmp3_eq_one_iff a b).mp h
    subst heq; simp [h, ht]
  · have hba : natCmp3 b a = 0 := (natCmp3_gt_iff_lt a b).mp h
    simp [h, hba]

private theorem lexStep_zero_iff (a b t : Nat) :
    lexStep a b t = 0 ↔ a < b ∨ (a = b ∧ t = 0) := by
  unfold lexStep natCmp3
  by_cases hlt : a < b
  · simp [hlt]
  · by_cases hgt : a > b
    · have hne : a ≠ b := by omega
      simp [hlt, hgt, hne]
    · have heq : a = b := by omega
      simp [heq]

private theorem lexStep_trans {a b c t1 t2 t3 : Nat}
    (ht : t1 = 0 → t2 = 0 → t3 = 0)
    (h1 : lexStep a b t1 = 0) (h2 : lexStep b c t2 = 0) :
    lexStep a c t3 = 0 := by
  rw [lexStep_zero_iff] at h1 h2 ⊢
  rcases h1 with hlt1 | ⟨rfl, ht1⟩ <;> rcases h2 with hlt2 | ⟨rfl, ht2⟩
  · exact Or.inl (by omega)
  · exact Or.inl hlt1
  · exact Or.inl hlt2
  · exact Or.inr ⟨rfl, ht ht1 ht2⟩

public theorem topoKeyCmp_values (a b : TopoKey) :
    topoKeyCmp a b = 0 ∨ topoKeyCmp a b = 1 ∨ topoKeyCmp a b = 2 := by
  rw [topoKeyCmp_eq_lex]
  exact lexStep_values (lexStep_values (lexStep_values (lexStep_values
    (lexStep_values (lexStep_values (natCmp3_values _ _))))))

public theorem topoKeyCmp_eq_one_iff (a b : TopoKey) :
    topoKeyCmp a b = 1 ↔ a = b := by
  cases a; cases b
  rw [topoKeyCmp_eq_lex]
  simp only [lexStep_eq_one_iff, natCmp3_eq_one_iff, TopoKey.mk.injEq]

public theorem topoKeyCmp_gt_iff_lt (a b : TopoKey) :
    topoKeyCmp a b = 2 ↔ topoKeyCmp b a = 0 := by
  rw [topoKeyCmp_eq_lex, topoKeyCmp_eq_lex]
  exact lexStep_gt_iff_lt (lexStep_gt_iff_lt (lexStep_gt_iff_lt (lexStep_gt_iff_lt
    (lexStep_gt_iff_lt (lexStep_gt_iff_lt (natCmp3_gt_iff_lt _ _))))))

public theorem topoKeyLt_irrefl (a : TopoKey) : ¬ topoKeyLt a a := by
  unfold topoKeyLt
  rw [(topoKeyCmp_eq_one_iff a a).2 rfl]
  decide

public theorem topoKeyLt_trans {a b c : TopoKey}
    (hab : topoKeyLt a b) (hbc : topoKeyLt b c) : topoKeyLt a c := by
  unfold topoKeyLt at hab hbc ⊢
  rw [topoKeyCmp_eq_lex] at hab hbc ⊢
  refine lexStep_trans ?_ hab hbc; intro h1 h2
  refine lexStep_trans ?_ h1 h2; intro h1 h2
  refine lexStep_trans ?_ h1 h2; intro h1 h2
  refine lexStep_trans ?_ h1 h2; intro h1 h2
  refine lexStep_trans ?_ h1 h2; intro h1 h2
  refine lexStep_trans ?_ h1 h2; intro h1 h2
  unfold natCmp3 at h1 h2 ⊢
  by_cases hlt1 : a.orientBit < b.orientBit
  · by_cases hlt2 : b.orientBit < c.orientBit
    · simp [show a.orientBit < c.orientBit by omega]
    · simp [hlt2] at h2; split at h2 <;> omega
  · simp [hlt1] at h1; split at h1 <;> omega

public theorem topoKeyLt_asymm {a b : TopoKey}
    (h : topoKeyLt a b) : ¬ topoKeyLt b a :=
  fun hba => topoKeyLt_irrefl a (topoKeyLt_trans h hba)

public theorem topoKeyLt_ne {a b : TopoKey} (h : topoKeyLt a b) : a ≠ b := by
  intro heq; subst heq; exact topoKeyLt_irrefl a h

/-- Strict adjacent order implies full `TopoMapSorted`. -/
public theorem topoMapSorted_of_adj (entries : List TopoNameModel)
    (hadj : ∀ (k : Nat) (hk : k + 1 < entries.length),
      topoKeyLt (entries[k]'(by omega)).key (entries[k + 1]'hk).key) :
    TopoMapSorted entries := by
  intro i j hi hj hij
  have go : ∀ d, ∀ (hjd : i + d + 1 < entries.length),
      topoKeyLt (entries[i]'hi).key (entries[i + d + 1]'hjd).key := by
    intro d
    induction d with
    | zero =>
      intro hjd
      exact hadj i hjd
    | succ d ih =>
      intro hjd
      have hmid := ih (by omega)
      have hstep := hadj (i + d + 1) hjd
      exact topoKeyLt_trans hmid hstep
  have hdj : i + (j - i - 1) + 1 = j := by omega
  have hres := go (j - i - 1) (by omega)
  simpa [hdj] using hres

/-- A strictly sorted `ElementMap` has ZERO TNP key collisions (global key injectivity!). -/
public theorem topoMapSorted_unique_keys {entries : List TopoNameModel}
    (hs : TopoMapSorted entries) {i j : Nat}
    (hi : i < entries.length) (hj : j < entries.length)
    (heq : (entries[i]'hi).key = (entries[j]'hj).key) : i = j :=
  Classical.byContradiction fun hne =>
    match Nat.lt_or_gt_of_ne hne with
    | Or.inl hlt => topoKeyLt_ne (hs i j hi hj hlt) heq
    | Or.inr hgt => topoKeyLt_ne (hs j i hj hi hgt) heq.symm

/-- **Stage-3 TNP-Immunity Stability Theorem:**
If an entity with algebraic key `k` appears in a sorted post-edit `ElementMap` `entries'`
at some arbitrary reindexed position `j` (regardless of upstream insertions/deletions shifting
array indices), any lookup satisfying the `brep_toponame_bsearch` postcondition MUST return
that exact unique position `j` and thus recover `(entries'[j]).entityIdx`! -/
public theorem toponame_bsearch_tnp_immune
    {entries' : List TopoNameModel} {k : TopoKey} {idx j : Nat}
    (hSorted : TopoMapSorted entries')
    (hj : j < entries'.length)
    (hMatch : (entries'[j]'hj).key = k)
    (hIdxLe : idx ≤ entries'.length)
    (hHit : ∀ h : idx < entries'.length, (entries'[idx]'h).key = k)
    (hMiss : idx = entries'.length →
      ∀ (i : Nat) (hi : i < entries'.length), (entries'[i]'hi).key ≠ k) :
    ∃ (hlt : idx < entries'.length),
      idx = j ∧ (entries'[idx]'hlt).entityIdx = (entries'[j]'hj).entityIdx := by
  have hlt : idx < entries'.length := Classical.byContradiction fun hge =>
    hMiss (by omega) j hj hMatch
  have hKeyEq : (entries'[idx]'hlt).key = (entries'[j]'hj).key := by
    rw [hHit hlt, hMatch]
  have hij : idx = j := topoMapSorted_unique_keys hSorted hlt hj hKeyEq
  refine ⟨hlt, hij, ?_⟩
  subst hij; rfl

#assert_std3 topoKeyCmp_values
#assert_std3 topoKeyCmp_eq_one_iff
#assert_std3 topoKeyCmp_gt_iff_lt
#assert_std3 topoKeyLt_irrefl
#assert_std3 topoKeyLt_trans
#assert_std3 topoKeyLt_asymm
#assert_std3 topoKeyLt_ne
#assert_std3 topoMapSorted_of_adj
#assert_std3 topoMapSorted_unique_keys
#assert_std3 toponame_bsearch_tnp_immune

/-! ## 2. Private Load, Pointer, & BitVec Helpers -/

private theorem topoKeyCmp_eq_lex1 (a b : TopoKey) :
    topoKeyCmp a b =
      lexStep a.entityKind b.entityKind
        (lexStep a.creatorFeature b.creatorFeature
          (lexStep a.toolFeature b.toolFeature
            (lexStep a.surfKind b.surfKind
              (lexStep a.originFace b.originFace
                (lexStep a.cellRank b.cellRank
                  (lexStep a.orientBit b.orientBit 1)))))) := by
  rw [topoKeyCmp_eq_lex]
  congr 6
  unfold lexStep
  rcases natCmp3_values a.orientBit b.orientBit with h | h | h <;> simp [h]

private theorem lexStep_lt {a b t : Nat} (h : a < b) : lexStep a b t = 0 := by
  unfold lexStep natCmp3; simp [h]

private theorem lexStep_gt {a b t : Nat} (h : b < a) : lexStep a b t = 2 := by
  have hne : ¬ a < b := Nat.not_lt_of_gt h
  unfold lexStep natCmp3; simp [hne, h]

private theorem lexStep_eq {a b t : Nat} (h : a = b) : lexStep a b t = t := by
  subst h; unfold lexStep natCmp3; simp

private theorem bv32_zext64_toNat_tn (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_toNat_tn {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_ofNat_toNat_eq (x : BitVec 64) :
    BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem bv64_add1_toNat_tn {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_ofNat_ne0_pos {n : Nat} (hne : BitVec.ofNat 64 n ≠ 0#64) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd rfl hne
  · exact hpos

private theorem wp_load32_tn {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_tn {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem bv64_mul32_eq (base : BitVec 64) (i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  change (i.toNat * 32) % 2 ^ 64 = (32 * i.toNat) % 2 ^ 64
  rw [Nat.mul_comm]

private theorem bv64_add32_mul (p : BitVec 64) (i : Nat) :
    p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (32 + 32 * i % 2 ^ 64) % 2 ^ 64 = (32 * (i + 1)) % 2 ^ 64
  rw [Nat.add_mod_mod, Nat.mul_succ, Nat.add_comm]

private theorem zext32_lt_of_toNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat <
         (BitVec.zeroExtend 64 (BitVec.ofNat 32 b)).toNat) : a < b := by
  rwa [bv32_zext64_toNat_tn a ha, bv32_zext64_toNat_tn b hb] at h

private theorem zext32_le_of_toNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat ≤
         (BitVec.zeroExtend 64 (BitVec.ofNat 32 b)).toNat) : a ≤ b := by
  rwa [bv32_zext64_toNat_tn a ha, bv32_zext64_toNat_tn b hb] at h

private theorem zext32_eq_of_le {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hle : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat ≤
           (BitVec.zeroExtend 64 (BitVec.ofNat 32 b)).toNat)
    (hge : (BitVec.zeroExtend 64 (BitVec.ofNat 32 b)).toNat ≤
           (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat) : a = b :=
  Nat.le_antisymm (zext32_le_of_toNat ha hb hle) (zext32_le_of_toNat hb ha hge)

private theorem zext32_le_const {a c : Nat} (ha : a < 2 ^ 32)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat ≤ c) : a ≤ c := by
  rwa [bv32_zext64_toNat_tn a ha] at h

private theorem zext32_lt_of_bv64 {a n : Nat} (ha : a < 2 ^ 32) (hn : n < 2 ^ 64)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat < (BitVec.ofNat 64 n).toNat) :
    a < n := by
  rwa [bv32_zext64_toNat_tn a ha, bv64_ofNat_toNat_tn hn] at h

private theorem topoKeyCmp_eq_of_bv {a b : TopoKey} {c : Nat} (hc : c < 2 ^ 64)
    (h : BitVec.ofNat 64 (topoKeyCmp a b) = BitVec.ofNat 64 c) :
    topoKeyCmp a b = c := by
  have hlt : topoKeyCmp a b < 2 ^ 64 := by
    rcases topoKeyCmp_values a b with h0 | h1 | h2
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
  have hnat := congrArg BitVec.toNat h
  rwa [bv64_ofNat_toNat_tn hlt, bv64_ofNat_toNat_tn hc] at hnat

private theorem topoKeyCmp_eq2_of_ne {a b : TopoKey}
    (hne0 : BitVec.ofNat 64 (topoKeyCmp a b) ≠ 0#64)
    (hne1 : BitVec.ofNat 64 (topoKeyCmp a b) ≠ 1#64) :
    topoKeyCmp a b = 2 := by
  rcases topoKeyCmp_values a b with h | h | h
  · exact absurd (by rw [h]) hne0
  · exact absurd (by rw [h]) hne1
  · exact h

private theorem nat_eq_one_of_le1_ne0 {n : Nat} (hle : n ≤ 1) (hne : n ≠ 0) : n = 1 := by omega

private theorem nat_eq_zero_of_le1_ne1 {n : Nat} (hle : n ≤ 1) (hne : n ≠ 1) : n = 0 := by omega

private theorem lt_2_64_of_lt_2_58 {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem add1_lt_2_64_of_lt {a b : Nat} (hab : a < b) (hb : b < 2 ^ 58) :
    a + 1 < 2 ^ 64 := by omega

private theorem add1_lt_2_64_of_le {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 58) :
    a + 1 < 2 ^ 64 := by omega

private theorem sub_succ_lt_tn {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by omega

private theorem sub_succ2_lt_tn {a b : Nat} (h : a + 1 < b) :
    b - (a + 1 + 1) < b - (a + 1) := by omega

private theorem filter_take_len_le {α : Type} (p : α → Bool) (xs : List α) (i : Nat) :
    ((xs.take i).filter p).length ≤ i :=
  Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)

private theorem nat_lt_of_lt_succ_ne {k i : Nat} (h : k < i + 1) (hne : k ≠ i) : k < i := by omega

private theorem nat_sub_lt_of_le_lt {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid < hi) :
    hi - (mid + 1) < hi - lo := by omega

private theorem bv64_zext32_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 a) =
      BitVec.zeroExtend 64 (BitVec.ofNat 32 b)) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_tn a ha, bv32_zext64_toNat_tn b hb] at this
    exact this
  · intro h; subst h; rfl

private theorem filter_take_succ_len_tn {α : Type} (p : α → Bool) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    ((xs.take (i + 1)).filter p).length =
      ((xs.take i).filter p).length + (if p (xs[i]'hi) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases hp : p (xs[i]'hi) <;> simp [hp]

private theorem faceMapArrayAt_split_tn {p : BitVec 64} :
    ∀ (es : List FaceMapEntryModel) (i : Nat) (hi : i < es.length),
      FaceMapArrayAt p es =
        (FaceMapEntryAt (p + BitVec.ofNat 64 (32 * i)) (es[i]'hi) ⋆
         (FaceMapArrayAt p (es.take i) ⋆
          FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (es.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, FaceMapArrayAt]
      change (FaceMapEntryAt p e ⋆ FaceMapArrayAt (p + 32#64) rest) m =
        (FaceMapEntryAt p e ⋆ (emp ⋆ FaceMapArrayAt (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | e :: rest, i + 1, hi => by
      have ih := faceMapArrayAt_split_tn (p := p + 32#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (FaceMapEntryAt p e ⋆ FaceMapArrayAt (p + 32#64) rest) m =
        (FaceMapEntryAt (p + BitVec.ofNat 64 (32 * (i + 1)))
          (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((FaceMapEntryAt p e ⋆ FaceMapArrayAt (p + 32#64) (rest.take i)) ⋆
          FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, bv64_add32_mul p i, bv64_add32_mul p (i + 1)]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem faceMapArrayAt_loads_tn {p : BitVec 64} {es : List FaceMapEntryModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FaceMapArrayAt p es ⋆ R) m) (k : BitVec 64) (hk : k.toNat < es.length) :
    let e := es[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    e.originShell < 2 ^ 32 ∧ e.originFace < 2 ^ 32 ∧ e.kept < 2 ^ 32 ∧
    e.outFace < 2 ^ 32 ∧ e.flipOrient < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 e.originShell) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 e.originFace) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 e.kept) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 e.outFace) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 e.flipOrient) := by
  dsimp only
  rw [bv64_mul32_eq]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := faceMapArrayAt_split_tn (p := p) es k.toNat hk
  have hm1 : (FaceMapEntryAt q (es[k.toNat]'hk) ⋆
      (FaceMapArrayAt p (es.take k.toNat) ⋆
       FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (es.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mE, mR, hd, hu, hE, hmR⟩
  rcases hE with ⟨hSh, hOf, _, hKp, hOut, hFl, _, _, hArr⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (es[k.toNat]'hk).originShell, BitVec.ofNat 32 (es[k.toNat]'hk).originFace
      , BitVec.ofNat 32 (es[k.toNat]'hk).inOther, BitVec.ofNat 32 (es[k.toNat]'hk).kept
      , BitVec.ofNat 32 (es[k.toNat]'hk).outFace, BitVec.ofNat 32 (es[k.toNat]'hk).flipOrient
      , BitVec.ofNat 32 (es[k.toNat]'hk).uvLoopsOk, BitVec.ofNat 32 (es[k.toNat]'hk).noCrossOk ] ⋆
      (FaceMapArrayAt p (es.take k.toNat) ⋆
       FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (es.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mE, mR, hd, hu, hArr, hmR⟩
  refine ⟨hSh, hOf, hKp, hOut, hFl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 0) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 1) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 3) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 4) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 5) (by decide) (by simp) harr

private noncomputable abbrev eLd64Off {rs : List Ty} (p off : BitVec 64)
    (k : BitVec 64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p, Arg.imm off, ())) fun a =>
  Expr.load i64 (Arg.var a.1) k

private noncomputable abbrev eLd32Z {rs : List Ty} (p off : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p, Arg.imm off, ())) fun a =>
  Expr.load i32 (Arg.var a.1) fun r =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var r, ())) k

private noncomputable abbrev eIdx32Z {rs : List Ty} (fp idx off : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx, Arg.imm 32#64, ())) fun m =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp, Arg.var m.1, ())) fun a =>
  eLd32Z a.1 off k

private noncomputable abbrev eJnzRet (op : CmpOp) (a b : Arg Val i64) (retV : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool rfl) (a, b, ())) fun c =>
  Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm retV, ())) k

/-! ## 3. `brep_toponame_cmp_wp` (`1`) -/

private theorem wp_lex_step_off {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {pa pb off : BitVec 64} {a b tail : Nat} {k : Expr Val Cont [i64]}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (la : loadVal m i32 (pa + off) = some (BitVec.ofNat 32 a))
    (lb : loadVal m i32 (pb + off) = some (BitVec.ofNat 32 b))
    (hQ : Q (BitVec.ofNat 64 (lexStep a b tail), ()) m)
    (hk : Q (BitVec.ofNat 64 tail, ()) m → wp Γ Q X k m) :
    wp Γ Q X (eLd32Z pa off fun va => eLd32Z pb off fun vb =>
      eJnzRet CmpOp.ult (Arg.var va.1) (Arg.var vb.1) 0#64
        (eJnzRet CmpOp.ugt (Arg.var va.1) (Arg.var vb.1) 2#64 k)) m := by
  dsimp only [eLd32Z, eJnzRet]
  fsteps_straight; apply wp_load32_tn la; fsteps_straight; apply wp_load32_tn lb
  fguard_split hlt, hge => rw [lexStep_lt (zext32_lt_of_toNat ha hb hlt)] at hQ; exact hQ
  fguard_split hgt, hle => rw [lexStep_gt (zext32_lt_of_toNat hb ha hgt)] at hQ; exact hQ
  rw [lexStep_eq (zext32_eq_of_le ha hb hle hge)] at hQ; exact hk hQ

private theorem wp_lex_step_zero {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {pa pb : BitVec 64} {a b tail : Nat} {k : Expr Val Cont [i64]}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (la : loadVal m i32 pa = some (BitVec.ofNat 32 a))
    (lb : loadVal m i32 pb = some (BitVec.ofNat 32 b))
    (hQ : Q (BitVec.ofNat 64 (lexStep a b tail), ()) m)
    (hk : Q (BitVec.ofNat 64 tail, ()) m → wp Γ Q X k m) :
    wp Γ Q X
      (Expr.load i32 (Arg.var pa) fun ra =>
       Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ra, ())) fun va =>
       Expr.load i32 (Arg.var pb) fun rb =>
       Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var rb, ())) fun vb =>
       eJnzRet CmpOp.ult (Arg.var va.1) (Arg.var vb.1) 0#64
         (eJnzRet CmpOp.ugt (Arg.var va.1) (Arg.var vb.1) 2#64 k)) m := by
  dsimp only [eJnzRet]
  apply wp_load32_tn la; fsteps_straight; apply wp_load32_tn lb
  fguard_split hlt, hge => rw [lexStep_lt (zext32_lt_of_toNat ha hb hlt)] at hQ; exact hQ
  fguard_split hgt, hle => rw [lexStep_gt (zext32_lt_of_toNat hb ha hgt)] at hQ; exact hQ
  rw [lexStep_eq (zext32_eq_of_le ha hb hle hge)] at hQ; exact hk hQ

public theorem brep_toponame_cmp_wp (Γ : Env) :
    ∀ xs m Q X, brepTopoNameCmpSpec xs m Q X →
      Func.wp Γ brep_toponame_cmp.body xs m Q X := by
  dsimp [brep_toponame_cmp]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, hQ⟩
  rcases hA with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, _ha7, la0, la1, la2, la3, la4, la5, la6, _la7⟩
  rcases hB with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, _hb7, lb0, lb1, lb2, lb3, lb4, lb5, lb6, _lb7⟩
  rw [topoKeyCmp_eq_lex1] at hQ
  unfold Func.wp brep_toponame_cmp_body
  apply wp_lex_step_off ha6 hb6 la6 lb6 hQ; intro hQ
  apply wp_lex_step_zero ha0 hb0 la0 lb0 hQ; intro hQ
  apply wp_lex_step_off ha1 hb1 la1 lb1 hQ; intro hQ
  apply wp_lex_step_off ha2 hb2 la2 lb2 hQ; intro hQ
  apply wp_lex_step_off ha3 hb3 la3 lb3 hQ; intro hQ
  apply wp_lex_step_off ha4 hb4 la4 lb4 hQ; intro hQ
  apply wp_lex_step_off ha5 hb5 la5 lb5 hQ; intro hQ
  fsteps_straight; exact hQ

#assert_std3 brep_toponame_cmp_wp

/-! ## 4. `brep_toponame_map_check_sorted_wp` (`2`) -/

public theorem brep_toponame_map_check_sorted_wp (Γ : Env)
    (hCmp : Γ.Has "brep_toponame_cmp" brepTopoNameCmpSpec) :
    ∀ xs m Q X, brepTopoNameMapCheckSortedSpec xs m Q X →
      Func.wp Γ brep_toponame_map_check_sorted.body xs m Q X := by
  dsimp [brep_toponame_map_check_sorted]
  rintro ⟨entriesPtr, nBv, ⟨⟩⟩ m Q X ⟨entries, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64 := bv64_ofNat_toNat_tn (lt_2_64_of_lt_2_58 hLen)
  have hFail : Q (6#64, ()) m := hQ 6#64 (Or.inr rfl) fun h => absurd h (by decide)
  unfold Func.wp brep_toponame_map_check_sorted_body
  fguard_split hLe1, hGt1 =>
    rw [hLen64] at hLe1
    exact hQ 1#64 (Or.inl rfl) fun _ i j _ hj hij =>
      absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i))
        (Nat.succ_le_of_lt hij)) hj) (Nat.not_lt_of_ge hLe1)
  rw [hLen64] at hGt1
  fsteps_straight
  floop_inv
    (inv := fun (i, ()) ml =>
      ml = m ∧ i.toNat + 1 ≤ entries.length ∧
      ∀ (k : Nat), k < i.toNat → ∀ (hk : k + 1 < entries.length),
        topoKeyLt (entries[k]'(Nat.lt_of_succ_lt hk)).key (entries[k + 1]'hk).key)
    (μ := fun (i, ()) => entries.length - (i.toNat + 1))
  · fjump
    exact ⟨rfl, Nat.le_of_lt hGt1, fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
  · rename_i ih hiLe hPrev
    have hi1Nat := bv64_add1_toNat_tn (add1_lt_2_64_of_le (Nat.le_of_succ_le hiLe) hLen)
    fguard => hiLtBv hiGeBv
    · have hiLt : i.toNat + 1 < entries.length := by rwa [hi1Nat, hLen64] at hiLtBv
      have hiLt0 : i.toNat < entries.length := Nat.lt_of_succ_lt hiLt
      have hAi : TopoNameAt (entriesPtr + i * (32 : BitVec 64)) (entries[i.toNat]'hiLt0) m := by
        rw [bv64_mul32_eq]; exact hArr i.toNat hiLt0
      have hAi1 : TopoNameAt (entriesPtr + (i + 1#64) * (32 : BitVec 64))
          (entries[i.toNat + 1]'hiLt) m := by
        rw [bv64_mul32_eq, hi1Nat]; exact hArr (i.toNat + 1) hiLt
      fsteps_straight
      apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val]
      refine ⟨entries[i.toNat]'hiLt0, entries[i.toNat + 1]'hiLt, hAi, hAi1, ?_⟩
      fguard_ok hFail => hEq0
      have hZero : topoKeyLt (entries[i.toNat]'hiLt0).key (entries[i.toNat + 1]'hiLt).key :=
        topoKeyCmp_eq_of_bv (c := 0) (by decide) hEq0
      fsteps_straight
      refine ih (i + 1#64, ()) m
        (by change entries.length - ((i + 1#64).toNat + 1) < entries.length - (i.toNat + 1)
            rw [hi1Nat]; exact sub_succ2_lt_tn hiLt)
        ⟨rfl, by change (i + 1#64).toNat + 1 ≤ entries.length; rw [hi1Nat]; exact hiLt,
          fun k hk hkL => ?_⟩
      change k < (i + 1#64).toNat at hk
      rw [hi1Nat] at hk
      by_cases hkeq : k = i.toNat
      · subst hkeq; exact hZero
      · exact hPrev k (nat_lt_of_lt_succ_ne hk hkeq) hkL
    · rw [hi1Nat, hLen64] at hiGeBv
      have hEnd : i.toNat + 1 = entries.length := Nat.le_antisymm hiLe hiGeBv
      fsteps_straight
      exact hQ 1#64 (Or.inl rfl) fun _ =>
        topoMapSorted_of_adj entries fun k hk =>
          hPrev k (Nat.lt_of_succ_lt_succ (by rwa [← hEnd] at hk)) hk

#assert_std3 brep_toponame_map_check_sorted_wp

/-! ## 5. `brep_toponame_bsearch_wp` (`3`) -/

private theorem bv64_mid_toNat {lo hi : BitVec 64} (h : lo.toNat < hi.toNat) :
    (lo + ((hi - lo) >>> (1 : BitVec 64))).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
  have hSub : (hi - lo).toNat = hi.toNat - lo.toNat := by
    rw [BitVec.toNat_sub]; omega
  have hShr : ((hi - lo) >>> (1 : BitVec 64)).toNat = (hi.toNat - lo.toNat) / 2 := by
    change ((hi - lo) >>> (1 : Nat)).toNat = (hi.toNat - lo.toNat) / 2
    rw [BitVec.toNat_ushiftRight, hSub]
    change (hi.toNat - lo.toNat) >>> 1 = (hi.toNat - lo.toNat) / 2
    rw [Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_add, hShr]
  have hlt : lo.toNat + (hi.toNat - lo.toNat) / 2 < 2 ^ 64 := by
    have := hi.isLt; omega
  exact Nat.mod_eq_of_lt hlt

private theorem bv64_mid_bounds {lo hi : BitVec 64} (h : lo.toNat < hi.toNat) :
    let mid := lo + ((hi - lo) >>> (1 : BitVec 64))
    lo.toNat ≤ mid.toNat ∧ mid.toNat < hi.toNat := by
  dsimp only; rw [bv64_mid_toNat h]; omega

public theorem brep_toponame_bsearch_wp (Γ : Env)
    (hCmp : Γ.Has "brep_toponame_cmp" brepTopoNameCmpSpec) :
    ∀ xs m Q X, brepTopoNameBsearchSpec xs m Q X →
      Func.wp Γ brep_toponame_bsearch.body xs m Q X := by
  dsimp [brep_toponame_bsearch]
  rintro ⟨entriesPtr, nBv, keyPtr, ⟨⟩⟩ m Q X ⟨entries, key, rfl, ⟨hLen, hArr⟩, hKey, hSorted, hQ⟩
  have hLen64 := bv64_ofNat_toNat_tn (lt_2_64_of_lt_2_58 hLen)
  unfold Func.wp brep_toponame_bsearch_body
  fsteps_straight
  floop_inv
    (inv := fun (lo, hi, ()) ml =>
      ml = m ∧ lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ entries.length ∧
      (∀ (i : Nat) (hi' : i < entries.length), i < lo.toNat →
        topoKeyLt (entries[i]'hi').key key.key) ∧
      (∀ (i : Nat) (hi' : i < entries.length), hi.toNat ≤ i →
        topoKeyLt key.key (entries[i]'hi').key))
    (μ := fun (lo, hi, ()) => hi.toNat - lo.toNat)
  · fjump
    exact ⟨rfl, Nat.zero_le _, by rw [hLen64]; exact Nat.le_refl _,
      fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ hi' hge => absurd hi' (Nat.not_lt_of_ge (by rwa [hLen64] at hge))⟩
  · rename_i ih hLoHi hHiLen hLeft hRight
    fguard => hLoLtHi hHiLeLo
    · let mid : BitVec 64 := lo + ((hi - lo) >>> (1 : BitVec 64))
      have hMidB : lo.toNat ≤ mid.toNat ∧ mid.toNat < hi.toNat := bv64_mid_bounds hLoLtHi
      have hLoLeMid := hMidB.1
      have hMidLtHi := hMidB.2
      have hMidLtLen : mid.toNat < entries.length := Nat.lt_of_lt_of_le hMidLtHi hHiLen
      have hAmid : TopoNameAt (entriesPtr + mid * (32 : BitVec 64))
          (entries[mid.toNat]'hMidLtLen) m := by
        rw [bv64_mul32_eq]; exact hArr mid.toNat hMidLtLen
      fsteps_straight
      apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val]
      refine ⟨entries[mid.toNat]'hMidLtLen, key, hAmid, hKey, ?_⟩
      fguard_split hEq1, hNe1 =>
        have hKeyEq : (entries[mid.toNat]'hMidLtLen).key = key.key :=
          (topoKeyCmp_eq_one_iff _ _).mp (topoKeyCmp_eq_of_bv (c := 1) (by decide) hEq1)
        change Q (mid, ()) m
        rw [← bv64_ofNat_toNat_eq mid]
        exact hQ mid.toNat (Nat.le_of_lt hMidLtLen) (fun _ => hKeyEq)
          (fun h => absurd h (Nat.ne_of_lt hMidLtLen))
      fguard => hEq0 hNe0
      · have hLt0 : topoKeyLt (entries[mid.toNat]'hMidLtLen).key key.key :=
          topoKeyCmp_eq_of_bv (c := 0) (by decide) hEq0
        have hMid1Nat := bv64_add1_toNat_tn (x := mid)
          (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hMidLtHi) hi.isLt)
        fsteps_straight
        refine ih (mid + 1#64, hi, ()) m
          (by change hi.toNat - (mid + 1#64).toNat < hi.toNat - lo.toNat
              rw [hMid1Nat]; exact nat_sub_lt_of_le_lt hLoLeMid hMidLtHi)
          ⟨rfl, by change (mid + 1#64).toNat ≤ hi.toNat; rw [hMid1Nat]; exact hMidLtHi,
            hHiLen, ?_, hRight⟩
        intro i hi' hiLt
        change i < (mid + 1#64).toNat at hiLt
        rw [hMid1Nat] at hiLt
        by_cases hEqMid : i = mid.toNat
        · subst hEqMid; exact hLt0
        · exact topoKeyLt_trans
            (hSorted i mid.toNat hi' hMidLtLen (nat_lt_of_lt_succ_ne hiLt hEqMid)) hLt0
      · have hKeyLtMid : topoKeyLt key.key (entries[mid.toNat]'hMidLtLen).key :=
          (topoKeyCmp_gt_iff_lt _ _).mp (topoKeyCmp_eq2_of_ne hNe0 hNe1)
        fsteps_straight
        refine ih (lo, mid, ()) m
          (by change mid.toNat - lo.toNat < hi.toNat - lo.toNat
              exact Nat.sub_lt_sub_right hLoLeMid hMidLtHi)
          ⟨rfl, hLoLeMid, Nat.le_of_lt hMidLtLen, hLeft, ?_⟩
        intro i hi' hiGe
        change mid.toNat ≤ i at hiGe
        by_cases hEqMid : i = mid.toNat
        · subst hEqMid; exact hKeyLtMid
        · exact topoKeyLt_trans hKeyLtMid
            (hSorted mid.toNat i hMidLtLen hi' (Nat.lt_of_le_of_ne hiGe (Ne.symm hEqMid)))
    · have hEq : lo.toNat = hi.toNat := Nat.le_antisymm hLoHi hHiLeLo
      fsteps_straight
      exact hQ entries.length (Nat.le_refl _) (fun h => absurd h (Nat.lt_irrefl _))
        fun _ i hi' =>
          if hlt : i < lo.toNat then topoKeyLt_ne (hLeft i hi' hlt)
          else Ne.symm (topoKeyLt_ne (hRight i hi' (hEq ▸ Nat.le_of_not_lt hlt)))

#assert_std3 brep_toponame_bsearch_wp

/-! ## 6. `brep_toponame_check_lineage_wp` (`4`) -/

private theorem bv64_xor_bit (p f : Nat) (hp : p ≤ 1) (hf : f ≤ 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 p) ^^^
      BitVec.zeroExtend 64 (BitVec.ofNat 32 f)).toNat =
      if f = 0 then p else 1 - p := by
  have hpv : BitVec.zeroExtend 64 (BitVec.ofNat 32 p) = BitVec.ofNat 64 p := by
    apply BitVec.eq_of_toNat_eq; rw [bv32_zext64_toNat_tn p (by omega), BitVec.toNat_ofNat]; omega
  have hfv : BitVec.zeroExtend 64 (BitVec.ofNat 32 f) = BitVec.ofNat 64 f := by
    apply BitVec.eq_of_toNat_eq; rw [bv32_zext64_toNat_tn f (by omega), BitVec.toNat_ofNat]; omega
  rw [hpv, hfv]
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> decide

private theorem bv32_ofNat_eq_iff_tn {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    exact h1
  · intro h; subst h; rfl

private theorem zext32_toNat_eq_tn {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32)
    (heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b) : a = b.toNat := by
  have h1 := congrArg BitVec.toNat heq
  rw [bv32_zext64_toNat_tn _ ha] at h1; exact h1

private theorem zext32_ne_const_tn {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 64)
    (hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) ≠ BitVec.ofNat 64 c) : a ≠ c := by
  intro h; apply hne; apply BitVec.eq_of_toNat_eq
  rw [bv32_zext64_toNat_tn _ ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact h

private theorem rank_uniq_step_tn {namesC : List TopoNameModel} {fmap : List FaceMapEntryModel}
    {e : FaceMapEntryModel} {hOutLt : e.outFace < namesC.length} {j : Nat}
    (hjLtF : j < fmap.length)
    (hPrev : ∀ (k : Nat), k < j → ∀ (hkF : k < fmap.length),
      let ek := fmap[k]'hkF
      ek.kept = 1 → ek.originShell = e.originShell → ek.originFace = e.originFace →
      ∀ (hOutK : ek.outFace < namesC.length),
        (namesC[ek.outFace]'hOutK).key.cellRank ≠ (namesC[e.outFace]'hOutLt).key.cellRank)
    (hCur : (fmap[j]'hjLtF).kept = 1 →
      (fmap[j]'hjLtF).originShell = e.originShell →
      (fmap[j]'hjLtF).originFace = e.originFace →
      ∀ (hOutJ : (fmap[j]'hjLtF).outFace < namesC.length),
        (namesC[(fmap[j]'hjLtF).outFace]'hOutJ).key.cellRank ≠
          (namesC[e.outFace]'hOutLt).key.cellRank) :
    ∀ (k : Nat), k < j + 1 → ∀ (hkF : k < fmap.length),
      let ek := fmap[k]'hkF
      ek.kept = 1 → ek.originShell = e.originShell → ek.originFace = e.originFace →
      ∀ (hOutK : ek.outFace < namesC.length),
        (namesC[ek.outFace]'hOutK).key.cellRank ≠ (namesC[e.outFace]'hOutLt).key.cellRank := by
  intro k hk hkF
  by_cases hkj : k = j
  · subst hkj; exact hCur
  · exact hPrev k (by omega) hkF

private def LineageEntryOk (namesA namesB namesC : List TopoNameModel)
    (fmap : List FaceMapEntryModel) (featId : Nat)
    (k : Nat) (hk : k < fmap.length) : Prop :=
  let e := fmap[k]'hk
  e.kept ≤ 1 ∧ e.originShell ≤ 1 ∧
  (e.kept = 1 →
    e.outFace = ((fmap.take k).filter fun x => x.kept == 1).length ∧
    ∃ (hOut : e.outFace < namesC.length),
      let ch := namesC[e.outFace]'hOut
      ((e.originShell = 0 ∧
        ∃ (hA : e.originFace < namesA.length),
          TopoLineagePreserved (namesA[e.originFace]'hA) ch e.flipOrient featId e.outFace) ∨
       (e.originShell = 1 ∧
        ∃ (hB : e.originFace < namesB.length),
          TopoLineagePreserved (namesB[e.originFace]'hB) ch e.flipOrient featId e.outFace)) ∧
      (∀ (j : Nat) (hj : j < k),
        let ej := fmap[j]'(by omega)
        ej.kept = 1 → ej.originShell = e.originShell → ej.originFace = e.originFace →
        ∀ (hOutJ : ej.outFace < namesC.length),
          (namesC[ej.outFace]'hOutJ).key.cellRank ≠ ch.key.cellRank))

private theorem lineage_finalize {namesA namesB namesC : List TopoNameModel}
    {fmap : List FaceMapEntryModel} {featId : Nat}
    (hAll : ∀ (k : Nat) (hk : k < fmap.length),
      LineageEntryOk namesA namesB namesC fmap featId k hk) :
    (∀ (i : Nat) (hi : i < fmap.length),
      let e := fmap[i]'hi
      e.kept ≤ 1 ∧ e.originShell ≤ 1 ∧
      (e.kept = 1 →
        e.outFace = ((fmap.take i).filter fun x => x.kept == 1).length ∧
        ∃ (hOut : e.outFace < namesC.length),
          let ch := namesC[e.outFace]'hOut
          (e.originShell = 0 ∧
            ∃ (hA : e.originFace < namesA.length),
              TopoLineagePreserved (namesA[e.originFace]'hA) ch e.flipOrient featId e.outFace) ∨
          (e.originShell = 1 ∧
            ∃ (hB : e.originFace < namesB.length),
              TopoLineagePreserved (namesB[e.originFace]'hB) ch e.flipOrient featId e.outFace))) ∧
    (∀ (j i : Nat) (hj : j < fmap.length) (hi : i < fmap.length),
      j ≠ i →
      (fmap[j]'hj).kept = 1 → (fmap[i]'hi).kept = 1 →
      (fmap[j]'hj).originShell = (fmap[i]'hi).originShell →
      (fmap[j]'hj).originFace = (fmap[i]'hi).originFace →
      ∀ (hOutJ : (fmap[j]'hj).outFace < namesC.length)
        (hOutI : (fmap[i]'hi).outFace < namesC.length),
        (namesC[(fmap[j]'hj).outFace]'hOutJ).key.cellRank ≠
          (namesC[(fmap[i]'hi).outFace]'hOutI).key.cellRank) := by
  refine ⟨fun i hi => ?_, fun j i hj hi hne hkj hki hsh hof hOutJ hOutI => ?_⟩
  · rcases hAll i hi with ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun hk => ?_⟩
    rcases h3 hk with ⟨hOutEq, hOut, hLin, _⟩
    exact ⟨hOutEq, hOut, hLin⟩
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rcases (hAll i hi).2.2 hki with ⟨_, _, _, hUniq⟩
      exact hUniq j hlt hkj hsh hof hOutJ
    · rcases (hAll j hj).2.2 hkj with ⟨_, _, _, hUniq⟩
      exact Ne.symm (hUniq i hgt hki hsh.symm hof.symm hOutI)

private theorem bv64_xor_eq_ori_tn {c p f : Nat} (hc : c < 2 ^ 32) (hp : p ≤ 1) (hf : f ≤ 1)
    (heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 c) =
      BitVec.zeroExtend 64 (BitVec.ofNat 32 p) ^^^ BitVec.zeroExtend 64 (BitVec.ofNat 32 f)) :
    c = (if f = 0 then p else 1 - p) := by
  have hnat := congrArg BitVec.toNat heq
  rw [bv32_zext64_toNat_tn _ hc, bv64_xor_bit _ _ hp hf] at hnat; exact hnat

private theorem lineage_outer_step_tn {namesA namesB namesC : List TopoNameModel}
    {fmap : List FaceMapEntryModel} {featId : Nat} {i outCnt outNxt : BitVec 64}
    (hiLt : i.toNat < fmap.length) (hi1 : (i + 1#64).toNat = i.toNat + 1)
    (hOutEq : outCnt.toNat = ((fmap.take i.toNat).filter fun e => e.kept == 1).length)
    (hOutN : outNxt.toNat = outCnt.toNat + (if (fmap[i.toNat]'hiLt).kept == 1 then 1 else 0))
    (hCur : LineageEntryOk namesA namesB namesC fmap featId i.toNat hiLt)
    (hPrev : ∀ (k : Nat), k < i.toNat → ∀ (hk : k < fmap.length),
      LineageEntryOk namesA namesB namesC fmap featId k hk) :
    (i + 1#64).toNat ≤ fmap.length ∧
    outNxt.toNat = ((fmap.take (i + 1#64).toNat).filter fun e => e.kept == 1).length ∧
    ∀ (k : Nat), k < (i + 1#64).toNat → ∀ (hk : k < fmap.length),
      LineageEntryOk namesA namesB namesC fmap featId k hk := by
  refine ⟨by omega, ?_, fun k hk hkL => ?_⟩
  · rw [hi1, filter_take_succ_len_tn _ fmap i.toNat hiLt, ← hOutEq]; exact hOutN
  · by_cases hkeq : k = i.toNat
    · subst hkeq; exact hCur
    · exact hPrev k (by omega) hkL

private theorem wp_load6_view_tn {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {vp pa pb pc na nb nc : BitVec 64}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont rs}
    (lv0 : loadVal m i64 vp = some pa) (lv1 : loadVal m i64 (vp + 8#64) = some pb)
    (lv2 : loadVal m i64 (vp + 16#64) = some pc) (lv3 : loadVal m i64 (vp + 24#64) = some na)
    (lv4 : loadVal m i64 (vp + 32#64) = some nb) (lv5 : loadVal m i64 (vp + 40#64) = some nc)
    (hk : wp Γ Q X (k pa pb pc na nb nc) m) :
    wp Γ Q X (Expr.load i64 (Arg.var vp) fun v0 => eLd64Off vp 8#64 fun v1 =>
      eLd64Off vp 16#64 fun v2 => eLd64Off vp 24#64 fun v3 =>
      eLd64Off vp 32#64 fun v4 => eLd64Off vp 40#64 fun v5 => k v0 v1 v2 v3 v4 v5) m := by
  dsimp only [eLd64Off]
  apply wp_load64_tn lv0; fsteps_straight; apply wp_load64_tn lv1; fsteps_straight
  apply wp_load64_tn lv2; fsteps_straight; apply wp_load64_tn lv3; fsteps_straight
  apply wp_load64_tn lv4; fsteps_straight; apply wp_load64_tn lv5; exact hk

private theorem wp_check_u32_eq_off_tn {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {pc pp off : BitVec 64} {vc vp : Nat} {k : Expr Val Cont [i64]}
    (hc : vc < 2 ^ 32) (hp : vp < 2 ^ 32)
    (lc : loadVal m i32 (pc + off) = some (BitVec.ofNat 32 vc))
    (lp : loadVal m i32 (pp + off) = some (BitVec.ofNat 32 vp))
    (hFail : Q (6#64, ()) m) (hk : vc = vp → wp Γ Q X k m) :
    wp Γ Q X (eLd32Z pc off fun zc => eLd32Z pp off fun zp =>
      eJnzRet CmpOp.ne (Arg.var zc.1) (Arg.var zp.1) 6#64 k) m := by
  dsimp only [eLd32Z, eJnzRet]
  fsteps_straight; apply wp_load32_tn lc; fsteps_straight; apply wp_load32_tn lp
  fguard_ok hFail => hEq; exact hk ((bv64_zext32_eq_iff hc hp).mp hEq)

private theorem wp_check_u32_eq_zero_tn {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {pc pp : BitVec 64} {vc vp : Nat} {k : Expr Val Cont [i64]}
    (hc : vc < 2 ^ 32) (hp : vp < 2 ^ 32)
    (lc : loadVal m i32 pc = some (BitVec.ofNat 32 vc))
    (lp : loadVal m i32 pp = some (BitVec.ofNat 32 vp))
    (hFail : Q (6#64, ()) m) (hk : vc = vp → wp Γ Q X k m) :
    wp Γ Q X
      (Expr.load i32 (Arg.var pc) fun rc =>
       Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var rc, ())) fun zc =>
       Expr.load i32 (Arg.var pp) fun rp =>
       Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var rp, ())) fun zp =>
       eJnzRet CmpOp.ne (Arg.var zc.1) (Arg.var zp.1) 6#64 k) m := by
  dsimp only [eJnzRet]
  apply wp_load32_tn lc; fsteps_straight; apply wp_load32_tn lp
  fguard_ok hFail => hEq; exact hk ((bv64_zext32_eq_iff hc hp).mp hEq)

private theorem wp_check_u32_val_off_tn {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {pc off expVal : BitVec 64} {vc : Nat} {k : Expr Val Cont [i64]}
    (lc : loadVal m i32 (pc + off) = some (BitVec.ofNat 32 vc))
    (hFail : Q (6#64, ()) m)
    (hk : BitVec.zeroExtend 64 (BitVec.ofNat 32 vc) = expVal → wp Γ Q X k m) :
    wp Γ Q X (eLd32Z pc off fun zc =>
      eJnzRet CmpOp.ne (Arg.var zc.1) (Arg.var expVal) 6#64 k) m := by
  dsimp only [eLd32Z, eJnzRet]
  fsteps_straight; apply wp_load32_tn lc; fguard_ok hFail => hEq; exact hk hEq

private theorem wp_fmap_kp_sh_tn {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {fp idx : BitVec 64} {kp sh : Nat}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hKp32 : kp < 2 ^ 32) (hSh32 : sh < 2 ^ 32)
    (lKp : loadVal m i32 (fp + idx * (32 : BitVec 64) + 12#64) = some (BitVec.ofNat 32 kp))
    (lSh : loadVal m i32 (fp + idx * (32 : BitVec 64)) = some (BitVec.ofNat 32 sh))
    (hFail : Q (6#64, ()) m)
    (hk : kp ≤ 1 → sh ≤ 1 →
      wp Γ Q X (k (BitVec.zeroExtend 64 (BitVec.ofNat 32 kp), ())
                  (BitVec.zeroExtend 64 (BitVec.ofNat 32 sh), ())) m) :
    wp Γ Q X (eIdx32Z fp idx 12#64 fun zKp =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx, Arg.imm 32#64, ())) fun m2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp, Arg.var m2.1, ())) fun a3 =>
      Expr.load i32 (Arg.var a3.1) fun rSh =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var rSh, ())) fun zSh =>
      eJnzRet CmpOp.ugt (Arg.var zKp.1) (Arg.imm 1#64) 6#64
        (eJnzRet CmpOp.ugt (Arg.var zSh.1) (Arg.imm 1#64) 6#64 (k zKp zSh))) m := by
  dsimp only [eIdx32Z, eLd32Z, eJnzRet]
  fsteps_straight; apply wp_load32_tn lKp; fsteps_straight; apply wp_load32_tn lSh
  fguard_ok hFail => hKpLe1Bv; fguard_ok hFail => hShLe1Bv
  exact hk (zext32_le_const hKp32 hKpLe1Bv) (zext32_le_const hSh32 hShLe1Bv)

private theorem wp_fmap_kept_hdr_tn {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {fp idx outCnt : BitVec 64} {of_ out_ fl_ nC : Nat}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hOut32 : out_ < 2 ^ 32) (hFl32 : fl_ < 2 ^ 32) (hLenC : nC < 2 ^ 58)
    (lOf : loadVal m i32 (fp + idx * (32 : BitVec 64) + 4#64) = some (BitVec.ofNat 32 of_))
    (lOut : loadVal m i32 (fp + idx * (32 : BitVec 64) + 16#64) = some (BitVec.ofNat 32 out_))
    (lFl : loadVal m i32 (fp + idx * (32 : BitVec 64) + 20#64) = some (BitVec.ofNat 32 fl_))
    (hFail : Q (6#64, ()) m)
    (hk : fl_ ≤ 1 → out_ = outCnt.toNat → out_ < nC →
      wp Γ Q X (k (BitVec.zeroExtend 64 (BitVec.ofNat 32 of_), ())
                  (BitVec.zeroExtend 64 (BitVec.ofNat 32 out_), ())
                  (BitVec.zeroExtend 64 (BitVec.ofNat 32 fl_), ())) m) :
    wp Γ Q X (eIdx32Z fp idx 4#64 fun zOf => eIdx32Z fp idx 16#64 fun zOut =>
      eIdx32Z fp idx 20#64 fun zFl =>
      eJnzRet CmpOp.ugt (Arg.var zFl.1) (Arg.imm 1#64) 6#64
        (eJnzRet CmpOp.ne (Arg.var zOut.1) (Arg.var outCnt) 6#64
          (eJnzRet CmpOp.uge (Arg.var zOut.1) (Arg.var (BitVec.ofNat 64 nC)) 6#64
            (k zOf zOut zFl)))) m := by
  dsimp only [eIdx32Z, eLd32Z, eJnzRet]
  fsteps_straight; apply wp_load32_tn lOf; fsteps_straight; apply wp_load32_tn lOut
  fsteps_straight; apply wp_load32_tn lFl
  fguard_ok hFail => hFlLe1Bv; fguard_ok hFail => hOutEqCBv; fguard_ok hFail => hOutLtBv
  exact hk (zext32_le_const hFl32 hFlLe1Bv) (zext32_toNat_eq_tn hOut32 hOutEqCBv)
    (zext32_lt_of_bv64 hOut32 (lt_2_64_of_lt_2_58 hLenC) hOutLtBv)

private theorem wp_check_ori_kind_tn {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {pc outBv parPtr flipBv : BitVec 64} {pOri cKind pKind : Nat}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hp5 : pOri < 2 ^ 32) (hc6 : cKind < 2 ^ 32) (hp6 : pKind < 2 ^ 32)
    (lp5 : loadVal m i32 (parPtr + 20#64) = some (BitVec.ofNat 32 pOri))
    (lc6 : loadVal m i32 (pc + outBv * (32 : BitVec 64) + 24#64) = some (BitVec.ofNat 32 cKind))
    (lp6 : loadVal m i32 (parPtr + 24#64) = some (BitVec.ofNat 32 pKind))
    (hFail : Q (6#64, ()) m)
    (hk : pOri ≤ 1 → cKind = 0 → cKind = pKind →
      wp Γ Q X (k (pc + outBv * (32 : BitVec 64), ())
                  (BitVec.zeroExtend 64 (BitVec.ofNat 32 pOri) ^^^ flipBv, ())) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var outBv, Arg.imm 32#64, ())) fun m1 =>
       Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pc, Arg.var m1.1, ())) fun chP =>
       eLd32Z parPtr 20#64 fun zp5 =>
       eJnzRet CmpOp.ugt (Arg.var zp5.1) (Arg.imm 1#64) 6#64
         (Expr.let_ (Op.mk (OpCode.xor i64) (Arg.var zp5.1, Arg.var flipBv, ())) fun xo =>
          eLd32Z chP.1 24#64 fun zc6 =>
          eJnzRet CmpOp.ne (Arg.var zc6.1) (Arg.imm 0#64) 6#64
            (eLd32Z parPtr 24#64 fun zp6 =>
             eJnzRet CmpOp.ne (Arg.var zc6.1) (Arg.var zp6.1) 6#64 (k chP xo)))) m := by
  dsimp only [eLd32Z, eJnzRet]
  fsteps_straight; apply wp_load32_tn lp5; fguard_ok hFail => hpOriLe1Bv
  fsteps_straight; apply wp_load32_tn lc6; fguard_ok hFail => hKind0Bv
  fsteps_straight; apply wp_load32_tn lp6; fguard_ok hFail => hEqKindBv
  exact hk (zext32_le_const hp5 hpOriLe1Bv)
    (by simpa using zext32_toNat_eq_tn hc6 hKind0Bv)
    ((bv64_zext32_eq_iff hc6 hp6).mp hEqKindBv)

public theorem brep_toponame_check_lineage_wp (Γ : Env) :
    ∀ xs m Q X, brepTopoNameCheckLineageSpec xs m Q X →
      Func.wp Γ brep_toponame_check_lineage.body xs m Q X := by
  dsimp [brep_toponame_check_lineage]
  rintro ⟨viewPtr, fmapPtr, nFmapBv, featIdBv, ⟨⟩⟩ m Q X
    ⟨namesA, namesB, namesC, fmap, R, hLenF, rfl, hView, hFmap, hQ⟩
  rcases hView with ⟨pa, pb, pc, lv0, lv1, lv2, lv3, lv4, lv5,
    ⟨hLenA, hArrA⟩, ⟨hLenB, hArrB⟩, ⟨hLenC, hArrC⟩⟩
  have hLenF64 := bv64_ofNat_toNat_tn (lt_2_64_of_lt_2_58 hLenF)
  have hLenA64 := bv64_ofNat_toNat_tn (lt_2_64_of_lt_2_58 hLenA)
  have hLenB64 := bv64_ofNat_toNat_tn (lt_2_64_of_lt_2_58 hLenB)
  have hLenC64 := bv64_ofNat_toNat_tn (lt_2_64_of_lt_2_58 hLenC)
  have hFail : Q (6#64, ()) m := hQ 6#64 (Or.inr rfl) fun h => absurd h (by decide)
  unfold Func.wp brep_toponame_check_lineage_body
  fguard_ok hFail => hFmapNe0
  fguard_ok hFail => hFeat32
  have hFmapPos : 0 < fmap.length := bv64_ofNat_ne0_pos hFmapNe0
  apply wp_load6_view_tn lv0 lv1 lv2 lv3 lv4 lv5
  fsteps_straight
  floop_inv
    (inv := fun (outCnt, i, ()) ml =>
      ml = m ∧ i.toNat ≤ fmap.length ∧
      outCnt.toNat = ((fmap.take i.toNat).filter fun e => e.kept == 1).length ∧
      ∀ (k : Nat), k < i.toNat → ∀ (hk : k < fmap.length),
        LineageEntryOk namesA namesB namesC fmap featIdBv.toNat k hk)
    (μ := fun (_, i, ()) => fmap.length - i.toNat)
  · fjump
    exact ⟨rfl, Nat.zero_le _, by simp, fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
  · rename_i ih hiLe hOutEq hPrev
    fguard => hiLtBv hiGeBv
    · have hiLt : i.toNat < fmap.length := by rwa [hLenF64] at hiLtBv
      have hOutLeI : outCnt.toNat ≤ i.toNat := hOutEq ▸ filter_take_len_le _ fmap i.toNat
      have hi1Nat := bv64_add1_toNat_tn (add1_lt_2_64_of_lt hiLt hLenF)
      have hOut1Nat := bv64_add1_toNat_tn
        (add1_lt_2_64_of_lt (Nat.lt_of_le_of_lt hOutLeI hiLt) hLenF)
      let e := fmap[i.toNat]'hiLt
      rcases faceMapArrayAt_loads_tn hFmap i hiLt with
        ⟨hSh32, hOf32, hKp32, hOut32, hFl32, lSh, lOf, lKp, lOut, lFl⟩
      apply wp_fmap_kp_sh_tn hKp32 hSh32 lKp lSh hFail
      intro hKpLe1 hShLe1
      fsteps_straight
      apply wp_join_group (ts := [i64])
        (P := fun (outNxt, ()) ml =>
          m = ml ∧
          outNxt.toNat = outCnt.toNat + (if e.kept == 1 then 1 else 0) ∧
          LineageEntryOk namesA namesB namesC fmap featIdBv.toNat i.toNat hiLt)
      · rintro _J0 ⟨outNxt, ⟨⟩⟩ ml ⟨rfl, hOutN, hCur⟩
        dsimp only [Blocks.get]; fsteps_straight
        exact ih (outNxt, i + 1#64, ()) m
          (by change fmap.length - (i + 1#64).toNat < fmap.length - i.toNat
              rw [hi1Nat]; exact sub_succ_lt_tn hiLt)
          ⟨rfl, lineage_outer_step_tn hiLt hi1Nat hOutEq hOutN hCur hPrev⟩
      · intro J0 hJ0
        fguard => hKp1Bv hKpNe1Bv
        · have hKp1 : e.kept = 1 := by
            simpa using zext32_toNat_eq_tn hKp32 hKp1Bv
          apply wp_fmap_kept_hdr_tn hOut32 hFl32 hLenC lOf lOut lFl hFail
          intro hFlLe1 hOutEqC hOutLt
          fsteps_straight
          apply wp_join_group (ts := [i64])
            (P := fun (parPtr, ()) ml =>
              m = ml ∧
              ∃ (parM : TopoNameModel),
                TopoNameAt parPtr parM m ∧
                ((e.originShell = 0 ∧ ∃ hA : e.originFace < namesA.length,
                    parM = namesA[e.originFace]'hA) ∨
                 (e.originShell = 1 ∧ ∃ hB : e.originFace < namesB.length,
                    parM = namesB[e.originFace]'hB)))
          · rintro _J1 ⟨parPtr, ⟨⟩⟩ ml ⟨rfl, parM, hPar, hParSrc⟩
            dsimp only [Blocks.get]
            have hCh : TopoNameAt
                (pc + BitVec.zeroExtend 64 (BitVec.ofNat 32 e.outFace) * (32 : BitVec 64))
                (namesC[e.outFace]'hOutLt) m := by
              rw [bv64_mul32_eq, bv32_zext64_toNat_tn _ hOut32]
              exact hArrC e.outFace hOutLt
            rcases hPar with ⟨hp0, hp1, hp2, hp3, _hp4, hp5, hp6, _hp7,
              lp0, lp1, lp2, lp3, _lp4, lp5, lp6, _lp7⟩
            rcases hCh with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
              lc0, lc1, lc2, lc3, lc4, lc5, lc6, lc7⟩
            apply wp_check_ori_kind_tn hp5 hc6 hp6 lp5 lc6 lp6 hFail
            intro hpOriLe1 hKind0 hEqKind
            apply wp_check_u32_eq_zero_tn hc0 hp0 lc0 lp0 hFail; intro hEqCreator
            fsteps_straight; apply wp_load32_tn lc1
            fsteps_straight
            apply wp_join_group (ts := [])
              (P := fun _ ml => m = ml ∧
                ((namesC[e.outFace]'hOutLt).key.toolFeature = parM.key.toolFeature ∨
                 (namesC[e.outFace]'hOutLt).key.toolFeature = featIdBv.toNat))
            · rintro _J2 ⟨⟩ ml ⟨rfl, hToolOk⟩
              dsimp only [Blocks.get]
              apply wp_check_u32_eq_off_tn hc2 hp2 lc2 lp2 hFail; intro hEqSurf
              apply wp_check_u32_eq_off_tn hc3 hp3 lc3 lp3 hFail; intro hEqOrig
              apply wp_check_u32_val_off_tn lc5 hFail; intro hEqOriBv
              have hEqOri : (namesC[e.outFace]'hOutLt).key.orientBit =
                  (if e.flipOrient = 0 then parM.key.orientBit else 1 - parM.key.orientBit) :=
                bv64_xor_eq_ori_tn hc5 hpOriLe1 hFlLe1 hEqOriBv
              apply wp_check_u32_val_off_tn lc7 hFail; intro hEqIdxBv
              have hEqIdx : (namesC[e.outFace]'hOutLt).entityIdx = e.outFace :=
                (bv64_zext32_eq_iff hc7 hOut32).mp hEqIdxBv
              have hLin : TopoLineagePreserved parM (namesC[e.outFace]'hOutLt)
                  e.flipOrient featIdBv.toNat e.outFace :=
                ⟨hpOriLe1, hFlLe1, hKind0, hEqKind, hEqCreator,
                 hToolOk, hEqSurf, hEqOrig, hEqOri, hEqIdx⟩
              fsteps_straight; apply wp_load32_tn lc4
              fsteps_straight
              clear hp0 hp1 hp2 hp3 _hp4 hp5 hp6 _hp7 lp0 lp1 lp2 lp3 _lp4 lp5 lp6 _lp7
                hc0 hc1 hc2 hc3 hc5 hc6 hc7 lc0 lc1 lc2 lc3 lc4 lc5 lc6 lc7
                hEqOriBv hEqIdxBv
                hpOriLe1 hFlLe1 hKind0 hEqKind hEqCreator hToolOk hEqSurf hEqOrig hEqOri hEqIdx
                lSh lOf lKp lOut lFl
              floop_inv
                (inv := fun (j, ()) ml =>
                  ml = m ∧ j.toNat ≤ i.toNat ∧
                  ∀ (k : Nat), k < j.toNat → ∀ (hkF : k < fmap.length),
                    let ek := fmap[k]'hkF
                    ek.kept = 1 → ek.originShell = e.originShell → ek.originFace = e.originFace →
                    ∀ (hOutK : ek.outFace < namesC.length),
                      (namesC[ek.outFace]'hOutK).key.cellRank ≠
                        (namesC[e.outFace]'hOutLt).key.cellRank)
                (μ := fun (j, ()) => i.toNat - j.toNat)
              · fjump
                exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
              · rename_i ihJ hjLe hUniqCur
                fguard => hjLt hjGe
                · have hjLtF : j.toNat < fmap.length := Nat.lt_trans hjLt hiLt
                  have hj1 := bv64_add1_toNat_tn (add1_lt_2_64_of_lt hjLtF hLenF)
                  have hDecJ : i.toNat - (j + 1#64).toNat < i.toNat - j.toNat := by
                    rw [hj1]; exact sub_succ_lt_tn hjLt
                  have hNextJ (hCur : (fmap[j.toNat]'hjLtF).kept = 1 →
                      (fmap[j.toNat]'hjLtF).originShell = e.originShell →
                      (fmap[j.toNat]'hjLtF).originFace = e.originFace →
                      ∀ (hOutJ : (fmap[j.toNat]'hjLtF).outFace < namesC.length),
                        (namesC[(fmap[j.toNat]'hjLtF).outFace]'hOutJ).key.cellRank ≠
                          (namesC[e.outFace]'hOutLt).key.cellRank) :=
                    ihJ (j + 1#64, ()) m hDecJ
                      ⟨rfl, by rw [hj1]; exact hjLt, fun k hk => by
                        rw [hj1] at hk
                        exact rank_uniq_step_tn (hOutLt := hOutLt) hjLtF hUniqCur hCur k hk⟩
                  rcases faceMapArrayAt_loads_tn hFmap j hjLtF with
                    ⟨hjSh32, hjOf32, hjKp32, hjOut32, _, ljSh, ljOf, ljKp, ljOut, _⟩
                  let ej := fmap[j.toNat]'hjLtF
                  fsteps_straight
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧
                      (ej.kept = 1 → ej.originShell = e.originShell →
                       ej.originFace = e.originFace →
                       ∀ (hOutJ : ej.outFace < namesC.length),
                         (namesC[ej.outFace]'hOutJ).key.cellRank ≠
                           (namesC[e.outFace]'hOutLt).key.cellRank))
                  · rintro _J3 ⟨⟩ ml ⟨rfl, hCur⟩
                    dsimp only [Blocks.get]; fsteps_straight
                    exact hNextJ hCur
                  · intro J3 hJ3
                    fsteps_straight; apply wp_load32_tn ljKp
                    fguard => hjKp1Bv hjKpNe
                    · have hjKp1 : ej.kept = 1 :=
                        (bv32_ofNat_eq_iff_tn hjKp32 (by decide)).mp hjKp1Bv
                      fsteps_straight; apply wp_load32_tn ljSh
                      fguard => hjShEq hjShNe
                      · fsteps_straight; apply wp_load32_tn ljOf
                        fguard => hjOfEq hjOfNe
                        · rcases (hPrev j.toNat hjLt hjLtF).2.2 hjKp1 with ⟨_, hOutJ, _⟩
                          fsteps_straight; apply wp_load32_tn ljOut
                          have hChJ : TopoNameAt
                              (pc + BitVec.zeroExtend 64 (BitVec.ofNat 32 ej.outFace) *
                                (32 : BitVec 64))
                              (namesC[ej.outFace]'hOutJ) m := by
                            rw [bv64_mul32_eq, bv32_zext64_toNat_tn _ hjOut32]
                            exact hArrC ej.outFace hOutJ
                          rcases hChJ with ⟨_, _, _, _, hjRk32, _, _, _,
                            _, _, _, _, ljRk, _, _, _⟩
                          fsteps_straight; apply wp_load32_tn ljRk
                          fguard_ok hFail => hjRkNe
                          fsteps_straight
                          exact hJ3 () m ⟨rfl, fun _ _ _ _ heq =>
                            hjRkNe ((bv32_ofNat_eq_iff_tn hjRk32 hc4).mpr heq)⟩
                        · fsteps_straight
                          exact hJ3 () m ⟨rfl, fun _ _ hof _ =>
                            False.elim (hjOfNe ((bv64_zext32_eq_iff hjOf32 hOf32).mpr hof))⟩
                      · fsteps_straight
                        exact hJ3 () m ⟨rfl, fun _ hsh _ _ =>
                          False.elim (hjShNe ((bv64_zext32_eq_iff hjSh32 hSh32).mpr hsh))⟩
                    · fsteps_straight
                      exact hJ3 () m ⟨rfl, fun hkp _ _ _ =>
                        False.elim (hjKpNe ((bv32_ofNat_eq_iff_tn hjKp32 (by decide)).mpr hkp))⟩
                · have hjEnd : j.toNat = i.toNat := Nat.le_antisymm hjLe hjGe
                  fsteps_straight
                  refine hJ0 (outCnt + 1#64, ()) m ⟨rfl, by simp [hKp1, hOut1Nat],
                    ⟨hKpLe1, hShLe1, fun _ =>
                      ⟨by rw [hOutEqC, hOutEq], hOutLt, ?_,
                        fun k hk => hUniqCur k (hjEnd ▸ hk) (Nat.lt_trans hk hiLt)⟩⟩⟩
                  rcases hParSrc with ⟨hSh0, hA, rfl⟩ | ⟨hSh1, hB, rfl⟩
                  · exact Or.inl ⟨hSh0, hA, hLin⟩
                  · exact Or.inr ⟨hSh1, hB, hLin⟩
            · intro J2 hJ2
              fsteps_straight; apply wp_load32_tn lp1
              fguard => hToolNePar hToolEqPar
              · fguard_ok hFail => hToolEqFeat
                fsteps_straight
                exact hJ2 () m ⟨rfl, Or.inr (zext32_toNat_eq_tn hc1 hToolEqFeat)⟩
              · fsteps_straight
                exact hJ2 () m ⟨rfl, Or.inl ((bv64_zext32_eq_iff hc1 hp1).mp hToolEqPar)⟩
          · intro J1 hJ1
            fguard => hSh0Bv hShNe0Bv
            · have hSh0 : e.originShell = 0 := by simpa using zext32_toNat_eq_tn hSh32 hSh0Bv
              fguard_ok hFail => hOfLtABv
              have hOfLtA : e.originFace < namesA.length :=
                zext32_lt_of_bv64 hOf32 (lt_2_64_of_lt_2_58 hLenA) hOfLtABv
              fsteps_straight
              refine hJ1 _ m ⟨rfl, namesA[e.originFace]'hOfLtA, ?_, Or.inl ⟨hSh0, hOfLtA, rfl⟩⟩
              rw [bv64_mul32_eq, bv32_zext64_toNat_tn _ hOf32]
              exact hArrA e.originFace hOfLtA
            · have hSh1 : e.originShell = 1 :=
                nat_eq_one_of_le1_ne0 hShLe1
                  (zext32_ne_const_tn hSh32 (c := 0) (by decide) hShNe0Bv)
              fguard_ok hFail => hOfLtBBv
              have hOfLtB : e.originFace < namesB.length :=
                zext32_lt_of_bv64 hOf32 (lt_2_64_of_lt_2_58 hLenB) hOfLtBBv
              fsteps_straight
              refine hJ1 _ m ⟨rfl, namesB[e.originFace]'hOfLtB, ?_, Or.inr ⟨hSh1, hOfLtB, rfl⟩⟩
              rw [bv64_mul32_eq, bv32_zext64_toNat_tn _ hOf32]
              exact hArrB e.originFace hOfLtB
        · have hKp0 : e.kept = 0 :=
            nat_eq_zero_of_le1_ne1 hKpLe1
              (zext32_ne_const_tn hKp32 (c := 1) (by decide) hKpNe1Bv)
          fsteps_straight
          exact hJ0 (outCnt, ()) m ⟨rfl, by simp [hKp0],
            ⟨hKpLe1, hShLe1, fun h1 => absurd h1 (by rw [hKp0]; decide)⟩⟩
    · have hEnd : i.toNat = fmap.length := Nat.le_antisymm hiLe (by rwa [hLenF64] at hiGeBv)
      fguard_ok hFail => hOutC
      fsteps_straight
      refine hQ 1#64 (Or.inl rfl) fun _ => ?_
      have hCov : (fmap.filter fun e => e.kept == 1).length = namesC.length := by
        have h1 := congrArg BitVec.toNat hOutC
        rw [hOutEq, hEnd, List.take_length, hLenC64] at h1; exact h1
      obtain ⟨hEntries, hUniq⟩ := lineage_finalize (fun k hk => hPrev k (hEnd ▸ hk) hk)
      exact ⟨hFmapPos, hFeat32, hCov, hEntries, hUniq⟩

#assert_std3 brep_toponame_check_lineage_wp

/-! ## 7. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepTopoNameUnit`) -/

@[expose] public def brepTopoNameEnv : Env :=
  Env.ofTable brepTopoNameSpecs

public theorem brepTopoNameSegCert :
    SegCert [] brepTopoName_fns brepTopoNameSpecs := by
  intro Γ _ hOwn
  have hCmp : Γ.Has "brep_toponame_cmp" brepTopoNameCmpSpec :=
    hOwn.has (e := ⟨"brep_toponame_cmp", [i64, i64], [i64], brepTopoNameCmpSpec, false⟩)
      (by simp [brepTopoNameSpecs]) (by xfree)
  simp only [TableImpl, brepTopoName_fns, brepTopoNameSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_toponame_cmp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_toponame_map_check_sorted_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_toponame_bsearch_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_toponame_check_lineage_wp Γ⟩,
    trivial⟩

public theorem brepTopoNameMod_checkAcyclic : brepTopoNameMod.checkAcyclic = true := by
  decide +kernel

public theorem brepTopoName_allFns_wf : AllFns Fn.Wf brepTopoNameMod.fns := by
  simp only [AllFns, brepTopoNameMod, brepTopoName_fns]
  exact ⟨brep_toponame_cmp_wf, brep_toponame_map_check_sorted_wf,
    brep_toponame_bsearch_wf, brep_toponame_check_lineage_wf, trivial⟩

public theorem brepTopoNameSpecs_sigs :
    brepTopoNameSpecs.map SpecEntry.sig = brepTopoNameMod.fns.map Fn.sig := by
  rfl

public theorem brepTopoNameMod_ok :
    ModuleOk brepTopoNameEnv brepTopoNameMod :=
  ModuleOk.ofCanonicalSigs brepTopoNameMod_checkAcyclic brepTopoName_allFns_wf
    brepTopoNameSpecs_sigs fun Γ hSat => brepTopoNameSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepTopoNameUnit : QbeUnit :=
  ⟨brepTopoNameMod, brepTopoNameEnv, brepTopoNameMod_ok⟩

#assert_std3 brepTopoNameSegCert
#assert_std3 brepTopoNameMod_checkAcyclic
#assert_std3 brepTopoName_allFns_wf
#assert_std3 brepTopoNameSpecs_sigs
#assert_std3 brepTopoNameMod_ok
#assert_std3 brepTopoNameUnit

end LeanQbe.T.Examples.BRep.Proofs
