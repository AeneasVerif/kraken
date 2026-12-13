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

private theorem bv32_zext64_toNat_tn (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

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
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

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
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (FaceMapEntryAt p e ⋆ FaceMapArrayAt (p + 32#64) rest) m =
        (FaceMapEntryAt (p + BitVec.ofNat 64 (32 * (i + 1)))
          (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((FaceMapEntryAt p e ⋆ FaceMapArrayAt (p + 32#64) (rest.take i)) ⋆
          FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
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

/-! ## 3. `brep_toponame_cmp_wp` (`1`) -/

set_option maxHeartbeats 600000 in
public theorem brep_toponame_cmp_wp (Γ : Env) :
    ∀ xs m Q X, brepTopoNameCmpSpec xs m Q X →
      Func.wp Γ brep_toponame_cmp.body xs m Q X := by
  dsimp [brep_toponame_cmp]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, hQ⟩
  rcases hA with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, _ha7, la0, la1, la2, la3, la4, la5, la6, _la7⟩
  rcases hB with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, _hb7, lb0, lb1, lb2, lb3, lb4, lb5, lb6, _lb7⟩
  unfold Func.wp brep_toponame_cmp_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load32_tn la6; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_tn lb6
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : a.key.entityKind < b.key.entityKind := by omega
        have hcmp : topoKeyCmp a.key b.key = 0 := by unfold topoKeyCmp natCmp3; simp [hlt]
        simpa [hcmp] using hQ
    · ftactic =>
        have hgt : b.key.entityKind < a.key.entityKind := by omega
        have hcmp : topoKeyCmp a.key b.key = 2 := by
          unfold topoKeyCmp natCmp3; have hne : ¬ a.key.entityKind < b.key.entityKind := by omega
          simp [hne, hgt]
        simpa [hcmp] using hQ
    · ftactic =>
        have heq6 : a.key.entityKind = b.key.entityKind := by omega
        apply wp_load32_tn la0; sym => fsteps_nogrp; ftactic =>
        apply wp_load32_tn lb0
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : a.key.creatorFeature < b.key.creatorFeature := by omega
              have hcmp : topoKeyCmp a.key b.key = 0 := by
                unfold topoKeyCmp natCmp3; simp [heq6, hlt]
              simpa [hcmp] using hQ
          · ftactic =>
              have hgt : b.key.creatorFeature < a.key.creatorFeature := by omega
              have hcmp : topoKeyCmp a.key b.key = 2 := by
                unfold topoKeyCmp natCmp3
                have hne : ¬ a.key.creatorFeature < b.key.creatorFeature := by omega
                simp [heq6, hne, hgt]
              simpa [hcmp] using hQ
          · ftactic =>
              have heq0 : a.key.creatorFeature = b.key.creatorFeature := by omega
              apply wp_load32_tn la1; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_tn lb1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hlt : a.key.toolFeature < b.key.toolFeature := by omega
                    have hcmp : topoKeyCmp a.key b.key = 0 := by
                      unfold topoKeyCmp natCmp3; simp [heq6, heq0, hlt]
                    simpa [hcmp] using hQ
                · ftactic =>
                    have hgt : b.key.toolFeature < a.key.toolFeature := by omega
                    have hcmp : topoKeyCmp a.key b.key = 2 := by
                      unfold topoKeyCmp natCmp3
                      have hne : ¬ a.key.toolFeature < b.key.toolFeature := by omega
                      simp [heq6, heq0, hne, hgt]
                    simpa [hcmp] using hQ
                · ftactic =>
                    have heq1 : a.key.toolFeature = b.key.toolFeature := by omega
                    apply wp_load32_tn la2; sym => fsteps_nogrp; ftactic =>
                    apply wp_load32_tn lb2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hlt : a.key.surfKind < b.key.surfKind := by omega
                          have hcmp : topoKeyCmp a.key b.key = 0 := by
                            unfold topoKeyCmp natCmp3; simp [heq6, heq0, heq1, hlt]
                          simpa [hcmp] using hQ
                      · ftactic =>
                          have hgt : b.key.surfKind < a.key.surfKind := by omega
                          have hcmp : topoKeyCmp a.key b.key = 2 := by
                            unfold topoKeyCmp natCmp3
                            have hne : ¬ a.key.surfKind < b.key.surfKind := by omega
                            simp [heq6, heq0, heq1, hne, hgt]
                          simpa [hcmp] using hQ
                      · ftactic =>
                          have heq2 : a.key.surfKind = b.key.surfKind := by omega
                          apply wp_load32_tn la3; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_tn lb3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt : a.key.originFace < b.key.originFace := by omega
                                have hcmp : topoKeyCmp a.key b.key = 0 := by
                                  unfold topoKeyCmp natCmp3; simp [heq6, heq0, heq1, heq2, hlt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have hgt : b.key.originFace < a.key.originFace := by omega
                                have hcmp : topoKeyCmp a.key b.key = 2 := by
                                  unfold topoKeyCmp natCmp3
                                  have hne : ¬ a.key.originFace < b.key.originFace := by omega
                                  simp [heq6, heq0, heq1, heq2, hne, hgt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have heq3 : a.key.originFace = b.key.originFace := by omega
                                apply wp_load32_tn la4; sym => fsteps_nogrp; ftactic =>
                                apply wp_load32_tn lb4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hlt : a.key.cellRank < b.key.cellRank := by omega
                                      have hcmp : topoKeyCmp a.key b.key = 0 := by
                                        unfold topoKeyCmp natCmp3
                                        simp [heq6, heq0, heq1, heq2, heq3, hlt]
                                      simpa [hcmp] using hQ
                                  · ftactic =>
                                      have hgt : b.key.cellRank < a.key.cellRank := by omega
                                      have hcmp : topoKeyCmp a.key b.key = 2 := by
                                        unfold topoKeyCmp natCmp3
                                        have hne : ¬ a.key.cellRank < b.key.cellRank := by omega
                                        simp [heq6, heq0, heq1, heq2, heq3, hne, hgt]
                                      simpa [hcmp] using hQ
                                  · ftactic =>
                                      have heq4 : a.key.cellRank = b.key.cellRank := by omega
                                      apply wp_load32_tn la5; sym => fsteps_nogrp; ftactic =>
                                      apply wp_load32_tn lb5
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hlt : a.key.orientBit < b.key.orientBit := by omega
                                            have hcmp : topoKeyCmp a.key b.key = 0 := by
                                              unfold topoKeyCmp natCmp3
                                              simp [heq6, heq0, heq1, heq2, heq3, heq4, hlt]
                                            simpa [hcmp] using hQ
                                        · ftactic =>
                                            have hgt : b.key.orientBit < a.key.orientBit := by omega
                                            have hcmp : topoKeyCmp a.key b.key = 2 := by
                                              unfold topoKeyCmp natCmp3
                                              have hne : ¬ a.key.orientBit < b.key.orientBit := by
                                                omega
                                              simp [heq6, heq0, heq1, heq2, heq3, heq4, hne, hgt]
                                            simpa [hcmp] using hQ
                                        · ftactic =>
                                            have heq5 : a.key.orientBit = b.key.orientBit := by
                                              omega
                                            have hcmp : topoKeyCmp a.key b.key = 1 := by
                                              unfold topoKeyCmp natCmp3
                                              simp [heq6, heq0, heq1, heq2, heq3, heq4, heq5]
                                            simpa [hcmp] using hQ

#assert_std3 brep_toponame_cmp_wp

/-! ## 4. `brep_toponame_map_check_sorted_wp` (`2`) -/

public theorem brep_toponame_map_check_sorted_wp (Γ : Env)
    (hCmp : Γ.Has "brep_toponame_cmp" brepTopoNameCmpSpec) :
    ∀ xs m Q X, brepTopoNameMapCheckSortedSpec xs m Q X →
      Func.wp Γ brep_toponame_map_check_sorted.body xs m Q X := by
  dsimp [brep_toponame_map_check_sorted]
  rintro ⟨entriesPtr, nBv, ⟨⟩⟩ m Q X ⟨entries, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64 : (BitVec.ofNat 64 entries.length).toNat = entries.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_toponame_map_check_sorted_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        intro _
        have hle : entries.length ≤ 1 := by
          have : (BitVec.ofNat 64 entries.length).toNat ≤ (1 : BitVec 64).toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        intro i j hi hj hij; omega
    · ftactic =>
        have hGe2 : 2 ≤ entries.length := by
          have : ¬ (BitVec.ofNat 64 entries.length).toNat ≤ (1 : BitVec 64).toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        floop_inv
          (inv := fun (i, ()) ml =>
            ml = m ∧ i.toNat + 1 ≤ entries.length ∧
            ∀ (k : Nat), k < i.toNat → ∀ (hk : k + 1 < entries.length),
              topoKeyLt (entries[k]'(by omega)).key (entries[k + 1]'hk).key)
          (μ := fun (i, ()) => entries.length - (i.toNat + 1))
        · fjump
          have h0 : (0 : BitVec 64).toNat = 0 := rfl
          exact ⟨rfl, by omega, fun k hk _ => by omega⟩
        · rename_i ih hiLe hPrev
          have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat + 1 < entries.length := by
                  have hlt : (i + 1).toNat < (BitVec.ofNat 64 entries.length).toNat := by
                    assumption
                  change (i + 1#64).toNat < _ at hlt; omega
                have hAi : TopoNameAt (entriesPtr + i * (32 : BitVec 64))
                    (entries[i.toNat]'(by omega)) m := by
                  rw [bv64_mul32_eq]; exact hArr i.toNat (by omega)
                have hAi1 : TopoNameAt (entriesPtr + (i + 1) * (32 : BitVec 64))
                    (entries[i.toNat + 1]'hiLt) m := by
                  rw [bv64_mul32_eq]
                  change TopoNameAt (entriesPtr + BitVec.ofNat 64 (32 * (i + 1#64).toNat)) _ _
                  rw [hi1Nat]; exact hArr (i.toNat + 1) hiLt
                apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val]
                refine ⟨entries[i.toNat]'(by omega), entries[i.toNat + 1]'hiLt, hAi, hAi1, ?_⟩
                sym =>
                  fsteps
                  · ftactic => exact Or.inr rfl
                  · ftactic => intro h; exact absurd h (by decide)
                  · ftactic =>
                      change entries.length - ((i + 1#64).toNat + 1) <
                        entries.length - (i.toNat + 1)
                      omega
                  · ftactic =>
                      have hZero : topoKeyCmp (entries[i.toNat]'(by omega)).key
                          (entries[i.toNat + 1]'hiLt).key = 0 := by
                        have hbv : BitVec.ofNat 64 (topoKeyCmp (entries[i.toNat]'(by omega)).key
                            (entries[i.toNat + 1]'hiLt).key) = 0 := by assumption
                        have hnat := congrArg BitVec.toNat hbv
                        rcases topoKeyCmp_values (entries[i.toNat]'(by omega)).key
                            (entries[i.toNat + 1]'hiLt).key with h | h | h <;> simp [h] at hnat ⊢
                      exact ⟨rfl, by change (i + 1#64).toNat + 1 ≤ _; omega, fun k hk hkL => by
                        change k < (i + 1#64).toNat at hk
                        by_cases hkeq : k = i.toNat
                        · subst hkeq; exact hZero
                        · exact hPrev k (by omega) hkL⟩
            · ftactic => exact Or.inl rfl
            · ftactic =>
                intro _
                have hEnd : i.toNat + 1 = entries.length := by
                  have hge : ¬ (i + 1).toNat < (BitVec.ofNat 64 entries.length).toNat := by
                    assumption
                  change ¬ (i + 1#64).toNat < _ at hge; omega
                exact topoMapSorted_of_adj entries fun k hk => hPrev k (by omega) hk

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

public theorem brep_toponame_bsearch_wp (Γ : Env)
    (hCmp : Γ.Has "brep_toponame_cmp" brepTopoNameCmpSpec) :
    ∀ xs m Q X, brepTopoNameBsearchSpec xs m Q X →
      Func.wp Γ brep_toponame_bsearch.body xs m Q X := by
  dsimp [brep_toponame_bsearch]
  rintro ⟨entriesPtr, nBv, keyPtr, ⟨⟩⟩ m Q X ⟨entries, key, rfl, ⟨hLen, hArr⟩, hKey, hSorted, hQ⟩
  have hLen64 : (BitVec.ofNat 64 entries.length).toNat = entries.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_toponame_bsearch_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (lo, hi, ()) ml =>
          ml = m ∧ lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ entries.length ∧
          (∀ (i : Nat) (hi' : i < entries.length), i < lo.toNat →
            topoKeyLt (entries[i]'hi').key key.key) ∧
          (∀ (i : Nat) (hi' : i < entries.length), hi.toNat ≤ i →
            topoKeyLt key.key (entries[i]'hi').key))
        (μ := fun (lo, hi, ()) => hi.toNat - lo.toNat)
      · fjump
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, by omega, by omega,
          fun i _ hi' => by omega,
          fun i hi' hge => by omega⟩
      · rename_i ih hLoHi hHiLen hLeft hRight
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hLoLtHi : lo.toNat < hi.toNat := by assumption
              let mid : BitVec 64 := lo + ((hi - lo) >>> (1 : BitVec 64))
              have hMidNat : mid.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 :=
                bv64_mid_toNat hLoLtHi
              have hMidBounds : lo.toNat ≤ mid.toNat ∧ mid.toNat < hi.toNat := by omega
              have hMidLtLen : mid.toNat < entries.length := by omega
              have hMidExpr :
                  lo.toNat +
                    ((18446744073709551616 - lo.toNat + hi.toNat) % 18446744073709551616) >>>
                      (1 : Nat) = mid.toNat := by
                have hmod :
                    (18446744073709551616 - lo.toNat + hi.toNat) % 18446744073709551616 =
                      hi.toNat - lo.toNat := by
                  have := hi.isLt; omega
                rw [hmod, Nat.shiftRight_eq_div_pow, hMidNat]
              have hAmid : TopoNameAt (entriesPtr + mid * (32 : BitVec 64))
                  (entries[mid.toNat]'hMidLtLen) m := by
                rw [bv64_mul32_eq]; exact hArr mid.toNat hMidLtLen
              apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val]
              refine ⟨entries[mid.toNat]'hMidLtLen, key, hAmid, hKey, ?_⟩
              sym =>
                fsteps
                · ftactic =>
                    change lo.toNat +
                      ((18446744073709551616 - lo.toNat + hi.toNat) % 18446744073709551616) >>>
                        (1 : Nat) ≤ entries.length
                    rw [hMidExpr]; omega
                · ftactic =>
                    intro hlt
                    have hEq1 : topoKeyCmp (entries[mid.toNat]'hMidLtLen).key key.key = 1 := by
                      have hbv : BitVec.ofNat 64
                          (topoKeyCmp (entries[mid.toNat]'hMidLtLen).key key.key) = 1 := by
                        assumption
                      have hnat := congrArg BitVec.toNat hbv
                      rcases topoKeyCmp_values (entries[mid.toNat]'hMidLtLen).key key.key with
                        h | h | h <;> simp [h] at hnat ⊢
                    have hKeyEq : (entries[mid.toNat]'hMidLtLen).key = key.key :=
                      (topoKeyCmp_eq_one_iff _ _).mp hEq1
                    simpa [hMidExpr] using hKeyEq
                · ftactic =>
                    intro heq
                    change lo.toNat +
                      ((18446744073709551616 - lo.toNat + hi.toNat) % 18446744073709551616) >>>
                        (1 : Nat) = entries.length at heq
                    rw [hMidExpr] at heq; omega
                · ftactic =>
                    have hMid1Nat : (mid + 1#64).toNat = mid.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    change hi.toNat - (mid + 1#64).toNat < hi.toNat - lo.toNat; omega
                · ftactic =>
                    have hLt0 : topoKeyLt (entries[mid.toNat]'hMidLtLen).key key.key := by
                      have hbv : BitVec.ofNat 64
                          (topoKeyCmp (entries[mid.toNat]'hMidLtLen).key key.key) = 0 := by
                        assumption
                      have hnat := congrArg BitVec.toNat hbv
                      rcases topoKeyCmp_values (entries[mid.toNat]'hMidLtLen).key key.key with
                        h | h | h <;> simp [h] at hnat ⊢
                      exact h
                    have hMid1Nat : (mid + 1#64).toNat = mid.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨rfl, by change (mid + 1#64).toNat ≤ _; omega, hHiLen, ?_, hRight⟩
                    intro i hi' hiLt
                    change i < (mid + 1#64).toNat at hiLt
                    by_cases hEqMid : i = mid.toNat
                    · subst hEqMid; exact hLt0
                    · exact topoKeyLt_trans (hSorted i mid.toNat hi' hMidLtLen (by omega)) hLt0
                · ftactic =>
                    change mid.toNat - lo.toNat < hi.toNat - lo.toNat; omega
                · ftactic =>
                    have hGt2 : topoKeyCmp (entries[mid.toNat]'hMidLtLen).key key.key = 2 := by
                      have hne1 : ¬ BitVec.ofNat 64
                          (topoKeyCmp (entries[mid.toNat]'hMidLtLen).key key.key) = 1 := by
                        assumption
                      have hne0 : ¬ BitVec.ofNat 64
                          (topoKeyCmp (entries[mid.toNat]'hMidLtLen).key key.key) = 0 := by
                        assumption
                      rcases topoKeyCmp_values (entries[mid.toNat]'hMidLtLen).key key.key with
                        h | h | h
                      · exact absurd (by simp [h]) hne0
                      · exact absurd (by simp [h]) hne1
                      · exact h
                    have hKeyLtMid : topoKeyLt key.key (entries[mid.toNat]'hMidLtLen).key :=
                      (topoKeyCmp_gt_iff_lt _ _).mp hGt2
                    refine ⟨rfl, by change lo.toNat ≤ mid.toNat; omega,
                      by change mid.toNat ≤ entries.length; omega, hLeft, ?_⟩
                    intro i hi' hiGe
                    change mid.toNat ≤ i at hiGe
                    by_cases hEqMid : i = mid.toNat
                    · subst hEqMid; exact hKeyLtMid
                    · exact topoKeyLt_trans hKeyLtMid (hSorted mid.toNat i hMidLtLen hi' (by omega))
          · ftactic => exact Nat.le_refl _
          · ftactic => intro h; exact absurd h (Nat.lt_irrefl _)
          · ftactic =>
              intro _ i hi'
              have hEq : lo.toNat = hi.toNat := by
                have : ¬ lo.toNat < hi.toNat := by assumption
                omega
              by_cases hlt : i < lo.toNat
              · exact topoKeyLt_ne (hLeft i hi' hlt)
              · exact Ne.symm (topoKeyLt_ne (hRight i hi' (by omega)))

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
    (hne : ¬ BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 c) : a ≠ c := by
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

private theorem bv64_ofNat_toNat_tn {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_add1_toNat_tn {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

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

set_option maxHeartbeats 1200000 in
public theorem brep_toponame_check_lineage_wp (Γ : Env) :
    ∀ xs m Q X, brepTopoNameCheckLineageSpec xs m Q X →
      Func.wp Γ brep_toponame_check_lineage.body xs m Q X := by
  dsimp [brep_toponame_check_lineage]
  rintro ⟨viewPtr, fmapPtr, nFmapBv, featIdBv, ⟨⟩⟩ m Q X
    ⟨namesA, namesB, namesC, fmap, R, hLenF, rfl, hView, hFmap, hQ⟩
  rcases hView with ⟨pa, pb, pc, lv0, lv1, lv2, lv3, lv4, lv5,
    ⟨hLenA, hArrA⟩, ⟨hLenB, hArrB⟩, ⟨hLenC, hArrC⟩⟩
  have hLenF64 := bv64_ofNat_toNat_tn (n := fmap.length) (by omega)
  have hLenA64 := bv64_ofNat_toNat_tn (n := namesA.length) (by omega)
  have hLenB64 := bv64_ofNat_toNat_tn (n := namesB.length) (by omega)
  have hLenC64 := bv64_ofNat_toNat_tn (n := namesC.length) (by omega)
  unfold Func.wp brep_toponame_check_lineage_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
    ftactic =>
      have hFmapPos : 0 < fmap.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 fmap.length ≠ 0#64 := by assumption
        have hz : fmap.length = 0 := by omega
        exact hne (by simp [hz])
      have hFeat32 : featIdBv.toNat < 2 ^ 32 := by
        have hlt : ¬ (0x100000000 : BitVec 64).toNat ≤ featIdBv.toNat := by assumption
        have hM : (0x100000000 : BitVec 64).toNat = 2 ^ 32 := rfl; omega
      apply wp_load64_tn lv0; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_tn lv1; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_tn lv2; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_tn lv3; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_tn lv4; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_tn lv5; sym => fsteps_nogrp; ftactic =>
      floop_inv
        (inv := fun (outCnt, i, ()) ml =>
          ml = m ∧ i.toNat ≤ fmap.length ∧
          outCnt.toNat = ((fmap.take i.toNat).filter fun e => e.kept == 1).length ∧
          ∀ (k : Nat), k < i.toNat → ∀ (hk : k < fmap.length),
            LineageEntryOk namesA namesB namesC fmap featIdBv.toNat k hk)
        (μ := fun (_, i, ()) => fmap.length - i.toNat)
      · fjump
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, Nat.zero_le _, by simp, fun k hk _ => by omega⟩
      · rename_i ih hiLe hOutEq hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < fmap.length := by
                have : i.toNat < (BitVec.ofNat 64 fmap.length).toNat := by assumption
                omega
              have hOutLeI : outCnt.toNat ≤ i.toNat := by
                rw [hOutEq]
                exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
              have hi1Nat := bv64_add1_toNat_tn (x := i) (by omega)
              have hOut1Nat := bv64_add1_toNat_tn (x := outCnt) (by omega)
              let e := fmap[i.toNat]'hiLt
              have hLd := faceMapArrayAt_loads_tn hFmap i hiLt
              rcases hLd with ⟨hSh32, hOf32, hKp32, hOut32, hFl32, lSh, lOf, lKp, lOut, lFl⟩
              apply wp_load32_tn lKp; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_tn lSh
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  have hKpLe1 : e.kept ≤ 1 := by dsimp only [e]; omega
                  have hShLe1 : e.originShell ≤ 1 := by dsimp only [e]; omega
                  -- Join `if (kept == 1ULL) { ... out_cnt++; }` before `i = i + 1ULL;`
                  apply wp_join_group (ts := [i64])
                    (P := fun (outNxt, ()) ml =>
                      m = ml ∧
                      outNxt.toNat = outCnt.toNat + (if e.kept == 1 then 1 else 0) ∧
                      LineageEntryOk namesA namesB namesC fmap featIdBv.toNat i.toNat hiLt)
                  · rintro _J0 ⟨outNxt, ⟨⟩⟩ ml ⟨rfl, hOutN, hCur⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          change fmap.length - (i + 1#64).toNat < fmap.length - i.toNat; omega
                      · ftactic =>
                          exact ⟨rfl, lineage_outer_step_tn hiLt hi1Nat hOutEq hOutN hCur hPrev⟩
                  · intro J0 hJ0
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hKp1 : e.kept = 1 := by
                            simpa using zext32_toNat_eq_tn hKp32 (b := 1) (by assumption)
                          apply wp_load32_tn lOf; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_tn lOut; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_tn lFl
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            ftactic =>
                              have hFlLe1 : e.flipOrient ≤ 1 := by dsimp only [e]; omega
                              have hOutEqC : e.outFace = outCnt.toNat :=
                                zext32_toNat_eq_tn hOut32 (by assumption)
                              have hOutLt : e.outFace < namesC.length := by
                                have hc : ¬ namesC.length % 2 ^ 64 ≤
                                    e.outFace % 2 ^ 32 % 2 ^ 64 := by assumption
                                dsimp only [e] at hc ⊢; omega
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
                                    (pc + BitVec.zeroExtend 64 (BitVec.ofNat 32 e.outFace) *
                                      (32 : BitVec 64))
                                    (namesC[e.outFace]'hOutLt) m := by
                                  rw [bv64_mul32_eq, bv32_zext64_toNat_tn _ hOut32]
                                  exact hArrC e.outFace hOutLt
                                rcases hPar with ⟨hp0, hp1, hp2, hp3, _hp4, hp5, hp6, _hp7,
                                  lp0, lp1, lp2, lp3, _lp4, lp5, lp6, _lp7⟩
                                rcases hCh with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
                                  lc0, lc1, lc2, lc3, lc4, lc5, lc6, lc7⟩
                                sym => fsteps_nogrp; ftactic =>
                                apply wp_load32_tn lp5
                                sym =>
                                  fsteps_nogrp
                                  all_goals try (ftactic =>
                                    first | exact Or.inr rfl |
                                      (intro h; exact absurd h (by decide)))
                                  ftactic =>
                                have hpOriLe1 : parM.key.orientBit ≤ 1 := by omega
                                apply wp_load32_tn lc6
                                sym =>
                                  fsteps_nogrp
                                  all_goals try (ftactic =>
                                    first | exact Or.inr rfl |
                                      (intro h; exact absurd h (by decide)))
                                  ftactic =>
                                apply wp_load32_tn lp6
                                sym =>
                                  fsteps_nogrp
                                  all_goals try (ftactic =>
                                    first | exact Or.inr rfl |
                                      (intro h; exact absurd h (by decide)))
                                  ftactic =>
                                have hKind0 : (namesC[e.outFace]'hOutLt).key.entityKind = 0 := by
                                  simpa using zext32_toNat_eq_tn hc6 (b := 0) (by assumption)
                                have hEqKind : (namesC[e.outFace]'hOutLt).key.entityKind =
                                    parM.key.entityKind :=
                                  (bv64_zext32_eq_iff hc6 hp6).mp (by assumption)
                                apply wp_load32_tn lc0; sym => fsteps_nogrp; ftactic =>
                                apply wp_load32_tn lp0
                                sym =>
                                  fsteps_nogrp
                                  all_goals try (ftactic =>
                                    first | exact Or.inr rfl |
                                      (intro h; exact absurd h (by decide)))
                                  ftactic =>
                                have hEqCreator : (namesC[e.outFace]'hOutLt).key.creatorFeature =
                                    parM.key.creatorFeature :=
                                  (bv64_zext32_eq_iff hc0 hp0).mp (by assumption)
                                apply wp_load32_tn lc1; sym => fsteps_nogrp; ftactic =>
                                apply wp_join_group (ts := [])
                                  (P := fun _ ml => m = ml ∧
                                    ((namesC[e.outFace]'hOutLt).key.toolFeature =
                                        parM.key.toolFeature ∨
                                     (namesC[e.outFace]'hOutLt).key.toolFeature =
                                        featIdBv.toNat))
                                · rintro _J2 ⟨⟩ ml ⟨rfl, hToolOk⟩
                                  dsimp only [Blocks.get]
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_load32_tn lc2; sym => fsteps_nogrp; ftactic =>
                                  apply wp_load32_tn lp2
                                  sym =>
                                    fsteps_nogrp
                                    all_goals try (ftactic =>
                                      first | exact Or.inr rfl |
                                        (intro h; exact absurd h (by decide)))
                                    ftactic =>
                                  have hEqSurf : (namesC[e.outFace]'hOutLt).key.surfKind =
                                      parM.key.surfKind :=
                                    (bv64_zext32_eq_iff hc2 hp2).mp (by assumption)
                                  apply wp_load32_tn lc3; sym => fsteps_nogrp; ftactic =>
                                  apply wp_load32_tn lp3
                                  sym =>
                                    fsteps_nogrp
                                    all_goals try (ftactic =>
                                      first | exact Or.inr rfl |
                                        (intro h; exact absurd h (by decide)))
                                    ftactic =>
                                  have hEqOrig : (namesC[e.outFace]'hOutLt).key.originFace =
                                      parM.key.originFace :=
                                    (bv64_zext32_eq_iff hc3 hp3).mp (by assumption)
                                  apply wp_load32_tn lc5
                                  sym =>
                                    fsteps_nogrp
                                    all_goals try (ftactic =>
                                      first | exact Or.inr rfl |
                                        (intro h; exact absurd h (by decide)))
                                    ftactic =>
                                  have hEqOri : (namesC[e.outFace]'hOutLt).key.orientBit =
                                      (if e.flipOrient = 0 then parM.key.orientBit
                                       else 1 - parM.key.orientBit) :=
                                    bv64_xor_eq_ori_tn hc5 hpOriLe1 hFlLe1 (by assumption)
                                  apply wp_load32_tn lc7
                                  sym =>
                                    fsteps_nogrp
                                    all_goals try (ftactic =>
                                      first | exact Or.inr rfl |
                                        (intro h; exact absurd h (by decide)))
                                    ftactic =>
                                  have hEqIdx : (namesC[e.outFace]'hOutLt).entityIdx = e.outFace :=
                                    (bv64_zext32_eq_iff hc7 hOut32).mp (by assumption)
                                  apply wp_load32_tn lc4; sym => fsteps_nogrp; ftactic =>
                                  -- Scan `j < i` for `(origin_shell, origin_face, cell_rank)` uniq
                                  floop_inv
                                    (inv := fun (j, ()) ml =>
                                      ml = m ∧ j.toNat ≤ i.toNat ∧
                                      ∀ (k : Nat), k < j.toNat → ∀ (hkF : k < fmap.length),
                                        let ek := fmap[k]'hkF
                                        ek.kept = 1 →
                                        ek.originShell = e.originShell →
                                        ek.originFace = e.originFace →
                                        ∀ (hOutK : ek.outFace < namesC.length),
                                          (namesC[ek.outFace]'hOutK).key.cellRank ≠
                                            (namesC[e.outFace]'hOutLt).key.cellRank)
                                    (μ := fun (j, ()) => i.toNat - j.toNat)
                                  · fjump
                                    have h0 : (0 : BitVec 64).toNat = 0 := rfl
                                    exact ⟨rfl, Nat.zero_le _, fun k hk => by omega⟩
                                  · rename_i ihJ hjLe hUniqCur
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hjLt : j.toNat < i.toNat := by assumption
                                          have hjLtF : j.toNat < fmap.length := by omega
                                          have hj1 := bv64_add1_toNat_tn (x := j) (by omega)
                                          have hLdJ := faceMapArrayAt_loads_tn hFmap j hjLtF
                                          rcases hLdJ with ⟨hjSh32, hjOf32, hjKp32, hjOut32, _,
                                            ljSh, ljOf, ljKp, ljOut, _⟩
                                          let ej := fmap[j.toNat]'hjLtF
                                          have hDecJ : i.toNat - (j + 1#64).toNat <
                                              i.toNat - j.toNat := by omega
                                          sym => fsteps; ftactic =>
                                          apply wp_load32_tn ljKp
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hjKp1 : ej.kept = 1 :=
                                                  (bv32_ofNat_eq_iff_tn hjKp32 (by decide)).mp
                                                    (by assumption)
                                                apply wp_load32_tn ljSh
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      apply wp_load32_tn ljOf
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            rcases (hPrev j.toNat hjLt hjLtF).2.2
                                                              hjKp1 with ⟨_, hOutJ, _⟩
                                                            apply wp_load32_tn ljOut
                                                            sym => fsteps_nogrp; ftactic =>
                                                            have hChJ : TopoNameAt
                                                                (pc + BitVec.zeroExtend 64
                                                                  (BitVec.ofNat 32 ej.outFace) *
                                                                  (32 : BitVec 64))
                                                                (namesC[ej.outFace]'hOutJ) m := by
                                                              rw [bv64_mul32_eq,
                                                                bv32_zext64_toNat_tn _ hjOut32]
                                                              exact hArrC ej.outFace hOutJ
                                                            rcases hChJ with
                                                              ⟨_, _, _, _, hjRk32, _, _, _,
                                                               _, _, _, _, ljRk, _, _, _⟩
                                                            apply wp_load32_tn ljRk
                                                            sym =>
                                                              fsteps_nogrp
                                                              all_goals try (ftactic =>
                                                                first
                                                                | exact Or.inr rfl
                                                                | (intro h; exact absurd h
                                                                    (by decide)))
                                                              · ftactic => exact hDecJ
                                                              · ftactic =>
                                                                  refine ⟨rfl,
                                                                    by change (j + 1#64).toNat ≤ _
                                                                       omega,
                                                                    ?_⟩
                                                                  change ∀ k < (j + 1#64).toNat, _
                                                                  rw [hj1]
                                                                  refine rank_uniq_step_tn
                                                                    (hOutLt := hOutLt) hjLtF
                                                                    hUniqCur
                                                                    fun _ _ _ _ heq => ?_
                                                                  exact (by assumption :
                                                                    BitVec.ofNat 32
                                                                      (namesC[ej.outFace]'hOutJ
                                                                        ).key.cellRank ≠
                                                                    BitVec.ofNat 32
                                                                      (namesC[e.outFace]'hOutLt
                                                                        ).key.cellRank)
                                                                    ((bv32_ofNat_eq_iff_tn
                                                                      hjRk32 hc4).mpr heq)
                                                        · ftactic => exact hDecJ
                                                        · ftactic =>
                                                            refine ⟨rfl,
                                                              by change (j + 1#64).toNat ≤ _; omega,
                                                              ?_⟩
                                                            change ∀ k < (j + 1#64).toNat, _
                                                            rw [hj1]
                                                            refine rank_uniq_step_tn
                                                              (hOutLt := hOutLt) hjLtF hUniqCur
                                                              fun _ _ hof _ => False.elim ?_
                                                            exact (by assumption :
                                                              BitVec.zeroExtend 64
                                                                (BitVec.ofNat 32 ej.originFace) ≠
                                                              BitVec.zeroExtend 64
                                                                (BitVec.ofNat 32 e.originFace))
                                                              ((bv64_zext32_eq_iff
                                                                hjOf32 hOf32).mpr hof)
                                                  · ftactic => exact hDecJ
                                                  · ftactic =>
                                                      refine ⟨rfl,
                                                        by change (j + 1#64).toNat ≤ _; omega, ?_⟩
                                                      change ∀ k < (j + 1#64).toNat, _
                                                      rw [hj1]
                                                      refine rank_uniq_step_tn (hOutLt := hOutLt)
                                                        hjLtF hUniqCur
                                                        fun _ hsh _ _ => False.elim ?_
                                                      exact (by assumption :
                                                        BitVec.zeroExtend 64
                                                          (BitVec.ofNat 32 ej.originShell) ≠
                                                        BitVec.zeroExtend 64
                                                          (BitVec.ofNat 32 e.originShell))
                                                        ((bv64_zext32_eq_iff hjSh32 hSh32).mpr hsh)
                                            · ftactic => exact hDecJ
                                            · ftactic =>
                                                refine ⟨rfl,
                                                  by change (j + 1#64).toNat ≤ _; omega, ?_⟩
                                                change ∀ k < (j + 1#64).toNat, _
                                                rw [hj1]
                                                refine rank_uniq_step_tn (hOutLt := hOutLt)
                                                  hjLtF hUniqCur fun hkp _ _ _ => False.elim ?_
                                                exact (by assumption : BitVec.ofNat 32 ej.kept ≠
                                                    1#32)
                                                  ((bv32_ofNat_eq_iff_tn hjKp32 (by decide)).mpr
                                                    hkp)
                                      · ftactic =>
                                          have hjEnd : j.toNat = i.toNat := by
                                            have : ¬ j.toNat < i.toNat := by assumption
                                            omega
                                          have hLin : TopoLineagePreserved parM
                                              (namesC[e.outFace]'hOutLt)
                                              e.flipOrient featIdBv.toNat e.outFace :=
                                            ⟨hpOriLe1, hFlLe1, hKind0, hEqKind, hEqCreator,
                                             hToolOk, hEqSurf, hEqOrig, hEqOri, hEqIdx⟩
                                          refine ⟨rfl, by simp [hKp1, hOut1Nat],
                                            ⟨hKpLe1, hShLe1, fun _ =>
                                              ⟨by rw [hOutEqC, hOutEq], hOutLt, ?_,
                                                fun k hk => hUniqCur k (by omega) (by omega)⟩⟩⟩
                                          rcases hParSrc with ⟨hSh0, hA, rfl⟩ | ⟨hSh1, hB, rfl⟩
                                          · exact Or.inl ⟨hSh0, hA, hLin⟩
                                          · exact Or.inr ⟨hSh1, hB, hLin⟩
                                · intro J2 hJ2
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_load32_tn lp1
                                  sym =>
                                    fsteps_nogrp
                                    all_goals try (ftactic =>
                                      first | exact Or.inr rfl |
                                        (intro h; exact absurd h (by decide)))
                                    · ftactic =>
                                        exact ⟨rfl, Or.inr (zext32_toNat_eq_tn hc1 (by assumption))⟩
                                    · ftactic =>
                                        exact ⟨rfl,
                                          Or.inl ((bv64_zext32_eq_iff hc1 hp1).mp (by assumption))⟩
                              · intro J1 hJ1
                                sym =>
                                  fsteps_nogrp
                                  all_goals try (ftactic =>
                                    first | exact Or.inr rfl |
                                      (intro h; exact absurd h (by decide)))
                                  · ftactic =>
                                      have hSh0 : e.originShell = 0 := by
                                        simpa using zext32_toNat_eq_tn hSh32 (b := 0)
                                          (by assumption)
                                      have hOfLtA : e.originFace < namesA.length := by
                                        have hc : ¬ namesA.length % 2 ^ 64 ≤
                                            e.originFace % 2 ^ 32 % 2 ^ 64 := by assumption
                                        dsimp only [e] at hc ⊢; omega
                                      refine ⟨rfl, namesA[e.originFace]'hOfLtA, ?_,
                                        Or.inl ⟨hSh0, hOfLtA, rfl⟩⟩
                                      rw [bv64_mul32_eq, bv32_zext64_toNat_tn _ hOf32]
                                      exact hArrA e.originFace hOfLtA
                                  · ftactic =>
                                      have hSh1 : e.originShell = 1 := by
                                        have hne0 : e.originShell ≠ 0 :=
                                          zext32_ne_const_tn hSh32 (c := 0) (by decide)
                                            (by assumption)
                                        omega
                                      have hOfLtB : e.originFace < namesB.length := by
                                        have hc : ¬ namesB.length % 2 ^ 64 ≤
                                            e.originFace % 2 ^ 32 % 2 ^ 64 := by assumption
                                        dsimp only [e] at hc ⊢; omega
                                      refine ⟨rfl, namesB[e.originFace]'hOfLtB, ?_,
                                        Or.inr ⟨hSh1, hOfLtB, rfl⟩⟩
                                      rw [bv64_mul32_eq, bv32_zext64_toNat_tn _ hOf32]
                                      exact hArrB e.originFace hOfLtB
                      · ftactic =>
                          have hKp0 : e.kept = 0 := by
                            have hne1 : e.kept ≠ 1 :=
                              zext32_ne_const_tn hKp32 (c := 1) (by decide) (by assumption)
                            omega
                          exact ⟨rfl, by simp [hKp0],
                            ⟨hKpLe1, hShLe1,
                              fun h1 => absurd h1 (by dsimp only [e] at hKp0; omega)⟩⟩
          · ftactic => exact Or.inr rfl
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              intro _
              have hEnd : i.toNat = fmap.length := by
                have : ¬ i.toNat < (BitVec.ofNat 64 fmap.length).toNat := by assumption
                omega
              have hOutC : outCnt = BitVec.ofNat 64 namesC.length := by assumption
              have hCov : (fmap.filter fun e => e.kept == 1).length = namesC.length := by
                have h1 := congrArg BitVec.toNat hOutC
                rw [hOutEq, hEnd, List.take_length, hLenC64] at h1; exact h1
              obtain ⟨hEntries, hUniq⟩ := lineage_finalize (fun k hk => hPrev k (by omega) hk)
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
