/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import Kraken.Separation

/-!
# FrameCalc WP Proof: `Core/Level.lean:lk_level_norm_lt` (`ProofsCoreAlgLevelNormLt.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proof for
`Core/Level.lean:lk_level_norm_lt` against `lkLevelNormLtLex` (matching `lkLevelNormLtCore`
in `Core/Spec.lean` with root-to-leaf lexicographic `lkNameLexCmp a b == .lt`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open scoped LeanQbe.T.FC

public section

/-! ## 1. `lkLevelNormLtLex` Specification & Pure Helpers -/

private theorem lkLevel_getLevelOffset_sizeOf_le' (t : LkLevel) :
    sizeOf t.getLevelOffset ≤ sizeOf t := by
  induction t with
  | succ _ ih => simp [LkLevel.getLevelOffset]; omega
  | _ => simp [LkLevel.getLevelOffset]

/-- Total order on universe levels matching `Core/Level.lean:lk_level_norm_lt`: identical to
`lkLevelNormLtCore` in `Core/Spec.lean`, using `lkNameLexCmp a b == .lt` matching
`Core/Name.lean:lk_name_lt`. -/
@[expose] def lkLevelNormLtLexCore (u v : LkLevel) : Bool :=
  let bu := u.getLevelOffset
  let bv := v.getLevelOffset
  if bu == bv then u.getOffset < v.getOffset
  else match _hu : bu, _hv : bv with
  | .param a, .param b => lkNameLexCmp a b == .lt
  | .mvar a, .mvar b => lkNameLexCmp a b == .lt
  | .max a1 a2, .max b1 b2 =>
    if a1 == b1 then lkLevelNormLtLexCore a2 b2 else lkLevelNormLtLexCore a1 b1
  | .imax a1 a2, .imax b1 b2 =>
    if a1 == b1 then lkLevelNormLtLexCore a2 b2 else lkLevelNormLtLexCore a1 b1
  | _, _ => lkLevelCtorRank bu < lkLevelCtorRank bv
termination_by sizeOf u + sizeOf v
decreasing_by
  all_goals
    have hlu := lkLevel_getLevelOffset_sizeOf_le' u
    have hlv := lkLevel_getLevelOffset_sizeOf_le' v
    dsimp only [bu, bv] at _hu _hv
    rw [_hu] at hlu
    rw [_hv] at hlv
    simp only [LkLevel.max.sizeOf_spec, LkLevel.imax.sizeOf_spec] at hlu hlv
    omega

/-- Top-level level normalization comparator matching `Core/Level.lean:lk_level_norm_lt`. -/
@[expose] def lkLevelNormLtLex (u v : LkLevel) : Bool :=
  lkLevelNormLtLexCore u v

private theorem list_nodup_not_mem_erase :
    ∀ {xs : List Nat} {a : Nat}, xs.Nodup → a ∉ xs.erase a
  | [], _, _ => by simp
  | x :: xs, a, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, hnd.1]
    · simp only [List.erase_cons, beq_iff_eq, hxa, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, list_nodup_not_mem_erase hnd.2⟩

private theorem list_nodup_length_le :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.mem_cons_self)) (Nat.not_lt_zero _)
  | N + 1, xs, hnd, hlt => by
    by_cases hmem : N ∈ xs
    · have hnd' : (xs.erase N).Nodup := hnd.erase N
      have hlen : (xs.erase N).length = xs.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem
      have hlt' : ∀ x ∈ xs.erase N, x < N := fun x hx => by
        have hne : x ≠ N := fun heq => list_nodup_not_mem_erase hnd (heq ▸ hx)
        have hxin : x ∈ xs := List.mem_of_mem_erase hx
        have := hlt x hxin; omega
      have ih := list_nodup_length_le N (xs.erase N) hnd' hlt'
      omega
    · have hlt' : ∀ x ∈ xs, x < N := fun x hx => by
        have hne : x ≠ N := fun heq => hmem (heq ▸ hx)
        have := hlt x hx; omega
      exact Nat.le_trans (list_nodup_length_le N xs hnd hlt') (Nat.le_succ N)

/-- Any `LkLevel` realized in a deterministic `mR` has strictly fewer than `2^64` nested `.succ`
constructors (pigeonhole over non-scalar `BitVec 64` pointers). -/
theorem lkLevelMemAt_getOffset_lt {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hDet : LkLevelMemDet NatAt m) {u : LkLevel} {p : BitVec 64}
    (hu : lkLevelMemAt NatAt m u p) : u.getOffset < 2 ^ 64 := by
  have hchain : ∀ (u : LkLevel) (p : BitVec 64), lkLevelMemAt NatAt m u p →
      ∃ xs : List Nat, xs.length = u.getOffset ∧ xs.Nodup ∧
        (∀ n ∈ xs, n < 2 ^ 64 ∧ n ≠ 1) ∧
        (∀ n ∈ xs, ∃ v, v.getOffset ≤ u.getOffset ∧
          lkLevelMemAt NatAt m v (BitVec.ofNat 64 n)) := by
    intro u; induction u with
    | succ u' ih =>
      intro p hp
      have hp_full : lkLevelMemAt NatAt m (.succ u') p := hp
      rcases hp with ⟨hns, _, up, _, _, _, _, hu'⟩
      obtain ⟨xs, hlen, hnd, hlt, hmem⟩ := ih up hu'
      have hne1 : p.toNat ≠ 1 := fun h => by
        have hp1 : p = 1#64 := BitVec.eq_of_toNat_eq h
        subst hp1; exact absurd hns (by decide)
      have hnotin : p.toNat ∉ xs := fun hin => by
        obtain ⟨v, hle, hv⟩ := hmem p.toNat hin
        have hv' : lkLevelMemAt NatAt m v p := by simpa using hv
        have heq : v = .succ u' := hDet p v (.succ u') hv' hp_full
        subst heq; simp [LkLevel.getOffset] at hle; omega
      refine ⟨p.toNat :: xs, by simp [LkLevel.getOffset, hlen],
        List.nodup_cons.mpr ⟨hnotin, hnd⟩, ?_, ?_⟩
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | hn'
        · exact ⟨p.isLt, hne1⟩
        · exact hlt n hn'
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | hn'
        · exact ⟨.succ u', Nat.le_refl _, by simpa using hp_full⟩
        · obtain ⟨v, hle, hv⟩ := hmem n hn'
          exact ⟨v, Nat.le_trans hle (Nat.le_succ _), hv⟩
    | _ =>
      intro _ _
      exact ⟨[], by simp [LkLevel.getOffset], List.nodup_nil,
        fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨xs, hlen, hnd, hlt, _⟩ := hchain u p hu
  have h1notin : 1 ∉ xs := fun h => (hlt 1 h).2 rfl
  have hle := list_nodup_length_le (2 ^ 64) (1 :: xs) (List.nodup_cons.mpr ⟨h1notin, hnd⟩)
    (fun n hn => by
      rcases List.mem_cons.mp hn with rfl | hn'
      · decide
      · exact (hlt n hn').1)
  simp only [List.length_cons, hlen] at hle
  omega

private theorem lkLevel_getLevelOffset_ne_succ (u : LkLevel) :
    ∀ x, u.getLevelOffset ≠ .succ x := by
  induction u with
  | succ _ ih => exact ih
  | _ => intro _ h; cases h

private theorem lkLevel_getLevelOffset_size_le (u : LkLevel) :
    lkLevelSize u.getLevelOffset ≤ lkLevelSize u := by
  induction u with
  | succ _ ih => simp only [LkLevel.getLevelOffset, lkLevelSize]; omega
  | _ => exact Nat.le_refl _

private theorem lkLevelCtorRank_lt6 (u : LkLevel) : lkLevelCtorRank u < 6 := by
  cases u <;> simp [lkLevelCtorRank]

private theorem bv32_ofNat_rank_toNat (u : LkLevel) :
    (BitVec.ofNat 32 (lkLevelCtorRank u)).toNat = lkLevelCtorRank u := by
  have h := lkLevelCtorRank_lt6 u
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem lkLevelNormLtLexCore_eq_base {u v : LkLevel}
    (heq : (u.getLevelOffset == v.getLevelOffset) = true) :
    lkLevelNormLtLexCore u v = decide (u.getOffset < v.getOffset) := by
  conv => lhs; unfold lkLevelNormLtLexCore
  simp [heq]

private theorem lkLevelNormLtLexCore_rank_ne {u v : LkLevel}
    (hne : (u.getLevelOffset == v.getLevelOffset) = false)
    (hrne : lkLevelCtorRank u.getLevelOffset ≠ lkLevelCtorRank v.getLevelOffset) :
    lkLevelNormLtLexCore u v = decide (lkLevelCtorRank u.getLevelOffset <
      lkLevelCtorRank v.getLevelOffset) := by
  conv => lhs; unfold lkLevelNormLtLexCore
  dsimp only
  rw [hne]
  cases hu : u.getLevelOffset <;> cases hv : v.getLevelOffset <;>
    simp [hu, hv, lkLevelCtorRank] at hrne ⊢

private theorem lkLevelNormLtLexCore_param {u v : LkLevel} {na nb : LkName}
    (hne : (u.getLevelOffset == v.getLevelOffset) = false)
    (hu : u.getLevelOffset = .param na) (hv : v.getLevelOffset = .param nb) :
    lkLevelNormLtLexCore u v = (lkNameLexCmp na nb == .lt) := by
  conv => lhs; unfold lkLevelNormLtLexCore
  dsimp only; rw [hne, hu, hv]; rfl

private theorem lkLevelNormLtLexCore_mvar {u v : LkLevel} {na nb : LkName}
    (hne : (u.getLevelOffset == v.getLevelOffset) = false)
    (hu : u.getLevelOffset = .mvar na) (hv : v.getLevelOffset = .mvar nb) :
    lkLevelNormLtLexCore u v = (lkNameLexCmp na nb == .lt) := by
  conv => lhs; unfold lkLevelNormLtLexCore
  dsimp only; rw [hne, hu, hv]; rfl

private theorem lkLevelNormLtLexCore_max {u v a1 a2 b1 b2 : LkLevel}
    (hne : (u.getLevelOffset == v.getLevelOffset) = false)
    (hu : u.getLevelOffset = .max a1 a2) (hv : v.getLevelOffset = .max b1 b2) :
    lkLevelNormLtLexCore u v =
      (if a1 == b1 then lkLevelNormLtLexCore a2 b2 else lkLevelNormLtLexCore a1 b1) := by
  conv => lhs; unfold lkLevelNormLtLexCore
  dsimp only; rw [hne, hu, hv]; rfl

private theorem lkLevelNormLtLexCore_imax {u v a1 a2 b1 b2 : LkLevel}
    (hne : (u.getLevelOffset == v.getLevelOffset) = false)
    (hu : u.getLevelOffset = .imax a1 a2) (hv : v.getLevelOffset = .imax b1 b2) :
    lkLevelNormLtLexCore u v =
      (if a1 == b1 then lkLevelNormLtLexCore a2 b2 else lkLevelNormLtLexCore a1 b1) := by
  conv => lhs; unfold lkLevelNormLtLexCore
  dsimp only; rw [hne, hu, hv]; rfl

/-! ## 2. Memory Lifting & `.succ`-Stripping Loop Helper -/

private theorem lkLevelMemAt_ctorRank_lift {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {u : LkLevel} {p : BitVec 64}
    (hu : lkLevelMemAt NatAt mR u p) {Q : Post [i32]} {X : XPost}
    (hQ : Q (BitVec.ofNat 32 (lkLevelCtorRank u), ()) m') :
    lkLevelCtorRankSpec (p, ()) m' Q X := by
  dsimp only [lkLevelCtorRankSpec]
  cases u with
  | zero =>
    subst hu; rw [ite_eq_left (by decide)]; exact hQ
  | succ _ =>
    rcases hu with ⟨hns, hdr, up, R, htag, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _, sep_eq_lift (by fperm hm :
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) _ ⋆ R)) mR) hF, ?_⟩
    rw [htag]; exact hQ
  | max _ _ =>
    rcases hu with ⟨hns, hdr, up, vp, R, htag, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _, sep_eq_lift (by fperm hm :
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) _ ⋆ R)) mR) hF, ?_⟩
    rw [htag]; exact hQ
  | imax _ _ =>
    rcases hu with ⟨hns, hdr, up, vp, R, htag, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _, sep_eq_lift (by fperm hm :
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) _ ⋆ R)) mR) hF, ?_⟩
    rw [htag]; exact hQ
  | param _ =>
    rcases hu with ⟨hns, hdr, np, R, htag, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _, sep_eq_lift (by fperm hm :
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _ ⋆ R)) mR) hF, ?_⟩
    rw [htag]; exact hQ
  | mvar _ =>
    rcases hu with ⟨hns, hdr, np, R, htag, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _, sep_eq_lift (by fperm hm :
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _ ⋆ R)) mR) hF, ?_⟩
    rw [htag]; exact hQ

private abbrev mkOp2 {a b c : Ty} (code : OpCode [a, b] [c]) (x : Arg Val a) (y : Arg Val b) :
    Op Val [c] := { sig := [a, b], code := code, args := (x, y, ()) }

private abbrev mkCmp (op : CmpOp) (t : Ty) (x y : Arg Val t) (hm : Ty.bool = t.mask := by rfl) :
    Op Val [Ty.bool] := mkOp2 (OpCode.cmp op t Ty.bool hm) x y

private theorem lk_level_strip_succ_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop} {mR m : Mem 64}
    {lu0 : LkLevel} {p0 k0 : BitVec 64} {cs : List Ty} {Q : Post cs} {X : XPost}
    {cont : Tup Val [i64, i64] → Expr Val Cont cs}
    (hk0 : k0 = 0#64) (hfit : lu0.getOffset < 2 ^ 64)
    (hF : (F ⋆ Eq mR) m) (hlu0 : lkLevelMemAt NatAt mR lu0 p0)
    (hCont : ∀ pb, lkLevelMemAt NatAt mR lu0.getLevelOffset pb →
      wp Γ Q X (cont (pb, BitVec.ofNat 64 lu0.getOffset, ())) m) :
    wp Γ Q X (Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont p) Blocks.nil)
        fun Jx =>
        Expr.let_ (mkOp2 (OpCode.and i64) (Arg.var p.fst) (Arg.imm 1)) fun pa =>
        Expr.let_ (mkCmp CmpOp.eq i64 (Arg.var pa.fst) (Arg.imm 0)) fun pc =>
        Expr.jnz (Arg.var pc.fst)
          (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p.fst, ()) fun pt =>
            Expr.let_ (mkCmp CmpOp.eq i32 (Arg.var pt.fst) (Arg.imm 1)) fun pt1 =>
            Expr.jnz (Arg.var pt1.fst)
              (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                (Arg.var p.fst, Arg.imm 0, ()) fun pc0 =>
                Expr.let_ (mkOp2 (OpCode.add i64) (Arg.var p.snd.fst) (Arg.imm 1)) fun pk =>
                Expr.jump Js.fst (Arg.var pc0.fst, Arg.var pk.fst, ()))
              (Expr.jump Jx.fst ()))
          (Expr.jump Jx.fst ())) Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.var p0, Arg.var k0, ())) m := by
  subst hk0
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkLevel)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.getOffset)
    (fun s => lkLevelMemAt NatAt mR s.2.2 s.1 ∧
      s.2.2.getLevelOffset = lu0.getLevelOffset ∧
      s.2.1.toNat + s.2.2.getOffset = lu0.getOffset)
    (fun _ => Eq m) emp
    (fun _ hL => hL (p0, 0#64, lu0) m ⟨hlu0, rfl, by simp⟩ (by rw [sep_emp]))
    fun _ ⟨cur, k, lu⟩ m1 ⟨hlu, hlo, hsum⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hlu hlo hsum ⊢
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m = m' ∧ lkLevelMemAt NatAt mR lu0.getLevelOffset cur ∧
      k = BitVec.ofNat 64 lu0.getOffset)
    (fun _ _ _ ⟨hm', hbase, hkeq⟩ => by subst hm'; subst hkeq; exact hCont cur hbase)
    (fun _ hJx => ?_)
  cases lu with
  | zero =>
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    have hkeq : k = BitVec.ofNat 64 lu0.getOffset := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]; simp [LkLevel.getOffset] at hsum; exact hsum)
    have hJx' := hJx () m ⟨rfl, hlo ▸ hlu, hkeq⟩
    subst hlu; clear ih; sym => fsteps; tactic => exact hJx'
  | succ u' =>
    have hlu_full : lkLevelMemAt NatAt mR (.succ u') cur := hlu
    rcases hlu with ⟨hns, hdr, up, R, _, _, hm, hu'⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    clear hJx
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lkLevelMemAt_lift hF hlu_full ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet
        refine lkCtorGet0_un_lift hm hF ?_
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by rw [LkLevel.getOffset] at hsum; omega)]
        exact ih (up, k + 1#64, u') m (by simp [LkLevel.getOffset])
          ⟨hu', hlo, by dsimp only; rw [hk1]; rw [LkLevel.getOffset] at hsum; omega⟩
          (by rw [sep_emp])
  | max _ _ | imax _ _ | param _ | mvar _ =>
    have hlu_full := hlu
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hlu.1
    have hkeq : k = BitVec.ofNat 64 lu0.getOffset := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]; simp [LkLevel.getOffset] at hsum; exact hsum)
    have hJx' := hJx () m ⟨rfl, hlo ▸ hlu_full, hkeq⟩
    clear ih
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lkLevelMemAt_lift hF hlu_full ?_
      sym => fsteps; tactic => exact hJx'

/-! ## 3. `lk_level_norm_lt` Specification & WP Proof -/

@[expose] def lkLevelNormLtSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (la lb : LkLevel)
      (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      LkNatPairCompat NatAt mR ∧ LkNameMemDet NatAt mR ∧ LkLevelMemDet NatAt mR ∧
      lkLevelMemAt NatAt mR la a ∧ lkLevelMemAt NatAt mR lb b ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if lkLevelNormLtLex la lb then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lk_level_norm_lt_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hRank : Γ.Has "lk_level_ctor_rank" lkLevelCtorRankSpec)
    (hNameLt : Γ.Has "lk_name_lt" lkNameLtSpec) :
    ∀ xs m Q X, lkLevelNormLtSpec xs m Q X → Func.wp Γ lk_level_norm_lt.body xs m Q X := by
  dsimp [lk_level_norm_lt]
  rintro ⟨rt, pool, a0, b0, ⟨⟩⟩ m0 Q X
    ⟨NatAt, la0, lb0, regs0, live0, mR, hm0, hCompat, hNameDet, hLvlDet, ha0, hb0, hQ0⟩
  unfold Func.wp lk_level_norm_lt_body
  refine wp_while_record (ts := [i64, i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × LkLevel × LkLevel × List RegionEntry)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
    (fun s => lkLevelSize s.2.2.2.2.1 + lkLevelSize s.2.2.2.2.2.1)
    (fun s =>
      let (_, _, ka, kb, la, lb, regs) := s
      SameRegionsGeom regs0 regs ∧ ka = 0#64 ∧ kb = 0#64 ∧
      lkLevelMemAt NatAt mR la s.1 ∧ lkLevelMemAt NatAt mR lb s.2.1 ∧
      lkLevelNormLtLexCore la lb = lkLevelNormLtLex la0 lb0)
    (fun s => MultiHeapInv rt s.2.2.2.2.2.2 live0 ⋆ Eq mR) emp
    (fun _ hL => hL (a0, b0, 0#64, 0#64, la0, lb0, regs0) m0
      ⟨SameRegionsGeom.refl regs0, rfl, rfl, ha0, hb0, rfl⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨a, b, ka, kb, la, lb, regs⟩ m1 ⟨hgeom, hka, hkb, hla, hlb, hinv⟩ hm1 ih => ?_
  rw [sep_emp] at hm1
  subst hka; subst hkb
  dsimp only [Blocks.get] at *
  simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, Arg.val]
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  have hfitA := lkLevelMemAt_getOffset_lt hLvlDet hla
  have hfitB := lkLevelMemAt_getOffset_lt hLvlDet hlb
  refine lk_level_strip_succ_wp Γ hTag hGet rfl hfitA hm1 hla fun pa hpa => ?_
  refine lk_level_strip_succ_wp Γ hTag hGet rfl hfitB hm1 hlb fun pb hpb => ?_
  apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkLevelEqSpec]
  refine ⟨NatAt, la.getLevelOffset, lb.getLevelOffset, regs, live0, mR, hm1,
    hCompat, hLvlDet, hpa, hpb, fun eq regs2 m2 hgeom2 hm2 heq => ?_⟩
  have hgeom02 := SameRegionsGeom.trans hgeom hgeom2
  rcases heq with rfl | rfl
  · cases hbb : (la.getLevelOffset == lb.getLevelOffset) with
    | true =>
      simp only [↓reduceIte]
      have hres := lkLevelNormLtLexCore_eq_base hbb
      rw [hinv] at hres
      clear ih
      sym => fsteps_nogrp; ftactic =>
        by_cases hlt : la.getOffset < lb.getOffset
        · have hult : (BitVec.ofNat 64 la.getOffset).ult (BitVec.ofNat 64 lb.getOffset) = true := by
            unfold BitVec.ult
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hfitA, Nat.mod_eq_of_lt hfitB, decide_eq_true_eq]
            exact hlt
          have hQ2 := hQ0 1#32 regs2 m2 hgeom02 hm2
            (Or.inl (by rw [hres, decide_eq_true hlt]; rfl))
          sym => fsteps; tactic => exact hQ2
        · have hult :
              (BitVec.ofNat 64 la.getOffset).ult (BitVec.ofNat 64 lb.getOffset) = false := by
            unfold BitVec.ult
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hfitA, Nat.mod_eq_of_lt hfitB, decide_eq_false_iff_not]
            exact hlt
          have hQ2 := hQ0 0#32 regs2 m2 hgeom02 hm2
            (Or.inl (by rw [hres, decide_eq_false hlt]; rfl))
          sym => fsteps; tactic => exact hQ2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hRank; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_ctorRank_lift hm2 hpa ?_
        apply wp_call_of_spec; apply hRank; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_ctorRank_lift hm2 hpb ?_
        by_cases hrEq : lkLevelCtorRank la.getLevelOffset = lkLevelCtorRank lb.getLevelOffset
        · have hrBv : BitVec.ofNat 32 (lkLevelCtorRank la.getLevelOffset) =
              BitVec.ofNat 32 (lkLevelCtorRank lb.getLevelOffset) := by rw [hrEq]
          rw [hrBv]
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state0 (α := Unit)
              (fun _ m' => m2 = m' ∧
                (lkLevelCtorRank lb.getLevelOffset = 1 ∨ lkLevelCtorRank lb.getLevelOffset = 2))
              ?_ ?_
            · rintro _ _ _ ⟨rfl, hnm⟩
              clear ih
              cases hua : la.getLevelOffset with
              | zero | succ _ | max _ _ | imax _ _ =>
                rcases hnm with h | h <;> rw [h, hua] at hrEq <;> simp [lkLevelCtorRank] at hrEq
              | param na =>
                cases hub : lb.getLevelOffset with
                | zero | succ _ | max _ _ | imax _ _ | mvar _ =>
                  rw [hua, hub] at hrEq; simp [lkLevelCtorRank] at hrEq
                | param nb =>
                  rw [hua] at hpa; rw [hub] at hpb
                  rcases hpa with ⟨_, _, npa, _, _, _, hmA, hna⟩
                  rcases hpb with ⟨_, _, npb, _, _, _, hmB, hnb⟩
                  have hlex := lkLevelNormLtLexCore_param hbb hua hub
                  rw [hinv] at hlex
                  apply wp_call_of_spec; apply hGet; refine lkCtorGet0_un_lift hmA hm2 ?_
                  apply wp_call_of_spec; apply hGet; refine lkCtorGet0_un_lift hmB hm2 ?_
                  apply wp_call_of_spec; apply hNameLt; dsimp only [vals, Arg.val, lkNameLtSpec]
                  refine ⟨NatAt, na, nb, regs2, live0, mR, hm2, hCompat, hNameDet, hna, hnb,
                    fun res regs3 m3 hgeom3 hm3 hres => ?_⟩
                  rw [← hlex] at hres
                  exact hQ0 res regs3 m3 (SameRegionsGeom.trans hgeom02 hgeom3) hm3 hres
              | mvar na =>
                cases hub : lb.getLevelOffset with
                | zero | succ _ | max _ _ | imax _ _ | param _ =>
                  rw [hua, hub] at hrEq; simp [lkLevelCtorRank] at hrEq
                | mvar nb =>
                  rw [hua] at hpa; rw [hub] at hpb
                  rcases hpa with ⟨_, _, npa, _, _, _, hmA, hna⟩
                  rcases hpb with ⟨_, _, npb, _, _, _, hmB, hnb⟩
                  have hlex := lkLevelNormLtLexCore_mvar hbb hua hub
                  rw [hinv] at hlex
                  apply wp_call_of_spec; apply hGet; refine lkCtorGet0_un_lift hmA hm2 ?_
                  apply wp_call_of_spec; apply hGet; refine lkCtorGet0_un_lift hmB hm2 ?_
                  apply wp_call_of_spec; apply hNameLt; dsimp only [vals, Arg.val, lkNameLtSpec]
                  refine ⟨NatAt, na, nb, regs2, live0, mR, hm2, hCompat, hNameDet, hna, hnb,
                    fun res regs3 m3 hgeom3 hm3 hres => ?_⟩
                  rw [← hlex] at hres
                  exact hQ0 res regs3 m3 (SameRegionsGeom.trans hgeom02 hgeom3) hm3 hres
            · intro _ hJn
              by_cases hr1 : lkLevelCtorRank lb.getLevelOffset = 1
              · rw [hr1]; have hJn' := hJn () m2 ⟨rfl, Or.inl hr1⟩
                clear ih; sym => fsteps; tactic => exact hJn'
              · have hr1Bv : BitVec.ofNat 32 (lkLevelCtorRank lb.getLevelOffset) ≠ 1#32 :=
                  fun h => hr1 (by
                    have ht := congrArg BitVec.toNat h
                    rw [bv32_ofNat_rank_toNat] at ht; exact ht)
                by_cases hr2 : lkLevelCtorRank lb.getLevelOffset = 2
                · rw [hr2]; have hJn' := hJn () m2 ⟨rfl, Or.inr hr2⟩
                  clear ih; sym => fsteps; tactic => exact hJn'
                · have hr2Bv : BitVec.ofNat 32 (lkLevelCtorRank lb.getLevelOffset) ≠ 2#32 :=
                    fun h => hr2 (by
                      have ht := congrArg BitVec.toNat h
                      rw [bv32_ofNat_rank_toNat] at ht; exact ht)
                  clear hJn
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_join_state0 (α := Unit)
                      (fun _ m' => m2 = m' ∧
                        (lkLevelCtorRank lb.getLevelOffset = 4 ∨
                          lkLevelCtorRank lb.getLevelOffset = 5)) ?_ ?_
                    · rintro _ _ _ ⟨rfl, hbin⟩
                      have hunpack :
                          ∃ (a1 a2 b1 b2 : LkLevel) (hdrA hdrB : LeanObjHdr)
                            (ap1 ap2 bp1 bp2 : BitVec 64) (RA RB : Mem 64 → Prop),
                            (LeanObjHdr.bytesRep.atPtr pa hdrA ⋆ cell64 (pa + 8#64) ap1 ⋆
                              cell64 (pa + 16#64) ap2 ⋆
                              cell64 (pa + 24#64) la.getLevelOffset.data ⋆ RA) mR ∧
                            (LeanObjHdr.bytesRep.atPtr pb hdrB ⋆ cell64 (pb + 8#64) bp1 ⋆
                              cell64 (pb + 16#64) bp2 ⋆
                              cell64 (pb + 24#64) lb.getLevelOffset.data ⋆ RB) mR ∧
                            lkLevelMemAt NatAt mR a1 ap1 ∧ lkLevelMemAt NatAt mR a2 ap2 ∧
                            lkLevelMemAt NatAt mR b1 bp1 ∧ lkLevelMemAt NatAt mR b2 bp2 ∧
                            lkLevelNormLtLex la0 lb0 =
                              (if a1 == b1 then lkLevelNormLtLexCore a2 b2
                               else lkLevelNormLtLexCore a1 b1) ∧
                            lkLevelSize a1 + lkLevelSize b1 < lkLevelSize la + lkLevelSize lb ∧
                            lkLevelSize a2 + lkLevelSize b2 < lkLevelSize la + lkLevelSize lb := by
                        have hsa := lkLevel_getLevelOffset_size_le la
                        have hsb := lkLevel_getLevelOffset_size_le lb
                        cases hua : la.getLevelOffset with
                        | zero | succ _ | param _ | mvar _ =>
                          rcases hbin with h | h <;> rw [h, hua] at hrEq <;>
                            simp [lkLevelCtorRank] at hrEq
                        | max a1 a2 =>
                          cases hub : lb.getLevelOffset with
                          | zero | succ _ | param _ | mvar _ | imax _ _ =>
                            rw [hua, hub] at hrEq; simp [lkLevelCtorRank] at hrEq
                          | max b1 b2 =>
                            have hlex := lkLevelNormLtLexCore_max hbb hua hub
                            rw [hinv] at hlex
                            rw [hua] at hpa hsa; rw [hub] at hpb hsb
                            rcases hpa with ⟨_, hdrA, ap1, ap2, RA, _, _, hmA, ha1, ha2⟩
                            rcases hpb with ⟨_, hdrB, bp1, bp2, RB, _, _, hmB, hb1, hb2⟩
                            simp only [lkLevelSize] at hsa hsb
                            exact ⟨a1, a2, b1, b2, hdrA, hdrB, ap1, ap2, bp1, bp2, RA, RB,
                              hmA, hmB, ha1, ha2, hb1, hb2, hlex, by omega, by omega⟩
                        | imax a1 a2 =>
                          cases hub : lb.getLevelOffset with
                          | zero | succ _ | param _ | mvar _ | max _ _ =>
                            rw [hua, hub] at hrEq; simp [lkLevelCtorRank] at hrEq
                          | imax b1 b2 =>
                            have hlex := lkLevelNormLtLexCore_imax hbb hua hub
                            rw [hinv] at hlex
                            rw [hua] at hpa hsa; rw [hub] at hpb hsb
                            rcases hpa with ⟨_, hdrA, ap1, ap2, RA, _, _, hmA, ha1, ha2⟩
                            rcases hpb with ⟨_, hdrB, bp1, bp2, RB, _, _, hmB, hb1, hb2⟩
                            simp only [lkLevelSize] at hsa hsb
                            exact ⟨a1, a2, b1, b2, hdrA, hdrB, ap1, ap2, bp1, bp2, RA, RB,
                              hmA, hmB, ha1, ha2, hb1, hb2, hlex, by omega, by omega⟩
                      obtain ⟨a1, a2, b1, b2, hdrA, hdrB, ap1, ap2, bp1, bp2, RA, RB,
                          hmA, hmB, ha1, ha2, hb1, hb2, hlex, hlt1, hlt2⟩ := hunpack
                      apply wp_call_of_spec; apply hGet; refine lkCtorGet0_bin_lift hmA hm2 ?_
                      apply wp_call_of_spec; apply hGet; refine lkCtorGet0_bin_lift hmB hm2 ?_
                      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkLevelEqSpec]
                      refine ⟨NatAt, a1, b1, regs2, live0, mR, hm2, hCompat, hLvlDet, ha1, hb1,
                        fun eq0 regs3 m3 hgeom3 hm3 heq0 => ?_⟩
                      have hgeom03 := SameRegionsGeom.trans hgeom02 hgeom3
                      rcases heq0 with rfl | rfl
                      · cases h1eq : (a1 == b1) with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          simp only [h1eq, Bool.false_eq_true, ↓reduceIte] at hlex
                          have hih := ih (ap1, bp1, 0#64, 0#64, a1, b1, regs3) m3 hlt1
                            ⟨hgeom03, rfl, rfl, ha1, hb1, hlex.symm⟩ (by rw [sep_emp]; exact hm3)
                          clear ih; sym => fsteps
                        | true =>
                          simp only [↓reduceIte]
                          simp only [h1eq, ↓reduceIte] at hlex
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGet
                            refine lkCtorGet1_bin_lift hmA hm3 ?_
                            apply wp_call_of_spec; apply hGet
                            refine lkCtorGet1_bin_lift hmB hm3 ?_
                            exact ih (ap2, bp2, 0#64, 0#64, a2, b2, regs3) m3 hlt2
                              ⟨hgeom03, rfl, rfl, ha2, hb2, hlex.symm⟩ (by rw [sep_emp]; exact hm3)
                      · have hQ3 := hQ0 2#32 regs3 m3 hgeom03 hm3 (Or.inr rfl)
                        clear ih; sym => fsteps; tactic => exact hQ3
                    · intro _ hJb
                      cases hub : lb.getLevelOffset with
                      | zero =>
                        cases hua : la.getLevelOffset with
                        | zero => rw [hua, hub] at hbb; simp at hbb
                        | _ => rw [hua, hub] at hrEq; simp [lkLevelCtorRank] at hrEq
                      | succ x => exact absurd hub (lkLevel_getLevelOffset_ne_succ lb x)
                      | param _ => rw [hub] at hr1; simp [lkLevelCtorRank] at hr1
                      | mvar _ => rw [hub] at hr2; simp [lkLevelCtorRank] at hr2
                      | max _ _ =>
                        have hJb' := hJb () m2 ⟨rfl, Or.inl (by simp [hub, lkLevelCtorRank])⟩
                        simp only [lkLevelCtorRank]; clear ih
                        sym => fsteps; tactic => exact hJb'
                      | imax _ _ =>
                        have hJb' := hJb () m2 ⟨rfl, Or.inr (by simp [hub, lkLevelCtorRank])⟩
                        simp only [lkLevelCtorRank]; clear ih
                        sym => fsteps; tactic => exact hJb'
        · have hrBvNe : BitVec.ofNat 32 (lkLevelCtorRank la.getLevelOffset) ≠
              BitVec.ofNat 32 (lkLevelCtorRank lb.getLevelOffset) := fun h =>
            hrEq (by
              have ht := congrArg BitVec.toNat h
              rwa [bv32_ofNat_rank_toNat, bv32_ofNat_rank_toNat] at ht)
          have hres := lkLevelNormLtLexCore_rank_ne hbb hrEq
          rw [hinv] at hres
          clear ih
          sym => fsteps_nogrp; ftactic =>
            by_cases hlt : lkLevelCtorRank la.getLevelOffset < lkLevelCtorRank lb.getLevelOffset
            · have hult : (BitVec.ofNat 32 (lkLevelCtorRank la.getLevelOffset)).ult
                  (BitVec.ofNat 32 (lkLevelCtorRank lb.getLevelOffset)) = true := by
                unfold BitVec.ult
                rw [bv32_ofNat_rank_toNat, bv32_ofNat_rank_toNat, decide_eq_true_eq]
                exact hlt
              have hQ2 := hQ0 1#32 regs2 m2 hgeom02 hm2
                (Or.inl (by rw [hres, decide_eq_true hlt]; rfl))
              sym => fsteps; tactic => exact hQ2
            · have hult : (BitVec.ofNat 32 (lkLevelCtorRank la.getLevelOffset)).ult
                  (BitVec.ofNat 32 (lkLevelCtorRank lb.getLevelOffset)) = false := by
                unfold BitVec.ult
                rw [bv32_ofNat_rank_toNat, bv32_ofNat_rank_toNat, decide_eq_false_iff_not]
                exact hlt
              have hQ2 := hQ0 0#32 regs2 m2 hgeom02 hm2
                (Or.inl (by rw [hres, decide_eq_false hlt]; rfl))
              sym => fsteps; tactic => exact hQ2
  · have hQ2 := hQ0 2#32 regs2 m2 hgeom02 hm2 (Or.inr rfl)
    clear ih; sym => fsteps; tactic => exact hQ2

theorem lkLevelNormLtSpec_xfree : lkLevelNormLtSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
