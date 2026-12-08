/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp2
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import Init.Omega

/-!
# Sundance BVP1 WP Proofs Part 3 (`HelpersSubBvp3`)

FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) for:
* `sc_bv_check_sop_wp`
* `sc_bv_match_goal_lit_wp`
* `sc_bv_justify_goal_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
open LeanQbe.T.Examples.Sundance.Proofs.Lib

public section

/-! ## 1. Shared 64-Bit Buffer Slicing & `parsePairsAt` / `parseProbWords` Helpers -/

theorem bv_array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64)) (h : ws.length < 2 ^ 60) :
    array (t := i64) p ws = bytes p (bytesOf (t := i64) ws) := by
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i64) p ws (by change 8 * ws.length ≤ _; omega) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i64) p ws (by change 8 * ws.length ≤ _; omega)

theorem bv_bytes64_slice_1 {p : BitVec 64} {ws : List (BitVec 64)} {bs : List UInt8}
    {lo hi : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hbo : bytesOf (t := i64) ws = bs) (hws : ws.length < 2 ^ 60)
    (hlo : lo ≤ hi) (hhi : hi ≤ ws.length) (hm : (bytes p bs ⋆ R) m) :
    let sub := (ws.drop lo).take (hi - lo)
    (bytes (p + BitVec.ofNat 64 (8 * lo)) (bytesOf (t := i64) sub) ⋆
      (array (t := i64) p (ws.take lo) ⋆
       array (t := i64) (p + BitVec.ofNat 64 (8 * hi)) (ws.drop hi) ⋆ R)) m ∧
    (∀ (R' : Mem 64 → Prop) m', (bytes (p + BitVec.ofNat 64 (8 * lo)) (bytesOf (t := i64) sub) ⋆
      (array (t := i64) p (ws.take lo) ⋆
       array (t := i64) (p + BitVec.ofNat 64 (8 * hi)) (ws.drop hi) ⋆ R')) m' →
      (bytes p bs ⋆ R') m') := by
  dsimp only
  have hsplit : ws = ws.take lo ++ ((ws.drop lo).take (hi - lo) ++ ws.drop hi) := by
    have h1 : ws = ws.take lo ++ ws.drop lo := (List.take_append_drop lo ws).symm
    have h2 : ws.drop lo = (ws.drop lo).take (hi - lo) ++ (ws.drop lo).drop (hi - lo) :=
      (List.take_append_drop (hi - lo) (ws.drop lo)).symm
    rw [List.drop_drop, show lo + (hi - lo) = hi by omega] at h2
    rw [← h2]; exact h1
  have hlen1 : (ws.take lo).length = lo := List.length_take_of_le (by omega)
  have hlen2 : ((ws.drop lo).take (hi - lo)).length = hi - lo := by
    simp only [List.length_take, List.length_drop]; omega
  have heq : bytes p bs =
      (array (t := i64) p (ws.take lo) ⋆
       (bytes (p + BitVec.ofNat 64 (8 * lo)) (bytesOf (t := i64) ((ws.drop lo).take (hi - lo))) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * hi)) (ws.drop hi))) := by
    rw [← hbo, ← bv_array64_eq_bytes p ws hws]
    conv => lhs; rw [hsplit]
    rw [array_append, array_append, hlen1, hlen2]
    have h8lo : (Ty.bytes i64) * lo = 8 * lo := rfl
    have h8hi : p + BitVec.ofNat 64 (8 * lo) + BitVec.ofNat 64 ((Ty.bytes i64) * (hi - lo)) =
        p + BitVec.ofNat 64 (8 * hi) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1; exact congrArg (BitVec.ofNat 64) (by change 8 * lo + 8 * (hi - lo) = 8 * hi; omega)
    rw [h8lo, h8hi,
      bv_array64_eq_bytes (p + BitVec.ofNat 64 (8 * lo)) _ (by rw [hlen2]; omega)]
  constructor
  · rw [heq] at hm; framecalc using hm
  · intro R' m' hm'; rw [heq]; framecalc using hm'

theorem bv_bytes64_slice_2 {p : BitVec 64} {ws : List (BitVec 64)} {bs : List UInt8}
    {p1 p2 p3 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hbo : bytesOf (t := i64) ws = bs) (hws : ws.length < 2 ^ 60)
    (h12 : p1 ≤ p2) (h23 : p2 ≤ p3) (h3 : p3 ≤ ws.length) (hm : (bytes p bs ⋆ R) m) :
    let ws1 := (ws.drop p1).take (p2 - p1)
    let ws2 := (ws.drop p2).take (p3 - p2)
    (array (t := i64) (p + BitVec.ofNat 64 (8 * p1)) ws1 ⋆
      array (t := i64) (p + BitVec.ofNat 64 (8 * p2)) ws2 ⋆
      (array (t := i64) p (ws.take p1) ⋆
       array (t := i64) (p + BitVec.ofNat 64 (8 * p3)) (ws.drop p3) ⋆ R)) m ∧
    (∀ (R' : Mem 64 → Prop) m', (array (t := i64) (p + BitVec.ofNat 64 (8 * p1)) ws1 ⋆
      array (t := i64) (p + BitVec.ofNat 64 (8 * p2)) ws2 ⋆
      (array (t := i64) p (ws.take p1) ⋆
       array (t := i64) (p + BitVec.ofNat 64 (8 * p3)) (ws.drop p3) ⋆ R')) m' →
      (bytes p bs ⋆ R') m') := by
  dsimp only
  have hsplit : ws = ws.take p1 ++ (((ws.drop p1).take (p2 - p1) ++
      (ws.drop p2).take (p3 - p2)) ++ ws.drop p3) := by
    have h1 : ws = ws.take p1 ++ ws.drop p1 := (List.take_append_drop p1 ws).symm
    have h2 : ws.drop p1 = (ws.drop p1).take (p2 - p1) ++ ws.drop p2 := by
      have := (List.take_append_drop (p2 - p1) (ws.drop p1)).symm
      rw [List.drop_drop, show p1 + (p2 - p1) = p2 by omega] at this; exact this
    have h3s : ws.drop p2 = (ws.drop p2).take (p3 - p2) ++ ws.drop p3 := by
      have := (List.take_append_drop (p3 - p2) (ws.drop p2)).symm
      rw [List.drop_drop, show p2 + (p3 - p2) = p3 by omega] at this; exact this
    rw [h3s] at h2; rw [h2] at h1; simpa only [List.append_assoc] using h1
  have hl1 : (ws.take p1).length = p1 := List.length_take_of_le (by omega)
  have hl2 : ((ws.drop p1).take (p2 - p1)).length = p2 - p1 := by
    simp only [List.length_take, List.length_drop]; omega
  have hl3 : ((ws.drop p2).take (p3 - p2)).length = p3 - p2 := by
    simp only [List.length_take, List.length_drop]; omega
  have heq : bytes p bs =
      (array (t := i64) p (ws.take p1) ⋆
       ((array (t := i64) (p + BitVec.ofNat 64 (8 * p1)) ((ws.drop p1).take (p2 - p1)) ⋆
         array (t := i64) (p + BitVec.ofNat 64 (8 * p2)) ((ws.drop p2).take (p3 - p2))) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * p3)) (ws.drop p3))) := by
    rw [← hbo, ← bv_array64_eq_bytes p ws hws]
    conv => lhs; rw [hsplit]
    rw [array_append, array_append, array_append, List.length_append, hl1, hl2, hl3]
    have ha1 : (Ty.bytes i64) * p1 = 8 * p1 := rfl
    have ha2 : p + BitVec.ofNat 64 (8 * p1) + BitVec.ofNat 64 ((Ty.bytes i64) * (p2 - p1)) =
        p + BitVec.ofNat 64 (8 * p2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1; exact congrArg (BitVec.ofNat 64) (by change 8 * p1 + 8 * (p2 - p1) = 8 * p2; omega)
    have ha3 : p + BitVec.ofNat 64 (8 * p1) +
        BitVec.ofNat 64 ((Ty.bytes i64) * (p2 - p1 + (p3 - p2))) =
        p + BitVec.ofNat 64 (8 * p3) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
      exact congrArg (BitVec.ofNat 64)
        (by change 8 * p1 + 8 * (p2 - p1 + (p3 - p2)) = 8 * p3; omega)
    rw [ha1, ha2, ha3]
  constructor
  · rw [heq] at hm; framecalc using hm
  · intro R' m' hm'; rw [heq]; framecalc using hm'

theorem bv_parsePairsAt_zero_elim {ws : List (BitVec 64)} {pos endW : Nat}
    {pairs : List (List BvTerm × List BvTerm)}
    (h : parsePairsAt ws 0 pos = some (pairs, endW)) :
    pairs = [] ∧ endW = pos := by
  simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem bv_parsePairsAt_succ_elim {ws : List (BitVec 64)} {k pos endW : Nat}
    {pairs : List (List BvTerm × List BvTerm)}
    (h : parsePairsAt ws (k + 1) pos = some (pairs, endW)) :
    ∃ a b pos1 pos2 rest,
      parsePolyAt ws pos = some (a, pos1) ∧
      parsePolyAt ws pos1 = some (b, pos2) ∧
      parsePairsAt ws k pos2 = some (rest, endW) ∧
      pairs = (a, b) :: rest := by
  simp only [parsePairsAt, Option.bind_eq_bind] at h
  cases ha : parsePolyAt ws pos with
  | none => rw [ha] at h; simp at h
  | some pa =>
    rcases pa with ⟨a, pos1⟩; rw [ha, Option.bind_some] at h
    cases hb : parsePolyAt ws pos1 with
    | none => rw [hb] at h; simp at h
    | some pb =>
      rcases pb with ⟨b, pos2⟩; rw [hb, Option.bind_some] at h
      cases hr : parsePairsAt ws k pos2 with
      | none => rw [hr] at h; simp at h
      | some pr =>
        rcases pr with ⟨rest, pe⟩; rw [hr, Option.bind_some] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨a, b, pos1, pos2, rest, rfl, hb, hr, rfl⟩

theorem bv_parsePairsAt_bounds {ws : List (BitVec 64)} :
    ∀ {k pos endW : Nat} {pairs : List (List BvTerm × List BvTerm)},
      parsePairsAt ws k pos = some (pairs, endW) → pos ≤ endW ∧ (0 < k → endW ≤ ws.length)
  | 0, pos, endW, pairs, h => by
    obtain ⟨_, rfl⟩ := bv_parsePairsAt_zero_elim h; exact ⟨Nat.le_refl _, by omega⟩
  | k + 1, pos, endW, pairs, h => by
    obtain ⟨a, b, p1, p2, rest, ha, hb, hr, _⟩ := bv_parsePairsAt_succ_elim h
    have ha' := parsePolyAt_of_slice ha
    have hb' := parsePolyAt_of_slice hb
    have hr' := bv_parsePairsAt_bounds hr
    cases k with
    | zero =>
      obtain ⟨_, rfl⟩ := bv_parsePairsAt_zero_elim hr
      exact ⟨by omega, fun _ => by omega⟩
    | succ k' =>
      exact ⟨by omega, fun _ => hr'.2 (by omega)⟩

theorem bv_evalSop_append {w : Nat} (env : Nat → BitVec w)
    (xs ys : List (List BvTerm × List BvTerm)) :
    evalSop env (xs ++ ys) = evalSop env xs + evalSop env ys := by
  induction xs with
  | nil => simp [evalSop]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩; simp [evalSop, ih, BitVec.add_assoc]

theorem bv_parseProbWords_elim {ws : List (BitVec 64)} {bp : BvPolyProb}
    (h : parseProbWords ws = some bp) :
    6 ≤ ws.length ∧
    ws.getD 0 0#64 = bvPolyMagic ∧
    bp.width = (ws.getD 1 0#64).toNat ∧ ValidWidth bp.width ∧
    bp.mode = (ws.getD 2 0#64).toNat ∧ bp.mode ≤ 1 ∧
    (bp.mode = 1 → (ws.getD 3 0#64).toNat = 0 ∧ (ws.getD 4 0#64).toNat = 0) ∧
    ∃ pos1 pos2,
      parsePairsAt ws (ws.getD 3 0#64).toNat 6 = some (bp.lhsProds, pos1) ∧
      parsePairsAt ws (ws.getD 4 0#64).toNat pos1 = some (bp.rhsProds, pos2) ∧
      parsePolysAt ws (ws.getD 5 0#64).toNat pos2 = some (bp.hyps, ws.length) := by
  unfold parseProbWords at h
  by_cases h6 : ws.length < 6
  · simp [h6] at h
  · simp only [h6, ↓reduceIte] at h
    by_cases hmag : (ws.getD 0 0#64 != bvPolyMagic) = true
    · rw [hmag] at h; simp at h
    · rw [Bool.eq_false_iff.mpr hmag] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hmagEq : ws.getD 0 0#64 = bvPolyMagic := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hmag; exact hmag
      by_cases hwBad : (!((ws.getD 1 0#64).toNat == 8 || (ws.getD 1 0#64).toNat == 16 ||
          (ws.getD 1 0#64).toNat == 32 || (ws.getD 1 0#64).toNat == 64)) = true
      · rw [hwBad] at h; simp at h
      · rw [Bool.eq_false_iff.mpr hwBad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hwV : ValidWidth (ws.getD 1 0#64).toNat := by
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hwBad
          unfold ValidWidth; by_cases h8 : (ws.getD 1 0#64).toNat = 8
          · exact Or.inl h8
          · by_cases h16 : (ws.getD 1 0#64).toNat = 16
            · exact Or.inr (Or.inl h16)
            · by_cases h32 : (ws.getD 1 0#64).toNat = 32
              · exact Or.inr (Or.inr (Or.inl h32))
              · by_cases h64 : (ws.getD 1 0#64).toNat = 64
                · exact Or.inr (Or.inr (Or.inr h64))
                · exfalso; exact hwBad ⟨⟨⟨h8, h16⟩, h32⟩, h64⟩
        split at h
        · cases h
        · rename_i hmLe
          by_cases hm1Bad : ((ws.getD 2 0#64).toNat == 1 &&
              ((ws.getD 3 0#64).toNat != 0 || (ws.getD 4 0#64).toNat != 0)) = true
          · rw [hm1Bad] at h; simp at h
          · rw [Bool.eq_false_iff.mpr hm1Bad] at h
            simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
            cases hl : parsePairsAt ws (ws.getD 3 0#64).toNat 6 with
            | none => rw [hl] at h; simp at h
            | some pl =>
              rcases pl with ⟨lhs, pos1⟩; rw [hl, Option.bind_some] at h
              cases hr : parsePairsAt ws (ws.getD 4 0#64).toNat pos1 with
              | none => rw [hr] at h; simp at h
              | some pr =>
                rcases pr with ⟨rhs, pos2⟩; rw [hr, Option.bind_some] at h
                cases hh : parsePolysAt ws (ws.getD 5 0#64).toNat pos2 with
                | none => rw [hh] at h; simp at h
                | some ph =>
                  rcases ph with ⟨hyps, pos3⟩; rw [hh, Option.bind_some] at h
                  by_cases hp3 : (pos3 == ws.length) = true
                  · simp only [hp3, ↓reduceIte, Option.some.injEq] at h
                    subst h
                    have hp3Eq : pos3 = ws.length := beq_iff_eq.mp hp3
                    subst hp3Eq
                    refine ⟨by omega, hmagEq, rfl, hwV, rfl, by dsimp only; omega, ?_,
                      pos1, pos2, rfl, hr, hh⟩
                    intro hm1
                    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hm1Bad
                    exact ⟨Classical.byContradiction fun hne => hm1Bad ⟨hm1, Or.inl hne⟩,
                      Classical.byContradiction fun hne => hm1Bad ⟨hm1, Or.inr hne⟩⟩
                  · simp [hp3] at h

theorem wp_bv_mul_acc_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMulAcc : Γ.Has "bvpoly_mul_acc" mulAccSpec)
    {p1 p2 work cap accLen sign : BitVec 64} {ws1 ws2 ws : List (BitVec 64)}
    {pt1 pt2 : List BvTerm} {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆ array (t := i64) work ws ⋆ R) m)
    (h1 : parsePolyAt ws1 0 = some (pt1, ws1.length))
    (h2 : parsePolyAt ws2 0 = some (pt2, ws2.length))
    (hl1 : ws1.length < 2 ^ 30) (hl2 : ws2.length < 2 ^ 30)
    (hws : 3 * cap.toNat ≤ ws.length) (hacc : accLen.toNat ≤ cap.toNat)
    (hcap : cap.toNat < 2 ^ 30)
    (hk : ∀ r ws' m', ws'.length = ws.length →
      (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆ array (t := i64) work ws' ⋆ R) m' →
      (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
        accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
        ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
          evalPoly env (termsSlice ws' cap.toNat 0 r.toNat) =
            evalPoly env (termsSlice ws cap.toNat 0 accLen.toNat) +
            sign.truncate w * (evalPoly env pt1 * evalPoly env pt2)) →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_mul_acc"
      (Arg.var p1, Arg.var p2, Arg.var work, Arg.var cap, Arg.var accLen,
       Arg.imm sign, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hMulAcc (p1, p2, work, cap, accLen, sign, ()) m _ X
      ⟨ws1, ws2, ws, pt1, pt2, R, hm, h1, h2, hl1, hl2, hws, hacc, hcap, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bv_check_sop_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hSop : Γ.Has "sc_bv_check_sop" scBvCheckSopSpec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes vmapBytes bpBytes : List UInt8} {bpWs : List (BitVec 64)}
    {pairs : List (List BvTerm × List BvTerm)} {endW : Nat}
    {tid vmapPtr nvAndW bpPtr posAndCnt : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hw : ValidWidth ((nvAndW.toNat / 256) % 256))
    (hvmap : BvVmapValid prob vmapBytes (nvAndW.toNat % 256) ((nvAndW.toNat / 256) % 256))
    (htid : NodeHasBvWidth prob tid.toNat ((nvAndW.toNat / 256) % 256))
    (hbo : bytesOf (t := i64) bpWs = bpBytes) (hws30 : bpWs.length < 2 ^ 30)
    (hpairs : parsePairsAt bpWs (posAndCnt.toNat / 2 ^ 32) (posAndCnt.toNat % 2 ^ 32) =
      some (pairs, endW))
    (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m)
    (hk : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
      (rc = 1#64 →
        let vmap := bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) tid.toNat =
            evalSop (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256) vmap) pairs) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_check_sop"
      (Arg.var st.workPtr, Arg.var tid, Arg.var vmapPtr, Arg.var nvAndW, Arg.var bpPtr,
       Arg.var posAndCnt, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hSop (st.workPtr, tid, vmapPtr, nvAndW, bpPtr, posAndCnt, ()) m _ X
      ⟨st, prob, probBytes, vmapBytes, bpBytes, bpWs, pairs, endW, R,
       rfl, hprob, hwf, htyp, hw, hvmap, htid, hbo, hws30, hpairs, hsw32, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bv_match_goal_lit_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hGoal : Γ.Has "sc_bv_match_goal_lit" scBvMatchGoalLitSpec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes vmapBytes bpBytes : List UInt8} {bpWs : List (BitVec 64)}
    {bp : BvPolyProb} {tid isPremNeg vmapPtr nvAndW bpPtr : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hw : ValidWidth ((nvAndW.toNat / 256) % 256))
    (hbpW : bp.width = (nvAndW.toNat / 256) % 256)
    (hvmap : BvVmapValid prob vmapBytes (nvAndW.toNat % 256) ((nvAndW.toNat / 256) % 256))
    (htid : tid.toNat < prob.nodes.size) (hisLe : isPremNeg.toNat ≤ 1)
    (hbo : bytesOf (t := i64) bpWs = bpBytes) (hws30 : bpWs.length < 2 ^ 30)
    (hparse : parseProbWords bpWs = some bp) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m)
    (hk : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
      (rc = 1#64 →
        let vmap := bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          (if isPremNeg = 0#64
           then ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat)
           else evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat)) →
          evalSop (mkBvPolyEnv prob M ρ bp.width vmap) bp.lhsProds ≠
            evalSop (mkBvPolyEnv prob M ρ bp.width vmap) bp.rhsProds) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_match_goal_lit"
      (Arg.var st.workPtr, Arg.var tid, Arg.imm isPremNeg, Arg.var vmapPtr, Arg.var nvAndW,
       Arg.var bpPtr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hGoal (st.workPtr, tid, isPremNeg, vmapPtr, nvAndW, bpPtr, ()) m _ X
      ⟨st, prob, probBytes, vmapBytes, bpBytes, bpWs, bp, R,
       rfl, hprob, hwf, htyp, hw, hbpW, hvmap, htid, hisLe, hbo, hws30, hparse, hsw32, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bv_justify_goal_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hJust : Γ.Has "sc_bv_justify_goal" scBvJustifyGoalSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes vmapBytes bpBytes : List UInt8}
    {factTerms : List (BitVec 32)} {bpWs : List (BitVec 64)}
    {stepIdx : Nat} {step : DecodedStep} {bp : BvPolyProb}
    {soff vmapPtr nvAndW bpPtr : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hcur : st.curStep.toNat = stepIdx) (hstepAt : cert.steps[stepIdx]? = some step)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hsoff : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hw : ValidWidth ((nvAndW.toNat / 256) % 256))
    (hbpW : bp.width = (nvAndW.toNat / 256) % 256)
    (hvmap : BvVmapValid prob vmapBytes (nvAndW.toNat % 256) ((nvAndW.toNat / 256) % 256))
    (hbo : bytesOf (t := i64) bpWs = bpBytes) (hws30 : bpWs.length < 2 ^ 30)
    (hparse : parseProbWords bpWs = some bp) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m)
    (hk : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
      (rc = 1#64 →
        let vmap := bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width vmap) bp.lhsProds ≠
            evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width vmap) bp.rhsProds) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_justify_goal"
      (Arg.var st.workPtr, Arg.var soff, Arg.var vmapPtr, Arg.var nvAndW,
       Arg.var bpPtr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hJust (st.workPtr, soff, vmapPtr, nvAndW, bpPtr, ()) m _ X
      ⟨st, prob, cert, probBytes, certBytes, vmapBytes, bpBytes, factTerms, bpWs,
       stepIdx, step, bp, R, rfl, hprob, hwf, htyp, hcert, hcdag, hnpn, hcur, hstepAt,
       hconclLt, hftLen, hsoff, hw, hbpW, hvmap, hbo, hws30, hparse, hsw32, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. `sc_bv_check_sop_wp` -/

private theorem wp_bv_mul8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * 8#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var a, Arg.imm 8, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bv_next_poly_pos {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pos n : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (pos + 1#64 + 3#64 * n, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var pos, Arg.imm 1, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.imm 3, Arg.var n, ())) fun m3 =>
      .let_ (Op.mk (.add i64) (Arg.var p1.fst, Arg.var m3.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bv_ptr_add_mul8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (base + off * 8#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var off, Arg.imm 8, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var base, Arg.var o.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bv_mul_acc_ptrs {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMulAcc : Γ.Has "bvpoly_mul_acc" mulAccSpec)
    {bpPtr pos p2 work cap accLen sign : BitVec 64} {ws1 ws2 ws : List (BitVec 64)}
    {pt1 pt2 : List BvTerm} {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (array (t := i64) (bpPtr + pos * 8#64) ws1 ⋆
      array (t := i64) (bpPtr + p2 * 8#64) ws2 ⋆ array (t := i64) work ws ⋆ R) m)
    (h1 : parsePolyAt ws1 0 = some (pt1, ws1.length))
    (h2 : parsePolyAt ws2 0 = some (pt2, ws2.length))
    (hl1 : ws1.length < 2 ^ 30) (hl2 : ws2.length < 2 ^ 30)
    (hws : 3 * cap.toNat ≤ ws.length) (hacc : accLen.toNat ≤ cap.toNat)
    (hcap : cap.toNat < 2 ^ 30)
    (hk : ∀ r ws' m', ws'.length = ws.length →
      (array (t := i64) (bpPtr + pos * 8#64) ws1 ⋆
        array (t := i64) (bpPtr + p2 * 8#64) ws2 ⋆ array (t := i64) work ws' ⋆ R) m' →
      (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
        accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
        ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
          evalPoly env (termsSlice ws' cap.toNat 0 r.toNat) =
            evalPoly env (termsSlice ws cap.toNat 0 accLen.toNat) +
            sign.truncate w * (evalPoly env pt1 * evalPoly env pt2)) →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var pos, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var bpPtr, Arg.var o1.fst, ())) fun q1 =>
      .let_ (Op.mk (.mul i64) (Arg.var p2, Arg.imm 8, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (Arg.var bpPtr, Arg.var o2.fst, ())) fun q2 =>
      .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_mul_acc"
        (Arg.var q1.fst, Arg.var q2.fst, Arg.var work, Arg.var cap, Arg.var accLen,
         Arg.imm sign, ()) k) m := by
  refine wp_bv_ptr_add_mul8 ?_; dsimp only
  refine wp_bv_ptr_add_mul8 ?_; dsimp only
  exact wp_bv_mul_acc_at hMulAcc hm h1 h2 hl1 hl2 hws hacc hcap hk

theorem bv_parsePolyAt_pos_elim {ws : List (BitVec 64)} {pos endPos : Nat}
    {poly : List BvTerm} (h : parsePolyAt ws pos = some (poly, endPos)) :
    pos < ws.length ∧
    (ws.getD pos 0#64).toNat ≤ 0x10000000 ∧
    3 * (ws.getD pos 0#64).toNat ≤ ws.length - pos - 1 ∧
    endPos = pos + 1 + 3 * (ws.getD pos 0#64).toNat := by
  unfold parsePolyAt at h
  by_cases hlt : pos < ws.length
  · simp only [hlt, ↓reduceIte] at h
    by_cases hok : (ws.getD pos 0#64).toNat ≤ 0x10000000 ∧
        3 * (ws.getD pos 0#64).toNat ≤ ws.length - pos - 1
    · simp only [hok, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨hlt, hok.1, hok.2, h.2.symm⟩
    · simp only [hok, ↓reduceIte] at h; cases h
  · simp only [hlt, ↓reduceIte] at h; cases h

theorem wp_join_grp0_fwd_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Jout : Cont []} {e : Tup Cont [[]] → Expr Val Cont [i64]}
    (he : ∀ Js : Tup Cont [[]], (∀ m', Jout () m' → Js.fst () m') → wp Γ Q X (e Js) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jout ()) .nil) e) m :=
  wp_join_grp0_bv (P := fun m' => Jout () m') (fun _ h => h) he

private theorem wp_unwrap_not_at_bv3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {prob : SundanceProb} {probBytes : List UInt8} {probPtr nodeOff tid : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hno : nodeOff.toNat = prob.hdr.layout.nodeOff) (htid : tid.toNat < prob.nodes.size)
    (hk : ∀ r, (r ≠ 0xFFFFFFFF#64 →
      ∃ n, prob.nodes[tid.toNat]? = some n ∧ n.op = NodeOp.not.toUInt16 ∧
        n.ar = .inline1 ∧ r.toNat = n.a0.toNat ∧ n.a0.toNat < prob.nodes.size) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "sc_unwrap_not"
      (Arg.var probPtr, Arg.var nodeOff, Arg.var tid, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hUnwrap (probPtr, nodeOff, tid, ()) m _ X ⟨prob, probBytes, R, hm, hprob, hwf, hno, htid, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem bv_mul8_eq_ofNat {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    x * 8#64 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have : x.toNat < 2 ^ 30 := hx
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

private theorem bv_pos_step_eq {pos n : BitVec 64} (h : pos.toNat + 1 + 3 * n.toNat < 2 ^ 64) :
    (pos + 1#64 + 3#64 * n).toNat = pos.toNat + 1 + 3 * n.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

private theorem wp_bv_check_sop_soa_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes vmapBytes bpBytes : List UInt8}
    {bpWs soa1 soa1_0 soa2 : List (BitVec 64)}
    {pairs : List (List BvTerm × List BvTerm)} {endW : Nat}
    {tidBv vmapPtr nvAndW bpPtr posAndCnt maskBv scr capBv r0 t0' t1' t2' al' : BitVec 64}
    {Rem R : Mem 64 → Prop}
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hMulAcc : Γ.Has "bvpoly_mul_acc" mulAccSpec)
    (hSort : Γ.Has "bvpoly_sort" sortSpec)
    (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec)
    (hw : ValidWidth ((nvAndW.toNat / 256) % 256))
    (hbo : bytesOf (t := i64) bpWs = bpBytes) (hws30 : bpWs.length < 2 ^ 30)
    (hbpLen : bpBytes.length = 8 * bpWs.length) (hbp60 : bpBytes.length < 2 ^ 60)
    (hpairs : parsePairsAt bpWs (posAndCnt.toNat / 2 ^ 32) (posAndCnt.toNat % 2 ^ 32) =
      some (pairs, endW))
    (hmaskEq : maskBv = widthMask ((nvAndW.toNat / 256) % 256))
    (hcap30 : capBv.toNat < 2 ^ 30)
    (hs1_0 : soa1_0.length = 3 * capBv.toNat) (hs2L : soa2.length = 3 * capBv.toNat)
    (hr0Le : r0.toNat ≤ capBv.toNat)
    (hm1 : (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ region scr 768 ⋆
      array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆ region (scr + 800#64) 224 ⋆
      array (t := i64) (scr + 1024#64) soa1_0 ⋆
      (array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆ Rem ⋆
        SundanceStateAt st.workPtr st ⋆ bytes bpPtr bpBytes ⋆ R)) m1)
    (hev0 : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      evalPoly (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
          (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)))
        (termsSlice soa1_0 capBv.toNat 0 r0.toNat) =
      evalPoly (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
          (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)))
        (termsSlice soa1 capBv.toNat 0 0) +
      (1#64).truncate ((nvAndW.toNat / 256) % 256) *
        evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) tidBv.toNat)
    (hUnPair : ∀ a0 a1 a2 a3 s1 s2 m', s1.length = 3 * capBv.toNat → s2.length = 3 * capBv.toNat →
      (region scr 768 ⋆ array (t := i64) (scr + 768#64) [a0, a1, a2, a3] ⋆
        region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) s1 ⋆
        array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) s2 ⋆ Rem ⋆
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          bytes bpPtr bpBytes ⋆ R)) m' →
      (region scr st.subWorkLen.toNat ⋆
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          bytes bpPtr bpBytes ⋆ R)) m')
    (hUnAll : ∀ a0 a1 a2 a3 sA m', sA.length = 6 * capBv.toNat →
      (region scr 768 ⋆ array (t := i64) (scr + 768#64) [a0, a1, a2, a3] ⋆
        region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) sA ⋆ Rem ⋆
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          bytes bpPtr bpBytes ⋆ R)) m' →
      (region scr st.subWorkLen.toNat ⋆
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          bytes bpPtr bpBytes ⋆ R)) m')
    (hQ : ∀ rc m', rc = 0#64 ∨ rc = 1#64 →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        bytes bpPtr bpBytes ⋆ region scr st.subWorkLen.toNat ⋆ R) m' →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) tidBv.toNat =
          evalSop (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
            (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256))) pairs) →
      Q (rc, ()) m') :
    wp Γ Q X (.group (sig := [[i64, i64, i64]]) (fun Js => .cons (fun p =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
        (Arg.var p.snd.snd.fst, Arg.var (posAndCnt >>> (32 : Nat)), ())) fun p1 =>
      .jnz (Arg.var p1.fst)
        (.let_ (Op.mk (.mul i64) (Arg.var p.snd.fst, Arg.imm 8, ())) fun p2 =>
        .call (as := [i64, i64]) (bs := [i64]) "sc_rd64"
          (Arg.var bpPtr, Arg.var p2.fst, ()) fun p3 =>
        .let_ (Op.mk (.add i64) (Arg.var p.snd.fst, Arg.imm 1, ())) fun p4 =>
        .let_ (Op.mk (.mul i64) (Arg.imm 3, Arg.var p3.fst, ())) fun p5 =>
        .let_ (Op.mk (.add i64) (Arg.var p4.fst, Arg.var p5.fst, ())) fun p6 =>
        .let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 8, ())) fun p7 =>
        .call (as := [i64, i64]) (bs := [i64]) "sc_rd64"
          (Arg.var bpPtr, Arg.var p7.fst, ()) fun p8 =>
        .let_ (Op.mk (.mul i64) (Arg.var p.snd.fst, Arg.imm 8, ())) fun p9 =>
        .let_ (Op.mk (.add i64) (Arg.var bpPtr, Arg.var p9.fst, ())) fun p10 =>
        .let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 8, ())) fun p11 =>
        .let_ (Op.mk (.add i64) (Arg.var bpPtr, Arg.var p11.fst, ())) fun p12 =>
        .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_mul_acc"
          (Arg.var p10.fst, Arg.var p12.fst, Arg.var (scr + 1024#64), Arg.var capBv,
            Arg.var p.fst, Arg.imm 18446744073709551615, ()) fun p13 =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
          (Arg.var p13.fst, Arg.imm 18446744073709551615, ())) fun p14 =>
        .jnz (Arg.var p14.fst) (.ret (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var p6.fst, Arg.imm 1, ())) fun p15 =>
          .let_ (Op.mk (.mul i64) (Arg.imm 3, Arg.var p8.fst, ())) fun p16 =>
          .let_ (Op.mk (.add i64) (Arg.var p15.fst, Arg.var p16.fst, ())) fun p17 =>
          .let_ (Op.mk (.add i64) (Arg.var p.snd.snd.fst, Arg.imm 1, ())) fun p18 =>
          .jump Js.fst (Arg.var p13.fst, Arg.var p17.fst, Arg.var p18.fst, ())))
        (.call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_sort"
          (Arg.var (scr + 1024#64), Arg.var capBv, Arg.var p.fst, ()) fun _ =>
        .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bvpoly_check_zero"
          (Arg.var (scr + 1024#64), Arg.var capBv, Arg.var p.fst, Arg.var maskBv, ()) fun pr =>
        .ret (Arg.var pr.fst, ()))) .nil)
      (fun Js => .jump Js.fst
        (Arg.var r0, Arg.var (posAndCnt &&& 4294967295), Arg.imm 0, ()))) m1 := by
  let startWBv := posAndCnt &&& 4294967295
  let countBv := posAndCnt >>> (32 : Nat)
  have hstW : startWBv.toNat = posAndCnt.toNat % 2 ^ 32 := bv_and_u32_toNat posAndCnt
  have hcntE : countBv.toNat = posAndCnt.toNat / 2 ^ 32 := by
    dsimp only [countBv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region scr st.subWorkLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (accBv, posBv, jBv, ()) ml =>
      jBv.toNat ≤ countBv.toNat ∧ accBv.toNat ≤ capBv.toNat ∧
      ∃ (done rest : List (List BvTerm × List BvTerm)) (soaCur : List (BitVec 64)),
        pairs = done ++ rest ∧
        parsePairsAt bpWs (countBv.toNat - jBv.toNat) posBv.toNat = some (rest, endW) ∧
        soaCur.length = 3 * capBv.toNat ∧
        (bytes bpPtr bpBytes ⋆ array (t := i64) (scr + 1024#64) soaCur ⋆
          array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆
          region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
          region (scr + 800#64) 224 ⋆ Rem ⋆ SundanceStateAt st.workPtr st ⋆
          bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) ml ∧
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          let env := mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
            (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256))
          evalPoly env (termsSlice soaCur capBv.toNat 0 accBv.toNat) =
            evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) tidBv.toNat -
            evalSop env done)
    (fun (_, _, jBv, ()) _ => countBv.toNat - jBv.toNat)
    (by rintro Jl hJl; simp only [wp]
        refine hJl (r0, startWBv, 0#64, ()) m1 ⟨Nat.zero_le _, hr0Le, [], pairs, soa1_0, rfl,
          by change parsePairsAt bpWs (countBv.toNat - 0) startWBv.toNat = _
             rw [Nat.sub_zero, hstW, hcntE]; exact hpairs, hs1_0,
          by framecalc using hm1, fun M ρ => ?_⟩
        have h1 := hev0 M ρ
        rw [show termsSlice soa1 capBv.toNat 0 0 = [] from rfl, evalPoly_nil,
          BitVec.zero_add, truncate_one (validWidth_pos hw), BitVec.one_mul] at h1
        simpa [evalSop] using h1) ?_
  rintro Jl ⟨accBv, posBv, jBv, ⟨⟩⟩ ml ⟨hjLe, haccLe, done, rest, soaCur, hpEq, hremP,
    hsoaL, hmL, hevL⟩ ihL
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hjLt => ?_) (fun hjGe => ?_)
  · dsimp only at hjLt; change jBv.toNat < countBv.toNat at hjLt
    rw [show countBv.toNat - jBv.toNat =
      (countBv.toNat - jBv.toNat - 1) + 1 by omega] at hremP
    obtain ⟨a, b, p2Nat, p3Nat, rest', haP, hbP, hrP, hrestEq⟩ :=
      bv_parsePairsAt_succ_elim hremP
    obtain ⟨hp1Lt, _, _, hp2Def⟩ := bv_parsePolyAt_pos_elim haP
    obtain ⟨hp2Lt, _, _, hp3Def⟩ := bv_parsePolyAt_pos_elim hbP
    have hpos30 : posBv.toNat < 2 ^ 30 := by omega
    have hp230 : p2Nat < 2 ^ 30 := by omega
    have hp3Le : p3Nat ≤ bpWs.length := (parsePolyAt_of_slice hbP).2.2.1
    have hbpL : (bytes bpPtr bpBytes ⋆ (array (t := i64) (scr + 1024#64) soaCur ⋆
        array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆
        region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
        region (scr + 800#64) 224 ⋆ Rem ⋆ SundanceStateAt st.workPtr st ⋆
        bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) ml := by framecalc using hmL
    refine wp_bv_mul8 ?_; dsimp only
    have hm8_1 : (posBv * 8#64).toNat = 8 * posBv.toNat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    refine wp_rd64_at hRd64 hbpL hbp60 (by rw [hm8_1]; omega) ?_; dsimp only
    let n1Bv := rd64Bv64 bpBytes (posBv * 8#64).toNat
    have hn1Eq : n1Bv = bpWs.getD posBv.toNat 0#64 := by
      dsimp only [n1Bv]; rw [hm8_1]; exact bv_rd64Bv64_of_bytesOf hbo hp1Lt
    refine wp_bv_next_poly_pos ?_; dsimp only
    let p2Bv := posBv + 1#64 + 3#64 * n1Bv
    have hp2Eq : p2Bv.toNat = p2Nat := by
      dsimp only [p2Bv]
      rw [bv_pos_step_eq (by rw [congrArg BitVec.toNat hn1Eq]; omega),
        congrArg BitVec.toNat hn1Eq]; omega
    refine wp_bv_mul8 ?_; dsimp only
    have hm8_2 : (p2Bv * 8#64).toNat = 8 * p2Nat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hp2Eq]; omega
    refine wp_rd64_at hRd64 hbpL hbp60 (by rw [hm8_2]; omega) ?_; dsimp only
    let n2Bv := rd64Bv64 bpBytes (p2Bv * 8#64).toNat
    have hn2Eq : n2Bv = bpWs.getD p2Nat 0#64 := by
      dsimp only [n2Bv]; rw [hm8_2]; exact bv_rd64Bv64_of_bytesOf hbo hp2Lt
    have hslice2 := bv_bytes64_slice_2 hbo (by omega)
      (p1 := posBv.toNat) (p2 := p2Nat) (p3 := p3Nat) (by omega) (by omega) hp3Le hbpL
    have haS := parsePolyAt_of_slice haP
    have hbS := parsePolyAt_of_slice hbP
    have hp2M8 : p2Bv * 8#64 = BitVec.ofNat 64 (8 * p2Nat) := by
      rw [bv_mul8_eq_ofNat (by omega), hp2Eq]
    have hmMul : (array (t := i64) (bpPtr + posBv * 8#64)
        ((bpWs.drop posBv.toNat).take (p2Nat - posBv.toNat)) ⋆
        array (t := i64) (bpPtr + p2Bv * 8#64)
          ((bpWs.drop p2Nat).take (p3Nat - p2Nat)) ⋆
        array (t := i64) (scr + 1024#64) soaCur ⋆
        (array (t := i64) bpPtr (bpWs.take posBv.toNat) ⋆
          array (t := i64) (bpPtr + BitVec.ofNat 64 (8 * p3Nat)) (bpWs.drop p3Nat) ⋆
          array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆
          region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
          region (scr + 800#64) 224 ⋆ Rem ⋆ SundanceStateAt st.workPtr st ⋆
          bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) ml := by
      rw [bv_mul8_eq_ofNat hpos30, hp2M8]
      have h1 := hslice2.1; framecalc using h1
    refine wp_bv_mul_acc_ptrs hMulAcc hmMul haS.1 hbS.1 (by omega) (by omega)
      (by change 3 * capBv.toNat ≤ soaCur.length; omega) haccLe hcap30
      fun rN soaN mN hsoaNL hmN hmulOk => ?_
    have hmNJoin : (bytes bpPtr bpBytes ⋆ array (t := i64) (scr + 1024#64) soaN ⋆
        array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆
        region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
        region (scr + 800#64) 224 ⋆ Rem ⋆ SundanceStateAt st.workPtr st ⋆
        bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) mN := by
      have hmN' : (array (t := i64) (bpPtr + posBv * 8#64)
          ((bpWs.drop posBv.toNat).take (p2Nat - posBv.toNat)) ⋆
          array (t := i64) (bpPtr + p2Bv * 8#64)
            ((bpWs.drop p2Nat).take (p3Nat - p2Nat)) ⋆
          array (t := i64) (scr + 1024#64) soaN ⋆
          (array (t := i64) bpPtr (bpWs.take posBv.toNat) ⋆
            array (t := i64) (bpPtr + BitVec.ofNat 64 (8 * p3Nat)) (bpWs.drop p3Nat) ⋆
            array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆
            region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
            region (scr + 800#64) 224 ⋆ Rem ⋆ SundanceStateAt st.workPtr st ⋆
            bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mN := hmN
      rw [bv_mul8_eq_ofNat hpos30, hp2M8] at hmN'
      have h1 := hslice2.2 (array (t := i64) (scr + 1024#64) soaN ⋆
        array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆
        region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
        region (scr + 800#64) 224 ⋆ Rem ⋆ SundanceStateAt st.workPtr st ⋆
        bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) mN (by framecalc using hmN')
      framecalc using h1
    have hret0N : Q (0#64, ()) mN :=
      hret0 mN (by have h := hUnPair t0' t1' t2' al' soaN soa2 mN (by omega) hs2L
                     (by framecalc using hmNJoin)
                   framecalc using h)
    refine wp_let_cmp_eq_var_ret0 hret0N fun hrNNe => ?_
    have hrNNe' : rN ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => hrNNe (h.trans BitVec.ofNat_eq_ofNat)
    obtain ⟨_, hrNLe, hevN⟩ := hmulOk hrNNe'
    refine wp_bv_next_poly_pos ?_; dsimp only
    refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    let p3Bv := p2Bv + 1#64 + 3#64 * n2Bv
    have hp3Eq : p3Bv.toNat = p3Nat := by
      dsimp only [p3Bv]
      rw [bv_pos_step_eq (by rw [hp2Eq, congrArg BitVec.toNat hn2Eq]; omega),
        hp2Eq, congrArg BitVec.toNat hn2Eq]; omega
    have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := bv64_toNat_add_one (by omega)
    refine ihL (rN, p3Bv, jBv + 1#64, ()) mN (by dsimp only; rw [hj1]; omega)
      ⟨by omega, hrNLe, done ++ [(a, b)], rest', soaN,
        by rw [hpEq, hrestEq, List.append_assoc]; rfl,
        by rw [hj1, hp3Eq, show countBv.toNat - (jBv.toNat + 1) =
          countBv.toNat - jBv.toNat - 1 by omega]; exact hrP,
        by omega, hmNJoin, fun M ρ => ?_⟩
    have hne := hevN ((nvAndW.toNat / 256) % 256) (validWidth_le64 hw)
      (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
        (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)))
    have hneg1 : (0xFFFFFFFFFFFFFFFF : BitVec 64) = 0xFFFFFFFFFFFFFFFF#64 :=
      BitVec.ofNat_eq_ofNat.symm
    change evalPoly _ (termsSlice soaN capBv.toNat 0 rN.toNat) =
      evalPoly _ (termsSlice soaCur capBv.toNat 0 accBv.toNat) +
      (0xFFFFFFFFFFFFFFFF : BitVec 64).truncate _ * _ at hne
    rw [hevL M ρ, hneg1, truncate_neg_one (validWidth_le64 hw), BitVec.neg_mul,
      BitVec.one_mul, ← BitVec.sub_eq_add_neg] at hne
    have hs1 : evalSop (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
        (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256))) [(a, b)] =
        evalPoly (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
          (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256))) a *
        evalPoly (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
          (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256))) b := by
      simp [evalSop]
    dsimp only
    rw [hne, bv_evalSop_append, hs1, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.neg_add, BitVec.sub_eq_add_neg]
  · dsimp only at hjGe; change countBv.toNat ≤ jBv.toNat at hjGe
    have hjEq : countBv.toNat - jBv.toNat = 0 := by omega
    rw [hjEq] at hremP
    obtain ⟨rfl, _⟩ := bv_parsePairsAt_zero_elim hremP
    rw [List.append_nil] at hpEq; subst hpEq
    have hmSort : (array (t := i64) (scr + 1024#64) (soaCur ++ soa2) ⋆
        (bytes bpPtr bpBytes ⋆ region scr 768 ⋆
          array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
          region (scr + 800#64) 224 ⋆ Rem ⋆ SundanceStateAt st.workPtr st ⋆
          bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) ml :=
      bv_soa_merge_pair hsoaL (by framecalc using hmL)
    refine wp_bv_sort_at hSort hmSort (by simp [hsoaL, hs2L]; omega) haccLe hcap30
      fun soaS m3 hsoaSL hperm hm3 => ?_
    have hsoaSL' : soaS.length = 6 * capBv.toNat := by simp [hsoaL, hs2L] at hsoaSL; omega
    refine wp_bv_check_zero_at hZero hm3 (by change 3 * capBv.toNat ≤ soaS.length; omega)
      haccLe hcap30 hw hmaskEq fun rc h01 hzeroOk => ?_; dsimp only; simp only [wp]
    have hmFinal : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        region scr st.subWorkLen.toNat ⋆ R) m3 := by
      have h := hUnAll t0' t1' t2' al' soaS m3 hsoaSL' (by framecalc using hm3)
      framecalc using h
    refine hQ rc m3 h01 hmFinal fun hrc1 M ρ => ?_
    have h0 := hzeroOk hrc1 (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
      (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)))
    rw [evalPoly_perm _ hperm,
      bv_termsSlice_append_left soaCur soa2 capBv.toNat accBv.toNat hsoaL haccLe,
      hevL M ρ] at h0
    exact bv_eq_of_sub_zero h0

theorem sc_bv_check_sop_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hPolyMatch : Γ.Has "sc_bv_check_poly_match" scBvCheckPolyMatchSpec)
    (hAcc : Γ.Has "sc_bv_accum_expr" scBvAccumExprSpec)
    (hMulAcc : Γ.Has "bvpoly_mul_acc" mulAccSpec)
    (hSort : Γ.Has "bvpoly_sort" sortSpec)
    (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec) :
    ∀ xs m Q X, scBvCheckSopSpec xs m Q X → Func.wp Γ sc_bv_check_sop_body xs m Q X := by
  rintro ⟨statePtr, tidBv, vmapPtr, nvAndW, bpPtr, posAndCnt, ⟨⟩⟩ mem Q X
    ⟨st, prob, probBytes, vmapBytes, bpBytes, bpWs, pairs, endW, R,
     rfl, hprob, hwf, htyp, hw, hvmap, htid, hbo, hws30, hpairs, hsw32, hm, hQ⟩
  unfold Func.wp sc_bv_check_sop_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnoB := hpv.node_bound
  have hbpLen : bpBytes.length = 8 * bpWs.length := by rw [← hbo]; exact bv_bytesOf_i64_length _
  have hbp60 : bpBytes.length < 2 ^ 60 := by omega
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hret0M : Q (0#64, ()) mem := hret0 mem hm
  obtain ⟨⟨_, hc0⟩, _, _, _, _, ⟨_, hc112⟩⟩ :=
    sundanceStateAt_fields (m := mem) (by framecalc using hm)
  dsimp only
  refine wp_load_cell64_off hc112 ?_; refine wp_let_cmp_ult_imm_ret0 hret0M fun hswGe => ?_
  change 1088 ≤ st.subWorkLen.toNat at hswGe
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 32) rfl (by decide) ?_
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 8) rfl (by decide) ?_
  refine wp_let_and_imm ?_; dsimp only
  let startWBv := posAndCnt &&& 4294967295
  let countBv := posAndCnt >>> (32 : Nat)
  let nVarsBv := nvAndW &&& 255
  let widthBv := (nvAndW >>> (8 : Nat)) &&& 255
  have hstW : startWBv.toNat = posAndCnt.toNat % 2 ^ 32 := bv_and_u32_toNat posAndCnt
  have hcntE : countBv.toNat = posAndCnt.toNat / 2 ^ 32 := by
    dsimp only [countBv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnvE : nVarsBv.toNat = nvAndW.toNat % 256 := bv_and_ff_toNat nvAndW
  have hwE : widthBv.toNat = (nvAndW.toNat / 256) % 256 := by
    change ((nvAndW >>> (8 : Nat)) &&& 0xFF#64).toNat = _
    rw [bv_and_ff_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine wp_bv_width_mask_at hMask fun maskBv hmaskOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hmaskNe0 => ?_
  have hmaskEq : maskBv = widthMask ((nvAndW.toNat / 256) % 256) := by
    rw [← hwE]; exact (hmaskOk hmaskNe0).2
  refine wp_load_cell64_0 hc0 ?_
  have hpbMem : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  let nodeOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2#64).toNat)
  have hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff :=
    probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
  -- Join point after `if (count == 1)` fast path: general SoA accumulation loop
  refine wp_join_grp0_bv
    (P := fun mA => (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) mA)
    (fun mA hmA => by
      have hret0A : Q (0#64, ()) mA := hret0 mA hmA
      obtain ⟨_, _, ⟨_, hc32A⟩, _, ⟨_, hc104A⟩, ⟨_, hc112A⟩⟩ :=
        sundanceStateAt_fields (m := mA) (by framecalc using hmA)
      refine wp_load_cell64_off hc32A ?_; refine wp_load_cell64_off hc104A ?_
      refine wp_let_add_var ?_; dsimp only
      refine wp_load_cell64_off hc112A ?_; refine wp_let_sub_imm_bv ?_; dsimp only
      refine wp_let_lshr_imm (n := 6) rfl (by decide) ?_; dsimp only
      let scr := st.workPtr + st.subWorkOff
      let capBv := (st.subWorkLen - 1024) >>> (6 : Nat)
      have hcapE : capBv.toNat = (st.subWorkLen.toNat - 1024) / 64 := by
        dsimp only [capBv]
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          bv64_sub_toNat_eq (by change 1024 ≤ st.subWorkLen.toNat; omega)]; rfl
      refine wp_let_cmp_eq_imm_ret0 hret0A fun hcapNe0 => ?_
      refine wp_let_cmp_uge_imm_ret0 hret0A fun hcapLt30 => ?_
      have hcapPos : 0 < capBv.toNat := bv64_ne0_toNat_pos hcapNe0
      have hcap30 : capBv.toNat < 2 ^ 30 := by change capBv.toNat < 0x40000000 at hcapLt30; omega
      obtain ⟨t0, t1, t2, t3, soa1, soa2, Rem, hs1L, hs2L, hmCarv, hUnPair, hUnAll⟩ :=
        bv_subwork_carve_soa (scr := scr) (swLen := st.subWorkLen.toNat) (cap := capBv.toNat)
          hswGe hsw32 hcapE (m := mA) (by framecalc using hmA)
      refine wp_let_add_imm_bv ?_; dsimp only
      have htmpM : (array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆
          (region scr 768 ⋆ region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soa1 ⋆
            array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆ Rem ⋆
            SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
            bytes bpPtr bpBytes ⋆ R)) mA := by framecalc using hmCarv
      refine wp_bv_store_tmp3_zero htmpM fun m0 hm0 => ?_
      refine wp_bv_pack_or_shl32 ?_; dsimp only
      have hpk := bv_pack32_parts (lo := nVarsBv) (hi := capBv) (by omega) (by omega)
      have hmAcc : (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ region scr 768 ⋆
          array (t := i64) (scr + 768#64) [t0, t1, t2, 0#64] ⋆ region (scr + 800#64) 224 ⋆
          array (t := i64) (scr + 1024#64) soa1 ⋆
          (array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆ Rem ⋆
            SundanceStateAt st.workPtr st ⋆ bytes bpPtr bpBytes ⋆ R)) m0 := by framecalc using hm0
      refine wp_bv_accum_expr_at hAcc hmAcc hprob hwf htyp hw
        (by rw [hpk.1, hnvE]; exact hvmap) htid (by rw [hpk.2]; exact hcapPos)
        (by rw [hpk.2]; exact hcap30) (by rw [hpk.2]; exact hs1L) (Nat.zero_le _)
        fun r0 t0' t1' t2' al' soa1_0 m1 hs1_0 hm1 haccOk => ?_
      have hret0_1 : Q (0#64, ()) m1 :=
        hret0 m1 (by have h := hUnPair t0' t1' t2' al' soa1_0 soa2 m1
                       (by rw [hpk.2] at hs1_0; exact hs1_0) hs2L (by framecalc using hm1)
                     framecalc using h)
      refine wp_let_cmp_eq_var_ret0 hret0_1 fun hr0Ne => ?_
      have hr0Ne' : r0 ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => hr0Ne (h.trans BitVec.ofNat_eq_ofNat)
      obtain ⟨_, _, hr0Le, hev0⟩ := haccOk hr0Ne'
      rw [hpk.2] at hs1_0 hr0Le
      refine wp_let_add_imm_bv ?_; dsimp only
      exact wp_bv_check_sop_soa_loop hRd64 hMulAcc hSort hZero hw hbo hws30 hbpLen hbp60 hpairs
        hmaskEq hcap30 hs1_0 hs2L hr0Le hm1
        (fun M ρ => by have h1 := hev0 M ρ; rwa [hpk.1, hpk.2, hnvE] at h1)
        (fun a0 a1 a2 a3 s1 s2 m' h1 h2 hm => by
          have h := hUnPair a0 a1 a2 a3 s1 s2 m' h1 h2 (by framecalc using hm); framecalc using h)
        (fun a0 a1 a2 a3 sA m' h1 hm => by
          have h := hUnAll a0 a1 a2 a3 sA m' h1 (by framecalc using hm); framecalc using h) hQ) ?_
  -- `if (count == 1)` fast path
  rintro Jfall hJfall
  refine wp_let_cmp_eq_imm_split (fun hcnt1 => ?_) (fun _ => by
    simp only [wp]; exact hJfall mem hm)
  have hcnt1N : countBv.toNat = 1 := congrArg BitVec.toNat hcnt1
  obtain ⟨htidLt, nd, hndAt, sr, hsrAt, hsrBv, hsrW⟩ := htid
  have hrec : (nodeOff + tidBv * 16#64).toNat = prob.hdr.layout.nodeOff + 16 * tidBv.toNat := by
    rw [bv64_add_mul16_toNat_fast (by rw [hnoEq]; omega), hnoEq]
  have hr4 : (nodeOff + tidBv * 16#64 + 4#64).toNat =
      prob.hdr.layout.nodeOff + 16 * tidBv.toNat + 4 := by
    rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 4 < _; omega), hrec]; rfl
  have hr8 : (nodeOff + tidBv * 16#64 + 8#64).toNat =
      prob.hdr.layout.nodeOff + 16 * tidBv.toNat + 8 := by
    rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 8 < _; omega), hrec]; rfl
  obtain ⟨nd', hndAt', ha0W, ha1W, hopW, harW, _⟩ := hpv.node_get tidBv.toNat htidLt
  rw [hndAt, Option.some.injEq] at hndAt'; subst hndAt'
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
    (by change (nodeOff + tidBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hr8]; omega) ?_; dsimp only
  let w2Bv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 8#64).toNat
  have hopE : (w2Bv &&& 65535#64).toNat = nd.op.toNat :=
    rd32Bv64_u16_of_off (nodeOff + tidBv * 16#64 + 8#64) hr8 hopW
  have harE : (w2Bv >>> (16 : Nat)).toNat = nd.ar.toUInt16.toNat :=
    rd32Bv64_hi16_u16_of_off (nodeOff + tidBv * 16#64 + 8#64) hr8 harW
  refine wp_join_grp0_fwd_bv fun Jf2 hJf2 => ?_
  refine wp_let_and_imm ?_; refine wp_let_cmp_eq_imm_split (fun hop75 => ?_) (fun _ => by
    simp only [wp]; exact hJf2 mem (hJfall mem hm))
  refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
  refine wp_let_cmp_eq_imm_split (fun har2 => ?_) (fun _ => by
    simp only [wp]; exact hJf2 mem (hJfall mem hm))
  have hopEq : nd.op = NodeOp.bvmul.toUInt16 := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat hop75
    change (w2Bv &&& 65535#64).toNat = 75 at h; rw [hopE] at h; exact h
  have harEq : nd.ar = .inline2 := bv_ar_from_u16.2.1 (by
    have h := congrArg BitVec.toNat har2; change (w2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
  refine wp_rd32_at hRd32 hpbMem hplen60
    (by change (nodeOff + tidBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
    (by change (nodeOff + tidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_; dsimp only
  let e1Bv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64).toNat
  let e2Bv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 4#64).toNat
  have he1E : e1Bv.toNat = nd.a0.toNat := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64) hrec ha0W
  have he2E : e2Bv.toNat = nd.a1.toNat :=
    rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 4#64) hr4 ha1W
  rw [← hcntE, hcnt1N, ← hstW] at hpairs
  obtain ⟨a, b, p2Nat, p3Nat, rest0, haP, hbP, hr0, hpairsEq⟩ := bv_parsePairsAt_succ_elim hpairs
  obtain ⟨rfl, _⟩ := bv_parsePairsAt_zero_elim hr0
  obtain ⟨hp1Lt, _, _, hp2Def⟩ := bv_parsePolyAt_pos_elim haP
  have haS := parsePolyAt_of_slice haP
  have hbS := parsePolyAt_of_slice hbP
  have hst30 : startWBv.toNat < 2 ^ 30 := by omega
  have hp230 : p2Nat < 2 ^ 30 := by omega
  have hbpM : (bytes bpPtr bpBytes ⋆ (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem :=
    by framecalc using hm
  refine wp_bv_mul8 ?_; dsimp only
  have hm8_s : (startWBv * 8#64).toNat = 8 * startWBv.toNat := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  refine wp_rd64_at hRd64 hbpM hbp60
    (by change (startWBv * 8#64).toNat + 8 ≤ _; rw [hm8_s]; omega) ?_
  dsimp only
  let n1Bv := rd64Bv64 bpBytes (startWBv * 8#64).toNat
  have hn1Eq : n1Bv = bpWs.getD startWBv.toNat 0#64 := by
    dsimp only [n1Bv]; rw [hm8_s]; exact bv_rd64Bv64_of_bytesOf hbo hp1Lt
  refine wp_bv_next_poly_pos ?_; dsimp only
  let p2Bv := startWBv + 1#64 + 3#64 * n1Bv
  have hp2Eq : p2Bv.toNat = p2Nat := by
    dsimp only [p2Bv]
    rw [bv_pos_step_eq (by rw [congrArg BitVec.toNat hn1Eq]; omega),
      congrArg BitVec.toNat hn1Eq]; omega
  obtain ⟨c0, c1, hc0At, hc1At, hs0Eq, hs1Eq⟩ :=
    probTyped_bv2_children htyp hndAt harEq (Or.inr (Or.inr hopEq))
  have hchLt := (hwf.1.2 tidBv.toNat htidLt nd hndAt).2.2
  have he1Lt : e1Bv.toNat < prob.nodes.size := by
    have h := hchLt nd.a0.toNat (by simp [dagNodeChildIds, harEq]); omega
  have he2Lt : e2Bv.toNat < prob.nodes.size := by
    have h := hchLt nd.a1.toNat (by simp [dagNodeChildIds, harEq]); omega
  have he1Ok : NodeHasBvWidth prob e1Bv.toNat ((nvAndW.toNat / 256) % 256) :=
    ⟨he1Lt, c0, by rw [he1E]; exact hc0At, sr, by rw [hs0Eq]; exact hsrAt, hsrBv, hsrW⟩
  have he2Ok : NodeHasBvWidth prob e2Bv.toNat ((nvAndW.toNat / 256) % 256) :=
    ⟨he2Lt, c1, by rw [he2E]; exact hc1At, sr, by rw [hs1Eq]; exact hsrAt, hsrBv, hsrW⟩
  -- Call 1: `sc_bv_check_poly_match(state_ptr, e1, vmap_ptr, nv_and_w, bp_ptr + start_w * 8)`
  refine wp_bv_ptr_add_mul8 ?_; dsimp only
  have hsl1 := bv_bytes64_slice_1 hbo (by omega) (lo := startWBv.toNat) (hi := p2Nat)
    (by omega) (by omega) hbpM
  have hmPM1 : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆
      bytes (bpPtr + startWBv * 8#64)
        (bytesOf (t := i64) ((bpWs.drop startWBv.toNat).take (p2Nat - startWBv.toNat))) ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (array (t := i64) bpPtr (bpWs.take startWBv.toNat) ⋆
        array (t := i64) (bpPtr + BitVec.ofNat 64 (8 * p2Nat)) (bpWs.drop p2Nat) ⋆ R)) mem := by
    rw [bv_mul8_eq_ofNat hst30]; have h1 := hsl1.1; framecalc using h1
  refine wp_bv_check_poly_match_at hPolyMatch hprob hwf htyp hw hvmap he1Ok rfl haS.1
    (by rw [bv_bytesOf_i64_length]; omega) hsw32 hmPM1 fun rc1 m1 _ hm1 hok1 => ?_
  have hm1Join : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m1 := by
    have h1 := hsl1.2 (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m1
      (by rw [bv_mul8_eq_ofNat hst30] at hm1; framecalc using hm1)
    framecalc using h1
  refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => by
    simp only [wp]; exact hJf2 m1 (hJfall m1 hm1Join))
  -- Call 2: `sc_bv_check_poly_match(state_ptr, e2, vmap_ptr, nv_and_w, bp_ptr + p2_w * 8)`
  refine wp_bv_ptr_add_mul8 ?_; dsimp only
  have hbpM1 : (bytes bpPtr bpBytes ⋆ (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) m1 :=
    by framecalc using hm1Join
  have hsl2 := bv_bytes64_slice_1 hbo (by omega) (lo := p2Nat) (hi := p3Nat)
    (by omega) (by omega) hbpM1
  have hp2M8s : p2Bv * 8#64 = BitVec.ofNat 64 (8 * p2Nat) := by
    rw [bv_mul8_eq_ofNat (by omega), hp2Eq]
  have hmPM2 : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆
      bytes (bpPtr + p2Bv * 8#64)
        (bytesOf (t := i64) ((bpWs.drop p2Nat).take (p3Nat - p2Nat))) ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (array (t := i64) bpPtr (bpWs.take p2Nat) ⋆
        array (t := i64) (bpPtr + BitVec.ofNat 64 (8 * p3Nat)) (bpWs.drop p3Nat) ⋆ R)) m1 := by
    rw [hp2M8s]; have h1 := hsl2.1; framecalc using h1
  refine wp_bv_check_poly_match_at hPolyMatch hprob hwf htyp hw hvmap he2Ok rfl hbS.1
    (by rw [bv_bytesOf_i64_length]; omega) hsw32 hmPM2 fun rc2 m2 _ hm2 hok2 => ?_
  have hm2Join : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m2 := by
    have h1 := hsl2.2 (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m2
      (by have hm2' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
            bytes vmapPtr vmapBytes ⋆
            bytes (bpPtr + p2Bv * 8#64)
              (bytesOf (t := i64) ((bpWs.drop p2Nat).take (p3Nat - p2Nat))) ⋆
            region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
            (array (t := i64) bpPtr (bpWs.take p2Nat) ⋆
              array (t := i64) (bpPtr + BitVec.ofNat 64 (8 * p3Nat)) (bpWs.drop p3Nat) ⋆ R)) m2 :=
            hm2
          rw [hp2M8s] at hm2'; framecalc using hm2')
    framecalc using h1
  refine wp_let_cmp_eq_imm_split (fun hrc2 => ?_) (fun _ => by
    simp only [wp]; exact hJf2 m2 (hJfall m2 hm2Join))
  simp only [wp]
  refine hQ 1#64 m2 (Or.inr rfl) hm2Join fun _ M ρ => ?_
  have hmul := (evalBvNode_ops hwf htyp M ρ (validWidth_pos hw) hndAt hsrAt hsrBv hsrW).2.2.2
    ⟨harEq, hopEq⟩
  have hk1 := hok1 hrc1 M ρ; have hk2 := hok2 hrc2 M ρ
  change evalBvNode _ _ _ _ e1Bv.toNat = _ at hk1
  change evalBvNode _ _ _ _ e2Bv.toNat = _ at hk2
  rw [hpairsEq, hmul.2, ← he1E, ← he2E, hk1, hk2]
  simp [evalSop]

/-! ## 3. `sc_bv_match_goal_lit_wp` -/

theorem sc_bv_match_goal_lit_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hSop : Γ.Has "sc_bv_check_sop" scBvCheckSopSpec) :
    ∀ xs m Q X, scBvMatchGoalLitSpec xs m Q X → Func.wp Γ sc_bv_match_goal_lit_body xs m Q X := by
  rintro ⟨statePtr, tidBv, isPremBv, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, probBytes, vmapBytes, bpBytes, bpWs, bp, R,
     rfl, hprob, hwf, htyp, hw, hbpW, hvmap, htidLt, hisLe, hbo, hws30, hparse, hsw32, hm, hQ⟩
  unfold Func.wp sc_bv_match_goal_lit_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hsoB := hpv.sort_bound; have hnoB := hpv.node_bound; have hnNodes32 := hpv.nNodes_lt
  have hbpLen : bpBytes.length = 8 * bpWs.length := by rw [← hbo]; exact bv_bytesOf_i64_length _
  have hbp60 : bpBytes.length < 2 ^ 60 := by omega
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hret0M : Q (0#64, ()) mem := hret0 mem hm
  obtain ⟨⟨_, hc0⟩, _, _, _, _, _⟩ := sundanceStateAt_fields (m := mem) (by framecalc using hm)
  have hpbMem : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
  dsimp only
  refine wp_load_cell64_0 hc0 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_let_lshr_imm (n := 8) rfl (by decide) ?_
  refine wp_let_and_imm ?_; dsimp only
  let sortOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (0#64).toNat)
  let nodeOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2#64).toNat)
  let widthBv := (nvAndW >>> (8 : Nat)) &&& 0xFF#64
  have hsoEq : sortOff.toNat = prob.hdr.layout.sortOff :=
    probSecOff_bv64_toNat hph 0#64 (by change prob.hdr.layout.sortOff < _; omega)
  have hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff :=
    probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
  have hwE : widthBv.toNat = (nvAndW.toNat / 256) % 256 := by
    change ((nvAndW >>> (8 : Nat)) &&& 0xFF#64).toNat = _
    rw [bv_and_ff_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  -- Join point after `if (is_prem_neg == 1)`: `(eqTid, wantOp)`
  refine wp_join_grp2_bv
    (P := fun eqTid wantOp m' =>
      m' = mem ∧ eqTid.toNat < prob.nodes.size ∧
      ((wantOp = 13#64 ∧
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          (if isPremBv = 0#64 then ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat)
           else evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat)) →
          ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat eqTid.toNat)) ∨
       (wantOp = 14#64 ∧ isPremBv = 1#64 ∧ eqTid = tidBv))) ?_ ?_
  · rintro eqTid wantOp m' ⟨hm'Eq, heqLt, hspec⟩
    subst m'
    have hrec : (nodeOff + eqTid * 16#64).toNat = prob.hdr.layout.nodeOff + 16 * eqTid.toNat := by
      rw [bv64_add_mul16_toNat_fast (by rw [hnoEq]; omega), hnoEq]
    have hr4 : (nodeOff + eqTid * 16#64 + 4#64).toNat =
        prob.hdr.layout.nodeOff + 16 * eqTid.toNat + 4 := by
      rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 4 < _; omega), hrec]; rfl
    have hr8 : (nodeOff + eqTid * 16#64 + 8#64).toNat =
        prob.hdr.layout.nodeOff + 16 * eqTid.toNat + 8 := by
      rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 8 < _; omega), hrec]; rfl
    obtain ⟨nd, hndAt, ha0W, ha1W, hopW, harW, _⟩ := hpv.node_get eqTid.toNat heqLt
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (nodeOff + eqTid * 16#64 + 8#64).toNat + 4 ≤ _; rw [hr8]; omega) ?_; dsimp only
    let w2Bv := rd32Bv64 probBytes (nodeOff + eqTid * 16#64 + 8#64).toNat
    have hopE : (w2Bv &&& 65535#64).toNat = nd.op.toNat :=
      rd32Bv64_u16_of_off (nodeOff + eqTid * 16#64 + 8#64) hr8 hopW
    have harE : (w2Bv >>> (16 : Nat)).toNat = nd.ar.toUInt16.toNat :=
      rd32Bv64_hi16_u16_of_off (nodeOff + eqTid * 16#64 + 8#64) hr8 harW
    refine wp_let_and_imm ?_; refine wp_let_cmp_ne_ret0 hret0M fun hopEqBv => ?_
    refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
    refine wp_let_cmp_ne_imm_ret0 hret0M fun harEqBv => ?_
    have harEq : nd.ar = .inline2 := bv_ar_from_u16.2.1 (by
      have h := congrArg BitVec.toNat harEqBv; change (w2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
    have hopEqNat : nd.op.toNat = wantOp.toNat := by
      rw [← hopE]; exact congrArg BitVec.toNat hopEqBv
    refine wp_rd32_at hRd32 hpbMem hplen60
      (by change (nodeOff + eqTid * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (nodeOff + eqTid * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_; dsimp only
    let lhsBv := rd32Bv64 probBytes (nodeOff + eqTid * 16#64).toNat
    let rhsBv := rd32Bv64 probBytes (nodeOff + eqTid * 16#64 + 4#64).toNat
    have hlhsE : lhsBv.toNat = nd.a0.toNat :=
      rd32Bv64_u32_of_off (nodeOff + eqTid * 16#64) hrec ha0W
    have hrhsE : rhsBv.toNat = nd.a1.toNat :=
      rd32Bv64_u32_of_off (nodeOff + eqTid * 16#64 + 4#64) hr4 ha1W
    have hchLt := (hwf.1.2 eqTid.toNat heqLt nd hndAt).2.2
    have hlhsLt : lhsBv.toNat < prob.nodes.size := by
      have h := hchLt nd.a0.toNat (by simp [dagNodeChildIds, harEq]); omega
    have hrhsLt : rhsBv.toNat < prob.nodes.size := by
      have h := hchLt nd.a1.toNat (by simp [dagNodeChildIds, harEq]); omega
    obtain ⟨c0, hc0At, hc0Sid⟩ := hpv.node_sortId lhsBv.toNat hlhsLt
    have hsidOff : (nodeOff + lhsBv * 16#64 + 12#64).toNat =
        prob.hdr.layout.nodeOff + 16 * lhsBv.toNat + 12 := by
      rw [bv64_add_mul16_add_toNat_fast (by rw [hnoEq]; change _ + _ + 12 < _; omega), hnoEq]; rfl
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (nodeOff + lhsBv * 16#64 + 12#64).toNat + 4 ≤ _; rw [hsidOff]; omega) ?_
    dsimp only
    let sidBv := rd32Bv64 probBytes (nodeOff + lhsBv * 16#64 + 12#64).toNat
    have hsidE : sidBv.toNat = c0.sortId.toNat := by
      dsimp only [sidBv]; rw [rd32Bv64_toNat, hsidOff, ← hc0Sid]
    have hsidLt : sidBv.toNat < prob.sorts.size := by
      rw [hsidE]; exact (hwf.1.2 lhsBv.toNat (by change _ < prob.nodes.size; omega) c0 hc0At).2.1
    obtain ⟨sr, hsrAt, hsrK, hsrA⟩ := hpv.sort_get sidBv.toNat hsidLt
    have hskOff : (sortOff + sidBv * 16#64 + 4#64).toNat =
        prob.hdr.layout.sortOff + 16 * sidBv.toNat + 4 := by
      rw [bv64_add_mul16_add_toNat_fast (by rw [hsoEq]; change _ + _ + 4 < _; omega), hsoEq]; rfl
    have hswOff : (sortOff + sidBv * 16#64 + 8#64).toNat =
        prob.hdr.layout.sortOff + 16 * sidBv.toNat + 8 := by
      rw [bv64_add_mul16_add_toNat_fast (by rw [hsoEq]; change _ + _ + 8 < _; omega), hsoEq]; rfl
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (sortOff + sidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hskOff]; omega) ?_; dsimp only
    refine wp_let_cmp_ne_imm_ret0 hret0M fun hkindBv => ?_
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (sortOff + sidBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hswOff]; omega) ?_; dsimp only
    refine wp_let_cmp_ne_ret0 hret0M fun hswBv => ?_
    have hsrBv : sr.kind = .bv := bv_sortKind_eq_bv (by
      have h := congrArg BitVec.toNat hkindBv
      change (rd32Bv64 probBytes (sortOff + sidBv * 16#64 + 4#64).toNat).toNat = 3 at h
      rw [rd32Bv64_toNat, hskOff, ← hsrK] at h; exact h)
    have hsrW : sr.a.toNat = (nvAndW.toNat / 256) % 256 := by
      have h := congrArg BitVec.toNat hswBv
      change (rd32Bv64 probBytes (sortOff + sidBv * 16#64 + 8#64).toNat).toNat = widthBv.toNat at h
      rw [rd32Bv64_toNat, hswOff, ← hsrA, hwE] at h; exact h
    have hsrAt' : prob.sorts[c0.sortId.toNat]? = some sr := by rw [← hsidE]; exact hsrAt
    have hc0At' : prob.nodes[nd.a0.toNat]? = some c0 := by rw [← hlhsE]; exact hc0At
    have hlhsOk : NodeHasBvWidth prob lhsBv.toNat ((nvAndW.toNat / 256) % 256) :=
      ⟨hlhsLt, c0, hc0At, sr, hsrAt', hsrBv, hsrW⟩
    have heqU32 : (UInt32.ofNat eqTid.toNat).toNat = eqTid.toNat := by
      change eqTid.toNat % 2 ^ 32 = eqTid.toNat; exact Nat.mod_eq_of_lt (by omega)
    have hc1Same : ∃ c1, prob.nodes[nd.a1.toNat]? = some c1 ∧ c1.sortId = c0.sortId := by
      rcases hspec with ⟨hw13, _⟩ | ⟨hw14, _, _⟩
      · have hop13 : nd.op = NodeOp.eq.toUInt16 := by
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change nd.op.toNat = _; rw [hopEqNat, hw13]; rfl
        obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 eqTid.toNat heqLt
        rw [hndAt, Option.some.injEq] at hn'; subst hn'; rw [harEq] at hbody
        obtain ⟨c0', c1, hc0', hc1, _, _, _, _, hcases⟩ := hbody
        rw [hc0At', Option.some.injEq] at hc0'; subst hc0'
        refine ⟨c1, hc1, ?_⟩
        rw [hop13, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.1.symm
      · have hop14 : nd.op = NodeOp.distinct.toUInt16 := by
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change nd.op.toNat = _; rw [hopEqNat, hw14]; rfl
        obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 eqTid.toNat heqLt
        rw [hndAt, Option.some.injEq] at hn'; subst hn'; rw [harEq] at hbody
        obtain ⟨c0', c1, hc0', hc1, _, _, _, _, hcases⟩ := hbody
        rw [hc0At', Option.some.injEq] at hc0'; subst hc0'
        refine ⟨c1, hc1, ?_⟩
        rw [hop14, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.1.symm
    obtain ⟨c1, hc1At, hcsid1⟩ := hc1Same
    have hrhsOk : NodeHasBvWidth prob rhsBv.toNat ((nvAndW.toNat / 256) % 256) :=
      ⟨hrhsLt, c1, by rw [hrhsE]; exact hc1At, sr, by rw [hcsid1]; exact hsrAt', hsrBv, hsrW⟩
    have hndNe : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        (if isPremBv = 0#64 then ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat)
         else evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat)) →
        evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) lhsBv.toNat ≠
          evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) rhsBv.toNat := by
      intro M ρ hcond
      have hbv := evalBoolNode_bv_eq_distinct hwf htyp M ρ (validWidth_pos hw)
        (tid := UInt32.ofNat eqTid.toNat) (by rw [heqU32]; exact hndAt) harEq
        hc0At' hsrAt' hsrBv hsrW
      rw [hlhsE, hrhsE]
      rcases hspec with ⟨hw13, hneg⟩ | ⟨hw14, his1, heqTid⟩
      · have hop13 : nd.op = NodeOp.eq.toUInt16 := by
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change nd.op.toNat = _; rw [hopEqNat, hw13]; rfl
        exact mt (hbv.1 hop13).2.mpr (hneg M ρ hcond)
      · have hop14 : nd.op = NodeOp.distinct.toUInt16 := by
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change nd.op.toNat = _; rw [hopEqNat, hw14]; rfl
        have hpos : evalBoolNode (probToDag prob) M ρ (UInt32.ofNat eqTid.toNat) := by
          rw [heqTid]; simpa [his1, show (1#64 = 0#64) ↔ False by decide] using hcond
        exact (hbv.2 hop14).2.mp hpos
    -- Read `n_lhs`, `n_rhs`, scan `n_lhs` pairs to find `rhs_start`
    obtain ⟨hws6, _, _, _, _, _, _, pos1Nat, pos2Nat, hlhsP, hrhsP, _⟩ :=
      bv_parseProbWords_elim hparse
    have hbpM : (bytes bpPtr bpBytes ⋆ (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R))
        mem := by framecalc using hm
    refine wp_rd64_imm hRd64 hbpM hbp60 (by change 24 + 8 ≤ _; omega) ?_; dsimp only
    refine wp_rd64_imm hRd64 hbpM hbp60 (by change 32 + 8 ≤ _; omega) ?_; dsimp only
    let nlhsBv := rd64Bv64 bpBytes (24 : BitVec 64).toNat
    let nrhsBv := rd64Bv64 bpBytes (32 : BitVec 64).toNat
    have hnlhsE : nlhsBv = bpWs.getD 3 0#64 := by
      dsimp only [nlhsBv]; rw [show (24 : BitVec 64).toNat = 8 * 3 by decide]
      exact bv_rd64Bv64_of_bytesOf (k := 3) hbo (by omega)
    have hnrhsE : nrhsBv = bpWs.getD 4 0#64 := by
      dsimp only [nrhsBv]; rw [show (32 : BitVec 64).toNat = 8 * 4 by decide]
      exact bv_rd64Bv64_of_bytesOf (k := 4) hbo (by omega)
    have hnlhs30 : nlhsBv.toNat < 2 ^ 30 := by
      rw [← hnlhsE] at hlhsP
      have hlen : ∀ k pos pairs e, pos ≤ bpWs.length →
          parsePairsAt bpWs k pos = some (pairs, e) → pos + 2 * k ≤ e ∧ e ≤ bpWs.length := by
        intro k; induction k with
        | zero =>
          intro pos pairs e hposLe h; obtain ⟨_, rfl⟩ := bv_parsePairsAt_zero_elim h
          exact ⟨by omega, hposLe⟩
        | succ k ih =>
          intro pos pairs e _ h
          obtain ⟨_, _, q1, q2, _, ha, hb, hr, _⟩ := bv_parsePairsAt_succ_elim h
          have ha' := parsePolyAt_of_slice ha; have hb' := parsePolyAt_of_slice hb
          have hr' := ih q2 _ e hb'.2.2.1 hr; omega
      have := hlen nlhsBv.toNat 6 bp.lhsProds pos1Nat (by omega) hlhsP; omega
    have hnrhs30 : nrhsBv.toNat < 2 ^ 30 := by
      rw [← hnrhsE] at hrhsP
      have hlen : ∀ k pos pairs e, parsePairsAt bpWs k pos = some (pairs, e) →
          pos + 2 * k ≤ e ∧ (0 < k → e ≤ bpWs.length) := by
        intro k; induction k with
        | zero =>
          intro pos pairs e h; obtain ⟨_, rfl⟩ := bv_parsePairsAt_zero_elim h
          exact ⟨by omega, by omega⟩
        | succ k ih =>
          intro pos pairs e h
          obtain ⟨_, _, q1, q2, _, ha, hb, hr, _⟩ := bv_parsePairsAt_succ_elim h
          have ha' := parsePolyAt_of_slice ha; have hb' := parsePolyAt_of_slice hb
          cases k with
          | zero =>
            obtain ⟨_, rfl⟩ := bv_parsePairsAt_zero_elim hr
            exact ⟨by omega, fun _ => by omega⟩
          | succ k' =>
            have hr' := ih q2 _ e hr; exact ⟨by omega, fun _ => hr'.2 (by omega)⟩
      cases Nat.eq_zero_or_pos nrhsBv.toNat with
      | inl hz => omega
      | inr hp => have := hlen nrhsBv.toNat pos1Nat bp.rhsProds pos2Nat hrhsP; omega
    -- Loop `while (j < n_lhs)` scanning to `rhs_start`
    refine wp_loop_inv (ts := [i64, i64])
      (fun (posBv, jBv, ()) ml =>
        ml = mem ∧ jBv.toNat ≤ nlhsBv.toNat ∧
        ∃ rest, parsePairsAt bpWs (nlhsBv.toNat - jBv.toNat) posBv.toNat = some (rest, pos1Nat))
      (fun (_, jBv, ()) _ => nlhsBv.toNat - jBv.toNat)
      (by rintro Jl hJl; simp only [wp]
          exact hJl (6#64, 0#64, ()) mem ⟨rfl, Nat.zero_le _, bp.lhsProds, by
            change parsePairsAt bpWs (nlhsBv.toNat - 0) 6 = _
            rw [Nat.sub_zero, hnlhsE]; exact hlhsP⟩) ?_
    rintro Jl ⟨posBv, jBv, ⟨⟩⟩ ml ⟨hmlEq, hjLe, rest, hremP⟩ ihL
    subst ml
    try dsimp only [Blocks.get]
    refine wp_let_cmp_ult_split (fun hjLt => ?_) (fun hjGe => ?_)
    · dsimp only at hjLt; change jBv.toNat < nlhsBv.toNat at hjLt
      rw [show nlhsBv.toNat - jBv.toNat = (nlhsBv.toNat - jBv.toNat - 1) + 1 by omega] at hremP
      obtain ⟨_, _, p2Nat, p3Nat, rest', haP, hbP, hrP, _⟩ := bv_parsePairsAt_succ_elim hremP
      obtain ⟨hp1Lt, _, _, hp2Def⟩ := bv_parsePolyAt_pos_elim haP
      obtain ⟨hp2Lt, _, _, hp3Def⟩ := bv_parsePolyAt_pos_elim hbP
      refine wp_bv_mul8 ?_; dsimp only
      have hm8_1 : (posBv * 8#64).toNat = 8 * posBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      refine wp_rd64_at hRd64 hbpM hbp60
        (by change (posBv * 8#64).toNat + 8 ≤ _; rw [hm8_1]; omega) ?_; dsimp only
      let n1Bv := rd64Bv64 bpBytes (posBv * 8#64).toNat
      have hn1Eq : n1Bv = bpWs.getD posBv.toNat 0#64 := by
        dsimp only [n1Bv]; rw [hm8_1]; exact bv_rd64Bv64_of_bytesOf hbo hp1Lt
      refine wp_bv_next_poly_pos ?_; dsimp only
      let p2Bv := posBv + 1#64 + 3#64 * n1Bv
      have hp2Eq : p2Bv.toNat = p2Nat := by
        dsimp only [p2Bv]
        rw [bv_pos_step_eq (by rw [congrArg BitVec.toNat hn1Eq]; omega),
          congrArg BitVec.toNat hn1Eq]; omega
      refine wp_bv_mul8 ?_; dsimp only
      have hm8_2 : (p2Bv * 8#64).toNat = 8 * p2Nat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hp2Eq]; omega
      refine wp_rd64_at hRd64 hbpM hbp60
        (by change (p2Bv * 8#64).toNat + 8 ≤ _; rw [hm8_2]; omega) ?_; dsimp only
      let n2Bv := rd64Bv64 bpBytes (p2Bv * 8#64).toNat
      have hn2Eq : n2Bv = bpWs.getD p2Nat 0#64 := by
        dsimp only [n2Bv]; rw [hm8_2]; exact bv_rd64Bv64_of_bytesOf hbo hp2Lt
      refine wp_bv_next_poly_pos ?_; dsimp only
      refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
      let p3Bv := p2Bv + 1#64 + 3#64 * n2Bv
      have hp3Eq : p3Bv.toNat = p3Nat := by
        dsimp only [p3Bv]
        rw [bv_pos_step_eq (by rw [hp2Eq, congrArg BitVec.toNat hn2Eq]; omega),
          hp2Eq, congrArg BitVec.toNat hn2Eq]; omega
      have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := bv64_toNat_add_one (by omega)
      exact ihL (p3Bv, jBv + 1#64, ()) mem (by dsimp only; rw [hj1]; omega)
        ⟨rfl, by omega, rest', by
          rw [hj1, hp3Eq, show nlhsBv.toNat - (jBv.toNat + 1) =
            nlhsBv.toNat - jBv.toNat - 1 by omega]; exact hrP⟩
    · -- Loop exit: `posBv.toNat = pos1Nat`
      dsimp only at hjGe; change nlhsBv.toNat ≤ jBv.toNat at hjGe
      rw [show nlhsBv.toNat - jBv.toNat = 0 by omega] at hremP
      obtain ⟨_, hpos1Eq⟩ := bv_parsePairsAt_zero_elim hremP
      have hpos130 : posBv.toNat < 2 ^ 30 := by
        have hb := bv_parsePairsAt_bounds hlhsP
        cases Nat.eq_zero_or_pos nlhsBv.toNat with
        | inl hz =>
          rw [← hnlhsE, hz] at hlhsP; obtain ⟨_, hp6⟩ := bv_parsePairsAt_zero_elim hlhsP; omega
        | inr hp => have := hb.2 (by rw [← hnlhsE]; exact hp); omega
      have hpkL := bv_pack32_parts (lo := 6#64) (hi := nlhsBv) (by decide) (by omega)
      have hpkR := bv_pack32_parts (lo := posBv) (hi := nrhsBv) (by omega) (by omega)
      have hpaL : parsePairsAt bpWs ((6#64 ||| nlhsBv <<< (32 : Nat)).toNat / 2 ^ 32)
          ((6#64 ||| nlhsBv <<< (32 : Nat)).toNat % 2 ^ 32) = some (bp.lhsProds, pos1Nat) := by
        rw [hpkL.1, hpkL.2, hnlhsE]; exact hlhsP
      have hpaR : parsePairsAt bpWs ((posBv ||| nrhsBv <<< (32 : Nat)).toNat / 2 ^ 32)
          ((posBv ||| nrhsBv <<< (32 : Nat)).toNat % 2 ^ 32) = some (bp.rhsProds, pos2Nat) := by
        rw [hpkR.1, hpkR.2, ← hpos1Eq, hnrhsE]; exact hrhsP
      -- Join point for second orientation `(rhs -> lhsProds, lhs -> rhsProds)`
      refine wp_join_grp0_bv
        (P := fun m2 => (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m2)
        (fun m2 hm2 => by
          refine wp_bv_pack_or_shl32 ?_; dsimp only
          refine wp_bv_check_sop_at hSop hprob hwf htyp hw hvmap hrhsOk hbo hws30 hpaL hsw32 hm2
            fun rc3 m3 _ hm3 hok3 => ?_
          refine wp_let_cmp_eq_imm_split (fun hrc3 => ?_) (fun _ => by
            simp only [wp]; exact hret0 m3 hm3)
          refine wp_bv_pack_or_shl32 ?_; dsimp only
          refine wp_bv_check_sop_at hSop hprob hwf htyp hw hvmap hlhsOk hbo hws30 hpaR hsw32 hm3
            fun rc4 m4 _ hm4 hok4 => ?_
          refine wp_let_cmp_eq_imm_split (fun hrc4 => ?_) (fun _ => by
            simp only [wp]; exact hret0 m4 hm4)
          simp only [wp]
          refine hQ 1#64 m4 (Or.inr rfl) hm4 fun _ M ρ hcond => ?_
          have hne := hndNe M ρ hcond
          have h3 := hok3 hrc3 M ρ; have h4 := hok4 hrc4 M ρ
          rw [hbpW, ← h3, ← h4]; exact Ne.symm hne) ?_
      rintro J2 hJ2
      refine wp_bv_pack_or_shl32 ?_; dsimp only
      refine wp_bv_check_sop_at hSop hprob hwf htyp hw hvmap hlhsOk hbo hws30 hpaL hsw32 hm
        fun rc1 m1 _ hm1 hok1 => ?_
      refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => by
        simp only [wp]; exact hJ2 m1 hm1)
      refine wp_bv_pack_or_shl32 ?_; dsimp only
      refine wp_bv_check_sop_at hSop hprob hwf htyp hw hvmap hrhsOk hbo hws30 hpaR hsw32 hm1
        fun rc2 m2 _ hm2 hok2 => ?_
      refine wp_let_cmp_eq_imm_split (fun hrc2 => ?_) (fun _ => by
        simp only [wp]; exact hJ2 m2 hm2)
      simp only [wp]
      refine hQ 1#64 m2 (Or.inr rfl) hm2 fun _ M ρ hcond => ?_
      have hne := hndNe M ρ hcond
      have h1 := hok1 hrc1 M ρ; have h2 := hok2 hrc2 M ρ
      rw [hbpW, ← h1, ← h2]; exact hne
  · rintro J hJ
    refine wp_let_cmp_eq_imm_split (fun his1 => ?_) (fun hisNe1 => ?_)
    · refine wp_unwrap_not_at_bv3 hUnwrap hpbMem hprob hwf hnoEq htidLt fun inner hinner => ?_
      refine wp_join_grp2_fwd_bv fun J2 hJ2 => ?_
      refine wp_let_cmp_ne_imm_split (fun hne => ?_) (fun _ => ?_)
      · simp only [wp]
        obtain ⟨nd, hndAt, hop, har, hinEq, ha0Lt⟩ := hinner (fun h => hne (by exact h))
        refine hJ2 inner 13#64 mem (hJ inner 13#64 mem
          ⟨rfl, by rw [hinEq]; exact ha0Lt, Or.inl ⟨rfl, fun M ρ hcond => ?_⟩⟩)
        have hpos : evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat) := by
          simpa [his1, show (1#64 = 0#64) ↔ False by decide] using hcond
        have htidU32 : (UInt32.ofNat tidBv.toNat).toNat = tidBv.toNat := by
          change tidBv.toNat % 2 ^ 32 = tidBv.toNat
          exact Nat.mod_eq_of_lt (by omega)
        have hni := evalBoolNode_not_iff hwf htyp M ρ (tid := UInt32.ofNat tidBv.toNat)
          (by rw [htidU32]; exact hndAt) hop har
        rw [hni] at hpos
        have hEqId : UInt32.ofNat inner.toNat = nd.a0 := by rw [hinEq]; exact UInt32.ofNat_toNat
        rw [hEqId]; exact hpos
      · simp only [wp]
        exact hJ2 tidBv 14#64 mem (hJ tidBv 14#64 mem ⟨rfl, htidLt, Or.inr ⟨rfl, his1, rfl⟩⟩)
    · simp only [wp]
      have his0 : isPremBv = 0#64 := BitVec.eq_of_toNat_eq (by
        have hne1 : isPremBv.toNat ≠ 1 := fun h => hisNe1 (BitVec.eq_of_toNat_eq h)
        change isPremBv.toNat = 0; omega)
      exact hJ tidBv 13#64 mem ⟨rfl, htidLt, Or.inl ⟨rfl, fun M ρ hcond => by
        simpa [his0] using hcond⟩⟩

/-! ## 4. `sc_bv_justify_goal_wp` -/

private theorem wp_bv_load_fact_u32_g {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {factPtr pidBv : BitVec 64} {factTerms : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hpid : pidBv.toNat < factTerms.length) (hft32 : factTerms.length < 2 ^ 30)
    (hm : (array (t := i32) factPtr factTerms ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.zeroExtend 64 (factTerms.getD pidBv.toNat 0xFFFFFFFF#32), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var pidBv, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var factPtr, Arg.var o.fst, ())) fun p =>
      .load i32 (Arg.var p.fst) fun raw =>
      .let_ (Op.mk (.zext 32 64) (Arg.var raw, ())) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have heq : (pidBv * 4#64).toNat / 4 = pidBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have hcongr : ∀ a b (ha : a < factTerms.length) (hb : b < factTerms.length),
          a = b → factTerms[a]'ha = factTerms[b]'hb := by rintro a _ _ _ rfl; rfl
      have hget : factTerms[(pidBv * 4#64).toNat / 4]'(by omega) =
          factTerms.getD pidBv.toNat 0xFFFFFFFF#32 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hcongr _ _ _ _ heq
      simpa only [hget] using hk

private theorem wp_bv_prem_off_g {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {soff pBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (soff + (4#64 + pBv) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var pBv, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var soff, Arg.var o.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bv_pool_off_g {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {poolOff poBv kBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (poolOff + (poBv + kBv) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var poBv, Arg.var kBv, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bv_justify_goal_pooled_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes certPref vmapBytes bpBytes : List UInt8}
    {factTerms : List (BitVec 32)} {bpWs : List (BitVec 64)}
    {stepIdx : Nat} {step : DecodedStep} {bp : BvPolyProb} {nd : NodeRec}
    {vmapPtr nvAndW bpPtr poolOff curBv poBv lenBv : BitVec 64} {R : Mem 64 → Prop}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hGoal : Γ.Has "sc_bv_match_goal_lit" scBvMatchGoalLitSpec)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hw : ValidWidth ((nvAndW.toNat / 256) % 256))
    (hbpW : bp.width = (nvAndW.toNat / 256) % 256)
    (hvmap : BvVmapValid prob vmapBytes (nvAndW.toNat % 256) ((nvAndW.toNat / 256) % 256))
    (hbo : bytesOf (t := i64) bpWs = bpBytes) (hws30 : bpWs.length < 2 ^ 30)
    (hparse : parseProbWords bpWs = some bp) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hcurLt : curBv.toNat < prob.nodes.size)
    (hndAt : prob.nodes[curBv.toNat]? = some nd)
    (hopEq : nd.op = NodeOp.or.toUInt16) (harEq : nd.ar = .pooled)
    (hpoE : poBv.toNat = nd.a0.toNat) (hlenE : lenBv.toNat = nd.a1.toNat)
    (hpFit : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size)
    (hm1' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m1)
    (hcurNeg : ∀ (M : Model (probToSig prob)),
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat curBv.toNat))
    (hQ : ∀ rc m', rc = 0#64 ∨ rc = 1#64 →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
      (rc = 1#64 →
        let vmap := bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width vmap) bp.lhsProds ≠
            evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width vmap) bp.rhsProds) →
      Q (rc, ()) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var p.fst, Arg.var lenBv, ())) fun p1 =>
      .jnz (Arg.var p1.fst)
        (.let_ (Op.mk (.add i64) (Arg.var poBv, Arg.var p.fst, ())) fun p2 =>
        .let_ (Op.mk (.mul i64) (Arg.var p2.fst, Arg.imm 4, ())) fun p3 =>
        .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p3.fst, ())) fun p4 =>
        .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
          (Arg.var st.probPtr, Arg.var p4.fst, ()) fun p5 =>
        .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_match_goal_lit"
          (Arg.var st.workPtr, Arg.var p5.fst, Arg.imm 0, Arg.var vmapPtr,
            Arg.var nvAndW, Arg.var bpPtr, ()) fun p6 =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p6.fst, Arg.imm 1, ())) fun p7 =>
        .jnz (Arg.var p7.fst) (.ret (Arg.imm 1, ()))
          (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p8 =>
          .jump Js.fst (Arg.var p8.fst, ())))
        (.ret (Arg.imm 0, ()))) .nil)
      (fun Js => .jump Js.fst (Arg.imm 0, ()))) m1 := by
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hpoB := hpv.pool_bound; have hnNodes32 := hpv.nNodes_lt
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  refine wp_loop_inv (ts := [i64])
    (fun (kBv, ()) mlK => kBv.toNat ≤ lenBv.toNat ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) mlK)
    (fun (kBv, ()) _ => lenBv.toNat - kBv.toNat)
    (by rintro Jk hJk; simp only [wp]; exact hJk (0#64, ()) m1 ⟨Nat.zero_le _, hm1'⟩) ?_
  rintro Jk ⟨kBv, ⟨⟩⟩ mlK ⟨hkLe, hmK⟩ ihK
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hkLt => ?_) (fun _ => by
    simp only [wp]; exact hret0 mlK hmK)
  dsimp only at hkLt; change kBv.toNat < lenBv.toNat at hkLt
  have hpOff : (poolOff + (poBv + kBv) * 4#64).toNat =
      prob.hdr.layout.poolOff + 4 * (poBv.toNat + kBv.toNat) := by
    rw [bv64_add_add_mul4_toNat_fast (by rw [hpoEq]; omega), hpoEq]
  have hpbK : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mlK := by
    framecalc using hmK
  refine wp_bv_pool_off_g ?_; dsimp only
  refine wp_rd32_at hRd32 hpbK hplen60
    (by change (poolOff + (poBv + kBv) * 4#64).toNat + 4 ≤ _; rw [hpOff]; omega) ?_
  dsimp only
  let lkBv := rd32Bv64 probBytes (poolOff + (poBv + kBv) * 4#64).toNat
  let dk := rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (poBv.toNat + kBv.toNat))
  have hdkAt : prob.pool[poBv.toNat + kBv.toNat]? = some dk :=
    hpv.pool_get (poBv.toNat + kBv.toNat) (by omega)
  have hlkE : lkBv.toNat = dk.toNat := by
    dsimp only [lkBv, dk]; rw [rd32Bv64_toNat, hpOff]
  have hlkLt : lkBv.toNat < prob.nodes.size := by
    have hch := (hwf.1.2 curBv.toNat hcurLt nd hndAt).2.2 dk.toNat (by
      unfold dagNodeChildIds; rw [harEq]
      refine List.mem_map.mpr ⟨dk, ?_, rfl⟩
      rw [Array.mem_toList_iff, Array.mem_iff_getElem]
      refine ⟨kBv.toNat, by simp [probToDag]; omega, ?_⟩
      rw [Array.getElem_extract]
      have hget := hdkAt
      rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hget
      simpa [probToDag, hpoE] using hget)
    omega
  have hmLitK : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (bytes st.certPtr certPref ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R)) mlK := by
    framecalc using hmK
  refine wp_bv_match_goal_lit_at hGoal hprob hwf htyp hw hbpW hvmap hlkLt (by decide)
    hbo hws30 hparse hsw32 hmLitK fun rcK mK _ hmK' hokK => ?_
  have hmK'' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) mK := by
    framecalc using hmK'
  refine wp_let_cmp_eq_imm_split (fun hrcK => ?_) (fun _ => ?_)
  · refine hQ 1#64 mK (Or.inr rfl) hmK'' fun _ M _ _ hnc => hokK hrcK M (defaultVarEnv M) ?_
    simp only [show (0 = 0#64) ↔ True by decide, ↓reduceIte]
    change ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat lkBv.toNat)
    rw [hlkE, UInt32.ofNat_toNat]
    intro hdkH
    have hncC := hcurNeg M hnc
    have hcurU32 : (UInt32.ofNat curBv.toNat).toNat = curBv.toNat := by
      change curBv.toNat % 2 ^ 32 = curBv.toNat; exact Nat.mod_eq_of_lt (by omega)
    have hpool := (evalBoolNode_or_pooled_iff hwf htyp M (defaultVarEnv M)
      (tid := UInt32.ofNat curBv.toNat) (by rw [hcurU32]; exact hndAt) hopEq harEq).mpr
      ⟨kBv.toNat, by omega, dk, by rw [← hpoE]; exact hdkAt, hdkH⟩
    exact hncC hpool
  · refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    have hk1 : (kBv + 1#64).toNat = kBv.toNat + 1 := bv64_toNat_add_one (by omega)
    exact ihK (kBv + 1#64, ()) mK (by dsimp only; rw [hk1]; omega) ⟨by omega, hmK''⟩

theorem sc_bv_justify_goal_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hGoal : Γ.Has "sc_bv_match_goal_lit" scBvMatchGoalLitSpec) :
    ∀ xs m Q X, scBvJustifyGoalSpec xs m Q X → Func.wp Γ sc_bv_justify_goal_body xs m Q X := by
  rintro ⟨statePtr, soff, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, vmapBytes, bpBytes, factTerms, bpWs,
     stepIdx, step, bp, R, rfl, hprob, hwf, htyp, hcert, hcdag, hnpn, hcur, hstepAt, hconclLt,
     hftLen, hsoffEq, hw, hbpW, hvmap, hbo, hws30, hparse, hsw32, hm, hQ⟩
  unfold Func.wp sc_bv_justify_goal_body
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnoB := hpv.node_bound; have hpoB := hpv.pool_bound; have hnNodes32 := hpv.nNodes_lt
  have hclen60 := hcv.len_lt; have hstepB := hcv.step_bound; have hauxB := hcv.aux_bound
  have hstepLeAux := hcv.step_le_aux; have hsteps30 := hcv.steps_size_lt
  have hstepLt : stepIdx < cert.steps.size := by
    cases Nat.lt_or_ge stepIdx cert.steps.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hstepAt; cases hstepAt
  obtain ⟨step', hstep', hswBound, _, _, hconclW, hnpW, _, hpremSz, _, hpremW, _, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  rw [hstepAt, Option.some.injEq] at hstep'; subst hstep'
  let certPref := certBytes.take cert.hdr.layout.auxOff
  have hcpLen : certPref.length = cert.hdr.layout.auxOff := by
    simp only [certPref, List.length_take]; omega
  have hcp60 : certPref.length < 2 ^ 60 := by omega
  have hrdPref : ∀ off, off + 4 ≤ cert.hdr.layout.auxOff →
      rd32Bs certPref off = rd32Bs certBytes off := fun off hoff => by
    unfold rd32Bs certPref
    have h1 : ∀ r < 4, (certBytes.take cert.hdr.layout.auxOff).getD (off + r) 0 =
        certBytes.getD (off + r) 0 := fun r hr => by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by omega : off + r < cert.hdr.layout.auxOff)]
    have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
    rw [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  obtain ⟨⟨_, hc0⟩, ⟨_, hc16⟩, ⟨_, hc32⟩, _, _, _⟩ :=
    sundanceStateAt_fields (m := mem) (by framecalc using hm)
  have hc80 : ∃ Rf, (cell64 (st.workPtr + 80#64) st.factOff ⋆ Rf) mem := by
    have h1 : (SundanceStateAt st.workPtr st ⋆ (bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
    unfold SundanceStateAt SundanceStateView.toWords64 at h1
    rw [array_cons, array_cons, array_cons, array_cons, array_cons, array_cons, array_cons,
      array_cons, array_cons, array_cons, array_cons] at h1
    exact ⟨_, by rw [show st.workPtr + 80#64 = st.workPtr + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 +
      8#64 + 8#64 + 8#64 + 8#64 + 8#64 by bv_omega]; framecalc using h1⟩
  obtain ⟨_, hc80M⟩ := hc80
  have hpbMem : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
  have hcpMem : (bytes st.certPtr certPref ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
  dsimp only
  refine wp_load_cell64_0 hc0 ?_; refine wp_load_cell64_off hc16 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  let nodeOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2#64).toNat)
  let poolOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (3#64).toNat)
  have hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff :=
    probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
  have hpoEq : poolOff.toNat = prob.hdr.layout.poolOff :=
    probSecOff_bv64_toNat hph 3#64 (by change prob.hdr.layout.poolOff < _; omega)
  have hso4 : (soff + 4#64).toNat = soff.toNat + 4 := by
    rw [bv64_add_toNat_eq (by change soff.toNat + 4 < _; omega)]; rfl
  have hso8 : (soff + 8#64).toNat = soff.toNat + 8 := by
    rw [bv64_add_toNat_eq (by change soff.toNat + 8 < _; omega)]; rfl
  refine wp_let_add_imm_rd32 hRd32 hcpMem hcp60
    (by change (soff + 4#64).toNat + 4 ≤ _; rw [hso4, hcpLen]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hcpMem hcp60
    (by change (soff + 8#64).toNat + 4 ≤ _; rw [hso8, hcpLen]; omega) ?_; dsimp only
  let conclBv := rd32Bv64 certPref (soff + 4#64).toNat
  let npBv := rd32Bv64 certPref (soff + 8#64).toNat
  have hconclE : conclBv.toNat = step.hdr.concl.toNat := by
    dsimp only [conclBv]
    rw [rd32Bv64_toNat, hrdPref _ (by rw [hso4]; omega), hso4, hsoffEq,
      show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 =
        cert.hdr.layout.stepOff + (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 1) * 4 by
        omega, hconclW]
  have hnpE : npBv.toNat = step.hdr.nPrem.toNat := by
    dsimp only [npBv]
    rw [rd32Bv64_toNat, hrdPref _ (by rw [hso8]; omega), hso8, hsoffEq,
      show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 8 =
        cert.hdr.layout.stepOff + (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 2) * 4 by
        omega, hnpW]
  refine wp_load_cell64_off hc32 ?_; refine wp_load_cell64_off hc80M ?_
  refine wp_let_add_var ?_; dsimp only
  -- Loop 1: premise scan `while (p < np)`
  refine wp_loop_inv (ts := [i64])
    (fun (pBv, ()) ml => pBv.toNat ≤ npBv.toNat ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) ml)
    (fun (pBv, ()) _ => npBv.toNat - pBv.toNat)
    (by rintro Jp hJp; simp only [wp]; exact hJp (0#64, ()) mem ⟨Nat.zero_le _, hm⟩) ?_
  rintro Jp ⟨pBv, ⟨⟩⟩ ml ⟨hpLe, hmL⟩ ihP
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hpLt => ?_) (fun _ => ?_)
  · dsimp only at hpLt; change pBv.toNat < npBv.toNat at hpLt
    have hpo : (soff + (4#64 + pBv) * 4#64).toNat = soff.toNat + 4 * (4 + pBv.toNat) := by
      have h4p : (4#64 + pBv).toNat = 4 + pBv.toNat := by
        rw [bv64_add_toNat_eq (by change 4 + pBv.toNat < _; omega)]; rfl
      have hm4 : ((4#64 + pBv) * 4#64).toNat = 4 * (4 + pBv.toNat) := by
        rw [bv64_mul_toNat_eq (by rw [h4p]; change _ * 4 < _; omega), h4p]; change _ * 4 = _; omega
      rw [bv64_add_toNat_eq (by rw [hm4]; omega), hm4]
    have hcpL : (bytes st.certPtr certPref ⋆ (SundanceStateAt st.workPtr st ⋆
        bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) ml := by framecalc using hmL
    refine wp_bv_prem_off_g ?_; dsimp only
    refine wp_rd32_at hRd32 hcpL hcp60
      (by change (soff + (4#64 + pBv) * 4#64).toNat + 4 ≤ _; rw [hpo, hcpLen]; omega) ?_; dsimp only
    let pidBv := rd32Bv64 certPref (soff + (4#64 + pBv) * 4#64).toNat
    have hpidAt : step.prems[pBv.toNat]? = some (UInt32.ofNat pidBv.toNat) := by
      have hpw := hpremW pBv.toNat (by omega)
      have hpidE : pidBv.toNat = (rd32Bs certBytes (cert.hdr.layout.stepOff +
          (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + pBv.toNat) * 4)).toNat := by
        dsimp only [pidBv]; rw [rd32Bv64_toNat, hrdPref _ (by rw [hpo]; omega), hpo, hsoffEq]
        congr 2; omega
      rw [hpw]; congr 1; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change _ = pidBv.toNat % 2 ^ 32
      rw [Nat.mod_eq_of_lt (by rw [hpidE]; exact UInt32.toNat_lt_size _), hpidE]; rfl
    have hpidLt : pidBv.toNat < stepIdx := by
      have hmem : UInt32.ofNat pidBv.toNat ∈ step.prems.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_getElem? hpidAt)
      have hwfP := (hcdag.2.2.1 stepIdx hstepLt step hstepAt).2.2 (UInt32.ofNat pidBv.toNat) hmem
      have h32 : (UInt32.ofNat pidBv.toNat).toNat = pidBv.toNat := by
        change pidBv.toNat % 2 ^ 32 = pidBv.toNat
        exact Nat.mod_eq_of_lt (by
          dsimp only [pidBv]; rw [rd32Bv64_toNat]; exact UInt32.toNat_lt_size _)
      omega
    have hft32 : factTerms.length < 2 ^ 30 := by omega
    have hftL : (array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
          bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) ml := by framecalc using hmL
    refine wp_bv_load_fact_u32_g (by change pidBv.toNat < factTerms.length; omega) hft32 hftL ?_
    dsimp only
    let raw32 := factTerms.getD pidBv.toNat 0xFFFFFFFF#32
    let ftidBv := BitVec.zeroExtend 64 raw32
    have hftidNat : ftidBv.toNat = raw32.toNat := by
      dsimp only [ftidBv]
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (lt_trans raw32.isLt (by decide))]
    refine wp_join_grp0_bv
      (P := fun m' =>
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
          bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m')
      (fun m' hm' => by
        refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
        have hp1 : (pBv + 1#64).toNat = pBv.toNat + 1 := bv64_toNat_add_one (by omega)
        exact ihP (pBv + 1#64, ()) m' (by dsimp only; rw [hp1]; omega) ⟨by omega, hm'⟩) ?_
    rintro Jnext hJnext
    refine wp_let_cmp_ne_imm_split (fun hneNone => ?_) (fun _ => by
      simp only [wp]; exact hJnext ml hmL)
    obtain ⟨_, _, _, ⟨_, hc48L⟩, _, _⟩ := sundanceStateAt_fields (m := ml) (by framecalc using hmL)
    refine wp_load_cell64_off hc48L ?_
    refine wp_let_cmp_ult_split (fun hftLt => ?_) (fun _ => by simp only [wp]; exact hJnext ml hmL)
    have hftLtN : ftidBv.toNat < prob.nodes.size := by rw [← hnpn]; exact hftLt
    have hmLit : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
        (bytes st.certPtr certPref ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R)) ml := by framecalc using hmL
    refine wp_bv_match_goal_lit_at hGoal hprob hwf htyp hw hbpW hvmap hftLtN (by decide)
      hbo hws30 hparse hsw32 hmLit fun rcL m1 _ hm1 hokL => ?_
    have hm1' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m1 := by framecalc using hm1
    refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => by
      simp only [wp]; exact hJnext m1 hm1')
    simp only [wp]
    refine hQ 1#64 m1 (Or.inr rfl) hm1' fun _ M _ hFacts _ => ?_
    have hrawNe : raw32 ≠ 0xFFFFFFFF#32 := fun h => hneNone (by
      have h' : factTerms.getD pidBv.toNat 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := h
      rw [h']; decide)
    have hfactH := hFacts pidBv.toNat hpidLt hrawNe (by rw [← hftidNat]; exact hftLtN)
    have hEqId : UInt32.ofNat ftidBv.toNat = UInt32.ofBitVec raw32 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ftidBv.toNat % 2 ^ 32 = raw32.toNat
      rw [hftidNat, Nat.mod_eq_of_lt raw32.isLt]
    refine hokL hrc1 M (defaultVarEnv M) ?_
    simp only [show (1 = 0#64) ↔ False by decide, ↓reduceIte]
    change evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat ftidBv.toNat)
    rw [hEqId]; exact hfactH
  · -- Loop 2: `concl` `or`-chain `while (budget > 0)`
    refine wp_loop_inv (ts := [i64, i64])
      (fun (curBv, budBv, ()) mlC =>
        curBv.toNat < prob.nodes.size ∧
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
          bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) mlC ∧
        ∀ (M : Model (probToSig prob)),
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat curBv.toNat))
      (fun (_, budBv, ()) _ => budBv.toNat)
      (by rintro Jc hJc; simp only [wp]
          refine hJc (conclBv, 1024#64, ()) ml
            ⟨by rw [hconclE]; exact hconclLt, hmL, fun M hnc => ?_⟩
          have hEq : UInt32.ofNat conclBv.toNat = step.hdr.concl := by
            rw [hconclE]; exact UInt32.ofNat_toNat
          rw [hEq]; exact hnc) ?_
    rintro Jc ⟨curBv, budBv, ⟨⟩⟩ mlC ⟨hcurLt, hmC, hcurNeg⟩ ihC
    try dsimp only [Blocks.get]
    refine wp_let_cmp_ugt_imm_split_bv (fun hbudPos => ?_) (fun _ => by
      simp only [wp]; exact hret0 mlC hmC)
    change 0 < budBv.toNat at hbudPos
    have hbud1 : (budBv - 1#64).toNat < budBv.toNat := by
      rw [bv64_sub_toNat_eq (by change 1 ≤ budBv.toNat; omega)]; change budBv.toNat - 1 < _; omega
    refine wp_let_sub_imm_bv ?_; dsimp only
    have hmLitC : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
        (bytes st.certPtr certPref ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R)) mlC := by framecalc using hmC
    refine wp_bv_match_goal_lit_at hGoal hprob hwf htyp hw hbpW hvmap hcurLt (by decide)
      hbo hws30 hparse hsw32 hmLitC fun rc1 m1 _ hm1 hok1 => ?_
    have hm1' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m1 := by framecalc using hm1
    refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => ?_)
    · refine hQ 1#64 m1 (Or.inr rfl) hm1' fun _ M _ _ hnc => hok1 hrc1 M (defaultVarEnv M) ?_
      simp only [show (0 = 0#64) ↔ True by decide, ↓reduceIte]
      exact hcurNeg M hnc
    · obtain ⟨nd, hndAt, ha0W, ha1W, hopW, harW, _⟩ := hpv.node_get curBv.toNat hcurLt
      have hrec : (nodeOff + curBv * 16#64).toNat =
          prob.hdr.layout.nodeOff + 16 * curBv.toNat := by
        rw [bv64_add_mul16_toNat_fast (by rw [hnoEq]; omega), hnoEq]
      have hr4 : (nodeOff + curBv * 16#64 + 4#64).toNat =
          prob.hdr.layout.nodeOff + 16 * curBv.toNat + 4 := by
        rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 4 < _; omega), hrec]; rfl
      have hr8 : (nodeOff + curBv * 16#64 + 8#64).toNat =
          prob.hdr.layout.nodeOff + 16 * curBv.toNat + 8 := by
        rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 8 < _; omega), hrec]; rfl
      have hpb1 : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
          bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) m1 := by
        framecalc using hm1'
      refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
      refine wp_let_add_imm_rd32 hRd32 hpb1 hplen60
        (by change (nodeOff + curBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hr8]; omega) ?_; dsimp only
      let w2Bv := rd32Bv64 probBytes (nodeOff + curBv * 16#64 + 8#64).toNat
      have hopE : (w2Bv &&& 65535#64).toNat = nd.op.toNat :=
        rd32Bv64_u16_of_off (nodeOff + curBv * 16#64 + 8#64) hr8 hopW
      have harE : (w2Bv >>> (16 : Nat)).toNat = nd.ar.toUInt16.toNat :=
        rd32Bv64_hi16_u16_of_off (nodeOff + curBv * 16#64 + 8#64) hr8 harW
      refine wp_let_and_imm ?_
      refine wp_let_cmp_ne_imm_ret0 (hret0 m1 hm1') fun hop10 => ?_
      have hopEq : nd.op = NodeOp.or.toUInt16 := by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have h := congrArg BitVec.toNat hop10; change (w2Bv &&& 65535#64).toNat = 10 at h
        rw [hopE] at h; exact h
      refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
      refine wp_let_cmp_eq_imm_split (fun har2 => ?_) (fun _ => ?_)
      · have harEq : nd.ar = .inline2 := bv_ar_from_u16.2.1 (by
          have h := congrArg BitVec.toNat har2; change (w2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
        refine wp_rd32_at hRd32 hpb1 hplen60
          (by change (nodeOff + curBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
        let l0Bv := rd32Bv64 probBytes (nodeOff + curBv * 16#64).toNat
        have hl0E : l0Bv.toNat = nd.a0.toNat :=
          rd32Bv64_u32_of_off (nodeOff + curBv * 16#64) hrec ha0W
        have hchLt := (hwf.1.2 curBv.toNat hcurLt nd hndAt).2.2
        have hl0Lt : l0Bv.toNat < prob.nodes.size := by
          have h := hchLt nd.a0.toNat (by simp [dagNodeChildIds, harEq]); omega
        have hnegOr : ∀ (M : Model (probToSig prob)),
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) nd.a0 ∧
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) nd.a1 := by
          intro M hnc
          have hncC := hcurNeg M hnc
          have hcurU32 : (UInt32.ofNat curBv.toNat).toNat = curBv.toNat := by
            change curBv.toNat % 2 ^ 32 = curBv.toNat; exact Nat.mod_eq_of_lt (by omega)
          rw [evalBoolNode_or_inline2_iff hwf htyp M (defaultVarEnv M)
            (tid := UInt32.ofNat curBv.toNat) (by rw [hcurU32]; exact hndAt) hopEq harEq]
            at hncC
          exact not_or.mp hncC
        refine wp_bv_match_goal_lit_at hGoal hprob hwf htyp hw hbpW hvmap hl0Lt (by decide)
          hbo hws30 hparse hsw32 hm1 fun rc2 m2 _ hm2 hok2 => ?_
        have hm2' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
            bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
            array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
            region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m2 := by
          framecalc using hm2
        refine wp_let_cmp_eq_imm_split (fun hrc2 => ?_) (fun _ => ?_)
        · refine hQ 1#64 m2 (Or.inr rfl) hm2' fun _ M _ _ hnc => hok2 hrc2 M (defaultVarEnv M) ?_
          simp only [show (0 = 0#64) ↔ True by decide, ↓reduceIte]
          change ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat l0Bv.toNat)
          rw [hl0E, UInt32.ofNat_toNat]; exact (hnegOr M hnc).1
        · have hpb2 : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
              bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
              array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
              region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) m2 := by
            framecalc using hm2'
          refine wp_let_add_imm_rd32 hRd32 hpb2 hplen60
            (by change (nodeOff + curBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_
          dsimp only; simp only [wp]
          let l1Bv := rd32Bv64 probBytes (nodeOff + curBv * 16#64 + 4#64).toNat
          have hl1E : l1Bv.toNat = nd.a1.toNat :=
            rd32Bv64_u32_of_off (nodeOff + curBv * 16#64 + 4#64) hr4 ha1W
          have hl1Lt : l1Bv.toNat < prob.nodes.size := by
            have h := hchLt nd.a1.toNat (by simp [dagNodeChildIds, harEq]); omega
          refine ihC (l1Bv, budBv - 1#64, ()) m2 hbud1 ⟨hl1Lt, hm2', fun M hnc => ?_⟩
          rw [hl1E, UInt32.ofNat_toNat]; exact (hnegOr M hnc).2
      · refine wp_let_cmp_eq_imm_split (fun har3 => ?_) (fun _ => by
          simp only [wp]; exact hret0 m1 hm1')
        have harEq : nd.ar = .pooled := by
          have h := congrArg BitVec.toNat har3; change (w2Bv >>> (16 : Nat)).toNat = 3 at h
          cases ha : nd.ar <;> simp [ha, ArityCode.toUInt16] at harE h <;> try omega
          rfl
        refine wp_rd32_at hRd32 hpb1 hplen60
          (by change (nodeOff + curBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
        refine wp_let_add_imm_rd32 hRd32 hpb1 hplen60
          (by change (nodeOff + curBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_; dsimp only
        let poBv := rd32Bv64 probBytes (nodeOff + curBv * 16#64).toNat
        let lenBv := rd32Bv64 probBytes (nodeOff + curBv * 16#64 + 4#64).toNat
        have hpoE : poBv.toNat = nd.a0.toNat :=
          rd32Bv64_u32_of_off (nodeOff + curBv * 16#64) hrec ha0W
        have hlenE : lenBv.toNat = nd.a1.toNat :=
          rd32Bv64_u32_of_off (nodeOff + curBv * 16#64 + 4#64) hr4 ha1W
        have hpFit : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size := by
          obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 curBv.toNat hcurLt
          rw [hndAt, Option.some.injEq] at hn'; subst hn'; rw [harEq] at hbody; exact hbody.1
        exact wp_bv_justify_goal_pooled_loop hRd32 hGoal hprob hwf htyp hw hbpW hvmap hbo hws30
          hparse hsw32 hpoEq hcurLt hndAt hopEq harEq hpoE hlenE hpFit hm1' hcurNeg hQ

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
