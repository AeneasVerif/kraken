/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Examples.Dimacs.RoundTrip
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors

/-!
# DIMACS Byte-Scanner Specifications & Pure Clause-Fuel Helpers (`LratBytes.Proofs.Lib.DimacsScan`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Shared `Dimacs.RoundTrip` scanner re-exports and word-predicate helpers -/

export LeanQbe.T.Examples.Dimacs (
  digit_bounds skipWsCommentsAux_true_cons skipWsCommentsAux_false_cons
  skipWsComments_length_le parseNat_length_lt
  parseClauseAux_succ_eq parseClauseAux_succ_nil parseClauseAux_succ_45
  parseClauseAux_succ_pos parseClauseAux_fuel_irrel
)

private theorem isWsByte_val (b : UInt8) :
    ((BitVec.ofNat 64 b.toNat == 32) || (BitVec.ofNat 64 b.toNat - 9).ult 5) = isDimacsWs b := by
  have hb64 := Nat.lt_trans b.toNat_lt (by decide : 256 < 2 ^ 64)
  apply Bool.eq_iff_iff.mpr
  rw [Dimacs.isDimacsWs_iff_toNat,
    show (9 : BitVec 64) = BitVec.ofNat 64 9 from rfl,
    show (5 : BitVec 64) = BitVec.ofNat 64 5 from rfl,
    u8_sub_ult_eq 9 5 (by decide) (by decide) b]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (by simpa [Nat.mod_eq_of_lt hb64] using congrArg BitVec.toNat h)
    · exact Or.inr ⟨h.1, by wnf_omega⟩
  · rintro (h | h)
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr ⟨h.1, by wnf_omega⟩

private theorem isDimacsDigit_iff (b : UInt8) :
    isDimacsDigit b = true ↔
      (2 ^ 64 - BitVec.toNat (48 : BitVec 64) + b.toNat) % 2 ^ 64 <
        BitVec.toNat (10 : BitVec 64) := by
  have hb := b.toNat_lt
  unfold isDimacsDigit
  simp only [Bool.and_eq_true, u8_le_iff_toNat, decide_eq_true_eq]
  change (48 ≤ b.toNat ∧ b.toNat ≤ 57) ↔ (2 ^ 64 - 48 + b.toNat) % 2 ^ 64 < 10
  wnf_omega

public theorem parseClausePure_succ_eq (fuel mv poolRem : Nat)
    (acc : List (BitVec 64)) (bs : List UInt8) :
    parseClausePure (fuel + 1) mv poolRem acc bs =
      match skipWsComments bs with
      | [] => none
      | 45 :: rest =>
        if poolRem == 0 then none
        else match parseNat rest with
        | none => none
        | some (v, rest') => if v == 0 || mv < v then none
          else parseClausePure fuel mv (poolRem - 1) (-BitVec.ofNat 64 v :: acc) rest'
      | b :: rest =>
        if poolRem == 0 then none
        else match parseNat (b :: rest) with
        | none => none
        | some (v, rest') =>
          if v == 0 then some (acc.reverse, poolRem - 1, rest') else if mv < v then none
          else parseClausePure fuel mv (poolRem - 1) (BitVec.ofNat 64 v :: acc) rest' := rfl

/-! ## 2. `LeanQbe.T` specs for `isWsByte`, `skipWsCommentsQbe`, `skipWs1Qbe`, `readDimacsNat` -/

public theorem isWsByte_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {b : UInt8}
    {k : Bool → Expr Val Cont rs} {m : Mem 64} (hk : wp Γ Q X (k (isDimacsWs b)) m) :
    wp Γ Q X (isWsByte (BitVec.ofNat 64 b.toNat) k) m := by
  unfold isWsByte; sym => fsteps; ftactic => rwa [isWsByte_val]

public theorem skipWsCommentsQbe_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {i0 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {done : BitVec 64 → Expr Val Cont rs}
    (hbase : base.toNat + bs.length < 2 ^ 64) (hi0 : i0 ≤ bs.length)
    (hm : (Eq (bs.At base) ⋆ R) m)
    (hdone : ∀ j, i0 ≤ j → j ≤ bs.length → bs.drop j = skipWsComments (bs.drop i0) →
      wp Γ Q X (done (base + BitVec.ofNat 64 j)) m) :
    wp Γ Q X (skipWsCommentsQbe (base + BitVec.ofNat 64 i0)
      (base + BitVec.ofNat 64 bs.length) done) m := by
  unfold skipWsCommentsQbe
  refine wp_join_state_pure (fun j => (base + BitVec.ofNat 64 j, ()))
    (fun j => i0 ≤ j ∧ j ≤ bs.length ∧ bs.drop j = skipWsComments (bs.drop i0))
    (fun _ j h => hdone j h.1 h.2.1 h.2.2) (fun Jdone hJdone => ?_)
  refine wp_while_state_pure (fun i => (base + BitVec.ofNat 64 i, ())) (fun i => bs.length - i)
    (fun i => i0 ≤ i ∧ i ≤ bs.length ∧
      skipWsCommentsAux false (bs.drop i) = skipWsComments (bs.drop i0))
    (fun Jswc hJswc => by rw [wp_jump]; exact hJswc i0 ⟨Nat.le_refl _, hi0, rfl⟩)
    (fun Jswc i ⟨hi1, hi2, hinv⟩ ih => ?_)
  dsimp only [Blocks.get_here]
  refine wp_cursor_loadu8 hbase hi2 hm ?_ fun hlt hdrop_i => ?_
  · intro heq hnil; subst heq
    rw [hnil, Dimacs.skipWsCommentsAux_false_nil] at hinv
    exact hJdone bs.length ⟨hi1, Nat.le_refl _, by rw [hnil]; exact hinv⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]; rw [ptr_step_1]
  refine isWsByte_spec (wp_jnz_decide (isDimacsWs bs[i] = true) rfl
    (fun hws => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      exact ih (i + 1) (by wnf_omega) ⟨by wnf_omega, hlt,
        by rw [hdrop_i, skipWsCommentsAux_false_cons] at hinv; simpa [hws] using hinv⟩)
    fun hnws => ?_)
  refine wp_ceql_jnz (fun h99 => ?_) fun hn99 => ?_
  · have hb99 : bs[i] = 99 := bv64_u8_eq.mp h99
    have hinv_c : skipWsCommentsAux true (bs.drop (i + 1)) = skipWsComments (bs.drop i0) := by
      rw [hdrop_i, skipWsCommentsAux_false_cons, hb99] at hinv
      simpa [show isDimacsWs 99 = false by decide] using hinv
    refine wp_while_state_pure (fun k => (base + BitVec.ofNat 64 k, ()))
      (fun k => bs.length - k) (fun k => i + 1 ≤ k ∧ k ≤ bs.length ∧
        skipWsCommentsAux true (bs.drop k) = skipWsComments (bs.drop i0))
      (fun Jskl hJskl => by
        rw [wp_jump]; dsimp only [vals, Arg.val]; exact hJskl (i + 1) ⟨Nat.le_refl _, hlt, hinv_c⟩)
      fun Jskl k ⟨hk1, hk2, hinv2⟩ ih_skl => ?_
    dsimp only [Blocks.get_here]
    refine wp_cursor_loadu8 hbase hk2 hm ?_ fun hklt hdrop_k => ?_
    · intro hkeq hnil; subst hkeq
      rw [hnil, Dimacs.skipWsCommentsAux_true_nil] at hinv2
      exact hJdone bs.length ⟨by wnf_omega, Nat.le_refl _, by rw [hnil]; exact hinv2⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]; rw [ptr_step_1]
    refine wp_ceql_jnz
      (fun h10 => by
        dsimp only [Arg.val] at h10; have hc10 : bs[k] = 10 := bv64_u8_eq.mp h10
        rw [wp_jump]; dsimp only [vals, Arg.val]
        exact ih (k + 1) (by wnf_omega) ⟨by wnf_omega, hklt, by
          rw [hdrop_k, skipWsCommentsAux_true_cons] at hinv2; simpa [hc10] using hinv2⟩)
      (fun hn10 => by
        dsimp only [Arg.val] at hn10; rw [wp_jump]; dsimp only [vals, Arg.val]
        exact ih_skl (k + 1) (by wnf_omega) ⟨by wnf_omega, hklt, by
          rw [hdrop_k, skipWsCommentsAux_true_cons] at hinv2
          simpa [show bs[k] ≠ 10 from fun h => hn10 (bv64_u8_eq.mpr h)] using hinv2⟩)
  · have hb99' : (bs[i] == 99) = false :=
      beq_eq_false_iff_ne.mpr fun h => hn99 (bv64_u8_eq.mpr h)
    rw [wp_jump]; dsimp only [vals, Arg.val]; exact hJdone i ⟨hi1, hi2, by
      rw [hdrop_i, skipWsCommentsAux_false_cons, Bool.eq_false_iff.mpr hnws, hb99'] at hinv
      simpa [← hdrop_i] using hinv⟩

public theorem skipWs1Qbe_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {fail : Cont []}
    {base : BitVec 64} {bs : List UInt8} {i0 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {done : BitVec 64 → Expr Val Cont rs}
    (hbase : base.toNat + bs.length < 2 ^ 64) (hi0 : i0 ≤ bs.length)
    (hm : (Eq (bs.At base) ⋆ R) m) (hfail : skipWs1 (bs.drop i0) = none → fail () m)
    (hdone : ∀ j rest, skipWs1 (bs.drop i0) = some rest →
      i0 < j → j ≤ bs.length → bs.drop j = rest →
      wp Γ Q X (done (base + BitVec.ofNat 64 j)) m) :
    wp Γ Q X (skipWs1Qbe fail (base + BitVec.ofNat 64 i0)
      (base + BitVec.ofNat 64 bs.length) done) m := by
  unfold skipWs1Qbe
  refine wp_cursor_loadu8 hbase hi0 hm ?_ fun hlt0 hdrop0 => ?_
  · exact fun _ hnil => hfail (by rw [hnil, Dimacs.skipWs1_nil])
  refine isWsByte_spec ?_
  refine wp_jnz_decide (isDimacsWs bs[i0] = true) rfl (fun hws0 => ?_)
    (fun hnws0 => by
      rw [wp_jump]
      exact hfail (by
        rw [hdrop0, Dimacs.skipWs1_cons]
        simp only [Bool.eq_false_iff.mpr hnws0, Bool.false_eq_true, ↓reduceIte]))
  have hsw1 : skipWs1 (bs.drop i0) = some (skipWs (bs.drop (i0 + 1))) := by
    rw [hdrop0, Dimacs.skipWs1_cons]; simp only [hws0, ↓reduceIte]
  refine wp_join_state_pure (fun j => (base + BitVec.ofNat 64 j, ()))
    (fun j => i0 < j ∧ j ≤ bs.length ∧ bs.drop j = skipWs (bs.drop (i0 + 1)))
    (fun _ j h => hdone j _ hsw1 h.1 h.2.1 h.2.2) (fun Jdone hJdone => ?_)
  refine wp_while_state_pure (fun i => (base + BitVec.ofNat 64 i, ())) (fun i => bs.length - i)
    (fun i => i0 < i ∧ i ≤ bs.length ∧ skipWs (bs.drop i) = skipWs (bs.drop (i0 + 1)))
    (fun Jsw hJsw => by
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]; rw [ptr_step_1, wp_jump]
      dsimp only [vals, Arg.val]; exact hJsw (i0 + 1) ⟨by wnf_omega, hlt0, rfl⟩)
    (fun Jsw i ⟨hi1, hi2, hinv⟩ ih => ?_)
  dsimp only [Blocks.get_here]
  refine wp_cursor_loadu8 hbase hi2 hm ?_ fun hlt hdrop_i => ?_
  · intro heq hnil; subst heq; rw [hnil, Dimacs.skipWs_nil] at hinv
    exact hJdone bs.length ⟨hi1, Nat.le_refl _, by rw [hnil]; exact hinv⟩
  refine isWsByte_spec (wp_jnz_decide (isDimacsWs bs[i] = true) rfl
    (fun hws => by
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]; rw [ptr_step_1, wp_jump]
      dsimp only [vals, Arg.val]
      exact ih (i + 1) (by wnf_omega) ⟨by wnf_omega, hlt, by
        rw [hdrop_i, Dimacs.skipWs_cons] at hinv; simpa only [hws, ↓reduceIte] using hinv⟩)
    (fun hnws => by
      rw [wp_jump]; dsimp only [vals, Arg.val]; exact hJdone i ⟨hi1, hi2, by
        rw [hdrop_i, Dimacs.skipWs_cons] at hinv
        simpa only [Bool.eq_false_iff.mpr hnws, Bool.false_eq_true, ↓reduceIte, ← hdrop_i]
          using hinv⟩))

public theorem readDimacsNat_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fail : Cont []}
    {base : BitVec 64} {bs : List UInt8} {i0 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {done : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hbase : base.toNat + bs.length < 2 ^ 64) (hi0 : i0 ≤ bs.length)
    (hm : (Eq (bs.At base) ⋆ R) m) (hfail : parseNat (bs.drop i0) = none → fail () m)
    (hdone : ∀ v j rest, parseNat (bs.drop i0) = some (v, rest) →
      v < dimacsBound → i0 < j → j ≤ bs.length → bs.drop j = rest →
      wp Γ Q X (done (BitVec.ofNat 64 v) (base + BitVec.ofNat 64 j)) m) :
    wp Γ Q X (readDimacsNat fail (base + BitVec.ofNat 64 i0)
      (base + BitVec.ofNat 64 bs.length) done) m := by
  unfold readDimacsNat
  refine wp_cursor_loadu8 hbase hi0 hm ?_ fun hlt0 hdrop0 => ?_
  · exact fun _ hnil => hfail (by rw [hnil, Dimacs.parseNat_nil])
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hd0 : isDimacsDigit bs[i0] = true := (isDimacsDigit_iff bs[i0]).mpr ‹_›
        obtain ⟨_, hd0_lt, hd0_bv⟩ := digit_bounds hd0
        have hp0 : parseNat (bs.drop i0) =
            parseDigitsAux (bs[i0].toNat - 48) (bs.drop (i0 + 1)) := by
          rw [hdrop0, Dimacs.parseNat_cons]; simp only [hd0, ↓reduceIte]
        refine wp_join_state_pure (α := Nat × Nat × List UInt8)
          (fun st => (BitVec.ofNat 64 st.1, base + BitVec.ofNat 64 st.2.1, ()))
          (fun st => parseNat (bs.drop i0) = some (st.1, st.2.2) ∧ st.1 < dimacsBound ∧
            i0 < st.2.1 ∧ st.2.1 ≤ bs.length ∧ bs.drop st.2.1 = st.2.2)
          (fun _ st h => hdone st.1 st.2.1 st.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
          fun Jdone hJdone => ?_
        refine wp_while_state_pure (α := Nat × Nat)
          (fun st => (base + BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2, ()))
          (fun st => bs.length - st.1)
          (fun st => i0 < st.1 ∧ st.1 ≤ bs.length ∧ st.2 < dimacsBound ∧
            parseDigitsAux st.2 (bs.drop st.1) = parseNat (bs.drop i0))
          (fun Jpdig hJpdig => by
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
            rw [ptr_step_1, wp_jump]; dsimp only [vals, Arg.val]; rw [hd0_bv]
            exact hJpdig (i0 + 1, bs[i0].toNat - 48)
              ⟨by wnf_omega, hlt0, by unfold dimacsBound; wnf_omega, hp0.symm⟩)
          fun Jpdig ⟨i, acc⟩ ⟨hi1, hi2, hacc, hinv⟩ ih => ?_
        dsimp only at hi1 hi2 hacc hinv; dsimp only [Blocks.get_here]
        refine wp_cursor_loadu8 hbase hi2 hm ?_ fun hlt hdrop_i => ?_
        · intro heq hnil; subst heq; rw [hnil, Dimacs.parseDigitsAux_nil] at hinv
          exact hJdone (acc, bs.length, []) ⟨hinv.symm, hacc, hi1, Nat.le_refl _, hnil⟩
        sym =>
          fstep; fstep; fstep
          · ftactic =>
              have hd : isDimacsDigit bs[i] = true := (isDimacsDigit_iff bs[i]).mpr ‹_›
              obtain ⟨_, hd_lt, hd_bv⟩ := digit_bounds hd
              let acc2 := acc * 10 + (bs[i].toNat - 48)
              have hacc2_bv : BitVec.ofNat 64 acc * 10 + (BitVec.ofNat 64 bs[i].toNat - 48) =
                  BitVec.ofNat 64 acc2 := by rw [hd_bv]; exact Dimacs.bv64_acc10_add_digit _ _
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [hacc2_bv]
              refine wp_cultl_nat_jnz (nb := dimacsBound) rfl rfl
                (by unfold dimacsBound at hacc; dsimp only [acc2]; wnf_omega) (by decide)
                (fun hokb => by
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                  rw [ptr_step_1, wp_jump]; dsimp only [vals, Arg.val]
                  refine ih (i + 1, acc2) (by wnf_omega) ⟨by wnf_omega, hlt, hokb, ?_⟩
                  rw [hdrop_i, Dimacs.parseDigitsAux_cons] at hinv
                  dsimp only [acc2] at hokb ⊢
                  simpa only [hd, hokb, ↓reduceIte] using hinv)
                (fun hnokb => by
                  rw [wp_jump]; dsimp only [vals, Arg.val]
                  refine hfail ?_
                  rw [← hinv, hdrop_i, Dimacs.parseDigitsAux_cons]
                  dsimp only [acc2] at hnokb
                  simp only [hd, hnokb, ↓reduceIte])
          · ftactic =>
              have hnd : isDimacsDigit bs[i] = false :=
                Bool.eq_false_iff.mpr fun h => ‹¬ _ < _› ((isDimacsDigit_iff bs[i]).mp h)
              refine isWsByte_spec (wp_jnz_decide (isDimacsWs bs[i] = true) rfl
                (fun hws => hJdone (acc, i, bs.drop i)
                  ⟨by rw [← hinv, hdrop_i, Dimacs.parseDigitsAux_cons]
                      simp only [hnd, hws, Bool.false_eq_true, ↓reduceIte], hacc, hi1, hi2, rfl⟩)
                (fun hnws => hfail (by
                  rw [← hinv, hdrop_i, Dimacs.parseDigitsAux_cons]
                  simp only [hnd, Bool.eq_false_iff.mpr hnws, Bool.false_eq_true, ↓reduceIte])))
    · ftactic =>
        have hnd0 : isDimacsDigit bs[i0] = false :=
          Bool.eq_false_iff.mpr fun h => ‹¬ _ < _› ((isDimacsDigit_iff bs[i0]).mp h)
        rw [hdrop0, Dimacs.parseNat_cons]; simp only [hnd0, Bool.false_eq_true, ↓reduceIte]

/-! ## 3. Pure length bounds, fuel irrelevance, and `toLiteral` lemmas -/

public theorem parseClausePure_succ_45 {fuel mv poolRem : Nat} {acc : List (BitVec 64)}
    {bs rest : List UInt8} (h : skipWsComments bs = 45 :: rest) :
    parseClausePure (fuel + 1) mv poolRem acc bs =
      if poolRem == 0 then none
      else match parseNat rest with
      | none => none
      | some (v, rest') =>
        if v == 0 || mv < v then none
        else parseClausePure fuel mv (poolRem - 1) (-BitVec.ofNat 64 v :: acc) rest' := by
  rw [parseClausePure_succ_eq, h]; rfl

public theorem parseClausePure_succ_pos {fuel mv poolRem : Nat} {acc : List (BitVec 64)}
    {b : UInt8} {bs rest : List UInt8} (h : skipWsComments bs = b :: rest) (hb : b ≠ 45) :
    parseClausePure (fuel + 1) mv poolRem acc bs =
      if poolRem == 0 then none
      else match parseNat (b :: rest) with
      | none => none
      | some (v, rest') =>
        if v == 0 then some (acc.reverse, poolRem - 1, rest')
        else if mv < v then none
        else parseClausePure fuel mv (poolRem - 1) (BitVec.ofNat 64 v :: acc) rest' := by
  rw [parseClausePure_succ_eq, h]; split
  · cases ‹_ = []›
  · exact absurd (List.cons.inj ‹_›).1 hb
  · cases ‹b :: rest = _ :: _›; rfl

public theorem parseClausePure_fuel_irrel {f1 f2 mv poolRem : Nat} {acc : List (BitVec 64)}
    {bs : List UInt8} (h1 : bs.length < f1) (h2 : bs.length < f2) :
    parseClausePure f1 mv poolRem acc bs = parseClausePure f2 mv poolRem acc bs := by
  induction f1 generalizing f2 poolRem acc bs with
  | zero => wnf_omega
  | succ fuel1 ih =>
    cases f2 with
    | zero => wnf_omega
    | succ fuel2 =>
      have hsw_len := skipWsComments_length_le bs
      cases hsw : skipWsComments bs with
      | nil => simp only [parseClausePure_succ_eq, hsw]
      | cons b rest =>
        have hcr_len : (b :: rest).length ≤ bs.length := by rwa [← hsw]
        simp only [List.length_cons] at hcr_len
        by_cases hb : b = 45
        · subst hb; rw [parseClausePure_succ_45 hsw, parseClausePure_succ_45 hsw]
          split; · rfl
          rcases hp : parseNat rest with _ | ⟨v, rest'⟩; · rfl
          have hlt := parseNat_length_lt hp
          dsimp only; split
          · rfl
          · exact ih (by wnf_omega) (by wnf_omega)
        · rw [parseClausePure_succ_pos hsw hb, parseClausePure_succ_pos hsw hb]
          split; · rfl
          rcases hp : parseNat (b :: rest) with _ | ⟨v, rest'⟩; · rfl
          have hlt := parseNat_length_lt hp; simp only [List.length_cons] at hlt
          dsimp only; split; · rfl
          split
          · rfl
          · exact ih (by wnf_omega) (by wnf_omega)

public theorem toLiteral_ofNat {v : Nat} (_hv1 : 1 ≤ v) (hvb : v < dimacsBound) :
    toLiteral (BitVec.ofNat 64 v) = (v, true) := by
  have hv64 : v < 2 ^ 64 := Nat.lt_trans hvb (by decide : dimacsBound < 2 ^ 64)
  have hslt : (BitVec.ofNat 64 v).slt 0 = false := bv64_ofNat_slt_zero hvb
  have habs : bvAbs (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
    unfold bvAbs; rw [hslt]; rfl
  unfold toLiteral; rw [habs, hslt]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64, Bool.not_false]

public theorem toLiteral_neg_ofNat {mv v : Nat} (hv1 : 1 ≤ v) (hvm : v ≤ mv)
    (hmv : mv < dimacsBound) :
    toLiteral (-BitVec.ofNat 64 v) = (v, false) := by
  rw [toLiteral_neg (isValidLit_ofNat hv1 hvm hmv), toLiteral_ofNat hv1 (by wnf_omega)]; rfl

end LeanQbe.T.Examples.LratBytes
