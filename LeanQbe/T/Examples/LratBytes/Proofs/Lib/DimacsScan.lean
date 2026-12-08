/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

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
open scoped LeanQbe.T.FC

/-! ## 1. Pure byte-scanner and `parseNat` helper lemmas -/

private theorem isWsByte_val (b : UInt8) :
    ((BitVec.ofNat 64 b.toNat == 32) || (BitVec.ofNat 64 b.toNat - 9).ult 5) = isDimacsWs b := by
  unfold isDimacsWs
  rw [show (9 : BitVec 64) = BitVec.ofNat 64 9 from rfl,
      show (5 : BitVec 64) = BitVec.ofNat 64 5 from rfl,
      u8_sub_ult_eq 9 5 (by decide) (by decide) b]
  grind

private theorem u8_sub48_ult10 (b : UInt8) :
    (BitVec.ofNat 64 b.toNat - (48 : BitVec 64)).ult (10 : BitVec 64) = isDimacsDigit b := by
  unfold isDimacsDigit
  simpa [u8_le_iff_toNat] using u8_sub_ult_eq 48 10 (by decide) (by decide) b

public theorem digit_bounds {b : UInt8} (hd : isDimacsDigit b = true) :
    48 ≤ b.toNat ∧ b.toNat - 48 < 10 ∧
      BitVec.ofNat 64 b.toNat - (48 : BitVec 64) = BitVec.ofNat 64 (b.toNat - 48) := by
  unfold isDimacsDigit at hd; grind

public theorem skipWsCommentsAux_true_cons (c : UInt8) (bs : List UInt8) :
    skipWsCommentsAux true (c :: bs) =
      if c = 10 then skipWsCommentsAux false bs else skipWsCommentsAux true bs := by
  by_cases h : c = 10
  · subst h; rfl
  · simp only [h, ↓reduceIte]; dsimp only [skipWsCommentsAux]
    rw [Dimacs.skipWsCommentsAux.eq_3]; exact h

public theorem skipWsCommentsAux_false_cons (b : UInt8) (bs : List UInt8) :
    skipWsCommentsAux false (b :: bs) =
      if isDimacsWs b then skipWsCommentsAux false bs
      else if b == 99 then skipWsCommentsAux true bs else b :: bs := rfl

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

public theorem parseClauseAux_succ_eq (fuel mv : Nat) (acc : List (Literal Nat))
    (bs : List UInt8) :
    parseClauseAux (fuel + 1) mv acc bs =
      match skipWsComments bs with
      | [] => none
      | 45 :: rest => match parseNat rest with
        | some (v, rest') =>
          if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, false) :: acc) rest' else none
        | none => none
      | b :: rest => match parseNat (b :: rest) with
        | some (0, rest') => some (CNF.Clause.ofLiterals acc.reverse, rest')
        | some (v, rest') =>
          if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, true) :: acc) rest' else none
        | none => none := rfl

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
    (fun Jswc hJswc => by wp_unfold; exact hJswc i0 ⟨Nat.le_refl _, hi0, rfl⟩)
    (fun Jswc i ⟨hi1, hi2, hinv⟩ ih => ?_)
  wp_unfold
  refine cursor_loadu8_branch hbase hi2 hm
    (fun heq hnil => by
      subst heq
      exact hJdone bs.length ⟨hi1, Nat.le_refl _,
        by simpa [hnil, skipWsCommentsAux, Dimacs.skipWsCommentsAux] using hinv⟩)
    (fun hlt hdrop_i => ?_)
  rw [setWidth64_ofNat8, ptr_step_1]
  refine isWsByte_spec (wp_jnz_decide (isDimacsWs bs[i] = true) rfl
    (fun hws => by wp_unfold; exact ih (i + 1) (by omega) ⟨by omega, hlt,
      by rw [hdrop_i, skipWsCommentsAux_false_cons] at hinv; simpa [hws] using hinv⟩)
    (fun hnws => by
      wp_unfold; refine ⟨fun hisc => ?_, fun hnisc => ?_⟩
      · have hb99 : bs[i] = 99 := bv64_u8_eq.mp hisc
        have hinv_c : skipWsCommentsAux true (bs.drop (i + 1)) =
            skipWsComments (bs.drop i0) := by
          rw [hdrop_i, skipWsCommentsAux_false_cons, hb99] at hinv
          simpa [show isDimacsWs 99 = false by decide] using hinv
        refine wp_while_state_pure (fun k => (base + BitVec.ofNat 64 k, ()))
          (fun k => bs.length - k) (fun k => i + 1 ≤ k ∧ k ≤ bs.length ∧
            skipWsCommentsAux true (bs.drop k) = skipWsComments (bs.drop i0))
          (fun Jskl hJskl => by wp_unfold; exact hJskl (i + 1) ⟨Nat.le_refl _, hlt, hinv_c⟩)
          (fun Jskl k ⟨hk1, hk2, hinv2⟩ ih_skl => ?_)
        wp_unfold
        refine cursor_loadu8_branch hbase hk2 hm
          (fun hkeq hnil => by
            subst hkeq; exact hJdone bs.length ⟨by omega, Nat.le_refl _,
              by simpa [hnil, skipWsCommentsAux, Dimacs.skipWsCommentsAux] using hinv2⟩)
          (fun hklt hdrop_k => ?_)
        rw [setWidth64_ofNat8, ptr_step_1]
        exact ⟨fun hisnl => by
            have hc10 : bs[k] = 10 := bv64_u8_eq.mp hisnl
            exact ih (k + 1) (by omega) ⟨by omega, hklt,
              by rw [hdrop_k, skipWsCommentsAux_true_cons] at hinv2; simpa [hc10] using hinv2⟩,
          fun hnisnl => by
            have hc10 : bs[k] ≠ 10 := fun h => hnisnl (bv64_u8_eq.mpr h)
            exact ih_skl (k + 1) (by omega) ⟨by omega, hklt,
              by rw [hdrop_k, skipWsCommentsAux_true_cons] at hinv2; simpa [hc10] using hinv2⟩⟩
      · have hb99' : (bs[i] == 99) = false :=
          beq_eq_false_iff_ne.mpr (fun h => hnisc (bv64_u8_eq.mpr h))
        exact hJdone i ⟨hi1, hi2, by
          rw [hdrop_i, skipWsCommentsAux_false_cons, Bool.eq_false_iff.mpr hnws, hb99'] at hinv
          simpa [← hdrop_i] using hinv⟩))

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
  unfold skipWs1Qbe; wp_unfold
  refine cursor_loadu8_branch hbase hi0 hm (fun _ hnil => hfail (by simp [hnil, skipWs1]))
    (fun hlt0 hdrop0 => ?_)
  rw [setWidth64_ofNat8]; refine isWsByte_spec ?_
  refine wp_jnz_decide (isDimacsWs bs[i0] = true) rfl (fun hws0 => ?_)
    (fun hnws0 => by wp_unfold; exact hfail (by rw [hdrop0]; simp [skipWs1, hnws0]))
  have hsw1 : skipWs1 (bs.drop i0) = some (skipWs (bs.drop (i0 + 1))) := by
    rw [hdrop0]; simp [skipWs1, hws0]
  refine wp_join_state_pure (fun j => (base + BitVec.ofNat 64 j, ()))
    (fun j => i0 < j ∧ j ≤ bs.length ∧ bs.drop j = skipWs (bs.drop (i0 + 1)))
    (fun _ j h => hdone j _ hsw1 h.1 h.2.1 h.2.2) (fun Jdone hJdone => ?_)
  refine wp_while_state_pure (fun i => (base + BitVec.ofNat 64 i, ())) (fun i => bs.length - i)
    (fun i => i0 < i ∧ i ≤ bs.length ∧ skipWs (bs.drop i) = skipWs (bs.drop (i0 + 1)))
    (fun Jsw hJsw => by wp_unfold; rw [ptr_step_1]; exact hJsw (i0 + 1) ⟨by omega, hlt0, rfl⟩)
    (fun Jsw i ⟨hi1, hi2, hinv⟩ ih => ?_)
  wp_unfold
  refine cursor_loadu8_branch hbase hi2 hm
    (fun heq hnil => by
      subst heq; exact hJdone bs.length
        ⟨hi1, Nat.le_refl _, by simpa [hnil, skipWs, Dimacs.skipWs] using hinv⟩)
    (fun hlt hdrop_i => ?_)
  rw [setWidth64_ofNat8]; refine isWsByte_spec ?_
  refine wp_jnz_decide (isDimacsWs bs[i] = true) rfl
    (fun hws => by
      wp_unfold; rw [ptr_step_1]
      exact ih (i + 1) (by omega) ⟨by omega, hlt, by
        dsimp only [skipWs] at hinv ⊢; rw [hdrop_i, Dimacs.skipWs.eq_2] at hinv
        have hws' : Dimacs.isDimacsWs bs[i] = true := hws
        simpa [hws'] using hinv⟩)
    (fun hnws => hJdone i ⟨hi1, hi2, by
      dsimp only [skipWs] at hinv ⊢; rw [hdrop_i, Dimacs.skipWs.eq_2] at hinv
      have hnws' : ¬ Dimacs.isDimacsWs bs[i] = true := hnws
      simpa [hnws', ← hdrop_i] using hinv⟩)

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
  unfold readDimacsNat; wp_unfold
  refine cursor_loadu8_branch hbase hi0 hm (fun _ hnil => hfail (by simp [hnil, parseNat]))
    (fun hlt0 hdrop0 => ?_)
  rw [setWidth64_ofNat8, u8_sub48_ult10]
  refine ⟨fun hd0 => ?_, fun hnd0 => hfail (by rw [hdrop0]; simp [parseNat, hnd0])⟩
  obtain ⟨_, _, hd0_bv⟩ := digit_bounds hd0
  have hp0 : parseNat (bs.drop i0) = parseDigitsAux (bs[i0].toNat - 48) (bs.drop (i0 + 1)) := by
    rw [hdrop0]; simp [parseNat, hd0]
  refine wp_join_state_pure (α := Nat × Nat × List UInt8)
    (fun st => (BitVec.ofNat 64 st.1, base + BitVec.ofNat 64 st.2.1, ()))
    (fun st => parseNat (bs.drop i0) = some (st.1, st.2.2) ∧ st.1 < dimacsBound ∧
      i0 < st.2.1 ∧ st.2.1 ≤ bs.length ∧ bs.drop st.2.1 = st.2.2)
    (fun _ st h => hdone st.1 st.2.1 st.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    (fun Jdone hJdone => ?_)
  refine wp_while_state_pure (α := Nat × Nat)
    (fun st => (base + BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2, ()))
    (fun st => bs.length - st.1)
    (fun st => i0 < st.1 ∧ st.1 ≤ bs.length ∧ st.2 < dimacsBound ∧
      parseDigitsAux st.2 (bs.drop st.1) = parseNat (bs.drop i0))
    (fun Jpdig hJpdig => by
      wp_unfold; rw [ptr_step_1, hd0_bv]
      exact hJpdig (i0 + 1, bs[i0].toNat - 48)
        ⟨by omega, hlt0, by unfold dimacsBound; omega, hp0.symm⟩)
    (fun Jpdig ⟨i, acc⟩ ⟨hi1, hi2, hacc, hinv⟩ ih => ?_)
  wp_unfold
  refine cursor_loadu8_branch hbase hi2 hm
    (fun heq hnil => by
      subst heq; exact hJdone (acc, bs.length, [])
        ⟨by simpa [hnil, parseDigitsAux, Dimacs.parseDigitsAux] using hinv.symm,
          hacc, hi1, Nat.le_refl _, by simp⟩)
    (fun hlt hdrop_i => ?_)
  rw [setWidth64_ofNat8, u8_sub48_ult10]
  refine ⟨fun hd => ?_, fun hnd => isWsByte_spec (by
    have hnd' : Dimacs.isDimacsDigit bs[i] = false := hnd
    wp_unfold; exact ⟨fun hws => hJdone (acc, i, bs.drop i)
        ⟨by
          have hws' : Dimacs.isDimacsWs bs[i] = true := hws
          rw [← hinv, hdrop_i]; dsimp only [parseDigitsAux]
          simp [Dimacs.parseDigitsAux, hnd', hws'], hacc, hi1, hi2, rfl⟩,
      fun hnws => hfail (by
        have hnws' : Dimacs.isDimacsWs bs[i] = false := hnws
        rw [← hinv, hdrop_i]; dsimp only [parseDigitsAux]
        simp [Dimacs.parseDigitsAux, hnd', hnws'])⟩)⟩
  obtain ⟨_, _, hd_bv⟩ := digit_bounds hd; rw [hd_bv]
  let acc2 := acc * 10 + (bs[i].toNat - 48)
  have hmul : BitVec.ofNat 64 acc * 10 + BitVec.ofNat 64 (bs[i].toNat - 48) =
      BitVec.ofNat 64 acc2 := by
    unfold dimacsBound at hacc; apply BitVec.eq_of_toNat_eq
    simp [acc2, BitVec.toNat_add, BitVec.toNat_mul]
  rw [hmul, show (268435456 : BitVec 64) = BitVec.ofNat 64 268435456 from rfl]
  unfold dimacsBound at hacc
  refine ult_branch (a := acc2) (b := 268435456) (by omega) (by decide)
    (fun hokb => by
      rw [ptr_step_1]; have hokb' : acc * 10 + (bs[i].toNat - 48) < dimacsBound := hokb
      have hokb'' : acc * 10 + (bs[i].toNat - 48) < Dimacs.dimacsBound := hokb'
      have hd' : Dimacs.isDimacsDigit bs[i] = true := hd
      exact ih (i + 1, acc2) (by omega) ⟨by omega, hlt, hokb', by
        dsimp only [parseDigitsAux] at hinv ⊢
        rw [hdrop_i, Dimacs.parseDigitsAux.eq_2] at hinv
        simpa [hd', acc2, hokb''] using hinv⟩)
    (fun hnokb => hfail (by
      have hnokb' : ¬ acc * 10 + (bs[i].toNat - 48) < Dimacs.dimacsBound := hnokb
      have hd' : Dimacs.isDimacsDigit bs[i] = true := hd
      rw [← hinv, hdrop_i]; dsimp only [parseDigitsAux]
      rw [Dimacs.parseDigitsAux.eq_2]; simp [hd', hnokb']))

/-! ## 3. Pure length bounds, fuel irrelevance, and `toLiteral` lemmas -/

private theorem skipWsCommentsAux_length_le (inC : Bool) (bs : List UInt8) :
    (skipWsCommentsAux inC bs).length ≤ bs.length := by
  induction bs generalizing inC with
  | nil => cases inC <;> simp [skipWsCommentsAux, Dimacs.skipWsCommentsAux]
  | cons b bs ih =>
    cases inC
    · rw [skipWsCommentsAux_false_cons]; grind
    · rw [skipWsCommentsAux_true_cons]; split <;> exact Nat.le_trans (ih _) (by simp)

public theorem skipWsComments_length_le (bs : List UInt8) :
    (skipWsComments bs).length ≤ bs.length := skipWsCommentsAux_length_le false bs

private theorem parseDigitsAux_length_le {acc : Nat} {bs : List UInt8} {v : Nat}
    {rest : List UInt8} (h : parseDigitsAux acc bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  induction bs generalizing acc with
  | nil =>
    simp [parseDigitsAux, Dimacs.parseDigitsAux] at h
    obtain ⟨_, rfl⟩ := h; exact Nat.le_refl _
  | cons b bs ih =>
    dsimp only [parseDigitsAux] at h
    rw [Dimacs.parseDigitsAux.eq_2] at h
    by_cases hd : Dimacs.isDimacsDigit b
    · simp only [hd, ↓reduceIte] at h; split at h
      · exact Nat.le_trans (ih h) (Nat.le_succ _)
      · cases h
    · by_cases hws : Dimacs.isDimacsWs b <;>
        simp only [hd, hws, Bool.false_eq_true, ↓reduceIte] at h <;> cases h; exact Nat.le_refl _

public theorem parseNat_length_lt {bs : List UInt8} {v : Nat} {rest : List UInt8}
    (h : parseNat bs = some (v, rest)) : rest.length < bs.length := by
  cases bs with
  | nil => nomatch h
  | cons b bs =>
    rw [parseNat] at h
    by_cases hd : isDimacsDigit b
    · simp only [hd, ↓reduceIte] at h; exact Nat.lt_succ_of_le (parseDigitsAux_length_le h)
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h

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
  | zero => omega
  | succ fuel1 ih =>
    cases f2 with
    | zero => omega
    | succ fuel2 =>
      have hsw_len := skipWsComments_length_le bs
      cases hsw : skipWsComments bs with
      | nil => simp [parseClausePure_succ_eq, hsw]
      | cons b rest =>
        have hcr_len : (b :: rest).length ≤ bs.length := by rwa [← hsw]
        by_cases hb : b = 45
        · subst hb; rw [parseClausePure_succ_45 hsw, parseClausePure_succ_45 hsw]
          split; · rfl
          rcases hp : parseNat rest with _ | ⟨v, rest'⟩; · rfl
          have := parseNat_length_lt hp; grind
        · rw [parseClausePure_succ_pos hsw hb, parseClausePure_succ_pos hsw hb]
          split; · rfl
          rcases hp : parseNat (b :: rest) with _ | ⟨v, rest'⟩; · rfl
          have := parseNat_length_lt hp; grind

public theorem parseClauseAux_succ_45 {fuel mv : Nat} {acc : List (Literal Nat)}
    {bs rest : List UInt8} (h : skipWsComments bs = 45 :: rest) :
    parseClauseAux (fuel + 1) mv acc bs =
      match parseNat rest with
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, false) :: acc) rest' else none
      | none => none := by
  rw [parseClauseAux_succ_eq, h]; rfl

public theorem parseClauseAux_succ_pos {fuel mv : Nat} {acc : List (Literal Nat)}
    {b : UInt8} {bs rest : List UInt8} (h : skipWsComments bs = b :: rest) (hb : b ≠ 45) :
    parseClauseAux (fuel + 1) mv acc bs =
      match parseNat (b :: rest) with
      | some (0, rest') => some (CNF.Clause.ofLiterals acc.reverse, rest')
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, true) :: acc) rest' else none
      | none => none := by
  rw [parseClauseAux_succ_eq, h]; split
  · cases ‹_ = []›
  · exact absurd (List.cons.inj ‹_›).1 hb
  · cases ‹b :: rest = _ :: _›; rfl

public theorem parseClauseAux_fuel_irrel {f1 f2 mv : Nat} {acc : List (Literal Nat)}
    {bs : List UInt8} (h1 : bs.length < f1) (h2 : bs.length < f2) :
    parseClauseAux f1 mv acc bs = parseClauseAux f2 mv acc bs := by
  induction f1 generalizing f2 acc bs with
  | zero => omega
  | succ fuel1 ih =>
    cases f2 with
    | zero => omega
    | succ fuel2 =>
      have hsw_len := skipWsComments_length_le bs
      cases hsw : skipWsComments bs with
      | nil => simp [parseClauseAux_succ_eq, hsw]
      | cons b rest =>
        have hcr_len : (b :: rest).length ≤ bs.length := by rwa [← hsw]
        by_cases hb : b = 45
        · subst hb; rw [parseClauseAux_succ_45 hsw, parseClauseAux_succ_45 hsw]
          rcases hpn : parseNat rest with _ | ⟨v, rest'⟩
          · rfl
          · have := parseNat_length_lt hpn; grind
        · rw [parseClauseAux_succ_pos hsw hb, parseClauseAux_succ_pos hsw hb]
          rcases hpn : parseNat (b :: rest) with _ | ⟨v, rest'⟩
          · rfl
          · cases v with | zero => rfl | succ _ => have := parseNat_length_lt hpn; grind

public theorem toLiteral_ofNat {v : Nat} (_hv1 : 1 ≤ v) (hvb : v < dimacsBound) :
    toLiteral (BitVec.ofNat 64 v) = (v, true) := by
  unfold dimacsBound at hvb
  have hslt : (BitVec.ofNat 64 v).slt 0#64 = false := by unfold BitVec.slt BitVec.toInt; grind
  unfold toLiteral bvAbs; grind

public theorem toLiteral_neg_ofNat {mv v : Nat} (hv1 : 1 ≤ v) (hvm : v ≤ mv)
    (hmv : mv < dimacsBound) :
    toLiteral (-BitVec.ofNat 64 v) = (v, false) := by
  rw [toLiteral_neg (isValidLit_ofNat hv1 hvm hmv), toLiteral_ofNat hv1 (by omega)]; rfl

end LeanQbe.T.Examples.LratBytes
