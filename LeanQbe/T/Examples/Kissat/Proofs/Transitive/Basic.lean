/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure Helpers, `ArrSet` Splits & Callee Specs for `Proofs.Transitive`

Pure BitVec, entailment, `TombWatchSliceOk`, `CoreWitnessInv` preservation, `ArrSet` carving
lemmas, and context-parameterized extern callee specs for `Proofs/Transitive/*.lean` (`0` `Src.*`
imports, `0` `Proof.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Spec.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

public theorem transSortArrs_nodup : transSortArrs.Nodup := by decide

public theorem transLitArrs_nodup : transLitArrs.Nodup := by decide

public theorem transReductionArrs_nodup : transReductionArrs.Nodup := by decide

public theorem transSortArrs_subset_transReductionArrs :
    transSortArrs ⊆ transReductionArrs := by decide

namespace TransCandsSubset

public theorem refl (ws1 : List (BitVec 32)) (n : Nat) : TransCandsSubset ws1 ws1 n :=
  fun i hi => ⟨i, hi, rfl⟩

public theorem trans {ws1 ws2 ws3 : List (BitVec 32)} {n : Nat}
    (h12 : TransCandsSubset ws1 ws2 n) (h23 : TransCandsSubset ws2 ws3 n) :
    TransCandsSubset ws1 ws3 n := fun i hi => by
  obtain ⟨j, hj, h23'⟩ := h23 i hi
  obtain ⟨k, hk, h12'⟩ := h12 j hj
  exact ⟨k, hk, h23'.trans h12'⟩

public theorem lt_bound {ws1 ws1' : List (BitVec 32)} {n bound : Nat}
    (hsub : TransCandsSubset ws1 ws1' n)
    (hlt : ∀ j < n, (ws1[j]?.getD 0#32).toNat < bound) :
    ∀ i < n, (ws1'[i]?.getD 0#32).toNat < bound := fun i hi => by
  obtain ⟨j, hj, heq⟩ := hsub i hi
  rw [heq]
  exact hlt j hj

end TransCandsSubset

public theorem transSortOk_of_bounds {h : FullHdr} {vs : ArrVals} {n : BitVec 64}
    (hb : DenseHdrBounds h) (hlens : ArrLensOk h transReductionArrs vs)
    (hn : n.toNat ≤ h.cur_vars.toNat)
    (hcands : ∀ i < n.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) :
    TransSortOk vs.work_stk1 vs.work_stk2 vs.flags vs.score vs.q_stamp n := by
  have hmx := hb.max_vars_lt
  unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  have hws1 : vs.work_stk1.length = 2 * h.max_vars.toNat := hlens .work_stk1 (by decide)
  have hws2 : vs.work_stk2.length = 2 * h.max_vars.toNat := hlens .work_stk2 (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := hlens .flags (by decide)
  have hsc : vs.score.length = h.max_vars.toNat := hlens .score (by decide)
  have hqs : vs.q_stamp.length = h.max_vars.toNat := hlens .q_stamp (by decide)
  exact
    { n_le := by omega
      n_le_ws2 := by omega
      n_lt_u32 := by omega
      ws1_lt := by omega
      ws2_lt := by omega
      fl_lt := by omega
      sc_lt := by omega
      qs_lt := by omega
      cands_lt_fl := fun i hi => by have := hcands i hi; omega
      cands_lt_sc := fun i hi => by have := hcands i hi; omega
      cands_lt_qs := fun i hi => by have := hcands i hi; omega }

namespace TransLitFrame

public theorem refl {h : FullHdr} (hdm : h.dense_mode = 0#64) (hl0 : h.cur_level = 0#64) :
    TransLitFrame h h :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl, rfl, hdm, hl0⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : TransLitFrame h₁ h₂) (h₂₃ : TransLitFrame h₂ h₃) : TransLitFrame h₁ h₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.first_reducible.trans h₁₂.first_reducible, h₂₃.wlen.trans h₁₂.wlen,
   h₂₃.fuel.trans h₁₂.fuel, h₂₃.probing.trans h₁₂.probing, h₂₃.oom.trans h₁₂.oom,
   h₂₃.dense_mode, h₂₃.cur_level_zero⟩

end TransLitFrame

namespace TransReductionFrame

public theorem refl {h : FullHdr} (hdm : h.dense_mode = 0#64) (hl0 : h.cur_level = 0#64) :
    TransReductionFrame h h :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, hdm, hl0, Nat.le_refl _⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : TransReductionFrame h₁ h₂) (h₂₃ : TransReductionFrame h₂ h₃) :
    TransReductionFrame h₁ h₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.first_reducible.trans h₁₂.first_reducible, h₂₃.probing.trans h₁₂.probing,
   h₂₃.dense_mode, h₂₃.cur_level_zero, Nat.le_trans h₂₃.fuel_le h₁₂.fuel_le⟩

public theorem of_transLitFrame {h h' : FullHdr} (hf : TransLitFrame h h') :
    TransReductionFrame h h' :=
  ⟨hf.hdr, hf.arena_len, hf.first_reducible, hf.probing, hf.dense_mode, hf.cur_level_zero,
   hf.fuel ▸ Nat.le_refl _⟩

end TransReductionFrame

public theorem arenaPermEq_refl (alen : Nat) (ar : List (BitVec 32)) :
    ArenaPermEq alen ar ar :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩

public theorem arenaPermEq_trans {alen : Nat} {ar₁ ar₂ ar₃ : List (BitVec 32)}
    (h12 : ArenaPermEq alen ar₁ ar₂) (h23 : ArenaPermEq alen ar₂ ar₃) :
    ArenaPermEq alen ar₁ ar₃ := by
  refine ⟨h23.1.trans h12.1, fun r hr => ?_⟩
  have h1 := h12.2 r hr
  have h2 := h23.2 r (h12.1.symm ▸ hr)
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

public theorem arenaPermEq_arenaVarsNodup {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [hperm.1] at hr
  have hmeta := hperm.2 r hr
  rw [hmeta.2.1] at hng
  exact (hmeta.2.2.map (· / 2)).nodup_iff.mpr (hnd r hr hng)

end LeanQbe.T.Examples.Kissat.Spec.Transitive

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive

export LeanQbe.T.Examples.Kissat.Proofs.Lib (m6ExtW2aRel_refl m6ExtW2aRel_trans)

/-! ## 1. Pure BitVec & Literal Arithmetic Helpers -/

public theorem tr_bv32_setWidth64 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  grind

public theorem tr_bv32_xor1 (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

public theorem tr_bv64_sub1 {f : BitVec 64} (hf : f ≠ 0#64) : (f - 1#64).toNat = f.toNat - 1 := by
  grind

public theorem tr_bv64_add1 {f : BitVec 64} (hf : f.toNat + 1 < 2 ^ 64) :
    (f + 1#64).toNat = f.toNat + 1 := by
  grind

public theorem tr_bv64_add2 {f : BitVec 64} (hf : f.toNat + 2 < 2 ^ 64) :
    (f + 2#64).toNat = f.toNat + 2 := by
  grind

public theorem tr_bv64_shl1 {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  grind

public theorem tr_bv64_shl1_or1_toNat {x : BitVec 64} (hx : 2 * x.toNat + 1 < 2 ^ 64) :
    ((x <<< (1 : Nat)) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem tr_bv32_shl1_lt {v : BitVec 32} {cv : Nat} (hv : v.toNat < cv)
    (hcv : 2 * cv < 2 ^ 32) :
    (v <<< (1 : Nat)).toNat = 2 * v.toNat ∧
    ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 ∧
    (v <<< (1 : Nat)).toNat < 2 * cv ∧ ((v <<< (1 : Nat)) ||| 1#32).toNat < 2 * cv := by
  have hor : ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
    apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind
  exact ⟨by grind, hor, by grind, by omega⟩

public theorem tr_bv32_ofNat_eq {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  grind

public theorem tr_bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by simp

public theorem tr_bv32_lshr_1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  grind

public theorem tr_bv64_sub_sz (a b r : BitVec 64) {bn rn : Nat}
    (hb : b.toNat = bn) (hr : r.toNat = rn) (h : rn ≤ bn) (hbn : bn < 2 ^ 32) :
    BitVec.setWidth 32 (a + b - a - r) = BitVec.ofNat 32 (bn - rn) := by
  grind

public theorem tr_vals_ff_of_domain {v : BitVec 8} {z : BitVec 32}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) (hz : z = 0#32)
    (hslt : (v.signExtend 32).slt z = true) : v = 0xFF#8 := by
  subst hz; rcases hdom with rfl | rfl | rfl <;> first | rfl | exact absurd hslt (by decide)

public theorem tr_vals_zero_of_domain {v : BitVec 8} {z : BitVec 32}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) (hz : z = 0#32) (heq : v.signExtend 32 = z) :
    v = 0#8 := by
  subst hz; rcases hdom with rfl | rfl | rfl <;> first | rfl | exact absurd heq (by decide)

public theorem tr_xor1_div2 (n : Nat) : (n ^^^ 1) / 2 = n / 2 :=
  litVar_litNeg n

public theorem getD_set2_ne {α : Type} {xs : List α} {a b i : Nat} {x y d : α}
    (ha : i ≠ a) (hb : i ≠ b) : ((xs.set a x).set b y)[i]?.getD d = xs[i]?.getD d := by
  rw [List.getElem?_set_ne hb.symm, List.getElem?_set_ne ha.symm]

public theorem var_ne_xor_pair {x y : Nat} (h : x / 2 ≠ y / 2) :
    x ≠ y ∧ x ≠ y ^^^ 1 ∧ x ^^^ 1 ≠ y ∧ x ^^^ 1 ≠ y ^^^ 1 :=
  ⟨fun e => h (by rw [e]), fun e => h (by rw [e, tr_xor1_div2]),
   fun e => h (by rw [← e, tr_xor1_div2]),
   fun e => h (by have := congrArg (· / 2) e; simpa only [tr_xor1_div2] using this)⟩

public theorem tr_tomb_mask7f : (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat = 0x7FFFFFFF := by decide

public theorem tr_tomb_bin_flag : (0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 := by decide

/-! ## 2. Pure Binary Entailment Helpers -/

public theorem sat_pair_elim {α : Nat → Bool} {a b : Nat} (h : (cnfClause [a, b]).Sat α) :
    (cnfClause [a]).Sat α ∨ (cnfClause [b]).Sat α := by
  obtain ⟨l, hl, hs⟩ := (clause_sat_cnfClause_iff α [a, b]).mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with hl | hl <;> rw [hl] at hs <;>
    first | exact Or.inl ((sat_cnfClause_singleton α a).mpr hs)
          | exact Or.inr ((sat_cnfClause_singleton α b).mpr hs)

public theorem entails_pair_taut {f : CNF Nat} (a : Nat) :
    f.EntailsClause (cnfClause [a, a ^^^ 1]) := by
  rw [CNF.entails_clause_def]; intro α _; rw [clause_sat_cnfClause_iff]
  by_cases ha : (cnfClause [a]).Sat α
  · exact ⟨a, by simp, (sat_cnfClause_singleton α a).mp ha⟩
  · exact ⟨a ^^^ 1, by simp,
      (sat_cnfClause_singleton α _).mp ((sat_cnfClause_litNeg_iff α a).mpr ha)⟩

public theorem entails_pair_trans {f : CNF Nat} {a b c : Nat}
    (h1 : f.EntailsClause (cnfClause [a, b]))
    (h2 : f.EntailsClause (cnfClause [b ^^^ 1, c])) :
    f.EntailsClause (cnfClause [a, c]) := by
  rw [CNF.entails_clause_def] at h1 h2 ⊢; intro α hα; rw [clause_sat_cnfClause_iff]
  exact (sat_pair_elim (h1 α hα)).elim
    (fun ha => ⟨a, by simp, (sat_cnfClause_singleton α a).mp ha⟩) fun hb =>
    (sat_pair_elim (h2 α hα)).elim (fun hnb => absurd hb ((sat_cnfClause_litNeg_iff α b).mp hnb))
      fun hc => ⟨c, by simp, (sat_cnfClause_singleton α c).mp hc⟩

public theorem entails_unit_resolve_pair {f : CNF Nat} {a b : Nat}
    (h1 : f.EntailsClause (cnfClause [a, b])) (h2 : f.EntailsClause (cnfClause [b ^^^ 1])) :
    f.EntailsClause (cnfClause [a]) := by
  rw [CNF.entails_clause_def] at h1 h2 ⊢; intro α hα
  exact (sat_pair_elim (h1 α hα)).elim id fun hb =>
    absurd hb ((sat_cnfClause_litNeg_iff α b).mp (h2 α hα))

public theorem entails_pair_collapse {f : CNF Nat} {a b : Nat}
    (h1 : f.EntailsClause (cnfClause [a, b]))
    (h2 : f.EntailsClause (cnfClause [a, b ^^^ 1])) :
    f.EntailsClause (cnfClause [a]) := by
  rw [CNF.entails_clause_def] at h1 h2 ⊢; intro α hα; exact (sat_pair_elim (h1 α hα)).elim id
    fun hb => (sat_pair_elim (h2 α hα)).elim id fun hnb =>
      absurd hb ((sat_cnfClause_litNeg_iff α b).mp hnb)

/-! ## 3. Watch-Slice & Tombstone Invariants (`Spec.Dense` Domain) -/

public theorem watchSlice_inv_bin {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p len : Nat} {w0 : BitVec 32}
    (h : WatchSliceOk F_cur cv alen ar wstk lit p len) (hlen : 0 < len)
    (hget : wstk[p]? = some w0) (hflag : (w0 &&& 0x80000000#32) ≠ 0#32) :
    w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    WatchSliceOk F_cur cv alen ar wstk lit (p + 1) (len - 1) := by
  cases h with
  | empty => omega
  | bin h0 _ hne hlt hent hrest =>
    have hw := Option.some.inj (h0.symm.trans hget); subst hw
    exact ⟨hne, hlt, hent, by simpa using hrest⟩
  | large h0 _ hf _ _ _ =>
    have hw := Option.some.inj (h0.symm.trans hget); subst hw; exact absurd hf hflag

public theorem watchSlice_inv_large {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p len : Nat} {w0 : BitVec 32}
    (h : WatchSliceOk F_cur cv alen ar wstk lit p len) (hlen : 0 < len)
    (hget : wstk[p]? = some w0) (hflag : (w0 &&& 0x80000000#32) = 0#32) :
    2 ≤ len ∧ ∃ cref : BitVec 32, wstk[p + 1]? = some cref ∧
      cref.toNat < 0x80000000 ∧ cref.toNat ∈ arenaClauseRefs ar alen ∧
      WatchSliceOk F_cur cv alen ar wstk lit (p + 2) (len - 2) := by
  cases h with
  | empty => omega
  | bin h0 hf _ _ _ =>
    have hw := Option.some.inj (h0.symm.trans hget); subst hw; exact absurd hflag hf
  | large h0 h1 _ hlt href hrest => exact ⟨by omega, _, h1, hlt, href, by simpa using hrest⟩

public theorem watchSlice_append {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p len1 len2 : Nat}
    (h1 : WatchSliceOk F_cur cv alen ar wstk lit p len1)
    (h2 : WatchSliceOk F_cur cv alen ar wstk lit (p + len1) len2) :
    WatchSliceOk F_cur cv alen ar wstk lit p (len1 + len2) := by
  induction h1 with
  | empty => simpa using h2
  | @bin p rem w0 h0 hf hn hl he _ ih =>
    rw [show p + (rem + 1) = (p + 1) + rem by omega] at h2
    rw [show rem + 1 + len2 = (rem + len2) + 1 by omega]; exact .bin h0 hf hn hl he (ih h2)
  | @large p rem w0 cr h0 h1 hf hl hr _ ih =>
    rw [show p + (rem + 2) = (p + 2) + rem by omega] at h2
    rw [show rem + 2 + len2 = (rem + len2) + 2 by omega]; exact .large h0 h1 hf hl hr (ih h2)

public theorem watchSlice_relocate_same {F_cur : List (List Nat)} {cv cv' alen alen' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hvars : cv ≤ cv') (hsub : ∀ r ∈ arenaClauseRefs ar alen, r ∈ arenaClauseRefs ar' alen')
    (hwstk : ∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?)
    (h : WatchSliceOk F_cur cv alen ar wstk lit p rem) :
    WatchSliceOk F_cur cv' alen' ar' wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hn hl he _ ih =>
    exact .bin (by simpa using (hwstk 0 (by omega)).trans hp) hf hn (by omega) he
      (ih (p' := p' + 1) fun idx hi => by
        simpa [Nat.add_assoc] using hwstk (1 + idx) (by omega))
  | @large p rem w0 cr hp hp1 hf hl hr _ ih =>
    exact .large (by simpa using (hwstk 0 (by omega)).trans hp)
      (by simpa using (hwstk 1 (by omega)).trans hp1) hf hl (hsub _ hr)
      (ih (p' := p' + 2) fun idx hi => by
        simpa [Nat.add_assoc] using hwstk (2 + idx) (by omega))

/-- Watch slice permitting `nt` tombstones (`0xFFFFFFFF#32`) interspersed among valid entries. -/
public inductive TombWatchSliceOk (F_cur : List (List Nat)) (cv alen : Nat)
    (ar wstk : List (BitVec 32)) (lit : Nat) : Nat → Nat → Nat → Prop where
  | empty {p} : TombWatchSliceOk F_cur cv alen ar wstk lit p 0 0
  | tomb {p rem nt} : wstk[p]? = some 0xFFFFFFFF#32 →
      TombWatchSliceOk F_cur cv alen ar wstk lit (p + 1) rem nt →
      TombWatchSliceOk F_cur cv alen ar wstk lit p (rem + 1) (nt + 1)
  | bin {p rem nt w0} : wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 →
      w0 ≠ 0xFFFFFFFF#32 → (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      TombWatchSliceOk F_cur cv alen ar wstk lit (p + 1) rem nt →
      TombWatchSliceOk F_cur cv alen ar wstk lit p (rem + 1) nt
  | large {p rem nt w0 cref} : wstk[p]? = some w0 → wstk[p + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 → cref.toNat < 0x80000000 →
      cref.toNat ∈ arenaClauseRefs ar alen →
      TombWatchSliceOk F_cur cv alen ar wstk lit (p + 2) rem nt →
      TombWatchSliceOk F_cur cv alen ar wstk lit p (rem + 2) nt

public theorem TombWatchSliceOk.of_watchSlice {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceOk F_cur cv alen ar wstk lit p rem) :
    TombWatchSliceOk F_cur cv alen ar wstk lit p rem 0 := by
  induction h with
  | empty => exact .empty
  | bin a b c d e _ ih => exact .bin a b c d e ih
  | large a b c d e _ ih => exact .large a b c d e ih

public theorem TombWatchSliceOk.to_watchSlice {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : TombWatchSliceOk F_cur cv alen ar wstk lit p rem 0) :
    WatchSliceOk F_cur cv alen ar wstk lit p rem := by
  generalize hnt : (0 : Nat) = nt at h
  induction h with
  | empty => exact .empty
  | tomb _ _ => omega
  | bin a b c d e _ ih => exact .bin a b c d e (ih hnt)
  | large a b c d e _ ih => exact .large a b c d e (ih hnt)

public theorem TombWatchSliceOk.mono {F_cur : List (List Nat)} {cv cv' alen alen' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit p rem nt : Nat} (hvars : cv ≤ cv')
    (hsub : ∀ r ∈ arenaClauseRefs ar alen, r ∈ arenaClauseRefs ar' alen')
    (hwstk : ∀ idx, p ≤ idx → idx < p + rem → wstk'[idx]? = wstk[idx]?)
    (h : TombWatchSliceOk F_cur cv alen ar wstk lit p rem nt) :
    TombWatchSliceOk F_cur cv' alen' ar' wstk' lit p rem nt := by
  induction h with
  | empty => exact .empty
  | @tomb p rem nt hp _ ih =>
    exact .tomb (by rw [hwstk p (by omega) (by omega), hp])
      (ih fun _ _ _ => hwstk _ (by omega) (by omega))
  | @bin p rem nt w0 hp hf hn hl he _ ih =>
    exact .bin (by rw [hwstk p (by omega) (by omega), hp]) hf hn (by omega) he
      (ih fun _ _ _ => hwstk _ (by omega) (by omega))
  | @large p rem nt w0 cref hp hp1 hf hl hr _ ih =>
    exact .large (by rw [hwstk p (by omega) (by omega), hp])
      (by rw [hwstk (p + 1) (by omega) (by omega), hp1]) hf hl (hsub _ hr)
      (ih fun _ _ _ => hwstk _ (by omega) (by omega))

public theorem TombWatchSliceOk.append {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p len1 len2 nt1 nt2 : Nat}
    (h1 : TombWatchSliceOk F_cur cv alen ar wstk lit p len1 nt1)
    (h2 : TombWatchSliceOk F_cur cv alen ar wstk lit (p + len1) len2 nt2) :
    TombWatchSliceOk F_cur cv alen ar wstk lit p (len1 + len2) (nt1 + nt2) := by
  induction h1 with
  | empty => simpa using h2
  | @tomb p rem nt hp _ ih =>
    rw [show p + (rem + 1) = (p + 1) + rem by omega] at h2
    rw [show rem + 1 + len2 = (rem + len2) + 1 by omega]
    rw [show nt + 1 + nt2 = (nt + nt2) + 1 by omega]; exact .tomb hp (ih h2)
  | @bin p rem nt w0 hp hf hn hl he _ ih =>
    rw [show p + (rem + 1) = (p + 1) + rem by omega] at h2
    rw [show rem + 1 + len2 = (rem + len2) + 1 by omega]; exact .bin hp hf hn hl he (ih h2)
  | @large p rem nt w0 cr hp hp1 hf hl hr _ ih =>
    rw [show p + (rem + 2) = (p + 2) + rem by omega] at h2
    rw [show rem + 2 + len2 = (rem + len2) + 2 by omega]; exact .large hp hp1 hf hl hr (ih h2)

public theorem TombWatchSliceOk.nt_le_rem {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem nt : Nat}
    (h : TombWatchSliceOk F_cur cv alen ar wstk lit p rem nt) : nt ≤ rem := by
  induction h <;> omega

public theorem TombWatchSliceOk.eq_zero_of_rem0 {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p nt : Nat}
    (h : TombWatchSliceOk F_cur cv alen ar wstk lit p 0 nt) : nt = 0 := by
  have := h.nt_le_rem; omega

public theorem TombWatchSliceOk.inv_step {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p len nt : Nat} {w0 : BitVec 32}
    (h : TombWatchSliceOk F_cur cv alen ar wstk lit p len nt)
    (hlen : 0 < len) (hget : wstk[p]? = some w0) :
    if (w0 &&& 0x80000000#32) = 0#32 then
      2 ≤ len ∧ ∃ cref : BitVec 32, wstk[p + 1]? = some cref ∧
        cref.toNat < 0x80000000 ∧ cref.toNat ∈ arenaClauseRefs ar alen ∧
        TombWatchSliceOk F_cur cv alen ar wstk lit (p + 2) (len - 2) nt
    else if w0 = 0xFFFFFFFF#32 then
      1 ≤ nt ∧ TombWatchSliceOk F_cur cv alen ar wstk lit (p + 1) (len - 1) (nt - 1)
    else (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
      TombWatchSliceOk F_cur cv alen ar wstk lit (p + 1) (len - 1) nt := by
  cases h with
  | empty => omega
  | tomb hp hrest =>
    have hw := Option.some.inj (hp.symm.trans hget); subst hw
    simp only [tr_tomb_bin_flag, ↓reduceIte]; exact ⟨by omega, by simpa using hrest⟩
  | bin hp hf hn hl he hrest =>
    have hw := Option.some.inj (hp.symm.trans hget); subst hw
    simp only [hf, ↓reduceIte, hn]; exact ⟨hl, he, by simpa using hrest⟩
  | large hp hp1 hf hl hr hrest =>
    have hw := Option.some.inj (hp.symm.trans hget); subst hw
    simp only [hf, ↓reduceIte]; exact ⟨by omega, _, hp1, hl, hr, by simpa using hrest⟩

public theorem TombWatchSliceOk.step_non_large {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {nl q lend nt : Nat} {qw : BitVec 32}
    (hq : q < lend) (hg : wstk[q]? = some qw) (hfl : (qw &&& 0x80000000#32) ≠ 0#32)
    (ht : TombWatchSliceOk F_cur cv alen ar wstk nl q (lend - q) nt) :
    ∃ nt2, TombWatchSliceOk F_cur cv alen ar wstk nl (q + 1) (lend - (q + 1)) nt2 := by
  have hs := ht.inv_step (by omega) hg; simp only [hfl, ↓reduceIte] at hs
  by_cases hq_t : qw = 0xFFFFFFFF#32 <;> simp only [hq_t, ↓reduceIte] at hs
  · exact ⟨nt - 1, by have hs2 := hs.2; rwa [show lend - q - 1 = lend - (q + 1) by omega] at hs2⟩
  · exact ⟨nt, by have hs3 := hs.2.2; rwa [show lend - q - 1 = lend - (q + 1) by omega] at hs3⟩

public theorem tr_arenaWatchLargePairs_succ (wstk : List (BitVec 32)) (p rem : Nat) :
    Spec.Arena.arenaWatchLargePairs wstk p (rem + 1) =
      if (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 then
        match rem with
        | 0 => []
        | rem' + 1 =>
          (wstk[p]?.getD 0#32, wstk[p + 1]?.getD 0#32) ::
            Spec.Arena.arenaWatchLargePairs wstk (p + 2) rem'
      else Spec.Arena.arenaWatchLargePairs wstk (p + 1) rem := by cases rem <;> rfl

public theorem arenaWatchLargePairs_append_tomb {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p len1 len2 nt1 : Nat}
    (h1 : TombWatchSliceOk F_cur cv al ar wstk lit p len1 nt1) :
    Spec.Arena.arenaWatchLargePairs wstk p (len1 + len2) =
      Spec.Arena.arenaWatchLargePairs wstk p len1 ++
        Spec.Arena.arenaWatchLargePairs wstk (p + len1) len2 := by
  induction h1 with
  | empty => simp [Spec.Arena.arenaWatchLargePairs]
  | @tomb p rem nt hp _ ih =>
    rw [show rem + 1 + len2 = (rem + len2) + 1 by omega, tr_arenaWatchLargePairs_succ,
      tr_arenaWatchLargePairs_succ, hp, Option.getD_some]
    simp only [show (0xFFFFFFFF#32 &&& 0x80000000#32 = 0#32) ↔ False by decide, ↓reduceIte]
    rw [ih, show p + 1 + rem = p + (rem + 1) by omega]
  | @bin p rem nt w0 hp hfl _ _ _ _ ih =>
    rw [show rem + 1 + len2 = (rem + len2) + 1 by omega, tr_arenaWatchLargePairs_succ,
      tr_arenaWatchLargePairs_succ, hp, Option.getD_some]
    simp only [hfl, ↓reduceIte]
    rw [ih, show p + 1 + rem = p + (rem + 1) by omega]
  | @large p rem nt w0 cr hp hp1 hfl _ _ _ ih =>
    have he1 : Spec.Arena.arenaWatchLargePairs wstk p (rem + 2 + len2) =
        (w0, cr) :: Spec.Arena.arenaWatchLargePairs wstk (p + 2) (rem + len2) := by
      rw [show rem + 2 + len2 = ((rem + len2) + 1) + 1 by omega, tr_arenaWatchLargePairs_succ]
      simp only [hp, hp1, Option.getD_some, hfl, ↓reduceIte]
    have he2 : Spec.Arena.arenaWatchLargePairs wstk p (rem + 2) =
        (w0, cr) :: Spec.Arena.arenaWatchLargePairs wstk (p + 2) rem := by
      rw [show rem + 2 = (rem + 1) + 1 by omega, tr_arenaWatchLargePairs_succ]
      simp only [hp, hp1, Option.getD_some, hfl, ↓reduceIte]
    rw [he1, he2, ih, List.cons_append, show p + 2 + rem = p + (rem + 2) by omega]

public theorem arenaWatchLargePairs_append_watch {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p len1 len2 : Nat}
    (h1 : WatchSliceOk F_cur cv al ar wstk lit p len1) :
    Spec.Arena.arenaWatchLargePairs wstk p (len1 + len2) =
      Spec.Arena.arenaWatchLargePairs wstk p len1 ++
        Spec.Arena.arenaWatchLargePairs wstk (p + len1) len2 :=
  arenaWatchLargePairs_append_tomb (TombWatchSliceOk.of_watchSlice h1)

/-! ## 4. `CoreWitnessInv` & `ArrSet` Helpers -/

public theorem coreWitnessInv_trail_var_ne_of_vals_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hz : vs.values[l]?.getD 0#8 = 0#8) :
    ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro i hi heq
  rcases (litVar_eq_iff _ _).mp heq with heq1 | heq2
  · have ht := hw.trail_vals_true i hi
    rw [heq1, hz] at ht; cases ht
  · have ht := hw.trail_vals_true i hi
    rw [heq2] at ht
    have hff := (hw.vals_neg_iff l hl).mpr ht
    rw [hz] at hff; cases hff

public theorem coreWitnessInv_trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hz : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat := by
  refine inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    hw.trail_vars_nodup (fun i hi => by have := hw.trail_lits_lt i hi; omega)
    (by omega : l / 2 < h.cur_vars.toNat) ?_
  exact coreWitnessInv_trail_var_ne_of_vals_zero hw hl hz

public theorem coreWitnessInv_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent ≠ 0#64 → h.inconsistent ≠ 0#64) :
    CoreWitnessInv F0 F_cur h' vs :=
  { ext_sound := hcv.symm ▸ hw.ext_sound
    inconsistent_sound := fun hi => hw.inconsistent_sound (hinc hi)
    arena := hcv.symm ▸ hal.symm ▸ hw.arena
    watches := hcv.symm ▸ hal.symm ▸ hwl.symm ▸ hdm.symm ▸ hw.watches
    cur_level_le := hcl.symm ▸ hte.symm ▸ hw.cur_level_le
    trail_lits_lt := hte.symm ▸ hcv.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := hte.symm ▸ hw.trail_vars_nodup
    vals_domain := hcv.symm ▸ hw.vals_domain
    vals_neg_iff := hcv.symm ▸ hw.vals_neg_iff
    trail_vals_true := hte.symm ▸ hw.trail_vals_true
    vals_pos_on_trail := hcv.symm ▸ hte.symm ▸ hw.vals_pos_on_trail
    vals_lvl_le := hcv.symm ▸ hcl.symm ▸ hw.vals_lvl_le
    dec_earliest := hte.symm ▸ hw.dec_earliest
    levels_inhabited := hcl.symm ▸ hte.symm ▸ hw.levels_inhabited
    vals_level0_sound := hcv.symm ▸ hw.vals_level0_sound
    trail_pos_inv := hte.symm ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hcv.symm ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hcl.symm ▸ hte.symm ▸ hw.frame_trail_lt
    frame_trail_mono := hcl.symm ▸ hw.frame_trail_mono
    frame_trail_before_lt := by
      intro L h1 hL i hi
      rw [hcl] at hL
      exact hw.frame_trail_before_lt L h1 hL i hi
    reason_inv := by
      intro idx hidx
      rw [hte] at hidx
      have hri := hw.reason_inv idx hidx
      rw [hcv, hal]
      exact hri
    reason_lit_mem := by
      intro idx hidx
      rw [hte] at hidx
      exact hw.reason_lit_mem idx hidx
    srch_ok := hal.symm ▸ hw.srch_ok }

public theorem coreWitnessInv_congr_arrs {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (hwv : vs'.watch_vec = vs.watch_vec) (har : vs'.arena = vs.arena)
    (hws : vs'.watch_stk = vs.watch_stk) :
    CoreWitnessInv F0 F_cur h vs' :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := har.symm ▸ hw.arena
    watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    cur_level_le := hw.cur_level_le
    trail_lits_lt := htr.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hw.trail_vars_nodup
    vals_domain := hva.symm ▸ hw.vals_domain
    vals_neg_iff := hva.symm ▸ hw.vals_neg_iff
    trail_vals_true := hva.symm ▸ htr.symm ▸ hw.trail_vals_true
    vals_pos_on_trail := hva.symm ▸ hlv.symm ▸ htr.symm ▸ hw.vals_pos_on_trail
    vals_lvl_le := hva.symm ▸ hlv.symm ▸ hw.vals_lvl_le
    dec_earliest := hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hw.dec_earliest
    levels_inhabited := hlv.symm ▸ htr.symm ▸ hw.levels_inhabited
    vals_level0_sound := hva.symm ▸ hlv.symm ▸ hw.vals_level0_sound
    trail_pos_inv := htp.symm ▸ htr.symm ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hva.symm ▸ hlv.symm ▸ hrs.symm ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft.symm ▸ hw.frame_trail_lt
    frame_trail_mono := hft.symm ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft.symm ▸ hlv.symm ▸ htr.symm ▸ hw.frame_trail_before_lt
    reason_inv := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hva.symm ▸ hw.reason_inv
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem
    srch_ok := har.symm ▸ hw.srch_ok }

public theorem arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)} (hl : ArrLensOk h as vs)
    (hlen : xs.length = (vs a).length) : ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba; rw [ArrVals.get_set_self, hlen]; exact hl b hb
  · rw [ArrVals.get_set_ne vs hba]; exact hl b hb

export LeanQbe.T.Examples.Kissat.Proofs.Lib (arrLensOk_congr_hdr)

public theorem denseHdrBounds_congr_watch {h h' : FullHdr} (hb : DenseHdrBounds h)
    (hc : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hte : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated) :
    DenseHdrBounds h' := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  exact
    { max_vars_lt := by rw [hmv]; exact hb.max_vars_lt
      arena_cap_lt := by rw [hac]; exact hb.arena_cap_lt
      wcap_lt := by rw [hwc]; exact hb.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact hb.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hb.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hb.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hb.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hb.propagated_le }

public theorem denseHdrBounds_of_wlen {h : FullHdr} (hb : DenseHdrBounds h)
    {wl' : BitVec 64} (hwl : wl'.toNat ≤ h.wcap.toNat) :
    DenseHdrBounds (h.set_wlen wl') :=
  { max_vars_lt := hb.max_vars_lt
    arena_cap_lt := hb.arena_cap_lt
    wcap_lt := hb.wcap_lt
    cur_vars_le := hb.cur_vars_le
    arena_len_le := hb.arena_len_le
    wlen_le := hwl
    trail_end_le := hb.trail_end_le
    propagated_le := hb.propagated_le }

/-- Active `5` arrays touched directly by `kissat_transitive_reduce_literal`. -/
@[expose] public def transLitActiveArrs : List ArrayFieldTag :=
  [.values, .flags, .trail, .watch_vec, .watch_stk]

/-- Remaining `13` arrays in `transLitArrs` untouched by the C body of
`kissat_transitive_reduce_literal`. -/
@[expose] public def transLitRestArrs : List ArrayFieldTag :=
  transLitArrs.filter (· ∉ transLitActiveArrs)

/-- Additional `7` arrays in `transReductionArrs` beyond `transLitArrs`. -/
@[expose] public def transRedExtraArrs : List ArrayFieldTag :=
  [.arena, .wsort, .work_stk1, .work_stk2, .glue_used, .delayed, .scratch_buf]

public theorem transLitActiveArrs_subset : transLitActiveArrs ⊆ transLitArrs := by decide
public theorem transLitActiveArrs_nodup : transLitActiveArrs.Nodup := by decide
public theorem transLitRestArrs_nodup : transLitRestArrs.Nodup :=
  transLitArrs_nodup.filter _

public theorem arrSet_transLit_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h transLitArrs vs =
      (array (t := i8) h.values vs.values ⋆
       array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.trail vs.trail ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆
       ArrSet h transLitRestArrs vs) := by
  rw [ArrSet.carve transLitActiveArrs transLitActiveArrs_subset transLitArrs_nodup
    transLitActiveArrs_nodup]
  change (ArrSet h [.values, .flags, .trail, .watch_vec, .watch_stk] vs ⋆
    ArrSet h transLitRestArrs vs) = _
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem arrSet_transReduction_eq_lit_extra (h : FullHdr) (vs : ArrVals) :
    ArrSet h transReductionArrs vs =
      (ArrSet h transLitArrs vs ⋆ ArrSet h transRedExtraArrs vs) :=
  ArrSet.append h transLitArrs transRedExtraArrs vs

public theorem arrSet_transRedExtra_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h transRedExtraArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.wsort vs.wsort ⋆
       array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i32) h.work_stk2 vs.work_stk2 ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆
       array (t := i32) h.delayed vs.delayed ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [transRedExtraArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem arrSet_transRed_split_sort (h : FullHdr) (vs : ArrVals) :
    ArrSet h transReductionArrs vs =
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i32) h.work_stk2 vs.work_stk2 ⋆
       array (t := i32) h.flags vs.flags ⋆
       array64 h.score vs.score ⋆
       array (t := i32) h.q_stamp vs.q_stamp ⋆
       ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) vs) := by
  rw [ArrSet.carve transSortArrs transSortArrs_subset_transReductionArrs
    transReductionArrs_nodup transSortArrs_nodup]
  change (ArrSet h [.work_stk1, .work_stk2, .flags, .score, .q_stamp] vs ⋆
    ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) vs) = _
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

/-! ## 5. Context-Parameterized Extern Callee Specifications -/

/-- Mutable header fields touched by `kissat_transitive_reduce_literal`. -/
@[expose] public def TransLitHdrStep (h h' : FullHdr) : Prop :=
  h' = ((((h.set_wusable h'.wusable).set_num_binary h'.num_binary).set_ant_sz
    h'.ant_sz).set_trans_cnt h'.trans_cnt).set_search_ticks h'.search_ticks

/-- Mutable header fields touched across `kissat_transitive_reduction` (includes `probing`). -/
@[expose] public def TransRedHdrStep (h h' : FullHdr) : Prop :=
  h' = (((((h.set_wusable h'.wusable).set_num_binary h'.num_binary).set_ant_sz
    h'.ant_sz).set_trans_cnt h'.trans_cnt).set_search_ticks h'.search_ticks).set_probing
    h'.probing

public theorem transRedHdrStep_of_transLit {h h' : FullHdr} (hs : TransLitHdrStep h h') :
    TransRedHdrStep h h' := by
  have hp : h'.probing = h.probing := by rw [hs]; rfl
  rw [TransRedHdrStep, hs]
  cases h
  simp only [FullHdr.set_wusable, FullHdr.set_num_binary, FullHdr.set_ant_sz,
    FullHdr.set_trans_cnt, FullHdr.set_search_ticks, FullHdr.set_probing] at hp ⊢

public theorem transLitHdrStep_cfgEq {h h' : FullHdr} (hs : TransLitHdrStep h h') :
    h.CfgEq h' := by
  rw [hs]; rfl

public theorem transRedHdrStep_cfgEq {h h' : FullHdr} (hs : TransRedHdrStep h h') :
    h.CfgEq h' := by
  rw [hs]; rfl

public theorem denseHdrBounds_of_transLitHdrStep {h h' : FullHdr}
    (hs : TransLitHdrStep h h') (hb : DenseHdrBounds h) : DenseHdrBounds h' := by
  rw [hs]
  exact
    { max_vars_lt := hb.max_vars_lt
      arena_cap_lt := hb.arena_cap_lt
      wcap_lt := hb.wcap_lt
      cur_vars_le := hb.cur_vars_le
      arena_len_le := hb.arena_len_le
      wlen_le := hb.wlen_le
      trail_end_le := hb.trail_end_le
      propagated_le := hb.propagated_le }

public theorem denseHdrBounds_of_transRedHdrStep {h h' : FullHdr}
    (hs : TransRedHdrStep h h') (hb : DenseHdrBounds h) : DenseHdrBounds h' := by
  rw [hs]
  exact
    { max_vars_lt := hb.max_vars_lt
      arena_cap_lt := hb.arena_cap_lt
      wcap_lt := hb.wcap_lt
      cur_vars_le := hb.cur_vars_le
      arena_len_le := hb.arena_len_le
      wlen_le := hb.wlen_le
      trail_end_le := hb.trail_end_le
      propagated_le := hb.propagated_le }

public theorem transLitFrame_of_hdrStep {h h' : FullHdr}
    (hs : TransLitHdrStep h h') (hdm : h.dense_mode = 0#64) (hl0 : h.cur_level = 0#64) :
    TransLitFrame h h' := by
  rw [hs]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hdm, hl0⟩

public theorem transLitHdrStep_addTicksHdr (h : FullHdr) (ticks : BitVec 64) :
    TransLitHdrStep h (Spec.Tiers.addTicksHdr h ticks) := by
  unfold Spec.Tiers.addTicksHdr
  split
  · rw [TransLitHdrStep]; cases h; rfl
  · rw [TransLitHdrStep]; cases h; rfl

public theorem m6Geom_addTicksExt {hp sw probing stable ticks : BitVec 64}
    {ext : List (BitVec 64)} (hm6 : M6Geom hp ext) :
    M6Geom hp (Spec.Tiers.addTicksExt sw probing stable ext ticks) := by
  dsimp only [Spec.Tiers.addTicksExt, Spec.Tiers.m6Ensure]
  split
  · exact hm6.set _ _
  · refine ⟨hm6.cfg, ?_⟩
    rw [List.length_set]
    unfold Spec.Tiers.m6InitExt
    simp only [List.length_set, List.length_replicate]
    rfl

public theorem m6ExtW2aRel_addTicksExt (sw probing stable : BitVec 64) (ext : List (BitVec 64))
    (ticks : BitVec 64) :
    M6ExtW2aRel ext (Spec.Tiers.addTicksExt sw probing stable ext ticks) := by
  intro hi
  have hidx_gt : 8 ≤ Spec.Tiers.addTicksIdx probing stable := by
    unfold Spec.Tiers.addTicksIdx Spec.Config.m6WWmBase Spec.Tiers.m6WmProbingTicks
      Spec.Tiers.m6WmStableTicks Spec.Tiers.m6WmFocusedTicks
    split
    · omega
    · split <;> omega
  have hidx_lt : Spec.Tiers.addTicksIdx probing stable < 288 := by
    unfold Spec.Tiers.addTicksIdx Spec.Config.m6WWmBase Spec.Tiers.m6WmProbingTicks
      Spec.Tiers.m6WmStableTicks Spec.Tiers.m6WmFocusedTicks
    split
    · omega
    · split <;> omega
  have hm : Spec.Tiers.m6Ensure sw ext = ext := by
    unfold Spec.Tiers.m6Ensure
    simp only [hi.2, ↓reduceIte]
  unfold Spec.Tiers.addTicksExt
  rw [hm]
  refine ⟨⟨by rw [List.length_set]; exact hi.1,
      by rw [List.getElem?_set_ne (by omega)]; exact hi.2⟩,
    fun k hk1 hk8 => List.getElem?_set_ne (by omega)⟩

public theorem watchSliceOk_ne_sentinel {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p len : Nat} {w0 : BitVec 32}
    (h : WatchSliceOk F_cur cv alen ar wstk lit p len) (hlen : 0 < len)
    (hget : wstk[p]? = some w0) : w0 ≠ 0xFFFFFFFF#32 := by
  cases h with
  | empty => omega
  | bin hp _ hne _ _ _ => exact (Option.some.inj (hp.symm.trans hget)) ▸ hne
  | large hp _ hf _ _ _ =>
    rw [← Option.some.inj (hp.symm.trans hget)]
    intro heq; rw [heq] at hf; exact absurd hf (by decide)

public theorem flushTrailArrs_subset_transReductionArrs :
    Spec.PropSearch.flushTrailArrs ⊆ transReductionArrs := by
  decide

/-- Context-invariant closure laws for `kissat_transitive_reduce_literal`. -/
public structure TransLitCtxOk
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Prop where
  hdr_step : ∀ {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {R_ctx : Mem 64 → Prop},
    TransLitHdrStep h h' → Ctx hp h vs R_ctx → Ctx hp h' vs R_ctx
  set_flags : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {fl' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    fl'.length = vs.flags.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .flags fl') R_ctx
  set_trail : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {trl' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    trl'.length = vs.trail.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .trail trl') R_ctx
  set_watch_vec : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {wv' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    wv'.length = vs.watch_vec.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .watch_vec wv') R_ctx
  set_watch_stk : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {ws' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    ws'.length = vs.watch_stk.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .watch_stk ws') R_ctx

/-- Context-invariant closure laws for `kissat_transitive_reduction`. -/
public structure TransRedCtxOk
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Prop where
  hdr_step : ∀ {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {R_ctx : Mem 64 → Prop},
    TransRedHdrStep h h' → Ctx hp h vs R_ctx → Ctx hp h' vs R_ctx
  set_flags : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {fl' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    fl'.length = vs.flags.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .flags fl') R_ctx
  set_trail : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {trl' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    trl'.length = vs.trail.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .trail trl') R_ctx
  set_watch_vec : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {wv' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    wv'.length = vs.watch_vec.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .watch_vec wv') R_ctx
  set_watch_stk : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {ws' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    ws'.length = vs.watch_stk.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .watch_stk ws') R_ctx
  set_work_stk1 : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {ws1' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    ws1'.length = vs.work_stk1.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .work_stk1 ws1') R_ctx
  set_work_stk2 : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {ws2' : List (BitVec 32)}
      {R_ctx : Mem 64 → Prop},
    ws2'.length = vs.work_stk2.length → Ctx hp h vs R_ctx → Ctx hp h (vs.set .work_stk2 ws2') R_ctx
  flush_step : ∀ {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {R_ctx : Mem 64 → Prop},
    Spec.PropSearch.FlushTrailHdrPres h h' →
    (∀ a, a ∉ Spec.PropSearch.flushTrailArrs → vs' a = vs a) →
    ArrLensOk h' Spec.PropSearch.flushTrailArrs vs' →
    Ctx hp h vs R_ctx → Ctx hp h' vs' R_ctx

/-- Empty context predicate for standalone `Spec.Transitive` instantiations. -/
@[expose] public def EmpCtx (_ : BitVec 64) (_ : FullHdr) (_ : ArrVals)
    (R_ctx : Mem 64 → Prop) : Prop :=
  R_ctx = emp

public theorem transLitCtxOk_emp : TransLitCtxOk EmpCtx :=
  { hdr_step := fun _ h => h
    set_flags := fun _ h => h
    set_trail := fun _ h => h
    set_watch_vec := fun _ h => h
    set_watch_stk := fun _ h => h }

public theorem transRedCtxOk_emp : TransRedCtxOk EmpCtx :=
  { hdr_step := fun _ h => h
    set_flags := fun _ h => h
    set_trail := fun _ h => h
    set_watch_vec := fun _ h => h
    set_watch_stk := fun _ h => h
    set_work_stk1 := fun _ h => h
    set_work_stk2 := fun _ h => h
    flush_step := fun _ _ _ h => h }

/-- Lift a `TransReduction` context invariant into a `TransReduceLiteral` context invariant by
carrying `ArrSet h transRedExtraArrs vs` inside `R_lit`. -/
@[expose] public def liftTransLitCtx
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) :
    BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop :=
  fun hp h vs_lit R_lit =>
    ∃ (vs_full : ArrVals) (R_red : Mem 64 → Prop),
      (∀ a ∈ transLitArrs, vs_full a = vs_lit a) ∧
      ArrLensOk h transRedExtraArrs vs_full ∧
      Ctx hp h vs_full R_red ∧
      R_lit = (ArrSet h transRedExtraArrs vs_full ⋆ R_red)

private theorem liftTransLitCtx_set
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (a : ArrayFieldTag) (ha_in : a ∈ transLitArrs) (ha_not : a ∉ transRedExtraArrs)
    (hset : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {xs : List (Val a.elemTy)}
        {R_ctx : Mem 64 → Prop},
      xs.length = (vs a).length → Ctx hp h vs R_ctx → Ctx hp h (vs.set a xs) R_ctx) :
    ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {xs : List (Val a.elemTy)}
        {R_lit : Mem 64 → Prop},
      xs.length = (vs a).length → liftTransLitCtx Ctx hp h vs R_lit →
      liftTransLitCtx Ctx hp h (vs.set a xs) R_lit := by
  rintro hp h vs xs R_lit hxs ⟨vs_f, R_r, hagr, hlens, hcx, rfl⟩
  have hxs_f : xs.length = (vs_f a).length := by
    change xs.length = (vs_f.get a).length
    change xs.length = (vs.get a).length at hxs
    rw [hxs, hagr a ha_in]
  refine ⟨vs_f.set a xs, R_r, fun b hb => ?_, ?_, hset hxs_f hcx, ?_⟩
  · by_cases hba : b = a
    · subst hba; rw [ArrVals.get_set_self, ArrVals.get_set_self]
    · rw [ArrVals.get_set_ne vs_f hba, ArrVals.get_set_ne vs hba]
      exact hagr b hb
  · intro b hb
    have hne : b ≠ a := fun heq => ha_not (heq ▸ hb)
    change ((vs_f.set a xs) b).length = expectedArrLen h b
    rw [ArrVals.get_set_ne vs_f hne xs]
    exact hlens b hb
  · rw [ArrSet.set_of_not_mem (h := h) (as := transRedExtraArrs) (vs := vs_f) (a := a)
      ha_not xs]

public theorem liftTransLitCtx_ok
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (hCtx : TransRedCtxOk Ctx) : TransLitCtxOk (liftTransLitCtx Ctx) := by
  refine
    { hdr_step := ?_
      set_flags := liftTransLitCtx_set .flags (by decide) (by decide)
        (fun h1 h2 => hCtx.set_flags h1 h2)
      set_trail := liftTransLitCtx_set .trail (by decide) (by decide)
        (fun h1 h2 => hCtx.set_trail h1 h2)
      set_watch_vec := liftTransLitCtx_set .watch_vec (by decide) (by decide)
        (fun h1 h2 => hCtx.set_watch_vec h1 h2)
      set_watch_stk := liftTransLitCtx_set .watch_stk (by decide) (by decide)
        (fun h1 h2 => hCtx.set_watch_stk h1 h2) }
  rintro hp h h' vs R_lit hstep ⟨vs_f, R_r, hagr, hlens, hcx, rfl⟩
  have hc : h.CfgEq h' := transLitHdrStep_cfgEq hstep
  refine ⟨vs_f, R_r, hagr, arrLensOk_congr_hdr hc hlens,
    hCtx.hdr_step (transRedHdrStep_of_transLit hstep) hcx, ?_⟩
  rw [ArrSet.congr_hdr hc]

/-- Context-parameterized small-footprint spec for `kissat_remove_binary_watch`. -/
@[expose] public def removeBinWatchCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) :
    Spec [i64, i32, i32] [] :=
  fun (hp, lit, _other, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R_ctx R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h transLitArrs vs ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ h.wlen.toNat) ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64)
        (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' transLitArrs vs' →
        (lit.toNat < 2 * h.cur_vars.toNat →
          watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
          watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat) →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchOff wvec' l = watchOff vs.watch_vec l ∧
          watchSize wvec' l = watchSize vs.watch_vec l) →
        (∀ idx < h.wcap.toNat,
          (lit.toNat < 2 * h.cur_vars.toNat →
            idx < watchOff vs.watch_vec lit.toNat ∨
            watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
          wstk'[idx]? = vs.watch_stk[idx]?) →
        (∀ F_cur,
          WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk lit.toNat
            (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
          WatchSliceOk F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena wstk' lit.toNat
            (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
        (WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
          WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk') →
        (∀ F_cur,
          WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk lit.toNat
            (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
          (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
              (watchSize wvec' lit.toNat)).Sublist
            (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
              (watchSize vs.watch_vec lit.toNat))) →
        Ctx hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ ArrSet h' transLitArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q () m'

/-- Context-parameterized small-footprint spec for `kissat_assign_unit`. -/
@[expose] public def assignUnitCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R_ctx R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h transLitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧ h.dense_mode = 0#64 ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        TransLitFrame h h' → vs'.arena = vs.arena →
        DenseHdrBounds h' → ArrLensOk h' transLitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        (lit.toNat < 2 * h.cur_vars.toNat → ok = false → F0.Unsat) →
        Ctx hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ ArrSet h' transLitArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q (ok, ()) m'

/-- Context-parameterized `Spec.Transitive.transitiveReduceLiteralSpec`. -/
@[expose] public def transitiveReduceLiteralCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) :
    Spec [i64, i32, .bool] [.bool] :=
  fun (hp, src, _stop_early, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R_ctx R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ArrLensOk h transLitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      src.toNat < 2 * h.cur_vars.toNat ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        TransLitFrame h h' → vs'.arena = vs.arena →
        DenseHdrBounds h' → ArrLensOk h' transLitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        (ok = false → F0.Unsat) →
        Ctx hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' transLitArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q (ok, ()) m'

/-- Context-parameterized small-footprint spec for `kissat_backtrack(h, 0)`. -/
@[expose] public def backtrackCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R_ctx R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h transReductionArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      h.dense_mode = 0#64 ∧ target_lvl = 0#64 ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        TransReductionFrame h h' → vs'.arena = vs.arena →
        vs'.work_stk1 = vs.work_stk1 → vs'.flags = vs.flags →
        h'.fuel = h.fuel → DenseHdrBounds h' → ArrLensOk h' transReductionArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        Ctx hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ ArrSet h' transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q () m'

/-- Context-parameterized small-footprint spec for `kissat_prioritize_binaries`. -/
@[expose] public def prioritizeBinariesCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R_ctx R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h transReductionArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (ok : Bool) (vs' : ArrVals) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        vs'.arena = vs.arena → vs'.values = vs.values →
        vs'.flags = vs.flags → vs'.work_stk1 = vs.work_stk1 →
        ArrLensOk h transReductionArrs vs' → CoreWitnessInv F0 F_cur h vs' →
        (h.oom = 0#64 → DenseWatchLargeOk h vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        Ctx hp h vs' R_ctx' →
        (Eq (h.At hp) ⋆ ArrSet h transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q (ok, ()) m'

/-- Context-parameterized small-footprint spec with `DenseM6CapBounds` for
`kissat_prioritize_binaries`. -/
@[expose] public def prioritizeBinariesCapCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R_ctx R : Mem 64 → Prop),
      DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h transReductionArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (ok : Bool) (vs' : ArrVals) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        vs'.arena = vs.arena → vs'.values = vs.values →
        vs'.flags = vs.flags → vs'.work_stk1 = vs.work_stk1 →
        ArrLensOk h transReductionArrs vs' → CoreWitnessInv F0 F_cur h vs' →
        (h.oom = 0#64 → DenseWatchLargeOk h vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        Ctx hp h vs' R_ctx' →
        (Eq (h.At hp) ⋆ ArrSet h transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q (ok, ()) m'

/-- Relation- and context-parameterized small-footprint spec for `kissat_search_propagate`. -/
@[expose] public def searchPropagateRelCtxSpec
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R_ctx R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h transReductionArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧ h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧ Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → TransReductionFrame h h' →
        DenseHdrBounds h' → ArrLensOk h' transReductionArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        vs'.work_stk1 = vs.work_stk1 →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → (r = 1#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        Ctx hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q (r, ()) m'

/-- Strict relation- and context-parameterized small-footprint spec for `kissat_search_propagate`
requiring `ArenaVarsNodup`. -/
@[expose] public def searchPropagateStrictRelCtxSpec
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R_ctx R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h transReductionArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧ Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → TransReductionFrame h h' →
        DenseHdrBounds h' → ArrLensOk h' transReductionArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        vs'.work_stk1 = vs.work_stk1 →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → (r = 1#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        Ctx hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q (r, ()) m'

/-- Context-parameterized small-footprint spec for `kissat_search_propagate`. -/
@[expose] public def searchPropagateCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  searchPropagateStrictRelCtxSpec M6ExtW2aRel Ctx

/-- Context-parameterized small-footprint spec for `kissat_defrag_vectors`. -/
@[expose] public def defragVectorsCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R_ctx R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h transReductionArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        TransReductionFrame h h' → vs'.arena = vs.arena →
        DenseHdrBounds h' → ArrLensOk h' transReductionArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        Ctx hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ ArrSet h' transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q () m'

/-- Context-parameterized small-footprint spec for `kissat_transitive_sort_candidates`. -/
@[expose] public def transitiveSortCandidatesCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [] :=
  fun (hp, n, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R_ctx R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h transReductionArrs vs ∧
      (∃ F0 F_cur, CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs)) ∧
      n.toNat ≤ h.cur_vars.toNat ∧
      (∀ i < n.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = vs.work_stk1.length →
        ws2'.length = vs.work_stk2.length →
        (∀ i < n.toNat, (ws1'[i]?.getD 0#32).toNat < h.cur_vars.toNat) →
        Ctx hp h ((vs.set .work_stk1 ws1').set .work_stk2 ws2') R_ctx →
        (Eq (h.At hp) ⋆ ArrSet h transReductionArrs ((vs.set .work_stk1 ws1').set .work_stk2 ws2') ⋆
          R_ctx ⋆ R) m' →
        Q () m'

/-- Minimal loop-preserved header frame needed inside `kissat_transitive_reduction`. -/
public structure TransRedLoopBase (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  dense_mode : h'.dense_mode = 0#64
  cur_level_zero : h'.cur_level = 0#64
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat

public theorem TransRedLoopBase.trans {h₁ h₂ h₃ : FullHdr}
    (h12 : TransRedLoopBase h₁ h₂) (h23 : TransRedLoopBase h₂ h₃) :
    TransRedLoopBase h₁ h₃ :=
  ⟨h12.cfg.trans h23.cfg, h23.cur_vars.trans h12.cur_vars, h23.dense_mode,
    h23.cur_level_zero, Nat.le_trans h23.fuel_le h12.fuel_le⟩

public theorem TransRedLoopBase.of_transReductionFrame {h h' : FullHdr}
    (hf : TransReductionFrame h h') : TransRedLoopBase h h' :=
  ⟨hf.hdr.cfg, hf.hdr.cur_vars, hf.dense_mode, hf.cur_level_zero, hf.fuel_le⟩

public theorem TransRedLoopBase.of_transLitFrame {h h' : FullHdr}
    (hf : TransLitFrame h h') : TransRedLoopBase h h' :=
  ⟨hf.hdr.cfg, hf.hdr.cur_vars, hf.dense_mode, hf.cur_level_zero, hf.fuel ▸ Nat.le_refl _⟩

/-- Mode-parameterized `liftTransLitCtxAt` (`ar_opt = none` drops `.arena` pinning on input for
legacy `fullTransLitM6Spec`; `ar_opt = some ar` pins `vs_full.arena = ar`). -/
@[expose] public def liftTransLitModeCtx
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (ar_opt : Option (List (BitVec 32))) (ws1_ref : List (BitVec 32))
    (gu_ref : Option (BitVec 32)) :
    BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop :=
  fun hp h vs_lit R_lit =>
    ∃ (vs_full : ArrVals) (R_red : Mem 64 → Prop),
      (∀ a ∈ transLitArrs, vs_full a = vs_lit a) ∧
      (∀ ar, ar_opt = some ar → vs_full.arena = ar) ∧
      vs_full.work_stk1 = ws1_ref ∧
      vs_full.glue_used[23]? = gu_ref ∧
      ArrLensOk h transRedExtraArrs vs_full ∧
      Ctx hp h vs_full R_red ∧
      R_lit = (ArrSet h transRedExtraArrs vs_full ⋆ R_red)

/-- Mode-parameterized spec for `kissat_transitive_reduce_literal` calls inside
`kissat_transitive_reduction`. -/
@[expose] public def transitiveReduceLiteralModeCtxSpec (strict : Bool)
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) (vs_ref : ArrVals) :
    Spec [i64, i32, .bool] [.bool] :=
  fun (hp, src, _stop_early, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R_ctx R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ArrLensOk h transLitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      src.toNat < 2 * h.cur_vars.toNat ∧
      vs.arena = vs_ref.arena ∧
      liftTransLitModeCtx Ctx (some vs_ref.arena) vs_ref.work_stk1 vs_ref.glue_used[23]?
        hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (vs_ar' : List (BitVec 32)) (F_cur' : List (List Nat))
        (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        TransRedLoopBase h h' →
        (strict = true → TransLitFrame h h' ∧ vs_ar' = vs.arena ∧ F_cur' = F_cur) →
        DenseHdrBounds h' → ArrLensOk h' transLitArrs vs' →
        CoreWitnessInv F0 F_cur' h' (vs'.set .arena vs_ar') →
        DenseWatchLargeOk h' (vs'.set .arena vs_ar') →
        ArenaVarsNodup h'.arena_len.toNat vs_ar' →
        (ok = false → F0.Unsat) →
        liftTransLitModeCtx Ctx (some vs_ar') vs_ref.work_stk1 vs_ref.glue_used[23]?
          hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' transLitArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q (ok, ()) m'

/-- Context-parameterized `Spec.Transitive.transitiveReductionSpec`. -/
@[expose] public def transitiveReductionCtxSpec
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R_ctx R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h transReductionArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        TransReductionFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' transReductionArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        Ctx hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q (r, ()) m'

/-- Mode-parameterized spec for `kissat_transitive_reduction` (`strict = false` for legacy
`fullTransitiveM6Spec` calls in `Proof.Transitive.Cert`). -/
@[expose] public def transitiveReductionModeCtxSpec (strict : Bool)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R_ctx R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h transReductionArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      Ctx hp h vs R_ctx ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (F_cur' : List (List Nat)) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        TransRedLoopBase h h' → h'.probing = h.probing →
        (strict = true → TransReductionFrame h h' ∧
          ArenaPermEq h.arena_len.toNat vs.arena vs'.arena ∧ F_cur' = F_cur) →
        DenseHdrBounds h' → ArrLensOk h' transReductionArrs vs' →
        CoreWitnessInv F0 F_cur' h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        Ctx hp h' vs' R_ctx' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
