/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Shared Pure Helpers & Invariants for `Proofs.Backbone` (`Proofs.Backbone.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Provides:
1. Pure `BitVec`, list-indexing, pigeonhole, and CNF resolution helpers.
2. Candidate scheduling sum bounds (`bbPrio`, `bbUnprio`, `bbSumTo`).
3. `BbWatchSliceOk` / `BbWatchesOk` / `BbTrailInv` / `BackboneProbeSeg` invariant lemmas and
   bridges to `CoreWitnessInv` and `BbRoundTrailOk`.
4. `ArrSet` nodup/carving and `ArrLensOk` helpers for `Backbone` footprints.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open LeanQbe.T.Examples.Kissat.Ref

public theorem BbRoundTrailOk.lvl_zero {F_cur : List (List Nat)} {cur_vars te : Nat}
    {vals : List (BitVec 8)} {lvl trl : List (BitVec 32)}
    (ht : BbRoundTrailOk F_cur cur_vars te vals lvl trl)
    (i : Nat) (hi : i < te) :
    (lvl[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 :=
  ht.vals_lvl_zero _ (ht.trl_lits_lt i hi) (ht.trail_vals_true i hi)

public theorem BbRoundTrailOk.level0_sound {F_cur : List (List Nat)} {cur_vars te : Nat}
    {vals : List (BitVec 8)} {lvl trl : List (BitVec 32)}
    (ht : BbRoundTrailOk F_cur cur_vars te vals lvl trl)
    (i : Nat) (hi : i < te) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(trl[i]?.getD 0#32).toNat]) :=
  ht.vals_level0_sound _ (ht.trl_lits_lt i hi) (ht.trail_vals_true i hi)

end LeanQbe.T.Examples.Kissat.Spec.Backbone

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure `BitVec`, Arithmetic & List Helpers -/

public theorem var_ne_xor {x y : Nat} (h : x / 2 ≠ y / 2) :
    x ≠ y ∧ x ≠ y ^^^ 1 ∧ x ^^^ 1 ≠ y ∧ x ^^^ 1 ≠ y ^^^ 1 :=
  ⟨fun e => h (by rw [e]), fun e => h (by rw [e, nat_xor1_div2]),
   fun e => h (by rw [← e, nat_xor1_div2]),
   fun e => h (by have := congrArg (· / 2) e; simpa only [nat_xor1_div2] using this)⟩

public theorem bv64_shl1_nat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by grind

public theorem bv64_shl1_sext {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat := by grind

public theorem bv64_shl1_sext_tr {x : BitVec 64} {n : Nat} (hx : x.toNat < n)
    (hn : 2 * n < 2 ^ 32) :
    ((x <<< BitVec.signExtend 64 1#32).truncate 32).toNat < 2 * n := by
  have _ := hn; grind

public theorem bv64_shl1_or1_setWidth32 {x : BitVec 64} (hx : 2 * x.toNat + 1 < 2 ^ 32) :
    ((x <<< (1 : Nat)) ||| 1#64).setWidth 32 = BitVec.ofNat 32 (2 * x.toNat + 1) := by
  have hor : (2 * x.toNat) ||| 1 = 2 * x.toNat + 1 := Nat.eq_of_testBit_eq fun i => by
    cases i <;> simp [Nat.testBit_succ]; grind
  grind [BitVec.eq_of_toNat_eq]

public theorem bv64_shl1_sext_or1_tr {x : BitVec 64} {n : Nat} (hx : x.toNat < n)
    (hn : 2 * n < 2 ^ 32) :
    (((x <<< BitVec.signExtend 64 1#32) ||| 1#64).truncate 32).toNat < 2 * n := by
  have h1 := bv64_shl1_or1_setWidth32 (x := x) (by omega)
  grind

public theorem bv8_zext32_eq0 : ∀ x : BitVec 8, x.setWidth 32 = 0#32 ↔ x = 0#8 := by decide

public theorem bv8_sext32_eq0 : ∀ x : BitVec 8, x.signExtend 32 = 0#32 ↔ x = 0#8 := by decide

public theorem bv8_dom_slt0 {x : BitVec 8} (hd : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8) :
    (x.signExtend 32).slt 0#32 = true ↔ x = 0xFF#8 := by
  rcases hd with rfl | rfl | rfl <;> decide

public theorem bv8_dom_sgt0 {x : BitVec 8} (hd : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8) :
    (0#32).slt (x.signExtend 32) = true ↔ x = 1#8 := by
  rcases hd with rfl | rfl | rfl <;> decide

public theorem bv8_dom_sge0 {x : BitVec 8} (hd : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8) :
    (x.signExtend 32).slt 0#32 = false ↔ x = 0#8 ∨ x = 1#8 := by
  rcases hd with rfl | rfl | rfl <;> decide

public theorem bv32_mask7f_or_bin (x : BitVec 32) :
    (((x &&& pwLitMask) ||| pwBinFlag) &&& pwBinFlag) ≠ 0#32 ∧
    (((x &&& pwLitMask) ||| pwBinFlag) &&& pwLitMask) = (x &&& pwLitMask) := by
  grind [pwBinFlag, pwLitMask]

public theorem bv32_mask7f_eq_of_lt {x : BitVec 32} (h : x.toNat < 2 ^ 31) :
    (x &&& pwLitMask).toNat = x.toNat :=
  Common.bv32_and_7fffffff_toNat_of_lt h

public theorem bv64_ucnt_pack (ucnt : BitVec 64) (incons : Bool) (hlt : ucnt.toNat < 2 ^ 63) :
    let w : BitVec 64 := ucnt ||| (if incons then 0x8000000000000000#64 else 0#64)
    ((w &&& 0x8000000000000000#64) ≠ 0#64 ↔ incons = true) ∧
    (w &&& 0x7FFFFFFFFFFFFFFF#64) = ucnt := by
  intro w
  have hu0 : (ucnt &&& 0x8000000000000000#64) = 0#64 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    have := Nat.testBit_lt_two_pow (x := ucnt.toNat) (i := 63) hlt
    grind [BitVec.getElem_eq_testBit_toNat,
      show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 from rfl]
  have hum : (ucnt &&& 0x7FFFFFFFFFFFFFFF#64) = ucnt := by
    apply BitVec.eq_of_toNat_eq
    grind [show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  cases incons <;> grind [BitVec.and_or_distrib_right,
    show (0x8000000000000000#64 &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 by decide]

public theorem getD_set2_ne {α : Type} {xs : List α} {a b i : Nat} {x y d : α}
    (ha : i ≠ a) (hb : i ≠ b) : ((xs.set a x).set b y)[i]?.getD d = xs[i]?.getD d := by
  rw [List.getElem?_set_ne hb.symm, List.getElem?_set_ne ha.symm]

public theorem pigeonhole_le : ∀ n m (f : Nat → Nat), (∀ i < m, f i < n) →
    (∀ i j, i < m → j < m → f i = f j → i = j) → m ≤ n
  | 0, 0, _, _, _ => Nat.le_refl 0
  | 0, m + 1, f, hlt, _ => absurd (hlt 0 (Nat.zero_lt_succ m)) (Nat.not_lt_zero _)
  | n + 1, m, f, hlt, hinj => by
    by_cases hex : ∃ k < m, f k = n
    · obtain ⟨k, hk, hfk⟩ := hex
      let g : Nat → Nat := fun i => if i < k then f i else f (i + 1)
      have hle := pigeonhole_le n (m - 1) g
        (fun i hi => by
          dsimp only [g]; split
          · rename_i h1; have := hlt i (by omega)
            have hne : f i ≠ n := fun h => by
              have := hinj i k (by omega) hk (h.trans hfk.symm); omega
            omega
          · rename_i h1; have := hlt (i + 1) (by omega)
            have hne : f (i + 1) ≠ n := fun h => by
              have := hinj (i + 1) k (by omega) hk (h.trans hfk.symm); omega
            omega)
        (fun i j hi hj heq => by
          dsimp only [g] at heq; split at heq <;> split at heq
          · exact hinj i j (by omega) (by omega) heq
          · have := hinj i (j + 1) (by omega) (by omega) heq; omega
          · have := hinj (i + 1) j (by omega) (by omega) heq; omega
          · have := hinj (i + 1) (j + 1) (by omega) (by omega) heq; omega)
      omega
    · have hlt' : ∀ i < m, f i < n := fun i hi => by
        have := hlt i hi; have hne : f i ≠ n := fun h => hex ⟨i, hi, h⟩; omega
      exact Nat.le_trans (pigeonhole_le n m f hlt' hinj) (Nat.le_succ n)

/-! ## 2. Pure CNF Resolution Helpers -/

public theorem bb_entails_comm2 {F : CNF Nat} {a b : Nat}
    (h : F.EntailsClause (cnfClause [a, b])) : F.EntailsClause (cnfClause [b, a]) := by
  rw [CNF.entails_clause_def] at h ⊢; intro α hα
  obtain ⟨l, hm, hs⟩ := (clause_sat_cnfClause_iff α _).mp (h α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact (clause_sat_cnfClause_iff α _).mpr ⟨l, by simp [hm.symm], hs⟩

/-- 2-literal resolution for multi-level backbone 1UIP:
resolving `[x ^^^ 1, y ^^^ 1]` with `[x, p ^^^ 1]` gives `[p ^^^ 1, y ^^^ 1]`. -/
public theorem backbone_resolve2 {F : CNF Nat} {x y p : Nat}
    (h1 : F.EntailsClause (cnfClause [x ^^^ 1, y ^^^ 1]))
    (h2 : F.EntailsClause (cnfClause [x, p ^^^ 1])) :
    F.EntailsClause (cnfClause [p ^^^ 1, y ^^^ 1]) := by
  rw [CNF.entails_clause_def] at h1 h2 ⊢
  intro α hα
  obtain ⟨l1, hm1, hs1⟩ := (clause_sat_cnfClause_iff α _).mp (h1 α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
  rcases hm1 with hl1 | hl1
  · obtain ⟨l2, hm2, hs2⟩ := (clause_sat_cnfClause_iff α _).mp (h2 α hα)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
    rcases hm2 with hl2 | hl2
    · exfalso
      rw [hl1] at hs1; rw [hl2] at hs2
      exact ((sat_cnfClause_litNeg_iff α x).mp ((sat_cnfClause_singleton α _).mpr hs1))
        ((sat_cnfClause_singleton α _).mpr hs2)
    · rw [hl2] at hs2; exact (clause_sat_cnfClause_iff α _).mpr ⟨p ^^^ 1, by simp, hs2⟩
  · rw [hl1] at hs1; exact (clause_sat_cnfClause_iff α _).mpr ⟨y ^^^ 1, by simp, hs1⟩

/-- Duplicate-literal collapse `[a, a] -> [a]`. -/
public theorem backbone_collapse_eq {F : CNF Nat} {a : Nat}
    (h : F.EntailsClause (cnfClause [a, a])) : F.EntailsClause (cnfClause [a]) := by
  rw [CNF.entails_clause_def] at h ⊢; intro α hα
  obtain ⟨l, hm, hs⟩ := (clause_sat_cnfClause_iff α _).mp (h α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
  exact (clause_sat_cnfClause_iff α _).mpr ⟨l, by simp [hm], hs⟩

/-- Level-0 unit resolution `[c0, c1]` with `[c1 ^^^ 1]` gives `[c0]`. -/
public theorem backbone_resolve_l0 {F : CNF Nat} {c0 c1 : Nat}
    (h1 : F.EntailsClause (cnfClause [c0, c1]))
    (h2 : F.EntailsClause (cnfClause [c1 ^^^ 1])) :
    F.EntailsClause (cnfClause [c0]) := by
  rw [CNF.entails_clause_def] at h1 h2 ⊢; intro α hα
  obtain ⟨l, hm, hs⟩ := (clause_sat_cnfClause_iff α _).mp (h1 α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hl | hl
  · rw [hl] at hs; exact (clause_sat_cnfClause_iff α _).mpr ⟨c0, by simp, hs⟩
  · exfalso
    rw [hl] at hs
    exact ((sat_cnfClause_litNeg_iff α c1).mp (h2 α hα)) ((sat_cnfClause_singleton α _).mpr hs)

/-! ## 3. Candidate Scheduling Sum Bounds -/

@[expose] public noncomputable def bbPrio (fl : List (BitVec 32)) (vals : List (BitVec 8))
    (u : Nat) : Nat :=
  if (fl[u]?.getD 0#32 &&& flActive) ≠ 0#32 ∧ vals[2 * u]?.getD 0#8 = 0#8 then
    (if (fl[u]?.getD 0#32 &&& flBone0) ≠ 0#32 then 1 else 0) +
    (if (fl[u]?.getD 0#32 &&& flBone1) ≠ 0#32 then 1 else 0)
  else 0

@[expose] public noncomputable def bbUnprio (fl : List (BitVec 32)) (vals : List (BitVec 8))
    (u : Nat) : Nat :=
  if (fl[u]?.getD 0#32 &&& flActive) ≠ 0#32 ∧ vals[2 * u]?.getD 0#8 = 0#8 then
    (if (fl[u]?.getD 0#32 &&& flBone0) = 0#32 then 1 else 0) +
    (if (fl[u]?.getD 0#32 &&& flBone1) = 0#32 then 1 else 0)
  else 0

@[expose] public noncomputable def bbSumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bbSumTo f k + f k

public theorem bbPrio_add_unprio_le (fl : List (BitVec 32)) (vals : List (BitVec 8)) (u : Nat) :
    bbPrio fl vals u + bbUnprio fl vals u ≤ 2 := by
  unfold bbPrio bbUnprio
  by_cases h1 : (fl[u]?.getD 0#32 &&& flActive) = 0#32 <;>
  by_cases hv : vals[2 * u]?.getD 0#8 = 0#8 <;>
  by_cases h0 : (fl[u]?.getD 0#32 &&& flBone0) = 0#32 <;>
  by_cases h2 : (fl[u]?.getD 0#32 &&& flBone1) = 0#32 <;>
  simp [h1, hv, h0, h2]

public theorem bbSumTo_prio_unprio_le (fl : List (BitVec 32)) (vals : List (BitVec 8)) :
    ∀ n : Nat, bbSumTo (bbPrio fl vals) n + bbSumTo (bbUnprio fl vals) n ≤ 2 * n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := bbSumTo_prio_unprio_le fl vals n
    have h1 := bbPrio_add_unprio_le fl vals n
    simp only [bbSumTo]; omega

public theorem bbSumTo_mono (f : Nat → Nat) {a b : Nat} (hle : a ≤ b) :
    bbSumTo f a ≤ bbSumTo f b := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih => simp only [bbSumTo]; omega

/-! ## 4. Watch-Slice & Witness Conversions (`BbWatchSliceOk`, `BbWatchesOk`) -/

public theorem BbWatchSliceOk.step_bin {F_cur : List (List Nat)} {cur_vars : Nat}
    {wstk : List (BitVec 32)} {lit p len : Nat} {w0 : BitVec 32}
    (h : BbWatchSliceOk F_cur cur_vars wstk lit p len) (hlen : 0 < len)
    (hget : wstk[p]? = some w0) (hflag : (w0 &&& pwBinFlag) ≠ 0#32) :
    w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& pwLitMask).toNat < 2 * cur_vars ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& pwLitMask).toNat]) ∧
    BbWatchSliceOk F_cur cur_vars wstk lit (p + 1) (len - 1) := by
  cases h with
  | empty => omega
  | bin h0 _ hne hlt hent hrest =>
    have hw := Option.some.inj (h0.symm.trans hget); subst hw
    exact ⟨hne, hlt, hent, by simpa using hrest⟩
  | large h0 hf _ =>
    have hw := Option.some.inj (h0.symm.trans hget); subst hw; exact absurd hf hflag

public theorem BbWatchSliceOk.step_large {F_cur : List (List Nat)} {cur_vars : Nat}
    {wstk : List (BitVec 32)} {lit p len : Nat} {w0 : BitVec 32}
    (h : BbWatchSliceOk F_cur cur_vars wstk lit p len) (hlen : 0 < len)
    (hget : wstk[p]? = some w0) (hflag : (w0 &&& pwBinFlag) = 0#32) :
    2 ≤ len ∧ BbWatchSliceOk F_cur cur_vars wstk lit (p + 2) (len - 2) := by
  cases h with
  | empty => omega
  | bin h0 hf _ _ _ _ =>
    have hw := Option.some.inj (h0.symm.trans hget); subst hw; exact absurd hflag hf
  | large _ _ hrest => exact ⟨by omega, by simpa using hrest⟩

private theorem watchSliceOk_to_bb {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p len : Nat}
    (h : WatchSliceOk F_cur cur_vars alen ar wstk lit p len) :
    BbWatchSliceOk F_cur cur_vars wstk lit p len := by
  induction h with
  | empty => exact .empty
  | bin h0 hbf hne hlt hent _ ih => exact .bin h0 hbf hne hlt hent ih
  | large h0 _ hbf _ _ _ ih => exact .large h0 hbf ih

public theorem CoreWitnessInv.to_bbWatchesOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hdm : h.dense_mode = 0#64) (hwl : h.wlen.toNat ≤ h.wcap.toNat)
    (hws : vs.watch_stk.length = h.wcap.toNat) :
    BbWatchesOk F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
  have hwi := hw.watches
  unfold ModeWatchesInv at hwi
  rw [ite_eq_left hdm] at hwi
  exact
    { bounds := hwi.layout.bounds
      wlen_le := by omega
      slices := fun l hl => watchSliceOk_to_bb (hwi.slices l hl) }

/-! ## 5. `BbTrailInv` & `BackboneProbeSeg` Invariant Lemmas -/

public theorem BbTrailInv.te_le_cur_vars {F_cur : List (List Nat)} {cur_vars saved0 max_lvl : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {te clvl : Nat}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl) :
    te ≤ cur_vars :=
  pigeonhole_le cur_vars te (fun i => (trl[i]?.getD 0#32).toNat / 2)
    (fun i hi => by have := hbt.trl_lits_lt i hi; omega)
    hbt.trl_vars_nodup

public theorem BbTrailInv.var_unassigned {F_cur : List (List Nat)} {cur_vars saved0 max_lvl : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {te clvl : Nat}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl)
    {l : Nat} (h0 : vals[l]?.getD 0#8 = 0#8) :
    ∀ i < te, (trl[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro i hi heq
  obtain ⟨hv1, hvff⟩ := hbt.trl_vals_ok i hi
  rcases (litVar_eq_iff _ _).mp heq with hl1 | hl2
  · rw [hl1, h0] at hv1; cases hv1
  · change (trl[i]?.getD 0#32).toNat = l ^^^ 1 at hl2
    rw [show (trl[i]?.getD 0#32).toNat ^^^ 1 = l by rw [hl2]; exact nat_xor1_xor1 l, h0] at hvff
    cases hvff

public theorem BbTrailInv.push {F_cur : List (List Nat)} {cur_vars saved0 max_lvl new_max : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {te clvl : Nat}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl)
    (hmax : max_lvl ≤ new_max) {lit rsn lv_bv : BitVec 32} {cl' : Nat}
    (hlit : lit.toNat < 2 * cur_vars) (h0 : vals[lit.toNat]?.getD 0#8 = 0#8)
    (hv_len : 2 * cur_vars ≤ vals.length) (hl_len : cur_vars ≤ lvl.length)
    (ht_len : te < trl.length) (hlv_le : lv_bv.toNat ≤ new_max) (hcl_le : cl' ≤ new_max)
    (hl0_ent : lv_bv.toNat = 0 → (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) :
    let v := lit.toNat / 2
    BbTrailInv F_cur cur_vars saved0 new_max vals0 lvl0 rsns0 trl0
      (te + 1) cl'
      ((vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)
      (lvl.set v lv_bv) (rsns.set v rsn) (trl.set te lit) := by
  intro v
  have hmiss := BbTrailInv.var_unassigned hbt h0
  have hne_lit : lit.toNat ≠ lit.toNat ^^^ 1 := (litNeg_ne_self lit.toNat).symm
  have hnot_lt : lit.toNat ^^^ 1 < 2 * cur_vars := litNeg_lt_two_mul hlit
  have h0_s0 : vals0[lit.toNat]?.getD 0#8 = 0#8 :=
    Classical.byContradiction fun hnz => by rw [hbt.vals_prefix _ hlit hnz] at h0; exact hnz h0
  have h0_not : vals[lit.toNat ^^^ 1]?.getD 0#8 = 0#8 := by
    rcases hbt.vals_dom _ hnot_lt with hz | h1 | hff
    · exact hz
    · have hff := (hbt.vals_neg_iff _ hlit).mpr h1
      rw [h0] at hff; cases hff
    · have h1 := (hbt.vals_neg_iff _ hnot_lt).mp hff
      rw [nat_xor1_xor1, h0] at h1; cases h1
  have h0_not_s0 : vals0[lit.toNat ^^^ 1]?.getD 0#8 = 0#8 :=
    Classical.byContradiction fun hnz => by
      rw [hbt.vals_prefix _ hnot_lt hnz] at h0_not; exact hnz h0_not
  have hv_lt : v < cur_vars := by omega
  refine
    { saved0_le := by have := hbt.saved0_le; omega
      cur_le_max := hcl_le
      lvl0_zero := hbt.lvl0_zero
      vals0_dom := hbt.vals0_dom
      vals0_neg_iff := hbt.vals0_neg_iff
      vals0_lvl_zero := hbt.vals0_lvl_zero
      vals0_l0_entails := hbt.vals0_l0_entails
      trl_prefix := fun i hi => by
        rw [List.getElem?_set_ne (by have := hbt.saved0_le; omega)]
        exact hbt.trl_prefix i hi
      vals_prefix := fun l hl hnz => by
        rw [getD_set2_ne (fun e => hnz (by rw [e]; exact h0_s0))
          (fun e => hnz (by rw [e]; exact h0_not_s0))]
        exact hbt.vals_prefix l hl hnz
      vals_hi := fun l hl => by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hbt.vals_hi l hl
      lvl_prefix := fun i hi => by
        have hti := hbt.trl_prefix i hi
        have hne_v : (trl0[i]?.getD 0#32).toNat / 2 ≠ v := by
          rw [← hti]; exact hmiss i (by have := hbt.saved0_le; omega)
        dsimp only [v]
        rw [List.getElem?_set_ne hne_v.symm, List.getElem?_set_ne hne_v.symm]
        exact hbt.lvl_prefix i hi
      lvl_vals0_prefix := fun l hl h1 => by
        have hne_l : l / 2 ≠ v := by
          intro heq
          rcases (litVar_eq_iff l lit.toNat).mp heq with hl1 | hl2
          · have h1' : vals0[lit.toNat]?.getD 0#8 = 1#8 := hl1 ▸ h1
            rw [h0_s0] at h1'; cases h1'
          · have h1' : vals0[lit.toNat ^^^ 1]?.getD 0#8 = 1#8 :=
            (show l = lit.toNat ^^^ 1 from hl2) ▸ h1
            rw [h0_not_s0] at h1'; cases h1'
        rw [List.getElem?_set_ne hne_l.symm, List.getElem?_set_ne hne_l.symm]
        exact hbt.lvl_vals0_prefix l hl h1
      trl_new_unassigned0 := fun k hk1 hk2 => by
        by_cases he : k = te
        · subst he; rw [List.getElem?_set_self ht_len, Option.getD_some]
          exact ⟨h0_s0, h0_not_s0⟩
        · rw [List.getElem?_set_ne (Ne.symm he)]
          exact hbt.trl_new_unassigned0 k hk1 (by omega)
      trl_lits_lt := fun i hi => by
        by_cases he : i = te
        · subst he; rw [List.getElem?_set_self ht_len, Option.getD_some]; exact hlit
        · rw [List.getElem?_set_ne (Ne.symm he)]; exact hbt.trl_lits_lt i (by omega)
      trl_vars_nodup := fun i j hi hj heq => by
        by_cases hie : i = te <;> by_cases hje : j = te
        · omega
        · subst hie; rw [List.getElem?_set_self ht_len, Option.getD_some,
            List.getElem?_set_ne (Ne.symm hje)] at heq
          exact absurd heq.symm (hmiss j (by omega))
        · subst hje; rw [List.getElem?_set_self ht_len, Option.getD_some,
            List.getElem?_set_ne (Ne.symm hie)] at heq
          exact absurd heq (hmiss i (by omega))
        · rw [List.getElem?_set_ne (Ne.symm hie), List.getElem?_set_ne (Ne.symm hje)] at heq
          exact hbt.trl_vars_nodup i j (by omega) (by omega) heq
      trl_vals_ok := fun i hi => by
        by_cases he : i = te
        · subst he; rw [List.getElem?_set_self ht_len, Option.getD_some]
          refine ⟨by rw [List.getElem?_set_ne hne_lit.symm,
                       List.getElem?_set_self (by omega), Option.getD_some],
                  by rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]⟩
        · rw [List.getElem?_set_ne (Ne.symm he)]
          obtain ⟨h1, h2, h3, h4⟩ := var_ne_xor (hmiss i (by omega))
          dsimp only
          rw [getD_set2_ne h1 h2, getD_set2_ne h3 h4]
          exact hbt.trl_vals_ok i (by omega)
      vals_dom := fun l hl => by
        by_cases h1 : l = lit.toNat ^^^ 1
        · subst h1; right; right
          rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
        · rw [List.getElem?_set_ne (Ne.symm h1)]
          by_cases h2 : l = lit.toNat
          · subst h2; right; left
            rw [List.getElem?_set_self (by omega), Option.getD_some]
          · rw [List.getElem?_set_ne (Ne.symm h2)]; exact hbt.vals_dom l hl
      vals_neg_iff := fun l hl => by
        by_cases h1 : l = lit.toNat ^^^ 1
        · subst h1
          rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some,
            nat_xor1_xor1, List.getElem?_set_ne hne_lit.symm,
            List.getElem?_set_self (by omega), Option.getD_some]
          decide
        · rw [List.getElem?_set_ne (Ne.symm h1)]
          by_cases h2 : l = lit.toNat
          · subst h2
            rw [List.getElem?_set_self (by omega), Option.getD_some,
              List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
            constructor <;> intro h <;> cases h
          · have h1' : l ^^^ 1 ≠ lit.toNat := fun e => h1 (by rw [← e, nat_xor1_xor1])
            have h2' : l ^^^ 1 ≠ lit.toNat ^^^ 1 := fun e => h2 (by
              have := congrArg (· ^^^ 1) e; simpa only [nat_xor1_xor1] using this)
            rw [List.getElem?_set_ne (Ne.symm h2),
              List.getElem?_set_ne (Ne.symm h2'), List.getElem?_set_ne (Ne.symm h1')]
            exact hbt.vals_neg_iff l hl
      vals_true_new := fun l hl h0s hv1 => by
        by_cases h1 : l = lit.toNat ^^^ 1
        · subst h1
          rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some] at hv1
          cases hv1
        · rw [List.getElem?_set_ne (Ne.symm h1)] at hv1
          by_cases h2 : l = lit.toNat
          · subst h2; exact ⟨te, hbt.saved0_le, by omega,
              by rw [List.getElem?_set_self ht_len, Option.getD_some]⟩
          · rw [List.getElem?_set_ne (Ne.symm h2)] at hv1
            obtain ⟨i, hi1, hi2, heq⟩ := hbt.vals_true_new l hl h0s hv1
            exact ⟨i, hi1, by omega, by rw [List.getElem?_set_ne (by omega)]; exact heq⟩
      lvl_le_max := fun i hi => by
        by_cases he : i = te
        · subst he; rw [List.getElem?_set_self ht_len, Option.getD_some,
            List.getElem?_set_self (by omega), Option.getD_some]; exact hlv_le
        · rw [List.getElem?_set_ne (Ne.symm he),
            List.getElem?_set_ne (Ne.symm (hmiss i (by omega)))]
          exact Nat.le_trans (hbt.lvl_le_max i (by omega)) hmax
      l0_entails := fun i hi hlv0 => by
        by_cases he : i = te
        · subst he; rw [List.getElem?_set_self ht_len, Option.getD_some] at hlv0 ⊢
          rw [List.getElem?_set_self (by omega), Option.getD_some] at hlv0
          exact hl0_ent hlv0
        · rw [List.getElem?_set_ne (Ne.symm he)] at hlv0 ⊢
          rw [List.getElem?_set_ne (Ne.symm (hmiss i (by omega)))] at hlv0
          exact hbt.l0_entails i (by omega) hlv0 }

public theorem BbTrailInv.unwind_valsEq {F_cur : List (List Nat)}
    {cur_vars saved0 max_lvl : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {saved te clvl cl' : Nat}
    {vals vals' : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl)
    (hs0_le : saved0 ≤ saved) (hs_le : saved ≤ te) (hcl' : cl' ≤ max_lvl)
    (hu : BbUnwindValsEq saved te trl vals vals') :
    BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      saved cl' vals' lvl rsns trl := by
  have hclear : ∀ l, (∃ k, saved ≤ k ∧ k < te ∧
      (l = (trl[k]?.getD 0#32).toNat ∨ l = (trl[k]?.getD 0#32).toNat ^^^ 1)) →
      vals'[l]?.getD 0#8 = 0#8 := by
    rintro l ⟨k, hk1, hk2, hl | hl⟩
    · rw [hl]; exact (hu.2.1 k hk1 hk2).1
    · rw [hl]; exact (hu.2.1 k hk1 hk2).2
  have hpres : ∀ l, (∀ k, saved ≤ k → k < te →
      l ≠ (trl[k]?.getD 0#32).toNat ∧ l ≠ (trl[k]?.getD 0#32).toNat ^^^ 1) →
      vals'[l]? = vals[l]? := hu.2.2
  have hkeep_eq : ∀ {l : Nat}, (∃ i < saved, (trl[i]?.getD 0#32).toNat / 2 = l / 2) →
      vals'[l]? = vals[l]? := by
    rintro l ⟨i, hi, hiv⟩
    refine hpres l fun k hk1 hk2 => ?_
    have hnv : l / 2 ≠ (trl[k]?.getD 0#32).toNat / 2 := fun h => by
      have := hbt.trl_vars_nodup i k (by omega) hk2 (hiv.trans h); omega
    have hx := var_ne_xor hnv
    exact ⟨hx.1, hx.2.1⟩
  refine
    { saved0_le := hs0_le
      cur_le_max := hcl'
      lvl0_zero := hbt.lvl0_zero
      vals0_dom := hbt.vals0_dom
      vals0_neg_iff := hbt.vals0_neg_iff
      vals0_lvl_zero := hbt.vals0_lvl_zero
      vals0_l0_entails := hbt.vals0_l0_entails
      trl_prefix := hbt.trl_prefix
      vals_prefix := fun l _ hnz => by
        have hno : ∀ k, saved ≤ k → k < te →
            l ≠ (trl[k]?.getD 0#32).toNat ∧ l ≠ (trl[k]?.getD 0#32).toNat ^^^ 1 := by
          intro k hk1 hk2
          obtain ⟨hz1, hz2⟩ := hbt.trl_new_unassigned0 k (by omega) hk2
          exact ⟨fun e => hnz (e ▸ hz1), fun e => hnz (e ▸ hz2)⟩
        rw [hpres l hno]
        exact hbt.vals_prefix l ‹_› hnz
      vals_hi := fun l hl => by
        rw [hpres l fun k hk1 hk2 => ?_]
        · exact hbt.vals_hi l hl
        · have hklt := hbt.trl_lits_lt k hk2
          have hknlt := litNeg_lt_two_mul hklt
          exact ⟨by omega, by omega⟩
      lvl_prefix := hbt.lvl_prefix
      lvl_vals0_prefix := hbt.lvl_vals0_prefix
      trl_new_unassigned0 := fun k hk1 hk2 => hbt.trl_new_unassigned0 k hk1 (by omega)
      trl_lits_lt := fun i hi => hbt.trl_lits_lt i (by omega)
      trl_vars_nodup := fun i j hi hj => hbt.trl_vars_nodup i j (by omega) (by omega)
      trl_vals_ok := fun i hi => by
        have hv1 := hkeep_eq (l := (trl[i]?.getD 0#32).toNat) ⟨i, hi, rfl⟩
        have hv2 := hkeep_eq (l := (trl[i]?.getD 0#32).toNat ^^^ 1) ⟨i, hi, (nat_xor1_div2 _).symm⟩
        dsimp only
        rw [hv1, hv2]
        exact hbt.trl_vals_ok i (by omega)
      vals_dom := fun l hl => by
        by_cases hex : ∃ k, saved ≤ k ∧ k < te ∧
            (l = (trl[k]?.getD 0#32).toNat ∨ l = (trl[k]?.getD 0#32).toNat ^^^ 1)
        · exact Or.inl (hclear l hex)
        · have hno : ∀ k, saved ≤ k → k < te →
              l ≠ (trl[k]?.getD 0#32).toNat ∧ l ≠ (trl[k]?.getD 0#32).toNat ^^^ 1 :=
            fun k hk1 hk2 => ⟨fun e => hex ⟨k, hk1, hk2, Or.inl e⟩,
              fun e => hex ⟨k, hk1, hk2, Or.inr e⟩⟩
          rw [hpres l hno]; exact hbt.vals_dom l hl
      vals_neg_iff := fun l hl => by
        by_cases hex : ∃ k, saved ≤ k ∧ k < te ∧
            (l = (trl[k]?.getD 0#32).toNat ∨ l = (trl[k]?.getD 0#32).toNat ^^^ 1)
        · have hex' : ∃ k, saved ≤ k ∧ k < te ∧
              (l ^^^ 1 = (trl[k]?.getD 0#32).toNat ∨
                l ^^^ 1 = (trl[k]?.getD 0#32).toNat ^^^ 1) := by
            rcases hex with ⟨k, hk1, hk2, h | h⟩
            · exact ⟨k, hk1, hk2, Or.inr (congrArg (· ^^^ 1) h)⟩
            · exact ⟨k, hk1, hk2, Or.inl (by rw [h, nat_xor1_xor1])⟩
          rw [hclear l hex, hclear (l ^^^ 1) hex']
          constructor <;> intro h <;> cases h
        · have hno : ∀ k, saved ≤ k → k < te →
              l ≠ (trl[k]?.getD 0#32).toNat ∧ l ≠ (trl[k]?.getD 0#32).toNat ^^^ 1 :=
            fun k hk1 hk2 => ⟨fun e => hex ⟨k, hk1, hk2, Or.inl e⟩,
              fun e => hex ⟨k, hk1, hk2, Or.inr e⟩⟩
          have hno' : ∀ k, saved ≤ k → k < te →
              l ^^^ 1 ≠ (trl[k]?.getD 0#32).toNat ∧
              l ^^^ 1 ≠ (trl[k]?.getD 0#32).toNat ^^^ 1 := fun k hk1 hk2 =>
            ⟨fun e => (hno k hk1 hk2).2 (by rw [← e, nat_xor1_xor1]),
             fun e => (hno k hk1 hk2).1 (by
               have := congrArg (· ^^^ 1) e; simpa only [nat_xor1_xor1] using this)⟩
          rw [hpres l hno, hpres (l ^^^ 1) hno']
          exact hbt.vals_neg_iff l hl
      vals_true_new := fun l hl h0s hv1 => by
        by_cases hex : ∃ k, saved ≤ k ∧ k < te ∧
            (l = (trl[k]?.getD 0#32).toNat ∨ l = (trl[k]?.getD 0#32).toNat ^^^ 1)
        · rw [hclear l hex] at hv1; cases hv1
        · have hno : ∀ k, saved ≤ k → k < te →
              l ≠ (trl[k]?.getD 0#32).toNat ∧ l ≠ (trl[k]?.getD 0#32).toNat ^^^ 1 :=
            fun k hk1 hk2 => ⟨fun e => hex ⟨k, hk1, hk2, Or.inl e⟩,
              fun e => hex ⟨k, hk1, hk2, Or.inr e⟩⟩
          rw [hpres l hno] at hv1
          obtain ⟨i, hi1, hi2, heq⟩ := hbt.vals_true_new l hl h0s hv1
          have his : i < saved := Classical.byContradiction fun hge =>
            (hno i (by omega) hi2).1 heq.symm
          exact ⟨i, hi1, his, heq⟩
      lvl_le_max := fun i hi => hbt.lvl_le_max i (by omega)
      l0_entails := fun i hi => hbt.l0_entails i (by omega) }

public theorem BbTrailInv.with_max_zero {F_cur : List (List Nat)}
    {cur_vars saved0 max_lvl : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      saved0 0 vals lvl rsns trl) :
    BbTrailInv F_cur cur_vars saved0 0 vals0 lvl0 rsns0 trl0
      saved0 0 vals lvl rsns trl :=
  { hbt with
    cur_le_max := Nat.le_refl 0
    lvl_le_max := fun i hi => by
      have hp := hbt.lvl_prefix i hi
      rw [hbt.trl_prefix i hi, hp.1]
      rw [hbt.lvl0_zero i hi]
      exact Nat.le_refl 0 }

public theorem BbTrailInv.to_analyzeTrailOk {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {saved0 max_lvl : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    (hbt : BbTrailInv F_cur h.cur_vars.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0
      h.trail_end.toNat h.cur_level.toNat vs.values vs.level vs.reason vs.trail)
    (hmrk : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8)
    (hres : h.res_sz.toNat = saved0) :
    BbAnalyzeTrailOk F_cur h vs :=
  { mrk_zero := hmrk
    saved0_lvl0 := fun i hi => by
      rw [hres] at hi
      rw [hbt.trl_prefix i hi, (hbt.lvl_prefix i hi).1]
      exact hbt.lvl0_zero i hi
    trl_lits_lt := hbt.trl_lits_lt
    trl_vars_nodup := hbt.trl_vars_nodup
    l0_entails := hbt.l0_entails }

public theorem BbRoundTrailOk.to_bbTrailInv {F_cur : List (List Nat)} {cur_vars saved0 : Nat}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hrt : BbRoundTrailOk F_cur cur_vars saved0 vals lvl trl) :
    BbTrailInv F_cur cur_vars saved0 0 vals lvl rsns trl saved0 0 vals lvl rsns trl :=
  { saved0_le := Nat.le_refl _
    cur_le_max := Nat.le_refl _
    lvl0_zero := hrt.lvl_zero
    vals0_dom := hrt.vals_dom
    vals0_neg_iff := hrt.vals_neg_iff
    vals0_lvl_zero := hrt.vals_lvl_zero
    vals0_l0_entails := hrt.vals_level0_sound
    trl_prefix := fun _ _ => rfl
    vals_prefix := fun _ _ _ => rfl
    vals_hi := fun _ _ => rfl
    lvl_prefix := fun _ _ => ⟨rfl, rfl⟩
    lvl_vals0_prefix := fun _ _ _ => ⟨rfl, rfl⟩
    trl_new_unassigned0 := fun _ hk1 hk2 => absurd hk1 (by omega)
    trl_lits_lt := hrt.trl_lits_lt
    trl_vars_nodup := hrt.trl_vars_nodup
    trl_vals_ok := fun i hi => by
      have hlt := hrt.trl_lits_lt i hi
      have h1 := hrt.trail_vals_true i hi
      exact
        ⟨h1, (hrt.vals_neg_iff _ (litNeg_lt_two_mul hlt)).mpr (by simpa [nat_xor1_xor1] using h1)⟩
    vals_dom := hrt.vals_dom
    vals_neg_iff := hrt.vals_neg_iff
    vals_true_new := fun l _ h0 h1 => by rw [h0] at h1; cases h1
    lvl_le_max := fun i hi => by rw [hrt.lvl_zero i hi]; exact Nat.le_refl 0
    l0_entails := fun i hi _ => hrt.level0_sound i hi }

public theorem BbTrailInv.to_bbRoundTrailOk {F_cur : List (List Nat)} {cur_vars saved0 : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hrt0 : BbRoundTrailOk F_cur cur_vars saved0 vals0 lvl0 trl0)
    (hbt : BbTrailInv F_cur cur_vars saved0 0 vals0 lvl0 rsns0 trl0
      saved0 0 vals lvl rsns trl) :
    BbRoundTrailOk F_cur cur_vars saved0 vals lvl trl := by
  have hvals_eq : ∀ l < 2 * cur_vars, vals[l]?.getD 0#8 = vals0[l]?.getD 0#8 := by
    intro l hl
    rcases hrt0.vals_dom l hl with h0 | h1 | hff
    · by_cases hcur : vals[l]?.getD 0#8 = 0#8
      · exact hcur.trans h0.symm
      · exfalso
        rcases hbt.vals_dom l hl with hz | hp | hn
        · exact hcur hz
        · obtain ⟨i, hi1, hi2, _⟩ := hbt.vals_true_new l hl h0 hp
          omega
        · have hp' := (hbt.vals_neg_iff l hl).mp hn
          have h0' : vals0[l ^^^ 1]?.getD 0#8 = 0#8 := by
            rcases hrt0.vals_dom _ (litNeg_lt_two_mul hl) with hz | h1' | hff'
            · exact hz
            · have hff := (hrt0.vals_neg_iff l hl).mpr h1'
              rw [h0] at hff; cases hff
            · have h1 := (hrt0.vals_neg_iff _ (litNeg_lt_two_mul hl)).mp hff'
              rw [nat_xor1_xor1, h0] at h1; cases h1
          obtain ⟨i, hi1, hi2, _⟩ := hbt.vals_true_new _ (litNeg_lt_two_mul hl) h0' hp'
          omega
    · exact hbt.vals_prefix l hl (by rw [h1]; decide)
    · exact hbt.vals_prefix l hl (by rw [hff]; decide)
  exact
    { trl_lits_lt := hbt.trl_lits_lt
      trl_vars_nodup := hbt.trl_vars_nodup
      vals_dom := hbt.vals_dom
      vals_neg_iff := hbt.vals_neg_iff
      trail_vals_true := fun i hi => (hbt.trl_vals_ok i hi).1
      vals_lvl_zero := fun l hl h1 => by
        rw [hvals_eq l hl] at h1
        rw [(hbt.lvl_vals0_prefix l hl h1).1]
        exact hrt0.vals_lvl_zero l hl h1
      vals_level0_sound := fun l hl h1 => by
        rw [hvals_eq l hl] at h1
        exact hrt0.vals_level0_sound l hl h1 }

public theorem CoreWitnessInv.to_bbRoundTrailOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) :
    BbRoundTrailOk F_cur h.cur_vars.toNat h.trail_end.toNat vs.values vs.level vs.trail := by
  have hl0_nat : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  exact
    { trl_lits_lt := hw.trail_lits_lt
      trl_vars_nodup := hw.trail_vars_nodup
      vals_dom := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_lvl_zero := fun l hl hv1 => Nat.le_zero.mp (hl0_nat ▸ hw.vals_lvl_le l hl hv1)
      vals_level0_sound := fun l hl hv1 =>
        hw.vals_level0_sound l hl hv1 (Nat.le_zero.mp (hl0_nat ▸ hw.vals_lvl_le l hl hv1)) }

public theorem CoreWitnessInv.of_bbRound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw0 : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    (hcv : h'.cur_vars = h.cur_vars) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = 0#64) (hinc : h'.inconsistent = h.inconsistent)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hdm : h'.dense_mode = h.dense_mode)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail)
    (hbt : BbTrailInv F_cur h.cur_vars.toNat h.trail_end.toNat 0
      vs.values vs.level vs.reason vs.trail
      h'.trail_end.toNat h'.cur_level.toNat vs'.values vs'.level vs'.reason vs'.trail) :
    CoreWitnessInv F0 F_cur h' vs' := by
  have hl0_nat : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hl0'_nat : h'.cur_level.toNat = 0 := by rw [hcl]; rfl
  have hte_nat : h'.trail_end.toNat = h.trail_end.toNat := by rw [hte]
  have hcv_nat : h'.cur_vars.toNat = h.cur_vars.toNat := by rw [hcv]
  have hrt0 := CoreWitnessInv.to_bbRoundTrailOk hw0 hl0
  have hbt' : BbTrailInv F_cur h.cur_vars.toNat h.trail_end.toNat 0
      vs.values vs.level vs.reason vs.trail
      h.trail_end.toNat 0 vs'.values vs'.level vs'.reason vs'.trail := by
    rwa [hte_nat, hl0'_nat] at hbt
  have hrt' := BbTrailInv.to_bbRoundTrailOk hrt0 hbt'
  have htrl_eq : ∀ i < h'.trail_end.toNat, vs'.trail[i]? = vs.trail[i]? :=
    fun i hi => hbt'.trl_prefix i (hte_nat ▸ hi)
  have hlvl_eq : ∀ i < h'.trail_end.toNat,
      let v := (vs'.trail[i]?.getD 0#32).toNat / 2
      vs'.level[v]? = vs.level[v]? ∧ vs'.reason[v]? = vs.reason[v]? := by
    intro i hi; rw [htrl_eq i hi]; exact hbt'.lvl_prefix i (hte_nat ▸ hi)
  have hv_rsn0 : ∀ l < 2 * h'.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 = 1#8 →
      vs'.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    intro l hl hv1
    have hl' : l < 2 * h.cur_vars.toNat := hcv_nat ▸ hl
    have hv0 : vs.values[l]?.getD 0#8 = 1#8 := by
      rcases hbt'.vals0_dom l hl' with h0 | h1 | hff
      · exfalso; obtain ⟨i, hi1, hi2, _⟩ := hbt'.vals_true_new l hl' h0 hv1; omega
      · exact h1
      · have hp := hbt'.vals_prefix l hl' (by rw [hff]; decide)
        rw [hv1, hff] at hp; cases hp
    rw [(hbt'.lvl_vals0_prefix l hl' hv0).2]
    exact hw0.vals_level0_rsn_none l hl' hv0 (Nat.le_zero.mp (hl0_nat ▸ hw0.vals_lvl_le l hl' hv0))
  exact
    { ext_sound := hcv_nat ▸ hw0.ext_sound
      inconsistent_sound := hinc ▸ hw0.inconsistent_sound
      arena := by rw [hcv_nat, hal, har]; exact hw0.arena
      watches := by rw [hcv_nat, hal, hwl, hdm, har, hwv, hws]; exact hw0.watches
      cur_level_le := by rw [hl0'_nat]; exact Nat.zero_le _
      trail_lits_lt := fun i hi => by rw [hcv_nat]; exact hrt'.trl_lits_lt i (hte_nat ▸ hi)
      trail_vars_nodup := fun i j hi hj => hrt'.trl_vars_nodup i j (hte_nat ▸ hi) (hte_nat ▸ hj)
      vals_domain := fun l hl => hrt'.vals_dom l (hcv_nat ▸ hl)
      vals_neg_iff := fun l hl => hrt'.vals_neg_iff l (hcv_nat ▸ hl)
      trail_vals_true := fun i hi => hrt'.trail_vals_true i (hte_nat ▸ hi)
      vals_pos_on_trail := fun l hl hv1 hpos => by
        have hz := hrt'.vals_lvl_zero l (hcv_nat ▸ hl) hv1
        omega
      vals_lvl_le := fun l hl hv1 => by
        rw [hrt'.vals_lvl_zero l (hcv_nat ▸ hl) hv1]; omega
      dec_earliest := fun _ j _ hj _ hpos => by
        have hlv := hrt'.lvl_zero j (hte_nat ▸ hj); omega
      levels_inhabited := fun _ _ _ => by omega
      vals_level0_sound := fun l hl hv1 _ => hrt'.vals_level0_sound l (hcv_nat ▸ hl) hv1
      trail_pos_inv := fun i hi => by
        rw [htp, htrl_eq i hi]; exact hw0.trail_pos_inv i (hte_nat ▸ hi)
      vals_level0_rsn_none := fun l hl hv1 _ => hv_rsn0 l hl hv1
      frame_trail_lt := fun L hL => by
        obtain rfl : L = 0 := by omega
        rw [hft, hte_nat]; exact hw0.frame_trail_lt 0 (Nat.zero_le _)
      frame_trail_mono := fun L1 L2 h12 h2 => by
        obtain rfl : L2 = 0 := by omega
        obtain rfl : L1 = 0 := by omega
        exact Nat.le_refl _
      frame_trail_before_lt := fun _ _ _ => by omega
      reason_inv := fun idx hidx hne => by
        have hl1 := hrt'.trail_vals_true idx (hte_nat ▸ hidx)
        have hl_lt := hrt'.trl_lits_lt idx (hte_nat ▸ hidx)
        have hr0 := hv_rsn0 (vs'.trail[idx]?.getD 0#32).toNat (hcv_nat ▸ hl_lt) hl1
        exact absurd hr0 hne
      reason_lit_mem := fun idx hidx hne => by
        have hl1 := hrt'.trail_vals_true idx (hte_nat ▸ hidx)
        have hl_lt := hrt'.trl_lits_lt idx (hte_nat ▸ hidx)
        have hr0 := hv_rsn0 (vs'.trail[idx]?.getD 0#32).toNat (hcv_nat ▸ hl_lt) hl1
        exact absurd hr0 hne
      srch_ok := by rw [hal, har]; exact hw0.srch_ok }

public theorem BackboneProbeSeg.single {F_cur : List (List Nat)} {cur_vars saved max_lvl : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hbt : BbTrailInv F_cur cur_vars saved max_lvl vals0 lvl0 rsns0 trl0
      saved max_lvl vals lvl rsns trl)
    {probe nl_bv : BitVec 32} (hp_lt : probe.toNat < 2 * cur_vars)
    (h0 : vals[probe.toNat]?.getD 0#8 = 0#8)
    (hl_len : cur_vars ≤ lvl.length) (ht_len : saved < trl.length)
    (hnl_eq : nl_bv.toNat = max_lvl + 1) :
    let v := probe.toNat / 2
    BackboneProbeSeg F_cur cur_vars (saved + 1) (lvl.set v nl_bv)
      (rsns.set v 0xFFFFFFFF#32) (trl.set saved probe) saved (max_lvl + 1) := by
  intro v
  have hmiss := BbTrailInv.var_unassigned hbt h0
  have hv_lt : v < cur_vars := by omega
  refine ⟨by omega, fun i hi => ?_, fun i hi1 hi2 => ?_⟩
  · have hlt := hbt.lvl_le_max i hi
    have hti : (trl.set saved probe)[i]? = trl[i]? := List.getElem?_set_ne (by omega)
    dsimp only [v]
    rw [hti, List.getElem?_set_ne (Ne.symm (hmiss i hi))]
    omega
  · have hieq : i = saved := by omega
    subst hieq
    dsimp only [v]
    rw [List.getElem?_set_self ht_len, Option.getD_some,
      List.getElem?_set_self (by omega), Option.getD_some]
    exact ⟨hnl_eq, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩

public theorem BackboneProbeSeg.push {F_cur : List (List Nat)}
    {cur_vars saved0 max_lvl saved target_lvl te : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      te target_lvl vals lvl rsns trl)
    (hseg : BackboneProbeSeg F_cur cur_vars te lvl rsns trl saved target_lvl)
    {ot not_lit lv_bv : BitVec 32} {idx_p : Nat}
    (hot_lt : ot.toNat < 2 * cur_vars) (h0 : vals[ot.toNat]?.getD 0#8 = 0#8)
    (hl_len : cur_vars ≤ lvl.length) (hr_len : cur_vars ≤ rsns.length) (ht_len : te < trl.length)
    (hlv_eq : lv_bv.toNat = target_lvl) (hnl_lt : not_lit.toNat < 2 * cur_vars)
    (hc_lt : 2 * cur_vars < 2 ^ 31)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [ot.toNat, not_lit.toNat]))
    (hidx_ge : saved ≤ idx_p) (hidx_lt : idx_p < te)
    (hidx_eq : (trl[idx_p]?.getD 0#32).toNat = not_lit.toNat ^^^ 1) :
    let v := ot.toNat / 2
    let rsn := (not_lit &&& pwLitMask) ||| pwBinFlag
    BackboneProbeSeg F_cur cur_vars (te + 1)
      (lvl.set v lv_bv) (rsns.set v rsn) (trl.set te ot) saved target_lvl := by
  intro v rsn
  have hmiss := BbTrailInv.var_unassigned hbt h0
  have hv_lt : v < cur_vars := by omega
  refine ⟨by have := hseg.1; omega, fun i hi => ?_, fun i hi1 hi2 => ?_⟩
  · have hi_te : i < te := by have := hseg.1; omega
    have hti : (trl.set te ot)[i]? = trl[i]? := List.getElem?_set_ne (by omega)
    dsimp only [v]
    rw [hti, List.getElem?_set_ne (Ne.symm (hmiss i hi_te))]
    exact hseg.2.1 i hi
  · by_cases he : i = te
    · subst he
      dsimp only [v]
      rw [List.getElem?_set_self ht_len, Option.getD_some,
        List.getElem?_set_self (by omega), Option.getD_some]
      refine ⟨hlv_eq, fun _ => ?_⟩
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      obtain ⟨hbf, hm7⟩ := bv32_mask7f_or_bin not_lit
      have hm7_nat : (rsn &&& pwLitMask).toNat = not_lit.toNat := by
        dsimp only [rsn]; rw [hm7]; exact bv32_mask7f_eq_of_lt (by omega)
      refine ⟨hbf, by rw [hm7_nat]; exact hnl_lt, by rw [hm7_nat]; exact hent,
        idx_p, hidx_ge, hidx_lt, by rw [hm7_nat, List.getElem?_set_ne (by omega)]; exact hidx_eq⟩
    · have hi_te : i < te := by omega
      have hti : (trl.set te ot)[i]? = trl[i]? := List.getElem?_set_ne (Ne.symm he)
      dsimp only [v]
      rw [hti, List.getElem?_set_ne (Ne.symm (hmiss i hi_te))]
      obtain ⟨hlv_i, hrsn_i⟩ := hseg.2.2 i hi1 hi_te
      refine ⟨hlv_i, fun hgt => ?_⟩
      rw [List.getElem?_set_ne (Ne.symm (hmiss i hi_te))]
      obtain ⟨hbf, hnq, hent_i, m, hm1, hm2, hmeq⟩ := hrsn_i hgt
      exact ⟨hbf, hnq, hent_i, m, hm1, hm2, by rw [List.getElem?_set_ne (by omega)]; exact hmeq⟩

/-! ## 6. `ArrSet` Carving & `ArrLensOk` Helpers -/

public theorem bbSchedArrs_nodup : bbSchedArrs.Nodup := by decide
public theorem bbKeepArrs_nodup : bbKeepArrs.Nodup := by decide
public theorem bbUnwindArrs_nodup : bbUnwindArrs.Nodup := by decide
public theorem bbPropArrs_nodup : bbPropArrs.Nodup := by decide
public theorem bbAnalyzeArrs_nodup : bbAnalyzeArrs.Nodup := by decide
public theorem bbRoundArrs_nodup : bbRoundArrs.Nodup := by decide
public theorem bbTopArrs_nodup : bbTopArrs.Nodup := by decide

public theorem arrSet_bbSched (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbSchedArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.work_stk1 vs.work_stk1) := by
  simp only [bbSchedArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem arrSet_bbKeep (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbKeepArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.work_stk1 vs.work_stk1) := by
  simp only [bbKeepArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

public theorem arrSet_bbUnwind (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbUnwindArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.trail vs.trail) := by
  simp only [bbUnwindArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

public theorem arrSet_bbProp (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbPropArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk) := by
  simp only [bbPropArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem arrSet_bbAnalyze (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbAnalyzeArrs vs =
      (array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
        array (t := i32) h.trail vs.trail ⋆ array (t := i8) h.mark vs.mark) := by
  simp only [bbAnalyzeArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem arrSet_carve_bbRound_prop (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbRoundArrs vs =
      (ArrSet h bbPropArrs vs ⋆ ArrSet h [.flags, .mark, .work_stk1, .work_stk2] vs) := by
  have h1 := ArrSet.carve (h := h) (as := bbRoundArrs) (vs := vs) bbPropArrs
    (by decide) bbRoundArrs_nodup bbPropArrs_nodup
  have hfilt : bbRoundArrs.filter (· ∉ bbPropArrs) = [.flags, .mark, .work_stk1, .work_stk2] := by
    decide
  rwa [hfilt] at h1

public theorem arrSet_carve_bbRound_analyze (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbRoundArrs vs =
      (ArrSet h bbAnalyzeArrs vs ⋆
        ArrSet h [.values, .flags, .watch_vec, .watch_stk, .work_stk1, .work_stk2] vs) := by
  have h1 := ArrSet.carve (h := h) (as := bbRoundArrs) (vs := vs) bbAnalyzeArrs
    (by decide) bbRoundArrs_nodup bbAnalyzeArrs_nodup
  have hfilt : bbRoundArrs.filter (· ∉ bbAnalyzeArrs) =
      [.values, .flags, .watch_vec, .watch_stk, .work_stk1, .work_stk2] := by decide
  rwa [hfilt] at h1

public theorem arrSet_carve_bbRound_unw (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbRoundArrs vs =
      (ArrSet h bbUnwindArrs vs ⋆
        ArrSet h [.flags, .mark, .level, .reason, .watch_vec, .watch_stk,
          .work_stk1, .work_stk2] vs) := by
  have h1 := ArrSet.carve (h := h) (as := bbRoundArrs) (vs := vs) bbUnwindArrs
    (by decide) bbRoundArrs_nodup bbUnwindArrs_nodup
  have hfilt : bbRoundArrs.filter (· ∉ bbUnwindArrs) =
      [.flags, .mark, .level, .reason, .watch_vec, .watch_stk, .work_stk1, .work_stk2] := by
    decide
  rwa [hfilt] at h1

public theorem arrSet_carve_bbTop_enterDense (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbTopArrs vs =
      (ArrSet h enterDenseArrs vs ⋆ ArrSet h [.mark, .work_stk1, .work_stk2] vs) := by
  have h1 := ArrSet.carve (h := h) (as := bbTopArrs) (vs := vs) enterDenseArrs
    (by decide) bbTopArrs_nodup enterDenseArrs_nodup
  have hfilt : bbTopArrs.filter (· ∉ enterDenseArrs) = [.mark, .work_stk1, .work_stk2] := by
    decide
  rwa [hfilt] at h1

public theorem arrSet_carve_bbTop_sched (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbTopArrs vs =
      (ArrSet h bbSchedArrs vs ⋆ ArrSet h (bbTopArrs.filter (· ∉ bbSchedArrs)) vs) :=
  ArrSet.carve (h := h) (as := bbTopArrs) (vs := vs) bbSchedArrs
    (by decide) bbTopArrs_nodup bbSchedArrs_nodup

public theorem arrSet_carve_bbTop_round (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbTopArrs vs =
      (ArrSet h bbRoundArrs vs ⋆ ArrSet h (bbTopArrs.filter (· ∉ bbRoundArrs)) vs) :=
  ArrSet.carve (h := h) (as := bbTopArrs) (vs := vs) bbRoundArrs
    (by decide) bbTopArrs_nodup bbRoundArrs_nodup

public theorem arrSet_carve_bbTop_keep (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbTopArrs vs =
      (ArrSet h bbKeepArrs vs ⋆ ArrSet h (bbTopArrs.filter (· ∉ bbKeepArrs)) vs) :=
  ArrSet.carve (h := h) (as := bbTopArrs) (vs := vs) bbKeepArrs
    (by decide) bbTopArrs_nodup bbKeepArrs_nodup

export LeanQbe.T.Examples.Kissat.Proofs.Lib (arrLensOk_congr_hdr)

public theorem arrLensOk_mono {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hl : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hl a (hsub ha)

public theorem arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) {a : ArrayFieldTag} (xs : List (Val a.elemTy))
    (hx : xs.length = expectedArrLen h a) :
    ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hbe : b = a
  · subst hbe; rw [ArrVals.get_set_self]; exact hx
  · rw [ArrVals.get_set_ne vs hbe xs]; exact hl b hb

public theorem bbRoundHdrOk_to_prop {h : FullHdr} {vs : ArrVals}
    (hok : BbRoundHdrOk h vs) : BbPropHdrOk h vs :=
  { max_vars_lt := hok.max_vars_lt
    wcap_lt := hok.wcap_lt
    cur_vars_le := hok.cur_vars_le
    trail_end_le := Nat.le_trans hok.trail_end_le hok.cur_vars_le
    wlen_le := hok.wlen_le
    arrs_ok := arrLensOk_mono (by decide) hok.arrs_ok }

public theorem bbRoundHdrOk_to_analyze {h : FullHdr} {vs : ArrVals}
    (hok : BbRoundHdrOk h vs) : BbAnalyzeHdrOk h vs :=
  { max_vars_lt := hok.max_vars_lt
    cur_vars_le := hok.cur_vars_le
    trail_end_le := Nat.le_trans hok.trail_end_le hok.cur_vars_le
    arrs_ok := arrLensOk_mono (by decide) hok.arrs_ok }

public theorem bbRoundHdrOk_to_unwind {h : FullHdr} {vs : ArrVals}
    (hok : BbRoundHdrOk h vs) {saved : Nat} (hs : saved ≤ h.trail_end.toNat)
    (hlits : ∀ i, saved ≤ i → i < h.trail_end.toNat →
      (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) :
    BbUnwindOk h saved vs.values vs.trail := by
  have hmx := hok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hok.cur_vars_le
  have hte_cv := hok.trail_end_le
  have hvals : vs.values.length = 2 * h.max_vars.toNat := hok.arrs_ok .values (by decide)
  have htrl : vs.trail.length = h.max_vars.toNat := hok.arrs_ok .trail (by decide)
  exact
    { saved_le := hs
      te_le := by omega
      trl_lt := by omega
      vals_lt := by omega
      lits_in := fun i hi1 hi2 =>
        ⟨by have := hlits i hi1 hi2; omega,
         by have := litNeg_lt_two_mul (hlits i hi1 hi2); omega⟩ }

public theorem bbRoundHdrOk_congr {h h' : FullHdr} {vs : ArrVals}
    (hc : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hok : BbRoundHdrOk h vs) : BbRoundHdrOk h' vs := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  exact
    { max_vars_lt := by simpa only [hmv] using hok.max_vars_lt
      wcap_lt := by simpa only [hwc] using hok.wcap_lt
      cur_vars_le := by simpa only [hcv, hmv] using hok.cur_vars_le
      trail_end_le := hte
      wlen_le := by simpa only [hwl, hwc] using hok.wlen_le
      arrs_ok := arrLensOk_congr_hdr hc hok.arrs_ok }

public theorem bbPropHdrOk_to_unwind {h : FullHdr} {vs : ArrVals}
    (hok : BbPropHdrOk h vs) {saved : Nat} (hs : saved ≤ h.trail_end.toNat)
    (hlits : ∀ i, saved ≤ i → i < h.trail_end.toNat →
      (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) :
    BbUnwindOk h saved vs.values vs.trail := by
  have hmx := hok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hok.cur_vars_le
  have hte_mv := hok.trail_end_le
  have hvals : vs.values.length = 2 * h.max_vars.toNat := hok.arrs_ok .values (by decide)
  have htrl : vs.trail.length = h.max_vars.toNat := hok.arrs_ok .trail (by decide)
  exact
    { saved_le := hs
      te_le := by omega
      trl_lt := by omega
      vals_lt := by omega
      lits_in := fun i hi1 hi2 =>
        ⟨by have := hlits i hi1 hi2; omega,
         by have := litNeg_lt_two_mul (hlits i hi1 hi2); omega⟩ }

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
