/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Extend.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Pure Helpers & Invariants for `Proofs.Eliminate` (`Proofs.Eliminate.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Extends `Proofs.Dense.Basic` and `Proofs.Forward.Basic` with:
1. BitVec / pointer arithmetic helpers (`elim_pl_nl_eq`, `elim_m4_off`, mask lemmas).
2. Arena append-entailed-clause and append-garbage-clause preservation (`arenaClauseRefs_append`,
   `arenaClausesInv_addEntailedClause`, `arenaClausesInv_addGarbageClause`).
3. Pure CNF resolution & `ResBufOk` snoc helpers (`bve_resolve_sound`, `resBufOk_snoc`).
4. Dense watch-slice clearing (`denseWatchesInv_clear_lit`) for the pure-literal fast path.
5. `Definition` (`DefEntryOk`, `DefValsOk`, `DefUnitExt`), `Backtrack` (`assign_at_level`),
   `Float64` (`wm4Write`), and `LastLearnedWf` bridges into `CoreWitnessInv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Pure `BitVec`, Pointer Offset, & Arithmetic Helpers -/

public theorem elim_arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hal : ArrLensOk h as vs) (a : ArrayFieldTag) (xs : List (Val a.elemTy))
    (hlen : xs.length = expectedArrLen h a) : ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba; simpa only [ArrVals.get_set_self] using hlen
  · rw [ArrVals.get_set_ne vs hba xs]; exact hal b hb

public theorem elim_nat_xor1_lt_two_mul {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have hdiv : (l ^^^ 1) / 2 = l / 2 := nat_xor1_div2 l
  omega

public theorem elim_bv32_and_msb_zero_of_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    x &&& 0x80000000#32 = 0#32 := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_zero]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi31 | rfl
  · simp [show (0x80000000#32)[i] = false from by
      rw [BitVec.getElem_eq_testBit_toNat, show (0x80000000#32).toNat = 2 ^ 31 by rfl,
        Nat.testBit_two_pow_of_ne (by omega)]]
  · have hb : x[31] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt hx]; rfl
    simp [hb]

public theorem elim_bv32_and_litMask_toNat (w : BitVec 32) :
    (w &&& 0x7FFFFFFF#32).toNat = w.toNat % 2 ^ 31 := by
  simpa [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl] using
    Nat.and_two_pow_sub_one_eq_mod w.toNat 31

public theorem elim_arenaHdrWord_bits (glue : BitVec 32) (red : Bool) :
    ((arenaHdrWord glue red ||| 0x01000000#32) &&& 0x00800000#32) = 0#32 ∧
    ((arenaHdrWord glue red ||| 0x01000000#32) &&& 0x00080000#32) = 0#32 := by
  have hsub := fwd_bit24_or_pres (arenaHdrWord glue red)
  have h0 := LeanQbe.T.Examples.Kissat.Proofs.Clause.arenaHdrWord_bits glue red
  exact ⟨by rw [hsub.2]; exact h0.1, by rw [hsub.1]; exact h0.2⟩

/-! ## 2. Arena Append Wrapper (`arenaClausesInv_append_slice`) -/

/-- Append a newly allocated entailed clause at `al` from `scr[p ..< p + len)` into `ar'`.
Wraps `Proofs.Clause.arenaClausesInv_append` with `tmp := (scr.drop p).take len`. -/
public theorem arenaClausesInv_append_slice {F_cur : List (List Nat)} {cv al p len : Nat}
    {ar ar' scr : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv al ar)
    (hal_le : al ≤ ar.length) (hge3 : 3 ≤ len) (hal'_le : al + 3 + len ≤ ar'.length)
    (hscr_le : p + len ≤ scr.length)
    (hlits_lt : ∀ k < len, (scr[p + k]?.getD 0#32).toNat < 2 * cv)
    (hnodup : ((List.range len).map fun k => (scr[p + k]?.getD 0#32).toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range len).map fun k => (scr[p + k]?.getD 0#32).toNat)))
    (hhold : ∀ i < al, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[al]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hnogarb : (ar'[al]?.getD 0#32 &&& 0x00080000#32) = 0#32)
    (hsz : (ar'[al + 2]?.getD 0#32).toNat = len)
    (hlits_eq : ∀ i < len, ar'[al + 3 + i]? = scr[p + i]?) :
    let al' := al + 3 + len
    arenaClauseRefs ar' al' = arenaClauseRefs ar al ++ [al] ∧
    ArenaClausesInv F_cur cv al' ar' ∧ (ArenaVarsNodup al ar → ArenaVarsNodup al' ar') := by
  let tmp := (scr.drop p).take len
  have htmp_len : tmp.length = len := by simp [tmp, List.length_take, List.length_drop]; omega
  have htmp_take : tmp.take len = tmp := List.take_of_length_le (by omega)
  have htmp_get : ∀ i < len, tmp[i]? = scr[p + i]? := fun i hi => by
    simp only [tmp, List.getElem?_take, List.getElem?_drop, hi, ↓reduceIte]
  have hmap_nat : (tmp.take len).map BitVec.toNat =
      (List.range len).map fun k => (scr[p + k]?.getD 0#32).toNat := by
    rw [htmp_take]
    apply List.ext_getElem
    · simp [htmp_len]
    · intro i hi1 hi2
      have hi : i < len := by simp [htmp_len] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_range]
      have h1 : scr[p + i]? = some (tmp[i]'(by omega)) := by
        rw [← htmp_get i hi, List.getElem?_eq_getElem (by omega)]
      rw [h1, Option.getD_some]
  have hmap_div : ((tmp.take len).map fun x => x.toNat / 2) =
      (List.range len).map fun k => (scr[p + k]?.getD 0#32).toNat / 2 := by
    have h1 := congrArg (List.map (· / 2)) hmap_nat
    simpa only [List.map_map, Function.comp_def] using h1
  have hlits_lt' : ∀ l ∈ (tmp.take len).map BitVec.toNat, l < 2 * cv := by
    rw [hmap_nat]; intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact hlits_lt k (List.mem_range.mp hk)
  have hres := LeanQbe.T.Examples.Kissat.Proofs.Clause.arenaClausesInv_append
    ha hal_le hge3 hal'_le (by omega : len ≤ tmp.length)
    hlits_lt' (hmap_div.symm ▸ hnodup) (hmap_nat.symm ▸ hent)
    hhold hnoshrk hnogarb hsz (fun i hi => (hlits_eq i hi).trans (htmp_get i hi).symm)
  exact ⟨hres.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩

/-! ## 3. Pure CNF Resolution & `ResBufOk` Helpers -/

/-- General resolution step with level-0 falsified literal elimination:
if `F ⊨ C1` and `F ⊨ C2`, every `l ∈ C1` is `2*v`, in `R`, or falsified (`F ⊨ [l ^^^ 1]`),
and every `l ∈ C2` is `2*v + 1`, in `R`, or falsified, then `F ⊨ R`. -/
public theorem bve_resolve_sound {F : CNF Nat} {v : Nat} {C1 C2 R : List Nat}
    (h1 : F.EntailsClause (cnfClause C1)) (h2 : F.EntailsClause (cnfClause C2))
    (hc1 : ∀ l ∈ C1, l = 2 * v ∨ l ∈ R ∨ F.EntailsClause (cnfClause [l ^^^ 1]))
    (hc2 : ∀ l ∈ C2, l = 2 * v + 1 ∨ l ∈ R ∨ F.EntailsClause (cnfClause [l ^^^ 1])) :
    F.EntailsClause (cnfClause R) := by
  rw [CNF.entails_clause_def]; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp h1 α hα)
  have s2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp h2 α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_eq_true] at s1 s2 ⊢
  obtain ⟨l1, hl1, hs1⟩ := s1
  obtain ⟨l2, hl2, hs2⟩ := s2
  have hnot_false : ∀ l, F.EntailsClause (cnfClause [l ^^^ 1]) → evalLitVal α l = true → False := by
    intro l hneg htr
    have sn := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hneg α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at sn
    have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
      simpa [litNeg] using evalLitVal_litNeg α l
    rw [hnl, htr] at sn; simp at sn
  rcases hc1 l1 hl1 with rfl | hmem1 | hneg1
  · rcases hc2 l2 hl2 with rfl | hmem2 | hneg2
    · exfalso
      have hpos : evalLitVal α (2 * v) = α v := by
        simp [evalLitVal, litVar, litSign]
      have hneg : evalLitVal α (2 * v + 1) = !(α v) := by
        simp [evalLitVal, litVar, litSign, show (2 * v + 1) / 2 = v by omega,
          show (2 * v + 1) % 2 = 1 by omega]
      rw [hpos] at hs1; rw [hneg, hs1] at hs2; simp at hs2
    · exact ⟨l2, hmem2, hs2⟩
    · exact (hnot_false l2 hneg2 hs2).elim
  · exact ⟨l1, hmem1, hs1⟩
  · exact (hnot_false l1 hneg1 hs1).elim

/-- Append one serialized resolvent `[sz, l_0, ..., l_{sz-1}]` at `rp` to a `ResBufOk` buffer. -/
public theorem resBufOk_snoc {F_cur : List (List Nat)} {cv r_off rp sz : Nat}
    {scr scr' : List (BitVec 32)}
    (hbuf : ResBufOk F_cur cv scr rp r_off)
    (hhold : ∀ i < rp, scr'[i]? = scr[i]?)
    (hsz : (scr'[rp]?.getD 0#32).toNat = sz)
    (hlt : ∀ k < sz, (scr'[rp + 1 + k]?.getD 0#32).toNat < 2 * cv)
    (hnd : ((List.range sz).map fun k => (scr'[rp + 1 + k]?.getD 0#32).toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range sz).map fun k => (scr'[rp + 1 + k]?.getD 0#32).toNat))) :
    ResBufOk F_cur cv scr' (rp + 1 + sz) r_off := by
  induction hbuf with
  | nil =>
    exact .cons (Nat.le_refl _) hsz hlt hnd hent .nil
  | @cons p s0 hle hsp hlt0 hnd0 hent0 _ ih =>
    have hp_lt : p < rp := by omega
    have hsp' : (scr'[p]?.getD 0#32).toNat = s0 := by rw [hhold p hp_lt]; exact hsp
    have hget : ∀ k < s0, scr'[p + 1 + k]? = scr[p + 1 + k]? :=
      fun k hk => hhold (p + 1 + k) (by omega)
    have hlt' : ∀ k < s0, (scr'[p + 1 + k]?.getD 0#32).toNat < 2 * cv := fun k hk => by
      rw [hget k hk]; exact hlt0 k hk
    have hmap_eq :
        ((List.range s0).map fun k => (scr'[p + 1 + k]?.getD 0#32).toNat) =
        ((List.range s0).map fun k => (scr[p + 1 + k]?.getD 0#32).toNat) :=
      List.map_congr_left fun k hk => by rw [hget k (List.mem_range.mp hk)]
    have hmap_div :
        ((List.range s0).map fun k => (scr'[p + 1 + k]?.getD 0#32).toNat / 2) =
        ((List.range s0).map fun k => (scr[p + 1 + k]?.getD 0#32).toNat / 2) :=
      List.map_congr_left fun k hk => by rw [hget k (List.mem_range.mp hk)]
    exact .cons (by omega) hsp' hlt' (hmap_div ▸ hnd0) (hmap_eq ▸ hent0) ih

/-! ## 4. Dense Watch-Slice Clearing (Pure-Literal Fast Path) -/

public theorem denseWatchesInv_clear_lit {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk wstk' : List (BitVec 32)} {lit : Nat}
    (hw : DenseWatchesInv F_cur cv al wl ar wvec wstk)
    (hlit : lit < 2 * cv) (hwv_len : 4 * cv ≤ wvec.length)
    (hoth : ∀ idx, (idx < watchOff wvec lit ∨ watchOff wvec lit + watchSize wvec lit ≤ idx) →
      wstk'[idx]? = wstk[idx]?) :
    DenseWatchesInv F_cur cv al wl ar (wvec.set (2 * lit + 1) 0#32) wstk' := by
  let wvec' := wvec.set (2 * lit + 1) 0#32
  have hoff : ∀ l, watchOff wvec' l = watchOff wvec l := fun l => by
    unfold watchOff wvec'
    rw [List.getElem?_set_ne (by omega)]
  have hsz_self : watchSize wvec' lit = 0 := by
    unfold watchSize wvec'
    rw [List.getElem?_set_self (by omega)]; rfl
  have hsz_ne : ∀ l, l ≠ lit → watchSize wvec' l = watchSize wvec l := fun l hne => by
    unfold watchSize wvec'
    rw [List.getElem?_set_ne (by omega)]
  have hlay' : WatchStackLayout cv wl wvec' wstk' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl
      rw [hoff l]
      by_cases hll : l = lit
      · subst hll; rw [hsz_self]; have := hw.layout.bounds l hl; omega
      · rw [hsz_ne l hll]; exact hw.layout.bounds l hl
    · intro l hl hpos
      rw [hoff l]
      by_cases hll : l = lit
      · subst hll; rw [hsz_self] at hpos; omega
      · rw [hsz_ne l hll] at hpos; exact hw.layout.pos_off l hl hpos
    · intro l1 l2 h1 h2 hne hp1 hp2
      rw [hoff l1, hoff l2]
      by_cases h1l : l1 = lit
      · subst h1l; rw [hsz_self] at hp1; omega
      by_cases h2l : l2 = lit
      · subst h2l; rw [hsz_self] at hp2; omega
      rw [hsz_ne l1 h1l] at hp1 ⊢
      rw [hsz_ne l2 h2l] at hp2 ⊢
      exact hw.layout.disjoint l1 l2 h1 h2 hne hp1 hp2
    · intro l hl idx hidx
      rw [hoff l]
      by_cases hll : l = lit
      · subst hll; rw [hsz_self] at hidx; omega
      · rw [hsz_ne l hll] at hidx
        by_cases hpos_lit : 0 < watchSize wvec lit
        · have hdisj := hw.layout.disjoint l lit hl hlit hll (by omega) hpos_lit
          rw [hoth (watchOff wvec l + idx) (by omega)]
          exact hw.layout.no_sentinel l hl idx hidx
        · rw [hoth (watchOff wvec l + idx) (by omega)]
          exact hw.layout.no_sentinel l hl idx hidx
  refine ⟨hlay', fun l hl => ?_⟩
  rw [hoff l]
  by_cases hll : l = lit
  · subst hll; rw [hsz_self]; exact .empty
  · rw [hsz_ne l hll]
    have hslice := hw.slices l hl
    have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
      rw [CNF.entails_def]; exact fun _ h => h
    by_cases hpos_l : 0 < watchSize wvec l
    · by_cases hpos_lit : 0 < watchSize wvec lit
      · have hdisj := hw.layout.disjoint l lit hl hlit hll hpos_l hpos_lit
        exact denseWatchSliceOk_mono hent (Nat.le_refl _) (fun _ h => h)
          (fun j hj => hoth (watchOff wvec l + j) (by omega)) hslice
      · exact denseWatchSliceOk_mono hent (Nat.le_refl _) (fun _ h => h)
          (fun j _ => hoth (watchOff wvec l + j) (by omega)) hslice
    · have hz : watchSize wvec l = 0 := by omega
      rw [hz]; exact .empty

/-! ## 5. `Definition`, `Backtrack`, `Float64`, & `LastLearnedWf` Bridges -/

public theorem defEntryOk_of_bveEntryOk {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hb : BveEntryOk F_cur cv al ar lit w) :
    DefEntryOk F_cur ar cv lit w := by
  unfold BveEntryOk at hb
  unfold DefEntryOk GateEntryOk GateClauseOk
  by_cases hbin : (w &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left_iff.mpr (fun h => absurd hbin h)] at hb
    rw [ite_eq_left_iff.mpr (fun h => absurd hbin h), ite_eq_left_iff.mpr (fun h => absurd hbin h)]
    exact hb
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hbin)] at hb
    rw [ite_eq_right_iff.mpr (fun h => absurd h hbin),
      ite_eq_right_iff.mpr (fun h => absurd h hbin)]
    obtain ⟨href, hng⟩ := hb
    have hwf := ha.refs_wf w.toNat href
    have hlits := ha.lits_lt w.toNat href hng
    have hent := ha.entails w.toNat href hng
    have hsz : arenaClauseSize ar w.toNat = (ar[w.toNat + 2]?.getD 0#32).toNat := rfl
    have hbd : w.toNat + 3 + (ar[w.toNat + 2]?.getD 0#32).toNat ≤ ar.length := by
      have := hwf.2.2.1; have := hwf.2.2.2.1; rw [← hsz]; omega
    have hlits_eq : defArenaClauseLits ar w.toNat = arenaClauseLits ar w.toNat := rfl
    refine ⟨⟨hbd, fun k hk => ?_⟩, hlits_eq ▸ hent⟩
    have hmem : (ar[w.toNat + 3 + k]?.getD 0#32).toNat ∈ arenaClauseLits ar w.toNat := by
      rw [arenaClauseLits_mem_iff (by rw [hsz]; exact hbd)]
      refine ⟨k, hk, ?_⟩
      have hget : ar[w.toNat + 3 + k]? = some (ar[w.toNat + 3 + k]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hget, Option.getD_some]
    exact hlits _ hmem

public theorem defValsOk_of_coreWitness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) :
    DefValsOk F_cur h.cur_vars.toNat h.trail_end.toNat vs.values := by
  have hl0w := hw.toLevel0 hl0
  exact ⟨hl0w.vals_domain,
    fun l hl h1 => dense_vals_true_entails hl0w hl h1,
    fun l hl hf => dense_vals_false_entails hl0w hl hf,
    fun l hl h0 => level0WitnessInv_trail_end_lt_of_unassigned hl0w hl h0⟩

public theorem m6ExtW2aRel_wm4Write (ext : List (BitVec 64)) (v : BitVec 64) :
    M6ExtW2aRel ext (wm4Write ext v) := by
  intro ⟨hlen, hmag⟩
  unfold wm4Write wm4Word
  simp only [hmag, ↓reduceIte]
  exact ⟨⟨by rw [List.length_set]; exact hlen, by rw [List.getElem?_set_ne (by omega)]; exact hmag⟩,
    fun k h1 h8 => List.getElem?_set_ne (by omega)⟩

public theorem m6Geom_wm4Write {hp : BitVec 64} {ext : List (BitVec 64)} (v : BitVec 64)
    (hg : M6Geom hp ext) : M6Geom hp (wm4Write ext v) := by
  unfold wm4Write
  split
  · exact ⟨hg.1, by rw [List.length_set]; exact hg.2⟩
  · exact hg

public theorem lastLearnedWf_mono {al al' : Nat} {ar ar' ll : List (BitVec 32)}
    (hll : LastLearnedWf al ar ll)
    (hmono : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al') :
    LastLearnedWf al' ar' ll := fun i hi => by
  rcases hll i hi with hsent | href
  · exact Or.inl hsent
  · exact Or.inr (hmono _ href)

public theorem firstReducibleOk_mono {al al' : Nat} {fred : BitVec 64}
    {ar ar' : List (BitVec 32)} (hfrok : FirstReducibleOk al fred ar)
    (hmono : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al') :
    FirstReducibleOk al' fred ar' := by
  rcases hfrok with hsent | href
  · exact Or.inl hsent
  · exact Or.inr (hmono _ href)

public theorem defNonBinDisjoint_of_arenaClausesInv {F_cur : List (List Nat)} {cv al : Nat}
    {scr ar : List (BitVec 32)} {np nn : Nat}
    (ha : ArenaClausesInv F_cur cv al ar)
    (hmem : ∀ cr, Spec.Gates.ScrMaskNonBinBoth scr np nn cr → cr ∈ arenaClauseRefs ar al) :
    Spec.Definition.DefNonBinDisjoint scr ar np nn := by
  intro cr hcr
  have h1 := hmem cr hcr
  have hwf := ha.refs_wf cr h1
  have hsz : arenaClauseSize ar cr = (ar[cr + 2]?.getD 0#32).toNat := rfl
  have hdisj : ∀ x, cr + 2 ≤ x → x < cr + 3 + (ar[cr + 2]?.getD 0#32).toNat →
      ¬ Spec.Gates.ScrMaskNonBinBoth scr np nn x := fun x hlo hhi hx => by
    have h2 := hmem x hx
    have hlt : cr < x := by omega
    have hnext := arenaScanRefs_disjoint h1 h2 hlt
    omega
  exact ⟨hdisj (cr + 2) (by omega) (by omega),
    fun k hk => hdisj (cr + 3 + k) (by omega) (by omega)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

public theorem bveWeakenArrs_nodup : bveWeakenArrs.Nodup := by decide

public theorem bveWeakenUnitArrs_nodup : bveWeakenUnitArrs.Nodup := by decide

public theorem bveCommitArrs_nodup : bveCommitArrs.Nodup := by decide

public theorem elimVarArrs_nodup : elimVarArrs.Nodup := by decide

public theorem elimVarsArrs_nodup : elimVarsArrs.Nodup := by decide

public theorem eliminateArrs_nodup : eliminateArrs.Nodup := by decide

public theorem bveWeakenArrs_subset_elimVarArrs : bveWeakenArrs ⊆ elimVarArrs := by decide

public theorem bveWeakenUnitArrs_subset_elimVarArrs : bveWeakenUnitArrs ⊆ elimVarArrs := by decide

public theorem collectDenseArrs_subset_elimVarsArrs : collectDenseArrs ⊆ elimVarsArrs := by decide

public theorem elimVarsArrs_subset_eliminateArrs : elimVarsArrs ⊆ eliminateArrs := by decide

public theorem enterDenseArrs_subset_eliminateArrs : enterDenseArrs ⊆ eliminateArrs := by decide

public theorem resumeSparseArrs_subset_eliminateArrs : resumeSparseArrs ⊆ eliminateArrs := by decide

public theorem bveWeakItemOk_congr_refs {cur_vars alen : Nat}
    {ar ar' : List (BitVec 32)} {w : BitVec 32}
    (hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen)
    (h : BveWeakItemOk cur_vars alen ar w) :
    BveWeakItemOk cur_vars alen ar' w := by
  unfold BveWeakItemOk at h ⊢
  split at h <;> simp_all

namespace BveWeakenFrame

public theorem refl {h : FullHdr} (hel : h.extend_len.toNat ≤ h.extend_cap.toNat) :
    BveWeakenFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hel, rfl⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : BveWeakenFrame h₁ h₂) (h₂₃ : BveWeakenFrame h₂ h₃) :
    BveWeakenFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.wlen.trans h₁₂.wlen, h₂₃.trail_end.trans h₁₂.trail_end,
   h₂₃.propagated.trans h₁₂.propagated, h₂₃.cur_level.trans h₁₂.cur_level,
   h₂₃.dense_mode.trans h₁₂.dense_mode, h₂₃.fuel.trans h₁₂.fuel,
   h₂₃.inconsistent.trans h₁₂.inconsistent, h₂₃.oom.trans h₁₂.oom,
   h₂₃.tmp_len.trans h₁₂.tmp_len, h₂₃.min_clr_len.trans h₁₂.min_clr_len,
   h₂₃.delayed_len.trans h₁₂.delayed_len, h₂₃.d_cur.trans h₁₂.d_cur,
   h₂₃.d_val.trans h₁₂.d_val, h₂₃.extend_len_le,
   h₂₃.first_reducible.trans h₁₂.first_reducible⟩

end BveWeakenFrame

namespace BveCommitFrame

public theorem refl {h : FullHdr} (hl0 : h.cur_level = 0#64) : BveCommitFrame h h :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, hl0, Nat.le_refl _, rfl⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : BveCommitFrame h₁ h₂) (h₂₃ : BveCommitFrame h₂ h₃) :
    BveCommitFrame h₁ h₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.fuel.trans h₁₂.fuel, h₂₃.dense_mode.trans h₁₂.dense_mode,
   h₂₃.cur_level_zero, Nat.le_trans h₁₂.arena_len_le h₂₃.arena_len_le,
   h₂₃.first_reducible.trans h₁₂.first_reducible⟩

end BveCommitFrame

namespace ElimVarFrame

public theorem refl {h : FullHdr} (hel : h.extend_len.toNat ≤ h.extend_cap.toNat)
    (htl : h.tmp_len.toNat ≤ h.max_vars.toNat) (hl0 : h.cur_level = 0#64) :
    ElimVarFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hel, htl, Nat.le_refl _, rfl, hl0, rfl⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : ElimVarFrame h₁ h₂) (h₂₃ : ElimVarFrame h₂ h₃) :
    ElimVarFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars,
   h₂₃.min_clr_len.trans h₁₂.min_clr_len, h₂₃.delayed_len.trans h₁₂.delayed_len,
   h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val,
   h₂₃.extend_len_le, h₂₃.tmp_len_le, Nat.le_trans h₂₃.fuel_le h₁₂.fuel_le,
   h₂₃.dense_mode.trans h₁₂.dense_mode, h₂₃.cur_level_zero,
   h₂₃.first_reducible.trans h₁₂.first_reducible⟩

end ElimVarFrame

namespace ElimVarsFrame

public theorem refl {h : FullHdr} (hel : h.extend_len.toNat ≤ h.extend_cap.toNat)
    (htl : h.tmp_len.toNat ≤ h.max_vars.toNat) (hl0 : h.cur_level = 0#64) :
    ElimVarsFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hel, htl, Nat.le_refl _, rfl, hl0⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : ElimVarsFrame h₁ h₂) (h₂₃ : ElimVarsFrame h₂ h₃) :
    ElimVarsFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars,
   h₂₃.min_clr_len.trans h₁₂.min_clr_len, h₂₃.delayed_len.trans h₁₂.delayed_len,
   h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val,
   h₂₃.extend_len_le, h₂₃.tmp_len_le, Nat.le_trans h₂₃.fuel_le h₁₂.fuel_le,
   h₂₃.dense_mode.trans h₁₂.dense_mode, h₂₃.cur_level_zero⟩

end ElimVarsFrame

public theorem ElimVarFrame.toVarsFrame {h h' : FullHdr} (hfr : ElimVarFrame h h') :
    ElimVarsFrame h h' :=
  ⟨hfr.cfg, hfr.cur_vars, hfr.min_clr_len, hfr.delayed_len, hfr.d_cur, hfr.d_val,
   hfr.extend_len_le, hfr.tmp_len_le, hfr.fuel_le, hfr.dense_mode, hfr.cur_level_zero⟩

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
