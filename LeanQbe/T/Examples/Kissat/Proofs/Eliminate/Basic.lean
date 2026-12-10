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

open Std.Sat Std.ExtHashMap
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

public theorem elim_pl_nl_eq (v : BitVec 32) (hv : v.toNat < 2 * dimacsBound) :
    (v <<< (1 : Nat)).toNat = 2 * v.toNat ∧
    ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  unfold dimacsBound at hv
  have h1 : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_or, h1, BitVec.toNat_ofNat]
    have h1m : 1 % 2 ^ 32 = 1 := rfl
    rw [h1m]
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_right]
      simp [show (2 * v.toNat + 1) % 2 = 1 by omega]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [Nat.mul_add_div (by omega : 0 < 2)]
  exact ⟨h1, h2⟩

public theorem elim_bv32_shl1_bv_eq (v : BitVec 32) (hv : v.toNat < 2 * dimacsBound) :
    (v <<< 1#32).toNat = 2 * v.toNat ∧
    ((v <<< 1#32) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  have hsh : v <<< 1#32 = v <<< (1 : Nat) := rfl
  rw [hsh]; exact elim_pl_nl_eq v hv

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

public theorem elim_m4_off (a : BitVec 64) (off : Nat) (i : BitVec 64) :
    (a + BitVec.ofNat 64 (4 * off)) + i * 4#64 = a + BitVec.ofNat 64 (4 * (off + i.toNat)) := by
  have h1 : BitVec.ofNat 64 (4 * (off + i.toNat)) =
      BitVec.ofNat 64 (4 * off) + i * 4#64 := by
    rw [Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_mul, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.mul_comm (BitVec.ofNat 64 4) i, ← BitVec.ofNat_mul]
  rw [h1, BitVec.add_assoc]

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

public theorem defArrLensOk_of_arrLensOk {h : FullHdr} {as : List ArrayFieldTag}
    {vs : ArrVals} (hsub : as ⊆ defGatesArrs) (hl : ArrLensOk h as vs) :
    DefArrLensOk h as vs := by
  intro a ha
  rw [hl a ha]
  have hmem := hsub ha
  cases a <;> first | rfl | exact absurd hmem (by decide)

public theorem defUnitStep_preserves_elimVar {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hb : DenseHdrBounds h) (hcap : ElimCapBounds h)
    (hlens : ArrLensOk h elimVarArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hlm : LitMarksClear h.max_vars.toNat vs.lit_mark)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hl0 : h.cur_level = 0#64)
    (hstep : DefUnitStep F_cur true (h, vs) (h', vs')) :
    ElimVarFrame h h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' elimVarArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ LitMarksClear h'.max_vars.toNat vs'.lit_mark ∧
    ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    vs'.arena = vs.arena ∧ h'.arena_len = h.arena_len ∧
    vs'.glue_used[23]? = vs.glue_used[23]? := by
  cases hstep with
  | @assignL0 _ _ lit flags' qp' qn' qs' hp' ps' sc' phases'
      unass' unfl' qsi' qss' qf' ql' hl' hlit hun hent hfl hqp hqn hqs hhp hps hsc hph =>
    have hdp : ArrLensOk h densePropArrs vs := fun a ha => hlens a (by
      have : densePropArrs ⊆ elimVarArrs := by decide
      exact this ha)
    have hl0w := hw.toLevel0 hl0
    have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
      level0WitnessInv_trail_end_lt_of_unassigned hl0w hlit hun
    have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
    have hcv := hb.cur_vars_le
    have hte_inc : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hl0' := level0WitnessInv_assignLvl0 hb hdp hl0w hlit hun hent hfl hph unass' unfl'
    have hw_dp := hl0'.2.2.toCore0
    let h' :=
      (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
        unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
        ql').set_heap_len hl'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        level := vs.level.set (lit.toNat / 2) 0#32
        reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases'
        q_prev := qp', q_next := qn', q_stamp := qs', heap := hp', pos := ps', score := sc' }
    have hw' : CoreWitnessInv F0 F_cur h' vs' :=
      coreWitnessInv_congr hw_dp rfl rfl rfl rfl rfl rfl hw_dp.inconsistent_sound
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hb' : DenseHdrBounds h' :=
      ⟨hl0'.1.max_vars_lt, hl0'.1.arena_cap_lt, hl0'.1.wcap_lt, hl0'.1.cur_vars_le,
       hl0'.1.arena_len_le, hl0'.1.wlen_le, hl0'.1.trail_end_le, hl0'.1.propagated_le⟩
    have hfr : ElimVarFrame h h' :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcap.extend_len_le, hcap.tmp_len_le,
       Nat.le_refl _, rfl, hl0, rfl⟩
    refine ⟨hfr, hb', ?_, hw', hlm, hnd, rfl, rfl, rfl⟩
    intro a ha
    by_cases hmem : a ∈ densePropArrs
    · have h0 := hl0'.2.1 a hmem
      cases a <;> first
        | exact h0 | exact hqp | exact hqn | exact hqs | exact hhp | exact hps | exact hsc
        | exact absurd hmem (by decide)
    · have h0 := hlens a ha
      cases a <;> first | exact h0 | exact absurd (by decide) hmem
  | @setInconsistent _ _ lit hlit hfalse hent =>
    have huns : (cnfOfClauses F_cur).Unsat :=
      dense_unsat_of_lit_neg hent (dense_vals_false_entails (hw.toLevel0 hl0) hlit hfalse)
    have hw' : CoreWitnessInv F0 F_cur (h.set_inconsistent 1#64) vs :=
      coreWitnessInv_congr hw rfl rfl rfl rfl rfl rfl (fun _ => huns)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hfr : ElimVarFrame h (h.set_inconsistent 1#64) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcap.extend_len_le, hcap.tmp_len_le,
       Nat.le_refl _, rfl, hl0, rfl⟩
    exact ⟨hfr, denseHdrBounds_set_inconsistent hb 1#64, hlens, hw', hlm, hnd, rfl, rfl, rfl⟩
  | @workScr _ _ fuel' tmp' wsort' tmk' gu' scr' hfuel htmp hwsort htmk hgu hscr hgu23 =>
    have hlens' : ArrLensOk (h.set_fuel fuel') elimVarArrs
        { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                  glue_used := gu', scratch_buf := scr' } := by
      intro a ha
      have h0 := hlens a ha
      cases a <;> simp only [arrset_simp, FullHdr.set_fuel] at h0 ⊢ <;>
        first | exact h0 | exact htmp | exact hwsort | exact htmk | exact hgu | exact hscr
    have hw' : CoreWitnessInv F0 F_cur (h.set_fuel fuel')
        { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                  glue_used := gu', scratch_buf := scr' } :=
      coreWitnessInv_congr hw rfl rfl rfl rfl rfl rfl hw.inconsistent_sound
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hfr : ElimVarFrame h (h.set_fuel fuel') :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcap.extend_len_le, hcap.tmp_len_le, hfuel, rfl, hl0, rfl⟩
    exact ⟨hfr, { hb with max_vars_lt := hb.max_vars_lt }, hlens', hw', hlm, hnd, rfl, rfl, hgu23⟩
  | @litMarkScr _ _ lm' scr' _ hlm_len hlm_clr hscr =>
    have hlens' : ArrLensOk h elimVarArrs { vs with lit_mark := lm', scratch_buf := scr' } := by
      intro a ha
      have h0 := hlens a ha
      cases a <;> simp only [arrset_simp] at h0 ⊢ <;>
        first | exact h0 | exact hlm_len | exact hscr
    have hw' : CoreWitnessInv F0 F_cur h { vs with lit_mark := lm', scratch_buf := scr' } :=
      coreWitnessInv_congr hw rfl rfl rfl rfl rfl rfl hw.inconsistent_sound
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hlm' : LitMarksClear h.max_vars.toNat lm' := fun l hl => hlm_clr l (by omega)
    exact ⟨ElimVarFrame.refl hcap.extend_len_le hcap.tmp_len_le hl0, hb, hlens', hw', hlm', hnd,
      rfl, rfl, rfl⟩

public theorem defUnitExt_preserves_elimVar {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hb : DenseHdrBounds h) (hcap : ElimCapBounds h)
    (hlens : ArrLensOk h elimVarArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hlm : LitMarksClear h.max_vars.toNat vs.lit_mark)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hl0 : h.cur_level = 0#64)
    (hext : DefUnitExt F_cur true (h, vs) (h', vs')) :
    ElimVarFrame h h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' elimVarArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ LitMarksClear h'.max_vars.toNat vs'.lit_mark ∧
    ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    vs'.arena = vs.arena ∧ h'.arena_len = h.arena_len ∧
    vs'.glue_used[23]? = vs.glue_used[23]? := by
  generalize hp1 : (h, vs) = st1 at hext
  generalize hp2 : (h', vs') = st2 at hext
  induction hext generalizing h' vs' with
  | refl =>
    rw [← hp1] at hp2; cases hp2
    exact ⟨ElimVarFrame.refl hcap.extend_len_le hcap.tmp_len_le hl0, hb, hlens, hw, hlm, hnd,
      rfl, rfl, rfl⟩
  | tail _ hstep ih =>
    cases hp2
    rename_i stMid _
    rcases stMid with ⟨hm, vsm⟩
    obtain ⟨hfr1, hb1, hlens1, hw1, hlm1, hnd1, har1, hal1, hgu1⟩ := ih rfl
    have hcap1 : ElimCapBounds hm :=
      { scratch_cap_lt := by
          have hsc : hm.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr1.cfg
          rw [hsc]; exact hcap.scratch_cap_lt
        extend_cap_lt := by
          have hec : hm.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr1.cfg
          rw [hec]; exact hcap.extend_cap_lt
        extend_len_le := hfr1.extend_len_le
        tmp_len_le := hfr1.tmp_len_le }
    obtain ⟨hfr2, hb2, hlens2, hw2, hlm2, hnd2, har2, hal2, hgu2⟩ :=
      defUnitStep_preserves_elimVar hb1 hcap1 hlens1 hw1 hlm1 hnd1 hfr1.cur_level_zero hstep
    exact ⟨hfr1.trans hfr2, hb2, hlens2, hw2, hlm2, hnd2, har2.trans har1, hal2.trans hal1,
      hgu2.trans hgu1⟩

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
