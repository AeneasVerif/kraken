/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure, Semantic, & Framing Helpers for Definition DFb (`Proofs.Definition.FbHelpers`)

Shared pure `BitVec` / `Nat` arithmetic, `tarjan_mark` registration/clearing invariants,
semantic clause entailment & Kitten valuation bridge (`fbCertP`, `FbLitMap`), and `ArrSet`
carving helpers for `kissat_def_certify_unit` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `FullMem`, `0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## 1. Pure `BitVec`, Sign, Mask, & Capacity Helpers -/

public theorem fb_zext32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem fb_add1_toNat {x : BitVec 32} {lim : Nat}
    (hx : x.toNat < lim) (hl : lim < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  bv_omega

public theorem fb_mul4_div4 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

public theorem fb_bv8_slt_iff {v : BitVec 8} (h : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.slt (BitVec.signExtend 32 v) (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = true ↔
      v = 0xFF#8 := by
  rcases h with rfl | rfl | rfl <;> decide

public theorem fb_bv8_sgt_iff {v : BitVec 8} (h : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) (BitVec.signExtend 32 v) = true ↔
      v = 1#8 := by
  rcases h with rfl | rfl | rfl <;> decide

public theorem fb_bv8_eq0_iff {v : BitVec 8} (h : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.signExtend 32 v = BitVec.signExtend 32 (BitVec.truncate 8 0#32) ↔ v = 0#8 := by
  rcases h with rfl | rfl | rfl <;> decide

public theorem fb_mask_widx {side_mask j : BitVec 32}
    (hmask : side_mask = 1024#32 ∨ side_mask = 1040#32 ∨
      side_mask = 4002#32 ∨ side_mask = 4066#32)
    (hm7 : (side_mask = 1024#32 ∨ side_mask = 1040#32) → j.toNat < m7NegOff)
    (hj : j.toNat < m8NegOff) :
    (side_mask + (j >>> 5#32)).toNat < fidK6Base := by
  have hsh : (j >>> 5#32).toNat = j.toNat / 32 := by
    change (j >>> 5).toNat = j.toNat / 32
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold m7NegOff m8NegOff fidK6Base at *
  rcases hmask with rfl | rfl | rfl | rfl
  · have := hm7 (Or.inl rfl); bv_omega
  · have := hm7 (Or.inr rfl); bv_omega
  · bv_omega
  · bv_omega

public theorem fb_maxv_props {cap : Nat}
    (hne : BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars cap)) ≠ 0#32)
    (hk6 : ¬ ((1280#32 : BitVec 32) +
      (BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars cap)) <<< 1#32) < 4192#32)) :
    kittenMinScr ≤ cap ∧
    (BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars cap))).toNat = kittenMaxVars cap ∧
    512 ≤ kittenMaxVars cap ∧ kittenMaxVars cap ≤ 8192 ∧
    fidK6Base ≤ (kittenLayoutOfCap cap).k6Base := by
  have hpos : 0 < kittenMaxVars cap := by
    by_cases hp : 0 < kittenMaxVars cap
    · exact hp
    · exfalso
      have h0 : kittenMaxVars cap = 0 := by omega
      apply hne; simp [h0]
  obtain ⟨hge, hlo, hhi⟩ := kittenMaxVars_pos_bounds hpos
  have htr :
      (BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars cap))).toNat = kittenMaxVars cap := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : kittenMaxVars cap < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : kittenMaxVars cap < 2 ^ 32)]
  have hsh :
      (1280#32 + (BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars cap)) <<< 1#32)).toNat =
        1280 + 2 * kittenMaxVars cap := by
    have h1 : (BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars cap)) <<< 1#32).toNat =
        2 * kittenMaxVars cap := by
      change (BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars cap)) <<< 1).toNat =
        2 * kittenMaxVars cap
      rw [BitVec.toNat_shiftLeft, htr, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (1280#32 : BitVec 32).toNat = 1280 from rfl, h1,
      Nat.mod_eq_of_lt (by omega)]
  have hnot_lt : ¬ (1280 + 2 * kittenMaxVars cap < 4192) := by
    intro hlt; apply hk6; rw [BitVec.lt_def, hsh]; exact hlt
  have hbase : fidK6Base ≤ (kittenLayoutOfCap cap).k6Base := by
    dsimp only [kittenLayoutOfCap, KittenLayout.k6Base, fidK6Base]
    omega
  exact ⟨hge, htr, hlo, hhi, hbase⟩

/-! ## 2. `tarjan_mark` Registration & Clearing Invariants -/

/-- Bijection between registered local variable indices `[0, nv)` in `exp` (`wsort`) and
1-based marks in `tmk[0 ..< cur_vars)`. -/
@[expose] public def FbTmkReg (nv cur_vars : Nat) (exp tmk : List (BitVec 32)) : Prop :=
  nv ≤ 2 * cur_vars ∧
  (∀ i, i < nv → (exp[i]?.getD 0#32).toNat < cur_vars ∧
    (tmk[(exp[i]?.getD 0#32).toNat]?.getD 0#32).toNat = i + 1) ∧
  (∀ v, v < cur_vars → tmk[v]?.getD 0#32 ≠ 0#32 →
    ∃ i, i < nv ∧ (exp[i]?.getD 0#32).toNat = v ∧
      (tmk[v]?.getD 0#32).toNat = i + 1)

public theorem fb_tmkReg_init (cur_vars : Nat) (exp tmk : List (BitVec 32))
    (h0 : TmkZeroArr tmk cur_vars) : FbTmkReg 0 cur_vars exp tmk :=
  ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _), fun v hv hne => absurd (h0 v hv) hne⟩

public theorem fb_tmkReg_step {nv cur_vars v : Nat} {exp tmk : List (BitVec 32)}
    (hreg : FbTmkReg nv cur_vars exp tmk) (hnv : nv < 2 * cur_vars)
    (hv : v < cur_vars) (hz : tmk[v]?.getD 0#32 = 0#32)
    (hexp : nv < exp.length) (htmk : v < tmk.length) (hcv : 2 * cur_vars < 2 ^ 30) :
    FbTmkReg (nv + 1) cur_vars (exp.set nv (BitVec.ofNat 32 v))
      (tmk.set v (BitVec.ofNat 32 (nv + 1))) := by
  have hnv1 : nv + 1 < 2 ^ 32 := by omega
  have hv32 : v < 2 ^ 32 := by omega
  refine ⟨by omega, fun i hi => ?_, fun x hx hnz => ?_⟩
  · by_cases hin : i < nv
    · have hexpi := hreg.2.1 i hin
      have hne : (exp[i]?.getD 0#32).toNat ≠ v := by
        intro heq; have hnz := hexpi.2; rw [heq, hz] at hnz; simp at hnz
      have he1 : ((exp.set nv (BitVec.ofNat 32 v))[i]?.getD 0#32).toNat =
          (exp[i]?.getD 0#32).toNat := by simp [List.getElem?_set_ne (by omega : nv ≠ i)]
      rw [he1]
      have ht1 :
          ((tmk.set v (BitVec.ofNat 32 (nv + 1)))[(exp[i]?.getD 0#32).toNat]?.getD 0#32).toNat =
          (tmk[(exp[i]?.getD 0#32).toNat]?.getD 0#32).toNat := by
        simp [List.getElem?_set_ne (Ne.symm hne)]
      rw [ht1]; exact hexpi
    · have hieq : i = nv := by omega
      subst hieq; simp [hexp, htmk, Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt hnv1, hv]
  · by_cases hxv : x = v
    · subst hxv; exact ⟨nv, by omega, by simp [hexp, Nat.mod_eq_of_lt hv32],
        by simp [htmk, Nat.mod_eq_of_lt hnv1]⟩
    · have ht1 : (tmk.set v (BitVec.ofNat 32 (nv + 1)))[x]? = tmk[x]? :=
        List.getElem?_set_ne (Ne.symm hxv)
      rw [ht1] at hnz; rcases hreg.2.2 x hx hnz with ⟨i, hi, hexi, hti⟩
      exact ⟨i, by omega, by simpa [List.getElem?_set_ne (by omega : nv ≠ i)] using hexi,
        by simpa [ht1] using hti⟩

public theorem fb_tmkReg_congr {nv1 nv2 cv : Nat} {e1 e2 t1 t2 : List (BitVec 32)}
    (h : FbTmkReg nv1 cv e1 t1) (hn : nv1 = nv2) (he : e1 = e2) (ht : t1 = t2) :
    FbTmkReg nv2 cv e2 t2 := by
  subst hn he ht; exact h

/-- Partial-clearing invariant for `for (ci = k; ci < nv; ci++) tmk[exp[ci]] = 0;`. -/
@[expose] public def FbTmkClearInv (k nv cur_vars : Nat) (exp tmk : List (BitVec 32)) : Prop :=
  k ≤ nv ∧
  (∀ i, k ≤ i → i < nv → (exp[i]?.getD 0#32).toNat < cur_vars ∧
    (tmk[(exp[i]?.getD 0#32).toNat]?.getD 0#32).toNat = i + 1) ∧
  (∀ v, v < cur_vars → tmk[v]?.getD 0#32 ≠ 0#32 →
    ∃ i, k ≤ i ∧ i < nv ∧ (exp[i]?.getD 0#32).toNat = v ∧
      (tmk[v]?.getD 0#32).toNat = i + 1)

public theorem fb_tmkClear_init {nv cur_vars : Nat} {exp tmk : List (BitVec 32)}
    (hreg : FbTmkReg nv cur_vars exp tmk) : FbTmkClearInv 0 nv cur_vars exp tmk :=
  ⟨Nat.zero_le _, fun i _ hi => hreg.2.1 i hi,
   fun v hv hnz => by
     rcases hreg.2.2 v hv hnz with ⟨i, hi, hx, ht⟩
     exact ⟨i, Nat.zero_le _, hi, hx, ht⟩⟩

public theorem fb_tmkClear_step {k nv cur_vars : Nat} {exp tmk : List (BitVec 32)}
    (hinv : FbTmkClearInv k nv cur_vars exp tmk) (hk : k < nv)
    (hexp : k < exp.length) (htmk : cur_vars ≤ tmk.length) :
    FbTmkClearInv (k + 1) nv cur_vars exp (tmk.set (exp[k]'hexp).toNat 0#32) := by
  have hkinfo := hinv.2.1 k (Nat.le_refl k) hk
  have hkget : exp[k]?.getD 0#32 = exp[k]'hexp := by simp [List.getElem?_eq_getElem hexp]
  rw [hkget] at hkinfo
  have hklt : (exp[k]'hexp).toNat < tmk.length := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro i hki hi
    have hiinfo := hinv.2.1 i (by omega) hi
    refine ⟨hiinfo.1, ?_⟩
    have hne : (exp[k]'hexp).toNat ≠ (exp[i]?.getD 0#32).toNat := by
      intro heq; have h2 := hiinfo.2; rw [← heq, hkinfo.2] at h2; omega
    simpa [List.getElem?_set_ne hne] using hiinfo.2
  · intro v hv hnz
    have hnev : (exp[k]'hexp).toNat ≠ v := by
      intro heq; subst heq
      have hset : (tmk.set (exp[k]'hexp).toNat 0#32)[(exp[k]'hexp).toNat]? = some 0#32 :=
        List.getElem?_set_self hklt
      simp [hset] at hnz
    rw [List.getElem?_set_ne hnev] at hnz
    rcases hinv.2.2 v hv hnz with ⟨i, hki, hi, hexi, hti⟩
    have hki' : k + 1 ≤ i := by
      by_cases hkeq : i = k
      · subst hkeq; rw [hkget] at hexi; exact absurd hexi hnev
      · omega
    exact ⟨i, hki', hi, hexi, by simpa [List.getElem?_set_ne hnev] using hti⟩

public theorem fb_tmkClear_done {nv cur_vars : Nat} {exp tmk : List (BitVec 32)}
    (hinv : FbTmkClearInv nv nv cur_vars exp tmk) : TmkZeroArr tmk cur_vars := by
  intro v hv
  by_cases hz : tmk[v]?.getD 0#32 = 0#32
  · exact hz
  · rcases hinv.2.2 v hv hz with ⟨i, h1, h2, _, _⟩; omega

/-! ## 3. Semantic Entailment & Kitten Valuation Bridge -/

/-- Semantic model set for the Kitten unit-certification subproblem: local valuations `β`
induced by some model `α` of `F` that falsifies `unit`. -/
@[expose] public def fbCertP (F : List (List Nat)) (wsort : List (BitVec 32))
    (nv unit : Nat) : (Nat → Bool) → Prop :=
  fun β => ∃ α : Nat → Bool,
    (cnfOfClauses F).Sat α ∧
    (unit % 2 = 0 → α (unit / 2) = false) ∧
    (unit % 2 = 1 → α (unit / 2) = true) ∧
    ∀ kv, kv < nv → β kv = α (wsort[kv]?.getD 0#32).toNat

/-- Correspondence between a local Kitten literal `kl` and an original solver literal `ol`. -/
@[expose] public def FbLitMap (nv : Nat) (wsort : List (BitVec 32)) (kl ol : Nat) : Prop :=
  kl / 2 < nv ∧ (wsort[kl / 2]?.getD 0#32).toNat = ol / 2 ∧ kl % 2 = ol % 2

public theorem fb_litMap_build {nv cur_vars : Nat} {wsort tmk : List (BitVec 32)}
    (hreg : FbTmkReg nv cur_vars wsort tmk) (hnv : nv ≤ cur_vars)
    (hcv : 2 * cur_vars < 2 ^ 30) {l : BitVec 32} (hl : l.toNat < 2 * cur_vars)
    {tv : BitVec 32} (hnz : tv ≠ 0#32) (hle : tv.toNat ≤ nv)
    (htv : tmk[l.toNat / 2]?.getD 0#32 = tv) :
    let idx := tv - 1#32
    let kl := (idx <<< 1#32) ||| (l &&& 1#32)
    kl.toNat < 2 * nv ∧ FbLitMap nv wsort kl.toNat l.toNat := by
  have hv_lt : l.toNat / 2 < cur_vars := by omega
  have htnz : tmk[l.toNat / 2]?.getD 0#32 ≠ 0#32 := by rw [htv]; exact hnz
  rcases hreg.2.2 (l.toNat / 2) hv_lt htnz with ⟨i, hi, hws, hti⟩
  have hti' : tv.toNat = i + 1 := by rw [← htv]; exact hti
  have htv_bd : tv.toNat ≤ cur_vars := Nat.le_trans hle hnv
  have hidx : (tv - 1#32).toNat = i := by bv_omega
  have hand : (l &&& 1#32).toNat = l.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hkl : (((tv - 1#32) <<< 1#32) ||| (l &&& 1#32)).toNat = 2 * i + l.toNat % 2 := by
    have hsh : ((tv - 1#32) <<< 1#32).toNat = 2 * i := by
      change ((tv - 1#32) <<< 1).toNat = 2 * i
      rw [BitVec.toNat_shiftLeft, hidx, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_or, hsh, hand]
    apply Nat.eq_of_testBit_eq; intro b
    cases b with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have : (2 * i + l.toNat % 2) % 2 = l.toNat % 2 := by omega
      rw [this]; cases Nat.mod_two_eq_zero_or_one l.toNat with
      | inl h => simp [h]
      | inr h => simp [h]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1 : (l.toNat % 2) / 2 = 0 := by omega
      have h2 : (2 * i + l.toNat % 2) / 2 = i := by omega
      rw [h1, Nat.zero_testBit, Bool.or_false, h2, Nat.mul_div_right _ (by omega)]
  refine ⟨by rw [hkl]; omega, ⟨by rw [hkl]; omega, ?_, by rw [hkl]; omega⟩⟩
  rw [hkl, show (2 * i + l.toNat % 2) / 2 = i by omega]; exact hws

public theorem fb_entails_resolve_bin {F : CNF Nat} {u ot : Nat}
    (h1 : F.EntailsClause (cnfClause [u, ot]))
    (h2 : F.EntailsClause (cnfClause [ot ^^^ 1])) :
    F.EntailsClause (cnfClause [u]) := by
  rw [CNF.entails_clause_def] at h1 h2 ⊢
  intro α hsat
  have hc1 := (clause_sat_cnfClause_iff α [u, ot]).mp (h1 α hsat)
  have hneg := (sat_cnfClause_litNeg_iff α ot).mp (h2 α hsat)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
  rcases hc1 with ⟨x, rfl | rfl, hxs⟩
  · exact (sat_cnfClause_singleton α x).mpr hxs
  · exact absurd ((sat_cnfClause_singleton α x).mpr hxs) hneg

public theorem fb_mem_defArenaClauseLits_iff {ar : List (BitVec 32)} {cr : Nat}
    (hfit : cr + 3 + (ar[cr + 2]?.getD 0#32).toNat ≤ ar.length) {ol : Nat} :
    ol ∈ defArenaClauseLits ar cr ↔
      ∃ q < (ar[cr + 2]?.getD 0#32).toNat,
        ol = (ar[cr + 3 + q]?.getD 0#32).toNat := by
  let sz := (ar[cr + 2]?.getD 0#32).toNat
  have hlen : ((ar.drop (cr + 3)).take sz).length = sz := by
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  constructor
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨bv, hbv, rfl⟩
    rcases List.mem_iff_getElem.mp hbv with ⟨q, hq, hget⟩
    have hq_sz : q < sz := by rw [← hlen]; exact hq
    have hlt_ar : cr + 3 + q < ar.length := by omega
    refine ⟨q, hq_sz, ?_⟩
    rw [List.getElem?_eq_getElem hlt_ar, Option.getD_some]
    simp only [List.getElem_take, List.getElem_drop] at hget
    rw [hget]
  · rintro ⟨q, hq_sz, rfl⟩
    have hlt_ar : cr + 3 + q < ar.length := by omega
    have hq_t : q < ((ar.drop (cr + 3)).take sz).length := by rw [hlen]; exact hq_sz
    rw [List.getElem?_eq_getElem hlt_ar, Option.getD_some]
    refine List.mem_map.mpr ⟨ar[cr + 3 + q]'hlt_ar,
      List.mem_iff_getElem.mpr ⟨q, hq_t, ?_⟩, rfl⟩
    simp [List.getElem_take, List.getElem_drop]

public theorem fb_entails_large_all_false {F : List (List Nat)} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {nv trail_end unit cr : Nat}
    (hvals : DefValsOk F nv trail_end vals)
    (hcl : GateClauseOk ar nv cr)
    (hent : (cnfOfClauses F).EntailsClause (cnfClause (defArenaClauseLits ar cr)))
    (hcov : ∀ q < (ar[cr + 2]?.getD 0#32).toNat,
      let ol := (ar[cr + 3 + q]?.getD 0#32).toNat
      ol = unit ∨ vals[ol]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F).EntailsClause (cnfClause [unit]) := by
  rw [CNF.entails_clause_def]
  intro α hsat
  have hc := CNF.entails_clause_def.mp hent α hsat
  rcases (clause_sat_cnfClause_iff α _).mp hc with ⟨ol, hol_mem, hol_sat⟩
  rcases (fb_mem_defArenaClauseLits_iff hcl.1).mp hol_mem with ⟨q, hq_sz, rfl⟩
  have hol_lt : (ar[cr + 3 + q]?.getD 0#32).toNat < 2 * nv := hcl.2 q hq_sz
  rcases hcov q hq_sz with heq | h255
  · rw [heq] at hol_sat
    exact (sat_cnfClause_singleton α unit).mpr hol_sat
  · exfalso
    have hf := CNF.entails_clause_def.mp (hvals.2.2.1 _ hol_lt h255) α hsat
    have hneg := (sat_cnfClause_litNeg_iff α _).mp hf
    exact hneg ((sat_cnfClause_singleton α _).mpr hol_sat)

public theorem fb_semEntails_bin {F : List (List Nat)}
    {wsort : List (BitVec 32)} {nv unit kl ot : Nat}
    (hent : (cnfOfClauses F).EntailsClause (cnfClause [unit, ot]))
    (hmap : FbLitMap nv wsort kl ot) :
    kittenSemEntails (fbCertP F wsort nv unit) [kl] := by
  intro β ⟨α, hsat, hu0, hu1, hβ⟩
  have hc := (clause_sat_cnfClause_iff α [unit, ot]).mp
    (CNF.entails_clause_def.mp hent α hsat)
  have hu_false : ¬ CNF.Clause.Sat α (cnfClause [unit]) := by
    rw [sat_cnfClause_singleton]; dsimp only [litVar, litSign]
    cases hm : (unit % 2 == 1)
    · have hm0 : unit % 2 = 0 := by
        have : ¬ (unit % 2 = 1) := by intro h; simp [h] at hm
        omega
      simp [hu0 hm0]
    · simp [hu1 (Nat.beq_eq.mp hm)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨x, rfl | rfl, hxs⟩
  · exact absurd ((sat_cnfClause_singleton α x).mpr hxs) hu_false
  · rw [sat_cnfClause_singleton]; dsimp only [litVar, litSign] at hxs ⊢
    have hβ' := hβ (kl / 2) hmap.1
    rw [hmap.2.1] at hβ'
    rw [hβ', show (kl % 2 == 1) = (x % 2 == 1) by simp [hmap.2.2]]
    exact hxs

public theorem fb_semEntails_large {F : List (List Nat)} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {wsort tmp : List (BitVec 32)}
    {nv_cur trail_end nv unit sz cr : Nat}
    (hvals : DefValsOk F nv_cur trail_end vals)
    (hcl : GateClauseOk ar nv_cur cr)
    (hent : (cnfOfClauses F).EntailsClause (cnfClause (defArenaClauseLits ar cr)))
    (hsz : sz ≤ tmp.length)
    (hcov : ∀ q < (ar[cr + 2]?.getD 0#32).toNat,
      let ol := (ar[cr + 3 + q]?.getD 0#32).toNat
      ol = unit ∨ vals[ol]?.getD 0#8 = 0xFF#8 ∨
      ∃ j < sz, FbLitMap nv wsort (tmp[j]?.getD 0#32).toNat ol) :
    kittenSemEntails (fbCertP F wsort nv unit) ((tmp.take sz).map BitVec.toNat) := by
  intro β ⟨α, hsat, hu0, hu1, hβ⟩
  have hc := CNF.entails_clause_def.mp hent α hsat
  rcases (clause_sat_cnfClause_iff α _).mp hc with ⟨ol, hol_mem, hol_sat⟩
  rcases (fb_mem_defArenaClauseLits_iff hcl.1).mp hol_mem with ⟨q, hq_sz, rfl⟩
  have hol_lt : (ar[cr + 3 + q]?.getD 0#32).toNat < 2 * nv_cur := hcl.2 q hq_sz
  rcases hcov q hq_sz with h_eq | h_255 | ⟨j, hj, hmap⟩
  · exfalso
    rw [h_eq] at hol_sat
    dsimp only [litVar, litSign] at hol_sat
    cases hm : (unit % 2 == 1)
    · have hm0 : unit % 2 = 0 := by
        have : ¬ (unit % 2 = 1) := by intro h; simp [h] at hm
        omega
      simp [hm, hu0 hm0] at hol_sat
    · simp [hm, hu1 (Nat.beq_eq.mp hm)] at hol_sat
  · exfalso
    have hf := CNF.entails_clause_def.mp (hvals.2.2.1 _ hol_lt h_255) α hsat
    have hneg := (sat_cnfClause_litNeg_iff α _).mp hf
    exact hneg ((sat_cnfClause_singleton α _).mpr hol_sat)
  · refine (clause_sat_cnfClause_iff β _).mpr ⟨(tmp[j]?.getD 0#32).toNat, ?_, ?_⟩
    · have hj_t : j < (tmp.take sz).length := by rw [List.length_take_of_le hsz]; exact hj
      have hj_tmp : j < tmp.length := Nat.lt_of_lt_of_le hj hsz
      rw [List.getElem?_eq_getElem hj_tmp, Option.getD_some]
      refine List.mem_map.mpr ⟨tmp[j], List.mem_iff_getElem.mpr ⟨j, hj_t, ?_⟩, rfl⟩
      simp [List.getElem_take]
    · dsimp only [litVar, litSign] at hol_sat ⊢
      have hβ' := hβ ((tmp[j]?.getD 0#32).toNat / 2) hmap.1
      rw [hmap.2.1] at hβ'
      rw [hβ', show ((tmp[j]?.getD 0#32).toNat % 2 == 1) =
        ((ar[cr + 3 + q]?.getD 0#32).toNat % 2 == 1) by simp [hmap.2.2]]
      exact hol_sat

public theorem fb_P_unsat_entails_unit {F : List (List Nat)} {wsort : List (BitVec 32)}
    {nv unit : Nat} (hunsat : ∀ β, ¬ fbCertP F wsort nv unit β) :
    (cnfOfClauses F).EntailsClause (cnfClause [unit]) := by
  rw [CNF.entails_clause_def]; intro α hsat
  by_cases hsu : α (litVar unit) = !litSign unit
  · exact (sat_cnfClause_singleton α unit).mpr hsu
  · exfalso
    dsimp only [litVar, litSign] at hsu
    have hu0 : unit % 2 = 0 → α (unit / 2) = false := fun h => by
      have hn : (unit % 2 == 1) = false := by simp [h]
      rw [hn] at hsu; exact Bool.eq_false_iff.mpr hsu
    have hu1 : unit % 2 = 1 → α (unit / 2) = true := fun h => by
      have hn : (unit % 2 == 1) = true := by simp [h]
      rw [hn] at hsu; cases hb : α (unit / 2) <;> simp_all
    exact hunsat (fun kv => α (wsort[kv]?.getD 0#32).toNat)
      ⟨α, hsat, hu0, hu1, fun _ _ => rfl⟩

/-! ## 4. `ArrSet` Carving & `DefArrLensOk` / `DefHdrBounds` / `DefUnitStep` Helpers -/

public abbrev fbWorkArrs : List ArrayFieldTag :=
  [.values, .tmp_lits, .arena, .wsort, .tarjan_mark, .glue_used, .scratch_buf]

public abbrev fbUnitNonWorkArrs : List ArrayFieldTag :=
  defUnitArrs.filter (· ∉ fbWorkArrs)

public abbrev fbUnitNonAssignArrs : List ArrayFieldTag :=
  defUnitArrs.filter (· ∉ defAssignArrs)

public theorem fbWorkArrs_nodup : fbWorkArrs.Nodup := by decide
public theorem fbWorkArrs_sub_unit : fbWorkArrs ⊆ defUnitArrs := by decide

public theorem arrSet_fbWork_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h fbWorkArrs vs =
      (array (t := i8) h.values vs.values ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆
       array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.wsort vs.wsort ⋆
       array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [fbWorkArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem arrSet_carve_unit_work (h : FullHdr) (vs : ArrVals) :
    ArrSet h defUnitArrs vs =
      (ArrSet h fbWorkArrs vs ⋆ ArrSet h fbUnitNonWorkArrs vs) :=
  ArrSet.carve fbWorkArrs fbWorkArrs_sub_unit defUnitArrs_nodup fbWorkArrs_nodup

public theorem arrSet_carve_unit_assign (h : FullHdr) (vs : ArrVals) :
    ArrSet h defUnitArrs vs =
      (ArrSet h defAssignArrs vs ⋆ ArrSet h fbUnitNonAssignArrs vs) :=
  ArrSet.carve defAssignArrs defAssignArrs_sub_unit defUnitArrs_nodup defAssignArrs_nodup

public theorem arrSet_unitNonWork_congr_work (h : FullHdr) (vs : ArrVals)
    (tmp' wsort' tmk' gu' scr' : List (BitVec 32)) :
    ArrSet h fbUnitNonWorkArrs
      { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                glue_used := gu', scratch_buf := scr' } =
      ArrSet h fbUnitNonWorkArrs vs :=
  ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)

public theorem arrSet_unitNonAssign_congr_assign (h : FullHdr) (vs : ArrVals)
    (vals' phases' : List (BitVec 8)) (flags' lvl' rsns' trl' tpos' : List (BitVec 32)) :
    ArrSet h fbUnitNonAssignArrs
      { vs with values := vals', flags := flags', level := lvl', reason := rsns',
                trail := trl', trail_pos := tpos', phases := phases' } =
      ArrSet h fbUnitNonAssignArrs vs :=
  ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)

public theorem fb_defHdrBounds_set_fuel {h : FullHdr} (hb : DefHdrBounds h) (fuel' : BitVec 64) :
    DefHdrBounds (h.set_fuel fuel') :=
  { max_vars_lt := hb.max_vars_lt, arena_cap_lt := hb.arena_cap_lt
    scratch_cap_lt := hb.scratch_cap_lt, cur_vars_le := hb.cur_vars_le
    arena_len_le := hb.arena_len_le, trail_end_le := hb.trail_end_le
    cur_level_zero := hb.cur_level_zero, dense_mode_nz := hb.dense_mode_nz }

public theorem fb_defArrLensOk_work {h : FullHdr} {vs : ArrVals}
    (hlen : DefArrLensOk h defUnitArrs vs)
    {tmp' wsort' tmk' gu' scr' : List (BitVec 32)}
    (htmp : tmp'.length = h.max_vars.toNat) (hwsort : wsort'.length = 2 * h.max_vars.toNat)
    (htmk : tmk'.length = 2 * h.max_vars.toNat) (hgu : gu'.length = 64)
    (hscr : scr'.length = h.scratch_cap.toNat) :
    DefArrLensOk h defUnitArrs
      { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                glue_used := gu', scratch_buf := scr' } := by
  intro a ha
  cases a with
  | tmp_lits => exact htmp
  | wsort => exact hwsort
  | tarjan_mark => exact htmk
  | glue_used => exact hgu
  | scratch_buf => exact hscr
  | _ => exact hlen _ ha

public theorem fb_defUnitStep_work {F : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {fuel' : BitVec 64} {tmp' wsort' tmk' gu' scr' : List (BitVec 32)}
    (hfuel : fuel'.toNat ≤ h.fuel.toNat)
    (htmp : tmp'.length = h.max_vars.toNat) (hwsort : wsort'.length = 2 * h.max_vars.toNat)
    (htmk : tmk'.length = 2 * h.max_vars.toNat) (hgu : gu'.length = 64)
    (hscr : scr'.length = h.scratch_cap.toNat) :
    DefUnitStep F false (h, vs)
      (h.set_fuel fuel',
       { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                 glue_used := gu', scratch_buf := scr' }) :=
  DefUnitStep.workScr fuel' tmp' wsort' tmk' gu' scr' hfuel htmp hwsort htmk hgu hscr

end LeanQbe.T.Examples.Kissat.Proofs.Definition
