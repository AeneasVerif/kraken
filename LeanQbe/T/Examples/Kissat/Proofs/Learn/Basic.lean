/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure Helpers for `Proofs.Learn` (`Proofs.Learn.Basic`)

Provides pure BitVec, list, `ArrSet`, CNF, arena-scan, eager-subsumption `EagerSubsumeArenaRel`,
`LastLearnedWf`, and `SparseWatchesInv` preservation lemmas shared across `Proofs/Learn/`.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-! ## 1. Pure BitVec & Arithmetic Helpers -/

public theorem bv32_lshr_1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv32_zext64_lshr_1 (x : BitVec 32) :
    (x.setWidth 64 >>> 1#64).toNat = x.toNat / 2 := by
  have hx := x.isLt
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.shiftRight_eq_div_pow]

public theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have hx := x.isLt; bv_omega

public theorem bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem bv32_ofNat_toNat {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem arena_add2_toNat (cr : BitVec 32) :
    (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by
  have := cr.isLt; bv_omega

public theorem arena_add3_toNat (cr j : BitVec 32) :
    (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat = cr.toNat + 3 + j.toNat := by
  have := cr.isLt; have := j.isLt; bv_omega

public theorem i8_sext32_eq0 (v : BitVec 8) : v.signExtend 32 = 0#32 ↔ v = 0#8 := by
  revert v; decide

public theorem i8_eq1_slt0_sext32 : BitVec.slt 0#32 ((1#8 : BitVec 8).signExtend 32) = true := by
  decide

private theorem mask31_bit : ∀ i : Fin 32, (0x80000000#32)[i.val] = decide (i.val = 31) := by
  decide

private theorem maskLo31_bit : ∀ i : Fin 32, (0x7FFFFFFF#32)[i.val] = decide (i.val < 31) := by
  decide

private theorem maskGarb_bit : ∀ i : Fin 32, (0x00080000#32)[i.val] = decide (i.val = 19) := by
  decide

private theorem maskShrk_bit : ∀ i : Fin 32, (0x00800000#32)[i.val] = decide (i.val = 23) := by
  decide

private theorem maskUsed31_bit :
    ∀ i : Fin 32, (31#32 <<< 27)[i.val] = decide (27 ≤ i.val) := by
  decide

public theorem bin_rsn_mask_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31 - 1) :
    let rsn : BitVec 32 := (l &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    rsn ≠ 0xFFFFFFFF#32 ∧ (rsn &&& 0x80000000#32) ≠ 0#32 ∧
      (rsn &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  intro rsn
  have hbit31 : l[31] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (by omega : l.toNat < 2 ^ 31)]; rfl
  have hand_hi : (rsn &&& 0x80000000#32) = 0x80000000#32 := by
    ext i hi
    simp only [rsn, BitVec.getElem_and, BitVec.getElem_or, mask31_bit ⟨i, hi⟩]
    by_cases h31 : i = 31 <;> simp [h31]
  have hand_lo : (rsn &&& 0x7FFFFFFF#32) = l := by
    ext i hi
    simp only [rsn, BitVec.getElem_and, BitVec.getElem_or,
      mask31_bit ⟨i, hi⟩, maskLo31_bit ⟨i, hi⟩]
    by_cases h31 : i = 31
    · subst h31; simp [hbit31]
    · simp [h31, show i < 31 by omega]
  refine ⟨?_, ?_, congrArg BitVec.toNat hand_lo⟩
  · intro heq
    have := congrArg (fun x => x &&& 0x7FFFFFFF#32) heq
    rw [hand_lo] at this
    have hnat := congrArg BitVec.toNat this
    have hff : (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 := rfl
    rw [hff] at hnat; omega
  · rw [hand_hi]; decide

public theorem bv32_lit_lo31_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    (l &&& 0x7FFFFFFF#32) = l ∧ ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
      (l &&& 0x80000000#32) = 0#32 := by
  have hb31 : l[31] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt hl]; rfl
  have hlo : (l &&& 0x7FFFFFFF#32) = l := by
    ext i hi; simp only [BitVec.getElem_and, maskLo31_bit ⟨i, hi⟩]
    by_cases h31 : i = 31
    · subst h31; simp [hb31]
    · simp [show i < 31 by omega]
  have hhi : (l &&& 0x80000000#32) = 0#32 := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_zero, mask31_bit ⟨i, hi⟩]
    by_cases h31 : i = 31
    · subst h31; simp [hb31]
    · simp [h31]
  exact ⟨hlo, by rw [hlo]; exact hhi, hhi⟩

public theorem bv32_lit_neq_ff {l : BitVec 32} (hl : l.toNat < 2 ^ 31 - 1) :
    l ≠ 0xFFFFFFFF#32 := by
  intro heq; have h := congrArg BitVec.toNat heq
  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
  rw [hff] at h; omega

public theorem nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [← Nat.testBit_succ, Nat.testBit_xor, ← Nat.testBit_succ]
  have h1 : (1 : Nat).testBit (k + 1) = false := by
    rw [Nat.testBit_succ]; simp
  simp [h1]

public theorem nat_xor1_lt {l n : Nat} (h : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have := nat_xor1_div2 l; omega

public theorem nat_xor1_ne_self (l : Nat) : l ^^^ 1 ≠ l := by
  intro heq
  have h0 := congrArg (fun x => Nat.testBit x 0) heq
  simp at h0
  omega

public theorem nat_xor1_xor1 (l : Nat) : (l ^^^ 1) ^^^ 1 = l := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_xor]

public theorem getElem_congr_idx {α : Type _} {xs : List α} {i j : Nat}
    {hi : i < xs.length} {hj : j < xs.length} (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

public theorem list_bv8_eq_of_zero {xs ys : List (BitVec 8)} {n : Nat}
    (hx : xs.length = n) (hy : ys.length = n)
    (hxs : ∀ i < n, xs[i]?.getD 0#8 = 0#8) (hys : ∀ i < n, ys[i]?.getD 0#8 = 0#8) :
    xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hix hiy
  have hx0 := hxs i (hx ▸ hix); have hy0 := hys i (hy ▸ hiy)
  rw [List.getElem?_eq_getElem hix, Option.getD_some] at hx0
  rw [List.getElem?_eq_getElem hiy, Option.getD_some] at hy0
  exact hx0.trans hy0.symm

public theorem list_take1_eq {tmp : List (BitVec 32)} {u : BitVec 32}
    (h1 : 1 ≤ tmp.length) (h0 : tmp[0]? = some u) :
    (tmp.take 1).map BitVec.toNat = [u.toNat] := by
  cases tmp with
  | nil => simp at h1
  | cons x xs => simp at h0; subst h0; rfl

public theorem list_take2_eq {tmp : List (BitVec 32)} {u v : BitVec 32}
    (h2 : 2 ≤ tmp.length) (h0 : tmp[0]? = some u) (h1 : tmp[1]? = some v) :
    (tmp.take 2).map BitVec.toNat = [u.toNat, v.toNat] := by
  cases tmp with
  | nil => simp at h2
  | cons x xs =>
    cases xs with
    | nil => simp at h2
    | cons y ys => simp at h0 h1; subst h0; subst h1; rfl

public theorem bv32_or_garb_shrk (hdr : BitVec 32) :
    ((hdr ||| 0x00080000#32) &&& 0x00800000#32) = (hdr &&& 0x00800000#32) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, maskGarb_bit ⟨i, hi⟩, maskShrk_bit ⟨i, hi⟩]
  by_cases h23 : i = 23 <;> simp [h23]

public theorem bv32_or_garb_is_garb (hdr : BitVec 32) :
    ((hdr ||| 0x00080000#32) &&& 0x00080000#32) ≠ 0#32 := by
  intro h
  have h19 := congrArg (·[19]) h
  simp [BitVec.getElem_and, BitVec.getElem_or] at h19

public theorem bv32_or_used31_garb (hdr : BitVec 32) :
    ((hdr ||| (31#32 <<< 27)) &&& 0x00080000#32) = (hdr &&& 0x00080000#32) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, maskUsed31_bit ⟨i, hi⟩, maskGarb_bit ⟨i, hi⟩]
  by_cases h19 : i = 19 <;> simp [h19]

public theorem bv32_or_used31_shrk (hdr : BitVec 32) :
    ((hdr ||| (31#32 <<< 27)) &&& 0x00800000#32) = (hdr &&& 0x00800000#32) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, maskUsed31_bit ⟨i, hi⟩, maskShrk_bit ⟨i, hi⟩]
  by_cases h23 : i = 23 <;> simp [h23]

/-! ## 2. Pure `ArrSet` Carve / Merge / Patch Helpers -/

/-- Patch `vs` on tags in `sub` from `vs'`, keeping all tags outside `sub` from `vs`. -/
@[expose] public def patchArrs (vs : ArrVals) (sub : List ArrayFieldTag) (vs' : ArrVals) :
    ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a

public theorem patchArrs_mem (vs : ArrVals) (sub : List ArrayFieldTag) (vs' : ArrVals)
    {a : ArrayFieldTag} (ha : a ∈ sub) :
    (patchArrs vs sub vs') a = vs' a := by
  simp [patchArrs, ha]

public theorem patchArrs_not_mem (vs : ArrVals) (sub : List ArrayFieldTag) (vs' : ArrVals)
    {a : ArrayFieldTag} (ha : a ∉ sub) :
    (patchArrs vs sub vs') a = vs a := by
  simp [patchArrs, ha]

public theorem arrSet_carve_mem {h : FullHdr} {as sub : List ArrayFieldTag} {vs : ArrVals}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hm : (P ⋆ ArrSet h as vs ⋆ R) m) :
    (P ⋆ ArrSet h sub vs ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd_as hnd_sub] at hm
  simp only [sep_assoc] at hm ⊢
  exact hm

public theorem arrSet_merge_mem {h h' : FullHdr} {as sub : List ArrayFieldTag} {vs vs' : ArrVals}
    {P R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hcfg : h.CfgEq h') (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm' : (P ⋆ ArrSet h' sub vs' ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m') :
    (P ⋆ ArrSet h' as vs' ⋆ R) m' := by
  have hrem : ArrSet h (as.filter (· ∉ sub)) vs = ArrSet h' (as.filter (· ∉ sub)) vs' := by
    rw [ArrSet.congr_hdr hcfg]
    exact (ArrSet.congr_vals fun a ha => hun a (by simp at ha; exact ha.2)).symm
  rw [hrem] at hm'
  rw [ArrSet.carve sub hsub hnd_as hnd_sub]
  simp only [sep_assoc] at hm' ⊢
  exact hm'

public theorem arrSet_merge_patch_mem {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {P R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup) (hcfg : h.CfgEq h')
    (hm' : (P ⋆ ArrSet h' sub vs' ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m') :
    (P ⋆ ArrSet h' as (patchArrs vs sub vs') ⋆ R) m' := by
  have hsub_eq : ArrSet h' sub vs' = ArrSet h' sub (patchArrs vs sub vs') :=
    (ArrSet.congr_vals fun a ha => patchArrs_mem vs sub vs' ha).symm
  rw [hsub_eq] at hm'
  exact arrSet_merge_mem hsub hnd_as hnd_sub hcfg
    (fun a ha => patchArrs_not_mem vs sub vs' ha) hm'

public theorem arrSet_extract_mem {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} {P R : Mem 64 → Prop} {m : Mem 64} (ha : a ∈ as)
    (hm : (P ⋆ ArrSet h as vs ⋆ R) m) :
    (P ⋆ arrAtom h a vs ⋆ (ArrSet h (as.erase a) vs ⋆ R)) m := by
  rw [ArrSet.extract ha] at hm
  simp only [sep_assoc] at hm ⊢
  exact hm

public theorem arrSet_insert_mem {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)} {P R : Mem 64 → Prop} {m' : Mem 64}
    (ha : a ∈ as) (hnd : as.Nodup) (hcfg : h.CfgEq h')
    (hm' : (P ⋆ arrAtom h' a (vs.set a xs) ⋆ (ArrSet h (as.erase a) vs ⋆ R)) m') :
    (P ⋆ ArrSet h' as (vs.set a xs) ⋆ R) m' := by
  have hnin : a ∉ as.erase a := hnd.not_mem_erase
  have hrem : ArrSet h (as.erase a) vs = ArrSet h' (as.erase a) (vs.set a xs) := by
    rw [ArrSet.congr_hdr hcfg, ArrSet.set_of_not_mem hnin xs]
  rw [hrem] at hm'
  rw [ArrSet.extract ha]
  simp only [sep_assoc] at hm' ⊢
  exact hm'

/-! ## 3. Pure CNF / Resolution Helpers -/

/-- Binary resolution: from `(not_lit ^^^ 1, ot)` and `(not_lit, blk)`, derive `(blk, ot)`. -/
public theorem bin_resolve {F : CNF Nat} {not_lit ot blk : Nat}
    (h1 : F.EntailsClause (cnfClause [not_lit ^^^ 1, ot]))
    (h2 : F.EntailsClause (cnfClause [not_lit, blk])) :
    F.EntailsClause (cnfClause [blk, ot]) := by
  rw [CNF.entails_clause_def] at h1 h2 ⊢
  intro α hα
  have hs1 := h1 α hα; have hs2 := h2 α hα
  simp only [clause_sat_cnfClause_iff, List.mem_cons, List.not_mem_nil, or_false] at hs1 hs2 ⊢
  rcases hs1 with ⟨l1, hl1_eq, hl1⟩ <;> rcases hs2 with ⟨l2, hl2_eq, hl2⟩
  rcases hl1_eq with hl1_eq | hl1_eq <;> rcases hl2_eq with hl2_eq | hl2_eq <;>
    (try rw [hl1_eq] at hl1) <;> (try rw [hl2_eq] at hl2)
  · exfalso
    have hsat1 : (cnfClause [litNeg not_lit]).Sat α :=
      (sat_cnfClause_singleton α (not_lit ^^^ 1)).mpr hl1
    have hsat2 : (cnfClause [not_lit]).Sat α := (sat_cnfClause_singleton α not_lit).mpr hl2
    exact absurd hsat2 ((sat_cnfClause_litNeg_iff α not_lit).mp hsat1)
  · exact ⟨_, Or.inl rfl, hl2⟩
  · exact ⟨_, Or.inr rfl, hl1⟩
  · exact ⟨_, Or.inl rfl, hl2⟩

public theorem unsat_of_level0_bin_conflict {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : LearnOtfsCoreInvW F0 F_cur h vs) {l0 l1 : Nat}
    (h0lt : l0 < 2 * h.cur_vars.toNat) (h1lt : l1 < 2 * h.cur_vars.toNat)
    (hl0 : (vs.level[l0 / 2]?.getD 0#32).toNat = 0)
    (hl1 : (vs.level[l1 / 2]?.getD 0#32).toNat = 0)
    (hf0 : vs.values[l0]?.getD 0#8 = 0xFF#8) (hf1 : vs.values[l1]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0, l1])) : F0.Unsat := by
  refine hw.ext_sound.2
    (unsat_of_entails_nil (entails_of_mem_or_false hent fun l hl => Or.inr ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · obtain ⟨i, hi, hieq⟩ := (hw.vals_false_iff l h0lt).mp hf0
    have hs := hw.level0_sound i hi (by rw [hieq, nat_xor1_div2]; exact hl0)
    rwa [hieq] at hs
  · obtain ⟨i, hi, hieq⟩ := (hw.vals_false_iff l h1lt).mp hf1
    have hs := hw.level0_sound i hi (by rw [hieq, nat_xor1_div2]; exact hl1)
    rwa [hieq] at hs

public theorem unsat_of_level0_large_conflict {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : LearnOtfsCoreInvW F0 F_cur h vs) {cref : Nat}
    (href : cref ∈ arenaClauseRefs h vs.arena) (hg : arenaClauseGarb vs.arena cref = false)
    (hfals : ∀ l ∈ arenaClauseLits vs.arena cref,
      vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0) : F0.Unsat := by
  refine hw.ext_sound.2 (unsat_of_entails_nil
    (entails_of_mem_or_false (hw.arena.entails cref href hg) fun l hl => Or.inr ?_))
  obtain ⟨hf, hlv⟩ := hfals l hl
  obtain ⟨i, hi, hieq⟩ := (hw.vals_false_iff l (hw.arena.lits_lt cref href hg l hl)).mp hf
  have hs := hw.level0_sound i hi (by rw [hieq, nat_xor1_div2]; exact hlv)
  rwa [hieq] at hs

/-! ## 4. Pure Arena Scan & Mutation Helpers -/

public theorem arenaSkipShrk_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat}, p ≤ alen →
      p ≤ arenaSkipShrk ar alen p fuel ∧ arenaSkipShrk ar alen p fuel ≤ alen
  | _, 0, hp => by unfold arenaSkipShrk; omega
  | p, fuel + 1, hp => by
    unfold arenaSkipShrk; split
    · split
      · have ih := arenaSkipShrk_bounds (ar := ar) (alen := alen) (p := p + 1) (fuel := fuel)
          (by omega)
        omega
      · omega
    · omega

public theorem arenaSkipShrk_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat},
      (∀ k, p ≤ k → k < arenaSkipShrk ar1 alen p fuel → ar2[k]? = ar1[k]?) →
      arenaSkipShrk ar2 alen p fuel = arenaSkipShrk ar1 alen p fuel
  | _, 0, _ => rfl
  | p, fuel + 1, h => by
    unfold arenaSkipShrk; split
    · rename_i hpa
      have hp_lt : p < arenaSkipShrk ar1 alen p (fuel + 1) := by
        unfold arenaSkipShrk; simp only [hpa, ↓reduceIte]; split
        · have hb := arenaSkipShrk_bounds (ar := ar1) (alen := alen) (p := p + 1) (fuel := fuel)
            (by omega)
          omega
        · omega
      have hpeq : ar2[p]? = ar1[p]? := h p (Nat.le_refl _) hp_lt
      rw [hpeq]; split
      · rename_i hne
        refine arenaSkipShrk_congr fun k hk1 hk2 => h k (by omega) ?_
        unfold arenaSkipShrk; simp only [hpa, hne, ↓reduceIte, ne_eq, not_false_eq_true]; exact hk2
      · rfl
    · rfl

public theorem arenaSkipShrk_hits_sentinel {ar : List (BitVec 32)} {alen t : Nat} :
    ∀ {fuel p : Nat}, p ≤ t → t < alen → ar[t]? = some 0xFFFFFFFF#32 → t - p + 1 ≤ fuel →
      ∃ t0, p ≤ t0 ∧ t0 ≤ t ∧ arenaSkipShrk ar alen p fuel = t0 + 1 ∧
        ar[t0]? = some 0xFFFFFFFF#32
  | 0, _, _, _, _, hf => by omega
  | fuel + 1, p, hpt, hta, hsent, hf => by
    have hpa : p < alen := by omega
    unfold arenaSkipShrk; simp only [hpa, ↓reduceIte]; split
    · rename_i hne
      have hp_ne : p ≠ t := by rintro rfl; simp [hsent] at hne
      obtain ⟨t0, h1, h2, h3, h4⟩ := arenaSkipShrk_hits_sentinel (ar := ar) (alen := alen)
        (t := t) (fuel := fuel) (p := p + 1) (by omega) hta hsent (by omega)
      exact ⟨t0, by omega, h2, h3, h4⟩
    · rename_i heq
      have heqv : ar[p]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
        Classical.byContradiction fun hn => heq hn
      have hlen_t : t < ar.length := (List.getElem?_eq_some_iff.mp hsent).1
      have hp_some : ar[p]? = some (ar[p]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [hp_some, Option.getD_some] at heqv
      exact ⟨p, Nat.le_refl p, hpt, rfl, by rw [hp_some, heqv]⟩

public theorem arenaNextOff_bounds {ar : List (BitVec 32)} {alen cref : Nat}
    (hle : cref + 3 ≤ alen) :
    cref < arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ alen := by
  unfold arenaNextOff
  have hnot : ¬ (cref + 3 > alen) := by omega
  simp only [hnot, ↓reduceIte]; split
  · exact ⟨by omega, by omega⟩
  · split
    · rename_i hle_p _
      have hb := arenaSkipShrk_bounds (ar := ar) (alen := alen)
        (p := cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)
        (fuel := alen - (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)) (by omega)
      omega
    · exact ⟨by omega, by omega⟩

public theorem arenaNextOff_congr_block {ar1 ar2 : List (BitVec 32)} {alen r : Nat}
    (h0 : ar2[r]? = ar1[r]?) (h2 : ar2[r + 2]? = ar1[r + 2]?)
    (hpad : ∀ k, r + 3 + (ar1[r + 2]?.getD 0#32).toNat ≤ k →
      k < arenaNextOff ar1 alen r → ar2[k]? = ar1[k]?) :
    arenaNextOff ar2 alen r = arenaNextOff ar1 alen r := by
  unfold arenaNextOff; split
  · rfl
  · rename_i hnot; simp only [h0, h2]; split
    · rfl
    · split
      · rename_i hle_p hshrk
        refine arenaSkipShrk_congr fun k hk1 hk2 => hpad k hk1 ?_
        unfold arenaNextOff
        simp only [hnot, ↓reduceIte, hle_p, hshrk, ne_eq, not_false_eq_true]; exact hk2
      · rfl

public theorem arenaNextOff_congr_shrk {ar1 ar2 : List (BitVec 32)} {alen r : Nat}
    (hsh : (ar2[r]?.getD 0#32 &&& 0x00800000#32) = (ar1[r]?.getD 0#32 &&& 0x00800000#32))
    (h2 : ar2[r + 2]? = ar1[r + 2]?)
    (hpad : ∀ k, r + 3 + (ar1[r + 2]?.getD 0#32).toNat ≤ k →
      k < arenaNextOff ar1 alen r → ar2[k]? = ar1[k]?) :
    arenaNextOff ar2 alen r = arenaNextOff ar1 alen r := by
  unfold arenaNextOff; split
  · rfl
  · rename_i hnot; simp only [h2, hsh]; split
    · rfl
    · split
      · rename_i hle_p hshrk
        refine arenaSkipShrk_congr fun k hk1 hk2 => hpad k hk1 ?_
        unfold arenaNextOff
        simp only [hnot, ↓reduceIte, hle_p, hshrk, ne_eq, not_false_eq_true]; exact hk2
      · rfl

public theorem arenaNextOff_hits_sentinel {ar : List (BitVec 32)} {alen r t : Nat}
    (hr3 : r + 3 ≤ alen) (hshrk : (ar[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32)
    (ht1 : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t) (ht2 : t < alen)
    (hsent : ar[t]? = some 0xFFFFFFFF#32) :
    ∃ t0, r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t0 ∧ t0 ≤ t ∧
      arenaNextOff ar alen r = t0 + 1 ∧ ar[t0]? = some 0xFFFFFFFF#32 := by
  have hnot1 : ¬ (r + 3 > alen) := by omega
  have hnot2 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen) := by omega
  unfold arenaNextOff
  simp only [hnot1, hnot2, hshrk, ↓reduceIte, ne_eq, not_false_eq_true]
  exact arenaSkipShrk_hits_sentinel ht1 ht2 hsent (by omega)

public theorem arenaScanRefs_mem_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, r ∈ arenaScanRefs ar alen pos fuel → pos ≤ r ∧ r + 3 ≤ alen
  | 0, _, _, h => by simp [arenaScanRefs] at h
  | fuel + 1, pos, r, h => by
    unfold arenaScanRefs at h; split at h
    · rename_i hle; simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact ⟨Nat.le_refl _, hle⟩
      · have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
        have ih := arenaScanRefs_mem_bounds hrest; omega
    · simp at h

public theorem arenaScanRefs_disjoint {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r1 r2 : Nat},
      r1 ∈ arenaScanRefs ar alen pos fuel → r2 ∈ arenaScanRefs ar alen pos fuel →
      r1 < r2 → arenaNextOff ar alen r1 ≤ r2
  | 0, _, _, _, h1, _, _ => by simp [arenaScanRefs] at h1
  | fuel + 1, pos, r1, r2, h1, h2, hlt => by
    unfold arenaScanRefs at h1 h2; split at h1
    · rename_i hle; simp only [hle, ↓reduceIte, List.mem_cons] at h1 h2
      have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
      · omega
      · exact (arenaScanRefs_mem_bounds h2').1
      · have hb1 := arenaScanRefs_mem_bounds h1'; omega
      · exact arenaScanRefs_disjoint h1' h2' hlt
    · simp at h1

public theorem arenaScanRefs_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos : Nat},
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 alen pos fuel = arenaScanRefs ar1 alen pos fuel
  | 0, _, _ => rfl
  | fuel + 1, pos, h => by
    unfold arenaScanRefs; split
    · rename_i hle
      have heq := h pos (by simp [arenaScanRefs, hle])
      rw [heq]
      rw [arenaScanRefs_congr (ar1 := ar1) (ar2 := ar2) (alen := alen) (fuel := fuel)
        (pos := arenaNextOff ar1 alen pos)
        fun r hr => h r (by simp [arenaScanRefs, hle, hr])]
    · rfl

public theorem arenaClauseRefs_congr {h : FullHdr} {ar1 ar2 : List (BitVec 32)}
    (heq : ∀ r ∈ arenaClauseRefs h ar1,
      arenaNextOff ar2 h.arena_len.toNat r = arenaNextOff ar1 h.arena_len.toNat r) :
    arenaClauseRefs h ar2 = arenaClauseRefs h ar1 :=
  arenaScanRefs_congr heq

public theorem arenaStruct_disjoint {h : FullHdr} {ar : List (BitVec 32)}
    (ha : ArenaStructInv h ar) {r1 r2 : Nat}
    (h1 : r1 ∈ arenaClauseRefs h ar) (h2 : r2 ∈ arenaClauseRefs h ar) (hlt : r1 < r2) :
    r1 + 3 + arenaClauseSize ar r1 ≤ r2 :=
  Nat.le_trans (ha.refs_wf r1 h1).2.2.1 (arenaScanRefs_disjoint h1 h2 hlt)

public theorem mem_arenaClauseLits {ar : List (BitVec 32)} {r j : Nat}
    (hj : j < arenaClauseSize ar r) (hb : r + 3 + j < ar.length) :
    (ar[r + 3 + j]?.getD 0#32).toNat ∈ arenaClauseLits ar r := by
  unfold arenaClauseLits
  rw [List.mem_map]
  refine ⟨ar[r + 3 + j]'hb, ?_, ?_⟩
  · rw [List.mem_iff_getElem]
    refine ⟨j, ?_, ?_⟩
    · rw [List.length_take, List.length_drop]; omega
    · rw [List.getElem_take, List.getElem_drop]
  · rw [List.getElem?_eq_getElem hb, Option.getD_some]

public theorem arenaClauseLits_mem_iff {ar : List (BitVec 32)} {r l : Nat} :
    l ∈ arenaClauseLits ar r →
      ∃ j < arenaClauseSize ar r,
        r + 3 + j < ar.length ∧ (ar[r + 3 + j]?.getD 0#32).toNat = l := by
  intro hmem
  unfold arenaClauseLits at hmem
  obtain ⟨el, hel, hle⟩ := List.mem_map.mp hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hel
  rw [List.length_take, List.length_drop] at hj
  have hlt : j < arenaClauseSize ar r := by omega
  have hb : r + 3 + j < ar.length := by omega
  refine ⟨j, hlt, hb, ?_⟩
  rw [List.getElem_take, List.getElem_drop] at hle
  rw [List.getElem?_eq_getElem hb, Option.getD_some]
  exact hle

public theorem arenaClauseLits_eq_of_hold {ar1 ar2 : List (BitVec 32)} {r : Nat}
    (hb1 : r + 3 + arenaClauseSize ar1 r ≤ ar1.length)
    (hb2 : r + 3 + arenaClauseSize ar2 r ≤ ar2.length)
    (hsz : arenaClauseSize ar2 r = arenaClauseSize ar1 r)
    (hhold : ∀ q < arenaClauseSize ar1 r, ar2[r + 3 + q]? = ar1[r + 3 + q]?) :
    arenaClauseLits ar2 r = arenaClauseLits ar1 r := by
  unfold arenaClauseLits
  rw [hsz]
  congr 1
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro q hq1 hq2
    have hq : q < arenaClauseSize ar1 r := by simp [List.length_take] at hq1; omega
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
    have heq := hhold q hq
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
    exact Option.some.inj heq

/-! ## 5. Eager Subsumption Arena-Transition & `LastLearnedWf` Lemmas -/

/-- Setting `PH_GARB` on a non-active-reason clause ref establishes one step of
`EagerSubsumeArenaRel`. -/
public theorem markGarb_eagerSubsumeArenaRel {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns ar : List (BitVec 32)} {cref : Nat}
    (hal_le : h.arena_len.toNat ≤ ar.length) (ha : ArenaStructInv h ar)
    (href : cref ∈ arenaClauseRefs h ar) (hng_c : arenaClauseGarb ar cref = false)
    (hnonact : ¬ ∃ l ∈ arenaClauseLits ar cref,
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 1#8 ∧
      0 < (lvl[l / 2]?.getD 0#32).toNat ∧
      (rsns[l / 2]?.getD 0xFFFFFFFF#32).toNat = cref) :
    let ar' := ar.set cref (arenaHdr ar cref ||| 0x00080000#32)
    EagerSubsumeArenaRel h vals lvl rsns ar ar' := by
  intro ar'
  have hwf_c := ha.refs_wf cref href
  have hc_lt : cref < ar.length := by omega
  have hshrk_eq : ∀ r ∈ arenaClauseRefs h ar,
      (arenaHdr ar' r &&& 0x00800000#32) = (arenaHdr ar r &&& 0x00800000#32) := by
    intro r _
    unfold arenaHdr ar'
    by_cases hr : r = cref
    · subst hr; rw [List.getElem?_set_self hc_lt, Option.getD_some]; exact bv32_or_garb_shrk _
    · rw [List.getElem?_set_ne (Ne.symm hr)]
  have hsrch_eq : ∀ r ∈ arenaClauseRefs h ar, ar'[r + 1]? = ar[r + 1]? := by
    intro r hr
    dsimp only [ar']
    have hne : r + 1 ≠ cref := by
      by_cases hrc : r = cref
      · omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaStruct_disjoint ha hr href hlt; omega
        · omega
    exact List.getElem?_set_ne hne.symm
  have hsz_eq : ∀ r ∈ arenaClauseRefs h ar, arenaClauseSize ar' r = arenaClauseSize ar r := by
    intro r hr
    unfold arenaClauseSize ar'
    have hne : r + 2 ≠ cref := by
      by_cases hrc : r = cref
      · omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaStruct_disjoint ha hr href hlt; omega
        · omega
    rw [List.getElem?_set_ne hne.symm]
  have hnxt_eq : ∀ r ∈ arenaClauseRefs h ar,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff ar h.arena_len.toNat r := by
    intro r hr
    refine arenaNextOff_congr_shrk (hshrk_eq r hr) ?_ ?_
    · have hne : r + 2 ≠ cref := by
        by_cases hrc : r = cref
        · omega
        · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
          · have := arenaStruct_disjoint ha hr href hlt; omega
          · omega
      exact List.getElem?_set_ne hne.symm
    · intro k hk1 hk2
      have hne : k ≠ cref := by
        by_cases hrc : r = cref
        · omega
        · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
          · have hdn := arenaScanRefs_disjoint hr href hlt; omega
          · omega
      exact List.getElem?_set_ne hne.symm
  have hrefs_eq : arenaClauseRefs h ar' = arenaClauseRefs h ar := arenaClauseRefs_congr hnxt_eq
  have hlits_eq : ∀ r ∈ arenaClauseRefs h ar, arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    have hbd_r : r + 3 + arenaClauseSize ar r ≤ ar.length := by
      have := hwf.2.2.1; have := hwf.2.2.2.1; omega
    have hbd_r' : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz_eq r hr]; simp [ar']; exact hbd_r
    refine arenaClauseLits_eq_of_hold hbd_r hbd_r' (hsz_eq r hr) fun q hq => ?_
    have hne : r + 3 + q ≠ cref := by
      by_cases hrc : r = cref
      · omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaStruct_disjoint ha hr href hlt; omega
        · omega
    exact List.getElem?_set_ne hne.symm
  have hsent_pres : ∀ t < h.arena_len.toNat,
      ar[t]? = some 0xFFFFFFFF#32 → ar'[t]? = some 0xFFFFFFFF#32 := by
    intro t _ ht
    by_cases htc : t = cref
    · subst htc
      have : arenaClauseGarb ar t = true := by
        unfold arenaClauseGarb arenaHdr
        rw [ht, Option.getD_some]; decide
      rw [hng_c] at this; cases this
    · dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm htc)]; exact ht
  have hgarb_mono : ∀ r ∈ arenaClauseRefs h ar,
      arenaClauseGarb ar' r = false → arenaClauseGarb ar r = false := by
    intro r _ hng
    by_cases hrc : r = cref
    · subst hrc
      unfold arenaClauseGarb arenaHdr ar' at hng
      rw [List.getElem?_set_self hc_lt, Option.getD_some] at hng
      have h1 : ((arenaHdr ar r ||| 0x00080000#32) &&& 0x00080000#32) = 0#32 := by
        simpa [bne_iff_ne] using hng
      exact absurd h1 (bv32_or_garb_is_garb _)
    · unfold arenaClauseGarb arenaHdr at hng ⊢
      dsimp only [ar'] at hng
      rwa [List.getElem?_set_ne (Ne.symm hrc)] at hng
  have hact_live : ∀ r ∈ arenaClauseRefs h ar, arenaClauseGarb ar r = false →
      (∃ l ∈ arenaClauseLits ar r,
        l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 1#8 ∧
        0 < (lvl[l / 2]?.getD 0#32).toNat ∧
        (rsns[l / 2]?.getD 0xFFFFFFFF#32).toNat = r) →
      arenaClauseGarb ar' r = false := by
    intro r _ hng hex
    by_cases hrc : r = cref
    · subst hrc; exact absurd hex hnonact
    · unfold arenaClauseGarb arenaHdr ar'
      rw [List.getElem?_set_ne (Ne.symm hrc)]; exact hng
  exact ⟨List.length_set, hrefs_eq, hshrk_eq, hnxt_eq, hsrch_eq, hsz_eq, hlits_eq, hsent_pres,
    hgarb_mono, hact_live⟩

public theorem arenaStruct_of_eagerRel {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns ar ar' : List (BitVec 32)}
    (ha : ArenaStructInv h ar) (hr : EagerSubsumeArenaRel h vals lvl rsns ar ar') :
    ArenaStructInv h ar' where
  len_ok := ha.len_ok
  refs_wf r hrm := by
    rw [hr.refs_eq] at hrm
    rw [hr.size_eq r hrm, hr.next_eq r hrm]
    exact ha.refs_wf r hrm
  shrk_term r hrm hsh := by
    rw [hr.refs_eq] at hrm; rw [hr.shrk_eq r hrm] at hsh
    obtain ⟨t, ht1, ht2, ht3⟩ := ha.shrk_term r hrm hsh
    exact ⟨t, hr.size_eq r hrm ▸ ht1, ht2, hr.shrk_term_pres t ht2 ht3⟩
  lits_lt r hrm hng := by
    rw [hr.refs_eq] at hrm; rw [hr.lits_eq r hrm]
    exact ha.lits_lt r hrm (hr.garb_mono r hrm hng)

public theorem eagerSub_lm_step {tmp : List (BitVec 32)} {lm : List (BitVec 8)} {i nmax : Nat}
    (hinv : ∀ l < nmax, lm[l]?.getD 0#8 ≠ 0#8 → ∃ j < i, (tmp[j]?.getD 0#32).toNat = l) :
    ∀ l < nmax, (lm.set (tmp[i]?.getD 0#32).toNat 1#8)[l]?.getD 0#8 ≠ 0#8 →
      ∃ j < i + 1, (tmp[j]?.getD 0#32).toNat = l := by
  intro l hl hnz; by_cases hli : l = (tmp[i]?.getD 0#32).toNat
  · exact ⟨i, by omega, hli.symm⟩
  · rw [List.getElem?_set_ne (Ne.symm hli)] at hnz
    obtain ⟨j, hj, hje⟩ := hinv l hl hnz; exact ⟨j, by omega, hje⟩

public theorem eagerSub_lm_clear_step {tmp : List (BitVec 32)} {lm : List (BitVec 8)}
    {tlen i nmax : Nat} (hlm_len : lm.length = nmax) (hlt : (tmp[i]?.getD 0#32).toNat < nmax)
    (hinv : ∀ l < nmax, lm[l]?.getD 0#8 ≠ 0#8 →
      (∃ j < tlen, (tmp[j]?.getD 0#32).toNat = l) ∧ (∀ j < i, (tmp[j]?.getD 0#32).toNat ≠ l)) :
    ∀ l < nmax, (lm.set (tmp[i]?.getD 0#32).toNat 0#8)[l]?.getD 0#8 ≠ 0#8 →
      (∃ j < tlen, (tmp[j]?.getD 0#32).toNat = l) ∧
      (∀ j < i + 1, (tmp[j]?.getD 0#32).toNat ≠ l) := by
  intro l hl hnz; by_cases hli : l = (tmp[i]?.getD 0#32).toNat
  · rw [hli, List.getElem?_set_self (by omega), Option.getD_some] at hnz; exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hli)] at hnz
    obtain ⟨hex, hprev⟩ := hinv l hl hnz; refine ⟨hex, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; exact Ne.symm hli
    · exact hprev j (by omega)

public theorem lastLearnedWf_set_sentinel {h : FullHdr} {ar ll : List (BitVec 32)}
    (hll : LastLearnedWf h ar ll) (idx : Nat) :
    LastLearnedWf h ar (ll.set idx 0xFFFFFFFF#32) := by
  intro i hi; dsimp only; by_cases hie : i = idx
  · subst hie; by_cases hlt : i < ll.length
    · rw [List.getElem?_set_self hlt]; exact Or.inl rfl
    · rw [List.getElem?_eq_none (by simp [List.length_set]; omega)]; exact Or.inl rfl
  · rw [List.getElem?_set_ne (Ne.symm hie)]; exact hll i hi

public theorem lastLearnedWf_set_mem {h : FullHdr} {ar ll : List (BitVec 32)}
    (hll : LastLearnedWf h ar ll) {q : Nat} {cr : BitVec 32}
    (hmem : cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs h ar) :
    LastLearnedWf h ar (ll.set q cr) := by
  intro i hi; dsimp only; by_cases hiq : i = q
  · subst hiq; by_cases hlt : i < ll.length
    · rw [List.getElem?_set_self hlt, Option.getD_some]; exact hmem
    · rw [List.getElem?_eq_none (by simp [List.length_set]; omega)]; exact Or.inl rfl
  · rw [List.getElem?_set_ne (Ne.symm hiq)]; exact hll i hi

public theorem lastLearnedWf_shift_step {h : FullHdr} {ar ll : List (BitVec 32)}
    (hll : LastLearnedWf h ar ll) {k : Nat} (hk1 : 1 ≤ k) (hk8 : k < 8)
    (hlen : 8 ≤ ll.length) :
    LastLearnedWf h ar (ll.set k (ll[k - 1]'(by omega))) := by
  refine lastLearnedWf_set_mem hll ?_
  simpa [List.getElem?_eq_getElem (by omega : k - 1 < ll.length)] using hll (k - 1) (by omega)

public theorem lastLearnedWf_of_refs_subset {h h' : FullHdr} {ar ar' ll : List (BitVec 32)}
    (hll : LastLearnedWf h ar ll)
    (hsub : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar') :
    LastLearnedWf h' ar' ll :=
  fun i hi => (hll i hi).elim Or.inl fun hr => Or.inr (hsub _ hr)

/-! ## 6. Sparse Watch Slice Preservation Lemmas -/

public theorem sparseWatchSlice_relocate {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit : Nat}
    (hcv : h.cur_vars.toNat ≤ h'.cur_vars.toNat)
    (hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar') :
    ∀ {p p' rem : Nat},
      (∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?) →
      SparseWatchSliceOk F_cur h ar wstk lit p rem →
      SparseWatchSliceOk F_cur h' ar' wstk' lit p' rem
  | _, _, 0, _, .empty => .empty
  | p, p', rem + 1, hsame, .bin (w0 := w0) hw0 hhi hne hlt hent hrest => by
    have h0 := hsame 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    exact .bin (h0.trans hw0) hhi hne (by omega) hent
      (sparseWatchSlice_relocate hcv hrefs (p := p + 1) (p' := p' + 1)
        (fun idx hi => by
          have := hsame (idx + 1) (by omega)
          rwa [show p' + (idx + 1) = p' + 1 + idx by omega,
               show p + (idx + 1) = p + 1 + idx by omega] at this)
        hrest)
  | p, p', rem + 2, hsame, .large (w0 := w0) (cref := cref) hw0 hw1 hlo hlt href hrest => by
    have h0 := hsame 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    have h1 := hsame 1 (by omega)
    exact .large (h0.trans hw0) (h1.trans hw1) hlo hlt (hrefs _ href)
      (sparseWatchSlice_relocate hcv hrefs (p := p + 2) (p' := p' + 2)
        (fun idx hi => by
          have := hsame (idx + 2) (by omega)
          rwa [show p' + (idx + 2) = p' + 2 + idx by omega,
               show p + (idx + 2) = p + 2 + idx by omega] at this)
        hrest)

public theorem sparseWatchSlice_append_large {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit : Nat} {w0 cref : BitVec 32}
    (hcv : h.cur_vars.toNat ≤ h'.cur_vars.toNat)
    (hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar') :
    ∀ {p p' rem : Nat},
      (∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?) →
      SparseWatchSliceOk F_cur h ar wstk lit p rem →
      wstk'[p' + rem]? = some w0 → wstk'[p' + rem + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 → cref.toNat < 0x80000000 →
      cref.toNat ∈ arenaClauseRefs h' ar' →
      SparseWatchSliceOk F_cur h' ar' wstk' lit p' (rem + 2)
  | _, p', 0, _, .empty, hw0, hw1, hlo, hlt, href =>
    .large (by simpa using hw0) (by simpa using hw1) hlo hlt href .empty
  | p, p', rem + 1, hsame, .bin (w0 := bw) h0 hhi hne hlt hent hrest,
      hw0, hw1, hlo, hclt, href => by
    have hs0 := hsame 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at hs0
    have hih := sparseWatchSlice_append_large hcv hrefs (p := p + 1) (p' := p' + 1) (rem := rem)
      (fun idx hi => by
        have := hsame (idx + 1) (by omega)
        rwa [show p' + (idx + 1) = p' + 1 + idx by omega,
             show p + (idx + 1) = p + 1 + idx by omega] at this)
      hrest
      (by rwa [show p' + 1 + rem = p' + (rem + 1) by omega])
      (by rwa [show p' + 1 + rem + 1 = p' + (rem + 1) + 1 by omega])
      hlo hclt href
    exact .bin (hs0.trans h0) hhi hne (by omega) hent (by simpa [Nat.add_assoc] using hih)
  | p, p', rem + 2, hsame, .large (w0 := lw0) (cref := lcr) h0 h1 hlo0 hlt0 href0 hrest,
      hw0, hw1, hlo, hclt, href => by
    have hs0 := hsame 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at hs0
    have hs1 := hsame 1 (by omega)
    have hih := sparseWatchSlice_append_large hcv hrefs (p := p + 2) (p' := p' + 2) (rem := rem)
      (fun idx hi => by
        have := hsame (idx + 2) (by omega)
        rwa [show p' + (idx + 2) = p' + 2 + idx by omega,
             show p + (idx + 2) = p + 2 + idx by omega] at this)
      hrest
      (by rwa [show p' + 2 + rem = p' + (rem + 2) by omega])
      (by rwa [show p' + 2 + rem + 1 = p' + (rem + 2) + 1 by omega])
      hlo hclt href
    exact .large (hs0.trans h0) (hs1.trans h1) hlo0 hlt0 (hrefs _ href0)
      (by simpa [Nat.add_assoc] using hih)

private theorem arenaWatchLargePairs_succ (wstk : List (BitVec 32)) (p rem : Nat) :
    arenaWatchLargePairs wstk p (rem + 1) =
      if (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 then
        match rem with
        | 0 => []
        | rem' + 1 =>
          (wstk[p]?.getD 0#32, wstk[p + 1]?.getD 0#32) :: arenaWatchLargePairs wstk (p + 2) rem'
      else arenaWatchLargePairs wstk (p + 1) rem := by cases rem <;> rfl

public theorem arenaWatchLargePairs_congr_slice {w1 w2 : List (BitVec 32)} :
    ∀ {rem p1 p2 : Nat}, (∀ j < rem, w1[p1 + j]? = w2[p2 + j]?) →
      arenaWatchLargePairs w1 p1 rem = arenaWatchLargePairs w2 p2 rem
  | 0, _, _, _ => rfl
  | r + 1, p1, p2, heq => by
    have h0 : w1[p1]?.getD 0#32 = w2[p2]?.getD 0#32 := by
      have := heq 0 (by omega); simp only [Nat.add_zero] at this; rw [this]
    rw [arenaWatchLargePairs_succ, arenaWatchLargePairs_succ, h0]
    by_cases hfl : (w2[p2]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl
      | succ r' =>
        dsimp only; rw [show w1[p1 + 1]?.getD 0#32 = w2[p2 + 1]?.getD 0#32 by rw [heq 1 (by omega)]]
        congr 1; exact arenaWatchLargePairs_congr_slice fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 2 j] using heq (j + 2) (by omega)
    · simp only [hfl, ↓reduceIte]
      exact arenaWatchLargePairs_congr_slice fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq (j + 1) (by omega)

public theorem arenaWatchLargePairs_append_pair {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 cref : BitVec 32}
    (hs : SparseWatchSliceOk F_cur h ar wstk lit p rem) :
    wstk[p + rem]? = some w0 → wstk[p + rem + 1]? = some cref →
    (w0 &&& 0x80000000#32) = 0#32 →
    arenaWatchLargePairs wstk p (rem + 2) = arenaWatchLargePairs wstk p rem ++ [(w0, cref)] := by
  induction hs with
  | empty =>
    intro hw0 hw1 hflag
    rw [Nat.add_zero] at hw0 hw1
    rw [show (2 : Nat) = (0 + 1) + 1 from rfl, arenaWatchLargePairs_succ]
    simp [hw0, hflag, hw1, arenaWatchLargePairs]
  | @bin p r bw hp hhi _ _ _ _ ih =>
    intro hw0 hw1 hflag
    have h1 : arenaWatchLargePairs wstk p (r + 1 + 2) =
        arenaWatchLargePairs wstk (p + 1) (r + 2) := by
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, arenaWatchLargePairs_succ]
      simp only [hp, Option.getD_some, hhi, ↓reduceIte]
    have h2 : arenaWatchLargePairs wstk p (r + 1) = arenaWatchLargePairs wstk (p + 1) r := by
      rw [arenaWatchLargePairs_succ]; simp only [hp, Option.getD_some, hhi, ↓reduceIte]
    rw [h1, h2]
    exact ih (by rwa [show p + 1 + r = p + (r + 1) by omega])
      (by rwa [show p + 1 + r + 1 = p + (r + 1) + 1 by omega]) hflag
  | @large p r lw0 lcr hp0 hp1 hlo _ _ _ ih =>
    intro hw0 hw1 hflag
    have hlhs : arenaWatchLargePairs wstk p (r + 2 + 2) =
        (lw0, lcr) :: arenaWatchLargePairs wstk (p + 2) (r + 2) := by
      rw [show r + 2 + 2 = (r + 2 + 1) + 1 by omega, arenaWatchLargePairs_succ]
      simp [hp0, hlo, hp1]
    have hcur : arenaWatchLargePairs wstk p (r + 2) =
        (lw0, lcr) :: arenaWatchLargePairs wstk (p + 2) r := by
      rw [show r + 2 = (r + 1) + 1 by omega, arenaWatchLargePairs_succ]; simp [hp0, hlo, hp1]
    rw [hlhs, hcur, List.cons_append,
      ih (by rwa [show p + 2 + r = p + (r + 2) by omega])
         (by rwa [show p + 2 + r + 1 = p + (r + 2) + 1 by omega]) hflag]

public theorem sparseWatchSlices_of_same_slices {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar ar' wvec wstk wvec' wstk' : List (BitVec 32)}
    (hw : SparseWatchSlicesInv F_cur h ar wvec wstk)
    (hcv : h'.cur_vars = h.cur_vars)
    (hlay : WatchStackLayout h' wvec' wstk')
    (hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar')
    (hsame : ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) :
    SparseWatchSlicesInv F_cur h' ar' wvec' wstk' := by
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, hlay.no_sentinel, fun l hl => ?_⟩
  have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  obtain ⟨hsz, hsl⟩ := hsame l hl0
  rw [hsz]
  exact sparseWatchSlice_relocate (by rw [hcv]; exact Nat.le_refl _) hrefs hsl (hw.slices l hl0)

public theorem sparseWatchLargePairs0_of_same_slices {h h' : FullHdr} {vs vs' : ArrVals}
    (hp : SparseWatchLargePairs0 h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hdm : h'.dense_mode = h.dense_mode)
    (hrefs : ∀ r ∈ arenaClauseRefs h vs.arena, r ∈ arenaClauseRefs h' vs'.arena)
    (hsame : ∀ l < 2 * h.cur_vars.toNat,
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
          vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hlits : ∀ r ∈ arenaClauseRefs h vs.arena,
      ((vs'.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false ∧
      vs'.arena[r + 3]? = vs.arena[r + 3]? ∧ vs'.arena[r + 4]? = vs.arena[r + 4]?) :
    SparseWatchLargePairs0 h' vs' := fun hdm' l hl => by
  have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  obtain ⟨hsz, hsl⟩ := hsame l hl0
  have heq : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
    (watchSize vs'.watch_vec l) =
      arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) := by
    rw [hsz]; exact arenaWatchLargePairs_congr_slice hsl
  obtain ⟨hnd, hall⟩ := hp (hdm ▸ hdm') l hl0
  refine ⟨heq ▸ hnd, fun pr hmem => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall pr (heq ▸ hmem)
  refine ⟨hcv ▸ h1, hrefs _ h2, fun _ hng => ?_⟩
  obtain ⟨hng0, h3e, h4e⟩ := hlits _ h2 hng
  rw [h3e, h4e]; exact h3 rfl hng0

public theorem sparseWatches_of_same_slices {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar ar' wvec wstk wvec' wstk' : List (BitVec 32)}
    (hw : SparseWatchesInv F_cur h ar wvec wstk)
    (hcv : h'.cur_vars = h.cur_vars)
    (hlay : WatchStackLayout h' wvec' wstk')
    (hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar')
    (hsame : ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs h' ar') ar')
    (hgarb_lits : ∀ r ∈ arenaClauseRefs h ar,
      h'.oom = 0#64 → ((ar'[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      h.oom = 0#64 ∧ ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false ∧
      ar'[r + 3]? = ar[r + 3]? ∧ ar'[r + 4]? = ar[r + 4]?) :
    SparseWatchesInv F_cur h' ar' wvec' wstk' := by
  have hs := sparseWatchSlices_of_same_slices hw.toSlices hcv hlay hrefs hsame
  refine ⟨hs.bounds, hs.pos_off, hs.disjoint, hs.no_sentinel, hs.slices, hsrch, fun l hl => ?_⟩
  have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  obtain ⟨hsz, hsl⟩ := hsame l hl0
  have heq : arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
      arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := by
    rw [hsz]; exact arenaWatchLargePairs_congr_slice hsl
  obtain ⟨hnd, hall⟩ := hw.large_pairs_ok l hl0
  refine ⟨heq ▸ hnd, fun pr hmem => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall pr (heq ▸ hmem)
  refine ⟨hcv ▸ h1, hrefs _ h2, fun hoom hng => ?_⟩
  obtain ⟨hoom0, hng0, h3e, h4e⟩ := hgarb_lits _ h2 hoom hng
  rw [h3e, h4e]; exact h3 hoom0 hng0

public theorem sparseWatchSlices_of_push_large {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit : Nat} {w0 cref : BitVec 32}
    (hw : SparseWatchSlicesInv F_cur h ar wvec wstk)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hlay : WatchStackLayout h' wvec' wstk')
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz : watchSize wvec' lit = watchSize wvec lit + 2)
    (hsame : ∀ k < watchSize wvec lit,
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    (hw0 : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some w0)
    (hw1 : wstk'[watchOff wvec' lit + watchSize wvec lit + 1]? = some cref)
    (hflag : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs h ar) :
    SparseWatchSlicesInv F_cur h' ar wvec' wstk' := by
  have hrefs : arenaClauseRefs h' ar = arenaClauseRefs h ar := by
    unfold arenaClauseRefs; rw [hal]
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, hlay.no_sentinel, fun l hl => ?_⟩
  have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  by_cases hll : l = lit
  · subst hll
    rw [hsz]
    exact sparseWatchSlice_append_large (by rw [hcv]; exact Nat.le_refl _)
      (fun r hr => hrefs ▸ hr) hsame (hw.slices l hl0) hw0 hw1 hflag hlt (hrefs ▸ href)
  · obtain ⟨hszl, hsl⟩ := hother l hl0 hll
    rw [hszl]
    exact sparseWatchSlice_relocate (by rw [hcv]; exact Nat.le_refl _)
      (fun r hr => hrefs ▸ hr) hsl (hw.slices l hl0)

public theorem sparseWatches_of_push_large {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit : Nat} {w0 cref : BitVec 32}
    (hw : SparseWatchesInv F_cur h ar wvec wstk)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hoom : h'.oom = 0#64 → h.oom = 0#64)
    (hlay : WatchStackLayout h' wvec' wstk')
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz : watchSize wvec' lit = watchSize wvec lit + 2)
    (hsame : ∀ k < watchSize wvec lit,
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    (hw0 : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some w0)
    (hw1 : wstk'[watchOff wvec' lit + watchSize wvec lit + 1]? = some cref)
    (hflag : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs h ar)
    (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat)
    (hnot_in : cref.toNat ∉
      (arenaWatchLargePairs wstk (watchOff wvec lit) (watchSize wvec lit)).map (·.2.toNat))
    (hlit_mem : h'.oom = 0#64 → ((ar[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (ar[cref.toNat + 3]?.getD 0#32).toNat = lit ∨
      (ar[cref.toNat + 4]?.getD 0#32).toNat = lit) :
    SparseWatchesInv F_cur h' ar wvec' wstk' := by
  have hrefs : arenaClauseRefs h' ar = arenaClauseRefs h ar := by
    unfold arenaClauseRefs; rw [hal]
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, hlay.no_sentinel, fun l hl => ?_,
    fun r hr => hw.srch_ok r (hrefs ▸ hr), fun l hl => ?_⟩
  · have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
    by_cases hll : l = lit
    · subst hll
      rw [hsz]
      exact sparseWatchSlice_append_large (by rw [hcv]; exact Nat.le_refl _)
        (fun r hr => hrefs ▸ hr) hsame (hw.slices l hl0) hw0 hw1 hflag hlt (hrefs ▸ href)
    · obtain ⟨hszl, hsl⟩ := hother l hl0 hll
      rw [hszl]
      exact sparseWatchSlice_relocate (by rw [hcv]; exact Nat.le_refl _)
        (fun r hr => hrefs ▸ hr) hsl (hw.slices l hl0)
  · have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
    obtain ⟨hnd, hall⟩ := hw.large_pairs_ok l hl0
    by_cases hll : l = lit
    · subst hll
      have hpre := sparseWatchSlice_relocate (h' := h') (ar' := ar) (by
          rw [hcv]; exact Nat.le_refl _)
        (fun r hr => hrefs ▸ hr) (p := watchOff wvec l) (p' :=
          watchOff wvec' l) hsame (hw.slices l hl0)
      have heq_pre : arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec l) =
          arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) :=
        arenaWatchLargePairs_congr_slice hsame
      have happ := arenaWatchLargePairs_append_pair hpre hw0 hw1 hflag
      rw [hsz, happ, heq_pre]
      refine ⟨by
        rw [List.map_append]
        refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
          fun a ha b hb => ?_⟩
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          subst hb; rintro rfl; exact hnot_in ha, fun pr hmem => ?_⟩
      rcases List.mem_append.mp hmem with h1 | h2
      · obtain ⟨ha, hb, hc⟩ := hall pr h1
        exact ⟨hcv ▸ ha, hrefs ▸ hb, fun ho hng => hc (hoom ho) hng⟩
      · simp only [List.mem_singleton] at h2; subst h2
        exact ⟨hcv ▸ hw0_lt, hrefs ▸ href, hlit_mem⟩
    · obtain ⟨hszl, hsl⟩ := hother l hl0 hll
      have heq : arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
          arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := by
        rw [hszl]; exact arenaWatchLargePairs_congr_slice hsl
      refine ⟨heq ▸ hnd, fun pr hmem => ?_⟩
      obtain ⟨ha, hb, hc⟩ := hall pr (heq ▸ hmem)
      exact ⟨hcv ▸ ha, hrefs ▸ hb, fun ho hng => hc (hoom ho) hng⟩

public theorem sparseWatches_of_refs_subset {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar ar' wvec wstk : List (BitVec 32)}
    (hw : SparseWatchesInv F_cur h ar wvec wstk)
    (hcv : h'.cur_vars = h.cur_vars) (hwl : h'.wlen = h.wlen)
    (hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar')
    (hsrch : arenaLargeSrchOk (arenaClauseRefs h' ar') ar')
    (hgarb_lits : ∀ r ∈ arenaClauseRefs h ar,
      h'.oom = 0#64 → ((ar'[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      h.oom = 0#64 ∧ ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false ∧
      ar'[r + 3]? = ar[r + 3]? ∧ ar'[r + 4]? = ar[r + 4]?) :
    SparseWatchesInv F_cur h' ar' wvec wstk :=
  sparseWatches_of_same_slices hw hcv
    ⟨by rw [hcv, hwl]; exact hw.bounds, by rw [hcv]; exact hw.pos_off,
     by rw [hcv]; exact hw.disjoint, by rw [hcv]; exact hw.no_sentinel⟩
    hrefs (fun _ _ => ⟨rfl, fun _ _ => rfl⟩) hsrch hgarb_lits

end LeanQbe.T.Examples.Kissat.Proofs.Learn
