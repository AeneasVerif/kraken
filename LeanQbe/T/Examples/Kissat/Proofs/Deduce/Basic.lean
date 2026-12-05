/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Sweep
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Shared Pure Helpers, Invariants & `ArrSet` Carves for `Proofs.Deduce` (`Proofs.Deduce.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Provides:
1. Pure `BitVec`, `Nat`, and `List` helpers.
2. `ArrSet` carving and merging lemmas for all `7` `Deduce` footprints and `Watch` sub-footprints.
3. `AnaMarksCov` / `MrkZero` push, coverage, and clear lemmas.
4. `Arena` / `SparseWatchesInv` / `DeduceCutCoreInvW` preservation lemmas (`markGarb`, `setGlue`,
   `clearRed`, `setUsage`, `defrag`, `pushWatch`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce

/-! ## 1. Pure `BitVec`, `Nat` & `List` Helpers -/

public theorem nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 :=
  litVar_litNeg l

public theorem nat_xor1_xor1 (l : Nat) : (l ^^^ 1) ^^^ 1 = l :=
  litNeg_litNeg l

public theorem bv32_lshr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  have h1 : x >>> 1#32 = x >>> (1 : Nat) := rfl
  rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv64_setWidth32_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

public theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv32_xor1_toNat (x : BitVec 32) :
    (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

public theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem bv32_and_lo31_toNat (x : BitVec 32) :
    (x &&& pwLitMask).toNat = x.toNat % 2 ^ 31 := by
  simpa [pwLitMask, BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl] using
    Nat.and_two_pow_sub_one_eq_mod x.toNat 31

public theorem bv32_and_glue19_toNat (x : BitVec 32) :
    (x &&& phGlueMask).toNat = x.toNat % 2 ^ 19 := by
  simpa [phGlueMask, BitVec.toNat_and, show (0x0007FFFF#32).toNat = 2 ^ 19 - 1 from rfl] using
    Nat.and_two_pow_sub_one_eq_mod x.toNat 19

public theorem bv32_and_glue19_lt (x : BitVec 32) : (x &&& phGlueMask).toNat < 2 ^ 19 := by
  rw [bv32_and_glue19_toNat]; exact Nat.mod_lt _ (by decide)

public theorem bv32_lt_highbit_iff (r : BitVec 32) :
    r.toNat < 0x80000000 ↔ (r &&& pwBinFlag) = 0#32 := by
  constructor
  · intro h
    ext i hi
    simp only [pwBinFlag, BitVec.getElem_and, BitVec.getElem_zero]
    by_cases h31 : i = 31
    · subst h31; rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow (by omega)]; simp
    · have hm : (0x80000000#32 : BitVec 32)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
          Nat.testBit_two_pow]
        exact decide_eq_false (Ne.symm h31)
      simp [hm]
  · intro h
    have h31 : (r &&& pwBinFlag)[31] = false := by rw [h]; rfl
    rw [pwBinFlag, BitVec.getElem_and, show (0x80000000#32)[31] = true from rfl,
      Bool.and_true, BitVec.getElem_eq_testBit_toNat] at h31
    have hmod : (r.toNat / 2 ^ 31) % 2 = 0 := by
      have h1 : (r.toNat >>> 31) &&& 1 = 0 := by simpa [Nat.testBit, bne_iff_ne] using h31.symm
      rwa [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at h1
    have hlt := r.isLt; omega

public theorem bv32_or_garb_bits (hdr : BitVec 32) :
    let h' := hdr ||| phGarb
    (h' &&& phGarb) ≠ 0#32 ∧ (h' &&& phRed) = (hdr &&& phRed) ∧
    (h' &&& phShrk) = (hdr &&& phShrk) := by
  intro h'
  have h19 : (h' &&& phGarb) ≠ 0#32 := by
    intro h0; have := congrArg (·[19]) h0
    revert this; simp [h', phGarb, show (0x00080000#32)[19] = true from rfl]
  have hdisj : ∀ mask : BitVec 32, (phGarb &&& mask) = 0#32 →
      (h' &&& mask) = (hdr &&& mask) := fun mask hm => by
    ext i hi
    have hi0 := congrArg (·[i]) hm
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at hi0
    simp only [h', BitVec.getElem_and, BitVec.getElem_or]
    rw [Bool.and_or_distrib_right, hi0, Bool.or_false]
  exact ⟨h19, hdisj phRed (by decide), hdisj phShrk (by decide)⟩

public theorem bv32_or_shrk_bits (hdr : BitVec 32) :
    ((hdr ||| phShrk) &&& phGarb) = (hdr &&& phGarb) ∧ ((hdr ||| phShrk) &&& phShrk) ≠ 0#32 := by
  constructor
  · ext i hi
    have hi0 := congrArg (·[i]) (by decide : (phShrk &&& phGarb) = 0#32)
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at hi0
    simp only [BitVec.getElem_and, BitVec.getElem_or, Bool.and_or_distrib_right, hi0, Bool.or_false]
  · intro h0; have := congrArg (·[23]) h0
    revert this; simp [phShrk, show (0x00800000#32)[23] = true from rfl]

private theorem phRed_bit : ∀ i : Fin 32, (~~~phRed)[i.val] = decide (i.val ≠ 22) := by decide
private theorem phGarb_bit : ∀ i : Fin 32, phGarb[i.val] = decide (i.val = 19) := by decide
private theorem phShrk_bit : ∀ i : Fin 32, phShrk[i.val] = decide (i.val = 23) := by decide
private theorem phRed1_bit : ∀ i : Fin 32, phRed[i.val] = decide (i.val = 22) := by decide
private theorem nGlue_bit : ∀ i : Fin 32, (~~~phGlueMask)[i.val] = decide (19 ≤ i.val) := by
  decide
private theorem mask27_bit : ∀ i : Fin 32, (0x07FFFFFF#32)[i.val] = decide (i.val < 27) := by
  decide

public theorem bv32_clear_red_bits (hdr : BitVec 32) :
    ((hdr &&& ~~~phRed) &&& phGarb) = (hdr &&& phGarb) ∧
    ((hdr &&& ~~~phRed) &&& phShrk) = (hdr &&& phShrk) ∧
    ((hdr &&& ~~~phRed) &&& phRed) = 0#32 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [BitVec.getElem_and, BitVec.getElem_zero, phRed_bit ⟨i, hi⟩]
  · rw [phGarb_bit ⟨i, hi⟩]; by_cases h19 : i = 19 <;> simp [h19]
  · rw [phShrk_bit ⟨i, hi⟩]; by_cases h23 : i = 23 <;> simp [h23]
  · rw [phRed1_bit ⟨i, hi⟩]; by_cases h22 : i = 22 <;> simp [h22]

public theorem bv32_setGlue_bits (hdr ng : BitVec 32) (hng : ng.toNat < 2 ^ 19) :
    (((hdr &&& ~~~phGlueMask) ||| ng) &&& phGarb) = (hdr &&& phGarb) ∧
    (((hdr &&& ~~~phGlueMask) ||| ng) &&& phShrk) = (hdr &&& phShrk) := by
  have hbit : ∀ b : Nat, 19 ≤ b → ∀ hb32 : b < 32, ng[b]'hb32 = false := fun b hb19 hb32 => by
    rw [BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hng (Nat.pow_le_pow_right (by decide) hb19))
  refine ⟨?_, ?_⟩ <;> ext i hi <;>
    simp only [BitVec.getElem_and, BitVec.getElem_or, nGlue_bit ⟨i, hi⟩]
  · rw [phGarb_bit ⟨i, hi⟩]
    by_cases h19 : i = 19
    · subst h19; simp [hbit 19 (Nat.le_refl _) hi]
    · simp [h19]
  · rw [phShrk_bit ⟨i, hi⟩]
    by_cases h23 : i = 23
    · subst h23; simp [hbit 23 (by decide) hi]
    · simp [h23]

public theorem bv32_setUsage_bits (hdr u : BitVec 32) :
    (((hdr &&& 0x07FFFFFF#32) ||| (u <<< 27)) &&& phGarb) = (hdr &&& phGarb) ∧
    (((hdr &&& 0x07FFFFFF#32) ||| (u <<< 27)) &&& phShrk) = (hdr &&& phShrk) := by
  refine ⟨?_, ?_⟩ <;> ext i hi <;>
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      mask27_bit ⟨i, hi⟩]
  · rw [phGarb_bit ⟨i, hi⟩]; by_cases h19 : i = 19 <;> simp [h19]
  · rw [phShrk_bit ⟨i, hi⟩]; by_cases h23 : i = 23 <;> simp [h23]

public theorem deduceHdrFrame_of_set_min_clr_len (h : FullHdr) (x : BitVec 64) :
    DeduceHdrFrame h (h.set_min_clr_len x) := ⟨rfl, rfl⟩

public theorem deduceHdrFrame_of_anaLitHdr (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    DeduceHdrFrame h (anaLitHdr h mcl tc tl ant res) := ⟨rfl, rfl⟩

public theorem deduceHdrFrame_of_otfsSubsumeHdr (h : FullHdr) (ag nr ni : BitVec 64) :
    DeduceHdrFrame h (otfsSubsumeHdr h ag nr ni) := ⟨rfl, rfl⟩

/-! ## 2. `ArrSet` Carve & Unpack Helpers -/

public theorem arrSet_unpack_anaLit (h : FullHdr) (vs : ArrVals) :
    ArrSet h anaLitArrs vs =
      (array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.level vs.level ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.work_stk1 vs.work_stk1) := by
  simp only [anaLitArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem arrSet_unpack_resetAna (h : FullHdr) (vs : ArrVals) :
    ArrSet h resetAnaArrs vs =
      (array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.work_stk1 vs.work_stk1) := by
  simp only [resetAnaArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp]

public theorem arrSet_unpack_otfsSubsume (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsSubsumeArrs vs = array (t := i32) h.arena vs.arena := by
  simp only [otfsSubsumeArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp]

public theorem arrSet_unpack_otfsBin (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsBinArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
       array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
       array (t := i32) h.glue_used vs.glue_used) := by
  simp only [otfsBinArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem arrSet_unpack_otfsLarge (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsLargeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
       array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
       array (t := i32) h.glue_used vs.glue_used) := by
  simp only [otfsLargeArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem arrSet_unpack_analyzeRsn (h : FullHdr) (vs : ArrVals) :
    ArrSet h analyzeRsnArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
       array (t := i32) h.frame_trail vs.frame_trail ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
       array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
       array (t := i32) h.work_stk1 vs.work_stk1) := by
  simp only [analyzeRsnArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem arrSet_carve_sub {as bs : List ArrayFieldTag}
    (hbs : bs.Nodup) (hsub : as ⊆ bs) (has : as.Nodup) (h : FullHdr) (vs : ArrVals) :
    ArrSet h bs vs = (ArrSet h as vs ⋆ ArrSet h (bs.filter (· ∉ as)) vs) :=
  ArrSet.carve (h := h) (as := bs) (vs := vs) as hsub hbs has

public theorem arrSet_congr_filter {h : FullHdr} {as bs : List ArrayFieldTag}
    {vs vs' : ArrVals} (heq : ∀ a ∈ bs, a ∉ as → vs' a = vs a) :
    ArrSet h (bs.filter (· ∉ as)) vs' = ArrSet h (bs.filter (· ∉ as)) vs :=
  ArrSet.congr_vals fun a ha => by
    have hm := List.mem_filter.mp ha
    exact heq a hm.1 (by simpa using hm.2)

/-! ## 3. `AnaMarksCov` & `MrkZero` Lemmas -/

public theorem anaMarksCov_empty {h : FullHdr} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    (hz : MrkZero h mrk) (hmcl : h.min_clr_len = 0#64) : AnaMarksCov h mrk ws1 := by
  have hm0 : h.min_clr_len.toNat = 0 := by rw [hmcl]; rfl
  refine ⟨by rw [hm0]; exact Nat.zero_le _, by simp [hm0], fun k hk => by omega, ?_⟩
  intro v hv hnz; exact absurd (hz v hv) hnz

public theorem mrkZero_of_anaMarksCov_zero {h : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} (hcov : AnaMarksCov h mrk ws1) (hmcl : h.min_clr_len = 0#64) :
    MrkZero h mrk := by
  have hm0 : h.min_clr_len.toNat = 0 := by rw [hmcl]; rfl
  intro v hv
  by_cases h0 : mrk[v]?.getD 0#8 = 0#8
  · exact h0
  · obtain ⟨i, hi, _⟩ := hcov.2.2.2 v hv h0; omega

public theorem anaMarksCov_lt_cur_vars {h : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hcov : AnaMarksCov h mrk ws1)
    {v : Nat} (hv : v < h.cur_vars.toNat) (hun : mrk[v]?.getD 0#8 = 0#8) :
    h.min_clr_len.toNat < h.cur_vars.toNat := by
  rcases hcov with ⟨hmcl_le, hnd, hent, _⟩
  have hwlen : h.min_clr_len.toNat ≤ ws1.length := by omega
  have htk_len : (ws1.take h.min_clr_len.toNat).length = h.min_clr_len.toNat := by
    rw [List.length_take, Nat.min_eq_left hwlen]
  have hmap_len : ((ws1.take h.min_clr_len.toNat).map BitVec.toNat).length =
      h.min_clr_len.toNat := by rw [List.length_map, htk_len]
  refine inj_lt_of_missing (fun i => (ws1[i]?.getD 0#32).toNat) ?_
    (fun i hi => (hent i hi).1) hv fun i hi heq => ?_
  · intro i j hi hj heq
    by_cases hij : i = j
    · exact hij
    · have hpw := List.pairwise_iff_getElem.mp hnd
      have hi_stk := Nat.lt_of_lt_of_le hi hwlen
      have hj_stk := Nat.lt_of_lt_of_le hj hwlen
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have hne := hpw i j (by rw [hmap_len]; exact hi) (by rw [hmap_len]; exact hj) hlt
        simp [List.getElem_take, List.getElem?_eq_getElem hi_stk,
          List.getElem?_eq_getElem hj_stk] at heq hne
        exact absurd heq hne
      · have hne := hpw j i (by rw [hmap_len]; exact hj) (by rw [hmap_len]; exact hi) hgt
        simp [List.getElem_take, List.getElem?_eq_getElem hi_stk,
          List.getElem?_eq_getElem hj_stk] at heq hne
        exact absurd heq.symm hne
  · have hm := (hent i hi).2; rw [heq, hun] at hm; exact hm rfl

public theorem anaMarksCov_push {h : FullHdr} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcov : AnaMarksCov h mrk ws1) {v : Nat} (hv : v < h.cur_vars.toNat)
    (hun : mrk[v]?.getD 0#8 = 0#8) {val : BitVec 8} (hval : val ≠ 0#8) :
    h.min_clr_len.toNat < h.cur_vars.toNat ∧
    AnaMarksCov (h.set_min_clr_len (h.min_clr_len + 1#64)) (mrk.set v val)
      (ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)) := by
  have hmcl_lt : h.min_clr_len.toNat < h.cur_vars.toNat :=
    anaMarksCov_lt_cur_vars hcv_le hws1_len hcov hv hun
  refine ⟨hmcl_lt, ?_⟩
  rcases hcov with ⟨hmcl_le, hnd, hent, hcov_b⟩
  unfold dimacsBound at hmv_lt
  have hv32 : v < 2 ^ 32 := by omega
  have hmcl1 : (h.min_clr_len + 1#64).toNat = h.min_clr_len.toNat + 1 :=
    bv64_add1_toNat (by omega)
  have hmiss : ∀ i < h.min_clr_len.toNat, (ws1[i]?.getD 0#32).toNat ≠ v := by
    intro i hi heq
    have hm := (hent i hi).2; rw [heq, hun] at hm; exact hm rfl
  have hwlen : h.min_clr_len.toNat ≤ ws1.length := by omega
  have hstk_len : h.min_clr_len.toNat < ws1.length := by omega
  have hmrk_lt : v < mrk.length := by omega
  have htk_eq : (ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)).take h.min_clr_len.toNat =
      ws1.take h.min_clr_len.toNat := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_take, List.length_set, Nat.min_eq_left hwlen]
    · intro i hi1 _
      have him : i < h.min_clr_len.toNat := by
        have := List.length_take_le h.min_clr_len.toNat ws1; omega
      simp [List.getElem_take, List.getElem_set_ne (by omega : h.min_clr_len.toNat ≠ i)]
  have htake : ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)).take
      (h.min_clr_len.toNat + 1)).map BitVec.toNat =
      (ws1.take h.min_clr_len.toNat).map BitVec.toNat ++ [v] := by
    have hlt : h.min_clr_len.toNat <
        (ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)).length := by
      simpa [List.length_set] using hstk_len
    rw [List.take_succ_eq_append_getElem hlt]
    simp only [List.map_append, List.map_singleton]
    rw [List.getElem_set_self (by simpa [List.length_set] using hstk_len),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32, htk_eq]
  change (h.min_clr_len + 1#64).toNat ≤ h.cur_vars.toNat ∧
    (((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)).take
      (h.min_clr_len + 1#64).toNat).map BitVec.toNat).Nodup ∧
    (∀ k < (h.min_clr_len + 1#64).toNat,
      ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[k]?.getD 0#32).toNat < h.cur_vars.toNat ∧
      (mrk.set v val)[((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[k]?.getD
        0#32).toNat]?.getD 0#8 ≠ 0#8) ∧
    (∀ w < h.max_vars.toNat, (mrk.set v val)[w]?.getD 0#8 ≠ 0#8 →
      ∃ i < (h.min_clr_len + 1#64).toNat,
        ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[i]?.getD 0#32).toNat = w)
  rw [hmcl1]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [htake, List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton.mp hb] at heq
    rw [List.mem_map] at ha
    obtain ⟨x, hx, hxv⟩ := ha
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    have hilen : i < h.min_clr_len.toNat := by
      rw [List.length_take, Nat.min_eq_left hwlen] at hi; exact hi
    have hix' : ws1[i]'(by omega) = x := by simpa [List.getElem_take] using hix
    have heq' : (ws1[i]?.getD 0#32).toNat = v := by
      rw [List.getElem?_eq_getElem (by omega : i < ws1.length)]
      simpa [hix', heq] using hxv
    exact hmiss i hilen heq'
  · intro k hk
    by_cases hlt : k < h.min_clr_len.toNat
    · have hk1 : ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[k]?.getD 0#32).toNat =
          (ws1[k]?.getD 0#32).toNat := by
        simp [List.getElem?_set_ne (by omega : h.min_clr_len.toNat ≠ k)]
      have hne_v : (ws1[k]?.getD 0#32).toNat ≠ v := hmiss k hlt
      refine ⟨by simpa [hk1] using (hent k hlt).1, ?_⟩
      simpa [hk1, List.getElem?_set_ne (Ne.symm hne_v)] using (hent k hlt).2
    · have hk_eq : k = h.min_clr_len.toNat := by omega
      subst hk_eq
      have hsk : ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[
          h.min_clr_len.toNat]?.getD 0#32).toNat = v := by
        simp [List.getElem?_set_self hstk_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]
      refine ⟨by simpa [hsk] using hv, ?_⟩
      simpa [hsk, List.getElem?_set_self hmrk_lt] using hval
  · intro w hw hmw
    by_cases hwv : w = v
    · subst hwv
      refine ⟨h.min_clr_len.toNat, by omega, ?_⟩
      simp [List.getElem?_set_self hstk_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]
    · have hmw0 : mrk[w]?.getD 0#8 ≠ 0#8 := by
        simpa [List.getElem?_set_ne (Ne.symm hwv)] using hmw
      obtain ⟨i, hi, hieq⟩ := hcov_b w hw hmw0
      refine ⟨i, by omega, ?_⟩
      simpa [List.getElem?_set_ne (by omega : h.min_clr_len.toNat ≠ i)] using hieq

public theorem anaMarksCov_push_lshr {h : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hcov : AnaMarksCov h mrk ws1)
    (lit : BitVec 32) (hv : lit.toNat / 2 < h.cur_vars.toNat)
    (hun : mrk[lit.toNat / 2]?.getD 0#8 = 0#8) :
    h.min_clr_len.toNat < h.cur_vars.toNat ∧
    AnaMarksCov (h.set_min_clr_len (h.min_clr_len + 1#64)) (mrk.set (lit.toNat / 2) 1#8)
      (ws1.set h.min_clr_len.toNat (lit >>> 1#32)) := by
  have hsh : lit >>> 1#32 = BitVec.ofNat 32 (lit.toNat / 2) := by
    apply BitVec.eq_of_toNat_eq; rw [bv32_lshr1_toNat, bv32_ofNat_toNat]
    have := lit.isLt; omega
  rw [hsh]
  exact anaMarksCov_push hmv_lt hcv_le hmrk_len hws1_len hcov hv hun (by decide)

/-! ## 4. Arena, Watch & `DeduceCutCoreInvW` Preservation Lemmas -/

public theorem arenaNextOff_bounds {ar : List (BitVec 32)} {alen cref : Nat}
    (h3 : cref + 3 ≤ alen) :
    cref + 3 ≤ arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ alen := by
  have hnot : ¬ (cref + 3 > alen) := by omega
  unfold arenaNextOff; simp only [hnot, ↓reduceIte]; split
  · exact ⟨by omega, by omega⟩
  · split
    · rename_i hle_p _
      have hb : ∀ p fuel, p ≤ alen →
          p ≤ arenaSkipShrk ar alen p fuel ∧ arenaSkipShrk ar alen p fuel ≤ alen := by
        intro p fuel; induction fuel generalizing p with
        | zero => intro hp; simp [arenaSkipShrk, Nat.min_eq_left hp]; exact hp
        | succ f ih =>
          intro hp; unfold arenaSkipShrk; split
          · split
            · have := ih (p + 1) (by omega); omega
            · omega
          · omega
      have := hb (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)
        (alen - (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)) (by omega)
      omega
    · exact ⟨by omega, by omega⟩

public theorem arenaNextOff_congr_block {ar1 ar2 : List (BitVec 32)} {alen r : Nat}
    (h0 : ar2[r]? = ar1[r]?) (h2 : ar2[r + 2]? = ar1[r + 2]?)
    (hpad : ∀ k, r + 3 + (ar1[r + 2]?.getD 0#32).toNat ≤ k →
      k < arenaNextOff ar1 alen r → ar2[k]? = ar1[k]?) :
    arenaNextOff ar2 alen r = arenaNextOff ar1 alen r := by
  have hskip : ∀ p fuel,
      (∀ k, p ≤ k → k < arenaSkipShrk ar1 alen p fuel → ar2[k]? = ar1[k]?) →
      arenaSkipShrk ar2 alen p fuel = arenaSkipShrk ar1 alen p fuel := by
    intro p fuel; induction fuel generalizing p with
    | zero => intro _; rfl
    | succ f ih =>
      intro hk; unfold arenaSkipShrk; split
      · rename_i hlt
        have hp_lt : p < arenaSkipShrk ar1 alen p (f + 1) := by
          unfold arenaSkipShrk; simp only [hlt, ↓reduceIte]; split
          · have hb : ∀ q fl, q ≤ alen → q ≤ arenaSkipShrk ar1 alen q fl := by
              intro q fl; induction fl generalizing q with
              | zero => intro hq; simp [arenaSkipShrk, Nat.min_eq_left hq]
              | succ fl' ih' =>
                intro hq; unfold arenaSkipShrk; split
                · split
                  · have := ih' (q + 1) (by omega); omega
                  · omega
                · omega
            have := hb (p + 1) f (by omega); omega
          · omega
        rw [hk p (Nat.le_refl _) hp_lt]; split
        · rename_i hne
          exact ih (p + 1) fun k hk1 hk2 => hk k (by omega) (by
            unfold arenaSkipShrk
            simp only [hlt, ↓reduceIte, hne, ne_eq, not_false_eq_true]; exact hk2)
        · rfl
      · rfl
  unfold arenaNextOff; split
  · rfl
  · rename_i hnot; simp only [h0, h2]; split
    · rfl
    · split
      · rename_i hle_p hshrk
        refine hskip _ _ fun k hk1 hk2 => hpad k hk1 ?_
        unfold arenaNextOff
        simp only [hnot, ↓reduceIte, hle_p, hshrk, ne_eq, not_false_eq_true]; exact hk2
      · rfl

public theorem arenaScanRefs_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ pos fuel,
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 alen pos fuel = arenaScanRefs ar1 alen pos fuel
  | _, 0, _ => rfl
  | pos, fuel + 1, h => by
    unfold arenaScanRefs; split
    · rename_i hle
      have hpos : pos ∈ arenaScanRefs ar1 alen pos (fuel + 1) := by
        unfold arenaScanRefs; simp only [hle, ↓reduceIte, List.mem_cons, true_or]
      rw [h pos hpos, arenaScanRefs_congr (arenaNextOff ar1 alen pos) fuel fun r hr =>
        h r (by unfold arenaScanRefs; simp only [hle, ↓reduceIte, List.mem_cons]; exact Or.inr hr)]
    · rfl

public theorem arenaClauseLits_length {ar : List (BitVec 32)} {cref : Nat}
    (hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length) :
    (arenaClauseLits ar cref).length = arenaClauseSize ar cref := by
  unfold arenaClauseLits
  rw [List.length_map, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

public theorem arenaClauseLits_getElem {ar : List (BitVec 32)} {cref j : Nat}
    (hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length)
    (hj : j < arenaClauseSize ar cref) :
    (arenaClauseLits ar cref)[j]'(by rw [arenaClauseLits_length hbd]; exact hj) =
      (ar[cref + 3 + j]'(by omega)).toNat := by
  unfold arenaClauseLits
  simp [List.getElem_take, List.getElem_drop]

public theorem arenaClauseLits_congr {ar1 ar2 : List (BitVec 32)} {cref : Nat}
    (hsz : arenaClauseSize ar2 cref = arenaClauseSize ar1 cref)
    (hbd1 : cref + 3 + arenaClauseSize ar1 cref ≤ ar1.length)
    (hbd2 : cref + 3 + arenaClauseSize ar1 cref ≤ ar2.length)
    (hlits : ∀ j < arenaClauseSize ar1 cref, ar2[cref + 3 + j]? = ar1[cref + 3 + j]?) :
    arenaClauseLits ar2 cref = arenaClauseLits ar1 cref := by
  apply List.ext_getElem
  · rw [arenaClauseLits_length (by omega), arenaClauseLits_length hbd1, hsz]
  · intro j hj1 hj2
    have hj_sz : j < arenaClauseSize ar1 cref := by
      rw [arenaClauseLits_length hbd1] at hj2; exact hj2
    rw [arenaClauseLits_getElem (by omega) (hsz ▸ hj_sz), arenaClauseLits_getElem hbd1 hj_sz]
    have hget := hlits j hj_sz
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
    exact congrArg BitVec.toNat (Option.some.inj hget)

public theorem sparseWatchSliceOk_reloc {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit : Nat}
    (hcv : h.cur_vars.toNat ≤ h'.cur_vars.toNat)
    (hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar') :
    ∀ {p p' rem : Nat},
      (∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) →
      SparseWatchSliceOk F_cur h ar wstk lit p rem →
      SparseWatchSliceOk F_cur h' ar' wstk' lit p' rem
  | _, _, _, _, .empty => .empty
  | p, p', rem + 1, hw, .bin h0 hb hne hlt hent htail =>
    .bin (by rw [← h0]; exact hw 0 (by omega)) hb hne (by omega) hent
      (sparseWatchSliceOk_reloc hcv hrefs (fun k hk => by
        have hk1 := hw (k + 1) (by omega)
        rwa [show p' + 1 + k = p' + (k + 1) by omega,
          show p + 1 + k = p + (k + 1) by omega]) htail)
  | p, p', rem + 2, hw, .large h0 h1 hb hlt href htail =>
    .large (by rw [← h0]; exact hw 0 (by omega))
      (by rw [← h1]; exact hw 1 (by omega)) hb hlt (hrefs _ href)
      (sparseWatchSliceOk_reloc hcv hrefs (fun k hk => by
        have hk2 := hw (k + 2) (by omega)
        rwa [show p' + 2 + k = p' + (k + 2) by omega,
          show p + 2 + k = p + (k + 2) by omega]) htail)

public theorem sparseWatchSliceOk_mono {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit : Nat}
    (hcv : h.cur_vars.toNat ≤ h'.cur_vars.toNat)
    (hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar')
    {p rem : Nat} (hw : ∀ idx, p ≤ idx → idx < p + rem → wstk'[idx]? = wstk[idx]?)
    (hs : SparseWatchSliceOk F_cur h ar wstk lit p rem) :
    SparseWatchSliceOk F_cur h' ar' wstk' lit p rem :=
  sparseWatchSliceOk_reloc hcv hrefs (fun k hk => hw (p + k) (by omega) (by omega)) hs

public theorem sparseWatchSliceOk_append_bin {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32} :
    ∀ {p rem : Nat},
      SparseWatchSliceOk F_cur h ar wstk lit p rem →
      wstk[p + rem]? = some w0 → (w0 &&& pwBinFlag) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& pwLitMask).toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& pwLitMask).toNat]) →
      SparseWatchSliceOk F_cur h ar wstk lit p (rem + 1)
  | p, 0, .empty, hw0, hb, hne, hlt, hent =>
    .bin (by simpa using hw0) hb hne hlt hent .empty
  | p, rem + 1, .bin h0 hb0 hne0 hlt0 hent0 htail, hw0, hb, hne, hlt, hent =>
    .bin h0 hb0 hne0 hlt0 hent0 (sparseWatchSliceOk_append_bin htail
      (by rwa [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc]) hb hne hlt hent)
  | p, rem + 2, .large h0 h1 hb0 hlt0 href0 htail, hw0, hb, hne, hlt, hent =>
    .large h0 h1 hb0 hlt0 href0 (sparseWatchSliceOk_append_bin htail
      (by rwa [Nat.add_assoc, Nat.add_comm 2 rem, ← Nat.add_assoc]) hb hne hlt hent)

public theorem sparseWatchSliceOk_append_large {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit : Nat} {w0 cref : BitVec 32} :
    ∀ {p rem : Nat},
      SparseWatchSliceOk F_cur h ar wstk lit p rem →
      wstk[p + rem]? = some w0 → wstk[p + rem + 1]? = some cref →
      (w0 &&& pwBinFlag) = 0#32 → cref.toNat < 0x80000000 →
      cref.toNat ∈ arenaClauseRefs h ar →
      SparseWatchSliceOk F_cur h ar wstk lit p (rem + 2)
  | p, 0, .empty, hw0, hcr, hb, hlt, href =>
    .large (by simpa using hw0) (by simpa using hcr) hb hlt href .empty
  | p, rem + 1, .bin h0 hb0 hne0 hlt0 hent0 htail, hw0, hcr, hb, hlt, href =>
    .bin h0 hb0 hne0 hlt0 hent0 (sparseWatchSliceOk_append_large htail
      (by rwa [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc])
      (by rwa [show p + 1 + rem + 1 = p + (rem + 1) + 1 by omega])
      hb hlt href)
  | p, rem + 2, .large h0 h1 hb0 hlt0 href0 htail, hw0, hcr, hb, hlt, href =>
    .large h0 h1 hb0 hlt0 href0 (sparseWatchSliceOk_append_large htail
      (by rwa [Nat.add_assoc, Nat.add_comm 2 rem, ← Nat.add_assoc])
      (by rwa [show p + 2 + rem + 1 = p + (rem + 2) + 1 by omega])
      hb hlt href)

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
        dsimp only
        rw [show w1[p1 + 1]?.getD 0#32 = w2[p2 + 1]?.getD 0#32 by rw [heq 1 (by omega)]]
        congr 1; exact arenaWatchLargePairs_congr_slice fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 2 j] using heq (j + 2) (by omega)
    · simp only [hfl, ↓reduceIte]
      exact arenaWatchLargePairs_congr_slice fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq (j + 1) (by omega)

public theorem arenaWatchLargePairs_append_bin {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32} :
    ∀ {p rem : Nat},
      SparseWatchSliceOk F_cur h ar wstk lit p rem →
      wstk[p + rem]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 →
      arenaWatchLargePairs wstk p (rem + 1) = arenaWatchLargePairs wstk p rem
  | p, 0, .empty, hw0, hhi => by
    rw [Nat.add_zero] at hw0
    rw [arenaWatchLargePairs_succ]; simp only [hw0, Option.getD_some, hhi, ↓reduceIte]; rfl
  | p, rem + 1, .bin hp hhi _ _ _ htail, hw0, hhi0 => by
    have hhi' : (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
      rw [hp, Option.getD_some]; exact hhi
    rw [show rem + 1 + 1 = (rem + 1) + 1 from rfl, arenaWatchLargePairs_succ,
      ite_eq_right hhi']
    conv => rhs; rw [arenaWatchLargePairs_succ, ite_eq_right hhi']
    exact arenaWatchLargePairs_append_bin htail
      (by rwa [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc]) hhi0
  | p, rem + 2, .large hp0 hp1 hlo _ _ htail, hw0, hhi0 => by
    have hlo' : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
      rw [hp0, Option.getD_some]; exact hlo
    rw [show rem + 2 + 1 = (rem + 1 + 1) + 1 by omega, arenaWatchLargePairs_succ,
      ite_eq_left hlo']
    dsimp only
    conv => rhs; rw [show rem + 2 = (rem + 1) + 1 by omega, arenaWatchLargePairs_succ,
      ite_eq_left hlo']
    dsimp only; congr 1
    exact arenaWatchLargePairs_append_bin htail
      (by rwa [Nat.add_assoc, Nat.add_comm 2 rem, ← Nat.add_assoc]) hhi0

public theorem arenaWatchLargePairs_append_large {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit : Nat} {w0 cref : BitVec 32} :
    ∀ {p rem : Nat},
      SparseWatchSliceOk F_cur h ar wstk lit p rem →
      wstk[p + rem]? = some w0 → wstk[p + rem + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 →
      arenaWatchLargePairs wstk p (rem + 2) = arenaWatchLargePairs wstk p rem ++ [(w0, cref)]
  | p, 0, .empty, hw0, hw1, hlo => by
    rw [Nat.add_zero] at hw0 hw1
    rw [show (2 : Nat) = (0 + 1) + 1 from rfl, arenaWatchLargePairs_succ]
    simp [hw0, hlo, hw1, arenaWatchLargePairs]
  | p, rem + 1, .bin hp hhi _ _ _ htail, hw0, hw1, hlo => by
    have hhi' : (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
      rw [hp, Option.getD_some]; exact hhi
    rw [show rem + 1 + 2 = (rem + 2) + 1 by omega, arenaWatchLargePairs_succ, ite_eq_right hhi']
    conv => rhs; rw [arenaWatchLargePairs_succ, ite_eq_right hhi']
    exact arenaWatchLargePairs_append_large htail
      (by rwa [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc])
      (by rwa [show p + 1 + rem + 1 = p + (rem + 1) + 1 by omega]) hlo
  | p, rem + 2, .large hp0 hp1 hlo0 _ _ htail, hw0, hw1, hlo => by
    have hlo' : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
      rw [hp0, Option.getD_some]; exact hlo0
    rw [show rem + 2 + 2 = (rem + 2 + 1) + 1 by omega, arenaWatchLargePairs_succ, ite_eq_left hlo']
    dsimp only
    conv => rhs; rw [show rem + 2 = (rem + 1) + 1 by omega, arenaWatchLargePairs_succ,
      ite_eq_left hlo']
    dsimp only; rw [hp0, hp1, Option.getD_some, Option.getD_some, List.cons_append]
    congr 1
    exact arenaWatchLargePairs_append_large htail
      (by rwa [Nat.add_assoc, Nat.add_comm 2 rem, ← Nat.add_assoc])
      (by rwa [show p + 2 + rem + 1 = p + (rem + 2) + 1 by omega]) hlo

public theorem sparseWatchesInv_of_sublist {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)}
    (hw : SparseWatchesInv F_cur h ar wvec wstk)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hoom : h'.oom = h.oom)
    (hsl : SparseWatchSlicesInv F_cur h' ar wvec' wstk')
    (hsub : ∀ l < 2 * h.cur_vars.toNat,
      (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)).Sublist
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    SparseWatchesInv F_cur h' ar wvec' wstk' :=
  { bounds := hsl.bounds
    pos_off := hsl.pos_off
    disjoint := hsl.disjoint
    no_sentinel := hsl.no_sentinel
    slices := hsl.slices
    srch_ok := by unfold arenaClauseRefs; rw [hal]; exact hw.srch_ok
    large_pairs_ok := fun l hl => by
      have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
      have hp0 := hw.large_pairs_ok l hl0
      have hs := hsub l hl0
      refine ⟨(hs.map _).nodup hp0.1, fun pr hmem => ?_⟩
      have hpr := hp0.2 pr (hs.mem hmem)
      refine ⟨hcv ▸ hpr.1, ?_, ?_⟩
      · unfold arenaClauseRefs at *; rw [hal]; exact hpr.2.1
      · intro ho; exact hpr.2.2 (hoom ▸ ho) }

public theorem sparseWatchLargePairs0_of_sublist {h h' : FullHdr} {vs vs' : ArrVals}
    (hp : SparseWatchLargePairs0 h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = h.dense_mode) (har : vs'.arena = vs.arena)
    (hsub : ∀ l < 2 * h.cur_vars.toNat,
      (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l)).Sublist
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
          (watchSize vs.watch_vec l))) :
    SparseWatchLargePairs0 h' vs' := fun hdm' l hl => by
  have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  have h0 := hp (hdm ▸ hdm') l hl0
  have hs := hsub l hl0
  refine ⟨(hs.map _).nodup h0.1, fun pr hmem => ?_⟩
  have hpr := h0.2 pr (hs.mem hmem)
  refine ⟨hcv ▸ hpr.1, ?_, fun h0' hng => ?_⟩
  · unfold arenaClauseRefs; rw [hal, har]; exact hpr.2.1
  · rw [har] at hng ⊢; exact hpr.2.2 h0' hng

private theorem deduceReasonInv_with_hdr {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs : ArrVals} {idx : Nat} (hcv : h'.cur_vars = h.cur_vars)
    (har_refs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena)
    (hr : let p := (vs.trail[idx]?.getD 0#32).toNat
          let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
          if (rsn &&& pwBinFlag) ≠ 0#32 then
            let ot := (rsn &&& pwLitMask).toNat
            ot < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
            ((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8 ∨
              ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
                (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
          else
            rsn.toNat ∈ arenaClauseRefs h vs.arena ∧ arenaClauseGarb vs.arena rsn.toNat = false ∧
            ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
              q = p ∨
              (vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8 ∨
              ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
                (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat) :
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    if (rsn &&& pwBinFlag) ≠ 0#32 then
      let ot := (rsn &&& pwLitMask).toNat
      ot < 2 * h'.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
      ((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8 ∨
        ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
          (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
    else
      rsn.toNat ∈ arenaClauseRefs h' vs.arena ∧ arenaClauseGarb vs.arena rsn.toNat = false ∧
      ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
        q = p ∨
        (vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8 ∨
        ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat := by
  dsimp only at hr ⊢
  split at hr <;> split
  · rw [hcv]; exact hr
  · rename_i h1 h2; exact absurd h1 h2
  · rename_i h1 h2; exact absurd h2 h1
  · rw [har_refs]; exact hr

public theorem deduceCutCoreInvW_with_hdr {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs : ArrVals}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent)
    (hoom : h'.oom = h.oom := by rfl) :
    DeduceCutCoreInvW F0 F_cur cut h' vs := by
  have har_refs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  have har_inv : ArenaClausesInv F_cur h' vs.arena :=
    { len_ok := by rw [hal]; exact hw.arena.len_ok
      refs_wf := fun r hr => by rw [har_refs] at hr; rw [hal]; exact hw.arena.refs_wf r hr
      shrk_term := fun r hr hsh => by
        rw [har_refs] at hr; rw [hal]; exact hw.arena.shrk_term r hr hsh
      lits_lt := fun r hr hng => by
        rw [har_refs] at hr; rw [hcv]; exact hw.arena.lits_lt r hr hng
      entails := fun r hr hng => by rw [har_refs] at hr; exact hw.arena.entails r hr hng }
  have har_nd : ArenaVarsNodup h' vs.arena := fun r hr hng => by
    rw [har_refs] at hr; exact hw.arena_nodup r hr hng
  have hwat : SparseWatchesInv F_cur h' vs.arena vs.watch_vec vs.watch_stk :=
    { bounds := fun l hl => by rw [hcv] at hl; rw [hwl]; exact hw.watches.bounds l hl
      pos_off := fun l hl hp => by rw [hcv] at hl; exact hw.watches.pos_off l hl hp
      disjoint := fun l1 l2 h1 h2 hne hs1 hs2 => by
        rw [hcv] at h1 h2; exact hw.watches.disjoint l1 l2 h1 h2 hne hs1 hs2
      no_sentinel := fun l hl idx hi => by
        rw [hcv] at hl; exact hw.watches.no_sentinel l hl idx hi
      slices := fun l hl => by
        rw [hcv] at hl
        exact sparseWatchSliceOk_mono (by rw [hcv]; exact Nat.le_refl _)
          (fun r hr => by rw [har_refs]; exact hr) (fun _ _ _ => rfl) (hw.watches.slices l hl)
      srch_ok := har_refs ▸ hw.watches.srch_ok
      large_pairs_ok := fun l hl => by
        have hp := hw.watches.large_pairs_ok l (hcv ▸ hl)
        refine ⟨hp.1, fun pr hmem => ?_⟩
        have hpr := hp.2 pr hmem
        exact ⟨hcv ▸ hpr.1, har_refs ▸ hpr.2.1, fun ho => hpr.2.2 (hoom ▸ ho)⟩ }
  exact
    { ext_sound := by rw [hcv]; exact hw.ext_sound
      inconsistent_sound := fun hne => hw.inconsistent_sound (hinc ▸ hne)
      dense_zero := hdm ▸ hw.dense_zero
      arena := har_inv
      arena_nodup := har_nd
      watches := hwat
      cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
      trail_lits_lt := fun i hi => by rw [hte] at hi; rw [hcv]; exact hw.trail_lits_lt i hi
      trail_vars_nodup := fun i j hi hj => by
        rw [hte] at hi hj; exact hw.trail_vars_nodup i j hi hj
      vals_domain := fun l hl => by rw [hcv] at hl; exact hw.vals_domain l hl
      vals_neg_iff := fun l hl => by rw [hcv] at hl; exact hw.vals_neg_iff l hl
      trail_vals_true := fun i hi => by rw [hte] at hi; exact hw.trail_vals_true i hi
      vals_pos_on_trail := fun l hl hpos hpl => by
        rw [hcv] at hl; rw [hte]; exact hw.vals_pos_on_trail l hl hpos hpl
      vals_lvl_le := fun l hl hv => by
        rw [hcv] at hl; rw [hcl]; exact hw.vals_lvl_le l hl hv
      dec_earliest := fun i j hi hj => by
        rw [hte] at hi hj; exact hw.dec_earliest i j hi hj
      levels_inhabited := fun L h1 hle => by
        rw [hcl] at hle; rw [hte]; exact hw.levels_inhabited L h1 hle
      vals_level0_sound := fun l hl h0 hl0 => by
        rw [hcv] at hl; exact hw.vals_level0_sound l hl h0 hl0
      trail_pos_inv := fun i hi => by rw [hte] at hi; exact hw.trail_pos_inv i hi
      vals_level0_rsn_none := fun l hl h0 hl0 => by
        rw [hcv] at hl; exact hw.vals_level0_rsn_none l hl h0 hl0
      frame_trail_lt := fun L hL => by
        rw [hcl] at hL; rw [hte]; exact hw.frame_trail_lt L hL
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        rw [hcl] at hL2; exact hw.frame_trail_mono L1 L2 h12 hL2
      frame_trail_before_lt := fun L h1 hL => by
        rw [hcl] at hL; exact hw.frame_trail_before_lt L h1 hL
      reason_inv_below := fun idx hi hlt hne => by
        rw [hte] at hi; rw [hcl] at hlt
        exact deduceReasonInv_with_hdr hcv har_refs (hw.reason_inv_below idx hi hlt hne)
      reason_lit_mem_below := fun idx hi hlt hne hlg => by
        rw [hte] at hi; rw [hcl] at hlt; exact hw.reason_lit_mem_below idx hi hlt hne hlg
      cut_le := by rw [hte]; exact hw.cut_le
      reason_inv_cut := fun idx hi hne =>
        deduceReasonInv_with_hdr hcv har_refs (hw.reason_inv_cut idx hi hne)
      reason_lit_mem_cut := hw.reason_lit_mem_cut }

public theorem deduceCutCoreInvW_shrink_cut {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut cut' : Nat} {h : FullHdr} {vs : ArrVals}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hle : cut' ≤ cut) :
    DeduceCutCoreInvW F0 F_cur cut' h vs :=
  ⟨hw.toDeduceOtfsCoreInvW, Nat.le_trans hle hw.cut_le,
   fun idx hidx => hw.reason_inv_cut idx (Nat.lt_of_lt_of_le hidx hle),
   fun idx hidx => hw.reason_lit_mem_cut idx (Nat.lt_of_lt_of_le hidx hle)⟩

private theorem arenaScanRefs_mem_ge {ar : List (BitVec 32)} {alen : Nat} :
    ∀ pos fuel x, x ∈ arenaScanRefs ar alen pos fuel →
      (∀ q ∈ arenaScanRefs ar alen pos fuel, q + 3 ≤ arenaNextOff ar alen q) →
      pos ≤ x
  | _, 0, _, hx, _ => by simp [arenaScanRefs] at hx
  | pos, fuel + 1, x, hx, hstep => by
    unfold arenaScanRefs at hx; split at hx
    · rename_i hpos
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.le_refl _
      · have h1 := hstep pos (by unfold arenaScanRefs; simp [hpos])
        have h2 := arenaScanRefs_mem_ge (arenaNextOff ar alen pos) fuel x hx
          fun q hq => hstep q (by unfold arenaScanRefs; simp [hpos, hq])
        omega
    · simp at hx

private theorem arenaScanRefs_disjoint {ar : List (BitVec 32)} {alen : Nat} :
    ∀ pos fuel r1 r2,
      r1 ∈ arenaScanRefs ar alen pos fuel → r2 ∈ arenaScanRefs ar alen pos fuel →
      (∀ q ∈ arenaScanRefs ar alen pos fuel, q + 3 ≤ arenaNextOff ar alen q) → r1 ≠ r2 →
      (r1 < r2 ∧ arenaNextOff ar alen r1 ≤ r2) ∨
      (r2 < r1 ∧ arenaNextOff ar alen r2 ≤ r1)
  | _, 0, _, _, hr1, _, _, _ => by simp [arenaScanRefs] at hr1
  | pos, fuel + 1, r1, r2, hr1, hr2, hstep, hne => by
    unfold arenaScanRefs at hr1 hr2; split at hr1
    · rename_i hpos
      have hp_mem : pos ∈ arenaScanRefs ar alen pos (fuel + 1) := by
        unfold arenaScanRefs; simp [hpos]
      have hp_step := hstep pos hp_mem
      have hsub_step : ∀ q ∈ arenaScanRefs ar alen (arenaNextOff ar alen pos) fuel,
          q + 3 ≤ arenaNextOff ar alen q := fun q hq =>
        hstep q (by unfold arenaScanRefs; simp [hpos, hq])
      have hpos' : pos + 3 ≤ alen := hpos
      simp only [hpos', ↓reduceIte, List.mem_cons] at hr1 hr2
      rcases hr1 with rfl | hr1 <;> rcases hr2 with rfl | hr2
      · exact absurd rfl hne
      · have hle := arenaScanRefs_mem_ge (arenaNextOff ar alen r1) fuel r2 hr2 hsub_step
        exact Or.inl ⟨by omega, hle⟩
      · have hle := arenaScanRefs_mem_ge (arenaNextOff ar alen r2) fuel r1 hr1 hsub_step
        exact Or.inr ⟨by omega, hle⟩
      · exact arenaScanRefs_disjoint (arenaNextOff ar alen pos) fuel r1 r2 hr1 hr2 hsub_step hne
    · simp at hr1

private theorem arenaSkipShrk_hits_sentinel {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel t : Nat}, p ≤ t → t < alen → ar[t]? = some 0xFFFFFFFF#32 → t - p < fuel →
      ∃ t0, p ≤ t0 ∧ t0 ≤ t ∧ arenaSkipShrk ar alen p fuel = t0 + 1 ∧
        ar[t0]? = some 0xFFFFFFFF#32
  | _, 0, _, _, _, _, hfl => by omega
  | p, fuel + 1, t, hpt, ht, hsent, hfl => by
    have hplt : p < alen := by omega
    unfold arenaSkipShrk; simp only [hplt, ↓reduceIte]; split
    · rename_i hne
      have hpne : p ≠ t := by intro heq; subst heq; simp [hsent] at hne
      obtain ⟨t0, h1, h2, h3, h4⟩ := arenaSkipShrk_hits_sentinel (ar := ar) (alen := alen)
        (p := p + 1) (fuel := fuel) (t := t) (by omega) ht hsent (by omega)
      exact ⟨t0, by omega, h2, h3, h4⟩
    · rename_i heq
      have hsent_p : ar[p]? = some 0xFFFFFFFF#32 := by
        cases hget : ar[p]? with
        | none =>
          exfalso
          have hge_p : ar.length ≤ p := by
            by_cases hlt_len : p < ar.length
            · rw [List.getElem?_eq_getElem hlt_len] at hget; cases hget
            · omega
          have hlt_t : t < ar.length := by
            by_cases hlt_len : t < ar.length
            · exact hlt_len
            · exfalso; rw [List.getElem?_eq_none (by omega)] at hsent; cases hsent
          omega
        | some v =>
          rw [hget, Option.getD_some] at heq
          have hv : v = 0xFFFFFFFF#32 := Classical.byContradiction heq
          rw [hv]
      exact ⟨p, Nat.le_refl _, hpt, rfl, hsent_p⟩

private theorem arenaNextOff_hits_sentinel {ar : List (BitVec 32)} {alen r t : Nat}
    (hr3 : r + 3 ≤ alen) (hshrk : (ar[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32)
    (ht1 : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t) (ht2 : t < alen)
    (hsent : ar[t]? = some 0xFFFFFFFF#32) :
    let nxt := arenaNextOff ar alen r
    ∃ t0, r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t0 ∧ t0 ≤ t ∧ nxt = t0 + 1 ∧
      ar[t0]? = some 0xFFFFFFFF#32 := by
  have hnot1 : ¬ (r + 3 > alen) := by omega
  have hnot2 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen) := by omega
  change ∃ t0, _ ∧ _ ∧ arenaNextOff ar alen r = t0 + 1 ∧ _
  unfold arenaNextOff
  split
  · exact absurd ‹_› hnot1
  · dsimp only; split
    · exact absurd ‹_› hnot2
    · exact arenaSkipShrk_hits_sentinel (ar := ar) (alen := alen)
        (p := r + 3 + (ar[r + 2]?.getD 0#32).toNat)
        (fuel := alen - (r + 3 + (ar[r + 2]?.getD 0#32).toNat)) (t := t)
        ht1 ht2 hsent (by omega)

/-- Generic header-word update (`ar.set cref hdr'`) preserving layout, `PH_SHRK`, sizes,
literals, and active positive-level reason clauses (either preserving `PH_GARB` or setting
`PH_GARB` on an unused clause). -/
public theorem arenaHdr_upd_preserves_cutCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h h' : FullHdr} {vs : ArrVals} {cref : Nat} {hdr' : BitVec 32}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hal : h.arena_len.toNat ≤ vs.arena.length)
    (hcv : h'.cur_vars = h.cur_vars) (hal_eq : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent)
    (href : cref ∈ arenaClauseRefs h vs.arena)
    (hshrk : (hdr' &&& phShrk) = (arenaHdr vs.arena cref &&& phShrk))
    (hgarb : (hdr' &&& phGarb) = (arenaHdr vs.arena cref &&& phGarb) ∨
      ((hdr' &&& phGarb) ≠ 0#32 ∧ ∀ idx < h.trail_end.toNat,
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
        (idx < cut ∨ (vs.level[v]?.getD 0#32).toNat < h.cur_level.toNat) →
        rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ cref))
    (hoom : h'.oom = h.oom := by rfl) :
    let ar' := vs.arena.set cref hdr'
    let vs' := { vs with arena := ar' }
    DeduceCutCoreInvW F0 F_cur cut h' vs' ∧
    arenaClauseRefs h' ar' = arenaClauseRefs h vs.arena ∧
    ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r ∧
      (r ≠ cref → arenaClauseGarb ar' r = arenaClauseGarb vs.arena r) ∧
      ((hdr' &&& phGarb) = (arenaHdr vs.arena cref &&& phGarb) →
        arenaClauseGarb ar' r = arenaClauseGarb vs.arena r) := by
  intro ar' vs'
  have hwf_c := hw.arena.refs_wf cref href
  have hcr_len : cref < vs.arena.length := by omega
  have har_len' : ar'.length = vs.arena.length := List.length_set
  have hdisj : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      (cref < r ∨ arenaNextOff vs.arena h.arena_len.toNat r ≤ cref) ∧
      (r < cref ∨ arenaNextOff vs.arena h.arena_len.toNat cref ≤ r) := by
    intro r hr hne
    rcases arenaScanRefs_disjoint 0 h.arena_len.toNat r cref hr href
        (fun q hq => by have := hw.arena.refs_wf q hq; omega) hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inr h2, Or.inl h1⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
  have hnext : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr
    have hwf_r := hw.arena.refs_wf r hr
    by_cases hrc : r = cref
    · subst hrc
      unfold arenaNextOff
      have hnot : ¬ (r + 3 > h.arena_len.toNat) := by omega
      simp only [hnot, ↓reduceIte, ar', List.getElem?_set_self hcr_len,
        List.getElem?_set_ne (by omega : r ≠ r + 2), Option.getD_some]
      split
      · rfl
      · rename_i hle_p
        have hsh_iff : (hdr' &&& 0x00800000#32 ≠ 0#32) ↔
            ((vs.arena[r]?.getD 0#32) &&& 0x00800000#32 ≠ 0#32) := by
          change (hdr' &&& phShrk ≠ 0#32) ↔ (arenaHdr vs.arena r &&& phShrk ≠ 0#32)
          rw [hshrk]
        split <;> split
        · have hskip : ∀ p fuel, r < p →
              arenaSkipShrk (vs.arena.set r hdr') h.arena_len.toNat p fuel =
              arenaSkipShrk vs.arena h.arena_len.toNat p fuel := by
            intro p fuel; induction fuel generalizing p with
            | zero => intro _; rfl
            | succ f ih =>
              intro hrp; unfold arenaSkipShrk; split
              · rw [List.getElem?_set_ne (by omega)]; split
                · exact ih (p + 1) (by omega)
                · rfl
              · rfl
          exact hskip _ _ (by omega)
        · exact absurd (hsh_iff.mp ‹_›) ‹_›
        · exact absurd (hsh_iff.mpr ‹_›) ‹_›
        · rfl
    · have hd := hdisj r hr hrc
      refine arenaNextOff_congr_block (List.getElem?_set_ne (Ne.symm hrc))
        (List.getElem?_set_ne (by omega)) fun k hk1 hk2 => List.getElem?_set_ne ?_
      rcases hd.1 with hlt | hle <;> omega
  have hrefs_eq : arenaClauseRefs h' ar' = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal_eq]
    exact arenaScanRefs_congr 0 h.arena_len.toNat hnext
  have hprops : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r ∧
      (r ≠ cref → arenaClauseGarb ar' r = arenaClauseGarb vs.arena r) ∧
      ((hdr' &&& phGarb) = (arenaHdr vs.arena cref &&& phGarb) →
        arenaClauseGarb ar' r = arenaClauseGarb vs.arena r) ∧
      (arenaClauseGarb ar' r = false → arenaClauseGarb vs.arena r = false) := by
    intro r hr
    have hwf_r := hw.arena.refs_wf r hr
    have hne2 : cref ≠ r + 2 := by
      by_cases hrc : r = cref
      · omega
      · rcases (hdisj r hr hrc).1 with hlt | hle <;> omega
    have hsz : arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
      unfold arenaClauseSize; rw [List.getElem?_set_ne hne2]
    have hlits : arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
      refine arenaClauseLits_congr hsz (by omega) (by rw [har_len']; omega) fun j hj => ?_
      refine List.getElem?_set_ne ?_
      by_cases hrc : r = cref
      · omega
      · rcases (hdisj r hr hrc).1 with hlt | hle <;> omega
    have hgb_ne : r ≠ cref → arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := fun hne => by
      unfold arenaClauseGarb arenaHdr; rw [List.getElem?_set_ne (Ne.symm hne)]
    have hgb_eq : (hdr' &&& phGarb) = (arenaHdr vs.arena cref &&& phGarb) →
        arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := fun hge => by
      by_cases hrc : r = cref
      · subst hrc
        unfold arenaClauseGarb arenaHdr
        rw [List.getElem?_set_self hcr_len, Option.getD_some]
        change (hdr' &&& phGarb != 0#32) = (arenaHdr vs.arena r &&& phGarb != 0#32)
        rw [hge]
      · exact hgb_ne hrc
    have hgb_mono : arenaClauseGarb ar' r = false → arenaClauseGarb vs.arena r = false := by
      intro hng
      by_cases hrc : r = cref
      · subst hrc
        rcases hgarb with hge | ⟨hnz, _⟩
        · rwa [← hgb_eq hge]
        · unfold arenaClauseGarb arenaHdr at hng
          rw [List.getElem?_set_self hcr_len, Option.getD_some] at hng
          change (hdr' &&& phGarb != 0#32) = false at hng
          simp only [bne_eq_false_iff_eq] at hng
          exact absurd hng hnz
      · rwa [← hgb_ne hrc]
    exact ⟨hsz, hlits, hgb_ne, hgb_eq, hgb_mono⟩
  have hgb_rsn : ∀ idx < h.trail_end.toNat,
      (idx < cut ∨ (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
        h.cur_level.toNat) →
      let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs h vs.arena →
      arenaClauseGarb ar' rsn.toNat = false := fun idx hi hcond hne hlg hrm => by
    have hgb0 : arenaClauseGarb vs.arena
        (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = false := by
      have hneg : ¬((vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& pwBinFlag) ≠ 0#32) := by simpa using hlg
      rcases hcond with hlt | hlt
      · have hr := hw.reason_inv_cut idx hlt hne
        dsimp only at hr; simp only [hneg, ↓reduceIte] at hr; exact hr.2.1
      · have hr := hw.reason_inv_below idx hi hlt hne
        dsimp only at hr; simp only [hneg, ↓reduceIte] at hr; exact hr.2.1
    rcases hgarb with hge | ⟨_, hunused⟩
    · rw [(hprops _ hrm).2.2.2.1 hge]; exact hgb0
    · rw [(hprops _ hrm).2.2.1 (hunused idx hi hcond hne hlg)]; exact hgb0
  have har_inv : ArenaClausesInv F_cur h' ar' :=
    { len_ok := by rw [hal_eq]; exact hw.arena.len_ok
      refs_wf := fun r hr => by
        rw [hrefs_eq] at hr; rw [hal_eq, (hprops r hr).1, hnext r hr]
        exact hw.arena.refs_wf r hr
      shrk_term := fun r hr hsh => by
        rw [hrefs_eq] at hr; rw [hal_eq, (hprops r hr).1]
        have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
          by_cases hrc : r = cref
          · subst hrc
            have h0 : (arenaHdr ar' r &&& phShrk) = (arenaHdr vs.arena r &&& phShrk) := by
              unfold arenaHdr; rw [List.getElem?_set_self hcr_len, Option.getD_some]; exact hshrk
            change (arenaHdr vs.arena r &&& phShrk) ≠ 0#32; rw [← h0]; exact hsh
          · unfold arenaHdr at hsh ⊢; rwa [List.getElem?_set_ne (Ne.symm hrc)] at hsh
        obtain ⟨t, ht1, ht2, hts⟩ := hw.arena.shrk_term r hr hsh0
        have hwf_r := hw.arena.refs_wf r hr
        obtain ⟨t0, ht0_1, ht0_2, hnxt_r, ht0_sent⟩ :=
          arenaNextOff_hits_sentinel hwf_r.1 hsh0 ht1 ht2 hts
        have hne_t0 : cref ≠ t0 := by
          by_cases hrc : r = cref
          · omega
          · rcases (hdisj r hr hrc).1 with hlt | hle <;> omega
        exact ⟨t0, ht0_1, by omega, by rw [List.getElem?_set_ne hne_t0]; exact ht0_sent⟩
      lits_lt := fun r hr hng => by
        rw [hrefs_eq] at hr; rw [hcv, (hprops r hr).2.1]
        exact hw.arena.lits_lt r hr ((hprops r hr).2.2.2.2 hng)
      entails := fun r hr hng => by
        rw [hrefs_eq] at hr; rw [(hprops r hr).2.1]
        exact hw.arena.entails r hr ((hprops r hr).2.2.2.2 hng) }
  have har_nd : ArenaVarsNodup h' ar' := fun r hr hng => by
    rw [hrefs_eq] at hr; rw [(hprops r hr).2.1]
    exact hw.arena_nodup r hr ((hprops r hr).2.2.2.2 hng)
  have hw0 : DeduceCutCoreInvW F0 F_cur cut h' vs :=
    deduceCutCoreInvW_with_hdr hw hcv hal_eq hwl hte hcl hdm hinc hoom
  have hne_slot : ∀ r ∈ arenaClauseRefs h vs.arena, ∀ off, 1 ≤ off → off ≤ 4 →
      (r = cref → off ≤ 4) → cref ≠ r + off := fun r hr off h1 h4 _ => by
    by_cases hrc : r = cref
    · omega
    · rcases (hdisj r hr hrc).1 with hlt | hle
      · omega
      · have := (hw.arena.refs_wf r hr).2.1; have := (hw.arena.refs_wf r hr).2.2.1; omega
  have hwat' : SparseWatchesInv F_cur h' ar' vs.watch_vec vs.watch_stk :=
    { hw0.watches with
      slices := fun l hl => sparseWatchSliceOk_mono (Nat.le_refl _)
        (fun r hr => by
          have : r ∈ arenaClauseRefs h vs.arena := by
            unfold arenaClauseRefs at hr ⊢; rw [hal_eq] at hr; exact hr
          rw [hrefs_eq]; exact this)
        (fun _ _ _ => rfl) (hw0.watches.slices l hl)
      srch_ok := fun r hr hng => by
        have hr0 : r ∈ arenaClauseRefs h vs.arena := hrefs_eq ▸ hr
        have hng0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false :=
          (hprops r hr0).2.2.2.2 hng
        have hs0 := hw.watches.srch_ok r hr0 hng0
        have hne1 : cref ≠ r + 1 := hne_slot r hr0 1 (by decide) (by decide) (fun _ => by omega)
        have hne2 : cref ≠ r + 2 := hne_slot r hr0 2 (by decide) (by decide) (fun _ => by omega)
        dsimp only [ar']; rwa [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]
      large_pairs_ok := fun l hl => by
        have hp0 := hw0.watches.large_pairs_ok l hl
        refine ⟨hp0.1, fun pr hmem => ?_⟩
        have hpr := hp0.2 pr hmem
        have hr0 : pr.2.toNat ∈ arenaClauseRefs h vs.arena := by
          unfold arenaClauseRefs at hpr ⊢; rw [← hal_eq]; exact hpr.2.1
        refine ⟨hpr.1, hrefs_eq.symm ▸ hr0, ?_⟩
        intro ho hng'
        have hng0 : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false :=
          (hprops pr.2.toNat hr0).2.2.2.2 hng'
        have h34 := hpr.2.2 ho hng0
        have hne3 : cref ≠ pr.2.toNat + 3 :=
          hne_slot pr.2.toNat hr0 3 (by decide) (by decide) (fun _ => by omega)
        have hne4 : cref ≠ pr.2.toNat + 4 :=
          hne_slot pr.2.toNat hr0 4 (by decide) (by decide) (fun _ => by omega)
        dsimp only [ar']; rwa [List.getElem?_set_ne hne3, List.getElem?_set_ne hne4] }
  refine ⟨⟨{ hw0.toDeduceOtfsCoreInvW with
      arena := har_inv
      arena_nodup := har_nd
      watches := hwat'
      reason_inv_below := fun idx hi hlt hne => by
        have hr := hw0.reason_inv_below idx hi hlt hne
        dsimp only at hr ⊢
        split at hr <;> split
        · exact hr
        · rename_i h1 h2; exact absurd h1 h2
        · rename_i h1 h2; exact absurd h2 h1
        · rename_i h1 hbin
          have hbin' : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 &&& pwBinFlag) = 0#32 := Classical.not_not.mp h1
          have hrm : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32).toNat ∈ arenaClauseRefs h vs.arena := by
            unfold arenaClauseRefs at hr ⊢; rw [← hal_eq]; exact hr.1
          rw [hrefs_eq, (hprops _ hrm).2.1]
          exact ⟨hrm, hgb_rsn idx (by rw [← hte]; exact hi)
            (Or.inr (by rw [← hcl]; exact hlt)) hne hbin' hrm, hr.2.2⟩
      reason_lit_mem_below := fun idx hi hlt hne hlg => by
        have hr := hw0.reason_inv_below idx hi hlt hne
        dsimp only at hr
        have hneg : ¬((vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& pwBinFlag) ≠ 0#32) := by simpa using hlg
        split at hr
        · exact absurd ‹_› hneg
        · have hrm : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32).toNat ∈ arenaClauseRefs h vs.arena := by
            unfold arenaClauseRefs at hr ⊢; rw [← hal_eq]; exact hr.1
          rw [(hprops _ hrm).2.1]
          exact hw0.reason_lit_mem_below idx hi hlt hne hlg },
    hw0.cut_le,
    fun idx hi hne => by
      have hr := hw0.reason_inv_cut idx hi hne
      dsimp only at hr ⊢
      split at hr <;> split
      · exact hr
      · rename_i h1 h2; exact absurd h1 h2
      · rename_i h1 h2; exact absurd h2 h1
      · rename_i h1 hbin
        have hbin' : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& pwBinFlag) = 0#32 := Classical.not_not.mp h1
        have hrm : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32).toNat ∈ arenaClauseRefs h vs.arena := by
          unfold arenaClauseRefs at hr ⊢; rw [← hal_eq]; exact hr.1
        rw [hrefs_eq, (hprops _ hrm).2.1]
        exact ⟨hrm, hgb_rsn idx (by have := hw.cut_le; omega) (Or.inl hi) hne hbin' hrm, hr.2.2⟩,
    fun idx hi hne hlg => by
      have hr := hw0.reason_inv_cut idx hi hne
      dsimp only at hr
      have hneg : ¬((vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& pwBinFlag) ≠ 0#32) := by simpa using hlg
      split at hr
      · exact absurd ‹_› hneg
      · have hrm : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32).toNat ∈ arenaClauseRefs h vs.arena := by
          unfold arenaClauseRefs at hr ⊢; rw [← hal_eq]; exact hr.1
        rw [(hprops _ hrm).2.1]
        exact hw0.reason_lit_mem_cut idx hi hne hlg⟩, hrefs_eq,
    fun r hr => ⟨(hprops r hr).1, (hprops r hr).2.1, (hprops r hr).2.2.1, (hprops r hr).2.2.2.1⟩⟩

/-- Setting `PH_GARB` (`||| phGarb`) at an unused clause `cref` preserves `DeduceCutCoreInvW`. -/
public theorem markGarb_preserves_cutCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h h' : FullHdr} {vs : ArrVals} {cref : Nat}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hal : h.arena_len.toNat ≤ vs.arena.length)
    (hcv : h'.cur_vars = h.cur_vars) (hal_eq : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent)
    (href : cref ∈ arenaClauseRefs h vs.arena)
    (hunused : ∀ idx < h.trail_end.toNat,
      let v := (vs.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
      (idx < cut ∨ (vs.level[v]?.getD 0#32).toNat < h.cur_level.toNat) →
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ cref)
    (hoom : h'.oom = h.oom := by rfl) :
    let hdr' := arenaHdr vs.arena cref ||| phGarb
    let ar' := vs.arena.set cref hdr'
    let vs' := { vs with arena := ar' }
    DeduceCutCoreInvW F0 F_cur cut h' vs' ∧
    arenaClauseRefs h' ar' = arenaClauseRefs h vs.arena ∧
    ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r ∧
      (r ≠ cref → arenaClauseGarb ar' r = arenaClauseGarb vs.arena r) := by
  have hbits := bv32_or_garb_bits (arenaHdr vs.arena cref)
  have hres := arenaHdr_upd_preserves_cutCore hw hal hcv hal_eq hwl hte hcl hdm hinc href
    hbits.2.2 (Or.inr ⟨hbits.1, hunused⟩) hoom
  exact ⟨hres.1, hres.2.1, fun r hr =>
    ⟨(hres.2.2 r hr).1, (hres.2.2 r hr).2.1, (hres.2.2 r hr).2.2.1⟩⟩

/-- Defragmenting watches preserves `SparseWatchesInv`. -/
public theorem sparseWatchesInv_of_defrag {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)}
    (hw : SparseWatchesInv F_cur h ar wvec wstk) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hlay : WatchStackLayout h' wvec' wstk')
    (hslices : ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hoom : h'.oom = h.oom := by rfl) :
    SparseWatchesInv F_cur h' ar wvec' wstk' := by
  have hsl : SparseWatchSlicesInv F_cur h' ar wvec' wstk' :=
    { bounds := hlay.bounds
      pos_off := hlay.pos_off
      disjoint := hlay.disjoint
      no_sentinel := hlay.no_sentinel
      slices := fun l hl => by
        rw [hcv] at hl
        obtain ⟨hsz, hk⟩ := hslices l hl
        rw [hsz]
        have hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar := fun r hr => by
          unfold arenaClauseRefs at hr ⊢; rwa [hal]
        exact sparseWatchSliceOk_reloc (by rw [hcv]; exact Nat.le_refl _)
          hrefs hk (hw.slices l hl) }
  exact sparseWatchesInv_of_sublist hw hcv hal hoom hsl fun l hl => by
    obtain ⟨hsz, hk⟩ := hslices l hl
    rw [hsz, arenaWatchLargePairs_congr_slice hk]
    exact List.Sublist.refl _

/-- Pushing a binary watch entry `(w0)` onto `lit` preserves `SparseWatchesInv`. -/
public theorem sparseWatchesInv_push_bin {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)} {lit w0 : BitVec 32}
    (hw : SparseWatchesInv F_cur h ar wvec wstk) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hlay : WatchStackLayout h' wvec' wstk')
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hw0_bin : (w0 &&& pwBinFlag) ≠ 0#32) (hw0_ne : w0 ≠ 0xFFFFFFFF#32)
    (hw0_lt : (w0 &&& pwLitMask).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, (w0 &&& pwLitMask).toNat]))
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz_lit : watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 1)
    (hpref : ∀ k < watchSize wvec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)
    (hnew : wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0)
    (hoom : h'.oom = h.oom := by rfl) :
    SparseWatchesInv F_cur h' ar wvec' wstk' := by
  have hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar := fun r hr => by
    unfold arenaClauseRefs at hr ⊢; rwa [hal]
  have hpre := sparseWatchSliceOk_reloc (by rw [hcv]; exact Nat.le_refl _) hrefs hpref
    (hw.slices lit.toNat hlit)
  have hsl : SparseWatchSlicesInv F_cur h' ar wvec' wstk' :=
    { bounds := hlay.bounds, pos_off := hlay.pos_off, disjoint := hlay.disjoint,
      no_sentinel := hlay.no_sentinel, slices := fun l hl => by
        rw [hcv] at hl
        by_cases hle : l = lit.toNat
        · subst hle; rw [hsz_lit]
          exact sparseWatchSliceOk_append_bin hpre hnew hw0_bin hw0_ne
            (by rw [hcv]; exact hw0_lt) hent
        · obtain ⟨hsz, hk⟩ := hother l hl hle
          rw [hsz]
          exact sparseWatchSliceOk_reloc (by rw [hcv]; exact Nat.le_refl _)
            hrefs hk (hw.slices l hl) }
  exact sparseWatchesInv_of_sublist hw hcv hal hoom hsl fun l hl => by
    by_cases hle : l = lit.toNat
    · subst hle; rw [hsz_lit]
      rw [arenaWatchLargePairs_append_bin hpre hnew hw0_bin, arenaWatchLargePairs_congr_slice hpref]
      exact List.Sublist.refl _
    · obtain ⟨hsz, hk⟩ := hother l hl hle
      rw [hsz, arenaWatchLargePairs_congr_slice hk]
      exact List.Sublist.refl _

/-- Pushing a 2-word large watch `(w0, cref)` onto `lit` preserves `SparseWatchesInv`. -/
public theorem sparseWatchesInv_push_large {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)} {lit w0 cref : BitVec 32}
    (hw : SparseWatchesInv F_cur h ar wvec wstk) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hlay : WatchStackLayout h' wvec' wstk')
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hw0_nobin : (w0 &&& pwBinFlag) = 0#32) (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat)
    (hcr_lt : cref.toNat < 0x80000000) (href : cref.toNat ∈ arenaClauseRefs h ar)
    (hnot_in : ∀ pr ∈ arenaWatchLargePairs wstk (watchOff wvec lit.toNat)
      (watchSize wvec lit.toNat), pr.2.toNat ≠ cref.toNat)
    (hslot : h'.oom = 0#64 → ((ar[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (ar[cref.toNat + 3]?.getD 0#32).toNat = lit.toNat ∨
      (ar[cref.toNat + 4]?.getD 0#32).toNat = lit.toNat)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz_lit : watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 2)
    (hpref : ∀ k < watchSize wvec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)
    (hnew0 : wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0)
    (hnew1 : wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some cref)
    (hoom : h'.oom = h.oom := by rfl) :
    SparseWatchesInv F_cur h' ar wvec' wstk' := by
  have hrefs : ∀ r ∈ arenaClauseRefs h ar, r ∈ arenaClauseRefs h' ar := fun r hr => by
    unfold arenaClauseRefs at hr ⊢; rwa [hal]
  have hpre := sparseWatchSliceOk_reloc (by rw [hcv]; exact Nat.le_refl _) hrefs hpref
    (hw.slices lit.toNat hlit)
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, hlay.no_sentinel, ?_, ?_, ?_⟩
  · intro l hl; rw [hcv] at hl
    by_cases hle : l = lit.toNat
    · subst hle; rw [hsz_lit]
      exact sparseWatchSliceOk_append_large hpre hnew0 hnew1 hw0_nobin hcr_lt (hrefs _ href)
    · obtain ⟨hsz, hk⟩ := hother l hl hle
      rw [hsz]
      exact sparseWatchSliceOk_reloc (by rw [hcv]; exact Nat.le_refl _) hrefs hk (hw.slices l hl)
  · unfold arenaClauseRefs; rw [hal]; exact hw.srch_ok
  · intro l hl; rw [hcv] at hl
    by_cases hle : l = lit.toNat
    · subst hle; rw [hsz_lit, arenaWatchLargePairs_append_large hpre hnew0 hnew1 hw0_nobin,
        arenaWatchLargePairs_congr_slice hpref]
      have hprev := hw.large_pairs_ok lit.toNat hlit
      refine ⟨?_, fun pr hmem => ?_⟩
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hprev.1, by simp, fun x hx y hy heq => ?_⟩
        simp only [List.mem_singleton] at hy
        obtain ⟨pr, hpr_mem, hpr_eq⟩ := List.mem_map.mp hx
        exact hnot_in pr hpr_mem (hpr_eq.trans (heq.trans hy))
      · rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · have hpr := hprev.2 pr hmem
          refine ⟨hcv ▸ hpr.1, ?_, fun ho => hpr.2.2 (hoom ▸ ho)⟩
          unfold arenaClauseRefs; rw [hal]; exact hpr.2.1
        · exact ⟨hcv ▸ hw0_lt, hrefs _ href, hslot⟩
    · obtain ⟨hsz, hk⟩ := hother l hl hle
      rw [hsz, arenaWatchLargePairs_congr_slice hk]
      have hprev := hw.large_pairs_ok l hl
      refine ⟨hprev.1, fun pr hmem => ?_⟩
      have hpr := hprev.2 pr hmem
      exact ⟨hcv ▸ hpr.1, hrefs _ hpr.2.1, fun ho => hpr.2.2 (hoom ▸ ho)⟩

public theorem anaLitHdr_max_vars (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    (Spec.Deduce.anaLitHdr h mcl tc tl ant res).max_vars = h.max_vars := by cases h; rfl

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
