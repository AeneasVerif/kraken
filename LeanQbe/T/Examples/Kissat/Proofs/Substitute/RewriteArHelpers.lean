/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure Helpers, Spatial Carvers & Loop Invariants for `kissat_substitute_clauses`
(`Proofs.Substitute.RewriteArHelpers`)

Provides the `3`-array FrameCalc spatial view (`RaScanMem0`, `ra_open_mem0`, `ra_close_mem0`,
`ra_scanRest_eq`) and pure `FullHdr` + `ArrVals` arena clause-rewrite invariants and transition
lemmas for `kissat_substitute_clauses` (`set_option framecalc.check true`, zero `Src.*` imports,
zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Spatial Carvers & Scan Header Equivalence -/

/-- `3`-array active footprint directly accessed inside `kissat_substitute_clauses` loops. -/
@[expose] public def raScanArrs : List ArrayFieldTag :=
  [.arena, .repr, .lit_mark]

/-- Complement of `raScanArrs` inside `substClausesArrs`. -/
@[expose] public def raScanRest : List ArrayFieldTag :=
  substClausesArrs.filter (· ∉ raScanArrs)

/-- Header fields mutated directly inside a clause rewrite step (`arena_garbage`, `oom`). -/
@[expose] public def RaHdrEq (h_out h : FullHdr) : Prop :=
  h = (h_out.set_arena_garbage h.arena_garbage).set_oom h.oom

public theorem raHdrEq_refl (h : FullHdr) : RaHdrEq h h := by cases h; rfl

public theorem raHdrEq_set_ag {h_out h : FullHdr} (heq : RaHdrEq h_out h) (ag : BitVec 64) :
    RaHdrEq h_out (h.set_arena_garbage ag) := by
  unfold RaHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem raHdrEq_set_oom {h_out h : FullHdr} (heq : RaHdrEq h_out h) (oom : BitVec 64) :
    RaHdrEq h_out (h.set_oom oom) := by
  unfold RaHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem raHdrEq_denseFrame {h_out h : FullHdr} (heq : RaHdrEq h_out h) :
    DenseHdrFrame h_out h := by
  rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem raHdrEq_bounds {h_out h : FullHdr} (heq : RaHdrEq h_out h)
    (hb : SubstHdrBounds h_out) : SubstHdrBounds h :=
  substHdrBounds_of_denseFrame (raHdrEq_denseFrame heq) (by rw [heq]; exact { hb.dense with }) hb

/-- `3`-array + `raScanRest` spatial predicate with `h0`-anchored pointers so every arena/repr/
`lit_mark` access matches syntactically without pointer chasing. -/
public abbrev RaScanMem0 (F : SubstExtraFrame) (hp : BitVec 64) (h0 h_out h1 : FullHdr)
    (vs1 : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ array (t := i32) h0.arena vs1.arena ⋆
  array (t := i32) h0.repr vs1.repr ⋆ array (t := i8) h0.lit_mark vs1.lit_mark ⋆
  ArrSet h_out raScanRest vs1 ⋆ F hp h_out ⋆ R

public theorem ra_open_mem0 {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h0 h_out h1 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    (heq : RaHdrEq h_out h1) {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h1 substClausesArrs vs ⋆ F hp h1 ⋆ R) m) :
    RaScanMem0 F hp h0 h_out h1 vs R m := by
  have hfr := raHdrEq_denseFrame heq
  rw [← hF hp h_out h1 hfr] at hm
  have hm1 := substMem_carve_sub substClausesArrs_nodup (sub := raScanArrs) (by decide) (by decide)
    hp h1 vs (F hp h_out ⋆ R) (by simpa only [sep_assoc] using hm)
  have h1a : h1.arena = h0.arena :=
    (congrArg FullHdrCfg.arena hfr.cfg).trans (congrArg FullHdrCfg.arena hfr0.cfg)
  have h1r : h1.repr = h0.repr :=
    (congrArg FullHdrCfg.repr hfr.cfg).trans (congrArg FullHdrCfg.repr hfr0.cfg)
  have h1l : h1.lit_mark = h0.lit_mark :=
    (congrArg FullHdrCfg.lit_mark hfr.cfg).trans (congrArg FullHdrCfg.lit_mark hfr0.cfg)
  have hr : ArrSet h1 (substClausesArrs.filter (· ∉ raScanArrs)) vs = ArrSet h_out raScanRest vs :=
    ArrSet.congr_hdr hfr.cfg.symm
  rw [hr] at hm1
  simp only [SubstMem, raScanArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
    h1a, h1r, h1l] at hm1
  unfold RaScanMem0; framecalc using hm1

public theorem ra_close_mem0 {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h0 h_out h1 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    (heq : RaHdrEq h_out h1) {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    (SubstMem hp h1 substClausesArrs vs ⋆ F hp h1 ⋆ R) m := by
  have hfr := raHdrEq_denseFrame heq
  rw [← hF hp h_out h1 hfr]
  have h1a : h1.arena = h0.arena :=
    (congrArg FullHdrCfg.arena hfr.cfg).trans (congrArg FullHdrCfg.arena hfr0.cfg)
  have h1r : h1.repr = h0.repr :=
    (congrArg FullHdrCfg.repr hfr.cfg).trans (congrArg FullHdrCfg.repr hfr0.cfg)
  have h1l : h1.lit_mark = h0.lit_mark :=
    (congrArg FullHdrCfg.lit_mark hfr.cfg).trans (congrArg FullHdrCfg.lit_mark hfr0.cfg)
  have hr : ArrSet h_out raScanRest vs = ArrSet h1 (substClausesArrs.filter (· ∉ raScanArrs)) vs :=
    ArrSet.congr_hdr hfr.cfg
  have hm1 : (SubstMem hp h1 raScanArrs vs ⋆ ArrSet h_out raScanRest vs ⋆ (F hp h_out ⋆ R)) m := by
    simp only [SubstMem, raScanArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
      h1a, h1r, h1l]
    unfold RaScanMem0 at hm; framecalc using hm
  rw [hr] at hm1
  have hm2 := substMem_merge_sub substClausesArrs_nodup (sub := raScanArrs) (by decide) (by decide)
    hp rfl (vs := vs) (vs' := vs) hm1
  have hvs : mergeArrVals raScanArrs vs vs = vs := by cases vs; rfl
  rw [hvs] at hm2; framecalc using hm2

public theorem ra_scanRest_eq {h_out : FullHdr} {vs : ArrVals}
    {ar rp : List (BitVec 32)} {lm : List (BitVec 8)} :
    ArrSet h_out raScanRest { vs with arena := ar, repr := rp, lit_mark := lm } =
    ArrSet h_out raScanRest vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [raScanRest, List.mem_filter, decide_eq_true_eq] at ha
    cases a <;> first | rfl | exact absurd (by decide) ha.2

public theorem ra_set_oom_inv {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hb : SubstHdrBounds h) (hlen : ArrLensOk h substClausesArrs vs)
    (hinv : SubstRewriteInvW F0 F_cur h vs) (oom : BitVec 64) :
    let h' := h.set_oom oom
    DenseHdrFrame h h' ∧ SubstHdrBounds h' ∧ ArrLensOk h' substClausesArrs vs ∧
    SubstRewriteInvW F0 F_cur h' vs := by
  have hfr : DenseHdrFrame h (h.set_oom oom) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb' : SubstHdrBounds (h.set_oom oom) :=
    substHdrBounds_of_denseFrame hfr { hb.dense with } hb
  have hlen' : ArrLensOk (h.set_oom oom) substClausesArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := h) (h' := h.set_oom oom) rfl]; exact hlen a ha
  have hinv' : SubstRewriteInvW F0 F_cur (h.set_oom oom) vs :=
    { core :=
        { witness := coreWitnessInv_congr_hdr (h₁ := h) (h₂ := h.set_oom oom)
            rfl rfl rfl rfl rfl rfl rfl hinv.core.witness
          cur_level_zero := hinv.core.cur_level_zero
          arena_nodup := hinv.core.arena_nodup
          dense_zero := hinv.core.dense_zero }
      lit_mark_zero := hinv.lit_mark_zero }
  exact ⟨hfr, hb', hlen', hinv'⟩

public theorem ra_set_oom_mem {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (oom : BitVec 64)
    (hm : (Eq ((h.set_oom oom).At hp) ⋆ ArrSet h substClausesArrs vs ⋆ F hp h ⋆ R) m) :
    (SubstMem hp (h.set_oom oom) substClausesArrs vs ⋆ F hp (h.set_oom oom) ⋆ R) m := by
  have hfr : DenseHdrFrame h (h.set_oom oom) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ha : ArrSet h substClausesArrs vs = ArrSet (h.set_oom oom) substClausesArrs vs :=
    ArrSet.congr_hdr rfl
  rw [ha, hF hp h (h.set_oom oom) hfr] at hm
  unfold SubstMem; framecalc using hm

/-! ## 2. Pure BitVec & List Utilities -/

public theorem ra_u64_shl1_toNat (x : BitVec 64) (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by grind

public theorem ra_bit23_or_garb (w : BitVec 32) :
    ((w ||| 0x00080000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or]
  have h : ((0x00080000#32 : BitVec 32)[i] && (0x00800000#32 : BitVec 32)[i]) = false := by
    revert i hi; decide
  cases h1 : (0x00080000#32 : BitVec 32)[i] <;>
    cases h2 : (0x00800000#32 : BitVec 32)[i] <;> simp_all

public theorem ra_bit19_or_garb_ne0 (w : BitVec 32) :
    ((w ||| 0x00080000#32) &&& 0x00080000#32) ≠ 0#32 := by
  intro h
  have h19 := congrArg (fun x : BitVec 32 => x[19]'(by decide)) h
  simp [BitVec.getElem_and, BitVec.getElem_or] at h19

public theorem ra_bit23_or_shrk (w : BitVec 32) :
    ((w ||| 0x00800000#32) &&& 0x00800000#32) ≠ 0#32 := by
  intro h
  have h23 := congrArg (fun x : BitVec 32 => x[23]'(by decide)) h
  simp [BitVec.getElem_and, BitVec.getElem_or] at h23

public theorem ra_litVar_eq_iff (a b : Nat) : a / 2 = b / 2 ↔ a = b ∨ a = b ^^^ 1 := by
  constructor
  · intro h
    by_cases h0 : a % 2 = b % 2
    · left; omega
    · right; apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind
  · rintro (rfl | rfl)
    · rfl
    · apply Nat.eq_of_testBit_eq; intro i; have := Nat.testBit_succ (b ^^^ 1) i; grind

public theorem ra_litNeg_lt_two_mul {l n : Nat} (h : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have heq : (l ^^^ 1) / 2 = l / 2 := (ra_litVar_eq_iff (l ^^^ 1) l).mpr (Or.inr rfl)
  omega

public theorem ra_bv32_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor]; rfl

public theorem ra_bv8_setWidth32_eq_zero {x : BitVec 8} (h : BitVec.setWidth 32 x = 0#32) :
    x = 0#8 := by grind

public theorem ra_bv32_add1_toNat {k : BitVec 32} (hk : k.toNat + 1 < 2 ^ 32) :
    (k + 1#32).toNat = k.toNat + 1 := by grind

public theorem ra_off3_toNat {p : BitVec 64} {k : BitVec 32} (h : p.toNat + 3 + k.toNat < 2 ^ 64) :
    (p + 3#64 + BitVec.setWidth 64 k).toNat = p.toNat + 3 + k.toNat := by grind

private theorem ra_list_drop_take_map_toNat_eq_range {ar : List (BitVec 32)} {off n : Nat}
    (hbd : off + n ≤ ar.length) :
    ((ar.drop off).take n).map BitVec.toNat =
      (List.range n).map fun j => (ar[off + j]?.getD 0#32).toNat := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
  have hi : i < n := by simp at hi2; exact hi2
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem ra_nodup_range_map_of_pairwise {f : Nat → Nat} {n : Nat}
    (hpw : ∀ i j, i < j → j < n → f i ≠ f j) :
    ((List.range n).map f).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map, List.length_range] at hi hj
  simp only [List.getElem_map, List.getElem_range]
  exact hpw i j hij hj

/-! ## 3. Generic Level-0 Arena Block Replacement, Garbage & In-Place Shrink -/

public theorem ra_arenaBlockReplace_l0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h_out h' : FullHdr} {vs_out vs' : ArrVals} {cref : Nat}
    (hb : SubstHdrBounds h_out) (hlen : ArrLensOk h_out substClausesArrs vs_out)
    (hinv : SubstRewriteInvW F0 F_cur h_out vs_out)
    (heq : RaHdrEq h_out h')
    (hrest : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs' a = vs_out a)
    (hrp_eq : vs'.repr = vs_out.repr)
    (href : cref ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (har'_len : vs'.arena.length = h_out.arena_cap.toNat)
    (hlm'_len : vs'.lit_mark.length = 2 * h_out.max_vars.toNat)
    (hlm'_zero : LitMarkZero h_out vs'.lit_mark)
    (hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize vs_out.arena cref ≤ i →
      vs'.arena[i]? = vs_out.arena[i]?)
    (hnxt_cref : arenaNextOff vs'.arena h_out.arena_len.toNat cref =
      arenaNextOff vs_out.arena h_out.arena_len.toNat cref)
    (hsz_cref : 3 ≤ (vs'.arena[cref + 2]?.getD 0#32).toNat ∧
      (vs'.arena[cref + 2]?.getD 0#32).toNat ≤ arenaClauseSize vs_out.arena cref)
    (hshrk_cref : (vs'.arena[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 →
      ∃ t, cref + 3 + (vs'.arena[cref + 2]?.getD 0#32).toNat ≤ t ∧ t < h_out.arena_len.toNat ∧
        vs'.arena[t]? = some 0xFFFFFFFF#32)
    (hsrch_cref : ((vs'.arena[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      2 ≤ (vs'.arena[cref + 1]?.getD 0#32).toNat ∧
      (vs'.arena[cref + 1]?.getD 0#32).toNat < (vs'.arena[cref + 2]?.getD 0#32).toNat)
    (hlive_cref : (vs'.arena[cref]?.getD 0#32 &&& 0x00080000#32) = 0#32 →
      (∀ j < (vs'.arena[cref + 2]?.getD 0#32).toNat,
        (vs'.arena[cref + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat) ∧
      (∀ i j, i < j → j < (vs'.arena[cref + 2]?.getD 0#32).toNat →
        (vs'.arena[cref + 3 + i]?.getD 0#32).toNat / 2 ≠
        (vs'.arena[cref + 3 + j]?.getD 0#32).toNat / 2) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((List.range (vs'.arena[cref + 2]?.getD 0#32).toNat).map fun j =>
          (vs'.arena[cref + 3 + j]?.getD 0#32).toNat))) :
    DenseHdrFrame h_out h' ∧ SubstHdrBounds h' ∧ ArrLensOk h' substClausesArrs vs' ∧
    SubstRewriteInvW F0 F_cur h' vs' ∧
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs_out.arena h_out.arena_len.toNat ∧
    h'.arena_len = h_out.arena_len := by
  have hfr := raHdrEq_denseFrame heq
  have hb' := raHdrEq_bounds heq hb
  have hw := hinv.core.witness
  have ha := hw.arena
  have hcref_wf := ha.refs_wf cref href
  have hale := hb.dense.arena_len_le
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := hlen .arena (by decide)
  have hmv' : h'.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hac' : h'.arena_cap = h_out.arena_cap := congrArg FullHdrCfg.arena_cap hfr.cfg
  have hlen' : ArrLensOk h' substClausesArrs vs' := fun a ha' => by
    rw [expectedArrLen_congr_hdr hfr.cfg]
    by_cases har : a = .arena
    · subst har; exact har'_len
    · by_cases hlm : a = .lit_mark
      · subst hlm; exact hlm'_len
      · by_cases hrp : a = .repr
        · subst hrp; change vs'.repr.length = 2 * h_out.max_vars.toNat
          rw [hrp_eq]; exact hlen .repr (by decide)
        · have hnot : a ∉ raScanArrs := by
            intro hm; simp only [raScanArrs, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;> contradiction
          rw [hrest a ha' hnot]; exact hlen a ha'
  have hblk_eq : ∀ r ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat, r ≠ cref →
      ∀ i, r ≤ i → i < arenaNextOff vs_out.arena h_out.arena_len.toNat r →
        vs'.arena[i]? = vs_out.arena[i]? := fun r hr hne i hi1 hi2 => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := arenaScanRefs_disjoint hr href hlt; exact hout i (Or.inl (by omega))
    · have := arenaScanRefs_disjoint href hr hgt
      have := hcref_wf.2.2.1; exact hout i (Or.inr (by omega))
  have hnxt : ∀ r ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat,
      arenaNextOff vs'.arena h_out.arena_len.toNat r =
        arenaNextOff vs_out.arena h_out.arena_len.toNat r := fun r hr => by
    by_cases hrc : r = cref
    · subst r; exact hnxt_cref
    · have hrwf := ha.refs_wf r hr; have hbe := hblk_eq r hr hrc
      exact arenaNextOff_congr_block (hbe r (Nat.le_refl r) (by omega))
        (hbe (r + 2) (by omega) (by omega)) fun i hi1 hi2 => hbe i (by omega) hi2
  have hrefs : arenaClauseRefs vs'.arena h_out.arena_len.toNat =
      arenaClauseRefs vs_out.arena h_out.arena_len.toNat :=
    arenaClauseRefs_congr hnxt
  have hother : ∀ r ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat, r ≠ cref →
      arenaClauseSize vs'.arena r = arenaClauseSize vs_out.arena r ∧
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs_out.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs_out.arena r := fun r hr hne => by
    have hrwf := ha.refs_wf r hr; have hbe := hblk_eq r hr hne
    have hszr : arenaClauseSize vs'.arena r = arenaClauseSize vs_out.arena r := by
      unfold arenaClauseSize; rw [hbe (r + 2) (by omega) (by omega)]
    refine ⟨hszr,
      by unfold arenaClauseGarb arenaHdr; rw [hbe r (Nat.le_refl r) (by omega)],
      arenaClauseLits_eq_of_hold (by omega) (by rw [har'_len]; omega) hszr
        fun j hj => hbe (r + 3 + j) (by omega) (by omega)⟩
  have hclits : arenaClauseLits vs'.arena cref =
      (List.range (vs'.arena[cref + 2]?.getD 0#32).toNat).map fun j =>
        (vs'.arena[cref + 3 + j]?.getD 0#32).toNat := by
    unfold arenaClauseLits arenaClauseSize
    exact ra_list_drop_take_map_toNat_eq_range (by rw [har'_len]; omega)
  have hc_ng_z : arenaClauseGarb vs'.arena cref = false →
      (vs'.arena[cref]?.getD 0#32 &&& 0x00080000#32) = 0#32 := fun hng => by
    unfold arenaClauseGarb arenaHdr at hng; simpa [bne_iff_ne] using hng
  have ha1 : ArenaClausesInv F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs'.arena := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; rw [hnxt r hr]
      by_cases hrc : r = cref
      · subst r; unfold arenaClauseSize
        exact ⟨hcref_wf.1, hsz_cref.1, by omega, hcref_wf.2.2.2.1, hcref_wf.2.2.2.2⟩
      · rw [(hother r hr hrc).1]; exact ha.refs_wf r hr
    · intro r hr hsh; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; exact hshrk_cref hsh
      · have hrwf := ha.refs_wf r hr; have hbe := hblk_eq r hr hrc
        have hsh0 : (arenaHdr vs_out.arena r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; rwa [hbe r (Nat.le_refl r) (by omega)] at hsh
        obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
        obtain ⟨t0, ht0_lo, _, _, ht0_sent⟩ :=
          arenaNextOff_hits_sentinel hrwf.1 hsh0 ht1 ht2 hsent
        rw [(hother r hr hrc).1]
        exact ⟨t0, ht0_lo, by omega, by rw [hbe t0 (by omega) (by omega)]; exact ht0_sent⟩
    · intro r hr hng1; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; intro l hl; rw [hclits, List.mem_map] at hl; rcases hl with ⟨j, hj, rfl⟩
        exact (hlive_cref (hc_ng_z hng1)).1 j (List.mem_range.mp hj)
      · rw [(hother r hr hrc).2.1] at hng1; rw [(hother r hr hrc).2.2]; exact ha.lits_lt r hr hng1
    · intro r hr hng1; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; rw [hclits]; exact (hlive_cref (hc_ng_z hng1)).2.2
      · rw [(hother r hr hrc).2.1] at hng1; rw [(hother r hr hrc).2.2]; exact ha.entails r hr hng1
  have hnd1 : ArenaVarsNodup h_out.arena_len.toNat vs'.arena := fun r hr hng1 => by
    rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst r; rw [hclits, List.map_map]
      exact ra_nodup_range_map_of_pairwise (hlive_cref (hc_ng_z hng1)).2.1
    · obtain ⟨_, hgb, hlt⟩ := hother r hr hrc
      rw [hgb] at hng1; rw [hlt]; exact hinv.core.arena_nodup r hr hng1
  have h1 : vs'.values = vs_out.values := hrest .values (by decide) (by decide)
  have h2 : vs'.level = vs_out.level := hrest .level (by decide) (by decide)
  have h3 : vs'.reason = vs_out.reason := hrest .reason (by decide) (by decide)
  have h4 : vs'.trail = vs_out.trail := hrest .trail (by decide) (by decide)
  have h5 : vs'.trail_pos = vs_out.trail_pos := hrest .trail_pos (by decide) (by decide)
  have h6 : vs'.frame_trail = vs_out.frame_trail := hrest .frame_trail (by decide) (by decide)
  have h7 : vs'.watch_vec = vs_out.watch_vec := hrest .watch_vec (by decide) (by decide)
  have h8 : vs'.watch_stk = vs_out.watch_stk := hrest .watch_stk (by decide) (by decide)
  have hrefl : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  have hw_v : CoreWitnessInv F0 F_cur h_out vs' :=
    { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
      arena := ha1
      watches := by
        have hwat := hw.watches
        unfold ModeWatchesInv at hwat ⊢
        simp only [hinv.core.dense_zero, ↓reduceIte] at hwat ⊢
        rw [h7, h8]
        exact ⟨hwat.layout, fun l hl =>
          watchSliceOk_mono hrefl (Nat.le_refl _) (fun r hr => by rw [hrefs]; exact hr)
            (fun _ _ => rfl) (hwat.slices l hl)⟩
      cur_level_le := hw.cur_level_le, trail_lits_lt := h4.symm ▸ hw.trail_lits_lt
      trail_vars_nodup := h4.symm ▸ hw.trail_vars_nodup
      vals_domain := h1.symm ▸ hw.vals_domain
      vals_true_iff := h1.symm ▸ h4.symm ▸ hw.vals_true_iff
      vals_false_iff := h1.symm ▸ h4.symm ▸ hw.vals_false_iff
      lvl_le := h2.symm ▸ h4.symm ▸ hw.lvl_le
      dec_earliest := h2.symm ▸ h3.symm ▸ h4.symm ▸ hw.dec_earliest
      levels_inhabited := h2.symm ▸ h4.symm ▸ hw.levels_inhabited
      level0_sound := h2.symm ▸ h4.symm ▸ hw.level0_sound
      trail_pos_inv := h5.symm ▸ h4.symm ▸ hw.trail_pos_inv
      level0_rsn_none := h2.symm ▸ h3.symm ▸ h4.symm ▸ hw.level0_rsn_none
      frame_trail_lt := h6.symm ▸ hw.frame_trail_lt
      frame_trail_mono := h6.symm ▸ hw.frame_trail_mono
      frame_trail_before_lt := h6.symm ▸ h2.symm ▸ h4.symm ▸ hw.frame_trail_before_lt
      reason_inv := fun idx hidx hne => absurd
        (hw.level0_rsn_none idx hidx (by
          have := hw.lvl_le idx hidx
          rw [hinv.core.cur_level_zero, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
          omega))
        (by rw [← h3, ← h4]; exact hne)
      reason_lit_mem := fun idx hidx hne => absurd
        (hw.level0_rsn_none idx hidx (by
          have := hw.lvl_le idx hidx
          rw [hinv.core.cur_level_zero, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
          omega))
        (by rw [← h3, ← h4]; exact hne)
      srch_ok := fun r hr hng1 => by
        rw [hrefs] at hr
        by_cases hrc : r = cref
        · subst r; exact hsrch_cref hng1
        · have hrwf := ha.refs_wf r hr; have hbe := hblk_eq r hr hrc
          rw [hbe r (Nat.le_refl r) (by omega)] at hng1
          rw [hbe (r + 1) (by omega) (by omega), hbe (r + 2) (by omega) (by omega)]
          exact hw.srch_ok r hr hng1 }
  have hinc' : h'.inconsistent = h_out.inconsistent := by rw [show RaHdrEq h_out h' from heq]; rfl
  have hal' : h'.arena_len = h_out.arena_len := by rw [show RaHdrEq h_out h' from heq]; rfl
  have hwl' : h'.wlen = h_out.wlen := by rw [show RaHdrEq h_out h' from heq]; rfl
  have hdm' : h'.dense_mode = h_out.dense_mode := by rw [show RaHdrEq h_out h' from heq]; rfl
  have hcl' : h'.cur_level = h_out.cur_level := by rw [show RaHdrEq h_out h' from heq]; rfl
  have hte' : h'.trail_end = h_out.trail_end := by rw [show RaHdrEq h_out h' from heq]; rfl
  refine ⟨hfr, hb', hlen', ?_, by rw [hal']; exact hrefs, hal'⟩
  exact
    { core :=
        { witness := coreWitnessInv_congr_hdr hfr.cur_vars hinc' hal' hwl' hdm' hcl' hte' hw_v
          cur_level_zero := hcl'.trans hinv.core.cur_level_zero
          arena_nodup := by rw [hal']; exact hnd1
          dense_zero := hdm'.trans hinv.core.dense_zero }
      lit_mark_zero := fun x hx => hlm'_zero x (by rw [hmv'] at hx; exact hx) }

public theorem ra_overwriteGarb_l0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h_out h' : FullHdr} {vs_out vs' : ArrVals} {cref : Nat}
    (hb : SubstHdrBounds h_out) (hlen : ArrLensOk h_out substClausesArrs vs_out)
    (hinv : SubstRewriteInvW F0 F_cur h_out vs_out) (heq : RaHdrEq h_out h')
    (hrest : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs' a = vs_out a)
    (hrp_eq : vs'.repr = vs_out.repr)
    (href : cref ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (har'_len : vs'.arena.length = h_out.arena_cap.toNat)
    (hlm'_len : vs'.lit_mark.length = 2 * h_out.max_vars.toNat)
    (hlm'_zero : LitMarkZero h_out vs'.lit_mark)
    (hhdr' : vs'.arena[cref]? = some (arenaHdr vs_out.arena cref ||| 0x00080000#32))
    (hsz' : vs'.arena[cref + 2]? = vs_out.arena[cref + 2]?)
    (hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize vs_out.arena cref ≤ i →
      vs'.arena[i]? = vs_out.arena[i]?) :
    DenseHdrFrame h_out h' ∧ SubstHdrBounds h' ∧ ArrLensOk h' substClausesArrs vs' ∧
    SubstRewriteInvW F0 F_cur h' vs' ∧
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs_out.arena h_out.arena_len.toNat ∧
    h'.arena_len = h_out.arena_len := by
  have ha := hinv.core.witness.arena; have hwf := ha.refs_wf cref href
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := hlen .arena (by decide)
  have hget_c : vs_out.arena[cref]? = some (arenaHdr vs_out.arena cref) := by
    have : cref < vs_out.arena.length := by have := hb.dense.arena_len_le; omega
    unfold arenaHdr; rw [List.getElem?_eq_getElem this, Option.getD_some]
  refine ra_arenaBlockReplace_l0 hb hlen hinv heq hrest hrp_eq href har'_len hlm'_len hlm'_zero
    hout ?_ (by rw [hsz']; exact ⟨hwf.2.1, Nat.le_refl _⟩) ?_ ?_ ?_
  · have h1 : ¬ (cref + 3 > h_out.arena_len.toNat) := by omega
    have h2 : ¬ (cref + 3 + (vs_out.arena[cref + 2]?.getD 0#32).toNat > h_out.arena_len.toNat) := by
      unfold arenaClauseSize at hwf; omega
    unfold arenaNextOff
    simp only [h1, ↓reduceIte, hsz', h2, hhdr', Option.getD_some, ra_bit23_or_garb]
    rw [hget_c, Option.getD_some]; split
    · exact arenaSkipShrk_congr fun i hi _ => hout i (Or.inr hi)
    · rfl
  · intro hsh; rw [hhdr', Option.getD_some, ra_bit23_or_garb] at hsh
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term cref href hsh
    refine ⟨t, by rw [hsz']; exact ht1, ht2, ?_⟩
    rw [hout t (Or.inr (by change cref + 3 + arenaClauseSize vs_out.arena cref ≤ t; exact ht1))]
    exact hsent
  · intro hng; rw [hhdr', Option.getD_some] at hng
    simp [ra_bit19_or_garb_ne0] at hng
  · intro hng; rw [hhdr', Option.getD_some] at hng; exact absurd hng (ra_bit19_or_garb_ne0 _)

public theorem ra_inPlaceShrink_l0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs' : ArrVals} {cref nsz : Nat}
    (hb : SubstHdrBounds h_out) (hlen : ArrLensOk h_out substClausesArrs vs_out)
    (hinv : SubstRewriteInvW F0 F_cur h_out vs_out)
    (hrest : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs' a = vs_out a)
    (hrp_eq : vs'.repr = vs_out.repr)
    (hcref : cref ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena cref = false)
    (hnsz3 : 3 ≤ nsz) (hnsz_le : nsz ≤ arenaClauseSize vs_out.arena cref)
    (har'_len : vs'.arena.length = h_out.arena_cap.toNat)
    (hlm'_len : vs'.lit_mark.length = 2 * h_out.max_vars.toNat)
    (hlm'_zero : LitMarkZero h_out vs'.lit_mark)
    (hhdr' : vs'.arena[cref]? = some
      (if nsz < arenaClauseSize vs_out.arena cref ∧
          (arenaHdr vs_out.arena cref &&& 0x00800000#32) = 0#32 then
        arenaHdr vs_out.arena cref ||| 0x00800000#32 else arenaHdr vs_out.arena cref))
    (hsrch' : 2 ≤ (vs'.arena[cref + 1]?.getD 0#32).toNat ∧
      (vs'.arena[cref + 1]?.getD 0#32).toNat < nsz)
    (hsz' : vs'.arena[cref + 2]? = some (BitVec.ofNat 32 nsz))
    (hpad_old : ∀ j, nsz ≤ j → j < arenaClauseSize vs_out.arena cref - 1 →
      vs'.arena[cref + 3 + j]? = vs_out.arena[cref + 3 + j]?)
    (hlast_sent : nsz < arenaClauseSize vs_out.arena cref →
      (arenaHdr vs_out.arena cref &&& 0x00800000#32) = 0#32 →
      vs'.arena[cref + 3 + arenaClauseSize vs_out.arena cref - 1]? = some 0xFFFFFFFF#32)
    (hlast_keep : nsz < arenaClauseSize vs_out.arena cref →
      (arenaHdr vs_out.arena cref &&& 0x00800000#32) ≠ 0#32 →
      vs'.arena[cref + 3 + arenaClauseSize vs_out.arena cref - 1]? =
        vs_out.arena[cref + 3 + arenaClauseSize vs_out.arena cref - 1]?)
    (hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize vs_out.arena cref ≤ i →
      vs'.arena[i]? = vs_out.arena[i]?)
    (hlits_lt' : ∀ j < nsz,
      (vs'.arena[cref + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (hpw' : ∀ i j, i < j → j < nsz →
      (vs'.arena[cref + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs'.arena[cref + 3 + j]?.getD 0#32).toNat / 2)
    (hent' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz).map fun j => (vs'.arena[cref + 3 + j]?.getD 0#32).toNat))) :
    ArrLensOk h_out substClausesArrs vs' ∧ SubstRewriteInvW F0 F_cur h_out vs' ∧
    arenaClauseRefs vs'.arena h_out.arena_len.toNat =
      arenaClauseRefs vs_out.arena h_out.arena_len.toNat := by
  have ha := hinv.core.witness.arena; have hwf := ha.refs_wf cref hcref
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := hlen .arena (by decide)
  let old_sz := arenaClauseSize vs_out.arena cref
  have hnsz_lt32 : nsz < 2 ^ 32 := by
    have := (vs_out.arena[cref + 2]?.getD 0#32).isLt
    change nsz ≤ (vs_out.arena[cref + 2]?.getD 0#32).toNat at hnsz_le; omega
  have hsz_n : (vs'.arena[cref + 2]?.getD 0#32).toNat = nsz := by
    rw [hsz', Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnsz_lt32]
  have hold_ne : ∀ j, j < old_sz →
      vs_out.arena[cref + 3 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun j hj => by
    have hbd : cref + 3 + old_sz ≤ vs_out.arena.length := by
      have := hb.dense.arena_len_le; omega
    have hlt_j : cref + 3 + j < vs_out.arena.length := by omega
    rw [List.getElem?_eq_getElem hlt_j, Option.getD_some]
    have hlt_v := ha.lits_lt cref hcref hng _ ((arenaClauseLits_mem_iff hbd).mpr
      ⟨j, hj, by rw [List.getElem?_eq_getElem hlt_j, Option.getD_some]⟩)
    have hmx := hb.dense.max_vars_lt; have hcv := hb.dense.cur_vars_le; unfold dimacsBound at hmx
    intro heq; rw [heq] at hlt_v; simp at hlt_v; omega
  have ⟨_, _, hlen', hinv', hrefs', _⟩ :=
    ra_arenaBlockReplace_l0 hb hlen hinv (raHdrEq_refl h_out) hrest hrp_eq hcref har'_len hlm'_len
      hlm'_zero hout ?_ (by rw [hsz_n]; exact ⟨hnsz3, hnsz_le⟩) ?_
      (fun _ => ⟨hsrch'.1, hsz_n.symm ▸ hsrch'.2⟩) ?_
  · exact ⟨hlen', hinv', hrefs'⟩
  · have h1 : ¬ (cref + 3 > h_out.arena_len.toNat) := by omega
    have h2 : ¬ (cref + 3 + old_sz > h_out.arena_len.toNat) := by omega
    have h2' : ¬ (cref + 3 + nsz > h_out.arena_len.toNat) := by omega
    have hold_sz_eq : (vs_out.arena[cref + 2]?.getD 0#32).toNat = old_sz := rfl
    change vs'.arena[cref]? = some
      (if nsz < old_sz ∧ (vs_out.arena[cref]?.getD 0#32 &&& 0x00800000#32) = 0#32 then
        vs_out.arena[cref]?.getD 0#32 ||| 0x00800000#32
      else vs_out.arena[cref]?.getD 0#32) at hhdr'
    by_cases hcond : nsz < old_sz ∧ (vs_out.arena[cref]?.getD 0#32 &&& 0x00800000#32) = 0#32
    · simp only [hcond, and_self, ↓reduceIte] at hhdr'
      have hsh0 : (vs_out.arena[cref]?.getD 0#32 &&& 0x00800000#32) = 0#32 := hcond.2
      have hsh1 : ((vs_out.arena[cref]?.getD 0#32 ||| 0x00800000#32) &&& 0x00800000#32) ≠ 0#32 :=
        ra_bit23_or_shrk _
      unfold arenaNextOff
      simp only [h1, h2, h2', hsz_n, hold_sz_eq, hhdr', Option.getD_some, hsh0,
        eq_true hsh1, ne_eq, not_true_eq_false, ↓reduceIte]
      have hts := arenaSkipShrk_of_first_sentinel (ar := vs'.arena)
        (alen := h_out.arena_len.toNat) (t := cref + 3 + old_sz - 1)
        (fuel := h_out.arena_len.toNat - (cref + 3 + nsz)) (p := cref + 3 + nsz) (by omega)
        (by omega) (hlast_sent hcond.1 hcond.2)
        (fun i hi1 hi2 => by
          have hj : i = cref + 3 + (i - (cref + 3)) := by omega
          rw [hj, hpad_old (i - (cref + 3)) (by omega) (by omega)]
          exact hold_ne (i - (cref + 3)) (by omega)) (by omega)
      have h3old : 3 ≤ old_sz := hwf.2.1; rw [hts]; omega
    · simp only [hcond, ↓reduceIte] at hhdr'
      by_cases hsh0 : (vs_out.arena[cref]?.getD 0#32 &&& 0x00800000#32) = 0#32
      · have hnsz_eq : nsz = old_sz := by
          have : ¬ nsz < old_sz := fun hlt => hcond ⟨hlt, hsh0⟩; omega
        unfold arenaNextOff
        simp only [h1, h2, hsz_n, hold_sz_eq, hhdr', Option.getD_some, hsh0, ↓reduceIte, hnsz_eq]
        rfl
      · obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term cref hcref hsh0
        obtain ⟨t0, ht0_lo, _, ht0_nxt, ht0_sent, ht0_first⟩ :=
          arenaSkipShrk_first_sentinel (ar := vs_out.arena) (alen := h_out.arena_len.toNat)
            (t := t) (fuel := h_out.arena_len.toNat - (cref + 3 + old_sz))
            (p := cref + 3 + old_sz) ht1 ht2 hsent (by omega)
        unfold arenaNextOff
        simp only [h1, h2, h2', hsz_n, hold_sz_eq, hhdr', Option.getD_some, hsh0, ne_eq,
          not_false_eq_true, ↓reduceIte]
        rw [ht0_nxt]
        refine arenaSkipShrk_of_first_sentinel (ar := vs'.arena) (alen := h_out.arena_len.toNat)
          (t := t0) (fuel := h_out.arena_len.toNat - (cref + 3 + nsz)) (p := cref + 3 + nsz)
          (by omega) (by omega) (by rw [hout t0 (Or.inr ht0_lo)]; exact ht0_sent)
          (fun i hi1 hi2 => ?_) (by omega)
        by_cases hmid : i < cref + 3 + old_sz
        · by_cases hlast : i = cref + 3 + old_sz - 1
          · subst i; by_cases hlt_n : nsz < old_sz
            · rw [hlast_keep hlt_n hsh0,
                show cref + 3 + old_sz - 1 = cref + 3 + (old_sz - 1) by omega]
              exact hold_ne (old_sz - 1) (by omega)
            · omega
          · have hj : i = cref + 3 + (i - (cref + 3)) := by omega
            rw [hj, hpad_old (i - (cref + 3)) (by omega) (by omega)]
            exact hold_ne (i - (cref + 3)) (by omega)
        · rw [hout i (Or.inr (by omega))]; exact ht0_first i (by omega) hi2
  · intro hsh; rw [hsz_n]; rw [hhdr', Option.getD_some] at hsh
    split at hsh
    · rename_i hcond
      exact ⟨cref + 3 + old_sz - 1, by omega, by omega, hlast_sent hcond.1 hcond.2⟩
    · obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term cref hcref hsh
      exact ⟨t, by omega, ht2, by rw [hout t (Or.inr ht1)]; exact hsent⟩
  · intro _; rw [hsz_n]; exact ⟨hlits_lt', hpw', hent'⟩

/-! ## 4. Pure Loop Invariant Structures & Transition Lemmas -/

/-- Outer clause-scan loop invariant (`p < h->arena_len`). -/
public structure RaOuterPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h_out : FullHdr) (vs0 vs_out : ArrVals) (p : Nat) : Prop where
  fr : DenseHdrFrame h0 h_out
  hb : SubstHdrBounds h_out
  len : ArrLensOk h_out substClausesArrs vs_out
  inv : SubstRewriteInvW F0 F_cur h_out vs_out
  wat : DenseWatchLargeOk (h_out.set_oom 1#64) vs_out
  fuel_eq : h_out.fuel = h0.fuel
  alen_eq : h_out.arena_len = h0.arena_len
  repr_eq : vs_out.repr = vs0.repr
  refs_eq : arenaClauseRefs vs_out.arena h_out.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat
  p_pos : p = h_out.arena_len.toNat ∨ p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat

/-- Shared core invariant for Loop 2 (dedup/tautology pass over clause literals). -/
public structure RaLoop2Core (h_out : FullHdr) (vs_out vs2 : ArrVals)
    (p sz nsz : Nat) : Prop where
  len : ArrLensOk h_out substClausesArrs vs2
  repr_eq : vs2.repr = vs_out.repr
  rest_eq : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs2 a = vs_out a
  nsz_le : nsz ≤ sz
  pad : ∀ j, nsz ≤ j → j < sz → vs2.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?
  out : ∀ i, i < p + 3 ∨ p + 3 + sz ≤ i → vs2.arena[i]? = vs_out.arena[i]?
  lits_lt : ∀ j < sz, (vs2.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat
  pw : ∀ i j, i < j → j < nsz →
    (vs2.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
    (vs2.arena[p + 3 + j]?.getD 0#32).toNat / 2
  lm : ∀ x < 2 * h_out.max_vars.toNat, vs2.lit_mark[x]?.getD 0#8 ≠ 0#8 ↔
    ∃ m < nsz, (vs2.arena[p + 3 + m]?.getD 0#32).toNat = x

/-- Loop 2 running invariant at index `k`, output size `nsz`. -/
public structure RaLoop2Inv (F_cur : List (List Nat)) (h_out : FullHdr) (vs_out vs2 : ArrVals)
    (p sz k nsz : Nat) : Prop where
  core : RaLoop2Core h_out vs_out vs2 p sz nsz
  k_le : k ≤ sz
  nsz_k : nsz ≤ k
  nsz_pos : 0 < k → 1 ≤ nsz
  ent : ∀ j < k, ∃ m < nsz,
    LitEquiv (cnfOfClauses F_cur)
      (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
      (vs2.arena[p + 3 + m]?.getD 0#32).toNat

/-- Loop 2 break/exit postcondition (`taut` flag + output size `nsz`). -/
public structure RaLoop2Brk (F_cur : List (List Nat)) (h_out : FullHdr) (vs_out vs2 : ArrVals)
    (p sz : Nat) (taut : Bool) (nsz : Nat) : Prop where
  core : RaLoop2Core h_out vs_out vs2 p sz nsz
  nsz_pos : taut = false → 1 ≤ nsz
  ent : taut = false → ∀ j < sz, ∃ m < nsz,
    LitEquiv (cnfOfClauses F_cur)
      (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
      (vs2.arena[p + 3 + m]?.getD 0#32).toNat

/-- Loop 3 (`lit_mark` clear pass over `[0, nsz)`) invariant. -/
public structure RaClear3Pure (h_out : FullHdr) (vs_out vs2 vs3 : ArrVals)
    (p nsz k3 : Nat) : Prop where
  len : ArrLensOk h_out substClausesArrs vs3
  repr_eq : vs3.repr = vs_out.repr
  ar_eq : vs3.arena = vs2.arena
  rest_eq : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs3 a = vs_out a
  k3_le : k3 ≤ nsz
  lm : ∀ x < 2 * h_out.max_vars.toNat, vs3.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    ∃ i, k3 ≤ i ∧ i < nsz ∧ (vs3.arena[p + 3 + i]?.getD 0#32).toNat = x

/-- Per-clause completion postcondition (feeds outer loop step `p := np`). -/
public structure RaDonePure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h_out h4 : FullHdr) (vs0 vs_out vs4 : ArrVals) : Prop where
  fr : DenseHdrFrame h0 h4
  hb : SubstHdrBounds h4
  len : ArrLensOk h4 substClausesArrs vs4
  inv : SubstRewriteInvW F0 F_cur h4 vs4
  wat : DenseWatchLargeOk (h4.set_oom 1#64) vs4
  fuel_eq : h4.fuel = h0.fuel
  alen_eq : h4.arena_len = h0.arena_len
  repr_eq : vs4.repr = vs0.repr
  refs_eq : arenaClauseRefs vs4.arena h4.arena_len.toNat =
    arenaClauseRefs vs_out.arena h_out.arena_len.toNat

public theorem ra_loop2_init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {p sz : Nat}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p) :
    RaLoop2Inv F_cur h_out vs_out vs_out p sz 0 0 := by
  have harl := ho.len .arena (by decide)
  have hale := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  refine ⟨⟨ho.len, rfl, fun _ _ _ => rfl, Nat.zero_le _, fun _ _ _ => rfl, fun _ _ => rfl, ?_,
      fun _ _ _ h => by omega, ?_⟩,
    Nat.zero_le _, Nat.zero_le _, fun h => by omega, fun _ h => by omega⟩
  · intro j hj
    have hbd : p + 3 + arenaClauseSize vs_out.arena p ≤ vs_out.arena.length := by
      change vs_out.arena.length = h_out.arena_cap.toNat at harl; omega
    have hmem : (vs_out.arena[p + 3 + j]?.getD 0#32).toNat ∈ arenaClauseLits vs_out.arena p :=
      (arenaClauseLits_mem_iff hbd).mpr ⟨j, by rw [← hsz_eq]; exact hj, rfl⟩
    exact ho.inv.core.witness.arena.lits_lt p hp_ref hng _ hmem
  · intro x hx; constructor
    · intro hnz; exact absurd (ho.inv.lit_mark_zero x hx) hnz
    · rintro ⟨_, hm, _⟩; omega

public theorem ra_loop2_lit_prep {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs2 : ArrVals} {p sz k nsz : Nat}
    (hb : SubstHdrBounds h_out)
    (hrepr : ReprEquiv F_cur h_out.cur_vars.toNat vs_out.repr)
    (hi : RaLoop2Inv F_cur h_out vs_out vs2 p sz k nsz)
    (hk_lt : k < sz) (hp_blk : p + 3 + sz ≤ h_out.arena_cap.toNat) :
    let l2 := vs2.arena[p + 3 + k]?.getD 0#32
    let rl2 := vs2.repr[l2.toNat]?.getD 0#32
    p + 3 + k < vs2.arena.length ∧ l2.toNat < 2 * h_out.cur_vars.toNat ∧
    l2.toNat < vs2.repr.length ∧ rl2.toNat < 2 * h_out.cur_vars.toNat ∧
    LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat ∧
    (rl2 ^^^ 1#32).toNat < vs2.lit_mark.length ∧ rl2.toNat < vs2.lit_mark.length := by
  have hcv_le := hb.dense.cur_vars_le
  have harl2 : vs2.arena.length = h_out.arena_cap.toNat := hi.core.len .arena (by decide)
  have hrpl2 : vs2.repr.length = 2 * h_out.max_vars.toNat := hi.core.len .repr (by decide)
  have hlml2 : vs2.lit_mark.length = 2 * h_out.max_vars.toNat := hi.core.len .lit_mark (by decide)
  let l2 := vs2.arena[p + 3 + k]?.getD 0#32
  have hl2_lt : l2.toNat < 2 * h_out.cur_vars.toNat := hi.core.lits_lt k hk_lt
  have hrl2_eq : vs2.repr[l2.toNat]?.getD 0#32 = vs_out.repr[l2.toNat]?.getD 0#32 := by
    rw [hi.core.repr_eq]
  have hrl2_lt : (vs2.repr[l2.toNat]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat := by
    rw [hrl2_eq]; exact reprEquiv_lt hrepr hl2_lt
  have hrl2_eqv : LitEquiv (cnfOfClauses F_cur) l2.toNat (vs2.repr[l2.toNat]?.getD 0#32).toNat := by
    rw [hrl2_eq]; exact reprEquiv_litEquiv hrepr hl2_lt
  have hnx := ra_litNeg_lt_two_mul hrl2_lt
  refine ⟨by omega, hl2_lt, by dsimp only [l2] at hl2_lt ⊢; omega, hrl2_lt, hrl2_eqv, ?_,
    by dsimp only [l2] at hrl2_lt ⊢; omega⟩
  rw [ra_bv32_xor1_toNat]; dsimp only [l2] at hnx ⊢; omega

public theorem ra_push_step {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs2 : ArrVals} {p sz k nsz : Nat} {l2 rl2 : BitVec 32}
    (hb : SubstHdrBounds h_out) (hk_lt : k < sz)
    (hi : RaLoop2Inv F_cur h_out vs_out vs2 p sz k nsz)
    (hp_blk : p + 3 + sz ≤ h_out.arena_cap.toNat)
    (hl2_orig : vs2.arena[p + 3 + k]? = some l2)
    (hrl2_lt : rl2.toNat < 2 * h_out.cur_vars.toNat)
    (hrl2_eqv : LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat)
    (hlm_neg0 : vs2.lit_mark[rl2.toNat ^^^ 1]?.getD 0#8 = 0#8)
    (hlm_pos0 : vs2.lit_mark[rl2.toNat]?.getD 0#8 = 0#8) :
    RaLoop2Inv F_cur h_out vs_out
      { vs2 with
        lit_mark := vs2.lit_mark.set rl2.toNat 1#8
        arena := vs2.arena.set (p + 3 + nsz) rl2 } p sz (k + 1) (nsz + 1) := by
  have hcv_le := hb.dense.cur_vars_le
  have harl2 : vs2.arena.length = h_out.arena_cap.toNat := hi.core.len .arena (by decide)
  have hlml2 : vs2.lit_mark.length = 2 * h_out.max_vars.toNat := hi.core.len .lit_mark (by decide)
  have hnsz_k := hi.nsz_k
  let lm2' := vs2.lit_mark.set rl2.toNat 1#8
  let ar2' := vs2.arena.set (p + 3 + nsz) rl2
  let vs2' : ArrVals := { vs2 with lit_mark := lm2', arena := ar2' }
  have hlen2' : ArrLensOk h_out substClausesArrs vs2' := fun a ha => by
    cases a with
    | arena =>
      change ar2'.length = h_out.arena_cap.toNat; dsimp only [ar2']; rw [List.length_set, harl2]
    | lit_mark =>
      change lm2'.length = 2 * h_out.max_vars.toNat; dsimp only [lm2']; rw [List.length_set, hlml2]
    | _ => exact hi.core.len _ ha
  refine ⟨⟨hlen2', hi.core.repr_eq, fun a ha hnot => by
      have : vs2' a = vs2 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hi.core.rest_eq a ha hnot,
      by omega, ?_, ?_, ?_, ?_, ?_⟩,
    by omega, by omega, fun _ => by omega, ?_⟩
  · intro j hj1 hj2; dsimp only [vs2', ar2']
    rw [List.getElem?_set_ne (by omega)]; exact hi.core.pad j (by omega) hj2
  · intro i hi'; dsimp only [vs2', ar2']
    rw [List.getElem?_set_ne (by omega)]; exact hi.core.out i hi'
  · intro j hj; dsimp only [vs2', ar2']
    by_cases hjn : j = nsz
    · subst hjn; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hrl2_lt
    · rw [List.getElem?_set_ne (by omega)]; exact hi.core.lits_lt j hj
  · intro i j hij hj; dsimp only [vs2', ar2']
    by_cases hj_last : j = nsz
    · subst hj_last
      rw [List.getElem?_set_self (by omega), List.getElem?_set_ne (by omega), Option.getD_some]
      intro hdv; rcases (ra_litVar_eq_iff _ rl2.toNat).mp hdv with heq | heq
      · exact (hi.core.lm rl2.toNat (by omega)).mpr ⟨i, by omega, heq⟩ hlm_pos0
      · have hnx := ra_litNeg_lt_two_mul hrl2_lt
        exact (hi.core.lm (rl2.toNat ^^^ 1) (by omega)).mpr ⟨i, by omega, heq⟩ hlm_neg0
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hi.core.pw i j hij (by omega)
  · intro x hx; dsimp only [vs2', lm2', ar2']; constructor
    · intro hnz
      by_cases hxr : x = rl2.toNat
      · subst hxr; refine ⟨nsz, by omega, ?_⟩
        rw [List.getElem?_set_self (by omega), Option.getD_some]
      · rw [List.getElem?_set_ne (Ne.symm hxr)] at hnz
        obtain ⟨m', hm', hm'_eq⟩ := (hi.core.lm x hx).mp hnz
        refine ⟨m', by omega, ?_⟩; rw [List.getElem?_set_ne (by omega)]; exact hm'_eq
    · rintro ⟨m', hm', hm'_eq⟩
      by_cases hmn : m' = nsz
      · subst hmn; rw [List.getElem?_set_self (by omega), Option.getD_some] at hm'_eq
        subst hm'_eq; rw [List.getElem?_set_self (by omega), Option.getD_some]; decide
      · rw [List.getElem?_set_ne (by omega)] at hm'_eq
        have hnz := (hi.core.lm x hx).mpr ⟨m', by omega, hm'_eq⟩
        by_cases hxr : x = rl2.toNat
        · subst hxr; rw [List.getElem?_set_self (by omega), Option.getD_some]; decide
        · rw [List.getElem?_set_ne (Ne.symm hxr)]; exact hnz
  · intro j hj; dsimp only [vs2', ar2']
    by_cases hjk : j = k
    · rcases hjk with rfl; refine ⟨nsz, by omega, ?_⟩
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      have hpad_k := hi.core.pad j hnsz_k hk_lt
      have hl2_o : (vs_out.arena[p + 3 + j]?.getD 0#32).toNat = l2.toNat := by
        rw [← hpad_k, hl2_orig, Option.getD_some]
      rwa [hl2_o]
    · obtain ⟨m', hm', heqv⟩ := hi.ent j (by omega)
      refine ⟨m', by omega, ?_⟩; rw [List.getElem?_set_ne (by omega)]; exact heqv

public theorem ra_loop2_dup_step {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs2 : ArrVals} {p sz k nsz : Nat} {l2 rl2 : BitVec 32}
    (hb : SubstHdrBounds h_out) (hi : RaLoop2Inv F_cur h_out vs_out vs2 p sz k nsz)
    (hk_lt : k < sz) (hrl2_lt : rl2.toNat < 2 * h_out.cur_vars.toNat)
    (hl2_orig : vs2.arena[p + 3 + k]? = some l2)
    (hrl2_eqv : LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat)
    (hlm_nz : vs2.lit_mark[rl2.toNat]?.getD 0#8 ≠ 0#8) :
    RaLoop2Inv F_cur h_out vs_out vs2 p sz (k + 1) nsz := by
  have hcv_le := hb.dense.cur_vars_le
  obtain ⟨m_dup, hm_dup_lt, hm_dup_eq⟩ := (hi.core.lm rl2.toNat (by omega)).mp hlm_nz
  refine ⟨hi.core, by omega, by have := hi.nsz_k; omega, fun _ => by omega, fun j hj => ?_⟩
  by_cases hjk : j = k
  · rcases hjk with rfl; refine ⟨m_dup, hm_dup_lt, ?_⟩
    have hpad_k := hi.core.pad j hi.nsz_k hk_lt
    have hl2_o : (vs_out.arena[p + 3 + j]?.getD 0#32).toNat = l2.toNat := by
      rw [← hpad_k, hl2_orig, Option.getD_some]
    rw [hl2_o, hm_dup_eq]; exact hrl2_eqv
  · exact hi.ent j (by omega)

public theorem ra_clear3_init {F_cur : List (List Nat)} {h_out : FullHdr}
    {vs_out vs2 : ArrVals} {p sz nsz : Nat} {taut : Bool}
    (hb : RaLoop2Brk F_cur h_out vs_out vs2 p sz taut nsz) :
    RaClear3Pure h_out vs_out vs2 vs2 p nsz 0 :=
  ⟨hb.core.len, hb.core.repr_eq, rfl, hb.core.rest_eq, Nat.zero_le _, fun x hx hnz => by
    obtain ⟨m', hm1', hm2'⟩ := (hb.core.lm x hx).mp hnz
    exact ⟨m', Nat.zero_le _, hm1', hm2'⟩⟩

public theorem ra_clear3_step {F_cur : List (List Nat)} {h_out : FullHdr}
    {vs_out vs2 vs3 : ArrVals} {p sz nsz k3 : Nat} {taut : Bool}
    (hb_out : SubstHdrBounds h_out)
    (hb : RaLoop2Brk F_cur h_out vs_out vs2 p sz taut nsz)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz k3)
    (hk3_lt : k3 < nsz) (hp_blk : p + 3 + sz ≤ h_out.arena_cap.toNat) :
    let l := vs3.arena[p + 3 + k3]?.getD 0#32
    p + 3 + k3 < vs3.arena.length ∧ l.toNat < vs3.lit_mark.length ∧
    RaClear3Pure h_out vs_out vs2 { vs3 with lit_mark := vs3.lit_mark.set l.toNat 0#8 }
      p nsz (k3 + 1) := by
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hlml3 : vs3.lit_mark.length = 2 * h_out.max_vars.toNat := hc3.len .lit_mark (by decide)
  have hcv_le := hb_out.dense.cur_vars_le
  have hnsz_le := hb.core.nsz_le
  let l := vs3.arena[p + 3 + k3]?.getD 0#32
  have hl_lt_v : l.toNat < 2 * h_out.cur_vars.toNat := by
    dsimp only [l]; rw [hc3.ar_eq]; exact hb.core.lits_lt k3 (by omega)
  have hl_lt_lm : l.toNat < vs3.lit_mark.length := by omega
  let lm3' := vs3.lit_mark.set l.toNat 0#8
  let vs3' : ArrVals := { vs3 with lit_mark := lm3' }
  have hlen3' : ArrLensOk h_out substClausesArrs vs3' := fun a ha => by
    cases a with
    | lit_mark =>
      change lm3'.length = 2 * h_out.max_vars.toNat; dsimp only [lm3']; rw [List.length_set, hlml3]
    | _ => exact hc3.len _ ha
  refine ⟨by omega, hl_lt_lm, hlen3', hc3.repr_eq, hc3.ar_eq, fun a ha hnot => by
      have : vs3' a = vs3 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hc3.rest_eq a ha hnot,
    by omega, fun x hx hnz => ?_⟩
  dsimp only [vs3', lm3'] at hnz ⊢
  by_cases hxeq : x = l.toNat
  · rw [hxeq, List.getElem?_set_self hl_lt_lm, Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hxeq)] at hnz
    obtain ⟨i, hi1, hi2, hieq⟩ := hc3.lm x hx hnz
    have hine : i ≠ k3 := by
      intro heq; subst heq; exact hxeq hieq.symm
    exact ⟨i, by omega, hi2, hieq⟩

public theorem ra_clear3_done {F_cur : List (List Nat)} {h_out : FullHdr}
    {vs_out vs2 vs3 : ArrVals} {p sz nsz k3 : Nat} {taut : Bool}
    (hb : RaLoop2Brk F_cur h_out vs_out vs2 p sz taut nsz)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz k3) (hge : ¬ k3 < nsz) :
    LitMarkZero h_out vs3.lit_mark ∧
    (∀ j < sz, (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat) ∧
    (∀ i j, i < j → j < nsz →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2) ∧
    (∀ i, i < p + 3 ∨ p + 3 + sz ≤ i → vs3.arena[i]? = vs_out.arena[i]?) ∧
    (∀ j, nsz ≤ j → j < sz → vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?) ∧
    (taut = false →
      ∀ j < sz, ∃ m < nsz, LitEquiv (cnfOfClauses F_cur)
        (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
        (vs3.arena[p + 3 + m]?.getD 0#32).toNat) := by
  have hk3_eq : k3 = nsz := by have := hc3.k3_le; omega
  have har3 := hc3.ar_eq
  refine ⟨fun x hx => Classical.byContradiction fun hnz => by
      obtain ⟨i, hi1, hi2, _⟩ := hc3.lm x hx hnz; omega,
    fun j hj => har3 ▸ hb.core.lits_lt j hj,
    fun i j hij hj => har3 ▸ hb.core.pw i j hij hj,
    fun i hi => har3 ▸ hb.core.out i hi,
    fun j hj1 hj2 => har3 ▸ hb.core.pad j hj1 hj2,
    fun ht j hj => har3 ▸ hb.ent ht j hj⟩

public theorem ra_garb_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p sz nsz k3 : Nat} {hdr : BitVec 32}
    {ag4 : BitVec 64}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p)
    (hhdr_eq : arenaHdr vs_out.arena p = hdr)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz k3)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_out : ∀ i, i < p + 3 ∨ p + 3 + sz ≤ i → vs3.arena[i]? = vs_out.arena[i]?) :
    let h4 := h_out.set_arena_garbage ag4
    let vs4 : ArrVals := { vs3 with arena := vs3.arena.set p (hdr ||| 0x00080000#32) }
    p < vs3.arena.length ∧ RaHdrEq h_out h4 ∧ RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 := by
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hlml3 : vs3.lit_mark.length = 2 * h_out.max_vars.toNat := hc3.len .lit_mark (by decide)
  have hp_lt3 : p < vs3.arena.length := by have := ho.hb.dense.arena_len_le; omega
  have hsz3 : 3 ≤ sz := by rw [hsz_eq]; exact hwf.2.1
  let h4 := h_out.set_arena_garbage ag4
  let vs4 : ArrVals := { vs3 with arena := vs3.arena.set p (hdr ||| 0x00080000#32) }
  have heq4 : RaHdrEq h_out h4 := raHdrEq_set_ag (raHdrEq_refl h_out) ag4
  have hrest4 : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs4 a = vs_out a := fun a ha hnot => by
    have : vs4 a = vs3 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [this]; exact hc3.rest_eq a ha hnot
  obtain ⟨hfr_o4, hb4, hlen4, hinv4, hrefs4, hal4⟩ :=
    ra_overwriteGarb_l0 ho.hb ho.len ho.inv heq4 hrest4 hc3.repr_eq hp_ref
      (by show (vs3.arena.set _ _).length = _; rw [List.length_set, harl3]) hlml3 hlm3_zero
      (by show (vs3.arena.set _ _)[p]? = _; rw [List.getElem?_set_self hp_lt3, hhdr_eq])
      (by show (vs3.arena.set _ _)[p + 2]? = _
          rw [List.getElem?_set_ne (by omega : p ≠ p + 2)]
          exact har3_out (p + 2) (Or.inl (by omega)))
      (fun i hi => by
        show (vs3.arena.set _ _)[i]? = _
        rw [List.getElem?_set_ne (by omega)]
        exact har3_out i (hi.elim (fun h1 => Or.inl (by omega))
          (fun h2 => Or.inr (by rw [hsz_eq]; exact h2))))
  have hfl4 : h4.fuel = h0.fuel :=
    (by rw [show RaHdrEq h_out h4 from heq4]; rfl : h4.fuel = h_out.fuel).trans ho.fuel_eq
  have hwat4 : DenseWatchLargeOk (h4.set_oom 1#64) vs4 :=
    denseWatchLargeOk_set_oom_congr ho.wat
      (by rw [show RaHdrEq h_out h4 from heq4]; rfl)
      (by rw [show RaHdrEq h_out h4 from heq4]; rfl)
      hrefs4 (hrest4 .watch_vec (by decide) (by decide))
      (hrest4 .watch_stk (by decide) (by decide))
  exact ⟨hp_lt3, heq4,
    ⟨DenseHdrFrame.trans ho.fr hfr_o4, hb4, hlen4, hinv4, hwat4, hfl4, hal4.trans ho.alen_eq,
     hc3.repr_eq.trans ho.repr_eq, hrefs4⟩⟩

public theorem ra_addunit_prep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h4 : FullHdr} {vs0 vs_out vs3 vs4 : ArrVals} {p sz : Nat} {hdr : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p)
    (hd4 : RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p)
    (harl3 : vs3.arena.length = h_out.arena_cap.toNat)
    (hvs4_ar : vs4.arena = vs3.arena.set p (hdr ||| 0x00080000#32))
    (har3_lt : ∀ j < sz, (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (hent2 : ∀ j < sz, ∃ m < 1, LitEquiv (cnfOfClauses F_cur)
      (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
      (vs3.arena[p + 3 + m]?.getD 0#32).toNat) :
    p + 3 < vs4.arena.length ∧
    (vs4.arena[p + 3]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs4.arena[p + 3]?.getD 0#32).toNat]) := by
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have hsz3 : 3 ≤ sz := by rw [hsz_eq]; exact hwf.2.1
  have hale := ho.hb.dense.arena_len_le
  have hp3_lt4 : p + 3 < vs4.arena.length := by rw [hvs4_ar, List.length_set, harl3]; omega
  have hget : vs4.arena[p + 3]? = vs3.arena[p + 3]? := by
    rw [hvs4_ar, List.getElem?_set_ne (by omega)]
  have hcv4 : h4.cur_vars = h_out.cur_vars := hd4.fr.cur_vars.trans ho.fr.cur_vars.symm
  have hlit_lt : (vs4.arena[p + 3]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat := by
    rw [hget, hcv4]; exact har3_lt 0 (by omega)
  refine ⟨hp3_lt4, hlit_lt, entails_clause_subst (fun l hl => ?_)
    (ho.inv.core.witness.arena.entails p hp_ref hng)⟩
  obtain ⟨j, hj, rfl⟩ := (arenaClauseLits_mem_iff (by omega)).mp hl
  rw [← hsz_eq] at hj
  obtain ⟨m', hm', heqv⟩ := hent2 j hj
  have hm0 : m' = 0 := by omega
  subst hm0; refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  rw [hget]; simpa [Nat.add_zero] using heqv

public theorem ra_addbin_prep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs3 vs4 vs5 : ArrVals} {p sz : Nat} {hdr : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p)
    (harl3 : vs3.arena.length = h_out.arena_cap.toNat)
    (har5_eq : vs5.arena = vs4.arena)
    (hvs4_ar : vs4.arena = vs3.arena.set p (hdr ||| 0x00080000#32))
    (hent2 : ∀ j < sz, ∃ m < 2, LitEquiv (cnfOfClauses F_cur)
      (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
      (vs3.arena[p + 3 + m]?.getD 0#32).toNat) :
    p + 3 < vs5.arena.length ∧ p + 4 < vs5.arena.length ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause
      [(vs5.arena[p + 3]?.getD 0#32).toNat, (vs5.arena[p + 4]?.getD 0#32).toNat]) := by
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have hsz3 : 3 ≤ sz := by rw [hsz_eq]; exact hwf.2.1
  have hale := ho.hb.dense.arena_len_le
  have hget3 : vs5.arena[p + 3]? = vs3.arena[p + 3]? := by
    rw [har5_eq, hvs4_ar, List.getElem?_set_ne (by omega)]
  have hget4 : vs5.arena[p + 4]? = vs3.arena[p + 4]? := by
    rw [har5_eq, hvs4_ar, List.getElem?_set_ne (by omega)]
  refine ⟨by rw [har5_eq, hvs4_ar, List.length_set, harl3]; omega,
    by rw [har5_eq, hvs4_ar, List.length_set, harl3]; omega,
    entails_clause_subst (fun l hl => ?_) (ho.inv.core.witness.arena.entails p hp_ref hng)⟩
  obtain ⟨j, hj, rfl⟩ := (arenaClauseLits_mem_iff (by omega)).mp hl
  rw [← hsz_eq] at hj
  obtain ⟨m', hm', heqv⟩ := hent2 j hj
  rcases (by omega : m' = 0 ∨ m' = 1) with rfl | rfl
  · refine ⟨_, List.mem_cons_self, ?_⟩; rw [hget3]; simpa [Nat.add_zero] using heqv
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    rw [hget4]; simpa [show p + 3 + 1 = p + 4 by omega] using heqv

public theorem ra_shrink_done {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p sz nsz k3 : Nat}
    {ar4 : List (BitVec 32)}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p)
    (hnsz3 : 3 ≤ nsz) (hnsz_le : nsz ≤ sz)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz k3)
    (har4_len : ar4.length = h_out.arena_cap.toNat)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (hhdr4 : ar4[p]? = some
      (if nsz < arenaClauseSize vs_out.arena p ∧
          (arenaHdr vs_out.arena p &&& 0x00800000#32) = 0#32 then
        arenaHdr vs_out.arena p ||| 0x00800000#32 else arenaHdr vs_out.arena p))
    (hsrch4 : 2 ≤ (ar4[p + 1]?.getD 0#32).toNat ∧ (ar4[p + 1]?.getD 0#32).toNat < nsz)
    (hsz4 : ar4[p + 2]? = some (BitVec.ofNat 32 nsz))
    (hlast_sent : nsz < arenaClauseSize vs_out.arena p →
      (arenaHdr vs_out.arena p &&& 0x00800000#32) = 0#32 →
      ar4[p + 3 + arenaClauseSize vs_out.arena p - 1]? = some 0xFFFFFFFF#32)
    (hlast_keep : nsz < arenaClauseSize vs_out.arena p →
      (arenaHdr vs_out.arena p &&& 0x00800000#32) ≠ 0#32 →
      ar4[p + 3 + arenaClauseSize vs_out.arena p - 1]? =
        vs_out.arena[p + 3 + arenaClauseSize vs_out.arena p - 1]?)
    (har4_eq : ∀ i, i ≠ p → i ≠ p + 1 → i ≠ p + 2 →
      (nsz < sz → i ≠ p + 3 + sz - 1) → ar4[i]? = vs3.arena[i]?)
    (har3_pad : ∀ j, nsz ≤ j → j < sz → vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?)
    (har3_out : ∀ i, i < p ∨ p + 3 + sz ≤ i → vs3.arena[i]? = vs_out.arena[i]?)
    (har3_lt : ∀ j < sz, (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (har3_pw : ∀ i j, i < j → j < nsz →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2)
    (hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range nsz).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat))) :
    RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out { vs3 with arena := ar4 } := by
  have hlml3 : vs3.lit_mark.length = 2 * h_out.max_vars.toNat := hc3.len .lit_mark (by decide)
  let vs4 : ArrVals := { vs3 with arena := ar4 }
  have hrest4 : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs4 a = vs_out a := fun a ha hnot => by
    have : vs4 a = vs3 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [this]; exact hc3.rest_eq a ha hnot
  have hmap_eq : ((List.range nsz).map fun j => (ar4[p + 3 + j]?.getD 0#32).toNat) =
      ((List.range nsz).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat) :=
    List.map_congr_left fun j hj => by
      have hj' := List.mem_range.mp hj
      rw [har4_eq _ (by omega) (by omega) (by omega) (fun _ => by omega)]
  obtain ⟨hlen4, hinv4, hrefs4⟩ := ra_inPlaceShrink_l0 (vs' := vs4) ho.hb ho.len ho.inv hrest4
    hc3.repr_eq hp_ref hng hnsz3 (hsz_eq ▸ hnsz_le) har4_len hlml3 hlm3_zero hhdr4 hsrch4 hsz4
    (fun j hj1 hj2 => by
      rw [← hsz_eq] at hj2; show ar4[p + 3 + j]? = _
      rw [har4_eq _ (by omega) (by omega) (by omega) (fun _ => by omega)]
      exact har3_pad j hj1 (by omega))
    hlast_sent hlast_keep
    (fun i hi => by
      rw [← hsz_eq] at hi; show ar4[i]? = _
      rw [har4_eq _ (by omega) (by omega) (by omega) (fun _ => by omega)]
      exact har3_out i hi)
    (fun j hj => by
      show (ar4[p + 3 + j]?.getD 0#32).toNat < _
      rw [har4_eq _ (by omega) (by omega) (by omega) (fun _ => by omega)]
      exact har3_lt j (by omega))
    (fun i j hij hj => by
      rw [show vs4.arena = ar4 from rfl,
        har4_eq _ (by omega) (by omega) (by omega) (fun _ => by omega),
        har4_eq _ (by omega) (by omega) (by omega) (fun _ => by omega)]
      exact har3_pw i j hij hj)
    (by show (cnfOfClauses F_cur).EntailsClause _; rw [hmap_eq]; exact hent_n)
  have hwat4 : DenseWatchLargeOk (h_out.set_oom 1#64) vs4 :=
    denseWatchLargeOk_set_oom_congr ho.wat rfl rfl hrefs4
      (hrest4 .watch_vec (by decide) (by decide)) (hrest4 .watch_stk (by decide) (by decide))
  exact ⟨ho.fr, ho.hb, hlen4, hinv4, hwat4, ho.fuel_eq, ho.alen_eq, hc3.repr_eq.trans ho.repr_eq,
    hrefs4⟩

public theorem ra_shrink_lt_shrk0_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p k3 : Nat} {sz32 nsz hdr : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz32.toNat = arenaClauseSize vs_out.arena p)
    (hhdr_eq : arenaHdr vs_out.arena p = hdr)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < sz32.toNat)
    (hshrk_z : (hdr &&& 0x00800000#32) = 0#32)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz.toNat k3)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_pad : ∀ j, nsz.toNat ≤ j → j < sz32.toNat →
      vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?)
    (har3_out : ∀ i, i < p + 3 ∨ p + 3 + sz32.toNat ≤ i → vs3.arena[i]? = vs_out.arena[i]?)
    (har3_lt : ∀ j < sz32.toNat,
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (har3_pw : ∀ i j, i < j → j < nsz.toNat →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2)
    (hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range nsz.toNat).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat))) :
    let ar4a := (vs3.arena.set (p + 2) nsz).set (p + 1) 2#32
    let ar4b := (ar4a.set p (hdr ||| 0x00800000#32)).set (p + 3 + sz32.toNat - 1) 0xFFFFFFFF#32
    RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out { vs3 with arena := ar4b } := by
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have hale := ho.hb.dense.arena_len_le
  have hblk : p + 3 + sz32.toNat ≤ h_out.arena_cap.toNat := by rw [hsz_eq]; omega
  let ar4a := (vs3.arena.set (p + 2) nsz).set (p + 1) 2#32
  let ar4b := (ar4a.set p (hdr ||| 0x00800000#32)).set (p + 3 + sz32.toNat - 1) 0xFFFFFFFF#32
  have hnsz_ofNat : BitVec.ofNat 32 nsz.toNat = nsz := by grind
  refine ra_shrink_done (ar4 := ar4b) ho hp_ref hng hsz_eq hnsz3 (by omega) hc3
    (by dsimp only [ar4b, ar4a]; simp [harl3]) hlm3_zero ?_ ?_ ?_ ?_ ?_ ?_ har3_pad
    (fun i hi => har3_out i (hi.elim (fun h1 => Or.inl (by omega)) Or.inr)) har3_lt har3_pw hent_n
  · dsimp only [ar4b, ar4a]; rw [← hsz_eq, hhdr_eq]
    simp only [hnsz_lt, hshrk_z, and_self, ite_true]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [harl3]; omega)]
  · dsimp only [ar4b, ar4a]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [harl3]; omega), Option.getD_some]
    exact ⟨by decide, by rw [show (2#32 : BitVec 32).toNat = 2 from rfl]; omega⟩
  · dsimp only [ar4b, ar4a]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [harl3]; omega), hnsz_ofNat]
  · intro _ _; dsimp only [ar4b, ar4a]; rw [← hsz_eq]
    exact List.getElem?_set_self (by simp [harl3]; omega)
  · intro _ hne; exact absurd (hhdr_eq.symm ▸ hshrk_z) hne
  · intro i h0' h1' h2' h3'; dsimp only [ar4b, ar4a]
    rw [List.getElem?_set_ne (h3' hnsz_lt).symm, List.getElem?_set_ne h0'.symm,
      List.getElem?_set_ne h1'.symm, List.getElem?_set_ne h2'.symm]

public theorem ra_shrink_lt_shrk1_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p k3 : Nat} {sz32 nsz hdr : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz32.toNat = arenaClauseSize vs_out.arena p)
    (hhdr_eq : arenaHdr vs_out.arena p = hdr)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < sz32.toNat)
    (hshrk_ne : (hdr &&& 0x00800000#32) ≠ 0#32)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz.toNat k3)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_pad : ∀ j, nsz.toNat ≤ j → j < sz32.toNat →
      vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?)
    (har3_out : ∀ i, i < p + 3 ∨ p + 3 + sz32.toNat ≤ i → vs3.arena[i]? = vs_out.arena[i]?)
    (har3_lt : ∀ j < sz32.toNat,
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (har3_pw : ∀ i j, i < j → j < nsz.toNat →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2)
    (hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range nsz.toNat).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat))) :
    let ar4a := (vs3.arena.set (p + 2) nsz).set (p + 1) 2#32
    RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out { vs3 with arena := ar4a } := by
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have hale := ho.hb.dense.arena_len_le
  let ar4a := (vs3.arena.set (p + 2) nsz).set (p + 1) 2#32
  have hnsz_ofNat : BitVec.ofNat 32 nsz.toNat = nsz := by grind
  refine ra_shrink_done (ar4 := ar4a) ho hp_ref hng hsz_eq hnsz3 (by omega) hc3
    (by dsimp only [ar4a]; simp [harl3]) hlm3_zero ?_ ?_ ?_ ?_ ?_ ?_ har3_pad
    (fun i hi => har3_out i (hi.elim (fun h1 => Or.inl (by omega)) Or.inr)) har3_lt har3_pw hent_n
  · dsimp only [ar4a]; rw [hhdr_eq]; simp only [hshrk_ne, and_false, ite_false]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    refine (har3_out p (Or.inl (by omega))).trans ?_
    rw [← hhdr_eq]; unfold arenaHdr
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  · dsimp only [ar4a]
    rw [List.getElem?_set_self (by simp [harl3]; omega), Option.getD_some]
    exact ⟨by decide, by rw [show (2#32 : BitVec 32).toNat = 2 from rfl]; omega⟩
  · dsimp only [ar4a]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [harl3]; omega), hnsz_ofNat]
  · intro _ hz; exact absurd (hhdr_eq ▸ hz) hshrk_ne
  · intro _ _; dsimp only [ar4a]; rw [← hsz_eq]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      show p + 3 + sz32.toNat - 1 = p + 3 + (sz32.toNat - 1) by omega]
    exact har3_pad (sz32.toNat - 1) (by omega) (by omega)
  · intro i _ h1' h2' _; dsimp only [ar4a]
    rw [List.getElem?_set_ne h1'.symm, List.getElem?_set_ne h2'.symm]

public theorem ra_shrink_eq_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p k3 : Nat} {sz32 nsz : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz32.toNat = arenaClauseSize vs_out.arena p)
    (hp2_get : vs_out.arena[p + 2]? = some sz32)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_eq : nsz.toNat = sz32.toNat)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz.toNat k3)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_pad : ∀ j, nsz.toNat ≤ j → j < sz32.toNat →
      vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?)
    (har3_out : ∀ i, i < p + 3 ∨ p + 3 + sz32.toNat ≤ i → vs3.arena[i]? = vs_out.arena[i]?)
    (har3_lt : ∀ j < sz32.toNat,
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (har3_pw : ∀ i j, i < j → j < nsz.toNat →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2)
    (hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range nsz.toNat).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat))) :
    RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs3 := by
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have hale := ho.hb.dense.arena_len_le
  have hvs3_eq : { vs3 with arena := vs3.arena } = vs3 := rfl
  rw [← hvs3_eq]
  refine ra_shrink_done (ar4 := vs3.arena) ho hp_ref hng hsz_eq hnsz3 (by omega) hc3 harl3
    hlm3_zero ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ => rfl) har3_pad
    (fun i hi => har3_out i (hi.elim (fun h1 => Or.inl (by omega)) Or.inr)) har3_lt har3_pw hent_n
  · simp only [← hsz_eq, hnsz_eq, Nat.lt_irrefl, false_and, ite_false]
    refine (har3_out p (Or.inl (by omega))).trans ?_
    unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  · have hng_b : ((vs_out.arena[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      simpa [arenaClauseGarb, arenaHdr] using hng
    have hsr := ho.inv.core.witness.srch_ok p hp_ref hng_b
    rw [har3_out (p + 1) (Or.inl (by omega))]
    exact ⟨hsr.1, by rw [hnsz_eq, hsz_eq]; exact hsr.2⟩
  · rw [hnsz_eq, show BitVec.ofNat 32 sz32.toNat = sz32 by grind, ← hp2_get]
    exact har3_out (p + 2) (Or.inl (by omega))
  · intro hlt; rw [← hsz_eq, hnsz_eq] at hlt; omega
  · intro hlt; rw [← hsz_eq, hnsz_eq] at hlt; omega

public theorem ra_after_unit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h4 h5 : FullHdr} {vs0 vs_out vs4 vs5 : ArrVals}
    (hd : RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4)
    (hfr : DenseHdrFrame h4 h5) (hb5 : SubstHdrBounds h5)
    (hlen5 : ArrLensOk h5 substClausesArrs vs5)
    (hw5 : CoreWitnessInv F0 F_cur h5 vs5)
    (hwat_fn : DenseWatchLargeOk (h4.set_oom 1#64) vs4 → DenseWatchLargeOk (h5.set_oom 1#64) vs5)
    (hl05 : h5.cur_level = 0#64)
    (hdm5 : h5.dense_mode = 0#64) (hfl5 : h5.fuel = h4.fuel)
    (hal5 : h5.arena_len = h4.arena_len) (har5 : vs5.arena = vs4.arena)
    (hpres : ∀ a ∈ substClausesArrs, a ∉ denseUnitArrs → vs5 a = vs4 a) :
    RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 := by
  have hlm5 : vs5.lit_mark = vs4.lit_mark := hpres .lit_mark (by decide) (by decide)
  have hrp5 : vs5.repr = vs4.repr := hpres .repr (by decide) (by decide)
  have hmv : h5.max_vars = h4.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  exact
    ⟨DenseHdrFrame.trans hd.fr hfr, hb5, hlen5,
     ⟨⟨hw5, hl05, by rw [hal5, har5]; exact hd.inv.core.arena_nodup, hdm5⟩,
      fun x hx => by rw [hlm5]; exact hd.inv.lit_mark_zero x (by rw [← hmv]; exact hx)⟩,
     hwat_fn hd.wat,
     hfl5.trans hd.fuel_eq, hal5.trans hd.alen_eq, hrp5.trans hd.repr_eq,
     by rw [har5, hal5]; exact hd.refs_eq⟩

public theorem ra_after_bin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h5 h6 : FullHdr} {vs0 vs_out vs5 vs6 : ArrVals}
    (hd : RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5)
    (hfr : DenseHdrFrame h5 h6) (hb6 : SubstHdrBounds h6)
    (hlen6 : ArrLensOk h6 substClausesArrs vs6)
    (hw6 : CoreWitnessInv F0 F_cur h6 vs6)
    (hwat_fn : DenseWatchLargeOk (h5.set_oom 1#64) vs5 → DenseWatchLargeOk (h6.set_oom 1#64) vs6)
    (hl06 : h6.cur_level = 0#64)
    (hdm6 : h6.dense_mode = 0#64) (hfl6 : h6.fuel = h5.fuel)
    (hal6 : h6.arena_len = h5.arena_len) (har6 : vs6.arena = vs5.arena)
    (hpres : ∀ a ∈ substClausesArrs, a ∉ addBinArrs → vs6 a = vs5 a) :
    RaDonePure F0 F_cur h0 h_out h6 vs0 vs_out vs6 := by
  have hlm6 : vs6.lit_mark = vs5.lit_mark := hpres .lit_mark (by decide) (by decide)
  have hrp6 : vs6.repr = vs5.repr := hpres .repr (by decide) (by decide)
  have hmv : h6.max_vars = h5.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  exact
    ⟨DenseHdrFrame.trans hd.fr hfr, hb6, hlen6,
     ⟨⟨hw6, hl06, by rw [hal6, har6]; exact hd.inv.core.arena_nodup, hdm6⟩,
      fun x hx => by rw [hlm6]; exact hd.inv.lit_mark_zero x (by rw [← hmv]; exact hx)⟩,
     hwat_fn hd.wat,
     hfl6.trans hd.fuel_eq, hal6.trans hd.alen_eq, hrp6.trans hd.repr_eq,
     by rw [har6, hal6]; exact hd.refs_eq⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
