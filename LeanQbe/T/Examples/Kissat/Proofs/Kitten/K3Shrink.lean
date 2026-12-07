/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_shrink_to_clausal_core
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_add_clause
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure Invariant & Compaction Helpers for `kitten_shrink_to_clausal_core` (`Proofs.Kitten.K3Shrink`)

Provides:
1. `kittenInv_arena_above` and bitwise/arena slice helpers.
2. `kittenShrinkReset_inv`, `kittenShrinkStep_sz0`, `kittenShrinkStep_sz1`, `kittenShrinkStep_ge2`.
3. `K3ShrinkCompactInv` and compaction-step preservation lemmas (`0` `Proof.*` imports,
   `0` `public section`, `<= 100` cols).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Bitwise, Slice, & `kittenInv_arena_above` Helpers -/

public theorem k3_or_core_and_mask (x : BitVec 32) :
    ((x ||| 0x8000#32) &&& 0x3FFF#32) = (x &&& 0x3FFF#32) := by
  rw [BitVec.and_or_distrib_right, show (0x8000#32 &&& 0x3FFF#32 : BitVec 32) = 0#32 from rfl,
    BitVec.or_zero]

public theorem k3_bv32_sz_and_mask {sz : BitVec 32} (h : sz.toNat ≤ 16383) :
    (sz &&& 0x3FFF#32) = sz := by
  grind

public theorem k3_bv32_sz_and_8000 {sz : BitVec 32} (h : sz.toNat ≤ 16383) :
    (sz &&& 0x8000#32) = 0#32 := by
  grind

public theorem k3_bv32_sz_and_4000 {sz : BitVec 32} (h : sz.toNat ≤ 16383) :
    (sz &&& 0x4000#32) = 0#32 := by
  grind

public theorem k3_arena_slice_eq {ar1 ar2 : List (BitVec 32)} {off len : Nat}
    (hlen1 : off + len ≤ ar1.length) (hlen2 : off + len ≤ ar2.length)
    (heq : ∀ j < len, ar1[off + j]? = ar2[off + j]?) :
    ((ar1.drop off).take len) = ((ar2.drop off).take len) := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j hj1 _
    have hj_lt : j < len := by simp [List.length_take] at hj1; omega
    simp only [List.getElem_take, List.getElem_drop]
    have hg := heq j hj_lt
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg

private theorem k3_clauseLits_eq_of_arena_eq {ks : KittenState} {ar : List (BitVec 32)}
    {cid : Nat} (har_len : ar.length = ks.arena.length)
    (hoff : kittenClauseOff ks cid + kittenClauseSize ks cid ≤ ks.alen.toNat)
    (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) :
    kittenClauseLits { ks with arena := ar } cid = kittenClauseLits ks cid := by
  unfold kittenClauseLits kittenClauseOff kittenClauseSize
  dsimp only
  congr 1
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, har_len]
  · intro i hi1 _
    simp only [List.length_take, List.length_drop] at hi1
    simp only [List.getElem_take, List.getElem_drop]
    have hlt : (ks.clOff[cid]?.getD 0#32).toNat + i < ks.alen.toNat := by
      unfold kittenClauseOff kittenClauseSize at hoff; omega
    have h1 : (ks.clOff[cid]?.getD 0#32).toNat + i < ar.length := by omega
    have h2 : (ks.clOff[cid]?.getD 0#32).toNat + i < ks.arena.length := by omega
    have heq := har_old _ hlt
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at heq
    exact heq

/-- `KittenInv` ignores arena words at or above `alen`. -/
public theorem kittenInv_arena_above {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) {ar : List (BitVec 32)}
    (hlen : ar.length = ks.arena.length)
    (hold : ∀ j < ks.alen.toNat, ar[j]? = ks.arena[j]?) :
    KittenInv L P { ks with arena := ar } := by
  have hsh := hinv.shapes
  have hcl := hinv.clauses
  have hcl_lits : ∀ cid < ks.nc.toNat,
      kittenClauseLits { ks with arena := ar } cid = kittenClauseLits ks cid := fun cid hc =>
    k3_clauseLits_eq_of_arena_eq hlen (hcl.cl_wf cid hc).1 hold
  refine ⟨hinv.heff, { hsh with arena_len := hlen.trans hsh.arena_len }, ?_, ?_,
    { hinv.assign with }, ?_⟩
  · refine { hcl with cl_wf := fun cid hc => ?_ }
    have hwf := hcl.cl_wf cid hc
    refine ⟨hwf.1, ?_, ?_, hwf.2.2.2.1, ?_⟩
    · rw [hcl_lits cid hc]; exact hwf.2.1
    · rw [hcl_lits cid hc]; exact hwf.2.2.1
    · intro hlrn
      obtain ⟨h1, h2, h3⟩ := hwf.2.2.2.2 hlrn
      refine ⟨h1, h2, fun j hj => ?_⟩
      dsimp only at h1 hj ⊢
      have hj_al : kittenClauseOff ks cid - (ks.clSz[cid]?.getD 0#32 >>> 16).toNat + j <
          ks.alen.toNat := by have := hwf.1; omega
      change (ar[kittenClauseOff ks cid - (ks.clSz[cid]?.getD 0#32 >>> 16).toNat + j]?.getD
        0#32).toNat < cid
      rw [hold _ hj_al]; exact h3 j hj
  · obtain ⟨chains, wslot, h1, h2, h3, h4, h5⟩ := hinv.watches
    refine ⟨chains, wslot, h1, h2, h3, h4, fun l hl w hw => ?_⟩
    obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := h5 l hl w hw
    have hcid_lt : w / 2 < ks.nc.toNat := by omega
    have hwf := hcl.cl_wf (w / 2) hcid_lt
    have hsum := h3 (w / 2) hcid_lt
    have hsl : wslot w < 2 := by
      by_cases hpar : w % 2 = 0
      · have heq : w = 2 * (w / 2) := by omega
        rw [heq]; omega
      · have heq : w = 2 * (w / 2) + 1 := by omega
        rw [heq]; omega
    have hsl1 : (wslot w ^^^ 1) < 2 := by
      rcases k1_nat_xor1_cases (wslot w) with ⟨_, hx⟩ | ⟨_, hx⟩ <;> omega
    refine ⟨hw1, hw2, ?_, hw4, ?_, hw6, ?_⟩
    · change (ar[kittenClauseOff ks (w / 2) + wslot w]?.getD 0#32).toNat = l
      rw [hold _ (by have := hwf.1; omega)]; exact hw3
    · rw [hcl_lits (w / 2) hcid_lt]; exact hw5
    · intro hsz2
      change _ = (ar[kittenClauseOff ks (w / 2) + (wslot w ^^^ 1)]?.getD 0#32).toNat
      rw [hold _ (by have := hwf.1; omega)]; exact hw7 hsz2
  · intro i hi
    have hr := hinv.reasons i hi
    dsimp only at hr ⊢
    rcases hr with hff | ⟨hlt, hm, hres⟩
    · exact Or.inl hff
    · right; rw [hcl_lits _ hlt]; exact ⟨hlt, hm, hres⟩

/-! ## 2. Reset Invariant (Preserving Saved Phases) & Per-Size Clause Steps -/

/-- `kittenInit_finish_inv` with `flags = 0` weakened to `(flags &&& 2) = 0`, preserving
saved phases across `kitten_shrink_to_clausal_core`. -/
public theorem kittenShrinkReset_inv {E : KittenSub} (hE : E.Valid) {nv : BitVec 32}
    {st : KittenState} (hsh : st.ShapesOk E) (hnv_le : nv.toNat ≤ E.effV)
    (e_nv : st.nv = nv) (e_nc : st.nc = 0#32) (e_lvl : st.lvl = 0#32)
    (e_prop : st.prop = 0#32) (e_te : st.trl_end = 0#32) (e_un : st.unass = nv)
    (e_ac : st.acap = BitVec.ofNat 32 E.acap) (e_mv : st.max_v = E.mv32)
    (e_mo : st.max_orig = BitVec.ofNat 32 E.maxOrig) (e_mc : st.max_cl = E.mc32)
    (e_al : st.alen = 0#32) (e_in : st.incons = 0#32) (e_na : st.nassump = 0#32)
    (e_nk : st.nkl = 0#32) (e_nn : st.nana = 0#32)
    (e_fc : st.hdrTail[1]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (e_nu : st.hdrTail[4]?.getD 0#32 = 0#32)
    (hvars : ∀ v < nv.toNat, st.lvlArr[v]? = some 0#32 ∧ st.rsn[v]? = some 0xFFFFFFFF#32 ∧
      (st.flags[v]?.getD 0#32 &&& 2#32) = 0#32)
    (hlits : ∀ l < 2 * nv.toNat, st.vals[l]? = some 0#8 ∧ st.whead[l]? = some 0xFFFFFFFF#32 ∧
      st.wtail[l]? = some 0xFFFFFFFF#32) :
    (∀ P, KittenInv E.cap P st) ∧ KittenTrailSynced st := by
  refine ⟨fun P => kittenInv_of_sub hE hsh ?_ ?_ ?_ (fun i hi => by rw [e_te] at hi; simp at hi),
    fun i hi => by rw [e_te] at hi; simp at hi⟩
  · refine ⟨e_ac, e_mv, e_mo, e_mc, e_nv ▸ hnv_le, by simp [e_nc], by simp [e_al],
      by simp [e_na], by simp [e_nk], by simp [e_nn], by simp [e_nu],
      fun _ hc => by simp [e_nc] at hc,
      fun _ _ _ hc => by simp [e_nc] at hc,
      fun _ hi => by simp [e_nu] at hi, Or.inl e_fc,
      fun hi => absurd e_in hi,
      fun _ hi => by simp [e_na] at hi, fun v hv => by
        rw [e_nv] at hv; exact (hvars v hv).2.2⟩
  · refine KittenWatchesOk.ofPositional ⟨List.replicate (2 * nv.toNat) [], by simp [e_nv],
      by simp [List.flatten_replicate_nil], fun l hl => by
        rw [e_nv] at hl; rw [(hlits l hl).2.1, (hlits l hl).2.2, Option.getD_some]
        simp [hl, KittenWChain.nil],
      fun l hl w hw => by rw [e_nv] at hl; simp [hl] at hw⟩
  · refine ⟨by simp [e_te], by simp [e_prop, e_te], by simp [e_un, e_te, e_nv],
      fun l hl => by rw [e_nv] at hl; rw [(hlits l hl).1]; left; rfl,
      fun l hl => by
        rw [e_nv] at hl; have hnl : l ^^^ 1 < 2 * nv.toNat := by
          rcases k1_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rw [(hlits l hl).1, (hlits (l ^^^ 1) hnl).1]; simp,
      fun l hl => by rw [e_nv] at hl; rw [(hlits l hl).1]; simp [e_te],
      by unfold kittenTrailLits; simp [e_te], fun l hl => by
        unfold kittenTrailLits at hl; simp [e_te] at hl,
      fun v hv => by rw [e_nv] at hv; rw [(hvars v hv).1, e_lvl]; simp,
      fun v hv _ => by rw [e_nv] at hv; rw [(hvars v hv).1, (hvars v hv).2.1]; exact ⟨rfl, rfl⟩,
      fun _ _ _ hj => by simp [e_te] at hj, fun _ _ _ hi => by simp [e_te] at hi,
      fun _ hi => by simp [e_te] at hi⟩

/-- Compaction step for a kept clause of size `0`. -/
public theorem kittenShrinkStep_sz0 {E : KittenSub} (hE : E.Valid) {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hnc_lt : ks.nc.toNat < E.maxCl)
    (hent : kittenSemEntails P []) :
    let ks' : KittenState :=
      { ks with
        clOff := ks.clOff.set ks.nc.toNat ks.alen
        clSz := ks.clSz.set ks.nc.toNat 0#32
        nc := ks.nc + 1#32 }
    KittenInv E.cap P ks' ∧ KittenTrailSynced ks' := by
  intro ks'
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv; have hcl := kittenInv_clauses_at hE hinv hmv
  have hnc1 : (ks.nc + 1#32).toNat = ks.nc.toNat + 1 := by bv_omega
  have hsh' : ks'.ShapesOk E :=
    { hsh with
      clOff_len := by simp [ks', hsh.clOff_len]
      clSz_len := by simp [ks', hsh.clSz_len] }
  have hcl_old : ∀ c < ks.nc.toNat,
      kittenClauseOff ks' c = kittenClauseOff ks c ∧
      kittenClauseSize ks' c = kittenClauseSize ks c ∧
      kittenClauseLits ks' c = kittenClauseLits ks c ∧
      ks'.clSz[c]? = ks.clSz[c]? := fun c hc => by
    have ho : kittenClauseOff ks' c = kittenClauseOff ks c := by
      unfold kittenClauseOff; dsimp only [ks']; rw [List.getElem?_set_ne (by omega)]
    have hcs : ks'.clSz[c]? = ks.clSz[c]? := by
      dsimp only [ks']; rw [List.getElem?_set_ne (by omega)]
    have hs : kittenClauseSize ks' c = kittenClauseSize ks c := by
      unfold kittenClauseSize; rw [hcs]
    refine ⟨ho, hs, by unfold kittenClauseLits; rw [ho, hs], hcs⟩
  have hnew_off : kittenClauseOff ks' ks.nc.toNat = ks.alen.toNat := by
    unfold kittenClauseOff; dsimp only [ks']
    rw [List.getElem?_set_self (by rw [hsh.clOff_len]; exact hnc_lt), Option.getD_some]
  have hnew_cs : ks'.clSz[ks.nc.toNat]? = some 0#32 := by
    dsimp only [ks']; rw [List.getElem?_set_self (by rw [hsh.clSz_len]; exact hnc_lt)]
  have hnew_sz : kittenClauseSize ks' ks.nc.toNat = 0 := by
    unfold kittenClauseSize; rw [hnew_cs]; decide
  have hnew_lits : kittenClauseLits ks' ks.nc.toNat = [] := by
    unfold kittenClauseLits; rw [hnew_sz]; simp
  have hcl' : KittenClausesOk E P ks' := by
    refine ⟨hcl.acap_eq, hcl.max_v_eq, hcl.max_orig_eq, hcl.max_cl_eq, hcl.nv_le,
      by dsimp only [ks']; rw [hnc1]; omega, hcl.alen_le, hcl.nassump_le, hcl.nkl_le,
      hcl.nana_le, hcl.nunits_le, fun c hc => ?_, fun c1 c2 h12 hc2 => ?_,
      fun i hi => ?_, ?_, hcl.incons_ok, hcl.assump_ok, hcl.flags_clean⟩
    · dsimp only [ks'] at hc ⊢; rw [hnc1] at hc
      by_cases hlt : c < ks.nc.toNat
      · have ho := hcl_old c hlt; have hw := hcl.cl_wf c hlt
        refine ⟨by rw [ho.1, ho.2.1]; exact hw.1, by rw [ho.2.2.1]; exact hw.2.1,
          by rw [ho.2.2.1]; exact hw.2.2.1, by rw [ho.2.2.2]; exact hw.2.2.2.1,
          fun hlr => by
            rw [ho.2.2.2] at hlr ⊢
            obtain ⟨h1, h2, h3⟩ := hw.2.2.2.2 hlr
            refine ⟨by rw [ho.1]; exact h1, fun c1 hc1 => ?_,
              fun j hj => by rw [ho.1]; exact h3 j hj⟩
            rw [(hcl_old c1 (by omega)).1, (hcl_old c1 (by omega)).2.1, ho.1]
            exact h2 c1 hc1⟩
      · have hce : c = ks.nc.toNat := by omega
        subst hce
        refine ⟨by rw [hnew_off, hnew_sz]; exact Nat.le_refl _,
          fun _ hl => by rw [hnew_lits] at hl; simp at hl,
          by rw [hnew_lits]; exact hent, by rw [hnew_cs]; decide,
          fun hlr => by rw [hnew_cs] at hlr; simp at hlr⟩
    · dsimp only [ks'] at hc2; rw [hnc1] at hc2
      have ho1 := hcl_old c1 (by omega); rw [ho1.1, ho1.2.1]
      by_cases h2e : c2 = ks.nc.toNat
      · subst h2e; rw [hnew_off]; exact (hcl.cl_wf c1 (by omega)).1
      · rw [(hcl_old c2 (by omega)).1]; exact hcl.cl_mono c1 c2 h12 (by omega)
    · obtain ⟨hu_nc, hu_sz⟩ := hcl.units_ok i hi
      refine ⟨by dsimp only [ks']; rw [hnc1]; omega,
        by rw [(hcl_old _ hu_nc).2.1]; exact hu_sz⟩
    · rcases hcl.fail_cid_ok with hf | hf
      · exact Or.inl hf
      · exact Or.inr (by dsimp only [ks']; rw [hnc1]; omega)
  have hw' : KittenWatchesOk ks' := by
    obtain ⟨chains, wslot, hlen, hnd, hws_sum, hwc, hbnd⟩ := hinv.watches
    refine ⟨chains, fun w => if w / 2 < ks.nc.toNat then wslot w else w % 2, hlen, hnd, ?_, hwc,
      fun l hl w hw => ?_⟩
    · intro c hc
      have h20 : (2 * c) / 2 = c := by omega
      have h21 : (2 * c + 1) / 2 = c := by omega
      dsimp only; rw [h20, h21]; split
      · rename_i hlt; exact hws_sum c hlt
      · omega
    · obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hbnd l hl w hw
      have hcid : w / 2 < ks.nc.toNat := by omega
      have hws_eq : (if w / 2 < ks.nc.toNat then wslot w else w % 2) = wslot w :=
        ite_eq_left_of_eq_true _ _ (eq_true hcid)
      have ho := hcl_old (w / 2) hcid
      dsimp only; rw [hws_eq]
      exact ⟨by dsimp only [ks']; rw [hnc1]; omega, by rw [ho.2.1]; exact hw2,
        by rw [ho.1]; exact hw3, hw4, by rw [ho.2.2.1]; exact hw5, by rw [ho.2.1]; exact hw6,
        fun h2 => by rw [ho.2.1] at h2; rw [ho.1]; exact hw7 h2⟩
  have hre' : KittenReasonOk ks' := fun i hi => by
    rcases hinv.reasons i hi with hnone | ⟨hr_lt, hmem, hoth⟩
    · exact Or.inl hnone
    · right; rw [(hcl_old _ hr_lt).2.2.1]; dsimp only [ks']; rw [hnc1]
      exact ⟨by omega, hmem, hoth⟩
  exact ⟨kittenInv_of_sub hE hsh' hcl' hw' (kittenBaseAssignOk_cast hinv.assign) hre',
    kittenTrailSynced_cast hsync⟩

/-- Compaction step for a kept clause of size `1` (via `kittenAddClause_sz1_preserves` +
`kittenInv_arena_above`). -/
public theorem kittenShrinkStep_sz1 {E : KittenSub} (hE : E.Valid) {P : (Nat → Bool) → Prop}
    {ks : KittenState} {ar : List (BitVec 32)} {lit : BitVec 32}
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hfit : ks.alen.toNat + 1 ≤ E.acap)
    (har_len : ar.length = E.acap) (har_old : ∀ j < ks.alen.toNat, ar[j]? = ks.arena[j]?)
    (har_new : ar[ks.alen.toNat]? = some lit)
    (hlit_nv : lit.toNat < 2 * ks.nv.toNat) (hent : kittenSemEntails P [lit.toNat]) :
    let st1 : KittenState :=
      { ks with
        arena := ar
        alen := ks.alen + 1#32
        clOff := ks.clOff.set ks.nc.toNat ks.alen
        clSz := ks.clSz.set ks.nc.toNat 1#32
        nc := ks.nc + 1#32 }
    let nu := ks.hdrTail[4]?.getD 0#32
    let stF : KittenState :=
      if nu.toNat < E.effV then
        { st1 with units := st1.units.set nu.toNat ks.nc,
                   hdrTail := st1.hdrTail.set 4 (nu + 1#32) }
      else st1
    KittenInv E.cap P stF ∧ KittenTrailSynced stF := by
  intro st1 nu stF
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  obtain ⟨hinv0, hsync0, _⟩ := kittenAddClause_sz1_preserves hE hinv hmv hsync hnc_lt hfit
    hlit_nv hent (tk' := ks.ticks)
  have hal1 : (ks.alen + 1#32).toNat = ks.alen.toNat + 1 := by
    unfold dimacsBound at hac; bv_omega
  have hstF_eq : stF = {
      (if nu.toNat < E.effV then
        { ks with
          arena := ks.arena.set ks.alen.toNat lit
          alen := ks.alen + 1#32
          clOff := ks.clOff.set ks.nc.toNat ks.alen
          clSz := ks.clSz.set ks.nc.toNat 1#32
          nc := ks.nc + 1#32
          ticks := ks.ticks
          units := ks.units.set nu.toNat ks.nc
          hdrTail := ks.hdrTail.set 4 (nu + 1#32) }
      else
        { ks with
          arena := ks.arena.set ks.alen.toNat lit
          alen := ks.alen + 1#32
          clOff := ks.clOff.set ks.nc.toNat ks.alen
          clSz := ks.clSz.set ks.nc.toNat 1#32
          nc := ks.nc + 1#32
          ticks := ks.ticks }) with arena := ar } := by
    dsimp only [stF, st1]; split <;> rfl
  have har_len0 : ar.length = (ks.arena.set ks.alen.toNat lit).length := by
    rw [har_len, List.length_set, hsh.arena_len]
  have har_agree : ∀ j < (ks.alen + 1#32).toNat,
      ar[j]? = (ks.arena.set ks.alen.toNat lit)[j]? := fun j hj => by
    rw [hal1] at hj
    by_cases hja : j = ks.alen.toNat
    · subst hja; rw [har_new, List.getElem?_set_self (by rw [hsh.arena_len]; exact hfit)]
    · rw [List.getElem?_set_ne (Ne.symm hja)]; exact har_old j (by omega)
  rw [hstF_eq]
  refine ⟨kittenInv_arena_above hinv0 ?_ ?_, ?_⟩
  · dsimp only [nu]; split <;> exact har_len0
  · dsimp only [nu]; split <;> exact har_agree
  · exact kittenTrailSynced_cast hsync0 (h_va := rfl) (h_tr := rfl) (h_te := rfl)

/-- Compaction step for a kept clause of size `≥ 2` (via `kittenAddClause_ge2_preserves`). -/
public theorem kittenShrinkStep_ge2 {E : KittenSub} (hE : E.Valid) {P : (Nat → Bool) → Prop}
    {ks : KittenState} {ar lits : List (BitVec 32)} {sz : BitVec 32}
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hsz2 : 2 ≤ sz.toNat) (hsz_max : sz.toNat ≤ 16383)
    (hlen : lits.length = sz.toNat) (hfit : ks.alen.toNat + sz.toNat ≤ E.acap)
    (har_len : ar.length = E.acap) (har_old : ∀ j < ks.alen.toNat, ar[j]? = ks.arena[j]?)
    (har_new : ∀ j < sz.toNat, ar[ks.alen.toNat + j]? = lits[j]?)
    (hlits : ∀ j < sz.toNat, (lits[j]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hent : kittenSemEntails P (lits.map BitVec.toNat)) :
    let stM : KittenState :=
      { ks with
        arena := ar, alen := ks.alen + sz,
        clOff := ks.clOff.set ks.nc.toNat ks.alen, clSz := ks.clSz.set ks.nc.toNat sz,
        nc := ks.nc + 1#32 }
    let ks' := kittenWatchStep stM ks.nc (lits[0]'(by omega)) (lits[1]'(by omega))
    KittenInv E.cap P ks' ∧ KittenTrailSynced ks' ∧ ks'.lvl = ks.lvl ∧ ks'.nv = ks.nv ∧
    ks'.nassump = ks.nassump := by
  have hent' : kittenSemEntails P ((lits.take sz.toNat).map BitVec.toNat) := by
    rwa [List.take_of_length_le (by omega)]
  have h := kittenAddClause_ge2_preserves hE hinv hmv hsync hnc_lt hsz2 hsz_max (by omega)
    hfit har_len har_old har_new hlits hent'
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
