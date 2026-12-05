/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Logic.Arith

/-!
# Shared Conflict-Analysis (`KittenAnaInv` / `k1AnaLit` / `k1AnaPrefix`) Lemmas
  (`Proofs.Kitten.K1Ana`)

Pure `FullMem`-free conflict-analysis helpers for `kitten_analyze_clause` and legacy
`WpAnalyze0`/`WpAnalyze` shim re-exports (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Pure `KittenAnaInv` / Resolvent / Queue Helpers -/

public theorem k1a_ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

public theorem k1a_ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

public theorem k1a_fl_or2_and2_nz (x : BitVec 32) : ((x ||| 2#32) &&& 2#32) ≠ 0#32 := by
  intro h; exact absurd (congrArg (·.getLsbD 1) h) (by simp)

public theorem k1a_fl_andnot2_and2_zero (x : BitVec 32) :
    ((x &&& ~~~2#32) &&& 2#32) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  cases (BitVec.getLsbD (2#32) i) <;> simp

public theorem k1a_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  rcases k1_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

public theorem k1a_setQueue_preserves_inv {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    {qf ql qs qst : BitVec 32} {qp qn qsa : List (BitVec 32)}
    (hqp : qp.length = E.effV) (hqn : qn.length = E.effV) (hqsa : qsa.length = E.effV) :
    let ks' : KittenState :=
      { ks with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                qprev := qp, qnext := qn, qstampArr := qsa }
    KittenInv E.cap P ks' :=
  kittenInv_of_sub hE
    { kittenInv_shapes_at hE hinv hmv with
      qprev_len := hqp, qnext_len := hqn, qstampArr_len := hqsa }
    (kittenClausesOk_cast (kittenInv_clauses_at hE hinv hmv))
    hinv.watches (kittenBaseAssignOk_cast hinv.assign) hinv.reasons

public theorem k1a_filter_length_flip_one {α : Type} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l) {P Q : α → Bool}
    (hP : P a = false) (hQ : Q a = true) (hother : ∀ x ∈ l, x ≠ a → Q x = P x) :
    (l.filter Q).length = (l.filter P).length + 1 := by
  induction l with
  | nil => cases ha
  | cons x tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_tl⟩
    rcases List.mem_cons.mp ha with rfl | ha_tl
    · have heq : tl.filter Q = tl.filter P := List.filter_congr fun y hy =>
        hother y (List.mem_cons_of_mem _ hy) (fun heq => hx_not (heq ▸ hy))
      simp only [List.filter_cons, hP, hQ, heq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    · have hqx : Q x = P x := hother x List.mem_cons_self (fun heq => hx_not (heq ▸ ha_tl))
      have hrec := ih hnd_tl ha_tl (fun y hy => hother y (List.mem_cons_of_mem _ hy))
      simp only [List.filter_cons, hqx]; cases P x <;> simp [hrec]

public theorem k1a_filterMap_congr {α β : Type} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

public theorem k1a_mem_resolvent_iff {ks : KittenState} {idx l : Nat} :
    l ∈ kittenResolventLits ks idx ↔
      (∃ j < idx, (ks.trl[j]?.getD 0#32).toNat = l ^^^ 1 ∧
        ks.lvlArr[(l ^^^ 1) / 2]?.getD 0#32 = ks.lvl ∧
        (ks.flags[(l ^^^ 1) / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) ∨
      (∃ i, 1 ≤ i ∧ i < min ks.nkl.toNat ks.kl.length ∧ (ks.kl[i]?.getD 0#32).toNat = l) := by
  unfold kittenResolventLits; rw [List.mem_append, List.mem_filterMap, List.mem_map]
  constructor
  · rintro (⟨j, hj, hif⟩ | ⟨b, hb, rfl⟩)
    · left; rw [List.mem_range] at hj; dsimp only at hif; split at hif
      · rename_i hc; simp only [Option.some.injEq] at hif
        have hx : (ks.trl[j]?.getD 0#32).toNat = l ^^^ 1 := by rw [← hif, k1_nat_xor1_xor1]
        exact ⟨j, hj, hx, hx ▸ hc.1, hx ▸ hc.2⟩
      · cases hif
    · right; rw [List.mem_iff_getElem] at hb; obtain ⟨k, hk, rfl⟩ := hb
      have hk' : k + 1 < min ks.nkl.toNat ks.kl.length := by
        simp [List.length_take] at hk; omega
      refine ⟨k + 1, by omega, hk', ?_⟩
      simp [List.getElem_take, List.getElem?_eq_getElem (by omega : k + 1 < ks.kl.length)]
  · rintro (⟨j, hj, htrl, hlvl, hfl⟩ | ⟨i, hi1, hi2, rfl⟩)
    · left; refine ⟨j, List.mem_range.mpr hj, ?_⟩
      simp only [htrl, hlvl, hfl, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
        k1_nat_xor1_xor1]
    · right; have hi_lt : i < ks.kl.length := by omega
      refine ⟨ks.kl[i]'hi_lt, ?_, by simp [List.getElem?_eq_getElem hi_lt]⟩
      rw [List.mem_iff_getElem]; refine ⟨i - 1, by simp [List.length_take]; omega, ?_⟩
      simp only [List.getElem_drop, List.getElem_take, show 1 + (i - 1) = i by omega]

public theorem kittenAnaPreserved_refl (ks : KittenState) : KittenAnaPreserved ks ks :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

public theorem kittenAnaPreserved_frame (ks : KittenState) {fl an na op kl nk} :
    KittenAnaPreserved ks
      { ks with flags := fl, ana := an, nana := na, openCnt := op, kl := kl, nkl := nk } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

public theorem kittenAnaPreserved_frame_ar (ks : KittenState) {fl an na op kl nk ar ht}
    (har : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) :
    KittenAnaPreserved ks
      { ks with
        flags := fl, ana := an, nana := na, openCnt := op, kl := kl, nkl := nk,
        arena := ar, hdrTail := ht } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, har⟩

public theorem kittenAnaPreserved_trans {ks1 ks2 ks3 : KittenState}
    (h12 : KittenAnaPreserved ks1 ks2) (h23 : KittenAnaPreserved ks2 ks3) :
    KittenAnaPreserved ks1 ks3 :=
  ⟨h23.nv.trans h12.nv, h23.nc.trans h12.nc, h23.lvl.trans h12.lvl, h23.prop.trans h12.prop,
   h23.trl_end.trans h12.trl_end, h23.unass.trans h12.unass, h23.incons.trans h12.incons,
   Nat.le_trans h12.alen_ge h23.alen_ge, h23.acap.trans h12.acap, h23.nassump.trans h12.nassump,
   h23.status.trans h12.status, h23.max_v.trans h12.max_v, h23.max_orig.trans h12.max_orig,
   h23.max_cl.trans h12.max_cl, h23.neq.trans h12.neq, h23.lvlArr.trans h12.lvlArr,
   h23.rsn.trans h12.rsn, h23.trl.trans h12.trl, h23.vals.trans h12.vals,
   h23.assump.trans h12.assump, h23.whead.trans h12.whead, h23.wnext.trans h12.wnext,
   h23.wblit.trans h12.wblit, h23.clOff.trans h12.clOff, h23.clSz.trans h12.clSz,
   h23.wtail.trans h12.wtail, h23.units.trans h12.units,
   fun i hi => (h23.arena_prefix i (Nat.lt_of_lt_of_le hi h12.alen_ge)).trans
     (h12.arena_prefix i hi)⟩

public theorem k1a_clauseLits_eq_of_arena_prefix {ks st : KittenState} {cid : Nat}
    (hco : st.clOff = ks.clOff) (hcs : st.clSz = ks.clSz)
    (har : ∀ i < ks.alen.toNat, st.arena[i]? = ks.arena[i]?)
    (hbd_st : kittenClauseOff ks cid + kittenClauseSize ks cid ≤ st.arena.length)
    (hbd_ks : kittenClauseOff ks cid + kittenClauseSize ks cid ≤ ks.arena.length)
    (hal : kittenClauseOff ks cid + kittenClauseSize ks cid ≤ ks.alen.toNat) :
    kittenClauseLits st cid = kittenClauseLits ks cid := by
  unfold kittenClauseLits kittenClauseOff kittenClauseSize
  rw [hco, hcs]
  apply congrArg (List.map BitVec.toNat)
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    have h1 : (ks.clOff[cid]?.getD 0#32).toNat + ((ks.clSz[cid]?.getD 0#32) &&& 0x3FFF#32).toNat ≤
        st.arena.length := hbd_st
    have h2 : (ks.clOff[cid]?.getD 0#32).toNat + ((ks.clSz[cid]?.getD 0#32) &&& 0x3FFF#32).toNat ≤
        ks.arena.length := hbd_ks
    omega
  · intro j hj1 hj2
    simp only [List.length_take, List.length_drop] at hj1
    simp only [List.getElem_take, List.getElem_drop]
    have hj_sz : j < ((ks.clSz[cid]?.getD 0#32) &&& 0x3FFF#32).toNat := by omega
    unfold kittenClauseOff kittenClauseSize at hal hbd_st hbd_ks
    have hj_lt : (ks.clOff[cid]?.getD 0#32).toNat + j < ks.alen.toNat := by omega
    have h_st_len : (ks.clOff[cid]?.getD 0#32).toNat + j < st.arena.length := by omega
    have h_ks_len : (ks.clOff[cid]?.getD 0#32).toNat + j < ks.arena.length := by omega
    have harj := har ((ks.clOff[cid]?.getD 0#32).toNat + j) hj_lt
    rw [List.getElem?_eq_getElem h_st_len, List.getElem?_eq_getElem h_ks_len] at harj
    exact Option.some.inj harj

public theorem k1a_inv_of_ana_clean {E : KittenSub} {P : (Nat → Bool) → Prop} {ks st : KittenState}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hsh : st.ShapesOk E) (hp : KittenAnaPreserved ks st)
    (halen : st.alen.toNat ≤ E.acap)
    (hnkl : st.nkl.toNat ≤ E.effV) (hnana : st.nana.toNat ≤ E.effV)
    (hfl : ∀ v < st.nv.toNat, (st.flags[v]?.getD 0#32 &&& 2#32) = 0#32)
    (hnunits : (st.hdrTail[4]?.getD 0#32).toNat ≤ E.effV)
    (hunits : ∀ i < (st.hdrTail[4]?.getD 0#32).toNat,
      (st.units[i]?.getD 0#32).toNat < st.nc.toNat ∧
      kittenClauseSize st (st.units[i]?.getD 0#32).toNat = 1)
    (hfail : st.hdrTail[1]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (st.hdrTail[1]?.getD 0#32).toNat < st.nc.toNat) :
    KittenInv E.cap P st ∧ KittenTrailSynced st := by
  have hc := kittenInv_clauses_at hE hinv hmv
  have hsh_ks := kittenInv_shapes_at hE hinv hmv
  have hcl_lits : ∀ cid < ks.nc.toNat, kittenClauseLits st cid = kittenClauseLits ks cid := by
    intro cid hcid
    have hwf := hc.cl_wf cid hcid
    exact k1a_clauseLits_eq_of_arena_prefix hp.clOff hp.clSz hp.arena_prefix
      (by rw [hsh.arena_len]; exact Nat.le_trans (Nat.le_trans hwf.1 hp.alen_ge) halen)
      (by rw [hsh_ks.arena_len]; exact Nat.le_trans hwf.1 hc.alen_le)
      hwf.1
  have hcl : KittenClausesOk E P st :=
    ⟨hp.acap.trans hc.acap_eq, hp.max_v.trans hc.max_v_eq, hp.max_orig.trans hc.max_orig_eq,
     hp.max_cl.trans hc.max_cl_eq, hp.nv ▸ hc.nv_le, hp.nc ▸ hc.nc_le,
     halen,
     hp.nassump ▸ hc.nassump_le, hnkl, hnana, hnunits,
     fun cid hcid => by
       rw [hp.nc] at hcid
       have hwf := hc.cl_wf cid hcid
       have hle : kittenClauseOff st cid + kittenClauseSize st cid ≤ st.alen.toNat := by
         simp only [kittenClauseOff, kittenClauseSize, hp.clOff, hp.clSz]
         exact Nat.le_trans hwf.1 hp.alen_ge
       refine ⟨hle, ?_, ?_, ?_, ?_⟩
       · rw [hp.nv, hcl_lits cid hcid]; exact hwf.2.1
       · rw [hcl_lits cid hcid]; exact hwf.2.2.1
       · simp only [hp.clSz]; exact hwf.2.2.2.1
       · intro hln
         simp only [hp.clSz] at hln ⊢
         have hln' := hwf.2.2.2.2 hln
         simp only [kittenClauseOff, kittenClauseSize, hp.clOff, hp.clSz] at hln' ⊢
         refine ⟨hln'.1, hln'.2.1, fun j hj => ?_⟩
         have hj_lt : (ks.clOff[cid]?.getD 0#32).toNat -
             (ks.clSz[cid]?.getD 0#32 >>> 16).toNat + j < ks.alen.toNat := by
           have : kittenClauseOff ks cid + kittenClauseSize ks cid ≤ ks.alen.toNat := hwf.1
           unfold kittenClauseOff at this
           have := hln'.1
           omega
         rw [hp.arena_prefix _ hj_lt]
         exact hln'.2.2 j hj,
     fun c1 c2 hlt hcid => by
       rw [hp.nc] at hcid
       simp only [kittenClauseSize, kittenClauseOff, hp.clOff, hp.clSz]
       exact hc.cl_mono c1 c2 hlt hcid,
     hunits, hfail, hp.incons ▸ hc.incons_ok,
     fun i hi => by rw [hp.nassump] at hi; rw [hp.assump, hp.nv]; exact hc.assump_ok i hi,
     hfl⟩
  have hba := kittenBaseAssignOk_cast hinv.assign hp.nv hp.trl_end hp.prop hp.unass hp.vals hp.trl
    hp.lvl hp.lvlArr hp.rsn
  have hw : KittenWatchesOk st := by
    obtain ⟨ch, ws, h1, h2, hws, h3, h4⟩ := hinv.watches
    refine ⟨ch, ws, by rw [hp.nv]; exact h1, h2, by rw [hp.nc]; exact hws,
      fun l hl => by rw [hp.wnext, hp.whead, hp.wtail]; exact h3 l (by rwa [← hp.nv]),
      fun l hl w hw => by
        rw [hp.nv] at hl
        have hb := h4 l hl w hw
        have hw_cid : (w / 2) < ks.nc.toNat := by have := hb.1; omega
        have hwf := hc.cl_wf (w / 2) hw_cid
        have hal : kittenClauseOff ks (w / 2) + kittenClauseSize ks (w / 2) ≤ ks.alen.toNat := hwf.1
        have hws_cid := hws (w / 2) hw_cid
        have hws_lt : ws w < 2 := by
          rcases Nat.mod_two_eq_zero_or_one w with hm0 | hm1
          · rw [show w = 2 * (w / 2) by omega]; omega
          · rw [show w = 2 * (w / 2) + 1 by omega]; omega
        have hmod_lt : kittenClauseOff ks (w / 2) + ws w < ks.alen.toNat := by
          have := hb.2.1; unfold kittenClauseOff at hal; omega
        have har_w := hp.arena_prefix (kittenClauseOff ks (w / 2) + ws w) hmod_lt
        have har_x := hp.arena_prefix (kittenClauseOff ks (w / 2) + (ws w ^^^ 1)) (by
          have := hb.2.1; unfold kittenClauseOff at hal
          rcases (show ws w = 0 ∨ ws w = 1 by omega) with h | h <;> simp [h] <;> omega)
        simp only [kittenClauseOff, kittenClauseSize, hp.nc, hp.nv, hp.wblit,
          hp.clSz, hp.clOff] at *
        rw [hcl_lits (w / 2) hw_cid, har_w, har_x]
        exact hb⟩
  have hrsn : KittenReasonOk st := fun i hi => by
    rw [hp.trl_end] at hi
    have hr := hinv.reasons i hi
    rcases hr with hr | ⟨hlt, hmem⟩
    · left; simpa only [hp.trl, hp.rsn] using hr
    · right; rw [hp.trl, hp.rsn]
      refine ⟨by rw [hp.nc]; exact hlt, ?_⟩
      rw [hcl_lits _ hlt]; exact hmem
  exact ⟨kittenInv_of_sub hE hsh hcl hw hba hrsn,
    kittenTrailSynced_cast hsync hp.trl_end hp.trl hp.vals⟩

/-! ## 2. Pure `k1AnaLit` / `k1AnaPrefix` Transition & Invariant Preservation -/

@[expose] public def k1AnaPrologue (E : KittenSub) (ks : KittenState)
    (cid : BitVec 32) : KittenState :=
  let na := ks.hdrTail[3]?.getD 0#32
  if ks.alen.toNat + na.toNat < E.acap then
    { ks with
      arena := ks.arena.set (ks.alen.toNat + na.toNat) cid
      hdrTail := ks.hdrTail.set 3 (na + 1#32) }
  else ks

@[expose] public def k1AnaLit (E : KittenSub) (skip : BitVec 32) (ks : KittenState)
    (l : BitVec 32) : KittenState :=
  let v := (l >>> 1).toNat
  let vlvl := ks.lvlArr[v]?.getD 0#32
  let fl := ks.flags[v]?.getD 0#32
  if l >>> 1 = skip then ks
  else if (fl &&& 2#32) = 0#32 then
    let ks1 : KittenState := { ks with flags := ks.flags.set v (fl ||| 2#32) }
    let ks2 : KittenState := if ks1.nana.toNat < E.effV then
      { ks1 with ana := ks1.ana.set ks1.nana.toNat (l >>> 1), nana := ks1.nana + 1#32 }
      else ks1
    if vlvl = ks.lvl then { ks2 with openCnt := ks2.openCnt + 1#32 }
    else
      let ks3 : KittenState := if ks2.nkl.toNat < E.effV then
        { ks2 with kl := ks2.kl.set ks2.nkl.toNat l, nkl := ks2.nkl + 1#32 }
        else ks2
      if vlvl = 0#32 then
        let r0 := ks3.rsn[v]?.getD 0#32
        let na := ks3.hdrTail[3]?.getD 0#32
        if r0 ≠ 0xFFFFFFFF#32 ∧ ks3.alen.toNat + na.toNat < E.acap then
          { ks3 with
            arena := ks3.arena.set (ks3.alen.toNat + na.toNat) r0
            hdrTail := ks3.hdrTail.set 3 (na + 1#32) }
        else ks3
      else ks3
  else ks

@[expose] public def k1AnaPrefix (E : KittenSub) (skip : BitVec 32) (ks0 : KittenState)
    (off : Nat) : Nat → KittenState
  | 0 => ks0
  | n + 1 =>
    let st := k1AnaPrefix E skip ks0 off n
    k1AnaLit E skip st (st.arena[off + n]?.getD 0#32)

private theorem k1_ana_nodup_subset_length {n : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  induction n with
  | zero =>
    intro xs _ hlt; cases xs with
    | nil => simp
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (by omega)
  | succ k ih =>
    intro xs hnd hlt
    by_cases hmem : k ∈ xs
    · have hnd' := hnd.erase k
      have hlt' : ∀ x ∈ xs.erase k, x < k := fun x hx => by
        have hne : x ≠ k := fun h => by subst h; exact List.Nodup.not_mem_erase hnd hx
        have := hlt x (List.mem_of_mem_erase hx); omega
      have hle := ih hnd' hlt'
      have hlen := List.length_erase_of_mem hmem
      omega
    · have hle := ih hnd (fun x hx => by
        have := hlt x hx; have : x ≠ k := fun h => hmem (h ▸ hx); omega)
      omega

private theorem k1Ana_ant_push_ok {E : KittenSub} {ks : KittenState} {ante : BitVec 32}
    (hE : E.Valid) (hsh : ks.ShapesOk E)
    (hal_na : ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat < E.acap)
    (hante : ante.toNat < ks.nc.toNat)
    (hant_old : ∀ j < (ks.hdrTail[3]?.getD 0#32).toNat,
      (ks.arena[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) :
    let na := ks.hdrTail[3]?.getD 0#32
    let ar' := ks.arena.set (ks.alen.toNat + na.toNat) ante
    let ht' := ks.hdrTail.set 3 (na + 1#32)
    (na + 1#32).toNat = na.toNat + 1 ∧
    ar'.length = E.acap ∧ ht'.length = 7 ∧
    ht'[1]? = ks.hdrTail[1]? ∧ ht'[4]? = ks.hdrTail[4]? ∧
    ks.alen.toNat + (ht'[3]?.getD 0#32).toNat ≤ E.acap ∧
    (∀ j < (ht'[3]?.getD 0#32).toNat, (ar'[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) ∧
    (∀ i < ks.alen.toNat, ar'[i]? = ks.arena[i]?) := by
  intro na ar' ht'
  have har_len : ks.alen.toNat + na.toNat < ks.arena.length := by rw [hsh.arena_len]; exact hal_na
  have hac := kittenSub_acap_bounds hE
  have hna1 : (na + 1#32).toNat = na.toNat + 1 := by
    unfold LeanQbe.T.Examples.Kissat.Ref.dimacsBound at hac
    dsimp only [na] at hal_na ⊢
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hht_len : 3 < ks.hdrTail.length := by rw [hsh.hdrTail_len]; decide
  have hht3 : ht'[3]?.getD 0#32 = na + 1#32 := by
    rw [List.getElem?_set_self hht_len, Option.getD_some]
  refine ⟨hna1, by simp [ar', hsh.arena_len], by simp [ht', hsh.hdrTail_len],
    List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
    by dsimp only [na] at hal_na hna1 ⊢; rw [hht3, hna1]; omega,
    fun j hj => ?_, fun i hi => List.getElem?_set_ne (by omega)⟩
  · have hna1' : (na + 1#32).toNat = na.toNat + 1 := hna1
    rw [hht3, hna1'] at hj
    by_cases hje' : j = na.toNat
    · subst hje'; rw [List.getElem?_set_self har_len, Option.getD_some]; exact hante
    · have hne : ks.alen.toNat + na.toNat ≠ ks.alen.toNat + j := by omega
      dsimp only [ar']; rw [List.getElem?_set_ne hne]
      exact hant_old j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje')

private theorem k1AnaLit_shape_diff (E : KittenSub) (skip : BitVec 32) (ks : KittenState)
    (l : BitVec 32) :
    ∃ fl an na op kl nk ar ht, k1AnaLit E skip ks l =
      { ks with
        flags := fl, ana := an, nana := na, openCnt := op, kl := kl, nkl := nk,
        arena := ar, hdrTail := ht } ∧
      (∀ v, v ≠ (l >>> 1).toNat → fl[v]? = ks.flags[v]?) ∧
      (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) ∧
      ar.length = ks.arena.length ∧ ht.length = ks.hdrTail.length ∧
      ht[1]? = ks.hdrTail[1]? ∧ ht[4]? = ks.hdrTail[4]? := by
  have hself : ∃ fl an na op kl nk ar ht, ks =
      { ks with
        flags := fl, ana := an, nana := na, openCnt := op, kl := kl, nkl := nk,
        arena := ar, hdrTail := ht } ∧
      (∀ v, v ≠ (l >>> 1).toNat → fl[v]? = ks.flags[v]?) ∧
      (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) ∧
      ar.length = ks.arena.length ∧ ht.length = ks.hdrTail.length ∧
      ht[1]? = ks.hdrTail[1]? ∧ ht[4]? = ks.hdrTail[4]? :=
    ⟨ks.flags, ks.ana, ks.nana, ks.openCnt, ks.kl, ks.nkl, ks.arena, ks.hdrTail,
      by cases ks; rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  unfold k1AnaLit; dsimp only
  by_cases h1 : l >>> 1 = skip
  · rw [k1a_ite_t h1]; exact hself
  rw [k1a_ite_f h1]
  by_cases h3 : (ks.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
  · rw [k1a_ite_t h3]
    let ks1 : KittenState := { ks with flags :=
      (ks.flags.set (l >>> 1).toNat (ks.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32)) }
    by_cases ha : ks1.nana.toNat < E.effV <;>
    · (first | rw [k1a_ite_t ha] | rw [k1a_ite_f ha])
      dsimp only
      by_cases ht : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = ks.lvl
      · rw [k1a_ite_t ht]
        exact ⟨_, _, _, _, _, _, _, _, rfl, fun v hv => List.getElem?_set_ne hv.symm,
          fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      · rw [k1a_ite_f ht]
        by_cases hk : ks.nkl.toNat < E.effV <;>
        · (first | rw [k1a_ite_t hk] | rw [k1a_ite_f hk])
          dsimp only
          by_cases hv0 : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32
          · rw [k1a_ite_t hv0]
            by_cases hant :
                ks.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat < E.acap
            · rw [k1a_ite_t hant]
              exact ⟨_, _, _, _, _, _, _, _, rfl, fun v hv => List.getElem?_set_ne hv.symm,
                fun i hi => List.getElem?_set_ne (by omega), List.length_set, List.length_set,
                List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)⟩
            · rw [k1a_ite_f hant]
              exact ⟨_, _, _, _, _, _, _, _, rfl, fun v hv => List.getElem?_set_ne hv.symm,
                fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
          · rw [k1a_ite_f hv0]
            exact ⟨_, _, _, _, _, _, _, _, rfl, fun v hv => List.getElem?_set_ne hv.symm,
              fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  · rw [k1a_ite_f h3]; exact hself

public theorem k1AnaPrologue_frame (E : KittenSub) (ks : KittenState) (cid : BitVec 32) :
    ∃ ar ht, k1AnaPrologue E ks cid = { ks with arena := ar, hdrTail := ht } ∧
      (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) := by
  unfold k1AnaPrologue; dsimp only; split
  · exact ⟨_, _, rfl, fun i hi => List.getElem?_set_ne (by omega)⟩
  · exact ⟨ks.arena, ks.hdrTail, by cases ks; rfl, fun _ _ => rfl⟩

public theorem k1AnaPrologue_tailEq (E : KittenSub) (ks : KittenState) (cid : BitVec 32) :
    kittenTailEq E.cap ks (k1AnaPrologue E ks cid) := by
  obtain ⟨ar, ht, heq, _⟩ := k1AnaPrologue_frame E ks cid
  rw [heq]; exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem k1AnaPrologue_preserves {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {idx : Nat} {cid : BitVec 32} (hE : E.Valid)
    (hinv : KittenAnaInv E P ks idx) (hcid : cid.toNat < ks.nc.toNat) :
    let ks0 := k1AnaPrologue E ks cid
    KittenAnaInv E P ks0 idx ∧ KittenAnaPreserved ks ks0 ∧ kittenTailEq E.cap ks ks0 ∧
    (∀ v < ks.nv.toNat, (ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (ks0.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
    (∀ x ∈ kittenResolventLits ks idx, x ∈ kittenResolventLits ks0 idx) := by
  dsimp only; unfold k1AnaPrologue; dsimp only
  have hsh := hinv.shapes
  by_cases hal_na : ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat < E.acap
  · rw [k1a_ite_t hal_na]
    obtain ⟨_, har_len, hht_len, hht1, hht4, hnant', hant', har_pre⟩ :=
      k1Ana_ant_push_ok hE hsh hal_na hcid hinv.ant_ok
    let ks0' : KittenState :=
      { ks with
        arena := ks.arena.set (ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat) cid
        hdrTail := ks.hdrTail.set 3 ((ks.hdrTail[3]?.getD 0#32) + 1#32) }
    have hsh' : ks0'.ShapesOk E := { hsh with arena_len := har_len, hdrTail_len := hht_len }
    have hcl_lits : ∀ c < ks.nc.toNat, kittenClauseLits ks0' c = kittenClauseLits ks c := by
      intro c hc
      have hwf := hinv.cl_wf c hc
      exact k1a_clauseLits_eq_of_arena_prefix rfl rfl har_pre
        (by rw [har_len]; exact Nat.le_trans hwf.1 hinv.alen_le)
        (by rw [hsh.arena_len]; exact Nat.le_trans hwf.1 hinv.alen_le) hwf.1
    have hinv' : KittenAnaInv E P ks0' idx := by
      refine ⟨hsh', hinv.acap_eq, hinv.max_v_eq, hinv.max_orig_eq, hinv.max_cl_eq, hinv.nv_le,
        hinv.nc_le, hinv.alen_le, hinv.nassump_le,
        by change (ks0'.hdrTail[4]?.getD 0#32).toNat ≤ E.effV
           rw [show ks0'.hdrTail[4]? = _ from hht4]; exact hinv.nunits_le,
        hinv.lvl_pos, hinv.idx_le, fun c hc => ?_, hinv.cl_mono,
        fun i hi => by
          have hi' : i < (ks.hdrTail[4]?.getD 0#32).toNat := by
            change i < (ks0'.hdrTail[4]?.getD 0#32).toNat at hi
            rwa [show ks0'.hdrTail[4]? = _ from hht4] at hi
          exact hinv.units_ok i hi',
        by change ks0'.hdrTail[1]?.getD _ = _ ∨ _
           rw [show ks0'.hdrTail[1]? = _ from hht1]; exact hinv.fail_cid_ok,
        hinv.incons_ok, hinv.assump_ok, ?_, kittenBaseAssignOk_cast hinv.assign, hinv.synced, ?_,
        hinv.nkl_pos, hinv.nkl_le, hinv.nana_le, hinv.ana_nodup, hinv.ana_lt, hinv.flags_seen,
        hinv.kl_nonTop, hinv.kl_injective, hinv.kl_nodup, hinv.open_eq, hinv.seen_in_trl,
        hnant', hant'⟩
      · have hwf := hinv.cl_wf c hc
        refine ⟨hwf.1, by rw [hcl_lits c hc]; exact hwf.2.1,
          by rw [hcl_lits c hc]; exact hwf.2.2.1, hwf.2.2.2.1, fun hln => ?_⟩
        have hln' := hwf.2.2.2.2 hln
        refine ⟨hln'.1, hln'.2.1, fun j hj => ?_⟩
        change j < (ks.clSz[c]?.getD 0#32 >>> 16).toNat at hj
        have hj_lt : kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j <
            ks.alen.toNat := by
          have := hwf.1; have := hln'.1; omega
        change (ks0'.arena[kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j]?.getD
          0#32).toNat < c
        rw [show ks0'.arena[kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j]? =
          ks.arena[kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j]? from
            har_pre _ hj_lt]
        exact hln'.2.2 j hj
      · obtain ⟨ch, ws, h1, h2, hws, h3, h4⟩ := hinv.watches
        refine ⟨ch, ws, h1, h2, hws, h3, fun l hl w hw => ?_⟩
        have hb := h4 l hl w hw; have hw_cid : w / 2 < ks.nc.toNat := by have := hb.1; omega
        have hwf := hinv.cl_wf (w / 2) hw_cid; have hal := hwf.1
        have hws_cid := hws (w / 2) hw_cid
        have hws_lt : ws w < 2 := by
          rcases Nat.mod_two_eq_zero_or_one w with hm0 | hm1
          · rw [show w = 2 * (w / 2) by omega]; omega
          · rw [show w = 2 * (w / 2) + 1 by omega]; omega
        have hmod_lt : kittenClauseOff ks (w / 2) + ws w < ks.alen.toNat := by
          have := hb.2.1; unfold kittenClauseOff at hal; omega
        have har_w := har_pre (kittenClauseOff ks (w / 2) + ws w) hmod_lt
        have har_x := har_pre (kittenClauseOff ks (w / 2) + (ws w ^^^ 1)) (by
          have := hb.2.1; unfold kittenClauseOff at hal
          rcases (show ws w = 0 ∨ ws w = 1 by omega) with h | h <;> simp [h] <;> omega)
        rw [show kittenClauseOff ks0' (w / 2) = kittenClauseOff ks (w / 2) from rfl,
          show kittenClauseSize ks0' (w / 2) = kittenClauseSize ks (w / 2) from rfl,
          hcl_lits (w / 2) hw_cid,
          show ks0'.arena[kittenClauseOff ks (w / 2) + ws w]? =
            ks.arena[kittenClauseOff ks (w / 2) + ws w]? from har_w,
          show ks0'.arena[kittenClauseOff ks (w / 2) + (ws w ^^^ 1)]? =
            ks.arena[kittenClauseOff ks (w / 2) + (ws w ^^^ 1)]? from har_x]
        exact hb
      · intro i hi; rcases hinv.reasons i hi with hr | ⟨hlt, hmem⟩
        · exact Or.inl hr
        · right; refine ⟨hlt, ?_⟩; rw [hcl_lits _ hlt]; exact hmem
    refine ⟨hinv', kittenAnaPreserved_frame_ar ks har_pre,
      ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      fun _ _ h => h, fun _ h => h⟩
  · rw [k1a_ite_f hal_na]
    exact ⟨hinv, kittenAnaPreserved_refl ks, kittenTailEq_refl E.cap ks,
      fun _ _ h => h, fun _ h => h⟩

public theorem k1AnaLit_frame (E : KittenSub) (skip : BitVec 32) (ks : KittenState)
    (l : BitVec 32) :
    ∃ fl an na op kl nk ar ht, k1AnaLit E skip ks l =
      { ks with
        flags := fl, ana := an, nana := na, openCnt := op, kl := kl, nkl := nk,
        arena := ar, hdrTail := ht } ∧
      (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) :=
  let ⟨fl, an, na, op, kl, nk, ar, ht, h, _, har, _⟩ := k1AnaLit_shape_diff E skip ks l
  ⟨fl, an, na, op, kl, nk, ar, ht, h, har⟩

public theorem k1AnaLit_tailEq (E : KittenSub) (skip : BitVec 32) (ks : KittenState)
    (l : BitVec 32) (hl : l.toNat < 2 * ks.nv.toNat) :
    kittenTailEq E.cap ks (k1AnaLit E skip ks l) := by
  obtain ⟨fl, an, na, op, kl, nk, ar, ht, heq, hfl, _⟩ := k1AnaLit_shape_diff E skip ks l
  rw [heq]; have := (k1_bv32_div2_lt hl).1
  exact ⟨rfl, rfl, fun v hv _ => ⟨rfl, rfl, hfl v (by omega), rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem k1AnaPrefix_frame (E : KittenSub) (skip : BitVec 32) (ks0 : KittenState)
    (off n : Nat) :
    ∃ fl an na op kl nk ar ht, k1AnaPrefix E skip ks0 off n =
      { ks0 with
        flags := fl, ana := an, nana := na, openCnt := op, kl := kl, nkl := nk,
        arena := ar, hdrTail := ht } ∧
      (∀ i < ks0.alen.toNat, ar[i]? = ks0.arena[i]?) := by
  induction n with
  | zero =>
    exact ⟨ks0.flags, ks0.ana, ks0.nana, ks0.openCnt, ks0.kl, ks0.nkl, ks0.arena, ks0.hdrTail,
      by cases ks0; rfl, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨_, _, _, _, _, _, ar1, ht1, h1, har1⟩ := ih; dsimp only [k1AnaPrefix]
    obtain ⟨fl2, an2, na2, op2, kl2, nk2, ar2, ht2, h2, har2⟩ := k1AnaLit_frame E skip _ _
    rw [h2, h1]
    exact ⟨fl2, an2, na2, op2, kl2, nk2, ar2, ht2, rfl, fun i hi => by
      have h2' := har2 i (by rw [h1]; exact hi)
      rw [h1] at h2'; exact h2'.trans (har1 i hi)⟩

private theorem k1a_resolvent_mono_of_fl {ks ks3 : KittenState} {idx : Nat}
    (hidx : idx ≤ ks.trl_end.toNat) (htrl_len : ks.trl_end.toNat ≤ ks.trl.length)
    (htrl_lt : ∀ l ∈ kittenTrailLits ks, l < 2 * ks.nv.toNat)
    (htrl_eq : ks3.trl = ks.trl) (hlv_eq : ks3.lvlArr = ks.lvlArr) (hlv : ks3.lvl = ks.lvl)
    (hfl_mono : ∀ v < ks.nv.toNat,
      (ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32 → (ks3.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hkl_sub : ∀ i, 1 ≤ i → i < min ks.nkl.toNat ks.kl.length →
      ∃ i', 1 ≤ i' ∧ i' < min ks3.nkl.toNat ks3.kl.length ∧ ks3.kl[i']? = ks.kl[i]?) :
    ∀ x ∈ kittenResolventLits ks idx, x ∈ kittenResolventLits ks3 idx := fun x hx => by
  rw [k1a_mem_resolvent_iff] at hx ⊢
  rcases hx with ⟨j, hj, htrl, hlvl, hfl⟩ | ⟨i, hi1, hi2, rfl⟩
  · left
    have hlt := htrl_lt _ (kitten_mem_trailLits_of_lt (Nat.lt_of_lt_of_le hj hidx) htrl_len)
    rw [htrl] at hlt
    exact ⟨j, hj, htrl_eq.symm ▸ htrl, hlv_eq.symm ▸ hlv.symm ▸ hlvl, hfl_mono _ (by omega) hfl⟩
  · right; obtain ⟨i', hi1', hi2', heq⟩ := hkl_sub i hi1 hi2
    exact ⟨i', hi1', hi2', by rw [heq]⟩

private theorem k1AnaLit_inv_of_ks2 {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {idx : Nat} {fl an kl ar ht : List (BitVec 32)} {op nk : BitVec 32}
    (hinv : KittenAnaInv E P ks idx)
    (hnana1 : (ks.nana + 1#32).toNat = ks.nana.toNat + 1)
    (hnana_lt_nv : ks.nana.toNat < ks.nv.toNat)
    (hana_nodup2 : ((an.take (ks.nana + 1#32).toNat).map BitVec.toNat).Nodup)
    (hana_lt2 : ∀ i < (ks.nana + 1#32).toNat, (an[i]?.getD 0#32).toNat < ks.nv.toNat)
    (hflags_seen2 : ∀ u < ks.nv.toNat, ((fl[u]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < (ks.nana + 1#32).toNat, (an[i]?.getD 0#32).toNat = u)
    (hseen_trl2 : ∀ u < ks.nv.toNat,
      (fl[u]?.getD 0#32 &&& 2#32) ≠ 0#32 → ks.lvlArr[u]?.getD 0#32 = ks.lvl →
      ∃ j < ks.trl_end.toNat, (ks.trl[j]?.getD 0#32).toNat / 2 = u)
    (har_pre : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?)
    (hht1 : ht[1]? = ks.hdrTail[1]?) (hht4 : ht[4]? = ks.hdrTail[4]?)
    (hnant2 : ks.alen.toNat + (ht[3]?.getD 0#32).toNat ≤ E.acap)
    (hant2 : ∀ j < (ht[3]?.getD 0#32).toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (hrest : let ks3 : KittenState :=
        { ks with flags := fl, ana := an, nana := ks.nana + 1#32, openCnt := op, kl := kl,
                  nkl := nk, arena := ar, hdrTail := ht }
      ks3.ShapesOk E ∧ 1 ≤ nk.toNat ∧ nk.toNat ≤ ks.nv.toNat ∧
      (∀ i, 1 ≤ i → i < nk.toNat →
        let x := (kl[i]?.getD 0#32).toNat
        x < 2 * ks.nv.toNat ∧ (fl[x / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
        (ks.lvlArr[x / 2]?.getD 0#32).toNat < ks.lvl.toNat ∧ ks.vals[x]? = some 2#8) ∧
      (∀ u < ks.nv.toNat, (fl[u]?.getD 0#32 &&& 2#32) ≠ 0#32 →
        (ks.lvlArr[u]?.getD 0#32).toNat < ks.lvl.toNat →
        ∃ i, 1 ≤ i ∧ i < nk.toNat ∧ (kl[i]?.getD 0#32).toNat / 2 = u) ∧
      (((kl.take nk.toNat).drop 1).map (fun x => x.toNat / 2)).Nodup ∧
      op.toNat = ((List.range idx).filter fun j =>
        let u := (ks.trl[j]?.getD 0#32).toNat / 2
        decide (ks.lvlArr[u]?.getD 0#32 = ks.lvl ∧ (fl[u]?.getD 0#32 &&& 2#32) ≠ 0#32)).length) :
    KittenAnaInv E P ({ ks with
        flags := fl, ana := an, nana := ks.nana + 1#32, openCnt := op, kl := kl, nkl := nk,
        arena := ar, hdrTail := ht })
      idx := by
  rcases hrest with ⟨hsh3, hnk1, hnk_le, hkl_nt, hkl_inj, hkl_nd, hop_eq⟩
  let ks3 : KittenState :=
    { ks with
      flags := fl, ana := an, nana := ks.nana + 1#32, openCnt := op, kl := kl, nkl := nk,
      arena := ar, hdrTail := ht }
  have hcl_lits : ∀ c < ks.nc.toNat, kittenClauseLits ks3 c = kittenClauseLits ks c := by
    intro c hc
    have hwf := hinv.cl_wf c hc
    exact k1a_clauseLits_eq_of_arena_prefix rfl rfl har_pre
      (by rw [hsh3.arena_len]; exact Nat.le_trans hwf.1 hinv.alen_le)
      (by rw [hinv.shapes.arena_len]; exact Nat.le_trans hwf.1 hinv.alen_le) hwf.1
  refine ⟨hsh3, hinv.acap_eq, hinv.max_v_eq, hinv.max_orig_eq, hinv.max_cl_eq, hinv.nv_le,
    hinv.nc_le, hinv.alen_le, hinv.nassump_le,
    by change (ks3.hdrTail[4]?.getD 0#32).toNat ≤ E.effV
       rw [show ks3.hdrTail[4]? = _ from hht4]; exact hinv.nunits_le,
    hinv.lvl_pos, hinv.idx_le, fun c hc => ?_, hinv.cl_mono,
    fun i hi => by
      have hi' : i < (ks.hdrTail[4]?.getD 0#32).toNat := by
        change i < (ks3.hdrTail[4]?.getD 0#32).toNat at hi
        rwa [show ks3.hdrTail[4]? = _ from hht4] at hi
      exact hinv.units_ok i hi',
    by change ks3.hdrTail[1]?.getD _ = _ ∨ _
       rw [show ks3.hdrTail[1]? = _ from hht1]; exact hinv.fail_cid_ok,
    hinv.incons_ok, hinv.assump_ok, ?_, kittenBaseAssignOk_cast hinv.assign, hinv.synced, ?_,
    hnk1, hnk_le, by change (ks.nana + 1#32).toNat ≤ ks.nv.toNat; rw [hnana1]; omega,
    hana_nodup2, hana_lt2, hflags_seen2, hkl_nt, hkl_inj, hkl_nd, hop_eq, hseen_trl2,
    hnant2, hant2⟩
  · have hwf := hinv.cl_wf c hc
    refine ⟨hwf.1, by rw [hcl_lits c hc]; exact hwf.2.1,
      by rw [hcl_lits c hc]; exact hwf.2.2.1, hwf.2.2.2.1, fun hln => ?_⟩
    have hln' := hwf.2.2.2.2 hln
    refine ⟨hln'.1, hln'.2.1, fun j hj => ?_⟩
    change j < (ks.clSz[c]?.getD 0#32 >>> 16).toNat at hj
    have hj_lt :
        kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j < ks.alen.toNat := by
      have := hwf.1; have := hln'.1; omega
    change (ks3.arena[kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j]?.getD
      0#32).toNat < c
    rw [show ks3.arena[kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j]? =
      ks.arena[kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j]? from
        har_pre _ hj_lt]
    exact hln'.2.2 j hj
  · obtain ⟨ch, ws, h1, h2, hws, h3, h4⟩ := hinv.watches
    refine ⟨ch, ws, h1, h2, hws, h3, fun l hl w hw => ?_⟩
    have hb := h4 l hl w hw; have hw_cid : w / 2 < ks.nc.toNat := by have := hb.1; omega
    have hwf := hinv.cl_wf (w / 2) hw_cid; have hal := hwf.1
    have hws_cid := hws (w / 2) hw_cid
    have hws_lt : ws w < 2 := by
      rcases Nat.mod_two_eq_zero_or_one w with hm0 | hm1
      · rw [show w = 2 * (w / 2) by omega]; omega
      · rw [show w = 2 * (w / 2) + 1 by omega]; omega
    have hmod_lt : kittenClauseOff ks (w / 2) + ws w < ks.alen.toNat := by
      have := hb.2.1; unfold kittenClauseOff at hal; omega
    have har_w := har_pre (kittenClauseOff ks (w / 2) + ws w) hmod_lt
    have har_x := har_pre (kittenClauseOff ks (w / 2) + (ws w ^^^ 1)) (by
      have := hb.2.1; unfold kittenClauseOff at hal
      rcases (show ws w = 0 ∨ ws w = 1 by omega) with h | h <;> simp [h] <;> omega)
    rw [show kittenClauseOff ks3 (w / 2) = kittenClauseOff ks (w / 2) from rfl,
      show kittenClauseSize ks3 (w / 2) = kittenClauseSize ks (w / 2) from rfl,
      hcl_lits (w / 2) hw_cid,
      show ks3.arena[kittenClauseOff ks (w / 2) + ws w]? =
        ks.arena[kittenClauseOff ks (w / 2) + ws w]? from har_w,
      show ks3.arena[kittenClauseOff ks (w / 2) + (ws w ^^^ 1)]? =
        ks.arena[kittenClauseOff ks (w / 2) + (ws w ^^^ 1)]? from har_x]
    exact hb
  · intro i hi; rcases hinv.reasons i hi with hr | ⟨hlt, hmem⟩
    · exact Or.inl hr
    · right; refine ⟨hlt, ?_⟩; rw [hcl_lits _ hlt]; exact hmem

public theorem k1AnaLit_preserves_anaInv {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {idx : Nat} {skip l : BitVec 32} (hE : E.Valid)
    (hinv : KittenAnaInv E P ks idx)
    (hvdec : ∃ v_dec < ks.nv.toNat, ks.lvlArr[v_dec]?.getD 0#32 = ks.lvl)
    (hl_lt : l.toNat < 2 * ks.nv.toNat)
    (hl_ok : l.toNat / 2 ≠ skip.toNat → ks.vals[l.toNat]? = some 2#8 ∧
      (ks.lvlArr[l.toNat / 2]?.getD 0#32 = ks.lvl →
        ∃ j < idx, (ks.trl[j]?.getD 0#32).toNat = l.toNat ^^^ 1)) :
    KittenAnaInv E P (k1AnaLit E skip ks l) idx ∧
    KittenAnaPreserved ks (k1AnaLit E skip ks l) ∧
    (∀ v < ks.nv.toNat, (ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      ((k1AnaLit E skip ks l).flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
    (∀ x ∈ kittenResolventLits ks idx, x ∈ kittenResolventLits (k1AnaLit E skip ks l) idx) := by
  have hm := kittenSub_effV_bounds hE; have hnv := hinv.nv_le; have hsh := hinv.shapes
  obtain ⟨hv_eq, hv_lt⟩ := k1_bv32_div2_lt hl_lt
  unfold k1AnaLit; dsimp only
  by_cases hskip : l >>> 1 = skip
  · rw [k1a_ite_t hskip]; exact ⟨hinv, kittenAnaPreserved_refl ks, fun _ _ h => h, fun _ h => h⟩
  rw [k1a_ite_f hskip]
  by_cases hfl0 : (ks.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
  · rw [k1a_ite_t hfl0]
    have hskip_ne : l.toNat / 2 ≠ skip.toNat := fun heq =>
      hskip (BitVec.eq_of_toNat_eq (by rw [hv_eq]; exact heq))
    obtain ⟨hl_val2, hl_top_trl⟩ := hl_ok hskip_ne
    have hv_mv : (l >>> 1).toNat < E.effV := by omega
    have hv_not_ana : (l >>> 1).toNat ∉ (ks.ana.take ks.nana.toNat).map BitVec.toNat := by
      intro hmem; rw [List.mem_map] at hmem; obtain ⟨b, hb, hbeq⟩ := hmem
      rw [List.mem_take_iff_getElem] at hb; obtain ⟨i, hi, hget⟩ := hb
      exact (hinv.flags_seen (l >>> 1).toNat hv_lt).mpr ⟨i, by omega, by
        rw [List.getElem?_eq_getElem (by omega : i < ks.ana.length), Option.getD_some, hget,
          hbeq]⟩ hfl0
    have hana_take_len : ((ks.ana.take ks.nana.toNat).map BitVec.toNat).length = ks.nana.toNat := by
      rw [List.length_map, List.length_take, hsh.ana_len]; have := hinv.nana_le; omega
    have hnana_lt_nv : ks.nana.toNat < ks.nv.toNat := by
      have hnd : ((l >>> 1).toNat :: (ks.ana.take ks.nana.toNat).map BitVec.toNat).Nodup :=
        List.nodup_cons.mpr ⟨hv_not_ana, hinv.ana_nodup⟩
      have hlt_all : ∀ x ∈ (l >>> 1).toNat :: (ks.ana.take ks.nana.toNat).map BitVec.toNat,
          x < ks.nv.toNat := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv_lt
        · rw [List.mem_map] at hx'; obtain ⟨b, hb, rfl⟩ := hx'
          rw [List.mem_take_iff_getElem] at hb; obtain ⟨i, hi, hget⟩ := hb
          have ha := hinv.ana_lt i (by omega)
          rwa [List.getElem?_eq_getElem (by omega : i < ks.ana.length), Option.getD_some,
            hget] at ha
      have hle := k1_ana_nodup_subset_length hnd hlt_all
      simp only [List.length_cons, hana_take_len] at hle; omega
    have hnana_mv : ks.nana.toNat < E.effV := by omega
    have hnana1 : (ks.nana + 1#32).toNat = ks.nana.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    let v := (l >>> 1).toNat; let fl := ks.flags[v]?.getD 0#32
    let fls2 := ks.flags.set v (fl ||| 2#32); let ana2 := ks.ana.set ks.nana.toNat (l >>> 1)
    let ks1 : KittenState := { ks with flags := fls2 }
    let ks2 : KittenState := { ks1 with ana := ana2, nana := ks1.nana + 1#32 }
    have hks2_ite : (if ks1.nana.toNat < E.effV then
        { ks1 with ana := ks1.ana.set ks1.nana.toNat (l >>> 1), nana := ks1.nana + 1#32 }
        else ks1) = ks2 := k1a_ite_t hnana_mv
    change KittenAnaInv E P _ idx ∧ KittenAnaPreserved ks _ ∧ _
    rw [show (let ks1_0 : KittenState := { ks with flags := fls2 }
        let ks2_0 : KittenState := if ks1_0.nana.toNat < E.effV then
          { ks1_0 with ana := ks1_0.ana.set ks1_0.nana.toNat (l >>> 1), nana := ks1_0.nana + 1#32 }
          else ks1_0
        if ks.lvlArr[v]?.getD 0#32 = ks.lvl then { ks2_0 with openCnt := ks2_0.openCnt + 1#32 }
        else
          let ks3_0 : KittenState := if ks2_0.nkl.toNat < E.effV then
            { ks2_0 with kl := ks2_0.kl.set ks2_0.nkl.toNat l, nkl := ks2_0.nkl + 1#32 }
            else ks2_0
          if ks.lvlArr[v]?.getD 0#32 = 0#32 then
            let r0 := ks3_0.rsn[v]?.getD 0#32
            let na := ks3_0.hdrTail[3]?.getD 0#32
            if r0 ≠ 0xFFFFFFFF#32 ∧ ks3_0.alen.toNat + na.toNat < E.acap then
              { ks3_0 with
                arena := ks3_0.arena.set (ks3_0.alen.toNat + na.toNat) r0
                hdrTail := ks3_0.hdrTail.set 3 (na + 1#32) }
            else ks3_0
          else ks3_0) =
        (if ks.lvlArr[v]?.getD 0#32 = ks.lvl then { ks2 with openCnt := ks2.openCnt + 1#32 }
        else
          let ks3 : KittenState := if ks2.nkl.toNat < E.effV then
            { ks2 with kl := ks2.kl.set ks2.nkl.toNat l, nkl := ks2.nkl + 1#32 }
            else ks2
          if ks.lvlArr[v]?.getD 0#32 = 0#32 then
            let r0 := ks3.rsn[v]?.getD 0#32
            let na := ks3.hdrTail[3]?.getD 0#32
            if r0 ≠ 0xFFFFFFFF#32 ∧ ks3.alen.toNat + na.toNat < E.acap then
              { ks3 with
                arena := ks3.arena.set (ks3.alen.toNat + na.toNat) r0
                hdrTail := ks3.hdrTail.set 3 (na + 1#32) }
            else ks3
          else ks3) from by dsimp only; rw [hks2_ite]]
    have hfl_len : v < ks.flags.length := by rw [hsh.flags_len]; exact hv_mv
    have hana_len : ks.nana.toNat < ks.ana.length := by rw [hsh.ana_len]; exact hnana_mv
    have hfl_set_self : (fls2[v]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
      rw [List.getElem?_set_self hfl_len, Option.getD_some]; exact k1a_fl_or2_and2_nz fl
    have hfl_set_ne : ∀ u, u ≠ v → fls2[u]? = ks.flags[u]? := fun u hu =>
      List.getElem?_set_ne (Ne.symm hu)
    have hfl_mono : ∀ u < ks.nv.toNat,
        (ks.flags[u]?.getD 0#32 &&& 2#32) ≠ 0#32 → (fls2[u]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
      intro u _ hnz; by_cases huv : u = v
      · subst huv; exact hfl_set_self
      · rwa [hfl_set_ne u huv]
    have hsh2 : ks2.ShapesOk E :=
      { hsh with flags_len := by simp [ks2, ks1, fls2, hsh.flags_len]
                 ana_len := by simp [ks2, ana2, hsh.ana_len] }
    have hana_nodup2 : ((ana2.take (ks.nana + 1#32).toNat).map BitVec.toNat).Nodup := by
      rw [hnana1, List.take_add_one, List.map_append, List.take_set_of_le (Nat.le_refl _),
        List.getElem?_set_self hana_len]; simp only [Option.toList_some, List.map_cons,
          List.map_nil, List.nodup_append]
      exact ⟨hinv.ana_nodup, by simp, fun x hx y hy heq => by
        rw [List.mem_singleton] at hy; subst hy; subst heq; exact hv_not_ana hx⟩
    have hana_lt2 : ∀ i < (ks.nana + 1#32).toNat, (ana2[i]?.getD 0#32).toNat < ks.nv.toNat := by
      intro i hi; rw [hnana1] at hi; by_cases hie : i = ks.nana.toNat
      · subst hie; rw [List.getElem?_set_self hana_len, Option.getD_some]; exact hv_lt
      · rw [List.getElem?_set_ne (Ne.symm hie)]; exact hinv.ana_lt i (by omega)
    have hflags_seen2 : ∀ u < ks.nv.toNat, ((fls2[u]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
          ∃ i < (ks.nana + 1#32).toNat, (ana2[i]?.getD 0#32).toNat = u := by
      intro u hu; rw [hnana1]; by_cases huv : u = v
      · subst huv; exact ⟨fun _ => ⟨ks.nana.toNat, by omega, by
          rw [List.getElem?_set_self hana_len, Option.getD_some]⟩, fun _ => hfl_set_self⟩
      · rw [hfl_set_ne u huv, hinv.flags_seen u hu]; constructor
        · rintro ⟨i, hi, heq⟩; exact ⟨i, by omega, by rwa [List.getElem?_set_ne (by omega)]⟩
        · rintro ⟨i, hi, heq⟩; by_cases hie : i = ks.nana.toNat
          · subst hie; rw [List.getElem?_set_self hana_len, Option.getD_some] at heq
            exact absurd heq.symm huv
          · rw [List.getElem?_set_ne (Ne.symm hie)] at heq; exact ⟨i, by omega, heq⟩
    have hseen_trl2 : ∀ u < ks.nv.toNat,
        (fls2[u]?.getD 0#32 &&& 2#32) ≠ 0#32 → ks.lvlArr[u]?.getD 0#32 = ks.lvl →
        ∃ j < ks.trl_end.toNat, (ks.trl[j]?.getD 0#32).toNat / 2 = u := by
      intro u hu hnz hlvl; by_cases huv : u = v
      · subst huv; obtain ⟨j0, hj0_idx, hj0_eq⟩ := hl_top_trl (by rw [← hv_eq]; exact hlvl)
        exact ⟨j0, Nat.lt_of_lt_of_le hj0_idx hinv.idx_le, by
          rw [hj0_eq, k1a_xor1_div2]; exact hv_eq.symm⟩
      · rw [hfl_set_ne u huv] at hnz; exact hinv.seen_in_trl u hu hnz hlvl
    have hvlvl_le := hinv.assign.trl_lvl_le v hv_lt
    have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
      rw [hsh.trl_len]; have := hinv.assign.trl_end_le; omega
    by_cases htop : ks.lvlArr[v]?.getD 0#32 = ks.lvl
    · rw [k1a_ite_t htop]
      obtain ⟨j0, hj0_idx, hj0_eq⟩ := hl_top_trl (by rw [← hv_eq]; exact htop)
      have hj0_te : j0 < ks.trl_end.toNat := Nat.lt_of_lt_of_le hj0_idx hinv.idx_le
      have hj0_var : (ks.trl[j0]?.getD 0#32).toNat / 2 = v := by
        rw [hj0_eq, k1a_xor1_div2]; exact hv_eq.symm
      have hfilter_succ :
          ((List.range idx).filter fun j =>
            let u := (ks.trl[j]?.getD 0#32).toNat / 2
            decide (ks.lvlArr[u]?.getD 0#32 = ks.lvl ∧
              (fls2[u]?.getD 0#32 &&& 2#32) ≠ 0#32)).length =
          ((List.range idx).filter fun j =>
            let u := (ks.trl[j]?.getD 0#32).toNat / 2
            decide (ks.lvlArr[u]?.getD 0#32 = ks.lvl ∧
              (ks.flags[u]?.getD 0#32 &&& 2#32) ≠ 0#32)).length + 1 := by
        refine k1a_filter_length_flip_one List.nodup_range (List.mem_range.mpr hj0_idx) ?_ ?_ ?_
        · simp only [decide_eq_false_iff_not]; rw [hj0_var]; exact fun h => h.2 hfl0
        · simp only [decide_eq_true_eq]
          rw [hj0_var]; exact ⟨htop, hfl_set_self⟩
        · intro j hj hne; rw [List.mem_range] at hj
          have hvar_ne : (ks.trl[j]?.getD 0#32).toNat / 2 ≠ v := by
            rw [← hj0_var]
            exact kitten_trl_nodup_var_ne hsh hnv hinv.assign (Nat.lt_of_lt_of_le hj hinv.idx_le)
              hj0_te hne
          change decide (ks.lvlArr[_]?.getD 0#32 = ks.lvl ∧
            (fls2[_]?.getD 0#32 &&& 2#32) ≠ 0#32) = _
          rw [hfl_set_ne _ hvar_ne]
      have hop_le : ks.openCnt.toNat ≤ idx := by
        rw [hinv.open_eq]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hop1 : (ks.openCnt + 1#32).toNat = ks.openCnt.toNat + 1 := by
        have := hinv.idx_le; have := hinv.assign.trl_end_le
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hinv3 := k1AnaLit_inv_of_ks2 hinv (fl := fls2) (an := ana2) (kl := ks.kl)
        (ar := ks.arena) (ht := ks.hdrTail) (op := ks.openCnt + 1#32) (nk := ks.nkl)
        hnana1 hnana_lt_nv hana_nodup2 hana_lt2 hflags_seen2 hseen_trl2
        (fun _ _ => rfl) rfl rfl hinv.nant_le hinv.ant_ok
        ⟨{ hsh2 with }, hinv.nkl_pos, hinv.nkl_le,
        fun i hi1 hi2 => let hk := hinv.kl_nonTop i hi1 hi2
          ⟨hk.1, hfl_mono _ (Nat.div_lt_of_lt_mul hk.1) hk.2.1, hk.2.2⟩,
        fun u hu hnz hlt_lv => by
          by_cases huv : u = v
          · subst huv; change (ks.lvlArr[v]?.getD 0#32).toNat < ks.lvl.toNat at hlt_lv
            rw [htop] at hlt_lv; omega
          · rw [hfl_set_ne u huv] at hnz; exact hinv.kl_injective u hu hnz hlt_lv,
        hinv.kl_nodup, by rw [hop1, hinv.open_eq, ← hfilter_succ]⟩
      dsimp only [ks2, ks1] at hinv3 ⊢
      exact ⟨hinv3, kittenAnaPreserved_frame ks, hfl_mono,
        k1a_resolvent_mono_of_fl hinv.idx_le htrl_len hinv.assign.trl_lt rfl rfl rfl hfl_mono
          fun i hi1 hi2 => ⟨i, hi1, hi2, rfl⟩⟩
    · rw [k1a_ite_f htop]
      have hvlvl_lt : (ks.lvlArr[v]?.getD 0#32).toNat < ks.lvl.toNat := by
        have hne : (ks.lvlArr[v]?.getD 0#32).toNat ≠ ks.lvl.toNat := fun h =>
          htop (BitVec.eq_of_toNat_eq h)
        omega
      obtain ⟨v_dec, hvdec_lt, hvdec_lvl⟩ := hvdec
      have hv_ne_vdec : v ≠ v_dec := fun h => by subst h; rw [hvdec_lvl] at hvlvl_lt; omega
      let klVars := ((ks.kl.take ks.nkl.toNat).drop 1).map (fun x => x.toNat / 2)
      have hklVars_len : klVars.length = ks.nkl.toNat - 1 := by
        simp only [klVars, List.length_map, List.length_drop, List.length_take, hsh.kl_len]
        have := hinv.nkl_le; omega
      have hklVars_prop : ∀ u ∈ klVars, u < ks.nv.toNat ∧
          (ks.flags[u]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
          (ks.lvlArr[u]?.getD 0#32).toNat < ks.lvl.toNat := by
        intro u hm_u; rw [List.mem_map] at hm_u; obtain ⟨b, hb, rfl⟩ := hm_u
        rw [List.mem_iff_getElem] at hb; obtain ⟨k, hk, rfl⟩ := hb
        have hk1 : k + 1 < ks.nkl.toNat := by
          simp [List.length_take, hsh.kl_len] at hk; have := hinv.nkl_le; omega
        have hnt := hinv.kl_nonTop (k + 1) (by omega) hk1; dsimp only at hnt
        have hget : (ks.kl[k + 1]?.getD 0#32).toNat =
            (((ks.kl.take ks.nkl.toNat).drop 1)[k]'hk).toNat := by
          simp only [List.getElem_drop, List.getElem_take]
          rw [List.getElem?_eq_getElem (by rw [hsh.kl_len]; have := hinv.nkl_le; omega),
            Option.getD_some]; congr 2; omega
        rw [hget] at hnt; exact ⟨by omega, hnt.2.1, hnt.2.2.1⟩
      have hv_not_kl : v ∉ klVars := fun hm_v => (hklVars_prop v hm_v).2.1 hfl0
      have hvdec_not_kl : v_dec ∉ klVars := fun hm_vd => by
        have hlt := (hklVars_prop v_dec hm_vd).2.2; rw [hvdec_lvl] at hlt; omega
      have hnkl_lt_nv : ks.nkl.toNat < ks.nv.toNat := by
        have hnd : (v :: v_dec :: klVars).Nodup :=
          List.nodup_cons.mpr ⟨by simp [hv_ne_vdec, hv_not_kl],
            List.nodup_cons.mpr ⟨hvdec_not_kl, hinv.kl_nodup⟩⟩
        have hlt_all : ∀ x ∈ v :: v_dec :: klVars, x < ks.nv.toNat := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact hv_lt
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact hvdec_lt
            · exact (hklVars_prop x hx2).1
        have hle := k1_ana_nodup_subset_length hnd hlt_all
        simp only [List.length_cons, hklVars_len] at hle; have := hinv.nkl_pos; omega
      have hnkl_mv : ks.nkl.toNat < E.effV := by omega
      have hnkl1 : (ks.nkl + 1#32).toNat = ks.nkl.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hkl_len : ks.nkl.toNat < ks.kl.length := by rw [hsh.kl_len]; exact hnkl_mv
      let kl3 := ks.kl.set ks.nkl.toNat l
      rw [k1a_ite_t hnkl_mv]
      have hkl_nodup3 : (((kl3.take (ks.nkl + 1#32).toNat).drop 1).map
          (fun x => x.toNat / 2)).Nodup := by
        have htake : (((kl3.take (ks.nkl + 1#32).toNat).drop 1).map (fun x => x.toNat / 2)) =
            klVars ++ [v] := by
          rw [hnkl1, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
            List.getElem?_set_self hkl_len, Option.toList_some,
            List.drop_append_of_le_length
              (by rw [List.length_take, hsh.kl_len]; have := hinv.nkl_pos; omega),
            List.map_append]
          simp [klVars, v, hv_eq]
        rw [htake, List.nodup_append]
        exact ⟨hinv.kl_nodup, by simp, fun x hx y hy heq => by
          rw [List.mem_singleton] at hy; subst hy; subst heq; exact hv_not_kl hx⟩
      have hfilter_eq :
          ((List.range idx).filter fun j =>
            let u := (ks.trl[j]?.getD 0#32).toNat / 2
            decide (ks.lvlArr[u]?.getD 0#32 = ks.lvl ∧ (fls2[u]?.getD 0#32 &&& 2#32) ≠ 0#32)) =
          ((List.range idx).filter fun j =>
            let u := (ks.trl[j]?.getD 0#32).toNat / 2
            decide (ks.lvlArr[u]?.getD 0#32 = ks.lvl ∧
              (ks.flags[u]?.getD 0#32 &&& 2#32) ≠ 0#32)) := by
        refine List.filter_congr fun j _ => ?_
        by_cases huv : (ks.trl[j]?.getD 0#32).toNat / 2 = v
        · rw [huv]; simp [htop]
        · change decide (ks.lvlArr[_]?.getD 0#32 = ks.lvl ∧
            (fls2[_]?.getD 0#32 &&& 2#32) ≠ 0#32) = _
          rw [hfl_set_ne _ huv]
      have hsh3 : { ks2 with kl := kl3, nkl := ks2.nkl + 1#32 }.ShapesOk E :=
        { hsh2 with kl_len := by simp [kl3, hsh.kl_len] }
      have hkl_nt3 : ∀ i, 1 ≤ i → i < (ks.nkl + 1#32).toNat →
          let x := (kl3[i]?.getD 0#32).toNat
          x < 2 * ks.nv.toNat ∧ (fls2[x / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
          (ks.lvlArr[x / 2]?.getD 0#32).toNat < ks.lvl.toNat ∧ ks.vals[x]? = some 2#8 := by
        intro i hi1 hi2; rw [hnkl1] at hi2; by_cases hie : i = ks.nkl.toNat
        · subst hie; rw [List.getElem?_set_self hkl_len, Option.getD_some]
          refine ⟨hl_lt, ?_, ?_, hl_val2⟩
          · rw [← hv_eq]; exact hfl_set_self
          · rw [← hv_eq]; exact hvlvl_lt
        · rw [List.getElem?_set_ne (Ne.symm hie)]
          have hk := hinv.kl_nonTop i hi1 (by omega)
          exact ⟨hk.1, hfl_mono _ (Nat.div_lt_of_lt_mul hk.1) hk.2.1, hk.2.2⟩
      have hkl_inj3 : ∀ u < ks.nv.toNat, (fls2[u]?.getD 0#32 &&& 2#32) ≠ 0#32 →
          (ks.lvlArr[u]?.getD 0#32).toNat < ks.lvl.toNat →
          ∃ i, 1 ≤ i ∧ i < (ks.nkl + 1#32).toNat ∧ (kl3[i]?.getD 0#32).toNat / 2 = u := by
        intro u hu hnz hlt_lv; by_cases huv : u = v
        · subst huv; refine ⟨ks.nkl.toNat, hinv.nkl_pos, by rw [hnkl1]; omega, ?_⟩
          rw [List.getElem?_set_self hkl_len, Option.getD_some]; exact hv_eq.symm
        · rw [hfl_set_ne u huv] at hnz
          obtain ⟨i, hi1, hi2, _⟩ := hinv.kl_injective u hu hnz hlt_lv
          refine ⟨i, hi1, by rw [hnkl1]; omega, ?_⟩
          rwa [List.getElem?_set_ne (by omega)]
      have hres_mono : ∀ x ∈ kittenResolventLits ks idx, x ∈ kittenResolventLits
          ({ ks2 with kl := kl3, nkl := ks2.nkl + 1#32 }) idx :=
        k1a_resolvent_mono_of_fl hinv.idx_le htrl_len hinv.assign.trl_lt rfl rfl rfl hfl_mono
          fun i hi1 hi2 => by
            have hi_lt : i < ks.nkl.toNat := Nat.lt_of_lt_of_le hi2 (Nat.min_le_left _ _)
            exact ⟨i, hi1, by change i < min (ks.nkl + 1#32).toNat kl3.length
                              rw [hnkl1, List.length_set, hsh.kl_len]; omega,
              List.getElem?_set_ne (Ne.symm (Nat.ne_of_lt hi_lt))⟩
      by_cases hv0 : ks.lvlArr[v]?.getD 0#32 = 0#32
      · rw [k1a_ite_t hv0]
        by_cases hant : ks.rsn[v]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat < E.acap
        · rw [k1a_ite_t hant]
          obtain ⟨j0, hj0_te, hj0_eq⟩ :=
            kitten_falsified_to_trail hinv.assign hinv.synced hl_lt hl_val2
          have hrl_len : v < ks.rsn.length := by rw [hsh.rsn_len]; exact hv_mv
          have hr_lt : (ks.rsn[v]?.getD 0#32).toNat < ks.nc.toNat := by
            have hro := hinv.reasons j0 hj0_te; dsimp only at hro
            have hj0_v : (ks.trl[j0]?.getD 0#32).toNat / 2 = v := by
              rw [hj0_eq, k1a_xor1_div2]; exact hv_eq.symm
            have hant1 := hant.1
            rw [hj0_v] at hro
            rw [List.getElem?_eq_getElem hrl_len, Option.getD_some] at hro hant1 ⊢
            rcases hro with hff | ⟨hlt, _⟩
            · exact absurd hff hant1
            · exact hlt
          obtain ⟨_, har_len, hht_len, hht1, hht4, hnant', hant', har_pre⟩ :=
            k1Ana_ant_push_ok hE hsh hant.2 hr_lt hinv.ant_ok
          have hinv3 := k1AnaLit_inv_of_ks2 hinv (fl := fls2) (an := ana2) (kl := kl3)
            (ar := ks.arena.set (ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat)
              (ks.rsn[v]?.getD 0#32))
            (ht := ks.hdrTail.set 3 ((ks.hdrTail[3]?.getD 0#32) + 1#32))
            (op := ks.openCnt) (nk := ks.nkl + 1#32) hnana1 hnana_lt_nv hana_nodup2 hana_lt2
            hflags_seen2 hseen_trl2 har_pre hht1 hht4 hnant' hant'
            ⟨{ hsh3 with arena_len := har_len, hdrTail_len := hht_len },
              by change 1 ≤ (ks.nkl + 1#32).toNat; rw [hnkl1]; omega,
              by change (ks.nkl + 1#32).toNat ≤ ks.nv.toNat; rw [hnkl1]; omega,
              hkl_nt3, hkl_inj3, hkl_nodup3, by rw [hfilter_eq]; exact hinv.open_eq⟩
          dsimp only [ks2, ks1] at hinv3 ⊢
          exact ⟨hinv3, kittenAnaPreserved_frame_ar ks har_pre, hfl_mono, hres_mono⟩
        · rw [k1a_ite_f hant]
          have hinv3 := k1AnaLit_inv_of_ks2 hinv (fl := fls2) (an := ana2) (kl := kl3)
            (ar := ks.arena) (ht := ks.hdrTail) (op := ks.openCnt) (nk := ks.nkl + 1#32)
            hnana1 hnana_lt_nv hana_nodup2 hana_lt2 hflags_seen2 hseen_trl2
            (fun _ _ => rfl) rfl rfl hinv.nant_le hinv.ant_ok
            ⟨hsh3, by change 1 ≤ (ks.nkl + 1#32).toNat; rw [hnkl1]; omega,
              by change (ks.nkl + 1#32).toNat ≤ ks.nv.toNat; rw [hnkl1]; omega,
              hkl_nt3, hkl_inj3, hkl_nodup3, by rw [hfilter_eq]; exact hinv.open_eq⟩
          dsimp only [ks2, ks1] at hinv3 ⊢
          exact ⟨hinv3, kittenAnaPreserved_frame ks, hfl_mono, hres_mono⟩
      · rw [k1a_ite_f hv0]
        have hinv3 := k1AnaLit_inv_of_ks2 hinv (fl := fls2) (an := ana2) (kl := kl3)
          (ar := ks.arena) (ht := ks.hdrTail) (op := ks.openCnt) (nk := ks.nkl + 1#32)
          hnana1 hnana_lt_nv hana_nodup2 hana_lt2 hflags_seen2 hseen_trl2
          (fun _ _ => rfl) rfl rfl hinv.nant_le hinv.ant_ok
          ⟨hsh3, by change 1 ≤ (ks.nkl + 1#32).toNat; rw [hnkl1]; omega,
            by change (ks.nkl + 1#32).toNat ≤ ks.nv.toNat; rw [hnkl1]; omega,
            hkl_nt3, hkl_inj3, hkl_nodup3, by rw [hfilter_eq]; exact hinv.open_eq⟩
        dsimp only [ks2, ks1] at hinv3 ⊢
        exact ⟨hinv3, kittenAnaPreserved_frame ks, hfl_mono, hres_mono⟩
  · rw [k1a_ite_f hfl0]; exact ⟨hinv, kittenAnaPreserved_refl ks, fun _ _ h => h, fun _ h => h⟩

private theorem k1AnaLit_effect_on_lit {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {idx : Nat} {skip l : BitVec 32} (hE : E.Valid) (hinv : KittenAnaInv E P ks idx)
    (hvdec : ∃ v_dec < ks.nv.toNat, ks.lvlArr[v_dec]?.getD 0#32 = ks.lvl)
    (hl_lt : l.toNat < 2 * ks.nv.toNat)
    (hl_ok : l.toNat / 2 ≠ skip.toNat → ks.vals[l.toNat]? = some 2#8 ∧
      (ks.lvlArr[l.toNat / 2]?.getD 0#32 = ks.lvl →
        ∃ j < idx, (ks.trl[j]?.getD 0#32).toNat = l.toNat ^^^ 1))
    (hskip_ne : l.toNat / 2 ≠ skip.toNat) :
    let ks' := k1AnaLit E skip ks l
    (ks.lvlArr[l.toNat / 2]?.getD 0#32 = 0#32 → kittenSemEntails P [l.toNat ^^^ 1]) ∧
    (ks.lvlArr[l.toNat / 2]?.getD 0#32 ≠ 0#32 → l.toNat ∈ kittenResolventLits ks' idx) := by
  have hm := kittenSub_effV_bounds hE; obtain ⟨hv_eq, _⟩ := k1_bv32_div2_lt hl_lt
  obtain ⟨hl_val2, hl_top_trl⟩ := hl_ok hskip_ne
  have hskip_bv : l >>> 1 ≠ skip := fun h => hskip_ne (by rw [← hv_eq, h])
  obtain ⟨hinv', hpres', hfl_mono, _⟩ := k1AnaLit_preserves_anaInv hE hinv hvdec hl_lt hl_ok
  constructor
  · intro hvlvl0
    obtain ⟨j0, hj0_te, hj0_eq⟩ := kitten_falsified_to_trail hinv.assign hinv.synced hl_lt hl_val2
    have hj0_var : (ks.trl[j0]?.getD 0#32).toNat / 2 = l.toNat / 2 := by
      rw [hj0_eq, k1a_xor1_div2]
    have h0 := hinv.assign.lvl0_ok j0 hj0_te (by rwa [hj0_var])
    rw [hj0_eq] at h0; exact h0.2.2
  · intro _
    have hfl_nz' : ((k1AnaLit E skip ks l).flags[l.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
      by_cases hfl0 : (ks.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
      · unfold k1AnaLit; dsimp only
        rw [k1a_ite_f hskip_bv, k1a_ite_t hfl0]
        have hfl_len : (l >>> 1).toNat < ks.flags.length := by
          rw [hinv.shapes.flags_len]; have := hinv.nv_le; omega
        have hks1_fl : ∀ s : KittenState, s.flags = ks.flags.set (l >>> 1).toNat
            (ks.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32) →
            (s.flags[l.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := fun s hs => by
          rw [hs, ← hv_eq, List.getElem?_set_self hfl_len, Option.getD_some]
          exact k1a_fl_or2_and2_nz _
        by_cases ha : ks.nana.toNat < E.effV <;>
        · (first | rw [k1a_ite_t ha] | rw [k1a_ite_f ha]); dsimp only
          by_cases htop : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = ks.lvl
          · rw [k1a_ite_t htop]; exact hks1_fl _ rfl
          · rw [k1a_ite_f htop]
            split <;> (try exact hks1_fl _ rfl) <;>
              split <;> (try exact hks1_fl _ rfl) <;> split <;> exact hks1_fl _ rfl
      · exact hfl_mono (l.toNat / 2) (by omega) (by rwa [← hv_eq])
    rw [k1a_mem_resolvent_iff]
    by_cases htop : ks.lvlArr[l.toNat / 2]?.getD 0#32 = ks.lvl
    · left; obtain ⟨j0, hj0_idx, hj0_eq⟩ := hl_top_trl htop
      refine ⟨j0, hj0_idx, by rw [hpres'.trl]; exact hj0_eq,
        by rw [hpres'.lvlArr, hpres'.lvl, k1a_xor1_div2]; exact htop,
        by rw [k1a_xor1_div2]; exact hfl_nz'⟩
    · right
      have hvlvl_lt : ((k1AnaLit E skip ks l).lvlArr[l.toNat / 2]?.getD 0#32).toNat <
          (k1AnaLit E skip ks l).lvl.toNat := by
        rw [hpres'.lvlArr, hpres'.lvl]
        have hle := hinv.assign.trl_lvl_le (l.toNat / 2) (by omega)
        have hne : (ks.lvlArr[l.toNat / 2]?.getD 0#32).toNat ≠ ks.lvl.toNat := fun h =>
          htop (BitVec.eq_of_toNat_eq h)
        omega
      obtain ⟨i, hi1, hi2, hieq⟩ :=
        hinv'.kl_injective (l.toNat / 2) (by rw [hpres'.nv]; omega) hfl_nz' hvlvl_lt
      have hnt := hinv'.kl_nonTop i hi1 hi2
      obtain ⟨j0, hj0_te, hj0_eq⟩ :=
        kitten_falsified_to_trail hinv.assign hinv.synced hl_lt hl_val2
      have hsync0 := hinv.synced j0 hj0_te; dsimp only at hsync0
      rw [hj0_eq, k1_nat_xor1_xor1] at hsync0
      have hkl_eq : ((k1AnaLit E skip ks l).kl[i]?.getD 0#32).toNat = l.toNat := by
        rcases (litVar_eq_iff ((k1AnaLit E skip ks l).kl[i]?.getD 0#32).toNat l.toNat).mp
            (by simpa [litVar] using hieq) with h1 | h1
        · exact h1
        · exfalso; have hv2 : ks.vals[l.toNat ^^^ 1]? = some 2#8 := by
            have := hnt.2.2.2
            rw [hpres'.vals, h1, show litNeg l.toNat = l.toNat ^^^ 1 from rfl] at this; exact this
          rw [hsync0.1] at hv2; cases hv2
      have hmin : i < min (k1AnaLit E skip ks l).nkl.toNat (k1AnaLit E skip ks l).kl.length := by
        rw [hinv'.shapes.kl_len]; have := hinv'.nkl_le; have := hinv'.nv_le; omega
      exact ⟨i, hi1, hmin, hkl_eq⟩

private theorem k1AnaPrefix_properties {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {idx : Nat} {cid skip : BitVec 32} (hE : E.Valid) (hinv : KittenAnaInv E P ks idx)
    (hcid : cid.toNat < ks.nc.toNat)
    (hvdec : ∃ v_dec < ks.nv.toNat, ks.lvlArr[v_dec]?.getD 0#32 = ks.lvl)
    (hlits : ∀ l ∈ kittenClauseLits ks cid.toNat, l / 2 ≠ skip.toNat →
      ks.vals[l]? = some 2#8 ∧
      (ks.lvlArr[l / 2]?.getD 0#32 = ks.lvl →
        ∃ j < idx, (ks.trl[j]?.getD 0#32).toNat = l ^^^ 1)) :
    let off := kittenClauseOff ks cid.toNat; let sz := kittenClauseSize ks cid.toNat
    ∀ n ≤ sz,
      let st := k1AnaPrefix E skip ks off n
      KittenAnaInv E P st idx ∧ KittenAnaPreserved ks st ∧ kittenTailEq E.cap ks st ∧
      (∀ v < ks.nv.toNat, (ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
        (st.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
      (∀ x ∈ kittenResolventLits ks idx, x ∈ kittenResolventLits st idx) ∧
      (∀ k < n,
        let l := (ks.arena[off + k]?.getD 0#32).toNat
        l / 2 ≠ skip.toNat →
        (ks.lvlArr[l / 2]?.getD 0#32 = 0#32 → kittenSemEntails P [l ^^^ 1]) ∧
        (ks.lvlArr[l / 2]?.getD 0#32 ≠ 0#32 → l ∈ kittenResolventLits st idx)) := by
  intro off sz n
  have hwf := hinv.cl_wf cid.toNat hcid
  have hbd : off + sz ≤ ks.arena.length := by
    rw [hinv.shapes.arena_len]; have := hwf.1; have := hinv.alen_le; omega
  induction n with
  | zero =>
    intro _; exact ⟨hinv, kittenAnaPreserved_refl ks, kittenTailEq_refl E.cap ks,
      fun _ _ h => h, fun _ h => h, fun _ hk => by omega⟩
  | succ k ih =>
    intro hk_le
    obtain ⟨hinv_k, hpres_k, htl_k, hfl_k, hres_k, hdone_k⟩ := ih (Nat.le_of_succ_le hk_le)
    let st := k1AnaPrefix E skip ks off k; let lit := ks.arena[off + k]?.getD 0#32
    have hlit_mem : lit.toNat ∈ kittenClauseLits ks cid.toNat :=
      (kitten_mem_clauseLits_iff hbd).mpr ⟨k, by omega, rfl⟩
    have hlit_lt : lit.toNat < 2 * st.nv.toNat := by rw [hpres_k.nv]; exact hwf.2.1 _ hlit_mem
    have hlit_ok : lit.toNat / 2 ≠ skip.toNat → st.vals[lit.toNat]? = some 2#8 ∧
        (st.lvlArr[lit.toNat / 2]?.getD 0#32 = st.lvl →
          ∃ j < idx, (st.trl[j]?.getD 0#32).toNat = lit.toNat ^^^ 1) := fun hne => by
      rw [hpres_k.vals, hpres_k.lvlArr, hpres_k.lvl, hpres_k.trl]; exact hlits _ hlit_mem hne
    have hvdec_st : ∃ v_dec < st.nv.toNat, st.lvlArr[v_dec]?.getD 0#32 = st.lvl := by
      rw [hpres_k.nv, hpres_k.lvlArr, hpres_k.lvl]; exact hvdec
    have hstep_eq : k1AnaPrefix E skip ks off (k + 1) = k1AnaLit E skip st lit := by
      change k1AnaLit E skip st (st.arena[off + k]?.getD 0#32) = k1AnaLit E skip st lit
      rw [hpres_k.arena_prefix (off + k)
        (by have := hwf.1; change off + sz ≤ ks.alen.toNat at this; omega)]
    rw [hstep_eq]
    obtain ⟨hinv_s, hpres_s, hfl_s, hres_s⟩ :=
      k1AnaLit_preserves_anaInv hE hinv_k hvdec_st hlit_lt hlit_ok
    have htl_s := kittenTailEq_trans htl_k (k1AnaLit_tailEq E skip st lit hlit_lt)
    refine ⟨hinv_s, kittenAnaPreserved_trans hpres_k hpres_s, htl_s,
      fun v hv hnz => hfl_s v (by rw [hpres_k.nv]; exact hv) (hfl_k v hv hnz),
      fun x hx => hres_s x (hres_k x hx), fun m hm hne => ?_⟩
    by_cases hmk : m = k
    · subst hmk; have heff := k1AnaLit_effect_on_lit hE hinv_k hvdec_st hlit_lt hlit_ok hne
      rw [hpres_k.lvlArr] at heff; exact heff
    · have hprev := hdone_k m (by omega) hne; exact ⟨hprev.1, fun hnz => hres_s _ (hprev.2 hnz)⟩

public theorem k1AnaPrefix_entails {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {idx : Nat} {cid skip : BitVec 32} (hE : E.Valid) (hinv : KittenAnaInv E P ks idx)
    (hcid : cid.toNat < ks.nc.toNat)
    (hvdec : ∃ v_dec < ks.nv.toNat, ks.lvlArr[v_dec]?.getD 0#32 = ks.lvl)
    (hlits : ∀ l ∈ kittenClauseLits ks cid.toNat, l / 2 ≠ skip.toNat →
      ks.vals[l]? = some 2#8 ∧
      (ks.lvlArr[l / 2]?.getD 0#32 = ks.lvl →
        ∃ j < idx, (ks.trl[j]?.getD 0#32).toNat = l ^^^ 1))
    (hskip : skip ≠ 0xFFFFFFFF#32 →
      ∃ l ∈ kittenClauseLits ks cid.toNat, l / 2 = skip.toNat ∧
        (∀ l' ∈ kittenClauseLits ks cid.toNat, l' / 2 = skip.toNat → l' = l) ∧
        (ks.flags[skip.toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
        ks.lvlArr[skip.toNat]?.getD 0#32 = ks.lvl ∧
        kittenSemEntails P ((l ^^^ 1) :: kittenResolventLits ks idx)) :
    let ks' := k1AnaPrefix E skip ks (kittenClauseOff ks cid.toNat) (kittenClauseSize ks cid.toNat)
    KittenAnaInv E P ks' idx ∧ KittenAnaPreserved ks ks' ∧ kittenTailEq E.cap ks ks' ∧
    kittenSemEntails P (kittenResolventLits ks' idx) ∧
    (∀ v < ks.nv.toNat, (ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (ks'.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32) := by
  intro ks'; have hm := kittenSub_effV_bounds hE; have hwf := hinv.cl_wf cid.toNat hcid
  have hbd : kittenClauseOff ks cid.toNat + kittenClauseSize ks cid.toNat ≤ ks.arena.length := by
    rw [hinv.shapes.arena_len]; have := hwf.1; have := hinv.alen_le; omega
  obtain ⟨hinv', hpres', htl', hfl', hres_sub, hdone⟩ :=
    k1AnaPrefix_properties hE hinv hcid hvdec hlits (kittenClauseSize ks cid.toNat) (Nat.le_refl _)
  have hlit_done : ∀ l ∈ kittenClauseLits ks cid.toNat, l / 2 ≠ skip.toNat →
      (ks.lvlArr[l / 2]?.getD 0#32 = 0#32 → kittenSemEntails P [l ^^^ 1]) ∧
      (ks.lvlArr[l / 2]?.getD 0#32 ≠ 0#32 → l ∈ kittenResolventLits ks' idx) :=
      fun l hl hne => by
    obtain ⟨k, hk, rfl⟩ := (kitten_mem_clauseLits_iff hbd).mp hl; exact hdone k hk hne
  have hresolve : ∀ β, P β →
      (∃ l ∈ kittenClauseLits ks cid.toNat, l / 2 = skip.toNat ∧ (cnfClause [l]).Sat β) ∨
      (cnfClause (kittenResolventLits ks' idx)).Sat β := fun β hP => by
    obtain ⟨l, hl_mem, hlsat⟩ := (clause_sat_cnfClause_iff β _).mp (hwf.2.2.1 β hP)
    by_cases hlv : l / 2 = skip.toNat
    · exact Or.inl ⟨l, hl_mem, hlv, (sat_cnfClause_singleton β l).mpr hlsat⟩
    · by_cases h0 : ks.lvlArr[l / 2]?.getD 0#32 = 0#32
      · have hneg := (hlit_done l hl_mem hlv).1 h0 β hP
        rw [show (l ^^^ 1 : Nat) = litNeg l from rfl] at hneg
        exact absurd ((sat_cnfClause_singleton β l).mpr hlsat)
          ((sat_cnfClause_litNeg_iff β l).mp hneg)
      · exact Or.inr ((clause_sat_cnfClause_iff β _).mpr
          ⟨l, (hlit_done l hl_mem hlv).2 h0, hlsat⟩)
  refine ⟨hinv', hpres', htl', fun β hP => ?_, hfl'⟩
  by_cases hff : skip = 0xFFFFFFFF#32
  · rcases hresolve β hP with ⟨l, hl, hlv, _⟩ | hsat
    · exfalso; have hl_lt := hwf.2.1 l hl; have := hinv.nv_le
      rw [hff] at hlv; have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
      omega
    · exact hsat
  · obtain ⟨p, _, _, hp_uniq, _, _, hent_p⟩ := hskip hff
    obtain ⟨x, hx_mem, hxsat⟩ := (clause_sat_cnfClause_iff β _).mp (hent_p β hP)
    rcases List.mem_cons.mp hx_mem with rfl | hx_old
    · rcases hresolve β hP with ⟨l, hl, hlv, hlsat⟩ | hsat
      · have hlp := hp_uniq l hl hlv; subst hlp
        exact absurd hlsat
          ((sat_cnfClause_litNeg_iff β l).mp ((sat_cnfClause_singleton β _).mpr hxsat))
      · exact hsat
    · exact (clause_sat_cnfClause_iff β _).mpr ⟨x, hres_sub x hx_old, hxsat⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
