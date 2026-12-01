/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail

/-!
# Backtrack Loop Invariant (`K1BtLoopInv`) (`Proofs.Kitten.K1Bt`)

Ports `K6BtUnchanged` and `K6BtLoopInv` (`init`/`step`/`finish`) directly onto `KittenState`
and `KittenInv` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Kitten

public structure K1BtUnchanged (ks st : KittenState) : Prop where
  nv_eq : st.nv = ks.nv
  nc_eq : st.nc = ks.nc
  lvl_eq : st.lvl = ks.lvl
  prop_eq : st.prop = ks.prop
  te_hdr : st.trl_end = ks.trl_end
  inc_eq : st.incons = ks.incons
  alen_eq : st.alen = ks.alen
  acap_eq : st.acap = ks.acap
  na_eq : st.nassump = ks.nassump
  nk_eq : st.nkl = ks.nkl
  nan_eq : st.nana = ks.nana
  st_eq : st.status = ks.status
  ph_eq : st.phase = ks.phase
  op_eq : st.openCnt = ks.openCnt
  mv_eq : st.max_v = ks.max_v
  mo_eq : st.max_orig = ks.max_orig
  mc_eq : st.max_cl = ks.max_cl
  nq_eq : st.neq = ks.neq
  ht_eq : st.hdrTail = ks.hdrTail
  qs_eq : st.qstampArr = ks.qstampArr
  trl_eq : st.trl = ks.trl
  fl_eq : st.flags = ks.flags
  ass_eq : st.assump = ks.assump
  ana_eq : st.ana = ks.ana
  kl_eq : st.kl = ks.kl
  wh_eq : st.whead = ks.whead
  wn_eq : st.wnext = ks.wnext
  wb_eq : st.wblit = ks.wblit
  co_eq : st.clOff = ks.clOff
  cs_eq : st.clSz = ks.clSz
  ar_eq : st.arena = ks.arena

public theorem k1BtUnchanged_refl (ks : KittenState) : K1BtUnchanged ks ks :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem k1BtUnchanged_step {ks st : KittenState} (h : K1BtUnchanged ks st)
    (lit unass' : BitVec 32) :
    let v := (lit >>> 1).toNat
    let st' := { st with
      vals := (st.vals.set lit.toNat 0#8).set (lit ^^^ 1#32).toNat 0#8
      lvlArr := st.lvlArr.set v 0#32
      rsn := st.rsn.set v 0xFFFFFFFF#32
      unass := unass' }
    K1BtUnchanged ks st' :=
  ⟨h.nv_eq, h.nc_eq, h.lvl_eq, h.prop_eq, h.te_hdr, h.inc_eq, h.alen_eq, h.acap_eq, h.na_eq,
   h.nk_eq, h.nan_eq, h.st_eq, h.ph_eq, h.op_eq, h.mv_eq, h.mo_eq, h.mc_eq, h.nq_eq, h.ht_eq,
   h.qs_eq, h.trl_eq, h.fl_eq, h.ass_eq, h.ana_eq, h.kl_eq, h.wh_eq, h.wn_eq, h.wb_eq, h.co_eq,
   h.cs_eq, h.ar_eq⟩

public theorem k1BtUnchanged_qsearch {ks st : KittenState} (h : K1BtUnchanged ks st)
    (qs : BitVec 32) : K1BtUnchanged ks { st with qsearch := qs } :=
  ⟨h.nv_eq, h.nc_eq, h.lvl_eq, h.prop_eq, h.te_hdr, h.inc_eq, h.alen_eq, h.acap_eq, h.na_eq,
   h.nk_eq, h.nan_eq, h.st_eq, h.ph_eq, h.op_eq, h.mv_eq, h.mo_eq, h.mc_eq, h.nq_eq, h.ht_eq,
   h.qs_eq, h.trl_eq, h.fl_eq, h.ass_eq, h.ana_eq, h.kl_eq, h.wh_eq, h.wn_eq, h.wb_eq, h.co_eq,
   h.cs_eq, h.ar_eq⟩

public structure K1BtLoopInv (E : KittenSub) (ks : KittenState) (target_lvl te : BitVec 32)
    (st : KittenState) : Prop where
  sh : st.ShapesOk E
  te_le : te.toNat ≤ ks.trl_end.toNat
  unass_eq : st.unass.toNat + te.toNat = ks.nv.toNat
  eqs : K1BtUnchanged ks st
  kept_var : ∀ w < ks.nv.toNat, (∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = w) →
    st.lvlArr[w]? = ks.lvlArr[w]? ∧ st.rsn[w]? = ks.rsn[w]? ∧
    st.vals[2 * w]? = ks.vals[2 * w]? ∧ st.vals[2 * w + 1]? = ks.vals[2 * w + 1]?
  cleared_var : ∀ w < ks.nv.toNat, (¬ ∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = w) →
    st.lvlArr[w]? = some 0#32 ∧ st.rsn[w]? = some 0xFFFFFFFF#32 ∧
    st.vals[2 * w]? = some 0#8 ∧ st.vals[2 * w + 1]? = some 0#8
  popped_gt : ∀ i, te.toNat ≤ i → i < ks.trl_end.toNat →
    target_lvl.toNat < (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat

public theorem k1BtLoopInv_init {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {target_lvl : BitVec 32} (hE : E.Valid) (hinv : KittenInv E.cap P ks)
    (hmv : ks.max_v = E.mv32) : K1BtLoopInv E ks target_lvl ks.trl_end ks :=
  ⟨kittenInv_shapes_at hE hinv hmv, Nat.le_refl _, hinv.assign.unass_eq, k1BtUnchanged_refl ks,
   fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
   fun w hw hno => by
     have hsh := kittenInv_shapes_at hE hinv hmv
     have hcl := kittenInv_clauses_at hE hinv hmv
     have hz : ks.vals[2 * w]?.getD 0#8 = 0#8 := by
       by_cases hcz : ks.vals[2 * w]?.getD 0#8 = 0#8
       · exact hcz
       · obtain ⟨i, hi, hie⟩ := (hinv.assign.vals_nz_iff_trl (2 * w) (by omega)).mp hcz
         exact absurd ⟨i, hi, by simpa using hie⟩ hno
     have hzo := hinv.assign.unass_lvl_zero w hw hz
     have hz1 := kitten_vals_xor1_zero hinv (by omega : 2 * w < 2 * ks.nv.toNat) hz
     rw [show (2 * w) ^^^ 1 = 2 * w + 1 by
       rcases k1_nat_xor1_cases (2 * w) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega] at hz1
     have := hcl.nv_le
     have hv0_len : 2 * w < ks.vals.length := by rw [hsh.vals_len]; omega
     have hv1_len : 2 * w + 1 < ks.vals.length := by rw [hsh.vals_len]; omega
     have hl_len : w < ks.lvlArr.length := by rw [hsh.lvlArr_len]; omega
     have hr_len : w < ks.rsn.length := by rw [hsh.rsn_len]; omega
     rw [List.getElem?_eq_getElem hl_len, List.getElem?_eq_getElem hr_len] at hzo
     rw [List.getElem?_eq_getElem hv0_len] at hz; rw [List.getElem?_eq_getElem hv1_len] at hz1
     exact ⟨by rw [List.getElem?_eq_getElem hl_len]; simpa using hzo.1,
       by rw [List.getElem?_eq_getElem hr_len]; simpa using hzo.2,
       by rw [List.getElem?_eq_getElem hv0_len]; simpa using hz,
       by rw [List.getElem?_eq_getElem hv1_len]; simpa using hz1⟩,
   fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩

public theorem K1BtLoopInv.put_qsearch {E : KittenSub} {ks : KittenState}
    {target_lvl te : BitVec 32}
    {st : KittenState} (h : K1BtLoopInv E ks target_lvl te st) (qs : BitVec 32) :
    K1BtLoopInv E ks target_lvl te { st with qsearch := qs } :=
  ⟨{ h.sh with }, h.te_le, h.unass_eq, k1BtUnchanged_qsearch h.eqs qs, h.kept_var, h.cleared_var,
   h.popped_gt⟩

public theorem k1BtLoopInv_step {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {target_lvl te : BitVec 32} {st : KittenState} (hE : E.Valid) (hinv : KittenInv E.cap P ks)
    (hmv : ks.max_v = E.mv32) (hbt : K1BtLoopInv E ks target_lvl te st) (hpos : 0 < te.toNat)
    (hpop : target_lvl.toNat <
      (st.lvlArr[(ks.trl[te.toNat - 1]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) :
    let lit := ks.trl[te.toNat - 1]?.getD 0#32
    let v := (lit >>> 1).toNat
    let st' := { st with
      vals := (st.vals.set lit.toNat 0#8).set (lit ^^^ 1#32).toNat 0#8
      lvlArr := st.lvlArr.set v 0#32
      rsn := st.rsn.set v 0xFFFFFFFF#32
      unass := st.unass + 1#32 }
    K1BtLoopInv E ks target_lvl (te - 1#32) st' ∧
    ∀ qs, K1BtLoopInv E ks target_lvl (te - 1#32) { st' with qsearch := qs } := by
  intro lit v st'
  have hev := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [hsh.trl_len]; have := hinv.assign.trl_end_le; omega
  have hte1_lt : te.toNat - 1 < ks.trl_end.toNat := by have := hbt.te_le; omega
  have hlit_lt : lit.toNat < 2 * ks.nv.toNat :=
    hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hte1_lt htrl_len)
  have hv_eq : v = lit.toNat / 2 := (k1_bv32_div2_lt hlit_lt).1
  have hv_lt : v < ks.nv.toNat := by omega
  have hnl_eq : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by simp
  have hsh' : st'.ShapesOk E :=
    { hbt.sh with
      lvlArr_len := by simp [st', hbt.sh.lvlArr_len]
      rsn_len := by simp [st', hbt.sh.rsn_len]
      vals_len := by simp [st', hbt.sh.vals_len] }
  have hun_lt : st.unass.toNat + 1 < 2 ^ 32 := by have := hbt.unass_eq; omega
  have hte_sub : (te - 1#32).toNat = te.toNat - 1 := by
    have hle : (1#32 : BitVec 32) ≤ te := by change 1 ≤ te.toNat; omega
    rw [BitVec.toNat_sub_of_le hle]; rfl
  have hun' : st'.unass.toNat + (te - 1#32).toNat = ks.nv.toNat := by
    change (st.unass + 1#32).toNat + (te - 1#32).toNat = ks.nv.toNat
    rw [hte_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have := hbt.unass_eq; omega
  have hlvl_st : st'.lvlArr = st.lvlArr.set v 0#32 := rfl
  have hrsn_st : st'.rsn = st.rsn.set v 0xFFFFFFFF#32 := rfl
  have hvals_st : st'.vals = (st.vals.set lit.toNat 0#8).set (lit.toNat ^^^ 1) 0#8 := by
    dsimp only [st']; rw [hnl_eq]
  have hl_xor := k1_nat_xor1_cases lit.toNat
  have heqs' : K1BtUnchanged ks st' := k1BtUnchanged_step hbt.eqs lit (st.unass + 1#32)
  have hstep : K1BtLoopInv E ks target_lvl (te - 1#32) st' := by
    refine ⟨hsh', by rw [hte_sub]; omega, hun', heqs', ?_, ?_, ?_⟩
    · intro w hw ⟨i, hi, hiw⟩
      have hi' : i < te.toNat - 1 := by rw [hte_sub] at hi; exact hi
      have hne_v : w ≠ v := by
        rw [← hiw, hv_eq]
        exact kitten_trl_nodup_var_ne hsh hnv hinv.assign (Nat.lt_trans hi' (by omega)) hte1_lt
          (by omega)
      have hold := hbt.kept_var w hw ⟨i, by omega, hiw⟩
      rw [hlvl_st, hrsn_st, hvals_st, List.getElem?_set_ne (Ne.symm hne_v),
        List.getElem?_set_ne (Ne.symm hne_v)]
      rcases hl_xor with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨hold.1, hold.2.1,
        by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hold.2.2.1,
        by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hold.2.2.2⟩
    · intro w hw hnone; by_cases hwv : w = v
      · subst hwv
        rw [hlvl_st, hrsn_st, hvals_st, List.getElem?_set_self (by rw [hbt.sh.lvlArr_len]; omega),
          List.getElem?_set_self (by rw [hbt.sh.rsn_len]; omega)]
        have hv0_len : 2 * v < st.vals.length := by rw [hbt.sh.vals_len]; omega
        have hv1_len : 2 * v + 1 < st.vals.length := by rw [hbt.sh.vals_len]; omega
        rcases hl_xor with ⟨h0a, h1a⟩ | ⟨h0a, h1a⟩
        · have he0 : lit.toNat = 2 * v := by omega
          have he1 : lit.toNat + 1 = 2 * v + 1 := by omega
          exact ⟨rfl, rfl,
            by rw [h1a, he1, he0, List.getElem?_set_ne (by omega), List.getElem?_set_self hv0_len],
            by rw [h1a, he1, List.getElem?_set_self (by rw [List.length_set]; exact hv1_len)]⟩
        · have he0 : lit.toNat - 1 = 2 * v := by omega
          have he1 : lit.toNat = 2 * v + 1 := by omega
          exact ⟨rfl, rfl,
            by rw [h1a, he0, List.getElem?_set_self (by rw [List.length_set]; exact hv0_len)],
            by rw [h1a, he0, he1, List.getElem?_set_ne (by omega), List.getElem?_set_self hv1_len]⟩
      · have hnone_old : ¬ ∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = w := by
          rintro ⟨i, hi, hiw⟩; by_cases hie : i = te.toNat - 1
          · subst hie; exact hwv (by rw [hv_eq]; exact hiw.symm)
          · exact hnone ⟨i, by rw [hte_sub]; omega, hiw⟩
        have hold := hbt.cleared_var w hw hnone_old
        rw [hlvl_st, hrsn_st, hvals_st, List.getElem?_set_ne (Ne.symm hwv),
          List.getElem?_set_ne (Ne.symm hwv)]
        rcases hl_xor with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨hold.1, hold.2.1,
          by rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]; exact hold.2.2.1,
          by rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]; exact hold.2.2.2⟩
    · intro i hlo hhi; rw [hte_sub] at hlo; by_cases hie : i = te.toNat - 1
      · subst hie
        rw [(hbt.kept_var (lit.toNat / 2) (by omega) ⟨te.toNat - 1, by omega, rfl⟩).1] at hpop
        exact hpop
      · exact hbt.popped_gt i (by omega) hhi
  exact ⟨hstep, fun qs => hstep.put_qsearch qs⟩

public theorem k1BtLoopInv_finish {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {target_lvl te : BitVec 32} {st : KittenState} (hE : E.Valid) (hinv : KittenInv E.cap P ks)
    (hmv : ks.max_v = E.mv32) (hbt : K1BtLoopInv E ks target_lvl te st)
    (hsync_below : target_lvl = 0#32 ∨ KittenTrailSynced ks)
    (hexit : te = 0#32 ∨ ∃ i < te.toNat, i = te.toNat - 1 ∧
      (st.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat) :
    let st' := { st with
      trl_end := te
      prop := if te.toNat < st.prop.toNat then te else st.prop
      lvl := target_lvl }
    KittenInv E.cap P st' ∧ KittenTrailSynced st' ∧ st'.lvl = target_lvl ∧
    st'.trl_end.toNat ≤ ks.trl_end.toNat ∧ KittenBtPreserved ks st' ∧
    (∀ i < st'.trl_end.toNat,
      st'.trl[i]? = ks.trl[i]? ∧ st'.rsn[(st'.trl[i]?.getD 0#32).toNat / 2]? =
        ks.rsn[(st'.trl[i]?.getD 0#32).toNat / 2]? ∧
      (st'.lvlArr[(st'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat) := by
  intro st'
  have hev := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [hsh.trl_len]; have := hinv.assign.trl_end_le; omega
  have hkept_lvl : ∀ i < te.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
    intro i hi; rcases hexit with rfl | ⟨j, hj, _, hle⟩
    · simp at hi
    · have hj_lt := Nat.lt_of_lt_of_le hj hbt.te_le
      have hlj := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hj_lt htrl_len)
      rw [(hbt.kept_var _ (by omega) ⟨j, hj, rfl⟩).1] at hle
      exact Nat.le_trans (hinv.assign.trl_lvl_mono i j (by omega) hj_lt) hle
  have hsh' : st'.ShapesOk E := { hbt.sh with }
  have e := hbt.eqs
  have e_te : st'.trl_end = te := rfl
  have e_trl : st'.trl = ks.trl := e.trl_eq
  have e_la : st'.lvlArr = st.lvlArr := rfl
  have hpres : KittenBtPreserved ks st' :=
    ⟨e.nv_eq, e.nc_eq, e.inc_eq, e.alen_eq, e.acap_eq, e.na_eq, e.nk_eq, e.nan_eq, e.st_eq,
     e.ph_eq, e.op_eq, e.mv_eq, e.mo_eq, e.mc_eq, e.nq_eq, e.ht_eq, e.ass_eq, e.ana_eq,
     e.kl_eq, e.wh_eq, e.wn_eq, e.wb_eq, e.co_eq, e.cs_eq, e.ar_eq,
     fun _ _ => by dsimp only [st']; rw [e.fl_eq],
     fun i hi => by
       rw [e_te] at hi
       have hli := hinv.assign.trl_lt _
         (kitten_mem_trailLits_of_lt (Nat.lt_of_lt_of_le hi hbt.te_le) htrl_len)
       rw [e_la, e_trl]; exact (hbt.kept_var _ (by omega) ⟨i, hi, rfl⟩).1⟩
  have e_lvl : st'.lvl = target_lvl := rfl
  have e_un : st'.unass = st.unass := rfl
  have e_pr : st'.prop = if te.toNat < st.prop.toNat then te else st.prop := rfl
  have e_rs : st'.rsn = st.rsn := rfl
  have e_va : st'.vals = st.vals := rfl
  have hcl' : KittenClausesOk E P st' :=
    kittenClausesOk_cast hcl hpres.acap hpres.max_v hpres.max_orig hpres.max_cl
      hpres.nv hpres.nc hpres.alen hpres.nassump (Or.inl hpres.incons) hpres.assump
      hpres.clOff hpres.clSz hpres.arena (Or.inl hpres.nkl) (Or.inl hpres.nana)
      (Or.inl (by dsimp only [st']; exact e.fl_eq))
  have hw' : KittenWatchesOk st' := by
    obtain ⟨ch, hch_len, hch_nd, hch_wc, hch_bnd⟩ := hinv.watches
    refine ⟨ch, hpres.nv ▸ hch_len, hch_nd, fun l hl => ?_, fun l hl w hw => ?_⟩
    · rw [hpres.nv] at hl; rw [hpres.wnext, hpres.whead]; exact hch_wc l hl
    · rw [hpres.nv] at hl
      simp only [kittenClauseSize, kittenClauseOff, kittenClauseLits, hpres.nv, hpres.nc,
        hpres.clSz, hpres.clOff, hpres.arena, hpres.wblit]; exact hch_bnd l hl w hw
  have hkept_vals : ∀ l, (∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = l / 2) →
      st.vals[l]? = ks.vals[l]? ∧ st.vals[l ^^^ 1]? = ks.vals[l ^^^ 1]? := fun l hex => by
    obtain ⟨i, hi, hiv⟩ := hex
    have := hinv.assign.trl_lt _
      (kitten_mem_trailLits_of_lt (Nat.lt_of_lt_of_le hi hbt.te_le) htrl_len)
    have hkv := hbt.kept_var (l / 2) (by omega) ⟨i, hi, hiv⟩
    rcases k1_nat_xor1_cases l with ⟨he, hx⟩ | ⟨he, hx⟩
    · have h0 : 2 * (l / 2) = l := by omega
      have h1 : 2 * (l / 2) + 1 = l + 1 := by omega
      exact ⟨by rw [← h0]; exact hkv.2.2.1, by rw [hx, ← h1]; exact hkv.2.2.2⟩
    · have h0 : 2 * (l / 2) = l - 1 := by omega
      have h1 : 2 * (l / 2) + 1 = l := by omega
      exact ⟨by rw [← h1]; exact hkv.2.2.2, by rw [hx, ← h0]; exact hkv.2.2.1⟩
  have hcleared_vals : ∀ l, l / 2 < ks.nv.toNat →
      (¬ ∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = l / 2) →
      st.vals[l]? = some 0#8 ∧ st.vals[l ^^^ 1]? = some 0#8 := fun l hl hno => by
    have hcv := hbt.cleared_var (l / 2) hl hno
    rcases k1_nat_xor1_cases l with ⟨he, hx⟩ | ⟨he, hx⟩
    · have h0 : 2 * (l / 2) = l := by omega
      have h1 : 2 * (l / 2) + 1 = l + 1 := by omega
      exact ⟨by rw [← h0]; exact hcv.2.2.1, by rw [hx, ← h1]; exact hcv.2.2.2⟩
    · have h0 : 2 * (l / 2) = l - 1 := by omega
      have h1 : 2 * (l / 2) + 1 = l := by omega
      exact ⟨by rw [← h1]; exact hcv.2.2.2, by rw [hx, ← h0]; exact hcv.2.2.1⟩
  have hsync' : KittenTrailSynced st' := fun i hi => by
    rw [e_te] at hi; have hi_ks := Nat.lt_of_lt_of_le hi hbt.te_le
    let l := (ks.trl[i]?.getD 0#32).toNat; have hp := hkept_vals l ⟨i, hi, rfl⟩
    change st'.vals[(st'.trl[i]?.getD 0#32).toNat]? = some 1#8 ∧
      st'.vals[(st'.trl[i]?.getD 0#32).toNat ^^^ 1]? = some 2#8
    rw [e_trl, e_va]; change st.vals[l]? = some 1#8 ∧ st.vals[l ^^^ 1]? = some 2#8
    rw [hp.1, hp.2]
    rcases hsync_below with rfl | hsy
    · have hl_lt := hinv.assign.trl_lt l (kitten_mem_trailLits_of_lt hi_ks htrl_len)
      have h0 :=
        hinv.assign.lvl0_ok i hi_ks
          (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (hkept_lvl i hi)))
      exact ⟨h0.1, h0.2.1⟩
    · exact hsy i hi_ks
  have hpf : kittenTrailLits st' <+: kittenTrailLits ks := by
    unfold kittenTrailLits; rw [e_te, e_trl]
    exact List.IsPrefix.map BitVec.toNat (List.take_prefix_take_left hbt.te_le)
  have hba' : KittenBaseAssignOk P st' := by
    refine ⟨by rw [e_te, hpres.nv]; exact Nat.le_trans hbt.te_le hinv.assign.trl_end_le,
      by rw [e_pr, e_te]; split <;> omega, by rw [e_un, e_te, hpres.nv]; exact hbt.unass_eq,
      ?_, ?_, ?_, hinv.assign.trl_nodup.sublist (hpf.map (· / 2)).sublist,
      fun l hl => hpres.nv ▸ hinv.assign.trl_lt l (hpf.subset hl), ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl; rw [hpres.nv] at hl; rw [e_va]
      by_cases hex : ∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = l / 2
      · rw [(hkept_vals l hex).1]; exact hinv.assign.vals_dom l hl
      · rw [(hcleared_vals l (by omega) hex).1]; left; rfl
    · intro l hl; rw [hpres.nv] at hl; rw [e_va]
      by_cases hex : ∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = l / 2
      · have hp := hkept_vals l hex; rw [hp.1, hp.2]; exact hinv.assign.vals_neg_iff l hl
      · have hp := hcleared_vals l (by omega) hex; rw [hp.1, hp.2]; simp
    · intro l hl; rw [hpres.nv] at hl; rw [e_va, e_te, e_trl]
      by_cases hex : ∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = l / 2
      · obtain ⟨i, hi, hiv⟩ := hex
        exact ⟨fun _ => ⟨i, hi, hiv⟩, fun _ => by
          rw [(hkept_vals l ⟨i, hi, hiv⟩).1]
          exact (hinv.assign.vals_nz_iff_trl l hl).mpr ⟨i, Nat.lt_of_lt_of_le hi hbt.te_le, hiv⟩⟩
      · have hp := hcleared_vals l (by omega) hex
        exact ⟨fun hnz => absurd (by rw [hp.1]; rfl) hnz, fun h => absurd h hex⟩
    · intro v hv; rw [hpres.nv] at hv; rw [e_la, e_lvl]
      by_cases hex : ∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = v
      · obtain ⟨i, hi, rfl⟩ := hex; rw [(hbt.kept_var _ hv ⟨i, hi, rfl⟩).1]; exact hkept_lvl i hi
      · rw [(hbt.cleared_var v hv hex).1]; simp
    · intro v hv hz; rw [hpres.nv] at hv; rw [e_va] at hz; rw [e_la, e_rs]
      by_cases hex : ∃ i < te.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = v
      · exfalso; obtain ⟨i, hi, hiv⟩ := hex; rw [(hbt.kept_var v hv ⟨i, hi, hiv⟩).2.2.1] at hz
        exact (hinv.assign.vals_nz_iff_trl (2 * v) (by omega)).mpr ⟨i,
          Nat.lt_of_lt_of_le hi hbt.te_le, by omega⟩ hz
      · have hcv := hbt.cleared_var v hv hex; rw [hcv.1, hcv.2.1]; exact ⟨rfl, rfl⟩
    · intro i j hij hj; rw [e_te] at hj; rw [e_la, e_trl]
      have hi_ks := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hij hj) hbt.te_le
      have hj_ks := Nat.lt_of_lt_of_le hj hbt.te_le
      have hli := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi_ks htrl_len)
      have hlj := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hj_ks htrl_len)
      rw [(hbt.kept_var _ (by omega) ⟨i, by omega, rfl⟩).1,
        (hbt.kept_var _ (by omega) ⟨j, hj, rfl⟩).1]
      exact hinv.assign.trl_lvl_mono i j hij hj_ks
    · intro i j hji hi hpos heq; rw [e_te] at hi; rw [e_la, e_trl] at hpos heq; rw [e_trl, e_rs]
      have hi_ks := Nat.lt_of_lt_of_le hi hbt.te_le
      have hj_ks := Nat.lt_of_lt_of_le (Nat.lt_trans hji hi) hbt.te_le
      have hli := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi_ks htrl_len)
      have hlj := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hj_ks htrl_len)
      have hki := hbt.kept_var _ (by omega) ⟨i, hi, rfl⟩
      have hkj := hbt.kept_var _ (by omega) ⟨j, Nat.lt_trans hji hi, rfl⟩
      rw [hki.1] at hpos heq; rw [hkj.1] at heq; rw [hki.2.1]
      exact hinv.assign.dec_earliest i j hji hi_ks hpos heq
    · intro i hi; dsimp only; intro hl0; rw [e_te] at hi
      have hi_ks := Nat.lt_of_lt_of_le hi hbt.te_le
      let l := (ks.trl[i]?.getD 0#32).toNat
      have hl_lt := hinv.assign.trl_lt l (kitten_mem_trailLits_of_lt hi_ks htrl_len)
      rw [e_la, e_trl] at hl0; change st.lvlArr[l / 2]?.getD 0#32 = 0#32 at hl0
      rw [(hbt.kept_var (l / 2) (by omega) ⟨i, hi, rfl⟩).1] at hl0
      have h0 := hinv.assign.lvl0_ok i hi_ks hl0; have hsy := hsync' i (by rw [e_te]; exact hi)
      exact ⟨hsy.1, hsy.2, by rw [e_trl]; exact h0.2.2⟩
  have hre' : KittenReasonOk st' := fun i hi => by
    rw [e_te] at hi; have hi_ks := Nat.lt_of_lt_of_le hi hbt.te_le
    let l := (ks.trl[i]?.getD 0#32).toNat
    have hl_lt := hinv.assign.trl_lt l (kitten_mem_trailLits_of_lt hi_ks htrl_len)
    have hkv := hbt.kept_var (l / 2) (by omega) ⟨i, hi, rfl⟩
    change let l := (st'.trl[i]?.getD 0#32).toNat; let r := st'.rsn[l / 2]?.getD 0#32; _
    rw [e_trl, e_rs, hkv.2.1, hpres.nc]
    have hcl_eq : ∀ c, kittenClauseLits st' c = kittenClauseLits ks c := fun c => by
      unfold kittenClauseLits kittenClauseOff kittenClauseSize
      rw [hpres.clOff, hpres.clSz, hpres.arena]
    rcases hinv.reasons i hi_ks with hnone | ⟨hr_lt, hmem, hoth⟩
    · exact Or.inl hnone
    · right; rw [hcl_eq]; exact ⟨hr_lt, hmem, hoth⟩
  refine ⟨kittenInv_of_sub hE hsh' hcl' hw' hba' hre', hsync', e_lvl, e_te ▸ hbt.te_le, hpres,
    fun i hi => ?_⟩
  rw [e_te] at hi; have hi_ks := Nat.lt_of_lt_of_le hi hbt.te_le
  have hl_lt := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi_ks htrl_len)
  have hkv := hbt.kept_var _ (by omega) ⟨i, hi, rfl⟩
  rw [e_trl, e_rs, e_la, hkv.2.1, hkv.1]; exact ⟨rfl, rfl, hkept_lvl i hi⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
