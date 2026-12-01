/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proof.Full
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecBridge
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proof.Kitten.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Kitten.LemmasTrail
import LeanQbe.T.Examples.Kissat.Proof.Kitten.Mem
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.SatNv1
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.SlabLayout
import Kraken.SeparationTactics

/-!
# Concrete `Mem 64` & Parametric Small-SAT UNSAT Non-Vacuity for Kitten (`Proof.Kitten.KittenNv`)

Provides real, kernel-checked `ret = 20#64` non-vacuity witnesses (`<= std3`, `0 unsafe`,
`0 sorry`, `0 maxHeartbeats`) discharging `kitten_init` + `kitten_add_clause` + `kitten_solve`
against `Proof.Full.full_moduleOk`:

1. `kitten_unit_contra_nv`: parametric `FullMem`-free witness proving that for any valid
   `KittenHdrOk` workspace (`1 ≤ nv`, `gu[33]? = some 0xFFFFFFFF#32`), adding a contradictory
   unit pair `[[l], [l ^^^ 1#32]]` (`[[+1], [-1]]` in DIMACS) and calling `kitten_solve` MUST
   return `r = 20#64`.
2. `kitten_nv_unsat`: standalone concrete `128 KiB` `Mem 64` witness (`nvK6InitMem`) discharging
   `kitten_init(nvK6Hp, 1#32)` + `kitten_add_clause([0#32], 1#32)` +
   `kitten_add_clause([1#32], 1#32)` + `kitten_solve(nvK6Hp, 16384#64)` directly from
   `Proof.Full.full_moduleOk`, proving `r = 20#64`, `∀ β, ¬ (β 0 = true ∧ β 0 = false)`,
   and restored workspace ownership (`XPost := False`).

## CEC v2 `M2d`/`M2e` Small Equivalent Miter Design Note (`ret = 20` on Kitten & Kissat)
Note that `cec_cone_refute` skips SAT calls when `cec_strash_step` folds `lhs == rhs` (e.g.
1-gate `aig_xor(pi1, pi1)`). The minimal 2-PI, 2-gate miter preserved in `new_aig` is:
`n_pi = 2` (`pi1=2, pi2=4`), `g3 = and(2, 4)` (`lit 6`), `g4 = and(3, 6)`
(`lit 8 = ¬pi1 ∧ (pi1 ∧ pi2)`),
`outs = [(8, 0)]`, `hintsBs = []`. `cec_check_empty_hints` folds `acc = 8`, `n_cone = 2`,
calling `cec_cone_refute_kitten` when `sub_avail ≥ 524288` (or `cec_cone_refute_kissat` when
`< 524288`). Both refute the 4-var 7-clause Tseitin CNF at level-0 BCP (`ret = 20`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten.KittenNv

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proof
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Full
open LeanQbe.T.Examples.Kissat.Proof.Kitten
open LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

open K6MemATactics K6PtrTactics
open scoped K6MemATactics K6PtrTactics

public section

/-! ## 1. `Src.Kitten` Membership in `Src.Full.kissatModule.fns` -/

private theorem kittenInitFn_mem :
    (⟨"kitten_init", [i64, i32], [], kitten_init_body⟩ : Fn) ∈ kissatModule.fns := by
  have hmem : (⟨"kitten_init", [i64, i32], [], kitten_init_body⟩ : Fn) ∈ Src.Kitten.fns :=
    List.mem_of_getElem? (rfl : Src.Kitten.fns[2]? = some _)
  rw [kissatModule_fns]; unfold kissatFns
  iterate 10 apply List.mem_append_left
  exact List.mem_append_right _ hmem

private theorem kittenAddClauseFn_mem :
    (⟨"kitten_add_clause", [i64, i64, i32], [.bool], kitten_add_clause_body⟩ : Fn) ∈
      kissatModule.fns := by
  have hmem :
      (⟨"kitten_add_clause", [i64, i64, i32], [.bool], kitten_add_clause_body⟩ : Fn) ∈
        Src.Kitten.fns :=
    List.mem_of_getElem? (rfl : Src.Kitten.fns[5]? = some _)
  rw [kissatModule_fns]; unfold kissatFns
  iterate 10 apply List.mem_append_left
  exact List.mem_append_right _ hmem

private theorem kittenSolveFn_mem :
    (⟨"kitten_solve", [i64, i64], [i64], kitten_solve_body⟩ : Fn) ∈ kissatModule.fns := by
  have hmem : (⟨"kitten_solve", [i64, i64], [i64], kitten_solve_body⟩ : Fn) ∈ Src.Kitten.fns :=
    List.mem_of_getElem? (rfl : Src.Kitten.fns[11]? = some _)
  rw [kissatModule_fns]; unfold kissatFns
  iterate 10 apply List.mem_append_left
  exact List.mem_append_right _ hmem

/-! ## 2. Parametric Unit-Clause `kitten_add_clause` & `kitten_unit_contra_nv` -/

private theorem k6_vals_zero_of_trl_end_zero {L : K6Layout} {P : (Nat → Bool) → Prop}
    {ks : K6State} (hinv : K6Inv L P ks) (htrl0 : ks.trl_end = 0#32)
    {l : Nat} (hl : l < 2 * ks.nv.toNat) :
    ks.vals[l]? = some 0#8 := by
  have h0 : ks.vals[l]?.getD 0#8 = 0#8 :=
    Classical.byContradiction fun hne => by
      obtain ⟨i, hi, _⟩ := (hinv.assign.vals_nz_iff_trl l hl).mp hne
      rw [htrl0] at hi
      simp at hi
  have hl_len : l < ks.vals.length := by
    have hle := hinv.clauses.nv_le
    rw [hinv.shapes.vals_len]
    omega
  rw [List.getElem?_eq_getElem hl_len] at h0 ⊢
  exact congrArg some h0

private theorem k6_u8_of_sw32_2 {b : BitVec 8}
    (h : BitVec.setWidth 32 b = 2#32) : b = 2#8 := by
  have h1 := congrArg BitVec.toNat h
  have hlt := b.isLt
  exact BitVec.eq_of_toNat_eq (by simp at h1 ⊢; omega)

private theorem k6_u8_of_sw32_0 {b : BitVec 8}
    (h : BitVec.setWidth 32 b = 0#32) : b = 0#8 := by
  have h1 := congrArg BitVec.toNat h
  have hlt := b.isLt
  exact BitVec.eq_of_toNat_eq (by simp at h1 ⊢; omega)

private theorem k6_hwm_clean_of_range {L : K6Layout} {hw0 hw' : BitVec 32} {ks ks' : K6State}
    (hhwm : K6HwmClean L hw0 ks) (hmv_eq : ks'.max_v = ks.max_v)
    (hfin : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      (hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ v, hw'.toNat ≤ v → v < ks.max_v.toNat →
          ks'.lvlArr[v]? = ks.lvlArr[v]? ∧ ks'.rsn[v]? = ks.rsn[v]? ∧
          ks'.flags[v]? = ks.flags[v]? ∧ ks'.vals[2 * v]? = ks.vals[2 * v]? ∧
          ks'.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧
          ks'.whead[2 * v]? = ks.whead[2 * v]? ∧
          ks'.whead[2 * v + 1]? = ks.whead[2 * v + 1]?)) :
    K6HwmClean L hw' ks' := by
  rcases hfin with ⟨rfl, rfl⟩ | ⟨hne, hle1, hle2, heq⟩
  · exact Or.inl rfl
  · rcases hhwm with rfl | ⟨h1, h2, h3, _, hcl⟩
    · exact absurd rfl hne
    · refine Or.inr ⟨hmv_eq ▸ h1, hmv_eq ▸ h2, hmv_eq ▸ h3, hmv_eq ▸ hle2, fun v hvw hvm => ?_⟩
      rw [hmv_eq] at hvm
      have ha := heq v hvw hvm; have hc := hcl v (Nat.le_trans hle1 hvw) hvm
      rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2]
      exact hc

private theorem k6_hwm_eq_of_assign {ks : K6State} {lit rsn : BitVec 32}
    {hw : Nat} (hlit : lit.toNat / 2 < hw) :
    let st := k6AssignStep ks lit rsn
    ∀ v, hw ≤ v → v < ks.max_v.toNat →
      st.lvlArr[v]? = ks.lvlArr[v]? ∧ st.rsn[v]? = ks.rsn[v]? ∧
      st.flags[v]? = ks.flags[v]? ∧ st.vals[2 * v]? = ks.vals[2 * v]? ∧
      st.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧ st.whead[2 * v]? = ks.whead[2 * v]? ∧
      st.whead[2 * v + 1]? = ks.whead[2 * v + 1]? := fun v hv _ => by
  have hdiv : (lit >>> 1).toNat = lit.toNat / 2 := by
    rw [show (lit >>> 1) = lit >>> (1 : Nat) from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
  dsimp only [k6AssignStep]; rw [hdiv, show (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 from by simp]
  rcases k6_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;>
    exact ⟨List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega),
      by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
      by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)], rfl, rfl⟩

private theorem kitten_add_clause_unit_wp_aux
    {h : FullHdr} {hp lits_ptr : BitVec 64} {avail maxV nv : Nat}
    {P : (Nat → Bool) → Prop} {gu scr : List (BitVec 32)} {lit : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hkLive : KittenLive P h hp avail maxV nv gu scr)
    (hlit_bd : lit.toNat < 2 * nv)
    (hent : kittenSemEntails P [lit.toNat])
    (hval_or :
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).vals[lit.toNat]? =
        some 0#8 ∨
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).vals[lit.toNat]? =
        some 2#8)
    (hm : (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆
      array (t := i32) lits_ptr [lit] ⋆ R) m)
    (hQ : ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      let ks := kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr
      let ks' := kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'
      KittenLive P h hp avail maxV nv gu' scr' →
      (ks.vals[lit.toNat]? = some 0#8 →
        ks'.incons = ks.incons ∧ ks'.vals[(lit ^^^ 1#32).toNat]? = some 2#8) →
      (ks.vals[lit.toNat]? = some 2#8 → ks'.incons ≠ 0#32) →
      (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu' scr' ⋆
        array (t := i32) lits_ptr [lit] ⋆ R) m' →
      Q (true, ()) m') :
    Func.wp fullEnv kitten_add_clause_body (hp, lits_ptr, 1#32, ()) m Q X := by
  have hMaxV : fullEnv.Has "kitten_max_vars" m6MaxVSpec :=
    Spec.has_kitten_max_vars fullEnv_sat_proofKitten
  have hAssign : fullEnv.Has "kitten_assign" k6AssignSpec :=
    Spec.has_kitten_assign fullEnv_sat_proofKitten
  have hk := hkLive.hdrOk
  have hgu_len := hkLive.gu_len
  have hscr_len := hkLive.scr_len
  let c := cfgOfKittenHdr h hp avail maxV hk
  have hm_parts :
      (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆
        (array (t := i32) lits_ptr [lit] ⋆ R)) m := sep_cast hm (by ac_rfl)
  obtain ⟨s0, hlok, hs_gu, hs_scr, htoh, hm_full⟩ :=
    kittenWorkMem_to_fullMem_parts hk hgu_len hscr_len hm_parts
  let s := s0.withHdr h
  let L := k6LayoutOfCap c.scratch_cap hk.scr_ge hk.scratch_cap_lt
  have hL : toKittenLayout L = kittenLayoutOfCap h.scratch_cap.toNat :=
    toKittenLayout_k6LayoutOfCap hk.scr_ge hk.scratch_cap_lt
  let ks := k6StateOfScratch L scr
  have hks_eq : toKittenState ks =
      kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr := by
    rw [← hL, toKittenState_ofScratch]
  have hinv : K6Inv L P ks := by rw [k6Inv_iff, hks_eq]; exact hkLive.inv
  have hsync : K6TrailSynced ks := by rw [k6TrailSynced_iff, hks_eq]; exact hkLive.trailSynced
  have hlvl0 : ks.lvl = 0#32 := by have h0 := hkLive.lvl_zero; rw [← hks_eq] at h0; exact h0
  have hnv_eq_bv : ks.nv = BitVec.ofNat 32 nv := by
    have h0 := hkLive.nv_eq; rw [← hks_eq] at h0; exact h0
  have hna0 : ks.nassump = 0#32 := by
    have h0 := hkLive.nassump_zero; rw [← hks_eq] at h0; exact h0
  have hhwm0 : K6HwmClean L (gu[33]?.getD 0#32) ks := by
    rw [k6HwmClean_iff, hks_eq]; exact hkLive.hwmClean
  have hnv_lt_cap : nv ≤ 8192 := by
    have hm1 := hkLive.nv_le
    have hm2 : maxV = k6MaxV h.scratch_cap.toNat := by rw [hk.maxV_eq]; rfl
    have hm3 := (k6MaxV_bounds hk.scr_ge).2.1
    omega
  have hnv_nat : ks.nv.toNat = nv := by
    rw [hnv_eq_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hxl0 : lit.toNat < 2 * ks.nv.toNat := by omega
  let E : K6Sub := ⟨L, ks.max_v.toNat, hinv.heff⟩
  have hsub_eq : k6SubOf L ks.max_v.toNat = E := k6SubOf_eq E
  have hsh : ks.ShapesOk E := hsub_eq ▸ hinv.shapes
  have hcl : K6ClausesOk E P ks := hsub_eq ▸ hinv.clauses
  have hmE := E.effV_bounds
  have hmv_ks : ks.max_v = E.mv32 := hcl.max_v_eq
  have hnv_le : ks.nv.toNat ≤ E.effV := hcl.nv_le
  have hxl0_sz : lit.toNat < sz2V E := by unfold sz2V; omega
  have hL_scr : L.scrLen = h.scratch_cap.toNat :=
    k6LayoutOfCap_scrLen hk.scr_ge hk.scratch_cap_lt
  have hkbase : L.k6Base ≤ scr.length := by
    rw [hscr_len, ← hL_scr]; unfold K6Layout.scrLen; omega
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkbase
  have hscr_c : c.scratch_cap < 2 ^ 64 := by
    have := c.hscr; unfold dimacsBound at this; omega
  have hmv32 : ((BitVec.ofNat 64 (k6MaxV c.scratch_cap)).setWidth 32) = L.mv32 := by
    have hm_le := (k6MaxV_bounds hk.scr_ge).2.1
    change ((BitVec.ofNat 64 (k6MaxV c.scratch_cap)).setWidth 32) =
      (k6LayoutOfCap c.scratch_cap hk.scr_ge hk.scratch_cap_lt).mv32
    unfold K6Layout.mv32 k6LayoutOfCap; dsimp only
    apply BitVec.eq_of_toNat_eq; bv_omega
  have hp_eq : hp = c.hdr := rfl
  have hg_eq : h.glue_used = c.pGlueUsed := (cfgOfKittenHdr_pGlueUsed hk).symm
  have hs_eq : h.scratch_buf = c.pScratchBuf := (cfgOfKittenHdr_pScratchBuf hk).symm
  let R_work : Mem 64 → Prop :=
    region (c.hdr + 1152#64) (c.pGlueUsed.toNat - (c.hdr.toNat + 1152)) ⋆
    region (c.pGlueUsed + 256#64) (c.pScratchBuf.toNat - (c.pGlueUsed.toNat + 256)) ⋆
    region (c.pScratchBuf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
      ((c.hdr.toNat + avail) - (c.pScratchBuf.toNat + 4 * h.scratch_cap.toNat))
  have hm_unfold :
      (array64 (c.hdr + 32) (hdrTailWords c s) ⋆ array (t := i32) c.pScratchBuf scr ⋆
        array (t := i32) c.pGlueUsed gu ⋆ array (t := i32) lits_ptr [lit] ⋆
        (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc)
          s.core.d_cur s.core.d_val ⋆ R_work ⋆ R)) m := by
    have hhdr : Eq (h.At hp) =
        (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc)
          s.core.d_cur s.core.d_val ⋆ array64 (c.hdr + 32) (hdrTailWords c s)) := by
      have hs := (fullHdr_bytes_sep c s).symm
      rw [htoh] at hs
      rwa [hp_eq]
    have hm1 := hm_parts
    rw [hhdr] at hm1
    have hwk : kittenWorkMem h hp avail gu scr =
        (region (c.hdr + 1152#64) (c.pGlueUsed.toNat - (c.hdr.toNat + 1152)) ⋆
          array (t := i32) c.pGlueUsed gu ⋆
          region (c.pGlueUsed + 256#64) (c.pScratchBuf.toNat - (c.pGlueUsed.toNat + 256)) ⋆
          array (t := i32) c.pScratchBuf scr ⋆
          region (c.pScratchBuf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
            ((c.hdr.toNat + avail) - (c.pScratchBuf.toNat + 4 * h.scratch_cap.toNat))) := by
      unfold kittenWorkMem; rw [← hg_eq, ← hs_eq, hp_eq]
    rw [hwk] at hm1
    dsimp only [R_work]
    exact sep_ac hm1
  have hgu33_len : 33 < gu.length := by omega
  let hw0 := gu[33]
  have hgu33_eq : gu[33]? = some hw0 := List.getElem?_eq_getElem hgu33_len
  have hhwm0' : K6HwmClean L hw0 ks := by simpa [hw0, hgu33_eq] using hhwm0
  change Func.wp fullEnv kitten_add_clause_body (c.hdr, lits_ptr, 1#32, ()) m Q X
  c0_hsteps_nogrp
  refine wp_join_state1 (t := i32) (α := List (BitVec 32) × BitVec 32) Prod.snd
    (fun st m' => st.1.length = 64 ∧
      (∀ i < 64, i ≠ 33 → st.1[i]? = gu[i]?) ∧ st.1[33]? = some st.2 ∧
      (hw0 = 0xFFFFFFFF#32 ∧ st.2 = 0xFFFFFFFF#32 ∨
        hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ st.2.toNat ∧ st.2.toNat ≤ E.effV ∧
          lit.toNat / 2 + 1 ≤ st.2.toNat) ∧
      (array64 (c.hdr + 32) (hdrTailWords c s) ⋆ array (t := i32) c.pScratchBuf scr ⋆
        array (t := i32) c.pGlueUsed st.1 ⋆ array (t := i32) lits_ptr [lit] ⋆
        (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc)
          s.core.d_cur s.core.d_val ⋆ R_work ⋆ R)) m') ?_ ?_
  · rintro Jgu ⟨gu', hw'⟩ m1 ⟨hgu'_len, _, hgu'_33, hhwm_rel, hm1⟩
    c0_hsteps_nogrp
    refine k6_maxV_call_step hMaxV hscr_c ?_
    have hm1' := hm1
    have hscr_len' : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
    rw [array_scratch_eq_k6 hscr_len'] at hm1'
    have hsub_slab : k6SubOfSlab L (scr.drop L.k6Base) = E := by
      unfold k6SubOfSlab; exact hsub_eq
    rw [hsub_slab] at hm1'
    have hmA :
        (K6MemA E (L.kPtr c.pScratchBuf) ks ⋆
          (array (t := i32) c.pScratchBuf (scr.take L.k6Base) ⋆
            array64 (c.hdr + 32) (hdrTailWords c s) ⋆
            array (t := i32) c.pGlueUsed gu' ⋆ array (t := i32) lits_ptr [lit] ⋆
            (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc)
              s.core.d_cur s.core.d_val ⋆ R_work ⋆ R))) m1 :=
      k6Mem_to_amem hsh (sep_cast hm1' (by ac_rfl))
    have finish_unit := fun (ks' : K6State) {m' : Mem 64}
        (hm' :
          (K6MemA E (L.kPtr c.pScratchBuf) ks' ⋆
            (array (t := i32) c.pScratchBuf (scr.take L.k6Base) ⋆
              array64 (c.hdr + 32) (hdrTailWords c s) ⋆
              array (t := i32) c.pGlueUsed gu' ⋆ array (t := i32) lits_ptr [lit] ⋆
              (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc)
                s.core.d_cur s.core.d_val ⋆ R_work ⋆ R))) m')
        (hinv' : K6Inv L P ks') (hmv' : ks'.max_v = E.mv32)
        (hsync' : K6TrailSynced ks') (hlvl' : ks'.lvl = 0#32)
        (hnv' : ks'.nv = ks.nv) (hna' : ks'.nassump = ks.nassump)
        (hhwm' : K6HwmClean L (gu'[33]?.getD 0#32) ks')
        (h0_post : ks.vals[lit.toNat]? = some 0#8 →
          ks'.incons = ks.incons ∧ ks'.vals[(lit ^^^ 1#32).toNat]? = some 2#8)
        (h2_post : ks.vals[lit.toNat]? = some 2#8 → ks'.incons ≠ 0#32) => by
      obtain ⟨hsh', hm''⟩ := k6MemA_to_mem hm'
      let scr' := scr.take L.k6Base ++ ks'.toSlab
      have hscr'_len : scr'.length = h.scratch_cap.toNat := by
        dsimp only [scr']
        rw [List.length_append, htk_len, ks'.toSlab_length hsh', ← hL_scr]
        change L.k6Base + L.slabLen = L.scrLen
        unfold K6Layout.scrLen K6Layout.slabLen; omega
      have hks'_eq : k6StateOfScratch L scr' = ks' := by
        unfold k6StateOfScratch
        rw [k6_slab_drop_exact _ _ htk_len, K6State.ofSlab_toSlab hsh' hmv']
      have hks'_to :
          kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr' =
            toKittenState ks' := by
        rw [← hks'_eq, ← hL, toKittenState_ofScratch]
      have hlive' : KittenLive P h hp avail maxV nv gu' scr' :=
        { hdrOk := hk
          nv_le := hkLive.nv_le
          gu_len := hgu'_len
          scr_len := hscr'_len
          inv := by rw [hks'_to]; exact k6Inv_iff.mp hinv'
          trailSynced := by rw [hks'_to]; exact k6TrailSynced_iff.mp hsync'
          lvl_zero := by rw [hks'_to]; exact hlvl'
          nv_eq := by rw [hks'_to]; exact hnv'.trans hnv_eq_bv
          nassump_zero := by rw [hks'_to]; exact hna'.trans hna0
          hwmClean := by rw [hks'_to]; exact k6HwmClean_iff.mp hhwm' }
      have hm_scr' :
          (array (t := i32) c.pScratchBuf scr' ⋆
            (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
              array (t := i32) c.pGlueUsed gu' ⋆ array (t := i32) lits_ptr [lit] ⋆
              (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc)
                s.core.d_cur s.core.d_val ⋆ R_work ⋆ R))) m' := by
        change (array (t := i32) c.pScratchBuf (scr.take L.k6Base ++ ks'.toSlab) ⋆ _) m'
        rw [← k6_append_eq_array_scratch htk_len hsh']
        exact sep_cast hm'' (by ac_rfl)
      have hm_out :
          (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu' scr' ⋆
            array (t := i32) lits_ptr [lit] ⋆ R) m' := by
        have hm1 :
            ((dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc)
                s.core.d_cur s.core.d_val ⋆ array64 (c.hdr + 32) (hdrTailWords c s)) ⋆
              array (t := i32) c.pGlueUsed gu' ⋆ array (t := i32) c.pScratchBuf scr' ⋆
              R_work ⋆ array (t := i32) lits_ptr [lit] ⋆ R) m' :=
          sep_cast hm_scr' (by ac_rfl)
        rw [fullHdr_bytes_sep c s, htoh, ← hp_eq] at hm1
        have hwk' :
            (region (c.hdr + 1152#64) (c.pGlueUsed.toNat - (c.hdr.toNat + 1152)) ⋆
              array (t := i32) c.pGlueUsed gu' ⋆
              region (c.pGlueUsed + 256#64) (c.pScratchBuf.toNat - (c.pGlueUsed.toNat + 256)) ⋆
              array (t := i32) c.pScratchBuf scr' ⋆
              region (c.pScratchBuf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
                ((c.hdr.toNat + avail) - (c.pScratchBuf.toNat + 4 * h.scratch_cap.toNat))) =
            kittenWorkMem h hp avail gu' scr' := by
          unfold kittenWorkMem; rw [← hg_eq, ← hs_eq, hp_eq]
        dsimp only [R_work] at hm1
        have hm2 :
            (Eq (h.At hp) ⋆
              (region (c.hdr + 1152#64) (c.pGlueUsed.toNat - (c.hdr.toNat + 1152)) ⋆
                array (t := i32) c.pGlueUsed gu' ⋆
                region (c.pGlueUsed + 256#64) (c.pScratchBuf.toNat - (c.pGlueUsed.toNat + 256)) ⋆
                array (t := i32) c.pScratchBuf scr' ⋆
                region (c.pScratchBuf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
                  ((c.hdr.toNat + avail) - (c.pScratchBuf.toNat + 4 * h.scratch_cap.toNat))) ⋆
              array (t := i32) lits_ptr [lit] ⋆ R) m' := sep_ac hm1
        rwa [hwk'] at hm2
      refine hQ gu' scr' m' hlive' (fun h0 => ?_) (fun h2 => ?_) hm_out
      · have h0' : ks.vals[lit.toNat]? = some 0#8 := by rwa [← hks_eq] at h0
        have hp0 := h0_post h0'
        simpa [hks'_to, ← hks_eq, toKittenState] using hp0
      · have h2' : ks.vals[lit.toNat]? = some 2#8 := by rwa [← hks_eq] at h2
        simpa [hks'_to, toKittenState] using h2_post h2'
    have hhwm_id : K6HwmClean L (gu'[33]?.getD 0#32) ks := by
      rw [hgu'_33, Option.getD_some]
      refine k6_hwm_clean_of_range hhwm0' rfl ?_
      rcases hhwm_rel with ⟨h0, h1⟩ | ⟨h0, h1, h2, _⟩
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1, h2, fun v _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have hmv_ge512 := (k6MaxV_bounds hk.scr_ge).1
    have hmv_le8192 := (k6MaxV_bounds hk.scr_ge).2.1
    c0_hsteps_nogrp
    · exfalso
      have hz : ((BitVec.ofNat 64 (k6MaxV c.scratch_cap)).setWidth 32) = 0#32 := ‹_›
      rw [hmv32] at hz
      have h1 := congrArg BitVec.toNat hz
      have hL_mv := L.hmaxV
      unfold K6Layout.mv32 at h1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      simp at h1; omega
    · have h0_lits :
          (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0)).toNat <
            ([lit] : List (BitVec 32)).length := by simp
      rw [hmv32, k6_ptr_base L c.pScratchBuf]
      c0_hsteps_nogrp
      rw [hmv_ks]
      c0_hsteps_nogrp
      try refine LeanQbe.T.wp_unroll_group fun _ _ => ?_
      c0_hsplit
      · have hval2 : ks.vals[lit.toNat]?.getD 0#8 = 2#8 :=
          k6_u8_of_sw32_2 (by simpa using ‹BitVec.setWidth 32
            (ks.vals[([lit][OfNat.ofNat 0 % 2 ^ 64]).toNat]?.getD 0#8) =
            BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 2)›)
        have hsome2 : ks.vals[lit.toNat]? = some 2#8 := k6_vals_some hsh hxl0_sz hval2
        have hunsat : ∀ β, ¬ P β := fun β hβ =>
          (sat_cnfClause_litNeg_iff β lit.toNat).mp
            ((k6_falsified_lvl0_entails hinv hlvl0 hxl0 hsome2).2 β hβ)
            (hent β hβ)
        c0_hfast
        exact finish_unit (ks.putHdr .incons 1#32) hm
          (k6SetIncons_preserves_inv hinv hunsat) (by k6_field; exact hmv_ks)
          hsync hlvl0 rfl rfl hhwm_id
          (fun h0 => by rw [hsome2] at h0; cases h0)
          (fun _ => by change (1#32 : BitVec 32) ≠ 0#32; decide)
      · try refine LeanQbe.T.wp_unroll_group fun _ _ => ?_
        c0_hsplit
        · have huv0 : ks.vals[lit.toNat]?.getD 0#8 = 0#8 :=
            k6_u8_of_sw32_0 (by simpa using ‹BitVec.setWidth 32
              (ks.vals[([lit][OfNat.ofNat 0 % 2 ^ 64]).toNat]?.getD 0#8) =
              BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0)›)
          have hsome0 : ks.vals[lit.toNat]? = some 0#8 := k6_vals_some hsh hxl0_sz huv0
          have hte_lt := k6_trl_end_lt_of_unassigned hsh hnv_le hinv.assign hxl0 huv0
          have ⟨hinv1, hsync1⟩ := k6AssignStep_preserves_inv hinv hsync hxl0 hsome0
            (fun _ => hent) (fun hp => by rw [hlvl0] at hp; simp at hp) (Or.inl rfl)
          have hmv1 : (k6AssignStep ks lit 0xFFFFFFFF#32).max_v = E.mv32 := by
            unfold k6AssignStep; k6_field; exact hmv_ks
          k6_call hAssign
          · refine ⟨E, ks, _, hsh, hmv_ks, Nat.lt_of_lt_of_le hxl0 (by omega),
              Nat.lt_of_lt_of_le hte_lt hnv_le, (k6MemA_to_mem hmA).2, fun m' hm' => ?_⟩
            have hmA' := k6Mem_to_amem (hinv1.shapes_at hmv1) hm'
            have hhwm1 : K6HwmClean L (gu'[33]?.getD 0#32)
                (k6AssignStep ks lit 0xFFFFFFFF#32) := by
              rw [hgu'_33, Option.getD_some]
              refine k6_hwm_clean_of_range hhwm0' rfl ?_
              rcases hhwm_rel with ⟨h0, h1⟩ | ⟨h0, h1, h2, hlt⟩
              · exact Or.inl ⟨h0, h1⟩
              · exact Or.inr ⟨h0, h1, h2, k6_hwm_eq_of_assign (by omega)⟩
            c0_hfast
            have hxor_lt : (lit ^^^ 1#32).toNat < 2 * E.effV := by
              rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
              rcases k6_nat_xor1_cases lit.toNat with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
            refine finish_unit (k6AssignStep ks lit 0xFFFFFFFF#32) hmA' hinv1 hmv1 hsync1
              hlvl0 rfl rfl hhwm1 (fun _ => ?_) (fun h2 => by rw [hsome0] at h2; cases h2)
            refine ⟨by dsimp only [k6AssignStep], ?_⟩
            dsimp only [k6AssignStep]
            rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl] at hxor_lt ⊢
            rw [List.getElem?_set_self (by rw [List.length_set, hsh.vals_len]; omega)]
        · exfalso
          have hne2 : ks.vals[lit.toNat]?.getD 0#8 ≠ 2#8 := fun h => by
            apply ‹BitVec.setWidth 32
              (ks.vals[([lit][OfNat.ofNat 0 % 2 ^ 64]).toNat]?.getD 0#8) ≠
              BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 2)›
            simp [h]
          have hne0 : ks.vals[lit.toNat]?.getD 0#8 ≠ 0#8 := fun h => by
            apply ‹BitVec.setWidth 32
              (ks.vals[([lit][OfNat.ofNat 0 % 2 ^ 64]).toNat]?.getD 0#8) ≠
              BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0)›
            simp [h]
          rcases hval_or with h0 | h2
          · rw [← hks_eq] at h0
            have h0' : ks.vals[lit.toNat]? = some 0#8 := h0
            exact absurd (by rw [h0']; rfl) hne0
          · rw [← hks_eq] at h2
            have h2' : ks.vals[lit.toNat]? = some 2#8 := h2
            exact absurd (by rw [h2']; rfl) hne2
  · intro Jgu hJgu
    c0_hsteps_nogrp
    · have hne : hw0 ≠ 0xFFFFFFFF#32 := by
        simpa [hw0, show (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 33)).toNat = 33 by decide]
          using ‹_›
      have hhw0_le : hw0.toNat ≤ E.effV := by
        rcases hhwm0 with hff | ⟨_, _, _, hle, _⟩
        · exact absurd (by simpa [hw0, hgu33_eq] using hff) hne
        · simpa [hw0, hgu33_eq] using hle
      have hgu33_bv : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 33)).toNat < gu.length := by
        rw [hgu_len]; decide
      refine wp_while_state (ts := [i32, i32]) (α := Nat × BitVec 32)
        (fun p => (p.2, BitVec.ofNat 32 p.1, ())) (fun p => 1 - p.1)
        (fun p m' => p.1 ≤ 1 ∧ hw0.toNat ≤ p.2.toNat ∧ p.2.toNat ≤ E.effV ∧
          (∀ i < p.1, lit.toNat / 2 + 1 ≤ p.2.toNat) ∧ m' = m) ?_ ?_
      · intro Jlp hJlp; c0_hsteps!
        exact hJlp (0, gu[(BitVec.ofNat 64 33).toNat]) _
          ⟨Nat.zero_le _, by simp [hw0], by simp [hw0, hhw0_le],
            fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
      · rintro Jlp ⟨xi, hw⟩ m' ⟨hxi, hlo, hhi, halt, rfl⟩ ih
        c0_hsteps_nogrp
        · have hxi0 : xi = 0 := by bv_omega
          subst hxi0
          have hxv_eq : ((lit >>> (1 : Nat)) + 1#32).toNat = lit.toNat / 2 + 1 := by bv_omega
          have hxv_lt : ((lit >>> (1 : Nat)) + 1#32).toNat ≤ E.effV := by
            rw [hxv_eq]; omega
          have hhc_mod : (lit.toNat / 2 + 1) % 2 ^ 32 = lit.toNat / 2 + 1 :=
            Nat.mod_eq_of_lt (by omega)
          c0_hsteps!
          · have hhw' : hw.toNat ≤ ((lit >>> (1 : Nat)) + 1#32).toNat := by
              have hlt : hw.toNat < (lit.toNat / 2 + 1) % 2 ^ 32 := ‹_›
              rw [hhc_mod] at hlt; rw [hxv_eq]; omega
            refine ih (1, (lit >>> (1 : Nat)) + 1#32) _ (by omega)
              ⟨le_refl _, Nat.le_trans hlo hhw', hxv_lt,
                fun _ _ => by rw [hxv_eq]; exact Nat.le_refl _, rfl⟩
          · have hhc : lit.toNat / 2 + 1 ≤ hw.toNat := by
              have hnot : ¬ hw.toNat < (lit.toNat / 2 + 1) % 2 ^ 32 := ‹_›
              rw [hhc_mod] at hnot; omega
            refine ih (1, hw) _ (by omega) ⟨le_refl _, hlo, hhi, fun _ _ => hhc, rfl⟩
        · have hxi1 : xi = 1 := by bv_omega
          subst hxi1; c0_hsteps!
          let gu' := gu.set (BitVec.ofNat 64 33).toNat hw
          exact hJgu (gu', hw) _
            ⟨by simp [gu', hgu_len],
              fun i _ hni => by
                dsimp only [gu']; rw [List.getElem?_set_ne (by simpa using hni.symm)],
              by dsimp only [gu']
                 rw [show (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 33)).toNat = 33 by decide,
                   List.getElem?_set_self hgu33_len],
              Or.inr ⟨hne, hlo, hhi, halt 0 Nat.zero_lt_one⟩, by exact sep_ac ‹_›⟩
    · have heq : hw0 = 0xFFFFFFFF#32 := by
        simpa [hw0, show (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 33)).toNat = 33 by decide]
          using ‹_›
      c0_hsteps!
      exact hJgu (gu, gu[(BitVec.ofNat 64 33).toNat]) _
        ⟨hgu_len, fun _ _ _ => rfl, by dsimp only; rw [hgu33_eq]; rfl,
          Or.inl ⟨heq, by change gu[33] = 0xFFFFFFFF#32; exact heq⟩,
          sep_cast hm_unfold (by ac_rfl)⟩

/-- Parametric `FullMem`-free Kitten small-SAT UNSAT non-vacuity (`<= std3`):
for any valid `KittenHdrOk` workspace (`nv ≤ maxV`, `gu[33]? = some 0xFFFFFFFF#32`),
running `kitten_init` + `kitten_add_clause([l], 1)` + `kitten_add_clause([l ^^^ 1], 1)` +
`kitten_solve` against `Proof.Full.full_moduleOk` deterministically returns `r = 20#64`
and restores workspace ownership (`XPost := False`). -/
public theorem kitten_unit_contra_nv
    {h : FullHdr} {hp l1_ptr l2_ptr tick_lim : BitVec 64}
    {avail maxV : Nat} {nv lit : BitVec 32}
    {gu scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : KittenHdrOk h hp avail maxV) (hnv : nv.toNat ≤ maxV)
    (hlit : lit.toNat < 2 * nv.toNat) (hgu_len : gu.length = 64)
    (hscr_len : scr.length = h.scratch_cap.toNat) (hgu33 : gu[33]? = some 0xFFFFFFFF#32)
    (hm : (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆
      array (t := i32) l1_ptr [lit] ⋆ array (t := i32) l2_ptr [lit ^^^ 1#32] ⋆ R) m) :
    Func.wp fullEnv kitten_init_body (hp, nv, ()) m
      (fun _ m1 =>
        Func.wp fullEnv kitten_add_clause_body (hp, l1_ptr, 1#32, ()) m1
          (fun (ok1, ()) m2 => ok1 = true ∧
            Func.wp fullEnv kitten_add_clause_body (hp, l2_ptr, 1#32, ()) m2
              (fun (ok2, ()) m3 => ok2 = true ∧
                Func.wp fullEnv kitten_solve_body (hp, tick_lim, ()) m3
                  (fun (r, ()) m4 =>
                    ∃ (fuel' : BitVec 64) (gu' scr' : List (BitVec 32)),
                      r = 20#64 ∧
                      KittenHdrOk { h with fuel := fuel' } hp avail maxV ∧
                      gu'.length = 64 ∧ scr'.length = h.scratch_cap.toNat ∧
                      (Eq ({ h with fuel := fuel' }.At hp) ⋆
                        kittenWorkMem { h with fuel := fuel' } hp avail gu' scr' ⋆
                        array (t := i32) l1_ptr [lit] ⋆
                        array (t := i32) l2_ptr [lit ^^^ 1#32] ⋆ R) m4)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  obtain ⟨p1, q1, hsp1⟩ := List.append_of_mem kittenInitFn_mem
  have hfnInit := (full_moduleOk.fnsOk p1 _ q1 hsp1).2.2
  obtain ⟨p2, q2, hsp2⟩ := List.append_of_mem kittenAddClauseFn_mem
  have hfnAdd := (full_moduleOk.fnsOk p2 _ q2 hsp2).2.2
  obtain ⟨p3, q3, hsp3⟩ := List.append_of_mem kittenSolveFn_mem
  have hfnSolve := (full_moduleOk.fnsOk p3 _ q3 hsp3).2.2
  let P_false : (Nat → Bool) → Prop := fun β => β 0 = true ∧ β 0 = false
  have hent1 : kittenSemEntails P_false [lit.toNat] := fun _ hP => absurd hP.1 (by simp [hP.2])
  have hent2 : kittenSemEntails P_false [(lit ^^^ 1#32).toNat] :=
    fun _ hP => absurd hP.1 (by simp [hP.2])
  have hxor_lt : (lit ^^^ 1#32).toNat < 2 * nv.toNat := by
    rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
    rcases k6_nat_xor1_cases lit.toNat with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  let c := cfgOfKittenHdr h hp avail maxV hk
  have hm_parts :
      (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆
        (array (t := i32) l1_ptr [lit] ⋆ array (t := i32) l2_ptr [lit ^^^ 1#32] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨s0, hlok0, hs_gu, hs_scr, htoh, hm_full⟩ :=
    kittenWorkMem_to_fullMem_parts hk hgu_len hscr_len hm_parts
  let s := s0.withHdr h
  let L := k6LayoutOfCap c.scratch_cap hk.scr_ge hk.scratch_cap_lt
  have hL : toKittenLayout L = kittenLayoutOfCap h.scratch_cap.toNat :=
    toKittenLayout_k6LayoutOfCap hk.scr_ge hk.scratch_cap_lt
  refine hfnInit (hp, nv, ()) m _ (fun _ _ _ _ => False) ?_
  refine Spec.has_kitten_init fullEnv_sat_proofKitten (hp, nv, ()) m _ _ ?_
  refine ⟨c, s, _, rfl, hlok0, hm_full, ?_, ?_⟩
  · intro hbad
    exfalso
    have hge : kittenMinScr ≤ h.scratch_cap.toNat := hk.scr_ge
    have hmveq : maxV = kittenMaxVars h.scratch_cap.toNat := hk.maxV_eq
    change c.scratch_cap < kittenMinScr ∨ k6MaxV c.scratch_cap < nv.toNat at hbad
    have hkv : k6MaxV c.scratch_cap = maxV := by rw [hmveq]; rfl
    rcases hbad with hbad | hbad
    · exact absurd hbad (Nat.not_lt.mpr hge)
    · exact absurd hbad (Nat.not_lt.mpr (by rw [hkv]; exact hnv))
  · intro hge _
    have hhwm_st : K6HwmClean L (s.scratch.glue_used[33]?.getD 0#32)
        (k6StateOfScratch L s.scratch.scratch_buf) := by
      rw [k6HwmClean_iff, toKittenState_ofScratch, hL, hs_gu, hgu33]
      exact Or.inl rfl
    refine ⟨L, k6LayoutOfCap_scrLen hge hk.scratch_cap_lt, rfl, hhwm_st, ?_⟩
    intro scr1 gu1 m1; dsimp only
    intro hlok1 _ _ _ _ hhwm1 hinv1 hsync1 hnv1 _ hlvl1 _ htrl1 _ _ hnass1 _ _ _ hm1
    let s1 : FullState :=
      { s with scratch := { s.scratch with scratch_buf := scr1, glue_used := gu1 } }
    have htoh1 : toFullHdr c s1 = h := htoh
    have hm1_wk :
        (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu1 scr1 ⋆
          array (t := i32) l1_ptr [lit] ⋆ array (t := i32) l2_ptr [lit ^^^ 1#32] ⋆ R) m1 := by
      have hm1' := fullMem_to_kittenWorkMem hk hlok1 htoh1 hm1
      exact sep_cast hm1' (by ac_rfl)
    have hnv_lt_cap : nv.toNat ≤ 8192 := by
      have hm2 : maxV = k6MaxV h.scratch_cap.toNat := by rw [hk.maxV_eq]; rfl
      have hm3 := (k6MaxV_bounds hk.scr_ge).2.1; omega
    have hlive1 : KittenLive P_false h hp avail maxV nv.toNat gu1 scr1 :=
      { hdrOk := hk
        nv_le := hnv
        gu_len := hlok1.scratch_ok.glue_used_len
        scr_len := hlok1.scratch_ok.scratch_buf_len
        inv := by rw [← hL, ← toKittenState_ofScratch]; exact k6Inv_iff.mp (hinv1 P_false)
        trailSynced := by rw [← hL, ← toKittenState_ofScratch]; exact k6TrailSynced_iff.mp hsync1
        lvl_zero := by rw [← hL, ← toKittenState_ofScratch]; exact hlvl1
        nv_eq := by
          rw [← hL, ← toKittenState_ofScratch]
          change (k6StateOfScratch L scr1).nv = BitVec.ofNat 32 nv.toNat
          rw [hnv1, BitVec.ofNat_toNat]; rfl
        nassump_zero := by rw [← hL, ← toKittenState_ofScratch]; exact hnass1
        hwmClean := by rw [← hL, ← toKittenState_ofScratch]; exact k6HwmClean_iff.mp hhwm1 }
    have hval1_0 :
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).vals[lit.toNat]? =
          some 0#8 := by
      rw [← hL, ← toKittenState_ofScratch]
      exact k6_vals_zero_of_trl_end_zero (hinv1 P_false) htrl1 (by rw [hnv1]; exact hlit)
    refine kitten_add_clause_unit_wp_aux (R := array (t := i32) l2_ptr [lit ^^^ 1#32] ⋆ R)
      hlive1 hlit hent1 (Or.inl hval1_0) (sep_cast hm1_wk (by ac_rfl)) ?_
    intro gu2 scr2 m2; dsimp only; intro hlive2 h0_2 _ hm2_wk
    obtain ⟨_, hval2_neg⟩ := h0_2 hval1_0
    have hm2_swap :
        (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu2 scr2 ⋆
          array (t := i32) l2_ptr [lit ^^^ 1#32] ⋆ (array (t := i32) l1_ptr [lit] ⋆ R)) m2 :=
      sep_cast hm2_wk (by ac_rfl)
    refine ⟨rfl, kitten_add_clause_unit_wp_aux (R := array (t := i32) l1_ptr [lit] ⋆ R)
      hlive2 hxor_lt hent2 (Or.inr hval2_neg) hm2_swap ?_⟩
    intro gu3 scr3 m3; dsimp only; intro hlive3 _ hinc3 hm3_wk
    have hinc3_ne :
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr3).incons ≠ 0#32 :=
      hinc3 hval2_neg
    refine ⟨rfl, hfnSolve (hp, tick_lim, ()) m3 _ (fun _ _ _ _ => False) ?_⟩
    refine fullEnv_has_kitten_solve (hp, tick_lim, ()) m3 _ (fun _ _ _ _ => False) ?_
    refine ⟨h, avail, maxV, nv.toNat, P_false, gu3, scr3,
      array (t := i32) l1_ptr [lit] ⋆ array (t := i32) l2_ptr [lit ^^^ 1#32] ⋆ R,
      hlive3, sep_cast hm3_wk (by ac_rfl), ?_⟩
    intro r fuel' scr4 m4; dsimp only; intro hkh' hscr4 _ _ _ hr_inc hm4
    exact ⟨fuel', gu3, scr4, hr_inc hinc3_ne, hkh', hlive3.gu_len, hscr4, sep_cast hm4 (by ac_rfl)⟩

/-! ## 3. Standalone Concrete `128 KiB` `Mem 64` Non-Vacuity (`kitten_nv_unsat`) -/

@[expose] def nvK6Hp : BitVec 64 := 0x10000#64
@[expose] def nvK6ScrCap : Nat := 24576
@[expose] def nvK6Avail : Nat := 131072
@[expose] def nvK6MaxV : Nat := kittenMaxVars nvK6ScrCap
@[expose] def nvK6L1Ptr : BitVec 64 := nvK6Hp + BitVec.ofNat 64 nvK6Avail
@[expose] def nvK6L2Ptr : BitVec 64 := nvK6L1Ptr + 4#64

@[expose] def nvK6BaseHdr : FullHdr :=
  let h0 := toFullHdr nvOneLitCfg nvOneLitState
  { h0 with
    d := toKissatDimacs 1#64 0#64 0#64 0#64
    max_vars := 1#64
    cur_vars := 0#64
    unassigned := 0#64
    trail_end := 0#64
    propagated := 0#64
    arena_cap := 0#64
    wcap := 0#64
    wlen := 0#64
    delayed_cap := 0#64
    red_cap := 0#64
    extend_cap := 0#64
    scratch_cap := BitVec.ofNat 64 nvK6ScrCap
    fuel := 16#64
    confl_type := 0#64
    confl_lit0 := 0#64
    confl_lit1 := 0#64 }

@[expose] def nvK6Hdr : FullHdr :=
  let h1 := Spec.Internal.initPtrsUpd nvK6BaseHdr nvK6Hp 1
  { h1 with
    watch_stk := h1.arena
    delayed := h1.arena
    red_refs := h1.arena
    extend_stk := h1.arena
    scratch_buf := h1.arena }

@[expose] def nvK6Gu : List (BitVec 32) := List.replicate 64 0xFFFFFFFF#32

@[expose] def nvK6GlueOff : Nat := Spec.Internal.fullFixedBytes 1 - 320

@[expose] noncomputable def nvK6Bytes : List UInt8 :=
  nvK6Hdr.toBytes ++
  List.replicate (nvK6GlueOff - 1152) 0 ++
  bytesOf (t := i32) nvK6Gu ++
  List.replicate (nvK6Avail - (nvK6GlueOff + 256)) 0 ++
  bytesOf (t := i32) ([0#32, 1#32] : List (BitVec 32))

/-- Concrete `128 KiB` `Mem 64` starting image for `kitten_nv_unsat`. -/
@[expose] noncomputable def nvK6InitMem : Mem 64 := nvK6Bytes.At nvK6Hp

private theorem nvK6HdrOk : KittenHdrOk nvK6Hdr nvK6Hp nvK6Avail nvK6MaxV :=
  { mv_lt := by decide
    max_vars_eq := by decide
    max_vars_lt := by decide
    nc_lt := by decide
    arena_cap_lt := by decide
    wcap_lt := by decide
    delayed_cap_lt := by decide
    red_cap_lt := by decide
    extend_cap_lt := by decide
    scratch_cap_lt := by decide
    scr_ge := by decide
    maxV_eq := rfl
    maxV_pos := by decide
    avail_ge := by decide
    hp_fit := by decide
    hsize := by decide
    ptrs_eq := rfl
    watch_stk_eq := by decide
    delayed_eq := by decide
    red_refs_eq := by decide
    extend_stk_eq := by decide
    scratch_buf_eq := by decide
    cur_vars_le := by decide
    arena_len_le := by decide
    wlen_le := by decide
    trail_end_le := by decide
    propagated_le := by decide
    tmp_len_le := by decide
    min_clr_len_le := by decide }

private theorem nvK6_glue_eq : nvK6Hdr.glue_used = nvK6Hp + BitVec.ofNat 64 nvK6GlueOff := by
  decide

private theorem nvK6_glue_nat : nvK6Hdr.glue_used.toNat = 65536 + nvK6GlueOff := by
  decide

private theorem nvK6_hp_nat : nvK6Hp.toNat = 65536 := by decide

private theorem nvK6_glue_lt : 1152 ≤ nvK6GlueOff ∧ nvK6GlueOff + 256 ≤ 131072 := by decide

private theorem nvK6_cap_nat : nvK6Hdr.scratch_cap.toNat = nvK6ScrCap := by decide

private theorem nvK6_sb_ge : nvK6Hdr.glue_used.toNat + 256 ≤ nvK6Hdr.scratch_buf.toNat := by
  decide

private theorem nvK6_sb_fit :
    nvK6Hdr.scratch_buf.toNat + 4 * nvK6ScrCap ≤ 65536 + 131072 := by decide

private theorem nvK6_glue256_nat :
    (nvK6Hdr.glue_used + 256#64).toNat = nvK6Hdr.glue_used.toNat + 256 := by decide

private theorem fullHdr_At_eq (h : FullHdr) (hp : BitVec 64) :
    Eq (h.At hp) (h.toBytes.At hp) := rfl

private theorem nvK6_sub_left_cancel (a b c d : Nat) (h : b = c + a) :
    d - a = (c + d) - b := by omega

private theorem nvK6_nat_arith (goff sb gu_nat d2 d3 d4 : Nat)
    (hg : gu_nat = 65536 + goff) (hge : gu_nat + 256 ≤ sb) (hfit : sb + d3 ≤ 65536 + 131072)
    (hd2 : d2 = sb - (gu_nat + 256)) (hd4 : d4 = (65536 + 131072) - (sb + d3)) :
    131072 - (goff + 256) = d2 + (d3 + d4) ∧ d2 < 2 ^ 64 ∧ (gu_nat + 256 + d2) % 2 ^ 64 = sb := by
  omega

private theorem nvK6InitMem_sep :
    ∃ scr : List (BitVec 32), scr.length = nvK6ScrCap ∧
      (Eq (nvK6Hdr.At nvK6Hp) ⋆ kittenWorkMem nvK6Hdr nvK6Hp nvK6Avail nvK6Gu scr ⋆
        array (t := i32) nvK6L1Ptr [0#32] ⋆
        array (t := i32) nvK6L2Ptr [1#32] ⋆ emp) nvK6InitMem := by
  have hlen_hdr : nvK6Hdr.toBytes.length = 1152 := FullHdr.toBytes_length nvK6Hdr
  have hlen_gu : (bytesOf (t := i32) nvK6Gu).length = 256 := by rw [bytesOf_length]; decide
  have hlen_lits : (bytesOf (t := i32) ([0#32, 1#32] : List (BitVec 32))).length = 8 := by
    rw [bytesOf_length]; decide
  have hgoff_lt : 1152 ≤ nvK6GlueOff ∧ nvK6GlueOff + 256 ≤ 131072 := nvK6_glue_lt
  have hhp : nvK6Hp.toNat = 65536 := nvK6_hp_nat
  have hav : nvK6Avail = 131072 := rfl
  have hglue_nat : nvK6Hdr.glue_used.toNat = 65536 + nvK6GlueOff := nvK6_glue_nat
  have hpad1_len : nvK6GlueOff - 1152 = nvK6Hdr.glue_used.toNat - (nvK6Hp.toNat + 1152) := by
    rw [hglue_nat, hhp]; exact nvK6_sub_left_cancel 1152 _ 65536 nvK6GlueOff rfl
  have hpad2_len : nvK6Avail - (nvK6GlueOff + 256) =
      (nvK6Hp.toNat + nvK6Avail) - (nvK6Hdr.glue_used.toNat + 256) := by
    rw [hglue_nat, hhp, hav]
    exact nvK6_sub_left_cancel (nvK6GlueOff + 256) (65536 + nvK6GlueOff + 256) 65536 131072
      (Nat.add_assoc 65536 nvK6GlueOff 256)
  have h1152_add : 1152 + (nvK6GlueOff - 1152) = nvK6GlueOff := Nat.add_sub_of_le hgoff_lt.1
  have hpad2_add : nvK6GlueOff + 256 + (nvK6Avail - (nvK6GlueOff + 256)) = nvK6Avail :=
    Nat.add_sub_of_le hgoff_lt.2
  have h1152_bd : 1152 + (nvK6GlueOff - 1152) ≤ 2 ^ 64 := by
    rw [h1152_add]
    exact Nat.le_trans hgoff_lt.2 (by decide : 131072 ≤ 2 ^ 64) |> fun h =>
      Nat.le_trans (Nat.le_add_right _ _) h
  have hpad1_rep : (List.replicate (nvK6GlueOff - 1152) (0 : UInt8)).length =
      nvK6GlueOff - 1152 ∧
      region (nvK6Hp + 1152#64) (nvK6GlueOff - 1152)
        ((List.replicate (nvK6GlueOff - 1152) 0).At (nvK6Hp + 1152#64)) :=
    ⟨List.length_replicate, ⟨_, List.length_replicate, rfl⟩⟩
  have hjoin1 :
      (nvK6Hdr.toBytes ++ List.replicate (nvK6GlueOff - 1152) 0).length = nvK6GlueOff ∧
      (Eq (nvK6Hdr.At nvK6Hp) ⋆ region (nvK6Hp + 1152#64) (nvK6GlueOff - 1152))
        ((nvK6Hdr.toBytes ++ List.replicate (nvK6GlueOff - 1152) 0).At nvK6Hp) := by
    have hp1 := nv_join_pair (P := Eq (nvK6Hdr.toBytes.At nvK6Hp))
      ⟨hlen_hdr, rfl⟩ hpad1_rep rfl h1152_bd
    rw [h1152_add, ← fullHdr_At_eq nvK6Hdr nvK6Hp] at hp1
    exact hp1
  have hgoff_bd2 : nvK6GlueOff + 256 ≤ 2 ^ 64 :=
    Nat.le_trans hgoff_lt.2 (by decide)
  have hjoin2 :
      ((nvK6Hdr.toBytes ++ List.replicate (nvK6GlueOff - 1152) 0) ++
        bytesOf (t := i32) nvK6Gu).length = nvK6GlueOff + 256 ∧
      ((Eq (nvK6Hdr.At nvK6Hp) ⋆ region (nvK6Hp + 1152#64) (nvK6GlueOff - 1152)) ⋆
        array (t := i32) nvK6Hdr.glue_used nvK6Gu)
        (((nvK6Hdr.toBytes ++ List.replicate (nvK6GlueOff - 1152) 0) ++
          bytesOf (t := i32) nvK6Gu).At nvK6Hp) :=
    nv_join_pair hjoin1
      ⟨hlen_gu, array_bytes (t := i32) nvK6Hdr.glue_used nvK6Gu (by decide)⟩
      nvK6_glue_eq hgoff_bd2
  have hpad2_rep :
      (List.replicate (nvK6Avail - (nvK6GlueOff + 256)) (0 : UInt8)).length =
        nvK6Avail - (nvK6GlueOff + 256) ∧
      region (nvK6Hdr.glue_used + 256#64) (nvK6Avail - (nvK6GlueOff + 256))
        ((List.replicate (nvK6Avail - (nvK6GlueOff + 256)) 0).At
          (nvK6Hdr.glue_used + 256#64)) :=
    ⟨List.length_replicate, ⟨_, List.length_replicate, rfl⟩⟩
  have hjoin3 :
      (((nvK6Hdr.toBytes ++ List.replicate (nvK6GlueOff - 1152) 0) ++
          bytesOf (t := i32) nvK6Gu) ++
        List.replicate (nvK6Avail - (nvK6GlueOff + 256)) 0).length = nvK6Avail ∧
      (((Eq (nvK6Hdr.At nvK6Hp) ⋆ region (nvK6Hp + 1152#64) (nvK6GlueOff - 1152)) ⋆
          array (t := i32) nvK6Hdr.glue_used nvK6Gu) ⋆
        region (nvK6Hdr.glue_used + 256#64) (nvK6Avail - (nvK6GlueOff + 256)))
        ((((nvK6Hdr.toBytes ++ List.replicate (nvK6GlueOff - 1152) 0) ++
            bytesOf (t := i32) nvK6Gu) ++
          List.replicate (nvK6Avail - (nvK6GlueOff + 256)) 0).At nvK6Hp) := by
    have hp3 := nv_join_pair hjoin2 hpad2_rep
      (by rw [nvK6_glue_eq, BitVec.add_assoc, ← BitVec.ofNat_add])
      (by rw [hpad2_add, hav]; decide)
    rwa [hpad2_add] at hp3
  have hjoin4 :=
    nv_join_pair hjoin3
      ⟨hlen_lits, array_bytes (t := i32) nvK6L1Ptr ([0#32, 1#32] : List (BitVec 32)) (by decide)⟩
      rfl (by rw [hav]; decide)
  have hm_raw :
      (Eq (nvK6Hdr.At nvK6Hp) ⋆ region (nvK6Hp + 1152#64) (nvK6GlueOff - 1152) ⋆
        array (t := i32) nvK6Hdr.glue_used nvK6Gu ⋆
        region (nvK6Hdr.glue_used + 256#64) (nvK6Avail - (nvK6GlueOff + 256)) ⋆
        array (t := i32) nvK6L1Ptr [0#32] ⋆ array (t := i32) nvK6L2Ptr [1#32] ⋆ emp)
        nvK6InitMem := by
    have hm0 := hjoin4.2
    change ((Eq (nvK6Hdr.At nvK6Hp) ⋆ region (nvK6Hp + 1152#64) (nvK6GlueOff - 1152)) ⋆
      array (t := i32) nvK6Hdr.glue_used nvK6Gu ⋆
      region (nvK6Hdr.glue_used + 256#64) (nvK6Avail - (nvK6GlueOff + 256)) ⋆
      array (t := i32) nvK6L1Ptr ([0#32, 1#32] : List (BitVec 32))) nvK6InitMem at hm0
    have hlits_split :
        array (t := i32) nvK6L1Ptr ([0#32, 1#32] : List (BitVec 32)) =
          (array (t := i32) nvK6L1Ptr [0#32] ⋆ array (t := i32) nvK6L2Ptr [1#32]) := by
      have happ := array_append (t := i32) nvK6L1Ptr [0#32] [1#32]
      simpa [nvK6L2Ptr, show (i32 : Ty).bytes = 4 from rfl] using happ
    rw [hlits_split] at hm0
    have hm0' : (((Eq (nvK6Hdr.At nvK6Hp) ⋆ region (nvK6Hp + 1152#64) (nvK6GlueOff - 1152)) ⋆
        array (t := i32) nvK6Hdr.glue_used nvK6Gu ⋆
        region (nvK6Hdr.glue_used + 256#64) (nvK6Avail - (nvK6GlueOff + 256)) ⋆
        (array (t := i32) nvK6L1Ptr [0#32] ⋆ array (t := i32) nvK6L2Ptr [1#32])) ⋆ emp)
        nvK6InitMem := by rwa [sep_emp]
    exact sep_cast hm0' (by ac_rfl)
  let sb := nvK6Hdr.scratch_buf.toNat
  let gu_nat := nvK6Hdr.glue_used.toNat
  have hsb_ge : gu_nat + 256 ≤ sb := nvK6_sb_ge
  have hsb_fit : sb + 4 * nvK6ScrCap ≤ 65536 + 131072 := nvK6_sb_fit
  let d2 := sb - (gu_nat + 256)
  let d3 := 4 * nvK6ScrCap
  let d4 := (65536 + 131072) - (sb + d3)
  have ⟨hsum_raw, hd2_lt, hmod_eq⟩ := nvK6_nat_arith nvK6GlueOff sb gu_nat d2 d3 d4
    hglue_nat hsb_ge hsb_fit rfl rfl
  have hsum : nvK6Avail - (nvK6GlueOff + 256) = d2 + (d3 + d4) := hsum_raw
  have hg2 : (nvK6Hdr.glue_used + 256#64) + BitVec.ofNat 64 d2 = nvK6Hdr.scratch_buf := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (nvK6Hdr.glue_used + 256#64).toNat = gu_nat + 256 := nvK6_glue256_nat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd2_lt, h1]
    exact hmod_eq
  have hlt1 : d2 + (d3 + d4) ≤ 2 ^ 64 := by
    rw [← hsum, hav]; exact Nat.le_trans (Nat.sub_le _ _) (by decide)
  have hlt2 : d3 + d4 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) hlt1
  have hreg_split :
      region (nvK6Hdr.glue_used + 256#64) (nvK6Avail - (nvK6GlueOff + 256)) =
        (region (nvK6Hdr.glue_used + 256#64) d2 ⋆
          (region nvK6Hdr.scratch_buf d3 ⋆
            region (nvK6Hdr.scratch_buf + BitVec.ofNat 64 d3) d4)) := by
    rw [hsum, region_split hlt1, hg2, region_split hlt2]
  rw [hreg_split] at hm_raw
  have hm_scr_front :
      (region nvK6Hdr.scratch_buf (4 * nvK6ScrCap) ⋆
        (Eq (nvK6Hdr.At nvK6Hp) ⋆ region (nvK6Hp + 1152#64) (nvK6GlueOff - 1152) ⋆
          array (t := i32) nvK6Hdr.glue_used nvK6Gu ⋆
          region (nvK6Hdr.glue_used + 256#64) d2 ⋆
          region (nvK6Hdr.scratch_buf + BitVec.ofNat 64 d3) d4 ⋆
          array (t := i32) nvK6L1Ptr [0#32] ⋆ array (t := i32) nvK6L2Ptr [1#32] ⋆ emp))
        nvK6InitMem := sep_cast hm_raw (by ac_rfl)
  have hm_arr := sep_mono
    (fun _ hr => by
      simpa only [show (8 * 4 : Nat) = 32 from rfl] using
        LeanQbe.T.region_to_array_bits (b := 4) nvK6Hdr.scratch_buf nvK6ScrCap (by decide) hr)
    hm_scr_front
  simp only [sep_ex_l, sep_pure_l] at hm_arr
  obtain ⟨scr, hscr_len, hm_fin⟩ := hm_arr
  refine ⟨scr, hscr_len, ?_⟩
  unfold kittenWorkMem
  have hd4 : (nvK6Hp.toNat + nvK6Avail) - (nvK6Hdr.scratch_buf.toNat + 4 * nvK6ScrCap) = d4 := by
    dsimp only [d4, d3, sb]; rw [hhp, hav]
  rw [nvK6_cap_nat, ← hpad1_len, hd4]
  exact sep_cast hm_fin (by dsimp only [d2, d3, sb, gu_nat]; ac_rfl)

/-- Standalone concrete `128 KiB` `Mem 64` Kitten UNSAT non-vacuity witness (`<= std3`):
discharges `kitten_init(nvK6Hp, 1#32)` + `kitten_add_clause([0#32], 1#32)` +
`kitten_add_clause([1#32], 1#32)` + `kitten_solve(nvK6Hp, 16384#64)` directly from
`Proof.Full.full_moduleOk`, proving `r = 20#64`, unsatisfiability of `[[+1], [-1]]`,
and restored workspace ownership (`XPost := False`). -/
public theorem kitten_nv_unsat :
    Func.wp fullEnv kitten_init_body (nvK6Hp, 1#32, ()) nvK6InitMem
      (fun _ m1 =>
        Func.wp fullEnv kitten_add_clause_body (nvK6Hp, nvK6L1Ptr, 1#32, ()) m1
          (fun (ok1, ()) m2 => ok1 = true ∧
            Func.wp fullEnv kitten_add_clause_body (nvK6Hp, nvK6L2Ptr, 1#32, ()) m2
              (fun (ok2, ()) m3 => ok2 = true ∧
                Func.wp fullEnv kitten_solve_body (nvK6Hp, 16384#64, ()) m3
                  (fun (r, ()) m4 =>
                    ∃ (fuel' : BitVec 64) (gu' scr' : List (BitVec 32)),
                      r = 20#64 ∧ (∀ β : Nat → Bool, ¬ (β 0 = true ∧ β 0 = false)) ∧
                      KittenHdrOk { nvK6Hdr with fuel := fuel' } nvK6Hp nvK6Avail nvK6MaxV ∧
                      gu'.length = 64 ∧ scr'.length = nvK6ScrCap ∧
                      (Eq ({ nvK6Hdr with fuel := fuel' }.At nvK6Hp) ⋆
                        kittenWorkMem { nvK6Hdr with fuel := fuel' } nvK6Hp nvK6Avail gu' scr' ⋆
                        array (t := i32) nvK6L1Ptr [0#32] ⋆
                        array (t := i32) nvK6L2Ptr [1#32]) m4)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  obtain ⟨scr, hscr_len, hm0⟩ := nvK6InitMem_sep
  have hwp := kitten_unit_contra_nv (nv := 1#32) (lit := 0#32) (tick_lim := 16384#64) (R := emp)
    nvK6HdrOk (by decide) (by decide) (by decide) hscr_len (by decide) hm0
  refine wp_mono ?_ (fun _ _ _ _ h => h) _ _ hwp
  intro _ m1 hm1
  refine wp_mono ?_ (fun _ _ _ _ h => h) _ _ hm1
  rintro ⟨ok1, ⟨⟩⟩ m2 ⟨rfl, hm2⟩
  refine ⟨rfl, wp_mono ?_ (fun _ _ _ _ h => h) _ _ hm2⟩
  rintro ⟨ok2, ⟨⟩⟩ m3 ⟨rfl, hm3⟩
  refine ⟨rfl, wp_mono ?_ (fun _ _ _ _ h => h) _ _ hm3⟩
  rintro ⟨r, ⟨⟩⟩ m4 ⟨fuel', gu', scr', hr20, hkh', hgu', hscr', hm4⟩
  rw [sep_emp] at hm4
  exact ⟨fuel', gu', scr', hr20, fun β ⟨h1, h2⟩ => absurd h1 (by simp [h2]),
    hkh', hgu', hscr', hm4⟩

end
end LeanQbe.T.Examples.Kissat.Proof.Kitten.KittenNv