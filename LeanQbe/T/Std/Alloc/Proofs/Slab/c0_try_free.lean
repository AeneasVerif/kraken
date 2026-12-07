/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Buddy
public import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.C0Step
import Kraken.Separation

/-!
# WP Soundness Proofs for `c0_try_free` & `c0_free` (`Proofs/Slab/c0_try_free.lean`)

Verifies `c0_try_free_body` (`c0TryFreeSpec` — total hardened free rejecting OOB, unaligned,
interior, and double frees in `O(1)` without touching user memory) and `c0_free_body`
(`c0FreeSpec`), `Γ`-parametric, `framecalc.check true`, `<= std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Proofs.Slab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bv32_sw64_mul48_tf (x : BitVec 32) :
    BitVec.setWidth 64 x * 48#64 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx := x.isLt
  rw [show (48 : Nat) % 2 ^ 64 = 48 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

/-- For `run = 1 <<< ord` (`ord < 24`), `c0_ctz32 run = ord`. -/
private theorem bv32_ctz_pow2 {run : BitVec 32} {ord : Nat} (hord : ord < numOrders)
    (hrun : run.toNat = 1 <<< ord) : run.reverse.clz.toNat = ord := by
  have hord32 : ord < 32 := by unfold numOrders at hord; omega
  have hrun_bv : run = 1#32 <<< ord := by
    apply BitVec.eq_of_toNat_eq
    rw [hrun, BitVec.toNat_shiftLeft, show (1#32 : BitVec 32).toNat = 1 from rfl,
      shiftLeft_one_eq_pow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hord32)]
  have hne : run ≠ 0#32 := by
    intro hz; rw [hz] at hrun; simp at hrun
    have : 0 < 1 <<< ord := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos ord
    omega
  have hctz_lt : run.ctz.toNat < 32 := by
    have := (BitVec.ctz_lt_iff_ne_zero (x := run)).mpr hne
    simpa [BitVec.lt_def] using this
  have hbit : ∀ j, j < 32 → run.getLsbD j = decide (j = ord) := fun j hj => by
    rw [hrun_bv, BitVec.getLsbD_shiftLeft]
    by_cases hjo : j = ord
    · subst hjo; simp [hj]
    · by_cases hlt : j < ord
      · simp [hj, hlt, hjo]
      · have hsub : j - ord ≠ 0 := by omega
        simp [hj, show ¬(j < ord) by omega, hjo, BitVec.getLsbD_one, hsub]
  have ht := BitVec.getLsbD_true_ctz_of_ne_zero hne
  rw [hbit _ hctz_lt] at ht
  have heq : run.ctz.toNat = ord := of_decide_eq_true ht
  rwa [BitVec.ctz_eq_reverse_clz] at heq

private theorem try_free_dec_telemetry {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hawf : AllocWf st h poolBase poolCap) (cap : BitVec 64) :
    let hdr' := C0HeapHdr.set_live_bytes
      (C0HeapHdr.set_live_allocs st.hdr (st.hdr.live_allocs - 1#64)) (st.hdr.live_bytes - cap)
    let st' : HeapState := { st with hdr := hdr' }
    AllocWf st' h poolBase poolCap ∧ st'.liveAt = st.liveAt := by
  dsimp only
  let hdr' := C0HeapHdr.set_live_bytes
    (C0HeapHdr.set_live_allocs st.hdr (st.hdr.live_allocs - 1#64)) (st.hdr.live_bytes - cap)
  let st' : HeapState := { st with hdr := hdr' }
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hawf.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      hawf.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hawf.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨⟨⟨hlay', hawf.1.2.1, hawf.1.2.2.1, hawf.1.2.2.2.1, hawf.1.2.2.2.2⟩,
    hawf.2.1, hawf.2.2⟩, rfl⟩

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_try_free`. -/
theorem c0_try_free_wp (Γ : Env)
    (hSlabFree : Γ.Has "c0_slab_free" c0SlabFreeSpec)
    (hBuddyFree : Γ.Has "c0_buddy_free" c0BuddyFreeSpec) :
    ∀ (xs : Tup Val c0_try_free.as) (m : Mem 64) (Q : Post c0_try_free.rs) (X : XPost),
    c0TryFreeSpec xs m Q X → Func.wp Γ c0_try_free.body xs m Q X := by
  dsimp [c0_try_free]
  rintro ⟨h, p, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, R, hbranch⟩
  unfold Func.wp c0_try_free_body
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hbranch
    rcases hbranch with ⟨hm, hQ⟩
    sym =>
      fsteps
      tactic => exact hm
  · rw [ite_eq_right hp0] at hbranch
    have hex : ∃ st : HeapState, AllocWf st h poolBase poolCap ∧ st.liveAt = live ∧
        match st.liveAt p with
        | some cap => (heapMem st ⋆ region p cap ⋆ R) m ∧
            ∀ m', (AllocHeapInv h poolBase poolCap (st.liveAt.erase p) ⋆ R) m' → Q (freeOk, ()) m'
        | none => (heapMem st ⋆ R) m ∧
            ∀ err m', err ≠ freeOk →
              (AllocHeapInv h poolBase poolCap st.liveAt ⋆ R) m' → Q (err, ()) m' := by
      cases hlp : live p with
      | some cap =>
        rw [hlp] at hbranch; rcases hbranch with ⟨hm, hQ⟩
        have hm' : (AllocHeapInv h poolBase poolCap live ⋆ (region p cap ⋆ R)) m :=
          sep_cast hm (by ac_rfl)
        rcases sep_ex_l.mp hm' with ⟨st, hm1⟩
        rcases sep_pure_l.mp hm1 with ⟨hawf, hm1⟩
        rcases sep_pure_l.mp hm1 with ⟨hlive, hm1⟩
        refine ⟨st, hawf, hlive, ?_⟩
        rw [hlive, hlp]; exact ⟨sep_cast hm1 (by ac_rfl), hQ⟩
      | none =>
        rw [hlp] at hbranch; rcases hbranch with ⟨hm, hQ⟩
        rcases sep_ex_l.mp hm with ⟨st, hm1⟩
        rcases sep_pure_l.mp hm1 with ⟨hawf, hm1⟩
        rcases sep_pure_l.mp hm1 with ⟨hlive, hm1⟩
        refine ⟨st, hawf, hlive, ?_⟩; rw [hlive, hlp]; exact ⟨hm1, hQ⟩
    rcases hex with ⟨st, hawf, _, hmatch⟩
    have hwf := hawf.1
    have hlay := hwf.1
    have hbm := hwf.2.1
    have hha : h = st.hdrAddr := hlay.2.2.2.2.1
    have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hnp_max : st.numPages ≤ maxPages := hlay.2.2.2.2.2.2.2.2.2.1
    have hde := layoutWf_dataEnd_toNat hlay
    by_cases hin : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat
    · -- In-bounds: decode `(pidx, po)` and inspect `meta[pidx].state`!
      have hdb_le : st.hdr.data_base.toNat ≤ p.toNat := hin.1
      have hde_gt : p.toNat < st.hdr.data_end.toNat := hin.2
      have hoff_toNat : (p - st.hdr.data_base).toNat = p.toNat - st.dataBase.toNat :=
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hin.1)
      have hoff_lt : p.toNat - st.dataBase.toNat < Spec.pageSize * st.numPages := by omega
      have hpidx_toNat : (BitVec.setWidth 32 ((p - st.hdr.data_base) >>> 12)).toNat =
          (p.toNat - st.dataBase.toNat) >>> pageShift := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hoff_toNat]
        have hlt : (p.toNat - st.dataBase.toNat) >>> pageShift < st.numPages := by
          rw [Nat.shiftRight_eq_div_pow]; unfold pageShift Spec.pageSize at *; omega
        have hlt' : (p.toNat - st.dataBase.toNat) >>> 12 < 2 ^ 32 := by
          unfold pageShift at hlt; unfold maxPages at hnp_max; omega
        rw [Nat.mod_eq_of_lt hlt']; rfl
      have hpo_toNat : (BitVec.setWidth 32 ((p - st.hdr.data_base) &&& 4095#64)).toNat =
          (p.toNat - st.dataBase.toNat) &&& pageMask := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_and, hoff_toNat,
          show (4095#64 : BitVec 64).toNat = 4095 from rfl]
        have hlt4096 : (p.toNat - st.dataBase.toNat) &&& 4095 < 4096 := by
          have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
          rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
        rw [Nat.mod_eq_of_lt (by omega)]; rfl
      let pidxBv := BitVec.setWidth 32 ((p - st.hdr.data_base) >>> (12 : Nat))
      let poBv := BitVec.setWidth 32 ((p - st.hdr.data_base) &&& 4095#64)
      have hp_np : pidxBv.toNat < st.numPages := by
        rw [hpidx_toNat, Nat.shiftRight_eq_div_pow]; unfold pageShift Spec.pageSize at *; omega
      have hp_lt : pidxBv.toNat < st.pages.length := by omega
      have hpo_lt : poBv.toNat < Spec.pageSize := by
        rw [hpo_toNat]; unfold pageMask Spec.pageSize
        have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hp_recon : st.pageAddr pidxBv.toNat + BitVec.ofNat 64 poBv.toNat = p := by
        apply BitVec.eq_of_toNat_eq
        have hpa := layoutWf_pageAddr_toNat hlay (Nat.le_of_lt hp_np)
        have hdiv : pidxBv.toNat = (p.toNat - st.dataBase.toNat) / 4096 := by
          rw [hpidx_toNat, Nat.shiftRight_eq_div_pow]; rfl
        have hmod : poBv.toNat = (p.toNat - st.dataBase.toNat) % 4096 := by
          rw [hpo_toNat]; unfold pageMask
          have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
          rw [this, Nat.and_two_pow_sub_one_eq_mod]
        rw [BitVec.toNat_add, hpa, BitVec.toNat_ofNat]
        unfold Spec.pageSize at *
        have := p.isLt
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hgd := getD_eq_getElem_pm st.pages hp_lt
      by_cases hsl : (st.pages.getD pidxBv.toNat default).state = pageSlab
      · -- Slab page: delegate directly to `c0_slab_free(h, pidx, po)`!
        have hsl_elem : (st.pages[pidxBv.toNat]'hp_lt).state = 3#8 := by rwa [← hgd]
        have hm_hdr_fn : ∀ (P : Mem 64 → Prop), (heapMem st ⋆ P) m →
            (bytes h st.hdr.toBytes ⋆
             bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64)
               (st.pages[pidxBv.toNat]'hp_lt).toBytes ⋆
             (region st.poolBase st.prefixPad ⋆
              array (t := i32) (h + 80#64) st.buddyHeads ⋆
              array (t := i32) (h + 176#64) st.slabHeads ⋆
              cell (t := i32) (h + 268#64) st.flags ⋆
              pageMetaArray st.metaAddr (st.pages.take pidxBv.toNat) ⋆
              pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidxBv.toNat + 48))
                (st.pages.drop (pidxBv.toNat + 1)) ⋆
              dataPagesMem st.dataBase st.pages st.pages.length ⋆
              region st.dataEnd st.tailSlack ⋆ P)) m := by
          intro P hP; unfold heapMem at hP
          rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidxBv.toNat hp_lt] at hP
          rw [bv32_sw64_mul48_tf]; unfold pageMetaCell at hP; unfold HeapState.metaAddr at hP ⊢
          framecalc using hP
        cases hlp : st.liveAt p with
        | some cap =>
          rw [hlp] at hmatch; rcases hmatch with ⟨hm, hQ⟩
          have hm_f := hm_hdr_fn (region p cap ⋆ R) (sep_cast hm (by ac_rfl))
          generalize haMeta : st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64 = aMeta at hm_f
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hSlabFree; dsimp only [vals, Arg.val]
              refine ⟨poolBase, poolCap, st, R, hawf, hp_np, hpo_lt, hsl, ?_⟩
              exact (show (let p' := st.pageAddr pidxBv.toNat + BitVec.ofNat 64 poBv.toNat
                match st.liveAt p' with
                | some cap => (heapMem st ⋆ region p' cap ⋆ R) m ∧
                    ∀ m', (AllocHeapInv h poolBase poolCap (st.liveAt.erase p') ⋆ R) m' →
                      Q (freeOk, ()) m'
                | none => (heapMem st ⋆ R) m ∧
                    ∀ err m', err ≠ freeOk →
                      (AllocHeapInv h poolBase poolCap st.liveAt ⋆ R) m' → Q (err, ()) m') by
                dsimp only; rw [hp_recon, hlp]; exact ⟨hm, hQ⟩)
        | none =>
          rw [hlp] at hmatch; rcases hmatch with ⟨hm, hQ⟩
          have hm_f := hm_hdr_fn R hm
          generalize haMeta : st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64 = aMeta at hm_f
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hSlabFree; dsimp only [vals, Arg.val]
              refine ⟨poolBase, poolCap, st, R, hawf, hp_np, hpo_lt, hsl, ?_⟩
              exact (show (let p' := st.pageAddr pidxBv.toNat + BitVec.ofNat 64 poBv.toNat
                match st.liveAt p' with
                | some cap => (heapMem st ⋆ region p' cap ⋆ R) m ∧
                    ∀ m', (AllocHeapInv h poolBase poolCap (st.liveAt.erase p') ⋆ R) m' →
                      Q (freeOk, ()) m'
                | none => (heapMem st ⋆ R) m ∧
                    ∀ err m', err ≠ freeOk →
                      (AllocHeapInv h poolBase poolCap st.liveAt ⋆ R) m' → Q (err, ()) m') by
                dsimp only; rw [hp_recon, hlp]; exact ⟨hm, hQ⟩)
      · have hsl_ne : (st.pages[pidxBv.toNat]'hp_lt).state ≠ 3#8 := by rwa [← hgd]
        have hsl_ne32 : BitVec.setWidth 32 (st.pages[pidxBv.toNat]'hp_lt).state ≠ 3#32 := fun h =>
          hsl_ne (BitVec.eq_of_toNat_eq (by
            have h1 := congrArg BitVec.toNat h
            rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans (st.pages[pidxBv.toNat]'hp_lt).state.isLt (by decide))]
              at h1
            exact h1))
        by_cases hlg : (st.pages.getD pidxBv.toNat default).state = pageLarge
        · have hlg_elem : (st.pages[pidxBv.toNat]'hp_lt).state = 2#8 := by rwa [← hgd]
          by_cases hpo0 : poBv = 0#32
          · -- Live `PAGE_LARGE` block at `po == 0`!
            have hpo_nat0 : poBv.toNat = 0 := by rw [hpo0]; rfl
            have hp_eq_pa : p = st.pageAddr pidxBv.toNat := by
              rw [← hp_recon, hpo_nat0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
            have hlive_lg : st.liveAt p =
                some ((st.pages.getD pidxBv.toNat default).run_pages.toNat * Spec.pageSize) := by
              unfold HeapState.liveAt
              rw [ite_eq_left hin]; dsimp only
              rw [← hpidx_toNat, ← hpo_toNat, hpo_nat0, List.getElem?_eq_getElem hp_lt,
                ← getD_eq_getElem_pm st.pages hp_lt]
              dsimp only; rw [ite_eq_left ⟨hlg, rfl⟩]
            rw [hlive_lg] at hmatch
            rcases hmatch with ⟨hm, hQ⟩
            obtain ⟨ord, hord24, hrun_eq, halign⟩ := hawf.2.2 pidxBv.toNat hp_lt hlg
            have hctz_eq : (st.pages[pidxBv.toNat]'hp_lt).run_pages.reverse.clz.toNat = ord :=
              bv32_ctz_pow2 hord24 (by rw [← hgd]; exact hrun_eq)
            unfold heapMem at hm
            rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidxBv.toNat hp_lt] at hm
            unfold pageMetaCell at hm
            have hm_f :
                (bytes h st.hdr.toBytes ⋆
                 bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64)
                   (st.pages[pidxBv.toNat]'hp_lt).toBytes ⋆
                 (region st.poolBase st.prefixPad ⋆
                  array (t := i32) (h + 80#64) st.buddyHeads ⋆
                  array (t := i32) (h + 176#64) st.slabHeads ⋆
                  cell (t := i32) (h + 268#64) st.flags ⋆
                  pageMetaArray st.metaAddr (st.pages.take pidxBv.toNat) ⋆
                  pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidxBv.toNat + 48))
                    (st.pages.drop (pidxBv.toNat + 1)) ⋆
                  dataPagesMem st.dataBase st.pages st.pages.length ⋆
                  region st.dataEnd st.tailSlack ⋆
                  region p ((st.pages.getD pidxBv.toNat default).run_pages.toNat * Spec.pageSize) ⋆
                  R)) m := by
              rw [bv32_sw64_mul48_tf]; unfold HeapState.metaAddr at hm ⊢; framecalc using hm
            clear hm
            generalize haMeta : st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64 = aMeta at hm_f
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m1 hm1
                let capBv : BitVec 64 :=
                  BitVec.setWidth 64 (st.pages[pidxBv.toNat]'hp_lt).run_pages <<< 12
                have ⟨hawf1, hlive1⟩ := try_free_dec_telemetry hawf capBv
                let hdr1 := C0HeapHdr.set_live_bytes
                  (C0HeapHdr.set_live_allocs st.hdr (st.hdr.live_allocs - 1#64))
                  (st.hdr.live_bytes - capBv)
                let st1 : HeapState := { st with hdr := hdr1 }
                have hbound : pidxBv.toNat + (1 <<< ord) ≤ st.numPages := by
                  have := ((hbm.1 pidxBv.toNat hp_lt).2.2.1 hlg).2.1; omega
                let pmInt : C0PageMeta := { st.pages.getD pidxBv.toNat default with
                  state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
                let pages0 := st.pages.set pidxBv.toNat pmInt
                have ⟨_, hclr⟩ := PagesBlockWf.clear_block hbm.1 hp_lt pmInt rfl
                have hunc0 : RangeUnclaimed pages0 pidxBv.toNat (1 <<< ord) :=
                  hclr (1 <<< ord) (Or.inr ⟨hlg, hrun_eq.symm⟩)
                have hcov0 : CoveredOutside pages0
                    (fun j => False ∨ (pidxBv.toNat ≤ j ∧ j < pidxBv.toNat + (1 <<< ord))) := by
                  intro j hj; rw [List.length_set] at hj
                  by_cases hj_in : pidxBv.toNat ≤ j ∧ j < pidxBv.toNat + (1 <<< ord)
                  · exact Or.inl (Or.inr hj_in)
                  · right
                    obtain ⟨i, hile, hilt, hine, hispan⟩ := (hwf.2.2.1 j hj).elim False.elim id
                    have hne : i ≠ pidxBv.toNat := fun heq => by
                      subst heq; unfold blockSpan at hispan
                      rw [ite_eq_right (by rw [hlg]; decide), ite_eq_left hlg, hrun_eq] at hispan
                      exact hj_in ⟨hile, hispan⟩
                    refine ⟨i, hile, by simp [pages0, hilt], ?_, ?_⟩
                    · rw [getD_set_ne_pm st.pages hne pmInt]; exact hine
                    · rw [getD_set_ne_pm st.pages hne pmInt]; exact hispan
                have hfp_le : st.hdr.free_pages.toNat + (1 <<< ord) ≤ st.numPages := by
                  have hle := free_plus_nonfree_le_length hbm.1 hp_lt (Or.inl hlg)
                  have hsp : blockSpan (st.pages.getD pidxBv.toNat default) = 1 <<< ord := by
                    unfold blockSpan
                    rw [ite_eq_right (by rw [hlg]; decide), ite_eq_left hlg, hrun_eq]
                  rw [hsp, hplen] at hle; rw [hwf.2.2.2.2]; exact hle
                have hm1_st :
                    (heapMem st1 ⋆
                      region (st1.pageAddr pidxBv.toNat) ((1 <<< ord) * Spec.pageSize) ⋆ R) m1 := by
                  have hpp1 : st1.prefixPad = st.prefixPad := rfl
                  have hma1 : st1.metaAddr = st.metaAddr := rfl
                  have hdb1 : st1.dataBase = st.dataBase := rfl
                  have hde1 : st1.dataEnd = st.dataEnd := rfl
                  have hts1 : st1.tailSlack = st.tailSlack := rfl
                  have hpa1 : st1.pageAddr pidxBv.toNat = st.pageAddr pidxBv.toNat := rfl
                  have hha1 : st1.hdrAddr = h := hha.symm
                  unfold heapMem
                  rw [hha1, hpp1, hma1, hdb1, hde1, hts1, hpa1]
                  dsimp only [st1, hdr1]
                  rw [pageMetaArray_split_mul st.metaAddr st.pages pidxBv.toNat hp_lt]
                  rw [← haMeta, hp_eq_pa, hrun_eq, bv32_sw64_mul48_tf] at hm1
                  unfold pageMetaCell; unfold HeapState.metaAddr at hm1 ⊢; framecalc using hm1
                clear hm1
                apply wp_call_of_spec; apply hBuddyFree; dsimp only [vals, Arg.val]
                refine ⟨poolBase, poolCap, st1, fun _ => False, R,
                  hawf1.1.1, hawf1.1.2.1, hawf1.1.2.2.2.1, hawf1.1.2.2.2.2,
                  by rw [hctz_eq]; exact hord24,
                  by rw [hctz_eq]; exact halign,
                  by rw [hctz_eq]; exact hbound,
                  by rw [hctz_eq]; exact hfp_le,
                  Or.inr ⟨hlg, by rw [hctz_eq]; exact hrun_eq⟩,
                  by rw [hctz_eq]; exact hunc0,
                  by rw [hctz_eq]; exact hcov0,
                  by rw [hctz_eq]; exact hm1_st, ?_⟩
                intro st2 m2 hlay2 hbm2 hnob2 hsame2 _ hfp2_cnt hcov2 _ hlive2 hm2
                have hwf2 : st2.Wf h poolBase poolCap := ⟨hlay2, hbm2, hcov2, hnob2, hfp2_cnt⟩
                have hawf2 : AllocWf st2 h poolBase poolCap :=
                  allocWf_of_buddy_free hawf1 hwf2 hsame2 hp_np (by rw [hlg]; decide) hlive2
                have hlive2_eq : st2.liveAt = st.liveAt.erase p := by
                  rw [hlive2, hlive1]; exact congrArg st.liveAt.erase hp_eq_pa.symm
                sym =>
                  fsteps
                  tactic =>
                    exact sep_mono (fun _ hx => ⟨st2, hawf2, hlive2_eq, hx⟩) hm2
          · -- Interior offset into a `PAGE_LARGE` block (`po != 0`): `liveAt p = none`!
            have hpo_ne0 : (p.toNat - st.dataBase.toNat) &&& pageMask ≠ 0 := fun hz =>
              hpo0 (BitVec.eq_of_toNat_eq (hpo_toNat.trans hz))
            have hnone : st.liveAt p = none := by
              unfold HeapState.liveAt; rw [ite_eq_left hin]; dsimp only
              rw [← hpidx_toNat, List.getElem?_eq_getElem hp_lt,
                ← getD_eq_getElem_pm st.pages hp_lt]
              dsimp only
              simp only [hlg, hpo_ne0, show pageLarge ≠ pageSlab by decide, and_false, ↓reduceIte]
            rw [hnone] at hmatch; rcases hmatch with ⟨hm, hQ⟩
            unfold heapMem at hm
            rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidxBv.toNat hp_lt] at hm
            unfold pageMetaCell at hm
            have hm_f :
                (bytes h st.hdr.toBytes ⋆
                 bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64)
                   (st.pages[pidxBv.toNat]'hp_lt).toBytes ⋆
                 (region st.poolBase st.prefixPad ⋆
                  array (t := i32) (h + 80#64) st.buddyHeads ⋆
                  array (t := i32) (h + 176#64) st.slabHeads ⋆
                  cell (t := i32) (h + 268#64) st.flags ⋆
                  pageMetaArray st.metaAddr (st.pages.take pidxBv.toNat) ⋆
                  pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidxBv.toNat + 48))
                    (st.pages.drop (pidxBv.toNat + 1)) ⋆
                  dataPagesMem st.dataBase st.pages st.pages.length ⋆
                  region st.dataEnd st.tailSlack ⋆ R)) m := by
              rw [bv32_sw64_mul48_tf]; unfold HeapState.metaAddr at hm ⊢; framecalc using hm
            clear hm
            generalize haMeta : st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64 = aMeta at hm_f
            sym =>
              fsteps
              · tactic => decide
              · tactic =>
                  refine sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) ?_
                  unfold heapMem; rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages
                    pidxBv.toNat hp_lt]
                  rw [← haMeta, bv32_sw64_mul48_tf] at hm_f
                  unfold pageMetaCell; unfold HeapState.metaAddr at hm_f ⊢; framecalc using hm_f
        · -- `PAGE_FREE` or `PAGE_INTERIOR`: double/wild free (`liveAt p = none`)!
          have hlg_ne : (st.pages[pidxBv.toNat]'hp_lt).state ≠ 2#8 := by rwa [← hgd]
          have hlg_ne32 : BitVec.setWidth 32 (st.pages[pidxBv.toNat]'hp_lt).state ≠ 2#32 := fun h =>
            hlg_ne (BitVec.eq_of_toNat_eq (by
              have h1 := congrArg BitVec.toNat h
              rw [BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt
                  (Nat.lt_trans (st.pages[pidxBv.toNat]'hp_lt).state.isLt (by decide))]
                at h1
              exact h1))
          have hnone : st.liveAt p = none := by
            unfold HeapState.liveAt; rw [ite_eq_left hin]; dsimp only
            rw [← hpidx_toNat, List.getElem?_eq_getElem hp_lt, ← getD_eq_getElem_pm st.pages hp_lt]
            dsimp only
            simp only [hlg, hsl, false_and, ↓reduceIte]
          rw [hnone] at hmatch; rcases hmatch with ⟨hm, hQ⟩
          unfold heapMem at hm
          rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidxBv.toNat hp_lt] at hm
          unfold pageMetaCell at hm
          have hm_f :
              (bytes h st.hdr.toBytes ⋆
               bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64)
                 (st.pages[pidxBv.toNat]'hp_lt).toBytes ⋆
               (region st.poolBase st.prefixPad ⋆
                array (t := i32) (h + 80#64) st.buddyHeads ⋆
                array (t := i32) (h + 176#64) st.slabHeads ⋆
                cell (t := i32) (h + 268#64) st.flags ⋆
                pageMetaArray st.metaAddr (st.pages.take pidxBv.toNat) ⋆
                pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidxBv.toNat + 48))
                  (st.pages.drop (pidxBv.toNat + 1)) ⋆
                dataPagesMem st.dataBase st.pages st.pages.length ⋆
                region st.dataEnd st.tailSlack ⋆ R)) m := by
            rw [bv32_sw64_mul48_tf]; unfold HeapState.metaAddr at hm ⊢; framecalc using hm
          clear hm
          generalize haMeta : st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64 = aMeta at hm_f
          sym =>
            fsteps
            · tactic => decide
            · tactic =>
                refine sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) ?_
                unfold heapMem; rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages
                  pidxBv.toNat hp_lt]
                rw [← haMeta, bv32_sw64_mul48_tf] at hm_f
                unfold pageMetaCell; unfold HeapState.metaAddr at hm_f ⊢; framecalc using hm_f
    · -- Out-of-bounds (`p < data_base ∨ data_end ≤ p`): `liveAt p = none`, returns `freeOob`!
      have hnone : st.liveAt p = none := by
        unfold HeapState.liveAt; rw [ite_eq_right hin]
      rw [hnone] at hmatch; rcases hmatch with ⟨hm, hQ⟩
      have hm_hdr :
          (bytes h st.hdr.toBytes ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 80#64) st.buddyHeads ⋆
            array (t := i32) (h + 176#64) st.slabHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            pageMetaArray st.metaAddr st.pages ⋆
            dataPagesMem st.dataBase st.pages st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆ R)) m := by
        unfold heapMem at hm; rw [← hha] at hm; framecalc using hm
      clear hm
      by_cases hlt_db : p.toNat < st.hdr.data_base.toNat
      · sym =>
          fsteps
          · tactic => decide
          · tactic =>
              refine sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) ?_
              unfold heapMem; rw [← hha]; framecalc using hm_hdr
      · have hge_de : st.hdr.data_end.toNat ≤ p.toNat := by
          unfold HeapState.dataBase HeapState.dataEnd at hin; omega
        sym =>
          fsteps
          · tactic => decide
          · tactic =>
              refine sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) ?_
              unfold heapMem; rw [← hha]; framecalc using hm_hdr

/-- Canonical `Γ`-parametric WP soundness proof for `c0_free`. -/
theorem c0_free_wp (Γ : Env)
    (hTryFree : Γ.Has "c0_try_free" c0TryFreeSpec) :
    ∀ (xs : Tup Val c0_free.as) (m : Mem 64) (Q : Post c0_free.rs) (X : XPost),
    c0FreeSpec xs m Q X → Func.wp Γ c0_free.body xs m Q X := by
  dsimp [c0_free]
  rintro ⟨h, p, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, R, hbranch⟩
  unfold Func.wp c0_free_body
  apply wp_call_of_spec; apply hTryFree; dsimp only [vals, Arg.val]
  refine ⟨poolBase, poolCap, live, R, ?_⟩
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hbranch ⊢
    rcases hbranch with ⟨hm, hQ⟩
    refine ⟨hm, fun m' hm' => ?_⟩
    sym => fsteps; tactic => exact hm'
  · rw [ite_eq_right hp0] at hbranch ⊢
    rcases hbranch with ⟨cap, hlive, hm, hQ⟩
    rw [hlive]
    refine ⟨hm, fun m' hm' => ?_⟩
    sym => fsteps; tactic => exact hm'

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
