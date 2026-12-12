/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Spec.Buddy
import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `c0_buddy_alloc` (`Proofs/Buddy/c0_buddy_alloc.lean`)

Verifies `c0_buddy_alloc_body` against `c0BuddyAllocSpec` (`Γ`-parametric in `c0_buddy_unlink`
and `c0_buddy_push`, `framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Proofs.Buddy

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem sep_swap12_ba (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem ba_split_hdr_bh {Pre Hdr BH SH Flg PM Data Slack R : Mem 64 → Prop} {m : Mem 64} :
    ((Pre ⋆ Hdr ⋆ BH ⋆ SH ⋆ Flg ⋆ PM ⋆ Data ⋆ Slack) ⋆ R) m ↔
    (Hdr ⋆ BH ⋆ (Pre ⋆ SH ⋆ Flg ⋆ PM ⋆ Data ⋆ Slack ⋆ R)) m := by
  simp only [sep_assoc]
  rw [sep_swap12_ba Pre Hdr, sep_swap12_ba Pre BH]

private theorem ba_repack_end {Hdr PM Pre BH SH Flg Take Drop Data Slack Reg R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (Hdr ⋆ (PM ⋆ (Pre ⋆ BH ⋆ SH ⋆ Flg ⋆ Take ⋆ Drop ⋆ Data ⋆ Slack ⋆ (Reg ⋆ R)))) m) :
    ((Pre ⋆ Hdr ⋆ BH ⋆ SH ⋆ Flg ⋆ (PM ⋆ (Take ⋆ Drop)) ⋆ Data ⋆ Slack) ⋆ Reg ⋆ R) m := by
  have h0 :
      (Hdr ⋆ (PM ⋆ (Pre ⋆ (BH ⋆ (SH ⋆ (Flg ⋆ (Take ⋆ (Drop ⋆ (Data ⋆ (Slack ⋆ (Reg ⋆ R)))))))))))
        m := by simpa only [sep_assoc] using hm
  rw [sep_swap12_ba PM Pre, sep_swap12_ba PM BH, sep_swap12_ba PM SH, sep_swap12_ba PM Flg,
    sep_swap12_ba Hdr Pre] at h0
  simpa only [sep_assoc] using h0

private theorem add_half_xor_half {pidx k : Nat} (hk : k + 1 < numOrders)
    (halign : pidx % (1 <<< (k + 1)) = 0) :
    (pidx + (1 <<< k)) % (1 <<< k) = 0 ∧ (pidx + (1 <<< k)) ^^^ (1 <<< k) = pidx := by
  have hsp : 1 <<< k = 2 ^ k := shiftLeft_one_eq_pow k
  have hsp1 : 1 <<< (k + 1) = 2 * 2 ^ k := by
    rw [shiftLeft_one_eq_pow, Nat.pow_succ, Nat.mul_comm]
  have hdiv : pidx % (2 ^ k) = 0 := by
    rw [hsp1] at halign
    have := Nat.div_add_mod' pidx (2 * 2 ^ k)
    rw [halign, Nat.add_zero, ← Nat.mul_assoc] at this
    rw [← this]; exact Nat.mul_mod_left _ _
  have h2k : pidx = (2 * (pidx / (2 * 2 ^ k))) * 2 ^ k := by
    rw [hsp1] at halign
    have := Nat.div_add_mod' pidx (2 * 2 ^ k)
    rw [halign, Nat.add_zero] at this
    calc pidx = pidx / (2 * 2 ^ k) * (2 * 2 ^ k) := this.symm
      _ = (2 * (pidx / (2 * 2 ^ k))) * 2 ^ k := by
          rw [← Nat.mul_assoc, Nat.mul_comm (pidx / (2 * 2 ^ k)) 2]
  have halign_right : (pidx + (1 <<< k)) % (1 <<< k) = 0 := by
    rw [hsp, h2k, ← Nat.succ_mul]; exact Nat.mul_mod_left _ _
  have hxor : (pidx + (1 <<< k)) ^^^ (1 <<< k) = pidx := by
    have hq_even : (pidx / 2 ^ k) % 2 = 0 := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have h1 : pidx / 2 ^ k = 2 * (pidx / (2 * 2 ^ k)) := by
        conv => lhs; rw [h2k]
        exact Nat.mul_div_cancel _ hpos
      omega
    have hxor1 := (dyadic_xor_buddy (pidx := pidx) (ord := k) hk (by rwa [hsp])).1
    have hp_xor : pidx ^^^ (1 <<< k) = pidx + (1 <<< k) := by
      have hsh : pidx = (pidx / 2 ^ k) <<< k := by
        rw [Nat.shiftLeft_eq]
        have := Nat.div_add_mod' pidx (2 ^ k); omega
      have h1 : (pidx / 2 ^ k) ^^^ 1 = pidx / 2 ^ k + 1 := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_xor]
        cases b with
        | zero =>
          rw [show Nat.testBit 1 0 = true from rfl, Nat.testBit_zero, Nat.testBit_zero]
          have h1 : (pidx / 2 ^ k + 1) % 2 = 1 := by omega
          simp [hq_even, h1]
        | succ b =>
          rw [show Nat.testBit 1 (b + 1) = false from by
            apply Nat.testBit_lt_two_pow
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ b + 1); omega]
          simp only [Bool.bne_false, Nat.testBit_succ]
          have hd : (pidx / 2 ^ k + 1) / 2 = pidx / 2 ^ k / 2 := by omega
          rw [hd]
      have hsh_xor : pidx ^^^ (1 <<< k) = ((pidx / 2 ^ k) ^^^ 1) <<< k := by
        apply Nat.eq_of_testBit_eq; intro b
        conv => lhs; rw [hsh]
        simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
        by_cases hb : k ≤ b <;> simp [hb]
      rw [hsh_xor, h1, Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul, hsp]
      have := Nat.div_add_mod' pidx (2 ^ k); omega
    rw [← hp_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact ⟨halign_right, hxor⟩

/-- Pure post-state lemma for the final `meta[pidx] := PAGE_LARGE` + `free_pages -= 2^ord` update
at the end of `c0_buddy_alloc`. -/
private theorem alloc_finish_state {h poolBase : BitVec 64} {poolCap : Nat}
    {st stE : HeapState} {pidx ord : BitVec 32}
    (hlayE : stE.LayoutWf h poolBase poolCap) (hbmE : stE.BuddyMetaWf)
    (hsameE : stE.SameLayout st) (hfpE_hdr : stE.hdr.free_pages = st.hdr.free_pages)
    (hfpE : freePagesCount stE.pages + (1 <<< ord.toNat) = st.hdr.free_pages.toNat)
    (hord : ord.toNat < numOrders)
    (huncE : RangeUnclaimed stE.pages pidx.toNat (1 <<< ord.toNat))
    (hcovE : CoveredOutside stE.pages
      (fun j => pidx.toNat ≤ j ∧ j < pidx.toNat + (1 <<< ord.toNat)))
    (hnobE : NoFreeBuddies stE.pages) (hliveE : stE.liveAt = st.liveAt) :
    let hp_lt : pidx.toNat < stE.pages.length := by
      have hpos : 0 < 1 <<< ord.toNat := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
      have := huncE.1; omega
    let pmLg : C0PageMeta :=
      { stE.pages[pidx.toNat]'hp_lt with
        state := pageLarge, sc_or_ord := BitVec.ofNat 8 ord.toNat,
        run_pages := BitVec.ofNat 32 (1 <<< ord.toNat) }
    let pages' := stE.pages.set pidx.toNat pmLg
    let hdr' := C0HeapHdr.set_free_pages stE.hdr
      (stE.hdr.free_pages - BitVec.ofNat 32 (1 <<< ord.toNat))
    let st' : HeapState := { stE with hdr := hdr', pages := pages' }
    st'.Wf h poolBase poolCap ∧
    st'.SameLayout st ∧
    st'.hdr.free_pages.toNat + (1 <<< ord.toNat) = st.hdr.free_pages.toNat ∧
    (st'.pages.getD pidx.toNat default).state = pageLarge ∧
    (st'.pages.getD pidx.toNat default).sc_or_ord = BitVec.ofNat 8 ord.toNat ∧
    (st'.pages.getD pidx.toNat default).run_pages = BitVec.ofNat 32 (1 <<< ord.toNat) ∧
    st.liveAt (st.pageAddr pidx.toNat) = none ∧
    st'.liveAt = st.liveAt.insert (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ∧
    dataPagesMem stE.dataBase pages' stE.pages.length =
      dataPagesMem stE.dataBase stE.pages stE.pages.length := by
  dsimp only
  have hpos : 0 < 1 <<< ord.toNat := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
  have hp_lt : pidx.toNat < stE.pages.length := by have := huncE.1; omega
  have hplenE := layoutWf_pages_len hlayE
  have hbhE := layoutWf_buddyHeads_len hlayE
  have hord24 : ord.toNat < 24 := hord
  have hspan_lt32 : 1 <<< ord.toNat < 2 ^ 32 := by
    rw [shiftLeft_one_eq_pow]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hrp_toNat : (BitVec.ofNat 32 (1 <<< ord.toNat)).toNat = 1 <<< ord.toNat :=
    ofNat32_toNat_of_lt hspan_lt32
  let pmLg : C0PageMeta :=
    { stE.pages[pidx.toNat]'hp_lt with
      state := pageLarge, sc_or_ord := BitVec.ofNat 8 ord.toNat,
      run_pages := BitVec.ofNat 32 (1 <<< ord.toNat) }
  let pages' := stE.pages.set pidx.toNat pmLg
  let hdr' := C0HeapHdr.set_free_pages stE.hdr
    (stE.hdr.free_pages - BitVec.ofNat 32 (1 <<< ord.toNat))
  let st' : HeapState := { stE with hdr := hdr', pages := pages' }
  have hint_old : (stE.pages.getD pidx.toNat default).state = pageInterior :=
    huncE.2.1 pidx.toNat (Nat.le_refl _) (by omega)
  have hsame' : st'.SameLayout stE :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsame_st : st'.SameLayout st := sameLayout_trans hsame' hsameE
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameLayout hlayE hsame' (by rw [List.length_set]) hbhE
  have hbw' : PagesBlockWf pages' :=
    PagesBlockWf.set_large_of_unclaimed hbmE.1 hpos huncE pmLg rfl hrp_toNat
  have hp_not_bl : ∀ k : Fin 24, pidx.toNat ∉ stE.buddyLists k := fun k hm => by
    have hf := ((hbmE.2.1 k).2.2.2 pidx.toNat).mp hm |>.2.1; rw [hint_old] at hf; nomatch hf
  have hp_not_sl : ∀ sc : Fin 23, pidx.toNat ∉ stE.slabLists sc := fun sc hm => by
    have hs := ((hbmE.2.2.2.1 sc).2.2.2 pidx.toNat).mp hm |>.2.1; rw [hint_old] at hs; nomatch hs
  have hbm' : st'.BuddyMetaWf :=
    ⟨hbw', fun k => ⟨PageDll.set_of_not_mem (hbmE.2.1 k).1 (hp_not_bl k) pmLg,
        (hbmE.2.1 k).2.1, (hbmE.2.1 k).2.2.1,
        buddyMem_preserved_of_meta List.length_set (hp_not_bl k)
          (fun j _ hne => by rw [getD_set_ne_pm stE.pages hne pmLg]; exact ⟨rfl, rfl⟩)
          (fun hfr => by rw [getD_set_self_pm stE.pages hp_lt pmLg] at hfr; nomatch hfr)
          (hbmE.2.1 k).2.2.2⟩,
      hbmE.2.2.1, fun sc => ⟨PageDll.set_of_not_mem (hbmE.2.2.2.1 sc).1 (hp_not_sl sc) pmLg,
        (hbmE.2.2.2.1 sc).2.1, (hbmE.2.2.2.1 sc).2.2.1,
        slabMem_preserved_of_meta List.length_set (hp_not_sl sc)
          (fun j _ hne => by rw [getD_set_ne_pm stE.pages hne pmLg]; exact ⟨rfl, rfl, rfl⟩)
          (fun hsl _ _ => by rw [getD_set_self_pm stE.pages hp_lt pmLg] at hsl; nomatch hsl)
          (hbmE.2.2.2.1 sc).2.2.2⟩,
      hbmE.2.2.2.2⟩
  have hcov' : AllPagesCovered pages' := by
    intro j hj
    simp only [pages', List.length_set] at hj
    right
    by_cases hin : pidx.toNat ≤ j ∧ j < pidx.toNat + (1 <<< ord.toNat)
    · refine ⟨pidx.toNat, hin.1, by simp [pages', hp_lt], ?_, ?_⟩
      · rw [getD_set_self_pm stE.pages hp_lt pmLg]; exact show pageLarge ≠ pageInterior by decide
      · rw [getD_set_self_pm stE.pages hp_lt pmLg]
        unfold blockSpan; dsimp only [pmLg]
        have hnf : pageLarge ≠ pageFree := by decide
        rw [ite_eq_right hnf, ite_eq_left rfl, hrp_toNat]; exact hin.2
    · rcases hcovE j hj with hbad | ⟨i, hile, hilt, hine, hispan⟩
      · exact absurd hbad hin
      · have hne : i ≠ pidx.toNat := fun heq => hine (heq ▸ hint_old)
        refine ⟨i, hile, by simp [pages', hilt], ?_, ?_⟩
        · rw [getD_set_ne_pm stE.pages hne pmLg]; exact hine
        · rw [getD_set_ne_pm stE.pages hne pmLg]; exact hispan
  have hnob' : NoFreeBuddies pages' := by
    dsimp only [NoFreeBuddies]
    intro i hi hfr ho hb hboth
    rcases hboth with ⟨hbf, hbo⟩
    simp only [pages', List.length_set] at hi hb
    have hine : i ≠ pidx.toNat := by
      intro heq; subst heq; rw [getD_set_self_pm stE.pages hp_lt pmLg] at hfr; nomatch hfr
    rw [getD_set_ne_pm stE.pages hine pmLg] at hfr ho hb hbf hbo
    have hbne : (i ^^^ (1 <<< (stE.pages.getD i default).sc_or_ord.toNat)) ≠ pidx.toNat := by
      intro heq
      rw [heq, getD_set_self_pm stE.pages hp_lt pmLg] at hbf; nomatch hbf
    rw [getD_set_ne_pm stE.pages hbne pmLg] at hbf hbo
    exact hnobE i hi hfr ho hb ⟨hbf, hbo⟩
  have hfp_pages' : freePagesCount pages' = freePagesCount stE.pages := by
    have h := freePagesCount_set stE.pages hp_lt pmLg
    have hnf1 : (stE.pages.getD pidx.toNat default).state ≠ pageFree := by rw [hint_old]; decide
    have hnf2 : pmLg.state ≠ pageFree := by dsimp only [pmLg]; decide
    simp only [ite_eq_right hnf1, ite_eq_right hnf2, Nat.add_zero] at h
    exact h
  have hfp_sub : (stE.hdr.free_pages - BitVec.ofNat 32 (1 <<< ord.toNat)).toNat =
      st.hdr.free_pages.toNat - (1 <<< ord.toNat) := by
    rw [hfpE_hdr, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, hrp_toNat]; omega), hrp_toNat]
  have hfp'_eq : st'.hdr.free_pages.toNat = freePagesCount st'.pages := by
    change (stE.hdr.free_pages - BitVec.ofNat 32 (1 <<< ord.toNat)).toNat = freePagesCount pages'
    rw [hfp_sub, hfp_pages']; omega
  have hfp_add : st'.hdr.free_pages.toNat + (1 <<< ord.toNat) = st.hdr.free_pages.toNat := by
    change (stE.hdr.free_pages - BitVec.ofNat 32 (1 <<< ord.toNat)).toNat + (1 <<< ord.toNat) = _
    rw [hfp_sub]; omega
  have hpa_eq : stE.pageAddr pidx.toNat = st.pageAddr pidx.toNat := by
    unfold HeapState.pageAddr HeapState.dataBase
    rw [(sameLayout_symm hsameE).2.2.2.2.2.1]
  have hlive_none : st.liveAt (st.pageAddr pidx.toNat) = none := by
    rw [← hliveE, ← hpa_eq]
    exact liveAt_pageAddr_of_nonlive hlayE (by omega)
      (by rw [hint_old]; decide) (by rw [hint_old]; decide)
  have hlive' : st'.liveAt =
      st.liveAt.insert (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) := by
    rw [← hliveE, ← hpa_eq]
    exact liveAt_set_large (st := stE) (st' := st') hlayE rfl rfl (by rw [List.length_set])
      (by rw [← hplenE]; exact hp_lt)
      (fun j _ hne => by rw [getD_set_ne_pm stE.pages hne pmLg]; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by rw [getD_set_self_pm stE.pages hp_lt pmLg])
      (by rw [getD_set_self_pm stE.pages hp_lt pmLg]; exact hrp_toNat)
      (by rw [hint_old]; decide) (by rw [hint_old]; decide)
  have hdata' : dataPagesMem stE.dataBase pages' stE.pages.length =
      dataPagesMem stE.dataBase stE.pages stE.pages.length :=
    dataPagesMem_set_same_pageMem stE.dataBase stE.pages pmLg
      (by rw [pageMem_of_large stE.dataBase pidx.toNat rfl,
            pageMem_of_interior stE.dataBase pidx.toNat hint_old]) _
  exact ⟨⟨hlay', hbm', hcov', hnob', hfp'_eq⟩, hsame_st, hfp_add,
    by rw [getD_set_self_pm stE.pages hp_lt pmLg],
    by rw [getD_set_self_pm stE.pages hp_lt pmLg],
    by rw [getD_set_self_pm stE.pages hp_lt pmLg],
    hlive_none, hlive', hdata'⟩

/-- Pure invariant preservation across one dyadic split + `c0_buddy_push` step in
`c0_buddy_alloc`. -/
private theorem alloc_split_step_inv {h poolBase : BitVec 64} {poolCap p0 kN : Nat}
    {stC stN : HeapState}
    (hlayC : stC.LayoutWf h poolBase poolCap) (hlayN : stN.LayoutWf h poolBase poolCap)
    (hsameN : stN.SameLayout stC) (hkN_lt : kN + 1 < numOrders)
    (hp0_alC : p0 % (1 <<< (kN + 1)) = 0)
    (huncC : RangeUnclaimed stC.pages p0 (1 <<< (kN + 1)))
    (hcovC : CoveredOutside stC.pages (fun j => p0 ≤ j ∧ j < p0 + (1 <<< (kN + 1))))
    (hnobC : NoFreeBuddies stC.pages)
    (hmetaN : ∀ j, j < stC.pages.length → j ≠ p0 + (1 <<< kN) →
      (stN.pages.getD j default).state = (stC.pages.getD j default).state ∧
      (stN.pages.getD j default).sc_or_ord = (stC.pages.getD j default).sc_or_ord ∧
      (stN.pages.getD j default).run_pages = (stC.pages.getD j default).run_pages ∧
      (stN.pages.getD j default).free_cnt = (stC.pages.getD j default).free_cnt ∧
      (stN.pages.getD j default).bm = (stC.pages.getD j default).bm)
    (hNst : (stN.pages.getD (p0 + (1 <<< kN)) default).state = pageFree)
    (hNsc : (stN.pages.getD (p0 + (1 <<< kN)) default).sc_or_ord = BitVec.ofNat 8 kN) :
    p0 % (1 <<< kN) = 0 ∧
    RangeUnclaimed stN.pages p0 (1 <<< kN) ∧
    CoveredOutside stN.pages (fun j => p0 ≤ j ∧ j < p0 + (1 <<< kN)) ∧
    NoFreeBuddies stN.pages := by
  have h2half : 1 <<< (kN + 1) = (1 <<< kN) + (1 <<< kN) := by
    rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow, Nat.pow_succ]; omega
  have hhalf_pos : 0 < 1 <<< kN := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos kN
  have ⟨hright_al, hright_xor⟩ := add_half_xor_half hkN_lt hp0_alC
  have hplenN : stN.pages.length = stC.pages.length := by
    rw [hlayN.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      show stN.numPages = stC.numPages by
        unfold HeapState.numPages
        rw [(sameLayout_symm hsameN).2.2.2.2.2.2.2.2.2.2.1],
      ← hlayC.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hpa_alN : p0 % (1 <<< kN) = 0 := by
    have hsp_eq : 1 <<< kN = 2 ^ kN := shiftLeft_one_eq_pow kN
    rw [hsp_eq] at hright_al ⊢
    have hadd := Nat.add_mod p0 (2 ^ kN) (2 ^ kN)
    rw [Nat.mod_self, Nat.add_zero, Nat.mod_mod] at hadd
    rwa [hadd] at hright_al
  have huncN : RangeUnclaimed stN.pages p0 (1 <<< kN) := by
    have hleft := RangeUnclaimed.split_left (h2half ▸ huncC)
    refine RangeUnclaimed.congr hplenN hleft (fun q hq1 hq2 => ?_) (fun i hi hne => ?_)
    · have hne_r : q ≠ p0 + (1 <<< kN) := by omega
      have hqlt : q < stC.pages.length := by have := hleft.1; omega
      rw [(hmetaN q hqlt hne_r).1]; exact hleft.2.1 q hq1 hq2
    · have hne_r : i ≠ p0 + (1 <<< kN) := by omega
      have hilt : i < stC.pages.length := by have := hleft.1; omega
      have ⟨ms, mo, mr, _, _⟩ := hmetaN i hilt hne_r
      unfold blockSpan; rw [ms, mo, mr]
      exact hleft.2.2 i hi (by rwa [← ms])
  have hcovN : CoveredOutside stN.pages (fun j => p0 ≤ j ∧ j < p0 + (1 <<< kN)) := by
    intro j hj
    rw [hplenN] at hj
    by_cases hin : p0 ≤ j ∧ j < p0 + (1 <<< kN)
    · exact Or.inl hin
    · right
      by_cases hright_in : p0 + (1 <<< kN) ≤ j ∧ j < p0 + (1 <<< (kN + 1))
      · refine ⟨p0 + (1 <<< kN), hright_in.1, by rw [hplenN]; have := huncC.1; omega,
          by rw [hNst]; decide, ?_⟩
        unfold blockSpan
        rw [ite_eq_left hNst, hNsc, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold numOrders at hkN_lt; omega)]
        omega
      · obtain ⟨i, hile, hilt, hine, hispan⟩ :=
          (hcovC j hj).elim (fun hbad => False.elim (by omega)) id
        have hne_r : i ≠ p0 + (1 <<< kN) := fun heq =>
          hine (heq ▸ huncC.2.1 (p0 + (1 <<< kN)) (by omega) (by omega))
        have ⟨ms, mo, mr, _, _⟩ := hmetaN i hilt hne_r
        refine ⟨i, hile, by omega, by rw [ms]; exact hine, ?_⟩
        unfold blockSpan at hispan ⊢; rw [ms, mo, mr]; exact hispan
  have hnobN : NoFreeBuddies stN.pages := by
    dsimp only [NoFreeBuddies]
    intro i hi hfr ho hb hboth
    rcases hboth with ⟨hbf, hbo⟩
    rw [hplenN] at hi hb
    by_cases hir : i = p0 + (1 <<< kN)
    · subst hir
      have hio : (stN.pages.getD (p0 + (1 <<< kN)) default).sc_or_ord.toNat = kN := by
        rw [hNsc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold numOrders at hkN_lt; omega)]
      rw [hio, hright_xor] at hbf
      have hp0_ne : p0 ≠ p0 + (1 <<< kN) := by omega
      have hp0_intN : (stN.pages.getD p0 default).state = pageInterior := by
        rw [(hmetaN p0 (by have := huncC.1; omega) hp0_ne).1]
        exact huncC.2.1 p0 (Nat.le_refl _) (by omega)
      rw [hp0_intN] at hbf; nomatch hbf
    · have ⟨ms, mo, _, _, _⟩ := hmetaN i hi hir
      rw [ms] at hfr; rw [mo] at ho hb hbf hbo
      by_cases hbr : (i ^^^ (1 <<< (stC.pages.getD i default).sc_or_ord.toNat)) =
          p0 + (1 <<< kN)
      · rw [hbr, hNsc, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold numOrders at hkN_lt; omega)] at hbo
        have hbo' : (stC.pages.getD i default).sc_or_ord.toNat = kN := hbo.symm
        rw [hbo'] at hbr
        have hi_eq : i = p0 := by
          have := congrArg (· ^^^ (1 <<< kN)) hbr
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
          exact this.trans hright_xor
        rw [hi_eq] at hfr
        have hp0_intC := huncC.2.1 p0 (Nat.le_refl _) (by omega)
        rw [hp0_intC] at hfr; nomatch hfr
      · have hb_lt : (i ^^^ (1 <<< (stC.pages.getD i default).sc_or_ord.toNat)) <
            stC.pages.length := by
          have : 0 < 1 <<< (stC.pages.getD i default).sc_or_ord.toNat := by
            rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
          omega
        have ⟨bs, bo, _, _, _⟩ := hmetaN _ hb_lt hbr
        rw [bs] at hbf; rw [bo] at hbo
        exact hnobC i hi hfr ho hb ⟨hbf, hbo⟩
  exact ⟨hpa_alN, huncN, hcovN, hnobN⟩

/-- Canonical `Γ`-parametric WP soundness proof for `c0_buddy_alloc`. -/
public theorem c0_buddy_alloc_wp (Γ : Env)
    (hPush : Γ.Has "c0_buddy_push" c0BuddyPushSpec)
    (hUnlink : Γ.Has "c0_buddy_unlink" c0BuddyUnlinkSpec) :
    ∀ (xs : Tup Val c0_buddy_alloc.as) (m : Mem 64) (Q : Post c0_buddy_alloc.rs) (X : XPost),
    c0BuddyAllocSpec xs m Q X → Func.wp Γ c0_buddy_alloc.body xs m Q X := by
  dsimp [c0_buddy_alloc]
  rintro ⟨h, ord, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, st, R, hwf, hm, hQ⟩
  have hlay := hwf.1
  have hbm := hwf.2.1
  have hcov := hwf.2.2.1
  have hnob := hwf.2.2.2.1
  have hfp := hwf.2.2.2.2
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlen_max : st.pages.length ≤ maxPages := by have := hlay.2.2.2.2.2.2.2.2.2.1; omega
  have hbh_len : st.buddyHeads.length = numOrders := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Func.wp c0_buddy_alloc_body
  by_cases hord : ord.toNat < numOrders
  · -- Valid order `ord < 24`: inspect `avail = h->buddy_nonempty >> ord`.
    have hm_u :
        (bytes h st.hdr.toBytes ⋆
         array (t := i32) (h + 80#64) st.buddyHeads ⋆
         (region st.poolBase st.prefixPad ⋆
          array (t := i32) (h + 176#64) st.slabHeads ⋆
          cell (t := i32) (h + 268#64) st.flags ⋆
          pageMetaArray st.metaAddr st.pages ⋆
          dataPagesMem st.dataBase st.pages st.pages.length ⋆
          region st.dataEnd st.tailSlack ⋆ R)) m := by
      unfold heapMem at hm; rw [← hha] at hm; exact ba_split_hdr_bh.mp hm
    have hord24 : ord.toNat < 24 := hord
    have hord_sh : (BitVec.setWidth 64 ord).toNat % 64 = ord.toNat := by
      rw [bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]
    have havail_eq : st.hdr.buddy_nonempty >>> ((BitVec.setWidth 64 ord).toNat % 64) =
        st.hdr.buddy_nonempty >>> BitVec.ofNat 64 ord.toNat := by
      rw [hord_sh, BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases havail : st.hdr.buddy_nonempty >>> BitVec.ofNat 64 ord.toNat = 0#64
    · have hall_empty : ∀ k : Fin 24, ord.toNat ≤ k.val → st.buddyLists k = [] := by
        intro k hkle
        have hbit := (bv64_shr_eq_zero_iff st.hdr.buddy_nonempty (by omega)).mp havail
          k.val hkle (by have := k.isLt; omega)
        have hdec := (hbm.2.1 k).2.2.1
        rw [hbit] at hdec
        exact Classical.byContradiction fun hne => by simp [hne] at hdec
      have havail' : st.hdr.buddy_nonempty >>> ((BitVec.setWidth 64 ord).toNat % 64) = 0#64 := by
        rw [havail_eq]; exact havail
      clear hm
      generalize hRu : (region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + 176#64) st.slabHeads ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        pageMetaArray st.metaAddr st.pages ⋆
        dataPagesMem st.dataBase st.pages st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆ R) = Ru at hm_u
      sym =>
        fsteps
        tactic =>
          rw [← hRu] at hm_u
          refine Or.inl ⟨rfl, Or.inr hall_empty, ?_⟩
          unfold heapMem; rw [← hha]; exact ba_split_hdr_bh.mpr hm_u
    · -- Non-empty order found at `k0 = ord + ctz64(avail)`!
      have havail' : st.hdr.buddy_nonempty >>> ((BitVec.setWidth 64 ord).toNat % 64) ≠ 0#64 := by
        rw [havail_eq]; exact havail
      have ⟨hctz_lt, hk0_lt, hbit_k0⟩ :=
        bv64_ctz_of_shr_ne_zero hord hbm.2.2.1 havail
      let avail := st.hdr.buddy_nonempty >>> BitVec.ofNat 64 ord.toNat
      let k0 : Nat := ord.toNat + avail.reverse.clz.toNat
      have hk0_lt' : k0 < numOrders := hk0_lt
      let k0Fin : Fin 24 := ⟨k0, hk0_lt'⟩
      have hbl_ne : st.buddyLists k0Fin ≠ [] := by
        have hdec := (hbm.2.1 k0Fin).2.2.1
        change st.hdr.buddy_nonempty.getLsbD k0 = decide (st.buddyLists k0Fin ≠ []) at hdec
        rw [hbit_k0] at hdec
        intro h0; simp [h0] at hdec
      have hhd_ne : st.buddyHeads.getD k0 nilPage ≠ nilPage := fun h0 =>
        hbl_ne ((PageDll.hd_eq_nil_iff hlen_max (hbm.2.1 k0Fin).1).mp h0)
      obtain ⟨p0, rest0, hp0_lt, hbl0_eq, hhd0_eq, _, _⟩ :=
        PageDll.hd_ne_nil (hbm.2.1 k0Fin).1 hhd_ne
      have hk0_bh : k0 < st.buddyHeads.length := by
        unfold numOrders at hbh_len hk0_lt'; omega
      have hp0_mem : p0 ∈ st.buddyLists k0Fin := by rw [hbl0_eq]; exact List.mem_cons_self
      have ⟨_, hp0_free, hp0_ord⟩ := ((hbm.2.1 k0Fin).2.2.2 p0).mp hp0_mem
      dsimp only [k0Fin] at hp0_ord
      have hp0_bw := (hbm.1 p0 hp0_lt).2.1 hp0_free
      have hp0_align : p0 % (1 <<< k0) = 0 := hp0_ord ▸ hp0_bw.2.1
      have hp0_bound : p0 + (1 <<< k0) ≤ st.numPages := by
        have := hp0_bw.2.2.1; rw [hp0_ord, hplen] at this; exact this
      have hk0_bv : ord + BitVec.setWidth 32
          (st.hdr.buddy_nonempty >>> ((BitVec.setWidth 64 ord).toNat % 64)).reverse.clz =
          BitVec.ofNat 32 k0 := by
        apply BitVec.eq_of_toNat_eq
        rw [havail_eq, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hlt24 : k0 < 24 := hk0_lt'
        have hclz_lt : avail.reverse.clz.toNat < 64 := hctz_lt
        have hk0_def : k0 = ord.toNat + avail.reverse.clz.toNat := rfl
        rw [Nat.mod_eq_of_lt (by omega : avail.reverse.clz.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : ord.toNat + avail.reverse.clz.toNat < 2 ^ 32)]
      have hk0_toNat : (ord + BitVec.setWidth 32
          (st.hdr.buddy_nonempty >>> ((BitVec.setWidth 64 ord).toNat % 64)).reverse.clz).toNat =
          k0 := by
        rw [hk0_bv]; exact ofNat32_toNat_of_lt (by unfold numOrders at hk0_lt'; omega)
      let pidx0 := st.buddyHeads[(ord + BitVec.setWidth 32
        (st.hdr.buddy_nonempty >>> ((BitVec.setWidth 64 ord).toNat % 64)).reverse.clz).toNat]'(by
          rw [hk0_toNat]; exact hk0_bh)
      have hpidx_eq : pidx0 = BitVec.ofNat 32 p0 := by
        have hgd : st.buddyHeads.getD k0 nilPage = BitVec.ofNat 32 p0 := hhd0_eq
        have h1 : pidx0 = st.buddyHeads.getD k0 nilPage := by
          dsimp only [pidx0]
          have hlt' : (ord + BitVec.setWidth 32
            (st.hdr.buddy_nonempty >>> ((BitVec.setWidth 64 ord).toNat % 64)).reverse.clz).toNat <
              st.buddyHeads.length := by rw [hk0_toNat]; exact hk0_bh
          have hgd1 : st.buddyHeads.getD (ord + BitVec.setWidth 32
            (st.hdr.buddy_nonempty >>> ((BitVec.setWidth 64 ord).toNat % 64)).reverse.clz).toNat
              nilPage = st.buddyHeads[(ord + BitVec.setWidth 32
                (st.hdr.buddy_nonempty >>>
                  ((BitVec.setWidth 64 ord).toNat % 64)).reverse.clz).toNat]'hlt' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']; rfl
          rw [← hgd1, hk0_toNat]
        exact h1.trans hgd
      have hpidx_toNat : pidx0.toNat = p0 := by
        rw [hpidx_eq]; exact ofNat32_toNat_of_le (by omega)
      have hpidx_ne_nil : pidx0 ≠ nilPage := by
        rw [hpidx_eq]; exact ofNat32_ne_nilPage (by omega)
      clear hm
      generalize hRu : (region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + 176#64) st.slabHeads ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        pageMetaArray st.metaAddr st.pages ⋆
        dataPagesMem st.dataBase st.pages st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆ R) = Ru at hm_u
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [← hRu] at hm_u
          -- Step 1: Call `c0_buddy_unlink(h, pidx0, k0)`.
          apply wp_call_of_spec
          apply hUnlink
          dsimp only [vals, Arg.val]
          refine ⟨poolBase, poolCap, st, R, hlay, hbm,
            by rw [hk0_toNat]; exact hk0_lt',
            by rw [hpidx_toNat]; exact hp0_lt,
            by rw [hpidx_toNat]; exact hp0_free,
            by rw [hpidx_toNat, hk0_toNat]; exact hp0_ord,
            by unfold heapMem; rw [← hha]; exact ba_split_hdr_bh.mpr hm_u, ?_⟩
          intro st1 m1 hlay1 hbm1 hsame1 hfp1_hdr hfp1_cnt hunc1 hmeta1 hp1_int hlive1 hm1
          rw [hpidx_toNat] at hunc1 hmeta1 hp1_int hm1
          rw [hk0_toNat] at hfp1_cnt hunc1 hm1
          have hlen1 : st1.pages.length = st.pages.length := by
            rw [hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              show st1.numPages = st.numPages by
                unfold HeapState.numPages; rw [(sameLayout_symm hsame1).2.2.2.2.2.2.2.2.2.2.1],
              ← hplen]
          -- Build initial loop invariant after unlink.
          have hcov1 : CoveredOutside st1.pages (fun j => p0 ≤ j ∧ j < p0 + (1 <<< k0)) := by
            intro j hj
            rw [hlen1] at hj
            by_cases hin : p0 ≤ j ∧ j < p0 + (1 <<< k0)
            · exact Or.inl hin
            · right
              obtain ⟨i, hile, hilt, hine, hispan⟩ := (hcov j hj).elim False.elim id
              have hne : i ≠ p0 := by
                intro heq; subst heq
                unfold blockSpan at hispan
                rw [ite_eq_left hp0_free, hp0_ord] at hispan
                exact hin ⟨hile, hispan⟩
              have ⟨m1s, m1o, m1r, _, _⟩ := hmeta1 i hilt hne
              refine ⟨i, hile, by rw [hlen1]; exact hilt, by rw [m1s]; exact hine, ?_⟩
              unfold blockSpan at hispan ⊢
              rw [m1s, m1o, m1r]; exact hispan
          have hnob1 : NoFreeBuddies st1.pages := by
            dsimp only [NoFreeBuddies]
            intro i hi hfr ho hb hboth
            rcases hboth with ⟨hbf, hbo⟩
            rw [hlen1] at hi hb
            have hine : i ≠ p0 := by intro heq; subst heq; rw [hp1_int] at hfr; nomatch hfr
            have ⟨m1s, m1o, _, _, _⟩ := hmeta1 i hi hine
            rw [m1s] at hfr; rw [m1o] at ho hb hbf hbo
            have hbne : (i ^^^ (1 <<< (st.pages.getD i default).sc_or_ord.toNat)) ≠ p0 := by
              intro heq; rw [heq, hp1_int] at hbf; nomatch hbf
            have hb_lt : i ^^^ (1 <<< (st.pages.getD i default).sc_or_ord.toNat) <
                st.pages.length := by
              have : 0 < 1 <<< (st.pages.getD i default).sc_or_ord.toNat := by
                rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
              omega
            have ⟨b1s, b1o, _, _, _⟩ := hmeta1 _ hb_lt hbne
            rw [b1s] at hbf; rw [b1o] at hbo
            exact hnob i hi hfr ho hb ⟨hbf, hbo⟩
          -- Step 2: `while (k > ord)` split loop via `wp_while_record`!
          refine wp_while_record (ts := [i32]) (α := Nat × HeapState)
            (fun (kC, _) => (BitVec.ofNat 32 kC, ()))
            (fun (kC, _) => kC - ord.toNat)
            (fun (kC, stC) =>
              ord.toNat ≤ kC ∧ kC < numOrders ∧
              p0 % (1 <<< kC) = 0 ∧ p0 + (1 <<< kC) ≤ st.numPages ∧
              stC.LayoutWf h poolBase poolCap ∧ stC.BuddyMetaWf ∧ stC.SameLayout st ∧
              stC.hdr.free_pages = st.hdr.free_pages ∧
              freePagesCount stC.pages + (1 <<< kC) = st.hdr.free_pages.toNat ∧
              RangeUnclaimed stC.pages p0 (1 <<< kC) ∧
              CoveredOutside stC.pages (fun j => p0 ≤ j ∧ j < p0 + (1 <<< kC)) ∧
              NoFreeBuddies stC.pages ∧
              stC.liveAt = st.liveAt)
            (fun (kC, stC) =>
              heapMem stC ⋆ region (st.pageAddr p0) ((1 <<< kC) * pageSize))
            R
            (fun J hJ => by
              sym =>
                fsteps
                tactic =>
                  rw [hk0_bv]
                  exact hJ (k0, st1) m1
                    ⟨by omega, hk0_lt', hp0_align, hp0_bound, hlay1, hbm1, hsame1, hfp1_hdr,
                      by rw [hfp]; exact hfp1_cnt, hunc1, hcov1, hnob1, hlive1⟩
                    hm1)
            (fun J (kC, stC) ml ⟨hle_ord, hkC_lt, hp0_alC, hp0_bC, hlayC, hbmC, hsameC,
                hfpC_hdr, hfpC_cnt, huncC, hcovC, hnobC, hliveC⟩ hml ih => by
              dsimp only at hml
              have hkC_toNat : (BitVec.ofNat 32 kC).toNat = kC :=
                ofNat32_toNat_of_lt (by unfold numOrders at hkC_lt; omega)
              have hplenC : stC.pages.length = st.pages.length := by
                rw [hlayC.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  show stC.numPages = st.numPages by
                    unfold HeapState.numPages; rw [(sameLayout_symm hsameC).2.2.2.2.2.2.2.2.2.2.1],
                  ← hplen]
              by_cases hgt : ord.toNat < kC
              · -- Loop body: split `kC` -> `kN = kC - 1`, push right half!
                let kN := kC - 1
                have hkC_eq : kC = kN + 1 := by omega
                have h2half : 1 <<< kC = (1 <<< kN) + (1 <<< kN) := by
                  rw [hkC_eq, shiftLeft_one_eq_pow, shiftLeft_one_eq_pow, Nat.pow_succ]; omega
                have hhalf_pos : 0 < 1 <<< kN := by
                  rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos kN
                have hkN_lt : kN < numOrders := by omega
                have hkN_toNat : (BitVec.ofNat 32 kC - (1 : BitVec 32)).toNat = kN := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hkC_toNat]; simp; omega),
                    hkC_toNat]; simp [kN]
                have hkN_bv : BitVec.ofNat 32 kC - (1 : BitVec 32) = BitVec.ofNat 32 kN := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hkN_toNat, ofNat32_toNat_of_lt (by unfold numOrders at hkN_lt; omega)]
                have hsh_half : ((1 : BitVec 32) <<<
                    ((BitVec.ofNat 32 kC - (1 : BitVec 32)).toNat % 32)).toNat = 1 <<< kN := by
                  rw [hkN_toNat, Nat.mod_eq_of_lt (by unfold numOrders at hkN_lt; omega),
                    BitVec.toNat_shiftLeft, show (1 : BitVec 32).toNat = 1 from rfl,
                    shiftLeft_one_eq_pow,
                    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide)
                      (by unfold numOrders at hkN_lt; omega))]
                have hright_toNat : (pidx0 +
                    ((1 : BitVec 32) <<<
                      ((BitVec.ofNat 32 kC - (1 : BitVec 32)).toNat % 32))).toNat =
                    p0 + (1 <<< kN) := by
                  rw [BitVec.toNat_add, hpidx_toNat, hsh_half,
                    Nat.mod_eq_of_lt (by
                      have := hlay.2.2.2.2.2.2.2.2.2.1; unfold maxPages at this; omega)]
                have hmul_split : (1 <<< kC) * pageSize =
                    (1 <<< kN) * pageSize + (1 <<< kN) * pageSize := by
                  rw [h2half, Nat.add_mul]
                have hfit_split : (1 <<< kN) * pageSize + (1 <<< kN) * pageSize ≤ 2 ^ 64 := by
                  have h1 : 1 <<< kN < 2 ^ 24 := by
                    rw [shiftLeft_one_eq_pow]
                    exact Nat.pow_lt_pow_right (by decide) (by unfold numOrders at hkN_lt; omega)
                  unfold pageSize; omega
                have hreg_sp : region (st.pageAddr p0) ((1 <<< kC) * pageSize) =
                    (region (st.pageAddr p0) ((1 <<< kN) * pageSize) ⋆
                     region (stC.pageAddr (p0 + (1 <<< kN))) ((1 <<< kN) * pageSize)) := by
                  rw [hmul_split, region_split hfit_split, ← pageAddr_add st p0 (1 <<< kN)]
                  have hpaC : stC.pageAddr (p0 + (1 <<< kN)) = st.pageAddr (p0 + (1 <<< kN)) := by
                    unfold HeapState.pageAddr HeapState.dataBase
                    rw [(sameLayout_symm hsameC).2.2.2.2.2.1]
                  rw [hpaC]
                have hml_sp :
                    (heapMem stC ⋆
                     region (stC.pageAddr (p0 + (1 <<< kN))) ((1 <<< kN) * pageSize) ⋆
                     (region (st.pageAddr p0) ((1 <<< kN) * pageSize) ⋆ R)) ml := by
                  rw [hreg_sp] at hml
                  have h0 : (heapMem stC ⋆ (region (st.pageAddr p0) ((1 <<< kN) * pageSize) ⋆
                      (region (stC.pageAddr (p0 + (1 <<< kN))) ((1 <<< kN) * pageSize) ⋆ R))) ml :=
                    by simpa only [sep_assoc] using hml
                  rw [sep_swap12_ba (region (st.pageAddr p0) _)
                    (region (stC.pageAddr (p0 + (1 <<< kN))) _)] at h0
                  simpa only [sep_assoc] using h0
                have ⟨hright_al, hright_xor⟩ :=
                  add_half_xor_half (pidx := p0) (k := kN) (by omega) (hkC_eq ▸ hp0_alC)
                have hunc_right : RangeUnclaimed stC.pages (p0 + (1 <<< kN)) (1 <<< kN) :=
                  RangeUnclaimed.split_right (h2half ▸ huncC)
                have hord_lt_kC : ord.ult (BitVec.ofNat 32 kC) = true := by
                  simp [BitVec.ult, hkC_toNat]; exact hgt
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec
                    apply hPush
                    dsimp only [vals, Arg.val]
                    refine ⟨poolBase, poolCap, stC,
                      region (st.pageAddr p0) ((1 <<< kN) * pageSize) ⋆ R,
                      hlayC, hbmC, by rw [hkN_toNat]; exact hkN_lt,
                      by rw [hright_toNat, hkN_toNat]; exact hright_al,
                      by rw [hright_toNat, hkN_toNat]; exact hunc_right,
                      by rw [hright_toNat, hkN_toNat]; exact hml_sp, ?_⟩
                    intro stN mN hlayN hbmN hsameN hfpN_hdr hfpN_cnt hmetaN hNst hNsc _ hliveN hmN
                    rw [hright_toNat] at hmetaN hNst hNsc
                    rw [hkN_toNat] at hfpN_cnt hNsc
                    have ⟨hpa_alN, huncN, hcovN, hnobN⟩ :=
                      alloc_split_step_inv hlayC hlayN hsameN (by omega) (hkC_eq ▸ hp0_alC)
                        (hkC_eq ▸ huncC) (hkC_eq ▸ hcovC) hnobC hmetaN hNst hNsc
                    sym =>
                      fsteps
                      tactic =>
                        rw [hkN_bv]
                        exact ih (kN, stN) mN (by dsimp only; omega)
                          ⟨by omega, hkN_lt, hpa_alN, by omega, hlayN, hbmN,
                            sameLayout_trans hsameN hsameC, hfpN_hdr.trans hfpC_hdr,
                            by omega, huncN, hcovN, hnobN, hliveN.trans hliveC⟩
                          (by dsimp only; rwa [← sep_assoc] at hmN)
              · -- Loop exit: `kC = ord.toNat`, mark `meta[p0]` as `PAGE_LARGE` and return `pidx`!
                have hkC_eq_ord : kC = ord.toNat := by omega
                subst hkC_eq_ord
                have hnot_gt : ord.ult (BitVec.ofNat 32 ord.toNat) = false := by
                  simp [BitVec.ult]
                have hp0_ltC : p0 < stC.pages.length := by
                  have hpos : 0 < 1 <<< ord.toNat := by
                    rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
                  have := huncC.1; omega
                have hhaC : h = stC.hdrAddr := hlayC.2.2.2.2.1
                have hp0_ltC' : pidx0.toNat < stC.pages.length := by rw [hpidx_toNat]; exact hp0_ltC
                have hmul_pidx0 : BitVec.setWidth 64 pidx0 * 48#64 =
                    BitVec.ofNat 64 (48 * pidx0.toNat) := bv32_sw64_mul48 pidx0
                dsimp only [pidx0] at hmul_pidx0
                have hml_focus :
                    (bytes h stC.hdr.toBytes ⋆
                     bytes (stC.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx0.toNat))
                       (stC.pages[pidx0.toNat]'hp0_ltC').toBytes ⋆
                     (region stC.poolBase stC.prefixPad ⋆
                      array (t := i32) (h + 80#64) stC.buddyHeads ⋆
                      array (t := i32) (h + 176#64) stC.slabHeads ⋆
                      cell (t := i32) (h + 268#64) stC.flags ⋆
                      pageMetaArray stC.metaAddr (stC.pages.take pidx0.toNat) ⋆
                      pageMetaArray (stC.metaAddr + BitVec.ofNat 64 (48 * pidx0.toNat + 48))
                        (stC.pages.drop (pidx0.toNat + 1)) ⋆
                      dataPagesMem stC.dataBase stC.pages stC.pages.length ⋆
                      region stC.dataEnd stC.tailSlack ⋆
                      (region (st.pageAddr p0) ((1 <<< ord.toNat) * pageSize) ⋆ R))) ml := by
                  have h0 := heapMem_split_pageMeta hhaC hp0_ltC' (by rwa [sep_assoc] at hml)
                  rwa [bv32_sw64_mul48 pidx0] at h0
                dsimp only [pidx0] at hml_focus
                clear hml
                generalize hRfocus : (region stC.poolBase stC.prefixPad ⋆
                  array (t := i32) (h + 80#64) stC.buddyHeads ⋆
                  array (t := i32) (h + 176#64) stC.slabHeads ⋆
                  cell (t := i32) (h + 268#64) stC.flags ⋆
                  pageMetaArray stC.metaAddr (stC.pages.take pidx0.toNat) ⋆
                  pageMetaArray (stC.metaAddr + BitVec.ofNat 64 (48 * pidx0.toNat + 48))
                    (stC.pages.drop (pidx0.toNat + 1)) ⋆
                  dataPagesMem stC.dataBase stC.pages stC.pages.length ⋆
                  region stC.dataEnd stC.tailSlack ⋆
                  (region (st.pageAddr p0) ((1 <<< ord.toNat) * pageSize) ⋆ R)) = Rfocus
                  at hml_focus
                sym =>
                  fsteps
                  tactic =>
                    rename_i pk2 pk2_h _ _ _ pk1 pk1_h _ _ _ pk0 pk0_h _ _ m_end hm_end
                    rw [← hRfocus] at hm_end
                    have hfin := alloc_finish_state (pidx := pidx0) (ord := ord)
                      hlayC hbmC hsameC hfpC_hdr hfpC_cnt hord
                      (by rw [hpidx_toNat]; exact huncC)
                      (by rw [hpidx_toNat]; exact hcovC) hnobC hliveC
                    dsimp only at hfin
                    rcases hfin with
                      ⟨hwf', hsame', hfp_add', hst', hsc', hrp', hlive0, hlive', hdata'⟩
                    let pmLg' : C0PageMeta :=
                      { stC.pages[pidx0.toNat]'hp0_ltC' with
                        state := pageLarge, sc_or_ord := BitVec.ofNat 8 ord.toNat,
                        run_pages := BitVec.ofNat 32 (1 <<< ord.toNat) }
                    let pages' := stC.pages.set pidx0.toNat pmLg'
                    let hdr' := C0HeapHdr.set_free_pages stC.hdr
                      (stC.hdr.free_pages - BitVec.ofNat 32 (1 <<< ord.toNat))
                    let st' : HeapState := { stC with hdr := hdr', pages := pages' }
                    have hsh32 : (1#32 <<< (ord.toNat % 32)) =
                        BitVec.ofNat 32 (1 <<< ord.toNat) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft,
                        show (1#32 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat]
                    have hsw8 : BitVec.setWidth 8 ord = BitVec.ofNat 8 ord.toNat := by
                      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                    refine Or.inr ⟨st', hpidx_ne_nil, hord,
                      by rw [hpidx_toNat, ← hplen]; exact hp0_lt,
                      by rw [hpidx_toNat]; exact hp0_alC,
                      by rw [hpidx_toNat]; exact hp0_bC,
                      hwf', hsame', hfp_add', hst', hsc', hrp', hlive0, hlive', ?_⟩
                    unfold heapMem
                    have hha' : st'.hdrAddr = h := hhaC.symm
                    have hma' : st'.metaAddr = stC.metaAddr := rfl
                    have hdb' : st'.dataBase = stC.dataBase := rfl
                    have hde' : st'.dataEnd = stC.dataEnd := rfl
                    have hts' : st'.tailSlack = stC.tailSlack := rfl
                    have hpp' : st'.prefixPad = stC.prefixPad := rfl
                    rw [hha', hma', hdb', hde', hts', hpp']
                    dsimp only [st']
                    rw [show pages'.length = stC.pages.length by simp [pages'], hdata',
                      pageMetaArray_split_replace_mul stC.metaAddr stC.pages pmLg'
                        pidx0.toNat hp0_ltC']
                    rw [Nat.add_sub_cancel_left, C0PageMeta.set_state_toBytes] at pk2_h
                    rw [pk2_h, Nat.add_sub_cancel_left, C0PageMeta.set_sc_or_ord_toBytes] at pk1_h
                    rw [pk1_h, Nat.add_sub_cancel_left, C0PageMeta.set_run_pages_toBytes] at pk0_h
                    rw [pk0_h, hsh32, hsw8] at hm_end
                    dsimp only [pmLg', pageLarge, pidx0]
                    unfold pageMetaCell
                    unfold HeapState.metaAddr at hm_end ⊢
                    have hpa_eq0 : st.pageAddr pidx0.toNat = st.pageAddr p0 := by rw [hpidx_toNat]
                    rw [hpa_eq0]
                    try rw [sep_assoc (bytes h _)] at hm_end
                    exact ba_repack_end hm_end)
  · -- `ord ≥ 24`: return `nilPage` immediately without touching memory!
    have hge : 24 ≤ ord.toNat := by unfold numOrders at hord; omega
    sym =>
      fsteps
      tactic =>
        exact Or.inl ⟨rfl, Or.inl (by unfold numOrders; omega), hm⟩

end LeanQbe.T.Std.Alloc.Proofs.Buddy
