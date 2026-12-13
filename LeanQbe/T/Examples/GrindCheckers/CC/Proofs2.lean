/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Proofs1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge

/-!
# `GrindCheckers.CC.Proofs2`: WP Proofs for Congruence Propagation

Verifies (`<= std3`) `cc_sig_probe` and `cc_drain_wl`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.CC

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
/-! ## 1. Pure Helpers for `CcEq`, `CongrRel`, `SoundUFRel`, & Bitwise Mask -/

public theorem ccEq_equiv (ps : List (BitVec 32)) (n nEqs eqsOff : Nat) :
    EquivRel (CcEq ps n nEqs eqsOff) :=
  ⟨CcEq.refl, fun _ _ => CcEq.symm, fun _ _ _ => CcEq.trans⟩

public theorem ccEq_congr (ps : List (BitVec 32)) (n nEqs eqsOff : Nat) :
    CongrRel ps n (CcEq ps n nEqs eqsOff) :=
  ⟨fun _ hu _ hv htU htV hs h0 => CcEq.congr1 hu hv htU htV hs h0,
   fun _ hu _ hv htU htV hs h0 h1 => CcEq.congr2 hu hv htU htV hs h0 h1⟩

public theorem soundUF_init {R : Nat → Nat → Prop} (hR : EquivRel R) (n : Nat) (hn32 : n < 2 ^ 32)
    (ws : List (BitVec 32)) (hw : n ≤ ws.length)
    (hinit : ∀ i < n, ws.getD i 0#32 = BitVec.ofNat 32 i) : SoundUFRel R n ws := by
  refine ⟨hw, fun i hi => ?_⟩
  rw [hinit i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hn32)]
  exact ⟨hi, hR.1 i⟩

public theorem soundUF_of_eq_lt {R : Nat → Nat → Prop} {n : Nat} {ws ws' : List (BitVec 32)}
    (huf : SoundUFRel R n ws) (hlen : ws'.length = ws.length)
    (heq : ∀ i < n, ws'.getD i 0#32 = ws.getD i 0#32) : SoundUFRel R n ws' := by
  refine ⟨hlen ▸ huf.1, fun i hi => ?_⟩
  rw [heq i hi]
  exact huf.2 i hi

public theorem toNat_shr2 (x : BitVec 64) : (x >>> 2#64).toNat = x.toNat / 4 := by
  change (x >>> (2 : Nat)).toNat = x.toNat / 4
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem length_bytesOf32 (l : List (BitVec 32)) :
    (bytesOf (t := i32) l).length = 4 * l.length := by
  simpa [Ty.bytes, Ty.size, i32, Nat.mul_comm] using bytesOf_length (t := i32) l

private theorem sigProbe_congr1 {ps : List (BitVec 32)} {n : Nat} {R : Nat → Nat → Prop}
    (hR : EquivRel R) (hCg : CongrRel ps n R) {u cur : BitVec 64} {r0 fca0 : BitVec 64}
    (hu : u.toNat < n) (hcur : cur.toNat < n)
    (hTag : ps.getD (6 + 4 * u.toNat) 0#32 = 1#32)
    (hCtag : ps.getD (6 + 4 * cur.toNat) 0#32 = ps.getD (6 + 4 * u.toNat) 0#32)
    (hCsym : ps.getD (6 + 4 * cur.toNat + 1) 0#32 = ps.getD (6 + 4 * u.toNat + 1) 0#32)
    (hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat)
    (hRca0 : R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat)
    (heq : fca0 = r0) : R u.toNat cur.toNat :=
  hCg.1 u.toNat hu cur.toNat hcur hTag (hCtag.trans hTag) hCsym.symm
    (hR.2.2 _ _ _ hRa0 (hR.2.1 _ _ (heq ▸ hRca0)))

private theorem sigProbe_congr2 {ps : List (BitVec 32)} {n : Nat} {R : Nat → Nat → Prop}
    (hR : EquivRel R) (hCg : CongrRel ps n R) {u cur : BitVec 64} {r0 fca0 r1 fca1 : BitVec 64}
    (hu : u.toNat < n) (hcur : cur.toNat < n)
    (huTag0 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 0#32)
    (huTagNe1 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 1#32)
    (huTagLe2 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≤ 2)
    (hCtag : ps.getD (6 + 4 * cur.toNat) 0#32 = ps.getD (6 + 4 * u.toNat) 0#32)
    (hCsym : ps.getD (6 + 4 * cur.toNat + 1) 0#32 = ps.getD (6 + 4 * u.toNat + 1) 0#32)
    (hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat)
    (hRca0 : R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat)
    (heq0 : fca0 = r0)
    (hR1 : ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 →
      (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n ∧
      R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.toNat)
    (hRca1 : R (ps.getD (6 + 4 * cur.toNat + 3) 0#32).toNat fca1.toNat)
    (heq1 : fca1 = r1) : R u.toNat cur.toNat := by
  have hne0 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≠ 0 :=
    fun h0 => huTag0 (BitVec.eq_of_toNat_eq h0)
  have hne1 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≠ 1 :=
    fun h1 => huTagNe1 (BitVec.eq_of_toNat_eq h1)
  have hTag2 : ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    rcases Nat.lt_or_eq_of_le huTagLe2 with hlt2 | heq2
    · exfalso; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | heq1
      · exact hne0 (Nat.lt_one_iff.mp hlt1)
      · exact hne1 heq1
    · exact heq2
  exact hCg.2 u.toNat hu cur.toNat hcur hTag2 (hCtag.trans hTag2) hCsym.symm
    (hR.2.2 _ _ _ hRa0 (hR.2.1 _ _ (heq0 ▸ hRca0)))
    (hR.2.2 _ _ _ (hR1 hTag2).2 (hR.2.1 _ _ (heq1 ▸ hRca1)))

private theorem mul_add_ge_n {c n x : Nat} (hc : 1 ≤ c) : n ≤ c * n + x :=
  Nat.le_trans (Nat.le_mul_of_pos_left n hc) (Nat.le_add_right _ x)

/-! ## 2. WP Proofs (`cc_sig_probe`, `cc_drain_wl`) -/

/-- `cc_sig_probe` satisfies `sigProbeSpec`. -/
public theorem cc_sig_probe_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X)
    (hMerge : ∀ args m Q X,
      mergeSpec args m Q X → Γ "cc_merge" [i64, i64, i64, i64, i64] [i64] args m Q X)
    (hUnlink : ∀ args m Q X,
      sigUnlinkSpec args m Q X → Γ "cc_sig_unlink" [i64, i64, i64, i64] [] args m Q X) :
    ∀ xs m Q X, sigProbeSpec xs m Q X → Func.wp Γ cc_sig_probe_body xs m Q X := by
  rintro ⟨prob, work, n, mask, u, wlTail, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hpslen, hpslt, hn1, hn32, hfit, hwslt, hu, hwl, huf, hQ⟩
  change BitVec 64 at prob work n mask u wlTail
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn32 (by decide)
  have hu0_lt : 6 + 4 * u.toNat < ps.length := lt_6_4_add_of_le hu hpslen 0 (by decide)
  have hu1_lt : 6 + 4 * u.toNat + 1 < ps.length := lt_6_4_add_of_le hu hpslen 1 (by decide)
  have hu2_lt : 6 + 4 * u.toNat + 2 < ps.length := lt_6_4_add_of_le hu hpslen 2 (by decide)
  have hu3_lt : 6 + 4 * u.toNat + 3 < ps.length := lt_6_4_add_of_le hu hpslen 3 (by decide)
  have hw_1n : n.toNat ≤ ws.length := by omega
  have hw_4n : 4 * n.toNat ≤ ws.length := by omega
  have hmask60 : mask.toNat < 2 ^ 60 := by omega
  have hcap_eq : (mask + 1).toNat = mask.toNat + 1 := by wnf_omega
  unfold Func.wp cc_sig_probe_body
  c0_hstraight
  refine wp_load_array (t := i32) (i := 6 + 4 * u.toNat) i32_bytes_le_pow64
    (addr_node0_mul4 prob u (Nat.lt_trans hu0_lt hpslt)) hu0_lt (by fperm hm) ?_
  fbranch _htagZ htagNz
  · c0_hsteps; exact hQ wlTail ws mem rfl hwl huf hm
  fbranch _htagGt2 htagLe2Raw
  · c0_hsteps; exact hQ wlTail ws mem rfl hwl huf hm
  c0_hstraight
  refine wp_load_array (t := i32) (i := 6 + 4 * u.toNat + 1) i32_bytes_le_pow64
    (addr_node_off_mul4 prob u 1 (by decide) (Nat.lt_trans hu1_lt hpslt)) hu1_lt (by fperm hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (i := 6 + 4 * u.toNat + 2) i32_bytes_le_pow64
    (addr_node_off_mul4 prob u 2 (by decide) (Nat.lt_trans hu2_lt hpslt)) hu2_lt (by fperm hm) ?_
  fbranch _ha0Ge ha0Lt
  · c0_hsteps; exact hQ wlTail ws mem rfl hwl huf hm
  have hTag0 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 0#32 := by
    rw [getD0_eq_getElem _ _ hu0_lt]; exact htagNz
  have huTagLe2 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≤ 2 := by
    rw [getD0_eq_getElem _ _ hu0_lt]; exact htagLe2Raw
  c0_hstraight
  apply wp_call_of_spec
  apply hFind
  dsimp only [findSpec, vals, Tup.map, Arg.val]
  refine ⟨ws, R, array (t := i32) prob ps ⋆ F, by fperm hm, hR, hw_1n, hwslt, ha0Lt, huf,
    fun r0 ws1 m1 hwl1 _ _ hRr0 huf1 hm1 => ?_⟩
  clear hm
  have hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat := by
    rw [getD0_eq_getElem ps (6 + 4 * u.toNat + 2) hu2_lt]
    simpa only [setWidth64_toNat_32] using hRr0
  c0_hstraight
  fjoin_tup (fun (r1 : Tup Val [i64]) m2 => ∃ ws2 : List (BitVec 32),
    ws2.length = ws.length ∧ SoundUFRel R n.toNat ws2 ∧
    (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2 ∧
    (ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 →
      (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n.toNat ∧
      R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.1.toNat))
  · rintro ⟨r1, ⟨⟩⟩ m2 ⟨ws2, hwl2, huf2, hm2, hR1⟩
    change BitVec 64 at r1
    clear hm1
    c0_hstraight
    apply wp_call_of_spec
    apply hUnlink
    dsimp only [sigUnlinkSpec, vals, Tup.map, Arg.val]
    refine ⟨ws2, array (t := i32) prob ps ⋆ F, by fperm hm2,
      hn1, by rw [hcap_eq]; exact Nat.succ_pos _,
      by rw [hcap_eq, hwl2]; exact hfit,
      hwl2 ▸ hwslt, hu, fun ws3 m3 hwl3 hpres3 hm3 => ?_⟩
    clear hm2
    have huf3 : SoundUFRel R n.toNat ws3 := soundUF_of_eq_lt huf2 hwl3 hpres3
    have hwl3' : ws3.length = ws.length := hwl3.trans hwl2
    have hfit3 : 10 * n.toNat + mask.toNat + 1 ≤ ws3.length := hwl3' ▸ hfit
    have hwslt3 : ws3.length < 2 ^ 60 := hwl3' ▸ hwslt
    c0_hstraight
    generalize hbuckEq : (_ &&& mask) = buck
    have hbuckLe : buck.toNat ≤ mask.toNat := hbuckEq ▸ Common.bv64_and_le _ mask
    have h10buck3 : 10 * n.toNat + buck.toNat < ws3.length := by omega
    refine wp_load_array (t := i32) (i := 10 * n.toNat + buck.toNat) i32_bytes_le_pow64
      (addr_cn_add_mul4 work 10 n buck (by decide) (Nat.lt_trans h10buck3 hwslt3))
      h10buck3 hm3 ?_
    c0_hstraight
    refine wp_loop_inv (ts := [i64, i64])
      (fun (cur, steps, ()) ml => ∃ ws4 : List (BitVec 32),
        ws4.length = ws.length ∧ steps.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat ws4 ∧
        (array (t := i32) prob ps ⋆ array (t := i32) work ws4 ⋆ F) ml)
      (fun (_, steps, ()) _ => n.toNat - steps.toNat)
      (fun J2 hJ2 => by
        c0_hsteps; exact hJ2 (_, 0#64, ()) m3 ⟨ws3, hwl3', Nat.zero_le _, huf3, by fperm hm3⟩)
      (fun J2 (cur, steps, ()) ml hi2 ih2 => ?_)
    change BitVec 64 at cur steps
    rcases hi2 with ⟨ws4, hwl4, hst4, huf4, hml4⟩
    clear hm3
    c0_hstraight
    fjoin_tup (fun (_ : Tup Val []) mExit => ∃ wsE : List (BitVec 32),
      wsE.length = ws.length ∧ SoundUFRel R n.toNat wsE ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work wsE ⋆ F) mExit)
    · rintro _ mExit ⟨wsE, hwlE, hufE, hmE⟩
      clear hml4
      have hfitE : 10 * n.toNat + mask.toNat + 1 ≤ wsE.length := hwlE ▸ hfit
      have hwsltE : wsE.length < 2 ^ 60 := hwlE ▸ hwslt
      have h10buckE : 10 * n.toNat + buck.toNat < wsE.length := by omega
      have h5uE : 5 * n.toNat + u.toNat < wsE.length := by omega
      have h4uE : 4 * n.toNat + u.toNat < wsE.length := by omega
      c0_hstraight
      refine wp_load_array (t := i32) (i := 10 * n.toNat + buck.toNat) i32_bytes_le_pow64
        (addr_cn_add_mul4 work 10 n buck (by decide) (Nat.lt_trans h10buckE hwsltE))
        h10buckE (by fperm hmE) ?_
      refine wp_store_array (t := i32) (i := 5 * n.toNat + u.toNat) i32_bytes_le_pow64
        (addr_cn_add_mul4 work 5 n u (by decide) (Nat.lt_trans h5uE hwsltE))
        h5uE (by fperm hmE) fun mE1 hmE1 => ?_
      dsimp only [Arg.val] at hmE1
      c0_hstraight
      refine wp_store_array (t := i32) (i := 10 * n.toNat + buck.toNat) i32_bytes_le_pow64
        (addr_cn_add_mul4 work 10 n buck (by decide) (Nat.lt_trans h10buckE hwsltE))
        (by rw [List.length_set]; exact h10buckE) hmE1 fun mE2 hmE2 => ?_
      dsimp only [Arg.val] at hmE2
      c0_hstraight
      refine wp_store_array (t := i32) (i := 4 * n.toNat + u.toNat) i32_bytes_le_pow64
        (addr_cn_add_mul4 work 4 n u (by decide) (Nat.lt_trans h4uE hwsltE))
        (by simp only [List.length_set]; exact h4uE) hmE2 fun mE3 hmE3 => ?_
      dsimp only [Arg.val] at hmE3
      c0_hsteps
      refine hQ wlTail _ mE3 ?_ hwl ?_ (by fperm hmE3)
      · simp only [List.length_set]; exact hwlE
      · exact soundUF_set_ge (soundUF_set_ge (soundUF_set_ge hufE (by omega)) (by omega))
          (by omega)
    · intro ⟨Jexit, ⟨⟩⟩ hJexit
      fbranch hcurLt hcurGe
      · fbranch hstLt hstGe
        · have hc0_lt : 6 + 4 * cur.toNat < ps.length :=
            lt_6_4_add_of_le hcurLt hpslen 0 (by decide)
          have hc1_lt : 6 + 4 * cur.toNat + 1 < ps.length :=
            lt_6_4_add_of_le hcurLt hpslen 1 (by decide)
          have hc2_lt : 6 + 4 * cur.toNat + 2 < ps.length :=
            lt_6_4_add_of_le hcurLt hpslen 2 (by decide)
          have hc3_lt : 6 + 4 * cur.toNat + 3 < ps.length :=
            lt_6_4_add_of_le hcurLt hpslen 3 (by decide)
          c0_hstraight
          fjoin_tup (fun (_ : Tup Val []) mCont => ∃ wsN : List (BitVec 32),
            wsN.length = ws.length ∧ SoundUFRel R n.toNat wsN ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work wsN ⋆ F) mCont)
          · rintro _ mCont ⟨wsN, hwlN, hufN, hmN⟩
            clear hml4
            have hfitN : 10 * n.toNat + mask.toNat + 1 ≤ wsN.length := hwlN ▸ hfit
            have hwsltN : wsN.length < 2 ^ 60 := hwlN ▸ hwslt
            have h5curN : 5 * n.toNat + cur.toNat < wsN.length := by omega
            c0_hstraight
            refine wp_load_array (t := i32) (i := 5 * n.toNat + cur.toNat) i32_bytes_le_pow64
              (addr_cn_add_mul4 work 5 n cur (by decide) (Nat.lt_trans h5curN hwsltN))
              h5curN (by fperm hmN) ?_
            c0_hsteps
            exact ih2 (_, steps + 1, ()) mCont (bv64_step_sub_lt hstLt hn60)
              ⟨wsN, hwlN, bv64_step_le hstLt hn60, hufN, hmN⟩
          · intro ⟨Jcont, ⟨⟩⟩ hJcont
            c0_hstraight
            refine wp_load_array (t := i32) (i := 6 + 4 * cur.toNat) i32_bytes_le_pow64
              (addr_node0_mul4 prob cur (Nat.lt_trans hc0_lt hpslt)) hc0_lt (by fperm hml4) ?_
            fbranch hctagEq _hctagNe
            · c0_hstraight
              refine wp_load_array (t := i32) (i := 6 + 4 * cur.toNat + 1) i32_bytes_le_pow64
                (addr_node_off_mul4 prob cur 1 (by decide) (Nat.lt_trans hc1_lt hpslt))
                hc1_lt (by fperm hml4) ?_
              fbranch hcsymEq _hcsymNe
              · c0_hstraight
                refine wp_load_array (t := i32) (i := 6 + 4 * cur.toNat + 2) i32_bytes_le_pow64
                  (addr_node_off_mul4 prob cur 2 (by decide) (Nat.lt_trans hc2_lt hpslt))
                  hc2_lt (by fperm hml4) ?_
                have hCtagEq : ps.getD (6 + 4 * cur.toNat) 0#32 =
                    ps.getD (6 + 4 * u.toNat) 0#32 := by
                  rw [getD0_eq_getElem _ _ hc0_lt, getD0_eq_getElem _ _ hu0_lt]; exact hctagEq
                have hCsymEq : ps.getD (6 + 4 * cur.toNat + 1) 0#32 =
                    ps.getD (6 + 4 * u.toNat + 1) 0#32 := by
                  rw [getD0_eq_getElem _ _ hc1_lt, getD0_eq_getElem _ _ hu1_lt]; exact hcsymEq
                c0_hstraight
                fjoin_tup (fun (_ : Tup Val []) mJ => ∃ wsN : List (BitVec 32),
                  wsN.length = ws.length ∧ SoundUFRel R n.toNat wsN ∧
                  (array (t := i32) prob ps ⋆ array (t := i32) work wsN ⋆ F) mJ)
                · rintro _ mJ hmJ; c0_hsteps; exact hJcont () mJ hmJ
                · intro ⟨J3, ⟨⟩⟩ hJ3
                  fbranch hca0lt hca0ge
                  · c0_hstraight
                    apply wp_call_of_spec
                    apply hFind
                    dsimp only [findSpec, vals, Tup.map, Arg.val]
                    refine ⟨ws4, R, array (t := i32) prob ps ⋆ F, by fperm hml4,
                      hR, hwl4 ▸ hw_1n, hwl4 ▸ hwslt, hca0lt, huf4,
                      fun fca0 ws5 m5 hwl5' _ _ hRfca0 huf5 hm5 => ?_⟩
                    clear hml4
                    have hwl5 : ws5.length = ws.length := hwl5'.trans hwl4
                    have hRca0 :
                        R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat := by
                      rw [getD0_eq_getElem ps (6 + 4 * cur.toNat + 2) hc2_lt]
                      simpa only [setWidth64_toNat_32] using hRfca0
                    fbranch hfca0Eq hfca0Ne
                    · fbranch hTag1B hTag1NeB
                      · have hTag1 : ps.getD (6 + 4 * u.toNat) 0#32 = 1#32 := by
                          rw [getD0_eq_getElem _ _ hu0_lt]; exact hTag1B
                        have hRucur : R u.toNat cur.toNat :=
                          sigProbe_congr1 hR hCg hu hcurLt hTag1 hCtagEq hCsymEq
                            hRa0 hRca0 hfca0Eq
                        c0_hstraight
                        apply wp_call_of_spec
                        apply hMerge
                        dsimp only [mergeSpec, vals, Tup.map, Arg.val]
                        refine ⟨ws5, R, array (t := i32) prob ps ⋆ F, by fperm hm5,
                          hR, hn1, hn32, hwl5 ▸ hw_4n, hwl5 ▸ hwslt, hu, hcurLt, hwl,
                          hRucur, huf5,
                          fun wlT6 ws6 m6 hwl6 hwlT6 huf6 hm6 => ?_⟩
                        c0_hsteps
                        exact hQ wlT6 ws6 m6 (hwl6.trans hwl5) hwlT6 huf6 (by fperm hm6)
                      · have hTagNe1 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 1#32 := by
                          rw [getD0_eq_getElem _ _ hu0_lt]; exact hTag1NeB
                        c0_hstraight
                        refine wp_load_array (t := i32) (i := 6 + 4 * cur.toNat + 3)
                          i32_bytes_le_pow64
                          (addr_node_off_mul4 prob cur 3 (by decide) (Nat.lt_trans hc3_lt hpslt))
                          hc3_lt (by fperm hm5) ?_
                        fbranch hca1lt _hca1ge
                        · c0_hstraight
                          apply wp_call_of_spec
                          apply hFind
                          dsimp only [findSpec, vals, Tup.map, Arg.val]
                          refine ⟨ws5, R, array (t := i32) prob ps ⋆ F,
                            by fperm hm5, hR, hwl5 ▸ hw_1n, hwl5 ▸ hwslt, hca1lt,
                            huf5, fun fca1 ws6 m6 hwl6' _ _ hRfca1 huf6 hm6 => ?_⟩
                          clear hm5
                          have hwl6 : ws6.length = ws.length := hwl6'.trans hwl5
                          have hRca1 :
                              R (ps.getD (6 + 4 * cur.toNat + 3) 0#32).toNat fca1.toNat := by
                            rw [getD0_eq_getElem ps (6 + 4 * cur.toNat + 3) hc3_lt]
                            simpa only [setWidth64_toNat_32] using hRfca1
                          fbranch hfca1Eq hfca1Ne
                          · have hRucur : R u.toNat cur.toNat :=
                              sigProbe_congr2 hR hCg hu hcurLt hTag0 hTagNe1
                                huTagLe2 hCtagEq hCsymEq hRa0 hRca0 hfca0Eq
                                hR1 hRca1 hfca1Eq
                            c0_hstraight
                            apply wp_call_of_spec
                            apply hMerge
                            dsimp only [mergeSpec, vals, Tup.map, Arg.val]
                            refine ⟨ws6, R, array (t := i32) prob ps ⋆ F,
                              by fperm hm6, hR, hn1, hn32, hwl6 ▸ hw_4n,
                              hwl6 ▸ hwslt, hu, hcurLt, hwl, hRucur, huf6,
                              fun wlT7 ws7 m7 hwl7 hwlT7 huf7 hm7 => ?_⟩
                            c0_hsteps
                            exact hQ wlT7 ws7 m7 (hwl7.trans hwl6) hwlT7 huf7 (by fperm hm7)
                          · c0_hsteps
                            exact hJ3 () m6 ⟨ws6, hwl6, huf6, by fperm hm6⟩
                        · c0_hsteps; exact hJ3 () m5 ⟨ws5, hwl5, huf5, by fperm hm5⟩
                    · c0_hsteps; exact hJ3 () m5 ⟨ws5, hwl5, huf5, by fperm hm5⟩
                  · c0_hsteps; exact hJ3 () ml ⟨ws4, hwl4, huf4, hml4⟩
              · c0_hsteps; exact hJcont () ml ⟨ws4, hwl4, huf4, hml4⟩
            · c0_hsteps; exact hJcont () ml ⟨ws4, hwl4, huf4, hml4⟩
        · c0_hsteps; exact hJexit () ml ⟨ws4, hwl4, huf4, hml4⟩
      · c0_hsteps; exact hJexit () ml ⟨ws4, hwl4, huf4, hml4⟩
  · intro ⟨J1, ⟨⟩⟩ hJ1
    fbranch _htagEq2 htagNe2
    · c0_hstraight
      refine wp_load_array (t := i32) (i := 6 + 4 * u.toNat + 3) i32_bytes_le_pow64
        (addr_node_off_mul4 prob u 3 (by decide) (Nat.lt_trans hu3_lt hpslt))
        hu3_lt (by fperm hm1) ?_
      fbranch _ha1Ge ha1lt
      · c0_hsteps; exact hQ wlTail ws1 m1 hwl1 hwl huf1 (by fperm hm1)
      c0_hstraight
      apply wp_call_of_spec
      apply hFind
      dsimp only [findSpec, vals, Tup.map, Arg.val]
      refine ⟨ws1, R, array (t := i32) prob ps ⋆ F, hm1, hR, hwl1 ▸ hw_1n, hwl1 ▸ hwslt,
        ha1lt, huf1, fun r1 ws2 m2 hwl2 _ _ hRr1 huf2 hm2 => ?_⟩
      c0_hsteps
      have ha1NatLt : (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n.toNat := by
        rw [getD0_eq_getElem ps (6 + 4 * u.toNat + 3) hu3_lt]
        simpa only [setWidth64_toNat_32] using ha1lt
      have hRa1 : R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.toNat := by
        rw [getD0_eq_getElem ps (6 + 4 * u.toNat + 3) hu3_lt]
        simpa only [setWidth64_toNat_32] using hRr1
      exact hJ1 (r1, ()) m2
        ⟨ws2, hwl2.trans hwl1, huf2, by fperm hm2, fun _ => ⟨ha1NatLt, hRa1⟩⟩
    · c0_hsteps
      refine hJ1 (0#64, ()) m1 ⟨ws1, hwl1, huf1, by fperm hm1, fun heq => ?_⟩
      rw [getD0_eq_getElem _ _ hu0_lt] at heq
      exact absurd heq htagNe2

/-- `cc_drain_wl` satisfies `drainWlSpec`. -/
public theorem cc_drain_wl_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X)
    (hProbe : ∀ args m Q X, sigProbeSpec args m Q X →
      Γ "cc_sig_probe" [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, drainWlSpec xs m Q X → Func.wp Γ cc_drain_wl_body xs m Q X := by
  rintro ⟨prob, work, n, mask, wlTail, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hpslen, hpslt, hn1, hn32, hfit, hwslt, hwl, huf, hQ⟩
  change BitVec 64 at prob work n mask wlTail
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn32 (by decide)
  have h10n_le : 10 * n.toNat ≤ ws.length := by omega
  have hw_1n : n.toNat ≤ ws.length := by omega
  unfold Func.wp cc_drain_wl_body
  fbranch hwlGt hwlLe
  · c0_hsteps; exact hQ wlTail ws mem rfl huf hm
  refine wp_loop_inv (ts := [i64, i64])
    (fun (wt, wh, ()) ml => ∃ ws' : List (BitVec 32),
      ws'.length = ws.length ∧ wh.toNat ≤ n.toNat ∧ wt.toNat ≤ n.toNat ∧
      SoundUFRel R n.toNat ws' ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
    (fun (_, wh, ()) _ => n.toNat - wh.toNat)
    (fun J hJ => by
      c0_hsteps; exact hJ (wlTail, 0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, hwl, huf, hm⟩)
    (fun J (wt, wh, ()) ml hi ih => ?_)
  change BitVec 64 at wt wh
  rcases hi with ⟨ws', hwl', hwh, hwt, huf', hml⟩
  clear hm
  have hfit' : 10 * n.toNat + mask.toNat + 1 ≤ ws'.length := hwl' ▸ hfit
  have hwslt' : ws'.length < 2 ^ 60 := hwl' ▸ hwslt
  fbranch hltWt hgeWt
  · have hwhLtN : wh.toNat < n.toNat := Nat.lt_of_lt_of_le hltWt hwt
    have h3wh : 3 * n.toNat + wh.toNat < ws'.length := by omega
    c0_hstraight
    refine wp_load_array (t := i32) (i := 3 * n.toNat + wh.toNat) i32_bytes_le_pow64
      (addr_cn_add_mul4 work 3 n wh (by decide) (Nat.lt_trans h3wh hwslt'))
      h3wh (by fperm hml) ?_
    c0_hstraight
    fjoin_tup (fun (wt' : Tup Val [i64]) mJ => ∃ wsJ : List (BitVec 32),
      wsJ.length = ws.length ∧ wt'.1.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat wsJ ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work wsJ ⋆ F) mJ)
    · rintro ⟨wt', ⟨⟩⟩ mJ ⟨wsJ, hwlJ, hwtJ, hufJ, hmJ⟩
      change BitVec 64 at wt'
      c0_hsteps
      exact ih (wt', wh + 1, ()) mJ (bv64_step_sub_lt hwhLtN hn60)
        ⟨wsJ, hwlJ, bv64_step_le hwhLtN hn60, hwtJ, hufJ, hmJ⟩
    · intro ⟨J1, ⟨⟩⟩ hJ1
      fbranch holdLt holdGe
      · let oldRoot := BitVec.setWidth 64 ws'[3 * n.toNat + wh.toNat]
        have h2old : 2 * n.toNat + oldRoot.toNat < ws'.length := by
          dsimp only [oldRoot]; omega
        have hufI0 : SoundUFRel R n.toNat
            (ws'.set (2 * n.toNat + oldRoot.toNat) 4294967295#32) :=
          soundUF_set_ge huf' (mul_add_ge_n (by decide))
        c0_hstraight
        refine wp_load_array (t := i32) (i := 2 * n.toNat + oldRoot.toNat) i32_bytes_le_pow64
          (addr_cn_add_mul4 work 2 n oldRoot (by decide) (Nat.lt_trans h2old hwslt'))
          h2old (by fperm hml) ?_
        c0_hstraight
        refine wp_store_array (t := i32) (i := 2 * n.toNat + oldRoot.toNat) i32_bytes_le_pow64
          (addr_cn_add_mul4 work 2 n oldRoot (by decide) (Nat.lt_trans h2old hwslt'))
          h2old (by fperm hml) fun mI0 hmI0 => ?_
        dsimp only [Arg.val] at hmI0
        c0_hstraight
        refine wp_loop_inv (ts := [i64, i64, i64])
          (fun (wt2, e, steps, ()) m2 => ∃ ws2 : List (BitVec 32),
            ws2.length = ws.length ∧ wt2.toNat ≤ n.toNat ∧ steps.toNat ≤ 2 * n.toNat ∧
            SoundUFRel R n.toNat ws2 ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2)
          (fun (_, _, steps, ()) _ => 2 * n.toNat - steps.toNat)
          (fun J2 hJ2 => by
            c0_hsteps
            exact hJ2 (_, _, 0#64, ()) mI0 ⟨_, by rw [List.length_set, hwl'], hwt,
              Nat.zero_le _, hufI0, by fperm hmI0⟩)
          (fun J2 (wt2, e, steps, ()) m2 hi2 ih2 => ?_)
        change BitVec 64 at wt2 e steps
        rcases hi2 with ⟨ws2, hwl2, hwt2, hstp2, huf2, hml2⟩
        have hfit2 : 10 * n.toNat + mask.toNat + 1 ≤ ws2.length := hwl2 ▸ hfit
        have hwslt2 : ws2.length < 2 ^ 60 := hwl2 ▸ hwslt
        fbranch heLt heGe
        · fbranch hstpLtB hstpGeB
          · have hstpLt : steps.toNat < 2 * n.toNat := by wnf_omega
            have heLtNat : e.toNat < 2 * n.toNat := by wnf_omega
            have h8e : 8 * n.toNat + e.toNat < ws2.length := by omega
            have h6e : 6 * n.toNat + e.toNat < ws2.length := by omega
            c0_hstraight
            refine wp_load_array (t := i32) (i := 8 * n.toNat + e.toNat) i32_bytes_le_pow64
              (addr_cn_add_mul4 work 8 n e (by decide) (Nat.lt_trans h8e hwslt2))
              h8e (by fperm hml2) ?_
            c0_hstraight
            refine wp_load_array (t := i32) (i := 6 * n.toNat + e.toNat) i32_bytes_le_pow64
              (addr_cn_add_mul4 work 6 n e (by decide) (Nat.lt_trans h6e hwslt2))
              h6e (by fperm hml2) ?_
            c0_hstraight
            apply wp_call_of_spec
            apply hFind
            dsimp only [findSpec, vals, Tup.map, Arg.val]
            refine ⟨ws2, R, array (t := i32) prob ps ⋆ F, by fperm hml2,
              hR, hwl2 ▸ hw_1n, hwl2 ▸ hwslt,
              by simpa only [setWidth64_toNat_32, oldRoot] using holdLt, huf2,
              fun nr ws3 m3 hwl3' _ hnr _ huf3 hm3 => ?_⟩
            clear hml2
            have hwl3 : ws3.length = ws.length := hwl3'.trans hwl2
            have hfit3 : 10 * n.toNat + mask.toNat + 1 ≤ ws3.length := hwl3 ▸ hfit
            have hwslt3 : ws3.length < 2 ^ 60 := hwl3 ▸ hwslt
            have h2nr_lt : 2 * n.toNat + nr.toNat < ws3.length := by omega
            have h8e3 : 8 * n.toNat + e.toNat < ws3.length := by omega
            have huf5 : SoundUFRel R n.toNat
                ((ws3.set (8 * n.toNat + e.toNat) (ws3[2 * n.toNat + nr.toNat]'h2nr_lt)).set
                  (2 * n.toNat + nr.toNat) (BitVec.setWidth 32 e)) :=
              soundUF_set_ge (soundUF_set_ge huf3 (mul_add_ge_n (by decide)))
                (mul_add_ge_n (by decide))
            have hwl5 :
                ((ws3.set (8 * n.toNat + e.toNat) (ws3[2 * n.toNat + nr.toNat]'h2nr_lt)).set
                  (2 * n.toNat + nr.toNat) (BitVec.setWidth 32 e)).length =
                  ws.length := by
              simp only [List.length_set]; exact hwl3
            c0_hstraight
            refine wp_load_array (t := i32) (i := 2 * n.toNat + nr.toNat) i32_bytes_le_pow64
              (addr_cn_add_mul4 work 2 n nr (by decide) (Nat.lt_trans h2nr_lt hwslt3))
              h2nr_lt hm3 ?_
            refine wp_store_array (t := i32) (i := 8 * n.toNat + e.toNat) i32_bytes_le_pow64
              (addr_cn_add_mul4 work 8 n e (by decide) (Nat.lt_trans h8e3 hwslt3))
              h8e3 hm3 fun m4 hm4 => ?_
            dsimp only [Arg.val] at hm4
            c0_hstraight
            refine wp_store_array (t := i32) (i := 2 * n.toNat + nr.toNat) i32_bytes_le_pow64
              (addr_cn_add_mul4 work 2 n nr (by decide) (Nat.lt_trans h2nr_lt hwslt3))
              (by rw [List.length_set]; exact h2nr_lt) hm4 fun m5 hm5 => ?_
            dsimp only [Arg.val] at hm5
            c0_hstraight
            fjoin_tup (fun (wt3 : Tup Val [i64]) mJ2 => ∃ wsJ2 : List (BitVec 32),
              wsJ2.length = ws.length ∧ wt3.1.toNat ≤ n.toNat ∧
              SoundUFRel R n.toNat wsJ2 ∧
              (array (t := i32) prob ps ⋆ array (t := i32) work wsJ2 ⋆ F) mJ2)
            · rintro ⟨wt3, ⟨⟩⟩ mJ2 ⟨wsJ2, hwlJ2, hwtJ2, hufJ2, hmJ2⟩
              change BitVec 64 at wt3
              c0_hsteps
              have hstp1 : (steps + 1).toNat = steps.toNat + 1 := by wnf_omega
              exact ih2 (wt3, _, steps + 1, ()) mJ2
                (by dsimp only; rw [hstp1]; exact Nat.sub_succ_lt_self _ _ hstpLt)
                ⟨wsJ2, hwlJ2, hwtJ2, hstp1 ▸ hstpLt, hufJ2, hmJ2⟩
            · intro ⟨J3, ⟨⟩⟩ hJ3
              fbranch hpNat hpGe
              · c0_hstraight
                apply wp_call_of_spec
                apply hProbe
                dsimp only [sigProbeSpec, vals, Tup.map, Arg.val]
                refine ⟨ps, _, R, F, by fperm hm5, hR, hCg, hpslen, hpslt, hn1,
                  hn32, hwl5 ▸ hfit, hwl5 ▸ hwslt, hpNat, hwt2, huf5,
                  fun wt3 ws6 m6 hwl6 hwt3 huf6 hm6 => ?_⟩
                c0_hsteps
                exact hJ3 (wt3, ()) m6 ⟨ws6, hwl6.trans hwl5, hwt3, huf6, hm6⟩
              · c0_hsteps
                exact hJ3 (wt2, ()) m5 ⟨_, hwl5, hwt2, huf5, by fperm hm5⟩
          · c0_hsteps; exact hJ1 (wt2, ()) m2 ⟨ws2, hwl2, hwt2, huf2, hml2⟩
        · c0_hsteps; exact hJ1 (wt2, ()) m2 ⟨ws2, hwl2, hwt2, huf2, hml2⟩
      · c0_hsteps; exact hJ1 (wt, ()) ml ⟨ws', hwl', hwt, huf', hml⟩
  · c0_hsteps; exact hQ wt ws' ml hwl' huf' hml

end LeanQbe.T.Examples.GrindCheckers.CC
