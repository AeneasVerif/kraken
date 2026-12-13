/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Program
import LeanQbe.T.Examples.GrindCheckers.CC.Proofs2
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge

/-!
# `GrindCheckers.CC.Proofs3`: Driver WP Proofs, `ccEnv`, & `ccModule_ok`

Verifies (`<= std3`) `cc_check_nodes`, `cc_check_pairs`, `cc_run_closure`,
`cc_check_queries`, `cc_solve_words`, `cc_solve_bytes`, and proves
`ccModule_ok : ModuleOk ccEnv cc_module`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.CC

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
/-! ## 1. Local Arithmetic, BitVec, & Separation Helpers -/

private theorem bv32_eq_of_setWidth64_zero {x : BitVec 32}
    (h : BitVec.setWidth 64 x = 0) : x.toNat = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [setWidth64_toNat_32] at h1
  exact h1

private theorem bv32_pos_of_setWidth64_ne_zero {x : BitVec 32}
    (h : ¬ BitVec.setWidth 64 x = 0) : 0 < x.toNat := by
  apply Nat.pos_of_ne_zero
  intro h0
  apply h
  apply BitVec.eq_of_toNat_eq
  rw [setWidth64_toNat_32]
  exact h0

private theorem bv64_6_4n_toNat (n : BitVec 64) (hn : n.toNat < 2 ^ 60) :
    ((6 : BitVec 64) + (4 : BitVec 64) * n).toNat = 6 + 4 * n.toNat := by
  have h4n : 4 * n.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 4)) (by decide)
  have h64n : 6 + 4 * n.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 4)) 6)
      (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (6 : BitVec 64).toNat = 6 from rfl,
    show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt h4n, Nat.mod_eq_of_lt h64n]

private theorem bv64_6_4n_2m_toNat (n m : BitVec 64)
    (h : 6 + 4 * n.toNat + 2 * m.toNat < 2 ^ 60) :
    ((6 : BitVec 64) + (4 : BitVec 64) * n + (2 : BitVec 64) * m).toNat =
      6 + 4 * n.toNat + 2 * m.toNat := by
  have hlt64 : 6 + 4 * n.toNat + 2 * m.toNat < 2 ^ 64 :=
    Nat.lt_trans h (by decide : 2 ^ 60 < 2 ^ 64)
  have hn60 : n.toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
      (Nat.le_trans (Nat.le_add_left _ 6) (Nat.le_add_right _ (2 * m.toNat)))) h
  have h2m64 : 2 * m.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt64
  rw [BitVec.toNat_add, bv64_6_4n_toNat n hn60, BitVec.toNat_mul,
    show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h2m64, Nat.mod_eq_of_lt hlt64]

private theorem add_2k_lt_of_lt {off k c len : Nat} (hk : k < c) (j : Nat) (hj : j ≤ 1)
    (hle : off + 2 * c ≤ len) : off + 2 * k + j < len := by
  have h1 : 2 * k + 2 ≤ 2 * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 hk
  have h2 : off + 2 * k + j < off + 2 * c :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
        (Nat.add_le_add_left (by simpa only [Nat.add_assoc] using h1) off))
  exact Nat.lt_of_lt_of_le h2 hle

private theorem bv64_shr2_eq {n : BitVec 64} {len : Nat}
    (hmod : n &&& 3 = 0) (hlen : len = n.toNat) : len = 4 * (n >>> 2#64).toNat := by
  rw [toNat_shr2, ← hlen]
  have hm4 := Common.toNat_mod4_of_and3 n hmod
  rw [← hlen] at hm4
  exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm4)).symm

private theorem mul4_le_of_eq_mul4 {n len : Nat} (h : len = 4 * n) (hlt : len < 2 ^ 60) :
    4 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans (h ▸ hlt) (by decide : 2 ^ 60 < 2 ^ 64))

/-! ## 2. Validation & Closure Helpers -/

/-- `cc_check_nodes` satisfies `checkNodesSpec`. -/
private theorem cc_check_nodes_wp (Γ : Env) :
    ∀ xs m Q X, checkNodesSpec xs m Q X → Func.wp Γ cc_check_nodes_body xs m Q X := by
  rintro ⟨prob, n, ⟨⟩⟩ mem Q X ⟨ps, F, hm, hpslen, hpslt, hn1, hn32, hQ⟩
  change BitVec 64 at prob n
  unfold Func.wp cc_check_nodes_body
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn32 (by decide)
  have herr0 : Q (0#64, ()) mem := hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => mem = ml ∧ i.toNat ≤ n.toNat ∧
      ∀ u < i.toNat,
        (ps.getD (6 + 4 * u) 0#32).toNat ≤ 2 ∧
        (1 ≤ (ps.getD (6 + 4 * u) 0#32).toNat →
          (ps.getD (6 + 4 * u + 2) 0#32).toNat < u) ∧
        (ps.getD (6 + 4 * u) 0#32 = 2#32 →
          (ps.getD (6 + 4 * u + 3) 0#32).toNat < u))
    (fun (i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => by
      c0_hsteps
      exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun u hu => absurd hu (Nat.not_lt_zero _)⟩)
    (fun J (i, ()) ml hi ih => ?_)
  change BitVec 64 at i
  rcases hi with ⟨rfl, hiLe, hValid⟩
  fbranch hiLt hiGe
  · have hi0_lt : 6 + 4 * i.toNat < ps.length := lt_6_4_add_of_le hiLt hpslen 0 (by decide)
    have hi2_lt : 6 + 4 * i.toNat + 2 < ps.length := lt_6_4_add_of_le hiLt hpslen 2 (by decide)
    have hi3_lt : 6 + 4 * i.toNat + 3 < ps.length := lt_6_4_add_of_le hiLt hpslen 3 (by decide)
    c0_hstraight
    refine wp_load_array (t := i32) (i := 6 + 4 * i.toNat) i32_bytes_le_pow64
      (addr_node0_mul4 prob i (Nat.lt_trans hi0_lt hpslt)) hi0_lt hm ?_
    fbranch _htagGt2 htagLe2Raw
    · c0_hsteps; exact herr0
    have hTagLe2 : (ps.getD (6 + 4 * i.toNat) 0#32).toNat ≤ 2 := by
      rw [getD0_eq_getElem _ _ hi0_lt]; exact htagLe2Raw
    c0_hstraight
    fjoin_tup (fun (_ : Tup Val []) mj1 => mem = mj1 ∧
      (1 ≤ (ps.getD (6 + 4 * i.toNat) 0#32).toNat →
        (ps.getD (6 + 4 * i.toNat + 2) 0#32).toNat < i.toNat))
    · rintro _ mj1 ⟨hmj1, hA0Lt⟩; subst mj1
      c0_hstraight
      fjoin_tup (fun (_ : Tup Val []) mj2 => mem = mj2 ∧
        (ps.getD (6 + 4 * i.toNat) 0#32 = 2#32 →
          (ps.getD (6 + 4 * i.toNat + 3) 0#32).toNat < i.toNat))
      · rintro _ mj2 ⟨hmj2, hA1Lt⟩; subst mj2
        c0_hsteps
        have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
        refine ih (i + 1, ()) mem (bv64_step_sub_lt hiLt hn60)
          ⟨rfl, bv64_step_le hiLt hn60, fun u hu => ?_⟩
        rw [hi1] at hu
        by_cases hui : u = i.toNat
        · subst hui; exact ⟨hTagLe2, hA0Lt, hA1Lt⟩
        · exact hValid u (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) hui)
      · intro ⟨J3, ⟨⟩⟩ hJ3
        fbranch _htag2 htagNe2
        · c0_hstraight
          refine wp_load_array (t := i32) (i := 6 + 4 * i.toNat + 3) i32_bytes_le_pow64
            (addr_node_off_mul4 prob i 3 (by decide) (Nat.lt_trans hi3_lt hpslt))
            hi3_lt hm ?_
          fbranch _ha1Bad ha1Ok
          · c0_hsteps; exact herr0
          c0_hsteps
          refine hJ3 () mem ⟨rfl, fun _ => ?_⟩
          rw [getD0_eq_getElem _ _ hi3_lt]; simpa only [setWidth64_toNat_32] using ha1Ok
        · c0_hsteps
          refine hJ3 () mem ⟨rfl, fun heq => ?_⟩
          rw [getD0_eq_getElem _ _ hi0_lt] at heq
          exact absurd heq htagNe2
    · intro ⟨J2, ⟨⟩⟩ hJ2
      fbranch _htagGe1 htagLt1
      · c0_hstraight
        refine wp_load_array (t := i32) (i := 6 + 4 * i.toNat + 2) i32_bytes_le_pow64
          (addr_node_off_mul4 prob i 2 (by decide) (Nat.lt_trans hi2_lt hpslt))
          hi2_lt hm ?_
        fbranch _ha0Bad ha0Ok
        · c0_hsteps; exact herr0
        c0_hsteps
        refine hJ2 () mem ⟨rfl, fun _ => ?_⟩
        rw [getD0_eq_getElem _ _ hi2_lt]; simpa only [setWidth64_toNat_32] using ha0Ok
      · c0_hsteps
        refine hJ2 () mem ⟨rfl, fun hge1 => ?_⟩
        rw [getD0_eq_getElem _ _ hi0_lt] at hge1; exact absurd hge1 (Nat.not_le_of_gt htagLt1)
  · c0_hsteps
    have hiEq : i.toNat = n.toNat := Nat.le_antisymm hiLe hiGe
    refine hQ 1#64 mem (Or.inr rfl) hm (fun _ => ⟨hpslen, fun u hu => ?_⟩)
    have hvu := hValid u (hiEq ▸ hu)
    exact ⟨hvu.1, hvu.2.1, fun h2 => hvu.2.2 (BitVec.eq_of_toNat_eq (by rw [h2]; rfl))⟩

/-- `cc_check_pairs` satisfies `checkPairsSpec`. -/
private theorem cc_check_pairs_wp (Γ : Env) :
    ∀ xs m Q X, checkPairsSpec xs m Q X → Func.wp Γ cc_check_pairs_body xs m Q X := by
  rintro ⟨prob, n, off, count, ⟨⟩⟩ mem Q X ⟨ps, F, hm, hlen, hplt, hn1, hn32, hcnt, hQ⟩
  change BitVec 64 at prob n off count
  unfold Func.wp cc_check_pairs_body
  have hcnt60 : count.toNat < 2 ^ 60 := Nat.lt_trans hcnt (by decide)
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) ml => mem = ml ∧ k.toNat ≤ count.toNat ∧
      ∀ r < k.toNat,
        (ps.getD (off.toNat + 2 * r) 0#32).toNat < n.toNat ∧
        (ps.getD (off.toNat + 2 * r + 1) 0#32).toNat < n.toNat)
    (fun (k, ()) _ => count.toNat - k.toNat)
    (fun J hJ => by
      c0_hsteps
      exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun r hr => absurd hr (Nat.not_lt_zero _)⟩)
    (fun J (k, ()) ml hi ih => ?_)
  change BitVec 64 at k
  rcases hi with ⟨rfl, hkLe, hBd⟩
  fbranch hkLt hkGe
  · have hk0_lt : off.toNat + 2 * k.toNat < ps.length :=
      add_2k_lt_of_lt hkLt 0 (by decide) hlen
    have hk1_lt : off.toNat + 2 * k.toNat + 1 < ps.length :=
      add_2k_lt_of_lt hkLt 1 (by decide) hlen
    c0_hstraight
    refine wp_load_array (t := i32) (i := off.toNat + 2 * k.toNat) i32_bytes_le_pow64
      (addr_pair0_mul4 prob off k rfl (Nat.lt_trans hk0_lt hplt)) hk0_lt hm ?_
    fbranch _hp0Bad hp0Ok
    · c0_hsteps; exact hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
    c0_hstraight
    refine wp_load_array (t := i32) (i := off.toNat + 2 * k.toNat + 1) i32_bytes_le_pow64
      (addr_pair1_mul4 prob off k rfl (Nat.lt_trans hk1_lt hplt)) hk1_lt hm ?_
    fbranch _hp1Bad hp1Ok
    · c0_hsteps; exact hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
    c0_hsteps
    have hk1 : (k + 1).toNat = k.toNat + 1 := by wnf_omega
    refine ih (k + 1, ()) mem (bv64_step_sub_lt hkLt hcnt60)
      ⟨rfl, bv64_step_le hkLt hcnt60, fun r hr => ?_⟩
    rw [hk1] at hr
    by_cases hrk : r = k.toNat
    · subst hrk
      rw [getD0_eq_getElem ps _ hk0_lt, getD0_eq_getElem ps _ hk1_lt]
      exact ⟨by simpa only [setWidth64_toNat_32] using hp0Ok,
        by simpa only [setWidth64_toNat_32] using hp1Ok⟩
    · exact hBd r (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) hrk)
  · c0_hsteps
    have hkEq : k.toNat = count.toNat := Nat.le_antisymm hkLe hkGe
    exact hQ 1#64 mem (Or.inr rfl) hm (fun _ r hr => hBd r (hkEq ▸ hr))

/-- `cc_run_closure` satisfies `runClosureSpec`. -/
private theorem cc_run_closure_wp (Γ : Env)
    (hInit : ∀ args m Q X,
      initArraysSpec args m Q X → Γ "cc_init_arrays" [i64, i64, i64] [] args m Q X)
    (hBuild : ∀ args m Q X,
      buildUsesSpec args m Q X → Γ "cc_build_uses" [i64, i64, i64] [] args m Q X)
    (hMerge : ∀ args m Q X,
      mergeSpec args m Q X → Γ "cc_merge" [i64, i64, i64, i64, i64] [i64] args m Q X)
    (hProbe : ∀ args m Q X, sigProbeSpec args m Q X →
      Γ "cc_sig_probe" [i64, i64, i64, i64, i64, i64] [i64] args m Q X)
    (hDrain : ∀ args m Q X, drainWlSpec args m Q X →
      Γ "cc_drain_wl" [i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, runClosureSpec xs m Q X → Func.wp Γ cc_run_closure_body xs m Q X := by
  rintro ⟨prob, work, n, mask, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hplen, hplt, hn1, hn27, hneqs, hfit, hwlt, hm60, hEqBd, hQ⟩
  change BitVec 64 at prob work n mask
  have hn32 : n.toNat < 2 ^ 32 := Nat.lt_trans hn27 (by decide)
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn27 (by decide)
  have hneqs60 : (ps.getD 2 0#32).toNat < 2 ^ 60 := Nat.lt_trans hneqs (by decide)
  have hps4n : 6 + 4 * n.toNat ≤ ps.length := by omega
  have h2_lt : 2 < ps.length := by omega
  have hm1p : (mask + 1).toNat = mask.toNat + 1 := by wnf_omega
  have hw_10n : 10 * n.toNat ≤ ws.length := by omega
  have hw_1n : n.toNat ≤ ws.length := by omega
  have hw_4n : 4 * n.toNat ≤ ws.length := by omega
  unfold Func.wp cc_run_closure_body
  c0_hstraight
  refine wp_load_array (t := i32) (i := 2) i32_bytes_le_pow64
    (addr_imm_mul4 prob 2 (by decide)) h2_lt (sep_assoc_r hm) ?_
  c0_hstraight
  apply wp_call_of_spec
  apply hInit
  refine ⟨ws, array (t := i32) prob ps ⋆ F, by fperm hm, hn1,
    by dsimp only [Arg.val]; rw [hm1p]; exact Nat.succ_pos _,
    by dsimp only [Arg.val]; rw [hm1p]; exact hfit, hwlt,
    fun ws1 m1 hwl1 hinit1 hm1 => ?_⟩
  clear hm
  have huf1 : SoundUFRel R n.toNat ws1 := soundUF_init hR n.toNat hn32 ws1 (hwl1 ▸ hw_1n) hinit1
  c0_hstraight
  apply wp_call_of_spec
  apply hBuild
  refine ⟨ps, ws1, F, by fperm hm1, hps4n, hplt, hwl1 ▸ hw_10n, hwl1 ▸ hwlt,
    fun ws2 m2 hwl2' hpres2 hm2 => ?_⟩
  clear hm1
  have hwl2 : ws2.length = ws.length := hwl2'.trans hwl1
  have huf2 : SoundUFRel R n.toNat ws2 := soundUF_of_eq_lt huf1 hwl2' hpres2
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64])
    (fun (wlTail, i, ()) m3 => ∃ ws3 : List (BitVec 32),
      ws3.length = ws.length ∧ i.toNat ≤ n.toNat ∧ wlTail.toNat ≤ n.toNat ∧
      SoundUFRel R n.toNat ws3 ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work ws3 ⋆ F) m3)
    (fun (_, i, ()) _ => n.toNat - i.toNat)
    (fun J1 hJ1 => by
      c0_hsteps
      exact hJ1 (0#64, 0#64, ()) m2 ⟨ws2, hwl2, Nat.zero_le _, Nat.zero_le _, huf2, hm2⟩)
    (fun J1 (wlTail, i, ()) m3 hi1 ih1 => ?_)
  change BitVec 64 at wlTail i
  rcases hi1 with ⟨ws3, hwl3, hiLe, hwlT3, huf3, hm3⟩
  clear hm2
  fbranch hiLt hiGe
  · have hi0_lt : 6 + 4 * i.toNat < ps.length := lt_6_4_add_of_le hiLt hps4n 0 (by decide)
    c0_hstraight
    refine wp_load_array (t := i32) (i := 6 + 4 * i.toNat) i32_bytes_le_pow64
      (addr_node0_mul4 prob i (Nat.lt_trans hi0_lt hplt)) hi0_lt (sep_assoc_r hm3) ?_
    c0_hstraight
    fjoin_tup (fun (wlT' : Tup Val [i64]) mJ => ∃ wsJ : List (BitVec 32),
      wsJ.length = ws.length ∧ wlT'.1.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat wsJ ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work wsJ ⋆ F) mJ)
    · rintro ⟨wlT', ⟨⟩⟩ mJ ⟨wsJ, hwlJ, hwlTJ, hufJ, hmJ⟩
      c0_hsteps
      exact ih1 (wlT', i + 1, ()) mJ (bv64_step_sub_lt hiLt hn60)
        ⟨wsJ, hwlJ, bv64_step_le hiLt hn60, hwlTJ, hufJ, hmJ⟩
    · intro ⟨J2, ⟨⟩⟩ hJ2
      fbranch hT hF
      · c0_hstraight
        apply wp_call_of_spec
        apply hProbe
        refine ⟨ps, ws3, R, F, hm3, hR, hCg, hps4n, hplt, hn1, hn32,
          hwl3 ▸ hfit, hwl3 ▸ hwlt, hiLt, hwlT3, huf3,
          fun wlT' ws4 m4 hwl4 hwlT4 huf4 hm4 => ?_⟩
        c0_hsteps
        exact hJ2 (wlT', ()) m4 ⟨ws4, hwl4.trans hwl3, hwlT4, huf4, hm4⟩
      · c0_hsteps; exact hJ2 (wlTail, ()) m3 ⟨ws3, hwl3, hwlT3, huf3, hm3⟩
  · clear ih1 hiLe
    c0_hstraight
    have hps2_nat : (BitVec.setWidth 64 ps[2]).toNat = (ps.getD 2 0#32).toNat := by
      rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 h2_lt]
    have heqsOff_nat : ((6 : BitVec 64) + (4 : BitVec 64) * n).toNat = 6 + 4 * n.toNat :=
      bv64_6_4n_toNat n hn60
    refine wp_loop_inv (ts := [i64, i64])
      (fun (wlT, k, ()) m4 => ∃ ws4 : List (BitVec 32),
        ws4.length = ws.length ∧ k.toNat ≤ (ps.getD 2 0#32).toNat ∧ wlT.toNat ≤ n.toNat ∧
        SoundUFRel R n.toNat ws4 ∧
        (array (t := i32) prob ps ⋆ array (t := i32) work ws4 ⋆ F) m4)
      (fun (_, k, ()) _ => (ps.getD 2 0#32).toNat - k.toNat)
      (fun J2 hJ2 => by
        c0_hsteps
        exact hJ2 (wlTail, 0#64, ()) m3 ⟨ws3, hwl3, Nat.zero_le _, hwlT3, huf3, hm3⟩)
      (fun J2 (wlT, k, ()) m4 hi2 ih2 => ?_)
    change BitVec 64 at wlT k
    rcases hi2 with ⟨ws4, hwl4, hkLe, hwlT4, huf4, hm4⟩
    clear hm3
    fbranch hkLtB hkGeB
    · have hkLt : k.toNat < (ps.getD 2 0#32).toNat := hps2_nat ▸ hkLtB
      have hk0_lt : 6 + 4 * n.toNat + 2 * k.toNat < ps.length :=
        add_2k_lt_of_lt hkLt 0 (by decide) hplen
      have hk1_lt : 6 + 4 * n.toNat + 2 * k.toNat + 1 < ps.length :=
        add_2k_lt_of_lt hkLt 1 (by decide) hplen
      c0_hstraight
      refine wp_load_array (t := i32) (i := 6 + 4 * n.toNat + 2 * k.toNat) i32_bytes_le_pow64
        (addr_pair0_mul4 prob _ k heqsOff_nat (Nat.lt_trans hk0_lt hplt))
        hk0_lt (sep_assoc_r hm4) ?_
      c0_hstraight
      refine wp_load_array (t := i32) (i := 6 + 4 * n.toNat + 2 * k.toNat + 1) i32_bytes_le_pow64
        (addr_pair1_mul4 prob _ k heqsOff_nat (Nat.lt_trans hk1_lt hplt))
        hk1_lt (sep_assoc_r hm4) ?_
      have hPair := hEqBd k.toNat hkLt
      have h0lt :
          (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * k.toNat]'hk0_lt)).toNat < n.toNat := by
        rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hk0_lt]; exact hPair.1
      have h1lt :
          (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * k.toNat + 1]'hk1_lt)).toNat < n.toNat := by
        rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hk1_lt]; exact hPair.2.1
      have hRpair :
          R (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * k.toNat]'hk0_lt)).toNat
            (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * k.toNat + 1]'hk1_lt)).toNat := by
        rw [setWidth64_toNat_32, setWidth64_toNat_32,
          ← getD0_eq_getElem ps _ hk0_lt, ← getD0_eq_getElem ps _ hk1_lt]
        exact hPair.2.2
      c0_hstraight
      apply wp_call_of_spec
      apply hMerge
      dsimp only [mergeSpec, vals, Tup.map, Arg.val]
      refine ⟨ws4, R, array (t := i32) prob ps ⋆ F, by fperm hm4,
        hR, hn1, hn32, hwl4 ▸ hw_4n, hwl4 ▸ hwlt, h0lt, h1lt, hwlT4, hRpair, huf4,
        fun wlT' ws5 m5 hwl5 hwlT5 huf5 hm5 => ?_⟩
      c0_hsteps
      have hk1Nat : (k + 1).toNat = k.toNat + 1 := by wnf_omega
      exact ih2 (wlT', k + 1, ()) m5
        (by dsimp only; rw [hk1Nat]; exact Nat.sub_succ_lt_self _ _ hkLt)
        ⟨ws5, hwl5.trans hwl4, hk1Nat ▸ hkLt, hwlT5, huf5, by fperm hm5⟩
    · c0_hstraight
      apply wp_call_of_spec
      apply hDrain
      dsimp only [drainWlSpec, vals, Tup.map, Arg.val]
      refine ⟨ps, ws4, R, F, hm4, hR, hCg, hps4n, hplt, hn1, hn32,
        hwl4 ▸ hfit, hwl4 ▸ hwlt, hwlT4, huf4,
        fun wlT' ws5 m5 hwl5 huf5 hm5 => ?_⟩
      c0_hsteps
      exact hQ ws5 m5 (hwl5.trans hwl4) huf5 hm5

/-- `cc_check_queries` satisfies `checkQueriesSpec`. -/
private theorem cc_check_queries_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, checkQueriesSpec xs m Q X → Func.wp Γ cc_check_queries_body xs m Q X := by
  rintro ⟨prob, work, n, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hplen, hplt, hn1, hn32, hwlen, hwlt, hGoalBd, hDisBd, huf, hQ⟩
  change BitVec 64 at prob work n
  have h2_lt : 2 < ps.length := by omega
  have h3_lt : 3 < ps.length := by omega
  have h4_lt : 4 < ps.length := by omega
  have h5_lt : 5 < ps.length := by omega
  have hps2_eq : (BitVec.setWidth 64 ps[2]).toNat = (ps.getD 2 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 h2_lt]
  have hps3_eq : (BitVec.setWidth 64 ps[3]).toNat = (ps.getD 3 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 3 h3_lt]
  unfold Func.wp cc_check_queries_body
  c0_hstraight
  refine wp_load_array (t := i32) (i := 2) i32_bytes_le_pow64
    (addr_imm_mul4 prob 2 (by decide)) h2_lt (sep_assoc_r hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (i := 3) i32_bytes_le_pow64
    (addr_imm_mul4 prob 3 (by decide)) h3_lt (sep_assoc_r hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (i := 4) i32_bytes_le_pow64
    (addr_imm_mul4 prob 4 (by decide)) h4_lt (sep_assoc_r hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (i := 5) i32_bytes_le_pow64
    (addr_imm_mul4 prob 5 (by decide)) h5_lt (sep_assoc_r hm) ?_
  fbranch hndZ hndNz
  · have hnd0 : (ps.getD 3 0#32).toNat = 0 := by
      rw [getD0_eq_getElem ps 3 h3_lt]; exact bv32_eq_of_setWidth64_zero hndZ
    have ⟨hlLt, hrLt⟩ := hGoalBd hnd0
    have hl64 : (BitVec.setWidth 64 ps[4]).toNat < n.toNat := by
      simpa only [← getD0_eq_getElem ps 4 h4_lt, setWidth64_toNat_32] using hlLt
    have hr64 : (BitVec.setWidth 64 ps[5]).toNat < n.toNat := by
      simpa only [← getD0_eq_getElem ps 5 h5_lt, setWidth64_toNat_32] using hrLt
    c0_hstraight
    apply wp_call_of_spec
    apply hFind
    refine ⟨ws, R, array (t := i32) prob ps ⋆ F, by fperm hm, hR, hwlen, hwlt, hl64, huf,
      fun rl ws1 m1 hwl1 _ _ hRl' huf1 hm1 => ?_⟩
    clear hm
    have hRl : R (ps.getD 4 0#32).toNat rl.toNat := by
      simpa only [Arg.val, ← getD0_eq_getElem ps 4 h4_lt, setWidth64_toNat_32] using hRl'
    c0_hstraight
    apply wp_call_of_spec
    apply hFind
    refine ⟨ws1, R, array (t := i32) prob ps ⋆ F, hm1, hR, hwl1 ▸ hwlen, hwl1 ▸ hwlt,
      hr64, huf1, fun rr ws2 m2 hwl2' _ _ hRr' huf2 hm2 => ?_⟩
    clear hm1
    have hwl2 : ws2.length = ws.length := hwl2'.trans hwl1
    have hRr : R (ps.getD 5 0#32).toNat rr.toNat := by
      simpa only [Arg.val, ← getD0_eq_getElem ps 5 h5_lt, setWidth64_toNat_32] using hRr'
    c0_hstraight
    fjoin_tup (fun (r : Tup Val [i64]) m' =>
      m2 = m' ∧ (r.1 = 0#64 ∨ r.1 = 1#64) ∧ (r.1 = 1#64 → rl = rr))
    · rintro ⟨r, ⟨⟩⟩ m' ⟨hm', hr01, hEqOf1⟩; subst m'
      c0_hsteps
      refine hQ r ws2 m2 hwl2 hr01 huf2 (by fperm hm2) (fun hr1 => ?_)
      exact Or.inl ⟨hnd0, hR.2.2 _ _ _ hRl (hR.2.1 _ _ (hEqOf1 hr1 ▸ hRr))⟩
    · intro ⟨Jg, ⟨⟩⟩ hJg
      fbranch hrlEq _hrlNe
      · c0_hsteps; exact hJg (1#64, ()) m2 ⟨rfl, Or.inr rfl, fun _ => hrlEq⟩
      · c0_hsteps; exact hJg (0#64, ()) m2 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
  · have hndPos : 0 < (ps.getD 3 0#32).toNat := by
      rw [getD0_eq_getElem ps 3 h3_lt]; exact bv32_pos_of_setWidth64_ne_zero hndNz
    have hnd60 : (ps.getD 3 0#32).toNat < 2 ^ 60 := by
      rw [getD0_eq_getElem ps 3 h3_lt]; exact Nat.lt_trans ps[3].isLt (by decide)
    have hdisOff_eq : (6#64 + 4#64 * n + 2#64 * BitVec.setWidth 64 ps[2]).toNat =
        6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat := by
      have h1 := bv64_6_4n_2m_toNat n (BitVec.setWidth 64 ps[2]) (by omega)
      rwa [hps2_eq] at h1
    c0_hstraight
    refine wp_loop_inv (ts := [i64])
      (fun (j, ()) ml => ∃ ws' : List (BitVec 32),
        ws'.length = ws.length ∧ j.toNat ≤ (ps.getD 3 0#32).toNat ∧ SoundUFRel R n.toNat ws' ∧
        (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
      (fun (j, ()) _ => (ps.getD 3 0#32).toNat - j.toNat)
      (fun J hJ => by c0_hsteps; exact hJ (0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, huf, hm⟩)
      (fun J (j, ()) ml hi ih => ?_)
    change BitVec 64 at j
    rcases hi with ⟨ws', hwl', hjLe, huf', hm'⟩
    clear hm
    fbranch hjLtB hjGeB
    · have hjLt : j.toNat < (ps.getD 3 0#32).toNat := hps3_eq ▸ hjLtB
      have hj0_lt :
          6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat < ps.length :=
        add_2k_lt_of_lt hjLt 0 (by decide) hplen
      have hj1_lt :
          6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1 < ps.length :=
        add_2k_lt_of_lt hjLt 1 (by decide) hplen
      have hPair := hDisBd j.toNat hjLt
      have hlLt :
          (BitVec.setWidth 64
            (ps[6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat]'hj0_lt)).toNat <
            n.toNat := by
        rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hj0_lt]; exact hPair.1
      have hrLt :
          (BitVec.setWidth 64
            (ps[6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1]'hj1_lt)).toNat <
            n.toNat := by
        rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hj1_lt]; exact hPair.2
      c0_hstraight
      refine wp_load_array (t := i32)
        (i := 6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat) i32_bytes_le_pow64
        (addr_pair0_mul4 prob _ j hdisOff_eq (Nat.lt_trans hj0_lt hplt))
        hj0_lt (sep_assoc_r hm') ?_
      c0_hstraight
      apply wp_call_of_spec
      apply hFind
      dsimp only [findSpec, vals, Tup.map, Arg.val]
      refine ⟨ws', R, array (t := i32) prob ps ⋆ F, by fperm hm', hR,
        hwl' ▸ hwlen, hwl' ▸ hwlt, hlLt, huf',
        fun rl ws1 m1 hwl1' _ _ hRl' huf1 hm1 => ?_⟩
      clear hm'
      have hwl1 : ws1.length = ws.length := hwl1'.trans hwl'
      have hRl :
          R (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat) 0#32).toNat
            rl.toNat := by
        rw [getD0_eq_getElem ps _ hj0_lt]
        simpa only [setWidth64_toNat_32] using hRl'
      c0_hstraight
      refine wp_load_array (t := i32)
        (i := 6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1) i32_bytes_le_pow64
        (addr_pair1_mul4 prob _ j hdisOff_eq (Nat.lt_trans hj1_lt hplt)) hj1_lt (by fperm hm1) ?_
      c0_hstraight
      apply wp_call_of_spec
      apply hFind
      dsimp only [findSpec, vals, Tup.map, Arg.val]
      refine ⟨ws1, R, array (t := i32) prob ps ⋆ F, hm1, hR,
        hwl1 ▸ hwlen, hwl1 ▸ hwlt, hrLt, huf1,
        fun rr ws2 m2 hwl2' _ _ hRr' huf2 hm2 => ?_⟩
      clear hm1
      have hwl2 : ws2.length = ws.length := hwl2'.trans hwl1
      have hRr :
          R (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1)
            0#32).toNat rr.toNat := by
        rw [getD0_eq_getElem ps _ hj1_lt]
        simpa only [setWidth64_toNat_32] using hRr'
      fbranch hEq hNe
      · c0_hsteps
        exact hQ 1#64 ws2 m2 hwl2 (Or.inr rfl) huf2 (by fperm hm2)
          (fun _ => Or.inr ⟨hndPos, j.toNat, hjLt,
            hR.2.2 _ _ _ hRl (hR.2.1 _ _ (hEq ▸ hRr))⟩)
      · c0_hsteps
        have hj1 : (j + 1).toNat = j.toNat + 1 := by wnf_omega
        exact ih (j + 1, ()) m2
          (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt)
          ⟨ws2, hwl2, hj1 ▸ hjLt, huf2, by fperm hm2⟩
    · c0_hsteps
      exact hQ 0#64 ws' ml hwl' (Or.inl rfl) huf' hm' (fun h => absurd h (by decide))

/-! ## 3. Word-Level Driver, Byte-Level Entrypoint, & `ccModule_ok` -/

/-- `cc_solve_words` satisfies `solveWordsSpec`. -/
private theorem cc_solve_words_wp (Γ : Env)
    (hNodes : ∀ args m Q X,
      checkNodesSpec args m Q X → Γ "cc_check_nodes" [i64, i64] [i64] args m Q X)
    (hPairs : ∀ args m Q X,
      checkPairsSpec args m Q X → Γ "cc_check_pairs" [i64, i64, i64, i64] [i64] args m Q X)
    (hClosure : ∀ args m Q X,
      runClosureSpec args m Q X → Γ "cc_run_closure" [i64, i64, i64, i64] [] args m Q X)
    (hQueries : ∀ args m Q X,
      checkQueriesSpec args m Q X → Γ "cc_check_queries" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, solveWordsSpec xs m Q X → Func.wp Γ cc_solve_words_body xs m Q X := by
  rintro ⟨prob, pwords, work, wwords, ⟨⟩⟩ mem Q X ⟨ps, ws, F, hm, hplen, hwlen, hplt, hwlt, hQ⟩
  change BitVec 64 at prob pwords work wwords
  unfold Func.wp cc_solve_words_body
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 ws mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  fbranch _hp6Bad hp6Ok
  · c0_hsteps; exact herr0
  have hps6 : 6 ≤ ps.length := hplen ▸ hp6Ok
  have h0_lt : 0 < ps.length := by omega
  have h1_lt : 1 < ps.length := by omega
  have h2_lt : 2 < ps.length := by omega
  have h3_lt : 3 < ps.length := by omega
  have h4_lt : 4 < ps.length := by omega
  have h5_lt : 5 < ps.length := by omega
  c0_hstraight
  refine wp_load_array (t := i32) (i := 0) i32_bytes_le_pow64
    (addr_imm_mul4 prob 0 (by decide)) h0_lt (sep_assoc_r hm) ?_
  fbranch _hmagicBad hmagicOk
  · c0_hsteps; exact herr0
  c0_hstraight
  refine wp_load_array (t := i32) (i := 1) i32_bytes_le_pow64
    (addr_imm_mul4 prob 1 (by decide)) h1_lt (sep_assoc_r hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (i := 2) i32_bytes_le_pow64
    (addr_imm_mul4 prob 2 (by decide)) h2_lt (sep_assoc_r hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (i := 3) i32_bytes_le_pow64
    (addr_imm_mul4 prob 3 (by decide)) h3_lt (sep_assoc_r hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (i := 4) i32_bytes_le_pow64
    (addr_imm_mul4 prob 4 (by decide)) h4_lt (sep_assoc_r hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (i := 5) i32_bytes_le_pow64
    (addr_imm_mul4 prob 5 (by decide)) h5_lt (sep_assoc_r hm) ?_
  fbranch _hn0 _hnNz
  · c0_hsteps; exact herr0
  fbranch _hnHi _hnLe
  · c0_hsteps; exact herr0
  fbranch _hneqHi _hneqLe
  · c0_hsteps; exact herr0
  fbranch _hndisHi _hndisLe
  · c0_hsteps; exact herr0
  fbranch _hpwBad _hpwEq
  · c0_hsteps; exact herr0
  have hMagic' : ps.getD 0 0#32 = BitVec.ofNat 32 ccMagic := by
    rw [getD0_eq_getElem ps 0 h0_lt]; exact hmagicOk
  have hps1_sw : (BitVec.setWidth 64 ps[1]).toNat = (ps.getD 1 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 1 h1_lt]
  have hps2_sw : (BitVec.setWidth 64 ps[2]).toNat = (ps.getD 2 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 h2_lt]
  have hps3_sw : (BitVec.setWidth 64 ps[3]).toNat = (ps.getD 3 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 3 h3_lt]
  have hn1 : 1 ≤ (ps.getD 1 0#32).toNat := by rw [← hps1_sw]; wnf_omega
  have hnLt27 : (ps.getD 1 0#32).toNat < 2 ^ 27 := by rw [← hps1_sw]; wnf_omega
  have hNeqsLt : (ps.getD 2 0#32).toNat < 2 ^ 29 := by rw [← hps2_sw]; wnf_omega
  have hNdiseqsLt : (ps.getD 3 0#32).toNat < 2 ^ 29 := by rw [← hps3_sw]; wnf_omega
  have hEqOff : ((6 : BitVec 64) + (4 : BitVec 64) * BitVec.setWidth 64 ps[1]).toNat =
      6 + 4 * (ps.getD 1 0#32).toNat := by rw [← hps1_sw]; wnf_omega
  have hDisOff : ((6 : BitVec 64) + (4 : BitVec 64) * BitVec.setWidth 64 ps[1] +
      (2 : BitVec 64) * BitVec.setWidth 64 ps[2]).toNat =
      6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat := by
    have h1 := bv64_6_4n_2m_toNat (BitVec.setWidth 64 ps[1]) (BitVec.setWidth 64 ps[2])
      (by omega)
    rwa [hps1_sw, hps2_sw] at h1
  have hpsEqLen : ps.length =
      6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat +
      2 * (ps.getD 3 0#32).toNat := by
    rw [← hplen]; wnf_omega
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (cap, ()) ml => 2 ≤ cap.toNat ∧ cap.toNat < 4 * (ps.getD 1 0#32).toNat ∧ mem = ml)
    (fun (cap, ()) _ => 2 * (ps.getD 1 0#32).toNat - cap.toNat)
    (fun J hJ => by
      c0_hsteps
      exact hJ (2#64, ()) mem ⟨by decide, show 2 < 4 * _ by omega, rfl⟩)
    (fun J (cap, ()) ml hi ih => ?_)
  change BitVec 64 at cap
  rcases hi with ⟨hcap2, hcap4n, rfl⟩
  fbranch hcapLt hcapGe
  · c0_hsteps
    exact ih (cap + cap, ()) mem (by dsimp only; wnf_omega)
      ⟨by wnf_omega, by wnf_omega, rfl⟩
  · fbranch hwwLt hwwGe
    · c0_hsteps; exact herr0
    have hfit : 10 * (ps.getD 1 0#32).toNat + (cap - 1#64).toNat + 1 ≤ ws.length := by
      wnf_omega
    have hmaskLt : (cap - 1#64).toNat < 2 ^ 60 := by wnf_omega
    c0_hstraight
    fjoin_tup (fun (_ : Tup Val []) mg => mg = mem ∧
      ((ps.getD 3 0#32).toNat = 0 →
        (ps.getD 4 0#32).toNat < (ps.getD 1 0#32).toNat ∧
        (ps.getD 5 0#32).toNat < (ps.getD 1 0#32).toNat))
    · rintro _ mg ⟨hmg, hGoalBd⟩; subst mg
      c0_hstraight
      apply wp_call_of_spec
      apply hNodes
      dsimp only [checkNodesSpec, vals, Tup.map, Arg.val]
      refine ⟨ps, array (t := i32) work ws ⋆ F, sep_assoc_r hm,
        by rw [hps1_sw, hpsEqLen]; omega,
        hplt, by rw [hps1_sw]; exact hn1,
        by rw [hps1_sw]; omega,
        fun rN mN hrN hmN hNodesOk => ?_⟩
      clear hm
      fbranch hrN0 hrNNe0
      · c0_hsteps
        exact hQ 0#64 ws mN rfl (Or.inl rfl) (sep_assoc_l hmN)
          (fun h => absurd h (by decide))
      have hValN : ValidNodes ps (ps.getD 1 0#32).toNat := by
        have hv := hNodesOk (hrN.resolve_left hrNNe0)
        rwa [hps1_sw] at hv
      c0_hstraight
      apply wp_call_of_spec
      apply hPairs
      dsimp only [checkPairsSpec, vals, Tup.map, Arg.val]
      refine ⟨ps, array (t := i32) work ws ⋆ F, hmN,
        by rw [hEqOff, hps2_sw, hpsEqLen]; omega,
        hplt, by rw [hps1_sw]; exact hn1,
        by rw [hps1_sw]; omega,
        by rw [hps2_sw]; exact hNeqsLt,
        fun rE mE hrE hmE hEqsOk => ?_⟩
      clear hmN
      fbranch hrE0 hrENe0
      · c0_hsteps
        exact hQ 0#64 ws mE rfl (Or.inl rfl) (sep_assoc_l hmE)
          (fun h => absurd h (by decide))
      have hEqBd := by
        simpa only [hEqOff, hps2_sw, hps1_sw] using
          hEqsOk (hrE.resolve_left hrENe0)
      c0_hstraight
      apply wp_call_of_spec
      apply hPairs
      dsimp only [checkPairsSpec, vals, Tup.map, Arg.val]
      refine ⟨ps, array (t := i32) work ws ⋆ F, hmE,
        by rw [hDisOff, hps3_sw, hpsEqLen]; omega,
        hplt, by rw [hps1_sw]; exact hn1,
        by rw [hps1_sw]; omega,
        by rw [hps3_sw]; exact hNdiseqsLt,
        fun rD mD hrD hmD hDisOk => ?_⟩
      clear hmE
      fbranch hrD0 hrDNe0
      · c0_hsteps
        exact hQ 0#64 ws mD rfl (Or.inl rfl) (sep_assoc_l hmD)
          (fun h => absurd h (by decide))
      have hDisBd := by
        simpa only [hDisOff, hps3_sw, hps1_sw] using
          hDisOk (hrD.resolve_left hrDNe0)
      let R := CcEq ps (ps.getD 1 0#32).toNat
        (ps.getD 2 0#32).toNat (6 + 4 * (ps.getD 1 0#32).toNat)
      c0_hstraight
      apply wp_call_of_spec
      apply hClosure
      dsimp only [runClosureSpec, vals, Tup.map, Arg.val]
      refine ⟨ps, ws, R, F, sep_assoc_l hmD,
        ccEq_equiv ps _ _ _, hps1_sw ▸ ccEq_congr ps _ _ _,
        by rw [hps1_sw, hpsEqLen]; omega, hplt, hps1_sw ▸ hn1, hps1_sw ▸ hnLt27,
        hNeqsLt, hps1_sw ▸ hfit, hwlt, hmaskLt,
        by rw [hps1_sw]; exact fun k hk => ⟨(hEqBd k hk).1, (hEqBd k hk).2, CcEq.hyp k hk⟩,
        fun ws' mC hwl' huf' hmC => ?_⟩
      clear hmD
      c0_hstraight
      apply wp_call_of_spec
      apply hQueries
      dsimp only [checkQueriesSpec, vals, Tup.map, Arg.val]
      have h10n_ws' : (BitVec.setWidth 64 ps[1]).toNat ≤ ws'.length := by rw [hps1_sw]; omega
      refine ⟨ps, ws', R, F, hmC, ccEq_equiv ps _ _ _,
        by rw [hps1_sw, hpsEqLen]; exact Nat.le_refl _,
        hplt, hps1_sw ▸ hn1, hps1_sw ▸ Nat.lt_trans hnLt27 (by decide), h10n_ws', hwl' ▸ hwlt,
        by rw [hps1_sw]; exact hGoalBd,
        by rw [hps1_sw]; exact hDisBd,
        huf', fun rQ ws'' mF hwl'' hrQ _ hmF hRes => ?_⟩
      c0_hsteps
      refine hQ rQ ws'' mF (hwl''.trans hwl') hrQ hmF (fun hr1 => ?_)
      refine ⟨hps6, hMagic', (ps.getD 1 0#32).toNat, (ps.getD 2 0#32).toNat,
        (ps.getD 3 0#32).toNat, rfl, rfl, rfl, hn1,
        Nat.lt_trans hnLt27 (by decide), hpsEqLen, hValN, hEqBd, hDisBd, ?_⟩
      rw [hps1_sw] at hRes
      rcases hRes hr1 with ⟨hd0, hcc⟩ | ⟨hpos, j, hj, hcc⟩
      · exact Or.inl ⟨hd0, (hGoalBd hd0).1, (hGoalBd hd0).2, hcc⟩
      · exact Or.inr ⟨hpos, j, hj, hcc⟩
    · intro ⟨Jg, ⟨⟩⟩ hJg
      fbranch _hnd0 hndNe0
      · fbranch _hglBad hglLt
        · c0_hsteps; exact herr0
        fbranch _hgrBad hgrLt
        · c0_hsteps; exact herr0
        c0_hsteps
        refine hJg () mem ⟨rfl, fun _ => ?_⟩
        rw [getD0_eq_getElem ps 4 h4_lt, getD0_eq_getElem ps 5 h5_lt, ← hps1_sw]
        exact ⟨by simpa only [setWidth64_toNat_32] using hglLt,
          by simpa only [setWidth64_toNat_32] using hgrLt⟩
      · c0_hsteps
        refine hJg () mem ⟨rfl, fun h0 => ?_⟩
        exfalso
        apply hndNe0
        apply BitVec.eq_of_toNat_eq
        rwa [hps3_sw]

/-- `cc_solve_bytes` satisfies `solveBytesSpec`. -/
public theorem cc_solve_bytes_wp (Γ : Env)
    (hWords : ∀ args m Q X, solveWordsSpec args m Q X →
      Γ "cc_solve_words" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, solveBytesSpec xs m Q X → Func.wp Γ cc_solve_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, F, hm, hpl, hcl, hwl, hpblt, hcblt, hwblt, hQ⟩
  change BitVec 64 at prob plen cert clen work wlen
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  unfold Func.wp cc_solve_bytes_body
  c0_hsteps_nogrp <;> try exact herr0
  have hpDiv : pb.length = 4 * (plen >>> 2#64).toNat := bv64_shr2_eq ‹_› hpl.symm
  have hwDiv : wb.length = 4 * (wlen >>> 2#64).toNat := bv64_shr2_eq ‹_› hwl.symm
  obtain ⟨ps, hpsLen, hpsBytes⟩ := exists_words32 _ pb hpDiv
  obtain ⟨ws, hwsLen, hwsBytes⟩ := exists_words32 _ wb hwDiv
  have h4p : 4 * ps.length ≤ 2 ^ 64 :=
    mul4_le_of_eq_mul4 (by rw [← length_bytesOf32, hpsBytes]) hpblt
  have h4w : 4 * ws.length ≤ 2 ^ 64 :=
    mul4_le_of_eq_mul4 (by rw [← length_bytesOf32, hwsBytes]) hwblt
  have hmArr : (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ (bytes cert cb ⋆ F)) mem := by
    rw [← hpsBytes, ← array32_eq_bytes prob ps h4p,
      ← hwsBytes, ← array32_eq_bytes work ws h4w] at hm
    fperm hm
  apply wp_call_of_spec
  apply hWords
  refine ⟨ps, ws, bytes cert cb ⋆ F, hmArr, hpsLen.symm, hwsLen.symm,
    by rw [← hpsBytes, length_bytesOf32] at hpblt; omega,
    by rw [← hwsBytes, length_bytesOf32] at hwblt; omega,
    fun r ws' mem' hwl' hr01 hm' hok => ?_⟩
  c0_hsteps
  let wb' := bytesOf (t := i32) ws'
  have hwb'Len : wb'.length = wb.length := by
    rw [length_bytesOf32, hwl', ← hwsBytes, length_bytesOf32]
  have hmBytes' : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ F) mem' := by
    have h4w' : 4 * ws'.length ≤ 2 ^ 64 := by
      have h4len : 4 * ws.length = wb.length := by rw [← hwsBytes, length_bytesOf32]
      omega
    dsimp only [Arg.val] at hm'
    rw [array32_eq_bytes work ws' h4w', array32_eq_bytes prob ps h4p] at hm'
    rw [← hpsBytes]
    fperm hm'
  exact hQ r wb' mem' hwb'Len hr01 hmBytes' (fun h1 => ⟨ps, hpsBytes, hok h1⟩)

/-- Contract environment binding all 14 functions of `cc_module`. -/
@[expose] public def ccEnv : Env
  | "cc_init_arrays", [.bits 64, .bits 64, .bits 64], [] => initArraysSpec
  | "cc_push_use", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => pushUseSpec
  | "cc_build_uses", [.bits 64, .bits 64, .bits 64], [] => buildUsesSpec
  | "cc_find", [.bits 64, .bits 64, .bits 64], [.bits 64] => findSpec
  | "cc_merge", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergeSpec
  | "cc_sig_unlink", [.bits 64, .bits 64, .bits 64, .bits 64], [] => sigUnlinkSpec
  | "cc_sig_probe",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sigProbeSpec
  | "cc_drain_wl", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => drainWlSpec
  | "cc_check_nodes", [.bits 64, .bits 64], [.bits 64] => checkNodesSpec
  | "cc_check_pairs", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkPairsSpec
  | "cc_run_closure", [.bits 64, .bits 64, .bits 64, .bits 64], [] => runClosureSpec
  | "cc_check_queries", [.bits 64, .bits 64, .bits 64], [.bits 64] => checkQueriesSpec
  | "cc_solve_words", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => solveWordsSpec
  | "cc_solve_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => solveBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem cc_module_acyclic : cc_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function of `cc_module` is well formed and satisfies its contract. -/
public theorem ccModule_ok : ModuleOk ccEnv cc_module := by
  refine Module.moduleOk_of_checkAcyclic cc_module_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [cc_module, cc_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact cc_init_arrays_wf
    · exact cc_push_use_wf
    · exact cc_build_uses_wf
    · exact cc_find_wf
    · exact cc_merge_wf
    · exact cc_sig_unlink_wf
    · exact cc_sig_probe_wf
    · exact cc_drain_wl_wf
    · exact cc_check_nodes_wf
    · exact cc_check_pairs_wf
    · exact cc_run_closure_wf
    · exact cc_check_queries_wf
    · exact cc_solve_words_wf
    · exact cc_solve_bytes_wf
  · simp only [cc_module, cc_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact cc_init_arrays_wp ccEnv
    · exact cc_push_use_wp ccEnv
    · exact cc_build_uses_wp ccEnv (fun _ _ _ _ h => h)
    · exact cc_find_wp ccEnv
    · exact cc_merge_wp ccEnv (fun _ _ _ _ h => h)
    · exact cc_sig_unlink_wp ccEnv
    · exact cc_sig_probe_wp ccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    · exact cc_drain_wl_wp ccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact cc_check_nodes_wp ccEnv
    · exact cc_check_pairs_wp ccEnv
    · exact cc_run_closure_wp ccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact cc_check_queries_wp ccEnv (fun _ _ _ _ h => h)
    · exact cc_solve_words_wp ccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact cc_solve_bytes_wp ccEnv (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.CC
