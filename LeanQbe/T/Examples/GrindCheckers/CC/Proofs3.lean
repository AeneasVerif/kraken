/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Program
import LeanQbe.T.Examples.GrindCheckers.CC.Proofs2
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CC.Proofs3`: Driver WP Proofs, `ccEnv`, & `ccModule_ok`

Verifies (`<= std3`) `cc_check_nodes`, `cc_check_pairs`, `cc_run_closure`,
`cc_check_queries`, `cc_solve_words`, `cc_solve_bytes`, and proves
`ccModule_ok : ModuleOk ccEnv cc_module`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CC

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers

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

private theorem lt_of_ult32_true3 {a b : BitVec 32} (h : a.ult b = true) : a.toNat < b.toNat :=
  decide_eq_true_eq.mp h

private theorem le_of_ult32_false3 {a b : BitVec 32} (h : a.ult b = false) : b.toNat ≤ a.toNat :=
  Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

private theorem lt_6_4_add_of_le3 {n k : Nat} {ps : List (BitVec 32)}
    (hk : k < n) (h4n : 6 + 4 * n ≤ ps.length) (j : Nat) (hj : j ≤ 3) :
    6 + 4 * k + j < ps.length := by
  have h1 : 4 * k + 4 ≤ 4 * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hk
  have h2 : 6 + 4 * k + j < 6 + 4 * n :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _)
        (Nat.add_le_add_left (by simpa only [Nat.add_assoc] using h1) 6))
  exact Nat.lt_of_lt_of_le h2 h4n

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

private theorem addr_off_2k_add (base off k : BitVec 64) (j : Nat)
    (h : off.toNat + 2 * k.toNat + j < 2 ^ 60) :
    base + (off + 2 * k + BitVec.ofNat 64 j) * 4 =
      base + BitVec.ofNat 64 (4 * (off.toNat + 2 * k.toNat + j)) := by
  rw [addr_mul4_eq]
  congr 1; refine congrArg (fun x => BitVec.ofNat 64 (4 * x)) ?_
  have hlt64 : off.toNat + 2 * k.toNat + j < 2 ^ 64 :=
    Nat.lt_trans h (by decide : 2 ^ 60 < 2 ^ 64)
  have h2k_lt : 2 * k.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ off.toNat) (Nat.le_add_right _ j)) hlt64
  have h2k : (2 * k : BitVec 64).toNat = 2 * k.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h2k_lt]
  have hok_lt : off.toNat + 2 * k.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ j) hlt64
  have hok : (off + 2 * k : BitVec 64).toNat = off.toNat + 2 * k.toNat := by
    rw [BitVec.toNat_add, h2k, Nat.mod_eq_of_lt hok_lt]
  have hj_lt : j < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left j (off.toNat + 2 * k.toNat)) hlt64
  rw [BitVec.toNat_add, hok, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hlt64]

private theorem addr_off_2k_0 (base off k : BitVec 64)
    (h : off.toNat + 2 * k.toNat < 2 ^ 60) :
    base + (off + 2 * k) * 4 =
      base + BitVec.ofNat 64 (4 * (off.toNat + 2 * k.toNat)) := by
  simpa using addr_off_2k_add base off k 0 h

private theorem sep_bytes_to_arr {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ C ⋆ (B ⋆ D)) m := sep_cast h (by ac_rfl)

private theorem sep_arr_to_bytes {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := sep_cast h (by ac_rfl)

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
  unfold Func.wp cc_check_nodes_body
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn32 (by decide)
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => mem = ml ∧ i.toNat ≤ n.toNat ∧
      ∀ u < i.toNat,
        (ps.getD (6 + 4 * u) 0#32).toNat ≤ 2 ∧
        (1 ≤ (ps.getD (6 + 4 * u) 0#32).toNat →
          (ps.getD (6 + 4 * u + 2) 0#32).toNat < u) ∧
        (ps.getD (6 + 4 * u) 0#32 = 2#32 →
          (ps.getD (6 + 4 * u + 3) 0#32).toNat < u))
    (fun (i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  · rcases hi with ⟨rfl, hiLe, hValid⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hiLtB => ?_, fun hiGeB => ?_⟩
    · have hiLt : i.toNat < n.toNat := lt_of_ult_true hiLtB
      have hi32 : i.toNat < 2 ^ 32 := Nat.lt_trans hiLt hn32
      have hi0_lt : 6 + 4 * i.toNat < ps.length := lt_6_4_add_of_le3 hiLt hpslen 0 (by decide)
      have hi2_lt : 6 + 4 * i.toNat + 2 < ps.length := lt_6_4_add_of_le3 hiLt hpslen 2 (by decide)
      have hi3_lt : 6 + 4 * i.toNat + 3 < ps.length := lt_6_4_add_of_le3 hiLt hpslen 3 (by decide)
      have hpi0 : prob + (6 + 4 * i) * 4 = prob + BitVec.ofNat 64 (4 * (6 + 4 * i.toNat)) :=
        addr_6_4_mul4_0 prob i hi32
      have hpi2 : prob + (6 + 4 * i + 2) * 4 =
          prob + BitVec.ofNat 64 (4 * (6 + 4 * i.toNat + 2)) :=
        addr_6_4_mul4 prob i hi32 2 (by decide)
      have hpi3 : prob + (6 + 4 * i + 3) * 4 =
          prob + BitVec.ofNat 64 (4 * (6 + 4 * i.toNat + 3)) :=
        addr_6_4_mul4 prob i hi32 3 (by decide)
      refine load32_step hi0_lt hm hpi0 ?_
      refine ⟨fun _ => herr0, fun hTagLe2B => ?_⟩
      have hTagLe2 : (ps.getD (6 + 4 * i.toNat) 0#32).toNat ≤ 2 := by
        rw [getD0_eq_getElem _ _ hi0_lt]; exact le_of_ult32_false3 hTagLe2B
      refine wp_join_group (ts := [])
        (fun _ mj1 => mem = mj1 ∧
          (1 ≤ (ps.getD (6 + 4 * i.toNat) 0#32).toNat →
            (ps.getD (6 + 4 * i.toNat + 2) 0#32).toNat < i.toNat))
        ?_ ?_
      · rintro _ ⟨⟩ mj1 ⟨rfl, hA0Lt⟩
        dsimp only [Blocks.get_here]
        refine wp_join_group (ts := [])
          (fun _ mj2 => mem = mj2 ∧
            (ps.getD (6 + 4 * i.toNat) 0#32 = 2#32 →
              (ps.getD (6 + 4 * i.toNat + 3) 0#32).toNat < i.toNat))
          ?_ ?_
        · rintro _ ⟨⟩ mj2 ⟨rfl, hA1Lt⟩
          dsimp only [Blocks.get_here]
          wp_unfold
          have hi1 : (i + 1).toNat = i.toNat + 1 :=
            bv64_add1_toNat i (Nat.lt_trans (Nat.succ_lt_succ hiLt)
              (Nat.lt_trans (Nat.succ_lt_succ hn60) (by decide : (2 ^ 60).succ < 2 ^ 64)))
          refine ih (i + 1, ()) mem (bv64_step_sub_lt hiLt hn60)
            ⟨rfl, bv64_step_le hiLt hn60, fun u hu => ?_⟩
          rw [hi1] at hu
          by_cases hui : u = i.toNat
          · subst hui; exact ⟨hTagLe2, hA0Lt, hA1Lt⟩
          · exact hValid u (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) hui)
        · intro J3 hJ3
          wp_unfold
          refine ⟨fun _ => ?_, fun hTag2NeB => ?_⟩
          · refine load32_step hi3_lt hm hpi3 ?_
            refine ⟨fun _ => herr0, fun hA1LtB => ?_⟩
            have hA1Lt : (ps.getD (6 + 4 * i.toNat + 3) 0#32).toNat < i.toNat := by
              rw [getD0_eq_getElem _ _ hi3_lt]
              simpa only [setWidth64_toNat_32] using lt_of_ule_false hA1LtB
            exact hJ3 () mem ⟨rfl, fun _ => hA1Lt⟩
          · refine hJ3 () mem ⟨rfl, fun heq => ?_⟩
            exfalso
            rw [getD0_eq_getElem _ _ hi0_lt] at heq
            exact hTag2NeB heq
      · intro J2 hJ2
        wp_unfold
        refine ⟨fun _ => ?_, fun hLt1B => ?_⟩
        · refine load32_step hi2_lt hm hpi2 ?_
          refine ⟨fun _ => herr0, fun hA0LtB => ?_⟩
          have hA0Lt : (ps.getD (6 + 4 * i.toNat + 2) 0#32).toNat < i.toNat := by
            rw [getD0_eq_getElem _ _ hi2_lt]
            simpa only [setWidth64_toNat_32] using lt_of_ule_false hA0LtB
          exact hJ2 () mem ⟨rfl, fun _ => hA0Lt⟩
        · refine hJ2 () mem ⟨rfl, fun hge1 => ?_⟩
          exfalso
          have hlt1 : (ps[6 + 4 * i.toNat]).toNat < (1#32 : BitVec 32).toNat :=
            Nat.lt_of_not_le (decide_eq_false_iff_not.mp hLt1B)
          rw [getD0_eq_getElem _ _ hi0_lt] at hge1
          exact absurd hge1 (Nat.not_le_of_lt hlt1)
    · have hiEq : i.toNat = n.toNat := Nat.le_antisymm hiLe (le_of_ult_false hiGeB)
      refine hQ 1#64 mem (Or.inr rfl) hm (fun _ => ⟨hpslen, fun u hu => ?_⟩)
      have hvu := hValid u (hiEq ▸ hu)
      exact ⟨hvu.1, hvu.2.1, fun h2 => hvu.2.2 (BitVec.eq_of_toNat_eq (by rw [h2]; rfl))⟩

/-- `cc_check_pairs` satisfies `checkPairsSpec`. -/
private theorem cc_check_pairs_wp (Γ : Env) :
    ∀ xs m Q X, checkPairsSpec xs m Q X → Func.wp Γ cc_check_pairs_body xs m Q X := by
  rintro ⟨prob, n, off, count, ⟨⟩⟩ mem Q X ⟨ps, F, hm, hlen, hplt, hn1, hn32, hcnt, hQ⟩
  unfold Func.wp cc_check_pairs_body
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) ml => mem = ml ∧ k.toNat ≤ count.toNat ∧
      ∀ r < k.toNat,
        (ps.getD (off.toNat + 2 * r) 0#32).toNat < n.toNat ∧
        (ps.getD (off.toNat + 2 * r + 1) 0#32).toNat < n.toNat)
    (fun (k, ()) _ => count.toNat - k.toNat)
    (fun J hJ => ?_) (fun J (k, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  · rcases hi with ⟨rfl, hkLe, hBd⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hkLtB => ?_, fun hkGeB => ?_⟩
    · have hkLt : k.toNat < count.toNat := lt_of_ult_true hkLtB
      have hk0_lt : off.toNat + 2 * k.toNat < ps.length :=
        add_2k_lt_of_lt hkLt 0 (by decide) hlen
      have hk1_lt : off.toNat + 2 * k.toNat + 1 < ps.length :=
        add_2k_lt_of_lt hkLt 1 (by decide) hlen
      have hpk0 : prob + (off + 2 * k) * 4 =
          prob + BitVec.ofNat 64 (4 * (off.toNat + 2 * k.toNat)) :=
        addr_off_2k_0 prob off k (Nat.lt_trans hk0_lt hplt)
      have hpk1 : prob + (off + 2 * k + 1) * 4 =
          prob + BitVec.ofNat 64 (4 * (off.toNat + 2 * k.toNat + 1)) :=
        addr_off_2k_add prob off k 1 (Nat.lt_trans hk1_lt hplt)
      have hcnt60 : count.toNat < 2 ^ 60 := Nat.lt_trans hcnt (by decide)
      refine load32_step hk0_lt hm hpk0 ?_
      refine ⟨fun _ => herr0, fun hk0LtB => ?_⟩
      refine load32_step hk1_lt hm hpk1 ?_
      refine ⟨fun _ => herr0, fun hk1LtB => ?_⟩
      have hk1 : (k + 1).toNat = k.toNat + 1 :=
        bv64_add1_toNat k (Nat.lt_trans (Nat.succ_lt_succ hkLt)
          (Nat.lt_trans (Nat.succ_lt_succ hcnt60) (by decide : (2 ^ 60).succ < 2 ^ 64)))
      refine ih (k + 1, ()) mem (bv64_step_sub_lt hkLt hcnt60)
        ⟨rfl, bv64_step_le hkLt hcnt60, fun r hr => ?_⟩
      rw [hk1] at hr
      by_cases hrk : r = k.toNat
      · subst hrk
        rw [getD0_eq_getElem ps _ hk0_lt, getD0_eq_getElem ps _ hk1_lt]
        exact ⟨by simpa only [setWidth64_toNat_32] using lt_of_ule_false hk0LtB,
          by simpa only [setWidth64_toNat_32] using lt_of_ule_false hk1LtB⟩
      · exact hBd r (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) hrk)
    · have hkEq : k.toNat = count.toNat := Nat.le_antisymm hkLe (le_of_ult_false hkGeB)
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
  have hn32 : n.toNat < 2 ^ 32 := Nat.lt_trans hn27 (by decide)
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn27 (by decide)
  have hneqs60 : (ps.getD 2 0#32).toNat < 2 ^ 60 := Nat.lt_trans hneqs (by decide)
  have hps6 : 6 ≤ ps.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hplen)
  have hps4n : 6 + 4 * n.toNat ≤ ps.length := Nat.le_trans (Nat.le_add_right _ _) hplen
  have h2_lt : 2 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have hp2 : prob + 8 = prob + BitVec.ofNat 64 (4 * 2) := rfl
  have hm1p : (mask + 1).toNat = mask.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hm60) (by decide : (2 ^ 60).succ < 2 ^ 64))]
  have h64n_eq : (6 + 4 * n : BitVec 64).toNat = 6 + 4 * n.toNat := bv64_6_4n_toNat n hn60
  have hw_10n : 10 * n.toNat ≤ ws.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit)
  have hw_1n : n.toNat ≤ ws.length :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)) hw_10n
  have hw_4n : 4 * n.toNat ≤ ws.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 10)) hw_10n
  unfold Func.wp cc_run_closure_body
  wp_unfold
  refine load32_step h2_lt (sep_assoc_r hm) hp2 ?_
  refine ⟨fun _ m1 => ∃ ws1 : List (BitVec 32),
      ws1.length = ws.length ∧ SoundUFRel R n.toNat ws1 ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work ws1 ⋆ F) m1,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hInit
    refine ⟨ws, array (t := i32) prob ps ⋆ F, sep_swap12 hm, hn1,
      by simp only [cc_arg_val_var, hm1p]; exact Nat.succ_pos _,
      by simp only [cc_arg_val_var, hm1p]; exact hfit, hwlt,
      fun ws1 m1 hwl1 hinit1 hm1 => ?_⟩
    exact ⟨ws1, hwl1, soundUF_init hR n.toNat hn32 ws1 (hwl1 ▸ hw_1n) hinit1, sep_unswap12 hm1⟩
  · rintro _ m1 ⟨ws1, hwl1, huf1, hm1⟩
    wp_unfold
    refine ⟨fun _ m2 => ∃ ws2 : List (BitVec 32),
        ws2.length = ws.length ∧ SoundUFRel R n.toNat ws2 ∧
        (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2,
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · apply hBuild
      refine ⟨ps, ws1, F, hm1, hps4n, hplt, hwl1 ▸ hw_10n, hwl1 ▸ hwlt,
        fun ws2 m2 hwl2 hpres2 hm2 => ?_⟩
      exact ⟨ws2, hwl2.trans hwl1, soundUF_of_eq_lt huf1 hwl2 hpres2, hm2⟩
    · rintro _ m2 ⟨ws2, hwl2, huf2, hm2⟩
      wp_unfold
      refine wp_loop_inv (ts := [i64, i64])
        (fun (wlTail, i, ()) m3 => ∃ ws3 : List (BitVec 32),
          ws3.length = ws.length ∧ i.toNat ≤ n.toNat ∧ wlTail.toNat ≤ n.toNat ∧
          SoundUFRel R n.toNat ws3 ∧
          (array (t := i32) prob ps ⋆ array (t := i32) work ws3 ⋆ F) m3)
        (fun (_, i, ()) _ => n.toNat - i.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (wlTail, i, ()) m3 hi1 ih1 => ?_)
      · wp_unfold
        exact hJ1 (0#64, 0#64, ()) m2 ⟨ws2, hwl2, Nat.zero_le _, Nat.zero_le _, huf2, hm2⟩
      · rcases hi1 with ⟨ws3, hwl3, hiLe, hwlT3, huf3, hm3⟩
        dsimp only [Blocks.get_here]
        wp_unfold
        refine ⟨fun hiLtB => ?_, fun hiGeB => ?_⟩
        · have hiLt : i.toNat < n.toNat := lt_of_ult_true hiLtB
          have hi32 : i.toNat < 2 ^ 32 := Nat.lt_trans hiLt hn32
          have hi0_lt : 6 + 4 * i.toNat < ps.length := lt_6_4_add_of_le3 hiLt hps4n 0 (by decide)
          have hpi0 : prob + (6 + 4 * i) * 4 = prob + BitVec.ofNat 64 (4 * (6 + 4 * i.toNat)) :=
            addr_6_4_mul4_0 prob i hi32
          refine load32_step hi0_lt (sep_assoc_r hm3) hpi0 ?_
          refine wp_join_group (ts := [i64])
            (fun (wlT', ()) mJ => ∃ wsJ : List (BitVec 32),
              wsJ.length = ws.length ∧ wlT'.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat wsJ ∧
              (array (t := i32) prob ps ⋆ array (t := i32) work wsJ ⋆ F) mJ)
            ?_ ?_
          · rintro _ ⟨wlT', ⟨⟩⟩ mJ ⟨wsJ, hwlJ, hwlTJ, hufJ, hmJ⟩
            dsimp only [Blocks.get_here]
            wp_unfold
            exact ih1 (wlT', i + 1, ()) mJ (bv64_step_sub_lt hiLt hn60)
              ⟨wsJ, hwlJ, bv64_step_le hiLt hn60, hwlTJ, hufJ, hmJ⟩
          · intro J2 hJ2
            wp_unfold
            refine ⟨fun _ => ?_, fun _ => hJ2 (wlTail, ()) m3 ⟨ws3, hwl3, hwlT3, huf3, hm3⟩⟩
            refine ⟨fun wlT' m4 => ∃ ws4 : List (BitVec 32),
                ws4.length = ws.length ∧ wlT'.1.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat ws4 ∧
                (array (t := i32) prob ps ⋆ array (t := i32) work ws4 ⋆ F) m4,
              X, ?_, ?_, fun _ _ _ _ h => h⟩
            · apply hProbe
              refine ⟨ps, ws3, R, F, hm3, hR, hCg, hps4n, hplt, hn1, hn32,
                hwl3 ▸ hfit, hwl3 ▸ hwlt, hiLt, hwlT3, huf3,
                fun wlT' ws4 m4 hwl4 hwlT4 huf4 hm4 => ?_⟩
              exact ⟨ws4, hwl4.trans hwl3, hwlT4, huf4, hm4⟩
            · rintro ⟨wlT', ⟨⟩⟩ m4 ⟨ws4, hwl4, hwlT4, huf4, hm4⟩
              wp_unfold
              exact hJ2 (wlT', ()) m4 ⟨ws4, hwl4, hwlT4, huf4, hm4⟩
        · clear ih1 hiLe
          have hps2_nat : (BitVec.setWidth 64 ps[2]).toNat = (ps.getD 2 0#32).toNat := by
            rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 h2_lt]
          refine wp_loop_inv (ts := [i64, i64])
            (fun (wlT, k, ()) m4 => ∃ ws4 : List (BitVec 32),
              ws4.length = ws.length ∧ k.toNat ≤ (ps.getD 2 0#32).toNat ∧ wlT.toNat ≤ n.toNat ∧
              SoundUFRel R n.toNat ws4 ∧
              (array (t := i32) prob ps ⋆ array (t := i32) work ws4 ⋆ F) m4)
            (fun (_, k, ()) _ => (ps.getD 2 0#32).toNat - k.toNat)
            (fun J2 hJ2 => ?_) (fun J2 (wlT, k, ()) m4 hi2 ih2 => ?_)
          · wp_unfold
            exact hJ2 (wlTail, 0#64, ()) m3 ⟨ws3, hwl3, Nat.zero_le _, hwlT3, huf3, hm3⟩
          · rcases hi2 with ⟨ws4, hwl4, hkLe, hwlT4, huf4, hm4⟩
            dsimp only [Blocks.get_here]
            wp_unfold
            refine ⟨fun hkLtB => ?_, fun _ => ?_⟩
            · have hkLt : k.toNat < (ps.getD 2 0#32).toNat := hps2_nat ▸ lt_of_ult_true hkLtB
              have hk0_lt : 6 + 4 * n.toNat + 2 * k.toNat < ps.length :=
                add_2k_lt_of_lt hkLt 0 (by decide) hplen
              have hk1_lt : 6 + 4 * n.toNat + 2 * k.toNat + 1 < ps.length :=
                add_2k_lt_of_lt hkLt 1 (by decide) hplen
              have he0 : prob + (6 + 4 * n + 2 * k) * 4 =
                  prob + BitVec.ofNat 64 (4 * (6 + 4 * n.toNat + 2 * k.toNat)) := by
                have h1 := addr_off_2k_0 prob (6 + 4 * n) k
                  (by rw [h64n_eq]; exact Nat.lt_trans hk0_lt hplt)
                rwa [h64n_eq] at h1
              have he1 : prob + (6 + 4 * n + 2 * k + 1) * 4 =
                  prob + BitVec.ofNat 64 (4 * (6 + 4 * n.toNat + 2 * k.toNat + 1)) := by
                have h1 := addr_off_2k_add prob (6 + 4 * n) k 1
                  (by rw [h64n_eq]; exact Nat.lt_trans hk1_lt hplt)
                rwa [h64n_eq] at h1
              have hPair := hEqBd k.toNat hkLt
              have h0lt :
                  (BitVec.setWidth 64 ps[6 + 4 * n.toNat + 2 * k.toNat]).toNat < n.toNat := by
                rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hk0_lt]; exact hPair.1
              have h1lt :
                  (BitVec.setWidth 64 ps[6 + 4 * n.toNat + 2 * k.toNat + 1]).toNat < n.toNat := by
                rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hk1_lt]; exact hPair.2.1
              have hRpair : R (BitVec.setWidth 64 ps[6 + 4 * n.toNat + 2 * k.toNat]).toNat
                  (BitVec.setWidth 64 ps[6 + 4 * n.toNat + 2 * k.toNat + 1]).toNat := by
                rw [setWidth64_toNat_32, setWidth64_toNat_32,
                  ← getD0_eq_getElem ps _ hk0_lt, ← getD0_eq_getElem ps _ hk1_lt]
                exact hPair.2.2
              refine load32_step hk0_lt (sep_assoc_r hm4) he0 ?_
              refine load32_step hk1_lt (sep_assoc_r hm4) he1 ?_
              refine ⟨fun wlT' m5 => ∃ ws5 : List (BitVec 32),
                  ws5.length = ws.length ∧ wlT'.1.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat ws5 ∧
                  (array (t := i32) prob ps ⋆ array (t := i32) work ws5 ⋆ F) m5,
                X, ?_, ?_, fun _ _ _ _ h => h⟩
              · apply hMerge
                refine ⟨ws4, R, array (t := i32) prob ps ⋆ F, sep_swap12 hm4,
                  hR, hn1, hn32, hwl4 ▸ hw_4n, hwl4 ▸ hwlt, h0lt, h1lt, hwlT4, hRpair, huf4,
                  fun wlT' ws5 m5 hwl5 hwlT5 huf5 hm5 => ?_⟩
                exact ⟨ws5, hwl5.trans hwl4, hwlT5, huf5, sep_unswap12 hm5⟩
              · rintro ⟨wlT', ⟨⟩⟩ m5 ⟨ws5, hwl5, hwlT5, huf5, hm5⟩
                wp_unfold
                have hk1Nat : (k + 1).toNat = k.toNat + 1 :=
                  bv64_add1_toNat k (Nat.lt_trans (Nat.succ_lt_succ hkLt)
                    (Nat.lt_trans (Nat.succ_lt_succ hneqs60) (by decide : (2 ^ 60).succ < 2 ^ 64)))
                refine ih2 (wlT', k + 1, ()) m5 ?_
                  ⟨ws5, hwl5, ?_, hwlT5, huf5, hm5⟩
                · dsimp only; rw [hk1Nat]; exact Nat.sub_succ_lt_self _ _ hkLt
                · rw [hk1Nat]; exact hkLt
            · refine ⟨fun wlT' m5 => ∃ ws5 : List (BitVec 32),
                  ws5.length = ws.length ∧ SoundUFRel R n.toNat ws5 ∧
                  (array (t := i32) prob ps ⋆ array (t := i32) work ws5 ⋆ F) m5,
                X, ?_, ?_, fun _ _ _ _ h => h⟩
              · apply hDrain
                refine ⟨ps, ws4, R, F, hm4, hR, hCg, hps4n, hplt, hn1, hn32,
                  hwl4 ▸ hfit, hwl4 ▸ hwlt, hwlT4, huf4,
                  fun wlT' ws5 m5 hwl5 huf5 hm5 => ?_⟩
                exact ⟨ws5, hwl5.trans hwl4, huf5, hm5⟩
              · rintro _ m5 ⟨ws5, hwl5, huf5, hm5⟩
                wp_unfold
                exact hQ ws5 m5 hwl5 huf5 hm5

/-- `cc_check_queries` satisfies `checkQueriesSpec`. -/
private theorem cc_check_queries_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, checkQueriesSpec xs m Q X → Func.wp Γ cc_check_queries_body xs m Q X := by
  rintro ⟨prob, work, n, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hplen, hplt, hn1, hn32, hwlen, hwlt, hGoalBd, hDisBd, huf, hQ⟩
  have hps6 : 6 ≤ ps.length :=
    Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hplen))
  have h2_lt : 2 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h3_lt : 3 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h4_lt : 4 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h5_lt : 5 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have hp2 : prob + 8 = prob + BitVec.ofNat 64 (4 * 2) := rfl
  have hp3 : prob + 12 = prob + BitVec.ofNat 64 (4 * 3) := rfl
  have hp4 : prob + 16 = prob + BitVec.ofNat 64 (4 * 4) := rfl
  have hp5 : prob + 20 = prob + BitVec.ofNat 64 (4 * 5) := rfl
  have hps2_eq : (BitVec.setWidth 64 ps[2]).toNat = (ps.getD 2 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 h2_lt]
  have hps3_eq : (BitVec.setWidth 64 ps[3]).toNat = (ps.getD 3 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 3 h3_lt]
  have hdisOff_lt : 6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hplen) hplt
  have hdisOff_eq : (6 + 4 * n + 2 * BitVec.setWidth 64 ps[2] : BitVec 64).toNat =
      6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat := by
    have h1 := bv64_6_4n_2m_toNat n (BitVec.setWidth 64 ps[2]) (hps2_eq.symm ▸ hdisOff_lt)
    rwa [hps2_eq] at h1
  unfold Func.wp cc_check_queries_body
  wp_unfold
  refine load32_step h2_lt (sep_assoc_r hm) hp2 ?_
  refine load32_step h3_lt (sep_assoc_r hm) hp3 ?_
  refine load32_step h4_lt (sep_assoc_r hm) hp4 ?_
  refine load32_step h5_lt (sep_assoc_r hm) hp5 ?_
  refine ⟨fun hnd0B => ?_, fun hndNe0B => ?_⟩
  · have hnd0 : (ps.getD 3 0#32).toNat = 0 := by
      rw [getD0_eq_getElem ps 3 h3_lt]; exact bv32_eq_of_setWidth64_zero hnd0B
    have ⟨hlLt, hrLt⟩ := hGoalBd hnd0
    have hl64 : (BitVec.setWidth 64 ps[4]).toNat < n.toNat := by
      simpa only [← getD0_eq_getElem ps 4 h4_lt, setWidth64_toNat_32] using hlLt
    have hr64 : (BitVec.setWidth 64 ps[5]).toNat < n.toNat := by
      simpa only [← getD0_eq_getElem ps 5 h5_lt, setWidth64_toNat_32] using hrLt
    refine ⟨fun rl m1 => ∃ ws1 : List (BitVec 32),
        ws1.length = ws.length ∧ R (ps.getD 4 0#32).toNat rl.1.toNat ∧
        SoundUFRel R n.toNat ws1 ∧ (array (t := i32) prob ps ⋆ array (t := i32) work ws1 ⋆ F) m1,
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · apply hFind
      refine ⟨ws, R, array (t := i32) prob ps ⋆ F, sep_swap12 hm, hR, hwlen, hwlt,
        hl64, huf, fun rl ws1 m1 hwl1 _ _ hRl huf1 hm1 => ?_⟩
      have hRl' : R (ps.getD 4 0#32).toNat rl.toNat := by
        simpa only [cc_arg_val_var, ← getD0_eq_getElem ps 4 h4_lt, setWidth64_toNat_32] using hRl
      exact ⟨ws1, hwl1, hRl', huf1, sep_unswap12 hm1⟩
    · rintro ⟨rl, ⟨⟩⟩ m1 ⟨ws1, hwl1, hRl, huf1, hm1⟩
      wp_unfold
      refine ⟨fun rr m2 => ∃ ws2 : List (BitVec 32),
          ws2.length = ws.length ∧ R (ps.getD 5 0#32).toNat rr.1.toNat ∧
          SoundUFRel R n.toNat ws2 ∧ (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · apply hFind
        refine ⟨ws1, R, array (t := i32) prob ps ⋆ F, sep_swap12 hm1, hR, hwl1 ▸ hwlen,
          hwl1 ▸ hwlt, hr64, huf1, fun rr ws2 m2 hwl2 _ _ hRr huf2 hm2 => ?_⟩
        have hRr' : R (ps.getD 5 0#32).toNat rr.toNat := by
          simpa only [cc_arg_val_var, ← getD0_eq_getElem ps 5 h5_lt, setWidth64_toNat_32] using hRr
        exact ⟨ws2, hwl2.trans hwl1, hRr', huf2, sep_unswap12 hm2⟩
      · rintro ⟨rr, ⟨⟩⟩ m2 ⟨ws2, hwl2, hRr, huf2, hm2⟩
        wp_unfold
        refine wp_join_group (ts := [i64])
          (fun (r, ()) m' => m2 = m' ∧ (r = 0#64 ∨ r = 1#64) ∧ (r = 1#64 → rl = rr))
          ?_ ?_
        · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr01, hEqOf1⟩
          dsimp only [Blocks.get_here]
          wp_unfold
          refine hQ r ws2 m2 hwl2 hr01 huf2 hm2 (fun hr1 => ?_)
          have hReq : R (ps.getD 4 0#32).toNat (ps.getD 5 0#32).toNat :=
            hR.2.2 _ _ _ hRl (hR.2.1 _ _ (hEqOf1 hr1 ▸ hRr))
          exact Or.inl ⟨hnd0, hReq⟩
        · intro Jg hJg
          wp_unfold
          refine ⟨fun hEq => hJg (1#64, ()) m2 ⟨rfl, Or.inr rfl, fun _ => hEq⟩,
            fun _ => hJg (0#64, ()) m2 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩⟩
  · have hndPos : 0 < (ps.getD 3 0#32).toNat := by
      rw [getD0_eq_getElem ps 3 h3_lt]; exact bv32_pos_of_setWidth64_ne_zero hndNe0B
    have hnd60 : (ps.getD 3 0#32).toNat < 2 ^ 60 := by
      rw [getD0_eq_getElem ps 3 h3_lt]; exact Nat.lt_trans (ps[3].isLt) (by decide)
    refine wp_loop_inv (ts := [i64])
      (fun (j, ()) ml => ∃ ws' : List (BitVec 32),
        ws'.length = ws.length ∧ j.toNat ≤ (ps.getD 3 0#32).toNat ∧ SoundUFRel R n.toNat ws' ∧
        (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
      (fun (j, ()) _ => (ps.getD 3 0#32).toNat - j.toNat)
      (fun J hJ => ?_) (fun J (j, ()) ml hi ih => ?_)
    · wp_unfold
      exact hJ (0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, huf, hm⟩
    · rcases hi with ⟨ws', hwl', hjLe, huf', hm'⟩
      dsimp only [Blocks.get_here]
      wp_unfold
      refine ⟨fun hjLtB => ?_, fun _ =>
          hQ 0#64 ws' ml hwl' (Or.inl rfl) huf' hm' (fun h => absurd h (by decide))⟩
      have hjLt : j.toNat < (ps.getD 3 0#32).toNat := hps3_eq ▸ lt_of_ult_true hjLtB
      have hj0_lt : 6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat < ps.length :=
        add_2k_lt_of_lt hjLt 0 (by decide) hplen
      have hj1_lt : 6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1 < ps.length :=
        add_2k_lt_of_lt hjLt 1 (by decide) hplen
      have hd0 : prob + (6 + 4 * n + 2 * BitVec.setWidth 64 ps[2] + 2 * j) * 4 =
          prob + BitVec.ofNat 64
            (4 * (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat)) := by
        have h1 := addr_off_2k_0 prob (6 + 4 * n + 2 * BitVec.setWidth 64 ps[2]) j
          (by rw [hdisOff_eq]; exact Nat.lt_trans hj0_lt hplt)
        rwa [hdisOff_eq] at h1
      have hd1 : prob + (6 + 4 * n + 2 * BitVec.setWidth 64 ps[2] + 2 * j + 1) * 4 =
          prob + BitVec.ofNat 64
            (4 * (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1)) := by
        have h1 := addr_off_2k_add prob (6 + 4 * n + 2 * BitVec.setWidth 64 ps[2]) j 1
          (by rw [hdisOff_eq]; exact Nat.lt_trans hj1_lt hplt)
        rwa [hdisOff_eq] at h1
      have hPair := hDisBd j.toNat hjLt
      have hlLt : (BitVec.setWidth 64
          ps[6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat]).toNat < n.toNat := by
        rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hj0_lt]; exact hPair.1
      have hrLt : (BitVec.setWidth 64
          ps[6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1]).toNat < n.toNat := by
        rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hj1_lt]; exact hPair.2
      refine load32_step hj0_lt (sep_assoc_r hm') hd0 ?_
      refine ⟨fun rl m1 => ∃ ws1 : List (BitVec 32),
          ws1.length = ws.length ∧
          R (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat) 0#32).toNat
            rl.1.toNat ∧
          SoundUFRel R n.toNat ws1 ∧ (array (t := i32) prob ps ⋆ array (t := i32) work ws1 ⋆ F) m1,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · apply hFind
        refine ⟨ws', R, array (t := i32) prob ps ⋆ F, sep_swap12 hm', hR,
          hwl' ▸ hwlen, hwl' ▸ hwlt, hlLt, huf', fun rl ws1 m1 hwl1 _ _ hRl huf1 hm1 => ?_⟩
        have hRl' : R (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat)
            0#32).toNat rl.toNat := by
          simpa only [cc_arg_val_var, ← getD0_eq_getElem ps _ hj0_lt, setWidth64_toNat_32]
            using hRl
        exact ⟨ws1, hwl1.trans hwl', hRl', huf1, sep_unswap12 hm1⟩
      · rintro ⟨rl, ⟨⟩⟩ m1 ⟨ws1, hwl1, hRl, huf1, hm1⟩
        wp_unfold
        refine load32_step hj1_lt (sep_assoc_r hm1) hd1 ?_
        refine ⟨fun rr m2 => ∃ ws2 : List (BitVec 32),
            ws2.length = ws.length ∧
            R (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1)
              0#32).toNat rr.1.toNat ∧
            SoundUFRel R n.toNat ws2 ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2,
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · apply hFind
          refine ⟨ws1, R, array (t := i32) prob ps ⋆ F, sep_swap12 hm1, hR,
            hwl1 ▸ hwlen, hwl1 ▸ hwlt, hrLt, huf1, fun rr ws2 m2 hwl2 _ _ hRr huf2 hm2 => ?_⟩
          have hRr' : R (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1)
              0#32).toNat rr.toNat := by
            simpa only [cc_arg_val_var, ← getD0_eq_getElem ps _ hj1_lt, setWidth64_toNat_32]
              using hRr
          exact ⟨ws2, hwl2.trans hwl1, hRr', huf2, sep_unswap12 hm2⟩
        · rintro ⟨rr, ⟨⟩⟩ m2 ⟨ws2, hwl2, hRr, huf2, hm2⟩
          wp_unfold
          refine ⟨fun hEq => ?_, fun _ => ?_⟩
          · have hReq := hR.2.2 _ _ _ hRl (hR.2.1 _ _ (hEq ▸ hRr))
            exact hQ 1#64 ws2 m2 hwl2 (Or.inr rfl) huf2 hm2
              (fun _ => Or.inr ⟨hndPos, j.toNat, hjLt, hReq⟩)
          · have hj1 : (j + 1).toNat = j.toNat + 1 :=
              bv64_add1_toNat j (Nat.lt_trans (Nat.succ_lt_succ hjLt)
                (Nat.lt_trans (Nat.succ_lt_succ hnd60) (by decide : (2 ^ 60).succ < 2 ^ 64)))
            refine ih (j + 1, ()) m2 ?_ ⟨ws2, hwl2, ?_, huf2, hm2⟩
            · dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
            · rw [hj1]; exact hjLt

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
  unfold Func.wp cc_solve_words_body
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 ws mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  wp_unfold
  refine ⟨fun _ => herr0, fun hpwGe6 => ?_⟩
  have hps6 : 6 ≤ ps.length := hplen ▸ le_of_ult_false hpwGe6
  have h0_lt : 0 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h1_lt : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h2_lt : 2 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h3_lt : 3 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h4_lt : 4 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h5_lt : 5 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  refine load32_step h0_lt (sep_assoc_r hm) (by rfl) ?_
  refine ⟨fun _ => herr0, fun hMagic => ?_⟩
  have hMagic' : ps.getD 0 0#32 = BitVec.ofNat 32 ccMagic := by
    rw [getD0_eq_getElem ps 0 h0_lt]; exact hMagic
  refine load32_step h1_lt (sep_assoc_r hm) (by rfl) ?_
  refine load32_step h2_lt (sep_assoc_r hm) (by rfl) ?_
  refine load32_step h3_lt (sep_assoc_r hm) (by rfl) ?_
  refine load32_step h4_lt (sep_assoc_r hm) (by rfl) ?_
  refine load32_step h5_lt (sep_assoc_r hm) (by rfl) ?_
  refine ⟨fun _ => herr0, fun hnNe0 => ⟨fun _ => herr0, fun hnLeB => ?_⟩⟩
  have hn1 : 1 ≤ (ps.getD 1 0#32).toNat := by
    rw [getD0_eq_getElem ps 1 h1_lt]; exact bv32_pos_of_setWidth64_ne_zero hnNe0
  have hnLt27 : (ps.getD 1 0#32).toNat < 2 ^ 27 := by
    rw [getD0_eq_getElem ps 1 h1_lt]
    have hle := le_of_ult_false hnLeB
    rw [setWidth64_toNat_32] at hle
    exact Nat.lt_succ_of_le hle
  have hn60 : (ps.getD 1 0#32).toNat < 2 ^ 60 := Nat.lt_trans hnLt27 (by decide)
  have hps1_sw : (BitVec.setWidth 64 ps[1]).toNat = (ps.getD 1 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 1 h1_lt]
  have hps2_sw : (BitVec.setWidth 64 ps[2]).toNat = (ps.getD 2 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 h2_lt]
  have hps3_sw : (BitVec.setWidth 64 ps[3]).toNat = (ps.getD 3 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 3 h3_lt]
  have h2n_eq : (2#64 * BitVec.setWidth 64 ps[1]).toNat = 2 * (ps.getD 1 0#32).toNat := by
    rw [BitVec.toNat_mul, hps1_sw, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnLt27 (by decide : 0 < 2))
        (by decide : 2 * 2 ^ 27 < 2 ^ 64))]
  refine ⟨fun _ => herr0, fun hNeqsLeB => ⟨fun _ => herr0, fun hNdiseqsLeB => ?_⟩⟩
  have hNeqsLt : (ps.getD 2 0#32).toNat < 2 ^ 29 := by
    rw [getD0_eq_getElem ps 2 h2_lt]
    have hle := le_of_ult_false hNeqsLeB
    rw [setWidth64_toNat_32] at hle
    exact Nat.lt_succ_of_le hle
  have hNdiseqsLt : (ps.getD 3 0#32).toNat < 2 ^ 29 := by
    rw [getD0_eq_getElem ps 3 h3_lt]
    have hle := le_of_ult_false hNdiseqsLeB
    rw [setWidth64_toNat_32] at hle
    exact Nat.lt_succ_of_le hle
  refine ⟨fun _ => herr0, fun hExpEq => ?_⟩
  have hsum_lt60 : 6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat +
      2 * (ps.getD 3 0#32).toNat < 2 ^ 60 := by
    have h1 : 6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat +
        2 * (ps.getD 3 0#32).toNat < 6 + 4 * 2 ^ 27 + 2 * 2 ^ 29 + 2 * 2 ^ 29 := by
      omega
    exact Nat.lt_trans h1 (by decide)
  have hEqOff_lt : 6 + 4 * (ps.getD 1 0#32).toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hsum_lt60
  have hEqOff : ((6 : BitVec 64) + (4 : BitVec 64) * BitVec.setWidth 64 ps[1]).toNat =
      6 + 4 * (ps.getD 1 0#32).toNat := by
    have h1 := bv64_6_4n_toNat (BitVec.setWidth 64 ps[1]) (hps1_sw.symm ▸ hn60)
    rwa [hps1_sw] at h1
  have hDisOff_lt : 6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum_lt60
  have hDisOff : ((6 : BitVec 64) + (4 : BitVec 64) * BitVec.setWidth 64 ps[1] +
      (2 : BitVec 64) * BitVec.setWidth 64 ps[2]).toNat =
      6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat := by
    have h1 := bv64_6_4n_2m_toNat (BitVec.setWidth 64 ps[1]) (BitVec.setWidth 64 ps[2])
      (by rw [hps1_sw, hps2_sw]; exact hDisOff_lt)
    rwa [hps1_sw, hps2_sw] at h1
  have hpsEqLen : ps.length =
      6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat +
      2 * (ps.getD 3 0#32).toNat := by
    rw [← hplen, hExpEq, BitVec.toNat_add, hDisOff, BitVec.toNat_mul, hps3_sw,
      show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_of_lt hsum_lt60)) (by decide : 2 ^ 60 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans hsum_lt60 (by decide : 2 ^ 60 < 2 ^ 64))]
  refine wp_loop_inv (ts := [i64])
    (fun (cap, ()) ml => 2 ≤ cap.toNat ∧ cap.toNat < 4 * (ps.getD 1 0#32).toNat ∧ mem = ml)
    (fun (cap, ()) _ => 2 * (ps.getD 1 0#32).toNat - cap.toNat)
    (fun J hJ => ?_) (fun J (cap, ()) ml hi ih => ?_)
  · wp_unfold
    refine hJ (2#64, ()) mem ⟨by decide, ?_, rfl⟩
    exact Nat.lt_of_lt_of_le (by decide : (2#64 : BitVec 64).toNat < 4 * 1)
      (Nat.mul_le_mul_left 4 hn1)
  · rcases hi with ⟨hcap2, hcap4n, rfl⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hcapLtB => ?_, fun hcapGeB => ?_⟩
    · have hlt2n : cap.toNat < 2 * (ps.getD 1 0#32).toNat := h2n_eq ▸ lt_of_ult_true hcapLtB
      have hcap60 : cap.toNat < 2 ^ 60 :=
        Nat.lt_trans hlt2n (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnLt27 (by decide : 0 < 2))
          (by decide))
      have h2c : (cap + cap).toNat = 2 * cap.toNat := by
        rw [BitVec.toNat_add, ← Nat.two_mul,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hcap60 (by decide : 0 < 2))
            (by decide))]
      have hcapDec : 2 * (ps.getD 1 0#32).toNat - (cap + cap).toNat <
          2 * (ps.getD 1 0#32).toNat - cap.toNat := by
        rw [h2c]; omega
      refine ih (cap + cap, ()) mem hcapDec ⟨by rw [h2c]; omega, by rw [h2c]; omega, rfl⟩
    · have hcapGe2 : 2 * (ps.getD 1 0#32).toNat ≤ cap.toNat := h2n_eq ▸ le_of_ult_false hcapGeB
      refine ⟨fun _ => herr0, fun hwwGeB => ?_⟩
      have hcap1 : (cap - 1#64).toNat = cap.toNat - 1 := by
        rw [BitVec.toNat_sub]
        have h164 : (1#64 : BitVec 64).toNat = 1 := rfl
        have h1le : 1 ≤ cap.toNat := Nat.le_trans (by decide) hcap2
        rw [h164]
        have h1 : 2 ^ 64 - 1 + cap.toNat = 2 ^ 64 + (cap.toNat - 1) := by omega
        rw [h1, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hcap2)
          Nat.zero_lt_one) (Nat.lt_trans hcap4n (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnLt27
            (by decide : 0 < 4)) (by decide))))
      have hcap60 : cap.toNat < 2 ^ 60 :=
        Nat.lt_trans hcap4n (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnLt27 (by decide : 0 < 4))
          (by decide))
      have h10n_cap_lt : 10 * (ps.getD 1 0#32).toNat + cap.toNat < 2 ^ 60 := by omega
      have hfit : 10 * (ps.getD 1 0#32).toNat + (cap - 1#64).toNat + 1 ≤ ws.length := by
        have hww : ((10 : BitVec 64) * BitVec.setWidth 64 ps[1] + cap).toNat ≤ wwords.toNat :=
          le_of_ult_false hwwGeB
        have h10c : ((10 : BitVec 64) * BitVec.setWidth 64 ps[1] + cap).toNat =
            10 * (ps.getD 1 0#32).toNat + cap.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, hps1_sw,
            show (10 : BitVec 64).toNat = 10 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_of_lt h10n_cap_lt)) (by decide : 2 ^ 60 < 2 ^ 64)),
            Nat.mod_eq_of_lt (Nat.lt_trans h10n_cap_lt (by decide : 2 ^ 60 < 2 ^ 64))]
        rw [h10c] at hww
        omega
      have hmaskLt : (cap - 1#64).toNat < 2 ^ 60 := by omega
      refine wp_join_group (ts := [])
        (fun _ mg => mg = mem ∧
          ((ps.getD 3 0#32).toNat = 0 →
            (ps.getD 4 0#32).toNat < (ps.getD 1 0#32).toNat ∧
            (ps.getD 5 0#32).toNat < (ps.getD 1 0#32).toNat))
        ?_ ?_
      · rintro _ ⟨⟩ mg ⟨rfl, hGoalBd⟩
        dsimp only [Blocks.get_here]
        refine ⟨fun rN mN => rN.1 = rN.1 ∧ (rN.1 = 0#64 ∨ rN.1 = 1#64) ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ F) mN ∧
            (rN.1 = 1#64 → ValidNodes ps (ps.getD 1 0#32).toNat),
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · apply hNodes
          refine ⟨ps, array (t := i32) work ws ⋆ F, sep_assoc_r hm,
            by rw [cc_arg_val_var, hps1_sw, hpsEqLen]
               exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
            hplt, by rw [cc_arg_val_var, hps1_sw]; exact hn1,
            by rw [cc_arg_val_var, hps1_sw]; exact Nat.lt_trans hnLt27 (by decide),
            fun rN mN hrN hmN hNodesOk => ?_⟩
          refine ⟨rfl, hrN, sep_assoc_l hmN, fun h1 => ?_⟩
          have hv := hNodesOk h1
          rwa [cc_arg_val_var, hps1_sw] at hv
        · rintro ⟨rN, ⟨⟩⟩ mN ⟨_, hrN, hmN, hNodesOk⟩
          wp_unfold
          refine ⟨fun _ => hQ 0#64 ws mN rfl (Or.inl rfl) hmN (fun h => absurd h (by decide)),
            fun hrNNe0 => ?_⟩
          have hrN1 : rN = 1#64 := by
            rcases hrN with rfl | rfl
            · exact absurd rfl hrNNe0
            · rfl
          have hValN := hNodesOk hrN1
          refine ⟨fun rE mE => (rE.1 = 0#64 ∨ rE.1 = 1#64) ∧
              (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ F) mE ∧
              (rE.1 = 1#64 → ∀ k < (ps.getD 2 0#32).toNat,
                (ps.getD (6 + 4 * (ps.getD 1 0#32).toNat + 2 * k) 0#32).toNat <
                  (ps.getD 1 0#32).toNat ∧
                (ps.getD (6 + 4 * (ps.getD 1 0#32).toNat + 2 * k + 1) 0#32).toNat <
                  (ps.getD 1 0#32).toNat),
            X, ?_, ?_, fun _ _ _ _ h => h⟩
          · apply hPairs
            refine ⟨ps, array (t := i32) work ws ⋆ F, sep_assoc_r hmN,
              by simp only [cc_arg_val_var, hEqOff, hps2_sw, hpsEqLen]; omega,
              hplt, by rw [cc_arg_val_var, hps1_sw]; exact hn1,
              by rw [cc_arg_val_var, hps1_sw]; exact Nat.lt_trans hnLt27 (by decide),
              by rw [cc_arg_val_var, hps2_sw]; exact hNeqsLt,
              fun rE mE hrE hmE hEqsOk => ?_⟩
            refine ⟨hrE, sep_assoc_l hmE, fun h1 => ?_⟩
            have hv := hEqsOk h1
            simpa only [cc_arg_val_var, hEqOff, hps2_sw, hps1_sw] using hv
          · rintro ⟨rE, ⟨⟩⟩ mE ⟨hrE, hmE, hEqsOk⟩
            wp_unfold
            refine ⟨fun _ => hQ 0#64 ws mE rfl (Or.inl rfl) hmE (fun h => absurd h (by decide)),
              fun hrENe0 => ?_⟩
            have hrE1 : rE = 1#64 := by
              rcases hrE with rfl | rfl
              · exact absurd rfl hrENe0
              · rfl
            have hEqBd := hEqsOk hrE1
            refine ⟨fun rD mD => (rD.1 = 0#64 ∨ rD.1 = 1#64) ∧
                (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ F) mD ∧
                (rD.1 = 1#64 → ∀ k < (ps.getD 3 0#32).toNat,
                  (ps.getD (6 + 4 * (ps.getD 1 0#32).toNat +
                    2 * (ps.getD 2 0#32).toNat + 2 * k) 0#32).toNat <
                    (ps.getD 1 0#32).toNat ∧
                  (ps.getD (6 + 4 * (ps.getD 1 0#32).toNat +
                    2 * (ps.getD 2 0#32).toNat + 2 * k + 1) 0#32).toNat <
                    (ps.getD 1 0#32).toNat),
              X, ?_, ?_, fun _ _ _ _ h => h⟩
            · apply hPairs
              refine ⟨ps, array (t := i32) work ws ⋆ F, sep_assoc_r hmE,
                by simp only [cc_arg_val_var, hDisOff, hps3_sw, hpsEqLen]; omega,
                hplt, by rw [cc_arg_val_var, hps1_sw]; exact hn1,
                by rw [cc_arg_val_var, hps1_sw]; exact Nat.lt_trans hnLt27 (by decide),
                by rw [cc_arg_val_var, hps3_sw]; exact hNdiseqsLt,
                fun rD mD hrD hmD hDisOk => ?_⟩
              refine ⟨hrD, sep_assoc_l hmD, fun h1 => ?_⟩
              have hv := hDisOk h1
              simpa only [cc_arg_val_var, hDisOff, hps3_sw, hps1_sw] using hv
            · rintro ⟨rD, ⟨⟩⟩ mD ⟨hrD, hmD, hDisOk⟩
              wp_unfold
              refine ⟨fun _ => hQ 0#64 ws mD rfl (Or.inl rfl) hmD (fun h => absurd h (by decide)),
                fun hrDNe0 => ?_⟩
              have hrD1 : rD = 1#64 := by
                rcases hrD with rfl | rfl
                · exact absurd rfl hrDNe0
                · rfl
              have hDisBd := hDisOk hrD1
              let R := CcEq ps (ps.getD 1 0#32).toNat
                (ps.getD 2 0#32).toNat (6 + 4 * (ps.getD 1 0#32).toNat)
              refine ⟨fun _ mC => ∃ ws' : List (BitVec 32),
                  ws'.length = ws.length ∧ SoundUFRel R (ps.getD 1 0#32).toNat ws' ∧
                  (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mC,
                X, ?_, ?_, fun _ _ _ _ h => h⟩
              · apply hClosure
                dsimp only [runClosureSpec, vals, Tup.map, Arg.val]
                try simp only [hps1_sw]
                refine ⟨ps, ws, R, F, hmD,
                  ccEq_equiv ps _ _ _, ccEq_congr ps _ _ _,
                  by rw [hpsEqLen]; omega, hplt, hn1, hnLt27, hNeqsLt, hfit, hwlt, hmaskLt,
                  fun k hk => ⟨(hEqBd k hk).1, (hEqBd k hk).2, CcEq.hyp k hk⟩,
                  fun ws' mC hwl' huf' hmC => ⟨ws', hwl', huf', hmC⟩⟩
              · rintro _ mC ⟨ws', hwl', huf', hmC⟩
                wp_unfold
                refine ⟨Q, X, ?_, fun ⟨rQ, ⟨⟩⟩ mF h => by wp_unfold; exact h,
                  fun _ _ _ _ h => h⟩
                apply hQueries
                dsimp only [checkQueriesSpec, vals, Tup.map, Arg.val]
                try simp only [hps1_sw]
                have h10n_ws' : (ps.getD 1 0#32).toNat ≤ ws'.length := by
                  rw [hwl']
                  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10))
                    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit))
                refine ⟨ps, ws', R, F, hmC, ccEq_equiv ps _ _ _,
                  by rw [hpsEqLen]; exact Nat.le_refl _,
                  hplt, hn1, Nat.lt_trans hnLt27 (by decide), h10n_ws', hwl' ▸ hwlt,
                  hGoalBd, hDisBd, huf', fun rQ ws'' mF hwl'' hrQ _ hmF hRes => ?_⟩
                refine hQ rQ ws'' mF (hwl''.trans hwl') hrQ hmF (fun hr1 => ?_)
                refine ⟨hps6, hMagic', (ps.getD 1 0#32).toNat, (ps.getD 2 0#32).toNat,
                  (ps.getD 3 0#32).toNat, rfl, rfl, rfl, hn1,
                  Nat.lt_trans hnLt27 (by decide), hpsEqLen, hValN, hEqBd, hDisBd, ?_⟩
                rcases hRes hr1 with ⟨hd0, hcc⟩ | ⟨hpos, j, hj, hcc⟩
                · exact Or.inl ⟨hd0, (hGoalBd hd0).1, (hGoalBd hd0).2, hcc⟩
                · exact Or.inr ⟨hpos, j, hj, hcc⟩
      · intro Jg hJg
        wp_unfold
        refine ⟨fun hnd0 => ?_, fun hndNe0 => ?_⟩
        · refine ⟨fun _ => herr0, fun hlLt => ⟨fun _ => herr0, fun hrLt => ?_⟩⟩
          refine hJg () mem ⟨rfl, fun _ => ?_⟩
          rw [getD0_eq_getElem ps 4 h4_lt, getD0_eq_getElem ps 5 h5_lt]
          exact ⟨by simpa only [setWidth64_toNat_32, hps1_sw] using lt_of_ule_false hlLt,
            by simpa only [setWidth64_toNat_32, hps1_sw] using lt_of_ule_false hrLt⟩
        · refine hJg () mem ⟨rfl, fun h0 => ?_⟩
          exfalso
          rw [getD0_eq_getElem ps 3 h3_lt] at h0
          exact hndNe0 (BitVec.eq_of_toNat_eq (by rw [setWidth64_toNat_32, h0]; rfl))

/-- `cc_solve_bytes` satisfies `solveBytesSpec`. -/
public theorem cc_solve_bytes_wp (Γ : Env)
    (hWords : ∀ args m Q X, solveWordsSpec args m Q X →
      Γ "cc_solve_words" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, solveBytesSpec xs m Q X → Func.wp Γ cc_solve_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, F, hm, hpl, hcl, hwl, hpblt, hcblt, hwblt, hQ⟩
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  unfold Func.wp cc_solve_bytes_body
  wp_unfold
  refine ⟨fun _ => herr0, fun hpMod => ⟨fun _ => herr0, fun _ =>
      ⟨fun _ => herr0, fun hwMod => ⟨fun _ => herr0, fun _ =>
        ⟨fun _ => herr0, fun _ => ?_⟩⟩⟩⟩⟩
  have hpDiv : pb.length = 4 * (plen >>> 2#64).toNat := bv64_shr2_eq hpMod hpl.symm
  have hwDiv : wb.length = 4 * (wlen >>> 2#64).toNat := bv64_shr2_eq hwMod hwl.symm
  obtain ⟨ps, hpsLen, hpsBytes⟩ := exists_words32 _ pb hpDiv
  obtain ⟨ws, hwsLen, hwsBytes⟩ := exists_words32 _ wb hwDiv
  have h4p : 4 * ps.length ≤ 2 ^ 64 :=
    mul4_le_of_eq_mul4 (by rw [← length_bytesOf32, hpsBytes]) hpblt
  have h4w : 4 * ws.length ≤ 2 ^ 64 :=
    mul4_le_of_eq_mul4 (by rw [← length_bytesOf32, hwsBytes]) hwblt
  have hmArr : (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ (bytes cert cb ⋆ F)) mem := by
    rw [← hpsBytes, ← array32_eq_bytes prob ps h4p,
      ← hwsBytes, ← array32_eq_bytes work ws h4w] at hm
    exact sep_bytes_to_arr hm
  refine ⟨Q, X, ?_, fun ⟨r, ⟨⟩⟩ m' h => by wp_unfold; exact h, fun _ _ _ _ h => h⟩
  apply hWords
  refine ⟨ps, ws, bytes cert cb ⋆ F, hmArr, hpsLen.symm, hwsLen.symm,
    by rw [← hpsBytes, length_bytesOf32] at hpblt; omega,
    by rw [← hwsBytes, length_bytesOf32] at hwblt; omega,
    fun r ws' mem' hwl' hr01 hm' hok => ?_⟩
  let wb' := bytesOf (t := i32) ws'
  have hwb'Len : wb'.length = wb.length := by
    rw [length_bytesOf32, hwl', ← hwsBytes, length_bytesOf32]
  have hmBytes' : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ F) mem' := by
    have h4w : 4 * ws'.length ≤ 2 ^ 64 := by
      have h4len : 4 * ws.length = wb.length := by rw [← hwsBytes, length_bytesOf32]
      exact Nat.le_of_lt (Nat.lt_trans (by omega : 4 * ws'.length < 2 ^ 60)
        (by decide : 2 ^ 60 < 2 ^ 64))
    have h4p : 4 * ps.length ≤ 2 ^ 64 := by
      have h4len : 4 * ps.length = pb.length := by rw [← hpsBytes, length_bytesOf32]
      exact Nat.le_of_lt (Nat.lt_trans (by omega : 4 * ps.length < 2 ^ 60)
        (by decide : 2 ^ 60 < 2 ^ 64))
    simp only [cc_arg_val_var] at hm'
    rw [array32_eq_bytes work ws' h4w, array32_eq_bytes prob ps h4p] at hm'
    rw [← hpsBytes]
    exact sep_arr_to_bytes hm'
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
