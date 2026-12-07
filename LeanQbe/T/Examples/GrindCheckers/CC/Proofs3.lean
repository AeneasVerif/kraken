/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Proofs2
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CC.Proofs3`: Driver WP Proofs, `ccEnv`, & `ccModule_ok`

Verifies (`set_option framecalc.check true`, `<= std3`) `cc_check_nodes`, `cc_check_pairs`,
`cc_run_closure`, `cc_check_queries`, `cc_solve_words`, `cc_solve_bytes`, and proves
`ccModule_ok : ModuleOk ccEnv cc_module`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Local Arithmetic & Separation Helpers -/

private theorem sep_swap12 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (Q ⋆ (P ⋆ R)) m) : (P ⋆ Q ⋆ R) m := by
  framecalc using h

private theorem sep_swap12_rev {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q ⋆ R) m) : (Q ⋆ (P ⋆ R)) m := by
  framecalc using h

private theorem mod64_6_4_mul4_div4 (k j : Nat) (hk : k < 2 ^ 32) (hj : j ≤ 3) :
    (6 + 4 % 2 ^ 64 * k + j) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 6 + 4 * k + j := by
  omega

private theorem mod64_6_4_mul4_div4_0 (k : Nat) (hk : k < 2 ^ 32) :
    (6 + 4 % 2 ^ 64 * k) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 6 + 4 * k := by
  omega

private theorem idx_6_4_mul4 (k : BitVec 64) (hk : k.toNat < 2 ^ 32) (j : Nat) (hj : j ≤ 3) :
    ((6#64 + 4#64 * k + BitVec.ofNat 64 j) * 4#64).toNat / 4 = 6 + 4 * k.toNat + j := by
  have h1 : (4#64 * k).toNat = 4 * k.toNat := by bv_omega
  have h2 : (6#64 + 4#64 * k + BitVec.ofNat 64 j).toNat = 6 + 4 * k.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h1]
    have hj64 : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    rw [hj64]
    have h6 : (6#64 : BitVec 64).toNat = 6 := rfl
    rw [h6]
    omega
  rw [BitVec.toNat_mul, h2, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem idx_6_4_mul4_0 (k : BitVec 64) (hk : k.toNat < 2 ^ 32) :
    ((6#64 + 4#64 * k) * 4#64).toNat / 4 = 6 + 4 * k.toNat := by
  simpa using idx_6_4_mul4 k hk 0 (Nat.zero_le 3)

private theorem length_bytesOf32 (l : List (BitVec 32)) :
    (bytesOf (t := i32) l).length = 4 * l.length := by
  simpa [Ty.bytes, Ty.size, i32, Nat.mul_comm] using bytesOf_length (t := i32) l

private theorem addr_prob_eq (prob off : BitVec 64) :
    prob + off * 4#64 = prob + BitVec.ofNat 64 (4 * off.toNat) := by
  bv_omega

/-! ## 2. Validation & Closure Helpers -/

/-- `cc_check_nodes` satisfies `checkNodesSpec`. -/
public theorem cc_check_nodes_wp (Γ : Env) :
    ∀ xs m Q X, checkNodesSpec xs m Q X → Func.wp Γ cc_check_nodes_body xs m Q X := by
  rintro ⟨prob, n, ⟨⟩⟩ mem Q X ⟨ps, F, hm, hpslen, hpslt, hn1, hn32, hQ⟩
  unfold Func.wp cc_check_nodes_body
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ml = mem ∧ i.toNat ≤ n.toNat ∧
      ∀ u < i.toNat,
        (ps.getD (6 + 4 * u) 0#32).toNat ≤ 2 ∧
        (1 ≤ (ps.getD (6 + 4 * u) 0#32).toNat →
          (ps.getD (6 + 4 * u + 2) 0#32).toNat < u) ∧
        (ps.getD (6 + 4 * u) 0#32 = 2#32 →
          (ps.getD (6 + 4 * u + 3) 0#32).toNat < u))
    (fun (i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
  · sym =>
      fsteps_nogrp
      tactic => exact ⟨rfl, Nat.zero_le _, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  · rcases hi with ⟨hml, hiLe, hValid⟩
    simp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · tactic => exact hml ▸ herr0
      · ftactic =>
          have hTagRaw := hc
          have hiLt : i.toNat < n.toNat := by bv_omega
          refine wp_join_group (ts := [])
            (fun _ mj1 => mj1 = ml ∧
              (1 ≤ (ps.getD (6 + 4 * i.toNat) 0#32).toNat →
                (ps.getD (6 + 4 * i.toNat + 2) 0#32).toNat < i.toNat))
            (fun _ _uj1 mj1 hmj1 => ?_) (fun J2 hJ2 => ?_)
          · rcases hmj1 with ⟨hmj1, hA0Lt⟩
            simp only [Blocks.get]
            refine wp_join_group (ts := [])
              (fun _ mj2 => mj2 = ml ∧
                (ps.getD (6 + 4 * i.toNat) 0#32 = 2#32 →
                  (ps.getD (6 + 4 * i.toNat + 3) 0#32).toNat < i.toNat))
              (fun _ _uj2 mj2 hmj2 => ?_) (fun J3 hJ3 => ?_)
            · rcases hmj2 with ⟨hmj2, hA1Lt⟩
              simp only [Blocks.get]
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              sym =>
                fsteps_nogrp
                · tactic => rw [hi1]; omega
                · tactic =>
                    refine ⟨hmj2.trans hml, by rw [hi1]; omega, fun u hu => ?_⟩
                    rw [hi1] at hu
                    by_cases hui : u = i.toNat
                    · subst hui
                      refine ⟨?_, hA0Lt, hA1Lt⟩
                      rw [getD0_eq_getElem ps (6 + 4 * i.toNat) (by omega)]
                      have h0N := mod64_6_4_mul4_div4_0 i.toNat (by omega)
                      simp only [h0N] at hTagRaw
                      bv_omega
                    · exact hValid u (by omega)
            · sym =>
                fsteps_nogrp
                · tactic => exact (hmj1.trans hml) ▸ herr0
                · tactic =>
                    refine ⟨hmj1 ▸ rfl, fun _ => ?_⟩
                    have h3N := mod64_6_4_mul4_div4 i.toNat 3 (by omega) (by omega)
                    rw [getD0_eq_getElem ps (6 + 4 * i.toNat + 3) (by omega)]
                    simp only [h3N] at hc
                    have h32 := (ps[6 + 4 * i.toNat + 3]'(by omega)).isLt
                    omega
                · tactic =>
                    refine ⟨hmj1 ▸ rfl, fun heq => ?_⟩
                    exfalso
                    apply hc
                    have h0N := mod64_6_4_mul4_div4_0 i.toNat (by omega)
                    rw [getD0_eq_getElem ps (6 + 4 * i.toNat) (by omega)] at heq
                    rw [show (2#32 : BitVec 32) = 2 from rfl] at heq
                    simpa only [h0N] using heq
          · sym =>
              fsteps_nogrp
              · tactic => exact hml ▸ herr0
              · tactic =>
                  refine ⟨rfl, fun _ => ?_⟩
                  rw [getD0_eq_getElem ps (6 + 4 * i.toNat + 2) (by omega)]
                  have h2N := mod64_6_4_mul4_div4 i.toNat 2 (by omega) (by omega)
                  simp only [h2N] at hc
                  have h32 := (ps[6 + 4 * i.toNat + 2]'(by omega)).isLt
                  omega
              · tactic =>
                  refine ⟨rfl, fun hge1 => ?_⟩
                  exfalso
                  apply hc
                  have h0N := mod64_6_4_mul4_div4_0 i.toNat (by omega)
                  rw [getD0_eq_getElem ps (6 + 4 * i.toNat) (by omega)] at hge1
                  simp only [h0N]
                  exact hge1
      · tactic =>
          have hiEq : i.toNat = n.toNat := by bv_omega
          rw [hml]
          refine hQ 1#64 mem (Or.inr rfl) hm (fun _ => ⟨hpslen, fun u hu => ?_⟩)
          have hu' : u < i.toNat := by rw [hiEq]; exact hu
          have hvu := hValid u hu'
          exact ⟨hvu.1, hvu.2.1, fun h2 => hvu.2.2 (BitVec.eq_of_toNat_eq (by rw [h2]; rfl))⟩

/-- `cc_check_pairs` satisfies `checkPairsSpec`. -/
public theorem cc_check_pairs_wp (Γ : Env) :
    ∀ xs m Q X, checkPairsSpec xs m Q X → Func.wp Γ cc_check_pairs_body xs m Q X := by
  rintro ⟨prob, n, off, count, ⟨⟩⟩ mem Q X ⟨ps, F, hm, hlen, hplt, hn1, hn32, hcnt, hQ⟩
  unfold Func.wp cc_check_pairs_body
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ count.toNat ∧
      ∀ r < k.toNat,
        (ps.getD (off.toNat + 2 * r) 0#32).toNat < n.toNat ∧
        (ps.getD (off.toNat + 2 * r + 1) 0#32).toNat < n.toNat)
    (fun (k, ()) _ => count.toNat - k.toNat)
    (fun J hJ => ?_) (fun J (k, ()) ml hi ih => ?_)
  · sym =>
      fsteps_nogrp
      tactic => exact ⟨rfl, Nat.zero_le _, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  · rcases hi with ⟨hml, hkLe, hBd⟩
    simp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · tactic => exact hml ▸ herr0
      · tactic => exact hml ▸ herr0
      · tactic =>
          have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
          rw [hk1]; omega
      · tactic =>
          have hkLt : k.toNat < count.toNat := by bv_omega
          have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
          refine ⟨hml, by rw [hk1]; omega, fun r hr => ?_⟩
          rw [hk1] at hr
          by_cases hrk : r = k.toNat
          · subst hrk
            rw [getD0_eq_getElem ps _ (by omega), getD0_eq_getElem ps _ (by omega)]
            have h0N : (off.toNat + 2 % 2 ^ 64 * k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                off.toNat + 2 * k.toNat := by omega
            have h1N : (off.toNat + 2 % 2 ^ 64 * k.toNat + 1) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4 = off.toNat + 2 * k.toNat + 1 := by omega
            rename_i hlt0 hlt1
            simp only [h0N] at hlt1
            simp only [h1N] at hc
            have h32a := (ps[off.toNat + 2 * k.toNat]'(by omega)).isLt
            have h32b := (ps[off.toNat + 2 * k.toNat + 1]'(by omega)).isLt
            omega
          · exact hBd r (by omega)
      · tactic =>
          have hkEq : k.toNat = count.toNat := by bv_omega
          rw [hml]
          exact hQ 1#64 mem (Or.inr rfl) hm (fun _ r hr => hBd r (hkEq ▸ hr))

/-- `cc_run_closure` satisfies `runClosureSpec`. -/
public theorem cc_run_closure_wp (Γ : Env)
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
  unfold Func.wp cc_run_closure_body
  have hm1p : (mask + 1).toNat = mask.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hInit
      refine ⟨ws, array (t := i32) prob ps ⋆ F, sep_swap12_rev hm, hn1, by omega,
        by omega, hwlt, fun ws1 m1 hwl1 hinit1 hm1 => ?_⟩
      have huf1 : SoundUFRel R n.toNat ws1 :=
        soundUF_init hR n.toNat (by omega) ws1 (by omega) hinit1
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec
          dsimp only [vals, Arg.val]
          apply hBuild
          refine ⟨ps, ws1, F, sep_swap12 hm1, by omega, hplt, by omega, by omega,
            fun ws2 m2 hwl2 hpres2 hm2 => ?_⟩
          have huf2 : SoundUFRel R n.toNat ws2 := soundUF_of_eq_lt huf1 hwl2 hpres2
          have hwl2' : ws2.length = ws.length := hwl2.trans hwl1
          clear hm hm1 hwl1 hinit1 huf1 ws1 m1 hwl2 hpres2
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [i64, i64])
                (fun (wlTail, i, ()) m3 => ∃ ws3 : List (BitVec 32),
                  ws3.length = ws.length ∧ i.toNat ≤ n.toNat ∧ wlTail.toNat ≤ n.toNat ∧
                  SoundUFRel R n.toNat ws3 ∧
                  (array (t := i32) prob ps ⋆ array (t := i32) work ws3 ⋆ F) m3)
                (fun (_, i, ()) _ => n.toNat - i.toNat)
                (fun J1 hJ1 => ?_) (fun J1 (wlTail, i, ()) m3 hi1 ih1 => ?_)
              · dsimp only [wp, vals, Arg.val]
                exact hJ1 (0#64, 0#64, ()) _ ⟨ws2, hwl2', Nat.zero_le _, Nat.zero_le _, huf2, hm2⟩
              · rcases hi1 with ⟨ws3, hwl3, hiLe, hwlT3, huf3, hm3⟩
                simp only [Blocks.get]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hiLt : i.toNat < n.toNat := by bv_omega
                      refine wp_join_group (ts := [i64])
                        (fun (wlT', ()) mJ => ∃ wsJ : List (BitVec 32),
                          wsJ.length = ws.length ∧ wlT'.toNat ≤ n.toNat ∧
                          SoundUFRel R n.toNat wsJ ∧
                          (array (t := i32) prob ps ⋆ array (t := i32) work wsJ ⋆ F) mJ)
                        (fun _ (wlT', ()) mJ ⟨wsJ, hwlJ, hwlTJ, hufJ, hmJ⟩ => ?_)
                        (fun J2 hJ2 => ?_)
                      · simp only [Blocks.get]
                        have hi1Nat : (i + 1).toNat = i.toNat + 1 := by bv_omega
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [hi1Nat]; omega
                          · tactic => exact ⟨wsJ, hwlJ, by bv_omega, hwlTJ, hufJ, hmJ⟩
                      · sym =>
                          fsteps_nogrp
                          · ftactic =>
                              apply wp_call_of_spec
                              dsimp only [vals, Arg.val]
                              apply hProbe
                              refine ⟨ps, ws3, R, F, hm3, hR, hCg, by omega, hplt, hn1, by omega,
                                by omega, by omega, hiLt, hwlT3, huf3,
                                fun wlT' ws4 m4 hwl4 hwlT4 huf4 hm4 => ?_⟩
                              dsimp only [wp, vals, Arg.val]
                              exact hJ2 (wlT', ()) m4 ⟨ws4, hwl4.trans hwl3, hwlT4, huf4, hm4⟩
                          · tactic => exact ⟨ws3, hwl3, hwlT3, huf3, hm3⟩
                  · ftactic =>
                      have hiEq : i.toNat = n.toNat := by bv_omega
                      clear ih1 hc hiLe
                      refine wp_loop_inv (ts := [i64, i64])
                        (fun (wlT, k, ()) m4 => ∃ ws4 : List (BitVec 32),
                          ws4.length = ws.length ∧ k.toNat ≤ (ps.getD 2 0#32).toNat ∧
                          wlT.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat ws4 ∧
                          (array (t := i32) prob ps ⋆ array (t := i32) work ws4 ⋆ F) m4)
                        (fun (_, k, ()) _ => (ps.getD 2 0#32).toNat - k.toNat)
                        (fun J2 hJ2 => ?_) (fun J2 (wlT, k, ()) m4 hi2 ih2 => ?_)
                      · dsimp only [wp, vals, Arg.val]
                        exact hJ2 (wlTail, 0#64, ()) m3 ⟨ws3, hwl3, Nat.zero_le _, hwlT3, huf3, hm3⟩
                      · rcases hi2 with ⟨ws4, hwl4, hkLe, hwlT4, huf4, hm4⟩
                        simp only [Blocks.get]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hkLt : k.toNat < (ps.getD 2 0#32).toNat := by
                                rw [getD0_eq_getElem ps 2 (by omega)]
                                have h2 := (ps[8 / 4]'(by omega)).isLt
                                have hc' : k.toNat < (ps[2]'(by omega)).toNat % 2 ^ 64 := hc
                                omega
                              have hPair := hEqBd k.toNat hkLt
                              have he1 : ((6#64 + 4#64 * n + 2#64 * k + 1#64) * 4#64).toNat / 4 =
                                  6 + 4 * n.toNat + 2 * k.toNat + 1 := by
                                bv_omega
                              have haddrE0 : prob + ((6 : BitVec 64) + (4 : BitVec 64) * n +
                                  (2 : BitVec 64) * k) * (4 : BitVec 64) =
                                  prob + BitVec.ofNat 64 (4 * (6 + 4 * n.toNat + 2 * k.toNat)) :=
                                congrArg (fun x => prob + x) (by bv_omega)
                              have h0lt : (BitVec.setWidth 64
                                  (ps[6 + 4 * n.toNat + 2 * k.toNat]'(by omega))).toNat <
                                  n.toNat := by
                                rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ (by omega)]
                                exact hPair.1
                              have h1lt : (BitVec.setWidth 64
                                  (ps[((6#64 + 4#64 * n + 2#64 * k + 1#64) * 4#64).toNat / 4]'(by
                                    rw [he1]; omega))).toNat < n.toNat := by
                                have hh := hPair.2.1
                                rw [getD0_eq_getElem ps (6 + 4 * n.toNat + 2 * k.toNat + 1)
                                  (by omega)] at hh
                                simpa only [he1, setWidth64_toNat_32] using hh
                              have hRpair : R (BitVec.setWidth 64
                                  (ps[6 + 4 * n.toNat + 2 * k.toNat]'(by omega))).toNat
                                  (BitVec.setWidth 64
                                  (ps[((6#64 + 4#64 * n + 2#64 * k + 1#64) * 4#64).toNat / 4]'(by
                                    rw [he1]; omega))).toNat := by
                                have hh := hPair.2.2
                                rw [getD0_eq_getElem ps (6 + 4 * n.toNat + 2 * k.toNat) (by omega),
                                  getD0_eq_getElem ps (6 + 4 * n.toNat + 2 * k.toNat + 1)
                                    (by omega)] at hh
                                simpa only [he1, setWidth64_toNat_32] using hh
                              refine wp_load_array (t := i32) (base := prob) (xs := ps)
                                (R := array (t := i32) work ws4 ⋆ F) (by decide)
                                haddrE0 (by omega) (by framecalc using hm4) ?_
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec
                                  dsimp only [vals, Arg.val]
                                  apply hMerge
                                  refine ⟨ws4, R, array (t := i32) prob ps ⋆ F,
                                    sep_swap12_rev hm4, hR, hn1, by omega, by omega, by omega,
                                    h0lt, h1lt, hwlT4, hRpair, huf4,
                                    fun wlT' ws5 m5 hwl5 hwlT5 huf5 hm5 => ?_⟩
                                  have hk1Nat : (k + 1).toNat = k.toNat + 1 := by bv_omega
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => rw [hk1Nat]; omega
                                    · tactic =>
                                        exact ⟨ws5, hwl5.trans hwl4, by bv_omega, hwlT5, huf5,
                                          sep_swap12 hm5⟩
                          · ftactic =>
                              apply wp_call_of_spec
                              dsimp only [vals, Arg.val]
                              apply hDrain
                              refine ⟨ps, ws4, R, F, hm4, hR, hCg, by omega, hplt, hn1, by omega,
                                by omega, by omega, hwlT4, huf4,
                                fun _ ws5 m5 hwl5 huf5 hm5 => ?_⟩
                              dsimp only [wp, vals, Arg.val]
                              exact hQ ws5 m5 (hwl5.trans hwl4) huf5 hm5

/-- `cc_check_queries` satisfies `checkQueriesSpec`. -/
public theorem cc_check_queries_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, checkQueriesSpec xs m Q X → Func.wp Γ cc_check_queries_body xs m Q X := by
  rintro ⟨prob, work, n, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hplen, hplt, hn1, hn32, hwlen, hwlt, hGoalBd, hDisBd, huf, hQ⟩
  unfold Func.wp cc_check_queries_body
  have hps6 : 6 ≤ ps.length := by omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnd0 : (ps.getD 3 0#32).toNat = 0 := by
          rw [getD0_eq_getElem ps 3 (by omega)]
          have : (BitVec.setWidth 64 (ps[12 / 4]'(by omega))) = 0#64 := ‹_›
          have h3len := (ps[12 / 4]'(by omega)).isLt
          have := congrArg BitVec.toNat this
          rw [setWidth64_toNat_32] at this
          change ps[3].toNat = (0#64).toNat at this
          exact this
        have ⟨hlLt, hrLt⟩ := hGoalBd hnd0
        have hl64 : (BitVec.setWidth 64 (ps[16 / 4]'(by omega))).toNat < n.toNat := by
          simpa only [← getD0_eq_getElem ps 4 (by omega), setWidth64_toNat_32] using hlLt
        have hr64 : (BitVec.setWidth 64 (ps[20 / 4]'(by omega))).toNat < n.toNat := by
          simpa only [← getD0_eq_getElem ps 5 (by omega), setWidth64_toNat_32] using hrLt
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        apply hFind
        refine ⟨ws, R, array (t := i32) prob ps ⋆ F, sep_swap12_rev hm, hR, hwlen, hwlt,
          hl64, huf, fun rl ws1 m1 hwl1 _ hrl hRl huf1 hm1 => ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec
            dsimp only [vals, Arg.val]
            apply hFind
            refine ⟨ws1, R, array (t := i32) prob ps ⋆ F, hm1, hR, by omega, by omega,
              hr64, huf1, fun rr ws2 m2 hwl2 _ hrr hRr huf2 hm2 => ?_⟩
            sym =>
              fsteps
              · tactic =>
                  rename_i hEq
                  have hEq' : rl = rr := by bv_omega
                  have hReq : R (ps.getD 4 0#32).toNat (ps.getD 5 0#32).toNat := by
                    have hRl' : R (ps.getD 4 0#32).toNat rl.toNat := by
                      simpa only [← getD0_eq_getElem ps 4 (by omega), setWidth64_toNat_32]
                        using hRl
                    have hRr' : R (ps.getD 5 0#32).toNat rr.toNat := by
                      simpa only [← getD0_eq_getElem ps 5 (by omega), setWidth64_toNat_32]
                        using hRr
                    exact hR.2.2 _ _ _ hRl' (hR.2.1 _ _ (hEq' ▸ hRr'))
                  exact hQ 1#64 ws2 m2 (hwl2.trans hwl1) (Or.inr rfl) huf2 (sep_swap12 hm2)
                    (fun _ => Or.inl ⟨hnd0, hReq⟩)
              · tactic =>
                  exact hQ 0#64 ws2 m2 (hwl2.trans hwl1) (Or.inl rfl) huf2 (sep_swap12 hm2)
                    (fun h => absurd h (by decide))
    · ftactic =>
        have hndPos : 0 < (ps.getD 3 0#32).toNat := by
          rw [getD0_eq_getElem ps 3 (by omega)]
          have hne : BitVec.setWidth 64 (ps[12 / 4]'(by omega)) ≠ 0#64 := ‹_›
          apply Nat.pos_of_ne_zero
          intro h0
          apply hne
          apply BitVec.eq_of_toNat_eq
          simp [h0]
        refine wp_loop_inv (ts := [i64])
          (fun (j, ()) ml => ∃ ws' : List (BitVec 32),
            ws'.length = ws.length ∧ j.toNat ≤ (ps.getD 3 0#32).toNat ∧ SoundUFRel R n.toNat ws' ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
          (fun (j, ()) _ => (ps.getD 3 0#32).toNat - j.toNat)
          (fun J hJ => ?_) (fun J (j, ()) ml hi ih => ?_)
        · dsimp only [wp, vals, Arg.val]
          exact hJ (0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, huf, hm⟩
        · rcases hi with ⟨ws', hwl', hjLe, huf', hm'⟩
          simp only [Blocks.get]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hjLt : j.toNat < (ps.getD 3 0#32).toNat := by
                  rw [getD0_eq_getElem ps 3 (by omega)]
                  have h12 := (ps[12 / 4]'(by omega)).isLt
                  have hc' : j.toNat < (ps[3]'(by omega)).toNat % 2 ^ 64 := hc
                  omega
                have hPair := hDisBd j.toNat hjLt
                have hp2 : (BitVec.setWidth 64 (ps[8 / 4]'(by omega))).toNat =
                    (ps.getD 2 0#32).toNat := by
                  rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 (by omega)]
                have hp2Lt : (ps.getD 2 0#32).toNat < 2 ^ 32 := by
                  rw [getD0_eq_getElem ps 2 (by omega)]; exact BitVec.isLt _
                have hdis0 : ((6#64 + 4#64 * n +
                    2#64 * BitVec.setWidth 64 (ps[8 / 4]'(by omega)) + 2#64 * j) * 4#64).toNat /
                    4 = 6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat := by
                  bv_omega
                have hdis1 : ((6#64 + 4#64 * n +
                    2#64 * BitVec.setWidth 64 (ps[8 / 4]'(by omega)) + 2#64 * j + 1#64) *
                    4#64).toNat / 4 =
                    6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1 := by
                  bv_omega
                have hdis0raw : (6#64 + 4#64 * n +
                    2#64 * BitVec.setWidth 64 (ps[8 / 4]'(by omega)) + 2#64 * j).toNat =
                    6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat := by
                  bv_omega
                have hdis1raw : (6#64 + 4#64 * n +
                    2#64 * BitVec.setWidth 64 (ps[8 / 4]'(by omega)) + 2#64 * j + 1#64).toNat =
                    6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1 := by
                  bv_omega
                have hlLt : (BitVec.setWidth 64 (ps[6 + 4 * n.toNat +
                    2 * (ps.getD 2 0#32).toNat + 2 * j.toNat]'(by omega))).toNat < n.toNat := by
                  rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ (by omega)]
                  exact hPair.1
                have hrLt : (BitVec.setWidth 64 (ps[6 + 4 * n.toNat +
                    2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1]'(by omega))).toNat < n.toNat := by
                  rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ (by omega)]
                  exact hPair.2
                have haddr0 : prob + (6#64 + 4#64 * n +
                    2#64 * BitVec.setWidth 64 (ps[8 / 4]'(by omega)) + 2#64 * j) * 4#64 =
                    prob + BitVec.ofNat 64 (4 * (6 + 4 * n.toNat +
                      2 * (ps.getD 2 0#32).toNat + 2 * j.toNat)) := by
                  rw [addr_prob_eq, hdis0raw]
                refine wp_load_array (t := i32) (base := prob) (xs := ps)
                  (R := array (t := i32) work ws' ⋆ F) (by decide)
                  haddr0 (by omega) (by framecalc using hm') ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec
                    dsimp only [vals, Arg.val]
                    apply hFind
                    refine ⟨ws', R, array (t := i32) prob ps ⋆ F, sep_swap12_rev hm', hR,
                      by omega, by omega, hlLt, huf',
                      fun rl ws1 m1 hwl1 _ hrl hRl huf1 hm1 => ?_⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hdis1' : ((6#64 + 4#64 * n +
                            2#64 * BitVec.setWidth 64 (ps[2]'(by omega)) + 2#64 * j + 1#64) *
                            4#64).toNat / 4 =
                            6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1 := by
                          simpa only using hdis1
                        have hrLt' : (BitVec.setWidth 64 (ps[((6#64 + 4#64 * n +
                            2#64 * BitVec.setWidth 64 (ps[2]'(by omega)) + 2#64 * j + 1#64) *
                            4#64).toNat / 4]'(by rw [hdis1']; omega))).toNat < n.toNat := by
                          have hh := hPair.2
                          rw [getD0_eq_getElem ps _ (by omega)] at hh
                          have hrEq : ((6#64 + 4#64 * n +
                              2#64 * BitVec.setWidth 64 (ps[2]'(by omega)) + 2#64 * j + 1#64) *
                              4#64).toNat / 4 =
                              6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1 :=
                            hdis1'
                          simpa only [hrEq, setWidth64_toNat_32] using hh
                        apply wp_call_of_spec
                        dsimp only [vals, Arg.val]
                        apply hFind
                        refine ⟨ws1, R, array (t := i32) prob ps ⋆ F, hm1, hR, by omega,
                          by omega, hrLt', huf1,
                          fun rr ws2 m2 hwl2 _ hrr hRr huf2 hm2 => ?_⟩
                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hEq' : rl = rr := by bv_omega
                              have hRl' : R (ps.getD (6 + 4 * n.toNat +
                                  2 * (ps.getD 2 0#32).toNat + 2 * j.toNat) 0#32).toNat
                                  rl.toNat := by
                                rw [getD0_eq_getElem ps _ (by omega)]
                                simpa only [setWidth64_toNat_32] using hRl
                              have hRr' : R (ps.getD (6 + 4 * n.toNat +
                                  2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1) 0#32).toNat
                                  rr.toNat := by
                                rw [getD0_eq_getElem ps _ (by omega)]
                                simpa only [hdis1', setWidth64_toNat_32] using hRr
                              have hReq := hR.2.2 _ _ _ hRl' (hR.2.1 _ _ (hEq' ▸ hRr'))
                              exact hQ 1#64 ws2 m2 (hwl2.trans (hwl1.trans hwl')) (Or.inr rfl)
                                huf2 (sep_swap12 hm2)
                                (fun _ => Or.inr ⟨hndPos, j.toNat, hjLt, hReq⟩)
                          · tactic => rw [hj1]; omega
                          · tactic =>
                              exact ⟨ws2, hwl2.trans (hwl1.trans hwl'), by bv_omega, huf2,
                                sep_swap12 hm2⟩
            · tactic =>
                exact hQ 0#64 ws' ml hwl' (Or.inl rfl) huf' hm' (fun h => absurd h (by decide))

/-! ## 3. Word-Level Driver, Byte-Level Entrypoint, & `ccModule_ok` -/

/-- `cc_solve_words` satisfies `solveWordsSpec`. -/
public theorem cc_solve_words_wp (Γ : Env)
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
  sym =>
    fsteps_nogrp
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · ftactic =>
        have hps6 : 6 ≤ ps.length := by
          have := ‹¬ BitVec.toNat pwords < BitVec.toNat 6›
          change ¬ pwords.toNat < 6 at this
          omega
        have hn1 : 1 ≤ (ps.getD 1 0#32).toNat := by
          rw [getD0_eq_getElem ps 1 (by omega)]
          apply Nat.pos_of_ne_zero
          intro h0
          apply ‹¬ BitVec.setWidth 64 (ps[4 / 4]'(by omega)) = 0#64›
          apply BitVec.eq_of_toNat_eq
          change (BitVec.setWidth 64 (ps[1]'(by omega))).toNat = 0
          simp [h0]
        have hnLt27 : (ps.getD 1 0#32).toNat < 2 ^ 27 := by
          rw [getD0_eq_getElem ps 1 (by omega)]
          have hlt := ‹¬ BitVec.toNat 134217727 < ps[4 / 4].toNat % 2 ^ 64›
          change ¬ 134217727 < ps[1].toNat % 2 ^ 64 at hlt
          have h32 := (ps[1]'(by omega)).isLt
          omega
        have hMagic : ps.getD 0 0#32 = BitVec.ofNat 32 ccMagic := by
          rw [getD0_eq_getElem ps 0 (by omega)]
          exact ‹ps[0 / 4] = 825246531#32›
        refine wp_loop_inv (ts := [i64])
          (fun (cap, ()) ml => 2 ≤ cap.toNat ∧ cap.toNat < 4 * (ps.getD 1 0#32).toNat ∧
            ml = mem)
          (fun (cap, ()) _ => 2 * (ps.getD 1 0#32).toNat - cap.toNat)
          (fun J hJ => ?_) (fun J (cap, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic => refine ⟨by change 2 < _; omega, rfl⟩
        · rcases hi with ⟨hcap2, hcap4n, hml⟩
          subst hml
          have hp1Nat : (ps.getD 1 0#32).toNat = (ps[4 / 4]'(by omega)).toNat :=
            congrArg BitVec.toNat (getD0_eq_getElem ps 1 (by omega))
          simp only [Blocks.get]
          sym =>
            fsteps_nogrp
            · tactic =>
                have hlt2n : cap.toNat < 2 * (ps.getD 1 0#32).toNat := by
                  have hlt := hc
                  have hp1Lt : (ps[4 / 4]'(by omega)).toNat < 2 ^ 32 := BitVec.isLt _
                  rw [hp1Nat]; bv_omega
                have hc60 : cap.toNat < 2 ^ 60 := by omega
                bv_omega
            · tactic =>
                have hlt2n : cap.toNat < 2 * (ps.getD 1 0#32).toNat := by
                  have hlt := hc
                  have hp1Lt : (ps[4 / 4]'(by omega)).toNat < 2 ^ 32 := BitVec.isLt _
                  rw [hp1Nat]; bv_omega
                have hc60 : cap.toNat < 2 ^ 60 := by omega
                have h2c : (cap + cap).toNat = 2 * cap.toNat := by bv_omega
                refine ⟨by omega, by omega, rfl⟩
            · tactic => exact herr0
            · ftactic =>
                rename_i hcapGe2n hwwGe
                have hcapGe2 : 2 * (ps.getD 1 0#32).toNat ≤ cap.toNat := by
                  rw [hp1Nat]; bv_omega
                have hfit : 10 * (ps.getD 1 0#32).toNat + (cap - 1#64).toNat + 1 ≤ ws.length := by
                  have hcap1 : (cap - 1#64).toNat = cap.toNat - 1 := by bv_omega
                  have : ¬ wwords.toNat < (10 * (ps.getD 1 0#32).toNat + cap.toNat) := by
                    rw [hp1Nat]; bv_omega
                  omega
                have hmaskLt : (cap - 1#64).toNat < 2 ^ 60 := by bv_omega
                have hp2Nat : (ps.getD 2 0#32).toNat = (ps[8 / 4]'(by omega)).toNat :=
                  congrArg BitVec.toNat (getD0_eq_getElem ps 2 (by omega))
                have hp3Nat : (ps.getD 3 0#32).toNat = (ps[12 / 4]'(by omega)).toNat :=
                  congrArg BitVec.toNat (getD0_eq_getElem ps 3 (by omega))
                have hNeqsLt : (ps.getD 2 0#32).toNat < 2 ^ 29 := by
                  have h32 := (ps[8 / 4]'(by omega)).isLt; rw [hp2Nat]; bv_omega
                have hNdiseqsLt : (ps.getD 3 0#32).toNat < 2 ^ 29 := by
                  have h32 := (ps[12 / 4]'(by omega)).isLt; rw [hp3Nat]; bv_omega
                have hEqOff : ((6 : BitVec 64) + (4 : BitVec 64) *
                    BitVec.setWidth 64 (ps[4 / 4]'(by omega))).toNat =
                    6 + 4 * (ps.getD 1 0#32).toNat := by
                  have hp1sw : (BitVec.setWidth 64 (ps[4 / 4]'(by omega))).toNat =
                      (ps.getD 1 0#32).toNat := by
                    rw [setWidth64_toNat_32, hp1Nat]
                  rw [BitVec.toNat_add, BitVec.toNat_mul, hp1sw]
                  change (6 + (4 * (ps.getD 1 0#32).toNat) % 2 ^ 64) % 2 ^ 64 = _
                  omega
                have hDisOff : ((6 : BitVec 64) + (4 : BitVec 64) *
                    BitVec.setWidth 64 (ps[4 / 4]'(by omega)) +
                    (2 : BitVec 64) * BitVec.setWidth 64 (ps[8 / 4]'(by omega))).toNat =
                    6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat := by
                  have hp1sw : (BitVec.setWidth 64 (ps[4 / 4]'(by omega))).toNat =
                      (ps.getD 1 0#32).toNat := by
                    rw [setWidth64_toNat_32, hp1Nat]
                  have hp2sw : (BitVec.setWidth 64 (ps[8 / 4]'(by omega))).toNat =
                      (ps.getD 2 0#32).toNat := by
                    rw [setWidth64_toNat_32, hp2Nat]
                  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
                    hp1sw, hp2sw]
                  change ((6 + (4 * (ps.getD 1 0#32).toNat) % 2 ^ 64) % 2 ^ 64 +
                    (2 * (ps.getD 2 0#32).toNat) % 2 ^ 64) % 2 ^ 64 = _
                  omega
                have hpsEqLen : ps.length =
                    6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat +
                    2 * (ps.getD 3 0#32).toNat := by
                  have hpw : pwords = 6#64 + 4#64 * BitVec.setWidth 64 (ps[4 / 4]'(by omega)) +
                      2#64 * BitVec.setWidth 64 (ps[8 / 4]'(by omega)) +
                      2#64 * BitVec.setWidth 64 (ps[12 / 4]'(by omega)) := ‹_›
                  have hpwNat := congrArg BitVec.toNat hpw
                  rw [hplen] at hpwNat
                  have h1 := (ps[4 / 4]'(by omega)).isLt
                  have h2 := (ps[8 / 4]'(by omega)).isLt
                  have h3 := (ps[12 / 4]'(by omega)).isLt
                  rw [hp1Nat, hp2Nat, hp3Nat]; bv_omega
                refine wp_join_group (ts := [])
                  (fun _ mg => mg = ml ∧
                    ((ps.getD 3 0#32).toNat = 0 →
                      (ps.getD 4 0#32).toNat < (ps.getD 1 0#32).toNat ∧
                      (ps.getD 5 0#32).toNat < (ps.getD 1 0#32).toNat))
                  (fun _ _ug mg hmg => ?_) (fun Jg hJg => ?_)
                · rcases hmg with ⟨rfl, hGoalBd⟩
                  simp only [Blocks.get]
                  apply wp_call_of_spec
                  dsimp only [vals, Arg.val]
                  apply hNodes
                  have hp1sw : (BitVec.setWidth 64 (ps[4 / 4]'(by omega))).toNat =
                      (ps.getD 1 0#32).toNat := by
                    rw [setWidth64_toNat_32, hp1Nat]
                  have hp2sw : (BitVec.setWidth 64 (ps[8 / 4]'(by omega))).toNat =
                      (ps.getD 2 0#32).toNat := by
                    rw [setWidth64_toNat_32, hp2Nat]
                  have hp3sw : (BitVec.setWidth 64 (ps[12 / 4]'(by omega))).toNat =
                      (ps.getD 3 0#32).toNat := by
                    rw [setWidth64_toNat_32, hp3Nat]
                  refine ⟨ps, array (t := i32) work ws ⋆ F, by framecalc using hm,
                    by rw [hp1sw]; omega, hplt, by rw [hp1sw]; exact hn1,
                    by rw [hp1sw]; omega, fun rN mN _ hmN hNodesOk => ?_⟩
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hQ 0#64 ws mN rfl (Or.inl rfl)
                                  (by framecalc using hmN) (fun h => absurd h (by decide))
                    · ftactic =>
                        rename_i hrN
                        have hValN := hNodesOk (by bv_omega)
                        rw [hp1sw] at hValN
                        apply wp_call_of_spec
                        dsimp only [vals, Arg.val]
                        apply hPairs
                        refine ⟨ps, array (t := i32) work ws ⋆ F, hmN,
                          by rw [hEqOff, hp2sw]; omega, hplt, by rw [hp1sw]; exact hn1,
                          by rw [hp1sw]; omega, by rw [hp2sw]; exact hNeqsLt,
                          fun rE mE _ hmE hEqsOk => ?_⟩
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hQ 0#64 ws mE rfl (Or.inl rfl)
                                        (by framecalc using hmE) (fun h => absurd h (by decide))
                          · ftactic =>
                              rename_i hrE
                              have hEqBd := hEqsOk (by bv_omega)
                              rw [hEqOff, hp2sw, hp1sw] at hEqBd
                              apply wp_call_of_spec
                              dsimp only [vals, Arg.val]
                              apply hPairs
                              refine ⟨ps, array (t := i32) work ws ⋆ F, hmE,
                                by rw [hDisOff, hp3sw]; omega, hplt, by rw [hp1sw]; exact hn1,
                                by rw [hp1sw]; omega, by rw [hp3sw]; exact hNdiseqsLt,
                                fun rD mD _ hmD hDisOk => ?_⟩
                              sym =>
                                fsteps_nogrp
                                · tactic => exact hQ 0#64 ws mD rfl (Or.inl rfl)
                                              (by framecalc using hmD)
                                              (fun h => absurd h (by decide))
                                · ftactic =>
                                    rename_i hrD
                                    have hDisBd := hDisOk (by bv_omega)
                                    rw [hDisOff, hp3sw, hp1sw] at hDisBd
                                    let R := CcEq ps (ps.getD 1 0#32).toNat
                                      (ps.getD 2 0#32).toNat (6 + 4 * (ps.getD 1 0#32).toNat)
                                    apply wp_call_of_spec
                                    dsimp only [vals, Arg.val]
                                    apply hClosure
                                    dsimp only [runClosureSpec]
                                    simp only [hp1sw]
                                    refine ⟨ps, ws, R, F, by framecalc using hmD,
                                      ccEq_equiv ps _ _ _, ccEq_congr ps _ _ _, by omega, hplt,
                                      hn1, hnLt27, hNeqsLt, hfit, hwlt, hmaskLt,
                                      fun k hk => ?_, fun ws' mC hwl' huf' hmC => ?_⟩
                                    · exact ⟨(hEqBd k hk).1, (hEqBd k hk).2, CcEq.hyp k hk⟩
                                    · apply wp_call_of_spec
                                      dsimp only [vals, Arg.val]
                                      apply hQueries
                                      dsimp only [checkQueriesSpec]
                                      simp only [hp1sw]
                                      refine ⟨ps, ws', R, F, hmC, ccEq_equiv ps _ _ _,
                                        by omega, hplt, hn1, by omega, by omega,
                                        by rw [hwl']; exact hwlt, hGoalBd, hDisBd, huf',
                                        fun rQ ws'' mF hwl'' hrQ _ hmF hRes => ?_⟩
                                      refine hQ rQ ws'' mF (hwl''.trans hwl') hrQ hmF
                                        (fun hr1 => ?_)
                                      refine ⟨hps6, hMagic, (ps.getD 1 0#32).toNat,
                                        (ps.getD 2 0#32).toNat, (ps.getD 3 0#32).toNat,
                                        rfl, rfl, rfl, hn1, by omega, hpsEqLen, hValN,
                                        hEqBd, hDisBd, ?_⟩
                                      rcases hRes hr1 with ⟨hd0, hcc⟩ | ⟨hpos, j, hj, hcc⟩
                                      · exact Or.inl ⟨hd0, (hGoalBd hd0).1, (hGoalBd hd0).2, hcc⟩
                                      · exact Or.inr ⟨hpos, j, hj, hcc⟩
                · sym =>
                    fsteps_nogrp
                    · tactic => exact herr0
                    · tactic => exact herr0
                    · tactic =>
                        refine ⟨rfl, fun h0 => ?_⟩
                        rw [getD0_eq_getElem ps 4 (by omega), getD0_eq_getElem ps 5 (by omega),
                          hp1Nat]
                        change (ps[16 / 4]'(by omega)).toNat < (ps[4 / 4]'(by omega)).toNat ∧
                          (ps[20 / 4]'(by omega)).toNat < (ps[4 / 4]'(by omega)).toNat
                        have h16 := (ps[16 / 4]'(by omega)).isLt
                        have h20 := (ps[20 / 4]'(by omega)).isLt
                        have h44 := (ps[4 / 4]'(by omega)).isLt
                        bv_omega
                    · tactic =>
                        refine ⟨rfl, fun h0 => ?_⟩
                        exfalso
                        rw [getD0_eq_getElem ps 3 (by omega)] at h0
                        bv_omega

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
  sym =>
    fsteps_nogrp
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · ftactic =>
        rename_i hpMod hc0 hwMod hpBound
        have hpDiv : pb.length = 4 * (plen >>> 2#64).toNat := by
          rw [toNat_shr2, ← hpl]
          have hm4 := toNat_mod4_of_and3 plen hpMod
          omega
        have hwDiv : wb.length = 4 * (wlen >>> 2#64).toNat := by
          rw [toNat_shr2, ← hwl]
          have hm4 := toNat_mod4_of_and3 wlen hwMod
          omega
        obtain ⟨ps, hpsLen, hpsBytes⟩ := exists_words32 _ pb hpDiv
        obtain ⟨ws, hwsLen, hwsBytes⟩ := exists_words32 _ wb hwDiv
        have hmArr : (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆
            (bytes cert cb ⋆ F)) mem := by
          rw [← hpsBytes, ← array32_eq_bytes prob ps (by rw [hpsLen]; bv_omega),
            ← hwsBytes, ← array32_eq_bytes work ws (by rw [hwsLen]; bv_omega)] at hm
          framecalc using hm
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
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
            omega
          have h4p : 4 * ps.length ≤ 2 ^ 64 := by
            have h4len : 4 * ps.length = pb.length := by rw [← hpsBytes, length_bytesOf32]
            omega
          rw [array32_eq_bytes work ws' h4w, array32_eq_bytes prob ps h4p] at hm'
          rw [← hpsBytes]
          framecalc using hm'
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
