/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_watch_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof for `kitten_watch_clause` (`Proofs.Kitten.kitten_watch_clause`)

Zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem k1_wc_ptr_clsz {E : KittenSub} (hE : E.Valid) (kPtr : BitVec 64) :
    ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) +
        BitVec.setWidth 64 (E.mc32 <<< (2 : Nat)) * 4) +
      BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) := by
  rw [k1_ptr_cloff_step kPtr hE, k1_ptr_clsz_step kPtr hE]

private theorem k1_wc_w0_shl1 {nc : Nat} {cid : BitVec 32} (h : cid.toNat < nc) (hnc : nc ≤ 32768) :
    ((cid <<< 1) <<< 1).toNat = 2 * (cid <<< 1).toNat ∧
    ((cid <<< 1) <<< 1 + 1#32).toNat = 2 * (cid <<< 1).toNat + 1 ∧
    ((cid <<< 1) <<< 1 + 1#32).toNat < 4 * nc := by
  have hw0 := k1_bv32_cid_w0 h hnc
  have h1 : ((cid <<< 1) <<< 1).toNat = 2 * (cid <<< 1).toNat := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h2 : ((cid <<< 1) <<< 1 + 1#32).toNat = 2 * (cid <<< 1).toNat + 1 := by
    rw [BitVec.toNat_add, h1, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : 2 * (cid <<< 1).toNat + 1 < 2 ^ 32)]
  exact ⟨h1, h2, by omega⟩

private theorem k1_wc_w1_shl1 {nc : Nat} {cid : BitVec 32} (h : cid.toNat < nc) (hnc : nc ≤ 32768) :
    (((cid <<< 1) ||| 1#32) <<< 1).toNat = 2 * ((cid <<< 1) ||| 1#32).toNat ∧
    (((cid <<< 1) ||| 1#32) <<< 1 + 1#32).toNat = 2 * ((cid <<< 1) ||| 1#32).toNat + 1 ∧
    (((cid <<< 1) ||| 1#32) <<< 1 + 1#32).toNat < 4 * nc := by
  have hw1 := k1_bv32_cid_w1 h hnc
  have h1 : (((cid <<< 1) ||| 1#32) <<< 1).toNat = 2 * ((cid <<< 1) ||| 1#32).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hlt := hw1.2
    rw [Nat.mod_eq_of_lt (by omega : ((cid <<< 1) ||| 1#32).toNat * 2 ^ 1 < 2 ^ 32)]
    omega
  have h2 : (((cid <<< 1) ||| 1#32) <<< 1 + 1#32).toNat =
      2 * ((cid <<< 1) ||| 1#32).toNat + 1 := by
    rw [BitVec.toNat_add, h1, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : 2 * ((cid <<< 1) ||| 1#32).toNat + 1 < 2 ^ 32)]
  exact ⟨h1, h2, by omega⟩

/-- FrameCalc `Func.wp` proof for `kitten_watch_clause`. -/
public theorem kitten_watch_clause_wp (Γ : Env) :
    ∀ args m Q X, kittenWatchClauseSpec args m Q X →
      Func.wp Γ kitten_watch_clause_body args m Q X := by
  rintro ⟨kPtr, cid, l0, l1, ⟨⟩⟩ m Q X ⟨E, ks, R, hE, hsh, hmv, hmc, hcid, hl0, hl1, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h21 : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[92 / 4]'(by omega) = E.mc32 := by rw [← hmc]; rfl
  have hwl_eq : ks.wnext.length = ks.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
  have hwl_len : (kittenInterleave ks.wnext ks.wblit).length = 4 * E.maxCl := by
    rw [kittenInterleave_length hwl_eq, hsh.wnext_len]; omega
  have hw0 := k1_bv32_cid_w0 hcid hmc_b.2
  have hw1 := k1_bv32_cid_w1 hcid hmc_b.2
  have hw0p := k1_wc_w0_shl1 hcid hmc_b.2
  have hw1p := k1_wc_w1_shl1 hcid hmc_b.2
  have hcsz_len := hsh.clSz_len
  have hwh_len := hsh.whead_len
  have hptr_wh := k1_ptr_whead kPtr hE
  have hptr_wl := k1_ptr_wlink_step kPtr hE
  have hptr_csz := k1_wc_ptr_clsz hE kPtr
  let bf : BitVec 32 := if (ks.clSz[cid.toNat]?.getD 0#32).toNat = 2 then 0x80000000#32 else 0#32
  let w0 : BitVec 32 := cid <<< 1
  let w1 : BitVec 32 := w0 ||| 1#32
  unfold Func.wp kitten_watch_clause_body
  rw [kittenMem_eq_watch, sep_assoc] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [h21, h23, hptr_wh, hptr_wl, hptr_csz]
      refine k1_wp_val_group (bf, ()) ?_ ?_
      · intro J
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i
              _ pwl0a pwl0a_h _ _
              _ pwl0b pwl0b_h _ _
              _ pwh0 pwh0_h _ _
              _ pwl1a pwl1a_h _ _
              _ pwl1b pwl1b_h _ _
              _ pwh1 pwh1_h _ hm'
            have hstep_wh : pwh1 = (kittenWatchStep ks cid l0 l1).whead := by
              rw [pwh1_h, pwh0_h]; simp [kittenWatchStep, kittenWatchStep0]
            have hwh0 : ks.whead[l0.toNat]?.getD 0#32 = ks.whead[l0.toNat]'(by omega) := by
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hwh1 : pwh0[l1.toNat]'(by rw [pwh0_h]; simp [hwh_len]; omega) =
                (ks.whead.set l0.toNat w0)[l1.toNat]?.getD 0#32 := by
              rw [List.getElem?_eq_getElem (by simp [hwh_len]; omega), Option.getD_some]
              subst pwh0; rfl
            have hstep_wl : pwl1b = kittenInterleave
                (kittenWatchStep ks cid l0 l1).wnext
                (kittenWatchStep ks cid l0 l1).wblit := by
              rw [pwl1b_h, pwl1a_h, pwl0b_h, pwl0a_h]
              dsimp only [kittenWatchStep, kittenWatchStep0]
              change _ = kittenInterleave
                ((ks.wnext.set w0.toNat (ks.whead[l0.toNat]?.getD 0#32)).set w1.toNat
                  ((ks.whead.set l0.toNat w0)[l1.toNat]?.getD 0#32))
                ((ks.wblit.set w0.toNat (l1 ||| bf)).set w1.toNat (l0 ||| bf))
              rw [hwh0, hwh1]
              have hlen0 : (ks.wnext.set w0.toNat (ks.whead[l0.toNat]'(by omega))).length =
                  (ks.wblit.set w0.toNat (l1 ||| bf)).length := by
                simp [hsh.wnext_len, hsh.wblit_len]
              rw [hw0p.1, kittenInterleave_set_even _ hwl_eq (by rw [hsh.wnext_len]; exact hw0.2),
                hw0p.2.1, kittenInterleave_set_odd _ (by simp [hwl_eq])
                  (by rw [List.length_set, hsh.wnext_len]; exact hw0.2),
                hw1p.1, kittenInterleave_set_even _ hlen0
                  (by rw [List.length_set, hsh.wnext_len]; exact hw1.2),
                hw1p.2.1, kittenInterleave_set_odd _ (by simp [hlen0])
                  (by simp [hsh.wnext_len]; exact hw1.2)]
            have hhdr_eq : kittenHdrWords (kittenWatchStep ks cid l0 l1) = kittenHdrWords ks := rfl
            have hcsz_eq : (kittenWatchStep ks cid l0 l1).clSz = ks.clSz := rfl
            have hrest_eq : kittenWatchRest E kPtr (kittenWatchStep ks cid l0 l1) =
                kittenWatchRest E kPtr ks := rfl
            simp only [kittenMem_eq_watch, sep_assoc, hhdr_eq, ← hstep_wh, ← hstep_wl, hcsz_eq,
              hrest_eq]
            exact hm'
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsz2 : (ks.clSz[cid.toNat]?.getD 0#32).toNat = 2 := by
                have hc : ks.clSz[cid.toNat]'(by omega) = 2#32 := by assumption
                rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hc]; rfl
              have hbf : (2147483648 : BitVec 32) = bf := by simp [bf, hsz2]
              rw [hbf]; exact hJ
          · ftactic =>
              have hsz2 : (ks.clSz[cid.toNat]?.getD 0#32).toNat ≠ 2 := by
                have hc : ks.clSz[cid.toNat]'(by omega) ≠ 2#32 := by assumption
                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                intro h; exact hc (BitVec.eq_of_toNat_eq h)
              have hbf : (0 : BitVec 32) = bf := by simp [bf, hsz2]
              rw [hbf]; exact hJ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
