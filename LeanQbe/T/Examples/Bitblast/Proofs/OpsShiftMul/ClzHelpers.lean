/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsShiftMulHelpers
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit

/-!
# Shared Invariants, AST Splits, and Step Lemmas for `bv_blast_clz` (`ClzHelpers`)

Pure `clzAux = BitVec.clz` lemmas, `Clz{Init,Outer,Inner}Inv`, closing/step helpers,
and shared `m2*` / `clzInnerExpr` AST splits (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

open Std.Tactic.BVDecide
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ## 1. Pure `BitVec`, `clzAux`, & `BVHdrState` Helpers -/

public theorem mul2_aig_le_self (g : Aig) : g ≤ g :=
  Aig.extends_rfl g

public theorem mul2_aigInv_with_oom {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)}
    {ht : List (BitVec 32)} (haig : AigInv hdr g aw ht) (v : BitVec 32) :
    AigInv { hdr with oom := v } g aw ht :=
  { haig with }

public theorem mul2_aigInv_with_lits_len {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)}
    {ht : List (BitVec 32)} (haig : AigInv hdr g aw ht) (v : BitVec 32) :
    AigInv { hdr with lits_len := v } g aw ht :=
  { haig with }

public theorem mul2_opsFrame_with_lits_len {h0 h1 : BVHdrState} (hfr : h0.OpsFrame h1)
    (v : BitVec 32) : h0.OpsFrame { h1 with lits_len := v } :=
  hfr.with_lits_len v

public theorem mul2_bv32_succ_add {j : Nat} (hj : j + 1 < 2 ^ 32) :
    BitVec.ofNat 32 j + (1 : BitVec 32) = BitVec.ofNat 32 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

public theorem mul2_sub_eq_toNat {a b : BitVec 32} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)

public theorem mul2_clz_bitSelect_shr1_zero (val j : BitVec 32) :
    ((val >>> j &&& 1#32) >>> 1).toNat = 0 := by
  have h1 : (val >>> j &&& 1#32).toNat ≤ 1 := by
    simp [BitVec.toNat_and, Nat.and_one_is_mod]
    omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

public theorem mul2_clz_bitSelect_wf (g : Aig) (val j : BitVec 32) :
    (((val >>> j &&& 1#32) >>> 1).toNat < g.A + 1 + g.nodes.size) := by
  rw [mul2_clz_bitSelect_shr1_zero]
  omega

public theorem clzAux_zero {w : Nat} (va : BitVec w) :
    clzAux va 0 = BitVec.ofNat w w := rfl

public theorem clzAux_succ {w k : Nat} (va : BitVec w) :
    clzAux va (k + 1) = if va.getLsbD k = true then BitVec.ofNat w (w - 1 - k) else clzAux va k :=
  rfl

private theorem clzAux_of_msb {w : Nat} (va : BitVec w) (k m : Nat) (hk : k ≤ w)
    (hm : m < k) (hmt : va.getLsbD m = true)
    (hhi : ∀ j, m < j → j < k → va.getLsbD j = false) :
    clzAux va k = BitVec.ofNat w (w - 1 - m) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [clzAux_succ]
    by_cases hmk : m = k
    · subst hmk; rw [hmt]; rfl
    · have hkf : va.getLsbD k = false := hhi k (by omega) (Nat.lt_succ_self k)
      rw [hkf]
      exact ih (by omega) (by omega) (fun j h1 h2 => hhi j h1 (by omega))

public theorem clzAux_eq_clz {w : Nat} (va : BitVec w) : clzAux va w = va.clz := by
  by_cases hw0 : w = 0
  · subst hw0; exact Subsingleton.elim _ _
  have hlt2 : w < 2 ^ w := Nat.lt_two_pow_self
  by_cases hz : va = 0#w
  · subst hz
    have h0 : ∀ k, k ≤ w → clzAux (0#w) k = BitVec.ofNat w w := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [clzAux_succ, BitVec.getLsbD_zero]; exact ih (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [h0 w (Nat.le_refl _), BitVec.toNat_ofNat, BitVec.toNat_clz,
      ite_eq_left (show (0#w : BitVec w) = 0 from rfl), Nat.mod_eq_of_lt hlt2]
  · have hpos : va.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simp [h]))
    let m := va.toNat.log2
    have hm_le : 2 ^ m ≤ va.toNat := Nat.log2_self_le hpos
    have hm_lt : va.toNat < 2 ^ (m + 1) := Nat.lt_log2_self
    have hm_w : m < w := (Nat.log2_lt hpos).mpr (by have := va.isLt; omega)
    have hmt : va.getLsbD m = true := by
      rw [BitVec.getLsbD_eq_getElem hm_w, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq]
      have hd_pos : 0 < va.toNat / 2 ^ m := Nat.div_pos hm_le (Nat.two_pow_pos m)
      have hd_lt : va.toNat / 2 ^ m < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by rw [← Nat.pow_succ']; exact hm_lt)
      have : va.toNat / 2 ^ m = 1 := by omega
      simp [this]
    have hhi : ∀ j, m < j → j < w → va.getLsbD j = false := by
      intro j hmj hjw
      rw [BitVec.getLsbD_eq_getElem hjw, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv : va.toNat / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    apply BitVec.eq_of_toNat_eq
    rw [clzAux_of_msb va w m (Nat.le_refl w) hm_w hmt hhi, BitVec.toNat_ofNat,
      BitVec.toNat_clz, ite_eq_right (show va ≠ 0 from hz), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 2. Closing Helpers for `bv_blast_clz` -/

public theorem clz_bad_close {h : BitVec 64} {aOff w : BitVec 32}
    {hdr0 : BVHdrState} {g0 : Aig} {aw0 : List (BitVec 64)} {ht0 lp0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (haig0 : AigInv hdr0 g0 aw0 ht0)
    (hbad : hdr0.oom ≠ 0#32 ∨ sliceOkBool hdr0 aOff w = false)
    (hm : (bvHdrMem h { hdr0 with oom := 1#32 } ⋆ array64 hdr0.aig_ptr aw0 ⋆
      array (t := i32) hdr0.ht_ptr ht0 ⋆ array (t := i32) hdr0.lits_ptr lp0 ⋆ R) m0)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ p < hdr0.lits_len.toNat, litsPool'.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 ∨ sliceOkBool hdr0 aOff w = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ sliceOkBool hdr0 aOff w = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) va.clz) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Q (0xFFFFFFFF#32, ⟨⟩) m0 :=
  have _ := hbad
  hQ 0xFFFFFFFF#32 { hdr0 with oom := 1#32 } g0 aw0 ht0 lp0 m0
    (ops_lits_pure_guard_oom hdr0).2.2.2 (mul2_aig_le_self g0)
    (mul2_aigInv_with_oom haig0 1#32) rfl (Nat.le_refl _) (fun hc => hc) (fun _ _ => rfl)
    (fun _ => show (1#32 : BitVec 32) ≠ 0#32 from by decide) (fun _ => rfl)
    (fun h0 => absurd h0 (show (1#32 : BitVec 32) ≠ 0#32 from by decide)) hm

public theorem clz_oom_close {h : BitVec 64} {aOff w : BitVec 32}
    {hdr0 hdr' : BVHdrState} {g0 g' : Aig} {aw' : List (BitVec 64)}
    {ht' lp0 lp' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i32]}
    (hfr : hdr0.OpsFrame hdr') (hext : g0 ≤ g') (haig' : AigInv hdr' g' aw' ht')
    (hlen : lp'.length = lp0.length)
    (hl1 : hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat)
    (hl2 : hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat)
    (hpre : ∀ p < hdr0.lits_len.toNat, lp'.getD p 0#32 = lp0.getD p 0#32)
    (hoom : hdr'.oom ≠ 0#32)
    (hm : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m')
    (hQ : ∀ (ret : BitVec 32) (hdr'' : BVHdrState) (g'' : Aig)
      (aigWords'' : List (BitVec 64)) (htSlots'' litsPool'' : List (BitVec 32)) (m'' : Mem 64),
      hdr0.OpsFrame hdr'' → g0 ≤ g'' → AigInv hdr'' g'' aigWords'' htSlots'' →
      litsPool''.length = lp0.length → hdr0.lits_len.toNat ≤ hdr''.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr''.lits_len.toNat ≤ hdr''.lits_cap.toNat) →
      (∀ p < hdr0.lits_len.toNat, litsPool''.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 ∨ sliceOkBool hdr0 aOff w = false → hdr''.oom ≠ 0#32) →
      (hdr''.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr''.oom = 0#32 →
        hdr0.oom = 0#32 ∧ sliceOkBool hdr0 aOff w = true ∧
        ret = hdr0.lits_len ∧ hdr''.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g'' litsPool'' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g'' ρ (litsSlice litsPool'' ret.toNat w.toNat) va.clz) →
      (bvHdrMem h hdr'' ⋆ array64 hdr''.aig_ptr aigWords'' ⋆
        array (t := i32) hdr''.ht_ptr htSlots'' ⋆
        array (t := i32) hdr''.lits_ptr litsPool'' ⋆ R) m'' →
      Q (ret, ⟨⟩) m'') :
    Q (0xFFFFFFFF#32, ⟨⟩) m' :=
  hQ 0xFFFFFFFF#32 hdr' g' aw' ht' lp' m' hfr hext haig' hlen hl1 (fun _ => hl2) hpre
    (fun _ => hoom) (fun _ => rfl) (fun h0 => absurd h0 hoom) hm

public theorem clz_ok_close {h : BitVec 64} {aOff w : BitVec 32}
    {hdr0 hdr' : BVHdrState} {g0 g' : Aig} {aw' : List (BitVec 64)}
    {ht' lp0 lp' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i32]}
    (hoom0 : hdr0.oom = 0#32) (hsla : sliceOkBool hdr0 aOff w = true)
    (hfr : hdr0.OpsFrame hdr') (hext : g0 ≤ g') (haig' : AigInv hdr' g' aw' ht')
    (hlen : lp'.length = lp0.length)
    (hl1 : hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat)
    (hl2 : hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat)
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (hfit : hdr0.lits_len.toNat + w.toNat ≤ hdr0.lits_cap.toNat)
    (hpre : ∀ p < hdr0.lits_len.toNat, lp'.getD p 0#32 = lp0.getD p 0#32)
    (hoom' : hdr'.oom = 0#32)
    (hlen' : hdr'.lits_len = hdr0.lits_len + w)
    (hwf_out : SliceLitsWf g' lp' hdr0.lits_len.toNat w.toNat)
    (hsem : ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      evalPoolSlice g' ρ lp' hdr0.lits_len.toNat w.toNat = va.clz)
    (hm : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m')
    (hQ : ∀ (ret : BitVec 32) (hdr'' : BVHdrState) (g'' : Aig)
      (aigWords'' : List (BitVec 64)) (htSlots'' litsPool'' : List (BitVec 32)) (m'' : Mem 64),
      hdr0.OpsFrame hdr'' → g0 ≤ g'' → AigInv hdr'' g'' aigWords'' htSlots'' →
      litsPool''.length = lp0.length → hdr0.lits_len.toNat ≤ hdr''.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr''.lits_len.toNat ≤ hdr''.lits_cap.toNat) →
      (∀ p < hdr0.lits_len.toNat, litsPool''.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 ∨ sliceOkBool hdr0 aOff w = false → hdr''.oom ≠ 0#32) →
      (hdr''.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr''.oom = 0#32 →
        hdr0.oom = 0#32 ∧ sliceOkBool hdr0 aOff w = true ∧
        ret = hdr0.lits_len ∧ hdr''.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g'' litsPool'' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g'' ρ (litsSlice litsPool'' ret.toNat w.toNat) va.clz) →
      (bvHdrMem h hdr'' ⋆ array64 hdr''.aig_ptr aigWords'' ⋆
        array (t := i32) hdr''.ht_ptr htSlots'' ⋆
        array (t := i32) hdr''.lits_ptr litsPool'' ⋆ R) m'' →
      Q (ret, ⟨⟩) m'') :
    Q (hdr0.lits_len, ⟨⟩) m' := by
  refine hQ hdr0.lits_len hdr' g' aw' ht' lp' m' hfr hext haig' hlen hl1 (fun _ => hl2) hpre
    (fun hbad => by
      rcases hbad with h1 | h1
      · exact absurd hoom0 h1
      · rw [hsla] at h1; cases h1)
    (fun hne => absurd hoom' hne) (fun _ => ?_) hm
  refine ⟨hoom0, hsla, rfl, hlen', hwf_out, fun ρ va hva => ?_⟩
  rw [← hsem ρ va hva]
  exact sliceDenotes_evalPoolSlice (by rw [hlen, hcap0]; exact hfit)

/-! ## 3. Exposed Invariant Predicates for `bv_blast_clz` (`@[expose]`) -/

/-- Initial `out[j] = (j < 32 ? (w >> j) & 1 : 0)` loop invariant for `bv_blast_clz`. -/
@[expose] public def ClzInitInv (w : BitVec 32)
    (hdr0 hdr1 : BVHdrState) (g0 : Aig) (aw0 : List (BitVec 64))
    (ht0 lp0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (st : Nat × List (BitVec 32)) (mJ : Mem 64) (hptr : BitVec 64) : Prop :=
  let (j, lpJ) := st
  j ≤ w.toNat ∧ lpJ.length = lp0.length ∧
  (∀ q < hdr0.lits_len.toNat, lpJ.getD q 0#32 = lp0.getD q 0#32) ∧
  (∀ k < j, ((lpJ.getD (hdr0.lits_len.toNat + k) 0#32) >>> 1).toNat <
    g0.A + 1 + g0.nodes.size) ∧
  (∀ (ρ : Nat → Bool) (k : Nat), k < j →
    g0.evalLit ρ (UInt32.ofBitVec (lpJ.getD (hdr0.lits_len.toNat + k) 0#32)) =
      (BitVec.ofNat w.toNat w.toNat).getLsbD k) ∧
  (bvHdrMem hptr hdr1 ⋆ array64 hdr1.aig_ptr aw0 ⋆
    array (t := i32) hdr1.ht_ptr ht0 ⋆ array (t := i32) hdr0.lits_ptr lpJ ⋆ R) mJ

/-- Outer `curr < w` scan invariant for `bv_blast_clz`. -/
@[expose] public def ClzOuterInv (aOff w : BitVec 32)
    (hdr0 : BVHdrState) (g0 : Aig) (lp0 : List (BitVec 32))
    (R : Mem 64 → Prop)
    (st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32))
    (mC : Mem 64) (hptr : BitVec 64) : Prop :=
  let (curr, hdrC, gC, awC, htC, lpC) := st
  curr ≤ w.toNat ∧ hdr0.OpsFrame hdrC ∧ g0 ≤ gC ∧ AigInv hdrC gC awC htC ∧
  hdrC.oom = 0#32 ∧ hdrC.lits_len = hdr0.lits_len + w ∧ lpC.length = lp0.length ∧
  (∀ q < hdr0.lits_len.toNat, lpC.getD q 0#32 = lp0.getD q 0#32) ∧
  SliceLitsWf gC lpC hdr0.lits_len.toNat w.toNat ∧
  (∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
    SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
    evalPoolSlice gC ρ lpC hdr0.lits_len.toNat w.toNat = clzAux va curr) ∧
  (bvHdrMem hptr hdrC ⋆ array64 hdrC.aig_ptr awC ⋆
    array (t := i32) hdrC.ht_ptr htC ⋆ array (t := i32) hdr0.lits_ptr lpC ⋆ R) mC

/-- Inner `out[j] = bv_aig_ite(xc, cbit, out[j])` loop invariant for `bv_blast_clz`. -/
@[expose] public def ClzInnerInv (aOff w : BitVec 32) (curr : Nat) (xc : BitVec 32)
    (hdr0 : BVHdrState) (g0 : Aig) (lp0 : List (BitVec 32))
    (R : Mem 64 → Prop)
    (st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32))
    (mJ : Mem 64) (hptr : BitVec 64) : Prop :=
  let (j, hdrJ, gJ, awJ, htJ, lpJ) := st
  j ≤ w.toNat ∧ hdr0.OpsFrame hdrJ ∧ g0 ≤ gJ ∧ AigInv hdrJ gJ awJ htJ ∧
  hdrJ.oom = 0#32 ∧ hdrJ.lits_len = hdr0.lits_len + w ∧ lpJ.length = lp0.length ∧
  (∀ q < hdr0.lits_len.toNat, lpJ.getD q 0#32 = lp0.getD q 0#32) ∧
  ((xc >>> 1).toNat < gJ.A + 1 + gJ.nodes.size) ∧
  SliceLitsWf gJ lpJ hdr0.lits_len.toNat w.toNat ∧
  (∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (i : Nat),
    i < w.toNat → SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
    gJ.evalLit ρ (UInt32.ofBitVec (lpJ.getD (hdr0.lits_len.toNat + i) 0#32)) =
      if i < j then (clzAux va (curr + 1)).getLsbD i else (clzAux va curr).getLsbD i) ∧
  (bvHdrMem hptr hdrJ ⋆ array64 hdrJ.aig_ptr awJ ⋆
    array (t := i32) hdrJ.ht_ptr htJ ⋆ array (t := i32) hdr0.lits_ptr lpJ ⋆ R) mJ

/-! ## 4. Step & Transition Lemmas for `bv_blast_clz` -/

public theorem clz_init_step_ok {g0 : Aig} {lp0 lp : List (BitVec 32)}
    {out j : Nat} {w v : BitVec 32}
    (hlen0 : lp.length = lp0.length)
    (hpre : ∀ q < out, lp.getD q 0#32 = lp0.getD q 0#32)
    (hwf_prev : ∀ k < j, ((lp.getD (out + k) 0#32) >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (hev_prev : ∀ (ρ : Nat → Bool) (k : Nat),
      k < j → g0.evalLit ρ (UInt32.ofBitVec (lp.getD (out + k) 0#32)) =
        (BitVec.ofNat w.toNat w.toNat).getLsbD k)
    (hj : j < w.toNat) (hj32 : (BitVec.ofNat 32 j).toNat = j)
    (hwr : out + j < lp.length)
    (hv_eq : v = if BitVec.ofNat 32 j < 32#32 then w >>> BitVec.ofNat 32 j &&& 1#32 else 0#32) :
    (lp.set (out + j) v).length = lp0.length ∧
    (∀ q < out, (lp.set (out + j) v).getD q 0#32 = lp0.getD q 0#32) ∧
    (∀ k < j + 1,
      (((lp.set (out + j) v).getD (out + k) 0#32) >>> 1).toNat < g0.A + 1 + g0.nodes.size) ∧
    (∀ (ρ : Nat → Bool) (k : Nat), k < j + 1 →
      g0.evalLit ρ (UInt32.ofBitVec ((lp.set (out + j) v).getD (out + k) 0#32)) =
        (BitVec.ofNat w.toNat w.toNat).getLsbD k) := by
  subst hv_eq
  refine ⟨by simp [hlen0],
    fun q hq => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact hpre q hq,
    fun k hk => ?_, fun ρ k hk => ?_⟩
  · by_cases hkj : k = j
    · subst hkj; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hwr, Option.getD_some]
      split
      · exact mul2_clz_bitSelect_wf g0 w (BitVec.ofNat 32 k)
      · exact SliceLitsWf.zero_shr1 g0
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact hwf_prev k (by omega)
  · by_cases hkj : k = j
    · subst hkj; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hwr, Option.getD_some]
      have hb := evalLit_bitSelect (g := g0) (ρ := ρ) (v := w) (w := w) (j := BitVec.ofNat 32 k)
        (by rw [hj32]; exact hj)
      rw [hj32] at hb
      exact hb
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact hev_prev ρ k (by omega)

public theorem clz_skip_step_ok {g0 gC : Aig} {lp0 lpC : List (BitVec 32)}
    {aOff w : BitVec 32} {out curr : Nat}
    (hxc0 : lpC.getD (aOff.toNat + curr) 0#32 = 0#32)
    (hpre : ∀ q < out, lpC.getD q 0#32 = lp0.getD q 0#32)
    (ha_hi : aOff.toNat + w.toNat ≤ out) (ha_len : aOff.toNat + w.toNat ≤ lp0.length)
    (hcurr : curr < w.toNat)
    (hev : ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      evalPoolSlice gC ρ lpC out w.toNat = clzAux va curr) :
    ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      evalPoolSlice gC ρ lpC out w.toNat = clzAux va (curr + 1) := by
  intro ρ va hva
  have hbit : va.getLsbD curr = false := by
    have h1 := hpre (aOff.toNat + curr) (by omega)
    rw [hxc0] at h1
    have hv := hva.2 curr hcurr
    rw [litsSlice_getD ha_len hcurr, ← h1, evalLit_ofBv_zero] at hv
    exact hv.symm
  rw [clzAux_succ, hbit]
  exact hev ρ va hva

public theorem clz_ite_step_ok {g0 g g' : Aig} {lp0 lp lp' : List (BitVec 32)}
    {aOff w val ret : BitVec 32} {out curr j : Nat} {xc : BitVec 32}
    (hlen0 : lp.length = lp0.length)
    (hpre : ∀ q < out, lp.getD q 0#32 = lp0.getD q 0#32)
    (hwf_xc : (xc >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hxc_eq : xc = lp0.getD (aOff.toNat + curr) 0#32)
    (hwf_a : SliceLitsWf g0 lp0 aOff.toNat w.toNat)
    (hwf_out : SliceLitsWf g lp out w.toNat)
    (hbefore : ∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (i : Nat),
      i < w.toNat → SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      g.evalLit ρ (UInt32.ofBitVec (lp.getD (out + i) 0#32)) =
        if i < j then (clzAux va (curr + 1)).getLsbD i else (clzAux va curr).getLsbD i)
    (hval_eq : val.toNat = w.toNat - 1 - curr)
    (hcurr : curr < w.toNat) (hj : j < w.toNat) (hj32 : (BitVec.ofNat 32 j).toNat = j)
    (hwr : out + j < lp.length) (ha_len : aOff.toNat + w.toNat ≤ lp0.length)
    (hle0 : g0 ≤ g) (hext : g ≤ g')
    (hret_bd : (ret >>> 1).toNat < g'.A + 1 + g'.nodes.size)
    (hret_ev : ∀ ρ : Nat → Bool,
      g'.evalLit ρ (UInt32.ofBitVec ret) =
        cond (g.evalLit ρ (UInt32.ofBitVec xc))
          (g.evalLit ρ (UInt32.ofBitVec
            (if BitVec.ofNat 32 j < 32#32 then val >>> BitVec.ofNat 32 j &&& 1#32 else 0#32)))
          (g.evalLit ρ (UInt32.ofBitVec (lp.getD (out + j) 0#32))))
    (hlp' : lp' = lp.set (out + j) ret) :
    lp'.length = lp0.length ∧
    (∀ q < out, lp'.getD q 0#32 = lp0.getD q 0#32) ∧
    ((xc >>> 1).toNat < g'.A + 1 + g'.nodes.size) ∧
    SliceLitsWf g' lp' out w.toNat ∧
    (∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (i : Nat),
      i < w.toNat → SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      g'.evalLit ρ (UInt32.ofBitVec (lp'.getD (out + i) 0#32)) =
        if i < j + 1 then (clzAux va (curr + 1)).getLsbD i else (clzAux va curr).getLsbD i) := by
  subst hlp'
  have hsz : g.A + 1 + g.nodes.size ≤ g'.A + 1 + g'.nodes.size := by
    have := hext.1; have := hext.2.1; omega
  refine ⟨by simp [hlen0],
    fun q hq => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact hpre q hq,
    Nat.lt_of_lt_of_le hwf_xc hsz,
    (hwf_out.extend hext).set_at hwr hret_bd,
    fun ρ va i hi hva => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left (Nat.lt_succ_self i),
      List.getD_eq_getElem?_getD, List.getElem?_set_self hwr, Option.getD_some,
      hret_ev ρ, hxc_eq]
    have hxc_ev : g.evalLit ρ (UInt32.ofBitVec (lp0.getD (aOff.toNat + curr) 0#32)) =
        va.getLsbD curr := by
      rw [Aig.evalLit_extend_node hle0 (by rw [ofBv_shr1_toNat]; exact hwf_a curr hcurr),
        ← litsSlice_getD ha_len hcurr]
      exact hva.2 curr hcurr
    have hcbit_ev : g.evalLit ρ (UInt32.ofBitVec
          (if BitVec.ofNat 32 i < 32#32 then val >>> BitVec.ofNat 32 i &&& 1#32 else 0#32)) =
        (BitVec.ofNat w.toNat (w.toNat - 1 - curr)).getLsbD i := by
      have hb := evalLit_bitSelect (g := g) (ρ := ρ) (v := val) (w := w) (j := BitVec.ofNat 32 i)
        (by rw [hj32]; exact hi)
      rw [hj32, hval_eq] at hb
      exact hb
    have hout_ev : g.evalLit ρ (UInt32.ofBitVec (lp.getD (out + i) 0#32)) =
        (clzAux va curr).getLsbD i := by
      rw [hbefore ρ va i hi hva, ite_eq_right (Nat.lt_irrefl i)]
    rw [hxc_ev, hcbit_ev, hout_ev, clzAux_succ]
    cases hb : va.getLsbD curr <;> simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
      Aig.evalLit_extend_node hext (by rw [ofBv_shr1_toNat]; exact hwf_out i hi),
      hbefore ρ va i hi hva]
    by_cases hilt : i < j
    · rw [ite_eq_left hilt, ite_eq_left (by omega)]
    · rw [ite_eq_right hilt, ite_eq_right (by omega)]

public theorem clzInnerInv_done {aOff w : BitVec 32} {curr : Nat} {xc : BitVec 32}
    {hdr0 hdrJ : BVHdrState} {g0 gJ : Aig} {awJ : List (BitVec 64)}
    {htJ lp0 lpJ : List (BitVec 32)} {R : Mem 64 → Prop} {hptr : BitVec 64} {mJ : Mem 64}
    (hcurr : curr < w.toNat)
    (hinv : ClzInnerInv aOff w curr xc hdr0 g0 lp0 R
      (w.toNat, hdrJ, gJ, awJ, htJ, lpJ) mJ hptr) :
    ClzOuterInv aOff w hdr0 g0 lp0 R (curr + 1, hdrJ, gJ, awJ, htJ, lpJ) mJ hptr := by
  rcases hinv with ⟨_, hfrJ, hextJ, haigJ, hoomJ, hlenJ, hlpJ_len, hpreJ, _, hwf_outJ, hbefJ, hmJ⟩
  refine ⟨by omega, hfrJ, hextJ, haigJ, hoomJ, hlenJ, hlpJ_len, hpreJ, hwf_outJ,
    fun ρ va hva => BitVec.eq_of_getLsbD_eq fun i hi => ?_, hmJ⟩
  rw [evalPoolSlice_getLsbD hi, hbefJ ρ va i hi hva, ite_eq_left hi]

/-! ## 5. Shared `m2*` Combinators & `bv_blast_clz` AST Split -/

@[expose, inline] public def m2Cmp (c : CmpOp) (ty : Ty) (x y : Arg Val ty)
    (k : Val ty.mask → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [ty, ty], code := OpCode.cmp c ty, args := (x, y, ()) } (fun p => k p.fst)

@[expose, inline] public def m2Bin (code : OpCode [i32, i32] [i32]) (x y : Arg Val i32)
    (k : Val i32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32, i32], code := code, args := (x, y, ()) } (fun p => k p.fst)

@[expose, inline] public def m2Add64 (x y : Arg Val i64)
    (k : Val i64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (x, y, ()) } (fun p => k p.fst)

@[expose, inline] public def m2Zext (x : Arg Val i32)
    (k : Val i64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (x, ()) } (fun p => k p.fst)

@[expose, inline] public def m2LoadLit (litsPtr : Val i64) (idx : Val i32)
    (k : Val i32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  m2Zext (Arg.var idx) fun p0 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p0, Arg.imm 4, ()) }
    fun p1 =>
  m2Add64 (Arg.var litsPtr) (Arg.var p1.fst) fun p2 =>
  Expr.load i32 (Arg.var p2) k

@[expose, inline] public def m2AddrLit (litsPtr : Val i64) (idx : Val i32)
    (k : Val i64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  m2Zext (Arg.var idx) fun p0 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p0, Arg.imm 4, ()) }
    fun p1 =>
  m2Add64 (Arg.var litsPtr) (Arg.var p1.fst) k

@[expose, inline] public def m2LoadOom (h : Val i64) (k : Val i32 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  m2Add64 (Arg.var h) (Arg.imm 120) fun p0 => Expr.load i32 (Arg.var p0) k

/-- Inner `j < w` `bv_aig_ite` loop of `bv_blast_clz` for non-zero `xc`. -/
@[expose] public def clzInnerExpr (h : Val i64) (w out : Val i32) (litsPtr : Val i64)
    (curr xc : Val i32) (J_next : Cont [i32]) : Expr Val Cont [i32] :=
  m2Bin (OpCode.sub i32) (Arg.var w) (Arg.imm 1) fun p18 =>
  m2Bin (OpCode.sub i32) (Arg.var p18) (Arg.var curr) fun p19 =>
  Expr.group (sig := [[i32]])
    (fun Js1 =>
      Blocks.cons
        (fun p20 =>
          m2Cmp .ult i32 (Arg.var p20.fst) (Arg.var w) fun p21 =>
          Expr.jnz (Arg.var p21)
            (Expr.group (sig := [[i32]])
              (fun _ =>
                Blocks.cons
                  (fun p22 =>
                    m2Bin (OpCode.add i32) (Arg.var out) (Arg.var p20.fst) fun p23 =>
                    m2AddrLit litsPtr p23 fun addr =>
                    m2Bin (OpCode.add i32) (Arg.var out) (Arg.var p20.fst) fun p27 =>
                    m2LoadLit litsPtr p27 fun ld =>
                    Expr.call (as := [i64, i32, i32, i32]) (bs := [i32]) "bv_aig_ite"
                      (Arg.var h, Arg.var xc, Arg.var p22.fst, Arg.var ld, ()) fun p31 =>
                    Expr.store (Arg.var p31.fst) (Arg.var addr)
                      (m2LoadOom h fun ld =>
                       m2Cmp .ne i32 (Arg.var ld) (Arg.imm 0) fun p =>
                       Expr.jnz (Arg.var p)
                         (Expr.ret (Arg.imm 4294967295, ()))
                         (m2Bin (OpCode.add i32) (Arg.var p20.fst) (Arg.imm 1) fun p =>
                          Expr.jump Js1.fst (Arg.var p, ()))))
                  Blocks.nil)
              fun Js =>
              m2Cmp .ult i32 (Arg.var p20.fst) (Arg.imm 32) fun p =>
              Expr.jnz (Arg.var p)
                (m2Bin (OpCode.lshr i32) (Arg.var p19) (Arg.var p20.fst) fun p =>
                 m2Bin (OpCode.and i32) (Arg.var p) (Arg.imm 1) fun p =>
                 Expr.jump Js.fst (Arg.var p, ()))
                (Expr.jump Js.fst (Arg.imm 0, ())))
            (Expr.jump J_next (Arg.var p20.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem bv_blast_clz_split_eq (h : Val i64) (aOff w : Val i32) :
    bv_blast_clz_body (V := Val) (L := Cont) (h, aOff, w, ()) =
      Expr.group (sig := [[]])
        (fun _Js =>
          Blocks.cons
            (fun _ =>
              m2Add64 (Arg.var h) (Arg.imm 120) fun p =>
              Expr.store (Arg.imm (t := i32) 1) (Arg.var p) (Expr.ret (Arg.imm 4294967295, ())))
            Blocks.nil)
        fun Js =>
        m2LoadOom h fun ld =>
        m2Cmp .ne i32 (Arg.var ld) (Arg.imm 0) fun p2 =>
        Expr.jnz (Arg.var p2) (Expr.jump Js.fst ())
          (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool])
            "bv_slice_ok" (Arg.var h, Arg.var aOff, Arg.var w, ()) fun p3 =>
           Expr.jnz (Arg.var p3.fst)
             (Expr.call (as := [i64, i32]) (bs := [i32])
               "bv_lits_alloc" (Arg.var h, Arg.var w, ()) fun p4 =>
              m2LoadOom h fun ld =>
              m2Cmp .ne i32 (Arg.var ld) (Arg.imm 0) fun p6 =>
              Expr.jnz (Arg.var p6) (Expr.ret (Arg.imm 4294967295, ()))
                (m2Cmp .eq i32 (Arg.var w) (Arg.imm 0) fun p7 =>
                 Expr.jnz (Arg.var p7) (Expr.ret (Arg.var p4.fst, ()))
                   (m2Add64 (Arg.var h) (Arg.imm 56) fun p8 =>
                    Expr.load i64 (Arg.var p8) fun ld =>
                    Expr.group (sig := [[i32]])
                      (fun Js =>
                        Blocks.cons
                          (fun p9 =>
                            m2Cmp .ult i32 (Arg.var p9.fst) (Arg.var w) fun p10 =>
                            Expr.jnz (Arg.var p10)
                              (Expr.group (sig := [[i32]])
                                (fun _ =>
                                  Blocks.cons
                                    (fun p =>
                                      m2Bin (OpCode.add i32) (Arg.var p4.fst) (Arg.var p9.fst)
                                        fun p11 =>
                                      m2AddrLit ld p11 fun addr =>
                                      Expr.store (Arg.var p.fst) (Arg.var addr)
                                        (m2Bin (OpCode.add i32) (Arg.var p9.fst) (Arg.imm 1)
                                           fun p =>
                                         Expr.jump Js.fst (Arg.var p, ())))
                                    Blocks.nil)
                                fun Js =>
                                m2Cmp .ult i32 (Arg.var p9.fst) (Arg.imm 32) fun p11 =>
                                Expr.jnz (Arg.var p11)
                                  (m2Bin (OpCode.lshr i32) (Arg.var w) (Arg.var p9.fst) fun p =>
                                   m2Bin (OpCode.and i32) (Arg.var p) (Arg.imm 1) fun p =>
                                   Expr.jump Js.fst (Arg.var p, ()))
                                  (Expr.jump Js.fst (Arg.imm 0, ())))
                              (Expr.group (sig := [[i32, i32]])
                                (fun Js =>
                                  Blocks.cons
                                    (fun p11 =>
                                      m2Cmp .ult i32 (Arg.var p11.snd.fst) (Arg.var w) fun p12 =>
                                      Expr.jnz (Arg.var p12)
                                        (m2Bin (OpCode.add i32) (Arg.var aOff)
                                           (Arg.var p11.snd.fst) fun p13 =>
                                         m2LoadLit ld p13 fun ld1 =>
                                         Expr.group (sig := [[i32]])
                                           (fun _ =>
                                             Blocks.cons
                                               (fun p =>
                                                 m2Bin (OpCode.add i32) (Arg.var p11.snd.fst)
                                                   (Arg.imm 1) fun p17 =>
                                                 Expr.jump Js.fst
                                                   (Arg.var p.fst, Arg.var p17, ()))
                                               Blocks.nil)
                                           fun Js =>
                                           m2Cmp .ne i32 (Arg.var ld1) (Arg.imm 0) fun p17 =>
                                           Expr.jnz (Arg.var p17)
                                             (clzInnerExpr h w p4.fst ld p11.snd.fst ld1 Js.fst)
                                             (Expr.jump Js.fst (Arg.var p11.fst, ())))
                                        (Expr.ret (Arg.var p4.fst, ())))
                                    Blocks.nil)
                                fun Js => Expr.jump Js.fst (Arg.var p9.fst, Arg.imm 0, ())))
                          Blocks.nil)
                      fun Js => Expr.jump Js.fst (Arg.imm 0, ()))))
             (Expr.jump Js.fst ())) := by
  dsimp only [bv_blast_clz_body, clzInnerExpr, m2Cmp, m2Bin, m2Add64, m2Zext, m2LoadLit,
    m2AddrLit, m2LoadOom]

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
