/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsShiftMulHelpers
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.ClzHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit

/-!
# Shared Invariants, AST Splits, and Step Lemmas for `bv_blast_mul` (`MulHelpers`)

Invariants (`Mul{Init,Outer,Zero,Copy,Ite}Inv`), closing/step lemmas, and definitional AST
splits (`mul{Ite,Iter,Loop}Expr`, `bv_blast_mul_split_eq`) (`0` `Proof.*` imports,
`0` `public section`).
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

/-! ## 1. Closing Helpers for `bv_blast_mul` -/

public theorem mul_bad_close {h : BitVec 64} {aOff bOff w : BitVec 32}
    {hdr0 : BVHdrState} {g0 : Aig} {aw0 : List (BitVec 64)} {ht0 lp0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (haig0 : AigInv hdr0 g0 aw0 ht0)
    (hbad : hdr0.oom ≠ 0#32 ∨ sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff w = false)
    (hm : (bvHdrMem h { hdr0 with oom := 1#32 } ⋆ array64 hdr0.aig_ptr aw0 ⋆
      array (t := i32) hdr0.ht_ptr ht0 ⋆ array (t := i32) hdr0.lits_ptr lp0 ⋆ R) m0)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ p < hdr0.lits_len.toNat, litsPool'.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 ∨ true = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff w = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ true = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff w = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) (va * vb)) →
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

public theorem mul_oom_close {h : BitVec 64} {aOff bOff w : BitVec 32}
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
      (hdr0.oom ≠ 0#32 ∨ true = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff w = false → hdr''.oom ≠ 0#32) →
      (hdr''.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr''.oom = 0#32 →
        hdr0.oom = 0#32 ∧ true = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff w = true ∧
        ret = hdr0.lits_len ∧ hdr''.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g'' litsPool'' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
          SliceDenotes g'' ρ (litsSlice litsPool'' ret.toNat w.toNat) (va * vb)) →
      (bvHdrMem h hdr'' ⋆ array64 hdr''.aig_ptr aigWords'' ⋆
        array (t := i32) hdr''.ht_ptr htSlots'' ⋆
        array (t := i32) hdr''.lits_ptr litsPool'' ⋆ R) m'' →
      Q (ret, ⟨⟩) m'') :
    Q (0xFFFFFFFF#32, ⟨⟩) m' :=
  hQ 0xFFFFFFFF#32 hdr' g' aw' ht' lp' m' hfr hext haig' hlen hl1 (fun _ => hl2) hpre
    (fun _ => hoom) (fun _ => rfl) (fun h0 => absurd h0 hoom) hm

public theorem mul_ok_close {h : BitVec 64} {aOff bOff w : BitVec 32}
    {hdr0 hdr' : BVHdrState} {g0 g' : Aig} {aw' : List (BitVec 64)}
    {ht' lp0 lp' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i32]}
    (hoom0 : hdr0.oom = 0#32)
    (hsla : sliceOkBool hdr0 aOff w = true) (hslb : sliceOkBool hdr0 bOff w = true)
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
    (hsem : ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice g' ρ lp' hdr0.lits_len.toNat w.toNat = va * vb)
    (hm : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m')
    (hQ : ∀ (ret : BitVec 32) (hdr'' : BVHdrState) (g'' : Aig)
      (aigWords'' : List (BitVec 64)) (htSlots'' litsPool'' : List (BitVec 32)) (m'' : Mem 64),
      hdr0.OpsFrame hdr'' → g0 ≤ g'' → AigInv hdr'' g'' aigWords'' htSlots'' →
      litsPool''.length = lp0.length → hdr0.lits_len.toNat ≤ hdr''.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr''.lits_len.toNat ≤ hdr''.lits_cap.toNat) →
      (∀ p < hdr0.lits_len.toNat, litsPool''.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 ∨ true = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff w = false → hdr''.oom ≠ 0#32) →
      (hdr''.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr''.oom = 0#32 →
        hdr0.oom = 0#32 ∧ true = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff w = true ∧
        ret = hdr0.lits_len ∧ hdr''.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g'' litsPool'' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
          SliceDenotes g'' ρ (litsSlice litsPool'' ret.toNat w.toNat) (va * vb)) →
      (bvHdrMem h hdr'' ⋆ array64 hdr''.aig_ptr aigWords'' ⋆
        array (t := i32) hdr''.ht_ptr htSlots'' ⋆
        array (t := i32) hdr''.lits_ptr litsPool'' ⋆ R) m'' →
      Q (ret, ⟨⟩) m'') :
    Q (hdr0.lits_len, ⟨⟩) m' := by
  refine hQ hdr0.lits_len hdr' g' aw' ht' lp' m' hfr hext haig' hlen hl1 (fun _ => hl2) hpre
    (fun hbad => by
      rcases hbad with h1 | h1 | h1 | h1
      · exact absurd hoom0 h1
      · cases h1
      · rw [hsla] at h1; cases h1
      · rw [hslb] at h1; cases h1)
    (fun hne => absurd hoom' hne) (fun _ => ?_) hm
  refine ⟨hoom0, rfl, hsla, hslb, rfl, hlen', hwf_out, fun ρ va vb hva hvb => ?_⟩
  rw [← hsem ρ va vb hva hvb]
  exact sliceDenotes_evalPoolSlice (by rw [hlen, hcap0]; exact hfit)

/-! ## 2. Exposed Invariant Predicates for `bv_blast_mul` (`@[expose]`) -/

/-- Invariant across bit index `j` of the initial `out[j] = bv_mk_and(y0, a[j])` loop. -/
@[expose] public def MulInitInv (aOff bOff w : BitVec 32)
    (hdr0 : BVHdrState) (g0 : Aig) (lp0 : List (BitVec 32))
    (R : Mem 64 → Prop) (y0 : BitVec 32)
    (st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32))
    (mJ : Mem 64) (hptr : BitVec 64) : Prop :=
  let (j, hdrJ, gJ, awJ, htJ, lpJ) := st
  j ≤ w.toNat ∧ hdr0.OpsFrame hdrJ ∧ g0 ≤ gJ ∧ AigInv hdrJ gJ awJ htJ ∧
  hdrJ.oom = 0#32 ∧ hdrJ.lits_len = hdr0.lits_len + w ∧ lpJ.length = lp0.length ∧
  (∀ q < hdr0.lits_len.toNat, lpJ.getD q 0#32 = lp0.getD q 0#32) ∧
  ((y0 >>> 1).toNat < gJ.A + 1 + gJ.nodes.size) ∧
  (∀ k < j,
    ((lpJ.getD (hdr0.lits_len.toNat + k) 0#32) >>> 1).toNat < gJ.A + 1 + gJ.nodes.size) ∧
  (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat) (k : Nat),
    k < j → SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
    SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
    gJ.evalLit ρ (UInt32.ofBitVec (lpJ.getD (hdr0.lits_len.toNat + k) 0#32)) =
      (va.mulRec vb 0).getLsbD k) ∧
  (bvHdrMem hptr hdrJ ⋆ array64 hdrJ.aig_ptr awJ ⋆
    array (t := i32) hdrJ.ht_ptr htJ ⋆ array (t := i32) hdr0.lits_ptr lpJ ⋆ R) mJ

/-- Outer loop invariant (`1 ≤ s ≤ w`) for `bv_blast_mul`. -/
@[expose] public def MulOuterInv (aOff bOff w : BitVec 32)
    (hdr0 : BVHdrState) (g0 : Aig) (lp0 : List (BitVec 32))
    (R : Mem 64 → Prop)
    (st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32))
    (mS : Mem 64) (hptr : BitVec 64) : Prop :=
  let (s, hdrS, gS, awS, htS, lpS) := st
  1 ≤ s ∧ s ≤ w.toNat ∧ hdr0.OpsFrame hdrS ∧ g0 ≤ gS ∧ AigInv hdrS gS awS htS ∧
  hdrS.oom = 0#32 ∧ hdrS.lits_len = hdr0.lits_len + w + w ∧ lpS.length = lp0.length ∧
  (∀ q < hdr0.lits_len.toNat, lpS.getD q 0#32 = lp0.getD q 0#32) ∧
  SliceLitsWf gS lpS hdr0.lits_len.toNat w.toNat ∧
  (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
    SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
    SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
    evalPoolSlice gS ρ lpS hdr0.lits_len.toNat w.toNat = va.mulRec vb (s - 1)) ∧
  (bvHdrMem hptr hdrS ⋆ array64 hdrS.aig_ptr awS ⋆
    array (t := i32) hdrS.ht_ptr htS ⋆ array (t := i32) hdr0.lits_ptr lpS ⋆ R) mS

/-- Zero-padding loop invariant (`0 ≤ j ≤ s`) for `shifted[0..<s] = 0u`. -/
@[expose] public def MulZeroInv (aOff bOff w : BitVec 32) (s : Nat)
    (hdr0 hdrS : BVHdrState) (g0 gS : Aig) (awS : List (BitVec 64))
    (htS lp0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (st : Nat × List (BitVec 32)) (mZ : Mem 64) (hptr : BitVec 64) : Prop :=
  let (j, lpZ) := st
  j ≤ s ∧ lpZ.length = lp0.length ∧
  (∀ q < hdr0.lits_len.toNat + w.toNat, lpZ.getD q 0#32 = lp0.getD q 0#32 ∨
    (hdr0.lits_len.toNat ≤ q ∧ q < hdr0.lits_len.toNat + w.toNat)) ∧
  (∀ q < hdr0.lits_len.toNat, lpZ.getD q 0#32 = lp0.getD q 0#32) ∧
  SliceLitsWf gS lpZ hdr0.lits_len.toNat w.toNat ∧
  (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
    SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
    SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
    evalPoolSlice gS ρ lpZ hdr0.lits_len.toNat w.toNat = va.mulRec vb (s - 1)) ∧
  (∀ k < j, lpZ.getD (hdr0.lits_len.toNat + w.toNat + k) 0#32 = 0#32) ∧
  (bvHdrMem hptr hdrS ⋆ array64 hdrS.aig_ptr awS ⋆
    array (t := i32) hdrS.ht_ptr htS ⋆ array (t := i32) hdr0.lits_ptr lpZ ⋆ R) mZ

/-- Copy-shifted loop invariant (`s ≤ j ≤ w`) for `shifted[s..<w] = a[0..<w-s]`. -/
@[expose] public def MulCopyInv (aOff bOff w : BitVec 32) (s : Nat)
    (hdr0 hdrS : BVHdrState) (g0 gS : Aig) (awS : List (BitVec 64))
    (htS lp0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (st : Nat × List (BitVec 32)) (mC : Mem 64) (hptr : BitVec 64) : Prop :=
  let (j, lpC) := st
  s ≤ j ∧ j ≤ w.toNat ∧ lpC.length = lp0.length ∧
  (∀ q < hdr0.lits_len.toNat, lpC.getD q 0#32 = lp0.getD q 0#32) ∧
  SliceLitsWf gS lpC hdr0.lits_len.toNat w.toNat ∧
  (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
    SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
    SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
    evalPoolSlice gS ρ lpC hdr0.lits_len.toNat w.toNat = va.mulRec vb (s - 1)) ∧
  (∀ k < s, lpC.getD (hdr0.lits_len.toNat + w.toNat + k) 0#32 = 0#32) ∧
  (∀ k, s ≤ k → k < j →
    lpC.getD (hdr0.lits_len.toNat + w.toNat + k) 0#32 = lp0.getD (aOff.toNat + (k - s)) 0#32) ∧
  (bvHdrMem hptr hdrS ⋆ array64 hdrS.aig_ptr awS ⋆
    array (t := i32) hdrS.ht_ptr htS ⋆ array (t := i32) hdr0.lits_ptr lpC ⋆ R) mC

/-- Inner `out[j] = bv_aig_ite(ys, added[j], out[j])` invariant for `bv_blast_mul`. -/
@[expose] public def MulIteInv (aOff bOff w : BitVec 32) (s : Nat) (ys added : BitVec 32)
    (hdr0 : BVHdrState) (g0 : Aig) (lp0 : List (BitVec 32))
    (R : Mem 64 → Prop)
    (st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32))
    (mJ : Mem 64) (hptr : BitVec 64) : Prop :=
  let (j, hdrJ, gJ, awJ, htJ, lpJ) := st
  j ≤ w.toNat ∧ hdr0.OpsFrame hdrJ ∧ g0 ≤ gJ ∧ AigInv hdrJ gJ awJ htJ ∧
  hdrJ.oom = 0#32 ∧ hdrJ.lits_len = hdr0.lits_len + w + w + w ∧ lpJ.length = lp0.length ∧
  (∀ q < hdr0.lits_len.toNat, lpJ.getD q 0#32 = lp0.getD q 0#32) ∧
  ((ys >>> 1).toNat < gJ.A + 1 + gJ.nodes.size) ∧
  SliceLitsWf gJ lpJ added.toNat w.toNat ∧
  SliceLitsWf gJ lpJ hdr0.lits_len.toNat w.toNat ∧
  (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
    SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
    SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
    evalPoolSlice gJ ρ lpJ added.toNat w.toNat = va.mulRec vb (s - 1) + (va <<< s)) ∧
  (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat) (i : Nat),
    i < w.toNat → SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
    SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
    gJ.evalLit ρ (UInt32.ofBitVec (lpJ.getD (hdr0.lits_len.toNat + i) 0#32)) =
      if i < j then (va.mulRec vb s).getLsbD i else (va.mulRec vb (s - 1)).getLsbD i) ∧
  (bvHdrMem hptr hdrJ ⋆ array64 hdrJ.aig_ptr awJ ⋆
    array (t := i32) hdrJ.ht_ptr htJ ⋆ array (t := i32) hdr0.lits_ptr lpJ ⋆ R) mJ

/-! ## 3. Step & Transition Theorems for `bv_blast_mul` -/

public theorem mul_and_step_ok {g0 g g' : Aig} {lp0 lp lp' : List (BitVec 32)}
    {aOff bOff w : BitVec 32} {out j : Nat} {y0 ret : BitVec 32}
    (hlen0 : lp.length = lp0.length)
    (hpre : ∀ q < out, lp.getD q 0#32 = lp0.getD q 0#32)
    (hwf_y0 : (y0 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hwf_a : SliceLitsWf g0 lp0 aOff.toNat w.toNat)
    (hwf_b : SliceLitsWf g0 lp0 bOff.toNat w.toNat)
    (hy0_eq : y0 = lp0.getD bOff.toNat 0#32)
    (hwf_prev : ∀ k < j, ((lp.getD (out + k) 0#32) >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hev_prev : ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat) (k : Nat),
      k < j → SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      g.evalLit ρ (UInt32.ofBitVec (lp.getD (out + k) 0#32)) = (va.mulRec vb 0).getLsbD k)
    (hj : j < w.toNat) (hwr : out + j < lp.length) (hext : g ≤ g') (hle0 : g0 ≤ g)
    (ha_len : aOff.toNat + w.toNat ≤ lp0.length) (hb_len : bOff.toNat + w.toNat ≤ lp0.length)
    (hret_bd : (ret >>> 1).toNat < g'.A + 1 + g'.nodes.size)
    (hret_ev : ∀ ρ : Nat → Bool,
      g'.evalLit ρ (UInt32.ofBitVec ret) =
        (g.evalLit ρ (UInt32.ofBitVec y0) &&
          g.evalLit ρ (UInt32.ofBitVec (lp0.getD (aOff.toNat + j) 0#32))))
    (hlp' : lp' = lp.set (out + j) ret) :
    lp'.length = lp0.length ∧
    (∀ q < out, lp'.getD q 0#32 = lp0.getD q 0#32) ∧
    ((y0 >>> 1).toNat < g'.A + 1 + g'.nodes.size) ∧
    (∀ k < j + 1, ((lp'.getD (out + k) 0#32) >>> 1).toNat < g'.A + 1 + g'.nodes.size) ∧
    (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat) (k : Nat),
      k < j + 1 → SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      g'.evalLit ρ (UInt32.ofBitVec (lp'.getD (out + k) 0#32)) =
        (va.mulRec vb 0).getLsbD k) := by
  subst hlp'
  have _ := hwf_b
  have hsz : g.A + 1 + g.nodes.size ≤ g'.A + 1 + g'.nodes.size := by
    have := hext.1; have := hext.2.1; omega
  refine ⟨by simp [hlen0], fun q hq => ?_, Nat.lt_of_lt_of_le hwf_y0 hsz, fun k hk => ?_,
    fun ρ va vb k hk hva hvb => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hpre q hq
  · by_cases hkj : k = j
    · subst hkj; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hwr, Option.getD_some]
      exact hret_bd
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact Nat.lt_of_lt_of_le (hwf_prev k (by omega)) hsz
  · by_cases hkj : k = j
    · subst hkj
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hwr, Option.getD_some, hret_ev ρ,
        hy0_eq]
      have hy : g.evalLit ρ (UInt32.ofBitVec (lp0.getD bOff.toNat 0#32)) = vb.getLsbD 0 := by
        rw [Aig.evalLit_extend_node hle0 (by rw [ofBv_shr1_toNat]; exact hwf_b 0 (by omega)),
          ← Nat.add_zero bOff.toNat, ← litsSlice_getD hb_len (by omega)]
        exact hvb.2 0 (by omega)
      have ha : g.evalLit ρ (UInt32.ofBitVec (lp0.getD (aOff.toNat + k) 0#32)) =
          va.getLsbD k := by
        rw [Aig.evalLit_extend_node hle0 (by rw [ofBv_shr1_toNat]; exact hwf_a k hj),
          ← litsSlice_getD ha_len hj]
        exact hva.2 k hj
      rw [hy, ha, mulRec_zero_getLsbD va vb hj]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      rw [Aig.evalLit_extend_node hext (by rw [ofBv_shr1_toNat]; exact hwf_prev k (by omega))]
      exact hev_prev ρ va vb k (by omega) hva hvb

public theorem mulInitInv_to_eval {aOff bOff w : BitVec 32}
    {hdr0 hdrJ : BVHdrState} {g0 gJ : Aig} {awJ : List (BitVec 64)}
    {htJ lp0 lpJ : List (BitVec 32)} {R : Mem 64 → Prop} {hptr y0 : BitVec 64}
    {y0_32 : BitVec 32} {mJ : Mem 64}
    (hinv : MulInitInv aOff bOff w hdr0 g0 lp0 R y0_32
      (w.toNat, hdrJ, gJ, awJ, htJ, lpJ) mJ hptr) :
    SliceLitsWf gJ lpJ hdr0.lits_len.toNat w.toNat ∧
    (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice gJ ρ lpJ hdr0.lits_len.toNat w.toNat = va.mulRec vb 0) := by
  have _ := y0
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, hwf, hev, _⟩
  refine ⟨hwf, fun ρ va vb hva hvb => BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  rw [evalPoolSlice_getLsbD hi, hev ρ va vb i hi hva hvb]

public theorem mul_zero_step_ok {g0 gS : Aig} {lp0 lp : List (BitVec 32)}
    {aOff bOff w : BitVec 32} {out s j : Nat}
    (hlen0 : lp.length = lp0.length)
    (hpre : ∀ q < out, lp.getD q 0#32 = lp0.getD q 0#32)
    (hwf_out : SliceLitsWf gS lp out w.toNat)
    (hev_out : ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice gS ρ lp out w.toNat = va.mulRec vb (s - 1))
    (hzeros : ∀ k < j, lp.getD (out + w.toNat + k) 0#32 = 0#32)
    (hj : j < s) (hs : s ≤ w.toNat) (hwr : out + w.toNat + j < lp.length) :
    (lp.set (out + w.toNat + j) 0#32).length = lp0.length ∧
    (∀ q < out, (lp.set (out + w.toNat + j) 0#32).getD q 0#32 = lp0.getD q 0#32) ∧
    SliceLitsWf gS (lp.set (out + w.toNat + j) 0#32) out w.toNat ∧
    (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice gS ρ (lp.set (out + w.toNat + j) 0#32) out w.toNat = va.mulRec vb (s - 1)) ∧
    (∀ k < j + 1, (lp.set (out + w.toNat + j) 0#32).getD (out + w.toNat + k) 0#32 = 0#32) := by
  have _ := hs
  have hkeep : ∀ q < out + w.toNat,
      (lp.set (out + w.toNat + j) 0#32).getD q 0#32 = lp.getD q 0#32 := by
    intro q hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  refine ⟨by simp [hlen0], fun q hq => (hkeep q (by omega)).trans (hpre q hq),
    SliceLitsWf.of_agree (fun k hk => hkeep (out + k) (by omega)) hwf_out,
    fun ρ va vb hva hvb => by
      rw [evalPoolSlice_of_agree (fun k hk => hkeep (out + k) (by omega))]
      exact hev_out ρ va vb hva hvb,
    fun k hk => by
      by_cases hkj : k = j
      · subst hkj
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hwr, Option.getD_some]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
          ← List.getD_eq_getElem?_getD]
        exact hzeros k (by omega)⟩

public theorem mul_copy_step_ok {g0 gS : Aig} {lp0 lp : List (BitVec 32)}
    {aOff bOff w : BitVec 32} {out s j : Nat}
    (hlen0 : lp.length = lp0.length)
    (hpre : ∀ q < out, lp.getD q 0#32 = lp0.getD q 0#32)
    (hwf_out : SliceLitsWf gS lp out w.toNat)
    (hev_out : ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice gS ρ lp out w.toNat = va.mulRec vb (s - 1))
    (hzeros : ∀ k < s, lp.getD (out + w.toNat + k) 0#32 = 0#32)
    (hcopies : ∀ k, s ≤ k → k < j →
      lp.getD (out + w.toNat + k) 0#32 = lp0.getD (aOff.toNat + (k - s)) 0#32)
    (ha_hi : aOff.toNat + w.toNat ≤ out)
    (hs : s ≤ j) (hj : j < w.toNat) (hwr : out + w.toNat + j < lp.length) :
    let v := lp.getD (aOff.toNat + (j - s)) 0#32
    (lp.set (out + w.toNat + j) v).length = lp0.length ∧
    (∀ q < out, (lp.set (out + w.toNat + j) v).getD q 0#32 = lp0.getD q 0#32) ∧
    SliceLitsWf gS (lp.set (out + w.toNat + j) v) out w.toNat ∧
    (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice gS ρ (lp.set (out + w.toNat + j) v) out w.toNat = va.mulRec vb (s - 1)) ∧
    (∀ k < s, (lp.set (out + w.toNat + j) v).getD (out + w.toNat + k) 0#32 = 0#32) ∧
    (∀ k, s ≤ k → k < j + 1 →
      (lp.set (out + w.toNat + j) v).getD (out + w.toNat + k) 0#32 =
        lp0.getD (aOff.toNat + (k - s)) 0#32) := by
  intro v
  have hv_eq : v = lp0.getD (aOff.toNat + (j - s)) 0#32 := hpre _ (by omega)
  have hkeep : ∀ q < out + w.toNat,
      (lp.set (out + w.toNat + j) v).getD q 0#32 = lp.getD q 0#32 := by
    intro q hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  refine ⟨by simp [hlen0], fun q hq => (hkeep q (by omega)).trans (hpre q hq),
    SliceLitsWf.of_agree (fun k hk => hkeep (out + k) (by omega)) hwf_out,
    fun ρ va vb hva hvb => by
      rw [evalPoolSlice_of_agree (fun k hk => hkeep (out + k) (by omega))]
      exact hev_out ρ va vb hva hvb,
    fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact hzeros k hk,
    fun k hsk hkj => by
      by_cases hk : k = j
      · subst hk; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hwr, Option.getD_some,
          hv_eq]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
          ← List.getD_eq_getElem?_getD]
        exact hcopies k hsk (by omega)⟩

public theorem mul_shifted_wf_eval {g0 gS : Aig} {lp0 lp : List (BitVec 32)}
    {aOff w : BitVec 32} {out s : Nat}
    (hs_lt : s < w.toNat) (hle : g0 ≤ gS)
    (hwf_a : SliceLitsWf g0 lp0 aOff.toNat w.toNat)
    (_hpre : ∀ q < out, lp.getD q 0#32 = lp0.getD q 0#32)
    (_ha_hi : aOff.toNat + w.toNat ≤ out) (ha_len : aOff.toNat + w.toNat ≤ lp0.length)
    (hzeros : ∀ k < s, lp.getD (out + w.toNat + k) 0#32 = 0#32)
    (hcopies : ∀ k, s ≤ k → k < w.toNat →
      lp.getD (out + w.toNat + k) 0#32 = lp0.getD (aOff.toNat + (k - s)) 0#32) :
    SliceLitsWf gS lp (out + w.toNat) w.toNat ∧
    ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      evalPoolSlice gS ρ lp (out + w.toNat) w.toNat = va <<< s := by
  refine ⟨fun k hk => ?_, fun ρ va hva => ?_⟩
  · by_cases hks : k < s
    · rw [hzeros k hks]; exact SliceLitsWf.zero_shr1 gS
    · rw [hcopies k (by omega) hk]
      have hsz : g0.A + 1 + g0.nodes.size ≤ gS.A + 1 + gS.nodes.size := by
        have := hle.1; have := hle.2.1; omega
      exact Nat.lt_of_lt_of_le (hwf_a (k - s) (by omega)) hsz
  · rw [evalPoolSlice_shifted (pool0 := lp0) (aOff := aOff.toNat) hs_lt hzeros hcopies]
    have ha_eq : evalPoolSlice gS ρ lp0 aOff.toNat w.toNat = va := by
      have ha_ev : evalPoolSlice g0 ρ lp0 aOff.toNat w.toNat = va := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [evalPoolSlice_getLsbD hi, ← litsSlice_getD ha_len hi]
        exact hva.2 i hi
      rw [evalPoolSlice_extend hle hwf_a, ha_ev]
    rw [ha_eq]

public theorem mul_ite_step_ok {g0 g g' : Aig} {lp0 lp lp' : List (BitVec 32)}
    {aOff bOff w : BitVec 32} {out s j : Nat} {ys added ret : BitVec 32}
    (hlen0 : lp.length = lp0.length)
    (hpre : ∀ q < out, lp.getD q 0#32 = lp0.getD q 0#32)
    (hwf_ys : (ys >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hy_eq : ys = lp0.getD (bOff.toNat + s) 0#32)
    (hwf_b : SliceLitsWf g0 lp0 bOff.toNat w.toNat)
    (hwf_added : SliceLitsWf g lp added.toNat w.toNat)
    (hwf_out : SliceLitsWf g lp out w.toNat)
    (hev_added : ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice g ρ lp added.toNat w.toNat = va.mulRec vb (s - 1) + (va <<< s))
    (hbefore : ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat) (i : Nat),
      i < w.toNat → SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      g.evalLit ρ (UInt32.ofBitVec (lp.getD (out + i) 0#32)) =
        if i < j then (va.mulRec vb s).getLsbD i else (va.mulRec vb (s - 1)).getLsbD i)
    (hs1 : 1 ≤ s) (hs_lt : s < w.toNat) (hj : j < w.toNat)
    (hadded_lo : out + w.toNat ≤ added.toNat)
    (hwr : out + j < lp.length) (hb_len : bOff.toNat + w.toNat ≤ lp0.length)
    (hle0 : g0 ≤ g) (hext : g ≤ g')
    (hret_bd : (ret >>> 1).toNat < g'.A + 1 + g'.nodes.size)
    (hret_ev : ∀ ρ : Nat → Bool,
      g'.evalLit ρ (UInt32.ofBitVec ret) =
        cond (g.evalLit ρ (UInt32.ofBitVec ys))
          (g.evalLit ρ (UInt32.ofBitVec (lp.getD (added.toNat + j) 0#32)))
          (g.evalLit ρ (UInt32.ofBitVec (lp.getD (out + j) 0#32))))
    (hlp' : lp' = lp.set (out + j) ret) :
    lp'.length = lp0.length ∧
    (∀ q < out, lp'.getD q 0#32 = lp0.getD q 0#32) ∧
    ((ys >>> 1).toNat < g'.A + 1 + g'.nodes.size) ∧
    SliceLitsWf g' lp' added.toNat w.toNat ∧
    SliceLitsWf g' lp' out w.toNat ∧
    (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice g' ρ lp' added.toNat w.toNat = va.mulRec vb (s - 1) + (va <<< s)) ∧
    (∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat) (i : Nat),
      i < w.toNat → SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      g'.evalLit ρ (UInt32.ofBitVec (lp'.getD (out + i) 0#32)) =
        if i < j + 1 then (va.mulRec vb s).getLsbD i else (va.mulRec vb (s - 1)).getLsbD i) := by
  subst hlp'
  have hsz : g.A + 1 + g.nodes.size ≤ g'.A + 1 + g'.nodes.size := by
    have := hext.1; have := hext.2.1; omega
  have hkeep_hi : ∀ q, added.toNat ≤ q →
      (lp.set (out + j) ret).getD q 0#32 = lp.getD q 0#32 := by
    intro q hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  refine ⟨by simp [hlen0],
    fun q hq => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact hpre q hq,
    Nat.lt_of_lt_of_le hwf_ys hsz,
    SliceLitsWf.of_agree (fun k hk => hkeep_hi (added.toNat + k) (by omega))
      (hwf_added.extend hext),
    (hwf_out.extend hext).set_at hwr hret_bd,
    fun ρ va vb hva hvb => by
      rw [evalPoolSlice_of_agree (fun k hk => hkeep_hi (added.toNat + k) (by omega)),
        evalPoolSlice_extend hext hwf_added]
      exact hev_added ρ va vb hva hvb,
    fun ρ va vb i hi hva hvb => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left (Nat.lt_succ_self i),
      List.getD_eq_getElem?_getD, List.getElem?_set_self hwr, Option.getD_some,
      hret_ev ρ, hy_eq]
    have hys_ev : g.evalLit ρ (UInt32.ofBitVec (lp0.getD (bOff.toNat + s) 0#32)) =
        vb.getLsbD s := by
      rw [Aig.evalLit_extend_node hle0 (by rw [ofBv_shr1_toNat]; exact hwf_b s hs_lt),
        ← litsSlice_getD hb_len hs_lt]
      exact hvb.2 s hs_lt
    have hadd_i : g.evalLit ρ (UInt32.ofBitVec (lp.getD (added.toNat + i) 0#32)) =
        (va.mulRec vb (s - 1) + (va <<< s)).getLsbD i := by
      rw [← evalPoolSlice_getLsbD hj, hev_added ρ va vb hva hvb]
    have hout_i : g.evalLit ρ (UInt32.ofBitVec (lp.getD (out + i) 0#32)) =
        (va.mulRec vb (s - 1)).getLsbD i := by
      rw [hbefore ρ va vb i hi hva hvb, ite_eq_right (Nat.lt_irrefl i)]
    have hrec : va.mulRec vb s = va.mulRec vb (s - 1) +
        if vb.getLsbD s = true then va <<< s else 0 := by
      have h1 := BitVec.mulRec_succ_eq va vb (s - 1)
      rwa [show s - 1 + 1 = s from by omega] at h1
    rw [hys_ev, hadd_i, hout_i, hrec]
    cases hb : vb.getLsbD s <;> simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
      Aig.evalLit_extend_node hext (by rw [ofBv_shr1_toNat]; exact hwf_out i hi),
      hbefore ρ va vb i hi hva hvb]
    by_cases hilt : i < j
    · rw [ite_eq_left hilt, ite_eq_left (by omega)]
    · rw [ite_eq_right hilt, ite_eq_right (by omega)]

public theorem mul_skip_step_ok {g0 gS : Aig} {lp0 lpS : List (BitVec 32)}
    {aOff bOff w : BitVec 32} {out s : Nat}
    (hys0 : lpS.getD (bOff.toNat + s) 0#32 = 0#32)
    (hpre : ∀ q < out, lpS.getD q 0#32 = lp0.getD q 0#32)
    (hb_hi : bOff.toNat + w.toNat ≤ out) (hb_len : bOff.toNat + w.toNat ≤ lp0.length)
    (hs1 : 1 ≤ s) (hs_lt : s < w.toNat)
    (hev : ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice gS ρ lpS out w.toNat = va.mulRec vb (s - 1)) :
    ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
      evalPoolSlice gS ρ lpS out w.toNat = va.mulRec vb s := by
  intro ρ va vb hva hvb
  have hbit : vb.getLsbD s = false := by
    have h1 := hpre (bOff.toNat + s) (by omega)
    rw [hys0] at h1
    have hv := hvb.2 s hs_lt
    rw [litsSlice_getD hb_len hs_lt, ← h1, evalLit_ofBv_zero] at hv
    exact hv.symm
  have hrec : va.mulRec vb s = va.mulRec vb (s - 1) := by
    have h1 := BitVec.mulRec_succ_eq va vb (s - 1)
    rw [show s - 1 + 1 = s from by omega, hbit] at h1
    simpa using h1
  rw [hrec]
  exact hev ρ va vb hva hvb

public theorem mulIteInv_done {aOff bOff w : BitVec 32} {s : Nat} {ys added : BitVec 32}
    {hdr0 hdrJ : BVHdrState} {g0 gJ : Aig} {awJ : List (BitVec 64)}
    {htJ lp0 lpJ : List (BitVec 32)} {R : Mem 64 → Prop} {hptr : BitVec 64} {mJ : Mem 64}
    (hs1 : 1 ≤ s) (hs_lt : s < w.toNat) (hmJ_ptr : hdrJ.lits_ptr = hdr0.lits_ptr)
    (hinv : MulIteInv aOff bOff w s ys added hdr0 g0 lp0 R
      (w.toNat, hdrJ, gJ, awJ, htJ, lpJ) mJ hptr) :
    let hdrR := { hdrJ with lits_len := hdr0.lits_len + w + w }
    ∀ mR, (bvHdrMem hptr hdrR ⋆ array64 hdrR.aig_ptr awJ ⋆
      array (t := i32) hdrR.ht_ptr htJ ⋆ array (t := i32) hdr0.lits_ptr lpJ ⋆ R) mR →
    MulOuterInv aOff bOff w hdr0 g0 lp0 R (s + 1, hdrR, gJ, awJ, htJ, lpJ) mR hptr := by
  intro hdrR mR hmR
  have _ := hmJ_ptr
  rcases hinv with ⟨_, hfrJ, hextJ, haigJ, hoomJ, _, hlpJ_len, hpreJ, _, _, hwf_outJ, _, hbefJ, _⟩
  refine ⟨by omega, by omega, mul2_opsFrame_with_lits_len hfrJ _, hextJ,
    mul2_aigInv_with_lits_len haigJ _, hoomJ, rfl, hlpJ_len, hpreJ, hwf_outJ,
    fun ρ va vb hva hvb => BitVec.eq_of_getLsbD_eq fun i hi => ?_, hmR⟩
  rw [evalPoolSlice_getLsbD hi, hbefJ ρ va vb i hi hva hvb, ite_eq_left hi,
    Nat.add_sub_cancel]

/-! ## 4. Exposed Sub-Expressions & Definitional Split for `bv_blast_mul` -/

/-- Inner `bv_aig_ite` + `bv_lits_release(h, iterMark)` tail of a `bv_blast_mul` step. -/
@[expose] public def mulIteExpr (h : Val i64) (w out mark ys added iterMark : Val i32)
    (litsPtr : Val i64) (J_rel : Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]])
    (fun Js3 =>
      Blocks.cons
        (fun p35 =>
          m2Cmp .ult i32 (Arg.var p35.fst) (Arg.var w) fun p36 =>
          Expr.jnz (Arg.var p36)
            (m2Bin (OpCode.add i32) (Arg.var out) (Arg.var p35.fst) fun p37 =>
             m2AddrLit litsPtr p37 fun addr =>
             m2Bin (OpCode.add i32) (Arg.var added) (Arg.var p35.fst) fun p41 =>
             m2LoadLit litsPtr p41 fun ld5 =>
             m2Bin (OpCode.add i32) (Arg.var out) (Arg.var p35.fst) fun p45 =>
             m2LoadLit litsPtr p45 fun ld =>
             Expr.call (as := [i64, i32, i32, i32]) (bs := [i32]) "bv_aig_ite"
               (Arg.var h, Arg.var ys, Arg.var ld5, Arg.var ld, ()) fun p49 =>
             Expr.store (Arg.var p49.fst) (Arg.var addr)
               (m2LoadOom h fun ld =>
                m2Cmp .ne i32 (Arg.var ld) (Arg.imm 0) fun p51 =>
                Expr.jnz (Arg.var p51)
                  (Expr.call (as := [i64, i32]) (bs := []) "bv_lits_release"
                    (Arg.var h, Arg.var mark, ()) fun _ =>
                   Expr.ret (Arg.imm 4294967295, ()))
                  (m2Bin (OpCode.add i32) (Arg.var p35.fst) (Arg.imm 1) fun p =>
                   Expr.jump Js3.fst (Arg.var p, ()))))
            (Expr.call (as := [i64, i32]) (bs := []) "bv_lits_release"
              (Arg.var h, Arg.var iterMark, ()) fun _ =>
             Expr.jump J_rel (Arg.var p35.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

/-- Non-zero `ys` iteration body of `bv_blast_mul` (zero + copy + mark + add + `mulIteExpr`). -/
@[expose] public def mulIterExpr (h : Val i64) (aOff w out mark shifted s ys : Val i32)
    (litsPtr : Val i64) (J_next : Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]])
    (fun Js1 =>
      Blocks.cons
        (fun p27 =>
          m2Cmp .ult i32 (Arg.var p27.fst) (Arg.var s) fun p28 =>
          Expr.jnz (Arg.var p28)
            (m2Bin (OpCode.add i32) (Arg.var shifted) (Arg.var p27.fst) fun p =>
             m2AddrLit litsPtr p fun addr =>
             Expr.store (Arg.imm (t := i32) 0) (Arg.var addr)
               (m2Bin (OpCode.add i32) (Arg.var p27.fst) (Arg.imm 1) fun p =>
                Expr.jump Js1.fst (Arg.var p, ())))
            (Expr.group (sig := [[i32]])
              (fun Js2 =>
                Blocks.cons
                  (fun p29 =>
                    m2Cmp .ult i32 (Arg.var p29.fst) (Arg.var w) fun p30 =>
                    Expr.jnz (Arg.var p30)
                      (m2Bin (OpCode.add i32) (Arg.var shifted) (Arg.var p29.fst) fun p31 =>
                       m2AddrLit litsPtr p31 fun addr =>
                       m2Bin (OpCode.sub i32) (Arg.var p29.fst) (Arg.var s) fun p35 =>
                       m2Bin (OpCode.add i32) (Arg.var aOff) (Arg.var p35) fun p =>
                       m2LoadLit litsPtr p fun ld =>
                       Expr.store (Arg.var ld) (Arg.var addr)
                         (m2Bin (OpCode.add i32) (Arg.var p29.fst) (Arg.imm 1) fun p =>
                          Expr.jump Js2.fst (Arg.var p, ())))
                      (Expr.call (as := [i64]) (bs := [i32]) "bv_lits_mark" (Arg.var h, ())
                         fun p31 =>
                       Expr.call (as := [i64, i32, i32, i32]) (bs := [i32]) "bv_blast_add"
                         (Arg.var h, Arg.var out, Arg.var shifted, Arg.var w, ()) fun p32 =>
                       m2LoadOom h fun ld4 =>
                       m2Cmp .ne i32 (Arg.var ld4) (Arg.imm 0) fun p34 =>
                       Expr.jnz (Arg.var p34)
                         (Expr.call (as := [i64, i32]) (bs := []) "bv_lits_release"
                           (Arg.var h, Arg.var mark, ()) fun _ =>
                          Expr.ret (Arg.imm 4294967295, ()))
                         (mulIteExpr h w out mark ys p32.fst p31.fst litsPtr J_next)))
                  Blocks.nil)
              fun Js => Expr.jump Js.fst (Arg.var p27.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

/-- Outer `1 ≤ s < w` shift-and-add loop and final `bv_lits_release` of `bv_blast_mul`. -/
@[expose] public def mulLoopExpr (h : Val i64) (aOff bOff w out mark shifted : Val i32)
    (litsPtr : Val i64) (jInit : Val i32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js =>
      Blocks.cons
        (fun p20 =>
          m2Cmp .ult i32 (Arg.var p20.snd.fst) (Arg.var w) fun p21 =>
          Expr.jnz (Arg.var p21)
            (m2Bin (OpCode.add i32) (Arg.var bOff) (Arg.var p20.snd.fst) fun p22 =>
             m2LoadLit litsPtr p22 fun ld3 =>
             Expr.group (sig := [[i32]])
               (fun _ =>
                 Blocks.cons
                   (fun p =>
                     m2Bin (OpCode.add i32) (Arg.var p20.snd.fst) (Arg.imm 1) fun p26 =>
                     Expr.jump Js.fst (Arg.var p.fst, Arg.var p26, ()))
                   Blocks.nil)
               fun Js =>
               m2Cmp .ne i32 (Arg.var ld3) (Arg.imm 0) fun p26 =>
               Expr.jnz (Arg.var p26)
                 (mulIterExpr h aOff w out mark shifted p20.snd.fst ld3 litsPtr Js.fst)
                 (Expr.jump Js.fst (Arg.var p20.fst, ())))
            (Expr.call (as := [i64, i32]) (bs := []) "bv_lits_release"
              (Arg.var h, Arg.var mark, ()) fun _ =>
             Expr.ret (Arg.var out, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var jInit, Arg.imm 1, ())

public theorem bv_blast_mul_split_eq (h : Val i64) (aOff bOff w : Val i32) :
    bv_blast_mul_body (V := Val) (L := Cont) (h, aOff, bOff, w, ()) =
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
             (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool])
               "bv_slice_ok" (Arg.var h, Arg.var bOff, Arg.var w, ()) fun p4 =>
              Expr.jnz (Arg.var p4.fst)
                (Expr.call (as := [i64, i32]) (bs := [i32])
                  "bv_lits_alloc" (Arg.var h, Arg.var w, ()) fun p5 =>
                 m2LoadOom h fun ld =>
                 m2Cmp .ne i32 (Arg.var ld) (Arg.imm 0) fun p7 =>
                 Expr.jnz (Arg.var p7) (Expr.ret (Arg.imm 4294967295, ()))
                   (m2Cmp .eq i32 (Arg.var w) (Arg.imm 0) fun p8 =>
                    Expr.jnz (Arg.var p8) (Expr.ret (Arg.var p5.fst, ()))
                      (m2Add64 (Arg.var h) (Arg.imm 56) fun p9 =>
                       Expr.load i64 (Arg.var p9) fun ld =>
                       m2LoadLit ld bOff fun ld1 =>
                       Expr.group (sig := [[i32]])
                         (fun Js =>
                           Blocks.cons
                             (fun p13 =>
                               m2Cmp .ult i32 (Arg.var p13.fst) (Arg.var w) fun p14 =>
                               Expr.jnz (Arg.var p14)
                                 (m2Bin (OpCode.add i32) (Arg.var p5.fst) (Arg.var p13.fst)
                                    fun p15 =>
                                  m2AddrLit ld p15 fun addr =>
                                  m2Bin (OpCode.add i32) (Arg.var aOff) (Arg.var p13.fst) fun p =>
                                  m2LoadLit ld p fun ld2 =>
                                  Expr.call (as := [i64, i32, i32]) (bs := [i32]) "bv_mk_and"
                                    (Arg.var h, Arg.var ld1, Arg.var ld2, ()) fun p23 =>
                                  Expr.store (Arg.var p23.fst) (Arg.var addr)
                                    (m2LoadOom h fun ld =>
                                     m2Cmp .ne i32 (Arg.var ld) (Arg.imm 0) fun p =>
                                     Expr.jnz (Arg.var p)
                                       (Expr.ret (Arg.imm 4294967295, ()))
                                       (m2Bin (OpCode.add i32) (Arg.var p13.fst) (Arg.imm 1)
                                          fun p =>
                                        Expr.jump Js.fst (Arg.var p, ()))))
                                 (m2Cmp .eq i32 (Arg.var w) (Arg.imm 1) fun p15 =>
                                  Expr.jnz (Arg.var p15) (Expr.ret (Arg.var p5.fst, ()))
                                    (Expr.call (as := [i64]) (bs := [i32]) "bv_lits_mark"
                                       (Arg.var h, ()) fun p16 =>
                                     Expr.call (as := [i64, i32]) (bs := [i32]) "bv_lits_alloc"
                                       (Arg.var h, Arg.var w, ()) fun p17 =>
                                     m2LoadOom h fun ld2 =>
                                     m2Cmp .ne i32 (Arg.var ld2) (Arg.imm 0) fun p19 =>
                                     Expr.jnz (Arg.var p19)
                                       (Expr.call (as := [i64, i32]) (bs := [])
                                          "bv_lits_release" (Arg.var h, Arg.var p16.fst, ())
                                          fun _ =>
                                        Expr.ret (Arg.imm 4294967295, ()))
                                       (mulLoopExpr h aOff bOff w p5.fst p16.fst p17.fst ld
                                          p13.fst))))
                             Blocks.nil)
                         fun Js => Expr.jump Js.fst (Arg.imm 0, ()))))
                (Expr.jump Js.fst ()))
             (Expr.jump Js.fst ())) := by
  dsimp only [bv_blast_mul_body, mulLoopExpr, mulIterExpr, mulIteExpr, m2Cmp, m2Bin, m2Add64,
    m2Zext, m2LoadLit, m2AddrLit, m2LoadOom]

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
