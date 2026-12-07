/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_hash_pair
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_mk_and` (`Proofs.Aig.bv_mk_and`)

Requires zero `Cache.WF` invariant on `htSlots`: relies solely on dynamic verification
`A < idx && idx < len && aig[idx] == key`, `packAigGate_inj`, and `Aig.pushNode_{wf,extends}`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Aig
open LeanQbe.T.Examples.Bitblast.Ref

attribute [local framecalc] bvHdrMem_eq_bytes

private theorem packAigGate_zext_shl32 (l r : BitVec 32) :
    l.setWidth 64 ||| (r.setWidth 64 <<< 32) =
      packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r) := rfl

private theorem bv32_shl1_shr1_toNat {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    ((x <<< 1) >>> 1).toNat = x.toNat := by
  rw [bv_c0_toNat_ushiftRight_nat, bv_c0_toNat_shiftLeft_nat, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem u32_ofBv_shl1 {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    UInt32.ofBitVec (x <<< 1) = UInt32.ofNat (2 * x.toNat) := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  change (x <<< 1).toNat = (UInt32.ofNat (2 * x.toNat)).toNat
  rw [UInt32.toNat_ofNat', bv_c0_toNat_shiftLeft_nat, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem evalLit_two_mul_node (g : Aig) (ρ : Nat → Bool) {idx : BitVec 32}
    (hidx : idx.toNat < 2 ^ 31) :
    g.evalLit ρ (UInt32.ofBitVec (idx <<< 1)) = g.evalNode ρ idx.toNat := by
  unfold Aig.evalLit
  have hlsr : ((UInt32.ofBitVec (idx <<< 1)) >>> 1).toNat = idx.toNat := by
    rw [u32_ofBv_shr1_toNat, bv32_shl1_shr1_toNat hidx]
  have hand : (UInt32.ofBitVec (idx <<< 1) &&& 1) = 0 := by
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    change ((idx <<< 1) &&& 1#32).toNat = 0
    rw [bv_c0_toNat_and_one_32, bv_c0_toNat_shiftLeft_nat, Nat.pow_one,
      Nat.mod_eq_of_lt (show idx.toNat * 2 < 2 ^ 32 by omega)]
    omega
  rw [hlsr, hand]
  simp

private theorem evalLit_hit_gate {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {idx l r : BitVec 32}
    {i : Nat} (hi : i < g.nodes.size) (hidx : idx.toNat = g.A + 1 + i)
    (hbd : idx.toNat < 2 ^ 31)
    (hl : g.nodes[i].1 = UInt32.ofBitVec l) (hr : g.nodes[i].2 = UInt32.ofBitVec r) :
    g.evalLit ρ (UInt32.ofBitVec (idx <<< 1)) =
      (g.evalLit ρ (UInt32.ofBitVec l) && g.evalLit ρ (UInt32.ofBitVec r)) := by
  rw [evalLit_two_mul_node g ρ hbd, hidx, Aig.evalNode_gate hwf ρ hi, hl, hr]

private theorem aigInv_pushNode {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)}
    {htSlots : List (BitVec 32)} (hinv : AigInv hdr g aigWords htSlots)
    {l r : BitVec 32} (wslot : BitVec 32)
    (hl : (l >>> 1).toNat < hdr.aig_len.toNat) (hr : (r >>> 1).toNat < hdr.aig_len.toNat)
    (hcap : hdr.aig_len.toNat < hdr.aig_cap.toNat)
    (hmax : g.nodes.size < bvMaxGates) :
    let len := hdr.aig_len
    let key := packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r)
    let res := g.pushNode (UInt32.ofBitVec l) (UInt32.ofBitVec r)
    AigInv { hdr with aig_len := len + 1#32 } res.1 (aigWords.set len.toNat key)
      (htSlots.set wslot.toNat len) := by
  intro len key res
  have hlen_eq : len.toNat = g.A + 1 + g.nodes.size := hinv.aig_len_eq
  have hcap_lt : aigWords.length < bvDimacsBound := hinv.aig_cap_lt
  have hl' : ((UInt32.ofBitVec l) >>> 1).toNat < g.A + 1 + g.nodes.size := by
    rw [u32_ofBv_shr1_toNat, ← hlen_eq]; exact hl
  have hr' : ((UInt32.ofBitVec r) >>> 1).toNat < g.A + 1 + g.nodes.size := by
    rw [u32_ofBv_shr1_toNat, ← hlen_eq]; exact hr
  have hlen_lt_cap : len.toNat < aigWords.length := hinv.aig_cap_eq ▸ hcap
  have hdim : bvDimacsBound = 268435456 := rfl
  have hlen_plus1_lt32 : len.toNat + 1 < 2 ^ 32 := by omega
  refine ⟨Aig.pushNode_wf hinv.wf hl' hr', hinv.num_atoms_eq, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp [res, Aig.pushNode, hlen_eq, BitVec.toNat_add]
    omega
  · simp [res, Aig.pushNode, List.length_set]
    omega
  · simpa [List.length_set] using hinv.aig_cap_eq
  · simpa [List.length_set] using hinv.aig_cap_lt
  · simp [res, Aig.pushNode]
    omega
  · refine ⟨by simp [res, Aig.pushNode, List.length_set]; omega, fun i hi => ?_⟩
    simp only [res, Aig.pushNode, Array.size_push] at hi
    simp only [res, Aig.pushNode, Array.getElem_push]
    by_cases hlt : i < g.nodes.size
    · have hne : len.toNat ≠ g.A + 1 + i := by omega
      simp only [hlt, ↓reduceDIte]
      rw [List.getElem_set_ne hne]
      exact hinv.words_match.gate_eq i hlt
    · have heq : i = g.nodes.size := by omega
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceDIte, ← hlen_eq]
      rw [List.getElem_set_self (by simpa [List.length_set] using hlen_lt_cap)]
  · simpa [List.length_set] using hinv.ht_len
  · simpa [List.length_set] using hinv.ht_mask_lt
  · simpa [List.length_set] using hinv.ht_pos
  · simpa [List.length_set] using hinv.ht_bound

private theorem bv_mk_and_push_post {Q : Post [i32]} {h : Val i64} {lhs rhs l r wslot : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots)
    (hl_lt : (l >>> 1).toNat < hdr.aig_len.toNat)
    (hr_lt : (r >>> 1).toNat < hdr.aig_len.toNat)
    (heval_lr : ∀ ρ : Nat → Bool,
      (g.evalLit ρ (UInt32.ofBitVec l) && g.evalLit ρ (UInt32.ofBitVec r)) =
        (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
    (hoom0 : hdr.oom = 0#32) (hcap_ok : hdr.aig_len.toNat < hdr.aig_cap.toNat)
    (hlen_dim : hdr.aig_len.toNat < bvDimacsBound) (hng_max : g.nodes.size < bvMaxGates)
    (hm : (bvHdrMem h { hdr with aig_len := hdr.aig_len + 1#32 } ⋆
      array64 hdr.aig_ptr (aigWords.set hdr.aig_len.toNat
        (packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r))) ⋆
      array (t := i32) hdr.ht_ptr (htSlots.set wslot.toNat hdr.aig_len) ⋆ R) m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 1 →
      AigInv hdr' g' aigWords' htSlots' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ : Nat → Bool,
        g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
      Q (ret, ()) m') :
    Q (hdr.aig_len <<< 1, ()) m := by
  have hdim_val : bvDimacsBound = 268435456 := rfl
  have hlen_plus1_lt32 : hdr.aig_len.toNat + 1 < 2 ^ 32 := by
    rw [hdim_val] at hlen_dim; omega
  have hlen_lt_31 : hdr.aig_len.toNat < 2 ^ 31 := by
    rw [hdim_val] at hlen_dim; omega
  let key := packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r)
  let res := g.pushNode (UInt32.ofBitVec l) (UInt32.ofBitVec r)
  have hinv' := aigInv_pushNode hinv wslot hl_lt hr_lt hcap_ok hng_max
  refine hQ (hdr.aig_len <<< 1) { hdr with aig_len := hdr.aig_len + 1#32 } res.1
    (aigWords.set hdr.aig_len.toNat key) (htSlots.set wslot.toNat hdr.aig_len) m
    (Modifies.set_aig_len _ hdr _)
    (Aig.pushNode_extends g (UInt32.ofBitVec l) (UInt32.ofBitVec r))
    (by simp [res, Aig.pushNode]) hinv' (fun h => absurd hoom0 h)
    (fun _ _ _ => hoom0) (fun _ => ⟨?_, fun ρ => ?_⟩) ?_
  · have : (hdr.aig_len <<< 1 >>> 1).toNat = hdr.aig_len.toNat :=
      bv32_shl1_shr1_toNat hlen_lt_31
    c0_bv_omega [this, hlen_plus1_lt32]
  · have hres_eq : UInt32.ofBitVec (hdr.aig_len <<< 1) = res.2 := by
      rw [u32_ofBv_shl1 hlen_lt_31, hinv.aig_len_eq]
      rfl
    have hbound : 2 * (g.A + 1 + g.nodes.size) < 4294967296 := by
      rw [← hinv.aig_len_eq]; omega
    have hl' : ((UInt32.ofBitVec l) >>> 1).toNat < g.A + 1 + g.nodes.size := by
      rw [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]; exact hl_lt
    have hr' : ((UInt32.ofBitVec r) >>> 1).toNat < g.A + 1 + g.nodes.size := by
      rw [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]; exact hr_lt
    rw [hres_eq, Aig.pushNode_evalLit hinv.wf ρ hl' hr' hbound, heval_lr]
  · dsimp only
    exact hm

private theorem bv_mk_and_oom_post {Q : Post [i32]} {h : Val i64} {lhs rhs : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots) (hoom0 : hdr.oom = 0#32)
    (hfail : ¬(hdr.aig_len.toNat < hdr.aig_cap.toNat ∧ g.nodes.size < bvMaxGates))
    (hm : (bvHdrMem h { hdr with oom := 1#32 } ⋆
      (array64 hdr.aig_ptr aigWords ⋆ (array (t := i32) hdr.ht_ptr htSlots ⋆ R))) m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 1 →
      AigInv hdr' g' aigWords' htSlots' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ : Nat → Bool,
        g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
      Q (ret, ()) m') :
    Q (0#32, ()) m := by
  refine hQ 0#32 { hdr with oom := 1#32 } g aigWords htSlots m
    (Modifies.set_oom _ hdr 1#32)
    (Aig.extends_rfl g) (Nat.le_succ _) { hinv with } (fun h => absurd hoom0 h) ?_
    (fun h => by cases h) ?_
  · intro _ hcap_ok hmax_ok
    exfalso; apply hfail
    have := hinv.aig_len_eq
    exact ⟨by omega, by omega⟩
  · dsimp only
    exact sep_ac hm

private theorem bv_mk_and_hit_post {Q : Post [i32]} {h : Val i64} {lhs rhs l r idx : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots)
    (heval_lr : ∀ ρ : Nat → Bool,
      (g.evalLit ρ (UInt32.ofBitVec l) && g.evalLit ρ (UInt32.ofBitVec r)) =
        (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
    (hoom0 : hdr.oom = 0#32)
    (hidx_gt : hdr.num_atoms.toNat < idx.toNat) (hidx_lt : idx.toNat < hdr.aig_len.toNat)
    (hidx_lt_aw : idx.toNat < aigWords.length)
    (hkey_eq : aigWords[idx.toNat]'hidx_lt_aw =
      packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r))
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ R) m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 1 →
      AigInv hdr' g' aigWords' htSlots' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ : Nat → Bool,
        g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
      Q (ret, ()) m') :
    Q (idx <<< 1, ()) m := by
  have hi_lt : idx.toNat - (g.A + 1) < g.nodes.size := by
    have := hinv.num_atoms_eq; have := hinv.aig_len_eq; omega
  have hidx_eq : idx.toNat = g.A + 1 + (idx.toNat - (g.A + 1)) := by
    have := hinv.num_atoms_eq; omega
  have hgate := hinv.words_match.gate_eq _ hi_lt
  simp only [← hidx_eq] at hgate
  rw [hgate] at hkey_eq
  have ⟨hl_eq, hr_eq⟩ := packAigGate_inj hkey_eq
  have hidx_31 : idx.toNat < 2 ^ 31 := by
    have := hinv.aig_cap_lt; unfold bvDimacsBound at this; omega
  refine hQ (idx <<< 1) hdr g aigWords htSlots m
    (Modifies.refl _ hdr) (Aig.extends_rfl g) (Nat.le_succ _) hinv
    (fun h => absurd hoom0 h) (fun _ _ _ => hoom0) (fun _ => ⟨?_, fun ρ => ?_⟩) hm
  · have hshr := bv32_shl1_shr1_toNat hidx_31
    c0_bv_omega [hshr, hidx_lt]
  · rw [evalLit_hit_gate hinv.wf ρ hi_lt hidx_eq hidx_31 hl_eq hr_eq, heval_lr]

/-- WP soundness proof for `bv_mk_and` against `bvMkAndSpec`. -/
public theorem bv_mk_and_wp (Γ : Env)
    (hHash : Γ.Has "bv_hash_pair" bvHashPairSpec) :
    ∀ xs m Q X, bvMkAndSpec xs m Q X → Func.wp Γ bv_mk_and_body xs m Q X := by
  rintro ⟨h, lhs, rhs, ⟨⟩⟩ m Q X
    ⟨hdr, g, aigWords, htSlots, R, hinv, hbd_in, hm, hQ⟩
  have haig_cap_eq := hinv.aig_cap_eq
  have haig_len_le_cap := hinv.aig_len_le_cap
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hoom_ne : hdr.oom ≠ 0#32 := by bv_omega
        exact hQ 0#32 hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g)
          (Nat.le_succ _) hinv (fun _ => hoom_ne)
          (fun h0 => absurd h0 hoom_ne) (fun h0 => absurd h0 hoom_ne) hm
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by bv_omega
        have hl0 : lhs = 0#32 := by bv_omega
        subst hl0
        have hlen_pos : 0 < hdr.aig_len.toNat := by have := hinv.aig_len_eq; omega
        exact hQ 0#32 hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g)
          (Nat.le_succ _) hinv (fun h => absurd hoom0 h) (fun _ _ _ => hoom0)
          (fun _ => ⟨by simpa using hlen_pos, fun ρ => by simp⟩) hm
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by bv_omega
        have hr0 : rhs = 0#32 := by bv_omega
        subst hr0
        have hlen_pos : 0 < hdr.aig_len.toNat := by have := hinv.aig_len_eq; omega
        exact hQ 0#32 hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g)
          (Nat.le_succ _) hinv (fun h => absurd hoom0 h) (fun _ _ _ => hoom0)
          (fun _ => ⟨by simpa using hlen_pos, fun ρ => by simp⟩) hm
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by bv_omega
        have ⟨_, hr_bd⟩ := hbd_in hoom0
        have hl1 : lhs = 1#32 := by bv_omega
        subst hl1
        exact hQ rhs hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g)
          (Nat.le_succ _) hinv (fun h => absurd hoom0 h) (fun _ _ _ => hoom0)
          (fun _ => ⟨hr_bd, fun ρ => by simp⟩) hm
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by bv_omega
        have ⟨hl_bd, _⟩ := hbd_in hoom0
        have hr1 : rhs = 1#32 := by bv_omega
        subst hr1
        exact hQ lhs hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g)
          (Nat.le_succ _) hinv (fun h => absurd hoom0 h) (fun _ _ _ => hoom0)
          (fun _ => ⟨hl_bd, fun ρ => by simp⟩) hm
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by bv_omega
        have ⟨hl_bd, _⟩ := hbd_in hoom0
        have hlr : lhs = rhs := by bv_omega
        subst hlr
        exact hQ lhs hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g)
          (Nat.le_succ _) hinv (fun h => absurd hoom0 h) (fun _ _ _ => hoom0)
          (fun _ => ⟨hl_bd, fun ρ => by simp⟩) hm
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by bv_omega
        have hcomp : lhs = rhs ^^^ 1#32 := by bv_omega
        subst hcomp
        have hlen_pos : 0 < hdr.aig_len.toNat := by have := hinv.aig_len_eq; omega
        refine hQ 0#32 hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g)
          (Nat.le_succ _) hinv (fun h => absurd hoom0 h) (fun _ _ _ => hoom0)
          (fun _ => ⟨by simpa using hlen_pos, fun ρ => ?_⟩) hm
        rw [evalLit_ofBv_xor1]; simp
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by bv_omega
        have ⟨hl_bd, hr_bd⟩ := hbd_in hoom0
        refine wp_join_state_pure (α := BitVec 32 × BitVec 32)
          (fun lr => (lr.1, lr.2, ()))
          (fun lr => (lr.1 >>> 1).toNat < hdr.aig_len.toNat ∧
            (lr.2 >>> 1).toNat < hdr.aig_len.toNat ∧
            ∀ ρ, (g.evalLit ρ (UInt32.ofBitVec lr.1) && g.evalLit ρ (UInt32.ofBitVec lr.2)) =
              (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
          ?_ ?_
        · intro J ⟨l, r⟩ ⟨hl_lt, hr_lt, heval_lr⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                have ha_lt_len : ¬ hdr.aig_len.toNat ≤ hdr.num_atoms.toNat := by
                  have h1 := hinv.num_atoms_eq; have h2 := hinv.aig_len_eq; omega
                refine wp_join0 (fun _ => False) (fun _ _ h => h.elim) (fun J' hJ' => ?_)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    clear hJ'
                    c0_hcall hHash
                    intro h0_hash
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hmask_h0 : (h0_hash &&& hdr.ht_mask).toNat < htSlots.length :=
                          hinv.ht_mask_lt h0_hash
                        refine wp_while_break_state
                          (β := BitVec 32 × BitVec 32 × BitVec 32)
                          (α := BitVec 32 × BitVec 32)
                          (fun b => (b.1, b.2.1, b.2.2, ()))
                          (fun b ml => ml = m ∧ b.2.1.toNat < htSlots.length)
                          (fun s => (s.1, s.2, ()))
                          (fun s => 64 - s.2.toNat)
                          (fun s ml => ml = m ∧ s.1.toNat < htSlots.length ∧ s.2.toNat ≤ 64)
                          ?_ ?_ ?_
                        · intro B ⟨slot, wslot, probe⟩ m_after ⟨hm_after, hwslot⟩
                          dsimp only at hwslot
                          subst m_after
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hlen_gt : hdr.num_atoms.toNat + 1 ≤ hdr.aig_len.toNat := by
                                have := hinv.num_atoms_eq; have := hinv.aig_len_eq; omega
                              have hna1_eq : (hdr.num_atoms + 1#32).toNat = g.A + 1 := by
                                have := hinv.num_atoms_eq; have := hinv.aig_len_eq
                                c0_bv_omega [this]
                              have hng_eq :
                                  (hdr.aig_len - (hdr.num_atoms + 1#32)).toNat =
                                    g.nodes.size := by
                                have := hinv.num_atoms_eq; have := hinv.aig_len_eq
                                c0_bv_omega [this, hna1_eq]
                              have hcap_lt_dim : hdr.aig_cap.toNat < bvDimacsBound :=
                                hinv.aig_cap_eq ▸ hinv.aig_cap_lt
                              have hdim_val : bvDimacsBound = 268435456 := rfl
                              refine wp_join0 (fun m_oom => m_oom = m ∧
                                ¬(hdr.aig_len.toNat < hdr.aig_cap.toNat ∧
                                  g.nodes.size < bvMaxGates)) ?_ ?_
                              · intro _ m_oom ⟨hm_oom, hfail⟩
                                subst hm_oom
                                sym =>
                                  fsteps
                                  ftactic =>
                                    exact bv_mk_and_oom_post hinv hoom0 hfail (by framecalc) hQ
                              · intro Joom hJoom
                                have hsub_eq :
                                    (2 ^ 32 - (hdr.num_atoms.toNat + 1) % 2 ^ 32 +
                                      hdr.aig_len.toNat) % 2 ^ 32 = g.nodes.size := by
                                  have h1 : hdr.num_atoms.toNat = g.A := hinv.num_atoms_eq
                                  have h2 : hdr.aig_len.toNat = g.A + 1 + g.nodes.size :=
                                    hinv.aig_len_eq
                                  have hlt : hdr.aig_len.toNat < 2 ^ 32 := hdr.aig_len.isLt
                                  rw [h2] at hlt
                                  rw [h1, h2]
                                  rw [Nat.mod_eq_of_lt (by omega : g.A + 1 < 2 ^ 32)]
                                  have he : 2 ^ 32 - (g.A + 1) + (g.A + 1 + g.nodes.size) =
                                      g.nodes.size + 2 ^ 32 := by omega
                                  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hge :
                                          ¬ hdr.aig_len.toNat < hdr.aig_cap.toNat := by bv_omega
                                      exact ⟨rfl, fun ⟨h1, _⟩ => hge h1⟩
                                  · ftactic =>
                                      have hng_lt : ¬ g.nodes.size < bvMaxGates := by
                                        simp only [BitVec.reduceToNat] at *
                                        rw [hsub_eq] at *
                                        unfold bvMaxGates
                                        omega
                                      exact ⟨rfl, fun ⟨_, h2⟩ => hng_lt h2⟩
                                  · ftactic =>
                                      have hcap_ok :
                                          hdr.aig_len.toNat < hdr.aig_cap.toNat := by bv_omega
                                      have hlen_dim : hdr.aig_len.toNat < bvDimacsBound := by
                                        unfold bvDimacsBound; bv_omega
                                      have hng_max : g.nodes.size < bvMaxGates := by
                                        simp only [BitVec.reduceToNat] at *
                                        rw [hsub_eq] at *
                                        unfold bvMaxGates
                                        omega
                                      clear hJoom
                                      have hlen_lt_aw : hdr.aig_len.toNat < aigWords.length :=
                                        hinv.aig_cap_eq ▸ hcap_ok
                                      subst_vars
                                      try simp only [Prod.snd]
                                      rw [packAigGate_zext_shl32] at *
                                      refine bv_mk_and_push_post (wslot := wslot) hinv hl_lt hr_lt
                                        heval_lr hoom0 hcap_ok hlen_dim hng_max ?_ hQ
                                      framecalc
                        · intro B L ⟨slot, probe⟩ ml hB hL ⟨hm_eq, hslot_lt, hprobe_le⟩
                          subst ml
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hB (slot, slot, probe) m ⟨rfl, hslot_lt⟩
                            · ftactic =>
                                have hprobe_lt : probe.toNat < 64 := by bv_omega
                                refine wp_join0 (fun ml' => ml' = m) ?_ ?_
                                · intro _ ml' hml'
                                  subst ml'
                                  c0_hsteps
                                  have hslot'_lt :
                                      ((slot + (probe + 1#32)) &&& hdr.ht_mask).toNat <
                                        htSlots.length :=
                                    hinv.ht_mask_lt (slot + (probe + 1#32))
                                  exact hL ((slot + (probe + 1#32)) &&& hdr.ht_mask, probe + 1#32)
                                    m (by c0_bv_omega [hprobe_lt])
                                    ⟨rfl, hslot'_lt, by c0_bv_omega [hprobe_lt]⟩
                                · intro Jmiss hJmiss
                                  have haig_len_aw : hdr.aig_len.toNat ≤ aigWords.length := by
                                    have := hinv.aig_len_eq; omega
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hidx_gt :
                                            hdr.num_atoms.toNat < (htSlots[slot.toNat]).toNat := by
                                          assumption
                                        have hidx_lt :
                                            (htSlots[slot.toNat]).toNat < hdr.aig_len.toNat := by
                                          assumption
                                        have hidx_lt_aw :
                                            (htSlots[slot.toNat]).toNat < aigWords.length := by
                                          omega
                                        have hkey_raw :
                                            aigWords[(htSlots[slot.toNat]).toNat]'hidx_lt_aw =
                                              BitVec.setWidth 64 l |||
                                                BitVec.setWidth 64 r <<< OfNat.ofNat 32 := by
                                          assumption
                                        have hkey_eq :
                                            aigWords[(htSlots[slot.toNat]).toNat]'hidx_lt_aw =
                                              packAigGate (UInt32.ofBitVec l)
                                                (UInt32.ofBitVec r) :=
                                          hkey_raw.trans (packAigGate_zext_shl32 l r)
                                        exact bv_mk_and_hit_post hinv heval_lr hoom0 hidx_gt hidx_lt
                                          hidx_lt_aw hkey_eq hm hQ
                                    · ftactic => exact rfl
                                    · ftactic => exact rfl
                                    · ftactic => exact rfl
                            · ftactic =>
                                exact hB (slot, h0_hash &&& hdr.ht_mask, probe) m ⟨rfl, hmask_h0⟩
                        · intro B L hB hL
                          c0_hsteps
                          exact hL (h0_hash &&& hdr.ht_mask, 0#32) m
                            ⟨rfl, hmask_h0, by dsimp only; decide⟩
        · intro J hJ
          c0_hstraight; c0_hsplit
          · c0_hsteps; exact hJ (rhs, lhs) ⟨hr_bd, hl_bd, fun ρ => Bool.and_comm _ _⟩
          · c0_hsteps; exact hJ (lhs, rhs) ⟨hl_bd, hr_bd, fun _ => rfl⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
