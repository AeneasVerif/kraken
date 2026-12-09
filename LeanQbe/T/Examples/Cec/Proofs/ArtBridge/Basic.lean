/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Model.CutArt
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_pairs
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_build_cone
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_targets
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_commit
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Arisca.Spec.Module.Base
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.Basic
public import LeanQbe.T.Examples.Arisca.Proofs.Module.Basic
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
public import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
public import LeanQbe.T.Examples.Cec.Proofs.Common.ConeGate
public import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure & Frame Helpers for `Cec.Proofs.ArtBridge` (`ArtBridge.Basic`)

Provides:
1. Pure `BitVec` / gate-word / `ConePartialMap` / `CutMapInv` / `CutMapOk` helpers.
2. Certificate-opaque ARiSCA cut-cone miter soundness (`cut_aig_arraysRep`, `cut_miter_sound`)
   via `Bitblast.Proofs.ArtSolver.Basic` (`0` `Arisca.Proof.*` / `Kissat.Proof.*` imports).
3. Duplicate-target-safe `SubstInv` / `SubstOk` updates.
4. `cecWasmMem` ↔ `WasmMemInv` framing, `dimacs_buf` cut-cone split/join, `ArAigDesc` byte
   bridges, and `CecExecInv` preservation lemmas.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Module
open LeanQbe.T.Examples.Arisca.Proofs.Module
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver

/-! ## 1. BitVec, Gate-Word, `ConePartialMap`, & `CutMapOk` Helpers -/

public theorem bv32_pack_lit_eq_mapCutLit (v lit : BitVec 32) :
    UInt32.ofBitVec ((v <<< 1#32) ||| (lit &&& 1#32)) =
      mapCutLit v.toNat (UInt32.ofBitVec lit) := by
  apply UInt32.eq_of_toBitVec_eq
  unfold mapCutLit
  have hv : (UInt32.ofNat v.toNat).toBitVec = v := by
    apply BitVec.eq_of_toNat_eq
    change v.toNat % 2 ^ 32 = v.toNat
    exact Nat.mod_eq_of_lt v.isLt
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_and, hv]
  rfl

public theorem bv64_pack_gate_eq_encodeGate64 (l0 l1 : BitVec 32) :
    (l0.zeroExtend 64 ||| (l1.zeroExtend 64 <<< 32#64)) =
      encodeGate64 (UInt32.ofBitVec l0) (UInt32.ofBitVec l1) := by
  unfold encodeGate64
  rfl

public theorem bv64_word_repack_decode (w : BitVec 64) :
    let g := decodeGate64 w
    w = BitVec.ofNat 64 g.1.toNat ||| (BitVec.ofNat 64 g.2.toNat <<< 32) := by
  dsimp only [decodeGate64]
  have hof : ∀ x : BitVec 32, BitVec.ofNat 64 (UInt32.ofBitVec x).toNat = x.setWidth 64 := by
    intro x
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rfl
  rw [hof, hof]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]

public theorem cutMapInv_init_zero {newLen newCap : Nat} {n2l l2n : List (BitVec 32)}
    (h1 : 1 ≤ newLen) (hle : newLen ≤ newCap) (hcap_lt : newCap < 2 ^ 32)
    (hclr : LocalClearInv newCap n2l) (hl2n : l2n.length = newCap) :
    CutMapInv newLen newCap 0 1 (n2l.set 0 0#32) (l2n.set 0 0#32) :=
  coneCutMap_init_zero h1 hle hcap_lt hclr hl2n

public theorem cutMapInv_insert {newLen newCap k nv : Nat} {n2l l2n : List (BitVec 32)}
    (hcm : CutMapInv newLen newCap k nv n2l l2n)
    (hnv_lt : nv < newLen) (hcap_lt : newCap < 2 ^ 32)
    {nd : BitVec 32} (hnd_pos : 0 < nd.toNat) (hnd_lt : nd.toNat < newLen)
    (hn2l : n2l[nd.toNat]? = some cecNone32) :
    CutMapInv newLen newCap (k + 1) (nv + 1)
      (n2l.set nd.toNat (BitVec.ofNat 32 nv)) (l2n.set nv nd) :=
  coneCutMap_insert hcm hnv_lt hcap_lt hnd_pos hnd_lt hn2l

public theorem n2lFun_of_some {n2l : List (BitVec 32)} {nd : Nat} {v : BitVec 32}
    (h : n2l[nd]? = some v) (hne : v ≠ cecNone32) :
    n2lFun n2l nd = some v.toNat := by
  unfold n2lFun
  rw [h]
  simp [hne]

public theorem l2nFun_of_some {l2n : List (BitVec 32)} {k : Nat} {nd : BitVec 32}
    (h : l2n[k]? = some nd) :
    l2nFun l2n k = nd.toNat := by
  unfold l2nFun
  rw [h]
  rfl

private theorem cutMapOk_bijection_of_partialMap {newLen newCap nv : Nat}
    {n2l l2n : List (BitVec 32)}
    (hcap_lt : newCap < 2 ^ 32)
    (hpm : ConePartialMap newLen newCap nv n2l l2n) :
    (∀ k, k < nv → n2lFun n2l (l2nFun l2n k) = some k) ∧
    (∀ x k, n2lFun n2l x = some k → k < nv ∧ l2nFun l2n k = x) := by
  have hnv_le := hpm.2.2.1; have hcap_le := hpm.2.2.2.1
  constructor
  · intro k hk
    obtain ⟨nd, hlk, _, hn2l⟩ := hpm.2.2.2.2.1 k hk
    rw [l2nFun_of_some hlk]
    have hkne : BitVec.ofNat 32 k ≠ cecNone32 := by
      intro heq
      have ht : (BitVec.ofNat 32 k).toNat = cecNone32.toNat := congrArg BitVec.toNat heq
      have : cecNone32.toNat = 4294967295 := rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; omega
    rw [n2lFun_of_some hn2l hkne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · intro x k hφ
    unfold n2lFun at hφ
    cases hget : n2l[x]? with
    | none => simp [hget] at hφ
    | some v =>
      rw [hget] at hφ
      by_cases hveq : v = cecNone32
      · simp [hveq] at hφ
      · simp only [beq_iff_eq, hveq, ↓reduceIte, Option.some.injEq] at hφ
        have hx_lt : x < newCap := by
          have := (List.getElem?_eq_some_iff.mp hget).1
          rwa [hpm.1] at this
        obtain ⟨k', hk', hlk', hv'⟩ := conePartialMap_lookup_lt hpm hcap_lt hx_lt hget hveq
        have hk_eq : k' = k := by
          rw [← hφ, hv', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        subst hk_eq
        exact ⟨hk', by rw [l2nFun_of_some hlk', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩

public theorem cutMapOk_base {s : CecCtxState} {newW aig : List (BitVec 64)}
    {n2l l2n : List (BitVec 32)} {ng : Aig} {nCut nv : Nat}
    (haig : NewAigInv s newW ng)
    (hcm : CutMapInv s.new_len.toNat s.new_cap.toNat nCut nv n2l l2n) :
    CutMapOk ng (cutAigOfWords nCut 0 aig) (n2lFun n2l) (l2nFun l2n) := by
  rcases hcm with ⟨hnv, hpm, hl0, hn0, _⟩
  have hbij := cutMapOk_bijection_of_partialMap s.new_cap.isLt hpm
  have hsz0 : (cutAigOfWords nCut 0 aig).nodes.size = 0 := rfl
  have hA0 : (cutAigOfWords nCut 0 aig).A = nCut := rfl
  refine ⟨haig.1, by rw [l2nFun_of_some hl0]; rfl,
    by rw [n2lFun_of_some hn0 (by decide)]; rfl,
    fun k hk => hbij.1 k (by rw [hA0, hsz0] at hk; omega),
    fun nd k hφ => by
      obtain ⟨hk, hl⟩ := hbij.2 nd k hφ
      exact ⟨by rw [hA0, hsz0]; omega, hl⟩,
    fun j hj => by rw [hsz0] at hj; omega⟩

public theorem cutMapOk_step {s : CecCtxState} {newW aig : List (BitVec 64)}
    {n2l l2n : List (BitVec 32)} {ng : Aig} {nCut i nv : Nat}
    {nd v0 v1 : BitVec 32} {gate : UInt32 × UInt32}
    (haig : NewAigInv s newW ng)
    (hnv_eq : nv = nCut + 1 + i)
    (hnv_lt : nv < s.new_len.toNat)
    (haig_len : nv < aig.length)
    (hpm : ConePartialMap s.new_len.toNat s.new_cap.toNat nv n2l l2n)
    (hcm : CutMapOk ng (cutAigOfWords nCut i aig) (n2lFun n2l) (l2nFun l2n))
    (hnd_pi : s.n_pi.toNat < nd.toNat) (hnd_lt : nd.toNat < s.new_len.toNat)
    (hnd_none : n2l[nd.toNat]? = some cecNone32)
    (hgate : ng.nodes[nd.toNat - (ng.A + 1)]? = some gate)
    (hv0 : n2l[(gate.1 >>> 1).toNat]? = some v0) (hv0_ne : v0 ≠ cecNone32)
    (hv1 : n2l[(gate.2 >>> 1).toNat]? = some v1) (hv1_ne : v1 ≠ cecNone32) :
    let loc0 := (v0 <<< 1#32) ||| (gate.1.toBitVec &&& 1#32)
    let loc1 := (v1 <<< 1#32) ||| (gate.2.toBitVec &&& 1#32)
    let w := loc0.zeroExtend 64 ||| (loc1.zeroExtend 64 <<< 32#64)
    let n2l' := n2l.set nd.toNat (BitVec.ofNat 32 nv)
    let l2n' := l2n.set nv nd
    let aig' := aig.set nv w
    ConePartialMap s.new_len.toNat s.new_cap.toNat (nv + 1) n2l' l2n' ∧
    CutMapOk ng (cutAigOfWords nCut (i + 1) aig') (n2lFun n2l') (l2nFun l2n') := by
  intro loc0 loc1 w n2l' l2n' aig'
  have hcap_lt : s.new_cap.toNat < 2 ^ 32 := s.new_cap.isLt
  have hcap_bd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat := haig.2.2.2.2.1
  have hpm' := conePartialMap_insert hpm hnv_lt hcap_lt hnd_lt hnd_none
  have hsz_i : (cutAigOfWords nCut i aig).nodes.size = i := by simp [cutAigOfWords]
  have hsz_s : (cutAigOfWords nCut (i + 1) aig').nodes.size = i + 1 := by simp [cutAigOfWords]
  have hA_s : (cutAigOfWords nCut (i + 1) aig').A = nCut := rfl
  have hl0_eq : l2nFun l2n' 0 = 0 := by
    have h0 : l2n'[0]? = l2n[0]? := List.getElem?_set_ne (by omega)
    unfold l2nFun; rw [h0]; exact hcm.zero_l2n
  have hn0_eq : n2lFun n2l' 0 = some 0 := by
    have h0 : n2l'[0]? = n2l[0]? := List.getElem?_set_ne (by omega)
    unfold n2lFun; rw [h0]; exact hcm.zero_phi
  have hphi_old : ∀ x v, n2lFun n2l x = some v → n2lFun n2l' x = some v := by
    intro x v hx
    have hx_ne : nd.toNat ≠ x := by
      intro heq
      subst heq
      unfold n2lFun at hx
      rw [hnd_none] at hx
      simp at hx
    unfold n2lFun at hx ⊢
    rw [List.getElem?_set_ne hx_ne]
    exact hx
  have hl2n_old : ∀ k, k < nv → l2nFun l2n' k = l2nFun l2n k := by
    intro k hk
    unfold l2nFun
    rw [List.getElem?_set_ne (by omega)]
  have hget_cut : ∀ (m : Nat) (j : Nat) (hj : j < m) (arr : List (BitVec 64)),
      (cutAigOfWords nCut m arr).nodes[j]'(by simp [cutAigOfWords]; exact hj) =
        decodeGate64 (arr[nCut + 1 + j]?.getD 0#64) := by
    intro m j hj arr
    simp [cutAigOfWords]
  have hbij := cutMapOk_bijection_of_partialMap hcap_lt hpm'
  refine ⟨hpm', ⟨haig.1, hl0_eq, hn0_eq,
    fun k hk => hbij.1 k (by rw [hA_s, hsz_s] at hk; omega),
    fun x k hφ => by
      obtain ⟨hk, hl⟩ := hbij.2 x k hφ
      exact ⟨by rw [hA_s, hsz_s]; omega, hl⟩,
    ?_⟩⟩
  · intro j hj
    rw [hsz_s] at hj
    by_cases hji : j < i
    · have hj_old : j < (cutAigOfWords nCut i aig).nodes.size := by rw [hsz_i]; exact hji
      have hl_eq : l2nFun l2n' (nCut + 1 + j) = l2nFun l2n (nCut + 1 + j) :=
        hl2n_old (nCut + 1 + j) (by omega)
      have hc_eq : (cutAigOfWords nCut (i + 1) aig').nodes[j]'(by rw [hsz_s]; omega) =
          (cutAigOfWords nCut i aig).nodes[j]'hj_old := by
        rw [hget_cut (i + 1) j (by omega) aig', hget_cut i j hji aig]
        simp only [aig']
        rw [List.getElem?_set_ne (by omega)]
      have hA_i : (cutAigOfWords nCut i aig).A = nCut := rfl
      obtain ⟨hnd_old, ⟨u0, hu0_lt, hφ0, hc0_nd, hc0_pol⟩, ⟨u1, hu1_lt, hφ1, hc1_nd, hc1_pol⟩⟩ :=
        hcm.gates_ok j hj_old
      refine ⟨by rw [hA_s, hl_eq]; exact hnd_old, ?_, ?_⟩
      · refine ⟨u0, by rw [hA_s]; exact hu0_lt, ?_, ?_, ?_⟩
        · simpa only [hA_s, hA_i, hl_eq] using hphi_old _ _ hφ0
        · simpa only [hc_eq] using hc0_nd
        · simpa only [hc_eq, hA_s, hA_i, hl_eq] using hc0_pol
      · refine ⟨u1, by rw [hA_s]; exact hu1_lt, ?_, ?_, ?_⟩
        · simpa only [hA_s, hA_i, hl_eq] using hphi_old _ _ hφ1
        · simpa only [hc_eq] using hc1_nd
        · simpa only [hc_eq, hA_s, hA_i, hl_eq] using hc1_pol
    · have hjeq : j = i := by omega
      subst hjeq
      have hlk_nv : l2n'[nCut + 1 + j]? = some nd := by
        rw [← hnv_eq]; exact List.getElem?_set_self (by rw [hpm.2.1]; have := hpm.2.2.2.1; omega)
      have hnd_eq : l2nFun l2n' (nCut + 1 + j) = nd.toNat := l2nFun_of_some hlk_nv
      have hngA : ng.A = s.n_pi.toNat := haig.2.1.symm
      have hngSz : ng.A + 1 + ng.nodes.size = s.new_len.toNat := haig.2.2.1.symm
      have hnd_ok : ng.A < l2nFun l2n' (nCut + 1 + j) ∧
          l2nFun l2n' (nCut + 1 + j) - (ng.A + 1) < ng.nodes.size := by
        rw [hnd_eq]; omega
      have hgate_eq : ng.nodes[l2nFun l2n' (nCut + 1 + j) - (ng.A + 1)]'hnd_ok.2 = gate := by
        have hget_eq : ng.nodes[nd.toNat - (ng.A + 1)]'(by rw [← hnd_eq]; exact hnd_ok.2) = gate :=
          Option.some.inj (by rw [← Array.getElem?_eq_getElem, hgate])
        simpa only [hnd_eq] using hget_eq
      have hcgate_eq : (cutAigOfWords nCut (j + 1) aig').nodes[j]'(by rw [hsz_s]; omega) =
          (UInt32.ofBitVec loc0, UInt32.ofBitVec loc1) := by
        rw [hget_cut (j + 1) j (by omega) aig']
        simp only [aig', ← hnv_eq]
        rw [List.getElem?_set_self haig_len, Option.getD_some]
        dsimp only [w]
        rw [bv64_pack_gate_eq_encodeGate64, decodeGate64_encodeGate64]
      have hφ0_old : n2lFun n2l (gate.1 >>> 1).toNat = some v0.toNat := n2lFun_of_some hv0 hv0_ne
      have hφ1_old : n2lFun n2l (gate.2 >>> 1).toNat = some v1.toNat := n2lFun_of_some hv1 hv1_ne
      have hg1_lt : (gate.1 >>> 1).toNat < s.new_cap.toNat := by
        have := (List.getElem?_eq_some_iff.mp hv0).1; rw [hpm.1] at this; exact this
      have hg2_lt : (gate.2 >>> 1).toNat < s.new_cap.toNat := by
        have := (List.getElem?_eq_some_iff.mp hv1).1; rw [hpm.1] at this; exact this
      have hv0_lt : v0.toNat < nv := conePartialMap_lookup_v_lt hpm hcap_lt hg1_lt hv0 hv0_ne
      have hv1_lt : v1.toNat < nv := conePartialMap_lookup_v_lt hpm hcap_lt hg2_lt hv1 hv1_ne
      have hv0_31 : v0.toNat < 2 ^ 31 := by
        have := hpm.2.2.2.1; unfold cecMaxNodesNat cecMaxOutNat at hcap_bd; omega
      have hv1_31 : v1.toNat < 2 ^ 31 := by
        have := hpm.2.2.2.1; unfold cecMaxNodesNat cecMaxOutNat at hcap_bd; omega
      have hm0 := mapCutLit_mapped (hphi_old _ _ hφ0_old) hv0_31
      have hm1 := mapCutLit_mapped (hphi_old _ _ hφ1_old) hv1_31
      have hloc0 : UInt32.ofBitVec loc0 = mapCutLit v0.toNat gate.1 :=
        bv32_pack_lit_eq_mapCutLit v0 gate.1.toBitVec
      have hloc1 : UInt32.ofBitVec loc1 = mapCutLit v1.toNat gate.2 :=
        bv32_pack_lit_eq_mapCutLit v1 gate.2.toBitVec
      obtain ⟨u0, hu0_φ, hu0_nd, hu0_pol⟩ := hm0
      obtain ⟨u1, hu1_φ, hu1_nd, hu1_pol⟩ := hm1
      have hu0_eq : u0 = v0.toNat := by
        have h1 := hphi_old _ _ hφ0_old
        rw [h1] at hu0_φ; exact Option.some.inj hu0_φ.symm
      have hu1_eq : u1 = v1.toNat := by
        have h1 := hphi_old _ _ hφ1_old
        rw [h1] at hu1_φ; exact Option.some.inj hu1_φ.symm
      subst hu0_eq; subst hu1_eq
      refine ⟨hnd_ok, ?_, ?_⟩
      · refine ⟨v0.toNat, by rw [hA_s]; omega, ?_, ?_, ?_⟩
        · simpa only [hA_s, hgate_eq] using hu0_φ
        · simpa only [hcgate_eq, hloc0] using hu0_nd
        · simpa only [hcgate_eq, hA_s, hgate_eq, hloc0] using hu0_pol
      · refine ⟨v1.toNat, by rw [hA_s]; omega, ?_, ?_, ?_⟩
        · simpa only [hA_s, hgate_eq] using hu1_φ
        · simpa only [hcgate_eq, hloc1] using hu1_nd
        · simpa only [hcgate_eq, hA_s, hgate_eq, hloc1] using hu1_pol

/-! ## 2. ARiSCA Cut-Cone Representation & Miter Soundness (`cut_miter_sound`) -/

private def bvOfBoolFn : (w : Nat) → (Nat → Bool) → BitVec w
  | 0, _ => 0#0
  | w + 1, f => BitVec.cons (f w) (bvOfBoolFn w f)

private theorem bvOfBoolFn_getLsbD (w : Nat) (f : Nat → Bool) {k : Nat} (hk : k < w) :
    (bvOfBoolFn w f).getLsbD k = f k := by
  induction w with
  | zero => omega
  | succ w ih =>
    dsimp only [bvOfBoolFn]
    rw [BitVec.getLsbD_cons]
    by_cases hkw : k = w
    · subst hkw; simp
    · simp only [hkw, ↓reduceIte]; exact ih (by omega)

private theorem cut_aux_aig_wf {ng : Aig} {nCut nCone nAux : Nat}
    {n2l l2n : List (BitVec 32)} {aig1 aig2 : List (BitVec 64)}
    (hcutOk : CutMapOk ng (cutAigOfWords nCut nCone aig1) (n2lFun n2l) (l2nFun l2n))
    (_ha1 : aig1.length = 1 + nCut + nCone)
    (hpre : aig2.take (1 + nCut + nCone) = aig1.take (1 + nCut + nCone))
    (haux : ∀ j, j < nAux →
      let g := decodeGate64 (aig2[1 + nCut + nCone + j]?.getD 0#64)
      (g.1 >>> 1).toNat < 1 + nCut + nCone + j ∧
      (g.2 >>> 1).toNat < 1 + nCut + nCone + j) :
    (cutAigOfWords nCut (nCone + nAux) aig2).Wf := by
  have hwf1 := hcutOk.cut_wf
  intro j hj
  simp only [cutAigOfWords, List.size_toArray, List.length_map, List.length_range] at hj
  have hget2 : (cutAigOfWords nCut (nCone + nAux) aig2).nodes[j]'(by
      simp [cutAigOfWords]; exact hj) =
      decodeGate64 (aig2[nCut + 1 + j]?.getD 0#64) := by
    simp [cutAigOfWords]
  rw [hget2]
  by_cases hjc : j < nCone
  · have hget1 : (cutAigOfWords nCut nCone aig1).nodes[j]'(by
        simp [cutAigOfWords]; exact hjc) =
        decodeGate64 (aig1[nCut + 1 + j]?.getD 0#64) := by
      simp [cutAigOfWords]
    have hidx_eq : aig2[nCut + 1 + j]? = aig1[nCut + 1 + j]? := by
      have hlt : nCut + 1 + j < 1 + nCut + nCone := by omega
      calc aig2[nCut + 1 + j]? = (aig2.take (1 + nCut + nCone))[nCut + 1 + j]? := by
            rw [List.getElem?_take_of_lt hlt]
        _ = (aig1.take (1 + nCut + nCone))[nCut + 1 + j]? := by rw [hpre]
        _ = aig1[nCut + 1 + j]? := List.getElem?_take_of_lt hlt
    rw [hidx_eq, ← hget1]
    exact hwf1 j (by simp [cutAigOfWords]; exact hjc)
  · have hauxj := haux (j - nCone) (by omega)
    dsimp only at hauxj
    rw [show 1 + nCut + nCone + (j - nCone) = nCut + 1 + j by omega] at hauxj
    exact hauxj

private theorem cut_aux_prefix_evalNode {ng : Aig} {nCut nCone nAux : Nat}
    {n2l l2n : List (BitVec 32)} {aig1 aig2 : List (BitVec 64)}
    (hcutOk : CutMapOk ng (cutAigOfWords nCut nCone aig1) (n2lFun n2l) (l2nFun l2n))
    (hwf2 : (cutAigOfWords nCut (nCone + nAux) aig2).Wf)
    (hpre : aig2.take (1 + nCut + nCone) = aig1.take (1 + nCut + nCone))
    (σ : Nat → Bool) :
    ∀ k, k < 1 + nCut + nCone →
      (cutAigOfWords nCut (nCone + nAux) aig2).evalNode σ k =
        (cutAigOfWords nCut nCone aig1).evalNode σ k := by
  have hwf1 := hcutOk.cut_wf
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0; rw [Aig.evalNode_zero, Aig.evalNode_zero]
    · by_cases hkpi : k ≤ nCut
      · rw [Aig.evalNode_atom _ σ (by omega) hkpi, Aig.evalNode_atom _ σ (by omega) hkpi]
      · let j := k - (nCut + 1)
        have hjc : j < nCone := by omega
        have hk_eq : nCut + 1 + j = k := by omega
        have hj1 : j < (cutAigOfWords nCut nCone aig1).nodes.size := by
          simp [cutAigOfWords]; exact hjc
        have hj2 : j < (cutAigOfWords nCut (nCone + nAux) aig2).nodes.size := by
          simp [cutAigOfWords]; omega
        have hnode1 : (cutAigOfWords nCut nCone aig1).nodes[j]'hj1 =
            decodeGate64 (aig1[nCut + 1 + j]?.getD 0#64) := by
          simp [cutAigOfWords]
        have hnode2 : (cutAigOfWords nCut (nCone + nAux) aig2).nodes[j]'hj2 =
            decodeGate64 (aig2[nCut + 1 + j]?.getD 0#64) := by
          simp [cutAigOfWords]
        have hidx_eq : aig2[nCut + 1 + j]? = aig1[nCut + 1 + j]? := by
          have hlt : nCut + 1 + j < 1 + nCut + nCone := by omega
          calc aig2[nCut + 1 + j]? = (aig2.take (1 + nCut + nCone))[nCut + 1 + j]? := by
                rw [List.getElem?_take_of_lt hlt]
            _ = (aig1.take (1 + nCut + nCone))[nCut + 1 + j]? := by rw [hpre]
            _ = aig1[nCut + 1 + j]? := List.getElem?_take_of_lt hlt
        have hndEq : (cutAigOfWords nCut (nCone + nAux) aig2).nodes[j]'hj2 =
            (cutAigOfWords nCut nCone aig1).nodes[j]'hj1 := by
          rw [hnode2, hnode1, hidx_eq]
        have hev1 : (cutAigOfWords nCut nCone aig1).evalNode σ k =
            ((cutAigOfWords nCut nCone aig1).evalLit σ
              ((cutAigOfWords nCut nCone aig1).nodes[j]'hj1).1 &&
             (cutAigOfWords nCut nCone aig1).evalLit σ
              ((cutAigOfWords nCut nCone aig1).nodes[j]'hj1).2) := by
          rw [← hk_eq]; exact Aig.evalNode_gate hwf1 σ hj1
        have hev2 : (cutAigOfWords nCut (nCone + nAux) aig2).evalNode σ k =
            ((cutAigOfWords nCut (nCone + nAux) aig2).evalLit σ
              ((cutAigOfWords nCut (nCone + nAux) aig2).nodes[j]'hj2).1 &&
             (cutAigOfWords nCut (nCone + nAux) aig2).evalLit σ
              ((cutAigOfWords nCut (nCone + nAux) aig2).nodes[j]'hj2).2) := by
          rw [← hk_eq]; exact Aig.evalNode_gate hwf2 σ hj2
        have hwfj := hwf1 j hj1
        have hA1 : (cutAigOfWords nCut nCone aig1).A = nCut := rfl
        rw [hA1] at hwfj
        have hk0 : ((cutAigOfWords nCut nCone aig1).nodes[j].1 >>> 1).toNat < 1 + nCut + nCone := by
          have := hwfj.1; omega
        have hk1 : ((cutAigOfWords nCut nCone aig1).nodes[j].2 >>> 1).toNat < 1 + nCut + nCone := by
          have := hwfj.2; omega
        have hlt0 : ((cutAigOfWords nCut nCone aig1).nodes[j].1 >>> 1).toNat < k := by
          have := hwfj.1; omega
        have hlt1 : ((cutAigOfWords nCut nCone aig1).nodes[j].2 >>> 1).toNat < k := by
          have := hwfj.2; omega
        rw [hev2, hev1, hndEq]
        unfold Aig.evalLit
        rw [ih _ hlt0 hk0, ih _ hlt1 hk1]

/-- The extended cut+cone+aux `aig2` and `olit` arrays satisfy ARiSCA's `AigArraysRep`. -/
public theorem cut_aux_aig_arraysRep {nCut nCone nAux : Nat}
    {olit : List (BitVec 32)} {aig2 : List (BitVec 64)}
    (haL : aig2.length = 1 + nCut + nCone + nAux) :
    AigArraysRep
      (ariscaAigOfBitblast (cutAigOfWords nCut (nCone + nAux) aig2) (olit.map UInt32.ofBitVec))
      aig2 olit := by
  let gext := cutAigOfWords nCut (nCone + nAux) aig2
  let outs := olit.map UInt32.ofBitVec
  have hlenAig : aig2.length = gext.A + 1 + gext.nodes.size := by
    simp only [gext, cutAigOfWords, List.size_toArray, List.length_map, List.length_range]
    omega
  have hlenOlit : olit.length = outs.length := by simp [outs]
  refine ariscaAigOfBitblast_arraysRep gext outs aig2 olit hlenAig hlenOlit ?_ ?_
  · intro j hj
    have hgj : gext.nodes[j]'hj = decodeGate64 (aig2[nCut + 1 + j]?.getD 0#64) := by
      simp [gext, cutAigOfWords]
    have hget : aig2.getD (gext.A + 1 + j) 0#64 = aig2[nCut + 1 + j]?.getD 0#64 := by
      simp [gext, cutAigOfWords, List.getD_eq_getElem?_getD]
    rw [hget, hgj]
    exact bv64_word_repack_decode _
  · intro j hj
    have hjo : j < olit.length := by simpa [outs] using hj
    simp [outs, List.getD_eq_getElem?_getD, hjo]

/-- Certificate-opaque cut+cone+aux miter soundness (`cut_aux_miter_sound`):
ARiSCA's `ariscaCircuitProp 2#32` on the `2 * (wLo + wHi)`-output AIG (including `nAux`
local AND gates strictly after `nCut + nCone`) certifies pairwise semantic equivalence of all
`wHi` upper-slice working-AIG literal pairs `(pairs[j], pairs[wHi + j])` in `ng`. -/
public theorem cut_aux_miter_sound {s : CecCtxState} {ng : Aig}
    {nCut nCone nAux nv wLo wHi : Nat}
    {n2l l2n pairs olit : List (BitVec 32)} {aig1 aig2 : List (BitVec 64)}
    (hcone : CutConeInv s ng nCut nCone nv n2l l2n aig1)
    (_ha2Len : aig2.length = 1 + nCut + nCone + nAux)
    (hpre : aig2.take (1 + nCut + nCone) = aig1.take (1 + nCut + nCone))
    (haux : ∀ j, j < nAux →
      let g := decodeGate64 (aig2[1 + nCut + nCone + j]?.getD 0#64)
      (g.1 >>> 1).toNat < 1 + nCut + nCone + j ∧
      (g.2 >>> 1).toNat < 1 + nCut + nCone + j)
    (_hpLen : pairs.length = 2 * wHi)
    (hoLen : olit.length = 2 * (wLo + wHi))
    (hmapL : ∀ j, j < wHi → ∃ l ol, pairs[j]? = some l ∧ olit[wLo + j]? = some ol ∧
      CutLitMapped (n2lFun n2l) (UInt32.ofBitVec l) (UInt32.ofBitVec ol))
    (hmapR : ∀ j, j < wHi → ∃ r ol, pairs[wHi + j]? = some r ∧
      olit[2 * wLo + wHi + j]? = some ol ∧
      CutLitMapped (n2lFun n2l) (UInt32.ofBitVec r) (UInt32.ofBitVec ol))
    (hprop : ariscaCircuitProp 2#32
      (ariscaAigOfBitblast (cutAigOfWords nCut (nCone + nAux) aig2) (olit.map UInt32.ofBitVec))) :
    ∀ j, j < wHi → ∃ l r,
      pairs[j]? = some l ∧ pairs[wHi + j]? = some r ∧
      ∀ ρ : Nat → Bool,
        ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r) := by
  let gcut := cutAigOfWords nCut nCone aig1
  let gext := cutAigOfWords nCut (nCone + nAux) aig2
  let outs := olit.map UInt32.ofBitVec
  let ag := ariscaAigOfBitblast gext outs
  have hcutOk : CutMapOk ng gcut (n2lFun n2l) (l2nFun l2n) := hcone.2.2.2.2.2
  have ha1Len : aig1.length = 1 + nCut + nCone := by
    have := hcone.1; have := hcone.2.1; omega
  have hwfExt : gext.Wf := cut_aux_aig_wf hcutOk ha1Len hpre haux
  have hsound := cut_eval_sound hcutOk
  have houts_len : ag.outs.length = 2 * (wLo + wHi) := by
    simp [ag, ariscaAigOfBitblast, outs, hoLen]
  intro j hj
  obtain ⟨l, ol, hpl, hol, hml⟩ := hmapL j hj
  obtain ⟨r, or_, hpr, hor, hmr⟩ := hmapR j hj
  refine ⟨l, r, hpl, hpr, fun ρ => ?_⟩
  let σ : Nat → Bool := cutρ ng ρ (l2nFun l2n)
  let ρ' : Nat → Bool := fun k => σ (k + 1)
  let bvA : BitVec (wLo + wHi) := bvOfBoolFn (wLo + wHi) fun k => ag.litVal ρ' (ag.outs.getD k 0)
  let bvB : BitVec (wLo + wHi) :=
    bvOfBoolFn (wLo + wHi) fun k => ag.litVal ρ' (ag.outs.getD ((wLo + wHi) + k) 0)
  have hbvEq : bvA = bvB :=
    ariscaCircuitProp_two_slices_eq ag ρ' houts_len hprop
      (fun k hk => (bvOfBoolFn_getLsbD (wLo + wHi)
        (fun k => ag.litVal ρ' (ag.outs.getD k 0)) hk).symm)
      (fun k hk => (bvOfBoolFn_getLsbD (wLo + wHi)
        (fun k => ag.litVal ρ' (ag.outs.getD ((wLo + wHi) + k) 0)) hk).symm)
  have hbit : bvA.getLsbD (wLo + j) = bvB.getLsbD (wLo + j) :=
    congrArg (fun bv => bv.getLsbD (wLo + j)) hbvEq
  rw [bvOfBoolFn_getLsbD (wLo + wHi) _ (by omega),
    bvOfBoolFn_getLsbD (wLo + wHi) _ (by omega)] at hbit
  have hgetA : ag.outs.getD (wLo + j) 0 = (UInt32.ofBitVec ol).toNat := by
    simp [ag, ariscaAigOfBitblast, outs, List.getD_eq_getElem?_getD, hol]
  have hgetB : ag.outs.getD ((wLo + wHi) + (wLo + j)) 0 = (UInt32.ofBitVec or_).toNat := by
    rw [show (wLo + wHi) + (wLo + j) = 2 * wLo + wHi + j by omega]
    simp [ag, ariscaAigOfBitblast, outs, List.getD_eq_getElem?_getD, hor]
  rw [hgetA, hgetB,
    bitblast_to_arisca_evalLit gext outs hwfExt σ (UInt32.ofBitVec ol),
    bitblast_to_arisca_evalLit gext outs hwfExt σ (UInt32.ofBitVec or_)] at hbit
  have hml' := hml
  have hmr' := hmr
  obtain ⟨vl, hφl, hnd_l, _⟩ := hml'
  obtain ⟨vr, hφr, hnd_r, _⟩ := hmr'
  have hvl_bd : (UInt32.ofBitVec ol >>> 1).toNat < 1 + nCut + nCone := by
    rw [hnd_l]
    have hv := (hcutOk.l2n_phi _ _ hφl).1
    have hA : gcut.A = nCut := rfl
    have hS : gcut.nodes.size = nCone := by simp [gcut, cutAigOfWords]
    omega
  have hvr_bd : (UInt32.ofBitVec or_ >>> 1).toNat < 1 + nCut + nCone := by
    rw [hnd_r]
    have hv := (hcutOk.l2n_phi _ _ hφr).1
    have hA : gcut.A = nCut := rfl
    have hS : gcut.nodes.size = nCone := by simp [gcut, cutAigOfWords]
    omega
  have heval_l : gext.evalLit σ (UInt32.ofBitVec ol) = gcut.evalLit σ (UInt32.ofBitVec ol) := by
    unfold Aig.evalLit
    rw [cut_aux_prefix_evalNode hcutOk hwfExt hpre σ _ hvl_bd]
  have heval_r : gext.evalLit σ (UInt32.ofBitVec or_) = gcut.evalLit σ (UInt32.ofBitVec or_) := by
    unfold Aig.evalLit
    rw [cut_aux_prefix_evalNode hcutOk hwfExt hpre σ _ hvr_bd]
  rw [heval_l, heval_r] at hbit
  rw [← hsound.2 ρ (UInt32.ofBitVec l) (UInt32.ofBitVec ol) hml,
    ← hsound.2 ρ (UInt32.ofBitVec r) (UInt32.ofBitVec or_) hmr]
  exact hbit

/-- The cut-cone `aig` and `olit` arrays satisfy ARiSCA's `AigArraysRep` invariant. -/
public theorem cut_aig_arraysRep {s : CecCtxState} {ng : Aig} {nCut nCone nv : Nat}
    {n2l l2n olit : List (BitVec 32)} {aig : List (BitVec 64)}
    (hcone : CutConeInv s ng nCut nCone nv n2l l2n aig) :
    AigArraysRep
      (ariscaAigOfBitblast (cutAigOfWords nCut nCone aig) (olit.map UInt32.ofBitVec))
      aig olit :=
  cut_aux_aig_arraysRep (nCut := nCut) (nCone := nCone) (nAux := 0)
    (by have := hcone.1; have := hcone.2.1; omega)

/-- Certificate-opaque cut-cone miter soundness (`cut_miter_sound`):
ARiSCA's `ariscaCircuitProp 2#32` on the extracted cut-cone AIG certifies pairwise semantic
equivalence of all `w` working-AIG literal pairs `(pairs[j], pairs[w + j])` in `ng`. -/
public theorem cut_miter_sound {s : CecCtxState} {ng : Aig} {nCut nCone nv w : Nat}
    {n2l l2n pairs olit : List (BitVec 32)} {aig : List (BitVec 64)}
    (hcone : CutConeInv s ng nCut nCone nv n2l l2n aig)
    (hmap : CutOlitMapped n2l pairs olit (2 * w))
    (hprop : ariscaCircuitProp 2#32
      (ariscaAigOfBitblast (cutAigOfWords nCut nCone aig) (olit.map UInt32.ofBitVec))) :
    ∀ j, j < w → ∃ l r,
      pairs[j]? = some l ∧ pairs[w + j]? = some r ∧
      ∀ ρ : Nat → Bool,
        ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r) :=
  cut_aux_miter_sound (wLo := 0) (wHi := w) (nAux := 0) hcone
    (by have := hcone.1; have := hcone.2.1; omega) rfl
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) hmap.1 (by simpa using hmap.2.1)
    (fun j hj => by simpa only [Nat.zero_add] using hmap.2.2 j (by omega))
    (fun j hj => by simpa only [Nat.mul_zero, Nat.zero_add] using hmap.2.2 (w + j) (by omega))
    hprop

/-! ## 3. Wasm Framing, `ArAigDesc` / `dimacs_buf` Split-Join, & `CecExecInv` Preservation -/

/-- Exact equivalence bridging `cecWasmMem ⋆ R` with `∃ memLen, WasmMemInv true ... R`. -/
public theorem cecWasmMem_sep_iff (vmCtx memBase memCap : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) :
    (cecWasmMem vmCtx memBase memCap ⋆ R) m ↔
      ∃ memLen : BitVec 64, WasmMemInv true vmCtx memBase memLen memCap R m := by
  constructor
  · intro hm
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, ⟨memLen, hle, hcells⟩, hmr⟩
    refine ⟨memLen, hle, ?_⟩
    have hcomb : ((cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ emp) ⋆ R) m :=
      sep_iff.mpr ⟨ml, mr, hun, hdisj, hcells, hmr⟩
    framecalc using hcomb
  · rintro ⟨memLen, hle, hcells⟩
    have hcomb : ((cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ emp) ⋆ R) m := by
      framecalc using hcells
    rcases sep_iff.mp hcomb with ⟨ml, mr, hun, hdisj, hml, hmr⟩
    exact sep_iff.mpr ⟨ml, mr, hun, hdisj, ⟨memLen, hle, hml⟩, hmr⟩

public theorem bytesMem_to_arAigDescMem {p : BitVec 64} {bs : List UInt8}
    (hlen : bs.length = 32) {m : Mem 64} (hm : bytesMem p bs m) :
    ∃ (aigPtr olitPtr : BitVec 64) (M I A O : BitVec 32),
      arAigDescMem p aigPtr olitPtr M I A O m := by
  have hsp : bytesMem p bs =
      (bytesMem p (bs.take 16) ⋆ bytesMem (p + 16#64) (bs.drop 16)) :=
    bytesMem_split p bs (by omega)
  rw [hsp] at hm
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨u64s, hu64L, hu64⟩ := bytesMem_to_array64 2 (by simp [hlen]) (by decide) hl
  obtain ⟨u32s, hu32L, hu32⟩ := bytesMem_to_array_i32 4 (by simp [hlen]) (by decide) hr
  rcases u64s with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (simp at hu64L; done)
  rcases u32s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (simp at hu32L; done)
  refine ⟨a0, a1, b0, b1, b2, b3, ?_⟩
  unfold arAigDescMem
  have h1 : (cell64 p a0 ⋆ cell64 (p + 8#64) a1) ml := by
    rw [array64_cons, array64_cons, array64_nil] at hu64
    framecalc using hu64
  have h2 : (cell (t := i32) (p + 16#64) b0 ⋆ cell (t := i32) (p + 20#64) b1 ⋆
      cell (t := i32) (p + 24#64) b2 ⋆ cell (t := i32) (p + 28#64) b3) mr := by
    have hb4 : BitVec.ofNat 64 i32.bytes = 4#64 := by decide
    rw [array_cons, array_cons, array_cons, array_cons, array_nil, hb4] at hu32
    have h20 : p + 16#64 + 4#64 = p + 20#64 := by rw [BitVec.add_assoc]; rfl
    have h24 : p + 20#64 + 4#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have h28 : p + 24#64 + 4#64 = p + 28#64 := by rw [BitVec.add_assoc]; rfl
    rw [h20, h24, h28] at hu32
    framecalc using hu32
  have hcomb := sep_iff.mpr ⟨ml, mr, hun, hdisj, h1, h2⟩
  framecalc using hcomb

public theorem arAigDescMem_to_bytesMem {p aigPtr olitPtr : BitVec 64} {M I A O : BitVec 32}
    {m : Mem 64} (hm : arAigDescMem p aigPtr olitPtr M I A O m) :
    ∃ bs : List UInt8, bs.length = 32 ∧ bytesMem p bs m := by
  have hb4 : BitVec.ofNat 64 i32.bytes = 4#64 := by decide
  have h20 : p + 16#64 + 4#64 = p + 20#64 := by rw [BitVec.add_assoc]; rfl
  have h24 : p + 20#64 + 4#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h28 : p + 24#64 + 4#64 = p + 28#64 := by rw [BitVec.add_assoc]; rfl
  have hsep : (array64 p [aigPtr, olitPtr] ⋆ array (t := i32) (p + 16#64) [M, I, A, O]) m := by
    unfold arAigDescMem at hm
    rw [array64_cons, array64_cons, array64_nil,
      array_cons, array_cons, array_cons, array_cons, array_nil, hb4, h20, h24, h28]
    framecalc using hm
  rcases sep_iff.mp hsep with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨bs1, hlen1, hbs1⟩ := array64_to_bytesMem p [aigPtr, olitPtr] hl
  obtain ⟨bs2, hlen2, hbs2⟩ := array_i32_to_bytesMem (p + 16#64) [M, I, A, O] hr
  refine ⟨bs1 ++ bs2, by simp [hlen1, hlen2], ?_⟩
  rw [bytesMem_append, hlen1]
  exact sep_iff.mpr ⟨ml, mr, hun, hdisj, hbs1, hbs2⟩

private theorem sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) : Q m :=
  heq ▸ h

private theorem dimBs_split_arith {wPairs wOlit t nAig dimLen : Nat}
    (htw : 4 * wPairs ≤ t)
    (hneed : 32 + 8 * wPairs + 8 * wOlit + t + 8 * nAig ≤ dimLen)
    (hdimFit : dimLen ≤ 2 ^ 64) :
    32 ≤ dimLen ∧
    8 * wPairs ≤ dimLen - 32 ∧
    8 * wOlit ≤ dimLen - (32 + 8 * wPairs) ∧
    4 * wPairs ≤ dimLen - (32 + 8 * wPairs + 8 * wOlit) ∧
    t - 4 * wPairs ≤ dimLen - (32 + 8 * wPairs + 8 * wOlit + 4 * wPairs) ∧
    8 * nAig ≤ dimLen - (32 + 8 * wPairs + 8 * wOlit + t) ∧
    4 * (2 * wPairs) ≤ 2 ^ 64 ∧
    4 * (2 * wOlit) ≤ 2 ^ 64 ∧
    4 * wPairs ≤ 2 ^ 64 ∧
    8 * nAig ≤ 2 ^ 64 ∧
    8 * wPairs = 4 * (2 * wPairs) ∧
    8 * wOlit = 4 * (2 * wOlit) := by omega

/-- Carve `bytesMem descPtr dimBs` into the 7 cut-cone scratch slices (generalized over
`pairs`, `olit`, `tgts`, and `aig` counts). -/
public theorem dimBs_split_art_gen {descPtr : BitVec 64} {dimBs : List UInt8}
    {wPairs wOlit nAig : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hneed : 32 + 8 * wPairs + 8 * wOlit + ((wPairs + 1) / 2) * 8 + 8 * nAig ≤ dimBs.length)
    (hdimFit : dimBs.length ≤ 2 ^ 64)
    (hm : (bytesMem descPtr dimBs ⋆ R) m) :
    let tgtsBytes := ((wPairs + 1) / 2) * 8
    let need := 32 + 8 * wPairs + 8 * wOlit + tgtsBytes + 8 * nAig
    let pairsPtr := descPtr + 32#64
    let olitPtr := pairsPtr + BitVec.ofNat 64 (8 * wPairs)
    let tgtsPtr := olitPtr + BitVec.ofNat 64 (8 * wOlit)
    let aigPtr := tgtsPtr + BitVec.ofNat 64 tgtsBytes
    ∃ (aigP0 olitP0 : BitVec 64) (M0 I0 A0 O0 : BitVec 32)
      (pairs0 olit0 tgts0 : List (BitVec 32)) (tgtsPad : List UInt8)
      (aig0 : List (BitVec 64)) (dimTail : List UInt8),
      pairs0.length = 2 * wPairs ∧
      olit0.length = 2 * wOlit ∧
      tgts0.length = wPairs ∧
      tgtsPad.length = tgtsBytes - 4 * wPairs ∧
      aig0.length = nAig ∧
      dimTail.length = dimBs.length - need ∧
      (arAigDescMem descPtr aigP0 olitP0 M0 I0 A0 O0 ⋆
        array (t := i32) pairsPtr pairs0 ⋆
        array (t := i32) olitPtr olit0 ⋆
        array (t := i32) tgtsPtr tgts0 ⋆
        bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * wPairs)) tgtsPad ⋆
        array64 aigPtr aig0 ⋆
        bytesMem (descPtr + BitVec.ofNat 64 need) dimTail ⋆ R) m := by
  intro tgtsBytes need pairsPtr olitPtr tgtsPtr aigPtr
  have htw : 4 * wPairs ≤ tgtsBytes :=
    (fun w : Nat => by omega : ∀ w, 4 * w ≤ ((w + 1) / 2) * 8) wPairs
  have hcore : ∀ (t : Nat) (htw' : 4 * wPairs ≤ t)
      (hneed' : 32 + 8 * wPairs + 8 * wOlit + t + 8 * nAig ≤ dimBs.length),
      let nd := 32 + 8 * wPairs + 8 * wOlit + t + 8 * nAig
      let ap := tgtsPtr + BitVec.ofNat 64 t
      ∃ (aigP0 olitP0 : BitVec 64) (M0 I0 A0 O0 : BitVec 32)
        (pairs0 olit0 tgts0 : List (BitVec 32)) (tgtsPad : List UInt8)
        (aig0 : List (BitVec 64)) (dimTail : List UInt8),
        pairs0.length = 2 * wPairs ∧
        olit0.length = 2 * wOlit ∧
        tgts0.length = wPairs ∧
        tgtsPad.length = t - 4 * wPairs ∧
        aig0.length = nAig ∧
        dimTail.length = dimBs.length - nd ∧
        (arAigDescMem descPtr aigP0 olitP0 M0 I0 A0 O0 ⋆
          array (t := i32) pairsPtr pairs0 ⋆
          array (t := i32) olitPtr olit0 ⋆
          array (t := i32) tgtsPtr tgts0 ⋆
          bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * wPairs)) tgtsPad ⋆
          array64 ap aig0 ⋆
          bytesMem (descPtr + BitVec.ofNat 64 nd) dimTail ⋆ R) m := by
    intro t htw' hneed' nd ap
    obtain ⟨hle0, hle1, hle2, hle3, hle4, hle5, hfit1, hfit2, hfit3, hfit5, h84p, h84o⟩ :=
      dimBs_split_arith htw' hneed' hdimFit
    let bs0 := dimBs.take 32; let r0 := dimBs.drop 32
    let bs1 := r0.take (8 * wPairs); let r1 := r0.drop (8 * wPairs)
    let bs2 := r1.take (8 * wOlit); let r2 := r1.drop (8 * wOlit)
    let bs3 := r2.take (4 * wPairs); let r3 := r2.drop (4 * wPairs)
    let bs4 := r3.take (t - 4 * wPairs); let r4 := r3.drop (t - 4 * wPairs)
    let bs5 := r4.take (8 * nAig); let bs6 := r4.drop (8 * nAig)
    have hr0 : r0.length = dimBs.length - 32 := List.length_drop ..
    have hr1 : r1.length = dimBs.length - (32 + 8 * wPairs) := by
      rw [List.length_drop, hr0, Nat.sub_sub]
    have hr2 : r2.length = dimBs.length - (32 + 8 * wPairs + 8 * wOlit) := by
      rw [List.length_drop, hr1, Nat.sub_sub]
    have hr3 : r3.length = dimBs.length - (32 + 8 * wPairs + 8 * wOlit + 4 * wPairs) := by
      rw [List.length_drop, hr2, Nat.sub_sub]
    have hr4 : r4.length = dimBs.length - (32 + 8 * wPairs + 8 * wOlit + t) := by
      rw [List.length_drop, hr3, Nat.sub_sub, Nat.add_assoc _ (4 * wPairs), Nat.add_sub_of_le htw']
    have hl0 : bs0.length = 32 := by rw [List.length_take]; exact Nat.min_eq_left hle0
    have hl1 : bs1.length = 8 * wPairs := by
      rw [List.length_take, hr0]; exact Nat.min_eq_left hle1
    have hl2 : bs2.length = 8 * wOlit := by
      rw [List.length_take, hr1]; exact Nat.min_eq_left hle2
    have hl3 : bs3.length = 4 * wPairs := by
      rw [List.length_take, hr2]; exact Nat.min_eq_left hle3
    have hl4 : bs4.length = t - 4 * wPairs := by
      rw [List.length_take, hr3]; exact Nat.min_eq_left hle4
    have hl5 : bs5.length = 8 * nAig := by
      rw [List.length_take, hr4]; exact Nat.min_eq_left hle5
    have hl6 : bs6.length = dimBs.length - nd := by
      rw [List.length_drop, hr4, Nat.sub_sub]
    have haigP :
        tgtsPtr + BitVec.ofNat 64 (4 * wPairs) + BitVec.ofNat 64 (t - 4 * wPairs) = ap := by
      rw [ptr_add_ofNat_assoc, Nat.add_sub_of_le htw']
    have htailP : ap + BitVec.ofNat 64 (8 * nAig) = descPtr + BitVec.ofNat 64 nd := by
      dsimp only [ap, tgtsPtr, olitPtr, pairsPtr, nd]
      change descPtr + BitVec.ofNat 64 32 + BitVec.ofNat 64 (8 * wPairs) +
        BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 t + BitVec.ofNat 64 (8 * nAig) = _
      simp only [ptr_add_ofNat_assoc]
    have hsp0 := bytesMem_split descPtr dimBs hle0
    have hsp1 := bytesMem_split pairsPtr r0 (hr0 ▸ hle1)
    have hsp2 := bytesMem_split olitPtr r1 (hr1 ▸ hle2)
    have hsp3 := bytesMem_split tgtsPtr r2 (hr2 ▸ hle3)
    have hsp4 := bytesMem_split (tgtsPtr + BitVec.ofNat 64 (4 * wPairs)) r3 (hr3 ▸ hle4)
    have hsp5 := bytesMem_split ap r4 (hr4 ▸ hle5)
    rw [haigP] at hsp4; rw [htailP] at hsp5
    rw [hsp0] at hm
    change ((bytesMem descPtr bs0 ⋆ bytesMem pairsPtr r0) ⋆ R) m at hm
    rw [hsp1, hsp2, hsp3, hsp4, hsp5] at hm
    rw [sep_assoc] at hm
    rcases sep_iff.mp hm with ⟨m0, mr0, hu0, hd0, h0, hmr0⟩
    obtain ⟨aigP0, olitP0, M0, I0, A0, O0, hdesc⟩ := bytesMem_to_arAigDescMem hl0 h0
    rw [sep_assoc] at hmr0
    rcases sep_iff.mp hmr0 with ⟨m1, mr1, hu1, hd1, h1, hmr1⟩
    obtain ⟨pairs0, hpL, h1'⟩ := bytesMem_to_array_i32 (2 * wPairs) (hl1.trans h84p) hfit1 h1
    rw [sep_assoc] at hmr1
    rcases sep_iff.mp hmr1 with ⟨m2, mr2, hu2, hd2, h2, hmr2⟩
    obtain ⟨olit0, hoL, h2'⟩ := bytesMem_to_array_i32 (2 * wOlit) (hl2.trans h84o) hfit2 h2
    rw [sep_assoc] at hmr2
    rcases sep_iff.mp hmr2 with ⟨m3, mr3, hu3, hd3, h3, hmr3⟩
    obtain ⟨tgts0, htL, h3'⟩ := bytesMem_to_array_i32 wPairs hl3 hfit3 h3
    rw [sep_assoc] at hmr3
    rcases sep_iff.mp hmr3 with ⟨m4, mr4, hu4, hd4, h4, hmr4⟩
    rw [sep_assoc] at hmr4
    rcases sep_iff.mp hmr4 with ⟨m5, mr5, hu5, hd5, h5, hmr5⟩
    obtain ⟨aig0, haL, h5'⟩ := bytesMem_to_array64 nAig hl5 hfit5 h5
    refine ⟨aigP0, olitP0, M0, I0, A0, O0, pairs0, olit0, tgts0, bs4, aig0, bs6,
      hpL, hoL, htL, hl4, haL, hl6, ?_⟩
    simp only [sep_assoc]
    exact sep_iff.mpr ⟨m0, mr0, hu0, hd0, hdesc,
      sep_iff.mpr ⟨m1, mr1, hu1, hd1, h1',
      sep_iff.mpr ⟨m2, mr2, hu2, hd2, h2',
      sep_iff.mpr ⟨m3, mr3, hu3, hd3, h3',
      sep_iff.mpr ⟨m4, mr4, hu4, hd4, h4,
      sep_iff.mpr ⟨m5, mr5, hu5, hd5, h5', hmr5⟩⟩⟩⟩⟩⟩
  exact hcore tgtsBytes htw hneed

/-- Carve `bytesMem descPtr dimBs` into the 7 cut-cone scratch slices used by
`cec_check_equiv_art_cut`. -/
public theorem dimBs_split_art {descPtr : BitVec 64} {dimBs : List UInt8}
    {w nCut nCone : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hneed : 32 + 16 * w + ((w + 1) / 2) * 8 + 8 * (1 + nCut + nCone) ≤ dimBs.length)
    (hdimFit : dimBs.length ≤ 2 ^ 64)
    (hm : (bytesMem descPtr dimBs ⋆ R) m) :
    let tgtsBytes := ((w + 1) / 2) * 8
    let need := 32 + 16 * w + tgtsBytes + 8 * (1 + nCut + nCone)
    let pairsPtr := descPtr + 32#64
    let olitPtr := pairsPtr + BitVec.ofNat 64 (8 * w)
    let tgtsPtr := olitPtr + BitVec.ofNat 64 (8 * w)
    let aigPtr := tgtsPtr + BitVec.ofNat 64 tgtsBytes
    ∃ (aigP0 olitP0 : BitVec 64) (M0 I0 A0 O0 : BitVec 32)
      (pairs0 olit0 tgts0 : List (BitVec 32)) (tgtsPad : List UInt8)
      (aig0 : List (BitVec 64)) (dimTail : List UInt8),
      pairs0.length = 2 * w ∧
      olit0.length = 2 * w ∧
      tgts0.length = w ∧
      tgtsPad.length = tgtsBytes - 4 * w ∧
      aig0.length = 1 + nCut + nCone ∧
      dimTail.length = dimBs.length - need ∧
      (arAigDescMem descPtr aigP0 olitP0 M0 I0 A0 O0 ⋆
        array (t := i32) pairsPtr pairs0 ⋆
        array (t := i32) olitPtr olit0 ⋆
        array (t := i32) tgtsPtr tgts0 ⋆
        bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * w)) tgtsPad ⋆
        array64 aigPtr aig0 ⋆
        bytesMem (descPtr + BitVec.ofNat 64 need) dimTail ⋆ R) m := by
  have h816 : 32 + 8 * w + 8 * w = 32 + 16 * w := by omega
  have hsp := dimBs_split_art_gen (descPtr := descPtr) (dimBs := dimBs)
    (wPairs := w) (wOlit := w) (nAig := 1 + nCut + nCone) (R := R) (m := m)
    (by omega) hdimFit hm
  simpa only [h816] using hsp

/-- Recombine the 7 cut-cone scratch slices back into a single `bytesMem descPtr dimBs'` slice
(generalized over `pairs`, `olit`, `tgts`, and `aig` counts). -/
public theorem dimBs_join_art_gen {descPtr aigP olitP : BitVec 64} {M I A O : BitVec 32}
    {pairs olit tgts : List (BitVec 32)} {tgtsPad dimTail : List UInt8}
    {aig : List (BitVec 64)} {wPairs wOlit nAig dimCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hpL : pairs.length = 2 * wPairs) (hoL : olit.length = 2 * wOlit) (htL : tgts.length = wPairs)
    (hpadL : tgtsPad.length = ((wPairs + 1) / 2) * 8 - 4 * wPairs)
    (haL : aig.length = nAig)
    (htailL : dimTail.length =
      dimCap - (32 + 8 * wPairs + 8 * wOlit + ((wPairs + 1) / 2) * 8 + 8 * nAig))
    (hneed : 32 + 8 * wPairs + 8 * wOlit + ((wPairs + 1) / 2) * 8 + 8 * nAig ≤ dimCap)
    (hm :
      let tgtsBytes := ((wPairs + 1) / 2) * 8
      let need := 32 + 8 * wPairs + 8 * wOlit + tgtsBytes + 8 * nAig
      let pairsPtr := descPtr + 32#64
      let olitPtr := pairsPtr + BitVec.ofNat 64 (8 * wPairs)
      let tgtsPtr := olitPtr + BitVec.ofNat 64 (8 * wOlit)
      let aigPtr := tgtsPtr + BitVec.ofNat 64 tgtsBytes
      (arAigDescMem descPtr aigP olitP M I A O ⋆
        array (t := i32) pairsPtr pairs ⋆
        array (t := i32) olitPtr olit ⋆
        array (t := i32) tgtsPtr tgts ⋆
        bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * wPairs)) tgtsPad ⋆
        array64 aigPtr aig ⋆
        bytesMem (descPtr + BitVec.ofNat 64 need) dimTail ⋆ R) m) :
    ∃ dimBs' : List UInt8, dimBs'.length = dimCap ∧ (bytesMem descPtr dimBs' ⋆ R) m := by
  let tgtsBytes := ((wPairs + 1) / 2) * 8
  have htw : 4 * wPairs ≤ tgtsBytes :=
    (fun w : Nat => by omega : ∀ w, 4 * w ≤ ((w + 1) / 2) * 8) wPairs
  have hcore : ∀ (t : Nat) (htw' : 4 * wPairs ≤ t)
      (hpadL' : tgtsPad.length = t - 4 * wPairs)
      (htailL' : dimTail.length = dimCap - (32 + 8 * wPairs + 8 * wOlit + t + 8 * nAig))
      (hneed' : 32 + 8 * wPairs + 8 * wOlit + t + 8 * nAig ≤ dimCap)
      (hm' :
        let need := 32 + 8 * wPairs + 8 * wOlit + t + 8 * nAig
        let pairsPtr := descPtr + 32#64
        let olitPtr := pairsPtr + BitVec.ofNat 64 (8 * wPairs)
        let tgtsPtr := olitPtr + BitVec.ofNat 64 (8 * wOlit)
        let aigPtr := tgtsPtr + BitVec.ofNat 64 t
        (arAigDescMem descPtr aigP olitP M I A O ⋆
          array (t := i32) pairsPtr pairs ⋆
          array (t := i32) olitPtr olit ⋆
          array (t := i32) tgtsPtr tgts ⋆
          bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * wPairs)) tgtsPad ⋆
          array64 aigPtr aig ⋆
          bytesMem (descPtr + BitVec.ofNat 64 need) dimTail ⋆ R) m),
      ∃ dimBs' : List UInt8, dimBs'.length = dimCap ∧ (bytesMem descPtr dimBs' ⋆ R) m := by
    intro t htw' hpadL' htailL' hneed' hm'
    let need := 32 + 8 * wPairs + 8 * wOlit + t + 8 * nAig
    let pairsPtr := descPtr + 32#64
    let olitPtr := pairsPtr + BitVec.ofNat 64 (8 * wPairs)
    let tgtsPtr := olitPtr + BitVec.ofNat 64 (8 * wOlit)
    let aigPtr := tgtsPtr + BitVec.ofNat 64 t
    dsimp only at hm'
    simp only [sep_assoc] at hm'
    rcases sep_iff.mp hm' with ⟨m0, mr0, hu0, hd0, h0, hmr0⟩
    obtain ⟨bs0, hl0, hbs0⟩ := arAigDescMem_to_bytesMem h0
    rcases sep_iff.mp hmr0 with ⟨m1, mr1, hu1, hd1, h1, hmr1⟩
    obtain ⟨bs1, hl1, hbs1⟩ := array_i32_to_bytesMem _ _ h1
    rcases sep_iff.mp hmr1 with ⟨m2, mr2, hu2, hd2, h2, hmr2⟩
    obtain ⟨bs2, hl2, hbs2⟩ := array_i32_to_bytesMem _ _ h2
    rcases sep_iff.mp hmr2 with ⟨m3, mr3, hu3, hd3, h3, hmr3⟩
    obtain ⟨bs3, hl3, hbs3⟩ := array_i32_to_bytesMem _ _ h3
    rcases sep_iff.mp hmr3 with ⟨m4, mr4, hu4, hd4, h4, hmr4⟩
    rcases sep_iff.mp hmr4 with ⟨m5, mr5, hu5, hd5, h5, hmr5⟩
    obtain ⟨bs5, hl5, hbs5⟩ := array64_to_bytesMem _ _ h5
    rcases sep_iff.mp hmr5 with ⟨m6, mr6, hu6, hd6, h6, hmr6⟩
    have hl1' : bs1.length = 8 * wPairs := by rw [hl1, hpL]; omega
    have hl2' : bs2.length = 8 * wOlit := by rw [hl2, hoL]; omega
    have hl3' : bs3.length = 4 * wPairs := by rw [hl3, htL]
    have hl5' : bs5.length = 8 * nAig := by rw [hl5, haL]
    have hp01 : pairsPtr = descPtr + BitVec.ofNat 64 bs0.length := by rw [hl0]
    have hp12 : olitPtr = pairsPtr + BitVec.ofNat 64 bs1.length := by rw [hl1']
    have hp23 : tgtsPtr = olitPtr + BitVec.ofNat 64 bs2.length := by rw [hl2']
    have hp34 : tgtsPtr + BitVec.ofNat 64 (4 * wPairs) = tgtsPtr + BitVec.ofNat 64 bs3.length := by
      rw [hl3']
    have hp45 :
        aigPtr = tgtsPtr + BitVec.ofNat 64 (4 * wPairs) + BitVec.ofNat 64 tgtsPad.length := by
      rw [hpadL', ptr_add_ofNat_assoc, Nat.add_sub_of_le htw']
    have hp56 : descPtr + BitVec.ofNat 64 need = aigPtr + BitVec.ofNat 64 bs5.length := by
      rw [hl5']; dsimp only [aigPtr, tgtsPtr, olitPtr, pairsPtr, need]
      change _ = descPtr + BitVec.ofNat 64 32 + BitVec.ofNat 64 (8 * wPairs) +
        BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 t + BitVec.ofNat 64 (8 * nAig)
      simp only [ptr_add_ofNat_assoc]
    have hm46 : (bytesMem aigPtr (bs5 ++ dimTail) ⋆ R) mr4 := by
      have hm5r : ((bytesMem aigPtr bs5 ⋆ bytesMem (descPtr + BitVec.ofNat 64 need) dimTail) ⋆ R)
          mr4 := by
        rw [sep_assoc]; exact sep_iff.mpr ⟨m5, mr5, hu5, hd5, hbs5,
          sep_iff.mpr ⟨m6, mr6, hu6, hd6, h6, hmr6⟩⟩
      rw [bytesMem_join hp56] at hm5r; exact hm5r
    have hm36 : (bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * wPairs))
        (tgtsPad ++ (bs5 ++ dimTail)) ⋆ R) mr3 := by
      have h : ((bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * wPairs)) tgtsPad ⋆
          bytesMem aigPtr (bs5 ++ dimTail)) ⋆ R) mr3 := by
        rw [sep_assoc]; exact sep_iff.mpr ⟨m4, mr4, hu4, hd4, h4, hm46⟩
      rw [bytesMem_join hp45] at h; exact h
    have hm26 : (bytesMem tgtsPtr (bs3 ++ (tgtsPad ++ (bs5 ++ dimTail))) ⋆ R) mr2 := by
      have h : ((bytesMem tgtsPtr bs3 ⋆
          bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * wPairs)) (tgtsPad ++ (bs5 ++ dimTail))) ⋆ R)
          mr2 := by
        rw [sep_assoc]; exact sep_iff.mpr ⟨m3, mr3, hu3, hd3, hbs3, hm36⟩
      rw [bytesMem_join hp34] at h; exact h
    have hm16 : (bytesMem olitPtr (bs2 ++ (bs3 ++ (tgtsPad ++ (bs5 ++ dimTail)))) ⋆ R) mr1 := by
      have h : ((bytesMem olitPtr bs2 ⋆
          bytesMem tgtsPtr (bs3 ++ (tgtsPad ++ (bs5 ++ dimTail)))) ⋆ R) mr1 := by
        rw [sep_assoc]; exact sep_iff.mpr ⟨m2, mr2, hu2, hd2, hbs2, hm26⟩
      rw [bytesMem_join hp23] at h; exact h
    have hm06 : (bytesMem pairsPtr
        (bs1 ++ (bs2 ++ (bs3 ++ (tgtsPad ++ (bs5 ++ dimTail))))) ⋆ R) mr0 := by
      have h : ((bytesMem pairsPtr bs1 ⋆
          bytesMem olitPtr (bs2 ++ (bs3 ++ (tgtsPad ++ (bs5 ++ dimTail))))) ⋆ R) mr0 := by
        rw [sep_assoc]; exact sep_iff.mpr ⟨m1, mr1, hu1, hd1, hbs1, hm16⟩
      rw [bytesMem_join hp12] at h; exact h
    have hmAll : (bytesMem descPtr
        (bs0 ++ (bs1 ++ (bs2 ++ (bs3 ++ (tgtsPad ++ (bs5 ++ dimTail)))))) ⋆ R) m := by
      have h : ((bytesMem descPtr bs0 ⋆
          bytesMem pairsPtr (bs1 ++ (bs2 ++ (bs3 ++ (tgtsPad ++ (bs5 ++ dimTail)))))) ⋆ R) m := by
        rw [sep_assoc]; exact sep_iff.mpr ⟨m0, mr0, hu0, hd0, hbs0, hm06⟩
      rw [bytesMem_join hp01] at h; exact h
    refine ⟨bs0 ++ (bs1 ++ (bs2 ++ (bs3 ++ (tgtsPad ++ (bs5 ++ dimTail))))), ?_, hmAll⟩
    simp only [List.length_append, hl0, hl1', hl2', hl3', hpadL', hl5', htailL']
    omega
  exact hcore tgtsBytes htw hpadL htailL hneed hm

/-- Recombine the 7 cut-cone scratch slices back into a single `bytesMem descPtr dimBs'` slice. -/
public theorem dimBs_join_art {descPtr aigP olitP : BitVec 64} {M I A O : BitVec 32}
    {pairs olit tgts : List (BitVec 32)} {tgtsPad dimTail : List UInt8}
    {aig : List (BitVec 64)} {w nCut nCone dimCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpL : pairs.length = 2 * w) (hoL : olit.length = 2 * w) (htL : tgts.length = w)
    (hpadL : tgtsPad.length = ((w + 1) / 2) * 8 - 4 * w)
    (haL : aig.length = 1 + nCut + nCone)
    (htailL : dimTail.length = dimCap - (32 + 16 * w + ((w + 1) / 2) * 8 + 8 * (1 + nCut + nCone)))
    (hneed : 32 + 16 * w + ((w + 1) / 2) * 8 + 8 * (1 + nCut + nCone) ≤ dimCap)
    (hm :
      let tgtsBytes := ((w + 1) / 2) * 8
      let need := 32 + 16 * w + tgtsBytes + 8 * (1 + nCut + nCone)
      let pairsPtr := descPtr + 32#64
      let olitPtr := pairsPtr + BitVec.ofNat 64 (8 * w)
      let tgtsPtr := olitPtr + BitVec.ofNat 64 (8 * w)
      let aigPtr := tgtsPtr + BitVec.ofNat 64 tgtsBytes
      (arAigDescMem descPtr aigP olitP M I A O ⋆
        array (t := i32) pairsPtr pairs ⋆
        array (t := i32) olitPtr olit ⋆
        array (t := i32) tgtsPtr tgts ⋆
        bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * w)) tgtsPad ⋆
        array64 aigPtr aig ⋆
        bytesMem (descPtr + BitVec.ofNat 64 need) dimTail ⋆ R) m) :
    ∃ dimBs' : List UInt8, dimBs'.length = dimCap ∧ (bytesMem descPtr dimBs' ⋆ R) m := by
  have h816 : 32 + 8 * w + 8 * w = 32 + 16 * w := by omega
  have htailL' : dimTail.length =
      dimCap - (32 + 8 * w + 8 * w + (w + 1) / 2 * 8 + 8 * (1 + nCut + nCone)) := by
    simpa only [h816] using htailL
  have hm' :
      let tgtsBytes := ((w + 1) / 2) * 8
      let need := 32 + 8 * w + 8 * w + tgtsBytes + 8 * (1 + nCut + nCone)
      let pairsPtr := descPtr + 32#64
      let olitPtr := pairsPtr + BitVec.ofNat 64 (8 * w)
      let tgtsPtr := olitPtr + BitVec.ofNat 64 (8 * w)
      let aigPtr := tgtsPtr + BitVec.ofNat 64 tgtsBytes
      (arAigDescMem descPtr aigP olitP M I A O ⋆
        array (t := i32) pairsPtr pairs ⋆
        array (t := i32) olitPtr olit ⋆
        array (t := i32) tgtsPtr tgts ⋆
        bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * w)) tgtsPad ⋆
        array64 aigPtr aig ⋆
        bytesMem (descPtr + BitVec.ofNat 64 need) dimTail ⋆ R) m := by
    simpa only [h816] using hm
  exact dimBs_join_art_gen (descPtr := descPtr) (aigP := aigP) (olitP := olitP)
    (M := M) (I := I) (A := A) (O := O) (pairs := pairs) (olit := olit) (tgts := tgts)
    (tgtsPad := tgtsPad) (dimTail := dimTail) (aig := aig)
    (wPairs := w) (wOlit := w) (nAig := 1 + nCut + nCone) (dimCap := dimCap) (R := R) (m := m)
    hpL hoL htL hpadL haL htailL' (by omega) hm'

/-- Setting `vm_ctx` and `wasm_fuel` preserves `CecExecInv` unchanged. -/
public theorem cecExecInv_set_vm_fuel {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    (hex : CecExecInv s b probBs hintsBs orig ng outs) (vmCtx fuel : BitVec 64) :
    CecExecInv { s with vm_ctx := vmCtx, wasm_fuel := fuel } b probBs hintsBs orig ng outs := by
  exact hex

/-- `CecExecInv` preservation after `cec_check_equiv_art_cut` updates `hints_pos`, `sub`, `n2l`,
`l2n`, `cone`, and `dimBs`. -/
public theorem cecExecInv_after_art_cut {s s' : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {sub' n2l' l2n' cone' : List (BitVec 32)} {dimBs' : List UInt8}
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hs' : s' = { s with hints_pos := s'.hints_pos })
    (hSub : SubstInv s' sub')
    (hOk : SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat)
    (hN2l : LocalClearInv s.new_cap.toNat n2l')
    (hl2nL : l2n'.length = s.new_cap.toNat)
    (hconeL : cone'.length = s.new_cap.toNat)
    (hdimL : dimBs'.length = s.dimacs_cap.toNat)
    (hStr : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs)
    (hne : ¬ hintsBs.isEmpty) :
    CecExecInv s'
      { b with sub := sub', n2l := n2l', l2n := l2n', cone := cone', dimBs := dimBs' }
      probBs hintsBs orig ng outs := by
  rw [hs'] at hSub hOk hStr ⊢
  rcases hex with ⟨⟨hlay, horig, hnew, hht, _, hout, _⟩, _, hparse, hpend, _, houtS, hcexS,
    hleCap⟩
  have hL := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlay' : CecLayoutInv { s with hints_pos := s'.hints_pos }
      { b with sub := sub', n2l := n2l', l2n := l2n', cone := cone', dimBs := dimBs' } := by
    unfold CecLayoutInv at hlay ⊢; dsimp only
    rw [hSub.1.trans hL.2.2.1.symm, hN2l.1.trans hL.2.2.2.2.2.1.symm,
      hl2nL.trans hL.2.2.2.2.2.2.1.symm, hconeL.trans hL.2.2.2.2.2.2.2.1.symm,
      hdimL.trans hL.2.2.2.2.2.2.2.2.2.symm]
    exact hlay
  refine ⟨⟨hlay', horig, hnew, hht, hSub, hout, hN2l⟩, hOk, hparse, hpend, ?_, houtS, hcexS, hleCap⟩
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact hStr

/-- Collapse `cecFullMem ⋆ cecHybExtraMem ⋆ R` to raw workspace bytes on exit from
`cec_run_ctx_hybrid`. -/
public theorem cec_run_hybrid_collapse_exit {s0 s' : CecCtxState} {b' : CecBufs}
    {d : CecHybDescState} {probBs hintsBs : List UInt8} {orig ng' : Aig}
    {outs : List (UInt32 × UInt32)} {hdPtr memBase memCap : BitVec 64}
    {R : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {m' : Mem 64}
    (hwb : s'.work_base = s0.work_base) (hwe : s'.work_end = s0.work_end)
    (hpp : s'.prob_ptr = s0.prob_ptr) (hhp : s'.hints_ptr = s0.hints_ptr)
    (hex' : CecExecInv s' b' probBs hintsBs orig ng' outs)
    (hm' : (cecFullMem s' b' probBs hintsBs ⋆
      cecHybExtraMem hdPtr d s0.vm_ctx memBase memCap ⋆ R) m')
    (res : BitVec 64)
    (hdom : res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64)
    (hacc : res = cecAccept64 → MiterEquiv ⟨orig, outs⟩)
    (hsat : res = cecSat64 → MiterNonEquiv ⟨orig, outs⟩)
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) m',
      workBs'.length = s0.work_end.toNat - s0.work_base.toNat →
      (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
      (res = cecAccept64 → MiterEquiv ⟨orig, outs⟩) →
      (res = cecSat64 → MiterNonEquiv ⟨orig, outs⟩) →
      (bytesMem s0.work_base workBs' ⋆ bytesMem s0.prob_ptr probBs ⋆
        bytesMem s0.hints_ptr hintsBs ⋆
        cecHybExtraMem hdPtr d s0.vm_ctx memBase memCap ⋆ R) m' →
      Q (res, ()) m') :
    Q (res, ()) m' := by
  dsimp only [cecFullMem] at hm'
  obtain ⟨workBs', hwl, hrm⟩ :
      ∃ workBs' : List UInt8,
        workBs'.length = s'.work_end.toNat - s'.work_base.toNat ∧
        (bytesMem s'.work_base workBs' ⋆
          (bytesMem s'.prob_ptr probBs ⋆ bytesMem s'.hints_ptr hintsBs ⋆
            cecHybExtraMem hdPtr d s0.vm_ctx memBase memCap ⋆ R)) m' :=
    cecArenaMem_collapse_toNat_frame hex'.1.1 (by framecalc using hm')
  rw [hwb, hwe] at hwl
  rw [hwb, hpp, hhp] at hrm
  exact hQ res workBs' m' hwl hdom hacc hsat (by framecalc using hrm)

/-! ## 4. Shared Cut-Checker Heap Predicates & WP Step Combinators -/

/-- Untouched arena & caller frame slices carried across `cec_check_equiv_art_cut*`. -/
@[expose] public def artGenConstMem (s : CecCtxState) (b : CecBufs)
    (probBs tgtsPad dimTail : List UInt8) (wPairs wOlit nAig : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let tgtsBytes := ((wPairs + 1) / 2) * 8
  let need := 32 + 8 * wPairs + 8 * wOlit + tgtsBytes + 8 * nAig
  let tgtsPtr :=
    s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) + BitVec.ofNat 64 (8 * wOlit)
  array64 s.orig_aig b.origW ⋆
  bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
  array (t := i32) s.ht b.ht ⋆
  array64 s.out_pairs b.outW ⋆
  array (t := i32) s.lits_buf b.lits ⋆
  bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * wPairs)) tgtsPad ⋆
  bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) dimTail ⋆
  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
  bytesMem s.prob_ptr probBs ⋆ R

/-- Working heap invariant carried across the helper calls in `cec_check_equiv_art_cut*`. -/
@[expose] public def artGenWorkMem (s s' : CecCtxState) (b : CecBufs) (d : CecHybDescState)
    (probBs hintsBs : List UInt8) (hdPtr memBase memCap aigP olitP : BitVec 64)
    (M I A O : BitVec 32) (sub n2l l2n cone pairs olit tgts : List (BitVec 32))
    (aig : List (BitVec 64)) (tgtsPad dimTail : List UInt8)
    (wPairs wOlit nAig : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cecCtxMem s.work_base s' ⋆ array64 s.new_aig b.newW ⋆
  array (t := i32) s.subst sub ⋆
  array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
  array (t := i32) s.cone_buf cone ⋆
  arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
  array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
  array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs)) olit ⋆
  array (t := i32)
    (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) +
      BitVec.ofNat 64 (8 * wOlit)) tgts ⋆
  array64
    (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) +
      BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 (((wPairs + 1) / 2) * 8)) aig ⋆
  bytesMem s.hints_ptr hintsBs ⋆
  cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
  artGenConstMem s b probBs tgtsPad dimTail wPairs wOlit nAig R

public theorem wp_jnz_bool {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {b : Bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hf : b = false → wp Γ Q X f m) (ht : b = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.jnz (Arg.var b) t f) m :=
  ⟨ht, hf⟩

public theorem wp_ret_imm {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {v : Bool} {m : Mem 64} (h : Q (v, ()) m) :
    wp Γ Q X (Expr.ret (Arg.imm v, ())) m := by
  simpa only [wp, vals, Arg.val] using h

public theorem wp_hint_u32_art_gen {Γ : Env}
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {E R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (K : Tup Val [.bool, i32] → Expr Val Cont [.bool])
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ E ⋆ R) m)
    (hFail : (cecFullMem s b probBs hintsBs ⋆ E ⋆ R) m →
      wp Γ Q X (K (false, 0#32, ())) m)
    (hOk : ∀ v s' m',
      { s with hints_pos := s'.hints_pos } = s' →
      CecExecInv s' b probBs hintsBs orig ng outs →
      (cecFullMem s' b probBs hintsBs ⋆ E ⋆ R) m' →
      wp Γ Q X (K (true, v, ())) m') :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
        "cec_hint_u32" (Arg.var cxPtr, ()) K) m := by
  have hhints := hex.2.2.2.2.1
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints
  apply wp_call_of_spec; apply hHint; dsimp only [vals, Arg.val]
  refine ⟨s, hintsBs,
    array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
      array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
      array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
      bytesMem s.dimacs_buf b.dimBs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
      bytesMem s.prob_ptr probBs ⋆ E ⋆ R,
    hhints.1, hhints.2.2, ?_, ?_⟩
  · unfold cecFullMem at hm
    rw [cecArenaMem_eq_initTables, ← hcx] at hm
    exact sep_of_eq hm (by ac_rfl)
  · by_cases hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧
        4 ≤ s.hints_end.toNat - s.hints_pos.toNat
    · simp only [hrem]
      intro m' hm'
      let s' : CecCtxState := { s with hints_pos := s.hints_pos + 4#64 }
      have hstr' : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs :=
        streamReadable_advance hhints hrem.2
      have hex' := cecExecInv_after_hintsPos hex rfl (fun _ => hstr')
      have hmFull' : (cecFullMem s' b probBs hintsBs ⋆ E ⋆ R) m' := by
        unfold cecFullMem
        rw [cecArenaMem_eq_initTables, show s'.work_base = cxPtr from hcx.symm]
        dsimp only [s']
        exact sep_of_eq hm' (by ac_rfl)
      exact hOk _ s' m' rfl hex' hmFull'
    · simp only [hrem, ↓reduceIte]; exact hFail hm

public theorem cecFullMem_split_art_gen {s sCur : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap : BitVec 64}
    {wPairs wOlit nAig : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsCur : sCur = { s with hints_pos := sCur.hints_pos })
    (hdimLen : b.dimBs.length = s.dimacs_cap.toNat)
    (hneedLe : 32 + 8 * wPairs + 8 * wOlit + ((wPairs + 1) / 2) * 8 + 8 * nAig ≤ s.dimacs_cap.toNat)
    (hm : (cecFullMem sCur b probBs hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m) :
    ∃ aigP0 olitP0 M0 I0 A0 O0 pairs0 olit0 tgts0 tgtsPad aig0 dimTail,
      pairs0.length = 2 * wPairs ∧
      olit0.length = 2 * wOlit ∧
      tgts0.length = wPairs ∧
      tgtsPad.length = ((wPairs + 1) / 2) * 8 - 4 * wPairs ∧
      aig0.length = nAig ∧
      dimTail.length = s.dimacs_cap.toNat -
        (32 + 8 * wPairs + 8 * wOlit + ((wPairs + 1) / 2) * 8 + 8 * nAig) ∧
      artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP0 olitP0
        M0 I0 A0 O0 b.sub b.n2l b.l2n b.cone pairs0 olit0 tgts0 aig0 tgtsPad dimTail
        wPairs wOlit nAig R m := by
  have hmPrep :
      (bytesMem s.dimacs_buf b.dimBs ⋆
        (cecCtxMem s.work_base sCur ⋆ array64 s.orig_aig b.origW ⋆
          array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
          array (t := i32) s.node_to_local b.n2l ⋆
          array (t := i32) s.local_to_node b.l2n ⋆
          array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
          bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R)) m := by
    unfold cecFullMem cecArenaMem at hm; rw [hsCur] at hm ⊢; dsimp only at hm ⊢
    exact sep_of_eq hm (by ac_rfl)
  obtain ⟨aigP0, olitP0, M0, I0, A0, O0, pairs0, olit0, tgts0, tgtsPad,
    aig0, dimTail, hp0L, ho0L, ht0L, hpadL, ha0L, htailL, hmSplit⟩ :=
    dimBs_split_art_gen (wPairs := wPairs) (wOlit := wOlit) (nAig := nAig)
      (hdimLen ▸ hneedLe)
      (Nat.le_of_lt (hdimLen ▸ Nat.lt_trans s.dimacs_cap.isLt (by decide))) hmPrep
  rw [hdimLen] at htailL
  refine ⟨aigP0, olitP0, M0, I0, A0, O0, pairs0, olit0, tgts0, tgtsPad, aig0, dimTail,
    hp0L, ho0L, ht0L, hpadL, ha0L, htailL, ?_⟩
  unfold artGenWorkMem artGenConstMem; dsimp only at hmSplit ⊢
  exact sep_of_eq hmSplit (by ac_rfl)

public theorem art_gen_exit_clean
    {s s' : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {hdPtr memBase memCap aigP olitP : BitVec 64} {M I A O : BitVec 32}
    {sub' n2l' l2n' cone' pairs olit tgts : List (BitVec 32)}
    {tgtsPad dimTail : List UInt8} {aig : List (BitVec 64)}
    {wPairs wOlit nAig : Nat} {R : Mem 64 → Prop}
    {Q : Tup Val [.bool] → Mem 64 → Prop} {m' : Mem 64}
    (ok : Bool)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hs' : s' = { s with hints_pos := s'.hints_pos })
    (hSub : SubstInv s' sub')
    (hOk : SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat)
    (hN2l : LocalClearInv s.new_cap.toNat n2l')
    (hl2nL : l2n'.length = s.new_cap.toNat)
    (hconeL : cone'.length = s.new_cap.toNat)
    (hStr : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs)
    (hne : ¬ hintsBs.isEmpty)
    (hpL : pairs.length = 2 * wPairs) (hoL : olit.length = 2 * wOlit)
    (htL : tgts.length = wPairs)
    (hpadL : tgtsPad.length = ((wPairs + 1) / 2) * 8 - 4 * wPairs)
    (haL : aig.length = nAig)
    (htailL : dimTail.length =
      s.dimacs_cap.toNat - (32 + 8 * wPairs + 8 * wOlit + ((wPairs + 1) / 2) * 8 + 8 * nAig))
    (hneed : 32 + 8 * wPairs + 8 * wOlit + ((wPairs + 1) / 2) * 8 + 8 * nAig ≤ s.dimacs_cap.toNat)
    (hm' : artGenWorkMem s s' b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub' n2l' l2n' cone' pairs olit tgts aig tgtsPad dimTail wPairs wOlit nAig R m')
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) m',
      CecExecInv s' b' probBs hintsBs orig ng outs →
      s' = { s with hints_pos := s'.hints_pos } →
      (cecFullMem s' b' probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
      Q (ok, ()) m') :
    Q (ok, ()) m' := by
  unfold artGenWorkMem artGenConstMem at hm'
  dsimp only at hm'
  obtain ⟨dimBs', hdimL, hmJoin⟩ := dimBs_join_art_gen (descPtr := s.dimacs_buf)
    (aigP := aigP) (olitP := olitP) (M := M) (I := I) (A := A) (O := O) (m := m')
    (wPairs := wPairs) (wOlit := wOlit) (nAig := nAig)
    hpL hoL htL hpadL haL htailL hneed
    (R := cecCtxMem s.work_base s' ⋆ array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆
      array (t := i32) s.subst sub' ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
      array (t := i32) s.node_to_local n2l' ⋆ array (t := i32) s.local_to_node l2n' ⋆
      array (t := i32) s.cone_buf cone' ⋆ array (t := i32) s.lits_buf b.lits ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
      bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R)
    (by dsimp only; exact sep_of_eq hm' (by ac_rfl))
  have hex' := cecExecInv_after_art_cut hex hs' hSub hOk hN2l hl2nL hconeL hdimL hStr hne
  refine hQ ok s' { b with sub := sub', n2l := n2l', l2n := l2n', cone := cone', dimBs := dimBs' }
    m' hex' hs' ?_
  unfold cecFullMem cecArenaMem; rw [hs'] at hmJoin ⊢; dsimp only at hmJoin ⊢
  exact sep_of_eq hmJoin (by ac_rfl)

public theorem wp_art_gen_read_pairs_step {Γ : Env}
    (hReadPairs : Γ.Has "cec_art_read_pairs" cecArtReadPairsSpec)
    {cxPtr pairsArg : BitVec 64} {wPairs : BitVec 32} {wOlit nAig : Nat}
    {s sCur : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs0 olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hsCur : sCur = { s with hints_pos := sCur.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (hstr : StreamReadable sCur.hints_ptr sCur.hints_pos sCur.hints_end hintsBs)
    (hp0L : pairs0.length = 2 * wPairs.toNat)
    (hm : artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs0 olit tgts aig tgtsPad dimTail wPairs.toNat wOlit nAig R m)
    (hCont : ∀ okP cnt sNext pairs1 mNext,
      sNext = { s with hints_pos := sNext.hints_pos } →
      StreamReadable sNext.hints_ptr sNext.hints_pos sNext.hints_end hintsBs →
      pairs1.length = 2 * wPairs.toNat →
      (okP = true →
        ∀ j, j < 2 * wPairs.toNat → ∃ l, pairs1[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat) →
      artGenWorkMem s sNext b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs1 olit tgts aig tgtsPad dimTail wPairs.toNat wOlit nAig R mNext →
      wp Γ Q X (K (okP, cnt, ())) mNext) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i32]) (bs := [.bool, i32])
        "cec_art_read_pairs" (Arg.var cxPtr, Arg.var pairsArg, Arg.var wPairs, ()) K) m := by
  apply wp_call_of_spec; apply hReadPairs; dsimp only [vals, Arg.val]
  refine ⟨sCur, pairs0, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat) +
          BitVec.ofNat 64 (8 * wOlit)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat) +
          BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 (((wPairs.toNat + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail wPairs.toNat wOlit nAig R,
    hstr, hp0L, ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, hpArg, show sCur.hints_ptr = s.hints_ptr by rw [hsCur]]
    exact sep_of_eq hm (by ac_rfl)
  · intro okP cnt sNext pairs1 mNext hsNext hstrN hp1L hokP hmN
    have hsNext0 : sNext = { s with hints_pos := sNext.hints_pos } := by rw [hsNext, hsCur]
    refine hCont okP cnt sNext pairs1 mNext hsNext0 hstrN (by rw [hp1L, hp0L]) ?_ ?_
    · intro hok j hj
      obtain ⟨_, _, _, hbd⟩ := hokP hok
      obtain ⟨l, hpl, hlt⟩ := hbd j hj
      exact ⟨l, hpl, by rw [show sCur.new_len = s.new_len by rw [hsCur]] at hlt; exact hlt⟩
    · unfold artGenWorkMem
      rw [hcx, hpArg, show sCur.hints_ptr = s.hints_ptr by rw [hsCur]] at hmN
      exact sep_of_eq hmN (by ac_rfl)

public theorem wp_art_gen_map_cut_step {Γ : Env}
    (hMapCut : Γ.Has "cec_art_map_cut" cecArtMapCutSpec)
    {cxPtr : BitVec 64} {nCut : BitVec 32} {wPairs wOlit nAig : Nat}
    {s sCur : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hsCur : sCur = { s with hints_pos := sCur.hints_pos })
    (hnew1 : 1 ≤ s.new_len.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hn2lClr : LocalClearInv s.new_cap.toNat n2l) (hl2nL : l2n.length = s.new_cap.toNat)
    (hstr : StreamReadable sCur.hints_ptr sCur.hints_pos sCur.hints_end hintsBs)
    (hm : artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail wPairs wOlit nAig R m)
    (hCont : ∀ okM nv1 sNext n2l1 l2n1 mNext,
      sNext = { s with hints_pos := sNext.hints_pos } →
      StreamReadable sNext.hints_ptr sNext.hints_pos sNext.hints_end hintsBs →
      l2n1.length = s.new_cap.toNat →
      (okM = true → CutMapInv s.new_len.toNat s.new_cap.toNat nCut.toNat nv1.toNat n2l1 l2n1) →
      (okM = false → LocalClearInv s.new_cap.toNat n2l1) →
      artGenWorkMem s sNext b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l1 l2n1 cone pairs olit tgts aig tgtsPad dimTail wPairs wOlit nAig R mNext →
      wp Γ Q X (K (okM, nv1, ())) mNext) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [.bool, i32])
        "cec_art_map_cut" (Arg.var cxPtr, Arg.var nCut, ()) K) m := by
  have hnl : sCur.new_len = s.new_len := by rw [hsCur]
  have hnc : sCur.new_cap = s.new_cap := by rw [hsCur]
  apply wp_call_of_spec; apply hMapCut; dsimp only [vals, Arg.val]
  refine ⟨sCur, n2l, l2n, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) + BitVec.ofNat 64 (8 * wOlit)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) + BitVec.ofNat 64 (8 * wOlit) +
          BitVec.ofNat 64 (((wPairs + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail wPairs wOlit nAig R,
    by rw [hnl]; exact hnew1, by rw [hnl, hnc]; exact hnewLeCap,
    by rw [hnc]; exact hn2lClr, by rw [hnc]; exact hl2nL, hstr, ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, show sCur.node_to_local = s.node_to_local by rw [hsCur],
      show sCur.local_to_node = s.local_to_node by rw [hsCur],
      show sCur.hints_ptr = s.hints_ptr by rw [hsCur]]
    exact sep_of_eq hm (by ac_rfl)
  · intro okM nv1 sNext n2l1 l2n1 mNext hsNext hstrN hl2n1L hokM hfailM hmN
    have hsNext0 : sNext = { s with hints_pos := sNext.hints_pos } := by rw [hsNext, hsCur]
    rw [hnc] at hl2n1L
    refine hCont okM nv1 sNext n2l1 l2n1 mNext hsNext0 hstrN hl2n1L
      (fun h => by have := hokM h; rwa [hnl, hnc] at this)
      (fun h => by have := hfailM h; rwa [hnc] at this) ?_
    unfold artGenWorkMem
    rw [hcx, show sCur.node_to_local = s.node_to_local by rw [hsCur],
      show sCur.local_to_node = s.local_to_node by rw [hsCur],
      show sCur.hints_ptr = s.hints_ptr by rw [hsCur]] at hmN
    exact sep_of_eq hmN (by ac_rfl)

public theorem wp_art_gen_read_cone_step {Γ : Env}
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    {cxPtr : BitVec 64} {nCone : BitVec 32} {wPairs wOlit nAig : Nat}
    {s sCur : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hsCur : sCur = { s with hints_pos := sCur.hints_pos })
    (hstr : StreamReadable sCur.hints_ptr sCur.hints_pos sCur.hints_end hintsBs)
    (hconeL : cone.length = s.new_cap.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hm : artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail wPairs wOlit nAig R m)
    (hCont : ∀ okR sNext cone1 mNext,
      sNext = { s with hints_pos := sNext.hints_pos } →
      StreamReadable sNext.hints_ptr sNext.hints_pos sNext.hints_end hintsBs →
      cone1.length = s.new_cap.toNat →
      (okR = true → ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone1) →
      artGenWorkMem s sNext b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone1 pairs olit tgts aig tgtsPad dimTail wPairs wOlit nAig R mNext →
      wp Γ Q X (K (okR, ())) mNext) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [.bool])
        "cec_read_cone" (Arg.var cxPtr, Arg.var nCone, ()) K) m := by
  apply wp_call_of_spec; apply hReadCone; dsimp only [vals, Arg.val]
  refine ⟨sCur, hintsBs, cone,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) + BitVec.ofNat 64 (8 * wOlit)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) + BitVec.ofNat 64 (8 * wOlit) +
          BitVec.ofNat 64 (((wPairs + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail wPairs wOlit nAig R,
    hstr, by rw [show sCur.new_len = s.new_len by rw [hsCur], hconeL]; exact hnewLeCap, ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, show sCur.cone_buf = s.cone_buf by rw [hsCur],
      show sCur.hints_ptr = s.hints_ptr by rw [hsCur]]
    exact sep_of_eq hm (by ac_rfl)
  · intro okR sNext cone1 mNext hmN hcone1L hokR hfailR
    have hcases : sNext = { s with hints_pos := sNext.hints_pos } ∧
        StreamReadable sNext.hints_ptr sNext.hints_pos sNext.hints_end hintsBs := by
      cases okR
      · obtain ⟨hsN, hge, hle⟩ := hfailR rfl
        exact ⟨by rw [← hsN, hsCur], by rw [← hsN]; exact ⟨hge, hle, hstr.2.2⟩⟩
      · obtain ⟨hposN, hsN, hrcOk⟩ := hokR rfl
        refine ⟨by rw [← hsN, hsCur], ?_⟩
        rw [← hsN]; dsimp only
        have h4nc : 4 * nCone.toNat ≤ sCur.hints_end.toNat - sCur.hints_pos.toNat := by
          have := hrcOk.2.1; have := hstr.1; have := hstr.2.2; omega
        rw [hposN]; exact streamReadable_advance hstr h4nc
    refine hCont okR sNext cone1 mNext hcases.1 hcases.2 (hcone1L.trans hconeL) ?_ ?_
    · intro hok
      obtain ⟨_, _, hrcOk⟩ := hokR hok
      have hcb := hrcOk.2.2.1
      rwa [show sCur.n_pi = s.n_pi by rw [hsCur], show sCur.new_len = s.new_len by rw [hsCur]]
        at hcb
    · unfold artGenWorkMem
      rw [hcx, show sCur.cone_buf = s.cone_buf by rw [hsCur],
        show sCur.hints_ptr = s.hints_ptr by rw [hsCur]] at hmN
      exact sep_of_eq hmN (by ac_rfl)

public theorem wp_art_gen_clear_local_step {Γ : Env}
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    {cxPtr : BitVec 64} {nv : BitVec 32} {wPairs wOlit nAig : Nat}
    {s s' : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs' : s' = { s with hints_pos := s'.hints_pos })
    (hpm : ConePartialMap s.new_len.toNat s.new_cap.toNat nv.toNat n2l l2n)
    (hm : artGenWorkMem s s' b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail wPairs wOlit nAig R m)
    (hCont : ∀ n2l' m',
      LocalClearInv s.new_cap.toNat n2l' →
      artGenWorkMem s s' b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l' l2n cone pairs olit tgts aig tgtsPad dimTail wPairs wOlit nAig R m' →
      wp Γ Q X (K ()) m') :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [])
        "cec_clear_local" (Arg.var cxPtr, Arg.var nv, ()) K) m := by
  apply wp_call_of_spec; apply hClear; dsimp only [vals, Arg.val]
  refine ⟨s', n2l, l2n,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) + BitVec.ofNat 64 (8 * wOlit)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) + BitVec.ofNat 64 (8 * wOlit) +
          BitVec.ofNat 64 (((wPairs + 1) / 2) * 8)) aig ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail wPairs wOlit nAig R,
    by rw [show s'.new_len = s.new_len by rw [hs'],
      show s'.new_cap = s.new_cap by rw [hs']]; exact hpm, ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, show s'.node_to_local = s.node_to_local by rw [hs'],
      show s'.local_to_node = s.local_to_node by rw [hs']]
    exact sep_of_eq hm (by ac_rfl)
  · intro n2l' m' hclr hm'
    rw [show s'.new_cap = s.new_cap by rw [hs']] at hclr
    refine hCont n2l' m' hclr ?_
    unfold artGenWorkMem
    rw [hcx, show s'.node_to_local = s.node_to_local by rw [hs'],
      show s'.local_to_node = s.local_to_node by rw [hs']] at hm'
    exact sep_of_eq hm' (by ac_rfl)

public theorem wp_art_gen_build_cone_step {Γ : Env}
    (hBuildCone : Γ.Has "cec_art_build_cone" cecArtBuildConeSpec)
    {cxPtr aigArg : BitVec 64} {nCone nv1 : BitVec 32} {wPairs wOlit nCut nAux : Nat}
    {s sCur : CecCtxState} {b : CecBufs} {d : CecHybDescState} {ng : Aig}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig0 : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hsCur : sCur = { s with hints_pos := sCur.hints_pos })
    (haigArg : aigArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) +
        BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 (((wPairs + 1) / 2) * 8))
    (hnew : NewAigInv s b.newW ng)
    (hconeOk : ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone)
    (hcm : CutMapInv s.new_len.toNat s.new_cap.toNat nCut nv1.toNat n2l l2n)
    (ha0L : aig0.length = 1 + nCut + nCone.toNat + nAux)
    (hm : artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig0 tgtsPad dimTail
      wPairs wOlit (1 + nCut + nCone.toNat + nAux) R m)
    (hCont : ∀ okB nv2 n2l2 l2n2 aig1 mNext,
      l2n2.length = s.new_cap.toNat → aig1.length = 1 + nCut + nCone.toNat + nAux →
      (okB = true →
        CutConeInv s ng nCut nCone.toNat nv2.toNat n2l2 l2n2
          (aig1.take (1 + nCut + nCone.toNat))) →
      (okB = false → LocalClearInv s.new_cap.toNat n2l2) →
      artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l2 l2n2 cone pairs olit tgts aig1 tgtsPad dimTail
        wPairs wOlit (1 + nCut + nCone.toNat + nAux) R mNext →
      wp Γ Q X (K (okB, nv2, ())) mNext) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i32, i32]) (bs := [.bool, i32])
        "cec_art_build_cone" (Arg.var cxPtr, Arg.var aigArg, Arg.var nCone, Arg.var nv1, ()) K)
      m := by
  have hnl : sCur.new_len = s.new_len := by rw [hsCur]
  have hnc : sCur.new_cap = s.new_cap := by rw [hsCur]
  let aigPre := aig0.take (1 + nCut + nCone.toNat)
  let aigSuf := aig0.drop (1 + nCut + nCone.toNat)
  have haigPreL : aigPre.length = 1 + nCut + nCone.toNat := by simp [aigPre, ha0L]
  have haigSufL : aigSuf.length = nAux := by simp [aigSuf, ha0L]
  have hsp : array64 aigArg aig0 =
      (array64 aigArg aigPre ⋆
        array64 (aigArg + BitVec.ofNat 64 (8 * aigPre.length)) aigSuf) := by
    rw [← array64_append]; simp [aigPre, aigSuf]
  apply wp_call_of_spec; apply hBuildCone; dsimp only [vals, Arg.val]
  refine ⟨sCur, b.newW, aigPre, n2l, l2n, cone, ng, nCut,
    array64 (aigArg + BitVec.ofNat 64 (8 * aigPre.length)) aigSuf ⋆
      array (t := i32) s.subst sub ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) +
          BitVec.ofNat 64 (8 * wOlit)) tgts ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail wPairs wOlit (1 + nCut + nCone.toNat + nAux) R,
    by rw [hsCur]; exact hnew,
    by rw [show sCur.n_pi = s.n_pi by rw [hsCur], hnl]; exact hconeOk,
    by rw [hnl, hnc]; exact hcm, by rw [haigPreL, hcm.1], ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, show sCur.new_aig = s.new_aig by rw [hsCur],
      show sCur.node_to_local = s.node_to_local by rw [hsCur],
      show sCur.local_to_node = s.local_to_node by rw [hsCur],
      show sCur.cone_buf = s.cone_buf by rw [hsCur]]
    rw [← haigArg, hsp] at hm
    exact sep_of_eq hm (by ac_rfl)
  · intro okB nv2 n2l2 l2n2 aigPre' mNext hl2n2L haigPre'L hokB hfailB hmN
    rw [hnc] at hl2n2L
    let aig1 := aigPre' ++ aigSuf
    have haig1L : aig1.length = 1 + nCut + nCone.toNat + nAux := by
      simp [aig1, haigPre'L, haigPreL, haigSufL]
    have htake1 : aig1.take (1 + nCut + nCone.toNat) = aigPre' := by
      simp [aig1, List.take_left', haigPre'L, haigPreL]
    have hjoin : (array64 aigArg aigPre' ⋆
        array64 (aigArg + BitVec.ofNat 64 (8 * aigPre.length)) aigSuf) =
        array64 aigArg aig1 := by
      rw [← haigPre'L, ← array64_append]
    refine hCont okB nv2 n2l2 l2n2 aig1 mNext hl2n2L haig1L
      (fun h => by rw [htake1]; have := hokB h; rw [hsCur] at this; exact this)
      (fun h => by have := hfailB h; rwa [hnc] at this) ?_
    unfold artGenWorkMem
    rw [hcx, show sCur.new_aig = s.new_aig by rw [hsCur],
      show sCur.node_to_local = s.node_to_local by rw [hsCur],
      show sCur.local_to_node = s.local_to_node by rw [hsCur],
      show sCur.cone_buf = s.cone_buf by rw [hsCur]] at hmN
    rw [← haigArg, ← hjoin]
    exact sep_of_eq hmN (by ac_rfl)

public theorem wp_art_gen_read_targets_step {Γ : Env}
    (hReadTgts : Γ.Has "cec_art_read_targets" cecArtReadTargetsSpec)
    {cxPtr pairsArg tgtsArg : BitVec 64} {wPairs : BitVec 32} {wOlit nAig : Nat}
    {s sCur : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts0 : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hsCur : sCur = { s with hints_pos := sCur.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (htArg : tgtsArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat) + BitVec.ofNat 64 (8 * wOlit))
    (hw128 : wPairs.toNat ≤ 128) (hSub : SubstInv s sub)
    (hstr : StreamReadable sCur.hints_ptr sCur.hints_pos sCur.hints_end hintsBs)
    (hpL : pairs.length = 2 * wPairs.toNat) (ht0L : tgts0.length = wPairs.toNat)
    (hm : artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts0 aig tgtsPad dimTail wPairs.toNat wOlit nAig R m)
    (hCont : ∀ okT sNext tgts1 mNext,
      sNext = { s with hints_pos := sNext.hints_pos } →
      StreamReadable sNext.hints_ptr sNext.hints_pos sNext.hints_end hintsBs →
      tgts1.length = wPairs.toNat →
      (okT = true → CutTargetsOk s sub pairs tgts1 wPairs.toNat) →
      artGenWorkMem s sNext b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs olit tgts1 aig tgtsPad dimTail wPairs.toNat wOlit nAig R mNext →
      wp Γ Q X (K (okT, ())) mNext) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32]) (bs := [.bool])
        "cec_art_read_targets"
        (Arg.var cxPtr, Arg.var pairsArg, Arg.var tgtsArg, Arg.var wPairs, ()) K)
      m := by
  apply wp_call_of_spec; apply hReadTgts; dsimp only [vals, Arg.val]
  refine ⟨sCur, sub, pairs, tgts0, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.node_to_local n2l ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat)) olit ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat) +
          BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 (((wPairs.toNat + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail wPairs.toNat wOlit nAig R,
    hw128, by rw [hsCur]; exact hSub, hstr, hpL, ht0L, ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, show sCur.subst = s.subst by rw [hsCur],
      show sCur.hints_ptr = s.hints_ptr by rw [hsCur], hpArg, htArg]
    exact sep_of_eq hm (by ac_rfl)
  · intro okT sNext tgts1 mNext hsNext hstrN ht1L hokT hmN
    have hsNext0 : sNext = { s with hints_pos := sNext.hints_pos } := by rw [hsNext, hsCur]
    refine hCont okT sNext tgts1 mNext hsNext0 hstrN ht1L
      (fun h => by have := hokT h; rw [hsCur] at this; exact this) ?_
    unfold artGenWorkMem
    rw [hcx, show sCur.subst = s.subst by rw [hsCur],
      show sCur.hints_ptr = s.hints_ptr by rw [hsCur], hpArg, htArg] at hmN
    exact sep_of_eq hmN (by ac_rfl)

public theorem artGenWorkMem_unfold_desc
    {cxPtr dimBuf : BitVec 64} {s sCur : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP0 olitP0 : BitVec 64}
    {M0 I0 A0 O0 : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {wPairs wOlit nAig : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcx : cxPtr = s.work_base) (hdim : dimBuf = s.dimacs_buf)
    (hm : artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP0 olitP0 M0 I0 A0 O0
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail wPairs wOlit nAig R m) :
    (Eq ((toCecCtx sCur).toBytes.At cxPtr) ⋆
      cell64 dimBuf aigP0 ⋆ cell64 (dimBuf + 8#64) olitP0 ⋆
      cell (t := i32) (dimBuf + 16#64) M0 ⋆ cell (t := i32) (dimBuf + 20#64) I0 ⋆
      cell (t := i32) (dimBuf + 24#64) A0 ⋆ cell (t := i32) (dimBuf + 28#64) O0 ⋆
      cell64 hdPtr d.work_ptr ⋆ cell64 (hdPtr + 8#64) d.work_cap ⋆
      cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆ cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
      cell64 (hdPtr + 32#64) d.wasm_fuel ⋆ cell64 (hdPtr + 40#64) d.reserved ⋆
      region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem s.vm_ctx memBase memCap ⋆
      array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) + BitVec.ofNat 64 (8 * wOlit)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) + BitVec.ofNat 64 (8 * wOlit) +
          BitVec.ofNat 64 (((wPairs + 1) / 2) * 8)) aig ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      artGenConstMem s b probBs tgtsPad dimTail wPairs wOlit nAig R) m := by
  subst hdim
  unfold artGenWorkMem arAigDescMem cecHybExtraMem cecHybDescMem at hm
  rw [← hcx, cecCtxMem_eq_At] at hm
  exact sep_of_eq hm (by ac_rfl)

public theorem wp_art_gen_arisca_step {Γ : Env}
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec)
    {descArg vmArg fuelArg wpArg wcArg aigVal olitVal : BitVec 64} {modeArg : Arg Val i64}
    {M_bv nCut A_bv O_bv : BitVec 32} {wPairs wOlit nAnds nAig : Nat}
    {s sCur : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap : BitVec 64}
    {sub n2l l2n cone pairs olit tgts : List (BitVec 32)} {aig : List (BitVec 64)}
    {tgtsPad dimTail : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [i64] → Expr Val Cont [.bool]}
    (hm : artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigVal olitVal
      M_bv nCut A_bv O_bv sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail
      wPairs wOlit nAig R m)
    (hdescArg : descArg = s.dimacs_buf) (hmodeArg : modeArg.val = 2#64)
    (hvmArg : vmArg = s.vm_ctx) (hfuelArg : fuelArg = sCur.wasm_fuel)
    (hwpArg : wpArg = d.ar_work_ptr) (hwcArg : wcArg = d.ar_work_cap)
    (haigVal : aigVal =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) +
        BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 (((wPairs + 1) / 2) * 8))
    (holitVal : olitVal = s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs))
    (haL : aig.length = 1 + nCut.toNat + nAnds)
    (hoL : olit.length = 2 * wOlit)
    (hMNat : M_bv.toNat = nCut.toNat + nAnds)
    (hANat : A_bv.toNat = nAnds)
    (hONat : O_bv.toNat = 2 * wOlit)
    (hCont : ∀ ret mNext,
      (ret = 20#64 → ariscaCircuitProp 2#32
        (ariscaAigOfBitblast (cutAigOfWords nCut.toNat nAnds aig)
          (olit.map UInt32.ofBitVec))) →
      artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs) +
          BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 (((wPairs + 1) / 2) * 8))
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs))
        M_bv nCut A_bv O_bv sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail
        wPairs wOlit nAig R mNext →
      wp Γ Q X (K (ret, ())) mNext) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        "arisca_full_solve_and_check_aig"
        (Arg.var descArg, modeArg, Arg.var vmArg, Arg.var fuelArg,
          Arg.var wpArg, Arg.var wcArg, ()) K) m := by
  let olitPtr := s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs)
  let aigPtr := olitPtr + BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 (((wPairs + 1) / 2) * 8)
  let gExt := cutAigOfWords nCut.toNat nAnds aig
  let gAr := ariscaAigOfBitblast gExt (olit.map UInt32.ofBitVec)
  have hrep := cut_aux_aig_arraysRep (nCut := nCut.toNat) (nCone := nAnds) (nAux := 0)
    (olit := olit) haL
  have hM : M_bv.toNat = gAr.M := by
    dsimp only [gAr, gExt, ariscaAigOfBitblast, cutAigOfWords]
    rw [List.size_toArray, List.length_map, List.length_range, hMNat]
  have hA : A_bv.toNat = gAr.ands.length := by
    dsimp only [gAr, gExt, ariscaAigOfBitblast, cutAigOfWords]
    rw [List.length_map, Array.length_toList, List.size_toArray, List.length_map,
      List.length_range, hANat]
  have hO : O_bv.toNat = gAr.outs.length := by
    dsimp only [gAr, ariscaAigOfBitblast]
    rw [List.length_map, List.length_map, hoL, hONat]
  let RafterAr :=
    cecCtxMem s.work_base sCur ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
    array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
    array (t := i32) s.cone_buf cone ⋆ array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
    array (t := i32) (olitPtr + BitVec.ofNat 64 (8 * wOlit)) tgts ⋆
    bytesMem s.hints_ptr hintsBs ⋆ cecHybDescMem hdPtr d ⋆
    artGenConstMem s b probBs tgtsPad dimTail wPairs wOlit nAig R
  have hmWasm :
      (cecWasmMem s.vm_ctx memBase memCap ⋆
        (arAigDescMem s.dimacs_buf aigPtr olitPtr M_bv nCut A_bv O_bv ⋆
          array64 aigPtr aig ⋆ array (t := i32) olitPtr olit ⋆
          region d.ar_work_ptr d.ar_work_cap.toNat ⋆ RafterAr)) m := by
    rw [haigVal, holitVal] at hm
    unfold artGenWorkMem cecHybExtraMem at hm
    dsimp only [RafterAr, aigPtr, olitPtr]
    exact sep_of_eq hm (by ac_rfl)
  obtain ⟨memLen, hWasmPre⟩ := (cecWasmMem_sep_iff _ _ _ _ _).mp hmWasm
  apply wp_call_of_spec; apply hArisca; dsimp only [vals]
  rw [hmodeArg]; dsimp only [Arg.val]
  rw [hdescArg, hvmArg, hfuelArg, hwpArg, hwcArg]
  refine ⟨gAr, aig, olit, aigPtr, olitPtr, memBase, memLen, memCap,
    M_bv, nCut, A_bv, O_bv, RafterAr, hrep, hM, rfl, hA, hO, hWasmPre, ?_⟩
  intro ret mNext hret hWasmPost
  obtain ⟨memLen', _, hWasmPost'⟩ := hWasmPost
  have hmBack := (cecWasmMem_sep_iff _ _ _ _ _).mpr ⟨memLen', hWasmPost'⟩
  refine hCont ret mNext (fun h => (hret h).2) ?_
  unfold artGenWorkMem cecHybExtraMem
  dsimp only [RafterAr, aigPtr, olitPtr] at hmBack
  exact sep_of_eq hmBack (by ac_rfl)

public theorem wp_art_gen_commit_step {Γ : Env}
    (hCommit : Γ.Has "cec_art_commit" cecArtCommitSpec)
    {cxPtr pairsArg tgtsArg : BitVec 64} {wPairs : BitVec 32} {wOlit nAig : Nat}
    {s sCur : CecCtxState} {b : CecBufs} {d : CecHybDescState} {orig ng : Aig}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hsCur : sCur = { s with hints_pos := sCur.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (htArg : tgtsArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat) + BitVec.ofNat 64 (8 * wOlit))
    (hw128 : wPairs.toNat ≤ 128) (hngLen : s.new_len.toNat = ng.A + 1 + ng.nodes.size)
    (hSub : SubstInv s sub)
    (hOk : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (hTgts : CutTargetsOk s sub pairs tgts wPairs.toNat)
    (hpL : pairs.length = 2 * wPairs.toNat)
    (hequiv : ∀ j, j < wPairs.toNat → ∃ l r,
      pairs[j]? = some l ∧ pairs[wPairs.toNat + j]? = some r ∧
      r.toNat / 2 < s.new_len.toNat ∧
      ∀ ρ : Nat → Bool, ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r))
    (hm : artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail wPairs.toNat wOlit nAig R m)
    (hCont : ∀ sub1 mNext,
      SubstInv sCur sub1 →
      SubstOk orig ng (sub1.map UInt32.ofBitVec).toArray sCur.cur.toNat →
      artGenWorkMem s sCur b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub1 n2l l2n cone pairs olit tgts aig tgtsPad dimTail wPairs.toNat wOlit nAig R mNext →
      wp Γ Q X (K ()) mNext) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32]) (bs := [])
        "cec_art_commit"
        (Arg.var cxPtr, Arg.var pairsArg, Arg.var tgtsArg, Arg.var wPairs, ()) K)
      m := by
  apply wp_call_of_spec; apply hCommit; dsimp only [vals, Arg.val]
  refine ⟨sCur, sub, pairs, tgts, orig, ng,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.node_to_local n2l ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat)) olit ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat) +
          BitVec.ofNat 64 (8 * wOlit) + BitVec.ofNat 64 (((wPairs.toNat + 1) / 2) * 8)) aig ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail wPairs.toNat wOlit nAig R,
    hw128, by rw [hsCur]; exact hngLen, by rw [hsCur]; exact hSub, by rw [hsCur]; exact hOk,
    by rw [hsCur]; exact hTgts, hpL,
    by rw [show sCur.new_len = s.new_len by rw [hsCur]]; exact hequiv,
    ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, show sCur.subst = s.subst by rw [hsCur], hpArg, htArg]
    exact sep_of_eq hm (by ac_rfl)
  · intro sub1 mNext hsub1 hsok1 hmN
    refine hCont sub1 mNext hsub1 hsok1 ?_
    unfold artGenWorkMem
    rw [hcx, show sCur.subst = s.subst by rw [hsCur], hpArg, htArg] at hmN
    exact sep_of_eq hmN (by ac_rfl)

public theorem bv64_tgts_bytes_eq (w : BitVec 32) (hw : w.toNat ≤ 128) :
    ((w.setWidth 64 + (1 : BitVec 64)) >>> (1 : BitVec 64)) * (8 : BitVec 64) =
      BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (((w.toNat % 2 ^ 64 + 1) % 2 ^ 64) >>> 1) * 8 % 2 ^ 64 = _
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : w.toNat + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (w.toNat + 1) / 2 * 8 < 2 ^ 64)]

public theorem bv64_8_mul_w_eq (w : BitVec 32) (hw : w.toNat ≤ 128) :
    (8 : BitVec 64) * w.setWidth 64 = BitVec.ofNat 64 (8 * w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change 8 * (w.toNat % 2 ^ 64) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * w.toNat < 2 ^ 64)]

public theorem bv64_pairs_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2) :
    b1 + (32 : BitVec 64) = b2 + 32#64 := by rw [hb]; rfl

public theorem bv64_olit_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2) {w : BitVec 32}
    (hw : w.toNat ≤ 128) :
    b1 + (32 : BitVec 64) + (8 : BitVec 64) * w.setWidth 64 =
      b2 + 32#64 + BitVec.ofNat 64 (8 * w.toNat) := by
  rw [bv64_pairs_ptr_eq hb, bv64_8_mul_w_eq w hw]

public theorem bv64_gen_tgts_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2)
    {wPairs wOlitBv : BitVec 32} {wOlit : Nat}
    (hwP : wPairs.toNat ≤ 128) (hwO : wOlit ≤ 128) (hEq : wOlitBv.toNat = wOlit) :
    b1 + (32 : BitVec 64) + (8 : BitVec 64) * wPairs.setWidth 64 +
      (8 : BitVec 64) * wOlitBv.setWidth 64 =
      b2 + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat) + BitVec.ofNat 64 (8 * wOlit) := by
  rw [bv64_olit_ptr_eq hb hwP, bv64_8_mul_w_eq wOlitBv (hEq ▸ hwO), hEq]

public theorem bv64_gen_aig_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2)
    {wPairs wOlitBv : BitVec 32} {wOlit : Nat}
    (hwP : wPairs.toNat ≤ 128) (hwO : wOlit ≤ 128) (hEq : wOlitBv.toNat = wOlit) :
    b1 + (32 : BitVec 64) + (8 : BitVec 64) * wPairs.setWidth 64 +
      (8 : BitVec 64) * wOlitBv.setWidth 64 +
      ((wPairs.setWidth 64 + (1 : BitVec 64)) >>> (1 : BitVec 64)) * (8 : BitVec 64) =
      b2 + 32#64 + BitVec.ofNat 64 (8 * wPairs.toNat) + BitVec.ofNat 64 (8 * wOlit) +
        BitVec.ofNat 64 (((wPairs.toNat + 1) / 2) * 8) := by
  rw [bv64_gen_tgts_ptr_eq hb hwP hwO hEq, bv64_tgts_bytes_eq wPairs hwP]

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
