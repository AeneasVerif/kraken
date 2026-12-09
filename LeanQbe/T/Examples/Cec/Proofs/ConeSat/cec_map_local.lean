/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_map_local
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_map_local` (`Cec.Proofs.ConeSat.cec_map_local`)

Proves `cec_map_local_wp` (`Γ`-parametric `Func.wp` soundness for `cec_map_local`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure `ConePartialMap` & Index Helpers -/

private theorem mem_erase_ne_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x y : α} (hnd : xs.Nodup) (hy : y ∈ xs.erase x) :
    y ≠ x ∧ y ∈ xs := by
  induction xs with
  | nil => simp at hy
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.erase_cons] at hy
    split at hy
    · rename_i h
      have hax : a = x := beq_iff_eq.mp h
      subst hax
      exact ⟨fun heq => hnd.1 (heq ▸ hy), List.mem_cons_of_mem _ hy⟩
    · rename_i h
      have hne : a ≠ x := fun heq => h (beq_iff_eq.mpr heq)
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨hne, by simp⟩
      · obtain ⟨hne', hm'⟩ := ih hnd.2 hy'
        exact ⟨hne', List.mem_cons_of_mem _ hm'⟩

private theorem nodup_lt_length_le :
    ∀ (m : Nat) (ys : List Nat), ys.Nodup → (∀ y ∈ ys, y < m) → ys.length ≤ m := by
  intro m
  induction m with
  | zero =>
    intro ys _ hlt
    cases ys with
    | nil => simp
    | cons y _ => exact absurd (hlt y (by simp)) (by omega)
  | succ m ih =>
    intro ys hnd hlt
    by_cases hm : m ∈ ys
    · let ys1 := ys.erase m
      have hnd1 : ys1.Nodup := List.Nodup.erase m hnd
      have hlt1 : ∀ y ∈ ys1, y < m := by
        intro y hy
        obtain ⟨hne, hy'⟩ := mem_erase_ne_of_nodup hnd hy
        have := hlt y hy'
        omega
      have hlen1 : ys1.length = ys.length - 1 := List.length_erase_of_mem hm
      have hle1 := ih ys1 hnd1 hlt1
      cases ys with
      | nil => simp at hm
      | cons _ _ => simp only [List.length_cons] at hlen1 ⊢; omega
    · exact Nat.le_succ_of_le (ih ys hnd fun y hy => by
        have := hlt y hy
        have hne : y ≠ m := fun h => hm (h ▸ hy)
        omega)

private theorem nodup_map_on_list {α β : Type} {f : α → β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb])⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have hxy := hinj y (by simp [hy]) x (by simp) heq
    exact hnd.1 (hxy ▸ hy)

private theorem conePartialMap_lookup_lt {newLen newCap nv : Nat}
    {n2l l2n : List (BitVec 32)} (hpm : ConePartialMap newLen newCap nv n2l l2n)
    (hcap_lt : newCap < 2 ^ 32) {nd : Nat} (hnd : nd < newCap) {v : BitVec 32}
    (hn2l : n2l[nd]? = some v) (hne : v ≠ cecNone32) :
    ∃ k < nv, l2n[k]? = some (BitVec.ofNat 32 nd) ∧ v = BitVec.ofNat 32 k := by
  rcases hpm with ⟨_, _, hnv, hcap, hfwd, _, hnone⟩
  by_cases hex : ∃ k, k < nv ∧ l2n[k]? = some (BitVec.ofNat 32 nd)
  · rcases hex with ⟨k, hk, hlk⟩
    obtain ⟨nd', hlk', hnd'_lt, hn2l'⟩ := hfwd k hk
    rw [hlk] at hlk'
    injection hlk' with hnd_eq
    have hto : nd'.toNat = nd := by
      have : nd'.toNat = (BitVec.ofNat 32 nd).toNat := by rw [← hnd_eq]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    rw [hto, hn2l] at hn2l'
    injection hn2l' with hv_eq
    exact ⟨k, hk, hlk, hv_eq⟩
  · have hall : ∀ k < nv, l2n[k]? ≠ some (BitVec.ofNat 32 nd) := by
      intro k hk h
      exact hex ⟨k, hk, h⟩
    have hn := hnone nd hnd hall
    rw [hn2l] at hn
    injection hn with h
    exact absurd h hne

private theorem conePartialMap_none_nv_lt {newLen newCap nv : Nat}
    {n2l l2n : List (BitVec 32)} (hpm : ConePartialMap newLen newCap nv n2l l2n)
    (hcap_lt : newCap < 2 ^ 32) {nd : Nat} (hnd : nd < newLen)
    (hn2l : n2l[nd]? = some cecNone32) :
    nv < newLen := by
  rcases hpm with ⟨hn2l_len, hl2n_len, hnv_le, hcap_le, hfwd, hinj, _⟩
  by_cases hlt : nv < newLen
  · exact hlt
  · exfalso
    have hnv_eq : nv = newLen := by omega
    let ys : List Nat := (List.range newLen).map fun k => (l2n[k]?.getD 0#32).toNat
    have hys_nd : ys.Nodup := by
      refine nodup_map_on_list List.nodup_range ?_
      intro k1 hk1 k2 hk2 heq
      rw [List.mem_range] at hk1 hk2
      by_cases heqk : k1 = k2
      · exact heqk
      · exfalso
        obtain ⟨nd1, h1, _, _⟩ := hfwd k1 (by omega)
        obtain ⟨nd2, h2, _, _⟩ := hfwd k2 (by omega)
        have heq' : nd1.toNat = nd2.toNat := by simpa [h1, h2] using heq
        have hbv : nd1 = nd2 := BitVec.eq_of_toNat_eq heq'
        exact hinj k1 k2 (by omega) (by omega) heqk (by rw [h1, h2, hbv])
    have hys_lt : ∀ y ∈ ys, y < newLen := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      obtain ⟨nd1, h1, hlt1, _⟩ := hfwd k (by omega)
      simpa [h1] using hlt1
    have hnd_nin : nd ∉ ys := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨k, hk, heq⟩
      rw [List.mem_range] at hk
      obtain ⟨nd1, h1, hlt1, hn1⟩ := hfwd k (by omega)
      have hnd1 : nd1.toNat = nd := by simpa [h1] using heq
      rw [hnd1, hn2l] at hn1
      injection hn1 with hbv
      have hcec : (BitVec.ofNat 32 k).toNat = cecNone32.toNat := by rw [hbv]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hcec
      have hcec_val : cecNone32.toNat = 4294967295 := rfl
      omega
    have hcons_nd : (nd :: ys).Nodup := List.nodup_cons.mpr ⟨hnd_nin, hys_nd⟩
    have hcons_lt : ∀ y ∈ (nd :: ys), y < newLen := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hnd
      · exact hys_lt y hy'
    have hle := nodup_lt_length_le newLen (nd :: ys) hcons_nd hcons_lt
    simp [ys] at hle
    omega

private theorem conePartialMap_insert {newLen newCap nv : Nat}
    {n2l l2n : List (BitVec 32)} (hpm : ConePartialMap newLen newCap nv n2l l2n)
    (hcap_lt : newCap < 2 ^ 32) {nd : BitVec 32} (hnd : nd.toNat < newLen)
    (hn2l : n2l[nd.toNat]? = some cecNone32) :
    ConePartialMap newLen newCap (nv + 1)
      (n2l.set nd.toNat (BitVec.ofNat 32 nv)) (l2n.set nv nd) := by
  have hnv_lt := conePartialMap_none_nv_lt hpm hcap_lt hnd hn2l
  rcases hpm with ⟨hn2l_len, hl2n_len, hnv_le, hcap_le, hfwd, hinj, hnone⟩
  refine ⟨by simp [hn2l_len], by simp [hl2n_len], by omega, hcap_le, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkn : k = nv
    · subst hkn
      refine ⟨nd, ?_, hnd, ?_⟩
      · rw [List.getElem?_set_self (by omega)]
      · rw [List.getElem?_set_self (by omega)]
    · have hk' : k < nv := by omega
      obtain ⟨nd', hlk, hnd'_lt, hn2l'⟩ := hfwd k hk'
      have hne_nd : nd.toNat ≠ nd'.toNat := by
        intro heq
        rw [← heq, hn2l] at hn2l'
        injection hn2l' with hbv
        have hk_eq : (BitVec.ofNat 32 k).toNat = cecNone32.toNat := by rw [← hbv]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk_eq
        have hcec_val : cecNone32.toNat = 4294967295 := rfl
        omega
      refine ⟨nd', ?_, hnd'_lt, ?_⟩
      · rw [List.getElem?_set_ne (by omega)]; exact hlk
      · rw [List.getElem?_set_ne hne_nd]; exact hn2l'
  · intro k1 k2 hk1 hk2 hne hsame
    by_cases h1 : k1 = nv
    · rw [h1] at hsame
      have hk2' : k2 < nv := by omega
      obtain ⟨nd2, h2, _, hn2⟩ := hfwd k2 hk2'
      rw [List.getElem?_set_self (by omega), List.getElem?_set_ne (by omega)] at hsame
      rw [← hsame] at h2
      injection h2 with hnd_eq
      have hto : nd2.toNat = nd.toNat := by rw [← hnd_eq]
      rw [hto, hn2l] at hn2
      injection hn2 with hbv
      have hcec : cecNone32.toNat = (BitVec.ofNat 32 k2).toNat := by rw [hbv]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hcec
      have hcec_val : cecNone32.toNat = 4294967295 := rfl
      omega
    · by_cases h2 : k2 = nv
      · rw [h2] at hsame
        have hk1' : k1 < nv := by omega
        obtain ⟨nd1, h1', _, hn1⟩ := hfwd k1 hk1'
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)] at hsame
        rw [hsame] at h1'
        injection h1' with hnd_eq
        have hto : nd1.toNat = nd.toNat := by rw [← hnd_eq]
        rw [hto, hn2l] at hn1
        injection hn1 with hbv
        have hcec : cecNone32.toNat = (BitVec.ofNat 32 k1).toNat := by rw [hbv]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hcec
        have hcec_val : cecNone32.toNat = 4294967295 := rfl
        omega
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hsame
        exact hinj k1 k2 (by omega) (by omega) hne hsame
  · intro nd' hnd' hall
    have hnd_ne : nd' ≠ nd.toNat := by
      intro heq
      have hmem := hall nv (by omega)
      rw [List.getElem?_set_self (by omega)] at hmem
      apply hmem
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [List.getElem?_set_ne (Ne.symm hnd_ne)]
    refine hnone nd' hnd' fun k hk => ?_
    have hmem := hall k (by omega)
    rwa [List.getElem?_set_ne (by omega)] at hmem

private theorem ml_fit4 {n : Nat} (h : n < 2 ^ 32) : 4 * n ≤ 2 ^ 64 := by omega
private theorem ml_lt_len {a b c d : Nat} (h1 : a < b) (h2 : b ≤ c) (h3 : d = c) : a < d := by omega
private theorem ml_bv32_add1_lt {nv nl nc : Nat} {x : BitVec 32} (hx : x.toNat = nv)
    (h1 : nv < nl) (h2 : nl ≤ nc) (h3 : nc < 2 ^ 32) :
    (x + 1#32).toNat = nv + 1 ∧ nv < nv + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, hx,
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, Nat.lt_succ_self _⟩
private theorem ml_ne_of_lt {k nv : Nat} (h : k < nv) : nv ≠ k := by omega
private theorem ml_ofNat32_toNat {k nv nl nc : Nat} (h1 : k < nv) (h2 : nv ≤ nl)
    (h3 : nl ≤ nc) (h4 : nc < 2 ^ 32) : (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## `cec_map_local_wp` -/

/-- WP soundness proof for `cec_map_local` against `cecMapLocalSpec`. -/
public theorem cec_map_local_wp (Γ : Env) :
    ∀ xs m Q X, cecMapLocalSpec xs m Q X → Func.wp Γ cec_map_local_body xs m Q X := by
  rintro ⟨cxPtr, lit, nv, ⟨⟩⟩ m Q X ⟨s, n2l, l2n, R, hlit_lt, hpm, hm, hpost⟩
  have hpm_copy := hpm
  rcases hpm with ⟨hn2l_len, hl2n_len, hnv_le, hcap_le, hfwd, hinj, hnone⟩
  have hcap_lt : s.new_cap.toNat < 2 ^ 32 := s.new_cap.isLt
  have hnd_lt_cap : (lit >>> 1).toNat < n2l.length := ml_lt_len hlit_lt hcap_le hn2l_len
  have hn2l_fit : 4 * n2l.length ≤ 2 ^ 64 := hn2l_len.symm ▸ ml_fit4 hcap_lt
  have hl2n_fit : 4 * l2n.length ≤ 2 ^ 64 := hl2n_len.symm ▸ ml_fit4 hcap_lt
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_map_local_body
  sym =>
    fsteps
    · tactic =>
        have hidx : (lit >>> 1).toNat = lit.toNat / 2 ^ 1 := by
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hn2l_eq : n2l[(lit >>> 1).toNat]? = some cecNone32 := by
          rw [List.getElem?_eq_getElem hnd_lt_cap]
          have hval : n2l[(lit >>> 1).toNat] = cecNone32 := by
            simpa [hidx, cecNone32] using hc
          rw [hval]
        have hnv_lt := conePartialMap_none_nv_lt hpm_copy hcap_lt hlit_lt hn2l_eq
        have hnv_l2n : nv.toNat < l2n.length := ml_lt_len hnv_lt hcap_le hl2n_len
        sym =>
          fsteps
          tactic =>
            subst_vars
            have hpm' := conePartialMap_insert hpm_copy hcap_lt hlit_lt hn2l_eq
            have ⟨hnv1, hnvLt1⟩ := ml_bv32_add1_lt rfl hnv_lt hcap_le hcap_lt
            have hnv_bv : BitVec.ofNat 32 nv.toNat = nv := BitVec.eq_of_toNat_eq (by simp)
            rw [hnv_bv, ← hnv1] at hpm'
            refine hpost ((nv <<< 1#32) ||| (lit &&& 1#32)) (nv + 1#32)
              (n2l.set (lit >>> 1).toNat nv) (l2n.set nv.toNat (lit >>> 1)) _
              hpm' ⟨nv, List.getElem?_set_self hnd_lt_cap, hnv1.symm ▸ hnvLt1, rfl⟩ ?_ ?_ ?_
            · intro k hk
              rw [List.getElem?_set_ne (ml_ne_of_lt hk)]
            · intro nd hnd hne
              rw [List.getElem?_set_ne (Ne.symm hne)]
            · rw [cecCtxMem_eq_At]
              framecalc
    · tactic =>
        have hidx : (lit >>> 1).toNat = lit.toNat / 2 ^ 1 := by
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hget : n2l[(lit >>> 1).toNat]? = some (n2l[(lit >>> 1).toNat]'hnd_lt_cap) :=
          List.getElem?_eq_getElem hnd_lt_cap
        have hne : n2l[(lit >>> 1).toNat]'hnd_lt_cap ≠ cecNone32 := by
          intro h
          apply hc
          simpa [hidx, cecNone32] using h
        obtain ⟨k, hk, _, hv_eq⟩ := conePartialMap_lookup_lt hpm_copy hcap_lt
          (Nat.lt_of_lt_of_le hlit_lt hcap_le) hget hne
        have hv_lt : (n2l[(lit >>> 1).toNat]'hnd_lt_cap).toNat < nv.toNat := by
          rw [hv_eq, ml_ofNat32_toNat hk hnv_le hcap_le hcap_lt]
          exact hk
        refine hpost _ nv n2l l2n m hpm_copy ⟨n2l[(lit >>> 1).toNat]'hnd_lt_cap, hget, hv_lt, rfl⟩
          (fun _ _ => rfl) (fun _ _ _ => rfl) ?_
        rw [cecCtxMem_eq_At]
        exact hm

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
