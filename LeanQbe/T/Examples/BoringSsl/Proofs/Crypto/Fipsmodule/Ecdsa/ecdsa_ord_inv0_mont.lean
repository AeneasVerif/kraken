/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `ecdsa_ord_inv0_mont`

Proves `ecdsa_ord_inv0_mont_wp` against `ecdsaOrdInv0MontSpec ro`, refining the 27-step Brian Smith
Fermat addition chain `Ref.ordMontInvChain` modulo `n256` with 448-byte `tbl[56]` stack scrub.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option maxRecDepth 4096
-- preflight: allow-maxhb: 27-step Brian Smith Fermat addition chain WP proof mod n256
set_option maxHeartbeats 800000

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

/-- 14-slot table predicate (`tbl[56]` = 14 × 4-limb `u64` entries at `p + 32*k`). -/
private def tblMemAux (p : BitVec 64) : Nat → List (List (BitVec 64)) → Mem 64 → Prop
  | _, [] => emp
  | off, s :: rest => array64 (p + BitVec.ofNat 64 off) s ⋆ tblMemAux p (off + 32) rest

private def tblMem (p : BitVec 64) (slots : List (List (BitVec 64))) : Mem 64 → Prop :=
  tblMemAux p 0 slots

private theorem tblMemAux_focus : ∀ (off : Nat) (slots : List (List (BitVec 64))) (k : Nat)
    (hk : k < slots.length) (p : BitVec 64),
    ∃ F : Mem 64 → Prop,
      tblMemAux p off slots = (array64 (p + BitVec.ofNat 64 (off + 32 * k)) (slots[k]'hk) ⋆ F) ∧
      ∀ s' : List (BitVec 64),
        tblMemAux p off (slots.set k s') = (array64 (p + BitVec.ofNat 64 (off + 32 * k)) s' ⋆ F)
  | off, [], _, hk, _ => by simp at hk
  | off, s :: rest, 0, _, p => by
    refine ⟨tblMemAux p (off + 32) rest, ?_, fun s' => ?_⟩
    · simp [tblMemAux]
    · simp [tblMemAux]
  | off, s :: rest, k + 1, hk, p => by
    obtain ⟨F, h1, h2⟩ := tblMemAux_focus (off + 32) rest k (by simp at hk; omega) p
    refine ⟨array64 (p + BitVec.ofNat 64 off) s ⋆ F, ?_, fun s' => ?_⟩
    · have hadd : off + 32 * (k + 1) = off + 32 + 32 * k := by omega
      simp only [tblMemAux, List.getElem_cons_succ, h1, hadd]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    · have hadd : off + 32 * (k + 1) = off + 32 + 32 * k := by omega
      simp only [List.set_cons_succ, tblMemAux, h2 s', hadd]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem region448_to_tblMem (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 448 ⋆ R) m) :
    ∃ slots : List (List (BitVec 64)), slots.length = 14 ∧ (∀ s ∈ slots, s.length = 4) ∧
      (tblMem p slots ⋆ R) m := by
  have hgo : ∀ (n off : Nat) {F : Mem 64 → Prop}, off + 32 * n ≤ 448 →
      (region (p + BitVec.ofNat 64 off) (32 * n) ⋆ F) m →
      ∃ slots : List (List (BitVec 64)), slots.length = n ∧ (∀ s ∈ slots, s.length = 4) ∧
        (tblMemAux p off slots ⋆ F) m := by
    intro n; induction n with
    | zero =>
      intro off F _ h
      refine ⟨[], rfl, by simp, ?_⟩
      unfold tblMemAux; exact sep_mono (fun mx hx => region_len0 _ 0 rfl mx hx) h
    | succ n ih =>
      intro off F hle h
      have hsp : region (p + BitVec.ofNat 64 off) (32 * (n + 1)) =
          (region (p + BitVec.ofNat 64 off) 32 ⋆
            region (p + BitVec.ofNat 64 (off + 32)) (32 * n)) := by
        have h1 := region_split (a := p + BitVec.ofNat 64 off) (n1 := 32) (n2 := 32 * n) (by omega)
        have haddr : p + BitVec.ofNat 64 off + BitVec.ofNat 64 32 = p + BitVec.ofNat 64 (off +
          32) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [show 32 + 32 * n = 32 * (n + 1) by omega, haddr] at h1; exact h1
      rw [hsp] at h
      obtain ⟨a0, a1, a2, a3, ha⟩ := region32_to_array64 (by fperm h : (region (p +
        BitVec.ofNat 64 off) 32 ⋆ _) m)
      obtain ⟨rest, hrl, hrb, hrec⟩ := ih (off + 32) (F := array64 (p + BitVec.ofNat 64 off) [a0,
        a1, a2, a3] ⋆ F)
        (by omega) (by fperm ha)
      refine ⟨[a0, a1, a2, a3] :: rest, by simp [hrl], ?_, ?_⟩
      · intro s hs; simp at hs; rcases hs with rfl | hs
        · rfl
        · exact hrb s hs
      · unfold tblMemAux; fperm hrec
  have hm0 : (region (p + BitVec.ofNat 64 0) (32 * 14) ⋆ R) m := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hm
  exact hgo 14 0 (by decide) hm0

private theorem tblMem_to_region448 (p : BitVec 64) {slots : List (List (BitVec 64))}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : slots.length = 14) (hb : ∀ s ∈ slots, s.length = 4)
    (hm : (tblMem p slots ⋆ R) m) : (region p 448 ⋆ R) m := by
  have hgo : ∀ (off : Nat) (ss : List (List (BitVec 64))) {F : Mem 64 → Prop},
      off + 32 * ss.length ≤ 448 → (∀ s ∈ ss, s.length = 4) →
      (tblMemAux p off ss ⋆ F) m → (region (p + BitVec.ofNat 64 off) (32 * ss.length) ⋆ F) m := by
    intro off ss; induction ss generalizing off with
    | nil =>
      intro F _ _ h; unfold tblMemAux at h
      exact sep_mono (fun mx hx => region_zero_of_emp _ 0 rfl mx hx) h
    | cons s rest ih =>
      intro F hle hsb h
      unfold tblMemAux at h
      have hs4 : s.length = 4 := hsb s List.mem_cons_self
      have h1 := array64_to_region_sep (xs := s) (by rw [hs4]) (by decide) (by fperm h)
      have h2 := ih (off + 32) (F := region (p + BitVec.ofNat 64 off) 32 ⋆ F)
        (by simp at hle; omega) (fun t ht => hsb t (List.mem_cons_of_mem _ ht)) (by fperm h1)
      have hsp : region (p + BitVec.ofNat 64 off) (32 * (rest.length + 1)) =
          (region (p + BitVec.ofNat 64 off) 32 ⋆
            region (p + BitVec.ofNat 64 (off + 32)) (32 * rest.length)) := by
        have h3 := region_split (a := p + BitVec.ofNat 64 off) (n1 := 32) (n2 := 32 * rest.length)
          (by simp only [List.length_cons] at hle; omega)
        have haddr : p + BitVec.ofNat 64 off + BitVec.ofNat 64 32 = p + BitVec.ofNat 64 (off +
          32) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [show 32 + 32 * rest.length = 32 * (rest.length + 1) by omega, haddr] at h3; exact h3
      simp only [List.length_cons, hsp]; fperm h2
  have h := hgo 0 slots (by omega) hb hm
  rw [hl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  exact h

private theorem tblMem_ramReadable {p : BitVec 64}
    {slots : List (List (BitVec 64))} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Nat} (hk : k < slots.length) (hs4 : (slots[k]'hk).length = 4)
    (hm : (tblMem p slots ⋆ F) m) :
    ∃ R1, (Eq ((bytes64 (slots[k]'hk)).At (p + BitVec.ofNat 64 (32 * k))) ⋆ R1) m := by
  obtain ⟨Ft, hEq, _⟩ := tblMemAux_focus 0 slots k hk p
  unfold tblMem at hm; rw [hEq, Nat.zero_add] at hm
  exact ⟨Ft ⋆ F, array64_to_bytes_sep (by rw [hs4]; decide) (by fperm hm)⟩

private theorem tblMem_bytesReadable {ro : RoState} {p : BitVec 64}
    {slots : List (List (BitVec 64))} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Nat} (hk : k < slots.length) (hs4 : (slots[k]'hk).length = 4)
    (hm : (tblMem p slots ⋆ F) m) :
    BytesReadable ro m (p + BitVec.ofNat 64 (32 * k)) (bytes64 (slots[k]'hk)) :=
  Or.inl (tblMem_ramReadable hk hs4 hm)

private theorem mem_set_or {α : Type} {l : List α} {k : Nat} {x y : α} (h : y ∈ l.set k x) :
    y ∈ l ∨ y = x := by
  induction l generalizing k with
  | nil => simp at h
  | cons a tl ih =>
    cases k with
    | zero =>
      simp at h; rcases h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ k =>
      simp at h; rcases h with rfl | h
      · exact Or.inl List.mem_cons_self
      · exact (ih h).imp (List.mem_cons_of_mem _) id

private theorem tblMemAux_focus2 : ∀ (off : Nat) (slots : List (List (BitVec 64))) (a b : Nat)
    (ha : a < slots.length) (hb : b < slots.length) (_hne : a ≠ b) (p : BitVec 64),
    ∃ F : Mem 64 → Prop,
      tblMemAux p off slots =
        (array64 (p + BitVec.ofNat 64 (off + 32 * a)) (slots[a]'ha) ⋆
         array64 (p + BitVec.ofNat 64 (off + 32 * b)) (slots[b]'hb) ⋆ F) ∧
      ∀ s' : List (BitVec 64),
        tblMemAux p off (slots.set a s') =
          (array64 (p + BitVec.ofNat 64 (off + 32 * a)) s' ⋆
           array64 (p + BitVec.ofNat 64 (off + 32 * b)) (slots[b]'hb) ⋆ F)
  | _, [], _, _, ha, _, _, _ => by simp at ha
  | off, s :: rest, 0, b + 1, _, hb, _, p => by
    obtain ⟨F, h1, _⟩ := tblMemAux_focus (off + 32) rest b (by simp at hb; omega) p
    refine ⟨F, ?_, fun s' => ?_⟩
    · have hadd : off + 32 * (b + 1) = off + 32 + 32 * b := by omega
      simp only [tblMemAux, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero,
        List.getElem_cons_succ, h1, hadd]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    · have hadd : off + 32 * (b + 1) = off + 32 + 32 * b := by omega
      simp only [List.set_cons_zero, tblMemAux, Nat.mul_zero, Nat.add_zero,
        List.getElem_cons_succ, h1, hadd]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | off, s :: rest, a + 1, 0, ha, _, _, p => by
    obtain ⟨F, h1, h2⟩ := tblMemAux_focus (off + 32) rest a (by simp at ha; omega) p
    refine ⟨F, ?_, fun s' => ?_⟩
    · have hadd : off + 32 * (a + 1) = off + 32 + 32 * a := by omega
      simp only [tblMemAux, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero,
        List.getElem_cons_succ, h1, hadd]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    · have hadd : off + 32 * (a + 1) = off + 32 + 32 * a := by omega
      simp only [List.set_cons_succ, tblMemAux, Nat.mul_zero, Nat.add_zero,
        List.getElem_cons_zero, h2 s', hadd]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | _, _ :: _, 0, 0, _, _, _hne, _ => absurd rfl _hne
  | off, s :: rest, a + 1, b + 1, ha, hb, hne, p => by
    obtain ⟨F, h1, h2⟩ := tblMemAux_focus2 (off + 32) rest a b
      (by simp at ha; omega) (by simp at hb; omega) (by omega) p
    refine ⟨array64 (p + BitVec.ofNat 64 off) s ⋆ F, ?_, fun s' => ?_⟩
    · have ha1 : off + 32 * (a + 1) = off + 32 + 32 * a := by omega
      have hb1 : off + 32 * (b + 1) = off + 32 + 32 * b := by omega
      simp only [tblMemAux, List.getElem_cons_succ, h1, ha1, hb1]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    · have ha1 : off + 32 * (a + 1) = off + 32 + 32 * a := by omega
      have hb1 : off + 32 * (b + 1) = off + 32 + 32 * b := by omega
      simp only [List.set_cons_succ, tblMemAux, List.getElem_cons_succ, h2 s', ha1, hb1]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem tbl_sqr_call {ro : RoState} {Γ : Env} {X : XPost} {p : BitVec 64}
    {slots : List (List (BitVec 64))} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hSqr : Γ.Has "ecdsa_ord_sqr_n_mont" (ecdsaOrdSqrNMontSpec ro))
    (hRo : EcdsaRoOk ro) (hd0 : m0.inter ro.mem = ∅)
    (dst src rep : Nat) (hdst : dst < slots.length) (hsrc : src < slots.length)
    (hne : dst ≠ src) (hrep : rep < 2 ^ 64) (hb : ∀ s ∈ slots, s.length = 4)
    (hm0 : (tblMem p slots ⋆ F) m0) :
    ∃ P E,
      Γ "ecdsa_ord_sqr_n_mont" [i64, i64, i64] []
        (p + BitVec.ofNat 64 (32 * dst), p + BitVec.ofNat 64 (32 * src), BitVec.ofNat 64 rep,
          ()) m0 P E ∧
      (∀ r m1, P r m1 → ∃ res : List (BitVec 64), res.length = 4 ∧
        (limbsVal (slots[src]'hsrc) < n256 →
          limbsVal res = ordMontSqrN (limbsVal (slots[src]'hsrc)) rep ∧ limbsVal res < n256) ∧
        (tblMem p (slots.set dst res) ⋆ F) m1 ∧ m1.inter ro.mem = ∅) ∧
      (∀ g cs xs m1, E g cs xs m1 → X g cs xs m1) := by
  obtain ⟨Ft, hEq, hSet⟩ := tblMemAux_focus2 0 slots dst src hdst hsrc hne p
  unfold tblMem at hm0; rw [hEq, Nat.zero_add, Nat.zero_add] at hm0
  have hdst4 : (slots[dst]'hdst).length = 4 := hb _ (List.getElem_mem hdst)
  have hsrc4 : (slots[src]'hsrc).length = 4 := hb _ (List.getElem_mem hsrc)
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hm0 :
    ((array64 (p + BitVec.ofNat 64 (32 * src)) (slots[src]'hsrc) ⋆ Ft ⋆ F) ⋆
      array64 (p + BitVec.ofNat 64 (32 * dst)) (slots[dst]'hdst)) m0)
  have hm0At := array64_to_bytes_sep (by rw [hdst4]; decide) (by fperm hmFEq)
  have hregDst := array64_to_region_sep (xs := slots[dst]'hdst) (by rw [hdst4]) (by decide)
    (by fperm hmFEq)
  have hfrSrc : EcdsaFrameReadable ro m0 (Eq mF) (p + BitVec.ofNat 64 (32 * src))
      (bytes64 (slots[src]'hsrc)) := Or.inl fun mr hmr => by
    subst hmr
    exact ⟨Ft ⋆ F, array64_to_bytes_sep (by rw [hsrc4]; decide) (by fperm hmFP)⟩
  refine ⟨fun _ m1 => ∃ res : List (BitVec 64), res.length = 4 ∧
      (limbsVal (slots[src]'hsrc) < n256 →
        limbsVal res = ordMontSqrN (limbsVal (slots[src]'hsrc)) rep ∧ limbsVal res < n256) ∧
      (tblMem p (slots.set dst res) ⋆ F) m1 ∧ m1.inter ro.mem = ∅, X,
    hSqr _ _ _ _ ⟨hRo, hd0, slots[src]'hsrc, Eq mF, hsrc4, Or.inr ⟨hregDst, hfrSrc⟩,
      fun res m1 hresL hval hm1 => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrep] at hval
        have hd1 := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, hdst4, hresL])
          hd0 hm0At (array64_to_bytes_sep (xs := res) (by rw [hresL]; decide) hm1)
        have hm1' := sep_subst_eq_l (by fperm hm1 : (Eq mF ⋆ array64 _ res) m1) hmFP
        have hm1T : (tblMem p (slots.set dst res) ⋆ F) m1 := by
          unfold tblMem; rw [hSet res, Nat.zero_add, Nat.zero_add]; fperm hm1'
        exact ⟨res, hresL, hval, hm1T, hd1⟩⟩,
    fun ⟨⟩ m1 h => h, fun _ _ _ _ hx => hx⟩

private theorem tbl_mul_call {ro : RoState} {Γ : Env} {X : XPost} {p : BitVec 64}
    {slots : List (List (BitVec 64))} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro))
    (hRo : EcdsaRoOk ro) (hd0 : m0.inter ro.mem = ∅)
    (dst a b : Nat) (hdst : dst < slots.length) (ha : a < slots.length) (hb_i : b < slots.length)
    (hb : ∀ s ∈ slots, s.length = 4) (hm0 : (tblMem p slots ⋆ F) m0) :
    ∃ P E,
      Γ "ecdsa_ord_mul_mont" [i64, i64, i64] []
        (p + BitVec.ofNat 64 (32 * dst), p + BitVec.ofNat 64 (32 * a),
          p + BitVec.ofNat 64 (32 * b), ()) m0 P E ∧
      (∀ r m1, P r m1 → ∃ res : List (BitVec 64), res.length = 4 ∧
        (limbsVal (slots[b]'hb_i) < n256 →
          limbsVal res = ordMontMul (limbsVal (slots[a]'ha)) (limbsVal (slots[b]'hb_i)) ∧
          limbsVal res < n256) ∧
        (tblMem p (slots.set dst res) ⋆ F) m1 ∧ m1.inter ro.mem = ∅) ∧
      (∀ g cs xs m1, E g cs xs m1 → X g cs xs m1) := by
  have hdst4 : (slots[dst]'hdst).length = 4 := hb _ (List.getElem_mem hdst)
  have ha4 : (slots[a]'ha).length = 4 := hb _ (List.getElem_mem ha)
  have hb4 : (slots[b]'hb_i).length = 4 := hb _ (List.getElem_mem hb_i)
  have hbrA := tblMem_bytesReadable (ro := ro) ha ha4 hm0
  have hbrB := tblMem_bytesReadable (ro := ro) hb_i hb4 hm0
  obtain ⟨Ft, hEq, hSet⟩ := tblMemAux_focus 0 slots dst hdst p
  unfold tblMem at hm0; rw [hEq, Nat.zero_add] at hm0
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hm0 :
    ((Ft ⋆ F) ⋆ array64 (p + BitVec.ofNat 64 (32 * dst)) (slots[dst]'hdst)) m0)
  have hm0At := array64_to_bytes_sep (by rw [hdst4]; decide) (by fperm hmFEq)
  have hregDst := array64_to_region_sep (xs := slots[dst]'hdst) (by rw [hdst4]) (by decide)
    (by fperm hmFEq)
  refine ⟨fun _ m1 => ∃ res : List (BitVec 64), res.length = 4 ∧
      (limbsVal (slots[b]'hb_i) < n256 →
        limbsVal res = ordMontMul (limbsVal (slots[a]'ha)) (limbsVal (slots[b]'hb_i)) ∧
        limbsVal res < n256) ∧
      (tblMem p (slots.set dst res) ⋆ F) m1 ∧ m1.inter ro.mem = ∅, X,
    hMul _ _ _ _ ⟨hRo, hd0, slots[a]'ha, slots[b]'hb_i, Eq mF, ha4, hb4, hregDst, hbrA, hbrB,
      fun res m1 hresL _ hval hm1 => by
        have hd1 := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, hdst4, hresL])
          hd0 hm0At (array64_to_bytes_sep (xs := res) (by rw [hresL]; decide) hm1)
        have hm1' := sep_subst_eq_l (by fperm hm1 : (Eq mF ⋆ array64 _ res) m1) hmFP
        have hm1T : (tblMem p (slots.set dst res) ⋆ F) m1 := by
          unfold tblMem; rw [hSet res, Nat.zero_add]; fperm hm1'
        exact ⟨res, hresL, hval, hm1T, hd1⟩⟩,
    fun ⟨⟩ m1 h => h, fun _ _ _ _ hx => hx⟩

private theorem ordMontSqrN_1 (a : Nat) : ordMontSqrN a 1 = ordMontSqr a := by
  simp [ordMontSqrN, ordMontSqr]

private theorem sext_mul8_32 (k : Nat) (hk : k < 14) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (4 * k)) * 8#64 =
      BitVec.ofNat 64 (32 * k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 (BitVec.ofNat 32 (4 * k))).toNat = 4 * k := by
    have hk2 : 4 * k < 2 ^ 31 := by omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]
    · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 32)]
      simp; omega
  rw [BitVec.toNat_mul, h1, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 32 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * k * 8 < 2 ^ 64)]
  omega

private abbrev tblSqrE (p : BitVec 64) (dst src rep : Nat)
    (k : Tup Val [] → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (op1 (.sext 32 64) (Arg.imm (BitVec.ofNat 32 (4 * dst)))) fun d1 =>
  .let_ (op2 (.mul i64) (Arg.var d1.1) (Arg.imm 8#64)) fun d2 =>
  .let_ (op2 (.add i64) (Arg.var p) (Arg.var d2.1)) fun d3 =>
  .let_ (op1 (.sext 32 64) (Arg.imm (BitVec.ofNat 32 (4 * src)))) fun s1 =>
  .let_ (op2 (.mul i64) (Arg.var s1.1) (Arg.imm 8#64)) fun s2 =>
  .let_ (op2 (.add i64) (Arg.var p) (Arg.var s2.1)) fun s3 =>
  .call (as := [i64, i64, i64]) (bs := []) "ecdsa_ord_sqr_n_mont"
    (Arg.var d3.1, Arg.var s3.1, Arg.imm (BitVec.ofNat 64 rep), ()) k

private abbrev tblMulE (p : BitVec 64) (dst a b : Nat)
    (k : Tup Val [] → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (op1 (.sext 32 64) (Arg.imm (BitVec.ofNat 32 (4 * dst)))) fun d1 =>
  .let_ (op2 (.mul i64) (Arg.var d1.1) (Arg.imm 8#64)) fun d2 =>
  .let_ (op2 (.add i64) (Arg.var p) (Arg.var d2.1)) fun d3 =>
  .let_ (op1 (.sext 32 64) (Arg.imm (BitVec.ofNat 32 (4 * a)))) fun a1 =>
  .let_ (op2 (.mul i64) (Arg.var a1.1) (Arg.imm 8#64)) fun a2 =>
  .let_ (op2 (.add i64) (Arg.var p) (Arg.var a2.1)) fun a3 =>
  .let_ (op1 (.sext 32 64) (Arg.imm (BitVec.ofNat 32 (4 * b)))) fun b1 =>
  .let_ (op2 (.mul i64) (Arg.var b1.1) (Arg.imm 8#64)) fun b2 =>
  .let_ (op2 (.add i64) (Arg.var p) (Arg.var b2.1)) fun b3 =>
  .call (as := [i64, i64, i64]) (bs := []) "ecdsa_ord_mul_mont"
    (Arg.var d3.1, Arg.var a3.1, Arg.var b3.1, ()) k

private theorem wr_sext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n w : Nat} {a : Arg Val (.bits n)}
    {k : Tup Val [.bits w] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (BitVec.signExtend w a.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op1 (.sext n w) a) k) m := hk

private theorem wr_zext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n w : Nat} {a : Arg Val (.bits n)}
    {k : Tup Val [.bits w] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (BitVec.setWidth w a.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op1 (.zext n w) a) k) m := hk

private theorem wr_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val + b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.add (.bits n)) a b) k) m := hk

private theorem wr_mul {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val * b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.mul (.bits n)) a b) k) m := hk

private theorem wr_cmp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {op : CmpOp} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (CmpOp.evalBits op a.val b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.cmp op (.bits n)) a b) k) m := hk

private theorem wr_roAddr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {s : Sym} {p : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs} (ha : ro.addr s = some p)
    (hk : wpRoInd ro Γ Ψ Q X (k p) m) : wpRoInd ro Γ Ψ Q X (.roAddr s k) m := ⟨p, ha, hk⟩

private theorem wr_load {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t : Ty} {a : Arg Val i64} {v : Val t}
    {k : Val t → Expr Val Cont rs} (hl : loadVal (roLoadMem ro.mem m) t a.val = some v)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) : wpRoInd ro Γ Ψ Q X (.load t a k) m := ⟨v, hl, hk⟩

private theorem wr_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs as bs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {P : Post bs} {E : XPost}
    (hc : Γ f as bs (vals args) m P E)
    (hp : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m')
    (he : ∀ g cs xs m', E g cs xs m' → X g cs xs m') :
    wpRoInd ro Γ Ψ Q X (.call f args k) m := ⟨P, E, hc, hp, he⟩

private theorem wr_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {c : Arg Val .bool} {t f : Expr Val Cont rs}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (hf : c.val = false → wpRoInd ro Γ Ψ Q X f m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t f) m := ⟨ht, hf⟩

private theorem wr_jump {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {j : Cont ts} {args : Tup (Arg Val) ts}
    (h : j (vals args) m) : wpRoInd ro Γ Ψ Q X (.jump j args) m := h

/-- Parametric constant-depth step for `ecdsa_ord_sqr_n_mont(&tbl[4*dst], &tbl[4*src], rep); k`
(never unfolds continuation `k` in the kernel!). -/
private theorem wr_tbl_sqr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post []} {X : XPost}
    {p : BitVec 64} {slots : List (List (BitVec 64))} {F : Mem 64 → Prop} {m0 : Mem 64}
    {k : Tup Val [] → Expr Val Cont []}
    (hSqr : Γ.Has "ecdsa_ord_sqr_n_mont" (ecdsaOrdSqrNMontSpec ro))
    (hRo : EcdsaRoOk ro) (hd0 : m0.inter ro.mem = ∅)
    (dst src rep : Nat) (hdst : dst < slots.length) (hsrc : src < slots.length)
    (hne : dst ≠ src) (hdst14 : dst < 14) (hsrc14 : src < 14) (hrep : rep < 2 ^ 64)
    (hb : ∀ s ∈ slots, s.length = 4) (hm0 : (tblMem p slots ⋆ F) m0)
    (hk : ∀ res S' m1, S' = slots.set dst res → res.length = 4 →
      S'.length = slots.length → (∀ s ∈ S', s.length = 4) →
      (limbsVal (slots[src]'hsrc) < n256 →
        limbsVal res = ordMontSqrN (limbsVal (slots[src]'hsrc)) rep ∧ limbsVal res < n256) →
      (tblMem p S' ⋆ F) m1 → m1.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X (k ()) m1) :
    wpRoInd ro Γ Ψ Q X (tblSqrE p dst src rep k) m0 := by
  refine wr_sext (wr_mul (wr_add (wr_sext (wr_mul (wr_add ?_)))))
  obtain ⟨P, E, hC, hP, hE⟩ := tbl_sqr_call (X := X) hSqr hRo hd0 dst src rep hdst hsrc
    hne hrep hb hm0
  refine wr_call (P := P) (E := E) ?_ (fun ⟨⟩ m1 hm1' => ?_) hE
  · dsimp only [vals, Arg.val]
    rw [sext_mul8_32 dst hdst14, sext_mul8_32 src hsrc14]; exact hC
  · obtain ⟨res, hresL, hresV, hm1, hd1⟩ := hP () m1 hm1'
    refine hk res (slots.set dst res) m1 rfl hresL (by simp) (fun s hs => ?_) hresV hm1 hd1
    rcases mem_set_or hs with hs0 | rfl
    · exact hb s hs0
    · exact hresL

/-- Parametric constant-depth step for `ecdsa_ord_mul_mont(&tbl[4*dst], &tbl[4*a], &tbl[4*b]); k`
(never unfolds continuation `k` in the kernel!). -/
private theorem wr_tbl_mul {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post []} {X : XPost}
    {p : BitVec 64} {slots : List (List (BitVec 64))} {F : Mem 64 → Prop} {m0 : Mem 64}
    {k : Tup Val [] → Expr Val Cont []}
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro))
    (hRo : EcdsaRoOk ro) (hd0 : m0.inter ro.mem = ∅)
    (dst a b : Nat) (hdst : dst < slots.length) (ha : a < slots.length) (hb_i : b < slots.length)
    (hdst14 : dst < 14) (ha14 : a < 14) (hb14 : b < 14)
    (hb : ∀ s ∈ slots, s.length = 4) (hm0 : (tblMem p slots ⋆ F) m0)
    (hk : ∀ res S' m1, S' = slots.set dst res → res.length = 4 →
      S'.length = slots.length → (∀ s ∈ S', s.length = 4) →
      (limbsVal (slots[b]'hb_i) < n256 →
        limbsVal res = ordMontMul (limbsVal (slots[a]'ha)) (limbsVal (slots[b]'hb_i)) ∧
        limbsVal res < n256) →
      (tblMem p S' ⋆ F) m1 → m1.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X (k ()) m1) :
    wpRoInd ro Γ Ψ Q X (tblMulE p dst a b k) m0 := by
  refine wr_sext (wr_mul (wr_add (wr_sext (wr_mul (wr_add (wr_sext (wr_mul (wr_add ?_))))))))
  obtain ⟨P, E, hC, hP, hE⟩ := tbl_mul_call (X := X) hMul hRo hd0 dst a b hdst ha hb_i hb hm0
  refine wr_call (P := P) (E := E) ?_ (fun ⟨⟩ m1 hm1' => ?_) hE
  · dsimp only [vals, Arg.val]
    rw [sext_mul8_32 dst hdst14, sext_mul8_32 a ha14, sext_mul8_32 b hb14]; exact hC
  · obtain ⟨res, hresL, hresV, hm1, hd1⟩ := hP () m1 hm1'
    refine hk res (slots.set dst res) m1 rfl hresL (by simp) (fun s hs => ?_) hresV hm1 hd1
    rcases mem_set_or hs with hs0 | rfl
    · exact hb s hs0
    · exact hresL

/-- Stage 2 of `ecdsa_ord_inv0_mont`: 27-step addition chain loop over `.rodata`
`k_ord_inv_p`/`k_ord_inv_i`, followed by `bssl_memzero_u8(&tbl[0], 448)` and stack release. -/
private theorem ord_inv0_loop27 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q1 : Post []} {X1 : XPost}
    {out4 pTbl pP pI : BitVec 64} {R R_p R_i : Mem 64 → Prop}
    {as acc0 : List (BitVec 64)} {SFin : List (List (BitVec 64))} {m19 : Mem 64}
    {tblArr : Array Nat} {acc0Val : Nat}
    {done : Cont []}
    (hSqr : Γ.Has "ecdsa_ord_sqr_n_mont" (ecdsaOrdSqrNMontSpec ro))
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro))
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hRo : EcdsaRoOk ro)
    (hPAddr : ro.addr "k_ord_inv_p" = some pP)
    (hPMem : (Eq ((kOrdInvChain.map fun p => UInt8.ofNat p.1).At pP) ⋆ R_p) ro.mem)
    (hIAddr : ro.addr "k_ord_inv_i" = some pI)
    (hIMem : (Eq ((kOrdInvChain.map fun p => UInt8.ofNat p.2).At pI) ⋆ R_i) ro.mem)
    (hSFinL : SFin.length = 14) (hSFinB : ∀ s ∈ SFin, s.length = 4)
    (hacc0L : acc0.length = 4) (hm19 : (array64 out4 acc0 ⋆ tblMem pTbl SFin ⋆ R) m19)
    (hd19 : m19.inter ro.mem = ∅)
    (hTblMatch : limbsVal as < n256 →
      (∀ k (hk : k < 14), limbsVal (SFin[k]'(by omega)) = tblArr.getD k 0 ∧
        limbsVal (SFin[k]'(by omega)) < n256) ∧
      limbsVal acc0 = acc0Val ∧ limbsVal acc0 < n256)
    (hChainEq : kOrdInvChain.foldl
      (fun acc (sh, idx) => ordMontMul (ordMontSqrN acc sh) (tblArr.getD idx 0)) acc0Val =
      ordMontInvChain (limbsVal as))
    (hFinish : ∀ (acc : List (BitVec 64)) (mF : Mem 64),
      acc.length = 4 →
      (limbsVal as < n256 → limbsVal acc = ordMontInvChain (limbsVal as) ∧ limbsVal acc < n256) →
      (region pTbl 448 ⋆ (array64 out4 acc ⋆ R)) mF → done () mF) :
    wpRoInd ro Γ Ψ Q1 X1
      (.group (sig := [[i64]]) (fun Js =>
        Blocks.cons (fun (st : Tup Val [i64]) =>
          .let_ (op2 (.cmp .ult i64) (Arg.var st.1) (Arg.imm 27#64)) fun c =>
          .jnz (Arg.var c.1)
            (.roAddr "k_ord_inv_p" fun ap =>
             .let_ (op2 (.add i64) (Arg.var ap) (Arg.var st.1)) fun ap1 =>
             .load i8 (Arg.var ap1.1) fun pb =>
             .let_ (op1 (.zext 8 64) (Arg.var pb)) fun sh =>
             .roAddr "k_ord_inv_i" fun ai =>
             .let_ (op2 (.add i64) (Arg.var ai) (Arg.var st.1)) fun ai1 =>
             .load i8 (Arg.var ai1.1) fun ib =>
             .let_ (op1 (.zext 8 64) (Arg.var ib)) fun idx0 =>
             .let_ (op2 (.mul i64) (Arg.var idx0.1) (Arg.imm 4#64)) fun idx =>
             .call (as := [i64, i64, i64]) (bs := []) "ecdsa_ord_sqr_n_mont"
               (Arg.var out4, Arg.var out4, Arg.var sh.1, ()) fun _ =>
             .let_ (op2 (.mul i64) (Arg.var idx.1) (Arg.imm 8#64)) fun off =>
             .let_ (op2 (.add i64) (Arg.var pTbl) (Arg.var off.1)) fun ptr =>
             .call (as := [i64, i64, i64]) (bs := []) "ecdsa_ord_mul_mont"
               (Arg.var out4, Arg.var out4, Arg.var ptr.1, ()) fun _ =>
             .let_ (op2 (.add i64) (Arg.var st.1) (Arg.imm 1#64)) fun st1 =>
             .jump Js.1 (Arg.var st1.1, ()))
            (.let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun z1 =>
             .let_ (op2 (.mul i64) (Arg.var z1.1) (Arg.imm 8#64)) fun z2 =>
             .let_ (op2 (.add i64) (Arg.var pTbl) (Arg.var z2.1)) fun z3 =>
             .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
               (Arg.var z3.1, Arg.imm 448#64, ()) fun _ =>
             .jump done ()))
          Blocks.nil)
        (fun Js => .jump Js.1 (Arg.imm 0#64, ()))) m19 := by
  let stepEval := fun (s : Nat) =>
    (kOrdInvChain.take s).foldl
      (fun acc (sh, idx) => ordMontMul (ordMontSqrN acc sh) (tblArr.getD idx 0)) acc0Val
  have hkLen : kOrdInvChain.length = 27 := rfl
  have hkAll : kOrdInvChain.all (fun p => decide (p.1 < 256 ∧ p.2 < 14)) = true := by decide
  have hkBounds : ∀ s (hs : s < kOrdInvChain.length), (kOrdInvChain[s]'hs).1 < 256 ∧
      (kOrdInvChain[s]'hs).2 < 14 := fun s hs =>
    of_decide_eq_true (List.all_eq_true.mp hkAll _ (List.getElem_mem hs))
  refine wpRoInd_loop_mem (α := Nat) (proj := fun st => (BitVec.ofNat 64 st, ()))
    (μ := fun st => 27 - st)
    (Inv := fun st ml2 => st ≤ 27 ∧ ml2.inter ro.mem = ∅ ∧
      ∃ acc : List (BitVec 64), acc.length = 4 ∧
        (limbsVal as < n256 → limbsVal acc = stepEval st ∧ limbsVal acc < n256) ∧
        (array64 out4 acc ⋆ tblMem pTbl SFin ⋆ R) ml2)
    (hentry := fun J2 hJ2 =>
      wr_jump (hJ2 0 m19 ⟨Nat.zero_le 27, hd19, acc0, hacc0L, fun h => (hTblMatch h).2, hm19⟩))
    (hbody := fun J2 st ml2 ⟨hst, hmd2, acc, haccL, haccV, hml2⟩ ih2 => by
      simp only [Blocks.get]
      refine wr_cmp (wr_jnz ?_ ?_)
      · intro hcond
        have hstlt : st < 27 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : st < 2 ^ 64),
            show (27#64 : BitVec 64).toNat = 27 from rfl, decide_eq_true_eq] at hcond
          exact hcond
        let shNat := (kOrdInvChain[st]'(by omega)).1
        let idxNat := (kOrdInvChain[st]'(by omega)).2
        obtain ⟨hshLt, hidxLt⟩ := hkBounds st (by omega)
        have hbrP : BytesReadable ro ml2 pP (kOrdInvChain.map fun p => UInt8.ofNat p.1) :=
          Or.inr ⟨hmd2, R_p, hPMem⟩
        have hbrI : BytesReadable ro ml2 pI (kOrdInvChain.map fun p => UInt8.ofNat p.2) :=
          Or.inr ⟨hmd2, R_i, hIMem⟩
        have hldP : loadVal (roLoadMem ro.mem ml2) i8 (pP + BitVec.ofNat 64 st) =
            some (UInt8.ofNat shNat).toBitVec := by
          have h := load_byte_of_bytesReadable hbrP (i := st) (by simp [hkLen]; omega)
            (by simp [hkLen])
          simpa [shNat] using h
        have hldI : loadVal (roLoadMem ro.mem ml2) i8 (pI + BitVec.ofNat 64 st) =
            some (UInt8.ofNat idxNat).toBitVec := by
          have h := load_byte_of_bytesReadable hbrI (i := st) (by simp [hkLen]; omega)
            (by simp [hkLen])
          simpa [idxNat] using h
        refine wr_roAddr hPAddr (wr_add (wr_load hldP (wr_zext (wr_roAddr hIAddr
          (wr_add (wr_load hldI (wr_zext (wr_mul ?_))))))))
        have hshBv : (BitVec.setWidth 64 (UInt8.ofNat shNat).toBitVec).toNat = shNat := by
          rw [BitVec.toNat_setWidth, show (UInt8.ofNat shNat).toBitVec.toNat =
              (UInt8.ofNat shNat).toNat from rfl, UInt8.toNat_ofNat',
            Nat.mod_eq_of_lt hshLt, Nat.mod_eq_of_lt (by omega : shNat < 2 ^ 64)]
        have hidxOff : BitVec.setWidth 64 (UInt8.ofNat idxNat).toBitVec * 4#64 *
            8#64 = BitVec.ofNat 64 (32 * idxNat) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : idxNat < 256),
            Nat.mod_eq_of_lt (by omega : idxNat < 2 ^ 64)]
          omega
        obtain ⟨m2F, hm2FEq, hm2FP⟩ := sep_exists_split (by fperm hml2 :
          ((tblMem pTbl SFin ⋆ R) ⋆ array64 out4 acc) ml2)
        have hml2At := array64_to_bytes_sep (xs := acc) (by rw [haccL]; decide) (by fperm hm2FEq)
        refine wr_call
          (P := fun _ ml3 => ∃ accS : List (BitVec 64), accS.length = 4 ∧
            (limbsVal as < n256 →
              limbsVal accS = ordMontSqrN (stepEval st) shNat ∧ limbsVal accS < n256) ∧
            (array64 out4 accS ⋆ tblMem pTbl SFin ⋆ R) ml3 ∧ ml3.inter ro.mem = ∅)
          (E := X1)
          (hSqr _ _ _ _ ⟨hRo, hmd2, acc, Eq m2F, haccL, Or.inl ⟨rfl, by fperm hm2FEq⟩,
            fun accS ml3 haccSL haccSV hml3 => by
              have hd3 := sep_inter_empty_replace
                (by rw [bytes64_length, bytes64_length, haccL, haccSL]) hmd2 hml2At
                (array64_to_bytes_sep (xs := accS) (by rw [haccSL]; decide) hml3)
              have hml3' := sep_subst_eq_l (by fperm hml3 : (Eq m2F ⋆ array64 out4 accS) ml3) hm2FP
              refine ⟨accS, haccSL, fun hasLt => ?_, by fperm hml3', hd3⟩
              obtain ⟨hv, hlt⟩ := haccV hasLt
              obtain ⟨hvs, hlts⟩ := haccSV hlt
              dsimp only [Arg.val] at hvs
              rw [hv, hshBv] at hvs; exact ⟨hvs, hlts⟩⟩)
          (fun ⟨⟩ ml3 ⟨accS, haccSL, haccSV, hml3, hd3⟩ => ?_)
          (fun _ _ _ _ hx => hx)
        refine wr_mul (wr_add ?_)
        obtain ⟨m3F, hm3FEq, hm3FP⟩ := sep_exists_split (by fperm hml3 :
          ((tblMem pTbl SFin ⋆ R) ⋆ array64 out4 accS) ml3)
        have hml3At := array64_to_bytes_sep (xs := accS) (by rw [haccSL]; decide) (by fperm hm3FEq)
        have hbrOut3 : BytesReadable ro ml3 out4 (bytes64 accS) := Or.inl ⟨Eq m3F, hml3At⟩
        have hbrSlot := tblMem_bytesReadable (ro := ro) (k := idxNat) (by omega)
          (hSFinB _ (List.getElem_mem _)) (by fperm hml3 : (tblMem pTbl SFin ⋆ _) ml3)
        refine wr_call
          (P := fun _ ml4 => ∃ accN : List (BitVec 64), accN.length = 4 ∧
            (limbsVal as < n256 →
              limbsVal accN = stepEval (st + 1) ∧ limbsVal accN < n256) ∧
            (array64 out4 accN ⋆ tblMem pTbl SFin ⋆ R) ml4 ∧ ml4.inter ro.mem = ∅)
          (E := X1)
          (by
            dsimp only [vals, Arg.val]; rw [hidxOff]
            exact hMul _ _ _ _ ⟨hRo, hd3, accS, SFin[idxNat]'(by omega), Eq m3F, haccSL,
              hSFinB _ (List.getElem_mem _),
              array64_to_region_sep (xs := accS) (by rw [haccSL]) (by decide) (by fperm hm3FEq),
              hbrOut3, hbrSlot, fun accN ml4 haccNL _ haccNV hml4 => by
                have hd4 := sep_inter_empty_replace
                  (by rw [bytes64_length, bytes64_length, haccSL, haccNL]) hd3 hml3At
                  (array64_to_bytes_sep (xs := accN) (by rw [haccNL]; decide) hml4)
                have hml4' := sep_subst_eq_l (by fperm hml4 : (Eq m3F ⋆
                  array64 out4 accN) ml4) hm3FP
                refine ⟨accN, haccNL, fun hasLt => ?_, by fperm hml4', hd4⟩
                obtain ⟨hslotV, hslotLt⟩ := (hTblMatch hasLt).1 idxNat hidxLt
                obtain ⟨hvs, _⟩ := haccSV hasLt
                obtain ⟨hvm, hltm⟩ := haccNV hslotLt
                have hstepEq : stepEval (st + 1) =
                    ordMontMul (ordMontSqrN (stepEval st) shNat) (tblArr.getD idxNat 0) := by
                  have htk : kOrdInvChain.take (st + 1) =
                      kOrdInvChain.take st ++ [kOrdInvChain[st]'(by omega)] :=
                    List.take_succ_eq_append_getElem (by omega : st < kOrdInvChain.length)
                  dsimp only [stepEval]
                  rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
                rw [hvs, hslotV, ← hstepEq] at hvm
                exact ⟨hvm, hltm⟩⟩)
          (fun ⟨⟩ ml4 ⟨accN, haccNL, haccNV, hml4, hd4⟩ => ?_)
          (fun _ _ _ _ hx => hx)
        refine wr_add (wr_jump ?_)
        dsimp only [vals, Arg.val]
        have hadd1 : BitVec.ofNat 64 st + 1#64 = BitVec.ofNat 64 (st + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : st < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : st + 1 < 2 ^ 64)]
        rw [hadd1]
        exact ih2 (st + 1) ml4 (by omega) ⟨by omega, hd4, accN, haccNL, haccNV, hml4⟩
      · intro hcond
        have hsteq : st = 27 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : st < 2 ^ 64),
            show (27#64 : BitVec 64).toNat = 27 from rfl, decide_eq_false_iff_not] at hcond
          omega
        subst hsteq
        refine wr_sext (wr_mul (wr_add ?_))
        have hreg448 : (region pTbl 448 ⋆ (array64 out4 acc ⋆ R)) ml2 :=
          tblMem_to_region448 pTbl hSFinL hSFinB (by fperm hml2)
        refine wr_call
          (P := fun _ mF => (region pTbl 448 ⋆ (array64 out4 acc ⋆ R)) mF)
          (E := X1)
          (by
            dsimp only [vals, Arg.val]
            rw [show BitVec.signExtend 64 0#32 * 8#64 = 0#64 by decide, BitVec.add_zero]
            exact hMz _ _ _ _ ⟨array64 out4 acc ⋆ R,
              by rw [show (448#64 : BitVec 64).toNat = 448 from rfl]; exact hreg448,
              fun _ h => by
                rw [show (448#64 : BitVec 64).toNat = 448 from rfl] at h
                exact eq_At_to_region_sep (bs := List.replicate 448 0) (n := 448)
                  (by rw [List.length_replicate]) h⟩)
          (fun ⟨⟩ mF hmFReg => wr_jump ?_)
          (fun _ _ _ _ hx => hx)
        have hvalFin : limbsVal as < n256 →
            limbsVal acc = ordMontInvChain (limbsVal as) ∧ limbsVal acc < n256 := by
          intro hasLt
          obtain ⟨hv, hlt⟩ := haccV hasLt
          have hfull : stepEval 27 = ordMontInvChain (limbsVal as) := by
            simp only [stepEval, ← hkLen, List.take_length]; exact hChainEq
          exact ⟨hv.trans hfull, hlt⟩
        exact hFinish acc mF haccL hvalFin hmFReg)

private def invS0 (x0 : Nat) : Nat := x0
private def invS1 (x0 : Nat) : Nat := ordMontSqr (invS0 x0)
private def invS2 (x0 : Nat) : Nat := ordMontMul (invS0 x0) (invS1 x0)
private def invS3 (x0 : Nat) : Nat := ordMontMul (invS2 x0) (invS1 x0)
private def invS4 (x0 : Nat) : Nat := ordMontMul (invS3 x0) (invS1 x0)
private def invS5 (x0 : Nat) : Nat := ordMontSqr (invS3 x0)
private def invS6 (x0 : Nat) : Nat := ordMontMul (invS5 x0) (invS3 x0)
private def invS7 (x0 : Nat) : Nat := ordMontMul (ordMontSqr (invS5 x0)) (invS0 x0)
private def invS8 (x0 : Nat) : Nat := ordMontSqr (invS7 x0)
private def invS9 (x0 : Nat) : Nat := ordMontMul (invS8 x0) (invS3 x0)
private def invS10 (x0 : Nat) : Nat := ordMontMul (invS8 x0) (invS7 x0)
private def invS11 (x0 : Nat) : Nat := ordMontMul (ordMontSqrN (invS10 x0) 2) (invS2 x0)
private def invS12 (x0 : Nat) : Nat := ordMontMul (ordMontSqrN (invS11 x0) 8) (invS11 x0)
private def invS13 (x0 : Nat) : Nat := ordMontMul (ordMontSqrN (invS12 x0) 16) (invS12 x0)

private def invTblArr (x0 : Nat) : Array Nat :=
  #[invS0 x0, invS1 x0, invS2 x0, invS3 x0, invS4 x0, invS5 x0, invS6 x0,
    invS7 x0, invS8 x0, invS9 x0, invS10 x0, invS11 x0, invS12 x0, invS13 x0]

private def invSlot (x0 i : Nat) : Nat :=
  (invTblArr x0).getD i 0

private def invAcc0 (x0 : Nat) : Nat :=
  ordMontMul (ordMontSqrN (invS13 x0) 64) (invS13 x0)

private theorem getD14_0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 0 0 = a0 := rfl
private theorem getD14_1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 1 0 = a1 := rfl
private theorem getD14_2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 2 0 = a2 := rfl
private theorem getD14_3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 3 0 = a3 := rfl
private theorem getD14_4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 4 0 = a4 := rfl
private theorem getD14_5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 5 0 = a5 := rfl
private theorem getD14_6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 6 0 = a6 := rfl
private theorem getD14_7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 7 0 = a7 := rfl
private theorem getD14_8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 8 0 = a8 := rfl
private theorem getD14_9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 9 0 = a9 := rfl
private theorem getD14_10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 10 0 = a10 := rfl
private theorem getD14_11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 11 0 = a11 := rfl
private theorem getD14_12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 12 0 = a12 := rfl
private theorem getD14_13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) :
    #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13].getD 13 0 = a13 := rfl

private theorem invSlot_0 (x0 : Nat) : invSlot x0 0 = x0 := by
  unfold invSlot invTblArr; rw [getD14_0]; rfl
private theorem invSlot_1 (x0 : Nat) : invSlot x0 1 = ordMontSqr (invSlot x0 0) := by
  unfold invSlot invTblArr; rw [getD14_1, getD14_0]; rfl
private theorem invSlot_2 (x0 : Nat) : invSlot x0 2 = ordMontMul (invSlot x0 0) (invSlot x0 1) := by
  unfold invSlot invTblArr; rw [getD14_2, getD14_0, getD14_1]; rfl
private theorem invSlot_3 (x0 : Nat) : invSlot x0 3 = ordMontMul (invSlot x0 2) (invSlot x0 1) := by
  unfold invSlot invTblArr; rw [getD14_3, getD14_2, getD14_1]; rfl
private theorem invSlot_4 (x0 : Nat) : invSlot x0 4 = ordMontMul (invSlot x0 3) (invSlot x0 1) := by
  unfold invSlot invTblArr; rw [getD14_4, getD14_3, getD14_1]; rfl
private theorem invSlot_5 (x0 : Nat) : invSlot x0 5 = ordMontSqr (invSlot x0 3) := by
  unfold invSlot invTblArr; rw [getD14_5, getD14_3]; rfl
private theorem invSlot_6 (x0 : Nat) : invSlot x0 6 = ordMontMul (invSlot x0 5) (invSlot x0 3) := by
  unfold invSlot invTblArr; rw [getD14_6, getD14_5, getD14_3]; rfl
private theorem invSlot_7 (x0 : Nat) :
    invSlot x0 7 = ordMontMul (ordMontSqr (invSlot x0 5)) (invSlot x0 0) := by
  unfold invSlot invTblArr; rw [getD14_7, getD14_5, getD14_0]; rfl
private theorem invSlot_8 (x0 : Nat) : invSlot x0 8 = ordMontSqr (invSlot x0 7) := by
  unfold invSlot invTblArr; rw [getD14_8, getD14_7]; rfl
private theorem invSlot_9 (x0 : Nat) : invSlot x0 9 = ordMontMul (invSlot x0 8) (invSlot x0 3) := by
  unfold invSlot invTblArr; rw [getD14_9, getD14_8, getD14_3]; rfl
private theorem invSlot_10 (x0 : Nat) : invSlot x0 10 = ordMontMul (invSlot x0 8) (invSlot x0 7) :=
  by
  unfold invSlot invTblArr; rw [getD14_10, getD14_8, getD14_7]; rfl
private theorem invSlot_11 (x0 : Nat) :
    invSlot x0 11 = ordMontMul (ordMontSqrN (invSlot x0 10) 2) (invSlot x0 2) := by
  unfold invSlot invTblArr; rw [getD14_11, getD14_10, getD14_2]; rfl
private theorem invSlot_12 (x0 : Nat) :
    invSlot x0 12 = ordMontMul (ordMontSqrN (invSlot x0 11) 8) (invSlot x0 11) := by
  unfold invSlot invTblArr; rw [getD14_12, getD14_11]; rfl
private theorem invSlot_13 (x0 : Nat) :
    invSlot x0 13 = ordMontMul (ordMontSqrN (invSlot x0 12) 16) (invSlot x0 12) := by
  unfold invSlot invTblArr; rw [getD14_13, getD14_12]; rfl
private theorem invAcc0_eq (x0 : Nat) :
    invAcc0 x0 = ordMontMul (ordMontSqrN (invSlot x0 13) 64) (invSlot x0 13) := by
  unfold invSlot invTblArr; rw [getD14_13]; rfl

private theorem invTblArr_getD (x0 i : Nat) (_hi : i < 14) :
    (invTblArr x0).getD i 0 = invSlot x0 i := rfl

private theorem invSlot_fold_eq (a : Nat) :
    kOrdInvChain.foldl
      (fun acc (sh, idx) => ordMontMul (ordMontSqrN acc sh) ((invTblArr (a % n256)).getD idx 0))
      (invAcc0 (a % n256)) =
    ordMontInvChain a := by
  unfold ordMontInvChain ordChainEval
  extract_lets t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 tbl acc0
  let x0 := a % n256
  have h1 : invS1 x0 = t1 := rfl
  have h2 : invS2 x0 = t2 := by change ordMontMul x0 (invS1 x0) = ordMontMul x0 t1; rw [h1]
  have h3 : invS3 x0 = t3 := by
    change ordMontMul (invS2 x0) (invS1 x0) = ordMontMul t2 t1; rw [h2, h1]
  have h4 : invS4 x0 = t4 := by
    change ordMontMul (invS3 x0) (invS1 x0) = ordMontMul t3 t1; rw [h3, h1]
  have h5 : invS5 x0 = t5 := by change ordMontSqr (invS3 x0) = ordMontSqr t3; rw [h3]
  have h6 : invS6 x0 = t6 := by
    change ordMontMul (invS5 x0) (invS3 x0) = ordMontMul t5 t3; rw [h5, h3]
  have h7 : invS7 x0 = t7 := by
    change ordMontMul (ordMontSqr (invS5 x0)) x0 = ordMontMul (ordMontSqr t5) x0; rw [h5]
  have h8 : invS8 x0 = t8 := by change ordMontSqr (invS7 x0) = ordMontSqr t7; rw [h7]
  have h9 : invS9 x0 = t9 := by
    change ordMontMul (invS8 x0) (invS3 x0) = ordMontMul t8 t3; rw [h8, h3]
  have h10 : invS10 x0 = t10 := by
    change ordMontMul (invS8 x0) (invS7 x0) = ordMontMul t8 t7; rw [h8, h7]
  have h11 : invS11 x0 = t11 := by
    change ordMontMul (ordMontSqrN (invS10 x0) 2) (invS2 x0) = ordMontMul (ordMontSqrN t10 2) t2
    rw [h10, h2]
  have h12 : invS12 x0 = t12 := by
    change ordMontMul (ordMontSqrN (invS11 x0) 8) (invS11 x0) = ordMontMul (ordMontSqrN t11 8) t11
    rw [h11]
  have h13 : invS13 x0 = t13 := by
    change ordMontMul (ordMontSqrN (invS12 x0) 16) (invS12 x0) = ordMontMul (ordMontSqrN t12 16) t12
    rw [h12]
  have hacc : invAcc0 x0 = acc0 := by
    change ordMontMul (ordMontSqrN (invS13 x0) 64) (invS13 x0) = ordMontMul (ordMontSqrN t13 64) t13
    rw [h13]
  have htbl : invTblArr x0 = tbl := by
    unfold invTblArr invS0; dsimp only [tbl]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  clear_value t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 tbl acc0
  change kOrdInvChain.foldl
      (fun acc (sh, idx) => ordMontMul (ordMontSqrN acc sh) ((invTblArr x0).getD idx 0))
      (invAcc0 x0) = _
  rw [htbl, hacc]

/-- Stage 1a: precomputation steps 1..9 filling table slots `1..8`. -/
private theorem ord_inv0_tbl_a {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q1 : Post []} {X1 : XPost} {pTbl : BitVec 64} {F : Mem 64 → Prop}
    {as : List (BitVec 64)} {S0 : List (List (BitVec 64))} {m0 : Mem 64}
    {k : Tup Val [] → Expr Val Cont []}
    (hSqr : Γ.Has "ecdsa_ord_sqr_n_mont" (ecdsaOrdSqrNMontSpec ro))
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro))
    (hRo : EcdsaRoOk ro) (hS0L : S0.length = 14) (hS0B : ∀ s ∈ S0, s.length = 4)
    (hS00 : S0[0]'(by omega) = as) (hm0 : (tblMem pTbl S0 ⋆ F) m0) (hd0 : m0.inter ro.mem = ∅)
    (hk : ∀ (S8 : List (List (BitVec 64))) (m9 : Mem 64),
      (hS8L : S8.length = 14) → (∀ s ∈ S8, s.length = 4) →
      (limbsVal as < n256 →
        ∀ i (hi : i < 9), limbsVal (S8[i]'(by omega)) = invSlot (limbsVal as % n256) i ∧
          limbsVal (S8[i]'(by omega)) < n256) →
      (tblMem pTbl S8 ⋆ F) m9 → m9.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q1 X1 (k ()) m9) :
    wpRoInd ro Γ Ψ Q1 X1
      (tblSqrE pTbl 1 0 1 fun _ =>
       tblMulE pTbl 2 0 1 fun _ =>
       tblMulE pTbl 3 2 1 fun _ =>
       tblMulE pTbl 4 3 1 fun _ =>
       tblSqrE pTbl 5 3 1 fun _ =>
       tblMulE pTbl 6 5 3 fun _ =>
       tblSqrE pTbl 7 5 1 fun _ =>
       tblMulE pTbl 7 7 0 fun _ =>
       tblSqrE pTbl 8 7 1 k) m0 := by
  refine wr_tbl_sqr hSqr hRo hd0 1 0 1 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) hS0B hm0 fun r1 S1 m1 hS1Eq hr1L hS1L hS1B hr1V hm1 hd1 => ?_
  refine wr_tbl_mul hMul hRo hd1 2 0 1 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS1B hm1 fun r2 S2 m2 hS2Eq hr2L hS2L hS2B hr2V hm2 hd2 => ?_
  refine wr_tbl_mul hMul hRo hd2 3 2 1 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS2B hm2 fun r3 S3 m3 hS3Eq hr3L hS3L hS3B hr3V hm3 hd3 => ?_
  refine wr_tbl_mul hMul hRo hd3 4 3 1 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS3B hm3 fun r4 S4 m4 hS4Eq hr4L hS4L hS4B hr4V hm4 hd4 => ?_
  refine wr_tbl_sqr hSqr hRo hd4 5 3 1 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) hS4B hm4 fun r5 S5 m5 hS5Eq hr5L hS5L hS5B hr5V hm5 hd5 => ?_
  refine wr_tbl_mul hMul hRo hd5 6 5 3 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS5B hm5 fun r6 S6 m6 hS6Eq hr6L hS6L hS6B hr6V hm6 hd6 => ?_
  refine wr_tbl_sqr hSqr hRo hd6 7 5 1 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) hS6B hm6 fun r7a S7a m7 hS7aEq hr7aL hS7aL hS7aB hr7aV hm7 hd7 => ?_
  refine wr_tbl_mul hMul hRo hd7 7 7 0 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS7aB hm7 fun r7 S7 m8 hS7Eq hr7L hS7L hS7B hr7V hm8 hd8 => ?_
  refine wr_tbl_sqr hSqr hRo hd8 8 7 1 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) hS7B hm8 fun r8 S8 m9 hS8Eq hr8L hS8L hS8B hr8V hm9 hd9 => ?_
  refine hk S8 m9 (by omega) hS8B (fun hasLt => ?_) hm9 hd9
  intro i hi
  let x0 := limbsVal as % n256
  have hx0 : limbsVal as = invSlot x0 0 := by rw [invSlot_0]; exact (Nat.mod_eq_of_lt hasLt).symm
  have h1 : limbsVal r1 = invSlot x0 1 ∧ limbsVal r1 < n256 := by
    rw [hS00] at hr1V; obtain ⟨hv, hl⟩ := hr1V hasLt
    rw [ordMontSqrN_1, hx0, ← invSlot_1] at hv; exact ⟨hv, hl⟩
  have h2 : limbsVal r2 = invSlot x0 2 ∧ limbsVal r2 < n256 := by
    have ha0 : S1[0]'(by omega) = as := by simp [hS1Eq, hS00]
    have hb1 : S1[1]'(by omega) = r1 := by simp [hS1Eq]
    rw [ha0, hb1] at hr2V; obtain ⟨hv, hl⟩ := hr2V h1.2
    rw [hx0, h1.1, ← invSlot_2] at hv; exact ⟨hv, hl⟩
  have h3 : limbsVal r3 = invSlot x0 3 ∧ limbsVal r3 < n256 := by
    have ha2 : S2[2]'(by omega) = r2 := by simp [hS2Eq]
    have hb1 : S2[1]'(by omega) = r1 := by simp [hS2Eq, hS1Eq]
    rw [ha2, hb1] at hr3V; obtain ⟨hv, hl⟩ := hr3V h1.2
    rw [h2.1, h1.1, ← invSlot_3] at hv; exact ⟨hv, hl⟩
  have h4 : limbsVal r4 = invSlot x0 4 ∧ limbsVal r4 < n256 := by
    have ha3 : S3[3]'(by omega) = r3 := by simp [hS3Eq]
    have hb1 : S3[1]'(by omega) = r1 := by simp [hS3Eq, hS2Eq, hS1Eq]
    rw [ha3, hb1] at hr4V; obtain ⟨hv, hl⟩ := hr4V h1.2
    rw [h3.1, h1.1, ← invSlot_4] at hv; exact ⟨hv, hl⟩
  have h5 : limbsVal r5 = invSlot x0 5 ∧ limbsVal r5 < n256 := by
    have ha3 : S4[3]'(by omega) = r3 := by simp [hS4Eq, hS3Eq]
    rw [ha3] at hr5V; obtain ⟨hv, hl⟩ := hr5V h3.2
    rw [ordMontSqrN_1, h3.1, ← invSlot_5] at hv; exact ⟨hv, hl⟩
  have h6 : limbsVal r6 = invSlot x0 6 ∧ limbsVal r6 < n256 := by
    have ha5 : S5[5]'(by omega) = r5 := by simp [hS5Eq]
    have hb3 : S5[3]'(by omega) = r3 := by simp [hS5Eq, hS4Eq, hS3Eq]
    rw [ha5, hb3] at hr6V; obtain ⟨hv, hl⟩ := hr6V h3.2
    rw [h5.1, h3.1, ← invSlot_6] at hv; exact ⟨hv, hl⟩
  have h7a : limbsVal r7a = ordMontSqr (invSlot x0 5) ∧ limbsVal r7a < n256 := by
    have ha5 : S6[5]'(by omega) = r5 := by simp [hS6Eq, hS5Eq]
    rw [ha5] at hr7aV; obtain ⟨hv, hl⟩ := hr7aV h5.2
    rw [ordMontSqrN_1, h5.1] at hv; exact ⟨hv, hl⟩
  have h7 : limbsVal r7 = invSlot x0 7 ∧ limbsVal r7 < n256 := by
    have ha7 : S7a[7]'(by omega) = r7a := by simp [hS7aEq]
    have hb0 : S7a[0]'(by omega) = as := by
      simp [hS7aEq, hS6Eq, hS5Eq, hS4Eq, hS3Eq, hS2Eq, hS1Eq, hS00]
    rw [ha7, hb0] at hr7V; obtain ⟨hv, hl⟩ := hr7V hasLt
    rw [h7a.1, hx0, ← invSlot_7] at hv; exact ⟨hv, hl⟩
  have h8 : limbsVal r8 = invSlot x0 8 ∧ limbsVal r8 < n256 := by
    have ha7 : S7[7]'(by omega) = r7 := by simp [hS7Eq]
    rw [ha7] at hr8V; obtain ⟨hv, hl⟩ := hr8V h7.2
    rw [ordMontSqrN_1, h7.1, ← invSlot_8] at hv; exact ⟨hv, hl⟩
  match i with
  | 0 =>
    have h0 : S8[0]'(by omega) = as := by
      simp [hS8Eq, hS7Eq, hS7aEq, hS6Eq, hS5Eq, hS4Eq, hS3Eq, hS2Eq, hS1Eq, hS00]
    rw [h0]; exact ⟨hx0, hasLt⟩
  | 1 =>
    have h' : S8[1]'(by omega) = r1 := by
      simp [hS8Eq, hS7Eq, hS7aEq, hS6Eq, hS5Eq, hS4Eq, hS3Eq, hS2Eq, hS1Eq]
    rw [h']; exact h1
  | 2 =>
    have h' : S8[2]'(by omega) = r2 := by
      simp [hS8Eq, hS7Eq, hS7aEq, hS6Eq, hS5Eq, hS4Eq, hS3Eq, hS2Eq]
    rw [h']; exact h2
  | 3 =>
    have h' : S8[3]'(by omega) = r3 := by
      simp [hS8Eq, hS7Eq, hS7aEq, hS6Eq, hS5Eq, hS4Eq, hS3Eq]
    rw [h']; exact h3
  | 4 =>
    have h' : S8[4]'(by omega) = r4 := by
      simp [hS8Eq, hS7Eq, hS7aEq, hS6Eq, hS5Eq, hS4Eq]
    rw [h']; exact h4
  | 5 =>
    have h' : S8[5]'(by omega) = r5 := by
      simp [hS8Eq, hS7Eq, hS7aEq, hS6Eq, hS5Eq]
    rw [h']; exact h5
  | 6 =>
    have h' : S8[6]'(by omega) = r6 := by
      simp [hS8Eq, hS7Eq, hS7aEq, hS6Eq]
    rw [h']; exact h6
  | 7 =>
    have h' : S8[7]'(by omega) = r7 := by
      simp [hS8Eq, hS7Eq]
    rw [h']; exact h7
  | 8 =>
    have h' : S8[8]'(by omega) = r8 := by simp [hS8Eq]
    rw [h']; exact h8
  | _ + 9 => omega

/-- Stage 1b: precomputation steps 10..17 filling slots `9..13`, plus initial `out4` setup. -/
private theorem ord_inv0_tbl_b {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q1 : Post []} {X1 : XPost} {out4 pTbl : BitVec 64} {R : Mem 64 → Prop}
    {as : List (BitVec 64)} {S8 : List (List (BitVec 64))} {m9 : Mem 64}
    {k : Tup Val [] → Expr Val Cont []}
    (hSqr : Γ.Has "ecdsa_ord_sqr_n_mont" (ecdsaOrdSqrNMontSpec ro))
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro))
    (hRo : EcdsaRoOk ro) (hS8L : S8.length = 14) (hS8B : ∀ s ∈ S8, s.length = 4)
    (hS8V : limbsVal as < n256 →
      ∀ i (hi : i < 9), limbsVal (S8[i]'(by omega)) = invSlot (limbsVal as % n256) i ∧
        limbsVal (S8[i]'(by omega)) < n256)
    (hm9 : (tblMem pTbl S8 ⋆ (region out4 32 ⋆ R)) m9) (hd9 : m9.inter ro.mem = ∅)
    (hk : ∀ (SFin : List (List (BitVec 64))) (acc0 : List (BitVec 64)) (m19 : Mem 64),
      (hSFinL : SFin.length = 14) → (∀ s ∈ SFin, s.length = 4) → acc0.length = 4 →
      (limbsVal as < n256 →
        (∀ i (hi : i < 14),
          limbsVal (SFin[i]'(by omega)) = (invTblArr (limbsVal as % n256)).getD i 0 ∧
          limbsVal (SFin[i]'(by omega)) < n256) ∧
        limbsVal acc0 = invAcc0 (limbsVal as % n256) ∧ limbsVal acc0 < n256) →
      (array64 out4 acc0 ⋆ tblMem pTbl SFin ⋆ R) m19 → m19.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q1 X1 (k ()) m19) :
    wpRoInd ro Γ Ψ Q1 X1
      (tblMulE pTbl 9 8 3 fun _ =>
       tblMulE pTbl 10 8 7 fun _ =>
       tblSqrE pTbl 11 10 2 fun _ =>
       tblMulE pTbl 11 11 2 fun _ =>
       tblSqrE pTbl 12 11 8 fun _ =>
       tblMulE pTbl 12 12 11 fun _ =>
       tblSqrE pTbl 13 12 16 fun _ =>
       tblMulE pTbl 13 13 12 fun _ =>
       .let_ (op1 (.sext 32 64) (Arg.imm 52#32)) fun a1 =>
       .let_ (op2 (.mul i64) (Arg.var a1.1) (Arg.imm 8#64)) fun a2 =>
       .let_ (op2 (.add i64) (Arg.var pTbl) (Arg.var a2.1)) fun a3 =>
       .call (as := [i64, i64, i64]) (bs := []) "ecdsa_ord_sqr_n_mont"
         (Arg.var out4, Arg.var a3.1, Arg.imm 64#64, ()) fun _ =>
       .let_ (op1 (.sext 32 64) (Arg.imm 52#32)) fun b1 =>
       .let_ (op2 (.mul i64) (Arg.var b1.1) (Arg.imm 8#64)) fun b2 =>
       .let_ (op2 (.add i64) (Arg.var pTbl) (Arg.var b2.1)) fun b3 =>
       .call (as := [i64, i64, i64]) (bs := []) "ecdsa_ord_mul_mont"
         (Arg.var out4, Arg.var out4, Arg.var b3.1, ()) k) m9 := by
  refine wr_tbl_mul hMul hRo hd9 9 8 3 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS8B hm9 fun r9 S9 m10 hS9Eq hr9L hS9L hS9B hr9V hm10 hd10 => ?_
  refine wr_tbl_mul hMul hRo hd10 10 8 7 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS9B hm10 fun r10 S10 m11 hS10Eq hr10L hS10L hS10B hr10V hm11 hd11 => ?_
  refine wr_tbl_sqr hSqr hRo hd11 11 10 2 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) hS10B hm11 fun r11a S11a m12 hS11aEq hr11aL hS11aL hS11aB hr11aV hm12 hd12 => ?_
  refine wr_tbl_mul hMul hRo hd12 11 11 2 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS11aB hm12 fun r11 S11 m13 hS11Eq hr11L hS11L hS11B hr11V hm13 hd13 => ?_
  refine wr_tbl_sqr hSqr hRo hd13 12 11 8 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) hS11B hm13 fun r12a S12a m14 hS12aEq hr12aL hS12aL hS12aB hr12aV hm14 hd14 => ?_
  refine wr_tbl_mul hMul hRo hd14 12 12 11 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS12aB hm14 fun r12 S12 m15 hS12Eq hr12L hS12L hS12B hr12V hm15 hd15 => ?_
  refine wr_tbl_sqr hSqr hRo hd15 13 12 16 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) hS12B hm15 fun r13a S13a m16 hS13aEq hr13aL hS13aL hS13aB hr13aV hm16 hd16 => ?_
  refine wr_tbl_mul hMul hRo hd16 13 13 12 (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) hS13aB hm16 fun r13 SFin m17 hSFinEq hr13L hSFinL hSFinB hr13V hm17 hd17 => ?_
  have hSFinL14 : SFin.length = 14 := by omega
  refine wr_sext (wr_mul (wr_add ?_))
  obtain ⟨m17F, hm17FEq, hm17FP⟩ := sep_exists_split (by fperm hm17 :
    ((tblMem pTbl SFin ⋆ R) ⋆ region out4 32) m17)
  obtain ⟨bsO0, hbsO0L, hm17At⟩ := sep_region_to_bytes (by fperm hm17FEq :
    (region out4 32 ⋆ Eq m17F) m17)
  have h13Lt : 13 < SFin.length := by omega
  have hfr13 : EcdsaFrameReadable ro m17 (Eq m17F) (pTbl + BitVec.ofNat 64 (32 * 13))
      (bytes64 (SFin[13]'h13Lt)) := Or.inl fun mr hmr => by
    subst hmr
    exact tblMem_ramReadable (k := 13) h13Lt (hSFinB _ (List.getElem_mem h13Lt)) hm17FP
  let P18 : Post [] := fun _ m18 => ∃ a0 : List (BitVec 64), a0.length = 4 ∧
    (limbsVal (SFin[13]'h13Lt) < n256 →
      limbsVal a0 = ordMontSqrN (limbsVal (SFin[13]'h13Lt)) 64 ∧ limbsVal a0 < n256) ∧
    (array64 out4 a0 ⋆ tblMem pTbl SFin ⋆ R) m18 ∧ m18.inter ro.mem = ∅
  have hC18 : Γ "ecdsa_ord_sqr_n_mont" [i64, i64, i64] []
      (out4, pTbl + BitVec.ofNat 64 (32 * 13), 64#64, ()) m17 P18 X1 :=
    hSqr _ _ _ _ ⟨hRo, hd17, SFin[13]'h13Lt, Eq m17F, hSFinB _ (List.getElem_mem h13Lt),
      Or.inr ⟨by fperm hm17FEq, hfr13⟩, fun a0 m18 ha0L ha0V hm18 => by
        rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at ha0V
        have hd18 := sep_inter_empty_replace (by rw [hbsO0L, bytes64_length, ha0L]) hd17
          hm17At (array64_to_bytes_sep (xs := a0) (by rw [ha0L]; decide) hm18)
        have hm18' := sep_subst_eq_l (by fperm hm18 : (Eq m17F ⋆ array64 out4 a0) m18) hm17FP
        exact ⟨a0, ha0L, ha0V, by fperm hm18', hd18⟩⟩
  refine wr_call (P := P18) (E := X1) (by
    dsimp only [vals, Arg.val]
    rw [show BitVec.signExtend 64 52#32 * 8#64 = BitVec.ofNat 64 (32 * 13) by decide]; exact hC18)
    (fun ⟨⟩ m18 ⟨a0, ha0L, ha0V, hm18, hd18⟩ => ?_) (fun _ _ _ _ hx => hx)
  refine wr_sext (wr_mul (wr_add ?_))
  obtain ⟨m18F, hm18FEq, hm18FP⟩ := sep_exists_split (by fperm hm18 :
    ((tblMem pTbl SFin ⋆ R) ⋆ array64 out4 a0) m18)
  have hm18At := array64_to_bytes_sep (xs := a0) (by rw [ha0L]; decide) (by fperm hm18FEq)
  have hbrOut18 : BytesReadable ro m18 out4 (bytes64 a0) := Or.inl ⟨Eq m18F, hm18At⟩
  have hbr13_18 := tblMem_bytesReadable (ro := ro) (k := 13) h13Lt
    (hSFinB _ (List.getElem_mem h13Lt)) (by fperm hm18 : (tblMem pTbl SFin ⋆ _) m18)
  let P19 : Post [] := fun _ m19 => ∃ acc0 : List (BitVec 64), acc0.length = 4 ∧
    (limbsVal (SFin[13]'h13Lt) < n256 →
      limbsVal acc0 = ordMontMul (limbsVal a0) (limbsVal (SFin[13]'h13Lt)) ∧
      limbsVal acc0 < n256) ∧
    (array64 out4 acc0 ⋆ tblMem pTbl SFin ⋆ R) m19 ∧ m19.inter ro.mem = ∅
  have hC19 : Γ "ecdsa_ord_mul_mont" [i64, i64, i64] []
      (out4, out4, pTbl + BitVec.ofNat 64 (32 * 13), ()) m18 P19 X1 :=
    hMul _ _ _ _ ⟨hRo, hd18, a0, SFin[13]'h13Lt, Eq m18F, ha0L,
      hSFinB _ (List.getElem_mem h13Lt),
      array64_to_region_sep (xs := a0) (by rw [ha0L]) (by decide) (by fperm hm18FEq),
      hbrOut18, hbr13_18, fun acc0 m19 hacc0L _ hacc0V hm19 => by
        have hd19 := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, ha0L, hacc0L])
          hd18 hm18At (array64_to_bytes_sep (xs := acc0) (by rw [hacc0L]; decide) hm19)
        have hm19' := sep_subst_eq_l (by fperm hm19 : (Eq m18F ⋆ array64 out4 acc0) m19) hm18FP
        exact ⟨acc0, hacc0L, hacc0V, by fperm hm19', hd19⟩⟩
  refine wr_call (P := P19) (E := X1) (by
    dsimp only [vals, Arg.val]
    rw [show BitVec.signExtend 64 52#32 * 8#64 = BitVec.ofNat 64 (32 * 13) by decide]; exact hC19)
    (fun ⟨⟩ m19 ⟨acc0, hacc0L, hacc0V, hm19, hd19⟩ => ?_) (fun _ _ _ _ hx => hx)
  refine hk SFin acc0 m19 hSFinL14 hSFinB hacc0L (fun hasLt => ?_) hm19 hd19
  let x0 := limbsVal as % n256
  have hp := hS8V hasLt
  have h2 := hp 2 (by decide); have h3 := hp 3 (by decide)
  have h7 := hp 7 (by decide); have h8 := hp 8 (by decide)
  have h9 : limbsVal r9 = invSlot x0 9 ∧ limbsVal r9 < n256 := by
    obtain ⟨hv, hl⟩ := hr9V h3.2; rw [h8.1, h3.1, ← invSlot_9] at hv; exact ⟨hv, hl⟩
  have h10 : limbsVal r10 = invSlot x0 10 ∧ limbsVal r10 < n256 := by
    have ha8 : S9[8]'(by omega) = S8[8]'(by omega) := by simp [hS9Eq]
    have hb7 : S9[7]'(by omega) = S8[7]'(by omega) := by simp [hS9Eq]
    rw [ha8, hb7] at hr10V; obtain ⟨hv, hl⟩ := hr10V h7.2
    rw [h8.1, h7.1, ← invSlot_10] at hv; exact ⟨hv, hl⟩
  have h11a : limbsVal r11a = ordMontSqrN (invSlot x0 10) 2 ∧ limbsVal r11a < n256 := by
    have ha10 : S10[10]'(by omega) = r10 := by simp [hS10Eq]
    rw [ha10] at hr11aV; obtain ⟨hv, hl⟩ := hr11aV h10.2
    rw [h10.1] at hv; exact ⟨hv, hl⟩
  have h11 : limbsVal r11 = invSlot x0 11 ∧ limbsVal r11 < n256 := by
    have ha11 : S11a[11]'(by omega) = r11a := by simp [hS11aEq]
    have hb2 : S11a[2]'(by omega) = S8[2]'(by omega) := by simp [hS11aEq, hS10Eq, hS9Eq]
    rw [ha11, hb2] at hr11V; obtain ⟨hv, hl⟩ := hr11V h2.2
    rw [h11a.1, h2.1, ← invSlot_11] at hv; exact ⟨hv, hl⟩
  have h12a : limbsVal r12a = ordMontSqrN (invSlot x0 11) 8 ∧ limbsVal r12a < n256 := by
    have ha11 : S11[11]'(by omega) = r11 := by simp [hS11Eq]
    rw [ha11] at hr12aV; obtain ⟨hv, hl⟩ := hr12aV h11.2
    rw [h11.1] at hv; exact ⟨hv, hl⟩
  have h12 : limbsVal r12 = invSlot x0 12 ∧ limbsVal r12 < n256 := by
    have ha12 : S12a[12]'(by omega) = r12a := by simp [hS12aEq]
    have hb11 : S12a[11]'(by omega) = r11 := by simp [hS12aEq, hS11Eq]
    rw [ha12, hb11] at hr12V; obtain ⟨hv, hl⟩ := hr12V h11.2
    rw [h12a.1, h11.1, ← invSlot_12] at hv; exact ⟨hv, hl⟩
  have h13a : limbsVal r13a = ordMontSqrN (invSlot x0 12) 16 ∧ limbsVal r13a < n256 := by
    have ha12 : S12[12]'(by omega) = r12 := by simp [hS12Eq]
    rw [ha12] at hr13aV; obtain ⟨hv, hl⟩ := hr13aV h12.2
    rw [h12.1] at hv; exact ⟨hv, hl⟩
  have h13 : limbsVal r13 = invSlot x0 13 ∧ limbsVal r13 < n256 := by
    have ha13 : S13a[13]'(by omega) = r13a := by simp [hS13aEq]
    have hb12 : S13a[12]'(by omega) = r12 := by simp [hS13aEq, hS12Eq]
    rw [ha13, hb12] at hr13V; obtain ⟨hv, hl⟩ := hr13V h12.2
    rw [h13a.1, h12.1, ← invSlot_13] at hv; exact ⟨hv, hl⟩
  have hS13 : SFin[13]'(by omega) = r13 := by simp [hSFinEq]
  have hA0 : limbsVal a0 = ordMontSqrN (invSlot x0 13) 64 ∧ limbsVal a0 < n256 := by
    rw [hS13] at ha0V; obtain ⟨hv, hl⟩ := ha0V h13.2; rw [h13.1] at hv; exact ⟨hv, hl⟩
  have hAcc0 : limbsVal acc0 = invAcc0 x0 ∧ limbsVal acc0 < n256 := by
    rw [hS13] at hacc0V; obtain ⟨hv, hl⟩ := hacc0V h13.2; rw [hA0.1, h13.1, ← invAcc0_eq] at hv
    exact ⟨hv, hl⟩
  refine ⟨fun i hi => ?_, hAcc0⟩
  rw [invTblArr_getD x0 i hi]
  by_cases hi9 : i < 9
  · have hEq : SFin[i]'(by omega) = S8[i]'(by omega) := by
      have hn9 : 9 ≠ i := by omega
      have hn10 : 10 ≠ i := by omega
      have hn11 : 11 ≠ i := by omega
      have hn12 : 12 ≠ i := by omega
      have hn13 : 13 ≠ i := by omega
      simp [hSFinEq, hS13aEq, hS12Eq, hS12aEq, hS11Eq, hS11aEq, hS10Eq, hS9Eq,
        hn9, hn10, hn11, hn12, hn13]
    rw [hEq]; exact hp i hi9
  · match i with
    | 9 =>
      have h' : SFin[9]'(by omega) = r9 := by
        simp [hSFinEq, hS13aEq, hS12Eq, hS12aEq, hS11Eq, hS11aEq, hS10Eq, hS9Eq]
      rw [h']; exact h9
    | 10 =>
      have h' : SFin[10]'(by omega) = r10 := by
        simp [hSFinEq, hS13aEq, hS12Eq, hS12aEq, hS11Eq, hS11aEq, hS10Eq]
      rw [h']; exact h10
    | 11 =>
      have h' : SFin[11]'(by omega) = r11 := by
        simp [hSFinEq, hS13aEq, hS12Eq, hS12aEq, hS11Eq]
      rw [h']; exact h11
    | 12 =>
      have h' : SFin[12]'(by omega) = r12 := by
        simp [hSFinEq, hS13aEq, hS12Eq]
      rw [h']; exact h12
    | 13 => rw [hS13]; exact h13
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
    | _ + 14 => omega

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_ord_inv0_mont`. -/
public theorem ecdsa_ord_inv0_mont_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSqr : Γ.Has "ecdsa_ord_sqr_n_mont" (ecdsaOrdSqrNMontSpec ro))
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro))
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, ecdsaOrdInv0MontSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_ord_inv0_mont_body a m Q X := by
  rintro ⟨out4, in4, ⟨⟩⟩ m Q X ⟨hRo, hdisj, as, R, hasL, hm0, hbrIn, hQ⟩
  obtain ⟨pP, R_p, hPAddr, _, hPMem⟩ := hRo.inv_p
  obtain ⟨pI, R_i, hIAddr, _, hIMem⟩ := hRo.inv_i
  unfold Func.wpRoInd ecdsa_ord_inv0_mont_body
  refine wpRoInd_sa_region (size := 448) (align := 8) (H := Eq m) rfl ⟨by decide, ⟨2, rfl⟩,
    by decide⟩
    hdisj fun pTbl mA hmA hdisjA done hdone => ?_
  refine wpRoInd_zero_bytes_loop_reg (by decide) hmA hdisjA fun mZ hmZ hdisjZ => ?_
  obtain ⟨slots0, hslots0L, hslots0B, hmTbl0⟩ := region448_to_tblMem pTbl hmZ
  obtain ⟨Ft0, hEq0, hSet0⟩ := tblMemAux_focus 0 slots0 0 (by omega) pTbl
  have hmS0 : (array64 pTbl (slots0[0]'(by omega)) ⋆ (Ft0 ⋆ Eq m)) mZ := by
    unfold tblMem at hmTbl0; rw [hEq0, Nat.zero_add, Nat.mul_zero,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hmTbl0
    fperm hmTbl0
  -- 1. Copy loop `for (j = 0; j < 4; j++) tbl[j] = in4[j];`
  refine wpRoInd_loop_mem (α := Nat) (proj := fun j => (BitVec.ofNat 64 j, ()))
    (μ := fun j => 4 - j)
    (Inv := fun j ml => j ≤ 4 ∧ ml.inter ro.mem = ∅ ∧
      ∃ cur : List (BitVec 64), cur.length = 4 ∧ cur.take j = as.take j ∧
        (array64 pTbl cur ⋆ (Ft0 ⋆ Eq m)) ml)
    (hentry := fun J hJ =>
      wr_jump (hJ 0 mZ ⟨Nat.zero_le 4, hdisjZ, slots0[0]'(by omega),
        hslots0B _ (List.getElem_mem _), rfl, hmS0⟩))
    (hbody := fun J j ml ⟨hj, hmd, cur, hcurL, hpref, hml⟩ ih => by
      simp only [Blocks.get]
      refine wr_cmp (wr_jnz ?_ ?_)
      · intro hcond
        have hjlt : j < 4 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
            show (4 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq] at hcond; exact hcond
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
        have hmul8 : BitVec.ofNat 64 j * (8 : BitVec 64) = BitVec.ofNat 64 (8 * j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mul_comm]
        rw [hmul8]
        have hbrIn_l : BytesReadable ro ml in4 (bytes64 as) := by
          rcases hbrIn with ⟨Rx, hRx⟩ | ⟨_, R_ro, hro⟩
          · exact Or.inl ⟨Rx ⋆ array64 pTbl cur ⋆ Ft0, by
              have h := sep_subst_eq_l (by fperm hml : (Eq m ⋆ (array64 pTbl cur ⋆ Ft0)) ml) hRx
              fperm h⟩
          · exact Or.inr ⟨hmd, R_ro, hro⟩
        have hld := load_u64_of_bytesReadable hbrIn_l (i := j) (by omega) (by rw [hasL]; decide)
        obtain ⟨hst, hm'⟩ := array64_store_idx (i := j) (by omega) (as[j]'(by omega)) hml
        have hadd1 : BitVec.ofNat 64 j + (1 : BitVec 64) = BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)]
        have hpref' : (cur.set j (as[j]'(by omega))).take (j + 1) = as.take (j + 1) := by
          rw [List.take_succ_eq_append_getElem (by simp [hcurL]; omega),
            List.take_succ_eq_append_getElem (by omega : j < as.length),
            List.take_set_of_le (Nat.le_refl j), hpref, List.getElem_set_self]
        refine ⟨as[j]'(by omega), hld, hst, ?_⟩
        rw [hadd1]
        exact ih (j + 1) _ (by omega) ⟨by omega, storeMem_inter_eq_empty_of_disjoint hmd hst,
          cur.set j (as[j]'(by omega)), by simp [hcurL], hpref', hm'⟩
      · intro hcond
        have hjeq : j = 4 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
            show (4 : BitVec 64).toNat = 4 from rfl, decide_eq_false_iff_not] at hcond; omega
        have hcurEq : cur = as := by
          rw [← List.take_length (l := cur), hcurL, ← hjeq, hpref, hjeq, ← hasL, List.take_length]
        rw [hcurEq] at hml
        obtain ⟨S0, hS0Eq⟩ : ∃ s, s = slots0.set 0 as := ⟨_, rfl⟩
        have hS0L : S0.length = 14 := by simp [hS0Eq, hslots0L]
        have hS0B : ∀ s ∈ S0, s.length = 4 := by
          intro s hs; rw [hS0Eq] at hs; rcases mem_set_or hs with hs0 | rfl
          · exact hslots0B s hs0
          · exact hasL
        have hS00 : S0[0]'(by omega) = as := by simp [hS0Eq]
        have hm0T : (tblMem pTbl S0 ⋆ Eq m) ml := by
          rw [hS0Eq]; unfold tblMem; rw [hSet0 as, Nat.zero_add, Nat.mul_zero,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          fperm hml
        have hm0Out : (tblMem pTbl S0 ⋆ (region out4 32 ⋆ R)) ml := by
          have h := sep_subst_eq_l (by fperm hm0T : (Eq m ⋆ tblMem pTbl S0) ml) hm0; fperm h
        -- 2. Dispatch Stage 1a -> Stage 1b -> Stage 2 (`ord_inv0_loop27`)!
        refine ord_inv0_tbl_a hSqr hMul hRo hS0L hS0B hS00 hm0Out hmd
          fun S8 m9 hS8L hS8B hS8V hm9 hd9 => ?_
        refine ord_inv0_tbl_b hSqr hMul hRo hS8L hS8B hS8V hm9 hd9
          fun SFin acc0 m19 hSFinL hSFinB hacc0L hTblMatch hm19 hd19 => ?_
        exact ord_inv0_loop27 hSqr hMul hMz hRo hPAddr hPMem hIAddr hIMem hSFinL hSFinB
          hacc0L hm19 hd19 hTblMatch (invSlot_fold_eq (limbsVal as)) fun acc mF haccL hvalFin hmFReg
            =>
            hdone () mF (array64 out4 acc ⋆ R) (by fperm hmFReg) fun mOut hmOut =>
              hQ acc mOut haccL hvalFin hmOut)

#assert_std3 ecdsa_ord_inv0_mont_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
