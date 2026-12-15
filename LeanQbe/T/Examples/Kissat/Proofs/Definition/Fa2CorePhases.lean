/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa2Helpers
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Modular FrameCalc Phases for `kissat_def_kitten_core`
(`Proofs.Definition.Fa2CorePhases`)

Splits the trail-traceback loop (`core_phase2_trace_wp`) and Phase-3 active-clause closure
(`core_phase3_clause_wp`) into separate declarations using `KittenScrOff` direct scratch-step
combinators, together with semantic core-unsatisfiability (`CoreTraceSem`, `CorePhase3Sem`,
`dk6_core_inv_of_fidCoreInv`, `dk6_core_unsat_of_phase3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 0. Pure `Nat` & Scratch-Region Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem n_2lt8 {w nc mv : Nat} (hw : w < 2 * nc) (hnc : nc ≤ 4 * mv) : w < 8 * mv := by
  have h := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left 2 hnc); rwa [← Nat.mul_assoc] at h
private theorem n_le_u32 {a len : Nat} (ha : a ≤ len) (hl : len < 2 ^ 30) : a < 2 ^ 32 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt ha hl) (d_true rfl)
private theorem n_lt_u32 {a len : Nat} (ha : a < len) (hl : len < 2 ^ 30) : a < 2 ^ 32 :=
  n_le_u32 (Nat.le_of_lt ha) hl
private theorem n_lt_of_lt_eq_succ {a b c : Nat} (h1 : a < c) (h2 : c = b + 1) (h3 : a ≠ b) :
    a < b := by rw [h2] at h1; exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h3
private theorem k_mul1 {a b : Nat} (h : a < b) : a < 1 * b := (Nat.one_mul b).symm ▸ h
private theorem k_ble (k1 k2 : Nat) {mv : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv := Nat.add_le_add_left (Nat.mul_le_mul_right mv (d_true hk)) _
private theorem k_rge (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x := Nat.le_trans (k_ble k1 k2 hk) (Nat.le_add_right _ _)
private theorem k_rlt (k1 c1 k2 : Nat) {mv x : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (d_true hk); rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
private theorem k_rlen (k c : Nat) {mv x len : Nat} (hx : x < c * mv)
    (hb : 4224 + 47 * mv ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len := Nat.lt_of_lt_of_le (k_rlt k c 47 hx hk) hb
private theorem k_r0_lt (k2 : Nat) {mv x : Nat} (hx : x < mv) (hk : decide (1 ≤ k2) = true) :
    4224 + x < 4224 + k2 * mv := by
  have h := k_rlt 0 1 k2 (k_mul1 hx) hk; rwa [Nat.zero_mul, Nat.add_zero] at h
private theorem k_r1_lt (k2 : Nat) {mv x : Nat} (hx : x < mv) (hk : decide (2 ≤ k2) = true) :
    4224 + mv + x < 4224 + k2 * mv := by
  have h := k_rlt 1 1 k2 (k_mul1 hx) hk; rwa [Nat.one_mul] at h
private theorem k_ar2_lt {mv x y acap len : Nat} (hxy : x + y < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x + y < len :=
  Nat.add_assoc (4224 + 47 * mv) x y ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hxy _) hfit
private theorem k_ar3_lt {mv x y z acap len : Nat} (hxyz : x + y + z < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x + y + z < len := by
  rw [Nat.add_assoc (4224 + 47 * mv) x y, Nat.add_assoc (4224 + 47 * mv) (x + y) z]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hxyz _) hfit
private theorem k_hdr_ne {i a b : Nat} (hi : decide (i < 4224) = true) : 4224 + a + b ≠ i :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true hi) scr_ge4224)
private theorem k_same_ne {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem k_rne (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x ≠ 4224 + k2 * mv + y :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_rlt k1 c1 k2 hx hk) (Nat.le_add_right _ _))
private theorem dk6_off_add_lt {scr : List (BitVec 32)} {cid off k : Nat}
    (hend : dk6End scr cid ≤ off) (hk : k < dk6Sz scr cid) : dk6Off scr cid + k < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (Nat.le_add_right _ _) hend)
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hend
private theorem dk6_off_sz_add_lt {scr : List (BitVec 32)} {cid off j : Nat}
    (hend : dk6End scr cid ≤ off) (hlrn : dk6IsLrn scr cid) (hj : j < dk6Aux scr cid) :
    dk6Off scr cid + dk6Sz scr cid + j < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hend
  · exact absurd hlrn ‹_›
private theorem n_xor1_mod2 (l : Nat) : (l ^^^ 1) % 2 = 1 - l % 2 := by
  rw [fa1_nat_xor1_eq]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> rw [h]
  · rw [Nat.mul_zero, Nat.sub_zero, Nat.add_mod, h]
  · have hd := (Nat.div_add_mod l 2).symm; rw [h] at hd
    have hsub : l + 1 - 2 * 1 = 2 * (l / 2) := by
      conv => lhs; rw [hd]
      rw [show 2 * 1 = 2 from rfl, Nat.add_assoc, show 1 + 1 = 2 from rfl, Nat.add_sub_cancel]
    rw [hsub, Nat.mul_mod_right]
private theorem hik_hdr_eq {scr0 scr : List (BitVec 32)} {mv nc i : Nat}
    (hb : 4224 + 47 * mv ≤ scr0.length) (hik : FidCoreInv scr0 mv nc scr)
    (hi : decide (i < 4224) = true) : scr[i]? = scr0[i]? :=
  hik.2.2.1 i (Nat.lt_of_lt_of_le (d_true hi) (Nat.le_trans (Nat.le_add_right _ _) hb))
    (Or.inl (Nat.lt_of_lt_of_le (d_true hi) (Nat.le_add_right _ _)))
private theorem hik_mv {scr0 scr : List (BitVec 32)} {mv nc : Nat}
    (hmv : (scr0[fkhMaxV]?.getD 0#32).toNat = mv) (hb : 4224 + 47 * mv ≤ scr0.length)
    (hik : FidCoreInv scr0 mv nc scr) : (scr[fkhMaxV]?.getD 0#32).toNat = mv := by
  rw [hik_hdr_eq hb hik rfl, hmv]
private theorem hik_core_set_flags {scr0 scr : List (BitVec 32)} {mv nc u c : Nat} {val : BitVec 32}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv) (hb : 4224 + 47 * mv ≤ scr0.length)
    (hik : FidCoreInv scr0 mv nc scr) (hu : u < mv) :
    dk6IsCore (scr.set (4224 + 6 * mv + u) val) c ↔ dk6IsCore scr c := by
  have hmv := hik_mv hmv_n hb hik
  have hmv' : ((scr.set (4224 + 6 * mv + u) val)[fkhMaxV]?.getD 0#32).toNat = mv := by
    rw [List.getElem?_set_ne (k_hdr_ne rfl), hmv]
  dsimp only [dk6IsCore, dk6Meta]
  rw [hmv', hmv, List.getElem?_set_ne (k_rne 6 1 33 (k_mul1 hu) rfl)]

/-! ## 1. `FidCoreInv` Store-Step & Semantic Soundness Helpers -/

private theorem core_inv_meta_clear {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv) (hnc_le : nc ≤ 4 * mv)
    (hik : FidCoreInv scr0 mv nc scr) (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid)
    (hlt : idx < scr.length) (hpk : pk = scr.set idx (scr[idx]'hlt &&& ~~~2147483648#32)) :
    FidCoreInv scr0 mv nc pk := by
  subst hidx; rw [hpk]; have hp' := fa2_km_core_clear_pres (scr[4224 + 33 * mv + cid]'hlt)
  have hg := fa2_list_getElem?_getD_eq hlt
  exact fidCoreInv_set_meta hmv_eq hnc_le hik hcid (hg ▸ hp'.1) (hg ▸ hp'.2)

private theorem core_inv_meta_or {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv) (hnc_le : nc ≤ 4 * mv)
    (hik : FidCoreInv scr0 mv nc scr) (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid)
    (hlt : idx < scr.length) (hpk : pk = scr.set idx (scr[idx]'hlt ||| 2147483648#32)) :
    FidCoreInv scr0 mv nc pk := by
  subst hidx; rw [hpk]; have hp' := fa2_km_core_or_pres (scr[4224 + 33 * mv + cid]'hlt)
  have hg := fa2_list_getElem?_getD_eq hlt
  exact fidCoreInv_set_meta hmv_eq hnc_le hik hcid (hg ▸ hp'.1) (hg ▸ hp'.2)

private theorem core_inv_flags {scr0 scr pk : List (BitVec 32)} {mv nc v idx : Nat}
    {val : BitVec 32} (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hik : FidCoreInv scr0 mv nc scr) (hv : v < mv) (hidx : idx = 4224 + 6 * mv + v)
    (hpk : pk = scr.set idx val) : FidCoreInv scr0 mv nc pk := by
  subst hidx; rw [hpk]; exact fidCoreInv_set_flags hmv_eq hik hv val

public theorem core_step_meta_clear {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat} {m : Mem 64}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt &&& ~~~2147483648#32))
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ R)) m) :
    FidCoreInv scr0 mv nc pk ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ R) m :=
  ⟨core_inv_meta_clear hmv_eq hnc_le hik hcid hidx hlt hpk, by simpa only [sep_assoc] using hm⟩

public theorem core_step_meta_or {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat} {m : Mem 64}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt ||| 2147483648#32))
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ R)) m) :
    FidCoreInv scr0 mv nc pk ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ R) m :=
  ⟨core_inv_meta_or hmv_eq hnc_le hik hcid hidx hlt hpk, by simpa only [sep_assoc] using hm⟩

public theorem core_step_flags {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc v idx : Nat} {val : BitVec 32} {m : Mem 64}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hik : FidCoreInv scr0 mv nc scr) (hv : v < mv) (hidx : idx = 4224 + 6 * mv + v)
    (hpk : pk = scr.set idx val)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ R)) m) :
    FidCoreInv scr0 mv nc pk ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ R) m :=
  ⟨core_inv_flags hmv_eq hik hv hidx hpk, by simpa only [sep_assoc] using hm⟩

public theorem bv32_off_toNat (k : Nat) {mv x : BitVec 32}
    (hfit : 4224 + k * mv.toNat + x.toNat < 2 ^ 32) (hk : k < 2 ^ 32 := by decide) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat :=
  scr_off_k_add k hfit hk

/-- Phase-2 trail traceback invariant: any model of core-marked clauses falsifies some marked
level-0 trail entry strictly below `ti`. -/
@[expose] public def CoreTraceSem (scr0 scrt : List (BitVec 32)) (ti : Nat) : Prop :=
  let mv := (scr0[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr0[fkhNc]?.getD 0#32).toNat
  ∀ β : Nat → Bool,
    (∀ c < nc, dk6IsCore scrt c → dk6Sat β scr0 c) →
    ∃ j < ti,
      let tl := (scr0[4224 + 5 * mv + j]?.getD 0#32).toNat
      scr0[4224 + tl / 2]?.getD 0#32 = 0#32 ∧
      (scrt[4224 + 6 * mv + tl / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      evalLitVal β (tl ^^^ 1) = true

/-- Phase-3 active-clause closure invariant at backward cursor `cid`. -/
@[expose] public def CorePhase3Sem (scr0 scrc : List (BitVec 32)) (cid : Nat) : Prop :=
  let nc := (scr0[fkhNc]?.getD 0#32).toNat
  (∀ β : Nat → Bool, (∀ c < nc, dk6IsCore scrc c → dk6Sat β scr0 c) → False) ∧
  (∀ c, cid ≤ c → c < nc → dk6IsCore scrc c → dk6IsLrn scr0 c →
    ∀ j < dk6Aux scr0 c, dk6IsCore scrc (dk6Ant scr0 c j))

public theorem bv32_or_bit1_ne0 (x : BitVec 32) : ((x ||| 2#32) &&& 2#32) ≠ 0#32 := fun h0 => by
  have h1 := congrArg (fun v => v.getLsbD 1) h0; simp at h1

public theorem bv32_or_core_ne0 (x : BitVec 32) :
    ((x ||| 2147483648#32) &&& 0x80000000#32) ≠ 0#32 := fun h0 => by
  have h1 := congrArg (fun v => v.getLsbD 31) h0; simp at h1

private theorem bv32_clear_bit1_eq0 (x : BitVec 32) : ((x &&& ~~~2#32) &&& 2#32) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and]; cases x.getLsbD i <;> cases (2#32 : BitVec 32).getLsbD i <;> rfl

/-- `FidCoreInv` plus clean flags preserves the full `DefK6Inv` and `DefK6OrigPres`. -/
public theorem dk6_core_inv_of_fidCoreInv {scr0 scr : List (BitVec 32)} {mv nc : Nat}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc)
    (hik : FidCoreInv scr0 mv nc scr) (hinv0 : DefK6Inv scr0)
    (hclean : DefK6FlagsClean scr) :
    DefK6Inv scr ∧ DefK6OrigPres scr0 scr := by
  have hfit := fidK6BufOk_fit hinv0.1; rw [hmv_n] at hfit
  have hbge : 4224 + 47 * mv ≤ scr0.length := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hnc_le := fidK6BufOk_nc_le hinv0.1; rw [hmv_n, hnc_n] at hnc_le
  have hnv_le := hinv0.2.1.1; rw [hmv_n] at hnv_le
  have hte_le := Nat.le_trans hinv0.2.2.2.2.1.1 hnv_le
  have hnu_le := hinv0.2.2.1.1; rw [hmv_n] at hnu_le
  have hlo : ∀ i < 4224 + 6 * mv, scr[i]? = scr0[i]? := fun i hi =>
    hik.2.2.1 i (Nat.lt_of_lt_of_le hi (Nat.le_trans (k_ble 6 47 rfl) hbge)) (Or.inl hi)
  have hmid : ∀ i, 4224 + 7 * mv ≤ i → i < 4224 + 33 * mv → scr[i]? = scr0[i]? := fun i h1 h2 =>
    hik.2.2.1 i (Nat.lt_of_lt_of_le h2 (Nat.le_trans (k_ble 33 47 rfl) hbge))
      (Or.inr (Or.inl ⟨h1, h2⟩))
  have hhi : ∀ i < scr0.length, 4224 + 37 * mv ≤ i → scr[i]? = scr0[i]? :=
    fun i hlt h1 => hik.2.2.1 i hlt (Or.inr (Or.inr h1))
  have hmv := hik_hdr_eq hbge hik (i := fkhMaxV) rfl
  have hnv := hik_hdr_eq hbge hik (i := fkhNv) rfl
  have hnc := hik_hdr_eq hbge hik (i := fkhNc) rfl
  have hal := hik_hdr_eq hbge hik (i := fkhAlen) rfl
  have honc := hik_hdr_eq hbge hik (i := fkhOrigNc) rfl
  have hsz_eq : ∀ c < nc, dk6Sz scr c = dk6Sz scr0 c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv, hmv_n, (hik.2.2.2 c hc).1]
  have hlrn_eq : ∀ c < nc, dk6IsLrn scr c ↔ dk6IsLrn scr0 c := fun c hc => by
    dsimp only [dk6IsLrn, dk6Meta]; rw [hmv, hmv_n, (hik.2.2.2 c hc).2]
  have hoff_eq : ∀ c < nc, dk6Off scr c = dk6Off scr0 c := fun c hc => by
    dsimp only [dk6Off]
    rw [hmv, hmv_n, hmid _ (k_rge 7 29 rfl) (k_rlt 29 4 33 (Nat.lt_of_lt_of_le hc hnc_le) rfl)]
  have haux_eq : ∀ c < nc, dk6Aux scr c = dk6Aux scr0 c := fun c hc => by
    dsimp only [dk6Aux]
    rw [hmv, hmv_n, hhi _ (k_rlen 37 4 (Nat.lt_of_lt_of_le hc hnc_le) hbge rfl) (k_rge 37 37 rfl)]
  have hend_eq : ∀ c < nc, dk6End scr c = dk6End scr0 c := fun c hc => by
    dsimp only [dk6End]; rw [hoff_eq c hc, hsz_eq c hc, haux_eq c hc]
    have h1 : (dk6Meta scr c &&& 0x40000000#32) = (dk6Meta scr0 c &&& 0x40000000#32) := by
      dsimp only [dk6Meta]; rw [hmv, hmv_n]; exact (hik.2.2.2 c hc).2
    rw [h1]
  have hlit_eq : ∀ c < nc, ∀ k < dk6Sz scr0 c, dk6Lit scr c k = dk6Lit scr0 c k :=
    fun c hc k hk => by
    have hlt := Nat.lt_of_lt_of_le
      (dk6_off_add_lt (hinv0.2.1.2.2.1 c (hnc_n.symm ▸ hc)).1 hk) (fidK6BufOk_alen_le hinv0.1)
    dsimp only [dk6Lit]
    rw [hmv, hmv_n, hoff_eq c hc, hhi _ (k_ar2_lt hlt hfit)
      (Nat.le_trans (k_rge 37 47 rfl) (Nat.le_add_right _ _))]
  have hant_eq : ∀ c < nc, dk6IsLrn scr0 c → ∀ j < dk6Aux scr0 c,
      dk6Ant scr c j = dk6Ant scr0 c j := fun c hc hlrn j hj => by
    have hlt := Nat.lt_of_lt_of_le
      (dk6_off_sz_add_lt (hinv0.2.1.2.2.1 c (hnc_n.symm ▸ hc)).1 hlrn hj)
      (fidK6BufOk_alen_le hinv0.1)
    dsimp only [dk6Ant]
    rw [hmv, hmv_n, hoff_eq c hc, hsz_eq c hc, hhi _ (k_ar3_lt hlt hfit)
      (Nat.le_trans (Nat.le_trans (k_rge 37 47 rfl) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))]
  have hsat_eq : ∀ β c, c < nc → (dk6Sat β scr c ↔ dk6Sat β scr0 c) := fun β c hc => by
    dsimp only [dk6Sat]
    constructor <;> rintro ⟨k, hk, hev⟩
    · rw [hsz_eq c hc] at hk; exact ⟨k, hk, by rw [← hlit_eq c hc k hk]; exact hev⟩
    · exact ⟨k, by rw [hsz_eq c hc]; exact hk, by rw [hlit_eq c hc k hk]; exact hev⟩
  have hcl : DefK6ClausesOk scr :=
    ⟨by rw [hnv, hmv]; exact hinv0.2.1.1, by rw [honc, hnc]; exact hinv0.2.1.2.1,
      fun c hc => by
        rw [hnc, hnc_n] at hc; have h0 := hinv0.2.1.2.2.1 c (hnc_n.symm ▸ hc)
        refine ⟨by rw [hend_eq c hc, hal]; exact h0.1,
          fun k hk => by rw [hsz_eq c hc] at hk; rw [hlit_eq c hc k hk, hnv]; exact h0.2.1 k hk,
          by rw [honc, hlrn_eq c hc]; exact h0.2.2.1,
          fun hlrn => by
            rw [hlrn_eq c hc] at hlrn; have ha0 := h0.2.2.2 hlrn
            refine ⟨fun j hj => by
                rw [haux_eq c hc] at hj; rw [hant_eq c hc hlrn j hj]; exact ha0.1 j hj,
              fun β hβ => (hsat_eq β c hc).mpr (ha0.2 β fun j hj => by
                have h1 := hβ j (by rw [haux_eq c hc]; exact hj)
                rw [hant_eq c hc hlrn j hj] at h1
                exact (hsat_eq β _ (Nat.lt_trans (ha0.1 j hj) hc)).mp h1)⟩⟩,
      fun c1 c2 h12 h2 => by
        rw [hnc, hnc_n] at h2; rw [hend_eq c1 (Nat.lt_trans h12 h2), hoff_eq c2 h2]
        exact hinv0.2.1.2.2.2 c1 c2 h12 (hnc_n.symm ▸ h2)⟩
  have hu : DefK6UnitsOk scr :=
    ⟨by rw [hik_hdr_eq hbge hik (i := fkhNunits) rfl, hmv]; exact hinv0.2.2.1.1,
      fun ui hui => by
        rw [hik_hdr_eq hbge hik (i := fkhNunits) rfl] at hui
        have h0 := hinv0.2.2.1.2 ui hui
        rw [hmv, hmv_n, hnc,
          hhi _ (k_rlen 41 2 (Nat.lt_of_lt_of_le hui hnu_le) hbge rfl) (k_rge 37 41 rfl)]
        rw [hmv_n] at h0; exact ⟨h0.1, by rw [hsz_eq _ (hnc_n ▸ h0.1)]; exact h0.2⟩⟩
  rcases hinv0.2.2.2.1 with ⟨chs, hch⟩
  have hw : DefK6WatchesOk scr :=
    ⟨chs, dk6_watches_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
      (fun _ hl => by
        rw [hmv_n]; have hl2 := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv_le)
        exact ⟨hmid _ (k_rge 7 11 rfl) (k_rlt 11 2 33 hl2 rfl),
          hhi _ (k_rlen 45 2 hl2 hbge rfl) (k_rge 37 45 rfl)⟩)
      (fun _ hw' => by
        rw [hmv_n, hnc_n] at *; have hw8 := n_2lt8 hw' hnc_le
        exact ⟨hmid _ (k_rge 7 13 rfl) (k_rlt 13 8 33 hw8 rfl),
          hmid _ (k_rge 7 21 rfl) (k_rlt 21 8 33 hw8 rfl)⟩)
      (fun c hc => by
        rw [hnc_n] at hc
        exact ⟨hsz_eq c hc, fun hge =>
          ⟨hlit_eq c hc 0 (Nat.lt_of_lt_of_le (d_true rfl) hge),
           hlit_eq c hc 1 (Nat.lt_of_lt_of_le (d_true rfl) hge)⟩⟩) hch⟩
  have htr : DefK6TrailOk scr :=
    dk6_trail_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
      (hik_hdr_eq hbge hik (i := fkhLvl) rfl) (hik_hdr_eq hbge hik (i := fkhTrlEnd) rfl)
      (hik_hdr_eq hbge hik (i := fkhIncons) rfl)
      (fun _ hv => by
        rw [hmv_n]; have hv_m := Nat.lt_of_lt_of_le hv hnv_le
        exact ⟨hlo _ (k_r0_lt 6 hv_m rfl), hlo _ (k_r1_lt 6 hv_m rfl)⟩)
      (fun _ hi => by
        rw [hmv_n]; exact hlo _ (k_rlt 5 1 6 (k_mul1 (Nat.lt_of_lt_of_le hi hte_le)) rfl))
      (fun _ hl => by
        rw [hmv_n]; have hl2 := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv_le)
        exact hmid _ (k_rge 7 9 rfl) (k_rlt 9 2 33 hl2 rfl))
      (fun c hc => by
        rw [hnc_n] at hc
        exact ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
          fun l h => Exists.elim h fun m hm =>
            ⟨m, by rw [hsz_eq c hc]; exact hm.1, by rw [hlit_eq c hc m hm.1]; exact hm.2⟩⟩)
      hinv0.2.2.2.2.1
  refine ⟨⟨hik.1, hcl, hu, hw, htr, hclean⟩,
    ⟨honc, hmv, fun c hc => by
      have hc_nc : c < nc := hnc_n ▸ Nat.lt_of_lt_of_le hc hinv0.2.1.2.1
      exact ⟨haux_eq c hc_nc, hsz_eq c hc_nc, fun k hk => ⟨k, by rw [hsz_eq c hc_nc]; exact hk,
        hlit_eq c hc_nc k hk⟩⟩⟩⟩

/-- Strong-induction soundness of Phase 3: closed core clauses imply `DefK6CoreUnsat`. -/
public theorem dk6_core_unsat_of_phase3 {scr0 scrf : List (BitVec 32)} {mv nc : Nat}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc)
    (hik : FidCoreInv scr0 mv nc scrf) (hinv0 : DefK6Inv scr0)
    (hsem : CorePhase3Sem scr0 scrf 0) :
    DefK6CoreUnsat scrf := by
  intro β hβ_orig
  have hfit := fidK6BufOk_fit hinv0.1; rw [hmv_n] at hfit
  have hbge : 4224 + 47 * mv ≤ scr0.length := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hnc_le := fidK6BufOk_nc_le hinv0.1; rw [hmv_n, hnc_n] at hnc_le
  have hmid : ∀ i, 4224 + 7 * mv ≤ i → i < 4224 + 33 * mv → scrf[i]? = scr0[i]? := fun i h1 h2 =>
    hik.2.2.1 i (Nat.lt_of_lt_of_le h2 (Nat.le_trans (k_ble 33 47 rfl) hbge))
      (Or.inr (Or.inl ⟨h1, h2⟩))
  have hmv := hik_hdr_eq hbge hik (i := fkhMaxV) rfl
  have honc := hik_hdr_eq hbge hik (i := fkhOrigNc) rfl
  have hsat_orig :
      ∀ c < (scr0[fkhOrigNc]?.getD 0#32).toNat, dk6IsCore scrf c → dk6Sat β scr0 c := by
    intro c hc hcore; have hsat_f := hβ_orig c (by rw [honc]; exact hc) hcore
    have hc_nc : c < nc := hnc_n ▸ Nat.lt_of_lt_of_le hc hinv0.2.1.2.1
    have hsz : dk6Sz scrf c = dk6Sz scr0 c := by
      dsimp only [dk6Sz, dk6Meta]; rw [hmv, hmv_n, (hik.2.2.2 c hc_nc).1]
    have hoff : dk6Off scrf c = dk6Off scr0 c := by
      dsimp only [dk6Off]
      rw [hmv, hmv_n, hmid _ (k_rge 7 29 rfl) (k_rlt 29 4 33 (Nat.lt_of_lt_of_le hc_nc hnc_le) rfl)]
    obtain ⟨k, hk, hev⟩ := hsat_f; rw [hsz] at hk
    have hlt := Nat.lt_of_lt_of_le
      (dk6_off_add_lt (hinv0.2.1.2.2.1 c (hnc_n.symm ▸ hc_nc)).1 hk) (fidK6BufOk_alen_le hinv0.1)
    refine ⟨k, hk, ?_⟩; dsimp only [dk6Lit] at hev ⊢
    rw [hmv, hmv_n, hoff, hik.2.2.1 _ (k_ar2_lt hlt hfit)
      (Or.inr (Or.inr (Nat.le_trans (k_rge 37 47 rfl) (Nat.le_add_right _ _))))] at hev
    rwa [hmv_n]
  have hall : ∀ n, ∀ c < n, c < nc → dk6IsCore scrf c → dk6Sat β scr0 c := by
    intro n; induction n with
    | zero => intro c hc; exact absurd hc (Nat.not_lt_zero _)
    | succ n ih =>
      intro c hc_n hc_nc hcore
      by_cases hlt_o : c < (scr0[fkhOrigNc]?.getD 0#32).toNat
      · exact hsat_orig c hlt_o hcore
      · have hcl_c := hinv0.2.1.2.2.1 c (hnc_n.symm ▸ hc_nc)
        have hlrn : dk6IsLrn scr0 c := by
          by_cases hl : dk6IsLrn scr0 c
          · exact hl
          · exact absurd (hcl_c.2.2.1.mpr hl) hlt_o
        have ⟨hant_lt, hent⟩ := hcl_c.2.2.2 hlrn
        refine hent β (fun j hj => ?_); have ha_lt := hant_lt j hj
        exact ih _ (Nat.lt_of_lt_of_le ha_lt (Nat.le_of_lt_succ hc_n)) (Nat.lt_trans ha_lt hc_nc)
          (hsem.2 c (Nat.zero_le _) (hnc_n.symm ▸ hc_nc) hcore hlrn j hj)
  exact hsem.1 β (fun c hc hcore => hall nc c (hnc_n ▸ hc) (hnc_n ▸ hc) hcore)

/-! ## 2. Compact C0 Scratch-Array Sub-AST Combinators -/

@[reducible, expose] public noncomputable def fa2ScrPtr {ts : List Ty} (pScr : Val i64)
    (idx : Val i32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[reducible, expose] public noncomputable def fa2ScrOffPtr {ts : List Ty} (pScr : Val i64)
    (base idx : Val i32) (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var base, Arg.var idx, ()) } fun p =>
  fa2ScrPtr pScr p.fst k

/-! ## 3. Phase 2 Trail Traceback & Flag-Clear Sub-WP -/

/-- Extracted C0 `Expr` for `kissat_def_kitten_core` Phase 2 trail traceback + `flags & 2` clear. -/
@[expose] public noncomputable def corePhase2TraceExpr (pScr : BitVec 64)
    (mv nc nv acap ti0 : BitVec 32) (J2 : Cont [i32]) : Expr Val Cont [] :=
  let o_rsn : BitVec 32 := 4224 + mv
  let o_trl : BitVec 32 := 4224 + 5 * mv
  let o_flags : BitVec 32 := 4224 + 6 * mv
  let o_cl_off : BitVec 32 := 4224 + 29 * mv
  let o_cl_meta : BitVec 32 := 4224 + 33 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js_4 =>
    Blocks.cons (fun p_44 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                  args := (Arg.var p_44.fst, Arg.imm 0, ()) } fun p_45 =>
      Expr.jnz (Arg.var p_45.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.sub i32,
                     args := (Arg.var p_44.fst, Arg.imm 1, ()) } fun p_46 =>
         fa2ScrOffPtr pScr o_trl p_46.fst fun p_50 =>
         Expr.load i32 (Arg.var p_50) fun ld_10 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld_10, Arg.imm 1, ()) } fun p_51 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                     args := (Arg.var p_51.fst, Arg.var nv, ()) } fun p_52 =>
         Expr.jnz (Arg.var p_52.fst) (Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
           (fa2ScrOffPtr pScr o_flags p_51.fst fun p_56 =>
            Expr.load i32 (Arg.var p_56) fun ld_11 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld_11, Arg.imm 2, ()) } fun p_57 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                        args := (Arg.var p_57.fst, Arg.imm 0, ()) } fun p_58 =>
            Expr.jnz (Arg.var p_58.fst) (Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
              (fa2ScrOffPtr pScr o_flags p_51.fst fun p_62 =>
               fa2ScrOffPtr pScr o_flags p_51.fst fun p_66 =>
               Expr.load i32 (Arg.var p_66) fun ld_12 =>
               Expr.let_ { sig := [i32], code := OpCode.not i32,
                           args := (Arg.imm 2, ()) } fun p_67 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                           args := (Arg.var ld_12, Arg.var p_67.fst, ()) } fun p_68 =>
               Expr.store (Arg.var p_68.fst) (Arg.var p_62)
                 (fa2ScrOffPtr pScr o_rsn p_51.fst fun p_r =>
                  Expr.load i32 (Arg.var p_r) fun ld_13 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                                (by decide), args := (Arg.var ld_13, Arg.var nc, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
                    (fa2ScrOffPtr pScr o_cl_meta ld_13 fun p_m =>
                     fa2ScrOffPtr pScr o_cl_meta ld_13 fun p_m2 =>
                     Expr.load i32 (Arg.var p_m2) fun ld_14 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                 args := (Arg.var ld_14, Arg.imm 2147483648, ()) } fun p_73 =>
                     Expr.store (Arg.var p_73.fst) (Arg.var p_m)
                       (fa2ScrOffPtr pScr o_cl_off ld_13 fun p_o =>
                        Expr.load i32 (Arg.var p_o) fun ld_15 =>
                        fa2ScrOffPtr pScr o_cl_meta ld_13 fun p_m3 =>
                        Expr.load i32 (Arg.var p_m3) fun ld_16 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                    args := (Arg.var ld_16, Arg.imm 65535, ()) } fun p =>
                        Expr.group (sig := [[]]) (fun _ =>
                          Blocks.cons (fun _ => Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
                            Blocks.nil) fun Js =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                    args := (Arg.var ld_15, Arg.var p.fst, ()) } fun p_74 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool
                                      (by decide),
                                    args := (Arg.var p_74.fst, Arg.var acap, ()) } fun p_75 =>
                        Expr.jnz (Arg.var p_75.fst)
                          (Expr.group (sig := [[i32]]) (fun Js_5 =>
                             Blocks.cons (fun p_76 =>
                               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32
                                             Ty.bool (by decide),
                                           args := (Arg.var p_76.fst, Arg.var p.fst, ()) } fun p =>
                               Expr.jnz (Arg.var p.fst)
                                 (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                              args := (Arg.var o_arena, Arg.var ld_15, ()) }
                                    fun pa =>
                                  fa2ScrOffPtr pScr pa.fst p_76.fst fun pa2 =>
                                  Expr.load i32 (Arg.var pa2) fun ld_17 =>
                                  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                                              args := (Arg.var ld_17, Arg.imm 1, ()) } fun p =>
                                  Expr.group (sig := [[]]) (fun _ =>
                                    Blocks.cons (fun _ =>
                                      Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                                  args := (Arg.var p_76.fst, Arg.imm 1, ()) }
                                        fun p =>
                                      Expr.jump Js_5.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32
                                                Ty.bool (by decide),
                                              args := (Arg.var p.fst, Arg.var nv, ()) } fun p_77 =>
                                  Expr.jnz (Arg.var p_77.fst)
                                    (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32
                                                   Ty.bool (by decide),
                                                 args := (Arg.var p.fst, Arg.var p_51.fst, ()) }
                                       fun p_78 =>
                                     Expr.jnz (Arg.var p_78.fst)
                                       (fa2ScrOffPtr pScr o_flags p.fst fun p_82 =>
                                        fa2ScrOffPtr pScr o_flags p.fst fun p_83 =>
                                        Expr.load i32 (Arg.var p_83) fun ld =>
                                        Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                                    args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
                                        Expr.store (Arg.var p.fst) (Arg.var p_82)
                                          (Expr.jump Js.fst ()))
                                       (Expr.jump Js.fst ()))
                                    (Expr.jump Js.fst ()))
                                 (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                           Expr.jump Js.fst (Arg.imm 0, ()))
                          (Expr.jump Js.fst ())))))))
        (Expr.group (sig := [[i32]]) (fun Js_5 =>
           Blocks.cons (fun p =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                         args := (Arg.var p.fst, Arg.var nv, ()) } fun p_46 =>
             Expr.jnz (Arg.var p_46.fst)
               (fa2ScrOffPtr pScr o_flags p.fst fun p_50 =>
                fa2ScrOffPtr pScr o_flags p.fst fun p_54 =>
                Expr.load i32 (Arg.var p_54) fun ld =>
                Expr.let_ { sig := [i32], code := OpCode.not i32,
                            args := (Arg.imm 2, ()) } fun p_55 =>
                Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                            args := (Arg.var ld, Arg.var p_55.fst, ()) } fun p_56 =>
                Expr.store (Arg.var p_56.fst) (Arg.var p_50)
                  (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                               args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                   Expr.jump Js_5.fst (Arg.var p.fst, ())))
               (Expr.jump J2 (Arg.var p.fst, ()))) Blocks.nil) fun Js =>
         Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.var ti0, ())

/-- Inner literal-marking loop inside `corePhase2TraceExpr`. -/
private noncomputable def coreTraceMarkExpr (pScr : BitVec 64)
    (mv nv v roff rsz : BitVec 32) (Jc : Cont []) : Expr Val Cont [] :=
  let o_flags : BitVec 32 := 4224 + 6 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js_5 =>
    Blocks.cons (fun p_76 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_76.fst, Arg.var rsz, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var roff, ()) } fun pa =>
         fa2ScrOffPtr pScr pa.fst p_76.fst fun pa2 =>
         Expr.load i32 (Arg.var pa2) fun ld_17 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld_17, Arg.imm 1, ()) } fun p =>
         Expr.group (sig := [[]]) (fun _ =>
           Blocks.cons (fun _ =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p_76.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_5.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var p.fst, Arg.var nv, ()) } fun p_77 =>
         Expr.jnz (Arg.var p_77.fst)
           (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                        args := (Arg.var p.fst, Arg.var v, ()) } fun p_78 =>
            Expr.jnz (Arg.var p_78.fst)
              (fa2ScrOffPtr pScr o_flags p.fst fun p_82 =>
               fa2ScrOffPtr pScr o_flags p.fst fun p_83 =>
               Expr.load i32 (Arg.var p_83) fun ld =>
               Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                           args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
               Expr.store (Arg.var p.fst) (Arg.var p_82) (Expr.jump Js.fst ()))
              (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (Expr.jump Jc ())) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm 0, ())

private theorem core_trace_mark_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrb : List (BitVec 32)} {mv nc nv acap v roff rsz : BitVec 32}
    {Jc : Cont []} {mb : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hrsz_le : rsz.toNat ≤ 65535) (hbnd : roff.toNat + rsz.toNat ≤ acap.toNat)
    (hikb : FidCoreInv scr0 mv.toNat nc.toNat scrb)
    (hmb : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
    (hJc : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scr' →
      (∀ c < nc.toNat, dk6IsCore scr' c ↔ dk6IsCore scrb c) →
      (∀ u < mv.toNat, (scrb[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32 →
        (scr'[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      (∀ k < rsz.toNat,
        let lv := (scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32).toNat / 2
        lv < nv.toNat → lv ≠ v.toNat →
        (scr'[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Jc () m') :
    wp Γ Q X (coreTraceMarkExpr h.scratch_buf mv nv v roff rsz Jc) mb := by
  let MarkInv (k : BitVec 32) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧
    (∀ c < nc.toNat, dk6IsCore scr c ↔ dk6IsCore scrb c) ∧
    (∀ u < mv.toNat, (scrb[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scr[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
    (∀ j < k.toNat,
      let lv := (scr0[4224 + 47 * mv.toNat + roff.toNat + j]?.getD 0#32).toNat / 2
      lv < nv.toNat → lv ≠ v.toNat →
      (scr[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := Nat.le_trans (Nat.le_add_right _ _) hfit
  dsimp only [coreTraceMarkExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => rsz.toNat - st.1.toNat)
    (fun st mj => st.1.toNat ≤ rsz.toNat ∧ MarkInv st.1 st.2 mj)
    (fun _ hLj => head_wp_jump rfl rfl (hLj (0#32, scrb) mb ⟨Nat.zero_le _, hikb,
      fun _ _ => Iff.rfl, fun _ _ h => h, fun _ h => absurd h (Nat.not_lt_zero _), hmb⟩)) ?_
  rintro _ ⟨k, scrk⟩ mk ⟨hk_le, hikk, hcore_k, hmono_k, hmk_k, hmk⟩ hLj
  dsimp only at hk_le hikk hcore_k hmono_k hmk_k hmk hLj; rw [Blocks.get_here]; dsimp only
  have hlk := hikk.2.1
  refine scr_jnz_ult (fun hk_lt => ?_) (fun hk_ge => head_wp_jump rfl rfl (hJc scrk mk hikk hcore_k
    hmono_k (fun j hj => hmk_k j (Nat.lt_of_lt_of_le hj hk_ge)) hmk))
  have hk1 := scr_bv32_add1 (Nat.lt_of_le_of_lt
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hk_lt hrsz_le)) (d_true rfl))
  have hk_len0 := k_ar2_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hbnd) hfit
  have hk_len : 4224 + 47 * mv.toNat + roff.toNat + k.toNat < scrk.length := hlk.symm ▸ hk_len0
  refine scr_add2_load_wp (scr_off_k_add2 47 (n_lt_u32 hk_len0 hlt_cap) (d_true rfl)) hk_len hmk <|
    head_wp_lshr_imm (va := scrk[4224 + 47 * mv.toNat + roff.toNat + k.toNat]'hk_len) (c := 1)
      rfl rfl ?_; dsimp only
  generalize hlv_def : scrk[4224 + 47 * mv.toNat + roff.toNat + k.toNat]'hk_len >>> 1 = lv_bv
  have hlv_eq : lv_bv.toNat =
      (scr0[4224 + 47 * mv.toNat + roff.toNat + k.toNat]?.getD 0#32).toNat / 2 := by
    rw [← hlv_def, scr_bv32_lshr1_nat]
    have har := hikk.2.2.1 _ hk_len0
      (Or.inr (Or.inr (Nat.le_trans (k_rge 37 47 rfl) (Nat.le_add_right _ _))))
    rw [← har, List.getElem?_eq_getElem hk_len, Option.getD_some]
  refine wp_join0 (fun ms => ∃ scrs, MarkInv (k + 1#32) scrs ms)
    (fun _ ms hs => Exists.elim hs fun scrs hinv_s => by
      rw [Blocks.get_here]; exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (hLj (k + 1#32, scrs)
        ms (hk1 ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
        ⟨hk1 ▸ Nat.succ_le_of_lt hk_lt, hinv_s⟩)) (fun _ hJs => ?_)
  refine scr_jnz_ult (fun hlv_lt => ?_) (fun hlv_ge => head_wp_jump rfl rfl (hJs mk ⟨scrk,
    hikk, hcore_k, hmono_k, fun j hj h1 h2 => by
      rw [hk1] at hj; by_cases hjk : j < k.toNat
      · exact hmk_k j hjk h1 h2
      · rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjk), ← hlv_eq] at h1
        exact absurd h1 (Nat.not_lt_of_ge hlv_ge), hmk⟩))
  refine scr_jnz_ne (fun hlv_ne => ?_) (fun hlv_v => head_wp_jump rfl rfl (hJs mk ⟨scrk,
    hikk, hcore_k, hmono_k, fun j hj h1 h2 => by
      rw [hk1] at hj; by_cases hjk : j < k.toNat
      · exact hmk_k j hjk h1 h2
      · rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjk), ← hlv_eq] at h2
        exact absurd (congrArg BitVec.toNat hlv_v) h2, hmk⟩))
  have hlv_mv := Nat.lt_of_lt_of_le hlv_lt hnv_le
  have hlv_len0 := k_rlen 6 1 (k_mul1 hlv_mv) hbge rfl
  have hlv_len : 4224 + 6 * mv.toNat + lv_bv.toNat < scrk.length := hlk.symm ▸ hlv_len0
  refine scr_off_or_store_wp (scr_off_k_add 6 (n_lt_u32 hlv_len0 hlt_cap) (d_true rfl)) hlv_len hmk
    fun m' hm' => head_wp_jump rfl rfl (hJs m' ⟨_, fidCoreInv_set_flags hmv_n hikk hlv_mv _,
      fun c hc => (hik_core_set_flags hmv_n hbge hikk hlv_mv).trans (hcore_k c hc),
      fun u hu hnz => by
        by_cases huv : u = lv_bv.toNat
        · subst huv; rw [List.getElem?_set_self hlv_len, Option.getD_some]; exact bv32_or_bit1_ne0 _
        · rw [List.getElem?_set_ne (k_same_ne huv).symm]; exact hmono_k u hu hnz,
      fun j hj h1 h2 => by
        rw [hk1] at hj; by_cases hjk : j < k.toNat
        · by_cases hsame :
              (scr0[4224 + 47 * mv.toNat + roff.toNat + j]?.getD 0#32).toNat / 2 = lv_bv.toNat
          · rw [hsame, List.getElem?_set_self hlv_len, Option.getD_some]; exact bv32_or_bit1_ne0 _
          · rw [List.getElem?_set_ne (k_same_ne hsame).symm]; exact hmk_k j hjk h1 h2
        · rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjk), ← hlv_eq,
            List.getElem?_set_self hlv_len, Option.getD_some]; exact bv32_or_bit1_ne0 _, hm'⟩)

/-- FrameCalc WP proof for Phase 2 trail traceback + `flags & 2` clear. -/
public theorem core_phase2_trace_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrm : List (BitVec 32)} {mv nc nv acap ti0 : BitVec 32}
    {J2 : Cont [i32]} {mm : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat)
    (hnv_n : (scr0[fkhNv]?.getD 0#32).toNat = nv.toNat)
    (hac_n : (scr0[fkhAcap]?.getD 0#32).toNat = acap.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnc_le : nc.toNat ≤ 4 * mv.toNat) (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hti0 : ti0.toNat ≤ mv.toNat) (hikm : FidCoreInv scr0 mv.toNat nc.toNat scrm)
    (hsemm : DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      ti0.toNat = (scr0[fkhTrlEnd]?.getD 0#32).toNat ∧ CoreTraceSem scr0 scrm ti0.toNat)
    (hmm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrm ⋆ R) mm)
    (hJ2 : ∀ (x : BitVec 32) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scrf →
      DefK6FlagsClean scrf →
      (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        ∀ β : Nat → Bool, (∀ c < nc.toNat, dk6IsCore scrf c → dk6Sat β scr0 c) → False) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf → J2 (x, ()) mf) :
    wp Γ Q X (corePhase2TraceExpr h.scratch_buf mv nc nv acap ti0 J2) mm := by
  let TraceMem (ti : BitVec 32) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧
    (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      ti.toNat ≤ (scr0[fkhTrlEnd]?.getD 0#32).toNat ∧ CoreTraceSem scr0 scr ti.toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := Nat.le_trans (Nat.le_add_right _ _) hfit
  dsimp only [corePhase2TraceExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => st.1.toNat)
    (fun st mt => st.1.toNat ≤ mv.toNat ∧ TraceMem st.1 st.2 mt)
    (fun _ hLt => head_wp_jump rfl rfl (hLt (ti0, scrm) mm ⟨hti0, hikm,
      fun hi hinc => have hs := hsemm hi hinc; ⟨Nat.le_of_eq hs.1, hs.2⟩, hmm⟩)) ?_
  rintro Jt ⟨ti, scrt⟩ mt ⟨hti_le, hikt, hsemt, hmt⟩ hLt
  dsimp only at hti_le hikt hsemt hmt hLt; rw [Blocks.get_here]; dsimp only
  have hlt_t := hikt.2.1
  refine scr_jnz_ugt_imm (fun hti_pos => ?_) (fun hti_zero => ?_)
  · refine head_wp_sub (va := ti) (vb := 1#32) rfl rfl ?_; dsimp only
    have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := scr_bv32_sub1 hti_pos
    have hti_lt : (ti - 1#32).toNat < ti.toNat := hti1 ▸ Nat.sub_lt hti_pos (d_true rfl)
    have hti_step : ti.toNat = (ti - 1#32).toNat + 1 :=
      hti1.symm ▸ (Nat.sub_add_cancel hti_pos).symm
    have hti_mv := Nat.lt_of_lt_of_le hti_lt hti_le
    have hstep_t : ∀ scr' m', TraceMem (ti - 1#32) scr' m' →
        wp Γ Q X (.jump Jt (Arg.var (ti - 1#32), ())) m' := fun scr' m' hcm =>
      head_wp_jump rfl rfl (hLt (ti - 1#32, scr') m' hti_lt ⟨Nat.le_of_lt hti_mv, hcm⟩)
    have h5_len0 := k_rlen 5 1 (k_mul1 hti_mv) hbge rfl
    have h5_len : 4224 + 5 * mv.toNat + (ti - 1#32).toNat < scrt.length := hlt_t.symm ▸ h5_len0
    refine scr_off_load_wp (scr_off_k_add 5 (n_lt_u32 h5_len0 hlt_cap) (d_true rfl)) h5_len hmt <|
      head_wp_lshr_imm (va := scrt[4224 + 5 * mv.toNat + (ti - 1#32).toNat]'h5_len)
        (c := 1) rfl rfl ?_
    dsimp only
    have htl_eq : scrt[4224 + 5 * mv.toNat + (ti - 1#32).toNat]'h5_len =
        scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32 := by
      have h1 := hikt.2.2.1 _ h5_len0 (Or.inl (k_rlt 5 1 6 (k_mul1 hti_mv) rfl))
      rw [← h1, List.getElem?_eq_getElem h5_len, Option.getD_some]
    generalize hv_def : scrt[4224 + 5 * mv.toNat + (ti - 1#32).toNat]'h5_len >>> 1 = v
    have hv_n : v.toNat = (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat / 2 := by
      rw [← hv_def, scr_bv32_lshr1_nat, htl_eq]
    refine scr_jnz_uge (fun hv_ge => hstep_t scrt mt ⟨hikt, fun hinv0 hinc => ?_, hmt⟩)
      (fun hv_lt => ?_)
    · obtain ⟨hti_te, htr_s⟩ := hsemt hinv0 hinc
      refine ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hti_lt hti_te), fun β hβ => ?_⟩
      obtain ⟨j, hj, hlv0, hmk, hev⟩ := htr_s β hβ
      by_cases hjeq : j = (ti - 1#32).toNat
      · subst hjeq
        have htl_lt := (hinv0.2.2.2.2.1.2.2.2.2.2.1 _ (Nat.lt_of_lt_of_le hti_lt hti_te)).1
        rw [hmv_n, hnv_n] at htl_lt
        exact absurd (hv_n.symm ▸ n_div2_lt htl_lt) (Nat.not_lt_of_ge hv_ge)
      · exact ⟨j, n_lt_of_lt_eq_succ hj hti_step hjeq, hlv0, hmk, hev⟩
    have hv_mv := Nat.lt_of_lt_of_le hv_lt hnv_le
    have h6_len0 := k_rlen 6 1 (k_mul1 hv_mv) hbge rfl
    have h6_len : 4224 + 6 * mv.toNat + v.toNat < scrt.length := hlt_t.symm ▸ h6_len0
    have h6_off := scr_off_k_add 6 (mv := mv) (x := v) (n_lt_u32 h6_len0 hlt_cap) (d_true rfl)
    refine scr_off_load_wp h6_off h6_len hmt <|
      scr_jnz_and_eq0 (fun hfl0 => hstep_t scrt mt ⟨hikt, fun hinv0 hinc => ?_, hmt⟩)
        (fun hfl_nz => ?_)
    · obtain ⟨hti_te, htr_s⟩ := hsemt hinv0 hinc
      refine ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hti_lt hti_te), fun β hβ => ?_⟩
      obtain ⟨j, hj, hlv0, hmk, hev⟩ := htr_s β hβ
      by_cases hjeq : j = (ti - 1#32).toNat
      · subst hjeq; rw [hmv_n, ← hv_n, List.getElem?_eq_getElem h6_len, Option.getD_some] at hmk
        exact absurd hfl0 hmk
      · exact ⟨j, n_lt_of_lt_eq_succ hj hti_step hjeq, hlv0, hmk, hev⟩
    refine scr_off_andnot_store_wp h6_off h6_len hmt fun m1 hm1 => ?_
    generalize hscr1 : scrt.set (4224 + 6 * mv.toNat + v.toNat)
      (scrt[4224 + 6 * mv.toNat + v.toNat]'h6_len &&& ~~~2) = scr1 at hm1
    have hik1 := core_inv_flags hmv_n hikt hv_mv rfl hscr1.symm; have hl1 := hik1.2.1
    have h1_len0 := Nat.lt_of_lt_of_le (k_r1_lt 47 hv_mv rfl) hbge
    have h1_len : 4224 + mv.toNat + v.toNat < scr1.length := hl1.symm ▸ h1_len0
    refine scr_off_load_wp (scr_off1_add hmv_hi (Nat.lt_of_lt_of_le hv_mv
      (Nat.le_trans hmv_hi (d_true rfl)))) h1_len hm1 ?_
    have hrsn_eq : scr1[4224 + mv.toNat + v.toNat]'h1_len =
        scr0[4224 + mv.toNat + v.toNat]?.getD 0xFFFFFFFF#32 := by
      have h1 := hik1.2.2.1 _ h1_len0 (Or.inl (k_r1_lt 6 hv_mv rfl))
      rw [List.getElem?_eq_getElem h1_len0, Option.getD_some]
      exact Option.some.inj (by rw [← List.getElem?_eq_getElem h1_len, h1,
        List.getElem?_eq_getElem h1_len0])
    generalize hrsn_def : scr1[4224 + mv.toNat + v.toNat]'h1_len = rsn
    refine scr_jnz_uge (fun hrsn_ge => hstep_t scr1 m1 ⟨hik1, fun hinv0 hinc => ?_, hm1⟩)
      (fun hrsn_lt => ?_)
    · obtain ⟨hti_te, htr_s⟩ := hsemt hinv0 hinc; have hti_lt_te := Nat.lt_of_lt_of_le hti_lt hti_te
      refine ⟨Nat.le_of_lt hti_lt_te, fun β hβ => ?_⟩
      obtain ⟨j, hj, hlv0, hmk, hev⟩ := htr_s β (fun c hc hcr => hβ c hc
        ((hscr1 ▸ hik_core_set_flags hmv_n hbge hikt hv_mv).mpr hcr))
      by_cases hjeq : j = (ti - 1#32).toNat
      · subst hjeq; have hrsn_p := hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 _ hti_lt_te
        dsimp only at hrsn_p; rw [hmv_n, ← hv_n, ← hrsn_eq, hrsn_def, hnc_n] at hrsn_p
        rcases hrsn_p with ⟨_, hpos⟩ | ⟨hlt_r, _⟩
        · rw [hmv_n, ← hv_n] at hlv0; rw [hlv0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
        · exact absurd hlt_r (Nat.not_lt_of_ge hrsn_ge)
      · have hj_lt := n_lt_of_lt_eq_succ hj hti_step hjeq
        have hnd := (hinv0.2.2.2.2.1.2.2.2.2.2.2.1 j _ hj_lt hti_lt_te).1
        rw [hmv_n] at hnd hmk hlv0 hev ⊢
        exact ⟨j, hj_lt, hlv0, by
          rw [← hscr1, List.getElem?_set_ne (k_same_ne (hv_n.symm ▸ hnd)).symm]; exact hmk, hev⟩
    have hrsn_4m := Nat.lt_of_lt_of_le hrsn_lt hnc_le
    have h33_len0 := k_rlen 33 4 hrsn_4m hbge rfl
    have h33_len1 : 4224 + 33 * mv.toNat + rsn.toNat < scr1.length := hl1.symm ▸ h33_len0
    have h33_off := scr_off_k_add 33 (mv := mv) (x := rsn) (n_lt_u32 h33_len0 hlt_cap) (d_true rfl)
    refine scr_off_or_store_wp h33_off h33_len1 hm1 fun m2 hm2 => ?_
    generalize hscr2 : scr1.set (4224 + 33 * mv.toNat + rsn.toNat)
      (scr1[4224 + 33 * mv.toNat + rsn.toNat]'h33_len1 ||| 2147483648) = scr2 at hm2
    have hik2 := core_inv_meta_or hmv_n hnc_le hik1 hrsn_lt rfl h33_len1 hscr2.symm
    have hl2 := hik2.2.1; have h29_len0 := k_rlen 29 4 hrsn_4m hbge rfl
    have h29_len2 : 4224 + 29 * mv.toNat + rsn.toNat < scr2.length := hl2.symm ▸ h29_len0
    have h33_len2 : 4224 + 33 * mv.toNat + rsn.toNat < scr2.length := hl2.symm ▸ h33_len0
    refine scr_off_load_wp (scr_off_k_add 29 (n_lt_u32 h29_len0 hlt_cap) (d_true rfl)) h29_len2 hm2
      <| scr_off_load_wp h33_off h33_len2 hm2 <| head_wp_and rfl rfl ?_
    refine wp_join0 (fun mj => ∃ scrj, TraceMem (ti - 1#32) scrj mj)
      (fun _ mj h => Exists.elim h fun scrj hs => by rw [Blocks.get_here]; exact hstep_t scrj mj hs)
      (fun _ hJc => head_wp_add rfl rfl ?_)
    have hcl := fidCoreInv_clause_ok hmv_n hnc_n hik2 hrsn_lt
    rw [hac_n, ← scr_getElem_getD h29_len2, ← scr_getElem_getD h33_len2] at hcl
    refine scr_jnz_ule (fun _ => ?_) (fun hgt => head_wp_jump rfl rfl (hJc m2 ⟨scr2, hik2,
      fun _ _ => by
        have hadd := scr_bv32_add (n_le_u32
          (Nat.le_trans (Nat.le_trans hcl.1 (Nat.le_add_left _ _)) hfit) hlt_cap)
        exact absurd (hadd ▸ hgt) (Nat.not_lt_of_ge hcl.1), hm2⟩))
    refine core_trace_mark_wp hmv_n hmv_lo hmv_hi hnv_le hfit hlt_cap (scr_bv32_and_ffff_le _)
      hcl.1 hik2 hm2 (fun scr' m' hik' hcore' hmono' hmk' hm' =>
        hJc m' ⟨scr', hik', fun hinv0 hinc => ?_, hm'⟩)
    obtain ⟨hti_te, htr_s⟩ := hsemt hinv0 hinc
    have hti_lt_te := Nat.lt_of_lt_of_le hti_lt hti_te
    refine ⟨Nat.le_of_lt hti_lt_te, fun β hβ => ?_⟩
    have hmvt := hik_mv hmv_n hbge hikt; have hmv2 := hik_mv hmv_n hbge hik2
    have hcore_t2 : ∀ c < nc.toNat, dk6IsCore scrt c → dk6IsCore scr2 c := fun c _ hcr => by
      dsimp only [dk6IsCore, dk6Meta] at hcr ⊢; rw [hmv2]
      by_cases hcr_eq : c = rsn.toNat
      · subst hcr_eq; rw [← hscr2, List.getElem?_set_self h33_len1, Option.getD_some]
        exact bv32_or_core_ne0 _
      · rw [← hscr2, List.getElem?_set_ne (k_same_ne hcr_eq).symm, ← hscr1,
          List.getElem?_set_ne (k_rne 6 1 33 (k_mul1 hv_mv) rfl), ← hmvt]; exact hcr
    have hrsn_core : dk6IsCore scr' rsn.toNat := (hcore' rsn.toNat hrsn_lt).mpr (by
      dsimp only [dk6IsCore, dk6Meta]
      rw [hmv2, ← hscr2, List.getElem?_set_self h33_len1, Option.getD_some]
      exact bv32_or_core_ne0 _)
    obtain ⟨j, hj, hlv0, hmk, hev⟩ := htr_s β (fun c hc hcr => hβ c hc
      ((hcore' c (hnc_n ▸ hc)).mpr (hcore_t2 c (hnc_n ▸ hc) hcr)))
    by_cases hjeq : j = (ti - 1#32).toNat
    · subst hjeq
      have hsat_r := hβ rsn.toNat (hnc_n.symm ▸ hrsn_lt) hrsn_core
      have hfp :
          evalLitVal β (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat =
          false := by
        rw [hmv_n] at hev; dsimp only [evalLitVal, litVar, litSign] at hev ⊢
        generalize (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat = x at hev ⊢
        rw [fa1_nat_xor1_div2, n_xor1_mod2] at hev
        rcases Nat.mod_two_eq_zero_or_one x with hpm | hpm <;>
          (rw [hpm] at hev ⊢; cases hβv : β (x / 2) <;> simp [hβv] at hev ⊢)
      have hrsn_p := hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 _ hti_lt_te
      dsimp only at hrsn_p; rw [hmv_n, ← hv_n, ← hrsn_eq, hrsn_def, hnc_n] at hrsn_p
      have hrsn_ok : ∀ k < dk6Sz scr0 rsn.toNat,
          dk6Lit scr0 rsn.toNat k ≠
            (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat →
          ∃ j' < (ti - 1#32).toNat,
            (scr0[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat = dk6Lit scr0 rsn.toNat k ^^^ 1 := by
        rcases hrsn_p with ⟨_, hpos⟩ | ⟨_, _, hall⟩
        · rw [hmv_n, ← hv_n] at hlv0; rw [hlv0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
        · exact hall
      obtain ⟨k, hk, hev_k⟩ := hsat_r
      have hne_tl :
          dk6Lit scr0 rsn.toNat k ≠
            (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat :=
        fun heq => by rw [heq, hfp] at hev_k; exact Bool.false_ne_true hev_k
      obtain ⟨j', hj'_lt, htj'⟩ := hrsn_ok k hk hne_tl
      have hnd := hinv0.2.2.2.2.1.2.2.2.2.2.2.1 j' _ hj'_lt hti_lt_te; rw [hmv_n] at hnd
      have hlv_j0 :
          scr0[4224 + (scr0[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat / 2]?.getD 0#32 =
          0#32 := by
        have hle := hnd.2; rw [hmv_n] at hlv0; rw [hlv0] at hle
        exact BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hle)
      have hsz_eq2 : (scr2[4224 + 33 * mv.toNat + rsn.toNat]'h33_len2 &&& 65535#32).toNat =
          dk6Sz scr0 rsn.toNat := by
        dsimp only [dk6Sz, dk6Meta]; rw [hmv_n, ← (hik2.2.2.2 rsn.toNat hrsn_lt).1,
          List.getElem?_eq_getElem h33_len2, Option.getD_some]
      have hoff_eq2 :
          (scr2[4224 + 29 * mv.toNat + rsn.toNat]'h29_len2).toNat = dk6Off scr0 rsn.toNat := by
        dsimp only [dk6Off]
        have h29 := hik2.2.2.1 _ h29_len0
          (Or.inr (Or.inl ⟨k_rge 7 29 rfl, k_rlt 29 4 33 hrsn_4m rfl⟩))
        rw [hmv_n, ← h29, List.getElem?_eq_getElem h29_len2, Option.getD_some]
      have hlit_lt := (hinv0.2.1.2.2.1 rsn.toNat (hnc_n.symm ▸ hrsn_lt)).2.1 k hk
      rw [hnv_n] at hlit_lt
      have hmk_k := hmk' k (by
        change k < (scr2[4224 + 33 * mv.toNat + rsn.toNat]'h33_len2 &&& 65535#32).toNat
        rw [hsz_eq2]; exact hk)
      dsimp only at hmk_k
      have hlk_eq :
          (scr0[4224 + 47 * mv.toNat +
            (scr2[4224 + 29 * mv.toNat + rsn.toNat]'h29_len2).toNat + k]?.getD 0#32).toNat =
          dk6Lit scr0 rsn.toNat k := by dsimp only [dk6Lit]; rw [hmv_n, hoff_eq2]
      rw [hlk_eq] at hmk_k
      exact ⟨j', hj'_lt, by rw [hmv_n]; exact hlv_j0,
        by rw [hmv_n, htj', fa1_nat_xor1_div2]
           exact hmk_k (n_div2_lt hlit_lt) (by rw [hv_n, ← fa1_nat_xor1_div2, ← htj']; exact hnd.1),
        by rw [hmv_n, htj', fa1_nat_xor1_inv]; exact hev_k⟩
    · have hj_lt := n_lt_of_lt_eq_succ hj hti_step hjeq
      have hnd := (hinv0.2.2.2.2.1.2.2.2.2.2.2.1 j _ hj_lt hti_lt_te).1
      have htl_lt := (hinv0.2.2.2.2.1.2.2.2.2.2.1 j (Nat.lt_trans hj_lt hti_lt_te)).1
      rw [hmv_n] at hnd htl_lt hlv0 hmk hev ⊢
      refine ⟨j, hj_lt, hlv0, hmono' _
        (Nat.lt_of_lt_of_le (n_div2_lt (hnv_n ▸ htl_lt)) hnv_le) ?_, hev⟩
      rw [← hscr2, List.getElem?_set_ne (k_rne 6 1 33 (k_mul1 (Nat.lt_of_lt_of_le
          (n_div2_lt (hnv_n ▸ htl_lt)) hnv_le)) rfl).symm,
        ← hscr1, List.getElem?_set_ne (k_same_ne (hv_n.symm ▸ hnd)).symm]
      exact hmk
  · have hti0' : ti.toNat = 0 := Nat.eq_zero_of_le_zero hti_zero
    refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
      (fun st => st.1) (fun st => nv.toNat - st.1.toNat)
      (fun st mf => st.1.toNat ≤ nv.toNat ∧ FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧
        (∀ c < nc.toNat, dk6IsCore st.2 c ↔ dk6IsCore scrt c) ∧
        (∀ u < st.1.toNat, (st.2[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) = 0#32) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mf)
      (fun _ hLf => head_wp_jump rfl rfl (hLf (0#32, scrt) mt ⟨Nat.zero_le _, hikt,
        fun _ _ => Iff.rfl, fun _ h => absurd h (Nat.not_lt_zero _), hmt⟩)) ?_
    rintro _ ⟨f, scrf⟩ mf ⟨hf_le, hikf, hcore_f, hcl_f, hmf⟩ hLf
    dsimp only at hf_le hikf hcore_f hcl_f hmf hLf; rw [Blocks.get_here]; dsimp only
    have hlf := hikf.2.1
    refine scr_jnz_ult (fun hf_lt => ?_) (fun hf_ge => head_wp_jump rfl rfl
      (hJ2 f scrf mf hikf (fun u hu => by
        have hnv_f : (scrf[fkhNv]?.getD 0#32).toNat = nv.toNat := by
          rw [hik_hdr_eq hbge hikf rfl, hnv_n]
        rw [hik_mv hmv_n hbge hikf]; rw [hnv_f] at hu; exact hcl_f u (Nat.lt_of_lt_of_le hu hf_ge))
        (fun hinv0 hinc β hβ => by
          obtain ⟨_, htr0⟩ := hsemt hinv0 hinc; rw [hti0'] at htr0
          obtain ⟨j, hj, _⟩ := htr0 β
            (fun c hc hcr => hβ c (hnc_n ▸ hc) ((hcore_f c (hnc_n ▸ hc)).mpr hcr))
          exact absurd hj (Nat.not_lt_zero _)) hmf))
    have hf_mv := Nat.lt_of_lt_of_le hf_lt hnv_le
    have hf1 : (f + 1#32).toNat = f.toNat + 1 := scr_bv32_add1
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hf_mv hmv_hi)) (d_true rfl))
    have hf_len0 := k_rlen 6 1 (k_mul1 hf_mv) hbge rfl
    have hf_len : 4224 + 6 * mv.toNat + f.toNat < scrf.length := hlf.symm ▸ hf_len0
    refine scr_off_andnot_store_wp (scr_off_k_add 6 (n_lt_u32 hf_len0 hlt_cap) (d_true rfl))
      hf_len hmf fun m' hm' => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hLf (f + 1#32, _) m'
        (hf1 ▸ Nat.sub_lt_sub_left hf_lt (Nat.lt_succ_self _))
        ⟨hf1 ▸ Nat.succ_le_of_lt hf_lt, fidCoreInv_set_flags hmv_n hikf hf_mv _,
          fun c hc => (hik_core_set_flags hmv_n hbge hikf hf_mv).trans (hcore_f c hc),
          fun u hu => by
            rw [hf1] at hu; by_cases huf : u < f.toNat
            · rw [List.getElem?_set_ne (k_same_ne (Nat.ne_of_lt huf)).symm]; exact hcl_f u huf
            · rw [Nat.le_antisymm (Nat.le_of_lt_succ hu) (Nat.le_of_not_lt huf),
                List.getElem?_set_self hf_len, Option.getD_some]; exact bv32_clear_bit1_eq0 _,
          hm'⟩)

/-! ## 4. Phase 3 Active-Clause Closure Sub-WP (`D7e` Simplified) -/

/-- Extracted C0 `Expr` for one active clause's learned-antecedent closure in Phase 3 (`D7e`). -/
@[expose] public noncomputable def corePhase3ClauseExpr (pScr : BitVec 64)
    (mv nc acap cid' cmeta off sz : BitVec 32) (chg_c : Bool)
    (Jc : Cont [.bool]) : Expr Val Cont [] :=
  let o_cl_meta : BitVec 32 := 4224 + 33 * mv
  let o_cl_aux : BitVec 32 := 4224 + 37 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[.bool]]) (fun _ =>
    Blocks.cons (fun p_36 => Expr.jump Jc (Arg.var p_36.fst, ())) Blocks.nil) fun Jm =>
  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
              args := (Arg.var cmeta, Arg.imm 1073741824, ()) } fun p =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
              args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (fa2ScrOffPtr pScr o_cl_aux cid' fun p_a =>
     Expr.load i32 (Arg.var p_a) fun ld_8 =>
     Expr.group (sig := [[.bool]]) (fun _ =>
       Blocks.cons (fun p => Expr.jump Jm.fst (Arg.var p.fst, ())) Blocks.nil) fun Jw =>
     Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var off, Arg.var sz, ()) } fun p =>
     Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var p.fst, Arg.var ld_8, ()) } fun p =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool (by decide),
                 args := (Arg.var p.fst, Arg.var acap, ()) } fun p =>
     Expr.jnz (Arg.var p.fst)
       (Expr.group (sig := [[.bool, i32]]) (fun Js_2 =>
          Blocks.cons (fun p_loop =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                        args := (Arg.var p_loop.snd.fst, Arg.var ld_8, ()) } fun p_36 =>
            Expr.jnz (Arg.var p_36.fst)
              (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                           args := (Arg.var o_arena, Arg.var off, ()) } fun p_37 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                           args := (Arg.var p_37.fst, Arg.var sz, ()) } fun p_38 =>
               fa2ScrOffPtr pScr p_38.fst p_loop.snd.fst fun p_42 =>
               Expr.load i32 (Arg.var p_42) fun ld_9 =>
               Expr.group (sig := [[.bool]]) (fun _ =>
                 Blocks.cons (fun p_43 =>
                   Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                               args := (Arg.var p_loop.snd.fst, Arg.imm 1, ()) } fun p =>
                   Expr.jump Js_2.fst (Arg.var p_43.fst, Arg.var p.fst, ())) Blocks.nil) fun Js_k =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                           args := (Arg.var ld_9, Arg.var nc, ()) } fun p_43 =>
               Expr.jnz (Arg.var p_43.fst)
                 (fa2ScrOffPtr pScr o_cl_meta ld_9 fun p_47 =>
                  Expr.load i32 (Arg.var p_47) fun ld_10 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                              args := (Arg.var ld_10, Arg.imm 2147483648, ()) } fun p_48 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                (by decide),
                              args := (Arg.var p_48.fst, Arg.imm 0, ()) } fun p_49 =>
                  Expr.jnz (Arg.var p_49.fst)
                    (fa2ScrOffPtr pScr o_cl_meta ld_9 fun pa3 =>
                     fa2ScrOffPtr pScr o_cl_meta ld_9 fun p_53 =>
                     Expr.load i32 (Arg.var p_53) fun ld =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                 args := (Arg.var ld, Arg.imm 2147483648, ()) } fun p_54 =>
                     Expr.store (Arg.var p_54.fst) (Arg.var pa3)
                       (Expr.jump Js_k.fst (Arg.imm true, ())))
                    (Expr.jump Js_k.fst (Arg.var p_loop.fst, ())))
                 (Expr.jump Js_k.fst (Arg.var p_loop.fst, ())))
              (Expr.jump Jw.fst (Arg.var p_loop.fst, ()))) Blocks.nil) fun Js =>
        Expr.jump Js.fst (Arg.var chg_c, Arg.imm 0, ()))
       (Expr.jump Jw.fst (Arg.var chg_c, ())))
    (Expr.jump Jm.fst (Arg.var chg_c, ()))

/-- FrameCalc WP proof for one active clause in Phase 3 (`corePhase3ClauseExpr`). -/
public theorem core_phase3_clause_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrc : List (BitVec 32)} {mv nc acap cid' cmeta off sz : BitVec 32}
    {chg_c : Bool} {Jc : Cont [.bool]} {mc : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnc_le : nc.toNat ≤ 4 * mv.toNat) (hnv_le : (scr0[fkhNv]?.getD 0#32).toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hcid'_lt : cid'.toNat < nc.toNat)
    (hsz_le : sz.toNat ≤ 65535)
    (_hos_le : off.toNat + sz.toNat ≤ acap.toNat)
    (hoff_eq : off.toNat = dk6Off scr0 cid'.toNat)
    (hsz_eq : sz.toNat = dk6Sz scr0 cid'.toNat)
    (hcmeta_lrn : (cmeta &&& 0x40000000#32) ≠ 0#32 ↔ dk6IsLrn scr0 cid'.toNat)
    (hlrn_le : (cmeta &&& 0x40000000#32) ≠ 0#32 →
      off.toNat + sz.toNat + (scrc[4224 + 37 * mv.toNat + cid'.toNat]?.getD 0#32).toNat ≤
        acap.toNat)
    (hikc : FidCoreInv scr0 mv.toNat nc.toNat scrc)
    (hclean_c : DefK6Inv scr0 → DefK6FlagsClean scrc)
    (hsemc : DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      CorePhase3Sem scr0 scrc (cid'.toNat + 1))
    (hmc : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mc)
    (hJc : ∀ (ch : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scr' →
      (DefK6Inv scr0 → DefK6FlagsClean scr') →
      (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        CorePhase3Sem scr0 scr' cid'.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Jc (ch, ()) m') :
    wp Γ Q X (corePhase3ClauseExpr h.scratch_buf mv nc acap cid' cmeta off sz chg_c Jc) mc := by
  let PostMem : Bool × List (BitVec 32) → Mem 64 → Prop := fun st m =>
    FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧ (DefK6Inv scr0 → DefK6FlagsClean st.2) ∧
    (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      CorePhase3Sem scr0 st.2 cid'.toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) m
  have _ := And.intro hmv_lo (And.intro hmv_hi hsz_le)
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hlc := hikc.2.1
  dsimp only [corePhase3ClauseExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1) PostMem
    (fun _ st m' hst => by
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl (hJc st.1 st.2 m' hst.1 hst.2.1 hst.2.2.1 hst.2.2.2))
    (fun _ hJm => ?_)
  refine scr_jnz_and_ne0 (fun hlrn => ?_) (fun hnot_lrn => head_wp_jump rfl rfl
    (hJm (chg_c, scrc) mc ⟨hikc, hclean_c, fun hinv0 hinc => by
      have ⟨hunsat, hcls⟩ := hsemc hinv0 hinc
      refine ⟨hunsat, fun c hc1 hc2 hcore hclrn => ?_⟩
      by_cases hceq : c = cid'.toNat
      · subst hceq; exact absurd hnot_lrn (hcmeta_lrn.mpr hclrn)
      · exact hcls c (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hc1 (Ne.symm hceq)))
          hc2 hcore hclrn, hmc⟩))
  have hi37_0 := k_rlen 37 4 (Nat.lt_of_lt_of_le hcid'_lt hnc_le) hbge rfl
  have hi37 : 4224 + 37 * mv.toNat + cid'.toNat < scrc.length := hlc.symm ▸ hi37_0
  refine scr_off_load_wp (scr_off_k_add 37 (n_lt_u32 hi37_0 hlt_cap) (d_true rfl)) hi37 hmc ?_
  have hosn_le : off.toNat + sz.toNat +
      (scrc[4224 + 37 * mv.toNat + cid'.toNat]'hi37).toNat ≤ acap.toNat := by
    have h1 := hlrn_le hlrn; rwa [← scr_getElem_getD hi37] at h1
  let n_ant := scrc[4224 + 37 * mv.toNat + cid'.toNat]'hi37
  have hnant_eq : n_ant.toNat = dk6Aux scr0 cid'.toNat := by
    dsimp only [n_ant, dk6Aux]
    have h1 := hikc.2.2.1 _ hi37_0 (Or.inr (Or.inr (k_rge 37 37 rfl)))
    rw [hmv_n, ← h1, List.getElem?_eq_getElem hi37, Option.getD_some]
  refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1) PostMem
    (fun _ st m' hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJm st m' hst))
    (fun _ hJw => ?_)
  refine head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
  refine scr_jnz_ule (fun _ => ?_) (fun hgt => head_wp_jump rfl rfl (hJw (chg_c, scrc) mc
    ⟨hikc, hclean_c, fun _ _ => by
      have hsum_u32 : off.toNat + sz.toNat + n_ant.toNat < 2 ^ 32 :=
        n_le_u32 (Nat.le_trans (Nat.le_trans hosn_le (Nat.le_add_left _ _)) hfit) hlt_cap
      have h1_u32 : off.toNat + sz.toNat < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum_u32
      have hadd : ((off + sz) + n_ant).toNat = off.toNat + sz.toNat + n_ant.toNat := by
        rw [scr_bv32_add (by rw [scr_bv32_add h1_u32]; exact hsum_u32), scr_bv32_add h1_u32]
      exact absurd (hadd ▸ hgt) (Nat.not_lt_of_ge hosn_le), hmc⟩))
  let AntInv (j : BitVec 32) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧ (DefK6Inv scr0 → DefK6FlagsClean scr) ∧
    (∀ c < nc.toNat, dk6IsCore scrc c → dk6IsCore scr c) ∧
    (DefK6Inv scr0 → ∀ c, cid'.toNat + 1 ≤ c → c < nc.toNat → dk6IsCore scr c → dk6IsCore scrc c) ∧
    (∀ k < j.toNat, dk6Ant scr0 cid'.toNat k < nc.toNat →
      dk6IsCore scr (dk6Ant scr0 cid'.toNat k)) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  refine wp_while_state (ts := [.bool, i32]) (α := Bool × BitVec 32 × List (BitVec 32))
    (fun st => (st.1, st.2.1, ())) (fun st => n_ant.toNat - st.2.1.toNat)
    (fun st mj => st.2.1.toNat ≤ n_ant.toNat ∧ AntInv st.2.1 st.2.2 mj)
    (fun _ hLj => head_wp_jump rfl rfl (hLj (chg_c, 0#32, scrc) mc ⟨Nat.zero_le _, hikc, hclean_c,
      fun _ _ h => h, fun _ _ _ _ h => h, fun _ h => absurd h (Nat.not_lt_zero _), hmc⟩)) ?_
  rintro _ ⟨chgj, j, scrj⟩ mj ⟨hj_le, hikj, hclj, hmono, hhi_eq, hant_j, hmj⟩ hLj
  dsimp only at hj_le hikj hclj hmono hhi_eq hant_j hmj hLj; rw [Blocks.get_here]; dsimp only
  have hlj := hikj.2.1
  refine scr_jnz_ult (fun hj_lt => ?_) (fun hj_ge => head_wp_jump rfl rfl (hJw (chgj, scrj) mj
    ⟨hikj, hclj, fun hinv0 hinc => by
      have ⟨hunsat, hcls⟩ := hsemc hinv0 hinc
      refine ⟨fun β hβ => hunsat β (fun c hc hcr => hβ c hc (hmono c (hnc_n ▸ hc) hcr)),
        fun c hc1 hc2 hcore hclrn k hk => ?_⟩
      by_cases hceq : c = cid'.toNat
      · subst hceq
        have ha_lt := ((hinv0.2.1.2.2.1 cid'.toNat (hnc_n.symm ▸ hcid'_lt)).2.2.2 hclrn).1 k hk
        exact hant_j k (Nat.lt_of_lt_of_le (hnant_eq ▸ hk) hj_ge) (Nat.lt_trans ha_lt hcid'_lt)
      · have hgt := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hc1 (Ne.symm hceq))
        have hka := hcls c hgt hc2 (hhi_eq hinv0 c hgt (hnc_n ▸ hc2) hcore) hclrn k hk
        exact hmono _
          (Nat.lt_trans (((hinv0.2.1.2.2.1 c hc2).2.2.2 hclrn).1 k hk) (hnc_n ▸ hc2)) hka, hmj⟩))
  have hj_len0 : 4224 + 47 * mv.toNat + off.toNat + sz.toNat + j.toNat < scr0.length :=
    k_ar3_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hosn_le) hfit
  have hj_len : 4224 + 47 * mv.toNat + off.toNat + sz.toNat + j.toNat < scrj.length :=
    hlj.symm ▸ hj_len0
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := scr_bv32_add1 (n_le_u32
    (Nat.le_trans (Nat.le_trans (Nat.succ_le_of_lt hj_lt) (Nat.le_trans (Nat.le_add_left _ _)
      hosn_le)) (Nat.le_trans (Nat.le_add_left _ _) hfit)) hlt_cap)
  refine scr_add3_load_wp (scr_off_k_add3 47 (n_lt_u32 hj_len0 hlt_cap) (d_true rfl)) hj_len hmj ?_
  let ant := scrj[4224 + 47 * mv.toNat + off.toNat + sz.toNat + j.toNat]'hj_len
  have hant_eq : ant.toNat = dk6Ant scr0 cid'.toNat j.toNat := by
    dsimp only [ant, dk6Ant]
    have h1 := hikj.2.2.1 _ hj_len0 (Or.inr (Or.inr (Nat.le_trans (k_rge 37 47 rfl)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    rw [hmv_n, ← hoff_eq, ← hsz_eq, ← h1, List.getElem?_eq_getElem hj_len, Option.getD_some]
  refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
    (fun st mk => AntInv (j + 1#32) st.2 mk)
    (fun _ st mk hinv_k => by
      rw [Blocks.get_here]; exact head_wp_add rfl rfl <| head_wp_jump rfl rfl
        (hLj (st.1, j + 1#32, st.2) mk (hj1 ▸ Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
          ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt, hinv_k⟩))
    (fun _ hJk => ?_)
  refine scr_jnz_ult (fun hant_lt => ?_) (fun hant_ge => head_wp_jump rfl rfl (hJk (chgj, scrj) mj
    ⟨hikj, hclj, hmono, hhi_eq, fun k hk hlt => by
      rw [hj1] at hk; by_cases hkj : k < j.toNat
      · exact hant_j k hkj hlt
      · rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hkj), ← hant_eq] at hlt
        exact absurd hlt (Nat.not_lt_of_ge hant_ge), hmj⟩))
  have hi33_0 := k_rlen 33 4 (Nat.lt_of_lt_of_le hant_lt hnc_le) hbge rfl
  have hi33 : 4224 + 33 * mv.toNat + ant.toNat < scrj.length := hlj.symm ▸ hi33_0
  have h33_off := scr_off_k_add 33 (mv := mv) (x := ant) (n_lt_u32 hi33_0 hlt_cap) (d_true rfl)
  have hmv_j := hik_mv hmv_n hbge hikj
  refine scr_off_load_wp h33_off hi33 hmj <|
    scr_jnz_and_eq0 (fun _ => ?_) (fun halready => head_wp_jump rfl rfl (hJk (chgj, scrj) mj
      ⟨hikj, hclj, hmono, hhi_eq, fun k hk hlt => by
        rw [hj1] at hk; by_cases hkj : k < j.toNat
        · exact hant_j k hkj hlt
        · rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hkj), ← hant_eq]
          dsimp only [dk6IsCore, dk6Meta]
          rw [hmv_j, List.getElem?_eq_getElem hi33, Option.getD_some]; exact halready, hmj⟩))
  have hmv_s : ((scrj.set (4224 + 33 * mv.toNat + ant.toNat)
      (scrj[4224 + 33 * mv.toNat + ant.toNat]'hi33 ||| 2147483648#32))[fkhMaxV]?.getD
      0#32).toNat = mv.toNat := by rw [List.getElem?_set_ne (k_hdr_ne rfl), hmv_j]
  refine scr_off_or_store_wp h33_off hi33 hmj fun m' hm' => head_wp_jump rfl rfl (hJk (true, _) m'
    ⟨core_inv_meta_or hmv_n hnc_le hikj hant_lt rfl hi33 rfl,
      fun hinv0 => dk6_flagsClean_congr (List.getElem?_set_ne (k_hdr_ne rfl))
        (List.getElem?_set_ne (k_hdr_ne rfl)) (fun v hv => by
          have hnv_j : (scrj[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := by
            rw [hik_hdr_eq hbge hikj rfl]; exact hnv_le
          rw [hmv_j, List.getElem?_set_ne
            (k_rne 6 1 33 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_j)) rfl).symm]) (hclj hinv0),
      fun c hc hcr => by
        dsimp only [dk6IsCore, dk6Meta]; rw [hmv_s]
        by_cases hca : c = ant.toNat
        · subst hca; rw [List.getElem?_set_self hi33, Option.getD_some]; exact bv32_or_core_ne0 _
        · rw [List.getElem?_set_ne (k_same_ne hca).symm]
          have h1 := hmono c hc hcr; dsimp only [dk6IsCore, dk6Meta] at h1; rwa [hmv_j] at h1,
      fun hinv0 c hc1 hc2 hcr => by
        dsimp only [dk6IsCore, dk6Meta] at hcr; rw [hmv_s] at hcr
        by_cases hca : c = ant.toNat
        · subst hca
          have ha_lt := ((hinv0.2.1.2.2.1 cid'.toNat (hnc_n.symm ▸ hcid'_lt)).2.2.2
            (hcmeta_lrn.mp hlrn)).1 j.toNat (hnant_eq ▸ hj_lt)
          exact absurd (hant_eq ▸ ha_lt) (Nat.not_lt_of_ge (Nat.le_of_succ_le hc1))
        · rw [List.getElem?_set_ne (k_same_ne hca).symm] at hcr
          exact hhi_eq hinv0 c hc1 hc2 (by dsimp only [dk6IsCore, dk6Meta]; rwa [hmv_j]),
      fun k hk hlt => by
        rw [hj1] at hk; dsimp only [dk6IsCore, dk6Meta]; rw [hmv_s]
        by_cases hkj : k < j.toNat
        · by_cases hca : dk6Ant scr0 cid'.toNat k = ant.toNat
          · rw [hca, List.getElem?_set_self hi33, Option.getD_some]; exact bv32_or_core_ne0 _
          · rw [List.getElem?_set_ne (k_same_ne hca).symm]
            have h1 := hant_j k hkj hlt; dsimp only [dk6IsCore, dk6Meta] at h1; rwa [hmv_j] at h1
        · rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hkj), ← hant_eq,
            List.getElem?_set_self hi33, Option.getD_some]; exact bv32_or_core_ne0 _, hm'⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
