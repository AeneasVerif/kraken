/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Helpers for `kissat_def_kitten_propagate` (`Proofs.Definition.Fa1PropHelpers`)

Provides:
1. Frame-parameterized specs `defKittenAddTicksSpecWith`, `fa1KittenAssignSpecWith`, and
   `fa1KittenPropagateSpecWith` over
   `Fa1Frame := BitVec 64 → FullHdr → Nat → (Mem 64 → Prop) → Prop`.
2. `FidPropKeep` footprint invariant, `pk_h`-friendly preservation lemmas, `FidK6BufOk`
   maintenance, and callee call wrappers `fidProp_call_add_ticks` / `fidProp_call_assign`.
3. Long-clause watch replacement helper `fidPropReplExpr` & `fidProp_repl_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Frame-Parameterized Specs -/

/-- Abstract heap-frame predicate for `DFa1` legacy shim adaptation. -/
public abbrev Fa1Frame := BitVec 64 → FullHdr → Nat → (Mem 64 → Prop) → Prop

/-- Frame-parameterized contract for `kissat_def_kitten_add_ticks`. -/
@[expose] public def defKittenAddTicksSpecWith (Fr : Fa1Frame) : Spec [i64, i64] [] :=
  fun (hp, _delta, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      fidK6MinLen ≤ scr.length ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (tk' : BitVec 32) (m' : Mem 64),
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.set fkhTicks tk') ⋆ R) m' →
        Q () m'

/-- Frame-parameterized contract for `kissat_def_kitten_assign`. -/
@[expose] public def fa1KittenAssignSpecWith (Fr : Fa1Frame) : Spec [i64, i32, i32] [] :=
  fun (hp, _lit, _rsn_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length, idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
          (idx < 4224 ∨ 4224 + 2 * mv ≤ idx) →
          (idx < 4224 + 5 * mv ∨ 4224 + 7 * mv ≤ idx) →
          (idx < 4224 + 9 * mv ∨ 4224 + 11 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

/-- Frame-parameterized contract for `kissat_def_kitten_propagate`. -/
@[expose] public def fa1KittenPropagateSpecWith (Fr : Fa1Frame) : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4195, scr'[i]? = scr[i]?) →
        (∀ i, 4199 ≤ i → i < 4204 → scr'[i]? = scr[i]?) →
        (∀ i, 4205 ≤ i → i < 4224 → scr'[i]? = scr[i]?) →
        (∀ i, 4224 + 2 * mv ≤ i → i < 4224 + 5 * mv → scr'[i]? = scr[i]?) →
        (∀ i, 4224 + 7 * mv ≤ i → i < 4224 + 9 * mv → scr'[i]? = scr[i]?) →
        (∀ i, 4224 + 29 * mv ≤ i → i < 4224 + 45 * mv → scr'[i]? = scr[i]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

public theorem defKittenPropagateSpec_le_with :
    defKittenPropagateSpec.Le (fa1KittenPropagateSpecWith (fun _ _ _ _ => True)) :=
  fun _ _ _ _ ⟨h, scr, R, hok, hm, hQ⟩ => ⟨h, scr, R, hok, trivial, hm, hQ⟩

/-! ## 2. `FidPropKeep` Preservation & Call Helpers -/

@[expose] public def FidPropKeep (scr0 : List (BitVec 32)) (mv : Nat)
    (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  (∀ i, i < 4195 → scr[i]? = scr0[i]?) ∧
  (∀ i, 4199 ≤ i → i < 4204 → scr[i]? = scr0[i]?) ∧
  (∀ i, 4205 ≤ i → i < 4224 → scr[i]? = scr0[i]?) ∧
  (∀ i, 4224 + 2 * mv ≤ i → i < 4224 + 5 * mv → scr[i]? = scr0[i]?) ∧
  (∀ i, 4224 + 7 * mv ≤ i → i < 4224 + 9 * mv → scr[i]? = scr0[i]?) ∧
  (∀ i, 4224 + 29 * mv ≤ i → i < 4224 + 45 * mv → scr[i]? = scr0[i]?)

public theorem fidPropKeep_refl (scr0 : List (BitVec 32)) (mv : Nat) :
    FidPropKeep scr0 mv scr0 :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

public theorem fidPropKeep_eq_set {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {v : BitVec 32} (heq : scr' = scra.set idx v)
    (hidx : (4195 ≤ idx ∧ idx < 4199) ∨ idx = 4204 ∨
      (4224 ≤ idx ∧ idx < 4224 + 2 * mv) ∨ (4224 + 5 * mv ≤ idx ∧ idx < 4224 + 7 * mv) ∨
      (4224 + 9 * mv ≤ idx ∧ idx < 4224 + 29 * mv) ∨ 4224 + 45 * mv ≤ idx)
    (hk : FidPropKeep scr0 mv scra) :
    FidPropKeep scr0 mv scr' := by
  refine heq ▸ ⟨by simp [hk.1], fun i hi => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_,
    fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.1 i hi
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.1 i h1 h2
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.2.1 i h1 h2
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.2.2.1 i h1 h2
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.2.2.2.1 i h1 h2
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.2.2.2.2 i h1 h2

public theorem fidPropKeep_eq_hdr {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {v : BitVec 32} (heq : scr' = scra.set idx v)
    (hidx : idx = 16784 / 4 ∨ idx = 16816 / 4 ∨ idx = fkhTicks)
    (hk : FidPropKeep scr0 mv scra) :
    FidPropKeep scr0 mv scr' :=
  fidPropKeep_eq_set heq (by
    rcases hidx with rfl | rfl | rfl
    · exact Or.inl ⟨by decide, by decide⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)) hk

public theorem fidPropKeep_eq_w {scr0 scra scr' : List (BitVec 32)} {mv : BitVec 32} (k : Nat)
    {x v : BitVec 32}
    (heq : scr' = scra.set (4224#32 + BitVec.ofNat 32 k * mv + x).toNat v)
    (hmv : mv.toNat ≤ 8192) (hk_bd : k = 11 ∨ k = 13 ∨ k = 21) (hx : x.toNat < 8 * mv.toNat)
    (hk : FidPropKeep scr0 mv.toNat scra) :
    FidPropKeep scr0 mv.toNat scr' := by
  refine fidPropKeep_eq_set heq ?_ hk
  rw [fa1_k6_off_add mv x (k := k) hmv (by rcases hk_bd with rfl | rfl | rfl <;> omega)
    (by omega)]
  rcases hk_bd with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))

public theorem fidPropKeep_eq_wtail {scr0 scra scr' : List (BitVec 32)} {mv x v : BitVec 32}
    (heq : scr' = scra.set (4224#32 + 45#32 * mv + x).toNat v)
    (hmv : mv.toNat ≤ 8192) (hx : x.toNat < 2 * mv.toNat)
    (hk : FidPropKeep scr0 mv.toNat scra) :
    FidPropKeep scr0 mv.toNat scr' := by
  refine fidPropKeep_eq_set heq ?_ hk
  rw [fa1_k6_off_add mv x (k := 45) hmv (by decide) (by omega)]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

public theorem fidPropKeep_eq_ar {scr0 scra scr' : List (BitVec 32)} {mv off idx v : BitVec 32}
    (heq : scr' = scra.set (4224#32 + 47#32 * mv + off + idx).toNat v)
    (hmv : mv.toNat ≤ 8192) (hfit : off.toNat + idx.toNat < 2 ^ 30)
    (hk : FidPropKeep scr0 mv.toNat scra) :
    FidPropKeep scr0 mv.toNat scr' := by
  refine fidPropKeep_eq_set heq ?_ hk
  rw [fa1_k6_off_add2 mv off idx (k := 47) hmv (by decide) hfit]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

public theorem fidPropKeep_of_assign {scr0 scra scrb : List (BitVec 32)}
    {mv : Nat} (hk : FidPropKeep scr0 mv scra) (h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv)
    (hmv_hi : mv ≤ 8192) (hbge : 4224 + 47 * mv ≤ scr0.length) (hlb : scrb.length = scra.length)
    (ha : ∀ idx < scra.length, idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
      (idx < 4224 ∨ 4224 + 2 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      (idx < 4224 + 5 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 7 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      (idx < 4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scrb[idx]? = scra[idx]?) :
    FidPropKeep scr0 mv scrb := by
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV; rw [hk.2.2.2.1 4214 (by omega) (by omega), hmv_eq]; grind
  rw [hmva] at ha
  have hlen_a : scra.length = scr0.length := hk.1
  unfold fkhTrlEnd fkhUnass at ha
  refine ⟨hlb.trans hlen_a, fun i hi => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_,
    fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · rw [ha i (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))]; exact hk.2.1 i hi
  · rw [ha i (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))]; exact hk.2.2.1 i h1 h2
  · rw [ha i (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))]; exact hk.2.2.2.1 i h1 h2
  · rw [ha i (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))]; exact hk.2.2.2.2.1 i h1 h2
  · rw [ha i (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inl (by omega))]; exact hk.2.2.2.2.2.1 i h1 h2
  · rw [ha i (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega))]; exact hk.2.2.2.2.2.2 i h1 h2

public theorem fidPropKeep_bufOk {scr0 scra : List (BitVec 32)} {mv : BitVec 32}
    (hok : FidK6BufOk scr0) (_h4214 : 4214 < scr0.length) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hk : FidPropKeep scr0 mv.toNat scra) :
    FidK6BufOk scra := by
  have hb := fidK6BufOk_fit hok; have hnc := fidK6BufOk_nc_le hok
  rw [hmv_eq] at hb hnc
  have hk_mv : scra[fkhMaxV]? = scr0[fkhMaxV]? := hk.2.2.2.1 4214 (by decide) (by decide)
  have hk_nc : scra[fkhNc]? = scr0[fkhNc]? := hk.2.1 4193 (by decide)
  have hk_al : scra[fkhAlen]? = scr0[fkhAlen]? := hk.2.2.2.1 4206 (by decide) (by decide)
  have hk_ac : scra[fkhAcap]? = scr0[fkhAcap]? := hk.2.2.2.1 4207 (by decide) (by decide)
  refine ⟨by rw [hk_mv]; exact hok.1, by rw [hk_mv]; exact hok.2.1,
    by rw [hk_mv, hk_ac, hk.1]; exact hok.2.2.1, by rw [hk.1]; exact hok.2.2.2.1,
    by rw [hk_nc, hk_mv]; exact hok.2.2.2.2.1, by rw [hk_al, hk_ac]; exact hok.2.2.2.2.2.1,
    fun cid hcid => ?_⟩
  rw [hk_nc] at hcid
  have hcl := hok.2.2.2.2.2.2 cid hcid
  rw [hmv_eq] at hcl
  have hcid_4 : cid < 4 * mv.toNat := Nat.lt_of_lt_of_le hcid hnc
  have hk_off : scra[4224 + 29 * mv.toNat + cid]? = scr0[4224 + 29 * mv.toNat + cid]? :=
    hk.2.2.2.2.2.2 _ (by omega) (by omega)
  have hk_meta : scra[4224 + 33 * mv.toNat + cid]? = scr0[4224 + 33 * mv.toNat + cid]? :=
    hk.2.2.2.2.2.2 _ (by omega) (by omega)
  have hk_aux : scra[4224 + 37 * mv.toNat + cid]? = scr0[4224 + 37 * mv.toNat + cid]? :=
    hk.2.2.2.2.2.2 _ (by omega) (by omega)
  dsimp only at hcl ⊢
  rw [hk_mv, hmv_eq, hk_ac, hk_off, hk_meta, hk_aux]
  exact hcl

public theorem fidProp_wtail_lt {x : Nat} {mv : BitVec 32} {len : Nat}
    (hx : x < 2 * mv.toNat) (_hmv : 256 ≤ mv.toNat)
    (hbge : 4224 + 47 * mv.toNat ≤ len) :
    4224 + 45 * mv.toNat + x < len := by
  omega

public theorem fidProp_k_lt (k : Nat) {x : Nat} {mv : BitVec 32} {len : Nat}
    (hx : x < 8 * mv.toNat) (_hmv : 256 ≤ mv.toNat)
    (hbge : 4224 + 47 * mv.toNat ≤ len) (hk : k ≤ 21 := by decide) :
    4224 + k * mv.toNat + x < len := by
  have hk_le : k * mv.toNat ≤ 21 * mv.toNat := Nat.mul_le_mul_right mv.toNat hk
  omega

public theorem fidProp_call_add_ticks {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {mv rv : BitVec 32} {delta : BitVec 64} {ma : Mem 64}
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hmin : fidK6MinLen ≤ scr0.length)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    (hk : FidPropKeep scr0 mv.toNat scra)
    (hcont : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb → scrb[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (rv, ()) mb) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
        (Arg.var hp, Arg.var delta, PUnit.unit) fun _ =>
        Expr.ret (Arg.var rv, ())) ma := by
  refine wp_call_of_spec _ _ (hTicks (hp, delta, ()) ma _ X
    ⟨h, scra, R, by rw [hk.1]; exact hmin, by rw [hk.1]; exact hFr, hma, fun tk' mb hmb => ?_⟩)
  sym =>
    fsteps
    ftactic =>
      have hkeep : FidPropKeep scr0 mv.toNat (scra.set fkhTicks tk') :=
        fidPropKeep_eq_hdr rfl (Or.inr (Or.inr rfl)) hk
      have h4196 : (scra.set fkhTicks tk')[4196]? = scra[4196]? :=
        List.getElem?_set_ne (by unfold fkhTicks; decide)
      exact hcont _ mb hkeep h4196 hmb

public theorem fidProp_call_assign {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {mv lit rsn_cid : BitVec 32} {ma : Mem 64} {J : Cont []}
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv)
    (hmv_hi : mv.toNat ≤ 8192) (hbge : 4224 + 47 * mv.toNat ≤ scr0.length)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    (hk : FidPropKeep scr0 mv.toNat scra)
    (hcont : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb → scrb[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J ()) mb) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
        (Arg.var hp, Arg.var lit, Arg.var rsn_cid, PUnit.unit) fun _ =>
        Expr.jump J ()) ma := by
  have hmva_b : scra[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [hk.2.2.2.1 4214 (by decide) (by decide), hmv_eq]
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := congrArg BitVec.toNat hmva_b
  refine wp_call_of_spec _ _ (hAssign (hp, lit, rsn_cid, ()) ma _ X
    ⟨h, scra, R, fidPropKeep_bufOk hok h4214 hmv_eq hk, by rw [hk.1]; exact hFr, hma,
      fun scr' mb hlen' hpres hmb => ?_⟩)
  have hkeep := fidPropKeep_of_assign hk h4214 (by grind) hmv_hi hbge hlen' hpres
  have h4196 : scr'[4196]? = scra[4196]? := by
    have h4196' := hpres 4196 (by rw [hk.1]; omega) (by unfold fkhTrlEnd; decide)
      (by unfold fkhUnass; decide) (Or.inl (by decide))
    rw [hmva] at h4196'
    exact h4196' (Or.inl (by omega)) (Or.inl (by omega))
  exact hcont scr' mb hkeep h4196 hmb

/-! ## 3. Long-Clause Replacement Block (`fidPropReplExpr` & `fidProp_repl_wp`) -/

@[expose] public def fidPropReplExpr (pScr hp : BitVec 64)
    (mv mv4 nv nc flit cid prev next wsteps' other slot off sz c_id : BitVec 32)
    (ticks1 props' : BitVec 64)
    (J_loop : Cont [i64, i64, i32, i32, i32]) : Expr Val Cont [i32] :=
  let o_vals : BitVec 32 := 4224 + 9 * mv
  let o_whead : BitVec 32 := 4224 + 11 * mv
  let o_wnext : BitVec 32 := 4224 + 13 * mv
  let o_wblk : BitVec 32 := 4224 + 21 * mv
  let o_wtail : BitVec 32 := 4224 + 45 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32, i32, i32]]) (fun _ =>
    Blocks.cons (fun p_122 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                  args := (Arg.var p_122.snd.fst, Arg.imm 4294967295, ()) } fun p_123 =>
      Expr.jnz (Arg.var p_123.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var off, ()) } fun p =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p.fst, Arg.var slot, ()) } fun p =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var p.fst, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
         Expr.store (Arg.var (t := i32) p_122.snd.snd.fst) (Arg.var p.fst)
           (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var o_arena, Arg.var off, ()) } fun p =>
            Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p.fst, Arg.var p_122.snd.fst, ()) } fun p =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p.fst, ()) } fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
            Expr.store (Arg.var (t := i32) flit) (Arg.var p.fst)
              (Expr.group (sig := [[]]) (fun _ =>
                 Blocks.cons (fun _ =>
                   Expr.group (sig := [[]]) (fun _ =>
                     Blocks.cons (fun _ =>
                       Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                   args := (Arg.var o_wblk, Arg.var cid, ()) } fun p =>
                       Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                   args := (Arg.var p.fst, ()) } fun p =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                       Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
                         (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var o_wnext, Arg.var cid, ()) } fun p =>
                          Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var p.fst, ()) } fun p =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                          Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
                            (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                         args := (Arg.var o_wtail, Arg.var p_122.snd.snd.fst, ()) }
                               fun p =>
                             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                         args := (Arg.var p.fst, ()) } fun p =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                             Expr.load i32 (Arg.var p.fst) fun ld_19 =>
                             Expr.group (sig := [[]]) (fun _ =>
                               Blocks.cons (fun _ =>
                                 Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                             args := (Arg.var o_wtail,
                                               Arg.var p_122.snd.snd.fst, ()) } fun p =>
                                 Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                             args := (Arg.var p.fst, ()) } fun p =>
                                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                             args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                                 Expr.store (Arg.var (t := i32) cid) (Arg.var p.fst)
                                   (Expr.jump J_loop (Arg.var ticks1, Arg.var props',
                                     Arg.var prev, Arg.var next, Arg.var wsteps', ())))
                                 Blocks.nil) fun Js =>
                             Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                                         args := (Arg.var mv4, Arg.imm 1, ()) } fun p =>
                             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32
                                           Ty.bool (by decide),
                                         args := (Arg.var ld_19, Arg.var p.fst, ()) } fun p =>
                             Expr.jnz (Arg.var p.fst)
                               (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                            args := (Arg.var o_whead,
                                              Arg.var p_122.snd.snd.fst, ()) } fun p =>
                                Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                            args := (Arg.var p.fst, ()) } fun p =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                                Expr.store (Arg.var (t := i32) cid) (Arg.var p.fst)
                                  (Expr.jump Js.fst ()))
                               (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                            args := (Arg.var o_wnext, Arg.var ld_19, ()) } fun p =>
                                Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                            args := (Arg.var p.fst, ()) } fun p =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                                Expr.store (Arg.var (t := i32) cid) (Arg.var p.fst)
                                  (Expr.jump Js.fst ()))))) Blocks.nil) fun Js =>
                   Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                               args := (Arg.var o_wtail, Arg.var flit, ()) } fun p =>
                   Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                               args := (Arg.var p.fst, ()) } fun p =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                   Expr.load i32 (Arg.var p.fst) fun ld_19 =>
                   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                 (by decide),
                               args := (Arg.var ld_19, Arg.var cid, ()) } fun p =>
                   Expr.jnz (Arg.var p.fst)
                     (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                  args := (Arg.var o_wtail, Arg.var flit, ()) } fun p =>
                      Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var p.fst, ()) } fun p =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                      Expr.group (sig := [[i32]]) (fun _ =>
                        Blocks.cons (fun p_124 =>
                          Expr.store (Arg.var (t := i32) p_124.fst) (Arg.var p.fst)
                            (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                      Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                                  args := (Arg.var nc, Arg.imm 1, ()) } fun p =>
                      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                                    (by decide),
                                  args := (Arg.var prev, Arg.var p.fst, ()) } fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.jump Js.fst (Arg.imm 4294967295, ()))
                        (Expr.jump Js.fst (Arg.var prev, ())))
                     (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                 Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                             args := (Arg.var nc, Arg.imm 1, ()) } fun p =>
                 Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                               (by decide),
                             args := (Arg.var prev, Arg.var p.fst, ()) } fun p =>
                 Expr.jnz (Arg.var p.fst)
                   (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                args := (Arg.var o_whead, Arg.var flit, ()) } fun p =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var p.fst, ()) } fun p =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                    Expr.store (Arg.var (t := i32) next) (Arg.var p.fst) (Expr.jump Js.fst ()))
                   (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                args := (Arg.var o_wnext, Arg.var prev, ()) } fun p =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var p.fst, ()) } fun p =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                    Expr.store (Arg.var (t := i32) next) (Arg.var p.fst) (Expr.jump Js.fst ())))))
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_wblk, Arg.var cid, ()) } fun p_124 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var p_124.fst, ()) } fun p_125 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p_125.fst, Arg.imm 4, ()) } fun p_126 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pScr, Arg.var p_126.fst, ()) } fun p_127 =>
         Expr.store (Arg.var (t := i32) other) (Arg.var p_127.fst)
           (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var o_vals, Arg.var other, ()) } fun p_128 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p_128.fst, ()) } fun p_129 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_129.fst, Arg.imm 4, ()) } fun p_130 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pScr, Arg.var p_130.fst, ()) } fun p_131 =>
            Expr.load i32 (Arg.var p_131.fst) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                        args := (Arg.var ld, Arg.imm 2, ()) } fun p_132 =>
            Expr.jnz (Arg.var p_132.fst)
              (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                           args := (Arg.imm 4, ()) } fun p_133 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                           args := (Arg.var props', Arg.var p_133.fst, ()) } fun p_134 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ticks1, Arg.var p_134.fst, ()) } fun p_135 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p_135.fst, Arg.imm 1, ()) } fun p_136 =>
               Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
                 (Arg.var hp, Arg.var p_136.fst, PUnit.unit) fun _ =>
                 Expr.ret (Arg.var c_id, ()))
              (Expr.group (sig := [[]]) (fun _ =>
                 Blocks.cons (fun _ =>
                   Expr.jump J_loop (Arg.var ticks1, Arg.var props',
                     Arg.var cid, Arg.var next, Arg.var wsteps', ())) Blocks.nil) fun Js =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                             (by decide),
                           args := (Arg.var ld, Arg.imm 0, ()) } fun p_133 =>
               Expr.jnz (Arg.var p_133.fst)
                 (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                    (Arg.var hp, Arg.var other, Arg.var c_id, PUnit.unit) fun _ =>
                    Expr.jump Js.fst ())
                 (Expr.jump Js.fst ()))))) Blocks.nil) fun Js =>
  Expr.group (sig := [[i32]]) (fun Js_3 =>
    Blocks.cons (fun p =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p.fst, Arg.var sz, ()) } fun p_122 =>
      Expr.jnz (Arg.var p_122.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var off, ()) } fun p_123 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p_123.fst, Arg.var p.fst, ()) } fun p_124 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var p_124.fst, ()) } fun p_125 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p_125.fst, Arg.imm 4, ()) } fun p_126 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pScr, Arg.var p_126.fst, ()) } fun p_127 =>
         Expr.load i32 (Arg.var p_127.fst) fun ld_19 =>
         Expr.group (sig := [[]]) (fun _ =>
           Blocks.cons (fun _ =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_3.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_4 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var nv, Arg.imm 1, ()) } fun p_128 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var ld_19, Arg.var p_128.fst, ()) } fun p_129 =>
         Expr.jnz (Arg.var p_129.fst)
           (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var o_vals, Arg.var ld_19, ()) } fun p_130 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p_130.fst, ()) } fun p_131 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_131.fst, Arg.imm 4, ()) } fun p_132 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pScr, Arg.var p_132.fst, ()) } fun p_133 =>
            Expr.load i32 (Arg.var p_133.fst) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                        args := (Arg.var ld, Arg.imm 2, ()) } fun p_134 =>
            Expr.jnz (Arg.var p_134.fst)
              (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.fst, Arg.var ld_19, ()))
              (Expr.jump Js_4.fst ()))
           (Expr.jump Js_4.fst ()))
        (Expr.jump Js.fst (Arg.var p.fst, Arg.imm 4294967295, Arg.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 2, ())

public theorem fidProp_repl_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i32]) (X : XPost) (scr0 scra : List (BitVec 32))
    (mv4 flit cid prev next wsteps' other slot off sz c_id : BitVec 32)
    (ticks1 props' : BitVec 64) (J_loop : Cont [i64, i64, i32, i32, i32]) (ma : Mem 64)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    let nv := scr0[4192]'(by have := fidK6BufOk_fit hok; omega)
    let nc := scr0[4193]'(by have := fidK6BufOk_fit hok; omega)
    let acap := scr0[4207]'(by have := fidK6BufOk_fit hok; omega)
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat → nc.toNat ≤ 4 * mv.toNat →
    4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length →
    4224 + 47 * mv.toNat ≤ scr0.length → scr0.length < 2 ^ 30 →
    mv4.toNat = 4 * mv.toNat →
    flit.toNat < 2 * nv.toNat → cid.toNat < 2 * nc.toNat →
    other.toNat < 2 * nv.toNat → slot.toNat < 2 →
    2 ≤ sz.toNat → sz.toNat ≤ 65535 → off.toNat + sz.toNat ≤ acap.toNat →
    FidPropKeep scr0 mv.toNat scra →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma →
    (∀ (scrb : List (BitVec 32)) (prev' : BitVec 32) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb → scrb[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J_loop (Arg.var ticks1, Arg.var props', Arg.var prev',
        Arg.var next, Arg.var wsteps', ())) mb) →
    (∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      Q (c_id, ()) mb) →
    wp Γ Q X (fidPropReplExpr h.scratch_buf hp mv mv4 nv nc flit cid prev next wsteps' other
      slot off sz c_id ticks1 props' J_loop) ma := by
  intro mv nv nc acap hmv_lo hmv_hi hnv_le hnc_le hlen_scr hbge hcap_lt hmv4
    hflit hcid hother hslot hsz_ge hsz_le hos_le hka hma hJloop hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hla : scra.length = scr0.length := hka.1
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  dsimp only [fidPropReplExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state_pure (ts := [i32, i32, i32])
        (α := BitVec 32 × BitVec 32 × BitVec 32) (fun x => (x.1, x.2.1, x.2.2, ()))
        (fun x => x.2.1 = 4294967295#32 ∨
          (x.2.1.toNat < sz.toNat ∧ x.2.2.toNat < 2 * nv.toNat)) ?_ ?_
      · rintro _ ⟨_, r_j, cand⟩ hcand
        rcases hcand with hrj_nil | ⟨hrj_lt, hcand_lt⟩
        · subst hrj_nil
          have hwb_n : (4224#32 + 21#32 * mv + cid).toNat = 4224 + 21 * mv.toNat + cid.toNat :=
            fa1_k6_off_add mv cid (k := 21) hmv_hi (by decide) (by omega)
          have hwb_lt : (4224#32 + 21#32 * mv + cid).toNat < scra.length := by
            rw [hla, hwb_n]; exact fidProp_k_lt 21 (by omega) hmv_lo hbge
          have hva_n : (4224#32 + 9#32 * mv + other).toNat = 4224 + 9 * mv.toNat + other.toNat :=
            fa1_k6_off_add mv other (k := 9) hmv_hi (by decide) (by omega)
          have hva_lt : (4224#32 + 9#32 * mv + other).toNat < scra.length := by
            rw [hla, hva_n]; exact fidProp_k_lt 9 (by omega) hmv_lo hbge
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact fidProp_call_add_ticks hTicks hFr hmin (by framecalc)
                  (fidPropKeep_eq_w 21 (by assumption) hmv_hi (Or.inr (Or.inr rfl))
                    (by omega) hka)
                  (fun scrb mb hkb _ hmb => hQret scrb mb hkb hmb)
            · ftactic =>
                let invJ : Mem 64 → Prop := fun m' => ∃ scrb : List (BitVec 32),
                  FidPropKeep scr0 mv.toNat scrb ∧ scrb[4196]? = scra[4196]? ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) m'
                refine wp_join0 invJ ?_ ?_
                · rintro _ mb ⟨scrb, hkb, h4196, hmb⟩
                  sym =>
                    fsteps
                    ftactic => exact hJloop scrb cid mb hkb h4196 hmb
                · intro Jc hJc
                  have h4196_1 : ∀ x : List (BitVec 32),
                      x = scra.set (4224#32 + 21#32 * mv + cid).toNat other →
                      x[4196]? = scra[4196]? := fun x hx => by
                    subst hx; exact List.getElem?_set_ne (by rw [hwb_n]; omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine fidProp_call_assign hAssign hFr hok h4214 hmv_eq hmv_hi hbge
                          (by framecalc)
                          (fidPropKeep_eq_w 21 (by assumption) hmv_hi (Or.inr (Or.inr rfl))
                            (by omega) hka)
                          (fun scrb mb hkb h4196_2 hmb => by
                            have heq_m := h4196_1 _ (by assumption)
                            sym =>
                              fsteps
                              ftactic =>
                                exact ⟨scrb, hkb, h4196_2.trans heq_m, hmb⟩)
                    · ftactic =>
                        exact ⟨_, fidPropKeep_eq_w 21 (by assumption) hmv_hi (Or.inr (Or.inr rfl))
                          (by omega) hka, h4196_1 _ (by assumption), by framecalc⟩
        · dsimp only at hrj_lt hcand_lt
          have har1_n : (4224#32 + 47#32 * mv + off + slot).toNat =
              4224 + 47 * mv.toNat + off.toNat + slot.toNat :=
            fa1_k6_off_add2 mv off slot (k := 47) hmv_hi (by decide) (by omega)
          have har1_lt : (4224#32 + 47#32 * mv + off + slot).toNat < scra.length := by
            rw [hla, har1_n]; omega
          have har2_n : (4224#32 + 47#32 * mv + off + r_j).toNat =
              4224 + 47 * mv.toNat + off.toNat + r_j.toNat :=
            fa1_k6_off_add2 mv off r_j (k := 47) hmv_hi (by decide) (by omega)
          have har2_lt : (4224#32 + 47#32 * mv + off + r_j).toNat < scra.length := by
            rw [hla, har2_n]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              have hkb1 : FidPropKeep scr0 mv.toNat _ :=
                fidPropKeep_eq_ar (by assumption) hmv_hi (by omega)
                  (fidPropKeep_eq_ar (by assumption) hmv_hi (by omega) hka)
              have h4196_1 : ∀ x1 x2 : List (BitVec 32),
                  x2 = scra.set (4224#32 + 47#32 * mv + off + slot).toNat cand →
                  x1 = x2.set (4224#32 + 47#32 * mv + off + r_j).toNat flit →
                  x1[4196]? = scra[4196]? := fun x1 x2 hx2 hx1 => by
                subst hx1 hx2
                rw [List.getElem?_set_ne (by rw [har2_n]; omega),
                  List.getElem?_set_ne (by rw [har1_n]; omega)]
              let invJ : Mem 64 → Prop := fun m' => ∃ scrb : List (BitVec 32),
                FidPropKeep scr0 mv.toNat scrb ∧ scrb[4196]? = scra[4196]? ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) m'
              refine wp_join0 invJ ?_ ?_
              · rintro _ mb1 ⟨scrb1, hkb1, h4196b1, hmb1⟩
                dsimp only
                refine wp_join0 invJ ?_ ?_
                · rintro _ mb2 ⟨scrb2, hkb2, h4196b2, hmb2⟩
                  rw [Blocks.get_here]
                  have hlb : scrb2.length = scr0.length := hkb2.1
                  have hwb_n : (4224#32 + 21#32 * mv + cid).toNat =
                      4224 + 21 * mv.toNat + cid.toNat :=
                    fa1_k6_off_add mv cid (k := 21) hmv_hi (by decide) (by omega)
                  have hwn_n : (4224#32 + 13#32 * mv + cid).toNat =
                      4224 + 13 * mv.toNat + cid.toNat :=
                    fa1_k6_off_add mv cid (k := 13) hmv_hi (by decide) (by omega)
                  have hwtc_n : (4224#32 + 45#32 * mv + cand).toNat =
                      4224 + 45 * mv.toNat + cand.toNat :=
                    fa1_k6_off_add mv cand (k := 45) hmv_hi (by decide) (by omega)
                  have hwb_lt : (4224#32 + 21#32 * mv + cid).toNat < scrb2.length := by
                    rw [hlb, hwb_n]; exact fidProp_k_lt 21 (by omega) hmv_lo hbge
                  have hwn_lt : (4224#32 + 13#32 * mv + cid).toNat < scrb2.length := by
                    rw [hlb, hwn_n]; exact fidProp_k_lt 13 (by omega) hmv_lo hbge
                  have hwtc_lt : (4224#32 + 45#32 * mv + cand).toNat < scrb2.length := by
                    rw [hlb, hwtc_n]; exact fidProp_wtail_lt (by omega) hmv_lo hbge
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _m1 _pk1 pk1_h _hl1 _hm1 _m2 _pk2 pk2_h _hl2 _hm2
                      subst pk2_h; subst pk1_h
                      have hkb3 : FidPropKeep scr0 mv.toNat
                          ((scrb2.set (4224#32 + 21#32 * mv + cid).toNat other).set
                            (4224#32 + 13#32 * mv + cid).toNat 4294967295#32) :=
                        fidPropKeep_eq_w 13 (x := cid) rfl hmv_hi (Or.inr (Or.inl rfl)) (by omega)
                          (fidPropKeep_eq_w 21 (x := cid) rfl hmv_hi (Or.inr (Or.inr rfl))
                            (by omega) hkb2)
                      have h4196_3' :
                          ((scrb2.set (4224#32 + 21#32 * mv + cid).toNat other).set
                            (4224#32 + 13#32 * mv + cid).toNat 4294967295#32)[4196]? =
                            scra[4196]? := by
                        rw [List.getElem?_set_ne (by rw [hwn_n]; omega),
                          List.getElem?_set_ne (by rw [hwb_n]; omega)]
                        exact h4196b2
                      refine wp_join0 invJ ?_ ?_
                      · rintro _ mb3 ⟨scrb3, hkb3', h4196b3', hmb3⟩
                        rw [Blocks.get_here]
                        have hwtc_lt3 : (4224#32 + 45#32 * mv + cand).toNat < scrb3.length := by
                          rw [hkb3'.1, hwtc_n]; exact fidProp_wtail_lt (by omega) hmv_lo hbge
                        sym =>
                          fsteps
                          ftactic =>
                            have h4196_fin : ∀ {v1 : BitVec 32} (x : List (BitVec 32)),
                                x = scrb3.set (4224#32 + 45#32 * mv + cand).toNat v1 →
                                x[4196]? = scra[4196]? := by
                              rintro v1 x rfl
                              rw [List.getElem?_set_ne (by rw [hwtc_n]; omega)]
                              exact h4196b3'
                            refine hJloop _ prev _ ?_ (h4196_fin _ (by assumption)) (by framecalc)
                            exact fidPropKeep_eq_wtail (by assumption) hmv_hi (by omega) hkb3'
                      · intro Js2 hJs2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hwhc_n : (4224#32 + 11#32 * mv + cand).toNat =
                                  4224 + 11 * mv.toNat + cand.toNat :=
                                fa1_k6_off_add mv cand (k := 11) hmv_hi (by decide) (by omega)
                              have hwhc_lt : ∀ x : List (BitVec 32), x.length = scr0.length →
                                  (4224#32 + 11#32 * mv + cand).toNat < x.length := fun x hx => by
                                rw [hx, hwhc_n]; exact fidProp_k_lt 11 (by omega) hmv_lo hbge
                              have hwhc_lt' := hwhc_lt _ hkb3.1
                              sym =>
                                fsteps
                                ftactic =>
                                  have h4196_w : ∀ {v1 : BitVec 32} (x : List (BitVec 32)),
                                      x = ((scrb2.set (4224#32 + 21#32 * mv + cid).toNat other).set
                                        (4224#32 + 13#32 * mv + cid).toNat 4294967295#32).set
                                        (4224#32 + 11#32 * mv + cand).toNat v1 →
                                      x[4196]? = scra[4196]? := by
                                    rintro v1 x rfl
                                    rw [List.getElem?_set_ne (by rw [hwhc_n]; omega)]
                                    exact h4196_3'
                                  refine ⟨_, ?_, h4196_w _ (by assumption), by framecalc⟩
                                  exact fidPropKeep_eq_w 11 (by assumption) hmv_hi (Or.inl rfl)
                                    (by omega) hkb3
                          · ftactic =>
                              let pk := (scrb2.set (4224#32 + 21#32 * mv + cid).toNat other).set
                                (4224#32 + 13#32 * mv + cid).toNat 4294967295#32
                              have hpk_len : pk.length = scrb2.length := by
                                dsimp only [pk]; rw [List.length_set, List.length_set]
                              have hwtc_lt_pk :
                                  (4224#32 + 45#32 * mv + cand).toNat < pk.length := by
                                rw [hpk_len]; exact hwtc_lt
                              let tr := pk[(4224#32 + 45#32 * mv + cand).toNat]'hwtc_lt_pk
                              have hwb_mod :
                                  (4224 + 21 % 2 ^ 32 * mv.toNat + cid.toNat) % 2 ^ 32 =
                                    (4224#32 + 21#32 * mv + cid).toNat := by
                                show (4224 + 21 * mv.toNat + cid.toNat) % 2 ^ 32 = _
                                rw [hwb_n]; apply Nat.mod_eq_of_lt; omega
                              have hwn_mod :
                                  (4224 + 13 % 2 ^ 32 * mv.toNat + cid.toNat) % 2 ^ 32 =
                                    (4224#32 + 13#32 * mv + cid).toNat := by
                                show (4224 + 13 * mv.toNat + cid.toNat) % 2 ^ 32 = _
                                rw [hwn_n]; apply Nat.mod_eq_of_lt; omega
                              have hwtc_mod :
                                  (4224 + 45 % 2 ^ 32 * mv.toNat + cand.toNat) % 2 ^ 32 =
                                    (4224#32 + 45#32 * mv + cand).toNat := by
                                show (4224 + 45 * mv.toNat + cand.toNat) % 2 ^ 32 = _
                                rw [hwtc_n]; apply Nat.mod_eq_of_lt; omega
                              have htr_lt : tr.toNat < 8 * mv.toNat := by
                                have hnot : ¬ (mv4 <<< 1#32).toNat ≤
                                    (((scrb2.set ((4224 + 21 % 2 ^ 32 * mv.toNat + cid.toNat) %
                                        2 ^ 32) other).set
                                      ((4224 + 13 % 2 ^ 32 * mv.toNat + cid.toNat) %
                                        2 ^ 32) 4294967295#32)[
                                        (4224 + 45 % 2 ^ 32 * mv.toNat + cand.toNat) %
                                          2 ^ 32]'(by
                                            rw [hwb_mod, hwn_mod, hwtc_mod]
                                            exact hwtc_lt_pk)).toNat := by
                                  assumption
                                have hget_tr :
                                    ((scrb2.set ((4224 + 21 % 2 ^ 32 * mv.toNat + cid.toNat) %
                                        2 ^ 32) other).set
                                      ((4224 + 13 % 2 ^ 32 * mv.toNat + cid.toNat) %
                                        2 ^ 32) 4294967295#32)[
                                        (4224 + 45 % 2 ^ 32 * mv.toNat + cand.toNat) %
                                          2 ^ 32]'(by
                                            rw [hwb_mod, hwn_mod, hwtc_mod]
                                            exact hwtc_lt_pk) =
                                      tr := by
                                  simp only [hwb_mod, hwn_mod, hwtc_mod]; rfl
                                rw [hget_tr, fa1_bv32_shl1 (x := mv4) (by omega), hmv4] at hnot
                                omega
                              have hwnt_n : (4224#32 + 13#32 * mv + tr).toNat =
                                  4224 + 13 * mv.toNat + tr.toNat :=
                                fa1_k6_off_add mv tr (k := 13) hmv_hi (by decide) (by omega)
                              have hwnt_lt : ∀ x : List (BitVec 32), x.length = scr0.length →
                                  (4224#32 + 13#32 * mv + tr).toNat < x.length := fun x hx => by
                                rw [hx, hwnt_n]; exact fidProp_k_lt 13 (by omega) hmv_lo hbge
                              have hwnt_lt' := hwnt_lt _ hkb3.1
                              sym =>
                                fsteps
                                ftactic =>
                                  have h4196_w : ∀ {v1 : BitVec 32} (x : List (BitVec 32)),
                                      x = pk.set (4224#32 + 13#32 * mv + tr).toNat v1 →
                                      x[4196]? = scra[4196]? := by
                                    rintro v1 x rfl
                                    rw [List.getElem?_set_ne (by rw [hwnt_n]; omega)]
                                    exact h4196_3'
                                  refine ⟨_, ?_, h4196_w _ (by assumption), by framecalc⟩
                                  exact fidPropKeep_eq_w 13 (by assumption) hmv_hi
                                    (Or.inr (Or.inl rfl)) (by omega) hkb3
                · intro Js1 hJs1
                  have hwtf_n : (4224#32 + 45#32 * mv + flit).toNat =
                      4224 + 45 * mv.toNat + flit.toNat :=
                    fa1_k6_off_add mv flit (k := 45) hmv_hi (by decide) (by omega)
                  have hwtf_lt : (4224#32 + 45#32 * mv + flit).toNat < scrb1.length := by
                    rw [hkb1.1, hwtf_n]; exact fidProp_wtail_lt (by omega) hmv_lo hbge
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_group (ts := [i32])
                          (fun (_ : Tup Val [i32]) m' => m' = mb1) ?_ ?_
                        · rintro _ ⟨v_wt, ⟨⟩⟩ m' rfl
                          rw [Blocks.get_here]
                          have hwtf_lt' := hwtf_lt
                          sym =>
                            fsteps
                            ftactic =>
                              have h4196_wt : ∀ {v1 : BitVec 32} (x : List (BitVec 32)),
                                  x = scrb1.set (4224#32 + 45#32 * mv + flit).toNat v1 →
                                  x[4196]? = scra[4196]? := by
                                rintro v1 x rfl
                                rw [List.getElem?_set_ne (by rw [hwtf_n]; omega)]
                                exact h4196b1
                              exact ⟨_, fidPropKeep_eq_wtail (by assumption) hmv_hi (by omega) hkb1,
                                h4196_wt _ (by assumption), by framecalc⟩
                        · intro Js_p hJs_p
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact rfl
                            · ftactic => exact rfl
                    · ftactic => exact ⟨scrb1, hkb1, h4196b1, hmb1⟩
              · intro Js hJs
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hwhf_n : (4224#32 + 11#32 * mv + flit).toNat =
                          4224 + 11 * mv.toNat + flit.toNat :=
                        fa1_k6_off_add mv flit (k := 11) hmv_hi (by decide) (by omega)
                      have hwhf_lt : ∀ x : List (BitVec 32), x.length = scr0.length →
                          (4224#32 + 11#32 * mv + flit).toNat < x.length := fun x hx => by
                        rw [hx, hwhf_n]; exact fidProp_k_lt 11 (by omega) hmv_lo hbge
                      have hwhf_lt' := hwhf_lt _ hkb1.1
                      sym =>
                        fsteps
                        ftactic =>
                          have h4196_w : ∀ {v1 : BitVec 32} (x3 x2 x1 : List (BitVec 32)),
                              x3 = x2.set (4224#32 + 11#32 * mv + flit).toNat v1 →
                              x2 = x1.set (4224#32 + 47#32 * mv + off + r_j).toNat flit →
                              x1 = scra.set (4224#32 + 47#32 * mv + off + slot).toNat cand →
                              x3[4196]? = scra[4196]? := by
                            rintro v1 x3 x2 x1 rfl rfl rfl
                            rw [List.getElem?_set_ne (by rw [hwhf_n]; omega)]
                            exact h4196_1 _ _ rfl rfl
                          refine ⟨_, ?_, ?_, by framecalc⟩
                          · exact fidPropKeep_eq_w 11 (by assumption) hmv_hi (Or.inl rfl)
                              (by omega) hkb1
                          · exact h4196_w _ _ _ (by assumption) (by assumption) (by assumption)
                  · ftactic =>
                      have hprev_lt : prev.toNat < 2 * nc.toNat := by
                        have hnot : ¬ (nc <<< 1#32).toNat ≤ prev.toNat := by assumption
                        rw [fa1_bv32_shl1 (x := nc) (by omega)] at hnot; omega
                      have hwnp_n : (4224#32 + 13#32 * mv + prev).toNat =
                          4224 + 13 * mv.toNat + prev.toNat :=
                        fa1_k6_off_add mv prev (k := 13) hmv_hi (by decide) (by omega)
                      have hwnp_lt : ∀ x : List (BitVec 32), x.length = scr0.length →
                          (4224#32 + 13#32 * mv + prev).toNat < x.length := fun x hx => by
                        rw [hx, hwnp_n]; exact fidProp_k_lt 13 (by omega) hmv_lo hbge
                      have hwnp_lt' := hwnp_lt _ hkb1.1
                      sym =>
                        fsteps
                        ftactic =>
                          have h4196_w : ∀ {v1 : BitVec 32} (x3 x2 x1 : List (BitVec 32)),
                              x3 = x2.set (4224#32 + 13#32 * mv + prev).toNat v1 →
                              x2 = x1.set (4224#32 + 47#32 * mv + off + r_j).toNat flit →
                              x1 = scra.set (4224#32 + 47#32 * mv + off + slot).toNat cand →
                              x3[4196]? = scra[4196]? := by
                            rintro v1 x3 x2 x1 rfl rfl rfl
                            rw [List.getElem?_set_ne (by rw [hwnp_n]; omega)]
                            exact h4196_1 _ _ rfl rfl
                          refine ⟨_, ?_, ?_, by framecalc⟩
                          · exact fidPropKeep_eq_w 13 (by assumption) hmv_hi
                              (Or.inr (Or.inl rfl)) (by omega) hkb1
                          · exact h4196_w _ _ _ (by assumption) (by assumption) (by assumption)
      · intro Js hJs
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_group (ts := [i32])
              (fun rem (r_i, ()) mi => mi = ma ∧ r_i.toNat ≤ sz.toNat ∧ rem = sz.toNat - r_i.toNat)
              ?_ ?_
            · rintro L3 rem ⟨r_i, ⟨⟩⟩ mi hL3 ⟨rfl, hri_le, hrem⟩
              subst hrem
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hri_lt : r_i.toNat < sz.toNat := by assumption
                    have hri1 : (r_i + 1#32).toNat = r_i.toNat + 1 := fa1_bv32_add1 (by omega)
                    have hari_n : (4224#32 + 47#32 * mv + off + r_i).toNat =
                        4224 + 47 * mv.toNat + off.toNat + r_i.toNat :=
                      fa1_k6_off_add2 mv off r_i (k := 47) hmv_hi (by decide) (by omega)
                    have hari_lt : (4224#32 + 47#32 * mv + off + r_i).toNat < scra.length := by
                      rw [hla, hari_n]; omega
                    let rl := scra[(4224#32 + 47#32 * mv + off + r_i).toNat]'hari_lt
                    refine wp_join0 (fun mi' => mi' = mi) ?_ ?_
                    · rintro _ mi' hmi'
                      subst mi'
                      sym =>
                        fsteps
                        ftactic =>
                          exact hL3 (sz.toNat - (r_i + 1#32).toNat) (r_i + 1#32, ()) mi
                            (by omega) ⟨rfl, by omega, rfl⟩
                    · intro J4 hJ4
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hidx : (4224 + 47 % 2 ^ 32 * mv.toNat + off.toNat +
                                  r_i.toNat) % 2 ^ 32 =
                                (4224#32 + 47#32 * mv + off + r_i).toNat := by grind
                            have hhc : (scra[(4224 + 47 % 2 ^ 32 * mv.toNat + off.toNat +
                                  r_i.toNat) % 2 ^ 32]'(by rw [hidx]; exact hari_lt)).toNat <
                                (nv <<< 1#32).toNat := by assumption
                            have hget : scra[(4224 + 47 % 2 ^ 32 * mv.toNat + off.toNat +
                                  r_i.toNat) % 2 ^ 32]'(by rw [hidx]; exact hari_lt) = rl := by
                              rw [← Option.some_inj,
                                ← List.getElem?_eq_getElem (by rw [hidx]; exact hari_lt),
                                hidx, List.getElem?_eq_getElem hari_lt]
                            rw [hget] at hhc
                            have hrl_lt : rl.toNat < 2 * nv.toNat := by
                              rwa [fa1_bv32_shl1 (x := nv) (by omega)] at hhc
                            exact hJs (r_i, r_i, rl) (Or.inr ⟨hri_lt, hrl_lt⟩)
                        · ftactic => exact rfl
                        · ftactic => exact rfl
                · ftactic =>
                    exact hJs (r_i, 4294967295#32, 0#32) (Or.inl rfl)
            · intro L3 hL3
              sym =>
                fsteps
                ftactic => exact hL3 (sz.toNat - 2) (2#32, ()) ma ⟨rfl, hsz_ge, rfl⟩
