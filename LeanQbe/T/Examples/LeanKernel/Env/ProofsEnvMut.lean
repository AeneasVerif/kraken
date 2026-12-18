/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# `Environment` Rehash & Insertion WP Proofs (`Env/ProofsEnvMut.lean`)

Zero-`sorry`, `0`-`Accel/`-import, `Γ`-parametric, `XPost := False`, `<= std3` FrameCalc WP
certificates closing the final `4` `Env/Environment.lean` functions (bringing `Environment` to
`21/21 = 100%` WP coverage):
- `lk_env_rehash_wp` (power-of-2 linear-probe rehash with pigeonhole termination),
- `lk_env_insert_core_wp` (validation, local probe/overwrite, upstream dup check, auto-rehash,
  and tombstone-reusing insertion),
- `lk_env_add_const_wp` & `lk_env_set_const_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open scoped LeanQbe.T.FC

/-! ## 1. Pure Rehash / Probe Termination Helpers -/

public section

/-- Count of `LK_SLOT_USED` (`(state &&& 3) == 1`) slots. -/
@[expose] def lkEnvCountUsed (slots : List LkEnvSlot) : Nat :=
  slots.countP (fun s => (s.state &&& 3#64) == 1#64)

/-- Pure insertion of one `USED` slot into `slots` by linear probing (`fuel = newCap`). -/
@[expose] def lkEnvRehashInsertOne (slots : List LkEnvSlot) (mask : BitVec 64)
    (s : LkEnvSlot) (idx : BitVec 64) : Nat → List LkEnvSlot
  | 0 => slots
  | fuel + 1 =>
    match slots[idx.toNat]? with
    | none => slots
    | some cur =>
      if (cur.state &&& 3#64) = 1#64 then
        lkEnvRehashInsertOne slots mask s ((idx + 1#64) &&& mask) fuel
      else
        slots.set idx.toNat s

/-- Pure fold reinserting all `USED` slots of `oldSlots` into `acc` (capacity `newCap`). -/
@[expose] def lkEnvRehashFold (newCap : BitVec 64) (acc : List LkEnvSlot) :
    List LkEnvSlot → List LkEnvSlot
  | [] => acc
  | s :: rest =>
    let acc' :=
      if (s.state &&& 3#64) = 1#64 then
        let mask := newCap - 1#64
        lkEnvRehashInsertOne acc mask s (s.hash &&& mask) newCap.toNat
      else acc
    lkEnvRehashFold newCap acc' rest

/-- Pure insertion-slot search matching phase 2 of `lk_env_insert_core`. -/
@[expose] def lkEnvFindInsertSlot (slots : List LkEnvSlot) (mask idx cap firstTomb : BitVec 64) :
    Nat → Option (BitVec 64 × Bool)
  | 0 => if firstTomb.toNat < cap.toNat then some (firstTomb, true) else none
  | fuel + 1 =>
    match slots[idx.toNat]? with
    | none => none
    | some s =>
      if (s.state &&& 3#64) = 0#64 then
        if firstTomb.toNat < cap.toNat then some (firstTomb, true)
        else some (idx, false)
      else
        let ft' := if (s.state &&& 3#64) = 2#64 ∧ firstTomb = cap then idx else firstTomb
        lkEnvFindInsertSlot slots mask ((idx + 1#64) &&& mask) cap ft' fuel

end

private theorem countP_set_used_eq (slots : List LkEnvSlot) (i : Nat) (hi : i < slots.length)
    (hnu : (slots[i].state &&& 3#64) ≠ 1#64) (s' : LkEnvSlot) (hu : (s'.state &&& 3#64) = 1#64) :
    lkEnvCountUsed (slots.set i s') = lkEnvCountUsed slots + 1 := by
  induction slots generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hnu
      simp only [lkEnvCountUsed, List.set_cons_zero, List.countP_cons, beq_iff_eq, hu,
        ↓reduceIte, hnu]
    | succ k =>
      simp only [List.getElem_cons_succ] at hnu
      simp only [lkEnvCountUsed, List.set_cons_succ, List.countP_cons]
      have hsub := ih k (by simp at hi; omega) hnu
      simp only [lkEnvCountUsed] at hsub; omega

private theorem countP_replicate_empty (n : Nat) :
    lkEnvCountUsed (List.replicate n LkEnvSlot.empty) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [lkEnvCountUsed, List.replicate_succ, List.countP_cons, LkEnvSlot.empty] at ih ⊢
    exact ih

private theorem exists_non_used_of_count_lt {slots : List LkEnvSlot}
    (hlt : lkEnvCountUsed slots < slots.length) :
    ∃ j, j < slots.length ∧ (slots[j]!.state &&& 3#64) ≠ 1#64 := by
  induction slots with
  | nil => simp at hlt
  | cons hd tl ih =>
    by_cases h1 : (hd.state &&& 3#64) = 1#64
    · simp only [lkEnvCountUsed, List.countP_cons, beq_iff_eq, h1, ↓reduceIte,
        List.length_cons] at hlt
      obtain ⟨j, hj, hnj⟩ := ih (by unfold lkEnvCountUsed; omega)
      refine ⟨j + 1, by simp; omega, ?_⟩
      simpa [List.getElem!_eq_getElem?_getD] using hnj
    · refine ⟨0, by simp, ?_⟩
      simpa [List.getElem!_eq_getElem?_getD] using h1

private def nextFreeDist (slots : List LkEnvSlot) (cap idx : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    match slots[idx % cap]? with
    | some s =>
      if (s.state &&& 3#64) = 1#64 then nextFreeDist slots cap ((idx + 1) % cap) fuel + 1 else 0
    | none => 0

private theorem nextFreeDist_lt_of_exists {slots : List LkEnvSlot} {cap idx j : Nat}
    (hlen : slots.length = cap) (hpos : 0 < cap) (hj : j < cap)
    (hfree : (slots[j]!.state &&& 3#64) ≠ 1#64) :
    let d := (j + cap - idx % cap) % cap
    nextFreeDist slots cap idx (d + 1) ≤ d := by
  intro d
  have hstep : ∀ k (idx' : Nat), (j + cap - idx' % cap) % cap = k →
      nextFreeDist slots cap idx' (k + 1) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro idx' h0
      have hlt1 := Nat.mod_lt idx' hpos
      have heq : idx' % cap = j := by
        by_cases hle : idx' % cap ≤ j
        · have : j + cap - idx' % cap = (j - idx' % cap) + cap := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      unfold nextFreeDist
      rw [heq, List.getElem?_eq_getElem (by omega)]; dsimp only
      simp only [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : j < slots.length), Option.getD_some] at hfree
      rw [ite_eq_right hfree]; exact Nat.le_refl 0
    | succ k' ih =>
      intro idx' hk
      have hlt1 := Nat.mod_lt idx' hpos
      unfold nextFreeDist
      rw [List.getElem?_eq_getElem (by omega)]; dsimp only
      by_cases hu : ((slots[idx' % cap]'(by omega)).state &&& 3#64) = 1#64
      · rw [ite_eq_left hu]
        have hmod1 : (idx' + 1) % cap =
            if idx' % cap + 1 = cap then 0 else idx' % cap + 1 := by
          by_cases h1 : cap = 1
          · subst h1; simp [Nat.mod_one]
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < cap)]
            by_cases he : idx' % cap + 1 = cap
            · rw [ite_eq_left he, he, Nat.mod_self]
            · rw [ite_eq_right he, Nat.mod_eq_of_lt (by omega)]
        have hnxt : (j + cap - ((idx' + 1) % cap) % cap) % cap = k' := by
          rw [Nat.mod_mod, hmod1]
          by_cases he : idx' % cap + 1 = cap
          · rw [ite_eq_left he, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            have : j + cap - idx' % cap = j + 1 := by omega
            rw [this] at hk
            by_cases hj1 : j + 1 = cap
            · rw [hj1, Nat.mod_self] at hk; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hk; omega
          · rw [ite_eq_right he]
            by_cases hle : idx' % cap + 1 ≤ j
            · have e1 : j + cap - (idx' % cap + 1) = (j - (idx' % cap + 1)) + cap := by omega
              have e2 : j + cap - idx' % cap = (j - idx' % cap) + cap := by omega
              rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hk; omega
            · by_cases heq : idx' % cap = j
              · rw [heq, Nat.add_sub_cancel_left, Nat.mod_self] at hk; omega
              · rw [Nat.mod_eq_of_lt (by omega)]
                rw [Nat.mod_eq_of_lt (by omega)] at hk; omega
        have hsub := ih ((idx' + 1) % cap) hnxt
        omega
      · rw [ite_eq_right hu]; omega
  exact hstep d idx rfl

private theorem nextFreeDist_eq_of_lt {slots : List LkEnvSlot} {cap : Nat}
    (hlen : slots.length = cap) (hpos : 0 < cap) :
    ∀ k1 k2 x,
      nextFreeDist slots cap x k1 < k1 →
      nextFreeDist slots cap x k2 < k2 →
      nextFreeDist slots cap x k1 = nextFreeDist slots cap x k2 := by
  intro k1
  induction k1 with
  | zero => intro _ _ h; omega
  | succ a ih =>
    intro k2 x ha hb
    cases k2 with
    | zero => omega
    | succ b =>
      have hlt := Nat.mod_lt x hpos
      unfold nextFreeDist at ha hb ⊢
      rw [List.getElem?_eq_getElem (by omega)] at ha hb ⊢; dsimp only at ha hb ⊢
      by_cases hu : ((slots[x % cap]'(by omega)).state &&& 3#64) = 1#64
      · simp only [hu, ↓reduceIte] at ha hb ⊢
        rw [ih b ((x + 1) % cap) (by omega) (by omega)]
      · simp only [hu, ↓reduceIte]

private theorem nextFreeDist_mono_lt {slots : List LkEnvSlot} {cap : Nat}
    (hlen : slots.length = cap) (hpos : 0 < cap) :
    ∀ a b x, nextFreeDist slots cap x a < a → a ≤ b →
      nextFreeDist slots cap x b < b := by
  intro a
  induction a with
  | zero => intro _ _ h; omega
  | succ a' ih =>
    intro b x ha hab
    cases b with
    | zero => omega
    | succ b' =>
      have hlt := Nat.mod_lt x hpos
      unfold nextFreeDist at ha ⊢
      rw [List.getElem?_eq_getElem (by omega)] at ha ⊢; dsimp only at ha ⊢
      by_cases hu : ((slots[x % cap]'(by omega)).state &&& 3#64) = 1#64
      · rw [ite_eq_left hu] at ha ⊢
        have := ih b' ((x + 1) % cap) (by omega) (by omega); omega
      · rw [ite_eq_right hu]; omega

private theorem lkEnvRehashInsertOne_eq_of_free {slots : List LkEnvSlot} {cap : BitVec 64}
    (s : LkEnvSlot) (hcap0 : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64)
    (hlen : slots.length = cap.toNat) (hcaplt : cap.toNat < 2 ^ 64) :
    ∀ f1 f2 (idx : BitVec 64), idx.toNat < cap.toNat →
      nextFreeDist slots cap.toNat idx.toNat f1 < f1 →
      nextFreeDist slots cap.toNat idx.toNat f2 < f2 →
      lkEnvRehashInsertOne slots (cap - 1#64) s idx f1 =
        lkEnvRehashInsertOne slots (cap - 1#64) s idx f2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h; omega
  | succ k1 ih =>
    intro f2 idx hlt hf1 hf2
    cases f2 with
    | zero => omega
    | succ k2 =>
      have hmod : idx.toNat % cap.toNat = idx.toNat := Nat.mod_eq_of_lt hlt
      unfold lkEnvRehashInsertOne
      rw [List.getElem?_eq_getElem (by omega)]; dsimp only
      by_cases hu : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64
      · simp only [hu, ↓reduceIte]
        unfold nextFreeDist at hf1 hf2
        rw [hmod, List.getElem?_eq_getElem (by omega)] at hf1 hf2; dsimp only at hf1 hf2
        rw [ite_eq_left hu] at hf1 hf2
        have hnxt := bv64_next_mod_eq hcap0 hpow hlt hcaplt
        exact ih k2 ((idx + 1#64) &&& (cap - 1#64)) (bv64_and_mask_lt hcap0 hpow)
          (by rw [hnxt]; omega) (by rw [hnxt]; omega)
      · simp only [hu, ↓reduceIte]

private theorem countUsed_take_lt_of_used {slots : List LkEnvSlot} {j : Nat}
    (hj : j < slots.length) (hu : ((slots[j]'hj).state &&& 3#64) = 1#64) :
    lkEnvCountUsed (slots.take j) < lkEnvCountUsed slots := by
  have hde := (List.take_append_drop j slots).symm
  have hdrop : slots.drop j = slots[j] :: slots.drop (j + 1) := List.drop_eq_getElem_cons hj
  have htot : lkEnvCountUsed slots =
      lkEnvCountUsed (slots.take j) + lkEnvCountUsed (slots.drop j) := by
    conv => lhs; rw [hde]
    unfold lkEnvCountUsed; exact List.countP_append
  rw [hdrop] at htot
  have hc1 : lkEnvCountUsed (slots[j] :: slots.drop (j + 1)) =
      lkEnvCountUsed (slots.drop (j + 1)) + 1 := by
    unfold lkEnvCountUsed; simp only [List.countP_cons, beq_iff_eq, hu, ↓reduceIte]
  omega

private theorem rehash_probe_step_facts {curNew : List LkEnvSlot} {newCap idx : BitVec 64}
    {oS : LkEnvSlot} {freeJ : Nat}
    (hnc0 : newCap ≠ 0#64) (hpow : (newCap &&& (newCap - 1#64)) = 0#64)
    (hcnLen : curNew.length = newCap.toNat) (hncPos : 0 < newCap.toNat)
    (hncLt : newCap.toNat < 2 ^ 64) (hfreeLt : freeJ < newCap.toNat)
    (hfreeNe : (curNew[freeJ]!.state &&& 3#64) ≠ 1#64) (hidxLt : idx.toNat < newCap.toNat)
    (hcu : ((curNew[idx.toNat]'(by omega)).state &&& 3#64) = 1#64)
    (hinsEq : lkEnvRehashInsertOne curNew (newCap - 1#64) oS idx newCap.toNat =
      lkEnvRehashInsertOne curNew (newCap - 1#64) oS (oS.hash &&& (newCap - 1#64)) newCap.toNat) :
    let nxt := (idx + 1#64) &&& (newCap - 1#64)
    nxt.toNat < newCap.toNat ∧
    nextFreeDist curNew newCap.toNat nxt.toNat newCap.toNat <
      nextFreeDist curNew newCap.toNat idx.toNat newCap.toNat ∧
    lkEnvRehashInsertOne curNew (newCap - 1#64) oS nxt newCap.toNat =
      lkEnvRehashInsertOne curNew (newCap - 1#64) oS
        (oS.hash &&& (newCap - 1#64)) newCap.toNat := by
  intro nxt
  have hdistLe := nextFreeDist_lt_of_exists (idx := idx.toNat) hcnLen hncPos hfreeLt hfreeNe
  have hdLt := Nat.mod_lt (freeJ + newCap.toNat - idx.toNat % newCap.toNat) hncPos
  have hdistLtCap : nextFreeDist curNew newCap.toNat idx.toNat newCap.toNat < newCap.toNat :=
    nextFreeDist_mono_lt hcnLen hncPos
      ((freeJ + newCap.toNat - idx.toNat % newCap.toNat) % newCap.toNat + 1)
      newCap.toNat idx.toNat (by omega) (by omega)
  have hnxt := bv64_next_mod_eq hnc0 hpow hidxLt hncLt
  have hnxtLt : nxt.toNat < newCap.toNat := bv64_and_mask_lt hnc0 hpow
  have hmodI : idx.toNat % newCap.toNat = idx.toNat := Nat.mod_eq_of_lt hidxLt
  have hcp : newCap.toNat = (newCap.toNat - 1) + 1 := by omega
  have hstepD : nextFreeDist curNew newCap.toNat idx.toNat newCap.toNat =
      nextFreeDist curNew newCap.toNat ((idx.toNat + 1) % newCap.toNat) (newCap.toNat - 1) + 1 := by
    conv => lhs; arg 4; rw [hcp]
    conv => lhs; unfold nextFreeDist
    rw [hmodI, List.getElem?_eq_getElem (by omega)]; dsimp only; rw [ite_eq_left hcu]
  have hdistN1 : nextFreeDist curNew newCap.toNat nxt.toNat (newCap.toNat - 1) <
      newCap.toNat - 1 := by rw [show nxt.toNat = (idx.toNat + 1) % newCap.toNat from hnxt]; omega
  have hdistN2 : nextFreeDist curNew newCap.toNat nxt.toNat newCap.toNat < newCap.toNat :=
    nextFreeDist_mono_lt hcnLen hncPos (newCap.toNat - 1) newCap.toNat _ hdistN1 (by omega)
  have hdec : nextFreeDist curNew newCap.toNat nxt.toNat newCap.toNat <
      nextFreeDist curNew newCap.toNat idx.toNat newCap.toNat := by
    rw [hstepD, ← show nxt.toNat = (idx.toNat + 1) % newCap.toNat from hnxt]
    rw [nextFreeDist_eq_of_lt hcnLen hncPos newCap.toNat (newCap.toNat - 1) _ hdistN2 hdistN1]
    omega
  have hinsNext : lkEnvRehashInsertOne curNew (newCap - 1#64) oS nxt newCap.toNat =
      lkEnvRehashInsertOne curNew (newCap - 1#64) oS
        (oS.hash &&& (newCap - 1#64)) newCap.toNat := by
    rw [← hinsEq]
    have h1 : lkEnvRehashInsertOne curNew (newCap - 1#64) oS idx newCap.toNat =
        lkEnvRehashInsertOne curNew (newCap - 1#64) oS nxt (newCap.toNat - 1) := by
      conv => lhs; rw [hcp]; unfold lkEnvRehashInsertOne
      rw [List.getElem?_eq_getElem (by omega)]; dsimp only; rw [ite_eq_left hcu]
    rw [h1]
    exact (lkEnvRehashInsertOne_eq_of_free oS hnc0 hpow hcnLen hncLt
      (newCap.toNat - 1) newCap.toNat nxt hnxtLt hdistN1 hdistN2).symm
  exact ⟨hnxtLt, hdec, hinsNext⟩

private theorem rehash_probe_done_eq {curNew : List LkEnvSlot} {newCap idx : BitVec 64}
    {oS : LkEnvSlot} (hcnLen : curNew.length = newCap.toNat) (hidxLt : idx.toNat < newCap.toNat)
    (hcu : ((curNew[idx.toNat]'(by omega)).state &&& 3#64) ≠ 1#64)
    (hinsEq : lkEnvRehashInsertOne curNew (newCap - 1#64) oS idx newCap.toNat =
      lkEnvRehashInsertOne curNew (newCap - 1#64) oS (oS.hash &&& (newCap - 1#64)) newCap.toNat) :
    curNew.set idx.toNat oS =
      lkEnvRehashInsertOne curNew (newCap - 1#64) oS
        (oS.hash &&& (newCap - 1#64)) newCap.toNat := by
  rw [← hinsEq]
  have hcp : newCap.toNat = (newCap.toNat - 1) + 1 := by omega
  conv => rhs; rw [hcp]; unfold lkEnvRehashInsertOne
  rw [List.getElem?_eq_getElem (by omega)]; dsimp only; rw [ite_eq_right hcu]

/-! ## 2. Rehash WP Certificate (`lk_env_rehash_wp`) -/

public section

@[expose] def lkEnvRehashSpec : Spec [i64, i64, i64] [i64] :=
  fun (mh, env, newCap, ()) m Q _ =>
    ∃ (oe oldCap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
      (R : Mem 64 → Prop),
      if newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
         0x04000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat then
        (cell64 (env + 16#64) len ⋆ R) m ∧ Q (0#64, ()) m
      else
        ∃ (regs : List RegionEntry) (live : AllocMap) (oldSlots : List LkEnvSlot) (oldAlloc : Nat),
          (oe = 0#64 ∨ (oldSlots.length = oldCap.toNat ∧ oldCap.toNat * 32 ≤ oldAlloc ∧
            oldAlloc ≤ 2 ^ 64 ∧ lkEnvCountUsed oldSlots ≤ len.toNat ∧
            live oe = some oldAlloc)) ∧
          (let oldMem : Mem 64 → Prop :=
             if oe = 0#64 then emp
             else lkEnvSlots oe oldSlots ⋆
               region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)
           (MultiHeapInv mh regs live ⋆
            lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆ oldMem ⋆ R) m ∧
           (∀ m1, MultiMayOom regs (newCap.toNat * 32) →
             (MultiHeapInv mh regs live ⋆
              lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆ oldMem ⋆ R) m1 →
             Q (0#64, ()) m1) ∧
           (∀ (ne : BitVec 64) (regs' : List RegionEntry) (newAlloc : Nat) (m1 : Mem 64),
             SameRegionsGeom regs regs' →
             ne ≠ 0#64 → ne.toNat % 16 = 0 → newCap.toNat * 32 ≤ newAlloc →
             newAlloc = allocCap (newCap.toNat * 32) → newAlloc ≤ 2 ^ 64 →
             live ne = none →
             let finalSlots :=
               if oe = 0#64 then List.replicate newCap.toNat LkEnvSlot.empty
               else lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots
             let finalLive :=
               if oe = 0#64 then AllocMap.insert live ne newAlloc
               else (AllocMap.insert live ne newAlloc).erase oe
             (MultiHeapInv mh regs' finalLive ⋆
              lkEnvFullMem env ne newCap len 0#64 qi tl (ver + 1#64) upEnv upGen ⋆
              lkEnvSlots ne finalSlots ⋆
              region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32) ⋆
              R) m1 →
             Q (1#64, ()) m1))

theorem lk_env_rehash_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkEnvRehashSpec xs m Q X → Func.wp Γ lk_env_rehash.body xs m Q X := by
  dsimp [lk_env_rehash]
  rintro ⟨mh, env, newCap, ⟨⟩⟩ m Q X
    ⟨oe, oldCap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
  unfold Func.wp lk_env_rehash_body
  by_cases hbad : newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
      0x04000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr; rcases hbr with ⟨hm, hQ⟩
    rcases hbad with rfl | hnp | hgt | hle
    · sym => fsteps
    · by_cases h0 : newCap = 0#64
      · subst h0; sym => fsteps
      · sym => fsteps
    · by_cases h0 : newCap = 0#64
      · subst h0; sym => fsteps
      · by_cases hp : (newCap &&& (newCap - 1#64)) = 0#64
        · have hu : (0x04000000#64 : BitVec 64).ult newCap = true := by simp [BitVec.ult, hgt]
          sym => fsteps
        · sym => fsteps
    · by_cases h0 : newCap = 0#64
      · subst h0; sym => fsteps
      · by_cases hp : (newCap &&& (newCap - 1#64)) = 0#64
        · by_cases hg : 0x04000000 < newCap.toNat
          · have hu : (0x04000000#64 : BitVec 64).ult newCap = true := by simp [BitVec.ult, hg]
            sym => fsteps
          · have hu1 : (0x04000000#64 : BitVec 64).ult newCap = false := by simp [BitVec.ult, hg]
            have hu2 : newCap.ule len = true := by simp [BitVec.ule, hle]
            sym => fsteps
        · sym => fsteps
  · rw [ite_eq_right hbad] at hbr
    have ⟨hnc0, hr1⟩ := not_or.mp hbad
    have ⟨hpow_ne, hr2⟩ := not_or.mp hr1
    have hpow : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.byContradiction hpow_ne
    have ⟨hnc_le, hlen_lt⟩ := not_or.mp hr2
    have hu1 : (0x04000000#64 : BitVec 64).ult newCap = false := by simp [BitVec.ult, hnc_le]
    have hu2 : newCap.ule len = false := by simp [BitVec.ule, hlen_lt]
    have hnc_pos : 0 < newCap.toNat := by
      cases h : newCap.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hnc0
      | succ _ => exact Nat.succ_pos _
    rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOldOk, hm, hOom, hOk⟩
    let oldMem : Mem 64 → Prop :=
      if oe = 0#64 then emp
      else lkEnvSlots oe oldSlots ⋆
        region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)
    have hsh5 := bv64_shl5_eq newCap (by omega)
    have hmUnf := hm; unfold lkEnvFullMem lkEnvStructMem at hmUnf
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs, live, lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆ oldMem ⋆ R,
        by dsimp only [oldMem]; framecalc using hm, fun ne m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs1, newAlloc, hgeom1, hne0, hneAl, hna_le, hna_ac, _, _, hneFit, hliveNone, hm1⟩
      · change MultiMayOom regs (newCap <<< (5 : BitVec 64)).toNat at hoom
        rw [hsh5] at hoom
        have hq := hOom m1 hoom (by dsimp only [oldMem] at hm1 ⊢; framecalc using hm1)
        clear hOom hOk; sym => fsteps
      · change (newCap <<< (5 : BitVec 64)).toNat ≤ newAlloc at hna_le
        change newAlloc = allocCap (newCap <<< (5 : BitVec 64)).toNat at hna_ac
        rw [hsh5] at hna_le hna_ac
        have hspTail := region_split_at' (p := ne) (a := newCap.toNat * 32) (b := newAlloc)
          hna_le (by omega)
        rw [hspTail] at hm1
        let Finit := MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
          lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆ oldMem ⋆
          region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32) ⋆ R
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64]) (α := BitVec 64)
            (fun i => (i, ())) (fun i => newCap.toNat - i.toNat)
            (fun i => i.toNat ≤ newCap.toNat)
            (fun i => lkEnvSlots ne (List.replicate i.toNat LkEnvSlot.empty) ⋆
              region (ne + BitVec.ofNat 64 (i.toNat * 32)) ((newCap.toNat - i.toNat) * 32))
            Finit
            (fun _L hL => hL 0#64 m1 (Nat.zero_le _) (by
              simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.replicate_zero,
                lkEnvSlots, emp_sep, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
              dsimp only [Finit]; framecalc using hm1))
            fun _L i m2 hile hm2 ih => ?_
          dsimp only [Blocks.get] at hile hm2 ⊢
          by_cases hilt : i.toNat < newCap.toNat
          · have hult : i.ult newCap = true := by simp [BitVec.ult, hilt]
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := bv64_mul32_eq i (by omega)
            have hregSp : region (ne + BitVec.ofNat 64 (i.toNat * 32))
                ((newCap.toNat - i.toNat) * 32) =
                (region (ne + BitVec.ofNat 64 (i.toNat * 32)) 32 ⋆
                 region (ne + BitVec.ofNat 64 ((i.toNat + 1) * 32))
                   ((newCap.toNat - (i.toNat + 1)) * 32)) := by
              rw [region_split_at' (a := 32) (by omega) (by omega),
                BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
                bv64_ofNat_add_eq, show i.toNat * 32 + 32 = (i.toNat + 1) * 32 by omega,
                show (newCap.toNat - i.toNat) * 32 - 32 = (newCap.toNat - (i.toNat + 1)) * 32 by
                  omega]
            rw [hregSp] at hm2
            obtain ⟨v0, v1, v2, v3, hm2c⟩ := region32_to_cells64
              (p := ne + BitVec.ofNat 64 (i.toNat * 32))
              (show (region (ne + BitVec.ofNat 64 (i.toNat * 32)) 32 ⋆
                (lkEnvSlots ne (List.replicate i.toNat LkEnvSlot.empty) ⋆
                 region (ne + BitVec.ofNat 64 ((i.toNat + 1) * 32))
                   ((newCap.toNat - (i.toNat + 1)) * 32) ⋆ Finit)) m2 by framecalc using hm2)
            rw [← hm32] at hm2c
            have hih : Unit → _ := fun _ => ih
            clear hm2 ih
            sym => fsteps; tactic =>
              rename_i m3 hm3
              exact hih () (i + 1#64) m3 (by rw [hi1]; omega)
                (by rw [hi1]; omega) (by
                  rw [hi1, List.replicate_succ', lkEnvSlots_append, List.length_replicate]
                  simp only [lkEnvSlots, sep_emp, LkEnvSlot.atPtr, LkEnvSlot.empty]
                  rw [← hm32]; framecalc using hm3)
          · have hult : i.ult newCap = false := by simp [BitVec.ult, hilt]
            have hieq : i.toNat = newCap.toNat := by omega
            rw [hieq, Nat.sub_self, Nat.zero_mul, region_zero, sep_emp] at hm2
            dsimp only [Finit] at hm2
            have hUnf2 := hm2; unfold lkEnvFullMem lkEnvStructMem at hUnf2
            by_cases hoe : oe = 0#64
            · subst hoe; dsimp only [oldMem] at hUnf2
              rw [ite_eq_left rfl, sep_emp] at hUnf2
              have hOk' : Unit → _ := fun _ => hOk
              clear hm2 ih hOk
              sym => fsteps; tactic =>
                rename_i m3 hm3
                have hq := hOk' () ne regs1 newAlloc m3 hgeom1 hne0 hneAl hna_le hna_ac
                  (by omega) hliveNone
                rw [ite_eq_left rfl] at hq
                apply hq; unfold lkEnvFullMem lkEnvStructMem; framecalc using hm3
            · rcases hOldOk with rfl | ⟨hosLen, hoLe, hoFit, hoCnt, hoLive⟩
              · exact absurd rfl hoe
              dsimp only [oldMem] at hm2 hUnf2; rw [ite_eq_right hoe] at hm2 hUnf2
              let mask := newCap - 1#64
              let Floop := MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆
                lkEnvSlots oe oldSlots ⋆
                region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32) ⋆
                region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32) ⋆ R
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only [Blocks.get] at hJ2
                sym => fsteps_nogrp; ftactic =>
                  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkEnvSlot)
                    (fun s => (s.1, ())) (fun s => oldCap.toNat - s.1.toNat)
                    (fun s => s.1.toNat ≤ oldCap.toNat ∧ s.2.length = newCap.toNat ∧
                      lkEnvCountUsed s.2 = lkEnvCountUsed (oldSlots.take s.1.toNat) ∧
                      lkEnvRehashFold newCap s.2 (oldSlots.drop s.1.toNat) =
                        lkEnvRehashFold newCap
                          (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots)
                    (fun s => lkEnvSlots ne s.2) Floop
                    (fun _L hL => by
                      dsimp only [wp, vals, Arg.val]
                      exact hL (0#64, List.replicate newCap.toNat LkEnvSlot.empty) m2
                        ⟨Nat.zero_le _, List.length_replicate,
                         by rw [countP_replicate_empty]; simp [lkEnvCountUsed], by simp⟩
                        (by dsimp only [Floop]; framecalc using hm2))
                    fun _L ⟨j, curNew⟩ m3 ⟨hjle, hcnLen, hcnCnt, hfold⟩ hm3 ih2 => ?_
                  dsimp only [Blocks.get] at hjle hcnLen hcnCnt hfold hm3 ⊢
                  by_cases hjlt : j.toNat < oldCap.toNat
                  · have hultJ : j.ult oldCap = true := by simp [BitVec.ult, hjlt]
                    have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have hjm32 : j * 32#64 = BitVec.ofNat 64 (j.toNat * 32) :=
                      bv64_mul32_eq j (by omega)
                    have hdropJ : oldSlots.drop j.toNat =
                        (oldSlots[j.toNat]'(by omega)) :: oldSlots.drop (j.toNat + 1) :=
                      List.drop_eq_getElem_cons (by omega)
                    have htakeJ : oldSlots.take (j.toNat + 1) =
                        oldSlots.take j.toNat ++ [oldSlots[j.toNat]'(by omega)] :=
                      List.take_succ_eq_append_getElem (by omega)
                    let oS := oldSlots[j.toNat]'(by omega)
                    have hspO := lkEnvSlots_split oe oldSlots j.toNat (by omega)
                    have hm3O : (oS.atPtr (oe + j * 32#64) ⋆
                        (lkEnvSlots oe (oldSlots.take j.toNat) ⋆
                         lkEnvSlots (oe + BitVec.ofNat 64 ((j.toNat + 1) * 32))
                           (oldSlots.drop (j.toNat + 1)) ⋆
                         lkEnvSlots ne curNew ⋆
                         MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                         lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆
                         region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                           (oldAlloc - oldCap.toNat * 32) ⋆
                         region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
                           (newAlloc - newCap.toNat * 32) ⋆ R)) m3 := by
                      rw [hjm32]; dsimp only [Floop] at hm3; rw [hspO] at hm3
                      framecalc using hm3
                    unfold LkEnvSlot.atPtr at hm3O
                    by_cases hoU : (oS.state &&& 3#64) = 1#64
                    · have hcntLt : lkEnvCountUsed curNew < curNew.length := by
                        have hsub := countUsed_take_lt_of_used (j := j.toNat) (by omega) hoU
                        omega
                      obtain ⟨freeJ, hfreeLt, hfreeNe⟩ := exists_non_used_of_count_lt hcntLt
                      have hfreeLtC : freeJ < newCap.toNat := by omega
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; dsimp only [Blocks.get] at hJ3
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_while_record (ts := [i64]) (α := BitVec 64)
                            (fun idx => (idx, ()))
                            (fun idx => nextFreeDist curNew newCap.toNat idx.toNat newCap.toNat)
                            (fun idx => idx.toNat < newCap.toNat ∧
                              lkEnvRehashInsertOne curNew mask oS idx newCap.toNat =
                                lkEnvRehashInsertOne curNew mask oS (oS.hash &&& mask) newCap.toNat)
                            (fun _ => Eq m3) emp
                            (fun _L2 hL2 => by
                              dsimp only [wp, vals, Arg.val]
                              exact hL2 (oS.hash &&& mask) m3
                                ⟨bv64_and_mask_lt hnc0 hpow, rfl⟩ (by rw [sep_emp]))
                            fun _L2 idx m4 ⟨hidxLt, hinsEq⟩ hm4 ih3 => ?_
                          rw [sep_emp] at hm4; subst hm4
                          dsimp only [Blocks.get] at hidxLt hinsEq ⊢
                          have him32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) :=
                            bv64_mul32_eq idx (by omega)
                          have hspN := lkEnvSlots_split ne curNew idx.toNat (by omega)
                          have hm4N : ((curNew[idx.toNat]'(by omega)).atPtr (ne + idx * 32#64) ⋆
                              (lkEnvSlots ne (curNew.take idx.toNat) ⋆
                               lkEnvSlots (ne + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                                 (curNew.drop (idx.toNat + 1)) ⋆ Floop)) m3 := by
                            rw [him32]; rw [hspN] at hm3; framecalc using hm3
                          unfold LkEnvSlot.atPtr at hm4N
                          by_cases hcu : ((curNew[idx.toNat]'(by omega)).state &&& 3#64) = 1#64
                          · obtain ⟨hnxtLt, hdec, hinsNext⟩ := rehash_probe_step_facts hnc0 hpow
                              hcnLen hnc_pos (by omega) hfreeLtC hfreeNe hidxLt hcu hinsEq
                            have hgo := ih3 ((idx + 1#64) &&& mask) m3 hdec ⟨hnxtLt, hinsNext⟩
                              (by rw [sep_emp])
                            clear ih3 hJ3 hJ2 ih2 hOk hOom; sym => fsteps
                          · have hinsDone := rehash_probe_done_eq hcnLen hidxLt hcu hinsEq
                            have hfoldNext : lkEnvRehashFold newCap (curNew.set idx.toNat oS)
                                (oldSlots.drop (j.toNat + 1)) =
                                lkEnvRehashFold newCap
                                  (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots := by
                              rw [hdropJ] at hfold; dsimp only [lkEnvRehashFold] at hfold
                              rw [ite_eq_left hoU] at hfold; rw [hinsDone]; exact hfold
                            have hcntNext : lkEnvCountUsed (curNew.set idx.toNat oS) =
                                lkEnvCountUsed (oldSlots.take (j.toNat + 1)) := by
                              have hoU' : ((oldSlots[j.toNat]'(by omega)).state &&& 3#64) = 1#64 :=
                                hoU
                              rw [countP_set_used_eq curNew idx.toNat (by omega) hcu oS hoU,
                                htakeJ, hcnCnt]
                              unfold lkEnvCountUsed
                              simp only [List.countP_append, List.countP_cons, List.countP_nil,
                                beq_iff_eq, hoU', ↓reduceIte, Nat.zero_add]
                            have hm4Both : (oS.atPtr (oe + j * 32#64) ⋆
                                (curNew[idx.toNat]'(by omega)).atPtr (ne + idx * 32#64) ⋆
                                (lkEnvSlots oe (oldSlots.take j.toNat) ⋆
                                 lkEnvSlots (oe + BitVec.ofNat 64 ((j.toNat + 1) * 32))
                                   (oldSlots.drop (j.toNat + 1)) ⋆
                                 lkEnvSlots ne (curNew.take idx.toNat) ⋆
                                 lkEnvSlots (ne + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                                   (curNew.drop (idx.toNat + 1)) ⋆
                                 MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                                 lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆
                                 region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                                   (oldAlloc - oldCap.toNat * 32) ⋆
                                 region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
                                   (newAlloc - newCap.toNat * 32) ⋆ R)) m3 := by
                              rw [him32, hjm32]; dsimp only [Floop] at hm3
                              rw [hspN, hspO] at hm3; framecalc using hm3
                            unfold LkEnvSlot.atPtr at hm4Both
                            have hih2 : Unit → _ := fun _ => ih2
                            clear ih3 ih2 hm3 hm3O hm4N
                            sym => fsteps; tactic =>
                              rename_i m5 hm5
                              exact hih2 () (j + 1#64, curNew.set idx.toNat oS) m5
                                (by dsimp only; rw [hj1]; omega)
                                ⟨by dsimp only; rw [hj1]; omega, by simp [hcnLen],
                                 by dsimp only; rw [hj1]; exact hcntNext,
                                 by dsimp only; rw [hj1]; exact hfoldNext⟩
                                (by
                                  have hsetN := lkEnvSlots_set ne curNew idx.toNat (by omega) oS
                                  have hsetO := lkEnvSlots_split oe oldSlots j.toNat (by omega)
                                  dsimp only [Floop]; rw [hsetN, hsetO]
                                  unfold LkEnvSlot.atPtr; rw [← him32, ← hjm32]
                                  dsimp only [oS] at hoU ⊢
                                  framecalc using hm5)
                    · have hfoldNext : lkEnvRehashFold newCap curNew (oldSlots.drop (j.toNat + 1)) =
                          lkEnvRehashFold newCap
                            (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots := by
                        rw [hdropJ] at hfold; dsimp only [lkEnvRehashFold] at hfold
                        rw [ite_eq_right hoU] at hfold; exact hfold
                      have hcntNext : lkEnvCountUsed curNew =
                          lkEnvCountUsed (oldSlots.take (j.toNat + 1)) := by
                        have hoU' : ((oldSlots[j.toNat]'(by omega)).state &&& 3#64) ≠ 1#64 := hoU
                        rw [htakeJ, hcnCnt]; unfold lkEnvCountUsed
                        simp only [List.countP_append, List.countP_cons, List.countP_nil,
                          beq_iff_eq, hoU', ↓reduceIte, Nat.add_zero]
                      have hgo := ih2 (j + 1#64, curNew) m3 (by dsimp only; rw [hj1]; omega)
                        ⟨by dsimp only; rw [hj1]; omega, hcnLen,
                         by dsimp only; rw [hj1]; exact hcntNext,
                         by dsimp only; rw [hj1]; exact hfoldNext⟩ hm3
                      clear ih2; sym => fsteps
                  · have hultJ : j.ult oldCap = false := by simp [BitVec.ult, hjlt]
                    have hdnil : oldSlots.drop j.toNat = [] := List.drop_eq_nil_of_le (by omega)
                    rw [hdnil] at hfold; dsimp only [lkEnvRehashFold] at hfold
                    dsimp only [Floop] at hm3
                    have hsReg := sep_mono (P := lkEnvSlots oe oldSlots)
                      (P' := region oe (oldSlots.length * 32))
                      (fun _ hs => lkEnvSlots_to_region oe oldSlots (by omega) hs)
                      (show (lkEnvSlots oe oldSlots ⋆
                        (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                           (oldAlloc - oldCap.toNat * 32) ⋆
                         MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                         lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆
                         lkEnvSlots ne curNew ⋆
                         region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
                           (newAlloc - newCap.toNat * 32) ⋆ R)) m3 by framecalc using hm3)
                    rw [hosLen] at hsReg
                    have hmerge : (region oe (oldCap.toNat * 32) ⋆
                        region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                          (oldAlloc - oldCap.toNat * 32)) = region oe oldAlloc :=
                      (region_split_at' (p := oe) (a := oldCap.toNat * 32) (b := oldAlloc)
                        hoLe hoFit).symm
                    have hregO : (MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                        region oe oldAlloc ⋆
                        (lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆
                         lkEnvSlots ne curNew ⋆
                         region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
                           (newAlloc - newCap.toNat * 32) ⋆ R)) m3 := by
                      have hreg2 : ((region oe (oldCap.toNat * 32) ⋆
                          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                            (oldAlloc - oldCap.toNat * 32)) ⋆
                          (MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                           lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆
                           lkEnvSlots ne curNew ⋆
                           region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
                             (newAlloc - newCap.toNat * 32) ⋆ R)) m3 := by framecalc using hsReg
                      rw [hmerge] at hreg2; framecalc using hreg2
                    have hneOe : oe ≠ ne := fun h => by
                      subst h; rw [hliveNone] at hoLive; cases hoLive
                    have hliveIns : (AllocMap.insert live ne newAlloc) oe = some oldAlloc := by
                      unfold AllocMap.insert; rw [ite_eq_right hneOe]; exact hoLive
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hFree
                      dsimp only [vals, Arg.val, c0MheapFreeSpec]
                      refine ⟨regs1, AllocMap.insert live ne newAlloc,
                        lkEnvFullMem env oe oldCap len tombs qi tl ver upEnv upGen ⋆
                        lkEnvSlots ne curNew ⋆
                        region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
                          (newAlloc - newCap.toNat * 32) ⋆ R, ?_⟩
                      rw [ite_eq_right hoe]
                      refine ⟨oldAlloc, hliveIns, hregO, fun regs2 m4 hgeom2 hm4 => ?_⟩
                      unfold lkEnvFullMem lkEnvStructMem at hm4
                      have hOk' : Unit → _ := fun _ => hOk
                      clear ih2 hm3 hsReg hregO hOk
                      sym => fsteps; tactic =>
                        rename_i m5 hm5
                        have hgeom12 : SameRegionsGeom regs regs2 :=
                          ⟨hgeom2.1.trans hgeom1.1, fun i hi hi' =>
                            let h1 := hgeom1.2 i hi (by have := hgeom1.1; omega)
                            let h2 := hgeom2.2 i (by have := hgeom1.1; omega) hi'
                            ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩⟩
                        have hq := hOk' () ne regs2 newAlloc m5 hgeom12
                          hne0 hneAl hna_le hna_ac (by omega) hliveNone
                        rw [ite_eq_right hoe] at hq
                        apply hq; rw [← hfold]; unfold lkEnvFullMem lkEnvStructMem
                        framecalc using hm5

/-! ## 3. Insertion (`lk_env_insert_slot`, `lk_env_insert_core`, `lk_env_add_const`,
`lk_env_set_const`) -/

@[expose] def lkEnvInsertPhase2Spec (env cinfo name h : BitVec 64)
    (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
    (slots : List LkEnvSlot) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) : Prop :=
  cap ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
  slots.length = cap.toNat ∧
  (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ lkEnvSlots es slots ⋆ R) m ∧
  match lkEnvFindInsertSlot slots (cap - 1#64) (h &&& (cap - 1#64)) cap cap cap.toNat with
  | none => Q (1#32, ()) m
  | some (dst, reusedTomb) =>
    let tombs' := if reusedTomb then tombs - 1#64 else tombs
    ∀ m0,
      (lkEnvFullMem env es cap len tombs' qi tl ver upEnv upGen ⋆ lkEnvSlots es slots ⋆ R) m0 →
      lkIncSpec (name, ()) m0
        (fun () m1 =>
          lkIncSpec (cinfo, ()) m1
            (fun () m2 =>
              ∃ R2 : Mem 64 → Prop,
                (lkEnvFullMem env es cap len tombs' qi tl ver upEnv upGen ⋆
                  lkEnvSlots es slots ⋆ R2) m2 ∧
                ∀ m3,
                  (lkEnvFullMem env es cap (len + 1#64) tombs' qi tl (ver + 1#64) upEnv upGen ⋆
                   lkEnvSlots es (slots.set dst.toNat ⟨name, h, cinfo, 1#64⟩) ⋆ R2) m3 →
                  Q (0#32, ()) m3)
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

@[expose] def lkEnvInsertSlotSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (env, name, h, cinfo, ()) m Q _ =>
    ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
      (slots : List LkEnvSlot) (R : Mem 64 → Prop),
      lkEnvInsertPhase2Spec env cinfo name h es cap len tombs qi tl ver upEnv upGen slots R m Q

@[expose] def lkEnvInsertSlotWrap (env cinfo name h : BitVec 64) (allowOw : BitVec 32)
    (es1 cap1 len1 tombs1 : BitVec 64) (qi1 tl1 : BitVec 32) (ver1 up1 gen1 : BitVec 64)
    (slots1 : List LkEnvSlot) (R1 : Mem 64 → Prop) (m1 : Mem 64) (Q : Post [i32]) : Prop :=
  if allowOw = 0#32 then
    lkEnvInsertPhase2Spec env cinfo name h es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1
      slots1 R1 m1 Q
  else
    (lkEnvFullMem env es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 ⋆
      lkEnvSlots es1 slots1 ⋆ R1) m1 ∧
    ∀ m2,
      (lkEnvFullMem env es1 cap1 len1 tombs1 (qi1 &&& 1#32) tl1 ver1 up1 gen1 ⋆
        lkEnvSlots es1 slots1 ⋆ R1) m2 →
      lkEnvInsertPhase2Spec env cinfo name h es1 cap1 len1 tombs1 (qi1 &&& 1#32) tl1 ver1 up1 gen1
        slots1 R1 m2 Q

@[expose] def lkEnvInsertAfterUpSpec (rt env cinfo name h : BitVec 64) (allowOw : BitVec 32)
    (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
    (slots : List LkEnvSlot) (R : Mem 64 → Prop) (m' : Mem 64) (Q : Post [i32]) : Prop :=
  if cap = 0#64 then
    lkEnvRehashSpec (rt, env, 16#64, ()) m'
      (fun (ok, ()) m1 =>
        if ok = 0#64 then Q (1#32, ()) m1
        else
          ∃ es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 slots1 R1,
            lkEnvInsertSlotWrap env cinfo name h allowOw es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1
              slots1 R1 m1 Q)
      (fun _ _ _ _ => False)
  else if (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true then
    let target := if cap.ule (len * 2#64) then cap <<< (1 : BitVec 64) else cap
    lkEnvRehashSpec (rt, env, target, ()) m'
      (fun (ok, ()) m1 =>
        if ok = 0#64 then Q (1#32, ()) m1
        else
          ∃ es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 slots1 R1,
            lkEnvInsertSlotWrap env cinfo name h allowOw es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1
              slots1 R1 m1 Q)
      (fun _ _ _ _ => False)
  else
    lkEnvInsertSlotWrap env cinfo name h allowOw es cap len tombs qi tl ver upEnv upGen slots R m' Q

@[expose] def lkEnvInsertAfterLocalSpec (rt env cinfo name h : BitVec 64) (allowOw : BitVec 32)
    (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
    (slots : List LkEnvSlot) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) : Prop :=
  if allowOw = 0#32 ∧ upEnv ≠ 0#64 then
    lkUpEnvFindSpec (0#64, upEnv, name, ()) m
      (fun (upRes, ()) m' =>
        if upRes ≠ 0#64 then Q (2#32, ()) m'
        else lkEnvInsertAfterUpSpec rt env cinfo name h allowOw es cap len tombs qi tl ver upEnv
          upGen slots R m' Q)
      (fun _ _ _ _ => False)
  else
    lkEnvInsertAfterUpSpec rt env cinfo name h allowOw es cap len tombs qi tl ver upEnv upGen
      slots R m Q

@[expose] def lkEnvInsertCoreSpec : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (rt, _pool, env, cinfo, allowOw, ()) m Q _ =>
    if cinfo = 0#64 ∨ isTaggedScalar cinfo = true then Q (3#32, ()) m
    else
      lkCinfoKindSpec (cinfo, ()) m
        (fun (k, ()) m0 =>
          if 7 < k.toNat then Q (3#32, ()) m0
          else
            lkCinfoCValFieldSpec 0 (cinfo, ()) m0
              (fun (name, ()) m1 =>
                if name = 0#64 then Q (3#32, ()) m1
                else
                  ∃ (qnm : LkName) (es cap len tombs : BitVec 64) (qi tl : BitVec 32)
                    (ver upEnv upGen : BitVec 64) (slots : List LkEnvSlot) (R : Mem 64 → Prop),
                    UpNameAt m1 name qnm ∧
                    (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                     (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R) m1 ∧
                    if cap ≠ 0#64 ∧ es ≠ 0#64 then
                      ∃ (kns : Nat → Option LkName),
                        (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
                        slots.length = cap.toNat ∧ LkEnvSlotsMeta m1 slots kns ∧
                        match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
                            (qnm.hash &&& (cap - 1#64)) cap.toNat with
                        | some j =>
                          if allowOw = 0#32 then Q (2#32, ()) m1
                          else
                            lkIncSpec (name, ()) m1
                              (fun () m2 =>
                                lkIncSpec (cinfo, ()) m2
                                  (fun () m3 =>
                                    (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                                     lkEnvSlots es slots ⋆ R) m3 ∧
                                    ∀ m4,
                                      (lkEnvFullMem env es cap len tombs (qi &&& 1#32) tl
                                        (ver + 1#64) upEnv upGen ⋆
                                       lkEnvSlots es (slots.set j ⟨name, qnm.hash, cinfo, 1#64⟩) ⋆
                                       R) m4 →
                                      lkDecCoreSpec (rt, (slots[j]!).name, ()) m4
                                        (fun _ m5 =>
                                          lkDecCoreSpec (rt, (slots[j]!).cinfo, ()) m5
                                            (fun _ m6 => Q (0#32, ()) m6) (fun _ _ _ _ => False))
                                        (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False)
                        | none =>
                          lkEnvInsertAfterLocalSpec rt env cinfo name qnm.hash allowOw
                            es cap len tombs qi tl ver upEnv upGen slots R m1 Q
                    else
                      lkEnvInsertAfterLocalSpec rt env cinfo name qnm.hash allowOw
                        es cap len tombs qi tl ver upEnv upGen slots R m1 Q)
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

end

private theorem lk_cinfo_name_spec_mono {xs : Tup Val [i64]} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkCinfoCValFieldSpec 0 xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCinfoCValFieldSpec 0 xs m Q2 X2 := by
  rcases xs with ⟨ci, ⟨⟩⟩
  rcases h with ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hq⟩
  exact ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, himp _ _ hq⟩

private theorem lk_up_env_find_spec_mono {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkUpEnvFindSpec xs m Q1 X1) (himp : ∀ r, Q1 r m → Q2 r m) :
    lkUpEnvFindSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, kenv, name, ⟨⟩⟩
  dsimp only [lkUpEnvFindSpec] at h ⊢
  by_cases hbad : kenv = 0#64 ∨ isTaggedScalar kenv = true ∨ name = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨uenv, nm, hUe, hNm, hdl, hMode, hq⟩
    exact ⟨uenv, nm, hUe, hNm, hdl, hMode, himp _ hq⟩

private theorem lk_env_rehash_spec_mono {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkEnvRehashSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkEnvRehashSpec xs m Q2 X2 := by
  rcases xs with ⟨mh, env, nc, ⟨⟩⟩
  rcases h with ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
  refine ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
  by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
      0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩
  · rw [ite_eq_right hbad] at hbr ⊢
    rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
    exact ⟨regs, live, oldSlots, oldAlloc, hOk, hm,
      fun m1 hoom hm1 => himp _ _ (hOom m1 hoom hm1),
      fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 =>
        himp _ _ (hPost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1)⟩

private theorem lk_inc_spec_mono' {xs : Tup Val [i64]} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkIncSpec xs m Q1 X1) (himp : ∀ m', Q1 () m' → Q2 () m') :
    lkIncSpec xs m Q2 X2 := by
  rcases xs with ⟨o, ⟨⟩⟩
  dsimp only [lkIncSpec] at h ⊢
  by_cases hbad : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨hdr, R, hm, hq⟩
    exact ⟨hdr, R, hm, fun m' hm' => himp _ (hq m' hm')⟩

public section

theorem lk_env_insert_slot_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkEnvInsertSlotSpec xs m Q X → Func.wp Γ lk_env_insert_slot.body xs m Q X := by
  dsimp [lk_env_insert_slot]; rintro ⟨env, name, h, cinfo, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_insert_slot_body
  rcases hspec with ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, slots, R,
    hc0, hpow, hclt, hslen, hm, hIns⟩
  let mask := cap - 1#64
  have hmUnf := hm; unfold lkEnvFullMem lkEnvStructMem at hmUnf
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64, i64, i64])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
      (fun s => if s.2.2.2 = cap then cap.toNat - s.2.2.1.toNat + 1 else 0)
      (fun s => s.1.toNat < cap.toNat ∧
        (s.2.1 = cap ∨ s.2.1.toNat < cap.toNat) ∧ s.2.2.1.toNat ≤ cap.toNat ∧
        (if s.2.2.2 = cap then
          lkEnvFindInsertSlot slots mask s.1 cap s.2.1 (cap.toNat - s.2.2.1.toNat) =
            lkEnvFindInsertSlot slots mask (h &&& mask) cap cap cap.toNat
        else s.2.2.2.toNat < cap.toNat ∧
          lkEnvFindInsertSlot slots mask (h &&& mask) cap cap cap.toNat =
            some (s.2.2.2, decide (s.2.2.2 = s.2.1))))
      (fun _ => Eq m) emp
      (fun _L hL => hL (h &&& mask, cap, 0#64, cap) m
        ⟨bv64_and_mask_lt hc0 hpow, Or.inl rfl, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
      fun _L ⟨idx, ft, step, dst⟩ m1 ⟨hilt, hftOk, hsle, hpr⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1
    dsimp only [Blocks.get] at hilt hftOk hsle hpr ⊢
    by_cases hcont : step.toNat < cap.toNat ∧ dst = cap
    · rcases hcont with ⟨hslt, hdst⟩
      rw [ite_eq_left hdst] at hpr
      have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
      have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
      have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hm32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := bv64_mul32_eq idx (by omega)
      have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
      have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
          (lkEnvSlots es (slots.take idx.toNat) ⋆
           lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32)) (slots.drop (idx.toNat + 1)) ⋆
           lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R)) m := by
        rw [hm32]; rw [hsp] at hm; framecalc using hm
      unfold LkEnvSlot.atPtr at hmSlot
      rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindInsertSlot
      rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
      by_cases hst0 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 0#64
      · rw [ite_eq_left hst0] at hpr
        by_cases hftLt : ft.toNat < cap.toNat
        · have hultFt : ft.ult cap = true := by simp [BitVec.ult, hftLt]
          have hftNe : ft ≠ cap := fun he => by subst he; omega
          rw [ite_eq_left hftLt] at hpr
          have hnext := ih (idx, ft, step, ft) m (by simp [hdst, hftNe])
            ⟨hilt, hftOk, hsle, by rw [ite_eq_right hftNe]; exact ⟨hftLt, by simpa using hpr.symm⟩⟩
            (by rw [sep_emp])
          clear ih; sym => fsteps
        · have hultFt : ft.ult cap = false := by simp [BitVec.ult, hftLt]
          have hftEq : ft = cap := by rcases hftOk with h1 | h2; exact h1; omega
          have hidxNe : idx ≠ cap := fun he => by subst he; omega
          have hidxNeFt : idx ≠ ft := by rw [hftEq]; exact hidxNe
          rw [ite_eq_right hftLt] at hpr
          have hnext := ih (idx, ft, step, idx) m (by simp [hdst, hidxNe])
            ⟨hilt, hftOk, hsle,
             by rw [ite_eq_right hidxNe]; exact ⟨hilt, by simp [hidxNeFt, hpr.symm]⟩⟩
            (by rw [sep_emp])
          clear ih; sym => fsteps
      · rw [ite_eq_right hst0] at hpr
        by_cases hst2 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 2#64 ∧ ft = cap
        · rw [ite_eq_left hst2] at hpr
          have h2eq := hst2.1; have hfteq := hst2.2
          have hnext := ih ((idx + 1#64) &&& mask, idx, step + 1#64, dst) m
            (by simp [hdst, hs1]; omega)
            ⟨bv64_and_mask_lt hc0 hpow, Or.inr hilt, by dsimp only; rw [hs1]; omega,
             by rw [ite_eq_left hdst]; dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
          clear ih; sym => fsteps
        · rw [ite_eq_right hst2] at hpr
          have hnext := ih ((idx + 1#64) &&& mask, ft, step + 1#64, dst) m
            (by simp [hdst, hs1]; omega)
            ⟨bv64_and_mask_lt hc0 hpow, hftOk, by dsimp only; rw [hs1]; omega,
             by rw [ite_eq_left hdst]; dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
          clear ih
          by_cases h2eq : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 2#64
          · have hftne : ft ≠ cap := fun hf => hst2 ⟨h2eq, hf⟩
            sym => fsteps
          · sym => fsteps
    · have hWrite : ∀ (dst' : BitVec 64), dst'.toNat < cap.toNat →
          lkEnvFindInsertSlot slots mask (h &&& mask) cap cap cap.toNat =
            some (dst', decide (dst' = ft)) →
          ∀ m2,
            (lkEnvFullMem env es cap len
              (if dst' = ft then tombs - 1#64 else tombs) qi tl ver upEnv upGen ⋆
              lkEnvSlots es slots ⋆ R) m2 →
            lkIncSpec (name, ()) m2
              (fun () m3 =>
                lkIncSpec (cinfo, ()) m3
                  (fun () m4 =>
                    ∃ R2 : Mem 64 → Prop,
                      (lkEnvFullMem env es cap len
                        (if dst' = ft then tombs - 1#64 else tombs) qi tl ver upEnv upGen ⋆
                        lkEnvSlots es slots ⋆ R2) m4 ∧
                      ∀ m5,
                        (lkEnvFullMem env es cap (len + 1#64)
                          (if dst' = ft then tombs - 1#64 else tombs) qi tl (ver + 1#64)
                          upEnv upGen ⋆
                         lkEnvSlots es (slots.set dst'.toNat ⟨name, h, cinfo, 1#64⟩) ⋆ R2) m5 →
                        Q (0#32, ()) m5)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False) := by
        intro dst' _ hres m2 hm2
        rw [hres] at hIns; dsimp only at hIns
        by_cases hrt : dst' = ft
        · simp only [hrt, decide_true, ↓reduceIte] at hIns hm2 ⊢; exact hIns m2 hm2
        · simp only [hrt, decide_false, Bool.false_eq_true, ↓reduceIte] at hIns hm2 ⊢
          exact hIns m2 hm2
      by_cases hdc : dst = cap
      · have hslt : ¬ step.toNat < cap.toNat := fun hlt => hcont ⟨hlt, hdc⟩
        have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        rw [ite_eq_left hdc] at hpr
        have hz : cap.toNat - step.toNat = 0 := by omega
        rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindInsertSlot
        by_cases hftLt : ft.toNat < cap.toNat
        · have hule : cap.ule ft = false := by simp [BitVec.ule]; omega
          rw [ite_eq_left hftLt] at hpr
          have hinc := hWrite ft hftLt (by simpa using hpr.symm)
          clear ih hm
          sym => fsteps; ftactic =>
            rename_i m2 hm2
            have hinc1 := hinc m2 (by
              simp only [↓reduceIte]; unfold lkEnvFullMem lkEnvStructMem; framecalc using hm2)
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            refine lk_inc_spec_mono' hinc1 fun m3 hinc2 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lk_inc_spec_mono' hinc2 fun m4 ⟨R2, hm4, hPost⟩ => ?_
              have hfm32 : ft * 32#64 = BitVec.ofNat 64 (ft.toNat * 32) :=
                bv64_mul32_eq ft (by omega)
              have hspF := lkEnvSlots_split es slots ft.toNat (by omega)
              have hm4F : ((slots[ft.toNat]'(by omega)).atPtr (es + ft * 32#64) ⋆
                  lkEnvFullMem env es cap len (tombs - 1#64) qi tl ver upEnv upGen ⋆
                  (lkEnvSlots es (slots.take ft.toNat) ⋆
                   lkEnvSlots (es + BitVec.ofNat 64 ((ft.toNat + 1) * 32))
                     (slots.drop (ft.toNat + 1)) ⋆ R2)) m4 := by
                simp only [↓reduceIte] at hm4; rw [hfm32]; rw [hspF] at hm4; framecalc using hm4
              unfold LkEnvSlot.atPtr lkEnvFullMem lkEnvStructMem at hm4F
              clear hm4 hmUnf
              sym => fsteps; tactic =>
                rename_i m5 hm5
                simp only [↓reduceIte]; rw [lkEnvSlots_set es slots ft.toNat (by omega)]
                unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr
                rw [← hfm32]; framecalc using hm5
        · have hftEq : ft = cap := by rcases hftOk with h1 | h2; exact h1; omega
          have hule : cap.ule ft = true := by rw [hftEq]; simp [BitVec.ule]
          rw [ite_eq_right hftLt] at hpr; rw [← hpr] at hIns; dsimp only at hIns
          clear ih; sym => fsteps
      · rw [ite_eq_right hdc] at hpr
        rcases hpr with ⟨hdlt, hres⟩
        have hinc := hWrite dst hdlt hres
        by_cases hslt : step.toNat < cap.toNat
        · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
          by_cases hrt : dst = ft
          · clear ih hm
            sym => fsteps; ftactic =>
              rename_i m2 hm2
              have hinc1 := hinc m2 (by
                rw [ite_eq_left hrt]; unfold lkEnvFullMem lkEnvStructMem; framecalc using hm2)
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lk_inc_spec_mono' hinc1 fun m3 hinc2 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                refine lk_inc_spec_mono' hinc2 fun m4 ⟨R2, hm4, hPost⟩ => ?_
                have hdm32 : dst * 32#64 = BitVec.ofNat 64 (dst.toNat * 32) :=
                  bv64_mul32_eq dst (by omega)
                have hspD := lkEnvSlots_split es slots dst.toNat (by omega)
                have hm4D : ((slots[dst.toNat]'(by omega)).atPtr (es + dst * 32#64) ⋆
                    lkEnvFullMem env es cap len (tombs - 1#64) qi tl ver upEnv upGen ⋆
                    (lkEnvSlots es (slots.take dst.toNat) ⋆
                     lkEnvSlots (es + BitVec.ofNat 64 ((dst.toNat + 1) * 32))
                       (slots.drop (dst.toNat + 1)) ⋆ R2)) m4 := by
                  rw [ite_eq_left hrt] at hm4; rw [hdm32]; rw [hspD] at hm4; framecalc using hm4
                unfold LkEnvSlot.atPtr lkEnvFullMem lkEnvStructMem at hm4D
                clear hm4 hmUnf
                sym => fsteps; tactic =>
                  rename_i m5 hm5
                  rw [ite_eq_left hrt, lkEnvSlots_set es slots dst.toNat (by omega)]
                  unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr
                  rw [← hdm32]; framecalc using hm5
          · have hinc1 := hinc m (by rw [ite_eq_right hrt]; exact hm)
            clear ih hm hmUnf
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lk_inc_spec_mono' hinc1 fun m3 hinc2 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                refine lk_inc_spec_mono' hinc2 fun m4 ⟨R2, hm4, hPost⟩ => ?_
                have hdm32 : dst * 32#64 = BitVec.ofNat 64 (dst.toNat * 32) :=
                  bv64_mul32_eq dst (by omega)
                have hspD := lkEnvSlots_split es slots dst.toNat (by omega)
                have hm4D : ((slots[dst.toNat]'(by omega)).atPtr (es + dst * 32#64) ⋆
                    lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                    (lkEnvSlots es (slots.take dst.toNat) ⋆
                     lkEnvSlots (es + BitVec.ofNat 64 ((dst.toNat + 1) * 32))
                       (slots.drop (dst.toNat + 1)) ⋆ R2)) m4 := by
                  rw [ite_eq_right hrt] at hm4; rw [hdm32]; rw [hspD] at hm4; framecalc using hm4
                unfold LkEnvSlot.atPtr lkEnvFullMem lkEnvStructMem at hm4D
                clear hm4
                sym => fsteps; tactic =>
                  rename_i m5 hm5
                  rw [ite_eq_right hrt, lkEnvSlots_set es slots dst.toNat (by omega)]
                  unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr
                  rw [← hdm32]; framecalc using hm5
        · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
          by_cases hrt : dst = ft
          · clear ih hm
            sym => fsteps; ftactic =>
              rename_i m2 hm2
              have hinc1 := hinc m2 (by
                rw [ite_eq_left hrt]; unfold lkEnvFullMem lkEnvStructMem; framecalc using hm2)
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lk_inc_spec_mono' hinc1 fun m3 hinc2 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                refine lk_inc_spec_mono' hinc2 fun m4 ⟨R2, hm4, hPost⟩ => ?_
                have hdm32 : dst * 32#64 = BitVec.ofNat 64 (dst.toNat * 32) :=
                  bv64_mul32_eq dst (by omega)
                have hspD := lkEnvSlots_split es slots dst.toNat (by omega)
                have hm4D : ((slots[dst.toNat]'(by omega)).atPtr (es + dst * 32#64) ⋆
                    lkEnvFullMem env es cap len (tombs - 1#64) qi tl ver upEnv upGen ⋆
                    (lkEnvSlots es (slots.take dst.toNat) ⋆
                     lkEnvSlots (es + BitVec.ofNat 64 ((dst.toNat + 1) * 32))
                       (slots.drop (dst.toNat + 1)) ⋆ R2)) m4 := by
                  rw [ite_eq_left hrt] at hm4; rw [hdm32]; rw [hspD] at hm4; framecalc using hm4
                unfold LkEnvSlot.atPtr lkEnvFullMem lkEnvStructMem at hm4D
                clear hm4 hmUnf
                sym => fsteps; tactic =>
                  rename_i m5 hm5
                  rw [ite_eq_left hrt, lkEnvSlots_set es slots dst.toNat (by omega)]
                  unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr
                  rw [← hdm32]; framecalc using hm5
          · have hinc1 := hinc m (by rw [ite_eq_right hrt]; exact hm)
            clear ih hm hmUnf
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lk_inc_spec_mono' hinc1 fun m3 hinc2 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                refine lk_inc_spec_mono' hinc2 fun m4 ⟨R2, hm4, hPost⟩ => ?_
                have hdm32 : dst * 32#64 = BitVec.ofNat 64 (dst.toNat * 32) :=
                  bv64_mul32_eq dst (by omega)
                have hspD := lkEnvSlots_split es slots dst.toNat (by omega)
                have hm4D : ((slots[dst.toNat]'(by omega)).atPtr (es + dst * 32#64) ⋆
                    lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                    (lkEnvSlots es (slots.take dst.toNat) ⋆
                     lkEnvSlots (es + BitVec.ofNat 64 ((dst.toNat + 1) * 32))
                       (slots.drop (dst.toNat + 1)) ⋆ R2)) m4 := by
                  rw [ite_eq_right hrt] at hm4; rw [hdm32]; rw [hspD] at hm4; framecalc using hm4
                unfold LkEnvSlot.atPtr lkEnvFullMem lkEnvStructMem at hm4D
                clear hm4
                sym => fsteps; tactic =>
                  rename_i m5 hm5
                  rw [ite_eq_right hrt, lkEnvSlots_set es slots dst.toNat (by omega)]
                  unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr
                  rw [← hdm32]; framecalc using hm5

theorem lk_env_insert_core_wp (Γ : Env)
    (hKind : Γ.Has "lk_cinfo_kind" lkCinfoKindSpec)
    (hName : Γ.Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0))
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hUp : Γ.Has "lk_up_env_find" lkUpEnvFindSpec)
    (hRehash : Γ.Has "lk_env_rehash" lkEnvRehashSpec)
    (hSlot : Γ.Has "lk_env_insert_slot" lkEnvInsertSlotSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkEnvInsertCoreSpec xs m Q X → Func.wp Γ lk_env_insert_core.body xs m Q X := by
  dsimp [lk_env_insert_core]; rintro ⟨rt, pool, env, cinfo, allowOw, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_insert_core_body; dsimp only [lkEnvInsertCoreSpec] at hspec
  by_cases hbad : cinfo = 0#64 ∨ isTaggedScalar cinfo = true
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne' cinfo).mp hsc
      by_cases h0 : cinfo = 0#64
      · subst h0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨hci0, hsc_ne⟩ := not_or.mp hbad
    have hand0 := (isTaggedScalar_false_iff_and1_eq' cinfo).mp (Bool.eq_false_iff.mpr hsc_ne)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hKind; dsimp only [vals, Arg.val]
      refine lkCinfoKindSpec_mono hspec fun ⟨k, ⟨⟩⟩ m0 hbr0 => ?_
      by_cases hgt : 7 < k.toNat
      · rw [ite_eq_left hgt] at hbr0
        have hult : (7#32 : BitVec 32).ult k = true := by simp [BitVec.ult, hgt]
        sym => fsteps
      · rw [ite_eq_right hgt] at hbr0
        have hult : (7#32 : BitVec 32).ult k = false := by simp [BitVec.ult, hgt]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hName; dsimp only [vals, Arg.val]
          refine lk_cinfo_name_spec_mono hbr0 fun ⟨name, ⟨⟩⟩ m1 hbr1 => ?_
          by_cases hn0 : name = 0#64
          · rw [ite_eq_left hn0] at hbr1; subst hn0; sym => fsteps
          · rw [ite_eq_right hn0] at hbr1
            rcases hbr1 with ⟨qnm, es, cap, len, tombs, qi, tl, ver, upEnv, upGen, slots, R,
              hQnm, hm1, hBody⟩
            let h0 := qnm.hash
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
              refine lkNameHashSpec_of_upName hQnm ?_
              have hm1Cap : (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆
                  (cell64 (env + 16#64) len ⋆ cell64 (env + 24#64) tombs ⋆
                   cell (t := i32) (env + 32#64) qi ⋆ cell (t := i32) (env + 36#64) tl ⋆
                   cell64 (env + 40#64) ver ⋆ cell64 (env + 48#64) upEnv ⋆
                   cell64 (env + 56#64) upGen ⋆
                   (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R)) m1 := by
                unfold lkEnvFullMem lkEnvStructMem at hm1; framecalc using hm1
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
                have hAfterLocal :
                    lkEnvInsertAfterLocalSpec rt env cinfo name h0 allowOw
                      es cap len tombs qi tl ver upEnv upGen slots R m1 Q →
                    (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                      (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R) m1 →
                    _J1 () m1 := by
                  intro hAL hm1'
                  clear hm1 hm1Cap hKind hName hHash hEq hInc hDec hQnm hBody
                  apply hJ1
                  unfold lkEnvInsertAfterLocalSpec at hAL
                  sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only [Blocks.get] at hJ2
                    have hAfterUp : ∀ m2,
                        (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                          (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R) m2 →
                        lkEnvInsertAfterUpSpec rt env cinfo name h0 allowOw es cap len tombs qi tl
                          ver upEnv upGen slots R m2 Q →
                        _J2 () m2 := by
                      intro m2 hm2 hAU
                      clear hm1' hUp hAL hJ1
                      apply hJ2
                      unfold lkEnvInsertAfterUpSpec at hAU
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; dsimp only [Blocks.get] at hJ3
                        have hCallSlot : ∀ m3,
                            (∃ es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 slots1 R1,
                              lkEnvInsertSlotWrap env cinfo name h0 allowOw es1 cap1 len1 tombs1
                                qi1 tl1 ver1 up1 gen1 slots1 R1 m3 Q) →
                            _J3 () m3 := by
                          intro m3 ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1,
                            R1, hSp⟩
                          apply hJ3
                          unfold lkEnvInsertSlotWrap at hSp
                          by_cases hao : allowOw = 0#32
                          · rw [ite_eq_left hao] at hSp; subst hao
                            sym => fsteps; ftactic =>
                              apply wp_call_of_spec; apply hSlot
                              exact ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1,
                                R1, hSp⟩
                          · rw [ite_eq_right hao] at hSp
                            rcases hSp with ⟨hm3S, hk4⟩
                            unfold lkEnvFullMem lkEnvStructMem at hm3S
                            sym => fsteps; ftactic =>
                              rename_i m4 hm4
                              have hSp4 := hk4 m4 (by
                                unfold lkEnvFullMem lkEnvStructMem; framecalc using hm4)
                              apply wp_call_of_spec; apply hSlot
                              exact ⟨es1, cap1, len1, tombs1, qi1 &&& 1#32, tl1, ver1, up1, gen1,
                                slots1, R1, hSp4⟩
                        by_cases hc0 : cap = 0#64
                        · rw [ite_eq_left hc0] at hAU; subst hc0
                          clear hm2 hJ2
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
                            refine lk_env_rehash_spec_mono hAU fun ⟨ok, ⟨⟩⟩ m3 hok => ?_
                            dsimp only at hok
                            by_cases h0ok : ok = 0#64
                            · rw [ite_eq_left h0ok] at hok; subst h0ok; sym => fsteps
                            · rw [ite_eq_right h0ok] at hok
                              have hgo := hCallSlot m3 hok; clear hCallSlot hJ3; sym => fsteps
                        · rw [ite_eq_right hc0] at hAU
                          have hm2LT : (cell64 (env + 16#64) len ⋆ cell64 (env + 24#64) tombs ⋆
                              (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆
                               cell (t := i32) (env + 32#64) qi ⋆
                               cell (t := i32) (env + 36#64) tl ⋆
                               cell64 (env + 40#64) ver ⋆ cell64 (env + 48#64) upEnv ⋆
                               cell64 (env + 56#64) upGen ⋆
                               (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆
                               R)) m2 := by
                            unfold lkEnvFullMem lkEnvStructMem at hm2; framecalc using hm2
                          clear hm2 hJ2
                          by_cases hload : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true
                          · rw [ite_eq_left hload] at hAU; dsimp only at hAU
                            by_cases hgrow : cap.ule (len * 2#64) = true
                            · rw [ite_eq_left hgrow] at hAU
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
                                refine lk_env_rehash_spec_mono hAU fun ⟨ok, ⟨⟩⟩ m3 hok => ?_
                                dsimp only at hok
                                by_cases h0ok : ok = 0#64
                                · rw [ite_eq_left h0ok] at hok; subst h0ok; sym => fsteps
                                · rw [ite_eq_right h0ok] at hok
                                  have hgo := hCallSlot m3 hok; clear hCallSlot hJ3; sym => fsteps
                            · have hgrowF : cap.ule (len * 2#64) = false :=
                                Bool.eq_false_iff.mpr hgrow
                              rw [ite_eq_right hgrow] at hAU
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
                                refine lk_env_rehash_spec_mono hAU fun ⟨ok, ⟨⟩⟩ m3 hok => ?_
                                dsimp only at hok
                                by_cases h0ok : ok = 0#64
                                · rw [ite_eq_left h0ok] at hok; subst h0ok; sym => fsteps
                                · rw [ite_eq_right h0ok] at hok
                                  have hgo := hCallSlot m3 hok; clear hCallSlot hJ3; sym => fsteps
                          · have hloadF : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = false :=
                              Bool.eq_false_iff.mpr hload
                            rw [ite_eq_right hload] at hAU
                            have hgo := hCallSlot m2
                              ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, slots, R, hAU⟩
                            clear hCallSlot hJ3; sym => fsteps
                    have hmUp : (cell64 (env + 48#64) upEnv ⋆
                        (lkEnvStructMem env es cap len tombs qi tl ⋆ cell64 (env + 40#64) ver ⋆
                         cell64 (env + 56#64) upGen ⋆
                         (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆
                         R)) m1 := by
                      unfold lkEnvFullMem at hm1'; framecalc using hm1'
                    by_cases hup : allowOw = 0#32 ∧ upEnv ≠ 0#64
                    · rw [ite_eq_left hup] at hAL
                      have ha0 := hup.1; have hu0 := hup.2
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hUp; dsimp only [vals, Arg.val]
                        refine lk_up_env_find_spec_mono hAL fun ⟨upRes, ⟨⟩⟩ hbr2 => ?_
                        dsimp only at hbr2
                        by_cases hur : upRes = 0#64
                        · subst hur; simp only [not_true_eq_false, ↓reduceIte] at hbr2
                          have hgo := hAfterUp m1 hm1' hbr2; clear hAfterUp hJ2; sym => fsteps
                        · rw [ite_eq_left hur] at hbr2; sym => fsteps
                    · rw [ite_eq_right hup] at hAL
                      have hgo := hAfterUp m1 hm1' hAL
                      clear hAfterUp hJ2 hm1'
                      by_cases ha0 : allowOw = 0#32
                      · have hu0 : upEnv = 0#64 :=
                          Classical.byContradiction fun hne => hup ⟨ha0, hne⟩
                        subst ha0 hu0; sym => fsteps
                      · sym => fsteps
                by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
                · rw [ite_eq_left hloc] at hm1 hBody
                  have hcap0 := hloc.1; have hes0 := hloc.2
                  rcases hBody with ⟨kns, hpow, hclt, hslen, hMeta, hRes⟩
                  let mask0 := cap - 1#64
                  sym => fsteps_nogrp; ftactic =>
                    clear hm1Cap hKind hName hHash hUp hRehash hSlot
                    rintro ⟨_Jbr, ⟨⟩⟩ ⟨hJbr, _⟩; dsimp only [Blocks.get] at hJbr
                    have hBreak : ∀ a b,
                        lkEnvInsertAfterLocalSpec rt env cinfo name h0 allowOw
                          es cap len tombs qi tl ver upEnv upGen slots R m1 Q →
                        _Jbr (a, b, ()) m1 :=
                      fun a b hAL => hJbr (a, b, ()) m1
                        (hAfterLocal hAL (by rw [ite_eq_left hloc]; exact hm1))
                    clear hAfterLocal hJ1 hJbr
                    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                      (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
                      (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
                        lkEnvFindSlot slots kns h0 qnm mask0 s.1 (cap.toNat - s.2.toNat) =
                          lkEnvFindSlot slots kns h0 qnm mask0 (h0 &&& mask0) cap.toNat)
                      (fun _ => Eq m1) emp
                      (fun _L hL => by
                        dsimp only [wp, vals, Arg.val]
                        exact hL (h0 &&& mask0, 0#64) m1
                          ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
                      fun _L ⟨idx0, step0⟩ m2 ⟨hilt, hsle, hpr⟩ hm2 ih => ?_
                    rw [sep_emp] at hm2; subst hm2
                    dsimp only [Blocks.get] at hilt hsle hpr ⊢
                    by_cases hslt : step0.toNat < cap.toNat
                    · have hult : step0.ult cap = true := by simp [BitVec.ult, hslt]
                      have hrem : cap.toNat - step0.toNat =
                          (cap.toNat - (step0.toNat + 1)) + 1 := by omega
                      have hs1 : (step0 + 1#64).toNat = step0.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hm32 : idx0 * 32#64 = BitVec.ofNat 64 (idx0.toNat * 32) :=
                        bv64_mul32_eq idx0 (by omega)
                      have hsp := lkEnvSlots_split es slots idx0.toNat (by omega)
                      have hmSlot : ((slots[idx0.toNat]'(by omega)).atPtr (es + idx0 * 32#64) ⋆
                          (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                           lkEnvSlots es (slots.take idx0.toNat) ⋆
                           lkEnvSlots (es + BitVec.ofNat 64 ((idx0.toNat + 1) * 32))
                             (slots.drop (idx0.toNat + 1)) ⋆ R)) m1 := by
                        rw [hm32]; rw [hsp] at hm1; framecalc using hm1
                      unfold LkEnvSlot.atPtr at hmSlot
                      rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
                      rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
                      generalize hcurEq : (slots[idx0.toNat]'(by omega)) = curS at hmSlot hpr
                      by_cases hst0 : (curS.state &&& 3#64) = 0#64
                      · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes
                        have hgo := hBreak idx0 step0 hRes
                        clear ih hBreak hm1; sym => fsteps
                      · rw [ite_eq_right hst0] at hpr
                        clear hm1
                        sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_Jif, ⟨⟩⟩ ⟨hJif, _⟩; dsimp only [Blocks.get] at hJif
                          have hCont :
                              lkEnvFindSlot slots kns h0 qnm mask0 ((idx0 + 1#64) &&& mask0)
                                (cap.toNat - (step0.toNat + 1)) =
                              lkEnvFindSlot slots kns h0 qnm mask0 (h0 &&& mask0) cap.toNat →
                              _Jif () m1 := by
                            intro hpr'
                            apply hJif
                            have hnext := ih ((idx0 + 1#64) &&& mask0, step0 + 1#64) m1
                              (by dsimp only; rw [hs1]; omega)
                              ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                               by dsimp only; rw [hs1]; exact hpr'⟩ (by rw [sep_emp])
                            clear ih hJif hBreak hmSlot; sym => fsteps
                          by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
                          · rcases hst1 with ⟨hs1eq, hheq⟩
                            obtain ⟨knm, hknSome, _, hKnAt⟩ :=
                              hMeta idx0.toNat (by omega) (hcurEq.symm ▸ hs1eq)
                            rw [hcurEq] at hKnAt
                            sym => fsteps_nogrp; ftactic =>
                              rintro ⟨_Jeq, ⟨⟩⟩ ⟨hJeq, _⟩; dsimp only [Blocks.get] at hJeq
                              have hFound : knm = qnm → _Jeq (1#32, ()) m1 := by
                                intro hnmEq; subst hnmEq
                                apply hJeq; dsimp only [vals, Arg.val]
                                rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                                simp only [List.getElem!_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by omega : idx0.toNat < slots.length),
                                  Option.getD_some, hcurEq] at hRes
                                by_cases hao : allowOw = 0#32
                                · rw [ite_eq_left hao] at hRes; subst hao
                                  clear ih hCont hJif hBreak hJeq hmSlot; sym => fsteps
                                · rw [ite_eq_right hao] at hRes
                                  clear ih hCont hJif hBreak hJeq hmSlot
                                  sym => fsteps; ftactic =>
                                    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                                    refine lk_inc_spec_mono' hRes fun m3 hinc2 => ?_
                                    sym => fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                                      refine lk_inc_spec_mono' hinc2 fun m4 ⟨hm4, hPost⟩ => ?_
                                      have hm4S : (curS.atPtr (es + idx0 * 32#64) ⋆
                                          cell (t := i32) (env + 32#64) qi ⋆
                                          cell64 (env + 40#64) ver ⋆
                                          (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆
                                           cell64 (env + 16#64) len ⋆ cell64 (env + 24#64) tombs ⋆
                                           cell (t := i32) (env + 36#64) tl ⋆
                                           cell64 (env + 48#64) upEnv ⋆
                                           cell64 (env + 56#64) upGen ⋆
                                           lkEnvSlots es (slots.take idx0.toNat) ⋆
                                           lkEnvSlots (es + BitVec.ofNat 64 ((idx0.toNat + 1) * 32))
                                             (slots.drop (idx0.toNat + 1)) ⋆ R)) m4 := by
                                        rw [hm32]; rw [hsp] at hm4; rw [hcurEq] at hm4
                                        unfold lkEnvFullMem lkEnvStructMem at hm4
                                        framecalc using hm4
                                      unfold LkEnvSlot.atPtr at hm4S
                                      clear hm4
                                      sym => fsteps; ftactic =>
                                        rename_i m5 hm5
                                        have hdec1 := hPost m5 (by
                                          rw [lkEnvSlots_set es slots idx0.toNat (by omega)]
                                          unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr
                                          rw [← hm32]; framecalc using hm5)
                                        apply wp_call_of_spec; apply hDec
                                        dsimp only [vals, Arg.val]
                                        refine lkDecCoreSpec_mono_env hdec1 fun _ m6 hdec2 => ?_
                                        sym => fsteps_nogrp; ftactic =>
                                          apply wp_call_of_spec; apply hDec
                                          dsimp only [vals, Arg.val]
                                          refine lkDecCoreSpec_mono_env hdec2 fun _ m7 hq => ?_
                                          exact hq
                              by_cases hptrEq : curS.name = name
                              · have hgo := hFound (upNameAt_det (hptrEq ▸ hKnAt) hQnm)
                                clear hFound hJeq hCont hJif ih hBreak hmSlot; sym => fsteps
                              · sym => fsteps; ftactic =>
                                  apply wp_call_of_spec; apply hEq
                                  dsimp only [vals, Arg.val, lkNameEqSpec]
                                  refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
                                  by_cases hnmEq : knm = qnm
                                  · rw [ite_eq_left hnmEq]
                                    have hgo := hFound hnmEq
                                    clear hFound hJeq hCont hJif ih hBreak hmSlot; sym => fsteps
                                  · rw [ite_eq_right hnmEq]
                                    have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                                        kns idx0.toNat = some qnm) := by
                                      rintro ⟨_, _, hs⟩; rw [hknSome] at hs
                                      exact hnmEq (Option.some.inj hs)
                                    rw [ite_eq_right hneS] at hpr
                                    have hgo : _Jeq (0#32, ()) m1 := by
                                      apply hJeq; dsimp only [vals, Arg.val]
                                      have hc := hCont hpr
                                      clear hCont hJif hFound hJeq ih hBreak hmSlot; sym => fsteps
                                    clear hFound hJeq hCont hJif ih hBreak hmSlot; sym => fsteps
                          · have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                                kns idx0.toNat = some qnm) := fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
                            rw [ite_eq_right hneS] at hpr
                            have hc := hCont hpr
                            clear hCont hJif ih hBreak
                            by_cases hs1eq : (curS.state &&& 3#64) = 1#64
                            · have hhn : curS.hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩
                              sym => fsteps
                            · sym => fsteps
                    · have hult : step0.ult cap = false := by simp [BitVec.ult, hslt]
                      have hz : cap.toNat - step0.toNat = 0 := by omega
                      rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
                      rw [← hpr] at hRes; dsimp only at hRes
                      have hgo := hBreak idx0 step0 hRes
                      clear ih hBreak hm1; sym => fsteps
                · rw [ite_eq_right hloc] at hm1 hBody
                  have hgo := hAfterLocal hBody (by rw [ite_eq_right hloc]; exact hm1)
                  clear hAfterLocal hJ1 hm1
                  by_cases hc0 : cap = 0#64
                  · subst hc0; sym => fsteps
                  · have hes0 : es = 0#64 :=
                      Classical.byContradiction fun hne => hloc ⟨hc0, hne⟩
                    subst hes0; sym => fsteps

theorem lk_env_add_const_wp (Γ : Env)
    (hCore : Γ.Has "lk_env_insert_core" lkEnvInsertCoreSpec) :
    ∀ xs m Q X, (fun (rt, pool, env, ci, ()) m Q X =>
      lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q X) xs m Q X →
      Func.wp Γ lk_env_add_const.body xs m Q X := by
  dsimp [lk_env_add_const]; rintro ⟨rt, pool, env, ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_add_const_body
  apply wp_call_of_spec; apply hCore; exact hspec

theorem lk_env_set_const_wp (Γ : Env)
    (hCore : Γ.Has "lk_env_insert_core" lkEnvInsertCoreSpec) :
    ∀ xs m Q X, (fun (rt, pool, env, ci, ()) m Q X =>
      lkEnvInsertCoreSpec (rt, pool, env, ci, 1#32, ()) m Q X) xs m Q X →
      Func.wp Γ lk_env_set_const.body xs m Q X := by
  dsimp [lk_env_set_const]; rintro ⟨rt, pool, env, ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_set_const_body
  apply wp_call_of_spec; apply hCore; exact hspec

end

end LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
