/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Exact-`sfMapSlotRc` `lk_expr_map_rehash` & `lk_expr_map_insert` WPs
(`SingleFile/UnivTcCicUnifiedWpMapRc`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) exact refcount-multiset-preserving
FrameCalc WPs for the REAL compiled `lk_expr_map_rehash.body` and `lk_expr_map_insert.body`
(from the same 801-fn `sfLowerCompiledMod` — ZERO mocks, ZERO externs!):

1. **`lkExprMapRehashRcSpec` & `lk_expr_map_rehash_rc_wp`**: strengthens `lkExprMapRehashSpec`
   under `SfMapState01 es` with exact refcount-bag conservation
   `∀ q, sfMapSlotRc newEs q = if entries = 0#64 then 0 else sfMapSlotRc es q` across rehashes.
2. **`lkExprMapInsertRcLiveSpec` & `lk_expr_map_insert_rc_live_wp`**: exact-RC live WP for
   `lk_expr_map_insert.body` using `lkExprMapRehashRcSpec` and parametric `SDec`, enabling
   unconditional `LkRcAcc` preservation on rehash, empty-slot insert, and overwrite+`lk_dec` with
   ZERO `SfMapEvictSafe`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWpMapRc leaked arch imports: {arch.toList}"

/-! ## 0. Private Pure Arithmetic, `countWhere`, & `sfMapSlotRc` Helpers -/

private theorem bv64_add1_mr {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_mul24_mr (idx : BitVec 64) (h : idx.toNat < 2 ^ 59) :
    BitVec.ofNat 64 (idx.toNat * 24) = idx * 24#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_and_sub1_lt_mr (x cap : BitVec 64) (hcap : cap ≠ 0#64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := Nat.pos_of_ne_zero fun h0 => hcap (BitVec.eq_of_toNat_eq h0)
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ cap.toNat; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  rw [BitVec.toNat_and, hsub]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

private theorem nat_testBit_ne0_mr (n : Nat) (hne : n ≠ 0) : ∃ i : Nat, n.testBit i = true :=
  Classical.byContradiction fun hall => hne <| Nat.eq_of_testBit_eq fun i => by
    rw [Nat.zero_testBit]; cases h : n.testBit i
    · rfl
    · exact absurd ⟨i, h⟩ hall

private theorem nat_pow2_of_and_sub1_mr :
    ∀ n : Nat, 0 < n → n &&& (n - 1) = 0 → ∃ k : Nat, n = 2 ^ k := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos hand; by_cases h1 : n = 1; · exact ⟨0, by omega⟩
    by_cases hodd : n % 2 = 1
    · obtain ⟨i, hi⟩ := nat_testBit_ne0_mr (n / 2) (by omega)
      have htbA : (n &&& (n - 1)).testBit (i + 1) = true := by
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ,
          show (n - 1) / 2 = n / 2 by omega, hi]; rfl
      rw [hand, Nat.zero_testBit] at htbA; cases htbA
    let m := n / 2
    have hm_and : m &&& (m - 1) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
      have h0 := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ,
        show (n - 1) / 2 = m - 1 by omega] at h0; exact h0
    obtain ⟨k, hk⟩ := ih m (by omega) (by omega) hm_and
    exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

private theorem bv64_and_sub1_mod_mr (x cap : BitVec 64)
    (hne : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64) :
    (x &&& (cap - 1#64)).toNat = x.toNat % cap.toNat := by
  have hpos : 0 < cap.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ cap.toNat; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  have handNat : cap.toNat &&& (cap.toNat - 1) = 0 := by
    have h := congrArg BitVec.toNat hpow; rwa [BitVec.toNat_and, hsub] at h
  obtain ⟨k, hk⟩ := nat_pow2_of_and_sub1_mr cap.toNat hpos handNat
  rw [BitVec.toNat_and, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]

private theorem pow2_bv64_probe_dist_mr {newCap idx : BitVec 64} {eIdx : Nat}
    (hnc0 : newCap ≠ 0#64) (hpow0 : (newCap &&& (newCap - 1#64)) = 0#64)
    (hncLe : newCap.toNat ≤ 0x04000000) (he : eIdx < newCap.toNat) (hi : idx.toNat < newCap.toNat)
    (hne : idx.toNat ≠ eIdx) :
    (eIdx + newCap.toNat - ((idx + 1#64) &&& (newCap - 1#64)).toNat) % newCap.toNat <
      (eIdx + newCap.toNat - idx.toNat) % newCap.toNat := by
  have hmod := bv64_and_sub1_mod_mr (idx + 1#64) newCap hnc0 hpow0
  rw [bv64_add1_mr (by omega)] at hmod; rw [hmod]
  by_cases hlt : idx.toNat < eIdx
  · rw [Nat.mod_eq_of_lt (by omega : idx.toNat + 1 < newCap.toNat),
      show eIdx + newCap.toNat - (idx.toNat + 1) = (eIdx - idx.toNat - 1) + newCap.toNat by omega,
      show eIdx + newCap.toNat - idx.toNat = (eIdx - idx.toNat) + newCap.toNat by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  by_cases htop : idx.toNat + 1 < newCap.toNat
  · rw [Nat.mod_eq_of_lt htop, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show idx.toNat + 1 = newCap.toNat by omega, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt (by omega)]; omega

private def cntW {α : Type} (P : α → Prop) [DecidablePred P] : List α → Nat
  | [] => 0
  | x :: xs => (if P x then 1 else 0) + cntW P xs

private theorem cntW_rep_false {α : Type} (P : α → Prop) [DecidablePred P] {a : α} (h : ¬ P a) :
    ∀ n : Nat, cntW P (List.replicate n a) = 0
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, cntW, ite_eq_right h, Nat.zero_add]
                exact cntW_rep_false P h n

private theorem cntW_exists_not {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ (es : List α), cntW P es < es.length → ∃ (j : Nat) (hj : j < es.length), ¬ P (es[j]'hj)
  | [], h => by simp [cntW] at h
  | e :: es, h => by
      simp only [cntW, List.length_cons] at h
      by_cases he : P e
      · simp only [he, ↓reduceIte] at h
        obtain ⟨j, hj, hne⟩ := cntW_exists_not P es (by omega)
        exact ⟨j + 1, by simp; omega, hne⟩
      · exact ⟨0, Nat.zero_lt_succ _, he⟩

private theorem cntW_set {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ (es : List α) (i : Nat) (e' : α) (hi : i < es.length),
      cntW P (es.set i e') + (if P (es[i]'hi) then 1 else 0) =
      cntW P es + (if P e' then 1 else 0)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by simp only [List.set_cons_zero, cntW, List.getElem_cons_zero]; omega
  | _ :: es, i + 1, e', hi => by
      have ih := cntW_set P es i e' (by simp at hi; omega)
      simp only [List.set_cons_succ, cntW, List.getElem_cons_succ]; omega

private theorem cntW_append {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ (xs ys : List α), cntW P (xs ++ ys) = cntW P xs + cntW P ys
  | [], _ => by simp [cntW]
  | _ :: xs, ys => by simp [cntW, cntW_append P xs ys, Nat.add_assoc]

private theorem cntW_take_succ {α : Type} (P : α → Prop) [DecidablePred P]
    (es : List α) {i : Nat} (hi : i < es.length) :
    cntW P (es.take (i + 1)) = cntW P (es.take i) + (if P (es[i]'hi) then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, cntW_append]
  simp [cntW]

private theorem cntW_take_le {α : Type} (P : α → Prop) [DecidablePred P] (es : List α) (i : Nat) :
    cntW P (es.take i) ≤ cntW P es := by
  have h := congrArg (cntW P) (List.take_append_drop i es); rw [cntW_append] at h; omega

private theorem cntW_take_lt {α : Type} (P : α → Prop) [DecidablePred P]
    {es : List α} {i : Nat} (hi : i < es.length) (hu : P (es[i]'hi)) :
    cntW P (es.take i) < cntW P es := by
  have h1 := cntW_take_succ P es hi; have h2 := cntW_take_le P es (i + 1)
  simp only [hu, ↓reduceIte] at h1; omega

private theorem lkExprMapCountUsed_eq_mr :
    ∀ es : List LkExprMapEntryVal, lkExprMapCountUsed es = cntW (·.state = 1#32) es
  | [] => rfl
  | _ :: es => by simp only [lkExprMapCountUsed, cntW, lkExprMapCountUsed_eq_mr es]

private theorem sfMapSlotRc_append (xs ys : List LkExprMapEntryVal) (p : BitVec 64) :
    sfMapSlotRc (xs ++ ys) p = sfMapSlotRc xs p + sfMapSlotRc ys p := by
  induction xs with
  | nil => simp [sfMapSlotRc]
  | cons a tl ih => simp only [List.cons_append, sfMapSlotRc, ih]; omega

private theorem sfMapSlotRc_take_succ (es : List LkExprMapEntryVal) {i : Nat}
    (hi : i < es.length) (p : BitVec 64) :
    sfMapSlotRc (es.take (i + 1)) p = sfMapSlotRc (es.take i) p +
      if (es[i]'hi).state ≠ 0#32 then rcUnit (es[i]'hi).key p + rcUnit (es[i]'hi).val p else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, sfMapSlotRc_append]
  simp [sfMapSlotRc]

private theorem emap_mem_set_mr {es : List LkExprMapEntryVal} {idx : Nat}
    {k v : BitVec 64} {kh : BitVec 32} (hi : idx < es.length) (hnu : (es[idx]'hi).state ≠ 1#32)
    {xk xv : BitVec 64} {xkh : BitVec 32} :
    (∃ e ∈ es.set idx ⟨k, v, kh, 1#32⟩,
      e.state = 1#32 ∧ e.key = xk ∧ e.val = xv ∧ e.keyHash = xkh) ↔
    ((xk = k ∧ xv = v ∧ xkh = kh) ∨
      ∃ e ∈ es, e.state = 1#32 ∧ e.key = xk ∧ e.val = xv ∧ e.keyHash = xkh) := by
  constructor
  · rintro ⟨e, he, hst, rfl, rfl, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.length_set] at hj; by_cases hji : j = idx
    · subst hji; rw [List.getElem_set_self] at *; exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm hji)] at hst ⊢
      exact Or.inr ⟨es[j]'hj, List.getElem_mem hj, hst, rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨e, he, hst, rfl, rfl, rfl⟩)
    · exact ⟨⟨xk, xv, xkh, 1#32⟩, by
        have h := List.getElem_mem (l := es.set idx ⟨xk, xv, xkh, 1#32⟩) (n := idx) (by simp [hi])
        rw [List.getElem_set_self] at h; exact h, rfl, rfl, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hji : j ≠ idx := fun heq => by subst heq; exact hnu hst
      exact ⟨es[j]'hj, by
        have h := List.getElem_mem (l := es.set idx ⟨k, v, kh, 1#32⟩) (n := j) (by simp [hj])
        rw [List.getElem_set_ne (Ne.symm hji)] at h; exact h, hst, rfl, rfl, rfl⟩

private abbrev lkExprMapRehashRcLoopInv (es : List LkExprMapEntryVal)
    (newCap i : Nat) (ne : List LkExprMapEntryVal) : Prop :=
  ne.length = newCap ∧ lkExprMapCountUsed ne = lkExprMapCountUsed (es.take i) ∧
  (∀ e ∈ ne, e.state = 0#32 ∨ e.state = 1#32) ∧
  (∀ k v kh, (∃ e ∈ ne, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
    (∃ e ∈ es.take i, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh)) ∧
  (∀ q, sfMapSlotRc ne q = sfMapSlotRc (es.take i) q)

private theorem emapRehashRcInit (n : Nat) :
    let z := List.replicate n LkExprMapEntryVal.empty
    z.length = n ∧ lkExprMapCountUsed z = 0 ∧ (∀ e ∈ z, e.state = 0#32 ∨ e.state = 1#32) ∧
    (∀ k v kh, ¬ ∃ e ∈ z, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ∧
    (∀ q, sfMapSlotRc z q = 0) :=
  ⟨List.length_replicate, by
     rw [lkExprMapCountUsed_eq_mr]; exact cntW_rep_false _ (by decide) n,
   fun _ he => Or.inl (by have := List.eq_of_mem_replicate he; subst this; rfl),
   fun _ _ _ ⟨_, he, hst, _⟩ => by
     have := List.eq_of_mem_replicate he; subst this; exact absurd hst (by decide),
   fun q => sfMapSlotRc_empty_list n q⟩

private theorem emapRehashRcInsert {es neC : List LkExprMapEntryVal} {newCap i idx : Nat}
    (hnelen : neC.length = newCap) (hiB : i < es.length) (hidxB : idx < neC.length)
    (hused : (es[i]'hiB).state = 1#32) (hst1 : (neC[idx]'hidxB).state ≠ 1#32)
    (hcnt : lkExprMapCountUsed neC = lkExprMapCountUsed (es.take i))
    (hst : ∀ e ∈ neC, e.state = 0#32 ∨ e.state = 1#32)
    (hmem : ∀ k v kh, (∃ e ∈ neC, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
      (∃ e ∈ es.take i, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh))
    (hrc : ∀ q, sfMapSlotRc neC q = sfMapSlotRc (es.take i) q) :
    let e0 := es[i]'hiB
    lkExprMapRehashRcLoopInv es newCap (i + 1)
      (neC.set idx ⟨e0.key, e0.val, e0.keyHash, 1#32⟩) := by
  have hcs := cntW_set (·.state = 1#32) neC idx
    ⟨(es[i]'hiB).key, (es[i]'hiB).val, (es[i]'hiB).keyHash, 1#32⟩ hidxB
  simp only [← lkExprMapCountUsed_eq_mr, hst1, ↓reduceIte] at hcs
  have hts := cntW_take_succ (·.state = 1#32) es hiB
  simp only [← lkExprMapCountUsed_eq_mr, hused, ↓reduceIte] at hts
  have hempIdx : (neC[idx]'hidxB).state = 0#32 :=
    (hst _ (List.getElem_mem hidxB)).elim id fun h => absurd h hst1
  refine ⟨by simp [hnelen], by omega, fun e he => ?_, fun k v kh => ?_, fun q => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; rw [List.length_set] at hj
    by_cases hji : j = idx; · subst hji; simp
    rw [List.getElem_set_ne (Ne.symm hji)]; exact hst _ (List.getElem_mem hj)
  · rw [emap_mem_set_mr hidxB hst1, hmem k v kh, List.take_add_one,
      List.getElem?_eq_getElem hiB, Option.toList_some]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨e, he, h1, h2, h3, h4⟩)
      · exact ⟨es[i]'hiB, List.mem_append_right _ List.mem_cons_self, hused, rfl, rfl, rfl⟩
      · exact ⟨e, List.mem_append_left _ he, h1, h2, h3, h4⟩
    · rintro ⟨e, he, h1, h2, h3, h4⟩; rcases List.mem_append.mp he with hL | hR
      · exact Or.inr ⟨e, hL, h1, h2, h3, h4⟩
      · rw [List.mem_singleton] at hR; subst hR; exact Or.inl ⟨h2.symm, h3.symm, h4.symm⟩
  · rw [sfMapSlotRc_set_empty hidxB hempIdx, hrc q, sfMapSlotRc_take_succ es hiB q]
    have hne0 : (es[i]'hiB).state ≠ 0#32 := by rw [hused]; decide
    rw [ite_eq_left hne0]; omega

private theorem emapRehashRcSkip {es neC : List LkExprMapEntryVal} {i : Nat}
    (h01 : SfMapState01 es) (hiB : i < es.length) (hnu : (es[i]'hiB).state ≠ 1#32)
    (hcnt : lkExprMapCountUsed neC = lkExprMapCountUsed (es.take i))
    (hmem : ∀ k v kh, (∃ e ∈ neC, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
      (∃ e ∈ es.take i, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh))
    (hrc : ∀ q, sfMapSlotRc neC q = sfMapSlotRc (es.take i) q) :
    lkExprMapCountUsed neC = lkExprMapCountUsed (es.take (i + 1)) ∧
    (∀ k v kh, (∃ e ∈ neC, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
      (∃ e ∈ es.take (i + 1), e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh)) ∧
    (∀ q, sfMapSlotRc neC q = sfMapSlotRc (es.take (i + 1)) q) := by
  have hts := cntW_take_succ (·.state = 1#32) es hiB
  simp only [← lkExprMapCountUsed_eq_mr, hnu, ↓reduceIte] at hts
  have hst0 : (es[i]'hiB).state = 0#32 :=
    (h01 _ (List.getElem_mem hiB)).elim id fun h => absurd h hnu
  refine ⟨by omega, fun k v kh => ?_, fun q => ?_⟩
  · rw [hmem k v kh, List.take_add_one, List.getElem?_eq_getElem hiB, Option.toList_some]
    constructor
    · rintro ⟨e, he, h1, h2, h3, h4⟩; exact ⟨e, List.mem_append_left _ he, h1, h2, h3, h4⟩
    · rintro ⟨e, he, h1, h2, h3, h4⟩; rcases List.mem_append.mp he with hL | hR
      · exact ⟨e, hL, h1, h2, h3, h4⟩
      · rw [List.mem_singleton] at hR; subst hR; exact absurd h1 hnu
  · rw [hrc q, sfMapSlotRc_take_succ es hiB q, hst0]; simp

private theorem sep_eq_unpack_mr {P F : Mem 64 → Prop} {mR m : Mem 64}
    (h1 : P mR) (h2 : (F ⋆ Eq mR) m) : (F ⋆ P) m := by
  have h2' : (Eq mR ⋆ F) m := by fperm h2
  have h3 : (P ⋆ F) m := sep_mono (fun _ h => by subst h; exact h1) h2'
  fperm h3

private theorem cell64_eq_mr {p v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ F1) m) (h2 : (cell64 p v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem lkMapHeapWf_to_liveHeapInv_mr {M rt regs live rm H addrs mR F m}
    (hwf : LkMapHeapWf M live H addrs mR)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ F) m) :
    LkLiveHeapInv rt H m :=
  lkLiveHeapInv_of_core (sep_mono (fun _ hc =>
    ⟨regs, live, rm, addrs, hwf.1, hwf.2.1, hwf.2.2.2.2, hc⟩)
    (by fperm hm : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ F) m))

public section

/-! ## 1. Exact-`sfMapSlotRc` `lk_expr_map_rehash` WP (`lk_expr_map_rehash_rc_wp`) -/

/-- Strengthened `lk_expr_map_rehash` spec preserving `sfMapSlotRc` identically across rehashes
when `SfMapState01 es` holds. -/
@[expose] def lkExprMapRehashRcSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, p, newCap, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (entries cap len : BitVec 64)
      (es : List LkExprMapEntryVal) (oldAllocCap : Nat) (R : Mem 64 → Prop),
      (entries ≠ 0#64 → SfMapState01 es ∧ es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        lkExprMapCountUsed es ≤ len.toNat ∧
        cap.toNat * 24 ≤ oldAllocCap ∧ oldAllocCap ≤ 2 ^ 64 ∧ live entries = some oldAllocCap) ∧
      let oldFoot := lkExprMapBufFoot entries cap es oldAllocCap
      (MultiHeapInv rt regs live ⋆ lkExprMapHdrMem p entries cap len ⋆ oldFoot ⋆ R) m ∧
      ∀ ok m',
        ((ok = 0#64 ∧
          (newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
           0x04000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat ∨
           MultiMayOom regs (newCap.toNat * 24)) ∧
          (MultiHeapInv rt regs live ⋆ lkExprMapHdrMem p entries cap len ⋆ oldFoot ⋆ R) m') ∨
         (ok = 1#64 ∧ newCap ≠ 0#64 ∧ (newCap &&& (newCap - 1#64)) = 0#64 ∧
          newCap.toNat ≤ 0x04000000 ∧ len.toNat < newCap.toNat ∧
          ∃ (regs' : List RegionEntry) (ne : BitVec 64)
            (newEs : List LkExprMapEntryVal) (newAllocCap : Nat),
            let live' :=
              if entries = 0#64 then AllocMap.insert live ne newAllocCap
              else (AllocMap.insert live ne newAllocCap).erase entries
            SameRegionsGeom regs regs' ∧ ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧
            live ne = none ∧ newCap.toNat * 24 ≤ newAllocCap ∧ newAllocCap ≤ 2 ^ 64 ∧
            newEs.length = newCap.toNat ∧
            lkExprMapCountUsed newEs = (if entries = 0#64 then 0 else lkExprMapCountUsed es) ∧
            SfMapState01 newEs ∧
            (∀ k v kh,
              (∃ e ∈ newEs, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
              (entries ≠ 0#64 ∧
                ∃ e ∈ es, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh)) ∧
            (∀ q, sfMapSlotRc newEs q = if entries = 0#64 then 0 else sfMapSlotRc es q) ∧
            (MultiHeapInv rt regs' live' ⋆ lkExprMapHdrMem p ne newCap len ⋆
             lkExprMapBufFoot ne newCap newEs newAllocCap ⋆ R) m')) →
        Q (ok, ()) m'

theorem lkExprMapRehashRcSpec_mono : SpecMono lkExprMapRehashRcSpec := by
  rintro ⟨rt, p, newCap, ⟨⟩⟩ m Q1 Q2 X1 X2 ⟨regs, live, entries, cap, len, es, oc, R,
    hes, hm, hPost⟩ hQ
  exact ⟨regs, live, entries, cap, len, es, oc, R, hes, hm, fun ok m' h => hQ _ _ (hPost ok m' h)⟩

theorem lk_expr_map_rehash_rc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkExprMapRehashRcSpec xs m Q X →
      Func.wp Γ lk_expr_map_rehash.body xs m Q X := by
  rintro ⟨rt, p, newCap, ⟨⟩⟩ m Q X
    ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hes, hm, hQ⟩
  dsimp only [Func.wp, lk_expr_map_rehash, lk_expr_map_rehash_body]
  let oldFoot := lkExprMapBufFoot entries cap es oldAllocCap; unfold lkExprMapHdrMem at hm
  by_cases hnc0 : newCap = 0#64
  · subst hnc0; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inl rfl, by unfold lkExprMapHdrMem; fperm hm⟩
  by_cases hpow : (newCap &&& (newCap - 1#64)) ≠ 0#64
  · sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inl hpow), by unfold lkExprMapHdrMem; fperm hm⟩
  have hpow0 : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hpow
  by_cases hbig : 0x04000000 < newCap.toNat
  · have hugt : (0x04000000#64 : BitVec 64).ult newCap = true := by simp [BitVec.ult, hbig]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hbig)), by unfold lkExprMapHdrMem; fperm hm⟩
  have hugt : (0x04000000#64 : BitVec 64).ult newCap = false := by simp [BitVec.ult, hbig]
  by_cases hle : newCap.toNat ≤ len.toNat
  · have hule : newCap.ule len = true := by simp [BitVec.ule, hle]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hle))),
        by unfold lkExprMapHdrMem; fperm hm⟩
  have hule : newCap.ule len = false := by simp [BitVec.ule, hle]
  have hnc_le : newCap.toNat ≤ 0x04000000 := by omega
  have hlen_lt : len.toNat < newCap.toNat := by omega
  have hmul24 : (newCap * (24 : BitVec 64)).toNat = newCap.toNat * 24 := by
    rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hMalloc _ _ _ _ ?_; dsimp only [c0MheapMallocSpec, vals, Arg.val]
  refine ⟨regs, live, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
    oldFoot ⋆ R, by dsimp only [oldFoot]; fperm hm, fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
    ⟨regs1, newAllocCap, hgeom1, hrawNe, hrawAl, hrawLe, _, _, _, hrawFit, hrawNone, hm1⟩
  · rw [hmul24] at hoom; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hoom))),
        by unfold lkExprMapHdrMem; dsimp only [oldFoot] at hm1; fperm hm1⟩
  rw [hmul24] at hrawLe
  let newTail := region (raw + BitVec.ofNat 64 (newCap.toNat * 24))
    (newAllocCap - newCap.toNat * 24)
  let F1 := MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
    cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ oldFoot ⋆ newTail ⋆ R
  obtain ⟨ne0, hne0_len, hm1a⟩ := region_to_lkExprMapEntriesMem newCap.toNat raw newAllocCap
    (MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
     cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ oldFoot ⋆ R)
    m1 hrawLe (by omega) (by fperm hm1)
  clear hm1 hm
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkExprMapEntryVal)
    (fun st => (st.1, ())) (fun st => newCap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ newCap.toNat ∧ st.2.length = newCap.toNat ∧
      ∀ j, j < st.1.toNat → st.2[j]? = some LkExprMapEntryVal.empty)
    (fun st => lkExprMapEntriesMem raw st.2) F1
    (fun _ hL => hL (0#64, ne0) m1 ⟨Nat.zero_le _, hne0_len, fun _ h => by simp at h⟩
      (by dsimp only [F1, newTail]; fperm hm1a))
    fun _ ⟨i, neCur⟩ m2 ⟨hile, hnelen, hall⟩ hm2 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hall hm2 ⊢
  by_cases hilt : i.toNat < newCap.toNat
  · have hult : i.ult newCap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_mr (a := i) (by omega); have hiB : i.toNat < neCur.length := by omega
    obtain ⟨R', hslot, hClose⟩ := lkExprMapEntriesMem_focus_frame (m := m2) hiB hm2
    rw [bv64_mul24_mr i (by omega)] at hslot hClose; unfold LkExprMapEntryVal.atPtr at hslot
    sym => fsteps; tactic =>
      rename_i hm3
      refine ih (i + 1#64, neCur.set i.toNat LkExprMapEntryVal.empty) _ (by dsimp only; omega)
        ⟨by dsimp only; omega, by simp [hnelen], fun j hj => by
          dsimp only at hj ⊢; by_cases hji : j = i.toNat
          · subst hji; simp [hnelen, hilt]
          · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hall j (by omega)⟩
        (hClose F1 LkExprMapEntryVal.empty _
          (by unfold LkExprMapEntryVal.atPtr LkExprMapEntryVal.empty; fperm hm3))
  have hult : i.ult newCap = false := by simp [BitVec.ult, hilt]
  have hneEq := list_eq_replicate_of_all hnelen (fun j hj => hall j (by omega)); subst hneEq
  obtain ⟨hziL, hziC, hziS, hziM, hziR⟩ := emapRehashRcInit newCap.toNat; dsimp only [F1] at hm2
  clear ih hm1a
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group
    (fun _ mJ => ∃ (regsJ : List RegionEntry) (neJ : List LkExprMapEntryVal),
      let liveJ := if entries = 0#64 then AllocMap.insert live raw newAllocCap
        else (AllocMap.insert live raw newAllocCap).erase entries
      SameRegionsGeom regs regsJ ∧ neJ.length = newCap.toNat ∧
      lkExprMapCountUsed neJ = (if entries = 0#64 then 0 else lkExprMapCountUsed es) ∧
      SfMapState01 neJ ∧
      (∀ k v kh, (∃ e ∈ neJ, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
        (entries ≠ 0#64 ∧ ∃ e ∈ es, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh)) ∧
      (∀ q, sfMapSlotRc neJ q = if entries = 0#64 then 0 else sfMapSlotRc es q) ∧
      (MultiHeapInv rt regsJ liveJ ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
       cell64 (p + 16#64) len ⋆ lkExprMapEntriesMem raw neJ ⋆ newTail ⋆ R) mJ)
    (fun _ _ mJ ⟨regsJ, neJ, hgeomJ, hlenJ, hcntJ, hstJ, hmemJ, hrcJ, hmJ⟩ => ?_)
    (fun J hJ => ?_)
  · sym => fsteps; tactic =>
      rename_i hmEnd
      refine Or.inr ⟨rfl, hnc0, hpow0, hnc_le, hlen_lt, regsJ, raw, neJ, newAllocCap, hgeomJ,
        hrawNe, hrawAl, hrawNone, hrawLe, by omega, hlenJ, hcntJ, hstJ, hmemJ, hrcJ, ?_⟩
      unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_right hrawNe]
      dsimp only [newTail] at hmEnd; fperm hmEnd
  by_cases he0 : entries = 0#64
  · subst he0; dsimp only [oldFoot, lkExprMapBufFoot] at hm2
    simp only [↓reduceIte, sep_emp] at hm2
    sym => fsteps; tactic =>
      refine ⟨regs1, _, hgeom1, hziL, hziC, hziS,
        fun k v kh => ⟨fun h => absurd h (hziM k v kh), fun ⟨hc, _⟩ => absurd rfl hc⟩,
        fun q => by simp [hziR q], ?_⟩
      simp only [↓reduceIte]; fperm hm2
  have ⟨h01, hesLen, hcapLt, hcntLe, hcapLe, holdFit, hliveOld⟩ := hes he0
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkExprMapEntryVal)
    (fun st => (st.1, ())) (fun st => cap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ cap.toNat ∧ lkExprMapRehashRcLoopInv es newCap.toNat st.1.toNat st.2)
    (fun st => lkExprMapEntriesMem raw st.2) F1
    (fun _ hL => hL (0#64, _) m2
      ⟨Nat.zero_le _, hziL, by simp [hziC, lkExprMapCountUsed], hziS,
        fun k v kh => ⟨fun h => absurd h (hziM k v kh), fun ⟨_, he, _⟩ => by simp at he⟩,
        fun q => by simp [hziR q, sfMapSlotRc]⟩
      (by dsimp only [F1]; fperm hm2))
    fun _ ⟨i, neC⟩ m3 ⟨hile, hnelen, hcnt, hst, hmem, hrc⟩ hm3 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hcnt hst hmem hrc hm3 ⊢
  by_cases hilt : i.toNat < cap.toNat
  · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_mr (a := i) (by omega); have hiB : i.toNat < es.length := by omega
    let cur := es[i.toNat]'hiB
    obtain ⟨Rold, hslotOld, hCloseOld⟩ := lkExprMapEntriesMem_focus_frame (base := entries)
      (m := m3) hiB
      (F := lkExprMapEntriesMem raw neC ⋆
        MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆
        cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (oldAllocCap - cap.toNat * 24) ⋆
        newTail ⋆ R)
      (by dsimp only [F1, oldFoot, lkExprMapBufFoot] at hm3
          rw [ite_eq_right he0] at hm3; fperm hm3)
    rw [bv64_mul24_mr i (by omega)] at hslotOld hCloseOld
    unfold LkExprMapEntryVal.atPtr at hslotOld
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group
      (fun _ mN => ∃ neN, lkExprMapRehashRcLoopInv es newCap.toNat (i.toNat + 1) neN ∧
        (lkExprMapEntriesMem raw neN ⋆ F1) mN)
      (fun _ _ mN ⟨neN, hinvN, hmN⟩ => ?_) (fun JN hJN => ?_)
    · sym => fsteps; tactic =>
        exact ih (i + 1#64, neN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, by simpa [hi1] using hinvN⟩ hmN
    by_cases hused : cur.state = 1#32
    · have hcntLt : cntW (·.state = 1#32) neC < neC.length := by
        have := cntW_take_lt (·.state = 1#32) hiB hused
        simp only [← lkExprMapCountUsed_eq_mr] at this ⊢; omega
      obtain ⟨eIdx, heIdx, hneU⟩ := cntW_exists_not (·.state = 1#32) neC hcntLt
      have heIdxLt : eIdx < newCap.toNat := by omega
      clear hm3
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_pure (ts := [i64]) (α := BitVec 64) (fun idx => (idx, ()))
        (fun idx => (eIdx + newCap.toNat - idx.toNat) % newCap.toNat)
        (fun idx => idx.toNat < newCap.toNat)
        (fun _ hL => hL (lkHashU64 (cur.keyHash.setWidth 64) &&& (newCap - 1#64))
          (bv64_and_sub1_lt_mr _ _ hnc0))
        fun _ idx hiltIdx ihIdx => ?_
      dsimp only [Blocks.get] at hiltIdx ⊢; have hidxB : idx.toNat < neC.length := by omega
      let FBase := MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆
        cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (oldAllocCap - cap.toNat * 24) ⋆
        newTail ⋆ R
      obtain ⟨Rne, hslotNe, hCloseNe⟩ := lkExprMapEntriesMem_focus_frame (m := m3) hidxB
        (F := cur.atPtr (entries + i * 24#64) ⋆ Rold ⋆ FBase)
        (by unfold LkExprMapEntryVal.atPtr; dsimp only [FBase]; fperm hslotOld)
      rw [bv64_mul24_mr idx (by omega)] at hslotNe hCloseNe
      unfold LkExprMapEntryVal.atPtr at hslotNe
      have hslotBoth :
          (cell64 (raw + idx * 24#64) (neC[idx.toNat]'hidxB).key ⋆
           cell64 (raw + idx * 24#64 + 8#64) (neC[idx.toNat]'hidxB).val ⋆
           cell (t := i32) (raw + idx * 24#64 + 16#64) (neC[idx.toNat]'hidxB).keyHash ⋆
           cell (t := i32) (raw + idx * 24#64 + 20#64) (neC[idx.toNat]'hidxB).state ⋆
           cell64 (entries + i * 24#64) cur.key ⋆
           cell64 (entries + i * 24#64 + 8#64) cur.val ⋆
           cell (t := i32) (entries + i * 24#64 + 16#64) cur.keyHash ⋆
           cell (t := i32) (entries + i * 24#64 + 20#64) cur.state ⋆
           (Rne ⋆ Rold ⋆ FBase)) m3 := by fperm hslotNe
      clear hslotNe hslotOld
      by_cases hst1 : (neC[idx.toNat]'hidxB).state = 1#32
      · have hdist := pow2_bv64_probe_dist_mr hnc0 hpow0 hnc_le heIdxLt hiltIdx
          (fun heq => by subst heq; exact hneU hst1)
        sym =>
          fsteps
          · tactic => exact hdist
          · tactic => exact bv64_and_sub1_lt_mr _ _ hnc0
      clear ihIdx
      sym => fsteps; tactic =>
        rename_i m4 hm4
        have hm4' := hCloseNe (cur.atPtr (entries + i * 24#64) ⋆ Rold ⋆ FBase)
          ⟨cur.key, cur.val, cur.keyHash, 1#32⟩ m4
          (by unfold LkExprMapEntryVal.atPtr; framecalc using hm4)
        have hm4'' := hCloseOld (lkExprMapEntriesMem raw
            (neC.set idx.toNat ⟨cur.key, cur.val, cur.keyHash, 1#32⟩) ⋆ FBase) cur _
          (by fperm hm4')
        rw [List.set_getElem_self] at hm4''
        refine ⟨_, emapRehashRcInsert hnelen hiB hidxB hused hst1 hcnt hst hmem hrc, ?_⟩
        dsimp only [F1, oldFoot, lkExprMapBufFoot, FBase] at hm4'' ⊢
        rw [ite_eq_right he0]; fperm hm4''
    sym => fsteps; tactic =>
      obtain ⟨a, b, c⟩ := emapRehashRcSkip h01 hiB hused hcnt hmem hrc
      exact ⟨neC, ⟨hnelen, a, hst, b, c⟩, hm3⟩
  have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
  have htakeEq : es.take i.toNat = es := by
    rw [show i.toNat = cap.toNat by omega, ← hesLen, List.take_length]
  rw [htakeEq] at hcnt hmem hrc
  have hneEntries : raw ≠ entries := fun heq => by
    subst heq; rw [hrawNone] at hliveOld; nomatch hliveOld
  have hm3_reg := lkExprMapBuf_to_region he0 hesLen hcapLe holdFit
    (F := MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
      cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ lkExprMapEntriesMem raw neC ⋆ newTail ⋆ R)
    (by dsimp only [F1, oldFoot] at hm3; fperm hm3)
  sym => fsteps; ftactic =>
  apply wp_call_of_spec; refine hFree _ _ _ _ ?_; dsimp only [c0MheapFreeSpec, vals, Arg.val]
  refine ⟨regs1, AllocMap.insert live raw newAllocCap, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
    cell64 (p + 16#64) len ⋆ lkExprMapEntriesMem raw neC ⋆ newTail ⋆ R, ?_⟩
  rw [ite_eq_right he0]
  refine ⟨oldAllocCap, by rw [AllocMap.insert_ne _ (Ne.symm hneEntries)]; exact hliveOld,
    by fperm hm3_reg, fun regs2 m4 hgeom2 hm4 => ?_⟩
  sym => fsteps; tactic =>
    refine ⟨regs2, neC, SameRegionsGeom.trans hgeom1 hgeom2, hnelen, by simp [he0, hcnt], hst,
      fun k v kh => by simp [he0, hmem k v kh], fun q => by simp [he0, hrc q], ?_⟩
    rw [ite_eq_right he0]; fperm hm4

/-! ## 2. Exact-`sfMapSlotRc` `lk_expr_map_insert` Live WP (`lk_expr_map_insert_rc_live_wp`) -/

/-- Exact-RC relational tracked-heap WP spec for `lk_expr_map_insert(rt, pool, m, key, val)`
using `lkExprMapRehashRcSpec` so rehashes preserve `sfMapSlotRc` identically. -/
@[expose] def lkExprMapInsertRcLiveSpec (SDec : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, p, key, val, ()) m Q _ =>
    ∃ (entries cap len : BitVec 64) (R0 : Mem 64 → Prop),
      (lkExprMapHdrMem p entries cap len ⋆ R0) m ∧
      if cap = 0#64 then
        lkCps lkExprMapRehashRcSpec (rt, p, 16#64, ()) (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q) m
      else if cap.ult ((len + 1#64) * 2#64) = true then
        lkCps lkExprMapRehashRcSpec (rt, p, cap <<< (1#64 : BitVec 64), ()) (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q) m
      else lkExprMapInsertAfterLiveSpec SDec rt pool p key val m Q

theorem lk_expr_map_insert_rc_live_wp (Γ : Env)
    (SDec : Spec [i64, i64] [i32]) (hDecM : SpecMono SDec)
    (hRehash : Γ.Has "lk_expr_map_rehash" lkExprMapRehashRcSpec)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hHashU64 : Γ.Has "lk_hash_u64" Runtime.ProofsContainers.lkHashU64Spec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvExtSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" SDec) :
    ∀ xs m Q X, lkExprMapInsertRcLiveSpec SDec xs m Q X →
      Func.wp Γ lk_expr_map_insert.body xs m Q X := by
  rintro ⟨rt, pool, p, key, val, ⟨⟩⟩ m0 Q X ⟨entries0, cap0, len0, R0, hm0, hbr0⟩
  dsimp only [Func.wp, lk_expr_map_insert, lk_expr_map_insert_body]
  have hm0Hdr : (cell64 p entries0 ⋆ cell64 (p + 8#64) cap0 ⋆ cell64 (p + 16#64) len0 ⋆ R0) m0 := by
    unfold lkExprMapHdrMem at hm0; fperm hm0
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun c => c)
    (fun capJ m1 => (∃ Rcap : Mem 64 → Prop, (cell64 (p + 8#64) capJ ⋆ Rcap) m1) ∧
      lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q)
    (fun _ capJ m1 ⟨⟨Rcap, hcapCell⟩, hAfter⟩ => ?_) (fun Jmain hJmain => ?_)
  · rcases hAfter with ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, allocCap,
      R, mObjs, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmObjs, hmR, hKeyLive, hSlotKeys, hOom,
      hInsEmpty, hInsUpd⟩
    have hmRFull : (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
        lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) mR := by
      have h := sep_mono (P' := lkHeapObjsMem H addrs) (fun _ hx => by subst hx; exact hmObjs)
        (by fperm hmR : (Eq mObjs ⋆ _) mR)
      fperm h
    have hmUnp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
        lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) m1 := by
      have h := sep_eq_unpack_mr hmRFull hm1; fperm h
    have hm1Hdr : (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        (lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live ⋆
         lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m1 := by
      unfold lkExprMapHdrMem at hmUnp; fperm hmUnp
    have hcapEq : capJ = cap := cell64_eq_mr hcapCell (by fperm hm1Hdr); subst capJ
    let kh := lkDataHash kExpr.data
    have hInv1 : LkLiveHeapInv rt H m1 :=
      lkMapHeapWf_to_liveHeapInv_mr hwf (by fperm hmUnp)
    clear hm0 hm0Hdr hbr0 hcapCell hmUnp; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
    refine liveExprIn_to_exprHash hInv1 hKeyLive ?_; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hHashU64 _ _ _ _ ?_
    dsimp only [Runtime.ProofsContainers.lkHashU64Spec, vals, Arg.val]
    clear hm1Hdr hInv1; sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List RegionEntry)
      (fun s => (s.1, s.2.1, ())) (fun s => cap.toNat - s.2.1.toNat)
      (fun s m2 => s.2.1.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
        SameRegionsGeom regs s.2.2 ∧ (MultiHeapInv rt s.2.2 live ⋆ Eq mR) m2)
      (fun _ hL => hL (Runtime.ProofsContainers.lkHashU64 (kh.setWidth 64) &&& (cap - 1#64),
        0#64, regs) m1
        ⟨Nat.zero_le _, bv64_and_sub1_lt_mr _ _ hcap0, SameRegionsGeom.refl regs, hm1⟩) ?_
    rintro L ⟨idx, step, regsC⟩ m2 ⟨hsle, hilt, hgeomC, hm2⟩ ih
    dsimp only [Blocks.get] at hsle hilt hgeomC hm2 ⊢
    by_cases hslt : step.toNat < cap.toNat
    · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
      have hidxB : idx.toNat < es.length := by omega
      have hstep1 := bv64_add1_mr (a := step) (by omega)
      let ent := es[idx.toNat]'hidxB
      let tailR := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
      have hm2Buf : (lkExprMapEntriesMem entries es ⋆
          (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R ⋆ MultiHeapInv rt regsC live ⋆
           lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m2 := by
        have h1 := sep_eq_unpack_mr hmRFull hm2
        unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; dsimp only [tailR]; fperm h1
      obtain ⟨R', hslot, _⟩ := lkExprMapEntriesMem_focus_frame (m := m2) hidxB hm2Buf
      rw [bv64_mul24_mr idx (by omega)] at hslot; unfold LkExprMapEntryVal.atPtr at hslot
      by_cases hst0 : ent.state = 0#32
      · clear ih hm2Buf
        sym => fsteps_nogrp; ftactic =>
        clear hslot
        refine wp_call_m hInc lkIncSpec_mono (hInsEmpty idx.toNat hidxB regsC m2 hst0 hgeomC hm2)
          fun () m3 ⟨R3, hm3, hIncVal⟩ => ?_
        refine wp_call_m hInc lkIncSpec_mono hIncVal fun () m4 ⟨R4, hm4, hFin⟩ => ?_
        have hm4Buf : (lkExprMapEntriesMem entries es ⋆
            (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
             tailR ⋆ R4)) m4 := by
          unfold lkExprMapHdrMem lkExprMapBufFoot at hm4
          rw [ite_eq_right hent0] at hm4; dsimp only [tailR]; fperm hm4
        obtain ⟨R4', hslot4, hClose4⟩ := lkExprMapEntriesMem_focus_frame (m := m4) hidxB hm4Buf
        rw [bv64_mul24_mr idx (by omega)] at hslot4 hClose4
        unfold LkExprMapEntryVal.atPtr at hslot4
        clear hm4 hm4Buf hm3; sym => fsteps; tactic =>
          rename_i hm5
          have hm5' := hClose4 (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
            cell64 (p + 16#64) (len + 1#64) ⋆ tailR ⋆ R4) ⟨key, val, kh, 1#32⟩ _
            (by unfold LkExprMapEntryVal.atPtr; fperm hm5)
          apply hFin; unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_right hent0]
          dsimp only [tailR] at hm5'; fperm hm5'
      · have hnext : ∀ (regsN : List RegionEntry) (mN : Mem 64), SameRegionsGeom regs regsN →
            (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
            L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := fun regsN mN hgN hmN =>
          ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN (by dsimp only; omega)
            ⟨by dsimp only; omega, bv64_and_sub1_lt_mr _ _ hcap0, hgN, hmN⟩
        clear ih hm2Buf; sym => fsteps_nogrp; ftactic =>
        refine wp_join_group
          (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧
            (MultiHeapInv rt regsN live ⋆ Eq mR) mN)
          (fun _ _ mN ⟨regsN, hgN, hmN⟩ => by
            dsimp only [Blocks.get]; have hS := hnext regsN mN hgN hmN
            sym => fsteps; tactic => exact hS)
          (fun JN hJN => ?_)
        by_cases hkh : ent.keyHash = kh
        · have hEntLive := hSlotKeys ent (List.getElem_mem hidxB) hst0 hkh
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun s => s.1)
            (fun s mM => SameRegionsGeom regs s.2 ∧ (MultiHeapInv rt s.2 live ⋆ Eq mR) mM ∧
              (s.1 ≠ 0#32 → (keyOf ent.key).eqv kExpr = true))
            (fun _ ⟨matched, regsM⟩ mM ⟨hgeomM, hmM, hmatch⟩ => ?_) (fun Jm hJm => ?_)
          · by_cases hm0' : matched = 0#32
            · subst hm0'; sym => fsteps; tactic => exact ⟨regsM, hgeomM, hmM⟩
            · clear hslot; sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hInc lkIncSpec_mono
                (hInsUpd idx.toNat hidxB regsM mM hst0 hkh (hmatch hm0') hgeomM hmM)
                fun () m3 ⟨R3, hm3, hDecCont⟩ => ?_
              have hm3Buf : (lkExprMapEntriesMem entries es ⋆
                  (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R3)) m3 := by
                unfold lkExprMapBufFoot at hm3
                rw [ite_eq_right hent0] at hm3; dsimp only [tailR]; fperm hm3
              obtain ⟨R3', hslot3, hClose3⟩ :=
                lkExprMapEntriesMem_focus_frame (m := m3) hidxB hm3Buf
              rw [bv64_mul24_mr idx (by omega)] at hslot3 hClose3
              unfold LkExprMapEntryVal.atPtr at hslot3; clear hm3 hm3Buf
              sym => fsteps_nogrp; ftactic =>
              rename_i m4 hm4
              have hm4' := hClose3 (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R3)
                { ent with val := val } m4 (by unfold LkExprMapEntryVal.atPtr; fperm hm4)
              have hm4Fin : (lkExprMapHdrMem p entries cap len ⋆
                  lkExprMapBufFoot entries cap (es.set idx.toNat { ent with val := val })
                    allocCap ⋆ R3) m4 := by
                unfold lkExprMapBufFoot; rw [ite_eq_right hent0]
                dsimp only [tailR] at hm4'; fperm hm4'
              exact wp_call_m hDec hDecM (hDecCont m4 hm4Fin) fun _ _ hQ5 => by
                sym => fsteps; tactic => exact hQ5
          · by_cases hkeq : ent.key = key
            · have heqvT : (keyOf ent.key).eqv kExpr = true := by
                have hwfH : LkHeapWf H := fun q o ho =>
                  ⟨(hwf.2.2.2.2 q o ho).1, (hwf.2.2.2.2 q o ho).2.1⟩
                have hkEq : keyOf ent.key = kExpr :=
                  liveExprIn_func hwfH (hkeq ▸ hEntLive) hKeyLive
                rw [hkEq]; exact lkExpr_eqWith_refl false kExpr
              sym => fsteps; tactic => exact hJm (1#32, regsC) m2 ⟨hgeomC, hm2, fun _ => heqvT⟩
            · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hEqv _ _ _ _ (Or.inr ?_); dsimp only [vals, Arg.val]
              obtain ⟨mO, mTail, huRT, hdRT, hmOEq, _⟩ := sep_iff.mp (by fperm hmR :
                (Eq mObjs ⋆ (lkRtMetaMem rt rm ⋆ lkExprMapHdrMem p entries cap len ⋆
                  lkExprMapBufFoot entries cap es allocCap ⋆ R)) mR)
              subst hmOEq
              have hm2Split : (MultiHeapInv rt regsC live ⋆ Eq mObjs ⋆ Eq mTail) m2 := by
                have h := sep_mono_r (Q' := Eq mObjs ⋆ Eq mTail)
                  (fun _ hx => by subst hx; exact sep_iff.mpr ⟨mObjs, mTail, huRT, hdRT, rfl, rfl⟩)
                  hm2
                fperm h
              have hwfH : LkHeapWf H := fun q o ho =>
                ⟨(hwf.2.2.2.2 q o ho).1, (hwf.2.2.2.2 q o ho).2.1⟩
              have hwfO : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap :=
                fun q o hq => (hwf.2.2.2.2 q o hq).2.2.2.2.2.1
              have hObjsEmp : (lkHeapObjsMem H addrs ⋆ emp) mObjs := by rw [sep_emp]; exact hmObjs
              have hNC := lkHeapObjsMem_to_natPairCompat hwf.1 hwf.2.1 hwfH hwfO hwf.2.2.1.1
                hObjsEmp
              refine ⟨LiveNatIn H, fun _ _ => False, keyOf ent.key, kExpr, regsC, live, mObjs,
                Eq mTail, hm2Split, hNC, lkIntPairCompat_false mObjs,
                lkLevelMemDet_of_nat_det hNC.2,
                lkExprMemDet_of_no_nonmissing_syntax hNC.2 hwf.2.2.2.1,
                lkHeapObjsMem_to_exprMemAt hwf.2.1 hwfO hObjsEmp hEntLive
                  (hwf.2.2.1.2.2 _ _ hEntLive).2,
                lkHeapObjsMem_to_exprMemAt hwf.2.1 hwfO hObjsEmp hKeyLive
                  (hwf.2.2.1.2.2 _ _ hKeyLive).2,
                fun res regs2 m3 hgeom2 hm3' hres => ?_⟩
              have hm3 : (MultiHeapInv rt regs2 live ⋆ Eq mR) m3 := by
                have h := sep_mono_r (Q' := Eq mR) (fun _ hx => by
                  obtain ⟨a, b, hua, _, ha, hb⟩ := sep_iff.mp hx
                  subst ha; subst hb; exact huRT.symm.trans hua) (by fperm hm3' :
                    (MultiHeapInv rt regs2 live ⋆ (Eq mObjs ⋆ Eq mTail)) m3)
                exact h
              have hgeom02 := SameRegionsGeom.trans hgeomC hgeom2
              rcases hres with rfl | rfl
              · have hne2 : (if (keyOf ent.key).eqv kExpr then 1#32 else 0#32) ≠ 2#32 := by
                  cases (keyOf ent.key).eqv kExpr <;> decide
                sym => fsteps; tactic =>
                  refine hJm (_, regs2) m3 ⟨hgeom02, hm3, fun hne => ?_⟩
                  cases hq : (keyOf ent.key).eqv kExpr
                  · rw [hq] at hne; exact absurd rfl hne
                  · rfl
              · sym => fsteps; tactic => exact hOom regs2 m3 hgeom02 hm3
        · sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm2⟩
    · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
      clear ih; sym => fsteps; tactic => exact hOom regsC m2 hgeomC hm2
  · have hMkJ : ∀ m1, lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q →
        ∃ cap1, (∃ Rcap, (cell64 (p + 8#64) cap1 ⋆ Rcap) m1) ∧
          lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q := fun m1 hA => by
      rcases hA with ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, allocCap,
        R, mObjs, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmObjs, hmR, hKeyLive, hSlotKeys,
        hOom, hE, hU⟩
      have h1 := sep_eq_unpack_mr hmR hm1; unfold lkExprMapHdrMem at h1
      exact ⟨cap, ⟨_, by fperm h1⟩, ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len,
        es, allocCap, R, mObjs, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmObjs, hmR, hKeyLive,
        hSlotKeys, hOom, hE, hU⟩⟩
    by_cases hc0 : cap0 = 0#64
    · rw [ite_eq_left hc0] at hbr0; subst hc0; clear hm0Hdr hm0
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
      refine lkExprMapRehashRcSpec_mono _ _ _ _ _ _ hbr0 fun (ok, ()) m1 h1 => ?_
      dsimp only at h1
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at h1; subst hok0; sym => fsteps
      · rw [ite_eq_right hok0] at h1
        obtain ⟨cap1, ⟨Rcap, hcell⟩, hA⟩ := hMkJ m1 h1
        sym => fsteps; tactic => exact ⟨⟨Rcap, hcell⟩, hA⟩
    · rw [ite_eq_right hc0] at hbr0; sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun c => c)
        (fun capJ m1 => (∃ Rcap : Mem 64 → Prop, (cell64 (p + 8#64) capJ ⋆ Rcap) m1) ∧
          lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q)
        (fun _ capJ m1 h => hJmain capJ m1 h) (fun Jsub hJsub => ?_)
      by_cases hgrow : cap0.ult ((len0 + 1#64) * 2#64) = true
      · rw [ite_eq_left hgrow] at hbr0
        sym => fsteps_nogrp; ftactic =>
        clear hm0Hdr hm0
        apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
        refine lkExprMapRehashRcSpec_mono _ _ _ _ _ _ hbr0 fun (ok, ()) m1 h1 => ?_
        dsimp only at h1
        by_cases hok0 : ok = 0#64
        · rw [ite_eq_left hok0] at h1; subst hok0; sym => fsteps
        · rw [ite_eq_right hok0] at h1
          obtain ⟨cap1, ⟨Rcap, hcell⟩, hA⟩ := hMkJ m1 h1
          sym => fsteps; tactic => exact ⟨⟨Rcap, hcell⟩, hA⟩
      · have hgrowF : cap0.ult ((len0 + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgrow
        rw [ite_eq_right hgrow] at hbr0
        sym => fsteps; tactic =>
          exact ⟨⟨cell64 p entries0 ⋆ cell64 (p + 16#64) len0 ⋆ R0, by fperm hm0Hdr⟩, hbr0⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkExprMapRehashRcSpec
#assert_std3 lkExprMapRehashRcSpec_mono
#assert_std3 lk_expr_map_rehash_rc_wp
#assert_std3 lkExprMapInsertRcLiveSpec
#assert_std3 lk_expr_map_insert_rc_live_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
