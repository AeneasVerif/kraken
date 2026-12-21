/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpReconcile
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Fresh-DAG Exact-RC Zone Tracker & Zero-`ExtraLivePinSafe` `TempDag` Drop
(`SingleFile/UnivArenaSnapWpZoneFresh`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) foundation for zero-`ExtraLivePinSafe` `.quotDecl` (`lean__check_eq_type`):

1. **`tempDagRcWf_worklistDropOomSafe`:**
   For ANY finite fresh sub-DAG `D` (`dAddrs`) with exact RC conservation on `D` and non-last
   boundary `B` satisfying `TempDagWf H D B parent`, proves unconditionally that
   `LkWorklistDropOomSafe LkPersistMap.empty (fun _ => True) dAddrs.length root o_root
     (H.erase root)
   [] LkHeapMap.empty` holds (even at `del_cap = 0` under `del_stack` OOM!).
2. **`SfZoneFresh` & Alloc Walkers:**
   Tracks `SfZoneCore rt H raw ⋆ F` plus exact RC conservation on fresh objects `dAddrs` (`live0 q =
   none`) across `sfQuotMkNameRealSpec`, `lkQuotMkExpectedEqTypeSpec`, and
   `lkQuotMkExpectedEqReflTypeSpec` (producing `freshRoots = bagSingle ret`!).
3. **`sfZoneFresh_drop_temp` (`0` `ExtraLivePinSafe`!):**
   Reconciles `SfZoneFresh` with `UnivEnvAt ... false H_cur m` via `sfZoneCore_reconcile_core` and
   drops any `TempDagWf` temporary DAG on real `sfDecRealSpec` (`sfZoneCore_dec_freeTemp`) with
   **ZERO `ExtraLivePinSafe`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneFresh

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsExprCtors Core.ProofsReplaceUpdaters
open Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.QuotProofs
open Kernel FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWpQuotBase UnivAddDeclCoreWpQuotWl
open UnivAddDeclCoreWpQuotBuild
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpDec
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaSnapWpBase UnivArenaSnapWpZone UnivArenaSnapWpZoneOps UnivArenaSnapWpReconcile
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZoneFresh leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfDecRealSpec

private theorem lkCps_def_f {a b : List Ty} (S : Spec a b) (xs : Tup Val a) (k : Post b)
    (m : Mem 64) : Env.QuotProofs.lkCps S xs k m = S xs m k (fun _ _ _ _ => False) := rfl

private theorem qCps_to_spec_f {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : Env.QuotProofs.lkCps S xs K m) : S xs m K (fun _ _ _ _ => False) :=
  (lkCps_def_f S xs K m).mp h

private theorem spec_to_qCps_f {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : S xs m K (fun _ _ _ _ => False)) : Env.QuotProofs.lkCps S xs K m :=
  (lkCps_def_f S xs K m).mpr h

/-! ## 1. `TempDagRcInv` & Unconditional `tempDagRcWf_worklistDropOomSafe` -/

private structure TempDagRcInv (H0 : LkHeapMap) (D B : BitVec 64 → Prop)
    (parent : BitVec 64 → BitVec 64) (Hc Hqc : LkHeapMap) (Qc remD pending : List (BitVec 64))
    (k : Nat) : Prop where
  dNonSc   : ∀ p, D p → p ≠ 0#64 ∧ isTaggedScalar p = false
  remNd    : remD.Nodup
  qNd      : Qc.Nodup
  budget   : remD.length + Qc.length ≤ k
  disjHQ   : ∀ p, Hc p = none ∨ Hqc p = none
  remDom   : ∀ p, p ∈ remD ↔ D p ∧ ∃ o, Hc p = some o
  qDom     : ∀ p, p ∈ Qc ↔ ∃ o, Hqc p = some o
  qInD     : ∀ p, p ∈ Qc → D p
  paySubH  : ∀ p o, D p → Hc p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay
  paySubQ  : ∀ p o, Hqc p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay
  bLive    : ∀ b, B b → ∃ o, Hc b = some o ∧
    (Hc (parent b) ≠ none ∨ Hqc (parent b) ≠ none → lkRcIsLastRef o.hdr.rc = false)
  pendInD  : ∀ c ∈ pending, c ≠ 0#64 → isTaggedScalar c = false →
    (D c → c ∈ remD) ∧ (B c → ∃ o, Hc c = some o ∧ lkRcIsLastRef o.hdr.rc = false)
  chRemInD : ∀ p ∈ remD, ∀ o, Hc p = some o → ∀ c ∈ o.pay.children, D c → c ∈ remD
  chQInD   : ∀ p ∈ Qc, ∀ o, Hqc p = some o → ∀ c ∈ o.pay.children, D c → c ∈ remD
  rcCons   : ∀ p ∈ remD, ∀ o, Hc p = some o →
    o.hdr.rc = lkRcStuckSt ∨
    ∃ n : Nat, 0 < n ∧ n < 2 ^ 30 ∧ o.hdr.rc = BitVec.ofNat 32 n ∧
      n = countPtr p pending + internalRefsAux Hc p remD + internalRefsAux Hqc p Qc

private theorem lkDecChildOomPost_mono_f {H Hq : LkHeapMap} {Hp : LkPersistMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (h : LkDecChildOomPost H Hq Hp Q c P1) (hi : ∀ H1 Q1 Hq1, P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) :
    LkDecChildOomPost H Hq Hp Q c P2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ _ h
  rw [ite_eq_right h0] at h ⊢
  cases hp : Hp c with
  | some _ => rw [hp] at h; exact hi _ _ _ h
  | none =>
    rw [hp] at h; dsimp only at h ⊢
    cases hh : H c with
    | none => rw [hh] at h; exact h
    | some eo =>
      rw [hh] at h; dsimp only at h ⊢
      by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlr] at h ⊢; exact ⟨hi _ _ _ h.1, hi _ _ _ h.2⟩
      · rw [ite_eq_right hlr] at h ⊢; exact hi _ _ _ h

private theorem lkDecChildrenOomPost_mono_f {Hp : LkPersistMap} {H Hq : LkHeapMap}
    {Q cs : List (BitVec 64)} {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (h : LkDecChildrenOomPost Hp H Q Hq cs P1) (hi : ∀ H1 Q1 Hq1, P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) :
    LkDecChildrenOomPost Hp H Q Hq cs P2 := by
  induction cs generalizing H Q Hq with
  | nil => exact hi _ _ _ h
  | cons c rest ih => exact lkDecChildOomPost_mono_f h fun H1 Q1 Hq1 h1 => ih h1

private theorem lkRcIsLastRef_stuckSt_false : lkRcIsLastRef lkRcStuckSt = false := by decide

private theorem lkRcIsLastRef_ofNat_eq_one {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 30)
    (hlr : lkRcIsLastRef (BitVec.ofNat 32 n) = true) : n = 1 := by
  unfold lkRcIsLastRef lkRcLastMt at hlr
  simp only [Bool.or_eq_true, beq_iff_eq] at hlr
  rcases hlr with h1 | h2
  · have := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  · have := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    omega

private theorem lkDecRc1_ofNat_f {n : Nat} (hge : 2 ≤ n) (hlt : n < 2 ^ 30) {h : LeanObjHdr}
    (hrc : h.rc = BitVec.ofNat 32 n) : (lkDecRc1 h).rc = BitVec.ofNat 32 (n - 1) := by
  unfold lkDecRc1; rw [hrc]
  have hsh : 1 < (BitVec.ofNat 32 n).toNat ∧ (BitVec.ofNat 32 n).toNat < 2 ^ 31 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [ite_eq_left hsh]
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 32 (n - 1)).toNat = n - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h3 : (1#32 : BitVec 32).toNat = 1 := rfl
  rw [BitVec.toNat_sub, h1, h2, h3]; omega

private theorem lkDecRc1_stuckSt_f {h : LeanObjHdr} (hrc : h.rc = lkRcStuckSt) :
    (lkDecRc1 h).rc = lkRcStuckSt := by
  unfold lkDecRc1; rw [hrc]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hrc

private theorem mem_erase_nodup_f {a b : BitVec 64} {l : List (BitVec 64)} (hnd : l.Nodup) :
    a ∈ l.erase b ↔ a ≠ b ∧ a ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hxb : x = b
    · subst hxb; simp only [List.erase_cons_head, List.mem_cons]
      exact ⟨fun h => ⟨fun he => hxn (he ▸ h), Or.inr h⟩, fun ⟨hne, h⟩ => h.resolve_left hne⟩
    · rw [List.erase_cons_tail (by simp [hxb])]
      simp only [List.mem_cons, ih hnd']
      exact ⟨fun h => h.elim (fun he => ⟨he ▸ hxb, Or.inl he⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩),
        fun ⟨h1, h2⟩ => h2.elim Or.inl (fun h => Or.inr ⟨h1, h⟩)⟩

private theorem length_erase_mem_f {a : BitVec 64} {l : List (BitVec 64)} (hm : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simp [hxa]), List.length_cons, List.length_cons]
      have := ih ((List.mem_cons.mp hm).resolve_left (Ne.symm hxa)); omega

private theorem internalRefsAux_append_f {H : LkHeapMap} {p : BitVec 64}
    (a b : List (BitVec 64)) :
    internalRefsAux H p (a ++ b) = internalRefsAux H p a + internalRefsAux H p b := by
  induction a with
  | nil => simp [internalRefsAux]
  | cons x xs ih => simp [internalRefsAux, ih, Nat.add_assoc]

private theorem tempDagRcInv_childStep {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hc Hqc : LkHeapMap} {Qc remD : List (BitVec 64)}
    {c : BitVec 64} {rest : List (BitVec 64)} {k : Nat}
    (hdag : TempDagWf H0 D B parent)
    (hInv : TempDagRcInv H0 D B parent Hc Hqc Qc remD (c :: rest) k)
    (hCClosed : c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c)
    (hBOnce : B c → c ∉ rest)
    (hBPar : B c → Hc (parent c) = none ∧ Hqc (parent c) = none) :
    LkDecChildOomPost Hc Hqc LkPersistMap.empty Qc c
      (fun H1 Q1 Hq1 => ∃ remD1, TempDagRcInv H0 D B parent H1 Hq1 Q1 remD1 rest k) := by
  unfold LkDecChildOomPost
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0]
    refine ⟨remD, hInv.dNonSc, hInv.remNd, hInv.qNd, hInv.budget, hInv.disjHQ, hInv.remDom,
      hInv.qDom, hInv.qInD, hInv.paySubH, hInv.paySubQ, hInv.bLive,
      fun x hx => hInv.pendInD x (List.mem_cons_of_mem c hx), hInv.chRemInD, hInv.chQInD, ?_⟩
    intro p hp o ho
    have hpc : p ≠ c := by
      have ⟨h1, h2⟩ := hInv.dNonSc p ((hInv.remDom p).mp hp).1
      rintro rfl; rcases h0 with rfl | hs
      · exact h1 rfl
      · rw [hs] at h2; cases h2
    have hct : countPtr p (c :: rest) = countPtr p rest := by simp [countPtr, Ne.symm hpc]
    rw [← hct]; exact hInv.rcCons p hp o ho
  rw [ite_eq_right h0]; simp only [LkPersistMap.empty]
  have ⟨hc0, hcnsT⟩ := not_or.mp h0
  have hcns : isTaggedScalar c = false := Bool.eq_false_iff.mpr hcnsT
  rcases hCClosed hc0 hcns with hDc | hBc
  · have hcRem : c ∈ remD := (hInv.pendInD c List.mem_cons_self hc0 hcns).1 hDc
    obtain ⟨_, eo, hHc⟩ := (hInv.remDom c).mp hcRem
    rw [hHc]; dsimp only
    by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
    · rw [ite_eq_left hlr]
      have hRc1 : eo.hdr.rc = BitVec.ofNat 32 1 ∧
          countPtr c rest = 0 ∧ internalRefsAux Hc c remD = 0 ∧ internalRefsAux Hqc c Qc = 0 := by
        rcases hInv.rcCons c hcRem eo hHc with hst | ⟨n, hpos, hlt, hrc, hsum⟩
        · rw [hst, lkRcIsLastRef_stuckSt_false] at hlr; cases hlr
        · have hn1 : n = 1 := lkRcIsLastRef_ofNat_eq_one hpos hlt (hrc ▸ hlr)
          have hct : countPtr c (c :: rest) = 1 + countPtr c rest := by simp [countPtr]
          rw [hn1, hct] at hsum; exact ⟨hn1 ▸ hrc, by omega, by omega, by omega⟩
      have hcNotRest : c ∉ rest := fun hm => by
        have := countPtr_pos_of_mem hm; omega
      have hHqC : Hqc c = none := (hInv.disjHQ c).resolve_left (by simp [hHc])
      have hcNotQ : c ∉ Qc := fun hm => by
        obtain ⟨_, ho⟩ := (hInv.qDom c).mp hm; rw [hHqC] at ho; cases ho
      have hcNotChH : ∀ q ∈ remD, ∀ o, Hc q = some o → c ∉ o.pay.children := fun q hq o ho hch => by
        have := internalRefsAux_pos_of_child hq ho hch; omega
      have hcNotChQ : ∀ q ∈ Qc, ∀ o, Hqc q = some o → c ∉ o.pay.children := fun q hq o ho hch => by
        have := internalRefsAux_pos_of_child hq ho hch; omega
      constructor
      · -- Branch 1: push `c` onto `Qc`
        let remD' := remD.erase c
        have hlenEr := length_erase_mem_f hcRem
        have hNdRem' : remD'.Nodup := List.Nodup.erase c hInv.remNd
        have hNdQ' : (Qc ++ [c]).Nodup := List.nodup_append.mpr ⟨hInv.qNd, by simp,
          fun x hx y hy he => by
            simp only [List.mem_singleton] at hy; subst hy; subst he; exact hcNotQ hx⟩
        refine ⟨remD', hInv.dNonSc, hNdRem', hNdQ',
          by dsimp only [remD']; rw [List.length_append, List.length_singleton]
             have := hInv.budget; omega,
          fun p => ?_, fun p => ?_, fun p => ?_, fun p hp => ?_, fun p o hDp hpo => ?_,
          fun p o hpo => ?_, fun b hBb => ?_, fun x hx hx0 hxns => ?_,
          fun p hp o ho x hx hDx => ?_, fun p hp o ho x hx hDx => ?_, fun p hp o ho => ?_⟩
        · by_cases hpc : p = c
          · subst hpc; left; simp [LkHeapMap.erase]
          · simp only [LkHeapMap.erase, LkHeapMap.insert, hpc, ↓reduceIte]; exact hInv.disjHQ p
        · rw [mem_erase_nodup_f hInv.remNd, hInv.remDom p]
          by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase]
          · simp [LkHeapMap.erase, hpc]
        · simp only [List.mem_append, List.mem_singleton, hInv.qDom p]
          by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.insert]
          · simp [LkHeapMap.insert, hpc]
        · rcases List.mem_append.mp hp with h1 | h2
          · exact hInv.qInD p h1
          · rw [List.mem_singleton.mp h2]; exact hDc
        · by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hpo
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hpo; exact hInv.paySubH p o hDp hpo
        · by_cases hpc : p = c
          · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hpo
            subst hpo; exact hInv.paySubH c eo hDc hHc
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hpo; exact hInv.paySubQ p o hpo
        · have hbc : b ≠ c := fun h => hdag.disj c hDc (h ▸ hBb)
          obtain ⟨ob, hob, hnl⟩ := hInv.bLive b hBb
          refine ⟨ob, by simp [LkHeapMap.erase, hbc, hob], fun hor => hnl ?_⟩
          rcases hor with h1 | h2
          · left; by_cases hpc : parent b = c
            · subst hpc; simp [LkHeapMap.erase] at h1
            · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at h1; exact h1
          · by_cases hpc : parent b = c
            · left; rw [hpc, hHc]; simp
            · right; simp only [LkHeapMap.insert, hpc, ↓reduceIte] at h2; exact h2
        · have hxc : x ≠ c := fun h => hcNotRest (h ▸ hx)
          have ⟨h1, h2⟩ := hInv.pendInD x (List.mem_cons_of_mem c hx) hx0 hxns
          refine ⟨fun hDx => (mem_erase_nodup_f hInv.remNd).mpr ⟨hxc, h1 hDx⟩, fun hBx => ?_⟩
          obtain ⟨ox, hox, hnl⟩ := h2 hBx
          exact ⟨ox, by simp [LkHeapMap.erase, hxc, hox], hnl⟩
        · obtain ⟨hpc, hpIn⟩ := (mem_erase_nodup_f hInv.remNd).mp hp
          simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho
          have hxc : x ≠ c := fun h => hcNotChH p hpIn o ho (h ▸ hx)
          exact (mem_erase_nodup_f hInv.remNd).mpr ⟨hxc, hInv.chRemInD p hpIn o ho x hx hDx⟩
        · rcases List.mem_append.mp hp with hp1 | hp2
          · have hpc : p ≠ c := fun h => hcNotQ (h ▸ hp1)
            simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho
            have hxc : x ≠ c := fun h => hcNotChQ p hp1 o ho (h ▸ hx)
            exact (mem_erase_nodup_f hInv.remNd).mpr ⟨hxc, hInv.chQInD p hp1 o ho x hx hDx⟩
          · have hpc : p = c := List.mem_singleton.mp hp2; subst p
            simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
            have hxc : x ≠ c := fun h => hcNotChH c hcRem eo hHc (h ▸ hx)
            exact (mem_erase_nodup_f hInv.remNd).mpr ⟨hxc, hInv.chRemInD c hcRem eo hHc x hx hDx⟩
        · obtain ⟨hpc, hpIn⟩ := (mem_erase_nodup_f hInv.remNd).mp hp
          simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho
          rcases hInv.rcCons p hpIn o ho with hst | ⟨n, hpos, hlt, hrc, hsum⟩
          · exact Or.inl hst
          · right; refine ⟨n, hpos, hlt, hrc, ?_⟩
            have hct : countPtr p (c :: rest) = countPtr p rest := by simp [countPtr, Ne.symm hpc]
            have hHsplit := internalRefsAux_split_mem (H := Hc) (p := p) hInv.remNd hcRem hHc
            have hHcongr : internalRefsAux (Hc.erase c) p remD' = internalRefsAux Hc p remD' :=
              internalRefsAux_congr fun q hq => by
                have hqc : q ≠ c := ((mem_erase_nodup_f hInv.remNd).mp hq).1
                simp [LkHeapMap.erase, hqc]
            have hQapp := internalRefsAux_append_f (H := Hqc.insert c eo) (p := p) Qc [c]
            have hQcongr : internalRefsAux (Hqc.insert c eo) p Qc = internalRefsAux Hqc p Qc :=
              internalRefsAux_congr fun q hq => by
                have hqc : q ≠ c := fun h => hcNotQ (h ▸ hq)
                simp [LkHeapMap.insert, hqc]
            have hQc1 : internalRefsAux (Hqc.insert c eo) p [c] = countPtr p eo.pay.children := by
              simp [internalRefsAux, LkHeapMap.insert]
            dsimp only [remD'] at hHcongr ⊢
            rw [hHcongr, hQapp, hQcongr, hQc1]; rw [hct, hHsplit] at hsum; omega
      · -- Branch 2: freeze `c` to `lkRcStuckSt` on OOM
        let eoF : LkHeapObj := { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }
        let H1 := Hc.insert c eoF
        have hChEq : ∀ q ∈ remD, (H1 q).map (fun o => o.pay.children) =
            (Hc q).map (fun o => o.pay.children) := fun q _ => by
          by_cases hqc : q = c
          · subst hqc; simp [H1, eoF, LkHeapMap.insert, hHc]
          · simp [H1, LkHeapMap.insert, hqc]
        refine ⟨remD, hInv.dNonSc, hInv.remNd, hInv.qNd, hInv.budget,
          fun p => ?_, fun p => ?_, hInv.qDom, hInv.qInD, fun p o hDp hpo => ?_, hInv.paySubQ,
          fun b hBb => ?_, fun x hx hx0 hxns => ?_, fun p hp o ho x hx hDx => ?_, hInv.chQInD,
          fun p hp o ho => ?_⟩
        · by_cases hpc : p = c
          · subst p; exact Or.inr hHqC
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte]; exact hInv.disjHQ p
        · rw [hInv.remDom p]; by_cases hpc : p = c
          · subst p; simp [LkHeapMap.insert, hDc, hHc]
          · simp [LkHeapMap.insert, hpc]
        · by_cases hpc : p = c
          · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hpo
            subst hpo; exact hInv.paySubH c eo hDc hHc
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hpo; exact hInv.paySubH p o hDp hpo
        · have hbc : b ≠ c := fun h => hdag.disj c hDc (h ▸ hBb)
          obtain ⟨ob, hob, hnl⟩ := hInv.bLive b hBb
          refine ⟨ob, by simp [LkHeapMap.insert, hbc, hob], fun hor => hnl ?_⟩
          rcases hor with h1 | h2
          · left; by_cases hpc : parent b = c
            · rw [hpc, hHc]; simp
            · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at h1; exact h1
          · exact Or.inr h2
        · have hxc : x ≠ c := fun h => hcNotRest (h ▸ hx)
          have ⟨h1, h2⟩ := hInv.pendInD x (List.mem_cons_of_mem c hx) hx0 hxns
          refine ⟨h1, fun hBx => ?_⟩
          obtain ⟨ox, hox, hnl⟩ := h2 hBx
          exact ⟨ox, by simp [LkHeapMap.insert, hxc, hox], hnl⟩
        · by_cases hpc : p = c
          · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
            subst ho; exact hInv.chRemInD c hcRem eo hHc x hx hDx
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho
            exact hInv.chRemInD p hp o ho x hx hDx
        · by_cases hpc : p = c
          · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
            subst ho; left; rfl
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho
            rcases hInv.rcCons p hp o ho with hst | ⟨n, hpos, hlt, hrc, hsum⟩
            · exact Or.inl hst
            · right; refine ⟨n, hpos, hlt, hrc, ?_⟩
              have hct : countPtr p (c :: rest) = countPtr p rest := by simp [countPtr, Ne.symm hpc]
              rw [internalRefsAux_congr_children hChEq, ← hct]; exact hsum
    · -- Non-last `D c`: decrement RC in place (`Hc.decSharedAt c`)
      rw [ite_eq_right hlr]
      let eoD : LkHeapObj := { eo with hdr := lkDecRc1 eo.hdr }
      have hH1Eq : Hc.decSharedAt c = Hc.insert c eoD := by unfold LkHeapMap.decSharedAt; rw [hHc]
      have hChEq : ∀ q ∈ remD, (Hc.decSharedAt c q).map (fun o => o.pay.children) =
          (Hc q).map (fun o => o.pay.children) := fun q _ => by
        rw [hH1Eq]; by_cases hqc : q = c
        · subst hqc; simp [eoD, LkHeapMap.insert, hHc]
        · simp [LkHeapMap.insert, hqc]
      have hHqC : Hqc c = none := (hInv.disjHQ c).resolve_left (by simp [hHc])
      refine ⟨remD, hInv.dNonSc, hInv.remNd, hInv.qNd, hInv.budget,
        fun p => ?_, fun p => ?_, hInv.qDom, hInv.qInD, fun p o hDp hpo => ?_, hInv.paySubQ,
        fun b hBb => ?_, fun x hx hx0 hxns => ?_, fun p hp o ho x hx hDx => ?_, hInv.chQInD,
        fun p hp o ho => ?_⟩
      · rw [hH1Eq]; by_cases hpc : p = c
        · subst p; exact Or.inr hHqC
        · simp only [LkHeapMap.insert, hpc, ↓reduceIte]; exact hInv.disjHQ p
      · rw [hH1Eq, hInv.remDom p]; by_cases hpc : p = c
        · subst p; simp [LkHeapMap.insert, hDc, hHc]
        · simp [LkHeapMap.insert, hpc]
      · rw [hH1Eq] at hpo; by_cases hpc : p = c
        · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hpo
          subst hpo; exact hInv.paySubH c eo hDc hHc
        · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hpo; exact hInv.paySubH p o hDp hpo
      · have hbc : b ≠ c := fun h => hdag.disj c hDc (h ▸ hBb)
        obtain ⟨ob, hob, hnl⟩ := hInv.bLive b hBb
        refine ⟨ob, by rw [hH1Eq]; simp [LkHeapMap.insert, hbc, hob], fun hor => hnl ?_⟩
        rcases hor with h1 | h2
        · left; rw [hH1Eq] at h1; by_cases hpc : parent b = c
          · rw [hpc, hHc]; simp
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at h1; exact h1
        · exact Or.inr h2
      · have ⟨h1, h2⟩ := hInv.pendInD x (List.mem_cons_of_mem c hx) hx0 hxns
        refine ⟨h1, fun hBx => ?_⟩
        have hxc : x ≠ c := fun h => hdag.disj c hDc (h ▸ hBx)
        obtain ⟨ox, hox, hnl⟩ := h2 hBx
        exact ⟨ox, by rw [hH1Eq]; simp [LkHeapMap.insert, hxc, hox], hnl⟩
      · rw [hH1Eq] at ho; by_cases hpc : p = c
        · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
          subst ho; exact hInv.chRemInD c hcRem eo hHc x hx hDx
        · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho
          exact hInv.chRemInD p hp o ho x hx hDx
      · rw [hH1Eq] at ho; by_cases hpc : p = c
        · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
          subst ho
          rcases hInv.rcCons c hcRem eo hHc with hst | ⟨n, hpos, hlt, hrc, hsum⟩
          · left; exact lkDecRc1_stuckSt_f hst
          · right
            have hn2 : 2 ≤ n := by
              by_cases hn1 : n = 1
              · subst hn1; rw [hrc] at hlr; exact absurd (by decide) hlr
              · omega
            refine ⟨n - 1, by omega, by omega, lkDecRc1_ofNat_f hn2 hlt hrc, ?_⟩
            have hct : countPtr c (c :: rest) = 1 + countPtr c rest := by simp [countPtr]
            rw [internalRefsAux_congr_children hChEq]; rw [hct] at hsum; omega
        · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho
          rcases hInv.rcCons p hp o ho with hst | ⟨n, hpos, hlt, hrc, hsum⟩
          · exact Or.inl hst
          · right; refine ⟨n, hpos, hlt, hrc, ?_⟩
            have hct : countPtr p (c :: rest) = countPtr p rest := by simp [countPtr, Ne.symm hpc]
            rw [internalRefsAux_congr_children hChEq, ← hct]; exact hsum
  · -- `B c`: non-last boundary node decremented once
    obtain ⟨eo, hHc, hnlC⟩ := (hInv.pendInD c List.mem_cons_self hc0 hcns).2 hBc
    rw [hHc]; dsimp only; rw [ite_eq_right (by rw [hnlC]; decide)]
    have hcNotD : ¬ D c := fun hD => hdag.disj c hD hBc
    have hHqC : Hqc c = none := by
      cases hq : Hqc c with
      | none => rfl
      | some oq => exact absurd (hInv.qInD c ((hInv.qDom c).mpr ⟨oq, hq⟩)) hcNotD
    let eoD : LkHeapObj := { eo with hdr := lkDecRc1 eo.hdr }
    have hH1Eq : Hc.decSharedAt c = Hc.insert c eoD := by unfold LkHeapMap.decSharedAt; rw [hHc]
    have hChEq : ∀ q ∈ remD, (Hc.decSharedAt c q).map (fun o => o.pay.children) =
        (Hc q).map (fun o => o.pay.children) := fun q hq => by
      have hqc : q ≠ c := fun h => hcNotD (h ▸ ((hInv.remDom q).mp hq).1)
      rw [hH1Eq]; simp [LkHeapMap.insert, hqc]
    refine ⟨remD, hInv.dNonSc, hInv.remNd, hInv.qNd, hInv.budget,
      fun p => ?_, fun p => ?_, hInv.qDom, hInv.qInD, fun p o hDp hpo => ?_, hInv.paySubQ,
      fun b hBb => ?_, fun x hx hx0 hxns => ?_, fun p hp o ho x hx hDx => ?_, hInv.chQInD,
      fun p hp o ho => ?_⟩
    · rw [hH1Eq]; by_cases hpc : p = c
      · subst p; exact Or.inr hHqC
      · simp only [LkHeapMap.insert, hpc, ↓reduceIte]; exact hInv.disjHQ p
    · rw [hH1Eq, hInv.remDom p]; by_cases hpc : p = c
      · subst p; simp [hcNotD]
      · simp [LkHeapMap.insert, hpc]
    · have hpc : p ≠ c := fun h => hcNotD (h ▸ hDp)
      rw [hH1Eq] at hpo; simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hpo
      exact hInv.paySubH p o hDp hpo
    · by_cases hbc : b = c
      · subst b; refine ⟨eoD, by rw [hH1Eq]; simp [LkHeapMap.insert], fun hor => ?_⟩
        have ⟨hpa1, hpa2⟩ := hBPar hBc
        have hpc : parent c ≠ c := fun h => by rw [h, hHc] at hpa1; cases hpa1
        rcases hor with h1 | h2
        · rw [hH1Eq] at h1; simp only [LkHeapMap.insert, hpc, ↓reduceIte] at h1
          exact absurd hpa1 h1
        · exact absurd hpa2 h2
      · obtain ⟨ob, hob, hnl⟩ := hInv.bLive b hBb
        refine ⟨ob, by rw [hH1Eq]; simp [LkHeapMap.insert, hbc, hob], fun hor => hnl ?_⟩
        rcases hor with h1 | h2
        · left; rw [hH1Eq] at h1; by_cases hpc : parent b = c
          · rw [hpc, hHc]; simp
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at h1; exact h1
        · exact Or.inr h2
    · have ⟨h1, h2⟩ := hInv.pendInD x (List.mem_cons_of_mem c hx) hx0 hxns
      refine ⟨h1, fun hBx => ?_⟩
      have hxc : x ≠ c := fun h => hBOnce hBc (h ▸ hx)
      obtain ⟨ox, hox, hnl⟩ := h2 hBx
      exact ⟨ox, by rw [hH1Eq]; simp [LkHeapMap.insert, hxc, hox], hnl⟩
    · have hpc : p ≠ c := fun h => hcNotD (h ▸ ((hInv.remDom p).mp hp).1)
      rw [hH1Eq] at ho; simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho
      exact hInv.chRemInD p hp o ho x hx hDx
    · have hpc : p ≠ c := fun h => hcNotD (h ▸ ((hInv.remDom p).mp hp).1)
      rw [hH1Eq] at ho; simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho
      rcases hInv.rcCons p hp o ho with hst | ⟨n, hpos, hlt, hrc, hsum⟩
      · exact Or.inl hst
      · right; refine ⟨n, hpos, hlt, hrc, ?_⟩
        have hct : countPtr p (c :: rest) = countPtr p rest := by simp [countPtr, Ne.symm hpc]
        rw [internalRefsAux_congr_children hChEq, ← hct]; exact hsum

private theorem tempDagRcInv_childrenStep {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {cur : BitVec 64} {k : Nat}
    (hdag : TempDagWf H0 D B parent) :
    ∀ {cs : List (BitVec 64)} {Hc Hqc : LkHeapMap} {Qc remD : List (BitVec 64)},
      TempDagRcInv H0 D B parent Hc Hqc Qc remD cs k →
      (∀ c ∈ cs, c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c) →
      (∀ b, B b → cs.count b ≤ 1) →
      (∀ b, B b → b ∈ cs → parent b = cur) →
      Hc cur = none → Hqc cur = none →
      LkDecChildrenOomPost LkPersistMap.empty Hc Qc Hqc cs
        (fun H1 Q1 Hq1 => ∃ remD1, TempDagRcInv H0 D B parent H1 Hq1 Q1 remD1 [] k)
  | [], _, _, _, _, hInv, _, _, _, _, _ => ⟨_, hInv⟩
  | c :: rest, Hc, Hqc, Qc, remD, hInv, hCl, hCnt, hPar, hCurH, hCurHq => by
    have hBOnce : B c → c ∉ rest := fun hBc hmem => by
      have h1 := hCnt c hBc
      have h2 : 1 ≤ rest.count c := List.count_pos_iff.mpr hmem
      simp only [List.count_cons_self] at h1; omega
    have hBPar : B c → Hc (parent c) = none ∧ Hqc (parent c) = none := fun hBc => by
      rw [hPar c hBc List.mem_cons_self]; exact ⟨hCurH, hCurHq⟩
    have hStep := tempDagRcInv_childStep hdag hInv (hCl c List.mem_cons_self) hBOnce hBPar
    -- Also preserve `Hc cur = none` and `Hqc cur = none`
    have hCurPres : LkDecChildOomPost Hc Hqc LkPersistMap.empty Qc c
        (fun H1 Q1 Hq1 => (∃ remD1, TempDagRcInv H0 D B parent H1 Hq1 Q1 remD1 rest k) ∧
          H1 cur = none ∧ Hq1 cur = none) := by
      unfold LkDecChildOomPost at hStep ⊢
      by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
      · rw [ite_eq_left h0] at hStep ⊢; exact ⟨hStep, hCurH, hCurHq⟩
      rw [ite_eq_right h0] at hStep ⊢; simp only [LkPersistMap.empty] at hStep ⊢
      have ⟨hc0, hcnsT⟩ := not_or.mp h0
      have hcns : isTaggedScalar c = false := Bool.eq_false_iff.mpr hcnsT
      have hne : c ≠ cur := fun he => by
        subst he
        rcases hCl c List.mem_cons_self hc0 hcns with hDc | hBc
        · obtain ⟨_, _, hHc⟩ :=
            (hInv.remDom c).mp ((hInv.pendInD c List.mem_cons_self hc0 hcns).1 hDc)
          rw [hCurH] at hHc; cases hHc
        · obtain ⟨_, hHc, _⟩ := (hInv.pendInD c List.mem_cons_self hc0 hcns).2 hBc
          rw [hCurH] at hHc; cases hHc
      cases hHc : Hc c with
      | none => rw [hHc] at hStep; exact False.elim hStep
      | some eo =>
        rw [hHc] at hStep; dsimp only at hStep ⊢
        by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hlr] at hStep ⊢
          exact ⟨⟨hStep.1, by simp [LkHeapMap.erase, Ne.symm hne, hCurH],
              by simp [LkHeapMap.insert, Ne.symm hne, hCurHq]⟩,
            ⟨hStep.2, by simp [LkHeapMap.insert, Ne.symm hne, hCurH], hCurHq⟩⟩
        · rw [ite_eq_right hlr] at hStep ⊢
          exact ⟨hStep,
            by unfold LkHeapMap.decSharedAt; rw [hHc]; simp [LkHeapMap.insert, Ne.symm hne, hCurH],
            hCurHq⟩
    exact lkDecChildOomPost_mono_f hCurPres fun H1 Q1 Hq1 ⟨⟨remD1, hInv1⟩, hC1, hCq1⟩ =>
      tempDagRcInv_childrenStep hdag hInv1 (fun x hx => hCl x (List.mem_cons_of_mem c hx))
        (fun b hBb => by
          have := hCnt b hBb; simp only [List.count_cons] at this; omega)
        (fun b hBb hm => hPar b hBb (List.mem_cons_of_mem c hm)) hC1 hCq1

private theorem tempDagRcInv_worklistDrop {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} (hdag : TempDagWf H0 D B parent) :
    ∀ (k : Nat) (cur : BitVec 64) (o_cur : LkHeapObj) (Hc Hqc : LkHeapMap)
      (Qc remD : List (BitVec 64)),
      D cur → Hc cur = none → Hqc cur = none →
      (∃ o0, H0 cur = some o0 ∧ o_cur.pay = o0.pay) →
      TempDagRcInv H0 D B parent Hc Hqc Qc remD o_cur.pay.children k →
      LkWorklistDropOomSafe LkPersistMap.empty (fun _ => True) k cur o_cur Hc Qc Hqc
  | 0, cur, o_cur, Hc, Hqc, Qc, remD, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩, hInv => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono_f
      (tempDagRcInv_childrenStep hdag hInv
        (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
        (fun b hBb => by
          by_cases hpc : parent b = cur
          · rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hpc ▸ ho0)
          · have hnm : b ∉ o_cur.pay.children := fun hm =>
              hpc (hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hm)).symm
            rw [List.count_eq_zero.mpr hnm]; exact Nat.zero_le 1)
        (fun b hBb hm => (hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hm)).symm)
        hCurH hCurHq)
      fun H1 Q1 Hq1 ⟨remD1, hInv1⟩ => ?_
    have hqNil : Q1 = [] := List.length_eq_zero_iff.mp (by have := hInv1.budget; omega)
    subst hqNil
    have hqEmp : Hq1 = LkHeapMap.empty := by
      funext q; cases hq : Hq1 q with
      | none => rfl
      | some o => exact False.elim (by simpa using (hInv1.qDom q).mpr ⟨o, hq⟩)
    exact ⟨rfl, hqEmp, trivial⟩
  | k + 1, cur, o_cur, Hc, Hqc, Qc, remD, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩, hInv => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono_f
      (tempDagRcInv_childrenStep hdag hInv
        (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
        (fun b hBb => by
          by_cases hpc : parent b = cur
          · rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hpc ▸ ho0)
          · have hnm : b ∉ o_cur.pay.children := fun hm =>
              hpc (hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hm)).symm
            rw [List.count_eq_zero.mpr hnm]; exact Nat.zero_le 1)
        (fun b hBb hm => (hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hm)).symm)
        hCurH hCurHq)
      fun H1 Q1 Hq1 ⟨remD1, hInv1⟩ => ?_
    cases hrev : Q1.reverse with
    | nil =>
      have hqNil : Q1 = [] := by simpa using congrArg List.reverse hrev
      subst hqNil
      have hqEmp : Hq1 = LkHeapMap.empty := by
        funext q; cases hq : Hq1 q with
        | none => rfl
        | some o => exact False.elim (by simpa using (hInv1.qDom q).mpr ⟨o, hq⟩)
      exact Or.inl ⟨rfl, hqEmp, trivial⟩
    | cons nxt revTail =>
      have hqEq : Q1 = revTail.reverse ++ [nxt] := by
        have h0 := congrArg List.reverse hrev
        simp only [List.reverse_reverse, List.reverse_cons] at h0; exact h0
      subst hqEq
      have hNxtMem : nxt ∈ revTail.reverse ++ [nxt] := by simp
      obtain ⟨o_nxt, hNxtHq⟩ := (hInv1.qDom nxt).mp hNxtMem
      have hNdSplit := List.nodup_append.mp hInv1.qNd
      have hNxtNotTail : nxt ∉ revTail.reverse := fun hm =>
        hNdSplit.2.2 nxt hm nxt List.mem_cons_self rfl
      have hNxtD : D nxt := hInv1.qInD nxt hNxtMem
      have hNxtH1 : H1 nxt = none := (hInv1.disjHQ nxt).resolve_right (by simp [hNxtHq])
      obtain ⟨oN0, hoN0, hNpay⟩ := hInv1.paySubQ nxt o_nxt hNxtHq
      have hInvNext : TempDagRcInv H0 D B parent H1 (Hq1.erase nxt) revTail.reverse remD1
          o_nxt.pay.children k := by
        refine ⟨hInv1.dNonSc, hInv1.remNd, hNdSplit.1,
          by have := hInv1.budget; rw [List.length_append, List.length_singleton] at this; omega,
          fun p => ?_, hInv1.remDom, fun p => ?_, fun p hp => hInv1.qInD p (by simp [hp]),
          hInv1.paySubH, fun p o hpo => ?_, fun b hBb => ?_,
          fun c hc hc0 hcns => ?_, hInv1.chRemInD, fun p hp o ho x hx hDx => ?_,
          fun p hp o ho => ?_⟩
        · by_cases hpn : p = nxt
          · subst hpn; right; simp [LkHeapMap.erase]
          · simp only [LkHeapMap.erase, hpn, ↓reduceIte]; exact hInv1.disjHQ p
        · by_cases hpn : p = nxt
          · subst hpn; simp [LkHeapMap.erase, hNxtNotTail]
          · have hd := hInv1.qDom p
            simp only [List.mem_append, List.mem_singleton, hpn, or_false] at hd
            simp [LkHeapMap.erase, hpn, hd]
        · by_cases hpn : p = nxt
          · subst hpn; simp [LkHeapMap.erase] at hpo
          · simp only [LkHeapMap.erase, hpn, ↓reduceIte] at hpo; exact hInv1.paySubQ p o hpo
        · obtain ⟨ob, hob, hnl⟩ := hInv1.bLive b hBb
          refine ⟨ob, hob, fun hor => hnl ?_⟩
          rcases hor with h1 | h2
          · exact Or.inl h1
          · right; by_cases hpn : parent b = nxt
            · rw [hpn, hNxtHq]; simp
            · simp only [LkHeapMap.erase, hpn, ↓reduceIte] at h2; exact h2
        · refine ⟨fun hDc => hInv1.chQInD nxt hNxtMem o_nxt hNxtHq c hc hDc, fun hBc => ?_⟩
          have hpEq : parent c = nxt :=
            (hdag.b_unique_parent c nxt oN0 hBc hNxtD hoN0 (hNpay ▸ hc)).symm
          obtain ⟨ob, hob, hnl⟩ := hInv1.bLive c hBc
          exact ⟨ob, hob, hnl (Or.inr (by rw [hpEq, hNxtHq]; simp))⟩
        · have hpn : p ≠ nxt := fun h => hNxtNotTail (h ▸ hp)
          simp only [LkHeapMap.erase, hpn, ↓reduceIte] at ho
          exact hInv1.chQInD p (by simp [hp]) o ho x hx hDx
        · rcases hInv1.rcCons p hp o ho with hst | ⟨n, hpos, hlt, hrc, hsum⟩
          · exact Or.inl hst
          · right; refine ⟨n, hpos, hlt, hrc, ?_⟩
            have hQapp := internalRefsAux_append_f (H := Hq1) (p := p) revTail.reverse [nxt]
            have hQcongr : internalRefsAux (Hq1.erase nxt) p revTail.reverse =
                internalRefsAux Hq1 p revTail.reverse :=
              internalRefsAux_congr fun q hq => by
                have hqn : q ≠ nxt := fun h => hNxtNotTail (h ▸ hq)
                simp [LkHeapMap.erase, hqn]
            have hQn1 : internalRefsAux Hq1 p [nxt] = countPtr p o_nxt.pay.children := by
              simp [internalRefsAux, hNxtHq]
            rw [hQcongr]; rw [hQapp, hQn1] at hsum
            simp only [countPtr, Nat.zero_add] at hsum; omega
      exact Or.inr ⟨revTail.reverse, nxt, o_nxt, rfl, hNxtHq,
        tempDagRcInv_worklistDrop hdag k nxt o_nxt H1 (Hq1.erase nxt) revTail.reverse remD1
          hNxtD hNxtH1 (by simp [LkHeapMap.erase]) ⟨oN0, hoN0, hNpay⟩ hInvNext⟩

public section

/-- **General Finite-DAG Unconditional OOM-Safe Drop (`tempDagRcWf_worklistDropOomSafe`):**
given ANY `TempDagWf H D B parent` whose `D`-nodes (`dAddrs`) satisfy exact RC conservation with
root `root` (`rc(x) = (if x = root then 1 else 0) + internalRefsAux H x dAddrs`), proves
unconditionally that `LkWorklistDropOomSafe LkPersistMap.empty (fun _ => True) dAddrs.length
root o_root (H.erase root) [] LkHeapMap.empty` holds! -/
theorem tempDagRcWf_worklistDropOomSafe {H : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {dAddrs : List (BitVec 64)} {root : BitVec 64}
    {o_root : LkHeapObj}
    (hdag : TempDagWf H D B parent)
    (hdNonSc : ∀ p, D p → p ≠ 0#64 ∧ isTaggedScalar p = false)
    (hdNd : dAddrs.Nodup) (hdDom : ∀ p, p ∈ dAddrs ↔ D p)
    (hRoot : H root = some o_root) (hRootLast : lkRcIsLastRef o_root.hdr.rc = true)
    (hDroot : D root)
    (hDin : ∀ x, D x → ∃ o, H x = some o)
    (hRc : ∀ p ∈ dAddrs, ∀ o, H p = some o →
      ∃ n : Nat, 0 < n ∧ n < 2 ^ 30 ∧ o.hdr.rc = BitVec.ofNat 32 n ∧
        n = (if p = root then 1 else 0) + internalRefsAux H p dAddrs) :
    LkWorklistDropOomSafe LkPersistMap.empty (fun _ => True) dAddrs.length root o_root
      (H.erase root) [] LkHeapMap.empty := by
  have hRootMem : root ∈ dAddrs := (hdDom root).mpr hDroot
  have hRootZero : internalRefsAux H root dAddrs = 0 := by
    obtain ⟨n, hpos, hlt, hrc, hsum⟩ := hRc root hRootMem o_root hRoot
    have hn1 : n = 1 := lkRcIsLastRef_ofNat_eq_one hpos hlt (hrc ▸ hRootLast)
    rw [hn1, ite_eq_left rfl] at hsum; omega
  have hNoChRoot : ∀ q ∈ dAddrs, ∀ o, H q = some o → root ∉ o.pay.children :=
    fun q hq o ho hch => by
    have := internalRefsAux_pos_of_child hq ho hch; omega
  let rem0 := dAddrs.erase root
  have hlen0 := length_erase_mem_f hRootMem
  have hInv0 : TempDagRcInv H D B parent (H.erase root) LkHeapMap.empty [] rem0
      o_root.pay.children dAddrs.length := by
    refine ⟨hdNonSc, List.Nodup.erase root hdNd, List.nodup_nil,
      by dsimp only [rem0]; simp only [List.length_nil, Nat.add_zero]; omega,
      fun _ => Or.inr rfl, fun p => ?_, fun p => by simp [LkHeapMap.empty],
      (fun _ h => by cases h), fun p o _ hpo => ?_, (fun _ _ h => by simp [LkHeapMap.empty] at h),
      fun b hBb => ?_, fun c hc hc0 hcns => ?_, fun p hp o ho c hc hDc => ?_,
      (fun _ h => by cases h), fun p hp o ho => ?_⟩
    · rw [mem_erase_nodup_f hdNd, hdDom p]
      by_cases hpr : p = root
      · subst hpr; simp [LkHeapMap.erase]
      · simp only [LkHeapMap.erase, hpr, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        exact ⟨fun hD => ⟨hD, hDin p hD⟩, fun ⟨hD, _⟩ => hD⟩
    · by_cases hpr : p = root
      · subst hpr; simp [LkHeapMap.erase] at hpo
      · simp only [LkHeapMap.erase, hpr, ↓reduceIte] at hpo; exact ⟨o, hpo, rfl⟩
    · have hbr : b ≠ root := fun h => hdag.disj root hDroot (h ▸ hBb)
      obtain ⟨ob, hob, hnl⟩ := hdag.b_not_last b hBb
      exact ⟨ob, by simp [LkHeapMap.erase, hbr, hob], fun _ => hnl⟩
    · refine ⟨fun hDc => (mem_erase_nodup_f hdNd).mpr
        ⟨fun h => hNoChRoot root hRootMem o_root hRoot (h ▸ hc), (hdDom c).mpr hDc⟩, fun hBc => ?_⟩
      have hcr : c ≠ root := fun h => hdag.disj root hDroot (h ▸ hBc)
      obtain ⟨oc, hoc, hnl⟩ := hdag.b_not_last c hBc
      exact ⟨oc, by simp [LkHeapMap.erase, hcr, hoc], hnl⟩
    · obtain ⟨hpr, hpIn⟩ := (mem_erase_nodup_f hdNd).mp hp
      simp only [LkHeapMap.erase, hpr, ↓reduceIte] at ho
      exact (mem_erase_nodup_f hdNd).mpr
        ⟨fun h => hNoChRoot p hpIn o ho (h ▸ hc), (hdDom c).mpr hDc⟩
    · obtain ⟨hpr, hpIn⟩ := (mem_erase_nodup_f hdNd).mp hp
      simp only [LkHeapMap.erase, hpr, ↓reduceIte] at ho
      obtain ⟨n, hpos, hlt, hrc, hsum⟩ := hRc p hpIn o ho
      right; refine ⟨n, hpos, hlt, hrc, ?_⟩
      have hsp := internalRefsAux_split_mem (H := H) (p := p) hdNd hRootMem hRoot
      have hcg : internalRefsAux (H.erase root) p rem0 = internalRefsAux H p rem0 :=
        internalRefsAux_congr fun q hq => by
          have hqr : q ≠ root := ((mem_erase_nodup_f hdNd).mp hq).1
          simp [LkHeapMap.erase, hqr]
      rw [ite_eq_right hpr, Nat.zero_add, hsp] at hsum
      simp only [internalRefsAux, Nat.add_zero, hcg]; exact hsum
  exact tempDagRcInv_worklistDrop hdag dAddrs.length root o_root (H.erase root) LkHeapMap.empty []
    rem0 hDroot (by simp [LkHeapMap.erase]) rfl ⟨o_root, hRoot, rfl⟩ hInv0

/-! ## 2. `SfZoneFresh` Exact-RC Fresh-Allocation Tracker -/

/-- Reverse-topological ordering of freshly allocated nodes (`x :: xs` means `x` was allocated AFTER
every `q ∈ xs`, so neither `x` nor any `q ∈ xs` points to `x`). -/
@[expose] def TopoFresh (H : LkHeapMap) : List (BitVec 64) → Prop
  | [] => True
  | x :: xs =>
      (∀ o, H x = some o → x ∉ o.pay.children) ∧
      (∀ q ∈ xs, ∀ o, H q = some o → x ∉ o.pay.children) ∧
      TopoFresh H xs

private theorem topoFresh_congr_children {H1 H2 : LkHeapMap} :
    ∀ {ds : List (BitVec 64)},
      (∀ q ∈ ds, (H1 q).map (fun o => o.pay.children) = (H2 q).map (fun o => o.pay.children)) →
      TopoFresh H1 ds → TopoFresh H2 ds
  | [], _, _ => trivial
  | x :: xs, heq, ⟨hx, hxs, ht⟩ => by
    refine ⟨fun o ho => ?_, fun q hq o ho => ?_,
      topoFresh_congr_children (fun q hq => heq q (List.mem_cons_of_mem x hq)) ht⟩
    · have h0 := heq x List.mem_cons_self; rw [ho] at h0
      cases h1 : H1 x with
      | none => rw [h1] at h0; cases h0
      | some o1 =>
        rw [h1] at h0; simp only [Option.map_some, Option.some.injEq] at h0
        rw [← h0]; exact hx o1 h1
    · have h0 := heq q (List.mem_cons_of_mem x hq); rw [ho] at h0
      cases h1 : H1 q with
      | none => rw [h1] at h0; cases h0
      | some o1 =>
        rw [h1] at h0; simp only [Option.map_some, Option.some.injEq] at h0
        rw [← h0]; exact hxs q hq o1 h1

private theorem topoFresh_sub_D {H : LkHeapMap} {D : BitVec 64 → Prop} :
    ∀ {ds : List (BitVec 64)},
      TopoFresh H ds →
      (∀ x ∈ ds, D x → ∀ o, H x = some o → ∀ y ∈ o.pay.children, y ∈ ds → D y) →
      (∀ y ∈ ds, D y ∨ 0 < internalRefsAux H y ds) →
      ∀ y ∈ ds, D y
  | [], _, _, _, _, hy => by cases hy
  | x :: xs, ⟨hSelf, hLater, hTail⟩, hClosed, hReach, y, hy => by
    have hDx : D x := by
      have h0 : internalRefsAux H x (x :: xs) = 0 := by
        dsimp only [internalRefsAux]
        have h1 : (match H x with | some o => countPtr x o.pay.children | none => 0) = 0 := by
          cases hx : H x with
          | none => rfl
          | some o => exact countPtr_zero_of_not_mem (hSelf o hx)
        have h2 : internalRefsAux H x xs = 0 := internalRefsAux_zero_of_no_child hLater
        exact Nat.add_eq_zero_iff.mpr ⟨h1, h2⟩
      rcases hReach x List.mem_cons_self with hD | hPos
      · exact hD
      · omega
    rcases List.mem_cons.mp hy with rfl | hyXs
    · exact hDx
    · refine topoFresh_sub_D hTail
        (fun a ha hDa o ho b hb hbXs =>
          hClosed a (List.mem_cons_of_mem x ha) hDa o ho b hb (List.mem_cons_of_mem x hbXs))
        (fun b hb => ?_) y hyXs
      rcases hReach b (List.mem_cons_of_mem x hb) with hDb | hPos
      · exact Or.inl hDb
      · dsimp only [internalRefsAux] at hPos
        cases hx : H x with
        | none => rw [hx, Nat.zero_add] at hPos; exact Or.inr hPos
        | some ox =>
          rw [hx] at hPos; dsimp only at hPos
          by_cases hc : 0 < countPtr b ox.pay.children
          · exact Or.inl (hClosed x List.mem_cons_self hDx ox hx b (mem_of_countPtr_pos hc)
              (List.mem_cons_of_mem x hb))
          · exact Or.inr (by omega)

@[expose] def StRcOk (rc : BitVec 32) : Prop :=
  (0 < rc.toNat ∧ rc.toNat < 2 ^ 31) ∨ rc = lkRcStuckSt

private theorem stRcOk_inc1 {h : LeanObjHdr} (hs : StRcOk h.rc) : StRcOk (lkIncRcN h 1).rc := by
  have hst : lkRcStuckSt.toNat = 0x80010000 := rfl
  unfold lkIncRcN
  rcases hs with ⟨hpos, hlt⟩ | hstEq
  · have hne0 : h.rc ≠ 0#32 := fun he => by
      have := congrArg BitVec.toNat he
      rw [show (0#32 : BitVec 32).toNat = 0 from rfl] at this; omega
    have h1 : ¬ (1 = 0 ∨ h.rc = 0#32) := by rintro (h0 | h0); cases h0; exact hne0 h0
    rw [ite_eq_right h1, ite_eq_left hlt]
    by_cases hlt2 : h.rc.toNat + 1 < 2 ^ 31
    · rw [ite_eq_left hlt2]; left
      dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [ite_eq_right hlt2]; exact Or.inr rfl
  · rw [hstEq]
    have h1 : ¬ (1 = 0 ∨ lkRcStuckSt = 0#32) := by decide
    have h2 : ¬ lkRcStuckSt.toNat < 2 ^ 31 := by rw [hst]; omega
    have h3 : lkRcStuckSt.toNat ≤ lkRcSticky.toNat := by decide
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; exact Or.inr hstEq

private theorem stRcOk_dec1 {h : LeanObjHdr} (hs : StRcOk h.rc) (hnl : lkRcIsLastRef h.rc = false) :
    (lkDecRc1 h).rc = 1#32 ∨ lkRcIsLastRef (lkDecRc1 h).rc = false := by
  have hst : lkRcStuckSt.toNat = 0x80010000 := rfl
  have hlm : lkRcLastMt.toNat = 0xFFFFFFFF := rfl
  unfold lkDecRc1
  rcases hs with ⟨hpos, hlt⟩ | hstEq
  · have hne1 : h.rc.toNat ≠ 1 := fun he => by
      have : h.rc = 1#32 := BitVec.eq_of_toNat_eq he
      rw [this] at hnl; exact absurd hnl (by decide)
    have hc : 1 < h.rc.toNat ∧ h.rc.toNat < 2 ^ 31 := ⟨by omega, hlt⟩
    rw [ite_eq_left hc]; dsimp only
    have hsub : (h.rc - 1#32).toNat = h.rc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by show 1 ≤ h.rc.toNat; omega)]; rfl
    by_cases h2 : h.rc.toNat = 2
    · left; exact BitVec.eq_of_toNat_eq (by rw [hsub, h2]; rfl)
    · right; unfold lkRcIsLastRef
      have hn1 : (h.rc - 1#32 == 1#32) = false := beq_false_of_ne fun he => by
        have := congrArg BitVec.toNat he
        rw [hsub, show (1#32 : BitVec 32).toNat = 1 from rfl] at this; omega
      have hnm : (h.rc - 1#32 == lkRcLastMt) = false := beq_false_of_ne fun he => by
        have := congrArg BitVec.toNat he; rw [hsub, hlm] at this; omega
      rw [hn1, hnm]; rfl
  · rw [hstEq]
    have hc1 : ¬ (1 < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 2 ^ 31) := by decide
    have hc2 : ¬ (lkRcStickyDrop.toNat < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 0xFFFFFFFF) := by
      decide
    rw [ite_eq_right hc1, ite_eq_right hc2]; right; rw [hstEq]; decide

/-- Exact-RC fresh-allocation certificate on `SfZoneCore rt H raw ⋆ F`: tracks every pointer
allocated outside `live0` (`dAddrs`) in reverse-topological order (`TopoFresh`) with exact
root-bag RC conservation `o.hdr.rc = freshRoots p + internalRefsAux H p dAddrs`, exact boundary
inc-set `ModOld`, and exact old-child edge predicate `Ext`! -/
@[expose] def SfZoneFresh (rt : BitVec 64) (H0 : LkHeapMap) (live0 : AllocMap) (raw : RawMap)
    (F : Mem 64 → Prop) (ModOld : BitVec 64 → Prop) (Ext : BitVec 64 → BitVec 64 → Prop)
    (freshRoots : Bag) (m : Mem 64) : Prop :=
  ∃ (H : LkHeapMap) (w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty)
    (dAddrs : List (BitVec 64)),
    dAddrs.Nodup ∧
    TopoFresh H dAddrs ∧
    (∀ q c, live0 q = some c → w.live q = some c) ∧
    (∀ q, q ∈ dAddrs ↔ live0 q = none ∧ ∃ o, H q = some o) ∧
    (∀ q o, H0 q = some o → live0 q ≠ none ∧
      ∃ o', H q = some o' ∧ o'.cap = o.cap ∧ o'.pay = o.pay ∧
        o'.hdr.tag = o.hdr.tag ∧ o'.hdr.other = o.hdr.other ∧ o'.hdr.csSz = o.hdr.csSz ∧
        (o.hdr.rc = 1#32 → StRcOk o'.hdr.rc)) ∧
    (∀ q, live0 q ≠ none → ¬ ModOld q → H q = H0 q) ∧
    (∀ q, ModOld q → ∀ o0, H0 q = some o0 → ∃ o', H q = some o' ∧ lkRcIsLastRef o'.hdr.rc = false) ∧
    (∀ q c, raw q = some c → live0 q ≠ none) ∧
    (0 < w.rm.delCap → live0 w.rm.delStack ≠ none) ∧
    (∀ q o d lc, H q = some o → o.pay.mpzBuf? = some (d, lc) → live0 d ≠ none) ∧
    (∀ p ∈ dAddrs, ∀ o, H p = some o → ∀ c ∈ o.pay.children,
      c = 0#64 ∨ isTaggedScalar c = true ∨ ∃ oc, H c = some oc) ∧
    (∀ p ∈ dAddrs, ∀ o, H p = some o → ∀ c ∈ o.pay.children,
      c ≠ 0#64 → isTaggedScalar c = false → live0 c ≠ none →
      Ext p c ∧ countPtr c o.pay.children ≤ 1 ∧
      ∃ oc, H c = some oc ∧ lkRcIsLastRef oc.hdr.rc = false) ∧
    (∀ p ∈ dAddrs, ∀ o, H p = some o →
      ∃ n : Nat, 0 < n ∧ n < 2 ^ 30 ∧ o.hdr.rc = BitVec.ofNat 32 n ∧
        n = freshRoots p + internalRefsAux H p dAddrs) ∧
    (∀ q, 0 < freshRoots q → q ∈ dAddrs) ∧
    (w.mem ⋆ F) m

theorem sfZoneFresh_mono {rt : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap} {raw : RawMap}
    {F : Mem 64 → Prop} {M1 M2 : BitVec 64 → Prop} {E1 E2 : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {m : Mem 64}
    (hM : ∀ q, M1 q → M2 q) (hM2 : ∀ q, M2 q → ¬ M1 q → ∀ o0, H0 q = some o0 → False)
    (hE : ∀ x c, E1 x c → E2 x c)
    (hF : SfZoneFresh rt H0 live0 raw F M1 E1 fr m) :
    SfZoneFresh rt H0 live0 raw F M2 E2 fr m := by
  rcases hF with ⟨H, w, ds, hnd, htopo, hlv0, hdom, hSub0, hUnm, hMnl, hRaw0, hDs0, hMpz0,
    hChL, hExt, hRc, hFrD, hmem⟩
  exact ⟨H, w, ds, hnd, htopo, hlv0, hdom, hSub0,
    fun q hlv hnm2 => hUnm q hlv fun hm1 => hnm2 (hM q hm1),
    fun q hm2 o0 ho0 => by
      by_cases hm1 : M1 q
      · exact hMnl q hm1 o0 ho0
      · exact False.elim (hM2 q hm2 hm1 o0 ho0),
    hRaw0, hDs0, hMpz0, hChL,
    fun p hp o ho c hc hc0 hcns hlv =>
      let ⟨he1, hle, hnl⟩ := hExt p hp o ho c hc hc0 hcns hlv
      ⟨hE p c he1, hle, hnl⟩,
    hRc, hFrD, hmem⟩

theorem sfZoneFresh_mono_ext {rt : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap} {raw : RawMap}
    {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E1 E2 : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {m : Mem 64}
    (hE : ∀ x c, E1 x c → E2 x c)
    (hF : SfZoneFresh rt H0 live0 raw F M E1 fr m) :
    SfZoneFresh rt H0 live0 raw F M E2 fr m :=
  sfZoneFresh_mono (fun _ h => h) (fun _ h hn => absurd h hn) hE hF

theorem sfZoneFresh_refl {rt : BitVec 64} {H0 : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} (h : (SfZoneCore rt H0 raw ⋆ F) m) :
    ∃ live0, (∀ q o, H0 q = some o → live0 q ≠ none) ∧
      (∃ regs0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m) ∧
      SfZoneFresh rt H0 live0 raw F (fun _ => False) (fun _ _ => False) bagEmpty m := by
  obtain ⟨mZ, mF, hu, hd, ⟨w, hw⟩, hF⟩ := sep_iff.mp h
  have hmem : (w.mem ⋆ F) m := sep_iff.mpr ⟨mZ, mF, hu, hd, hw, hF⟩
  have hH0Lv : ∀ q o, H0 q = some o → w.live q ≠ none := fun q o ho he => by
    rw [(w.objWf q o (Or.inl ho)).2.2.2.2.1] at he; cases he
  refine ⟨w.live, hH0Lv, ⟨w.regs, _, by dsimp only [LkDecodeZoneData.mem] at hmem; fperm hmem⟩,
    H0, w, [], List.nodup_nil, trivial, fun _ _ h => h,
    fun q => ⟨(fun hm => by cases hm), fun ⟨h0, o, ho⟩ => absurd h0 (hH0Lv q o ho)⟩,
    fun q o ho => ⟨hH0Lv q o ho, o, ho, rfl, rfl, rfl, rfl, rfl,
      fun h1 => Or.inl (by rw [h1]; decide : 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31)⟩,
    (fun _ _ _ => rfl), (fun _ h => False.elim h),
    (fun q c hqc he => by rw [w.rawInLive q c hqc] at he; cases he),
    (fun hpos he => by rw [(w.capPos hpos).2.1] at he; cases he),
    (fun q o d lc hqo hmb he => by
      rw [((w.objWf q o (Or.inl hqo)).2.2.2.2.2.2.2 d lc hmb).2.2] at he; cases he),
    (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by simp [bagEmpty] at h), hmem⟩

theorem sfZoneFresh_same_live {rt : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {regs regs' : List RegionEntry}
    {live : AllocMap} {m m' mR : Mem 64}
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
    SfZoneFresh rt H0 live0 raw F M E fr m' := by
  rcases hF with ⟨H, w, ds, hnd, htopo, hlv0, hdom, hSub0, hUnm, hMnl, hRaw0, hDs0, hMpz0,
    hChL, hExt, hRc, hFrD, hmem⟩
  have h1 : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    dsimp only [LkDecodeZoneData.mem] at hmem; fperm hmem
  obtain ⟨mA, hmA, hRestA⟩ := sep_tighten_r h1
  obtain ⟨rfl, rfl, hEqA⟩ := multiHeapInv_det_split hmA hm
  subst hEqA
  let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty := { w with regs := regs' }
  refine ⟨H, w', ds, hnd, htopo, hlv0, hdom, hSub0, hUnm, hMnl, hRaw0, hDs0, hMpz0,
    hChL, hExt, hRc, hFrD, ?_⟩
  have h2 := sep_mono_r (fun _ h => h ▸ hRestA) hm'
  dsimp only [LkDecodeZoneData.mem, w']; fperm h2

private theorem lkHeapObjsMem_insert_not_mem_f (H : LkHeapMap) (p : BitVec 64) (o : LkHeapObj) :
    ∀ (xs : List (BitVec 64)), p ∉ xs → lkHeapObjsMem (H.insert p o) xs = lkHeapObjsMem H xs
  | [], _ => rfl
  | x :: xs, h => by
    have hne : p ≠ x := fun he => h (he ▸ List.mem_cons_self)
    have htl : p ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
    simp only [lkHeapObjsMem, LkHeapMap.insert, Ne.symm hne, ↓reduceIte,
      lkHeapObjsMem_insert_not_mem_f H p o xs htl]

private theorem multiHeap_rtMeta_det_f {rt : BitVec 64} {r1 r2 : List RegionEntry}
    {l1 l2 : AllocMap} {rm1 rm2 : LkRtMeta} {m1 m2 m : Mem 64}
    (h1 : ((MultiHeapInv rt r1 l1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq m1) m)
    (h2 : ((MultiHeapInv rt r2 l2 ⋆ lkRtMetaMem rt rm2) ⋆ Eq m2) m) :
    r1 = r2 ∧ l1 = l2 ∧
    rm1.delStack = rm2.delStack ∧
    BitVec.ofNat 64 rm1.delLen = BitVec.ofNat 64 rm2.delLen ∧
    BitVec.ofNat 64 rm1.delCap = BitVec.ofNat 64 rm2.delCap ∧
    BitVec.ofNat 64 rm1.liveObjs = BitVec.ofNat 64 rm2.liveObjs ∧
    BitVec.ofNat 64 rm1.liveMpzLimbs = BitVec.ofNat 64 rm2.liveMpzLimbs ∧
    (∀ a, lkRtMetaMem rt { rm1 with liveObjs := a } = lkRtMetaMem rt { rm2 with liveObjs := a }) ∧
    m1 = m2 := by
  obtain ⟨mA1, hM1, hR1⟩ := sep_tighten_r
    (by fperm h1 : (MultiHeapInv rt r1 l1 ⋆ (lkRtMetaMem rt rm1 ⋆ Eq m1)) m)
  obtain ⟨mA2, hM2, hR2⟩ := sep_tighten_r
    (by fperm h2 : (MultiHeapInv rt r2 l2 ⋆ (lkRtMetaMem rt rm2 ⋆ Eq m2)) m)
  obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hM1 hM2
  subst hAEq
  have hDet64 : ∀ {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ R1) mA1 → (cell64 a v2 ⋆ R2) mA1 → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have hUn1 := hR1; have hUn2 := hR2
  unfold lkRtMetaMem at hUn1 hUn2
  have hds : rm1.delStack = rm2.delStack := hDet64 (by fperm hUn1) (by fperm hUn2)
  have hdl : BitVec.ofNat 64 rm1.delLen = BitVec.ofNat 64 rm2.delLen :=
    hDet64 (by fperm hUn1) (by fperm hUn2)
  have hdc : BitVec.ofNat 64 rm1.delCap = BitVec.ofNat 64 rm2.delCap :=
    hDet64 (by fperm hUn1) (by fperm hUn2)
  have hlo : BitVec.ofNat 64 rm1.liveObjs = BitVec.ofNat 64 rm2.liveObjs :=
    hDet64 (by fperm hUn1) (by fperm hUn2)
  have hlm : BitVec.ofNat 64 rm1.liveMpzLimbs = BitVec.ofNat 64 rm2.liveMpzLimbs :=
    hDet64 (by fperm hUn1) (by fperm hUn2)
  have hlk : BitVec.ofNat 64 rm1.oomDrops = BitVec.ofNat 64 rm2.oomDrops :=
    hDet64 (by fperm hUn1) (by fperm hUn2)
  have hfd : ∀ rm : LkRtMeta, HasFixedDom (lkRtMetaMem rt rm)
      (fun k => (((((∃ i < 8, k = (rt + 1552#64) + BitVec.ofNat 64 i) ∨
        (∃ i < 8, k = (rt + 1560#64) + BitVec.ofNat 64 i)) ∨
        (∃ i < 8, k = (rt + 1568#64) + BitVec.ofNat 64 i)) ∨
        (∃ i < 8, k = (rt + 1576#64) + BitVec.ofNat 64 i)) ∨
        (∃ i < 8, k = (rt + 1584#64) + BitVec.ofNat 64 i)) ∨
        (∃ i < 8, k = (rt + 1592#64) + BitVec.ofNat 64 i)) := fun rm mx hmx k => by
    unfold lkRtMetaMem at hmx
    exact hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_sep (hasFixedDom_cell64 (rt + 1552#64) _) (hasFixedDom_cell64 (rt + 1560#64) _))
      (hasFixedDom_cell64 (rt + 1568#64) _)) (hasFixedDom_cell64 (rt + 1576#64) _))
      (hasFixedDom_cell64 (rt + 1584#64) _)) (hasFixedDom_cell64 (rt + 1592#64) _) mx hmx k
  refine ⟨rfl, rfl, hds, hdl, hdc, hlo, hlm, fun a => ?_,
    sep_fixedDom_cancel (hfd rm1) (hfd rm2) hR1 hR2⟩
  unfold lkRtMetaMem; rw [hds, hdl, hdc, hlm, hlk]

private theorem sfZoneFresh_insert_fresh {rt p : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E E' : BitVec 64 → BitVec 64 → Prop}
    {fr fr' : Bag} {o : LkHeapObj}
    {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {m m' mR : Mem 64}
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hpal : p.toNat % 16 = 0)
    (hrc1 : o.hdr.rc = 1#32) (hwfO : o.pay.Wf o.hdr o.cap) (hcsO : LkObjCsSzWf o)
    (hmpz : o.pay.mpzBuf? = none)
    (hmpzWf : ∀ ma ms md ls lc, o.pay = .mpz ma ms md ls lc →
      ls.length < 2 ^ 31 ∧ ma.toNat < 2 ^ 31 ∧ (md ≠ 0#64 → ms.toNat = ls.length ∧ 0 < ls.length))
    (hfresh : live p = none)
    (hChLive : ∀ c ∈ o.pay.children,
      c = 0#64 ∨ isTaggedScalar c = true ∨ 0 < fr c ∨ ∃ oc, H0 c = some oc)
    (hOldCh : ∀ c ∈ o.pay.children, c ≠ 0#64 → isTaggedScalar c = false → live0 c ≠ none →
      E' p c ∧ countPtr c o.pay.children ≤ 1 ∧ M c ∧ ∃ oc, H0 c = some oc)
    (hEsub : ∀ x c, E x c → E' x c)
    (hCons : ∀ q, q ≠ 0#64 → isTaggedScalar q = false → live0 q = none →
      countPtr q o.pay.children ≤ fr q)
    (hFrEq : ∀ q, (q = p → fr' q = 1) ∧
      (q ≠ p → q ≠ 0#64 → isTaggedScalar q = false → live0 q = none →
        fr' q = fr q - countPtr q o.pay.children) ∧
      (q ≠ p → (q = 0#64 ∨ isTaggedScalar q = true ∨ live0 q ≠ none) → fr' q = 0))
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      o.atPtr p ⋆ Eq mR) m') :
    SfZoneFresh rt H0 live0 raw F M E' fr' m' ∧ live0 p = none := by
  rcases hF with ⟨H, w, ds, hnd, htopo, hlv0, hdom, hSub0, hUnm, hMnl, hRaw0, hDs0, hMpz0,
    hChL, hExt, hRc, hFrD, hmem⟩
  have h1 : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    dsimp only [LkDecodeZoneData.mem] at hmem; fperm hmem
  have h2 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m := by fperm hm
  obtain ⟨mR1, hm1T, hRest1⟩ := sep_tighten_r h1
  obtain ⟨rfl, rfl, hDsEq, hDlEq, hDcEq, hLoEq0, _, hMetaEq, hREq⟩ := multiHeap_rtMeta_det_f hm1T h2
  subst hREq
  have hp_lv0 : live0 p = none := by
    cases hl : live0 p with
    | none => rfl
    | some c => have := hlv0 p c hl; rw [hfresh] at this; cases this
  have hp_notA : p ∉ w.addrs := fun h => by
    obtain ⟨eo, heo⟩ := (w.domH p).mpr h
    have := (w.objWf p eo (Or.inl heo)).2.2.2.2.1; rw [hfresh] at this; cases this
  have hp_H_none : H p = none := by
    cases hHp : H p with
    | none => rfl
    | some eo => exact absurd ((w.domH p).mp ⟨eo, hHp⟩) hp_notA
  have hp_notDs : p ∉ ds := fun hm => by
    obtain ⟨_, eo, heo⟩ := (hdom p).mp hm; rw [hp_H_none] at heo; cases heo
  have hp_raw_none : raw p = none := by
    cases hr : raw p with
    | none => rfl
    | some c => have := w.rawInLive p c hr; rw [hfresh] at this; cases this
  have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos heq => by
    subst heq; have := (w.capPos hpos).2.1; rw [hfresh] at this; cases this
  have hp_notMpz : ∀ q eo lc, (H q = some eo ∨ LkHeapMap.empty q = some eo) →
      eo.pay.mpzBuf? = some (p, lc) → False := fun q eo lc hqo hmb => by
    have := ((w.objWf q eo hqo).2.2.2.2.2.2.2 p lc hmb).2.2; rw [hfresh] at this; cases this
  have hp_notChO : p ∉ o.pay.children := fun hch => by
    rcases hChLive p hch with h0 | hsc | hfr | ⟨oc, hoc⟩
    · exact hp0 h0
    · rw [hpns] at hsc; cases hsc
    · exact hp_notDs (hFrD p hfr)
    · exact (hSub0 p oc hoc).1 hp_lv0
  have hAddrsLt : w.addrs.length + 1 < 2 ^ 64 := by
    have h1 := lkDecodeZoneData_addrs_lt w; omega
  have hAddrsLt0 : w.addrs.length < 2 ^ 64 := by omega
  have hLoEq : (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat = w.addrs.length + 1 := by
    rw [w.liveObjs]; simp only [List.length_nil, Nat.add_zero]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hAddrsLt0, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt hAddrsLt]
  let H' : LkHeapMap := H.insert p o
  have hrcNe : o.hdr.rc ≠ 0#32 := by rw [hrc1]; decide
  let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { regs := regs', live := w.live.insert p o.cap,
      rm := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat },
      addrs := p :: w.addrs, dsRest := w.dsRest, dsCapBytes := w.dsCapBytes,
      nd := List.nodup_cons.mpr ⟨hp_notA, w.nd⟩, qnd := List.nodup_nil,
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [H', LkHeapMap.insert]
        · simp [H', LkHeapMap.insert, hqp, w.domH q],
      domQ := w.domQ, delLen := w.delLen, delLe := w.delLe,
      liveObjs := by simp [hLoEq],
      cap0 := w.cap0,
      capPos := fun hp =>
        let ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        have hqp : q ≠ p := fun h => by rw [h, hp_raw_none] at hqc; cases hqc
        rw [AllocMap.insert_ne _ hqp]; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        have ⟨h1a, h2a, h3a, h4a⟩ := w.rawDisj q c hqc
        have hqp : q ≠ p := fun h => by rw [h, hp_raw_none] at hqc; cases hqc
        refine ⟨by simp [H', LkHeapMap.insert, hqp, h1a], h2a, h3a, fun r eo lc hro hmb => ?_⟩
        rcases hro with hH' | hQ
        · by_cases hrp : r = p
          · subst hrp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH'
            subst hH'; rw [hmpz] at hmb; cases hmb
          · simp only [H', LkHeapMap.insert, hrp, ↓reduceIte] at hH'
            exact h4a r eo lc (Or.inl hH') hmb
        · simp [LkHeapMap.empty] at hQ,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q eo hqo => by
        rcases hqo with hH' | hQ
        · by_cases hqp : q = p
          · subst hqp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH'
            subst hH'
            exact ⟨hp0, hpns, hpal, hrcNe, AllocMap.insert_self _ _ _, hwfO, hcsO,
              fun _ _ h => by rw [hmpz] at h; cases h⟩
          · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at hH'
            have hwf := w.objWf q eo (Or.inl hH')
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              by rw [AllocMap.insert_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
            have hd_ne : d ≠ p := fun h => hp_notMpz q eo l (Or.inl hH') (h ▸ hdl)
            have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
            exact ⟨a, b, by rw [AllocMap.insert_ne _ hd_ne]; exact hl⟩
        · simp [LkHeapMap.empty] at hQ,
      mpzWf := fun q eo ma ms md ls lc hqo hpe => by
        rcases hqo with hH' | hQ
        · by_cases hqp : q = p
          · subst hqp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH'
            subst hH'; exact hmpzWf ma ms md ls lc hpe
          · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at hH'
            exact w.mpzWf q eo ma ms md ls lc (Or.inl hH') hpe
        · simp [LkHeapMap.empty] at hQ,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqp, w.liveDom q]
          simp only [List.mem_cons, hqp, false_or]
          constructor
          · rintro (h | h | h | h | h | ⟨r, eo, lc, hro, hmb⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · rcases hro with hHr | hHq
              · have hrp : r ≠ p := fun he => by rw [he, hp_H_none] at hHr; cases hHr
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨r, eo, lc, Or.inl (by simp [H', LkHeapMap.insert, hrp, hHr]), hmb⟩))))
              · simp [LkHeapMap.empty] at hHq
          · rintro (h | h | h | h | h | ⟨r, eo, lc, hro, hmb⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · rcases hro with hHr | hHq
              · by_cases hrp : r = p
                · subst hrp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hHr
                  subst hHr; rw [hmpz] at hmb; cases hmb
                · simp only [H', LkHeapMap.insert, hrp, ↓reduceIte] at hHr
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, eo, lc, Or.inl hHr, hmb⟩))))
              · simp [LkHeapMap.empty] at hHq }
  have hm'Rest : (MultiHeapInv rt regs' (w.live.insert p o.cap) ⋆
      lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
      o.atPtr p ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m' := by
    rw [hLoEq0, hMetaEq]
    exact sep_mono_r (fun _ h => h ▸ hRest1) (by fperm hm' :
      ((MultiHeapInv rt regs' (w.live.insert p o.cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        o.atPtr p) ⋆ Eq mR1) m')
  have hObjsEq : lkHeapObjsMem H' w.addrs = lkHeapObjsMem H w.addrs :=
    lkHeapObjsMem_insert_not_mem_f H p o w.addrs hp_notA
  have hObjsHead : lkHeapObjsMem H' (p :: w.addrs) = (o.atPtr p ⋆ lkHeapObjsMem H w.addrs) := by
    simp only [lkHeapObjsMem, H', LkHeapMap.insert, ↓reduceIte, hObjsEq]
  have hDsR : lkDelStackMem { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
      [] w.dsRest w.dsCapBytes = lkDelStackMem w.rm [] w.dsRest w.dsCapBytes := rfl
  have hMem' : (w'.mem ⋆ F) m' := by
    dsimp only [LkDecodeZoneData.mem, w']
    rw [hObjsHead, hDsR]; fperm hm'Rest
  have hChEqDs : ∀ q ∈ ds, (H q).map (fun o => o.pay.children) =
      (H' q).map (fun o => o.pay.children) := fun q hq => by
    have hqp : q ≠ p := fun h => hp_notDs (h ▸ hq)
    simp [H', LkHeapMap.insert, hqp]
  have hTopo' : TopoFresh H' (p :: ds) := by
    refine ⟨fun eo heo => ?_, fun q hq eo heo hch => ?_, topoFresh_congr_children hChEqDs htopo⟩
    · simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at heo
      subst heo; exact hp_notChO
    · have hqp : q ≠ p := fun h => hp_notDs (h ▸ hq)
      simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at heo
      rcases hChL q hq eo heo p hch with h0 | hsc | ⟨oc, hoc⟩
      · exact hp0 h0
      · rw [hpns] at hsc; cases hsc
      · rw [hp_H_none] at hoc; cases hoc
  refine ⟨⟨H', w', p :: ds, List.nodup_cons.mpr ⟨hp_notDs, hnd⟩, hTopo',
    fun q c hqc => by
      have hqp : q ≠ p := fun h => by rw [h, hp_lv0] at hqc; cases hqc
      dsimp only [w']; rw [AllocMap.insert_ne _ hqp]; exact hlv0 q c hqc,
    fun q => by
      by_cases hqp : q = p
      · subst hqp; simp [H', LkHeapMap.insert, hp_lv0]
      · simp [H', LkHeapMap.insert, hqp, hdom q],
    fun q eo hq0 => by
      have ⟨hln, eo', heo', h1, h2, h3, h4, h5, h6⟩ := hSub0 q eo hq0
      have hqp : q ≠ p := fun h => hln (h ▸ hp_lv0)
      exact ⟨hln, eo', by simp [H', LkHeapMap.insert, hqp, heo'], h1, h2, h3, h4, h5, h6⟩,
    fun q hlv hnm => by
      have hqp : q ≠ p := fun h => hlv (h ▸ hp_lv0)
      simp only [H', LkHeapMap.insert, hqp, ↓reduceIte]; exact hUnm q hlv hnm,
    fun q hm o0 ho0 => by
      have hqp : q ≠ p := fun h => (hSub0 q o0 ho0).1 (h ▸ hp_lv0)
      obtain ⟨o', ho', hnl⟩ := hMnl q hm o0 ho0
      exact ⟨o', by simp [H', LkHeapMap.insert, hqp, ho'], hnl⟩,
    hRaw0, hDs0,
    fun q eo d lc hqo hmb => by
      by_cases hqp : q = p
      · subst hqp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hqo
        subst hqo; rw [hmpz] at hmb; cases hmb
      · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at hqo; exact hMpz0 q eo d lc hqo hmb,
    fun q hq eo heo c hc => ?_, fun q hq eo heo c hc hc0 hcns hlvC => ?_,
    fun q hq eo heo => ?_, fun q hq => ?_, hMem'⟩, hp_lv0⟩
  · rcases List.mem_cons.mp hq with hqp | hqDs
    · subst q
      simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at heo; subst heo
      rcases hChLive c hc with h0 | hsc | hfr | ⟨oc, hoc⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨_, oc, hoc⟩ := (hdom c).mp (hFrD c hfr)
        have hcp : c ≠ p := fun h => hp_notDs (h ▸ hFrD c hfr)
        exact Or.inr (Or.inr ⟨oc, by simp [H', LkHeapMap.insert, hcp, hoc]⟩)
      · obtain ⟨hln, oc', hoc', _⟩ := hSub0 c oc hoc
        have hcp : c ≠ p := fun h => hln (h ▸ hp_lv0)
        exact Or.inr (Or.inr ⟨oc', by simp [H', LkHeapMap.insert, hcp, hoc']⟩)
    · have hqp : q ≠ p := fun h => hp_notDs (h ▸ hqDs)
      simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at heo
      rcases hChL q hqDs eo heo c hc with h0 | hsc | ⟨oc, hoc⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hsc)
      · have hcp : c ≠ p := fun h => by rw [h, hp_H_none] at hoc; cases hoc
        exact Or.inr (Or.inr ⟨oc, by simp [H', LkHeapMap.insert, hcp, hoc]⟩)
  · rcases List.mem_cons.mp hq with hqp | hqDs
    · subst q
      simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at heo; subst heo
      have ⟨he, hcnt, hm, oc0, hoc0⟩ := hOldCh c hc hc0 hcns hlvC
      obtain ⟨oc', hoc', hnl⟩ := hMnl c hm oc0 hoc0
      have hcp : c ≠ p := fun h => hlvC (h ▸ hp_lv0)
      exact ⟨he, hcnt, oc', by simp [H', LkHeapMap.insert, hcp, hoc'], hnl⟩
    · have hqp : q ≠ p := fun h => hp_notDs (h ▸ hqDs)
      simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at heo
      have ⟨he, hcnt, oc, hoc, hnl⟩ := hExt q hqDs eo heo c hc hc0 hcns hlvC
      have hcp : c ≠ p := fun h => hlvC (h ▸ hp_lv0)
      exact ⟨hEsub q c he, hcnt, oc, by simp [H', LkHeapMap.insert, hcp, hoc], hnl⟩
  · rcases List.mem_cons.mp hq with hqp | hqDs
    · subst q
      simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at heo; subst heo
      refine ⟨1, by decide, by decide, hrc1, ?_⟩
      have h0 : internalRefsAux H' p (p :: ds) = 0 := by
        dsimp only [internalRefsAux]
        simp only [H', LkHeapMap.insert, ↓reduceIte]
        rw [countPtr_zero_of_not_mem hp_notChO, internalRefsAux_zero_of_no_child hTopo'.2.1]
      rw [(hFrEq p).1 rfl, h0]
    · have hqp : q ≠ p := fun h => hp_notDs (h ▸ hqDs)
      simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at heo
      obtain ⟨n, hpos, hlt, hrc, hsum⟩ := hRc q hqDs eo heo
      refine ⟨n, hpos, hlt, hrc, ?_⟩
      have hlvQ : live0 q = none := ((hdom q).mp hqDs).1
      have hwfQ := w.objWf q eo (Or.inl heo)
      have hle := hCons q hwfQ.1 hwfQ.2.1 hlvQ
      have hFrQ := (hFrEq q).2.1 hqp hwfQ.1 hwfQ.2.1 hlvQ
      have hcg : internalRefsAux H' q ds = internalRefsAux H q ds :=
        internalRefsAux_congr fun r hr => by
          have hrp : r ≠ p := fun h => hp_notDs (h ▸ hr)
          simp [H', LkHeapMap.insert, hrp]
      dsimp only [internalRefsAux]; simp only [H', LkHeapMap.insert, ↓reduceIte]
      rw [hcg, hFrQ]; omega
  · by_cases hqp : q = p
    · subst q; exact List.mem_cons_self
    · by_cases hbad : q = 0#64 ∨ isTaggedScalar q = true ∨ live0 q ≠ none
      · rw [(hFrEq q).2.2 hqp hbad] at hq; omega
      · have hq0 : q ≠ 0#64 := fun h => hbad (Or.inl h)
        have hqns : isTaggedScalar q = false := by
          cases hs : isTaggedScalar q
          · rfl
          · exact absurd (Or.inr (Or.inl hs)) hbad
        have hqlv : live0 q = none := by
          cases hl : live0 q
          · rfl
          · exact absurd (Or.inr (Or.inr (by rw [hl]; intro h; cases h))) hbad
        rw [(hFrEq q).2.1 hqp hq0 hqns hqlv] at hq
        exact List.mem_cons_of_mem p (hFrD q (by omega))

private theorem lkIncRcN_fields_f (h : LeanObjHdr) (n : Nat) :
    (lkIncRcN h n).tag = h.tag ∧ (lkIncRcN h n).other = h.other ∧ (lkIncRcN h n).csSz = h.csSz := by
  unfold lkIncRcN; split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩

theorem sfZoneFresh_inc_old {rt p : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {m : Mem 64} {Q : Post []}
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hOld : p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ eo, H0 p = some eo)
    (hInc : lkIncSpec (p, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (p, ()) m
      (fun () m' => Q () m' ∧
        SfZoneFresh rt H0 live0 raw F (fun q => M q ∨ (q = p ∧ p ≠ 0#64 ∧ isTaggedScalar p = false))
          E fr m')
      (fun _ _ _ _ => False) := by
  rcases hF with ⟨H, w, ds, hnd, htopo, hlv0, hdom, hSub0, hUnm, hMnl, hRaw0, hDs0, hMpz0,
    hChL, hExt, hRc, hFrD, hmem⟩
  have hInH : p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ eo, H p = some eo :=
    hOld.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) fun ⟨eo, heo⟩ =>
      let ⟨_, eo', heo', _⟩ := hSub0 p eo heo; Or.inr (Or.inr ⟨eo', heo'⟩))
  have hpNotDs : p ∉ ds := fun hm => by
    have ⟨hl0, eo, heo⟩ := (hdom p).mp hm
    rcases hOld with rfl | hsc | ⟨e0, he0⟩
    · exact (w.objWf 0#64 eo (Or.inl heo)).1 rfl
    · exact absurd hsc (by rw [(w.objWf p eo (Or.inl heo)).2.1]; decide)
    · exact (hSub0 p e0 he0).1 hl0
  have hCore : (SfZoneCore rt H raw ⋆ F) m := sep_mono (fun _ hx => ⟨w, hx⟩) hmem
  have hMhMeta : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    dsimp only [LkDecodeZoneData.mem] at hmem; fperm hmem
  have hIncCore := sfZoneCore_inc_pres hInH hCore hInc
  have hIncKeep : lkIncSpec (p, ()) m
      (fun () m' => (Q () m' ∧ (SfZoneCore rt (H.incAtN p 1) raw ⋆ F) m') ∧
        ∃ R, ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆ R) m')
      (fun _ _ _ _ => False) := by
    dsimp only [lkIncSpec] at hIncCore ⊢
    by_cases hsc : p = 0#64 ∨ isTaggedScalar p = true
    · rw [ite_eq_left hsc] at hIncCore ⊢; exact ⟨hIncCore, _, hMhMeta⟩
    · rw [ite_eq_right hsc] at hIncCore ⊢
      rcases hIncCore with ⟨hdr, R, hmR, hk⟩
      rcases hInH with h0 | hs | ⟨eo, hHp⟩
      · exact absurd (Or.inl h0) hsc
      · exact absurd (Or.inr hs) hsc
      have hpMem := (w.domH p).mp ⟨eo, hHp⟩
      have hsplit : (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆
          ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆
           eo.pay.atPtr p eo.cap ⋆ lkHeapObjsMem H (w.addrs.erase p) ⋆
           lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
        dsimp only [LkDecodeZoneData.mem] at hmem
        rw [lkHeapObjsMem_split_mem H w.nd hpMem hHp] at hmem
        dsimp only [LkHeapObj.atPtr] at hmem; fperm hmem
      obtain ⟨mR0, hH0, hRest0⟩ := sep_tighten_r hsplit
      obtain ⟨mR1, hH1, hRest1⟩ := sep_tighten_r hmR
      have hREq := sep_fixedDom_cancel (hasFixedDom_cell64 p _) (hasFixedDom_cell64 p _) hH0 hH1
      subst hREq
      refine ⟨hdr, Eq mR0, hH1, fun m' hm' => ⟨hk m' (sep_mono_r (fun _ h => h ▸ hRest1) hm'), ?_⟩⟩
      exact ⟨_, by fperm (sep_mono_r (fun _ h => h ▸ hRest0) hm')⟩
  refine lkIncSpec_mono _ m _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hIncKeep
    fun () m' ⟨⟨hq, hCore'⟩, Rm, hRm'⟩ => ⟨hq, ?_⟩
  obtain ⟨mZ', mF', hu', hd', ⟨w', hw'⟩, hF'⟩ := sep_iff.mp hCore'
  have hmem' : (w'.mem ⋆ F) m' := sep_iff.mpr ⟨mZ', mF', hu', hd', hw', hF'⟩
  have h1' : ((MultiHeapInv rt w'.regs w'.live ⋆ lkRtMetaMem rt w'.rm) ⋆
      (lkDelStackMem w'.rm [] w'.dsRest w'.dsCapBytes ⋆
       lkHeapObjsMem (H.incAtN p 1) w'.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m' := by
    dsimp only [LkDecodeZoneData.mem] at hmem'; fperm hmem'
  obtain ⟨_, hM1, _⟩ := sep_tighten_r h1'
  obtain ⟨_, hM2, _⟩ := sep_tighten_r hRm'
  obtain ⟨_, hLvEq, hDsEq, _, hDcEq, _, _, _, _⟩ := multiHeap_rtMeta_det_f hM1 hM2
  have hEqOnDs : ∀ q ∈ ds, H.incAtN p 1 q = H q := fun q hq => by
    have hqp : q ≠ p := fun h => hpNotDs (h ▸ hq)
    unfold LkHeapMap.incAtN; cases hp : H p with
    | none => rfl
    | some ep => simp [LkHeapMap.insert, hqp]
  have hIncDom : ∀ q eo, H q = some eo →
      ∃ eo', H.incAtN p 1 q = some eo' ∧ eo'.cap = eo.cap ∧ eo'.pay = eo.pay ∧
        eo'.hdr.tag = eo.hdr.tag ∧ eo'.hdr.other = eo.hdr.other ∧ eo'.hdr.csSz = eo.hdr.csSz ∧
        (lkRcIsLastRef eo.hdr.rc = false → lkRcIsLastRef eo'.hdr.rc = false) ∧
        (StRcOk eo.hdr.rc → StRcOk eo'.hdr.rc) := by
    intro q eo hq; unfold LkHeapMap.incAtN; cases hp : H p with
    | none => exact ⟨eo, hq, rfl, rfl, rfl, rfl, rfl, id, id⟩
    | some ep =>
      by_cases hqp : q = p
      · subst hqp; rw [hp] at hq; injection hq with he; subst he
        have hfl := lkIncRcN_fields_f ep.hdr 1
        have hne0 := (w.objWf q ep (Or.inl hp)).2.2.2.1
        exact ⟨{ ep with hdr := lkIncRcN ep.hdr 1 }, by simp [LkHeapMap.insert],
          rfl, rfl, hfl.1, hfl.2.1, hfl.2.2, fun _ => lkIncRcN_one_not_lastRef hne0, stRcOk_inc1⟩
      · exact ⟨eo, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl, rfl, id, id⟩
  have hIncBack : ∀ q eo', H.incAtN p 1 q = some eo' → ∃ eo, H q = some eo ∧ eo.pay = eo'.pay := by
    intro q eo' hq; unfold LkHeapMap.incAtN at hq; cases hp : H p with
    | none => rw [hp] at hq; exact ⟨eo', hq, rfl⟩
    | some ep =>
      rw [hp] at hq; by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact ⟨ep, hp, rfl⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact ⟨eo', hq, rfl⟩
  refine ⟨H.incAtN p 1, w', ds, hnd,
    topoFresh_congr_children (fun q hq => by rw [hEqOnDs q hq]) htopo,
    fun q c hqc => hLvEq ▸ hlv0 q c hqc,
    fun q => by
      rw [hdom q]; constructor
      · rintro ⟨h0, eo, heo⟩; obtain ⟨eo', h1, _⟩ := hIncDom q eo heo; exact ⟨h0, eo', h1⟩
      · rintro ⟨h0, eo', h1⟩; obtain ⟨eo, heo, _⟩ := hIncBack q eo' h1; exact ⟨h0, eo, heo⟩,
    fun q eo hq0 => by
      obtain ⟨hln, eo1, h1, hc1, hp1, ht1, ho1, hs1, hst1⟩ := hSub0 q eo hq0
      obtain ⟨eo2, h2, hc2, hp2, ht2, ho2, hs2, _, hst2⟩ := hIncDom q eo1 h1
      exact ⟨hln, eo2, h2, hc2.trans hc1, hp2.trans hp1, ht2.trans ht1, ho2.trans ho1,
        hs2.trans hs1, fun h1 => hst2 (hst1 h1)⟩,
    fun q hlv hnm => by
      have hnm0 : ¬ M q := fun hm => hnm (Or.inl hm)
      by_cases hqp : q = p
      · subst q
        have hsc : p = 0#64 ∨ isTaggedScalar p = true := by
          by_cases h0 : p = 0#64; · exact Or.inl h0
          · cases hs : isTaggedScalar p
            · exact absurd (Or.inr ⟨rfl, h0, hs⟩) hnm
            · exact Or.inr rfl
        have hpN : H p = none := by
          cases hp : H p with
          | none => rfl
          | some ep =>
            have hw := w.objWf p ep (Or.inl hp)
            rcases hsc with h0 | hs; exact absurd h0 hw.1; rw [hs] at hw; cases hw.2.1
        unfold LkHeapMap.incAtN; rw [hpN]; exact hUnm p hlv hnm0
      · have heq : H.incAtN p 1 q = H q := by
          unfold LkHeapMap.incAtN; cases hp : H p with
          | none => rfl
          | some ep => simp [LkHeapMap.insert, hqp]
        rw [heq]; exact hUnm q hlv hnm0,
    fun q hm o0 ho0 => by
      rcases hm with hm0 | ⟨rfl, hp0, hpns⟩
      · obtain ⟨o1, h1, hnl1⟩ := hMnl q hm0 o0 ho0
        obtain ⟨o2, h2, _, _, _, _, _, hnl2, _⟩ := hIncDom q o1 h1
        exact ⟨o2, h2, hnl2 hnl1⟩
      · obtain ⟨_, o1, h1, _⟩ := hSub0 q o0 ho0
        have hne0 := (w.objWf q o1 (Or.inl h1)).2.2.2.1
        refine ⟨{ o1 with hdr := lkIncRcN o1.hdr 1 }, ?_, lkIncRcN_one_not_lastRef hne0⟩
        unfold LkHeapMap.incAtN; rw [h1]; simp [LkHeapMap.insert],
    hRaw0, fun hpos => by
      have hpos0 : 0 < w.rm.delCap := by
        have hlt1 : w'.rm.delCap < 2 ^ 64 := by
          have ⟨_, _, hle, hfit, _⟩ := w'.capPos hpos; omega
        have hlt0 : w.rm.delCap < 2 ^ 64 := by
          by_cases hz : w.rm.delCap = 0; · omega
          · have ⟨_, _, hle, hfit, _⟩ := w.capPos (Nat.pos_of_ne_zero hz); omega
        have heq := congrArg BitVec.toNat hDcEq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_of_lt hlt0] at heq
        omega
      rw [hDsEq]; exact hDs0 hpos0,
    fun q eo' d lc hqo hmb =>
      let ⟨eo, h1, hpay⟩ := hIncBack q eo' hqo; hMpz0 q eo d lc h1 (hpay.symm ▸ hmb),
    fun q hq eo heo c hc => by
      rw [hEqOnDs q hq] at heo
      rcases hChL q hq eo heo c hc with h0 | hsc | ⟨oc, hoc⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oc', h1, _⟩ := hIncDom c oc hoc; exact Or.inr (Or.inr ⟨oc', h1⟩),
    fun q hq eo heo c hc hc0 hcns hlvC => by
      rw [hEqOnDs q hq] at heo
      obtain ⟨he, hcnt, oc, hoc, hnl⟩ := hExt q hq eo heo c hc hc0 hcns hlvC
      obtain ⟨oc', hoc', _, _, _, _, _, hnl', _⟩ := hIncDom c oc hoc
      exact ⟨he, hcnt, oc', hoc', hnl' hnl⟩,
    fun q hq eo heo => by
      rw [hEqOnDs q hq] at heo
      obtain ⟨n, hpos, hlt, hrc, hsum⟩ := hRc q hq eo heo
      exact ⟨n, hpos, hlt, hrc,
        by rw [internalRefsAux_congr (fun r hr => hEqOnDs r hr)]; exact hsum⟩,
    hFrD, hmem'⟩

private theorem lkIncRcN_ofNat_f {n : Nat} (hpos : 0 < n) (hlt : n + 1 < 2 ^ 30) {h : LeanObjHdr}
    (hrc : h.rc = BitVec.ofNat 32 n) : (lkIncRcN h 1).rc = BitVec.ofNat 32 (n + 1) := by
  unfold lkIncRcN; rw [hrc]
  have htn : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 : ¬ (1 = 0 ∨ BitVec.ofNat 32 n = 0#32) := by
    rintro (h0 | he)
    · cases h0
    · have := congrArg BitVec.toNat he
      rw [htn, show (0#32 : BitVec 32).toNat = 0 from rfl] at this; omega
  have hlt1 : (BitVec.ofNat 32 n).toNat < 2 ^ 31 := by omega
  have hlt2 : (BitVec.ofNat 32 n).toNat + 1 < 2 ^ 31 := by omega
  rw [ite_eq_right h1, ite_eq_left hlt1, ite_eq_left hlt2]
  dsimp only; rw [htn]

theorem sfZoneFresh_inc_fresh_single {rt p : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {m : Mem 64} {Q : Post []}
    (hF : SfZoneFresh rt H0 live0 raw F M E (bagSingle p) m)
    (hInc : lkIncSpec (p, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (p, ()) m
      (fun () m' => Q () m' ∧
        SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle p) (bagSingle p)) m')
      (fun _ _ _ _ => False) := by
  rcases hF with ⟨H, w, ds, hnd, htopo, hlv0, hdom, hSub0, hUnm, hMnl, hRaw0, hDs0, hMpz0,
    hChL, hExt, hRc, hFrD, hmem⟩
  have hPos : 0 < bagSingle p p := by simp [bagSingle]
  have hpDs : p ∈ ds := hFrD p hPos
  have hint0 : internalRefsAux H p ds = 0 := by
    cases ds with
    | nil => cases hpDs
    | cons x xs =>
      have h0x : internalRefsAux H x (x :: xs) = 0 := by
        dsimp only [internalRefsAux]
        cases hx : H x with
        | none => rw [Nat.zero_add]; exact internalRefsAux_zero_of_no_child htopo.2.1
        | some ox =>
          dsimp only
          rw [countPtr_zero_of_not_mem (htopo.1 ox hx), Nat.zero_add]
          exact internalRefsAux_zero_of_no_child htopo.2.1
      obtain ⟨_, ox, hox⟩ := (hdom x).mp List.mem_cons_self
      obtain ⟨nx, hposX, _, _, hsumX⟩ := hRc x List.mem_cons_self ox hox
      rw [h0x, Nat.add_zero] at hsumX
      have hxp : x = p := by
        dsimp only [bagSingle] at hsumX
        by_cases h : x = p; · exact h
        · rw [ite_eq_right h] at hsumX; omega
      subst hxp; exact h0x
  obtain ⟨hpl0, eo, hHp⟩ := (hdom p).mp hpDs
  have hInH : p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ eo, H p = some eo := Or.inr (Or.inr ⟨eo, hHp⟩)
  have hCore : (SfZoneCore rt H raw ⋆ F) m := sep_mono (fun _ hx => ⟨w, hx⟩) hmem
  have hMhMeta : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    dsimp only [LkDecodeZoneData.mem] at hmem; fperm hmem
  have hIncCore := sfZoneCore_inc_pres hInH hCore hInc
  have hIncKeep : lkIncSpec (p, ()) m
      (fun () m' => (Q () m' ∧ (SfZoneCore rt (H.incAtN p 1) raw ⋆ F) m') ∧
        ∃ R, ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆ R) m')
      (fun _ _ _ _ => False) := by
    dsimp only [lkIncSpec] at hIncCore ⊢
    have hwfP := w.objWf p eo (Or.inl hHp)
    have hscF : ¬ (p = 0#64 ∨ isTaggedScalar p = true) := by
      rintro (h0 | hs); exact hwfP.1 h0; rw [hwfP.2.1] at hs; cases hs
    rw [ite_eq_right hscF] at hIncCore ⊢
    rcases hIncCore with ⟨hdr, R, hmR, hk⟩
    have hpMem := (w.domH p).mp ⟨eo, hHp⟩
    have hsplit : (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆
        ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆
         eo.pay.atPtr p eo.cap ⋆ lkHeapObjsMem H (w.addrs.erase p) ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
      dsimp only [LkDecodeZoneData.mem] at hmem
      rw [lkHeapObjsMem_split_mem H w.nd hpMem hHp] at hmem
      dsimp only [LkHeapObj.atPtr] at hmem; fperm hmem
    obtain ⟨mR0, hH0, hRest0⟩ := sep_tighten_r hsplit
    obtain ⟨mR1, hH1, hRest1⟩ := sep_tighten_r hmR
    have hREq := sep_fixedDom_cancel (hasFixedDom_cell64 p _) (hasFixedDom_cell64 p _) hH0 hH1
    subst hREq
    refine ⟨hdr, Eq mR0, hH1, fun m' hm' => ⟨hk m' (sep_mono_r (fun _ h => h ▸ hRest1) hm'), ?_⟩⟩
    exact ⟨_, by fperm (sep_mono_r (fun _ h => h ▸ hRest0) hm')⟩
  refine lkIncSpec_mono _ m _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hIncKeep
    fun () m' ⟨⟨hq, hCore'⟩, Rm, hRm'⟩ => ⟨hq, ?_⟩
  obtain ⟨mZ', mF', hu', hd', ⟨w', hw'⟩, hF'⟩ := sep_iff.mp hCore'
  have hmem' : (w'.mem ⋆ F) m' := sep_iff.mpr ⟨mZ', mF', hu', hd', hw', hF'⟩
  have h1' : ((MultiHeapInv rt w'.regs w'.live ⋆ lkRtMetaMem rt w'.rm) ⋆
      (lkDelStackMem w'.rm [] w'.dsRest w'.dsCapBytes ⋆
       lkHeapObjsMem (H.incAtN p 1) w'.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m' := by
    dsimp only [LkDecodeZoneData.mem] at hmem'; fperm hmem'
  obtain ⟨_, hM1, _⟩ := sep_tighten_r h1'
  obtain ⟨_, hM2, _⟩ := sep_tighten_r hRm'
  obtain ⟨_, hLvEq, hDsEq, _, hDcEq, _, _, _, _⟩ := multiHeap_rtMeta_det_f hM1 hM2
  have hIncEq : H.incAtN p 1 = H.insert p { eo with hdr := lkIncRcN eo.hdr 1 } := by
    unfold LkHeapMap.incAtN; rw [hHp]
  have hChEq : ∀ q ∈ ds, (H q).map (fun o => o.pay.children) =
      (H.incAtN p 1 q).map (fun o => o.pay.children) := fun q _ => by
    rw [hIncEq]; by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert, hHp]
    · simp [LkHeapMap.insert, hqp]
  refine ⟨H.incAtN p 1, w', ds, hnd, topoFresh_congr_children hChEq htopo,
    fun q c hqc => hLvEq ▸ hlv0 q c hqc,
    fun q => by
      rw [hIncEq, hdom q]; by_cases hqp : q = p
      · subst hqp; simp [LkHeapMap.insert, hpl0, hHp]
      · simp [LkHeapMap.insert, hqp],
    fun q e0 hq0 => by
      have ⟨hln, eo1, h1, c1, p1, t1, o1, s1, hst1⟩ := hSub0 q e0 hq0
      have hqp : q ≠ p := fun h => hln (h ▸ hpl0)
      exact ⟨hln, eo1, by rw [hIncEq]; simp [LkHeapMap.insert, hqp, h1], c1, p1, t1, o1, s1, hst1⟩,
    fun q hlv hnm => by
      have hqp : q ≠ p := fun h => hlv (h ▸ hpl0)
      rw [hIncEq]; simp only [LkHeapMap.insert, hqp, ↓reduceIte]; exact hUnm q hlv hnm,
    fun q hm o0 ho0 => by
      have hqp : q ≠ p := fun h => (hSub0 q o0 ho0).1 (h ▸ hpl0)
      obtain ⟨o', ho', hnl⟩ := hMnl q hm o0 ho0
      exact ⟨o', by rw [hIncEq]; simp [LkHeapMap.insert, hqp, ho'], hnl⟩,
    hRaw0, fun hpos => by
      have hpos0 : 0 < w.rm.delCap := by
        have hlt1 : w'.rm.delCap < 2 ^ 64 := by
          have ⟨_, _, hle, hfit, _⟩ := w'.capPos hpos; omega
        have hlt0 : w.rm.delCap < 2 ^ 64 := by
          by_cases hz : w.rm.delCap = 0; · omega
          · have ⟨_, _, hle, hfit, _⟩ := w.capPos (Nat.pos_of_ne_zero hz); omega
        have heq := congrArg BitVec.toNat hDcEq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_of_lt hlt0] at heq
        omega
      rw [hDsEq]; exact hDs0 hpos0,
    fun q eo' d lc hqo hmb => by
      rw [hIncEq] at hqo; by_cases hqp : q = p
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hqo
        subst hqo; exact hMpz0 p eo d lc hHp hmb
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hqo; exact hMpz0 q eo' d lc hqo hmb,
    fun q hq eo' heo' c hc => by
      rw [hIncEq] at heo'; by_cases hqp : q = p
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at heo'; subst heo'
        rcases hChL p hpDs eo hHp c hc with h0 | hsc | ⟨oc, hoc⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hsc)
        · by_cases hcp : c = p
          · subst c
            exact Or.inr (Or.inr
              ⟨{ eo with hdr := lkIncRcN eo.hdr 1 }, by rw [hIncEq]; simp [LkHeapMap.insert]⟩)
          · exact Or.inr (Or.inr ⟨oc, by rw [hIncEq]; simp [LkHeapMap.insert, hcp, hoc]⟩)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at heo'
        rcases hChL q hq eo' heo' c hc with h0 | hsc | ⟨oc, hoc⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hsc)
        · by_cases hcp : c = p
          · subst c
            exact Or.inr (Or.inr
              ⟨{ eo with hdr := lkIncRcN eo.hdr 1 }, by rw [hIncEq]; simp [LkHeapMap.insert]⟩)
          · exact Or.inr (Or.inr ⟨oc, by rw [hIncEq]; simp [LkHeapMap.insert, hcp, hoc]⟩),
    fun q hq eo' heo' c hc hc0 hcns hlvC => by
      have hcp : c ≠ p := fun h => hlvC (h ▸ hpl0)
      rw [hIncEq] at heo'; by_cases hqp : q = p
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at heo'; subst heo'
        obtain ⟨he, hcnt, oc, hoc, hnl⟩ := hExt p hpDs eo hHp c hc hc0 hcns hlvC
        exact ⟨he, hcnt, oc, by rw [hIncEq]; simp [LkHeapMap.insert, hcp, hoc], hnl⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at heo'
        obtain ⟨he, hcnt, oc, hoc, hnl⟩ := hExt q hq eo' heo' c hc hc0 hcns hlvC
        exact ⟨he, hcnt, oc, by rw [hIncEq]; simp [LkHeapMap.insert, hcp, hoc], hnl⟩,
    fun q hq eo' heo' => by
      have hcg := internalRefsAux_congr_children (p := q) hChEq
      rw [hIncEq] at heo'; by_cases hqp : q = p
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at heo'; subst heo'
        obtain ⟨n, hpos, _, hrc, hsum⟩ := hRc p hpDs eo hHp
        have hbg : bagSingle p p = 1 := by simp [bagSingle]
        refine ⟨n + 1, by omega, by omega, lkIncRcN_ofNat_f hpos (by omega) hrc, ?_⟩
        rw [← hcg]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at heo'
        obtain ⟨n, hpos, hlt, hrc, hsum⟩ := hRc q hq eo' heo'
        refine ⟨n, hpos, hlt, hrc, ?_⟩
        rw [← hcg]; dsimp only [bagAdd, bagSingle] at hsum ⊢
        simp only [hqp, ↓reduceIte, Nat.zero_add] at hsum ⊢; exact hsum,
    fun q hq => by
      dsimp only [bagAdd, bagSingle] at hq
      by_cases hqp : q = p
      · subst q; exact hpDs
      · simp only [hqp, ↓reduceIte, Nat.zero_add] at hq; omega,
    hmem'⟩

private theorem list_count_eq_countPtr (p : BitVec 64) :
    ∀ (xs : List (BitVec 64)), xs.count p = countPtr p xs
  | [] => rfl
  | x :: xs => by
    simp only [List.count_cons, countPtr, list_count_eq_countPtr p xs]
    by_cases h : x = p
    · subst h; simp [Nat.add_comm]
    · simp [h]

private theorem lkDecRc1_fields_f (h : LeanObjHdr) :
    (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧ (lkDecRc1 h).csSz = h.csSz := by
  unfold lkDecRc1; split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- **Zero-`ExtraLivePinSafe` Temporary-DAG Drop (`sfZoneFresh_drop_temp`):**
drops the single fresh root `root` of a `SfZoneFresh` certificate via
`tempDagRcWf_worklistDropOomSafe` + `sfZoneCore_dec_freeTemp` (works at ANY `del_cap`, including
`del_cap = 0` under `del_stack` OOM, and with arbitrary separated `F`!). -/
theorem sfZoneFresh_drop_temp (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt root : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap} {raw : RawMap}
    {F : Mem 64 → Prop} {M B : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hB : ∀ b, B b → live0 b ≠ none ∧ M b ∧ (∃ o0, H0 b = some o0) ∧ live0 (parent b) = none)
    (hE : ∀ x c, E x c → B c ∧ x = parent c)
    (hF : SfZoneFresh rt H0 live0 raw F M E (bagSingle root) m)
    (hDec : sfDecRealSpec (rt, root, ()) m Q (fun _ _ _ _ => False)) :
    sfDecRealSpec (rt, root, ()) m
      (fun r m' => Q r m' ∧ ∃ H_new : LkHeapMap,
        LkHeapLeOn (fun q => ∃ o, H0 q = some o) H0 H_new ∧
        (∀ q, live0 q ≠ none → ¬ M q → ¬ B q → H_new q = H0 q) ∧
        (∀ b o0, B b → H0 b = some o0 →
          ∃ o', H_new b = some o' ∧ o'.cap = o0.cap ∧ o'.pay = o0.pay ∧
            o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧ o'.hdr.csSz = o0.hdr.csSz ∧
            (o0.hdr.rc = 1#32 → o'.hdr.rc = 1#32 ∨ lkRcIsLastRef o'.hdr.rc = false)) ∧
        (SfZoneCore rt H_new raw ⋆ F) m')
      (fun _ _ _ _ => False) := by
  rcases hF with ⟨H, w, ds, hndD, htopo, hlv0, hdom, hSub0, hUnm, hMnl, hRaw0, hDs0, hMpz0,
    hChL, hExt, hRc, hFrD, hmem⟩
  let D : BitVec 64 → Prop := fun x => x ∈ ds
  have hRootD : D root := hFrD root (by simp [bagSingle])
  obtain ⟨_, o_root, hRootH⟩ := (hdom root).mp hRootD
  have hRootInt0 : internalRefsAux H root ds = 0 := by
    cases ds with
    | nil => cases hRootD
    | cons x xs =>
      have h0x : internalRefsAux H x (x :: xs) = 0 := by
        dsimp only [internalRefsAux]
        cases hx : H x with
        | none => rw [Nat.zero_add]; exact internalRefsAux_zero_of_no_child htopo.2.1
        | some ox =>
          dsimp only; rw [countPtr_zero_of_not_mem (htopo.1 ox hx), Nat.zero_add]
          exact internalRefsAux_zero_of_no_child htopo.2.1
      obtain ⟨_, ox, hox⟩ := (hdom x).mp List.mem_cons_self
      obtain ⟨nx, hposX, _, _, hsumX⟩ := hRc x List.mem_cons_self ox hox
      rw [h0x, Nat.add_zero] at hsumX
      have hxr : x = root := by
        dsimp only [bagSingle] at hsumX
        by_cases h : x = root; · exact h
        · rw [ite_eq_right h] at hsumX; omega
      subst hxr; exact h0x
  have hRootLast : lkRcIsLastRef o_root.hdr.rc = true := by
    obtain ⟨nr, _, _, hrc, hsum⟩ := hRc root hRootD o_root hRootH
    rw [hRootInt0] at hsum; dsimp only [bagSingle] at hsum
    simp only [↓reduceIte, Nat.add_zero] at hsum
    subst hsum; rw [hrc]; decide
  have hDag : TempDagWf H D B parent :=
    { disj := fun x hx hBx => (hB x hBx).1 ((hdom x).mp hx).1,
      closed := fun x o hx ho c hc hc0 hcns => by
        by_cases hlv : live0 c = none
        · rcases hChL x hx o ho c hc with h0 | hsc | ⟨oc, hoc⟩
          · exact absurd h0 hc0
          · rw [hcns] at hsc; cases hsc
          · exact Or.inl ((hdom c).mpr ⟨hlv, oc, hoc⟩)
        · exact Or.inr (hE x c (hExt x hx o ho c hc hc0 hcns hlv).1).1,
      b_not_last := fun b hBb =>
        let ⟨_, hMb, ⟨o0, ho0⟩, _⟩ := hB b hBb; hMnl b hMb o0 ho0,
      b_unique_parent := fun b x o hBb hx ho hmemC => by
        have ⟨hlvB, _, ⟨o0, ho0⟩, _⟩ := hB b hBb
        obtain ⟨_, oH, hHb, _⟩ := hSub0 b o0 ho0
        have hwfB := w.objWf b oH (Or.inl hHb)
        exact (hE x b (hExt x hx o ho b hmemC hwfB.1 hwfB.2.1 hlvB).1).2,
      b_count_le_one := fun b o hBb ho => by
        rw [list_count_eq_countPtr]
        by_cases hm : b ∈ o.pay.children
        · have ⟨hlvB, _, ⟨o0, ho0⟩, hParLv⟩ := hB b hBb
          have hpD : parent b ∈ ds := (hdom (parent b)).mpr ⟨hParLv, o, ho⟩
          obtain ⟨_, oH, hHb, _⟩ := hSub0 b o0 ho0
          have hwfB := w.objWf b oH (Or.inl hHb)
          exact (hExt (parent b) hpD o ho b hm hwfB.1 hwfB.2.1 hlvB).2.1
        · rw [countPtr_zero_of_not_mem hm]; omega }
  have hdNonSc : ∀ p, D p → p ≠ 0#64 ∧ isTaggedScalar p = false := fun p hp =>
    let ⟨_, o, ho⟩ := (hdom p).mp hp; let hw := w.objWf p o (Or.inl ho); ⟨hw.1, hw.2.1⟩
  have hDrop := tempDagRcWf_worklistDropOomSafe hDag hdNonSc hndD (fun _ => Iff.rfl)
    hRootH hRootLast hRootD (fun x hx => ((hdom x).mp hx).2)
    (fun p hp o ho => by
      obtain ⟨n, hpos, hlt, hrc, hsum⟩ := hRc p hp o ho
      exact ⟨n, hpos, hlt, hrc, by simpa [bagSingle] using hsum⟩)
  have hCore : (SfZoneCore rt H raw ⋆ F) m := sep_mono (fun _ hx => ⟨w, hx⟩) hmem
  refine sfDecRealSpec_mono _ _ _ _ _ _
    (sfZoneCore_dec_freeTemp hnd hRootH hRootLast hRootD hDag hDrop hCore hDec) ?_
  rintro r m' ⟨hq, H_new, hPost, hCore'⟩
  refine ⟨hq, H_new, ?_, ?_, ?_, hCore'⟩
  · intro q o0 _ ho0
    have ⟨hlv0q, oH, hHq, hc1, hp1, ht1, ho1, hs1, _⟩ := hSub0 q o0 ho0
    have hndQ : ¬ D q := fun hd => hlv0q ((hdom q).mp hd).1
    have hLe := tempDagPost_lkHeapLeOn (S := fun x => ∃ o, H0 x = some o)
      (fun x hx ⟨o, ho⟩ => (hSub0 x o ho).1 ((hdom x).mp hx).1) hPost
    obtain ⟨o2, hH2, hp2, ht2, ho2, hs2⟩ := hLe q oH ⟨o0, ho0⟩ hHq
    exact ⟨o2, hH2, hp2.trans hp1, ht2.trans ht1, ho2.trans ho1, hs2.trans hs1⟩
  · intro q hlv hnm hnb
    have hndQ : ¬ D q := fun hd => hlv ((hdom q).mp hd).1
    rw [hPost.1 q hndQ hnb, hUnm q hlv hnm]
  · intro b o0 hBb ho0
    have ⟨hlvB, hMb, _⟩ := hB b hBb
    obtain ⟨_, oH, hHb, hc1, hp1, ht1, ho1, hs1, hst1⟩ := hSub0 b o0 ho0
    obtain ⟨oH2, hHb2, hnlH⟩ := hMnl b hMb o0 ho0
    rw [hHb] at hHb2; injection hHb2 with hEqO; subst hEqO
    rcases hPost.2.1 b hBb with heq | hdec
    · exact ⟨oH, heq.trans hHb, hc1, hp1, ht1, ho1, hs1, fun _ => Or.inr hnlH⟩
    · dsimp only [LkHeapMap.decSharedAt] at hdec; rw [hHb] at hdec
      simp only [LkHeapMap.insert, ↓reduceIte] at hdec
      have hfl := lkDecRc1_fields_f oH.hdr
      refine ⟨{ oH with hdr := lkDecRc1 oH.hdr }, hdec, hc1, hp1, hfl.1.trans ht1,
        hfl.2.1.trans ho1, hfl.2.2.trans hs1, fun h1 => stRcOk_dec1 (hst1 h1) hnlH⟩

/-- **Zero-`ExtraLivePinSafe` 2-Node `[nmEq, strEq]` Drop (`sfZoneCore_drop_nmEq_step`):**
drops `nmEq` (either non-last via `sfZoneCore_dec_nonLast` or last-ref 2-node `[nmEq, strEq]` via
`tempDagRcWf_worklistDropOomSafe` + `sfZoneCore_dec_freeTemp`), preserving `H0` via `LkHeapLeOn`! -/
theorem sfZoneCore_drop_nmEq_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt nmEq strEq : BitVec 64} {H0 H : LkHeapMap} {raw : RawMap} {F : Mem 64 → Prop}
    {oNm oStr : LkHeapObj} {m : Mem 64} {Q : Post [i32]}
    (hNe : nmEq ≠ strEq)
    (hNotH0Nm : H0 nmEq = none) (hNotH0Str : H0 strEq = none)
    (hLe0 : LkHeapLeOn (fun q => ∃ o, H0 q = some o) H0 H)
    (hNmH : H nmEq = some oNm) (hStrH : H strEq = some oStr)
    (hNmCh : oNm.pay.children = [1#64, strEq])
    (hStrCh : oStr.pay.children = []) (hStrRc : oStr.hdr.rc = 1#32)
    (hNmRc : oNm.hdr.rc = 1#32 ∨ lkRcIsLastRef oNm.hdr.rc = false)
    (hCore : (SfZoneCore rt H raw ⋆ F) m)
    (hDec : sfDecRealSpec (rt, nmEq, ()) m Q (fun _ _ _ _ => False)) :
    sfDecRealSpec (rt, nmEq, ()) m
      (fun r m' => Q r m' ∧ ∃ H_new : LkHeapMap,
        LkHeapLeOn (fun q => ∃ o, H0 q = some o) H0 H_new ∧
        (SfZoneCore rt H_new raw ⋆ F) m')
      (fun _ _ _ _ => False) := by
  rcases hNmRc with hRc1 | hNL
  · obtain ⟨mZ, mF, hu, hd, ⟨w, hw⟩, hF⟩ := sep_iff.mp hCore
    let D : BitVec 64 → Prop := fun x => x = nmEq ∨ x = strEq
    let B : BitVec 64 → Prop := fun _ => False
    have hDag : TempDagWf H D B (fun _ => 0#64) :=
      { disj := fun _ _ h => h,
        closed := fun x o hx ho c hc hc0 hcns => by
          rcases hx with rfl | rfl
          · rw [hNmH] at ho; injection ho with he; subst he
            rw [hNmCh] at hc
            rcases List.mem_cons.mp hc with rfl | hc2
            · exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hcns]; decide)
            · have hcs := List.mem_singleton.mp hc2; subst hcs; exact Or.inl (Or.inr rfl)
          · rw [hStrH] at ho; injection ho with he; subst he; rw [hStrCh] at hc
            exact False.elim (by cases hc),
        b_not_last := fun _ h => False.elim h,
        b_unique_parent := fun _ _ _ h => False.elim h,
        b_count_le_one := fun _ _ h => False.elim h }
    have hdNonSc : ∀ p, D p → p ≠ 0#64 ∧ isTaggedScalar p = false := fun p hp => by
      rcases hp with h | h <;> subst p
      · have hw0 := w.objWf nmEq oNm (Or.inl hNmH); exact ⟨hw0.1, hw0.2.1⟩
      · have hw0 := w.objWf strEq oStr (Or.inl hStrH); exact ⟨hw0.1, hw0.2.1⟩
    have hdNd : ([nmEq, strEq] : List (BitVec 64)).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hNe (List.mem_singleton.mp hm),
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    have hdDom : ∀ p, p ∈ ([nmEq, strEq] : List (BitVec 64)) ↔ D p := fun p => by
      simp [D]
    have hRootLast : lkRcIsLastRef oNm.hdr.rc = true := by rw [hRc1]; decide
    have h1NeNm : (1#64 : BitVec 64) ≠ nmEq := fun h => by
      have hw0 := w.objWf nmEq oNm (Or.inl hNmH)
      rw [← h] at hw0; exact absurd hw0.2.1 (by decide)
    have h1NeStr : (1#64 : BitVec 64) ≠ strEq := fun h => by
      have hw0 := w.objWf strEq oStr (Or.inl hStrH)
      rw [← h] at hw0; exact absurd hw0.2.1 (by decide)
    have hDrop := tempDagRcWf_worklistDropOomSafe hDag hdNonSc hdNd hdDom hNmH hRootLast
      (Or.inl rfl)
      (fun x hx => hx.elim (fun he => he ▸ ⟨oNm, hNmH⟩) (fun he => he ▸ ⟨oStr, hStrH⟩))
      (fun p hp o ho => by
        rcases (hdDom p).mp hp with h | h <;> subst p
        · rw [hNmH] at ho; injection ho with he; subst he
          refine ⟨1, by decide, by decide, hRc1, ?_⟩
          simp only [↓reduceIte, internalRefsAux, hNmH, hStrH, hNmCh, hStrCh, countPtr,
            Ne.symm hNe, h1NeNm]
        · rw [hStrH] at ho; injection ho with he; subst he
          refine ⟨1, by decide, by decide, hStrRc, ?_⟩
          simp only [Ne.symm hNe, ↓reduceIte, internalRefsAux, hNmH, hStrH, hNmCh, hStrCh, countPtr,
            h1NeStr])
    refine sfDecRealSpec_mono _ _ _ _ _ _
      (sfZoneCore_dec_freeTemp hnd hNmH hRootLast (Or.inl rfl) hDag hDrop hCore hDec) ?_
    rintro r m' ⟨hq, H_new, hPost, hCore'⟩
    have hLe1 : LkHeapLeOn (fun q => ∃ o, H0 q = some o) H H_new :=
      tempDagPost_lkHeapLeOn (fun x hx ⟨o, ho⟩ => by
        rcases hx with rfl | rfl
        · rw [hNotH0Nm] at ho; cases ho
        · rw [hNotH0Str] at ho; cases ho) hPost
    exact ⟨hq, H_new, hLe0.trans hLe1, hCore'⟩
  · refine sfDecRealSpec_mono _ _ _ _ _ _
      (sfZoneCore_dec_nonLast hnd (Or.inr (Or.inr ⟨oNm, hNmH, hNL⟩)) hCore hDec) ?_
    rintro r m' ⟨hq, hCore'⟩
    refine ⟨hq, H.decSharedAt nmEq, ?_, hCore'⟩
    intro q o0 hq0 ho0
    obtain ⟨oH, hHq, hp1, ht1, ho1, hs1⟩ := hLe0 q o0 hq0 ho0
    have hqNe : q ≠ nmEq := fun he => by rw [he, hNotH0Nm] at ho0; cases ho0
    refine ⟨oH, ?_, hp1, ht1, ho1, hs1⟩
    unfold LkHeapMap.decSharedAt; rw [hNmH]; simp [LkHeapMap.insert, hqNe, hHq]

/-! ## 3. Unified 1-Object Allocators (`sfZoneFresh_alloc_ctor`, `sfZoneFresh_alloc_string`) -/

private theorem allocCap_le_64_f {al : Nat} (hle : al ≤ 64) : allocCap al ≤ 2 ^ 64 := by
  have h : ∀ n : Fin 65, allocCap n.val ≤ 2 ^ 64 := by decide
  exact h ⟨al, by omega⟩

theorem sfZoneFresh_alloc_ctor {rt p : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E E' : BitVec 64 → BitVec 64 → Prop}
    {fr fr' : Bag} {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {cap : Nat} {m m' mR : Mem 64}
    (htag : tag ≤ lkMaxCtorTag) (hobjs : objs.length ≤ 4) (hsc : sc.length ≤ 9)
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hpal : p.toNat % 16 = 0)
    (hcapGe : lkCtorAlignedSize objs.length sc.length ≤ cap)
    (hcapEq : cap = allocCap (lkCtorAlignedSize objs.length sc.length))
    (hfresh : live p = none)
    (hChLive : ∀ c ∈ objs, c = 0#64 ∨ isTaggedScalar c = true ∨ 0 < fr c ∨ ∃ oc, H0 c = some oc)
    (hOldCh : ∀ c ∈ objs, c ≠ 0#64 → isTaggedScalar c = false → live0 c ≠ none →
      E' p c ∧ countPtr c objs ≤ 1 ∧ M c ∧ ∃ oc, H0 c = some oc)
    (hEsub : ∀ x c, E x c → E' x c)
    (hCons : ∀ q, q ≠ 0#64 → isTaggedScalar q = false → live0 q = none → countPtr q objs ≤ fr q)
    (hFrEq : ∀ q, (q = p → fr' q = 1) ∧
      (q ≠ p → q ≠ 0#64 → isTaggedScalar q = false → live0 q = none →
        fr' q = fr q - countPtr q objs) ∧
      (q ≠ p → (q = 0#64 ∨ isTaggedScalar q = true ∨ live0 q ≠ none) → fr' q = 0))
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag objs.length sc.length) ⋆
      array64 (p + 8#64) objs ⋆
      bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (cap - (8 + objs.length * 8 + sc.length)) ⋆ Eq mR) m') :
    SfZoneFresh rt H0 live0 raw F M E' fr' m' ∧ live0 p = none := by
  let o : LkHeapObj :=
    { hdr := lkMkCtorHdr tag objs.length sc.length, cap := cap, pay := .ctor objs sc }
  have halLe64 : lkCtorAlignedSize objs.length sc.length ≤ 64 := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have hcap64 : cap ≤ 2 ^ 64 := hcapEq ▸ allocCap_le_64_f halLe64
  have hrawLe : 8 + objs.length * 8 + sc.length ≤ lkCtorAlignedSize objs.length sc.length := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have hwfO : o.pay.Wf o.hdr o.cap := by
    dsimp only [o, LkObjPayload.Wf, lkMkCtorHdr]
    have htLt : tag < 256 := by unfold lkMaxCtorTag at htag; omega
    have hoLt : objs.length < 256 := by omega
    refine ⟨?_, ?_, ?_, by omega, hcap64⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htLt]; exact htag
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoLt]
    · unfold lkMaxCtorNumObjs; omega
  have hcsO : LkObjCsSzWf o := lkObjCsSzWf_mkCtor (by omega) hcapGe
  have hmO : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      o.atPtr p ⋆ Eq mR) m' := by
    dsimp only [o, LkHeapObj.atPtr, LkObjPayload.atPtr]; fperm hm'
  exact sfZoneFresh_insert_fresh hp0 hpns hpal rfl hwfO hcsO rfl
    (fun _ _ _ _ _ h => by cases h) hfresh hChLive hOldCh hEsub hCons hFrEq hF hm hmO

theorem sfZoneFresh_alloc_string {rt s : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {bs : List UInt8} {ulen : BitVec 64} {cap : Nat} {m m' mR : Mem 64}
    (hlen : bs.length ≤ 4)
    (hs0 : s ≠ 0#64) (hsns : isTaggedScalar s = false) (hsal : s.toNat % 16 = 0)
    (hcapGe : 32 + (bs.length + 1) ≤ cap) (hcapEq : cap = allocCap (32 + (bs.length + 1)))
    (hfresh : live s = none)
    (hFr0 : ∀ q, q = 0#64 ∨ isTaggedScalar q = true ∨ live0 q ≠ none → fr q = 0)
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert s cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (s + 24#64) ulen ⋆
      bytes (s + 32#64) (bs ++ [0]) ⋆
      region (s + BitVec.ofNat 64 (32 + (bs.length + 1)))
        (cap - (32 + (bs.length + 1))) ⋆ Eq mR) m') :
    SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle s) fr) m' ∧ live0 s = none := by
  let o : LkHeapObj :=
    { hdr := lkMkStringHdr, cap := cap,
      pay := .string (bs.length + 1) (bs.length + 1) ulen.toNat (bs ++ [0]) }
  have hcap64 : cap ≤ 2 ^ 64 := hcapEq ▸ allocCap_le_64_f (by omega)
  have hwfO : o.pay.Wf o.hdr o.cap := by
    dsimp only [o, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
    exact ⟨rfl, by omega, Nat.le_refl _, by simp, hcapGe, hcap64⟩
  have hcsO : LkObjCsSzWf o := fun _ _ h => by cases h
  have hmO : (MultiHeapInv rt regs' (live.insert s o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      o.atPtr s ⋆ Eq mR) m' := by
    dsimp only [o, LkHeapObj.atPtr, LkObjPayload.atPtr]
    have hdl : (bs ++ [0]).length = bs.length + 1 := by simp
    rw [hdl, BitVec.ofNat_toNat, BitVec.setWidth_eq]; fperm hm'
  have hsNotFr : fr s = 0 := by
    rcases hF with ⟨H, w, ds, _, _, _, hdom, _, _, _, _, _, _, _, _, _, hFrD, hmem⟩
    have h1 : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆
        (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
      dsimp only [LkDecodeZoneData.mem] at hmem; fperm hmem
    obtain ⟨_, hm1T, _⟩ := sep_tighten_r h1
    obtain ⟨_, hLvEq, _⟩ := multiHeap_rtMeta_det_f hm1T (by fperm hm)
    by_cases hpos : 0 < fr s
    · obtain ⟨_, os, hos⟩ := (hdom s).mp (hFrD s hpos)
      have := (w.objWf s os (Or.inl hos)).2.2.2.2.1
      rw [hLvEq, hfresh] at this; cases this
    · omega
  exact sfZoneFresh_insert_fresh hs0 hsns hsal rfl hwfO hcsO rfl
    (fun _ _ _ _ _ h => by cases h) hfresh
    (fun _ hc => by cases hc) (fun _ hc => by cases hc) (fun _ _ h => h)
    (fun _ _ _ _ => Nat.zero_le _)
    (fun q => ⟨fun hq => by subst q; simp [bagAdd, bagSingle, hsNotFr],
      fun hne _ _ _ => by
        change bagAdd (bagSingle s) fr q = fr q - countPtr q []
        simp [bagAdd, bagSingle, hne, countPtr],
      fun hne hbad => by simp [bagAdd, bagSingle, hne, hFr0 q hbad]⟩)
    hF hm hmO

/-! ## 4. Direct 1-Object `SfZoneCore` Alloc & `sfZoneCore_quotMkNameExp_sc_step` -/

theorem sfZoneCore_alloc_obj {rt p : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {o : LkHeapObj} {regs regs' : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {m m' mR : Mem 64}
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hpal : p.toNat % 16 = 0)
    (hrcNe : o.hdr.rc ≠ 0#32) (hwfO : o.pay.Wf o.hdr o.cap) (hcsO : LkObjCsSzWf o)
    (hmpz : o.pay.mpzBuf? = none)
    (hmpzWf : ∀ ma ms md ls lc, o.pay = .mpz ma ms md ls lc →
      ls.length < 2 ^ 31 ∧ ma.toNat < 2 ^ 31 ∧ (md ≠ 0#64 → ms.toNat = ls.length ∧ 0 < ls.length))
    (hfresh : live p = none)
    (hCore : (SfZoneCore rt H raw ⋆ F) m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      o.atPtr p ⋆ Eq mR) m') :
    H p = none ∧ (SfZoneCore rt (H.insert p o) raw ⋆ F) m' := by
  obtain ⟨mZ, mF, hu, hd, ⟨w, hw⟩, hF⟩ := sep_iff.mp hCore
  have hmem : (w.mem ⋆ F) m := sep_iff.mpr ⟨mZ, mF, hu, hd, hw, hF⟩
  have h1 : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    dsimp only [LkDecodeZoneData.mem] at hmem; fperm hmem
  obtain ⟨mR1, hm1T, hRest1⟩ := sep_tighten_r h1
  obtain ⟨rfl, rfl, _, _, _, hLoEq0, _, hMetaEq, hREq⟩ := multiHeap_rtMeta_det_f hm1T (by fperm hm)
  subst hREq
  have hp_notA : p ∉ w.addrs := fun h => by
    obtain ⟨eo, heo⟩ := (w.domH p).mpr h
    have := (w.objWf p eo (Or.inl heo)).2.2.2.2.1; rw [hfresh] at this; cases this
  have hp_H_none : H p = none := by
    cases hHp : H p with
    | none => rfl
    | some eo => exact absurd ((w.domH p).mp ⟨eo, hHp⟩) hp_notA
  have hp_raw_none : raw p = none := by
    cases hr : raw p with
    | none => rfl
    | some c => have := w.rawInLive p c hr; rw [hfresh] at this; cases this
  have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos heq => by
    subst heq; have := (w.capPos hpos).2.1; rw [hfresh] at this; cases this
  have hp_notMpz : ∀ q eo lc, (H q = some eo ∨ LkHeapMap.empty q = some eo) →
      eo.pay.mpzBuf? = some (p, lc) → False := fun q eo lc hqo hmb => by
    have := ((w.objWf q eo hqo).2.2.2.2.2.2.2 p lc hmb).2.2; rw [hfresh] at this; cases this
  have hAddrsLt : w.addrs.length + 1 < 2 ^ 64 := by
    have := lkDecodeZoneData_addrs_lt w; omega
  have hAddrsLt0 : w.addrs.length < 2 ^ 64 := by omega
  have hLoEq : (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat = w.addrs.length + 1 := by
    rw [w.liveObjs]; simp only [List.length_nil, Nat.add_zero]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hAddrsLt0, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt hAddrsLt]
  let H' : LkHeapMap := H.insert p o
  let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { regs := regs', live := w.live.insert p o.cap,
      rm := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat },
      addrs := p :: w.addrs, dsRest := w.dsRest, dsCapBytes := w.dsCapBytes,
      nd := List.nodup_cons.mpr ⟨hp_notA, w.nd⟩, qnd := List.nodup_nil,
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [H', LkHeapMap.insert]
        · simp [H', LkHeapMap.insert, hqp, w.domH q],
      domQ := w.domQ, delLen := w.delLen, delLe := w.delLe,
      liveObjs := by simp [hLoEq],
      cap0 := w.cap0,
      capPos := fun hp =>
        let ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        have hqp : q ≠ p := fun h => by rw [h, hp_raw_none] at hqc; cases hqc
        rw [AllocMap.insert_ne _ hqp]; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        have hqp : q ≠ p := fun h => by rw [h, hp_raw_none] at hqc; cases hqc
        have ⟨a, b, d, e⟩ := w.rawDisj q c hqc
        exact ⟨by simp [H', LkHeapMap.insert, hqp, a], b, d, fun r eo lc hro hmb => by
          rcases hro with hH | hQ
          · by_cases hrp : r = p
            · subst hrp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
              subst hH; rw [hmpz] at hmb; cases hmb
            · simp only [H', LkHeapMap.insert, hrp, ↓reduceIte] at hH
              exact e r eo lc (Or.inl hH) hmb
          · simp [LkHeapMap.empty] at hQ⟩,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q eo hqo => by
        rcases hqo with hH | hQ
        · by_cases hqp : q = p
          · subst hqp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
            subst hH
            exact ⟨hp0, hpns, hpal, hrcNe, by simp [AllocMap.insert], hwfO, hcsO,
              fun _ _ hmb => by rw [hmpz] at hmb; cases hmb⟩
          · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at hH
            have hwf := w.objWf q eo (Or.inl hH)
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              by rw [AllocMap.insert_ne _ hqp]; exact hwf.2.2.2.2.1,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, fun d lc hmb => ?_⟩
            have hdp : d ≠ p := fun h => hp_notMpz q eo lc (Or.inl hH) (h ▸ hmb)
            have ⟨a, b, c⟩ := hwf.2.2.2.2.2.2.2 d lc hmb
            exact ⟨a, b, by rw [AllocMap.insert_ne _ hdp]; exact c⟩
        · simp [LkHeapMap.empty] at hQ,
      mpzWf := fun q eo ma ms md ls lc hqo hpy => by
        rcases hqo with hH | hQ
        · by_cases hqp : q = p
          · subst hqp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
            subst hH; exact hmpzWf ma ms md ls lc hpy
          · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at hH
            exact w.mpzWf q eo ma ms md ls lc (Or.inl hH) hpy
        · simp [LkHeapMap.empty] at hQ,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.insert]
        · rw [AllocMap.insert_ne _ hqp, w.liveDom q]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h with h1 | h2 | h3 | h4 | h5 | ⟨r, eo, lc, hro, hmb⟩
            · exact Or.inl (List.mem_cons_of_mem p h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
            · rcases hro with hH | hQ
              · have hrp : r ≠ p := fun h => by rw [h, hp_H_none] at hH; cases hH
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨r, eo, lc, Or.inl (by simp [H', LkHeapMap.insert, hrp, hH]), hmb⟩))))
              · simp [LkHeapMap.empty] at hQ
          · rcases h with h1 | h2 | h3 | h4 | h5 | ⟨r, eo, lc, hro, hmb⟩
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact absurd rfl hqp
              · exact Or.inl h1'
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
            · rcases hro with hH | hQ
              · by_cases hrp : r = p
                · subst hrp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
                  subst hH; rw [hmpz] at hmb; cases hmb
                · simp only [H', LkHeapMap.insert, hrp, ↓reduceIte] at hH
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, eo, lc, Or.inl hH, hmb⟩))))
              · simp [LkHeapMap.empty] at hQ }
  have hm'Rest : (MultiHeapInv rt regs' (w.live.insert p o.cap) ⋆
      lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
      o.atPtr p ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m' := by
    rw [hLoEq0, hMetaEq]
    exact sep_mono_r (fun _ h => h ▸ hRest1) (by fperm hm' :
      ((MultiHeapInv rt regs' (w.live.insert p o.cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        o.atPtr p) ⋆ Eq mR1) m')
  have hObjsHead : lkHeapObjsMem H' (p :: w.addrs) = (o.atPtr p ⋆ lkHeapObjsMem H w.addrs) := by
    simp only [lkHeapObjsMem, H', LkHeapMap.insert, ↓reduceIte,
      lkHeapObjsMem_insert_not_mem_f H p o w.addrs hp_notA]
  have hDsR : lkDelStackMem { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
      [] w.dsRest w.dsCapBytes = lkDelStackMem w.rm [] w.dsRest w.dsCapBytes := rfl
  have hMem' : (w'.mem ⋆ F) m' := by
    dsimp only [LkDecodeZoneData.mem, w']; rw [hObjsHead, hDsR]; fperm hm'Rest
  exact ⟨hp_H_none, sep_mono (fun _ hx => ⟨w', hx⟩) hMem'⟩

private theorem array64_two_f (p a b : BitVec 64) :
    array64 p [a, b] = (cell64 p a ⋆ cell64 (p + 8#64) b) := by
  unfold array64; unfold array64; unfold array64; rw [sep_emp]; rfl

private theorem bytes_scalarToBytes_i64_f (a v : BitVec 64) :
    bytes a (scalarToBytes i64 v) = cell64 a v := by
  show bytes a (Int.toBytes 8 (BitVec.setWidth 64 v).toInt) = bytes a (Int.toBytes 8 v.toInt)
  rw [BitVec.setWidth_eq]

/-- `sfQuotMkNameExpRealSpec (rt, 1#64, spec, ())` step on `SfZoneCore rt H0 raw ⋆ F`: when
`ok = true`, allocates fresh 2-node `[nm, strP]` on `SfZoneCore` with `rc = 1` on both! -/
theorem sfZoneCore_quotMkNameExp_sc_step {rt spec : BitVec 64} {H0 : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i64, i32]}
    (hCore : (SfZoneCore rt H0 raw ⋆ F) m)
    (hSpec : sfQuotMkNameExpRealSpec (rt, 1#64, spec, ()) m Q (fun _ _ _ _ => False)) :
    sfQuotMkNameExpRealSpec (rt, 1#64, spec, ()) m
      (fun (ok, nm, err, ()) m' => Q (ok, nm, err, ()) m' ∧
        (ok = true → ∃ H1 strP oNm oStr,
          nm ≠ 0#64 ∧ nm ≠ strP ∧ H0 nm = none ∧ H0 strP = none ∧
          H1 nm = some oNm ∧ H1 strP = some oStr ∧
          oNm.pay.children = [1#64, strP] ∧ oNm.hdr.rc = 1#32 ∧
          oStr.pay.children = [] ∧ oStr.hdr.rc = 1#32 ∧
          (∀ q, q ≠ nm → q ≠ strP → H1 q = H0 q) ∧
          (SfZoneCore rt H1 raw ⋆ F) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [sfQuotMkNameExpRealSpec, lkCps, sfQuotMkNameRealSpec] at hSpec ⊢
  by_cases hgt : 4 < (spec >>> 48).toNat
  · rw [ite_eq_left hgt] at hSpec ⊢
    rw [ite_eq_left rfl] at hSpec ⊢
    exact ⟨hSpec, fun h => by cases h⟩
  rw [ite_eq_right hgt] at hSpec ⊢
  rcases hSpec with ⟨regs, live, rm, R, hm, hOom, hCont⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  have hBlen : (lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64)).length =
      (spec >>> 48).toNat := by simp [lkQuotPackedBytes]
  refine ⟨regs, live, rm, Eq mR, by fperm hmT,
    fun m1 ho hm1 => by
      have hm1' : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest)
          (by fperm hm1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m1)
        fperm h0
      have h0 := hOom m1 ho hm1'
      rw [ite_eq_left rfl] at h0 ⊢; exact ⟨h0, fun h => by cases h⟩,
    fun s m1 hs => ?_⟩
  rcases hs with ⟨regs1, cap1, hgeom, hs0, hsal, hsns, hge, hcap, hfr, hm1⟩
  let blen := spec >>> 48
  let ulen := (spec >>> 32) &&& 0xFFFF#64
  let rawB := spec &&& 0xFFFFFFFF#64
  let sz := blen + 1#64
  have hszTn : sz.toNat = blen.toNat + 1 := by
    dsimp only [sz, blen]
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hszEq : BitVec.ofNat 64 (blen.toNat + 1) = sz := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hszTn]
  have hm1R : (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sz ⋆ cell64 (s + 24#64) ulen ⋆
      bytes (s + 32#64) (lkQuotPackedBytes blen.toNat rawB ++ [0]) ⋆
      region (s + BitVec.ofNat 64 (32 + sz.toNat)) (cap1 - (32 + sz.toNat)) ⋆ R) m1 := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest)
      (by fperm hm1 : ((MultiHeapInv rt regs1 (live.insert s cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sz ⋆ cell64 (s + 24#64) ulen ⋆
        bytes (s + 32#64) (lkQuotPackedBytes blen.toNat rawB ++ [0]) ⋆
        region (s + BitVec.ofNat 64 (32 + sz.toNat)) (cap1 - (32 + sz.toNat))) ⋆ Eq mR) m1)
    fperm h0
  have h1 := hCont s m1 ⟨regs1, cap1, hgeom, hs0, hsal, hsns, hge, hcap, hfr, hm1R⟩
  let bs : List UInt8 := lkQuotPackedBytes blen.toNat rawB
  let oStr : LkHeapObj :=
    { hdr := lkMkStringHdr, cap := cap1,
      pay := .string (bs.length + 1) (bs.length + 1) ulen.toNat (bs ++ [0]) }
  have hcap64s : cap1 ≤ 2 ^ 64 := hcap ▸ allocCap_le_64_f (by rw [hszTn]; dsimp only [blen]; omega)
  have hwfStr : oStr.pay.Wf oStr.hdr oStr.cap := by
    dsimp only [oStr, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
    exact ⟨rfl, by omega, Nat.le_refl _, by simp, by rw [hBlen, ← hszTn]; exact hge, hcap64s⟩
  have hmStr : (MultiHeapInv rt regs1 (live.insert s oStr.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      oStr.atPtr s ⋆ Eq mR) m1 := by
    dsimp only [oStr, LkHeapObj.atPtr, LkObjPayload.atPtr]
    have hdl : (bs ++ [0]).length = bs.length + 1 := by simp
    rw [hdl, BitVec.ofNat_toNat, BitVec.setWidth_eq, hBlen, hszEq, ← hszTn]
    dsimp only [bs]; fperm hm1
  obtain ⟨hsH0None, hCore1⟩ := sfZoneCore_alloc_obj hs0 hsns hsal (by simp [oStr, lkMkStringHdr])
    hwfStr (fun _ _ h => by cases h) rfl (fun _ _ _ _ _ h => by cases h)
    hfr hCore (by fperm hmT) hmStr
  dsimp only [lkIncSpec] at h1 ⊢
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))] at h1 ⊢
  rcases h1 with ⟨ph, bs2, regs2, live2, rm2, R2, hph, hbs2, hm2, hOom2, hCont2⟩
  obtain ⟨mR2, hmT2, hRest2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m1)
  refine ⟨ph, bs2, regs2, live2, rm2, Eq mR2, hph, hbs2, by fperm hmT2,
    fun m2 ho2 hm2' => by
      have hm2R : (MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2 ⋆ R2) m2 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest2)
          (by fperm hm2' : ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ Eq mR2) m2)
        fperm h0
      exact lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ (hOom2 m2 ho2 hm2R) fun _ _ hd =>
        lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ hd fun _ _ hq => by
          dsimp only at hq ⊢; rw [ite_eq_left rfl] at hq ⊢; exact ⟨hq, fun h => by cases h⟩,
    fun nm m' hnm => ?_⟩
  rcases hnm with ⟨regs3, cap3, hgeom3, hnm0, hnmal, hnmns, hge3, hcap3, hfr3, hm'⟩
  have hm'R : (MultiHeapInv rt regs3 (live2.insert nm cap3) ⋆
      lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
      cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) s ⋆
      cell64 (nm + 24#64) (lkMixHash ph (lkHashStrBytes bs2 11#64)) ⋆
      region (nm + 32#64) (cap3 - 32) ⋆ R2) m' := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest2)
      (by fperm hm' : ((MultiHeapInv rt regs3 (live2.insert nm cap3) ⋆
        lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
        cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) s ⋆
        cell64 (nm + 24#64) (lkMixHash ph (lkHashStrBytes bs2 11#64)) ⋆
        region (nm + 32#64) (cap3 - 32)) ⋆ Eq mR2) m')
    fperm h0
  have hq' := hCont2 nm m' ⟨regs3, cap3, hgeom3, hnm0, hnmal, hnmns, hge3, hcap3, hfr3, hm'R⟩
  dsimp only at hq' ⊢; rw [ite_eq_right hnm0] at hq' ⊢
  refine ⟨hq', fun _ => ?_⟩
  let scNm : List UInt8 := scalarToBytes i64 (lkMixHash ph (lkHashStrBytes bs2 11#64))
  let oNm : LkHeapObj := { hdr := lkMkCtorHdr 1 2 8, cap := cap3, pay := .ctor [1#64, s] scNm }
  have hscLen : scNm.length = 8 := scalarToBytes_length i64 _
  have hobjLen : ([1#64, s] : List (BitVec 64)).length = 2 := rfl
  have hcap64n : cap3 ≤ 2 ^ 64 := hcap3 ▸ allocCap_le_64_f (by decide)
  have hwfNm : oNm.pay.Wf oNm.hdr oNm.cap := by
    dsimp only [oNm, LkObjPayload.Wf, lkMkCtorHdr]; rw [hobjLen, hscLen]
    exact ⟨by decide, by decide, by decide, by omega, hcap64n⟩
  have hcsNm : LkObjCsSzWf oNm := by
    have h0 := lkObjCsSzWf_mkCtor (tag := 1) (objs := [1#64, s]) (sc := scNm) (cap := cap3)
      (by rw [hobjLen, hscLen]; decide) (by rw [hobjLen, hscLen]; exact hge3)
    simpa [oNm, hobjLen, hscLen] using h0
  have hmNm : (MultiHeapInv rt regs3 (live2.insert nm oNm.cap) ⋆
      lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
      oNm.atPtr nm ⋆ Eq mR2) m' := by
    dsimp only [oNm, LkHeapObj.atPtr, LkObjPayload.atPtr]
    rw [array64_two_f, hobjLen, hscLen]
    have ha1 : (nm + 8#64) + 8#64 = nm + 16#64 := by bv_omega
    have ha2 : nm + BitVec.ofNat 64 (8 + 2 * 8) = nm + 24#64 := by bv_omega
    have ha3 : nm + BitVec.ofNat 64 (8 + 2 * 8 + 8) = nm + 32#64 := by bv_omega
    rw [ha1, ha2, ha3, show bytes (nm + 24#64) scNm =
        cell64 (nm + 24#64) (lkMixHash ph (lkHashStrBytes bs2 11#64)) from
      bytes_scalarToBytes_i64_f _ _]
    fperm hm'
  obtain ⟨hnmH1None, hCore2⟩ := sfZoneCore_alloc_obj hnm0 hnmns hnmal (by simp [oNm, lkMkCtorHdr])
    hwfNm hcsNm rfl (fun _ _ _ _ _ h => by cases h) hfr3 hCore1 (by fperm hmT2) hmNm
  have hNe : nm ≠ s := fun h => by
    rw [h] at hnmH1None; simp [LkHeapMap.insert] at hnmH1None
  have hnmH0None : H0 nm = none := by
    simp only [LkHeapMap.insert, hNe, ↓reduceIte] at hnmH1None; exact hnmH1None
  refine ⟨(H0.insert s oStr).insert nm oNm, s, oNm, oStr, hnm0, hNe, hnmH0None, hsH0None,
    by simp [LkHeapMap.insert], by simp [LkHeapMap.insert, Ne.symm hNe],
    rfl, rfl, rfl, rfl, fun q hqn hqs => by simp [LkHeapMap.insert, hqn, hqs], hCore2⟩

end

#assert_std3 TopoFresh
#assert_std3 StRcOk
#assert_std3 SfZoneFresh
#assert_std3 tempDagRcWf_worklistDropOomSafe
#assert_std3 sfZoneFresh_mono
#assert_std3 sfZoneFresh_mono_ext
#assert_std3 sfZoneFresh_refl
#assert_std3 sfZoneFresh_same_live
#assert_std3 sfZoneFresh_inc_old
#assert_std3 sfZoneFresh_inc_fresh_single
#assert_std3 sfZoneFresh_drop_temp
#assert_std3 sfZoneCore_drop_nmEq_step
#assert_std3 sfZoneFresh_alloc_ctor
#assert_std3 sfZoneFresh_alloc_string
#assert_std3 sfZoneCore_alloc_obj
#assert_std3 sfZoneCore_quotMkNameExp_sc_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneFresh
