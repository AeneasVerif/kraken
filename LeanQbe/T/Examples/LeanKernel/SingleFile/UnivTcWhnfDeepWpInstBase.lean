/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `LkTwoZoneExtInv` Invariant & Operational C0 Bridges (`UnivTcWhnfDeepWpInstBase`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-B shard providing:

1. **Exact `LkRcAcc` Refcount Accounting & Worklist-Drop Soundness**:
   - `lkRcAcc_weaken_R`, `lkRcAcc_inc`, `lkRcAcc_dec_shared`, `lkRcAcc_alloc_leaf`,
   - `lkRcAcc_drop_exists`: dropping any owned last-ref object from `LkRcAcc H addrs (rcAdd1 R o)`
     terminates in `LkWorklistDrop`, preserves `LkRcAcc H' addrs' R`, and preserves
     `LkHeapLeOn (HeapReach H (rcSupp R)) H H'`.
2. **Concrete Heap-Indexed `TcConcreteInvH cfg H R A Δ lps k m`**:
   - Backed by `LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cacheAlloc A)`,
     `LkRcAcc H addrs (R_tc + R)` covering `tc.lparams`, `tc.lctx.head`, and `envP` active slots,
     `lkTypeCheckerMem`, `cell64 cfg.st cfg.rt`, `cell64 (cfg.st + 8#64) cfg.pool`,
     `cell64 (cfg.st + 16#64) cfg.envP`, `lkExprMapHdrMem (cfg.st + 88#64)`, and `lkEnvLiveMemCov`.
3. **Structural `inv_*` & Operational Compiled-C0 Spec Transitions on `TcConcreteInvH`**:
   - All `6` structural `inv_*` obligations (`wf`, `ptrs`, `err`, `nat_max`, `rec_exit`,
     `nat_depth`),
   - Operational C0 transitions (`lk_inc`, `lk_dec`, `lk_tc_set_err`, `lk_tc_check_nat_size`,
     `lk_tc_get_count_arg`, `lk_tc_u64_vec_{alloc,free,fill_fwd,fill_rev}`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfDeepWpInstBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. `LkRcAcc` Refcount Accounting & Worklist-Drop Soundness -/

private theorem lkInDeg_congr {H1 H2 : LkHeapMap} :
    ∀ (addrs : List (BitVec 64)) (q : BitVec 64),
      (∀ p ∈ addrs, ∀ o1, H1 p = some o1 → ∃ o2, H2 p = some o2 ∧ o2.pay = o1.pay) →
      (∀ p ∈ addrs, H1 p = none → H2 p = none) →
      lkInDeg H1 addrs q = lkInDeg H2 addrs q
  | [], _, _, _ => rfl
  | p :: ps, q, hs, hn => by
    dsimp only [lkInDeg]
    have hrest := lkInDeg_congr ps q (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    rw [hrest]
    cases h1 : H1 p with
    | none => rw [hn p List.mem_cons_self h1]
    | some o1 => obtain ⟨o2, h2, hp⟩ := hs p List.mem_cons_self o1 h1; rw [h2]; dsimp only; rw [hp]

private theorem lkInDeg_pos_of_child {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p q : BitVec 64} {o : LkHeapObj},
      p ∈ addrs → H p = some o → q ∈ o.pay.children → 0 < lkInDeg H addrs q
  | [], _, _, _, hp, _, _ => by cases hp
  | a :: ps, p, q, o, hp, hHo, hq => by
    dsimp only [lkInDeg]
    rcases List.mem_cons.mp hp with rfl | hmem
    · rw [hHo]; dsimp only; have hpos : 0 < o.pay.children.count q := List.count_pos_iff.mpr hq
      omega
    · have ih := lkInDeg_pos_of_child hmem hHo hq; omega

private theorem lkInDeg_erase_eq {H : LkHeapMap} {o : BitVec 64} {eo : LkHeapObj}
    (ho : H o = some eo) :
    ∀ {addrs : List (BitVec 64)} (q : BitVec 64), addrs.Nodup → o ∈ addrs →
      lkInDeg H addrs q = eo.pay.children.count q + lkInDeg (H.erase o) (addrs.erase o) q
  | [], _, _, hm => by cases hm
  | a :: ps, q, hnd, hm => by
    rw [List.nodup_cons] at hnd
    by_cases hao : a = o
    · subst hao
      simp only [List.erase_cons_head, lkInDeg, ho]
      congr 1
      refine lkInDeg_congr ps q (fun p hp o1 h1 => ?_) (fun p hp h1 => ?_)
      · have hne : p ≠ a := fun h => hnd.1 (h ▸ hp)
        exact ⟨o1, by simp [LkHeapMap.erase, hne, h1], rfl⟩
      · have hne : p ≠ a := fun h => hnd.1 (h ▸ hp)
        simp [LkHeapMap.erase, hne, h1]
    · have hne_beq : (a == o) = false := beq_false_of_ne hao
      have hmemP : o ∈ ps := (List.mem_cons.mp hm).resolve_left (Ne.symm hao)
      rw [List.erase_cons_tail (by simp [hne_beq])]
      dsimp only [lkInDeg]
      rw [lkInDeg_erase_eq ho q hnd.2 hmemP]
      have her : (H.erase o) a = H a := by simp [LkHeapMap.erase, hao]
      rw [her]; omega

private theorem lkInDeg_insert_fresh {H : LkHeapMap} {r : BitVec 64} {eo : LkHeapObj}
    {addrs : List (BitVec 64)} (hr : r ∉ addrs) (q : BitVec 64) :
    lkInDeg (H.insert r eo) (r :: addrs) q = eo.pay.children.count q + lkInDeg H addrs q := by
  dsimp only [lkInDeg]; simp only [LkHeapMap.insert, ↓reduceIte]; congr 1
  refine lkInDeg_congr addrs q (fun p hp o1 h1 => ?_) (fun p hp h1 => ?_)
  · have hne : p ≠ r := fun h => hr (h ▸ hp)
    simp only [LkHeapMap.insert, hne, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩
  · have hne : p ≠ r := fun h => hr (h ▸ hp)
    simp only [LkHeapMap.insert, hne, ↓reduceIte] at h1; exact h1

theorem lkRcAcc_weaken_R {H : LkHeapMap} {addrs : List (BitVec 64)} {R1 R2 : BitVec 64 → Nat}
    (hle : ∀ p, R2 p ≤ R1 p) (h : LkRcAcc H addrs R1) : LkRcAcc H addrs R2 :=
  ⟨h.1, h.2.1, fun p o ho => (h.2.2 p o ho).elim Or.inl fun ⟨hb, hp, hu⟩ =>
    Or.inr ⟨by have := hle p; omega, hp, hu⟩⟩

theorem lkRcInv_weaken_R {H : LkHeapMap} {R1 R2 : BitVec 64 → Nat}
    (hle : ∀ p, R2 p ≤ R1 p) (h : LkRcInv H R1) : LkRcInv H R2 :=
  let ⟨addrs, ha⟩ := h; ⟨addrs, lkRcAcc_weaken_R hle ha⟩

theorem lkRcAcc_inc {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    (h : LkRcAcc H addrs R) (x : BitVec 64) : LkRcAcc (H.incAtN x 1) addrs (rcAdd1 R x) := by
  have hdom : ∀ p, (∃ o, (H.incAtN x 1) p = some o) ↔ p ∈ addrs := by
    intro p; rw [← h.2.1 p]; unfold LkHeapMap.incAtN
    cases hx : H x with
    | none => rfl
    | some ox =>
      by_cases hpx : p = x
      · subst hpx; simp [LkHeapMap.insert, hx]
      · simp [LkHeapMap.insert, hpx]
  have hind : ∀ q, lkInDeg (H.incAtN x 1) addrs q = lkInDeg H addrs q := fun q => by
    refine lkInDeg_congr addrs q (fun p _ o1 h1 => ?_) (fun p _ h1 => ?_)
    · unfold LkHeapMap.incAtN at h1
      cases hx : H x with
      | none => rw [hx] at h1; exact ⟨o1, h1, rfl⟩
      | some ox =>
        rw [hx] at h1
        by_cases hpx : p = x
        · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1; subst h1
          exact ⟨ox, hx, rfl⟩
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩
    · unfold LkHeapMap.incAtN at h1
      cases hx : H x with
      | none => rw [hx] at h1; exact h1
      | some ox =>
        rw [hx] at h1
        by_cases hpx : p = x
        · subst hpx; simp [LkHeapMap.insert] at h1
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at h1; exact h1
  refine ⟨h.1, hdom, fun p o ho => ?_⟩
  rw [hind p]; unfold LkHeapMap.incAtN at ho; unfold rcAdd1
  cases hx : H x with
  | none =>
    rw [hx] at ho; dsimp only at ho
    have hne : p ≠ x := fun heq => by rw [heq, hx] at ho; cases ho
    rw [ite_eq_right hne, Nat.add_zero]; exact h.2.2 p o ho
  | some ox =>
    rw [hx] at ho; dsimp only at ho
    by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
      rw [ite_eq_left rfl]
      rcases h.2.2 p ox hx with hsk | ⟨hb, hpos, hub⟩
      · left; unfold lkIncRcN
        rw [hsk, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        exact hsk
      · unfold lkIncRcN
        have hne0 : ¬(1 = 0 ∨ ox.hdr.rc = 0#32) := fun hc =>
          hc.elim (by decide) fun h0 => by rw [h0] at hpos; exact absurd hpos (by decide)
        rw [ite_eq_right hne0, ite_eq_left hub]
        by_cases hlim : ox.hdr.rc.toNat + 1 < 2 ^ 31
        · rw [ite_eq_left hlim]; right
          have hadd : (BitVec.ofNat 32 (ox.hdr.rc.toNat + 1)).toNat = ox.hdr.rc.toNat + 1 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          dsimp only; rw [hadd]; omega
        · rw [ite_eq_right hlim]; exact Or.inl rfl
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at ho
      rw [ite_eq_right hpx, Nat.add_zero]; exact h.2.2 p o ho

theorem lkRcInv_inc {H : LkHeapMap} {R : BitVec 64 → Nat} (h : LkRcInv H R) (x : BitVec 64) :
    LkRcInv (H.incAtN x 1) (rcAdd1 R x) :=
  let ⟨addrs, ha⟩ := h; ⟨addrs, lkRcAcc_inc ha x⟩

theorem lkRcAcc_dec_shared {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    {o : BitVec 64} {obj : LkHeapObj} (h : LkRcAcc H addrs (rcAdd1 R o))
    (ho : H o = some obj) (hnf : lkRcIsLastRef obj.hdr.rc = false) :
    LkRcAcc (H.decSharedAt o) addrs R := by
  have hdom : ∀ p, (∃ x, (H.decSharedAt o) p = some x) ↔ p ∈ addrs := by
    intro p; rw [← h.2.1 p]; unfold LkHeapMap.decSharedAt; rw [ho]
    by_cases hpo : p = o
    · subst hpo; simp [LkHeapMap.insert, ho]
    · simp [LkHeapMap.insert, hpo]
  have hind : ∀ q, lkInDeg (H.decSharedAt o) addrs q = lkInDeg H addrs q := fun q => by
    refine lkInDeg_congr addrs q (fun p _ o1 h1 => ?_) (fun p _ h1 => ?_)
    · unfold LkHeapMap.decSharedAt at h1; rw [ho] at h1
      by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1; subst h1
        exact ⟨obj, ho, rfl⟩
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩
    · unfold LkHeapMap.decSharedAt at h1; rw [ho] at h1
      by_cases hpo : p = o
      · subst hpo; simp [LkHeapMap.insert] at h1
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at h1; exact h1
  refine ⟨h.1, hdom, fun p x hx => ?_⟩
  rw [hind p]; unfold LkHeapMap.decSharedAt at hx; rw [ho] at hx
  by_cases hpo : p = o
  · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx; subst hx
    rcases h.2.2 p obj ho with hsk | ⟨hb, hpos, hub⟩
    · left; unfold lkDecRc1; rw [hsk, ite_eq_right (by decide), ite_eq_right (by decide)]; exact hsk
    · unfold rcAdd1 at hb; rw [ite_eq_left rfl] at hb
      unfold lkRcIsLastRef at hnf
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnf
      have hne1 : obj.hdr.rc.toNat ≠ 1 := fun he => hnf.1 (BitVec.eq_of_toNat_eq he)
      have hcond : 1 < obj.hdr.rc.toNat ∧ obj.hdr.rc.toNat < 2 ^ 31 := ⟨by omega, hub⟩
      have hd : (lkDecRc1 obj.hdr).rc = obj.hdr.rc - 1#32 := by
        unfold lkDecRc1; rw [ite_eq_left hcond]
      have hsub : (obj.hdr.rc - 1#32).toNat = obj.hdr.rc.toNat - 1 := by
        have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1n]
      right; rw [hd, hsub]; omega
  · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx
    rcases h.2.2 p x hx with hsk | ⟨hb, hpos, hub⟩
    · exact Or.inl hsk
    · unfold rcAdd1 at hb; rw [ite_eq_right hpo, Nat.add_zero] at hb; exact Or.inr ⟨hb, hpos, hub⟩

theorem lkRcAcc_alloc_leaf {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    {r : BitVec 64} {eo : LkHeapObj} (h : LkRcAcc H addrs R) (hnd : LkHeapNoDanglingH H)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H r = none)
    (hrc1 : eo.hdr.rc = 1#32) (hR0 : R r = 0)
    (hsc : ∀ c ∈ eo.pay.children, c ≠ r ∧ H c = none) :
    LkRcAcc (H.insert r eo) (r :: addrs) (rcAdd1 R r) := by
  have hrNotMem : r ∉ addrs := fun hm => by
    obtain ⟨o, ho⟩ := (h.2.1 r).mpr hm; rw [hfresh] at ho; cases ho
  have hindR0 : lkInDeg H addrs r = 0 := by
    cases h0 : Nat.eq_zero_or_pos (lkInDeg H addrs r) with
    | inl hz => exact hz
    | inr hpos =>
      have hex : ∀ xs, 0 < lkInDeg H xs r → ∃ p o, H p = some o ∧ r ∈ o.pay.children := by
        intro xs; induction xs with
        | nil => intro hp; cases hp
        | cons a tl ih =>
          intro hp; dsimp only [lkInDeg] at hp
          cases ha : H a with
          | none => rw [ha, Nat.zero_add] at hp; exact ih hp
          | some oa =>
            rw [ha] at hp; dsimp only at hp
            by_cases hc : 0 < oa.pay.children.count r
            · exact ⟨a, oa, ha, List.count_pos_iff.mp hc⟩
            · exact ih (by omega)
      obtain ⟨p, op, hHp, hch⟩ := hex addrs hpos
      rcases hnd p op hHp r hch with h0 | hs | ⟨or0, hor0⟩
      · exact False.elim (hr0 h0)
      · rw [hrns] at hs; exact Bool.noConfusion hs
      · rw [hfresh] at hor0; cases hor0
  refine ⟨List.nodup_cons.mpr ⟨hrNotMem, h.1⟩, fun p => ?_, fun p o ho => ?_⟩
  · by_cases hpr : p = r
    · subst hpr; simp [LkHeapMap.insert]
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte, List.mem_cons, false_or]; exact h.2.1 p
  · rw [lkInDeg_insert_fresh hrNotMem p]; unfold rcAdd1
    by_cases hpr : p = r
    · subst hpr; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
      have hcnt0 : eo.pay.children.count p = 0 :=
        List.count_eq_zero.mpr fun hm => (hsc p hm).1 rfl
      right; rw [hcnt0, hindR0, hR0, hrc1]; simp
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte] at ho
      have hcnt0 : eo.pay.children.count p = 0 :=
        List.count_eq_zero.mpr fun hm => by rw [(hsc p hm).2] at ho; cases ho
      rw [hcnt0, Nat.zero_add, ite_eq_right hpr, Nat.add_zero]
      exact h.2.2 p o ho

/-- Pure pigeonhole bound for nodup `Nat` lists below `N` (proves `addrs.length < 2 ^ 64`). -/
private theorem nodup_lt_length_le :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, xs, hnd, hlt => by
    by_cases hN : N ∈ xs
    · have hndE : (xs.erase N).Nodup := List.Nodup.erase N hnd
      have hltE : ∀ x ∈ xs.erase N, x < N := fun x hx => by
        have hne : x ≠ N := fun heq => List.Nodup.not_mem_erase hnd (heq ▸ hx)
        have hlt1 := hlt x (List.mem_of_mem_erase hx); omega
      have ih := nodup_lt_length_le N (xs.erase N) hndE hltE
      have hlenE := List.length_erase_of_mem hN
      have hpos : 0 < xs.length := List.length_pos_of_mem hN
      omega
    · have hlt' : ∀ x ∈ xs, x < N := fun x hx => by
        have h1 := hlt x hx
        have hne : x ≠ N := fun heq => hN (heq ▸ hx)
        omega
      exact Nat.le_trans (nodup_lt_length_le N xs hnd hlt') (Nat.le_succ N)

private theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {xs : List α}, xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_,
      nodup_map_inj hnd.2 fun x hx y hy hxy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact hnd.1 ((hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hfb.symm) ▸ hb)

theorem nodup_bv64_nonzero_len_lt {addrs : List (BitVec 64)} (hnd : addrs.Nodup)
    (hne0 : ∀ p ∈ addrs, p ≠ 0#64) : addrs.length < 2 ^ 64 := by
  let ns : List Nat := addrs.map fun p => p.toNat - 1
  have hposOf : ∀ p ∈ addrs, 0 < p.toNat := fun p hp =>
    match Nat.eq_zero_or_pos p.toNat with
    | Or.inl hz => False.elim (hne0 p hp (BitVec.eq_of_toNat_eq hz))
    | Or.inr hpos => hpos
  have hndN : ns.Nodup := nodup_map_inj hnd fun a ha b hb heq => by
    have ha0 := hposOf a ha; have hb0 := hposOf b hb
    exact BitVec.eq_of_toNat_eq (by omega)
  have hltN : ∀ x ∈ ns, x < 2 ^ 64 - 1 := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hp0 := hposOf p hp; have hpLt : p.toNat < 2 ^ 64 := p.isLt; omega
  have hle := nodup_lt_length_le (2 ^ 64 - 1) ns hndN hltN
  simp only [ns, List.length_map] at hle; omega

private def lkQChildCnt (Hq : LkHeapMap) : List (BitVec 64) → BitVec 64 → Nat
  | [], _ => 0
  | q :: qs, p =>
    (match Hq q with | some o => o.pay.children.count p | none => 0) + lkQChildCnt Hq qs p

private theorem lkQChildCnt_congr {Hq1 Hq2 : LkHeapMap} :
    ∀ (Q : List (BitVec 64)) (p : BitVec 64),
      (∀ q ∈ Q, Hq1 q = Hq2 q) → lkQChildCnt Hq1 Q p = lkQChildCnt Hq2 Q p
  | [], _, _ => rfl
  | q :: qs, p, heq => by
    dsimp only [lkQChildCnt]
    rw [heq q List.mem_cons_self,
      lkQChildCnt_congr qs p fun x hx => heq x (List.mem_cons_of_mem _ hx)]

private theorem lkQChildCnt_append (Hq : LkHeapMap) :
    ∀ (Q1 Q2 : List (BitVec 64)) (p : BitVec 64),
      lkQChildCnt Hq (Q1 ++ Q2) p = lkQChildCnt Hq Q1 p + lkQChildCnt Hq Q2 p
  | [], _, _ => by simp [lkQChildCnt]
  | q :: qs, Q2, p => by simp only [List.cons_append, lkQChildCnt, lkQChildCnt_append Hq qs]; omega

private theorem lkQChildCnt_zero_not_mem {Hq : LkHeapMap} :
    ∀ {Q : List (BitVec 64)} {c : BitVec 64},
      lkQChildCnt Hq Q c = 0 → ∀ q ∈ Q, ∀ oq, Hq q = some oq → c ∉ oq.pay.children
  | [], _, _, _, hq, _, _ => by cases hq
  | a :: qs, c, hz, q, hq, oq, hoq => by
    dsimp only [lkQChildCnt] at hz
    rcases List.mem_cons.mp hq with rfl | hmem
    · rw [hoq] at hz; dsimp only at hz; exact List.count_eq_zero.mp (by omega)
    · exact lkQChildCnt_zero_not_mem (by omega) q hmem oq hoq

private def DropInv (H0 : LkHeapMap) (R : BitVec 64 → Nat) (H Hq : LkHeapMap)
    (addrs Q rem : List (BitVec 64)) : Prop :=
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧ Q.Nodup ∧
  (∀ q, (∃ o, Hq q = some o) ↔ q ∈ Q) ∧
  (∀ p, H p = none ∨ Hq p = none) ∧
  (∀ x ∈ rem, LkLiveObjAtH H x) ∧
  (∀ q oq, Hq q = some oq → ∀ x ∈ oq.pay.children, LkLiveObjAtH H x) ∧
  (∀ p o, H p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧
    o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
    o.cap = o0.cap) ∧
  (∀ p, 0 < R p → H0 p ≠ none → ∃ o, H p = some o) ∧
  LkRcAcc H addrs (fun p => R p + rem.count p + lkQChildCnt Hq Q p)

private theorem dropInv_child_step {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {H Hq : LkHeapMap} {addrs Q cs : List (BitVec 64)} {c : BitVec 64}
    (hinv : DropInv H0 R H Hq addrs Q (c :: cs)) :
    ∃ H1 Q1 Hq1 addrs1,
      lkDecChildStep H Hq LkPersistMap.empty Q c = some (H1, Q1, Hq1) ∧
      addrs1.length + Q1.length = addrs.length + Q.length ∧ Q.length ≤ Q1.length ∧
      DropInv H0 R H1 Hq1 addrs1 Q1 cs := by
  obtain ⟨hwf, hnd, hqnd, hdomQ, hdisj, hremL, hqL, hsub0, hRlive, hacc⟩ := hinv
  unfold lkDecChildStep
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip]
    refine ⟨H, Q, Hq, addrs, rfl, rfl, Nat.le_refl _,
      hwf, hnd, hqnd, hdomQ, hdisj, fun x hx => hremL x (List.mem_cons_of_mem _ hx), hqL,
      hsub0, hRlive,
      lkRcAcc_weaken_R (fun p => by simp only [List.count_cons]; split <;> omega) hacc⟩
  · rw [ite_eq_right hskip]; dsimp only [LkPersistMap.empty]
    have hclive : ∃ ec, H c = some ec := by
      rcases hremL c List.mem_cons_self with h0 | hsc | hlive
      · exact False.elim (hskip (Or.inl h0))
      · exact False.elim (hskip (Or.inr hsc))
      · exact hlive
    obtain ⟨ec, hHc⟩ := hclive
    rw [hHc]; dsimp only
    by_cases hlast : lkRcIsLastRef ec.hdr.rc = true
    · rw [ite_eq_left hlast]
      have hcMem : c ∈ addrs := (hacc.2.1 c).mp ⟨ec, hHc⟩
      have hrc1 : ec.hdr.rc.toNat = 1 ∧ lkInDeg H addrs c = 0 ∧ R c = 0 ∧
          cs.count c = 0 ∧ lkQChildCnt Hq Q c = 0 := by
        rcases hacc.2.2 c ec hHc with hsk | ⟨hb, hpos, hub⟩
        · rw [hsk] at hlast; exact absurd hlast (by decide)
        · unfold lkRcIsLastRef at hlast; simp only [Bool.or_eq_true, beq_iff_eq] at hlast
          have h1 : ec.hdr.rc = 1#32 := hlast.resolve_right fun hm => by
            rw [hm] at hub; exact absurd hub (by decide)
          rw [h1] at hb; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hb
          have h1n : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1n] at hb
          exact ⟨by rw [h1]; rfl, by omega, by omega, by omega, by omega⟩
      have hcNotQ : c ∉ Q := fun hm => by
        obtain ⟨oq, hoq⟩ := (hdomQ c).mpr hm
        rcases hdisj c with hn | hn
        · rw [hHc] at hn; cases hn
        · rw [hoq] at hn; cases hn
      have hlenE : (addrs.erase c).length + 1 = addrs.length := by
        have := List.length_erase_of_mem hcMem
        have hpos : 0 < addrs.length := List.length_pos_of_mem hcMem; omega
      have hliveErase : ∀ x, x ≠ c → LkLiveObjAtH H x → LkLiveObjAtH (H.erase c) x :=
        fun x hne hx => hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
          Or.inr (Or.inr ⟨ox, by simp [LkHeapMap.erase, hne, hox]⟩)
      refine ⟨H.erase c, Q ++ [c], Hq.insert c ec, addrs.erase c, rfl,
        by simp; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p o ho
        by_cases hpc : p = c
        · subst hpc; simp [LkHeapMap.erase] at ho
        · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho; exact hwf p o ho
      · intro p o ho ch hch
        by_cases hpc : p = c
        · subst hpc; simp [LkHeapMap.erase] at ho
        · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho
          have hchNe : ch ≠ c := fun heq => by
            subst heq
            have hpos := lkInDeg_pos_of_child ((hacc.2.1 p).mp ⟨o, ho⟩) ho hch; omega
          exact hliveErase ch hchNe (hnd p o ho ch hch)
      · rw [List.nodup_append]; exact ⟨hqnd, List.Pairwise.cons (fun _ h => by cases h) .nil,
          fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hcNotQ hx⟩
      · intro q
        by_cases hqc : q = c
        · subst hqc; simp [LkHeapMap.insert]
        · simp only [LkHeapMap.insert, hqc, ↓reduceIte, List.mem_append, List.mem_singleton,
            or_false]; exact hdomQ q
      · intro p
        by_cases hpc : p = c
        · subst hpc; exact Or.inl (by simp [LkHeapMap.erase])
        · simp only [LkHeapMap.erase, LkHeapMap.insert, hpc, ↓reduceIte]; exact hdisj p
      · intro x hx
        have hxc : x ≠ c := fun heq => by
          subst heq; exact absurd hx (List.count_eq_zero.mp hrc1.2.2.2.1)
        exact hliveErase x hxc (hremL x (List.mem_cons_of_mem _ hx))
      · intro q oq hoq x hx
        by_cases hqc : q = c
        · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hoq; subst hoq
          have hxc : x ≠ q := fun heq => by
            subst heq; have hpos := lkInDeg_pos_of_child hcMem hHc hx; omega
          exact hliveErase x hxc (hnd q ec hHc x hx)
        · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hoq
          have hxc : x ≠ c := fun heq => by
            subst heq
            exact lkQChildCnt_zero_not_mem hrc1.2.2.2.2 q ((hdomQ q).mp ⟨oq, hoq⟩) oq hoq hx
          exact hliveErase x hxc (hqL q oq hoq x hx)
      · intro p o ho
        by_cases hpc : p = c
        · subst hpc; simp [LkHeapMap.erase] at ho
        · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho; exact hsub0 p o ho
      · intro p hp h0p
        have hpc : p ≠ c := fun heq => by subst heq; omega
        obtain ⟨o, ho⟩ := hRlive p hp h0p
        exact ⟨o, by simp [LkHeapMap.erase, hpc, ho]⟩
      · refine ⟨List.Nodup.erase c hacc.1, fun p => ?_, fun p o ho => ?_⟩
        · by_cases hpc : p = c
          · subst hpc
            exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
              fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte,
              List.mem_erase_of_ne hpc]; exact hacc.2.1 p
        · have hpc : p ≠ c := fun heq => by subst heq; simp [LkHeapMap.erase] at ho
          simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho
          have hindEq := lkInDeg_erase_eq hHc p hacc.1 hcMem
          have hqEq : lkQChildCnt (Hq.insert c ec) (Q ++ [c]) p =
              lkQChildCnt Hq Q p + ec.pay.children.count p := by
            rw [lkQChildCnt_append]
            have h1 : lkQChildCnt (Hq.insert c ec) Q p = lkQChildCnt Hq Q p :=
              lkQChildCnt_congr Q p fun q hq => by
                have hne : q ≠ c := fun heq => hcNotQ (heq ▸ hq)
                simp [LkHeapMap.insert, hne]
            rw [h1]; dsimp only [lkQChildCnt]; simp [LkHeapMap.insert]
          rcases hacc.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
          · exact Or.inl hsk
          · right; dsimp only at hb ⊢; rw [hqEq]
            have hcntC : (c :: cs).count p = cs.count p := by
              rw [List.count_cons, beq_false_of_ne (Ne.symm hpc)]; simp
            rw [hcntC] at hb; omega
    · have hnf : lkRcIsLastRef ec.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      rw [ite_eq_right hlast]
      have hdecAcc := lkRcAcc_dec_shared
        (R := fun p => R p + cs.count p + lkQChildCnt Hq Q p)
        (by
          have hEq : rcAdd1 (fun p => R p + cs.count p + lkQChildCnt Hq Q p) c =
              (fun p => R p + (c :: cs).count p + lkQChildCnt Hq Q p) := by
            funext p; unfold rcAdd1; rw [List.count_cons]; by_cases hpc : p = c
            · subst hpc; simp; omega
            · rw [beq_false_of_ne (Ne.symm hpc), ite_eq_right hpc]; simp
          rwa [hEq]) hHc hnf
      have hdomD : ∀ p, (∃ x, (H.decSharedAt c) p = some x) ↔ (∃ x, H p = some x) := fun p => by
        rw [hdecAcc.2.1 p, ← hacc.2.1 p]
      have hliveD : ∀ x, LkLiveObjAtH H x → LkLiveObjAtH (H.decSharedAt c) x := fun x hx =>
        hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun h2 =>
          Or.inr (Or.inr ((hdomD x).mpr h2))
      refine ⟨H.decSharedAt c, Q, Hq, addrs, rfl, rfl, Nat.le_refl _,
        fun p o ho => ?_, fun p o ho ch hch => ?_, hqnd, hdomQ, fun p => ?_,
        fun x hx => hliveD x (hremL x (List.mem_cons_of_mem _ hx)),
        fun q oq hoq x hx => hliveD x (hqL q oq hoq x hx),
        fun p o ho => ?_, fun p hp h0p => ?_, hdecAcc⟩
      · obtain ⟨o1, ho1⟩ := (hdomD p).mp ⟨o, ho⟩; exact hwf p o1 ho1
      · unfold LkHeapMap.decSharedAt at ho; rw [hHc] at ho
        by_cases hpc : p = c
        · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
          exact hliveD ch (hnd p ec hHc ch hch)
        · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho
          exact hliveD ch (hnd p o ho ch hch)
      · rcases hdisj p with hn | hn
        · left; cases hd : (H.decSharedAt c) p with
          | none => rfl
          | some x => obtain ⟨y, hy⟩ := (hdomD p).mp ⟨x, hd⟩; rw [hn] at hy; cases hy
        · exact Or.inr hn
      · unfold LkHeapMap.decSharedAt at ho; rw [hHc] at ho
        by_cases hpc : p = c
        · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
          obtain ⟨o0, h0, hp0, ht0, ho0, hc0, hcap0⟩ := hsub0 p ec hHc
          have hfl : (lkDecRc1 ec.hdr).tag = ec.hdr.tag ∧
              (lkDecRc1 ec.hdr).other = ec.hdr.other ∧ (lkDecRc1 ec.hdr).csSz = ec.hdr.csSz := by
            unfold lkDecRc1; split; exact ⟨rfl, rfl, rfl⟩; split <;> exact ⟨rfl, rfl, rfl⟩
          exact ⟨o0, h0, hp0, hfl.1.trans ht0, hfl.2.1.trans ho0, hfl.2.2.trans hc0, hcap0⟩
        · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho; exact hsub0 p o ho
      · exact (hdomD p).mpr (hRlive p hp h0p)

private theorem dropInv_children_steps {H0 : LkHeapMap} {R : BitVec 64 → Nat} :
    ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)},
      DropInv H0 R H Hq addrs Q cs →
      ∃ H1 Q1 Hq1 addrs1,
        lkDecChildrenSteps LkPersistMap.empty H Q Hq cs = some (H1, Q1, Hq1) ∧
        addrs1.length + Q1.length = addrs.length + Q.length ∧ Q.length ≤ Q1.length ∧
        DropInv H0 R H1 Hq1 addrs1 Q1 []
  | [], H, Hq, addrs, Q, hinv => ⟨H, Q, Hq, addrs, rfl, rfl, Nat.le_refl _, hinv⟩
  | c :: cs, H, Hq, addrs, Q, hinv => by
    obtain ⟨Hm, Qm, Hqm, addrsM, h1, hlen1, hqle1, hinvM⟩ := dropInv_child_step hinv
    obtain ⟨H1, Q1, Hq1, addrs1, h2, hlen2, hqle2, hinv1⟩ := dropInv_children_steps hinvM
    refine ⟨H1, Q1, Hq1, addrs1, ?_, hlen2.trans hlen1, Nat.le_trans hqle1 hqle2, hinv1⟩
    dsimp only [lkDecChildrenSteps]; rw [h1]; exact h2

private theorem dropInv_worklist_loop {H0 : LkHeapMap} {R : BitVec 64 → Nat} :
    ∀ (bound : Nat) {cur : BitVec 64} {oc : LkHeapObj} {H Hq : LkHeapMap}
      {addrs Q : List (BitVec 64)},
      addrs.length + Q.length ≤ bound →
      DropInv H0 R H Hq addrs Q oc.pay.children →
      ∃ steps H' addrs',
        LkWorklistDropN LkPersistMap.empty steps cur oc H Q Hq bound H' ∧
        DropInv H0 R H' LkHeapMap.empty addrs' [] [] := by
  intro bound; induction bound with
  | zero =>
    intro cur oc H Hq addrs Q hle hinv
    obtain ⟨H1, Q1, Hq1, addrs1, hch, hlen, hqle, hinv1⟩ := dropInv_children_steps hinv
    have hq1 : Q1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hq1
    have hq0 : Q = [] := List.eq_nil_of_length_eq_zero (by simpa using hqle)
    subst hq0
    have hHq0 : Hq = LkHeapMap.empty := funext fun q => by
      cases hq : Hq q with
      | none => rfl
      | some o => nomatch (hinv.2.2.2.1 q).mp ⟨o, hq⟩
    subst hHq0
    have hHqEmpty : Hq1 = LkHeapMap.empty := funext fun q => by
      cases hq : Hq1 q with
      | none => rfl
      | some o => nomatch (hinv1.2.2.2.1 q).mp ⟨o, hq⟩
    subst hHqEmpty
    exact ⟨0, H1, addrs1, .done hch, hinv1⟩
  | succ b ih =>
    intro cur oc H Hq addrs Q hle hinv
    obtain ⟨H1, Q1, Hq1, addrs1, hch, hlen, hqle, hinv1⟩ := dropInv_children_steps hinv
    cases hQ1 : Q1.reverse with
    | nil =>
      have hqn : Q1 = [] := List.reverse_eq_nil_iff.mp hQ1
      subst hqn
      have hq0 : Q = [] := List.eq_nil_of_length_eq_zero (by simpa using hqle)
      subst hq0
      have hHq0 : Hq = LkHeapMap.empty := funext fun q => by
        cases hq : Hq q with
        | none => rfl
        | some o => nomatch (hinv.2.2.2.1 q).mp ⟨o, hq⟩
      subst hHq0
      have hHqEmpty : Hq1 = LkHeapMap.empty := funext fun q => by
        cases hq : Hq1 q with
        | none => rfl
        | some o => nomatch (hinv1.2.2.2.1 q).mp ⟨o, hq⟩
      subst hHqEmpty
      exact ⟨0, H1, addrs1, .done hch, hinv1⟩
    | cons nxt revRest =>
      have hQ1eq : Q1 = revRest.reverse ++ [nxt] := by
        have := congrArg List.reverse hQ1; simpa using this
      subst hQ1eq
      obtain ⟨hwf1, hnd1, hqnd1, hdomQ1, hdisj1, _, hqL1, hsub01, hRlive1, hacc1⟩ := hinv1
      obtain ⟨onxt, hqnxt⟩ := (hdomQ1 nxt).mpr (List.mem_append_right _ List.mem_cons_self)
      have hqndSplit : revRest.reverse.Nodup ∧ nxt ∉ revRest.reverse := by
        rw [List.nodup_append] at hqnd1
        exact ⟨hqnd1.1, fun hm => hqnd1.2.2 nxt hm nxt List.mem_cons_self rfl⟩
      have hqPopEq : ∀ p, lkQChildCnt Hq1 (revRest.reverse ++ [nxt]) p =
          onxt.pay.children.count p + lkQChildCnt (Hq1.erase nxt) revRest.reverse p := fun p => by
        rw [lkQChildCnt_append]
        have h1 : lkQChildCnt Hq1 revRest.reverse p =
            lkQChildCnt (Hq1.erase nxt) revRest.reverse p :=
          lkQChildCnt_congr revRest.reverse p fun q hq => by
            have hne : q ≠ nxt := fun heq => hqndSplit.2 (heq ▸ hq)
            simp [LkHeapMap.erase, hne]
        rw [h1]; dsimp only [lkQChildCnt]; rw [hqnxt]; dsimp only; omega
      have hinvNext : DropInv H0 R H1 (Hq1.erase nxt) addrs1 revRest.reverse onxt.pay.children := by
        refine ⟨hwf1, hnd1, hqndSplit.1, fun q => ?_, fun p => ?_,
          hqL1 nxt onxt hqnxt, fun q oq hoq => ?_, hsub01, hRlive1, ?_⟩
        · by_cases hqn : q = nxt
          · subst hqn; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
              fun hm => absurd hm hqndSplit.2⟩
          · simp only [LkHeapMap.erase, hqn, ↓reduceIte]
            have h0 := hdomQ1 q
            simp only [List.mem_append, List.mem_singleton, hqn, or_false] at h0; exact h0
        · by_cases hpn : p = nxt
          · subst hpn; exact Or.inr (by simp [LkHeapMap.erase])
          · simp only [LkHeapMap.erase, hpn, ↓reduceIte]; exact hdisj1 p
        · by_cases hqn : q = nxt
          · subst hqn; simp [LkHeapMap.erase] at hoq
          · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hoq; exact hqL1 q oq hoq
        · refine ⟨hacc1.1, hacc1.2.1, fun p o ho => ?_⟩
          rcases hacc1.2.2 p o ho with hsk | ⟨hb, hp, hu⟩
          · exact Or.inl hsk
          · right; simp only [List.count_nil, Nat.add_zero] at hb; rw [hqPopEq p] at hb
            dsimp only at hb ⊢; omega
      have hlenNext : addrs1.length + revRest.reverse.length ≤ b := by
        have hlen1 : (revRest.reverse ++ [nxt]).length = revRest.reverse.length + 1 := by simp
        omega
      obtain ⟨steps, H', addrs', hwlRec, hinvEnd⟩ := ih hlenNext hinvNext
      have hmono : ∀ {s c0 oc0 Ha Qa Hqa m1 m2 Hend}, m1 ≤ m2 →
          LkWorklistDropN LkPersistMap.empty s c0 oc0 Ha Qa Hqa m1 Hend →
          LkWorklistDropN LkPersistMap.empty s c0 oc0 Ha Qa Hqa m2 Hend := by
        intro s c0 oc0 Ha Qa Hqa m1 m2 Hend hm hw
        induction hw with
        | done hc => exact .done hc
        | step hc hl hq _ ihr => exact .step hc (Nat.le_trans hl hm) hq (ihr hm)
      have hlenQ1 : (revRest.reverse ++ [nxt]).length ≤ b + 1 := by omega
      exact ⟨steps + 1, H', addrs', .step hch hlenQ1 hqnxt (hmono (Nat.le_succ b) hwlRec), hinvEnd⟩

/-- **Exact `LkRcAcc` Worklist-Drop Soundness Theorem (0 `sorry`s):**
Dropping any owned last-ref object `o` from `LkRcAcc H addrs (rcAdd1 R o)` terminates in
`LkWorklistDrop`, preserves `LkRcAcc H' addrs' R`, preserves `LkHeapWf`, `LkHeapNoDanglingH`,
`LkHeapMpzWf`, and `LkObjCsSzWf`, and preserves `LkHeapLeOn (HeapReach H (rcSupp R)) H H'`! -/
theorem lkRcAcc_drop_exists {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    {o : BitVec 64} {eo : LkHeapObj}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hacc : LkRcAcc H addrs (rcAdd1 R o)) (ho : H o = some eo)
    (hlast : lkRcIsLastRef eo.hdr.rc = true) :
    ∃ (ms : Nat) (H' : LkHeapMap) (addrs' : List (BitVec 64)),
      LkWorklistDrop LkPersistMap.empty o eo (H.erase o) [] LkHeapMap.empty ms H' ∧
      LkHeapWf H' ∧ LkHeapNoDanglingH H' ∧ LkRcAcc H' addrs' R ∧
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
        o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
        o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) ∧
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' := by
  have hoMem : o ∈ addrs := (hacc.2.1 o).mp ⟨eo, ho⟩
  have hrc1 : eo.hdr.rc.toNat = 1 ∧ lkInDeg H addrs o = 0 ∧ R o = 0 := by
    rcases hacc.2.2 o eo ho with hsk | ⟨hb, hpos, hub⟩
    · rw [hsk] at hlast; exact absurd hlast (by decide)
    · unfold lkRcIsLastRef at hlast; simp only [Bool.or_eq_true, beq_iff_eq] at hlast
      have h1 : eo.hdr.rc = 1#32 := hlast.resolve_right fun hm => by
        rw [hm] at hub; exact absurd hub (by decide)
      rw [h1] at hb; unfold rcAdd1 at hb; rw [ite_eq_left rfl] at hb
      have h1n : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1n] at hb
      exact ⟨by rw [h1]; rfl, by omega, by omega⟩
  have hliveE : ∀ x, x ≠ o → LkLiveObjAtH H x → LkLiveObjAtH (H.erase o) x :=
    fun x hne hx => hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
      Or.inr (Or.inr ⟨ox, by simp [LkHeapMap.erase, hne, hox]⟩)
  have hinv0 : DropInv H R (H.erase o) LkHeapMap.empty (addrs.erase o) [] eo.pay.children := by
    refine ⟨fun p op hp => ?_, fun p op hp ch hch => ?_, List.nodup_nil,
      fun q => ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.empty] at h, fun hm => by cases hm⟩,
      fun _ => Or.inr rfl, fun ch hch => ?_, fun _ _ h => by simp [LkHeapMap.empty] at h,
      fun p op hp => ?_, fun p hp h0p => ?_, ⟨List.Nodup.erase o hacc.1, fun p => ?_,
        fun p op hp => ?_⟩⟩
    · by_cases hpo : p = o
      · subst hpo; simp [LkHeapMap.erase] at hp
      · simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp; exact hwf p op hp
    · by_cases hpo : p = o
      · subst hpo; simp [LkHeapMap.erase] at hp
      · simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp
        have hchNe : ch ≠ o := fun heq => by
          subst heq; have hpos := lkInDeg_pos_of_child ((hacc.2.1 p).mp ⟨op, hp⟩) hp hch; omega
        exact hliveE ch hchNe (hnd p op hp ch hch)
    · have hchNe : ch ≠ o := fun heq => by
        subst heq; have hpos := lkInDeg_pos_of_child hoMem ho hch; omega
      exact hliveE ch hchNe (hnd o eo ho ch hch)
    · by_cases hpo : p = o
      · subst hpo; simp [LkHeapMap.erase] at hp
      · simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp; exact ⟨op, hp, rfl, rfl, rfl, rfl, rfl⟩
    · have hpo : p ≠ o := fun heq => by subst heq; omega
      cases hHp : H p with
      | none => exact False.elim (h0p hHp)
      | some op => exact ⟨op, by simp [LkHeapMap.erase, hpo, hHp]⟩
    · by_cases hpo : p = o
      · subst hpo; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
          fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
      · simp only [LkHeapMap.erase, hpo, ↓reduceIte, List.mem_erase_of_ne hpo]; exact hacc.2.1 p
    · have hpo : p ≠ o := fun heq => by subst heq; simp [LkHeapMap.erase] at hp
      simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp
      have hindEq := lkInDeg_erase_eq ho p hacc.1 hoMem
      rcases hacc.2.2 p op hp with hsk | ⟨hb, hpos, hub⟩
      · exact Or.inl hsk
      · right; unfold rcAdd1 at hb; rw [ite_eq_right hpo, Nat.add_zero] at hb
        dsimp only [lkQChildCnt]; omega
  obtain ⟨steps, H', addrs', hwl, hinvEnd⟩ := dropInv_worklist_loop (addrs.erase o).length
    (by simp) hinv0
  obtain ⟨hwf', hnd', _, _, _, _, _, hsub0, hRlive, hacc'⟩ := hinvEnd
  have haccClean : LkRcAcc H' addrs' R := by
    refine ⟨hacc'.1, hacc'.2.1, fun p op hp => ?_⟩
    simpa [List.count_nil, lkQChildCnt] using hacc'.2.2 p op hp
  have hleReach : LkHeapLeOn (HeapReach H (rcSupp R)) H H' := by
    have hsurv : ∀ p, HeapReach H (rcSupp R) p → ∀ op, H p = some op → ∃ o', H' p = some o' := by
      intro p hreach
      induction hreach with
      | @root q hRp =>
        intro op hop; exact hRlive q hRp (by rw [hop]; exact Option.some_ne_none _)
      | @step u v hprev hedge ih =>
        intro op hop
        rcases hedge with ⟨_, objs, sc, ⟨_, _, ⟨oprev, hoprev, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
          ⟨elems, ⟨_, _, ⟨oprev, arrCap, hoprev, _, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
        · obtain ⟨oprev', hoprev'⟩ := ih oprev hoprev
          obtain ⟨o0, ho0, hpay0, _⟩ := hsub0 u oprev' hoprev'
          rw [hoprev] at ho0; cases ho0
          have hch : v ∈ oprev'.pay.children := by
            rw [hpay0, hpay]; simpa [LkObjPayload.children] using hmem
          rcases hnd' u oprev' hoprev' v hch with h0 | hsc | hlive
          · exact False.elim ((hwf v op hop).1 h0)
          · rw [(hwf v op hop).2] at hsc; exact Bool.noConfusion hsc
          · exact hlive
        · cases hpe
        · obtain ⟨oprev', hoprev'⟩ := ih oprev hoprev
          obtain ⟨o0, ho0, hpay0, _⟩ := hsub0 u oprev' hoprev'
          rw [hoprev] at ho0; cases ho0
          have hch : v ∈ oprev'.pay.children := by
            rw [hpay0, hpay]; simpa [LkObjPayload.children] using hmem
          rcases hnd' u oprev' hoprev' v hch with h0 | hsc | hlive
          · exact False.elim ((hwf v op hop).1 h0)
          · rw [(hwf v op hop).2] at hsc; exact Bool.noConfusion hsc
          · exact hlive
        · cases hpe
    intro p op hpR hop
    obtain ⟨o', ho'⟩ := hsurv p hpR op hop
    obtain ⟨o0, ho0, hpay, htag, hoth, hcs, _⟩ := hsub0 p o' ho'
    rw [hop] at ho0; cases ho0
    exact ⟨o', ho', hpay, htag, hoth, hcs⟩
  exact ⟨(addrs.erase o).length, H', addrs', ⟨steps, hwl⟩, hwf', hnd', haccClean, hsub0, hleReach⟩

/-- Sufficient `del_stack` capacity for any worklist drop in `H` at memory `m`: every live object
either has all scalar/null children (needing `0` stack slots, satisfied at `delCap = 0`), or any
worklist drop on a payload-preserving sub-heap fits within `LkHasDelCap rt ms0 m`! -/
@[expose] def LkDelCapAdequate (rt : BitVec 64) (H : LkHeapMap) (m : Mem 64) : Prop :=
  ∀ o eo, H o = some eo →
    (∀ c ∈ eo.pay.children, c = 0#64 ∨ isTaggedScalar c = true) ∨
    ∀ (H1 H' : LkHeapMap) (ms : Nat),
      (∀ p op, H1 p = some op → ∃ o0, H p = some o0 ∧ op.pay = o0.pay) →
      LkWorklistDrop LkPersistMap.empty o eo (H1.erase o) [] LkHeapMap.empty ms H' →
      ∃ ms0, LkWorklistDrop LkPersistMap.empty o eo (H1.erase o) [] LkHeapMap.empty ms0 H' ∧
        LkHasDelCap rt ms0 m

/-! ## 2. Concrete Heap-Indexed `TcConcreteInvH` & Real Alloc/Inc/Dec/SetErr Transitions -/

/-- Disjoint union of two `AllocMap`s (used to combine `whnf_cache` table buffer with `A`). -/
@[expose] def allocMapUnion (a b : AllocMap) : AllocMap :=
  fun p => match a p with | some c => some c | none => b p

theorem allocMapUnion_empty_left (b : AllocMap) : allocMapUnion AllocMap.empty b = b := rfl

theorem allocMapUnion_insert_right {a b : AllocMap} {p : BitVec 64} {c : Nat} (ha : a p = none) :
    allocMapUnion a (b.insert p c) = (allocMapUnion a b).insert p c := by
  funext q; unfold allocMapUnion
  by_cases hqp : q = p
  · subst hqp; simp [ha, AllocMap.insert]
  · simp [AllocMap.insert, hqp]

theorem allocMapUnion_erase_right {a b : AllocMap} {p : BitVec 64} (ha : a p = none) :
    allocMapUnion a (b.erase p) = (allocMapUnion a b).erase p := by
  funext q; unfold allocMapUnion
  by_cases hqp : q = p
  · subst hqp; simp [ha, AllocMap.erase]
  · simp [AllocMap.erase, hqp]

theorem lkExtFramed_union {a b : AllocMap} {P Q : Mem 64 → Prop}
    (ha : LkExtFramed a P) (hb : LkExtFramed b Q) :
    LkExtFramed (allocMapUnion a b) (P ⋆ Q) := by
  intro q c hqc mPQ hmPQ
  unfold allocMapUnion at hqc
  obtain ⟨mP, mQ, rfl, _, hP, hQ⟩ := sep_iff.mp hmPQ
  rw [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  cases haq : a q with
  | some c1 =>
    rw [haq] at hqc; injection hqc with hc; subst hc
    have h1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mp (ha q c1 haq mP hP)
    cases h2 : mQ[q]? <;> simp [h1]
  | none =>
    rw [haq] at hqc
    have h2 := Std.ExtHashMap.mem_iff_isSome_getElem?.mp (hb q c hqc mQ hQ)
    cases h2v : mQ[q]? with
    | none => rw [h2v] at h2; cases h2
    | some v => simp

/-- Every `.mpz` object in `H` has `limbs.length < lkMaxMpzLimbs` (matching `LkNatMem`). -/
@[expose] def LkHeapMpzBoundWf (H : LkHeapMap) : Prop :=
  ∀ p o mpA mpS mpD limbs lcap, H p = some o → o.pay = .mpz mpA mpS mpD limbs lcap →
    limbs.length < lkMaxMpzLimbs

/-- `lkEnvLiveMem H envP lkenv` strengthened with `HeapReach H (rcSupp R)` on every active
`(ent.name, ent.cinfo)` slot — strictly local to the `lkEnv` spatial footprint! -/
@[expose] def lkEnvLiveMemCov (H : LkHeapMap) (R : BitVec 64 → Nat)
    (envP : BitVec 64) (lkenv : LkEnv) (m : Mem 64) : Prop :=
  envP ≠ 0#64 ∧
  ∃ (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvEntryVal),
    ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
    slots.length = cap.toNat ∧ (cap ≠ 0#64 → entries ≠ 0#64) ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      HeapReach H (rcSupp R) ent.name ∧ HeapReach H (rcSupp R) ent.cinfo ∧
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
    (lkEnvStructMem envP entries cap len tomb qi tl ⋆
     cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
     cell64 (envP + 56#64) upGen ⋆
     (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) m

theorem lkEnvLiveMemCov_to_liveMem {H R envP lkenv m} (h : lkEnvLiveMemCov H R envP lkenv m) :
    lkEnvLiveMem H envP lkenv m := by
  rcases h with ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hsl, hcn, hsnd, hcmp, hmem⟩
  exact ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl, hcn,
    fun ent hm hst => (hsnd ent hm hst).2.2, hcmp, hmem⟩

theorem lkEnvLiveMemCov_mono_on {H H' : LkHeapMap} {R : BitVec 64 → Nat}
    {envP : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (h : lkEnvLiveMemCov H R envP lkenv m) : lkEnvLiveMemCov H' R envP lkenv m := by
  rcases h with ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hsl, hcn, hsnd, hcmp, hmem⟩
  have hcl := heapClosed_reach H (rcSupp R)
  have hfp := liveFootprint_reach hnd hR
  refine ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl, hcn, ?_, ?_, hmem⟩
  · intro ent hm hst
    obtain ⟨hrN, hrC, nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hm hst
    exact ⟨heapReach_of_heapLeOn hfp hle (fun _ hp => TwoZoneReach.root hp) _ hrN,
      heapReach_of_heapLeOn hfp hle (fun _ hp => TwoZoneReach.root hp) _ hrC,
      nm, ci, liveNameIn_mono_on hle hcl hrN hnm, hh, liveCInfoIn_mono_on hle hcl hrC hci, hcnm, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hm, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    obtain ⟨hrN, hrC, _⟩ := hsnd ent hm hst
    exact ⟨ent, hm, hst, liveNameIn_mono_on hle hcl hrN hnm, hh,
      liveCInfoIn_mono_on hle hcl hrC hci⟩

theorem lkEnvLiveMemCov_mono_R {H : LkHeapMap} {R1 R2 : BitVec 64 → Nat}
    {envP : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (hle : ∀ p, R1 p ≤ R2 p) (h : lkEnvLiveMemCov H R1 envP lkenv m) :
    lkEnvLiveMemCov H R2 envP lkenv m := by
  rcases h with ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hsl, hcn, hsnd, hcmp, hmem⟩
  have hsub := heapReach_mono_root (H := H) (R1 := rcSupp R1) (R2 := rcSupp R2)
    fun p hp => Nat.lt_of_lt_of_le hp (hle p)
  exact ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl, hcn,
    fun ent hm hst => let ⟨hrN, hrC, rest⟩ := hsnd ent hm hst
      ⟨hsub _ hrN, hsub _ hrC, rest⟩, hcmp, hmem⟩

/-- Exact concrete heap-indexed TypeChecker invariant backed by `LkTwoZoneExtInv`, `LkRcAcc`,
`lkTypeCheckerMem`, `lkExprMapHdrMem (cfg.st + 88#64)` (`whnf_cache`), and `lkEnvLiveMemCov`:
internal TC/Env root refcounts `R_tc` are explicitly separated from caller refcounts `R` via
`LkRcAcc H addrs (fun p => R_tc p + R p)`, guaranteeing every TC/Env root survives any caller
`lk_dec`! -/
@[expose] def TcConcreteInvH (cfg : WhnfRecCfg) (H : LkHeapMap) (R : BitVec 64 → Nat)
    (A : AllocMap) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  cfg.env.CtxWF lps.length Δ.toVCtx ∧
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  (∀ p, rcSupp R p → LkLiveObjAtH H p) ∧
  LkDelCapAdequate cfg.rt H m ∧
  ∃ (R_tc : BitVec 64 → Nat) (head numIdx : BitVec 64) (defSafety eagerRed : BitVec 32)
    (lparams recDepth maxRecDepth fl : BitVec 64) (err pad : BitVec 32)
    (e1 e2 nm hooks natMax : BitVec 64)
    (cacheEnt cacheCap cacheLen : BitVec 64) (cacheAlloc : AllocMap) (stRest : Mem 64 → Prop),
    LkRcInv H (fun p => R_tc p + R p) ∧
    (∀ p, rcSupp R_tc p → LkLiveObjAtH H p) ∧
    fl.toNat ≤ k ∧
    LiveLpsIn H lparams lps ∧ HeapReach H (rcSupp R_tc) lparams ∧
    LiveVLCtxChainIn cfg.env cfg.lkenv lps H head Δ ∧ HeapReach H (rcSupp R_tc) head ∧
    (∀ p, cacheAlloc p = none ∨ A p = none) ∧ LkExtFramed cacheAlloc stRest ∧
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cacheAlloc A) ⋆
     lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
       recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
     cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
     lkExprMapHdrMem (cfg.st + 88#64) cacheEnt cacheCap cacheLen ⋆
     lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest) m

/-- Convert `LkTwoZoneExtInv` + `LkObjCsSzWf` into `UnivHeapDen.LkLiveHeapInv`. -/
theorem lkTwoZoneExtInv_to_liveHeapInv {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    LkLiveHeapInv rt H m := by
  obtain ⟨m1, m2, hu, hd, ⟨_, hzp⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨mz, mp, huz, hdz, hzone, _⟩ := sep_iff.mp hzp
  rcases hzone with ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
    hnd, _, _, hdomH, _, _, _, _, _, _, _, _, hobjWf, _, hmZone⟩
  have hmAll : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        Eq mp ⋆ Eq m2)) m := by
    have h1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mp) m1 :=
      sep_iff.mpr ⟨mz, mp, huz, hdz, hmZone, rfl⟩
    have h2 : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mp) ⋆ Eq m2) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, h1, rfl⟩
    fperm h2
  obtain ⟨mc, mr, huc, hdc, hmc, hmr⟩ := sep_iff.mp hmAll
  refine ⟨_, sep_iff.mpr ⟨mc, mr, huc, hdc, ?_, hmr⟩⟩
  refine ⟨regs, live, rm, addrs, hnd, hdomH, fun p o ho => ?_, hmc⟩
  have w := hobjWf p o (Or.inl ho)
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, hcs p o ho, w.2.2.2.2.2.2⟩

theorem tcConcreteInvH_to_liveHeapInv {cfg H R A Δ lps k F m}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) : LkLiveHeapInv cfg.rt H m := by
  obtain ⟨m1, m2, hu, hd, hcore, hF⟩ := sep_iff.mp hm
  rcases hcore with ⟨_, _, _, _, _, hcs, _, _,
    R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
    _, _, _, _, _, _, _, _, _, hmem⟩
  have hsep := sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
  have h1 : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
      (lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
         recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
       lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest ⋆ F)) m := by fperm hsep
  exact lkTwoZoneExtInv_to_liveHeapInv hcs h1

private theorem lkDelCapAdequate_mono {rt : BitVec 64} {H H' : LkHeapMap} {m m' : Mem 64}
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay)
    (hdel : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m')
    (h : LkDelCapAdequate rt H m) : LkDelCapAdequate rt H' m' := by
  intro o eo ho'
  obtain ⟨o0, ho0, hpay⟩ := hsub o eo ho'
  rcases h o o0 ho0 with hsc | hdrop
  · exact Or.inl fun c hc => hsc c (hpay ▸ hc)
  · right
    intro H1 H2 ms h1sub ⟨steps, hwl⟩
    have hwl0 :
        LkWorklistDropN LkPersistMap.empty steps o o0 (H1.erase o) [] LkHeapMap.empty ms H2 := by
      cases hwl with
      | done hch => rw [hpay] at hch; exact .done hch
      | step hch hl hq hr => rw [hpay] at hch; exact .step hch hl hq hr
    have h1sub0 : ∀ p op, H1 p = some op → ∃ o00, H p = some o00 ∧ op.pay = o00.pay :=
      fun p op hp => let ⟨o1, h1, hp1⟩ := h1sub p op hp
        let ⟨o00, h00, hp00⟩ := hsub p o1 h1; ⟨o00, h00, hp1.trans hp00⟩
    obtain ⟨ms0, ⟨s0, hwl0'⟩, hdc⟩ := hdrop H1 H2 ms h1sub0 ⟨steps, hwl0⟩
    have hwl' :
        LkWorklistDropN LkPersistMap.empty s0 o eo (H1.erase o) [] LkHeapMap.empty ms0 H2 := by
      cases hwl0' with
      | done hch => rw [← hpay] at hch; exact .done hch
      | step hch hl hq hr => rw [← hpay] at hch; exact .step hch hl hq hr
    exact ⟨ms0, ⟨s0, hwl'⟩, hdel ms0 hdc⟩

private theorem lkHasDelCap_of_tz {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) : LkHasDelCap rt 0 m := by
  obtain ⟨m1, m2, hu, hd, ⟨_, hzp⟩, _⟩ := sep_iff.mp hm
  obtain ⟨mz, mp, huz, hdz, hzone, _⟩ := sep_iff.mp hzp
  rcases hzone with ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmZone⟩
  have h1 : (cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
      (MultiHeapInv rt regs live ⋆ cell64 (rt + 1552#64) rm.delStack ⋆
       cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
       cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
       cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
       cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆
       lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mp ⋆ Eq m2)) m := by
    have ha : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
        lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mp) m1 := sep_iff.mpr ⟨mz, mp, huz, hdz, hmZone, rfl⟩
    have hb := sep_iff.mpr ⟨m1, m2, hu, hd, ha, rfl⟩
    unfold lkRtMetaMem at hb; fperm hb
  exact ⟨BitVec.ofNat 64 rm.delCap, loadVal_cell64 h1, Nat.zero_le _⟩

private theorem lkDelCap_eq_same_meta {rt : BitVec 64} {rm : LkRtMeta} {F1 F2 : Mem 64 → Prop}
    {m1 m2 : Mem 64} (h1 : (lkRtMetaMem rt rm ⋆ F1) m1) (h2 : (lkRtMetaMem rt rm ⋆ F2) m2) :
    ∀ k, LkHasDelCap rt k m1 → LkHasDelCap rt k m2 := by
  intro k ⟨cap, hld1, hle⟩
  unfold lkRtMetaMem at h1 h2
  have hc1 : loadVal m1 i64 (rt + 1568#64) = some (BitVec.ofNat 64 rm.delCap) :=
    loadVal_cell64 (R := cell64 (rt + 1552#64) rm.delStack ⋆
      cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
      cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
      cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
      cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ F1) (by fperm h1)
  have hc2 : loadVal m2 i64 (rt + 1568#64) = some (BitVec.ofNat 64 rm.delCap) :=
    loadVal_cell64 (R := cell64 (rt + 1552#64) rm.delStack ⋆
      cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
      cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
      cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
      cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ F2) (by fperm h2)
  rw [hc1] at hld1; injection hld1 with heq; subst heq
  exact ⟨BitVec.ofNat 64 rm.delCap, hc2, hle⟩

private theorem lkDelCap_core_of_full {rt : BitVec 64} {H2 : LkHeapMap} {ext2 : AllocMap}
    {R2 F1 F2 : Mem 64 → Prop} {m1 m1' m m' : Mem 64}
    (hfr : (Eq m1 ⋆ F1) m) (hfr' : (Eq m1' ⋆ F2) m')
    (htz' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ R2) m1')
    (hdel : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') :
    ∀ k, LkHasDelCap rt k m1 → LkHasDelCap rt k m1' := by
  intro kk ⟨cap, hld, hkle⟩
  have hldM : LkHasDelCap rt kk m := ⟨cap, loadVal_frame hfr hld, hkle⟩
  obtain ⟨cap', hldM', hkle'⟩ := hdel kk hldM
  obtain ⟨mTZ', mR', hu1', hd1', ⟨_, hzp'⟩, _⟩ := sep_iff.mp htz'
  obtain ⟨mz', mp', huz', hdz', hzone', _⟩ := sep_iff.mp hzp'
  rcases hzone' with ⟨regs', live', rm', addrs', dsR', dsC',
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmZ'⟩
  have hcap1' : loadVal m1' i64 (rt + 1568#64) = some (BitVec.ofNat 64 rm'.delCap) := by
    have h0 := sep_iff.mpr ⟨mTZ', mR', hu1', hd1',
      sep_iff.mpr ⟨mz', mp', huz', hdz', hmZ', rfl⟩, rfl⟩
    unfold lkRtMetaMem at h0
    exact loadVal_cell64 (R := MultiHeapInv rt regs' live' ⋆
      cell64 (rt + 1552#64) rm'.delStack ⋆ cell64 (rt + 1560#64) (BitVec.ofNat 64 rm'.delLen) ⋆
      cell64 (rt + 1576#64) (BitVec.ofNat 64 rm'.liveObjs) ⋆
      cell64 (rt + 1584#64) (BitVec.ofNat 64 rm'.liveMpzLimbs) ⋆
      cell64 (rt + 1592#64) (BitVec.ofNat 64 rm'.oomDrops) ⋆
      lkDelStackMem rm' [] dsR' dsC' ⋆ lkHeapObjsMem H2 addrs' ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mp' ⋆ Eq mR') (by fperm h0)
  have hcapM' : loadVal m' i64 (rt + 1568#64) = some (BitVec.ofNat 64 rm'.delCap) :=
    loadVal_frame hfr' hcap1'
  rw [hcapM'] at hldM'; injection hldM' with heq; subst heq
  exact ⟨BitVec.ofNat 64 rm'.delCap, hcap1', hkle'⟩

/-! ### Structural `inv_*` Discharge on `TcConcreteInvH` -/

theorem tcConcreteInvH_wf {cfg H R A Δ lps k F m}
    (h : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    cfg.env.CtxWF lps.length Δ.toVCtx ∧ LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapMpzWf H ∧
    LkRcInv H R ∧ (∀ p, rcSupp R p → LkLiveObjAtH H p) := by
  obtain ⟨_, _, _, _, hc, _⟩ := sep_iff.mp h
  rcases hc with ⟨hwfC, hwfH, hndH, hmpz, _, _, hRlive, _, R_tc, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hrc, _⟩
  exact ⟨hwfC, hwfH, hndH, hmpz, lkRcInv_weaken_R (fun p => Nat.le_add_left (R p) (R_tc p)) hrc,
    hRlive⟩

theorem tcConcreteInvH_ptrs {cfg H R A Δ lps k F m}
    (h : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    ∃ R1 R2 R3 R4,
      (cell64 cfg.tc cfg.st ⋆ R1) m ∧ (cell64 cfg.st cfg.rt ⋆ R2) m ∧
      (cell64 (cfg.st + 8#64) cfg.pool ⋆ R3) m ∧ (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp h
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1⟩
  have hmAll := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkTypeCheckerMem at hmAll
  exact ⟨_, _, _, _, by framecalc using hmAll, by framecalc using hmAll,
    by framecalc using hmAll, by framecalc using hmAll⟩

theorem tcConcreteInvH_err {cfg H R A Δ lps k F m}
    (h : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    ∃ err Re, (cell (t := i32) (cfg.tc + 72#64) err ⋆ Re) m := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp h
  rcases hc with ⟨_, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, err, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hm1⟩
  have hmAll := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkTypeCheckerMem lkKernelDiagMem at hmAll
  exact ⟨err, _, by framecalc using hmAll⟩

theorem tcConcreteInvH_nat_max {cfg H R A Δ lps k F m}
    (h : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    ∃ maxSz Re, (cell64 (cfg.tc + 112#64) maxSz ⋆ Re) m := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp h
  rcases hc with ⟨_, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, natMax, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hm1⟩
  have hmAll := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkTypeCheckerMem at hmAll
  exact ⟨natMax, _, by framecalc using hmAll⟩

theorem tcConcreteInvH_rec_exit {cfg H R A Δ lps k F m}
    (h : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    ∃ rd Re, (cell64 (cfg.tc + 48#64) rd ⋆ Re) m ∧
      ∀ m', (cell64 (cfg.tc + 48#64) (rd - 1#64) ⋆ Re) m' →
        (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp h
  rcases hc with ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdelAd,
    R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
    hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, hm1⟩
  have hm1S : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
      (lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
         recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
       lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest)) m1 := by fperm hm1
  have hm1S : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
      (lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
         recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
       lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest)) m1 := by fperm hm1
  obtain ⟨mTZ, mOth, hu1, hd1, hTZ, hOth⟩ := sep_iff.mp hm1S
  let RestOth : Mem 64 → Prop :=
    (cell64 cfg.tc cfg.st ⋆
     TypeChecker.LocalCtxProofs.lkLocalCtxMem (cfg.tc + 8#64) head numIdx cfg.pool ⋆
     cell (t := i32) (cfg.tc + 32#64) defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) eagerRed ⋆
     cell64 (cfg.tc + 40#64) lparams ⋆ cell64 (cfg.tc + 56#64) maxRecDepth ⋆
     cell64 (cfg.tc + 64#64) fl ⋆ lkKernelDiagMem (cfg.tc + 72#64) err pad e1 e2 nm ⋆
     cell64 (cfg.tc + 104#64) hooks ⋆ cell64 (cfg.tc + 112#64) natMax) ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
    lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest
  have hOthSplit : (cell64 (cfg.tc + 48#64) recDepth ⋆ RestOth) mOth := by
    unfold lkTypeCheckerMem at hOth; dsimp only [RestOth]; fperm hOth
  have hsplit : (cell64 (cfg.tc + 48#64) recDepth ⋆ (Eq mTZ ⋆ RestOth ⋆ Eq m2)) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mTZ, mOth, hu1, hd1, rfl, hOthSplit⟩, rfl⟩
    fperm h0
  refine ⟨recDepth, Eq mTZ ⋆ RestOth ⋆ Eq m2, hsplit, fun m' hm' => ?_⟩
  have hre : ((Eq mTZ ⋆ (cell64 (cfg.tc + 48#64) (recDepth - 1#64) ⋆ RestOth)) ⋆ Eq m2) m' := by
    fperm hm'
  obtain ⟨m1', m2', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
  have hdel1' : LkDelCapAdequate cfg.rt H m1' := by
    have htz1 : (Eq mTZ ⋆ Eq mOth) m1 := sep_iff.mpr ⟨mTZ, mOth, hu1, hd1, rfl, rfl⟩
    exact lkDelCapAdequate_mono (fun _ o h => ⟨o, h, rfl⟩)
      (lkTwoZoneExt_hasDelCap_of_eq_subheap hTZ htz1 hm1') hdelAd
  refine sep_iff.mpr ⟨m1', m2, hu', hd',
    ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdel1',
      R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth - 1#64, maxRecDepth, fl, err, pad,
      e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
      hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, ?_⟩, hF⟩
  have h1' := sep_mono (fun _ h => h ▸ hTZ) hm1'
  unfold lkTypeCheckerMem; dsimp only [RestOth] at h1'; fperm h1'

theorem tcConcreteInvH_nat_depth {cfg H R A Δ lps k F m}
    (h : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    ∃ (nd : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (cfg.tc + 76#64) nd ⋆ Re) m ∧
      ∀ v m', (cell (t := i32) (cfg.tc + 76#64) v ⋆ Re) m' →
        (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp h
  rcases hc with ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdelAd,
    R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
    hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, hm1⟩
  have hm1S : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
      (lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
         recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
       lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest)) m1 := by fperm hm1
  have hm1S : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
      (lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
         recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
       lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest)) m1 := by fperm hm1
  obtain ⟨mTZ, mOth, hu1, hd1, hTZ, hOth⟩ := sep_iff.mp hm1S
  have ha76 : cfg.tc + 72#64 + 4#64 = cfg.tc + 76#64 := by rw [BitVec.add_assoc]; rfl
  let RestOth : Mem 64 → Prop :=
    (cell64 cfg.tc cfg.st ⋆
     TypeChecker.LocalCtxProofs.lkLocalCtxMem (cfg.tc + 8#64) head numIdx cfg.pool ⋆
     cell (t := i32) (cfg.tc + 32#64) defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) eagerRed ⋆
     cell64 (cfg.tc + 40#64) lparams ⋆ cell64 (cfg.tc + 48#64) recDepth ⋆
     cell64 (cfg.tc + 56#64) maxRecDepth ⋆ cell64 (cfg.tc + 64#64) fl ⋆
     (cell (t := i32) (cfg.tc + 72#64) err ⋆ cell64 (cfg.tc + 72#64 + 8#64) e1 ⋆
      cell64 (cfg.tc + 72#64 + 16#64) e2 ⋆ cell64 (cfg.tc + 72#64 + 24#64) nm) ⋆
     cell64 (cfg.tc + 104#64) hooks ⋆ cell64 (cfg.tc + 112#64) natMax) ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
    lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest
  have hOthSplit : (cell (t := i32) (cfg.tc + 76#64) pad ⋆ RestOth) mOth := by
    unfold lkTypeCheckerMem lkKernelDiagMem at hOth; rw [ha76] at hOth
    dsimp only [RestOth]; fperm hOth
  have hsplit : (cell (t := i32) (cfg.tc + 76#64) pad ⋆ (Eq mTZ ⋆ RestOth ⋆ Eq m2)) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mTZ, mOth, hu1, hd1, rfl, hOthSplit⟩, rfl⟩
    fperm h0
  refine ⟨pad, Eq mTZ ⋆ RestOth ⋆ Eq m2, hsplit, fun v m' hm' => ?_⟩
  have hre : ((Eq mTZ ⋆ (cell (t := i32) (cfg.tc + 76#64) v ⋆ RestOth)) ⋆ Eq m2) m' := by fperm hm'
  obtain ⟨m1', m2', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
  have hdel1' : LkDelCapAdequate cfg.rt H m1' := by
    have htz1 : (Eq mTZ ⋆ Eq mOth) m1 := sep_iff.mpr ⟨mTZ, mOth, hu1, hd1, rfl, rfl⟩
    exact lkDelCapAdequate_mono (fun _ o h => ⟨o, h, rfl⟩)
      (lkTwoZoneExt_hasDelCap_of_eq_subheap hTZ htz1 hm1') hdelAd
  refine sep_iff.mpr ⟨m1', m2, hu', hd',
    ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdel1',
      R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, v,
      e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
      hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, ?_⟩, hF⟩
  have h1' := sep_mono (fun _ h => h ▸ hTZ) hm1'
  unfold lkTypeCheckerMem lkKernelDiagMem; rw [ha76]; dsimp only [RestOth] at h1'; fperm h1'

/-! ### Operational C0 Transitions on `TcConcreteInvH` (`inc`, `dec`, `setErr`, `u64Vec`) -/

private theorem lkTwoZoneExt_inc_uncond {rt o : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hwfH : LkHeapWf H) (hlo : LkLiveObjAtH H o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneExtInv rt (H.incAtN o 1) LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  dsimp only [lkIncSpec]
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    have hEq : H.incAtN o 1 = H := by
      unfold LkHeapMap.incAtN
      cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hwfH 0#64 eo ho).1 rfl)
        · rw [(hwfH o eo ho).2] at hsc; exact Bool.noConfusion hsc
    exact hQ m (fun _ h => h) (hEq.symm ▸ hm)
  · rw [ite_eq_right hskip]
    obtain ⟨eo, hHo⟩ : ∃ eo, H o = some eo := by
      rcases hlo with h0 | hsc | h
      · exact False.elim (hskip (Or.inl h0))
      · exact False.elim (hskip (Or.inr hsc))
      · exact h
    rcases sep_pure_l.mp hm with ⟨_, hm1⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack
      (show (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ F)) m by fperm hm1)
    have hrc0 : eo.hdr.rc ≠ 0#32 := (w.objWf o eo (Or.inl hHo)).2.2.2.1
    have hfl : (lkIncRcN eo.hdr 1).tag = eo.hdr.tag ∧ (lkIncRcN eo.hdr 1).other = eo.hdr.other := by
      unfold lkIncRcN; split; exact ⟨rfl, rfl⟩
      · split; · split <;> exact ⟨rfl, rfl⟩
        · split; exact ⟨rfl, rfl⟩; · split <;> exact ⟨rfl, rfl⟩
    have hld1 : loadVal m i64 (rt + 1568#64) = some (BitVec.ofNat 64 w.rm.delCap) := by
      have h0 : (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m := by
        dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW
      unfold lkRtMetaMem at h0
      exact loadVal_cell64 (R := cell64 (rt + 1552#64) w.rm.delStack ⋆
        cell64 (rt + 1560#64) (BitVec.ofNat 64 w.rm.delLen) ⋆
        cell64 (rt + 1576#64) (BitVec.ofNat 64 w.rm.liveObjs) ⋆
        cell64 (rt + 1584#64) (BitVec.ofNat 64 w.rm.liveMpzLimbs) ⋆
        cell64 (rt + 1592#64) (BitVec.ofNat 64 w.rm.oomDrops) ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         LkPersistMem LkPersistMap.empty ⋆ F)) (by fperm h0)
    have hcore0 : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext w.rm.delCap ⋆
        (LkPersistMem LkPersistMap.empty ⋆ F)) m :=
      lkZoneCore_pack { w with hMinCap := Nat.le_refl _ } hmW
    obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHo (lkIncRcN_never_zero eo.hdr 1 hrc0)
      hfl.1 hfl.2 hcore0
    refine ⟨eo.hdr, G, hmG, fun m' hm' => ?_⟩
    have hcore1 := hRe m' hm'
    obtain ⟨w', hmW'⟩ := lkZoneCore_unpack hcore1
    have hdel : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m' := by
      intro k ⟨cap, hld, hkle⟩; rw [hld1] at hld; cases hld
      have hld2 : loadVal m' i64 (rt + 1568#64) = some (BitVec.ofNat 64 w'.rm.delCap) := by
        have h0 : (lkRtMetaMem rt w'.rm ⋆ (MultiHeapInv rt w'.regs w'.live ⋆
            lkDelStackMem w'.rm [] w'.dsRest w'.dsCapBytes ⋆
            lkHeapObjsMem (H.insert o { eo with hdr := lkIncRcN eo.hdr 1 }) w'.addrs ⋆
            lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
          dsimp only [LkZoneCoreData.mem] at hmW'; fperm hmW'
        unfold lkRtMetaMem at h0
        exact loadVal_cell64 (R := cell64 (rt + 1552#64) w'.rm.delStack ⋆
          cell64 (rt + 1560#64) (BitVec.ofNat 64 w'.rm.delLen) ⋆
          cell64 (rt + 1576#64) (BitVec.ofNat 64 w'.rm.liveObjs) ⋆
          cell64 (rt + 1584#64) (BitVec.ofNat 64 w'.rm.liveMpzLimbs) ⋆
          cell64 (rt + 1592#64) (BitVec.ofNat 64 w'.rm.oomDrops) ⋆
          (MultiHeapInv rt w'.regs w'.live ⋆ lkDelStackMem w'.rm [] w'.dsRest w'.dsCapBytes ⋆
           lkHeapObjsMem (H.insert o { eo with hdr := lkIncRcN eo.hdr 1 }) w'.addrs ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) (by fperm h0)
      have hlt1 : w.rm.delCap < 2 ^ 64 := by
        by_cases h0 : w.rm.delCap = 0; · omega
        · have ⟨_, _, hle8, hfit, _⟩ := w.capPos (by omega); omega
      have hlt2 : w'.rm.delCap < 2 ^ 64 := by
        by_cases h0 : w'.rm.delCap = 0; · omega
        · have ⟨_, _, hle8, hfit, _⟩ := w'.capPos (by omega); omega
      refine ⟨BitVec.ofNat 64 w'.rm.delCap, hld2, ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at hkle
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
      exact Nat.le_trans hkle w'.hMinCap
    have hcore2 : (LkZoneCoreInv rt (H.incAtN o 1) [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
      have hEq : H.incAtN o 1 = H.insert o { eo with hdr := lkIncRcN eo.hdr 1 } := by
        unfold LkHeapMap.incAtN; rw [hHo]
      rw [hEq]; exact lkZoneCore_pack { w' with hMinCap := Nat.zero_le _ } hmW'
    exact hQ m' hdel (sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore2⟩)

theorem tcConcreteInvH_inc {cfg H R A Δ lps k o F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hlo : LkLiveObjAtH H o)
    (hQ : ∀ m', (TcConcreteInvH cfg (H.incAtN o 1) (rcAdd1 R o) A Δ lps k ⋆ F) m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp hm
  rcases hc with ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdelAd,
    R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
    hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, hm1⟩
  let Rest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
      recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
    lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest
  have h1 : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
      (Rest ⋆ Eq m2)) m := by
    have ha := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩; dsimp only [Rest]; fperm ha
  refine lkTwoZoneExt_inc_uncond hwfH hlo h1 fun m' hdel hm' => ?_
  have hre : ((LkTwoZoneExtInv cfg.rt (H.incAtN o 1) LkPersistMap.empty (allocMapUnion cA A) ⋆
      Rest) ⋆ Eq m2) m' := by fperm hm'
  obtain ⟨m1', m2', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
  have hle : H ⊆_heap H.incAtN o 1 := lkHeapLe_of_incAtN H o 1
  have hsub : ∀ p o', (H.incAtN o 1) p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := by
    intro p o' ho'; unfold LkHeapMap.incAtN at ho'
    cases hHo : H o with
    | none => rw [hHo] at ho'; exact ⟨o', ho', rfl, rfl, rfl⟩
    | some eo =>
      rw [hHo] at ho'
      by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
        have hcsEq : (lkIncRcN eo.hdr 1).csSz = eo.hdr.csSz := by
          unfold lkIncRcN; split; rfl
          · split; · split <;> rfl
            · split; rfl; · split <;> rfl
        exact ⟨eo, hHo, rfl, hcsEq, rfl⟩
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at ho'; exact ⟨o', ho', rfl, rfl, rfl⟩
  have hdelCore := lkDelCap_core_of_full (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩)
    (sep_iff.mpr ⟨m1', m2, hu', hd', rfl, rfl⟩) hm1' hdel
  have hliveUp : ∀ p, LkLiveObjAtH H p → LkLiveObjAtH (H.incAtN o 1) p := fun p hp =>
    hp.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨eo, hHo⟩ =>
      let ⟨eo', heo', _⟩ := hle p eo trivial hHo; Or.inr (Or.inr ⟨eo', heo'⟩)
  have hRlive' : ∀ p, rcSupp (rcAdd1 R o) p → LkLiveObjAtH (H.incAtN o 1) p := by
    intro p hp; unfold rcSupp rcAdd1 at hp
    by_cases hpo : p = o
    · subst hpo; exact hliveUp p hlo
    · rw [ite_eq_right hpo, Nat.add_zero] at hp; exact hliveUp p (hRlive p hp)
  have hrcEq : (fun p => R_tc p + rcAdd1 R o p) = rcAdd1 (fun p => R_tc p + R p) o := by
    funext p; unfold rcAdd1; dsimp only; split <;> omega
  have hfpTc := liveFootprint_reach hndH hRtcLive
  refine hQ m' (sep_iff.mpr ⟨m1', m2, hu', hd', ?_, hF⟩)
  refine ⟨hwfC, fun p ox hox => let ⟨o0, ho0, _⟩ := hsub p ox hox; hwfH p o0 ho0,
    fun p ox hox c hc => let ⟨o0, ho0, hp0, _⟩ := hsub p ox hox
      hliveUp c (hndH p o0 ho0 c (hp0 ▸ hc)),
    fun p ox ma ms md ls lc hox hpy => let ⟨o0, ho0, hp0, _⟩ := hsub p ox hox
      hmpz p o0 ma ms md ls lc ho0 (hp0.symm.trans hpy),
    fun p ox ma ms md ls lc hox hpy => let ⟨o0, ho0, hp0, _⟩ := hsub p ox hox
      hmpzB p o0 ma ms md ls lc ho0 (hp0.symm.trans hpy),
    fun p ox hox objs sc hpy => let ⟨o0, ho0, hp0, hcs0, hcap0⟩ := hsub p ox hox
      by rw [hcs0, hcap0]; exact hcs p o0 ho0 objs sc (hp0.symm.trans hpy),
    hRlive',
    lkDelCapAdequate_mono (fun p ox hox => let ⟨o0, ho0, hp0, _⟩ := hsub p ox hox; ⟨o0, ho0, hp0⟩)
      hdelCore hdelAd,
    R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
    hrcEq ▸ lkRcInv_inc hrc o, fun p hp => hliveUp p (hRtcLive p hp), hfl,
    liveLpsIn_mono hle hlp,
    heapReach_of_heapLeOn hfpTc hle.to_on (fun _ h => TwoZoneReach.root h) _ hrlp,
    liveVLCtxChainIn_mono hle hlc,
    heapReach_of_heapLeOn hfpTc hle.to_on (fun _ h => TwoZoneReach.root h) _ hrlc,
    hdisjA, hfrC, ?_⟩
  dsimp only [Rest] at hm1'
  have ha := sep_mono (P' := lkEnvLiveMemCov (H.incAtN o 1) R_tc cfg.envP cfg.lkenv)
    (fun _ hE => lkEnvLiveMemCov_mono_on hndH hRtcLive hle.to_on hE)
    (show (lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ _) m1' by fperm hm1')
  fperm ha

private theorem tcConcreteInvH_weaken_R {cfg H R1 R2 A Δ lps k F m}
    (hle : ∀ p, R2 p ≤ R1 p) (hm : (TcConcreteInvH cfg H R1 A Δ lps k ⋆ F) m) :
    (TcConcreteInvH cfg H R2 A Δ lps k ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp hm
  rcases hc with ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdelAd,
    R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
    hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, hm1⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd,
    ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, fun p hp => hRlive p (Nat.lt_of_lt_of_le hp (hle p)),
      hdelAd, R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err,
      pad, e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
      lkRcInv_weaken_R (fun p => Nat.add_le_add_left (hle p) (R_tc p)) hrc,
      hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, hm1⟩, hF⟩

theorem tcConcreteInvH_dec_one {cfg H R A Δ lps k F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m)
    (hQ : ∀ r m', (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' → Q r m') :
    lkDecCoreSpec (cfg.rt, 1#64, ()) m Q X ∨ lkDecExtSpec (cfg.rt, 1#64, ()) m Q X := by
  left; right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left (Or.inr (by decide))]; exact hQ (0#32, ()) m hm

theorem tcConcreteInvH_dec {cfg H R A Δ lps k o F m Q X}
    (hFr : LkExtFramed A F) (hm : (TcConcreteInvH cfg H (rcAdd1 R o) A Δ lps k ⋆ F) m)
    (hlo : LkLiveObjAtH H o)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m' → Q r m') :
    lkDecCoreSpec (cfg.rt, o, ()) m Q X ∨ lkDecExtSpec (cfg.rt, o, ()) m Q X := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp hm
  rcases hc with ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdelAd,
    R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
    ⟨addrs, hacc⟩, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, hm1⟩
  let RestNoSt : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
      recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
    lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv
  have hExtFr : LkExtFramed (allocMapUnion cA A) (RestNoSt ⋆ (stRest ⋆ Eq m2)) :=
    lkExtFramed_sep_right (lkExtFramed_union (P := stRest) (Q := Eq m2) hfrC
      fun q c hqc m2' hm2' => by cases hm2'; exact hFr q c hqc m2 hF)
  have htzFull : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
      (RestNoSt ⋆ (stRest ⋆ Eq m2))) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩; dsimp only [RestNoSt]; fperm h0
  have hRliveBase : ∀ p, rcSupp R p → LkLiveObjAtH H p :=
    fun p hp => hRlive p (rcSupp_sub_add1 R o p hp)
  have haccSplit : LkRcAcc H addrs (rcAdd1 (fun p => R_tc p + R p) o) := by
    have hEq : (fun p => R_tc p + rcAdd1 R o p) = rcAdd1 (fun p => R_tc p + R p) o := by
      funext p; unfold rcAdd1; dsimp only; split <;> omega
    rwa [← hEq]
  right; refine ⟨H, LkPersistMap.empty, allocMapUnion cA A, RestNoSt ⋆ (stRest ⋆ Eq m2),
    hExtFr, htzFull, ?_⟩
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · right; left; refine ⟨hskip.elim Or.inl (fun h => Or.inr (Or.inl h)), fun m' hdel hm' => ?_⟩
    have hEqH : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt
      cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hwfH 0#64 eo ho).1 rfl)
        · rw [(hwfH o eo ho).2] at hsc; exact Bool.noConfusion hsc
    rw [hEqH] at hm'
    have hre : ((LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
        (RestNoSt ⋆ stRest)) ⋆ Eq m2) m' := by fperm hm'
    obtain ⟨m1', m2', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
    have hdelCore := lkDelCap_core_of_full (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩)
      (sep_iff.mpr ⟨m1', m2, hu', hd', rfl, rfl⟩) hm1' hdel
    refine hQ (0#32, ()) H m' (LkHeapLeOn.refl _ H) (sep_iff.mpr ⟨m1', m2, hu', hd', ?_, hF⟩)
    exact ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRliveBase,
      lkDelCapAdequate_mono (fun _ eo h => ⟨eo, h, rfl⟩) hdelCore hdelAd,
      R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
      e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
      ⟨addrs, lkRcAcc_weaken_R (rc_le_add1 (fun p => R_tc p + R p) o) haccSplit⟩,
      hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC,
      by dsimp only [RestNoSt] at hm1'; fperm hm1'⟩
  · obtain ⟨eo, hHo⟩ : ∃ eo, H o = some eo := by
      rcases hlo with h0 | hsc | h
      · exact False.elim (hskip (Or.inl h0))
      · exact False.elim (hskip (Or.inr hsc))
      · exact h
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · obtain ⟨ms, H', addrs', hwl, hwf', hnd', hacc', hsub0, hleReach⟩ :=
        lkRcAcc_drop_exists hwfH hndH haccSplit hHo hlast
      have ⟨ms0, hwl0, hdc0⟩ : ∃ ms0,
          LkWorklistDrop LkPersistMap.empty o eo (H.erase o) [] LkHeapMap.empty ms0 H' ∧
          LkHasDelCap cfg.rt ms0 m := by
        rcases hdelAd o eo hHo with hsc | hdrop
        · have hchId : lkDecChildrenSteps LkPersistMap.empty (H.erase o) [] LkHeapMap.empty
              eo.pay.children = some (H.erase o, [], LkHeapMap.empty) := by
            have haux : ∀ cs, (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true) →
                lkDecChildrenSteps LkPersistMap.empty (H.erase o) [] LkHeapMap.empty cs =
                  some (H.erase o, [], LkHeapMap.empty) := by
              intro cs; induction cs with
              | nil => intro _; rfl
              | cons c cs ih =>
                intro h; dsimp only [lkDecChildrenSteps, lkDecChildStep]
                rw [ite_eq_left (h c List.mem_cons_self)]
                exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
            exact haux eo.pay.children hsc
          have hH'eq : H' = H.erase o := by
            rcases hwl with ⟨steps, hwlN⟩
            cases hwlN with
            | done hch =>
              rw [hchId] at hch; injection hch with h1; injection h1 with hH; exact hH.symm
            | step hch _ _ _ =>
              rw [hchId] at hch; injection hch with h1; injection h1 with _ hQ
              injection hQ with hQl
              exact False.elim
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hQl.symm)
          subst hH'eq
          exact ⟨0, ⟨0, .done hchId⟩, lkHasDelCap_of_tz htzFull⟩
        · obtain ⟨ms0, hwl0, hdc1⟩ := hdrop H H' ms (fun _ ox h => ⟨ox, h, rfl⟩) hwl
          obtain ⟨cap, hld, hkle⟩ := hdc1
          exact ⟨ms0, hwl0, ⟨cap, loadVal_frame (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩) hld, hkle⟩⟩
      right; right; refine ⟨eo, H', ms0, hHo, hlast, hwl0, hdc0, fun m' hdel hm' => ?_⟩
      have hre : ((LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (allocMapUnion cA A) ⋆
          (RestNoSt ⋆ stRest)) ⋆ Eq m2) m' := by fperm hm'
      obtain ⟨m1', m2', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
      have hdelCore := lkDelCap_core_of_full
          (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩)
          (sep_iff.mpr ⟨m1', m2, hu', hd', rfl, rfl⟩) hm1' hdel
      have hleTc : LkHeapLeOn (HeapReach H (rcSupp R_tc)) H H' :=
        LkHeapLeOn.anti (heapReach_mono_root fun p hp => by unfold rcSupp at *; dsimp only; omega)
          hleReach
      have hleR : LkHeapLeOn (HeapReach H (rcSupp R)) H H' :=
        LkHeapLeOn.anti (heapReach_mono_root fun p hp => by unfold rcSupp at *; dsimp only; omega)
          hleReach
      have hfpTc := liveFootprint_reach hndH hRtcLive
      have hfpR := liveFootprint_reach hndH hRliveBase
      refine hQ (1#32, ()) H' m' hleR (sep_iff.mpr ⟨m1', m2, hu', hd', ?_, hF⟩)
      refine ⟨hwfC, hwf', hnd',
        fun p ox ma ms md ls lc hox hpy => let ⟨o0, ho0, hp0, _⟩ := hsub0 p ox hox
          hmpz p o0 ma ms md ls lc ho0 (hp0.symm.trans hpy),
        fun p ox ma ms md ls lc hox hpy => let ⟨o0, ho0, hp0, _⟩ := hsub0 p ox hox
          hmpzB p o0 ma ms md ls lc ho0 (hp0.symm.trans hpy),
        fun p ox hox objs sc hpy => let ⟨o0, ho0, hp0, _, _, hcs0, hcap0⟩ := hsub0 p ox hox
          by rw [hcs0, hcap0]; exact hcs p o0 ho0 objs sc (hp0.symm.trans hpy),
        fun p hp => (liveFootprint_mono_on hfpR hleR).1 p (TwoZoneReach.root hp),
        lkDelCapAdequate_mono
          (fun p ox hox => let ⟨o0, ho0, hp0, _⟩ := hsub0 p ox hox; ⟨o0, ho0, hp0⟩)
          hdelCore hdelAd,
        R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
        e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
        ⟨addrs', hacc'⟩,
        fun p hp => (liveFootprint_mono_on hfpTc hleTc).1 p (TwoZoneReach.root hp), hfl,
        liveLpsIn_mono_on hleTc hfpTc.2 hrlp hlp,
        heapReach_of_heapLeOn hfpTc hleTc (fun _ h => TwoZoneReach.root h) _ hrlp,
        liveVLCtxChainIn_mono_on hleTc hfpTc.2 hrlc hlc,
        heapReach_of_heapLeOn hfpTc hleTc (fun _ h => TwoZoneReach.root h) _ hrlc,
        hdisjA, hfrC, ?_⟩
      dsimp only [RestNoSt] at hm1'
      have ha := sep_mono (P' := lkEnvLiveMemCov H' R_tc cfg.envP cfg.lkenv)
        (fun _ hE => lkEnvLiveMemCov_mono_on hndH hRtcLive hleTc hE)
        (show (lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ _) m1' by fperm hm1')
      fperm ha
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      right; left; refine ⟨Or.inr (Or.inr ⟨eo, hHo, hnf⟩), fun m' hdel hm' => ?_⟩
      have hre : ((LkTwoZoneExtInv cfg.rt (H.decSharedAt o) LkPersistMap.empty
          (allocMapUnion cA A) ⋆ (RestNoSt ⋆ stRest)) ⋆ Eq m2) m' := by fperm hm'
      obtain ⟨m1', m2', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
      have hdelCore := lkDelCap_core_of_full
          (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩)
          (sep_iff.mpr ⟨m1', m2, hu', hd', rfl, rfl⟩) hm1' hdel
      have hle : H ⊆_heap H.decSharedAt o := lkHeapLe_of_decSharedAt H o
      have hsub : ∀ p ox, (H.decSharedAt o) p = some ox → ∃ o0, H p = some o0 ∧ ox.pay = o0.pay ∧
          ox.hdr.csSz = o0.hdr.csSz ∧ ox.cap = o0.cap := by
        intro p ox hox; unfold LkHeapMap.decSharedAt at hox; rw [hHo] at hox
        by_cases hpo : p = o
        · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hox; subst hox
          have hcsEq : (lkDecRc1 eo.hdr).csSz = eo.hdr.csSz := by
            unfold lkDecRc1; split; rfl; split <;> rfl
          exact ⟨eo, hHo, rfl, hcsEq, rfl⟩
        · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hox; exact ⟨ox, hox, rfl, rfl, rfl⟩
      have hliveUp : ∀ p, LkLiveObjAtH H p → LkLiveObjAtH (H.decSharedAt o) p := fun p hp =>
        hp.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o0, ho0⟩ =>
          let ⟨o1, ho1, _⟩ := hle p o0 trivial ho0; Or.inr (Or.inr ⟨o1, ho1⟩)
      have hfpTc := liveFootprint_reach hndH hRtcLive
      refine hQ (0#32, ()) (H.decSharedAt o) m' hle.to_on (sep_iff.mpr ⟨m1', m2, hu', hd', ?_, hF⟩)
      refine ⟨hwfC, fun p ox hox => let ⟨o0, ho0, _⟩ := hsub p ox hox; hwfH p o0 ho0,
        fun p ox hox c hc => let ⟨o0, ho0, hp0, _⟩ := hsub p ox hox
          hliveUp c (hndH p o0 ho0 c (hp0 ▸ hc)),
        fun p ox ma ms md ls lc hox hpy => let ⟨o0, ho0, hp0, _⟩ := hsub p ox hox
          hmpz p o0 ma ms md ls lc ho0 (hp0.symm.trans hpy),
        fun p ox ma ms md ls lc hox hpy => let ⟨o0, ho0, hp0, _⟩ := hsub p ox hox
          hmpzB p o0 ma ms md ls lc ho0 (hp0.symm.trans hpy),
        fun p ox hox objs sc hpy => let ⟨o0, ho0, hp0, hcs0, hcap0⟩ := hsub p ox hox
          by rw [hcs0, hcap0]; exact hcs p o0 ho0 objs sc (hp0.symm.trans hpy),
        fun p hp => hliveUp p (hRliveBase p hp),
        lkDelCapAdequate_mono
          (fun p ox hox => let ⟨o0, ho0, hp0, _⟩ := hsub p ox hox; ⟨o0, ho0, hp0⟩)
          hdelCore hdelAd,
        R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
        e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
        ⟨addrs, lkRcAcc_dec_shared haccSplit hHo hnf⟩,
        fun p hp => hliveUp p (hRtcLive p hp), hfl,
        liveLpsIn_mono hle hlp,
        heapReach_of_heapLeOn hfpTc hle.to_on (fun _ h => TwoZoneReach.root h) _ hrlp,
        liveVLCtxChainIn_mono hle hlc,
        heapReach_of_heapLeOn hfpTc hle.to_on (fun _ h => TwoZoneReach.root h) _ hrlc,
        hdisjA, hfrC, ?_⟩
      dsimp only [RestNoSt] at hm1'
      have ha := sep_mono (P' := lkEnvLiveMemCov (H.decSharedAt o) R_tc cfg.envP cfg.lkenv)
        (fun _ hE => lkEnvLiveMemCov_mono_on hndH hRtcLive hle.to_on hE)
        (show (lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ _) m1' by fperm hm1')
      fperm ha

private theorem tcConcreteInvH_diag_upd {cfg H R A Δ lps k F m}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    ∃ (err pad : BitVec 32) (e1 e2 nm : BitVec 64) (Rd : Mem 64 → Prop),
      (lkKernelDiagMem (cfg.tc + 72#64) err pad e1 e2 nm ⋆ Rd) m ∧
      ∀ err' e1' e2' nm' m',
        (lkKernelDiagMem (cfg.tc + 72#64) err' pad e1' e2' nm' ⋆ Rd) m' →
        (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' := by
  obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp hm
  rcases hc with ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdelAd,
    R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
    e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
    hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, hm1⟩
  have hm1S : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
      (lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
         recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
       lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest)) m1 := by fperm hm1
  obtain ⟨mTZ, mOth, hu1, hd1, hTZ, hOth⟩ := sep_iff.mp hm1S
  let RestOth : Mem 64 → Prop :=
    (cell64 cfg.tc cfg.st ⋆
     TypeChecker.LocalCtxProofs.lkLocalCtxMem (cfg.tc + 8#64) head numIdx cfg.pool ⋆
     cell (t := i32) (cfg.tc + 32#64) defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) eagerRed ⋆
     cell64 (cfg.tc + 40#64) lparams ⋆ cell64 (cfg.tc + 48#64) recDepth ⋆
     cell64 (cfg.tc + 56#64) maxRecDepth ⋆ cell64 (cfg.tc + 64#64) fl ⋆
     cell64 (cfg.tc + 104#64) hooks ⋆ cell64 (cfg.tc + 112#64) natMax) ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
    lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest
  have hOthSplit : (lkKernelDiagMem (cfg.tc + 72#64) err pad e1 e2 nm ⋆ RestOth) mOth := by
    unfold lkTypeCheckerMem at hOth; dsimp only [RestOth]; fperm hOth
  have hsplit : (lkKernelDiagMem (cfg.tc + 72#64) err pad e1 e2 nm ⋆
      (Eq mTZ ⋆ RestOth ⋆ Eq m2)) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mTZ, mOth, hu1, hd1, rfl, hOthSplit⟩, rfl⟩
    fperm h0
  refine ⟨err, pad, e1, e2, nm, Eq mTZ ⋆ RestOth ⋆ Eq m2, hsplit, fun err' e1' e2' nm' m' hm' => ?_⟩
  have hre : ((Eq mTZ ⋆ (lkKernelDiagMem (cfg.tc + 72#64) err' pad e1' e2' nm' ⋆ RestOth)) ⋆
      Eq m2) m' := by fperm hm'
  obtain ⟨m1', m2', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
  have hdel1' : LkDelCapAdequate cfg.rt H m1' := by
    have htz1 : (Eq mTZ ⋆ Eq mOth) m1 := sep_iff.mpr ⟨mTZ, mOth, hu1, hd1, rfl, rfl⟩
    exact lkDelCapAdequate_mono (fun _ o h => ⟨o, h, rfl⟩)
      (lkTwoZoneExt_hasDelCap_of_eq_subheap hTZ htz1 hm1') hdelAd
  refine sep_iff.mpr ⟨m1', m2, hu', hd',
    ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdel1',
      R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err', pad,
      e1', e2', nm', hooks, natMax, cE, cC, cL, cA, stRest,
      hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, ?_⟩, hF⟩
  have h1' := sep_mono (fun _ h => h ▸ hTZ) hm1'
  unfold lkTypeCheckerMem; dsimp only [RestOth] at h1'; fperm h1'

private theorem tcConcreteInvH_diag_slot {cfg H R A Δ lps k F m}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) :
    (∃ old1 R1, (cell64 (cfg.tc + 80#64) old1 ⋆ R1) m ∧
      ∀ v m', (cell64 (cfg.tc + 80#64) v ⋆ R1) m' → (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m') ∧
    (∃ old2 R2, (cell64 (cfg.tc + 88#64) old2 ⋆ R2) m ∧
      ∀ v m', (cell64 (cfg.tc + 88#64) v ⋆ R2) m' → (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m') ∧
    (∃ old3 R3, (cell64 (cfg.tc + 96#64) old3 ⋆ R3) m ∧
      ∀ v m', (cell64 (cfg.tc + 96#64) v ⋆ R3) m' → (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m') := by
  obtain ⟨err, pad, e1, e2, nm, Rd, hdiag, hre⟩ := tcConcreteInvH_diag_upd hm
  have ha80 : cfg.tc + 72#64 + 8#64 = cfg.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
  have ha88 : cfg.tc + 72#64 + 16#64 = cfg.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
  have ha96 : cfg.tc + 72#64 + 24#64 = cfg.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
  unfold lkKernelDiagMem at hdiag
  rw [ha80, ha88, ha96] at hdiag
  refine ⟨⟨e1, _, by fperm hdiag, fun v m' hm' => hre err v e2 nm m' (by
      unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hm')⟩,
    ⟨e2, _, by fperm hdiag, fun v m' hm' => hre err e1 v nm m' (by
      unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hm')⟩,
    ⟨nm, _, by fperm hdiag, fun v m' hm' => hre err e1 e2 v m' (by
      unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hm')⟩⟩

theorem tcConcreteInvH_setErr {cfg H R A Δ lps k c e1 e2 nm F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ H' m', H ⊆_heap H' → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, c, e1, e2, nm, ()) m Q X := by
  obtain ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, hre⟩ := tcConcreteInvH_diag_upd hm
  refine ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, ?_⟩
  by_cases herr : curErr ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ H m (LkHeapLe.refl H) hm
  · rw [ite_eq_right herr]
    intro m1 hm1
    have hinv1 : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m1 := hre c curE1 curE2 curNm m1 hm1
    have hliveStep : ∀ {Ha Hb : LkHeapMap} {x : BitVec 64},
        Ha ⊆_heap Hb → LkLiveObjAtH Ha x → LkLiveObjAtH Hb x := fun {Ha} {Hb} {x} hle hx =>
      hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
        let ⟨ox', hox', _⟩ := hle x ox trivial hox; Or.inr (Or.inr ⟨ox', hox'⟩)
    have hStepNm : ∀ {Hb : LkHeapMap} {mb : Mem 64}, H ⊆_heap Hb →
        (TcConcreteInvH cfg Hb R A Δ lps k ⋆ F) mb →
        (if nm ≠ 0#64 then
          lkIncSpec (nm, ()) mb
            (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
              ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
            (fun _ _ _ _ => False)
        else Q () mb) := fun {Hb} {mb} hleB hinvB => by
      by_cases hnm0 : nm ≠ 0#64
      · rw [ite_eq_left hnm0]
        refine tcConcreteInvH_inc hinvB (hliveStep hleB hnm) fun m6 hm6 => ?_
        have hinv6 := tcConcreteInvH_weaken_R (rc_le_add1 R nm) hm6
        obtain ⟨_, _, oldN, R6, h6, hupd6⟩ := tcConcreteInvH_diag_slot hinv6
        exact ⟨oldN, R6, h6, fun m7 hm7 =>
          hQ (Hb.incAtN nm 1) m7
            (LkHeapLe.trans hleB (lkHeapLe_of_incAtN Hb nm 1)) (hupd6 nm m7 hm7)⟩
      · rw [ite_eq_right hnm0]; exact hQ Hb mb hleB hinvB
    have hStepE2 : ∀ {Ha : LkHeapMap} {ma : Mem 64}, H ⊆_heap Ha →
        (TcConcreteInvH cfg Ha R A Δ lps k ⋆ F) ma →
        (if e2 ≠ 0#64 then
          lkIncSpec (e2, ()) ma
            (fun () m4 => ∃ old2 R4, (cell64 (cfg.tc + 88#64) old2 ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 88#64) e2 ⋆ R4) m5 →
                if nm ≠ 0#64 then
                  lkIncSpec (nm, ()) m5
                    (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
                      ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
                    (fun _ _ _ _ => False)
                else Q () m5)
            (fun _ _ _ _ => False)
        else if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m4 => ∃ oldN R4, (cell64 (cfg.tc + 96#64) oldN ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 96#64) nm ⋆ R4) m5 → Q () m5)
            (fun _ _ _ _ => False)
        else Q () ma) := fun {Ha} {ma} hleA hinvA => by
      by_cases he20 : e2 ≠ 0#64
      · rw [ite_eq_left he20]
        refine tcConcreteInvH_inc hinvA (hliveStep hleA he2) fun m4 hm4 => ?_
        have hinv4 := tcConcreteInvH_weaken_R (rc_le_add1 R e2) hm4
        obtain ⟨_, ⟨old2, R4, h4, hupd4⟩, _⟩ := tcConcreteInvH_diag_slot hinv4
        exact ⟨old2, R4, h4, fun m5 hm5 =>
          hStepNm (LkHeapLe.trans hleA (lkHeapLe_of_incAtN Ha e2 1)) (hupd4 e2 m5 hm5)⟩
      · rw [ite_eq_right he20]; exact hStepNm hleA hinvA
    by_cases he10 : e1 ≠ 0#64
    · rw [ite_eq_left he10]
      refine tcConcreteInvH_inc hinv1 he1 fun m2 hm2 => ?_
      have hinv2 := tcConcreteInvH_weaken_R (rc_le_add1 R e1) hm2
      obtain ⟨⟨old1, R2, h2, hupd2⟩, _, _⟩ := tcConcreteInvH_diag_slot hinv2
      exact ⟨old1, R2, h2, fun m3 hm3 =>
        hStepE2 (lkHeapLe_of_incAtN H e1 1) (hupd2 e1 m3 hm3)⟩
    · rw [ite_eq_right he10]; exact hStepE2 (LkHeapLe.refl H) hinv1

private theorem tcConcreteInvH_setErr_zero {cfg H R A Δ lps k c F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m)
    (hQ : ∀ m', (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, c, 0#64, 0#64, 0#64, ()) m Q X := by
  obtain ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, hre⟩ := tcConcreteInvH_diag_upd hm
  refine ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, ?_⟩
  by_cases herr : curErr ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ m hm
  · rw [ite_eq_right herr]; intro m1 hm1
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact hQ m1 (hre c curE1 curE2 curNm m1 hm1)

theorem tcConcreteInvH_checkNatSize {cfg H R A Δ lps k nb F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m)
    (hQ : ∀ r m', (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' → Q r m') :
    lkTcCheckNatSizeSpec (cfg.tc, nb, ()) m Q X := by
  obtain ⟨maxSz, Rm, hmax⟩ := tcConcreteInvH_nat_max hm
  refine ⟨maxSz, Rm, hmax, ?_⟩
  by_cases hov : maxSz.ult nb = true
  · rw [ite_eq_left hov]
    exact tcConcreteInvH_setErr_zero hm fun m1 hm1 => hQ (0#32, ()) m1 hm1
  · rw [ite_eq_right hov]; exact hQ (1#32, ()) m hm

theorem tcConcreteInvH_getCountArg {cfg H R A Δ lps k exp F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m)
    (hQ : ∀ r m', (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' → Q r m') :
    lkTcGetCountArgSpec (cfg.tc, exp, ()) m Q X := by
  dsimp only [lkTcGetCountArgSpec]
  by_cases hsc : (exp &&& 1#64) = 0#64
  · rw [ite_eq_left hsc]
    exact tcConcreteInvH_setErr_zero hm fun m1 hm1 => hQ (0xFFFFFFFFFFFFFFFF#64, ()) m1 hm1
  · rw [ite_eq_right hsc]
    by_cases hbig : (0xFFFFFFFF#64 : BitVec 64).ult (exp >>> (1 : Nat)) = true
    · rw [ite_eq_left hbig]
      exact tcConcreteInvH_setErr_zero hm fun m1 hm1 => hQ (0xFFFFFFFFFFFFFFFF#64, ()) m1 hm1
    · rw [ite_eq_right hbig]; exact hQ (exp >>> (1 : Nat), ()) m hm

theorem tcConcreteInvH_u64VecAlloc {cfg H R A Δ lps k n F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m)
    (hQ : ∀ raw m',
      (raw = 0#64 → (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m') →
      (raw ≠ 0#64 → n.toNat ≤ 0x01000000 ∧ A raw = none ∧
        ∃ (capB : Nat) (old : List (BitVec 64)),
          16 ≤ capB ∧ 8 * n.toNat ≤ capB ∧ capB < 2 ^ 64 ∧ old.length = n.toNat ∧
          (TcConcreteInvH cfg H R (A.insert raw capB) Δ lps k ⋆
            (u64VecMem raw capB old ⋆ F)) m') →
      Q (raw, ()) m') :
    lkTcU64VecAllocSpec (cfg.rt, 0#64, n, ()) m Q X := by
  dsimp only [lkTcU64VecAllocSpec]
  by_cases hgt : (0x01000000#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hgt]; exact hQ 0#64 m (fun _ => hm) (fun h => absurd rfl h)
  · rw [ite_eq_right hgt, ite_eq_left rfl]
    have hnle : n.toNat ≤ 0x01000000 := by
      simp only [BitVec.ult, decide_eq_true_eq] at hgt
      have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have h8lt : 8 * n.toNat < 2 ^ 64 := by have : 8 * 0x01000000 < 2 ^ 64 := (by decide); omega
    have hshift : n <<< (3 : Nat) = BitVec.ofNat 64 (8 * n.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp only [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
    rw [hshift]
    obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp hm
    rcases hc with ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdelAd,
      R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
      e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
      hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, hm1⟩
    let Rest : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
        recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
      lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
      lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest
    have h1 : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆
        (Rest ⋆ Eq m2)) m := by
      have ha := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩; dsimp only [Rest]; fperm ha
    refine lkTwoZoneExt_malloc h1 fun raw m' hres => ?_
    rcases hres with ⟨rfl, hdel, hm'⟩ |
        ⟨capB, hraw0, _, hszLe, hcap16, _, hfit, hextNone, hdel, hm'⟩
    · have hre : ((LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆ Rest) ⋆
          Eq m2) m' := by fperm hm'
      obtain ⟨m1', m2', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
      have hdelCore := lkDelCap_core_of_full
          (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩)
          (sep_iff.mpr ⟨m1', m2, hu', hd', rfl, rfl⟩) hm1' hdel
      refine hQ 0#64 m' (fun _ => sep_iff.mpr ⟨m1', m2, hu', hd', ?_, hF⟩)
        (fun h => absurd rfl h)
      exact ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive,
        lkDelCapAdequate_mono (fun _ o h => ⟨o, h, rfl⟩) hdelCore hdelAd,
        R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
        e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
        hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC,
        by dsimp only [Rest] at hm1'; fperm hm1'⟩
    · have h8le : 8 * n.toNat ≤ capB := by
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8lt] at hszLe
      have hcapLt : capB < 2 ^ 64 := by omega
      have hcaNone : cA raw = none := by
        unfold allocMapUnion at hextNone
        cases hca : cA raw with
        | none => rfl
        | some _ => rw [hca] at hextNone; cases hextNone
      have hANone : A raw = none := by
        unfold allocMapUnion at hextNone; rw [hcaNone] at hextNone; exact hextNone
      have hdisjA' : ∀ p, cA p = none ∨ (A.insert raw capB) p = none := fun p => by
        by_cases hp : p = raw
        · subst hp; exact Or.inl hcaNone
        · rw [AllocMap.insert_ne _ hp]; exact hdisjA p
      have hregSplit : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
            (allocMapUnion cA (A.insert raw capB)) ⋆
          (Rest ⋆ ((region raw (8 * n.toNat) ⋆
            region (raw + BitVec.ofNat 64 (8 * n.toNat)) (capB - 8 * n.toNat)) ⋆ Eq m2))) m' := by
        rw [allocMapUnion_insert_right hcaNone]
        have hsp := region_split (a := raw) (n1 := 8 * n.toNat) (n2 := capB - 8 * n.toNat)
          (by omega)
        have hcapEq : 8 * n.toNat + (capB - 8 * n.toNat) = capB := by omega
        rw [hcapEq] at hsp
        have hm1'' : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
              (AllocMap.insert (allocMapUnion cA A) raw capB) ⋆
            (region raw (8 * n.toNat) ⋆
              region (raw + BitVec.ofNat 64 (8 * n.toNat)) (capB - 8 * n.toNat)) ⋆
            (Rest ⋆ Eq m2)) m' := by rw [← hsp]; exact hm'
        fperm hm1''
      have hre : ((LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
            (allocMapUnion cA (A.insert raw capB)) ⋆ Rest) ⋆
          ((region raw (8 * n.toNat) ⋆
            region (raw + BitVec.ofNat 64 (8 * n.toNat)) (capB - 8 * n.toNat)) ⋆ Eq m2)) m' := by
        fperm hregSplit
      obtain ⟨m1', mR', hu', hd', hm1', hR'⟩ := sep_iff.mp hre
      obtain ⟨mV, m2', huV, hdV, hV, rfl⟩ := sep_iff.mp hR'
      obtain ⟨mArr, mSl, huA, hdA, hArr, hSl⟩ := sep_iff.mp hV
      obtain ⟨old, holdLen, hArr64⟩ := region_to_array64 n.toNat (by omega) hArr
      have hU64 : u64VecMem raw capB old mV := by
        unfold u64VecMem; rw [holdLen]
        exact sep_iff.mpr ⟨mArr, mSl, huA, hdA, hArr64, hSl⟩
      have hdelCore := lkDelCap_core_of_full (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩)
        (sep_iff.mpr ⟨m1', mR', hu', hd', rfl, rfl⟩) hm1' hdel
      refine hQ raw m' (fun h => absurd h hraw0) fun _ =>
        ⟨hnle, hANone, capB, old, hcap16, h8le, hcapLt, holdLen, ?_⟩
      refine sep_iff.mpr ⟨m1', mR', hu', hd', ?_, sep_iff.mpr ⟨mV, m2, huV, hdV, hU64, hF⟩⟩
      exact ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive,
        lkDelCapAdequate_mono (fun _ o h => ⟨o, h, rfl⟩) hdelCore hdelAd,
        R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
        e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
        hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA', hfrC,
        by dsimp only [Rest] at hm1'; fperm hm1'⟩

theorem tcConcreteInvH_u64VecFree {cfg H R A Δ lps k data capB ptrs F m Q X}
    (htok : BufTok A data capB ptrs)
    (hm : (TcConcreteInvH cfg H R (bufA A data capB) Δ lps k ⋆ bufF data capB ptrs F) m)
    (hQ : ∀ m', (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' → Q () m') :
    lkTcU64VecFreeSpec (cfg.rt, data, ()) m Q X := by
  dsimp only [lkTcU64VecFreeSpec]
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0]; simp only [bufA, bufF, hd0, ↓reduceIte] at hm; exact hQ m hm
  · rw [ite_eq_right hd0]
    simp only [bufA, bufF, hd0, ↓reduceIte] at hm
    obtain ⟨hANone, hcap16, h8le, hcapLt⟩ := htok hd0
    obtain ⟨m1, m2, hu, hd, hc, hVF⟩ := sep_iff.mp hm
    obtain ⟨mV, mF, huV, hdV, hV, hF⟩ := sep_iff.mp hVF
    rcases hc with ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive, hdelAd,
      R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
      e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
      hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA, hfrC, hm1⟩
    have hcaNone : cA data = none := by
      rcases hdisjA data with h | h
      · exact h
      · rw [AllocMap.insert_self] at h; cases h
    have hExtData : allocMapUnion cA (A.insert data capB) data = some capB := by
      unfold allocMapUnion; rw [hcaNone, AllocMap.insert_self]
    have hRegV : region data capB mV := by
      unfold u64VecMem at hV
      have h1 : (region data (8 * ptrs.length) ⋆
          region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length)) mV :=
        sep_mono (fun _ hx => array64_to_region (by omega) hx) hV
      have hmg := region_merge_eq (a := data) (n1 := 8 * ptrs.length)
        (n2 := capB - 8 * ptrs.length) (n := capB) (by omega) (by omega)
      exact hmg ▸ h1
    let Rest : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.tc cfg.st head numIdx cfg.pool defSafety eagerRed lparams
        recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
      lkExprMapHdrMem (cfg.st + 88#64) cE cC cL ⋆
      lkEnvLiveMemCov H R_tc cfg.envP cfg.lkenv ⋆ stRest
    have h1 : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA (A.insert data capB)) ⋆
        region data capB ⋆ (Rest ⋆ Eq mF)) m := by
      have h2 := sep_iff.mpr ⟨mV, mF, huV, hdV, hRegV, rfl⟩
      have ha := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, h2⟩
      dsimp only [Rest]; fperm ha
    refine lkTwoZoneExt_free hd0 (by omega) hExtData h1 fun m' hdel hm' => ?_
    have hErase : AllocMap.erase (allocMapUnion cA (A.insert data capB)) data =
        allocMapUnion cA A := by
      rw [← allocMapUnion_erase_right hcaNone]
      congr 1; funext q; by_cases hq : q = data
      · subst hq; simp [AllocMap.erase, hANone]
      · simp [AllocMap.erase, AllocMap.insert, hq]
    rw [hErase] at hm'
    have hre : ((LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cA A) ⋆ Rest) ⋆
        Eq mF) m' := by fperm hm'
    obtain ⟨m1', mF', hu', hd', hm1', rfl⟩ := sep_iff.mp hre
    have hdelCore := lkDelCap_core_of_full (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩)
      (sep_iff.mpr ⟨m1', mF, hu', hd', rfl, rfl⟩) hm1' hdel
    have hdisjA' : ∀ p, cA p = none ∨ A p = none := fun p => by
      by_cases hp : p = data
      · subst hp; exact Or.inl hcaNone
      · rcases hdisjA p with h | h
        · exact Or.inl h
        · rw [AllocMap.insert_ne _ hp] at h; exact Or.inr h
    refine hQ m' (sep_iff.mpr ⟨m1', mF, hu', hd', ?_, hF⟩)
    exact ⟨hwfC, hwfH, hndH, hmpz, hmpzB, hcs, hRlive,
      lkDelCapAdequate_mono (fun _ o h => ⟨o, h, rfl⟩) hdelCore hdelAd,
      R_tc, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth, fl, err, pad,
      e1, e2, nm, hooks, natMax, cE, cC, cL, cA, stRest,
      hrc, hRtcLive, hfl, hlp, hrlp, hlc, hrlc, hdisjA', hfrC,
      by dsimp only [Rest] at hm1'; fperm hm1'⟩

theorem lkLiveHeapInv_ctor_hdr_field {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    (∃ hdr R, (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧ hdr.tag.toNat = tag) ∧
    (∀ (i : Nat) (hi : i < objs.length),
      ∃ R, (cell64 (p + 8#64 + BitVec.ofNat 64 (8 * i)) objs[i] ⋆ R) m) := by
  rcases hc with ⟨h0, hns, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
    refine ⟨h0, hns, ⟨o.hdr, _, by fperm hobj, htag⟩, fun i hi => ?_⟩
    have ha : (array64 (p + 8#64) objs ⋆ (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
        region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
          (o.cap - (8 + objs.length * 8 + sc.length)) ⋆
        LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R0)) m := by fperm hobj
    rw [array64_focus (p + 8#64) objs hi, sep_assoc] at ha
    exact ⟨_, ha⟩
  · cases hp

private theorem list_snoc_cases {α : Type} :
    ∀ xs : List α, xs = [] ∨ ∃ init a, xs = init ++ [a] ∧ init.length < xs.length
  | [] => Or.inl rfl
  | [a] => Or.inr ⟨[], a, rfl, by simp⟩
  | x :: y :: rest =>
    match list_snoc_cases (y :: rest) with
    | Or.inl h => by cases h
    | Or.inr ⟨init, a, heq, _⟩ => Or.inr ⟨x :: init, a, by simp [heq], by simp [heq]⟩

private theorem lkAppRevArgsMem_of_liveExpr {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hm : LkLiveHeapInv rt H m) :
    ∀ {args : List LkExpr} {e : BitVec 64} {fnE : LkExpr},
      LiveExprIn H e (lkMkAppSpine fnE args) →
      ∃ (hd : BitVec 64) (revArgs : List (BitVec 64)) (hlen : revArgs.length = args.length),
        LiveExprIn H hd fnE ∧ HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < args.length),
          LiveExprIn H (revArgs.reverse[i]'(by simp [hlen, hi])) args[i] ∧
          HeapReach H (fun p => p = e) (revArgs.reverse[i]'(by simp [hlen, hi]))) ∧
        lkAppRevArgsMem m e hd revArgs := by
  have haux : ∀ n (args : List LkExpr), args.length = n →
      ∀ {e : BitVec 64} {fnE : LkExpr}, LiveExprIn H e (lkMkAppSpine fnE args) →
      ∃ (hd : BitVec 64) (revArgs : List (BitVec 64)) (hlen : revArgs.length = args.length),
        LiveExprIn H hd fnE ∧ HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < args.length),
          LiveExprIn H (revArgs.reverse[i]'(by simp [hlen, hi])) args[i] ∧
          HeapReach H (fun p => p = e) (revArgs.reverse[i]'(by simp [hlen, hi]))) ∧
        lkAppRevArgsMem m e hd revArgs := by
    intro n; induction n with
    | zero =>
      intro args hl e fnE he; cases args with
      | cons _ _ => cases hl
      | nil =>
        dsimp only [lkMkAppSpine, List.foldl] at he
        exact ⟨e, [], rfl, he, TwoZoneReach.root rfl,
          fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
    | succ k ih =>
      intro args hl e fnE he
      rcases list_snoc_cases args with rfl | ⟨init, a, rfl, _⟩
      · cases hl
      simp only [lkMkAppSpine, List.foldl_append, List.foldl_cons, List.foldl_nil] at he
      rcases he with ⟨fp, ap, hctor, hfp, hap⟩
      have hEdgeF : TwoZoneEdge H LkPersistMap.empty e fp :=
        Or.inl ⟨5, [fp, ap], _, hctor, List.mem_cons_self⟩
      have hEdgeA : TwoZoneEdge H LkPersistMap.empty e ap :=
        Or.inl ⟨5, [fp, ap], _, hctor, List.mem_cons_of_mem _ List.mem_cons_self⟩
      obtain ⟨_, _, _, hfield⟩ := lkLiveHeapInv_ctor_hdr_field hm hctor
      obtain ⟨R0, hR0⟩ := hfield 0 (by simp)
      obtain ⟨R1, hR1⟩ := hfield 1 (by simp)
      have hinitLen : init.length = k := by simp at hl; omega
      obtain ⟨hd, revInit, hrLen, hhd, hrHd, hinitDen, hmemInit⟩ := ih init hinitLen hfp
      have hreachUp : ∀ q, HeapReach H (fun p => p = fp) q → HeapReach H (fun p => p = e) q :=
        fun q hq => by
          induction hq with
          | root h => subst h; exact TwoZoneReach.step (TwoZoneReach.root rfl) hEdgeF
          | step _ he ih => exact TwoZoneReach.step ih he
      refine ⟨hd, ap :: revInit, by simp [hrLen], hhd, hreachUp hd hrHd, fun i hi => ?_, ?_⟩
      · have hrev : (ap :: revInit).reverse = revInit.reverse ++ [ap] := by simp
        have hilt : i < init.length ∨ i = init.length := by simp at hi; omega
        rcases hilt with hlt | rfl
        · have h1 : (ap :: revInit).reverse[i]'(by simp [hrLen]; omega) =
              revInit.reverse[i]'(by simp [hrLen]; omega) := by
            simp only [hrev]; exact List.getElem_append_left (by simp [hrLen, hlt])
          have h2 : (init ++ [a])[i]'hi = init[i]'hlt := List.getElem_append_left hlt
          rw [h1, h2]
          exact ⟨(hinitDen i hlt).1, hreachUp _ (hinitDen i hlt).2⟩
        · have h1 : (ap :: revInit).reverse[init.length]'(by simp [hrLen]) = ap := by
            simp only [hrev, List.getElem_append_right (show revInit.reverse.length ≤ init.length by
              simp [hrLen])]
            simp [hrLen]
          have h2 : (init ++ [a])[init.length]'hi = a := by simp
          rw [h1, h2]
          exact ⟨hap, TwoZoneReach.step (TwoZoneReach.root rfl) hEdgeA⟩
      · have h16 : e + 8#64 + 8#64 = e + 16#64 := by rw [BitVec.add_assoc]; rfl
        exact ⟨fp, R0, R1, by simpa using hR0, by simpa [h16] using hR1, hmemInit⟩
  intro args e fnE he; exact haux args.length args rfl he

theorem tcConcreteInvH_u64VecFillFwd {cfg H R A Δ lps k e eE data capB n old F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ (u64VecMem data capB old ⋆ F)) m)
    (he : LiveExprIn H e eE) (hold : old.length = n.toNat) (hnlt : n.toNat < 2 ^ 61)
    (_h8le : 8 * n.toNat ≤ capB) (_hcapLt : capB < 2 ^ 64)
    (hsp : ∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat ∧
      (∀ f a, hdE ≠ .app f a))
    (hQ : ∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (argPtrs : List (BitVec 64))
        (hlenE : argEs.length = n.toNat) (hlenP : argPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ (∀ f a, hdE ≠ .app f a) ∧ LiveExprIn H hd hdE ∧
        HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          LiveExprIn H (argPtrs[i]'(hlenP.symm ▸ hi)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
          HeapReach H (fun p => p = e) (argPtrs[i]'(hlenP.symm ▸ hi))) ∧
        (TcConcreteInvH cfg H R A Δ lps k ⋆ (u64VecMem data capB argPtrs ⋆ F)) m') →
      Q (hd, ()) m') :
    lkTcU64VecFillFwdSpec (e, data, n, ()) m Q X := by
  rcases hsp with ⟨hdE, argEs, rfl, hlenE, hna⟩
  let RestSp : Mem 64 → Prop :=
    TcConcreteInvH cfg H R A Δ lps k ⋆
      region (data + BitVec.ofNat 64 (8 * n.toNat)) (capB - 8 * n.toNat) ⋆ F
  have hsplit : (array64 data old ⋆ RestSp) m := by
    unfold u64VecMem at hm; rw [hold] at hm; dsimp only [RestSp]; fperm hm
  obtain ⟨mArr, mSp, hu, hd, hArr, hSp⟩ := sep_iff.mp hsplit
  have hLH : LkLiveHeapInv cfg.rt H mSp :=
    tcConcreteInvH_to_liveHeapInv (by dsimp only [RestSp] at hSp; fperm hSp)
  obtain ⟨hdP, revArgs, hrevLen, hhd, hrHd, hargsDen, hmemSp⟩ :=
    lkAppRevArgsMem_of_liveExpr hLH he
  dsimp only [lkTcU64VecFillFwdSpec]
  refine ⟨hdP, revArgs, old, mSp, RestSp, hrevLen.trans hlenE, hold, hnlt, hmemSp, hSp,
    sep_iff.mpr ⟨mArr, mSp, hu, hd, hArr, rfl⟩, fun m' hm' => ?_⟩
  have hrevLen' : revArgs.reverse.length = n.toNat := by simp [hrevLen, hlenE]
  have hmRe :
      (TcConcreteInvH cfg H R A Δ lps k ⋆ (u64VecMem data capB revArgs.reverse ⋆ F)) m' := by
    have h1 := sep_mono (fun _ hx => hx ▸ hSp) (show (Eq mSp ⋆ array64 data revArgs.reverse) m' by
      fperm hm')
    unfold u64VecMem; rw [hrevLen']; dsimp only [RestSp] at h1; fperm h1
  exact hQ hdP m' ⟨hdE, argEs, revArgs.reverse, hlenE, hrevLen', rfl, hna, hhd, hrHd,
    fun i hi => hargsDen i (hlenE.symm ▸ hi), hmRe⟩

theorem tcConcreteInvH_u64VecFillRev {cfg H R A Δ lps k e eE data capB n old F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ (u64VecMem data capB old ⋆ F)) m)
    (he : LiveExprIn H e eE) (hold : old.length = n.toNat) (hnlt : n.toNat < 2 ^ 61)
    (_h8le : 8 * n.toNat ≤ capB) (_hcapLt : capB < 2 ^ 64)
    (hsp : ∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat)
    (hQ : ∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (revPtrs : List (BitVec 64))
        (hlenE : argEs.length = n.toNat) (hlenP : revPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ LiveExprIn H hd hdE ∧
        HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          LiveExprIn H (revPtrs[n.toNat - 1 - i]'(by omega)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
          HeapReach H (fun p => p = e) (revPtrs[n.toNat - 1 - i]'(by omega))) ∧
        (TcConcreteInvH cfg H R A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m') →
      Q (hd, ()) m') :
    lkTcU64VecFillRevSpec (e, data, n, ()) m Q X := by
  rcases hsp with ⟨hdE, argEs, rfl, hlenE⟩
  let RestSp : Mem 64 → Prop :=
    TcConcreteInvH cfg H R A Δ lps k ⋆
      region (data + BitVec.ofNat 64 (8 * n.toNat)) (capB - 8 * n.toNat) ⋆ F
  have hsplit : (array64 data old ⋆ RestSp) m := by
    unfold u64VecMem at hm; rw [hold] at hm; dsimp only [RestSp]; fperm hm
  obtain ⟨mArr, mSp, hu, hd, hArr, hSp⟩ := sep_iff.mp hsplit
  have hLH : LkLiveHeapInv cfg.rt H mSp :=
    tcConcreteInvH_to_liveHeapInv (by dsimp only [RestSp] at hSp; fperm hSp)
  obtain ⟨hdP, revArgs, hrevLen, hhd, hrHd, hargsDen, hmemSp⟩ :=
    lkAppRevArgsMem_of_liveExpr hLH he
  dsimp only [lkTcU64VecFillRevSpec]
  refine ⟨hdP, revArgs, old, mSp, RestSp, hrevLen.trans hlenE, hold, hnlt, hmemSp, hSp,
    sep_iff.mpr ⟨mArr, mSp, hu, hd, hArr, rfl⟩, fun m' hm' => ?_⟩
  have hlenP : revArgs.length = n.toNat := hrevLen.trans hlenE
  have hmRe : (TcConcreteInvH cfg H R A Δ lps k ⋆ (u64VecMem data capB revArgs ⋆ F)) m' := by
    have h1 := sep_mono (fun _ hx => hx ▸ hSp) (show (Eq mSp ⋆ array64 data revArgs) m' by
      fperm hm')
    unfold u64VecMem; rw [hlenP]; dsimp only [RestSp] at h1; fperm h1
  refine hQ hdP m' ⟨hdE, argEs, revArgs, hlenE, hlenP, rfl, hhd, hrHd, fun i hi => ?_, hmRe⟩
  have hidx : revArgs[n.toNat - 1 - i]'(by omega) =
      revArgs.reverse[i]'(by simp [hlenP, hi]) := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [hidx]; exact hargsDen i (hlenE.symm ▸ hi)

end

/-! ## `std3` Axiom Hygiene Guards (100% of Public Declarations) -/

#assert_std3 lkRcAcc_weaken_R
#assert_std3 lkRcInv_weaken_R
#assert_std3 lkRcAcc_inc
#assert_std3 lkRcInv_inc
#assert_std3 lkRcAcc_dec_shared
#assert_std3 lkRcAcc_alloc_leaf
#assert_std3 nodup_bv64_nonzero_len_lt
#assert_std3 lkRcAcc_drop_exists
#assert_std3 LkDelCapAdequate
#assert_std3 allocMapUnion
#assert_std3 allocMapUnion_empty_left
#assert_std3 allocMapUnion_insert_right
#assert_std3 allocMapUnion_erase_right
#assert_std3 lkExtFramed_union
#assert_std3 LkHeapMpzBoundWf
#assert_std3 lkEnvLiveMemCov
#assert_std3 lkEnvLiveMemCov_to_liveMem
#assert_std3 lkEnvLiveMemCov_mono_on
#assert_std3 lkEnvLiveMemCov_mono_R
#assert_std3 TcConcreteInvH
#assert_std3 lkTwoZoneExtInv_to_liveHeapInv
#assert_std3 tcConcreteInvH_to_liveHeapInv
#assert_std3 tcConcreteInvH_wf
#assert_std3 tcConcreteInvH_ptrs
#assert_std3 tcConcreteInvH_err
#assert_std3 tcConcreteInvH_nat_max
#assert_std3 tcConcreteInvH_rec_exit
#assert_std3 tcConcreteInvH_nat_depth
#assert_std3 tcConcreteInvH_inc
#assert_std3 tcConcreteInvH_dec_one
#assert_std3 tcConcreteInvH_dec
#assert_std3 tcConcreteInvH_setErr
#assert_std3 tcConcreteInvH_checkNatSize
#assert_std3 tcConcreteInvH_getCountArg
#assert_std3 tcConcreteInvH_u64VecAlloc
#assert_std3 tcConcreteInvH_u64VecFree
#assert_std3 lkLiveHeapInv_ctor_hdr_field
#assert_std3 tcConcreteInvH_u64VecFillFwd
#assert_std3 tcConcreteInvH_u64VecFillRev

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
