/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# General DAG `lk_level_check_structural` Compiled WP (`SingleFile/UnivTcCicEnvWpLvlChk`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) real compiled FrameCalc WP
for `Env/Environment.lean`'s `lk_level_check_with_vis` and `lk_level_check_structural` over
**ANY** live level DAG `LiveLevelIn H l uE`, **ANY** finite `LiveLpsIn H lpsP lps`, and
**ANY** `LkTwoZoneExtInv rt H LkPersistMap.empty ext` (closing `[P0-6]` WP #1):

1. **`lkHmapInsertSemSpec` & `lk_hmap_insert_sem_wp`**:
   - Extends `Runtime/ProofsHashMap.lk_hmap_insert_wp` with exact `live1` tracking (rehash only
     replaces `entries` with `entries1`) and exact semantic entry preservation across rehash!
2. **`lk_level_check_with_vis_live_wp` & `lk_level_check_structural_live_wp`**:
   - Proves `undef = 0#64 → LkLevelParamsIn lps uE`, `undef ≠ 0#64 → undef ∈ {2, 4, 6} ∨
     LiveObjPtrOrNull H undef`, exact zero-leak cleanup of `vis`/`mraw`/`stk`, and exact
     preservation of `LkTwoZoneExtInv rt H LkPersistMap.empty ext`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpLvlChk leaked arch imports: {arch.toList}"

private theorem lkSlot24BufFoot_to_region {entries cap : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {ac : Nat} {m : Mem 64}
    (hne : entries ≠ 0#64) (hlen : es.length = cap.toNat) (hcapLe : cap.toNat ≤ 0x08000000)
    (hle : cap.toNat * 24 ≤ ac) (hfit : ac ≤ 2 ^ 64)
    (hm : lkSlot24BufFoot entries cap es ac m) : region entries ac m := by
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right hne] at hm
  have hA : ∀ (base : BitVec 64) (xs : List (BitVec 64 × BitVec 64 × BitVec 64)) (mx : Mem 64),
      xs.length * 24 ≤ 2 ^ 64 → lkSlot24Array base xs mx → region base (xs.length * 24) mx := by
    intro base xs; induction xs generalizing base with
    | nil => intro mx _ hmx; simpa [lkSlot24Array, region_zero] using hmx
    | cons a tl ih =>
      intro mx hlt hmx; unfold lkSlot24Array lkSlot24Cell at hmx
      have h3 : (array64 base [a.1, a.2.1, a.2.2] ⋆ lkSlot24Array (base + 24#64) tl) mx := by
        simp only [array64, sep_emp, BitVec.add_assoc]; fperm hmx
      have hR24 := sep_mono (P' := region base 24)
        (fun _ ha => array64_to_region (by simp) ha) h3
      have hRtl := sep_mono_r (Q' := region (base + 24#64) (tl.length * 24))
        (fun _ ht => ih (base + 24#64) _ (by simp at hlt; omega) ht) hR24
      rw [region_merge_eq (a := base) (n1 := 24) (n2 := tl.length * 24)
        (n := (a :: tl).length * 24) (by simp; omega) (by omega)] at hRtl
      exact hRtl
  have h1 := sep_mono (P' := region entries (cap.toNat * 24))
    (fun _ ha => hlen ▸ hA entries es _ (by omega) ha) hm
  rw [region_merge_eq (a := entries) (n1 := cap.toNat * 24) (n2 := ac - cap.toNat * 24)
    (n := ac) (by omega) hfit] at h1
  exact h1



public section

/-! ## 1. Semantic `lk_hmap_insert` Contract & Compiled WP -/

/-- Well-formedness of an `LkHashMap` buffer `(entries, cap, len, tombs, es, allocCap)` inside
`live : AllocMap` with semantic entry predicate `Sem : BitVec 64 → BitVec 64 → Prop`. -/
@[expose] def LkHmapStateWf (live : AllocMap) (Sem : BitVec 64 → BitVec 64 → Prop)
    (entries cap len tombs : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) : Prop :=
  tombs = 0#64 ∧
  (entries = 0#64 ↔ cap = 0#64) ∧
  (entries = 0#64 → len = 0#64) ∧
  (entries ≠ 0#64 →
    es.length = cap.toNat ∧ cap.toNat ≤ 0x08000000 ∧
    len.toNat ≤ cap.toNat ∧ lkHmapCountUsed es ≤ len.toNat ∧
    cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧ live entries = some allocCap ∧
    (∀ e ∈ es, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
    ∀ e ∈ es, e.2.2 = 1#64 → Sem e.1 e.2.1)

/-- Semantic `lk_hmap_insert` spec preserving exact `live` (only replacing `entries` on rehash)
and `LkHmapStateWf` with updated `Sem'` (`Sem' k v ↔ (k = key ∧ v = val) ∨ Sem k v`). -/
@[expose] def lkHmapInsertSemSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (mh, p, key, val, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (Sem : BitVec 64 → BitVec 64 → Prop)
      (entries cap len tombs : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) (R : Mem 64 → Prop),
      LkHmapStateWf live Sem entries cap len tombs es allocCap ∧
      (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆
        lkSlot24BufFoot entries cap es allocCap ⋆ R) m ∧
      ∀ (ok : BitVec 64) (m' : Mem 64),
        (∃ (regs' : List RegionEntry) (live' : AllocMap)
          (entries' cap' len' tombs' : BitVec 64)
          (es' : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap' : Nat),
          SameRegionsGeom regs regs' ∧
          ((entries' = entries ∧ live' = live ∧ allocCap' = allocCap) ∨
           (entries' ≠ 0#64 ∧ live entries' = none ∧
             live' = (if entries = 0#64 then AllocMap.insert live entries' allocCap'
                      else AllocMap.erase (AllocMap.insert live entries' allocCap') entries))) ∧
          LkHmapStateWf live' (fun k v => (k = key ∧ v = val) ∨ Sem k v)
            entries' cap' len' tombs' es' allocCap' ∧
          (MultiHeapInv mh regs' live' ⋆ lkHmapHdrMem p entries' cap' len' tombs' ⋆
            lkSlot24BufFoot entries' cap' es' allocCap' ⋆ R) m') →
        Q (ok, ()) m'

theorem lkHmapLookup_mem {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {cap k idx v : BitVec 64}
    (_hlen : es.length = cap.toNat) (h : lkHmapLookup es cap k = some (idx, v)) :
    ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v := by
  have aux : ∀ (fuel : Nat) (i : BitVec 64),
      lkHmapProbeAux es (cap - 1#64) k i fuel = some (idx, v) →
      ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v := by
    intro fuel; induction fuel with
    | zero => intro _ h0; simp [lkHmapProbeAux] at h0
    | succ n ih =>
      intro i h0; unfold lkHmapProbeAux at h0; dsimp only at h0
      by_cases hi : i.toNat < es.length
      · have hget : es.getD i.toNat (0#64, 0#64, 0#64) = es[i.toNat]'hi := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rw [hget] at h0
        by_cases hst0 : (es[i.toNat]'hi).2.2 = 0#64
        · rw [ite_eq_left hst0] at h0; cases h0
        · rw [ite_eq_right hst0] at h0
          by_cases hhit : (es[i.toNat]'hi).2.2 = 1#64 ∧ (es[i.toNat]'hi).1 = k
          · rw [ite_eq_left hhit] at h0
            injection h0 with hp; injection hp with _ h2
            exact ⟨es[i.toNat]'hi, List.getElem_mem hi, hhit.1, hhit.2, h2⟩
          · rw [ite_eq_right hhit] at h0; exact ih _ h0
      · have hget : es.getD i.toNat (0#64, 0#64, 0#64) = (0#64, 0#64, 0#64) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
        rw [hget] at h0; simp at h0
  unfold lkHmapLookup at h
  by_cases hc : cap = 0#64
  · simp [hc] at h
  · rw [ite_eq_right hc] at h; exact aux cap.toNat _ h

end

private theorem lkHmapCountUsed_set_le {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {i : Nat}
    (hi : i < es.length) (x : BitVec 64 × BitVec 64 × BitVec 64) :
    lkHmapCountUsed (es.set i x) ≤ lkHmapCountUsed es + 1 := by
  induction es generalizing i with
  | nil => cases hi
  | cons a tl ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, lkHmapCountUsed]; split <;> split <;> omega
    | succ j =>
      simp only [List.set_cons_succ, lkHmapCountUsed]
      have h := ih (Nat.lt_of_succ_lt_succ hi); split <;> omega

private theorem lkHmapCountUsed_set_eq_of_used {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {i : Nat} (hi : i < es.length) (hu : (es[i]'hi).2.2 = 1#64) (k v : BitVec 64) :
    lkHmapCountUsed (es.set i (k, v, 1#64)) = lkHmapCountUsed es := by
  induction es generalizing i with
  | nil => cases hi
  | cons a tl ih =>
    cases i with
    | zero => simp [List.set_cons_zero, lkHmapCountUsed]; exact hu
    | succ j =>
      simp only [List.set_cons_succ, lkHmapCountUsed]
      rw [ih (Nat.lt_of_succ_lt_succ hi) (by simpa using hu)]

private theorem lkHmapSem_set {Sem : BitVec 64 → BitVec 64 → Prop}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {i : Nat} {k v : BitVec 64}
    (hSem : ∀ e ∈ es, e.2.2 = 1#64 → Sem e.1 e.2.1) :
    ∀ e ∈ es.set i (k, v, 1#64), e.2.2 = 1#64 → (e.1 = k ∧ e.2.1 = v) ∨ Sem e.1 e.2.1 := by
  intro e he hst
  rcases List.mem_or_eq_of_mem_set he with hmem | rfl
  · exact Or.inr (hSem e hmem hst)
  · exact Or.inl ⟨rfl, rfl⟩

private theorem bv64_mul24_eq' (idx : BitVec 64) (h : idx.toNat < 2 ^ 59) :
    idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_and_sub1_lt' (x cap : BitVec 64) (hc : cap ≠ 0#64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h)
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  rw [BitVec.toNat_and, hsub]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

private theorem lkSlot24Array_focus_frame' {entries : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {i : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < es.length) (hm : (lkSlot24Array entries es ⋆ F) m) :
    ∃ R', (lkSlot24Cell (entries + BitVec.ofNat 64 (i * 24)) (es[i]'hi) ⋆ R' ⋆ F) m ∧
      ∀ (F' : Mem 64 → Prop) (x : BitVec 64 × BitVec 64 × BitVec 64) (m' : Mem 64),
        (lkSlot24Cell (entries + BitVec.ofNat 64 (i * 24)) x ⋆ R' ⋆ F') m' →
        (lkSlot24Array entries (es.set i x) ⋆ F') m' := by
  have hsp : ∀ (base : BitVec 64) (xs : List (BitVec 64 × BitVec 64 × BitVec 64)) (k : Nat)
      (hk : k < xs.length),
      lkSlot24Array base xs =
        (lkSlot24Cell (base + BitVec.ofNat 64 (k * 24)) (xs[k]'hk) ⋆
         lkSlot24Array base (xs.take k) ⋆
         lkSlot24Array (base + BitVec.ofNat 64 ((k + 1) * 24)) (xs.drop (k + 1))) := by
    intro base xs; induction xs generalizing base with
    | nil => intro k hk; cases hk
    | cons a tl ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_mul, BitVec.add_zero,
          List.take_zero, List.drop_succ_cons, List.drop_zero, Nat.zero_add, Nat.one_mul]
        have hhead : ∀ b x xs, lkSlot24Array b (x :: xs) =
            (lkSlot24Cell b x ⋆ lkSlot24Array (b + 24#64) xs) := fun _ _ _ => rfl
        have hnil : ∀ b, lkSlot24Array b [] = emp := fun _ => rfl
        rw [hhead base a tl, hnil base, sep_emp]
      | succ j =>
        have hj : j < tl.length := Nat.lt_of_succ_lt_succ hk
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
        have hhead : ∀ b x xs, lkSlot24Array b (x :: xs) =
            (lkSlot24Cell b x ⋆ lkSlot24Array (b + 24#64) xs) := fun _ _ _ => rfl
        rw [hhead base a tl, hhead base a (tl.take j), ih (base + 24#64) j hj]
        have ha1 : base + 24#64 + BitVec.ofNat 64 (j * 24) =
            base + BitVec.ofNat 64 ((j + 1) * 24) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.add_mul, Nat.add_comm]
        have ha2 : base + 24#64 + BitVec.ofNat 64 ((j + 1) * 24) =
            base + BitVec.ofNat 64 ((j + 1 + 1) * 24) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.add_mul, Nat.add_comm]
        rw [ha1, ha2]; ac_rfl
  have hset : ∀ (base : BitVec 64) (xs : List (BitVec 64 × BitVec 64 × BitVec 64)) (k : Nat)
      (hk : k < xs.length) (x : BitVec 64 × BitVec 64 × BitVec 64),
      lkSlot24Array base (xs.set k x) =
        (lkSlot24Cell (base + BitVec.ofNat 64 (k * 24)) x ⋆
         lkSlot24Array base (xs.take k) ⋆
         lkSlot24Array (base + BitVec.ofNat 64 ((k + 1) * 24)) (xs.drop (k + 1))) := by
    intro base xs k hk x
    rw [hsp base (xs.set k x) k (by simpa using hk), List.getElem_set_self,
      List.take_set_of_le (Nat.le_refl k), List.drop_set_of_lt (Nat.lt_succ_self k)]
  rw [hsp entries es i hi] at hm
  refine ⟨lkSlot24Array entries (es.take i) ⋆
    lkSlot24Array (entries + BitVec.ofNat 64 ((i + 1) * 24)) (es.drop (i + 1)),
    by fperm hm, fun F' x m' hm' => ?_⟩
  rw [hset entries es i hi x]; fperm hm'

private theorem lk_hmap_insert_sem_miss_wp {Γ : Env}
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hRehash : Γ.Has "lk_hmap_rehash" lkHmapRehashSpec)
    {mh p key val : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {regs : List RegionEntry} {live : AllocMap} {Sem : BitVec 64 → BitVec 64 → Prop}
    {entries cap len tombs : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat} {R : Mem 64 → Prop}
    (hwf : LkHmapStateWf live Sem entries cap len tombs es allocCap)
    (hmiss : entries = 0#64 ∨ lkHmapLookup es cap key = none)
    (hm : (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆
      lkSlot24BufFoot entries cap es allocCap ⋆ R) m)
    (hQ : ∀ (ok : BitVec 64) (m' : Mem 64),
      (∃ (regs' : List RegionEntry) (live' : AllocMap)
        (entries' cap' len' tombs' : BitVec 64)
        (es' : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap' : Nat),
        SameRegionsGeom regs regs' ∧
        ((entries' = entries ∧ live' = live ∧ allocCap' = allocCap) ∨
         (entries' ≠ 0#64 ∧ live entries' = none ∧
           live' = (if entries = 0#64 then AllocMap.insert live entries' allocCap'
                    else AllocMap.erase (AllocMap.insert live entries' allocCap') entries))) ∧
        LkHmapStateWf live' (fun k v => (k = key ∧ v = val) ∨ Sem k v)
          entries' cap' len' tombs' es' allocCap' ∧
        (MultiHeapInv mh regs' live' ⋆ lkHmapHdrMem p entries' cap' len' tombs' ⋆
          lkSlot24BufFoot entries' cap' es' allocCap' ⋆ R) m') →
      Q (ok, ()) m') :
    Func.wp Γ lk_hmap_insert.body (mh, p, key, val, ()) m Q X := by
  rcases hwf with ⟨rfl, hec, hzero, hnz⟩
  have hwfWeak : ∀ {live' entries' cap' len' tombs' es' allocCap'},
      LkHmapStateWf live' Sem entries' cap' len' tombs' es' allocCap' →
      LkHmapStateWf live' (fun k v => (k = key ∧ v = val) ∨ Sem k v)
        entries' cap' len' tombs' es' allocCap' := fun h =>
    ⟨h.1, h.2.1, h.2.2.1, fun hne =>
      let ⟨a, b, c, d, e, f, hl, h01, hs⟩ := h.2.2.2 hne
      ⟨a, b, c, d, e, f, hl, h01, fun x hx hu => Or.inr (hs x hx hu)⟩⟩
  dsimp only [Func.wp, lk_hmap_insert, lk_hmap_insert_body]; unfold lkHmapHdrMem at hm
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ m0 => m0 = m) (fun _ _ m0 hm0 => ?_) (fun J0 hJ0 => ?_)
  · subst m0
    refine wp_join_state1 (α := BitVec 64 × List RegionEntry × AllocMap × BitVec 64 ×
        List (BitVec 64 × BitVec 64 × BitVec 64) × Nat) (t := i64) (fun st => st.1)
      (fun ⟨cap1, regs1, live1, entries1, es1, allocCap1⟩ m1 =>
        SameRegionsGeom regs regs1 ∧
        ((entries1 = entries ∧ live1 = live ∧ allocCap1 = allocCap) ∨
         (entries1 ≠ 0#64 ∧ live entries1 = none ∧
           live1 = (if entries = 0#64 then AllocMap.insert live entries1 allocCap1
                    else AllocMap.erase (AllocMap.insert live entries1 allocCap1) entries))) ∧
        entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧ es1.length = cap1.toNat ∧ cap1.toNat ≤ 0x08000000 ∧
        len.toNat < cap1.toNat ∧ lkHmapCountUsed es1 ≤ len.toNat ∧
        cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64 ∧ live1 entries1 = some allocCap1 ∧
        (∀ e ∈ es1, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
        (∀ e ∈ es1, e.2.2 = 1#64 → Sem e.1 e.2.1) ∧
        (MultiHeapInv mh regs1 live1 ⋆ lkHmapHdrMem p entries1 cap1 len 0#64 ⋆
         lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m1)
      (fun _ ⟨cap1, regs1, live1, entries1, es1, allocCap1⟩ m1
          ⟨hgeom1, hliveRel, he1, hc1, hes1, hcapLe1, hlenLt1, hcnt1, hle1, hfit1,
            hlive1, h01, hSem1, hm1⟩ => ?_)
      (fun Jmain hJmain => ?_)
    · unfold lkHmapHdrMem lkSlot24BufFoot at hm1; rw [ite_eq_right he1] at hm1
      let tail1 := region (entries1 + BitVec.ofNat 64 (cap1.toNat * 24))
        (allocCap1 - cap1.toNat * 24)
      let Fbase := MultiHeapInv mh regs1 live1 ⋆ tail1 ⋆ R
      let Fhdr (l t : BitVec 64) :=
        cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) l ⋆ cell64 (p + 24#64) t
      have hlen1Tn : (len + 1#64).toNat = len.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have h01Set : ∀ {dst : Nat}, ∀ e ∈ es1.set dst (key, val, 1#64),
          e.2.2 = 0#64 ∨ e.2.2 = 1#64 := fun e he =>
        (List.mem_or_eq_of_mem_set he).elim (h01 e) (fun h => by rw [h]; exact Or.inr rfl)
      have hmkWf : ∀ {dst : Nat} (len' : BitVec 64),
          len'.toNat ≤ cap1.toNat →
          lkHmapCountUsed (es1.set dst (key, val, 1#64)) ≤ len'.toNat →
          LkHmapStateWf live1 (fun k v => (k = key ∧ v = val) ∨ Sem k v)
            entries1 cap1 len' 0#64 (es1.set dst (key, val, 1#64)) allocCap1 :=
        fun len' hl' hc' =>
          ⟨rfl, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩, fun h => absurd h he1,
           fun _ => ⟨by simp [hes1], hcapLe1, hl', hc', hle1, hfit1, hlive1,
             h01Set, lkHmapSem_set hSem1⟩⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_pure (ts := [i64, i64, i64])
        (α := BitVec 64 × BitVec 64) (fun st => (st.1, cap1, st.2, ()))
        (fun st => cap1.toNat - st.2.toNat)
        (fun st => st.2.toNat ≤ cap1.toNat ∧ st.1.toNat < cap1.toNat)
        (fun _ hL => hL (lkHashU64 key &&& (cap1 - 1#64), 0#64)
          ⟨Nat.zero_le _, bv64_and_sub1_lt' _ _ hc1⟩)
        fun _ ⟨idx, step⟩ ⟨hsle, hilt⟩ ih => ?_
      dsimp only [Blocks.get] at hsle hilt ⊢
      by_cases hslt : step.toNat < cap1.toNat
      · have hult : step.ult cap1 = true := by simp [BitVec.ult, hslt]
        have hidxB : idx.toNat < es1.length := by omega
        obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame' (m := m1) hidxB
          (F := cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) len ⋆
            cell64 (p + 24#64) 0#64 ⋆ Fbase) (by dsimp only [Fbase, tail1]; fperm hm1)
        rw [← bv64_mul24_eq' idx (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
        have hftUlt : cap1.ult cap1 = false := by simp [BitVec.ult]
        by_cases hst0 : (es1[idx.toNat]'hidxB).2.2 = 0#64
        · clear hm1; sym => fsteps; tactic =>
            rename_i hm2
            have hm2' := hClose (Fhdr (len + 1#64) 0#64 ⋆ Fbase) (key, val, 1#64) _
              (by dsimp only [Fhdr]; unfold lkSlot24Cell; fperm hm2)
            exact ⟨regs1, live1, entries1, cap1, len + 1#64, 0#64,
              es1.set idx.toNat (key, val, 1#64), allocCap1, hgeom1, hliveRel,
              hmkWf (len + 1#64) (by omega)
                (Nat.le_trans (lkHmapCountUsed_set_le hidxB _) (by omega)),
              by unfold lkHmapHdrMem lkSlot24BufFoot; rw [ite_eq_right he1]
                 dsimp only [Fhdr, Fbase, tail1] at hm2'; fperm hm2'⟩
        have hst1 : (es1[idx.toNat]'hidxB).2.2 = 1#64 :=
          (h01 _ (List.getElem_mem hidxB)).resolve_left hst0
        sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun _ mJ => mJ = m1) (fun _ _ mJ hmJ => ?_) (fun J2 hJ2 => ?_)
        · subst mJ
          have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hne2 : (es1[idx.toNat]'hidxB).2.2 ≠ 2#64 := by rw [hst1]; decide
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m2 => v = cap1 ∧ m2 = m1) (fun _ v m2 ⟨hv, hm2⟩ => ?_) (fun J3 hJ3 => ?_)
          · subst v; subst m2; sym => fsteps; tactic =>
              exact ih ((idx + 1#64) &&& (cap1 - 1#64), step + 1#64) (by dsimp only; omega)
                ⟨by dsimp only; omega, bv64_and_sub1_lt' _ _ hc1⟩
          · sym => fsteps; tactic => exact ⟨rfl, rfl⟩
        by_cases hkeq : (es1[idx.toNat]'hidxB).1 = key
        · clear hm1; sym => fsteps; tactic =>
            rename_i hm2
            have hm2' := hClose (Fhdr len 0#64 ⋆ Fbase) (key, val, 1#64) _
              (by dsimp only [Fhdr]; unfold lkSlot24Cell; rw [← hkeq, ← hst1]; fperm hm2)
            exact ⟨regs1, live1, entries1, cap1, len, 0#64,
              es1.set idx.toNat (key, val, 1#64), allocCap1, hgeom1, hliveRel,
              hmkWf len (by omega)
                (by rw [lkHmapCountUsed_set_eq_of_used hidxB hst1]; exact hcnt1),
              by unfold lkHmapHdrMem lkSlot24BufFoot; rw [ite_eq_right he1]
                 dsimp only [Fhdr, Fbase, tail1] at hm2'; fperm hm2'⟩
        · sym => fsteps; tactic => rfl
      have hult : step.ult cap1 = false := by simp [BitVec.ult, hslt]
      have hftUlt : cap1.ult cap1 = false := by simp [BitVec.ult]
      sym => fsteps; tactic =>
        exact ⟨regs1, live1, entries1, cap1, len, 0#64, es1, allocCap1, hgeom1, hliveRel,
          ⟨rfl, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩, fun h => absurd h he1,
           fun _ => ⟨hes1, hcapLe1, by omega, hcnt1, hle1, hfit1, hlive1, h01,
             fun e he hu => Or.inr (hSem1 e he hu)⟩⟩,
          by unfold lkHmapHdrMem lkSlot24BufFoot; rw [ite_eq_right he1]; fperm hm1⟩
    by_cases hc0 : cap = 0#64
    · subst hc0; have he0 : entries = 0#64 := hec.mpr rfl; subst he0
      have hlen0 := hzero rfl; subst hlen0
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hRehash _ _ _ _ ?_; dsimp only [lkHmapRehashSpec, vals, Arg.val]
      refine ⟨regs, live, 0#64, 0#64, 0#64, 0#64, es, allocCap, R, fun h => absurd rfl h,
        by unfold lkHmapHdrMem; fperm hm, fun ok m1 hres => ?_⟩
      rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨rfl, hnc0, _, hncLe, hlenLt, regs1, ne, newEs, newAllocCap,
         hgeom1, hneNe, _, hneNone, hle1, hfit1, hlen1, hcnt1, h01n, hbij, hm1⟩
      · sym => fsteps; tactic =>
          exact ⟨regs, live, 0#64, 0#64, 0#64, 0#64, es, allocCap, SameRegionsGeom.refl regs,
            Or.inl ⟨rfl, rfl, rfl⟩, hwfWeak ⟨rfl, hec, hzero, hnz⟩, hm1⟩
      simp only [↓reduceIte] at hm1 hcnt1
      unfold lkHmapHdrMem at hm1; sym => fsteps; tactic =>
        exact hJmain (16#64, regs1, AllocMap.insert live ne newAllocCap, ne, newEs, newAllocCap) m1
          ⟨hgeom1, Or.inr ⟨hneNe, hneNone, by simp⟩, hneNe, hnc0, hlen1, hncLe, hlenLt,
           by rw [hcnt1]; exact Nat.zero_le _, hle1, hfit1,
           AllocMap.insert_self live ne newAllocCap, h01n,
           fun e he hu => by
             obtain ⟨h0, _⟩ := (hbij e.1 e.2.1).mp ⟨e, he, hu, rfl, rfl⟩; exact absurd rfl h0,
           by unfold lkHmapHdrMem; fperm hm1⟩
    have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
    have ⟨hesLen, hcapLe, hlenLe, hcnt, hle, hfit, hlive, h01, hSem⟩ := hnz he0
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun xs mJ => Jmain xs mJ)
      (fun _ xs mJ h => by dsimp only [Blocks.get, wp, vals, Arg.val]; exact h) (fun J2 hJ2 => ?_)
    by_cases hgrow : (cap * 3#64).ult ((len + 0#64 + 1#64) * 4#64) = true
    · sym => fsteps_nogrp; ftactic =>
      let targetCap := if cap.ule (len * 2#64) then cap <<< (1 : Nat) else cap
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
        (fun v m1 => v = targetCap ∧ m1 = m) (fun _ v m1 ⟨hv, hm1⟩ => ?_) (fun Jt hJt => ?_)
      · subst v; subst m1; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; refine hRehash _ _ _ _ ?_
        dsimp only [lkHmapRehashSpec, vals, Arg.val]
        refine ⟨regs, live, entries, cap, len, 0#64, es, allocCap, R,
          fun _ => ⟨hesLen, by omega, hcnt, hle, hfit, hlive⟩,
          by unfold lkHmapHdrMem; fperm hm, fun ok m2 hres => ?_⟩
        rcases hres with ⟨rfl, _, hm2⟩ |
          ⟨rfl, hnc0, _, hncLe, hlenLt, regs1, ne, newEs, newAllocCap,
           hgeom1, hneNe, _, hneNone, hle1, hfit1, hlen1, hcnt1, h01n, hbij, hm2⟩
        · sym => fsteps; tactic =>
            exact ⟨regs, live, entries, cap, len, 0#64, es, allocCap, SameRegionsGeom.refl regs,
              Or.inl ⟨rfl, rfl, rfl⟩, hwfWeak ⟨rfl, hec, hzero, hnz⟩, hm2⟩
        rw [ite_eq_right he0] at hm2 hcnt1
        have hneOld : ne ≠ entries := fun h => by subst h; rw [hneNone] at hlive; cases hlive
        have hlive1 : (AllocMap.erase (AllocMap.insert live ne newAllocCap) entries) ne =
            some newAllocCap := by
          rw [AllocMap.erase_ne _ hneOld, AllocMap.insert_self]
        unfold lkHmapHdrMem at hm2; sym => fsteps; tactic =>
          exact hJmain (targetCap, regs1,
            AllocMap.erase (AllocMap.insert live ne newAllocCap) entries, ne,
            newEs, newAllocCap) m2
            ⟨hgeom1, Or.inr ⟨hneNe, hneNone, by rw [ite_eq_right he0]⟩, hneNe, hnc0, hlen1,
             hncLe, hlenLt, by rw [hcnt1]; exact hcnt, hle1, hfit1, hlive1, h01n,
             fun e he hu => by
               obtain ⟨_, e0, he0m, hu0, hk0, hv0⟩ := (hbij e.1 e.2.1).mp ⟨e, he, hu, rfl, rfl⟩
               rw [← hk0, ← hv0]; exact hSem e0 he0m hu0,
             by unfold lkHmapHdrMem; fperm hm2⟩
      by_cases hdbl : cap.ule (len * 2#64) = true
      · sym => fsteps; tactic => exact ⟨by simp [targetCap, hdbl], rfl⟩
      · have hdblF : cap.ule (len * 2#64) = false := Bool.eq_false_iff.mpr hdbl
        sym => fsteps; tactic => exact ⟨by simp [targetCap, hdblF], rfl⟩
    have hgrowF : (cap * 3#64).ult ((len + 0#64 + 1#64) * 4#64) = false :=
      Bool.eq_false_iff.mpr hgrow
    have hlenLt : len.toNat < cap.toNat := by
      unfold BitVec.ult at hgrowF; simp only [decide_eq_false_iff_not, Nat.not_lt] at hgrowF
      have h1 : (cap * 3#64).toNat = cap.toNat * 3 := by
        rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : ((len + 0#64 + 1#64) * 4#64).toNat = (len.toNat + 1) * 4 := by
        rw [BitVec.add_zero, BitVec.toNat_mul, BitVec.toNat_add,
          show (1#64 : BitVec 64).toNat = 1 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hgrowF; omega
    sym => fsteps; tactic =>
      exact hJmain (cap, regs, live, entries, es, allocCap) m
        ⟨SameRegionsGeom.refl regs, Or.inl ⟨rfl, rfl, rfl⟩, he0, hc0, hesLen, hcapLe, hlenLt,
         hcnt, hle, hfit, hlive, h01, hSem, by unfold lkHmapHdrMem; fperm hm⟩
  by_cases hc0 : cap = 0#64; · subst hc0; sym => fsteps; tactic => rfl
  have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
  have hlNone : lkHmapLookup es cap key = none := hmiss.resolve_left he0
  have ⟨hesLen, hcapLe, _, _, _, _, _, _, _⟩ := hnz he0
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right he0] at hm
  let tail0 := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ mB => mB = m) (fun _ _ mB hB => hJ0 () mB hB) (fun Jbrk hJbrk => ?_)
  refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => cap.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
      lkHmapProbeAux es (cap - 1#64) key st.1 (cap.toNat - st.2.toNat) = none)
    (fun _ hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64)
      ⟨Nat.zero_le _, bv64_and_sub1_lt' _ _ hc0, by simpa [lkHmapLookup, hc0] using hlNone⟩)
    fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
  dsimp only [Blocks.get] at hsle hilt hpr ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    obtain ⟨R', hslot, _⟩ := lkSlot24Array_focus_frame' (m := m) hidxB
      (F := MultiHeapInv mh regs live ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
        cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) 0#64 ⋆ tail0 ⋆ R)
      (by dsimp only [tail0]; fperm hm)
    rw [← bv64_mul24_eq' idx (by omega)] at hslot; unfold lkSlot24Cell at hslot
    rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega] at hpr
    unfold lkHmapProbeAux at hpr
    have hget : es.getD idx.toNat (0#64, 0#64, 0#64) = es[idx.toNat]'hidxB := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxB]
    rw [hget] at hpr
    by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64; · sym => fsteps; tactic => rfl
    simp only [hst0, ↓reduceIte] at hpr; sym => fsteps_nogrp; ftactic =>
    refine wp_join_group
      (fun _ mJ => mJ = m ∧ lkHmapProbeAux es (cap - 1#64) key ((idx + 1#64) &&& (cap - 1#64))
        (cap.toNat - (step.toNat + 1)) = none) (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
    · subst mJ
      have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      sym => fsteps; tactic =>
        exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64) (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt' _ _ hc0, by simpa [hs1] using hpr'⟩
    by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
    · by_cases hkeq : (es[idx.toNat]'hidxB).1 = key
      · simp only [hst1, hkeq, and_self, ↓reduceIte] at hpr; nomatch hpr
      · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
        sym => fsteps; tactic => exact ⟨rfl, hpr⟩
    · simp only [hst1, false_and, ↓reduceIte] at hpr; sym => fsteps; tactic => exact ⟨rfl, hpr⟩
  have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
  sym => fsteps; tactic => rfl

public section

/-- Compiled FrameCalc WP for `lk_hmap_insert.body` against `lkHmapInsertSemSpec` (reusing
`lk_hmap_insert_wp` on hits and exact `lkHmapRehashSpec` tracking on misses!). -/
theorem lk_hmap_insert_sem_wp (Γ : Env)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hRehash : Γ.Has "lk_hmap_rehash" lkHmapRehashSpec) :
    ∀ xs m Q X, lkHmapInsertSemSpec xs m Q X → Func.wp Γ lk_hmap_insert.body xs m Q X := by
  rintro ⟨mh, p, key, val, ⟨⟩⟩ m Q X
    ⟨regs, live, Sem, entries, cap, len, tombs, es, allocCap, R, hwf, hm, hQ⟩
  by_cases he0 : entries = 0#64
  · exact lk_hmap_insert_sem_miss_wp hHash hRehash hwf (Or.inl he0) hm hQ
  · cases hlook : lkHmapLookup es cap key with
    | none => exact lk_hmap_insert_sem_miss_wp hHash hRehash hwf (Or.inr hlook) hm hQ
    | some pr =>
      rcases pr with ⟨slotIdx, oldVal⟩
      have ⟨ht0, hec, hzero, hnz⟩ := hwf
      have ⟨hesLen, hcapLe, hlenLe, hcnt, hle, hfit, hlive, h01, hSem⟩ := hnz he0
      apply lk_hmap_insert_wp Γ hHash hRehash
      refine ⟨regs, live, entries, cap, len, tombs, es, allocCap, R, hec,
        fun _ => ⟨hesLen, by omega, hcnt, hle, hfit, hlive⟩, hm, ?_⟩
      rw [ite_eq_right he0, hlook]; dsimp only
      intro m' hm'
      have hidxB : slotIdx.toNat < es.length := by
        have aux : ∀ fuel i, lkHmapProbeAux es (cap - 1#64) key i fuel = some (slotIdx, oldVal) →
            i.toNat < cap.toNat → slotIdx.toNat < cap.toNat := by
          intro fuel; induction fuel with
          | zero => intro _ h0; simp [lkHmapProbeAux] at h0
          | succ n ih =>
            intro i h0 hi; unfold lkHmapProbeAux at h0; dsimp only at h0
            split at h0; · cases h0
            · split at h0
              · injection h0 with hp; injection hp with h1; subst h1; exact hi
              · exact ih _ h0 (bv64_and_sub1_lt' _ _ (fun h => he0 (hec.mpr h)))
        unfold lkHmapLookup at hlook; rw [ite_eq_right (fun h => he0 (hec.mpr h))] at hlook
        have hlt := aux cap.toNat _ hlook (bv64_and_sub1_lt' _ _ (fun h => he0 (hec.mpr h)))
        omega
      have hused : (es[slotIdx.toNat]'hidxB).2.2 = 1#64 := by
        have aux : ∀ fuel i, lkHmapProbeAux es (cap - 1#64) key i fuel = some (slotIdx, oldVal) →
            i.toNat < es.length → (es[slotIdx.toNat]'hidxB).2.2 = 1#64 := by
          intro fuel; induction fuel with
          | zero => intro _ h0; simp [lkHmapProbeAux] at h0
          | succ n ih =>
            intro i h0 hi; unfold lkHmapProbeAux at h0; dsimp only at h0
            have hg : es.getD i.toNat (0#64, 0#64, 0#64) = es[i.toNat]'hi := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            rw [hg] at h0
            split at h0; · cases h0
            · split at h0
              · rename_i hhit; injection h0 with hp; injection hp with h1; subst h1; exact hhit.1
              · exact ih _ h0 (by
                  rw [hesLen]; exact bv64_and_sub1_lt' _ _ (fun h => he0 (hec.mpr h)))
        unfold lkHmapLookup at hlook; rw [ite_eq_right (fun h => he0 (hec.mpr h))] at hlook
        exact aux cap.toNat _ hlook
          (by rw [hesLen]; exact bv64_and_sub1_lt' _ _ (fun h => he0 (hec.mpr h)))
      exact hQ 1#64 m' ⟨regs, live, entries, cap, len, tombs,
        es.set slotIdx.toNat (key, val, 1#64), allocCap, SameRegionsGeom.refl regs,
        Or.inl ⟨rfl, rfl, rfl⟩,
        ⟨ht0, hec, hzero, fun _ => ⟨by simp [hesLen], hcapLe, hlenLe,
          by rw [lkHmapCountUsed_set_eq_of_used hidxB hused]; exact hcnt,
          hle, hfit, hlive,
          fun e he =>
            (List.mem_or_eq_of_mem_set he).elim (h01 e) (fun h => by rw [h]; exact Or.inr rfl),
          lkHmapSem_set hSem⟩⟩, hm'⟩

/-! ## 2. General DAG `lk_level_check_with_vis` & `lk_level_check_structural` Compiled WPs -/

/-- Structural tree size of a `LkLevel` for strict loop termination in `lk_level_check_with_vis`. -/
@[expose] def lkLevelTreeSize : LkLevel → Nat
  | .zero | .param _ | .mvar _ => 1
  | .succ a => 1 + lkLevelTreeSize a
  | .max a b | .imax a b => 1 + lkLevelTreeSize a + lkLevelTreeSize b

/-- Semantic `vis` entry invariant for `lk_level_check_with_vis`: every BLACK entry
(`(v >>> 62) = 2`) denotes a live `LkLevel` whose params are all in `lps`, with exact `hasParam`
bit `(v &&& 3 = 2 ↔ u.structHasParam = true)`. -/
@[expose] def LkVisLvlSem (H : LkHeapMap) (lps : List LkName) (k v : BitVec 64) : Prop :=
  (v >>> (62 : Nat)) = 2#64 →
  ∃ u, LiveLevelIn H k u ∧ LkLevelParamsIn lps u ∧
    ((v &&& 3#64 = 2#64) ↔ u.structHasParam = true)

/-- General DAG tracked-heap specification of `lk_level_check_with_vis(rt, pool, vis, l, lparams)`
over `LkTwoZoneExtInv rt H LkPersistMap.empty ext` (accepting an initially well-formed `vis`
whose buffer is tracked in `ext` or empty!). -/
@[expose] def lkLevelCheckWithVisLiveSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, vis, l, lpsP, ()) m Q _ =>
    rt ≠ 0#64 ∧ vis ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (uE : LkLevel) (lps : List LkName) (ext : AllocMap)
      (visE visCap visLen visTombs : BitVec 64)
      (visEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC : Nat) (F : Mem 64 → Prop),
      UnivTcCicRuntimeWpBase.LkHeapMpzBounded H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      LiveLevelIn H l uE ∧ LiveLpsIn H lpsP lps ∧
      LkExtFramed ext (lkHmapHdrMem vis visE visCap visLen visTombs ⋆
        lkSlot24BufFoot visE visCap visEs visAC ⋆ F) ∧
      visTombs = 0#64 ∧
      (visE = 0#64 ↔ visCap = 0#64) ∧
      (visE = 0#64 → visLen = 0#64) ∧
      (visE ≠ 0#64 → ext visE = some visAC ∧
        visEs.length = visCap.toNat ∧ visCap.toNat ≤ 0x08000000 ∧
        visLen.toNat ≤ visCap.toNat ∧ lkHmapCountUsed visEs ≤ visLen.toNat ∧
        visCap.toNat * 24 ≤ visAC ∧ visAC ≤ 2 ^ 64 ∧
        (∀ e ∈ visEs, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
        ∀ e ∈ visEs, e.2.2 = 1#64 → LkVisLvlSem H lps e.1 e.2.1) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       lkHmapHdrMem vis visE visCap visLen visTombs ⋆
       lkSlot24BufFoot visE visCap visEs visAC ⋆ F) m ∧
      ∀ (undef : BitVec 64) (ext' : AllocMap)
        (visE' visCap' visLen' visTombs' : BitVec 64)
        (visEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC' : Nat) (m' : Mem 64),
        (visE' = 0#64 → ext' = (if visE = 0#64 then ext else AllocMap.erase ext visE)) →
        (visE' ≠ 0#64 → visCap' ≠ 0#64 ∧ ext' visE' = some visAC' ∧
          AllocMap.erase ext' visE' = (if visE = 0#64 then ext else AllocMap.erase ext visE) ∧
          visEs'.length = visCap'.toNat ∧ visCap'.toNat ≤ 0x08000000 ∧
          visCap'.toNat * 24 ≤ visAC' ∧ visAC' ≤ 2 ^ 64) →
        (undef = 0#64 → LkLevelParamsIn lps uE) →
        (undef ≠ 0#64 → undef = 2#64 ∨ undef = 4#64 ∨ undef = 6#64 ∨
          isTaggedScalar undef = true ∨ LkLiveObjAt H undef) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆
         lkHmapHdrMem vis visE' visCap' visLen' visTombs' ⋆
         lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ F) m' →
        Q (undef, ()) m'

/-- **General DAG Tracked-Heap Specification of `lk_level_check_structural(rt, pool, l, lparams)`
(`Env/Environment.lean:998`, `[P0-6]` WP #1):**
Zero leaks, exact preservation of `LkTwoZoneExtInv rt H LkPersistMap.empty ext`! -/
@[expose] def lkLevelCheckStructuralLiveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, l, lpsP, ()) m Q _ =>
    rt ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (uE : LkLevel) (lps : List LkName) (ext : AllocMap) (F : Mem 64 → Prop),
      UnivTcCicRuntimeWpBase.LkHeapMpzBounded H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      LiveLevelIn H l uE ∧ LiveLpsIn H lpsP lps ∧
      LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (undef : BitVec 64) (m' : Mem 64),
        (undef = 0#64 → LkLevelParamsIn lps uE) →
        (undef ≠ 0#64 → undef = 2#64 ∨ undef = 4#64 ∨ undef = 6#64 ∨
          isTaggedScalar undef = true ∨ LkLiveObjAt H undef) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
        Q (undef, ()) m'

/-- Compiled FrameCalc WP for `lk_level_check_structural.body` (`Env/Environment.lean:998`,
`[P0-6]` WP #1) over ANY live level DAG and `LkTwoZoneExtInv rt H LkPersistMap.empty ext`! -/
theorem lk_level_check_structural_live_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γ.Has "lk_hmap_init" lkHmapInitSpec)
    (hDestroy : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hWithVis : Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisLiveSpec) :
    ∀ xs m Q X, lkLevelCheckStructuralLiveSpec xs m Q X →
      Func.wp Γ lk_level_check_structural.body xs m Q X := by
  dsimp [lk_level_check_structural]
  rintro ⟨rt, pool, l, lpsP, ⟨⟩⟩ m Q X
    ⟨hrt0, H, uE, lps, ext, F, hmpz, hcs, huE, hlps, hExtFr, hm, hQ⟩
  unfold Func.wp lk_level_check_structural_body
  by_cases hl1 : l = 1#64
  · subst hl1
    have hu0 : uE = .zero := by
      cases uE with
      | zero => rfl
      | succ _ | param _ | mvar _ =>
        rcases huE with ⟨_, hc, _⟩; exact absurd hc.2.1 (by decide)
      | max _ _ | imax _ _ =>
        rcases huE with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
    subst hu0
    have hret0 := hQ 0#64 m (fun _ => trivial) (fun h => absurd rfl h) hm
    clear hQ; sym => fsteps
  · have ⟨hl0, hlns⟩ : l ≠ 0#64 ∧ isTaggedScalar l = false := by
      cases uE with
      | zero => exact absurd huE hl1
      | succ _ | param _ | mvar _ => rcases huE with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
      | max _ _ | imax _ _ => rcases huE with ⟨_, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
    have hand0 := (isTaggedScalar_false_iff_and1_eq l).mp hlns
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_malloc_buf hm fun mraw m1 hres => ?_
      rcases hres with ⟨rfl, hm1⟩ |
        ⟨mCap, hmraw0, _, hm32, _, _, _, hmFit, hmExtNone, _, hm1⟩
      · have hret2 := hQ 2#64 m1 (fun h => by cases h) (fun _ => Or.inl rfl) hm1
        clear hQ; sym => fsteps
      · have hm32' : 32 ≤ mCap := by simpa using hm32
        have hsp : (region mraw 32 ⋆ region (mraw + 32#64) (mCap - 32) ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆ F)) m1 := by
          have h1 := sep_mono (P' := region mraw 32 ⋆ region (mraw + 32#64) (mCap - 32))
            (fun _ hr => by
              rw [← region_merge_eq (a := mraw) (n1 := 32) (n2 := mCap - 32) (n := mCap)
                (by omega) (by omega)] at hr; exact hr)
            (by fperm hm1 : (region mraw mCap ⋆
              (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆ F)) m1)
          fperm h1
        obtain ⟨mArr, mRest, hu1, hd1, hmReg, hmRest⟩ := sep_iff.mp (by fperm hsp :
          (region mraw 32 ⋆ (region (mraw + 32#64) (mCap - 32) ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆ F))) m1)
        obtain ⟨vs, hvLen, hmArr⟩ := region_to_array64 4 (by omega) hmReg
        rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> try (simp at hvLen)
        have hmVis : (lkHmapHdrMem mraw v0 v1 v2 v3 ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
             region (mraw + 32#64) (mCap - 32) ⋆ F)) m1 := by
          have h0 : (lkHmapHdrMem mraw v0 v1 v2 v3) mArr := by
            unfold lkHmapHdrMem
            simp only [array64, sep_emp, BitVec.add_assoc] at hmArr
            fperm hmArr
          have h1 := sep_iff.mpr ⟨mArr, mRest, hu1, hd1, h0, hmRest⟩; fperm h1
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, lkHmapInitSpec]
          refine ⟨v0, v1, v2, v3, _, hmVis, fun m2 hm2 => ?_⟩
          apply wp_call_of_spec; apply hWithVis
          dsimp only [vals, Arg.val, lkLevelCheckWithVisLiveSpec]
          have hExtFr1 : LkExtFramed (AllocMap.insert ext mraw mCap)
              (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
               lkSlot24BufFoot 0#64 0#64 [] 0 ⋆ (region (mraw + 32#64) (mCap - 32) ⋆ F)) := by
            refine lkExtFramed_insert (P := lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                lkSlot24BufFoot 0#64 0#64 [] 0)
              (fun _ hx => sep_mem_of_left hx (fun _ hy => by
                unfold lkHmapHdrMem at hy
                exact sep_mem_of_left hy (fun _ hz => sep_mem_of_left hz
                  (fun _ hw => sep_mem_of_left hw (fun _ => cell64_mem_base)))))
              (lkExtFramed_sep_right hExtFr)
          refine ⟨hrt0, hmraw0, H, uE, lps, AllocMap.insert ext mraw mCap,
            0#64, 0#64, 0#64, 0#64, [], 0,
            region (mraw + 32#64) (mCap - 32) ⋆ F, hmpz, hcs, huE, hlps, hExtFr1,
            rfl, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun h => absurd rfl h,
            by unfold lkSlot24BufFoot; simp only [↓reduceIte, sep_emp]; fperm hm2,
            fun res ext' visE' visCap' visLen' visTombs' visEs' visAC' m3
              hE0 hEne hRes0 hResNe hm3 => ?_⟩
          have hFinish : ∀ (m4 : Mem 64),
              (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
               lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
               region (mraw + 32#64) (mCap - 32) ⋆ F) m4 →
              wp Γ Q X (Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := [])
                (Arg.var rt, Arg.var mraw, PUnit.unit) fun _ =>
                Expr.ret (rs := [i64]) (Arg.var res, PUnit.unit)) m4 := by
            intro m4 hm4
            have hreg4 : (region mraw mCap ⋆
                (LkTwoZoneExtInv rt H LkPersistMap.empty
                  (AllocMap.insert ext mraw mCap) ⋆ F)) m4 := by
              have hA : (array64 mraw [0#64, 0#64, 0#64, 0#64] ⋆
                  (region (mraw + 32#64) (mCap - 32) ⋆
                   LkTwoZoneExtInv rt H LkPersistMap.empty
                     (AllocMap.insert ext mraw mCap) ⋆ F)) m4 := by
                unfold lkHmapHdrMem at hm4
                simp only [array64, sep_emp, BitVec.add_assoc]
                fperm hm4
              have hR32 := sep_mono (P' := region mraw 32)
                (fun _ ha => array64_to_region (by decide) ha) hA
              have hMrg : ((region mraw 32 ⋆ region (mraw + 32#64) (mCap - 32)) ⋆
                  (LkTwoZoneExtInv rt H LkPersistMap.empty
                    (AllocMap.insert ext mraw mCap) ⋆ F)) m4 := by
                fperm hR32
              rw [region_merge_eq (a := mraw) (n1 := 32) (n2 := mCap - 32) (n := mCap)
                (by omega) (by omega)] at hMrg; exact hMrg
            have hEraseEq : AllocMap.erase (AllocMap.insert ext mraw mCap) mraw = ext := by
              funext q; by_cases hq : q = mraw
              · subst hq; simp [AllocMap.erase, hmExtNone]
              · simp [AllocMap.erase, AllocMap.insert, hq]
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
            refine lkTwoZoneExt_free_buf hmraw0 (by omega) (AllocMap.insert_self ext mraw mCap)
              (by rw [hEraseEq]; exact hExtFr) (by fperm hreg4) fun m5 hm5 => ?_
            rw [hEraseEq] at hm5
            have hret := hQ res m5 hRes0 hResNe hm5; clear hQ; sym => fsteps
          apply wp_call_of_spec; apply hDestroy; dsimp only [vals, Arg.val, lkHmapDestroySpec]
          by_cases hvE0 : visE' = 0#64
          · subst hvE0
            have hext'Eq : ext' = AllocMap.insert ext mraw mCap := by
              have h := hE0 rfl; simp only [↓reduceIte] at h; exact h
            subst hext'Eq
            have hm3a : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                (lkHmapHdrMem mraw 0#64 visCap' visLen' visTombs' ⋆
                 region (mraw + 32#64) (mCap - 32) ⋆ F)) m3 := by
              unfold lkSlot24BufFoot at hm3; simp only [↓reduceIte, sep_emp] at hm3; fperm hm3
            obtain ⟨regs3, live3, rm3, R3, hmMH3, _, hRep3, _⟩ := lkTwoZoneExt_unpack_mh hm3a
            rcases sep_pure_l.mp hm3a with ⟨_, hm3b⟩
            obtain ⟨w3, hmW3⟩ := lkZoneCore_unpack (by fperm hm3b :
              (LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert ext mraw mCap) 0 ⋆
                (LkPersistMem LkPersistMap.empty ⋆
                 lkHmapHdrMem mraw 0#64 visCap' visLen' visTombs' ⋆
                 region (mraw + 32#64) (mCap - 32) ⋆ F)) m3)
            refine ⟨w3.regs, w3.live, 0#64, visCap', visLen', visTombs',
              lkRtMetaMem rt w3.rm ⋆ lkDelStackMem w3.rm [] w3.dsRest w3.dsCapBytes ⋆
              lkHeapObjsMem H w3.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
              LkPersistMem LkPersistMap.empty ⋆ region (mraw + 32#64) (mCap - 32) ⋆ F, ?_⟩
            rw [ite_eq_left rfl]
            refine ⟨by dsimp only [LkZoneCoreData.mem] at hmW3; fperm hmW3, fun m4 hm4 => ?_⟩
            have hcore4 := lkZoneCore_pack (m := m4) w3
              (F := LkPersistMem LkPersistMap.empty ⋆
                lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                region (mraw + 32#64) (mCap - 32) ⋆ F)
              (by dsimp only [LkZoneCoreData.mem]; fperm hm4)
            have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                region (mraw + 32#64) (mCap - 32) ⋆ F) m4 := by
              have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0
                  (AllocMap.insert ext mraw mCap) 0 ⋆
                  LkPersistMem LkPersistMap.empty) ⋆
                  (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m4 := by fperm hcore4
              have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                  (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m4 :=
                sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
              fperm h1
            exact hFinish m4 hm4'
          · obtain ⟨hcNe, hExtVis, hExtErase, hEsLen', hCapLe', hACLe', hACFit'⟩ := hEne hvE0
            simp only [↓reduceIte] at hExtErase
            have hBufReg : ∀ mb, lkSlot24BufFoot visE' visCap' visEs' visAC' mb →
                region visE' visAC' mb := fun mb hmb => by
              unfold lkSlot24BufFoot at hmb; rw [ite_eq_right hvE0] at hmb
              have hA : ∀ (base : BitVec 64) (xs : List (BitVec 64 × BitVec 64 × BitVec 64))
                  (mx : Mem 64), xs.length * 24 ≤ 2 ^ 64 →
                  lkSlot24Array base xs mx → region base (xs.length * 24) mx := by
                intro base xs; induction xs generalizing base with
                | nil => intro mx _ hmx; simpa [lkSlot24Array, region_zero] using hmx
                | cons a tl ih =>
                  intro mx hlt hmx; unfold lkSlot24Array lkSlot24Cell at hmx
                  have h3 : (array64 base [a.1, a.2.1, a.2.2] ⋆
                      lkSlot24Array (base + 24#64) tl) mx := by
                    simp only [array64, sep_emp, BitVec.add_assoc]
                    fperm hmx
                  have hR24 := sep_mono (P' := region base 24)
                    (fun _ ha => array64_to_region (by simp) ha) h3
                  have hRtl := sep_mono_r (Q' := region (base + 24#64) (tl.length * 24))
                    (fun _ ht => ih (base + 24#64) _ (by simp at hlt; omega) ht) hR24
                  rw [region_merge_eq (a := base) (n1 := 24) (n2 := tl.length * 24)
                    (n := (a :: tl).length * 24) (by simp; omega) (by omega)] at hRtl
                  exact hRtl
              have h1 := sep_mono (P' := region visE' (visCap'.toNat * 24))
                (fun _ ha => hEsLen' ▸ hA visE' visEs' _ (by omega) ha) hmb
              rw [region_merge_eq (a := visE') (n1 := visCap'.toNat * 24)
                (n2 := visAC' - visCap'.toNat * 24) (n := visAC') (by omega) hACFit'] at h1
              exact h1
            have hm3Reg : (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆
                (region visE' visAC' ⋆ lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                 region (mraw + 32#64) (mCap - 32) ⋆ F)) m3 := by
              have h0 := sep_mono (P' := region visE' visAC') hBufReg
                (by fperm hm3 : (lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆
                  (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆
                   lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m3)
              fperm h0
            have hextEq : ext' = AllocMap.insert (AllocMap.insert ext mraw mCap) visE' visAC' := by
              funext q; by_cases hqv : q = visE'
              · subst hqv; simp [AllocMap.insert, hExtVis]
              · have h := congrFun hExtErase q; simp [AllocMap.erase, hqv] at h
                simp [AllocMap.insert, hqv, h]
            rw [hextEq] at hm3Reg
            rcases sep_pure_l.mp hm3Reg with ⟨_, hm3b⟩
            obtain ⟨w3, hmW3⟩ := lkZoneCore_unpack (by fperm hm3b :
              (LkZoneCoreInv rt H [] LkHeapMap.empty 0
                (AllocMap.insert (AllocMap.insert ext mraw mCap) visE' visAC') 0 ⋆
                (LkPersistMem LkPersistMap.empty ⋆ region visE' visAC' ⋆
                 lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                 region (mraw + 32#64) (mCap - 32) ⋆ F)) m3)
            have hACPos : 0 < visAC' := by
              have : 0 < visCap'.toNat :=
                Nat.pos_of_ne_zero fun h0 => hcNe (BitVec.eq_of_toNat_eq h0)
              omega
            have hdisjVis := lkZoneCore_disjoint_of_region (p := visE') (cap := visAC')
              (F := LkPersistMem LkPersistMap.empty ⋆
                lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                region (mraw + 32#64) (mCap - 32) ⋆ F) w3 hACPos (by fperm hmW3)
            have hliveVis : w3.live visE' = some visAC' :=
              w3.extra visE' visAC' (AllocMap.insert_self _ _ _)
            refine ⟨w3.regs, w3.live, visE', visCap', visLen', visTombs',
              lkRtMetaMem rt w3.rm ⋆ lkDelStackMem w3.rm [] w3.dsRest w3.dsCapBytes ⋆
              lkHeapObjsMem H w3.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
              LkPersistMem LkPersistMap.empty ⋆ region (mraw + 32#64) (mCap - 32) ⋆ F, ?_⟩
            rw [ite_eq_right hvE0]
            refine ⟨visAC', hliveVis, by dsimp only [LkZoneCoreData.mem] at hmW3; fperm hmW3,
              fun regs4 m4 _ hm4 => ?_⟩
            have hExtVisNone : (AllocMap.insert ext mraw mCap) visE' = none := by
              have hfr : LkExtFramed (AllocMap.insert ext mraw mCap)
                  ((lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                    region (mraw + 32#64) (mCap - 32)) ⋆ F) :=
                lkExtFramed_insert (P := lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                    region (mraw + 32#64) (mCap - 32))
                  (fun _ hx => sep_mem_of_left hx (fun _ hy => by
                    unfold lkHmapHdrMem at hy
                    exact sep_mem_of_left hy (fun _ hz => sep_mem_of_left hz
                      (fun _ hw => sep_mem_of_left hw (fun _ => cell64_mem_base)))))
                  hExtFr
              exact lkExtFramed_disj_region hACPos hfr (by fperm hmW3 :
                (region visE' visAC' ⋆ (w3.mem ⋆ LkPersistMem LkPersistMap.empty) ⋆
                  ((lkHmapHdrMem mraw visE' visCap' visLen' visTombs' ⋆
                    region (mraw + 32#64) (mCap - 32)) ⋆ F)) m3)
            have hcore4 := lkZoneCore_erase_extra (rm' := w3.rm)
              (extraLive' := AllocMap.insert ext mraw mCap)
              w3 w3.delLen w3.delLe w3.hMinCap w3.liveObjs ⟨rfl, rfl⟩
              (fun q c hqc => by
                have hne : q ≠ visE' := fun h => by subst h; rw [hExtVisNone] at hqc; cases hqc
                exact ⟨hne, w3.extra q c (by rw [AllocMap.insert_ne _ hne]; exact hqc)⟩)
              hdisjVis (by fperm hm4)
            have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                region (mraw + 32#64) (mCap - 32) ⋆ F) m4 := by
              have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0
                  (AllocMap.insert ext mraw mCap) 0 ⋆
                  LkPersistMem LkPersistMap.empty) ⋆
                  (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m4 := by fperm hcore4
              have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext mraw mCap) ⋆
                  (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                   region (mraw + 32#64) (mCap - 32) ⋆ F)) m4 :=
                sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
              fperm h1
            exact hFinish m4 hm4'


/-- `LkTwoZoneExtInv`-aware wrapper around `lkHmapInsertSemSpec`: updates `vis`'s buffer inside
`ext` (`lkHmapExt visE visAC extBase ↦ lkHmapExt visE' visAC' extBase`) while keeping `H`,
`extBase`, and frame `R` 100% untouched! -/
theorem lkTwoZoneExt_hmap_insert_step {rt vis key val : BitVec 64} {H : LkHeapMap}
    {extBase : AllocMap} {Sem : BitVec 64 → BitVec 64 → Prop}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {visAC : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hExtBaseNone : visE ≠ 0#64 → extBase visE = none)
    (hVisWf : (visE = 0#64 ↔ visCap = 0#64) ∧ (visE = 0#64 → visLen = 0#64) ∧
      (visE ≠ 0#64 → visEs.length = visCap.toNat ∧ visCap.toNat ≤ 0x08000000 ∧
        visLen.toNat ≤ visCap.toNat ∧ lkHmapCountUsed visEs ≤ visLen.toNat ∧
        visCap.toNat * 24 ≤ visAC ∧ visAC ≤ 2 ^ 64 ∧
        (∀ e ∈ visEs, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
        ∀ e ∈ visEs, e.2.2 = 1#64 → Sem e.1 e.2.1))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE visAC extBase) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
      lkSlot24BufFoot visE visCap visEs visAC ⋆ R) m)
    (hQ : ∀ ok visE' visCap' visLen' visEs' visAC' m',
      (visE' ≠ 0#64 → extBase visE' = none) →
      ((visE' = 0#64 ↔ visCap' = 0#64) ∧ (visE' = 0#64 → visLen' = 0#64) ∧
        (visE' ≠ 0#64 → visEs'.length = visCap'.toNat ∧ visCap'.toNat ≤ 0x08000000 ∧
          visLen'.toNat ≤ visCap'.toNat ∧ lkHmapCountUsed visEs' ≤ visLen'.toNat ∧
          visCap'.toNat * 24 ≤ visAC' ∧ visAC' ≤ 2 ^ 64 ∧
          (∀ e ∈ visEs', e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
          ∀ e ∈ visEs', e.2.2 = 1#64 → (e.1 = key ∧ e.2.1 = val) ∨ Sem e.1 e.2.1)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE' visAC' extBase) ⋆
        lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
        lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R) m' →
      Q (ok, ()) m') :
    lkHmapInsertSemSpec (rt, vis, key, val, ()) m Q X := by
  rcases sep_pure_l.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE visAC extBase) ⋆
      (lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
       lkSlot24BufFoot visE visCap visEs visAC ⋆ R)) m) with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 (lkHmapExt visE visAC extBase) 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
       lkSlot24BufFoot visE visCap visEs visAC ⋆ R)) m)
  have hliveVis : visE ≠ 0#64 → w.live visE = some visAC := fun hne =>
    w.extra visE visAC (by unfold lkHmapExt; rw [ite_eq_right hne, AllocMap.insert_self])
  have hwfH : LkHmapStateWf w.live Sem visE visCap visLen 0#64 visEs visAC :=
    ⟨rfl, hVisWf.1, hVisWf.2.1, fun hne =>
      let ⟨a, b, c, d, e, f, h01, hs⟩ := hVisWf.2.2 hne
      ⟨a, b, c, d, e, f, hliveVis hne, h01, hs⟩⟩
  let Rest : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ R
  refine ⟨w.regs, w.live, Sem, visE, visCap, visLen, 0#64, visEs, visAC, Rest, hwfH,
    by dsimp only [LkZoneCoreData.mem] at hmW; dsimp only [Rest]; fperm hmW,
    fun ok m' ⟨regs', live', visE', visCap', visLen', tombs', visEs', visAC',
      _, hliveRel, hwf', hm'⟩ => ?_⟩
  rcases hwf' with ⟨rfl, hec', hz', hnz'⟩
  have hVisWf' : (visE' = 0#64 ↔ visCap' = 0#64) ∧ (visE' = 0#64 → visLen' = 0#64) ∧
      (visE' ≠ 0#64 → visEs'.length = visCap'.toNat ∧ visCap'.toNat ≤ 0x08000000 ∧
        visLen'.toNat ≤ visCap'.toNat ∧ lkHmapCountUsed visEs' ≤ visLen'.toNat ∧
        visCap'.toNat * 24 ≤ visAC' ∧ visAC' ≤ 2 ^ 64 ∧
        (∀ e ∈ visEs', e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
        ∀ e ∈ visEs', e.2.2 = 1#64 → (e.1 = key ∧ e.2.1 = val) ∨ Sem e.1 e.2.1) :=
    ⟨hec', hz', fun hne =>
      let ⟨a, b, c, d, e, f, _, h01, hs⟩ := hnz' hne; ⟨a, b, c, d, e, f, h01, hs⟩⟩
  rcases hliveRel with ⟨hEvEq, hLvEq, hAcEq⟩ | ⟨hvE'Ne, hliveNone', rfl⟩
  · subst hEvEq; subst hLvEq; subst hAcEq
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 (lkHmapExt visE' visAC' extBase) 0 :=
      { w with regs := regs' }
    have hcore := lkZoneCore_pack (m := m') w'
      (F := LkPersistMem LkPersistMap.empty ⋆ lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
        lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R)
      (by dsimp only [LkZoneCoreData.mem, w', Rest] at hm' ⊢; fperm hm')
    exact hQ ok visE' visCap' visLen' visEs' visAC' m' hExtBaseNone hVisWf' (by
      have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 (lkHmapExt visE' visAC' extBase) 0 ⋆
          LkPersistMem LkPersistMap.empty) ⋆
          (lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
           lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R)) m' := by fperm hcore
      have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE' visAC' extBase) ⋆
          (lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
           lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R)) m' :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
      fperm h1)
  · have hExtBaseNone' : visE' ≠ 0#64 → extBase visE' = none := fun _ => by
      cases h : extBase visE' with
      | none => rfl
      | some c =>
        have h1 : lkHmapExt visE visAC extBase visE' = some c := by
          unfold lkHmapExt; split
          · exact h
          · rename_i hne0
            have hneV : visE' ≠ visE := fun heq => by
              subst heq; rw [hliveVis hne0] at hliveNone'; cases hliveNone'
            rw [AllocMap.insert_ne _ hneV]; exact h
        rw [w.extra visE' c h1] at hliveNone'; cases hliveNone'
    have hOldDisj : visE ≠ 0#64 →
        visE ∉ w.addrs ∧ visE ∉ ([] : List (BitVec 64)) ∧
        (0 < w.rm.delCap → visE ≠ w.rm.delStack) ∧
        ∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
          o.pay.mpzBuf? = some (visE, lc) → False := fun hne0 => by
      have ⟨hlen0, hcapLe0, _, _, hle0, hfit0, _, _⟩ := hVisWf.2.2 hne0
      have hcNe0 : visCap ≠ 0#64 := fun h => hne0 (hVisWf.1.mpr h)
      have hACPos0 : 0 < visAC := by
        have : 0 < visCap.toNat := Nat.pos_of_ne_zero fun h => hcNe0 (BitVec.eq_of_toNat_eq h)
        omega
      have hmReg0 : (region visE visAC ⋆ (w.mem ⋆ LkPersistMem LkPersistMap.empty ⋆
          lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ R)) m := by
        have h0 := sep_mono (P' := region visE visAC)
          (fun _ hb => lkSlot24BufFoot_to_region hne0 hlen0 hcapLe0 hle0 hfit0 hb)
          (by fperm hmW : (lkSlot24BufFoot visE visCap visEs visAC ⋆
            (w.mem ⋆ LkPersistMem LkPersistMap.empty ⋆
             lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ R)) m)
        exact h0
      exact lkZoneCore_disjoint_of_region (p := visE) (cap := visAC)
        (F := LkPersistMem LkPersistMap.empty ⋆ lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ R)
        w hACPos0 (by fperm hmReg0)
    have hNewDisj : visE' ∉ w.addrs ∧ (0 < w.rm.delCap → visE' ≠ w.rm.delStack) ∧
        ∀ q o lc, H q = some o → o.pay.mpzBuf? = some (visE', lc) → False := by
      refine ⟨fun h => ?_, fun hpos heq => ?_, fun q o lc hq hmb => ?_⟩
      · obtain ⟨o, ho⟩ := (w.domH visE').mpr h
        rw [(w.objWf visE' o (Or.inl ho)).2.2.2.2.1] at hliveNone'; cases hliveNone'
      · subst heq; rw [(w.capPos hpos).2.1] at hliveNone'; cases hliveNone'
      · rw [((w.objWf q o (Or.inl hq)).2.2.2.2.2.2 visE' lc hmb).2.2] at hliveNone'
        cases hliveNone'
    have hNewNeOld : visE ≠ 0#64 → visE' ≠ visE := fun hne0 heq => by
      subst heq; rw [hliveVis hne0] at hliveNone'; cases hliveNone'
    let liveNew : AllocMap :=
      if visE = 0#64 then AllocMap.insert w.live visE' visAC'
      else AllocMap.erase (AllocMap.insert w.live visE' visAC') visE
    have hliveNew_of_old : ∀ q c, q ≠ visE' → (visE ≠ 0#64 → q ≠ visE) →
        w.live q = some c → liveNew q = some c := fun q c h1 h2 hwq => by
      dsimp only [liveNew]; by_cases hv0 : visE = 0#64
      · rw [ite_eq_left hv0, AllocMap.insert_ne _ h1]; exact hwq
      · rw [ite_eq_right hv0, AllocMap.erase_ne _ (h2 hv0), AllocMap.insert_ne _ h1]; exact hwq
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 (lkHmapExt visE' visAC' extBase) 0 :=
      { w with
        regs := regs', live := liveNew,
        capPos := fun hpos =>
          let ⟨a, b, c, d, e⟩ := w.capPos hpos
          ⟨a, hliveNew_of_old _ _ (Ne.symm (hNewDisj.2.1 hpos))
            (fun hne0 => Ne.symm ((hOldDisj hne0).2.2.1 hpos)) b, c, d, e⟩,
        extra := fun q c hqc => by
          unfold lkHmapExt at hqc; rw [ite_eq_right hvE'Ne] at hqc
          by_cases hqv : q = visE'
          · subst hqv; rw [AllocMap.insert_self] at hqc; cases hqc
            dsimp only [liveNew]; by_cases hv0 : visE = 0#64
            · rw [ite_eq_left hv0, AllocMap.insert_self]
            · rw [ite_eq_right hv0, AllocMap.erase_ne _ (hNewNeOld hv0), AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hqv] at hqc
            have hqNeOld : visE ≠ 0#64 → q ≠ visE := fun hne0 heq => by
              subst heq; rw [hExtBaseNone hne0] at hqc; cases hqc
            have hOldLive : w.live q = some c := w.extra q c (by
              unfold lkHmapExt; by_cases hv0 : visE = 0#64
              · rw [ite_eq_left hv0]; exact hqc
              · rw [ite_eq_right hv0, AllocMap.insert_ne _ (hqNeOld hv0)]; exact hqc)
            exact hliveNew_of_old q c hqv hqNeOld hOldLive,
        objWf := fun q o hqo => by
          have hw := w.objWf q o hqo
          rcases hqo with hqH | hqQ
          · have hqMem : q ∈ w.addrs := (w.domH q).mp ⟨o, hqH⟩
            have hq1 : q ≠ visE' := fun h => hNewDisj.1 (h ▸ hqMem)
            have hq2 : visE ≠ 0#64 → q ≠ visE := fun hne0 h => (hOldDisj hne0).1 (h ▸ hqMem)
            refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
              hliveNew_of_old q o.cap hq1 hq2 hw.2.2.2.2.1, hw.2.2.2.2.2.1, fun d l hdl => ?_⟩
            have ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d l hdl
            exact ⟨a, b, hliveNew_of_old d l (fun h => hNewDisj.2.2 q o l hqH (h ▸ hdl))
              (fun hne0 h => (hOldDisj hne0).2.2.2 q o l (Or.inl hqH) (h ▸ hdl)) hl⟩
          · exact False.elim (by cases hqQ)
        liveDom := fun q => by
          by_cases hqv : q = visE'
          · subst hqv; unfold lkHmapExt; rw [ite_eq_right hvE'Ne]
            dsimp only [liveNew]
            by_cases hv0 : visE = 0#64
            · rw [ite_eq_left hv0]; simp [AllocMap.insert_self]
            · rw [ite_eq_right hv0, AllocMap.erase_ne _ (hNewNeOld hv0)]
              simp [AllocMap.insert_self]
          · by_cases hv0 : visE = 0#64
            · dsimp only [liveNew]; rw [ite_eq_left hv0, AllocMap.insert_ne _ hqv, w.liveDom q]
              have hExtEq : lkHmapExt visE visAC extBase q = lkHmapExt visE' visAC' extBase q := by
                unfold lkHmapExt; rw [ite_eq_left hv0, ite_eq_right hvE'Ne]
                rw [AllocMap.insert_ne _ hqv]
              rw [hExtEq]
            · by_cases hqo : q = visE
              · subst hqo; dsimp only [liveNew]; rw [ite_eq_right hv0, AllocMap.erase_self]
                have hExtNone' : lkHmapExt visE' visAC' extBase q = none := by
                  unfold lkHmapExt
                  rw [ite_eq_right hvE'Ne, AllocMap.insert_ne _ hqv, hExtBaseNone hv0]
                rw [hExtNone']
                have hd := hOldDisj hv0
                simp only [reduceCtorEq, exists_false, List.not_mem_nil, false_or, false_iff,
                  not_or, not_and, not_exists]
                exact ⟨hd.1, hd.2.2.1, fun r o lc hro hmb => hd.2.2.2 r o lc hro hmb⟩
              · dsimp only [liveNew]
                rw [ite_eq_right hv0, AllocMap.erase_ne _ hqo, AllocMap.insert_ne _ hqv]
                rw [w.liveDom q]
                have hExtEq : lkHmapExt visE visAC extBase q =
                    lkHmapExt visE' visAC' extBase q := by
                  unfold lkHmapExt
                  rw [ite_eq_right hv0, ite_eq_right hvE'Ne, AllocMap.insert_ne _ hqo,
                    AllocMap.insert_ne _ hqv]
                rw [hExtEq] }
    have hcore := lkZoneCore_pack (m := m') w'
      (F := LkPersistMem LkPersistMap.empty ⋆ lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
        lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R)
      (by dsimp only [LkZoneCoreData.mem, w', liveNew, Rest] at hm' ⊢; fperm hm')
    exact hQ ok visE' visCap' visLen' visEs' visAC' m' hExtBaseNone' hVisWf' (by
      have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 (lkHmapExt visE' visAC' extBase) 0 ⋆
          LkPersistMem LkPersistMap.empty) ⋆
          (lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
           lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R)) m' := by fperm hcore
      have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE' visAC' extBase) ⋆
          (lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
           lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R)) m' :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
      fperm h1)

/-- `LkTwoZoneExtInv`-aware wrapper around `c0MheapReallocSpec` for growing a tracked non-null
scratch buffer `p` (`ext = AllocMap.insert extRest p oldCap`) to `newSz ≠ 0#64`. -/
theorem lkTwoZoneExt_realloc_buf {rt p newSz : BitVec 64} {oldCap : Nat} {bs : List UInt8}
    {H : LkHeapMap} {extRest : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hp0 : p ≠ 0#64) (hnsz0 : newSz ≠ 0#64) (hcapPos : 0 < oldCap)
    (hbsLen : bs.length = oldCap) (hextNone : extRest p = none)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p oldCap) ⋆
      bytes p bs ⋆ F) m)
    (hQ : ∀ np m',
      ((np = 0#64 ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p oldCap) ⋆
          bytes p bs ⋆ F) m') ∨
       (∃ newCap bs', np ≠ 0#64 ∧ newSz.toNat ≤ newCap ∧ 16 ≤ newCap ∧
         newCap % 16 = 0 ∧ np.toNat + newCap < 2 ^ 64 ∧ extRest np = none ∧
         bs'.length = newCap ∧
         bs'.take (min oldCap newSz.toNat) = bs.take (min oldCap newSz.toNat) ∧
         (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest np newCap) ⋆
           bytes np bs' ⋆ F) m')) →
      Q (np, ()) m') :
    c0MheapReallocSpec (rt, p, newSz, ()) m Q X := by
  dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hp0]
  rcases sep_pure_l.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p oldCap) ⋆
      (bytes p bs ⋆ F)) m) with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert extRest p oldCap) 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ bytes p bs ⋆ F)) m)
  have hliveP : w.live p = some oldCap := w.extra p oldCap (AllocMap.insert_self _ _ _)
  have hregP : (region p oldCap ⋆ (w.mem ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m := by
    have h0 := sep_mono (P' := region p oldCap)
      (fun _ hb => hbsLen ▸ bytes_to_region hb)
      (by fperm hmW : (bytes p bs ⋆ (w.mem ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m)
    exact h0
  have hOldDisj := lkZoneCore_disjoint_of_region (p := p) (cap := oldCap)
    (F := LkPersistMem LkPersistMap.empty ⋆ F) w hcapPos (by fperm hregP)
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F, oldCap, bs, hliveP, hbsLen,
    by dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW, ?_⟩
  rw [ite_eq_right hnsz0]
  intro np m' hres
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', newCap, bs', _, hnp0, _, hnszLe, _, h16, hcapAl, hfit, hnpNone, hbs'Len, htake, hm'⟩
  · have hcore := lkZoneCore_pack (m := m') w
      (F := LkPersistMem LkPersistMap.empty ⋆ bytes p bs ⋆ F)
      (by dsimp only [LkZoneCoreData.mem]; fperm hm')
    exact hQ 0#64 m' (Or.inl ⟨rfl, by
      have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert extRest p oldCap) 0 ⋆
          LkPersistMem LkPersistMap.empty) ⋆ (bytes p bs ⋆ F)) m' := by fperm hcore
      have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p oldCap) ⋆
          (bytes p bs ⋆ F)) m' := sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
      fperm h1⟩)
  · have hExtRestNone : extRest np = none := by
      cases h : extRest np with
      | none => rfl
      | some c =>
        have hne : np ≠ p := fun heq => by subst heq; rw [hextNone] at h; cases h
        have hl := w.extra np c (by rw [AllocMap.insert_ne _ hne]; exact h)
        rw [AllocMap.erase_ne _ hne, hl] at hnpNone; cases hnpNone
    have hNewDisj : np ∉ w.addrs ∧ (0 < w.rm.delCap → np ≠ w.rm.delStack) ∧
        ∀ q o lc, H q = some o → o.pay.mpzBuf? = some (np, lc) → False := by
      refine ⟨fun h => ?_, fun hpos heq => ?_, fun q o lc hq hmb => ?_⟩
      · have hne : np ≠ p := fun heq => hOldDisj.1 (heq ▸ h)
        obtain ⟨o, ho⟩ := (w.domH np).mpr h
        rw [AllocMap.erase_ne _ hne, (w.objWf np o (Or.inl ho)).2.2.2.2.1] at hnpNone
        cases hnpNone
      · subst heq
        have hne : w.rm.delStack ≠ p := Ne.symm (hOldDisj.2.2.1 hpos)
        rw [AllocMap.erase_ne _ hne, (w.capPos hpos).2.1] at hnpNone; cases hnpNone
      · have hne : np ≠ p := fun heq => hOldDisj.2.2.2 q o lc (Or.inl hq) (heq ▸ hmb)
        rw [AllocMap.erase_ne _ hne, ((w.objWf q o (Or.inl hq)).2.2.2.2.2.2 np lc hmb).2.2]
          at hnpNone
        cases hnpNone
    let liveNew := AllocMap.insert (AllocMap.erase w.live p) np newCap
    have hliveNew_of_old : ∀ q c, q ≠ np → q ≠ p → w.live q = some c → liveNew q = some c :=
      fun q c h1 h2 hwq => by
        dsimp only [liveNew]; rw [AllocMap.insert_ne _ h1, AllocMap.erase_ne _ h2]; exact hwq
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 (AllocMap.insert extRest np newCap) 0 :=
      { w with
        regs := regs', live := liveNew,
        capPos := fun hpos =>
          let ⟨a, b, c, d, e⟩ := w.capPos hpos
          ⟨a, hliveNew_of_old _ _ (Ne.symm (hNewDisj.2.1 hpos)) (Ne.symm (hOldDisj.2.2.1 hpos)) b,
            c, d, e⟩,
        extra := fun q c hqc => by
          by_cases hqn : q = np
          · subst hqn; rw [AllocMap.insert_self] at hqc; cases hqc
            exact AllocMap.insert_self _ _ _
          · rw [AllocMap.insert_ne _ hqn] at hqc
            have hqp : q ≠ p := fun heq => by subst heq; rw [hextNone] at hqc; cases hqc
            exact hliveNew_of_old q c hqn hqp
              (w.extra q c (by rw [AllocMap.insert_ne _ hqp]; exact hqc)),
        objWf := fun q o hqo => by
          have hw := w.objWf q o hqo
          rcases hqo with hqH | hqQ
          · have hqMem := (w.domH q).mp ⟨o, hqH⟩
            refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
              hliveNew_of_old q o.cap (fun h => hNewDisj.1 (h ▸ hqMem))
                (fun h => hOldDisj.1 (h ▸ hqMem)) hw.2.2.2.2.1, hw.2.2.2.2.2.1, fun d l hdl => ?_⟩
            have ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d l hdl
            exact ⟨a, b, hliveNew_of_old d l (fun h => hNewDisj.2.2 q o l hqH (h ▸ hdl))
              (fun h => hOldDisj.2.2.2 q o l (Or.inl hqH) (h ▸ hdl)) hl⟩
          · exact False.elim (by cases hqQ)
        liveDom := fun q => by
          by_cases hqn : q = np
          · subst hqn; simp [liveNew, AllocMap.insert_self]
          · by_cases hqp : q = p
            · subst hqp; simp only [liveNew, AllocMap.insert_ne _ hqn, AllocMap.erase_self,
                hextNone, reduceCtorEq, exists_false, List.not_mem_nil, false_or, false_iff,
                not_or, not_and, not_exists]
              exact ⟨hOldDisj.1, hOldDisj.2.2.1,
                fun r o lc hro hmb => hOldDisj.2.2.2 r o lc hro hmb⟩
            · dsimp only [liveNew]
              rw [AllocMap.insert_ne _ hqn, AllocMap.erase_ne _ hqp, w.liveDom q,
                AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqp] }
    have hcore := lkZoneCore_pack (m := m') w'
      (F := LkPersistMem LkPersistMap.empty ⋆ bytes np bs' ⋆ F)
      (by dsimp only [LkZoneCoreData.mem, w', liveNew] at hm' ⊢; fperm hm')
    exact hQ np m' (Or.inr ⟨newCap, bs', hnp0, hnszLe, h16, hcapAl, hfit, hExtRestNone,
      hbs'Len, htake, by
        have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert extRest np newCap) 0 ⋆
            LkPersistMem LkPersistMap.empty) ⋆ (bytes np bs' ⋆ F)) m' := by fperm hcore
        have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest np newCap) ⋆
            (bytes np bs' ⋆ F)) m' := sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
        fperm h1⟩)

/-! ## 2. General DAG `lk_level_check_with_vis` Compiled FrameCalc WP -/

@[expose] def lkStkMeasure : List (BitVec 64 × LkLevel × Bool) → Nat
  | [] => 0
  | (_, u, post) :: rest => (if post then 1 else 3 * lkLevelTreeSize u + 1) + lkStkMeasure rest

theorem lkStkMeasure_append (a b : List (BitVec 64 × LkLevel × Bool)) :
    lkStkMeasure (a ++ b) = lkStkMeasure a + lkStkMeasure b := by
  induction a with
  | nil => simp [lkStkMeasure]
  | cons x xs ih => simp [lkStkMeasure, ih, Nat.add_assoc]

@[expose] def lkStkWordsOk (fs : List (BitVec 64 × LkLevel × Bool))
    (ws : List (BitVec 64)) : Prop :=
  ∃ hle : 2 * fs.length ≤ ws.length,
    ∀ i (hi : i < fs.length),
      ws[2 * i]'(by omega) = (fs[i]'hi).1 ∧
      ws[2 * i + 1]'(by omega) = if (fs[i]'hi).2.2 then 1#64 else 0#64

theorem lkStkWordsOk_push {fs : List (BitVec 64 × LkLevel × Bool)} {ws : List (BitVec 64)}
    {p : BitVec 64} {u : LkLevel} {post : Bool}
    (hok : lkStkWordsOk fs ws) (hcap : 2 * (fs.length + 1) ≤ ws.length) :
    lkStkWordsOk (fs ++ [(p, u, post)])
      ((ws.set (2 * fs.length) p).set (2 * fs.length + 1) (if post then 1#64 else 0#64)) := by
  refine ⟨by simp; omega, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < fs.length
  · have h1 : 2 * fs.length + 1 ≠ 2 * i := by omega
    have h2 : 2 * fs.length ≠ 2 * i := by omega
    have h3 : 2 * fs.length + 1 ≠ 2 * i + 1 := by omega
    have h4 : 2 * fs.length ≠ 2 * i + 1 := by omega
    rw [List.getElem_set_ne h1, List.getElem_set_ne h2,
      List.getElem_set_ne h3, List.getElem_set_ne h4, List.getElem_append_left hlt]
    exact hok.2 i hlt
  · have hiEq : i = fs.length := by omega
    subst hiEq
    have hne : 2 * fs.length + 1 ≠ 2 * fs.length := by omega
    rw [List.getElem_set_ne hne, List.getElem_set_self, List.getElem_set_self]
    simp

theorem lkStkWordsOk_pop {fs : List (BitVec 64 × LkLevel × Bool)} {ws : List (BitVec 64)}
    {fr : BitVec 64 × LkLevel × Bool} (hok : lkStkWordsOk (fs ++ [fr]) ws) :
    2 * fs.length + 1 < ws.length ∧
    ws[2 * fs.length]'(by have := hok.1; simp at this; omega) = fr.1 ∧
    ws[2 * fs.length + 1]'(by have := hok.1; simp at this; omega) =
      (if fr.2.2 then 1#64 else 0#64) ∧
    lkStkWordsOk fs ws := by
  have hlen : 2 * (fs.length + 1) ≤ ws.length := by simpa using hok.1
  have htop := hok.2 fs.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] at htop
  refine ⟨by omega, htop.1, htop.2, by omega, fun i hi => ?_⟩
  have h := hok.2 i (by simp; omega)
  simpa [List.getElem_append_left hi] using h

theorem lkStkWordsOk_of_take {fs : List (BitVec 64 × LkLevel × Bool)}
    {ws ws' : List (BitVec 64)} {n : Nat}
    (hok : lkStkWordsOk fs ws) (hn : ws.length = n) (hle : n ≤ ws'.length)
    (htk : ws'.take n = ws) : lkStkWordsOk fs ws' := by
  have hfsLe : 2 * fs.length ≤ n := hn ▸ hok.1
  refine ⟨by omega, fun i hi => ?_⟩
  have h := hok.2 i hi
  have h1 : 2 * i < n := by have := hok.1; omega
  have h2 : 2 * i + 1 < n := by have := hok.1; omega
  have hw1 : ws'[2 * i]'(by omega) = ws[2 * i]'(by omega) := by
    have := congrArg (fun l => l[2 * i]?) htk
    rw [List.getElem?_take_of_lt h1, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
    exact this
  have hw2 : ws'[2 * i + 1]'(by omega) = ws[2 * i + 1]'(by omega) := by
    have := congrArg (fun l => l[2 * i + 1]?) htk
    rw [List.getElem?_take_of_lt h2, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
    exact this
  rw [hw1, hw2]; exact h

theorem array64_realloc_step {rt stk ncap : BitVec 64} {cap : BitVec 64}
    {sCap : Nat} {ws : List (BitVec 64)} {H : LkHeapMap} {extRest : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hstk0 : stk ≠ 0#64) (hcapPos : 0 < cap.toNat) (hcapLe : cap.toNat ≤ ncap.toNat)
    (hncapLe : ncap.toNat ≤ 0x01000000) (hwsLen : ws.length = 2 * cap.toNat)
    (hsCapLe : 16 * cap.toNat ≤ sCap) (hsCapFit : sCap ≤ 2 ^ 64)
    (hextNone : extRest stk = none)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      F) m)
    (hQ : ∀ np m',
      ((np = 0#64 ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆
          array64 stk ws ⋆
          region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆ F) m') ∨
       (∃ newCap ws', np ≠ 0#64 ∧ 16 * ncap.toNat ≤ newCap ∧ newCap ≤ 2 ^ 64 ∧
         extRest np = none ∧ ws'.length = 2 * ncap.toNat ∧ ws'.take (2 * cap.toNat) = ws ∧
         (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest np newCap) ⋆
           array64 np ws' ⋆
           region (np + BitVec.ofNat 64 (16 * ncap.toNat)) (newCap - 16 * ncap.toNat) ⋆
           F) m')) →
      Q (np, ()) m') :
    c0MheapReallocSpec (rt, stk, ncap <<< (4 : Nat), ()) m Q X := by
  have h16n : (ncap <<< (4 : Nat)).toNat = 16 * ncap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 4 = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hnsz0 : (ncap <<< (4 : Nat)) ≠ 0#64 := fun h => by
    have ht := congrArg BitVec.toNat h; rw [h16n] at ht
    change 16 * ncap.toNat = 0 at ht; omega
  have hBytesLen : (bytesOf (t := i64) ws).length = 16 * cap.toNat := by
    rw [bytesOf_i64_length, hwsLen]; omega
  obtain ⟨mReg, mRest0, hu0, hd0, hRegTail, hRest0⟩ := sep_iff.mp (by fperm hm :
    (region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆
       array64 stk ws ⋆ F)) m)
  rcases hRegTail with ⟨tailBs, htailLen, htailM⟩
  have hmComb : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆
      bytes stk (bytesOf (t := i64) ws ++ tailBs) ⋆ F) m := by
    have hA : (bytes stk (bytesOf (t := i64) ws) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆
         bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs ⋆ F)) m := by
      have h0 : (array64 stk ws ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆
           bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs ⋆ F)) m := by
        have htb : bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs mReg := htailM.symm
        have h' : (bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆
             array64 stk ws ⋆ F)) m :=
          sep_iff.mpr ⟨mReg, mRest0, hu0, hd0, htb, hRest0⟩
        fperm h'
      have h1 := sep_mono (P' := bytes stk (bytesOf (t := i64) ws))
        (fun _ ha => array64_to_bytes stk ws (by omega) _ ha) h0
      exact h1
    have hsp := bytes_append_split stk (bytesOf (t := i64) ws) tailBs (16 * cap.toNat)
      hBytesLen (by rw [List.length_append, hBytesLen, htailLen]; omega)
    have h2 : ((bytes stk (bytesOf (t := i64) ws) ⋆
        bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆ F)) m := by
      fperm hA
    rw [← hsp] at h2; fperm h2
  refine lkTwoZoneExt_realloc_buf hstk0 hnsz0 (by omega)
    (by rw [List.length_append, hBytesLen, htailLen]; omega) hextNone hmComb fun np m' hres => ?_
  rcases hres with ⟨rfl, hm'⟩ |
    ⟨newCap, bs', hnp0, hnszLe, _, _, hnpFit, hExtRestNone, hbs'Len, htake, hm'⟩
  · have hsp := bytes_append_split stk (bytesOf (t := i64) ws) tailBs (16 * cap.toNat)
      hBytesLen (by rw [List.length_append, hBytesLen, htailLen]; omega)
    have h1 : ((bytes stk (bytesOf (t := i64) ws) ⋆
        bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆ F)) m' := by
      rw [← hsp]; fperm hm'
    obtain ⟨wsBack, hwbLen, hwbBytes, hwbEq⟩ := bytes_to_array64 (p := stk) (k := 2 * cap.toNat)
      (bs := bytesOf (t := i64) ws) (by omega) (by rw [hBytesLen]; omega)
    have hwsEq : wsBack = ws := bytesOf_i64_inj (by omega) hwbBytes
    rw [hwsEq] at hwbEq; rw [hwbEq] at h1
    have h2 := sep_mono
      (P' := region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat))
      (fun _ hb => htailLen ▸ bytes_to_region hb)
      (by fperm h1 : (bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest stk sCap) ⋆
         array64 stk ws ⋆ F)) m')
    exact hQ 0#64 m' (Or.inl ⟨rfl, by fperm h2⟩)
  · rw [h16n] at hnszLe htake
    have hsp' := bytes_append_split np (bs'.take (16 * ncap.toNat)) (bs'.drop (16 * ncap.toNat))
      (16 * ncap.toNat) (by rw [List.length_take]; omega) (by rw [List.take_append_drop]; omega)
    rw [List.take_append_drop] at hsp'
    have hmSp : ((bytes np (bs'.take (16 * ncap.toNat)) ⋆
        bytes (np + BitVec.ofNat 64 (16 * ncap.toNat)) (bs'.drop (16 * ncap.toNat))) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest np newCap) ⋆ F)) m' := by
      rw [← hsp']; fperm hm'
    obtain ⟨ws', hws'Len, hws'Bytes, hws'Eq⟩ := bytes_to_array64 (p := np) (k := 2 * ncap.toNat)
      (bs := bs'.take (16 * ncap.toNat)) (by omega) (by rw [List.length_take]; omega)
    rw [hws'Eq] at hmSp
    have hTailReg := sep_mono
      (P' := region (np + BitVec.ofNat 64 (16 * ncap.toNat)) (newCap - 16 * ncap.toNat))
      (fun _ hb => by
        have hl : (bs'.drop (16 * ncap.toNat)).length = newCap - 16 * ncap.toNat := by
          rw [List.length_drop, hbs'Len]
        exact hl ▸ bytes_to_region hb)
      (by fperm hmSp : (bytes (np + BitVec.ofNat 64 (16 * ncap.toNat))
          (bs'.drop (16 * ncap.toNat)) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest np newCap) ⋆
         array64 np ws' ⋆ F)) m')
    have htakeWs : ws'.take (2 * cap.toNat) = ws := by
      have hbytesTake : ∀ (xs : List (BitVec 64)) (k : Nat),
          bytesOf (t := i64) (xs.take k) = (bytesOf (t := i64) xs).take (8 * k) := by
        intro xs; induction xs with
        | nil => intro k; simp [bytesOf]
        | cons x tl ih =>
          intro k; cases k with
          | zero => simp [bytesOf]
          | succ j =>
            simp only [List.take_succ_cons, bytesOf, show 8 * (j + 1) = 8 + 8 * j by omega]
            change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) (tl.take j) =
              (Int.toBytes 8 x.toInt ++ bytesOf (t := i64) tl).take (8 + 8 * j)
            rw [ih j, List.take_append, Int.toBytes_length, Nat.add_sub_cancel_left,
              List.take_of_length_le (l := Int.toBytes 8 x.toInt)
                (by rw [Int.toBytes_length]; omega)]
      apply bytesOf_i64_inj (by rw [List.length_take, hws'Len, hwsLen]; omega)
      rw [hbytesTake ws' (2 * cap.toNat), hws'Bytes, List.take_take,
        Nat.min_eq_left (by omega)]
      have hm1 := congrArg (List.take (16 * cap.toNat)) htake
      rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at hm1
      rw [show 8 * (2 * cap.toNat) = 16 * cap.toNat by omega, hm1,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact hQ np m' (Or.inr ⟨newCap, ws', hnp0, hnszLe, by omega, hExtRestNone, hws'Len, htakeWs,
      by fperm hTailReg⟩)

end

#assert_std3 LkHmapStateWf
#assert_std3 lkHmapInsertSemSpec
#assert_std3 lkHmapLookup_mem
#assert_std3 lk_hmap_insert_sem_wp
#assert_std3 lkLevelTreeSize
#assert_std3 LkVisLvlSem
#assert_std3 lkLevelCheckWithVisLiveSpec
#assert_std3 lkLevelCheckStructuralLiveSpec
#assert_std3 lk_level_check_structural_live_wp
#assert_std3 lkTwoZoneExt_hmap_insert_step
#assert_std3 lkTwoZoneExt_realloc_buf
#assert_std3 lkStkMeasure
#assert_std3 lkStkMeasure_append
#assert_std3 lkStkWordsOk
#assert_std3 lkStkWordsOk_push
#assert_std3 lkStkWordsOk_pop
#assert_std3 lkStkWordsOk_of_take
#assert_std3 array64_realloc_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
