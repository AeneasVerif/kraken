/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
meta import LeanQbe.T.Logic.ProofKit
import Kraken.Separation

/-!
# Shared `WorkState` Header & Clause-Table Accessors (`LratBytes.Proofs.Lib.WsAccessors`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.ProofKit
open LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC

public theorem workState_collapse {B R : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ R) m) :
    (B ⋆ region c.hdr c.activeBytes ⋆ R) m :=
  sep_mono2 (sep_mono2 (fun _ h => h) fun _ => WorkState.to_region) (fun _ h => h) m hm

public theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by framecalc using hm

public theorem sep_l_pull2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by framecalc using hm

public theorem sep_l_push2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by framecalc using hm

public theorem sep_swap_unemp {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ emp))) m) : (B ⋆ A ⋆ C) m := by framecalc using hm

public theorem workState_tableRel {B R : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ R) m) :
    TableRel c.mv c.cap ptrs table PoolUsed :=
  (workState_sep.mp (sep_l_pull2 hm)).2.1

public theorem workState_load_hdr {F : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64} (i : Nat) (hi : i < 10)
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + BitVec.ofNat 64 (8 * i)) =
      some ((c.hdrWords (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur)[i]'
        (by simpa [WorkCfg.hdrWords] using hi)) :=
  loadl_hdr i hi (by simpa only [sep_assoc] using (workState_sep.mp hm).2.2.2) rfl

@[scoped c0_load] public theorem c0_load_ws_8
    {F c poolUsed poolRem cur ptrs table PoolUsed m}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + 8) = some (BitVec.ofNat 64 c.nc) := workState_load_hdr 1 (by decide) hm

@[scoped c0_load] public theorem c0_load_ws_16
    {F c poolUsed poolRem cur ptrs table PoolUsed m}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + 16) = some (BitVec.ofNat 64 c.cap) := workState_load_hdr 2 (by decide) hm

@[scoped c0_load] public theorem c0_load_ws_48
    {F c poolUsed poolRem cur ptrs table PoolUsed m}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + 48) = some c.cb := workState_load_hdr 6 (by decide) hm

@[scoped c0_load] public theorem c0_load_ws_64
    {F c poolUsed poolRem cur ptrs table PoolUsed m}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + 64) = some (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) :=
  workState_load_hdr 8 (by decide) hm

@[scoped c0_load] public theorem c0_load_ws_72
    {F c poolUsed poolRem cur ptrs table PoolUsed m}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + 72) = some cur := workState_load_hdr 9 (by decide) hm

@[scoped c0_store] public theorem c0_store_ws_72
    {F c poolUsed poolRem cur cur' ptrs table PoolUsed m}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    storeOk m i64 (c.hdr + 72) ∧
      (WorkState c poolUsed poolRem cur' ptrs table PoolUsed ⋆ F)
        (storeMem m i64 (c.hdr + 72) cur') := by
  obtain ⟨hsum, htr, hpu, hwm⟩ := workState_sep.mp hm
  simp only [sep_assoc] at hwm
  rw [show c.hdr + (72 : BitVec 64) = c.hdr + BitVec.ofNat 64 (8 * 9) from rfl]
  obtain ⟨hok, hm1⟩ := store_word8Array (i := 9) cur' (by simp [WorkCfg.hdrWords]) hwm
  have hset : (c.hdrWords (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur).set 9 cur' =
      c.hdrWords (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur' := rfl
  rw [hset] at hm1
  exact ⟨hok, workState_sep.mpr ⟨hsum, htr, hpu, by simp only [sep_assoc]; exact hm1⟩⟩

public theorem ws_cb_lookup {B R : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < c.cap)
    (hm : (B ⋆ WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ R) m) :
    ∃ v, loadVal m i64 (c.cb + BitVec.ofNat 64 (8 * i)) = some v ∧
      ((v ≠ 0 → ∃ lits, table[i]? = some (some lits)) ∧ (v = 0 → table[i]? = some none)) := by
  obtain ⟨_, ⟨hplen, htlen, hrel⟩, _, hwm⟩ := workState_sep.mp (sep_l_pull2 hm)
  refine ⟨_, load_word8Array (hplen ▸ hi) (R := _) (by framecalc using hwm), ?_⟩
  have hri := hrel i hi
  have hget : table[i]? = some (table[i]'(htlen ▸ hi)) := List.getElem?_eq_getElem _
  cases hti : table[i]'(htlen ▸ hi) <;> rw [hti] at hri hget
  · exact ⟨fun h => absurd hri h, fun _ => hget⟩
  · exact ⟨fun _ => ⟨_, hget⟩, fun h => absurd h hri.1⟩

public theorem workState_store_cb {B R : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur v : BitVec 64} {ptrs : List (BitVec 64)} {table table' : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < c.cap)
    (htr' : TableRel c.mv c.cap (ptrs.set i v) table' PoolUsed)
    (hm : (B ⋆ WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ R) m) :
    storeOk m i64 (c.cb + BitVec.ofNat 64 (8 * i)) ∧
      (B ⋆ WorkState c poolUsed poolRem cur (ptrs.set i v) table' PoolUsed ⋆ R)
        (storeMem m i64 (c.cb + BitVec.ofNat 64 (8 * i)) v) := by
  obtain ⟨hsum, ⟨hplen, _, _⟩, hpu, hwm⟩ := workState_sep.mp (sep_l_pull2 hm)
  obtain ⟨hok, hm1⟩ := store_word8Array (m := m) v (hplen ▸ hi) (R := _) (by framecalc using hwm)
  exact ⟨hok, sep_l_push2 (workState_sep.mpr ⟨hsum, htr', hpu, by framecalc using hm1⟩)⟩

public theorem tableRel_set_none {mv cap : Nat} {ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed : Mem 64 → Prop} {did : Nat}
    (htr : TableRel mv cap ptrs table PoolUsed) :
    TableRel mv cap (ptrs.set did 0) (table.set did none) PoolUsed := by
  obtain ⟨hplen, htlen, hrel⟩ := htr
  refine ⟨by simp [hplen], by simp [htlen], fun i hi => ?_⟩; grind

public theorem tableRel_set_some {mv cap : Nat} {ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed : Mem 64 → Prop}
    {id : Nat} {c_ptr : BitVec 64} {clits : List (BitVec 64)}
    (hc_ptr : c_ptr ≠ 0) (hclits : ∀ x ∈ clits, IsValidLit mv x)
    (hpool : ∃ R_c, PoolUsed = (ZeroTermInts c_ptr clits ⋆ R_c))
    (htr : TableRel mv cap ptrs table PoolUsed) :
    TableRel mv cap (ptrs.set id c_ptr) (table.set id (some clits)) PoolUsed := by
  obtain ⟨hplen, htlen, hrel⟩ := htr
  refine ⟨by simp [hplen], by simp [htlen], fun i hi => ?_⟩; grind

end LeanQbe.T.Examples.LratBytes
