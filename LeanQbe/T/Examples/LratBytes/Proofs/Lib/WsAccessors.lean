/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Cells
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import Lean.Elab.Command
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Shared `WsState` `c0_record_bytes!` Layout, `FrameCalc` Prelude & Accessors
(`LratBytes.Proofs.Lib.WsAccessors`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC

/-! ## 1. `c0_record_bytes!` for 80-Byte Workspace Header (`WsState`) -/

open Lean Elab Command LeanQbe.T.Frontend.C0 in
run_cmd
  withScope (fun sc => { sc with isPublic := true }) do
    elabC0RecordBytes (some ["WsState"]) "
typedef struct {
  u64 mv;
  u64 nc;
  u64 cap;
  u64 vb;
  u64 tb;
  u64 tlim;
  u64 cb;
  u64 plim;
  u64 pcur;
  u64 cur;
} WsState;
"

@[expose] public def WsState.toWords (s : WsState) : List (BitVec 64) :=
  [s.mv, s.nc, s.cap, s.vb, s.tb, s.tlim, s.cb, s.plim, s.pcur, s.cur]

@[expose] public def WorkCfg.toWsState (c : WorkCfg) (pcur cur : BitVec 64) : WsState :=
  ⟨BitVec.ofNat 64 c.mv, BitVec.ofNat 64 c.nc, BitVec.ofNat 64 c.cap,
   c.vb, c.tb, c.tlim, c.cb, c.plim, pcur, cur⟩

@[simp] public theorem toWsState_toWords (c : WorkCfg) (pcur cur : BitVec 64) :
    (c.toWsState pcur cur).toWords = c.hdrWords pcur cur := rfl

public theorem word8Array_wsState_eq_At (a : BitVec 64) (s : WsState) :
    word8Array a s.toWords = Eq (s.At a) := by
  rw [← array64_eq_word8Array]
  unfold WsState.toWords WsState.At WsState.toBytes
  simp only [array64_cons, array64_nil, sep_emp, cell64]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [List.length_append, Int.toBytes_length, sep_assoc, BitVec.add_assoc]
  rfl

public theorem word8Array_hdrWords_eq_At (c : WorkCfg) (pcur cur : BitVec 64) :
    word8Array c.hdr (c.hdrWords pcur cur) = Eq ((c.toWsState pcur cur).At c.hdr) :=
  word8Array_wsState_eq_At c.hdr (c.toWsState pcur cur)

@[scoped framecalc] public theorem fc_word8Array_eq_array64
    (a : BitVec 64) (xs : List (BitVec 64)) :
    word8Array a xs = array64 a xs :=
  (array64_eq_word8Array a xs).symm

/-! ## 2. Non-Legacy Loop & Branch Combinators (`FrameCalc.Std.Loop` Bridges) -/

public theorem wp_jnz_decide {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {e₁ e₂ : Expr Val Cont rs} (P : Prop) [Decidable P]
    (hc : c.val = decide P)
    (ht : P → wp Γ Q X e₁ m) (hf : ¬P → wp Γ Q X e₂ m) :
    wp Γ Q X (.jnz c e₁ e₂) m :=
  ⟨fun h => ht (of_decide_eq_true (hc ▸ h)), fun h => hf (of_decide_eq_false (hc ▸ h))⟩

public theorem wp_while_state {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ st m', Inv st m' → J (proj st) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (m' : Mem 64), Inv st m' →
      (∀ st' m'', μ st' < μ st → Inv st' m'' → J (proj st') m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_while_record_mem proj μ Inv hentry hbody

public theorem wp_while_state0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    {α : Type _} (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ (J : Cont []), (∀ st m', Inv st m' → J () m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []) (st : α) (m' : Mem 64), Inv st m' →
      (∀ st' m'', μ st' < μ st → Inv st' m'' → J () m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m') :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_while_record_mem (fun _ : α => ()) μ Inv hentry hbody

public theorem wp_while_state1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs}
    {α : Type _} (proj : α → Val t) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ (J : Cont [t]), (∀ st m', Inv st m' → J (proj st, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t]) (st : α) (m' : Mem 64), Inv st m' →
      (∀ st' m'', μ st' < μ st → Inv st' m'' → J (proj st', ()) m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st, ())) m') :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_while_record_mem (fun st => (proj st, ())) μ Inv hentry hbody

public theorem wp_while_state_pure {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Prop)
    (hentry : ∀ (J : Cont ts), (∀ st, Inv st → J (proj st) m) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α), Inv st →
      (∀ st', μ st' < μ st → Inv st' → J (proj st') m) →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_while_record_pure proj μ Inv hentry hbody

/-! ## 3. `WorkState` Separation, Header-Record Unpacking & Clause-Table Helpers -/

public theorem workState_at_sep {c : WorkCfg} {poolUsedInts poolRemInts : Nat} {cur : BitVec 64}
    {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed F : Mem 64 → Prop} {m : Mem 64} :
    (WorkState c poolUsedInts poolRemInts cur ptrs table PoolUsed ⋆ F) m ↔
      poolUsedInts + poolRemInts = c.poolInts ∧
      TableRel c.mv c.cap ptrs table PoolUsed ∧
      (∀ f, PoolUsed f → region c.pbase (4 * poolUsedInts) f) ∧
      ((Eq ((c.toWsState (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) cur).At c.hdr) ⋆
        byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
        region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
        region c.tb c.tRaw ⋆
        region c.tlim (c.tBytes - c.tRaw) ⋆
        array64 c.cb ptrs ⋆
        PoolUsed ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) (4 * poolRemInts)) ⋆ F) m := by
  rw [workState_sep, word8Array_hdrWords_eq_At, fc_word8Array_eq_array64]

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

public theorem store_ws_cur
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
  refine ⟨by simp [hplen], by simp [htlen], fun i hi => ?_⟩
  by_cases heq : i = did
  · subst heq; simp only [List.getElem_set_self]
  · simp only [List.getElem_set_ne (Ne.symm heq)]; exact hrel i hi

public theorem tableRel_set_some {mv cap : Nat} {ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed : Mem 64 → Prop}
    {id : Nat} {c_ptr : BitVec 64} {clits : List (BitVec 64)}
    (hc_ptr : c_ptr ≠ 0) (hclits : ∀ x ∈ clits, IsValidLit mv x)
    (hpool : ∃ R_c, PoolUsed = (ZeroTermInts c_ptr clits ⋆ R_c))
    (htr : TableRel mv cap ptrs table PoolUsed) :
    TableRel mv cap (ptrs.set id c_ptr) (table.set id (some clits)) PoolUsed := by
  obtain ⟨hplen, htlen, hrel⟩ := htr
  refine ⟨by simp [hplen], by simp [htlen], fun i hi => ?_⟩
  by_cases heq : i = id
  · subst heq; simp only [List.getElem_set_self]; exact ⟨hc_ptr, hclits, hpool⟩
  · simp only [List.getElem_set_ne (Ne.symm heq)]; exact hrel i hi

end LeanQbe.T.Examples.LratBytes
