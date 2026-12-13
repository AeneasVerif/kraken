/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Cells
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.ZeroTerm
import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import Lean.Elab.Command
meta import LeanQbe.T.Frontend.C0.RecordBytesElab

/-!
# Shared `WsState` `c0_record_bytes!` Layout, `FrameCalc` Prelude & Accessors
(`LratBytes.Proofs.Lib.WsAccessors`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 0. FrameCalc V2.9 Zero-Quotation Simp Sets & Tactic Recipes -/

scoped fc_simp_set! lbCond := [
  ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
  Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
  decide_true, decide_false, beq_self_eq_true, bne_self_eq_false
]

scoped fc_simp_set! lbNil := [
  List.length_nil, List.reverse_nil, List.nil_append,
  Nat.mul_zero, Nat.add_zero, Nat.zero_add, BitVec.add_zero, sep_emp
]

scoped fc_recipe! wpLetB := "apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]"
scoped fc_recipe! wpLetC := "apply wp_let_cast; dsimp only [OpCode.wp, Arg.val]"
scoped fc_recipe! wpLet := "rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]"
scoped fc_recipe! wpStore (hok) := "rw [wp_store]; dsimp only [Arg.val]; refine ⟨$hok, ?_⟩"
scoped fc_recipe! wpLoad (hld) := "rw [wp_load]; refine ⟨_, $hld, ?_⟩"
scoped fc_recipe! wpJump := "rw [wp_jump]; dsimp only [vals, Arg.val]"
scoped fc_recipe! wpRet := "rw [wp_ret]; dsimp only [vals, Arg.val]"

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

public theorem word8Array_wsState_eq_At (a : BitVec 64) (s : WsState) :
    word8Array a s.toWords = Eq (s.At a) := by
  rw [← array64_eq_word8Array]
  unfold WsState.toWords WsState.At WsState.toBytes
  simp only [array64_cons, array64_nil, sep_emp, cell64]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [List.length_append, Int.toBytes_length, BitVec.add_assoc]
  sep_perm

public theorem word8Array_hdrWords_eq_At (c : WorkCfg) (pcur cur : BitVec 64) :
    word8Array c.hdr (c.hdrWords pcur cur) = Eq ((c.toWsState pcur cur).At c.hdr) :=
  word8Array_wsState_eq_At c.hdr (c.toWsState pcur cur)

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

public theorem workState_collapse {B R : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ R) m) :
    (B ⋆ region c.hdr c.activeBytes ⋆ R) m := by
  have hcol : ∀ f, WorkState c poolUsed poolRem cur ptrs table PoolUsed f →
      region c.hdr c.activeBytes f := fun _ => WorkState.to_region
  sep_frame hm using [hcol]

public theorem workState_tableRel {B R : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ R) m) :
    TableRel c.mv c.cap ptrs table PoolUsed :=
  ((workState_sep (F := B ⋆ R)).mp (by fperm hm)).2.1

public theorem load_ws_pcur {F : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + 64) = some (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) :=
  loadl_hdr (pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)) (cur := cur) 8 (by decide)
    (by have hwm := (workState_sep.mp hm).2.2.2; framecalc using hwm) rfl

public theorem load_ws_cur {F : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + 72) = some cur :=
  loadl_hdr (pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)) (cur := cur) 9 (by decide)
    (by have hwm := (workState_sep.mp hm).2.2.2; framecalc using hwm) rfl

public theorem store_ws_cur
    {F c poolUsed poolRem cur cur' ptrs table PoolUsed m}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    storeOk m i64 (c.hdr + 72) ∧
      (WorkState c poolUsed poolRem cur' ptrs table PoolUsed ⋆ F)
        (storeMem m i64 (c.hdr + 72) cur') := by
  obtain ⟨hsum, htr, hpu, hwm⟩ := workState_sep.mp hm
  rw [show c.hdr + (72 : BitVec 64) = c.hdr + BitVec.ofNat 64 (8 * 9) from rfl]
  obtain ⟨hok, hm1⟩ := store_word8Array (m := m)
    (xs := c.hdrWords (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur)
    (i := 9) cur' (by rw [hdrWords_length]; decide) (by framecalc using hwm)
  have hset : (c.hdrWords (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur).set 9 cur' =
      c.hdrWords (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur' := rfl
  rw [hset] at hm1
  exact ⟨hok, workState_sep.mpr ⟨hsum, htr, hpu, by fperm hm1⟩⟩

public theorem ws_cb_lookup {B R : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < c.cap)
    (hm : (B ⋆ WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ R) m) :
    ∃ v, loadVal m i64 (c.cb + BitVec.ofNat 64 (8 * i)) = some v ∧
      ((v ≠ 0 → ∃ lits, table[i]? = some (some lits)) ∧ (v = 0 → table[i]? = some none)) := by
  obtain ⟨_, ⟨hplen, htlen, hrel⟩, _, hwm⟩ := (workState_sep (F := B ⋆ R)).mp (by fperm hm)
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
  obtain ⟨hsum, ⟨hplen, _, _⟩, hpu, hwm⟩ := (workState_sep (F := B ⋆ R)).mp (by fperm hm)
  obtain ⟨hok, hm1⟩ := store_word8Array (m := m) v (hplen ▸ hi) (R := _) (by framecalc using hwm)
  have hws' : (WorkState c poolUsed poolRem cur (ptrs.set i v) table' PoolUsed ⋆ (B ⋆ R))
      (storeMem m i64 (c.cb + BitVec.ofNat 64 (8 * i)) v) :=
    workState_sep.mpr ⟨hsum, htr', hpu, by fperm hm1⟩
  exact ⟨hok, by fperm hws'⟩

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

/-! ## 4. Shared O(1)-Term Byte-Cursor & Zero-Terminated Clause WP Steppers -/

public theorem wp_cursor_loadu8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {keof : Expr Val Cont rs} {kstep : Tup Val [i64] → Expr Val Cont rs}
    (hbase : base.toNat + bs.length < 2 ^ 64) (hi : i ≤ bs.length)
    (hm : (Eq (bs.At base) ⋆ R) m)
    (heof : i = bs.length → bs.drop i = [] → wp Γ Q X keof m)
    (hstep : ∀ hlt : i < bs.length, bs.drop i = bs[i] :: bs.drop (i + 1) →
      wp Γ Q X (kstep (BitVec.ofNat 64 bs[i].toNat, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i64)
          (.var (base + BitVec.ofNat 64 i), .var (base + BitVec.ofNat 64 bs.length), ()))
        fun p => .jnz (.var p.1) keof
          (.load i8 (.var (base + BitVec.ofNat 64 i)) fun b8 =>
            .let_ (Op.mk (.zext 8 64) (.var b8, ())) kstep)) m := by
  have hbs64 : bs.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbase
  sym =>
    fstep
    fstep
    · ftactic =>
        have heq := (cursor_eof_branch (base := base) hi hbs64 (fun h => h) (fun _ => True.intro)).1
          ‹_›
        exact heof heq (by simp only [heq, List.drop_length])
    · ftactic =>
        have hlt := (cursor_eof_branch (base := base) hi hbs64 (fun _ => True.intro) (fun h => h)).2
          ‹_›
        rw [wp_load]; refine ⟨_, loadu8_At hlt (Nat.le_of_lt hbs64) hm, ?_⟩
        sym =>
          fstep
          ftactic => rw [setWidth64_ofNat8]; exact hstep hlt (List.drop_eq_getElem_cons hlt)

public theorem wp_expectByte {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {i : Nat} (k : UInt8) (kv : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} {kmatch kmis : Expr Val Cont rs}
    (hkv : kv = BitVec.ofNat 64 k.toNat)
    (hbase : base.toNat + bs.length < 2 ^ 64) (hi : i ≤ bs.length)
    (hm : (Eq (bs.At base) ⋆ R) m)
    (heof : bs.drop i = [] → wp Γ Q X kmis m)
    (hmis : ∀ b rest, bs.drop i = b :: rest → b ≠ k → wp Γ Q X kmis m)
    (hmatch : i + 1 ≤ bs.length → bs.drop i = k :: bs.drop (i + 1) → wp Γ Q X kmatch m) :
    wp Γ Q X (tqbe {
      %eof:b = ceql ⟨.var (base + BitVec.ofNat 64 i)⟩,
        ⟨.var (base + BitVec.ofNat 64 bs.length)⟩
      jnz %eof, { ⟨kmis⟩ }, {
        %b8:i8 = load ⟨.var (base + BitVec.ofNat 64 i)⟩
        %b:l = zext %b8
        %ok:b = ceql %b, ⟨.imm kv⟩
        jnz %ok, { ⟨kmatch⟩ }, { ⟨kmis⟩ }
      }
    }) m := by
  subst hkv
  refine wp_cursor_loadu8 hbase hi hm (fun _ hnil => heof hnil) fun hlt hdrop => ?_
  sym =>
    fstep
    fstep
    · ftactic =>
        exact hmatch hlt (by rwa [bv64_u8_eq.mp ‹BitVec.ofNat 64 bs[i].toNat = _›] at hdrop)
    · ftactic => exact hmis bs[i] (bs.drop (i + 1)) hdrop (fun h => ‹_ ≠ _› (bv64_u8_eq.mpr h))

public theorem wp_zeroTerm_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {knz : BitVec 32 → Expr Val Cont rs} {kz : Expr Val Cont rs}
    (hi : i ≤ xs.length) (h32 : ∀ x ∈ xs, IsInt32 x) (hne0 : ∀ x ∈ xs, x ≠ 0)
    (hm : (ZeroTermInts p xs ⋆ R) m)
    (hnz : ∀ hlt : i < xs.length, wp Γ Q X (knz (xs[i].setWidth 32)) m)
    (hz : i = xs.length → wp Γ Q X kz m) :
    wp Γ Q X (tqbe {
      %lit32:w = load ⟨.var (p + BitVec.ofNat 64 (4 * i))⟩
      %lit_nz:b = cnew %lit32, 0
      jnz %lit_nz, { ⟨knz lit32⟩ }, { ⟨kz⟩ }
    }) m := by
  rw [wp_load]
  obtain ⟨v, hld, hbr⟩ := zeroTerm_jnz_step
    (T := fun w => wp Γ Q X (knz w) m) (E := fun _ => wp Γ Q X kz m)
    hi h32 hne0 hm hnz hz
  refine ⟨v, hld, ?_⟩
  sym =>
    fstep; fstep
    · ftactic => exact hbr.1 ‹_›
    · ftactic => exact hbr.2 ‹_›

/-! ## 5. Shared O(1)-Continuation Comparison+Branch & `WorkState` Field Steppers -/

public theorem wp_ceql_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {et ef : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X et m) (hf : a.val ≠ b.val → wp Γ Q X ef m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64) (a, b, ())) fun p => .jnz (.var p.1) et ef) m := by
  sym =>
    fstep; fstep
    · ftactic => exact ht ‹_›
    · ftactic => exact hf ‹_›

public theorem wp_cnel_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {et ef : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X et m) (hf : a.val = b.val → wp Γ Q X ef m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64) (a, b, ())) fun p => .jnz (.var p.1) et ef) m := by
  sym =>
    fstep; fstep
    · ftactic => exact ht ‹_›
    · ftactic => exact hf ‹_›

public theorem wp_cultl_nat_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {na nb : Nat} {et ef : Expr Val Cont rs}
    (ha : a.val = BitVec.ofNat 64 na) (hb : b.val = BitVec.ofNat 64 nb)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (ht : na < nb → wp Γ Q X et m) (hf : ¬ na < nb → wp Γ Q X ef m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64) (a, b, ())) fun p => .jnz (.var p.1) et ef) m := by
  sym =>
    fstep; fstep
    · ftactic =>
        have h := ‹a.val.toNat < b.val.toNat›
        rw [ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; exact ht (by wnf_omega)
    · ftactic =>
        have h := ‹¬ a.val.toNat < b.val.toNat›
        rw [ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; exact hf (by wnf_omega)

public theorem wp_culel_nat_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {na nb : Nat} {et ef : Expr Val Cont rs}
    (ha : a.val = BitVec.ofNat 64 na) (hb : b.val = BitVec.ofNat 64 nb)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (ht : na ≤ nb → wp Γ Q X et m) (hf : ¬ na ≤ nb → wp Γ Q X ef m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64) (a, b, ())) fun p => .jnz (.var p.1) et ef) m := by
  sym =>
    fstep; fstep
    · ftactic =>
        have h := ‹a.val.toNat ≤ b.val.toNat›
        rw [ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; exact ht (by wnf_omega)
    · ftactic =>
        have h := ‹¬ a.val.toNat ≤ b.val.toNat›
        rw [ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; exact hf (by wnf_omega)

public theorem wp_csltl_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {et ef : Expr Val Cont rs}
    (ht : a.val.slt b.val = true → wp Γ Q X et m) (hf : a.val.slt b.val = false → wp Γ Q X ef m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .slt i64) (a, b, ())) fun p => .jnz (.var p.1) et ef) m := by
  apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]; rw [wp_jnz]; exact ⟨ht, hf⟩

public theorem wp_ws_hdr_load {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : WorkCfg} {pcur cur off : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → BitVec 64 → Expr Val Cont rs}
    (i : Nat) (v : BitVec 64) (hi : i < 10) (hoff : off = BitVec.ofNat 64 (8 * i))
    (hv : (c.hdrWords pcur cur)[i]'(by rw [hdrWords_length]; exact hi) = v)
    (hm : (word8Array c.hdr (c.hdrWords pcur cur) ⋆ R) m)
    (hk : wp Γ Q X (k (c.hdr + off, ()) v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var c.hdr, .imm off, ()))
      fun p => .load i64 (.var p.1) fun x => k p x) m := by
  subst hv; apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]
  rw [wp_load]; exact ⟨_, loadl_hdr i hi hm (by rw [hoff]; rfl), hk⟩

public theorem bv_shl3_ofNat {i : Nat} (hi64 : i < 2 ^ 64) :
    BitVec.ofNat 64 i <<< (BitVec.toNat (3 : BitVec 64) % 64) = BitVec.ofNat 64 (8 * i) := by
  change BitVec.ofNat 64 i <<< (3 : Nat) = _
  rw [bv_shl_ofNat hi64 (by decide), Nat.shiftLeft_eq, Nat.mul_comm]

public theorem bv_and1_eq_zero_iff {u : Nat} (hu64 : u < 2 ^ 64) :
    (BitVec.ofNat 64 u &&& (1 : BitVec 64)) = 0 ↔ u % 2 = 0 := by
  rw [bv_and_one hu64, bv_eq_zero_iff (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

public theorem wp_idx8_load {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {i : Nat} {v : BitVec 64} {m : Mem 64}
    {k : Tup Val [i64] → BitVec 64 → Expr Val Cont rs} (hi64 : i < 2 ^ 64)
    (hld : loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some v)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (8 * i), ()) v) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (.var (BitVec.ofNat 64 i), .imm 3, ())) fun off =>
      .let_ (Op.mk (.add i64) (.var base, .var off.1, ())) fun slot =>
        .load i64 (.var slot.1) fun x => k slot x) m := by
  apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]; rw [bv_shl3_ofNat hi64]
  apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]
  rw [wp_load]; exact ⟨_, hld, hk⟩

public theorem wp_idx8_store {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {i : Nat} {v : Arg Val i64} {m : Mem 64}
    {k : Expr Val Cont rs} (hi64 : i < 2 ^ 64)
    (hok : storeOk m i64 (base + BitVec.ofNat 64 (8 * i)))
    (hk : wp Γ Q X k (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) v.val)) :
    wp Γ Q X (tqbe {
      %off:l = shl ⟨.var (BitVec.ofNat 64 i)⟩, 3
      %slot:l = add ⟨.var base⟩, %off
      store ⟨v⟩, %slot
      ⟨k⟩
    }) m := by
  apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]; rw [bv_shl3_ofNat hi64]
  apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]
  rw [wp_store]; exact ⟨hok, hk⟩

end LeanQbe.T.Examples.LratBytes
