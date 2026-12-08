/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_new_binary_clause_impl`
(`Proofs.Clause.kissat_new_binary_clause_impl`)

Certifies `Src.Clause.kissat_new_binary_clause_impl` against both:
- `kissat_new_binary_clause_impl_wp_framed` (frame- and postcondition-branch-parameterized
  over arbitrary `ArrSet h addBinArrs vs ⋆ F hp h`), reused by `Proof.Clause.Shim`, and
- canonical small-footprint `Spec.Clause.addBinSpec` (`10` arrays).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Src.Clause

private theorem addBinArrs_lens_assignLvl {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h addBinArrs vs)
    {lit : BitVec 32} {flags' qprev' qnext' heap' pos' : List (BitVec 32)}
    {phases' : List (BitVec 8)}
    {unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64}
    (hfl : flags'.length = h.max_vars.toNat)
    (hqp : qprev'.length = h.max_vars.toNat) (hqn : qnext'.length = h.max_vars.toNat)
    (hhp : heap'.length = h.max_vars.toNat) (hps : pos'.length = h.max_vars.toNat)
    (hph : phases'.length = h.max_vars.toNat) :
    ArrLensOk (assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl') addBinArrs
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags', q_prev := qprev', q_next := qnext', heap := heap', pos := pos',
        level := vs.level.set (lit.toNat / 2) 0#32
        reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases' } := by
  intro a ha
  have hlen_a : (vs a).length =
      expectedArrLen (assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl') a := by
    simpa only [ArrLensOk,
      show expectedArrLen (assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl') a =
      expectedArrLen h a from by cases a <;> rfl] using hlen a ha
  cases a with
  | values => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | flags => exact hfl
  | q_prev => exact hqp
  | q_next => exact hqn
  | heap => exact hhp
  | pos => exact hps
  | level => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | reason => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | trail => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | trail_pos => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | phases => exact hph
  | watch_vec | watch_stk | wsort | q_stamp | score | glue_used => exact hlen_a
  | _ => exact absurd ha (by decide)

private theorem addBinArrs_lens_push {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h addBinArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap)
    {wvec' wstk' wsort' flags' glue_used' : List (BitVec 32)}
    (hwv : wvec'.length = 4 * h.max_vars.toNat) (hws : wstk'.length = h.wcap.toNat)
    (hwo : wsort'.length = 2 * h.max_vars.toNat) (hfl : flags'.length = h.max_vars.toNat)
    (hgu : glue_used'.length = 64) :
    ArrLensOk h' addBinArrs
      { vs with
          watch_vec := wvec', watch_stk := wstk', wsort := wsort',
          flags := flags', glue_used := glue_used' } := by
  intro a ha
  cases a with
  | values | level | reason | trail | trail_pos | phases | q_prev | q_next | q_stamp | heap | pos |
    score =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val, hmv] using
      hlen _ ha
  | flags =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val, hmv] using hfl
  | glue_used =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val] using hgu
  | watch_vec =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val, hmv] using hwv
  | watch_stk =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val, hwc] using hws
  | wsort =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val, hmv] using hwo
  | _ => exact absurd ha (by decide)

private theorem watchBinExtendOk_of_push_fail (F_cur : List (List Nat)) {h : FullHdr}
    {vs : ArrVals} {lit w0 w1 cnt : BitVec 32} {wlen' : BitVec 64}
    {wvec' wstk' wsort' : List (BitVec 32)}
    (hpost : PushWatchPost h vs.watch_vec vs.watch_stk lit w0 w1 cnt false
      wlen' wvec' wstk' wsort') :
    WatchBinExtendOk F_cur h vs
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } := by
  intro l hl
  by_cases hll : l = lit.toNat
  · have hfa := hpost.2.2.2.2.2.2.2 rfl (hll ▸ hl)
    subst hll
    refine ⟨by change watchSize vs.watch_vec lit.toNat ≤ watchSize wvec' lit.toNat; omega,
      hfa.2, fun _ hk1 hk2 => by change _ < watchSize wvec' lit.toNat at hk2; omega⟩
  · have hot := hpost.2.2.2.2.2.1 l hl hll
    refine ⟨by change watchSize vs.watch_vec l ≤ watchSize wvec' l; omega,
      hot.2, fun _ hk1 hk2 => by change _ < watchSize wvec' l at hk2; omega⟩

private theorem addBinHdr_self (h : FullHdr) :
    addBinHdr h h.trail_end h.unassigned h.unflushed h.wlen h.wusable h.num_binary h.oom
      h.inconsistent h.q_search_idx h.q_search_stamp h.q_first h.q_last h.heap_len = h := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem addBinHdr_set_inc (h : FullHdr) (inc' : BitVec 64) :
    addBinHdr h h.trail_end h.unassigned h.unflushed h.wlen h.wusable h.num_binary h.oom
      inc' h.q_search_idx h.q_search_stamp h.q_first h.q_last h.heap_len =
      h.set_inconsistent inc' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem addBinHdr_assignLvl (h : FullHdr)
    (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) :
    addBinHdr h (h.trail_end + 1#64) unass' unfl' h.wlen h.wusable h.num_binary h.oom
      h.inconsistent qsi' qss' qf' ql' hl' =
      assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem addBinHdr_push1_oom (h : FullHdr) (wlen1 wu1 oom' : BitVec 64) :
    addBinHdr h h.trail_end h.unassigned h.unflushed wlen1 wu1 h.num_binary oom'
      h.inconsistent h.q_search_idx h.q_search_stamp h.q_first h.q_last h.heap_len =
      (pushWatchHdr h wlen1 wu1).set_oom oom' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem addBinHdr_push2_oom (h : FullHdr) (wlen1 wu1 wlen2 wu2 oom' : BitVec 64) :
    addBinHdr h h.trail_end h.unassigned h.unflushed wlen2 wu2 h.num_binary oom'
      h.inconsistent h.q_search_idx h.q_search_stamp h.q_first h.q_last h.heap_len =
      (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_oom oom' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem addBinHdr_push2_nb (h : FullHdr) (wlen1 wu1 wlen2 wu2 nb' : BitVec 64) :
    addBinHdr h h.trail_end h.unassigned h.unflushed wlen2 wu2 nb' h.oom
      h.inconsistent h.q_search_idx h.q_search_stamp h.q_first h.q_last h.heap_len =
      (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary nb' := by
  rcases h with ⟨⟨⟩⟩; rfl

private def binDummyVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => 0#n
  | .float f => 0#f.width
  | .pair a b => (binDummyVal a, binDummyVal b)

private def binDummyTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | t :: ts => (binDummyVal t, binDummyTup ts)

private def eBinToStop {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .let_ _ k => eBinToStop (k (binDummyTup _))
  | .load t _ k => eBinToStop (k (binDummyVal t))
  | .store _ _ k => eBinToStop k
  | e => e

private def eBinLet32 {rs : List Ty} (v : BitVec 32) : Expr Val Cont rs → Expr Val Cont rs
  | e@(.let_ (ts := ts) _ k) =>
    match ts with
    | [.bits 32] => k (v, ())
    | _ => e
  | e => e

private def eBinCallBool {rs : List Ty} (v : Bool) : Expr Val Cont rs → Expr Val Cont rs
  | e@(.call _ (bs := bs) _ k) =>
    match bs with
    | [.bool] => k (v, ())
    | _ => e
  | e => e

private def eBinJnzT {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .jnz _ t _ => t
  | e => e

private def eBinJnzE {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .jnz _ _ e => e
  | e => e

private def eBinGrpBody0 {rs : List Ty} (J : Cont []) : Expr Val Cont rs → Expr Val Cont rs
  | e@(.group (sig := sig) bs _) =>
    match sig with
    | [[]] =>
      match bs (J, ()) with
      | .cons b _ => b ()
    | _ => e
  | e => e

private def eBinGrpHead0 {rs : List Ty} (J : Cont []) : Expr Val Cont rs → Expr Val Cont rs
  | e@(.group (sig := sig) _ k) =>
    match sig with
    | [[]] => k (J, ())
    | _ => e
  | e => e

private def addBinTailExpr (flagsPhase : Bool) (hp : BitVec 64) (a b : BitVec 32) :
    Expr Val Cont [i64] :=
  let e0 := kissat_new_binary_clause_impl_body Val Cont (hp, a, b, ())
  let e1 := eBinJnzE (eBinToStop (eBinJnzE (eBinToStop (eBinJnzE (eBinToStop
    (eBinJnzE (eBinToStop (eBinJnzE (eBinToStop e0)))))))))
  let e2 := eBinGrpHead0 (fun _ _ => True) (eBinGrpBody0 (fun _ _ => True) e1)
  let e3 := eBinJnzE (eBinToStop (eBinJnzE (eBinToStop (eBinJnzE (eBinToStop e2)))))
  let wb := (b &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  let wa := (a &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  let tail := eBinLet32 wa (eBinLet32 (a &&& 0x7FFFFFFF#32)
    (eBinLet32 wb (eBinLet32 (b &&& 0x7FFFFFFF#32) e3)))
  match flagsPhase with
  | true =>
    eBinJnzT (eBinCallBool true (eBinJnzT (eBinCallBool true
      (eBinGrpHead0 (fun _ _ => True) tail))))
  | false => tail

private theorem addBinFlagsNb_wp (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp : BitVec 64} {a b : BitVec 32}
    {h2 : FullHdr} {vs2 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    (hmv2 : h2.max_vars.toNat < 2 ^ 29)
    (hcv2_le : h2.cur_vars.toNat ≤ h2.max_vars.toNat)
    (ha_lt : a.toNat < 2 * h2.cur_vars.toNat) (hb_lt : b.toNat < 2 * h2.cur_vars.toNat)
    (hflg_len : vs2.flags.length = h2.max_vars.toNat)
    (hgu_len : vs2.glue_used.length = 64)
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 addBinArrs vs2 ⋆ F hp h2 ⋆ R) m2)
    (hDone : ∀ (flags' glue_used' : List (BitVec 32)) (m' : Mem 64),
      flags'.length = h2.max_vars.toNat →
      glue_used'.length = 64 →
      (∀ i < 64, i ≠ 24 → i ≠ 25 → glue_used'[i]? = vs2.glue_used[i]?) →
      (Eq ((h2.set_num_binary (h2.num_binary + 1#64)).At hp) ⋆
        ArrSet (h2.set_num_binary (h2.num_binary + 1#64)) addBinArrs
          { vs2 with flags := flags', glue_used := glue_used' } ⋆
        F hp (h2.set_num_binary (h2.num_binary + 1#64)) ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (addBinTailExpr true hp a b) m2 := by
  have hcv_32 : h2.cur_vars.toNat < 2 ^ 32 := by omega
  have hcv_le_fl : h2.cur_vars.toNat ≤ vs2.flags.length := by omega
  rw [arrSet_carve_addBin_mark h2 vs2] at hm2
  simp only [sep_assoc] at hm2
  simp only [addBinTailExpr, eBinToStop, eBinLet32, eBinCallBool, eBinJnzT, eBinJnzE,
    eBinGrpBody0, eBinGrpHead0, binDummyTup, binDummyVal,
    kissat_new_binary_clause_impl_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hMark
      refine ⟨h2, vs2.flags, vs2.glue_used,
        (ArrSet h2 [.values, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
          .phases, .wsort, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs2 ⋆ F hp h2 ⋆ R),
        hcv_32, hcv_le_fl, hgu_len, (by simpa only [sep_assoc] using hm2), ?_⟩
      have hnot_a : ¬ h2.cur_vars.toNat ≤ a.toNat / 2 := by omega
      rw [ite_eq_right hnot_a]
      intro m4
      dsimp only
      intro hm4
      let fl1 := vs2.flags.set (a.toNat / 2) ((vs2.flags[a.toNat / 2]?.getD 0#32) ||| 8#32 |||
        if (a &&& 1#32) ≠ 0#32 then 64#32 else 32#32)
      let gu1 := if ((vs2.flags[a.toNat / 2]?.getD 0#32) &&&
          (if (a &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
        then extSet64List vs2.glue_used 24 (extGet64Val vs2.glue_used 24 + 1#64)
        else vs2.glue_used
      have hfl1_len : fl1.length = h2.max_vars.toNat := by simp [fl1, hflg_len]
      have hgu1_len : gu1.length = 64 := by
        dsimp [gu1]
        by_cases hc1 : ((vs2.flags[a.toNat / 2]?.getD 0#32) &&&
            (if (a &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
        · rw [ite_eq_left hc1]; simp [extSet64List, hgu_len]
        · rw [ite_eq_right hc1]; exact hgu_len
      have hcv_le_fl1 : h2.cur_vars.toNat ≤ fl1.length := by omega
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ ?_
          dsimp only [LeanQbe.T.vals, Arg.val]
          apply hMark
          refine ⟨h2, fl1, gu1,
            (ArrSet h2 [.values, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
              .phases, .wsort, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs2 ⋆ F hp h2 ⋆ R),
            hcv_32, hcv_le_fl1, hgu1_len, (by simpa only [sep_assoc] using hm4), ?_⟩
          have hnot_b : ¬ h2.cur_vars.toNat ≤ b.toNat / 2 := by omega
          rw [ite_eq_right hnot_b]
          intro m5
          dsimp only
          intro hm5
          let fl2 := fl1.set (b.toNat / 2) ((fl1[b.toNat / 2]?.getD 0#32) ||| 8#32 |||
            if (b &&& 1#32) ≠ 0#32 then 64#32 else 32#32)
          let gu2 := if ((fl1[b.toNat / 2]?.getD 0#32) &&&
              (if (b &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
            then extSet64List gu1 24 (extGet64Val gu1 24 + 1#64)
            else gu1
          have hfl2_len : fl2.length = h2.max_vars.toNat := by simp [fl2, hfl1_len]
          have hgu2_len : gu2.length = 64 := by
            dsimp [gu2]
            by_cases hc2 : ((fl1[b.toNat / 2]?.getD 0#32) &&&
                (if (b &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
            · rw [ite_eq_left hc2]; simp [extSet64List, hgu1_len]
            · rw [ite_eq_right hc2]; exact hgu1_len
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i pk hpk_eq hpk_len hm6
              let h3 := h2.set_num_binary (h2.num_binary + 1#64)
              let vs3 : ArrVals := { vs2 with flags := pk, glue_used := gu2 }
              have hgu1_oth : ∀ i < 64, i ≠ 24 → i ≠ 25 → gu1[i]? = vs2.glue_used[i]? := by
                intro i _ h24 h25
                dsimp [gu1]
                by_cases h1 : ((vs2.flags[a.toNat / 2]?.getD 0#32) &&&
                    (if (a &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                · rw [ite_eq_left h1]; simp only [extSet64List,
                    List.getElem?_set_ne (by omega : 24 + 1 ≠ i),
                    List.getElem?_set_ne (by omega : 24 ≠ i)]
                · rw [ite_eq_right h1]
              have hgu2_oth : ∀ i < 64, i ≠ 24 → i ≠ 25 → gu2[i]? = vs2.glue_used[i]? := by
                intro i hi h24 h25
                refine (?_ : gu2[i]? = gu1[i]?).trans (hgu1_oth i hi h24 h25)
                dsimp [gu2]
                by_cases h2 : ((fl1[b.toNat / 2]?.getD 0#32) &&&
                    (if (b &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                · rw [ite_eq_left h2]; simp only [extSet64List,
                    List.getElem?_set_ne (by omega : 24 + 1 ≠ i),
                    List.getElem?_set_ne (by omega : 24 ≠ i)]
                · rw [ite_eq_right h2]
              refine hDone pk gu2 _ (hpk_len.trans hfl1_len) hgu2_len hgu2_oth ?_
              have hcfg3 : h2.CfgEq h3 := rfl
              rw [arrSet_carve_addBin_mark h3 vs3]
              rw [← ArrSet.congr_hdr hcfg3, ← hF hp h2 h3 hcfg3]
              have hun : ArrSet h2 [.values, .level, .reason, .trail, .trail_pos, .watch_vec,
                  .watch_stk, .phases, .wsort, .q_prev, .q_next, .q_stamp, .heap, .pos,
                  .score] vs3 =
                  ArrSet h2 [.values, .level, .reason, .trail, .trail_pos, .watch_vec,
                  .watch_stk, .phases, .wsort, .q_prev, .q_next, .q_stamp, .heap, .pos,
                  .score] vs2 :=
                ArrSet.congr_vals fun c hc => by
                  cases c with
                  | flags | glue_used => simp at hc
                  | _ => rfl
              rw [hun]
              have h3_flg : h3.flags = h2.flags := rfl
              have h3_gu : h3.glue_used = h2.glue_used := rfl
              rw [h3_flg, h3_gu]
              simpa only [FullHdr.At, sep_assoc] using hm6

private theorem binVal_eq_ff {vals : List (BitVec 8)} {i : Nat} (hi : i < vals.length)
    (hdom : vals[i]?.getD 0#8 = 0#8 ∨ vals[i]?.getD 0#8 = 1#8 ∨ vals[i]?.getD 0#8 = 255#8)
    (hs : (BitVec.signExtend 32 (vals[i]'hi)).slt 0#32 = true) :
    vals[i]?.getD 0#8 = 0xFF#8 := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at hdom ⊢
  rcases hdom with h | h | h <;> rw [h] at hs ⊢ <;> first | rfl | exact absurd hs (by decide)

private theorem binVal_eq_zero {vals : List (BitVec 8)} {i : Nat} (hi : i < vals.length)
    (hdom : vals[i]?.getD 0#8 = 0#8 ∨ vals[i]?.getD 0#8 = 1#8 ∨ vals[i]?.getD 0#8 = 255#8)
    (hns : (0#32 : BitVec 32).slt (BitVec.signExtend 32 (vals[i]?.getD 0#8)) = false)
    (hs : (BitVec.signExtend 32 (vals[i]'hi)).slt 0#32 = false) :
    vals[i]?.getD 0#8 = 0#8 := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at hdom hns ⊢
  rcases hdom with h | h | h <;> rw [h] at hns hs ⊢ <;>
    first | rfl | exact absurd hns (by decide) | exact absurd hs (by decide)

private theorem addBinPushTail_wp (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith addBinArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp : BitVec 64} {a b : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hlen : ArrLensOk h addBinArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hW : W h)
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat → W (pushWatchHdr h1 wlen' wu'))
    (hlt_a : a.toNat < 2 * h.cur_vars.toNat) (hlt_b : b.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h addBinArrs vs ⋆ F hp h ⋆ R) m)
    (hRet2_oom1 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk a
        ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 false wlen1 wvec1 wstk1 wsort1 →
      (Eq (((pushWatchHdr h wlen1 wu1).set_oom 1#64).At hp) ⋆
        ArrSet ((pushWatchHdr h wlen1 wu1).set_oom 1#64) addBinArrs
          { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
        F hp ((pushWatchHdr h wlen1 wu1).set_oom 1#64) ⋆ R) m' →
      Q (2#64, ()) m')
    (hRet2_oom2 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 : List (BitVec 32)) (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk a
        ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 b
        ((a &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 false wlen2 wvec2 wstk2 wsort2 →
      (Eq (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_oom 1#64).At hp) ⋆
        ArrSet ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_oom 1#64) addBinArrs
          { vs with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 } ⋆
        F hp ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_oom 1#64) ⋆ R) m' →
      Q (2#64, ()) m')
    (hRet1_push : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 flags' glue_used' : List (BitVec 32))
      (m' : Mem 64),
      flags'.length = h.max_vars.toNat →
      glue_used'.length = 64 →
      (∀ i < 64, i ≠ 24 → i ≠ 25 → glue_used'[i]? = vs.glue_used[i]?) →
      PushWatchPost h vs.watch_vec vs.watch_stk a
        ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 b
        ((a &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 true wlen2 wvec2 wstk2 wsort2 →
      (Eq (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
          ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).num_binary + 1#64)).At hp) ⋆
        ArrSet ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
          ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).num_binary + 1#64)) addBinArrs
          { vs with
              watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
              flags := flags', glue_used := glue_used' } ⋆
        F hp ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
          ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).num_binary + 1#64)) ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (addBinTailExpr false hp a b) m := by
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by unfold dimacsBound at hmv_lt; omega
  have hflg_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  let wb := (b &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  let wa := (a &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  have hwb_ne : wb ≠ 0xFFFFFFFF#32 := (bv32_tag_bin_props (l := b) (by omega)).1
  have hwa_ne : wa ≠ 0xFFFFFFFF#32 := (bv32_tag_bin_props (l := a) (by omega)).1
  simp only [addBinTailExpr, eBinToStop, eBinLet32, eBinJnzE,
    eBinGrpBody0, eBinGrpHead0, binDummyTup, binDummyVal, kissat_new_binary_clause_impl_body]
  refine wp_join_group
    (fun _ m_o => ∃ h_o vs_o,
      h.CfgEq h_o ∧
      (Eq (h_o.At hp) ⋆ ArrSet h_o addBinArrs vs_o ⋆ F hp h_o ⋆ R) m_o ∧
      ∀ m_end,
        (Eq ((h_o.set_oom 1#64).At hp) ⋆
          ArrSet (h_o.set_oom 1#64) addBinArrs vs_o ⋆
          F hp (h_o.set_oom 1#64) ⋆ R) m_end →
        Q (2#64, ()) m_end) ?_ ?_
  · rintro J2 ⟨⟨⟩⟩ m_o ⟨h_o, vs_o, hcfg_o, hm_o, hQ_o⟩
    rw [Blocks.get_here]
    dsimp only [FullHdr.At] at hm_o
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i m_end hm_end
        have hm_end' : (Eq ((h_o.set_oom 1#64).At hp) ⋆
            ArrSet (h_o.set_oom 1#64) addBinArrs vs_o ⋆
            F hp (h_o.set_oom 1#64) ⋆ R) m_end := by
          have hcfg_i : h_o.CfgEq (h_o.set_oom 1#64) := rfl
          rw [← ArrSet.congr_hdr hcfg_i, ← hF hp h_o _ hcfg_i]
          simpa only [FullHdr.At, sep_assoc] using hm_end
        exact hQ_o m_end hm_end'
  · intro J2 hJ2
    refine wp_call_of_spec _ _ ?_
    dsimp only [LeanQbe.T.vals, Arg.val]
    apply hPush
    refine ⟨h, vs, R, hmv_lt, hwc_lt, hcv_le, hwl_le, hlen, hlay, (fun _ => hwb_ne),
      (fun h2 => absurd h2 (by decide)), hW, hm, ?_⟩
    intro ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1 hpost1 hm1
    let h1 := pushWatchHdr h wlen1 wu1
    let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hok1_eq : ok1 = true := by assumption
          subst ok1
          have hlen1 := addBinArrs_lens_push hlen rfl rfl
            hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1 hflg_len hgu_len
          have hW1 := hW_push h wlen1 wu1 hW hpost1.1
          refine wp_call_of_spec _ _ ?_
          dsimp only [LeanQbe.T.vals, Arg.val]
          apply hPush
          refine ⟨h1, vs1, R, hmv_lt, hwc_lt, hcv_le, hpost1.1, hlen1,
            hpost1.2.2.2.2.1, (fun _ => hwa_ne), (fun h2 => absurd h2 (by decide)), hW1, hm1, ?_⟩
          intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hpost2 hm2
          let h2 := pushWatchHdr h1 wlen2 wu2
          let vs2 : ArrVals :=
            { vs1 with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
          sym =>
            fstep
            · ftactic =>
                have hok2_eq : ok2 = true := by assumption
                subst ok2
                have h2_mv : h2.max_vars = h.max_vars := rfl
                have h2_cv : h2.cur_vars = h.cur_vars := rfl
                have hfn := addBinFlagsNb_wp Γ F hF hMark (hp := hp) (a := a) (b := b)
                  (h2 := h2) (vs2 := vs2) (Q := Q) (X := X)
                  hmv_29 (by rw [h2_mv, h2_cv]; exact hcv_le)
                  (by rw [h2_cv]; exact hlt_a) (by rw [h2_cv]; exact hlt_b)
                  hflg_len hgu_len hm2
                  (fun flags' glue_used' m' hfl_eq hgu_eq hgu23_eq hm' =>
                    hRet1_push wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2
                      flags' glue_used' m' hfl_eq hgu_eq hgu23_eq hpost1 hpost2 hm')
                simp only [addBinTailExpr, eBinToStop, eBinLet32, eBinCallBool, eBinJnzT,
                  eBinJnzE, eBinGrpBody0, eBinGrpHead0, binDummyTup, binDummyVal,
                  kissat_new_binary_clause_impl_body] at hfn
                exact hfn
            · fsteps_nogrp
              ftactic =>
                have hok2_eq : ok2 = false := by assumption
                subst ok2
                exact ⟨h2, vs2, rfl, by simpa only [FullHdr.At] using hm2,
                  fun m_end hm_end => hRet2_oom2 wlen1 wu1 wvec1 wstk1 wsort1
                    wlen2 wu2 wvec2 wstk2 wsort2 m_end hpost1 hpost2 hm_end⟩
      · ftactic =>
          have hok1_eq : ok1 = false := by assumption
          subst ok1
          exact ⟨h1, vs1, rfl, by simpa only [FullHdr.At] using hm1,
            fun m_end hm_end => hRet2_oom1 wlen1 wu1 wvec1 wstk1 wsort1 m_end hpost1 hm_end⟩

/-- Framed WP theorem for `kissat_new_binary_clause_impl` parameterized by arbitrary `F`
and explicit return continuations. -/
public theorem kissat_new_binary_clause_impl_wp_framed (Γ : Env)
    (F0 : CNF Nat) (F_cur : List (List Nat))
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W_hb : FullHdr → ArrVals → Prop)
    (W_hdr : FullHdr → Prop := fun _ => True)
    (_hHasBin : Γ.Has "kissat_has_binary" (hasBinSpecWith addBinArrs F W_hb))
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith addBinArrs F W_hdr))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith addBinArrs F W_hdr))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp : BitVec 64} {a b : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hok : AddBinOk F0 F_cur h vs)
    (_hWhb : W_hb h vs)
    (hW : W_hdr h)
    (hW_push : ∀ h1 wlen' wu', W_hdr h1 → wlen'.toNat ≤ h1.wcap.toNat →
      W_hdr (pushWatchHdr h1 wlen' wu'))
    (hent : a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h addBinArrs vs ⋆ F hp h ⋆ R) m)
    (hRet0 : Q (0#64, ()) m)
    (hRet20 : a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      vs.values[a.toNat]?.getD 0#8 = 0xFF#8 → vs.values[b.toNat]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).Unsat →
      ∀ m', (Eq ((h.set_inconsistent 1#64).At hp) ⋆
        ArrSet (h.set_inconsistent 1#64) addBinArrs vs ⋆
        F hp (h.set_inconsistent 1#64) ⋆ R) m' →
      Q (20#64, ()) m')
    (hRet1_assign : ∀ (unit : BitVec 32), (unit = a ∨ unit = b) →
      unit.toNat < 2 * h.cur_vars.toNat →
      vs.values[unit.toNat]?.getD 0#8 = 0#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [unit.toNat]) →
      ∀ (flags' qprev' qnext' heap' pos' : List (BitVec 32)) (phases' : List (BitVec 8))
        (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) (m' : Mem 64),
        flags'.length = h.max_vars.toNat →
        qprev'.length = h.max_vars.toNat → qnext'.length = h.max_vars.toNat →
        heap'.length = h.max_vars.toNat → pos'.length = h.max_vars.toNat →
        phases'.length = h.max_vars.toNat →
        (Eq ((assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl').At hp) ⋆
          ArrSet (assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl') addBinArrs
            { vs with
              values := (vs.values.set unit.toNat 1#8).set (unit.toNat ^^^ 1) 0xFF#8
              flags := flags', q_prev := qprev', q_next := qnext', heap := heap', pos := pos',
              level := vs.level.set (unit.toNat / 2) 0#32
              reason := vs.reason.set (unit.toNat / 2) 0xFFFFFFFF#32
              trail := vs.trail.set h.trail_end.toNat unit
              trail_pos := vs.trail_pos.set (unit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
              phases := phases' } ⋆
          F hp (assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl') ⋆ R) m' →
        Q (1#64, ()) m')
    (hRet2_oom1 : a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      a ≠ b → a ≠ b ^^^ 1#32 →
      ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32)) (m' : Mem 64),
        PushWatchPost h vs.watch_vec vs.watch_stk a
          ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 false wlen1 wvec1 wstk1 wsort1 →
        (Eq (((pushWatchHdr h wlen1 wu1).set_oom 1#64).At hp) ⋆
          ArrSet ((pushWatchHdr h wlen1 wu1).set_oom 1#64) addBinArrs
            { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
          F hp ((pushWatchHdr h wlen1 wu1).set_oom 1#64) ⋆ R) m' →
        Q (2#64, ()) m')
    (hRet2_oom2 : a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      a ≠ b → a ≠ b ^^^ 1#32 →
      ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
        (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 : List (BitVec 32)) (m' : Mem 64),
        PushWatchPost h vs.watch_vec vs.watch_stk a
          ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 true wlen1 wvec1 wstk1 wsort1 →
        PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 b
          ((a &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 false wlen2 wvec2 wstk2 wsort2 →
        (Eq (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_oom 1#64).At hp) ⋆
          ArrSet ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_oom 1#64) addBinArrs
            { vs with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 } ⋆
          F hp ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_oom 1#64) ⋆ R) m' →
        Q (2#64, ()) m')
    (hRet1_push : a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      a ≠ b → a ≠ b ^^^ 1#32 →
      ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
        (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 flags' glue_used' : List (BitVec 32))
        (m' : Mem 64),
        flags'.length = h.max_vars.toNat →
        glue_used'.length = 64 →
        (∀ i < 64, i ≠ 24 → i ≠ 25 → glue_used'[i]? = vs.glue_used[i]?) →
        PushWatchPost h vs.watch_vec vs.watch_stk a
          ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 true wlen1 wvec1 wstk1 wsort1 →
        PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 b
          ((a &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 true wlen2 wvec2 wstk2 wsort2 →
        (Eq (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
            ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).num_binary + 1#64)).At hp) ⋆
          ArrSet ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
            ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).num_binary + 1#64)) addBinArrs
            { vs with
                watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
                flags := flags', glue_used := glue_used' } ⋆
          F hp ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
            ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).num_binary + 1#64)) ⋆ R) m' →
        Q (1#64, ()) m') :
    Func.wp Γ kissat_new_binary_clause_impl_body (hp, a, b, ()) m Q X := by
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by
    have := hok.max_vars_lt; unfold dimacsBound at this; omega
  have hcv_le := hok.cur_vars_le
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hok.arr_lens .values (by decide)
  have hflg_len : vs.flags.length = h.max_vars.toNat := hok.arr_lens .flags (by decide)
  have hshl1 : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_bv_toNat (by omega)
  rw [ArrSet.carve (h := h) (as := addBinArrs) (vs := vs) [.values, .flags]
    (by decide) addBinArrs_nodup (by decide)] at hm
  dsimp only [FullHdr.At, ArrSet.cons, ArrSet.nil, arrAtom] at hm
  simp only [sep_emp, sep_assoc] at hm
  have hpack : ∀ (m' : Mem 64) (h' : FullHdr) (flags' : List (BitVec 32)),
      h.CfgEq h' →
      (Eq (h'.toBytes.At hp) ⋆
        (array (t := i8) h.values vs.values ⋆
          (array (t := i32) h.flags flags' ⋆
            (ArrSet h (addBinArrs.filter (· ∉ [.values, .flags])) vs ⋆ (F hp h ⋆ R))))) m' →
      (Eq (h'.At hp) ⋆ ArrSet h' addBinArrs { vs with flags := flags' } ⋆ F hp h' ⋆ R) m' := by
    intro m' h' flags' hcfg' hm'
    rw [ArrSet.carve (h := h') (as := addBinArrs) (vs := { vs with flags := flags' })
      [.values, .flags] (by decide) addBinArrs_nodup (by decide)]
    rw [← ArrSet.congr_hdr hcfg', ← ArrSet.congr_hdr hcfg', ← hF hp h h' hcfg']
    have hun : ArrSet h (addBinArrs.filter (· ∉ [.values, .flags])) { vs with flags := flags' } =
        ArrSet h (addBinArrs.filter (· ∉ [.values, .flags])) vs :=
      ArrSet.congr_vals fun c hc => by
        have hnc := (List.mem_filter.mp hc).2
        cases c with
        | values | flags => simp at hnc
        | _ => rfl
    rw [hun]
    simpa only [FullHdr.At, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm'
  unfold Func.wp kissat_new_binary_clause_impl_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hRet0
    · ftactic => exact hRet0
    · ftactic => exact hRet0
    · ftactic => exact hRet0
    · ftactic => exact hRet0
    · ftactic =>
        have hlt_a : a.toNat < 2 * h.cur_vars.toNat := by
          have hc_a : ¬2 * h.cur_vars.toNat ≤ a.toNat % 2 ^ 64 := by rw [← hshl1]; assumption
          have := a.isLt; omega
        have hlt_b : b.toNat < 2 * h.cur_vars.toNat := by
          have hc_b : ¬2 * h.cur_vars.toNat ≤ b.toNat % 2 ^ 64 := by rw [← hshl1]; assumption
          have := b.isLt; omega
        have hvl : vs.values.length = 2 * h.max_vars.toNat := hok.arr_lens .values (by decide)
        have hval_ge : 2 * h.cur_vars.toNat ≤ vs.values.length := by
          have := hok.cur_vars_le; omega
        have hne_neg : a ≠ b ^^^ 1#32 := by assumption
        have hdom_a := hok.trail_ok.vals_domain a.toNat hlt_a
        have hdom_b := hok.trail_ok.vals_domain b.toNat hlt_b
        have hnsgt_a : (0#32 : BitVec 32).slt
            ((vs.values[a.toNat]?.getD 0#8).signExtend 32) = false := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; assumption
        have hnsgt_b : (0#32 : BitVec 32).slt
            ((vs.values[b.toNat]?.getD 0#8).signExtend 32) = false := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; assumption
        have hent_ab := hent hlt_a hlt_b
        refine wp_join_group
          (fun _ m1 => m1 = m ∧
            (vs.values[a.toNat]?.getD 0#8 = 0xFF#8 → vs.values[b.toNat]?.getD 0#8 = 0#8)) ?_ ?_
        · rintro J ⟨⟨⟩⟩ m1 ⟨hm1, hva_imp⟩
          subst m1
          rw [Blocks.get_here]
          refine wp_join_group
            (fun _ m2 => m2 = m ∧
              (vs.values[b.toNat]?.getD 0#8 = 0#8 ∧
                (cnfOfClauses F_cur).EntailsClause (cnfClause [b.toNat]))) ?_ ?_
          · rintro J1 ⟨⟨⟩⟩ m2 ⟨hm2, hvb0, hent_b⟩
            subst m2
            rw [Blocks.get_here]
            have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
              clauseTrailOk_trail_end_lt_of_unassigned hok.trail_ok hlt_b hvb0
            refine wp_call_of_spec _ _ ?_
            dsimp only [LeanQbe.T.vals, Arg.val]
            apply hAssign
            refine ⟨h, vs, R, hok.max_vars_lt, hok.cur_vars_le, hte_lt, hlt_b, hvb0, rfl,
              hok.arr_lens, hW, hpack m h vs.flags rfl hm, ?_⟩
            intro flags' qprev' qnext' heap' pos' phases' unass' unfl' qsi' qss' qf' ql' hl'
              m' hfl hph hqp hqn hhp hps hm'
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hRet1_assign b (Or.inr rfl) hlt_b hvb0 hent_b
                  flags' qprev' qnext' heap' pos' phases' unass' unfl' qsi' qss' qf' ql' hl' m'
                  hfl hqp hqn hhp hps hph hm'
          · intro J1 hJ1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hfa : vs.values[a.toNat]?.getD 0#8 = 0xFF#8 :=
                    binVal_eq_ff (by omega) hdom_a (by assumption)
                  have hvb0 := hva_imp hfa
                  have ha1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat ^^^ 1]) :=
                    clauseTrailOk_false_lit_entailed hok.trail_ok hok.cur_level_zero hlt_a hfa
                  exact ⟨rfl, hvb0, entails_unit_of_fals hent_ab ha1⟩
              · ftactic =>
                  have heq_ab : a = b := by assumption
                  subst b
                  have hza : vs.values[a.toNat]?.getD 0#8 = 0#8 :=
                    binVal_eq_zero (by omega) hdom_a hnsgt_a (by assumption)
                  exact ⟨rfl, hza, entails_unit_self hent_ab⟩
              · ftactic =>
                  have hza : vs.values[a.toNat]?.getD 0#8 = 0#8 :=
                    binVal_eq_zero (by omega) hdom_a hnsgt_a (by assumption)
                  have hfb : vs.values[b.toNat]?.getD 0#8 = 0xFF#8 :=
                    binVal_eq_ff (by omega) hdom_b (by assumption)
                  have hb1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [b.toNat ^^^ 1]) :=
                    clauseTrailOk_false_lit_entailed hok.trail_ok hok.cur_level_zero hlt_b hfb
                  have hent_a := entails_unit_of_fals (entails_swap2 hent_ab) hb1
                  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
                    clauseTrailOk_trail_end_lt_of_unassigned hok.trail_ok hlt_a hza
                  refine wp_call_of_spec _ _ ?_
                  dsimp only [LeanQbe.T.vals, Arg.val]
                  apply hAssign
                  refine ⟨h, vs, R, hok.max_vars_lt, hok.cur_vars_le, hte_lt, hlt_a, hza, rfl,
                    hok.arr_lens, hW, hpack m h vs.flags rfl hm, ?_⟩
                  intro flags' qprev' qnext' heap' pos' phases' unass' unfl' qsi' qss' qf' ql' hl'
                    m' hfl hph hqp hqn hhp hps hm'
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hRet1_assign a (Or.inl rfl) hlt_a hza hent_a
                        flags' qprev' qnext' heap' pos' phases' unass' unfl' qsi' qss' qf' ql' hl'
                        m' hfl hqp hqn hhp hps hph hm'
              · ftactic =>
                  have hne_ab : a ≠ b := by assumption
                  have htail := addBinPushTail_wp Γ F hF W_hdr hPush hMark (Q := Q) (X := X)
                    hok.max_vars_lt hok.wcap_lt hok.cur_vars_le hok.wlen_le hok.arr_lens
                    hok.layout hW hW_push hlt_a hlt_b (hpack m h vs.flags rfl hm)
                    (hRet2_oom1 hlt_a hlt_b hne_ab hne_neg)
                    (hRet2_oom2 hlt_a hlt_b hne_ab hne_neg)
                    (hRet1_push hlt_a hlt_b hne_ab hne_neg)
                  dsimp only
                  simp only [addBinTailExpr, eBinToStop, eBinLet32, eBinJnzE, eBinGrpBody0,
                    eBinGrpHead0, binDummyTup, binDummyVal, kissat_new_binary_clause_impl_body,
                    i64, i32, i8] at htail ⊢
                  exact htail
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hfa : vs.values[a.toNat]?.getD 0#8 = 0xFF#8 :=
                  binVal_eq_ff (by omega) hdom_a (by assumption)
                have hfb : vs.values[b.toNat]?.getD 0#8 = 0xFF#8 :=
                  binVal_eq_ff (by omega) hdom_b (by assumption)
                have huns : (cnfOfClauses F_cur).Unsat :=
                  clauseTrailOk_bin_conflict_unsat hok.trail_ok hok.cur_level_zero
                    hlt_a hlt_b hfa hfb hent_ab
                rename_i m' hm'
                have hm'_pack := hpack m' (h.set_inconsistent 1#64) vs.flags rfl hm'
                exact hRet20 hlt_a hlt_b hfa hfb huns m' hm'_pack
            · ftactic =>
                have hzb : vs.values[b.toNat]?.getD 0#8 = 0#8 :=
                  binVal_eq_zero (by omega) hdom_b hnsgt_b (by assumption)
                exact ⟨rfl, fun _ => hzb⟩
            · ftactic =>
                have hza : vs.values[a.toNat]?.getD 0#8 = 0#8 :=
                  binVal_eq_zero (by omega) hdom_a hnsgt_a (by assumption)
                exact ⟨rfl, fun hfa => by rw [hza] at hfa; cases hfa⟩

/-- Canonical soundness proof for `kissat_new_binary_clause_impl` against
`Spec.Clause.addBinSpec`. -/
public theorem kissat_new_binary_clause_impl_wp (Γ : Env)
    (hHasBin : Γ.Has "kissat_has_binary" hasBinSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    ∀ p m Q X, addBinSpec p m Q X →
      Func.wp Γ kissat_new_binary_clause_impl_body p m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hok, hmw, hent, hm, hQ⟩
  refine kissat_new_binary_clause_impl_wp_framed Γ F0 F_cur clauseEmpFrame (fun _ _ _ _ => rfl)
    (fun h vs => ∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      Spec.Dense.ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk)
    (fun _ => True)
    (hHasBin.of_le (hasBinSpecWith_of_spec addBinArrs_nodup (by decide)))
    (hAssign.of_le (assignAtLevelSpecWith_of_spec addBinArrs_nodup (by decide)))
    (hPush.of_le (pushWatchSpecWith_of_spec addBinArrs_nodup (by decide)))
    hMark
    hok hmw trivial (fun _ _ _ _ _ => trivial) hent
    (by simp only [clauseEmpFrame, sep_emp, sep_assoc] at hm ⊢; exact hm)
    ?_ ?_ ?_ ?_ ?_ ?_
  · have hpost : AddBinPost F0 F_cur h h vs vs 0#64 :=
      ⟨Or.inl rfl, hok, fun _ _ => rfl, watchBinExtendOk_refl F_cur h vs, id,
        fun hc => absurd hc (by decide), fun hc => absurd hc (by decide), rfl,
        fun _ _ _ _ => rfl, fun _ => rfl⟩
    rw [← addBinHdr_self h] at hm hpost
    exact hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ _ vs m hpost hm
  · intro _ _ _ _ huns m' hm'
    have hm'' : (Eq ((h.set_inconsistent 1#64).At hp) ⋆
        ArrSet (h.set_inconsistent 1#64) addBinArrs vs ⋆ R) m' := by
      simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm'
    have htr_i := clauseTrailOk_set_inconsistent hok.trail_ok huns
    have hlen_i : ArrLensOk (h.set_inconsistent 1#64) addBinArrs vs := by
      intro x hx; simpa only [ArrLensOk, expectedArrLen, FullHdr.set_inconsistent] using
        hok.arr_lens x hx
    have hok_i : AddBinOk F0 F_cur (h.set_inconsistent 1#64) vs :=
      ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le, hok.trail_end_le,
        hok.propagated_le, hok.cur_level_zero, hlen_i, htr_i, hok.layout⟩
    have hf0_uns : F0.Unsat := hok.trail_ok.ext_sound.2 huns
    have hpost : AddBinPost F0 F_cur h (h.set_inconsistent 1#64) vs vs 20#64 :=
      ⟨Or.inr (Or.inr (Or.inr rfl)), hok_i, fun _ _ => rfl, watchBinExtendOk_refl F_cur h vs, id,
        (fun _ => ⟨hf0_uns, by change (1#64 : BitVec 64) ≠ 0#64; decide⟩),
        fun hc => absurd hc (by decide), rfl, fun _ _ _ _ => rfl, fun hc => absurd rfl hc⟩
    rw [← addBinHdr_set_inc h 1#64] at hm'' hpost
    exact hQ 20#64 _ _ _ _ _ _ _ _ _ _ _ _ _ vs m' hpost hm''
  · intro unit _ hlt hz hent_u flags' qprev' qnext' heap' pos' phases'
      unass' unfl' qsi' qss' qf' ql' hl' m' hfl hqp hqn hhp hps hph hm'
    let h' := assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set unit.toNat 1#8).set (unit.toNat ^^^ 1) 0xFF#8
        flags := flags', q_prev := qprev', q_next := qnext', heap := heap', pos := pos',
        level := vs.level.set (unit.toNat / 2) 0#32
        reason := vs.reason.set (unit.toNat / 2) 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat unit
        trail_pos := vs.trail_pos.set (unit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases' }
    have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' addBinArrs vs' ⋆ R) m' := by
      simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm'
    have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by
      have := hok.max_vars_lt; unfold dimacsBound at this; omega
    have hcv_le := hok.cur_vars_le
    have hte_lt := clauseTrailOk_trail_end_lt_of_unassigned hok.trail_ok hlt hz
    have hte' : h'.trail_end.toNat = h.trail_end.toNat + 1 := by
      change (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1; c0_grind
    have htr'_0 := clauseTrailOk_assignLvl0 hok.trail_ok hok.max_vars_lt hok.cur_vars_le
      hok.cur_level_zero (hok.arr_lens .values (by decide)) (hok.arr_lens .level (by decide))
      (hok.arr_lens .reason (by decide)) (hok.arr_lens .trail (by decide))
      (hok.arr_lens .trail_pos (by decide)) hlt hz hent_u h' rfl rfl rfl
      hok.cur_level_zero hte' flags' phases'
    rcases htr'_0 with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
      f17, f18⟩
    have htr' : ClauseTrailOk F0 F_cur h' vs' :=
      ClauseTrailOk.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
    have hlen' := addBinArrs_lens_assignLvl hok.arr_lens (lit := unit) (unass' := unass')
      (unfl' := unfl') (qsi' := qsi') (qss' := qss') (qf' := qf') (ql' := ql') (hl' := hl')
      hfl hqp hqn hhp hps hph
    have hok' : AddBinOk F0 F_cur h' vs' :=
      ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le,
        by change h'.trail_end.toNat ≤ h.cur_vars.toNat; omega,
        by change h.propagated.toNat ≤ h'.trail_end.toNat; have := hok.propagated_le; omega,
        hok.cur_level_zero, hlen', htr', hok.layout⟩
    have hun : ∀ x, x ∉ addBinArrs → vs' x = vs x := fun x hx => by
      dsimp only [vs', ArrVals.get]; cases x <;> first | rfl | exact absurd (by decide) hx
    have hwext : WatchBinExtendOk F_cur h vs vs' := fun l _ =>
      ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h1 h2 => absurd h1 (Nat.not_le_of_gt h2)⟩
    have hpost : AddBinPost F0 F_cur h h' vs vs' 1#64 :=
      ⟨Or.inr (Or.inl rfl), hok', hun, hwext, id,
        fun hc => absurd hc (by decide), fun hc => absurd hc (by decide), rfl,
        fun _ _ _ _ => rfl, fun _ => rfl⟩
    have hh' : addBinHdr h (h.trail_end + 1#64) unass' unfl' h.wlen h.wusable h.num_binary h.oom
        h.inconsistent qsi' qss' qf' ql' hl' = h' :=
      addBinHdr_assignLvl h unass' unfl' qsi' qss' qf' ql' hl'
    rw [← hh'] at hm'' hpost
    exact hQ 1#64 _ _ _ _ _ _ _ _ _ _ _ _ _ vs' m' hpost hm''
  · intro _ _ _ _ wlen1 wu1 wvec1 wstk1 wsort1 m' hpost1 hm'
    let h1 := (pushWatchHdr h wlen1 wu1).set_oom 1#64
    let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
    have hm'' : (Eq (h1.At hp) ⋆ ArrSet h1 addBinArrs vs1 ⋆ R) m' := by
      simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm'
    have hflg_len : vs.flags.length = h.max_vars.toNat := hok.arr_lens .flags (by decide)
    have hgu_len : vs.glue_used.length = 64 := hok.arr_lens .glue_used (by decide)
    have hlen1 := addBinArrs_lens_push (h := h) (h' := h1) hok.arr_lens rfl rfl
      hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1 hflg_len hgu_len
    have htr1 : ClauseTrailOk F0 F_cur h1 vs1 :=
      { hok.trail_ok with }
    have hok1 : AddBinOk F0 F_cur h1 vs1 :=
      ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hpost1.1, hok.trail_end_le,
        hok.propagated_le, hok.cur_level_zero, hlen1, htr1, hpost1.2.2.2.2.1⟩
    have hun1 : ∀ x, x ∉ addBinArrs → vs1 x = vs x := fun x hx => by
      dsimp only [vs1, ArrVals.get]; cases x <;> first | rfl | exact absurd (by decide) hx
    have hpost : AddBinPost F0 F_cur h h1 vs vs1 2#64 :=
      ⟨Or.inr (Or.inr (Or.inl rfl)), hok1, hun1, watchBinExtendOk_of_push_fail F_cur hpost1,
        (fun hc => absurd hc (by change (1#64 : BitVec 64) ≠ 0#64; decide)),
        fun hc => absurd hc (by decide), fun _ => by change (1#64 : BitVec 64) ≠ 0#64; decide, rfl,
        fun _ _ _ _ => rfl, fun _ => rfl⟩
    have hh1 : addBinHdr h h.trail_end h.unassigned h.unflushed wlen1 wu1 h.num_binary 1#64
        h.inconsistent h.q_search_idx h.q_search_stamp h.q_first h.q_last h.heap_len = h1 :=
      addBinHdr_push1_oom h wlen1 wu1 1#64
    rw [← hh1] at hm'' hpost
    exact hQ 2#64 _ _ _ _ _ _ _ _ _ _ _ _ _ vs1 m' hpost hm''
  · intro hlt_a hlt_b _ _ wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2 m'
      hpost1 hpost2 hm'
    let h1 := pushWatchHdr h wlen1 wu1
    let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
    let h2 := (pushWatchHdr h1 wlen2 wu2).set_oom 1#64
    let vs2 := { vs with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
    have hm'' : (Eq (h2.At hp) ⋆ ArrSet h2 addBinArrs vs2 ⋆ R) m' := by
      simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm'
    have hflg_len : vs.flags.length = h.max_vars.toNat := hok.arr_lens .flags (by decide)
    have hgu_len : vs.glue_used.length = 64 := hok.arr_lens .glue_used (by decide)
    have hlen2 := addBinArrs_lens_push (h := h) (h' := h2) hok.arr_lens rfl rfl
      hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1 hflg_len hgu_len
    have htr2 : ClauseTrailOk F0 F_cur h2 vs2 := { hok.trail_ok with }
    have hok2 : AddBinOk F0 F_cur h2 vs2 :=
      ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hpost2.1, hok.trail_end_le,
        hok.propagated_le, hok.cur_level_zero, hlen2, htr2, hpost2.2.2.2.2.1⟩
    have hun2 : ∀ x, x ∉ addBinArrs → vs2 x = vs x := fun x hx => by
      dsimp only [vs2, ArrVals.get]; cases x <;> first | rfl | exact absurd (by decide) hx
    have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by
      have := hok.max_vars_lt; unfold dimacsBound at this; omega
    have hcv_le := hok.cur_vars_le
    have hb_prop := bv32_tag_bin_props (l := b) (by omega)
    have hok1_p := hpost1.2.2.2.2.2.2.1 rfl
    have hw1_ext : WatchBinExtendOk F_cur h vs vs1 :=
      watchBinExtendOk_of_push_bin hpost1.2.2.2.2.2.1 hok1_p.2.2.1 hok1_p.2.2.2.1 hok1_p.2.2.2.2.1
        hb_prop.2.1 hb_prop.1 (by rw [hb_prop.2.2]; exact hlt_b)
        (by rw [hb_prop.2.2]; exact hent hlt_a hlt_b)
    have hw2_ext : WatchBinExtendOk F_cur h1 vs1 vs2 :=
      watchBinExtendOk_of_push_fail F_cur (h := h1) (vs := vs1) hpost2
    have hpost : AddBinPost F0 F_cur h h2 vs vs2 2#64 :=
      ⟨Or.inr (Or.inr (Or.inl rfl)), hok2, hun2,
        watchBinExtendOk_trans (hcv := rfl) hw1_ext hw2_ext,
        (fun hc => absurd hc (by change (1#64 : BitVec 64) ≠ 0#64; decide)),
        fun hc => absurd hc (by decide), fun _ => by change (1#64 : BitVec 64) ≠ 0#64; decide, rfl,
        fun _ _ _ _ => rfl, fun _ => rfl⟩
    have hh2 : addBinHdr h h.trail_end h.unassigned h.unflushed wlen2 wu2 h.num_binary 1#64
        h.inconsistent h.q_search_idx h.q_search_stamp h.q_first h.q_last h.heap_len = h2 :=
      addBinHdr_push2_oom h wlen1 wu1 wlen2 wu2 1#64
    rw [← hh2] at hm'' hpost
    exact hQ 2#64 _ _ _ _ _ _ _ _ _ _ _ _ _ vs2 m' hpost hm''
  · intro hlt_a hlt_b _ _ wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2
      flags' glue_used' m' hfl hgu hgu_oth hpost1 hpost2 hm'
    let h1 := pushWatchHdr h wlen1 wu1
    let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
    let h2 := pushWatchHdr h1 wlen2 wu2
    let h3 := h2.set_num_binary (h2.num_binary + 1#64)
    let vs3 := { vs with
      watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
      flags := flags', glue_used := glue_used' }
    have hm'' : (Eq (h3.At hp) ⋆ ArrSet h3 addBinArrs vs3 ⋆ R) m' := by
      simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm'
    have hlen3 := addBinArrs_lens_push (h := h) (h' := h3) hok.arr_lens rfl rfl
      hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1 hfl hgu
    have htr3 : ClauseTrailOk F0 F_cur h3 vs3 := { hok.trail_ok with }
    have hok3 : AddBinOk F0 F_cur h3 vs3 :=
      ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hpost2.1, hok.trail_end_le,
        hok.propagated_le, hok.cur_level_zero, hlen3, htr3, hpost2.2.2.2.2.1⟩
    have hun3 : ∀ x, x ∉ addBinArrs → vs3 x = vs x := fun x hx => by
      dsimp only [vs3, ArrVals.get]; cases x <;> first | rfl | exact absurd (by decide) hx
    have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by
      have := hok.max_vars_lt; unfold dimacsBound at this; omega
    have hcv_le := hok.cur_vars_le
    have hb_prop := bv32_tag_bin_props (l := b) (by omega)
    have ha_prop := bv32_tag_bin_props (l := a) (by omega)
    have hok1_p := hpost1.2.2.2.2.2.2.1 rfl
    have hok2_p := hpost2.2.2.2.2.2.2.1 rfl
    have hw1_ext : WatchBinExtendOk F_cur h vs vs1 :=
      watchBinExtendOk_of_push_bin hpost1.2.2.2.2.2.1 hok1_p.2.2.1 hok1_p.2.2.2.1 hok1_p.2.2.2.2.1
        hb_prop.2.1 hb_prop.1 (by rw [hb_prop.2.2]; exact hlt_b)
        (by rw [hb_prop.2.2]; exact hent hlt_a hlt_b)
    let vs2w : ArrVals :=
      { vs1 with
        watch_vec := wvec2
        watch_stk := wstk2
        wsort := wsort2 }
    have hw2_ext : WatchBinExtendOk F_cur h1 vs1 vs2w :=
      watchBinExtendOk_of_push_bin hpost2.2.2.2.2.2.1 hok2_p.2.2.1 hok2_p.2.2.2.1 hok2_p.2.2.2.2.1
        ha_prop.2.1 ha_prop.1 (by rw [ha_prop.2.2]; exact hlt_a)
        (by rw [ha_prop.2.2]; exact entails_swap2 (hent hlt_a hlt_b))
    have hw12 := watchBinExtendOk_trans (hcv := rfl) hw1_ext hw2_ext
    have hw_eq : WatchBinExtendOk F_cur h vs vs3 := hw12
    have hpost : AddBinPost F0 F_cur h h3 vs vs3 1#64 :=
      ⟨Or.inr (Or.inl rfl), hok3, hun3, hw_eq, id,
        fun hc => absurd hc (by decide), fun hc => absurd hc (by decide),
        hgu_oth 23 (by decide) (by decide) (by decide), hgu_oth, fun _ => rfl⟩
    have hh3 : addBinHdr h h.trail_end h.unassigned h.unflushed wlen2 wu2
        (h2.num_binary + 1#64) h.oom h.inconsistent
        h.q_search_idx h.q_search_stamp h.q_first h.q_last h.heap_len = h3 :=
      addBinHdr_push2_nb h wlen1 wu1 wlen2 wu2 (h2.num_binary + 1#64)
    rw [← hh3] at hm'' hpost
    exact hQ 1#64 _ _ _ _ _ _ _ _ _ _ _ _ _ vs3 m' hpost hm''

end LeanQbe.T.Examples.Kissat.Proofs.Clause
