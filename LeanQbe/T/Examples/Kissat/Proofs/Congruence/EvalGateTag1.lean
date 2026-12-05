/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Gate Re-Evaluation XOR-Gate WP (`EvalGateTag1`)

Proves `ev_tag1_wp` for V2 `evTag1Expr` (XOR gate literal substitution, value/parity folding,
LHS rewrite, optional `kissat_sort_u32`, adjacent pair cancellation, unit/equiv folding, and
in-place scratch rewrite + padding), plus `EvCoreOkGarb` and `ev_finish_garb_wp` for the
deferred garbage-flag write in `evFinishExpr`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 1. Pure XOR-Fold & BitVec Lemmas -/

private theorem t1_bv32_and_not1_lt {x : BitVec 32} {cv : Nat} (hx : x.toNat < 2 * cv) :
    (x &&& ~~~1#32).toNat < 2 * cv := by
  rcases mh_bv32_and_not1_xor_eq x with ⟨h, _⟩ | ⟨h, _⟩
  · omega
  · rw [h, litNeg_eq]; split <;> omega

private theorem t1_xor_fl_lt {x fl : BitVec 32} {cv : Nat}
    (hx : x.toNat < 2 * cv) (hfl : fl = 0#32 ∨ fl = 1#32) :
    (x ^^^ fl).toNat < 2 * cv := by
  rcases hfl with rfl | rfl
  · simpa using hx
  · rw [cg_bv32_xor1_eq_litNeg, litNeg_eq]; split <;> omega

private theorem t1_take_one {α : Type} (xs : List α) (h0 : 0 < xs.length) :
    xs.take 1 = [xs[0]'h0] := by
  rcases xs with _ | ⟨a, as⟩
  · cases h0
  · rfl

private theorem t1_xor_bit0_flip_decide (fl x : BitVec 32)
    (hfl : fl = 0#32 ∨ fl = 1#32) :
    decide ((fl ^^^ (x &&& 1#32)) = 1#32) =
      (decide (fl = 1#32) != decide ((x &&& 1#32) = 1#32)) := by
  rcases hfl with rfl | rfl <;> rcases ev_bv32_and1_eq01 x with h | h <;> simp [h]

private theorem t1_xor_eval_bit0_step (α : Nat → Bool) (fl x : BitVec 32)
    (hfl : fl = 0#32 ∨ fl = 1#32) :
    (evalLitVal α (x &&& ~~~1#32).toNat != decide ((fl ^^^ (x &&& 1#32)) = 1#32)) =
      (evalLitVal α x.toNat != decide (fl = 1#32)) := by
  rw [ev_xor_bit0_eval, t1_xor_bit0_flip_decide fl x hfl]
  cases evalLitVal α x.toNat <;> cases decide (fl = 1#32) <;>
    cases decide ((x &&& 1#32) = 1#32) <;> rfl

private theorem t1_xor_eval_flip_lhs (α : Nat → Bool) (lhs fl : BitVec 32)
    (hfl : fl = 0#32 ∨ fl = 1#32) :
    evalLitVal α (lhs ^^^ fl).toNat = (evalLitVal α lhs.toNat != decide (fl = 1#32)) := by
  rcases hfl with rfl | rfl
  · simp
  · rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]; simp

private theorem t1_xor_take_set_append (α : Nat → Bool) {xs : List (BitVec 32)} {n : Nat}
    {v : BitVec 32} (hn : n < xs.length) :
    xorEvalList α (((xs.set n v).take (n + 1)).map BitVec.toNat) =
      (xorEvalList α ((xs.take n).map BitVec.toNat) != evalLitVal α v.toNat) := by
  have htake : (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
    apply List.ext_getElem
    · simp [List.length_take]; omega
    · intro j hj1 _
      simp only [List.length_take, List.length_set] at hj1
      by_cases hjn : j = n
      · subst hjn; simp [List.length_take, Nat.min_eq_left (by omega : j ≤ xs.length)]
      · have hj_lt : j < n := by omega
        rw [List.getElem_take, List.getElem_set_ne (by omega),
          List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
  rw [htake, List.map_append, List.map_cons, List.map_nil, xorEvalList_append,
    xorEvalList_cons, xorEvalList_nil, Bool.bne_false]

private theorem t1_xor_dedup_keep (α : Nat → Bool) {tmpd tmps : List (BitVec 32)}
    {ua si na : Nat} (hua : ua < tmpd.length) (hsi : si < na) (hna : na ≤ tmps.length)
    (heval : xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α ((tmpd.take ua).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop si).take (na - si)).map BitVec.toNat))) :
    xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α (((tmpd.set ua (tmps[si]'(by omega))).take (ua + 1)).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop (si + 1)).take (na - (si + 1))).map BitVec.toNat)) := by
  rw [t1_xor_take_set_append α hua]
  have hdrop : (tmps.drop si).take (na - si) =
      tmps[si]'(by omega) :: (tmps.drop (si + 1)).take (na - (si + 1)) := by
    rw [show na - si = (na - (si + 1)) + 1 by omega,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
  rw [heval, hdrop, List.map_cons, xorEvalList_cons]
  cases xorEvalList α ((tmpd.take ua).map BitVec.toNat) <;>
    cases evalLitVal α (tmps[si]'(by omega)).toNat <;>
    cases xorEvalList α (((tmps.drop (si + 1)).take (na - (si + 1))).map BitVec.toNat) <;> rfl

private theorem t1_xor_dedup_cancel (α : Nat → Bool) {tmpd tmps : List (BitVec 32)}
    {ua si na : Nat} (hsi1 : si + 1 < na) (hna : na ≤ tmps.length)
    (heq : tmps[si]'(by omega) = tmps[si + 1]'(by omega))
    (heval : xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α ((tmpd.take ua).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop si).take (na - si)).map BitVec.toNat))) :
    xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α ((tmpd.take ua).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop (si + 2)).take (na - (si + 2))).map BitVec.toNat)) := by
  have hdrop : (tmps.drop si).take (na - si) =
      tmps[si]'(by omega) :: tmps[si]'(by omega) ::
        (tmps.drop (si + 2)).take (na - (si + 2)) := by
    rw [show na - si = (na - (si + 2)) + 2 by omega,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, heq]
  rw [heval, hdrop, List.map_cons, List.map_cons, xorEvalList_dedup_adj]

private theorem t1_il_step_eval (α : Nat → Bool) {lhs fl r : BitVec 32} {ts rs : List Nat}
    (hfl : fl = 0#32 ∨ fl = 1#32)
    (hev : evalLitVal α lhs.toNat =
      ((xorEvalList α ts != (evalLitVal α r.toNat != xorEvalList α rs)) != decide (fl = 1#32))) :
    evalLitVal α lhs.toNat =
      (((xorEvalList α ts != evalLitVal α (r &&& ~~~1#32).toNat) != xorEvalList α rs) !=
        decide ((fl ^^^ (r &&& 1#32)) = 1#32)) := by
  have hs := t1_xor_eval_bit0_step α fl r hfl
  rw [hev]
  revert hs
  generalize xorEvalList α ts = a; generalize xorEvalList α rs = b
  generalize evalLitVal α r.toNat = c; generalize evalLitVal α (r &&& ~~~1#32).toNat = c'
  generalize decide (fl = 1#32) = d; generalize decide ((fl ^^^ (r &&& 1#32)) = 1#32) = d'
  intro hs
  cases a <;> cases b <;> cases c <;> cases c' <;> cases d <;> cases d' <;> simp_all

private theorem t1_vals_ne0_dom {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)}
    (hvs : CongValsSound F_cur cv vals) {l : BitVec 32} (hl : l.toNat < 2 * cv)
    (hlen : l.toNat < vals.length) (hne : BitVec.signExtend 32 (vals[l.toNat]'hlen) ≠ 0#32) :
    vals[l.toNat]'hlen = 1#8 ∨ vals[l.toNat]'hlen = 0xFF#8 := by
  have hget : vals[l.toNat]?.getD 0#8 = vals[l.toNat]'hlen := by
    rw [List.getElem?_eq_getElem hlen]; rfl
  rcases hvs.domain l.toNat hl with h0 | h1 | hff
  · rw [hget] at h0; exact absurd (by rw [h0]; decide) hne
  · left; rwa [hget] at h1
  · right; rwa [hget] at hff

private theorem t1_vals_gt0_true {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)}
    (hvs : CongValsSound F_cur cv vals) {l : BitVec 32} (hl : l.toNat < 2 * cv)
    (hlen : l.toNat < vals.length) (hne : BitVec.signExtend 32 (vals[l.toNat]'hlen) ≠ 0#32)
    (hgt : BitVec.slt 0#32 (BitVec.signExtend 32 (vals[l.toNat]'hlen)) = true) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α l.toNat = true := by
  rcases t1_vals_ne0_dom hvs hl hlen hne with h1 | hff
  · exact (ev_bv8_dom_eval hvs hl (by rw [List.getElem?_eq_getElem hlen, h1]; rfl)).1 rfl
  · rw [hff] at hgt; exact absurd hgt (by decide)

private theorem t1_vals_le0_false {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)}
    (hvs : CongValsSound F_cur cv vals) {l : BitVec 32} (hl : l.toNat < 2 * cv)
    (hlen : l.toNat < vals.length) (hne : BitVec.signExtend 32 (vals[l.toNat]'hlen) ≠ 0#32)
    (hle : BitVec.slt 0#32 (BitVec.signExtend 32 (vals[l.toNat]'hlen)) = false) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α l.toNat = false := by
  rcases t1_vals_ne0_dom hvs hl hlen hne with h1 | hff
  · rw [h1] at hle; exact absurd hle (by decide)
  · exact (ev_bv8_dom_eval hvs hl (by rw [List.getElem?_eq_getElem hlen, hff]; rfl)).2 rfl

private theorem t1_carve_tmp_vals {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m := by
  have hm1 := ev_carve_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp] at hm1
  change (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    array (t := i8) h.values vs.values) ⋆
    (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m at hm1
  framecalc using hm1

private theorem t1_pack_tmp_vals {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {t : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t ⋆
      array (t := i8) h.values vs.values ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .tmp_lits t) R m := by
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h [.tmp_lits, .values] (vs.set .tmp_lits t) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m := by
    rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp]
    change (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits ((vs.set .tmp_lits t).get .tmp_lits) ⋆
      array (t := i8) h.values ((vs.set .tmp_lits t).get .values)) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m
    rw [show (vs.set .tmp_lits t).get .tmp_lits = t from ArrVals.get_set_self vs .tmp_lits t,
      show (vs.set .tmp_lits t).get .values = vs.values from
        ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vs (by decide) t]
    framecalc using hm
  have hm2 := ev_overlay_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) rfl hm1
  dsimp only [EvHeap] at hm2 ⊢
  have heq : ArrSet h congEvalGateArrs (cgOverlay [.tmp_lits, .values] (vs.set .tmp_lits t) vs) =
      ArrSet h congEvalGateArrs (vs.set .tmp_lits t) :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ [.tmp_lits, .values]
      · exact cgOverlay_mem ha
      · rw [cgOverlay_not_mem ha,
          ArrVals.get_set_ne (a := .tmp_lits) (b := a) vs (fun h' => ha (by subst h'; simp)) t]
  rwa [heq] at hm2

private theorem t1_carve_scr_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m := by
  have hm1 := ev_carve_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide) hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp] at hm1
  change (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    array (t := i32) h.tmp_lits vs.tmp_lits) ⋆
    (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m at hm1
  framecalc using hm1

private theorem t1_pack_scr_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {s : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf s ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .scratch_buf s) R m := by
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h [.scratch_buf, .tmp_lits] (vs.set .scratch_buf s) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m := by
    rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp]
    change (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf
      ((vs.set .scratch_buf s).get .scratch_buf) ⋆
      array (t := i32) h.tmp_lits ((vs.set .scratch_buf s).get .tmp_lits)) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m
    rw [show (vs.set .scratch_buf s).get .scratch_buf = s from
        ArrVals.get_set_self vs .scratch_buf s,
      show (vs.set .scratch_buf s).get .tmp_lits = vs.tmp_lits from
        ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vs (by decide) s]
    framecalc using hm
  have hm2 := ev_overlay_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide) rfl hm1
  dsimp only [EvHeap] at hm2 ⊢
  have heq : ArrSet h congEvalGateArrs
      (cgOverlay [.scratch_buf, .tmp_lits] (vs.set .scratch_buf s) vs) =
      ArrSet h congEvalGateArrs (vs.set .scratch_buf s) :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ [.scratch_buf, .tmp_lits]
      · exact cgOverlay_mem ha
      · rw [cgOverlay_not_mem ha,
          ArrVals.get_set_ne (a := .scratch_buf) (b := a) vs (fun h' => ha (by subst h'; simp)) s]
  rwa [heq] at hm2

/-! ## 2. Deferred-Garbage Invariant (`EvCoreOkGarb`) & Sub-Block Wrappers -/

/-- `EvCoreOk` holds once gate `g_n`'s meta word `scr[g_n + 1]` has `congGarbFlag` OR-ed in.
Used after V2 XOR-gate rewrites `scr[g_n] := lhs ^ flip` before deciding whether the gate
reduces to a unit/equiv (`nh = false`, marked garbage in `evFinishExpr`) or rewrites its
arguments (`nh = true`, restoring full `EvCoreOk`). -/
public def EvCoreOkGarb (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0
    (vs.set .scratch_buf
      (vs.scratch_buf.set (g_n + 1)
        ((vs.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag)))

public theorem evCoreOkGarb_of_evCoreOk {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) :
    EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs := by
  have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  rcases hgat with ⟨_, mword, _, _, hm1, _⟩
  unfold EvCoreOkGarb
  rw [hm1, Option.getD_some]
  exact evCoreOk_set_garb hok hm1

public theorem evCoreOkGarb_cfg {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) : h0.CfgEq h := by
  unfold EvCoreOkGarb at hok; exact hok.1.hdr.cfg

private theorem t1_congGarbFlag_fields (m : BitVec 32) :
    ((m ||| congGarbFlag) >>> 28 = m >>> 28) ∧
    ((m ||| congGarbFlag) &&& 0x08000000#32 = m &&& 0x08000000#32) ∧
    congGateArity (m ||| congGarbFlag) = congGateArity m ∧
    congGateStride (m ||| congGarbFlag) = congGateStride m ∧
    ((m ||| congGarbFlag) &&& congGarbFlag) ≠ 0#32 := by
  have h28 : (m ||| congGarbFlag) >>> 28 = m >>> 28 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, congGarbFlag, Nat.shiftRight_or_distrib]
    change m.toNat >>> 28 ||| 0 = m.toNat >>> 28; simp
  have h27 : (m ||| congGarbFlag) &&& 0x08000000#32 = m &&& 0x08000000#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& 0x08000000#32) = 0#32 from by decide, BitVec.or_zero]
  have h26m : (m ||| congGarbFlag) &&& 0x03FFFFFF#32 = m &&& 0x03FFFFFF#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& 0x03FFFFFF#32) = 0#32 from by decide, BitVec.or_zero]
  have hff : (m ||| congGarbFlag) &&& 0xFF#32 = m &&& 0xFF#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& 0xFF#32) = 0#32 from by decide, BitVec.or_zero]
  have har : congGateArity (m ||| congGarbFlag) = congGateArity m := by
    unfold congGateArity; rw [h28, h26m, hff]
  have hst : congGateStride (m ||| congGarbFlag) = congGateStride m := by
    unfold congGateStride; rw [h27, har]
  have hnz : ((m ||| congGarbFlag) &&& congGarbFlag) ≠ 0#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& congGarbFlag) = 0x04000000#32 from by decide]
    intro h0
    have := congrArg (fun v : BitVec 32 => v.getLsbD 26) h0
    simp at this
  exact ⟨h28, h27, har, hst, hnz⟩

private theorem t1_arrVals_set_scr_idem (vs : ArrVals) (s1 s2 : List (BitVec 32)) :
    (vs.set .scratch_buf s1).set .scratch_buf s2 = vs.set .scratch_buf s2 :=
  ArrVals.ext fun a => by cases a <;> rfl

private theorem t1_arrVals_set_scr_self (vs : ArrVals) (s : List (BitVec 32)) :
    (vs.set .scratch_buf s).set .scratch_buf vs.scratch_buf = vs :=
  ArrVals.ext fun a => by cases a <;> rfl

private theorem t1_arrVals_set_tmp_scr_comm (vs : ArrVals) (t s : List (BitVec 32)) :
    (vs.set .tmp_lits t).set .scratch_buf s = (vs.set .scratch_buf s).set .tmp_lits t :=
  ArrVals.ext fun a => by cases a <;> rfl

private theorem evCoreOkGarb_of_set_lhs {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {mword lhs1 : BitVec 32}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hs1 : vs.scratch_buf[g_n + 1]? = some mword)
    (hlhs1 : lhs1.toNat < 2 * h0.cur_vars.toNat) :
    EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf (vs.scratch_buf.set g_n lhs1)) := by
  have hlen := hok.1.arr_lens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen
  have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  rcases hgat with ⟨_, m', eff_a, h0_g, h1_g, _, hbd, hst_m, hcv_a, ha, heff, hfl, hsent,
    hrhs, _⟩
  rcases Option.some.inj (h1_g.symm.trans hs1) with rfl
  obtain ⟨h28, h27, har, hstr, hnz⟩ := t1_congGarbFlag_fields m'
  have hgn1_lt : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp h1_g).1
  have hgn_lt : g_n < vs.scratch_buf.length := by omega
  let s1 := vs.scratch_buf.set g_n lhs1
  have hs1_m : s1[g_n + 1]?.getD 0#32 = m' := by
    rw [show s1[g_n + 1]? = vs.scratch_buf[g_n + 1]? from List.getElem?_set_ne (by omega),
      hs1, Option.getD_some]
  let scr' := s1.set (g_n + 1) (m' ||| congGarbFlag)
  have hgat' : CongGateAt maxA F_cur h.cur_vars.toNat scr' g_len g_n := by
    refine ⟨lhs1, m' ||| congGarbFlag, eff_a, ?_, ?_, hok.1.hdr.cur_vars ▸ hlhs1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hng => absurd hng hnz⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hgn_lt]
    · exact List.getElem?_set_self (by simp [s1]; omega)
    · rw [hstr]; exact hbd
    · rw [har, hstr]; exact hst_m
    · rw [har]; exact hcv_a
    · rw [har]; exact ha
    · rw [har]; exact heff
    · rw [h27, h28, har]; exact hfl
    · rw [har]; intro hlt
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hsent hlt
    · intro k hk
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hrhs k hk
  have hrew := evCoreOk_rewrite_g hok (by simp [scr', s1, hlen])
    (fun idx hdis => by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
    (by
      rw [List.getElem?_set_self (by simp [s1]; omega), Option.getD_some,
        hs1, Option.getD_some, hstr])
    (by
      rw [List.getElem?_set_self (by simp [s1]; omega), Option.getD_some, har]
      have h := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
      rwa [hs1, Option.getD_some] at h)
    hgat'
  unfold EvCoreOkGarb
  rw [show (vs.set .scratch_buf s1).scratch_buf = s1 from rfl, hs1_m, t1_arrVals_set_scr_idem]
  exact hrew

private theorem evCoreOkGarb_tmp {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in tmp' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hlen : tmp'.length = h.max_vars.toNat) :
    EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .tmp_lits tmp') := by
  unfold EvCoreOkGarb at hok ⊢
  rw [show (vs.set .tmp_lits tmp').scratch_buf = vs.scratch_buf from
      ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vs (by decide) tmp',
    t1_arrVals_set_tmp_scr_comm]
  exact evCoreOk_tmp hok hlen

private theorem evCoreOk_of_garb_unsat {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {mword : BitVec 32}
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hmw : vs.scratch_buf[g_n + 1]? = some mword)
    (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vs.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vs.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (huns : (cnfOfClauses F_cur).Unsat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs := by
  unfold EvCoreOkGarb at hok
  rw [hmw, Option.getD_some] at hok
  have hlen_g := hok.1.arr_lens .scratch_buf (by decide)
  change (vs.scratch_buf.set (g_n + 1) (mword ||| congGarbFlag)).length = h.scratch_cap.toNat
    at hlen_g
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := by simpa using hlen_g
  have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  rcases hgat with ⟨lhs', mw', eff0, h0_g, h1_g, hlhs', hbd, hst_m, hcv_a, ha, heff, hfl,
    hsent, hrhs, _⟩
  have hscr_g_eq : (vs.set .scratch_buf
      (vs.scratch_buf.set (g_n + 1) (mword ||| congGarbFlag))).scratch_buf =
      vs.scratch_buf.set (g_n + 1) (mword ||| congGarbFlag) := rfl
  rw [hscr_g_eq] at h0_g h1_g hsent hrhs
  have hgn1_lt : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp hmw).1
  have hmw_eq : mw' = mword ||| congGarbFlag := by
    have h1 := List.getElem?_set_self (a := mword ||| congGarbFlag) hgn1_lt
    exact Option.some.inj (h1_g.symm.trans h1)
  subst hmw_eq
  obtain ⟨h28, h27, har, hstr, _⟩ := t1_congGarbFlag_fields mword
  rw [har] at heff hsent
  have heff2 : 2 ≤ eff0 := by
    rcases Nat.lt_or_ge eff0 2 with hlt | hge
    · exfalso
      have hlt_a : eff0 < congGateArity mword := by omega
      have hs := hsent hlt_a
      rw [List.getElem?_set_ne (by omega)] at hs
      have hcases : eff0 = 0 ∨ eff0 = 1 := by omega
      rcases hcases with rfl | rfl
      · exact hns0 (by simpa using hs)
      · exact hns1 (by simpa using hs)
    · exact hge
  have hgat' : CongGateAt maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len g_n := by
    refine ⟨lhs', mword, eff0, ?_, hmw, hlhs', ?_, ?_, ?_, ?_, heff, ?_, ?_, ?_, ?_⟩
    · rwa [List.getElem?_set_ne (by omega)] at h0_g
    · rwa [hstr] at hbd
    · rwa [har, hstr] at hst_m
    · rwa [har] at hcv_a
    · rwa [har] at ha
    · rw [← h27, ← h28, ← har]; exact hfl
    · intro hlt; have hs := hsent hlt; rwa [List.getElem?_set_ne (by omega)] at hs
    · intro k hk; have hr := hrhs k hk; rwa [List.getElem?_set_ne (by omega)] at hr
    · intro _
      exact ⟨heff2, Or.inr (Or.inl ⟨htag, har_lo, har_hi, fun α hα => by
        unfold CNF.Sat at hα; rw [huns α] at hα; exact Bool.noConfusion hα⟩)⟩
  have hrew := evCoreOk_rewrite_g hok hlen
    (fun idx hdis => (List.getElem?_set_ne (by omega)).symm)
    (by
      rw [hmw, Option.getD_some,
        show ((vs.set .scratch_buf (vs.scratch_buf.set (g_n + 1)
          (mword ||| congGarbFlag))).scratch_buf)[g_n + 1]? = some (mword ||| congGarbFlag) from
          List.getElem?_set_self hgn1_lt,
        Option.getD_some, hstr])
    (by
      rw [hmw, Option.getD_some, ← har]
      have h := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
      rwa [show ((vs.set .scratch_buf (vs.scratch_buf.set (g_n + 1)
          (mword ||| congGarbFlag))).scratch_buf)[g_n + 1]? = some (mword ||| congGarbFlag) from
          List.getElem?_set_self hgn1_lt, Option.getD_some] at h)
    hgat'
  rwa [t1_arrVals_set_scr_self] at hrew

private theorem t1_ctrlLayout_set_pre {h : FullHdr} {scr : List (BitVec 32)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {v : BitVec 32}
    (hg_lt : g_n + 1 < g_len)
    (hlay : CongCtrlLayout h scr g_len ctrl_off o b t i q ht_off ht_sz) :
    CongCtrlLayout h (scr.set (g_n + 1) v) g_len ctrl_off o b t i q ht_off ht_sz := by
  have hlay' := hlay
  rcases hlay with ⟨_, _, _, hgl, _, _, _, _, _, _, _, _, ho_pos, _, _, _,
    hqo, _, _, _, _, _, _, hql_le, hqok⟩
  have hne : ∀ idx, ctrl_off ≤ idx → (scr.set (g_n + 1) v)[idx]? = scr[idx]? :=
    fun idx hi => List.getElem?_set_ne (by omega)
  exact congCtrlLayout_same_tail hlay' (by simp)
    (by rw [hne (ctrl_off + 5) (by omega)]; exact hql_le)
    (fun j _ _ => hne (ctrl_off + j) (by omega))
    (fun k hk => by
      rw [hne (ctrl_off + 5) (by omega)] at hk
      have hmd := Nat.mod_lt ((scr[ctrl_off + 4]?.getD 0#32).toNat + k) ho_pos
      rw [hne (ctrl_off + 4) (by omega),
        hne (q + ((scr[ctrl_off + 4]?.getD 0#32).toNat + k) % o) (by omega)]
      exact hqok k hk)

private theorem t1_ctrlLayout_un_pre {h : FullHdr} {scr : List (BitVec 32)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {v : BitVec 32}
    (hg_lt : g_n + 1 < g_len)
    (hlay : CongCtrlLayout h (scr.set (g_n + 1) v) g_len ctrl_off o b t i q ht_off ht_sz) :
    CongCtrlLayout h scr g_len ctrl_off o b t i q ht_off ht_sz := by
  have hlay' := hlay
  rcases hlay with ⟨_, _, _, hgl, _, _, _, _, _, _, _, _, ho_pos, _, _, _,
    hqo, _, _, _, _, _, _, hql_le, hqok⟩
  have hne : ∀ idx, ctrl_off ≤ idx → scr[idx]? = (scr.set (g_n + 1) v)[idx]? :=
    fun idx hi => (List.getElem?_set_ne (by omega)).symm
  exact congCtrlLayout_same_tail hlay' (by simp)
    (by rw [hne (ctrl_off + 5) (by omega)]; exact hql_le)
    (fun j _ _ => hne (ctrl_off + j) (by omega))
    (fun k hk => by
      rw [hne (ctrl_off + 5) (by omega)] at hk
      have hmd := Nat.mod_lt (((scr.set (g_n + 1) v)[ctrl_off + 4]?.getD 0#32).toNat + k) ho_pos
      rw [hne (ctrl_off + 4) (by omega),
        hne (q + (((scr.set (g_n + 1) v)[ctrl_off + 4]?.getD 0#32).toNat + k) % o) (by omega)]
      exact hqok k hk)

private theorem ev_unit_garb_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {mword lit next_ep : BitVec 32} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hmw : vs.scratch_buf[g_n + 1]? = some mword)
    (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vs.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vs.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evUnitExpr hp lit next_ep chgVal k) m := by
  unfold evUnitExpr
  let vs_g := vs.set .scratch_buf
    (vs.scratch_buf.set (g_n + 1) ((vs.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag))
  have hok_g : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs_g := hok
  have hun_uf : ∀ a ∈ congUnitFoldArrs, vs_g a = vs a := fun a ha =>
    ArrVals.get_set_ne vs (fun h => by subst h; exact absurd ha (by decide)) _
  have hlen_uf : ArrLensOk h congUnitFoldArrs vs := fun a ha => by
    rw [← hun_uf a ha]; exact hok_g.1.arr_lens a (congUnitFoldArrs_sub_evalGate ha)
  have hcore_vs : CongDenseCore F0 F_cur h vs :=
    cg_congDenseCore_congr hok_g.1.core rfl rfl rfl rfl rfl hok_g.1.core.cur_level_zero rfl rfl
      hok_g.1.core.witness.inconsistent_sound
      (hun_uf .values (by decide)).symm (hun_uf .level (by decide)).symm
      (hun_uf .reason (by decide)).symm (hun_uf .trail (by decide)).symm
      (hun_uf .trail_pos (by decide)).symm (hun_uf .frame_trail (by decide)).symm
      (hun_uf .arena (by decide)).symm (hun_uf .watch_vec (by decide)).symm
      (hun_uf .watch_stk (by decide)).symm
  have hrepr_vs : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr := by
    rw [show vs.repr = vs_g.repr from (hun_uf .repr (by decide)).symm]; exact hok_g.1.repr_inv
  have hm_sub := ev_carve_heap congUnitFoldArrs_sub_evalGate congUnitFoldArrs_nodup hm
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hUnit
      refine ⟨F0, F_cur, h, vs, _, hlen_uf, hcore_vs, hrepr_vs,
        Or.inr ⟨hok_g.1.hdr.cur_vars ▸ hlit.1, hlit.2⟩, hm_sub, ?_⟩
      intro r h' vs_uf m' hcfg hlen_uf' hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
        hrepr' _ hr2 hm'
      have hhdr : UnitHdrFrame h h' :=
        ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩
      have hrefs_g : arenaClauseRefs vs_uf.arena h'.arena_len.toNat =
          arenaClauseRefs vs_g.arena h.arena_len.toNat := by
        rw [show vs_g.arena = vs.arena from hun_uf .arena (by decide)]; exact hrefs'
      have hst_g' := cg_coreState_of_unitFold hok_g.1 hhdr hlen_uf' hdc' hrefs_g hrepr'
      have hok_g' := evCoreOk_of_coreState hok_g hst_g'
        (cgOverlay_not_mem (a := .lit_mark) (by decide))
        (cgOverlay_not_mem (a := .scratch_buf) (by decide))
      let vs' := cgOverlay congUnitFoldArrs vs_uf vs
      have hscr_eq : vs'.scratch_buf = vs.scratch_buf :=
        cgOverlay_not_mem (a := .scratch_buf) (by decide)
      let scr'_g := vs'.scratch_buf.set (g_n + 1)
        ((vs'.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag)
      have hov_comm : cgOverlay congUnitFoldArrs vs_uf vs_g = vs'.set .scratch_buf scr'_g := by
        apply ArrVals.ext; intro a
        by_cases ha : a = .scratch_buf
        · subst ha
          change (cgOverlay congUnitFoldArrs vs_uf vs_g) .scratch_buf = _
          rw [cgOverlay_not_mem (a := .scratch_buf) (by decide)]
          change vs_g.scratch_buf = scr'_g
          dsimp only [scr'_g]; rw [hscr_eq]; rfl
        · change (cgOverlay congUnitFoldArrs vs_uf vs_g) a = (vs'.set .scratch_buf scr'_g) a
          have hset_r : (vs'.set .scratch_buf scr'_g) a = vs' a := by
            cases a <;> first | exact absurd rfl ha | rfl
          have hset_l : vs_g a = vs a := by
            cases a <;> first | exact absurd rfl ha | rfl
          rw [hset_r]
          by_cases hm_a : a ∈ congUnitFoldArrs
          · rw [cgOverlay_mem hm_a, cgOverlay_mem hm_a]
          · rw [cgOverlay_not_mem hm_a, cgOverlay_not_mem hm_a, hset_l]
      have hok' : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
          scr0 scr_in h0 h' vs0 vs' := by
        unfold EvCoreOkGarb; rwa [← hov_comm]
      have hm_pack := ev_overlay_heap congUnitFoldArrs_sub_evalGate congUnitFoldArrs_nodup hcfg hm'
      sym =>
        fsteps_nogrp
        · ftactic =>
            have h2 := hr2 hc
            have huns_cur : (cnfOfClauses F_cur).Unsat := hdc'.witness.inconsistent_sound h2.1
            have hok_full := evCoreOk_of_garb_unsat hok'
              (by rw [hscr_eq]; exact hmw) htag har_lo har_hi
              (by rw [hscr_eq]; exact hns0) (by rw [hscr_eq]; exact hns1) huns_cur
            exact hQ2 h' vs' m' hok_full h2.2 hm_pack
        · ftactic =>
            refine wp_join_group (ts := [.bool])
              (fun (p, ()) m'' => (p = true ∨ p = chgVal.val) ∧ m'' = m')
              (fun _ ⟨p, _⟩ m'' ⟨hp', hm''⟩ => by
                subst m''; exact hk p h' vs' m' hp' hok' hm_pack)
              (fun J hJ => by
                sym =>
                  fsteps
                  · ftactic => exact ⟨Or.inl rfl, rfl⟩
                  · ftactic => exact ⟨Or.inr rfl, rfl⟩)

private theorem ev_equiv_garb_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {mword a b_lit next_ep : BitVec 32} {ctrl64 : BitVec 64} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctrl : ctrl64.toNat = ctrl_off)
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hmw : vs.scratch_buf[g_n + 1]? = some mword)
    (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vs.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vs.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (ha : a.toNat < 2 * h0.cur_vars.toNat) (hb : b_lit.toNat < 2 * h0.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) a.toNat b_lit.toNat)
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evEquivExpr hp ctrl64 a b_lit next_ep chgVal k) m := by
  subst hctrl; unfold evEquivExpr
  let vs_g := vs.set .scratch_buf
    (vs.scratch_buf.set (g_n + 1) ((vs.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag))
  have hok_g : EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs_g := hok
  have hgat_g := congGateSeqOk_at_of_inSeq hok_g.2.2.2.1 hok_g.2.2.2.2.1
  have hgn1_gl : g_n + 1 < g_len := by have := congGateAt_end_le hgat_g; omega
  have hgl_ctrl : g_len ≤ ctrl64.toNat := hok_g.2.2.2.2.2.2.2.1.2.2.2.1
  have hlay_vs : CongCtrlLayout h vs.scratch_buf g_len ctrl64.toNat o b t i q ht_off ht_sz :=
    t1_ctrlLayout_un_pre hgn1_gl hok_g.2.2.2.2.2.2.2.1
  have hsc_len_vs : vs.scratch_buf.length = h.scratch_cap.toNat := by
    have h1 := hok_g.1.arr_lens .scratch_buf (by decide)
    change (vs.scratch_buf.set (g_n + 1) _).length = h.scratch_cap.toNat at h1
    simpa using h1
  have hun_ee : ∀ c, c ≠ .scratch_buf → vs_g c = vs c := fun c hc => ArrVals.get_set_ne vs hc _
  have hlen_ee : ArrLensOk h congEvalEquivArrs vs := fun c hc => by
    by_cases hs : c = .scratch_buf
    · subst hs; exact hsc_len_vs
    · rw [← hun_ee c hs]; exact hok_g.1.arr_lens c (congEvalEquivArrs_sub_evalGate hc)
  have hcore_vs : CongDenseCore F0 F_cur h vs :=
    cg_congDenseCore_congr hok_g.1.core rfl rfl rfl rfl rfl hok_g.1.core.cur_level_zero rfl rfl
      hok_g.1.core.witness.inconsistent_sound
      (hun_ee .values (by decide)).symm (hun_ee .level (by decide)).symm
      (hun_ee .reason (by decide)).symm (hun_ee .trail (by decide)).symm
      (hun_ee .trail_pos (by decide)).symm (hun_ee .frame_trail (by decide)).symm
      (hun_ee .arena (by decide)).symm (hun_ee .watch_vec (by decide)).symm
      (hun_ee .watch_stk (by decide)).symm
  have hrepr_vs : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr := by
    rw [show vs.repr = vs_g.repr from (hun_ee .repr (by decide)).symm]; exact hok_g.1.repr_inv
  have hm_sub := ev_carve_heap congEvalEquivArrs_sub_evalGate congEvalEquivArrs_nodup hm
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hEquiv
      refine ⟨F0, F_cur, h, vs, g_len, ht_off, ht_sz, _, hlen_ee, hcore_vs, hrepr_vs,
        hok_g.1.hdr.cur_vars ▸ ha, hok_g.1.hdr.cur_vars ▸ hb, heqv,
        Or.inr (Or.inr ⟨o, b, t, i, q, hlay_vs⟩), hm_sub, ?_⟩
      intro r h' vs_ee m' hcfg hlen_ee' hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
        hrepr' hq' _ hlay_eq _ hr2 hgu' hm'
      have hhdr : UnitHdrFrame h h' :=
        ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩
      obtain ⟨p0, p1, p2, p3, p4, p6, p7, p8, p9, p10, p11, hfr_ee⟩ := hlay_eq o b t i q hlay_vs
      rcases hlay_vs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hqo, hoi, hit, _, _, _, _, _, _⟩
      have hpre_ee : ∀ idx < g_len, vs_ee.scratch_buf[idx]? = vs.scratch_buf[idx]? :=
        fun idx hidx => hfr_ee idx (by omega) (by omega) (by omega)
      have hmw' : vs_ee.scratch_buf[g_n + 1]? = some mword := (hpre_ee (g_n + 1) hgn1_gl).trans hmw
      let scr_ee_g := vs_ee.scratch_buf.set (g_n + 1)
        ((vs_ee.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag)
      let vs_ee_g := vs_ee.set .scratch_buf scr_ee_g
      have hlen_eeg : ArrLensOk h' congEvalEquivArrs vs_ee_g := fun c hc => by
        by_cases hs : c = .scratch_buf
        · subst hs
          have h1 := hlen_ee' .scratch_buf (by decide)
          change vs_ee.scratch_buf.length = h'.scratch_cap.toNat at h1
          change scr_ee_g.length = h'.scratch_cap.toNat
          simp [scr_ee_g, h1]
        · have h1 := hlen_ee' c hc
          cases c <;> first | exact absurd rfl hs | exact h1
      have hcore_eeg : CongDenseCore F0 F_cur h' vs_ee_g :=
        cg_congDenseCore_congr hdc' rfl rfl rfl rfl rfl hdc'.cur_level_zero rfl rfl
          hdc'.witness.inconsistent_sound
          (ArrVals.get_set_ne (b := .values) vs_ee (by decide) _)
          (ArrVals.get_set_ne (b := .level) vs_ee (by decide) _)
          (ArrVals.get_set_ne (b := .reason) vs_ee (by decide) _)
          (ArrVals.get_set_ne (b := .trail) vs_ee (by decide) _)
          (ArrVals.get_set_ne (b := .trail_pos) vs_ee (by decide) _)
          (ArrVals.get_set_ne (b := .frame_trail) vs_ee (by decide) _)
          (ArrVals.get_set_ne (b := .arena) vs_ee (by decide) _)
          (ArrVals.get_set_ne (b := .watch_vec) vs_ee (by decide) _)
          (ArrVals.get_set_ne (b := .watch_stk) vs_ee (by decide) _)
      have hq_g' : CongQueueCtx h' vs_ee_g.scratch_buf g_len ctrl64.toNat ht_off ht_sz := by
        rcases hq' with hz | hcap | ⟨o2, b2, t2, i2, q2, hlay2⟩
        · exact Or.inl hz
        · exact Or.inr (Or.inl hcap)
        · exact Or.inr (Or.inr ⟨o2, b2, t2, i2, q2, t1_ctrlLayout_set_pre hgn1_gl hlay2⟩)
      have hlay_eq_g : vs_ee_g.scratch_buf[ctrl64.toNat]? = some (BitVec.ofNat 32 o) ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 1]? = some (BitVec.ofNat 32 b) ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 2]? = some (BitVec.ofNat 32 i) ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 3]? = some (BitVec.ofNat 32 q) ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 4]? = vs_g.scratch_buf[ctrl64.toNat + 4]? ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 8]? = vs_g.scratch_buf[ctrl64.toNat + 8]? ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 9]? = some (BitVec.ofNat 32 t) ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 10]? = vs_g.scratch_buf[ctrl64.toNat + 10]? ∧
          vs_ee_g.scratch_buf[ctrl64.toNat + 11]? = vs_g.scratch_buf[ctrl64.toNat + 11]? ∧
          (∀ idx, idx ≠ ctrl64.toNat + 5 → ¬ (q ≤ idx ∧ idx < q + o) →
            ¬ (i ≤ idx ∧ idx < i + congInqWords h.cur_vars.toNat) →
            vs_ee_g.scratch_buf[idx]? = vs_g.scratch_buf[idx]?) := by
        have hgt : ∀ idx, ctrl64.toNat ≤ idx →
            vs_ee_g.scratch_buf[idx]? = vs_ee.scratch_buf[idx]? :=
          fun idx hi => List.getElem?_set_ne (by omega)
        have hgt0 : ∀ idx, ctrl64.toNat ≤ idx →
            vs_g.scratch_buf[idx]? = vs.scratch_buf[idx]? :=
          fun idx hi => List.getElem?_set_ne (by omega)
        refine ⟨(hgt _ (by omega)).trans p0, (hgt _ (by omega)).trans p1,
          (hgt _ (by omega)).trans p2, (hgt _ (by omega)).trans p3,
          (hgt _ (by omega)).trans (p4.trans (hgt0 _ (by omega)).symm),
          (hgt _ (by omega)).trans p6, (hgt _ (by omega)).trans p7,
          (hgt _ (by omega)).trans (p8.trans (hgt0 _ (by omega)).symm),
          (hgt _ (by omega)).trans p9,
          (hgt _ (by omega)).trans (p10.trans (hgt0 _ (by omega)).symm),
          (hgt _ (by omega)).trans (p11.trans (hgt0 _ (by omega)).symm), ?_⟩
        intro idx hn5 hnq hni
        by_cases hgn : idx = g_n + 1
        · subst hgn
          have h1 : g_n + 1 < vs_ee.scratch_buf.length := (List.getElem?_eq_some_iff.mp hmw').1
          have h2 : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp hmw).1
          change scr_ee_g[g_n + 1]? = (vs.scratch_buf.set (g_n + 1) _)[g_n + 1]?
          rw [List.getElem?_set_self h1, List.getElem?_set_self h2, hmw', hmw]
        · change scr_ee_g[idx]? = (vs.scratch_buf.set (g_n + 1) _)[idx]?
          rw [List.getElem?_set_ne (Ne.symm hgn), List.getElem?_set_ne (Ne.symm hgn)]
          exact hfr_ee idx hn5 hnq hni
      have hrefs_g : arenaClauseRefs vs_ee_g.arena h'.arena_len.toNat =
          arenaClauseRefs vs_g.arena h.arena_len.toNat := by
        rw [show vs_ee_g.arena = vs_ee.arena from
            ArrVals.get_set_ne (b := .arena) vs_ee (by decide) _,
          show vs_g.arena = vs.arena from hun_ee .arena (by decide)]
        exact hrefs'
      have hrepr_g : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_ee_g.repr := by
        rw [show vs_ee_g.repr = vs_ee.repr from
            ArrVals.get_set_ne (b := .repr) vs_ee (by decide) _]; exact hrepr'
      have hgu_g : vs_ee_g.glue_used[23]? = vs_g.glue_used[23]? := by
        rw [show vs_ee_g.glue_used = vs_ee.glue_used from
            ArrVals.get_set_ne (b := .glue_used) vs_ee (by decide) _,
          show vs_g.glue_used = vs.glue_used from hun_ee .glue_used (by decide)]
        exact hgu'
      have hok_g' :=
        evCoreOk_evalEquiv hok_g hhdr hlen_eeg hcore_eeg hrefs_g hrepr_g hq_g' hlay_eq_g hgu_g
      let vs' := cgOverlay congEvalEquivArrs vs_ee vs
      have hscr_vs' : vs'.scratch_buf = vs_ee.scratch_buf :=
        cgOverlay_mem (a := .scratch_buf) (by decide)
      let scr'_g := vs'.scratch_buf.set (g_n + 1)
        ((vs'.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag)
      have hov_comm : cgOverlay congEvalEquivArrs vs_ee_g vs_g = vs'.set .scratch_buf scr'_g := by
        apply ArrVals.ext; intro c
        by_cases hc_s : c = .scratch_buf
        · subst hc_s
          change (cgOverlay congEvalEquivArrs vs_ee_g vs_g) .scratch_buf = _
          rw [cgOverlay_mem (a := .scratch_buf) (by decide)]
          change vs_ee_g.scratch_buf = scr'_g
          dsimp only [scr'_g]; rw [hscr_vs']; rfl
        · change (cgOverlay congEvalEquivArrs vs_ee_g vs_g) c = (vs'.set .scratch_buf scr'_g) c
          have hset_r : (vs'.set .scratch_buf scr'_g) c = vs' c := by
            cases c <;> first | exact absurd rfl hc_s | rfl
          have hset_ee : vs_ee_g c = vs_ee c := by
            cases c <;> first | exact absurd rfl hc_s | rfl
          have hset_g : vs_g c = vs c := by
            cases c <;> first | exact absurd rfl hc_s | rfl
          rw [hset_r]
          by_cases hm_c : c ∈ congEvalEquivArrs
          · rw [cgOverlay_mem hm_c, cgOverlay_mem hm_c, hset_ee]
          · rw [cgOverlay_not_mem hm_c, cgOverlay_not_mem hm_c, hset_g]
      have hok' : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl64.toNat o b t i q ht_off ht_sz
          scr0 scr_in h0 h' vs0 vs' := by
        unfold EvCoreOkGarb; rwa [← hov_comm]
      have hm_pack :=
        ev_overlay_heap congEvalEquivArrs_sub_evalGate congEvalEquivArrs_nodup hcfg hm'
      sym =>
        fsteps_nogrp
        · ftactic =>
            have h2 := hr2 hc
            have huns_cur : (cnfOfClauses F_cur).Unsat := hdc'.witness.inconsistent_sound h2.1
            have hgn_end : g_n + 2 + congGateStride mword ≤ g_len ∧
                congGateArity mword ≤ congGateStride mword := by
              have hgat' := congGateSeqOk_at_of_inSeq hok_g'.2.2.2.1 hok_g'.2.2.2.2.1
              have hbd' := congGateAt_end_le hgat'
              have hstr' : congGateStride (vs_ee_g.scratch_buf[g_n + 1]?.getD 0#32) =
                  congGateStride mword := by
                have h1 : g_n + 1 < vs_ee.scratch_buf.length :=
                  (List.getElem?_eq_some_iff.mp hmw').1
                change congGateStride (scr_ee_g[g_n + 1]?.getD 0#32) = _
                rw [List.getElem?_set_self h1, Option.getD_some, hmw', Option.getD_some]
                exact (t1_congGarbFlag_fields mword).2.2.2.1
              have hst_ge : congGateArity mword ≤ congGateStride mword := by
                unfold congGateStride; split
                · rcases hgat_g with ⟨_, mg, _, _, h1g, _, _, _, _, _, _, hfl_g, _, _, _⟩
                  have h1 : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp hmw).1
                  have hmg : mg = mword ||| congGarbFlag := Option.some.inj
                    (h1g.symm.trans (by
                      change (vs.scratch_buf.set (g_n + 1) _)[g_n + 1]? = _
                      rw [List.getElem?_set_self h1, hmw, Option.getD_some]))
                  subst hmg
                  have hne' : ((mword ||| congGarbFlag) &&& 0x08000000#32) ≠ 0#32 := by
                    rw [(t1_congGarbFlag_fields mword).2.1]; assumption
                  have := (hfl_g hne').2
                  rw [(t1_congGarbFlag_fields mword).2.2.1] at this; omega
                · exact Nat.le_refl _
              have hbd2 : g_n + 2 + congGateStride (vs_ee_g.scratch_buf[g_n + 1]?.getD 0#32) ≤
                  g_len := by
                rwa [show (cgOverlay congEvalEquivArrs vs_ee_g vs_g).scratch_buf =
                  vs_ee_g.scratch_buf from cgOverlay_mem (a := .scratch_buf) (by decide)] at hbd'
              exact ⟨by omega, hst_ge⟩
            have hok_full := evCoreOk_of_garb_unsat hok'
              (by rw [hscr_vs']; exact hmw') htag har_lo har_hi
              (by rw [hscr_vs', hpre_ee (g_n + 2) (by omega)]; exact hns0)
              (by rw [hscr_vs', hpre_ee (g_n + 3) (by omega)]; exact hns1) huns_cur
            exact hQ2 h' vs' m' hok_full h2.2 hm_pack
        · ftactic =>
            refine wp_join_group (ts := [.bool])
              (fun (p, ()) m'' => (p = true ∨ p = chgVal.val) ∧ m'' = m')
              (fun _ ⟨p, _⟩ m'' ⟨hp', hm''⟩ => by
                subst m''; exact hk p h' vs' m' hp' hok' hm_pack)
              (fun J hJ => by
                sym =>
                  fsteps
                  · ftactic => exact ⟨Or.inl rfl, rfl⟩
                  · ftactic => exact ⟨Or.inr rfl, rfl⟩)

/-- WP proof for `evFinishExpr` with `keep = false` starting from `EvCoreOkGarb`:
setting `congGarbFlag` in `scr[g + 1]` directly discharges `EvCoreOkGarb` into full `EvCoreOk`. -/
public theorem ev_finish_garb_wp (Γ : Env)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp g : BitVec 64} {m : Mem 64}
    {lhs : BitVec 32} {is_rehash ite_rw_and chg : Bool}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hgn : g.toNat = g_n)
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hm : EvHeap h hp vs R m)
    (hQ : ∀ (r : BitVec 64) h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (evFinishExpr hp g h.scratch_buf h.tmp_lits lhs is_rehash ite_rw_and chg false)
      m := by
  subst hgn
  unfold evFinishExpr
  unfold EvCoreOkGarb at hok
  have hsc_lt := hok.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc_lt
  have hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat := by
    have h1 := hok.1.arr_lens .scratch_buf (by decide)
    change (vs.scratch_buf.set (g.toNat + 1) _).length = h.scratch_cap.toNat at h1
    simpa using h1
  have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  have hctrl_lt : ctrl_off < h.scratch_cap.toNat := hok.2.2.2.2.2.2.2.1.2.1
  have hgl_cap : g_len ≤ ctrl_off := hok.2.2.2.2.2.2.2.1.2.2.2.1
  have hbd_2 : g.toNat + 2 ≤ g_len := by have := congGateAt_end_le hgat; omega
  let P537 : Tup Val [.bool] → Mem 64 → Prop :=
    fun (p537, ()) mf => ∃ hf vsf,
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hf vs0 vsf ∧ EvHeap hf hp vsf R mf
  refine wp_join_group (ts := [.bool]) P537 (fun _ ⟨p537, _⟩ mf ⟨hf, vsf, hokf, hmf⟩ => by
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have huns := cg_unsat_of_inconsistent hokf.1.core.witness hc
          exact hQ 2#64 hf vsf mf hokf (fun _ => trivial) (fun _ => huns) hmf
      · ftactic =>
          refine wp_join_group (ts := [i64])
            (fun (b1, ()) mc => b1 = (if p537 then 1#64 else 0#64) ∧ mc = mf)
            (fun _ ⟨b1, _⟩ mc ⟨hb1, hmc⟩ => by
              subst hb1 hmc
              dsimp only [Blocks.get]
              refine wp_join_group (ts := [i64])
                (fun (b4, ()) md => b4 = 0#64 ∧ md = mc)
                (fun _ ⟨b4, _⟩ md ⟨hb4, hmd⟩ => by
                  subst hb4 hmd
                  dsimp only [Blocks.get]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have h0_and : (((if p537 then 1#64 else 0#64) ||| 0#64) &&& 2#64) = 0#64 := by
                        cases p537 <;> decide
                      exact hQ _ hf vsf md hokf (fun _ => trivial) (fun h => absurd h0_and h) hmf)
                (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩))
            (fun _ _ => by
              cases p537 <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩))) ?_
  intro J537 hJ537
  sym =>
    fsteps_nogrp
    ftactic =>
      have hscr_arr : (g + 1#64).toNat < vs.scratch_buf.length := by bv_omega
      have hm_sc := ev_carve_single_heap (a := .scratch_buf) (by decide) hm
      clear hm
      change (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m at hm_sc
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_new _ _ _ hm_new
          have hidx_eq : (g + 1#64).toNat = g.toNat + 1 := by bv_omega
          have hidx_lt : g.toNat + 1 < vs.scratch_buf.length := by omega
          have hmv_eq : vs.scratch_buf[(g + 1#64).toNat]'hscr_arr =
              vs.scratch_buf[g.toNat + 1]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            congr 1
          let scr' := vs.scratch_buf.set (g.toNat + 1)
            ((vs.scratch_buf[g.toNat + 1]?.getD 0#32) ||| congGarbFlag)
          have hm_w : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
              (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m_new := by
            change (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
              (vs.scratch_buf.set (g.toNat + 1)
                ((vs.scratch_buf[g.toNat + 1]?.getD 0#32) ||| 67108864#32)) ⋆
              (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m_new
            rw [← hmv_eq, ← hidx_eq]; framecalc using hm_new
          have hm_pack : EvHeap h hp (vs.set .scratch_buf scr') R m_new :=
            ev_set_single_heap (a := .scratch_buf) (by decide) rfl (v := scr') (by
              change (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
                ((vs.set .scratch_buf scr').get .scratch_buf) ⋆
                (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m_new
              rw [ArrVals.get_set_self vs .scratch_buf scr']; exact hm_w)
          exact ⟨h, vs.set .scratch_buf scr', hok, hm_pack⟩

/-! ## 3. Scratch Rewrite + Padding Loop (`t1_write_pad_scr_wp`) -/

private theorem t1_write_pad_scr_wp (Γ : Env)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi : ArrVals} {hp g : BitVec 64} {m0 : Mem 64}
    {p16_0 ua lhs1 mword : BitVec 32}
    {J_out : Cont [i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n)
    (hs0 : vsi.scratch_buf[g_n]? = some lhs1)
    (hs1 : vsi.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (hua_ge2 : 2 ≤ ua.toNat) (hua_le : ua.toNat ≤ p16_0.toNat)
    (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (htmp_lt : ∀ r < ua.toNat, (vsi.tmp_lits[r]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hxor : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
      ((vsi.tmp_lits.take ua.toNat).map BitVec.toNat))
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi)
    (hm0 : EvHeap hi0 hp vsi R m0)
    (hJ : ∀ s' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hi0 vs0 (vsi.set .scratch_buf s') →
      EvHeap hi0 hp (vsi.set .scratch_buf s') R m' →
      J_out (ua, true, false, ()) m') :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun (J857, ()) => .cons (fun (p857_0, ()) =>
      evCmp32 .ult (.var p857_0) (.var ua) fun v957 => .jnz (.var v957) (
      evL2 (.add i64) (.var g) (.imm 2) fun v958 =>
      .let_ ⟨.zext 32 64, (.var p857_0, ())⟩ fun (v959, ()) =>
      evL2 (.add i64) (.var v958) (.var v959) fun v960 =>
      evL2 (.mul i64) (.var v960) (.imm 4) fun v961 =>
      evL2 (.add i64) (.var hi0.scratch_buf) (.var v961) fun v962 =>
      evLd32 hi0.tmp_lits p857_0 fun ld966 =>
      .store (t := i32) (.var ld966) (.var v962) (
      evL2 (.add i32) (.var p857_0) (.imm 1) fun v967 => .jump J857 (.var v967, ()) ) ) (
      .group (sig := [[i32]]) (fun (J958, ()) => .cons (fun (p958_0, ()) =>
      evCmp32 .ult (.var p958_0) (.var p16_0) fun v1058 => .jnz (.var v1058) (
      evL2 (.add i64) (.var g) (.imm 2) fun v1059 =>
      .let_ ⟨.zext 32 64, (.var p958_0, ())⟩ fun (v1060, ()) =>
      evL2 (.add i64) (.var v1059) (.var v1060) fun v1061 =>
      evL2 (.mul i64) (.var v1061) (.imm 4) fun v1062 =>
      evL2 (.add i64) (.var hi0.scratch_buf) (.var v1062) fun v1063 =>
      .store (t := i32) (.imm 4294967295) (.var v1063) (
      evL2 (.add i32) (.var p958_0) (.imm 1) fun v1064 => .jump J958 (.var v1064, ()) ) ) (
      .jump J_out (.var ua, (.imm true, (.imm false, ()))) ) ) .nil) fun (J958, ()) =>
      .jump J958 (.var p857_0, ()) ) ) .nil) fun (J857, ()) =>
      .jump J857 (.imm 0, ())) m0 := by
  subst hg_n
  unfold EvCoreOkGarb at hok
  rw [hs1, Option.getD_some] at hok
  have hsc := hok.1.core.caps.scratch_cap_lt
  have hmx := hok.1.core.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hcv := hok.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok.1.core.bounds.cur_vars_le
  have hsc_len : vsi.scratch_buf.length = hi0.scratch_cap.toNat := by
    have h1 := hok.1.arr_lens .scratch_buf (by decide)
    change (vsi.scratch_buf.set (g.toNat + 1) _).length = hi0.scratch_cap.toNat at h1
    simpa using h1
  have htl_len : vsi.tmp_lits.length = hi0.max_vars.toNat :=
    hok.1.arr_lens .tmp_lits (by decide)
  have hgn1_lt : g.toNat + 1 < vsi.scratch_buf.length := (List.getElem?_eq_some_iff.mp hs1).1
  have hgat0 := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  rcases hgat0 with ⟨lhs', mw', _, hl0, hm1, hl_lt, hbd, har_str, har_cv, har_max, _, hite_f,
    _, _, _⟩
  have hmw_eq : mw' = mword ||| congGarbFlag :=
    Option.some.inj (hm1.symm.trans (List.getElem?_set_self hgn1_lt))
  have hl_eq : lhs' = lhs1 :=
    Option.some.inj (hl0.symm.trans ((List.getElem?_set_ne (by omega)).trans hs0))
  subst mw' lhs'
  obtain ⟨h28, h27, har_g, hstr_g, _⟩ := t1_congGarbFlag_fields mword
  rw [hstr_g] at hbd
  rw [har_g, hstr_g] at har_str
  rw [har_g] at har_cv har_max
  rw [h27, h28, har_g] at hite_f
  have hctrl_lt : ctrl_off < hi0.scratch_cap.toNat := hok.2.2.2.2.2.2.2.1.2.1
  have hgl_le : g_len ≤ ctrl_off := hok.2.2.2.2.2.2.2.1.2.2.2.1
  have hstr_eq : congGateStride (scr0[g.toNat + 1]?.getD 0#32) = congGateStride mword := by
    have h := hok.2.2.2.2.2.1
    change congGateStride ((vsi.scratch_buf.set (g.toNat + 1) _)[g.toNat + 1]?.getD 0#32) = _ at h
    rw [List.getElem?_set_self hgn1_lt, Option.getD_some, hstr_g] at h; exact h.symm
  refine wp_loop_inv (ts := [i32])
    (fun (k, ()) mk => k.toNat ≤ ua.toNat ∧ ∃ s : List (BitVec 32),
      s.length = hi0.scratch_cap.toNat ∧
      (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + k.toNat ≤ idx) →
        s[idx]? = vsi.scratch_buf[idx]?) ∧
      (∀ j < k.toNat, s[g.toNat + 2 + j]? = vsi.tmp_lits[j]?) ∧
      (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf s ⋆
        array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
        (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi ⋆ R)) mk)
    (fun (k, ()) _ => ua.toNat - k.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨Nat.zero_le _, vsi.scratch_buf, hsc_len, fun _ _ => rfl,
            fun _ h => absurd h (Nat.not_lt_zero _), t1_carve_scr_tmp hm0⟩)
    (fun _ ⟨k, ⟨⟩⟩ mk ⟨hk_le, s, hslen, hfr_k, hcp_k, hmk⟩ ihk => by
      dsimp only [Blocks.get]
      sym =>
        fsteps_nogrp
        · ftactic => bv_omega
        · ftactic =>
            have hk_lt : k.toNat < ua.toNat := by simpa using hc
            have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
            rename_i m_new _pk hpk_eq _hpk_len hm_new
            rw [hpk_eq] at hm_new
            refine ⟨by rw [hk1]; omega,
              s.set (g.toNat + 2 + k.toNat) (vsi.tmp_lits[k.toNat]'(by omega)),
              by simp [hslen],
              (fun idx hidx => by
                rw [hk1] at hidx
                rw [List.getElem?_set_ne (by omega)]
                exact hfr_k idx (by omega)),
              (fun j hj => by
                rw [hk1] at hj
                by_cases hjk : j = k.toNat
                · subst hjk
                  rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
                · rw [List.getElem?_set_ne (by omega)]; exact hcp_k j (by omega)),
              by framecalc using hm_new⟩
        · ftactic =>
            have hk_eq : k.toNat = ua.toNat := by omega
            refine wp_loop_inv (ts := [i32])
              (fun (j, ()) mj => ua.toNat ≤ j.toNat ∧ j.toNat ≤ p16_0.toNat ∧
                ∃ s' : List (BitVec 32), s'.length = hi0.scratch_cap.toNat ∧
                  (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + j.toNat ≤ idx) →
                    s'[idx]? = vsi.scratch_buf[idx]?) ∧
                  (∀ r < ua.toNat, s'[g.toNat + 2 + r]? = vsi.tmp_lits[r]?) ∧
                  (∀ r, ua.toNat ≤ r → r < j.toNat →
                    s'[g.toNat + 2 + r]? = some 0xFFFFFFFF#32) ∧
                  (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf s' ⋆
                    array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
                    (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi ⋆
                      R)) mj)
              (fun (j, ()) _ => p16_0.toNat - j.toNat)
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨by omega, by omega, s, hslen,
                      (fun idx hidx => hfr_k idx (by omega)),
                      (fun r hr => hcp_k r (by omega)),
                      (fun _ h1 h2 => False.elim (by omega)), hmk⟩)
              (fun _ ⟨j, ⟨⟩⟩ mj ⟨hj_ge, hj_le, s', hs'len, hfr_j, hcp_j, hpad_j, hmj⟩ ihj => by
                dsimp only [Blocks.get]
                sym =>
                  fsteps_nogrp
                  · ftactic => bv_omega
                  · ftactic =>
                      have hj_lt : j.toNat < p16_0.toNat := by simpa using hc
                      have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                      rename_i m_new _pk hpk_eq _hpk_len hm_new
                      rw [hpk_eq] at hm_new
                      refine ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                        s'.set (g.toNat + 2 + j.toNat) 0xFFFFFFFF#32, by simp [hs'len],
                        (fun idx hidx => by
                          rw [hj1] at hidx
                          rw [List.getElem?_set_ne (by omega)]
                          exact hfr_j idx (by omega)),
                        (fun r hr => by
                          rw [List.getElem?_set_ne (by omega)]; exact hcp_j r hr),
                        (fun r hr1 hr2 => by
                          rw [hj1] at hr2
                          by_cases hrj : r = j.toNat
                          · subst hrj; exact List.getElem?_set_self (by omega)
                          · rw [List.getElem?_set_ne (by omega)]
                            exact hpad_j r hr1 (by omega)),
                        by framecalc using hm_new⟩
                  · ftactic =>
                      have hj_eq : j.toNat = p16_0.toNat := by omega
                      have htake_eq : (s'.drop (g.toNat + 2)).take ua.toNat =
                          vsi.tmp_lits.take ua.toNat := by
                        apply List.ext_getElem
                        · simp [List.length_take, List.length_drop, hs'len, htl_len]; omega
                        · intro r hr1 _
                          rw [List.length_take, List.length_drop] at hr1
                          have hr_ua : r < ua.toNat := by omega
                          have hget := hcp_j r hr_ua
                          rw [List.getElem?_eq_getElem (by omega),
                            List.getElem?_eq_getElem (by omega)] at hget
                          simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hget
                      have hgat' : CongGateAt maxA F_cur hi0.cur_vars.toNat s' g_len g.toNat := by
                        refine ⟨lhs1, mword, ua.toNat,
                          (hfr_j g.toNat (Or.inl (by omega))).trans hs0,
                          (hfr_j (g.toNat + 1) (Or.inl (by omega))).trans hs1,
                          hl_lt, hbd, har_str, har_cv, har_max, by omega, hite_f,
                          (fun hlt => hpad_j ua.toNat (Nat.le_refl _) (by omega)),
                          (fun r hr => ?_),
                          (fun _ => ⟨hua_ge2, Or.inr (Or.inl ⟨htag, har_lo, har_hi,
                            by rwa [htake_eq]⟩)⟩)⟩
                        have hr_tl : r < vsi.tmp_lits.length := by omega
                        have hr_lt := htmp_lt r hr
                        rw [List.getElem?_eq_getElem hr_tl, Option.getD_some] at hr_lt
                        refine ⟨vsi.tmp_lits[r]'hr_tl,
                          (hcp_j r hr).trans (List.getElem?_eq_getElem hr_tl), ?_, by omega⟩
                        intro heq
                        have h1 := congrArg BitVec.toNat heq
                        rw [show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at h1
                        omega
                      have hok' := evCoreOk_rewrite_g hok hs'len
                        (fun idx hdis => by
                          have h1 := hfr_j idx (by
                            rcases hdis with h1 | h2
                            · exact Or.inl (by omega)
                            · exact Or.inr (by omega))
                          have h2 : (vsi.scratch_buf.set (g.toNat + 1)
                              (mword ||| congGarbFlag))[idx]? = vsi.scratch_buf[idx]? :=
                            List.getElem?_set_ne (by omega)
                          exact h1.trans h2.symm)
                        (by
                          dsimp only [ArrVals.set, ArrVals.scratch_buf]
                          rw [(hfr_j (g.toNat + 1) (Or.inl (by omega))).trans hs1, Option.getD_some,
                            List.getElem?_set_self hgn1_lt, Option.getD_some, hstr_g])
                        (by
                          rw [(hfr_j (g.toNat + 1) (Or.inl (by omega))).trans hs1, Option.getD_some,
                            ← har_g]
                          have h := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
                          change congGateArity
                            ((vsi.scratch_buf.set (g.toNat + 1) _)[g.toNat + 1]?.getD 0#32) ≤ _ at h
                          rwa [List.getElem?_set_self hgn1_lt, Option.getD_some] at h)
                        hgat'
                      rw [t1_arrVals_set_scr_idem] at hok'
                      exact hJ s' mj hok' (t1_pack_scr_tmp hmj)))

/-! ## 4. Dedup & Dispatch Sub-Block (`ev_tag1_dedup_wp`) -/

private theorem ev_tag1_dedup_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep p16_0 gtype p233_0 lhs1 mword na : BitVec 32} {is_simp : Bool}
    {J543 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 1#32)
    (hs0 : vsi.scratch_buf[g_n]? = some lhs1)
    (hs1 : vsi.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vsi.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vsi.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (hna_le : na.toNat ≤ p233_0.toNat) (hp233_le : p233_0.toNat ≤ p16_0.toNat)
    (hp233_le4 : p233_0.toNat ≤ 4)
    (hp233_cv : p233_0.toNat ≤ h0.cur_vars.toNat) (hp233_max : p233_0.toNat ≤ maxA)
    (hlhs1_lt : lhs1.toNat < 2 * h0.cur_vars.toNat)
    (htmp_lt : ∀ k < na.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hxor0 : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
      ((vsi.tmp_lits.take na.toNat).map BitVec.toNat))
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi)
    (hm0 : EvHeap hi0 hp vsi R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ543 : ∀ har' nh' ch' h' vs' m',
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs' ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs1 vs'.tmp_lits) →
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs') →
      EvHeap h' hp vs' R m' → J543 (lhs1, gtype, har', nh', ch', false, ()) m') :
    wp Γ Q X (evTag1DedupExpr hp g ctrl64 hi0.scratch_buf hi0.tmp_lits next_ep p16_0 gtype p233_0
      lhs1 na is_simp J543) m0 := by
  subst hctrl hg_n
  unfold evTag1DedupExpr
  have hmx := hok.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hok.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok.1.core.bounds.cur_vars_le
  have htl_len : vsi.tmp_lits.length = hi0.max_vars.toNat :=
    hok.1.arr_lens .tmp_lits (by decide)
  let PostSort : Mem 64 → Prop := fun ms => ∃ tmps : List (BitVec 32),
    tmps.length = hi0.max_vars.toNat ∧
    (∀ k < na.toNat, (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
    XorListGateDef (cnfOfClauses F_cur) lhs1.toNat ((tmps.take na.toNat).map BitVec.toNat) ∧
    EvHeap hi0 hp (vsi.set .tmp_lits tmps) R ms
  refine wp_join0 PostSort ?_ ?_
  · rintro _ ms ⟨tmps, htl_s, hlt_s, hxor_s, hms⟩
    dsimp only [Blocks.get]
    let vsi_s := vsi.set .tmp_lits tmps
    have hscr_s : vsi_s.scratch_buf = vsi.scratch_buf :=
      ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi (by decide) tmps
    have hok_s := evCoreOkGarb_tmp hok htl_s
    refine wp_loop_inv (ts := [i32, i32])
      (fun (si, (ua, ())) md => ua.toNat ≤ si.toNat ∧ si.toNat ≤ na.toNat ∧
        ∃ tmpd : List (BitVec 32), tmpd.length = hi0.max_vars.toNat ∧
          (∀ k, si.toNat ≤ k → k < na.toNat → tmpd[k]? = tmps[k]?) ∧
          (∀ k < ua.toNat, (tmpd[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
          (∀ α, (cnfOfClauses F_cur).Sat α →
            xorEvalList α ((tmps.take na.toNat).map BitVec.toNat) =
              (xorEvalList α ((tmpd.take ua.toNat).map BitVec.toNat) !=
                xorEvalList α (((tmps.drop si.toNat).take (na.toNat - si.toNat)).map
                  BitVec.toNat))) ∧
          (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmpd ⋆
            (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi_s ⋆ R)) md)
      (fun (si, (_, ())) _ => na.toNat - si.toNat)
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          ftactic =>
            have hms' := ev_carve_single_heap (a := .tmp_lits) (by decide) hms
            change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmps ⋆
              (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi_s ⋆ R)) ms at hms'
            exact ⟨by simp, tmps, htl_s, fun _ _ _ => rfl, fun _ h => by simp at h,
              fun α _ => by simp [xorEvalList_nil],
              hms'⟩)
      (fun _ ⟨si, ⟨ua, ⟨⟩⟩⟩ md ⟨hua_si, hsi_na, tmpd, htd_len, htail, hlt_d, hev_d, hmd⟩ ihd => by
        dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsi_lt : si.toNat < na.toNat := by simpa using hc
              have hget_si : tmpd[si.toNat]'(by omega) = tmps[si.toNat]'(by omega) := by
                have h := htail si.toNat (Nat.le_refl _) hsi_lt
                rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
                exact Option.some.inj h
              let P853 : Tup Val [i32, i32] → Mem 64 → Prop :=
                fun (si', (ua', ())) m1 => si.toNat < si'.toNat ∧ ua'.toNat ≤ si'.toNat ∧
                  si'.toNat ≤ na.toNat ∧ ∃ td' : List (BitVec 32), td'.length = hi0.max_vars.toNat ∧
                  (∀ k, si'.toNat ≤ k → k < na.toNat → td'[k]? = tmps[k]?) ∧
                  (∀ k < ua'.toNat, (td'[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
                  (∀ α, (cnfOfClauses F_cur).Sat α →
                    xorEvalList α ((tmps.take na.toNat).map BitVec.toNat) =
                      (xorEvalList α ((td'.take ua'.toNat).map BitVec.toNat) !=
                        xorEvalList α (((tmps.drop si'.toNat).take (na.toNat - si'.toNat)).map
                          BitVec.toNat))) ∧
                  (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits td' ⋆
                    (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi_s ⋆ R)) m1
              refine wp_join_group (ts := [i32, i32]) P853
                (fun _ ⟨si', ⟨ua', _⟩⟩ m1 ⟨hlt_m, h1, h2, td', h3, h4, h5, h6, h7⟩ => by
                  exact ihd (si', (ua', ())) m1 (by dsimp only; omega)
                    ⟨h1, h2, td', h3, h4, h5, h6, h7⟩) ?_
              intro J853 hJ853
              refine wp_join0 (fun m1 => m1 = md) (fun _ m1 hm1 => by
                subst m1
                dsimp only [Blocks.get]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_new _pk hpk_eq _hpk_len hm_new
                    rw [hpk_eq] at hm_new
                    have hsi1 : (si + 1).toNat = si.toNat + 1 := by bv_omega
                    have hua1 : (ua + 1).toNat = ua.toNat + 1 := by bv_omega
                    refine ⟨by rw [hsi1]; omega, by rw [hua1, hsi1]; omega, by rw [hsi1]; omega,
                      tmpd.set ua.toNat (tmpd[si.toNat]'(by omega)), by simp [htd_len],
                      (fun k hk1 hk2 => by
                        rw [hsi1] at hk1
                        rw [List.getElem?_set_ne (by omega)]; exact htail k (by omega) hk2),
                      (fun k hk => by
                        rw [hua1] at hk
                        by_cases hku : k = ua.toNat
                        · subst hku
                          rw [List.getElem?_set_self (by omega), Option.getD_some, hget_si]
                          have hlt_k := hlt_s si.toNat hsi_lt
                          rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hlt_k
                        · rw [List.getElem?_set_ne (by omega)]; exact hlt_d k (by omega)),
                      (fun α hα => by
                        rw [hua1, hsi1, hget_si]
                        exact t1_xor_dedup_keep α (by omega) hsi_lt (by omega) (hev_d α hα)),
                      by framecalc using hm_new⟩) ?_
              intro J854 hJ854
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsi1_eq : (si + 1).toNat = si.toNat + 1 := by bv_omega
                    have hsi1_lt : si.toNat + 1 < na.toNat := by
                      have h1 : (si + 1).toNat < na.toNat := by assumption
                      omega
                    have hget_si1 : tmpd[si.toNat + 1]'(by omega) =
                        tmps[si.toNat + 1]'(by omega) := by
                      have h := htail (si.toNat + 1) (by omega) hsi1_lt
                      rw [List.getElem?_eq_getElem (by omega),
                        List.getElem?_eq_getElem (by omega)] at h
                      exact Option.some.inj h
                    have heq_s : tmps[si.toNat]'(by omega) = tmps[si.toNat + 1]'(by omega) := by
                      rw [← hget_si, ← hget_si1]; exact hc
                    have hsi2 : (si + 2).toNat = si.toNat + 2 := by bv_omega
                    exact ⟨by rw [hsi2]; omega, by rw [hsi2]; omega, by rw [hsi2]; omega,
                      tmpd, htd_len,
                      (fun k hk1 hk2 => htail k (by rw [hsi2] at hk1; omega) hk2),
                      hlt_d,
                      (fun α hα => by
                        rw [hsi2]
                        exact t1_xor_dedup_cancel α hsi1_lt (by omega) heq_s (hev_d α hα)),
                      hmd⟩
                · ftactic => rfl
                · ftactic => rfl
          · ftactic =>
              have hsi_eq : si.toNat = na.toNat := by omega
              have hxor_d : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
                  ((tmpd.take ua.toNat).map BitVec.toNat) := fun α hα => by
                have h1 := hxor_s α hα
                have h2 := hev_d α hα
                rw [hsi_eq, Nat.sub_self, List.take_zero, List.map_nil, xorEvalList_nil,
                  Bool.bne_false] at h2
                exact h1.trans h2
              let vsi_d := vsi_s.set .tmp_lits tmpd
              have hscr_d : vsi_d.scratch_buf = vsi.scratch_buf :=
                (ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi_s (by decide)
                  tmpd).trans hscr_s
              have hok_d : EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q
                  ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi_d := evCoreOkGarb_tmp hok_s htd_len
              have hm_d : EvHeap hi0 hp vsi_d R md :=
                ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := tmpd) (by
                  change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
                    ((vsi_s.set .tmp_lits tmpd).get .tmp_lits) ⋆
                    (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi_s ⋆ R)) md
                  rw [ArrVals.get_set_self vsi_s .tmp_lits tmpd]; exact hmd)
              let P853 : Tup Val [i32, .bool, .bool] → Mem 64 → Prop :=
                fun (har', (nh', (ch', ()))) m1 => ∃ h1 vs1,
                  (nh' = true →
                    EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz
                      scr0 scr_in h0 h1 vs0 vs1 ∧
                    EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs1 vs1.tmp_lits) ∧
                  (nh' = false →
                    EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz
                      scr0 scr_in h0 h1 vs0 vs1) ∧
                  EvHeap h1 hp vs1 R m1
              refine wp_join_group (ts := [i32, .bool, .bool]) P853
                (fun _ ⟨har', ⟨nh', ⟨ch', _⟩⟩⟩ m1 ⟨h1, vs1, ht1, hf1, hm1⟩ => by
                  exact hJ543 har' nh' ch' h1 vs1 m1 ht1 hf1 hm1) ?_
              intro J853 hJ853
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hua0 : ua.toNat = 0 := by rw [hc]; rfl
                    have hlhs_neg_lt : (lhs1 ^^^ 1#32).toNat < 2 * h0.cur_vars.toNat :=
                      t1_xor_fl_lt hlhs1_lt (Or.inr rfl)
                    have hlhs_neg_ent :
                        (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs1 ^^^ 1#32).toNat]) :=
                      cg_entails_of_eval_mem fun α hα => by
                        have h1 := hxor_d α hα
                        rw [hua0, List.take_zero, List.map_nil, xorEvalList_nil] at h1
                        exact ⟨(lhs1 ^^^ 1#32).toNat, List.mem_cons_self .., by
                          rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, h1]; rfl⟩
                    exact ev_unit_garb_wp Γ hUnit hok_d (by rw [hscr_d]; exact hs1)
                      htag har_lo har_hi (by rw [hscr_d]; exact hns0) (by rw [hscr_d]; exact hns1)
                      ⟨hlhs_neg_lt, hlhs_neg_ent⟩ hm_d hQ2 fun ch' h1 vs1 m1 _ hok1 hm1 =>
                        hJ853 (p233_0, (false, (ch', ()))) m1
                          ⟨h1, vs1, fun h => absurd h (by decide), fun _ => hok1, hm1⟩
                · ftactic =>
                    have hua_ne0 : ua ≠ 0#32 := hc
                    refine wp_join_group (ts := [i32, .bool, .bool]) P853
                      (fun _ ⟨har', ⟨nh', ⟨ch', _⟩⟩⟩ m1 h1 => by
                        exact hJ853 (har', (nh', (ch', ()))) m1 h1) ?_
                    intro J855 hJ855
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hua1 : ua.toNat = 1 := by rw [hc]; rfl
                          have h0_lt : 0 < tmpd.length := by omega
                          have hb0_lt : (tmpd[0]'h0_lt).toNat < 2 * h0.cur_vars.toNat := by
                            have h1 := hlt_d 0 (by omega)
                            rwa [List.getElem?_eq_getElem h0_lt, Option.getD_some] at h1
                          have heqv1 : LitEquiv (cnfOfClauses F_cur)
                              lhs1.toNat (tmpd[0]'h0_lt).toNat :=
                            ev_litEquiv_of_eval fun α hα => by
                              have h1 := hxor_d α hα
                              rw [hua1, t1_take_one tmpd h0_lt, List.map_cons, List.map_nil,
                                xorEvalList_cons, xorEvalList_nil, Bool.bne_false] at h1
                              exact h1
                          have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm_d
                          change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmpd ⋆
                            (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi_d ⋆ R)) md
                            at hm_tl
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ev_equiv_garb_wp Γ hEquiv rfl hok_d
                                (by rw [hscr_d]; exact hs1) htag har_lo har_hi
                                (by rw [hscr_d]; exact hns0) (by rw [hscr_d]; exact hns1)
                                hlhs1_lt hb0_lt heqv1 hm_d hQ2 fun ch' h1 vs1 m1 _ hok1 hm1 =>
                                  hJ855 (p233_0, (false, (ch', ()))) m1
                                    ⟨h1, vs1, fun h => absurd h (by decide), fun _ => hok1, hm1⟩
                      · ftactic =>
                          have hua_ne1 : ua ≠ 1#32 := hc
                          have hua_ge2 : 2 ≤ ua.toNat := by
                            have h0 : ua.toNat ≠ 0 := fun h => hua_ne0 (BitVec.eq_of_toNat_eq h)
                            have h1 : ua.toNat ≠ 1 := fun h => hua_ne1 (BitVec.eq_of_toNat_eq h)
                            omega
                          refine t1_write_pad_scr_wp Γ rfl
                            (by rw [hscr_d]; exact hs0) (by rw [hscr_d]; exact hs1)
                            hp16 hua_ge2
                            (Nat.le_trans hua_si
                              (Nat.le_trans hsi_na (Nat.le_trans hna_le hp233_le)))
                            htag har_lo har_hi hlt_d hxor_d hok_d hm_d
                            fun s' m' hok' hm' => ?_
                          have htm_eq : (vsi_d.set .scratch_buf s').tmp_lits = tmpd :=
                            (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vsi_d
                              (by decide) s').trans (ArrVals.get_set_self vsi_s .tmp_lits tmpd)
                          have hhg : EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype ua
                              lhs1 (vsi_d.set .scratch_buf s').tmp_lits := by
                            rw [htm_eq]
                            refine ⟨hlhs1_lt, by omega, by omega, hua_ge2,
                              (fun k hk => hlt_d k hk), Or.inl rfl,
                              (fun h => absurd (hgtype.symm.trans h) (by decide)),
                              (fun _ => ⟨by omega, hxor_d⟩),
                              (fun h => absurd (hgtype.symm.trans h) (by decide)),
                              Or.inr (Or.inl hgtype)⟩
                          exact hJ855 (ua, (true, (false, ()))) m'
                            ⟨hi0, vsi_d.set .scratch_buf s', fun _ => ⟨hok', hhg⟩,
                              fun h => absurd h (by decide), hm'⟩)
  · intro J652 hJ652
    cases is_simp
    · sym =>
        fsteps_nogrp
        · ftactic =>
            have hna_gt1 : 1 < na.toNat := by simpa using hc
            have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
            change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
              (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m0 at hm_tl
            c0_hcall hSort
            refine ⟨vsi.tmp_lits, _, by omega, by framecalc using hm_tl, ?_⟩
            intro tmps m1 htl_s hperm htail_s hm1
            have hlt_s : ∀ k < na.toNat, (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
              intro k hk
              have hmem : tmps[k]'(by omega) ∈ tmps.take na.toNat := by
                rw [List.mem_iff_getElem]
                exact ⟨k, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
              have hmem0 := hperm.subset hmem
              rw [List.mem_iff_getElem] at hmem0
              obtain ⟨j, hj, hjeq⟩ := hmem0
              rw [List.length_take] at hj
              have hj_lt : j < na.toNat := by omega
              rw [List.getElem_take] at hjeq
              have h1 := htmp_lt j hj_lt
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hjeq]; exact h1
            have hxor_s : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
                ((tmps.take na.toNat).map BitVec.toNat) := fun α hα =>
              (hxor0 α hα).trans (xorEvalList_perm α (hperm.symm.map BitVec.toNat))
            have hms := ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := tmps) (by
              change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
                ((vsi.set .tmp_lits tmps).get .tmp_lits) ⋆
                (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m1
              rw [ArrVals.get_set_self vsi .tmp_lits tmps]; framecalc using hm1)
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨tmps, htl_s.trans htl_len, hlt_s, hxor_s, hms⟩
        · ftactic =>
            have hms : EvHeap hi0 hp (vsi.set .tmp_lits vsi.tmp_lits) R m0 := by
              rwa [show vsi.set .tmp_lits vsi.tmp_lits = vsi from
                ArrVals.ext fun a => by cases a <;> rfl]
            exact ⟨vsi.tmp_lits, htl_len, htmp_lt, hxor0, hms⟩
    · sym =>
        fsteps_nogrp
        ftactic =>
          have hms : EvHeap hi0 hp (vsi.set .tmp_lits vsi.tmp_lits) R m0 := by
            rwa [show vsi.set .tmp_lits vsi.tmp_lits = vsi from
              ArrVals.ext fun a => by cases a <;> rfl]
          exact ⟨vsi.tmp_lits, htl_len, htmp_lt, hxor0, hms⟩

/-! ## 5. Canonical XOR-Gate WP Theorem (`ev_tag1_wp`) -/

private def t1SubstLit (is_simp : Bool) (mode dst_lit x : BitVec 32) : BitVec 32 :=
  if is_simp = false ∧ x = mode then dst_lit else x

private theorem t1_rawS_xor {F_cur : List (List Nat)} {scr tmp : List (BitVec 32)}
    {g_n eff_n : Nat} {lhs mode dst_lit : BitVec 32} {is_simp : Bool}
    (hscr_ge : g_n + 2 + eff_n ≤ scr.length) (htmp_ge : eff_n ≤ tmp.length)
    (hxor0 : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr.drop (g_n + 2)).take eff_n).map BitVec.toNat))
    (hmode_eqv : is_simp = false → LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_n, tmp[k]? = scr[g_n + 2 + k]?) :
    XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((tmp.take eff_n).map (t1SubstLit is_simp mode dst_lit)).map BitVec.toNat) := by
  have hraw_eq : (tmp.take eff_n).map BitVec.toNat =
      ((scr.drop (g_n + 2)).take eff_n).map BitVec.toNat := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_drop]; omega
    · intro k hk1 _
      simp only [List.length_map, List.length_take] at hk1
      have hk : k < eff_n := by omega
      have h1 := htmp_i k hk
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
      exact congrArg BitVec.toNat (Option.some.inj h1)
  intro α hα
  have h0' : evalLitVal α lhs.toNat = xorEvalList α ((tmp.take eff_n).map BitVec.toNat) := by
    rw [hraw_eq]; exact hxor0 α hα
  have hmap_eq : ((tmp.take eff_n).map (t1SubstLit is_simp mode dst_lit)).map
      (fun x => evalLitVal α x.toNat) = (tmp.take eff_n).map (fun x => evalLitVal α x.toNat) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp, t1SubstLit]
    split
    · rename_i hsp; rw [hsp.2]; exact (litEquiv_eval hα (hmode_eqv hsp.1)).symm
    · rfl
  have hfold : ∀ xs : List (BitVec 32),
      xorEvalList α (xs.map BitVec.toNat) =
        (xs.map (fun x => evalLitVal α x.toNat)).foldr (fun b acc => b != acc) false := by
    intro xs; induction xs with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, xorEvalList_cons, List.foldr_cons, ih]
  rw [hfold, hmap_eq, ← hfold]
  exact h0'

private theorem t1_eval_loop_wp (Γ : Env)
    {F_cur : List (List Nat)} {cv : Nat} {hi0 : FullHdr}
    {tmp0 : List (BitVec 32)} {vals0 : List (BitVec 8)}
    {hp : BitVec 64} {m0 : Mem 64} {eff_a lhs mode dst_lit : BitVec 32} {is_simp : Bool}
    {K : Val i32 → Val i32 → Expr Val Cont [i64]}
    {R_loop : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmx : hi0.max_vars.toNat < 2 * 2 ^ 28)
    (hcv_eq : cv = hi0.cur_vars.toNat) (hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat)
    (htmpl0 : tmp0.length = hi0.max_vars.toNat)
    (hvlen0 : vals0.length = 2 * hi0.max_vars.toNat)
    (hvs0 : CongValsSound F_cur hi0.cur_vars.toNat vals0)
    (heff_cv : eff_a.toNat ≤ cv)
    (hmode_eqv : is_simp = false → dst_lit.toNat < 2 * cv ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_lt : ∀ k < eff_a.toNat, (tmp0[k]?.getD 0#32).toNat < 2 * cv)
    (hrawS_xor : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((tmp0.take eff_a.toNat).map (t1SubstLit is_simp mode dst_lit)).map BitVec.toNat))
    (hm0 : (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmp0 ⋆
      array (t := i8) hi0.values vals0 ⋆ R_loop) m0)
    (hK : ∀ fl na (tmp : List (BitVec 32)) mk,
      (fl = 0#32 ∨ fl = 1#32) → na.toNat ≤ eff_a.toNat → tmp.length = hi0.max_vars.toNat →
      (∀ k < na.toNat, (tmp[k]?.getD 0#32).toNat < 2 * cv) →
      (∀ α, (cnfOfClauses F_cur).Sat α →
        evalLitVal α lhs.toNat =
          (xorEvalList α ((tmp.take na.toNat).map BitVec.toNat) != decide (fl = 1#32))) →
      (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmp ⋆
        array (t := i8) hi0.values vals0 ⋆ R_loop) mk → wp Γ Q X (K fl na) mk) :
    wp Γ Q X (.group (sig := [[i32, i32, i32]]) (fun (J548, ()) =>
      .cons (fun (p548_0, (p548_1, (p548_2, ()))) =>
      evCmp32 .ult (.var p548_2) (.var eff_a) fun v648 => .jnz (.var v648) (
      evLd32 hi0.tmp_lits p548_2 fun ld652 =>
      .group (sig := [[i32]]) (fun (_J653, ()) => .cons (fun (p653_0, ()) =>
      evLd8 hi0.values p653_0 fun ld755 =>
      .group (sig := [[i32, i32]]) (fun (_J756, ()) => .cons (fun (p756_0, (p756_1, ())) =>
      evL2 (.add i32) (.var p548_2) (.imm 1) fun v856 =>
      .jump J548 (.var p756_0, (.var p756_1, (.var v856, ()))) ) .nil) fun (J756, ()) =>
      evSgn0 .ne ld755 fun v760 => .jnz (.var v760) (
      .group (sig := [[i32]]) (fun (_J761, ()) => .cons (fun (p761_0, ()) =>
      .jump J756 (.var p761_0, (.var p548_1, ())) ) .nil) fun (J761, ()) =>
      evSgn0 .sgt ld755 fun v765 => .jnz (.var v765) (
      evL2 (.xor i32) (.var p548_0) (.imm 1) fun v766 => .jump J761 (.var v766, ()) )
        (.jump J761 (.var p548_0, ())) ) (
      evL2 (.and i32) (.var p653_0) (.imm 1) fun v761 =>
      evL2 (.xor i32) (.var p548_0) (.var v761) fun v762 =>
      .let_ ⟨.zext 32 64, (.var p548_1, ())⟩ fun (v763, ()) =>
      evL2 (.mul i64) (.var v763) (.imm 4) fun v764 =>
      evL2 (.add i64) (.var hi0.tmp_lits) (.var v764) fun v765 =>
      .let_ ⟨.not i32, (.imm 1, ())⟩ fun (v766, ()) =>
      evL2 (.and i32) (.var p653_0) (.var v766) fun v767 =>
      .store (t := i32) (.var v767) (.var v765) (
      evL2 (.add i32) (.var p548_1) (.imm 1) fun v768 =>
      .jump J756 (.var v762, (.var v768, ())) ) ) ) .nil) fun (J653, ()) =>
      .jnz (.var is_simp) (.jump J653 (.var ld652, ())) (
      evCmp32 .eq (.var ld652) (.var mode) fun v654 =>
      .jnz (.var v654) (.jump J653 (.var dst_lit, ())) (.jump J653 (.var ld652, ())) ) ) (
      K p548_0 p548_1 ) ) .nil)
      fun (J548, ()) => .jump J548 (.imm 0, (.imm 0, (.imm 0, ())))) m0 := by
  let rawS := (tmp0.take eff_a.toNat).map (t1SubstLit is_simp mode dst_lit)
  have hrawS_len : rawS.length = eff_a.toNat := by
    simp only [rawS, List.length_map, List.length_take]; omega
  refine wp_loop_inv (ts := [i32, i32, i32])
    (fun (fl, (na, (il, ()))) mk => (fl = 0#32 ∨ fl = 1#32) ∧
      na.toNat ≤ il.toNat ∧ il.toNat ≤ eff_a.toNat ∧
      ∃ tmp : List (BitVec 32), tmp.length = hi0.max_vars.toNat ∧
        (∀ k, il.toNat ≤ k → k < eff_a.toNat → tmp[k]? = tmp0[k]?) ∧
        (∀ k < na.toNat, (tmp[k]?.getD 0#32).toNat < 2 * cv) ∧
        (∀ α, (cnfOfClauses F_cur).Sat α →
          evalLitVal α lhs.toNat =
            ((xorEvalList α ((tmp.take na.toNat).map BitVec.toNat) !=
              xorEvalList α ((rawS.drop il.toNat).map BitVec.toNat)) !=
              decide (fl = 1#32))) ∧
        (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmp ⋆
          array (t := i8) hi0.values vals0 ⋆ R_loop) mk)
    (fun (_, (_, (il, ()))) _ => eff_a.toNat - il.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨Or.inl rfl, Nat.le_refl _, by simp, tmp0, htmpl0,
            fun _ _ _ => rfl, fun _ h => by simp at h,
            fun α hα => by
              have h0 := hrawS_xor α hα
              simpa [rawS, xorEvalList_nil] using h0,
            hm0⟩)
    (fun _ ⟨fl, ⟨na, ⟨il, ⟨⟩⟩⟩⟩ mk
        ⟨hfl, hna_il, hil_eff, tmp, htl, htail, hlt_t, hev_t, hmk⟩ ihk => by
      dsimp only [Blocks.get]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hil_lt : il.toNat < eff_a.toNat := by simpa using hc
            have hget_il : tmp[il.toNat]'(by omega) = tmp0[il.toNat]'(by omega) := by
              have h := htail il.toNat (Nat.le_refl _) hil_lt
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
              exact Option.some.inj h
            let r0 : BitVec 32 := t1SubstLit is_simp mode dst_lit (tmp0[il.toNat]'(by omega))
            have hr0_eq : rawS[il.toNat]'(by omega) = r0 := by
              simp only [rawS, List.getElem_map, List.getElem_take]; rfl
            have hr0_lt : r0.toNat < 2 * cv := by
              dsimp only [r0, t1SubstLit]; split
              · rename_i hsp; exact (hmode_eqv hsp.1).1
              · have h := htmp_lt il.toNat hil_lt
                rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
            have hr0_vlen : r0.toNat < vals0.length := by omega
            have hdrop_il : (rawS.drop il.toNat).map BitVec.toNat =
                r0.toNat :: (rawS.drop (il.toNat + 1)).map BitVec.toNat := by
              rw [List.drop_eq_getElem_cons (by omega), hr0_eq, List.map_cons]
            refine wp_join_group (ts := [i32]) (fun (p653, ()) m1 => p653 = r0 ∧ m1 = mk)
              (fun _ ⟨p653, _⟩ m1 ⟨hp653, hm1⟩ => by
                subst p653; subst m1
                dsimp only [Blocks.get]
                let P756 : Tup Val [i32, i32] → Mem 64 → Prop :=
                  fun (fl', (na', ())) m2 => (fl' = 0#32 ∨ fl' = 1#32) ∧
                    na'.toNat ≤ il.toNat + 1 ∧ ∃ tmp' : List (BitVec 32),
                    tmp'.length = hi0.max_vars.toNat ∧
                    (∀ k, il.toNat + 1 ≤ k → k < eff_a.toNat → tmp'[k]? = tmp0[k]?) ∧
                    (∀ k < na'.toNat, (tmp'[k]?.getD 0#32).toNat < 2 * cv) ∧
                    (∀ α, (cnfOfClauses F_cur).Sat α →
                      evalLitVal α lhs.toNat =
                        ((xorEvalList α ((tmp'.take na'.toNat).map BitVec.toNat) !=
                          xorEvalList α ((rawS.drop (il.toNat + 1)).map BitVec.toNat)) !=
                          decide (fl' = 1#32))) ∧
                    (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmp' ⋆
                      array (t := i8) hi0.values vals0 ⋆ R_loop) m2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i32, i32]) P756
                      (fun _ ⟨fl', ⟨na', _⟩⟩ m2
                          ⟨hfl', hna', tmp', htl', htail', hlt', hev', hm2⟩ => by
                        have hil1 : (il + 1).toNat = il.toNat + 1 := by bv_omega
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hil1]; omega
                          · ftactic =>
                              exact ⟨hfl', by rw [hil1]; omega, by rw [hil1]; omega, tmp', htl',
                                (fun k hk1 hk2 => htail' k (by rw [hil1] at hk1; omega) hk2),
                                hlt', by rw [hil1]; exact hev', hm2⟩) ?_
                    intro J756 hJ756
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hv_ne : BitVec.signExtend 32 (vals0[r0.toNat]'hr0_vlen) ≠
                              0#32 := by simpa using hc
                          refine wp_join_group (ts := [i32])
                            (fun (fl', ()) m2 => (fl' = 0#32 ∨ fl' = 1#32) ∧ m2 = mk ∧
                              (∀ α, (cnfOfClauses F_cur).Sat α →
                                evalLitVal α lhs.toNat =
                                  ((xorEvalList α ((tmp.take na.toNat).map BitVec.toNat) !=
                                    xorEvalList α ((rawS.drop (il.toNat + 1)).map
                                      BitVec.toNat)) !=
                                    decide (fl' = 1#32))))
                            (fun _ ⟨fl', _⟩ m2 ⟨hfl', hm2, hev'⟩ => by
                              subst m2
                              dsimp only [Blocks.get]
                              exact hJ756 (fl', (na, ())) mk
                                ⟨hfl', by omega, tmp, htl,
                                  fun k hk1 hk2 => htail k (by omega) hk2, hlt_t, hev', hmk⟩) ?_
                          intro J761 hJ761
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have htrue := t1_vals_gt0_true hvs0 (by omega) hr0_vlen hv_ne
                                  (by simpa using hc)
                                refine ⟨by rcases hfl with rfl | rfl <;> decide, rfl,
                                  fun α hα => ?_⟩
                                have h1 := hev_t α hα
                                rw [hdrop_il, xorEvalList_cons, htrue α hα] at h1
                                rw [h1]
                                rcases hfl with rfl | rfl <;>
                                  cases xorEvalList α ((tmp.take na.toNat).map BitVec.toNat) <;>
                                  cases xorEvalList α ((rawS.drop (il.toNat + 1)).map
                                    BitVec.toNat) <;> decide
                            · ftactic =>
                                have hfalse := t1_vals_le0_false hvs0 (by omega) hr0_vlen hv_ne
                                  (by simpa using hc)
                                refine ⟨hfl, rfl, fun α hα => ?_⟩
                                have h1 := hev_t α hα
                                rw [hdrop_il, xorEvalList_cons, hfalse α hα] at h1
                                simpa using h1
                      · ftactic =>
                          rename_i m_new _pk hpk_eq _hpk_len hm_new
                          rw [hpk_eq] at hm_new
                          have hfl' : fl ^^^ (r0 &&& 1#32) = 0#32 ∨
                              fl ^^^ (r0 &&& 1#32) = 1#32 := by
                            rcases hfl with rfl | rfl <;>
                              rcases ev_bv32_and1_eq01 r0 with h | h <;> simp [h]
                          have hna1 : (na + 1).toNat = na.toNat + 1 := by bv_omega
                          refine ⟨hfl', by rw [hna1]; omega,
                            tmp.set na.toNat (r0 &&& ~~~1#32), by simp [htl],
                            (fun k hk1 hk2 => by
                              rw [List.getElem?_set_ne (by omega)]
                              exact htail k (by omega) hk2),
                            (fun k hk => by
                              rw [hna1] at hk
                              by_cases hkn : k = na.toNat
                              · subst hkn
                                rw [List.getElem?_set_self (by omega), Option.getD_some]
                                exact t1_bv32_and_not1_lt hr0_lt
                              · rw [List.getElem?_set_ne (by omega)]
                                exact hlt_t k (by omega)),
                            (fun α hα => by
                              rw [hna1, t1_xor_take_set_append α (by omega)]
                              have h1 := hev_t α hα
                              rw [hdrop_il, xorEvalList_cons] at h1
                              exact t1_il_step_eval α hfl h1),
                            by framecalc using hm_new⟩) ?_
            intro J653 hJ653
            cases is_simp
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    refine ⟨?_, rfl⟩
                    dsimp only [r0, t1SubstLit]
                    rw [← hget_il, ite_eq_left ⟨rfl, hc⟩]
                · ftactic =>
                    refine ⟨?_, rfl⟩
                    dsimp only [r0, t1SubstLit]
                    rw [← hget_il, ite_eq_right (fun h => hc h.2)]
            · sym =>
                fsteps_nogrp
                ftactic =>
                  refine ⟨?_, rfl⟩
                  dsimp only [r0, t1SubstLit]
                  rw [← hget_il, ite_eq_right (by simp)]
        · ftactic =>
            have hil_eq : il.toNat = eff_a.toNat := by omega
            refine hK fl na tmp mk hfl (Nat.le_trans hna_il hil_eff) htl hlt_t ?_ hmk
            intro α hα
            have h1 := hev_t α hα
            rwa [hil_eq, List.drop_of_length_le (by omega), List.map_nil,
              xorEvalList_nil, Bool.bne_false] at h1)

/-- FrameCalc V2 WP proof of `evTag1Expr` (XOR gate re-evaluation branch in
`kissat_congruence_eval_gate`). -/
public theorem ev_tag1_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep p16_0 gtype eff_a lhs mword mode dst_lit : BitVec 32} {is_simp : Bool}
    {J543 : Cont [i32, i32, i32, .bool, .bool, .bool]} {J544 : Cont []}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 1#32)
    (hs0 : vsi0.scratch_buf[g_n]? = some lhs)
    (hs1 : vsi0.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vsi0.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vsi0.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (heff_le : eff_a.toNat ≤ p16_0.toNat)
    (heff_cv : eff_a.toNat ≤ h0.cur_vars.toNat) (heff_max : eff_a.toNat ≤ maxA)
    (hscr_ge : g_n + 2 + eff_a.toNat ≤ vsi0.scratch_buf.length)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hxor0 : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((vsi0.scratch_buf.drop (g_n + 2)).take eff_a.toNat).map BitVec.toNat))
    (hmode_eqv : is_simp = false → dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_a.toNat, (vsi0.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi0.tmp_lits[k]? = vsi0.scratch_buf[g_n + 2 + k]?)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ543 : ∀ lhs' har' nh' ch' h' vs' m',
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs' ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs' vs'.tmp_lits) →
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs') →
      EvHeap h' hp vs' R m' → J543 (lhs', gtype, har', nh', ch', false, ()) m')
    (hJ544 : J544 () m0) :
    wp Γ Q X (evTag1Expr hp g ctrl64 hi0.scratch_buf hi0.tmp_lits hi0.values next_ep p16_0 gtype
      eff_a lhs mode dst_lit is_simp J543 J544) m0 := by
  subst hctrl hg_n
  have hmx := hok0.1.core.bounds.max_vars_lt
  have hsc := hok0.1.core.caps.scratch_cap_lt; unfold dimacsBound at hmx hsc
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hcv := hok0.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  have hscl0 : vsi0.scratch_buf.length = hi0.scratch_cap.toNat :=
    hok0.1.arr_lens .scratch_buf (by decide)
  have heff_le4 : eff_a.toNat ≤ 4 := by omega
  have hrawS_xor : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((vsi0.tmp_lits.take eff_a.toNat).map (t1SubstLit is_simp mode dst_lit)).map
        BitVec.toNat) :=
    t1_rawS_xor hscr_ge (by omega) hxor0 (fun h => (hmode_eqv h).2)
      (fun k hk => (htmp_i k hk).2)
  unfold evTag1Expr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine t1_eval_loop_wp Γ
        (K := fun p548_0 p548_1 =>
          evL2 (.xor i32) (.var lhs) (.var p548_0) fun v649 =>
          evL2 (.mul i64) (.var g) (.imm 4) fun v650 =>
          evL2 (.add i64) (.var hi0.scratch_buf) (.var v650) fun v651 =>
          .store (t := i32) (.var v649) (.var v651) (
          evTag1DedupExpr hp g ctrl64 hi0.scratch_buf hi0.tmp_lits next_ep p16_0 gtype eff_a
            v649 p548_1 is_simp J543))
        hmx hcv_nat hcv_le htmpl0 hvlen0 hvs0 heff_cv hmode_eqv
        (fun k hk => (htmp_i k hk).1) hrawS_xor (t1_carve_tmp_vals hm0) ?_
      intro fl na tmp mk hfl hna_eff htl hlt_t hev_t hmk
      let vsi1 := vsi0.set .tmp_lits tmp
      have hm1 : EvHeap hi0 hp vsi1 R mk := t1_pack_tmp_vals hmk
      have hok1 : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q
          ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi1 := evCoreOk_tmp hok0 htl
      have hscr1 : vsi1.scratch_buf = vsi0.scratch_buf :=
        ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi0 (by decide) tmp
      have hgn_lt : g.toNat < vsi1.scratch_buf.length := by rw [hscr1]; omega
      have hm_sc := ev_carve_single_heap (a := .scratch_buf) (by decide) hm1
      change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf vsi1.scratch_buf ⋆
        (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsi1 ⋆ R)) mk at hm_sc
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_new _pk hpk_eq _hpk_len hm_new
          rw [hpk_eq] at hm_new
          let lhs1 := lhs ^^^ fl
          let scr_g := vsi1.scratch_buf.set g.toNat lhs1
          let vsi_g := vsi1.set .scratch_buf scr_g
          have hlhs1_lt : lhs1.toNat < 2 * h0.cur_vars.toNat := t1_xor_fl_lt hlhs_lt hfl
          have htmp_g : vsi_g.tmp_lits = tmp :=
            (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vsi1
              (by decide) scr_g).trans (ArrVals.get_set_self vsi0 .tmp_lits tmp)
          have hxor1 : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
              ((vsi_g.tmp_lits.take na.toNat).map BitVec.toNat) := by
            rw [htmp_g]
            intro α hα
            rw [t1_xor_eval_flip_lhs α lhs fl hfl, hev_t α hα]
            cases xorEvalList α ((tmp.take na.toNat).map BitVec.toNat) <;>
              cases decide (fl = 1#32) <;> rfl
          have hok_g := evCoreOkGarb_of_set_lhs hok1 (by rw [hscr1]; exact hs1) hlhs1_lt
          have hm_g : EvHeap hi0 hp vsi_g R m_new :=
            ev_set_single_heap (a := .scratch_buf) (by decide) rfl (v := scr_g) (by
              change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf
                ((vsi1.set .scratch_buf scr_g).get .scratch_buf) ⋆
                (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsi1 ⋆ R)) m_new
              rw [ArrVals.get_set_self vsi1 .scratch_buf scr_g]
              framecalc using hm_new)
          have hs0_g : vsi_g.scratch_buf[g.toNat]? = some lhs1 := List.getElem?_set_self hgn_lt
          have hs1_g : vsi_g.scratch_buf[g.toNat + 1]? = some mword := by
            change scr_g[g.toNat + 1]? = some mword
            rw [List.getElem?_set_ne (by omega), hscr1]; exact hs1
          have hns0_g : vsi_g.scratch_buf[g.toNat + 2]? ≠ some 0xFFFFFFFF#32 := by
            change scr_g[g.toNat + 2]? ≠ some 0xFFFFFFFF#32
            rw [List.getElem?_set_ne (by omega), hscr1]; exact hns0
          have hns1_g : vsi_g.scratch_buf[g.toNat + 3]? ≠ some 0xFFFFFFFF#32 := by
            change scr_g[g.toNat + 3]? ≠ some 0xFFFFFFFF#32
            rw [List.getElem?_set_ne (by omega), hscr1]; exact hns1
          exact ev_tag1_dedup_wp Γ hSort hUnit hEquiv rfl rfl hgtype hs0_g hs1_g hp16
            htag har_lo har_hi hns0_g hns1_g hna_eff heff_le heff_le4 heff_cv heff_max
            hlhs1_lt (by rw [htmp_g]; exact hlt_t) hxor1 hok_g hm_g hQ2
            (fun har' nh' ch' h' vs' m' ht hf hm' =>
              hJ543 lhs1 har' nh' ch' h' vs' m' ht hf hm')

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
