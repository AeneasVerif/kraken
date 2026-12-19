/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistPhases
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Congruence Worklist-Merge Phase Helpers (`Proofs.Congruence.WorklistInit`)

WP phase expressions and proofs factored out of `kissat_congruence_worklist_merge.lean`:
1. `wl_mrg_rehashLoopExpr` / `wl_mrg_rehashLoop_wp`: post-flip gate-sequence rehash loop.
2. `wl_mrg_postFlipRehashExpr` / `wl_mrg_postFlipRehash_wp`: post-flip grow-50 / rehash-75 phase.
3. `wl_mrg_reappendExpr` / `wl_mrg_reappend_wp`: post-`eval_gate` re-watch operand scan & append.
4. `wl_mrg_bktLoopExpr` / `wl_mrg_bktLoop_wp`: occurrence-bucket linked-list traversal loop.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 0. Pure Arithmetic, Address, Heap & Memory Micro-Kit -/

private theorem wi_d {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem wi_ite_pos {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
private theorem wi_ite_neg {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

private theorem wi_set_ite_len {α : Type _} {p : Prop} [Decidable p]
    {xs : List α} {i j : Nat} {a b : α} :
    (if p then xs.set i a else xs.set j b).length = xs.length := by
  by_cases hp : p
  · rw [wi_ite_pos hp, List.length_set]
  · rw [wi_ite_neg hp, List.length_set]

private theorem wi_set_ite_get?_ne {α : Type _} {p : Prop} [Decidable p]
    {xs : List α} {i j k : Nat} {a b : α} (h1 : p → i ≠ k) (h2 : ¬p → j ≠ k) :
    (if p then xs.set i a else xs.set j b)[k]? = xs[k]? := by
  by_cases hp : p
  · rw [wi_ite_pos hp]; exact List.getElem?_set_ne (h1 hp)
  · rw [wi_ite_neg hp]; exact List.getElem?_set_ne (h2 hp)

private theorem wi_le_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h
private theorem wi_add_lt_le {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem wi_add_ne_add {c a b : Nat} (h : a ≠ b) : c + a ≠ c + b :=
  fun he => h (Nat.add_left_cancel he)
private theorem wi_lt_of_add2_lt {a b : Nat} (h : a + 2 < b) : a < b :=
  Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_succ (a + 1))) h
private theorem wi_add1_lt_of_add2_lt {a b : Nat} (h : a + 2 < b) : a + 1 < b :=
  Nat.lt_trans (Nat.lt_succ_self (a + 1)) h
private theorem wi_sub_lt_sub {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab
private theorem wi_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem wi_dimacs_lt30 {n : Nat} (h : n < dimacsBound) : n < 2 ^ 30 :=
  Nat.lt_trans h (wi_d rfl)
private theorem wi_dimacs_lt32m1 {n : Nat} (h : n < dimacsBound) : n < 2 ^ 32 - 1 :=
  Nat.lt_trans h (wi_d rfl)
private theorem wi_scr_mem : ArrayFieldTag.scratch_buf ∈ congEvalGateArrs := wi_d rfl
private theorem wi_scr_len {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} (hc : CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs) :
    vs.scratch_buf.length = h.scratch_cap.toNat := hc.arr_lens .scratch_buf wi_scr_mem

private theorem wi_lay_t12 {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    0 < occ_bkt ∧ occ_bkt ≤ congOccBktMax ∧ (∃ p : Nat, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p) ∧
    0 < ht_sz ∧ co + 12 ≤ q_off ∧ q_off + occ_bkt ≤ inq_off ∧
    inq_off + congInqWords h.cur_vars.toNat ≤ tail_off ∧ tail_off + occ_bkt ≤ bkt_off ∧
    bkt_off + occ_bkt ≤ ht_off ∧ ht_off + ht_sz ≤ h.scratch_cap.toNat ∧
    (scr[co + 4]?.getD 0#32).toNat < occ_bkt ∧ (scr[co + 5]?.getD 0#32).toNat ≤ occ_bkt ∧
    (∀ k < (scr[co + 5]?.getD 0#32).toNat,
      (scr[q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt]?.getD 0#32).toNat <
        2 * h.cur_vars.toNat) :=
  let t4 := hlay.2.2.2.2; let t8 := t4.2.2.2.2; t8.2.2.2.2

private theorem wi_lay_t16 {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    co + 12 ≤ q_off ∧ q_off + occ_bkt ≤ inq_off ∧
    inq_off + congInqWords h.cur_vars.toNat ≤ tail_off ∧ tail_off + occ_bkt ≤ bkt_off ∧
    bkt_off + occ_bkt ≤ ht_off ∧ ht_off + ht_sz ≤ h.scratch_cap.toNat ∧
    (scr[co + 4]?.getD 0#32).toNat < occ_bkt ∧ (scr[co + 5]?.getD 0#32).toNat ≤ occ_bkt ∧
    (∀ k < (scr[co + 5]?.getD 0#32).toNat,
      (scr[q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt]?.getD 0#32).toNat <
        2 * h.cur_vars.toNat) :=
  (wi_lay_t12 hlay).2.2.2.2

private theorem wi_lay_hc12 {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    co + 12 ≤ h.scratch_cap.toNat := hlay.2.2.1
private theorem wi_lay_hgl {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    g_len ≤ co := hlay.2.2.2.1
private theorem wi_lay_hpos {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    0 < occ_bkt := (wi_lay_t12 hlay).1
private theorem wi_lay_hpow {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p := (wi_lay_t12 hlay).2.2.1
private theorem wi_lay_hcq {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    co + 12 ≤ q_off := (wi_lay_t16 hlay).1
private theorem wi_lay_hqi {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    q_off + occ_bkt ≤ inq_off := (wi_lay_t16 hlay).2.1
private theorem wi_lay_hit {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    inq_off + congInqWords h.cur_vars.toNat ≤ tail_off := (wi_lay_t16 hlay).2.2.1
private theorem wi_lay_htb {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    tail_off + occ_bkt ≤ bkt_off := (wi_lay_t16 hlay).2.2.2.1
private theorem wi_lay_hbh {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    bkt_off + occ_bkt ≤ ht_off := (wi_lay_t16 hlay).2.2.2.2.1
private theorem wi_lay_hhc {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    ht_off + ht_sz ≤ h.scratch_cap.toNat := (wi_lay_t16 hlay).2.2.2.2.2.1
private theorem wi_lay_hqt {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    q_off + occ_bkt ≤ tail_off := Nat.le_trans (wi_lay_hqi hlay) (wi_le_of_add_le (wi_lay_hit hlay))
private theorem wi_lay_hct {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    co + 12 ≤ tail_off := Nat.le_trans (wi_lay_hcq hlay) (wi_le_of_add_le (wi_lay_hqt hlay))
private theorem wi_lay_hcb {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    co + 12 ≤ bkt_off := Nat.le_trans (wi_lay_hct hlay) (wi_le_of_add_le (wi_lay_htb hlay))
private theorem wi_lay_hch {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    co + 12 ≤ ht_off := Nat.le_trans (wi_lay_hcb hlay) (wi_le_of_add_le (wi_lay_hbh hlay))

private theorem wi_gat_mw {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr : List (BitVec 32)} (hg : CongGateAt maxA F_cur cv scr g_len g) :
    ∃ mw, scr[g + 1]? = some mw ∧ g + 2 + congGateStride mw ≤ g_len ∧
      congGateArity mw ≤ congGateStride mw :=
  hg.elim fun _ h1 => h1.elim fun mw h2 => h2.elim fun _ h3 =>
    ⟨mw, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.1⟩

private theorem wi_bv32_setWidth64_eq (x : BitVec 32) :
    BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (wi_d rfl))])

private theorem wi_bv64_add1_tlim {tk tlim : BitVec 64}
    (hlt : tk.toNat < tlim.toNat) (hub : tlim.toNat ≤ 2 ^ 63 - 1) :
    (tk + 1#64).toNat = tk.toNat + 1 :=
  Common.bv64_add1_toNat
    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) (Nat.lt_of_le_of_lt hub (wi_d rfl)))

private theorem wi_bv64_add2_tlim {tk tlim : BitVec 64}
    (hlt : tk.toNat < tlim.toNat) (hub : tlim.toNat ≤ 2 ^ 63 - 1) :
    (tk + 2#64).toNat = tk.toNat + 2 :=
  Common.bv64_add2_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.succ_le_of_lt hlt))
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ hub) (wi_d rfl)))

private theorem wi_bv32_add1 {k ar : BitVec 32} (hlt : k.toNat < ar.toNat) :
    (k + 1#32).toNat = k.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) ar.isLt)

private theorem wi_bv64_add2_zext {g : BitVec 64} {st : BitVec 32}
    (h : g.toNat + 2 + st.toNat < 2 ^ 64) :
    (g + 2#64 + st.setWidth 64).toNat = g.toNat + 2 + st.toNat := by
  have h2 := Common.bv64_add2_toNat (a := g) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
  rw [Common.bv64_add_u32_toNat (h2.symm ▸ h), h2]

private theorem wi_addr_add64 (base a b : BitVec 64) :
    base + (a + b) * 4#64 = base + BitVec.ofNat 64 (i32.bytes * (a.toNat + b.toNat)) := by
  congr 1; change (a + b) * 4#64 = BitVec.ofNat 64 (4 * (a.toNat + b.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.mul_comm]
  rfl

private theorem wi_addr_ofNat_add64 (base : BitVec 64) (off : Nat) (x : BitVec 64) :
    base + (BitVec.ofNat 64 off + x) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (off + x.toNat)) := by
  congr 1; change (BitVec.ofNat 64 off + x) * 4#64 = BitVec.ofNat 64 (4 * (off + x.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.mul_comm]; rfl

private theorem wi_addr_zext (base : BitVec 64) (x : BitVec 32) :
    base + x.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * x.toNat) := by
  congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl

private theorem wi_addr_zext_add (base : BitVec 64) (x : BitVec 32) (c : BitVec 64) :
    base + (x.setWidth 64 + c) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (x.toNat + c.toNat)) := by
  congr 1; change (x.setWidth 64 + c) * 4#64 = BitVec.ofNat 64 (4 * (x.toNat + c.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, wi_bv32_setWidth64_eq, BitVec.ofNat_toNat,
    BitVec.mul_comm]; rfl

private theorem wi_addr_off_zext (base : BitVec 64) (off : Nat) (x : BitVec 32) :
    base + (BitVec.ofNat 64 off + x.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (off + x.toNat)) := by
  congr 1
  change (BitVec.ofNat 64 off + x.setWidth 64) * 4#64 = BitVec.ofNat 64 (4 * (off + x.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, wi_bv32_setWidth64_eq, BitVec.mul_comm]

private theorem wi_addr_g2k (base g : BitVec 64) (k : BitVec 32) :
    base + (g + 2#64 + k.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (g.toNat + 2 + k.toNat)) := by
  congr 1
  change (g + 2#64 + k.setWidth 64) * 4#64 = BitVec.ofNat 64 (4 * (g.toNat + 2 + k.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat,
    wi_bv32_setWidth64_eq, BitVec.mul_comm]; rfl

private def WiBaseState (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (hp : BitVec 64) (h0 h : FullHdr) (vs0 vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs ∧
  CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
  CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len 0 ∧
  CongCtrlLayout h vs.scratch_buf g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
    ht_off ht_sz ∧
  CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf
    g_len ht_off ht_sz ∧
  EvHeap h hp vs R m

private theorem wi_carve_scr_at {h : FullHdr} {hp p : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hp_eq : p = h.scratch_buf) (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) p vs.scratch_buf ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m :=
  hp_eq.symm ▸ wl_carve_scr hm

private theorem wi_pack_scr_at {h : FullHdr} {hp p : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hp_eq : p = h.scratch_buf)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) p scr' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by
  have hself := wl_set_res_sz_self h
  have hp := wl_pack_set_scr (h := h) (rs' := h.res_sz) (hself.symm ▸ hp_eq ▸ hm)
  rwa [hself] at hp

private theorem wi_lit_mark_set_scr (vs : ArrVals) (s : List (BitVec 32)) :
    (vs.set .scratch_buf s).lit_mark = vs.lit_mark :=
  ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vs ArrayFieldTag.noConfusion s

private theorem wi_sep2_in {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by rw [sep_comm A B, sep_assoc] at h; exact h
private theorem wi_sep2_out {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc, sep_comm B A] at h; exact h

private theorem wi_loop_ghost {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]} {entry : Tup Cont [ts] → Expr Val Cont rs}
    {Ghost : Type _} (Inv : Ghost → Tup Val ts → Mem 64 → Prop) (μ : Ghost → Nat)
    (hentry : ∀ J : Cont ts, (∀ g xs m', Inv g xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) g xs m', Inv g xs m' →
      (∀ g' ys m'', μ g' < μ g → Inv g' ys m'' → J ys m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_group (fun n xs m' => ∃ g, μ g = n ∧ Inv g xs m')
    (fun J _ xs m' ih h => h.elim fun g h => hbody J g xs m' h.2 fun g' ys m'' hlt hi' =>
      ih (μ g') ys m'' (h.1 ▸ hlt) ⟨g', rfl, hi'⟩)
    (fun J hJ => hentry J fun g xs m' hi => hJ (μ g) xs m' ⟨g, rfl, hi⟩)

private theorem wi_loadVal_hdr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : EvHeap h hp vs R m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ wi_d rfl)
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h congEvalGateArrs vs ⋆ R)) m := by
    dsimp only [EvHeap] at hm; rwa [sep_assoc] at hm
  rw [hsp, sep_assoc] at hm1; exact loadVal_cell64 hm1

private theorem wi_store_hdr_scr {h h' : FullHdr} {hp p : BitVec 64} {scr : List (BitVec 32)}
    {vs : ArrVals} {R : Mem 64 → Prop} {off : Nat} {v0 v : BitVec 64} {m : Mem 64}
    {K : Mem 64 → Prop} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) p scr ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ array (t := i32) p scr ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m' → K m') :
    storeOk m i64 (hp + BitVec.ofNat 64 off) ∧ K (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ wi_d rfl
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (array (t := i32) p scr ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R))) m := by
    rwa [sep_assoc] at hm
  rw [hsp, sep_assoc] at hm1
  have hs := store_cell64 v hm1
  refine ⟨hs.1, hk _ ?_⟩
  show (bytes hp h'.toBytes ⋆ array (t := i32) p scr ⋆
    (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) _
  rw [sep_assoc, ← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hs.2

private theorem wi_load_scr {P Qr : Mem 64 → Prop} {base addr : BitVec 64}
    {scr : List (BitVec 32)} {n : Nat} {m : Mem 64}
    (heq : addr = base + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < scr.length)
    (hm : (P ⋆ array (t := i32) base scr ⋆ Qr) m) :
    loadVal m i32 addr = some (scr[n]'hlt) :=
  heq ▸ loadVal_array (wi_d rfl) hlt (wi_sep2_in hm)

private theorem wi_load_scr_some {P Qr : Mem 64 → Prop} {base addr : BitVec 64}
    {scr : List (BitVec 32)} {n : Nat} {v : BitVec 32} {m : Mem 64}
    (heq : addr = base + BitVec.ofNat 64 (i32.bytes * n)) (hv : scr[n]? = some v)
    (hm : (P ⋆ array (t := i32) base scr ⋆ Qr) m) :
    loadVal m i32 addr = some v :=
  have hs := List.getElem?_eq_some_iff.mp hv
  hs.2 ▸ wi_load_scr heq hs.1 hm

private theorem wi_store_scr {P Qr : Mem 64 → Prop} {base addr : BitVec 64}
    {scr : List (BitVec 32)} {n : Nat} {v : BitVec 32} {m : Mem 64} {K : Mem 64 → Prop}
    (heq : addr = base + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < scr.length)
    (hm : (P ⋆ array (t := i32) base scr ⋆ Qr) m)
    (hk : ∀ m', (P ⋆ array (t := i32) base (scr.set n v) ⋆ Qr) m' → K m') :
    storeOk m i32 addr ∧ K (storeMem m i32 addr v) :=
  have hs := store_array v (wi_d rfl) hlt (wi_sep2_in hm)
  ⟨heq ▸ hs.1, hk _ (wi_sep2_out (heq ▸ hs.2))⟩

private theorem wi_reappend_fin_eq {s : List (BitVec 32)} {pt pt' nd : BitVec 32} {b t : Nat}
    (hpt : pt = pt') :
    (if pt = 4294967295#32 then s.set b nd else s.set (pt.toNat + 2) nd).set t nd =
      (if pt' = 0xFFFFFFFF#32 then s.set b (BitVec.ofNat 32 nd.toNat)
       else s.set (pt'.toNat + 2) (BitVec.ofNat 32 nd.toNat)).set t (BitVec.ofNat 32 nd.toNat) := by
  subst hpt; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem wi_reappend_ctrl_eq {g_len occ_end co bkt_off tail_off : Nat}
    {scr1 : List (BitVec 32)} {pt nd32 : BitVec 32} {b : Nat}
    (hct : co + 12 ≤ tail_off) (hcb : co + 12 ≤ bkt_off) (ho_le : occ_end ≤ co)
    (hpt_off : pt ≠ 4294967295#32 → CongOccNodeOff g_len occ_end pt.toNat)
    {j : Nat} (hj : j ≤ 11) :
    ((if pt = 4294967295#32 then scr1.set (bkt_off + b) nd32
      else scr1.set (pt.toNat + 2) nd32).set (tail_off + b) nd32)[co + j]? = scr1[co + j]? := by
  have hj12 : co + j < co + 12 := Nat.add_lt_add_left (Nat.lt_succ_of_le hj) co
  rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj12
        (Nat.le_trans hct (Nat.le_add_right _ _)))),
    wi_set_ite_get?_ne
      (fun _ => Nat.ne_of_gt (Nat.lt_of_lt_of_le hj12 (Nat.le_trans hcb (Nat.le_add_right _ _))))
      (fun hne => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpt_off hne).2.1
        (Nat.le_trans ho_le (Nat.le_add_right _ _))))]

private theorem wi_detach_reappend_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h : FullHdr} {vs : ArrVals} {scr0 : List (BitVec 32)}
    {hp scrPtr ctrl_off : BitVec 64} {bkt32 nd nxt32 : BitVec 32} {rest : List Nat}
    {R : Mem 64 → Prop} {kNext : Expr Val Cont [i64]}
    (hsp : scrPtr = h.scratch_buf) (hctrl_lt : ctrl_off.toNat < h.scratch_cap.toNat)
    (hsc_lt : h.scratch_cap.toNat < dimacsBound) (hlen0 : scr0.length = h.scratch_cap.toNat)
    (hbkt_lt : bkt32.toNat < occ_bkt)
    (hlay0 : CongCtrlLayout h scr0 g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz)
    (hseq0 : CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat scr0 g_len 0)
    (hht0 : CongHtInv congAndArityMax F_cur h.cur_vars.toNat scr0 scr0 g_len ht_off ht_sz)
    (hbkt0 : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      scr0 nd (nd.toNat :: rest))
    (hnxt0 : nxt32 = scr0[nd.toNat + 2]?.getD 4294967295#32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) scrPtr scr0 ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m)
    (hk : ∀ (scr_fin : List (BitVec 32)) (m_f : Mem 64),
      scr_fin.length = h.scratch_cap.toNat →
      (∀ j ≤ 11, scr_fin[ctrl_off.toNat + j]? = scr0[ctrl_off.toNat + j]?) →
      CongCtrlLayout h scr_fin g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz →
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat scr_fin g_len 0 →
      CongHtInv congAndArityMax F_cur h.cur_vars.toNat scr_fin scr_fin g_len ht_off ht_sz →
      WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off scr_fin nxt32 rest →
      EvHeap h hp (vs.set .scratch_buf scr_fin) R m_f → wp Γ Q X kNext m_f) :
    wp Γ Q X
      (.let_ ⟨.zext 32 64, (.var nd, ())⟩ fun p =>
       .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
       .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
       .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
       .store (t := i32) (.imm 4294967295) (.var p.fst)
         (.let_ ⟨.zext 32 64, (.var bkt32, ())⟩ fun p1 =>
          .let_ ⟨.add i64, (.var (BitVec.ofNat 64 tail_off), (.var p1.fst, ()))⟩ fun p2 =>
          .let_ ⟨.mul i64, (.var p2.fst, (.imm 4, ()))⟩ fun p3 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p3.fst, ()))⟩ fun p4 =>
          .load i32 (.var p4.fst) fun ld =>
          .group (fun _Js =>
            .cons (fun (_p : Tup Val []) =>
              .let_ ⟨.zext 32 64, (.var bkt32, ())⟩ fun p =>
              .let_ ⟨.add i64, (.var (BitVec.ofNat 64 tail_off), (.var p.fst, ()))⟩ fun p =>
              .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
              .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
              .store (t := i32) (.var nd) (.var p.fst) kNext)
            .nil) fun Js =>
          .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, (.imm 4294967295, ()))⟩ fun p5 =>
          .jnz (.var p5.fst)
            (.let_ ⟨.zext 32 64, (.var bkt32, ())⟩ fun p =>
             .let_ ⟨.add i64, (.var (BitVec.ofNat 64 bkt_off), (.var p.fst, ()))⟩ fun p =>
             .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
             .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
             .store (t := i32) (.var nd) (.var p.fst) (.jump Js.fst ()))
            (.let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p =>
             .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
             .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
             .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
             .store (t := i32) (.var nd) (.var p.fst) (.jump Js.fst ())))) m := by
  have htb := wi_lay_htb hlay0; have hbh := wi_lay_hbh hlay0; have hhc := wi_lay_hhc hlay0
  have hct := wi_lay_hct hlay0; have hcb := wi_lay_hcb hlay0
  have hu_off : CongOccNodeOff g_len occ_end nd.toNat := hbkt0.2.2.2.2.1 nd.toNat List.mem_cons_self
  have ho_le_ctrl : occ_end ≤ ctrl_off.toNat := hbkt0.2.1
  have ho_cap : occ_end < h.scratch_cap.toNat := Nat.lt_of_le_of_lt ho_le_ctrl hctrl_lt
  have hu2_lt : nd.toNat + 2 < scr0.length := hlen0.symm ▸ Nat.lt_trans hu_off.2.1 ho_cap
  have hre := wlMergeBktOk_reappend hsc_lt hlay0 hlen0 hseq0 hht0
    (by rw [BitVec.ofNat_toNat]; exact hbkt0) hbkt_lt hnxt0
  let scr1 := scr0.set (nd.toNat + 2) 4294967295#32
  have hlen1 : scr1.length = h.scratch_cap.toNat := List.length_set.trans hlen0
  have hcap := wi_le_of_add_le hhc
  have htl_lt : tail_off + bkt32.toNat < scr1.length :=
    hlen1.symm ▸ Nat.lt_of_lt_of_le (wi_add_lt_le hbkt_lt htb)
      (Nat.le_trans (wi_le_of_add_le hbh) hcap)
  have hbk_lt : bkt_off + bkt32.toNat < scr1.length :=
    hlen1.symm ▸ Nat.lt_of_lt_of_le (wi_add_lt_le hbkt_lt hbh) hcap
  have hu2_tail : nd.toNat + 2 < tail_off :=
    Nat.lt_of_lt_of_le hu_off.2.1 (Nat.le_trans ho_le_ctrl (wi_le_of_add_le hct))
  let pt := scr1[tail_off + bkt32.toNat]'htl_lt
  have hpt_eq : pt = scr0[tail_off + bkt32.toNat]?.getD 4294967295#32 := by
    have hne : scr1[tail_off + bkt32.toNat]? = scr0[tail_off + bkt32.toNat]? :=
      List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu2_tail (Nat.le_add_right _ _)))
    rw [List.getElem?_eq_getElem htl_lt] at hne; rw [← hne, Option.getD_some]
  let scr_mid := if pt = 4294967295#32 then scr1.set (bkt_off + bkt32.toNat) nd
    else scr1.set (pt.toNat + 2) nd
  let scr_fin := scr_mid.set (tail_off + bkt32.toNat) nd
  refine wi_store_scr (wi_addr_zext_add scrPtr nd 2#64) hu2_lt hm fun m1 hm1 =>
    ⟨pt, wi_load_scr (wi_addr_off_zext scrPtr tail_off bkt32) htl_lt hm1,
     wp_join0 (fun m_in => (Eq (h.At hp) ⋆ array (t := i32) scrPtr scr_mid ⋆
        (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m_in)
      (fun _ m_in hm_in => wi_store_scr (wi_addr_off_zext scrPtr tail_off bkt32)
        ((wi_set_ite_len (p := pt = 4294967295#32)).symm ▸ htl_lt) hm_in fun m_f hm_f => by
          have hfin : scr_fin =
              (if scr0[tail_off + bkt32.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then
                scr1.set (bkt_off + bkt32.toNat) (BitVec.ofNat 32 nd.toNat)
              else
                scr1.set ((scr0[tail_off + bkt32.toNat]?.getD 0xFFFFFFFF#32).toNat + 2)
                  (BitVec.ofNat 32 nd.toNat)).set
                (tail_off + bkt32.toNat) (BitVec.ofNat 32 nd.toNat) :=
            wi_reappend_fin_eq (s := scr1) (nd := nd) (b := bkt_off + bkt32.toNat)
              (t := tail_off + bkt32.toNat) hpt_eq
          exact hk scr_fin m_f (hfin.symm ▸ hre.2.1)
            (fun j hj => by
              have h1 := wi_reappend_ctrl_eq (scr1 := scr1) (pt := pt) (nd32 := nd)
                (b := bkt32.toNat) hct hcb ho_le_ctrl
                (fun hne => hpt_eq.symm ▸ hre.1 (hpt_eq ▸ hne)) hj
              exact h1.trans (List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu_off.2.1
                (Nat.le_trans ho_le_ctrl (Nat.le_add_right _ _))))))
            (hfin.symm ▸ hre.2.2.1) (hfin.symm ▸ hre.2.2.2.1)
            (hfin.symm ▸ hre.2.2.2.2.1) (hfin.symm ▸ hre.2.2.2.2.2) (wi_pack_scr_at hsp hm_f))
      (fun _ hJ =>
        ⟨fun hpt => wi_store_scr (wi_addr_off_zext scrPtr bkt_off bkt32) hbk_lt hm1 fun m' hm' =>
          have h : pt = 4294967295#32 := of_decide_eq_true hpt
          hJ m' (by dsimp only [scr_mid]; rwa [wi_ite_pos h]),
         fun hpt =>
          have hne : pt ≠ 4294967295#32 := of_decide_eq_false hpt
          wi_store_scr (wi_addr_zext_add scrPtr pt 2#64)
            (hlen1.symm ▸ Nat.lt_trans (hpt_eq.symm ▸ hre.1 (hpt_eq ▸ hne)).2.1 ho_cap)
            hm1 fun m' hm' => hJ m' (by dsimp only [scr_mid]; rwa [wi_ite_neg hne])⟩)⟩

/-- `LitEquiv` is preserved under XOR with `1#32` (polarity flip). -/
public theorem wl_mrg_litEquiv_xor1 {f : CNF Nat} {a b : BitVec 32}
    (h : LitEquiv f a.toNat b.toNat) :
    LitEquiv f (a ^^^ 1#32).toNat (b ^^^ 1#32).toNat := by
  rw [Common.bv32_xor1_toNat, Common.bv32_xor1_toNat]
  exact LitEquiv.neg h

/-- Polarity flip `(x ^^^ 1#32)` preserves `< 2 * ub`. -/
public theorem wl_mrg_bv32_xor1_lt {x : BitVec 32} {ub : Nat}
    (hx : x.toNat < 2 * ub) : (x ^^^ 1#32).toNat < 2 * ub :=
  Common.bv32_xor1_lt hx

/-- Rehash-table index-7 write (`ht_sz <<< 1`) preserves `CongOccListsOk`. -/
private theorem wl_mrg_grow_occ_pres
    {h : FullHdr} {g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {scr : List (BitVec 32)} {ht_sz2 : BitVec 64}
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hocc : CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr) :
    CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off
      (scr.set (ctrl_off + 7) (BitVec.setWidth 32 ht_sz2)) := by
  have hc7 : ctrl_off + 7 < ctrl_off + 12 := Nat.add_lt_add_left (wi_d rfl) ctrl_off
  refine congOccListsOk_frame hocc
    (fun idx hi => List.getElem?_set_ne (Nat.ne_of_gt
      (Nat.lt_of_lt_of_le hi (Nat.le_trans hocc.2.1 (Nat.le_add_right _ _)))))
    (fun b _ => List.getElem?_set_ne (Nat.ne_of_lt
      (Nat.lt_of_lt_of_le hc7 (Nat.le_trans (wi_lay_hcb hlay) (Nat.le_add_right _ _)))))
    (fun b _ => List.getElem?_set_ne (Nat.ne_of_lt
      (Nat.lt_of_lt_of_le hc7 (Nat.le_trans (wi_lay_hct hlay) (Nat.le_add_right _ _)))))

/-- Updating `res_sz` and `scratch_buf` (preserving length) preserves `CongCoreState`. -/
public theorem wl_mrg_coreState_set_scr_res {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {scr' : List (BitVec 32)} {rs' : BitVec 64}
    (hc : CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs)
    (hlen : scr'.length = h.scratch_cap.toNat) :
    CongCoreState F0 F_cur congEvalGateArrs h0 (h.set_res_sz rs') vs0
      (vs.set .scratch_buf scr') := by
  let h' := h.set_res_sz rs'
  let vs' := vs.set .scratch_buf scr'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha scr'
  have hlen' : ArrLensOk h' congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs
      rw [show vs'.get .scratch_buf = scr' from ArrVals.get_set_self vs .scratch_buf scr']
      exact hlen
    · rw [hun a hs]; exact hc.arr_lens a ha
  have hcore' := cg_congDenseCore_congr (h' := h') hc.core rfl rfl rfl rfl rfl rfl
    hc.core.cur_level_zero rfl rfl hc.core.witness.inconsistent_sound
    (hun .values ArrayFieldTag.noConfusion) (hun .level ArrayFieldTag.noConfusion)
    (hun .reason ArrayFieldTag.noConfusion) (hun .trail ArrayFieldTag.noConfusion)
    (hun .trail_pos ArrayFieldTag.noConfusion) (hun .frame_trail ArrayFieldTag.noConfusion)
    (hun .arena ArrayFieldTag.noConfusion) (hun .watch_vec ArrayFieldTag.noConfusion)
    (hun .watch_stk ArrayFieldTag.noConfusion)
  refine ⟨hlen', hcore', hc.hdr.trans hhdr, ?_, ?_, ?_⟩
  · rw [show vs'.arena = vs.arena from hun .arena ArrayFieldTag.noConfusion]; exact hc.arena_refs
  · rw [show vs'.repr = vs.repr from hun .repr ArrayFieldTag.noConfusion]; exact hc.repr_inv
  · rw [show vs'.glue_used = vs.glue_used from hun .glue_used ArrayFieldTag.noConfusion]
    exact hc.glue_used23_eq

/-- Hash-table clear step without requiring unconditional `CongOccListsOk`. -/
private theorem wl_mrg_clear_step {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {P : Prop} {scrh : List (BitVec 32)} {ih : BitVec 64}
    (hlay : CongCtrlLayout h scrh g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hlen : scrh.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scrh g_len 0)
    (hzero : ∀ k, k < ih.toNat → scrh[ht_off + k]?.getD 4294967295#32 = 4294967295#32)
    (hocc : P → CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scrh)
    (hi_lt : ih.toNat < ht_sz) :
    let scrh' := scrh.set (ht_off + ih.toNat) 4294967295#32
    scrh'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scrh' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scrh' g_len 0 ∧
    (∀ k, k < ih.toNat + 1 → scrh'[ht_off + k]?.getD 4294967295#32 = 4294967295#32) ∧
    (P → CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scrh') := by
  intro scrh'
  have hco_ht : co ≤ ht_off := wi_le_of_add_le (wi_lay_hch hlay)
  have hqt : q_off + occ_bkt ≤ ht_off :=
    Nat.le_trans (wi_lay_hqt hlay)
      (Nat.le_trans (wi_le_of_add_le (wi_lay_htb hlay)) (wi_le_of_add_le (wi_lay_hbh hlay)))
  have hno : ∀ idx, idx < ht_off → scrh'[idx]? = scrh[idx]? := fun idx hi =>
    List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))
  have hpre : ∀ idx < g_len, scrh'[idx]? = scrh[idx]? := fun idx hi =>
    hno idx (Nat.lt_of_lt_of_le hi (Nat.le_trans (wi_lay_hgl hlay) hco_ht))
  have hlen' : scrh'.length = h.scratch_cap.toNat := List.length_set.trans hlen
  refine ⟨hlen',
    wl_ctrl_same_of_agree hlay (hlen'.trans hlen.symm)
      (fun idx hk => hno idx (Nat.lt_of_lt_of_le hk.2 hqt)),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq, fun k hk => ?_, fun hp => ?_⟩
  · by_cases hke : k = ih.toNat
    · subst hke
      rw [show scrh'[ht_off + ih.toNat]? = some 4294967295#32 from
        List.getElem?_set_self (hlen.symm ▸ wi_add_lt_le hi_lt (wi_lay_hhc hlay))]
      rfl
    · rw [List.getElem?_set_ne (wi_add_ne_add (Ne.symm hke))]
      exact hzero k (wi_lt_of_lt_succ_ne hk hke)
  · have ho := hocc hp
    exact congOccListsOk_frame ho
      (fun idx hi => hno idx (Nat.lt_of_lt_of_le hi (Nat.le_trans ho.2.1 hco_ht)))
      (fun b hb => hno (bkt_off + b) (wi_add_lt_le hb (wi_lay_hbh hlay)))
      (fun b hb => hno (tail_off + b) (Nat.lt_of_lt_of_le (wi_add_lt_le hb (wi_lay_htb hlay))
        (wi_le_of_add_le (wi_lay_hbh hlay))))

/-- Mode update at `ctrl_off + 10` / `ctrl_off + 11` with guarded `CongOccListsOk`. -/
public theorem wl_mrg_set_mode_pres {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {P : Prop} {scr : List (BitVec 32)} {mval : BitVec 32} (j : Nat)
    (hj : j = 10 ∨ j = 11)
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hlen : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hocc : P → CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr) :
    let scr' := scr.set (co + j) mval
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    (P → CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr') := by
  intro scr'
  have hj_lt12 : j < 12 := hj.elim (fun e => e.symm ▸ wi_d rfl) (fun e => e.symm ▸ wi_d rfl)
  have hj_ge10 : 10 ≤ j := hj.elim (fun e => e.symm ▸ Nat.le_refl 10) (fun e => e.symm ▸ wi_d rfl)
  have hct := wi_lay_hct hlay; have hcb := wi_lay_hcb hlay; have hch := wi_lay_hch hlay
  have hcq := wi_lay_hcq hlay
  have hne : ∀ idx, idx ≠ co + j → scr'[idx]? = scr[idx]? :=
    fun idx hne => List.getElem?_set_ne (Ne.symm hne)
  have hne_k : ∀ {k}, decide (k < 10) = true → scr'[co + k]? = scr[co + k]? := fun hk =>
    hne _ (wi_add_ne_add (Nat.ne_of_lt (Nat.lt_of_lt_of_le (wi_d hk) hj_ge10)))
  have hcoj_lt12 : co + j < co + 12 := Nat.add_lt_add_left hj_lt12 co
  have hpre : ∀ idx < g_len, scr'[idx]? = scr[idx]? := fun idx hi =>
    hne idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi
      (Nat.le_trans (wi_lay_hgl hlay) (Nat.le_add_right co j))))
  let t5 := hlay.2.2.2.2.2; let t12 := wi_lay_t12 hlay; let t16 := wi_lay_t16 hlay
  let t22 := t16.2.2.2.2.2.2
  have hlay_out : CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz :=
    ⟨hlay.1, hlay.2.1, hlay.2.2.1, hlay.2.2.2.1, hlay.2.2.2.2.1,
      (congrArg (Option.getD · 0#32) (hne co (Nat.ne_of_lt (Nat.lt_add_of_pos_right
        (Nat.lt_of_lt_of_le (wi_d rfl) hj_ge10))))).trans t5.1,
      (congrArg (Option.getD · 0#32) (hne_k rfl)).trans t5.2.1,
      (congrArg (Option.getD · 0#32) (hne_k rfl)).trans t5.2.2.1,
      (congrArg (Option.getD · 0#32) (hne_k rfl)).trans t5.2.2.2.1,
      (congrArg (Option.getD · 0#32) (hne_k rfl)).trans t5.2.2.2.2.1,
      (congrArg (Option.getD · 0#32) (hne_k rfl)).trans t5.2.2.2.2.2.1,
      (congrArg (Option.getD · 0#32) (hne_k rfl)).trans t5.2.2.2.2.2.2.1,
      t12.1, t12.2.1, t12.2.2.1, t12.2.2.2.1, t16.1, t16.2.1, t16.2.2.1,
      t16.2.2.2.1, t16.2.2.2.2.1, t16.2.2.2.2.2.1,
      (hne_k (k := 4) rfl).symm ▸ t22.1, (hne_k (k := 5) rfl).symm ▸ t22.2.1,
      fun k hk => by
        rw [hne_k rfl] at hk; rw [hne_k rfl]
        rw [hne (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt)
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le hcoj_lt12 (Nat.le_trans hcq (Nat.le_add_right _ _))))]
        exact t22.2.2 k hk⟩
  refine ⟨List.length_set.trans hlen, hlay_out,
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    fun k hk => by
      rw [hne (ht_off + k) (Nat.ne_of_gt (Nat.lt_of_lt_of_le hcoj_lt12
        (Nat.le_trans hch (Nat.le_add_right _ _))))]
      exact (hht k hk).elim Or.inl fun h1 => h1.elim (fun ht => Or.inr (Or.inl ht))
        (fun hg => Or.inr (Or.inr ⟨congGateAt_frame hpre hg.1, congGateInSeq_frame hpre hg.2⟩)),
    fun hp => by
      have ho := hocc hp
      exact congOccListsOk_frame ho
        (fun idx hi => hne idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi
          (Nat.le_trans ho.2.1 (Nat.le_add_right co j)))))
        (fun b _ => hne (bkt_off + b) (Nat.ne_of_gt (Nat.lt_of_lt_of_le hcoj_lt12
          (Nat.le_trans hcb (Nat.le_add_right _ _)))))
        (fun b _ => hne (tail_off + b) (Nat.ne_of_gt (Nat.lt_of_lt_of_le hcoj_lt12
          (Nat.le_trans hct (Nat.le_add_right _ _)))))⟩

/-! ## 1. Post-Flip Rehash Gate Loop (`wl_mrg_rehashLoopExpr` / `wl_mrg_rehashLoop_wp`) -/

/-- QBE IR subexpression for the gate-sequence rehash loop inside
`kissat_congruence_worklist_merge_body`. -/
@[expose] public noncomputable def wl_mrg_rehashLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr gLen tlim htOffBv htSz : V i64) (ep : V i32) (ctrlOff tkIn : V i64)
    (kExit : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (fun Js11 =>
    .cons (fun (p22 : Tup V [i64, i64]) =>
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var p22.snd.fst, (.var gLen, ()))⟩ fun p23 =>
      .jnz (.var p23.fst)
        (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p24 =>
         .load i64 (.var p24.fst) fun ld =>
         .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p25 =>
         .jnz (.var p25.fst)
           (.let_ ⟨.cmp .ult i64 .bool rfl, (.var p22.fst, (.var tlim, ()))⟩ fun p26 =>
            .jnz (.var p26.fst)
              (.let_ ⟨.add i64, (.var p22.snd.fst, (.imm 1, ()))⟩ fun p27 =>
               .let_ ⟨.mul i64, (.var p27.fst, (.imm 4, ()))⟩ fun p28 =>
               .let_ ⟨.add i64, (.var scrPtr, (.var p28.fst, ()))⟩ fun p29 =>
               .load i32 (.var p29.fst) fun ld =>
               .group (fun _Js => .cons (fun (p30 : Tup V [i32]) =>
                 .group (fun _Js => .cons (fun (p31 : Tup V [i32]) =>
                   .group (fun _Js => .cons (fun (p : Tup V [i64]) =>
                     .let_ ⟨.add i64, (.var p22.snd.fst, (.imm 2, ()))⟩ fun p32 =>
                     .let_ ⟨.zext 32 64, (.var p31.fst, ())⟩ fun p33 =>
                     .let_ ⟨.add i64, (.var p32.fst, (.var p33.fst, ()))⟩ fun p34 =>
                     .jump Js11.fst (.var p.fst, (.var p34.fst, ())))
                   .nil) fun Js =>
                   .let_ ⟨.and i32, (.var ld, (.imm 67108864, ()))⟩ fun p32 =>
                   .let_ ⟨.cmp .eq i32 .bool rfl, (.var p32.fst, (.imm 0, ()))⟩ fun p33 =>
                   .jnz (.var p33.fst)
                     (.let_ ⟨.add i64, (.var p22.fst, (.imm 1, ()))⟩ fun p34 =>
                      .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
                        "kissat_congruence_eval_gate"
                        (.var hp, (.var p22.snd.fst, (.var htOffBv, (.var htSz,
                          (.var ep, (.var ctrlOff, ()))))))
                        fun p =>
                      .let_ ⟨.and i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
                      .let_ ⟨.cmp .ne i64 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
                      .jnz (.var p.fst)
                        (.ret (.imm 20, ()))
                        (.jump Js.fst (.var p34.fst, ())))
                     (.jump Js.fst (.var p22.fst, ())))
                 .nil) fun Js =>
                 .let_ ⟨.and i32, (.var ld, (.imm 134217728, ()))⟩ fun p =>
                 .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
                 .jnz (.var p.fst)
                   (.jump Js.fst (.imm 3, ()))
                   (.jump Js.fst (.var p30.fst, ())))
               .nil) fun Js =>
               .let_ ⟨.lshr i32, (.var ld, (.imm 28, ()))⟩ fun p =>
               .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
               .jnz (.var p.fst)
                 (.let_ ⟨.and i32, (.var ld, (.imm 67108863, ()))⟩ fun p =>
                  .jump Js.fst (.var p.fst, ()))
                 (.let_ ⟨.and i32, (.var ld, (.imm 255, ()))⟩ fun p =>
                  .jump Js.fst (.var p.fst, ())))
              (kExit p22))
           (kExit p22))
        (kExit p22))
    .nil) fun Js =>
  .jump Js.fst (.var tkIn, (.imm 0, ()))

private theorem wi_coreState_set_scr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {scr' : List (BitVec 32)}
    (hc : CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs)
    (hlen : scr'.length = h.scratch_cap.toNat) :
    CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 (vs.set .scratch_buf scr') := by
  have h1 := wl_mrg_coreState_set_scr_res (rs' := h.res_sz) hc hlen
  rwa [wl_set_res_sz_self h] at h1

/-- Shared `eval_gate` call + UNSAT-bit dispatch helper for `rehashLoop` & `bktEval`. -/
private theorem wi_eval_gate_call (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_n g_len g_n : Nat}
    {h0 hb : FullHdr} {vs0 vsb : ArrVals}
    {hp tk dt gBv htSzBv ctrl_off : BitVec 64} {ep : BitVec 32}
    {mb : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kCont : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hgv : gBv.toNat = g_n) (hht_o_eq : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hszv : htSzBv.toNat = ht_sz_n)
    (hht_pos : 0 < ht_sz_n) (hht_ub : ht_sz_n < 2 ^ 30) (hg_lt : g_n < g_len)
    (hht_ge : g_len ≤ ht_off) (hht_hi : ht_off + ht_sz_n ≤ hb.scratch_cap.toNat)
    (hg_in : CongGateInSeq vsb.scratch_buf g_len g_n 0)
    (hmode : let mode := vsb.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
      let dst := vsb.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
      mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
        dst.toNat < 2 * hb.cur_vars.toNat ∧ LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat)
    (hbb : WiBaseState F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz_n hp h0 hb vs0 vsb R mb)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkCont : ∀ (er : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.cur_vars = hb.cur_vars →
      vs'.scratch_buf[ctrl_off.toNat + 4]? = vsb.scratch_buf[ctrl_off.toNat + 4]? →
      vs'.scratch_buf[ctrl_off.toNat + 8]? = vsb.scratch_buf[ctrl_off.toNat + 8]? →
      vs'.scratch_buf[ctrl_off.toNat + 10]? = vsb.scratch_buf[ctrl_off.toNat + 10]? →
      vs'.scratch_buf[ctrl_off.toNat + 11]? = vsb.scratch_buf[ctrl_off.toNat + 11]? →
      (∀ idx < g_len,
        (idx < g_n ∨ g_n + 2 + congGateStride (vsb.scratch_buf[g_n + 1]?.getD 0#32) ≤ idx) →
        vs'.scratch_buf[idx]? = vsb.scratch_buf[idx]?) →
      congGateStride (vs'.scratch_buf[g_n + 1]?.getD 0#32) =
        congGateStride (vsb.scratch_buf[g_n + 1]?.getD 0#32) →
      (∀ idx < hb.scratch_cap.toNat, idx < ht_off →
        (idx < g_n ∨ g_n + 2 + congGateStride (vsb.scratch_buf[g_n + 1]?.getD 0#32) ≤ idx) →
        idx ≠ ctrl_off.toNat + 5 → ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
        ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords hb.cur_vars.toNat) →
        vs'.scratch_buf[idx]? = vsb.scratch_buf[idx]?) →
      WiBaseState F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off
        ht_sz_n hp h0 h' vs0 vs' R m' →
      wp Γ Q X (kCont (tk + dt, ()) (er, ())) m') :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var tk, (.imm dt, ()))⟩ fun ptk =>
       .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
         "kissat_congruence_eval_gate"
         (.var hp, (.var gBv, (.var (BitVec.ofNat 64 ht_off), (.var htSzBv,
           (.var ep, (.var ctrl_off, ()))))))
         fun p =>
       .let_ ⟨.and i64, (.var p.fst, (.imm 2, ()))⟩ fun p2 =>
       .let_ ⟨.cmp .ne i64 .bool rfl, (.var p2.fst, (.imm 0, ()))⟩ fun p3 =>
       .jnz (.var p3.fst) (.ret (.imm 20, ())) (kCont ptk p)) mb := by
  have hcb := hbb.1; have hclrb := hbb.2.1; have hseqb := hbb.2.2.1
  have hlayb := hbb.2.2.2.1; have hhtb := hbb.2.2.2.2.1; have hmb := hbb.2.2.2.2.2
  have hgat := congGateSeqOk_at_of_inSeq hseqb hg_in
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEval
  refine ⟨congAndArityMax, F0, F_cur, hb, vsb, vsb.scratch_buf, g_len, occ_bkt, bkt_off,
    tail_off, inq_off, q_off, R, Nat.le_refl _, hcb.arr_lens, hcb.core, hclrb, hcb.repr_inv,
    hszv.symm ▸ hht_pos, hszv.symm ▸ hht_ub, hgv.symm ▸ hg_lt, hht_o_eq.symm ▸ hht_ge,
    hht_o_eq.symm ▸ hszv.symm ▸ hht_hi, fun _ _ => rfl, hgv.symm ▸ hgat, hseqb, hgv.symm ▸ hg_in,
    hht_o_eq.symm ▸ hszv.symm ▸ hhtb, hht_o_eq.symm ▸ hszv.symm ▸ hlayb, hmode, hmb, ?_⟩
  intro er h' vs' m' hcfg' har' hdc' hclr' hcv' hfu' hal' htl' hmcl' hexl' hdell' hd'
    haref' hrep' stride0 hpre' hseq' hstr' _ hht' hlay' hfr_all hunsat hgu' hm'
  have hfc4 := hfr_all.1; have hfc8 := hfr_all.2.1
  have hfm10 := hfr_all.2.2.2.1; have hfm11 := hfr_all.2.2.2.2.1; have hfr' := hfr_all.2.2.2.2.2
  rw [hht_o_eq, hszv] at hht' hlay'; rw [hht_o_eq] at hfr'
  have hcc' : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' :=
    ⟨har', hdc', hcb.hdr.trans ⟨hcfg', hcv', hfu', hal', htl', hmcl', hexl', hdell', hd'⟩,
      haref'.trans hcb.arena_refs, hrep', hgu'.trans hcb.glue_used23_eq⟩
  refine ⟨fun h2 => hUnsatRet h' vs' m' hcc' hclr' (hunsat (of_decide_eq_true h2)) hm',
    fun _ => hkCont er h' vs' m' hcv' hfc4 hfc8 hfm10 hfm11
      (fun idx hi hdis => hpre' idx hi (by dsimp only [stride0]; rw [hgv]; exact hdis))
      (by dsimp only [stride0] at hstr'; rwa [hgv] at hstr')
      (fun idx hi1 hi2 hdis h5 hq hinq =>
        hfr' idx hi1 hi2 (by dsimp only [stride0]; rw [hgv]; exact hdis) h5 hq hinq)
      ⟨hcc', hclr', hseq', hlay', hht', hm'⟩⟩

private def WiRehashStepInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (hp tlim tk_in : BitVec 64) (h0 ha : FullHdr) (vs0 vsa : ArrVals)
    (R : Mem 64 → Prop) (tk : BitVec 64) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64) : Prop :=
  tk_in.toNat ≤ tk.toNat ∧ tk.toNat ≤ tlim.toNat ∧
  (tk = tk_in → hb.trail_end = ha.trail_end ∧
    vsb.scratch_buf[ctrl_off + 5]? = vsa.scratch_buf[ctrl_off + 5]?) ∧
  vsb.scratch_buf[ctrl_off + 4]? = vsa.scratch_buf[ctrl_off + 4]? ∧
  vsb.scratch_buf[ctrl_off + 8]? = vsa.scratch_buf[ctrl_off + 8]? ∧
  vsb.scratch_buf[ctrl_off + 10]? = some 4294967294#32 ∧
  vsb.scratch_buf[ctrl_off + 11]? = some 0#32 ∧
  (hb.inconsistent = 0#64 →
    CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off vsb.scratch_buf) ∧
  WiBaseState F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
    hp h0 hb vs0 vsb R mb

/-- WP lemma for `wl_mrg_rehashLoopExpr`. -/
private theorem wl_mrg_rehashLoop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp g_len ctrl_off tlim ht_sz tk_in : BitVec 64} {ep : BitVec 32}
    {ma : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kExit : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (_hg_pos : 0 < g_len.toNat) (hg_le : g_len.toNat ≤ ctrl_off.toNat)
    (hht_pos : 0 < ht_sz.toNat) (hht_ub : ht_sz.toNat < 2 ^ 30)
    (hht_ge : g_len.toNat ≤ ht_off) (hht_hi : ht_off + ht_sz.toNat ≤ h0.scratch_cap.toNat)
    (_hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_ub : tlim.toNat ≤ 2 ^ 63 - 1) (htk_ub : tk_in.toNat ≤ tlim.toNat)
    (hm10 : vsa.scratch_buf[ctrl_off.toNat + 10]? = some 4294967294#32)
    (hm11 : vsa.scratch_buf[ctrl_off.toNat + 11]? = some 0#32)
    (hba : WiBaseState F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz.toNat hp h0 ha vs0 vsa R ma)
    (hocca : ha.inconsistent = 0#64 →
      CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsa.scratch_buf)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkExit : ∀ (p22 : Tup Val [i64, i64]) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      WiRehashStepInv F0 F_cur g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
        q_off ht_off ht_sz.toNat hp tlim tk_in h0 ha vs0 vsa R p22.fst hb vsb mb →
      wp Γ Q X (kExit p22) mb) :
    wp Γ Q X (wl_mrg_rehashLoopExpr hp h0.scratch_buf g_len tlim
      (BitVec.ofNat 64 ht_off) ht_sz ep ctrl_off tk_in kExit) ma := by
  unfold wl_mrg_rehashLoopExpr
  refine wp_loop_inv
    (fun p22 mb => ∃ hb vsb, p22.2.1.toNat ≤ g_len.toNat ∧
      (p22.2.1.toNat < g_len.toNat → CongGateInSeq vsb.scratch_buf g_len.toNat p22.2.1.toNat 0) ∧
      WiRehashStepInv F0 F_cur g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
        q_off ht_off ht_sz.toNat hp tlim tk_in h0 ha vs0 vsa R p22.1 hb vsb mb)
    (fun p22 _ => g_len.toNat - p22.2.1.toNat)
    (fun _ hJ => hJ (tk_in, 0#64, ()) ma
      ⟨ha, vsa, Nat.zero_le _, fun hlt => .here hlt, Nat.le_refl _, htk_ub, fun _ => ⟨rfl, rfl⟩,
        rfl, rfl, hm10, hm11, hocca, hba⟩)
    ?_
  intro J p22 mb h hstep
  refine h.elim fun hb h => h.elim fun vsb h => ?_
  let tk := p22.1; let g := p22.2.1
  have hin_b := h.2.1; have hinv := h.2.2
  have htk_lo := hinv.1; have htk_hi := hinv.2.1; have htk_eq := hinv.2.2.1
  have hc4 := hinv.2.2.2.1; have hc8 := hinv.2.2.2.2.1
  have hm10b := hinv.2.2.2.2.2.1; have hm11b := hinv.2.2.2.2.2.2.1
  have hoccb := hinv.2.2.2.2.2.2.2.1; have hbb := hinv.2.2.2.2.2.2.2.2
  have hcb := hbb.1; have hclrb := hbb.2.1; have hseqb := hbb.2.2.1
  have hlayb := hbb.2.2.2.1; have hhtb := hbb.2.2.2.2.1; have hmb := hbb.2.2.2.2.2
  have hexit : wp Γ Q X (kExit p22) mb := hkExit p22 hb vsb mb hinv
  refine ⟨fun hg_lt => ⟨hb.inconsistent,
    wi_loadVal_hdr (wi_d rfl) (FullHdr.slice_inconsistent hb) hmb,
    ⟨fun hinc0 => ⟨fun htk_lt => ?_, fun _ => hexit⟩, fun _ => hexit⟩⟩, fun _ => hexit⟩
  have hg_lt : g.toNat < g_len.toNat := of_decide_eq_true hg_lt
  have hinc0 : hb.inconsistent = 0#64 := of_decide_eq_true hinc0
  have htk_lt : tk.toNat < tlim.toNat := of_decide_eq_true htk_lt
  have hin_g := hin_b hg_lt
  have hgat_c := congGateSeqOk_at_of_inSeq hseqb hin_g
  refine (wi_gat_mw hgat_c).elim fun mw hmw_a => ?_
  have hmw := hmw_a.1; have hsp_end := hmw_a.2.1
  have hscr_ptr : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hcb.hdr.1).symm
  have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
  have hsc_lt : hb.scratch_cap.toNat < dimacsBound := hcb.core.caps.scratch_cap_lt
  have hld_get : vsb.scratch_buf[g.toNat + 1]?.getD 0#32 = mw := by rw [hmw]; rfl
  refine ⟨mw, wi_load_scr_some (wi_addr_add64 h0.scratch_buf g 1#64) hmw
    (wi_carve_scr_at hscr_ptr hmb), ?_⟩
  refine wp_join_same (fun p30 => p30.1.toNat = congGateArity mw) ?_
    (fun _ hJ30 => ⟨fun ht3 => hJ30 _ (congGateArity_of_eq3 (of_decide_eq_true ht3)).symm,
      fun hnt3 => hJ30 _ (congGateArity_of_ne3 (of_decide_eq_false hnt3)).symm⟩)
  intro _ p30 har32
  refine wp_join_same (fun p31 => p31.1.toNat = congGateStride mw) ?_
    (fun _ hJ31 => ⟨fun hf => hJ31 _ (congGateStride_of_flag (of_decide_eq_true hf)).symm,
      fun hnf => hJ31 _ (by
        have h0 : (mw &&& 134217728#32) = 0#32 := Decidable.of_not_not (of_decide_eq_false hnf)
        change p30.1.toNat = congGateStride mw
        rw [congGateStride_eq_arity h0, ← har32])⟩)
  intro _ p31 hst32
  refine wp_join_group
    (fun p m' => ∃ hc vc,
      WiRehashStepInv F0 F_cur g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
        q_off ht_off ht_sz.toNat hp tlim tk_in h0 ha vs0 vsa R p.1 hc vc m' ∧
      CongGateInSeq vc.scratch_buf g_len.toNat g.toNat 0 ∧
      congGateStride (vc.scratch_buf[g.toNat + 1]?.getD 0#32) = congGateStride mw)
    ?_ ?_
  · intro _ p m' hp
    refine hp.elim fun hc hp => hp.elim fun vc hp => ?_
    have hinv_c := hp.1; have hingc := hp.2.1; have hstrc := hp.2.2
    have hgl_lt64 : g_len.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hg_le (Nat.le_of_lt _hctrl_lt))
        (hscap_eq.symm ▸ hsc_lt)) (wi_d rfl)
    have hgn : (g + 2#64 + p31.1.setWidth 64).toNat = g.toNat + 2 + congGateStride mw := by
      rw [wi_bv64_add2_zext (by rw [hst32]; exact Nat.lt_of_le_of_lt hsp_end hgl_lt64), hst32]
    refine hstep (p.1, g + 2#64 + p31.1.setWidth 64, ()) m' ?_ ?_
    · rw [hgn]
      exact wi_sub_lt_sub
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (wi_d rfl : 0 < 2)) (Nat.le_add_right _ _))
        hsp_end
    · refine ⟨hc, vc, hgn ▸ hsp_end, fun hlt => ?_, hinv_c⟩
      have hnxt := congGateInSeq_step_next hingc (by rw [hstrc, ← hgn]; exact hlt)
      rwa [hstrc, ← hgn] at hnxt
  · intro _ hJp
    refine ⟨fun _ => ?_, fun _ => hJp (tk, ()) mb ⟨hb, vsb, hinv, hin_g, by rw [hld_get]⟩⟩
    have htk1 : (tk + 1#64).toNat = tk.toNat + 1 := wi_bv64_add1_tlim htk_lt htlim_ub
    have hht_o_eq : (BitVec.ofNat 64 ht_off).toNat = ht_off :=
      Common.bv64_ofNat_toNat
        (Nat.lt_trans (Nat.lt_of_le_of_lt (wi_le_of_add_le hht_hi)
          (hscap_eq.symm ▸ hsc_lt)) (wi_d rfl))
    refine wi_eval_gate_call Γ hEval rfl hht_o_eq rfl hht_pos hht_ub hg_lt hht_ge
      (hscap_eq ▸ hht_hi) hin_g (fun hm_ne => by rw [hm10b] at hm_ne; exact absurd rfl hm_ne.2.1)
      hbb hUnsatRet ?_
    intro _ h' vs' m' _ hfc4 hfc8 hfm10 hfm11 hpre' hstr' hfr' hbb'
    have htk_ne : tk + 1#64 ≠ tk_in := fun heq =>
      Nat.ne_of_gt (Nat.lt_of_le_of_lt htk_lo (Nat.lt_succ_self _))
        (htk1.symm.trans (congrArg BitVec.toNat heq))
    refine hJp (tk + 1#64, ()) m' ⟨h', vs', ⟨htk1.symm ▸ Nat.le_trans htk_lo (Nat.le_succ _),
      htk1.symm ▸ Nat.succ_le_of_lt htk_lt, fun h0eq => absurd h0eq htk_ne,
      hfc4.trans hc4, hfc8.trans hc8, hfm10.trans hm10b, hfm11.trans hm11b,
      fun _ => congOccListsOk_of_ev_frame (hoccb hinc0) hlayb hseqb hin_g hpre' hstr' hfr',
      hbb'⟩, congGateInSeq_replace_gate hseqb hin_g hpre' hstr' hin_g, ?_⟩
    rw [hstr']; exact congrArg congGateStride hld_get

/-! ## 2. Post-Flip Grow/Rehash Check (`wl_mrg_postFlipRehashExpr` / `_wp`) -/

/-- QBE IR subexpression for the post-flip grow-50 / rehash-75 phase (`G08`..`G17`) inside
`kissat_congruence_worklist_merge_body`. -/
@[expose] public noncomputable def wl_mrg_postFlipRehashExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr gLen ctrlOff tlim htOffBv htSzIn tkIn rcntIn : V i64) (ep : V i32)
    (kDone : Tup V [i64, i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (fun _Js6 =>
    .cons (fun (p8 : Tup V [.bool]) =>
      .group (fun _Js7 =>
        .cons (fun (p9 : Tup V [.bool]) =>
          .group (fun _Js8 =>
            .cons (fun (p10 : Tup V [i64, i64, i64]) => kDone p10) .nil) fun JsG10 =>
          .group (fun _Js8 =>
            .cons (fun (_p10 : Tup V []) =>
              .let_ ⟨.cmp .ult i64 .bool rfl, (.var tkIn, (.var tlim, ()))⟩ fun p11 =>
              .jnz (.var p11.fst)
                (.group (fun _Js9 =>
                  .cons (fun (p12 : Tup V [i64, i64]) =>
                    .group (fun Js10 =>
                      .cons (fun (p13 : Tup V [i64]) =>
                        .let_ ⟨.cmp .ult i64 .bool rfl,
                          (.var p13.fst, (.var p12.fst, ()))⟩ fun p14 =>
                        .jnz (.var p14.fst)
                          (.let_ ⟨.add i64, (.var htOffBv, (.var p13.fst, ()))⟩ fun p =>
                           .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                           .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                           .store (t := i32) (.imm 4294967295) (.var p.fst)
                             (.let_ ⟨.add i64, (.var p13.fst, (.imm 1, ()))⟩ fun p =>
                              .jump Js10.fst (.var p.fst, ())))
                          (.let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p15 =>
                           .store (t := i64) (.imm 0) (.var p15.fst)
                             (.let_ ⟨.add i64, (.var ctrlOff, (.imm 10, ()))⟩ fun p16 =>
                              .let_ ⟨.mul i64, (.var p16.fst, (.imm 4, ()))⟩ fun p17 =>
                              .let_ ⟨.add i64, (.var scrPtr, (.var p17.fst, ()))⟩ fun p18 =>
                              .store (t := i32) (.imm 4294967294) (.var p18.fst)
                                (.let_ ⟨.add i64, (.var ctrlOff, (.imm 11, ()))⟩ fun p19 =>
                                 .let_ ⟨.mul i64, (.var p19.fst, (.imm 4, ()))⟩ fun p20 =>
                                 .let_ ⟨.add i64, (.var scrPtr, (.var p20.fst, ()))⟩ fun p21 =>
                                 .store (t := i32) (.imm 0) (.var p21.fst)
                                   (wl_mrg_rehashLoopExpr hp scrPtr gLen tlim htOffBv
                                     p12.fst ep ctrlOff tkIn
                                     (fun p22 => .jump JsG10.fst
                                       (.var p12.fst, (.var p22.fst, (.var p12.snd.fst, ())))))))))
                      .nil) fun Js =>
                    .jump Js.fst (.imm 0, ()))
                  .nil) fun Js =>
                .jnz (.var p8.fst)
                  (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p12 =>
                   .let_ ⟨.shl i64, (.var htSzIn, (.var p12.fst, ()))⟩ fun p13 =>
                   .let_ ⟨.add i64, (.var ctrlOff, (.imm 7, ()))⟩ fun p14 =>
                   .let_ ⟨.mul i64, (.var p14.fst, (.imm 4, ()))⟩ fun p15 =>
                   .let_ ⟨.add i64, (.var scrPtr, (.var p15.fst, ()))⟩ fun p16 =>
                   .let_ ⟨.trunc 64 32, (.var p13.fst, ())⟩ fun p17 =>
                   .store (.var p17.fst) (.var p16.fst)
                     (.jump Js.fst (.var p13.fst, (.var rcntIn, ()))))
                  (.let_ ⟨.add i64, (.var rcntIn, (.imm 1, ()))⟩ fun p12 =>
                   .jump Js.fst (.var htSzIn, (.var p12.fst, ()))))
                (.jump JsG10.fst (.var htSzIn, (.var tkIn, (.var rcntIn, ())))))
            .nil) fun Js8 =>
          .jnz (.var p8.fst)
            (.jump Js8.fst ())
            (.jnz (.var p9.fst)
              (.jump Js8.fst ())
              (.jump JsG10.fst (.var htSzIn, (.var tkIn, (.var rcntIn, ()))))))
        .nil) fun Js =>
      .jnz (.var p8.fst)
        (.jump Js.fst (.imm false, ()))
        (.let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p9 =>
         .load i64 (.var p9.fst) fun ld =>
         .let_ ⟨.mul i64, (.var ld, (.imm 4, ()))⟩ fun p10 =>
         .let_ ⟨.mul i64, (.var htSzIn, (.imm 3, ()))⟩ fun p11 =>
         .let_ ⟨.cmp .uge i64 .bool rfl, (.var p10.fst, (.var p11.fst, ()))⟩ fun p12 =>
         .jnz (.var p12.fst)
           (.let_ ⟨.cmp .ult i64 .bool rfl, (.var rcntIn, (.imm 4, ()))⟩ fun p =>
            .jnz (.var p.fst) (.jump Js.fst (.imm true, ())) (.jump Js.fst (.imm false, ())))
           (.jump Js.fst (.imm false, ()))))
    .nil) fun Js =>
  .let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p8 =>
  .load i64 (.var p8.fst) fun ld =>
  .let_ ⟨.mul i64, (.var ld, (.imm 2, ()))⟩ fun p9 =>
  .let_ ⟨.cmp .uge i64 .bool rfl, (.var p9.fst, (.var htSzIn, ()))⟩ fun p10 =>
  .jnz (.var p10.fst)
    (.let_ ⟨.cmp .ult i64 .bool rfl, (.var htSzIn, (.imm 8388608, ()))⟩ fun p11 =>
     .jnz (.var p11.fst)
       (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p12 =>
        .let_ ⟨.shl i64, (.var htSzIn, (.var p12.fst, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var htOffBv, (.var p.fst, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var hp, (.imm 928, ()))⟩ fun p13 =>
        .load i64 (.var p13.fst) fun ld =>
        .let_ ⟨.cmp .ule i64 .bool rfl, (.var p.fst, (.var ld, ()))⟩ fun p =>
        .jnz (.var p.fst) (.jump Js.fst (.imm true, ())) (.jump Js.fst (.imm false, ())))
       (.jump Js.fst (.imm false, ())))
    (.jump Js.fst (.imm false, ()))

private def WiPostFlipDone (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off : Nat)
    (hp tlim tk_in : BitVec 64) (h0 ha : FullHdr) (vs0 vsa : ArrVals)
    (R : Mem 64 → Prop) (p10 : Tup Val [i64, i64, i64]) (mb : Mem 64) : Prop :=
  ∃ hb vsb, 0 < p10.fst.toNat ∧ p10.fst.toNat < 2 ^ 30 ∧
    ht_off + p10.fst.toNat ≤ h0.scratch_cap.toNat ∧
    tk_in.toNat ≤ p10.snd.fst.toNat ∧ p10.snd.fst.toNat ≤ tlim.toNat + 1 ∧
    (p10.snd.fst = tk_in → hb.trail_end = ha.trail_end ∧
      vsb.scratch_buf[ctrl_off + 5]? = vsa.scratch_buf[ctrl_off + 5]?) ∧
    vsb.scratch_buf[ctrl_off + 4]? = vsa.scratch_buf[ctrl_off + 4]? ∧
    vsb.scratch_buf[ctrl_off + 8]? = vsa.scratch_buf[ctrl_off + 8]? ∧
    (hb.inconsistent = 0#64 ∧ p10.snd.fst.toNat < tlim.toNat →
      CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off vsb.scratch_buf) ∧
    WiBaseState F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off p10.fst.toNat
      hp h0 hb vs0 vsb R mb

/-- WP lemma for `wl_mrg_postFlipRehashExpr`. -/
public theorem wl_mrg_postFlipRehash_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp g_len ctrl_off tlim ht_sz_in tk_in rcnt_in : BitVec 64} {ep : BitVec 32}
    {ma : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kDone : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (_hg_pos : 0 < g_len.toNat) (hg_le : g_len.toNat ≤ ctrl_off.toNat)
    (hht_pos : 0 < ht_sz_in.toNat) (hht_ub : ht_sz_in.toNat < 2 ^ 30)
    (hht_ge : g_len.toNat ≤ ht_off) (hht_hi : ht_off + ht_sz_in.toNat ≤ h0.scratch_cap.toNat)
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_ub : tlim.toNat ≤ 2 ^ 63 - 1) (htk_ub : tk_in.toNat ≤ tlim.toNat + 1)
    (hca : CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0 vsa)
    (hclra : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hseqa : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf g_len.toNat 0)
    (hlaya : CongCtrlLayout ha vsa.scratch_buf g_len.toNat ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_in.toNat)
    (hhta : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      vsa.scratch_buf g_len.toNat ht_off ht_sz_in.toNat)
    (hocca : ha.inconsistent = 0#64 ∧ tk_in.toNat < tlim.toNat →
      CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsa.scratch_buf)
    (hma : EvHeap ha hp vsa R ma)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkDone : ∀ (p10 : Tup Val [i64, i64, i64]) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      0 < p10.fst.toNat → p10.fst.toNat < 2 ^ 30 →
      ht_off + p10.fst.toNat ≤ h0.scratch_cap.toNat →
      tk_in.toNat ≤ p10.snd.fst.toNat → p10.snd.fst.toNat ≤ tlim.toNat + 1 →
      (p10.snd.fst = tk_in →
        hb.trail_end = ha.trail_end ∧
        vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) →
      vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? →
      vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? →
      CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len.toNat 0 →
      CongCtrlLayout hb vsb.scratch_buf g_len.toNat ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off p10.fst.toNat →
      CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
        vsb.scratch_buf g_len.toNat ht_off p10.fst.toNat →
      (hb.inconsistent = 0#64 ∧ p10.snd.fst.toNat < tlim.toNat →
        CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
          vsb.scratch_buf) →
      EvHeap hb hp vsb R mb → wp Γ Q X (kDone p10) mb) :
    wp Γ Q X (wl_mrg_postFlipRehashExpr hp h0.scratch_buf g_len ctrl_off tlim
      (BitVec.ofNat 64 ht_off) ht_sz_in tk_in rcnt_in ep kDone) ma := by
  have hscr_ptr : h0.scratch_buf = ha.scratch_buf := (wl_scr_congr hca.hdr.1).symm
  have hscap_eq : h0.scratch_cap = ha.scratch_cap := (wl_scap_congr hca.hdr.1).symm
  have hsc_lt : ha.scratch_cap.toNat < dimacsBound := hca.core.caps.scratch_cap_lt
  have hscr_len : vsa.scratch_buf.length = ha.scratch_cap.toNat := wi_scr_len hca
  have hctrl_a := wl_ctrl_eqs hsc_lt hscr_len hlaya
  have hho_lt : ht_off < 2 ^ 30 :=
    Nat.lt_of_le_of_lt (wi_le_of_add_le (hscap_eq ▸ hht_hi)) (wi_dimacs_lt30 hsc_lt)
  unfold wl_mrg_postFlipRehashExpr
  refine wp_join_same
    (fun (p8 : Tup Val [.bool]) => p8.fst = true → ht_sz_in.toNat < 8388608 ∧
      ht_off + (ht_sz_in <<< 1#64).toNat ≤ ha.scratch_cap.toNat)
    ?_ ?_
  · intro _ p8 hp8
    refine wp_join_same_uncond ?_
      (fun _ hJ7 => ⟨fun _ => hJ7 (false, ()),
        fun _ => ⟨ha.res_sz, wi_loadVal_hdr (wi_d rfl) (FullHdr.slice_res_sz ha) hma,
          ⟨fun _ => ⟨fun _ => hJ7 (true, ()), fun _ => hJ7 (false, ())⟩,
           fun _ => hJ7 (false, ())⟩⟩⟩)
    intro _ _p9
    refine wp_join_group
      (WiPostFlipDone F0 F_cur g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
        q_off ht_off hp tlim tk_in h0 ha vs0 vsa R)
      (fun _ p10 mb h => h.elim fun hb h => h.elim fun vsb h =>
        let t := h.2.2.2.2.2.2.2.2.2
        hkDone p10 hb vsb mb h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
          h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
          h.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2)
      ?_
    intro JsG10 hG10
    have hsk : JsG10 (ht_sz_in, tk_in, rcnt_in, ()) ma :=
      hG10 _ ma ⟨ha, vsa, hht_pos, hht_ub, hht_hi, Nat.le_refl _, htk_ub, fun _ => ⟨rfl, rfl⟩,
        rfl, rfl, hocca, hca, hclra, hseqa, hlaya, hhta, hma⟩
    refine wp_join0_same_unit ?_
      (fun _ hJ8 => ⟨fun _ => hJ8, fun _ => ⟨fun _ => hJ8, fun _ => hsk⟩⟩)
    intro _
    refine ⟨fun htk_lt => ?_, fun _ => hsk⟩
    have htk_lt : tk_in.toNat < tlim.toNat := of_decide_eq_true htk_lt
    refine wp_join_group
      (fun (p12 : Tup Val [i64, i64]) mb => ∃ vsb,
        0 < p12.fst.toNat ∧ p12.fst.toNat < 2 ^ 30 ∧
        ht_off + p12.fst.toNat ≤ ha.scratch_cap.toNat ∧
        vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
        vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]? ∧
        vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
        CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0 vsb ∧
        CongLitMarksClear ha.max_vars.toNat vsb.lit_mark ∧
        CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsb.scratch_buf g_len.toNat 0 ∧
        CongCtrlLayout ha vsb.scratch_buf g_len.toNat ctrl_off.toNat
          occ_bkt bkt_off tail_off inq_off q_off ht_off p12.fst.toNat ∧
        (ha.inconsistent = 0#64 →
          CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
            vsb.scratch_buf) ∧
        EvHeap ha hp vsb R mb)
      ?_ ?_
    · intro _ p12 mb h
      refine h.elim fun vsb h => ?_
      let ht_sz_n := p12.1; let rcnt_n := p12.2.1
      have hhtn_pos := h.1; have hhtn_ub := h.2.1; have hhtn_hi := h.2.2.1
      have hc4b := h.2.2.2.1; have hc5b := h.2.2.2.2.1; have hc8b := h.2.2.2.2.2.1
      have h6 := h.2.2.2.2.2.2
      have hcb := h6.1; have hclrb := h6.2.1; have hseqb := h6.2.2.1
      have hlayb := h6.2.2.2.1; have hoccb := h6.2.2.2.2.1; have hmb := h6.2.2.2.2.2
      refine wp_loop_inv
        (fun (p13 : Tup Val [i64]) mh => ∃ scrh,
          p13.fst.toNat ≤ ht_sz_n.toNat ∧ scrh.length = ha.scratch_cap.toNat ∧
          scrh[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
          scrh[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]? ∧
          scrh[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
          CongCtrlLayout ha scrh g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
            ht_off ht_sz_n.toNat ∧
          CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat scrh g_len.toNat 0 ∧
          (∀ k, k < p13.fst.toNat → scrh[ht_off + k]?.getD 4294967295#32 = 4294967295#32) ∧
          (ha.inconsistent = 0#64 →
            CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off scrh) ∧
          (Eq (ha.At hp) ⋆ array (t := i32) h0.scratch_buf scrh ⋆
            (ArrSet ha (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsb ⋆ R)) mh)
        (fun p13 _ => ht_sz_n.toNat - p13.fst.toNat)
        (fun _ hJ10 => hJ10 (0#64, ()) mb ⟨vsb.scratch_buf, Nat.zero_le _, wi_scr_len hcb,
          hc4b, hc5b, hc8b, hlayb, hseqb, fun _ hk => absurd hk (Nat.not_lt_zero _), hoccb,
          wi_carve_scr_at hscr_ptr hmb⟩)
        ?_
      intro _ p13 mh h hstep10
      refine h.elim fun scrh h => ?_
      let ih := p13.1
      have hih_le := h.1; have hlenh := h.2.1; have hc4h := h.2.2.1
      have hc5h := h.2.2.2.1; have hc8h := h.2.2.2.2.1
      have h5 := h.2.2.2.2.2
      have hlayh := h5.1; have hseqh := h5.2.1; have hzeroh := h5.2.2.1
      have hocch := h5.2.2.2.1; have hmh := h5.2.2.2.2
      have hhc_h := wi_lay_hhc hlayh
      refine ⟨fun hih_lt => ?_, fun hih_ge => ?_⟩
      · have hih_lt : ih.toNat < ht_sz_n.toNat := of_decide_eq_true hih_lt
        have hht_ih_lt : ht_off + ih.toNat < scrh.length := hlenh.symm ▸ wi_add_lt_le hih_lt hhc_h
        have hih1 : (ih + 1#64).toNat = ih.toNat + 1 :=
          Common.bv64_add1_toNat
            (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hih_lt) hhtn_ub) (wi_d rfl))
        refine wi_store_scr (wi_addr_ofNat_add64 h0.scratch_buf ht_off ih) hht_ih_lt hmh
          fun m' hm' => hstep10 (ih + 1#64, ()) m'
            (by rw [hih1]; exact wi_sub_lt_sub (Nat.lt_succ_self _) (Nat.succ_le_of_lt hih_lt)) ?_
        have hstep_c := wl_mrg_clear_step hlayh hlenh hseqh hzeroh hocch hih_lt
        have hne_c : ∀ {k}, decide (k < 12) = true →
            (scrh.set (ht_off + ih.toNat) 4294967295#32)[ctrl_off.toNat + k]? =
              scrh[ctrl_off.toNat + k]? := fun hk =>
          List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left (wi_d hk) ctrl_off.toNat)
            (Nat.le_trans (wi_lay_hch hlayh) (Nat.le_add_right _ _))))
        exact ⟨scrh.set (ht_off + ih.toNat) 4294967295#32, hih1.symm ▸ Nat.succ_le_of_lt hih_lt,
          hstep_c.1, (hne_c rfl).trans hc4h, (hne_c rfl).trans hc5h, (hne_c rfl).trans hc8h,
          hstep_c.2.1, hstep_c.2.2.1, hih1.symm ▸ hstep_c.2.2.2.1, hstep_c.2.2.2.2, hm'⟩
      · have hih_eq : ih.toNat = ht_sz_n.toNat :=
          Nat.le_antisymm hih_le (Nat.le_of_not_lt (of_decide_eq_false hih_ge))
        have hc12_h := wi_lay_hc12 hlayh
        have h10_lt : ctrl_off.toNat + 10 < scrh.length :=
          hlenh.symm ▸ wi_add_lt_le (wi_d rfl : 10 < 12) hc12_h
        have h11_lt :
            ctrl_off.toNat + 11 < (scrh.set (ctrl_off.toNat + 10) 4294967294#32).length :=
          by rw [List.length_set, hlenh]; exact wi_add_lt_le (wi_d rfl : 11 < 12) hc12_h
        refine wi_store_hdr_scr (wi_d rfl) (FullHdr.slice_res_sz ha)
          (FullHdr.set_res_sz_toBytes ha 0#64) hmh fun m1 hm1 =>
          wi_store_scr (wi_addr_add64 h0.scratch_buf ctrl_off 10#64) h10_lt hm1 fun m2 hm2 =>
          wi_store_scr (wi_addr_add64 h0.scratch_buf ctrl_off 11#64) h11_lt hm2 fun m3 hm3 => ?_
        let scr_m := (scrh.set (ctrl_off.toNat + 10) 4294967294#32).set (ctrl_off.toNat + 11) 0#32
        have hht_clr : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat scrh scrh g_len.toNat
            ht_off ht_sz_n.toNat := congHtInv_clear fun k hk => by
          have hzk := hzeroh k (hih_eq.symm ▸ hk)
          have hkl : ht_off + k < scrh.length := hlenh.symm ▸ wi_add_lt_le hk hhc_h
          rw [List.getElem?_eq_getElem hkl, Option.getD_some] at hzk
          rw [List.getElem?_eq_getElem hkl, hzk]
        have hm10_s := wl_mrg_set_mode_pres 10 (Or.inl rfl) hlayh hlenh hseqh hht_clr hocch
          (mval := 4294967294#32)
        have hm11_s := wl_mrg_set_mode_pres 11 (Or.inr rfl) hm10_s.2.1 hm10_s.1 hm10_s.2.2.1
          hm10_s.2.2.2.1 hm10_s.2.2.2.2 (mval := 0#32)
        have hsb_m : (vsb.set .scratch_buf scr_m).scratch_buf = scr_m :=
          ArrVals.get_set_self vsb .scratch_buf scr_m
        have hne_m : ∀ {k}, decide (k < 10) = true →
            (vsb.set .scratch_buf scr_m).scratch_buf[ctrl_off.toNat + k]? =
              scrh[ctrl_off.toNat + k]? := fun hk => by
          rw [hsb_m]; dsimp only [scr_m]
          rw [List.getElem?_set_ne (wi_add_ne_add (Nat.ne_of_gt (Nat.lt_trans (wi_d hk)
                (wi_d rfl : 10 < 11)))),
            List.getElem?_set_ne (wi_add_ne_add (Nat.ne_of_gt (wi_d hk)))]
        have hc4_m := (hne_m rfl).trans hc4h
        have hc5_m := (hne_m rfl).trans hc5h
        have hc8_m := (hne_m rfl).trans hc8h
        refine wl_mrg_rehashLoop_wp Γ hEval _hg_pos hg_le hhtn_pos hhtn_ub hht_ge
          (hscap_eq.symm ▸ hhtn_hi) hctrl_lt htlim_ub (Nat.le_of_lt htk_lt)
          (by rw [hsb_m]; dsimp only [scr_m]
              rw [List.getElem?_set_ne (wi_add_ne_add (wi_d rfl)), List.getElem?_set_self h10_lt])
          (by rw [hsb_m]; exact List.getElem?_set_self h11_lt)
          ⟨wl_mrg_coreState_set_scr_res (rs' := 0#64) hcb hm11_s.1,
           by rw [wi_lit_mark_set_scr]; exact hclrb,
           by rw [hsb_m]; exact hm11_s.2.2.1, by rw [hsb_m]; exact hm11_s.2.1,
           by rw [hsb_m]; exact hm11_s.2.2.2.1, wl_pack_set_scr (hscr_ptr ▸ hm3)⟩
          (by rw [hsb_m]; exact hm11_s.2.2.2.2) hUnsatRet ?_
        intro p22 hc_h vsc mc hr
        exact hG10 (ht_sz_n, p22.fst, rcnt_n, ()) mc
          ⟨hc_h, vsc, hhtn_pos, hhtn_ub, hscap_eq.symm ▸ hhtn_hi, hr.1,
            Nat.le_trans hr.2.1 (Nat.le_succ _),
            fun h => ⟨(hr.2.2.1 h).1, (hr.2.2.1 h).2.trans hc5_m⟩,
            hr.2.2.2.1.trans hc4_m, hr.2.2.2.2.1.trans hc8_m,
            fun h => hr.2.2.2.2.2.2.2.1 h.1, hr.2.2.2.2.2.2.2.2⟩
    · intro _ hJ9
      refine ⟨fun hp8_t => ?_, fun _ => hJ9 (ht_sz_in, rcnt_in + 1#64, ()) ma
        ⟨vsa, hht_pos, hht_ub, hscap_eq ▸ hht_hi, rfl, rfl, rfl, hca, hclra, hseqa, hlaya,
          fun hi => hocca ⟨hi, htk_lt⟩, hma⟩⟩
      have hctrl7_lt : ctrl_off.toNat + 7 < vsa.scratch_buf.length :=
        hscr_len.symm ▸ wi_add_lt_le (wi_d rfl : 7 < 12) (wi_lay_hc12 hlaya)
      refine wi_store_scr (wi_addr_add64 h0.scratch_buf ctrl_off 7#64) hctrl7_lt
        (wi_carve_scr_at hscr_ptr hma) fun m1 hm1 => ?_
      have hg := wl_do_grow_ctrl hlaya hscr_len (hp8 hp8_t)
      let scr_g := vsa.scratch_buf.set (ctrl_off.toNat + 7)
        (BitVec.setWidth 32 (ht_sz_in <<< 1#64))
      have hsb_g : (vsa.set .scratch_buf scr_g).scratch_buf = scr_g :=
        ArrVals.get_set_self vsa .scratch_buf scr_g
      have hne7 : ∀ {k}, decide (k ≠ 7) = true →
          (vsa.set .scratch_buf scr_g).scratch_buf[ctrl_off.toNat + k]? =
            vsa.scratch_buf[ctrl_off.toNat + k]? := fun hk => by
        rw [hsb_g]; exact List.getElem?_set_ne (wi_add_ne_add (Ne.symm (wi_d hk)))
      exact hJ9 (ht_sz_in <<< 1#64, rcnt_in, ()) m1
        ⟨vsa.set .scratch_buf scr_g, hg.1, hg.2.1, hg.2.2.1, hne7 rfl, hne7 rfl, hne7 rfl,
          wi_coreState_set_scr hca hg.2.2.2.1,
          by rw [wi_lit_mark_set_scr]; exact hclra,
          by rw [hsb_g]
             exact congGateSeqOk_frame_slice (fun idx _ hi => List.getElem?_set_ne (Nat.ne_of_gt
               (Nat.lt_of_lt_of_le hi (Nat.le_trans hg_le (Nat.le_add_right _ _))))) hseqa,
          hsb_g.symm ▸ hg.2.2.2.2,
          by rw [hsb_g]; exact fun hi => wl_mrg_grow_occ_pres hlaya (hocca ⟨hi, htk_lt⟩),
          wi_pack_scr_at hscr_ptr hm1⟩
  · intro _ hJ6
    refine ⟨ha.res_sz, wi_loadVal_hdr (wi_d rfl) (FullHdr.slice_res_sz ha) hma,
      ⟨fun _ => ⟨fun hsz_lt => ⟨ha.scratch_cap,
        wi_loadVal_hdr (wi_d rfl) (FullHdr.slice_scratch_cap ha) hma,
        ⟨fun hule => hJ6 (true, ()) fun _ => ⟨of_decide_eq_true hsz_lt, ?_⟩,
         fun _ => hJ6 (false, ()) fun h => False.elim (Bool.false_ne_true h)⟩⟩,
       fun _ => hJ6 (false, ()) fun h => False.elim (Bool.false_ne_true h)⟩,
       fun _ => hJ6 (false, ()) fun h => False.elim (Bool.false_ne_true h)⟩⟩
    have hsz_lt : ht_sz_in.toNat < 8388608 := of_decide_eq_true hsz_lt
    have hule : (BitVec.ofNat 64 ht_off + (ht_sz_in <<< (1 : Nat))).toNat ≤
        ha.scratch_cap.toNat := of_decide_eq_true hule
    have hsh := wl_bv64_shl1_lt (x := ht_sz_in) (Nat.lt_trans hsz_lt (wi_d rfl))
    have hsh_lt : (ht_sz_in <<< 1#64).toNat < 2 ^ 30 :=
      hsh.symm ▸ Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsz_lt (wi_d rfl)) (wi_d rfl)
    have hadd_eq : (BitVec.ofNat 64 ht_off + (ht_sz_in <<< (1 : Nat))).toNat =
        ht_off + (ht_sz_in <<< 1#64).toNat := by
      rw [Common.bv64_add_toNat (by
        rw [hctrl_a.2.1]; exact Nat.lt_trans (Nat.add_lt_add hho_lt hsh_lt) (wi_d rfl)),
        hctrl_a.2.1, Common.bv64_shl1_lt63_toNat (x := ht_sz_in) (Nat.lt_trans hsz_lt (wi_d rfl)),
        hsh]
    exact hadd_eq ▸ hule

/-! ## 3. Post-`eval_gate` Re-Watch Scan & Re-Append (`wl_mrg_reappendExpr` / `_wp`) -/

/-- QBE IR subexpression for re-watching and re-appending a gate node after `eval_gate` inside
`kissat_congruence_worklist_merge_body`'s bucket traversal loop. -/
@[expose] public noncomputable def wl_mrg_reappendExpr {V : Ty → Type} {L : List Ty → Type}
    (scrPtr _valPtr g64 bktOff64 tailOff64 : V i64) (occBkt32 nd32 r32 : V i32)
    (kDone : Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.add i64, (.var g64, (.imm 1, ()))⟩ fun p =>
  .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
  .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
  .load i32 (.var p.fst) fun ld =>
  .let_ ⟨.lshr i32, (.var ld, (.imm 28, ()))⟩ fun tg2 =>
  .group (fun _Js6 =>
    .cons (fun (p54 : Tup V [i32]) =>
      .group (fun _Js7 =>
        .cons (fun (p : Tup V [i32]) =>
          .group (fun _Js8 =>
            .cons (fun (p8 : Tup V [i32, .bool, i32]) =>
              .group (fun _Js9 =>
                .cons (fun (_p : Tup V []) => kDone) .nil) fun Js =>
              .jnz (.var p8.snd.fst)
                (.let_ ⟨.zext 32 64, (.var nd32, ())⟩ fun p =>
                 .let_ ⟨.add i64, (.var p.fst, (.imm 1, ()))⟩ fun p =>
                 .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                 .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                 .store (.var p8.fst) (.var p.fst)
                   (.let_ ⟨.sub i32, (.var occBkt32, (.imm 1, ()))⟩ fun p =>
                    .let_ ⟨.and i32, (.var p8.fst, (.var p.fst, ()))⟩ fun p =>
                    .let_ ⟨.zext 32 64, (.var nd32, ())⟩ fun p56 =>
                    .let_ ⟨.add i64, (.var p56.fst, (.imm 2, ()))⟩ fun p57 =>
                    .let_ ⟨.mul i64, (.var p57.fst, (.imm 4, ()))⟩ fun p58 =>
                    .let_ ⟨.add i64, (.var scrPtr, (.var p58.fst, ()))⟩ fun p59 =>
                    .store (t := i32) (.imm 4294967295) (.var p59.fst)
                      (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p60 =>
                       .let_ ⟨.add i64, (.var tailOff64, (.var p60.fst, ()))⟩ fun p61 =>
                       .let_ ⟨.mul i64, (.var p61.fst, (.imm 4, ()))⟩ fun p62 =>
                       .let_ ⟨.add i64, (.var scrPtr, (.var p62.fst, ()))⟩ fun p63 =>
                       .load i32 (.var p63.fst) fun ld =>
                       .group (fun _Js9 =>
                         .cons (fun (_p64 : Tup V []) =>
                           .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
                           .let_ ⟨.add i64, (.var tailOff64, (.var p.fst, ()))⟩ fun p =>
                           .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                           .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                           .store (.var nd32) (.var p.fst) (.jump Js.fst ()))
                         .nil) fun Js =>
                       .let_ ⟨.cmp .eq i32 .bool rfl,
                         (.var ld, (.imm 4294967295, ()))⟩ fun p64 =>
                       .jnz (.var p64.fst)
                         (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
                          .let_ ⟨.add i64, (.var bktOff64, (.var p.fst, ()))⟩ fun p =>
                          .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                          .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                          .store (.var nd32) (.var p.fst) (.jump Js.fst ()))
                         (.let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p =>
                          .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
                          .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                          .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                          .store (.var nd32) (.var p.fst) (.jump Js.fst ())))))
                (.jump Js.fst ()))
            .nil) fun Js =>
          .group (fun Js8 =>
            .cons (fun (p55 : Tup V [i32]) =>
              .let_ ⟨.cmp .ult i32 .bool rfl, (.var p55.fst, (.var p.fst, ()))⟩ fun p =>
              .jnz (.var p.fst)
                (.let_ ⟨.add i64, (.var g64, (.imm 2, ()))⟩ fun p =>
                 .let_ ⟨.zext 32 64, (.var p55.fst, ())⟩ fun p56 =>
                 .let_ ⟨.add i64, (.var p.fst, (.var p56.fst, ()))⟩ fun p =>
                 .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                 .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                 .load i32 (.var p.fst) fun ld =>
                 .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, (.imm 4294967295, ()))⟩ fun p =>
                 .jnz (.var p.fst)
                   (.jump Js.fst (.var p54.fst, (.imm false, (.var p55.fst, ()))))
                   (.let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, (.var p54.fst, ()))⟩ fun p =>
                    .jnz (.var p.fst)
                      (.jump Js.fst (.var p54.fst, (.imm true, (.var p55.fst, ()))))
                      (.group (fun _Jn =>
                         .cons (fun (_ : Tup V []) =>
                           .let_ ⟨.add i32, (.var p55.fst, (.imm 1, ()))⟩ fun p =>
                           .jump Js8.fst (.var p.fst, ())) .nil) fun Jn =>
                       .let_ ⟨.cmp .ne i32 .bool rfl, (.var tg2.fst, (.imm 1, ()))⟩ fun p =>
                       .jnz (.var p.fst)
                         (.let_ ⟨.xor i32, (.var p54.fst, (.imm 1, ()))⟩ fun p =>
                          .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, (.var p.fst, ()))⟩ fun p =>
                          .jnz (.var p.fst)
                            (.let_ ⟨.xor i32, (.var p54.fst, (.imm 1, ()))⟩ fun p =>
                             .jump Js.fst (.var p.fst, (.imm true, (.var p55.fst, ()))))
                            (.jump Jn.fst ()))
                         (.jump Jn.fst ()))))
                (.jump Js.fst (.var p54.fst, (.imm false, (.var p55.fst, ())))))
            .nil) fun Js =>
          .jump Js.fst (.imm 0, ()))
        .nil) fun Js =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var tg2.fst, (.imm 3, ()))⟩ fun p =>
      .jnz (.var p.fst)
        (.let_ ⟨.and i32, (.var ld, (.imm 67108863, ()))⟩ fun p =>
         .jump Js.fst (.var p.fst, ()))
        (.let_ ⟨.and i32, (.var ld, (.imm 255, ()))⟩ fun p =>
         .jump Js.fst (.var p.fst, ())))
    .nil) fun Js =>
  .let_ ⟨.cmp .eq i32 .bool rfl, (.var tg2.fst, (.imm 1, ()))⟩ fun p =>
  .jnz (.var p.fst)
    (.let_ ⟨.not i32, (.imm 1, ())⟩ fun p =>
     .let_ ⟨.and i32, (.var r32, (.var p.fst, ()))⟩ fun p =>
     .jump Js.fst (.var p.fst, ()))
    (.jump Js.fst (.var r32, ()))

private def WiBktNodePost (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (hp : BitVec 64) (h0 : FullHdr) (vs0 vsa : ArrVals) (nxt32 : BitVec 32)
    (rest : List Nat) (R : Mem 64 → Prop) (hc : FullHdr) (vs_j : ArrVals) (m_j : Mem 64) : Prop :=
  vs_j.scratch_buf[ctrl_off + 4]? = vsa.scratch_buf[ctrl_off + 4]? ∧
  vs_j.scratch_buf[ctrl_off + 8]? = vsa.scratch_buf[ctrl_off + 8]? ∧
  vs_j.scratch_buf[ctrl_off + 10]? = vsa.scratch_buf[ctrl_off + 10]? ∧
  vs_j.scratch_buf[ctrl_off + 11]? = vsa.scratch_buf[ctrl_off + 11]? ∧
  WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off vs_j.scratch_buf nxt32 rest ∧
  WiBaseState F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
    hp h0 hc vs0 vs_j R m_j

/-- WP lemma for `wl_mrg_reappendExpr`. -/
private theorem wl_mrg_reappend_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp ctrl_off g64 : BitVec 64} {nd32 nxt32 r32 : BitVec 32} {rest : List Nat}
    {ma : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kDone : Expr Val Cont [i64]}
    (hg_le : g_len ≤ ctrl_off.toNat) (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (hr_lt : r32.toNat < 2 * ha.cur_vars.toNat)
    (hg_in : CongGateInSeq vsa.scratch_buf g_len g64.toNat 0)
    (hba : WiBaseState F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz hp h0 ha vs0 vsa R ma)
    (hbkt : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      vsa.scratch_buf nd32 (nd32.toNat :: rest))
    (hnxt : nxt32 = vsa.scratch_buf[nd32.toNat + 2]?.getD 4294967295#32)
    (hkDone : ∀ (vsb : ArrVals) (mb : Mem 64),
      WiBktNodePost F0 F_cur g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz hp h0 vs0 vsa nxt32 rest R ha vsb mb → wp Γ Q X kDone mb) :
    wp Γ Q X (wl_mrg_reappendExpr h0.scratch_buf h0.values g64
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off)
      (BitVec.ofNat 32 occ_bkt) nd32 r32 kDone) ma := by
  have hca := hba.1; have hclra := hba.2.1; have hseqa := hba.2.2.1
  have hlaya := hba.2.2.2.1; have hhta := hba.2.2.2.2.1; have hma := hba.2.2.2.2.2
  have hscr_ptr : h0.scratch_buf = ha.scratch_buf := (wl_scr_congr hca.hdr.1).symm
  have hscap_eq : h0.scratch_cap = ha.scratch_cap := (wl_scap_congr hca.hdr.1).symm
  have hsc_lt : ha.scratch_cap.toNat < dimacsBound := hca.core.caps.scratch_cap_lt
  have hscr_len : vsa.scratch_buf.length = ha.scratch_cap.toNat := wi_scr_len hca
  refine (wi_gat_mw (congGateSeqOk_at_of_inSeq hseqa hg_in)).elim fun mw hmw_a => ?_
  have hmw := hmw_a.1; have hsp_end := hmw_a.2.1; have har_st := hmw_a.2.2
  have hu_off : CongOccNodeOff g_len occ_end nd32.toNat :=
    hbkt.2.2.2.2.1 nd32.toNat List.mem_cons_self
  have ho_le_ctrl : occ_end ≤ ctrl_off.toNat := hbkt.2.1
  have hctrl_cap : ctrl_off.toNat < ha.scratch_cap.toNat := hscap_eq ▸ hctrl_lt
  have hma_c := wi_carve_scr_at hscr_ptr hma
  unfold wl_mrg_reappendExpr
  refine ⟨mw, wi_load_scr_some (wi_addr_add64 h0.scratch_buf g64 1#64) hmw hma_c, ?_⟩
  refine wp_join_same (fun (p54 : Tup Val [i32]) => p54.fst.toNat < 2 * ha.cur_vars.toNat) ?_
    (fun _ hJ6 => ⟨fun _ => hJ6 _ (Common.bv32_and_not1_lt hr_lt), fun _ => hJ6 _ hr_lt⟩)
  intro _ p54 hnraw0_lt
  let nraw0 := p54.1
  refine wp_join_same (fun (p : Tup Val [i32]) => g64.toNat + 2 + p.fst.toNat ≤ g_len) ?_
    (fun _ hJ7 =>
      ⟨fun ht3 => hJ7 _ (by
          have h : mw >>> 28 = 3#32 := of_decide_eq_true ht3
          change g64.toNat + 2 + (mw &&& 67108863#32).toNat ≤ g_len
          rw [← congGateArity_of_eq3 h]
          exact Nat.le_trans (Nat.add_le_add_left har_st _) hsp_end),
       fun hnt3 => hJ7 _ (by
          have h : mw >>> 28 ≠ 3#32 := of_decide_eq_false hnt3
          change g64.toNat + 2 + (mw &&& 255#32).toNat ≤ g_len
          rw [← congGateArity_of_ne3 h]
          exact Nat.le_trans (Nat.add_le_add_left har_st _) hsp_end)⟩)
  intro _ par har_le
  let ar := par.1
  refine wp_join_same
    (fun (p8 : Tup Val [i32, .bool, i32]) => p8.fst.toNat < 2 * ha.cur_vars.toNat) ?_ ?_
  · intro _ p8 _hnraw_lt
    let nraw := p8.1
    refine wp_join0
      (fun mb => ∃ vsb, WiBktNodePost F0 F_cur g_len occ_end ctrl_off.toNat occ_bkt bkt_off
        tail_off inq_off q_off ht_off ht_sz hp h0 vs0 vsa nxt32 rest R ha vsb mb)
      (fun _ mb h => h.elim fun vsb hpost => hkDone vsb mb hpost) ?_
    intro _ hJ9
    refine ⟨fun _ => ?_, fun _ => hJ9 ma ⟨vsa, rfl, rfl, rfl, rfl,
      hnxt.symm ▸ wlMergeBktOk_step_skip hbkt, hca, hclra, hseqa, hlaya, hhta, hma⟩⟩
    have ho_cap : occ_end < ha.scratch_cap.toNat := Nat.lt_of_le_of_lt ho_le_ctrl hctrl_cap
    have hu2_lt : nd32.toNat + 2 < vsa.scratch_buf.length :=
      hscr_len.symm ▸ Nat.lt_trans hu_off.2.1 ho_cap
    have hu1_lt : nd32.toNat + 1 < vsa.scratch_buf.length := wi_add1_lt_of_add2_lt hu2_lt
    let scr1 := vsa.scratch_buf.set (nd32.toNat + 1) nraw
    let bdst32 := nraw &&& (BitVec.ofNat 32 occ_bkt - 1#32)
    have hlen1 : scr1.length = ha.scratch_cap.toNat := List.length_set.trans hscr_len
    have hbdst_lt : bdst32.toNat < occ_bkt :=
      (cong_and_sub1_u32_eq_mod (wi_lay_hpow hlaya) nraw).symm ▸ Nat.mod_lt _ (wi_lay_hpos hlaya)
    have hne1 : ∀ idx, idx ≠ nd32.toNat + 1 → scr1[idx]? = vsa.scratch_buf[idx]? :=
      fun idx h => List.getElem?_set_ne (Ne.symm h)
    have hpre1 : ∀ idx < g_len, scr1[idx]? = vsa.scratch_buf[idx]? := fun idx hi =>
      hne1 idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_trans hu_off.1 (Nat.le_add_right _ 1))))
    have hu1_co : nd32.toNat + 1 < ctrl_off.toNat :=
      Nat.lt_of_lt_of_le (wi_add1_lt_of_add2_lt hu_off.2.1) ho_le_ctrl
    have hlay1 : CongCtrlLayout ha scr1 g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
        q_off ht_off ht_sz :=
      wl_ctrl_same_of_agree hlaya List.length_set
        (fun idx hidx => hne1 idx (Nat.ne_of_gt (Nat.lt_of_lt_of_le hu1_co hidx.1)))
    have hseq1 : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat scr1 g_len 0 :=
      congGateSeqOk_frame_slice (fun idx _ hi => hpre1 idx hi) hseqa
    have hht1 : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat scr1 scr1 g_len ht_off ht_sz :=
      fun k hk => by
        rw [hne1 (ht_off + k) (Nat.ne_of_gt (Nat.lt_of_lt_of_le hu1_co
          (Nat.le_trans (wi_le_of_add_le (wi_lay_hch hlaya)) (Nat.le_add_right _ _))))]
        exact (hhta k hk).elim Or.inl fun h1 => h1.elim (fun ht => Or.inr (Or.inl ht))
          (fun hg => Or.inr (Or.inr ⟨congGateAt_frame hpre1 hg.1, congGateInSeq_frame hpre1 hg.2⟩))
    have hbkt1 : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        scr1 nd32 (nd32.toNat :: rest) :=
      wlMergeBktOk_set_nlit hu_off
        (Nat.le_trans ho_le_ctrl (wi_le_of_add_le (wi_lay_hct hlaya))) (wi_lay_htb hlaya) hbkt
    have hnxt1 : nxt32 = scr1[nd32.toNat + 2]?.getD 4294967295#32 := by
      rw [hne1 (nd32.toNat + 2) (Nat.ne_of_gt (Nat.lt_succ_self _))]; exact hnxt
    refine wi_store_scr (wi_addr_zext_add h0.scratch_buf nd32 1#64) hu1_lt hma_c fun m1 hm1 =>
      wi_detach_reappend_wp hscr_ptr hctrl_cap hsc_lt hlen1 hbdst_lt hlay1 hseq1 hht1 hbkt1 hnxt1
        hm1 fun scr_fin m_f hlen_f hctrl_f hlay_f hseq_f hht_f hbkt_f hpack => ?_
    have hsb_f : (vsa.set .scratch_buf scr_fin).scratch_buf = scr_fin :=
      ArrVals.get_set_self vsa .scratch_buf scr_fin
    have hne_c : ∀ {j}, j ≤ 11 → (vsa.set .scratch_buf scr_fin).scratch_buf[ctrl_off.toNat + j]? =
        vsa.scratch_buf[ctrl_off.toNat + j]? := fun {j} hj => by
      rw [hsb_f, hctrl_f j hj]
      exact hne1 _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hu1_co (Nat.le_add_right _ _)))
    exact hJ9 m_f ⟨vsa.set .scratch_buf scr_fin,
      hne_c (wi_d rfl), hne_c (wi_d rfl), hne_c (wi_d rfl), hne_c (wi_d rfl),
      hsb_f.symm ▸ hbkt_f, wi_coreState_set_scr hca hlen_f,
      by rw [wi_lit_mark_set_scr]; exact hclra,
      hsb_f.symm ▸ hseq_f, hsb_f.symm ▸ hlay_f, hsb_f.symm ▸ hht_f, hpack⟩
  · intro _ hJ8_j
    refine wp_loop_inv_same (fun (p55 : Tup Val [i32]) => p55.fst.toNat ≤ ar.toNat)
      (fun p55 => ar.toNat - p55.fst.toNat)
      (fun _ hJ8_l => hJ8_l (0#32, ()) (Nat.zero_le _)) ?_
    intro _ p55 _ hstep8
    let k := p55.1
    refine ⟨fun hk_lt => ?_, fun _ => hJ8_j (nraw0, false, k, ()) hnraw0_lt⟩
    have hk_lt : k.toNat < ar.toNat := of_decide_eq_true hk_lt
    have hg2k_lt : g64.toNat + 2 + k.toNat < vsa.scratch_buf.length :=
      hscr_len.symm ▸ Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt (g64.toNat + 2)) har_le)
        (Nat.le_trans hg_le (Nat.le_of_lt hctrl_cap))
    refine ⟨vsa.scratch_buf[g64.toNat + 2 + k.toNat]'hg2k_lt,
      wi_load_scr (wi_addr_g2k h0.scratch_buf g64 k) hg2k_lt hma_c, ?_⟩
    exact And.intro (fun _ => hJ8_j (nraw0, false, k, ()) hnraw0_lt)
      (fun _ => And.intro (fun _ => hJ8_j (nraw0, true, k, ()) hnraw0_lt)
        (fun _ => wp_join0_same_unit
          (fun _ => hstep8 (k + 1#32, ())
            (by change ar.toNat - (k + 1#32).toNat < ar.toNat - k.toNat
                rw [wi_bv32_add1 hk_lt]
                exact wi_sub_lt_sub (Nat.lt_succ_self _) (Nat.succ_le_of_lt hk_lt))
            (by change (k + 1#32).toNat ≤ ar.toNat
                rw [wi_bv32_add1 hk_lt]; exact Nat.succ_le_of_lt hk_lt))
          (fun _ hJn => And.intro
            (fun _ => And.intro (fun _ => hJ8_j _ (Common.bv32_xor1_lt hnraw0_lt)) (fun _ => hJn))
            (fun _ => hJn))))

/-! ## 4. Occurrence Bucket Traversal Helpers & Loop (`wl_mrg_bktLoopExpr` / `_wp`) -/

/-- QBE IR subexpression for re-appending a stale bucket node (`ld2 ≠ litP32`) inside
`wl_mrg_bktLoopExpr`. -/
@[expose] public noncomputable def wl_mrg_bktStaleExpr {V : Ty → Type} {L : List Ty → Type}
    (scrPtr bktOff64 tailOff64 : V i64) (bkt32 nd32 : V i32)
    (kNext : Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var nd32, ())⟩ fun p =>
  .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
  .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
  .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
  .store (t := i32) (.imm 4294967295) (.var p.fst)
    (.let_ ⟨.zext 32 64, (.var bkt32, ())⟩ fun p =>
     .let_ ⟨.add i64, (.var tailOff64, (.var p.fst, ()))⟩ fun p =>
     .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
     .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
     .load i32 (.var p.fst) fun ld3 =>
     .group (fun _Js6 =>
       .cons (fun (_p : Tup V []) =>
         .let_ ⟨.zext 32 64, (.var bkt32, ())⟩ fun p =>
         .let_ ⟨.add i64, (.var tailOff64, (.var p.fst, ()))⟩ fun p =>
         .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
         .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
         .store (.var nd32) (.var p.fst) kNext)
       .nil) fun Js =>
     .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld3, (.imm 4294967295, ()))⟩ fun p =>
     .jnz (.var p.fst)
       (.let_ ⟨.zext 32 64, (.var bkt32, ())⟩ fun p =>
        .let_ ⟨.add i64, (.var bktOff64, (.var p.fst, ()))⟩ fun p =>
        .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
        .store (.var nd32) (.var p.fst) (.jump Js.fst ()))
       (.let_ ⟨.zext 32 64, (.var ld3, ())⟩ fun p =>
        .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
        .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
        .store (.var nd32) (.var p.fst) (.jump Js.fst ())))

/-- WP lemma for `wl_mrg_bktStaleExpr`. -/
private theorem wl_mrg_bktStale_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h0 hb : FullHdr} {vs0 vsb : ArrVals}
    {hp ctrl_off : BitVec 64} {bkt32 nd nxt32 : BitVec 32} {rest : List Nat}
    {mb : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kNext : Expr Val Cont [i64]}
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat) (hbkt_lt : bkt32.toNat < occ_bkt)
    (hbb : WiBaseState F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz hp h0 hb vs0 vsb R mb)
    (hbktb : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      vsb.scratch_buf nd (nd.toNat :: rest))
    (hnxt_eq : nxt32 = vsb.scratch_buf[nd.toNat + 2]?.getD 4294967295#32)
    (hkNext : ∀ (vsc : ArrVals) (mc : Mem 64),
      vsc.scratch_buf[ctrl_off.toNat + 5]? = vsb.scratch_buf[ctrl_off.toNat + 5]? →
      WiBktNodePost F0 F_cur g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz hp h0 vs0 vsb nxt32 rest R hb vsc mc → wp Γ Q X kNext mc) :
    wp Γ Q X (wl_mrg_bktStaleExpr h0.scratch_buf (BitVec.ofNat 64 bkt_off)
      (BitVec.ofNat 64 tail_off) bkt32 nd kNext) mb := by
  have hcb := hbb.1; have hclrb := hbb.2.1; have hseqb := hbb.2.2.1
  have hlayb := hbb.2.2.2.1; have hhtb := hbb.2.2.2.2.1; have hmb := hbb.2.2.2.2.2
  have hscr_ptr : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hcb.hdr.1).symm
  have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
  unfold wl_mrg_bktStaleExpr
  refine wi_detach_reappend_wp hscr_ptr (hscap_eq ▸ hctrl_lt) hcb.core.caps.scratch_cap_lt
    (wi_scr_len hcb) hbkt_lt hlayb hseqb hhtb hbktb hnxt_eq
    (wi_carve_scr_at hscr_ptr hmb) fun scr_fin m_f hlen_f hctrl_f hlay_f hseq_f hht_f hbkt_f
      hpack => ?_
  have hsb_f : (vsb.set .scratch_buf scr_fin).scratch_buf = scr_fin :=
    ArrVals.get_set_self vsb .scratch_buf scr_fin
  exact hkNext (vsb.set .scratch_buf scr_fin) m_f (hsb_f.symm ▸ hctrl_f 5 (wi_d rfl))
    ⟨hsb_f.symm ▸ hctrl_f 4 (wi_d rfl), hsb_f.symm ▸ hctrl_f 8 (wi_d rfl),
     hsb_f.symm ▸ hctrl_f 10 (wi_d rfl), hsb_f.symm ▸ hctrl_f 11 (wi_d rfl),
     hsb_f.symm ▸ hbkt_f, wi_coreState_set_scr hcb hlen_f,
     by rw [wi_lit_mark_set_scr]; exact hclrb,
     hsb_f.symm ▸ hseq_f, hsb_f.symm ▸ hlay_f, hsb_f.symm ▸ hht_f, hpack⟩

/-- QBE IR subexpression for `eval_gate` + optional reappend inside `wl_mrg_bktLoopExpr`. -/
@[expose] public noncomputable def wl_mrg_bktEvalExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr valPtr g64 htOffBv htSz ctrlOff bktOff64 tailOff64 : V i64)
    (occBkt32 nd32 r32 ep : V i32) (isUnit : V .bool) (tk : V i64)
    (kNext : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.add i64, (.var tk, (.imm 2, ()))⟩ fun p51 =>
  .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
    "kissat_congruence_eval_gate"
    (.var hp, (.var g64, (.var htOffBv, (.var htSz, (.var ep, (.var ctrlOff, ()))))))
    fun p =>
  .let_ ⟨.and i64, (.var p.fst, (.imm 2, ()))⟩ fun p52 =>
  .let_ ⟨.cmp .ne i64 .bool rfl, (.var p52.fst, (.imm 0, ()))⟩ fun p53 =>
  .jnz (.var p53.fst)
    (.ret (.imm 20, ()))
    (.group (fun _Js6 =>
       .cons (fun (_p : Tup V []) => kNext p51.fst) .nil) fun Js =>
     .let_ ⟨.and i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
     .let_ ⟨.cmp .ne i64 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
     .jnz (.var p.fst)
       (.jnz (.var isUnit)
          (.jump Js.fst ())
          (wl_mrg_reappendExpr scrPtr valPtr g64 bktOff64 tailOff64
            occBkt32 nd32 r32 (.jump Js.fst ())))
       (.jump Js.fst ()))

/-- WP lemma for `wl_mrg_bktEvalExpr`. -/
private theorem wl_mrg_bktEval_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h0 hb : FullHdr} {vs0 vsb : ArrVals}
    {hp ctrl_off tk : BitVec 64} {g32 nd nxt32 r32 ep : BitVec 32} {is_unit : Bool}
    {rest : List Nat} {mb : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kNext : Val i64 → Expr Val Cont [i64]}
    (hg_le : g_len ≤ ctrl_off.toNat) (hht_pos : 0 < ht_sz) (hht_ub : ht_sz < 2 ^ 30)
    (hht_ge : g_len ≤ ht_off) (hht_hi : ht_off + ht_sz ≤ h0.scratch_cap.toNat)
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (hr_lt : r32.toNat < 2 * hb.cur_vars.toNat) (hg_lt : g32.toNat < g_len)
    (hg_in : CongGateInSeq vsb.scratch_buf g_len g32.toNat 0)
    (hmode : let mode := vsb.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
      let dst := vsb.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
      mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
        dst.toNat < 2 * hb.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat)
    (hbb : WiBaseState F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz hp h0 hb vs0 vsb R mb)
    (hbktb : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      vsb.scratch_buf nd (nd.toNat :: rest))
    (hnxt_eq : nxt32 = vsb.scratch_buf[nd.toNat + 2]?.getD 4294967295#32)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkNext : ∀ (hc_e : FullHdr) (vs_j : ArrVals) (m_j : Mem 64),
      WiBktNodePost F0 F_cur g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz hp h0 vs0 vsb nxt32 rest R hc_e vs_j m_j →
      wp Γ Q X (kNext (tk + 2#64)) m_j) :
    wp Γ Q X (wl_mrg_bktEvalExpr hp h0.scratch_buf h0.values (BitVec.setWidth 64 g32)
      (BitVec.ofNat 64 ht_off) (BitVec.ofNat 64 ht_sz) ctrl_off
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off)
      (BitVec.ofNat 32 occ_bkt) nd r32 ep is_unit tk kNext) mb := by
  have hcb := hbb.1; have hseqb := hbb.2.2.1; have hlayb := hbb.2.2.2.1
  have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
  have hctrl_lt_b : ctrl_off.toNat < hb.scratch_cap.toNat := hscap_eq ▸ hctrl_lt
  have hctrl_b := wl_ctrl_eqs hcb.core.caps.scratch_cap_lt (wi_scr_len hcb) hlayb
  have hu_off : CongOccNodeOff g_len occ_end nd.toNat :=
    hbktb.2.2.2.2.1 nd.toNat List.mem_cons_self
  have ho_le_ctrl : occ_end ≤ ctrl_off.toNat := hbktb.2.1
  have hgat_end := congGateAt_end_le (congGateSeqOk_at_of_inSeq hseqb hg_in)
  have hgev_eq : (BitVec.setWidth 64 g32).toNat = g32.toNat := wl_zext32_toNat g32
  unfold wl_mrg_bktEvalExpr
  refine wi_eval_gate_call Γ hEval hgev_eq hctrl_b.2.1 hctrl_b.2.2.1 hht_pos hht_ub hg_lt hht_ge
    (hscap_eq ▸ hht_hi) hg_in hmode hbb hUnsatRet ?_
  intro _ hc_e vsc mc hcv' hfc4 hfc8 hfm10 hfm11 hpre_g hstr_g hfr_g hbc
  have hbkt_c := wlMergeBktOk_of_ev_frame hbktb hlayb hseqb hg_in hpre_g hstr_g hfr_g
  have hu2_co : nd.toNat + 2 < ctrl_off.toNat := Nat.lt_of_lt_of_le hu_off.2.1 ho_le_ctrl
  have hu2_q : nd.toNat + 2 < q_off :=
    Nat.lt_of_lt_of_le hu2_co (Nat.le_trans (Nat.le_add_right _ 12) (wi_lay_hcq hlayb))
  have hnxt_c : nxt32 = vsc.scratch_buf[nd.toNat + 2]?.getD 4294967295#32 := by
    have hke := hfr_g (nd.toNat + 2) (Nat.lt_trans hu2_co hctrl_lt_b)
      (Nat.lt_of_lt_of_le hu2_co (wi_le_of_add_le (wi_lay_hch hlayb)))
      (Or.inr (Nat.le_trans hgat_end (Nat.le_trans hu_off.1 (Nat.le_add_right _ 2))))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu2_co (Nat.le_add_right _ 5)))
      (fun hq => Nat.not_lt_of_ge hq.1 hu2_q)
      (fun hi => Nat.not_lt_of_ge hi.1
        (Nat.lt_of_lt_of_le hu2_q (wi_le_of_add_le (wi_lay_hqi hlayb))))
    rw [hke]; exact hnxt_eq
  refine wp_join0
    (fun m_j => ∃ vs_j, WiBktNodePost F0 F_cur g_len occ_end ctrl_off.toNat occ_bkt bkt_off
      tail_off inq_off q_off ht_off ht_sz hp h0 vs0 vsb nxt32 rest R hc_e vs_j m_j)
    (fun _ m_j h => h.elim fun vs_j hpost => hkNext hc_e vs_j m_j hpost) fun _ hJ_j => ?_
  have hskip_e := hJ_j mc ⟨vsc, hfc4, hfc8, hfm10, hfm11,
    hnxt_c ▸ wlMergeBktOk_step_skip hbkt_c, hbc⟩
  refine ⟨fun _ => ⟨fun _ => hskip_e, fun _ => ?_⟩, fun _ => hskip_e⟩
  refine wl_mrg_reappend_wp Γ hg_le hctrl_lt (hcv'.symm ▸ hr_lt)
    (hgev_eq.symm ▸ congGateInSeq_replace_gate hseqb hg_in hpre_g hstr_g hg_in)
    hbc hbkt_c hnxt_c ?_
  intro vsd md hd
  exact hJ_j md ⟨vsd, hd.1.trans hfc4, hd.2.1.trans hfc8,
    hd.2.2.1.trans hfm10, hd.2.2.2.1.trans hfm11, hd.2.2.2.2.1, hd.2.2.2.2.2⟩

/-- QBE IR subexpression for the `while (nd != -1 && !h->inconsistent && ticks < tlim)` bucket
traversal loop (`G21`) inside `kissat_congruence_worklist_merge_body`. -/
@[expose] public noncomputable def wl_mrg_bktLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr valPtr ctrlOff tlim htOffBv htSz tkIn bktOff64 tailOff64 : V i64)
    (occBkt32 bkt32 litP32 r32 ep bktHead : V i32) (isUnit : V .bool)
    (kExit : Tup V [i64, i32] → Expr V L [i64]) : Expr V L [i64] :=
  .group (fun Js =>
    .cons (fun (p28 : Tup V [i64, i32]) =>
      .group (fun _Js5 =>
        .cons (fun (_p : Tup V []) => kExit p28) .nil) fun Js5 =>
      .let_ ⟨.cmp .ne i32 .bool rfl, (.var p28.snd.fst, (.imm 4294967295, ()))⟩ fun p29 =>
      .jnz (.var p29.fst)
        (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p30 =>
         .load i64 (.var p30.fst) fun ld =>
         .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p31 =>
         .jnz (.var p31.fst)
           (.let_ ⟨.cmp .ult i64 .bool rfl, (.var p28.fst, (.var tlim, ()))⟩ fun p32 =>
            .jnz (.var p32.fst)
              (.let_ ⟨.zext 32 64, (.var p28.snd.fst, ())⟩ fun p33 =>
               .let_ ⟨.mul i64, (.var p33.fst, (.imm 4, ()))⟩ fun p34 =>
               .let_ ⟨.add i64, (.var scrPtr, (.var p34.fst, ()))⟩ fun p35 =>
               .load i32 (.var p35.fst) fun ld =>
               .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p36 =>
               .let_ ⟨.zext 32 64, (.var p28.snd.fst, ())⟩ fun p37 =>
               .let_ ⟨.add i64, (.var p37.fst, (.imm 2, ()))⟩ fun p38 =>
               .let_ ⟨.mul i64, (.var p38.fst, (.imm 4, ()))⟩ fun p39 =>
               .let_ ⟨.add i64, (.var scrPtr, (.var p39.fst, ()))⟩ fun p40 =>
               .load i32 (.var p40.fst) fun ld =>
               .let_ ⟨.add i64, (.var p36.fst, (.imm 1, ()))⟩ fun p41 =>
               .let_ ⟨.mul i64, (.var p41.fst, (.imm 4, ()))⟩ fun p42 =>
               .let_ ⟨.add i64, (.var scrPtr, (.var p42.fst, ()))⟩ fun p43 =>
               .load i32 (.var p43.fst) fun ld1 =>
               .let_ ⟨.and i32, (.var ld1, (.imm 67108864, ()))⟩ fun p44 =>
               .let_ ⟨.cmp .ne i32 .bool rfl, (.var p44.fst, (.imm 0, ()))⟩ fun p45 =>
               .jnz (.var p45.fst)
                 (.jump Js.fst (.var p28.fst, (.var ld, ())))
                 (.let_ ⟨.zext 32 64, (.var p28.snd.fst, ())⟩ fun p46 =>
                  .let_ ⟨.add i64, (.var p46.fst, (.imm 1, ()))⟩ fun p47 =>
                  .let_ ⟨.mul i64, (.var p47.fst, (.imm 4, ()))⟩ fun p48 =>
                  .let_ ⟨.add i64, (.var scrPtr, (.var p48.fst, ()))⟩ fun p49 =>
                  .load i32 (.var p49.fst) fun ld2 =>
                  .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld2, (.var litP32, ()))⟩ fun p50 =>
                  .jnz (.var p50.fst)
                    (wl_mrg_bktStaleExpr scrPtr bktOff64 tailOff64 bkt32 p28.snd.fst
                      (.jump Js.fst (.var p28.fst, (.var ld, ()))))
                    (wl_mrg_bktEvalExpr hp scrPtr valPtr p36.fst htOffBv htSz ctrlOff
                      bktOff64 tailOff64 occBkt32 p28.snd.fst r32 ep isUnit p28.fst
                      (fun p51 => .jump Js.fst (.var p51, (.var ld, ()))))))
              (.jump Js5.fst ()))
           (.jump Js5.fst ()))
        (.jump Js5.fst ()))
    .nil) fun Js =>
  .jump Js.fst (.var tkIn, (.var bktHead, ()))

private def WiBktLoopInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (hp tlim tk_in : BitVec 64) (h0 ha : FullHdr) (vs0 vsa : ArrVals) (R : Mem 64 → Prop)
    (rem_b : List Nat) (p28 : Tup Val [i64, i32]) (mb : Mem 64) : Prop :=
  ∃ hb vsb, tk_in.toNat ≤ p28.fst.toNat ∧ p28.fst.toNat ≤ tlim.toNat + 1 ∧
    (p28.fst = tk_in → hb.trail_end = ha.trail_end ∧
      vsb.scratch_buf[ctrl_off + 5]? = vsa.scratch_buf[ctrl_off + 5]?) ∧
    vsb.scratch_buf[ctrl_off + 4]? = vsa.scratch_buf[ctrl_off + 4]? ∧
    vsb.scratch_buf[ctrl_off + 8]? = vsa.scratch_buf[ctrl_off + 8]? ∧
    vsb.scratch_buf[ctrl_off + 10]? = vsa.scratch_buf[ctrl_off + 10]? ∧
    vsb.scratch_buf[ctrl_off + 11]? = vsa.scratch_buf[ctrl_off + 11]? ∧
    WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off vsb.scratch_buf p28.snd.fst rem_b ∧
    WiBaseState F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      hp h0 hb vs0 vsb R mb

/-- WP lemma for `wl_mrg_bktLoopExpr`. -/
public theorem wl_mrg_bktLoop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp ctrl_off tlim tk_in : BitVec 64}
    {bkt32 litP32 r32 ep bkt_head : BitVec 32} {is_unit : Bool}
    {rem : List Nat} {ma : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kExit : Tup Val [i64, i32] → Expr Val Cont [i64]}
    (_hg_pos : 0 < g_len) (hg_le : g_len ≤ ctrl_off.toNat)
    (hht_pos : 0 < ht_sz) (hht_ub : ht_sz < 2 ^ 30)
    (hht_ge : g_len ≤ ht_off) (hht_hi : ht_off + ht_sz ≤ h0.scratch_cap.toNat)
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_ub : tlim.toNat ≤ 2 ^ 63 - 1) (htk_ub : tk_in.toNat ≤ tlim.toNat + 1)
    (hbkt_lt : bkt32.toNat < occ_bkt) (hr_lt : r32.toNat < 2 * ha.cur_vars.toNat)
    (hmode : let mode := vsa.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
      let dst := vsa.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
      mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
        dst.toNat < 2 * ha.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat)
    (hca : CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0 vsa)
    (hclra : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hseqa : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf g_len 0)
    (hlaya : CongCtrlLayout ha vsa.scratch_buf g_len ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hhta : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      vsa.scratch_buf g_len ht_off ht_sz)
    (hbkt : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      vsa.scratch_buf bkt_head rem)
    (hma : EvHeap ha hp vsa R ma)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkExit : ∀ (p28 : Tup Val [i64, i32]) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      tk_in.toNat ≤ p28.fst.toNat → p28.fst.toNat ≤ tlim.toNat + 1 →
      (p28.fst = tk_in →
        hb.trail_end = ha.trail_end ∧
        vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) →
      vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? →
      vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? →
      vsb.scratch_buf[ctrl_off.toNat + 10]? = vsa.scratch_buf[ctrl_off.toNat + 10]? →
      vsb.scratch_buf[ctrl_off.toNat + 11]? = vsa.scratch_buf[ctrl_off.toNat + 11]? →
      CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len 0 →
      CongCtrlLayout hb vsb.scratch_buf g_len ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz →
      CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
        vsb.scratch_buf g_len ht_off ht_sz →
      (p28.snd.fst = 4294967295#32 →
        CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsb.scratch_buf) →
      (p28.snd.fst ≠ 4294967295#32 → hb.inconsistent ≠ 0#64 ∨ tlim.toNat ≤ p28.fst.toNat) →
      EvHeap hb hp vsb R mb → wp Γ Q X (kExit p28) mb) :
    wp Γ Q X (wl_mrg_bktLoopExpr hp h0.scratch_buf h0.values ctrl_off tlim
      (BitVec.ofNat 64 ht_off) (BitVec.ofNat 64 ht_sz) tk_in
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off) (BitVec.ofNat 32 occ_bkt)
      bkt32 litP32 r32 ep bkt_head is_unit kExit) ma := by
  unfold wl_mrg_bktLoopExpr
  refine wi_loop_ghost
    (WiBktLoopInv F0 F_cur g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz hp tlim tk_in h0 ha vs0 vsa R)
    List.length
    (fun _ hJ => hJ rem (tk_in, bkt_head, ()) ma
      ⟨ha, vsa, Nat.le_refl _, htk_ub, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, hbkt,
        hca, hclra, hseqa, hlaya, hhta, hma⟩)
    ?_
  intro _ rem_b p28 mb h hstep
  refine h.elim fun hb h => h.elim fun vsb h => ?_
  let tk := p28.1; let nd := p28.2.1
  have htk_lo := h.1; have htk_hi := h.2.1; have htk_eq := h.2.2.1
  have hc4 := h.2.2.2.1; have hc8 := h.2.2.2.2.1
  have hc10 := h.2.2.2.2.2.1; have hc11 := h.2.2.2.2.2.2.1
  have hbktb := h.2.2.2.2.2.2.2.1; have hbb := h.2.2.2.2.2.2.2.2
  have hcb := hbb.1; have hclrb := hbb.2.1; have hseqb := hbb.2.2.1
  have hlayb := hbb.2.2.2.1; have hhtb := hbb.2.2.2.2.1; have hmb := hbb.2.2.2.2.2
  refine wp_join0_same (nd = 4294967295#32 ∨ hb.inconsistent ≠ 0#64 ∨ tlim.toNat ≤ tk.toNat)
    (fun _ hex => hkExit p28 hb vsb mb htk_lo htk_hi htk_eq hc4 hc8 hc10 hc11
      hcb hclrb hseqb hlayb hhtb (fun _ => wlMergeBktOk_to_lists hbktb)
      (fun h => hex.resolve_left h) hmb)
    ?_
  intro _ hJ5
  refine ⟨fun hnd_ne => ⟨hb.inconsistent,
      wi_loadVal_hdr (wi_d rfl) (FullHdr.slice_inconsistent hb) hmb,
      ⟨fun _ => ⟨fun htk_lt => ?_,
        fun htk_ge => hJ5 (Or.inr (Or.inr (Nat.le_of_not_lt (of_decide_eq_false htk_ge))))⟩,
       fun hinc_ne => hJ5 (Or.inr (Or.inl (of_decide_eq_false hinc_ne)))⟩⟩,
    fun hnd_eq => hJ5 (Or.inl (Decidable.of_not_not (of_decide_eq_false hnd_eq)))⟩
  have hnd_ne : nd ≠ 4294967295#32 := of_decide_eq_true hnd_ne
  have htk_lt : tk.toNat < tlim.toNat := of_decide_eq_true htk_lt
  have hscr_ptr : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hcb.hdr.1).symm
  have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
  have hctrl_lt_b : ctrl_off.toNat < hb.scratch_cap.toNat := hscap_eq ▸ hctrl_lt
  have hsc_lt : hb.scratch_cap.toNat < dimacsBound := hcb.core.caps.scratch_cap_lt
  have hscr_len : vsb.scratch_buf.length = hb.scratch_cap.toNat := wi_scr_len hcb
  refine (wlMergeBktOk_pop_head (Nat.lt_trans hctrl_lt_b (wi_dimacs_lt32m1 hsc_lt)) hbktb
    hnd_ne).elim fun rest hpop => ?_
  have hrem_eq := hpop.1; have hu_off := hpop.2.1
  have ho_cap : occ_end < hb.scratch_cap.toNat := Nat.lt_of_le_of_lt hbktb.2.1 hctrl_lt_b
  have hbktb_c : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      vsb.scratch_buf nd (nd.toNat :: rest) := hrem_eq ▸ hbktb
  have hgn_ok := hbktb.2.2.2.1 nd.toNat hu_off
  have hg_lt := hgn_ok.1; have hg_in := hgn_ok.2
  have hgat_end := congGateAt_end_le (congGateSeqOk_at_of_inSeq hseqb hg_in)
  have hu2_lt : nd.toNat + 2 < vsb.scratch_buf.length :=
    hscr_len.symm ▸ Nat.lt_trans hu_off.2.1 ho_cap
  have hu1_lt : nd.toNat + 1 < vsb.scratch_buf.length := wi_add1_lt_of_add2_lt hu2_lt
  have hu0_lt : nd.toNat < vsb.scratch_buf.length := wi_lt_of_add2_lt hu2_lt
  let g32 := vsb.scratch_buf[nd.toNat]'hu0_lt
  have hg32_eq : g32 = vsb.scratch_buf[nd.toNat]?.getD 0#32 := by
    dsimp only [g32]; rw [List.getElem?_eq_getElem hu0_lt, Option.getD_some]
  have hg1_lt : g32.toNat + 1 < vsb.scratch_buf.length :=
    hscr_len.symm ▸ Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
        (hg32_eq.symm ▸ hgat_end))
      (Nat.le_trans hg_le (Nat.le_of_lt hctrl_lt_b))
  let nxt32 := vsb.scratch_buf[nd.toNat + 2]'hu2_lt
  have hnxt_eq : nxt32 = vsb.scratch_buf[nd.toNat + 2]?.getD 4294967295#32 := by
    dsimp only [nxt32]; rw [List.getElem?_eq_getElem hu2_lt, Option.getD_some]
  have hmb_c := wi_carve_scr_at hscr_ptr hmb
  have hdec : rest.length < rem_b.length := by rw [hrem_eq]; exact Nat.lt_succ_self _
  refine ⟨g32, wi_load_scr (wi_addr_zext h0.scratch_buf nd) hu0_lt hmb_c,
    nxt32, wi_load_scr (wi_addr_zext_add h0.scratch_buf nd 2#64) hu2_lt hmb_c,
    vsb.scratch_buf[g32.toNat + 1]'hg1_lt,
    wi_load_scr (wi_addr_zext_add h0.scratch_buf g32 1#64) hg1_lt hmb_c, ?_⟩
  refine ⟨fun _ => hstep rest (tk, nxt32, ()) mb hdec
      ⟨hb, vsb, htk_lo, htk_hi, htk_eq, hc4, hc8, hc10, hc11,
        hnxt_eq.symm ▸ wlMergeBktOk_step_skip hbktb_c, hbb⟩,
    fun _ => ⟨vsb.scratch_buf[nd.toNat + 1]'hu1_lt,
      wi_load_scr (wi_addr_zext_add h0.scratch_buf nd 1#64) hu1_lt hmb_c, ?_⟩⟩
  refine ⟨fun _ => wl_mrg_bktStale_wp Γ hctrl_lt hbkt_lt hbb hbktb_c hnxt_eq
      (fun vsc mc h5 hs =>
        hstep rest (tk, nxt32, ()) mc hdec
          ⟨hb, vsc, htk_lo, htk_hi, fun h => ⟨(htk_eq h).1, h5.trans (htk_eq h).2⟩,
            hs.1.trans hc4, hs.2.1.trans hc8, hs.2.2.1.trans hc10, hs.2.2.2.1.trans hc11,
            hs.2.2.2.2.1, hs.2.2.2.2.2⟩),
    fun _ => ?_⟩
  have hcv_eq : hb.cur_vars = ha.cur_vars := hcb.hdr.cur_vars.trans hca.hdr.cur_vars.symm
  have hmode_b :
      let mode := vsb.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
      let dst := vsb.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
      mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
        dst.toNat < 2 * hb.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat := by
    rw [hc10, hc11, hcv_eq]; exact hmode
  have htk2_nat : (tk + 2#64).toNat = tk.toNat + 2 := wi_bv64_add2_tlim htk_lt htlim_ub
  have htk2_ne : tk + 2#64 ≠ tk_in := fun heq =>
    Nat.ne_of_gt (Nat.lt_of_le_of_lt htk_lo (Nat.lt_add_of_pos_right (wi_d rfl : 0 < 2)))
      (htk2_nat.symm.trans (congrArg BitVec.toNat heq))
  refine wl_mrg_bktEval_wp Γ hEval hg_le hht_pos hht_ub hht_ge hht_hi hctrl_lt
    (hcv_eq.symm ▸ hr_lt) (by change g32.toNat < g_len; rw [hg32_eq]; exact hg_lt)
    (by change CongGateInSeq vsb.scratch_buf g_len g32.toNat 0; rw [hg32_eq]; exact hg_in)
    hmode_b hbb hbktb_c hnxt_eq hUnsatRet ?_
  intro hc_e vs_j m_j hj
  exact hstep rest (tk + 2#64, nxt32, ()) m_j hdec
    ⟨hc_e, vs_j, htk2_nat.symm ▸ Nat.le_trans htk_lo (Nat.le_add_right _ 2),
      htk2_nat.symm ▸ Nat.succ_le_succ (Nat.succ_le_of_lt htk_lt),
      fun h => False.elim (htk2_ne h),
      hj.1.trans hc4, hj.2.1.trans hc8, hj.2.2.1.trans hc10, hj.2.2.2.1.trans hc11,
      hj.2.2.2.2.1, hj.2.2.2.2.2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
