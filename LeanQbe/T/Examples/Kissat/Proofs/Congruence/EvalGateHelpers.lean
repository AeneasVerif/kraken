/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-!
# Congruence Gate Re-Evaluation Helpers (`Proofs.Congruence.EvalGateHelpers`)

Direct `O(1)` `FC.Head` `EvHeap` / `EvCoreOk` / `EvHashGateOk` invariants, state-preservation
lemmas, and shared sub-block WP proofs (`ev_unit_wp`, `ev_equiv_wp`, `ev_finish_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Heap & Core State Invariants -/

public abbrev EvHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h congEvalGateArrs vs ⋆ R

private theorem ev_sep_carve {H A B C R : Mem 64 → Prop} {m : Mem 64} (he : C = (A ⋆ B)) :
    (H ⋆ C ⋆ R) m ↔ (H ⋆ A ⋆ (B ⋆ R)) m := by
  rw [he, ← sep_assoc H A B, sep_assoc (H ⋆ A) B R]

public theorem ev_carve_heap {sub : List ArrayFieldTag} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ congEvalGateArrs) (hnd : sub.Nodup) (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ sub)) vs ⋆ R)) m :=
  (ev_sep_carve (ArrSet.carve sub hsub congEvalGateArrs_nodup hnd)).mp hm

public theorem ev_overlay_heap {sub : List ArrayFieldTag} {h h' : FullHdr} {hp : BitVec 64}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ congEvalGateArrs) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ sub)) vs ⋆ R)) m) :
    EvHeap h' hp (cgOverlay sub vs' vs) R m := by
  have he := cgOverlay_arrSet (h := h') (vs_sub := vs') (vs_rest := vs) hsub
    congEvalGateArrs_nodup hnd
  rw [← ArrSet.congr_hdr (as := congEvalGateArrs.filter (· ∉ sub)) (vs := vs) hcfg] at he
  exact (ev_sep_carve he).mpr hm

public theorem ev_carve_single_heap {a : ArrayFieldTag} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a ∈ congEvalGateArrs) (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ arrAtom h a vs ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ a)) vs ⋆ R)) m :=
  (ev_sep_carve (ArrSet.extract_filter ha congEvalGateArrs_nodup)).mp hm

public theorem ev_pack_single_heap {a : ArrayFieldTag} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a ∈ congEvalGateArrs)
    (hm : (Eq (h.At hp) ⋆ arrAtom h a vs ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ a)) vs ⋆ R)) m) :
    EvHeap h hp vs R m :=
  (ev_sep_carve (ArrSet.extract_filter ha congEvalGateArrs_nodup)).mpr hm

public theorem ev_set_single_heap {a : ArrayFieldTag} {h h' : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {v : List (Val a.elemTy)} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a ∈ congEvalGateArrs) (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ arrAtom h' a (vs.set a v) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ a)) vs ⋆ R)) m) :
    EvHeap h' hp (vs.set a v) R m := by
  have hrem : ArrSet h (congEvalGateArrs.filter (· ≠ a)) vs =
      ArrSet h' (congEvalGateArrs.filter (· ≠ a)) (vs.set a v) :=
    (ArrSet.congr_hdr hcfg).trans (ArrSet.congr_vals fun b hb => by
      have hne : b ≠ a := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hb).2
      exact (ArrVals.get_set_ne vs hne v).symm)
  exact (ev_sep_carve (hrem ▸ ArrSet.extract_filter (h := h') (vs := vs.set a v)
    ha congEvalGateArrs_nodup)).mpr hm

@[expose] public def EvCoreOk (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (scr0 scr_in : List (BitVec 32)) (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs ∧
  CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
  (∀ idx < g_len,
    (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
    vs.scratch_buf[idx]? = scr0[idx]?) ∧
  CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len 0 ∧
  CongGateInSeq vs.scratch_buf g_len g_n 0 ∧
  congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) =
    congGateStride (scr0[g_n + 1]?.getD 0#32) ∧
  CongHtInv maxA F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf g_len ht_off ht_sz ∧
  CongCtrlLayout h vs.scratch_buf g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off
    ht_sz ∧
  vs.scratch_buf[ctrl_off + 4]? = scr_in[ctrl_off + 4]? ∧
  vs.scratch_buf[ctrl_off + 8]? = scr_in[ctrl_off + 8]? ∧
  vs.scratch_buf[ctrl_off + 10]? = scr_in[ctrl_off + 10]? ∧
  vs.scratch_buf[ctrl_off + 11]? = scr_in[ctrl_off + 11]? ∧
  (∀ idx < h0.scratch_cap.toNat, idx < ht_off →
    (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
    idx ≠ ctrl_off + 5 →
    ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
    ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h0.cur_vars.toNat) →
    vs.scratch_buf[idx]? = scr_in[idx]?) ∧
  congGateArity (vs.scratch_buf[g_n + 1]?.getD 0#32) ≤
    congGateArity (scr0[g_n + 1]?.getD 0#32)

@[expose] public def EvHashGateOk (maxA : Nat) (F_cur : List (List Nat)) (cv : Nat)
    (gtype htag harity lhs : BitVec 32) (tmp : List (BitVec 32)) : Prop :=
  lhs.toNat < 2 * cv ∧ harity.toNat ≤ cv ∧ harity.toNat ≤ maxA ∧ 2 ≤ harity.toNat ∧
  (∀ k < harity.toNat, (tmp[k]?.getD 0#32).toNat < 2 * cv) ∧
  (htag = gtype ∨ htag = 0#32 ∨ htag = 1#32) ∧
  (htag = 0#32 → ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
    evalLitVal α lhs.toNat =
      (List.range harity.toNat).all fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) ∧
  (htag = 1#32 → harity.toNat ≤ 4 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
    evalLitVal α lhs.toNat = xorEvalList α ((tmp.take harity.toNat).map BitVec.toNat)) ∧
  (htag = 2#32 → harity = 3#32 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
    evalLitVal α lhs.toNat =
      if evalLitVal α (tmp[0]?.getD 0#32).toNat
      then evalLitVal α (tmp[1]?.getD 0#32).toNat
      else evalLitVal α (tmp[2]?.getD 0#32).toNat) ∧
  (htag = 0#32 ∨ htag = 1#32 ∨ htag = 2#32)

/-! ## 2. Pure Layout, Separation & `FC.Head` Micro-Kit -/

private theorem ev_le_add_trans {a b c d : Nat} (h1 : a + b ≤ c) (h2 : c ≤ d) : a ≤ d :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans h1 h2)

private theorem ev_layout_info {h : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len ctrl_off o b t i q ht_off ht_sz) :
    g_len ≤ ctrl_off ∧ ctrl_off + 12 ≤ q ∧ q + o ≤ i ∧
    i + congInqWords h.cur_vars.toNat ≤ t ∧ t ≤ b ∧ b ≤ ht_off ∧
    q + o ≤ ht_off ∧ g_len ≤ ht_off ∧ ht_off + ht_sz ≤ h.scratch_cap.toNat ∧
    0 < o ∧ o ≤ congOccBktMax ∧ (scr[ctrl_off + 5]?.getD 0#32).toNat ≤ o ∧
    (∀ k < (scr[ctrl_off + 5]?.getD 0#32).toNat,
      (scr[q + ((scr[ctrl_off + 4]?.getD 0#32).toNat + k) % o]?.getD 0#32).toNat <
        2 * h.cur_vars.toNat) := by
  let r3 := hlay.2.2.2
  let r12 := r3.2.2.2.2.2.2.2.2.2
  let r16 := r12.2.2.2.2
  let r20 := r16.2.2.2.2
  have htb' : t ≤ b := Nat.le_trans (Nat.le_add_right t o) r16.2.2.2.1
  have hbh' : b ≤ ht_off := Nat.le_trans (Nat.le_add_right b o) r20.1
  have hit' : i ≤ t := Nat.le_trans (Nat.le_add_right i _) r16.2.2.1
  have hqo_ht : q + o ≤ ht_off := Nat.le_trans r16.2.1 (Nat.le_trans hit' (Nat.le_trans htb' hbh'))
  have hc12_ht : ctrl_off + 12 ≤ ht_off :=
    Nat.le_trans r16.1 (Nat.le_trans (Nat.le_add_right q o) hqo_ht)
  exact ⟨r3.1, r16.1, r16.2.1, r16.2.2.1, htb', hbh', hqo_ht,
    Nat.le_trans r3.1 (Nat.le_trans (Nat.le_add_right ctrl_off 12) hc12_ht), r20.2.1,
    r12.1, r12.2.1, r20.2.2.2.1, r20.2.2.2.2⟩

private theorem ev_layout_slots {h : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len ctrl_off o b t i q ht_off ht_sz) :
    scr[ctrl_off]?.getD 0#32 = BitVec.ofNat 32 o ∧
    scr[ctrl_off + 1]?.getD 0#32 = BitVec.ofNat 32 b ∧
    scr[ctrl_off + 2]?.getD 0#32 = BitVec.ofNat 32 i ∧
    scr[ctrl_off + 3]?.getD 0#32 = BitVec.ofNat 32 q ∧
    scr[ctrl_off + 9]?.getD 0#32 = BitVec.ofNat 32 t :=
  let r5 := hlay.2.2.2.2.2
  ⟨r5.1, r5.2.1, r5.2.2.1, r5.2.2.2.1, r5.2.2.2.2.2.2.1⟩

private theorem ev_core_lay {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) : CongCtrlLayout h vs.scratch_buf g_len ctrl_off o b t i q ht_off ht_sz :=
  hok.2.2.2.2.2.2.2.1

private theorem ev_core_ar {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) : congGateArity (vs.scratch_buf[g_n + 1]?.getD 0#32) ≤
      congGateArity (scr0[g_n + 1]?.getD 0#32) := hok.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem ev_b14_and2 (a b : Bool) :
    (((if a then 1#64 else 0#64) ||| (if b then 4#64 else 0#64)) &&& 2#64) = 0#64 := by
  cases a <;> cases b <;> rfl

private theorem ev_ctrl_j_lt_ht {c j q ht : Nat} (hj : j < 12) (h1 : c + 12 ≤ q) (h2 : q ≤ ht) :
    c + j < ht := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj c) (Nat.le_trans h1 h2)

private theorem ev_q_mod_lt_ht {q o k ht : Nat} (ho : 0 < o) (h : q + o ≤ ht) :
    q + k % o < ht := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt k ho) q) h

private theorem ev_g1_lt_g_len {g_n s g_len : Nat} (h : g_n + 2 + s ≤ g_len) : g_n + 1 < g_len :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (g_n + 1)) (Nat.le_add_right _ s)) h

private theorem ev_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem ev_addr4 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem ev_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v := by
  obtain ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; exact loadVal_frame h1 (hl hp1)
private theorem ev_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) := by
  obtain ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; obtain ⟨hok, hp'⟩ := hs hp1
  exact ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem ev_mid_ld {A B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) (hl : ∀ {m1}, B m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ev_ld_l hm fun h1 => ev_ld_l (sep_comm A B ▸ h1) hl
private theorem ev_mid_st {A B B' C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (hm : (A ⋆ B ⋆ C) m)
    (hs : ∀ {m1}, B m1 → storeOk m1 t a ∧ B' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ B' ⋆ C) (storeMem m t a v) :=
  ev_st_l hm fun h1 =>
    let r := ev_st_l (sep_comm A B ▸ h1) hs; ⟨r.1, sep_comm B' A ▸ r.2⟩
private theorem ev_hdr_ld_base {hp : BitVec 64} {h : FullHdr} {val : BitVec 64} {off : Nat}
    {m0 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : h.At hp = m0) :
    loadVal m0 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m0 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem ev_hdr_st_base {hp : BitVec 64} {h h1 : FullHdr} {v0 v : BitVec 64} {off : Nat}
    {m0 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h.At hp = m0) : storeOk m0 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m0 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m0 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hu, FC.bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2

private theorem ev_ld_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {i : Nat} (hm : EvHeap h hp vs R m) (hi : i < vs.tmp_lits.length) :
    loadVal m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.tmp_lits[i]'hi) :=
  ev_mid_ld (ev_carve_single_heap (a := .tmp_lits) (by decide) hm) fun {m1} h0 => by
    have h1 : (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ emp) m1 := by rw [sep_emp]; exact h0
    exact loadVal_array (t := i32) (by decide) hi h1
private theorem ev_ld_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {i : Nat} (hm : EvHeap h hp vs R m) (hi : i < vs.scratch_buf.length) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.scratch_buf[i]'hi) :=
  ev_mid_ld (ev_carve_single_heap (a := .scratch_buf) (by decide) hm) fun {m1} h0 => by
    have h1 : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ emp) m1 := by rw [sep_emp]; exact h0
    exact loadVal_array (t := i32) (by decide) hi h1
private theorem ev_st_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {i : Nat} (hm : EvHeap h hp vs R m) (hi : i < vs.scratch_buf.length)
    (v : BitVec 32) : storeOk m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) ∧
      EvHeap h hp (vs.set .scratch_buf (vs.scratch_buf.set i v)) R
        (storeMem m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) v) := by
  have h1 := ev_mid_st (ev_carve_single_heap (a := .scratch_buf) (by decide) hm) fun {m1} h0 => by
    have h0' : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ emp) m1 := by rw [sep_emp]; exact h0
    have r := store_array (t := i32) v (by decide) hi h0'
    exact ⟨r.1, sep_emp (array (t := i32) h.scratch_buf (vs.scratch_buf.set i v)) ▸ r.2⟩
  refine ⟨h1.1, ev_set_single_heap (a := .scratch_buf) (by decide) rfl
    (v := vs.scratch_buf.set i v) ?_⟩
  have ha : arrAtom h .scratch_buf (vs.set .scratch_buf (vs.scratch_buf.set i v)) =
      array (t := i32) h.scratch_buf (vs.scratch_buf.set i v) := rfl
  rw [ha]; exact h1.2

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem ev_wp_hdr {h : FullHdr} {hp val : BitVec 64} {P R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ P ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, ev_ld_l hm fun a => ev_ld_l a (ev_hdr_ld_base hoff hs), hk⟩
private theorem ev_wp_st_hdr_eq {h h1 : FullHdr} {hp v0 : BitVec 64} {R_tail : Mem 64 → Prop}
    {off : Nat} {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h.At hp) ⋆ R_tail) m) (hk : ∀ m', (Eq (h1.At hp) ⋆ R_tail) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store v (.var p.1) k) m :=
  head_wp_add rfl rfl <|
    let hr := ev_st_l hm (ev_hdr_st_base hoff hs hu); ⟨hr.1, hk _ hr.2⟩
private theorem ev_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (ev_addr4 base idx hn).symm ▸ hl, hk⟩
private theorem ev_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e1 m) (hF : va ≠ vb → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem ev_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e1 m) (hF : va = vb → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
end HeadKit

/-! ## 3. Core State Preservation Lemmas -/

public theorem evCongHtInv_frame_g {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len ht_off ht_sz : Nat} {scr scr' scr_ht scr_ht' : List (BitVec 32)}
    (hht : CongHtInv maxA F_cur cv scr scr_ht g_len ht_off ht_sz)
    (hpref : ∀ idx < g_len, scr'[idx]? = scr[idx]?)
    (hslots : ∀ k < ht_sz, scr_ht'[ht_off + k]? = scr_ht[ht_off + k]?) :
    CongHtInv maxA F_cur cv scr' scr_ht' g_len ht_off ht_sz := fun k hk => by
  rw [hslots k hk]
  rcases hht k hk with he | ht | ⟨hg_e, hin_e⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ⟨congGateAt_frame hpref hg_e, congGateInSeq_frame hpref hin_e⟩)

private theorem ev_congCtrlLayout_hdr {h h' : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat}
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hlay : CongCtrlLayout h scr g_len ctrl_off o b t i q ht_off ht_sz) :
    CongCtrlLayout h' scr g_len ctrl_off o b t i q ht_off ht_sz := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  unfold CongCtrlLayout at hlay ⊢; rw [hsc, hcv]; exact hlay

private theorem evCoreOk_of_coreState_lm {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hst' : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs')
    (hmk' : CongLitMarksClear h'.max_vars.toNat vs'.lit_mark)
    (hsb' : vs'.scratch_buf = vs.scratch_buf) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' := by
  have hcfg : h.CfgEq h' := hok.1.hdr.cfg.symm.trans hst'.hdr.cfg
  have hcv : h'.cur_vars = h.cur_vars := hst'.hdr.cur_vars.trans hok.1.hdr.cur_vars.symm
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  refine ⟨hst', hmk', ?_⟩
  have ht := hok.2.2; unfold CongCtrlLayout at ht ⊢; rw [hsb', hcv, hsc]; exact ht

public theorem evCoreOk_of_coreState {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hst' : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs')
    (hlm' : vs'.lit_mark = vs.lit_mark) (hsb' : vs'.scratch_buf = vs.scratch_buf) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' :=
  have hmv : h'.max_vars = h.max_vars :=
    congrArg FullHdrCfg.max_vars (hok.1.hdr.cfg.symm.trans hst'.hdr.cfg)
  evCoreOk_of_coreState_lm hok hst' (by rw [hmv, hlm']; exact hok.2.1) hsb'

private theorem ev_coreState_upd_noncore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs) (hhdr : UnitHdrFrame h h')
    (hfr : h'.first_reducible = h.first_reducible) (hw : h'.wlen = h.wlen)
    (hdm : h'.dense_mode = h.dense_mode) (hcl : h'.cur_level = h.cur_level)
    (htr : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated)
    (hinc : h'.inconsistent = h.inconsistent) (hlen' : ArrLensOk h' congEvalGateArrs vs')
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htl : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) (har : vs'.arena = vs.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk)
    (hgu : vs'.glue_used = vs.glue_used)
    (hrepr : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr) :
    CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' := by
  have hcore' := cg_congDenseCore_congr (h' := h') hst.core hhdr.cfg hhdr.cur_vars hhdr.arena_len
    hfr hw hdm (hcl ▸ hst.core.cur_level_zero) htr hpr
    (hinc ▸ hst.core.witness.inconsistent_sound) hva hlv hrs htl htp hft har hwv hws
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, by rw [har, hhdr.arena_len]; exact hst.arena_refs,
    hrepr, by rw [hgu]; exact hst.glue_used23_eq⟩

private theorem ev_coreState_set_scr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs : ArrVals} {scr' : List (BitVec 32)}
    (hst : CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs) (hhdr : UnitHdrFrame h h')
    (hexl : ∀ a, expectedArrLen h' a = expectedArrLen h a)
    (hfr : h'.first_reducible = h.first_reducible) (hw : h'.wlen = h.wlen)
    (hdm : h'.dense_mode = h.dense_mode) (hcl : h'.cur_level = h.cur_level)
    (htr : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated)
    (hinc : h'.inconsistent = h.inconsistent) (hlen' : scr'.length = h'.scratch_cap.toNat) :
    CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 (vs.set .scratch_buf scr') := by
  let vs' := vs.set .scratch_buf scr'
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun _ ha => ArrVals.get_set_ne vs ha scr'
  have hlen_all : ArrLensOk h' congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs; rw [show vs'.get .scratch_buf = scr' from ArrVals.get_set_self vs _ _]; exact hlen'
    · rw [hun a hs, hexl a]; exact hst.arr_lens a ha
  exact ev_coreState_upd_noncore hst hhdr hfr hw hdm hcl htr hpr hinc hlen_all
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
    (hun .glue_used (by decide))
    (by rw [show vs'.repr = vs.repr from hun .repr (by decide), hhdr.cur_vars]; exact hst.repr_inv)

private theorem evCoreOk_upd_scr {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in scr' : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h') (hexl : ∀ a, expectedArrLen h' a = expectedArrLen h a)
    (hfr_h : h'.first_reducible = h.first_reducible) (hw : h'.wlen = h.wlen)
    (hdm : h'.dense_mode = h.dense_mode) (hcl : h'.cur_level = h.cur_level)
    (htr : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated)
    (hinc : h'.inconsistent = h.inconsistent) (hlen' : scr'.length = h'.scratch_cap.toNat)
    (hpref' : ∀ idx < g_len,
      (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]?)
    (hseq' : CongGateSeqOk maxA F_cur h'.cur_vars.toNat scr' g_len 0)
    (hin' : CongGateInSeq scr' g_len g_n 0)
    (hstr' : congGateStride (scr'[g_n + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32))
    (hht' : CongHtInv maxA F_cur h'.cur_vars.toNat scr' scr' g_len ht_off ht_sz)
    (hlay' : CongCtrlLayout h' scr' g_len ctrl_off o b t i q ht_off ht_sz)
    (hc4 : scr'[ctrl_off + 4]? = vs.scratch_buf[ctrl_off + 4]?)
    (hc8 : scr'[ctrl_off + 8]? = vs.scratch_buf[ctrl_off + 8]?)
    (hc10 : scr'[ctrl_off + 10]? = vs.scratch_buf[ctrl_off + 10]?)
    (hc11 : scr'[ctrl_off + 11]? = vs.scratch_buf[ctrl_off + 11]?)
    (hkeep' : ∀ idx < h0.scratch_cap.toNat, idx < ht_off →
      (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
      idx ≠ ctrl_off + 5 → ¬ (q ≤ idx ∧ idx < q + o) →
      ¬ (i ≤ idx ∧ idx < i + congInqWords h0.cur_vars.toNat) → scr'[idx]? = vs.scratch_buf[idx]?)
    (har' : congGateArity (scr'[g_n + 1]?.getD 0#32) ≤ congGateArity (scr0[g_n + 1]?.getD 0#32)) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h' vs0 (vs.set .scratch_buf scr') := by
  let r2 := hok.2.2; let r5 := r2.2.2.2; let r8 := r5.2.2.2
  have hst' := ev_coreState_set_scr hok.1 hhdr hexl hfr_h hw hdm hcl htr hpr hinc hlen'
  have hsb : (vs.set .scratch_buf scr').scratch_buf = scr' :=
    ArrVals.get_set_self vs .scratch_buf scr'
  have hlm : (vs.set .scratch_buf scr').lit_mark = vs.lit_mark :=
    ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vs (by decide) scr'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hhdr.cfg
  refine ⟨hst', by rw [hmv, hlm]; exact hok.2.1,
    fun idx hi hd => by rw [hsb, hpref' idx hi hd]; exact r2.1 idx hi hd, by rw [hsb]; exact hseq',
    by rw [hsb]; exact hin', by rw [hsb]; exact hstr'.trans r5.1, by rw [hsb]; exact hht',
    by rw [hsb]; exact hlay', by rw [hsb, hc4]; exact r8.1, by rw [hsb, hc8]; exact r8.2.1,
    by rw [hsb, hc10]; exact r8.2.2.1, by rw [hsb, hc11]; exact r8.2.2.2.1,
    fun idx a b c d e f => by rw [hsb, hkeep' idx a b c d e f]; exact r8.2.2.2.2.1 idx a b c d e f,
    by rw [hsb]; exact har'⟩

private theorem evCoreOk_upd_ht_region {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in scr' : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h') (hexl : ∀ a, expectedArrLen h' a = expectedArrLen h a)
    (hfr_h : h'.first_reducible = h.first_reducible) (hw : h'.wlen = h.wlen)
    (hdm : h'.dense_mode = h.dense_mode) (hcl : h'.cur_level = h.cur_level)
    (htr : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated)
    (hinc : h'.inconsistent = h.inconsistent) (hlen' : scr'.length = h'.scratch_cap.toNat)
    (hlt_ht : ∀ idx < ht_off, scr'[idx]? = vs.scratch_buf[idx]?)
    (hht' : CongHtInv maxA F_cur h'.cur_vars.toNat scr' scr' g_len ht_off ht_sz) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h' vs0 (vs.set .scratch_buf scr') := by
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hhdr.cfg
  have hlay := ev_core_lay hok
  obtain ⟨_, hqo, _, _, _, _, hqo_ht, hgl_ht, _, ho_pos, _, hql_le, hqok⟩ := ev_layout_info hlay
  have hpre : ∀ idx < g_len, scr'[idx]? = vs.scratch_buf[idx]? :=
    fun idx hi => hlt_ht idx (Nat.lt_of_lt_of_le hi hgl_ht)
  have hcj : ∀ j < 12, scr'[ctrl_off + j]? = vs.scratch_buf[ctrl_off + j]? :=
    fun j hj => hlt_ht _ (ev_ctrl_j_lt_ht hj hqo (Nat.le_trans (Nat.le_add_right q o) hqo_ht))
  have hgn1 :=
    ev_g1_lt_g_len (congGateAt_end_le (congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1))
  have hlay_out : CongCtrlLayout h' scr' g_len ctrl_off o b t i q ht_off ht_sz :=
    congCtrlLayout_same_tail (ev_congCtrlLayout_hdr hhdr.cfg hhdr.cur_vars hlay)
      (by rw [hlen', hsc, hlen]) (by rw [hcj 5 (by decide)]; exact hql_le)
      (fun j hj _ => hcj j hj) fun k hk => by
        rw [hcj 5 (by decide)] at hk
        rw [hcj 4 (by decide), hlt_ht _ (ev_q_mod_lt_ht ho_pos hqo_ht)]
        exact hhdr.cur_vars.symm ▸ hqok k hk
  exact evCoreOk_upd_scr hok hhdr hexl hfr_h hw hdm hcl htr hpr hinc hlen'
    (fun idx hi _ => hpre idx hi)
    (hhdr.cur_vars.symm ▸ congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hok.2.2.2.1)
    (congGateInSeq_frame hpre hok.2.2.2.2.1) (by rw [hpre (g_n + 1) hgn1]) hht' hlay_out
    (hcj 4 (by decide)) (hcj 8 (by decide)) (hcj 10 (by decide)) (hcj 11 (by decide))
    (fun idx _ h2 _ _ _ _ => hlt_ht idx h2) (by rw [hpre (g_n + 1) hgn1]; exact ev_core_ar hok)

public theorem evCoreOk_tmp {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in tmp' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen : tmp'.length = h.max_vars.toNat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .tmp_lits tmp') := by
  have hst := hok.1; let vs' := vs.set .tmp_lits tmp'
  have hun : ∀ a, a ≠ .tmp_lits → vs' a = vs a := fun _ ha => ArrVals.get_set_ne vs ha tmp'
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases ht : a = .tmp_lits
    · subst ht; exact hlen
    · rw [hun a ht]; exact hst.arr_lens a ha
  exact evCoreOk_of_coreState hok
    (ev_coreState_upd_noncore hst ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl rfl rfl hlen' (hun .values (by decide)) (hun .level (by decide))
      (hun .reason (by decide)) (hun .trail (by decide)) (hun .trail_pos (by decide))
      (hun .frame_trail (by decide)) (hun .arena (by decide)) (hun .watch_vec (by decide))
      (hun .watch_stk (by decide)) (hun .glue_used (by decide))
      (by rw [show vs'.repr = vs.repr from hun .repr (by decide)]; exact hst.repr_inv)) rfl rfl

public theorem evCoreOk_and_match {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in repr' : List (BitVec 32)}
    {lm' : List (BitVec 8)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hr : repr'.length = 2 * h.max_vars.toNat) (hlm : lm'.length = 2 * h.max_vars.toNat)
    (hmk : CongLitMarksClear h.max_vars.toNat lm')
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 ((vs.set .repr repr').set .lit_mark lm') := by
  have hst := hok.1; let vs' := (vs.set .repr repr').set .lit_mark lm'
  have hun : ∀ a, a ≠ .repr → a ≠ .lit_mark → vs' a = vs a := fun _ hr hl => by
    dsimp only [vs']; rw [ArrVals.get_set_ne _ hl lm', ArrVals.get_set_ne _ hr repr']
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hre : a = .repr
    · subst hre; exact hr
    · by_cases hle : a = .lit_mark
      · subst hle; exact hlm
      · rw [hun a hre hle]; exact hst.arr_lens a ha
  exact evCoreOk_of_coreState_lm hok
    (ev_coreState_upd_noncore hst ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl rfl rfl hlen' (hun .values (by decide) (by decide))
      (hun .level (by decide) (by decide)) (hun .reason (by decide) (by decide))
      (hun .trail (by decide) (by decide)) (hun .trail_pos (by decide) (by decide))
      (hun .frame_trail (by decide) (by decide)) (hun .arena (by decide) (by decide))
      (hun .watch_vec (by decide) (by decide)) (hun .watch_stk (by decide) (by decide))
      (hun .glue_used (by decide) (by decide)) hrepr)
    hmk (hun .scratch_buf (by decide) (by decide))

public theorem evCoreOk_xor_match {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat}
    {scr0 scr_in repr' mclr' : List (BitVec 32)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hr : repr'.length = 2 * h.max_vars.toNat) (hmc : mclr'.length = h.max_vars.toNat)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 ((vs.set .repr repr').set .min_clr mclr') := by
  have hst := hok.1; let vs' := (vs.set .repr repr').set .min_clr mclr'
  have hun : ∀ a, a ≠ .repr → a ≠ .min_clr → vs' a = vs a := fun _ hr hm => by
    dsimp only [vs']; rw [ArrVals.get_set_ne _ hm mclr', ArrVals.get_set_ne _ hr repr']
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hre : a = .repr
    · subst hre; exact hr
    · by_cases hme : a = .min_clr
      · subst hme; exact hmc
      · rw [hun a hre hme]; exact hst.arr_lens a ha
  exact evCoreOk_of_coreState hok
    (ev_coreState_upd_noncore hst ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl rfl rfl hlen' (hun .values (by decide) (by decide))
      (hun .level (by decide) (by decide)) (hun .reason (by decide) (by decide))
      (hun .trail (by decide) (by decide)) (hun .trail_pos (by decide) (by decide))
      (hun .frame_trail (by decide) (by decide)) (hun .arena (by decide) (by decide))
      (hun .watch_vec (by decide) (by decide)) (hun .watch_stk (by decide) (by decide))
      (hun .glue_used (by decide) (by decide)) hrepr)
    (hun .lit_mark (by decide) (by decide)) (hun .scratch_buf (by decide) (by decide))

public theorem evCoreOk_evalEquiv {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs_ee : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h')
    (hlen_ee : ArrLensOk h' congEvalEquivArrs vs_ee)
    (hcore' : CongDenseCore F0 F_cur h' vs_ee)
    (hrefs_ee : arenaClauseRefs vs_ee.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_ee.repr)
    (hq' : CongQueueCtx h' vs_ee.scratch_buf g_len ctrl_off ht_off ht_sz)
    (hlay_eq : vs_ee.scratch_buf[ctrl_off]? = some (BitVec.ofNat 32 o) ∧
      vs_ee.scratch_buf[ctrl_off + 1]? = some (BitVec.ofNat 32 b) ∧
      vs_ee.scratch_buf[ctrl_off + 2]? = some (BitVec.ofNat 32 i) ∧
      vs_ee.scratch_buf[ctrl_off + 3]? = some (BitVec.ofNat 32 q) ∧
      vs_ee.scratch_buf[ctrl_off + 4]? = vs.scratch_buf[ctrl_off + 4]? ∧
      vs_ee.scratch_buf[ctrl_off + 6]? = some (BitVec.ofNat 32 ht_off) ∧
      vs_ee.scratch_buf[ctrl_off + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
      vs_ee.scratch_buf[ctrl_off + 8]? = vs.scratch_buf[ctrl_off + 8]? ∧
      vs_ee.scratch_buf[ctrl_off + 9]? = some (BitVec.ofNat 32 t) ∧
      vs_ee.scratch_buf[ctrl_off + 10]? = vs.scratch_buf[ctrl_off + 10]? ∧
      vs_ee.scratch_buf[ctrl_off + 11]? = vs.scratch_buf[ctrl_off + 11]? ∧
      (∀ idx, idx ≠ ctrl_off + 5 → ¬ (q ≤ idx ∧ idx < q + o) →
        ¬ (i ≤ idx ∧ idx < i + congInqWords h.cur_vars.toNat) →
        vs_ee.scratch_buf[idx]? = vs.scratch_buf[idx]?))
    (hgu_ee : vs_ee.glue_used[23]? = vs.glue_used[23]?) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h' vs0 (cgOverlay congEvalEquivArrs vs_ee vs) := by
  have hst := hok.1; let r2 := hok.2.2; let r5 := r2.2.2.2; let r8 := r5.2.2.2
  have hlay := r5.2.2.1
  let vs_m := cgOverlay congEvalEquivArrs vs_ee vs
  have heq : ∀ a ∈ congEvalEquivArrs, vs_m a = vs_ee a := fun _ ha => cgOverlay_mem ha
  have hsb : vs_m.scratch_buf = vs_ee.scratch_buf := heq .scratch_buf (by decide)
  have hlm : vs_m.lit_mark = vs.lit_mark := cgOverlay_not_mem (a := .lit_mark) (by decide)
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hhdr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hhdr.cfg
  have hcv : h'.cur_vars = h.cur_vars := hhdr.cur_vars
  have hcv0 : h.cur_vars = h0.cur_vars := hst.hdr.cur_vars
  have hcore_m := cg_congDenseCore_congr hcore' rfl rfl rfl rfl rfl rfl hcore'.cur_level_zero
    rfl rfl hcore'.witness.inconsistent_sound
    (heq .values (by decide)) (heq .level (by decide)) (heq .reason (by decide))
    (heq .trail (by decide)) (heq .trail_pos (by decide)) (heq .frame_trail (by decide))
    (heq .arena (by decide)) (heq .watch_vec (by decide)) (heq .watch_stk (by decide))
  have hst_m : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs_m :=
    ⟨cgOverlay_arrLensOk hhdr.cfg hlen_ee hst.arr_lens, hcore_m, hst.hdr.trans hhdr,
      by rw [show vs_m.arena = vs_ee.arena from heq .arena (by decide), hrefs_ee]
         exact hst.arena_refs,
      by rw [show vs_m.repr = vs_ee.repr from heq .repr (by decide)]; exact hrepr',
      by rw [show vs_m.glue_used = vs_ee.glue_used from heq .glue_used (by decide), hgu_ee]
         exact hst.glue_used23_eq⟩
  let l4 := hlay_eq.2.2.2.2; let l7 := l4.2.2.2
  have hfr := l7.2.2.2.2
  obtain ⟨hgl, hqo, hoi, hit, htb', hbh', hqo_ht, _, hhs, _, hom, _, _⟩ := ev_layout_info hlay
  have hpre : ∀ idx < g_len, vs_ee.scratch_buf[idx]? = vs.scratch_buf[idx]? := fun idx hi => by
    have hic : idx < ctrl_off := Nat.lt_of_lt_of_le hi hgl
    have hiq : idx < q := Nat.lt_of_lt_of_le hic (Nat.le_trans (Nat.le_add_right _ 12) hqo)
    exact hfr idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hic (Nat.le_add_right _ 5)))
      (fun h => Nat.not_lt.mpr h.1 hiq)
      (fun h => Nat.not_lt.mpr h.1
        (Nat.lt_of_lt_of_le hiq (Nat.le_trans (Nat.le_add_right _ o) hoi)))
  have hslots : ∀ k < ht_sz, vs_ee.scratch_buf[ht_off + k]? = vs.scratch_buf[ht_off + k]? :=
    fun k _ => hfr (ht_off + k)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (ev_ctrl_j_lt_ht (by decide) hqo
        (Nat.le_trans (Nat.le_add_right q o) hqo_ht)) (Nat.le_add_right ht_off k)))
      (fun h => Nat.not_lt.mpr (Nat.le_trans hqo_ht (Nat.le_add_right ht_off k)) h.2)
      (fun h => Nat.not_lt.mpr (Nat.le_trans hit (Nat.le_trans htb' (Nat.le_trans hbh'
        (Nat.le_add_right ht_off k)))) h.2)
  have hgn1 : g_n + 1 < g_len :=
    ev_g1_lt_g_len (congGateAt_end_le (congGateSeqOk_at_of_inSeq r2.2.1 r2.2.2.1))
  have hlay_out : CongCtrlLayout h' vs_ee.scratch_buf g_len ctrl_off o b t i q ht_off ht_sz := by
    rcases hq' with hc0' | hc_cap' | ⟨o2, b2, t2, i2, q2, hlay2⟩
    · exact absurd hc0' (Nat.ne_of_gt hlay.1)
    · exact absurd (hsc ▸ hc_cap') (Nat.ne_of_lt hlay.2.1)
    · have hlay2_0 := ev_congCtrlLayout_hdr hhdr.cfg.symm hcv.symm hlay2
      have heqc : ∀ {a1 a2 : Nat}, a1 < 2 ^ 32 → a2 < 2 ^ 32 →
          BitVec.ofNat 32 a1 = BitVec.ofNat 32 a2 → a1 = a2 := fun h1 h2 hv => by
        have hv' := congrArg BitVec.toNat hv
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h2] at hv'
      have hb_lt : h.scratch_cap.toNat < 2 ^ 32 :=
        Nat.lt_trans hst.core.caps.scratch_cap_lt (by decide)
      obtain ⟨_, _, hoi2, hit2, htb2, hbh2, _, _, _, _, hom2, _, _⟩ := ev_layout_info hlay2_0
      have ho_lt : o < 2 ^ 32 := Nat.lt_of_le_of_lt hom (by decide)
      have ho2_lt : o2 < 2 ^ 32 := Nat.lt_of_le_of_lt hom2 (by decide)
      have hht_lt : ht_off < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ ht_sz) hhs) hb_lt
      have hb1_lt : b < 2 ^ 32 := Nat.lt_of_le_of_lt hbh' hht_lt
      have ht1_lt : t < 2 ^ 32 := Nat.lt_of_le_of_lt htb' hb1_lt
      have hi1_lt : i < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hit) ht1_lt
      have hq1_lt : q < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ o) hoi) hi1_lt
      have hb2_lt : b2 < 2 ^ 32 := Nat.lt_of_le_of_lt hbh2 hht_lt
      have ht2_lt : t2 < 2 ^ 32 := Nat.lt_of_le_of_lt htb2 hb2_lt
      have hi2_lt : i2 < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hit2) ht2_lt
      have hq2_lt : q2 < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ o2) hoi2) hi2_lt
      obtain ⟨e2_0, e2_1, e2_2, e2_3, e2_9⟩ := ev_layout_slots hlay2_0
      have ho_eq : o = o2 :=
        heqc ho_lt ho2_lt ((congrArg (Option.getD · 0#32) hlay_eq.1).symm.trans e2_0)
      have hb_eq : b = b2 :=
        heqc hb1_lt hb2_lt ((congrArg (Option.getD · 0#32) hlay_eq.2.1).symm.trans e2_1)
      have hi_eq : i = i2 :=
        heqc hi1_lt hi2_lt ((congrArg (Option.getD · 0#32) hlay_eq.2.2.1).symm.trans e2_2)
      have hq_eq : q = q2 :=
        heqc hq1_lt hq2_lt ((congrArg (Option.getD · 0#32) hlay_eq.2.2.2.1).symm.trans e2_3)
      have ht_eq : t = t2 :=
        heqc ht1_lt ht2_lt ((congrArg (Option.getD · 0#32) l7.2.1).symm.trans e2_9)
      subst ho_eq hb_eq hi_eq hq_eq ht_eq; exact hlay2
  refine ⟨hst_m, by rw [hmv, hlm]; exact hok.2.1,
    fun idx hi hdis => by rw [hsb, hpre idx hi]; exact r2.1 idx hi hdis,
    by rw [hcv, hsb]; exact congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) r2.2.1,
    by rw [hsb]; exact congGateInSeq_frame hpre r2.2.2.1,
    by rw [hsb, hpre (g_n + 1) hgn1]; exact r5.1,
    by rw [hcv, hsb]; exact evCongHtInv_frame_g r5.2.1 hpre hslots, by rw [hsb]; exact hlay_out,
    by rw [hsb, l4.1]; exact r8.1, by rw [hsb, l7.1]; exact r8.2.1,
    by rw [hsb, l7.2.2.1]; exact r8.2.2.1, by rw [hsb, l7.2.2.2.1]; exact r8.2.2.2.1,
    fun idx hcap_i hht_i hdis hn5 hnq hni => by
      rw [hsb, hfr idx hn5 hnq (by rwa [← hcv0] at hni)]
      exact r8.2.2.2.2.1 idx hcap_i hht_i hdis hn5 hnq hni,
    by rw [hsb, hpre (g_n + 1) hgn1]; exact r8.2.2.2.2.2⟩

public theorem evCoreOk_htRemove {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in scr' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen' : scr'.length = h.scratch_cap.toNat)
    (hfr : ∀ idx, idx < ht_off ∨ ht_off + ht_sz ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?)
    (hslots : ∀ k < ht_sz,
      scr'[ht_off + k]? = vs.scratch_buf[ht_off + k]? ∨ scr'[ht_off + k]? = some 0xFFFFFFFE#32) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf scr') := by
  obtain ⟨_, _, _, _, _, _, _, hgl_ht, _, _, _, _, _⟩ := ev_layout_info (ev_core_lay hok)
  have hpre : ∀ idx < g_len, scr'[idx]? = vs.scratch_buf[idx]? :=
    fun idx hi => hfr idx (Or.inl (Nat.lt_of_lt_of_le hi hgl_ht))
  have hht' : CongHtInv maxA F_cur h.cur_vars.toNat scr' scr' g_len ht_off ht_sz := fun k hk => by
    rcases hslots k hk with hsame | htomb
    · rw [hsame]; rcases hok.2.2.2.2.2.2.1 k hk with he | ht | ⟨hg_e, hin_e⟩
      · exact Or.inl he
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ⟨congGateAt_frame hpre hg_e, congGateInSeq_frame hpre hin_e⟩)
    · exact Or.inr (Or.inl (by rw [htomb]; rfl))
  exact evCoreOk_upd_ht_region hok ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl)
    rfl rfl rfl rfl rfl rfl rfl hlen' (fun _ hi => hfr _ (Or.inl hi)) hht'

public theorem evCoreOk_set_ht {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {slot : Nat} {gv : BitVec 32}
    (hslot : slot < ht_sz)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hgat : CongGateAt maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len gv.toNat)
    (hin_gv : CongGateInSeq vs.scratch_buf g_len gv.toNat 0) (rsz' : BitVec 64) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 (h.set_res_sz rsz') vs0
      (vs.set .scratch_buf (vs.scratch_buf.set (ht_off + slot) gv)) := by
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  obtain ⟨_, _, _, _, _, _, _, hgl_ht, hhs, _, _, _, _⟩ := ev_layout_info (ev_core_lay hok)
  have hlt_ht : ∀ idx < ht_off,
      (vs.scratch_buf.set (ht_off + slot) gv)[idx]? = vs.scratch_buf[idx]? := fun _ hi =>
    List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ slot)))
  have hht2 := evCongHtInv_frame_g (congHtInv_set_gate hok.2.2.2.2.2.2.1 hslot
    (hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hslot ht_off) hhs) hgat hin_gv)
    (fun idx hi => hlt_ht idx (Nat.lt_of_lt_of_le hi hgl_ht)) fun _ _ => rfl
  exact evCoreOk_upd_ht_region hok (h' := h.set_res_sz rsz')
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl
    (by rw [List.length_set]; exact hlen) hlt_ht hht2

public theorem evCoreOk_set_ht_tomb {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {slot : Nat}
    (hslot : slot < ht_sz)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h vs0 vs) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf (vs.scratch_buf.set (ht_off + slot) 0xFFFFFFFE#32)) := by
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, hhs, _, _, _, _⟩ := ev_layout_info (ev_core_lay hok)
  refine evCoreOk_htRemove hok (by rw [List.length_set]; exact hlen)
    (fun idx hi => List.getElem?_set_ne (hi.elim
      (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right ht_off slot)))
      (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hslot ht_off) h2))))
    fun k _ => by
      by_cases hks : k = slot
      · subst hks; exact Or.inr (List.getElem?_set_self
          (hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hslot ht_off) hhs))
      · exact Or.inl (List.getElem?_set_ne fun he => hks (Nat.add_left_cancel he).symm)

public theorem evCoreOk_rewrite_g {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in scr' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen' : scr'.length = h.scratch_cap.toNat)
    (hfr : ∀ idx, (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]?)
    (hstr' : congGateStride (scr'[g_n + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32))
    (har' : congGateArity (scr'[g_n + 1]?.getD 0#32) ≤
      congGateArity (scr0[g_n + 1]?.getD 0#32))
    (hgat' : CongGateAt maxA F_cur h.cur_vars.toNat scr' g_len g_n) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf scr') := by
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  have hlay := ev_core_lay hok
  obtain ⟨hgl, hqo, _, _, _, _, _, hgl_ht, _, _, _, hql_le, hqok⟩ := ev_layout_info hlay
  have hseq := hok.2.2.2.1; have hin := hok.2.2.2.2.1; have hstr := hok.2.2.2.2.2.1
  have hgn_bd : g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ g_len :=
    hstr ▸ congGateAt_end_le (congGateSeqOk_at_of_inSeq hseq hin)
  have hge_gl : ∀ idx, g_len ≤ idx → scr'[idx]? = vs.scratch_buf[idx]? :=
    fun idx hi => hfr idx (Or.inr (Nat.le_trans hgn_bd hi))
  have hfr_g : ∀ idx < g_len,
      (idx < g_n ∨ g_n + 2 + congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]? := fun idx _ hdis => hfr idx (hstr ▸ hdis)
  have hseq' := congGateSeqOk_replace_gate hseq hin hfr_g hstr' hgat'
  have hin' := congGateInSeq_replace_gate hseq hin hfr_g hstr' hin
  have hht1 := congHtInv_replace_gate hok.2.2.2.2.2.2.1 hseq hin hfr_g hstr' hseq'
  have hht' : CongHtInv maxA F_cur h.cur_vars.toNat scr' scr' g_len ht_off ht_sz := fun k hk => by
    rw [hge_gl (ht_off + k) (Nat.le_trans hgl_ht (Nat.le_add_right ht_off k))]; exact hht1 k hk
  have hcj : ∀ j, scr'[ctrl_off + j]? = vs.scratch_buf[ctrl_off + j]? :=
    fun j => hge_gl (ctrl_off + j) (Nat.le_trans hgl (Nat.le_add_right ctrl_off j))
  have hlay_out : CongCtrlLayout h scr' g_len ctrl_off o b t i q ht_off ht_sz :=
    congCtrlLayout_same_tail hlay (hlen'.trans hlen.symm)
      (by rw [hcj 5]; exact hql_le) (fun j _ _ => hcj j) fun k hk => by
        rw [hcj 5] at hk
        rw [hcj 4, hge_gl _ (Nat.le_trans hgl (Nat.le_trans (Nat.le_add_right ctrl_off 12)
          (Nat.le_trans hqo (Nat.le_add_right q _))))]
        exact hqok k hk
  exact evCoreOk_upd_scr hok ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl)
    rfl rfl rfl rfl rfl rfl rfl hlen' (fun idx _ hdis => hfr idx hdis)
    hseq' hin' hstr' hht' hlay_out (hcj 4) (hcj 8) (hcj 10) (hcj 11)
    (fun idx _ _ hdis _ _ _ => hfr idx hdis) har'

private theorem ev_congGarbFlag_fields (m : BitVec 32) :
    ((m ||| congGarbFlag) >>> 28 = m >>> 28) ∧
    ((m ||| congGarbFlag) &&& 0x08000000#32 = m &&& 0x08000000#32) ∧
    congGateArity (m ||| congGarbFlag) = congGateArity m ∧
    congGateStride (m ||| congGarbFlag) = congGateStride m ∧
    ((m ||| congGarbFlag) &&& congGarbFlag) ≠ 0#32 := by
  have h28 : (m ||| congGarbFlag) >>> 28 = m >>> 28 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, congGarbFlag, Nat.shiftRight_or_distrib]
    exact Nat.or_zero (m.toNat >>> 28)
  have h27 : (m ||| congGarbFlag) &&& 0x08000000#32 = m &&& 0x08000000#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& 0x08000000#32) = 0#32 from rfl, BitVec.or_zero]
  have h26m : (m ||| congGarbFlag) &&& 0x03FFFFFF#32 = m &&& 0x03FFFFFF#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& 0x03FFFFFF#32) = 0#32 from rfl, BitVec.or_zero]
  have hff : (m ||| congGarbFlag) &&& 0xFF#32 = m &&& 0xFF#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& 0xFF#32) = 0#32 from rfl, BitVec.or_zero]
  have har : congGateArity (m ||| congGarbFlag) = congGateArity m := by
    unfold congGateArity; rw [h28, h26m, hff]
  have hst : congGateStride (m ||| congGarbFlag) = congGateStride m := by
    unfold congGateStride; rw [h27, har]
  have hnz : ((m ||| congGarbFlag) &&& congGarbFlag) ≠ 0#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& congGarbFlag) = 0x04000000#32 from rfl]
    intro h0
    have h1 := congrArg (fun v : BitVec 32 => v.getLsbD 26) h0
    rw [BitVec.getLsbD_or, BitVec.getLsbD_zero,
      show (0x04000000#32 : BitVec 32).getLsbD 26 = true from rfl, Bool.or_true] at h1
    exact Bool.noConfusion h1
  exact ⟨h28, h27, har, hst, hnz⟩

public theorem evCoreOk_set_garb {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {mword : BitVec 32}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hmw : vs.scratch_buf[g_n + 1]? = some mword) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf (vs.scratch_buf.set (g_n + 1) (mword ||| congGarbFlag))) := by
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  have har_ok := ev_core_ar hok
  have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  rcases hgat with ⟨lhs, m', eff_a, h0_g, h1_g, hlhs, hbd, hst_m, hcv, ha, heff, hfl, hsent,
    hrhs, _⟩
  rcases Option.some.inj (h1_g.symm.trans hmw) with rfl
  obtain ⟨h28, h27, har, hstr, hnz⟩ := ev_congGarbFlag_fields m'
  let scr' := vs.scratch_buf.set (g_n + 1) (m' ||| congGarbFlag)
  have hne2 : ∀ k, g_n + 1 ≠ g_n + 2 + k := fun k =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (g_n + 1)) (Nat.le_add_right _ k))
  have hfr : ∀ idx, (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]? := fun _ hdis => List.getElem?_set_ne (hdis.elim
    (fun h1 => Nat.ne_of_gt (Nat.lt_succ_of_lt h1))
    (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (g_n + 1))
      (Nat.le_trans (Nat.le_add_right (g_n + 2) _) h2))))
  have hm1 : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp h1_g).1
  have hgat' : CongGateAt maxA F_cur h.cur_vars.toNat scr' g_len g_n :=
    ⟨lhs, m' ||| congGarbFlag, eff_a, (List.getElem?_set_ne (Nat.succ_ne_self g_n)).trans h0_g,
      List.getElem?_set_self hm1, hlhs, hstr.symm ▸ hbd, by rw [har, hstr]; exact hst_m,
      har.symm ▸ hcv, har.symm ▸ ha, har.symm ▸ heff, by rw [h27, h28, har]; exact hfl,
      fun hlt => (List.getElem?_set_ne (hne2 eff_a)).trans (hsent (har ▸ hlt)),
      fun k hk => by
        obtain ⟨r, hr, hne, hlt⟩ := hrhs k hk
        exact ⟨r, (List.getElem?_set_ne (hne2 k)).trans hr, hne, hlt⟩,
      fun hng => absurd hng hnz⟩
  have hstr' : congGateStride (scr'[g_n + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) := by
    rw [List.getElem?_set_self hm1, h1_g, Option.getD_some, Option.getD_some]; exact hstr
  have har' : congGateArity (scr'[g_n + 1]?.getD 0#32) ≤
      congGateArity (scr0[g_n + 1]?.getD 0#32) := by
    rw [List.getElem?_set_self hm1, Option.getD_some, har]
    rwa [h1_g, Option.getD_some] at har_ok
  exact evCoreOk_rewrite_g hok (by rw [List.length_set]; exact hlen) hfr hstr' har' hgat'

private theorem ev_clauseTrailOk_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} (htr : ClauseTrailOk F0 F_cur h vs)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htl : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) : ClauseTrailOk F0 F_cur h vs' :=
  { ext_sound := htr.ext_sound, inconsistent_sound := htr.inconsistent_sound,
    cur_level_le := htr.cur_level_le,
    trail_lits_lt := htl.symm ▸ htr.trail_lits_lt,
    trail_vars_nodup := htl.symm ▸ htr.trail_vars_nodup,
    vals_domain := hva.symm ▸ htr.vals_domain,
    vals_neg_iff := hva.symm ▸ htr.vals_neg_iff,
    trail_vals_true := by rw [hva, htl]; exact htr.trail_vals_true,
    vals_pos_on_trail := by rw [hva, hlv, htl]; exact htr.vals_pos_on_trail,
    vals_lvl_le := by rw [hva, hlv]; exact htr.vals_lvl_le,
    dec_earliest := by rw [hlv, htl, hrs]; exact htr.dec_earliest,
    levels_inhabited := by rw [hlv, htl]; exact htr.levels_inhabited,
    vals_level0_sound := by rw [hva, hlv]; exact htr.vals_level0_sound,
    trail_pos_inv := by rw [htp, htl]; exact htr.trail_pos_inv,
    vals_level0_rsn_none := by rw [hrs, hlv, hva]; exact htr.vals_level0_rsn_none,
    frame_trail_lt := hft.symm ▸ htr.frame_trail_lt,
    frame_trail_mono := hft.symm ▸ htr.frame_trail_mono,
    frame_trail_before_lt := by rw [hft, hlv, htl]; exact htr.frame_trail_before_lt }

private theorem evCoreOk_add_bin {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs vs_ab : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hpost : AddBinPost F0 F_cur h
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') vs vs_ab r) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') vs0
      (cgOverlay addBinArrs vs_ab vs) := by
  have hst := hok.1
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  let vs' := cgOverlay addBinArrs vs_ab vs
  have hcfg : h.CfgEq h' := rfl
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have heq_ab : ∀ a ∈ addBinArrs, vs' a = vs_ab a := fun _ ha => cgOverlay_mem ha
  have hne_ab : ∀ a, a ∉ addBinArrs → vs' a = vs a := fun _ ha => cgOverlay_not_mem ha
  have har' : vs'.arena = vs.arena := hne_ab .arena (by decide)
  have hft' : vs'.frame_trail = vs_ab.frame_trail :=
    (hne_ab .frame_trail (by decide)).trans (hpost.unowned_eq .frame_trail (by decide)).symm
  have hrp' : vs'.repr = vs.repr := hne_ab .repr (by decide)
  have hwv' : vs'.watch_vec = vs_ab.watch_vec := heq_ab .watch_vec (by decide)
  have hws' : vs'.watch_stk = vs_ab.watch_stk := heq_ab .watch_stk (by decide)
  have hwl' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk := by
    rcases hpost.ok with ⟨_, _, _, _, _, _, _, _, _, hwl⟩; rw [hwv', hws']; exact hwl
  have hmw' := cg_modeWatchesInv_of_watchBinExtend (h := h) (h' := h') (vs := vs) (vs' := vs')
    rfl rfl rfl har' hst.core.witness.watches hwl'
    fun l hl => by have hwe := hpost.watch_ext l hl; simpa only [hwv', hws'] using hwe
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := hpost.ok.max_vars_lt, arena_cap_lt := hst.core.bounds.arena_cap_lt,
      wcap_lt := hpost.ok.wcap_lt, cur_vars_le := hpost.ok.cur_vars_le,
      arena_len_le := hst.core.bounds.arena_len_le, wlen_le := hpost.ok.wlen_le,
      trail_end_le := hpost.ok.trail_end_le, propagated_le := hpost.ok.propagated_le }
  have htr' := ev_clauseTrailOk_congr hpost.ok.trail_ok (heq_ab .values (by decide))
    (heq_ab .level (by decide)) (heq_ab .reason (by decide)) (heq_ab .trail (by decide))
    (heq_ab .trail_pos (by decide)) hft'
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    { bounds := hdb', caps := cg_congCapBounds_of_cfgEq hst.core.caps hcfg,
      witness := coreWitnessInv_of_clauseTrailOk_lvl0 htr' hpost.ok.cur_level_zero
        (har'.symm ▸ hst.core.witness.arena) hmw' (har'.symm ▸ hst.core.witness.srch_ok),
      nodup := har'.symm ▸ hst.core.nodup, first_red_ok := har'.symm ▸ hst.core.first_red_ok,
      cur_level_zero := hpost.ok.cur_level_zero, dense_nonzero := hst.core.dense_nonzero }
  exact evCoreOk_of_coreState hok
    ⟨cgOverlay_arrLensOk hcfg hpost.ok.arr_lens hst.arr_lens, hcore', hst.hdr.trans hhdr,
      har'.symm ▸ hst.arena_refs, hrp'.symm ▸ hst.repr_inv,
      by rw [show vs'.glue_used = vs_ab.glue_used from heq_ab .glue_used (by decide),
        hpost.glue_used_23_eq]; exact hst.glue_used23_eq⟩
    (hne_ab .lit_mark (by decide)) (hne_ab .scratch_buf (by decide))

private theorem evCoreOk_oom_antsz {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h vs0 vs) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 ((h.set_oom 1#64).set_ant_sz 1#64) vs0 vs :=
  evCoreOk_of_coreState hok (ev_coreState_upd_noncore hok.1
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl hok.1.arr_lens
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hok.1.repr_inv) rfl rfl

private theorem evCoreOk_dense_prop {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs_dp : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hd : DensePropFrame h h' vs vs_dp) (hdb' : DenseHdrBounds h')
    (hlen_dp : ArrLensOk h' densePropArrs vs_dp) (hlw' : Level0WitnessInv F0 F_cur h' vs_dp)
    (hnodup' : ArenaVarsNodup h'.arena_len.toNat vs_dp.arena)
    (hte_le : h.trail_end.toNat ≤ h'.trail_end.toNat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h' vs0 (cgOverlay densePropArrs vs_dp vs) :=
  evCoreOk_of_coreState hok (cg_coreState_of_denseProp hok.1 hd hdb' hlen_dp hlw' hnodup' hte_le)
    (cgOverlay_not_mem (a := .lit_mark) (by decide))
    (cgOverlay_not_mem (a := .scratch_buf) (by decide))

/-! ## 4. Shared Sub-Block WP Lemmas -/

private theorem ev_rc_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m' : Mem 64} {r : BitVec 64}
    {chgVal : Arg Val .bool} {k : Bool → Expr Val Cont [i64]}
    (h2 : r = 2#64 → Q (2#64, ()) m')
    (hk : ∀ chg', (chg' = true ∨ chg' = chgVal.val) → wp Γ Q X (k chg') m') :
    wp Γ Q X (.let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 2, ()))⟩ fun (v2, ()) =>
      .jnz (.var v2) (.ret (.imm 2, ()))
        (.group (sig := [[.bool]]) (fun (_J, ()) => .cons (fun (p, ()) => k p) .nil) fun (J, ()) =>
          .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 1, ()))⟩ fun (v1, ()) =>
          .jnz (.var v1) (.jump J (.imm true, ())) (.jump J (chgVal, ())))) m' :=
  ev_jnz_eq (va := r) (vb := 2#64) rfl rfl (fun hc => head_wp_ret rfl (h2 hc)) fun _ =>
    wp_join_group (ts := [.bool]) (fun p m'' => (p.1 = true ∨ p.1 = chgVal.val) ∧ m'' = m')
      (fun _ p m'' h => by
        cases h.2; rw [Blocks.get_here]; exact hk p.1 h.1)
      fun _ hJ => ev_jnz_eq (va := r) (vb := 1#64) rfl rfl
        (fun _ => head_wp_jump rfl rfl (hJ (true, ()) m' ⟨Or.inl rfl, rfl⟩))
        (fun _ => head_wp_jump rfl rfl (hJ (chgVal.val, ()) m' ⟨Or.inr rfl, rfl⟩))

public theorem ev_unit_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {lit next_ep : BitVec 32} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      vs'.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evUnitExpr hp lit next_ep chgVal k) m := by
  unfold evUnitExpr
  refine head_wp_call rfl <| hUnit _ _ _ _
    ⟨F0, F_cur, h, vs, _, arrLensOk_mono congUnitFoldArrs_sub_evalGate hok.1.arr_lens,
      hok.1.core, hok.1.repr_inv, Or.inr ⟨hok.1.hdr.cur_vars ▸ hlit, hent⟩,
      ev_carve_heap congUnitFoldArrs_sub_evalGate congUnitFoldArrs_nodup hm, ?_⟩
  intro r h' vs_uf m' hcfg hlen_uf hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
    hrepr' _ hr2 hm'
  have hst' := cg_coreState_of_unitFold hok.1
    ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩ hlen_uf hdc' hrefs' hrepr'
  have hok' := evCoreOk_of_coreState hok hst'
    (cgOverlay_not_mem (a := .lit_mark) (by decide))
    (cgOverlay_not_mem (a := .scratch_buf) (by decide))
  have hm_pack := ev_overlay_heap congUnitFoldArrs_sub_evalGate congUnitFoldArrs_nodup hcfg hm'
  have htmp_eq : (cgOverlay congUnitFoldArrs vs_uf vs).tmp_lits = vs.tmp_lits :=
    cgOverlay_not_mem (a := .tmp_lits) (by decide)
  exact ev_rc_tail_wp (fun hc => hQ2 h' _ m' hok' (hr2 hc).2 hm_pack)
    fun chg' hp' => hk chg' h' _ m' hp' htmp_eq hok' hm_pack

public theorem ev_equiv_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {a b_lit next_ep : BitVec 32} {ctrl64 : BitVec 64} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctrl : ctrl64.toNat = ctrl_off)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (ha : a.toNat < 2 * h0.cur_vars.toNat) (hb : b_lit.toNat < 2 * h0.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) a.toNat b_lit.toNat)
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      vs'.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evEquivExpr hp ctrl64 a b_lit next_ep chgVal k) m := by
  subst hctrl; unfold evEquivExpr
  refine head_wp_call rfl <| hEquiv _ _ _ _
    ⟨F0, F_cur, h, vs, g_len, ht_off, ht_sz, _,
      arrLensOk_mono congEvalEquivArrs_sub_evalGate hok.1.arr_lens, hok.1.core, hok.1.repr_inv,
      hok.1.hdr.cur_vars ▸ ha, hok.1.hdr.cur_vars ▸ hb, heqv,
      Or.inr (Or.inr ⟨o, b, t, i, q, ev_core_lay hok⟩),
      ev_carve_heap congEvalEquivArrs_sub_evalGate congEvalEquivArrs_nodup hm, ?_⟩
  intro r h' vs_ee m' hcfg hlen_ee hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
    hrepr' hq' _ hlay_eq _ hr2 hgu' hm'
  have hok' := evCoreOk_evalEquiv hok ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩
    hlen_ee hdc' hrefs' hrepr' hq' (hlay_eq o b t i q (ev_core_lay hok)) hgu'
  let vs' := cgOverlay congEvalEquivArrs vs_ee vs
  have hm_pack := ev_overlay_heap congEvalEquivArrs_sub_evalGate congEvalEquivArrs_nodup hcfg hm'
  have htmp_eq : vs'.tmp_lits = vs.tmp_lits := cgOverlay_not_mem (a := .tmp_lits) (by decide)
  exact ev_rc_tail_wp (fun hc => hQ2 h' vs' m' hok' (hr2 hc).2 hm_pack)
    fun chg' hp' => hk chg' h' vs' m' hp' htmp_eq hok' hm_pack

private theorem ev_add_bin_tail_wp (Γ : Env) {hp : BitVec 64} {h1 : FullHdr} {r1 : BitVec 64}
    {ch_in : Arg Val .bool} {R_tail : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jg1 : Cont [.bool]} (hm : (Eq (h1.At hp) ⋆ R_tail) m1)
    (h_oom : ∀ m', (Eq (((h1.set_oom 1#64).set_ant_sz 1#64).At hp) ⋆ R_tail) m' →
      Jg1 (ch_in.val, ()) m')
    (h_dp : ∀ Jg2 : Cont [.bool], (∀ ch'' mj, Jg1 (ch'', ()) mj → Jg2 (ch'', ()) mj) →
      wp Γ Q X (.call "kissat_dense_propagate" (as := [i64]) (bs := [.bool])
        (.var hp, ()) fun (rp, ()) =>
        .jnz (.var rp) (.jump Jg2 (.imm true, ())) (.ret (.imm 2, ()))) m1)
    (h_else : Jg1 (ch_in.val, ()) m1) :
    wp Γ Q X (evCmp64 .eq (.var r1) (.imm 2) fun v2 => .jnz (.var v2) (
      evL2 (.add i64) (.var hp) (.imm 760) fun vo => .store (t := i64) (.imm 1) (.var vo) (
      evL2 (.add i64) (.var hp) (.imm 1136) fun va => .store (t := i64) (.imm 1) (.var va) (
      .jump Jg1 (ch_in, ()) )) ) (
      .group (sig := [[.bool]]) (fun (_Jg2, ()) =>
        .cons (fun (ch'', ()) => .jump Jg1 (.var ch'', ())) .nil) fun (Jg2, ()) =>
      evCmp64 .eq (.var r1) (.imm 1) fun v1 => .jnz (.var v1) (
      .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (.var hp, ()) fun (rp, ()) =>
      .jnz (.var rp) (.jump Jg2 (.imm true, ())) (.ret (.imm 2, ())) ) (
      .jump Jg2 (ch_in, ()) ) )) m1 := by
  refine ev_jnz_eq (va := r1) (vb := 2#64) rfl rfl
    (fun _ => ev_wp_st_hdr_eq (by decide) h1.slice_oom (h1.set_oom_toBytes 1#64) hm fun m2 hm2 =>
      ev_wp_st_hdr_eq (by decide) (h1.set_oom 1#64).slice_ant_sz
        ((h1.set_oom 1#64).set_ant_sz_toBytes 1#64) hm2 fun m3 hm3 =>
        head_wp_jump rfl rfl (h_oom m3 hm3)) fun _ =>
    wp_join_group (ts := [.bool]) (fun p mj => Jg1 p mj)
      (fun _ p mj h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl h)
      fun Jg2 hJg2 => ev_jnz_eq (va := r1) (vb := 1#64) rfl rfl
        (fun _ => h_dp Jg2 fun ch'' mj h => hJg2 (ch'', ()) mj h)
        (fun _ => head_wp_jump rfl rfl (hJg2 (ch_in.val, ()) m1 h_else))

private theorem ev_add_bin_step_wp (Γ : Env)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {lhs : BitVec 32} {imm : BitVec 32} {ch_in : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (himm_lt : imm.toNat < vs.tmp_lits.length)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[imm.toNat]'himm_lt).toNat]))
    (himm_bv : (BitVec.signExtend 64 imm).toNat = imm.toNat)
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = ch_in.val) →
      vs'.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evAddBinStepExpr hp h.tmp_lits lhs imm ch_in k) m := by
  unfold evAddBinStepExpr
  refine head_wp_xor rfl rfl <| head_wp_sext rfl (by decide) <|
    ev_wp_ld32 himm_bv (ev_ld_tmp hm himm_lt) <| head_wp_call rfl <| hAddBin _ _ _ _
      ⟨F0, F_cur, h, vs, _, cg_addBinOk_of_core hok.1.core.bounds
        (arrLensOk_mono addBinArrs_sub_evalGate hok.1.arr_lens) hok.1.core.witness
        hok.1.core.cur_level_zero,
        ⟨F_cur, h.arena_len.toNat, vs.arena, hok.1.core.witness.watches⟩, fun _ _ => hent,
        ev_carve_heap addBinArrs_sub_evalGate addBinArrs_nodup hm, ?_⟩
  intro r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs_ab m_ab h_ab
    hpost hm_ab'
  have hok_ab := evCoreOk_add_bin hok hpost
  let vs_m := cgOverlay addBinArrs vs_ab vs
  have hm_m : EvHeap h_ab hp vs_m R m_ab :=
    ev_overlay_heap addBinArrs_sub_evalGate addBinArrs_nodup rfl hm_ab'
  have htmp_m : vs_m.tmp_lits = vs.tmp_lits := cgOverlay_not_mem (a := .tmp_lits) (by decide)
  refine ev_jnz_eq (va := r) (vb := 20#64) rfl rfl
    (fun hc => head_wp_ret rfl (hQ2 h_ab vs_m m_ab hok_ab (hpost.on_20 hc).1 hm_m)) fun _ =>
    wp_join_group (ts := [.bool])
      (fun p m_g => (p.1 = true ∨ p.1 = ch_in.val) ∧ ∃ h_g vs_g, vs_g.tmp_lits = vs.tmp_lits ∧
        EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h_g vs0 vs_g ∧ EvHeap h_g hp vs_g R m_g)
      (fun _ p m_g h => by
        obtain ⟨hc', h_g, vs_g, htm_g, hok_g, hm_g⟩ := h
        rw [Blocks.get_here]; exact hk p.1 h_g vs_g m_g hc' htm_g hok_g hm_g) fun _ hJg1 => ?_
  refine ev_add_bin_tail_wp Γ (R_tail := ArrSet h_ab congEvalGateArrs vs_m ⋆ R)
    (sep_assoc (Eq (h_ab.At hp)) (ArrSet h_ab congEvalGateArrs vs_m) R ▸
      (show (Eq (h_ab.At hp) ⋆ ArrSet h_ab congEvalGateArrs vs_m ⋆ R) m_ab from hm_m))
    (fun m' hm' => ?_) (fun Jg2 hJg2 => ?_)
    (hJg1 (ch_in.val, ()) m_ab ⟨Or.inr rfl, h_ab, vs_m, htmp_m, hok_ab, hm_m⟩)
  · have hm_oom : EvHeap ((h_ab.set_oom 1#64).set_ant_sz 1#64) hp vs_m R m' := by
      unfold EvHeap; rw [← ArrSet.congr_hdr (as := congEvalGateArrs) (vs := vs_m)
        (rfl : h_ab.CfgEq ((h_ab.set_oom 1#64).set_ant_sz 1#64)), sep_assoc]; exact hm'
    exact hJg1 (ch_in.val, ()) m' ⟨Or.inr rfl, _, vs_m, htmp_m, evCoreOk_oom_antsz hok_ab, hm_oom⟩
  · refine head_wp_call rfl <| hDenseProp _ _ _ _
      ⟨h_ab, F0, F_cur, vs_m, _, hok_ab.1.core.bounds,
        arrLensOk_mono densePropArrs_sub_evalGate hok_ab.1.arr_lens,
        hok_ab.1.core.witness.toLevel0 hok_ab.1.core.cur_level_zero, hok_ab.1.core.nodup,
        hok_ab.1.core.dense_nonzero,
        ev_carve_heap densePropArrs_sub_evalGate densePropArrs_nodup hm_m, ?_⟩
    intro ok_dp h_dp vs_dp m_dp hd_dp hdb_dp hlen_dp hlw_dp hnd_dp hte_dp _ hno hm_dp'
    have hok_dp := evCoreOk_dense_prop hok_ab hd_dp hdb_dp hlen_dp hlw_dp hnd_dp hte_dp
    let vs_dp_m := cgOverlay densePropArrs vs_dp vs_m
    have hm_dp_pack := ev_overlay_heap densePropArrs_sub_evalGate densePropArrs_nodup
      hd_dp.hdr.cfg hm_dp'
    have htmp_dp : vs_dp_m.tmp_lits = vs.tmp_lits :=
      (cgOverlay_not_mem (a := .tmp_lits) (by decide)).trans htmp_m
    exact head_wp_jnz (vc := ok_dp) rfl
      (fun _ => head_wp_jump rfl rfl <| hJg2 true m_dp <| hJg1 (true, ()) m_dp
        ⟨Or.inl rfl, h_dp, vs_dp_m, htmp_dp, hok_dp, hm_dp_pack⟩)
      (fun hc => head_wp_ret rfl (hQ2 h_dp vs_dp_m m_dp hok_dp (hno hc).1 hm_dp_pack))

public theorem ev_finish_wp (Γ : Env)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp g : BitVec 64} {m : Mem 64}
    {lhs : BitVec 32} {is_rehash ite_rw_and chg keep : Bool}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hgn : g.toNat = g_n)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hbin : keep = true → ite_rw_and = true → is_rehash = false →
      lhs.toNat < 2 * h0.cur_vars.toNat ∧ 2 ≤ h.max_vars.toNat ∧
      (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[0]?.getD 0#32).toNat]) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[1]?.getD 0#32).toNat]))
    (hm : EvHeap h hp vs R m)
    (hQ : ∀ (r : BitVec 64) h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (evFinishExpr hp g h.scratch_buf h.tmp_lits lhs is_rehash ite_rw_and chg keep) m := by
  subst hgn; unfold evFinishExpr
  have hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hok.1.arr_lens .scratch_buf (by decide)
  have hbd_2 := Nat.le_trans (Nat.le_add_right (g.toNat + 2) _)
    (congGateAt_end_le (congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1))
  let P537 : Tup Val [.bool] → Mem 64 → Prop := fun _ mf => ∃ hf vsf,
    EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hf vs0 vsf ∧ EvHeap hf hp vsf R mf
  refine wp_join_group (ts := [.bool]) P537 (fun _ p mf h => by
    obtain ⟨hf, vsf, hokf, hmf⟩ := h; rw [Blocks.get_here]
    refine ev_wp_hdr (by decide) hf.slice_inconsistent hmf <|
      ev_jnz_ne (va := hf.inconsistent) (vb := 0#64) rfl rfl
        (fun hc => head_wp_ret rfl <| hQ 2#64 hf vsf mf hokf (fun _ => trivial)
          (fun _ => cg_unsat_of_inconsistent hokf.1.core.witness hc) hmf) fun _ =>
      wp_join_group (ts := [i64]) (fun b1 mc => b1.1 = (if p.1 then 1#64 else 0#64) ∧ mc = mf)
        (fun _ b1 mc h1 => by
          cases h1.2; rw [Blocks.get_here]
          exact wp_join_group (ts := [i64])
            (fun b4 md => b4.1 = (if keep then 4#64 else 0#64) ∧ md = mf)
            (fun _ b4 md h4 => by
              cases h4.2; rw [Blocks.get_here]; refine head_wp_or rfl rfl <| head_wp_ret rfl ?_
              have h0_and : ((b1.1 ||| b4.1) &&& 2#64) = 0#64 := by
                rw [h1.1, h4.1]; exact ev_b14_and2 p.1 keep
              exact hQ _ hf vsf mf hokf (fun _ => trivial) (fun h => absurd h0_and h) hmf)
            fun _ hJ7 => head_wp_jnz (vc := keep) rfl
              (fun hk => head_wp_jump rfl rfl (hJ7 (4#64, ()) mf ⟨by rw [hk]; rfl, rfl⟩))
              (fun hk => head_wp_jump rfl rfl (hJ7 (0#64, ()) mf ⟨by rw [hk]; rfl, rfl⟩)))
        fun _ hJ6 => head_wp_jnz (vc := p.1) rfl
          (fun hp1 => head_wp_jump rfl rfl (hJ6 (1#64, ()) mf ⟨by rw [hp1]; rfl, rfl⟩))
          (fun hp1 => head_wp_jump rfl rfl (hJ6 (0#64, ()) mf ⟨by rw [hp1]; rfl, rfl⟩)))
    fun _ hJ537 => ?_
  have hQ2_f : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m' :=
    fun h' vs' m' hok' huns hm' => hQ 2#64 h' vs' m' hok' (fun _ => trivial) (fun _ => huns) hm'
  cases keep
  · refine head_wp_jnz rfl (fun h => absurd h (by decide)) fun _ => ?_
    have hlay := ev_core_lay hok
    have hidx_cap : g.toNat + 1 < h.scratch_cap.toNat :=
      Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_trans hbd_2 hlay.2.2.2.1)) hlay.2.1
    have hidx_lt : g.toNat + 1 < vs.scratch_buf.length := hsc_len.symm ▸ hidx_cap
    have hidx_eq : (g + 1#64).toNat = g.toNat + 1 := ev_add64 (b := 1#64)
      (Nat.lt_trans (Nat.lt_trans hidx_cap hok.1.core.caps.scratch_cap_lt) (by decide))
    let mv := vs.scratch_buf[g.toNat + 1]'hidx_lt
    have hs := ev_st_scr hm hidx_lt (mv ||| 67108864#32)
    have ha := ev_addr4 h.scratch_buf (g + 1#64) hidx_eq
    refine head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_add rfl rfl <| ev_wp_ld32 hidx_eq (ev_ld_scr hm hidx_lt) <| head_wp_or rfl rfl <|
      ⟨ha.symm ▸ hs.1, head_wp_jump rfl rfl <| hJ537 (chg, ()) _ ⟨h, _,
        evCoreOk_set_garb (mword := mv) hok (List.getElem?_eq_getElem hidx_lt), ha.symm ▸ hs.2⟩⟩
  · refine head_wp_jnz rfl (fun _ => ?_) (fun h => absurd h (by decide))
    refine wp_join_group (ts := [.bool]) P537
      (fun _ p mf hmf => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ537 p mf hmf))
      fun _ hJ538 => ?_
    cases ite_rw_and
    · exact head_wp_jnz rfl (fun h => absurd h (by decide)) fun _ =>
        head_wp_jump rfl rfl (hJ538 (chg, ()) m ⟨h, vs, hok, hm⟩)
    · refine head_wp_jnz rfl (fun _ => ?_) (fun h => absurd h (by decide))
      cases is_rehash
      · refine head_wp_jnz rfl (fun h => absurd h (by decide)) fun _ => ?_
        obtain ⟨_, hmv2, _, _, he0, he1⟩ := hbin rfl rfl rfl
        have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
        have h0_tl : 0 < vs.tmp_lits.length := htl_len.symm ▸ Nat.lt_of_lt_of_le (by decide) hmv2
        have h1_tl : 1 < vs.tmp_lits.length := htl_len.symm ▸ Nat.lt_of_lt_of_le (by decide) hmv2
        have he0' : (cnfOfClauses F_cur).EntailsClause
            (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[0]'h0_tl).toNat]) := by
          rwa [List.getElem?_eq_getElem h0_tl, Option.getD_some] at he0
        have he1' : (cnfOfClauses F_cur).EntailsClause
            (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[1]'h1_tl).toNat]) := by
          rwa [List.getElem?_eq_getElem h1_tl, Option.getD_some] at he1
        refine ev_add_bin_step_wp Γ hAddBin hDenseProp hok h0_tl he0' rfl hm hQ2_f
          fun chg1 h1 vs1 m1 _ htm1 hok1 hm1 => ?_
        have h1_tl1 : 1 < vs1.tmp_lits.length := htm1.symm ▸ h1_tl
        have he1_1 : (cnfOfClauses F_cur).EntailsClause
            (cnfClause [(lhs ^^^ 1#32).toNat, (vs1.tmp_lits[1]'h1_tl1).toNat]) := by
          revert h1_tl1; rw [htm1]; intro _; exact he1'
        have htm_eq : h1.tmp_lits = h.tmp_lits :=
          (congrArg FullHdrCfg.tmp_lits hok1.1.hdr.cfg).trans
            (congrArg FullHdrCfg.tmp_lits hok.1.hdr.cfg).symm
        rw [← htm_eq]
        exact ev_add_bin_step_wp Γ hAddBin hDenseProp hok1 h1_tl1 he1_1 rfl hm1 hQ2_f
          fun chg2 h2 vs2 m2 _ _ hok2 hm2 =>
            head_wp_jump rfl rfl (hJ538 (chg2, ()) m2 ⟨h2, vs2, hok2, hm2⟩)
      · exact head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ538 (chg, ()) m ⟨h, vs, hok, hm⟩))
          fun h => absurd h (by decide)

public theorem ev_subst_else_if_wp (Γ : Env) {m : Mem 64} {r mode dst : BitVec 32}
    {J : Cont [i32]} {Q : Post [i64]} {X : XPost}
    (hJ : J ((if r = mode then dst else if r = mode ^^^ 1#32 then dst ^^^ 1#32 else r), ()) m) :
    wp Γ Q X (evSubstElseIfExpr r mode dst J) m := by
  unfold evSubstElseIfExpr
  refine ev_jnz_eq (va := r) (vb := mode) rfl rfl
    (fun hc => head_wp_jump rfl rfl (by rwa [ite_eq_left hc] at hJ)) fun hne1 =>
    wp_join_group (ts := [i32])
      (fun p mj => mj = m ∧ p.1 = if r = mode ^^^ 1#32 then dst ^^^ 1#32 else r)
      (fun _ p mj h => by
        cases h.1; rw [Blocks.get_here]; exact head_wp_jump rfl rfl
          (by rw [h.2]; rwa [ite_eq_right hne1] at hJ))
      fun _ hJ1 => head_wp_xor rfl rfl <| ev_jnz_eq (va := r) (vb := mode ^^^ 1#32) rfl rfl
        (fun hc => head_wp_xor rfl rfl <| head_wp_jump rfl rfl
          (hJ1 (dst ^^^ 1#32, ()) m ⟨rfl, by rw [ite_eq_left hc]⟩))
        (fun hc => head_wp_jump rfl rfl (hJ1 (r, ()) m ⟨rfl, by rw [ite_eq_right hc]⟩))

public theorem ev_subst_is_simp_wp (Γ : Env) {m : Mem 64} {is_simp : Bool}
    {r mode dst : BitVec 32} {J : Cont [i32]} {Q : Post [i64]} {X : XPost}
    (hJ : J ((if is_simp = false ∧ r = mode then dst
              else if is_simp = false ∧ r = mode ^^^ 1#32 then dst ^^^ 1#32 else r), ()) m) :
    wp Γ Q X (evSubstIsSimpExpr is_simp r mode dst J) m := by
  unfold evSubstIsSimpExpr
  cases is_simp
  · refine head_wp_jnz rfl (fun h => absurd h (by decide)) fun _ =>
      wp_join_group (ts := [i32])
        (fun p mj => mj = m ∧
          p.1 = if r = mode then dst else if r = mode ^^^ 1#32 then dst ^^^ 1#32 else r)
        (fun _ p mj h => by
          cases h.1; rw [Blocks.get_here]; refine head_wp_jump rfl rfl ?_
          rw [h.2]; simp only [true_and] at hJ; exact hJ)
        fun _ hJ1 => ev_subst_else_if_wp Γ (hJ1 _ m ⟨rfl, rfl⟩)
  · refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl ?_) (fun h => absurd h (by decide))
    simp only [Bool.true_eq_false, false_and, ↓reduceIte] at hJ; exact hJ

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
