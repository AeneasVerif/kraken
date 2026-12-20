/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitMatrixHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Proofs.Clause LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 0. Pure `Nat`/`BitVec`/`FullHdr` & Separation Micro-Kit -/

private theorem cw_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem cw_div2_lt {a b : Nat} (h : a < 2 * b) : a / 2 < b := Nat.div_lt_of_lt_mul h
private theorem cw_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnl : ¬(a < b)) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnl)
private theorem cw_lt_of_add3_le {a k len n : Nat} (hk : k < len) (h : a + 3 + len ≤ n) :
    a + 3 + k < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (a + 3)) h
private theorem cw_2mul_add1_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * l + 1)) h1
private theorem cw_div2_eq_cases {l v : Nat} (h : l / 2 = v) : l = 2 * v ∨ l = 2 * v + 1 := by
  have hdm := Nat.div_add_mod l 2; rw [h] at hdm
  rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
  · rw [h0, Nat.add_zero] at hdm; exact Or.inl hdm.symm
  · rw [h1] at hdm; exact Or.inr hdm.symm
private theorem cw_mul_add_lt_4mul {c sc q : Nat} (hc : c < 4) (hq : q < sc) :
    c * sc + q < 4 * sc :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq (c * sc))
    (Nat.succ_mul c sc ▸ Nat.mul_le_mul_right sc hc)
private theorem cw_add_lt_4mul {sc q : Nat} (hq : q < sc) : sc + q < 4 * sc := by
  have h := cw_mul_add_lt_4mul (c := 1) (by decide) hq; rwa [Nat.one_mul] at h
private theorem cw_add2_lt_u32 {ncr k nl : Nat} (hk : k ≤ nl) (hu : ncr + 3 + nl < 2 ^ 32) :
    k + 2 < 2 ^ 32 :=
  Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_right hk 2)
    (Nat.add_lt_add_left (by decide : 2 < 3) nl))
    (by rw [Nat.add_comm nl 3]; exact Nat.add_le_add_right (Nat.le_add_left 3 ncr) nl)) hu
private theorem cw_mul32_c (c : Nat) {a : BitVec 32} (hc : c < 2 ^ 32) (h : c * a.toNat < 2 ^ 32) :
    (BitVec.ofNat 32 c * a).toNat = c * a.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]
private theorem cw_ar_off (cref j : BitVec 32) :
    ((BitVec.setWidth 64 cref + 3#64) + BitVec.setWidth 64 j).toNat = cref.toNat + 3 + j.toNat := by
  have h1 : (BitVec.setWidth 64 cref).toNat + 3 < 2 ^ 64 := by
    rw [Common.bv32_setWidth64_toNat]
    exact Nat.lt_trans (Nat.add_lt_add_right cref.isLt 3) (by decide)
  have h2 : (BitVec.setWidth 64 cref + 3#64).toNat = cref.toNat + 3 := by
    rw [Common.bv64_add3_toNat h1, Common.bv32_setWidth64_toNat]
  rw [Common.bv64_add_u32_toNat (by
    rw [h2]; exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right cref.isLt 3) j.isLt)
      (by decide)), h2]
private theorem cw_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl
private theorem cw_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  rw [cw_addr_u64, Common.bv32_setWidth64_toNat]
private theorem cw_u32_copy_addr (ar_p ncr : BitVec 64) (k : BitVec 32) :
    ar_p + (ncr + 3#64) * 4#64 + BitVec.setWidth 64 k * 4#64 =
      ar_p + BitVec.ofNat 64 (i32.bytes * (ncr.toNat + 3 + k.toNat)) := by
  have h := u64_copy_addr_eq ar_p (off := ncr.toNat) (k := k.toNat) k.isLt
  rw [show BitVec.signExtend 64 0#32 * 8#64 = 0#64 by decide, BitVec.add_zero,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat] at h; exact h
private theorem cw_get_eq (xs : List (BitVec 32)) {i : Nat} (hi : i < xs.length) :
    xs[i] = xs[i]?.getD 0#32 := by rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem take_one_set_zero {α : Type} (xs : List α) (v : α) (h : 0 < xs.length) :
    List.take 1 (xs.set 0 v) = [v] := by
  cases xs with | nil => exact absurd h (Nat.lt_irrefl 0) | cons _ _ => rfl
private theorem cw_set_wusable_self (h : FullHdr) : h.set_wusable h.wusable = h :=
  FullHdr.toBytes_inj (by
    rw [← FullHdr.set_wusable_toBytes, ← FullHdr.slice_wusable]
    change h.toBytes.take 464 ++ (h.toBytes.drop 464).take 8 ++ h.toBytes.drop (464 + 8) = _
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop])
private theorem cw_set_wusable_over (h : FullHdr) (v1 v2 : BitVec 64) :
    (h.set_wusable v1).set_wusable v2 = h.set_wusable v2 :=
  FullHdr.toBytes_inj (by
    rw [← FullHdr.set_wusable_toBytes, ← FullHdr.set_wusable_toBytes, ← FullHdr.set_wusable_toBytes]
    have hlen : 464 + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ (by decide)
    have h1 : (h.toBytes.take 464).length = 464 :=
      List.length_take_of_le (Nat.le_trans (by decide : 464 ≤ 464 + 8) hlen)
    have h12 : (h.toBytes.take 464 ++ Int.toBytes 8 v1.toInt).length = 464 + 8 := by
      rw [List.length_append, h1, Int.toBytes_length]
    change (h.toBytes.take 464 ++ Int.toBytes 8 v1.toInt ++ h.toBytes.drop (464 + 8)).take 464 ++
      Int.toBytes 8 v2.toInt ++
      (h.toBytes.take 464 ++ Int.toBytes 8 v1.toInt ++ h.toBytes.drop (464 + 8)).drop (464 + 8) = _
    rw [List.append_assoc (h.toBytes.take 464), List.take_left' h1, ← List.append_assoc,
      List.drop_left' h12])
private theorem cw_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem cw_sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    ((A ⋆ B) ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem cw_sep_comm {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) : (B ⋆ A) m :=
  sep_comm A B ▸ h
private theorem cw_sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ A ⋆ C) m := sep_mono (fun _ => cw_sep_comm) h
private theorem cw_p3_meta {cv mv al scap bk mn cur : Nat} {sc q : BitVec 32}
    {ar sb : List (BitVec 32)} (hinv : Phase3Inv cv mv al sc.toNat scap bk mn cur ar sb)
    (hu : scap < 2 ^ 32) {c : Nat} (hc : c < 4) (hq : q.toNat < sc.toNat) :
    c * sc.toNat + q.toNat < sb.length ∧
      (BitVec.ofNat 32 c * sc + q).toNat = c * sc.toNat + q.toNat := by
  have hlt : c * sc.toNat + q.toNat < sb.length :=
    hinv.sb_len.symm ▸ Nat.lt_of_lt_of_le (cw_mul_add_lt_4mul hc hq) hinv.sc4_le
  have hcm := cw_mul32_c c (a := sc) (Nat.lt_trans hc (by decide)) <| Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_right sc.toNat (Nat.le_of_lt hc)) hinv.sc4_le) hu
  refine ⟨hlt, ?_⟩
  rw [Common.bv32_add_toNat (by rw [hcm]; exact Nat.lt_trans (hinv.sb_len ▸ hlt) hu), hcm]

/-! ## 1. Bundled `CommitState` Invariant and Transitions -/

/-- Full invariant bundle matching every postcondition of `factorCommitSpec`. -/
public structure CommitState (F0 : Std.Internal.Sat.CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) : Prop where
  rel : CommitHdrRel h0 h
  bounds : FactorHdrBounds h
  lens : ArrLensOk h factorCommitArrs vs
  wit : FactorWitnessInv F0 F_cur h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  mrk : MrkZero h vs
  dense : h.dense_mode ≠ 0#64
  cv_le : h0.cur_vars.toNat ≤ h.cur_vars.toNat
  al_le : h0.arena_len.toNat ≤ h.arena_len.toNat
  refs_mono : ∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
    r ∈ arenaClauseRefs vs.arena h.arena_len.toNat
  te_le : h0.trail_end.toNat ≤ h.trail_end.toNat
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?

private theorem cs_arr {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs' : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (hl' : ArrLensOk h factorCommitArrs vs') (har : vs'.arena = vs.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk)
    (hv : vs'.values = vs.values) (htr : vs'.trail = vs.trail) (hlv : vs'.level = vs.level)
    (htp : vs'.trail_pos = vs.trail_pos) (hrs : vs'.reason = vs.reason)
    (hgu : vs'.glue_used[23]? = vs.glue_used[23]?)
    (hmrk : ∀ v < h.max_vars.toNat, vs'.mark[v]? = vs.mark[v]?) :
    CommitState F0 F_cur h0 vs0 h vs' :=
  ⟨st.rel, st.bounds, hl', factorWitnessInv_update_watches st.wit st.wit.cur_level_zero rfl rfl rfl
    rfl har hv htr hlv htp hrs (by rw [har, hwv, hws]; exact st.wit.watches),
    har.symm ▸ st.nodup, mrkZero_of_rel (commitHdrRel_refl h) st.mrk hmrk, st.dense, st.cv_le,
    st.al_le, har.symm ▸ st.refs_mono, st.te_le, hgu.trans st.gu23⟩
public theorem commitState_set_wsort {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.wsort.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .wsort xs) :=
  cs_arr st (arrLensOk_set_same_len st.lens hlen) rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
public theorem commitState_set_flags {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.flags.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .flags xs) :=
  cs_arr st (arrLensOk_set_same_len st.lens hlen) rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
public theorem commitState_set_glue_used {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.glue_used.length)
    (h23 : xs[23]? = vs.glue_used[23]?) :
    CommitState F0 F_cur h0 vs0 h (vs.set .glue_used xs) :=
  cs_arr st (arrLensOk_set_same_len st.lens hlen) rfl rfl rfl rfl rfl rfl rfl rfl h23 fun _ _ => rfl
public theorem commitState_set_repr {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.repr.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .repr xs) :=
  cs_arr st (arrLensOk_set_same_len st.lens hlen) rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
public theorem commitState_set_tmp_lits {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.tmp_lits.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .tmp_lits xs) :=
  cs_arr st (arrLensOk_set_same_len st.lens hlen) rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
public theorem commitState_set_scratch_buf {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {xs : List (BitVec 32)} (hlen : xs.length = vs.scratch_buf.length) :
    CommitState F0 F_cur h0 vs0 h (vs.set .scratch_buf xs) :=
  cs_arr st (arrLensOk_set_same_len st.lens hlen) rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
private theorem cs_hdr {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (hr' : CommitHdrRel h h') (hb' : FactorHdrBounds h') (hcl : h'.cur_level = h.cur_level)
    (hcv : h'.cur_vars = h.cur_vars) (hinc : h'.inconsistent = h.inconsistent)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hdm : h'.dense_mode = h.dense_mode) : CommitState F0 F_cur h0 vs0 h' vs :=
  ⟨commitHdrRel_trans st.rel hr', hb', arrLensOk_of_commitRel hr' st.lens fun _ _ => rfl,
    factorWitnessInv_hdr_update st.wit (hcl.trans st.wit.cur_level_zero) hcv hinc hal hwl hte,
    hal.symm ▸ st.nodup, mrkZero_hdr hr' st.mrk, hdm.symm ▸ st.dense, hcv.symm ▸ st.cv_le,
    hal.symm ▸ st.al_le, hal.symm ▸ st.refs_mono, hte.symm ▸ st.te_le, st.gu23⟩
public theorem commitState_set_oom {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (v : BitVec 64) : CommitState F0 F_cur h0 vs0 (h.set_oom v) vs :=
  cs_hdr st (commitHdrRel_set_oom (commitHdrRel_refl h) v)
    (factorHdrBounds_set_oom st.bounds v) rfl rfl rfl rfl rfl rfl rfl
public theorem commitState_set_num_binary {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (v : BitVec 64) : CommitState F0 F_cur h0 vs0 (h.set_num_binary v) vs :=
  cs_hdr st (commitHdrRel_set_num_binary (commitHdrRel_refl h) v)
    (factorHdrBounds_set_num_binary st.bounds v) rfl rfl rfl rfl rfl rfl rfl
public theorem commitState_set_arena_garbage {F0 : Std.Internal.Sat.CNF Nat}
    {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (st : CommitState F0 F_cur h0 vs0 h vs) (v : BitVec 64) :
    CommitState F0 F_cur h0 vs0 (h.set_arena_garbage v) vs :=
  cs_hdr st (commitHdrRel_set_arena_garbage (commitHdrRel_refl h) v)
    (factorHdrBounds_set_arena_garbage st.bounds v) rfl rfl rfl rfl rfl rfl rfl
public theorem commitState_set_num_irred {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (v : BitVec 64) : CommitState F0 F_cur h0 vs0 (h.set_num_irred v) vs :=
  cs_hdr st (commitHdrRel_set_num_irred (commitHdrRel_refl h) v)
    (factorHdrBounds_set_num_irred st.bounds v) rfl rfl rfl rfl rfl rfl rfl
public theorem commitState_set_bva_cnt {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (v : BitVec 64) : CommitState F0 F_cur h0 vs0 (h.set_bva_cnt v) vs :=
  cs_hdr st (commitHdrRel_set_bva_cnt (commitHdrRel_refl h) v)
    (factorHdrBounds_set_bva_cnt st.bounds v) rfl rfl rfl rfl rfl rfl rfl

public theorem commitState_defrag {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    (hw : WatchHdrBounds (defragHdr h wlen'))
    (hl : ArrLensOk (defragHdr h wlen') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay : WatchStackLayout (defragHdr h wlen').cur_vars.toNat
      (defragHdr h wlen').wlen.toNat wvec' wstk') (hpres : ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec' l = watchSize vs.watch_vec l ∧ ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) :
    CommitState F0 F_cur h0 vs0 (defragHdr h wlen')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  have hr' := commitHdrRel_defragHdr (commitHdrRel_refl h) wlen'
  ⟨commitHdrRel_trans st.rel hr', factorHdrBounds_of_watch st.bounds hr' hw
    st.bounds.arena_len_le st.bounds.trail_end_le st.bounds.propagated_le, hl,
    factorWitnessInv_update_watches st.wit st.wit.cur_level_zero rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (factorWatchesInv_of_defrag st.wit.watches hlay hpres),
    st.nodup, mrkZero_hdr hr' st.mrk, st.dense, st.cv_le, st.al_le, st.refs_mono, st.te_le, st.gu23⟩
private theorem getD0_of_getD1_8 {xs : List (BitVec 8)} {i : Nat}
    (h : xs[i]?.getD 1#8 = 0#8) : xs[i]?.getD 0#8 = 0#8 := by
  cases hx : xs[i]? <;> rw [hx] at h <;> first | exact h | cases h
public theorem commitState_init_fresh {F0 : Std.Internal.Sat.CNF Nat}
    {F_cur F_cur' : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs' : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    (hcv_lt : h.cur_vars.toNat < h.max_vars.toNat) {unass' hl' qf' ql' : BitVec 64}
    (hlens' : ArrLensOk
      (((((h.set_cur_vars (h.cur_vars + 1#64)).set_unassigned unass').set_heap_len hl').set_q_first
        qf').set_q_last ql') factorCommitArrs vs')
    (hother : ∀ a ∈ factorCommitArrs, ¬ a ∈ factorInitFreshArrs → vs'.get a = vs.get a)
    (hv0 : vs'.values[2 * h.cur_vars.toNat]?.getD 1#8 = 0#8)
    (hv1 : vs'.values[2 * h.cur_vars.toNat + 1]?.getD 1#8 = 0#8)
    (hv_old : ∀ l < vs.values.length, l / 2 ≠ h.cur_vars.toNat → vs'.values[l]? = vs.values[l]?)
    (hm_new : vs'.mark[h.cur_vars.toNat]?.getD 1#8 = 0#8)
    (hm_old : ∀ v < vs.mark.length, v ≠ h.cur_vars.toNat → vs'.mark[v]? = vs.mark[v]?)
    (hlv_old : ∀ v < vs.level.length, v ≠ h.cur_vars.toNat → vs'.level[v]? = vs.level[v]?)
    (hrsn_old : ∀ v < vs.reason.length, v ≠ h.cur_vars.toNat → vs'.reason[v]? = vs.reason[v]?)
    (hwv_new : ∀ k < 4, vs'.watch_vec[4 * h.cur_vars.toNat + k]?.getD 1#32 = 0#32)
    (hwv_old : ∀ i < vs.watch_vec.length,
      i / 4 ≠ h.cur_vars.toNat → vs'.watch_vec[i]? = vs.watch_vec[i]?)
    (hgu23 : vs'.glue_used[23]? = vs.glue_used[23]?)
    (hext : Ref.ExtUnsatSound F0 (h.cur_vars.toNat + 1) F_cur')
    (hent : (Ref.cnfOfClauses F_cur').Entails (Ref.cnfOfClauses F_cur)) :
    CommitState F0 F_cur' h0 vs0
      (((((h.set_cur_vars (h.cur_vars + 1#64)).set_unassigned unass').set_heap_len
        hl').set_q_first qf').set_q_last ql') vs' := by
  let h1 := h.set_cur_vars (h.cur_vars + 1#64)
  let h' := (((h1.set_unassigned unass').set_heap_len hl').set_q_first qf').set_q_last ql'
  have hmv_lt : h.max_vars.toNat < 2 * 268435456 := st.bounds.max_vars_lt
  have hcv1 : h1.cur_vars.toNat = h.cur_vars.toNat + 1 :=
    Common.bv64_add1_toNat (Nat.lt_of_le_of_lt hcv_lt (Nat.lt_trans hmv_lt (by decide)))
  have hcv' : h'.cur_vars.toNat = h.cur_vars.toNat + 1 := hcv1
  have hcv_le := Nat.le_of_lt hcv_lt
  have hr' := commitHdrRel_initFresh
    (commitHdrRel_set_cur_vars (commitHdrRel_refl h) (h.cur_vars + 1#64)) unass' hl' qf' ql'
  have hb' : FactorHdrBounds h' := factorHdrBounds_initFresh (factorHdrBounds_set_cur_vars_le
    st.bounds (hcv1.symm ▸ Nat.le_succ _) (hcv1.symm ▸ hcv_lt)) unass' hl' qf' ql'
  have har : vs'.arena = vs.arena := hother .arena (by decide) (by decide)
  have ⟨hvlen, hmlen, hlvlen, hrsnlen, hwvlen⟩ : vs.values.length = 2 * h.max_vars.toNat ∧
      vs.mark.length = h.max_vars.toNat ∧ vs.level.length = h.max_vars.toNat ∧
      vs.reason.length = h.max_vars.toNat ∧ vs.watch_vec.length = 4 * h.max_vars.toNat :=
    ⟨st.lens .values (by decide), st.lens .mark (by decide), st.lens .level (by decide),
      st.lens .reason (by decide), st.lens .watch_vec (by decide)⟩
  have hwit_mid := factorWitnessInv_init_fresh_var (h' := h')
    (vs' := { vs' with level := vs.level, reason := vs.reason }) st.wit st.wit.cur_level_zero hcv'
    rfl rfl rfl rfl (hcv'.symm ▸ hext) hent har (hother .watch_stk (by decide) (by decide))
    (hother .trail (by decide) (by decide)) rfl (hother .trail_pos (by decide) (by decide)) rfl
    hv0 hv1 (fun l hl => hv_old l (hvlen.symm ▸ Nat.lt_of_lt_of_le hl
      (Nat.mul_le_mul_left 2 hcv_le)) (Nat.ne_of_lt (cw_div2_lt hl)))
    hwv_new (fun i hi => hwv_old i
      (hwvlen.symm ▸ Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 4 hcv_le))
      (Nat.ne_of_lt (Nat.div_lt_of_lt_mul hi)))
  have hval_ne : ∀ l, vs'.values[l]?.getD 0#8 = 1#8 → l / 2 ≠ h.cur_vars.toNat := fun l h1 hd => by
    rcases cw_div2_eq_cases hd with rfl | rfl
    · exact absurd (getD0_of_getD1_8 hv0 ▸ h1) (by decide)
    · exact absurd (getD0_of_getD1_8 hv1 ▸ h1) (by decide)
  have hdiv_lt : ∀ l, l < 2 * h'.cur_vars.toNat → l / 2 ≠ h.cur_vars.toNat →
      l / 2 < h.max_vars.toNat := fun l hl hne =>
    have hl' : l < 2 * (h.cur_vars.toNat + 1) := hcv' ▸ hl
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (cw_div2_lt hl')) hne) hcv_le
  refine ⟨commitHdrRel_trans st.rel hr', hb', hlens',
    ⟨hwit_mid.cur_level_zero, hwit_mid.ext_sound, hwit_mid.inconsistent_sound, hwit_mid.arena,
      hwit_mid.watches, hwit_mid.trail_lits_lt, hwit_mid.trail_vars_nodup, hwit_mid.vals_domain,
      hwit_mid.vals_neg_iff, hwit_mid.trail_vals_true,
      fun l hl h1 => (hlv_old _ (hlvlen.symm ▸ hdiv_lt l hl (hval_ne l h1)) (hval_ne l h1)).symm ▸
        hwit_mid.vals_lvl_zero l hl h1,
      hwit_mid.vals_level0_sound, hwit_mid.trail_pos_inv,
      fun l hl h1 => (hrsn_old _ (hrsnlen.symm ▸ hdiv_lt l hl (hval_ne l h1)) (hval_ne l h1)).symm ▸
        hwit_mid.vals_level0_rsn_none l hl h1, hwit_mid.srch_ok⟩,
    har.symm ▸ st.nodup, fun v hv => by
      have hv0 : v < h.max_vars.toNat := by rwa [← commitHdrRel_max_vars hr']
      by_cases hveq : v = h.cur_vars.toNat
      · subst hveq; exact getD0_of_getD1_8 hm_new
      · rw [hm_old v (hmlen.symm ▸ hv0) hveq]; exact st.mrk v hv0,
    st.dense, Nat.le_trans st.cv_le (hcv'.symm ▸ Nat.le_succ _), st.al_le,
    har.symm ▸ st.refs_mono, st.te_le, hgu23.trans st.gu23⟩
private theorem commitState_of_watches {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hw : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hl : ArrLensOk (pushWatchHdr h wlen' wu') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hwat' : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      vs.arena wvec' wstk') :
    CommitState F0 F_cur h0 vs0 (pushWatchHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  let hr' := commitHdrRel_pushWatchHdr (commitHdrRel_refl h) wlen' wu'
  ⟨commitHdrRel_trans st.rel hr', factorHdrBounds_of_watch st.bounds hr' hw
    st.bounds.arena_len_le st.bounds.trail_end_le st.bounds.propagated_le, hl,
    factorWitnessInv_update_watches st.wit st.wit.cur_level_zero rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl hwat',
    st.nodup, mrkZero_hdr hr' st.mrk, st.dense, st.cv_le, st.al_le, st.refs_mono, st.te_le, st.gu23⟩

private theorem cs_wat {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs) :
    FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.watch_stk.length
      vs.arena vs.watch_vec vs.watch_stk :=
  ⟨watchStackLayout_with_wlen st.wit.watches.layout
    ((st.lens .watch_stk (by decide)).symm ▸ st.bounds.wlen_le) fun _ _ _ _ => rfl,
    st.wit.watches.slices⟩

public theorem commitState_push_bin {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {lit w0 : BitVec 32} {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hw : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hl : ArrLensOk (pushWatchHdr h wlen' wu') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay : WatchStackLayout (pushWatchHdr h wlen' wu').cur_vars.toNat
      (pushWatchHdr h wlen' wu').wlen.toNat wvec' wstk') (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧ ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hsz' : watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + 1)
    (hold : ∀ k < watchSize vs.watch_vec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)
    (hnew : wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause
      (Ref.cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    CommitState F0 F_cur h0 vs0 (pushWatchHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  commitState_of_watches st hw hl
    (factorWatchesInv_of_push_bin (cs_wat st) hlay hlit hother hsz' hold hnew hbin hne hlt hent)
public theorem commitState_push_occ {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {lit cr : BitVec 32} {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hw : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hl : ArrLensOk (pushWatchHdr h wlen' wu') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay : WatchStackLayout (pushWatchHdr h wlen' wu').cur_vars.toNat
      (pushWatchHdr h wlen' wu').wlen.toNat wvec' wstk') (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧ ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hsz' : watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + 1)
    (hold : ∀ k < watchSize vs.watch_vec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)
    (hnew : wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some cr)
    (hnb : (cr &&& 0x80000000#32) = 0#32) (hlt : cr.toNat < 2 ^ 31)
    (href : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    CommitState F0 F_cur h0 vs0 (pushWatchHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  commitState_of_watches st hw hl
    (factorWatchesInv_of_push_occ (cs_wat st) hlay hlit hother hsz' hold hnew hnb hlt href)

public theorem commitState_push_fail {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {lit : BitVec 32} {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hw : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hl : ArrLensOk (pushWatchHdr h wlen' wu') factorCommitArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay : WatchStackLayout (pushWatchHdr h wlen' wu').cur_vars.toNat
      (pushWatchHdr h wlen' wu').wlen.toNat wvec' wstk')
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧ ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hsame : lit.toNat < 2 * h.cur_vars.toNat →
      watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
      ∀ k < watchSize vs.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) :
    CommitState F0 F_cur h0 vs0 (pushWatchHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') :=
  commitState_of_watches st hw hl (factorWatchesInv_of_defrag st.wit.watches hlay fun l hl_lt => by
    by_cases hle : l = lit.toNat
    · subst hle; exact hsame hl_lt
    · exact hother l hl_lt hle)

public theorem commitState_append_clause {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {len : Nat} (hlen3 : 3 ≤ len) {ar' : List (BitVec 32)} {al' : BitVec 64}
    (hal_le_cap : al'.toNat ≤ h.arena_cap.toNat)
    (hal_eq : al'.toNat = h.arena_len.toNat + 3 + len) (har_len : ar'.length = vs.arena.length)
    (htmp_len : len ≤ vs.tmp_lits.length)
    (hlits_lt : ∀ l ∈ List.map BitVec.toNat (List.take len vs.tmp_lits), l < 2 * h.cur_vars.toNat)
    (hnd : (List.map (fun x => x.toNat / 2) (List.take len vs.tmp_lits)).Nodup)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause
      (Ref.cnfClause (List.map BitVec.toNat (List.take len vs.tmp_lits))))
    (hpref : ∀ i < h.arena_len.toNat, ar'[i]? = vs.arena[i]?)
    (hnshrk : ar'[h.arena_len.toNat]?.getD 0#32 &&& 0x00800000#32 = 0#32)
    (hngarb : ar'[h.arena_len.toNat]?.getD 0#32 &&& 0x00080000#32 = 0#32)
    (hsrch_slot : (ar'[h.arena_len.toNat + 1]?.getD 0#32).toNat = 2)
    (hsz : (ar'[h.arena_len.toNat + 2]?.getD 0#32).toNat = len)
    (hlits_ar : ∀ i < len, ar'[h.arena_len.toNat + 3 + i]? = vs.tmp_lits[i]?) :
    CommitState F0 F_cur h0 vs0 (h.set_arena_len al') (vs.set .arena ar') ∧
      h.arena_len.toNat ∈ arenaClauseRefs ar' al'.toNat ∧
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ∈ arenaClauseRefs ar' al'.toNat) := by
  have har_len_vs : vs.arena.length = h.arena_cap.toNat := st.lens .arena (by decide)
  have ha := factorWitnessInv_append_clause st.wit (har_len_vs.symm ▸ st.bounds.arena_len_le)
    hlen3 (har_len.symm ▸ har_len_vs.symm ▸ (hal_eq ▸ hal_le_cap)) htmp_len hlits_lt hnd
    hent hpref hnshrk hngarb hsrch_slot hsz hlits_ar hal_eq
  have hr' := commitHdrRel_set_arena_len (commitHdrRel_refl h) al'
  have hrefs_ext : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs ar' al'.toNat := fun r hr => by rw [ha.1]; exact List.mem_append_left _ hr
  refine ⟨⟨commitHdrRel_trans st.rel hr', factorHdrBounds_of_rel st.bounds hr'
      st.bounds.cur_vars_le hal_le_cap st.bounds.wlen_le st.bounds.trail_end_le
      st.bounds.propagated_le, arrLensOk_set_same_len st.lens har_len, ha.2.2.2.2.1,
      ha.2.2.2.2.2 st.nodup, mrkZero_hdr hr' st.mrk, st.dense, st.cv_le,
      Nat.le_trans st.al_le
        (hal_eq.symm ▸ Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ _)),
      arenaClauseRefs_mono_trans st.refs_mono hrefs_ext, st.te_le, st.gu23⟩,
    by rw [ha.1]; exact List.mem_append_right _ (List.mem_singleton_self _), hrefs_ext⟩

public theorem commitState_unwatch {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {wvec' wstk' : List (BitVec 32)} {wu' : BitVec 64}
    (hl : ArrLensOk (h.set_wusable wu') factorCommitArrs
      ((vs.set .watch_vec wvec').set .watch_stk wstk'))
    (hpres : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk →
      FactorWatchesInv F_cur (h.set_wusable wu').cur_vars.toNat h.arena_len.toNat
        (h.set_wusable wu').wlen.toNat vs.arena wvec' wstk') :
    CommitState F0 F_cur h0 vs0 (h.set_wusable wu')
      ((vs.set .watch_vec wvec').set .watch_stk wstk') :=
  have hr' := commitHdrRel_set_wusable (commitHdrRel_refl h) wu'
  ⟨commitHdrRel_trans st.rel hr', factorHdrBounds_of_rel st.bounds hr' st.bounds.cur_vars_le
    st.bounds.arena_len_le st.bounds.wlen_le st.bounds.trail_end_le st.bounds.propagated_le, hl,
    factorWitnessInv_update_watches st.wit st.wit.cur_level_zero rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (hpres st.wit.watches),
    st.nodup, mrkZero_hdr hr' st.mrk, st.dense, st.cv_le, st.al_le, st.refs_mono, st.te_le, st.gu23⟩

public theorem commitState_mark_garb {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : CommitState F0 F_cur h0 vs0 h vs)
    {cref : Nat} (hcref : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat) (ag' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 524288#32)
    CommitState F0 F_cur h0 vs0 (h.set_arena_garbage ag') (vs.set .arena ar') ∧
      arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat := by
  have hm := factorWitnessInv_mark_garb
    ((st.lens .arena (by decide)).symm ▸ st.bounds.arena_len_le) st.wit hcref ag'
  have hr' := commitHdrRel_set_arena_garbage (commitHdrRel_refl h) ag'
  refine ⟨⟨commitHdrRel_trans st.rel hr', factorHdrBounds_set_arena_garbage st.bounds ag',
    arrLensOk_of_commitRel hr' (arrLensOk_set_same_len st.lens (List.length_set ..))
      (fun _ _ => rfl), hm.2.1, hm.2.2 st.nodup, mrkZero_hdr hr' st.mrk, st.dense, st.cv_le,
    st.al_le, fun r hr => by
      simp only [FullHdr.set_arena_garbage, arrset_simp]; rw [hm.1]; exact st.refs_mono r hr,
    st.te_le, st.gu23⟩, hm.1⟩

public theorem commitState_to_Q {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {best_k : BitVec 32}
    {m : Mem 64} {R : Mem 64 → Prop} {Q : (Bool × PUnit) → Mem 64 → Prop}
    (st : CommitState F0 F_cur h0 vs0 h vs) (ok : Bool) (hok : ok = true →
      h.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧ FactorBvaCommittedOk h vs best_k.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m) (hQ : ∀ (ok : Bool)
      (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' rsz' : BitVec 64)
      (vs' : ArrVals) (m' : Mem 64),
      have h' := factorCommitHdr h0 cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
        inc' oom' bva' rsz';
      FactorHdrBounds h' → ArrLensOk h' factorCommitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → h'.dense_mode ≠ 0#64 →
      h0.cur_vars.toNat ≤ h'.cur_vars.toNat → h0.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h0.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (ok = true → h'.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧
        FactorBvaCommittedOk h' vs' best_k.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    Q (ok, ()) m := by
  have heq := st.rel; dsimp only [CommitHdrRel] at heq
  have h' := hQ ok h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end h.unassigned
    h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last h.inconsistent h.oom
    h.bva_cnt h.res_sz vs m
  rw [← heq] at h'; exact h' st.bounds st.lens ⟨F_cur, st.wit⟩ st.nodup st.mrk st.dense st.cv_le
    st.al_le st.refs_mono st.te_le st.gu23 hok hm

/-! ## 2. Shared Public AST Combinators & `O(1)` `FC.Head` Kit -/

public noncomputable abbrev cwU {rs : List Ty} {t1 t2 : Ty} (op : OpCode [t1] [t2])
    (a : Arg Val t1) (k : Val t2 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { code := op, args := (a, ()) } fun r => k r.1
public noncomputable abbrev cwB {rs : List Ty} {t1 t2 t3 : Ty} (op : OpCode [t1, t2] [t3])
    (a : Arg Val t1) (b : Arg Val t2) (k : Val t3 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { code := op, args := (a, b, ()) } fun r => k r.1
public noncomputable abbrev cwFld {rs : List Ty} {t : Ty} (hp : Val i64) (off : BitVec 64)
    (k : Val t → Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.add i64) (.var hp) (.imm off) fun p => .load t (.var p) k
public noncomputable abbrev cwIdx32Ptr {rs : List Ty} (ptr idx : Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.mul i64) (.var idx) (.imm 4#64) fun m => cwB (.add i64) (.var ptr) (.var m) k
public noncomputable abbrev cwZIdx32Ptr {rs : List Ty} (ptr : Val i64) (idx : Val i32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwU (.zext 32 64) (.var idx) fun z => cwIdx32Ptr ptr z k
public noncomputable abbrev cwIdx32 {rs : List Ty} (ptr idx : Val i64)
    (k : Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwIdx32Ptr ptr idx fun p => .load i32 (.var p) k
public noncomputable abbrev cwSetFld {rs : List Ty} {t : Ty} (hp : Val i64) (off : BitVec 64)
    (v : Arg Val t) (k : Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.add i64) (.var hp) (.imm off) fun p => .store v (.var p) k
public noncomputable abbrev cwZIdx32 {rs : List Ty} (ptr : Val i64) (idx : Val i32)
    (k : Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwZIdx32Ptr ptr idx fun p => .load i32 (.var p) k

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem cw_add_vv {n : Nat} {a b : BitVec n} {k : BitVec n → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b)) m) : wp Γ Q X (cwB (.add (.bits n)) (.var a) (.var b) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl h
private theorem cw_add_vi {n : Nat} {a b : BitVec n} {k : BitVec n → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b)) m) : wp Γ Q X (cwB (.add (.bits n)) (.var a) (.imm b) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl h
private theorem cw_mul_vi {n : Nat} {a b : BitVec n} {k : BitVec n → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b)) m) : wp Γ Q X (cwB (.mul (.bits n)) (.var a) (.imm b) k) m :=
  head_wp_mul (va := a) (vb := b) rfl rfl h
private theorem cw_cmp_ne_jnz {n : Nat} {a : BitVec n} {b : Arg Val (.bits n)} {vb : BitVec n}
    {tbr fbr : Expr Val Cont rs} (hb : b.val = vb)
    (ht : a ≠ vb → wp Γ Q X tbr m) (hf : a = vb → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ne (.bits n)) (.var a) b fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_ne (va := a) rfl hb <| head_wp_jnz rfl (fun h => ht (bne_iff_ne.mp h))
    (fun h => hf (Classical.byContradiction fun hne =>
      Bool.false_ne_true (h.symm.trans (bne_iff_ne.mpr hne))))
private theorem cw_cmp_ult_jnz {n : Nat} {a b : BitVec n} {tbr fbr : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X tbr m) (hf : ¬(a.toNat < b.toNat) → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ult (.bits n)) (.var a) (.var b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (of_decide_eq_false h))
private theorem cw_cmp_ugt_vi {n : Nat} {a b : BitVec n} {tbr fbr : Expr Val Cont rs}
    (ht : b.toNat < a.toNat → wp Γ Q X tbr m) (hf : ¬(b.toNat < a.toNat) → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ugt (.bits n)) (.var a) (.imm b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_ugt (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (of_decide_eq_false h))
private theorem cw_ld_hdr {h : FullHdr} {hp : Val i64} {off : Nat} {v : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hm : ∃ R, (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (cwFld hp (BitVec.ofNat 64 off) k) m :=
  Exists.elim hm fun R hmR => cw_add_vi (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hmR
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem cw_idx32 {ptr idx : Val i64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) ptr xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (cwIdx32 ptr idx k) m :=
  Exists.elim hm fun _ hmR => head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := ptr) rfl rfl <|
    wp_load_array (t := i32) (by decide) (cw_addr_u64 ptr idx) hlt hmR hk
private theorem cw_zidx32_ptr {ptr : Val i64} {idx : Val i32}
    {k : Val i64 → Expr Val Cont rs} (hk : wp Γ Q X (k (ptr + idx.setWidth 64 * 4#64)) m) :
    wp Γ Q X (cwZIdx32Ptr ptr idx k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| cw_mul_vi (n := 64) <| cw_add_vv (n := 64) hk
private theorem cw_zidx32 {ptr : Val i64} {idx : Val i32} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) ptr xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (cwZIdx32 ptr idx k) m :=
  Exists.elim hm fun _ hmR => head_wp_zext (va := idx) rfl (by decide) <|
    head_wp_mul (vb := 4#64) rfl rfl <| head_wp_add (va := ptr) rfl rfl <|
    wp_load_array (t := i32) (by decide) (cw_addr_u32 ptr idx) hlt hmR hk
private theorem cw_st_ar_u32 {ptr : Val i64} {idx : Val i32} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {v : Val i32} {k : Expr Val Cont rs}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) ptr (xs.set idx.toNat v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (.var v) (.var (ptr + idx.setWidth 64 * 4#64)) k) m :=
  wp_store_array (t := i32) (by decide) (cw_addr_u32 ptr idx) hlt hm hk
private theorem cw_ld_ar_cr3_j {ar_p : Val i64} {cref j : Val i32} {ar : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (hlt : cref.toNat + 3 + j.toNat < ar.length)
    (hm : ∃ R, (array (t := i32) ar_p ar ⋆ R) m)
    (hk : wp Γ Q X (k (ar[cref.toNat + 3 + j.toNat]'hlt)) m) :
    wp Γ Q X (cwU (.zext 32 64) (.var cref) fun zc =>
      cwB (.add i64) (.var zc) (.imm 3#64) fun zc3 =>
      cwU (.zext 32 64) (.var j) fun zj => cwB (.add i64) (.var zc3) (.var zj) fun ai =>
      cwIdx32 ar_p ai k) m :=
  Exists.elim hm fun _ hmR => head_wp_zext (va := cref) rfl (by decide) <|
    head_wp_add (vb := 3#64) rfl rfl <| head_wp_zext (va := j) rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul (vb := 4#64) rfl rfl <| head_wp_add (va := ar_p) rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (by dsimp only [Arg.val]; rw [cw_addr_u64, cw_ar_off]) hlt hmR hk
private theorem cw_sb_copy_elem {sb_p : Val i64} {base j sel : Val i32}
    {sb sb1 : List (BitVec 32)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    {base_n sel_n sc_n scap qn : Nat} (hlen : sb.length = scap) (hu : scap < 2 ^ 32)
    (hbase : base.toNat = base_n) (hsel : sel.toNat = sel_n) (hlo : 4 * sc_n ≤ base_n)
    (hbnd : base_n + qn ≤ scap) (hj : j.toNat < qn) (hs : sel_n < qn)
    (hhdr : ∀ q < 4 * sc_n, sb[q]? = sb1[q]?) (hm : (array (t := i32) sb_p sb ⋆ R) m)
    (hk : ∀ m', (∀ q < 4 * sc_n,
        (sb.set (base_n + j.toNat) (sb[base_n + sel_n]?.getD 0#32))[q]? = sb1[q]?) →
      (array (t := i32) sb_p (sb.set (base_n + j.toNat) (sb[base_n + sel_n]?.getD 0#32)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (cwB (.add i32) (.var base) (.var j) fun rd_i => cwZIdx32Ptr sb_p rd_i fun rd_p =>
      cwB (.add i32) (.var base) (.var sel) fun rs_i => cwZIdx32 sb_p rs_i fun rv =>
      .store (.var rv) (.var rd_p) k) m := by
  have hj_lt : base_n + j.toNat < sb.length :=
    hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hbnd
  have hs_lt : base_n + sel_n < sb.length :=
    hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hs _) hbnd
  have hjb : (base + j).toNat = base_n + j.toNat := by
    rw [Common.bv32_add_toNat (hbase.symm ▸ Nat.lt_trans (hlen ▸ hj_lt) hu), hbase]
  have hsb : (base + sel).toNat = base_n + sel_n := by
    rw [Common.bv32_add_toNat (hbase.symm ▸ hsel.symm ▸ Nat.lt_trans (hlen ▸ hs_lt) hu), hbase,
      hsel]
  refine cw_add_vv <| cw_zidx32_ptr <| cw_add_vv <| cw_zidx32 (hsb.symm ▸ hs_lt) ⟨_, hm⟩ <|
    cw_st_ar_u32 (hjb.symm ▸ hj_lt) hm fun m' hm' => hk m' (fun q hq => by
      rw [List.getElem?_set_ne (Nat.ne_of_gt
        (Nat.lt_of_lt_of_le hq (Nat.le_trans hlo (Nat.le_add_right _ _)))), hhdr q hq]) (by
      rw [hjb, cw_get_eq sb (hsb.symm ▸ hs_lt), hsb] at hm'; exact hm')
private theorem cw_precheck_jchk {wl wu wc add1 : Val i64} {defr : Val Ty.bool}
    {J : Cont [Ty.bool]} (hJ : ∀ d : Bool, J (d, ()) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ =>
      cwB (.add i64) (.var wu) (.var add1) fun ls => cwB (.mul i64) (.var ls) (.imm 4#64) fun ls4 =>
      cwB (.mul i64) (.var wl) (.imm 3#64) fun wl3 => cwB (.cmp .uge i64) (.var ls4) (.var wl3)
      fun cm => .jnz (.var cm) (.jump J (.imm true, ())) (.jump J (.var defr, ()))) .nil)
      fun Jchk => cwB (.add i64) (.var wl) (.var add1) fun us2 =>
      cwB (.cmp .ugt i64) (.var us2) (.imm 262144#64) fun cbig => .jnz (.var cbig) (.jump Jchk.1 ())
        (cwB (.add i64) (.var wl) (.var add1) fun us3 =>
         cwB (.mul i64) (.var us3) (.imm 4#64) fun us4 =>
         cwB (.mul i64) (.var wc) (.imm 3#64) fun wc3 =>
         cwB (.cmp .uge i64) (.var us4) (.var wc3) fun cuge =>
         .jnz (.var cuge) (.jump Jchk.1 ()) (.jump J (.var defr, ())))) m :=
  wp_join0 (fun m1 => m1 = m)
    (fun _ m1 hm1 => hm1 ▸ by
      rw [Blocks.get_here]; exact head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_mul rfl rfl
        <| head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl (hJ true)) (fun _ => head_wp_jump rfl rfl (hJ defr)))
    fun _ hJchk => head_wp_add rfl rfl <| head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl (hJchk m rfl)) fun _ =>
      head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_mul rfl rfl <| head_wp_cmp_uge rfl rfl
      <| head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJchk m rfl))
        (fun _ => head_wp_jump rfl rfl (hJ defr))

end HeadKit

/-! ## 3. Large Watch Precheck & Copy Sub-ASTs and WP Proofs -/

@[expose] public noncomputable def largeWatchWeightBranchExpr {rs : List Ty} (zc : Val i64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i64]]) (fun _ => .cons k .nil) fun Js =>
    cwB (.cmp .eq i64) (.var zc) (.imm 0#64) fun c0 => .jnz (.var c0) (.jump Js.1 (.imm 2#64, ()))
      (.group (sig := [[i64]]) (fun _ => .cons (fun r => .jump Js.1 (.var r.1, ())) .nil)
        fun J1 => cwB (.cmp .eq i64) (.var zc) (.imm 1#64) fun c1 =>
          .jnz (.var c1) (.jump J1.1 (.imm 3#64, ()))
            (cwU (.sext 32 64) (.imm 1#32) fun s2 =>
             cwB (.shl i64) (.var zc) (.var s2) fun sh2 => .jump J1.1 (.var sh2, ())))

@[expose] public noncomputable def cwPrecheckSc {rs : List Ty} (wv : Val i64) (l : Val i32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwU (.zext 32 64) (.var l) fun z => cwU (.sext 32 64) (.imm 1#32) fun s =>
  cwB (.shl i64) (.var z) (.var s) fun a => cwB (.add i64) (.var a) (.imm 1#64) fun a2 =>
  cwIdx32 wv a2 fun c => cwU (.zext 32 64) (.var c) k

@[expose] public noncomputable def largeWatchWeightExpr {rs : List Ty} (wv : Val i64) (l : Val i32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwPrecheckSc wv l fun zc => largeWatchWeightBranchExpr zc (fun r => k r.1)

private theorem cw_precheck_sc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {wv_p : Val i64} {wv : List (BitVec 32)} {l : Val i32} {k : Val i64 → Expr Val Cont rs}
    (hl : 2 * l.toNat + 1 < wv.length) (hm : ∃ R, (array (t := i32) wv_p wv ⋆ R) m)
    (hk : ∀ sc : Val i64, wp Γ Q X (k sc) m) : wp Γ Q X (cwPrecheckSc wv_p l k) m := by
  have hsh : ((l.setWidth 64 <<< (1 : Nat)) + 1#64).toNat = 2 * l.toNat + 1 := by
    rw [Common.bv64_shl1_nat_add1_toNat (by
      rw [Common.bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left l.isLt (by decide)) 1)
        (by decide)), Common.bv32_setWidth64_toNat]
  unfold cwPrecheckSc
  exact head_wp_zext (va := l) rfl (by decide) <|
    head_wp_sext_lit (by decide) (by decide : (1#32).signExtend 64 = 1#64) <|
    head_wp_shl_imm (va := l.setWidth 64) (c := 1) rfl rfl <| cw_add_vi <|
    cw_idx32 (hsh.symm ▸ hl) hm <| head_wp_zext rfl (by decide) (hk _)
private theorem large_watch_weight_branch {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (zc : Val i64) {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ w : Val i64, wp Γ Q X (k (w, ())) m) :
    wp Γ Q X (largeWatchWeightBranchExpr zc k) m := by
  have heta : k = fun r => (fun w => k (w, ())) r.1 := funext fun ⟨w, ⟨⟩⟩ => rfl
  unfold largeWatchWeightBranchExpr; rw [heta]
  refine wp_join_state1 (t := i64) (fun x => x) (fun _ m1 => m1 = m)
    (fun _ w m1 hm1 => hm1 ▸ by rw [Blocks.get_here]; exact hk w) fun Js hJs =>
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJs _ m rfl)) fun _ =>
      wp_join_state1 (t := i64) (fun x => x) (fun _ m1 => m1 = m)
        (fun _ w m1 hm1 => hm1 ▸ by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs _ m rfl))
        fun J1 hJ1 => head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl (hJ1 _ m rfl)) fun _ =>
          head_wp_sext rfl (by decide) <| head_wp_shl rfl rfl <| head_wp_jump rfl rfl (hJ1 _ m rfl)

@[expose] public noncomputable def largePrecheckExpr {rs : List Ty} (hp wv ar : Val i64)
    (fvLit0 cref len f_bk : Val i32) (defr_b : Val Ty.bool)
    (cont : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[Ty.bool]]) (fun _ => .cons (fun d => cont d.1) .nil) fun J9 =>
    .jnz (.var defr_b) (.jump J9.1 (.var defr_b, ()))
      (cwFld hp 56#64 fun wl => cwFld hp 464#64 fun wu => cwFld hp 40#64 fun wc =>
       cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun l1 => largeWatchWeightExpr wv l1 fun w0 =>
       .group (sig := [[i64, i32]]) (fun Jw => .cons (fun st =>
         cwB (.cmp .ult i32) (.var st.2.1) (.var len) fun clt => .jnz (.var clt)
           (cwU (.zext 32 64) (.var cref) fun zc => cwB (.add i64) (.var zc) (.imm 3#64) fun zc3 =>
            cwU (.zext 32 64) (.var st.2.1) fun zj => cwB (.add i64) (.var zc3) (.var zj) fun ai =>
            cwIdx32 ar ai fun lit => .group (sig := [[i64]]) (fun _ => .cons (fun nw =>
              cwB (.add i32) (.var st.2.1) (.imm 1#32) fun j1 =>
              .jump Jw.1 (.var nw.1, .var j1, ())) .nil) fun Jin =>
            cwB (.cmp .ne i32) (.var lit) (.var f_bk) fun cne =>
            .jnz (.var cne) (largeWatchWeightExpr wv lit fun sl =>
              cwB (.add i64) (.var st.1) (.var sl) fun nw => .jump Jin.1 (.var nw, ()))
              (.jump Jin.1 (.var st.1, ())))
           (.group (sig := [[Ty.bool]]) (fun _ => .cons (fun d => .jump J9.1 (.var d.1, ())) .nil)
             fun J12 => cwB (.cmp .eq i64) (.var wl) (.imm 0#64) fun cu0 =>
             .jnz (.var cu0) (.jump J12.1 (.imm true, ()))
               (cwB (.cmp .ult i64) (.var wc) (.var wl) fun clu =>
                .jnz (.var clu) (.jump J12.1 (.imm true, ()))
                  (cwB (.add i64) (.var wl) (.var st.1) fun us =>
                   cwB (.cmp .ugt i64) (.var us) (.var wc) fun cgt =>
                   .jnz (.var cgt) (.jump J12.1 (.imm true, ()))
                     (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                        cwB (.add i64) (.var wu) (.var st.1) fun ls =>
                        cwB (.mul i64) (.var ls) (.imm 4#64) fun ls4 =>
                        cwB (.mul i64) (.var wl) (.imm 3#64) fun wl3 =>
                        cwB (.cmp .uge i64) (.var ls4) (.var wl3) fun cm =>
                        .jnz (.var cm) (.jump J12.1 (.imm true, ()))
                          (.jump J12.1 (.var defr_b, ()))) .nil) fun Jchk =>
                        cwB (.add i64) (.var wl) (.var st.1) fun us2 =>
                        cwB (.cmp .ugt i64) (.var us2) (.imm 262144#64) fun cbig =>
                        .jnz (.var cbig) (.jump Jchk.1 ())
                          (cwB (.add i64) (.var wl) (.var st.1) fun us3 =>
                           cwB (.mul i64) (.var us3) (.imm 4#64) fun us4 =>
                           cwB (.mul i64) (.var wc) (.imm 3#64) fun wc3 =>
                           cwB (.cmp .uge i64) (.var us4) (.var wc3) fun cuge =>
                           .jnz (.var cuge) (.jump Jchk.1 ()) (.jump J12.1 (.var defr_b, ()))))))))
         .nil) fun Jw => .jump Jw.1 (.var w0, .imm 0#32, ()))

public theorem large_watch_precheck {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {hp : Val i64} {h : FullHdr} {wv ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {fvLit0 cref len f_bk : Val i32} {defr_b : Val Ty.bool}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wv ⋆ array (t := i32) h.arena ar ⋆ R) m)
    (hfv : (fvLit0 ^^^ 1#32).toNat < 2 * h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hwv_len : wv.length = 4 * h.max_vars.toNat)
    (hcr_bd : cref.toNat + 3 + len.toNat ≤ ar.length) (hlits : ∀ j : Nat, j < len.toNat →
      (ar[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    {cont : Val Ty.bool → Expr Val Cont rs} (hcont : ∀ d : Bool, wp Γ Q X (cont d) m) :
    wp Γ Q X (largePrecheckExpr hp h.watch_vec h.arena fvLit0 cref len f_bk defr_b cont) m := by
  have hm_hdr : ∃ Rf, (Eq (h.At hp) ⋆ Rf) m := ⟨_, cw_sep_assoc_r (cw_sep_assoc_r hm)⟩
  have hm_wv : ∃ Rf, (array (t := i32) h.watch_vec wv ⋆ Rf) m :=
    ⟨_, cw_sep_assoc_r (cw_sep_swap12 (cw_sep_assoc_r hm))⟩
  have hm_ar : ∃ Rf, (array (t := i32) h.arena ar ⋆ Rf) m := ⟨_, cw_sep_assoc_r (cw_sep_swap12 hm)⟩
  unfold largePrecheckExpr largeWatchWeightExpr
  refine wp_join_state1 (t := Ty.bool) (fun x => x) (fun _ m1 => m1 = m)
    (fun _ d m1 hm1 => hm1 ▸ by rw [Blocks.get_here]; exact hcont d) fun J9 hJ9 =>
    head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ9 defr_b m rfl)) fun _ =>
      cw_ld_hdr (by decide) (FullHdr.slice_wlen h) hm_hdr <|
      cw_ld_hdr (by decide) (FullHdr.slice_wusable h) hm_hdr <|
      cw_ld_hdr (by decide) (FullHdr.slice_wcap h) hm_hdr <|
      head_wp_xor (va := fvLit0) (vb := 1#32) rfl rfl <|
      cw_precheck_sc (hwv_len.symm ▸ cw_2mul_add1_lt hfv hcv_le) hm_wv fun _ =>
      large_watch_weight_branch _ fun w0 =>
      wp_while_state_pure (fun st : BitVec 64 × BitVec 32 => (st.1, st.2, ()))
        (fun st => len.toNat - st.2.toNat) (fun st => st.2.toNat ≤ len.toNat)
        (fun _ hJw => head_wp_jump rfl rfl (hJw (w0, 0#32) (Nat.zero_le _))) fun L st _ hL => ?_
  rw [Blocks.get_here]; dsimp only
  refine cw_cmp_ult_jnz (fun hj => ?_) fun _ =>
    wp_join_state1 (t := Ty.bool) (fun x => x) (fun _ m1 => m1 = m)
      (fun _ d m1 hm1 => hm1 ▸ by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ9 d m rfl))
      fun J12 hJ12 =>
        head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ12 true m rfl))
          fun _ => head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl (hJ12 true m rfl)) fun _ =>
          head_wp_add rfl rfl <| head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl (hJ12 true m rfl)) fun _ =>
          cw_precheck_jchk fun d => hJ12 d m rfl
  have har_j := cw_lt_of_add3_le hj hcr_bd
  have hj1 := Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hj len.isLt)
  have hlit_w : 2 * (ar[cref.toNat + 3 + st.2.toNat]'har_j).toNat + 1 < wv.length :=
    hwv_len.symm ▸ cw_2mul_add1_lt (cw_get_eq ar har_j ▸ hlits st.2.toNat hj) hcv_le
  refine cw_ld_ar_cr3_j har_j hm_ar <| wp_join_state1 (t := i64) (fun x => x) (fun _ m1 => m1 = m)
    (fun _ nw m1 hm1 => hm1 ▸ by
      rw [Blocks.get_here]; exact cw_add_vi <| head_wp_jump rfl rfl <|
        hL (nw, st.2 + 1#32) (by dsimp only; rw [hj1]; exact cw_sub_succ_lt hj) (hj1.symm ▸ hj))
    fun Jin hJin => head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
      (fun _ => cw_precheck_sc hlit_w hm_wv fun _ => large_watch_weight_branch _ fun _ =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJin _ m rfl))
      (fun _ => head_wp_jump rfl rfl (hJin _ m rfl))

@[expose] public noncomputable def largeTmpCopyExpr {rs : List Ty} (ar tl_p : Val i64)
    (fvLit0 cref len f_bk : Val i32) (cont : Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwU (.sext 32 64) (.imm 0#32) fun z0 => cwB (.mul i64) (.var z0) (.imm 4#64) fun o0 =>
  cwB (.add i64) (.var tl_p) (.var o0) fun p0 => cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun l1 =>
  .store (.var l1) (.var p0) (.group (sig := [[i32, i32]]) (fun Jc => .cons (fun st =>
    cwB (.cmp .ult i32) (.var st.2.1) (.var len) fun clt => .jnz (.var clt)
      (cwU (.zext 32 64) (.var cref) fun zc => cwB (.add i64) (.var zc) (.imm 3#64) fun zc3 =>
       cwU (.zext 32 64) (.var st.2.1) fun zj =>
       cwB (.add i64) (.var zc3) (.var zj) fun aidx => cwIdx32 ar aidx fun lit =>
       .group (sig := [[i32]]) (fun _ => .cons (fun nl =>
         cwB (.add i32) (.var st.2.1) (.imm 1#32) fun j1 =>
         .jump Jc.1 (.var nl.1, .var j1, ())) .nil) fun Jin =>
       cwB (.cmp .ne i32) (.var lit) (.var f_bk) fun cne => .jnz (.var cne)
         (cwZIdx32Ptr tl_p st.1 fun dp => .store (.var lit) (.var dp)
           (cwB (.add i32) (.var st.1) (.imm 1#32) fun nl1 => .jump Jin.1 (.var nl1, ())))
         (.jump Jin.1 (.var st.1, ())))
      (cont st.1)) .nil) fun Jc => .jump Jc.1 (.imm 1#32, .imm 0#32, ()))

public theorem large_tmp_copy {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ar_p tl_p : Val i64} {ar tl : List (BitVec 32)} {R : Mem 64 → Prop}
    {fvLit0 cref len f_bk : Val i32}
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p tl ⋆ R) m)
    (hcr_bd : cref.toNat + 3 + len.toNat ≤ ar.length) (htl_bd : len.toNat < tl.length)
    (htl_u32 : tl.length < 2 ^ 32) {cont : Val i32 → Expr Val Cont rs}
    (hcont : ∀ (new_len : Val i32) (tl' : List (BitVec 32)) (m' : Mem 64),
      tl'.length = tl.length →
      new_len.toNat = 1 + (tmpFilter ar cref.toNat f_bk len.toNat).length →
      new_len.toNat ≤ tl'.length →
      List.take new_len.toNat tl' = (fvLit0 ^^^ 1#32) :: tmpFilter ar cref.toNat f_bk len.toNat →
      (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p tl' ⋆ R) m' →
      wp Γ Q X (cont new_len) m') :
    wp Γ Q X (largeTmpCopyExpr ar_p tl_p fvLit0 cref len f_bk cont) m := by
  have htl0 := Nat.lt_of_le_of_lt (Nat.zero_le _) htl_bd
  unfold largeTmpCopyExpr
  refine head_wp_sext_lit (by decide) (by decide : (0#32).signExtend 64 = 0#64) <|
    cw_mul_vi <| cw_add_vv <| head_wp_xor (va := fvLit0) (vb := 1#32) rfl rfl <|
    wp_store_array (t := i32) (xs := tl) (i := 0) (by decide)
      (by rw [show (0#64 : BitVec 64) * 4#64 = 0#64 from rfl]; rfl) htl0
      (cw_sep_assoc_r (cw_sep_swap12 hm)) fun m0 hm0 => ?_
  refine wp_while_state (fun st : BitVec 32 × BitVec 32 × List (BitVec 32) => (st.1, st.2.1, ()))
    (fun st => len.toNat - st.2.1.toNat)
    (fun st m1 => st.2.1.toNat ≤ len.toNat ∧ st.2.2.length = tl.length ∧
      st.1.toNat = 1 + (tmpFilter ar cref.toNat f_bk st.2.1.toNat).length ∧
      st.1.toNat ≤ 1 + st.2.1.toNat ∧
      List.take st.1.toNat st.2.2 = (fvLit0 ^^^ 1#32) :: tmpFilter ar cref.toNat f_bk st.2.1.toNat ∧
      (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p st.2.2 ⋆ R) m1)
    (fun _ hJc => head_wp_jump rfl rfl <| hJc (1#32, 0#32, tl.set 0 (fvLit0 ^^^ 1#32)) m0
      ⟨Nat.zero_le _, List.length_set .., rfl, Nat.le_refl 1,
        take_one_set_zero tl (fvLit0 ^^^ 1#32) htl0, cw_sep_swap12 (cw_sep_assoc_l hm0)⟩) ?_
  intro L ⟨nl, j, tl1⟩ m1 ⟨hj_le, htl1_len, hnl_eq, hnl_le, htake, hm1⟩ hL
  rw [Blocks.get_here]; dsimp only
  refine cw_cmp_ult_jnz (fun hj => ?_) fun hnl => ?_
  · have har_j := cw_lt_of_add3_le hj hcr_bd
    have hj1 := Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hj len.isLt)
    have hnl_lt : nl.toNat < tl1.length :=
      htl1_len.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans hnl_le (Nat.add_comm 1 j.toNat ▸ hj)) htl_bd
    have hnl1 := Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hnl_lt (htl1_len.symm ▸ htl_u32))
    refine cw_ld_ar_cr3_j har_j ⟨_, cw_sep_assoc_r hm1⟩ <|
      wp_join_state (ts := [i32]) (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
        (fun st m2 => st.2.length = tl.length ∧
          st.1.toNat = 1 + (tmpFilter ar cref.toNat f_bk (j.toNat + 1)).length ∧
          st.1.toNat ≤ 1 + (j.toNat + 1) ∧
          List.take st.1.toNat st.2 =
            (fvLit0 ^^^ 1#32) :: tmpFilter ar cref.toNat f_bk (j.toNat + 1) ∧
          (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p st.2 ⋆ R) m2)
        (fun _ ⟨nl', tl2⟩ m2 ⟨hl2, hnl'eq, hnl'le, htk2, hm2⟩ => by
          rw [Blocks.get_here]; dsimp only; exact cw_add_vi <| head_wp_jump rfl rfl <|
            hL (nl', j + 1#32, tl2) m2 (by dsimp only; rw [hj1]; exact cw_sub_succ_lt hj)
              ⟨hj1.symm ▸ hj, hl2, hj1.symm ▸ hnl'eq, hj1.symm ▸ hnl'le, hj1.symm ▸ htk2, hm2⟩)
        fun Jin hJin => cw_cmp_ne_jnz (vb := f_bk) rfl (fun hne => ?_) fun heq => ?_
    · have hget := cw_get_eq ar har_j; have htf := tmpFilter_succ_ne (hget ▸ hne)
      refine cw_zidx32_ptr <| cw_st_ar_u32 hnl_lt (cw_sep_assoc_r (cw_sep_swap12 hm1)) fun m2 hm2 =>
        cw_add_vi <| head_wp_jump rfl rfl <| hJin (nl + 1#32, tl1.set nl.toNat _) m2
          ⟨(List.length_set ..).trans htl1_len, by
              rw [hnl1, htf, List.length_append, List.length_singleton, hnl_eq, Nat.add_assoc],
            by rw [hnl1, ← Nat.add_assoc]; exact Nat.add_le_add_right hnl_le 1,
            by rw [hnl1, list_take_set_append hnl_lt, htake, htf, hget, List.cons_append],
            cw_sep_swap12 (cw_sep_assoc_l hm2)⟩
    · have htf := tmpFilter_succ_eq ((cw_get_eq ar har_j).symm.trans heq)
      exact head_wp_jump rfl rfl <| hJin (nl, tl1) m1
        ⟨htl1_len, htf.symm ▸ hnl_eq, Nat.le_trans hnl_le (Nat.add_le_add_left (Nat.le_succ _) 1),
          htf.symm ▸ htake, hm1⟩
  · have hje : j = len := BitVec.eq_of_toNat_eq (cw_eq_of_le_not_lt hj_le hnl); subst hje
    exact hcont nl tl1 m1 htl1_len hnl_eq
      (htl1_len.symm ▸ Nat.le_trans hnl_le (Nat.add_comm 1 j.toNat ▸ htl_bd)) htake hm1

@[expose] public noncomputable def largeArenaCopyExpr {rs : List Ty} (ar_p tl_p ncr : Val i64)
    (new_len : Val i32) (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.add i64) (.var ncr) (.imm 3#64) fun n3 => cwB (.mul i64) (.var n3) (.imm 4#64) fun off =>
  cwB (.add i64) (.var ar_p) (.var off) fun dst =>
  .group (sig := [[i32]]) (fun _ => .cons (fun _ => cont) .nil) fun Jc =>
    cwB (.and i64) (.var ncr) (.imm 1#64) fun par =>
    cwB (.cmp .ne i64) (.var par) (.imm 0#64) fun is_odd => .jnz (.var is_odd)
      (.group (sig := [[i32]]) (fun J2 => .cons (fun k =>
         cwB (.add i32) (.var k.1) (.imm 2#32) fun k2 =>
         cwB (.cmp .ule i32) (.var k2) (.var new_len) fun c2 => .jnz (.var c2)
           (cwZIdx32Ptr dst k.1 fun dk => cwZIdx32Ptr tl_p k.1 fun tk =>
            cwU (.sext 32 64) (.imm 0#32) fun z0 => cwB (.mul i64) (.var z0) (.imm 8#64) fun m0 =>
            cwB (.add i64) (.var dk) (.var m0) fun dk0 =>
            cwU (.sext 32 64) (.imm 0#32) fun z1 => cwB (.mul i64) (.var z1) (.imm 8#64) fun m1 =>
            cwB (.add i64) (.var tk) (.var m1) fun tk0 =>
            .load i64 (.var tk0) fun v64 => .store (.var v64) (.var dk0)
              (cwB (.add i32) (.var k.1) (.imm 2#32) fun kn => .jump J2.1 (.var kn, ())))
           (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jc.1 (.var k.1, ())) .nil)
              fun Jt =>
              cwB (.cmp .ult i32) (.var k.1) (.var new_len) fun clt => .jnz (.var clt)
                (cwZIdx32Ptr dst k.1 fun dk => cwZIdx32 tl_p k.1 fun lv =>
                 .store (.var lv) (.var dk) (.jump Jt.1 ()))
                (.jump Jt.1 ()))) .nil) fun J2 => .jump J2.1 (.imm 0#32, ()))
      (.group (sig := [[i32]]) (fun J1 => .cons (fun k =>
         cwB (.cmp .ult i32) (.var k.1) (.var new_len) fun clt => .jnz (.var clt)
           (cwZIdx32Ptr dst k.1 fun dk => cwZIdx32 tl_p k.1 fun lv => .store (.var lv) (.var dk)
              (cwB (.add i32) (.var k.1) (.imm 1#32) fun kn => .jump J1.1 (.var kn, ())))
           (.jump Jc.1 (.var k.1, ()))) .nil) fun J1 => .jump J1.1 (.imm 0#32, ()))

private theorem cw_arenaCopy_step1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {ar_p tl_p ncr : Val i64} {ar' ar1 tl : List (BitVec 32)} {R : Mem 64 → Prop}
    {k new_len : Val i32} {tail : Expr Val Cont rs}
    (hm : (array (t := i32) ar_p ar' ⋆ array (t := i32) tl_p tl ⋆ R) m)
    (hl : ar'.length = ar1.length) (hk : k.toNat < new_len.toNat)
    (htl_bd : new_len.toNat ≤ tl.length) (hbd : ncr.toNat + 3 + new_len.toNat ≤ ar'.length)
    (hpfx : ∀ i, i < ncr.toNat + 3 → ar'[i]? = ar1[i]?)
    (hcp : ∀ i, i < k.toNat → ar'[ncr.toNat + 3 + i]? = tl[i]?)
    (htail : ∀ (ar'' : List (BitVec 32)) (m2 : Mem 64), ar''.length = ar1.length →
      (∀ i, i < ncr.toNat + 3 → ar''[i]? = ar1[i]?) →
      (∀ i, i < k.toNat + 1 → ar''[ncr.toNat + 3 + i]? = tl[i]?) →
      (array (t := i32) ar_p ar'' ⋆ array (t := i32) tl_p tl ⋆ R) m2 → wp Γ Q X tail m2) :
    wp Γ Q X (cwZIdx32Ptr (ar_p + (ncr + 3#64) * 4#64) k fun dk =>
      cwZIdx32 tl_p k fun lv => .store (.var lv) (.var dk) tail) m := by
  have hktl := Nat.lt_of_lt_of_le hk htl_bd
  have hstep := arenaCopy_set1 hl hbd hk htl_bd hpfx hcp; rw [← cw_get_eq tl hktl] at hstep
  exact cw_zidx32_ptr <| cw_zidx32 hktl ⟨_, cw_sep_assoc_r (cw_sep_swap12 hm)⟩ <|
    wp_store_array (t := i32) (xs := ar') (by decide) (cw_u32_copy_addr ar_p ncr k)
      (cw_lt_of_add3_le hk hbd) (cw_sep_assoc_r hm) fun m2 hm2 =>
      htail _ m2 hstep.1 hstep.2.1 hstep.2.2 (cw_sep_assoc_l hm2)

private noncomputable def LargeArenaCopyDoneProp (ar_p tl_p ncr : Val i64)
    (ar1 tl : List (BitVec 32)) (new_len : Val i32) (R : Mem 64 → Prop)
    (ar' : List (BitVec 32)) (m' : Mem 64) : Prop :=
  ar'.length = ar1.length ∧ (∀ i, i < ncr.toNat + 3 → ar'[i]? = ar1[i]?) ∧
    (∀ i, i < new_len.toNat → ar'[ncr.toNat + 3 + i]? = tl[i]?) ∧
    (array (t := i32) ar_p ar' ⋆ array (t := i32) tl_p tl ⋆ R) m'
private noncomputable def LargeArenaCopyLoopInv (ar_p tl_p ncr : Val i64)
    (ar1 tl : List (BitVec 32)) (new_len : Val i32) (R : Mem 64 → Prop)
    (k : BitVec 32) (ar' : List (BitVec 32)) (m' : Mem 64) : Prop :=
  k.toNat ≤ new_len.toNat ∧ ar'.length = ar1.length ∧
    (∀ i, i < ncr.toNat + 3 → ar'[i]? = ar1[i]?) ∧
    (∀ i, i < k.toNat → ar'[ncr.toNat + 3 + i]? = tl[i]?) ∧
    (array (t := i32) ar_p ar' ⋆ array (t := i32) tl_p tl ⋆ R) m'
private theorem cw_add_zero_mul8 (p : BitVec 64) : p + 0#64 * 8#64 = p := BitVec.add_zero p

public theorem large_arena_copy {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ar_p tl_p ncr : Val i64} {ar ar1 tl : List (BitVec 32)} {R : Mem 64 → Prop}
    {new_len : Val i32} (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) tl_p tl ⋆ R) m)
    (hlen_eq : ar.length = ar1.length) (hbd : ncr.toNat + 3 + new_len.toNat ≤ ar.length)
    (har_u32 : ncr.toNat + 3 + new_len.toNat < 2 ^ 32) (htl_bd : new_len.toNat ≤ tl.length)
    (hpfx : ∀ i : Nat, i < ncr.toNat + 3 → ar[i]? = ar1[i]?) {cont : Expr Val Cont rs}
    (hcont : ∀ (ar' : List (BitVec 32)) (m' : Mem 64), ar'.length = ar1.length →
      (∀ i : Nat, i < ncr.toNat + 3 → ar'[i]? = ar1[i]?) →
      (∀ i : Nat, i < new_len.toNat → ar'[ncr.toNat + 3 + i]? = tl[i]?) →
      (array (t := i32) ar_p ar' ⋆ array (t := i32) tl_p tl ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (largeArenaCopyExpr ar_p tl_p ncr new_len cont) m := by
  unfold largeArenaCopyExpr
  refine cw_add_vi <| cw_mul_vi <| cw_add_vv <|
    wp_join_state (ts := [i32]) (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
      (fun st m' => LargeArenaCopyDoneProp ar_p tl_p ncr ar1 tl new_len R st.2 m')
      (fun _ ⟨_, ar'⟩ m' ⟨hl', hpfx', hcp', hm'⟩ => by
        rw [Blocks.get_here]; exact hcont ar' m' hl' hpfx' hcp' hm')
      fun Jc hJc => head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
        (fun _ => ?_) (fun _ => ?_)
  · refine wp_while_state (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
      (fun st => new_len.toNat - st.1.toNat)
      (fun st m' => LargeArenaCopyLoopInv ar_p tl_p ncr ar1 tl new_len R st.1 st.2 m')
      (fun _ hJ2 => head_wp_jump rfl rfl <| hJ2 (0#32, ar) m ⟨Nat.zero_le _, hlen_eq, hpfx,
        fun _ h => absurd h (Nat.not_lt_zero _), hm⟩) ?_
    intro L ⟨k, ar'⟩ m' ⟨hk_le, hl', hpfx', hcp', hm'⟩ hL; rw [Blocks.get_here]; dsimp only
    have hbd' : ncr.toNat + 3 + new_len.toNat ≤ ar'.length := (hl'.trans hlen_eq.symm).symm ▸ hbd
    have hku : (k + 2#32).toNat = k.toNat + 2 := by
      rw [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (cw_add2_lt_u32 hk_le har_u32)]
    refine cw_add_vi <| head_wp_cmp_ule (va := k + 2#32) (vb := new_len) rfl rfl <|
      head_wp_jnz rfl (fun hule => ?_) fun hnule => ?_
    · have hk2 : k.toNat + 2 ≤ new_len.toNat := hku ▸ of_decide_eq_true hule
      have hk1 : k.toNat + 1 < new_len.toNat := hk2
      have hpair_ar : (ncr.toNat + 3 + k.toNat) + 1 < ar'.length :=
        Nat.add_assoc (ncr.toNat + 3) k.toNat 1 ▸ cw_lt_of_add3_le hk1 hbd'
      have hpair_tl := Nat.lt_of_lt_of_le hk1 htl_bd
      have ha_ar : _ = ar_p + BitVec.ofNat 64 (4 * (ncr.toNat + 3 + k.toNat)) :=
        (cw_add_zero_mul8 (ar_p + (ncr + 3#64) * 4#64 + k.setWidth 64 * 4#64)).trans
          (cw_u32_copy_addr ar_p ncr k)
      have ha_tl : _ = tl_p + BitVec.ofNat 64 (4 * k.toNat) :=
        (cw_add_zero_mul8 (tl_p + k.setWidth 64 * 4#64)).trans (cw_addr_u32 tl_p k)
      have hm_tl := cw_sep_assoc_r (cw_sep_swap12 hm')
      rw [Watch.array32_focus_pair tl_p tl hpair_tl, ← ha_tl, sep_assoc] at hm_tl
      have hm_ar := cw_sep_assoc_r hm'
      rw [Watch.array32_focus_pair ar_p ar' hpair_ar, ← ha_ar, sep_assoc] at hm_ar
      refine cw_zidx32_ptr <| cw_zidx32_ptr <|
        head_wp_sext_lit (by decide) (by decide : (0#32).signExtend 64 = 0#64) <|
        cw_mul_vi <| cw_add_vv <|
        head_wp_sext_lit (by decide) (by decide : (0#32).signExtend 64 = 0#64) <|
        cw_mul_vi <| cw_add_vv <| wp_load_cell64 hm_tl <| wp_store_cell64 hm_ar fun m2 hm2 => ?_
      dsimp only [Arg.val] at hm2
      rw [ha_ar, ← sep_assoc, ← Watch.array32_set_pair ar_p ar' hpair_ar] at hm2
      have hstep := arenaCopy_set2 hl' hbd' hk1 htl_bd hpfx' hcp'
      rw [← cw_get_eq tl (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk1) htl_bd),
        ← cw_get_eq tl hpair_tl] at hstep
      exact cw_add_vi <| head_wp_jump rfl rfl <| hL (k + 2#32, _) m2 (by
          dsimp only; rw [hku]
          exact Nat.sub_lt_sub_left (Nat.lt_of_succ_lt hk1) (Nat.lt_add_of_pos_right (by decide)))
        ⟨hku.symm ▸ hk2, hstep.1, hstep.2.1, hku.symm ▸ hstep.2.2, cw_sep_assoc_l hm2⟩
    · refine wp_join_state0 (α := List (BitVec 32))
        (LargeArenaCopyDoneProp ar_p tl_p ncr ar1 tl new_len R)
        (fun _ ar2 m2 h2 => by
          rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJc (k, ar2) m2 h2))
        fun Jt hJt => cw_cmp_ult_jnz (fun hk1 => ?_) fun hnk1 => ?_
      · have hk_eq : k.toNat + 1 = new_len.toNat := Nat.le_antisymm hk1
          (Nat.le_of_lt_succ (Nat.lt_of_not_ge fun h => of_decide_eq_false hnule (hku.symm ▸ h)))
        exact cw_arenaCopy_step1 hm' hl' hk1 htl_bd hbd' hpfx' hcp'
          fun ar'' m2 hl'' hp'' hcp'' hm2 => head_wp_jump rfl rfl <|
            hJt ar'' m2 ⟨hl'', hp'', hk_eq ▸ hcp'', hm2⟩
      · have hke : k = new_len := BitVec.eq_of_toNat_eq (cw_eq_of_le_not_lt hk_le hnk1); subst hke
        exact head_wp_jump rfl rfl (hJt ar' m' ⟨hl', hpfx', hcp', hm'⟩)
  · refine wp_while_state (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
      (fun st => new_len.toNat - st.1.toNat)
      (fun st m' => LargeArenaCopyLoopInv ar_p tl_p ncr ar1 tl new_len R st.1 st.2 m')
      (fun _ hJ1 => head_wp_jump rfl rfl <| hJ1 (0#32, ar) m
        ⟨Nat.zero_le _, hlen_eq, hpfx, fun _ h => absurd h (Nat.not_lt_zero _), hm⟩) ?_
    intro L ⟨k, ar'⟩ m' ⟨hk_le, hl', hpfx', hcp', hm'⟩ hL; rw [Blocks.get_here]; dsimp only
    have hbd' : ncr.toNat + 3 + new_len.toNat ≤ ar'.length := (hl'.trans hlen_eq.symm).symm ▸ hbd
    refine cw_cmp_ult_jnz (fun hk => ?_) fun hnk => ?_
    · have hk1 := Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hk new_len.isLt)
      exact cw_arenaCopy_step1 hm' hl' hk htl_bd hbd' hpfx' hcp'
        fun ar'' m2 hl'' hp'' hcp'' hm2 => cw_add_vi <| head_wp_jump rfl rfl <|
          hL (k + 1#32, ar'') m2 (by dsimp only; rw [hk1]; exact cw_sub_succ_lt hk)
            ⟨hk1.symm ▸ hk, hl'', hp'', hk1.symm ▸ hcp'', hm2⟩
    · have hke : k = new_len := BitVec.eq_of_toNat_eq (cw_eq_of_le_not_lt hk_le hnk); subst hke
      exact head_wp_jump rfl rfl (hJc (k, ar') m' ⟨hl', hpfx', hcp', hm'⟩)

/-! ## 4. Phase 3 Reverse Compaction AST & WP Proofs -/

@[expose] public noncomputable def phase3Expr {rs : List Ty} (sb_p : Val i64) (sc bk mn : Val i32)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun J7 => .cons (fun cur =>
    cwB (.cmp .ugt i32) (.var cur.1) (.imm 0#32) fun c0 => .jnz (.var c0)
      (cwB (.sub i32) (.var cur.1) (.imm 1#32) fun k1 =>
       cwB (.add i32) (.var sc) (.var k1) fun roi => cwZIdx32 sb_p roi fun ro_prev =>
       cwB (.mul i32) (.imm 3#32) (.var sc) fun sc3 =>
       cwB (.add i32) (.var sc3) (.var cur.1) fun poi => cwZIdx32 sb_p poi fun po_cur =>
       .group (sig := [[i32]]) (fun _ => .cons (fun po_prev =>
         .group (sig := [[i32]]) (fun Jj => .cons (fun j =>
           cwB (.cmp .ult i32) (.var j.1) (.var mn) fun cj => .jnz (.var cj)
             (cwB (.add i32) (.var po_cur) (.var j.1) fun pij => cwZIdx32 sb_p pij fun sel =>
              .group (sig := [[]]) (fun _ => .cons (fun _ =>
                cwB (.add i32) (.var ro_prev) (.var j.1) fun rd_i =>
                cwZIdx32Ptr sb_p rd_i fun rd_p =>
                cwB (.add i32) (.var ro_prev) (.var sel) fun rs_i => cwZIdx32 sb_p rs_i fun rv =>
                .store (.var rv) (.var rd_p) (cwB (.add i32) (.var j.1) (.imm 1#32) fun j1 =>
                  .jump Jj.1 (.var j1, ()))) .nil) fun Jm =>
                cwB (.cmp .ugt i32) (.var cur.1) (.imm 1#32) fun cg1 => .jnz (.var cg1)
                  (cwB (.add i32) (.var po_prev.1) (.var j.1) fun pd_i =>
                   cwZIdx32Ptr sb_p pd_i fun pd_p =>
                   cwB (.add i32) (.var po_prev.1) (.var sel) fun ps_i =>
                   cwZIdx32 sb_p ps_i fun pv =>
                   .store (.var pv) (.var pd_p) (.jump Jm.1 ())) (.jump Jm.1 ()))
             (cwB (.mul i32) (.imm 2#32) (.var sc) fun sc2 =>
              cwB (.sub i32) (.var cur.1) (.imm 1#32) fun k1' =>
              cwB (.add i32) (.var sc2) (.var k1') fun qi => cwZIdx32Ptr sb_p qi fun qp =>
              .store (.var mn) (.var qp) (cwB (.sub i32) (.var cur.1) (.imm 1#32) fun k1'' =>
                .jump J7.1 (.var k1'', ())))) .nil) fun Jj => .jump Jj.1 (.imm 0#32, ())) .nil)
         fun Jp => cwB (.cmp .ugt i32) (.var cur.1) (.imm 1#32) fun cg1 => .jnz (.var cg1)
             (cwB (.mul i32) (.imm 3#32) (.var sc) fun sc3' =>
              cwB (.sub i32) (.var cur.1) (.imm 1#32) fun k1' =>
              cwB (.add i32) (.var sc3') (.var k1') fun pi => cwZIdx32 sb_p pi fun pv =>
              .jump Jp.1 (.var pv, ())) (.jump Jp.1 (.imm 0#32, ())))
      cont) .nil) fun J7 => .jump J7.1 (.var bk, ())

private noncomputable def phase3JmExpr {rs : List Ty} (sb_p : Val i64)
    (cur ro_prev po_prev j sel : Val i32) (Jj : Cont [i32]) : Expr Val Cont rs :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    cwB (.add i32) (.var ro_prev) (.var j) fun rd_i => cwZIdx32Ptr sb_p rd_i fun rd_p =>
    cwB (.add i32) (.var ro_prev) (.var sel) fun rs_i => cwZIdx32 sb_p rs_i fun rv =>
    .store (.var rv) (.var rd_p) (cwB (.add i32) (.var j) (.imm 1#32) fun j1 =>
      .jump Jj (.var j1, ()))) .nil) fun Jm =>
    cwB (.cmp .ugt i32) (.var cur) (.imm 1#32) fun cg1 => .jnz (.var cg1)
      (cwB (.add i32) (.var po_prev) (.var j) fun pd_i => cwZIdx32Ptr sb_p pd_i fun pd_p =>
       cwB (.add i32) (.var po_prev) (.var sel) fun ps_i => cwZIdx32 sb_p ps_i fun pv =>
       .store (.var pv) (.var pd_p) (.jump Jm.1 ())) (.jump Jm.1 ())
private noncomputable def phase3InnerExpr {rs : List Ty} (sb_p : Val i64)
    (sc mn cur ro_prev po_cur po_prev : Val i32) (J7 : Cont [i32]) : Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun Jj => .cons (fun j =>
    cwB (.cmp .ult i32) (.var j.1) (.var mn) fun cj => .jnz (.var cj)
      (cwB (.add i32) (.var po_cur) (.var j.1) fun pij => cwZIdx32 sb_p pij fun sel =>
       phase3JmExpr sb_p cur ro_prev po_prev j.1 sel Jj.1)
      (cwB (.mul i32) (.imm 2#32) (.var sc) fun sc2 =>
       cwB (.sub i32) (.var cur) (.imm 1#32) fun k1' =>
       cwB (.add i32) (.var sc2) (.var k1') fun qi => cwZIdx32Ptr sb_p qi fun qp =>
       .store (.var mn) (.var qp) (cwB (.sub i32) (.var cur) (.imm 1#32) fun k1'' =>
         .jump J7 (.var k1'', ())))) .nil) fun Jj => .jump Jj.1 (.imm 0#32, ())
private noncomputable def Phase3JmJoinInv (cv mv al : Nat) (sb_p : Val i64) (sc bk mn cur : Val i32)
    (scap : Nat) (ar sb1 : List (BitVec 32)) (R : Mem 64 → Prop)
    (sb3 : List (BitVec 32)) (m3 : Mem 64) : Prop :=
  Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat cur.toNat ar sb3 ∧
    (∀ q < 4 * sc.toNat, sb3[q]? = sb1[q]?) ∧ (array (t := i32) sb_p sb3 ⋆ R) m3
private theorem phase3_jm_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sb_p : Val i64} {sb1 sb2 ar : List (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {cv mv al scap : Nat} {sc bk mn cur po_prev j : Val i32} {Jj : Cont [i32]}
    (hscap_u32 : scap < 2 ^ 32) (hcur0 : 0 < cur.toNat) (hj : j.toNat < mn.toNat)
    (hj1 : (j + 1#32).toNat = j.toNat + 1)
    (hpo_eq : 1 < cur.toNat → po_prev = sb1[3 * sc.toNat + (cur.toNat - 1)]?.getD 0#32)
    (hinv2 : Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat cur.toNat ar sb2)
    (hhdr : ∀ q < 4 * sc.toNat, sb2[q]? = sb1[q]?) (hm2 : (array (t := i32) sb_p sb2 ⋆ R) m2)
    {hidx1 : (sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat < sb2.length}
    (he1 : sb2[(sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat]'hidx1 =
      sb2[(sb2[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat]?.getD 0#32)
    (hLj : ∀ (st : BitVec 32 × List (BitVec 32)) (m' : Mem 64),
      mn.toNat - st.1.toNat < mn.toNat - j.toNat →
      st.1.toNat ≤ mn.toNat ∧ Phase3JmJoinInv cv mv al sb_p sc bk mn cur scap ar sb1 R st.2 m' →
      Jj (st.1, ()) m') :
    wp Γ Q X (phase3JmExpr sb_p cur (sb1[sc.toNat + (cur.toNat - 1)]?.getD 0#32) po_prev j
      (sb2[(sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat]'hidx1) Jj) m2 := by
  unfold phase3JmExpr
  have hcur_p_le := Nat.le_trans (Nat.sub_le _ 1) hinv2.cur_le
  have hcur_p_sc := Nat.lt_of_le_of_lt hcur_p_le hinv2.bk_lt
  have hrc2 := hinv2.row_ok cur.toNat hinv2.cur_le
  have hrp2 := hinv2.row_ok (cur.toNat - 1) hcur_p_le
  have hsel_lt := hinv2.po_ok cur.toNat hcur0 (Nat.le_refl _) j.toNat
    ((hrc2.2.2.2.2.1 (Nat.le_refl _)).symm ▸ hj)
  have hsc1 := cw_add_lt_4mul hcur_p_sc
  have hsc2 := cw_mul_add_lt_4mul (by decide : 2 < 4) hcur_p_sc
  have hsc3 := cw_mul_add_lt_4mul (by decide : 3 < 4) hcur_p_sc
  refine wp_join_state (ts := []) (fun _ => ())
    (Phase3JmJoinInv cv mv al sb_p sc bk mn cur scap ar sb1 R) ?_ ?_
  · intro _ sb3 m3 ⟨hinv3, hhdr3, hm3⟩; rw [Blocks.get_here]
    have hro_p3 := hinv3.row_ok (cur.toNat - 1) hcur_p_le
    have hqn_nat : sb3[2 * sc.toNat + (cur.toNat - 1)]?.getD 0#32 =
        sb2[2 * sc.toNat + (cur.toNat - 1)]?.getD 0#32 := by rw [hhdr3 _ hsc2, hhdr _ hsc2]
    have hj_qn3 := Nat.lt_of_lt_of_le hj hro_p3.2.2.1; have hsel_lt3 := hqn_nat.symm ▸ hsel_lt
    exact cw_sb_copy_elem hinv3.sb_len hscap_u32 (by rw [hhdr3 _ hsc1]) (by rw [he1]) hro_p3.2.1
      hro_p3.2.2.2.1 hj_qn3 hsel_lt3 hhdr3 hm3 fun m4 hhdr4 hm4 =>
      cw_add_vi <| head_wp_jump rfl rfl <|
        hLj (j + 1#32, _) m4 (by dsimp only; rw [hj1]; exact cw_sub_succ_lt hj)
          ⟨hj1.symm ▸ hj, phase3Inv_set_ro hinv3 hcur_p_le hj_qn3 hsel_lt3, hhdr4, hm4⟩
  · intro Jm hJm
    refine cw_cmp_ugt_vi (fun hg1 => ?_) fun _ =>
      head_wp_jump rfl rfl (hJm sb2 m2 ⟨hinv2, hhdr, hm2⟩)
    have hcur_p_pos : 0 < cur.toNat - 1 := Nat.sub_pos_of_lt hg1
    have hpp := hrp2.2.2.2.2.2.2 hcur_p_pos; have hj_qn2 := Nat.lt_of_lt_of_le hj hrp2.2.2.1
    exact cw_sb_copy_elem hinv2.sb_len hscap_u32 (by rw [hpo_eq hg1, hhdr _ hsc3]) (by rw [he1])
      hpp.1 hpp.2.2 hj_qn2 hsel_lt hhdr hm2 fun m3 hhdr3 hm3 => head_wp_jump rfl rfl <|
      hJm _ m3 ⟨phase3Inv_set_po hinv2 hcur_p_pos hcur_p_le hj_qn2 hsel_lt, hhdr3, hm3⟩
private theorem phase3_inner_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sb_p : Val i64} {sb1 ar : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {cv mv al scap : Nat} {sc bk mn cur po_prev : Val i32} {J7 : Cont [i32]}
    (hscap_u32 : scap < 2 ^ 32) (hcur0 : 0 < cur.toNat)
    (hcur1 : (cur - 1#32).toNat = cur.toNat - 1)
    (hpo_eq : 1 < cur.toNat → po_prev = sb1[3 * sc.toNat + (cur.toNat - 1)]?.getD 0#32)
    (hinv1 : Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat cur.toNat ar sb1)
    (hm1 : (array (t := i32) sb_p sb1 ⋆ R) m1)
    (hL : ∀ (st : BitVec 32 × List (BitVec 32)) (m' : Mem 64), st.1.toNat < cur.toNat →
      Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat st.1.toNat ar st.2 ∧
        (array (t := i32) sb_p st.2 ⋆ R) m' → J7 (st.1, ()) m') :
    wp Γ Q X (phase3InnerExpr sb_p sc mn cur (sb1[sc.toNat + (cur.toNat - 1)]?.getD 0#32)
      (sb1[3 * sc.toNat + cur.toNat]?.getD 0#32) po_prev J7) m1 := by
  unfold phase3InnerExpr
  refine wp_while_state (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
    (fun st => mn.toNat - st.1.toNat) (fun st m2 =>
      st.1.toNat ≤ mn.toNat ∧ Phase3JmJoinInv cv mv al sb_p sc bk mn cur scap ar sb1 R st.2 m2)
    (fun _ hJj => head_wp_jump rfl rfl <| hJj (0#32, sb1) m1
      ⟨Nat.zero_le _, hinv1, fun _ _ => rfl, hm1⟩) ?_
  intro Lj ⟨j, sb2⟩ m2 ⟨_, hinv2, hhdr, hm2⟩ hLj; rw [Blocks.get_here]; dsimp only
  have hcur_sc := Nat.lt_of_le_of_lt hinv2.cur_le hinv2.bk_lt
  have hcur_p_sc := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ 1) hinv2.cur_le) hinv2.bk_lt
  have hrc2 := hinv2.row_ok cur.toNat hinv2.cur_le
  have hpo_c2 : sb2[3 * sc.toNat + cur.toNat]?.getD 0#32 =
      sb1[3 * sc.toNat + cur.toNat]?.getD 0#32 :=
    by rw [hhdr _ (cw_mul_add_lt_4mul (by decide : 3 < 4) hcur_sc)]
  refine cw_cmp_ult_jnz (fun hj => ?_) fun _ => ?_
  · have hj1 := Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hj mn.isLt)
    have hidx1 : (sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat < sb2.length :=
      hpo_c2 ▸ hinv2.sb_len.symm ▸ Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj hrc2.2.2.1) _) (hrc2.2.2.2.2.2.2 hcur0).2.2
    have hpo_c_idx : (sb1[3 * sc.toNat + cur.toNat]?.getD 0#32 + j).toNat =
        (sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat :=
      Common.bv32_add_toNat (Nat.lt_trans (hinv2.sb_len ▸ hidx1) hscap_u32)
    have hidx_bv := hpo_c_idx.symm ▸ hidx1
    refine cw_add_vv <| cw_zidx32 hidx_bv ⟨_, hm2⟩ ?_
    have hget_eq : sb2[(sb1[3 * sc.toNat + cur.toNat]?.getD 0#32 + j).toNat]'hidx_bv =
        sb2[(sb1[3 * sc.toNat + cur.toNat]?.getD 0#32).toNat + j.toNat]'hidx1 := by congr 1
    rw [hget_eq]
    exact phase3_jm_wp hscap_u32 hcur0 hj hj1 hpo_eq hinv2 hhdr hm2
      (by rw [cw_get_eq sb2 hidx1, hpo_c2]) hLj
  · have ⟨hq_lt_sb, hq_idx⟩ :=
      cw_p3_meta hinv2 hscap_u32 (c := 2) (by decide) (hcur1.symm ▸ hcur_p_sc)
    refine head_wp_mul (va := 2#32) (vb := sc) rfl rfl <|
      head_wp_sub (va := cur) (vb := 1#32) rfl rfl <| cw_add_vv <| cw_zidx32_ptr <|
      cw_st_ar_u32 (hq_idx.symm ▸ hq_lt_sb) hm2 fun m3 hm3 =>
      head_wp_sub (va := cur) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
      hL (cur - 1#32, _) m3 (by dsimp only; rw [hcur1]; exact Nat.sub_lt hcur0 (by decide))
        ⟨by rw [hq_idx, hcur1]
            simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
              phase3Inv_finish_row hinv2 hcur0, hm3⟩

public theorem phase3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sb_p : Val i64} {sb ar : List (BitVec 32)} {R : Mem 64 → Prop}
    {cv mv al scap : Nat} {sc bk mn : Val i32} (hm : (array (t := i32) sb_p sb ⋆ R) m)
    (hinv : Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat bk.toNat ar sb)
    (hscap_u32 : scap < 2 ^ 32) {cont : Expr Val Cont rs}
    (hcont : ∀ (sb' : List (BitVec 32)) (m' : Mem 64),
      Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat 0 ar sb' →
      (array (t := i32) sb_p sb' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (phase3Expr sb_p sc bk mn cont) m := by
  unfold phase3Expr
  refine wp_while_state (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
    (fun st => st.1.toNat)
    (fun st m1 => Phase3Inv cv mv al sc.toNat scap bk.toNat mn.toNat st.1.toNat ar st.2 ∧
      (array (t := i32) sb_p st.2 ⋆ R) m1)
    (fun _ hJ7 => head_wp_jump rfl rfl (hJ7 (bk, sb) m ⟨hinv, hm⟩)) ?_
  intro L ⟨cur, sb1⟩ m1 ⟨hinv1, hm1⟩ hL; rw [Blocks.get_here]; dsimp only
  refine cw_cmp_ugt_vi (fun hcur0 => ?_) fun hncur0 => ?_
  · have hcur_sc := Nat.lt_of_le_of_lt hinv1.cur_le hinv1.bk_lt
    have hcur_p_sc := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ 1) hinv1.cur_le) hinv1.bk_lt
    have hcur1 := Common.bv32_sub1_toNat hcur0
    have hro_p_sb : sc.toNat + (cur.toNat - 1) < sb1.length :=
      hinv1.sb_len.symm ▸ Nat.lt_of_lt_of_le (cw_add_lt_4mul hcur_p_sc) hinv1.sc4_le
    have hro_p_lt : (sc + (cur - 1#32)).toNat = sc.toNat + (cur.toNat - 1) := by
      rw [Common.bv32_add_toNat (by
        rw [hcur1]; exact Nat.lt_trans (hinv1.sb_len ▸ hro_p_sb) hscap_u32), hcur1]
    have ⟨hpo_c_sb, hpo_c_lt⟩ := cw_p3_meta hinv1 hscap_u32 (c := 3) (by decide) hcur_sc
    have ⟨hpo_p_sb, hpo_p_lt⟩ :=
      cw_p3_meta hinv1 hscap_u32 (c := 3) (by decide) (hcur1.symm ▸ hcur_p_sc)
    refine head_wp_sub (va := cur) (vb := 1#32) rfl rfl <| cw_add_vv <|
      cw_zidx32 (hro_p_lt.symm ▸ hro_p_sb) ⟨_, hm1⟩ <|
      head_wp_mul (va := 3#32) (vb := sc) rfl rfl <| cw_add_vv <|
      cw_zidx32 (hpo_c_lt.symm ▸ hpo_c_sb) ⟨_, hm1⟩ <|
      wp_join_state1 (t := i32) (fun x => x) (fun po_prev m2 =>
        (1 < cur.toNat → po_prev = sb1[3 * sc.toNat + (cur.toNat - 1)]?.getD 0#32) ∧ m2 = m1)
        ?_ ?_
    · intro _ po_prev m2 ⟨hpo_eq, hm2⟩; subst hm2; rw [Blocks.get_here]; dsimp only
      rw [show sb1[(sc + (cur - 1#32)).toNat]'(hro_p_lt.symm ▸ hro_p_sb) =
            sb1[sc.toNat + (cur.toNat - 1)]?.getD 0#32 by
          rw [cw_get_eq sb1 (hro_p_lt.symm ▸ hro_p_sb), hro_p_lt],
        show sb1[(3#32 * sc + cur).toNat]'(hpo_c_lt.symm ▸ hpo_c_sb) =
            sb1[3 * sc.toNat + cur.toNat]?.getD 0#32 by
          rw [cw_get_eq sb1 (hpo_c_lt.symm ▸ hpo_c_sb), hpo_c_lt]]
      exact phase3_inner_wp hscap_u32 hcur0 hcur1 hpo_eq hinv1 hm1 hL
    · intro Jp hJp
      refine cw_cmp_ugt_vi (fun _ =>
        head_wp_mul (va := 3#32) (vb := sc) rfl rfl <|
        head_wp_sub (va := cur) (vb := 1#32) rfl rfl <| cw_add_vv <|
        cw_zidx32 (hpo_p_lt.symm ▸ hpo_p_sb) ⟨_, hm1⟩ <| head_wp_jump (vs := (_, ())) rfl rfl <|
        hJp _ m1 ⟨fun _ => by
          dsimp only [Arg.val]; rw [cw_get_eq sb1 (hpo_p_lt.symm ▸ hpo_p_sb), hpo_p_lt, hcur1],
          rfl⟩)
        fun hng1 => head_wp_jump rfl rfl (hJp 0#32 m1 ⟨fun h => absurd h hng1, rfl⟩)
  · have hcz : cur = 0#32 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_not_pos hncur0); subst hcz
    exact hcont sb1 m1 hinv1 hm1

/-! ## 5. Phase 4 Large Unwatch Loop AST & WP Proof -/

@[expose] public noncomputable def phase4UnwatchExpr {rs : List Ty} (hp fl_p ar_p : Val i64)
    (cref len : Val i32) (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun Ju => .cons (fun j =>
    cwB (.cmp .ult i32) (.var j.1) (.var len) fun cj => .jnz (.var cj)
      (cwU (.zext 32 64) (.var cref) fun zc => cwB (.add i64) (.var zc) (.imm 3#64) fun zc3 =>
       cwU (.zext 32 64) (.var j.1) fun zj => cwB (.add i64) (.var zc3) (.var zj) fun ai =>
       cwIdx32 ar_p ai fun lit => cwB (.lshr i32) (.var lit) (.imm 1#32) fun v1 =>
       cwZIdx32Ptr fl_p v1 fun fp1 => cwB (.lshr i32) (.var lit) (.imm 1#32) fun v2 =>
       cwZIdx32 fl_p v2 fun fl0 => cwB (.or i32) (.var fl0) (.imm 16#32) fun fl1 =>
       .store (.var fl1) (.var fp1) (.call (as := [i64, i32, i32]) (bs := [])
         "kissat_factor_unwatch_large" (Arg.var hp, Arg.var lit, Arg.var cref, ()) fun _ =>
         cwB (.add i32) (.var j.1) (.imm 1#32) fun j1 => .jump Ju.1 (.var j1, ())))
      cont) .nil) fun Ju => .jump Ju.1 (.imm 0#32, ())

private theorem cw_unwatch_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {wu_cur : BitVec 64} {lit cref : BitVec 32}
    {fl' : List (BitVec 32)} {k : Expr Val Cont rs}
    (st1 : CommitState F0 F_cur h0 vs0 (h.set_wusable wu_cur) vs1)
    (hu : Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec factorCommitArrs))
    (hm_f : (Eq ((h.set_wusable wu_cur).At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena vs1.arena) ⋆ (ArrSet (h.set_wusable wu_cur)
        (factorCommitArrs.filter fun x => decide ¬x ∈ [.flags, .arena]) vs1 ⋆ R)) m)
    (hfl_len : fl'.length = vs1.flags.length)
    (hk : ∀ (wu' : BitVec 64) (vs2 : ArrVals) (m2 : Mem 64),
      CommitState F0 F_cur h0 vs0 (h.set_wusable wu') vs2 → vs2.arena = vs1.arena →
      vs2.repr = vs1.repr → vs2.scratch_buf = vs1.scratch_buf →
      (Eq ((h.set_wusable wu').At hp) ⋆ ArrSet (h.set_wusable wu') factorCommitArrs vs2 ⋆ R) m2 →
      wp Γ Q X k m2) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_factor_unwatch_large"
      (Arg.var hp, Arg.var lit, Arg.var cref, ()) fun _ => k) m := by
  let vs1' := vs1.set .flags fl'
  have hm_u : (Eq ((h.set_wusable wu_cur).At hp) ⋆ ArrSet (h.set_wusable wu_cur)
      factorCommitArrs vs1' ⋆ R) m := by
    refine arrSet_uncarve_sep (by decide : [.flags, .arena] ⊆ factorCommitArrs) (by decide)
      (by decide : ([.flags, .arena] : List ArrayFieldTag).Nodup)
      (FullHdr.CfgEq.refl (h.set_wusable wu_cur))
      (fun a _ hno => ArrVals.get_set_ne vs1
        (fun heq => hno (by subst heq; exact List.mem_cons_self)) _) ?_
    have hfa_eq' : ArrSet (h.set_wusable wu_cur) [.flags, .arena] vs1' = (array (t := i32) h.flags
        fl' ⋆ array (t := i32) h.arena vs1.arena) := by
      simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp]; rfl
    rw [hfa_eq']; exact hm_f
  refine head_wp_call (vs := (hp, lit, cref, ())) rfl (hu _ _ _ _ ?_)
  refine ⟨h.set_wusable wu_cur, vs1', R, by decide, by decide, watchHdrBounds_of_factor st1.bounds,
    arrLensOk_set_same_len st1.lens hfl_len, st1.wit.watches.layout, hm_u, ?_⟩
  intro wvec' wstk' wu' m2 h_u vs_u hlen2 _ _ _ hfw2 hm2
  have st2 := commitState_unwatch (commitState_set_flags st1 hfl_len) hlen2
    fun hwat => hfw2 F_cur h.arena_len.toNat vs1.arena hwat
  have heq := cw_set_wusable_over h wu_cur wu'
  dsimp only [h_u, vs_u, vs1'] at hm2; rw [heq] at st2 hm2; exact hk wu' _ m2 st2 rfl rfl rfl hm2

public theorem phase4_unwatch_large {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {cref len : Val i32}
    (st : CommitState F0 F_cur h0 vs0 h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m)
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec)
    (hcr_bd : cref.toNat + 3 + len.toNat ≤ vs.arena.length) (hlits : ∀ j : Nat, j < len.toNat →
      (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    {cont : Expr Val Cont rs} (hcont : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CommitState F0 F_cur h0 vs0 h' vs' → (∃ wu', h' = h.set_wusable wu') →
      vs'.arena = vs.arena → vs'.repr = vs.repr → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (phase4UnwatchExpr hp h.flags h.arena cref len cont) m := by
  have hu := factorUnwatchLargeArr_of_spec factorCommitArrs hUnwatch; unfold phase4UnwatchExpr
  refine wp_while_state (fun st : BitVec 32 × FullHdr × ArrVals => (st.1, ()))
    (fun st => len.toNat - st.1.toNat)
    (fun st m1 => st.1.toNat ≤ len.toNat ∧ CommitState F0 F_cur h0 vs0 st.2.1 st.2.2 ∧
      (∃ wu', st.2.1 = h.set_wusable wu') ∧ st.2.2.arena = vs.arena ∧ st.2.2.repr = vs.repr ∧
      st.2.2.scratch_buf = vs.scratch_buf ∧
      (Eq (st.2.1.At hp) ⋆ ArrSet st.2.1 factorCommitArrs st.2.2 ⋆ R) m1)
    (fun _ hJu => head_wp_jump rfl rfl <| hJu (0#32, h, vs) m
      ⟨Nat.zero_le _, st, ⟨h.wusable, (cw_set_wusable_self h).symm⟩, rfl, rfl, rfl, hm⟩)
    fun L ⟨j, h1, vs1⟩ m1 ⟨hj_le, st1, hwu, har1, hrep1, hsb1, hm1⟩ hL => ?_
  rw [Blocks.get_here]; dsimp only
  refine cw_cmp_ult_jnz (fun hj => ?_) fun hnl => ?_
  · rcases hwu with ⟨wu_cur, rfl⟩
    have hfl_len : vs1.flags.length = h.max_vars.toNat := st1.lens .flags (by decide)
    have har_j : cref.toNat + 3 + j.toNat < vs1.arena.length :=
      har1.symm ▸ cw_lt_of_add3_le hj hcr_bd
    have hlit_lt : (vs1.arena[cref.toNat + 3 + j.toNat]'har_j).toNat < 2 * h.cur_vars.toNat := by
      rw [cw_get_eq vs1.arena har_j, har1]; exact hlits j.toNat hj
    have hv_lt : (vs1.arena[cref.toNat + 3 + j.toNat]'har_j >>> (1 : Nat)).toNat <
        vs1.flags.length := by
      rw [Common.bv32_shr1_toNat, hfl_len]
      exact Nat.lt_of_lt_of_le (cw_div2_lt hlit_lt) st1.bounds.cur_vars_le
    have hj1 := Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hj len.isLt)
    have hm_c := arrSet_carve_sep (by decide : [.flags, .arena] ⊆ factorCommitArrs)
      (by decide) (by decide) hm1
    simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp] at hm_c
    change (Eq ((h.set_wusable wu_cur).At hp) ⋆ (array (t := i32) h.flags vs1.flags ⋆
      array (t := i32) h.arena vs1.arena) ⋆ _) m1 at hm_c
    have hm_f := cw_sep_assoc_r (cw_sep_assoc_r (cw_sep_swap12 hm_c))
    have hm_a := cw_sep_assoc_r (cw_sep_assoc_r
      (sep_mono (fun _ => cw_sep_swap12) (cw_sep_swap12 hm_c)))
    refine cw_ld_ar_cr3_j har_j ⟨_, hm_a⟩ <|
      head_wp_lshr_imm (va := _) rfl rfl <| cw_zidx32_ptr <| head_wp_lshr_imm (va := _) rfl rfl <|
      cw_zidx32 hv_lt ⟨_, hm_f⟩ <| head_wp_or (va := _) (vb := 16#32) rfl rfl <|
      cw_st_ar_u32 hv_lt hm_f fun m_st hm_st =>
      cw_unwatch_call st1 hu (cw_sep_swap12 (cw_sep_assoc_l (cw_sep_assoc_l hm_st)))
        (List.length_set ..) fun wu' vs2 m2 st2 h2a h2r h2s hm2 =>
        cw_add_vi <| head_wp_jump rfl rfl <|
          hL (j + 1#32, h.set_wusable wu', vs2) m2
            (by dsimp only; rw [hj1]; exact cw_sub_succ_lt hj)
            ⟨hj1.symm ▸ hj, st2, ⟨wu', rfl⟩, har1 ▸ h2a, hrep1 ▸ h2r, hsb1 ▸ h2s, hm2⟩
  · have hje : j = len := BitVec.eq_of_toNat_eq (cw_eq_of_le_not_lt hj_le hnl); subst hje
    exact hcont h1 vs1 m1 st1 hwu har1 hrep1 hsb1 hm1

/-! ## 6. Small Branch Helpers & Binary Watch Precheck -/

public theorem wp_ult32_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : BitVec 32) (tbr fbr : Expr Val Cont rs) (ht : a.toNat < b.toNat → wp Γ Q X tbr m)
    (hf : ¬(a.toNat < b.toNat) → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ult i32) (.var a) (.var b) fun c => .jnz (.var c) tbr fbr) m :=
  cw_cmp_ult_jnz ht hf
public theorem wp_add32_jump {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ts : List Ty} (a b : BitVec 32) (j : Cont ts)
    (k : Val i32 → Tup (Arg Val) ts) (hk : j (vals (k (a + b))) m) :
    wp Γ Q X (cwB (.add i32) (.var a) (.imm b) fun x => .jump j (k x)) m :=
  cw_add_vi <| head_wp_jump rfl rfl hk
public theorem wp_hi_bit_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x : BitVec 32) (tbr fbr : Expr Val Cont rs)
    (ht : x &&& 0x80000000#32 ≠ 0#32 → wp Γ Q X tbr m)
    (hf : x &&& 0x80000000#32 = 0#32 → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.and i32) (.var x) (.imm 0x80000000#32) fun msk =>
      cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun is_bin => .jnz (.var is_bin) tbr fbr) m :=
  head_wp_and (va := x) (vb := 0x80000000#32) rfl rfl <| cw_cmp_ne_jnz (vb := 0#32) rfl ht hf
public theorem phase2b_bin_prefix {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x fvLit0 : Val i32) (k : Val i32 → Val i32 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (x &&& 0x7fffffff#32) (fvLit0 ^^^ 1#32)) m) :
    wp Γ Q X (cwB (.and i32) (.var x) (.imm 0x7fffffff#32) fun lit2 =>
      cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun fv1 => k lit2 fv1) m :=
  head_wp_and (va := x) (vb := 0x7fffffff#32) rfl rfl <|
    head_wp_xor (va := fvLit0) (vb := 1#32) rfl rfl hk
public theorem phase2b_oom_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (ncr : Val i64) (tbr fbr : Expr Val Cont rs)
    (ht : ncr = 0xffffffff#64 → wp Γ Q X tbr m)
    (hf : ncr ≠ 0xffffffff#64 → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .eq i64) (.var ncr) (.imm 0xffffffff#64) fun coom =>
      .jnz (.var coom) tbr fbr) m :=
  head_wp_cmp_eq (va := ncr) (vb := 0xffffffff#64) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (eq_of_beq h))
    (fun h => hf fun heq => Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr heq)))

@[expose] public noncomputable def cwPrecheckWt {rs : List Ty} (sc : Val i64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i64]]) (fun _ => .cons k .nil) fun J =>
    cwB (.cmp .eq i64) (.var sc) (.imm 0#64) fun cz =>
    .jnz (.var cz) (.jump J.1 (.imm 2#64, ()))
      (cwU (.sext 32 64) (.imm 1#32) fun sh =>
       cwB (.shl i64) (.var sc) (.var sh) fun sv => .jump J.1 (.var sv, ()))
private theorem cw_precheck_wt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {sc : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ w : Val i64, wp Γ Q X (k (w, ())) m) : wp Γ Q X (cwPrecheckWt sc k) m := by
  have heta : k = fun r => (fun w => k (w, ())) r.1 := funext fun ⟨w, ⟨⟩⟩ => rfl
  unfold cwPrecheckWt; rw [heta]
  refine wp_join_state1 (t := i64) (fun x => x) (fun _ m1 => m1 = m)
    (fun _ w m1 hm1 => hm1 ▸ by rw [Blocks.get_here]; exact hk w) fun J hJ =>
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ _ m rfl)) fun _ =>
      head_wp_sext rfl (by decide) <| head_wp_shl rfl rfl <| head_wp_jump rfl rfl (hJ _ m rfl)

@[expose] public noncomputable def binPrecheckExpr {rs : List Ty} (hp wv : Val i64)
    (l1 l2 : Val i32) (defr0 : Val Ty.bool)
    (cont : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  .jnz (.var defr0) (cont defr0)
    (cwFld hp 0x38#64 fun wl => cwFld hp 0x1d0#64 fun wu => cwFld hp 0x28#64 fun wc =>
     cwPrecheckSc wv l1 fun sc1 => cwPrecheckSc wv l2 fun sc2 =>
     cwPrecheckWt sc1 fun b131 => cwPrecheckWt sc2 fun b132 =>
     .group (sig := [[Ty.bool]]) (fun _J10 => .cons (fun b133 => cont b133.1) .nil) fun J10 =>
       cwB (.cmp .eq i64) (.var wl) (.imm 0#64) fun cw0 =>
       .jnz (.var cw0) (.jump J10.1 (.imm true, ()))
         (cwB (.cmp .eq i32) (.var l1) (.var l2) fun ceq =>
          .jnz (.var ceq) (.jump J10.1 (.imm true, ()))
            (cwB (.cmp .ult i64) (.var wc) (.var wl) fun cul =>
             .jnz (.var cul) (.jump J10.1 (.imm true, ()))
               (cwB (.add i64) (.var wl) (.var b131.1) fun ws1 =>
                cwB (.add i64) (.var ws1) (.var b132.1) fun ws2 =>
                cwB (.cmp .ugt i64) (.var ws2) (.var wc) fun cgt =>
                .jnz (.var cgt) (.jump J10.1 (.imm true, ()))
                  (.group (sig := [[]]) (fun _J11 => .cons (fun _ =>
                      cwB (.add i64) (.var wu) (.var b131.1) fun wus =>
                      cwB (.mul i64) (.var wus) (.imm 4#64) fun wu4 =>
                      cwB (.mul i64) (.var wl) (.imm 3#64) fun wl3 =>
                      cwB (.cmp .uge i64) (.var wu4) (.var wl3) fun cu =>
                      .jnz (.var cu) (.jump J10.1 (.imm true, ()))
                        (.jump J10.1 (.var defr0, ()))) .nil) fun J11 =>
                    cwB (.add i64) (.var wl) (.var b131.1) fun ws =>
                    cwB (.cmp .ugt i64) (.var ws) (.imm 0x40000#64) fun ch =>
                    .jnz (.var ch) (.jump J11.1 ())
                      (cwB (.add i64) (.var wl) (.var b131.1) fun ws2 =>
                       cwB (.mul i64) (.var ws2) (.imm 4#64) fun ws4 =>
                       cwB (.mul i64) (.var wc) (.imm 3#64) fun wc3 =>
                       cwB (.cmp .uge i64) (.var ws4) (.var wc3) fun cu2 =>
                       .jnz (.var cu2) (.jump J11.1 ())
                         (.jump J10.1 (.var defr0, ()))))))))

public theorem bin_watch_precheck {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {hp wv_p : Val i64} {h : FullHdr} {wv : List (BitVec 32)}
    {l1 l2 : Val i32} {defr0 : Val Ty.bool} {R : Mem 64 → Prop}
    (cont : Val Ty.bool → Expr Val Cont rs)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) wv_p wv ⋆ R) m)
    (hl1 : 2 * l1.toNat + 1 < wv.length) (hl2 : 2 * l2.toNat + 1 < wv.length)
    (hcont : ∀ defr' : Val Ty.bool, wp Γ Q X (cont defr') m) :
    wp Γ Q X (binPrecheckExpr hp wv_p l1 l2 defr0 cont) m :=
  have hm_hdr : ∃ Rf, (Eq (h.At hp) ⋆ Rf) m := ⟨_, cw_sep_assoc_r hm⟩
  have hm_wv : ∃ Rf, (array (t := i32) wv_p wv ⋆ Rf) m := ⟨_, cw_sep_assoc_r (cw_sep_swap12 hm)⟩
  head_wp_jnz rfl (fun _ => hcont defr0) fun _ =>
    cw_ld_hdr (by decide) (FullHdr.slice_wlen h) hm_hdr <|
    cw_ld_hdr (by decide) (FullHdr.slice_wusable h) hm_hdr <|
    cw_ld_hdr (by decide) (FullHdr.slice_wcap h) hm_hdr <|
    cw_precheck_sc hl1 hm_wv fun _ => cw_precheck_sc hl2 hm_wv fun _ =>
    cw_precheck_wt fun _ => cw_precheck_wt fun _ =>
    wp_join_state1 (t := Ty.bool) (fun x => x) (fun _ m1 => m1 = m)
      (fun _ dr m1 hm1 => hm1 ▸ by rw [Blocks.get_here]; exact hcont dr)
      fun J10 hJ10 =>
        head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ10 true m rfl))
          fun _ => head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl (hJ10 true m rfl)) fun _ =>
          head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl (hJ10 true m rfl)) fun _ =>
          head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl (hJ10 true m rfl)) fun _ =>
          cw_precheck_jchk fun d => hJ10 d m rfl

end LeanQbe.T.Examples.Kissat.Proofs.Factor
