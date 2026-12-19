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
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Congruence Worklist Extract Phases (`Proofs.Congruence.WorklistPhases`)

Sub-expression pure `FC.Head` / `ControlComb` WP proofs (`wl_ext_pushs_wp`, `wl_ext_pushBlock_wp`,
`wl_ext_rehash_loop_wp`, `wl_ext_growRehash_wp`) factored out of
`kissat_congruence_worklist_extract_wp`.
Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 0. Pure Arithmetic, BitVec, Separation & Head-Step Micro-Kit -/

private theorem wl_dimacs_lt32 : dimacsBound < 2 ^ 32 := by decide
private theorem wl_dimacs_lt64 : dimacsBound < 2 ^ 64 := by decide
private theorem wl_scr_len {h : FullHdr} {vs : ArrVals}
    (hl : ArrLensOk h congEvalGateArrs vs) : vs.scratch_buf.length = h.scratch_cap.toNat :=
  hl .scratch_buf (by decide)
private theorem wl_le_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h
private theorem wl_add_lt_of_le {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem wl_add1_lt_of_add2_le {a b c : Nat} (h : a + 2 + b ≤ c) : a + 1 < c :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (a + 1)) (Nat.le_add_right _ _)) h

private theorem wl_occ_step_le {o a s c : Nat} (hs : s < a) (h : o + 3 * (a - s) ≤ c) :
    o + 3 ≤ c ∧ (o + 3) + 3 * (a - (s + 1)) ≤ c := by
  have hsub : a - s = (a - (s + 1)) + 1 :=
    (Nat.succ_sub_succ a s).symm.trans (Nat.sub_add_comm (m := 1) (Nat.succ_le_of_lt hs))
  rw [hsub, Nat.mul_add, Nat.mul_one, Nat.add_comm (3 * _), ← Nat.add_assoc] at h
  exact ⟨wl_le_of_add_le h, h⟩

private theorem wl_bv64_ofNat_add_zext_toNat {off : Nat} {b : BitVec 32}
    (h : off + b.toNat < 2 ^ 64) : (BitVec.ofNat 64 off + b.setWidth 64).toNat = off + b.toNat := by
  have hoff : off < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right off b.toNat) h
  rw [Common.bv64_add_u32_toNat (by rw [Common.bv64_ofNat_toNat hoff]; exact h),
    Common.bv64_ofNat_toNat hoff]

private theorem wl_bv64_add2_zext_toNat {g : BitVec 64} {s : BitVec 32}
    (h : g.toNat + 2 + s.toNat < 2 ^ 64) :
    (g + 2#64 + s.setWidth 64).toNat = g.toNat + 2 + s.toNat := by
  have h2 : g.toNat + 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  rw [Common.bv64_add_u32_toNat (by rw [Common.bv64_add2_toNat h2]; exact h),
    Common.bv64_add2_toNat h2]

private theorem wl_occ_add_mul3_toNat {occ_end : BitVec 64} {ar : BitVec 32}
    (hoe : occ_end.toNat < dimacsBound) :
    (occ_end + ar.setWidth 64 * 3#64).toNat = occ_end.toNat + ar.toNat * 3 := by
  have har3 : ar.toNat * 3 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ar.isLt (by decide : 0 < 3)) (by decide)
  have hmul : (ar.setWidth 64 * 3#64).toNat = ar.toNat * 3 := by
    rw [BitVec.toNat_mul, Common.bv32_setWidth64_toNat,
      show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt har3]
  have hsum : occ_end.toNat + ar.toNat * 3 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add hoe (Nat.mul_lt_mul_of_pos_right ar.isLt (by decide))) (by decide)
  rw [Common.bv64_add_toNat (hmul.symm ▸ hsum), hmul]

private theorem wl_gate_at_info {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr : List (BitVec 32)} (hg : CongGateAt maxA F_cur cv scr g_len g) :
    ∃ mw : BitVec 32, scr[g + 1]? = some mw ∧ g + 2 + congGateStride mw ≤ g_len ∧
      congGateArity mw ≤ congGateStride mw := by
  obtain ⟨_, mw, _, h⟩ := hg; exact ⟨mw, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem wl_lay_bounds {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    g_len ≤ co ∧ co + 12 ≤ tail_off ∧ tail_off + occ_bkt ≤ bkt_off ∧
    bkt_off + occ_bkt ≤ ht_off ∧ ht_off + ht_sz ≤ h.scratch_cap.toNat :=
  let r := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  ⟨hlay.2.2.2.1, Nat.le_trans r.1 (Nat.le_trans (Nat.le_add_right q_off occ_bkt)
    (Nat.le_trans r.2.1 (Nat.le_trans (Nat.le_add_right inq_off _) r.2.2.1))),
   r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1⟩

private theorem wl_ite_pos {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
private theorem wl_ite_neg {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)
private theorem wl_set_ite_len {α : Type _} {p : Prop} [Decidable p]
    {xs : List α} {i j : Nat} {a b : α} :
    (if p then xs.set i a else xs.set j b).length = xs.length := by
  by_cases hp : p
  · rw [wl_ite_pos hp, List.length_set]
  · rw [wl_ite_neg hp, List.length_set]
private theorem wl_set_ite_getElem?_ne {α : Type _} {p : Prop} [Decidable p]
    {xs : List α} {i j k : Nat} {a b : α} (h1 : p → i ≠ k) (h2 : ¬p → j ≠ k) :
    (if p then xs.set i a else xs.set j b)[k]? = xs[k]? := by
  by_cases hp : p
  · rw [wl_ite_pos hp]; exact List.getElem?_set_ne (h1 hp)
  · rw [wl_ite_neg hp]; exact List.getElem?_set_ne (h2 hp)

private theorem wl_push_frame_out {scr : List (BitVec 32)}
    {g_len occ co tail_off bkt_off bs k : Nat} {gn raw_r pt : BitVec 32}
    (hgl_o : g_len ≤ occ) (ho3_c : occ + 3 ≤ co) (hc12_t : co + 12 ≤ tail_off)
    (ht_b : tail_off ≤ bkt_off)
    (hpt : pt ≠ 0xFFFFFFFF#32 → g_len ≤ pt.toNat ∧ pt.toNat + 2 < occ)
    (hk : k < g_len ∨ (co ≤ k ∧ k < co + 12)) :
    let scr1 := ((scr.set occ gn).set (occ + 1) raw_r).set (occ + 2) 0xFFFFFFFF#32
    let scr2 := if pt = 0xFFFFFFFF#32 then scr1.set (bkt_off + bs) (BitVec.ofNat 32 occ)
      else scr1.set (pt.toNat + 2) (BitVec.ofNat 32 occ)
    (scr2.set (tail_off + bs) (BitVec.ofNat 32 occ))[k]? = scr[k]? := by
  intro scr1 scr2
  have hne_mid : ∀ w, g_len ≤ w → w < co → w ≠ k := fun w hlo hhi =>
    hk.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h hlo))
      (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi h.1))
  have hne_hi : ∀ w, co + 12 ≤ w → w ≠ k := fun w hlo =>
    hk.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h
      (Nat.le_trans (Nat.le_trans hgl_o (wl_le_of_add_le ho3_c))
        (Nat.le_trans (Nat.le_add_right co 12) hlo))))
      (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h.2 hlo))
  have ho_c : occ < co := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) ho3_c
  have ho1_c : occ + 1 < co :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) occ) ho3_c
  have ho2_c : occ + 2 < co := Nat.lt_of_lt_of_le (Nat.lt_succ_self (occ + 2)) ho3_c
  dsimp only [scr2, scr1]
  rw [List.getElem?_set_ne (hne_hi _ (Nat.le_trans hc12_t (Nat.le_add_right _ _))),
    wl_set_ite_getElem?_ne
      (fun _ => hne_hi _ (Nat.le_trans hc12_t (Nat.le_trans ht_b (Nat.le_add_right _ _))))
      (fun hne => hne_mid _ (Nat.le_trans (hpt hne).1 (Nat.le_add_right _ 2))
        (Nat.lt_trans (hpt hne).2 ho_c)),
    List.getElem?_set_ne (hne_mid _ (Nat.le_trans hgl_o (Nat.le_add_right _ 2)) ho2_c),
    List.getElem?_set_ne (hne_mid _ (Nat.le_trans hgl_o (Nat.le_add_right _ 1)) ho1_c),
    List.getElem?_set_ne (hne_mid _ hgl_o ho_c)]

private def WlScrRem (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R

private theorem wl_sep2_in {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m := by rw [Std.ExtHashMap.sep_comm A B, Std.ExtHashMap.sep_assoc] at h; exact h
private theorem wl_sep2_out {A B C : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := by rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm B A] at h; exact h
private theorem wl_addr32_of_eq (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  hn ▸ congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

private theorem wl_pack_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ WlScrRem h vs R) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by
  have hm' : (Eq ((h.set_res_sz h.res_sz).At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      WlScrRem h vs R) m := by rw [wl_set_res_sz_self h]; exact hm
  have hp' := wl_pack_set_scr hm'; rw [wl_set_res_sz_self h] at hp'; exact hp'

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem wl_ld_hdr_ev {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : EvHeap h hp vs R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, (.imm (BitVec.ofNat 64 off), ()))⟩ fun p =>
      .load i64 (.var p.fst) k) m := by
  have hm' : (bytes hp h.toBytes ⋆ (ArrSet h congEvalGateArrs vs ⋆ R)) m := by
    dsimp only [EvHeap] at hm; rwa [Std.ExtHashMap.sep_assoc] at hm
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; rw [hsp, Std.ExtHashMap.sep_assoc] at hm'
  exact head_wp_add rfl rfl <| wp_load_cell64 hm' hk

private theorem wl_st_hdr_scr {h h' : FullHdr} {hp : BitVec 64} {A R : Mem 64 → Prop}
    {off : Nat} {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ A ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ A ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, (.imm (BitVec.ofNat 64 off), ()))⟩ fun p =>
      .store (t := i64) v (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (A ⋆ R)) m := by rw [Std.ExtHashMap.sep_assoc] at hm; exact hm
  rw [hsp, Std.ExtHashMap.sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  have hm2 : (bytes hp h'.toBytes ⋆ (A ⋆ R)) m' := by
    rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
      (Int.toBytes_length _ _) hfit, Std.ExtHashMap.sep_assoc]; exact hm'
  rw [← Std.ExtHashMap.sep_assoc] at hm2; exact hm2

private theorem wl_ld32 {A R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hv : xs[n]'hlt = v)
    (hm : (A ⋆ array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.fst, ()))⟩ fun p2 =>
      .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (wl_addr32_of_eq base idx hn) hlt (wl_sep2_in hm)
      (hv.symm ▸ hk)

private theorem wl_add_ld32 {A R : Mem 64 → Prop} {base a : BitVec 64} {b : Arg Val i64}
    {xs : List (BitVec 32)} {n : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hn : (a + b.val).toNat = n) (hlt : n < xs.length) (hv : xs[n]'hlt = v)
    (hm : (A ⋆ array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var a, (b, ()))⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.fst, ()))⟩ fun p2 =>
      .load i32 (.var p2.fst) k) m :=
  head_wp_add rfl rfl <| wl_ld32 hn hlt hv hm hk

private theorem wl_st32 {A R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (A ⋆ array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (A ⋆ array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.fst, ()))⟩ fun p2 =>
      .store (t := i32) v (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (wl_addr32_of_eq base idx hn) hlt (wl_sep2_in hm)
      fun m' hm' => hk m' (wl_sep2_out hm')

private theorem wl_add_st32 {A R : Mem 64 → Prop} {base a : BitVec 64} {b : Arg Val i64}
    {xs : List (BitVec 32)} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hn : (a + b.val).toNat = n) (hlt : n < xs.length) (hm : (A ⋆ array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (A ⋆ array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var a, (b, ()))⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.fst, ()))⟩ fun p2 =>
      .store (t := i32) v (.var p2.fst) k) m :=
  head_wp_add rfl rfl <| wl_st32 hn hlt hm hk

private theorem wl_st32_trunc {A R : Mem 64 → Prop} {base idx v64 : BitVec 64}
    {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (A ⋆ array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (A ⋆ array (t := i32) base (xs.set n (v64.setWidth 32)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.fst, ()))⟩ fun p2 =>
      .let_ ⟨.trunc 64 32, (.var v64, ())⟩ fun p3 =>
      .store (t := i32) (.var p3.fst) (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i32) (by decide) (wl_addr32_of_eq base idx hn) hlt (wl_sep2_in hm)
      fun m' hm' => hk m' (wl_sep2_out hm')

private theorem wl_zext_add_st32_trunc {A R : Mem 64 → Prop} {base off v64 : BitVec 64}
    {idx : BitVec 32} {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont rs}
    (hn : (off + idx.setWidth 64).toNat = n) (hlt : n < xs.length)
    (hm : (A ⋆ array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (A ⋆ array (t := i32) base (xs.set n (v64.setWidth 32)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var off, (.var p0.fst, ()))⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.fst, (.imm 4, ()))⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, (.var p2.fst, ()))⟩ fun p3 =>
      .let_ ⟨.trunc 64 32, (.var v64, ())⟩ fun p4 =>
      .store (t := i32) (.var p4.fst) (.var p3.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| wl_st32_trunc hn hlt hm hk

private theorem wl_sext1_shl1_wp {htSz : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (htSz <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p0 =>
      .let_ ⟨.shl i64, (.var htSz, (.var p0.fst, ()))⟩ k) m :=
  head_wp_sext_lit (by decide) (rfl : (1#32 : BitVec 32).signExtend 64 = 1#64) <|
    head_wp_shl_imm rfl (by decide : (1#64 : BitVec 64).toNat % 64 = 1) hk

private theorem wl_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem wl_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ule (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_ge (of_decide_eq_false h)))
private theorem wl_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem wl_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))

private theorem wl_arity_join_wp {mw : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : ∀ a : BitVec 32, a.toNat = congGateArity mw → wp Γ Q X (k (a, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons k .nil) fun Js =>
      .let_ ⟨.lshr i32, (.var mw, (.imm 28, ()))⟩ fun p =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
      .jnz (.var p.fst)
        (.let_ ⟨.and i32, (.var mw, (.imm 67108863, ()))⟩ fun p => .jump Js.fst (.var p.fst, ()))
        (.let_ ⟨.and i32, (.var mw, (.imm 255, ()))⟩ fun p => .jump Js.fst (.var p.fst, ()))) m :=
  wp_join_state_pure (α := BitVec 32) (fun a => (a, ())) (fun a => a.toNat = congGateArity mw)
    (fun _ a ha => hk a ha)
    (fun _ hJ =>
      head_wp_lshr_imm rfl (by decide : (28#32 : BitVec 32).toNat % 32 = 28) <| wl_jnz_eq
        (fun ht => head_wp_and rfl rfl <|
          head_wp_jump rfl rfl (hJ _ (congGateArity_of_eq3 ht).symm))
        (fun hf => head_wp_and rfl rfl <|
          head_wp_jump rfl rfl (hJ _ (congGateArity_of_ne3 hf).symm)))

private theorem wl_stride_join_wp {mw ar : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (har : ar.toNat = congGateArity mw)
    (hk : ∀ st : BitVec 32, st.toNat = congGateStride mw → wp Γ Q X (k (st, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons k .nil) fun Js =>
      .let_ ⟨.and i32, (.var mw, (.imm 134217728, ()))⟩ fun p =>
      .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
      .jnz (.var p.fst) (.jump Js.fst (.imm 3, ())) (.jump Js.fst (.var ar, ()))) m :=
  wp_join_state_pure (α := BitVec 32) (fun st => (st, ())) (fun st => st.toNat = congGateStride mw)
    (fun _ st hs => hk st hs)
    (fun _ hJ => head_wp_and rfl rfl <| wl_jnz_ne
      (fun hfl => head_wp_jump rfl rfl (hJ 3#32 (congGateStride_of_flag hfl).symm))
      (fun hnf => head_wp_jump rfl rfl (hJ ar (har.trans (congGateStride_eq_arity hnf).symm))))

end HeadKit

/-! ## 1. FIFO Occurrence Push Loop (`wl_ext_pushsExpr` / `wl_ext_pushs_wp`) -/

@[expose] public noncomputable def wl_ext_pushsExpr {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty}
    (scrPtr : V i64) (occU : V i32) (bkt64 tail64 occEnd g : V i64) (curA : V i32)
    (Jocc : L [i64]) : Expr V L rs :=
  .group (sig := [[i64, i32]]) (fun Js5 => .cons (fun p69 =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var p69.snd.fst, (.var curA, ()))⟩ fun p =>
    .jnz (.var p.fst) (
      .let_ ⟨.add i64, (.var g, (.imm 2, ()))⟩ fun p =>
      .let_ ⟨.zext 32 64, (.var p69.snd.fst, ())⟩ fun p70 =>
      .let_ ⟨.add i64, (.var p.fst, (.var p70.fst, ()))⟩ fun p =>
      .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
      .load i32 (.var p.fst) fun ld11 =>
      .let_ ⟨.sub i32, (.var occU, (.imm 1, ()))⟩ fun p =>
      .let_ ⟨.and i32, (.var ld11, (.var p.fst, ()))⟩ fun p =>
      .let_ ⟨.mul i64, (.var p69.fst, (.imm 4, ()))⟩ fun p71 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p71.fst, ()))⟩ fun p72 =>
      .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun p73 =>
      .store (t := i32) (.var p73.fst) (.var p72.fst) (
      .let_ ⟨.add i64, (.var p69.fst, (.imm 1, ()))⟩ fun p74 =>
      .let_ ⟨.mul i64, (.var p74.fst, (.imm 4, ()))⟩ fun p75 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p75.fst, ()))⟩ fun p76 =>
      .store (t := i32) (.var ld11) (.var p76.fst) (
      .let_ ⟨.add i64, (.var p69.fst, (.imm 2, ()))⟩ fun p77 =>
      .let_ ⟨.mul i64, (.var p77.fst, (.imm 4, ()))⟩ fun p78 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p78.fst, ()))⟩ fun p79 =>
      .store (t := i32) (.imm 4294967295) (.var p79.fst) (
      .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p80 =>
      .let_ ⟨.add i64, (.var tail64, (.var p80.fst, ()))⟩ fun p81 =>
      .let_ ⟨.mul i64, (.var p81.fst, (.imm 4, ()))⟩ fun p82 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p82.fst, ()))⟩ fun p83 =>
      .load i32 (.var p83.fst) fun ld12 =>
      .group (sig := [[]]) (fun _Js => .cons (fun _p84 =>
        .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
        .let_ ⟨.add i64, (.var tail64, (.var p.fst, ()))⟩ fun p =>
        .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
        .let_ ⟨.trunc 64 32, (.var p69.fst, ())⟩ fun p85 =>
        .store (t := i32) (.var p85.fst) (.var p.fst) (
        .let_ ⟨.add i64, (.var p69.fst, (.imm 3, ()))⟩ fun p =>
        .let_ ⟨.add i32, (.var p69.snd.fst, (.imm 1, ()))⟩ fun p86 =>
        .jump Js5.fst (.var p.fst, (.var p86.fst, ())))
      ) .nil) (fun Js =>
        .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld12, (.imm 4294967295, ()))⟩ fun p84 =>
        .jnz (.var p84.fst) (
          .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var bkt64, (.var p.fst, ()))⟩ fun p =>
          .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
          .let_ ⟨.trunc 64 32, (.var p69.fst, ())⟩ fun p85 =>
          .store (t := i32) (.var p85.fst) (.var p.fst) (.jump Js.fst ())
        ) (
          .let_ ⟨.zext 32 64, (.var ld12, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
          .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
          .let_ ⟨.trunc 64 32, (.var p69.fst, ())⟩ fun p85 =>
          .store (t := i32) (.var p85.fst) (.var p.fst) (.jump Js.fst ()))))))
    ) (.jump Jocc (.var p69.fst, ()))
  ) .nil) fun Js => .jump Js.fst (.var occEnd, (.imm 0, ()))

private def WlPushInv (F_cur : List (List Nat))
    (g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (h0 hj : FullHdr) (vsj : ArrVals) (hp : BitVec 64) (cur_a : BitVec 32)
    (R : Mem 64 → Prop) (occ_s : BitVec 64) (s_i : BitVec 32)
    (scr : List (BitVec 32)) (ms : Mem 64) : Prop :=
  s_i.toNat ≤ cur_a.toNat ∧ g_len ≤ occ_s.toNat ∧
  occ_s.toNat + 3 * (cur_a.toNat - s_i.toNat) ≤ ctrl_off ∧
  (occ_s.toNat - g_len) % 3 = 0 ∧ scr.length = hj.scratch_cap.toNat ∧
  (∀ idx < g_len, scr[idx]? = vsj.scratch_buf[idx]?) ∧
  scr[ctrl_off + 10]? = vsj.scratch_buf[ctrl_off + 10]? ∧
  scr[ctrl_off + 11]? = vsj.scratch_buf[ctrl_off + 11]? ∧
  CongCtrlLayout hj scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
  CongGateSeqOk congAndArityMax F_cur hj.cur_vars.toNat scr g_len 0 ∧
  CongHtInv congAndArityMax F_cur hj.cur_vars.toNat scr scr g_len ht_off ht_sz ∧
  CongOccListsOk g_len occ_s.toNat ctrl_off occ_bkt bkt_off tail_off scr ∧
  (Eq (hj.At hp) ⋆ array (t := i32) h0.scratch_buf scr ⋆ WlScrRem hj vsj R) ms

private theorem wl_ext_pushs_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {h0 hj : FullHdr} {vs0 vsj : ArrVals} {hp : BitVec 64} {mj : Mem 64}
    {occ_end g : BitVec 64} {cur_a mw1 : BitVec 32}
    {R : Mem 64 → Prop} {Jocc : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hc_cap : ctrl_off < h0.scratch_cap.toNat)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p)
    (hg_lt : g.toNat < g_len) (hin_g : CongGateInSeq vsj.scratch_buf g_len g.toNat 0)
    (hst_g1 : vsj.scratch_buf[g.toNat + 1]? = some mw1)
    (har_eq : cur_a.toNat = congGateArity mw1)
    (hocc_fit : occ_end.toNat + cur_a.toNat * 3 ≤ ctrl_off)
    (hoe_lo : g_len ≤ occ_end.toNat) (hoe_m3 : (occ_end.toNat - g_len) % 3 = 0)
    (hokj : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz occ_end.toNat h0 hj vs0 vsj)
    (hmj : EvHeap hj hp vsj R mj)
    (hJocc : ∀ (occ_e' : BitVec 64) me,
      (∃ vse, g_len ≤ occ_e'.toNat ∧ occ_e'.toNat ≤ ctrl_off ∧
        (occ_e'.toNat - g_len) % 3 = 0 ∧
        (∀ idx < g_len, vse.scratch_buf[idx]? = vsj.scratch_buf[idx]?) ∧
        (∀ a ≠ .scratch_buf, vse a = vsj a) ∧
        vse.scratch_buf[ctrl_off + 10]? = vsj.scratch_buf[ctrl_off + 10]? ∧
        vse.scratch_buf[ctrl_off + 11]? = vsj.scratch_buf[ctrl_off + 11]? ∧
        WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
          ht_off ht_sz occ_e'.toNat h0 hj vs0 vse ∧
        EvHeap hj hp vse R me) →
      Jocc (occ_e', ()) me) :
    wp Γ Q X (wl_ext_pushsExpr h0.scratch_buf (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off) occ_end g cur_a Jocc) mj := by
  have hsc_dim : hj.scratch_cap.toNat < dimacsBound := hokj.1.core.caps.scratch_cap_lt
  have hscp_j := wl_scap_congr hokj.1.hdr.cfg; have hsc_j := wl_scr_congr hokj.1.hdr.cfg
  have hscrl_j := wl_scr_len hokj.1.arr_lens
  have hc_cap_j : ctrl_off < hj.scratch_cap.toNat := hscp_j.symm ▸ hc_cap
  have hcap_lt64 : hj.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans hsc_dim wl_dimacs_lt64
  have hcap_lt32 : hj.scratch_cap.toNat < 2 ^ 32 := Nat.lt_trans hsc_dim wl_dimacs_lt32
  have hlb := wl_lay_bounds hokj.2.2.1
  have hgl_co := hlb.1; have hco12_t := hlb.2.1; have ht_b := hlb.2.2.1
  have hb_h := hlb.2.2.2.1; have hh_cap := hlb.2.2.2.2
  have hgn_32 : (g.setWidth 32).toNat = g.toNat :=
    Common.bv64_setWidth32_toNat
      (Nat.lt_trans (Nat.lt_of_lt_of_le hg_lt (Nat.le_trans hgl_co (Nat.le_of_lt hc_cap_j)))
        hcap_lt32)
  have hg1_lt_gl : g.toNat + 1 < g_len :=
    wl_add1_lt_of_add2_le (congGateAt_end_le (congGateSeqOk_at_of_inSeq hokj.2.2.2.1 hin_g))
  have hm_carv : (Eq (hj.At hp) ⋆ array (t := i32) h0.scratch_buf vsj.scratch_buf ⋆
      WlScrRem hj vsj R) mj := hsc_j ▸ wl_carve_scr hmj
  unfold wl_ext_pushsExpr
  refine wp_while_state (α := BitVec 64 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, (s.2.1, ()))) (fun s => cur_a.toNat - s.2.1.toNat)
    (fun s ms => WlPushInv F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz h0 hj vsj hp cur_a R s.1 s.2.1 s.2.2 ms)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (occ_end, 0#32, vsj.scratch_buf) mj
      ⟨Nat.zero_le _, hoe_lo,
        show occ_end.toNat + 3 * (cur_a.toNat - 0) ≤ ctrl_off by
          rw [Nat.sub_zero, Nat.mul_comm]; exact hocc_fit,
        hoe_m3, hscrl_j, fun _ _ => rfl, rfl, rfl, hokj.2.2.1, hokj.2.2.2.1, hokj.2.2.2.2.1,
        hokj.2.2.2.2.2, hm_carv⟩) ?_
  intro _ s ms hinv ihs
  let occ_s := s.1; let s_i := s.2.1; let scr := s.2.2
  have hoes_lo := hinv.2.1; have hoes_cap := hinv.2.2.1; have hoes_m3 := hinv.2.2.2.1
  have hscrl_s := hinv.2.2.2.2.1; have hpre_s := hinv.2.2.2.2.2.1
  have hc10_s := hinv.2.2.2.2.2.2.1; have hc11_s := hinv.2.2.2.2.2.2.2.1
  have hlay_s := hinv.2.2.2.2.2.2.2.2.1; have hseq_s := hinv.2.2.2.2.2.2.2.2.2.1
  have hht_s := hinv.2.2.2.2.2.2.2.2.2.2.1; have hocc_s := hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hm_s := hinv.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [Blocks.get_here]
  refine wl_jnz_ult (fun hs_lt => ?_) (fun _ => ?_)
  · have hstep_le := wl_occ_step_le hs_lt hoes_cap
    have hoes3_c := hstep_le.1; have hoes3_fit := hstep_le.2
    have hin_gs : CongGateInSeq scr g_len g.toNat 0 := congGateInSeq_frame hpre_s hin_g
    have hg1_s : scr[g.toNat + 1]? = some mw1 := (hpre_s _ hg1_lt_gl).trans hst_g1
    obtain ⟨mword, hg1, hbd_g, hst_g⟩ := wl_gate_at_info (congGateSeqOk_at_of_inSeq hseq_s hin_gs)
    have hmw : mword = mw1 := Option.some.inj (hg1.symm.trans hg1_s)
    have hsi_st : s_i.toNat < congGateStride mword :=
      Nat.lt_of_lt_of_le (by rw [hmw, ← har_eq]; exact hs_lt) hst_g
    have hg2s_lt : g.toNat + 2 + s_i.toNat < scr.length :=
      hscrl_s.symm ▸ Nat.lt_of_lt_of_le (wl_add_lt_of_le hsi_st hbd_g)
        (Nat.le_trans hgl_co (Nat.le_of_lt hc_cap_j))
    have hg2s_n : (g + 2#64 + s_i.setWidth 64).toNat = g.toNat + 2 + s_i.toNat :=
      wl_bv64_add2_zext_toNat (Nat.lt_trans (hscrl_s ▸ hg2s_lt) hcap_lt64)
    have hoes3_cap : occ_s.toNat + 3 < hj.scratch_cap.toNat := Nat.lt_of_le_of_lt hoes3_c hc_cap_j
    have hoes0_lt : occ_s.toNat < scr.length :=
      hscrl_s.symm ▸ Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hoes3_cap
    have hoes1_lt : occ_s.toNat + 1 < (scr.set occ_s.toNat (g.setWidth 32)).length := by
      rw [List.length_set, hscrl_s]
      exact Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 3) occ_s.toNat) hoes3_cap
    have hoes1_n : (occ_s + 1#64).toNat = occ_s.toNat + 1 :=
      Common.bv64_add1_toNat (Nat.lt_trans (Nat.lt_trans
        (Nat.add_lt_add_left (by decide : 1 < 3) occ_s.toNat) hoes3_cap) hcap_lt64)
    have hoes2_n : (occ_s + 2#64).toNat = occ_s.toNat + 2 :=
      Common.bv64_add2_toNat (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) hoes3_cap) hcap_lt64)
    have hoes3_n : (occ_s + 3#64).toNat = occ_s.toNat + 3 :=
      Common.bv64_add3_toNat (Nat.lt_trans hoes3_cap hcap_lt64)
    have hs1_n : (s_i + 1#32).toNat = s_i.toNat + 1 :=
      Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hs_lt) cur_a.isLt)
    have hoe_32 : occ_s.setWidth 32 = BitVec.ofNat 32 occ_s.toNat :=
      Common.bv64_trunc32_eq_ofNat (Nat.lt_trans
        (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hoes3_cap) hcap_lt32)
    refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
      wl_add_ld32 hg2s_n hg2s_lt rfl hm_s <| head_wp_sub rfl rfl <| head_wp_and rfl rfl ?_
    let raw_r := scr[g.toNat + 2 + s_i.toNat]'hg2s_lt
    let bs := raw_r &&& (BitVec.ofNat 32 occ_bkt - 1#32)
    have hbs_lt : bs.toNat < occ_bkt := by
      dsimp only [bs]; rw [cong_and_sub1_u32_eq_mod hopow]; exact Nat.mod_lt _ ho_pos
    have htl_cap : tail_off + bs.toNat < hj.scratch_cap.toNat :=
      Nat.lt_of_lt_of_le (wl_add_lt_of_le hbs_lt ht_b)
        (Nat.le_trans (wl_le_of_add_le hb_h) (wl_le_of_add_le hh_cap))
    have hbkt_cap : bkt_off + bs.toNat < hj.scratch_cap.toNat :=
      Nat.lt_of_lt_of_le (wl_add_lt_of_le hbs_lt hb_h) (wl_le_of_add_le hh_cap)
    have htl_n : (BitVec.ofNat 64 tail_off + bs.setWidth 64).toNat = tail_off + bs.toNat :=
      wl_bv64_ofNat_add_zext_toNat (Nat.lt_trans htl_cap hcap_lt64)
    have hbkt_n : (BitVec.ofNat 64 bkt_off + bs.setWidth 64).toNat = bkt_off + bs.toNat :=
      wl_bv64_ofNat_add_zext_toNat (Nat.lt_trans hbkt_cap hcap_lt64)
    have hpres := wl_push_fresh_pres (gn := g.setWidth 32) (raw_r := raw_r)
      hsc_dim hlay_s hscrl_s hseq_s hht_s hocc_s hoes3_c hbs_lt
      (hgn_32.symm ▸ hg_lt) (hgn_32.symm ▸ hin_gs)
    have hoes2_lt : occ_s.toNat + 2 <
        ((scr.set occ_s.toNat (g.setWidth 32)).set (occ_s.toNat + 1) raw_r).length := by
      rw [List.length_set, List.length_set, hscrl_s]
      exact Nat.lt_trans (Nat.lt_succ_self _) hoes3_cap
    refine wl_st32_trunc rfl hoes0_lt hm_s fun _ hm1 =>
      wl_add_st32 hoes1_n hoes1_lt hm1 fun _ hm2 =>
      wl_add_st32 hoes2_n hoes2_lt hm2 fun m3 hm3 => ?_
    let scr1 := ((scr.set occ_s.toNat (g.setWidth 32)).set (occ_s.toNat + 1) raw_r).set
      (occ_s.toNat + 2) 0xFFFFFFFF#32
    have hscr1_len : scr1.length = hj.scratch_cap.toNat := by
      dsimp only [scr1]; rw [List.length_set, List.length_set, List.length_set, hscrl_s]
    have htl_lt1 : tail_off + bs.toNat < scr1.length := hscr1_len.symm ▸ htl_cap
    have hoes3_tl : occ_s.toNat + 3 ≤ tail_off + bs.toNat :=
      Nat.le_trans hoes3_c (Nat.le_trans (wl_le_of_add_le hco12_t) (Nat.le_add_right _ _))
    have hld_pt : scr1[tail_off + bs.toNat]'htl_lt1 =
        scr[tail_off + bs.toNat]?.getD 0xFFFFFFFF#32 := by
      apply Option.some.inj; rw [← List.getElem?_eq_getElem htl_lt1]; dsimp only [scr1]
      rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hoes3_tl)),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (by decide : 1 < 3) occ_s.toNat) hoes3_tl)),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hoes3_tl)),
        List.getElem?_eq_getElem (hscrl_s.symm ▸ htl_cap)]; rfl
    let pt := scr[tail_off + bs.toNat]?.getD 0xFFFFFFFF#32
    let scr2 := if pt = 0xFFFFFFFF#32 then scr1.set (bkt_off + bs.toNat)
      (BitVec.ofNat 32 occ_s.toNat) else scr1.set (pt.toNat + 2) (BitVec.ofNat 32 occ_s.toNat)
    have hscr2_len : scr2.length = hj.scratch_cap.toNat := wl_set_ite_len.trans hscr1_len
    refine head_wp_zext rfl (by decide) <| wl_add_ld32 htl_n htl_lt1 hld_pt hm3 <| wp_join0
      (fun m4 => (Eq (hj.At hp) ⋆ array (t := i32) h0.scratch_buf scr2 ⋆ WlScrRem hj vsj R) m4)
      (fun _ m4 hm4 => ?_) (fun _ hJ => ?_)
    · dsimp only [Blocks.get_here]
      refine wl_zext_add_st32_trunc htl_n (hscr2_len.symm ▸ htl_cap) hm4 fun m5 hm5 =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      rw [hoe_32] at hm5
      let scr' := scr2.set (tail_off + bs.toNat) (BitVec.ofNat 32 occ_s.toNat)
      have hfr_out : ∀ k, k < g_len ∨ (ctrl_off ≤ k ∧ k < ctrl_off + 12) → scr'[k]? = scr[k]? :=
        fun k hk => wl_push_frame_out hoes_lo hoes3_c hco12_t (wl_le_of_add_le ht_b)
          (fun hne => ⟨(hpres.1 hne).1, (hpres.1 hne).2.1⟩) hk
      exact ihs (occ_s + 3#64, s_i + 1#32, scr') m5
        (hs1_n.symm ▸ Nat.sub_lt_sub_left hs_lt (Nat.lt_succ_self _))
        ⟨hs1_n.symm ▸ Nat.succ_le_of_lt hs_lt,
          hoes3_n.symm ▸ Nat.le_trans hoes_lo (Nat.le_add_right _ 3),
          hoes3_n.symm ▸ hs1_n.symm ▸ hoes3_fit,
          by rw [hoes3_n, Nat.sub_add_comm hoes_lo, Nat.add_mod_right]; exact hoes_m3,
          hpres.2.1, fun idx hi => (hfr_out idx (Or.inl hi)).trans (hpre_s idx hi),
          (hfr_out _ (Or.inr ⟨Nat.le_add_right _ _,
            Nat.add_lt_add_left (by decide : 10 < 12) _⟩)).trans hc10_s,
          (hfr_out _ (Or.inr ⟨Nat.le_add_right _ _,
            Nat.add_lt_add_left (by decide : 11 < 12) _⟩)).trans hc11_s,
          hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1, hoes3_n.symm ▸ hpres.2.2.2.2.2, hm5⟩
    · refine wl_jnz_eq (fun hpt_s => ?_) (fun hpt_ne => ?_)
      · refine wl_zext_add_st32_trunc hbkt_n (hscr1_len.symm ▸ hbkt_cap) hm3 fun m4 hm4 =>
          head_wp_jump rfl rfl (hJ m4 ?_)
        have hpt_eq : pt = 0xFFFFFFFF#32 := hpt_s
        dsimp only [scr2]; rw [wl_ite_pos hpt_eq, ← hoe_32]; exact hm4
      · have hpt2_cap : pt.toNat + 2 < hj.scratch_cap.toNat :=
          Nat.lt_trans (hpres.1 hpt_ne).2.1
            (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hoes3_cap)
        have hpt2_n : (pt.setWidth 64 + 2#64).toNat = pt.toNat + 2 := by
          rw [Common.bv64_add2_toNat (by
            rw [Common.bv32_setWidth64_toNat]; exact Nat.lt_trans hpt2_cap hcap_lt64),
            Common.bv32_setWidth64_toNat]
        refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          wl_st32_trunc hpt2_n (hscr1_len.symm ▸ hpt2_cap) hm3 fun m4 hm4 =>
          head_wp_jump rfl rfl (hJ m4 ?_)
        have hpt_neq : pt ≠ 0xFFFFFFFF#32 := hpt_ne
        dsimp only [scr2]; rw [wl_ite_neg hpt_neq, ← hoe_32]; exact hm4
  · refine head_wp_jump rfl rfl <| hJocc occ_s ms ?_
    let vse := vsj.set .scratch_buf scr
    have hsb : vse.scratch_buf = scr := ArrVals.get_set_self vsj .scratch_buf scr
    have hok_e : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz occ_s.toNat h0 hj vs0 vse := by
      have h0' := wlStOk_with_scr (rs' := hj.res_sz) hokj hscrl_s hlay_s hseq_s hht_s hocc_s
      rwa [wl_set_res_sz_self hj] at h0'
    exact ⟨vse, hoes_lo, wl_le_of_add_le hoes_cap, hoes_m3, fun idx hi => hsb ▸ hpre_s idx hi,
      fun a ha => ArrVals.get_set_ne vsj ha scr, hsb ▸ hc10_s, hsb ▸ hc11_s, hok_e,
      wl_pack_scr (hsc_j.symm ▸ hm_s)⟩

/-! ## 2. Conditional Occurrence Push Block (`wl_ext_pushBlockExpr` / `wl_ext_pushBlock_wp`) -/

@[expose] public noncomputable def wl_ext_pushBlockExpr {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty}
    (scrPtr : V i64) (occU : V i32) (bkt64 tail64 ctrlOff occEnd g er : V i64)
    (arity : V i32) (Jocc : L [i64]) : Expr V L rs :=
  .let_ ⟨.and i64, (.var er, (.imm 4, ()))⟩ fun p64 =>
  .let_ ⟨.cmp .ne i64 .bool rfl, (.var p64.fst, (.imm 0, ()))⟩ fun p65 =>
  .jnz (.var p65.fst) (
    .let_ ⟨.zext 32 64, (.var arity, ())⟩ fun p66 =>
    .let_ ⟨.mul i64, (.var p66.fst, (.imm 3, ()))⟩ fun p67 =>
    .let_ ⟨.add i64, (.var occEnd, (.var p67.fst, ()))⟩ fun p68 =>
    .let_ ⟨.cmp .ule i64 .bool rfl, (.var p68.fst, (.var ctrlOff, ()))⟩ fun p =>
    .jnz (.var p.fst) (
      .let_ ⟨.add i64, (.var g, (.imm 1, ()))⟩ fun p =>
      .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
      .load i32 (.var p.fst) fun ld10 =>
      .group (sig := [[i32]]) (fun _Js4 => .cons (fun p =>
        wl_ext_pushsExpr scrPtr occU bkt64 tail64 occEnd g p.fst Jocc) .nil)
      (fun Js =>
        .let_ ⟨.lshr i32, (.var ld10, (.imm 28, ()))⟩ fun p =>
        .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
        .jnz (.var p.fst)
          (.let_ ⟨.and i32, (.var ld10, (.imm 67108863, ()))⟩ fun p =>
            .jump Js.fst (.var p.fst, ()))
          (.let_ ⟨.and i32, (.var ld10, (.imm 255, ()))⟩ fun p =>
            .jump Js.fst (.var p.fst, ())))
    ) (.jump Jocc (.var occEnd, ()))
  ) (.jump Jocc (.var occEnd, ()))

public theorem wl_ext_pushBlock_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {h0 hj : FullHdr} {vs0 vsj : ArrVals} {hp g_len ctrl_off occ_end g er : BitVec 64}
    {arity mw : BitVec 32} {mj : Mem 64}
    {R : Mem 64 → Prop} {Jocc : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p)
    (hg_lt : g.toNat < g_len.toNat) (hin_gj : CongGateInSeq vsj.scratch_buf g_len.toNat g.toNat 0)
    (har_eq : arity.toNat = congGateArity mw)
    (har_le : congGateArity (vsj.scratch_buf[g.toNat + 1]?.getD 0#32) ≤ congGateArity mw)
    (hoe_lo : g_len.toNat ≤ occ_end.toNat) (hoe_hi : occ_end.toNat ≤ ctrl_off.toNat)
    (hoe_m3 : (occ_end.toNat - g_len.toNat) % 3 = 0)
    (hokj : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz occ_end.toNat h0 hj vs0 vsj)
    (hmj : EvHeap hj hp vsj R mj)
    (hJocc : ∀ (occ_e' : BitVec 64) me,
      (∃ vse, g_len.toNat ≤ occ_e'.toNat ∧ occ_e'.toNat ≤ ctrl_off.toNat ∧
        (occ_e'.toNat - g_len.toNat) % 3 = 0 ∧
        (∀ idx < g_len.toNat, vse.scratch_buf[idx]? = vsj.scratch_buf[idx]?) ∧
        (∀ a ≠ .scratch_buf, vse a = vsj a) ∧
        vse.scratch_buf[ctrl_off.toNat + 10]? = vsj.scratch_buf[ctrl_off.toNat + 10]? ∧
        vse.scratch_buf[ctrl_off.toNat + 11]? = vsj.scratch_buf[ctrl_off.toNat + 11]? ∧
        WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
          ht_off ht_sz occ_e'.toNat h0 hj vs0 vse ∧
        EvHeap hj hp vse R me) →
      Jocc (occ_e', ()) me) :
    wp Γ Q X (wl_ext_pushBlockExpr h0.scratch_buf (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off) ctrl_off occ_end g er arity Jocc)
      mj := by
  have hskip : Jocc (occ_end, ()) mj :=
    hJocc occ_end mj ⟨vsj, hoe_lo, hoe_hi, hoe_m3, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl,
      hokj, hmj⟩
  unfold wl_ext_pushBlockExpr
  refine head_wp_and rfl rfl <| wl_jnz_ne (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hskip)
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wl_jnz_ule (fun hule => ?_) (fun _ => head_wp_jump rfl rfl hskip)
  have hscp_j := wl_scap_congr hokj.1.hdr.cfg; have hsc_j := wl_scr_congr hokj.1.hdr.cfg
  have hsc_dim : hj.scratch_cap.toNat < dimacsBound := hokj.1.core.caps.scratch_cap_lt
  have hscrl_j := wl_scr_len hokj.1.arr_lens
  have hc_cap_j : ctrl_off.toNat < hj.scratch_cap.toNat := hscp_j.symm ▸ hc_cap
  have hfit : occ_end.toNat + arity.toNat * 3 ≤ ctrl_off.toNat :=
    (wl_occ_add_mul3_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt hoe_hi hc_cap_j) hsc_dim)).symm ▸ hule
  obtain ⟨mw_j, hscrj_g1, hbd_gj, _⟩ :=
    wl_gate_at_info (congGateSeqOk_at_of_inSeq hokj.2.2.2.1 hin_gj)
  have hg1_lt : g.toNat + 1 < vsj.scratch_buf.length :=
    hscrl_j.symm ▸ Nat.lt_of_lt_of_le (wl_add1_lt_of_add2_le hbd_gj)
      (Nat.le_trans hokj.2.2.1.2.2.2.1 (Nat.le_of_lt hc_cap_j))
  have hg1_n : (g + 1#64).toNat = g.toNat + 1 :=
    Common.bv64_add1_toNat (Nat.lt_trans (hscrl_j ▸ hg1_lt) (Nat.lt_trans hsc_dim wl_dimacs_lt64))
  have hld_mw : vsj.scratch_buf[g.toNat + 1]'hg1_lt = mw_j :=
    Option.some.inj ((List.getElem?_eq_getElem hg1_lt).symm.trans hscrj_g1)
  have harj_le : congGateArity mw_j ≤ arity.toNat := by
    rw [har_eq]; rwa [hscrj_g1, Option.getD_some] at har_le
  exact wl_add_ld32 hg1_n hg1_lt hld_mw (hsc_j ▸ wl_carve_scr hmj) <|
    wl_arity_join_wp fun cur_a harp_eq =>
    wl_ext_pushs_wp Γ hc_cap ho_pos hopow hg_lt hin_gj hscrj_g1 harp_eq
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 3 (harp_eq.symm ▸ harj_le)) _) hfit)
      hoe_lo hoe_m3 hokj hmj hJocc

/-! ## 3. Rehash Phase (`wl_ext_rehashLoopExpr` / `wl_ext_growRehashExpr`) -/

@[expose] public noncomputable def wl_ext_rehashLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr tlim htOff newHtSz nextG ctrlOff ticks2 iEnd : V i64)
    (Jreh : L [i64, i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64]]) (fun Js6 => .cons (fun p89 =>
    .group (sig := [[]]) (fun _Js7 => .cons (fun _p90 =>
      .let_ ⟨.add i64, (.var ctrlOff, (.imm 10, ()))⟩ fun p =>
      .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
      .store (t := i32) (.imm 4294967295) (.var p.fst) (
      .jump Jreh (.var newHtSz, (.var iEnd, (.var p89.fst, ()))))
    ) .nil) (fun Js =>
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var p89.snd.fst, (.var nextG, ()))⟩ fun p90 =>
      .jnz (.var p90.fst) (
        .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p91 =>
        .load i64 (.var p91.fst) fun ld12 =>
        .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld12, (.imm 0, ()))⟩ fun p92 =>
        .jnz (.var p92.fst) (
          .let_ ⟨.cmp .ult i64 .bool rfl, (.var p89.fst, (.var tlim, ()))⟩ fun p93 =>
          .jnz (.var p93.fst) (
            .let_ ⟨.add i64, (.var p89.snd.fst, (.imm 1, ()))⟩ fun p94 =>
            .let_ ⟨.mul i64, (.var p94.fst, (.imm 4, ()))⟩ fun p95 =>
            .let_ ⟨.add i64, (.var scrPtr, (.var p95.fst, ()))⟩ fun p96 =>
            .load i32 (.var p96.fst) fun ld =>
            .group (sig := [[i32]]) (fun _Js => .cons (fun p97 =>
              .group (sig := [[i32]]) (fun _Js => .cons (fun p98 =>
                .group (sig := [[i64]]) (fun _Js => .cons (fun p =>
                  .let_ ⟨.add i64, (.var p89.snd.fst, (.imm 2, ()))⟩ fun p99 =>
                  .let_ ⟨.zext 32 64, (.var p98.fst, ())⟩ fun p100 =>
                  .let_ ⟨.add i64, (.var p99.fst, (.var p100.fst, ()))⟩ fun p101 =>
                  .jump Js6.fst (.var p.fst, (.var p101.fst, ()))
                ) .nil) (fun Js =>
                  .let_ ⟨.and i32, (.var ld, (.imm 67108864, ()))⟩ fun p99 =>
                  .let_ ⟨.cmp .eq i32 .bool rfl, (.var p99.fst, (.imm 0, ()))⟩ fun p100 =>
                  .jnz (.var p100.fst) (
                    .let_ ⟨.add i64, (.var p89.fst, (.imm 1, ()))⟩ fun p101 =>
                    .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
                      "kissat_congruence_eval_gate"
                      (.var hp, (.var p89.snd.fst, (.var htOff, (.var newHtSz,
                        (.imm 2, (.var ctrlOff, ())))))) fun p =>
                    .let_ ⟨.and i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
                    .let_ ⟨.cmp .ne i64 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
                    .jnz (.var p.fst) (.ret (.imm 20, ())) (.jump Js.fst (.var p101.fst, ()))
                  ) (.jump Js.fst (.var p89.fst, ())))
              ) .nil) (fun Js =>
                .let_ ⟨.and i32, (.var ld, (.imm 134217728, ()))⟩ fun p =>
                .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
                .jnz (.var p.fst) (.jump Js.fst (.imm 3, ())) (.jump Js.fst (.var p97.fst, ())))
            ) .nil) (fun Js =>
              .let_ ⟨.lshr i32, (.var ld, (.imm 28, ()))⟩ fun p =>
              .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
              .jnz (.var p.fst)
                (.let_ ⟨.and i32, (.var ld, (.imm 67108863, ()))⟩ fun p =>
                  .jump Js.fst (.var p.fst, ()))
                (.let_ ⟨.and i32, (.var ld, (.imm 255, ()))⟩ fun p =>
                  .jump Js.fst (.var p.fst, ())))
          ) (.jump Js.fst ())
        ) (.jump Js.fst ())
      ) (.jump Js.fst ()))
  ) .nil) fun Js => .jump Js.fst (.var ticks2, (.imm 0, ()))

@[expose] public noncomputable def wl_ext_growRehashExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr tlim htOff htSz nextG ctrlOff occEnd' ticks2 dummy : V i64)
    (Jnext : L [i64, i64, i64, i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun _Js5 => .cons (fun p =>
    .jump Jnext (.var p.fst, (.var p.snd.fst, (.var occEnd', (.var p.snd.snd.fst,
      (.var nextG, ())))))
  ) .nil) fun Js =>
    .let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p65 =>
    .load i64 (.var p65.fst) fun ld10 =>
    .let_ ⟨.mul i64, (.var ld10, (.imm 2, ()))⟩ fun p66 =>
    .let_ ⟨.cmp .uge i64 .bool rfl, (.var p66.fst, (.var htSz, ()))⟩ fun p67 =>
    .jnz (.var p67.fst) (
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var htSz, (.imm 8388608, ()))⟩ fun p68 =>
      .jnz (.var p68.fst) (
        .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p69 =>
        .let_ ⟨.shl i64, (.var htSz, (.var p69.fst, ()))⟩ fun p70 =>
        .let_ ⟨.add i64, (.var htOff, (.var p70.fst, ()))⟩ fun p71 =>
        .let_ ⟨.add i64, (.var hp, (.imm 928, ()))⟩ fun p72 =>
        .load i64 (.var p72.fst) fun ld11 =>
        .let_ ⟨.cmp .ule i64 .bool rfl, (.var p71.fst, (.var ld11, ()))⟩ fun p73 =>
        .jnz (.var p73.fst) (
          .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p74 =>
          .let_ ⟨.shl i64, (.var htSz, (.var p74.fst, ()))⟩ fun p75 =>
          .let_ ⟨.add i64, (.var ctrlOff, (.imm 7, ()))⟩ fun p76 =>
          .let_ ⟨.mul i64, (.var p76.fst, (.imm 4, ()))⟩ fun p77 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p77.fst, ()))⟩ fun p78 =>
          .let_ ⟨.trunc 64 32, (.var p75.fst, ())⟩ fun p79 =>
          .store (t := i32) (.var p79.fst) (.var p78.fst) (
          .group (sig := [[i64]]) (fun Js5 => .cons (fun p80 =>
            .let_ ⟨.cmp .ult i64 .bool rfl, (.var p80.fst, (.var p75.fst, ()))⟩ fun p81 =>
            .jnz (.var p81.fst) (
              .let_ ⟨.add i64, (.var htOff, (.var p80.fst, ()))⟩ fun p =>
              .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
              .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
              .store (t := i32) (.imm 4294967295) (.var p.fst) (
              .let_ ⟨.add i64, (.var p80.fst, (.imm 1, ()))⟩ fun p =>
              .jump Js5.fst (.var p.fst, ()))
            ) (
              .let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p82 =>
              .store (t := i64) (.imm 0) (.var p82.fst) (
              .let_ ⟨.add i64, (.var ctrlOff, (.imm 10, ()))⟩ fun p83 =>
              .let_ ⟨.mul i64, (.var p83.fst, (.imm 4, ()))⟩ fun p84 =>
              .let_ ⟨.add i64, (.var scrPtr, (.var p84.fst, ()))⟩ fun p85 =>
              .store (t := i32) (.imm 4294967294) (.var p85.fst) (
              .let_ ⟨.add i64, (.var ctrlOff, (.imm 11, ()))⟩ fun p86 =>
              .let_ ⟨.mul i64, (.var p86.fst, (.imm 4, ()))⟩ fun p87 =>
              .let_ ⟨.add i64, (.var scrPtr, (.var p87.fst, ()))⟩ fun p88 =>
              .store (t := i32) (.imm 0) (.var p88.fst) (
              wl_ext_rehashLoopExpr hp scrPtr tlim htOff p75.fst nextG ctrlOff ticks2
                p80.fst Js.fst))))
          ) .nil) fun Js => .jump Js.fst (.imm 0, ()))
        ) (.jump Js.fst (.var htSz, (.var dummy, (.var ticks2, ()))))
      ) (.jump Js.fst (.var htSz, (.var dummy, (.var ticks2, ()))))
    ) (.jump Js.fst (.var htSz, (.var dummy, (.var ticks2, ()))))

private theorem wl_inSeq_le {scr : List (BitVec 32)} {g_len t k : Nat}
    (h : CongGateInSeq scr g_len t k) : k ≤ t := by
  induction h with
  | here _ => exact Nat.le_refl _
  | step _ _ ih =>
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)) ih

private theorem wl_inSeq_step_le {scr : List (BitVec 32)} {g_len rg nxt k : Nat}
    (h1 : CongGateInSeq scr g_len rg k) (h2 : CongGateInSeq scr g_len nxt k) (hlt : rg < nxt) :
    rg + 2 + congGateStride (scr[rg + 1]?.getD 0#32) ≤ nxt := by
  induction h1 with
  | here _ =>
    cases h2 with
    | here _ => exact absurd hlt (Nat.lt_irrefl _)
    | step _ h2' => exact wl_inSeq_le h2'
  | step _ h1' ih =>
    cases h2 with
    | here _ =>
      exact absurd hlt (Nat.not_lt_of_ge (Nat.le_trans
        (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)) (wl_inSeq_le h1')))
    | step _ h2' => exact ih h2'

private def WlRehashInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len : Nat)
    (h0 : FullHdr) (vs0 : ArrVals) (hp next_g ctrl_off tlim new_ht_sz : BitVec 64)
    (R : Mem 64 → Prop) (tk rg : BitVec 64) (hg : FullHdr) (vsg : ArrVals)
    (mg : Mem 64) : Prop :=
  tk.toNat ≤ tlim.toNat + 1 ∧ rg.toNat ≤ next_g.toNat ∧
  (rg.toNat < next_g.toNat → CongGateInSeq vsg.scratch_buf g_len rg.toNat 0) ∧
  (next_g.toNat < g_len → CongGateInSeq vsg.scratch_buf g_len next_g.toNat 0) ∧
  vsg.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFE#32 ∧
  vsg.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
  WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
    ht_off new_ht_sz.toNat occ_end h0 hg vs0 vsg ∧
  EvHeap hg hp vsg R mg

private def WlRehashJoinInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len : Nat)
    (h0 : FullHdr) (vs0 : ArrVals) (hp next_g ctrl_off tlim new_ht_sz rg : BitVec 64)
    (mw : BitVec 32) (R : Mem 64 → Prop) (tk' : BitVec 64) (ht : FullHdr) (vst : ArrVals)
    (mt : Mem 64) : Prop :=
  tk'.toNat ≤ tlim.toNat + 1 ∧
  (next_g.toNat < g_len → CongGateInSeq vst.scratch_buf g_len next_g.toNat 0) ∧
  vst.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFE#32 ∧
  vst.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
  CongGateInSeq vst.scratch_buf g_len rg.toNat 0 ∧
  congGateStride (vst.scratch_buf[rg.toNat + 1]?.getD 0#32) = congGateStride mw ∧
  WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
    ht_off new_ht_sz.toNat occ_end h0 ht vs0 vst ∧
  EvHeap ht hp vst R mt

private theorem wl_ext_rehash_loop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len : Nat}
    {h0 h_clr : FullHdr} {vs0 vs_clr : ArrVals}
    {hp next_g ctrl_off tlim new_ht_sz ticks2 i_end : BitVec 64} {m_clr : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jreh : Cont [i64, i64, i64]}
    (hnext_le : next_g.toNat ≤ g_len)
    (hht_pos : 0 < new_ht_sz.toNat) (hht_bnd : new_ht_sz.toNat < 2 ^ 30)
    (hg_ht_le : g_len ≤ ht_off) (hht_cap : ht_off + new_ht_sz.toNat ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (ht2_le : ticks2.toNat ≤ tlim.toNat + 1) (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hnext_in : next_g.toNat < g_len → CongGateInSeq vs_clr.scratch_buf g_len next_g.toNat 0)
    (hc10_init : vs_clr.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFE#32)
    (hc11_init : vs_clr.scratch_buf[ctrl_off.toNat + 11]? = some 0#32)
    (hok_clr : WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off new_ht_sz.toNat occ_end h0 h_clr vs0 vs_clr)
    (hm_clr : EvHeap h_clr hp vs_clr R m_clr)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (ht_sz' : Nat) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len 0 →
      CongCtrlLayout h' vs'.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz' →
      CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
        g_len ht_off ht_sz' →
      (∃ occ_end, CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vs'.scratch_buf) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? → EvHeap h' hp vs' R m' → Q (r, ()) m')
    (hJreh : ∀ (ticks_b : BitVec 64) mb (hb : FullHdr) (vsb : ArrVals),
      ticks_b.toNat ≤ tlim.toNat + 1 →
      (next_g.toNat < g_len → CongGateInSeq vsb.scratch_buf g_len next_g.toNat 0) →
      vsb.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 →
      vsb.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 →
      WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
        q_off ht_off new_ht_sz.toNat occ_end h0 hb vs0 vsb →
      EvHeap hb hp vsb R mb →
      Jreh (new_ht_sz, (i_end, (ticks_b, ()))) mb) :
    wp Γ Q X (wl_ext_rehashLoopExpr hp h0.scratch_buf tlim (BitVec.ofNat 64 ht_off)
      new_ht_sz next_g ctrl_off ticks2 i_end Jreh) m_clr := by
  have hsc_c : h_clr.scratch_cap.toNat < dimacsBound := hok_clr.1.core.caps.scratch_cap_lt
  have hscp_c := wl_scap_congr hok_clr.1.hdr.cfg
  have hcap0_lt64 : h0.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans (hscp_c ▸ hsc_c) wl_dimacs_lt64
  unfold wl_ext_rehashLoopExpr
  refine wp_while_state (α := BitVec 64 × BitVec 64 × FullHdr × ArrVals)
    (fun s => (s.1, (s.2.1, ()))) (fun s => next_g.toNat - s.2.1.toNat)
    (fun s mg => WlRehashInv F0 F_cur occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len
      h0 vs0 hp next_g ctrl_off tlim new_ht_sz R s.1 s.2.1 s.2.2.1 s.2.2.2 mg)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (ticks2, 0#64, h_clr, vs_clr) m_clr
      ⟨ht2_le, Nat.zero_le _, fun h => .here (Nat.lt_of_lt_of_le h hnext_le), hnext_in,
        hc10_init, hc11_init, hok_clr, hm_clr⟩) ?_
  intro _ s mg hinv ih
  let tk := s.1; let rg := s.2.1; let hg := s.2.2.1; let vsg := s.2.2.2
  have htk_le := hinv.1; have hin_rg := hinv.2.2.1; have hnxt_in := hinv.2.2.2.1
  have hc10_g := hinv.2.2.2.2.1; have hc11_g := hinv.2.2.2.2.2.1
  have hok_g := hinv.2.2.2.2.2.2.1; have hmg := hinv.2.2.2.2.2.2.2
  dsimp only [Blocks.get_here]
  have hst_g := hok_g.1; have hscp_g := wl_scap_congr hst_g.hdr.cfg
  have hsc_g := wl_scr_congr hst_g.hdr.cfg; have hscrl_g := wl_scr_len hst_g.arr_lens
  have hco12_g : ctrl_off.toNat + 12 ≤ hg.scratch_cap.toNat := hok_g.2.2.1.2.2.1
  have hgl_co : g_len ≤ ctrl_off.toNat := hok_g.2.2.1.2.2.2.1
  have hco10_lt : ctrl_off.toNat + 10 < vsg.scratch_buf.length :=
    hscrl_g.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 10 < 12) _) hco12_g
  have hco10_n : (ctrl_off + 10#64).toNat = ctrl_off.toNat + 10 :=
    Common.bv64_add_off_toNat 10 (Nat.lt_trans (hscp_g ▸ hscrl_g ▸ hco10_lt) hcap0_lt64)
  refine wp_join0 (fun m_ex => m_ex = mg) (fun _ m_ex hm_ex => ?_) (fun _ hEx => ?_)
  · subst hm_ex; dsimp only [Blocks.get_here]
    have hpres := wl_set_mode_pres (mval := 0xFFFFFFFF#32) 10 (Or.inl rfl) hok_g.2.2.1 hscrl_g
      hok_g.2.2.2.1 hok_g.2.2.2.2.1 hok_g.2.2.2.2.2
    refine wl_add_st32 hco10_n hco10_lt (hsc_g ▸ wl_carve_scr hmg) fun m_new hm_new =>
      head_wp_jump rfl rfl ?_
    let scr' := vsg.scratch_buf.set (ctrl_off.toNat + 10) 0xFFFFFFFF#32
    have hsb' : (vsg.set .scratch_buf scr').scratch_buf = scr' :=
      ArrVals.get_set_self vsg .scratch_buf scr'
    have hok' : WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off new_ht_sz.toNat occ_end h0 hg vs0 (vsg.set .scratch_buf scr') := by
      have h0' := wlStOk_with_scr (rs' := hg.res_sz) hok_g hpres.1 hpres.2.1 hpres.2.2.1
        hpres.2.2.2.1 hpres.2.2.2.2
      rwa [wl_set_res_sz_self hg] at h0'
    have hpre' : ∀ idx < g_len, scr'[idx]? = vsg.scratch_buf[idx]? := fun idx hi =>
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi
        (Nat.le_trans hgl_co (Nat.le_add_right _ 10))))
    exact hJreh tk m_new hg (vsg.set .scratch_buf scr') htk_le
      (fun hlt => hsb' ▸ congGateInSeq_frame hpre' (hnxt_in hlt))
      (hsb' ▸ List.getElem?_set_self hco10_lt)
      (by rw [hsb']; dsimp only [scr']
          rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 10 < 11) _))]
          exact hc11_g)
      hok' (wl_pack_scr (hsc_g.symm ▸ hm_new))
  · refine wl_jnz_ult (fun hrg_lt =>
      wl_ld_hdr_ev (off := 1024) (by decide) (FullHdr.slice_inconsistent hg) hmg <|
      wl_jnz_eq (fun _ => wl_jnz_ult (fun htk_lt => ?_)
          (fun _ => head_wp_jump rfl rfl (hEx mg rfl)))
        (fun _ => head_wp_jump rfl rfl (hEx mg rfl)))
      (fun _ => head_wp_jump rfl rfl (hEx mg rfl))
    have hrg_glt : rg.toNat < g_len := Nat.lt_of_lt_of_le hrg_lt hnext_le
    have hin_g := hin_rg hrg_lt
    have hgat_g := congGateSeqOk_at_of_inSeq hok_g.2.2.2.1 hin_g
    obtain ⟨mw, hscr_g1, hbd_g, _⟩ := wl_gate_at_info hgat_g
    have hrg1_gl : rg.toNat + 1 < g_len := wl_add1_lt_of_add2_le hbd_g
    have hrg1_lt : rg.toNat + 1 < vsg.scratch_buf.length :=
      hscrl_g.symm ▸ hscp_g.symm ▸ Nat.lt_of_lt_of_le hrg1_gl
        (Nat.le_trans hgl_co (Nat.le_of_lt hc_cap))
    have hrg1_n : (rg + 1#64).toNat = rg.toNat + 1 :=
      Common.bv64_add1_toNat (Nat.lt_trans (hscp_g ▸ hscrl_g ▸ hrg1_lt) hcap0_lt64)
    have hld_mw : vsg.scratch_buf[rg.toNat + 1]'hrg1_lt = mw :=
      Option.some.inj ((List.getElem?_eq_getElem hrg1_lt).symm.trans hscr_g1)
    have hm_mw : vsg.scratch_buf[rg.toNat + 1]?.getD 0#32 = mw := by rw [hscr_g1, Option.getD_some]
    refine wl_add_ld32 hrg1_n hrg1_lt hld_mw (hsc_g ▸ wl_carve_scr hmg) ?_
    refine wl_arity_join_wp fun arity har_eq => ?_
    refine wl_stride_join_wp har_eq fun stride hstr_eq => ?_
    have hng_gl : rg.toNat + 2 + stride.toNat ≤ g_len := hstr_eq.symm ▸ hbd_g
    have hng : (rg + 2#64 + stride.setWidth 64).toNat = rg.toNat + 2 + stride.toNat :=
      wl_bv64_add2_zext_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt hng_gl
        (Nat.lt_of_le_of_lt hgl_co hc_cap)) hcap0_lt64)
    have hrg'_le_n : (rg + 2#64 + stride.setWidth 64).toNat ≤ next_g.toNat := by
      rw [hng, hstr_eq]
      rcases Nat.lt_or_eq_of_le hnext_le with hnxt_lt | hnxt_eq
      · rw [← hm_mw]; exact wl_inSeq_step_le hin_g (hnxt_in hnxt_lt) hrg_lt
      · rw [hnxt_eq]; exact hbd_g
    refine wp_join_state1 (α := BitVec 64 × FullHdr × ArrVals) (fun st => st.1)
      (fun st mt => WlRehashJoinInv F0 F_cur occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end
        g_len h0 vs0 hp next_g ctrl_off tlim new_ht_sz rg mw R st.1 st.2.1 st.2.2 mt) ?_ ?_
    · intro _ st mt hj_inv
      dsimp only [Blocks.get_here]
      refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_jump rfl rfl ?_
      refine ih (st.1, rg + 2#64 + stride.setWidth 64, st.2.1, st.2.2) mt ?_
        ⟨hj_inv.1, hrg'_le_n, fun hlt' => ?_, hj_inv.2.1, hj_inv.2.2.1, hj_inv.2.2.2.1,
          hj_inv.2.2.2.2.2.2.1, hj_inv.2.2.2.2.2.2.2⟩
      · rw [hng]
        exact Nat.sub_lt_sub_left hrg_lt
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_add_right _ _))
      · exact congGateInSeq_step_prefix hrg1_gl (Nat.lt_of_lt_of_le hlt' hnext_le)
          (by rw [hng, hstr_eq, ← hj_inv.2.2.2.2.2.1]) hj_inv.2.2.2.2.1
    · intro _ hJ
      refine head_wp_and rfl rfl <| wl_jnz_eq (fun _ => ?_) (fun _ =>
        head_wp_jump rfl rfl (hJ (tk, hg, vsg) mg
          ⟨htk_le, hnxt_in, hc10_g, hc11_g, hin_g, hm_mw.symm ▸ rfl, hok_g, hmg⟩))
      have htk1 : (tk + 1#64).toNat = tk.toNat + 1 :=
        Common.bv64_add1_toNat (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.succ_le_of_lt htk_lt) htlim_le) (by decide))
      refine head_wp_add rfl rfl <|
        head_wp_call (vs := (hp, rg, BitVec.ofNat 64 ht_off, new_ht_sz, 2#32, ctrl_off, ())) rfl ?_
      apply hEval
      refine ⟨congAndArityMax, F0, F_cur, hg, vsg, vsg.scratch_buf,
        g_len, occ_bkt, bkt_off, tail_off, inq_off, q_off, R,
        Nat.le_refl _, hst_g.arr_lens, hst_g.core, hok_g.2.1,
        hst_g.repr_inv, hht_pos, hht_bnd, hrg_glt,
        hho_n.symm ▸ hg_ht_le, hho_n.symm ▸ hscp_g.symm ▸ hht_cap,
        fun _ _ => rfl, hgat_g, hok_g.2.2.2.1, hin_g,
        hho_n.symm ▸ hok_g.2.2.2.2.1, hho_n.symm ▸ hok_g.2.2.1,
        fun hm_ne => absurd (by rw [hc10_g]; rfl) hm_ne.2.1, hmg, ?_⟩
      intro er hj vsj mj hcfgj hlenj hcorej hclrj hcvj hflj harj htpj
        hmcj hexj hdlj hdj hrefsj hreprj _stride0 hprefj hseqj hstrj
        _harle hhtj hlayj hctrlj he2u hguj hmj
      have hokj := wlStOk_of_eval hok_g hin_g hcfgj hlenj hcorej
        hclrj hcvj hflj harj htpj hmcj hexj hdlj hdj hrefsj hreprj
        hprefj hseqj hstrj (hho_n ▸ hhtj) (hho_n ▸ hlayj) (hho_n ▸ hctrlj.2.2.2.2.2) hguj
      refine head_wp_and rfl rfl <| wl_jnz_ne (fun he2 => ?_) (fun _ => ?_)
      · have hstj := hokj.1
        exact head_wp_ret rfl <| hQ 20#64 hj vsj new_ht_sz.toNat mj hstj.hdr.cfg
          hstj.arr_lens hstj.core hclrj hstj.hdr.cur_vars hstj.hdr.fuel hstj.hdr.arena_len
          hstj.hdr.tmp_len hstj.hdr.min_clr_len hstj.hdr.extend_len hstj.hdr.delayed_len
          hstj.hdr.d_eq hstj.arena_refs hstj.repr_inv hokj.2.2.2.1 hokj.2.2.1 hokj.2.2.2.2.1
          ⟨occ_end, hokj.2.2.2.2.2⟩ (Or.inr rfl) (fun _ => he2u he2) hstj.glue_used23_eq hmj
      · refine head_wp_jump rfl rfl <| hJ (tk + 1#64, hj, vsj) mj
          ⟨htk1.symm ▸ Nat.le_trans (Nat.succ_le_of_lt htk_lt) (Nat.le_succ _),
            fun hlt' => congGateInSeq_replace_gate hok_g.2.2.2.1 hin_g hprefj hstrj (hnxt_in hlt'),
            hctrlj.2.2.2.1.trans hc10_g, hctrlj.2.2.2.2.1.trans hc11_g,
            congGateInSeq_replace_gate hok_g.2.2.2.1 hin_g hprefj hstrj hin_g,
            by rw [hstrj]; dsimp only [_stride0]; rw [hm_mw], hokj, hmj⟩

private def WlClearInv (F_cur : List (List Nat))
    (occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len : Nat)
    (h0 ha : FullHdr) (vsa : ArrVals) (hp next_g ctrl_off new_sz : BitVec 64)
    (R : Mem 64 → Prop) (ih : BitVec 64) (scrh : List (BitVec 32)) (mh : Mem 64) : Prop :=
  ih.toNat ≤ new_sz.toNat ∧ scrh.length = ha.scratch_cap.toNat ∧
  CongCtrlLayout ha scrh g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
    ht_off new_sz.toNat ∧
  CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat scrh g_len 0 ∧
  (∀ k < ih.toNat, scrh[ht_off + k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
  CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off scrh ∧
  (next_g.toNat < g_len → CongGateInSeq scrh g_len next_g.toNat 0) ∧
  scrh[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 ∧
  scrh[ctrl_off.toNat + 11]? = some 0#32 ∧
  (Eq (ha.At hp) ⋆ array (t := i32) h0.scratch_buf scrh ⋆ WlScrRem ha vsa R) mh

private def WlGrowPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len : Nat)
    (h0 : FullHdr) (vs0 : ArrVals) (hp next_g ctrl_off tlim : BitVec 64)
    (R : Mem 64 → Prop) (ht_sz_b ticks_b : BitVec 64) (hb : FullHdr) (vsb : ArrVals)
    (mb : Mem 64) : Prop :=
  0 < ht_sz_b.toNat ∧ ht_sz_b.toNat < 2 ^ 30 ∧
  ht_off + ht_sz_b.toNat ≤ h0.scratch_cap.toNat ∧ ticks_b.toNat ≤ tlim.toNat + 1 ∧
  (next_g.toNat < g_len → CongGateInSeq vsb.scratch_buf g_len next_g.toNat 0) ∧
  vsb.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 ∧
  vsb.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
  WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
    ht_off ht_sz_b.toNat occ_end h0 hb vs0 vsb ∧
  EvHeap hb hp vsb R mb

public theorem wl_ext_growRehash_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp ht_sz_o next_g ctrl_off tlim occ_end' ticks2 dummy : BitVec 64} {ma : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jnext : Cont [i64, i64, i64, i64, i64]}
    (hnext_le : next_g.toNat ≤ g_len)
    (hht_pos : 0 < ht_sz_o.toNat) (hht_bnd : ht_sz_o.toNat < 2 ^ 30)
    (hg_ht_le : g_len ≤ ht_off) (hht_cap : ht_off + ht_sz_o.toNat ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (ht2_le : ticks2.toNat ≤ tlim.toNat + 1) (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hnext_in : next_g.toNat < g_len → CongGateInSeq vsa.scratch_buf g_len next_g.toNat 0)
    (hc10_a : vsa.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32)
    (hc11_a : vsa.scratch_buf[ctrl_off.toNat + 11]? = some 0#32)
    (hoka : WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz_o.toNat occ_end h0 ha vs0 vsa)
    (hma : EvHeap ha hp vsa R ma)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (ht_sz' : Nat) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len 0 →
      CongCtrlLayout h' vs'.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz' →
      CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
        g_len ht_off ht_sz' →
      (∃ occ_end, CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vs'.scratch_buf) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? → EvHeap h' hp vs' R m' → Q (r, ()) m')
    (hJnext : ∀ mb ys,
      (match ys with
        | (ht_sz_b, _db, occ_b, ticks_b, ng_b, ()) => ∃ hb vsb,
          0 < ht_sz_b.toNat ∧ ht_sz_b.toNat < 2 ^ 30 ∧
          ht_off + ht_sz_b.toNat ≤ h0.scratch_cap.toNat ∧ occ_b = occ_end' ∧
          ticks_b.toNat ≤ tlim.toNat + 1 ∧ ng_b = next_g ∧
          (next_g.toNat < g_len → CongGateInSeq vsb.scratch_buf g_len next_g.toNat 0) ∧
          vsb.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 ∧
          vsb.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
          WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
            ht_off ht_sz_b.toNat occ_end h0 hb vs0 vsb ∧ EvHeap hb hp vsb R mb) →
      Jnext ys mb) :
    wp Γ Q X (wl_ext_growRehashExpr hp h0.scratch_buf tlim (BitVec.ofNat 64 ht_off)
      ht_sz_o next_g ctrl_off occ_end' ticks2 dummy Jnext) ma := by
  have hsc_dim : ha.scratch_cap.toNat < dimacsBound := hoka.1.core.caps.scratch_cap_lt
  have hscp_a := wl_scap_congr hoka.1.hdr.cfg; have hsc_a := wl_scr_congr hoka.1.hdr.cfg
  have hscrl_a := wl_scr_len hoka.1.arr_lens
  have hcap_lt64 : ha.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans hsc_dim wl_dimacs_lt64
  have hco12_a : ctrl_off.toNat + 12 ≤ ha.scratch_cap.toNat := hoka.2.2.1.2.2.1
  have hlb := wl_lay_bounds hoka.2.2.1
  have hgl_co := hlb.1; have hco12_t := hlb.2.1; have ht_b := hlb.2.2.1; have hb_h := hlb.2.2.2.1
  unfold wl_ext_growRehashExpr
  refine wp_join_state (α := BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals)
    (fun s => (s.1, (s.2.1, (s.2.2.1, ()))))
    (fun s mb => WlGrowPost F0 F_cur occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len
      h0 vs0 hp next_g ctrl_off tlim R s.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 mb) ?_ ?_
  · intro _ s mb hgp
    exact head_wp_jump rfl rfl <| hJnext mb (s.1, (s.2.1, (occ_end', (s.2.2.1, (next_g, ())))))
      ⟨s.2.2.2.1, s.2.2.2.2, hgp.1, hgp.2.1, hgp.2.2.1, rfl, hgp.2.2.2.1, rfl,
        hgp.2.2.2.2.1, hgp.2.2.2.2.2.1, hgp.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.1,
        hgp.2.2.2.2.2.2.2.2⟩
  intro _ hJs
  have hskip := hJs (ht_sz_o, dummy, ticks2, ha, vsa) ma
    ⟨hht_pos, hht_bnd, hht_cap, ht2_le, hnext_in, hc10_a, hc11_a, hoka, hma⟩
  refine wl_ld_hdr_ev (off := 1144) (by decide) (FullHdr.slice_res_sz ha) hma <|
    head_wp_mul rfl rfl <| head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl hskip)
  refine wl_jnz_ult (fun hlt_8m => ?_) (fun _ => head_wp_jump rfl rfl hskip)
  refine wl_sext1_shl1_wp <| head_wp_add rfl rfl <|
    wl_ld_hdr_ev (off := 928) (by decide) (FullHdr.slice_scratch_cap ha) hma <|
    wl_jnz_ule (fun hule => ?_) (fun _ => head_wp_jump rfl rfl hskip)
  have hsh_eq : ht_sz_o <<< (1 : Nat) = ht_sz_o <<< 1#64 := rfl
  have hsh_n : (ht_sz_o <<< (1 : Nat)).toNat = 2 * ht_sz_o.toNat :=
    hsh_eq ▸ wl_bv64_shl1_lt (Nat.lt_trans hlt_8m (by decide))
  have hht_lt64 : ht_off + (ht_sz_o <<< (1 : Nat)).toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add
      (Nat.lt_of_le_of_lt (wl_le_of_add_le (hscp_a ▸ hht_cap)) hsc_dim)
      (hsh_n ▸ Nat.mul_lt_mul_of_pos_left hlt_8m (by decide))) (by decide)
  have hht_add_n : (BitVec.ofNat 64 ht_off + (ht_sz_o <<< (1 : Nat))).toNat =
      ht_off + (ht_sz_o <<< (1 : Nat)).toNat := by
    rw [Common.bv64_add_toNat (hho_n.symm ▸ hht_lt64), hho_n]
  have hcap2 : ht_off + (ht_sz_o <<< 1#64).toNat ≤ ha.scratch_cap.toNat :=
    hsh_eq ▸ hht_add_n ▸ hule
  have hct := wl_do_grow_ctrl hoka.2.2.1 hscrl_a ⟨hlt_8m, hcap2⟩
  have hc7_lt : ctrl_off.toNat + 7 < vsa.scratch_buf.length :=
    hscrl_a.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 7 < 12) _) hco12_a
  have hc7_n : (ctrl_off + 7#64).toNat = ctrl_off.toNat + 7 :=
    Common.bv64_add_off_toNat 7 (Nat.lt_trans (hscrl_a ▸ hc7_lt) hcap_lt64)
  refine wl_sext1_shl1_wp <| head_wp_add rfl rfl <|
    wl_st32_trunc hc7_n hc7_lt (hsc_a ▸ wl_carve_scr hma) fun m1 hm1 => ?_
  let new_sz := ht_sz_o <<< (1 : Nat)
  let scr' := vsa.scratch_buf.set (ctrl_off.toNat + 7) (new_sz.setWidth 32)
  have hno7 : ∀ idx, idx ≠ ctrl_off.toNat + 7 → scr'[idx]? = vsa.scratch_buf[idx]? :=
    fun idx hne => List.getElem?_set_ne (Ne.symm hne)
  have hpre7 : ∀ idx < g_len, scr'[idx]? = vsa.scratch_buf[idx]? := fun idx hi =>
    hno7 idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_trans hgl_co (Nat.le_add_right _ 7))))
  have hoe_hi : occ_end ≤ ctrl_off.toNat := hoka.2.2.2.2.2.2.1
  have hco7_t : ctrl_off.toNat + 7 < tail_off :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 7 < 12) _) hco12_t
  have hseq' : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat scr' g_len 0 :=
    congGateSeqOk_frame_slice (fun idx _ hi => hpre7 idx hi) hoka.2.2.2.1
  have hocc' : CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off scr' :=
    congOccListsOk_frame hoka.2.2.2.2.2
      (fun idx hi => hno7 idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi
        (Nat.le_trans hoe_hi (Nat.le_add_right _ 7)))))
      (fun b _ => hno7 _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hco7_t
        (Nat.le_trans (wl_le_of_add_le ht_b) (Nat.le_add_right _ b)))))
      (fun b _ => hno7 _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hco7_t (Nat.le_add_right _ b))))
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => new_sz.toNat - s.1.toNat)
    (fun s mh => WlClearInv F_cur occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len
      h0 ha vsa hp next_g ctrl_off new_sz R s.1 s.2 mh)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#64, scr') m1
      ⟨Nat.zero_le _, hct.2.2.2.1, hct.2.2.2.2, hseq',
        fun _ h => absurd h (Nat.not_lt_zero _), hocc',
        fun h => congGateInSeq_frame hpre7 (hnext_in h),
        (hno7 _ (Nat.ne_of_gt (Nat.add_lt_add_left (by decide : 7 < 10) _))).trans hc10_a,
        (hno7 _ (Nat.ne_of_gt (Nat.add_lt_add_left (by decide : 7 < 11) _))).trans hc11_a, hm1⟩) ?_
  intro _ s mh hci ih_rec
  let ih := s.1; let scrh := s.2
  have hih_le := hci.1; have hscrl_h := hci.2.1; have hlay_h := hci.2.2.1
  have hseq_h := hci.2.2.2.1; have hht_h := hci.2.2.2.2.1; have hocc_h := hci.2.2.2.2.2.1
  have hnxt_h := hci.2.2.2.2.2.2.1; have hc10_h := hci.2.2.2.2.2.2.2.1
  have hc11_h := hci.2.2.2.2.2.2.2.2.1; have hm_h := hci.2.2.2.2.2.2.2.2.2
  dsimp only [Blocks.get_here]
  refine wl_jnz_ult (fun hih_lt => ?_) (fun hih_ge => ?_)
  · have hstep := wl_rehash_clear_step hsc_dim hlay_h hscrl_h hseq_h hht_h hocc_h hih_lt
    refine wl_add_st32 hstep.1 (hstep.1 ▸ hstep.2.1) hm_h fun m2 hm2 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
    let scrh' := scrh.set (ht_off + ih.toNat) 0xFFFFFFFF#32
    have hno_ht : ∀ idx < ht_off, scrh'[idx]? = scrh[idx]? := fun idx hi =>
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))
    have hco12_h : ctrl_off.toNat + 12 ≤ ht_off :=
      Nat.le_trans hco12_t (Nat.le_trans (wl_le_of_add_le ht_b) (wl_le_of_add_le hb_h))
    exact ih_rec (ih + 1#64, scrh') m2
      (hstep.2.2.1.symm ▸ Nat.sub_lt_sub_left hih_lt (Nat.lt_succ_self _))
      ⟨hstep.2.2.1.symm ▸ Nat.succ_le_of_lt hih_lt, hstep.2.2.2.1, hstep.2.2.2.2.1,
        hstep.2.2.2.2.2.1, hstep.2.2.1.symm ▸ hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2,
        fun h => congGateInSeq_frame (fun idx hi => hno_ht idx (Nat.lt_of_lt_of_le hi hg_ht_le))
          (hnxt_h h),
        (hno_ht _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 10 < 12) _) hco12_h)).trans
          hc10_h,
        (hno_ht _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 11 < 12) _) hco12_h)).trans
          hc11_h, hm2⟩
  · have hih_eq : ih.toNat = new_sz.toNat := Nat.le_antisymm hih_le hih_ge
    have hco10_lt : ctrl_off.toNat + 10 < scrh.length :=
      hscrl_h.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 10 < 12) _) hco12_a
    have hco10_n : (ctrl_off + 10#64).toNat = ctrl_off.toNat + 10 :=
      Common.bv64_add_off_toNat 10 (Nat.lt_trans (hscrl_h ▸ hco10_lt) hcap_lt64)
    have hco11_cap : ctrl_off.toNat + 11 < ha.scratch_cap.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 11 < 12) _) hco12_a
    have hco11_lt : ctrl_off.toNat + 11 < (scrh.set (ctrl_off.toNat + 10) 0xFFFFFFFE#32).length :=
      (List.length_set.trans hscrl_h).symm ▸ hco11_cap
    have hco11_n : (ctrl_off + 11#64).toNat = ctrl_off.toNat + 11 :=
      Common.bv64_add_off_toNat 11 (Nat.lt_trans hco11_cap hcap_lt64)
    refine wl_st_hdr_scr (off := 1144) (by decide) (FullHdr.slice_res_sz ha)
        (FullHdr.set_res_sz_toBytes ha 0#64) hm_h fun m1 hm1 =>
      wl_add_st32 hco10_n hco10_lt hm1 fun m2 hm2 =>
      wl_add_st32 hco11_n hco11_lt hm2 fun m3 hm3 => ?_
    let scr_clr := (scrh.set (ctrl_off.toNat + 10) 0xFFFFFFFE#32).set (ctrl_off.toNat + 11) 0#32
    let h_clr := ha.set_res_sz 0#64
    let vs_clr := vsa.set .scratch_buf scr_clr
    have hsb_clr : vs_clr.scratch_buf = scr_clr := ArrVals.get_set_self vsa .scratch_buf scr_clr
    have hht_clr : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat
        scrh scrh g_len ht_off new_sz.toNat :=
      fun k hk => Or.inl (hht_h k (hih_eq.symm ▸ hk))
    have hp10 := wl_set_mode_pres (mval := 0xFFFFFFFE#32) 10 (Or.inl rfl)
      hlay_h hscrl_h hseq_h hht_clr hocc_h
    have hp11 := wl_set_mode_pres (mval := 0#32) 11 (Or.inr rfl)
      hp10.2.1 hp10.1 hp10.2.2.1 hp10.2.2.2.1 hp10.2.2.2.2
    have hok_clr : WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off new_sz.toNat occ_end h0 h_clr vs0 vs_clr :=
      wlStOk_with_scr (rs' := 0#64) hoka hp11.1 hp11.2.1 hp11.2.2.1 hp11.2.2.2.1 hp11.2.2.2.2
    have hno_1011 : ∀ idx < g_len, scr_clr[idx]? = scrh[idx]? := fun idx hi => by
      dsimp only [scr_clr]
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi
            (Nat.le_trans hgl_co (Nat.le_add_right _ 11)))),
          List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi
            (Nat.le_trans hgl_co (Nat.le_add_right _ 10))))]
    have hc10_clr : vs_clr.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFE#32 := by
      rw [hsb_clr]; dsimp only [scr_clr]
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide : 10 < 11) _)),
        List.getElem?_set_self hco10_lt]
    have hc11_clr : vs_clr.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 :=
      hsb_clr ▸ List.getElem?_set_self hco11_lt
    exact wl_ext_rehash_loop_wp Γ hEval hnext_le hct.1 hct.2.1 hg_ht_le
      (hscp_a ▸ hct.2.2.1) hc_cap htlim_le ht2_le hho_n
      (fun hlt => hsb_clr ▸ congGateInSeq_frame hno_1011 (hnxt_h hlt))
      hc10_clr hc11_clr hok_clr (wl_pack_set_scr (hsc_a.symm ▸ hm3)) hQ
      (fun ticks_b mb hb vsb htkb hnb h10b h11b hokb hmb =>
        hJs (new_sz, ih, ticks_b, hb, vsb) mb
          ⟨hct.1, hct.2.1, hscp_a ▸ hct.2.2.1, htkb, hnb, h10b, h11b, hokb, hmb⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
