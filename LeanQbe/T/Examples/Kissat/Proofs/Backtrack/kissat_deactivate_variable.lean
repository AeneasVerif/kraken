/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_deactivate_variable`
(`Proofs.Backtrack.kissat_deactivate_variable`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Proofs
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Src.Backtrack

/-! ## 1. Separation Layout, Header Identities & `FC.Head` Micro-Kit -/

private def DeactMem (p : BitVec 64) (h h0 : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h.At p) ⋆ (array (t := i8) h0.values vals ⋆ (array (t := i32) h0.flags fl ⋆
    (array (t := i32) h0.q_prev qp ⋆ (array (t := i32) h0.q_next qn ⋆
      (array (t := i32) h0.q_stamp qs ⋆ (array (t := i32) h0.heap hp ⋆
        (array (t := i32) h0.pos ps ⋆ (array64 h0.score sc ⋆ R))))))))

private def deactHeapFixed (h : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
  array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs

private theorem deactivateMem_eq_heap (p : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop) :
    (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) =
      (HeapMem p h hp ps sc ⋆ (deactHeapFixed h vals fl qp qn qs ⋆ R)) := by
  dsimp only [deactivateMem, HeapMem, deactHeapFixed]
  have hsw : ∀ A B C D : Mem 64 → Prop, (A ⋆ B) ⋆ C ⋆ D = (A ⋆ C) ⋆ (B ⋆ D) := fun A B C D => by
    rw [sep_assoc A B, sep_comm B C, ← sep_assoc A C, sep_assoc (A ⋆ C) B D]
  have h1 := hsw (Eq (h.At p))
    (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.q_prev qp ⋆
      array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs)
    (array (t := i32) h.heap hp ⋆ array (t := i32) h.pos ps ⋆ array64 h.score sc) R
  simpa only [sep_assoc] using h1

private theorem deactMem_eq_deactivateMem {p : BitVec 64} {h h0 : FullHdr} (hc : h.cfg = h0.cfg)
    (vals : List (BitVec 8)) (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) :
    DeactMem p h h0 vals fl qp qn qs hp ps sc R =
      (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) := by
  dsimp only [DeactMem, deactivateMem]
  rw [show h0.values = h.values from (congrArg FullHdrCfg.values hc).symm,
    show h0.flags = h.flags from (congrArg FullHdrCfg.flags hc).symm,
    show h0.q_prev = h.q_prev from (congrArg FullHdrCfg.q_prev hc).symm,
    show h0.q_next = h.q_next from (congrArg FullHdrCfg.q_next hc).symm,
    show h0.q_stamp = h.q_stamp from (congrArg FullHdrCfg.q_stamp hc).symm,
    show h0.heap = h.heap from (congrArg FullHdrCfg.heap hc).symm,
    show h0.pos = h.pos from (congrArg FullHdrCfg.pos hc).symm,
    show h0.score = h.score from (congrArg FullHdrCfg.score hc).symm]
  simp only [sep_assoc]

private theorem deact_set_unass_self (h : FullHdr) : h.set_unassigned h.unassigned = h := by
  cases h; rfl
private theorem deact_set_q2_self (h : FullHdr) :
    (h.set_q_search_idx h.q_search_idx).set_q_search_stamp h.q_search_stamp = h := by
  cases h; rfl
private theorem deact_set_qf_self (h : FullHdr) : h.set_q_first h.q_first = h := by cases h; rfl
private theorem deact_set_ql_self (h : FullHdr) : h.set_q_last h.q_last = h := by cases h; rfl
private theorem deact_set_q4_self (h : FullHdr) :
    (((h.set_q_search_idx h.q_search_idx).set_q_search_stamp h.q_search_stamp).set_q_first
      h.q_first).set_q_last h.q_last = h := by cases h; rfl
private theorem deact_set_hl_self (h : FullHdr) : h.set_heap_len h.heap_len = h := by cases h; rfl
private theorem deact_cfg_unass (h : FullHdr) (x : BitVec 64) : (h.set_unassigned x).cfg = h.cfg :=
  by cases h; rfl
private theorem deact_cfg_q4 (h : FullHdr) (a b c d : BitVec 64) :
    ((((h.set_q_search_idx a).set_q_search_stamp b).set_q_first c).set_q_last d).cfg = h.cfg := by
  cases h; rfl
private theorem deact_cfg_hl (h : FullHdr) (a : BitVec 64) : (h.set_heap_len a).cfg = h.cfg := by
  cases h; rfl
private theorem deact_cv_unass (h : FullHdr) (x : BitVec 64) :
    (h.set_unassigned x).cur_vars = h.cur_vars := by cases h; rfl
private theorem deact_cv_q4 (h : FullHdr) (a b c d : BitVec 64) :
    ((((h.set_q_search_idx a).set_q_search_stamp b).set_q_first c).set_q_last d).cur_vars =
      h.cur_vars := by cases h; rfl
private theorem deact_cv_hl (h : FullHdr) (a : BitVec 64) :
    (h.set_heap_len a).cur_vars = h.cur_vars := by cases h; rfl

private theorem dv_addr4 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem dv_addr8 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (hn ▸ idx.isLt), hn])
private theorem dv_shl1_v (v : BitVec 32) : (v.setWidth 64 <<< (1 : Nat)).toNat = 2 * v.toNat := by
  rw [Common.bv64_shl1_lt63_toNat (by
    rw [Common.bv32_setWidth64_toNat]; exact Nat.lt_trans v.isLt (by decide)),
    Common.bv32_setWidth64_toNat]
private theorem dv_sub1_toNat {n : BitVec 64} (h : 0 < n.toNat) :
    (n - 1#64).toNat = n.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ n.toNat from h))]
  rfl

private theorem dv_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem dv_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  dv_ld_l (sep_comm P Q ▸ hm) hl
private theorem dv_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem dv_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨h1, h2⟩ := dv_st_l (sep_comm P Q ▸ hm) hs; ⟨h1, sep_comm Q' P ▸ h2⟩
private theorem dv_hdr_sl {p : BitVec 64} {h0 : FullHdr} {v : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hh : h0.At p = m1) :
    (bytes (p + BitVec.ofNat 64 off) (Int.toBytes 8 v.toInt) ⋆
      (bytes p (h0.toBytes.take off) ⋆
        bytes (p + BitVec.ofNat 64 (off + 8)) (h0.toBytes.drop (off + 8)))) m1 := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice p h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact hsp ▸ (show bytes p h0.toBytes m1 from hh)
private theorem dv_hdr_st_base {p : BitVec 64} {h0 h1 : FullHdr} {v0 v : BitVec 64} {off : Nat}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At p = m1) : storeOk m1 i64 (p + BitVec.ofNat 64 off) ∧
    Eq (h1.At p) (storeMem m1 i64 (p + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0; have hr := store_cell64 v (dv_hdr_sl hoff hs hh)
  refine ⟨hr.1, ?_⟩; show bytes p h1.toBytes _
  rw [← hupd, bytes_slice_replace p h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {p : BitVec 64} {h h0 : FullHdr}
  {vals : List (BitVec 8)} {fl qp qn qs hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem dv_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 off), ())) fun q =>
      .load i64 (.var q.1) k) m :=
  head_wp_add rfl rfl <|
    head_wp_load rfl (dv_ld_l hm fun h1 => loadVal_cell64 (dv_hdr_sl hoff hs h1)) hk
private theorem dv_st_hdr {off : Nat} {h1 : FullHdr} {v0 v : BitVec 64} {va : Arg Val i64}
    {k : Expr Val Cont []} (hv : va.val = v) (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m)
    (hk : ∀ m', DeactMem p h1 h0 vals fl qp qn qs hp ps sc R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 off), ())) fun q =>
      .store (t := i64) va (.var q.1) k) m := by
  have hst := dv_st_l hm (dv_hdr_st_base (v := v) hoff hs hupd)
  exact head_wp_add rfl rfl ⟨hst.1, hk _ (hv ▸ hst.2)⟩
private theorem dv_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont []} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun q => .load i32 (.var q.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (dv_addr4 base idx hn ▸ hl) hk
private theorem dv_st32 {base idx : BitVec 64} {n : Nat} {v : Arg Val i32} {P' : Mem 64 → Prop}
    {k : Expr Val Cont []} (hn : idx.toNat = n)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) v.val))
    (hk : ∀ m', P' m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun q => .store v (.var q.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨dv_addr4 base idx hn ▸ hs.1, hk _ (dv_addr4 base idx hn ▸ hs.2)⟩
private theorem dv_ld_vals {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n)
    (hi : n < vals.length) (hk : wp Γ Q X (k (vals[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h0.values, .var idx, ())) fun q =>
      .load i8 (.var q.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl
    (dv_addr8 h0.values idx hn ▸ dv_ld_r hm (loadVal_array (by decide) hi)) hk
private theorem dv_ld_fl {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < fl.length) :
    wp Γ Q X (k (fl[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h0.flags, .var o.1, ())) fun q =>
        .load i32 (.var q.1) k) m :=
  dv_ld32 hn (dv_ld_r hm fun h1 => dv_ld_r h1 (loadVal_array (by decide) hi))
private theorem dv_upd_fl {v flag : BitVec 32} {k : Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hi : v.toNat < fl.length)
    (hk : ∀ m', DeactMem p h h0 vals (fl.set v.toNat ((fl[v.toNat] &&& ~~~1#32) ||| flag))
      qp qn qs hp ps sc R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var h0.flags, .var p2.1, ())) fun p3 =>
      .let_ (Op.mk (.zext 32 64) (.var v, ())) fun p4 =>
      .let_ (Op.mk (.mul i64) (.var p4.1, .imm 4#64, ())) fun p5 =>
      .let_ (Op.mk (.add i64) (.var h0.flags, .var p5.1, ())) fun p6 =>
      .load i32 (.var p6.1) fun ld =>
      .let_ (Op.mk (.not i32) (.imm 1#32, ())) fun p7 =>
      .let_ (Op.mk (.and i32) (.var ld, .var p7.1, ())) fun p8 =>
      .let_ (Op.mk (.or i32) (.var p8.1, .var flag, ())) fun p9 =>
      .store (.var p9.1) (.var p3.1) k) m := by
  have hz := Common.bv32_setWidth64_toNat v
  have hl := dv_ld_r hm fun h1 => dv_ld_r h1 (loadVal_array (t := i32) (by decide) hi)
  have hs := dv_st_r hm fun h1 => dv_st_r h1
    (store_array (t := i32) ((fl[v.toNat] &&& ~~~1#32) ||| flag) (by decide) hi)
  exact head_wp_zext (va := v) rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext (va := v) rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (dv_addr4 h0.flags _ hz ▸ hl) <| head_wp_not_bits rfl <|
    head_wp_and rfl rfl <| head_wp_or rfl rfl
    ⟨dv_addr4 h0.flags _ hz ▸ hs.1, hk _ (dv_addr4 h0.flags _ hz ▸ hs.2)⟩
private theorem dv_ld_qp {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < qp.length) :
    wp Γ Q X (k (qp[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h0.q_prev, .var o.1, ())) fun q =>
        .load i32 (.var q.1) k) m :=
  dv_ld32 hn (dv_ld_r hm fun h1 => dv_ld_r h1 fun h2 => dv_ld_r h2 (loadVal_array (by decide) hi))
private theorem dv_st_qp {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < qp.length)
    (hk : ∀ m', DeactMem p h h0 vals fl (qp.set n v.val) qn qs hp ps sc R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.q_prev, .var o.1, ())) fun q => .store v (.var q.1) k) m :=
  dv_st32 hn (dv_st_r hm fun h1 => dv_st_r h1 fun h2 =>
    dv_st_r h2 (store_array v.val (by decide) hi)) hk
private theorem dv_ld_qn {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < qn.length) :
    wp Γ Q X (k (qn[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h0.q_next, .var o.1, ())) fun q =>
        .load i32 (.var q.1) k) m :=
  dv_ld32 hn (dv_ld_r hm fun h1 => dv_ld_r h1 fun h2 => dv_ld_r h2 fun h3 =>
    dv_ld_r h3 (loadVal_array (by decide) hi))
private theorem dv_st_qn {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < qn.length)
    (hk : ∀ m', DeactMem p h h0 vals fl qp (qn.set n v.val) qs hp ps sc R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.q_next, .var o.1, ())) fun q => .store v (.var q.1) k) m :=
  dv_st32 hn (dv_st_r hm fun h1 => dv_st_r h1 fun h2 => dv_st_r h2 fun h3 =>
    dv_st_r h3 (store_array v.val (by decide) hi)) hk
private theorem dv_ld_qs {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < qs.length) :
    wp Γ Q X (k (qs[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h0.q_stamp, .var o.1, ())) fun q =>
        .load i32 (.var q.1) k) m :=
  dv_ld32 hn (dv_ld_r hm fun h1 => dv_ld_r h1 fun h2 => dv_ld_r h2 fun h3 =>
    dv_ld_r h3 fun h4 => dv_ld_r h4 (loadVal_array (by decide) hi))
private theorem dv_ld_hp {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < hp.length) :
    wp Γ Q X (k (hp[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h0.heap, .var o.1, ())) fun q =>
        .load i32 (.var q.1) k) m :=
  dv_ld32 hn (dv_ld_r hm fun h1 => dv_ld_r h1 fun h2 => dv_ld_r h2 fun h3 =>
    dv_ld_r h3 fun h4 => dv_ld_r h4 fun h5 => dv_ld_r h5 (loadVal_array (by decide) hi))
private theorem dv_st_hp {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < hp.length)
    (hk : ∀ m', DeactMem p h h0 vals fl qp qn qs (hp.set n v.val) ps sc R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.heap, .var o.1, ())) fun q => .store v (.var q.1) k) m :=
  dv_st32 hn (dv_st_r hm fun h1 => dv_st_r h1 fun h2 => dv_st_r h2 fun h3 =>
    dv_st_r h3 fun h4 => dv_st_r h4 fun h5 => dv_st_r h5 (store_array v.val (by decide) hi)) hk
private theorem dv_ld_ps {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < ps.length) :
    wp Γ Q X (k (ps[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h0.pos, .var o.1, ())) fun q =>
        .load i32 (.var q.1) k) m :=
  dv_ld32 hn (dv_ld_r hm fun h1 => dv_ld_r h1 fun h2 => dv_ld_r h2 fun h3 =>
    dv_ld_r h3 fun h4 => dv_ld_r h4 fun h5 => dv_ld_r h5 fun h6 =>
      dv_ld_r h6 (loadVal_array (by decide) hi))
private theorem dv_st_ps {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hm : DeactMem p h h0 vals fl qp qn qs hp ps sc R m) (hn : idx.toNat = n) (hi : n < ps.length)
    (hk : ∀ m', DeactMem p h h0 vals fl qp qn qs hp (ps.set n v.val) sc R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.pos, .var o.1, ())) fun q => .store v (.var q.1) k) m :=
  dv_st32 hn (dv_st_r hm fun h1 => dv_st_r h1 fun h2 => dv_st_r h2 fun h3 =>
    dv_st_r h3 fun h4 => dv_st_r h4 fun h5 => dv_st_r h5 fun h6 =>
      dv_st_r h6 (store_array v.val (by decide) hi)) hk

private theorem dv_zext {a : BitVec 32} {k : K1 [] i64} (h : wp Γ Q X (k (a.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var a, ())) k) m :=
  head_wp_zext (va := a) rfl (by decide) h
private theorem dv_jnz_uge {a b : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : b.toNat ≤ a.toNat → wp Γ Q X e1 m) (h2 : a.toNat < b.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var a, .var b, ())) fun q =>
      .jnz (.var q.1) e1 e2) m :=
  head_wp_cmp_uge (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ule] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.lt_of_not_ge (by rw [BitVec.ule] at h; exact of_decide_eq_false h)))
private theorem dv_jnz_ult {a b : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var a, .var b, ())) fun q =>
      .jnz (.var q.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem dv_jnz_ule {a b : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : a.toNat ≤ b.toNat → wp Γ Q X e1 m) (h2 : b.toNat < a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var a, .var b, ())) fun q =>
      .jnz (.var q.1) e1 e2) m :=
  head_wp_cmp_ule (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ule] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.lt_of_not_ge (by rw [BitVec.ule] at h; exact of_decide_eq_false h)))
private theorem dv_jnz_ugt0 {a : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : 0 < a.toNat → wp Γ Q X e1 m) (h2 : wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var a, .imm 0#64, ())) fun q =>
      .jnz (.var q.1) e1 e2) m :=
  head_wp_cmp_ugt (va := a) (vb := 0#64) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h)) (fun _ => h2)
end HeadKit

/-! ## 2. Public Contract Predicates -/

@[expose] public def DeactCompat (h0 h1 : FullHdr)
    (vals0 vals1 : List (BitVec 8))
    (fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1 : List (BitVec 32))
    (sc0 sc1 : List (BitVec 64)) : Prop :=
  h1 = ((((((h0.set_unassigned h1.unassigned).set_q_search_idx h1.q_search_idx).set_q_search_stamp
    h1.q_search_stamp).set_q_first h1.q_first).set_q_last h1.q_last).set_heap_len h1.heap_len) ∧
  vals1 = vals0 ∧ fl1.length = fl0.length ∧ qp1.length = qp0.length ∧
  qn1.length = qn0.length ∧ qs1 = qs0 ∧ hp1.length = hp0.length ∧
  ps1.length = ps0.length ∧ sc1 = sc0

@[expose] public def DeactHeapCall (fn : Sym) (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 8) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 64) → (Mem 64 → Prop) → Prop) : Prop :=
  ∀ p (v : BitVec 32) h vals fl qp qn qs hp ps sc R m Q X,
    P p h vals fl qp qn qs hp ps sc R →
    h.cur_vars.toNat < 2 ^ 32 → v.toNat < h.cur_vars.toNat →
    h.cur_vars.toNat ≤ hp.length → h.cur_vars.toNat ≤ ps.length →
    h.cur_vars.toNat ≤ sc.length →
    (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) m →
    (∀ hp' ps' m', hp'.length = hp.length → ps'.length = ps.length →
      (deactivateMem p h vals fl qp qn qs hp' ps' sc ⋆ R) m' → Q () m') →
    Γ fn [i64, i32] [] (p, v, ()) m Q X

@[expose] public def DeactDownCall (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 8) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (Final : Mem 64 → Prop) : Prop :=
  ∀ p (v : BitVec 32) h vals fl qp qn qs hp ps sc R m Q X,
    P p h vals fl qp qn qs hp ps sc R →
    h.cur_vars.toNat < 2 ^ 32 → v.toNat < h.cur_vars.toNat →
    h.cur_vars.toNat ≤ hp.length → h.cur_vars.toNat ≤ ps.length →
    h.cur_vars.toNat ≤ sc.length →
    (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) m →
    (∀ hp' ps' m', hp'.length = hp.length → ps'.length = ps.length →
      (deactivateMem p h vals fl qp qn qs hp' ps' sc ⋆ R) m' → Final m') →
    (∀ m', Final m' → Q () m') →
    Γ "kissat_bubble_down" [i64, i32] [] (p, v, ()) m Q X

private theorem deactCompat_mk {h0 : FullHdr} (u1 qsi qss qf ql hl : BitVec 64)
    {vals : List (BitVec 8)} {fl fl1 qp qp2 qn qn2 qs hp hp3 ps ps3 : List (BitVec 32)}
    {sc : List (BitVec 64)} (lfl1 : fl1.length = fl.length) (lqp2 : qp2.length = qp.length)
    (lqn2 : qn2.length = qn.length) (lhp3 : hp3.length = hp.length)
    (lps3 : ps3.length = ps.length) :
    DeactCompat h0 ((((((h0.set_unassigned u1).set_q_search_idx qsi).set_q_search_stamp
      qss).set_q_first qf).set_q_last ql).set_heap_len hl)
      vals vals fl fl1 qp qp2 qn qn2 qs qs hp hp3 ps ps3 sc sc :=
  ⟨by cases h0; rfl, rfl, lfl1, lqp2, lqn2, rfl, lhp3, lps3, rfl⟩

/-! ## 3. Main WP Proof (`kissat_deactivate_variable_wp_gen` & `_wp`) -/

/-- Generic WP soundness proof for `kissat_deactivate_variable`. -/
public theorem kissat_deactivate_variable_wp_gen (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 8) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (hUp : DeactHeapCall "kissat_bubble_up" Γ P)
    {p : BitVec 64} {v flag : BitVec 32} {h : FullHdr}
    {vals : List (BitVec 8)} {fl qp qn qs hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hDown : DeactDownCall Γ P (Q ()))
    (hCompat : ∀ p h0 h1 vals0 vals1 fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1 sc0 sc1 R,
      DeactCompat h0 h1 vals0 vals1 fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1 sc0 sc1 →
      P p h0 vals0 fl0 qp0 qn0 qs0 hp0 ps0 sc0 R →
      P p h1 vals1 fl1 qp1 qn1 qs1 hp1 ps1 sc1 R)
    (hcv32 : h.cur_vars.toNat < 2 ^ 32)
    (hvals : 2 * h.cur_vars.toNat ≤ vals.length) (hfl : h.cur_vars.toNat ≤ fl.length)
    (hqp : h.cur_vars.toNat ≤ qp.length) (hqn : h.cur_vars.toNat ≤ qn.length)
    (hqs : h.cur_vars.toNat ≤ qs.length) (hhp : h.cur_vars.toNat ≤ hp.length)
    (hps : h.cur_vars.toNat ≤ ps.length) (hsc : h.cur_vars.toNat ≤ sc.length)
    (hP : v.toNat < h.cur_vars.toNat → P p h vals fl qp qn qs hp ps sc R)
    (hm : (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) m)
    (hQ : if h.cur_vars.toNat ≤ v.toNat then Q () m else
      ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
        fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
        hp'.length = hp.length → ps'.length = ps.length →
        (deactivateMem p
          ((((((h.set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first
            qf').set_q_last ql').set_heap_len hl') vals fl' qp' qn' qs hp' ps' sc ⋆ R) m' →
        Q () m') :
    Func.wp Γ kissat_deactivate_variable_body (p, v, flag, ()) m Q X := by
  have hz32 := Common.bv32_setWidth64_toNat v
  have hm0 : DeactMem p h h vals fl qp qn qs hp ps sc R m :=
    (congrFun (deactMem_eq_deactivateMem rfl vals fl qp qn qs hp ps sc R) m).mpr hm
  dsimp only [Func.wp, kissat_deactivate_variable_body]
  refine dv_ld_hdr (by decide) h.slice_cur_vars hm0 <| dv_zext <| dv_jnz_uge ?_ ?_
  · intro hge
    have hle : h.cur_vars.toNat ≤ v.toNat := hz32 ▸ hge
    rw [ite_eq_left hle] at hQ; exact head_wp_ret rfl hQ
  · intro hlt_bv
    have hlt : v.toNat < h.cur_vars.toNat := hz32 ▸ hlt_bv
    rw [ite_eq_right (Nat.not_le_of_gt hlt)] at hQ
    have hv_fl : v.toNat < fl.length := Nat.lt_of_lt_of_le hlt hfl
    have hv_vals : 2 * v.toNat < vals.length :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 2)) hvals
    have hv_qp : v.toNat < qp.length := Nat.lt_of_lt_of_le hlt hqp
    have hv_qn : v.toNat < qn.length := Nat.lt_of_lt_of_le hlt hqn
    have hv_ps : v.toNat < ps.length := Nat.lt_of_lt_of_le hlt hps
    refine dv_ld_hdr (by decide) h.slice_flags hm0 <|
      dv_ld_hdr (by decide) h.slice_values hm0 <|
      dv_zext <| dv_ld_fl hm0 hz32 hv_fl <|
      head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl ?_
    refine wp_join0 (fun m1 => ∃ u1 : BitVec 64,
        DeactMem p (h.set_unassigned u1) h vals fl qp qn qs hp ps sc R m1) ?_ ?_
    · intro _ m1 ⟨u1, hm1⟩
      let h1 := h.set_unassigned u1
      have h1_cfg : h1.cfg = h.cfg := deact_cfg_unass h u1
      have h1_cv : h1.cur_vars = h.cur_vars := deact_cv_unass h u1
      rw [Blocks.get_here]
      refine dv_upd_fl hm1 hv_fl fun m1' hm1' => ?_
      let fl1 := fl.set v.toNat ((fl[v.toNat] &&& ~~~1#32) ||| flag)
      have lfl1 : fl1.length = fl.length := by simp [fl1]
      have h1_qp : h1.q_prev = h.q_prev := congrArg FullHdrCfg.q_prev h1_cfg
      have h1_qn : h1.q_next = h.q_next := congrArg FullHdrCfg.q_next h1_cfg
      have h1_qs : h1.q_stamp = h.q_stamp := congrArg FullHdrCfg.q_stamp h1_cfg
      refine dv_ld_hdr (val := h.q_prev) (by decide) (h1_qp ▸ h1.slice_q_prev) hm1' <|
        dv_ld_hdr (val := h.q_next) (by decide) (h1_qn ▸ h1.slice_q_next) hm1' <|
        dv_ld_hdr (val := h.q_stamp) (by decide) (h1_qs ▸ h1.slice_q_stamp) hm1' <|
        dv_zext <| dv_ld_qp hm1' hz32 hv_qp <| dv_zext <| dv_ld_qn hm1' hz32 hv_qn ?_
      refine wp_join0 (fun m2 => ∃ qsi qss qf ql qp2 qn2,
          qp2.length = qp.length ∧ qn2.length = qn.length ∧
          DeactMem p ((((h1.set_q_search_idx qsi).set_q_search_stamp qss).set_q_first
            qf).set_q_last ql) h vals fl1 qp2 qn2 qs hp ps sc R m2) ?_ ?_
      · intro _ m2 ⟨qsi, qss, qf, ql, qp2, qn2, lqp2, lqn2, hm2⟩
        let h2 := (((h1.set_q_search_idx qsi).set_q_search_stamp qss).set_q_first qf).set_q_last ql
        have h2_cfg : h2.cfg = h.cfg := (deact_cfg_q4 h1 qsi qss qf ql).trans h1_cfg
        have h2_cv : h2.cur_vars = h.cur_vars := (deact_cv_q4 h1 qsi qss qf ql).trans h1_cv
        have h2_ps : h2.pos = h.pos := congrArg FullHdrCfg.pos h2_cfg
        have h2_hp : h2.heap = h.heap := congrArg FullHdrCfg.heap h2_cfg
        rw [Blocks.get_here]
        refine dv_ld_hdr (val := h.pos) (by decide) (h2_ps ▸ h2.slice_pos) hm2 <|
          dv_ld_hdr (val := h.heap) (by decide) (h2_hp ▸ h2.slice_heap) hm2 <|
          dv_ld_hdr (by decide) h2.slice_heap_len hm2 <|
          dv_zext <| dv_ld_ps hm2 hz32 hv_ps ?_
        refine wp_join0 (fun m3 => Q () m3 ∨ ∃ hl hp3 ps3,
            hp3.length = hp.length ∧ ps3.length = ps.length ∧
            DeactMem p (h2.set_heap_len hl) h vals fl1 qp2 qn2 qs hp3 ps3 sc R m3) ?_ ?_
        · intro _ m3 h3
          rw [Blocks.get_here]
          rcases h3 with hf | ⟨hl, hp3, ps3, lhp3, lps3, hm3⟩
          · exact head_wp_ret rfl hf
          · have h3_cfg : (h2.set_heap_len hl).cfg = h.cfg := (deact_cfg_hl h2 hl).trans h2_cfg
            exact head_wp_ret rfl <| hQ u1 qsi qss qf ql hl fl1 qp2 qn2 hp3 ps3 m3
              lfl1 lqp2 lqn2 lhp3 lps3
              ((congrFun (deactMem_eq_deactivateMem h3_cfg ..) m3).mp hm3)
        · intro Jd hJd
          have hno : wp Γ Q X (.jump Jd ()) m2 :=
            head_wp_jump rfl rfl <| hJd m2 <| Or.inr ⟨h2.heap_len, hp, ps, rfl, rfl,
              deact_set_hl_self h2 ▸ hm2⟩
          refine dv_jnz_ugt0 (fun hn_pos => dv_jnz_ule (fun hn_le => dv_zext <|
            dv_jnz_ult (fun hp_lt => ?_) (fun _ => hno)) (fun _ => hno)) hno
          have hn_sub1_lt : h2.heap_len.toNat - 1 < hp.length :=
            Nat.lt_of_lt_of_le (Nat.sub_lt hn_pos (by decide)) (Nat.le_trans hn_le hhp)
          have hp_lt_hp : ps[v.toNat].toNat < hp.length :=
            Nat.lt_of_lt_of_le (Common.bv32_setWidth64_toNat _ ▸ hp_lt) (Nat.le_trans hn_le hhp)
          refine dv_zext <| dv_ld_hp hm2 (Common.bv32_setWidth64_toNat _) hp_lt_hp <|
            head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => ?_) (fun _ => hno)
          let h3 := h2.set_heap_len (h2.heap_len - 1#64)
          have h3_cfg : h3.cfg = h.cfg := (deact_cfg_hl h2 _).trans h2_cfg
          have h3_cv : h3.cur_vars = h.cur_vars := (deact_cv_hl h2 _).trans h2_cv
          refine head_wp_sub rfl rfl <| dv_ld_hp hm2 (dv_sub1_toNat hn_pos) hn_sub1_lt <|
            head_wp_sub rfl rfl <|
            dv_st_hdr rfl (by decide) h2.slice_heap_len (h2.set_heap_len_toBytes _) hm2
              fun m3a hm3a => dv_zext <| dv_st_ps hm3a hz32 hv_ps fun m3b hm3b => ?_
          let ps3b := ps.set v.toNat 0xFFFFFFFF#32
          let last__ := hp[h2.heap_len.toNat - 1]
          refine wp_join0 (fun m3 => Q () m3 ∨ ∃ hl hp3 ps3,
              hp3.length = hp.length ∧ ps3.length = ps.length ∧
              DeactMem p (h2.set_heap_len hl) h vals fl1 qp2 qn2 qs hp3 ps3 sc R m3)
            (fun _ m3 h3 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJd m3 h3))
            (fun Jhd hJhd => ?_)
          have hskip : wp Γ Q X (.jump Jhd ()) m3b :=
            head_wp_jump rfl rfl <| hJhd m3b <| Or.inr ⟨h2.heap_len - 1#64, hp, ps3b, rfl,
              by simp [ps3b], hm3b⟩
          refine head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => dv_zext <|
            dv_jnz_ult (fun hlast_bv => ?_) (fun _ => hskip)) (fun _ => hskip)
          have hlast_lt : last__.toNat < h.cur_vars.toNat :=
            Common.bv32_setWidth64_toNat last__ ▸ hlast_bv
          have hlast_ps : last__.toNat < ps3b.length := by
            simp only [ps3b, List.length_set]; exact Nat.lt_of_lt_of_le hlast_lt hps
          refine dv_zext <| dv_st_hp hm3b (Common.bv32_setWidth64_toNat _) hp_lt_hp
            fun m3c hm3c => dv_zext <| dv_st_ps hm3c (Common.bv32_setWidth64_toNat last__)
              hlast_ps fun m3d hm3d => ?_
          let hp_sw := hp.set ps[v.toNat].toNat last__
          let ps_sw := ps3b.set last__.toNat ps[v.toNat]
          have lhp_sw : hp_sw.length = hp.length := by simp [hp_sw]
          have lps_sw : ps_sw.length = ps.length := by simp [ps_sw, ps3b]
          have hP3 : P p h3 vals fl1 qp2 qn2 qs hp_sw ps_sw sc R :=
            hCompat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (deactCompat_mk u1 qsi qss qf ql _ lfl1 lqp2 lqn2 lhp_sw lps_sw) (hP hlt)
          refine head_wp_call rfl <| hUp p last__ h3 vals fl1 qp2 qn2 qs hp_sw ps_sw sc R m3d _ X
            hP3 (h3_cv ▸ hcv32) (h3_cv ▸ hlast_lt) (by rw [h3_cv, lhp_sw]; exact hhp)
            (by rw [h3_cv, lps_sw]; exact hps) (h3_cv ▸ hsc)
            ((congrFun (deactMem_eq_deactivateMem h3_cfg ..) m3d).mp hm3d) ?_
          intro hp4 ps4 m4 lhp4 lps4 hm4
          have hP4 : P p h3 vals fl1 qp2 qn2 qs hp4 ps4 sc R :=
            hCompat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (deactCompat_mk u1 qsi qss qf ql _ lfl1 lqp2 lqn2 (lhp4.trans lhp_sw)
                (lps4.trans lps_sw)) (hP hlt)
          exact head_wp_call rfl <| hDown p last__ h3 vals fl1 qp2 qn2 qs hp4 ps4 sc R m4 _ X
            hP4 (h3_cv ▸ hcv32) (h3_cv ▸ hlast_lt) (by rw [h3_cv, lhp4, lhp_sw]; exact hhp)
            (by rw [h3_cv, lps4, lps_sw]; exact hps) (h3_cv ▸ hsc) hm4
            (fun hp5 ps5 m5 lhp5 lps5 hm5 =>
              hQ u1 qsi qss qf ql _ fl1 qp2 qn2 hp5 ps5 m5 lfl1 lqp2 lqn2
                (lhp5.trans (lhp4.trans lhp_sw)) (lps5.trans (lps4.trans lps_sw)) hm5)
            (fun m5 hm5 => head_wp_jump rfl rfl <| hJhd m5 (Or.inl hm5))
      · intro Jv hJv
        refine wp_join0 (fun mq => DeactMem p h1 h vals fl1 qp qn qs hp ps sc R mq) ?_ ?_
        · intro _ mq hmq
          rw [Blocks.get_here]
          refine wp_join0 (fun mq2 => ∃ qsi qss,
              DeactMem p ((h1.set_q_search_idx qsi).set_q_search_stamp qss) h vals fl1 qp qn qs
                hp ps sc R mq2) ?_ ?_
          · intro _ mq2 ⟨qsi, qss, hmq2⟩
            let hs2 := (h1.set_q_search_idx qsi).set_q_search_stamp qss
            rw [Blocks.get_here]
            refine dv_zext <| dv_st_qp hmq2 hz32 hv_qp fun mq2a hmq2a =>
              dv_zext <| dv_st_qn hmq2a hz32 hv_qn fun mq2b hmq2b => ?_
            let qp_v := qp.set v.toNat 0xFFFFFFFF#32
            let qn_v := qn.set v.toNat 0xFFFFFFFF#32
            refine wp_join0 (fun mq3 => ∃ qf qn3, qn3.length = qn.length ∧
                DeactMem p (hs2.set_q_first qf) h vals fl1 qp_v qn3 qs hp ps sc R mq3) ?_ ?_
            · intro _ mq3 ⟨qf, qn3, lqn3, hmq3⟩
              let hs3 := hs2.set_q_first qf
              rw [Blocks.get_here]
              refine wp_join0 (fun mq4 => ∃ ql qp4, qp4.length = qp.length ∧
                  DeactMem p (hs3.set_q_last ql) h vals fl1 qp4 qn3 qs hp ps sc R mq4) ?_ ?_
              · intro _ mq4 ⟨ql, qp4, lqp4, hmq4⟩
                rw [Blocks.get_here]
                exact head_wp_jump rfl rfl <| hJv mq4 ⟨qsi, qss, qf, ql, qp4, qn3, lqp4, lqn3, hmq4⟩
              · intro J4 hJ4
                refine dv_zext <| dv_jnz_uge (fun _ => dv_zext <|
                  dv_st_hdr rfl (by decide) hs3.slice_q_last (hs3.set_q_last_toBytes _) hmq3
                    fun mq4 hmq4 => head_wp_jump rfl rfl <|
                      hJ4 mq4 ⟨_, qp_v, by simp [qp_v], hmq4⟩) (fun hnv_bv => ?_)
                have hnv_idx : qn[v.toNat].toNat < qp_v.length := by
                  simp only [qp_v, List.length_set]
                  exact Nat.lt_of_lt_of_le (Common.bv32_setWidth64_toNat _ ▸ hnv_bv) hqp
                exact dv_zext <| dv_st_qp hmq3 (Common.bv32_setWidth64_toNat _) hnv_idx
                  fun mq4 hmq4 => head_wp_jump rfl rfl <| hJ4 mq4
                    ⟨hs3.q_last, qp_v.set qn[v.toNat].toNat qp[v.toNat],
                      by rw [List.length_set, List.length_set],
                      by rw [deact_set_ql_self]; exact hmq4⟩
            · intro J3 hJ3
              refine dv_zext <| dv_jnz_uge (fun _ => dv_zext <|
                dv_st_hdr rfl (by decide) hs2.slice_q_first (hs2.set_q_first_toBytes _) hmq2b
                  fun mq3 hmq3 => head_wp_jump rfl rfl <|
                    hJ3 mq3 ⟨_, qn_v, by simp [qn_v], hmq3⟩) (fun hpv_bv => ?_)
              have hpv_idx : qp[v.toNat].toNat < qn_v.length := by
                simp only [qn_v, List.length_set]
                exact Nat.lt_of_lt_of_le (Common.bv32_setWidth64_toNat _ ▸ hpv_bv) hqn
              exact dv_zext <| dv_st_qn hmq2b (Common.bv32_setWidth64_toNat _) hpv_idx
                fun mq3 hmq3 => head_wp_jump rfl rfl <| hJ3 mq3
                  ⟨hs2.q_first, qn_v.set qp[v.toNat].toNat qn[v.toNat],
                    by rw [List.length_set, List.length_set],
                    by rw [deact_set_qf_self]; exact hmq3⟩
          · intro J2 hJ2
            refine dv_ld_hdr (by decide) h1.slice_q_search_idx hmq <| dv_zext <|
              head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl ?_ ?_
            · intro _
              refine wp_join_state1 (t := i32) (α := BitVec 32) id
                (fun _ mq2 => DeactMem p h1 h vals fl1 qp qn qs hp ps sc R mq2) ?_ ?_
              · intro _ srch mq2 hmq2
                rw [Blocks.get_here]
                refine wp_join0 (fun mq3 => ∃ qsi qss,
                    DeactMem p ((h1.set_q_search_idx qsi).set_q_search_stamp qss) h vals fl1 qp
                      qn qs hp ps sc R mq3)
                  (fun _ mq3 h3 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ2 mq3 h3))
                  (fun J2' hJ2' => dv_zext <| dv_jnz_uge ?_ ?_)
                · intro _
                  exact dv_st_hdr rfl (by decide) h1.slice_q_search_idx
                    (h1.set_q_search_idx_toBytes _) hmq2 fun mqa hmqa =>
                    dv_st_hdr rfl (by decide) (h1.set_q_search_idx _).slice_q_search_stamp
                      ((h1.set_q_search_idx _).set_q_search_stamp_toBytes _) hmqa fun mqb hmqb =>
                      head_wp_jump rfl rfl <| hJ2' mqb ⟨_, _, hmqb⟩
                · intro hsrch_bv
                  have hsrch_idx : srch.toNat < qs.length :=
                    Nat.lt_of_lt_of_le (Common.bv32_setWidth64_toNat srch ▸ hsrch_bv) hqs
                  exact dv_zext <| dv_st_hdr rfl (by decide) h1.slice_q_search_idx
                    (h1.set_q_search_idx_toBytes _) hmq2 fun mqa hmqa =>
                    dv_zext <| dv_ld_qs hmqa (Common.bv32_setWidth64_toNat srch) hsrch_idx <|
                    dv_zext <| dv_st_hdr rfl (by decide)
                      (h1.set_q_search_idx _).slice_q_search_stamp
                      ((h1.set_q_search_idx _).set_q_search_stamp_toBytes _) hmqa fun mqb hmqb =>
                      head_wp_jump rfl rfl <| hJ2' mqb ⟨_, _, hmqb⟩
              · intro Js hJs
                exact dv_zext <| dv_jnz_uge (fun _ => head_wp_jump rfl rfl (hJs _ mq hmq))
                  (fun _ => head_wp_jump rfl rfl (hJs _ mq hmq))
            · intro _
              exact head_wp_jump rfl rfl <| hJ2 mq ⟨h1.q_search_idx, h1.q_search_stamp,
                deact_set_q2_self h1 ▸ hmq⟩
        · intro Jq hJq
          have hgo : wp Γ Q X (.jump Jq ()) m1' := head_wp_jump rfl rfl (hJq m1' hm1')
          refine dv_zext <| dv_jnz_ult (fun _ => hgo) fun _ =>
            dv_zext <| dv_jnz_ult (fun _ => hgo) fun _ =>
            dv_ld_hdr (by decide) h1.slice_q_first hm1' <| dv_zext <|
            head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => hgo) fun _ =>
            dv_ld_hdr (by decide) h1.slice_q_last hm1' <| dv_zext <|
            head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => hgo) fun _ =>
            head_wp_jump rfl rfl <| hJv m1' ⟨h1.q_search_idx, h1.q_search_stamp, h1.q_first,
              h1.q_last, qp, qn, rfl, rfl, deact_set_q4_self h1 ▸ hm1'⟩
    · intro J1 hJ1
      have hkeep : wp Γ Q X (.jump J1 ()) m :=
        head_wp_jump rfl rfl <| hJ1 m ⟨h.unassigned, deact_set_unass_self h ▸ hm0⟩
      refine head_wp_jnz rfl (fun _ => dv_zext <| head_wp_sext rfl (by decide) <|
        head_wp_shl_imm (c := 1) rfl (by decide) <|
        dv_ld_vals hm0 (dv_shl1_v v) hv_vals <| head_wp_trunc rfl (by decide) <|
        head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
        head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ =>
          dv_ld_hdr (by decide) h.slice_unassigned hm0 <| dv_jnz_ugt0 (fun _ =>
            dv_ld_hdr (by decide) h.slice_unassigned hm0 <| head_wp_sub rfl rfl <|
            dv_st_hdr rfl (by decide) h.slice_unassigned (h.set_unassigned_toBytes _) hm0
              fun m1 hm1 => head_wp_jump rfl rfl <| hJ1 m1 ⟨_, hm1⟩) hkeep) (fun _ => hkeep))
        (fun _ => hkeep)

private theorem deactHeapCall_of_spec {fn : Sym} {Γ : Env}
    (hSpec : Γ.Has fn bubbleUpSpec) :
    DeactHeapCall fn Γ (fun _ _ _ _ _ _ _ _ _ _ _ => True) := by
  rintro p v h vals fl qp qn qs hp ps sc R m Q X _ hcv hv hhp hps hsc hm hk
  exact hSpec (p, v, ()) m Q X ⟨h, hp, ps, sc, (deactHeapFixed h vals fl qp qn qs ⋆ R),
    ⟨hcv, hhp, hps, hsc⟩,
    (congrFun (deactivateMem_eq_heap p h vals fl qp qn qs hp ps sc R) m).mp hm,
    fun hp' ps' m' lhp lps hm' => hk hp' ps' m' lhp lps
      ((congrFun (deactivateMem_eq_heap p h vals fl qp qn qs hp' ps' sc R) m').mpr hm')⟩

private theorem deactDownCall_of_spec {Γ : Env}
    (hSpec : Γ.Has "kissat_bubble_down" bubbleDownSpec) (Final : Mem 64 → Prop) :
    DeactDownCall Γ (fun _ _ _ _ _ _ _ _ _ _ _ => True) Final := by
  rintro p v h vals fl qp qn qs hp ps sc R m Q X _ hcv hv hhp hps hsc hm hk1 hk2
  exact hSpec (p, v, ()) m Q X ⟨h, hp, ps, sc, (deactHeapFixed h vals fl qp qn qs ⋆ R),
    ⟨hcv, hhp, hps, hsc⟩,
    (congrFun (deactivateMem_eq_heap p h vals fl qp qn qs hp ps sc R) m).mp hm,
    fun hp' ps' m' lhp lps hm' => hk2 m' (hk1 hp' ps' m' lhp lps
      ((congrFun (deactivateMem_eq_heap p h vals fl qp qn qs hp' ps' sc R) m').mpr hm'))⟩

/-- WP soundness proof for `kissat_deactivate_variable`. -/
public theorem kissat_deactivate_variable_wp (Γ : Env)
    (hUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hDown : Γ.Has "kissat_bubble_down" bubbleDownSpec) :
    ∀ a m Q X, kissatDeactivateVariableSpec a m Q X →
      Func.wp Γ kissat_deactivate_variable_body a m Q X := by
  rintro ⟨p, v, flag, ⟨⟩⟩ m Q X
    ⟨h, vals, fl, qp, qn, qs, hp, ps, sc, R,
      hcv32, hvals, hfl, hqp, hqn, hqs, hhp, hps, hsc, hm, hQ⟩
  exact kissat_deactivate_variable_wp_gen Γ _ (deactHeapCall_of_spec hUp)
    (deactDownCall_of_spec hDown (Q ())) (by intros; trivial)
    hcv32 hvals hfl hqp hqn hqs hhp hps hsc (fun _ => trivial) hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
