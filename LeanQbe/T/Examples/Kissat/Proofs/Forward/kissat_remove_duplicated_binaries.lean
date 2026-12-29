/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_remove_duplicated_binaries`
(`Proofs.Forward.kissat_remove_duplicated_binaries`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 0. Pure `Nat`, `BitVec`, `DedupMem` & Head-Step Micro-Kit -/

private theorem dd_lt29_lt64 {n : Nat} (h : n < 2 * 2 ^ 28) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem dd_4mv_lt64 {mv : Nat} (h : mv < 2 * 2 ^ 28) : 4 * mv < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem dd_2l1_lt_4mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem dd_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem dd_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := dd_add_toNat h
private theorem dd_add2_toNat {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2#64).toNat = a.toNat + 2 := dd_add_toNat h
private theorem dd_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]; rfl)
private theorem dd_addr1 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [show i8.bytes = 1 from rfl, Nat.one_mul, BitVec.toNat_ofNat, ← hn,
      Nat.mod_eq_of_lt idx.isLt])
private theorem dd_bv64_shl1 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem dd_bv64_shr1 (x : BitVec 64) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem dd_bv32_shr1 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem dd_shr1_shl1_64 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) :
    ((x >>> (1 : Nat)) <<< (1 : Nat)).toNat < n := by
  have h1 : (x >>> (1 : Nat)).toNat * 2 ≤ x.toNat := by
    rw [dd_bv64_shr1, Nat.mul_comm]; exact Nat.mul_div_le x.toNat 2
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) h1) hx
private theorem dd_shr1_shl1_32 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) :
    ((x >>> (1 : Nat)) <<< (1 : Nat)).toNat < n := by
  have h1 : (x >>> (1 : Nat)).toNat * 2 ≤ x.toNat := by
    rw [dd_bv32_shr1, Nat.mul_comm]; exact Nat.mul_div_le x.toNat 2
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) h1) hx
private theorem dd_qsub32 {offv q : BitVec 64} (hoff_q : offv.toNat ≤ q.toNat) :
    (q - offv).setWidth 32 = BitVec.ofNat 32 (q.toNat - offv.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hoff_q), BitVec.toNat_ofNat]

private def dedupDirectArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .lit_mark, .flags, .values]
private def dedupRestArrs : List ArrayFieldTag :=
  dedupBinsArrs.filter (· ∉ dedupDirectArrs)
private def dedupAssignRest : List ArrayFieldTag :=
  dedupBinsArrs.filter (· ∉ assignUnitArrs)

private theorem dedupDirectArrs_sub : dedupDirectArrs ⊆ dedupBinsArrs := by decide
private theorem dedupDirectArrs_nodup : dedupDirectArrs.Nodup := by decide

private theorem dedup_carve_direct (h : FullHdr) (vs : ArrVals) :
    ArrSet h dedupBinsArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.watch_stk vs.watch_stk ⋆
          (array (t := i8) h.lit_mark vs.lit_mark ⋆
            (array (t := i32) h.flags vs.flags ⋆
              (array (t := i8) h.values vs.values ⋆ ArrSet h dedupRestArrs vs))))) := by
  have hc := ArrSet.carve (h := h) (as := dedupBinsArrs) (vs := vs)
    dedupDirectArrs dedupDirectArrs_sub dedupBinsArrs_nodup dedupDirectArrs_nodup
  rw [hc]
  simp only [dedupDirectArrs, dedupRestArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    sep_assoc]

private theorem dedup_carve_assign (h : FullHdr) (vs : ArrVals) :
    ArrSet h dedupBinsArrs vs = (ArrSet h assignUnitArrs vs ⋆ ArrSet h dedupAssignRest vs) :=
  ArrSet.carve (h := h) (as := dedupBinsArrs) (vs := vs)
    assignUnitArrs assignUnitArrs_sub_dedupBins dedupBinsArrs_nodup assignUnitArrs_nodup

private theorem dedup_rest_congr_set {h h' : FullHdr} {vs vs' : ArrVals}
    (hcfg : h.CfgEq h') (hrest : ∀ a, a ∉ dedupDirectArrs → vs' a = vs a) :
    ArrSet h dedupRestArrs vs = ArrSet h' dedupRestArrs vs' := by
  rw [ArrSet.congr_hdr hcfg]
  refine ArrSet.congr_vals fun a ha => ?_
  have hnot : a ∉ dedupDirectArrs := by
    simpa only [dedupRestArrs, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2
  exact (hrest a hnot).symm

private theorem dedup_assign_rest_congr {h h' : FullHdr} {vs vs' : ArrVals}
    (hcfg : h.CfgEq h') (hrest : ∀ a, a ∉ assignUnitArrs → vs' a = vs a) :
    ArrSet h dedupAssignRest vs = ArrSet h' dedupAssignRest vs' := by
  rw [ArrSet.congr_hdr hcfg]
  refine ArrSet.congr_vals fun a ha => ?_
  have hnot : a ∉ assignUnitArrs := by
    simpa only [dedupAssignRest, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2
  exact (hrest a hnot).symm

private def DedupMem (hp : BitVec 64) (h0 h : FullHdr)
    (wvec wstk : List (BitVec 32)) (lm : List (BitVec 8))
    (fl : List (BitVec 32)) (vals : List (BitVec 8))
    (Rest : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h0.watch_vec wvec ⋆
    (array (t := i32) h0.watch_stk wstk ⋆ (array (t := i8) h0.lit_mark lm ⋆
      (array (t := i32) h0.flags fl ⋆ (array (t := i8) h0.values vals ⋆ Rest)))))) m

private theorem dedupMem_of_arrSet {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ ArrSet h dedupBinsArrs vs ⋆ R) m) :
    DedupMem hp h0 h vs.watch_vec vs.watch_stk vs.lit_mark vs.flags vs.values
      (ArrSet h dedupRestArrs vs ⋆ R) m := by
  rw [dedup_carve_direct h vs] at hm
  have hptrs : h.watch_vec = h0.watch_vec ∧ h.watch_stk = h0.watch_stk ∧
      h.lit_mark = h0.lit_mark ∧ h.flags = h0.flags ∧ h.values = h0.values :=
    ⟨congrArg FullHdrCfg.watch_vec hcfg, congrArg FullHdrCfg.watch_stk hcfg,
     congrArg FullHdrCfg.lit_mark hcfg, congrArg FullHdrCfg.flags hcfg,
     congrArg FullHdrCfg.values hcfg⟩
  rw [hptrs.1, hptrs.2.1, hptrs.2.2.1, hptrs.2.2.2.1, hptrs.2.2.2.2] at hm
  simpa only [DedupMem, sep_assoc] using hm

private theorem dedupMem_to_arrSet {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : DedupMem hp h0 h vs.watch_vec vs.watch_stk vs.lit_mark vs.flags vs.values
      (ArrSet h dedupRestArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h dedupBinsArrs vs ⋆ R) m := by
  have hptrs : h.watch_vec = h0.watch_vec ∧ h.watch_stk = h0.watch_stk ∧
      h.lit_mark = h0.lit_mark ∧ h.flags = h0.flags ∧ h.values = h0.values :=
    ⟨congrArg FullHdrCfg.watch_vec hcfg, congrArg FullHdrCfg.watch_stk hcfg,
     congrArg FullHdrCfg.lit_mark hcfg, congrArg FullHdrCfg.flags hcfg,
     congrArg FullHdrCfg.values hcfg⟩
  rw [dedup_carve_direct h vs, hptrs.1, hptrs.2.1, hptrs.2.2.1, hptrs.2.2.2.1, hptrs.2.2.2.2]
  simpa only [DedupMem, sep_assoc] using hm

private theorem dedupMem_pack_upd {hp nbP wu' : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {wvec' wstkC flP : List (BitVec 32)} {lmC : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq hL)
    (hm : DedupMem hp h0 ((hL.set_num_binary nbP).set_wusable wu') wvec' wstkC lmC flP vsL.values
      (ArrSet hL dedupRestArrs vsL ⋆ R) m) :
    let hU := (hL.set_num_binary nbP).set_wusable wu'
    let vsU := { vsL with watch_vec := wvec', watch_stk := wstkC, lit_mark := lmC, flags := flP }
    (Eq (hU.At hp) ⋆ ArrSet hU dedupBinsArrs vsU ⋆ R) m := by
  intro hU vsU
  have hrest : ArrSet hL dedupRestArrs vsL = ArrSet hU dedupRestArrs vsU :=
    dedup_rest_congr_set rfl fun a ha => by
      cases a <;> first | rfl | exact absurd (by decide) ha
  rw [hrest] at hm
  exact dedupMem_to_arrSet hcfg hm

private theorem dd_sep2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {h0 h : FullHdr}
  {wvec wstk : List (BitVec 32)} {lm : List (BitVec 8)} {fl : List (BitVec 32)}
  {vals : List (BitVec 8)} {Rest : Mem 64 → Prop} {m : Mem 64}

private theorem dd_ld_hdr {val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (array (t := i32) h0.watch_vec wvec ⋆
      (array (t := i32) h0.watch_stk wstk ⋆ (array (t := i8) h0.lit_mark lm ⋆
        (array (t := i32) h0.flags fl ⋆ (array (t := i8) h0.values vals ⋆ Rest)))))) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem dd_st_hdr {h1 : FullHdr} {v0 v : BitVec 64} {off : Nat}
    {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m)
    (hk : ∀ m', DedupMem hp h0 h1 wvec wstk lm fl vals Rest m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.var v) (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (array (t := i32) h0.watch_vec wvec ⋆
      (array (t := i32) h0.watch_stk wstk ⋆ (array (t := i8) h0.lit_mark lm ⋆
        (array (t := i32) h0.flags fl ⋆ (array (t := i8) h0.values vals ⋆ Rest)))))) m := hm
  rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  have hrep := bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))
  rw [hupd] at hrep; rw [← sep_assoc] at hm'
  change (bytes hp h1.toBytes ⋆ _) m'; rw [hrep]; exact hm'

private theorem dd_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk

private theorem dd_lshr1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x >>> (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.lshr i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_lshr_imm (va := x) rfl rfl hk

private theorem dd_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < wvec.length)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m) (hk : wp Γ Q X (k (wvec[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.watch_vec, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (dd_addr4 hn) hlt (dd_sep2 hm) hk

private theorem dd_st_wvec {idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < wvec.length)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m)
    (hk : ∀ m', DedupMem hp h0 h (wvec.set n v.val) wstk lm fl vals Rest m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.watch_vec, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (dd_addr4 hn) hlt (dd_sep2 hm)
      fun m' hm' => hk m' (dd_sep2 hm')

private theorem dd_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < wstk.length)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m) (hk : wp Γ Q X (k (wstk[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.watch_stk, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (dd_addr4 hn) hlt
      (by unfold DedupMem at hm; rw [← sep_assoc] at hm; exact dd_sep2 hm) hk

private theorem dd_st_wstk {idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < wstk.length)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m)
    (hk : ∀ m', DedupMem hp h0 h wvec (wstk.set n v.val) lm fl vals Rest m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.watch_stk, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (dd_addr4 hn) hlt
      (by unfold DedupMem at hm; rw [← sep_assoc] at hm; exact dd_sep2 hm)
      fun m' hm' => hk m' (by have h1 := dd_sep2 hm'; rw [sep_assoc] at h1; exact h1)

private theorem dd_ld_lm {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < lm.length)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m) (hk : wp Γ Q X (k (lm[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h0.lit_mark, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide) (dd_addr1 hn) hlt
    (by unfold DedupMem at hm; rw [← sep_assoc, ← sep_assoc] at hm; exact dd_sep2 hm) hk

private theorem dd_st_lm {idx : BitVec 64} {n : Nat} {v : Arg Val i8}
    {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < lm.length)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m)
    (hk : ∀ m', DedupMem hp h0 h wvec wstk (lm.set n v.val) fl vals Rest m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h0.lit_mark, .var idx, ())) fun p =>
      .store (t := i8) v (.var p.1) k) m :=
  head_wp_add rfl rfl <| wp_store_array (t := i8) (by decide) (dd_addr1 hn) hlt
    (by unfold DedupMem at hm; rw [← sep_assoc, ← sep_assoc] at hm; exact dd_sep2 hm)
    fun m' hm' => hk m' (by have h1 := dd_sep2 hm'; rw [sep_assoc, sep_assoc] at h1; exact h1)

private theorem dd_ld_fl {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < fl.length)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m) (hk : wp Γ Q X (k (fl[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.flags, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (dd_addr4 hn) hlt
      (by unfold DedupMem at hm; rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm; exact dd_sep2 hm)
      hk

private theorem dd_st_fl {idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < fl.length)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m)
    (hk : ∀ m', DedupMem hp h0 h wvec wstk lm (fl.set n v.val) vals Rest m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h0.flags, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (dd_addr4 hn) hlt
      (by unfold DedupMem at hm; rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm; exact dd_sep2 hm)
      fun m' hm' => hk m'
        (by have h1 := dd_sep2 hm'; rw [sep_assoc, sep_assoc, sep_assoc] at h1; exact h1)

private theorem dd_ld_vals {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < vals.length)
    (hm : DedupMem hp h0 h wvec wstk lm fl vals Rest m) (hk : wp Γ Q X (k (vals[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h0.values, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide) (dd_addr1 hn) hlt
    (by
      unfold DedupMem at hm
      rw [← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc] at hm
      exact dd_sep2 hm) hk

private theorem dd_jnz_ult {a b : Arg Val i64} {va vb : BitVec 64}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem dd_jnz_ugt {a b : Arg Val i64} {va vb : BitVec 64}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem dd_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem dd_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem dd_jnz_and_eq0 {w mask : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : (w &&& mask) = 0#32 → wp Γ Q X e₁ m) (hF : (w &&& mask) ≠ 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var w, .imm mask, ())) fun p =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p.1, .imm 0#32, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_and rfl rfl <| dd_jnz_eq rfl rfl hT hF

private theorem dd_jnz_and_ne0 {w mask : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : (w &&& mask) ≠ 0#32 → wp Γ Q X e₁ m) (hF : (w &&& mask) = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var w, .imm mask, ())) fun p =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p.1, .imm 0#32, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_and rfl rfl <| dd_jnz_ne rfl rfl hT hF

private theorem dd_lm_ne0_jnz {x : BitVec 8} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : x ≠ 0#8 → wp Γ Q X e₁ m) (hF : x = 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z =>
      .let_ (Op.mk (.zext 8 32) (.var x, ())) fun zx =>
      .let_ (Op.mk (.zext 8 32) (.var z.1, ())) fun zz =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var zx.1, .var zz.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    dd_jnz_ne rfl rfl
      (fun h => hT fun hx => h (by rw [hx]; rfl))
      (fun h => hF <| BitVec.eq_of_toNat_eq (by
        have h1 := congrArg BitVec.toNat h
        dsimp only [Arg.val] at h1
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))] at h1
        exact h1))

private theorem dd_vals_eq0_jnz {x : BitVec 8} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z =>
      .let_ (Op.mk (.sext 8 32) (.var x, ())) fun sx =>
      .let_ (Op.mk (.sext 8 32) (.var z.1, ())) fun sz =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var sx.1, .var sz.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

end HeadKit

/-! ## 1. Pure Watch-Slice, Literal-Mark & State-Transition Lemmas -/

private theorem denseWatchSliceOk_word_bin_lt {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ k < rem, ∀ w : BitVec 32, wstk[p + k]? = some w →
      (w &&& 0x80000000#32) ≠ 0#32 → (w &&& 0x7FFFFFFF#32).toNat < 2 * cv := by
  induction h with
  | empty => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | @bin p rem w0 hw0 _ _ hlt _ _ ih =>
    intro k hk w hw hwb
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hw
      exact Option.some.inj (hw.symm.trans hw0) ▸ hlt
    | succ k' =>
      rw [show p + (k' + 1) = (p + 1) + k' by rw [Nat.add_assoc, Nat.add_comm k' 1]] at hw
      exact ih k' (Nat.lt_of_succ_lt_succ hk) w hw hwb
  | @occ p rem w0 cr hw0 hw1 hnb _ hcr_lt _ _ ih =>
    intro k hk w hw hwb
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hw
      exact absurd (Option.some.inj (hw.symm.trans hw0) ▸ hnb) hwb
    | succ k' =>
      cases k' with
      | zero =>
        have hw_eq : w = cr := Option.some.inj (hw.symm.trans hw1)
        subst hw_eq
        have hbit : (w &&& 0x80000000#32) = 0#32 := by
          rw [← fwd_bv32_mask_7fffffff_eq hcr_lt, BitVec.and_assoc,
            show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide, BitVec.and_zero]
        exact absurd hbit hwb
      | succ k'' =>
        rw [show p + (k'' + 1 + 1) = (p + 2) + k'' by
          rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm k'' 2]] at hw
        exact ih k'' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)) w hw hwb

private def DedupLmInv (F_cur : List (List Nat)) (mv cv l off q : Nat)
    (wstkP : List (BitVec 32)) (lmP : List (BitVec 8)) : Prop :=
  ∀ x < 2 * mv, lmP[x]?.getD 0#8 ≠ 0#8 →
    x < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l, x]) ∧
    ∃ k, off ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
      wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x

private theorem dedupLmInv_pres_write {F_cur : List (List Nat)} {mv cv l off q q' : Nat}
    {wstkP wstkP' : List (BitVec 32)} {lmP : List (BitVec 8)}
    (hinv : DedupLmInv F_cur mv cv l off q wstkP lmP)
    (hq : q ≤ q') (hpre : ∀ k, off ≤ k → k < q → wstkP'[k]? = wstkP[k]?) :
    DedupLmInv F_cur mv cv l off q' wstkP' lmP := fun x hx hnz => by
  obtain ⟨hxcv, hent, k, hk1, hk2, w, hwk, hbin, hot⟩ := hinv x hx hnz
  exact ⟨hxcv, hent, k, hk1, Nat.lt_of_lt_of_le hk2 hq, w, (hpre k hk1 hk2).trans hwk, hbin, hot⟩

private theorem dedupLmInv_step_bin {F_cur : List (List Nat)} {mv cv l off q : Nat}
    {wstkP : List (BitVec 32)} {lmP : List (BitVec 8)} {w0 : BitVec 32}
    (hinv : DedupLmInv F_cur mv cv l off q wstkP lmP) (hws_lt : q < wstkP.length)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hoff_le : off ≤ q) :
    DedupLmInv F_cur mv cv l off (q + 1) (wstkP.set q w0)
      (lmP.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8) := fun x hx hnz => by
  by_cases hxe : x = (w0 &&& 0x7FFFFFFF#32).toNat
  · subst hxe
    exact ⟨hot_lt, hent, q, hoff_le, Nat.lt_succ_self q, w0, List.getElem?_set_self hws_lt,
      hbin, rfl⟩
  · rw [List.getElem?_set_ne (Ne.symm hxe)] at hnz
    obtain ⟨hxcv, hentx, k, hk1, hk2, w, hwk, hbinw, hotw⟩ := hinv x hx hnz
    exact ⟨hxcv, hentx, k, hk1, Nat.lt_succ_of_lt hk2, w,
      (List.getElem?_set_ne (Nat.ne_of_gt hk2)).trans hwk, hbinw, hotw⟩

private theorem dedup_denseWatchesInv_shrink {F_cur : List (List Nat)} {cv al wlen l q : Nat}
    {ar wvec wstk0 wstkC : List (BitVec 32)}
    (hw : DenseWatchesInv F_cur cv al wlen ar wvec wstk0)
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hoff_le : watchOff wvec l ≤ q) (hq_le : q ≤ watchOff wvec l + watchSize wvec l)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstkC[idx]? = wstk0[idx]?)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstkC l (watchOff wvec l) (q - watchOff wvec l)) :
    let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - watchOff wvec l))
    DenseWatchesInv F_cur cv al wlen ar wvec' wstkC := by
  intro wvec'
  have hnsz_le : q - watchOff wvec l ≤ watchSize wvec l :=
    Nat.sub_le_of_le_add (Nat.add_comm (watchOff wvec l) _ ▸ hq_le)
  have hq32 : q - watchOff wvec l < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hnsz_le (wvec[2 * l + 1]?.getD 0#32).isLt
  have hlay' : WatchStackLayout cv wlen wvec' wstkC :=
    watchStackLayout_shrink_slice hw.layout hl h2l1 hnsz_le hq32 hout
      (fun k hk => denseWatchSliceOk_ne_sentinel hslice k hk)
  refine ⟨hlay', fun j hj => ?_⟩
  have hne_even : ∀ a b : Nat, 2 * a + 1 ≠ 2 * b := fun a b h => by
    have h1 : (2 * a + 1) % 2 = 1 := by rw [Nat.mul_add_mod]
    have h2 : (2 * b) % 2 = 0 := Nat.mul_mod_right 2 b
    exact absurd (h1.symm.trans ((congrArg (· % 2) h).trans h2)) (by decide)
  by_cases hjl : j = l
  · subst hjl
    have hoff' : watchOff wvec' j = watchOff wvec j := by
      unfold watchOff; dsimp only [wvec']; rw [List.getElem?_set_ne (hne_even j j)]
    have hsz' : watchSize wvec' j = q - watchOff wvec j := by
      unfold watchSize; dsimp only [wvec']
      rw [List.getElem?_set_self h2l1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq32]
    rw [hoff', hsz']; exact hslice
  · have hoff' : watchOff wvec' j = watchOff wvec j := by
      unfold watchOff; dsimp only [wvec']; rw [List.getElem?_set_ne (hne_even l j)]
    have hsz' : watchSize wvec' j = watchSize wvec j := by
      unfold watchSize; dsimp only [wvec']
      rw [List.getElem?_set_ne fun h =>
        hjl (Nat.eq_of_mul_eq_mul_left (by decide) (Nat.succ.inj h)).symm]
    rw [hoff', hsz']
    refine denseWatchSliceOk_relocate (fun k hk => hout (watchOff wvec j + k) ?_) (hw.slices j hj)
    by_cases hszl : watchSize wvec l = 0
    · rw [hszl, Nat.add_zero]; exact Nat.lt_or_ge (watchOff wvec j + k) (watchOff wvec l)
    · rcases hw.layout.disjoint j l hj hl hjl (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
        (Nat.pos_of_ne_zero hszl) with h1 | h2
      · exact Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h1)
      · exact Or.inr (Nat.le_trans h2 (Nat.le_add_right _ _))

private theorem dedup_after_shrink_state {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {l : Nat} (q_nat : Nat)
    {nbP wu' : BitVec 64} {flP wvec' wstkC : List (BitVec 32)} {lmC : List (BitVec 8)}
    (hfr : ForwardDenseFrame h0 hL) (hwl_eq : hL.wlen = h0.wlen)
    (har_eq : vsL.arena = vs0.arena)
    (hb : DenseHdrBounds hL) (hlen : ArrLensOk hL dedupBinsArrs vsL)
    (hw : CoreWitnessInv F0 F_cur hL vsL) (hdm0 : h0.dense_mode ≠ 0#64)
    (hl : l < 2 * hL.cur_vars.toNat) (h2l1 : 2 * l + 1 < vsL.watch_vec.length)
    (hq_eq : wvec' = vsL.watch_vec.set (2 * l + 1)
      (BitVec.ofNat 32 (q_nat - watchOff vsL.watch_vec l)))
    (hoff_q : watchOff vsL.watch_vec l ≤ q_nat)
    (hq_end : q_nat ≤ watchOff vsL.watch_vec l + watchSize vsL.watch_vec l)
    (hfl_len : flP.length = hL.max_vars.toNat) (hlm_len : lmC.length = 2 * hL.max_vars.toNat)
    (hws_len : wstkC.length = hL.wcap.toNat)
    (hout : ∀ idx, idx < watchOff vsL.watch_vec l ∨
      watchOff vsL.watch_vec l + watchSize vsL.watch_vec l ≤ idx →
      wstkC[idx]? = vsL.watch_stk[idx]?)
    (hslice : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkC l
      (watchOff vsL.watch_vec l) (q_nat - watchOff vsL.watch_vec l)) :
    let hU := (hL.set_num_binary nbP).set_wusable wu'
    let vsU := { vsL with watch_vec := wvec', watch_stk := wstkC, lit_mark := lmC, flags := flP }
    ForwardDenseFrame h0 hU ∧ hU.wlen = h0.wlen ∧ vsU.arena = vs0.arena ∧
    DenseHdrBounds hU ∧ ArrLensOk hU dedupBinsArrs vsU ∧ CoreWitnessInv F0 F_cur hU vsU := by
  intro hU vsU
  have hdmL : hL.dense_mode ≠ 0#64 := hfr.dense_mode.symm ▸ hdm0
  have hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
      vsL.arena vsL.watch_vec vsL.watch_stk := by
    have hmw := hw.watches; simp only [ModeWatchesInv, hdmL, ↓reduceIte] at hmw; exact hmw
  have hmwU : ModeWatchesInv F_cur hU.cur_vars.toNat hU.arena_len.toNat hU.wlen.toNat
      hU.dense_mode vsU.arena vsU.watch_vec vsU.watch_stk := by
    have hdmU : hU.dense_mode ≠ 0#64 := hdmL
    simp only [ModeWatchesInv, hdmU, ↓reduceIte]
    dsimp only [hU, vsU]; rw [hq_eq]
    exact dedup_denseWatchesInv_shrink hdwL hl h2l1 hoff_q hq_end hout hslice
  have hfrU : ForwardDenseFrame h0 hU :=
    hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hfr.cur_level_zero⟩
  have hbU : DenseHdrBounds hU :=
    denseHdrBounds_set_wusable (denseHdrBounds_set_num_binary hb nbP) wu'
  have hlenU : ArrLensOk hU dedupBinsArrs vsU := fun a ha => by
    cases a with
    | watch_vec =>
      have hwv : vsL.watch_vec.length = 4 * hL.max_vars.toNat := hlen .watch_vec (by decide)
      change wvec'.length = 4 * hL.max_vars.toNat; rw [hq_eq, List.length_set]; exact hwv
    | watch_stk => exact hws_len
    | lit_mark => exact hlm_len
    | flags => exact hfl_len
    | _ => exact hlen _ ha
  have hwU : CoreWitnessInv F0 F_cur hU vsU :=
    coreWitnessInv_update_arena_watches_lvl0 hw hfr.cur_level_zero rfl hfr.cur_level_zero rfl
      hw.inconsistent_sound rfl rfl rfl rfl rfl rfl hw.arena hmwU
  exact ⟨hfrU, hwl_eq, har_eq, hbU, hlenU, hwU⟩

private theorem dedup_after_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hU : FullHdr} {vs0 vsU vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {lit : BitVec 32} {ok : Bool}
    (hfrU : ForwardDenseFrame h0 hU) (hwlU : hU.wlen = h0.wlen)
    (harU : vsU.arena = vs0.arena) (hbU : DenseHdrBounds hU)
    (hlenU : ArrLensOk hU dedupBinsArrs vsU) (hwU : CoreWitnessInv F0 F_cur hU vsU)
    (hlmU : LitMarksClear hU.max_vars.toNat vsU.lit_mark)
    (hpost : AssignUnitPost F0 F_cur hU
      (assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vsU vs' lit ok) :
    let h' := assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
    ForwardDenseFrame h0 h' ∧ h'.wlen = h0.wlen ∧ vs'.arena = vs0.arena ∧
    DenseHdrBounds h' ∧ ArrLensOk h' dedupBinsArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ LitMarksClear h'.max_vars.toNat vs'.lit_mark := by
  intro h'
  have hfrStep : ForwardDenseFrame hU h' :=
    forwardDenseFrame_of_assignUnitHdr _ _ _ _ _ _ _ _ _ _ _ _ _ hpost.cur_level_zero
  have hcv' : h'.cur_vars = hU.cur_vars := hfrStep.hdr.cur_vars
  have hal' : h'.arena_len = hU.arena_len := hfrStep.arena_len
  have hdm' : h'.dense_mode = hU.dense_mode := hfrStep.dense_mode
  have hmv' : h'.max_vars = hU.max_vars := congrArg FullHdrCfg.max_vars hfrStep.hdr.cfg
  have har' : vs'.arena = vsU.arena := hpost.unowned_eq .arena (by decide)
  have hwv' : vs'.watch_vec = vsU.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws' : vs'.watch_stk = vsU.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have hlm' : vs'.lit_mark = vsU.lit_mark := hpost.unowned_eq .lit_mark (by decide)
  have hb' : DenseHdrBounds h' :=
    ⟨hbU.max_vars_lt, hbU.arena_cap_lt, hbU.wcap_lt, hbU.cur_vars_le, hbU.arena_len_le,
     hbU.wlen_le, hpost.ok_post.trail_end_le, hpost.ok_post.propagated_le⟩
  have hlen' : ArrLensOk h' dedupBinsArrs vs' := fun a ha => by
    by_cases hmem : a ∈ assignUnitArrs
    · exact hpost.ok_post.arr_lens a hmem
    · have heq := hpost.unowned_eq a hmem
      have hexp : expectedArrLen h' a = expectedArrLen hU a := by cases a <;> rfl
      rw [hexp, ← hlenU a ha]
      cases a <;> simpa only [arrset_simp] using congrArg List.length heq
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok_post.trail_ok hpost.cur_level_zero
      (by rw [hcv', hal', har']; exact hwU.arena)
      (by rw [hcv', hal', hdm', har', hwv', hws']; exact hwU.watches)
      (by rw [hal', har']; exact hwU.srch_ok)
  exact ⟨hfrU.trans hfrStep, hwlU, har'.trans harU, hb', hlen', hw',
    by rw [hmv', hlm']; exact hlmU⟩

private theorem dedup_clear_step {mv q c : Nat}
    {wstkP : List (BitVec 32)} {lmC : List (BitVec 8)} (hws_lt : c < wstkP.length)
    (hrem : ∀ x < 2 * mv, lmC[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, c ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x)
    (hot_lt : (wstkP[c]'hws_lt &&& 0x7FFFFFFF#32).toNat < lmC.length) :
    ∀ x < 2 * mv,
      (lmC.set (wstkP[c]'hws_lt &&& 0x7FFFFFFF#32).toNat 0#8)[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, c + 1 ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x := by
  intro x hx hnz
  by_cases hxe : x = (wstkP[c]'hws_lt &&& 0x7FFFFFFF#32).toNat
  · subst hxe; rw [List.getElem?_set_self hot_lt, Option.getD_some] at hnz; exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hxe)] at hnz
    obtain ⟨k, hk1, hk2, w, hwk, hbinw, hotw⟩ := hrem x hx hnz
    have hne : c ≠ k := fun hck => by
      subst hck; rw [List.getElem?_eq_getElem hws_lt] at hwk
      exact hxe ((Option.some.inj hwk ▸ hotw).symm)
    exact ⟨k, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk1 hne), hk2, w, hwk, hbinw, hotw⟩

private theorem dedup_clear_skip {mv q c : Nat}
    {wstkP : List (BitVec 32)} {lmC : List (BitVec 8)} (hws_lt : c < wstkP.length)
    (hrem : ∀ x < 2 * mv, lmC[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, c ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x)
    (hnb : (wstkP[c]'hws_lt &&& 0x80000000#32) = 0#32) :
    ∀ x < 2 * mv, lmC[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, c + 1 ≤ k ∧ k < q ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x := by
  intro x hx hnz
  obtain ⟨k, hk1, hk2, w, hwk, hbinw, hotw⟩ := hrem x hx hnz
  have hne : c ≠ k := fun hck => by
    subst hck; rw [List.getElem?_eq_getElem hws_lt] at hwk
    exact hbinw (Option.some.inj hwk ▸ hnb)
  exact ⟨k, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk1 hne), hk2, w, hwk, hbinw, hotw⟩

private theorem dedup_set2_occ {F_cur : List (List Nat)} {cv al off q : Nat}
    {ar wstkP : List (BitVec 32)} {l : Nat} {w0 w1 : BitVec 32}
    (hpre : DenseWatchSliceOk F_cur cv al ar wstkP l off (q - off))
    (hoff_le : off ≤ q) (hq1_lt : q + 1 < wstkP.length)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) (hsz3 : 3 ≤ w0.toNat)
    (hcr_lt : w1.toNat < 0x80000000) (href : w1.toNat ∈ arenaClauseRefs ar al) :
    DenseWatchSliceOk F_cur cv al ar ((wstkP.set q w0).set (q + 1) w1) l off (q + 2 - off) := by
  have hcpy : ∀ k < q - off,
      ((wstkP.set q w0).set (q + 1) w1)[off + k]? = wstkP[off + k]? := fun k hk => by
    have hlt : off + k < q := Nat.lt_sub_iff_add_lt'.mp hk
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hlt)),
      List.getElem?_set_ne (Nat.ne_of_gt hlt)]
  have hw0 : ((wstkP.set q w0).set (q + 1) w1)[off + (q - off)]? = some w0 := by
    rw [Nat.add_sub_of_le hoff_le, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self q)),
      List.getElem?_set_self (Nat.lt_of_succ_lt hq1_lt)]
  have hw1 : ((wstkP.set q w0).set (q + 1) w1)[off + (q - off) + 1]? = some w1 := by
    rw [Nat.add_sub_of_le hoff_le, List.getElem?_set_self (List.length_set.symm ▸ hq1_lt)]
  rw [Nat.sub_add_comm hoff_le]
  exact denseWatchSliceOk_append_occ hcpy hpre hw0 hw1 hnb hsz3 hcr_lt href

private theorem dedup_set1_bin {F_cur : List (List Nat)} {cv al off q : Nat}
    {ar wstkP : List (BitVec 32)} {l : Nat} {w0 : BitVec 32}
    (hpre : DenseWatchSliceOk F_cur cv al ar wstkP l off (q - off))
    (hoff_le : off ≤ q) (hq_lt : q < wstkP.length)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    DenseWatchSliceOk F_cur cv al ar (wstkP.set q w0) l off (q + 1 - off) := by
  have hcpy : ∀ k < q - off, (wstkP.set q w0)[off + k]? = wstkP[off + k]? := fun k hk =>
    List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_sub_iff_add_lt'.mp hk))
  have hw0 : (wstkP.set q w0)[off + (q - off)]? = some w0 := by
    rw [Nat.add_sub_of_le hoff_le, List.getElem?_set_self hq_lt]
  rw [Nat.sub_add_comm hoff_le]
  exact denseWatchSliceOk_append_bin hcpy hpre hw0 hbin hne hot_lt hent

private def DedupOuterInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (l : BitVec 64) (hL : FullHdr) (vsL : ArrVals) (mL : Mem 64) : Prop :=
  l.toNat ≤ 2 * h0.cur_vars.toNat ∧
  ForwardDenseFrame h0 hL ∧ hL.wlen = h0.wlen ∧ vsL.arena = vs0.arena ∧
  DenseHdrBounds hL ∧ ArrLensOk hL dedupBinsArrs vsL ∧
  CoreWitnessInv F0 F_cur hL vsL ∧ LitMarksClear hL.max_vars.toNat vsL.lit_mark ∧
  DedupMem hp h0 hL vsL.watch_vec vsL.watch_stk vsL.lit_mark vsL.flags vsL.values
    (ArrSet hL dedupRestArrs vsL ⋆ R) mL

private def DedupPInv (F_cur : List (List Nat)) (hp : BitVec 64) (h0 hL : FullHdr)
    (vsL : ArrVals) (R : Mem 64 → Prop) (l offv endv : BitVec 64)
    (p q : BitVec 64) (ul : Bool) (nbP : BitVec 64)
    (wstkP : List (BitVec 32)) (lmP : List (BitVec 8)) (flP : List (BitVec 32))
    (mP : Mem 64) : Prop :=
  offv.toNat ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧ p.toNat ≤ endv.toNat ∧
  wstkP.length = h0.wcap.toNat ∧ lmP.length = 2 * h0.max_vars.toNat ∧
  flP.length = h0.max_vars.toNat ∧
  (∀ idx, idx < offv.toNat ∨ q.toNat ≤ idx → wstkP[idx]? = vsL.watch_stk[idx]?) ∧
  DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
    wstkP l.toNat offv.toNat (q.toNat - offv.toNat) ∧
  DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
    vsL.watch_stk l.toNat p.toNat (endv.toNat - p.toNat) ∧
  DedupLmInv F_cur h0.max_vars.toNat hL.cur_vars.toNat l.toNat offv.toNat q.toNat wstkP lmP ∧
  (ul = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat])) ∧
  DedupMem hp h0 (hL.set_num_binary nbP) vsL.watch_vec wstkP lmP flP vsL.values
    (ArrSet hL dedupRestArrs vsL ⋆ R) mP

private theorem dedup_mk_assign_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hU : FullHdr} {vsU : ArrVals} (hb : DenseHdrBounds hU)
    (hlen : ArrLensOk hU dedupBinsArrs vsU) (hw : CoreWitnessInv F0 F_cur hU vsU) :
    AssignUnitOk F0 F_cur hU vsU :=
  ⟨hb.max_vars_lt, hb.cur_vars_le, hb.trail_end_le, hb.propagated_le, hU.cur_level.isLt,
   fun a ha => hlen a (assignUnitArrs_sub_dedupBins ha), coreWitnessInv_to_clauseTrailOk hw⟩

/-! ## 2. Factored Inner Loop & Phase WP Lemmas -/

private theorem dd_clear_lm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F_cur : List (List Nat)} {hp offv q : BitVec 64} {h0 hD : FullHdr}
    {wvec wstkP flP : List (BitVec 32)} {lmP : List (BitVec 8)} {vals : List (BitVec 8)}
    {Rest : Mem 64 → Prop} {cv al l : Nat} {ar : List (BitVec 32)} {mP : Mem 64}
    {cont : Expr Val Cont [.bool]}
    (hcv_le : cv ≤ h0.max_vars.toNat) (hoff_q : offv.toNat ≤ q.toNat)
    (hq_ws : q.toNat ≤ wstkP.length) (hws_lt : wstkP.length < 2 * 2 ^ 28)
    (hlmP : lmP.length = 2 * h0.max_vars.toNat)
    (hprefP : DenseWatchSliceOk F_cur cv al ar wstkP l offv.toNat (q.toNat - offv.toNat))
    (hrem0 : ∀ x < 2 * h0.max_vars.toNat, lmP[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, offv.toNat ≤ k ∧ k < q.toNat ∧ ∃ w : BitVec 32,
        wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x)
    (hmP : DedupMem hp h0 hD wvec wstkP lmP flP vals Rest mP)
    (hCont : ∀ (lmC : List (BitVec 8)) (mC : Mem 64),
      lmC.length = 2 * h0.max_vars.toNat → LitMarksClear h0.max_vars.toNat lmC →
      DedupMem hp h0 hD wvec wstkP lmC flP vals Rest mC → wp Γ Q X cont mC) :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .var q, ())) fun c =>
      .jnz (.var c.1)
        (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            .let_ (Op.mk (.add i64) (.var p.1, .imm 1#64, ())) fun p1 =>
            .jump Js.1 (.var p1.1, ())) Blocks.nil) fun Js2 =>
          .let_ (Op.mk (.mul i64) (.var p.1, .imm 4#64, ())) fun o =>
          .let_ (Op.mk (.add i64) (.var h0.watch_stk, .var o.1, ())) fun a =>
          .load i32 (.var a.1) fun ld =>
          .let_ (Op.mk (.and i32) (.var ld, .imm 0x80000000#32, ())) fun flg =>
          .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var flg.1, .imm 0#32, ())) fun cb =>
          .jnz (.var cb.1)
            (.let_ (Op.mk (.mul i64) (.var p.1, .imm 4#64, ())) fun o2 =>
             .let_ (Op.mk (.add i64) (.var h0.watch_stk, .var o2.1, ())) fun a2 =>
             .load i32 (.var a2.1) fun ld2 =>
             .let_ (Op.mk (.and i32) (.var ld2, .imm 0x7FFFFFFF#32, ())) fun ot =>
             .let_ (Op.mk (.zext 32 64) (.var ot.1, ())) fun oz =>
             .let_ (Op.mk (.add i64) (.var h0.lit_mark, .var oz.1, ())) fun al =>
             .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z =>
             .store (t := i8) (.var z.1) (.var al.1) (.jump Js2.1 ()))
            (.jump Js2.1 ()))
        cont) Blocks.nil) fun Js => .jump Js.1 (.var offv, ())) mP := by
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 8)) (fun s => s.1)
    (fun s => q.toNat - s.1.toNat)
    (fun s mC => offv.toNat ≤ s.1.toNat ∧ s.1.toNat ≤ q.toNat ∧
      s.2.length = 2 * h0.max_vars.toNat ∧
      (∀ x < 2 * h0.max_vars.toNat, s.2[x]?.getD 0#8 ≠ 0#8 →
        ∃ k, s.1.toNat ≤ k ∧ k < q.toNat ∧ ∃ w : BitVec 32,
          wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x) ∧
      DedupMem hp h0 hD wvec wstkP s.2 flP vals Rest mC)
    (fun _ hC => head_wp_jump rfl rfl <|
      hC (offv, lmP) mP ⟨Nat.le_refl _, hoff_q, hlmP, hrem0, hmP⟩)
    ?_
  rintro _ ⟨c, lmC⟩ mC ⟨hoff_c, hc_le, hlmC, hremC, hmC⟩ ih
  rw [Blocks.get_here]; dsimp only at hoff_c hc_le hlmC hremC hmC ⊢
  refine dd_jnz_ult rfl rfl (fun hc_lt => ?_) (fun hc_ge => ?_)
  · have hc_ws : c.toNat < wstkP.length := Nat.lt_of_lt_of_le hc_lt hq_ws
    have hc1_n : (c + 1#64).toNat = c.toNat + 1 :=
      dd_add1_toNat (dd_lt29_lt64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hc_ws) hws_lt))
    refine wp_join_state0 (α := List (BitVec 8))
      (fun lm' m' => lm'.length = 2 * h0.max_vars.toNat ∧
        (∀ x < 2 * h0.max_vars.toNat, lm'[x]?.getD 0#8 ≠ 0#8 →
          ∃ k, c.toNat + 1 ≤ k ∧ k < q.toNat ∧ ∃ w : BitVec 32,
            wstkP[k]? = some w ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = x) ∧
        DedupMem hp h0 hD wvec wstkP lm' flP vals Rest m')
      (fun _ lm' m' ⟨hlm', hrem', hm'⟩ => by
        rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih (c + 1#64, lm') m'
          (hc1_n ▸ Nat.sub_lt_sub_left hc_lt (Nat.lt_succ_self _))
          ⟨hc1_n ▸ Nat.le_succ_of_le hoff_c, hc1_n ▸ Nat.succ_le_of_lt hc_lt, hlm',
            hc1_n ▸ hrem', hm'⟩) ?_
    intro _ hJ
    refine dd_ld_wstk rfl hc_ws hmC <| dd_jnz_and_ne0 (fun hbin_c => ?_) (fun hnb_c =>
      head_wp_jump rfl rfl <| hJ lmC mC ⟨hlmC, dedup_clear_skip hc_ws hremC hnb_c, hmC⟩)
    have hot_cv : (wstkP[c.toNat]'hc_ws &&& 0x7FFFFFFF#32).toNat < 2 * cv :=
      denseWatchSliceOk_word_bin_lt hprefP (c.toNat - offv.toNat)
        (Nat.sub_lt_sub_right hoff_c hc_lt) (wstkP[c.toNat]'hc_ws)
        (by rw [Nat.add_sub_of_le hoff_c, List.getElem?_eq_getElem hc_ws]) hbin_c
    have hot_lm : (wstkP[c.toNat]'hc_ws &&& 0x7FFFFFFF#32).toNat < lmC.length :=
      hlmC.symm ▸ Nat.lt_of_lt_of_le hot_cv (Nat.mul_le_mul_left 2 hcv_le)
    refine dd_ld_wstk rfl hc_ws hmC <| head_wp_and rfl rfl <| head_wp_zext rfl (by decide) <|
      head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) ?_
    refine wp_store_array (t := i8) (by decide)
      (dd_addr1 (Common.bv32_setWidth64_toNat _)) hot_lm
      (by unfold DedupMem at hmC; rw [← sep_assoc, ← sep_assoc] at hmC; exact dd_sep2 hmC)
      fun m' hm' => head_wp_jump rfl rfl <| hJ _ m'
        ⟨List.length_set.trans hlmC, dedup_clear_step hc_ws hremC hot_lm,
          by have h1 := dd_sep2 hm'; rw [sep_assoc, sep_assoc] at h1; exact h1⟩
  · have hc_eq : c.toNat = q.toNat := Nat.le_antisymm hc_le hc_ge
    have hlm_clear : LitMarksClear h0.max_vars.toNat lmC := fun x hx =>
      Classical.byContradiction fun hnz => by
        obtain ⟨k, hk1, hk2, _⟩ := hremC x hx hnz
        exact Nat.not_lt_of_ge (hc_eq ▸ hk1) hk2
    exact hCont lmC mC hlmC hlm_clear hmC

private theorem dd_fill_sent_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp offv q endv : BitVec 64} {h0 hD : FullHdr}
    {wvec wstk0 wstkP flP : List (BitVec 32)} {lmC vals : List (BitVec 8)}
    {Rest : Mem 64 → Prop} {mC : Mem 64} {cont : Expr Val Cont [.bool]}
    (hoff_q : offv.toNat ≤ q.toNat) (hq_end : q.toNat ≤ endv.toNat)
    (hend_ws : endv.toNat ≤ wstkP.length) (hws_lt : wstkP.length < 2 * 2 ^ 28)
    (hout0 : ∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wstkP[idx]? = wstk0[idx]?)
    (hmC : DedupMem hp h0 hD wvec wstkP lmC flP vals Rest mC)
    (hCont : ∀ (wstkC : List (BitVec 32)) (mC2 : Mem 64),
      wstkC.length = wstkP.length →
      (∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wstkC[idx]? = wstk0[idx]?) →
      (∀ idx, offv.toNat ≤ idx → idx < q.toNat → wstkC[idx]? = wstkP[idx]?) →
      DedupMem hp h0 hD wvec wstkC lmC flP vals Rest mC2 → wp Γ Q X cont mC2) :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .var endv, ())) fun c =>
      .jnz (.var c.1)
        (.let_ (Op.mk (.mul i64) (.var p.1, .imm 4#64, ())) fun o =>
         .let_ (Op.mk (.add i64) (.var h0.watch_stk, .var o.1, ())) fun a =>
         .store (t := i32) (.imm 0xFFFFFFFF#32) (.var a.1)
           (.let_ (Op.mk (.add i64) (.var p.1, .imm 1#64, ())) fun p1 =>
            .jump Js.1 (.var p1.1, ())))
        cont) Blocks.nil) fun Js => .jump Js.1 (.var q, ())) mC := by
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => endv.toNat - s.1.toNat)
    (fun s mC2 => q.toNat ≤ s.1.toNat ∧ s.1.toNat ≤ endv.toNat ∧ s.2.length = wstkP.length ∧
      (∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → s.2[idx]? = wstk0[idx]?) ∧
      (∀ idx, offv.toNat ≤ idx → idx < q.toNat → s.2[idx]? = wstkP[idx]?) ∧
      DedupMem hp h0 hD wvec s.2 lmC flP vals Rest mC2)
    (fun _ hC => head_wp_jump rfl rfl <|
      hC (q, wstkP) mC ⟨Nat.le_refl _, hq_end, rfl, hout0, fun _ _ _ => rfl, hmC⟩) ?_
  rintro _ ⟨c2, wstkC⟩ mC2 ⟨hq_c2, hc2_le, hwsC, houtC, hprefC, hmC2⟩ ih
  rw [Blocks.get_here]; dsimp only at hq_c2 hc2_le hwsC houtC hprefC hmC2 ⊢
  refine dd_jnz_ult rfl rfl (fun hc2_lt => ?_) (fun _ => hCont wstkC mC2 hwsC houtC hprefC hmC2)
  have hc2_ws : c2.toNat < wstkC.length := hwsC.symm ▸ Nat.lt_of_lt_of_le hc2_lt hend_ws
  have hc2_1 : (c2 + 1#64).toNat = c2.toNat + 1 :=
    dd_add1_toNat (dd_lt29_lt64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hwsC ▸ hc2_ws)) hws_lt))
  refine dd_st_wstk (v := .imm 0xFFFFFFFF#32) rfl hc2_ws hmC2 fun m' hm' =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih (c2 + 1#64, wstkC.set c2.toNat 0xFFFFFFFF#32)
      m' (hc2_1 ▸ Nat.sub_lt_sub_left hc2_lt (Nat.lt_succ_self _))
      ⟨hc2_1 ▸ Nat.le_succ_of_le hq_c2, hc2_1 ▸ Nat.succ_le_of_lt hc2_lt,
        List.length_set.trans hwsC,
        fun idx hidx => by
          have hne : c2.toNat ≠ idx := hidx.elim
            (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_trans hoff_q hq_c2)))
            (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le hc2_lt h2))
          rw [List.getElem?_set_ne hne]; exact houtC idx hidx,
        fun idx h1 h2 => by
          rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 hq_c2))]
          exact hprefC idx h1 h2, hm'⟩

private theorem dd_assign_step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAssign : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp l : BitVec 64} {h0 hU : FullHdr}
    {vs0 vsU : ArrVals} {R : Mem 64 → Prop} {mU : Mem 64} {ul : Bool} {J : Cont []}
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hl1_n : (l + 1#64).toNat = l.toNat + 1)
    (hl_ltU : l.toNat < 2 * hU.cur_vars.toNat)
    (hstU : ForwardDenseFrame h0 hU ∧ hU.wlen = h0.wlen ∧ vsU.arena = vs0.arena ∧
      DenseHdrBounds hU ∧ ArrLensOk hU dedupBinsArrs vsU ∧ CoreWitnessInv F0 F_cur hU vsU)
    (hlmU : LitMarksClear hU.max_vars.toNat vsU.lit_mark)
    (hulP : ul = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]))
    (hmU_pack : (Eq (hU.At hp) ⋆ ArrSet hU dedupBinsArrs vsU ⋆ R) mU)
    (hJA : ∀ (hA : FullHdr) (vsA : ArrVals) (m' : Mem 64),
      DedupOuterInv F0 F_cur hp h0 vs0 R (l + 1#64) hA vsA m' → J () m')
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ForwardDenseFrame h0 h' → h'.wlen = h0.wlen → vs'.arena = vs0.arena →
      DenseHdrBounds h' → ArrLensOk h' dedupBinsArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (ok = false → F0.Unsat) → (Eq (h'.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (.jnz (.var ul)
      (.let_ (Op.mk (.trunc 64 32) (.var l, ())) fun p =>
        .call "kissat_assign_unit" (as := [i64, i32]) (bs := [.bool]) (.var hp, .var p.1, ())
          fun q => .jnz (.var q.1) (.jump J ()) (.ret (.imm false, ())))
      (.jump J ())) mU := by
  refine head_wp_jnz rfl (fun hul_t => ?_) (fun _ => head_wp_jump rfl rfl <|
    hJA hU vsU mU ⟨hl1_n ▸ Nat.succ_le_of_lt hl_lt, hstU.1, hstU.2.1, hstU.2.2.1, hstU.2.2.2.1,
      hstU.2.2.2.2.1, hstU.2.2.2.2.2, hlmU, dedupMem_of_arrSet hstU.1.hdr.cfg hmU_pack⟩)
  have hlit_n : (l.setWidth 32).toNat = l.toNat := by
    have hlt32 : l.toNat < 2 ^ 32 := Nat.lt_trans
      (Nat.lt_of_lt_of_le hl_ltU (Nat.mul_le_mul_left 2 hstU.2.2.2.1.cur_vars_le))
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hstU.2.2.2.1.max_vars_lt (by decide)) (by decide))
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32]
  have hmU_carve : (Eq (hU.At hp) ⋆ ArrSet hU assignUnitArrs vsU ⋆
      (ArrSet hU dedupAssignRest vsU ⋆ R)) mU := by
    rw [dedup_carve_assign hU vsU] at hmU_pack
    simpa only [sep_assoc] using hmU_pack
  refine head_wp_trunc rfl (by decide) <| head_wp_call rfl <| hAssign _ mU _ X
    ⟨F0, F_cur, hU, vsU, ArrSet hU dedupAssignRest vsU ⋆ R,
      dedup_mk_assign_ok hstU.2.2.2.1 hstU.2.2.2.2.1 hstU.2.2.2.2.2,
      fun _ => by dsimp only [Arg.val]; rw [hlit_n]; exact hulP hul_t, hmU_carve, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m'
  dsimp only; intro hpost hm'
  have hst' := dedup_after_assignUnit hstU.1 hstU.2.1 hstU.2.2.1 hstU.2.2.2.1
    hstU.2.2.2.2.1 hstU.2.2.2.2.2 hlmU hpost
  dsimp only at hst'
  let h' := assignUnitHdr hU te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  dsimp only [Arg.val] at hm'
  have hm'_pack : (Eq (h'.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ R) m' := by
    rw [dedup_carve_assign h' vs',
      ← dedup_assign_rest_congr (h := hU) (h' := h') rfl hpost.unowned_eq]
    simpa only [sep_assoc] using hm'
  refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl <|
    hJA h' vs' m' ⟨hl1_n ▸ Nat.succ_le_of_lt hl_lt, hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1,
      hst'.2.2.2.2.1, hst'.2.2.2.2.2.1, hst'.2.2.2.2.2.2,
      dedupMem_of_arrSet hst'.1.hdr.cfg hm'_pack⟩)
    (fun hok_f => head_wp_ret rfl <| hQ false h' vs' m' hst'.1 hst'.2.1 hst'.2.2.1 hst'.2.2.2.1
      hst'.2.2.2.2.1 hst'.2.2.2.2.2.1 hst'.2.2.2.2.2.2
      (fun _ => (hpost.on_false_lt (by dsimp only [Arg.val]; rw [hlit_n]; exact hl_ltU) hok_f).1)
      hm'_pack)

private theorem dd_flag_u64_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp l : BitVec 64} {h0 hD : FullHdr} {wvec wstk fl : List (BitVec 32)}
    {lm vals : List (BitVec 8)} {Rest : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [.bool]}
    (hl_fl : (l >>> (1 : Nat)).toNat < fl.length)
    (hl_val : ((l >>> (1 : Nat)) <<< (1 : Nat)).toNat < vals.length)
    (hm : DedupMem hp h0 hD wvec wstk lm fl vals Rest m)
    (hCont : ∀ fl' m', fl'.length = fl.length →
      DedupMem hp h0 hD wvec wstk lm fl' vals Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun J =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s1 =>
      .let_ (Op.mk (.lshr i64) (.var l, .var s1.1, ())) fun sh1 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s2 =>
      .let_ (Op.mk (.shl i64) (.var sh1.1, .var s2.1, ())) fun vidx =>
      .let_ (Op.mk (.add i64) (.var h0.values, .var vidx.1, ())) fun va =>
      .load i8 (.var va.1) fun v =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sv =>
      .let_ (Op.mk (.sext 8 32) (.var z.1, ())) fun sz =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var sv.1, .var sz.1, ())) fun c =>
      .jnz (.var c.1)
        (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s3 =>
         .let_ (Op.mk (.lshr i64) (.var l, .var s3.1, ())) fun sh3 =>
         .let_ (Op.mk (.mul i64) (.var sh3.1, .imm 4#64, ())) fun o3 =>
         .let_ (Op.mk (.add i64) (.var h0.flags, .var o3.1, ())) fun a3 =>
         .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s4 =>
         .let_ (Op.mk (.lshr i64) (.var l, .var s4.1, ())) fun sh4 =>
         .let_ (Op.mk (.mul i64) (.var sh4.1, .imm 4#64, ())) fun o4 =>
         .let_ (Op.mk (.add i64) (.var h0.flags, .var o4.1, ())) fun a4 =>
         .load i32 (.var a4.1) fun fv =>
         .let_ (Op.mk (.or i32) (.var fv, .imm 16#32, ())) fun fv' =>
         .store (t := i32) (.var fv'.1) (.var a3.1) (.jump J.1 ()))
        (.jump J.1 ())) m := by
  refine wp_join0 (fun m' => ∃ fl', fl'.length = fl.length ∧
      DedupMem hp h0 hD wvec wstk lm fl' vals Rest m')
    (fun _ m' ⟨fl', hlen', hm'⟩ => by rw [Blocks.get_here]; exact hCont fl' m' hlen' hm') ?_
  intro _ hJ
  refine dd_lshr1 <| dd_shl1 <| dd_ld_vals rfl hl_val hm <| dd_vals_eq0_jnz ?_
    (head_wp_jump rfl rfl <| hJ m ⟨fl, rfl, hm⟩)
  refine dd_lshr1 <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| dd_lshr1 <|
    dd_ld_fl rfl hl_fl hm <| head_wp_or rfl rfl ?_
  refine wp_store_array (t := i32) (by decide) (dd_addr4 rfl) hl_fl
    (by unfold DedupMem at hm; rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm; exact dd_sep2 hm)
    fun m' hm' => head_wp_jump rfl rfl <| hJ m' ⟨_, List.length_set,
      by have h1 := dd_sep2 hm'; rw [sep_assoc, sep_assoc, sep_assoc] at h1; exact h1⟩

private theorem dd_flag_u32_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {ot : BitVec 32} {h0 hD : FullHdr} {wvec wstk fl : List (BitVec 32)}
    {lm vals : List (BitVec 8)} {Rest : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [.bool]}
    (hot_fl : (ot >>> (1 : Nat)).toNat < fl.length)
    (hot_val : ((ot >>> (1 : Nat)) <<< (1 : Nat)).toNat < vals.length)
    (hm : DedupMem hp h0 hD wvec wstk lm fl vals Rest m)
    (hCont : ∀ fl' m', fl'.length = fl.length →
      DedupMem hp h0 hD wvec wstk lm fl' vals Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun J =>
      .let_ (Op.mk (.lshr i32) (.var ot, .imm 1#32, ())) fun sh1 =>
      .let_ (Op.mk (.shl i32) (.var sh1.1, .imm 1#32, ())) fun vidx32 =>
      .let_ (Op.mk (.zext 32 64) (.var vidx32.1, ())) fun vidx =>
      .let_ (Op.mk (.add i64) (.var h0.values, .var vidx.1, ())) fun va =>
      .load i8 (.var va.1) fun v =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sv =>
      .let_ (Op.mk (.sext 8 32) (.var z.1, ())) fun sz =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var sv.1, .var sz.1, ())) fun c =>
      .jnz (.var c.1)
        (.let_ (Op.mk (.lshr i32) (.var ot, .imm 1#32, ())) fun sh3 =>
         .let_ (Op.mk (.zext 32 64) (.var sh3.1, ())) fun sh3z =>
         .let_ (Op.mk (.mul i64) (.var sh3z.1, .imm 4#64, ())) fun o3 =>
         .let_ (Op.mk (.add i64) (.var h0.flags, .var o3.1, ())) fun a3 =>
         .let_ (Op.mk (.lshr i32) (.var ot, .imm 1#32, ())) fun sh4 =>
         .let_ (Op.mk (.zext 32 64) (.var sh4.1, ())) fun sh4z =>
         .let_ (Op.mk (.mul i64) (.var sh4z.1, .imm 4#64, ())) fun o4 =>
         .let_ (Op.mk (.add i64) (.var h0.flags, .var o4.1, ())) fun a4 =>
         .load i32 (.var a4.1) fun fv =>
         .let_ (Op.mk (.or i32) (.var fv, .imm 16#32, ())) fun fv' =>
         .store (t := i32) (.var fv'.1) (.var a3.1) (.jump J.1 ()))
        (.jump J.1 ())) m := by
  refine wp_join0 (fun m' => ∃ fl', fl'.length = fl.length ∧
      DedupMem hp h0 hD wvec wstk lm fl' vals Rest m')
    (fun _ m' ⟨fl', hlen', hm'⟩ => by rw [Blocks.get_here]; exact hCont fl' m' hlen' hm') ?_
  intro _ hJ
  refine head_wp_lshr_imm rfl rfl <| head_wp_shl_imm rfl rfl <| head_wp_zext rfl (by decide) <|
    dd_ld_vals (Common.bv32_setWidth64_toNat _) hot_val hm <| dd_vals_eq0_jnz ?_
    (head_wp_jump rfl rfl <| hJ m ⟨fl, rfl, hm⟩)
  refine head_wp_lshr_imm rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| head_wp_lshr_imm rfl rfl <| head_wp_zext rfl (by decide) <|
    dd_ld_fl (Common.bv32_setWidth64_toNat _) hot_fl hm <| head_wp_or rfl rfl ?_
  refine wp_store_array (t := i32) (by decide) (dd_addr4 (Common.bv32_setWidth64_toNat _)) hot_fl
    (by unfold DedupMem at hm; rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm; exact dd_sep2 hm)
    fun m' hm' => head_wp_jump rfl rfl <| hJ m' ⟨_, List.length_set,
      by have h1 := dd_sep2 hm'; rw [sep_assoc, sep_assoc, sep_assoc] at h1; exact h1⟩

/-! ## 3. Main Canonical WP Soundness Theorem -/

/-- Canonical WP soundness proof for `kissat_remove_duplicated_binaries`. -/
public theorem kissat_remove_duplicated_binaries_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec) :
    ∀ a m Q X, removeDuplicatedBinariesSpec a m Q X →
      Func.wp Γ kissat_remove_duplicated_binaries_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h0, F0, F_cur, vs0, R, hb0, hlen0, hw0, hlm0, hl00, hdm0, hm0, hQ⟩
  have hmv_lt : h0.max_vars.toNat < 2 * 2 ^ 28 := hb0.max_vars_lt
  have hwc_lt : h0.wcap.toNat < 2 * 2 ^ 28 := hb0.wcap_lt
  have hcv_le := hb0.cur_vars_le
  have h2cv64 : 2 * h0.cur_vars.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (dd_4mv_lt64 hmv_lt))
  have hnlits : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat := dd_bv64_shl1 h2cv64
  have hmem0 := dedupMem_of_arrSet rfl hm0
  dsimp only [Func.wp, kissat_remove_duplicated_binaries_body, Prod.fst, Prod.snd]
  refine dd_ld_hdr (by decide) h0.slice_cur_vars hmem0 <| dd_shl1 <|
    dd_ld_hdr (by decide) h0.slice_watch_vec hmem0 <|
    dd_ld_hdr (by decide) h0.slice_watch_stk hmem0 <|
    dd_ld_hdr (by decide) h0.slice_lit_mark hmem0 <|
    dd_ld_hdr (by decide) h0.slice_flags hmem0 <|
    dd_ld_hdr (by decide) h0.slice_values hmem0 ?_
  refine wp_while_state1 (t := i64) (α := BitVec 64 × FullHdr × ArrVals) (fun s => s.1)
    (fun s => 2 * h0.cur_vars.toNat - s.1.toNat)
    (fun s mL => DedupOuterInv F0 F_cur hp h0 vs0 R s.1 s.2.1 s.2.2 mL)
    (fun _ hLoop => head_wp_jump rfl rfl <| hLoop (0#64, h0, vs0) m0
      ⟨Nat.zero_le _, ForwardDenseFrame.refl hl00, rfl, rfl, hb0, hlen0, hw0, hlm0, hmem0⟩) ?_
  rintro Jloop ⟨l, hL, vsL⟩ mL hinvL ihL
  rw [Blocks.get_here]; dsimp only at hinvL ⊢
  obtain ⟨hl_le, hfrL, hwlL, harL, hbL, hlenL, hwL, hlmL, hmL⟩ := hinvL
  have hcfgL : h0.CfgEq hL := hfrL.hdr.cfg
  have hcvL : hL.cur_vars = h0.cur_vars := hfrL.hdr.cur_vars
  have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
  have hwcL : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hcfgL
  have hdmL : hL.dense_mode ≠ 0#64 := hfrL.dense_mode.symm ▸ hdm0
  refine dd_jnz_ult rfl rfl (fun hc_lt => ?_) (fun _ => head_wp_ret rfl <|
    hQ true hL vsL mL hfrL hwlL harL hbL hlenL hwL hlmL (fun hf => Bool.noConfusion hf)
      (dedupMem_to_arrSet hcfgL hmL))
  have hl_lt : l.toNat < 2 * h0.cur_vars.toNat := hnlits ▸ hc_lt
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := hcvL.symm ▸ hl_lt
  have hl1_n : (l + 1#64).toNat = l.toNat + 1 :=
    dd_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hl_lt) h2cv64)
  have hwv_len : vsL.watch_vec.length = 4 * h0.max_vars.toNat := hmvL ▸ hlenL .watch_vec (by decide)
  have hws_len : vsL.watch_stk.length = h0.wcap.toNat := hwcL ▸ hlenL .watch_stk (by decide)
  have hlm_len : vsL.lit_mark.length = 2 * h0.max_vars.toNat := hmvL ▸ hlenL .lit_mark (by decide)
  have hfl_len : vsL.flags.length = h0.max_vars.toNat := hmvL ▸ hlenL .flags (by decide)
  have hva_len : vsL.values.length = 2 * h0.max_vars.toNat := hmvL ▸ hlenL .values (by decide)
  have h2l1_4m := dd_2l1_lt_4mv hl_lt hcv_le
  have h2l1_lt : 2 * l.toNat + 1 < vsL.watch_vec.length := hwv_len.symm ▸ h2l1_4m
  have h2l_lt : 2 * l.toNat < vsL.watch_vec.length := Nat.lt_of_succ_lt h2l1_lt
  have h2l1_64 := Nat.lt_trans h2l1_4m (dd_4mv_lt64 hmv_lt)
  have h2l_n : (l <<< (1 : Nat)).toNat = 2 * l.toNat := dd_bv64_shl1 (Nat.lt_of_succ_lt h2l1_64)
  have h2l1_n : (l <<< (1 : Nat) + 1#64).toNat = 2 * l.toNat + 1 := by
    rw [dd_add1_toNat (h2l_n.symm ▸ h2l1_64), h2l_n]
  have hl_fl : (l >>> (1 : Nat)).toNat < vsL.flags.length := by
    rw [dd_bv64_shr1, hfl_len]; exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl_lt) hcv_le
  have hl_val : ((l >>> (1 : Nat)) <<< (1 : Nat)).toNat < vsL.values.length :=
    dd_shr1_shl1_64 (hva_len.symm ▸ Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hcv_le))
  have hskipL : wp Γ Q X (.let_ (Op.mk (.add i64) (.var l, .imm 1#64, ())) fun l1 =>
      .jump Jloop (.var l1.1, ())) mL :=
    head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ihL (l + 1#64, hL, vsL) mL
      (hl1_n ▸ Nat.sub_lt_sub_left hl_lt (Nat.lt_succ_self _))
      ⟨hl1_n ▸ Nat.succ_le_of_lt hl_lt, hfrL, hwlL, harL, hbL, hlenL, hwL, hlmL, hmL⟩
  refine dd_lshr1 <| dd_ld_fl rfl hl_fl hmL <| head_wp_or rfl rfl <| head_wp_and rfl rfl <|
    head_wp_or rfl rfl <| dd_jnz_ne rfl rfl (fun _ => hskipL) (fun _ => ?_)
  refine dd_shl1 <| dd_ld_wvec h2l_n h2l_lt hmL <| head_wp_zext rfl (by decide) <|
    dd_shl1 <| head_wp_add rfl rfl <| dd_ld_wvec h2l1_n h2l1_lt hmL <|
    head_wp_zext rfl (by decide) <| dd_jnz_eq rfl rfl (fun _ => hskipL) (fun _ => ?_)
  have hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
      vsL.arena vsL.watch_vec vsL.watch_stk := by
    have hmw := hwL.watches; simp only [ModeWatchesInv, hdmL, ↓reduceIte] at hmw; exact hmw
  let offv : BitVec 64 := (vsL.watch_vec[2 * l.toNat]'h2l_lt).setWidth 64
  let szv : BitVec 64 := (vsL.watch_vec[2 * l.toNat + 1]'h2l1_lt).setWidth 64
  have hoff_n : offv.toNat = watchOff vsL.watch_vec l.toNat := by
    dsimp only [offv]; rw [Common.bv32_setWidth64_toNat]
    unfold watchOff; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
  have hsz_n : szv.toNat = watchSize vsL.watch_vec l.toNat := by
    dsimp only [szv]; rw [Common.bv32_setWidth64_toNat]
    unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
  have hbd_wc : watchOff vsL.watch_vec l.toNat + watchSize vsL.watch_vec l.toNat ≤ h0.wcap.toNat :=
    Nat.le_trans (hdwL.layout.bounds l.toNat hl_ltL) (hwcL ▸ hbL.wlen_le)
  have hbd64 : offv.toNat + szv.toNat < 2 ^ 64 :=
    dd_lt29_lt64 (Nat.lt_of_le_of_lt (hoff_n ▸ hsz_n ▸ hbd_wc) hwc_lt)
  have hend_n : (offv + szv).toNat = offv.toNat + szv.toNat := dd_add_toNat hbd64
  have hend_le_wc : (offv + szv).toNat ≤ h0.wcap.toNat := hend_n ▸ hoff_n ▸ hsz_n ▸ hbd_wc
  refine head_wp_add rfl rfl ?_
  refine wp_while_state (ts := [i64, i64, .bool])
    (α := BitVec 64 × BitVec 64 × Bool × BitVec 64 × List (BitVec 32) ×
      List (BitVec 8) × List (BitVec 32))
    (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => (offv + szv).toNat - s.1.toNat)
    (fun s mP => DedupPInv F_cur hp h0 hL vsL R l offv (offv + szv)
      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 mP)
    (fun _ hP => head_wp_jump rfl rfl <|
      hP (offv, offv, false, hL.num_binary, vsL.watch_stk, vsL.lit_mark, vsL.flags) mL
        ⟨Nat.le_refl _, Nat.le_refl _, hend_n ▸ Nat.le_add_right _ _, hws_len, hlm_len, hfl_len,
          fun _ _ => rfl, by rw [Nat.sub_self]; exact .empty,
          by rw [hend_n, Nat.add_sub_cancel_left, hoff_n, hsz_n]; exact hdwL.slices l.toNat hl_ltL,
          fun x hx hnz => absurd ((hmvL.symm ▸ hlmL) x hx) hnz,
          fun hf => Bool.noConfusion hf, hmL⟩) ?_
  rintro Jp ⟨p, q, ul, nbP, wstkP, lmP, flP⟩ mP hinvP ihP
  rw [Blocks.get_here]; dsimp only at hinvP ⊢
  obtain ⟨hoff_q, hq_p, hp_end, hwsP, hlmP, hflP, houtP, hprefP, hremP, hlmInvP, hulP, hmP⟩ := hinvP
  refine dd_jnz_ult rfl rfl (fun hp_lt => ?_) (fun hp_ge => ?_)
  · have hp_ws : p.toNat < wstkP.length := hwsP.symm ▸ Nat.lt_of_lt_of_le hp_lt hend_le_wc
    have hq_ws : q.toNat < wstkP.length := Nat.lt_of_le_of_lt hq_p hp_ws
    have hp1_n : (p + 1#64).toNat = p.toNat + 1 :=
      dd_add1_toNat (dd_lt29_lt64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hwsP ▸ hp_ws)) hwc_lt))
    have hq1_n : (q + 1#64).toNat = q.toNat + 1 :=
      dd_add1_toNat (dd_lt29_lt64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hwsP ▸ hq_ws)) hwc_lt))
    have hwp_some : vsL.watch_stk[p.toNat]? = some (wstkP[p.toNat]'hp_ws) := by
      have h1 := houtP p.toNat (Or.inr hq_p)
      rw [List.getElem?_eq_getElem hp_ws] at h1; exact h1.symm
    let w0 := wstkP[p.toNat]'hp_ws
    refine dd_ld_wstk rfl hp_ws hmP <| head_wp_add rfl rfl <|
      dd_jnz_and_eq0 (fun hnb0 => ?_) (fun hbin0 => ?_)
    · obtain ⟨w1, hrem2, hw1_some, hsz3, hcr_lt, href1, hrem_next⟩ :=
        denseSlice_step_occ hremP (Nat.sub_pos_of_lt hp_lt) hwp_some hnb0
      have hp2_le : p.toNat + 2 ≤ (offv + szv).toNat :=
        Nat.add_comm 2 p.toNat ▸ Nat.add_le_of_le_sub hp_end hrem2
      have hp1_lt : (p + 1#64).toNat < (offv + szv).toNat := hp1_n ▸ Nat.lt_of_succ_le hp2_le
      have hp1_ws : (p + 1#64).toNat < wstkP.length :=
        hwsP.symm ▸ Nat.lt_of_lt_of_le hp1_lt hend_le_wc
      have hq1_ws : q.toNat + 1 < wstkP.length :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right hq_p 1) (hp1_n ▸ hp1_ws)
      have hp2_n : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
        rw [dd_add1_toNat (dd_lt29_lt64 (Nat.lt_of_le_of_lt
          (Nat.succ_le_of_lt (hwsP ▸ hp1_ws)) hwc_lt)), hp1_n]
      have hq2_n : (q + 2#64).toNat = q.toNat + 2 :=
        dd_add2_toNat (dd_lt29_lt64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hwsP ▸ hq1_ws)) hwc_lt))
      refine wp_join_group (ts := [i64, i64])
        (fun s mO => Jp (s.1, s.2.1, ul, ()) mO)
        (fun _ s mO hO => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl hO) ?_
      intro _ hJo
      refine dd_jnz_ult rfl rfl (fun _ => ?_)
        (fun hbad => False.elim (Nat.not_lt_of_ge hbad hp1_lt))
      let w1_rd := (wstkP.set q.toNat w0)[(p + 1#64).toNat]'(List.length_set.symm ▸ hp1_ws)
      refine dd_st_wstk (v := .var w0) rfl hq_ws hmP fun m1 hm1 =>
        head_wp_add rfl rfl <| dd_ld_wstk rfl (List.length_set.symm ▸ hp1_ws) hm1 <|
        dd_st_wstk (v := .var w1_rd) hq1_n (List.length_set.symm ▸ hq1_ws) hm1 fun m2 hm2 =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJo (p + 1#64 + 1#64, q + 2#64, ()) m2 <|
        ihP (p + 1#64 + 1#64, q + 2#64, ul, nbP,
            (wstkP.set q.toNat w0).set (q.toNat + 1) w1_rd, lmP, flP) m2
          (hp2_n ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_add_of_pos_right (by decide))) ?_
      have hpk1_p1 : w1_rd = w1 := by
        have h1 : (wstkP.set q.toNat w0)[(p + 1#64).toNat]? = some w1 := by
          rw [hp1_n, List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hq_p)),
            houtP (p.toNat + 1) (Or.inr (Nat.le_succ_of_le hq_p)), hw1_some]
        rw [List.getElem?_eq_getElem (List.length_set.symm ▸ hp1_ws)] at h1
        exact Option.some.inj h1
      rw [hpk1_p1] at hm2 ⊢
      refine ⟨hq2_n ▸ Nat.le_trans hoff_q (Nat.le_add_right _ 2),
        hq2_n ▸ hp2_n ▸ Nat.add_le_add_right hq_p 2, hp2_n ▸ hp2_le,
        List.length_set.trans (List.length_set.trans hwsP), hlmP, hflP, ?_,
        hq2_n ▸ dedup_set2_occ hprefP hoff_q hq1_ws hnb0 hsz3 hcr_lt href1,
        hp2_n ▸ Nat.sub_sub (offv + szv).toNat p.toNat 2 ▸ hrem_next,
        hq2_n ▸ dedupLmInv_pres_write hlmInvP (Nat.le_add_right _ 2) (fun k _ hk2 => by
          rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hk2)),
            List.getElem?_set_ne (Nat.ne_of_gt hk2)]), hulP, hm2⟩
      intro idx hidx
      have hne0 : q.toNat ≠ idx := hidx.elim
        (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hoff_q))
        (fun h2 => by
          have h2' : q.toNat + 2 ≤ idx := hq2_n ▸ h2
          exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h2'))
      have hne1 : q.toNat + 1 ≠ idx := hidx.elim
        (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_succ_of_le hoff_q)))
        (fun h2 => by
          have h2' : q.toNat + 2 ≤ idx := hq2_n ▸ h2
          exact Nat.ne_of_lt (Nat.lt_of_succ_le h2'))
      rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne0]
      exact houtP idx (Or.imp id (fun h2 => Nat.le_trans (Nat.le_add_right _ 2) (hq2_n ▸ h2)) hidx)
    · have hne0 : w0 ≠ 0xFFFFFFFF#32 := fun heq => by
        dsimp only [w0] at heq
        exact denseWatchSliceOk_ne_sentinel hremP 0 (Nat.sub_pos_of_lt hp_lt)
          (by rw [Nat.add_zero, hwp_some, heq])
      obtain ⟨_, hot_lt, hent0, hrem_next⟩ :=
        denseSlice_step_bin hremP (Nat.sub_pos_of_lt hp_lt) hwp_some hbin0
      let ot : BitVec 32 := w0 &&& 0x7FFFFFFF#32
      have hot_lt0 : ot.toNat < 2 * h0.cur_vars.toNat := hcvL ▸ hot_lt
      have hot_mv : ot.toNat < 2 * h0.max_vars.toNat :=
        Nat.lt_of_lt_of_le hot_lt0 (Nat.mul_le_mul_left 2 hcv_le)
      have hot_fl : (ot >>> (1 : Nat)).toNat < flP.length := by
        rw [dd_bv32_shr1, hflP]; exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hot_lt0) hcv_le
      have hot_lm : ot.toNat < lmP.length := hlmP.symm ▸ hot_mv
      have hot_val : ((ot >>> (1 : Nat)) <<< (1 : Nat)).toNat < vsL.values.length :=
        dd_shr1_shl1_32 (hva_len.symm ▸ hot_mv)
      have hotx_lt : (ot ^^^ 1#32).toNat < 2 * h0.max_vars.toNat := by
        rw [Common.bv32_xor1_toNat]; exact Common.litNeg_lt_two_mul hot_mv
      have hrem_p1 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
          vsL.watch_stk l.toNat (p + 1#64).toNat ((offv + szv).toNat - (p + 1#64).toNat) :=
        hp1_n ▸ Nat.sub_sub (offv + szv).toNat p.toNat 1 ▸ hrem_next
      refine head_wp_and rfl rfl ?_
      refine wp_join_group (ts := [i64, .bool]) (fun s mB => Jp (p + 1#64, s.1, s.2.1, ()) mB)
        (fun _ s mB hB => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl hB) ?_
      intro Jb hJb
      have hPush : ∀ mK, mK = mP → wp Γ Q X
          (.let_ (Op.mk (.mul i64) (.var q, .imm 4#64, ())) fun o =>
           .let_ (Op.mk (.add i64) (.var h0.watch_stk, .var o.1, ())) fun a =>
           .store (t := i32) (.var w0) (.var a.1)
             (.let_ (Op.mk (.add i64) (.var q, .imm 1#64, ())) fun q1 =>
              .jump Jb (.var q1.1, .var ul, ()))) mK := fun _ hmK => by
        subst hmK
        refine dd_st_wstk (v := .var w0) rfl hq_ws hmP fun m2 hm2 =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJb (q + 1#64, ul, ()) m2 <|
          ihP (p + 1#64, q + 1#64, ul, nbP, wstkP.set q.toNat w0, lmP, flP) m2
            (hp1_n ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _))
            ⟨hq1_n ▸ Nat.le_succ_of_le hoff_q, hq1_n ▸ hp1_n ▸ Nat.add_le_add_right hq_p 1,
              hp1_n ▸ Nat.succ_le_of_lt hp_lt, List.length_set.trans hwsP, hlmP, hflP,
              fun idx hidx => by
                have hne : q.toNat ≠ idx := hidx.elim
                  (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hoff_q))
                  (fun h2 => by
                    have h2' : q.toNat + 1 ≤ idx := hq1_n ▸ h2
                    exact Nat.ne_of_lt (Nat.lt_of_succ_le h2'))
                rw [List.getElem?_set_ne hne]
                exact houtP idx (Or.imp id (fun h2 => by
                  have h2' : q.toNat + 1 ≤ idx := hq1_n ▸ h2
                  exact Nat.le_trans (Nat.le_succ _) h2') hidx),
              hq1_n ▸ dedup_set1_bin hprefP hoff_q hq_ws hbin0 hne0 hot_lt hent0, hrem_p1,
              hq1_n ▸ dedupLmInv_pres_write hlmInvP (Nat.le_succ _) (fun _ _ hk2 =>
                List.getElem?_set_ne (Nat.ne_of_gt hk2)), hulP, hm2⟩
      refine wp_join0 (fun mK => mK = mP)
        (fun _ mK hmK => by rw [Blocks.get_here]; exact hPush mK hmK) ?_
      intro _ hJelse
      refine head_wp_zext rfl (by decide) <| dd_jnz_ult rfl rfl
        (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJelse mP rfl))
      refine head_wp_lshr_imm rfl rfl <| head_wp_zext rfl (by decide) <|
        dd_ld_fl (Common.bv32_setWidth64_toNat _) hot_fl hmP <|
        head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
        dd_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJelse mP rfl))
      refine wp_join_group (ts := [i64, .bool]) (fun s mB => Jp (p + 1#64, s.1, s.2.1, ()) mB)
        (fun _ s mB hB => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJb s mB hB)) ?_
      intro _ hJb2
      refine head_wp_zext rfl (by decide) <| dd_ld_lm (Common.bv32_setWidth64_toNat _) hot_lm hmP <|
        dd_lm_ne0_jnz (fun _ => ?_) (fun _ => ?_)
      · refine wp_join0 (fun mD => Jp (p + 1#64, q, ul, ()) mD)
          (fun _ mD hD => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJb2 _ mD hD)) ?_
        intro _ hJ0
        refine head_wp_zext rfl (by decide) <| dd_jnz_ult rfl rfl (fun _ => ?_) (fun _ =>
          head_wp_jump rfl rfl <| hJ0 mP <| ihP (p + 1#64, q, ul, nbP, wstkP, lmP, flP) mP
            (hp1_n ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _))
            ⟨hoff_q, hp1_n ▸ Nat.le_succ_of_le hq_p, hp1_n ▸ Nat.succ_le_of_lt hp_lt,
              hwsP, hlmP, hflP, houtP, hprefP, hrem_p1, hlmInvP, hulP, hmP⟩)
        refine wp_join0 (fun m1 => ∃ nb1, DedupMem hp h0 (hL.set_num_binary nb1) vsL.watch_vec
            wstkP lmP flP vsL.values (ArrSet hL dedupRestArrs vsL ⋆ R) m1) ?_ ?_
        · rintro _ m1 ⟨nb1, hm1⟩
          rw [Blocks.get_here]
          refine dd_flag_u64_wp (hflP.symm ▸ hfl_len ▸ hl_fl) hl_val hm1 fun fl2 m2 hfl2 hm2 =>
            dd_flag_u32_wp (hfl2.symm ▸ hot_fl) hot_val hm2 fun fl3 m3 hfl3 hm3 =>
            head_wp_jump rfl rfl <| hJ0 m3 <| ihP (p + 1#64, q, ul, nb1, wstkP, lmP, fl3) m3
              (hp1_n ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _))
              ⟨hoff_q, hp1_n ▸ Nat.le_succ_of_le hq_p, hp1_n ▸ Nat.succ_le_of_lt hp_lt,
                hwsP, hlmP, (hfl3.trans hfl2).trans hflP, houtP, hprefP, hrem_p1, hlmInvP,
                hulP, hm3⟩
        · intro _ hJnb
          refine dd_ld_hdr (by decide) (hL.set_num_binary nbP).slice_num_binary hmP <|
            dd_jnz_ugt rfl rfl (fun _ =>
              dd_ld_hdr (by decide) (hL.set_num_binary nbP).slice_num_binary hmP <|
              head_wp_sub rfl rfl <|
              dd_st_hdr (h1 := hL.set_num_binary (nbP - 1#64)) (by decide)
                (hL.set_num_binary nbP).slice_num_binary
                ((hL.set_num_binary nbP).set_num_binary_toBytes (nbP - 1#64)) hmP
                fun m1 hm1 => head_wp_jump rfl rfl <| hJnb m1 ⟨nbP - 1#64, hm1⟩)
              (fun _ => head_wp_jump rfl rfl <| hJnb mP ⟨nbP, hmP⟩)
      · refine wp_join_state1 (t := .bool) (α := Bool) (fun b => b)
          (fun b m1 => m1 = mP ∧
            (b = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]))) ?_ ?_
        · rintro _ ul' m1 ⟨hm1, hul'⟩
          subst hm1; rw [Blocks.get_here]
          refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
            head_wp_trunc rfl (by decide) ?_
          refine wp_store_array (t := i8) (by decide) (dd_addr1 (Common.bv32_setWidth64_toNat ot))
            hot_lm
            (by unfold DedupMem at hmP; rw [← sep_assoc, ← sep_assoc] at hmP; exact dd_sep2 hmP)
            fun m1 hm1 => ?_
          have hm1' : DedupMem hp h0 (hL.set_num_binary nbP) vsL.watch_vec wstkP
              (lmP.set ot.toNat 1#8) flP vsL.values (ArrSet hL dedupRestArrs vsL ⋆ R) m1 := by
            have h1 := dd_sep2 hm1; rw [sep_assoc, sep_assoc] at h1; exact h1
          refine dd_st_wstk (v := .var w0) rfl hq_ws hm1' fun m2 hm2 =>
            head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJb2 (q + 1#64, ul', ()) m2 <|
            ihP (p + 1#64, q + 1#64, ul', nbP, wstkP.set q.toNat w0, lmP.set ot.toNat 1#8, flP) m2
              (hp1_n ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _))
              ⟨hq1_n ▸ Nat.le_succ_of_le hoff_q, hq1_n ▸ hp1_n ▸ Nat.add_le_add_right hq_p 1,
                hp1_n ▸ Nat.succ_le_of_lt hp_lt, List.length_set.trans hwsP,
                List.length_set.trans hlmP, hflP,
                fun idx hidx => by
                  have hne : q.toNat ≠ idx := hidx.elim
                    (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hoff_q))
                    (fun h2 => by
                      have h2' : q.toNat + 1 ≤ idx := hq1_n ▸ h2
                      exact Nat.ne_of_lt (Nat.lt_of_succ_le h2'))
                  rw [List.getElem?_set_ne hne]
                  exact houtP idx (Or.imp id (fun h2 => by
                    have h2' : q.toNat + 1 ≤ idx := hq1_n ▸ h2
                    exact Nat.le_trans (Nat.le_succ _) h2') hidx),
                hq1_n ▸ dedup_set1_bin hprefP hoff_q hq_ws hbin0 hne0 hot_lt hent0, hrem_p1,
                hq1_n ▸ dedupLmInv_step_bin hlmInvP hq_ws hbin0 hot_lt hent0 hoff_q, hul', hm2⟩
        · intro _ hJu
          refine head_wp_xor rfl rfl <| head_wp_zext rfl (by decide) <|
            dd_ld_lm (Common.bv32_setWidth64_toNat _) (hlmP.symm ▸ hotx_lt) hmP <|
            dd_lm_ne0_jnz (fun hnz => head_wp_jump rfl rfl <| hJu true mP ⟨rfl, fun _ => by
              have hnz' : lmP[(ot ^^^ 1#32).toNat]?.getD 0#8 ≠ 0#8 := by
                rw [List.getElem?_eq_getElem (hlmP.symm ▸ hotx_lt), Option.getD_some]; exact hnz
              have hx_ent := (hlmInvP (ot ^^^ 1#32).toNat hotx_lt hnz').2.1
              rw [Common.bv32_xor1_toNat] at hx_ent
              exact fwd_resolve_bin_same_lit hent0 hx_ent⟩)
              (fun _ => head_wp_jump rfl rfl <| hJu ul mP ⟨rfl, hulP⟩)
  · have hp_eq : p.toNat = (offv + szv).toNat := Nat.le_antisymm hp_end hp_ge
    have hq_end : q.toNat ≤ (offv + szv).toNat := hp_eq ▸ hq_p
    refine dd_clear_lm_wp (hmvL ▸ hbL.cur_vars_le) hoff_q
      (hwsP.symm ▸ Nat.le_trans hq_end hend_le_wc) (hwsP.symm ▸ hwc_lt) hlmP hprefP
      (fun x hx hnz => (hlmInvP x hx hnz).2.2) hmP fun lmC mC hlmC hlm_clear hmC => ?_
    refine dd_fill_sent_wp hoff_q hq_end (hwsP.symm ▸ hend_le_wc) (hwsP.symm ▸ hwc_lt)
      (fun idx hidx => houtP idx (Or.imp id (Nat.le_trans hq_end) hidx)) hmC
      fun wstkC mC2 hwsC' houtC hprefC hmC2 => ?_
    have hwsC : wstkC.length = h0.wcap.toNat := hwsC'.trans hwsP
    refine dd_shl1 <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_sub rfl rfl <| head_wp_trunc rfl (by decide) ?_
    refine wp_store_array (t := i32) (by decide) (dd_addr4 h2l1_n) h2l1_lt (dd_sep2 hmC2)
      fun mW hmW => ?_
    have hmW' : DedupMem hp h0 (hL.set_num_binary nbP)
        (vsL.watch_vec.set (2 * l.toNat + 1) ((q - offv).setWidth 32))
        wstkC lmC flP vsL.values (ArrSet hL dedupRestArrs vsL ⋆ R) mW := dd_sep2 hmW
    refine dd_ld_hdr (by decide) (hL.set_num_binary nbP).slice_wusable hmW' <|
      head_wp_sub rfl rfl <| head_wp_add rfl rfl <|
      dd_st_hdr (h1 := (hL.set_num_binary nbP).set_wusable (hL.wusable + (offv + szv - q)))
        (by decide) (hL.set_num_binary nbP).slice_wusable
        ((hL.set_num_binary nbP).set_wusable_toBytes (hL.wusable + (offv + szv - q))) hmW'
        fun mU hmU => ?_
    have hsliceC := denseWatchSliceOk_relocate
      (fun k hk => hprefC (offv.toNat + k) (Nat.le_add_right _ _) (Nat.lt_sub_iff_add_lt'.mp hk))
      hprefP
    let wu' := hL.wusable + (offv + szv - q)
    let wvec' := vsL.watch_vec.set (2 * l.toNat + 1) ((q - offv).setWidth 32)
    let hU := (hL.set_num_binary nbP).set_wusable wu'
    let vsU := { vsL with watch_vec := wvec', watch_stk := wstkC, lit_mark := lmC, flags := flP }
    have hstU := dedup_after_shrink_state q.toNat (nbP := nbP) (wu' := wu') (wvec' := wvec')
      hfrL hwlL harL hbL hlenL hwL hdm0 hl_ltL h2l1_lt
      (by dsimp only [wvec']; rw [dd_qsub32 hoff_q, hoff_n])
      (hoff_n ▸ hoff_q) (by rw [hend_n, hoff_n, hsz_n] at hq_end; exact hq_end)
      (hmvL.symm ▸ hflP) (hmvL.symm ▸ hlmC) (hwcL.symm ▸ hwsC)
      (fun idx hidx => houtC idx (by dsimp only [Arg.val]; rw [hend_n, hoff_n, hsz_n]; exact hidx))
      (hoff_n ▸ hsliceC)
    dsimp only at hstU
    have hmU_pack : (Eq (hU.At hp) ⋆ ArrSet hU dedupBinsArrs vsU ⋆ R) mU :=
      dedupMem_pack_upd hcfgL hmU
    have hlmU : LitMarksClear hU.max_vars.toNat vsU.lit_mark := hmvL.symm ▸ hlm_clear
    refine wp_join_state0 (α := FullHdr × ArrVals)
      (fun s mA => DedupOuterInv F0 F_cur hp h0 vs0 R (l + 1#64) s.1 s.2 mA)
      (fun _ s mA hinvA => by
        rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ihL (l + 1#64, s.1, s.2) mA
          (hl1_n ▸ Nat.sub_lt_sub_left hl_lt (Nat.lt_succ_self _)) hinvA)
      (fun _ hJA => dd_assign_step_wp (hU := hU) (vsU := vsU) hAssign hl_lt hl1_n hl_ltL hstU
        hlmU hulP hmU_pack (fun hA vsA m' hinv => hJA (hA, vsA) m' hinv) hQ)

end LeanQbe.T.Examples.Kissat.Proofs.Forward
