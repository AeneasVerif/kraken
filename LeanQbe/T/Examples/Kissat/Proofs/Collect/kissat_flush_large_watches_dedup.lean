/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# WP Soundness Proof for `kissat_flush_large_watches_dedup`
(`Proofs.Collect.kissat_flush_large_watches_dedup`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head FC.Ext
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec`, Separation & Generic `FC.Head` Micro-Kit -/

private theorem fld_lt_2p64 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem fld_2mul_lt64 {n : Nat} (h : n < 2 * dimacsBound) : 2 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)) (by decide)
private theorem fld_4mul_lt64 {n : Nat} (h : n < 2 * dimacsBound) : 4 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 4)) (by decide)
private theorem fld_2l_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : 2 * l < 4 * mv :=
  (Nat.mul_assoc 2 2 mv).symm ▸
    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)) (by decide)
private theorem fld_2l1_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem fld_2l_idx {l : Nat} (h : 2 * l + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l := by
  have hl : l < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left l (by decide)) (Nat.lt_of_succ_lt h)
  rw [Common.bv64_shl1_nat_toNat (by rw [bv64_ofNat_toNat hl]; exact Nat.lt_of_succ_lt h),
    bv64_ofNat_toNat hl]
private theorem fld_2l1_idx {l : Nat} (h : 2 * l + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1 := by
  have hl : l < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left l (by decide)) (Nat.lt_of_succ_lt h)
  rw [Common.bv64_shl1_nat_add1_toNat (by rw [bv64_ofNat_toNat hl]; exact h), bv64_ofNat_toNat hl]
private theorem fld_l_div2_toNat {l : Nat} (h : l < 2 ^ 64) :
    (BitVec.ofNat 64 l >>> (1 : Nat)).toNat = l / 2 := by
  rw [bv64_ushr1_nat_toNat, bv64_ofNat_toNat h]
private theorem fld_u32_div2_toNat (x : BitVec 32) :
    ((x >>> (1 : Nat)).setWidth 64).toNat = x.toNat / 2 := by
  rw [Common.bv32_setWidth64_toNat, Common.bv32_shr1_toNat]
private theorem fld_zext64_eq {x : BitVec 32} {n : Nat} (hx : x.toNat = n) :
    x.setWidth 64 = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by
    rw [Common.bv32_setWidth64_toNat, hx,
      bv64_ofNat_toNat (hx ▸ Nat.lt_trans x.isLt (by decide))])
private theorem fld_sum64_toNat (a b : BitVec 32) :
    (a.setWidth 64 + b.setWidth 64).toNat = a.toNat + b.toNat :=
  Common.bv32_set64_sum_toNat (Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide))
private theorem fld_sub_trunc32 {q off : Nat} (hq64 : q < 2 ^ 64) (hoq : off ≤ q)
    (hsz32 : q - off < 2 ^ 32) :
    (BitVec.ofNat 64 q - BitVec.ofNat 64 off).setWidth 32 = BitVec.ofNat 32 (q - off) := by
  have hof64 : off < 2 ^ 64 := Nat.lt_of_le_of_lt hoq hq64
  have hsub : (BitVec.ofNat 64 q - BitVec.ofNat 64 off).toNat = q - off := by
    rw [bv64_sub_toNat (by rw [bv64_ofNat_toNat hof64, bv64_ofNat_toNat hq64]; exact hoq),
      bv64_ofNat_toNat hq64, bv64_ofNat_toNat hof64]
  exact BitVec.eq_of_toNat_eq (by
    rw [bv64_setWidth32_toNat (hsub ▸ hsz32), hsub, bv32_ofNat_toNat hsz32])
private theorem fld_addr1 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (1 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.one_mul, ← hn, Nat.mod_eq_of_lt idx.isLt])
private theorem fld_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem fld_or_elimC_mask (x : BitVec 32) :
    ((x ||| 0x00000010#32) &&& ~~~flElimCBit) = (x &&& ~~~flElimCBit) := by
  unfold flElimCBit
  rw [BitVec.and_or_distrib_right,
    show (0x00000010#32 &&& ~~~0x00000010#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero]

section Sep
variable {A B C D E H F L W1 W2 W3 R : Mem 64 → Prop} {m : Mem 64}
private theorem sep_rot2 (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem sep_rot3 (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot2) h)
private theorem sep_unrot3 (h : (C ⋆ (A ⋆ (B ⋆ R))) m) : (A ⋆ (B ⋆ (C ⋆ R))) m :=
  sep_mono_r (fun _ => sep_rot2) (sep_rot2 h)
private theorem sep_rot4 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot3) h)
private theorem sep_unrot4 (h : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m :=
  sep_mono_r (fun _ => sep_unrot3) (sep_rot2 h)
private theorem sep_rot5 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) :
    (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m := sep_rot2 (sep_mono_r (fun _ => sep_rot4) h)
private theorem sep_unrot5 (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m := sep_mono_r (fun _ => sep_unrot4) (sep_rot2 h)
private theorem sep_defrag_pre (hm : (H ⋆ (F ⋆ (L ⋆ (W1 ⋆ (W2 ⋆ (W3 ⋆ R)))))) m) :
    (H ⋆ (W1 ⋆ (W2 ⋆ W3)) ⋆ (F ⋆ L ⋆ R)) m := by
  rw [← sep_assoc W2 W3 R, ← sep_assoc W1 (W2 ⋆ W3) R, ← sep_assoc F L] at hm
  have h1 := sep_mono_r (fun _ => sep_rot2) hm
  rwa [← sep_assoc H, sep_assoc F L R, ← sep_assoc F L R] at h1
private theorem sep_defrag_post (hm : (H ⋆ (W1 ⋆ (W2 ⋆ W3)) ⋆ (F ⋆ L ⋆ R)) m) :
    (H ⋆ (F ⋆ (L ⋆ (W1 ⋆ (W2 ⋆ W3)))) ⋆ R) m := by
  rw [sep_assoc H, sep_assoc F L R, ← sep_assoc F L R] at hm
  have h1 := sep_mono_r (fun _ => sep_rot2) hm
  rw [sep_assoc F L, sep_assoc W1 (W2 ⋆ W3) R, sep_assoc W2 W3 R] at h1
  rwa [sep_assoc H, sep_assoc, sep_assoc, sep_assoc, sep_assoc]
end Sep

private def FldMem (hp : BitVec 64) (h : FullHdr) (wu nb : BitVec 64)
    (fl : List (BitVec 32)) (lm : List (BitVec 8))
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (((h.set_wusable wu).set_num_binary nb).At hp) ⋆
    (array (t := i32) h.flags fl ⋆ (array (t := i8) h.lit_mark lm ⋆
      (array (t := i32) h.watch_vec wvec ⋆ (array (t := i32) h.watch_stk wstk ⋆
        (array (t := i32) h.wsort wsort ⋆ R)))))

private theorem fld_arrSet_dedup_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h collectFlushLargeDedupArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ (array (t := i8) h.lit_mark vs.lit_mark ⋆
        (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
          array (t := i32) h.wsort vs.wsort)))) := by
  rw [collectFlushLargeDedupArrs, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons,
    ArrSet.cons, ArrSet.nil, sep_emp]; rfl

private theorem fld_arrSet_push_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h watchPushArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort)) := by
  rw [watchPushArrs, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]; rfl

private theorem fldMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h collectFlushLargeDedupArrs vs ⋆ R) m) :
    FldMem hp h h.wusable h.num_binary vs.flags vs.lit_mark vs.watch_vec vs.watch_stk vs.wsort
      R m := by
  rw [fld_arrSet_dedup_eq, sep_assoc (Eq (h.At hp)), sep_assoc, sep_assoc, sep_assoc,
    sep_assoc] at hm; exact hm

private theorem fldMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wu nb : BitVec 64} {fl : List (BitVec 32)} {lm : List (BitVec 8)}
    {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FldMem hp h wu nb fl lm wvec wstk wsort R m) :
    (Eq ((collectFlushHdr h h.wlen wu nb).At hp) ⋆
      ArrSet (collectFlushHdr h h.wlen wu nb) collectFlushLargeDedupArrs
        (((((vs.set .flags fl).set .lit_mark lm).set .watch_vec wvec).set .watch_stk wstk).set
          .wsort wsort) ⋆ R) m := by
  rw [fld_arrSet_dedup_eq, sep_assoc (Eq _), sep_assoc, sep_assoc, sep_assoc, sep_assoc]; exact hm

private theorem fldMem_to_defrag_pre {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wu nb : BitVec 64} {fl : List (BitVec 32)} {lm : List (BitVec 8)}
    {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FldMem hp h wu nb fl lm wvec wstk wsort R m) :
    let hPre := (h.set_wusable wu).set_num_binary nb
    let vsPre := ((((vs.set .flags fl).set .lit_mark lm).set .watch_vec wvec).set
      .watch_stk wstk).set .wsort wsort
    (Eq (hPre.At hp) ⋆ ArrSet hPre watchPushArrs vsPre ⋆
      (array (t := i32) hPre.flags vsPre.flags ⋆ array (t := i8) hPre.lit_mark vsPre.lit_mark ⋆
        R)) m := by
  dsimp only; rw [fld_arrSet_push_eq]; exact sep_defrag_pre hm

private theorem fldMem_of_defrag_post {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wu nb wlen' : BitVec 64} {fl : List (BitVec 32)} {lm : List (BitVec 8)}
    {wvec wstk wsort wvec' wstk' wsort' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : let hPre := (h.set_wusable wu).set_num_binary nb
      let vsPre := ((((vs.set .flags fl).set .lit_mark lm).set .watch_vec wvec).set
        .watch_stk wstk).set .wsort wsort
      (Eq ((defragHdr hPre wlen').At hp) ⋆ ArrSet (defragHdr hPre wlen') watchPushArrs
        (((vsPre.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆
        (array (t := i32) hPre.flags vsPre.flags ⋆ array (t := i8) hPre.lit_mark vsPre.lit_mark ⋆
          R)) m) :
    let hPost := collectFlushHdr h wlen' 0#64 nb
    let vsPost := ((((vs.set .flags fl).set .lit_mark lm).set .watch_vec wvec').set
      .watch_stk wstk').set .wsort wsort'
    (Eq (hPost.At hp) ⋆ ArrSet hPost collectFlushLargeDedupArrs vsPost ⋆ R) m := by
  dsimp only at hm ⊢; rw [fld_arrSet_push_eq] at hm; rw [fld_arrSet_dedup_eq]
  exact sep_defrag_post hm

private theorem fld_arrLensOk {h h' : FullHdr} {vs : ArrVals} (hc : h.CfgEq h')
    {fl : List (BitVec 32)} {lm : List (BitVec 8)} {wvec wstk wsort : List (BitVec 32)}
    (hfl : fl.length = h.max_vars.toNat) (hlm : lm.length = 2 * h.max_vars.toNat)
    (hwv : wvec.length = 4 * h.max_vars.toNat) (hws : wstk.length = h.wcap.toNat)
    (hwsrt : wsort.length = 2 * h.max_vars.toNat) :
    ArrLensOk h' collectFlushLargeDedupArrs
      (((((vs.set .flags fl).set .lit_mark lm).set .watch_vec wvec).set .watch_stk wstk).set
        .wsort wsort) := by
  intro a ha; rw [expectedArrLen_congr_hdr hc]
  simp only [collectFlushLargeDedupArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact hfl
  · exact hlm
  · exact hwv
  · exact hws
  · exact hwsrt

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

private theorem fld_hdr_slice {h0 : FullHdr} {hp : BitVec 64} {R0 : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h0.At hp) ⋆ R0) m) :
    (cell64 (hp + BitVec.ofNat 64 off) val ⋆ (bytes hp (h0.toBytes.take off) ⋆
      bytes (hp + BitVec.ofNat 64 (off + 8)) (h0.toBytes.drop (off + 8)) ⋆ R0)) m := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h0.toBytes ⋆ R0) m := hm
  rw [hsp, sep_assoc] at hm1; exact hm1

private theorem fld_ld_hdr {h0 : FullHdr} {hp : BitVec 64} {R0 : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h0.At hp) ⋆ R0) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (wp_load_cell64 (fld_hdr_slice hoff hslice hm) hk)

private theorem fld_st_hdr {h0 h1 : FullHdr} {hp : BitVec 64} {R0 : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h0.toBytes.drop (off + 8) =
      h1.toBytes) (hm : (Eq (h0.At hp) ⋆ R0) m)
    (hk : ∀ m', (Eq (h1.At hp) ⋆ R0) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m :=
  head_wp_add rfl rfl (wp_store_cell64 (fld_hdr_slice hoff hslice hm) fun m' hm' => hk m' <| by
    have hbl := FullHdr.toBytes_length h0; show (bytes hp h1.toBytes ⋆ R0) m'
    rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.val.toInt) off 8
      (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide)), sep_assoc]; exact hm')

private theorem fld_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.fst, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl hk

private theorem fld_lshr1_64 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (x >>> (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s =>
      .let_ (Op.mk (.lshr i64) (.var x, .var s.fst, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl rfl hk

private theorem fld_addr4_let {base idx : BitVec 64} {n : Nat}
    {k : Tup Val [i64] → Expr Val Cont []} (hn : idx.toNat = n)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (4 * n), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
  head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <| (fld_addr4 hn).symm ▸ hk

private theorem fld_ld_ar {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {R0 : Mem 64 → Prop} {k : Val i32 → Expr Val Cont []} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R0) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p => .load i32 (.var p.fst) k) m :=
  fld_addr4_let hn <| wp_load_array (t := i32) (by decide) rfl hlt hm hk

private theorem fld_st_ar {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {R0 : Mem 64 → Prop} {k : Expr Val Cont []} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R0) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R0) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .store (t := i32) v (.var p.fst) k) m :=
  fld_addr4_let hn <| wp_store_array (t := i32) (by decide) rfl hlt hm hk

private theorem fld_ld_i8 {base idx : BitVec 64} {xs : List (BitVec 8)} {n : Nat}
    {R0 : Mem 64 → Prop} {k : Val i8 → Expr Val Cont []} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i8) base xs ⋆ R0) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .load i8 (.var p.fst) k) m :=
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide) (fld_addr1 hn) hlt hm hk

private theorem fld_st_i8 {base idx : BitVec 64} {xs : List (BitVec 8)} {n : Nat}
    {v32 : BitVec 32} {R0 : Mem 64 → Prop} {k : Expr Val Cont []} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i8) base xs ⋆ R0) m)
    (hk : ∀ m', (array (t := i8) base (xs.set n (v32.setWidth 8)) ⋆ R0) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .let_ (Op.mk (.trunc 32 8) (.imm v32, ())) fun v =>
      .store (t := i8) (.var v.fst) (.var p.fst) k) m :=
  head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
  wp_store_array (t := i8) (by decide) (fld_addr1 hn) hlt hm hk

private theorem fld_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem fld_jnz_ugt_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem fld_jnz_eq {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem fld_jnz_eq_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem fld_jnz_ne_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem fld_jump_add1 {n : Nat} {J : Cont [i64]} (hJ : J (BitVec.ofNat 64 (n + 1), ()) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 n), .imm 1, ())) fun p =>
      .jump J (.var p.fst, ())) m :=
  head_wp_add (va := BitVec.ofNat 64 n) (vb := 1#64) rfl rfl <| head_wp_jump rfl
    (by dsimp only [vals, Arg.val]; exact congrArg (·, ()) (BitVec.ofNat_add n 1).symm) hJ

end HeadKit

/-! ## 1. Balanced Invariants & Pure Preservation Lemmas -/

private def FlagsOkInv (n : Nat) (fl vs_fl : List (BitVec 32)) : Prop :=
  ∀ v < n, (fl[v]?.getD 0#32 &&& ~~~flElimCBit) = (vs_fl[v]?.getD 0#32 &&& ~~~flElimCBit)
private def LmZeroInv (z : Nat) (lm : List (BitVec 8)) : Prop :=
  ∀ i < z, lm[i]?.getD 0#8 = 0#8
private def LmTailInv (nlits : Nat) (lm vs_lm : List (BitVec 8)) : Prop :=
  ∀ i, nlits ≤ i → lm[i]? = vs_lm[i]?
private def LmWitInv (nlits lo hi : Nat) (lm : List (BitVec 8)) (wstk : List (BitVec 32)) : Prop :=
  ∀ i < nlits, lm[i]?.getD 0#8 ≠ 0#8 →
    ∃ j, lo ≤ j ∧ j < hi ∧ (wstk[j]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = i
private def SliceOutInv (a b : Nat) (xs xs0 : List (BitVec 32)) : Prop :=
  ∀ idx, idx < a ∨ b ≤ idx → xs[idx]? = xs0[idx]?
private def BinPrefInv (F_cur : List (List Nat)) (cv : Nat) (wstk wvec : List (BitVec 32))
    (l : Nat) : Prop :=
  ∀ j < l, BinOnlyWatchSliceOk F_cur cv wstk j (watchOff wvec j) (watchSize wvec j)

private def FldPost (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals)
    (R : Mem 64 → Prop) (Q : Post []) : Prop :=
  ∀ (fl' : List (BitVec 32)) (lm' : List (BitVec 8))
    (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
    let h' := collectFlushHdr h wlen' wu' nb'
    let vs' := ((((vs.set .flags fl').set .lit_mark lm').set .watch_vec wvec').set .watch_stk
      wstk').set .wsort wsort'
    WatchHdrBounds h' → ArrLensOk h' collectFlushLargeDedupArrs vs' →
    BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
    FlagsOkInv h.max_vars.toNat fl' vs.flags → LmZeroInv (2 * h.cur_vars.toNat) lm' →
    LmTailInv (2 * h.cur_vars.toNat) lm' vs.lit_mark →
    (Eq (h'.At hp) ⋆ ArrSet h' collectFlushLargeDedupArrs vs' ⋆ R) m' → Q () m'

private def FldLInv (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat)
    (ar : List (BitVec 32)) (vs : ArrVals) (R : Mem 64 → Prop)
    (l : Nat) (fl : List (BitVec 32)) (lm : List (BitVec 8))
    (wvec wstk : List (BitVec 32)) (wu nb : BitVec 64) (m : Mem 64) : Prop :=
  FldMem hp h wu nb fl lm wvec wstk vs.wsort R m ∧
  ((l ≤ 2 * h.cur_vars.toNat ∧ fl.length = h.max_vars.toNat ∧ lm.length = 2 * h.max_vars.toNat) ∧
   (wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat)) ∧
  ((ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk ∧
    BinPrefInv F_cur h.cur_vars.toNat wstk wvec l) ∧
   (FlagsOkInv h.max_vars.toNat fl vs.flags ∧
    LmZeroInv (2 * h.cur_vars.toNat) lm ∧ LmTailInv (2 * h.cur_vars.toNat) lm vs.lit_mark))

private def FldLState (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat)
    (ar : List (BitVec 32)) (vs : ArrVals) (R : Mem 64 → Prop) (l : Nat) (m : Mem 64) : Prop :=
  ∃ fl lm wvec wstk wu nb, FldLInv hp h F_cur alen ar vs R l fl lm wvec wstk wu nb m

private def FldPInv (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat)
    (ar : List (BitVec 32)) (vs : ArrVals) (R : Mem 64 → Prop)
    (wvec wstk : List (BitVec 32)) (wu : BitVec 64) (l off sz p q : Nat) (nb1 : BitVec 64)
    (fl1 : List (BitVec 32)) (lm1 : List (BitVec 8)) (wstk1 : List (BitVec 32))
    (m1 : Mem 64) : Prop :=
  FldMem hp h wu nb1 fl1 lm1 wvec wstk1 vs.wsort R m1 ∧
  ((off ≤ q ∧ q ≤ p ∧ p ≤ off + sz) ∧
   (fl1.length = h.max_vars.toNat ∧ lm1.length = 2 * h.max_vars.toNat ∧
    wstk1.length = h.wcap.toNat)) ∧
  ((FlagsOkInv h.max_vars.toNat fl1 vs.flags ∧
    LmWitInv (2 * h.cur_vars.toNat) off q lm1 wstk1 ∧
    LmTailInv (2 * h.cur_vars.toNat) lm1 vs.lit_mark) ∧
   (SliceOutInv off p wstk1 wstk ∧
    ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar wstk1
      l p (off + sz - p) ∧
    BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off)))

private def FldPState (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat)
    (ar : List (BitVec 32)) (vs : ArrVals) (R : Mem 64 → Prop)
    (wvec wstk : List (BitVec 32)) (wu : BitVec 64) (l off sz p q : Nat) (m1 : Mem 64) : Prop :=
  ∃ nb1 fl1 lm1 wstk1, FldPInv hp h F_cur alen ar vs R wvec wstk wu l off sz p q nb1 fl1 lm1
    wstk1 m1

private theorem fld_fl_or_pres {n v : Nat} {fl fl0 : List (BitVec 32)}
    (hv : v < fl.length) (hfl : FlagsOkInv n fl fl0) :
    FlagsOkInv n (fl.set v (fl[v]'hv ||| 0x00000010#32)) fl0 := by
  intro i hi; by_cases hiv : i = v
  · subst hiv; rw [List.getElem?_set_self hv, Option.getD_some, fld_or_elimC_mask]
    have hget : fl[i]?.getD 0#32 = fl[i]'hv := by rw [List.getElem?_eq_getElem hv, Option.getD_some]
    rw [← hget]; exact hfl i hi
  · rw [List.getElem?_set_ne (Ne.symm hiv)]; exact hfl i hi

private theorem fld_lm_wit_push {n off q : Nat} {w0 : BitVec 32}
    {lm : List (BitVec 8)} {wstk : List (BitVec 32)} (hq_w : q < wstk.length)
    (hwit : LmWitInv n off q lm wstk) (hoq : off ≤ q) :
    LmWitInv n off (q + 1) (lm.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8) (wstk.set q w0) := by
  intro i hi hnz; let ot := (w0 &&& 0x7FFFFFFF#32).toNat
  by_cases hiot : i = ot
  · subst hiot; refine ⟨q, hoq, Nat.lt_succ_self q, ?_⟩
    rw [List.getElem?_set_self hq_w, Option.getD_some]
  · dsimp only [ot] at hiot; rw [List.getElem?_set_ne (Ne.symm hiot)] at hnz
    obtain ⟨j, hj1, hj2, hjeq⟩ := hwit i hi hnz
    refine ⟨j, hj1, Nat.lt_succ_of_lt hj2, ?_⟩
    rw [List.getElem?_set_ne (Nat.ne_of_gt hj2)]; exact hjeq

private theorem fld_lm_wit_zero_step {nlits c q : Nat} {ot : BitVec 32}
    {lmC : List (BitVec 8)} {wstk1 : List (BitVec 32)}
    (hc_w : c < wstk1.length) (hot_w : ot.toNat < lmC.length)
    (hceq : (wstk1[c]'hc_w &&& 0x7FFFFFFF#32) = ot) (hwit : LmWitInv nlits c q lmC wstk1) :
    LmWitInv nlits (c + 1) q (lmC.set ot.toNat 0#8) wstk1 := by
  intro i hi hnz; by_cases hiot : i = ot.toNat
  · subst hiot; rw [List.getElem?_set_self hot_w, Option.getD_some] at hnz; exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hiot)] at hnz
    obtain ⟨j, hj1, hj2, hjeq⟩ := hwit i hi hnz
    have hjc : j ≠ c := fun he => by
      subst he; rw [List.getElem?_eq_getElem hc_w, Option.getD_some, hceq] at hjeq
      exact hiot hjeq.symm
    exact ⟨j, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hj1 (Ne.symm hjc)), hj2, hjeq⟩

private theorem fld_lm_wit_skip_step {nlits c q : Nat} {ot : BitVec 32}
    {lmC : List (BitVec 8)} {wstk1 : List (BitVec 32)}
    (hc_w : c < wstk1.length) (hot_ge : nlits ≤ ot.toNat)
    (hceq : (wstk1[c]'hc_w &&& 0x7FFFFFFF#32) = ot) (hwit : LmWitInv nlits c q lmC wstk1) :
    LmWitInv nlits (c + 1) q lmC wstk1 := by
  intro i hi hnz; obtain ⟨j, hj1, hj2, hjeq⟩ := hwit i hi hnz
  have hjc : j ≠ c := fun he => by
    subst he; rw [List.getElem?_eq_getElem hc_w, Option.getD_some, hceq] at hjeq
    exact Nat.not_lt.mpr hot_ge (hjeq ▸ hi)
  exact ⟨j, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hj1 (Ne.symm hjc)), hj2, hjeq⟩

private theorem fld_lm_zero_step {z : Nat} {lm : List (BitVec 8)}
    (hz_w : z < lm.length) (hdone : LmZeroInv z lm) : LmZeroInv (z + 1) (lm.set z 0#8) :=
  fun i hi => by
    by_cases hiz : i = z
    · subst hiz; rw [List.getElem?_set_self hz_w]; rfl
    · rw [List.getElem?_set_ne (Ne.symm hiz)]
      exact hdone i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hiz)

private theorem fld_lm_tail_set {n z : Nat} {v : BitVec 8} {lm vs_lm : List (BitVec 8)}
    (hz : z < n) (htail : LmTailInv n lm vs_lm) : LmTailInv n (lm.set z v) vs_lm := fun i hi => by
  rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hz hi))]; exact htail i hi

private theorem fld_out_set {a b k : Nat} {v : BitVec 32} {xs xs0 : List (BitVec 32)}
    (hk : a ≤ k ∧ k < b) (hout : SliceOutInv a b xs xs0) : SliceOutInv a b (xs.set k v) xs0 :=
  fun idx hi => by
    rw [List.getElem?_set_ne (hi.elim
      (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hk.1))
      (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le hk.2 h2)))]
    exact hout idx hi

private theorem fld_lm_wit_done {nlits q : Nat} {lmC : List (BitVec 8)}
    {wstk1 : List (BitVec 32)} (hwit : LmWitInv nlits q q lmC wstk1) : LmZeroInv nlits lmC :=
  fun i hi => by
    by_cases hnz : lmC[i]?.getD 0#8 = 0#8
    · exact hnz
    · obtain ⟨_, hj1, hj2, _⟩ := hwit i hi hnz; exact absurd hj2 (Nat.not_lt.mpr hj1)

private theorem fld_modeWatch_relocate {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem : Nat}
    (h : ModeWatchSliceOk dense F_cur cv al ar wstk lit p rem)
    (hw : ∀ k < rem, wstk'[p + k]? = wstk[p + k]?) :
    ModeWatchSliceOk dense F_cur cv al ar wstk' lit p rem := by
  cases dense <;> simp only [ModeWatchSliceOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact fb_watchSliceOk_relocate hw h
  · exact fb_denseWatchSliceOk_relocate hw h

/-! ## 2. Factored AST Chunks (`func_wp_eq` + Lazy `dsimp`) & Modular WP Proofs -/

private def fldDefragTailExpr (hp : Val i64) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ => .ret ()) .nil) fun Jif =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 464, ())) fun p1 => .load i64 (.var p1.fst) fun wu =>
    .let_ (Op.mk (.mul i64) (.var wu, .imm 4, ())) fun wu4 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 56, ())) fun p2 => .load i64 (.var p2.fst) fun wl =>
    .let_ (Op.mk (.mul i64) (.var wl, .imm 3, ())) fun wl3 =>
    .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var wu4.fst, .var wl3.fst, ())) fun c =>
    .jnz (.var c.fst)
      (.call (as := [i64]) (bs := []) "kissat_defrag_vectors_impl" (.var hp, ())
        fun _ => .jump Jif.fst ()) (.jump Jif.fst ())) .nil) fun Jd =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 56, ())) fun p1 => .load i64 (.var p1.fst) fun wl1 =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var wl1, .imm 262144, ())) fun c1 =>
  .jnz (.var c1.fst) (.jump Jd.fst ())
    (.let_ (Op.mk (.add i64) (.var hp, .imm 56, ())) fun p2 => .load i64 (.var p2.fst) fun wl2 =>
    .let_ (Op.mk (.mul i64) (.var wl2, .imm 4, ())) fun wl4 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 40, ())) fun p3 => .load i64 (.var p3.fst) fun wc =>
    .let_ (Op.mk (.mul i64) (.var wc, .imm 3, ())) fun wc3 =>
    .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var wl4.fst, .var wc3.fst, ())) fun c2 =>
    .jnz (.var c2.fst) (.jump Jd.fst ()) (.jump Jif.fst ()))

private def fldPBinFlExpr (hp flPtr l64 : Val i64) (ot : Val i32) (Js : Cont []) :
    Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
    .let_ (Op.mk (.lshr i64) (.var l64, .var s1.fst, ())) fun i1 =>
    .let_ (Op.mk (.mul i64) (.var i1.fst, .imm 4, ())) fun o1 =>
    .let_ (Op.mk (.add i64) (.var flPtr, .var o1.fst, ())) fun a1 =>
    .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s2 =>
    .let_ (Op.mk (.lshr i64) (.var l64, .var s2.fst, ())) fun i2 =>
    .let_ (Op.mk (.mul i64) (.var i2.fst, .imm 4, ())) fun o2 =>
    .let_ (Op.mk (.add i64) (.var flPtr, .var o2.fst, ())) fun a2 =>
    .load i32 (.var a2.fst) fun ld1 => .let_ (Op.mk (.or i32) (.var ld1, .imm 16, ())) fun v1 =>
    .store (t := i32) (.var v1.fst) (.var a1.fst)
      (.let_ (Op.mk (.lshr i32) (.var ot, .imm 1, ())) fun j1 =>
      .let_ (Op.mk (.zext 32 64) (.var j1.fst, ())) fun z1 =>
      .let_ (Op.mk (.mul i64) (.var z1.fst, .imm 4, ())) fun q1 =>
      .let_ (Op.mk (.add i64) (.var flPtr, .var q1.fst, ())) fun r1 =>
      .let_ (Op.mk (.lshr i32) (.var ot, .imm 1, ())) fun j2 =>
      .let_ (Op.mk (.zext 32 64) (.var j2.fst, ())) fun z2 =>
      .let_ (Op.mk (.mul i64) (.var z2.fst, .imm 4, ())) fun q2 =>
      .let_ (Op.mk (.add i64) (.var flPtr, .var q2.fst, ())) fun r2 =>
      .load i32 (.var r2.fst) fun ld2 => .let_ (Op.mk (.or i32) (.var ld2, .imm 16, ())) fun v2 =>
      .store (t := i32) (.var v2.fst) (.var r1.fst) (.jump Js ()))) .nil) fun Jnb =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 504, ())) fun p8 => .load i64 (.var p8.fst) fun nb =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var nb, .imm 0, ())) fun c4 =>
  .jnz (.var c4.fst)
    (.let_ (Op.mk (.add i64) (.var hp, .imm 504, ())) fun p9 =>
    .load i64 (.var p9.fst) fun nb2 => .let_ (Op.mk (.sub i64) (.var nb2, .imm 1, ())) fun nb3 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 504, ())) fun p10 =>
    .store (t := i64) (.var nb3.fst) (.var p10.fst) (.jump Jnb.fst ())) (.jump Jnb.fst ())

private def fldPBinDedupExpr (hp nlits flPtr lmPtr l64 q64 : Val i64) (ot : Val i32)
    (Jbin : Cont [i64]) (Jelse : Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var ot, ())) fun p1 =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p1.fst, .var nlits, ())) fun c1 =>
  .jnz (.var c1.fst)
    (.let_ (Op.mk (.zext 32 64) (.var ot, ())) fun p2 =>
    .let_ (Op.mk (.add i64) (.var lmPtr, .var p2.fst, ())) fun p3 =>
    .load i8 (.var p3.fst) fun ld =>
    .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p4 =>
    .let_ (Op.mk (.zext 8 32) (.var ld, ())) fun p5 =>
    .let_ (Op.mk (.zext 8 32) (.var p4.fst, ())) fun p6 =>
    .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p5.fst, .var p6.fst, ())) fun c2 =>
    .jnz (.var c2.fst)
      (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jbin (.var q64, ())) .nil) fun Js =>
      .let_ (Op.mk (.zext 32 64) (.var ot, ())) fun p7 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var l64, .var p7.fst, ())) fun c3 =>
      .jnz (.var c3.fst) (fldPBinFlExpr hp flPtr l64 ot Js.fst) (.jump Js.fst ()))
      (.jump Jelse ())) (.jump Jelse ())

private def fldPKeepExpr (nlits wstkPtr lmPtr q64 : Val i64) (w0 ot : Val i32)
    (Jbin : Cont [i64]) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ (Op.mk (.mul i64) (.var q64, .imm 4, ())) fun oq =>
    .let_ (Op.mk (.add i64) (.var wstkPtr, .var oq.fst, ())) fun aq =>
    .store (t := i32) (.var w0) (.var aq.fst)
      (.let_ (Op.mk (.add i64) (.var q64, .imm 1, ())) fun q1 =>
      .jump Jbin (.var q1.fst, ()))) .nil) fun Jk =>
  .let_ (Op.mk (.zext 32 64) (.var ot, ())) fun oz =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var oz.fst, .var nlits, ())) fun c3 =>
  .jnz (.var c3.fst)
    (.let_ (Op.mk (.zext 32 64) (.var ot, ())) fun oz2 =>
    .let_ (Op.mk (.add i64) (.var lmPtr, .var oz2.fst, ())) fun al =>
    .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun v1 =>
    .store (t := i8) (.var v1.fst) (.var al.fst) (.jump Jk.fst ())) (.jump Jk.fst ())

private def fldWvecUpdExpr (hp wvecPtr l64 q64 off64 end64 : Val i64) (J0 : Cont [i64]) :
    Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 464, ())) fun p1 => .load i64 (.var p1.fst) fun wu =>
    .let_ (Op.mk (.sub i64) (.var end64, .var q64, ())) fun d =>
    .let_ (Op.mk (.add i64) (.var wu, .var d.fst, ())) fun wu' =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 464, ())) fun p2 =>
    .store (t := i64) (.var wu'.fst) (.var p2.fst)
      (.let_ (Op.mk (.add i64) (.var l64, .imm 1, ())) fun l1 =>
      .jump J0 (.var l1.fst, ()))) .nil) fun Jw =>
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var q64, .var off64, ())) fun ce =>
  .jnz (.var ce.fst)
    (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
    .let_ (Op.mk (.shl i64) (.var l64, .var s1.fst, ())) fun i1 =>
    .let_ (Op.mk (.mul i64) (.var i1.fst, .imm 4, ())) fun o1 =>
    .let_ (Op.mk (.add i64) (.var wvecPtr, .var o1.fst, ())) fun a1 =>
    .store (t := i32) (.imm 0) (.var a1.fst)
      (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s2 =>
      .let_ (Op.mk (.shl i64) (.var l64, .var s2.fst, ())) fun i2 =>
      .let_ (Op.mk (.add i64) (.var i2.fst, .imm 1, ())) fun i3 =>
      .let_ (Op.mk (.mul i64) (.var i3.fst, .imm 4, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (.var wvecPtr, .var o2.fst, ())) fun a2 =>
      .store (t := i32) (.imm 0) (.var a2.fst) (.jump Jw.fst ())))
    (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
    .let_ (Op.mk (.shl i64) (.var l64, .var s1.fst, ())) fun i1 =>
    .let_ (Op.mk (.add i64) (.var i1.fst, .imm 1, ())) fun i2 =>
    .let_ (Op.mk (.mul i64) (.var i2.fst, .imm 4, ())) fun o1 =>
    .let_ (Op.mk (.add i64) (.var wvecPtr, .var o1.fst, ())) fun a1 =>
    .let_ (Op.mk (.sub i64) (.var q64, .var off64, ())) fun d =>
    .let_ (Op.mk (.trunc 64 32) (.var d.fst, ())) fun d32 =>
    .store (t := i32) (.var d32.fst) (.var a1.fst) (.jump Jw.fst ()))

private def fldKLoopExpr (hp wvecPtr wstkPtr l64 q64 off64 end64 : Val i64) (J0 : Cont [i64]) :
    Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun Js3 => .cons (fun pk =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var pk.fst, .var end64, ())) fun ck =>
    .jnz (.var ck.fst)
      (.let_ (Op.mk (.mul i64) (.var pk.fst, .imm 4, ())) fun ok =>
      .let_ (Op.mk (.add i64) (.var wstkPtr, .var ok.fst, ())) fun ak =>
      .store (t := i32) (.imm 4294967295) (.var ak.fst)
        (.let_ (Op.mk (.add i64) (.var pk.fst, .imm 1, ())) fun k1 =>
        .jump Js3.fst (.var k1.fst, ())))
      (fldWvecUpdExpr hp wvecPtr l64 q64 off64 end64 J0)) .nil) fun Js3 =>
  .jump Js3.fst (.var q64, ())

private def fldCLoopExpr (hp nlits wvecPtr wstkPtr lmPtr l64 q64 off64 end64 : Val i64)
    (J0 : Cont [i64]) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun Js2 => .cons (fun p =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .var q64, ())) fun c1 =>
    .jnz (.var c1.fst)
      (.let_ (Op.mk (.mul i64) (.var p.fst, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var wstkPtr, .var o.fst, ())) fun a =>
      .load i32 (.var a.fst) fun w =>
      .let_ (Op.mk (.and i32) (.var w, .imm 2147483647, ())) fun ot =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
        .let_ (Op.mk (.add i64) (.var p.fst, .imm 1, ())) fun c' =>
        .jump Js2.fst (.var c'.fst, ())) .nil) fun Jc_in =>
      .let_ (Op.mk (.zext 32 64) (.var ot.fst, ())) fun oz =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var oz.fst, .var nlits, ())) fun c2 =>
      .jnz (.var c2.fst)
        (.let_ (Op.mk (.zext 32 64) (.var ot.fst, ())) fun oz2 =>
        .let_ (Op.mk (.add i64) (.var lmPtr, .var oz2.fst, ())) fun pa =>
        .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun z8 =>
        .store (t := i8) (.var z8.fst) (.var pa.fst) (.jump Jc_in.fst ())) (.jump Jc_in.fst ()))
      (fldKLoopExpr hp wvecPtr wstkPtr l64 q64 off64 end64 J0)) .nil) fun Js2 =>
  .jump Js2.fst (.var off64, ())

private def fldPLoopExpr (hp nlits wvecPtr wstkPtr flPtr lmPtr : Val i64)
    (J0 : Cont [i64]) (l64 off64 sz64 : Val i64) : Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var off64, .var sz64, ())) fun end64 =>
  .group (sig := [[i64, i64]]) (fun Js1 => .cons (fun pq =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var pq.fst, .var end64.fst, ())) fun c1 =>
    .jnz (.var c1.fst)
      (.let_ (Op.mk (.mul i64) (.var pq.fst, .imm 4, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (.var wstkPtr, .var o1.fst, ())) fun a1 =>
      .load i32 (.var a1.fst) fun w0 =>
      .group (sig := [[i64, i64]]) (fun _ => .cons (fun pn =>
        .jump Js1.fst (.var pn.fst, .var pn.snd.fst, ())) .nil) fun Js =>
      .let_ (Op.mk (.and i32) (.var w0, .imm 2147483648, ())) fun b1 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var b1.fst, .imm 0, ())) fun c2 =>
      .jnz (.var c2.fst)
        (.let_ (Op.mk (.and i32) (.var w0, .imm 2147483647, ())) fun ot =>
        .group (sig := [[i64]]) (fun _ => .cons (fun qn =>
          .let_ (Op.mk (.add i64) (.var pq.fst, .imm 1, ())) fun p1 =>
          .jump Js.fst (.var p1.fst, .var qn.fst, ())) .nil) fun Jbin =>
        .group (sig := [[]]) (fun _ => .cons (fun _ =>
          fldPKeepExpr nlits wstkPtr lmPtr pq.snd.fst w0 ot.fst Jbin.fst) .nil) fun Jelse =>
        fldPBinDedupExpr hp nlits flPtr lmPtr l64 pq.snd.fst ot.fst Jbin.fst Jelse.fst)
        (.let_ (Op.mk (.add i64) (.var pq.fst, .imm 2, ())) fun p2 =>
        .jump Js.fst (.var p2.fst, .var pq.snd.fst, ())))
      (fldCLoopExpr hp nlits wvecPtr wstkPtr lmPtr l64 pq.snd.fst off64 end64.fst J0)) .nil)
    fun Js1 => .jump Js1.fst (.var off64, .var off64, ())

private def fldLLoopExpr (hp nlits wvecPtr wstkPtr flPtr lmPtr : Val i64) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun pl =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var pl.fst, .var nlits, ())) fun cl =>
    .jnz (.var cl.fst)
      (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
      .let_ (Op.mk (.shl i64) (.var pl.fst, .var s1.fst, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (.var i1.fst, .imm 4, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (.var wvecPtr, .var o1.fst, ())) fun a1 =>
      .load i32 (.var a1.fst) fun v1 => .let_ (Op.mk (.zext 32 64) (.var v1, ())) fun off64 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s2 =>
      .let_ (Op.mk (.shl i64) (.var pl.fst, .var s2.fst, ())) fun i2 =>
      .let_ (Op.mk (.add i64) (.var i2.fst, .imm 1, ())) fun i3 =>
      .let_ (Op.mk (.mul i64) (.var i3.fst, .imm 4, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (.var wvecPtr, .var o2.fst, ())) fun a2 =>
      .load i32 (.var a2.fst) fun v2 => .let_ (Op.mk (.zext 32 64) (.var v2, ())) fun sz64 =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var sz64.fst, .imm 0, ())) fun cz =>
      .jnz (.var cz.fst)
        (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s3 =>
        .let_ (Op.mk (.shl i64) (.var pl.fst, .var s3.fst, ())) fun i4 =>
        .let_ (Op.mk (.mul i64) (.var i4.fst, .imm 4, ())) fun o3 =>
        .let_ (Op.mk (.add i64) (.var wvecPtr, .var o3.fst, ())) fun a3 =>
        .store (t := i32) (.imm 0) (.var a3.fst)
          (.let_ (Op.mk (.add i64) (.var pl.fst, .imm 1, ())) fun l1 =>
          .jump Js.fst (.var l1.fst, ())))
        (fldPLoopExpr hp nlits wvecPtr wstkPtr flPtr lmPtr Js.fst pl.fst off64.fst sz64.fst))
      (fldDefragTailExpr hp)) .nil) fun Js => .jump Js.fst (.imm 0, ())

private def fldEntryExpr (hp : Val i64) : Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 776, ())) fun p1 => .load i64 (.var p1.fst) fun cv =>
  .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
  .let_ (Op.mk (.shl i64) (.var cv, .var s1.fst, ())) fun nlits =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 104, ())) fun p2 => .load i64 (.var p2.fst) fun wv =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 120, ())) fun p3 => .load i64 (.var p3.fst) fun ws =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 800, ())) fun p4 => .load i64 (.var p4.fst) fun flp =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 808, ())) fun p5 => .load i64 (.var p5.fst) fun lmp =>
  .group (sig := [[i64]]) (fun Js => .cons (fun pz =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var pz.fst, .var nlits.fst, ())) fun cz =>
    .jnz (.var cz.fst)
      (.let_ (Op.mk (.add i64) (.var lmp, .var pz.fst, ())) fun pa =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun z8 =>
      .store (t := i8) (.var z8.fst) (.var pa.fst)
        (.let_ (Op.mk (.add i64) (.var pz.fst, .imm 1, ())) fun z1 =>
        .jump Js.fst (.var z1.fst, ())))
      (fldLLoopExpr hp nlits.fst wv ws flp lmp)) .nil) fun Js => .jump Js.fst (.imm 0, ())

section FldProofs
variable {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64} {h : FullHdr}
variable {F_cur : List (List Nat)} {alen : Nat} {ar : List (BitVec 32)}
variable {vs : ArrVals} {R : Mem 64 → Prop}

private theorem fld_bin_keep_inv {wvec wstk wstk1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {l off sz p q : Nat} {fl1 : List (BitVec 32)} {lm1 : List (BitVec 8)} {w0 : BitVec 32}
    {m1 m2 : Mem 64}
    (hinv : FldPInv hp h F_cur alen ar vs R wvec wstk wu l off sz p q nb1 fl1 lm1 wstk1 m1)
    (hp_lt : p < off + sz) (hq_w : q < wstk1.length) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt_o : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent_o : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 1) (off + sz - p - 1))
    (hm2 : FldMem hp h wu nb1 fl1 (lm1.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8) wvec
      (wstk1.set q w0) vs.wsort R m2) :
    FldPInv hp h F_cur alen ar vs R wvec wstk wu l off sz (p + 1) (q + 1) nb1 fl1
      (lm1.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8) (wstk1.set q w0) m2 :=
  have hoq := hinv.2.1.1.1; have hqp := hinv.2.1.1.2.1
  ⟨hm2, ⟨⟨Nat.le_succ_of_le hoq, Nat.add_le_add_right hqp 1, Nat.succ_le_of_lt hp_lt⟩,
    hinv.2.1.2.1, List.length_set.trans hinv.2.1.2.2.1, List.length_set.trans hinv.2.1.2.2.2⟩,
    ⟨⟨hinv.2.2.1.1, fld_lm_wit_push hq_w hinv.2.2.1.2.1 hoq,
      fld_lm_tail_set hlt_o hinv.2.2.1.2.2⟩,
      fun idx hi => by
        rw [List.getElem?_set_ne (hi.elim
          (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hoq))
          (fun h2 => Nat.ne_of_lt (Nat.lt_of_le_of_lt hqp
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) h2))))]
        exact hinv.2.2.2.1 idx (hi.imp id (Nat.le_trans (Nat.le_succ p))),
      (Nat.sub_add_eq _ _ _).symm ▸ fld_modeWatch_relocate hrem' fun _ _ =>
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hqp
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_add_right _ _)))),
      (Nat.succ_sub hoq).symm ▸ fb_binOnlyWatchSliceOk_append_bin
        (fb_binOnlyWatchSliceOk_relocate (fun k hk => List.getElem?_set_ne
          (Nat.ne_of_gt (Nat.add_sub_of_le hoq ▸ Nat.add_lt_add_left hk off))) hinv.2.2.2.2.2)
        ((Nat.add_sub_of_le hoq).symm ▸ List.getElem?_set_self hq_w) hbin hne hlt_o hent_o⟩⟩

private theorem fld_bin_dedup_inv {wvec wstk wstk1 : List (BitVec 32)} {wu nb1 nb' : BitVec 64}
    {l off sz p q : Nat} {fl1 fl' : List (BitVec 32)} {lm1 : List (BitVec 8)} {m1 m' : Mem 64}
    (hinv : FldPInv hp h F_cur alen ar vs R wvec wstk wu l off sz p q nb1 fl1 lm1 wstk1 m1)
    (hp_lt : p < off + sz) (hfl'_l : fl'.length = h.max_vars.toNat)
    (hfl'_ok : FlagsOkInv h.max_vars.toNat fl' vs.flags)
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 1) (off + sz - p - 1))
    (hm' : FldMem hp h wu nb' fl' lm1 wvec wstk1 vs.wsort R m') :
    FldPInv hp h F_cur alen ar vs R wvec wstk wu l off sz (p + 1) q nb' fl' lm1 wstk1 m' :=
  ⟨hm', ⟨⟨hinv.2.1.1.1, Nat.le_succ_of_le hinv.2.1.1.2.1, Nat.succ_le_of_lt hp_lt⟩,
    hfl'_l, hinv.2.1.2.2⟩,
    ⟨⟨hfl'_ok, hinv.2.2.1.2⟩,
      fun idx hi => hinv.2.2.2.1 idx (hi.imp id (Nat.le_trans (Nat.le_succ p))),
      (Nat.sub_add_eq _ _ _).symm ▸ hrem', hinv.2.2.2.2.2⟩⟩

private theorem fld_bin_lg_inv {wvec wstk wstk1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {l off sz p q : Nat} {fl1 : List (BitVec 32)} {lm1 : List (BitVec 8)} {m1 : Mem 64}
    (hinv : FldPInv hp h F_cur alen ar vs R wvec wstk wu l off sz p q nb1 fl1 lm1 wstk1 m1)
    (hp2 : p + 2 ≤ off + sz)
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 2) (off + sz - p - 2)) :
    FldPInv hp h F_cur alen ar vs R wvec wstk wu l off sz (p + 2) q nb1 fl1 lm1 wstk1 m1 :=
  ⟨hinv.1, ⟨⟨hinv.2.1.1.1, Nat.le_trans hinv.2.1.1.2.1 (Nat.le_add_right p 2), hp2⟩, hinv.2.1.2⟩,
    ⟨hinv.2.2.1,
      fun idx hi => hinv.2.2.2.1 idx (hi.imp id (Nat.le_trans (Nat.le_add_right p 2))),
      (Nat.sub_add_eq _ _ _).symm ▸ hrem', hinv.2.2.2.2.2⟩⟩

private theorem fld_jw_zero_step {wvec wstk wstk1 wstkK : List (BitVec 32)} {l off sz q : Nat}
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : BinPrefInv F_cur h.cur_vars.toNat wstk wvec l)
    (hl_lt : l < 2 * h.cur_vars.toNat) (hwv_l : wvec.length = 4 * h.max_vars.toNat)
    (h2l1_lt : 2 * l + 1 < wvec.length) (hoff_w : off = watchOff wvec l)
    (hsz_w : sz = watchSize wvec l) (hoq : off ≤ q) (hqp : q ≤ off + sz)
    (hsz32 : q - off < 2 ^ 32) (hq_eq : q = off)
    (hout1 : SliceOutInv off (off + sz) wstk1 wstk)
    (houtK : SliceOutInv q (off + sz) wstkK wstk1)
    (hpre1 : BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off)) :
    let wvec' := (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32
    wvec'.length = 4 * h.max_vars.toNat ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstkK ∧
    BinPrefInv F_cur h.cur_vars.toNat wstkK wvec' (l + 1) := by
  obtain ⟨hm1_w, hbin1⟩ := fb_impl_step_keep_post hwat_l hbin_l hl_lt h2l1_lt hoff_w hsz_w hoq
    hqp hsz32 hout1 houtK hpre1
  have hsz0 : watchSize (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) l = 0 := by
    rw [fb_watchSize_set_size_self h2l1_lt, hq_eq, Nat.sub_self]; decide
  obtain ⟨hm2', hbin2⟩ := fb_impl_zero_off_post hm1_w (fun j hj => hbin1 j (Nat.lt_succ_of_lt hj))
    hl_lt (List.length_set.symm ▸ Nat.lt_of_succ_lt h2l1_lt) hsz0
  have hcomm : (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32 =
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))).set (2 * l) 0#32 := by
    rw [hq_eq, Nat.sub_self, show BitVec.ofNat 32 0 = 0#32 from rfl]
    exact List.set_comm 0#32 0#32 (Nat.ne_of_lt (Nat.lt_succ_self (2 * l)))
  exact ⟨List.length_set.trans (List.length_set.trans hwv_l), hcomm ▸ hm2', hcomm ▸ hbin2⟩

private theorem fld_defrag_tail_wp {fl : List (BitVec 32)} {lm : List (BitVec 8)}
    {wvec wstk : List (BitVec 32)} {wu nb : BitVec 64} {mL : Mem 64}
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec)
    (hb : WatchHdrBounds h) (hwsrt0 : vs.wsort.length = 2 * h.max_vars.toNat)
    (hinv : FldLInv hp h F_cur alen ar vs R (2 * h.cur_vars.toNat) fl lm wvec wstk wu nb mL)
    (hQ : FldPost hp h F_cur vs R Q) : wp Γ Q X (fldDefragTailExpr hp) mL := by
  have hmL := hinv.1; have hfl_l := hinv.2.1.1.2.1; have hlm_l := hinv.2.1.1.2.2
  have hwv_l := hinv.2.1.2.1; have hws_l := hinv.2.1.2.2
  have hwat_l := hinv.2.2.1.1; have hbin_l := hinv.2.2.1.2
  have hfl_ok := hinv.2.2.2.1; have hlm_ok := hinv.2.2.2.2.1; have hlm_tl := hinv.2.2.2.2.2
  have hpost_nd : Q () mL := hQ fl lm wvec wstk vs.wsort h.wlen wu nb mL
    ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩
    (fld_arrLensOk rfl hfl_l hlm_l hwv_l hws_l hwsrt0)
    ⟨fb_modeWatchesInv_layout hwat_l, hbin_l⟩ hfl_ok hlm_ok hlm_tl (fldMem_to_arrSet hmL)
  dsimp only [fldDefragTailExpr]
  refine wp_join0 (fun m' => Q () m')
    (fun _ _ hm' => wp_blocks_get_here _ _ _ (head_wp_ret rfl hm')) fun _ hJif =>
    wp_join0 (fun m' => mL = m') ?_ fun _ hJd =>
      fld_ld_hdr (by decide) (FullHdr.slice_wlen _) hmL <|
      fld_jnz_ugt_i (fun _ => head_wp_jump rfl rfl (hJd mL rfl)) fun _ =>
      fld_ld_hdr (by decide) (FullHdr.slice_wlen _) hmL <| head_wp_mul rfl rfl <|
      fld_ld_hdr (by decide) (FullHdr.slice_wcap _) hmL <| head_wp_mul rfl rfl <|
      head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJd mL rfl))
        (fun _ => head_wp_jump rfl rfl (hJif mL hpost_nd))
  rintro _ _ rfl
  refine wp_blocks_get_here _ _ _ <|
    fld_ld_hdr (by decide) (FullHdr.slice_wusable _) hmL <| head_wp_mul rfl rfl <|
    fld_ld_hdr (by decide) (FullHdr.slice_wlen _) hmL <| head_wp_mul rfl rfl <|
    head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJif mL hpost_nd))
  let hPre := (h.set_wusable wu).set_num_binary nb
  let vsPre := ((((vs.set .flags fl).set .lit_mark lm).set .watch_vec wvec).set
    .watch_stk wstk).set .wsort vs.wsort
  have hlenPre := fld_arrLensOk (h := h) (h' := hPre) (vs := vs) rfl hfl_l hlm_l hwv_l hws_l hwsrt0
  exact head_wp_call rfl (hDefrag (hp, ()) mL _ X
    ⟨hPre, vsPre, array (t := i32) hPre.flags vsPre.flags ⋆
      array (t := i8) hPre.lit_mark vsPre.lit_mark ⋆ R,
      ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩,
      col_arrLensOk_mono watchPushArrs_sub_collectFlushLargeDedup hlenPre,
      fb_modeWatchesInv_layout hwat_l, fldMem_to_defrag_pre hmL,
      fun wvec' wstk' wsort' wlen' m'' hb' hlen' hlay' _ hpres hm'' =>
        hJif m'' (hQ fl lm wvec' wstk' wsort' wlen' 0#64 nb m'' hb'
          (fld_arrLensOk rfl hfl_l hlm_l (hlen' .watch_vec (by decide))
            (hlen' .watch_stk (by decide)) (hlen' .wsort (by decide)))
          (fb_impl_defrag_post hlay' hpres hbin_l) hfl_ok hlm_ok hlm_tl
          (fldMem_of_defrag_post hm''))⟩)

private theorem fld_p_bin_dedup_wp {l off sz p q : Nat} {ot : BitVec 32} {wu nb1 : BitVec 64}
    {fl1 : List (BitVec 32)} {lm1 : List (BitVec 8)} {wvec wstk wstk1 : List (BitVec 32)}
    {m1 : Mem 64} {Jbin : Cont [i64]} {Jelse : Cont []}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hl_lt : l < 2 * h.cur_vars.toNat)
    (hl64 : l < 2 ^ 64) (hot_lt : ot.toNat < 2 * h.cur_vars.toNat) (hp_lt : p < off + sz)
    (hinv1 : FldPInv hp h F_cur alen ar vs R wvec wstk wu l off sz p q nb1 fl1 lm1 wstk1 m1)
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 1) (off + sz - p - 1))
    (hJbin : ∀ m', FldPState hp h F_cur alen ar vs R wvec wstk wu l off sz (p + 1) q m' →
      Jbin (BitVec.ofNat 64 q, ()) m')
    (hJelse : Jelse () m1) :
    wp Γ Q X (fldPBinDedupExpr hp (h.cur_vars <<< (1 : Nat)) h.flags h.lit_mark
      (BitVec.ofNat 64 l) (BitVec.ofNat 64 q) ot Jbin Jelse) m1 := by
  have hm1 := hinv1.1; have hfl1_l := hinv1.2.1.2.1; have hfl1_ok := hinv1.2.2.1.1
  have hot_w : ot.toNat < lm1.length :=
    hinv1.2.1.2.2.1.symm ▸ Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hcv)
  have hl_div : l / 2 < fl1.length :=
    hfl1_l.symm ▸ Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl_lt) hcv
  have hot_div : ot.toNat / 2 < fl1.length :=
    hfl1_l.symm ▸ Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hot_lt) hcv
  dsimp only [fldPBinDedupExpr]
  refine head_wp_zext rfl (by decide) <| fld_jnz_ult (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl hJelse)
  refine head_wp_zext rfl (by decide) <| fld_ld_i8 (Common.bv32_setWidth64_toNat ot) hot_w
    (sep_rot3 hm1) <| head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_cmp_ne rfl rfl <|
    head_wp_jnz rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hJelse)
  refine wp_join0 (fun m' => ∃ nb' fl', fl'.length = h.max_vars.toNat ∧
      FlagsOkInv h.max_vars.toNat fl' vs.flags ∧
      FldMem hp h wu nb' fl' lm1 wvec wstk1 vs.wsort R m')
    (fun _ m' hE => hE.elim fun nb' h1 => h1.elim fun fl' h2 => wp_blocks_get_here _ _ _ <|
      head_wp_jump rfl rfl (hJbin m' ⟨nb', fl', lm1, wstk1,
        fld_bin_dedup_inv hinv1 hp_lt h2.1 h2.2.1 hrem' h2.2.2⟩)) fun _ hJd =>
    head_wp_zext rfl (by decide) <| fld_jnz_ult (fun _ => by
      dsimp only [fldPBinFlExpr]
      refine wp_join0 (fun m' => ∃ nb', FldMem hp h wu nb' fl1 lm1 wvec wstk1 vs.wsort R m')
        (fun _ _ hE => hE.elim fun nb' hm' => wp_blocks_get_here _ _ _ <|
          fld_lshr1_64 <| fld_addr4_let (fld_l_div2_toNat hl64) <|
          fld_lshr1_64 <| fld_ld_ar (fld_l_div2_toNat hl64) hl_div (sep_rot2 hm') <|
          head_wp_or rfl rfl <| wp_store_array (t := i32) (by decide) rfl hl_div (sep_rot2 hm')
            fun _ hm2 =>
          head_wp_lshr_imm rfl rfl <| head_wp_zext rfl (by decide) <|
          fld_addr4_let (fld_u32_div2_toNat ot) <| head_wp_lshr_imm rfl rfl <|
          head_wp_zext rfl (by decide) <|
          fld_ld_ar (fld_u32_div2_toNat ot) (List.length_set.symm ▸ hot_div) hm2 <|
          head_wp_or rfl rfl <| wp_store_array (t := i32) (by decide) rfl
            (List.length_set.symm ▸ hot_div) hm2 fun m3 hm3 =>
          head_wp_jump rfl rfl (hJd m3 ⟨nb', _,
            (List.length_set.trans List.length_set).trans hfl1_l,
            fld_fl_or_pres (List.length_set.symm ▸ hot_div) (fld_fl_or_pres hl_div hfl1_ok),
            sep_rot2 hm3⟩))
        fun _ hJnb => fld_ld_hdr (by decide) (FullHdr.slice_num_binary _) hm1 <|
          fld_jnz_ugt_i
            (fun _ => fld_ld_hdr (by decide) (FullHdr.slice_num_binary _) hm1 <|
              head_wp_sub rfl rfl <|
              fld_st_hdr (h0 := (h.set_wusable wu).set_num_binary nb1)
                (h1 := (h.set_wusable wu).set_num_binary _) (by decide)
                (FullHdr.slice_num_binary _) (FullHdr.set_num_binary_toBytes _ _) hm1
                fun m' hm' => head_wp_jump rfl rfl (hJnb m' ⟨_, hm'⟩))
            (fun _ => head_wp_jump rfl rfl (hJnb m1 ⟨nb1, hm1⟩)))
      (fun _ => head_wp_jump rfl rfl (hJd m1 ⟨nb1, fl1, hfl1_l, hfl1_ok, hm1⟩))

private theorem fld_post_p_loop_wp {l off sz q : Nat} {off64 end64 wu nb1 : BitVec 64}
    {fl1 : List (BitVec 32)} {lm1 : List (BitVec 8)} {wvec wstk wstk1 : List (BitVec 32)}
    {m1 : Mem 64} {J0 : Cont [i64]}
    (hb : WatchHdrBounds h) (hcv2 : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hl_lt : l < 2 * h.cur_vars.toNat) (hoff64 : off64 = BitVec.ofNat 64 off)
    (hend64 : end64.toNat = off + sz) (h2l1_lt : 2 * l + 1 < wvec.length)
    (hoff_w : off = watchOff wvec l) (hsz_w : sz = watchSize wvec l)
    (hsz_eq : (wvec[2 * l + 1]'h2l1_lt).toNat = sz) (hbd_le : off + sz ≤ h.wlen.toNat)
    (hwv_l : wvec.length = 4 * h.max_vars.toNat)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : BinPrefInv F_cur h.cur_vars.toNat wstk wvec l)
    (hinv1 : FldPInv hp h F_cur alen ar vs R wvec wstk wu l off sz (off + sz) q nb1 fl1 lm1
      wstk1 m1)
    (hJ0 : ∀ m', FldLState hp h F_cur alen ar vs R (l + 1) m' →
      J0 (BitVec.ofNat 64 (l + 1), ()) m') :
    wp Γ Q X (fldCLoopExpr hp (h.cur_vars <<< (1 : Nat)) h.watch_vec h.watch_stk h.lit_mark
      (BitVec.ofNat 64 l) (BitVec.ofNat 64 q) off64 end64 J0) m1 := by
  have hoq := hinv1.2.1.1.1; have hqp := hinv1.2.1.1.2.1; have hws1_l := hinv1.2.1.2.2.2
  have hos64 : off + sz < 2 ^ 64 :=
    fld_lt_2p64 (Nat.lt_of_le_of_lt (Nat.le_trans hbd_le hb.wlen_le) hb.wcap_lt)
  have hq64 : q < 2 ^ 64 := Nat.lt_of_le_of_lt hqp hos64
  have hsz32 : q - off < 2 ^ 32 := Nat.lt_of_le_of_lt
    (Nat.sub_le_iff_le_add'.mpr hqp) (hsz_eq ▸ (wvec[2 * l + 1]'h2l1_lt).isLt)
  have h2l1_64 : 2 * l + 1 < 2 ^ 64 :=
    Nat.lt_trans (fld_2l1_lt hl_lt hb.cur_vars_le) (fld_4mul_lt64 hb.max_vars_lt)
  have h2l_idx := fld_2l_idx h2l1_64; have h2l1_idx := fld_2l1_idx h2l1_64
  dsimp only [fldCLoopExpr]
  refine wp_while_state1 (t := i64) (α := Nat) (BitVec.ofNat 64) (q - ·)
    (fun c mC => (off ≤ c ∧ c ≤ q) ∧ ∃ lmC, lmC.length = 2 * h.max_vars.toNat ∧
      LmWitInv (2 * h.cur_vars.toNat) c q lmC wstk1 ∧
      LmTailInv (2 * h.cur_vars.toNat) lmC vs.lit_mark ∧
      FldMem hp h wu nb1 fl1 lmC wvec wstk1 vs.wsort R mC)
    (fun _ hJc0 => head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [hoff64])
      (hJc0 off m1 ⟨⟨Nat.le_refl off, hoq⟩, lm1, hinv1.2.1.2.2.1, hinv1.2.2.1.2.1,
        hinv1.2.2.1.2.2, hinv1.1⟩)) ?_
  intro _ c mC hC ihc; obtain ⟨lmC, hlmC_l, hlmC_wit, hlmC_tl, hmC⟩ := hC.2
  refine wp_blocks_get_here _ _ _ ?_; dsimp only
  have hc64 : c < 2 ^ 64 := Nat.lt_of_le_of_lt hC.1.2 hq64
  refine fld_jnz_ult (fun hc_lt => ?_) (fun hc_ge => ?_)
  · rw [bv64_ofNat_toNat hc64, bv64_ofNat_toNat hq64] at hc_lt
    have hc_w : c < wstk1.length := hws1_l.symm ▸
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hc_lt hqp) (Nat.le_trans hbd_le hb.wlen_le)
    refine fld_ld_ar (bv64_ofNat_toNat hc64) hc_w (sep_rot5 hmC) <| head_wp_and rfl rfl ?_
    let ot := wstk1[c]'hc_w &&& 0x7FFFFFFF#32
    refine wp_join0 (fun m' => ∃ lmC', lmC'.length = 2 * h.max_vars.toNat ∧
        LmWitInv (2 * h.cur_vars.toNat) (c + 1) q lmC' wstk1 ∧
        LmTailInv (2 * h.cur_vars.toNat) lmC' vs.lit_mark ∧
        FldMem hp h wu nb1 fl1 lmC' wvec wstk1 vs.wsort R m')
      (fun _ m' hE => wp_blocks_get_here _ _ _ <| fld_jump_add1 (ihc (c + 1) m'
        (Nat.sub_lt_sub_left hc_lt (Nat.lt_succ_self c))
        ⟨⟨Nat.le_succ_of_le hC.1.1, Nat.succ_le_of_lt hc_lt⟩, hE⟩))
      fun _ hJc_in => head_wp_zext rfl (by decide) <| fld_jnz_ult
        (fun hot_lt => by
          rw [Common.bv32_setWidth64_toNat, hcv2] at hot_lt
          have hot_w : ot.toNat < lmC.length :=
            hlmC_l.symm ▸ Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hb.cur_vars_le)
          exact head_wp_zext rfl (by decide) <| fld_st_i8 (Common.bv32_setWidth64_toNat ot) hot_w
            (sep_rot3 hmC) fun m' hm' => head_wp_jump rfl rfl
            (hJc_in m' ⟨lmC.set ot.toNat 0#8, List.length_set.trans hlmC_l,
              fld_lm_wit_zero_step hc_w hot_w rfl hlmC_wit,
              fld_lm_tail_set hot_lt hlmC_tl, sep_unrot3 hm'⟩))
        (fun hot_ge => by
          rw [Common.bv32_setWidth64_toNat, hcv2] at hot_ge
          exact head_wp_jump rfl rfl (hJc_in mC ⟨lmC, hlmC_l,
            fld_lm_wit_skip_step hc_w hot_ge rfl hlmC_wit, hlmC_tl, hmC⟩))
  · rw [bv64_ofNat_toNat hc64, bv64_ofNat_toNat hq64] at hc_ge
    have hlmC_ok : LmZeroInv (2 * h.cur_vars.toNat) lmC :=
      fld_lm_wit_done (Nat.le_antisymm hC.1.2 hc_ge ▸ hlmC_wit)
    clear ihc; dsimp only [fldKLoopExpr]
    refine wp_while_state1 (t := i64) (α := Nat) (BitVec.ofNat 64) (off + sz - ·)
      (fun k mK => (q ≤ k ∧ k ≤ off + sz) ∧ ∃ wstkK, wstkK.length = h.wcap.toNat ∧
        SliceOutInv q (off + sz) wstkK wstk1 ∧
        FldMem hp h wu nb1 fl1 lmC wvec wstkK vs.wsort R mK)
      (fun _ hJk0 => head_wp_jump rfl rfl
        (hJk0 q mC ⟨⟨Nat.le_refl q, hqp⟩, wstk1, hws1_l, fun _ _ => rfl, hmC⟩)) ?_
    intro _ k mK hK ihk; obtain ⟨wstkK, hlenK, houtK, hmK⟩ := hK.2
    refine wp_blocks_get_here _ _ _ ?_; dsimp only
    have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hK.1.2 hos64
    refine fld_jnz_ult (fun hk_lt => ?_) (fun _ => ?_)
    · rw [bv64_ofNat_toNat hk64, hend64] at hk_lt
      have hk_w : k < wstkK.length :=
        hlenK.symm ▸ Nat.lt_of_lt_of_le hk_lt (Nat.le_trans hbd_le hb.wlen_le)
      exact fld_st_ar (bv64_ofNat_toNat hk64) hk_w (sep_rot5 hmK) fun m' hm' =>
        fld_jump_add1 (ihk (k + 1) m' (Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self k))
          ⟨⟨Nat.le_succ_of_le hK.1.1, Nat.succ_le_of_lt hk_lt⟩, wstkK.set k 0xFFFFFFFF#32,
            List.length_set.trans hlenK, fld_out_set ⟨hK.1.1, hk_lt⟩ houtK, sep_unrot5 hm'⟩)
    · dsimp only [fldWvecUpdExpr]
      refine wp_join0 (fun mW => ∃ wvec', wvec'.length = 4 * h.max_vars.toNat ∧
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstkK ∧
          BinPrefInv F_cur h.cur_vars.toNat wstkK wvec' (l + 1) ∧
          FldMem hp h wu nb1 fl1 lmC wvec' wstkK vs.wsort R mW)
        (fun _ _ hE => hE.elim fun wvec' hW => wp_blocks_get_here _ _ _ <|
          fld_ld_hdr (by decide) (FullHdr.slice_wusable _) hW.2.2.2 <|
          head_wp_sub rfl rfl <| head_wp_add rfl rfl <|
          fld_st_hdr (h0 := (h.set_wusable wu).set_num_binary nb1)
            (h1 := (h.set_wusable _).set_num_binary nb1) (by decide)
            (FullHdr.slice_wusable _) (FullHdr.set_wusable_toBytes _ _) hW.2.2.2 fun m' hm' =>
          fld_jump_add1 (hJ0 m' ⟨fl1, lmC, wvec', wstkK, _, nb1, hm',
            ⟨⟨Nat.succ_le_of_lt hl_lt, hinv1.2.1.2.1, hlmC_l⟩, hW.1, hlenK⟩,
            ⟨⟨hW.2.1, hW.2.2.1⟩, hinv1.2.2.1.1, hlmC_ok, hlmC_tl⟩⟩))
        fun _ hJw => fld_jnz_eq (fun hq_bv => ?_) (fun _ => ?_)
      · have hq_eq : q = off := by
          have h1 := congrArg BitVec.toNat (hq_bv.trans hoff64)
          rwa [bv64_ofNat_toNat hq64, bv64_ofNat_toNat (Nat.lt_of_le_of_lt hoq hq64)] at h1
        obtain ⟨hwv', hwat', hbin'⟩ := fld_jw_zero_step hwat_l hbin_l hl_lt hwv_l h2l1_lt hoff_w
          hsz_w hoq hqp hsz32 hq_eq hinv1.2.2.2.1 houtK hinv1.2.2.2.2.2
        exact fld_shl1 <| fld_st_ar h2l_idx (Nat.lt_of_succ_lt h2l1_lt) (sep_rot4 hmK) fun _ hm1 =>
          fld_shl1 <| head_wp_add rfl rfl <|
          fld_st_ar h2l1_idx (List.length_set.symm ▸ h2l1_lt) hm1 fun m2 hm2 =>
          head_wp_jump rfl rfl (hJw m2 ⟨_, hwv', hwat', hbin', sep_unrot4 hm2⟩)
      · obtain ⟨hwat', hbin'⟩ := fb_impl_step_keep_post hwat_l hbin_l hl_lt h2l1_lt hoff_w hsz_w
          hoq hqp hsz32 hinv1.2.2.2.1 houtK hinv1.2.2.2.2.2
        have hqbv : (BitVec.ofNat 64 q - off64).setWidth 32 = BitVec.ofNat 32 (q - off) :=
          hoff64.symm ▸ fld_sub_trunc32 hq64 hoq hsz32
        exact fld_shl1 <| head_wp_add rfl rfl <| fld_addr4_let h2l1_idx <| head_wp_sub rfl rfl <|
          head_wp_trunc rfl (by decide) <| wp_store_array (t := i32) (by decide) rfl h2l1_lt
          (sep_rot4 hmK) fun m2 hm2 => head_wp_jump rfl rfl (hJw m2 ⟨_, List.length_set.trans hwv_l,
            hwat', hbin', by dsimp only [Arg.val] at hm2; rw [hqbv] at hm2; exact sep_unrot4 hm2⟩)

private theorem fld_p_loop_wp {l : Nat} {fl : List (BitVec 32)} {lm : List (BitVec 8)}
    {wvec wstk : List (BitVec 32)} {wu nb : BitVec 64} {mL : Mem 64} {J0 : Cont [i64]}
    {h2l_lt : 2 * l < wvec.length} {h2l1_lt : 2 * l + 1 < wvec.length}
    (hb : WatchHdrBounds h) (hcv2 : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hl_lt : l < 2 * h.cur_vars.toNat)
    (hinvL : FldLInv hp h F_cur alen ar vs R l fl lm wvec wstk wu nb mL)
    (hNext : ∀ m', FldLState hp h F_cur alen ar vs R (l + 1) m' →
      J0 (BitVec.ofNat 64 (l + 1), ()) m') :
    wp Γ Q X (fldPLoopExpr hp (h.cur_vars <<< (1 : Nat)) h.watch_vec h.watch_stk h.flags
      h.lit_mark J0 (BitVec.ofNat 64 l) ((wvec[2 * l]'h2l_lt).setWidth 64)
      ((wvec[2 * l + 1]'h2l1_lt).setWidth 64)) mL := by
  have hwat_l := hinvL.2.2.1.1; let off := watchOff wvec l; let sz := watchSize wvec l
  have hbd_le : off + sz ≤ h.wlen.toNat := (fb_modeWatchesInv_layout hwat_l).bounds l hl_lt
  have hos64 : off + sz < 2 ^ 64 :=
    fld_lt_2p64 (Nat.lt_of_le_of_lt (Nat.le_trans hbd_le hb.wlen_le) hb.wcap_lt)
  have hl64 : l < 2 ^ 64 := Nat.lt_trans
    (Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hb.cur_vars_le)) (fld_2mul_lt64 hb.max_vars_lt)
  have hoff_eq : (wvec[2 * l]'h2l_lt).toNat = off := by
    dsimp only [off]; unfold watchOff; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
  have hsz_eq : (wvec[2 * l + 1]'h2l1_lt).toNat = sz := by
    dsimp only [sz]; unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
  have hoff64 : (wvec[2 * l]'h2l_lt).setWidth 64 = BitVec.ofNat 64 off := fld_zext64_eq hoff_eq
  have hend64 : ((wvec[2 * l]'h2l_lt).setWidth 64 + (wvec[2 * l + 1]'h2l1_lt).setWidth 64).toNat =
      off + sz := by rw [fld_sum64_toNat, hoff_eq, hsz_eq]
  dsimp only [fldPLoopExpr]
  refine head_wp_add (va := (wvec[2 * l]'h2l_lt).setWidth 64)
    (vb := (wvec[2 * l + 1]'h2l1_lt).setWidth 64) rfl rfl <|
    wp_while_state (ts := [i64, i64]) (α := Nat × Nat)
      (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2, ())) (fun st => off + sz - st.1)
      (fun st m1 => FldPState hp h F_cur alen ar vs R wvec wstk wu l off sz st.1 st.2 m1)
      (fun _ hJp0 => head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [hoff64])
        (hJp0 (off, off) mL ⟨nb, fl, lm, wstk, hinvL.1,
          ⟨⟨Nat.le_refl off, Nat.le_refl off, Nat.le_add_right off sz⟩,
            hinvL.2.1.1.2.1, hinvL.2.1.1.2.2, hinvL.2.1.2.2⟩,
          ⟨⟨hinvL.2.2.2.1, fun i hi hnz => absurd (hinvL.2.2.2.2.1 i hi) hnz, hinvL.2.2.2.2.2⟩,
            fun _ _ => rfl,
            by rw [Nat.add_sub_cancel_left]; exact fb_modeWatchesInv_slice hwat_l hl_lt,
            by rw [Nat.sub_self]; exact .empty⟩⟩)) ?_
  intro _ st m1 hst ih1; obtain ⟨nb1, fl1, lm1, wstk1, hinv1⟩ := hst
  refine wp_blocks_get_here _ _ _ ?_; dsimp only
  have hqp := hinv1.2.1.1.2.1; have hpe := hinv1.2.1.1.2.2; have hm1 := hinv1.1
  have hp64 : st.1 < 2 ^ 64 := Nat.lt_of_le_of_lt hpe hos64
  have hq_nat : (BitVec.ofNat 64 st.2).toNat = st.2 :=
    bv64_ofNat_toNat (Nat.lt_of_le_of_lt hqp hp64)
  refine fld_jnz_ult (fun hp_lt => ?_) (fun hp_ge => ?_)
  · rw [bv64_ofNat_toNat hp64, hend64] at hp_lt
    have hp_w : st.1 < wstk1.length :=
      hinv1.2.1.2.2.2.symm ▸ Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hbd_le hb.wlen_le)
    have hq_w : st.2 < wstk1.length := Nat.lt_of_le_of_lt hqp hp_w
    let w0 := wstk1[st.1]'hp_w
    have hstep := fb_modeWatchSliceOk_step hinv1.2.2.2.2.1 (Nat.sub_pos_of_lt hp_lt)
      (List.getElem?_eq_getElem hp_w)
    refine fld_ld_ar (bv64_ofNat_toNat hp64) hp_w (sep_rot5 hm1) <|
      wp_join_state (ts := [i64, i64]) (α := Nat × Nat)
        (fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2, ()))
        (fun s m' => off + sz - s.1 < off + sz - st.1 ∧
          FldPState hp h F_cur alen ar vs R wvec wstk wu l off sz s.1 s.2 m')
        (fun _ s m' hJ => wp_blocks_get_here _ _ _ <| head_wp_jump rfl rfl (ih1 s m' hJ.1 hJ.2))
        fun _ hJs => head_wp_and rfl rfl <| fld_jnz_ne_i (fun hbin => ?_) (fun hlg => ?_)
    · obtain ⟨hne, hlt_o, hent_o, hrem'⟩ := hstep.1 hbin
      let ot := w0 &&& 0x7FFFFFFF#32
      have hot_w : ot.toNat < lm1.length :=
        hinv1.2.1.2.2.1.symm ▸ Nat.lt_of_lt_of_le hlt_o (Nat.mul_le_mul_left 2 hb.cur_vars_le)
      refine head_wp_and rfl rfl <|
        wp_join_state (ts := [i64]) (α := Nat) (fun q' => (BitVec.ofNat 64 q', ()))
          (fun q' m' => FldPState hp h F_cur alen ar vs R wvec wstk wu l off sz (st.1 + 1) q' m')
          (fun _ q' m' hinv' => wp_blocks_get_here _ _ _ <|
            head_wp_add (va := BitVec.ofNat 64 st.1) (vb := 1#64) rfl rfl <|
            head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [← BitVec.ofNat_add])
              (hJs (st.1 + 1, q') m' ⟨Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self st.1), hinv'⟩))
          fun _ hJbin => wp_join0 (fun m' => m1 = m') ?_ fun _ hJelse =>
            fld_p_bin_dedup_wp hb.cur_vars_le hl_lt hl64 hlt_o hp_lt hinv1 hrem'
              (hJbin st.2) (hJelse m1 rfl)
      rintro _ _ rfl
      refine wp_blocks_get_here _ _ _ ?_; dsimp only [fldPKeepExpr]
      exact wp_join0
        (fun m'' => FldMem hp h wu nb1 fl1 (lm1.set ot.toNat 1#8) wvec wstk1 vs.wsort R m'')
        (fun _ _ hm'' => wp_blocks_get_here _ _ _ <|
          fld_st_ar hq_nat hq_w (sep_rot5 hm'') fun m3 hm3 => fld_jump_add1 <|
          hJbin (st.2 + 1) m3 ⟨nb1, fl1, lm1.set ot.toNat 1#8, wstk1.set st.2 w0,
            fld_bin_keep_inv hinv1 hp_lt hq_w hbin hne hlt_o hent_o hrem' (sep_unrot5 hm3)⟩)
        fun _ hJk => head_wp_zext rfl (by decide) <| fld_jnz_ult
          (fun _ => head_wp_zext rfl (by decide) <| fld_st_i8 (Common.bv32_setWidth64_toNat ot)
            hot_w (sep_rot3 hm1) fun m2 hm2 => head_wp_jump rfl rfl (hJk m2 (sep_unrot3 hm2)))
          (fun hge => absurd hlt_o
            (Nat.not_lt.mpr (by rwa [Common.bv32_setWidth64_toNat, hcv2] at hge)))
    · obtain ⟨h2rem, _, _, _, _, _, hrem'⟩ := hstep.2 hlg
      have hp2_le : st.1 + 2 ≤ off + sz := by
        have h1 := Nat.add_le_add_left h2rem st.1; rwa [Nat.add_sub_of_le hpe] at h1
      exact head_wp_add (va := BitVec.ofNat 64 st.1) (vb := 2#64) rfl rfl <|
        head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [← BitVec.ofNat_add])
          (hJs (st.1 + 2, st.2) m1
            ⟨Nat.sub_lt_sub_left hp_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2)),
              nb1, fl1, lm1, wstk1, fld_bin_lg_inv hinv1 hp2_le hrem'⟩)
  · rw [bv64_ofNat_toNat hp64, hend64] at hp_ge
    exact fld_post_p_loop_wp hb hcv2 hl_lt hoff64 hend64 h2l1_lt rfl rfl hsz_eq hbd_le
      hinvL.2.1.2.1 hwat_l hinvL.2.2.1.2 (Nat.le_antisymm hpe hp_ge ▸ hinv1) hNext

end FldProofs

/-! ## 3. Main Theorem (`kissat_flush_large_watches_dedup_wp`) -/

public theorem kissat_flush_large_watches_dedup_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec) :
    ∀ xs m Q X, flushLargeWatchesDedupSpec xs m Q X →
      Func.wp Γ kissat_flush_large_watches_dedup_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hwat, hm0, hQ0⟩
  change BitVec 64 at hp
  have hQ : FldPost hp h F_cur vs R Q := fun fl' lm' wvec' wstk' wsort' wlen' wu' nb' m' =>
    hQ0 fl' lm' wvec' wstk' wsort' wlen' wu' nb' m'
  have hfl0 : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hlm0 : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hwv0 : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws0 : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hwsrt0 : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hnl64 : 2 * h.cur_vars.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hb.cur_vars_le) (fld_2mul_lt64 hb.max_vars_lt)
  have hcv2 : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    Common.bv64_shl1_nat_toNat hnl64
  have hm0_fld := fldMem_of_arrSet hm0
  clear hm0 hQ0 hlen
  refine func_wp_eq (e := fldEntryExpr hp) rfl ?_; dsimp only [fldEntryExpr]
  refine fld_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm0_fld <| fld_shl1 <|
    fld_ld_hdr (by decide) (FullHdr.slice_watch_vec h) hm0_fld <|
    fld_ld_hdr (by decide) (FullHdr.slice_watch_stk h) hm0_fld <|
    fld_ld_hdr (by decide) (FullHdr.slice_flags h) hm0_fld <|
    fld_ld_hdr (by decide) (FullHdr.slice_lit_mark h) hm0_fld <|
    wp_while_state1 (t := i64) (α := Nat) (BitVec.ofNat 64) (2 * h.cur_vars.toNat - ·)
      (fun z mZ => z ≤ 2 * h.cur_vars.toNat ∧ ∃ lm, lm.length = 2 * h.max_vars.toNat ∧
        LmZeroInv z lm ∧ LmTailInv (2 * h.cur_vars.toNat) lm vs.lit_mark ∧
        FldMem hp h h.wusable h.num_binary vs.flags lm vs.watch_vec vs.watch_stk vs.wsort R mZ)
      (fun _ hJz => head_wp_jump rfl rfl (hJz 0 m0 ⟨Nat.zero_le _, vs.lit_mark, hlm0,
        fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, hm0_fld⟩)) ?_
  intro _ z mZ hZ ihZ; obtain ⟨lmZ, hlmZ_l, hdoneZ, htailZ, hmZ⟩ := hZ.2
  refine wp_blocks_get_here _ _ _ ?_; dsimp only
  have hz64 : z < 2 ^ 64 := Nat.lt_of_le_of_lt hZ.1 hnl64
  refine fld_jnz_ult (fun hz_lt => ?_) (fun hz_ge => ?_)
  · rw [bv64_ofNat_toNat hz64, hcv2] at hz_lt
    have hz_w : z < lmZ.length :=
      hlmZ_l.symm ▸ Nat.lt_of_lt_of_le hz_lt (Nat.mul_le_mul_left 2 hb.cur_vars_le)
    exact fld_st_i8 (bv64_ofNat_toNat hz64) hz_w (sep_rot3 hmZ) fun m' hm' =>
      fld_jump_add1 (ihZ (z + 1) m' (Nat.sub_lt_sub_left hz_lt (Nat.lt_succ_self z))
        ⟨Nat.succ_le_of_lt hz_lt, lmZ.set z 0#8, List.length_set.trans hlmZ_l,
          fld_lm_zero_step hz_w hdoneZ, fld_lm_tail_set hz_lt htailZ, sep_unrot3 hm'⟩)
  · rw [bv64_ofNat_toNat hz64, hcv2] at hz_ge; clear hm0_fld ihZ; dsimp only [fldLLoopExpr]
    refine wp_while_state1 (t := i64) (α := Nat) (BitVec.ofNat 64) (2 * h.cur_vars.toNat - ·)
      (FldLState hp h F_cur alen ar vs R) (fun _ hJ0 => head_wp_jump rfl rfl (hJ0 0 mZ
        ⟨vs.flags, lmZ, vs.watch_vec, vs.watch_stk, h.wusable, h.num_binary, hmZ,
          ⟨⟨Nat.zero_le _, hfl0, hlmZ_l⟩, hwv0, hws0⟩,
          ⟨⟨hwat, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩,
            fun _ _ => rfl, Nat.le_antisymm hZ.1 hz_ge ▸ hdoneZ, htailZ⟩⟩)) ?_
    intro _ l mL hst ihL; obtain ⟨fl, lm, wvec, wstk, wu, nb, hinvL⟩ := hst
    refine wp_blocks_get_here _ _ _ ?_; dsimp only
    have hl64 : l < 2 ^ 64 := Nat.lt_of_le_of_lt hinvL.2.1.1.1 hnl64
    refine fld_jnz_ult (fun hl_lt => ?_) (fun hl_ge => ?_)
    · rw [bv64_ofNat_toNat hl64, hcv2] at hl_lt
      have h2l_lt : 2 * l < wvec.length := hinvL.2.1.2.1.symm ▸ fld_2l_lt hl_lt hb.cur_vars_le
      have h2l1_lt : 2 * l + 1 < wvec.length := hinvL.2.1.2.1.symm ▸ fld_2l1_lt hl_lt hb.cur_vars_le
      have h2l1_64 : 2 * l + 1 < 2 ^ 64 :=
        Nat.lt_trans (fld_2l1_lt hl_lt hb.cur_vars_le) (fld_4mul_lt64 hb.max_vars_lt)
      have h2l_idx := fld_2l_idx h2l1_64; have h2l1_idx := fld_2l1_idx h2l1_64
      refine fld_shl1 <| fld_ld_ar h2l_idx h2l_lt (sep_rot4 hinvL.1) <|
        head_wp_zext rfl (by decide) <| fld_shl1 <| head_wp_add rfl rfl <|
        fld_ld_ar h2l1_idx h2l1_lt (sep_rot4 hinvL.1) <| head_wp_zext rfl (by decide) <|
        fld_jnz_eq_i (fun hsz0_bv => ?_) (fun _ => ?_)
      · have hsz0 : watchSize wvec l = 0 := by
          unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
          have h1 := congrArg BitVec.toNat hsz0_bv; rwa [Common.bv32_setWidth64_toNat] at h1
        obtain ⟨hwat', hbin'⟩ := fb_impl_zero_off_post hinvL.2.2.1.1 hinvL.2.2.1.2 hl_lt h2l_lt hsz0
        exact fld_shl1 <| fld_st_ar h2l_idx h2l_lt (sep_rot4 hinvL.1) fun m' hm' => fld_jump_add1 <|
          ihL (l + 1) m' (Nat.sub_lt_sub_left hl_lt (Nat.lt_succ_self l))
            ⟨fl, lm, wvec.set (2 * l) 0#32, wstk, wu, nb, sep_unrot4 hm',
              ⟨⟨Nat.succ_le_of_lt hl_lt, hinvL.2.1.1.2⟩,
                List.length_set.trans hinvL.2.1.2.1, hinvL.2.1.2.2⟩,
              ⟨⟨hwat', hbin'⟩, hinvL.2.2.2⟩⟩
      · exact fld_p_loop_wp (h2l_lt := h2l_lt) (h2l1_lt := h2l1_lt) hb hcv2 hl_lt hinvL
          fun m' hstep' => ihL (l + 1) m' (Nat.sub_lt_sub_left hl_lt (Nat.lt_succ_self l)) hstep'
    · rw [bv64_ofNat_toNat hl64, hcv2] at hl_ge
      exact fld_defrag_tail_wp hDefrag hb hwsrt0 (Nat.le_antisymm hinvL.2.1.1.1 hl_ge ▸ hinvL) hQ

end LeanQbe.T.Examples.Kissat.Proofs.Collect
