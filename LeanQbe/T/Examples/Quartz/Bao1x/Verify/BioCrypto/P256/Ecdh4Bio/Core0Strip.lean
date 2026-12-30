/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0Parts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0OpsCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Strip

/-!
# Core 0 Stripped IO-Op Match (`Ecdh4Bio.Core0Strip`)

Proves `core0_stripPureOps`: for every valid NIST P-256 ECDH input `inp`,
`stripPureOps (core0FullTrace inp) = chainIoOps (ecdh4Chain inp) 0`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem stripPureOps_cons_readClk (pc : BitVec 32)
    (acc : Option (Bool × BitVec 32 × Nat)) (rest : List CoreStepSpec) :
    stripPureOps ((pc, acc, .readClk) :: rest) = stripPureOps rest := rfl

private theorem ecdh4NatToWords32_wordsVal :
    ∀ ws : List (BitVec 32), ecdh4NatToWords32 ws.length (ecdh4WordsVal ws) = ws
  | [] => rfl
  | w :: rest => by
    have hmod : (w.toNat + 2 ^ 32 * ecdh4WordsVal rest) % 2 ^ 32 = w.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
    have hdiv : (w.toNat + 2 ^ 32 * ecdh4WordsVal rest) / 2 ^ 32 = ecdh4WordsVal rest := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt w.isLt, Nat.zero_add]
    simp only [List.length_cons, ecdh4NatToWords32, ecdh4WordsVal, hdiv,
      ecdh4NatToWords32_wordsVal rest]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_ofNat] using hmod

private theorem w8OfNat_ecdh4WordsVal (ws : List (BitVec 32)) (h8 : ws.length = 8) :
    w8OfNat (ecdh4WordsVal ws) = ws := by
  unfold w8OfNat
  rw [← h8]
  exact ecdh4NatToWords32_wordsVal ws

private theorem getD_skip_step {a b : List (BitVec 32)} {n t i : Nat}
    (ha : a.length = n) (hge : n ≤ t) :
    (a ++ b).getD (t + i) 0#32 = b.getD ((t - n) + i) 0#32 := by
  rw [getD_skip_l ha (by omega), Nat.add_comm t i, Nat.add_sub_assoc hge i, Nat.add_comm]

private theorem getD_skip_eq {a b : List (BitVec 32)} {n i : Nat}
    (ha : a.length = n) :
    (a ++ b).getD (n + i) 0#32 = b.getD i 0#32 := by
  rw [getD_skip_l ha (Nat.le_add_right n i), Nat.add_sub_cancel_left]
private theorem strip_push8_w8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x : Nat) :
    stripPureOps (push8Trace pc f ptr (w8OfNat x)) = (w8OfNat x).map (.fifoPush f) :=
  stripPureOps_push8 pc f ptr (w8OfNat x) (w8_len x)

private theorem gskip {a b : List (BitVec 32)} {t i : Nat} (h : a.length ≤ t) :
    (a ++ b).getD (t + i) 0#32 = b.getD (t - a.length + i) 0#32 := by
  rw [getD_skip_l rfl (by omega), Nat.add_comm t i, Nat.add_sub_assoc h i, Nat.add_comm]

private theorem gskip0 {a b : List (BitVec 32)} {k : Nat} (h : a.length ≤ k) :
    (a ++ b).getD k 0#32 = b.getD (k - a.length) 0#32 :=
  getD_skip_l rfl h

private theorem ghead {a b : List (BitVec 32)} {i : Nat} (h : i < a.length) :
    (a ++ b).getD i 0#32 = a.getD i 0#32 :=
  getD_slice_head h

private theorem strip_pop8_w8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x : Nat) :
    stripPureOps (pop8Trace pc f ptr (w8OfNat x)) = (w8OfNat x).map (.fifoPop f) :=
  stripPureOps_pop8 pc f ptr (w8OfNat x) (w8_len x)

private theorem c0_strip_mul2 (outPtr aPtr bPtr retPc : BitVec 32) (a b : Nat)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    stripPureOps (c0Mul2Trace outPtr aPtr bPtr retPc a b) =
    feMul2IoOps 0 1 (fe8OfNat a) (fe8OfNat b) := by
  unfold c0Mul2Trace
  have hH : mul2HelperWords (fe8OfNat a).l4 (fe8OfNat a).l5 (fe8OfNat a).l6 (fe8OfNat a).l7
      (fe8OfNat b).toList = mul2HWords a b := by
    rw [mul2HelperWords_eq_mul2HWords, fe8OfNat_val a ha, fe8OfNat_val b hb]
  rw [← hH]
  exact stripPureOps_feMul2 0x0b58 0x06b8#32 0x048c#32 0 1 c0Sp outPtr aPtr bPtr retPc
    (fe8OfNat a) (fe8OfNat b)

private theorem c0_strip_evAdv0 : stripPureOps (evAdvWaitATrace 0x0464 c0ShAddr 0) =
    [.evWait (1#32 <<< (evA 1).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_evAdvWaitA 0x0464 c0ShAddr 0

private theorem c0_strip_evAdv7 : stripPureOps (evAdvWaitATrace 0x0464 c0ShAddr 7) =
    [.evWait (1#32 <<< (evA 2).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_evAdvWaitA 0x0464 c0ShAddr 1

private theorem c0_strip_evAdv14 : stripPureOps (evAdvWaitATrace 0x0464 c0ShAddr 14) =
    [.evWait (1#32 <<< (evA 0).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_evAdvWaitA 0x0464 c0ShAddr 2

private theorem c0_evB_eq (b : Fin 3) : (4#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evB b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c0_evC_eq (b : Fin 3) : (8#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evC b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c0_evX_eq (b : Fin 3) :
    (16#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evX b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c0_evM2_eq (b : Fin 3) :
    (64#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evM2 b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c0_strip_tblScan : ∀ n, stripPureOps (c0TblScanLoopTrace n) = []
  | 0 => rfl
  | rem + 1 => by
    unfold c0TblScanLoopTrace
    simp only [stripPureOps_append, stripPureOps_cmov8, stripPureOps_cons_pure, stripPureOps_nil,
      c0_strip_tblScan rem, List.append_nil]

private theorem c0_strip_win64Loop : ∀ n, stripPureOps (c0Win64LoopTrace n) = []
  | 0 => rfl
  | rem + 1 => by
    unfold c0Win64LoopTrace
    simp only [stripPureOps_append, stripPureOps_cons_pure, stripPureOps_nil,
      c0_strip_win64Loop rem, List.append_nil]

private theorem c0_strip_booth (win : Nat) : stripPureOps (c0BoothExtractTrace win) = [] := by
  unfold c0BoothExtractTrace
  by_cases h0 : win = 0
  · simp only [h0, ↓reduceIte, stripPureOps_append, stripPureOps_cons_pure, stripPureOps_nil,
      List.append_nil]
  · simp only [h0, ↓reduceIte]
    by_cases hgt : (4 * win - 1) % 32 > 27 <;>
      simp only [hgt, ↓reduceIte, stripPureOps_append, stripPureOps_cons_pure, stripPureOps_nil,
        List.append_nil]

private theorem c0_strip_zaddu_raw (b : Fin 3) (idx : Nat) (zs : Ecdh4ZadduStep)
    (hx : zs.xIn < 2 ^ 256) (hc : zs.cVal < 2 ^ 256)
    (hrp : zs.rp < 2 ^ 256) (hdw : zs.dW < 2 ^ 256) :
    stripPureOps (c0ZadduIterTrace b idx zs) =
      (w8OfNat zs.h2).map (.fifoPush 2) ++ (w8OfNat zs.aIn).map (.fifoPush 2) ++
      [.evWait (1#32 <<< (evB b).val)] ++
      (w8OfNat zs.cVal).map (.fifoPush 2) ++
      feMul2IoOps 0 1 (fe8OfNat zs.xIn) (fe8OfNat zs.cVal) ++
      [.evWait (1#32 <<< (evC b).val)] ++
      (w8OfNat zs.w2).map (.fifoPop 3) ++ (w8OfNat zs.dVal).map (.fifoPush 2) ++
      (w8OfNat zs.rp2).map (.fifoPop 1) ++ (w8OfNat zs.rp).map (.fifoPop 1) ++
      feMul2IoOps 0 1 (fe8OfNat zs.rp) (fe8OfNat zs.dW) ++
      (w8OfNat zs.uVal).map (.fifoPush 0) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  unfold c0ZadduIterTrace
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    stripPureOps_feSub, stripPureOps_feDbl, stripPureOps_feSqrCompact, stripPureOps_copy8,
    stripPureOps_evWait, stripPureOps_evAdvWaitA, strip_push8_w8, strip_pop8_w8,
    c0_strip_mul2 _ _ _ _ _ _ hx hc, c0_strip_mul2 _ _ _ _ _ _ hrp hdw,
    stripPureOps_cons_pure, stripPureOps_nil, c0_evB_eq, c0_evC_eq,
    List.nil_append, List.cons_append, List.append_assoc]

private theorem c0_strip_zaddu (b : Fin 3) (idx : Nat) (zs : Ecdh4ZadduStep)
    (hx : zs.xIn < 2 ^ 256) (hc : zs.cVal < 2 ^ 256)
    (hrp : zs.rp < 2 ^ 256) (hdw : zs.dW < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c0ZadduIterTrace b idx zs) =
      ((blkZaddu b).ops 0).map (·.toBioIoOp (mkTokVal (pushZaddu zs))) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  let tv := mkTokVal (pushZaddu zs)
  have hh2 := map_tokPush8_eq (f := 2) (t := 0) (tv := tv) (w8_len zs.h2)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid2_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have ha := map_tokPush8_eq (f := 2) (t := 8) (tv := tv) (w8_len zs.aIn)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid2_val, List.append_assoc]
      rw [getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hc2 := map_tokPush8_eq (f := 2) (t := 28) (tv := tv) (w8_len zs.cVal)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm1 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 0) (th := 0) (tv := tv) hx hc
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid0_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid1_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hw2 := map_tokPop8_eq (f := 3) (t := 24) (tv := tv) (w8_len zs.w2)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid3_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, m2h_len, Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hd2 := map_tokPush8_eq (f := 2) (t := 48) (tv := tv) (w8_len zs.dVal)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hrp2 := map_tokPop8_eq (f := 1) (t := 12) (tv := tv) (w8_len zs.rp2)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid1_val, List.append_assoc]
      rw [getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hrp1 := map_tokPop8_eq (f := 1) (t := 20) (tv := tv) (w8_len zs.rp)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 12) (th := 28) (tv := tv) hrp hdw
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid0_val, List.append_assoc]
      rw [getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i _ => by
      simp only [tv, mkTokVal, pushZaddu, fid1_val, List.append_assoc]
      rw [getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_eq (w8_len _)])
  have hu := map_tokPush8_eq (f := 0) (t := 24) (tv := tv) (w8_len zs.uVal)
    (fun i _ => by
      simp only [tv, mkTokVal, pushZaddu, fid0_val, List.append_assoc]
      rw [getD_skip_step (m2h_len _ _) (by decide), getD_skip_eq (m2h_len _ _)])
  rw [c0_strip_zaddu_raw b idx zs hx hc hrp hdw, c0_ops_zaddu]
  simp only [List.map_append]
  rw [hh2, ha, hc2, hm1, hw2, hd2, hrp2, hrp1, hm2, hu]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc]

private theorem c0_strip_bwd_raw (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep)
    (hx : bs.xIn < 2 ^ 256) (hiz2 : bs.invZ2 < 2 ^ 256)
    (hy : bs.yIn < 2 ^ 256) (hiz3 : bs.invZ3 < 2 ^ 256) :
    stripPureOps (c0BwdIterTrace b idx bs) =
      [.evWait (1#32 <<< (evB b).val)] ++
      (w8OfNat bs.invZ2).map (.fifoPop 1) ++
      feMul2IoOps 0 1 (fe8OfNat bs.xIn) (fe8OfNat bs.invZ2) ++
      [.evWait (1#32 <<< (evM2 b).val)] ++
      (w8OfNat bs.invZ3).map (.fifoPop 1) ++ (w8OfNat bs.yIn).map (.fifoPop 1) ++
      feMul2IoOps 0 1 (fe8OfNat bs.yIn) (fe8OfNat bs.invZ3) ++
      (w8OfNat bs.yRaw).map (.fifoPush 0) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  unfold c0BwdIterTrace
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    stripPureOps_evWait, stripPureOps_evAdvWaitA, strip_push8_w8, strip_pop8_w8,
    c0_strip_mul2 _ _ _ _ _ _ hx hiz2, c0_strip_mul2 _ _ _ _ _ _ hy hiz3,
    stripPureOps_cons_pure, stripPureOps_nil, c0_evB_eq, c0_evM2_eq,
    List.nil_append, List.cons_append, List.append_assoc]

private theorem c0_strip_bwd_gen (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep)
    (h2v : Nat) (isLast : Bool)
    (hx : bs.xIn < 2 ^ 256) (hiz2 : bs.invZ2 < 2 ^ 256)
    (hy : bs.yIn < 2 ^ 256) (hiz3 : bs.invZ3 < 2 ^ 256) :
    let tv := mkTokVal (pushBwd bs h2v isLast)
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c0BwdIterTrace b idx bs) =
      (([BlockOp.evWait (evA b), BlockOp.evWait (evB b)] ++ tokPop8 1 0 ++
       tokMul2Master 0 1 0 8 ++ [BlockOp.evWait (evM2 b)] ++ tokPop8 1 20 ++ tokPop8 1 28 ++
       tokMul2Master 0 1 20 36 ++ tokPush8 0 32).map (·.toBioIoOp tv)) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  let tv := mkTokVal (pushBwd bs h2v isLast)
  have hp0 := map_tokPop8_eq (f := 1) (t := 0) (tv := tv) (w8_len bs.invZ2)
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid1_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm1 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 0) (th := 8) (tv := tv) hx hiz2
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid0_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
      rw [getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hp1 := map_tokPop8_eq (f := 1) (t := 20) (tv := tv) (w8_len bs.invZ3)
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hp2 := map_tokPop8_eq (f := 1) (t := 28) (tv := tv) (w8_len bs.yIn)
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 20) (th := 36) (tv := tv) hy hiz3
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, m2h_len, Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [m2h_len]; omega))
    (fun i _ => by
      simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
      rw [getD_skip_step (w8_len _) (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_eq (w8_len _)])
  have hp3 := map_tokPush8_eq (f := 0) (t := 32) (tv := tv) (w8_len bs.yRaw)
    (fun i _ => by
      simp only [tv, mkTokVal, pushBwd, fid0_val, List.append_assoc]
      rw [getD_skip_step (m2h_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_eq (m2h_len _ _)])
  rw [c0_strip_bwd_raw b idx bs hx hiz2 hy hiz3]
  simp only [List.map_append]
  rw [hp0, hm1, hp1, hp2, hm2, hp3]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc]

private theorem c0_strip_bwdMid (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) (h2v : Nat)
    (hx : bs.xIn < 2 ^ 256) (hiz2 : bs.invZ2 < 2 ^ 256)
    (hy : bs.yIn < 2 ^ 256) (hiz3 : bs.invZ3 < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c0BwdIterTrace b idx bs) =
      ((blkBwdMid b).ops 0).map (·.toBioIoOp (mkTokVal (pushBwd bs h2v false))) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  rw [c0_ops_bwdMid]
  exact c0_strip_bwd_gen b idx bs h2v false hx hiz2 hy hiz3

private theorem c0_strip_bwdLast (bs : Ecdh4BwdStep)
    (hx : bs.xIn < 2 ^ 256) (hiz2 : bs.invZ2 < 2 ^ 256)
    (hy : bs.yIn < 2 ^ 256) (hiz3 : bs.invZ3 < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA 0).val) :: stripPureOps (c0BwdIterTrace 0 1 bs) =
      (blkBwdLast.ops 0).map (·.toBioIoOp (mkTokVal (pushBwd bs 0 true))) ++
      [.evWait (1#32 <<< (evA 1).val)] := by
  rw [c0_ops_bwdLast]
  exact c0_strip_bwd_gen 0 1 bs 0 true hx hiz2 hy hiz3

private theorem c0_strip_dblIter (b : Fin 3) (s : Ecdh4DblStep) (isLast : Bool)
    (hd : s.dVal < 2 ^ 256) (hx : s.xIn < 2 ^ 256)
    (ha : s.aIn < 2 ^ 256) (hdx : s.dX < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c0DblIterTrace b s) =
      ((if isLast then blkDblIterLast b else blkDblIterMid b).ops 0).map
        (·.toBioIoOp (mkTokVal (pushDblIter s isLast))) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  let tv := mkTokVal (pushDblIter s isLast)
  have hpa := map_tokPop8_eq (f := 1) (t := 0) (tv := tv) (w8_len s.aIn)
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid1_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hpd := map_tokPop8_eq (f := 1) (t := 8) (tv := tv) (w8_len s.dVal)
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid1_val, List.append_assoc]
      rw [getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm1 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 0) (th := 16) (tv := tv) hd hx
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid0_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hpxn := map_tokPush8_eq (f := 2) (t := 28) (tv := tv) (w8_len s.xNew)
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 12) (th := 28) (tv := tv) ha hdx
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid0_val, List.append_assoc]
      rw [getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hpp := map_tokPush8_eq (f := 0) (t := 24) (tv := tv) (w8_len s.pVal)
    (fun i _ => by
      simp only [tv, mkTokVal, pushDblIter, fid0_val, List.append_assoc]
      rw [getD_skip_step (m2h_len _ _) (by decide), getD_skip_eq (m2h_len _ _)])
  have hraw : BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c0DblIterTrace b s) =
      [.evWait (1#32 <<< (evA b).val)] ++ (w8OfNat s.aIn).map (.fifoPop 1) ++
      (w8OfNat s.dVal).map (.fifoPop 1) ++
      feMul2IoOps 0 1 (fe8OfNat s.dVal) (fe8OfNat s.xIn) ++
      [.evWait (1#32 <<< (evX b).val)] ++ (w8OfNat s.xNew).map (.fifoPush 2) ++
      feMul2IoOps 0 1 (fe8OfNat s.aIn) (fe8OfNat s.dX) ++
      (w8OfNat s.pVal).map (.fifoPush 0) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
    unfold c0DblIterTrace
    simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
      stripPureOps_feSqrCompact, stripPureOps_feDbl, stripPureOps_feSub,
      stripPureOps_evWait, stripPureOps_evAdvWaitA, strip_push8_w8, strip_pop8_w8,
      c0_strip_mul2 _ _ _ _ _ _ hd hx, c0_strip_mul2 _ _ _ _ _ _ ha hdx,
      stripPureOps_cons_pure, stripPureOps_nil, c0_evX_eq,
      List.nil_append, List.cons_append, List.append_assoc]
  rw [hraw]
  cases isLast <;>
    simp only [Bool.false_eq_true, ↓reduceIte, c0_ops_dblIterMid, c0_ops_dblIterLast,
      List.map_append] <;>
    rw [hpa, hpd, hm1, hpxn, hm2, hpp] <;>
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
      List.append_assoc]

private theorem c0_strip_madd (b : Fin 3) (m : Ecdh4Madd)
    (hqx : m.qx < 2 ^ 256) (hzsq : m.accIn.zsq < 2 ^ 256)
    (hqy : m.qy < 2 ^ 256) (hz13 : m.z1_3 < 2 ^ 256)
    (hh : m.h < 2 ^ 256) (hiV : m.iVal < 2 ^ 256)
    (hr : m.rVal < 2 ^ 256) (hdv : m.dV < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c0MaddTrace b m) =
      ((blkMadd12 b).ops 0).map (·.toBioIoOp (mkTokVal (catF (pushMadd1 m) (pushMadd2 m)))) ++
      [.evWait (1#32 <<< (evA (next2Bank3 b)).val)] := by
  let tv := mkTokVal (catF (pushMadd1 m) (pushMadd2 m))
  have hzq : mkTokVal (catF (pushMadd1 m) (pushMadd2 m)) 2 0 =
      if m.zeroQ then 0xffffffff#32 else 0#32 := by
    simp only [mkTokVal, catF, pushMadd1, fid2_val, List.cons_append, List.getD_cons_zero]
  have hzp1 : mkTokVal (catF (pushMadd1 m) (pushMadd2 m)) 1 0 =
      if m.zeroP then 0xffffffff#32 else 0#32 := by
    simp only [mkTokVal, catF, pushMadd1, fid1_val, List.cons_append, List.getD_cons_zero]
  have hzp0 : mkTokVal (catF (pushMadd1 m) (pushMadd2 m)) 0 0 =
      if m.zeroP then 0xffffffff#32 else 0#32 := by
    simp only [mkTokVal, catF, pushMadd1, fid0_val, List.cons_append, List.getD_cons_zero]
  have hpzsq := map_tokPop8_eq (f := 1) (t := 1) (tv := tv) (w8_len m.accIn.zsq)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, List.length_singleton, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm1 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 1) (th := 9) (tv := tv) hqx hzsq
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, List.length_singleton, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [m2h_len]; omega))
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hpz13 := map_tokPop8_eq (f := 3) (t := 12) (tv := tv) (w8_len m.z1_3)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid3_val, List.append_assoc]
      rw [getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hph2 := map_tokPush8_eq (f := 2) (t := 13) (tv := tv) (w8_len m.h2)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpqy := map_tokPop8_eq (f := 1) (t := 21) (tv := tv) (w8_len m.qy)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 13) (th := 29) (tv := tv) hqy hz13
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, m2h_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [m2h_len]; omega))
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hps2 := map_tokPush8_eq (f := 0) (t := 25) (tv := tv) (w8_len m.s2p)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, m2h_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpx1 := map_tokPush8_eq (f := 2) (t := 41) (tv := tv) (w8_len m.accIn.x)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpi := map_tokPush8_eq (f := 2) (t := 49) (tv := tv) (w8_len m.iVal)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm3 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 33) (th := 41) (tv := tv) hh hiV
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, m2h_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [m2h_len]; omega))
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hpv := map_tokPop8_eq (f := 3) (t := 52) (tv := tv) (w8_len m.vVal)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid3_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, m2h_len, Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpr2 := map_tokPop8_eq (f := 1) (t := 53) (tv := tv) (w8_len m.r2)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpr := map_tokPop8_eq (f := 1) (t := 61) (tv := tv) (w8_len m.rVal)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpy1p := map_tokPop8_eq (f := 1) (t := 69) (tv := tv) (w8_len m.accIn.y)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpj := map_tokPush8_eq (f := 2) (t := 69) (tv := tv) (w8_len m.jVal)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpy1s := map_tokPush8_eq (f := 2) (t := 77) (tv := tv) (w8_len m.accIn.y)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm4 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 45) (th := 77) (tv := tv) hr hdv
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, m2h_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [m2h_len]; omega))
    (fun i _ => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid1_val, List.append_assoc]
      rw [getD_skip_1 (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega),
        show 77 + i - 1 - 8 - 12 - 8 - 12 - 12 - 8 - 8 - 8 = i by omega])
  have hpp1 := map_tokPush8_eq (f := 0) (t := 57) (tv := tv) (w8_len m.p1)
    (fun i _ => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid0_val, List.append_assoc]
      rw [getD_skip_1 (by omega), getD_skip_l (m2h_len _ _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
        show 57 + i - 1 - 12 - 12 - 8 - 12 - 12 = i by omega])
  have hnb : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  unfold c0MaddTrace
  rw [c0_ops_madd12]
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    stripPureOps_copy8, stripPureOps_cmov8, stripPureOps_feSub, stripPureOps_feDbl,
    stripPureOps_feSqrCompact, stripPureOps_evWait, stripPureOps_evAdvWaitA,
    strip_push8_w8, strip_pop8_w8,
    c0_strip_mul2 _ _ _ _ _ _ hqx hzsq, c0_strip_mul2 _ _ _ _ _ _ hqy hz13,
    c0_strip_mul2 _ _ _ _ _ _ hh hiV, c0_strip_mul2 _ _ _ _ _ _ hr hdv,
    stripPureOps_cons_pure, stripPureOps_cons_push, stripPureOps_cons_pop, stripPureOps_nil,
    c0_evB_eq, hnb, List.map_append]
  rw [hpzsq, hm1, hpz13, hph2, hpqy, hm2, hps2, hpx1, hpi, hm3, hpv, hpr2, hpr, hpy1p, hpj, hpy1s,
    hm4, hpp1]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, hzq, hzp1, hzp0,
    List.nil_append, List.cons_append, List.append_assoc]

private theorem c0_strip_dblN_scan {k win : Nat} {tblX tblY : Nat → Nat}
    (b : Fin 3) (acc : Ecdh4Acc) (d4 : Ecdh4Dbl4)
    (m : Ecdh4Madd) (hacc : AccLt acc) (hd4 : Dbl4Lt d4)
    (hd4Eq : d4 = mkDbl4 k win tblX tblY acc)
    (hmEq : m = mkMadd d4.accOut d4.qx d4.qy d4.zeroQ)
    (isLast : Bool) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c0WinTrace b win acc d4 m isLast) =
      ((blkDblPreScan b).ops 0).map
        (·.toBioIoOp (mkTokVal (pushDblPre acc true d4.mag d4.sgn d4.zeroQ d4.a0))) ++
      chainIoOps (ecdh4WinBodyEntries (nextBank3 b) d4 m) 0 ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  have hs0Lt : d4.s0.dVal < 2 ^ 256 ∧ d4.s0.xIn < 2 ^ 256 ∧
      d4.s0.aIn < 2 ^ 256 ∧ d4.s0.dX < 2 ^ 256 := by
    rw [hd4Eq]
    dsimp only [mkDbl4]
    have h := mkDblStep_lt acc
      (ecdh4Mul (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2)
      true hacc (ecdh4Mul_lt _ _)
    exact ⟨h.2.2.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  have ha0 : AccLt (dblStepAcc d4.s0) ∧ d4.s0.aNext < 2 ^ 256 := by
    rw [hd4Eq]
    dsimp only [mkDbl4]
    have h := mkDblStep_lt acc
      (ecdh4Mul (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2)
      true hacc (ecdh4Mul_lt _ _)
    exact ⟨⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hs1Lt : d4.s1.dVal < 2 ^ 256 ∧ d4.s1.xIn < 2 ^ 256 ∧
      d4.s1.aIn < 2 ^ 256 ∧ d4.s1.dX < 2 ^ 256 := by
    rw [hd4Eq]
    dsimp only [mkDbl4]
    have h := mkDblStep_lt _ _ true (hd4Eq ▸ ha0.1) (hd4Eq ▸ ha0.2)
    exact ⟨h.2.2.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  have ha1 : AccLt (dblStepAcc d4.s1) ∧ d4.s1.aNext < 2 ^ 256 := by
    rw [hd4Eq]
    dsimp only [mkDbl4]
    have h := mkDblStep_lt _ _ true (hd4Eq ▸ ha0.1) (hd4Eq ▸ ha0.2)
    exact ⟨⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hs2Lt : d4.s2.dVal < 2 ^ 256 ∧ d4.s2.xIn < 2 ^ 256 ∧
      d4.s2.aIn < 2 ^ 256 ∧ d4.s2.dX < 2 ^ 256 := by
    rw [hd4Eq]
    dsimp only [mkDbl4]
    have h := mkDblStep_lt _ _ true (hd4Eq ▸ ha1.1) (hd4Eq ▸ ha1.2)
    exact ⟨h.2.2.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  have ha2 : AccLt (dblStepAcc d4.s2) ∧ d4.s2.aNext < 2 ^ 256 := by
    rw [hd4Eq]
    dsimp only [mkDbl4]
    have h := mkDblStep_lt _ _ true (hd4Eq ▸ ha1.1) (hd4Eq ▸ ha1.2)
    exact ⟨⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hs3Lt : d4.s3.dVal < 2 ^ 256 ∧ d4.s3.xIn < 2 ^ 256 ∧
      d4.s3.aIn < 2 ^ 256 ∧ d4.s3.dX < 2 ^ 256 := by
    rw [hd4Eq]
    dsimp only [mkDbl4]
    have h := mkDblStep_lt _ _ false (hd4Eq ▸ ha2.1) (hd4Eq ▸ ha2.2)
    exact ⟨h.2.2.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  have hmLt : m.qx < 2 ^ 256 ∧ m.accIn.zsq < 2 ^ 256 ∧ m.qy < 2 ^ 256 ∧ m.z1_3 < 2 ^ 256 ∧
      m.h < 2 ^ 256 ∧ m.iVal < 2 ^ 256 ∧ m.rVal < 2 ^ 256 ∧ m.dV < 2 ^ 256 := by
    rw [hmEq]
    unfold mkMadd
    exact ⟨hd4.1, hd4.2.2.2.2.2.2, hd4.2.1, ecdh4Mul_lt _ _,
      ecdh4Sub_lt _ _, ecdh4Sqr_lt _, ecdh4Sub_lt _ _, ecdh4Sub_lt _ _⟩
  let b1 := nextBank3 b
  let b2 := next2Bank3 b
  have hnb1 : nextBank3 b1 = b2 := by
    dsimp only [b1, b2]
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hnb2 : nextBank3 b2 = b := by
    dsimp only [b2]
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hnb2_b2 : next2Bank3 b2 = b1 := by
    dsimp only [b1, b2]
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hd0 := c0_strip_dblIter b1 d4.s0 false hs0Lt.1 hs0Lt.2.1 hs0Lt.2.2.1 hs0Lt.2.2.2
  have hd1 := c0_strip_dblIter b2 d4.s1 false hs1Lt.1 hs1Lt.2.1 hs1Lt.2.2.1 hs1Lt.2.2.2
  have hd2 := c0_strip_dblIter b d4.s2 false hs2Lt.1 hs2Lt.2.1 hs2Lt.2.2.1 hs2Lt.2.2.2
  have hd3 := c0_strip_dblIter b1 d4.s3 true hs3Lt.1 hs3Lt.2.1 hs3Lt.2.2.1 hs3Lt.2.2.2
  have hmm := c0_strip_madd b2 m hmLt.1 hmLt.2.1 hmLt.2.2.1 hmLt.2.2.2.1
    hmLt.2.2.2.2.1 hmLt.2.2.2.2.2.1 hmLt.2.2.2.2.2.2.1 hmLt.2.2.2.2.2.2.2
  simp only [Bool.false_eq_true, ↓reduceIte, hnb1, hnb2, hnb2_b2] at hd0 hd1 hd2 hd3 hmm
  have hbody := strip_chain_cons hd0 (strip_chain_cons hd1 (strip_chain_cons hd2
    (strip_chain_cons hd3 hmm)))
  let tvP := mkTokVal (pushDblPre acc true d4.mag d4.sgn d4.zeroQ d4.a0)
  have hpx := map_tokPush8_eq (f := 2) (t := 0) (tv := tvP) (w8_len acc.x)
    (fun i hi => by
      simp only [tvP, mkTokVal, pushDblPre, fid2_val, Nat.zero_add]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hpre : BioIoOp.evWait (1#32 <<< (evA b).val) ::
      stripPureOps (c0WinTrace b win acc d4 m isLast) =
      ((blkDblPreScan b).ops 0).map (·.toBioIoOp tvP) ++
      (BioIoOp.evWait (1#32 <<< (evA b1).val) ::
        (stripPureOps (c0DblIterTrace b1 d4.s0) ++
         (stripPureOps (c0DblIterTrace b2 d4.s1) ++
          (stripPureOps (c0DblIterTrace b d4.s2) ++
           (stripPureOps (c0DblIterTrace b1 d4.s3) ++
            stripPureOps (c0MaddTrace b2 m)))))) := by
    unfold c0WinTrace c0DblNTrace
    rw [c0_ops_dblPreScan]
    cases isLast <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, c0DblLoopTrace,
          stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
          stripPureOps_zeroW, stripPureOps_evAdvWaitA, strip_push8_w8,
          c0_strip_booth, c0_strip_tblScan,
          stripPureOps_cons_pure, stripPureOps_cons_push, stripPureOps_nil,
          hnb1, hnb2, b1, b2, List.map_append];
       rw [hpx];
       simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
          tvP, mkTokVal, pushDblPre, fid0_val, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
          List.nil_append, List.cons_append, List.append_nil, List.append_assoc])
  rw [hpre, hbody]
  unfold ecdh4WinBodyEntries
  have hnb2b1 : next2Bank3 (nextBank3 b) = b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  simp only [chainIoOps_cons, chainIoOps_nil, List.append_nil, List.append_assoc, hnb2b1]
  rw [← hnb1]

private def c0Fin3Add (b : Fin 3) (n : Nat) : Fin 3 :=
  ⟨(b.val + n) % 3, Nat.mod_lt _ (by decide)⟩

private theorem c0_strip_winLoop (k : Nat) (tblX tblY : Nat → Nat)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256) :
    ∀ (rem : Nat) (b : Fin 3), rem ≤ 63 →
    BioIoOp.evWait (1#32 <<< (evA b).val) ::
      stripPureOps (c0WinLoopTrace k tblX tblY rem b) =
      chainIoOps (ecdh4WinRestEntries k tblX tblY rem b) 0 ++
      [.evWait (1#32 <<< (evA (c0Fin3Add b rem)).val)]
  | 0, b, _ => by
    have h0 : c0Fin3Add b 0 = b := by rcases fin3_cases b with rfl | rfl | rfl <;> rfl
    simp [c0WinLoopTrace, ecdh4WinRestEntries, chainIoOps_nil, stripPureOps_nil, h0]
  | rem + 1, b, hle => by
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    have hacc := ecdh4MainAcc_lt k tblX tblY htX htY d
    have hd4 := mkDbl4_lt k (63 - d) tblX tblY prev htX htY
    have hw := c0_strip_dblN_scan b prev d4 m hacc hd4 rfl rfl (rem == 0)
    have ih := c0_strip_winLoop k tblX tblY htX htY rem (nextBank3 b) (by omega)
    have hfin : c0Fin3Add (nextBank3 b) rem = c0Fin3Add b (rem + 1) := by
      rcases fin3_cases b with rfl | rfl | rfl <;>
        (ext; simp only [c0Fin3Add, nextBank3]; omega)
    have hstep : c0WinLoopTrace k tblX tblY (rem + 1) b =
        c0WinTrace b (63 - d) prev d4 m (rem == 0) ++
        c0WinLoopTrace k tblX tblY rem (nextBank3 b) := rfl
    have hent : ecdh4WinRestEntries k tblX tblY (rem + 1) b =
        (blkDblPreScan b, mkTokVal (pushDblPre prev true d4.mag d4.sgn d4.zeroQ d4.a0)) ::
        (ecdh4WinBodyEntries (nextBank3 b) d4 m ++
          ecdh4WinRestEntries k tblX tblY rem (nextBank3 b)) := rfl
    rw [hstep, stripPureOps_append, strip_chain_cons hw ih, hent, hfin]
    simp only [chainIoOps_cons, chainIoOps_append, List.append_assoc]

private theorem strip_flatten_48
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
     a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32
     a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 : List CoreStepSpec) :
    stripPureOps [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32,
      a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48].flatten =
    stripPureOps a1 ++ (stripPureOps a2 ++ (stripPureOps a3 ++ (stripPureOps a4 ++
    (stripPureOps a5 ++ (stripPureOps a6 ++ (stripPureOps a7 ++ (stripPureOps a8 ++
    (stripPureOps a9 ++ (stripPureOps a10 ++ (stripPureOps a11 ++ (stripPureOps a12 ++
    (stripPureOps a13 ++ (stripPureOps a14 ++ (stripPureOps a15 ++ (stripPureOps a16 ++
    (stripPureOps a17 ++ (stripPureOps a18 ++ (stripPureOps a19 ++ (stripPureOps a20 ++
    (stripPureOps a21 ++ (stripPureOps a22 ++ (stripPureOps a23 ++ (stripPureOps a24 ++
    (stripPureOps a25 ++ (stripPureOps a26 ++ (stripPureOps a27 ++ (stripPureOps a28 ++
    (stripPureOps a29 ++ (stripPureOps a30 ++ (stripPureOps a31 ++ (stripPureOps a32 ++
    (stripPureOps a33 ++ (stripPureOps a34 ++ (stripPureOps a35 ++ (stripPureOps a36 ++
    (stripPureOps a37 ++ (stripPureOps a38 ++ (stripPureOps a39 ++ (stripPureOps a40 ++
    (stripPureOps a41 ++ (stripPureOps a42 ++ (stripPureOps a43 ++ (stripPureOps a44 ++
    (stripPureOps a45 ++ (stripPureOps a46 ++ (stripPureOps a47 ++
      stripPureOps a48)))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil, List.append_nil]

private theorem c0_blk1_ops_split :
    blkStage12Z0.ops 0 =
      (tokPop8 0 0 ++ tokPop8 1 0 ++ tokPop8 2 0 ++ [.evSet evInitBit] ++ tokPush8 2 8 ++
       tokMul2Master 0 1 8 8 ++ [.evWait (evA 1), .evWait (evB 1)] ++ tokPop8 2 28 ++
       tokMul2Master 0 1 20 20 ++ tokMul2Master 0 1 32 32 ++ tokPush8 0 44) ++
      ([.evWait (evA 2)] ++ tokPush8 2 36 ++ tokPush8 2 44 ++ [.evWait (evB 2)] ++
       tokPush8 2 64 ++ tokMul2Master 0 1 52 44 ++ [.evWait (evC 2)] ++ tokPop8 3 52 ++
       tokPush8 2 84 ++ tokPop8 1 56 ++ tokPop8 1 64 ++ tokMul2Master 0 1 64 72 ++
       tokPush8 0 76) := by
  rw [c0_ops_stage12Z0]
  simp only [List.append_assoc]

private theorem c0_blk1_combine_a (tv : FifoId → Nat → BitVec 32)
    (G0 G1 G2 G3 G4 G5 G6 G7 G8 : List BioIoOp)
    (hk : (tokPop8 0 0).map (·.toBioIoOp tv) = G0)
    (hpx : (tokPop8 1 0).map (·.toBioIoOp tv) = G1)
    (hpy : (tokPop8 2 0).map (·.toBioIoOp tv) = G2)
    (hpy2 : (tokPush8 2 8).map (·.toBioIoOp tv) = G3)
    (hm0 : (tokMul2Master 0 1 8 8).map (·.toBioIoOp tv) = G4)
    (hd2 : (tokPop8 2 28).map (·.toBioIoOp tv) = G5)
    (hm1 : (tokMul2Master 0 1 20 20).map (·.toBioIoOp tv) = G6)
    (hm2 : (tokMul2Master 0 1 32 32).map (·.toBioIoOp tv) = G7)
    (hpv : (tokPush8 0 44).map (·.toBioIoOp tv) = G8) :
    (tokPop8 0 0 ++ tokPop8 1 0 ++ tokPop8 2 0 ++ [BlockOp.evSet evInitBit] ++ tokPush8 2 8 ++
     tokMul2Master 0 1 8 8 ++ [BlockOp.evWait (evA 1), BlockOp.evWait (evB 1)] ++ tokPop8 2 28 ++
     tokMul2Master 0 1 20 20 ++ tokMul2Master 0 1 32 32 ++ tokPush8 0 44).map (·.toBioIoOp tv) =
      G0 ++ (G1 ++ (G2 ++ (.evSet 1#24 :: (G3 ++ (G4 ++
      (.evWait (1#32 <<< (evA 1).val) :: .evWait (1#32 <<< (evB 1).val) ::
      (G5 ++ (G6 ++ (G7 ++ G8))))))))) := by
  have hinit : (1#24 <<< evInitBit.val : BitVec 24) = 1#24 := by decide
  simp only [List.map_append]
  rw [hk, hpx, hpy, hpy2, hm0, hd2, hm1, hm2, hpv]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, hinit,
    List.nil_append, List.cons_append, List.append_assoc]

private theorem c0_blk1_combine_b (tv : FifoId → Nat → BitVec 32)
    (G9 G10 G11 G12 G13 G14 G15 G16 G17 G18 : List BioIoOp)
    (hh2 : (tokPush8 2 36).map (·.toBioIoOp tv) = G9)
    (ha : (tokPush8 2 44).map (·.toBioIoOp tv) = G10)
    (hc : (tokPush8 2 64).map (·.toBioIoOp tv) = G11)
    (hm3 : (tokMul2Master 0 1 52 44).map (·.toBioIoOp tv) = G12)
    (hw2 : (tokPop8 3 52).map (·.toBioIoOp tv) = G13)
    (hdv : (tokPush8 2 84).map (·.toBioIoOp tv) = G14)
    (hrp2 : (tokPop8 1 56).map (·.toBioIoOp tv) = G15)
    (hrp : (tokPop8 1 64).map (·.toBioIoOp tv) = G16)
    (hm4 : (tokMul2Master 0 1 64 72).map (·.toBioIoOp tv) = G17)
    (hu : (tokPush8 0 76).map (·.toBioIoOp tv) = G18) :
    ([BlockOp.evWait (evA 2)] ++ tokPush8 2 36 ++ tokPush8 2 44 ++ [BlockOp.evWait (evB 2)] ++
     tokPush8 2 64 ++ tokMul2Master 0 1 52 44 ++ [BlockOp.evWait (evC 2)] ++ tokPop8 3 52 ++
     tokPush8 2 84 ++ tokPop8 1 56 ++ tokPop8 1 64 ++ tokMul2Master 0 1 64 72 ++
     tokPush8 0 76).map (·.toBioIoOp tv) ++ [.evWait (1#32 <<< (evA 0).val)] =
      .evWait (1#32 <<< (evA 2).val) :: (G9 ++ (G10 ++
      (.evWait (1#32 <<< (evB 2).val) :: (G11 ++ (G12 ++
      (.evWait (1#32 <<< (evC 2).val) :: (G13 ++ (G14 ++ (G15 ++ (G16 ++ (G17 ++ (G18 ++
      [.evWait (1#32 <<< (evA 0).val)])))))))))))) := by
  simp only [List.map_append]
  rw [hh2, ha, hc, hm3, hw2, hdv, hrp2, hrp, hm4, hu]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
    List.nil_append, List.cons_append, List.append_assoc]

private theorem c0_blk1_lhs_eq (k px py : Nat) (M : Ecdh4Model) (z0 : Ecdh4ZadduStep)
    (hpxLt : px < 2 ^ 256)
    (hs1 : M.st1.pxM < 2 ^ 256)
    (hs2 : M.st2.dVal < 2 ^ 256 ∧ M.st2.mm < 2 ^ 256 ∧ M.st2.dX < 2 ^ 256)
    (hz0 : z0.xIn < 2 ^ 256 ∧ z0.cVal < 2 ^ 256 ∧ z0.rp < 2 ^ 256 ∧ z0.dW < 2 ^ 256) :
    stripPureOps
      ([ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
          (0x0008#32, none, .readClk),
          (0x000a#32, some (true, c0TstartAddr, 4), .pure),
          (0x000c#32, some (true, c0ShAddr, 4), .pure),
          (0x000e#32, none, .pure), (0x0010#32, none, .pure)],
         pop8Trace 0x0408 0 c0K (w8OfNat k),
         [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
         pop8Trace 0x041c 1 c0T0 (w8OfNat px),
         [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
         pop8Trace 0x0430 2 c0T1 (w8OfNat py),
         [(0x001a#32, none, .pure), (0x001c#32, none, .evSet 1#24),
          (0x001e#32, none, .pure), (0x0020#32, none, .pure)],
         push8Trace 0x03f4 2 c0T1 (w8OfNat py),
         [(0x0022#32, none, .pure), (0x0024#32, none, .pure), (0x0026#32, none, .pure),
          (0x002a#32, none, .pure), (0x002e#32, none, .pure)],
         c0Mul2Trace (c0TblX 0) c0T0 c0RodataR2 0x0032#32 px ecdh4R2,
         [(0x0032#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
         [(0x0034#32, none, .pure), (0x0036#32, none, .pure), (0x0038#32, none, .pure)],
         feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 (c0TblX 0) 0x003c#32,
         [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
          (0x0044#32, none, .pure), (0x0048#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T0 c0RodataR 0x004a#32,
         [(0x004a#32, none, .pure), (0x004c#32, none, .pure), (0x004e#32, none, .pure)],
         zeroWTrace 0x0d24#32 c0T2 0x0052#32 8,
         [(0x0052#32, none, .pure), (0x0054#32, none, .pure), (0x0056#32, none, .pure),
          (0x0058#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T2 c0T0 0x005a#32,
         [(0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x005e#32, none, .pure)],
         feDblTrace 0x0604 c0T1 c0T0,
         [(0x0060#32, none, .pure), (0x0062#32, none, .pure), (0x0064#32, none, .pure),
          (0x0066#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T1 c0T2 0x0068#32,
         [(0x0068#32, none, .pure), (0x006a#32, none, .pure), (0x006c#32, none, .pure)],
         feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x0070#32,
         [(0x0070#32, none, .pure), (0x0072#32, none, .pure)],
         evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7),
         [(0x0074#32, none, .pure), (0x0076#32, none, .pure)],
         pop8Trace 0x0430 2 c0T1 (w8OfNat M.st2.dVal),
         [(0x0078#32, none, .pure), (0x007a#32, none, .pure), (0x007c#32, none, .pure),
          (0x007e#32, none, .pure)],
         c0Mul2Trace c0A (c0TblX 0) c0T1 0x0082#32 M.st1.pxM M.st2.dVal,
         [(0x0082#32, none, .pure), (0x0084#32, none, .pure), (0x0086#32, none, .pure)],
         feDblTrace 0x0604 c0T1 c0A,
         [(0x0088#32, none, .pure), (0x008a#32, none, .pure), (0x008c#32, none, .pure),
          (0x008e#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T2 c0T1 0x0090#32,
         [(0x0090#32, none, .pure), (0x0092#32, none, .pure), (0x0094#32, none, .pure),
          (0x0096#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T1 c0A c0CurX 0x0098#32,
         [(0x0098#32, none, .pure), (0x009a#32, none, .pure), (0x009c#32, none, .pure),
          (0x009e#32, none, .pure)],
         c0Mul2Trace c0T1 c0T0 c0T1 0x00a2#32 M.st2.mm M.st2.dX,
         [(0x00a2#32, none, .pure), (0x00a4#32, none, .pure)],
         push8Trace 0x03e0 0 c0T1 (w8OfNat M.st2.pVal),
         [(0x00a6#32, none, .pure), (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)],
         copy8Trace 0x0480 0x0cfc c0CurX (c0TblX 1),
         [(0x00ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7,
         [(0x00ae#32, none, .pure), (0x00b0#32, some (true, c0IterAddr, 4), .pure)],
         c0ZadduIterTrace 2 2 z0 ].flatten) =
      ((w8OfNat k).map (.fifoPop 0) ++ ((w8OfNat px).map (.fifoPop 1) ++
      ((w8OfNat py).map (.fifoPop 2) ++ (.evSet 1#24 ::
      ((w8OfNat py).map (.fifoPush 2) ++
      (feMul2IoOps 0 1 (fe8OfNat px) (fe8OfNat ecdh4R2) ++
      (.evWait (1#32 <<< (evA 1).val) :: .evWait (1#32 <<< (evB 1).val) ::
      ((w8OfNat M.st2.dVal).map (.fifoPop 2) ++
      (feMul2IoOps 0 1 (fe8OfNat M.st1.pxM) (fe8OfNat M.st2.dVal) ++
      (feMul2IoOps 0 1 (fe8OfNat M.st2.mm) (fe8OfNat M.st2.dX) ++
      (w8OfNat M.st2.pVal).map (.fifoPush 0))))))))))) ++
      (.evWait (1#32 <<< (evA 2).val) ::
      ((w8OfNat z0.h2).map (.fifoPush 2) ++ ((w8OfNat z0.aIn).map (.fifoPush 2) ++
      (.evWait (1#32 <<< (evB 2).val) :: ((w8OfNat z0.cVal).map (.fifoPush 2) ++
      (feMul2IoOps 0 1 (fe8OfNat z0.xIn) (fe8OfNat z0.cVal) ++
      (.evWait (1#32 <<< (evC 2).val) :: ((w8OfNat z0.w2).map (.fifoPop 3) ++
      ((w8OfNat z0.dVal).map (.fifoPush 2) ++ ((w8OfNat z0.rp2).map (.fifoPop 1) ++
      ((w8OfNat z0.rp).map (.fifoPop 1) ++
      (feMul2IoOps 0 1 (fe8OfNat z0.rp) (fe8OfNat z0.dW) ++
      ((w8OfNat z0.uVal).map (.fifoPush 0) ++
      [.evWait (1#32 <<< (evA 0).val)]))))))))))))) := by
  have heB1 : (4#32 : BitVec 32) <<< 7 = 1#32 <<< (evB 1).val := by decide
  have hnb2 : nextBank3 2 = 0 := rfl
  rw [strip_flatten_48]
  simp only [stripPureOps_evWait, stripPureOps_feSqrCompact, stripPureOps_feSub,
    stripPureOps_zeroW, stripPureOps_feDbl, stripPureOps_copy8,
    strip_push8_w8, strip_pop8_w8,
    c0_strip_evAdv0, c0_strip_evAdv7,
    c0_strip_mul2 _ _ _ _ _ _ hpxLt ecdh4R2_lt,
    c0_strip_mul2 _ _ _ _ _ _ hs1 hs2.1,
    c0_strip_mul2 _ _ _ _ _ _ hs2.2.1 hs2.2.2,
    c0_strip_zaddu_raw 2 2 z0 hz0.1 hz0.2.1 hz0.2.2.1 hz0.2.2.2,
    stripPureOps_cons_pure, stripPureOps_cons_readClk, stripPureOps_cons_evSet, stripPureOps_nil,
    heB1, hnb2]
  generalize (w8OfNat k).map (BioIoOp.fifoPop 0) = G0
  generalize (w8OfNat px).map (BioIoOp.fifoPop 1) = G1
  generalize (w8OfNat py).map (BioIoOp.fifoPop 2) = G2
  generalize (w8OfNat py).map (BioIoOp.fifoPush 2) = G3
  generalize feMul2IoOps 0 1 (fe8OfNat px) (fe8OfNat ecdh4R2) = G4
  generalize (w8OfNat M.st2.dVal).map (BioIoOp.fifoPop 2) = G5
  generalize feMul2IoOps 0 1 (fe8OfNat M.st1.pxM) (fe8OfNat M.st2.dVal) = G6
  generalize feMul2IoOps 0 1 (fe8OfNat M.st2.mm) (fe8OfNat M.st2.dX) = G7
  generalize (w8OfNat M.st2.pVal).map (BioIoOp.fifoPush 0) = G8
  generalize (w8OfNat z0.h2).map (BioIoOp.fifoPush 2) = G9
  generalize (w8OfNat z0.aIn).map (BioIoOp.fifoPush 2) = G10
  generalize (w8OfNat z0.cVal).map (BioIoOp.fifoPush 2) = G11
  generalize feMul2IoOps 0 1 (fe8OfNat z0.xIn) (fe8OfNat z0.cVal) = G12
  generalize (w8OfNat z0.w2).map (BioIoOp.fifoPop 3) = G13
  generalize (w8OfNat z0.dVal).map (BioIoOp.fifoPush 2) = G14
  generalize (w8OfNat z0.rp2).map (BioIoOp.fifoPop 1) = G15
  generalize (w8OfNat z0.rp).map (BioIoOp.fifoPop 1) = G16
  generalize feMul2IoOps 0 1 (fe8OfNat z0.rp) (fe8OfNat z0.dW) = G17
  generalize (w8OfNat z0.uVal).map (BioIoOp.fifoPush 0) = G18
  simp only [List.nil_append, List.cons_append, List.append_assoc]

private theorem c0_strip_blk1 (inp : P256Ecdh4Input) (M : Ecdh4Model) (z0 : Ecdh4ZadduStep)
    (hkL : inp.1.length = 8) (hpxL : inp.2.1.length = 8) (hpyL : inp.2.2.length = 8)
    (hpxLt : ecdh4WordsVal inp.2.1 < 2 ^ 256)
    (hs1 : M.st1.pxM < 2 ^ 256)
    (hs2 : M.st2.dVal < 2 ^ 256 ∧ M.st2.mm < 2 ^ 256 ∧ M.st2.dX < 2 ^ 256)
    (hz0 : z0.xIn < 2 ^ 256 ∧ z0.cVal < 2 ^ 256 ∧ z0.rp < 2 ^ 256 ∧ z0.dW < 2 ^ 256) :
    let k := ecdh4WordsVal inp.1
    let px := ecdh4WordsVal inp.2.1
    let py := ecdh4WordsVal inp.2.2
    let initHost : FifoId → List (BitVec 32) := fun f =>
      match f.val with | 0 => inp.1 | 1 => inp.2.1 | 2 => inp.2.2 | _ => []
    let tv := mkTokVal (catF initHost (catF (catF (pushStage1 px py M.st1)
      (pushStage2 M.st1 M.st2)) (pushZaddu z0)))
    stripPureOps
      ([ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
          (0x0008#32, none, .readClk),
          (0x000a#32, some (true, c0TstartAddr, 4), .pure),
          (0x000c#32, some (true, c0ShAddr, 4), .pure),
          (0x000e#32, none, .pure), (0x0010#32, none, .pure)],
         pop8Trace 0x0408 0 c0K (w8OfNat k),
         [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
         pop8Trace 0x041c 1 c0T0 (w8OfNat px),
         [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
         pop8Trace 0x0430 2 c0T1 (w8OfNat py),
         [(0x001a#32, none, .pure), (0x001c#32, none, .evSet 1#24),
          (0x001e#32, none, .pure), (0x0020#32, none, .pure)],
         push8Trace 0x03f4 2 c0T1 (w8OfNat py),
         [(0x0022#32, none, .pure), (0x0024#32, none, .pure), (0x0026#32, none, .pure),
          (0x002a#32, none, .pure), (0x002e#32, none, .pure)],
         c0Mul2Trace (c0TblX 0) c0T0 c0RodataR2 0x0032#32 px ecdh4R2,
         [(0x0032#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
         [(0x0034#32, none, .pure), (0x0036#32, none, .pure), (0x0038#32, none, .pure)],
         feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 (c0TblX 0) 0x003c#32,
         [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
          (0x0044#32, none, .pure), (0x0048#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T0 c0RodataR 0x004a#32,
         [(0x004a#32, none, .pure), (0x004c#32, none, .pure), (0x004e#32, none, .pure)],
         zeroWTrace 0x0d24#32 c0T2 0x0052#32 8,
         [(0x0052#32, none, .pure), (0x0054#32, none, .pure), (0x0056#32, none, .pure),
          (0x0058#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T2 c0T0 0x005a#32,
         [(0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x005e#32, none, .pure)],
         feDblTrace 0x0604 c0T1 c0T0,
         [(0x0060#32, none, .pure), (0x0062#32, none, .pure), (0x0064#32, none, .pure),
          (0x0066#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T1 c0T2 0x0068#32,
         [(0x0068#32, none, .pure), (0x006a#32, none, .pure), (0x006c#32, none, .pure)],
         feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x0070#32,
         [(0x0070#32, none, .pure), (0x0072#32, none, .pure)],
         evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7),
         [(0x0074#32, none, .pure), (0x0076#32, none, .pure)],
         pop8Trace 0x0430 2 c0T1 (w8OfNat M.st2.dVal),
         [(0x0078#32, none, .pure), (0x007a#32, none, .pure), (0x007c#32, none, .pure),
          (0x007e#32, none, .pure)],
         c0Mul2Trace c0A (c0TblX 0) c0T1 0x0082#32 M.st1.pxM M.st2.dVal,
         [(0x0082#32, none, .pure), (0x0084#32, none, .pure), (0x0086#32, none, .pure)],
         feDblTrace 0x0604 c0T1 c0A,
         [(0x0088#32, none, .pure), (0x008a#32, none, .pure), (0x008c#32, none, .pure),
          (0x008e#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T2 c0T1 0x0090#32,
         [(0x0090#32, none, .pure), (0x0092#32, none, .pure), (0x0094#32, none, .pure),
          (0x0096#32, none, .pure)],
         feSubTrace 0x0544#32 0x04e8#32 c0T1 c0A c0CurX 0x0098#32,
         [(0x0098#32, none, .pure), (0x009a#32, none, .pure), (0x009c#32, none, .pure),
          (0x009e#32, none, .pure)],
         c0Mul2Trace c0T1 c0T0 c0T1 0x00a2#32 M.st2.mm M.st2.dX,
         [(0x00a2#32, none, .pure), (0x00a4#32, none, .pure)],
         push8Trace 0x03e0 0 c0T1 (w8OfNat M.st2.pVal),
         [(0x00a6#32, none, .pure), (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)],
         copy8Trace 0x0480 0x0cfc c0CurX (c0TblX 1),
         [(0x00ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7,
         [(0x00ae#32, none, .pure), (0x00b0#32, some (true, c0IterAddr, 4), .pure)],
         c0ZadduIterTrace 2 2 z0 ].flatten) =
      (blkStage12Z0.ops 0).map (·.toBioIoOp tv) ++ [.evWait (1#32 <<< (evA 0).val)] := by
  intro k px py initHost tv
  have htv0 : ∀ t, tv 0 t = (inp.1 ++ (m2hWords px ecdh4R2 ++ (m2hWords M.st1.pxM M.st2.dVal ++
      (m2hWords M.st2.mm M.st2.dX ++ (w8OfNat M.st2.pVal ++ (m2hWords z0.xIn z0.cVal ++
      (m2hWords z0.rp z0.dW ++ w8OfNat z0.uVal))))))).getD t 0#32 := by
    intro t
    have hA : ∀ {α : Type} (x1 x2 x3 x4 x5 x6 x7 x8 : List α),
        x1 ++ ((x2 ++ (x3 ++ x4 ++ x5)) ++ (x6 ++ x7 ++ x8)) =
        x1 ++ (x2 ++ (x3 ++ (x4 ++ (x5 ++ (x6 ++ (x7 ++ x8)))))) := by
      intros; simp only [List.append_assoc]
    change (inp.1 ++ ((m2hWords px ecdh4R2 ++
      (m2hWords M.st1.pxM M.st2.dVal ++ m2hWords M.st2.mm M.st2.dX ++ w8OfNat M.st2.pVal)) ++
      (m2hWords z0.xIn z0.cVal ++ m2hWords z0.rp z0.dW ++ w8OfNat z0.uVal))).getD t 0#32 = _
    rw [hA]
  have htv1 : ∀ t, tv 1 t = (inp.2.1 ++ (mul2HWords px ecdh4R2 ++
      (mul2HWords M.st1.pxM M.st2.dVal ++ (mul2HWords M.st2.mm M.st2.dX ++
      (mul2HWords z0.xIn z0.cVal ++ (w8OfNat z0.rp2 ++ (w8OfNat z0.rp ++
      mul2HWords z0.rp z0.dW))))))).getD t 0#32 := by
    intro t
    have hA : ∀ {α : Type} (x1 x2 x3 x4 x5 x6 x7 x8 : List α),
        x1 ++ ((x2 ++ (x3 ++ x4)) ++ (x5 ++ x6 ++ x7 ++ x8)) =
        x1 ++ (x2 ++ (x3 ++ (x4 ++ (x5 ++ (x6 ++ (x7 ++ x8)))))) := by
      intros; simp only [List.append_assoc]
    change (inp.2.1 ++ ((mul2HWords px ecdh4R2 ++
      (mul2HWords M.st1.pxM M.st2.dVal ++ mul2HWords M.st2.mm M.st2.dX)) ++
      (mul2HWords z0.xIn z0.cVal ++ w8OfNat z0.rp2 ++ w8OfNat z0.rp ++
       mul2HWords z0.rp z0.dW))).getD t 0#32 = _
    rw [hA]
  have htv2 : ∀ t, tv 2 t = (inp.2.2 ++ (w8OfNat py ++ (mul2HWords py ecdh4R2 ++
      (w8OfNat M.st2.dVal ++ (w8OfNat z0.h2 ++ (w8OfNat z0.aIn ++ (mul2HWords z0.zIn z0.h2 ++
      (w8OfNat z0.cVal ++ (mul2HWords z0.aIn z0.cVal ++ (w8OfNat z0.dVal ++ (w8OfNat z0.qyIn ++
      (mul2HWords z0.qyIn z0.dVal ++ w8OfNat z0.tVal)))))))))))).getD t 0#32 := by
    intro t
    have hA : ∀ {α : Type} (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : List α),
        x1 ++ (((x2 ++ x3) ++ x4) ++ (x5 ++ x6 ++ x7 ++ x8 ++ x9 ++ x10 ++ x11 ++ x12 ++ x13)) =
        x1 ++ (x2 ++ (x3 ++ (x4 ++ (x5 ++ (x6 ++ (x7 ++ (x8 ++ (x9 ++ (x10 ++ (x11 ++
          (x12 ++ x13))))))))))) := by
      intros; simp only [List.append_assoc]
    change (inp.2.2 ++ (((w8OfNat py ++ mul2HWords py ecdh4R2) ++ w8OfNat M.st2.dVal) ++
      (w8OfNat z0.h2 ++ w8OfNat z0.aIn ++ mul2HWords z0.zIn z0.h2 ++ w8OfNat z0.cVal ++
       mul2HWords z0.aIn z0.cVal ++ w8OfNat z0.dVal ++ w8OfNat z0.qyIn ++
       mul2HWords z0.qyIn z0.dVal ++ w8OfNat z0.tVal))).getD t 0#32 = _
    rw [hA]
  have htv3 : ∀ t, tv 3 t = (m2hWords py ecdh4R2 ++ (w8OfNat M.st1.y2M ++ (w8OfNat M.st2.y1p ++
      (m2hWords z0.zIn z0.h2 ++ (m2hWords z0.aIn z0.cVal ++ (w8OfNat z0.w2 ++
      (m2hWords z0.qyIn z0.dVal ++ w8OfNat z0.qyNew))))))).getD t 0#32 := by
    intro t
    have hA : ∀ {α : Type} (a b c d e f g h : List α),
        [] ++ (((a ++ b) ++ c) ++ (d ++ e ++ f ++ g ++ h)) =
        a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ h)))))) := by
      intros; simp only [List.nil_append, List.append_assoc]
    change ([] ++ (((m2hWords py ecdh4R2 ++ w8OfNat M.st1.y2M) ++ w8OfNat M.st2.y1p) ++
      (m2hWords z0.zIn z0.h2 ++ m2hWords z0.aIn z0.cVal ++ w8OfNat z0.w2 ++
       m2hWords z0.qyIn z0.dVal ++ w8OfNat z0.qyNew))).getD t 0#32 = _
    rw [hA]
  have hkEq : w8OfNat k = inp.1 := w8OfNat_ecdh4WordsVal inp.1 hkL
  have hpxEq : w8OfNat px = inp.2.1 := w8OfNat_ecdh4WordsVal inp.2.1 hpxL
  have hpyEq : w8OfNat py = inp.2.2 := w8OfNat_ecdh4WordsVal inp.2.2 hpyL
  have hgk := map_tokPop8_eq (f := 0) (t := 0) (tv := tv) (w8_len k)
    (fun i hi => by
      rw [htv0, Nat.zero_add, hkEq]
      exact getD_slice_head (by omega))
  have hgpx := map_tokPop8_eq (f := 1) (t := 0) (tv := tv) (w8_len px)
    (fun i hi => by
      rw [htv1, Nat.zero_add, hpxEq]
      exact getD_slice_head (by omega))
  have hgpy := map_tokPop8_eq (f := 2) (t := 0) (tv := tv) (w8_len py)
    (fun i hi => by
      rw [htv2, Nat.zero_add, hpyEq]
      exact getD_slice_head (by omega))
  have hgpy2 := map_tokPush8_eq (f := 2) (t := 8) (tv := tv) (w8_len py)
    (fun i hi => by
      rw [htv2, getD_skip_eq hpyL]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm0 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 8) (th := 8) (tv := tv)
    hpxLt ecdh4R2_lt
    (fun i hi => by
      rw [htv0, getD_skip_eq hkL]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv1, getD_skip_eq hpxL]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hd2 := map_tokPop8_eq (f := 2) (t := 28) (tv := tv) (w8_len M.st2.dVal)
    (fun i hi => by
      rw [htv2, getD_skip_step hpyL (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm1 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 20) (th := 20) (tv := tv)
    hs1 hs2.1
    (fun i hi => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hm2 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 32) (th := 32) (tv := tv)
    hs2.2.1 hs2.2.2
    (fun i hi => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hpv := map_tokPush8_eq (f := 0) (t := 44) (tv := tv) (w8_len M.st2.pVal)
    (fun i hi => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (m2h_len _ _) (by decide), getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hh2 := map_tokPush8_eq (f := 2) (t := 36) (tv := tv) (w8_len z0.h2)
    (fun i hi => by
      rw [htv2, getD_skip_step hpyL (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have ha := map_tokPush8_eq (f := 2) (t := 44) (tv := tv) (w8_len z0.aIn)
    (fun i hi => by
      rw [htv2, getD_skip_step hpyL (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hc := map_tokPush8_eq (f := 2) (t := 64) (tv := tv) (w8_len z0.cVal)
    (fun i hi => by
      rw [htv2, getD_skip_step hpyL (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm3 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 52) (th := 44) (tv := tv)
    hz0.1 hz0.2.1
    (fun i hi => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (m2h_len _ _) (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hw2 := map_tokPop8_eq (f := 3) (t := 52) (tv := tv) (w8_len z0.w2)
    (fun i hi => by
      rw [htv3, getD_skip_step (m2h_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hdv := map_tokPush8_eq (f := 2) (t := 84) (tv := tv) (w8_len z0.dVal)
    (fun i hi => by
      rw [htv2, getD_skip_step hpyL (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hrp2 := map_tokPop8_eq (f := 1) (t := 56) (tv := tv) (w8_len z0.rp2)
    (fun i hi => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hrp := map_tokPop8_eq (f := 1) (t := 64) (tv := tv) (w8_len z0.rp)
    (fun i hi => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm4 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 64) (th := 72) (tv := tv)
    hz0.2.2.1 hz0.2.2.2
    (fun i hi => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (m2h_len _ _) (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i _ => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_eq (w8_len _)])
  have hu := map_tokPush8_eq (f := 0) (t := 76) (tv := tv) (w8_len z0.uVal)
    (fun i _ => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (m2h_len _ _) (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_eq (m2h_len _ _)])
  have hmap : ∀ {α β : Type} (f : α → β) (x y : List α) (z : List β),
      (x ++ y).map f ++ z = x.map f ++ (y.map f ++ z) := fun _ _ _ _ => by simp
  rw [c0_blk1_lhs_eq k px py M z0 hpxLt hs1 hs2 hz0, c0_blk1_ops_split, hmap]
  exact congr (congrArg List.append
      (c0_blk1_combine_a tv _ _ _ _ _ _ _ _ _ hgk hgpx hgpy hgpy2 hm0 hd2 hm1 hm2 hpv).symm)
    (c0_blk1_combine_b tv _ _ _ _ _ _ _ _ _ _ hh2 ha hc hm3 hw2 hdv hrp2 hrp hm4 hu).symm

private theorem c0_strip_sg1Bwd0 (M : Ecdh4Model)
    (hbs0 : let bs := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
      bs.xIn < 2 ^ 256 ∧ bs.invZ2 < 2 ^ 256 ∧ bs.yIn < 2 ^ 256 ∧ bs.invZ3 < 2 ^ 256) :
    let bs0 := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
    BioIoOp.evWait (1#32 <<< (evA 2).val) ::
      stripPureOps
        ([ [(0x0146#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 14,
           [(0x0148#32, none, .pure), (0x014a#32, some (true, c0IterAddr, 4), .pure)],
           c0BwdIterTrace 0 7 bs0 ].flatten) =
      (blkSafeGcd1Bwd0.ops 0).map (·.toBioIoOp (mkTokVal (catF (pushSafeGcd M.sg1)
        (pushBwd bs0 (M.fwd6.h2s 5) false)))) ++
      [.evWait (1#32 <<< (evA 1).val)] := by
  dsimp only
  let bs0 := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
  let tv := mkTokVal (catF (pushSafeGcd M.sg1) (pushBwd bs0 (M.fwd6.h2s 5) false))
  have hp0 := map_tokPop8_eq (f := 1) (t := 8) (tv := tv) (w8_len bs0.invZ2)
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_1 M.sg1) (by omega)]
      simp only [pushBwd, fid1_val, show 8 + i - 8 = i by omega, List.append_assoc]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm1 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 8) (th := 16) (tv := tv)
    hbs0.1 hbs0.2.1
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_0 M.sg1) (by omega)]
      simp only [pushBwd, fid0_val, show 8 + i - 8 = i by omega, List.append_assoc]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_1 M.sg1) (by omega)]
      simp only [pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hp1 := map_tokPop8_eq (f := 1) (t := 28) (tv := tv) (w8_len bs0.invZ3)
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_1 M.sg1) (by omega)]
      simp only [pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hp2 := map_tokPop8_eq (f := 1) (t := 36) (tv := tv) (w8_len bs0.yIn)
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_1 M.sg1) (by omega)]
      simp only [pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 28) (th := 44) (tv := tv)
    hbs0.2.2.1 hbs0.2.2.2
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_0 M.sg1) (by omega)]
      simp only [pushBwd, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, m2h_len, Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [m2h_len]; omega))
    (fun i _ => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_1 M.sg1) (by omega)]
      simp only [pushBwd, fid1_val, List.append_assoc]
      rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        show 44 + i - 8 - 8 - 12 - 8 - 8 = i by omega])
  have hp3 := map_tokPush8_eq (f := 0) (t := 40) (tv := tv) (w8_len bs0.yRaw)
    (fun i _ => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_0 M.sg1) (by omega)]
      simp only [pushBwd, fid0_val, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), show 40 + i - 8 - 12 - 8 - 12 = i by omega])
  have hnb0 : nextBank3 0 = 1 := rfl
  have hb0raw := c0_strip_bwd_raw 0 7 bs0 hbs0.1 hbs0.2.1 hbs0.2.2.1 hbs0.2.2.2
  rw [c0_ops_sg1Bwd0]
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil, c0_strip_evAdv14,
    stripPureOps_cons_pure, stripPureOps_nil, List.map_append]
  change BioIoOp.evWait (1#32 <<< (evA 2).val) ::
      ([] ++ ([.evWait (1#32 <<< (evA 0).val)] ++
        ([] ++ (stripPureOps (c0BwdIterTrace 0 7 bs0) ++ [])))) = _
  rw [hb0raw, hnb0, hp0, hm1, hp1, hp2, hm2, hp3]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
    List.nil_append, List.cons_append, List.append_assoc]
  rfl

private theorem c0_win64_preEq (k : Nat) (acc : Ecdh4Acc) (mag sgn : Nat) (zq : Bool) (a0 : Nat) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    (blkWin64DblPre.ops 0).map
      (·.toBioIoOp (mkTokVal (catF (pushWin64 k) (pushDblPre acc true mag sgn zq a0)))) =
    [.evWait (1#32 <<< (evA 1).val), .fifoPush 0 topM, .fifoPush 2 topM] ++
    ((blkDblPreScan 2).ops 0).map
      (·.toBioIoOp (mkTokVal (pushDblPre acc true mag sgn zq a0))) := by
  let tv1 := mkTokVal (catF (pushWin64 k) (pushDblPre acc true mag sgn zq a0))
  let tv2 := mkTokVal (pushDblPre acc true mag sgn zq a0)
  have hpx1 := map_tokPush8_eq (f := 2) (t := 1) (tv := tv1) (w8_len acc.x)
    (fun i hi => by
      simp only [tv1, mkTokVal, catF, pushWin64, pushDblPre, fid2_val]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, List.length_singleton, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpx2 := map_tokPush8_eq (f := 2) (t := 0) (tv := tv2) (w8_len acc.x)
    (fun i hi => by
      simp only [tv2, mkTokVal, pushDblPre, fid2_val, Nat.zero_add]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  rw [c0_ops_win64DblPre, c0_ops_dblPreScan 2]
  simp only [List.map_append]
  rw [hpx1, hpx2]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
    mkTokVal, catF, pushWin64, pushDblPre, fid0_val, fid2_val, ↓reduceIte,
    List.getD_cons_zero, List.getD_cons_succ, List.nil_append, List.cons_append]

private theorem c0_strip_win64_aux (k : Nat) (M : Ecdh4Model) (rem : Nat)
    (htX : ∀ i, M.bwd7.tblX i < 2 ^ 256) (htY : ∀ i < 8, M.bwd7.tblY i < p256)
    (hle : rem ≤ 63) (hrem : 63 - rem = 0) (hremZ : (rem == 0) = false) (hmod : rem % 3 = 0)
    (hwin64Eq : M.win64 = ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 0) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    let d4 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    BioIoOp.evWait (1#32 <<< (evA 1).val) ::
      stripPureOps
        ([ [(0x018e#32, some (false, c0K + 28#32, 4), .pure),
            (0x0192#32, none, .pure),
            (0x0194#32, none, .fifoPush 0 topM),
            (0x0196#32, none, .fifoPush 2 topM),
            (0x0198#32, none, .pure), (0x019a#32, none, .pure), (0x019c#32, none, .pure)],
           c0Win64LoopTrace 8,
           [(0x01ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7,
           [(0x01ae#32, none, .pure), (0x01b2#32, some (true, c0IterAddr, 4), .pure)],
           c0WinLoopTrace k M.bwd7.tblX M.bwd7.tblY (rem + 1) 2 ].flatten) =
      (blkWin64DblPre.ops 0).map (·.toBioIoOp (mkTokVal (catF (pushWin64 k)
        (pushDblPre M.win64 true d4.mag d4.sgn d4.zeroQ d4.a0)))) ++
      chainIoOps (ecdh4WinBodyEntries 0 d4 m) 0 ++
      chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY rem 0) 0 ++
      [.evWait (1#32 <<< (evA 0).val)] := by
  dsimp only
  let d4 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
  let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
  have hacc := hwin64Eq ▸ ecdh4MainAcc_lt k M.bwd7.tblX M.bwd7.tblY htX htY 0
  have hd4 := mkDbl4_lt k 63 M.bwd7.tblX M.bwd7.tblY M.win64 htX htY
  have hw0 := c0_strip_dblN_scan 2 M.win64 d4 m hacc hd4 rfl rfl false
  have hrest := c0_strip_winLoop k M.bwd7.tblX M.bwd7.tblY htX htY rem 0 hle
  have hfin : c0Fin3Add 0 rem = 0 := by
    ext
    simp [c0Fin3Add, hmod]
  have hnb2 : nextBank3 2 = 0 := rfl
  rw [hfin] at hrest
  rw [hnb2] at hw0
  have hloop : c0WinLoopTrace k M.bwd7.tblX M.bwd7.tblY (rem + 1) 2 =
      c0WinTrace 2 63 M.win64 d4 m false ++ c0WinLoopTrace k M.bwd7.tblX M.bwd7.tblY rem 0 := by
    change c0WinTrace 2 (63 - (63 - rem)) (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY (63 - rem))
      _ _ (rem == 0) ++ c0WinLoopTrace k M.bwd7.tblX M.bwd7.tblY rem (nextBank3 2) = _
    rw [hrem, hremZ, hnb2, ← hwin64Eq]
  rw [hloop, c0_win64_preEq k M.win64 d4.mag d4.sgn d4.zeroQ d4.a0]
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
    c0_strip_win64Loop, c0_strip_evAdv7, stripPureOps_cons_pure, stripPureOps_cons_push,
    stripPureOps_nil, List.nil_append, List.cons_append, List.append_nil]
  rw [strip_chain_cons hw0 hrest]
  simp only [List.append_assoc]
  rfl

private theorem c0_strip_win64 (k : Nat) (M : Ecdh4Model)
    (htX : ∀ i, M.bwd7.tblX i < 2 ^ 256) (htY : ∀ i < 8, M.bwd7.tblY i < p256)
    (hwin64Eq : M.win64 = ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 0) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    let d4 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    BioIoOp.evWait (1#32 <<< (evA 1).val) ::
      stripPureOps
        ([ [(0x018e#32, some (false, c0K + 28#32, 4), .pure),
            (0x0192#32, none, .pure),
            (0x0194#32, none, .fifoPush 0 topM),
            (0x0196#32, none, .fifoPush 2 topM),
            (0x0198#32, none, .pure), (0x019a#32, none, .pure), (0x019c#32, none, .pure)],
           c0Win64LoopTrace 8,
           [(0x01ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7,
           [(0x01ae#32, none, .pure), (0x01b2#32, some (true, c0IterAddr, 4), .pure)],
           c0WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2 ].flatten) =
      (blkWin64DblPre.ops 0).map (·.toBioIoOp (mkTokVal (catF (pushWin64 k)
        (pushDblPre M.win64 true d4.mag d4.sgn d4.zeroQ d4.a0)))) ++
      chainIoOps (ecdh4WinBodyEntries 0 d4 m) 0 ++
      chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY 63 0) 0 ++
      [.evWait (1#32 <<< (evA 0).val)] :=
  c0_strip_win64_aux k M 63 htX htY (Nat.le_refl 63) rfl rfl rfl hwin64Eq

private theorem c0_strip_tail (M : Ecdh4Model)
    (hd1 : M.dbl1Step.dVal < 2 ^ 256 ∧ M.dbl1Step.xIn < 2 ^ 256 ∧
      M.dbl1Step.aIn < 2 ^ 256 ∧ M.dbl1Step.dX < 2 ^ 256)
    (hxf : M.xFin < 2 ^ 256) (hd2 : M.d2 < 2 ^ 256) :
    let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
    BioIoOp.evWait (1#32 <<< (evA 0).val) ::
      stripPureOps
        ([ [(0x01c6#32, none, .fifoPop 1 eqW),
            (0x01c8#32, some (true, c0ZeroPAddr, 4), .pure),
            (0x01ca#32, none, .pure), (0x01cc#32, none, .pure), (0x01ce#32, none, .pure)],
           copy8Trace 0x0480 0x0cfc c0CurX c0Qx,
           [(0x01d0#32, none, .pure), (0x01d2#32, none, .pure), (0x01d4#32, none, .pure)],
           copy8Trace 0x0480 0x0cfc c0SavedX c0CurX,
           [(0x01d6#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
           [(0x01d8#32, none, .pure), (0x01da#32, none, .pure), (0x01dc#32, none, .pure)],
           c0DblNTrace 1 false 0 M.win0Dbl4.accOut.x 0 0 false [M.dbl1Step],
           [(0x01de#32, some (false, c0ZeroPAddr, 4), .pure),
            (0x01e0#32, none, .pure), (0x01e4#32, none, .pure),
            (0x01e6#32, none, .pure), (0x01e8#32, none, .pure)],
           cmov8Trace 0x0486 0x0d0c c0CurX c0Qx,
           [(0x01ea#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
           [(0x01ec#32, none, .pure), (0x01ee#32, none, .pure)],
           evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7),
           [(0x01f0#32, none, .pure), (0x01f2#32, none, .pure)],
           pop8Trace 0x041c 1 c0T0 (w8OfNat M.d2),
           [(0x01f4#32, none, .pure), (0x01f6#32, none, .pure), (0x01f8#32, none, .pure),
            (0x01fa#32, none, .pure)],
           c0Mul2Trace c0CurX c0CurX c0T0 0x01fe#32 M.xFin M.d2,
           [(0x01fe#32, none, .pure), (0x0200#32, none, .pure)],
           push8Trace 0x03f4 2 c0CurX (w8OfNat M.sharedRaw),
           [(0x0202#32, none, .fifoPop 1 0#32),
            (0x0204#32, none, .readClk),
            (0x0206#32, some (false, c0TstartAddr, 4), .pure),
            (0x0208#32, none, .pure), (0x020a#32, none, .pure), (0x020c#32, none, .pure),
            (0x020e#32, none, .fifoPushAny 3),
            (0x0210#32, none, .halt)] ].flatten) =
      chainIoOps
        [(blkStage8EqDblPre,
            mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
              (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))),
         (blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
         (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))] 0 := by
  dsimp only
  let tv8 := mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
    (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))
  let tv10 := mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M))
  have hpx8 := map_tokPush8_eq (f := 2) (t := 1) (tv := tv8) (w8_len M.win0Dbl4.accOut.x)
    (fun i hi => by
      simp only [tv8, mkTokVal, catF, pushStage8Eq, pushDblPre, fid2_val]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, List.length_singleton, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hdbl := c0_strip_dblIter 2 M.dbl1Step true hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2
  simp only [↓reduceIte, nextBank3] at hdbl
  have hpd2 := map_tokPop8_eq (f := 1) (t := 8) (tv := tv10) (w8_len M.d2)
    (fun i hi => by
      simp only [tv10, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_1 M.sg2) (by omega)]
      simp only [pushStage10, fid1_val, show 8 + i - 8 = i by omega, List.append_assoc]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm10 := map_tokMul2Master_eq (m2h := 0) (h2m := 1) (tm := 8) (th := 16) (tv := tv10)
    hxf hd2
    (fun i _ => by
      simp only [tv10, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_0 M.sg2) (by omega)]
      simp only [pushStage10, fid0_val, show 8 + i - 8 = i by omega])
    (fun i hi => by
      simp only [tv10, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_1 M.sg2) (by omega)]
      simp only [pushStage10, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hpsh := map_tokPush8_eq (f := 2) (t := 40) (tv := tv10) (w8_len M.sharedRaw)
    (fun i hi => by
      simp only [tv10, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_2 M.sg2) (by omega)]
      simp only [pushStage10, fid2_val, show 40 + i - 40 = i by omega]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hack : tv10 1 28 = 0#32 := by
    simp only [tv10, mkTokVal, catF]
    rw [getD_skip_l (pushSafeGcd_len_1 M.sg2) (by decide)]
    simp only [pushStage10, fid1_val, List.append_assoc]
    simp only [gskip0, w8_len, mul2H_len, Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl]
    rfl
  have heB1 : (4#32 : BitVec 32) <<< 7 = 1#32 <<< (evB 1).val := by decide
  have hnb1 : nextBank3 1 = 2 := rfl
  have h10 : BioIoOp.evWait (1#32 <<< (evA 0).val) ::
      (BioIoOp.evWait (1#32 <<< (evA 1).val) ::
        (BioIoOp.evWait (1#32 <<< (evB 1).val) ::
          ((w8OfNat M.d2).map (.fifoPop 1) ++
            (feMul2IoOps 0 1 (fe8OfNat M.xFin) (fe8OfNat M.d2) ++
              ((w8OfNat M.sharedRaw).map (.fifoPush 2) ++
                [.fifoPop 1 0#32, .fifoPushAny 3, .halt]))))) =
      (blkSafeGcd2Stage10.ops 0).map (·.toBioIoOp tv10) := by
    rw [c0_ops_sg2Stage10]
    simp only [List.map_append]
    rw [hpd2, hm10, hpsh]
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, hack,
      List.nil_append, List.cons_append, List.append_assoc]
  have hdblS : BioIoOp.evWait (1#32 <<< (evA 2).val) ::
      (stripPureOps (c0DblIterTrace 2 M.dbl1Step) ++
        (.evWait (1#32 <<< (evA 1).val) :: .evWait (1#32 <<< (evB 1).val) ::
          ((w8OfNat M.d2).map (.fifoPop 1) ++
            (feMul2IoOps 0 1 (fe8OfNat M.xFin) (fe8OfNat M.d2) ++
              ((w8OfNat M.sharedRaw).map (.fifoPush 2) ++
                [.fifoPop 1 0#32, .fifoPushAny 3, .halt]))))) =
      ((blkDblIterLast 2).ops 0).map (·.toBioIoOp (mkTokVal (pushDblIter M.dbl1Step true))) ++
      (blkSafeGcd2Stage10.ops 0).map (·.toBioIoOp tv10) :=
    strip_chain_cons hdbl h10
  simp only [chainIoOps_cons, chainIoOps_nil, List.append_nil,
    c0DblNTrace, c0DblLoopTrace, Bool.false_eq_true, ↓reduceIte,
    stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    stripPureOps_copy8, stripPureOps_cmov8, stripPureOps_evWait, stripPureOps_evAdvWaitA,
    strip_push8_w8, strip_pop8_w8, c0_strip_evAdv0,
    c0_strip_mul2 _ _ _ _ _ _ hxf hd2, hnb1, heB1,
    stripPureOps_cons_pure, stripPureOps_cons_pop, stripPureOps_cons_readClk,
    stripPureOps_cons_pushAny, stripPureOps_cons_halt, stripPureOps_nil,
    List.nil_append, List.cons_append, List.append_assoc]
  rw [← List.cons_append, hdblS, c0_ops_stage8EqDblPre]
  generalize ((blkDblIterLast 2).ops 0).map (·.toBioIoOp (mkTokVal (pushDblIter M.dbl1Step true))) =
    Ld1
  generalize (blkSafeGcd2Stage10.ops 0).map (·.toBioIoOp tv10) = L10
  simp only [List.map_append]
  rw [hpx8]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
    mkTokVal, catF, pushStage8Eq, fid1_val, List.getD_cons_zero,
    List.nil_append, List.cons_append]

private theorem flatten_split_c0
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
     a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32
     a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48
     z1 z2 z3 z4 z5
     s1 s2 s3 s4
     b1 b2 b3 b4 b5 b6
     w1 w2 w3 w4 w5 w6
     t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 :
     List CoreStepSpec) :
    [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
     a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32,
     a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48,
     z1, z2, z3, z4, z5, s1, s2, s3, s4, b1, b2, b3, b4, b5, b6,
     w1, w2, w3, w4, w5, w6,
     t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
     t20, t21].flatten =
    [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
     a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32,
     a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48].flatten ++
    (z1 ++ (z2 ++ (z3 ++ (z4 ++ (z5 ++
    ([s1, s2, s3, s4].flatten ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++
    ([w1, w2, w3, w4, w5, w6].flatten ++
     [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
      t20, t21].flatten))))))))))))) := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem strip_split_15 (a b c d e f g h i j k l m n o : List CoreStepSpec) :
    stripPureOps (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ (h ++
      (i ++ (j ++ (k ++ (l ++ (m ++ (n ++ o)))))))))))))) =
    stripPureOps a ++ (stripPureOps b ++ (stripPureOps c ++ (stripPureOps d ++
    (stripPureOps e ++ (stripPureOps f ++ (stripPureOps g ++ (stripPureOps h ++
    (stripPureOps i ++ (stripPureOps j ++ (stripPureOps k ++ (stripPureOps l ++
    (stripPureOps m ++ (stripPureOps n ++ stripPureOps o))))))))))))) := by
  simp only [stripPureOps_append]

private theorem c0_trace_split (k px py : Nat) (M : Ecdh4Model) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
    stripPureOps (core0FullTraceOf k px py M) =
      stripPureOps
        ([ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
            (0x0008#32, none, .readClk),
            (0x000a#32, some (true, c0TstartAddr, 4), .pure),
            (0x000c#32, some (true, c0ShAddr, 4), .pure),
            (0x000e#32, none, .pure), (0x0010#32, none, .pure)],
           pop8Trace 0x0408 0 c0K (w8OfNat k),
           [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
           pop8Trace 0x041c 1 c0T0 (w8OfNat px),
           [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
           pop8Trace 0x0430 2 c0T1 (w8OfNat py),
           [(0x001a#32, none, .pure), (0x001c#32, none, .evSet 1#24),
            (0x001e#32, none, .pure), (0x0020#32, none, .pure)],
           push8Trace 0x03f4 2 c0T1 (w8OfNat py),
           [(0x0022#32, none, .pure), (0x0024#32, none, .pure), (0x0026#32, none, .pure),
            (0x002a#32, none, .pure), (0x002e#32, none, .pure)],
           c0Mul2Trace (c0TblX 0) c0T0 c0RodataR2 0x0032#32 px ecdh4R2,
           [(0x0032#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
           [(0x0034#32, none, .pure), (0x0036#32, none, .pure), (0x0038#32, none, .pure)],
           feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T0 (c0TblX 0) 0x003c#32,
           [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
            (0x0044#32, none, .pure), (0x0048#32, none, .pure)],
           feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T0 c0RodataR 0x004a#32,
           [(0x004a#32, none, .pure), (0x004c#32, none, .pure), (0x004e#32, none, .pure)],
           zeroWTrace 0x0d24#32 c0T2 0x0052#32 8,
           [(0x0052#32, none, .pure), (0x0054#32, none, .pure), (0x0056#32, none, .pure),
            (0x0058#32, none, .pure)],
           feSubTrace 0x0544#32 0x04e8#32 c0T2 c0T2 c0T0 0x005a#32,
           [(0x005a#32, none, .pure), (0x005c#32, none, .pure), (0x005e#32, none, .pure)],
           feDblTrace 0x0604 c0T1 c0T0,
           [(0x0060#32, none, .pure), (0x0062#32, none, .pure), (0x0064#32, none, .pure),
            (0x0066#32, none, .pure)],
           feSubTrace 0x0544#32 0x04e8#32 c0T0 c0T1 c0T2 0x0068#32,
           [(0x0068#32, none, .pure), (0x006a#32, none, .pure), (0x006c#32, none, .pure)],
           feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp c0T2 c0T0 0x0070#32,
           [(0x0070#32, none, .pure), (0x0072#32, none, .pure)],
           evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7),
           [(0x0074#32, none, .pure), (0x0076#32, none, .pure)],
           pop8Trace 0x0430 2 c0T1 (w8OfNat M.st2.dVal),
           [(0x0078#32, none, .pure), (0x007a#32, none, .pure), (0x007c#32, none, .pure),
            (0x007e#32, none, .pure)],
           c0Mul2Trace c0A (c0TblX 0) c0T1 0x0082#32 M.st1.pxM M.st2.dVal,
           [(0x0082#32, none, .pure), (0x0084#32, none, .pure), (0x0086#32, none, .pure)],
           feDblTrace 0x0604 c0T1 c0A,
           [(0x0088#32, none, .pure), (0x008a#32, none, .pure), (0x008c#32, none, .pure),
            (0x008e#32, none, .pure)],
           feSubTrace 0x0544#32 0x04e8#32 c0CurX c0T2 c0T1 0x0090#32,
           [(0x0090#32, none, .pure), (0x0092#32, none, .pure), (0x0094#32, none, .pure),
            (0x0096#32, none, .pure)],
           feSubTrace 0x0544#32 0x04e8#32 c0T1 c0A c0CurX 0x0098#32,
           [(0x0098#32, none, .pure), (0x009a#32, none, .pure), (0x009c#32, none, .pure),
            (0x009e#32, none, .pure)],
           c0Mul2Trace c0T1 c0T0 c0T1 0x00a2#32 M.st2.mm M.st2.dX,
           [(0x00a2#32, none, .pure), (0x00a4#32, none, .pure)],
           push8Trace 0x03e0 0 c0T1 (w8OfNat M.st2.pVal),
           [(0x00a6#32, none, .pure), (0x00a8#32, none, .pure), (0x00aa#32, none, .pure)],
           copy8Trace 0x0480 0x0cfc c0CurX (c0TblX 1),
           [(0x00ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7,
           [(0x00ae#32, none, .pure), (0x00b0#32, some (true, c0IterAddr, 4), .pure)],
           c0ZadduIterTrace 2 2 (zadduStepAt M.st1 M.st2 0) ].flatten) ++
      (stripPureOps (c0ZadduIterTrace 0 3 (zadduStepAt M.st1 M.st2 1)) ++
      (stripPureOps (c0ZadduIterTrace 1 4 (zadduStepAt M.st1 M.st2 2)) ++
      (stripPureOps (c0ZadduIterTrace 2 5 (zadduStepAt M.st1 M.st2 3)) ++
      (stripPureOps (c0ZadduIterTrace 0 6 (zadduStepAt M.st1 M.st2 4)) ++
      (stripPureOps (c0ZadduIterTrace 1 7 (zadduStepAt M.st1 M.st2 5)) ++
      (stripPureOps
        ([ [(0x0146#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 14,
           [(0x0148#32, none, .pure), (0x014a#32, some (true, c0IterAddr, 4), .pure)],
           c0BwdIterTrace 0 7 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) ].flatten) ++
      (stripPureOps (c0BwdIterTrace 1 6 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1)) ++
      (stripPureOps (c0BwdIterTrace 2 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2)) ++
      (stripPureOps (c0BwdIterTrace 0 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3)) ++
      (stripPureOps (c0BwdIterTrace 1 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4)) ++
      (stripPureOps (c0BwdIterTrace 2 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5)) ++
      (stripPureOps (c0BwdIterTrace 0 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6)) ++
      (stripPureOps
        ([ [(0x018e#32, some (false, c0K + 28#32, 4), .pure),
            (0x0192#32, none, .pure),
            (0x0194#32, none, .fifoPush 0 topM),
            (0x0196#32, none, .fifoPush 2 topM),
            (0x0198#32, none, .pure), (0x019a#32, none, .pure), (0x019c#32, none, .pure)],
           c0Win64LoopTrace 8,
           [(0x01ac#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 7,
           [(0x01ae#32, none, .pure), (0x01b2#32, some (true, c0IterAddr, 4), .pure)],
           c0WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2 ].flatten) ++
       stripPureOps
        ([ [(0x01c6#32, none, .fifoPop 1 eqW),
            (0x01c8#32, some (true, c0ZeroPAddr, 4), .pure),
            (0x01ca#32, none, .pure), (0x01cc#32, none, .pure), (0x01ce#32, none, .pure)],
           copy8Trace 0x0480 0x0cfc c0CurX c0Qx,
           [(0x01d0#32, none, .pure), (0x01d2#32, none, .pure), (0x01d4#32, none, .pure)],
           copy8Trace 0x0480 0x0cfc c0SavedX c0CurX,
           [(0x01d6#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
           [(0x01d8#32, none, .pure), (0x01da#32, none, .pure), (0x01dc#32, none, .pure)],
           c0DblNTrace 1 false 0 M.win0Dbl4.accOut.x 0 0 false [M.dbl1Step],
           [(0x01de#32, some (false, c0ZeroPAddr, 4), .pure),
            (0x01e0#32, none, .pure), (0x01e4#32, none, .pure),
            (0x01e6#32, none, .pure), (0x01e8#32, none, .pure)],
           cmov8Trace 0x0486 0x0d0c c0CurX c0Qx,
           [(0x01ea#32, none, .pure)], evAdvWaitATrace 0x0464 c0ShAddr 0,
           [(0x01ec#32, none, .pure), (0x01ee#32, none, .pure)],
           evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7),
           [(0x01f0#32, none, .pure), (0x01f2#32, none, .pure)],
           pop8Trace 0x041c 1 c0T0 (w8OfNat M.d2),
           [(0x01f4#32, none, .pure), (0x01f6#32, none, .pure), (0x01f8#32, none, .pure),
            (0x01fa#32, none, .pure)],
           c0Mul2Trace c0CurX c0CurX c0T0 0x01fe#32 M.xFin M.d2,
           [(0x01fe#32, none, .pure), (0x0200#32, none, .pure)],
           push8Trace 0x03f4 2 c0CurX (w8OfNat M.sharedRaw),
           [(0x0202#32, none, .fifoPop 1 0#32),
            (0x0204#32, none, .readClk),
            (0x0206#32, some (false, c0TstartAddr, 4), .pure),
            (0x0208#32, none, .pure), (0x020a#32, none, .pure), (0x020c#32, none, .pure),
            (0x020e#32, none, .fifoPushAny 3),
            (0x0210#32, none, .halt)] ].flatten)))))))))))))) := by
  dsimp only
  unfold core0FullTraceOf
  dsimp only
  rw [← strip_split_15]
  exact congrArg stripPureOps (flatten_split_c0
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private theorem core0_stripPureOps_of (inp : P256Ecdh4Input) (M : Ecdh4Model)
    (hkL : inp.1.length = 8) (hpxL : inp.2.1.length = 8) (hpyL : inp.2.2.length = 8)
    (hpxLt : ecdh4WordsVal inp.2.1 < 2 ^ 256)
    (hs1Lt : M.st1.pxM < 2 ^ 256 ∧ M.st1.pyM < 2 ^ 256 ∧
      M.st1.y2M < 2 ^ 256 ∧ M.st1.tblY0 < 2 ^ 256)
    (hs2Lt : M.st2.x1p < 2 ^ 256 ∧ M.st2.y1p < 2 ^ 256 ∧
      M.st2.x2Out < 2 ^ 256 ∧ M.st2.y2p < 2 ^ 256 ∧
      M.st2.dVal < 2 ^ 256 ∧ M.st2.mm < 2 ^ 256 ∧ M.st2.dX < 2 ^ 256)
    (hfwd6Eq : M.fwd6 = ecdh4FwdRun M.st1 M.st2 6)
    (hinv8Lt : M.sg1.dOut < 2 ^ 256)
    (hbwd7Eq : M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7)
    (htY0 : M.st1.tblY0 < p256)
    (hwin64Eq : M.win64 = ecdh4MainAcc (ecdh4WordsVal inp.1) M.bwd7.tblX M.bwd7.tblY 0)
    (hd1Lt : M.dbl1Step.dVal < 2 ^ 256 ∧ M.dbl1Step.xIn < 2 ^ 256 ∧
      M.dbl1Step.aIn < 2 ^ 256 ∧ M.dbl1Step.dX < 2 ^ 256)
    (hxf : M.xFin < 2 ^ 256) (hd2 : M.d2 < 2 ^ 256) :
    stripPureOps (core0FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
      (ecdh4WordsVal inp.2.2) M) =
      chainIoOps (ecdh4ChainOf inp M) 0 := by
  have hfwd := ecdh4FwdRun_lt M.st1 M.st2 hs1Lt ⟨hs2Lt.1, hs2Lt.2.1, hs2Lt.2.2.1, hs2Lt.2.2.2.1⟩
  have hzLt : ∀ d, let z := zadduStepAt M.st1 M.st2 d
      z.xIn < 2 ^ 256 ∧ z.cVal < 2 ^ 256 ∧ z.rp < 2 ^ 256 ∧ z.dW < 2 ^ 256 := by
    intro d
    have hst := hfwd d
    have hz := mkZadduStep_lt _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1
    exact ⟨hz.1, hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.1,
      hz.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hfwd6 := hfwd6Eq ▸ hfwd 6
  have hbwdAt := fun d => ecdh4BwdStepAt_lt M.fwd6 M.sg1.dOut d hinv8Lt hfwd6.2.2.2.2.2.1
    hfwd6.2.2.2.2.2.2.1
  have hbwd7Lt := hbwd7Eq ▸ ecdh4BwdRun_lt M.fwd6 M.sg1.dOut hinv8Lt hfwd6.2.2.2.2.2.1
    hfwd6.2.2.2.2.2.2.1 7
  have hfwdTblY0 : M.fwd6.tblY 0 < p256 := by
    have hkeep : ∀ d, (ecdh4FwdRun M.st1 M.st2 d).tblY 0 = M.st1.tblY0 := by
      intro d; induction d with | zero => rfl | succ _ ih => exact ih
    rw [hfwd6Eq, hkeep 6]; exact htY0
  have htY : ∀ i < 8, M.bwd7.tblY i < p256 := fun i hi =>
    hbwd7Eq ▸ ecdh4BwdRun_tblY_lt_p256 M.fwd6 M.sg1.dOut hfwdTblY0 7 (Nat.le_refl 7) i
      (if h0 : i = 0 then .inl h0 else .inr ⟨by omega, hi⟩)
  have hblk1 := c0_strip_blk1 inp M (zadduStepAt M.st1 M.st2 0) hkL hpxL hpyL hpxLt hs1Lt.1
    ⟨hs2Lt.2.2.2.2.1, hs2Lt.2.2.2.2.2.1, hs2Lt.2.2.2.2.2.2⟩ (hzLt 0)
  dsimp only at hblk1
  have hsg1 := c0_strip_sg1Bwd0 M ⟨(hbwdAt 0).2.2.2.1, (hbwdAt 0).2.1,
    (hbwdAt 0).2.2.2.2.1, (hbwdAt 0).2.2.1⟩
  dsimp only at hsg1
  have hw64 := c0_strip_win64 (ecdh4WordsVal inp.1) M hbwd7Lt.2.1 htY hwin64Eq
  dsimp only at hw64
  have htail := c0_strip_tail M hd1Lt hxf hd2
  dsimp only at htail
  have hz1 := c0_strip_zaddu 0 3 (zadduStepAt M.st1 M.st2 1)
    (hzLt 1).1 (hzLt 1).2.1 (hzLt 1).2.2.1 (hzLt 1).2.2.2
  have hz2 := c0_strip_zaddu 1 4 (zadduStepAt M.st1 M.st2 2)
    (hzLt 2).1 (hzLt 2).2.1 (hzLt 2).2.2.1 (hzLt 2).2.2.2
  have hz3 := c0_strip_zaddu 2 5 (zadduStepAt M.st1 M.st2 3)
    (hzLt 3).1 (hzLt 3).2.1 (hzLt 3).2.2.1 (hzLt 3).2.2.2
  have hz4 := c0_strip_zaddu 0 6 (zadduStepAt M.st1 M.st2 4)
    (hzLt 4).1 (hzLt 4).2.1 (hzLt 4).2.2.1 (hzLt 4).2.2.2
  have hz5 := c0_strip_zaddu 1 7 (zadduStepAt M.st1 M.st2 5)
    (hzLt 5).1 (hzLt 5).2.1 (hzLt 5).2.2.1 (hzLt 5).2.2.2
  have hb1 := c0_strip_bwdMid 1 6 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4)
    (hbwdAt 1).2.2.2.1 (hbwdAt 1).2.1 (hbwdAt 1).2.2.2.2.1 (hbwdAt 1).2.2.1
  have hb2 := c0_strip_bwdMid 2 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3)
    (hbwdAt 2).2.2.2.1 (hbwdAt 2).2.1 (hbwdAt 2).2.2.2.2.1 (hbwdAt 2).2.2.1
  have hb3 := c0_strip_bwdMid 0 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2)
    (hbwdAt 3).2.2.2.1 (hbwdAt 3).2.1 (hbwdAt 3).2.2.2.2.1 (hbwdAt 3).2.2.1
  have hb4 := c0_strip_bwdMid 1 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1)
    (hbwdAt 4).2.2.2.1 (hbwdAt 4).2.1 (hbwdAt 4).2.2.2.2.1 (hbwdAt 4).2.2.1
  have hb5 := c0_strip_bwdMid 2 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0)
    (hbwdAt 5).2.2.2.1 (hbwdAt 5).2.1 (hbwdAt 5).2.2.2.2.1 (hbwdAt 5).2.2.1
  have hb6 := c0_strip_bwdLast (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6)
    (hbwdAt 6).2.2.2.1 (hbwdAt 6).2.1 (hbwdAt 6).2.2.2.2.1 (hbwdAt 6).2.2.1
  have hall := strip_chain_start hblk1 (strip_chain_cons hz1 (strip_chain_cons hz2
    (strip_chain_cons hz3 (strip_chain_cons hz4 (strip_chain_cons hz5
    (strip_chain_cons hsg1 (strip_chain_cons hb1 (strip_chain_cons hb2
    (strip_chain_cons hb3 (strip_chain_cons hb4 (strip_chain_cons hb5
    (strip_chain_cons hb6 (strip_chain_cons hw64 htail)))))))))))))
  rw [c0_trace_split (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2) M, hall]
  have hch := ecdh4ChainOf_eq inp M
  dsimp only at hch
  rw [hch, chainIoOps_ecdh4_shape]
  refine congrArg (· ++ _) (congrArg (fun g => (blkStage12Z0.ops 0).map (·.toBioIoOp (mkTokVal g)))
    (funext fun f => ?_))
  rcases f with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem mkEcdh4ModelAux_elim_ext (dMain k px py : Nat) (P : Ecdh4Model → Prop)
    (h : ∀ (M : Ecdh4Model),
      M.st1 = mkStage1 px py →
      M.st2 = mkStage2 M.st1 →
      M.fwd6 = ecdh4FwdRun M.st1 M.st2 6 →
      M.sg1 = mkSgRun M.fwd6.zCur constE0Mont →
      M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7 →
      M.win64 = mkWin64Acc k M.bwd7.tblX M.bwd7.tblY →
      M.win0Dbl4 = mkDbl4 k 0 M.bwd7.tblX M.bwd7.tblY
        (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY dMain) →
      M.win0Madd = mkMadd M.win0Dbl4.accOut M.win0Dbl4.qx M.win0Dbl4.qy M.win0Dbl4.zeroQ →
      M.dbl1Step = mkDblStep M.win0Dbl4.accOut
        (ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
                  (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2) false →
      M.xFin = (if M.eqFlag then M.dbl1Step.xNew else M.win0Madd.accOut.x) →
      M.d2 = ecdh4Sqr M.sg2.dOut →
      P M) :
    P (mkEcdh4ModelAux dMain k px py) := by
  unfold mkEcdh4ModelAux
  exact h _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Core 0 Stripped IO-Op Match (`core0_stripPureOps`):**
Stripping pure instructions from `core0FullTrace inp` yields `chainIoOps (ecdh4Chain inp) 0`. -/
theorem core0_stripPureOps (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    stripPureOps (core0FullTrace inp) = chainIoOps (ecdh4Chain inp) 0 := by
  have htr : core0FullTrace inp =
      core0FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2)
        (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
          (ecdh4WordsVal inp.2.2)) := rfl
  have hch : ecdh4Chain inp =
      ecdh4ChainOf inp
        (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
          (ecdh4WordsVal inp.2.2)) := rfl
  rw [htr, hch]
  apply mkEcdh4ModelAux_elim_ext 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
    (ecdh4WordsVal inp.2.2)
    (fun M => stripPureOps (core0FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
      (ecdh4WordsVal inp.2.2) M) = chainIoOps (ecdh4ChainOf inp M) 0)
  intro M hs1Eq hs2Eq hfwd6Eq hsg1Eq hbwd7Eq hw64Eq hw0Eq hwm0Eq hd1Eq hxfEq hd2Eq
  have hpxLt : ecdh4WordsVal inp.2.1 < 2 ^ 256 := by
    have := ecdh4WordsVal_lt inp.2.1; rwa [hV.2.1] at this
  have hs1Lt : M.st1.pxM < 2 ^ 256 ∧ M.st1.pyM < 2 ^ 256 ∧
      M.st1.y2M < 2 ^ 256 ∧ M.st1.tblY0 < 2 ^ 256 := by
    rw [hs1Eq]; exact ⟨ecdh4Mul_lt _ _, ecdh4Mul_lt _ _, ecdh4Add_lt _ _, ecdh4Freeze_lt_pow _⟩
  have hs2Lt : M.st2.x1p < 2 ^ 256 ∧ M.st2.y1p < 2 ^ 256 ∧
      M.st2.x2Out < 2 ^ 256 ∧ M.st2.y2p < 2 ^ 256 ∧
      M.st2.dVal < 2 ^ 256 ∧ M.st2.mm < 2 ^ 256 ∧ M.st2.dX < 2 ^ 256 := by
    rw [hs2Eq]
    exact ⟨ecdh4Mul_lt _ _, ecdh4Sqr_lt _, ecdh4Sub_lt _ _, ecdh4Sub_lt _ _,
      ecdh4Sqr_lt _, ecdh4Sub_lt _ _, ecdh4Sub_lt _ _⟩
  have hfwd6 := hfwd6Eq ▸ ecdh4FwdRun_lt M.st1 M.st2 hs1Lt
    ⟨hs2Lt.1, hs2Lt.2.1, hs2Lt.2.2.1, hs2Lt.2.2.2.1⟩ 6
  have hinv8Lt : M.sg1.dOut < 2 ^ 256 := by rw [hsg1Eq]; exact mkSgRun_dOut_lt _ _
  have hbwd7Lt := hbwd7Eq ▸ ecdh4BwdRun_lt M.fwd6 M.sg1.dOut hinv8Lt hfwd6.2.2.2.2.2.1
    hfwd6.2.2.2.2.2.2.1 7
  have htY0 : M.st1.tblY0 < p256 := by rw [hs1Eq]; exact ecdh4Freeze_lt _
  have hfwdTblY0 : M.fwd6.tblY 0 < p256 := by
    have hkeep : ∀ d, (ecdh4FwdRun M.st1 M.st2 d).tblY 0 = M.st1.tblY0 := by
      intro d; induction d with | zero => rfl | succ _ ih => exact ih
    rw [hfwd6Eq, hkeep 6]; exact htY0
  have htY : ∀ i < 8, M.bwd7.tblY i < p256 := fun i hi =>
    hbwd7Eq ▸ ecdh4BwdRun_tblY_lt_p256 M.fwd6 M.sg1.dOut hfwdTblY0 7 (Nat.le_refl 7) i
      (if h0 : i = 0 then .inl h0 else .inr ⟨by omega, hi⟩)
  have hw0Acc : AccLt M.win0Dbl4.accOut := by
    rw [hw0Eq]
    exact (mkDbl4_lt (ecdh4WordsVal inp.1) 0 M.bwd7.tblX M.bwd7.tblY
      (ecdh4MainAcc (ecdh4WordsVal inp.1) M.bwd7.tblX M.bwd7.tblY 63) hbwd7Lt.2.1 htY).2.2.2
  have hd1Bnd : M.dbl1Step.dVal < 2 ^ 256 ∧ M.dbl1Step.xIn < 2 ^ 256 ∧
      M.dbl1Step.aIn < 2 ^ 256 ∧ M.dbl1Step.dX < 2 ^ 256 := by
    rw [hd1Eq]
    have h := mkDblStep_lt M.win0Dbl4.accOut
      (ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
                (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2)
      false hw0Acc (ecdh4Mul_lt _ _)
    exact ⟨h.2.2.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  have hxf : M.xFin < 2 ^ 256 := by
    rw [hxfEq]
    split
    · rw [hd1Eq]
      exact (mkDblStep_lt _ _ false hw0Acc (ecdh4Mul_lt _ _)).2.2.2.2.2.2.2.1
    · rw [hwm0Eq]
      have hw0Lt := mkDbl4_lt (ecdh4WordsVal inp.1) 0 M.bwd7.tblX M.bwd7.tblY
        (ecdh4MainAcc (ecdh4WordsVal inp.1) M.bwd7.tblX M.bwd7.tblY 63) hbwd7Lt.2.1 htY
      exact (mkMadd_accOut_lt M.win0Dbl4.accOut M.win0Dbl4.qx M.win0Dbl4.qy
        M.win0Dbl4.zeroQ hw0Acc (hw0Eq ▸ hw0Lt.1) (hw0Eq ▸ hw0Lt.2.1)).1
  have hd2 : M.d2 < 2 ^ 256 := hd2Eq ▸ ecdh4Sqr_lt _
  exact core0_stripPureOps_of inp M hV.1 hV.2.1 hV.2.2.1 hpxLt hs1Lt hs2Lt hfwd6Eq
    hinv8Lt hbwd7Eq htY0 hw64Eq hd1Bnd hxf hd2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
