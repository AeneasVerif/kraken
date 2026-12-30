/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3Parts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3OpsCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Strip

/-!
# Core 3 Stripped IO-Op Match (`Ecdh4Bio.Core3Strip`)

Proves `core3_stripPureOps`: for every valid NIST P-256 ECDH input `inp`,
`stripPureOps (core3FullTrace inp) = chainIoOps (ecdh4Chain inp) 3`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem getD_skip_eq {a b : List (BitVec 32)} {n i : Nat} (ha : a.length = n) :
    (a ++ b).getD (n + i) 0#32 = b.getD i 0#32 := by
  rw [getD_skip_l ha (Nat.le_add_right n i), Nat.add_sub_cancel_left]

private theorem getD_flatten_drop :
    ∀ (pre : List (List (BitVec 32))) (cur : List (BitVec 32)) (post : List (List (BitVec 32)))
      {n k : Nat}, (pre.map List.length).sum = n → k < cur.length →
      (pre ++ cur :: post).flatten.getD (n + k) 0#32 = cur.getD k 0#32
  | [], cur, _, _, k, hn, hk => by
    subst hn
    simp only [List.nil_append, List.flatten_cons, List.map_nil, List.sum_nil, Nat.zero_add]
    exact getD_slice_head hk
  | p :: ps, cur, post, n, k, hn, hk => by
    simp only [List.cons_append, List.flatten_cons]
    simp only [List.map_cons, List.sum_cons] at hn
    rw [← hn, Nat.add_assoc, getD_skip_eq rfl]
    exact getD_flatten_drop ps cur post rfl hk

private theorem getD_flatten_last (pre : List (List (BitVec 32))) (cur : List (BitVec 32))
    {n k : Nat} (hn : (pre.map List.length).sum = n) :
    (pre ++ [cur]).flatten.getD (n + k) 0#32 = cur.getD k 0#32 := by
  induction pre generalizing n with
  | nil => subst hn; simp
  | cons p ps ih =>
    simp only [List.cons_append, List.flatten_cons]
    simp only [List.map_cons, List.sum_cons] at hn
    rw [← hn, Nat.add_assoc, getD_skip_eq rfl]
    exact ih rfl

private theorem getD_tail {a b : List (BitVec 32)} {n k : Nat} (ha : a.length = n) :
    (a ++ b).getD (n + k) 0#32 = b.getD k 0#32 := getD_skip_eq ha

private theorem getD_head {a b : List (BitVec 32)} {k : Nat} (hk : k < a.length) :
    (a ++ b).getD (0 + k) 0#32 = a.getD k 0#32 := by
  rw [Nat.zero_add]; exact getD_slice_head hk

private theorem strip_push8_w8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x : Nat) :
    stripPureOps (push8Trace pc f ptr (w8OfNat x)) = (w8OfNat x).map (.fifoPush f) :=
  stripPureOps_push8 pc f ptr (w8OfNat x) (w8_len x)

private theorem strip_pop8_w8 (pc : Nat) (f : FifoId) (ptr : BitVec 32) (x : Nat) :
    stripPureOps (pop8Trace pc f ptr (w8OfNat x)) = (w8OfNat x).map (.fifoPop f) :=
  stripPureOps_pop8 pc f ptr (w8OfNat x) (w8_len x)

private theorem c3_strip_mul2 (outPtr aPtr bPtr retPc : BitVec 32) (a b : Nat)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    stripPureOps (c3Mul2Trace outPtr aPtr bPtr retPc a b) =
    feMul2IoOps 3 2 (fe8OfNat a) (fe8OfNat b) := by
  unfold c3Mul2Trace
  have hH : mul2HelperWords (fe8OfNat a).l4 (fe8OfNat a).l5 (fe8OfNat a).l6 (fe8OfNat a).l7
      (fe8OfNat b).toList = mul2HWords a b := by
    rw [mul2HelperWords_eq_mul2HWords, fe8OfNat_val a ha, fe8OfNat_val b hb]
  rw [← hH]
  exact stripPureOps_feMul2 0x0b80 0x06e0#32 0x044c#32 3 2 c3Sp outPtr aPtr bPtr retPc
    (fe8OfNat a) (fe8OfNat b)

private theorem c3_strip_calcAPre : stripPureOps c3CalcAPreTrace = [] := by
  unfold c3CalcAPreTrace
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_feAddC3,
    stripPureOps_feSub, stripPureOps_cons_pure, stripPureOps_nil, List.append_nil]

private theorem c3_strip_win64Loop : ∀ n, stripPureOps (c3Win64LoopTrace n) = []
  | 0 => rfl
  | rem + 1 => by
    unfold c3Win64LoopTrace
    simp only [stripPureOps_append, stripPureOps_cons_pure, stripPureOps_nil,
      c3_strip_win64Loop rem, List.append_nil]

private theorem c3_strip_syncAll0 : stripPureOps (syncAllC3Trace c3Sp 0) =
    [.evSet (1#24 <<< (evM2 0).val), .evWait (1#32 <<< (evD 0).val),
     .evClr (bankMask 2), .evSet (1#24 <<< (evA 1).val)] := by
  simpa [bankSh, nextBank3, next2Bank3] using stripPureOps_syncAllC3 c3Sp 0

private theorem c3_strip_syncAll7 : stripPureOps (syncAllC3Trace c3Sp 7) =
    [.evSet (1#24 <<< (evM2 1).val), .evWait (1#32 <<< (evD 1).val),
     .evClr (bankMask 0), .evSet (1#24 <<< (evA 2).val)] := by
  simpa [bankSh, nextBank3, next2Bank3] using stripPureOps_syncAllC3 c3Sp 1

private theorem c3_evB_eq (b : Fin 3) : (4#24 : BitVec 24) <<< bankSh b = 1#24 <<< (evB b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel
private theorem c3_evC_eq (b : Fin 3) : (8#24 : BitVec 24) <<< bankSh b = 1#24 <<< (evC b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel
private theorem c3_evX_eq (b : Fin 3) :
    (16#24 : BitVec 24) <<< bankSh b = 1#24 <<< (evX b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel
private theorem c3_evY4_s_eq (b : Fin 3) :
    (32#24 : BitVec 24) <<< bankSh b = 1#24 <<< (evY4 b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel
private theorem c3_evY4_w_eq (b : Fin 3) :
    (32#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evY4 b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel
private theorem c3_evP2_eq (b : Fin 3) :
    (32#24 : BitVec 24) <<< bankSh b = 1#24 <<< (evP2 b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel
private theorem c3_evM2_eq (b : Fin 3) :
    (64#24 : BitVec 24) <<< bankSh b = 1#24 <<< (evM2 b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel
private theorem c3_evD_eq (b : Fin 3) :
    (128#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evD b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel

private theorem c3_strip_runSg (b : Fin 3) (sg : Ecdh4SgRun) :
    stripPureOps (c3RunSgTrace b sg) =
      (w8OfNat sg.zFr).map (.fifoPush 0) ++ (w8OfNat sg.dOut).map (.fifoPop 1) ++
      [.evSet (1#24 <<< (evM2 b).val), .evWait (1#32 <<< (evD b).val),
       .evClr (bankMask (next2Bank3 b)), .evSet (1#24 <<< (evA (nextBank3 b)).val)] := by
  unfold c3RunSgTrace
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_feFreeze,
    strip_push8_w8, strip_pop8_w8, stripPureOps_syncAllC3, stripPureOps_cons_pure, stripPureOps_nil,
    List.nil_append, List.cons_append, List.append_assoc]

private theorem c3_strip_zaddu_raw (b : Fin 3) (i : Nat) (zs : Ecdh4ZadduStep)
    (hz : zs.zIn < 2 ^ 256) (hh2 : zs.h2 < 2 ^ 256) (ha : zs.aIn < 2 ^ 256)
    (hc : zs.cVal < 2 ^ 256) (hqy : zs.qyIn < 2 ^ 256) (hd : zs.dVal < 2 ^ 256) :
    stripPureOps (c3ZadduIterTrace b i zs) =
      (w8OfNat zs.h2).map (.fifoPop 2) ++ (w8OfNat zs.aIn).map (.fifoPop 2) ++
      feMul2IoOps 3 2 (fe8OfNat zs.zIn) (fe8OfNat zs.h2) ++ [.evSet (1#24 <<< (evB b).val)] ++
      (w8OfNat zs.cVal).map (.fifoPop 2) ++ feMul2IoOps 3 2 (fe8OfNat zs.aIn) (fe8OfNat zs.cVal) ++
      (w8OfNat zs.w2).map (.fifoPush 3) ++ [.evSet (1#24 <<< (evC b).val)] ++
      (w8OfNat zs.dVal).map (.fifoPop 2) ++ [.evSet (1#24 <<< (evX b).val)] ++
      (w8OfNat zs.qyIn).map (.fifoPop 2) ++ [.evSet (1#24 <<< (evY4 b).val)] ++
      feMul2IoOps 3 2 (fe8OfNat zs.qyIn) (fe8OfNat zs.dVal) ++
      (w8OfNat zs.tVal).map (.fifoPush 2) ++ (w8OfNat zs.qyNew).map (.fifoPush 3) ++
      [.evSet (1#24 <<< (evM2 b).val), .evWait (1#32 <<< (evD b).val),
       .evClr (bankMask (next2Bank3 b)), .evSet (1#24 <<< (evA (nextBank3 b)).val)] := by
  unfold c3ZadduIterTrace
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_feAddC3,
    stripPureOps_evSet, stripPureOps_syncAllC3, strip_push8_w8, strip_pop8_w8,
    c3_strip_mul2 _ _ _ _ _ _ hz hh2, c3_strip_mul2 _ _ _ _ _ _ ha hc,
    c3_strip_mul2 _ _ _ _ _ _ hqy hd, stripPureOps_cons_pure, stripPureOps_nil,
    c3_evB_eq, c3_evC_eq, c3_evX_eq, c3_evY4_s_eq]
  generalize (w8OfNat zs.h2).map (BioIoOp.fifoPop 2) = Z0
  generalize (w8OfNat zs.aIn).map (BioIoOp.fifoPop 2) = Z1
  generalize feMul2IoOps 3 2 (fe8OfNat zs.zIn) (fe8OfNat zs.h2) = Z2
  generalize (w8OfNat zs.cVal).map (BioIoOp.fifoPop 2) = Z3
  generalize feMul2IoOps 3 2 (fe8OfNat zs.aIn) (fe8OfNat zs.cVal) = Z4
  generalize (w8OfNat zs.w2).map (BioIoOp.fifoPush 3) = Z5
  generalize (w8OfNat zs.dVal).map (BioIoOp.fifoPop 2) = Z6
  generalize (w8OfNat zs.qyIn).map (BioIoOp.fifoPop 2) = Z7
  generalize feMul2IoOps 3 2 (fe8OfNat zs.qyIn) (fe8OfNat zs.dVal) = Z8
  generalize (w8OfNat zs.tVal).map (BioIoOp.fifoPush 2) = Z9
  generalize (w8OfNat zs.qyNew).map (BioIoOp.fifoPush 3) = Z10
  simp only [List.nil_append, List.cons_append, List.append_assoc]

local syntax "len_tok" : tactic
local macro_rules
  | `(tactic| len_tok) => `(tactic| (
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_append, List.length_cons, List.length_nil, w8_len, m2h_len, mul2H_len,
        pushSafeGcd_len_0, pushSafeGcd_len_1, pushSafeGcd_len_2, pushSafeGcd_len_3]
      try first | rfl | omega))

private theorem c3_strip_zaddu (b : Fin 3) (i : Nat) (zs : Ecdh4ZadduStep)
    (hz : zs.zIn < 2 ^ 256) (hh2 : zs.h2 < 2 ^ 256) (ha : zs.aIn < 2 ^ 256)
    (hc : zs.cVal < 2 ^ 256) (hqy : zs.qyIn < 2 ^ 256) (hd : zs.dVal < 2 ^ 256) :
    stripPureOps (c3ZadduIterTrace b i zs) =
      ((blkZaddu b).ops 3).map (·.toBioIoOp (mkTokVal (pushZaddu zs))) := by
  let tv := mkTokVal (pushZaddu zs)
  have h2 : ∀ t, tv 2 t = ([w8OfNat zs.h2, w8OfNat zs.aIn, mul2HWords zs.zIn zs.h2,
      w8OfNat zs.cVal, mul2HWords zs.aIn zs.cVal, w8OfNat zs.dVal, w8OfNat zs.qyIn,
      mul2HWords zs.qyIn zs.dVal, w8OfNat zs.tVal].flatten).getD t 0#32 := fun t => by
    simp only [tv, mkTokVal, pushZaddu, fid2_val, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  have h3 : ∀ t, tv 3 t = ([m2hWords zs.zIn zs.h2, m2hWords zs.aIn zs.cVal, w8OfNat zs.w2,
      m2hWords zs.qyIn zs.dVal, w8OfNat zs.qyNew].flatten).getD t 0#32 := fun t => by
    simp only [tv, mkTokVal, pushZaddu, fid3_val, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  have hh2p := map_tokPop8_eq (f := 2) (t := 0) (tv := tv) (w8_len zs.h2) fun k hk =>
    h2 _ ▸ getD_flatten_drop [] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hap := map_tokPop8_eq (f := 2) (t := 8) (tv := tv) (w8_len zs.aIn) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm1 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 16) (tv := tv) hz hh2
    (fun k hk => h3 _ ▸ getD_flatten_drop [] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _] _ _ (by len_tok) (by rw [mul2H_len]; exact hk))
  have hcp := map_tokPop8_eq (f := 2) (t := 28) (tv := tv) (w8_len zs.cVal) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm2 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 12) (th := 36) (tv := tv) ha hc
    (fun k hk => h3 _ ▸ getD_flatten_drop [_] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _, _, _] _ _ (by len_tok)
      (by rw [mul2H_len]; exact hk))
  have hw2s := map_tokPush8_eq (f := 3) (t := 24) (tv := tv) (w8_len zs.w2) fun k hk =>
    h3 _ ▸ getD_flatten_drop [_, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hdp := map_tokPop8_eq (f := 2) (t := 48) (tv := tv) (w8_len zs.dVal) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hqp := map_tokPop8_eq (f := 2) (t := 56) (tv := tv) (w8_len zs.qyIn) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm3 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 32) (th := 64) (tv := tv) hqy hd
    (fun k hk => h3 _ ▸ getD_flatten_drop [_, _, _] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _] _ _ (by len_tok)
      (by rw [mul2H_len]; exact hk))
  have hts := map_tokPush8_eq (f := 2) (t := 76) (tv := tv) (w8_len zs.tVal) fun _ _ =>
    h2 _ ▸ getD_flatten_last [_, _, _, _, _, _, _, _] _ (by len_tok)
  have hqns := map_tokPush8_eq (f := 3) (t := 44) (tv := tv) (w8_len zs.qyNew) fun _ _ =>
    h3 _ ▸ getD_flatten_last [_, _, _, _] _ (by len_tok)
  rw [c3_strip_zaddu_raw b i zs hz hh2 ha hc hqy hd, c3_ops_zaddu]
  simp only [List.map_append]
  rw [hh2p, hap, hm1, hcp, hm2, hw2s, hdp, hqp, hm3, hts, hqns]
  generalize (w8OfNat zs.h2).map (BioIoOp.fifoPop 2) = Z0
  generalize (w8OfNat zs.aIn).map (BioIoOp.fifoPop 2) = Z1
  generalize feMul2IoOps 3 2 (fe8OfNat zs.zIn) (fe8OfNat zs.h2) = Z2
  generalize (w8OfNat zs.cVal).map (BioIoOp.fifoPop 2) = Z3
  generalize feMul2IoOps 3 2 (fe8OfNat zs.aIn) (fe8OfNat zs.cVal) = Z4
  generalize (w8OfNat zs.w2).map (BioIoOp.fifoPush 3) = Z5
  generalize (w8OfNat zs.dVal).map (BioIoOp.fifoPop 2) = Z6
  generalize (w8OfNat zs.qyIn).map (BioIoOp.fifoPop 2) = Z7
  generalize feMul2IoOps 3 2 (fe8OfNat zs.qyIn) (fe8OfNat zs.dVal) = Z8
  generalize (w8OfNat zs.tVal).map (BioIoOp.fifoPush 2) = Z9
  generalize (w8OfNat zs.qyNew).map (BioIoOp.fifoPush 3) = Z10
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc]

private theorem c3_strip_bwd_raw (b : Fin 3) (i : Nat) (bs : Ecdh4BwdStep) (h2v : Nat)
    (isLast : Bool) (hiz2 : bs.invZ2 < 2 ^ 256) (hiz : bs.invZIn < 2 ^ 256) (hh2 : h2v < 2 ^ 256) :
    stripPureOps (c3BwdIterTrace b i bs h2v isLast) =
      (w8OfNat bs.invZ2).map (.fifoPush 1) ++ [.evSet (1#24 <<< (evB b).val)] ++
      feMul2IoOps 3 2 (fe8OfNat bs.invZ2) (fe8OfNat bs.invZIn) ++
      [.evSet (1#24 <<< (evC b).val), .evWait (1#32 <<< (evY4 b).val)] ++
      (w8OfNat bs.invZ3).map (.fifoPush 0) ++ [.evSet (1#24 <<< (evM2 b).val)] ++
      (if isLast then [] else feMul2IoOps 3 2 (fe8OfNat bs.invZIn) (fe8OfNat h2v)) ++
      [.evWait (1#32 <<< (evD b).val), .evClr (bankMask (next2Bank3 b)),
       .evSet (1#24 <<< (evA (nextBank3 b)).val)] := by
  unfold c3BwdIterTrace
  cases isLast
  · simp only [Bool.false_eq_true, ↓reduceIte, stripPureOps_flatten_cons, stripPureOps_flatten_nil,
      stripPureOps_feSqrCompact, stripPureOps_evSet, stripPureOps_evWait,
      stripPureOps_c3AdvSetA, strip_push8_w8, c3_strip_mul2 _ _ _ _ _ _ hiz2 hiz,
      c3_strip_mul2 _ _ _ _ _ _ hiz hh2, stripPureOps_cons_pure, stripPureOps_nil,
      c3_evB_eq, c3_evC_eq, c3_evY4_w_eq, c3_evM2_eq, c3_evD_eq,
      List.nil_append, List.cons_append, List.append_assoc]
  · simp only [↓reduceIte, stripPureOps_flatten_cons, stripPureOps_flatten_nil,
      stripPureOps_feSqrCompact, stripPureOps_evSet, stripPureOps_evWait,
      stripPureOps_c3AdvSetA, strip_push8_w8, c3_strip_mul2 _ _ _ _ _ _ hiz2 hiz,
      stripPureOps_cons_pure, stripPureOps_nil,
      c3_evB_eq, c3_evC_eq, c3_evY4_w_eq, c3_evM2_eq, c3_evD_eq,
      List.nil_append, List.cons_append, List.append_assoc]

private theorem c3_strip_bwdMid (b : Fin 3) (i : Nat) (bs : Ecdh4BwdStep) (h2v : Nat)
    (hiz2 : bs.invZ2 < 2 ^ 256) (hiz : bs.invZIn < 2 ^ 256) (hh2 : h2v < 2 ^ 256) :
    stripPureOps (c3BwdIterTrace b i bs h2v false) =
      ((blkBwdMid b).ops 3).map (·.toBioIoOp (mkTokVal (pushBwd bs h2v false))) := by
  let tv := mkTokVal (pushBwd bs h2v false)
  have hp1 := map_tokPush8_eq (f := 1) (t := 0) (tv := tv) (w8_len bs.invZ2) fun k hk => by
    simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
    exact getD_head (by rw [w8_len]; exact hk)
  have hm1 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 0) (tv := tv) hiz2 hiz
    (fun k hk => by
      simp only [tv, mkTokVal, pushBwd, fid3_val, Bool.false_eq_true, ↓reduceIte]
      exact getD_head (by rw [m2h_len]; exact hk))
    (fun k hk => by
      simp only [tv, mkTokVal, pushBwd, fid2_val, Bool.false_eq_true, ↓reduceIte]
      exact getD_head (by rw [mul2H_len]; exact hk))
  have hp0 := map_tokPush8_eq (f := 0) (t := 12) (tv := tv) (w8_len bs.invZ3) fun k hk => by
    simp only [tv, mkTokVal, pushBwd, fid0_val, List.append_assoc]
    rw [getD_skip_eq (m2h_len _ _)]; exact getD_slice_head (by rw [w8_len]; exact hk)
  have hm2 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 12) (th := 12) (tv := tv) hiz hh2
    (fun k _ => by
      simp only [tv, mkTokVal, pushBwd, fid3_val, Bool.false_eq_true, ↓reduceIte]
      exact getD_tail (m2h_len _ _))
    (fun k _ => by
      simp only [tv, mkTokVal, pushBwd, fid2_val, Bool.false_eq_true, ↓reduceIte]
      exact getD_tail (mul2H_len _ _))
  rw [c3_strip_bwd_raw b i bs h2v false hiz2 hiz hh2, c3_ops_bwdMid]
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_append]
  rw [hp1, hm1, hp0, hm2]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc]

private theorem c3_strip_bwdLast (bs : Ecdh4BwdStep)
    (hiz2 : bs.invZ2 < 2 ^ 256) (hiz : bs.invZIn < 2 ^ 256) :
    stripPureOps (c3BwdIterTrace 0 0 bs 0 true) =
      (blkBwdLast.ops 3).map (·.toBioIoOp (mkTokVal (pushBwd bs 0 true))) := by
  let tv := mkTokVal (pushBwd bs 0 true)
  have hp1 := map_tokPush8_eq (f := 1) (t := 0) (tv := tv) (w8_len bs.invZ2) fun k hk => by
    simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
    exact getD_head (by rw [w8_len]; exact hk)
  have hm1 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 0) (tv := tv) hiz2 hiz
    (fun k _ => by
      simp only [tv, mkTokVal, pushBwd, fid3_val, Nat.zero_add, ↓reduceIte, List.append_nil])
    (fun k _ => by
      simp only [tv, mkTokVal, pushBwd, fid2_val, Nat.zero_add, ↓reduceIte, List.append_nil])
  have hp0 := map_tokPush8_eq (f := 0) (t := 12) (tv := tv) (w8_len bs.invZ3) fun k hk => by
    simp only [tv, mkTokVal, pushBwd, fid0_val, List.append_assoc]
    rw [getD_skip_eq (m2h_len _ _)]; exact getD_slice_head (by rw [w8_len]; exact hk)
  rw [c3_strip_bwd_raw 0 0 bs 0 true hiz2 hiz (by decide +kernel), c3_ops_bwdLast]
  simp only [↓reduceIte, List.map_append]
  rw [hp1, hm1, hp0]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc]
  rfl

private theorem c3_strip_dblIter (b : Fin 3) (s : Ecdh4DblStep) (isLast : Bool)
    (hy : s.yIn < 2 ^ 256) (hz : s.zIn < 2 ^ 256)
    (hpa : s.aPreA < 2 ^ 256) (hpt : s.aPreT < 2 ^ 256) :
    stripPureOps (c3DblIterTrace b s isLast) =
      ((if isLast then blkDblIterLast b else blkDblIterMid b).ops 3).map
        (·.toBioIoOp (mkTokVal (pushDblIter s isLast))) := by
  let tv := mkTokVal (pushDblIter s isLast)
  have h2 : ∀ t, tv 2 t = ([mul2HWords s.yIn s.zIn, w8OfNat s.dVal, w8OfNat s.zsqNew,
      w8OfNat s.xNew,
      if isLast then [] else mul2HWords s.aPreA s.aPreT ++ w8OfNat s.yNew].flatten).getD t 0#32 :=
    fun _ => by simp only [tv, mkTokVal, pushDblIter, fid2_val, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  have h3 : ∀ t, tv 3 t = ([m2hWords s.yIn s.zIn, w8OfNat s.zNew, w8OfNat s.y4,
      if isLast then [] else m2hWords s.aPreA s.aPreT].flatten).getD t 0#32 :=
    fun _ => by simp only [tv, mkTokVal, pushDblIter, fid3_val, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  have hm1 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 0) (tv := tv) hy hz
    (fun k hk => h3 _ ▸ getD_flatten_drop [] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [] _ _ (by len_tok) (by rw [mul2H_len]; exact hk))
  have hpzn := map_tokPush8_eq (f := 3) (t := 12) (tv := tv) (w8_len s.zNew) fun k hk =>
    h3 _ ▸ getD_flatten_drop [_] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hpd := map_tokPop8_eq (f := 2) (t := 12) (tv := tv) (w8_len s.dVal) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hpzsq := map_tokPop8_eq (f := 2) (t := 20) (tv := tv) (w8_len s.zsqNew) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hpy4 := map_tokPush8_eq (f := 3) (t := 20) (tv := tv) (w8_len s.y4) fun k hk =>
    h3 _ ▸ getD_flatten_drop [_, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hpxn := map_tokPop8_eq (f := 2) (t := 28) (tv := tv) (w8_len s.xNew) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  unfold c3DblIterTrace
  cases isLast
  · have h2f : ∀ t, tv 2 t = ([mul2HWords s.yIn s.zIn, w8OfNat s.dVal, w8OfNat s.zsqNew,
        w8OfNat s.xNew, mul2HWords s.aPreA s.aPreT, w8OfNat s.yNew].flatten).getD t 0#32 :=
      fun _ => by simp only [tv, mkTokVal, pushDblIter, fid2_val, Bool.false_eq_true, ↓reduceIte,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    have hm2 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 28) (th := 36) (tv := tv) hpa hpt
      (fun _ _ => by
        rw [h3]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact getD_flatten_last [_, _, _] _ (by len_tok))
      (fun k hk => h2f _ ▸ getD_flatten_drop [_, _, _, _] _ _ (by len_tok)
        (by rw [mul2H_len]; exact hk))
    have hpyn := map_tokPop8_eq (f := 2) (t := 48) (tv := tv) (w8_len s.yNew) fun _ _ =>
      h2f _ ▸ getD_flatten_last [_, _, _, _, _] _ (by len_tok)
    have hpan := map_tokPush8_eq (f := 1) (t := 40) (tv := tv) (w8_len s.aNext) fun _ _ => by
      simp only [tv, mkTokVal, pushDblIter, fid1_val, Bool.false_eq_true, ↓reduceIte]
      exact getD_tail (by len_tok)
    simp only [Bool.false_eq_true, ↓reduceIte, c3_ops_dblIterMid,
      stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
      stripPureOps_feSqrCompact, stripPureOps_evSet, stripPureOps_evWait, stripPureOps_c3AdvSetA,
      strip_push8_w8, strip_pop8_w8, c3_strip_calcAPre,
      c3_strip_mul2 _ _ _ _ _ _ hy hz, c3_strip_mul2 _ _ _ _ _ _ hpa hpt,
      stripPureOps_cons_pure, stripPureOps_nil,
      c3_evB_eq, c3_evC_eq, c3_evX_eq, c3_evY4_w_eq, c3_evM2_eq, c3_evD_eq, List.map_append]
    rw [hm1, hpzn, hpd, hpzsq, hpy4, hpxn, hm2, hpyn, hpan]
    generalize feMul2IoOps 3 2 (fe8OfNat s.yIn) (fe8OfNat s.zIn) = D0
    generalize (w8OfNat s.zNew).map (BioIoOp.fifoPush 3) = D1
    generalize (w8OfNat s.dVal).map (BioIoOp.fifoPop 2) = D2
    generalize (w8OfNat s.zsqNew).map (BioIoOp.fifoPop 2) = D3
    generalize (w8OfNat s.y4).map (BioIoOp.fifoPush 3) = D4
    generalize (w8OfNat s.xNew).map (BioIoOp.fifoPop 2) = D5
    generalize feMul2IoOps 3 2 (fe8OfNat s.aPreA) (fe8OfNat s.aPreT) = D6
    generalize (w8OfNat s.yNew).map (BioIoOp.fifoPop 2) = D7
    generalize (w8OfNat s.aNext).map (BioIoOp.fifoPush 1) = D8
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
      List.nil_append, List.cons_append, List.append_assoc]
  · simp only [↓reduceIte, c3_ops_dblIterLast,
      stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
      stripPureOps_feSqrCompact, stripPureOps_evSet, stripPureOps_evWait, stripPureOps_c3AdvSetA,
      strip_push8_w8, strip_pop8_w8, c3_strip_mul2 _ _ _ _ _ _ hy hz,
      stripPureOps_cons_pure, stripPureOps_nil,
      c3_evB_eq, c3_evC_eq, c3_evX_eq, c3_evY4_w_eq, c3_evM2_eq, c3_evD_eq, List.map_append]
    rw [hm1, hpzn, hpd, hpzsq, hpy4, hpxn]
    generalize feMul2IoOps 3 2 (fe8OfNat s.yIn) (fe8OfNat s.zIn) = D0
    generalize (w8OfNat s.zNew).map (BioIoOp.fifoPush 3) = D1
    generalize (w8OfNat s.dVal).map (BioIoOp.fifoPop 2) = D2
    generalize (w8OfNat s.zsqNew).map (BioIoOp.fifoPop 2) = D3
    generalize (w8OfNat s.y4).map (BioIoOp.fifoPush 3) = D4
    generalize (w8OfNat s.xNew).map (BioIoOp.fifoPop 2) = D5
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
      List.nil_append, List.cons_append, List.append_assoc]

private theorem c3_strip_madd (b : Fin 3) (m : Ecdh4Madd)
    (hz : m.accIn.z < 2 ^ 256) (hzsq : m.accIn.zsq < 2 ^ 256)
    (hh2 : m.h2 < 2 ^ 256) (hx : m.accIn.x < 2 ^ 256)
    (hiV : m.iVal < 2 ^ 256) (hj : m.jVal < 2 ^ 256) (hy : m.accIn.y < 2 ^ 256) :
    stripPureOps (c3MaddTrace b m) =
      ((blkMadd12 b).ops 3).map (·.toBioIoOp (mkTokVal (catF (pushMadd1 m) (pushMadd2 m)))) := by
  let tv := mkTokVal (catF (pushMadd1 m) (pushMadd2 m))
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  have h2 : ∀ t, tv 2 t = ([[zqW], mul2HWords m.accIn.z m.accIn.zsq, w8OfNat m.h2,
      mul2HWords m.h2 m.accIn.z, w8OfNat m.zsqOut, w8OfNat m.accIn.x, w8OfNat m.iVal,
      mul2HWords m.accIn.x m.iVal, w8OfNat m.jVal, w8OfNat m.accIn.y,
      mul2HWords m.jVal m.accIn.y, w8OfNat m.p2].flatten).getD t 0#32 := by
    intro t; simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid2_val, zqW,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have h3 : ∀ t, tv 3 t = ([m2hWords m.accIn.z m.accIn.zsq, w8OfNat m.z1_3,
      m2hWords m.h2 m.accIn.z, w8OfNat m.z3, m2hWords m.accIn.x m.iVal, w8OfNat m.vVal,
      m2hWords m.jVal m.accIn.y].flatten).getD t 0#32 := by
    intro t; simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid3_val,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hzq : mkTokVal (catF (pushMadd1 m) (pushMadd2 m)) 2 0 = zqW := by
    simp only [mkTokVal, catF, pushMadd1, fid2_val, zqW, List.cons_append, List.getD_cons_zero]
  have hzp : mkTokVal (catF (pushMadd1 m) (pushMadd2 m)) 1 0 = zpW := by
    simp only [mkTokVal, catF, pushMadd1, fid1_val, zpW, List.cons_append, List.getD_cons_zero]
  have hpzsq := map_tokPush8_eq (f := 1) (t := 1) (tv := tv) (w8_len m.accIn.zsq) fun k hk => by
    simp only [tv, mkTokVal, catF, pushMadd1, fid1_val, List.cons_append, List.nil_append,
      List.append_assoc]
    rw [Nat.add_comm 1 k]
    simp only [List.getD_cons_succ]
    exact getD_slice_head (by rw [w8_len]; exact hk)
  have hm1 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 1) (tv := tv) hz hzsq
    (fun k hk => h3 _ ▸ getD_flatten_drop [] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_] _ _ (by len_tok) (by rw [mul2H_len]; exact hk))
  have hpz13 := map_tokPush8_eq (f := 3) (t := 12) (tv := tv) (w8_len m.z1_3) fun k hk =>
    h3 _ ▸ getD_flatten_drop [_] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hph2 := map_tokPop8_eq (f := 2) (t := 13) (tv := tv) (w8_len m.h2) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm2 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 20) (th := 21) (tv := tv) hh2 hz
    (fun k hk => h3 _ ▸ getD_flatten_drop [_, _] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _, _] _ _ (by len_tok) (by rw [mul2H_len]; exact hk))
  have hpz3 := map_tokPush8_eq (f := 3) (t := 32) (tv := tv) (w8_len m.z3) fun k hk =>
    h3 _ ▸ getD_flatten_drop [_, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hpzsqo := map_tokPop8_eq (f := 2) (t := 33) (tv := tv) (w8_len m.zsqOut) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hpx1 := map_tokPop8_eq (f := 2) (t := 41) (tv := tv) (w8_len m.accIn.x) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hpi := map_tokPop8_eq (f := 2) (t := 49) (tv := tv) (w8_len m.iVal) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm3 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 40) (th := 57) (tv := tv) hx hiV
    (fun k hk => h3 _ ▸ getD_flatten_drop [_, _, _, _] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _] _ _ (by len_tok)
      (by rw [mul2H_len]; exact hk))
  have hpv := map_tokPush8_eq (f := 3) (t := 52) (tv := tv) (w8_len m.vVal) fun k hk =>
    h3 _ ▸ getD_flatten_drop [_, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hpj := map_tokPop8_eq (f := 2) (t := 69) (tv := tv) (w8_len m.jVal) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hpy1 := map_tokPop8_eq (f := 2) (t := 77) (tv := tv) (w8_len m.accIn.y) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm4 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 60) (th := 85) (tv := tv) hj hy
    (fun _ _ => h3 _ ▸ getD_flatten_last [_, _, _, _, _, _] _ (by len_tok))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _, _, _, _] _ _ (by len_tok)
      (by rw [mul2H_len]; exact hk))
  have hpp2 := map_tokPush8_eq (f := 2) (t := 97) (tv := tv) (w8_len m.p2) fun _ _ =>
    h2 _ ▸ getD_flatten_last [_, _, _, _, _, _, _, _, _, _, _] _ (by len_tok)
  have hnb : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hnb2 : next2Bank3 (nextBank3 b) = b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  unfold c3MaddTrace
  rw [c3_ops_madd12]
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    stripPureOps_copy8, stripPureOps_cmov8, stripPureOps_feFreeze, stripPureOps_isZeroMask,
    stripPureOps_evSet, stripPureOps_evWait, stripPureOps_c3AdvSetA,
    strip_push8_w8, strip_pop8_w8,
    c3_strip_mul2 _ _ _ _ _ _ hz hzsq, c3_strip_mul2 _ _ _ _ _ _ hh2 hz,
    c3_strip_mul2 _ _ _ _ _ _ hx hiV, c3_strip_mul2 _ _ _ _ _ _ hj hy,
    stripPureOps_cons_pure, stripPureOps_cons_push, stripPureOps_cons_pop, stripPureOps_nil,
    c3_evB_eq, c3_evC_eq, c3_evP2_eq, c3_evD_eq, hnb, hnb2, List.map_append]
  rw [hpzsq, hm1, hpz13, hph2, hm2, hpz3, hpzsqo, hpx1, hpi, hm3, hpv, hpj, hpy1, hm4, hpp2]
  generalize (w8OfNat m.accIn.zsq).map (BioIoOp.fifoPush 1) = M0
  generalize feMul2IoOps 3 2 (fe8OfNat m.accIn.z) (fe8OfNat m.accIn.zsq) = M1
  generalize (w8OfNat m.z1_3).map (BioIoOp.fifoPush 3) = M2
  generalize (w8OfNat m.h2).map (BioIoOp.fifoPop 2) = M3
  generalize feMul2IoOps 3 2 (fe8OfNat m.h2) (fe8OfNat m.accIn.z) = M4
  generalize (w8OfNat m.z3).map (BioIoOp.fifoPush 3) = M5
  generalize (w8OfNat m.zsqOut).map (BioIoOp.fifoPop 2) = M6
  generalize (w8OfNat m.accIn.x).map (BioIoOp.fifoPop 2) = M7
  generalize (w8OfNat m.iVal).map (BioIoOp.fifoPop 2) = M8
  generalize feMul2IoOps 3 2 (fe8OfNat m.accIn.x) (fe8OfNat m.iVal) = M9
  generalize (w8OfNat m.vVal).map (BioIoOp.fifoPush 3) = M10
  generalize (w8OfNat m.jVal).map (BioIoOp.fifoPop 2) = M11
  generalize (w8OfNat m.accIn.y).map (BioIoOp.fifoPop 2) = M12
  generalize feMul2IoOps 3 2 (fe8OfNat m.jVal) (fe8OfNat m.accIn.y) = M13
  generalize (w8OfNat m.p2).map (BioIoOp.fifoPush 2) = M14
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, hzq, hzp, zqW, zpW,
    List.nil_append, List.cons_append, List.append_assoc]

private theorem dblStep_bounds {acc : Ecdh4Acc} {aIn : Nat} {doNext : Bool}
    (hacc : AccLt acc) (ha : aIn < 2 ^ 256) :
    let s := mkDblStep acc aIn doNext
    (s.yIn < 2 ^ 256 ∧ s.zIn < 2 ^ 256 ∧ s.aPreA < 2 ^ 256 ∧ s.aPreT < 2 ^ 256) ∧
    AccLt (dblStepAcc s) ∧ s.aNext < 2 ^ 256 := by
  have h := mkDblStep_lt acc aIn doNext hacc ha
  exact ⟨⟨h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem c3_strip_dblN_scan {k win : Nat} {tblX tblY : Nat → Nat}
    (b : Fin 3) (acc : Ecdh4Acc) (d4 : Ecdh4Dbl4) (m : Ecdh4Madd)
    (hacc : AccLt acc) (hd4 : Dbl4Lt d4)
    (hd4Eq : d4 = mkDbl4 k win tblX tblY acc)
    (hmEq : m = mkMadd d4.accOut d4.qx d4.qy d4.zeroQ)
    (isLast : Bool) :
    stripPureOps (c3WinTrace b acc d4 m isLast) =
      ((blkDblPreScan b).ops 3).map
        (·.toBioIoOp (mkTokVal (pushDblPre acc true d4.mag d4.sgn d4.zeroQ d4.a0))) ++
      chainIoOps (ecdh4WinBodyEntries (nextBank3 b) d4 m) 3 := by
  subst hd4Eq hmEq
  obtain ⟨hs0Lt, ha0, ha0N⟩ := dblStep_bounds (doNext := true) hacc (ecdh4Mul_lt _ _)
  obtain ⟨hs1Lt, ha1, ha1N⟩ := dblStep_bounds (doNext := true) ha0 ha0N
  obtain ⟨hs2Lt, ha2, ha2N⟩ := dblStep_bounds (doNext := true) ha1 ha1N
  obtain ⟨hs3Lt, _, _⟩ := dblStep_bounds (doNext := false) ha2 ha2N
  have hnb1 : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hnb2 : nextBank3 (next2Bank3 b) = b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hnb2b1 : next2Bank3 (nextBank3 b) = b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  let d4 := mkDbl4 k win tblX tblY acc
  let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
  have hd0 := c3_strip_dblIter (nextBank3 b) d4.s0 false hs0Lt.1 hs0Lt.2.1 hs0Lt.2.2.1 hs0Lt.2.2.2
  have hd1 := c3_strip_dblIter (next2Bank3 b) d4.s1 false hs1Lt.1 hs1Lt.2.1 hs1Lt.2.2.1 hs1Lt.2.2.2
  have hd2 := c3_strip_dblIter b d4.s2 false hs2Lt.1 hs2Lt.2.1 hs2Lt.2.2.1 hs2Lt.2.2.2
  have hd3 := c3_strip_dblIter (nextBank3 b) d4.s3 true hs3Lt.1 hs3Lt.2.1 hs3Lt.2.2.1 hs3Lt.2.2.2
  have hmm := c3_strip_madd (next2Bank3 b) m hd4.2.2.2.2.2.1 hd4.2.2.2.2.2.2 (ecdh4Dbl_lt _)
    hd4.2.2.2.1 (ecdh4Sqr_lt _) (ecdh4Mul_lt _ _) hd4.2.2.2.2.1
  simp only [Bool.false_eq_true, ↓reduceIte] at hd0 hd1 hd2 hd3
  let tvP := mkTokVal (pushDblPre acc true d4.mag d4.sgn d4.zeroQ d4.a0)
  have hpaLt : (calcAPre acc.x acc.zsq).1 < 2 ^ 256 := ecdh4Add_lt _ _
  have hptLt : (calcAPre acc.x acc.zsq).2 < 2 ^ 256 := ecdh4Add_lt _ _
  have hpx := map_tokPop8_eq (f := 2) (t := 0) (tv := tvP) (w8_len acc.x) fun j hj => by
    simp only [tvP, mkTokVal, pushDblPre, fid2_val]; exact getD_head (by rw [w8_len]; exact hj)
  have hpy := map_tokPop8_eq (f := 1) (t := 0) (tv := tvP) (w8_len acc.y) fun j hj => by
    simp only [tvP, mkTokVal, pushDblPre, fid1_val]; exact getD_head (by rw [w8_len]; exact hj)
  have hmp := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 8) (tv := tvP) hpaLt hptLt
    (fun _ _ => by simp only [tvP, mkTokVal, pushDblPre, fid3_val, Nat.zero_add])
    (fun _ _ => by simp only [tvP, mkTokVal, pushDblPre, fid2_val]; exact getD_tail (w8_len _))
  have hpa0 := map_tokPush8_eq (f := 1) (t := 8) (tv := tvP) (w8_len d4.a0) fun _ _ => by
    simp only [tvP, mkTokVal, pushDblPre, fid1_val]; exact getD_tail (w8_len _)
  unfold c3WinTrace c3DblNTrace ecdh4WinBodyEntries
  rw [c3_ops_dblPreScan]
  cases isLast <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, c3DblLoopTrace,
        stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
        c3_strip_calcAPre, stripPureOps_c3AdvSetA, strip_push8_w8, strip_pop8_w8,
        c3_strip_mul2 _ _ _ _ _ _ hpaLt hptLt, stripPureOps_cons_pure, stripPureOps_nil,
        chainIoOps_cons, chainIoOps_nil, hnb1, hnb2, hnb2b1, List.map_append];
     rw [hd0, hd1, hd2, hd3, hmm, hpx, hpy, hmp, hpa0];
     generalize ((blkDblIterMid (nextBank3 b)).ops 3).map
       (·.toBioIoOp (mkTokVal (pushDblIter d4.s0 false))) = I0;
     generalize ((blkDblIterMid (next2Bank3 b)).ops 3).map
       (·.toBioIoOp (mkTokVal (pushDblIter d4.s1 false))) = I1;
     generalize ((blkDblIterMid b).ops 3).map
       (·.toBioIoOp (mkTokVal (pushDblIter d4.s2 false))) = I2;
     generalize ((blkDblIterLast (nextBank3 b)).ops 3).map
       (·.toBioIoOp (mkTokVal (pushDblIter d4.s3 true))) = I3;
     generalize ((blkMadd12 (next2Bank3 b)).ops 3).map
       (·.toBioIoOp (mkTokVal (catF (pushMadd1 m) (pushMadd2 m)))) = I4;
     generalize (w8OfNat acc.x).map (BioIoOp.fifoPop 2) = P0;
     generalize (w8OfNat acc.y).map (BioIoOp.fifoPop 1) = P1;
     generalize feMul2IoOps 3 2 (fe8OfNat (calcAPre acc.x acc.zsq).1)
       (fe8OfNat (calcAPre acc.x acc.zsq).2) = P2;
     generalize (w8OfNat d4.a0).map (BioIoOp.fifoPush 1) = P3;
     simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
        List.nil_append, List.cons_append, List.append_nil, List.append_assoc])

private theorem c3_strip_winLoop (k : Nat) (tblX tblY : Nat → Nat)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256) :
    ∀ (rem : Nat) (b : Fin 3), rem ≤ 63 →
    stripPureOps (c3WinLoopTrace k tblX tblY rem b) =
      chainIoOps (ecdh4WinRestEntries k tblX tblY rem b) 3
  | 0, _, _ => rfl
  | rem + 1, b, hle => by
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    have hw := c3_strip_dblN_scan b prev d4 m (ecdh4MainAcc_lt k tblX tblY htX htY d)
      (mkDbl4_lt k (63 - d) tblX tblY prev htX htY) rfl rfl (rem == 0)
    have ih := c3_strip_winLoop k tblX tblY htX htY rem (nextBank3 b) (by omega)
    change stripPureOps (c3WinTrace b prev d4 m (rem == 0) ++
      c3WinLoopTrace k tblX tblY rem (nextBank3 b)) =
      chainIoOps ((blkDblPreScan b, mkTokVal (pushDblPre prev true d4.mag d4.sgn d4.zeroQ d4.a0)) ::
        (ecdh4WinBodyEntries (nextBank3 b) d4 m ++
          ecdh4WinRestEntries k tblX tblY rem (nextBank3 b))) 3
    rw [stripPureOps_append, hw, ih]
    simp only [chainIoOps_cons, chainIoOps_append, List.append_assoc]

/-! ## Shared Trace Slices (Single Definition Used by Block Proofs & `c3_trace_split`) -/

private noncomputable def c3Blk1Trace (py : Nat) (M : Ecdh4Model) (z0 : Ecdh4ZadduStep) :
    List CoreStepSpec :=
  [ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
     (0x0006#32, some (true, c3ShAddr, 4), .pure),
     (0x0008#32, none, .pure), (0x000a#32, none, .pure),
     (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure),
     (0x0010#32, none, .pure), (0x0012#32, none, .pure)],
    pop8Trace 0x03d0 2 c3T1 (w8OfNat py),
    [(0x0014#32, none, .pure), (0x0016#32, none, .pure),
     (0x0018#32, none, .pure), (0x001c#32, none, .pure), (0x0020#32, none, .pure)],
    c3Mul2Trace c3Z c3T1 c3RodataR2 0x0024#32 py ecdh4R2,
    [(0x0024#32, none, .pure), (0x0026#32, none, .pure),
     (0x0028#32, none, .pure), (0x002a#32, none, .pure)],
    feAddC3Trace c3Z c3Z c3Z 0x002c#32,
    [(0x002c#32, none, .pure), (0x002e#32, none, .pure)],
    push8Trace 0x03a8 3 c3Z (w8OfNat M.st1.y2M),
    [(0x0030#32, none, .pure), (0x0032#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< 0),
    [(0x0034#32, none, .pure)], syncAllC3Trace c3Sp 0,
    [(0x0036#32, none, .pure), (0x0038#32, none, .pure), (0x003a#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3T1 c3Z 0x003e#32,
    [(0x003e#32, none, .pure), (0x0040#32, none, .pure), (0x0042#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3T2 c3T1 0x0046#32,
    [(0x0046#32, none, .pure), (0x0048#32, none, .pure)],
    push8Trace 0x0394 2 c3T1 (w8OfNat M.st2.dVal),
    [(0x004a#32, none, .pure), (0x004c#32, none, .pure)],
    push8Trace 0x03a8 3 c3T2 (w8OfNat M.st2.y1p),
    [(0x004e#32, none, .pure), (0x0050#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< 7),
    [(0x0052#32, none, .pure)], syncAllC3Trace c3Sp 7,
    [(0x0054#32, some (true, c3IterAddr, 4), .pure)],
    c3ZadduIterTrace 2 0 z0 ].flatten

private noncomputable def c3Sg1Bwd0Trace (M : Ecdh4Model) : List CoreStepSpec :=
  [ [(0x00cc#32, none, .pure)], c3RunSgTrace 2 M.sg1,
    [(0x00ce#32, none, .pure), (0x00d0#32, some (true, c3IterAddr, 4), .pure)],
    c3BwdIterTrace 0 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false ].flatten

private noncomputable def c3Win64Trace (k : Nat) (M : Ecdh4Model) (n : Nat) : List CoreStepSpec :=
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  [ [(0x012a#32, none, .fifoPop 2 topM),
     (0x012c#32, none, .pure), (0x0130#32, none, .pure),
     (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)],
    c3Win64LoopTrace 8,
    [(0x014e#32, none, .pure)], syncAllC3Trace c3Sp 7,
    [(0x0150#32, none, .pure), (0x0154#32, some (true, c3IterAddr, 4), .pure)],
    c3WinLoopTrace k M.bwd7.tblX M.bwd7.tblY n 2 ].flatten

private noncomputable def c3TailTrace (M : Ecdh4Model) : List CoreStepSpec :=
  let rzW : BitVec 32 := if M.rZero then 0xffffffff#32 else 0#32
  let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
  [ [(0x0166#32, none, .fifoPop 2 rzW),
     (0x0168#32, some (true, c3TmpAddr, 4), .pure),
     (0x016a#32, none, .pure), (0x016c#32, none, .pure), (0x016e#32, none, .pure)],
    feFreezeTrace 0x0688#32 0x044c#32 c3Z3 c3Z3 0x0170#32,
    [(0x0170#32, none, .pure), (0x0172#32, none, .pure)],
    isZeroMaskTrace 0x0d4c#32 c3Z3 0x0176#32,
    [(0x0176#32, some (false, c3TmpAddr, 4), .pure),
     (0x0178#32, none, .pure),
     (0x017a#32, some (false, c3ZeroPAddr, 4), .pure),
     (0x017c#32, none, .pure), (0x0180#32, none, .pure),
     (0x0182#32, some (false, c3ZeroQAddr, 4), .pure),
     (0x0184#32, none, .pure), (0x0188#32, none, .pure),
     (0x018a#32, some (true, c3TmpAddr, 4), .pure),
     (0x018c#32, none, .fifoPush 1 eqW),
     (0x018e#32, none, .pure), (0x0190#32, none, .pure), (0x0192#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3Z c3ZFin,
    [(0x0194#32, none, .pure), (0x0196#32, none, .pure), (0x0198#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3ZOrig c3Z,
    [(0x019a#32, none, .pure), (0x019c#32, none, .pure), (0x019e#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3ZsqOrig c3Zsq,
    [(0x01a0#32, none, .pure)], syncAllC3Trace c3Sp 0,
    [(0x01a2#32, none, .pure), (0x01a4#32, none, .pure)],
    c3DblNTrace 1 M.win0Dbl4.accOut M.dbl1A0 [M.dbl1Step],
    [(0x01a6#32, some (false, c3TmpAddr, 4), .pure),
     (0x01a8#32, none, .pure), (0x01ac#32, none, .pure),
     (0x01ae#32, none, .pure), (0x01b0#32, none, .pure)],
    cmov8Trace 0x0446 0x0d34 c3Z c3ZFin,
    [(0x01b2#32, none, .pure)], c3RunSgTrace 0 M.sg2,
    [(0x01b4#32, none, .pure), (0x01b6#32, none, .pure), (0x01b8#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Zsq c3Z 0x01ba#32,
    [(0x01ba#32, none, .pure), (0x01bc#32, none, .pure)],
    push8Trace 0x0380 1 c3Zsq (w8OfNat M.d2),
    [(0x01be#32, none, .pure), (0x01c0#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< 7) ].flatten

private theorem strip_flatten_map : ∀ (xs : List (List CoreStepSpec)),
    stripPureOps xs.flatten = (xs.map stripPureOps).flatten
  | [] => rfl
  | x :: xs => by
    simp only [List.flatten_cons, List.map_cons, stripPureOps_append, strip_flatten_map xs]

private theorem c3_strip_blk1 (inp : P256Ecdh4Input) (M : Ecdh4Model) (z0 : Ecdh4ZadduStep)
    (hpyL : inp.2.2.length = 8) (hpyLt : ecdh4WordsVal inp.2.2 < 2 ^ 256)
    (hz0 : z0.zIn < 2 ^ 256 ∧ z0.h2 < 2 ^ 256 ∧ z0.aIn < 2 ^ 256 ∧
      z0.cVal < 2 ^ 256 ∧ z0.qyIn < 2 ^ 256 ∧ z0.dVal < 2 ^ 256) :
    let px := ecdh4WordsVal inp.2.1
    let py := ecdh4WordsVal inp.2.2
    let initHost : FifoId → List (BitVec 32) := fun f =>
      match f.val with | 0 => inp.1 | 1 => inp.2.1 | 2 => inp.2.2 | _ => []
    let tv := mkTokVal (catF initHost (catF (catF (pushStage1 px py M.st1)
      (pushStage2 M.st1 M.st2)) (pushZaddu z0)))
    stripPureOps (c3Blk1Trace py M z0) = (blkStage12Z0.ops 3).map (·.toBioIoOp tv) := by
  intro px py initHost tv
  have h2 : ∀ t, tv 2 t = ([inp.2.2, w8OfNat py, mul2HWords py ecdh4R2, w8OfNat M.st2.dVal,
      w8OfNat z0.h2, w8OfNat z0.aIn, mul2HWords z0.zIn z0.h2, w8OfNat z0.cVal,
      mul2HWords z0.aIn z0.cVal, w8OfNat z0.dVal, w8OfNat z0.qyIn,
      mul2HWords z0.qyIn z0.dVal, w8OfNat z0.tVal].flatten).getD t 0#32 := by
    intro t; simp only [tv, mkTokVal, catF, initHost, pushStage1, pushStage2, pushZaddu, fid2_val,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have h3 : ∀ t, tv 3 t = ([m2hWords py ecdh4R2, w8OfNat M.st1.y2M, w8OfNat M.st2.y1p,
      m2hWords z0.zIn z0.h2, m2hWords z0.aIn z0.cVal, w8OfNat z0.w2,
      m2hWords z0.qyIn z0.dVal, w8OfNat z0.qyNew].flatten).getD t 0#32 := by
    intro t; simp only [tv, mkTokVal, catF, initHost, pushStage1, pushStage2, pushZaddu, fid3_val,
      List.flatten_cons, List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc]
  have hpy := map_tokPop8_eq (f := 2) (t := 8) (tv := tv) (w8_len py) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm0 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 16) (tv := tv)
    hpyLt ecdh4R2_lt
    (fun k hk => h3 _ ▸ getD_flatten_drop [] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _] _ _ (by len_tok) (by rw [mul2H_len]; exact hk))
  have hy2 := map_tokPush8_eq (f := 3) (t := 12) (tv := tv) (w8_len M.st1.y2M) fun k hk =>
    h3 _ ▸ getD_flatten_drop [_] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hd2 := map_tokPush8_eq (f := 2) (t := 28) (tv := tv) (w8_len M.st2.dVal) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hy1 := map_tokPush8_eq (f := 3) (t := 20) (tv := tv) (w8_len M.st2.y1p) fun k hk =>
    h3 _ ▸ getD_flatten_drop [_, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hh2 := map_tokPop8_eq (f := 2) (t := 36) (tv := tv) (w8_len z0.h2) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have ha := map_tokPop8_eq (f := 2) (t := 44) (tv := tv) (w8_len z0.aIn) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm1 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 28) (th := 52) (tv := tv)
    hz0.1 hz0.2.1
    (fun k hk => h3 _ ▸ getD_flatten_drop [_, _, _] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _] _ _ (by len_tok)
      (by rw [mul2H_len]; exact hk))
  have hc := map_tokPop8_eq (f := 2) (t := 64) (tv := tv) (w8_len z0.cVal) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm2 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 40) (th := 72) (tv := tv)
    hz0.2.2.1 hz0.2.2.2.1
    (fun k hk => h3 _ ▸ getD_flatten_drop [_, _, _, _] _ _ (by len_tok) (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _, _] _ _ (by len_tok)
      (by rw [mul2H_len]; exact hk))
  have hw2 := map_tokPush8_eq (f := 3) (t := 52) (tv := tv) (w8_len z0.w2) fun k hk =>
    h3 _ ▸ getD_flatten_drop [_, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hdv := map_tokPop8_eq (f := 2) (t := 84) (tv := tv) (w8_len z0.dVal) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _, _, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hqy := map_tokPop8_eq (f := 2) (t := 92) (tv := tv) (w8_len z0.qyIn) fun k hk =>
    h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _, _, _, _] _ _ (by len_tok)
      (by rw [w8_len]; exact hk)
  have hm3 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 60) (th := 100) (tv := tv)
    hz0.2.2.2.2.1 hz0.2.2.2.2.2
    (fun k hk => h3 _ ▸ getD_flatten_drop [_, _, _, _, _, _] _ _ (by len_tok)
      (by rw [m2h_len]; exact hk))
    (fun k hk => h2 _ ▸ getD_flatten_drop [_, _, _, _, _, _, _, _, _, _, _] _ _ (by len_tok)
      (by rw [mul2H_len]; exact hk))
  have ht := map_tokPush8_eq (f := 2) (t := 112) (tv := tv) (w8_len z0.tVal) fun _ _ =>
    h2 _ ▸ getD_flatten_last [_, _, _, _, _, _, _, _, _, _, _, _] _ (by len_tok)
  have hqn := map_tokPush8_eq (f := 3) (t := 72) (tv := tv) (w8_len z0.qyNew) fun _ _ =>
    h3 _ ▸ getD_flatten_last [_, _, _, _, _, _, _] _ (by len_tok)
  have heB0 : (4#24 : BitVec 24) <<< 0 = 1#24 <<< (evB 0).val := by decide +kernel
  have heB1 : (4#24 : BitVec 24) <<< 7 = 1#24 <<< (evB 1).val := by decide +kernel
  have hinit : (1#32 <<< evInitBit.val : BitVec 32) = 1#32 := by decide +kernel
  have hpyLt' : py < 2 ^ 256 := hpyLt
  unfold c3Blk1Trace
  rw [strip_flatten_map, c3_ops_stage12Z0]
  simp only [List.map_cons, List.map_nil, List.map_append, List.flatten_cons, List.flatten_nil,
    stripPureOps_evSet, stripPureOps_feAddC3, stripPureOps_feSqrCompact,
    strip_push8_w8, strip_pop8_w8, c3_strip_syncAll0, c3_strip_syncAll7,
    c3_strip_mul2 _ _ _ _ _ _ hpyLt' ecdh4R2_lt,
    c3_strip_zaddu_raw 2 0 z0 hz0.1 hz0.2.1 hz0.2.2.1 hz0.2.2.2.1 hz0.2.2.2.2.1 hz0.2.2.2.2.2,
    stripPureOps_cons_pure, stripPureOps_cons_evWait, stripPureOps_nil,
    heB0, heB1, show nextBank3 2 = 0 from rfl, show next2Bank3 2 = 1 from rfl]
  rw [hpy, hm0, hy2, hd2, hy1, hh2, ha, hm1, hc, hm2, hw2, hdv, hqy, hm3, ht, hqn]
  generalize (w8OfNat py).map (BioIoOp.fifoPop 2) = G0
  generalize feMul2IoOps 3 2 (fe8OfNat py) (fe8OfNat ecdh4R2) = G1
  generalize (w8OfNat M.st1.y2M).map (BioIoOp.fifoPush 3) = G2
  generalize (w8OfNat M.st2.dVal).map (BioIoOp.fifoPush 2) = G3
  generalize (w8OfNat M.st2.y1p).map (BioIoOp.fifoPush 3) = G4
  generalize (w8OfNat z0.h2).map (BioIoOp.fifoPop 2) = G5
  generalize (w8OfNat z0.aIn).map (BioIoOp.fifoPop 2) = G6
  generalize feMul2IoOps 3 2 (fe8OfNat z0.zIn) (fe8OfNat z0.h2) = G7
  generalize (w8OfNat z0.cVal).map (BioIoOp.fifoPop 2) = G8
  generalize feMul2IoOps 3 2 (fe8OfNat z0.aIn) (fe8OfNat z0.cVal) = G9
  generalize (w8OfNat z0.w2).map (BioIoOp.fifoPush 3) = G10
  generalize (w8OfNat z0.dVal).map (BioIoOp.fifoPop 2) = G11
  generalize (w8OfNat z0.qyIn).map (BioIoOp.fifoPop 2) = G12
  generalize feMul2IoOps 3 2 (fe8OfNat z0.qyIn) (fe8OfNat z0.dVal) = G13
  generalize (w8OfNat z0.tVal).map (BioIoOp.fifoPush 2) = G14
  generalize (w8OfNat z0.qyNew).map (BioIoOp.fifoPush 3) = G15
  simp only [BlockOp.toBioIoOp, hinit, List.nil_append, List.cons_append, List.append_nil,
    List.append_assoc]

private theorem c3_strip_sg1Bwd0 (M : Ecdh4Model)
    (hbs0 : let bs := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
      bs.invZ2 < 2 ^ 256 ∧ bs.invZIn < 2 ^ 256)
    (hh2_5 : M.fwd6.h2s 5 < 2 ^ 256) :
    let bs0 := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
    stripPureOps (c3Sg1Bwd0Trace M) =
      (blkSafeGcd1Bwd0.ops 3).map (·.toBioIoOp (mkTokVal (catF (pushSafeGcd M.sg1)
        (pushBwd bs0 (M.fwd6.h2s 5) false)))) := by
  dsimp only
  let bs0 := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
  let tv := mkTokVal (catF (pushSafeGcd M.sg1) (pushBwd bs0 (M.fwd6.h2s 5) false))
  have hzfr := map_tokPush8_eq (f := 0) (t := 0) (tv := tv) (w8_len M.sg1.zFr) fun k hk => by
    simp only [tv, mkTokVal, catF, pushSafeGcd, fid0_val]
    exact getD_head (by rw [w8_len]; exact hk)
  have hdout := map_tokPop8_eq (f := 1) (t := 0) (tv := tv) (w8_len M.sg1.dOut) fun k hk => by
    simp only [tv, mkTokVal, catF, pushSafeGcd, fid1_val]
    exact getD_head (by rw [w8_len]; exact hk)
  have hiz2 := map_tokPush8_eq (f := 1) (t := 8) (tv := tv) (w8_len bs0.invZ2) fun k hk => by
    simp only [tv, mkTokVal, catF]
    rw [getD_skip_eq (pushSafeGcd_len_1 M.sg1)]
    simp only [pushBwd, fid1_val, List.append_assoc]
    exact getD_slice_head (by rw [w8_len]; exact hk)
  have hm1 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 78) (th := 40) (tv := tv)
    hbs0.1 hbs0.2
    (fun k hk => by
      simp only [tv, mkTokVal, catF]; rw [getD_skip_eq (pushSafeGcd_len_3 M.sg1)]
      simp only [pushBwd, fid3_val, Bool.false_eq_true, ↓reduceIte]
      exact getD_slice_head (by rw [m2h_len]; exact hk))
    (fun k hk => by
      simp only [tv, mkTokVal, catF]; rw [getD_skip_eq (pushSafeGcd_len_2 M.sg1)]
      simp only [pushBwd, fid2_val, Bool.false_eq_true, ↓reduceIte]
      exact getD_slice_head (by rw [mul2H_len]; exact hk))
  have hiz3 := map_tokPush8_eq (f := 0) (t := 20) (tv := tv) (w8_len bs0.invZ3) fun k hk => by
    have h0 : tv 0 (20 + k) = ([pushSafeGcd M.sg1 0, m2hWords bs0.xIn bs0.invZ2,
        w8OfNat bs0.invZ3, m2hWords bs0.yIn bs0.invZ3,
        w8OfNat bs0.yRaw].flatten).getD (20 + k) 0#32 := by
      simp only [tv, mkTokVal, catF, pushBwd, fid0_val, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]
    exact h0 ▸ getD_flatten_drop [_, _] _ _ (by len_tok) (by rw [w8_len]; exact hk)
  have hm2 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 90) (th := 52) (tv := tv)
    hbs0.2 hh2_5
    (fun _ _ => by
      simp only [tv, mkTokVal, catF, pushBwd, fid3_val, Bool.false_eq_true, ↓reduceIte,
        ← List.append_assoc]
      exact getD_tail (by rw [List.length_append, pushSafeGcd_len_3, m2h_len]))
    (fun _ _ => by
      simp only [tv, mkTokVal, catF, pushBwd, fid2_val, Bool.false_eq_true, ↓reduceIte,
        ← List.append_assoc]
      exact getD_tail (by rw [List.length_append, pushSafeGcd_len_2, mul2H_len]))
  have hb0raw := c3_strip_bwd_raw 0 5 bs0 (M.fwd6.h2s 5) false hbs0.1 hbs0.2 hh2_5
  unfold c3Sg1Bwd0Trace
  rw [strip_flatten_map, c3_ops_sg1Bwd0]
  simp only [List.map_cons, List.map_nil, List.map_append, List.flatten_cons, List.flatten_nil,
    c3_strip_runSg, stripPureOps_cons_pure, stripPureOps_nil]
  rw [hb0raw, hzfr, hdout, hiz2, hm1, hiz3, hm2]
  generalize (w8OfNat M.sg1.zFr).map (BioIoOp.fifoPush 0) = S0
  generalize (w8OfNat M.sg1.dOut).map (BioIoOp.fifoPop 1) = S1
  generalize (w8OfNat bs0.invZ2).map (BioIoOp.fifoPush 1) = S2
  generalize feMul2IoOps 3 2 (fe8OfNat bs0.invZ2) (fe8OfNat bs0.invZIn) = S3
  generalize (w8OfNat bs0.invZ3).map (BioIoOp.fifoPush 0) = S4
  generalize feMul2IoOps 3 2 (fe8OfNat bs0.invZIn) (fe8OfNat (M.fwd6.h2s 5)) = S5
  simp only [Bool.false_eq_true, ↓reduceIte, nextBank3, next2Bank3, BlockOp.toBioIoOp,
    List.nil_append, List.cons_append, List.append_nil, List.append_assoc]
  rfl

private theorem c3_win64_preEq_gen (k : Nat) (f2 : FifoId → List (BitVec 32)) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    (blkWin64DblPre.ops 3).map (·.toBioIoOp (mkTokVal (catF (pushWin64 k) f2))) =
    [.fifoPop 2 topM, .evSet (1#24 <<< (evM2 1).val), .evWait (1#32 <<< (evD 1).val),
     .evClr (bankMask 0), .evSet (1#24 <<< (evA 2).val)] ++
    ((blkDblPreScan 2).ops 3).map (·.toBioIoOp (mkTokVal f2)) := by
  dsimp only
  let tv1 := mkTokVal (catF (pushWin64 k) f2)
  let tv2 := mkTokVal f2
  have h1 : ∀ j, tv1 1 j = tv2 1 j := fun _ => rfl
  have h3 : ∀ j, tv1 3 j = tv2 3 j := fun _ => rfl
  have h2 : ∀ j, tv1 2 (j + 1) = tv2 2 j := fun j => by
    simp only [tv1, tv2, mkTokVal, catF, pushWin64, fid2_val, List.cons_append, List.nil_append,
      List.getD_cons_succ]
  have h0 : mkTokVal (catF (pushWin64 k) f2) 2 0 =
      (if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32) := by
    simp only [mkTokVal, catF, pushWin64, fid2_val, List.cons_append, List.getD_cons_zero]
  rw [c3_ops_win64DblPre, show (blkDblPreScan 2).ops 3 =
    tokPop8 2 0 ++ tokPop8 1 0 ++ tokMul2Master 3 2 0 8 ++ tokPush8 1 8 ++
      [.evClr (bankMask 1), .evSet (evA 0)] by
    simpa [nextBank3, next2Bank3] using c3_ops_dblPreScan 2]
  simp only [List.map_append]
  have hpx : (tokPop8 2 1).map (·.toBioIoOp tv1) = (tokPop8 2 0).map (·.toBioIoOp tv2) := by
    simp only [tokPop8, List.map_cons, List.map_nil, BlockOp.toBioIoOp, h2]
  have hpy : (tokPop8 1 0).map (·.toBioIoOp tv1) = (tokPop8 1 0).map (·.toBioIoOp tv2) := by
    simp only [tokPop8, List.map_cons, List.map_nil, BlockOp.toBioIoOp, h1]
  have hm : (tokMul2Master 3 2 0 9).map (·.toBioIoOp tv1) =
      (tokMul2Master 3 2 0 8).map (·.toBioIoOp tv2) := by
    simp only [tokMul2Master, List.map_cons, List.map_nil, BlockOp.toBioIoOp, h2, h3]
  have ha : (tokPush8 1 8).map (·.toBioIoOp tv1) = (tokPush8 1 8).map (·.toBioIoOp tv2) := by
    simp only [tokPush8, List.map_cons, List.map_nil, BlockOp.toBioIoOp, h1]
  rw [hpx, hpy, hm, ha]
  generalize (tokPop8 2 0).map (·.toBioIoOp tv2) = P0
  generalize (tokPop8 1 0).map (·.toBioIoOp tv2) = P1
  generalize (tokMul2Master 3 2 0 8).map (·.toBioIoOp tv2) = P2
  generalize (tokPush8 1 8).map (·.toBioIoOp tv2) = P3
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc, h0]

private theorem c3_win64_preEq (k : Nat) (acc : Ecdh4Acc) (mag sgn : Nat) (zq : Bool) (a0 : Nat) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    (blkWin64DblPre.ops 3).map
      (·.toBioIoOp (mkTokVal (catF (pushWin64 k) (pushDblPre acc true mag sgn zq a0)))) =
    [.fifoPop 2 topM, .evSet (1#24 <<< (evM2 1).val), .evWait (1#32 <<< (evD 1).val),
     .evClr (bankMask 0), .evSet (1#24 <<< (evA 2).val)] ++
    ((blkDblPreScan 2).ops 3).map
      (·.toBioIoOp (mkTokVal (pushDblPre acc true mag sgn zq a0))) :=
  c3_win64_preEq_gen k (pushDblPre acc true mag sgn zq a0)

private theorem c3_strip_win64_aux (k : Nat) (M : Ecdh4Model) (n rem : Nat)
    (htX : ∀ i, M.bwd7.tblX i < 2 ^ 256) (htY : ∀ i < 8, M.bwd7.tblY i < p256)
    (hn : n = rem + 1) (hle : rem ≤ 63) (hrem : 63 - rem = 0) (hremZ : (rem == 0) = false)
    (hwin64Eq : M.win64 = ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 0) :
    let d4 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    stripPureOps (c3Win64Trace k M n) =
      (blkWin64DblPre.ops 3).map (·.toBioIoOp (mkTokVal (catF (pushWin64 k)
        (pushDblPre M.win64 true d4.mag d4.sgn d4.zeroQ d4.a0)))) ++
      chainIoOps (ecdh4WinBodyEntries 0 d4 m) 3 ++
      chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY rem 0) 3 := by
  subst hn
  dsimp only
  let d4 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
  let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
  have hw0 := c3_strip_dblN_scan 2 M.win64 d4 m
    (hwin64Eq ▸ ecdh4MainAcc_lt k M.bwd7.tblX M.bwd7.tblY htX htY 0)
    (mkDbl4_lt k 63 M.bwd7.tblX M.bwd7.tblY M.win64 htX htY) rfl rfl false
  have hrest := c3_strip_winLoop k M.bwd7.tblX M.bwd7.tblY htX htY rem 0 hle
  have hnb2 : nextBank3 2 = 0 := rfl
  rw [hnb2] at hw0
  have hloop : c3WinLoopTrace k M.bwd7.tblX M.bwd7.tblY (rem + 1) 2 =
      c3WinTrace 2 M.win64 d4 m false ++ c3WinLoopTrace k M.bwd7.tblX M.bwd7.tblY rem 0 := by
    change c3WinTrace 2 (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY (63 - rem)) _ _ (rem == 0) ++
      c3WinLoopTrace k M.bwd7.tblX M.bwd7.tblY rem (nextBank3 2) = _
    rw [hrem, hremZ, hnb2, ← hwin64Eq]
  unfold c3Win64Trace
  rw [hloop, c3_win64_preEq k M.win64 d4.mag d4.sgn d4.zeroQ d4.a0]
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
    c3_strip_win64Loop, c3_strip_syncAll7, stripPureOps_cons_pure, stripPureOps_cons_pop,
    stripPureOps_nil, hw0, hrest]
  generalize ((blkDblPreScan 2).ops 3).map
    (·.toBioIoOp (mkTokVal (pushDblPre M.win64 true d4.mag d4.sgn d4.zeroQ d4.a0))) = W0
  generalize chainIoOps (ecdh4WinBodyEntries 0 d4 m) 3 = W1
  generalize chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY rem 0) 3 = W2
  simp only [List.nil_append, List.cons_append, List.append_nil, List.append_assoc]

private theorem c3_strip_win64 (k : Nat) (M : Ecdh4Model)
    (htX : ∀ i, M.bwd7.tblX i < 2 ^ 256) (htY : ∀ i < 8, M.bwd7.tblY i < p256)
    (hwin64Eq : M.win64 = ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 0) :
    let d4 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    stripPureOps (c3Win64Trace k M 64) =
      (blkWin64DblPre.ops 3).map (·.toBioIoOp (mkTokVal (catF (pushWin64 k)
        (pushDblPre M.win64 true d4.mag d4.sgn d4.zeroQ d4.a0)))) ++
      chainIoOps (ecdh4WinBodyEntries 0 d4 m) 3 ++
      chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY 63 0) 3 :=
  c3_strip_win64_aux k M 64 63 htX htY rfl (Nat.le_refl 63) rfl rfl hwin64Eq

private theorem c3_tail_ops_stage8_gen (f1 f2 : FifoId → List (BitVec 32))
    (rzW eqW : BitVec 32) (x y pA pT a0 : Nat)
    (hpA : pA < 2 ^ 256) (hpT : pT < 2 ^ 256)
    (hf1_1 : f1 1 = [eqW]) (hf1_2 : f1 2 = [rzW]) (hf1_3 : f1 3 = [])
    (hf2_1 : f2 1 = w8OfNat y ++ w8OfNat a0)
    (hf2_2 : f2 2 = w8OfNat x ++ mul2HWords pA pT)
    (hf2_3 : f2 3 = m2hWords pA pT) :
    (blkStage8EqDblPre.ops 3).map (·.toBioIoOp (mkTokVal (catF f1 f2))) =
      [.fifoPop 2 rzW, .fifoPush 1 eqW,
       .evSet (1#24 <<< (evM2 0).val), .evWait (1#32 <<< (evD 0).val),
       .evClr (bankMask 2), .evSet (1#24 <<< (evA 1).val)] ++
      (w8OfNat x).map (.fifoPop 2) ++ (w8OfNat y).map (.fifoPop 1) ++
      feMul2IoOps 3 2 (fe8OfNat pA) (fe8OfNat pT) ++ (w8OfNat a0).map (.fifoPush 1) ++
      [.evClr (bankMask 0), .evSet (1#24 <<< (evA 2).val)] := by
  let tv8 := mkTokVal (catF f1 f2)
  have hpx8 := map_tokPop8_eq (f := 2) (t := 1) (tv := tv8) (w8_len x) fun j hj => by
    simp only [tv8, mkTokVal, catF, hf1_2, hf2_2, List.cons_append, List.nil_append]
    rw [Nat.add_comm 1 j]; simp only [List.getD_cons_succ]
    exact getD_slice_head (by rw [w8_len]; exact hj)
  have hpy8 := map_tokPop8_eq (f := 1) (t := 1) (tv := tv8) (w8_len y) fun j hj => by
    simp only [tv8, mkTokVal, catF, hf1_1, hf2_1, List.cons_append, List.nil_append]
    rw [Nat.add_comm 1 j]; simp only [List.getD_cons_succ]
    exact getD_slice_head (by rw [w8_len]; exact hj)
  have hm8 := map_tokMul2Master_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 9) (tv := tv8) hpA hpT
    (fun _ _ => by simp only [tv8, mkTokVal, catF, hf1_3, hf2_3, List.nil_append, Nat.zero_add])
    (fun _ _ => by
      simp only [tv8, mkTokVal, catF, hf1_2, hf2_2, ← List.append_assoc]
      exact getD_tail (by len_tok))
  have ha8 := map_tokPush8_eq (f := 1) (t := 9) (tv := tv8) (w8_len a0) fun _ _ => by
    simp only [tv8, mkTokVal, catF, hf1_1, hf2_1, ← List.append_assoc]
    exact getD_tail (by len_tok)
  have hrz : mkTokVal (catF f1 f2) 2 0 = rzW := by
    simp only [mkTokVal, catF, hf1_2, List.cons_append, List.getD_cons_zero]
  have heq : mkTokVal (catF f1 f2) 1 0 = eqW := by
    simp only [mkTokVal, catF, hf1_1, List.cons_append, List.getD_cons_zero]
  rw [c3_ops_stage8EqDblPre]
  simp only [List.map_append]
  rw [hpx8, hpy8, hm8, ha8]
  generalize (w8OfNat x).map (BioIoOp.fifoPop 2) = T1
  generalize (w8OfNat y).map (BioIoOp.fifoPop 1) = T2
  generalize feMul2IoOps 3 2 (fe8OfNat pA) (fe8OfNat pT) = T3
  generalize (w8OfNat a0).map (BioIoOp.fifoPush 1) = T4
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc, hrz, heq]

private theorem pushDblPre_parts (acc : Ecdh4Acc) (scan : Bool) (mag sgn : Nat) (zq : Bool)
    (a0 : Nat) :
    pushDblPre acc scan mag sgn zq a0 3 =
      m2hWords (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2 ∧
    pushDblPre acc scan mag sgn zq a0 2 =
      w8OfNat acc.x ++ mul2HWords (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2 ∧
    pushDblPre acc scan mag sgn zq a0 1 = w8OfNat acc.y ++ w8OfNat a0 := by
  unfold pushDblPre; cases calcAPre acc.x acc.zsq; exact ⟨rfl, rfl, rfl⟩

private theorem c3_tail_ops_stage8 (M : Ecdh4Model) :
    let rzW : BitVec 32 := if M.rZero then 0xffffffff#32 else 0#32
    let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
    let tv8 := mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
      (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))
    (blkStage8EqDblPre.ops 3).map (·.toBioIoOp tv8) =
      [.fifoPop 2 rzW, .fifoPush 1 eqW,
       .evSet (1#24 <<< (evM2 0).val), .evWait (1#32 <<< (evD 0).val),
       .evClr (bankMask 2), .evSet (1#24 <<< (evA 1).val)] ++
      (w8OfNat M.win0Dbl4.accOut.x).map (.fifoPop 2) ++
      (w8OfNat M.win0Dbl4.accOut.y).map (.fifoPop 1) ++
      feMul2IoOps 3 2
        (fe8OfNat (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1)
        (fe8OfNat (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2) ++
      (w8OfNat M.dbl1A0).map (.fifoPush 1) ++
      [.evClr (bankMask 0), .evSet (1#24 <<< (evA 2).val)] :=
  let hcpLt := calcAPre_lt M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq
  let hdp := pushDblPre_parts M.win0Dbl4.accOut false 0 0 false M.dbl1A0
  c3_tail_ops_stage8_gen (pushStage8Eq M.rZero M.eqFlag)
    (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0) _ _
    M.win0Dbl4.accOut.x M.win0Dbl4.accOut.y
    (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
    (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2
    M.dbl1A0 hcpLt.1 hcpLt.2 rfl rfl rfl hdp.2.2 hdp.2.1 hdp.1

private theorem c3_tail_ops_stage10 (M : Ecdh4Model) :
    let tv10 := mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M))
    (blkSafeGcd2Stage10.ops 3).map (·.toBioIoOp tv10) =
      (w8OfNat M.sg2.zFr).map (.fifoPush 0) ++ (w8OfNat M.sg2.dOut).map (.fifoPop 1) ++
      [.evSet (1#24 <<< (evM2 0).val), .evWait (1#32 <<< (evD 0).val),
       .evClr (bankMask 2), .evSet (1#24 <<< (evA 1).val)] ++
      (w8OfNat M.d2).map (.fifoPush 1) ++ [.evSet (1#24 <<< (evB 1).val)] := by
  dsimp only
  let tv10 := mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M))
  have hzfr := map_tokPush8_eq (f := 0) (t := 0) (tv := tv10) (w8_len M.sg2.zFr) fun j hj => by
    simp only [tv10, mkTokVal, catF, pushSafeGcd, fid0_val]
    exact getD_head (by rw [w8_len]; exact hj)
  have hdout := map_tokPop8_eq (f := 1) (t := 0) (tv := tv10) (w8_len M.sg2.dOut) fun j hj => by
    simp only [tv10, mkTokVal, catF, pushSafeGcd, fid1_val]
    exact getD_head (by rw [w8_len]; exact hj)
  have hd2s := map_tokPush8_eq (f := 1) (t := 8) (tv := tv10) (w8_len M.d2) fun j hj => by
    simp only [tv10, mkTokVal, catF]
    rw [getD_skip_eq (pushSafeGcd_len_1 M.sg2)]
    simp only [pushStage10, fid1_val, List.append_assoc]
    exact getD_slice_head (by rw [w8_len]; exact hj)
  rw [c3_ops_sg2Stage10]
  simp only [List.map_append]
  rw [hzfr, hdout, hd2s]
  generalize (w8OfNat M.sg2.zFr).map (BioIoOp.fifoPush 0) = T5
  generalize (w8OfNat M.sg2.dOut).map (BioIoOp.fifoPop 1) = T6
  generalize (w8OfNat M.d2).map (BioIoOp.fifoPush 1) = T7
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc]

private theorem c3_strip_dblN1 (acc : Ecdh4Acc) (a0 : Nat) (s : Ecdh4DblStep) :
    stripPureOps (c3DblNTrace 1 acc a0 [s]) =
      (w8OfNat acc.x).map (.fifoPop 2) ++ (w8OfNat acc.y).map (.fifoPop 1) ++
      feMul2IoOps 3 2 (fe8OfNat (calcAPre acc.x acc.zsq).1) (fe8OfNat (calcAPre acc.x acc.zsq).2) ++
      (w8OfNat a0).map (.fifoPush 1) ++
      [.evClr (bankMask 0), .evSet (1#24 <<< (evA 2).val)] ++
      stripPureOps (c3DblIterTrace 2 s true) := by
  have hcpLt := calcAPre_lt acc.x acc.zsq
  unfold c3DblNTrace
  cases h : calcAPre acc.x acc.zsq with
  | mk pA pT =>
    rw [h] at hcpLt
    simp only [c3DblLoopTrace, stripPureOps_flatten_cons, stripPureOps_flatten_nil,
      c3_strip_calcAPre, c3_strip_mul2 _ _ _ _ _ _ hcpLt.1 hcpLt.2, strip_push8_w8, strip_pop8_w8,
      stripPureOps_c3AdvSetA, stripPureOps_cons_pure, stripPureOps_nil,
      show nextBank3 1 = 2 from rfl, show next2Bank3 1 = 0 from rfl,
      List.nil_append, List.cons_append, List.append_nil, List.append_assoc]

private theorem c3_strip_tail (M : Ecdh4Model)
    (hd1 : M.dbl1Step.yIn < 2 ^ 256 ∧ M.dbl1Step.zIn < 2 ^ 256 ∧
      M.dbl1Step.aPreA < 2 ^ 256 ∧ M.dbl1Step.aPreT < 2 ^ 256) :
    stripPureOps (c3TailTrace M) =
      chainIoOps
        [(blkStage8EqDblPre,
            mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
              (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))),
         (blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
         (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))] 3 := by
  have hdbl := c3_strip_dblIter 2 M.dbl1Step true hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2
  simp only [↓reduceIte] at hdbl
  have heB1 : (4#24 : BitVec 24) <<< 7 = 1#24 <<< (evB 1).val := by decide +kernel
  unfold c3TailTrace
  simp only [chainIoOps_cons, chainIoOps_nil, List.append_nil]
  rw [← hdbl, c3_tail_ops_stage8 M, c3_tail_ops_stage10 M, strip_flatten_map]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    c3_strip_dblN1, stripPureOps_feFreeze, stripPureOps_isZeroMask, stripPureOps_copy8,
    c3_strip_syncAll0, stripPureOps_cmov8, c3_strip_runSg, stripPureOps_feSqrCompact,
    strip_push8_w8, stripPureOps_evSet, show nextBank3 0 = 1 from rfl,
    show next2Bank3 0 = 2 from rfl, heB1]
  generalize stripPureOps (c3DblIterTrace 2 M.dbl1Step true) = T0
  generalize (w8OfNat M.win0Dbl4.accOut.x).map (BioIoOp.fifoPop 2) = T1
  generalize (w8OfNat M.win0Dbl4.accOut.y).map (BioIoOp.fifoPop 1) = T2
  generalize feMul2IoOps 3 2 (fe8OfNat (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1)
    (fe8OfNat (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2) = T3
  generalize (w8OfNat M.dbl1A0).map (BioIoOp.fifoPush 1) = T4
  generalize (w8OfNat M.sg2.zFr).map (BioIoOp.fifoPush 0) = T5
  generalize (w8OfNat M.sg2.dOut).map (BioIoOp.fifoPop 1) = T6
  generalize (w8OfNat M.d2).map (BioIoOp.fifoPush 1) = T7
  simp only [stripPureOps_cons_pure, stripPureOps_cons_pop, stripPureOps_cons_push,
    stripPureOps_nil, List.nil_append, List.cons_append, List.append_nil, List.append_assoc]

private theorem flatten_split_c3
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
     a17 a18 a19 a20 a21 a22 a23 a24 a25 a26
     z1 z2 z3 z4 z5 s1 s2 s3 s4 b1 b2 b3 b4 b5 b6 w1 w2 w3 w4 w5 w6
     t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 :
     List CoreStepSpec) :
    [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
     a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
     z1, z2, z3, z4, z5, s1, s2, s3, s4, b1, b2, b3, b4, b5, b6,
     w1, w2, w3, w4, w5, w6,
     t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
     t20, t21, t22, t23, t24].flatten =
    [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
     a17, a18, a19, a20, a21, a22, a23, a24, a25, a26].flatten ++
    (z1 ++ (z2 ++ (z3 ++ (z4 ++ (z5 ++
    ([s1, s2, s3, s4].flatten ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++
    ([w1, w2, w3, w4, w5, w6].flatten ++
     [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
      t20, t21, t22, t23, t24].flatten))))))))))))) := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem c3_trace_split (k py : Nat) (M : Ecdh4Model) :
    stripPureOps (core3FullTraceOf k py M) =
      stripPureOps (c3Blk1Trace py M (zadduStepAt M.st1 M.st2 0)) ++
      (stripPureOps (c3ZadduIterTrace 0 1 (zadduStepAt M.st1 M.st2 1)) ++
      (stripPureOps (c3ZadduIterTrace 1 2 (zadduStepAt M.st1 M.st2 2)) ++
      (stripPureOps (c3ZadduIterTrace 2 3 (zadduStepAt M.st1 M.st2 3)) ++
      (stripPureOps (c3ZadduIterTrace 0 4 (zadduStepAt M.st1 M.st2 4)) ++
      (stripPureOps (c3ZadduIterTrace 1 5 (zadduStepAt M.st1 M.st2 5)) ++
      (stripPureOps (c3Sg1Bwd0Trace M) ++
      (stripPureOps
        (c3BwdIterTrace 1 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4) false) ++
      (stripPureOps
        (c3BwdIterTrace 2 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3) false) ++
      (stripPureOps
        (c3BwdIterTrace 0 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2) false) ++
      (stripPureOps
        (c3BwdIterTrace 1 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1) false) ++
      (stripPureOps
        (c3BwdIterTrace 2 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0) false) ++
      (stripPureOps (c3BwdIterTrace 0 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6) 0 true) ++
      (stripPureOps (c3Win64Trace k M 64) ++
       stripPureOps (c3TailTrace M)))))))))))))) := by
  have h : core3FullTraceOf k py M =
      c3Blk1Trace py M (zadduStepAt M.st1 M.st2 0) ++
      (c3ZadduIterTrace 0 1 (zadduStepAt M.st1 M.st2 1) ++
      (c3ZadduIterTrace 1 2 (zadduStepAt M.st1 M.st2 2) ++
      (c3ZadduIterTrace 2 3 (zadduStepAt M.st1 M.st2 3) ++
      (c3ZadduIterTrace 0 4 (zadduStepAt M.st1 M.st2 4) ++
      (c3ZadduIterTrace 1 5 (zadduStepAt M.st1 M.st2 5) ++
      (c3Sg1Bwd0Trace M ++
      (c3BwdIterTrace 1 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4) false ++
      (c3BwdIterTrace 2 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3) false ++
      (c3BwdIterTrace 0 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2) false ++
      (c3BwdIterTrace 1 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1) false ++
      (c3BwdIterTrace 2 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0) false ++
      (c3BwdIterTrace 0 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6) 0 true ++
      (c3Win64Trace k M 64 ++ c3TailTrace M))))))))))))) := by
    unfold core3FullTraceOf c3Blk1Trace c3Sg1Bwd0Trace c3Win64Trace c3TailTrace
    exact flatten_split_c3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [h]; simp only [stripPureOps_append]

private theorem core3_stripPureOps_of (inp : P256Ecdh4Input) (M : Ecdh4Model)
    (hpyL : inp.2.2.length = 8) (hpyLt : ecdh4WordsVal inp.2.2 < 2 ^ 256)
    (hs1Lt : M.st1.pxM < 2 ^ 256 ∧ M.st1.pyM < 2 ^ 256 ∧
      M.st1.y2M < 2 ^ 256 ∧ M.st1.tblY0 < 2 ^ 256)
    (hs2Lt : M.st2.x1p < 2 ^ 256 ∧ M.st2.y1p < 2 ^ 256 ∧
      M.st2.x2Out < 2 ^ 256 ∧ M.st2.y2p < 2 ^ 256)
    (hfwd6Eq : M.fwd6 = ecdh4FwdRun M.st1 M.st2 6)
    (hinv8Lt : M.sg1.dOut < 2 ^ 256)
    (hbwd7Eq : M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7)
    (htY0 : M.st1.tblY0 < p256)
    (hwin64Eq : M.win64 = ecdh4MainAcc (ecdh4WordsVal inp.1) M.bwd7.tblX M.bwd7.tblY 0)
    (hd1Lt : M.dbl1Step.yIn < 2 ^ 256 ∧ M.dbl1Step.zIn < 2 ^ 256 ∧
      M.dbl1Step.aPreA < 2 ^ 256 ∧ M.dbl1Step.aPreT < 2 ^ 256) :
    stripPureOps (core3FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2) M) =
      chainIoOps (ecdh4ChainOf inp M) 3 := by
  have hfwd := ecdh4FwdRun_lt M.st1 M.st2 hs1Lt hs2Lt
  have hzLt : ∀ d, let z := zadduStepAt M.st1 M.st2 d
      z.zIn < 2 ^ 256 ∧ z.h2 < 2 ^ 256 ∧ z.aIn < 2 ^ 256 ∧
      z.cVal < 2 ^ 256 ∧ z.qyIn < 2 ^ 256 ∧ z.dVal < 2 ^ 256 := fun d => by
    have hst := hfwd d
    have hz := mkZadduStep_lt _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1
    exact ⟨hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.1, hz.2.2.2.2.2.2.1,
      hz.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.1⟩
  have hfwd6 := hfwd6Eq ▸ hfwd 6
  have hbwdAt := fun d => ecdh4BwdStepAt_lt M.fwd6 M.sg1.dOut d hinv8Lt hfwd6.2.2.2.2.2.1
    hfwd6.2.2.2.2.2.2.1
  have hbwd7Lt := hbwd7Eq ▸ ecdh4BwdRun_lt M.fwd6 M.sg1.dOut hinv8Lt hfwd6.2.2.2.2.2.1
    hfwd6.2.2.2.2.2.2.1 7
  have hfwdTblY0 : M.fwd6.tblY 0 < p256 := by
    have hkeep : ∀ d, (ecdh4FwdRun M.st1 M.st2 d).tblY 0 = M.st1.tblY0 := fun d => by
      induction d with | zero => rfl | succ _ ih => exact ih
    rw [hfwd6Eq, hkeep 6]; exact htY0
  have htY : ∀ i < 8, M.bwd7.tblY i < p256 := fun i hi =>
    hbwd7Eq ▸ ecdh4BwdRun_tblY_lt_p256 M.fwd6 M.sg1.dOut hfwdTblY0 7 (Nat.le_refl 7) i
      (if h0 : i = 0 then .inl h0 else .inr ⟨by omega, hi⟩)
  rw [c3_trace_split (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2) M,
    c3_strip_blk1 inp M (zadduStepAt M.st1 M.st2 0) hpyL hpyLt (hzLt 0),
    c3_strip_zaddu 0 1 _ (hzLt 1).1 (hzLt 1).2.1 (hzLt 1).2.2.1 (hzLt 1).2.2.2.1
      (hzLt 1).2.2.2.2.1 (hzLt 1).2.2.2.2.2,
    c3_strip_zaddu 1 2 _ (hzLt 2).1 (hzLt 2).2.1 (hzLt 2).2.2.1 (hzLt 2).2.2.2.1
      (hzLt 2).2.2.2.2.1 (hzLt 2).2.2.2.2.2,
    c3_strip_zaddu 2 3 _ (hzLt 3).1 (hzLt 3).2.1 (hzLt 3).2.2.1 (hzLt 3).2.2.2.1
      (hzLt 3).2.2.2.2.1 (hzLt 3).2.2.2.2.2,
    c3_strip_zaddu 0 4 _ (hzLt 4).1 (hzLt 4).2.1 (hzLt 4).2.2.1 (hzLt 4).2.2.2.1
      (hzLt 4).2.2.2.2.1 (hzLt 4).2.2.2.2.2,
    c3_strip_zaddu 1 5 _ (hzLt 5).1 (hzLt 5).2.1 (hzLt 5).2.2.1 (hzLt 5).2.2.2.1
      (hzLt 5).2.2.2.2.1 (hzLt 5).2.2.2.2.2,
    c3_strip_sg1Bwd0 M ⟨(hbwdAt 0).2.1, (hbwdAt 0).1⟩ (hfwd6.2.2.2.2.2.2.2 5),
    c3_strip_bwdMid 1 4 _ _ (hbwdAt 1).2.1 (hbwdAt 1).1 (hfwd6.2.2.2.2.2.2.2 4),
    c3_strip_bwdMid 2 3 _ _ (hbwdAt 2).2.1 (hbwdAt 2).1 (hfwd6.2.2.2.2.2.2.2 3),
    c3_strip_bwdMid 0 2 _ _ (hbwdAt 3).2.1 (hbwdAt 3).1 (hfwd6.2.2.2.2.2.2.2 2),
    c3_strip_bwdMid 1 1 _ _ (hbwdAt 4).2.1 (hbwdAt 4).1 (hfwd6.2.2.2.2.2.2.2 1),
    c3_strip_bwdMid 2 0 _ _ (hbwdAt 5).2.1 (hbwdAt 5).1 (hfwd6.2.2.2.2.2.2.2 0),
    c3_strip_bwdLast _ (hbwdAt 6).2.1 (hbwdAt 6).1,
    c3_strip_win64 (ecdh4WordsVal inp.1) M hbwd7Lt.2.1 htY hwin64Eq,
    c3_strip_tail M hd1Lt]
  have hch := ecdh4ChainOf_eq inp M
  dsimp only at hch
  rw [hch, chainIoOps_ecdh4_shape]
  simp only [List.append_assoc]
  refine congrArg (· ++ _) (congrArg (fun g => (blkStage12Z0.ops 3).map (·.toBioIoOp (mkTokVal g)))
    (funext fun f => ?_))
  rcases f with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem mkEcdh4ModelAux_elim_c3 (dMain k px py : Nat) (P : Ecdh4Model → Prop)
    (h : ∀ (M : Ecdh4Model),
      M.st1 = mkStage1 px py → M.st2 = mkStage2 M.st1 → M.fwd6 = ecdh4FwdRun M.st1 M.st2 6 →
      M.sg1 = mkSgRun M.fwd6.zCur constE0Mont → M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7 →
      M.win64 = mkWin64Acc k M.bwd7.tblX M.bwd7.tblY →
      M.win0Dbl4 = mkDbl4 k 0 M.bwd7.tblX M.bwd7.tblY
        (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY dMain) →
      M.dbl1Step = mkDblStep M.win0Dbl4.accOut
        (ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
                  (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2) false → P M) :
    P (mkEcdh4ModelAux dMain k px py) := h _ rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Core 3 Stripped IO-Op Match (`core3_stripPureOps`):**
Stripping pure instructions from `core3FullTrace inp` yields `chainIoOps (ecdh4Chain inp) 3`. -/
theorem core3_stripPureOps (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    stripPureOps (core3FullTrace inp) = chainIoOps (ecdh4Chain inp) 3 := by
  change stripPureOps (core3FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2)
    (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))) =
    chainIoOps (ecdh4ChainOf inp
      (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))) 3
  apply mkEcdh4ModelAux_elim_c3 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
    (ecdh4WordsVal inp.2.2)
    (fun M => stripPureOps (core3FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2) M) =
      chainIoOps (ecdh4ChainOf inp M) 3)
  intro M hs1Eq hs2Eq hfwd6Eq hsg1Eq hbwd7Eq hw64Eq hw0Eq hd1Eq
  have hpyLt : ecdh4WordsVal inp.2.2 < 2 ^ 256 := by
    have := ecdh4WordsVal_lt inp.2.2; rwa [hV.2.2.1] at this
  have hs1Lt : M.st1.pxM < 2 ^ 256 ∧ M.st1.pyM < 2 ^ 256 ∧
      M.st1.y2M < 2 ^ 256 ∧ M.st1.tblY0 < 2 ^ 256 :=
    hs1Eq ▸ ⟨ecdh4Mul_lt _ _, ecdh4Mul_lt _ _, ecdh4Add_lt _ _, ecdh4Freeze_lt_pow _⟩
  have hs2Lt : M.st2.x1p < 2 ^ 256 ∧ M.st2.y1p < 2 ^ 256 ∧
      M.st2.x2Out < 2 ^ 256 ∧ M.st2.y2p < 2 ^ 256 :=
    hs2Eq ▸ ⟨ecdh4Mul_lt _ _, ecdh4Sqr_lt _, ecdh4Sub_lt _ _, ecdh4Sub_lt _ _⟩
  have hfwd6 := hfwd6Eq ▸ ecdh4FwdRun_lt M.st1 M.st2 hs1Lt hs2Lt 6
  have hinv8Lt : M.sg1.dOut < 2 ^ 256 := hsg1Eq ▸ mkSgRun_dOut_lt _ _
  have hbwd7Lt := hbwd7Eq ▸ ecdh4BwdRun_lt M.fwd6 M.sg1.dOut hinv8Lt hfwd6.2.2.2.2.2.1
    hfwd6.2.2.2.2.2.2.1 7
  have htY0 : M.st1.tblY0 < p256 := hs1Eq ▸ ecdh4Freeze_lt _
  have hfwdTblY0 : M.fwd6.tblY 0 < p256 := by
    have hkeep : ∀ d, (ecdh4FwdRun M.st1 M.st2 d).tblY 0 = M.st1.tblY0 := fun d => by
      induction d with | zero => rfl | succ _ ih => exact ih
    rw [hfwd6Eq, hkeep 6]; exact htY0
  have htY : ∀ i < 8, M.bwd7.tblY i < p256 := fun i hi =>
    hbwd7Eq ▸ ecdh4BwdRun_tblY_lt_p256 M.fwd6 M.sg1.dOut hfwdTblY0 7 (Nat.le_refl 7) i
      (if h0 : i = 0 then .inl h0 else .inr ⟨by omega, hi⟩)
  have hw0Acc : AccLt M.win0Dbl4.accOut := hw0Eq ▸
    (mkDbl4_lt (ecdh4WordsVal inp.1) 0 M.bwd7.tblX M.bwd7.tblY
      (ecdh4MainAcc (ecdh4WordsVal inp.1) M.bwd7.tblX M.bwd7.tblY 63) hbwd7Lt.2.1 htY).2.2.2
  have hd1Bnd : M.dbl1Step.yIn < 2 ^ 256 ∧ M.dbl1Step.zIn < 2 ^ 256 ∧
      M.dbl1Step.aPreA < 2 ^ 256 ∧ M.dbl1Step.aPreT < 2 ^ 256 :=
    hd1Eq ▸ (dblStep_bounds (doNext := false) hw0Acc (ecdh4Mul_lt _ _)).1
  exact core3_stripPureOps_of inp M hV.2.2.1 hpyLt hs1Lt hs2Lt hfwd6Eq hinv8Lt hbwd7Eq htY0
    hw64Eq hd1Bnd

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
