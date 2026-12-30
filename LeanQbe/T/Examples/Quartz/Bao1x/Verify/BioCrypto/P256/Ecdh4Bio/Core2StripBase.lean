/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Parts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2OpsCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripOpsKit

/-!
# Core 2 Stripped IO-Op Match (`Ecdh4Bio.Core2Strip`)

Proves `core2_stripPureOps`: for every valid NIST P-256 ECDH input `inp`,
`stripPureOps (core2FullTrace inp) = chainIoOps (ecdh4Chain inp) 2`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem stripPureOps_catT_nil : stripPureOps (catT []) = [] := rfl

theorem strip_evAdv0 : stripPureOps (evAdvWaitATrace 0x020c c2ShAddr 0) =
    [BioIoOp.evWait (1#32 <<< (evA 1).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_evAdvWaitA 0x020c c2ShAddr 0

theorem strip_evAdv7 : stripPureOps (evAdvWaitATrace 0x020c c2ShAddr 7) =
    [BioIoOp.evWait (1#32 <<< (evA 2).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_evAdvWaitA 0x020c c2ShAddr 1

theorem strip_evAdv14 : stripPureOps (evAdvWaitATrace 0x020c c2ShAddr 14) =
    [BioIoOp.evWait (1#32 <<< (evA 0).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_evAdvWaitA 0x020c c2ShAddr 2

theorem stripPureOps_catT_cons (t : List CoreStepSpec) (ts : List (List CoreStepSpec)) :
    stripPureOps (catT (t :: ts)) = stripPureOps t ++ stripPureOps (catT ts) := by
  cases ts with
  | nil => simp [catT, stripPureOps_nil]
  | cons u us => exact stripPureOps_append t (catT (u :: us))

theorem stripPureOps_catT_split (a b : List (List CoreStepSpec)) :
    stripPureOps (catT (a ++ b)) = stripPureOps (catT a) ++ stripPureOps (catT b) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, stripPureOps_catT_cons, ih, List.append_assoc]

theorem stripPureOps_m2h_nat (a b : Nat) :
    stripPureOps (mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 a 4) (limb32 a 5) (limb32 a 6)
      (limb32 a 7) (w8OfNat b)) =
    mul2HelperIoOps 3 2 (fe8OfNat a) (fe8OfNat b) := by
  have h := stripPureOps_mul2Helper 0x09c0 3 2 c2Sp (fe8OfNat a) (fe8OfNat b)
  rw [fe8OfNat_toList] at h
  exact h

private theorem map_tokC2SgBatches (sg : Ecdh4SgRun) (p2 p3 : List (BitVec 32))
    (tv : FifoId → Nat → BitVec 32)
    (h2 : ∀ t < 40, tv 2 t = (pushSafeGcd sg 2 ++ p2).getD t 0#32)
    (h3 : ∀ t < 78, tv 3 t = (pushSafeGcd sg 3 ++ p3).getD t 0#32) :
    ∀ rem b, b + rem = 19 →
    stripPureOps (c2SgLoopTrace sg b (rem + 1)) =
      (tokC2SgBatches rem (4 * b) (2 * b + 1)).map (·.toBioIoOp tv) ++
      [.fifoPush 3 (sg.batches 19).u, .fifoPush 3 (sg.batches 19).v] := by
  have h2at : ∀ k < 19,
      tv 2 (2 * k + 1) = (sg.batches k).f0Out ∧ tv 2 (2 * k + 2) = (sg.batches k).g0Out := by
    intro k hk
    have hflat : ∀ (xs : List Nat) (j : Nat) (hj : j < xs.length),
        ((xs.map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten).getD (2 * j) 0#32 =
          (sg.batches (xs[j]'hj)).f0Out ∧
        ((xs.map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten).getD
          (2 * j + 1) 0#32 = (sg.batches (xs[j]'hj)).g0Out := by
      intro xs
      induction xs with
      | nil => intro _ hj; cases hj
      | cons _ tl ih =>
        intro j hj
        cases j with
        | zero => simp
        | succ m =>
          have := ih m (Nat.lt_of_succ_lt_succ hj)
          simpa [Nat.mul_succ, Nat.add_assoc] using this
    have hk' := hflat (List.range 19) k (by simpa using hk)
    simp only [List.getElem_range] at hk'
    have hlen38 := sg_f2_flatten_len sg
    have hget : ∀ i < 38, tv 2 (i + 1) =
        ((List.range 19).map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten.getD
          i 0#32 := by
      intro i hi
      have h := h2 (i + 1) (by omega)
      change tv 2 (i + 1) = ([sg.g0Init] ++
        ((List.range 19).map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten ++
        [sg.fSignW] ++ p2).getD (i + 1) 0#32 at h
      rw [h, List.append_assoc, List.append_assoc, getD_skip_1 (by omega)]
      simp only [Nat.add_sub_cancel]
      exact getD_slice_head (by omega)
    exact ⟨(hget (2 * k) (by omega)).trans hk'.1, (hget (2 * k + 1) (by omega)).trans hk'.2⟩
  have h3at : ∀ k < 19,
      tv 3 (4 * k) = (sg.batches k).u ∧ tv 3 (4 * k + 1) = (sg.batches k).v ∧
      tv 3 (4 * k + 2) = (sg.batches k).q ∧ tv 3 (4 * k + 3) = (sg.batches k).r := by
    intro k hk
    have hflat : ∀ (xs : List Nat) (j : Nat) (hj : j < xs.length),
        ((xs.map fun b => [(sg.batches b).u, (sg.batches b).v, (sg.batches b).q,
          (sg.batches b).r]).flatten).getD (4 * j) 0#32 = (sg.batches (xs[j]'hj)).u ∧
        ((xs.map fun b => [(sg.batches b).u, (sg.batches b).v, (sg.batches b).q,
          (sg.batches b).r]).flatten).getD (4 * j + 1) 0#32 = (sg.batches (xs[j]'hj)).v ∧
        ((xs.map fun b => [(sg.batches b).u, (sg.batches b).v, (sg.batches b).q,
          (sg.batches b).r]).flatten).getD (4 * j + 2) 0#32 = (sg.batches (xs[j]'hj)).q ∧
        ((xs.map fun b => [(sg.batches b).u, (sg.batches b).v, (sg.batches b).q,
          (sg.batches b).r]).flatten).getD (4 * j + 3) 0#32 = (sg.batches (xs[j]'hj)).r := by
      intro xs
      induction xs with
      | nil => intro _ hj; cases hj
      | cons _ tl ih =>
        intro j hj
        cases j with
        | zero => simp
        | succ m =>
          have := ih m (Nat.lt_of_succ_lt_succ hj)
          simpa [Nat.mul_succ, Nat.add_assoc] using this
    have hk' := hflat (List.range 19) k (by simpa using hk)
    simp only [List.getElem_range] at hk'
    have hlen76 := sg_f3_flatten_len sg
    have hget : ∀ i < 76, tv 3 i =
        ((List.range 19).map fun b => [(sg.batches b).u, (sg.batches b).v, (sg.batches b).q,
          (sg.batches b).r]).flatten.getD i 0#32 := by
      intro i hi
      have h := h3 i (by omega)
      change tv 3 i = (((List.range 19).map fun b => [(sg.batches b).u, (sg.batches b).v,
        (sg.batches b).q, (sg.batches b).r]).flatten ++
        [(sg.batches 19).u, (sg.batches 19).v] ++ p3).getD i 0#32 at h
      rw [h, List.append_assoc]
      exact getD_slice_head (by omega)
    exact ⟨(hget _ (by omega)).trans hk'.1, (hget _ (by omega)).trans hk'.2.1,
      (hget _ (by omega)).trans hk'.2.2.1, (hget _ (by omega)).trans hk'.2.2.2⟩
  intro rem
  induction rem with
  | zero =>
    intro b hb
    have hb19 : b = 19 := by omega
    subst hb19
    simp [c2SgLoopTrace, c2SgBatchTrace, tokC2SgBatches, stripPureOps_append, stripPureOps,
      isIoStep, stripPureOps_divstepsNC2]
  | succ r ih =>
    intro b hb
    have hbLt : b < 19 := by omega
    have hrec := ih (b + 1) (by omega)
    have h2b := h2at b hbLt
    have h3b := h3at b hbLt
    dsimp only [c2SgLoopTrace, tokC2SgBatches]
    rw [stripPureOps_append, hrec]
    simp only [c2SgBatchTrace, Bool.false_eq_true, ↓reduceIte, stripPureOps_append,
      stripPureOps_nil, stripPureOps_cons_pure, stripPureOps_cons_push, stripPureOps_cons_pop,
      stripPureOps_divstepsNC2, stripPureOps_sgUpdateDePC2, stripPureOps_copyW,
      List.map_cons, BlockOp.toBioIoOp,
      List.nil_append, List.cons_append,
      h2b.1, h2b.2, h3b.1, h3b.2.1, h3b.2.2.1, h3b.2.2.2,
      show 4 * (b + 1) = 4 * b + 4 by omega, show 2 * (b + 1) + 1 = 2 * b + 1 + 2 by omega]

theorem stripPureOps_c2SafeGcd (b : Fin 3) (sg : Ecdh4SgRun) (isFin : Bool)
    (p1 p2 p3 : List (BitVec 32)) (tv : FifoId → Nat → BitVec 32)
    (h1 : ∀ t < 8, tv 1 t = (pushSafeGcd sg 1 ++ p1).getD t 0#32)
    (h2 : ∀ t < 40, tv 2 t = (pushSafeGcd sg 2 ++ p2).getD t 0#32)
    (h3 : ∀ t < 78, tv 3 t = (pushSafeGcd sg 3 ++ p3).getD t 0#32) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c2SafeGcdTrace sg isFin) =
      (tokC2SafeGcd b).map (·.toBioIoOp tv) := by
  have hloop : stripPureOps (c2SgLoopTrace sg 0 20) =
      (tokC2SgBatches 19 0 1).map (·.toBioIoOp tv) ++
      [.fifoPush 3 (sg.batches 19).u, .fifoPush 3 (sg.batches 19).v] :=
    map_tokC2SgBatches sg p2 p3 tv h2 h3 19 0 rfl
  have hg0 : tv 2 0 = sg.g0Init := by
    have h := h2 0 (by decide)
    change tv 2 0 = ([sg.g0Init] ++ _ ++ _ ++ p2).getD 0 0#32 at h
    simpa [List.append_assoc] using h
  have hlen38 := sg_f2_flatten_len sg
  have hlen76 := sg_f3_flatten_len sg
  have hfs : tv 2 39 = sg.fSignW := by
    have h := h2 39 (by decide)
    change tv 2 39 = ([sg.g0Init] ++
      ((List.range 19).map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten ++
      [sg.fSignW] ++ p2).getD 39 0#32 at h
    rw [h, List.append_assoc, List.append_assoc, getD_skip_1 (by omega),
      getD_skip_l hlen38 (by omega)]
    rfl
  have hu19 : tv 3 76 = (sg.batches 19).u := by
    have h := h3 76 (by decide)
    change tv 3 76 = (((List.range 19).map fun b => [(sg.batches b).u, (sg.batches b).v,
      (sg.batches b).q, (sg.batches b).r]).flatten ++
      [(sg.batches 19).u, (sg.batches 19).v] ++ p3).getD 76 0#32 at h
    rw [h, List.append_assoc, getD_skip_l hlen76 (by omega)]
    rfl
  have hv19 : tv 3 77 = (sg.batches 19).v := by
    have h := h3 77 (by decide)
    change tv 3 77 = (((List.range 19).map fun b => [(sg.batches b).u, (sg.batches b).v,
      (sg.batches b).q, (sg.batches b).r]).flatten ++
      [(sg.batches 19).u, (sg.batches 19).v] ++ p3).getD 77 0#32 at h
    rw [h, List.append_assoc, getD_skip_l hlen76 (by omega)]
    rfl
  have hp8 : (tokPush8 1 0).map (·.toBioIoOp tv) = (w8OfNat sg.dOut).map (.fifoPush 1) := by
    apply map_tokPush8_eq (w8_len _)
    intro i hi
    have h := h1 i hi
    change tv 1 i = (w8OfNat sg.dOut ++ p1).getD i 0#32 at h
    rw [Nat.zero_add, h]
    exact getD_slice_head (by rw [w8_len]; exact hi)
  have hfin : stripPureOps (if isFin then [(0x0114#32, none, .pure),
    (0x0118#32, none, .pure)] else []) =
      [] := by cases isFin <;> rfl
  unfold c2SafeGcdTrace tokC2SafeGcd
  simp only [List.map_append, hp8, hfin,
    stripPureOps_append, stripPureOps_nil, stripPureOps_cons_pure, stripPureOps_cons_pop,
    stripPureOps_zeroW, stripPureOps_copyW, stripPureOps_sgUpdateDePC2, stripPureOps_feFreeze,
    stripPureOps_feCnegP, stripPureOps_push8 _ _ _ _ (w8_len _), hloop]
  generalize (tokC2SgBatches 19 0 1).map (·.toBioIoOp tv) = L
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_nil, List.append_assoc, hg0, hfs, hu19, hv19]

theorem stripPureOps_c2Zaddu (b : Fin 3) (zs : Ecdh4ZadduStep)
    (hz : zs.zIn < 2 ^ 256) (hh : zs.h2 < 2 ^ 256) (ha : zs.aIn < 2 ^ 256)
    (hc : zs.cVal < 2 ^ 256) (hq : zs.qyIn < 2 ^ 256) (hd : zs.dVal < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c2ZadduIterTrace b zs) =
      ((blkZaddu b).ops 2).map (·.toBioIoOp (mkTokVal (pushZaddu zs))) ++
      [BioIoOp.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  rw [c2_ops_zaddu]
  unfold c2ZadduIterTrace
  have hm1 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 16)
    (tv := mkTokVal (pushZaddu zs)) hz hh
    (fun i hi => by
      simp only [mkTokVal, fid3_val, pushZaddu, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [mkTokVal, fid2_val, pushZaddu, List.append_assoc]
      rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega)]
      rw [show 16 + i - 8 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hm2 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 12) (th := 36)
    (tv := mkTokVal (pushZaddu zs)) ha hc
    (fun i hi => by
      simp only [mkTokVal, fid3_val, pushZaddu, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega)]
      rw [show 12 + i - 12 = i by omega]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [mkTokVal, fid2_val, pushZaddu, List.append_assoc]
      rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega)]
      rw [show 36 + i - 8 - 8 - 12 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hm3 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 32) (th := 64)
    (tv := mkTokVal (pushZaddu zs)) hq hd
    (fun i hi => by
      simp only [mkTokVal, fid3_val, pushZaddu, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega)]
      rw [show 32 + i - 12 - 12 - 8 = i by omega]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [mkTokVal, fid2_val, pushZaddu, List.append_assoc]
      rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega)]
      rw [show 64 + i - 8 - 8 - 12 - 8 - 12 - 8 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have heB : (4#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evB b).val := by
    rcases fin3_cases b with rfl | rfl | rfl <;> decide
  have heY : (32#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evY4 b).val := by
    rcases fin3_cases b with rfl | rfl | rfl <;> decide
  simp only [List.map_append, hm1, hm2, hm3,     stripPureOps_append, stripPureOps_nil,
    stripPureOps_cons_pure, stripPureOps_m2h_nat,
    stripPureOps_evWait, stripPureOps_evAdvWaitA]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_nil, List.append_assoc, heB, heY]

theorem stripPureOps_c2BwdMid (b : Fin 3) (bs : Ecdh4BwdStep) (h2v : Nat)
    (hi2 : bs.invZ2 < 2 ^ 256) (hiz : bs.invZIn < 2 ^ 256) (hh2 : h2v < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c2BwdIterTrace b bs h2v false) =
      ((blkBwdMid b).ops 2).map (·.toBioIoOp (mkTokVal (pushBwd bs h2v false))) ++
      [BioIoOp.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  rw [c2_ops_bwdMid]
  unfold c2BwdIterTrace
  have hm1 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 0)
    (tv := mkTokVal (pushBwd bs h2v false)) hi2 hiz
    (fun i hi => by
      simp only [mkTokVal, fid3_val, pushBwd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [mkTokVal, fid2_val, pushBwd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hm2 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 12) (th := 12)
    (tv := mkTokVal (pushBwd bs h2v false)) hiz hh2
    (fun i _ => by
      simp only [mkTokVal, fid3_val, pushBwd, Bool.false_eq_true, ↓reduceIte]
      exact getD_slice_end (m2h_len _ _))
    (fun i _ => by
      simp only [mkTokVal, fid2_val, pushBwd, Bool.false_eq_true, ↓reduceIte]
      exact getD_slice_end (mul2H_len _ _))
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, hm1, hm2,
    stripPureOps_append, stripPureOps_nil,
    stripPureOps_cons_pure, stripPureOps_m2h_nat, stripPureOps_evAdvWaitA]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_nil, List.append_assoc]

theorem stripPureOps_c2BwdLast (bs : Ecdh4BwdStep)
    (hi2 : bs.invZ2 < 2 ^ 256) (hiz : bs.invZIn < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA 0).val) :: stripPureOps (c2BwdIterTrace 0 bs 0 true) =
      (blkBwdLast.ops 2).map (·.toBioIoOp (mkTokVal (pushBwd bs 0 true))) ++
      [BioIoOp.evWait (1#32 <<< (evA 1).val)] := by
  rw [c2_ops_bwdLast]
  unfold c2BwdIterTrace
  have hm1 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 0)
    (tv := mkTokVal (pushBwd bs 0 true)) hi2 hiz
    (fun i _ => by simp [mkTokVal, fid3_val, pushBwd])
    (fun i _ => by simp [mkTokVal, pushBwd])
  simp only [↓reduceIte, List.map_append, hm1,     stripPureOps_append, stripPureOps_nil,
    stripPureOps_cons_pure, stripPureOps_m2h_nat,
    stripPureOps_evAdvWaitA]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_nil]
  rfl

theorem stripPureOps_c2DblIter (b : Fin 3) (s : Ecdh4DblStep) (isLast : Bool)
    (hy : s.yIn < 2 ^ 256) (hz : s.zIn < 2 ^ 256)
    (ha : s.aPreA < 2 ^ 256) (ht : s.aPreT < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c2DblIterTrace b s isLast) =
      ((if isLast then blkDblIterLast b else blkDblIterMid b).ops 2).map
        (·.toBioIoOp (mkTokVal (pushDblIter s isLast))) ++
      [BioIoOp.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  have heC : (8#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evC b).val := by
    rcases fin3_cases b with rfl | rfl | rfl <;> decide
  have heY : (32#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evY4 b).val := by
    rcases fin3_cases b with rfl | rfl | rfl <;> decide
  cases isLast with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, c2_ops_dblIterMid]
    unfold c2DblIterTrace
    have hm1 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 0)
      (tv := mkTokVal (pushDblIter s false)) hy hz
      (fun i hi => by
        simp only [mkTokVal, fid3_val, pushDblIter, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          List.append_assoc]
        exact getD_slice_head (by rw [m2h_len]; exact hi))
      (fun i hi => by
        simp only [mkTokVal, fid2_val, pushDblIter, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          List.append_assoc]
        exact getD_slice_head (by rw [mul2H_len]; exact hi))
    have hp3 := map_tokPop8_eq (f := 3) (t := 12) (tv := mkTokVal (pushDblIter s false))
      (w8_len s.zNew) fun i hi => by
        simp only [mkTokVal, fid3_val, pushDblIter, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc]
        rw [getD_skip_l (m2h_len _ _) (by omega)]
        rw [show 12 + i - 12 = i by omega]
        exact getD_slice_head (by rw [w8_len]; exact hi)
    have hp2 := map_tokPush8_eq (f := 2) (t := 20) (tv := mkTokVal (pushDblIter s false))
      (w8_len s.zsqNew) fun i hi => by
        simp only [mkTokVal, fid2_val, pushDblIter, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc]
        rw [getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega)]
        rw [show 20 + i - 12 - 8 = i by omega]
        exact getD_slice_head (by rw [w8_len]; exact hi)
    have hm2 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 28) (th := 36)
      (tv := mkTokVal (pushDblIter s false)) ha ht
      (fun i _ => by
        simp only [mkTokVal, fid3_val, pushDblIter, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc]
        rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
          getD_skip_l (w8_len _) (by omega)]
        simp [show 28 + i - 12 - 8 - 8 = i by omega])
      (fun i hi => by
        simp only [mkTokVal, fid2_val, pushDblIter, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc]
        rw [getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
          getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega)]
        rw [show 36 + i - 12 - 8 - 8 - 8 = i by omega]
        exact getD_slice_head (by rw [mul2H_len]; exact hi))
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, hm1, hp3, hp2, hm2,
      stripPureOps_append, stripPureOps_nil,
      stripPureOps_cons_pure, stripPureOps_m2h_nat, stripPureOps_pop8 _ _ _ _ (w8_len _),
      stripPureOps_feSqrC2, stripPureOps_evWait, stripPureOps_push8 _ _ _ _ (w8_len _),
      stripPureOps_evAdvWaitA]
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc, heC, heY]
  | true =>
    simp only [↓reduceIte, c2_ops_dblIterLast]
    unfold c2DblIterTrace
    have hm1 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 0)
      (tv := mkTokVal (pushDblIter s true)) hy hz
      (fun i hi => by
        simp only [mkTokVal, fid3_val, pushDblIter, ↓reduceIte, Nat.zero_add, List.append_assoc]
        exact getD_slice_head (by rw [m2h_len]; exact hi))
      (fun i hi => by
        simp only [mkTokVal, fid2_val, pushDblIter, ↓reduceIte, Nat.zero_add, List.append_assoc]
        exact getD_slice_head (by rw [mul2H_len]; exact hi))
    have hp3 := map_tokPop8_eq (f := 3) (t := 12) (tv := mkTokVal (pushDblIter s true))
      (w8_len s.zNew) fun i hi => by
        simp only [mkTokVal, fid3_val, pushDblIter, ↓reduceIte, List.append_assoc]
        rw [getD_skip_l (m2h_len _ _) (by omega)]
        rw [show 12 + i - 12 = i by omega]
        exact getD_slice_head (by rw [w8_len]; exact hi)
    have hp2 := map_tokPush8_eq (f := 2) (t := 20) (tv := mkTokVal (pushDblIter s true))
      (w8_len s.zsqNew) fun i hi => by
        simp only [mkTokVal, fid2_val, pushDblIter, ↓reduceIte, List.append_assoc]
        rw [getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega)]
        rw [show 20 + i - 12 - 8 = i by omega]
        exact getD_slice_head (by rw [w8_len]; exact hi)
    simp only [↓reduceIte, List.map_append, hm1, hp3, hp2,
      stripPureOps_append, stripPureOps_nil,
      stripPureOps_cons_pure, stripPureOps_m2h_nat, stripPureOps_pop8 _ _ _ _ (w8_len _),
      stripPureOps_feSqrC2, stripPureOps_evWait, stripPureOps_push8 _ _ _ _ (w8_len _),
      stripPureOps_evAdvWaitA]
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc, heC]

theorem stripPureOps_c2Madd (b : Fin 3) (m : Ecdh4Madd)
    (hacc : AccLt m.accIn)
    (hh2 : m.h2 < 2 ^ 256) (hi : m.iVal < 2 ^ 256) (hj : m.jVal < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c2MaddTrace b m) =
      ((blkMadd12 b).ops 2).map (·.toBioIoOp (mkTokVal (catF (pushMadd1 m) (pushMadd2 m)))) ++
      [BioIoOp.evWait (1#32 <<< (evA (next2Bank3 b)).val)] := by
  rw [c2_ops_madd12]
  unfold c2MaddTrace
  have heC0 : (8#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evC b).val := by
    rcases fin3_cases b with rfl | rfl | rfl <;> decide
  have heC1 : (8#32 : BitVec 32) <<< bankSh (nextBank3 b) = 1#32 <<< (evC (nextBank3 b)).val := by
    rcases fin3_cases b with rfl | rfl | rfl <;> decide
  have hnb2 : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl

  let tv := mkTokVal (catF (pushMadd1 m) (pushMadd2 m))
  have hm1 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 1) (tv := tv)
    hacc.2.2.1 hacc.2.2.2
    (fun i hi' => by
      simp only [tv, mkTokVal, fid3_val, catF, pushMadd1, pushMadd2, Nat.zero_add,
        List.append_assoc]
      exact getD_slice_head (by rw [m2h_len]; exact hi'))
    (fun i hi' => by
      simp only [tv, mkTokVal, fid2_val, catF, pushMadd1, pushMadd2, List.append_assoc]
      rw [getD_skip_1 (by omega)]
      rw [show 1 + i - 1 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi'))
  have hm2 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 20) (th := 21) (tv := tv)
    hh2 hacc.2.2.1
    (fun i hi' => by
      simp only [tv, mkTokVal, fid3_val, catF, pushMadd1, pushMadd2, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega)]
      rw [show 20 + i - 12 - 8 = i by omega]
      exact getD_slice_head (by rw [m2h_len]; exact hi'))
    (fun i hi' => by
      simp only [tv, mkTokVal, fid2_val, catF, pushMadd1, pushMadd2, List.append_assoc]
      rw [getD_skip_1 (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega)]
      rw [show 21 + i - 1 - 12 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi'))
  have hp3 := map_tokPop8_eq (f := 3) (t := 32) (tv := tv) (w8_len m.z3) fun i hi' => by
    simp only [tv, mkTokVal, fid3_val, catF, pushMadd1, pushMadd2, List.append_assoc]
    rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
      getD_skip_l (m2h_len _ _) (by omega)]
    rw [show 32 + i - 12 - 8 - 12 = i by omega]
    exact getD_slice_head (by rw [w8_len]; exact hi')
  have hp2 := map_tokPush8_eq (f := 2) (t := 33) (tv := tv) (w8_len m.zsqOut) fun i hi' => by
    simp only [tv, mkTokVal, fid2_val, catF, pushMadd1, pushMadd2, List.append_assoc]
    rw [getD_skip_1 (by omega), getD_skip_l (mul2H_len _ _) (by omega),
      getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega)]
    rw [show 33 + i - 1 - 12 - 8 - 12 = i by omega]
    exact getD_slice_head (by rw [w8_len]; exact hi')
  have hm3 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 40) (th := 57) (tv := tv)
    hacc.1 hi
    (fun i hi' => by
      simp only [tv, mkTokVal, fid3_val, catF, pushMadd1, pushMadd2, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega)]
      rw [show 40 + i - 12 - 8 - 12 - 8 = i by omega]
      exact getD_slice_head (by rw [m2h_len]; exact hi'))
    (fun i hi' => by
      simp only [tv, mkTokVal, fid2_val, catF, pushMadd1, pushMadd2, List.append_assoc]
      rw [getD_skip_1 (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega)]
      rw [show 57 + i - 1 - 12 - 8 - 12 - 8 - 8 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi'))
  have hm4 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 60) (th := 85) (tv := tv)
    hj hacc.2.1
    (fun i _ => by
      simp only [tv, mkTokVal, fid3_val, catF, pushMadd1, pushMadd2, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega)]
      simp [show 60 + i - 12 - 8 - 12 - 8 - 12 - 8 = i by omega])
    (fun i hi' => by
      simp only [tv, mkTokVal, fid2_val, catF, pushMadd1, pushMadd2, List.append_assoc]
      rw [getD_skip_1 (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega)]
      rw [show 85 + i - 1 - 12 - 8 - 12 - 8 - 8 - 8 - 12 - 8 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi'))
  simp only [List.map_append, stripPureOps_append,
    stripPureOps_nil,
    stripPureOps_cons_pure, stripPureOps_m2h_nat, stripPureOps_pop8 _ _ _ _ (w8_len _),
    stripPureOps_feSqrC2, stripPureOps_evWait, stripPureOps_push8 _ _ _ _ (w8_len _),
    stripPureOps_evAdvWaitA]
  rw [hm1, hm2, hp3, hp2, hm3, hm4]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_nil, List.append_assoc, heC0, heC1, hnb2]

theorem stripPureOps_c2DblN4 (b : Fin 3) (pA pT : Nat)
    (s0 s1 s2 s3 : Ecdh4DblStep) :
    stripPureOps (c2DblNTrace b pA pT [s0, s1, s2, s3]) =
      mul2HelperIoOps 3 2 (fe8OfNat pA) (fe8OfNat pT) ++
      (BioIoOp.evWait (1#32 <<< (evA (nextBank3 b)).val) ::
        (stripPureOps (c2DblIterTrace (nextBank3 b) s0 false) ++
        (stripPureOps (c2DblIterTrace (next2Bank3 b) s1 false) ++
        (stripPureOps (c2DblIterTrace b s2 false) ++
        stripPureOps (c2DblIterTrace (nextBank3 b) s3 true))))) := by
  have h1 : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have h2 : nextBank3 (next2Bank3 b) = b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hloop : c2DblLoopTrace (nextBank3 b) [s0, s1, s2, s3] =
      c2DblIterTrace (nextBank3 b) s0 false ++
      (c2DblIterTrace (next2Bank3 b) s1 false ++
      (c2DblIterTrace b s2 false ++
      c2DblIterTrace (nextBank3 b) s3 true)) := by
    change c2DblIterTrace (nextBank3 b) s0 false ++
      (c2DblIterTrace (nextBank3 (nextBank3 b)) s1 false ++
      (c2DblIterTrace (nextBank3 (nextBank3 (nextBank3 b))) s2 false ++
      c2DblIterTrace (nextBank3 (nextBank3 (nextBank3 (nextBank3 b)))) s3 true)) = _
    rw [h1, h2]
  unfold c2DblNTrace
  rw [hloop]
  simp only [stripPureOps_append,
    stripPureOps_nil, stripPureOps_cons_pure, stripPureOps_m2h_nat, stripPureOps_evAdvWaitA,
    List.nil_append, List.cons_append, List.append_nil, List.append_assoc]

theorem stripPureOps_c2WinBody (b : Fin 3) (acc : Ecdh4Acc) (d4 : Ecdh4Dbl4)
    (m : Ecdh4Madd)
    (hd0 : d4.s0.yIn < 2 ^ 256 ∧ d4.s0.zIn < 2 ^ 256 ∧
           d4.s0.aPreA < 2 ^ 256 ∧ d4.s0.aPreT < 2 ^ 256)
    (hd1 : d4.s1.yIn < 2 ^ 256 ∧ d4.s1.zIn < 2 ^ 256 ∧
           d4.s1.aPreA < 2 ^ 256 ∧ d4.s1.aPreT < 2 ^ 256)
    (hd2 : d4.s2.yIn < 2 ^ 256 ∧ d4.s2.zIn < 2 ^ 256 ∧
           d4.s2.aPreA < 2 ^ 256 ∧ d4.s2.aPreT < 2 ^ 256)
    (hd3 : d4.s3.yIn < 2 ^ 256 ∧ d4.s3.zIn < 2 ^ 256 ∧
           d4.s3.aPreA < 2 ^ 256 ∧ d4.s3.aPreT < 2 ^ 256)
    (hm : AccLt m.accIn ∧ m.h2 < 2 ^ 256 ∧ m.iVal < 2 ^ 256 ∧ m.jVal < 2 ^ 256)
    (isLast : Bool) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c2WinTrace b acc d4 m isLast) =
      ((blkDblPreScan b).ops 2).map
        (·.toBioIoOp (mkTokVal (pushDblPre acc true d4.mag d4.sgn d4.zeroQ d4.a0))) ++
      chainIoOps (ecdh4WinBodyEntries (nextBank3 b) d4 m) 2 ++
      [BioIoOp.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  let b1 := nextBank3 b
  let b2 := next2Bank3 b
  have hnb1 : nextBank3 b1 = b2 := by rcases fin3_cases b with rfl | rfl | rfl <;> decide
  have hnb2 : next2Bank3 b1 = b := by rcases fin3_cases b with rfl | rfl | rfl <;> decide
  have hnb3 : nextBank3 b2 = b := by rcases fin3_cases b with rfl | rfl | rfl <;> decide
  have hnb4 : next2Bank3 b2 = b1 := by rcases fin3_cases b with rfl | rfl | rfl <;> decide
  have hpre : (blkDblPreScan b).ops 2 = [.evWait (evA b)] ++ tokMul2Helper 3 2 0 8 :=
    c2_ops_dblPreScan b
  have hcp := calcAPre_lt acc.x acc.zsq
  have hmPre := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 8)
    (tv := mkTokVal (pushDblPre acc true d4.mag d4.sgn d4.zeroQ d4.a0)) hcp.1 hcp.2
    (fun i _ => by simp [mkTokVal, fid3_val, pushDblPre])
    (fun i _ => by
      simp only [mkTokVal, fid2_val, pushDblPre]
      exact getD_slice_end (w8_len acc.x))
  have hs0 := stripPureOps_c2DblIter b1 d4.s0 false hd0.1 hd0.2.1 hd0.2.2.1 hd0.2.2.2
  have hs1 := stripPureOps_c2DblIter b2 d4.s1 false hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2
  have hs2 := stripPureOps_c2DblIter b d4.s2 false hd2.1 hd2.2.1 hd2.2.2.1 hd2.2.2.2
  have hs3 := stripPureOps_c2DblIter b1 d4.s3 true hd3.1 hd3.2.1 hd3.2.2.1 hd3.2.2.2
  have hmd := stripPureOps_c2Madd b2 m hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rw [hnb1] at hs0 hs3
  rw [hnb3] at hs1
  rw [hnb4] at hmd
  simp only [Bool.false_eq_true, ↓reduceIte] at hs0 hs1 hs2
  simp only [↓reduceIte] at hs3
  have htailPure : stripPureOps (if isLast then []
      else [(0x0072#32, none, .pure), (0x0074#32, some (true, 0x0fc4#32, 4), .pure),
        (0x0076#32, none, .pure)]) = [] := by
    cases isLast <;> rfl
  have htr : stripPureOps (c2WinTrace b acc d4 m isLast) =
      mul2HelperIoOps 3 2 (fe8OfNat (calcAPre acc.x acc.zsq).1)
        (fe8OfNat (calcAPre acc.x acc.zsq).2) ++
      (BioIoOp.evWait (1#32 <<< (evA b1).val) ::
        (stripPureOps (c2DblIterTrace b1 d4.s0 false) ++
        (stripPureOps (c2DblIterTrace b2 d4.s1 false) ++
        (stripPureOps (c2DblIterTrace b d4.s2 false) ++
        (stripPureOps (c2DblIterTrace b1 d4.s3 true) ++
        stripPureOps (c2MaddTrace b2 m)))))) := by
    unfold c2WinTrace
    have hsplit6 : ∀ (a c d e f g : List CoreStepSpec),
        stripPureOps (catT [a, c, d, e, f, g]) =
        stripPureOps a ++ (stripPureOps c ++ (stripPureOps d ++
        (stripPureOps e ++ (stripPureOps f ++ stripPureOps g)))) := by
      intros; simp only [catT, stripPureOps_append]
    rw [hsplit6, htailPure, stripPureOps_c2DblN4]
    simp only [stripPureOps_cons_pure, stripPureOps_nil, List.nil_append, List.append_nil,
      List.cons_append, List.append_assoc]
    rfl
  have hchain := strip_chain_cons hs0 (strip_chain_cons hs1 (strip_chain_cons hs2
    (strip_chain_cons hs3 hmd)))
  rw [htr, hpre]
  simp only [List.map_append, hmPre]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp]
  rw [hchain]
  have hwinE : chainIoOps (ecdh4WinBodyEntries b1 d4 m) 2 =
      ((blkDblIterMid b1).ops 2).map (·.toBioIoOp (mkTokVal (pushDblIter d4.s0 false))) ++
      (((blkDblIterMid b2).ops 2).map (·.toBioIoOp (mkTokVal (pushDblIter d4.s1 false))) ++
      (((blkDblIterMid b).ops 2).map (·.toBioIoOp (mkTokVal (pushDblIter d4.s2 false))) ++
      (((blkDblIterLast b1).ops 2).map (·.toBioIoOp (mkTokVal (pushDblIter d4.s3 true))) ++
      ((blkMadd12 b2).ops 2).map
        (·.toBioIoOp (mkTokVal (catF (pushMadd1 m) (pushMadd2 m))))))) := by
    unfold ecdh4WinBodyEntries
    rw [hnb1, hnb2]
    simp only [chainIoOps_cons, chainIoOps_nil, List.append_nil]
  change BioIoOp.evWait (1#32 <<< (evA b).val) ::
      (mul2HelperIoOps 3 2 (fe8OfNat (calcAPre acc.x acc.zsq).1)
        (fe8OfNat (calcAPre acc.x acc.zsq).2) ++ _) =
    ([BioIoOp.evWait (1#32 <<< (evA b).val)] ++
      mul2HelperIoOps 3 2 (fe8OfNat (calcAPre acc.x acc.zsq).1)
        (fe8OfNat (calcAPre acc.x acc.zsq).2)) ++
      chainIoOps (ecdh4WinBodyEntries b1 d4 m) 2 ++
      [BioIoOp.evWait (1#32 <<< (evA b1).val)]
  rw [hwinE]
  have hAssoc7 : ∀ {α : Type} (x y : α) (a b c d e f : List α),
      x :: (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ [y])))))) =
      ([x] ++ a) ++ (b ++ (c ++ (d ++ (e ++ f)))) ++ [y] := by
    intros; simp only [List.cons_append, List.nil_append, List.append_assoc]
  exact hAssoc7 _ _ _ _ _ _ _ _

theorem mkDbl4_step_bounds (k win : Nat) (tblX tblY : Nat → Nat) (acc : Ecdh4Acc)
    (hacc : AccLt acc) :
    let d4 := mkDbl4 k win tblX tblY acc
    (d4.s0.yIn < 2 ^ 256 ∧ d4.s0.zIn < 2 ^ 256 ∧ d4.s0.aPreA < 2 ^ 256 ∧ d4.s0.aPreT < 2 ^ 256) ∧
    (d4.s1.yIn < 2 ^ 256 ∧ d4.s1.zIn < 2 ^ 256 ∧ d4.s1.aPreA < 2 ^ 256 ∧ d4.s1.aPreT < 2 ^ 256) ∧
    (d4.s2.yIn < 2 ^ 256 ∧ d4.s2.zIn < 2 ^ 256 ∧ d4.s2.aPreA < 2 ^ 256 ∧ d4.s2.aPreT < 2 ^ 256) ∧
    (d4.s3.yIn < 2 ^ 256 ∧ d4.s3.zIn < 2 ^ 256 ∧ d4.s3.aPreA < 2 ^ 256 ∧
      d4.s3.aPreT < 2 ^ 256) := by
  have hs : ∀ (a : Ecdh4Acc) (ai : Nat) (dn : Bool), AccLt a → ai < 2 ^ 256 →
      let s := mkDblStep a ai dn
      (s.yIn < 2 ^ 256 ∧ s.zIn < 2 ^ 256 ∧ s.aPreA < 2 ^ 256 ∧ s.aPreT < 2 ^ 256) ∧
      AccLt (dblStepAcc s) ∧ s.aNext < 2 ^ 256 := fun a ai dn ha hai => by
    have h := mkDblStep_lt a ai dn ha hai
    exact ⟨⟨h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  dsimp only [mkDbl4]
  have h0 := hs acc (ecdh4Mul (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2) true hacc
    (ecdh4Mul_lt _ _)
  have h1 := hs _ _ true h0.2.1 h0.2.2
  have h2 := hs _ _ true h1.2.1 h1.2.2
  have h3 := hs _ _ false h2.2.1 h2.2.2
  exact ⟨h0.1, h1.1, h2.1, h3.1⟩

theorem mkMadd_c2_bounds (acc : Ecdh4Acc) (qx qy : Nat) (zq : Bool) (hacc : AccLt acc) :
    let m := mkMadd acc qx qy zq
    AccLt m.accIn ∧ m.h2 < 2 ^ 256 ∧ m.iVal < 2 ^ 256 ∧ m.jVal < 2 ^ 256 := by
  dsimp only [mkMadd]
  exact ⟨hacc, ecdh4Dbl_lt _, ecdh4Sqr_lt _, ecdh4Mul_lt _ _⟩

theorem c2WinLoopTrace_succ (k : Nat) (tblX tblY : Nat → Nat) (rem : Nat) (b : Fin 3) :
    c2WinLoopTrace k tblX tblY (rem + 1) b =
      let d := 63 - rem
      let prev := ecdh4MainAcc k tblX tblY d
      let d4 := mkDbl4 k (63 - d) tblX tblY prev
      let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
      c2WinTrace b prev d4 m (rem == 0) ++ c2WinLoopTrace k tblX tblY rem (nextBank3 b) := rfl

theorem stripPureOps_c2WinRest (k : Nat) (tblX tblY : Nat → Nat)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256) :
    ∀ (rem : Nat) (b : Fin 3),
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c2WinLoopTrace k tblX tblY rem b) =
      chainIoOps (ecdh4WinRestEntries k tblX tblY rem b) 2 ++
      [BioIoOp.evWait (1#32 <<< (evA ⟨(b.val + rem) % 3, Nat.mod_lt _ (by decide)⟩).val)]
  | 0, b => by
    have hb : (⟨(b.val + 0) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = b := by
      rcases fin3_cases b with rfl | rfl | rfl <;> rfl
    simp only [c2WinLoopTrace, ecdh4WinRestEntries, chainIoOps, stripPureOps_nil, List.map_nil,
      List.flatten_nil, List.nil_append, hb]
  | rem + 1, b => by
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    have hprev := ecdh4MainAcc_lt k tblX tblY htX htY d
    have hds := mkDbl4_step_bounds k (63 - d) tblX tblY prev hprev
    have hd4lt := mkDbl4_lt k (63 - d) tblX tblY prev htX htY
    have hm := mkMadd_c2_bounds d4.accOut d4.qx d4.qy d4.zeroQ hd4lt.2.2.2
    have hbody := stripPureOps_c2WinBody b prev d4 m hds.1 hds.2.1 hds.2.2.1 hds.2.2.2 hm (rem == 0)
    have hrec := stripPureOps_c2WinRest k tblX tblY htX htY rem (nextBank3 b)
    have hfin : (⟨((nextBank3 b).val + rem) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨(b.val + (rem + 1)) % 3, Nat.mod_lt _ (by decide)⟩ := by
      ext; rcases fin3_cases b with rfl | rfl | rfl <;> simp [nextBank3] <;> omega
    rw [hfin] at hrec
    dsimp only [c2WinLoopTrace, ecdh4WinRestEntries]
    rw [stripPureOps_append, ← List.cons_append, hbody, List.append_assoc, List.append_assoc]
    rw [show [BioIoOp.evWait (1#32 <<< (evA (nextBank3 b)).val)] ++
        stripPureOps (c2WinLoopTrace k tblX tblY rem (nextBank3 b)) =
        BioIoOp.evWait (1#32 <<< (evA (nextBank3 b)).val) ::
          stripPureOps (c2WinLoopTrace k tblX tblY rem (nextBank3 b)) from rfl, hrec]
    simp only [chainIoOps_cons, chainIoOps_append, List.append_assoc]
    rfl

theorem c2_strip_blk1 (inp : P256Ecdh4Input) (M : Ecdh4Model)
    (hpyL : inp.2.2.length = 8) (hpyLt : ecdh4WordsVal inp.2.2 < 2 ^ 256)
    (hz0 : let zs := zadduStepAt M.st1 M.st2 0
      zs.zIn < 2 ^ 256 ∧ zs.h2 < 2 ^ 256 ∧ zs.aIn < 2 ^ 256 ∧
      zs.cVal < 2 ^ 256 ∧ zs.qyIn < 2 ^ 256 ∧ zs.dVal < 2 ^ 256) :
    let px := ecdh4WordsVal inp.2.1
    let py := ecdh4WordsVal inp.2.2
    stripPureOps (catT
      [[(0x0000#32, none, .pure), (0x0004#32, none, .pure),
        (0x0006#32, some (true, 0x0fc0#32, 4), .pure),
        (0x0008#32, none, .pure), (0x000a#32, none, .pure),
        (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
       mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 py 4) (limb32 py 5) (limb32 py 6) (limb32 py 7)
         (w8OfNat ecdh4R2),
       [(0x0012#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
       [(0x0014#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
       [(0x0016#32, none, .pure), (0x0018#32, some (true, 0x0fc4#32, 4), .pure)],
       c2ZadduIterTrace 2 (zadduStepAt M.st1 M.st2 0)]) =
      (blkStage12Z0.ops 2).map (·.toBioIoOp (mkTokVal fun f =>
        (match f.val with | 0 => inp.1 | 1 => inp.2.1 | 2 => inp.2.2 | _ => []) ++
        catF (catF (pushStage1 px py M.st1) (pushStage2 M.st1 M.st2))
          (pushZaddu (zadduStepAt M.st1 M.st2 0)) f)) ++
      [BioIoOp.evWait (1#32 <<< (evA 0).val)] := by
  intro px py
  let z0 := zadduStepAt M.st1 M.st2 0
  let tv := mkTokVal fun f =>
    (match f.val with | 0 => inp.1 | 1 => inp.2.1 | 2 => inp.2.2 | _ => []) ++
    catF (catF (pushStage1 px py M.st1) (pushStage2 M.st1 M.st2)) (pushZaddu z0) f
  have htv3 : ∀ t, tv 3 t =
      (m2hWords py ecdh4R2 ++ (w8OfNat M.st1.y2M ++ (w8OfNat M.st2.y1p ++
       (m2hWords z0.zIn z0.h2 ++ (m2hWords z0.aIn z0.cVal ++
        (w8OfNat z0.w2 ++ (m2hWords z0.qyIn z0.dVal ++ w8OfNat z0.qyNew))))))).getD t 0#32 := by
    intro t
    have hA : ∀ {α : Type} (a b c d e f g h : List α),
        [] ++ (((a ++ b) ++ c) ++ (d ++ e ++ f ++ g ++ h)) =
        a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ h)))))) := by
      intros; simp only [List.nil_append, List.append_assoc]
    change ([] ++ (((m2hWords py ecdh4R2 ++ w8OfNat M.st1.y2M) ++ w8OfNat M.st2.y1p) ++
      (m2hWords z0.zIn z0.h2 ++ m2hWords z0.aIn z0.cVal ++ w8OfNat z0.w2 ++
       m2hWords z0.qyIn z0.dVal ++ w8OfNat z0.qyNew))).getD t 0#32 = _
    rw [hA]
  have htv2 : ∀ t, tv 2 t =
      (inp.2.2 ++ (w8OfNat py ++ (mul2HWords py ecdh4R2 ++ (w8OfNat M.st2.dVal ++
       (w8OfNat z0.h2 ++ (w8OfNat z0.aIn ++ (mul2HWords z0.zIn z0.h2 ++
        (w8OfNat z0.cVal ++ (mul2HWords z0.aIn z0.cVal ++ (w8OfNat z0.dVal ++
         (w8OfNat z0.qyIn ++ (mul2HWords z0.qyIn z0.dVal ++ w8OfNat z0.tVal)))))))))))).getD
        t 0#32 := by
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
  have hm0 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 16) (tv := tv)
    hpyLt ecdh4R2_lt
    (fun i hi => by
      rw [htv3, Nat.zero_add]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv2, getD_skip_l hpyL (by omega), getD_skip_l (w8_len _) (by omega),
        show 16 + i - 8 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hm1 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 28) (th := 52) (tv := tv)
    hz0.1 hz0.2.1
    (fun i hi => by
      rw [htv3, getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), show 28 + i - 12 - 8 - 8 = i by omega]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv2, getD_skip_l hpyL (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        show 52 + i - 8 - 8 - 12 - 8 - 8 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hm2 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 40) (th := 72) (tv := tv)
    hz0.2.2.1 hz0.2.2.2.1
    (fun i hi => by
      rw [htv3, getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
        show 40 + i - 12 - 8 - 8 - 12 = i by omega]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv2, getD_skip_l hpyL (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        show 72 + i - 8 - 8 - 12 - 8 - 8 - 8 - 12 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hm3 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 60) (th := 100) (tv := tv)
    hz0.2.2.2.2.1 hz0.2.2.2.2.2
    (fun i hi => by
      rw [htv3, getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        show 60 + i - 12 - 8 - 8 - 12 - 12 - 8 = i by omega]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv2, getD_skip_l hpyL (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega),
        show 100 + i - 8 - 8 - 12 - 8 - 8 - 8 - 12 - 8 - 12 - 8 - 8 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hpre1 : stripPureOps (catT
      [[(0x0000#32, none, .pure), (0x0004#32, none, .pure),
        (0x0006#32, some (true, 0x0fc0#32, 4), .pure),
        (0x0008#32, none, .pure), (0x000a#32, none, .pure),
        (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
       mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 py 4) (limb32 py 5) (limb32 py 6) (limb32 py 7)
         (w8OfNat ecdh4R2),
       [(0x0012#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
       [(0x0014#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
       [(0x0016#32, none, .pure), (0x0018#32, some (true, 0x0fc4#32, 4), .pure)],
       c2ZadduIterTrace 2 z0]) =
      BioIoOp.evWait 1#32 :: (mul2HelperIoOps 3 2 (fe8OfNat py) (fe8OfNat ecdh4R2) ++
      (BioIoOp.evWait (1#32 <<< (evA 1).val) :: (BioIoOp.evWait (1#32 <<< (evA 2).val) ::
        stripPureOps (c2ZadduIterTrace 2 z0)))) := by
    have hcat8 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 : List CoreStepSpec),
        stripPureOps (catT [a1, a2, a3, a4, a5, a6, a7, a8]) =
        stripPureOps a1 ++ (stripPureOps a2 ++ (stripPureOps a3 ++ (stripPureOps a4 ++
        (stripPureOps a5 ++ (stripPureOps a6 ++ (stripPureOps a7 ++ stripPureOps a8)))))) := by
      intros; simp only [catT, stripPureOps_append]
    rw [hcat8, stripPureOps_m2h_nat, strip_evAdv0, strip_evAdv7]
    generalize mul2HelperIoOps 3 2 (fe8OfNat py) (fe8OfNat ecdh4R2) = M0
    generalize stripPureOps (c2ZadduIterTrace 2 z0) = Lz0
    simp only [stripPureOps_cons_pure, stripPureOps_cons_evWait, stripPureOps_nil,
      List.nil_append, List.cons_append]
  have hzad := stripPureOps_c2Zaddu 2 z0 hz0.1 hz0.2.1 hz0.2.2.1 hz0.2.2.2.1 hz0.2.2.2.2.1
    hz0.2.2.2.2.2
  rw [c2_ops_zaddu 2] at hzad
  have hzad0 : BioIoOp.evWait (1#32 <<< (evA 2).val) :: stripPureOps (c2ZadduIterTrace 2 z0) =
      BioIoOp.evWait (1#32 <<< (evA 2).val) ::
        (mul2HelperIoOps 3 2 (fe8OfNat z0.zIn) (fe8OfNat z0.h2) ++
        (BioIoOp.evWait (1#32 <<< (evB 2).val) ::
          (mul2HelperIoOps 3 2 (fe8OfNat z0.aIn) (fe8OfNat z0.cVal) ++
          (BioIoOp.evWait (1#32 <<< (evY4 2).val) ::
            (mul2HelperIoOps 3 2 (fe8OfNat z0.qyIn) (fe8OfNat z0.dVal) ++
            [BioIoOp.evWait (1#32 <<< (evA 0).val)]))))) := by
    have hz1 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 16)
      (tv := mkTokVal (pushZaddu z0)) hz0.1 hz0.2.1
      (fun i hi => by
        simp only [mkTokVal, fid3_val, pushZaddu, Nat.zero_add, List.append_assoc]
        exact getD_slice_head (by rw [m2h_len]; exact hi))
      (fun i hi => by
        simp only [mkTokVal, fid2_val, pushZaddu, List.append_assoc]
        rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
          show 16 + i - 8 - 8 = i by omega]
        exact getD_slice_head (by rw [mul2H_len]; exact hi))
    have hz2 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 12) (th := 36)
      (tv := mkTokVal (pushZaddu z0)) hz0.2.2.1 hz0.2.2.2.1
      (fun i hi => by
        simp only [mkTokVal, fid3_val, pushZaddu, List.append_assoc]
        rw [getD_skip_l (m2h_len _ _) (by omega), show 12 + i - 12 = i by omega]
        exact getD_slice_head (by rw [m2h_len]; exact hi))
      (fun i hi => by
        simp only [mkTokVal, fid2_val, pushZaddu, List.append_assoc]
        rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
          getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
          show 36 + i - 8 - 8 - 12 - 8 = i by omega]
        exact getD_slice_head (by rw [mul2H_len]; exact hi))
    have hz3 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 32) (th := 64)
      (tv := mkTokVal (pushZaddu z0)) hz0.2.2.2.2.1 hz0.2.2.2.2.2
      (fun i hi => by
        simp only [mkTokVal, fid3_val, pushZaddu, List.append_assoc]
        rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
          getD_skip_l (w8_len _) (by omega), show 32 + i - 12 - 12 - 8 = i by omega]
        exact getD_slice_head (by rw [m2h_len]; exact hi))
      (fun i hi => by
        simp only [mkTokVal, fid2_val, pushZaddu, List.append_assoc]
        rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
          getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
          getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
          getD_skip_l (w8_len _) (by omega),
          show 64 + i - 8 - 8 - 12 - 8 - 12 - 8 - 8 = i by omega]
        exact getD_slice_head (by rw [mul2H_len]; exact hi))
    rw [hzad]
    have hmap5 : ∀ (a b c d e f : List BlockOp) (fn : BlockOp → BioIoOp),
        (a ++ b ++ c ++ d ++ e ++ f).map fn =
        a.map fn ++ b.map fn ++ c.map fn ++ d.map fn ++ e.map fn ++ f.map fn := by
      intros; simp only [List.map_append]
    rw [hmap5, hz1, hz2, hz3]
    have hnb2 : nextBank3 2 = 0 := rfl
    rw [hnb2]
    generalize mul2HelperIoOps 3 2 (fe8OfNat z0.zIn) (fe8OfNat z0.h2) = M1
    generalize mul2HelperIoOps 3 2 (fe8OfNat z0.aIn) (fe8OfNat z0.cVal) = M2
    generalize mul2HelperIoOps 3 2 (fe8OfNat z0.qyIn) (fe8OfNat z0.dVal) = M3
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
      List.append_assoc]
  rw [hpre1, hzad0, c2_ops_stage12Z0]
  have hmap8 : ∀ (a b c d e f g h : List BlockOp) (fn : BlockOp → BioIoOp),
      (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).map fn =
      a.map fn ++ b.map fn ++ c.map fn ++ d.map fn ++ e.map fn ++ f.map fn ++ g.map fn ++
        h.map fn := by
    intros; simp only [List.map_append]
  rw [hmap8, hm0, hm1, hm2, hm3]
  have h0 : (1#32 <<< evInitBit.val : BitVec 32) = 1#32 := by decide
  generalize mul2HelperIoOps 3 2 (fe8OfNat py) (fe8OfNat ecdh4R2) = M0
  generalize mul2HelperIoOps 3 2 (fe8OfNat z0.zIn) (fe8OfNat z0.h2) = M1
  generalize mul2HelperIoOps 3 2 (fe8OfNat z0.aIn) (fe8OfNat z0.cVal) = M2
  generalize mul2HelperIoOps 3 2 (fe8OfNat z0.qyIn) (fe8OfNat z0.dVal) = M3
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc, h0]


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
