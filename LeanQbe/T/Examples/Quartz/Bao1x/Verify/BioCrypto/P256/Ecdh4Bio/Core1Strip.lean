/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1Parts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1OpsCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Strip

/-!
# Core 1 Stripped IO-Op Match (`Ecdh4Bio.Core1Strip`)

Proves `core1_stripPureOps`: for every valid NIST P-256 ECDH input `inp`,
`stripPureOps (core1FullTrace inp) = chainIoOps (ecdh4Chain inp) 1`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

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

private theorem c1_strip_m2h (a b : Nat) :
    stripPureOps (mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 a 4) (limb32 a 5) (limb32 a 6)
      (limb32 a 7) (w8OfNat b)) =
    mul2HelperIoOps 0 1 (fe8OfNat a) (fe8OfNat b) := by
  have h := stripPureOps_mul2Helper 0x0b9c 0 1 c1Sp (fe8OfNat a) (fe8OfNat b)
  rw [fe8OfNat_toList] at h
  exact h

private theorem c1_strip_evAdv0 : stripPureOps (evAdvWaitATrace 0x03e8 c1ShAddr 0) =
    [.evWait (1#32 <<< (evA 1).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_evAdvWaitA 0x03e8 c1ShAddr 0

private theorem c1_strip_evAdv7 : stripPureOps (evAdvWaitATrace 0x03e8 c1ShAddr 7) =
    [.evWait (1#32 <<< (evA 2).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_evAdvWaitA 0x03e8 c1ShAddr 1

private theorem c1_strip_evAdv14 : stripPureOps (evAdvWaitATrace 0x03e8 c1ShAddr 14) =
    [.evWait (1#32 <<< (evA 0).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_evAdvWaitA 0x03e8 c1ShAddr 2

private theorem c1_strip_syncAll0 : stripPureOps (syncAllC1Trace c1Sp 0) =
    [.evWait (1#32 <<< (evM2 0).val), .evSet (1#24 <<< (evD 0).val),
     .evWait (1#32 <<< (evA 1).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_syncAllC1 c1Sp 0

private theorem c1_strip_syncAll7 : stripPureOps (syncAllC1Trace c1Sp 7) =
    [.evWait (1#32 <<< (evM2 1).val), .evSet (1#24 <<< (evD 1).val),
     .evWait (1#32 <<< (evA 2).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_syncAllC1 c1Sp 1

private theorem c1_strip_syncAll14 : stripPureOps (syncAllC1Trace c1Sp 14) =
    [.evWait (1#32 <<< (evM2 2).val), .evSet (1#24 <<< (evD 2).val),
     .evWait (1#32 <<< (evA 0).val)] := by
  simpa [bankSh, nextBank3] using stripPureOps_syncAllC1 c1Sp 2

private theorem c1_evB_eq (b : Fin 3) : (4#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evB b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c1_evC_eq (b : Fin 3) : (8#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evC b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c1_evX_eq (b : Fin 3) : (16#32 : BitVec 32) <<< bankSh b =
    1#32 <<< (evX b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c1_evY4_eq (b : Fin 3) :
    (32#24 : BitVec 24) <<< bankSh b = 1#24 <<< (evY4 b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c1_evP2_eq (b : Fin 3) :
    (32#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evP2 b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c1_evM2_eq (b : Fin 3) :
    (64#32 : BitVec 32) <<< bankSh b = 1#32 <<< (evM2 b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c1_evD_eq (b : Fin 3) :
    (128#24 : BitVec 24) <<< bankSh b = 1#24 <<< (evD b).val := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide

private theorem c1_strip_tblScan : ∀ n, stripPureOps (c1TblScanLoopTrace n) = []
  | 0 => rfl
  | rem + 1 => by
    unfold c1TblScanLoopTrace
    simp only [stripPureOps_append, stripPureOps_cmov8, stripPureOps_cons_pure, stripPureOps_nil,
      c1_strip_tblScan rem, List.append_nil]

private theorem c1_strip_win64Loop : ∀ n, stripPureOps (c1Win64LoopTrace n) = []
  | 0 => rfl
  | rem + 1 => by
    unfold c1Win64LoopTrace
    simp only [stripPureOps_append, stripPureOps_cons_pure, stripPureOps_nil,
      c1_strip_win64Loop rem, List.append_nil]

private theorem c1_strip_sgBatches (sg : Ecdh4SgRun) (p2 p3 : List (BitVec 32))
    (tv : FifoId → Nat → BitVec 32)
    (h2 : ∀ t < 40, tv 2 t = (pushSafeGcd sg 2 ++ p2).getD t 0#32)
    (h3 : ∀ t < 78, tv 3 t = (pushSafeGcd sg 3 ++ p3).getD t 0#32) :
    ∀ rem b, b + rem = 19 →
    stripPureOps (c1SgLoopTrace sg b (rem + 1)) =
      (tokC1SgBatches rem (4 * b) (2 * b + 1)).map (·.toBioIoOp tv) ++
      [.fifoPop 3 (sg.batches 19).u, .fifoPop 3 (sg.batches 19).v] := by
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
        | succ m => simpa [Nat.mul_succ, Nat.add_assoc] using ih m (Nat.lt_of_succ_lt_succ hj)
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
        | succ m => simpa [Nat.mul_succ, Nat.add_assoc] using ih m (Nat.lt_of_succ_lt_succ hj)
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
    exact ⟨(hget (4 * k) (by omega)).trans hk'.1, (hget (4 * k + 1) (by omega)).trans hk'.2.1,
      (hget (4 * k + 2) (by omega)).trans hk'.2.2.1, (hget (4 * k + 3) (by omega)).trans hk'.2.2.2⟩
  intro rem
  induction rem with
  | zero =>
    intro b hb
    have hb19 : b = 19 := by omega
    subst hb19
    simp [c1SgLoopTrace, c1SgBatchTrace, tokC1SgBatches, stripPureOps, isIoStep]
  | succ r ih =>
    intro b hb
    have hb19 : b < 19 := by omega
    have hbStep : stripPureOps (c1SgBatchTrace sg b false) =
        [.fifoPop 3 (sg.batches b).u, .fifoPop 3 (sg.batches b).v,
         .fifoPop 3 (sg.batches b).q, .fifoPop 3 (sg.batches b).r,
         .fifoPush 2 (sg.batches b).f0Out, .fifoPush 2 (sg.batches b).g0Out] := by
      unfold c1SgBatchTrace
      by_cases hlt : b < 12 <;>
        simp only [hlt, ↓reduceIte, Bool.false_eq_true,
          stripPureOps_flatten_cons, stripPureOps_flatten_nil,
          stripPureOps_sgLimb0C1, stripPureOps_sgUpdateFgC1, stripPureOps_copyW,
          stripPureOps_cons_pure, stripPureOps_cons_pop, stripPureOps_cons_push, stripPureOps_nil,
          List.nil_append, List.cons_append]
    have h2b := h2at b hb19
    have h3b := h3at b hb19
    simp only [c1SgLoopTrace, stripPureOps_append, hbStep, ih (b + 1) (by omega),
      tokC1SgBatches, List.map_cons, BlockOp.toBioIoOp,
      show 4 * (b + 1) = 4 * b + 4 by omega, show 2 * (b + 1) + 1 = 2 * b + 1 + 2 by omega,
      show 2 * b + 1 + 1 = 2 * b + 2 by omega,
      h2b.1, h2b.2, h3b.1, h3b.2.1, h3b.2.2.1, h3b.2.2.2, List.cons_append, List.nil_append]

private theorem c1_strip_safeGcd (b : Fin 3) (sg : Ecdh4SgRun)
    (p0 p2 p3 : List (BitVec 32)) (tv : FifoId → Nat → BitVec 32)
    (h0 : ∀ t < 8, tv 0 t = (pushSafeGcd sg 0 ++ p0).getD t 0#32)
    (h2 : ∀ t < 40, tv 2 t = (pushSafeGcd sg 2 ++ p2).getD t 0#32)
    (h3 : ∀ t < 78, tv 3 t = (pushSafeGcd sg 3 ++ p3).getD t 0#32) :
    BioIoOp.evWait (1#32 <<< (evA b).val) ::
      (stripPureOps (c1SafeGcdTrace sg) ++
        [.evWait (1#32 <<< (evM2 b).val), .evSet (1#24 <<< (evD b).val)]) =
      (tokC1SafeGcd b).map (·.toBioIoOp tv) := by
  have hpop0 := map_tokPop8_eq (f := 0) (t := 0) (tv := tv) (ws := w8OfNat sg.zFr) (w8_len _)
    (fun i hi => by
      rw [Nat.zero_add, h0 i hi]
      exact getD_slice_head (by rw [pushSafeGcd_len_0]; exact hi))
  have hg0 : tv 2 0 = sg.g0Init := by
    have h := h2 0 (by decide)
    change tv 2 0 = ([sg.g0Init] ++ _ ++ _ ++ p2).getD 0 0#32 at h
    simpa using h
  have hfs : tv 2 39 = sg.fSignW := by
    have h := h2 39 (by decide)
    change tv 2 39 = ([sg.g0Init] ++
      ((List.range 19).map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten ++
      [sg.fSignW] ++ p2).getD 39 0#32 at h
    rw [h, List.append_assoc, List.append_assoc, getD_skip_1 (by decide),
      getD_skip_l (sg_f2_flatten_len sg) (by decide)]
    rfl
  have h19u : tv 3 76 = (sg.batches 19).u := by
    have h := h3 76 (by decide)
    change tv 3 76 = (((List.range 19).map fun b => [(sg.batches b).u, (sg.batches b).v,
      (sg.batches b).q, (sg.batches b).r]).flatten ++
      [(sg.batches 19).u, (sg.batches 19).v] ++ p3).getD 76 0#32 at h
    rw [h, List.append_assoc, getD_skip_l (sg_f3_flatten_len sg) (by decide)]
    rfl
  have h19v : tv 3 77 = (sg.batches 19).v := by
    have h := h3 77 (by decide)
    change tv 3 77 = (((List.range 19).map fun b => [(sg.batches b).u, (sg.batches b).v,
      (sg.batches b).q, (sg.batches b).r]).flatten ++
      [(sg.batches 19).u, (sg.batches 19).v] ++ p3).getD 77 0#32 at h
    rw [h, List.append_assoc, getD_skip_l (sg_f3_flatten_len sg) (by decide)]
    rfl
  have hlp := c1_strip_sgBatches sg p2 p3 tv h2 h3 19 0 rfl
  unfold c1SafeGcdTrace tokC1SafeGcd
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    strip_pop8_w8, stripPureOps_sgUpdateFgC1,
    stripPureOps_cons_pure, stripPureOps_cons_push, stripPureOps_nil, hlp, List.map_append]
  rw [hpop0]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
    hg0, hfs, h19u, h19v, List.nil_append, List.cons_append, List.append_assoc]

private theorem c1_strip_zaddu_raw (b : Fin 3) (idx : Nat) (zs : Ecdh4ZadduStep) :
    stripPureOps (c1ZadduIterTrace b idx zs) =
      [.evWait (1#32 <<< (evB b).val)] ++
      mul2HelperIoOps 0 1 (fe8OfNat zs.xIn) (fe8OfNat zs.cVal) ++
      [.evWait (1#32 <<< (evC b).val)] ++
      (w8OfNat zs.rp2).map (.fifoPush 1) ++ (w8OfNat zs.rp).map (.fifoPush 1) ++
      [.evWait (1#32 <<< (evX b).val)] ++
      (w8OfNat zs.qyIn).map (.fifoPush 2) ++
      mul2HelperIoOps 0 1 (fe8OfNat zs.rp) (fe8OfNat zs.dW) ++
      (w8OfNat zs.uVal).map (.fifoPop 0) ++
      [.evWait (1#32 <<< (evM2 b).val)] ++
      (w8OfNat zs.tVal).map (.fifoPop 2) ++ (w8OfNat zs.qyNew).map (.fifoPop 3) ++
      [.evSet (1#24 <<< (evD b).val), .evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  unfold c1ZadduIterTrace
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    stripPureOps_feSub, stripPureOps_feSqrCompact, stripPureOps_feDbl, stripPureOps_copy8,
    stripPureOps_evWait, stripPureOps_evSet, stripPureOps_evAdvWaitA,
    strip_push8_w8, strip_pop8_w8,
    c1_strip_m2h, stripPureOps_cons_pure, stripPureOps_nil,
    c1_evB_eq, c1_evC_eq, c1_evX_eq, c1_evM2_eq, c1_evD_eq,
    List.nil_append, List.cons_append, List.append_assoc]

private theorem c1_strip_zaddu (b : Fin 3) (idx : Nat) (zs : Ecdh4ZadduStep)
    (hx : zs.xIn < 2 ^ 256) (hc : zs.cVal < 2 ^ 256)
    (hrp : zs.rp < 2 ^ 256) (hdw : zs.dW < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c1ZadduIterTrace b idx zs) =
      ((blkZaddu b).ops 1).map (·.toBioIoOp (mkTokVal (pushZaddu zs))) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  let tv := mkTokVal (pushZaddu zs)
  have hm1 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 0) (th := 0) (tv := tv) hx hc
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid0_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid1_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hp1 := map_tokPush8_eq (f := 1) (t := 12) (tv := tv) (w8_len zs.rp2)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, mul2H_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hp2 := map_tokPush8_eq (f := 1) (t := 20) (tv := tv) (w8_len zs.rp)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpq := map_tokPush8_eq (f := 2) (t := 56) (tv := tv) (w8_len zs.qyIn)
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 12) (th := 28) (tv := tv) hrp hdw
    (fun i hi => by
      simp only [tv, mkTokVal, pushZaddu, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, m2h_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [m2h_len]; omega))
    (fun i _ => by
      simp only [tv, mkTokVal, pushZaddu, fid1_val, List.append_assoc]
      rw [getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), show 28 + i - 12 - 8 - 8 = i by omega])
  have hpu := map_tokPop8_eq (f := 0) (t := 24) (tv := tv) (w8_len zs.uVal)
    (fun i _ => by
      simp only [tv, mkTokVal, pushZaddu, fid0_val, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
        show 24 + i - 12 - 12 = i by omega])
  have hpt := map_tokPop8_eq (f := 2) (t := 76) (tv := tv) (w8_len zs.tVal)
    (fun i _ => by
      simp only [tv, mkTokVal, pushZaddu, fid2_val, List.append_assoc]
      rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        show 76 + i - 8 - 8 - 12 - 8 - 12 - 8 - 8 - 12 = i by omega])
  have hpqn := map_tokPop8_eq (f := 3) (t := 44) (tv := tv) (w8_len zs.qyNew)
    (fun i _ => by
      simp only [tv, mkTokVal, pushZaddu, fid3_val, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
        show 44 + i - 12 - 12 - 8 - 12 = i by omega])
  rw [c1_strip_zaddu_raw, c1_ops_zaddu]
  simp only [List.map_append]
  rw [hm1, hp1, hp2, hpq, hm2, hpu, hpt, hpqn]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc]

private theorem c1_strip_bwd_raw (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) :
    stripPureOps (c1BwdIterTrace b idx bs) =
      [.evWait (1#32 <<< (evB b).val)] ++
      mul2HelperIoOps 0 1 (fe8OfNat bs.xIn) (fe8OfNat bs.invZ2) ++
      [.evWait (1#32 <<< (evC b).val), .evSet (1#24 <<< (evY4 b).val),
       .evWait (1#32 <<< (evM2 b).val)] ++
      (w8OfNat bs.invZ3).map (.fifoPop 0) ++ (w8OfNat bs.invZ3).map (.fifoPush 1) ++
      (w8OfNat bs.yIn).map (.fifoPush 1) ++
      mul2HelperIoOps 0 1 (fe8OfNat bs.yIn) (fe8OfNat bs.invZ3) ++
      (w8OfNat bs.yRaw).map (.fifoPop 0) ++
      [.evSet (1#24 <<< (evD b).val), .evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  unfold c1BwdIterTrace
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    stripPureOps_evWait, stripPureOps_evSet, stripPureOps_evAdvWaitA, stripPureOps_feFreeze,
    strip_push8_w8, strip_pop8_w8,
    c1_strip_m2h, stripPureOps_cons_pure, stripPureOps_nil,
    c1_evB_eq, c1_evC_eq, c1_evY4_eq, c1_evM2_eq, c1_evD_eq,
    List.nil_append, List.cons_append, List.append_assoc]

private theorem c1_strip_bwd_gen (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep)
    (h2v : Nat) (isLast : Bool)
    (hx : bs.xIn < 2 ^ 256) (hiz2 : bs.invZ2 < 2 ^ 256)
    (hy : bs.yIn < 2 ^ 256) (hiz3 : bs.invZ3 < 2 ^ 256) :
    let tv := mkTokVal (pushBwd bs h2v isLast)
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c1BwdIterTrace b idx bs) =
      (([BlockOp.evWait (evA b), BlockOp.evWait (evB b)] ++ tokMul2Helper 0 1 0 8 ++
       [BlockOp.evWait (evC b), BlockOp.evSet (evY4 b), BlockOp.evWait (evM2 b)] ++
       tokPop8 0 12 ++ tokPush8 1 20 ++ tokPush8 1 28 ++ tokMul2Helper 0 1 20 36 ++
       tokPop8 0 32 ++ [BlockOp.evSet (evD b)]).map (·.toBioIoOp tv)) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  let tv := mkTokVal (pushBwd bs h2v isLast)
  have hm1 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 0) (th := 8) (tv := tv) hx hiz2
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid0_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hp0 := map_tokPop8_eq (f := 0) (t := 12) (tv := tv) (w8_len bs.invZ3)
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, m2h_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hp1 := map_tokPush8_eq (f := 1) (t := 20) (tv := tv) (w8_len bs.invZ3)
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hp2 := map_tokPush8_eq (f := 1) (t := 28) (tv := tv) (w8_len bs.yIn)
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 20) (th := 36) (tv := tv) hy hiz3
    (fun i hi => by
      simp only [tv, mkTokVal, pushBwd, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, m2h_len, Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [m2h_len]; omega))
    (fun i _ => by
      simp only [tv, mkTokVal, pushBwd, fid1_val, List.append_assoc]
      rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        show 36 + i - 8 - 12 - 8 - 8 = i by omega])
  have hp3 := map_tokPop8_eq (f := 0) (t := 32) (tv := tv) (w8_len bs.yRaw)
    (fun i _ => by
      simp only [tv, mkTokVal, pushBwd, fid0_val, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), show 32 + i - 12 - 8 - 12 = i by omega])
  rw [c1_strip_bwd_raw]
  simp only [List.map_append]
  rw [hm1, hp0, hp1, hp2, hm2, hp3]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
    List.append_assoc]

private theorem c1_strip_bwdMid (b : Fin 3) (idx : Nat) (bs : Ecdh4BwdStep) (h2v : Nat)
    (hx : bs.xIn < 2 ^ 256) (hiz2 : bs.invZ2 < 2 ^ 256)
    (hy : bs.yIn < 2 ^ 256) (hiz3 : bs.invZ3 < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c1BwdIterTrace b idx bs) =
      ((blkBwdMid b).ops 1).map (·.toBioIoOp (mkTokVal (pushBwd bs h2v false))) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  rw [c1_ops_bwdMid]
  exact c1_strip_bwd_gen b idx bs h2v false hx hiz2 hy hiz3

private theorem c1_strip_bwdLast (bs : Ecdh4BwdStep)
    (hx : bs.xIn < 2 ^ 256) (hiz2 : bs.invZ2 < 2 ^ 256)
    (hy : bs.yIn < 2 ^ 256) (hiz3 : bs.invZ3 < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA 0).val) :: stripPureOps (c1BwdIterTrace 0 1 bs) =
      (blkBwdLast.ops 1).map (·.toBioIoOp (mkTokVal (pushBwd bs 0 true))) ++
      [.evWait (1#32 <<< (evA 1).val)] := by
  rw [c1_ops_bwdLast]
  exact c1_strip_bwd_gen 0 1 bs 0 true hx hiz2 hy hiz3

private theorem c1_strip_dblIter (b : Fin 3) (s : Ecdh4DblStep) (isLast : Bool)
    (hd : s.dVal < 2 ^ 256) (hx : s.xIn < 2 ^ 256)
    (ha : s.aIn < 2 ^ 256) (hdx : s.dX < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c1DblIterTrace b s isLast) =
      ((if isLast then blkDblIterLast b else blkDblIterMid b).ops 1).map
        (·.toBioIoOp (mkTokVal (pushDblIter s isLast))) ++
      [.evWait (1#32 <<< (evA (nextBank3 b)).val)] := by
  let tv := mkTokVal (pushDblIter s isLast)
  have hpd2 := map_tokPush8_eq (f := 2) (t := 12) (tv := tv) (w8_len s.dVal)
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid2_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, mul2H_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpd1 := map_tokPush8_eq (f := 1) (t := 8) (tv := tv) (w8_len s.dVal)
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm1 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 0) (th := 16) (tv := tv) hd hx
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid0_val, Nat.zero_add, List.append_assoc]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hpy4 := map_tokPop8_eq (f := 3) (t := 20) (tv := tv) (w8_len s.y4)
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid3_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, m2h_len, Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 12) (th := 28) (tv := tv) ha hdx
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, m2h_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [m2h_len]; omega))
    (fun i hi => by
      simp only [tv, mkTokVal, pushDblIter, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [mul2H_len]; omega))
  have hpp := map_tokPop8_eq (f := 0) (t := 24) (tv := tv) (w8_len s.pVal)
    (fun i _ => by
      simp only [tv, mkTokVal, pushDblIter, fid0_val, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
        show 24 + i - 12 - 12 = i by omega])
  unfold c1DblIterTrace
  cases isLast
  · have hyn := map_tokPush8_eq (f := 2) (t := 48) (tv := tv) (w8_len s.yNew)
      (fun i _ => by
        simp only [tv, mkTokVal, pushDblIter, fid2_val, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc]
        rw [getD_skip_l (mul2H_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
          getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
          getD_skip_l (mul2H_len _ _) (by omega),
          show 48 + i - 12 - 8 - 8 - 8 - 12 = i by omega])
    simp only [Bool.false_eq_true, ↓reduceIte, c1_ops_dblIterMid,
      stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
      stripPureOps_feSqrCompact, stripPureOps_feDbl, stripPureOps_feSub,
      stripPureOps_evWait, stripPureOps_evSet, stripPureOps_evAdvWaitA,
      strip_push8_w8, strip_pop8_w8,
      c1_strip_m2h, stripPureOps_cons_pure, stripPureOps_nil,
      c1_evB_eq, c1_evX_eq, c1_evY4_eq, c1_evM2_eq, c1_evD_eq, List.map_append]
    rw [hpd2, hpd1, hm1, hpy4, hm2, hpp, hyn]
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
      List.append_assoc]
  · simp only [↓reduceIte, c1_ops_dblIterLast,
      stripPureOps_flatten_cons, stripPureOps_flatten_nil,
      stripPureOps_feSqrCompact, stripPureOps_feDbl, stripPureOps_feSub,
      stripPureOps_evWait, stripPureOps_evSet, stripPureOps_evAdvWaitA,
      strip_push8_w8, strip_pop8_w8,
      c1_strip_m2h, stripPureOps_cons_pure, stripPureOps_nil,
      c1_evB_eq, c1_evX_eq, c1_evY4_eq, c1_evM2_eq, c1_evD_eq, List.map_append]
    rw [hpd2, hpd1, hm1, hpy4, hm2, hpp]
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append,
      List.append_assoc]

private theorem c1_strip_madd (b : Fin 3) (m : Ecdh4Madd)
    (hqx : m.qx < 2 ^ 256) (hzsq : m.accIn.zsq < 2 ^ 256)
    (hqy : m.qy < 2 ^ 256) (hz13 : m.z1_3 < 2 ^ 256)
    (hh : m.h < 2 ^ 256) (hiV : m.iVal < 2 ^ 256)
    (hr : m.rVal < 2 ^ 256) (hdv : m.dV < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c1MaddTrace b m) =
      ((blkMadd12 b).ops 1).map (·.toBioIoOp (mkTokVal (catF (pushMadd1 m) (pushMadd2 m)))) ++
      [.evWait (1#32 <<< (evA (next2Bank3 b)).val)] := by
  let tv := mkTokVal (catF (pushMadd1 m) (pushMadd2 m))
  have hzp : mkTokVal (catF (pushMadd1 m) (pushMadd2 m)) 0 0 =
      if m.zeroP then 0xffffffff#32 else 0#32 := by
    simp only [mkTokVal, catF, pushMadd1, fid0_val, List.cons_append, List.getD_cons_zero]
  have hm1 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 1) (th := 9) (tv := tv) hqx hzsq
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
  have hpqy := map_tokPush8_eq (f := 1) (t := 21) (tv := tv) (w8_len m.qy)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 13) (th := 29) (tv := tv) hqy hz13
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
  have hps2 := map_tokPop8_eq (f := 0) (t := 25) (tv := tv) (w8_len m.s2p)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, m2h_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm3 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 33) (th := 41) (tv := tv) hh hiV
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
  have hpr2 := map_tokPush8_eq (f := 1) (t := 53) (tv := tv) (w8_len m.r2)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpr := map_tokPush8_eq (f := 1) (t := 61) (tv := tv) (w8_len m.rVal)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hpy1 := map_tokPush8_eq (f := 1) (t := 69) (tv := tv) (w8_len m.accIn.y)
    (fun i hi => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len, List.length_singleton,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm4 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 45) (th := 77) (tv := tv) hr hdv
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
  have hpp1 := map_tokPop8_eq (f := 0) (t := 57) (tv := tv) (w8_len m.p1)
    (fun i _ => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid0_val, List.append_assoc]
      rw [getD_skip_1 (by omega), getD_skip_l (m2h_len _ _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (m2h_len _ _) (by omega),
        show 57 + i - 1 - 12 - 12 - 8 - 12 - 12 = i by omega])
  have hpp2 := map_tokPop8_eq (f := 2) (t := 97) (tv := tv) (w8_len m.p2)
    (fun i _ => by
      simp only [tv, mkTokVal, catF, pushMadd1, pushMadd2, fid2_val, List.append_assoc]
      rw [getD_skip_1 (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega),
        getD_skip_l (w8_len _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (mul2H_len _ _) (by omega),
        show 97 + i - 1 - 12 - 8 - 12 - 8 - 8 - 8 - 12 - 8 - 8 - 12 = i by omega])
  have hnb : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  unfold c1MaddTrace
  rw [c1_ops_madd12]
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    stripPureOps_copy8, stripPureOps_cmov8, stripPureOps_feSub, stripPureOps_feSqrCompact,
    stripPureOps_feDbl, stripPureOps_evWait, stripPureOps_evSet, stripPureOps_evAdvWaitA,
    strip_push8_w8, strip_pop8_w8,
    c1_strip_m2h, stripPureOps_cons_pure, stripPureOps_cons_pop, stripPureOps_nil,
    c1_evB_eq, c1_evP2_eq, c1_evD_eq, hnb, List.map_append]
  rw [hm1, hpqy, hm2, hps2, hm3, hpr2, hpr, hpy1, hm4, hpp1, hpp2]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, hzp, List.nil_append,
    List.cons_append, List.append_assoc]

private theorem c1_strip_dblN_scan {k win : Nat} {tblX tblY : Nat → Nat}
    (b : Fin 3) (acc : Ecdh4Acc) (d4 : Ecdh4Dbl4)
    (m : Ecdh4Madd) (hacc : AccLt acc) (hd4 : Dbl4Lt d4)
    (hd4Eq : d4 = mkDbl4 k win tblX tblY acc)
    (hmEq : m = mkMadd d4.accOut d4.qx d4.qy d4.zeroQ)
    (isLast : Bool) :
    BioIoOp.evWait (1#32 <<< (evA b).val) :: stripPureOps (c1WinTrace b acc d4 m isLast) =
      ((blkDblPreScan b).ops 1).map
        (·.toBioIoOp (mkTokVal (pushDblPre acc true d4.mag d4.sgn d4.zeroQ d4.a0))) ++
      chainIoOps (ecdh4WinBodyEntries (nextBank3 b) d4 m) 1 ++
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
  have hd0 := c1_strip_dblIter b1 d4.s0 false hs0Lt.1 hs0Lt.2.1 hs0Lt.2.2.1 hs0Lt.2.2.2
  have hd1 := c1_strip_dblIter b2 d4.s1 false hs1Lt.1 hs1Lt.2.1 hs1Lt.2.2.1 hs1Lt.2.2.2
  have hd2 := c1_strip_dblIter b d4.s2 false hs2Lt.1 hs2Lt.2.1 hs2Lt.2.2.1 hs2Lt.2.2.2
  have hd3 := c1_strip_dblIter b1 d4.s3 true hs3Lt.1 hs3Lt.2.1 hs3Lt.2.2.1 hs3Lt.2.2.2
  have hmm := c1_strip_madd b2 m hmLt.1 hmLt.2.1 hmLt.2.2.1 hmLt.2.2.2.1
    hmLt.2.2.2.2.1 hmLt.2.2.2.2.2.1 hmLt.2.2.2.2.2.2.1 hmLt.2.2.2.2.2.2.2
  simp only [Bool.false_eq_true, ↓reduceIte, hnb1, hnb2, hnb2_b2] at hd0 hd1 hd2 hd3 hmm
  have hbody := strip_chain_cons hd0 (strip_chain_cons hd1 (strip_chain_cons hd2
    (strip_chain_cons hd3 hmm)))
  let tvP := mkTokVal (pushDblPre acc true d4.mag d4.sgn d4.zeroQ d4.a0)
  have hpy := map_tokPush8_eq (f := 1) (t := 0) (tv := tvP) (w8_len acc.y)
    (fun i hi => by
      simp only [tvP, mkTokVal, pushDblPre, fid1_val, Nat.zero_add]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hpre : BioIoOp.evWait (1#32 <<< (evA b).val) ::
      stripPureOps (c1WinTrace b acc d4 m isLast) =
      ((blkDblPreScan b).ops 1).map (·.toBioIoOp tvP) ++
      (BioIoOp.evWait (1#32 <<< (evA b1).val) ::
        (stripPureOps (c1DblIterTrace b1 d4.s0 false) ++
         (stripPureOps (c1DblIterTrace b2 d4.s1 false) ++
          (stripPureOps (c1DblIterTrace b d4.s2 false) ++
           (stripPureOps (c1DblIterTrace b1 d4.s3 true) ++
            stripPureOps (c1MaddTrace b2 m)))))) := by
    unfold c1WinTrace c1DblNTrace
    rw [c1_ops_dblPreScan]
    cases isLast
    · simp only [Bool.false_eq_true, ↓reduceIte, c1DblLoopTrace,
        stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
        stripPureOps_zeroW, stripPureOps_feCnegP, stripPureOps_evAdvWaitA,
        strip_push8_w8, c1_strip_tblScan,
        stripPureOps_cons_pure, stripPureOps_cons_pop, stripPureOps_nil,
        hnb1, hnb2, b1, b2, List.map_append]
      rw [hpy]
      simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
        tvP, mkTokVal, pushDblPre, fid0_val, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.nil_append, List.cons_append, List.append_nil, List.append_assoc]
    · simp only [↓reduceIte, c1DblLoopTrace,
        stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
        stripPureOps_zeroW, stripPureOps_feCnegP, stripPureOps_evAdvWaitA,
        strip_push8_w8, c1_strip_tblScan,
        stripPureOps_cons_pure, stripPureOps_cons_pop, stripPureOps_nil,
        hnb1, hnb2, b1, b2, List.map_append]
      rw [hpy]
      simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
        tvP, mkTokVal, pushDblPre, fid0_val, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.nil_append, List.cons_append, List.append_nil, List.append_assoc]
  rw [hpre, hbody]
  unfold ecdh4WinBodyEntries
  have hnb2b1 : next2Bank3 (nextBank3 b) = b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  simp only [chainIoOps_cons, chainIoOps_nil, List.append_nil, List.append_assoc,
    hnb2b1]
  rw [← hnb1]

private def c1Fin3Add (b : Fin 3) (n : Nat) : Fin 3 :=
  ⟨(b.val + n) % 3, Nat.mod_lt _ (by decide)⟩

private theorem c1_strip_winLoop (k : Nat) (tblX tblY : Nat → Nat)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256) :
    ∀ (rem : Nat) (b : Fin 3), rem ≤ 63 →
    BioIoOp.evWait (1#32 <<< (evA b).val) ::
      stripPureOps (c1WinLoopTrace k tblX tblY rem b) =
      chainIoOps (ecdh4WinRestEntries k tblX tblY rem b) 1 ++
      [.evWait (1#32 <<< (evA (c1Fin3Add b rem)).val)]
  | 0, b, _ => by
    have h0 : c1Fin3Add b 0 = b := by rcases fin3_cases b with rfl | rfl | rfl <;> rfl
    simp [c1WinLoopTrace, ecdh4WinRestEntries, chainIoOps_nil, stripPureOps_nil, h0]
  | rem + 1, b, hle => by
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    have hacc := ecdh4MainAcc_lt k tblX tblY htX htY d
    have hd4 := mkDbl4_lt k (63 - d) tblX tblY prev htX htY
    have hw := c1_strip_dblN_scan b prev d4 m hacc hd4 rfl rfl (rem == 0)
    have ih := c1_strip_winLoop k tblX tblY htX htY rem (nextBank3 b) (by omega)
    have hfin : c1Fin3Add (nextBank3 b) rem = c1Fin3Add b (rem + 1) := by
      rcases fin3_cases b with rfl | rfl | rfl <;>
        (ext; simp only [c1Fin3Add, nextBank3]; omega)
    have hstep : c1WinLoopTrace k tblX tblY (rem + 1) b =
        c1WinTrace b prev d4 m (rem == 0) ++ c1WinLoopTrace k tblX tblY rem (nextBank3 b) := rfl
    have hent : ecdh4WinRestEntries k tblX tblY (rem + 1) b =
        (blkDblPreScan b, mkTokVal (pushDblPre prev true d4.mag d4.sgn d4.zeroQ d4.a0)) ::
        (ecdh4WinBodyEntries (nextBank3 b) d4 m ++
          ecdh4WinRestEntries k tblX tblY rem (nextBank3 b)) := rfl
    rw [hstep, stripPureOps_append, strip_chain_cons hw ih, hent, hfin]
    simp only [chainIoOps_cons, chainIoOps_append, List.append_assoc]

private theorem strip_flatten_30
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : List CoreStepSpec) :
    stripPureOps [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30].flatten =
    stripPureOps a1 ++ (stripPureOps a2 ++ (stripPureOps a3 ++ (stripPureOps a4 ++
    (stripPureOps a5 ++ (stripPureOps a6 ++ (stripPureOps a7 ++ (stripPureOps a8 ++
    (stripPureOps a9 ++ (stripPureOps a10 ++ (stripPureOps a11 ++ (stripPureOps a12 ++
    (stripPureOps a13 ++ (stripPureOps a14 ++ (stripPureOps a15 ++ (stripPureOps a16 ++
    (stripPureOps a17 ++ (stripPureOps a18 ++ (stripPureOps a19 ++ (stripPureOps a20 ++
    (stripPureOps a21 ++ (stripPureOps a22 ++ (stripPureOps a23 ++ (stripPureOps a24 ++
    (stripPureOps a25 ++ (stripPureOps a26 ++ (stripPureOps a27 ++ (stripPureOps a28 ++
    (stripPureOps a29 ++ stripPureOps a30)))))))))))))))))))))))))))) := by
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil, List.append_nil]

private theorem c1_blk1_combine (tv : FifoId → Nat → BitVec 32)
    (G0 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 : List BioIoOp)
    (hm0 : (tokMul2Helper 0 1 8 8).map (·.toBioIoOp tv) = G0)
    (hy2 : (tokPop8 3 12).map (·.toBioIoOp tv) = G1)
    (hm1 : (tokMul2Helper 0 1 20 20).map (·.toBioIoOp tv) = G2)
    (hy1p : (tokPop8 3 20).map (·.toBioIoOp tv) = G3)
    (hm2 : (tokMul2Helper 0 1 32 32).map (·.toBioIoOp tv) = G4)
    (hpv : (tokPop8 0 44).map (·.toBioIoOp tv) = G5)
    (hm3 : (tokMul2Helper 0 1 52 44).map (·.toBioIoOp tv) = G6)
    (hrp2 : (tokPush8 1 56).map (·.toBioIoOp tv) = G7)
    (hrp : (tokPush8 1 64).map (·.toBioIoOp tv) = G8)
    (hqy : (tokPush8 2 92).map (·.toBioIoOp tv) = G9)
    (hm4 : (tokMul2Helper 0 1 64 72).map (·.toBioIoOp tv) = G10)
    (hu : (tokPop8 0 76).map (·.toBioIoOp tv) = G11)
    (ht : (tokPop8 2 112).map (·.toBioIoOp tv) = G12)
    (hqn : (tokPop8 3 72).map (·.toBioIoOp tv) = G13) :
    (blkStage12Z0.ops 1).map (·.toBioIoOp tv) ++ [.evWait (1#32 <<< (evA 0).val)] =
      .evWait 1#32 :: (G0 ++ (.evWait (1#32 <<< (evB 0).val) :: (G1 ++
      (.evWait (1#32 <<< (evM2 0).val) :: .evSet (1#24 <<< (evD 0).val) ::
       .evWait (1#32 <<< (evA 1).val) :: .evWait (1#32 <<< (evB 1).val) ::
      (G2 ++ (G3 ++ (G4 ++ (G5 ++
      (.evWait (1#32 <<< (evM2 1).val) :: .evSet (1#24 <<< (evD 1).val) ::
       .evWait (1#32 <<< (evA 2).val) :: .evWait (1#32 <<< (evB 2).val) ::
      (G6 ++ (.evWait (1#32 <<< (evC 2).val) :: (G7 ++ (G8 ++
      (.evWait (1#32 <<< (evX 2).val) :: (G9 ++ (G10 ++ (G11 ++
      (.evWait (1#32 <<< (evM2 2).val) :: (G12 ++ (G13 ++
      [.evSet (1#24 <<< (evD 2).val), .evWait (1#32 <<< (evA 0).val)])))))))))))))))))))) := by
  have hinit : (1#32 <<< evInitBit.val : BitVec 32) = 1#32 := by decide
  rw [c1_ops_stage12Z0]
  simp only [List.map_append]
  rw [hm0, hy2, hm1, hy1p, hm2, hpv, hm3, hrp2, hrp, hqy, hm4, hu, ht, hqn]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, hinit, List.nil_append,
    List.cons_append, List.append_assoc]

private theorem c1_blk1_lhs_eq (px : Nat) (M : Ecdh4Model) (z0 : Ecdh4ZadduStep) :
    stripPureOps
      ([ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
          (0x0006#32, some (true, c1ShAddr, 4), .pure),
          (0x0008#32, none, .pure), (0x000a#32, none, .pure),
          (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
         mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 px 4) (limb32 px 5) (limb32 px 6) (limb32 px 7)
           (w8OfNat ecdh4R2),
         [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
         evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 0),
         [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
         pop8Trace 0x03bc 3 c1CurY (w8OfNat M.st1.y2M),
         [(0x001a#32, none, .pure), (0x001c#32, none, .pure), (0x001e#32, none, .pure)],
         feFreezeTrace 0x059c#32 0x0424#32 (c1TblY 0) c1CurY 0x0020#32,
         [(0x0020#32, none, .pure)], syncAllC1Trace c1Sp 0,
         [(0x0022#32, none, .pure), (0x0024#32, none, .pure)],
         evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 7),
         [(0x0026#32, none, .pure)],
         mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st1.pxM 4) (limb32 M.st1.pxM 5)
           (limb32 M.st1.pxM 6) (limb32 M.st1.pxM 7) (w8OfNat M.st2.dVal),
         [(0x002a#32, none, .pure), (0x002c#32, none, .pure)],
         pop8Trace 0x03bc 3 c1Qy (w8OfNat M.st2.y1p),
         [(0x002e#32, none, .pure)],
         mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st2.mm 4) (limb32 M.st2.mm 5)
           (limb32 M.st2.mm 6) (limb32 M.st2.mm 7) (w8OfNat M.st2.dX),
         [(0x0032#32, none, .pure), (0x0034#32, none, .pure)],
         pop8Trace 0x0394 0 c1T0 (w8OfNat M.st2.pVal),
         [(0x0036#32, none, .pure), (0x0038#32, none, .pure), (0x003a#32, none, .pure)],
         feDblTrace 0x05f4 c1T0 c1T0,
         [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
          (0x0042#32, none, .pure)],
         feSubTrace 0x04dc#32 0x0480#32 c1CurY c1T0 c1Qy 0x0044#32,
         [(0x0044#32, none, .pure), (0x0046#32, none, .pure), (0x0048#32, none, .pure)],
         copy8Trace 0x0418 0x0c94 c1CurY (c1TblY 1),
         [(0x004a#32, none, .pure)], syncAllC1Trace c1Sp 7,
         [(0x004c#32, none, .pure), (0x004e#32, some (true, c1IterAddr, 4), .pure)],
         c1ZadduIterTrace 2 2 z0 ].flatten) =
      .evWait 1#32 :: (mul2HelperIoOps 0 1 (fe8OfNat px) (fe8OfNat ecdh4R2) ++
      (.evWait (1#32 <<< (evB 0).val) :: ((w8OfNat M.st1.y2M).map (.fifoPop 3) ++
      (.evWait (1#32 <<< (evM2 0).val) :: .evSet (1#24 <<< (evD 0).val) ::
       .evWait (1#32 <<< (evA 1).val) :: .evWait (1#32 <<< (evB 1).val) ::
      (mul2HelperIoOps 0 1 (fe8OfNat M.st1.pxM) (fe8OfNat M.st2.dVal) ++
      ((w8OfNat M.st2.y1p).map (.fifoPop 3) ++
      (mul2HelperIoOps 0 1 (fe8OfNat M.st2.mm) (fe8OfNat M.st2.dX) ++
      ((w8OfNat M.st2.pVal).map (.fifoPop 0) ++
      (.evWait (1#32 <<< (evM2 1).val) :: .evSet (1#24 <<< (evD 1).val) ::
       .evWait (1#32 <<< (evA 2).val) :: .evWait (1#32 <<< (evB 2).val) ::
      (mul2HelperIoOps 0 1 (fe8OfNat z0.xIn) (fe8OfNat z0.cVal) ++
      (.evWait (1#32 <<< (evC 2).val) :: ((w8OfNat z0.rp2).map (.fifoPush 1) ++
      ((w8OfNat z0.rp).map (.fifoPush 1) ++
      (.evWait (1#32 <<< (evX 2).val) :: ((w8OfNat z0.qyIn).map (.fifoPush 2) ++
      (mul2HelperIoOps 0 1 (fe8OfNat z0.rp) (fe8OfNat z0.dW) ++
      ((w8OfNat z0.uVal).map (.fifoPop 0) ++
      (.evWait (1#32 <<< (evM2 2).val) :: ((w8OfNat z0.tVal).map (.fifoPop 2) ++
      ((w8OfNat z0.qyNew).map (.fifoPop 3) ++
      [.evSet (1#24 <<< (evD 2).val), .evWait (1#32 <<< (evA 0).val)])))))))))))))))))))) := by
  have heB0 : (4#32 : BitVec 32) <<< 0 = 1#32 <<< (evB 0).val := by decide
  have heB1 : (4#32 : BitVec 32) <<< 7 = 1#32 <<< (evB 1).val := by decide
  have hnb2 : nextBank3 2 = 0 := rfl
  rw [strip_flatten_30]
  simp only [stripPureOps_evWait, stripPureOps_feFreeze, stripPureOps_feDbl, stripPureOps_feSub,
    stripPureOps_copy8, strip_pop8_w8,
    c1_strip_m2h, c1_strip_syncAll0, c1_strip_syncAll7, c1_strip_zaddu_raw,
    stripPureOps_cons_pure, stripPureOps_cons_evWait, stripPureOps_nil,
    heB0, heB1, hnb2]
  generalize mul2HelperIoOps 0 1 (fe8OfNat px) (fe8OfNat ecdh4R2) = G0
  generalize (w8OfNat M.st1.y2M).map (BioIoOp.fifoPop 3) = G1
  generalize mul2HelperIoOps 0 1 (fe8OfNat M.st1.pxM) (fe8OfNat M.st2.dVal) = G2
  generalize (w8OfNat M.st2.y1p).map (BioIoOp.fifoPop 3) = G3
  generalize mul2HelperIoOps 0 1 (fe8OfNat M.st2.mm) (fe8OfNat M.st2.dX) = G4
  generalize (w8OfNat M.st2.pVal).map (BioIoOp.fifoPop 0) = G5
  generalize mul2HelperIoOps 0 1 (fe8OfNat z0.xIn) (fe8OfNat z0.cVal) = G6
  generalize (w8OfNat z0.rp2).map (BioIoOp.fifoPush 1) = G7
  generalize (w8OfNat z0.rp).map (BioIoOp.fifoPush 1) = G8
  generalize (w8OfNat z0.qyIn).map (BioIoOp.fifoPush 2) = G9
  generalize mul2HelperIoOps 0 1 (fe8OfNat z0.rp) (fe8OfNat z0.dW) = G10
  generalize (w8OfNat z0.uVal).map (BioIoOp.fifoPop 0) = G11
  generalize (w8OfNat z0.tVal).map (BioIoOp.fifoPop 2) = G12
  generalize (w8OfNat z0.qyNew).map (BioIoOp.fifoPop 3) = G13
  simp only [List.nil_append, List.cons_append, List.append_assoc]

private theorem c1_strip_blk1 (inp : P256Ecdh4Input) (M : Ecdh4Model)
    (px py : Nat) (z0 : Ecdh4ZadduStep)
    (hkL : inp.1.length = 8) (hpxL : inp.2.1.length = 8) (hpyL : inp.2.2.length = 8)
    (hpxLt : px < 2 ^ 256)
    (hs1 : M.st1.pxM < 2 ^ 256) (hs2 : M.st2.dVal < 2 ^ 256 ∧ M.st2.mm < 2 ^ 256 ∧
      M.st2.dX < 2 ^ 256)
    (hz0 : z0.xIn < 2 ^ 256 ∧ z0.cVal < 2 ^ 256 ∧ z0.rp < 2 ^ 256 ∧ z0.dW < 2 ^ 256) :
    let initHost : FifoId → List (BitVec 32) := fun f =>
      match f.val with | 0 => inp.1 | 1 => inp.2.1 | 2 => inp.2.2 | _ => []
    let tv := mkTokVal (catF initHost (catF (catF (pushStage1 px py M.st1)
      (pushStage2 M.st1 M.st2)) (pushZaddu z0)))
    stripPureOps
      ([ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
          (0x0006#32, some (true, c1ShAddr, 4), .pure),
          (0x0008#32, none, .pure), (0x000a#32, none, .pure),
          (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
         mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 px 4) (limb32 px 5) (limb32 px 6) (limb32 px 7)
           (w8OfNat ecdh4R2),
         [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
         evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 0),
         [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
         pop8Trace 0x03bc 3 c1CurY (w8OfNat M.st1.y2M),
         [(0x001a#32, none, .pure), (0x001c#32, none, .pure), (0x001e#32, none, .pure)],
         feFreezeTrace 0x059c#32 0x0424#32 (c1TblY 0) c1CurY 0x0020#32,
         [(0x0020#32, none, .pure)], syncAllC1Trace c1Sp 0,
         [(0x0022#32, none, .pure), (0x0024#32, none, .pure)],
         evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 7),
         [(0x0026#32, none, .pure)],
         mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st1.pxM 4) (limb32 M.st1.pxM 5)
           (limb32 M.st1.pxM 6) (limb32 M.st1.pxM 7) (w8OfNat M.st2.dVal),
         [(0x002a#32, none, .pure), (0x002c#32, none, .pure)],
         pop8Trace 0x03bc 3 c1Qy (w8OfNat M.st2.y1p),
         [(0x002e#32, none, .pure)],
         mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st2.mm 4) (limb32 M.st2.mm 5)
           (limb32 M.st2.mm 6) (limb32 M.st2.mm 7) (w8OfNat M.st2.dX),
         [(0x0032#32, none, .pure), (0x0034#32, none, .pure)],
         pop8Trace 0x0394 0 c1T0 (w8OfNat M.st2.pVal),
         [(0x0036#32, none, .pure), (0x0038#32, none, .pure), (0x003a#32, none, .pure)],
         feDblTrace 0x05f4 c1T0 c1T0,
         [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
          (0x0042#32, none, .pure)],
         feSubTrace 0x04dc#32 0x0480#32 c1CurY c1T0 c1Qy 0x0044#32,
         [(0x0044#32, none, .pure), (0x0046#32, none, .pure), (0x0048#32, none, .pure)],
         copy8Trace 0x0418 0x0c94 c1CurY (c1TblY 1),
         [(0x004a#32, none, .pure)], syncAllC1Trace c1Sp 7,
         [(0x004c#32, none, .pure), (0x004e#32, some (true, c1IterAddr, 4), .pure)],
         c1ZadduIterTrace 2 2 z0 ].flatten) =
      (blkStage12Z0.ops 1).map (·.toBioIoOp tv) ++ [.evWait (1#32 <<< (evA 0).val)] := by
  intro initHost tv
  have htv0 : ∀ t, tv 0 t = (inp.1 ++ (m2hWords px ecdh4R2 ++ (m2hWords M.st1.pxM M.st2.dVal ++
      (m2hWords M.st2.mm M.st2.dX ++ (w8OfNat M.st2.pVal ++ (m2hWords z0.xIn z0.cVal ++
      (m2hWords z0.rp z0.dW ++ w8OfNat z0.uVal))))))).getD t 0#32 := by
    intro t
    have hA : ∀ {α : Type} (x1 x2 x3 x4 x5 x6 x7 x8 : List α),
        x1 ++ ((x2 ++ (x3 ++ x4 ++ x5)) ++ (x6 ++ x7 ++ x8)) =
        x1 ++ (x2 ++ (x3 ++ (x4 ++ (x5 ++ (x6 ++ (x7 ++ x8)))))) := by
      intros
      simp only [List.append_assoc]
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
      intros
      simp only [List.append_assoc]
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
      intros
      simp only [List.append_assoc]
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
      intros
      simp only [List.nil_append, List.append_assoc]
    change ([] ++ (((m2hWords py ecdh4R2 ++ w8OfNat M.st1.y2M) ++ w8OfNat M.st2.y1p) ++
      (m2hWords z0.zIn z0.h2 ++ m2hWords z0.aIn z0.cVal ++ w8OfNat z0.w2 ++
       m2hWords z0.qyIn z0.dVal ++ w8OfNat z0.qyNew))).getD t 0#32 = _
    rw [hA]
  have hm0 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 8) (th := 8) (tv := tv)
    hpxLt ecdh4R2_lt
    (fun i hi => by
      rw [htv0, getD_skip_eq hkL]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv1, getD_skip_eq hpxL]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hy2 := map_tokPop8_eq (f := 3) (t := 12) (tv := tv) (w8_len M.st1.y2M)
    (fun i hi => by
      rw [htv3, getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm1 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 20) (th := 20) (tv := tv)
    hs1 hs2.1
    (fun i hi => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hy1p := map_tokPop8_eq (f := 3) (t := 20) (tv := tv) (w8_len M.st2.y1p)
    (fun i hi => by
      rw [htv3, getD_skip_step (m2h_len _ _) (by decide), getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm2 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 32) (th := 32) (tv := tv)
    hs2.2.1 hs2.2.2
    (fun i hi => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hpv := map_tokPop8_eq (f := 0) (t := 44) (tv := tv) (w8_len M.st2.pVal)
    (fun i hi => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (m2h_len _ _) (by decide), getD_skip_eq (m2h_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm3 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 52) (th := 44) (tv := tv)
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
  have hrp2 := map_tokPush8_eq (f := 1) (t := 56) (tv := tv) (w8_len z0.rp2)
    (fun i hi => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_eq (mul2H_len _ _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hrp := map_tokPush8_eq (f := 1) (t := 64) (tv := tv) (w8_len z0.rp)
    (fun i hi => by
      rw [htv1, getD_skip_step hpxL (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (mul2H_len _ _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hqy := map_tokPush8_eq (f := 2) (t := 92) (tv := tv) (w8_len z0.qyIn)
    (fun i hi => by
      rw [htv2, getD_skip_step hpyL (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_eq (w8_len _)]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hm4 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 64) (th := 72) (tv := tv)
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
  have hu := map_tokPop8_eq (f := 0) (t := 76) (tv := tv) (w8_len z0.uVal)
    (fun i _ => by
      rw [htv0, getD_skip_step hkL (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (m2h_len _ _) (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_eq (m2h_len _ _)])
  have ht := map_tokPop8_eq (f := 2) (t := 112) (tv := tv) (w8_len z0.tVal)
    (fun i _ => by
      rw [htv2, getD_skip_step hpyL (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (mul2H_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_eq (mul2H_len _ _)])
  have hqn := map_tokPop8_eq (f := 3) (t := 72) (tv := tv) (w8_len z0.qyNew)
    (fun i _ => by
      rw [htv3, getD_skip_step (m2h_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_step (w8_len _) (by decide), getD_skip_step (m2h_len _ _) (by decide),
        getD_skip_step (m2h_len _ _) (by decide), getD_skip_step (w8_len _) (by decide),
        getD_skip_eq (m2h_len _ _)])
  rw [c1_blk1_lhs_eq px M z0]
  exact (c1_blk1_combine tv _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hm0 hy2 hm1 hy1p hm2 hpv hm3 hrp2 hrp hqy hm4 hu ht hqn).symm

private theorem c1_strip_sg1Bwd0 (M : Ecdh4Model)
    (hbs0 : let bs := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
      bs.xIn < 2 ^ 256 ∧ bs.invZ2 < 2 ^ 256 ∧ bs.yIn < 2 ^ 256 ∧ bs.invZ3 < 2 ^ 256) :
    let bs0 := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
    BioIoOp.evWait (1#32 <<< (evA 2).val) ::
      stripPureOps
        ([ [(0x00c2#32, none, .pure)], c1SafeGcdTrace M.sg1,
           [(0x00c4#32, none, .pure)], syncAllC1Trace c1Sp 14,
           [(0x00c6#32, none, .pure), (0x00c8#32, some (true, c1IterAddr, 4), .pure)],
           c1BwdIterTrace 0 7 bs0 ].flatten) =
      (blkSafeGcd1Bwd0.ops 1).map (·.toBioIoOp (mkTokVal (catF (pushSafeGcd M.sg1)
        (pushBwd bs0 (M.fwd6.h2s 5) false)))) ++
      [.evWait (1#32 <<< (evA 1).val)] := by
  dsimp only
  let bs0 := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
  let tv := mkTokVal (catF (pushSafeGcd M.sg1) (pushBwd bs0 (M.fwd6.h2s 5) false))
  have hsg := c1_strip_safeGcd 2 M.sg1 (pushBwd bs0 (M.fwd6.h2s 5) false 0)
    (pushBwd bs0 (M.fwd6.h2s 5) false 2) (pushBwd bs0 (M.fwd6.h2s 5) false 3) tv
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hm1 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 8) (th := 16) (tv := tv)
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
  have hp0 := map_tokPop8_eq (f := 0) (t := 20) (tv := tv) (w8_len bs0.invZ3)
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_0 M.sg1) (by omega)]
      simp only [pushBwd, fid0_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, m2h_len, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hp1 := map_tokPush8_eq (f := 1) (t := 28) (tv := tv) (w8_len bs0.invZ3)
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_1 M.sg1) (by omega)]
      simp only [pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hp2 := map_tokPush8_eq (f := 1) (t := 36) (tv := tv) (w8_len bs0.yIn)
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_1 M.sg1) (by omega)]
      simp only [pushBwd, fid1_val, List.append_assoc]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, w8_len, mul2H_len,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hm2 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 28) (th := 44) (tv := tv)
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
  have hp3 := map_tokPop8_eq (f := 0) (t := 40) (tv := tv) (w8_len bs0.yRaw)
    (fun i _ => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_0 M.sg1) (by omega)]
      simp only [pushBwd, fid0_val, List.append_assoc]
      rw [getD_skip_l (m2h_len _ _) (by omega), getD_skip_l (w8_len _) (by omega),
        getD_skip_l (m2h_len _ _) (by omega), show 40 + i - 8 - 12 - 8 - 12 = i by omega])
  rw [c1_ops_sg1Bwd0]
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    c1_strip_syncAll14, c1_strip_bwd_raw,
    stripPureOps_cons_pure, stripPureOps_nil, List.nil_append, List.cons_append]
  have hsg' : ∀ rest,
      BioIoOp.evWait (1#32 <<< (evA 2).val) ::
        (stripPureOps (c1SafeGcdTrace M.sg1) ++
          (.evWait (1#32 <<< (evM2 2).val) :: .evSet (1#24 <<< (evD 2).val) :: rest)) =
      (tokC1SafeGcd 2).map (·.toBioIoOp tv) ++ rest := fun rest => by
    have := congrArg (· ++ rest) hsg
    simpa only [List.nil_append, List.cons_append, List.append_assoc] using this
  have hnb0 : nextBank3 0 = 1 := rfl
  rw [hsg']
  simp only [List.map_append]
  rw [hm1, hp0, hp1, hp2, hm2, hp3]
  generalize (tokC1SafeGcd 2).map (·.toBioIoOp tv) = Lsg
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, hnb0, List.nil_append,
    List.cons_append, List.append_assoc]
  rfl

private theorem c1_win64_preEq (k : Nat) (acc : Ecdh4Acc) (mag sgn : Nat) (zq : Bool) (a0 : Nat) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    (blkWin64DblPre.ops 1).map
      (·.toBioIoOp (mkTokVal (catF (pushWin64 k) (pushDblPre acc true mag sgn zq a0)))) =
    [.evWait (1#32 <<< (evA 1).val), .fifoPop 0 topM,
     .evWait (1#32 <<< (evM2 1).val), .evSet (1#24 <<< (evD 1).val)] ++
    ((blkDblPreScan 2).ops 1).map
      (·.toBioIoOp (mkTokVal (pushDblPre acc true mag sgn zq a0))) := by
  let tv1 := mkTokVal (catF (pushWin64 k) (pushDblPre acc true mag sgn zq a0))
  let tv2 := mkTokVal (pushDblPre acc true mag sgn zq a0)
  have hpy1 := map_tokPush8_eq (f := 1) (t := 0) (tv := tv1) (w8_len acc.y)
    (fun i hi => by
      simp only [tv1, mkTokVal, catF, pushWin64, pushDblPre, fid1_val, Nat.zero_add,
        List.nil_append]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  have hpy2 := map_tokPush8_eq (f := 1) (t := 0) (tv := tv2) (w8_len acc.y)
    (fun i hi => by
      simp only [tv2, mkTokVal, pushDblPre, fid1_val, Nat.zero_add]
      exact getD_slice_head (by rw [w8_len]; exact hi))
  rw [c1_ops_win64DblPre, c1_ops_dblPreScan 2]
  simp only [List.map_append]
  rw [hpy1, hpy2]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
    mkTokVal, catF, pushWin64, pushDblPre, fid0_val, ↓reduceIte,
    List.getD_cons_zero, List.getD_cons_succ, List.nil_append, List.cons_append]

private theorem c1_strip_win64_aux (k : Nat) (M : Ecdh4Model) (rem : Nat)
    (htX : ∀ i, M.bwd7.tblX i < 2 ^ 256) (htY : ∀ i < 8, M.bwd7.tblY i < p256)
    (hle : rem ≤ 63) (hrem : 63 - rem = 0) (hremZ : (rem == 0) = false) (hmod : rem % 3 = 0)
    (hwin64Eq : M.win64 = ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 0) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    let d4 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    BioIoOp.evWait (1#32 <<< (evA 1).val) ::
      stripPureOps
        ([ [(0x011e#32, none, .fifoPop 0 topM),
            (0x0120#32, none, .pure), (0x0122#32, none, .pure), (0x0124#32, none, .pure)],
           c1Win64LoopTrace 8,
           [(0x0134#32, none, .pure)], syncAllC1Trace c1Sp 7,
           [(0x0136#32, none, .pure), (0x013a#32, some (true, c1IterAddr, 4), .pure)],
           c1WinLoopTrace k M.bwd7.tblX M.bwd7.tblY (rem + 1) 2 ].flatten) =
      (blkWin64DblPre.ops 1).map (·.toBioIoOp (mkTokVal (catF (pushWin64 k)
        (pushDblPre M.win64 true d4.mag d4.sgn d4.zeroQ d4.a0)))) ++
      chainIoOps (ecdh4WinBodyEntries 0 d4 m) 1 ++
      chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY rem 0) 1 ++
      [.evWait (1#32 <<< (evA 0).val)] := by
  dsimp only
  let d4 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
  let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
  have hacc := hwin64Eq ▸ ecdh4MainAcc_lt k M.bwd7.tblX M.bwd7.tblY htX htY 0
  have hd4 := mkDbl4_lt k 63 M.bwd7.tblX M.bwd7.tblY M.win64 htX htY
  have hw0 := c1_strip_dblN_scan 2 M.win64 d4 m hacc hd4 rfl rfl false
  have hrest := c1_strip_winLoop k M.bwd7.tblX M.bwd7.tblY htX htY rem 0 hle
  have hfin : c1Fin3Add 0 rem = 0 := by
    ext
    simp [c1Fin3Add, hmod]
  have hnb2 : nextBank3 2 = 0 := rfl
  rw [hfin] at hrest
  rw [hnb2] at hw0
  have hloop : c1WinLoopTrace k M.bwd7.tblX M.bwd7.tblY (rem + 1) 2 =
      c1WinTrace 2 M.win64 d4 m false ++ c1WinLoopTrace k M.bwd7.tblX M.bwd7.tblY rem 0 := by
    change c1WinTrace 2 (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY (63 - rem)) _ _ (rem == 0) ++
      c1WinLoopTrace k M.bwd7.tblX M.bwd7.tblY rem (nextBank3 2) = _
    rw [hrem, hremZ, hnb2, ← hwin64Eq]
  rw [hloop, c1_win64_preEq k M.win64 d4.mag d4.sgn d4.zeroQ d4.a0]
  simp only [stripPureOps_flatten_cons, stripPureOps_flatten_nil, stripPureOps_append,
    c1_strip_win64Loop, c1_strip_syncAll7, stripPureOps_cons_pure, stripPureOps_cons_pop,
    stripPureOps_nil, List.nil_append, List.cons_append, List.append_nil]
  rw [strip_chain_cons hw0 hrest]
  simp only [List.append_assoc]
  rfl

private theorem c1_strip_win64 (k : Nat) (M : Ecdh4Model)
    (htX : ∀ i, M.bwd7.tblX i < 2 ^ 256) (htY : ∀ i < 8, M.bwd7.tblY i < p256)
    (hwin64Eq : M.win64 = ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 0) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    let d4 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    BioIoOp.evWait (1#32 <<< (evA 1).val) ::
      stripPureOps
        ([ [(0x011e#32, none, .fifoPop 0 topM),
            (0x0120#32, none, .pure), (0x0122#32, none, .pure), (0x0124#32, none, .pure)],
           c1Win64LoopTrace 8,
           [(0x0134#32, none, .pure)], syncAllC1Trace c1Sp 7,
           [(0x0136#32, none, .pure), (0x013a#32, some (true, c1IterAddr, 4), .pure)],
           c1WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2 ].flatten) =
      (blkWin64DblPre.ops 1).map (·.toBioIoOp (mkTokVal (catF (pushWin64 k)
        (pushDblPre M.win64 true d4.mag d4.sgn d4.zeroQ d4.a0)))) ++
      chainIoOps (ecdh4WinBodyEntries 0 d4 m) 1 ++
      chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY 63 0) 1 ++
      [.evWait (1#32 <<< (evA 0).val)] :=
  c1_strip_win64_aux k M 63 htX htY (Nat.le_refl 63) rfl rfl rfl hwin64Eq

private theorem c1_strip_tail (M : Ecdh4Model)
    (hd1 : M.dbl1Step.dVal < 2 ^ 256 ∧ M.dbl1Step.xIn < 2 ^ 256 ∧
      M.dbl1Step.aIn < 2 ^ 256 ∧ M.dbl1Step.dX < 2 ^ 256)
    (hxf : M.xFin < 2 ^ 256) (hd2 : M.d2 < 2 ^ 256) :
    let rzW : BitVec 32 := if M.rZero then 0xffffffff#32 else 0#32
    BioIoOp.evWait (1#32 <<< (evA 0).val) ::
      stripPureOps
        ([ [(0x014e#32, none, .pure), (0x0150#32, none, .pure), (0x0152#32, none, .pure)],
           feFreezeTrace 0x059c#32 0x0424#32 c1T1 c1T1 0x0154#32,
           [(0x0154#32, none, .pure), (0x0156#32, none, .pure)],
           isZeroMaskTrace 0x0cc8#32 c1T1 0x015a#32,
           [(0x015a#32, none, .fifoPush 2 rzW),
            (0x015c#32, none, .pure), (0x015e#32, none, .pure), (0x0160#32, none, .pure)],
           copy8Trace 0x0418 0x0c94 c1SavedY c1CurY,
           [(0x0162#32, none, .pure)], syncAllC1Trace c1Sp 0,
           [(0x0164#32, none, .pure), (0x0166#32, none, .pure), (0x0168#32, none, .pure)],
           c1DblNTrace 1 false M.win0Dbl4.accOut.y 0 0 false [M.dbl1Step],
           [(0x016a#32, none, .pure)], c1SafeGcdTrace M.sg2,
           [(0x016c#32, none, .pure)], syncAllC1Trace c1Sp 0,
           [(0x016e#32, none, .pure), (0x0170#32, none, .pure)],
           evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 7),
           [(0x0172#32, none, .pure)],
           mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.xFin 4) (limb32 M.xFin 5)
             (limb32 M.xFin 6) (limb32 M.xFin 7) (w8OfNat M.d2) ].flatten) =
      chainIoOps
        [(blkStage8EqDblPre,
            mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
              (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))),
         (blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
         (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))] 1 := by
  dsimp only
  let tv8 := mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
    (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))
  let tv10 := mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M))
  have hpy8 := map_tokPush8_eq (f := 1) (t := 1) (tv := tv8) (w8_len M.win0Dbl4.accOut.y)
    (fun i hi => by
      simp only [tv8, mkTokVal, catF, pushStage8Eq, pushDblPre, fid1_val]
      try rw [Nat.sub_add_comm (by decide)]
      simp only [gskip, List.length_singleton, Nat.reduceSub, Nat.zero_add, Nat.le_refl]
      try exact ghead (by simp only [w8_len]; omega))
  have hdbl := c1_strip_dblIter 2 M.dbl1Step true hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2
  simp only [↓reduceIte, nextBank3] at hdbl
  have hsg2 := c1_strip_safeGcd 0 M.sg2 (pushStage10 M 0) (pushStage10 M 2) (pushStage10 M 3) tv10
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hm10 := map_tokMul2Helper_eq (m2h := 0) (h2m := 1) (tm := 8) (th := 16) (tv := tv10)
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
  have heB1 : (4#32 : BitVec 32) <<< 7 = 1#32 <<< (evB 1).val := by decide
  have hsg2' : ∀ rest,
      BioIoOp.evWait (1#32 <<< (evA 0).val) ::
        (stripPureOps (c1SafeGcdTrace M.sg2) ++
          (.evWait (1#32 <<< (evM2 0).val) :: .evSet (1#24 <<< (evD 0).val) :: rest)) =
      (tokC1SafeGcd 0).map (·.toBioIoOp tv10) ++ rest := fun rest => by
    have := congrArg (· ++ rest) hsg2
    simpa only [List.nil_append, List.cons_append, List.append_assoc] using this
  have hdblS : BioIoOp.evWait (1#32 <<< (evA 2).val) ::
      (stripPureOps (c1DblIterTrace 2 M.dbl1Step true) ++
        (stripPureOps (c1SafeGcdTrace M.sg2) ++
          (.evWait (1#32 <<< (evM2 0).val) :: .evSet (1#24 <<< (evD 0).val) ::
            .evWait (1#32 <<< (evA 1).val) :: .evWait (1#32 <<< (evB 1).val) ::
            mul2HelperIoOps 0 1 (fe8OfNat M.xFin) (fe8OfNat M.d2)))) =
      ((blkDblIterLast 2).ops 1).map (·.toBioIoOp (mkTokVal (pushDblIter M.dbl1Step true))) ++
      ((blkSafeGcd2Stage10.ops 1).map (·.toBioIoOp tv10)) := by
    rw [strip_chain_cons hdbl (hsg2' _), c1_ops_sg2Stage10]
    simp only [List.map_append]
    rw [hm10]
    simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
      List.nil_append, List.cons_append, List.append_assoc]
  have hnb1 : nextBank3 1 = 2 := rfl
  simp only [chainIoOps_cons, chainIoOps_nil, List.append_nil,
    c1DblNTrace, c1DblLoopTrace, Bool.false_eq_true, ↓reduceIte,
    stripPureOps_flatten_cons, stripPureOps_flatten_nil,
    stripPureOps_feFreeze, stripPureOps_isZeroMask, stripPureOps_copy8,
    stripPureOps_evWait, stripPureOps_evAdvWaitA, strip_push8_w8,
    c1_strip_syncAll0, c1_strip_m2h, hnb1, heB1,
    stripPureOps_cons_pure, stripPureOps_cons_push, stripPureOps_nil,
    List.nil_append, List.cons_append, List.append_assoc]
  rw [← List.cons_append, hdblS, c1_ops_stage8EqDblPre]
  generalize ((blkDblIterLast 2).ops 1).map (·.toBioIoOp (mkTokVal (pushDblIter M.dbl1Step true))) =
    Ld1
  generalize (blkSafeGcd2Stage10.ops 1).map (·.toBioIoOp tv10) = L10
  simp only [List.map_append]
  rw [hpy8]
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp,
    mkTokVal, catF, pushStage8Eq, fid2_val, List.getD_cons_zero,
    List.nil_append, List.cons_append]

private theorem flatten_split_c1
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30
     z1 z2 z3 z4 z5
     s1 s2 s3 s4 s5 s6
     b1 b2 b3 b4 b5 b6
     w1 w2 w3 w4 w5 w6
     t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 : List CoreStepSpec) :
    [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
     a21, a22, a23, a24, a25, a26, a27, a28, a29, a30,
     z1, z2, z3, z4, z5, s1, s2, s3, s4, s5, s6, b1, b2, b3, b4, b5, b6,
     w1, w2, w3, w4, w5, w6,
     t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18].flatten =
    [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
     a21, a22, a23, a24, a25, a26, a27, a28, a29, a30].flatten ++
    (z1 ++ (z2 ++ (z3 ++ (z4 ++ (z5 ++
    ([s1, s2, s3, s4, s5, s6].flatten ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++
    ([w1, w2, w3, w4, w5, w6].flatten ++
     [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17,
      t18].flatten))))))))))))) := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem strip_split_15 (a b c d e f g h i j k l m n o : List CoreStepSpec) :
    stripPureOps (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ (h ++
      (i ++ (j ++ (k ++ (l ++ (m ++ (n ++ o)))))))))))))) =
    stripPureOps a ++ (stripPureOps b ++ (stripPureOps c ++ (stripPureOps d ++
    (stripPureOps e ++ (stripPureOps f ++ (stripPureOps g ++ (stripPureOps h ++
    (stripPureOps i ++ (stripPureOps j ++ (stripPureOps k ++ (stripPureOps l ++
    (stripPureOps m ++ (stripPureOps n ++ stripPureOps o))))))))))))) := by
  simp only [stripPureOps_append]

private theorem c1_trace_split (k px : Nat) (M : Ecdh4Model) :
    let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
    let rzW : BitVec 32 := if M.rZero then 0xffffffff#32 else 0#32
    stripPureOps (core1FullTraceOf k px M) =
      stripPureOps
        ([ [(0x0000#32, none, .pure), (0x0004#32, none, .pure),
            (0x0006#32, some (true, c1ShAddr, 4), .pure),
            (0x0008#32, none, .pure), (0x000a#32, none, .pure),
            (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
           mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 px 4) (limb32 px 5) (limb32 px 6) (limb32 px 7)
             (w8OfNat ecdh4R2),
           [(0x0012#32, none, .pure), (0x0014#32, none, .pure)],
           evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 0),
           [(0x0016#32, none, .pure), (0x0018#32, none, .pure)],
           pop8Trace 0x03bc 3 c1CurY (w8OfNat M.st1.y2M),
           [(0x001a#32, none, .pure), (0x001c#32, none, .pure), (0x001e#32, none, .pure)],
           feFreezeTrace 0x059c#32 0x0424#32 (c1TblY 0) c1CurY 0x0020#32,
           [(0x0020#32, none, .pure)], syncAllC1Trace c1Sp 0,
           [(0x0022#32, none, .pure), (0x0024#32, none, .pure)],
           evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 7),
           [(0x0026#32, none, .pure)],
           mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st1.pxM 4) (limb32 M.st1.pxM 5)
             (limb32 M.st1.pxM 6) (limb32 M.st1.pxM 7) (w8OfNat M.st2.dVal),
           [(0x002a#32, none, .pure), (0x002c#32, none, .pure)],
           pop8Trace 0x03bc 3 c1Qy (w8OfNat M.st2.y1p),
           [(0x002e#32, none, .pure)],
           mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.st2.mm 4) (limb32 M.st2.mm 5)
             (limb32 M.st2.mm 6) (limb32 M.st2.mm 7) (w8OfNat M.st2.dX),
           [(0x0032#32, none, .pure), (0x0034#32, none, .pure)],
           pop8Trace 0x0394 0 c1T0 (w8OfNat M.st2.pVal),
           [(0x0036#32, none, .pure), (0x0038#32, none, .pure), (0x003a#32, none, .pure)],
           feDblTrace 0x05f4 c1T0 c1T0,
           [(0x003c#32, none, .pure), (0x003e#32, none, .pure), (0x0040#32, none, .pure),
            (0x0042#32, none, .pure)],
           feSubTrace 0x04dc#32 0x0480#32 c1CurY c1T0 c1Qy 0x0044#32,
           [(0x0044#32, none, .pure), (0x0046#32, none, .pure), (0x0048#32, none, .pure)],
           copy8Trace 0x0418 0x0c94 c1CurY (c1TblY 1),
           [(0x004a#32, none, .pure)], syncAllC1Trace c1Sp 7,
           [(0x004c#32, none, .pure), (0x004e#32, some (true, c1IterAddr, 4), .pure)],
           c1ZadduIterTrace 2 2 (zadduStepAt M.st1 M.st2 0) ].flatten) ++
      (stripPureOps (c1ZadduIterTrace 0 3 (zadduStepAt M.st1 M.st2 1)) ++
      (stripPureOps (c1ZadduIterTrace 1 4 (zadduStepAt M.st1 M.st2 2)) ++
      (stripPureOps (c1ZadduIterTrace 2 5 (zadduStepAt M.st1 M.st2 3)) ++
      (stripPureOps (c1ZadduIterTrace 0 6 (zadduStepAt M.st1 M.st2 4)) ++
      (stripPureOps (c1ZadduIterTrace 1 7 (zadduStepAt M.st1 M.st2 5)) ++
      (stripPureOps
        ([ [(0x00c2#32, none, .pure)], c1SafeGcdTrace M.sg1,
           [(0x00c4#32, none, .pure)], syncAllC1Trace c1Sp 14,
           [(0x00c6#32, none, .pure), (0x00c8#32, some (true, c1IterAddr, 4), .pure)],
           c1BwdIterTrace 0 7 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) ].flatten) ++
      (stripPureOps (c1BwdIterTrace 1 6 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1)) ++
      (stripPureOps (c1BwdIterTrace 2 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2)) ++
      (stripPureOps (c1BwdIterTrace 0 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3)) ++
      (stripPureOps (c1BwdIterTrace 1 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4)) ++
      (stripPureOps (c1BwdIterTrace 2 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5)) ++
      (stripPureOps (c1BwdIterTrace 0 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6)) ++
      (stripPureOps
        ([ [(0x011e#32, none, .fifoPop 0 topM),
            (0x0120#32, none, .pure), (0x0122#32, none, .pure), (0x0124#32, none, .pure)],
           c1Win64LoopTrace 8,
           [(0x0134#32, none, .pure)], syncAllC1Trace c1Sp 7,
           [(0x0136#32, none, .pure), (0x013a#32, some (true, c1IterAddr, 4), .pure)],
           c1WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2 ].flatten) ++
       stripPureOps
        ([ [(0x014e#32, none, .pure), (0x0150#32, none, .pure), (0x0152#32, none, .pure)],
           feFreezeTrace 0x059c#32 0x0424#32 c1T1 c1T1 0x0154#32,
           [(0x0154#32, none, .pure), (0x0156#32, none, .pure)],
           isZeroMaskTrace 0x0cc8#32 c1T1 0x015a#32,
           [(0x015a#32, none, .fifoPush 2 rzW),
            (0x015c#32, none, .pure), (0x015e#32, none, .pure), (0x0160#32, none, .pure)],
           copy8Trace 0x0418 0x0c94 c1SavedY c1CurY,
           [(0x0162#32, none, .pure)], syncAllC1Trace c1Sp 0,
           [(0x0164#32, none, .pure), (0x0166#32, none, .pure), (0x0168#32, none, .pure)],
           c1DblNTrace 1 false M.win0Dbl4.accOut.y 0 0 false [M.dbl1Step],
           [(0x016a#32, none, .pure)], c1SafeGcdTrace M.sg2,
           [(0x016c#32, none, .pure)], syncAllC1Trace c1Sp 0,
           [(0x016e#32, none, .pure), (0x0170#32, none, .pure)],
           evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 7),
           [(0x0172#32, none, .pure)],
           mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.xFin 4) (limb32 M.xFin 5)
             (limb32 M.xFin 6) (limb32 M.xFin 7) (w8OfNat M.d2) ].flatten)))))))))))))) := by
  dsimp only
  unfold core1FullTraceOf
  dsimp only
  rw [← strip_split_15]
  exact congrArg stripPureOps (flatten_split_c1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _)

private theorem core1_stripPureOps_of (inp : P256Ecdh4Input) (M : Ecdh4Model)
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
    stripPureOps (core1FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) M) =
      chainIoOps (ecdh4ChainOf inp M) 1 := by
  have hfwd := fun d => ecdh4FwdRun_lt M.st1 M.st2 hs1Lt
    ⟨hs2Lt.1, hs2Lt.2.1, hs2Lt.2.2.1, hs2Lt.2.2.2.1⟩ d
  have hzLt : ∀ d, let zs := zadduStepAt M.st1 M.st2 d
      zs.xIn < 2 ^ 256 ∧ zs.cVal < 2 ^ 256 ∧ zs.rp < 2 ^ 256 ∧ zs.dW < 2 ^ 256 := fun d => by
    have hf := hfwd d
    have h := mkZadduStep_lt _ _ _ _ _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
    exact ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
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
  have hblk1 := c1_strip_blk1 inp M (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2)
    (zadduStepAt M.st1 M.st2 0) hkL hpxL hpyL hpxLt hs1Lt.1
    ⟨hs2Lt.2.2.2.2.1, hs2Lt.2.2.2.2.2.1, hs2Lt.2.2.2.2.2.2⟩ (hzLt 0)
  dsimp only at hblk1
  have hsg1 := c1_strip_sg1Bwd0 M ⟨(hbwdAt 0).2.2.2.1, (hbwdAt 0).2.1,
    (hbwdAt 0).2.2.2.2.1, (hbwdAt 0).2.2.1⟩
  dsimp only at hsg1
  have hw64 := c1_strip_win64 (ecdh4WordsVal inp.1) M hbwd7Lt.2.1 htY hwin64Eq
  dsimp only at hw64
  have htail := c1_strip_tail M hd1Lt hxf hd2
  dsimp only at htail
  have hz1 := c1_strip_zaddu 0 3 (zadduStepAt M.st1 M.st2 1)
    (hzLt 1).1 (hzLt 1).2.1 (hzLt 1).2.2.1 (hzLt 1).2.2.2
  have hz2 := c1_strip_zaddu 1 4 (zadduStepAt M.st1 M.st2 2)
    (hzLt 2).1 (hzLt 2).2.1 (hzLt 2).2.2.1 (hzLt 2).2.2.2
  have hz3 := c1_strip_zaddu 2 5 (zadduStepAt M.st1 M.st2 3)
    (hzLt 3).1 (hzLt 3).2.1 (hzLt 3).2.2.1 (hzLt 3).2.2.2
  have hz4 := c1_strip_zaddu 0 6 (zadduStepAt M.st1 M.st2 4)
    (hzLt 4).1 (hzLt 4).2.1 (hzLt 4).2.2.1 (hzLt 4).2.2.2
  have hz5 := c1_strip_zaddu 1 7 (zadduStepAt M.st1 M.st2 5)
    (hzLt 5).1 (hzLt 5).2.1 (hzLt 5).2.2.1 (hzLt 5).2.2.2
  have hb1 := c1_strip_bwdMid 1 6 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4)
    (hbwdAt 1).2.2.2.1 (hbwdAt 1).2.1 (hbwdAt 1).2.2.2.2.1 (hbwdAt 1).2.2.1
  have hb2 := c1_strip_bwdMid 2 5 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3)
    (hbwdAt 2).2.2.2.1 (hbwdAt 2).2.1 (hbwdAt 2).2.2.2.2.1 (hbwdAt 2).2.2.1
  have hb3 := c1_strip_bwdMid 0 4 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2)
    (hbwdAt 3).2.2.2.1 (hbwdAt 3).2.1 (hbwdAt 3).2.2.2.2.1 (hbwdAt 3).2.2.1
  have hb4 := c1_strip_bwdMid 1 3 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1)
    (hbwdAt 4).2.2.2.1 (hbwdAt 4).2.1 (hbwdAt 4).2.2.2.2.1 (hbwdAt 4).2.2.1
  have hb5 := c1_strip_bwdMid 2 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0)
    (hbwdAt 5).2.2.2.1 (hbwdAt 5).2.1 (hbwdAt 5).2.2.2.2.1 (hbwdAt 5).2.2.1
  have hb6 := c1_strip_bwdLast (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6)
    (hbwdAt 6).2.2.2.1 (hbwdAt 6).2.1 (hbwdAt 6).2.2.2.2.1 (hbwdAt 6).2.2.1
  have hall := strip_chain_start hblk1 (strip_chain_cons hz1 (strip_chain_cons hz2
    (strip_chain_cons hz3 (strip_chain_cons hz4 (strip_chain_cons hz5
    (strip_chain_cons hsg1 (strip_chain_cons hb1 (strip_chain_cons hb2
    (strip_chain_cons hb3 (strip_chain_cons hb4 (strip_chain_cons hb5
    (strip_chain_cons hb6 (strip_chain_cons hw64 htail)))))))))))))
  rw [c1_trace_split (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) M, hall]
  have hch := ecdh4ChainOf_eq inp M
  dsimp only at hch
  rw [hch, chainIoOps_ecdh4_shape]
  refine congrArg (· ++ _) (congrArg (fun g => (blkStage12Z0.ops 1).map (·.toBioIoOp (mkTokVal g)))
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

/-- **Core 1 Stripped IO-Op Match (`core1_stripPureOps`):**
Stripping pure instructions from `core1FullTrace inp` yields `chainIoOps (ecdh4Chain inp) 1`. -/
theorem core1_stripPureOps (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    stripPureOps (core1FullTrace inp) = chainIoOps (ecdh4Chain inp) 1 := by
  have htr : core1FullTrace inp =
      core1FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
        (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
          (ecdh4WordsVal inp.2.2)) := rfl
  have hch : ecdh4Chain inp =
      ecdh4ChainOf inp
        (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
          (ecdh4WordsVal inp.2.2)) := rfl
  rw [htr, hch]
  apply mkEcdh4ModelAux_elim_ext 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
    (ecdh4WordsVal inp.2.2)
    (fun M => stripPureOps (core1FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) M) =
      chainIoOps (ecdh4ChainOf inp M) 1)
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
  exact core1_stripPureOps_of inp M hV.1 hV.2.1 hV.2.2.1 hpxLt hs1Lt hs2Lt hfwd6Eq
    hinv8Lt hbwd7Eq htY0 hw64Eq hd1Bnd hxf hd2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
