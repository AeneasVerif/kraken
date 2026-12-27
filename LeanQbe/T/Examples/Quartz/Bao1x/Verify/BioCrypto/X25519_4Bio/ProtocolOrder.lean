/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolToks
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolFlags

/-!
# 4-Core X25519 Shape-Only Ordering Invariant & Unblocked Wave (`ProtocolOrder`)

Constructs:
1. Closed-form token indexing and prefix push/pop counts for `x4Toks cid` across all 5 phases
   (Init, 255 Montgomery ladder rounds, Fin+SafeGCD Init, 19 SafeGCD rounds, Last+Output).
2. `x4TokOrder : TokOrderSpec ⟨8, 8, 0, 0⟩ x4Toks` proving arbitrary-interleaving FIFO mutual
   exclusion, exact stream-index matching, and exact 11-bit event coherence via a verified
   local-window causal-bound decision procedure (`decide` over 6 finite windows).
3. `x4IoWave : List CoreId` + `x4IoWave_unblocked` + `x4IoWave_reaches_c0_end` + final FIFO2/3
   output slice extraction.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Phase Lengths, Base-0 Templates & Prefix Push/Pop Tables -/

@[expose] public section

/-- Initial FIFO preload lengths: 8 words of `k` in FIFO0, 8 words of `u` in FIFO1. -/
def x4InitFifoLens : Vec4 Nat := ⟨8, 8, 0, 0⟩

/-- Per-core token length of `initToks`. -/
def x4L (cid : CoreId) : Nat :=
  match cid.val with | 0 => 41 | 1 => 9 | 2 => 8 | _ => 8

/-- Per-core token length of one Montgomery ladder round (`ladRoundToks`). -/
def x4R (cid : CoreId) : Nat :=
  match cid.val with | 0 => 74 | 1 => 61 | 2 => 73 | _ => 89

/-- Per-core starting token index of ladder round `r` (`0 ≤ r ≤ 255`). -/
def x4LadStart (cid : CoreId) (r : Nat) : Nat := x4L cid + x4R cid * r

/-- Per-core starting token index of `finInitToks`. -/
def x4FinStart (cid : CoreId) : Nat := x4LadStart cid 255

/-- Per-core token length of `finInitToks`. -/
def x4FinLen (cid : CoreId) : Nat :=
  match cid.val with | 0 => 34 | 1 => 38 | 2 => 16 | _ => 16

/-- Per-core starting token index of `sgLoopToks`. -/
def x4SgStart (cid : CoreId) : Nat := x4FinStart cid + x4FinLen cid

/-- Per-core token length of one interior SafeGCD round (`r < 18`). -/
def x4SgR (cid : CoreId) : Nat :=
  match cid.val with | 0 => 13 | 1 => 12 | 2 => 12 | _ => 0

/-- Per-core starting token index of SafeGCD round `r` (`0 ≤ r ≤ 18`). -/
def x4SgPos (cid : CoreId) (r : Nat) : Nat := x4SgStart cid + x4SgR cid * r

/-- Per-core starting token index of `sgLastToks`. -/
def x4LastStart (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => x4SgStart 0 + 19 * 13
  | 1 => x4SgStart 1 + 18 * 12 + 7
  | 2 => x4SgStart 2 + 19 * 12
  | _ => x4SgStart 3

/-- Per-core token length of `sgLastToks`. -/
def x4LastLen (cid : CoreId) : Nat :=
  match cid.val with | 0 => 39 | 1 => 3 | 2 => 10 | _ => 0

/-- Total IO token count of `x4Toks cid`. -/
def x4TotLen (cid : CoreId) : Nat := x4LastStart cid + x4LastLen cid

end

@[expose] public section

/-- Shift a single `IoTok`'s FIFO stream index by `b : Vec4 Nat`. -/
def shiftTok (b : Vec4 Nat) : IoTok → IoTok
  | .push f i => .push f (b.get f + i)
  | .pushAny f i => .pushAny f (b.get f + i)
  | .pop f i => .pop f (b.get f + i)
  | t => t

theorem countTokPush_map_shiftTok (b : Vec4 Nat) (f : FifoId) (ts : List IoTok) :
    countTokPush f (ts.map (shiftTok b)) = countTokPush f ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih => cases t <;> simp [shiftTok, countTokPush, ih]

theorem countTokPop_map_shiftTok (b : Vec4 Nat) (f : FifoId) (ts : List IoTok) :
    countTokPop f (ts.map (shiftTok b)) = countTokPop f ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih => cases t <;> simp [shiftTok, countTokPop, ih]

theorem countTokPush_take_map_shiftTok (b : Vec4 Nat) (f : FifoId) (ts : List IoTok)
    (k : Nat) :
    countTokPush f ((ts.map (shiftTok b)).take k) = countTokPush f (ts.take k) := by
  rw [← List.map_take, countTokPush_map_shiftTok]

theorem countTokPop_take_map_shiftTok (b : Vec4 Nat) (f : FifoId) (ts : List IoTok)
    (k : Nat) :
    countTokPop f ((ts.map (shiftTok b)).take k) = countTokPop f (ts.take k) := by
  rw [← List.map_take, countTokPop_map_shiftTok]

/-- Base-0 template for one ladder round (`p = 0` for even `iter`, `p = 1` for odd `iter`). -/
def ladTpl (p : Nat) (cid : CoreId) : List IoTok :=
  ladRoundToks p ⟨0, 0, 0, 0⟩ cid

/-- Base-0 template for `finInitToks`. -/
def finTpl (cid : CoreId) : List IoTok :=
  match cid.val with
  | 0 => altPushPop 2 0 0 0 8 ++ [.evClr 128#24, .evSet 1024#24] ++ popRange 0 8 8 ++
      pushRange 1 8 8
  | 1 => altPushPop 3 1 0 0 8 ++ [.evWait 1024#32] ++ pushRange 0 8 8 ++ popRange 1 8 8 ++
      pushRange 3 8 4 ++ [.evSet 256#24]
  | 2 => altPushPop 0 2 0 0 8
  | _ => altPopPush 3 1 0 0 8

/-- Base-0 template for one SafeGCD round (`lt18 = true` for `r < 18`, `false` for `r = 18`). -/
def sgTpl (lt18 : Bool) (cid : CoreId) : List IoTok :=
  match cid.val with
  | 0 =>
    [.push 1 0, .push 1 1, .push 2 0, .push 2 1,
     .push 1 2, .push 1 3, .push 2 2, .push 2 3,
     .pop 0 0, .evWait 512#32, .evClr 512#24, .pop 3 4, .evSet 128#24]
  | 1 =>
    [.pop 1 0, .pop 1 1, .push 0 0, .pop 1 2, .pop 1 3, .evWait 128#32, .evClr 128#24] ++
    if lt18 then pushRange 3 5 4 ++ [.evSet 256#24] else []
  | 2 =>
    [.evWait 256#32, .evClr 256#24] ++ popRange 3 0 4 ++
    [.pop 2 0, .pop 2 1, .push 3 4, .evSet 512#24, .pop 2 2, .pop 2 3]
  | _ => []

/-- Base-0 template for `sgLastToks`. -/
def lastTpl (cid : CoreId) : List IoTok :=
  match cid.val with
  | 0 =>
    [.push 1 0, .push 1 1, .push 2 0, .push 2 1, .pop 0 0] ++
    popRange 3 0 8 ++ pushRange 0 1 8 ++ popRange 0 1 8 ++ pushRange 2 2 8 ++
    [.pushAny 3 8, .halt]
  | 1 => [.pop 1 0, .pop 1 1, .push 0 0]
  | 2 => [.pop 2 0, .pop 2 1] ++ pushRange 3 0 8
  | _ => []

end

private theorem pushRange_shift (b : Vec4 Nat) (f : FifoId) (off n : Nat) :
    (pushRange f off n).map (shiftTok b) = pushRange f (b.get f + off) n := by
  unfold pushRange
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, shiftTok, Nat.add_assoc]

private theorem popRange_shift (b : Vec4 Nat) (f : FifoId) (off n : Nat) :
    (popRange f off n).map (shiftTok b) = popRange f (b.get f + off) n := by
  unfold popRange
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, shiftTok, Nat.add_assoc]

private theorem altPushPop_shift (b : Vec4 Nat) (pf gf : FifoId) (po go n : Nat) :
    (altPushPop pf gf po go n).map (shiftTok b) =
      altPushPop pf gf (b.get pf + po) (b.get gf + go) n := by
  unfold altPushPop
  rw [List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, List.map_cons, List.map_nil, shiftTok, Nat.add_assoc]

private theorem altPopPush_shift (b : Vec4 Nat) (gf pf : FifoId) (go po n : Nat) :
    (altPopPush gf pf go po n).map (shiftTok b) =
      altPopPush gf pf (b.get gf + go) (b.get pf + po) n := by
  unfold altPopPush
  rw [List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, List.map_cons, List.map_nil, shiftTok, Nat.add_assoc]

public section

theorem fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

theorem fid0_val : (0 : Fin 4).val = 0 := rfl
theorem fid1_val : (1 : Fin 4).val = 1 := rfl
theorem fid2_val : (2 : Fin 4).val = 2 := rfl
theorem fid3_val : (3 : Fin 4).val = 3 := rfl

theorem ladRoundToks_eq_shift (iter : Nat) (b : Vec4 Nat) (cid : CoreId) :
    ladRoundToks iter b cid = (ladTpl iter cid).map (shiftTok b) := by
  rcases b with ⟨b0, b1, b2, b3⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · simp only [ladTpl, ladRoundToks, fid0_val, List.map_append, List.map_cons, List.map_nil,
      shiftTok, altPushPop_shift, pushRange_shift, popRange_shift, Vec4.get, fid1_val, fid2_val,
      fid3_val, Nat.add_zero]
  · simp only [ladTpl, ladRoundToks, fid1_val, List.map_append, List.map_cons, List.map_nil,
      shiftTok, altPushPop_shift, pushRange_shift, popRange_shift, Vec4.get, fid0_val, fid3_val,
      Nat.add_zero]
  · simp only [ladTpl, ladRoundToks, fid2_val, List.map_append, List.map_cons, List.map_nil,
      shiftTok, altPushPop_shift, pushRange_shift, popRange_shift, Vec4.get, fid0_val, fid1_val,
      fid3_val, Nat.add_zero]
  · simp only [ladTpl, ladRoundToks, fid3_val, List.map_append, List.map_cons, List.map_nil,
      shiftTok, altPushPop_shift, pushRange_shift, popRange_shift, Vec4.get, fid0_val, fid1_val,
      fid2_val, Nat.add_zero]

theorem finInitToks_eq_shift (cid : CoreId) :
    finInitToks cid = (finTpl cid).map (shiftTok x4BaseFin) := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
    simp only [finInitToks, finTpl, fid0_val, fid1_val, fid2_val, fid3_val, List.map_append,
      List.map_cons, List.map_nil, shiftTok, altPushPop_shift, altPopPush_shift, pushRange_shift,
      popRange_shift, Vec4.get, Nat.add_zero]

theorem sgRoundToks_eq_shift (r : Nat) (cid : CoreId) :
    sgRoundToks r cid =
      (sgTpl (decide (r < 18)) cid).map
        (shiftTok ⟨(x4BaseSg r).e0, (x4BaseSg r).e1, (x4BaseSg r).e2, (x4BaseSg r).e3 - 4⟩) := by
  have hge4 : 4 ≤ (x4BaseSg r).e3 := by
    simp only [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad]
    omega
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · simp only [sgRoundToks, sgTpl, fid0_val, fid1_val, fid2_val, fid3_val, List.map_cons,
      List.map_nil, shiftTok, Vec4.get, Nat.add_zero]
    have h4 : (x4BaseSg r).e3 - 4 + 4 = (x4BaseSg r).e3 := by omega
    rw [h4]
  · by_cases h18 : r < 18
    · simp only [sgRoundToks, sgTpl, fid0_val, fid1_val, fid3_val, h18, ↓reduceIte,
        decide_true, List.map_append, List.map_cons, List.map_nil, shiftTok, pushRange_shift,
        Vec4.get, Nat.add_zero]
      have h5 : (x4BaseSg r).e3 - 4 + 5 = (x4BaseSg r).e3 + 1 := by omega
      rw [h5]
    · simp only [sgRoundToks, sgTpl, fid0_val, fid1_val, h18, ↓reduceIte, decide_false,
        Bool.false_eq_true, List.map_append, List.map_cons, List.map_nil, shiftTok, Vec4.get,
        Nat.add_zero]
  · simp only [sgRoundToks, sgTpl, fid2_val, fid3_val, List.map_append,
      List.map_cons, List.map_nil, shiftTok, popRange_shift, Vec4.get, Nat.add_zero]
    have h4 : (x4BaseSg r).e3 - 4 + 4 = (x4BaseSg r).e3 := by omega
    rw [h4]
  · rfl

theorem sgLastToks_eq_shift (cid : CoreId) :
    sgLastToks cid = (lastTpl cid).map (shiftTok x4BaseLast) := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
    simp only [sgLastToks, lastTpl, fid0_val, fid1_val, fid2_val, fid3_val, List.map_append,
      List.map_cons, List.map_nil, shiftTok, pushRange_shift, popRange_shift, Vec4.get,
      Nat.add_zero]

theorem initToks_len (cid : CoreId) : (initToks cid).length = x4L cid := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem ladTpl_len (p : Nat) (cid : CoreId) : (ladTpl p cid).length = x4R cid := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
    (simp [ladTpl, ladRoundToks, x4R, altPushPop, pushRange, popRange]; rfl)

theorem ladLoopToks_len (n r : Nat) (cid : CoreId) :
    (ladLoopToks n r cid).length = x4R cid * n := by
  induction n generalizing r with
  | zero => simp [ladLoopToks]
  | succ m ih =>
    rw [ladLoopToks, List.length_append, ladRoundToks_eq_shift, List.length_map, ladTpl_len, ih,
      Nat.mul_succ, Nat.add_comm]

theorem finInitToks_len (cid : CoreId) : (finInitToks cid).length = x4FinLen cid := by
  rw [finInitToks_eq_shift, List.length_map]
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem sgRoundToks_len (r : Nat) (cid : CoreId) :
    (sgRoundToks r cid).length =
      if r < 18 then x4SgR cid else match cid.val with | 0 => 13 | 1 => 7 | 2 => 12 | _ => 0 := by
  rw [sgRoundToks_eq_shift, List.length_map]
  by_cases h18 : r < 18
  · simp only [h18, ↓reduceIte, decide_true]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  · simp only [h18, ↓reduceIte, decide_false]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem sgLoopToks_len (n : Nat) (hn : n ≤ 19) (cid : CoreId) :
    (sgLoopToks n cid).length =
      if n ≤ 18 then x4SgR cid * n else x4LastStart cid - x4SgStart cid := by
  induction n with
  | zero => simp [sgLoopToks]
  | succ m ih =>
    rw [sgLoopToks, List.length_append, ih (by omega), sgRoundToks_len]
    by_cases h18 : m < 18
    · simp only [h18, ↓reduceIte, show m ≤ 18 by omega, show m + 1 ≤ 18 by omega, Nat.mul_succ]
    · have hm : m = 18 := by omega
      subst hm
      simp only [show ¬(18 < 18) by decide, show (18 ≤ 18) by decide, show ¬(19 ≤ 18) by decide,
        ↓reduceIte]
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem sgLastToks_len (cid : CoreId) : (sgLastToks cid).length = x4LastLen cid := by
  rw [sgLastToks_eq_shift, List.length_map]
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem x4Toks_length (cid : CoreId) : (x4Toks cid).length = x4TotLen cid := by
  simp only [x4Toks, List.length_append, initToks_len, ladLoopToks_len, finInitToks_len,
    sgLoopToks_len 19 (Nat.le_refl 19), sgLastToks_len]
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

end

/-! ## 2. Fast Prefix Push/Pop Counts Across All 5 Phases -/

@[expose] public section

/-- Push count of `initToks cid` to `fid`. -/
def initPushTot (cid : CoreId) (fid : FifoId) : Nat := countTokPush fid (initToks cid)
/-- Pop count of `initToks cid` from `fid`. -/
def initPopTot (cid : CoreId) (fid : FifoId) : Nat := countTokPop fid (initToks cid)
/-- Push count of one ladder round of `cid` to `fid` (independent of parity!). -/
def ladPushTot (cid : CoreId) (fid : FifoId) : Nat := countTokPush fid (ladTpl 0 cid)
/-- Pop count of one ladder round of `cid` from `fid` (independent of parity!). -/
def ladPopTot (cid : CoreId) (fid : FifoId) : Nat := countTokPop fid (ladTpl 0 cid)
/-- Push count of `finInitToks cid` to `fid`. -/
def finPushTot (cid : CoreId) (fid : FifoId) : Nat := countTokPush fid (finTpl cid)
/-- Pop count of `finInitToks cid` from `fid`. -/
def finPopTot (cid : CoreId) (fid : FifoId) : Nat := countTokPop fid (finTpl cid)
/-- Push count of one interior SafeGCD round (`r < 18`) of `cid` to `fid`. -/
def sgPushTot (cid : CoreId) (fid : FifoId) : Nat := countTokPush fid (sgTpl true cid)
/-- Pop count of one interior SafeGCD round (`r < 18`) of `cid` from `fid`. -/
def sgPopTot (cid : CoreId) (fid : FifoId) : Nat := countTokPop fid (sgTpl true cid)
/-- Push count of SafeGCD round 18 of `cid` to `fid`. -/
def sg18PushTot (cid : CoreId) (fid : FifoId) : Nat := countTokPush fid (sgTpl false cid)
/-- Pop count of SafeGCD round 18 of `cid` from `fid`. -/
def sg18PopTot (cid : CoreId) (fid : FifoId) : Nat := countTokPop fid (sgTpl false cid)

theorem ladTpl_push_parity (p : Nat) (cid : CoreId) (fid : FifoId) (k : Nat) :
    countTokPush fid ((ladTpl p cid).take k) = countTokPush fid ((ladTpl 0 cid).take k) := by
  have hSame : ∀ (l1 l2 : List IoTok),
      l1.map (fun t => match t with | .push f _ | .pushAny f _ => some f | _ => none) =
      l2.map (fun t => match t with | .push f _ | .pushAny f _ => some f | _ => none) →
      ∀ n, countTokPush fid (l1.take n) = countTokPush fid (l2.take n) := by
    intro l1 l2 h
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => intro _; rfl
      | cons _ _ => simp at h
    | cons x xs ih =>
      cases l2 with
      | nil => simp at h
      | cons y ys =>
        intro n
        cases n with
        | zero => rfl
        | succ m =>
          simp only [List.map_cons, List.cons.injEq] at h
          simp only [List.take_succ_cons]
          have htl := ih ys h.2 m
          cases x <;> cases y <;> simp only [countTokPush, htl] at *
          all_goals try (simp only [Option.some.injEq] at h; rw [h.1])
          all_goals try cases h.1
  refine hSame (ladTpl p cid) (ladTpl 0 cid) ?_ k
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
    simp [ladTpl, ladRoundToks, altPushPop, pushRange, popRange]

theorem ladTpl_pop_parity (p : Nat) (cid : CoreId) (fid : FifoId) (k : Nat) :
    countTokPop fid ((ladTpl p cid).take k) = countTokPop fid ((ladTpl 0 cid).take k) := by
  have hSame : ∀ (l1 l2 : List IoTok),
      l1.map (fun t => match t with | .pop f _ => some f | _ => none) =
      l2.map (fun t => match t with | .pop f _ => some f | _ => none) →
      ∀ n, countTokPop fid (l1.take n) = countTokPop fid (l2.take n) := by
    intro l1 l2 h
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => intro _; rfl
      | cons _ _ => simp at h
    | cons x xs ih =>
      cases l2 with
      | nil => simp at h
      | cons y ys =>
        intro n
        cases n with
        | zero => rfl
        | succ m =>
          simp only [List.map_cons, List.cons.injEq] at h
          simp only [List.take_succ_cons]
          have htl := ih ys h.2 m
          cases x <;> cases y <;> simp only [countTokPop, htl] at *
          all_goals try (simp only [Option.some.injEq] at h; rw [h.1])
          all_goals try cases h.1
  refine hSame (ladTpl p cid) (ladTpl 0 cid) ?_ k
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
    simp [ladTpl, ladRoundToks, altPushPop, pushRange, popRange]

theorem countTokPush_ladLoop_all (n r : Nat) (cid : CoreId) (fid : FifoId) :
    countTokPush fid (ladLoopToks n r cid) = ladPushTot cid fid * n := by
  induction n generalizing r with
  | zero => simp [ladLoopToks, countTokPush]
  | succ m ih =>
    rw [ladLoopToks, countTokPush_append, ladRoundToks_eq_shift, countTokPush_map_shiftTok, ih]
    have h := ladTpl_push_parity m cid fid (ladTpl m cid).length
    rw [List.take_length,
      List.take_of_length_le (by rw [ladTpl_len, ladTpl_len]; exact Nat.le_refl _)] at h
    rw [h, ← ladPushTot, Nat.mul_succ, Nat.add_comm]

theorem countTokPop_ladLoop_all (n r : Nat) (cid : CoreId) (fid : FifoId) :
    countTokPop fid (ladLoopToks n r cid) = ladPopTot cid fid * n := by
  induction n generalizing r with
  | zero => simp [ladLoopToks, countTokPop]
  | succ m ih =>
    rw [ladLoopToks, countTokPop_append, ladRoundToks_eq_shift, countTokPop_map_shiftTok, ih]
    have h := ladTpl_pop_parity m cid fid (ladTpl m cid).length
    rw [List.take_length,
      List.take_of_length_le (by rw [ladTpl_len, ladTpl_len]; exact Nat.le_refl _)] at h
    rw [h, ← ladPopTot, Nat.mul_succ, Nat.add_comm]

theorem countTokPush_ladLoop_take (n r0 : Nat) (cid : CoreId) (fid : FifoId)
    (r loc : Nat) (hr : r < n) (hloc : loc ≤ x4R cid) :
    countTokPush fid ((ladLoopToks n r0 cid).take (x4R cid * r + loc)) =
      ladPushTot cid fid * r + countTokPush fid ((ladTpl 0 cid).take loc) := by
  induction n generalizing r0 r with
  | zero => omega
  | succ m ih =>
    rw [ladLoopToks]
    have hlen : (ladRoundToks m (x4BaseLad r0) cid).length = x4R cid := by
      rw [ladRoundToks_eq_shift, List.length_map, ladTpl_len]
    cases r with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [List.take_append_of_le_length (by rw [hlen]; exact hloc),
        ladRoundToks_eq_shift, countTokPush_take_map_shiftTok, ladTpl_push_parity]
    | succ r' =>
      rw [List.take_append]
      have hge : x4R cid ≤ x4R cid * (r' + 1) + loc := by rw [Nat.mul_succ]; omega
      rw [List.take_of_length_le (hlen ▸ hge), countTokPush_append, hlen,
        show x4R cid * (r' + 1) + loc - x4R cid = x4R cid * r' + loc by rw [Nat.mul_succ]; omega,
        ih (r0 + 1) r' (by omega)]
      rw [ladRoundToks_eq_shift, countTokPush_map_shiftTok]
      have h := ladTpl_push_parity m cid fid (ladTpl m cid).length
      rw [List.take_length,
        List.take_of_length_le (by rw [ladTpl_len, ladTpl_len]; exact Nat.le_refl _)] at h
      rw [h, ← ladPushTot, Nat.mul_succ]; omega

theorem countTokPop_ladLoop_take (n r0 : Nat) (cid : CoreId) (fid : FifoId)
    (r loc : Nat) (hr : r < n) (hloc : loc ≤ x4R cid) :
    countTokPop fid ((ladLoopToks n r0 cid).take (x4R cid * r + loc)) =
      ladPopTot cid fid * r + countTokPop fid ((ladTpl 0 cid).take loc) := by
  induction n generalizing r0 r with
  | zero => omega
  | succ m ih =>
    rw [ladLoopToks]
    have hlen : (ladRoundToks m (x4BaseLad r0) cid).length = x4R cid := by
      rw [ladRoundToks_eq_shift, List.length_map, ladTpl_len]
    cases r with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [List.take_append_of_le_length (by rw [hlen]; exact hloc),
        ladRoundToks_eq_shift, countTokPop_take_map_shiftTok, ladTpl_pop_parity]
    | succ r' =>
      rw [List.take_append]
      have hge : x4R cid ≤ x4R cid * (r' + 1) + loc := by rw [Nat.mul_succ]; omega
      rw [List.take_of_length_le (hlen ▸ hge), countTokPop_append, hlen,
        show x4R cid * (r' + 1) + loc - x4R cid = x4R cid * r' + loc by rw [Nat.mul_succ]; omega,
        ih (r0 + 1) r' (by omega)]
      rw [ladRoundToks_eq_shift, countTokPop_map_shiftTok]
      have h := ladTpl_pop_parity m cid fid (ladTpl m cid).length
      rw [List.take_length,
        List.take_of_length_le (by rw [ladTpl_len, ladTpl_len]; exact Nat.le_refl _)] at h
      rw [h, ← ladPopTot, Nat.mul_succ]; omega

theorem ladLoopToks_getElem (n r0 : Nat) (cid : CoreId) (r loc : Nat)
    (hr : r < n) (hloc : loc < x4R cid)
    (hk : x4R cid * r + loc < (ladLoopToks n r0 cid).length) :
    (ladLoopToks n r0 cid)[x4R cid * r + loc]'hk =
      shiftTok (x4BaseLad (r0 + r))
        ((ladTpl (n - 1 - r) cid)[loc]'(by rw [ladTpl_len]; exact hloc)) := by
  induction n generalizing r0 r with
  | zero => omega
  | succ m ih =>
    have hlen : (ladRoundToks m (x4BaseLad r0) cid).length = x4R cid := by
      rw [ladRoundToks_eq_shift, List.length_map, ladTpl_len]
    cases r with
    | zero =>
      have h1 : loc < (ladRoundToks m (x4BaseLad r0) cid).length := by rw [hlen]; exact hloc
      simp only [ladLoopToks, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.sub_zero] at hk ⊢
      rw [List.getElem_append_left h1]
      simp only [ladRoundToks_eq_shift, List.getElem_map, Nat.add_sub_cancel]
    | succ r' =>
      have hge : (ladRoundToks m (x4BaseLad r0) cid).length ≤ x4R cid * (r' + 1) + loc := by
        rw [hlen, Nat.mul_succ]; omega
      have hsub : x4R cid * (r' + 1) + loc - (ladRoundToks m (x4BaseLad r0) cid).length =
          x4R cid * r' + loc := by rw [hlen, Nat.mul_succ]; omega
      have hk' : x4R cid * r' + loc < (ladLoopToks m (r0 + 1) cid).length := by
        rw [ladLoopToks_len]
        have hlt1 : r' + 1 ≤ m := by omega
        have hmul : x4R cid * (r' + 1) ≤ x4R cid * m := Nat.mul_le_mul_left _ hlt1
        rw [Nat.mul_succ] at hmul; omega
      simp only [ladLoopToks] at hk ⊢
      rw [List.getElem_append_right hge]
      have hget : (ladLoopToks m (r0 + 1) cid)[x4R cid * (r' + 1) + loc -
          (ladRoundToks m (x4BaseLad r0) cid).length]'(by rw [hsub]; exact hk') =
          (ladLoopToks m (r0 + 1) cid)[x4R cid * r' + loc]'hk' := by
        congr 1
      rw [hget, ih (r0 + 1) r' (by omega) hk']
      have ha1 : r0 + 1 + r' = r0 + (r' + 1) := by omega
      have ha2 : m - 1 - r' = m + 1 - 1 - (r' + 1) := by omega
      simp only [ha1, ha2]

theorem countTokPush_sgLoop_all (n : Nat) (hn : n ≤ 19) (cid : CoreId) (fid : FifoId) :
    countTokPush fid (sgLoopToks n cid) =
      if n ≤ 18 then sgPushTot cid fid * n else sgPushTot cid fid * 18 + sg18PushTot cid fid := by
  induction n with
  | zero => simp [sgLoopToks, countTokPush]
  | succ m ih =>
    rw [sgLoopToks, countTokPush_append, ih (by omega), sgRoundToks_eq_shift,
      countTokPush_map_shiftTok]
    by_cases h18 : m < 18
    · simp only [h18, decide_true, show m ≤ 18 by omega, show m + 1 ≤ 18 by omega, ↓reduceIte]
      change sgPushTot cid fid * m + sgPushTot cid fid = sgPushTot cid fid * (m + 1)
      rw [Nat.mul_succ]
    · have hm : m = 18 := by omega
      subst hm
      simp only [show ¬(18 < 18) by decide, decide_false, show (18 ≤ 18) by decide,
        show ¬(19 ≤ 18) by decide, ↓reduceIte]
      rfl

theorem countTokPop_sgLoop_all (n : Nat) (hn : n ≤ 19) (cid : CoreId) (fid : FifoId) :
    countTokPop fid (sgLoopToks n cid) =
      if n ≤ 18 then sgPopTot cid fid * n else sgPopTot cid fid * 18 + sg18PopTot cid fid := by
  induction n with
  | zero => simp [sgLoopToks, countTokPop]
  | succ m ih =>
    rw [sgLoopToks, countTokPop_append, ih (by omega), sgRoundToks_eq_shift,
      countTokPop_map_shiftTok]
    by_cases h18 : m < 18
    · simp only [h18, decide_true, show m ≤ 18 by omega, show m + 1 ≤ 18 by omega, ↓reduceIte]
      change sgPopTot cid fid * m + sgPopTot cid fid = sgPopTot cid fid * (m + 1)
      rw [Nat.mul_succ]
    · have hm : m = 18 := by omega
      subst hm
      simp only [show ¬(18 < 18) by decide, decide_false, show (18 ≤ 18) by decide,
        show ¬(19 ≤ 18) by decide, ↓reduceIte]
      rfl

theorem sgLoopToks_split (r : Nat) (hr : r < 19) (cid : CoreId) :
    ∃ suf, sgLoopToks 19 cid = sgLoopToks r cid ++ sgRoundToks r cid ++ suf := by
  have h : ∀ n, r < n → n ≤ 19 →
      ∃ suf, sgLoopToks n cid = sgLoopToks r cid ++ sgRoundToks r cid ++ suf := by
    intro n; induction n with
    | zero => intro hlt; omega
    | succ m ih =>
      intro hlt hle
      by_cases heq : r = m
      · subst heq; exact ⟨[], by simp [sgLoopToks]⟩
      · obtain ⟨suf, hs⟩ := ih (by omega) (by omega)
        exact ⟨suf ++ sgRoundToks m cid, by simp only [sgLoopToks, hs, List.append_assoc]⟩
  exact h 19 hr (Nat.le_refl 19)

end

/-! ## 3. Global Causal Invariant & 11-Bit Event State -/

@[expose] public section

/-- Upper-bound invariant on per-core IO token progress `q`. -/
def X4Bounds (q : Vec4 Nat) : Prop :=
  q.e0 ≤ x4TotLen 0 ∧ q.e1 ≤ x4TotLen 1 ∧ q.e2 ≤ x4TotLen 2 ∧ q.e3 ≤ x4TotLen 3

/-- Exact causal ordering invariant across all 5 phases (`Init`, 255 Ladder rounds, `FinInit`,
    19 SafeGCD rounds, `SgLast`). -/
def X4Causal (q : Vec4 Nat) : Prop :=
  -- Init edges
  (1 ≤ q.e1 → 17 ≤ q.e0) ∧
  (9 ≤ q.e1 → 41 ≤ q.e0) ∧
  (9 ≤ q.e2 → 42 ≤ q.e0) ∧
  (9 ≤ q.e3 → 10 ≤ q.e1) ∧
  -- 255 Ladder rounds
  (∀ r, r < 255 →
    (x4LadStart 0 r + 17 ≤ q.e0 → x4LadStart 2 r + 16 ≤ q.e2) ∧
    (x4LadStart 1 r + 17 ≤ q.e1 → x4LadStart 3 r + 16 ≤ q.e3) ∧
    (x4LadStart 3 r + 17 ≤ q.e3 → x4LadStart 1 r + 16 ≤ q.e1) ∧
    (x4LadStart 1 r + 18 ≤ q.e1 → x4LadStart 0 r + 18 ≤ q.e0) ∧
    (x4LadStart 3 r + 18 ≤ q.e3 → x4LadStart 0 r + 18 ≤ q.e0) ∧
    (x4LadStart 0 r + 19 ≤ q.e0 → x4LadStart 1 r + 19 ≤ q.e1) ∧
    (x4LadStart 2 r + 18 ≤ q.e2 → x4LadStart 3 r + 19 ≤ q.e3) ∧
    (x4LadStart 3 r + 34 ≤ q.e3 → x4LadStart 2 r + 32 ≤ q.e2) ∧
    (x4LadStart 0 r + 35 ≤ q.e0 → x4LadStart 3 r + 35 ≤ q.e3) ∧
    (x4LadStart 1 r + 35 ≤ q.e1 → x4LadStart 3 r + 35 ≤ q.e3) ∧
    (x4LadStart 2 r + 41 ≤ q.e2 → x4LadStart 0 r + 43 ≤ q.e0) ∧
    (x4LadStart 1 r + 59 ≤ q.e1 → x4LadStart 0 r + 51 ≤ q.e0) ∧
    (x4LadStart 2 r + 42 ≤ q.e2 → x4LadStart 1 r + 60 ≤ q.e1) ∧
    (x4LadStart 3 r + 44 ≤ q.e3 → x4LadStart 2 r + 43 ≤ q.e2) ∧
    (x4LadStart 3 r + 59 ≤ q.e3 → x4LadStart 2 r + 57 ≤ q.e2) ∧
    (x4LadStart 0 r + 60 ≤ q.e0 → x4LadStart 3 r + 63 ≤ q.e3) ∧
    (x4LadStart 3 r + 70 ≤ q.e3 → x4LadStart 0 r + 63 ≤ q.e0) ∧
    (x4LadStart 3 r + 83 ≤ q.e3 → x4LadStart 2 r + 72 ≤ q.e2) ∧
    (x4LadStart 3 r + 87 ≤ q.e3 → x4LadStart 0 r + 73 ≤ q.e0) ∧
    (x4LadStart 0 (r + 1) ≤ q.e0 → x4LadStart 3 (r + 1) ≤ q.e3) ∧
    (x4LadStart 1 (r + 1) ≤ q.e1 → x4LadStart 3 (r + 1) ≤ q.e3) ∧
    (x4LadStart 2 (r + 1) ≤ q.e2 → x4LadStart 3 (r + 1) ≤ q.e3) ∧
    (0 < r → x4LadStart 2 r + 1 ≤ q.e2 → x4LadStart 0 r + 1 ≤ q.e0) ∧
    (0 < r → x4LadStart 3 r + 1 ≤ q.e3 → x4LadStart 1 r + 1 ≤ q.e1)) ∧
  -- FinInit edges
  (x4FinStart 0 + 16 ≤ q.e0 → x4FinStart 2 + 15 ≤ q.e2) ∧
  (x4FinStart 1 + 16 ≤ q.e1 → x4FinStart 3 + 16 ≤ q.e3) ∧
  (x4FinStart 1 + 17 ≤ q.e1 → x4FinStart 0 + 18 ≤ q.e0) ∧
  (x4FinStart 0 + 26 ≤ q.e0 → x4FinStart 1 + 25 ≤ q.e1) ∧
  (x4FinStart 1 + 33 ≤ q.e1 → x4FinStart 0 + 34 ≤ q.e0) ∧
  (x4SgStart 2 + 1 ≤ q.e2 → x4SgStart 1 ≤ q.e1) ∧
  -- 19 SafeGCD rounds
  (∀ r, r < 19 →
    (0 < r → x4SgPos 2 r + 1 ≤ q.e2 → x4SgPos 1 (r - 1) + 12 ≤ q.e1) ∧
    (x4SgPos 1 r + 1 ≤ q.e1 → x4SgPos 0 r + 1 ≤ q.e0) ∧
    (x4SgPos 2 r + 7 ≤ q.e2 → x4SgPos 0 r + 3 ≤ q.e0) ∧
    (x4SgPos 0 r + 9 ≤ q.e0 → x4SgPos 1 r + 3 ≤ q.e1) ∧
    (x4SgPos 0 r + 10 ≤ q.e0 → x4SgPos 2 r + 10 ≤ q.e2) ∧
    (x4SgPos 1 r + 6 ≤ q.e1 → x4SgPos 0 r + 13 ≤ q.e0)) ∧
  -- SgLast edges
  (x4LastStart 1 + 1 ≤ q.e1 → x4LastStart 0 + 1 ≤ q.e0) ∧
  (x4LastStart 2 + 1 ≤ q.e2 → x4LastStart 0 + 3 ≤ q.e0) ∧
  (x4LastStart 0 + 5 ≤ q.e0 → x4LastStart 1 + 3 ≤ q.e1) ∧
  (x4LastStart 0 + 13 ≤ q.e0 → x4LastStart 2 + 10 ≤ q.e2)

/-- Exact deterministic value of event bit `b ∈ {0..10}` as a function of IO progress `q`. -/
def x4EvBit (q : Vec4 Nat) (b : Nat) : Bool :=
  match b with
  | 0 => decide (17 ≤ q.e0)
  | 10 => decide (x4FinStart 0 + 18 ≤ q.e0)
  | 1 =>
    if q.e3 < 8 then false
    else if x4FinStart 3 ≤ q.e3 then true
    else
      let r := (q.e3 - 8) / 89
      let loc := (q.e3 - 8) % 89
      decide (r % 2 = 1 ∧ loc < 88)
  | 2 =>
    if q.e3 < 8 then false
    else if x4FinStart 3 ≤ q.e3 then false
    else
      let r := (q.e3 - 8) / 89
      let loc := (q.e3 - 8) % 89
      decide (r % 2 = 0 ∧ 0 < r ∧ loc < 88)
  | 3 =>
    if q.e3 < 8 then false
    else if x4FinStart 3 ≤ q.e3 then true
    else
      let r := (q.e3 - 8) / 89
      let loc := (q.e3 - 8) % 89
      decide ((r % 2 = 0 ∧ 35 ≤ loc) ∨ (r % 2 = 1 ∧ loc < 88))
  | 4 =>
    if q.e3 < 8 then false
    else if x4FinStart 3 ≤ q.e3 then false
    else
      let r := (q.e3 - 8) / 89
      let loc := (q.e3 - 8) % 89
      decide ((r % 2 = 1 ∧ 35 ≤ loc) ∨ (r % 2 = 0 ∧ 0 < r ∧ loc < 88))
  | 5 =>
    if q.e3 < 8 then false
    else if x4FinStart 3 ≤ q.e3 then true
    else
      let r := (q.e3 - 8) / 89
      let loc := (q.e3 - 8) % 89
      decide ((r % 2 = 0 ∧ x4LadStart 1 r + 60 ≤ q.e1) ∨ (r % 2 = 1 ∧ loc < 88))
  | 6 =>
    if q.e3 < 8 then false
    else if x4FinStart 3 ≤ q.e3 then false
    else
      let r := (q.e3 - 8) / 89
      let loc := (q.e3 - 8) % 89
      decide ((r % 2 = 1 ∧ x4LadStart 1 r + 60 ≤ q.e1) ∨ (r % 2 = 0 ∧ 0 < r ∧ loc < 88))
  | 7 =>
    if q.e3 < 8 then decide (x4LadStart 0 0 + 18 ≤ q.e0)
    else if q.e3 < x4FinStart 3 then
      let r := (q.e3 - 8) / 89
      let loc := (q.e3 - 8) % 89
      decide ((r % 2 = 0 ∧ x4LadStart 0 r + 18 ≤ q.e0) ∨ (r % 2 = 1 ∧ loc < 88))
    else if q.e0 < x4SgStart 0 then
      decide (q.e0 < x4FinStart 0 + 17)
    else
      let c0Sets := min 19 ((q.e0 - x4SgStart 0) / 13)
      let c1Clrs :=
        if x4LastStart 1 ≤ q.e1 then 19
        else if q.e1 < x4SgStart 1 then 0
        else (q.e1 - x4SgStart 1) / 12 + if 7 ≤ (q.e1 - x4SgStart 1) % 12 then 1 else 0
      decide (c1Clrs < c0Sets)
  | 8 =>
    if q.e3 < 8 then false
    else if q.e3 < x4FinStart 3 then
      let r := (q.e3 - 8) / 89
      let loc := (q.e3 - 8) % 89
      decide ((r % 2 = 1 ∧ x4LadStart 0 r + 18 ≤ q.e0) ∨ (r % 2 = 0 ∧ 0 < r ∧ loc < 88))
    else
      let c1Sets :=
        if q.e1 < x4SgStart 1 then 0
        else if x4SgStart 1 + 18 * 12 ≤ q.e1 then 19
        else 1 + (q.e1 - x4SgStart 1) / 12
      let c2Clrs :=
        if q.e2 < x4SgStart 2 then 0
        else if x4LastStart 2 ≤ q.e2 then 19
        else (q.e2 - x4SgStart 2) / 12 + if 2 ≤ (q.e2 - x4SgStart 2) % 12 then 1 else 0
      decide (c2Clrs < c1Sets)
  | 9 =>
    let c2Sets :=
      if q.e2 < x4SgStart 2 then 0
      else if x4LastStart 2 ≤ q.e2 then 19
      else (q.e2 - x4SgStart 2) / 12 + if 10 ≤ (q.e2 - x4SgStart 2) % 12 then 1 else 0
    let c0Clrs :=
      if q.e0 < x4SgStart 0 then 0
      else if x4LastStart 0 ≤ q.e0 then 19
      else (q.e0 - x4SgStart 0) / 13 + if 11 ≤ (q.e0 - x4SgStart 0) % 13 then 1 else 0
    decide (c0Clrs < c2Sets)
  | _ => false

/-- Complete shape-level ordering invariant for `x25519_4bio`. -/
def X4OrdInv (q : Vec4 Nat) (ev : BitVec 24) : Prop :=
  X4Bounds q ∧ X4Causal q ∧ ∀ b, b < 11 → ev.getLsbD b = x4EvBit q b

end

/-! ## 4. Verified Local-Window Causal Bound Checker (`propBounds_sound`) -/

@[expose] public section

/-- Causal edge `(a, X, b, Y)` encoding `X ≤ q.get a → Y ≤ q.get b`. -/
abbrev CEdge := CoreId × Nat × CoreId × Nat

/-- One propagation pass of causal bounds over `edges` (strict `Vec4.mk` matching avoids lazy
    blowup). -/
def propStep : List CEdge → Vec4 Nat × Vec4 Nat → Vec4 Nat × Vec4 Nat
  | [], st => st
  | (a, X, b, Y) :: rest, (⟨l0, l1, l2, l3⟩, ⟨h0, h1, h2, h3⟩) =>
    let lo : Vec4 Nat := ⟨l0, l1, l2, l3⟩
    let hi : Vec4 Nat := ⟨h0, h1, h2, h3⟩
    let lo' := if X ≤ lo.get a && lo.get b < Y then lo.set b Y else lo
    let hi' := if hi.get b < Y && X - 1 < hi.get a then hi.set a (X - 1) else hi
    propStep rest (lo', hi')

/-- Run `n` passes of causal bound propagation (single pair state avoids kernel zeta-duplication).
    -/
def propBounds (edges : List CEdge) : Nat → Vec4 Nat × Vec4 Nat → Vec4 Nat × Vec4 Nat
  | 0, st => st
  | m + 1, st => propBounds edges m (propStep edges st)

private theorem propStep_sound (edges : List CEdge) (q : Vec4 Nat)
    (hE : ∀ e ∈ edges, e.2.1 ≤ q.get e.1 → e.2.2.2 ≤ q.get e.2.2.1)
    (lo hi : Vec4 Nat) (hlo : ∀ c, lo.get c ≤ q.get c) (hhi : ∀ c, q.get c ≤ hi.get c) :
    let r := propStep edges (lo, hi)
    (∀ c, r.1.get c ≤ q.get c) ∧ (∀ c, q.get c ≤ r.2.get c) := by
  induction edges generalizing lo hi with
  | nil => exact ⟨hlo, hhi⟩
  | cons e rest ih =>
    rcases e with ⟨a, X, b, Y⟩
    rcases lo with ⟨l0, l1, l2, l3⟩
    rcases hi with ⟨h0', h1', h2', h3'⟩
    have h0 := hE (a, X, b, Y) List.mem_cons_self
    have hR : ∀ e' ∈ rest, e'.2.1 ≤ q.get e'.1 → e'.2.2.2 ≤ q.get e'.2.2.1 :=
      fun e' hm => hE e' (List.mem_cons_of_mem _ hm)
    simp only [propStep]
    refine ih hR _ _ (fun c => ?_) (fun c => ?_)
    · by_cases hcond : (X ≤ (⟨l0, l1, l2, l3⟩ : Vec4 Nat).get a && (⟨l0, l1, l2,
        l3⟩ : Vec4 Nat).get b < Y) = true
      · simp only [hcond, ↓reduceIte]
        have hXa : X ≤ q.get a :=
          Nat.le_trans (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).1) (hlo a)
        by_cases hcb : c = b
        · subst hcb; rw [Vec4.get_set_same]; exact h0 hXa
        · rw [Vec4.get_set_of_ne _ (Ne.symm hcb)]; exact hlo c
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]; exact hlo c
    · by_cases hcond : ((⟨h0', h1', h2', h3'⟩ : Vec4 Nat).get b < Y && X - 1 < (⟨h0', h1', h2',
        h3'⟩ : Vec4 Nat).get a) = true
      · simp only [hcond, ↓reduceIte]
        have hltb : q.get b < Y :=
          Nat.lt_of_le_of_lt (hhi b) (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).1)
        have hltX : q.get a < X :=
          Classical.byContradiction fun hge =>
            absurd (h0 (Nat.le_of_not_lt hge)) (Nat.not_le_of_gt hltb)
        by_cases hca : c = a
        · subst hca; rw [Vec4.get_set_same]; omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hca)]; exact hhi c
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]; exact hhi c

private theorem propBounds_sound (edges : List CEdge) (q : Vec4 Nat)
    (hE : ∀ e ∈ edges, e.2.1 ≤ q.get e.1 → e.2.2.2 ≤ q.get e.2.2.1)
    (n : Nat) (st : Vec4 Nat × Vec4 Nat)
    (hlo : ∀ c, st.1.get c ≤ q.get c) (hhi : ∀ c, q.get c ≤ st.2.get c) :
    let r := propBounds edges n st
    (∀ c, r.1.get c ≤ q.get c) ∧ (∀ c, q.get c ≤ r.2.get c) := by
  induction n generalizing st with
  | zero => exact ⟨hlo, hhi⟩
  | succ m ih =>
    have hs := propStep_sound edges q hE st.1 st.2 hlo hhi
    exact ih (propStep edges st) hs.1 hs.2

/-- Prefix-sum list of `countTokPush f (ts.take k)` for `0 ≤ k ≤ ts.length` (zero `++`!). -/
def pushListAux (f : FifoId) (acc : Nat) : List IoTok → List Nat
  | [] => [acc]
  | t :: rest =>
    let d := match t with | .push f' _ | .pushAny f' _ => if f' = f then 1 else 0 | _ => 0
    acc :: pushListAux f (acc + d) rest

def pushArr (f : FifoId) (ts : List IoTok) : List Nat := pushListAux f 0 ts

/-- Prefix-sum list of `countTokPop f (ts.take k)` for `0 ≤ k ≤ ts.length` (zero `++`!). -/
def popListAux (f : FifoId) (acc : Nat) : List IoTok → List Nat
  | [] => [acc]
  | t :: rest =>
    let d := match t with | .pop f' _ => if f' = f then 1 else 0 | _ => 0
    acc :: popListAux f (acc + d) rest

def popArr (f : FifoId) (ts : List IoTok) : List Nat := popListAux f 0 ts

private theorem pushListAux_getD (f : FifoId) (acc : Nat) (ts : List IoTok) :
    ∀ k, k ≤ ts.length → (pushListAux f acc ts).getD k 0 = acc + countTokPush f (ts.take k) := by
  induction ts generalizing acc with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [pushListAux, countTokPush]
  | cons t rest ih =>
    intro k hk
    cases k with
    | zero => simp [pushListAux, countTokPush]
    | succ k' =>
      have hk' : k' ≤ rest.length := by simp only [List.length_cons] at hk; omega
      simp only [pushListAux, List.getD_cons_succ, ih _ k' hk']
      cases t <;> simp [countTokPush] <;> omega

private theorem pushArr_getD (f : FifoId) (ts : List IoTok) {k : Nat} (hk : k ≤ ts.length) :
    (pushArr f ts).getD k 0 = countTokPush f (ts.take k) := by
  simpa only [pushArr, Nat.zero_add] using pushListAux_getD f 0 ts k hk

private theorem popListAux_getD (f : FifoId) (acc : Nat) (ts : List IoTok) :
    ∀ k, k ≤ ts.length → (popListAux f acc ts).getD k 0 = acc + countTokPop f (ts.take k) := by
  induction ts generalizing acc with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [popListAux, countTokPop]
  | cons t rest ih =>
    intro k hk
    cases k with
    | zero => simp [popListAux, countTokPop]
    | succ k' =>
      have hk' : k' ≤ rest.length := by simp only [List.length_cons] at hk; omega
      simp only [popListAux, List.getD_cons_succ, ih _ k' hk']
      cases t <;> simp [countTokPop] <;> omega

private theorem popArr_getD (f : FifoId) (ts : List IoTok) {k : Nat} (hk : k ≤ ts.length) :
    (popArr f ts).getD k 0 = countTokPop f (ts.take k) := by
  simpa only [popArr, Nat.zero_add] using popListAux_getD f 0 ts k hk

private theorem countTokPush_take_mono (f : FifoId) (ts : List IoTok) {a b : Nat} (h : a ≤ b) :
    countTokPush f (ts.take a) ≤ countTokPush f (ts.take b) := by
  have hsp : ts.take b = ts.take a ++ (ts.take b).drop a := by
    have h1 := (List.take_append_drop a (ts.take b)).symm
    rw [List.take_take, Nat.min_eq_left h] at h1
    exact h1
  rw [hsp, countTokPush_append]
  omega

private theorem countTokPop_take_mono (f : FifoId) (ts : List IoTok) {a b : Nat} (h : a ≤ b) :
    countTokPop f (ts.take a) ≤ countTokPop f (ts.take b) := by
  have hsp : ts.take b = ts.take a ++ (ts.take b).drop a := by
    have h1 := (List.take_append_drop a (ts.take b)).symm
    rw [List.take_take, Nat.min_eq_left h] at h1
    exact h1
  rw [hsp, countTokPop_append]
  omega

/-- Decidable checker for a local window: verifies BOTH exact FIFO stream indices for every
    active token AND pop-edge inductive closure for every active pop-edge! -/
def checkWinToks (toks : CoreId → List IoTok) (initP initG : Vec4 Nat)
    (edges : List CEdge) (passes : Nat) (cid : CoreId) (loK hiK : Nat) : Bool :=
  let lens : Vec4 Nat := ⟨(toks 0).length, (toks 1).length, (toks 2).length, (toks 3).length⟩
  let pA : CoreId → FifoId → List Nat := fun c f => pushArr f (toks c)
  let gA : CoreId → FifoId → List Nat := fun c f => popArr f (toks c)
  let ts := toks cid
  (List.range (hiK - loK)).all fun d =>
    let k := loK + d
    match ts.getD k .halt with
    | .push f idx | .pushAny f idx =>
      match propBounds edges passes
        ((⟨0, 0, 0, 0⟩ : Vec4 Nat).set cid k, lens.set cid k) with
      | (⟨l0, l1, l2, l3⟩, ⟨h0, h1, h2, h3⟩) =>
        let sLo := initP.get f + (pA 0 f).getD l0 0 + (pA 1 f).getD l1 0 +
          (pA 2 f).getD l2 0 + (pA 3 f).getD l3 0
        let sHi := initP.get f + (pA 0 f).getD h0 0 + (pA 1 f).getD h1 0 +
          (pA 2 f).getD h2 0 + (pA 3 f).getD h3 0
        (sLo == idx) && (sHi == idx)
    | .pop f idx =>
      match propBounds edges passes
        ((⟨0, 0, 0, 0⟩ : Vec4 Nat).set cid k, lens.set cid k) with
      | (⟨l0, l1, l2, l3⟩, ⟨h0, h1, h2, h3⟩) =>
        let sLo := initG.get f + (gA 0 f).getD l0 0 + (gA 1 f).getD l1 0 +
          (gA 2 f).getD l2 0 + (gA 3 f).getD l3 0
        let sHi := initG.get f + (gA 0 f).getD h0 0 + (gA 1 f).getD h1 0 +
          (gA 2 f).getD h2 0 + (gA 3 f).getD h3 0
        (sLo == idx) && (sHi == idx)
    | _ => true

def checkWinPopEdges (toks : CoreId → List IoTok) (initP initG : Vec4 Nat)
    (edges : List CEdge) (passes : Nat) (activeEdges : List CEdge) : Bool :=
  let lens : Vec4 Nat := ⟨(toks 0).length, (toks 1).length, (toks 2).length, (toks 3).length⟩
  let pA : CoreId → FifoId → List Nat := fun c f => pushArr f (toks c)
  let gA : CoreId → FifoId → List Nat := fun c f => popArr f (toks c)
  activeEdges.all fun (a, X, b, Y) =>
    match (toks a).getD (X - 1) .halt with
    | .pop f _ =>
      let hi0 := (lens.set a (X - 1)).set b (min ((lens.set a (X - 1)).get b) (Y - 1))
      match propBounds edges passes ((⟨0, 0, 0, 0⟩ : Vec4 Nat).set a (X - 1), hi0) with
      | (⟨l0, l1, l2, l3⟩, ⟨h0, h1, h2, h3⟩) =>
        let maxP := initP.get f + (pA 0 f).getD h0 0 + (pA 1 f).getD h1 0 +
          (pA 2 f).getD h2 0 + (pA 3 f).getD h3 0
        let minG := initG.get f + (gA 0 f).getD l0 0 + (gA 1 f).getD l1 0 +
          (gA 2 f).getD l2 0 + (gA 3 f).getD l3 0
        decide (maxP ≤ minG)
    | _ => true

private theorem vec4_le_lens {toks : CoreId → List IoTok} {q : Vec4 Nat}
    (hq : ∀ c, q.get c ≤ (toks c).length) :
    ∀ c, q.get c ≤ (⟨(toks 0).length, (toks 1).length, (toks 2).length,
      (toks 3).length⟩ : Vec4 Nat).get c := by
  intro c; rcases c with ⟨cv, hcv⟩
  match cv, hcv with | 0, _ | 1, _ | 2, _ | 3, _ => exact hq _

private theorem propBounds_le_hi (edges : List CEdge) (n : Nat) (st : Vec4 Nat × Vec4 Nat) :
    ∀ c, (propBounds edges n st).2.get c ≤ st.2.get c := by
  have hstep : ∀ (es : List CEdge) (s : Vec4 Nat × Vec4 Nat),
      ∀ c, (propStep es s).2.get c ≤ s.2.get c := by
    intro es; induction es with
    | nil => intro _ _; exact Nat.le_refl _
    | cons e rest ih =>
      intro s c
      rcases e with ⟨a, X, b, Y⟩
      rcases s with ⟨⟨l0, l1, l2, l3⟩, ⟨h0', h1', h2', h3'⟩⟩
      simp only [propStep]
      refine Nat.le_trans (ih _ c) ?_
      by_cases hcond : ((⟨h0', h1', h2', h3'⟩ : Vec4 Nat).get b < Y && X - 1 < (⟨h0', h1', h2',
        h3'⟩ : Vec4 Nat).get a) = true
      · simp only [hcond, ↓reduceIte]
        by_cases hca : c = a
        · subst hca; rw [Vec4.get_set_same]
          have := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).2; omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hca)]; exact Nat.le_refl _
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
  induction n generalizing st with
  | zero => intro _; exact Nat.le_refl _
  | succ m ih =>
    intro c
    exact Nat.le_trans (ih (propStep edges st) c) (hstep edges st c)

private theorem list_getD_eq {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem checkWinToks_sound {toks : CoreId → List IoTok} {initP initG : Vec4 Nat}
    {edges : List CEdge} {passes : Nat} {cid : CoreId} {loK hiK : Nat}
    (hchk : checkWinToks toks initP initG edges passes cid loK hiK = true)
    {q : Vec4 Nat} (hqLen : ∀ c, q.get c ≤ (toks c).length)
    (hE : ∀ e ∈ edges, e.2.1 ≤ q.get e.1 → e.2.2.2 ≤ q.get e.2.2.1)
    (hloK : loK ≤ q.get cid) (hhiK : q.get cid < hiK) (hk : q.get cid < (toks cid).length) :
    match (toks cid)[q.get cid]'hk with
    | .push f idx | .pushAny f idx =>
        initP.get f + countTokPush f ((toks 0).take q.e0) +
          countTokPush f ((toks 1).take q.e1) +
          countTokPush f ((toks 2).take q.e2) +
          countTokPush f ((toks 3).take q.e3) = idx
    | .pop f idx =>
        initG.get f + countTokPop f ((toks 0).take q.e0) +
          countTokPop f ((toks 1).take q.e1) +
          countTokPop f ((toks 2).take q.e2) +
          countTokPop f ((toks 3).take q.e3) = idx
    | _ => True := by
  let lens : Vec4 Nat := ⟨(toks 0).length, (toks 1).length, (toks 2).length, (toks 3).length⟩
  have hmem : q.get cid - loK ∈ List.range (hiK - loK) := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk (q.get cid - loK) hmem
  have hkeq : loK + (q.get cid - loK) = q.get cid := by omega
  dsimp only at h1
  rw [hkeq] at h1
  have harr : (toks cid).getD (q.get cid) .halt = (toks cid)[q.get cid]'hk :=
    list_getD_eq (toks cid) .halt hk
  rw [harr] at h1
  have hlo0 : ∀ c, ((⟨0, 0, 0, 0⟩ : Vec4 Nat).set cid (q.get cid)).get c ≤ q.get c := fun c => by
    by_cases hc : c = cid
    · subst hc; rw [Vec4.get_set_same]; exact Nat.le_refl _
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _
  have hhi0 : ∀ c, q.get c ≤ (lens.set cid (q.get cid)).get c := fun c => by
    by_cases hc : c = cid
    · subst hc; rw [Vec4.get_set_same]; exact Nat.le_refl _
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact vec4_le_lens hqLen c
  have ⟨hB1, hB2⟩ := propBounds_sound edges q hE passes
    ((⟨0, 0, 0, 0⟩ : Vec4 Nat).set cid (q.get cid), lens.set cid (q.get cid)) hlo0 hhi0
  have hBhiLen : ∀ c, (propBounds edges passes
      ((⟨0, 0, 0, 0⟩ : Vec4 Nat).set cid (q.get cid), lens.set cid (q.get cid))).2.get c ≤
      (toks c).length := fun c => by
    have h := propBounds_le_hi edges passes
      ((⟨0, 0, 0, 0⟩ : Vec4 Nat).set cid (q.get cid), lens.set cid (q.get cid)) c
    by_cases hc : c = cid
    · subst hc; rw [Vec4.get_set_same] at h; omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)] at h
      exact Nat.le_trans h (by
        rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.le_refl _)
  have hBloLen : ∀ c, (propBounds edges passes
      ((⟨0, 0, 0, 0⟩ : Vec4 Nat).set cid (q.get cid), lens.set cid (q.get cid))).1.get c ≤
      (toks c).length :=
    fun c => Nat.le_trans (hB1 c) (hqLen c)
  generalize hpb : propBounds edges passes
      ((⟨0, 0, 0, 0⟩ : Vec4 Nat).set cid (q.get cid), lens.set cid (q.get cid)) = r
      at h1 hB1 hB2 hBhiLen hBloLen
  rcases r with ⟨⟨l0, l1, l2, l3⟩, ⟨h0, h1', h2, h3⟩⟩
  dsimp only at h1 hB1 hB2 hBhiLen hBloLen
  have hlo0' : l0 ≤ (toks 0).length := hBloLen 0
  have hlo1' : l1 ≤ (toks 1).length := hBloLen 1
  have hlo2' : l2 ≤ (toks 2).length := hBloLen 2
  have hlo3' : l3 ≤ (toks 3).length := hBloLen 3
  have hhi0' : h0 ≤ (toks 0).length := hBhiLen 0
  have hhi1' : h1' ≤ (toks 1).length := hBhiLen 1
  have hhi2' : h2 ≤ (toks 2).length := hBhiLen 2
  have hhi3' : h3 ≤ (toks 3).length := hBhiLen 3
  cases htok : (toks cid)[q.get cid]'hk with
  | push f idx | pushAny f idx =>
    rw [htok] at h1
    have ⟨heqLo, heqHi⟩ := Bool.and_eq_true _ _ |>.mp h1
    have hLo := beq_iff_eq.mp heqLo
    have hHi := beq_iff_eq.mp heqHi
    rw [pushArr_getD f (toks 0) hlo0', pushArr_getD f (toks 1) hlo1',
      pushArr_getD f (toks 2) hlo2', pushArr_getD f (toks 3) hlo3'] at hLo
    rw [pushArr_getD f (toks 0) hhi0', pushArr_getD f (toks 1) hhi1',
      pushArr_getD f (toks 2) hhi2', pushArr_getD f (toks 3) hhi3'] at hHi
    have m0a := countTokPush_take_mono f (toks 0) (hB1 0)
    have m1a := countTokPush_take_mono f (toks 1) (hB1 1)
    have m2a := countTokPush_take_mono f (toks 2) (hB1 2)
    have m3a := countTokPush_take_mono f (toks 3) (hB1 3)
    have m0b := countTokPush_take_mono f (toks 0) (hB2 0)
    have m1b := countTokPush_take_mono f (toks 1) (hB2 1)
    have m2b := countTokPush_take_mono f (toks 2) (hB2 2)
    have m3b := countTokPush_take_mono f (toks 3) (hB2 3)
    simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at m0a m1a m2a m3a m0b m1b m2b m3b
    omega
  | pop f idx =>
    rw [htok] at h1
    have ⟨heqLo, heqHi⟩ := Bool.and_eq_true _ _ |>.mp h1
    have hLo := beq_iff_eq.mp heqLo
    have hHi := beq_iff_eq.mp heqHi
    rw [popArr_getD f (toks 0) hlo0', popArr_getD f (toks 1) hlo1',
      popArr_getD f (toks 2) hlo2', popArr_getD f (toks 3) hlo3'] at hLo
    rw [popArr_getD f (toks 0) hhi0', popArr_getD f (toks 1) hhi1',
      popArr_getD f (toks 2) hhi2', popArr_getD f (toks 3) hhi3'] at hHi
    have m0a := countTokPop_take_mono f (toks 0) (hB1 0)
    have m1a := countTokPop_take_mono f (toks 1) (hB1 1)
    have m2a := countTokPop_take_mono f (toks 2) (hB1 2)
    have m3a := countTokPop_take_mono f (toks 3) (hB1 3)
    have m0b := countTokPop_take_mono f (toks 0) (hB2 0)
    have m1b := countTokPop_take_mono f (toks 1) (hB2 1)
    have m2b := countTokPop_take_mono f (toks 2) (hB2 2)
    have m3b := countTokPop_take_mono f (toks 3) (hB2 3)
    simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at m0a m1a m2a m3a m0b m1b m2b m3b
    omega
  | _ => trivial

theorem checkWinPopEdges_sound {toks : CoreId → List IoTok} {initP initG : Vec4 Nat}
    {edges : List CEdge} {passes : Nat} {activeEdges : List CEdge}
    (hchk : checkWinPopEdges toks initP initG edges passes activeEdges = true)
    {a b : CoreId} {X Y : Nat} (hmem : (a, X, b, Y) ∈ activeEdges)
    {q : Vec4 Nat} (hqLen : ∀ c, q.get c ≤ (toks c).length)
    (hE : ∀ e ∈ edges, e.2.1 ≤ q.get e.1 → e.2.2.2 ≤ q.get e.2.2.1)
    (hqa : q.get a = X - 1) (hk : X - 1 < (toks a).length)
    {f : FifoId} {idx : Nat} (hpop : (toks a)[X - 1]'hk = .pop f idx)
    (hlt : initG.get f + countTokPop f ((toks 0).take q.e0) +
        countTokPop f ((toks 1).take q.e1) +
        countTokPop f ((toks 2).take q.e2) +
        countTokPop f ((toks 3).take q.e3) <
      initP.get f + countTokPush f ((toks 0).take q.e0) +
        countTokPush f ((toks 1).take q.e1) +
        countTokPush f ((toks 2).take q.e2) +
        countTokPush f ((toks 3).take q.e3)) :
    Y ≤ q.get b := by
  refine Classical.byContradiction fun hnot => ?_
  have hqb : q.get b ≤ Y - 1 := by omega
  let lens : Vec4 Nat := ⟨(toks 0).length, (toks 1).length, (toks 2).length, (toks 3).length⟩
  have h1 := List.all_eq_true.mp hchk (a, X, b, Y) hmem
  dsimp only at h1
  have harr : (toks a).getD (X - 1) .halt = .pop f idx :=
    (list_getD_eq (toks a) .halt hk).trans hpop
  rw [harr] at h1
  let lo0 := (⟨0, 0, 0, 0⟩ : Vec4 Nat).set a (X - 1)
  let hi0 := (lens.set a (X - 1)).set b (min ((lens.set a (X - 1)).get b) (Y - 1))
  have hlo0 : ∀ c, lo0.get c ≤ q.get c := fun c => by
    by_cases hc : c = a
    · subst hc; rw [Vec4.get_set_same, hqa]; exact Nat.le_refl _
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _
  have hhi0 : ∀ c, q.get c ≤ hi0.get c := fun c => by
    by_cases hcb : c = b
    · subst hcb; rw [Vec4.get_set_same]; refine Nat.le_min.mpr ⟨?_, hqb⟩
      by_cases hba : c = a
      · rw [hba, Vec4.get_set_same, hqa]; exact Nat.le_refl _
      · rw [Vec4.get_set_of_ne _ (Ne.symm hba)]; exact vec4_le_lens hqLen c
    · rw [Vec4.get_set_of_ne _ (Ne.symm hcb)]
      by_cases hca : c = a
      · subst hca; rw [Vec4.get_set_same, hqa]; exact Nat.le_refl _
      · rw [Vec4.get_set_of_ne _ (Ne.symm hca)]; exact vec4_le_lens hqLen c
  have ⟨hB1, hB2⟩ := propBounds_sound edges q hE passes (lo0, hi0) hlo0 hhi0
  have hBhiLen : ∀ c, (propBounds edges passes (lo0, hi0)).2.get c ≤ (toks c).length := fun c => by
    have hle := propBounds_le_hi edges passes (lo0, hi0) c
    have hhi0Len : hi0.get c ≤ (toks c).length := by
      by_cases hcb : c = b
      · subst hcb; rw [Vec4.get_set_same]
        refine Nat.le_trans (Nat.min_le_left _ _) ?_
        by_cases hba : c = a
        · rw [hba, Vec4.get_set_same]; omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hba)]
          rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
      · rw [Vec4.get_set_of_ne _ (Ne.symm hcb)]
        by_cases hca : c = a
        · subst hca; rw [Vec4.get_set_same]; omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hca)]
          rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
    exact Nat.le_trans hle hhi0Len
  have hBloLen : ∀ c, (propBounds edges passes (lo0, hi0)).1.get c ≤ (toks c).length :=
    fun c => Nat.le_trans (hB1 c) (hqLen c)
  generalize hpb : propBounds edges passes (lo0, hi0) = r at h1 hB1 hB2 hBhiLen hBloLen
  rcases r with ⟨⟨l0, l1, l2, l3⟩, ⟨h0, h1', h2, h3⟩⟩
  dsimp only at h1 hB1 hB2 hBhiLen hBloLen
  have hlePG := of_decide_eq_true h1
  have hlo0' : l0 ≤ (toks 0).length := hBloLen 0
  have hlo1' : l1 ≤ (toks 1).length := hBloLen 1
  have hlo2' : l2 ≤ (toks 2).length := hBloLen 2
  have hlo3' : l3 ≤ (toks 3).length := hBloLen 3
  have hhi0' : h0 ≤ (toks 0).length := hBhiLen 0
  have hhi1' : h1' ≤ (toks 1).length := hBhiLen 1
  have hhi2' : h2 ≤ (toks 2).length := hBhiLen 2
  have hhi3' : h3 ≤ (toks 3).length := hBhiLen 3
  rw [pushArr_getD f (toks 0) hhi0', pushArr_getD f (toks 1) hhi1',
    pushArr_getD f (toks 2) hhi2', pushArr_getD f (toks 3) hhi3',
    popArr_getD f (toks 0) hlo0', popArr_getD f (toks 1) hlo1',
    popArr_getD f (toks 2) hlo2', popArr_getD f (toks 3) hlo3'] at hlePG
  have p0 := countTokPush_take_mono f (toks 0) (hB2 0)
  have p1 := countTokPush_take_mono f (toks 1) (hB2 1)
  have p2 := countTokPush_take_mono f (toks 2) (hB2 2)
  have p3 := countTokPush_take_mono f (toks 3) (hB2 3)
  have g0 := countTokPop_take_mono f (toks 0) (hB1 0)
  have g1 := countTokPop_take_mono f (toks 1) (hB1 1)
  have g2 := countTokPop_take_mono f (toks 2) (hB1 2)
  have g3 := countTokPop_take_mono f (toks 3) (hB1 3)
  simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at p0 p1 p2 p3 g0 g1 g2 g3
  omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
