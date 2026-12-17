/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
public import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `NumOpt.Slvs.Proofs.KrawczykCheckHelpers`: Shared FrameCalc V2.8 Memory & Wire Helpers

Shared helper library imported by `ValWp`, `EvalWp`, `AdWp`, `KrawWp`, and `Unit`:
1. `Fb64ArrayAt` split, slot-update, read-view, and raw-`bytes` round-trip lemmas (`0` `sep_ac`,
   `0` `bv_omega` — 100% FrameCalc V2.8 `fperm`!).
2. Read-only `inBuf` (`array64 inPtr ws`) `loadVal` lemmas for both `i64` and `i32` words
   (matching `slvs1_rd_u64` / `slvs1_rd_u32` and `slvs1GetU32`).
3. `Slvs1ValidInput` extraction lemmas (`header`, `payload`, `nodes`, `consts`, `eqRoots`,
   `freeIdx`, `xStar`, `boxRad`, `rMat`, `xRad`, `guardRoots`, exact word/byte offsets).
4. `Fb64Word.Encloses` ↔ `CReal.inIv (fb64ToKrawIv w)` and `ValPrefixOk` → `DagValIvOk` bridges.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

public section

/-! ## 1. `Fb64WordAt` & `Fb64ArrayAt` Separation-Logic Helpers (FrameCalc V2.8) -/

theorem fb64WordAt_to_slot {p : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64WordAt p w ⋆ R) m) : (Fb64Slot p ⋆ R) m :=
  sep_mono (fun _ hw => ⟨w.mid_m, w.rad_m, w.exp, hw⟩) hm

theorem fb64WordAt_reads {p : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64WordAt p w ⋆ R) m) (hwf : w.Wf) : Fb64Reads m p w := by
  unfold Fb64WordAt at hm
  have h1 : (cell64 p w.mid_m ⋆ (cell (t := i32) (p + 8#64) w.rad_m ⋆
      cell (t := i32) (p + 12#64) w.exp ⋆ R)) m := by fperm hm
  have h2 : (cell (t := i32) (p + 8#64) w.rad_m ⋆ (cell64 p w.mid_m ⋆
      cell (t := i32) (p + 12#64) w.exp ⋆ R)) m := by fperm hm
  have h3 : (cell (t := i32) (p + 12#64) w.exp ⋆ (cell64 p w.mid_m ⋆
      cell (t := i32) (p + 8#64) w.rad_m ⋆ R)) m := by fperm hm
  exact ⟨loadVal_cell64 h1, loadVal_cell (t := i32) (by decide) h2,
    loadVal_cell (t := i32) (by decide) h3, hwf⟩

theorem fb64Slot_store {p : BitVec 64} (w : Fb64Word) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p w.mid_m) i32 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m) i32 (p + 12#64) ∧
    (Fb64WordAt p w ⋆ R)
      (storeMem (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m)
        i32 (p + 12#64) w.exp) := by
  obtain ⟨m1, m2, hu, hd, ⟨m0, r0, e0, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p m0 ⋆ cell (t := i32) (p + 8#64) r0 ⋆
      cell (t := i32) (p + 12#64) e0) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hf0 : (cell64 p m0 ⋆ (cell (t := i32) (p + 8#64) r0 ⋆
      cell (t := i32) (p + 12#64) e0 ⋆ R)) m := by fperm h0
  obtain ⟨hok0, hm1'⟩ := store_cell64 w.mid_m hf0
  have hf1 : (cell (t := i32) (p + 8#64) r0 ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 12#64) e0 ⋆ R))
      (storeMem m i64 p w.mid_m) := by fperm hm1'
  obtain ⟨hok1, hm2'⟩ := store_cell (t := i32) w.rad_m (by decide) hf1
  have hf2 : (cell (t := i32) (p + 12#64) e0 ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 8#64) w.rad_m ⋆ R))
      (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m) := by fperm hm2'
  obtain ⟨hok2, hm3'⟩ := store_cell (t := i32) w.exp (by decide) hf2
  refine ⟨hok0, hok1, hok2, ?_⟩
  unfold Fb64WordAt; fperm hm3'

theorem fb64ArrayAt_append (p : BitVec 64) :
    ∀ (xs ys : List Fb64Word),
      Fb64ArrayAt p (xs ++ ys) =
        (Fb64ArrayAt p xs ⋆ Fb64ArrayAt (p + BitVec.ofNat 64 (16 * xs.length)) ys)
  | [], ys => by
      funext m
      simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, Fb64ArrayAt]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | x :: xs, ys => by
      have ih := fb64ArrayAt_append (p + 16#64) xs ys
      funext m
      have hptr : p + 16#64 + BitVec.ofNat 64 (16 * xs.length) =
          p + BitVec.ofNat 64 (16 * (xs.length + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.cons_append, List.length_cons, Fb64ArrayAt, ih, hptr]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

theorem fb64ArrayAt_split {p : BitVec 64} :
    ∀ (ws : List Fb64Word) (i : Nat) (hi : i < ws.length),
      Fb64ArrayAt p ws =
        (Fb64WordAt (p + BitVec.ofNat 64 (16 * i)) (ws[i]'hi) ⋆
         (Fb64ArrayAt p (ws.take i) ⋆
          Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (ws.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
      funext m
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, Fb64ArrayAt]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | w :: rest, i + 1, hi => by
      have ih := fb64ArrayAt_split (p := p + 16#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 16#64 + BitVec.ofNat 64 (16 * i) = p + BitVec.ofNat 64 (16 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 16#64 + BitVec.ofNat 64 (16 * (i + 1)) =
          p + BitVec.ofNat 64 (16 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons, Fb64ArrayAt]
      rw [ih, h1, h2]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

theorem fb64ArrayAt_set {p : BitVec 64} {ws : List Fb64Word} {i : Nat} (hi : i < ws.length)
    (w' : Fb64Word) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64WordAt (p + BitVec.ofNat 64 (16 * i)) w' ⋆
           (Fb64ArrayAt p (ws.take i) ⋆
            Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (ws.drop (i + 1))) ⋆ R) m) :
    (Fb64ArrayAt p (ws.set i w') ⋆ R) m := by
  have hi' : i < (ws.set i w').length := by rw [List.length_set]; exact hi
  have hsp := fb64ArrayAt_split (p := p) (ws.set i w') i hi'
  have hget : (ws.set i w')[i]'hi' = w' := List.getElem_set_self hi'
  have htake : (ws.set i w').take i = ws.take i := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hjLt : j < i := by simp only [List.length_take] at hj2; omega
    rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by omega)]
  have hdrop : (ws.set i w').drop (i + 1) = ws.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    rw [List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]
  rw [hsp, hget, htake, hdrop]
  exact hm

theorem fb64ArrayAt_reads {p : BitVec 64} {ws : List Fb64Word} {i : Nat} (hi : i < ws.length)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64ArrayAt p ws ⋆ R) m) (hwf : (ws.getD i fb64IndetWord).Wf) :
    Fb64Reads m (p + BitVec.ofNat 64 (16 * i)) (ws.getD i fb64IndetWord) := by
  have hget : ws.getD i fb64IndetWord = ws[i]'hi := by simp [List.getD, hi]
  rw [hget] at hwf ⊢
  rw [fb64ArrayAt_split ws i hi] at hm
  have hm' : (Fb64WordAt (p + BitVec.ofNat 64 (16 * i)) (ws[i]'hi) ⋆
      ((Fb64ArrayAt p (ws.take i) ⋆
        Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (ws.drop (i + 1))) ⋆ R)) m := by
    fperm hm
  exact fb64WordAt_reads hm' hwf

theorem fb64ArrayAt_focus_slot {p : BitVec 64} {ws : List Fb64Word} {i : Nat} (hi : i < ws.length)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64ArrayAt p ws ⋆ R) m) :
    (Fb64Slot (p + BitVec.ofNat 64 (16 * i)) ⋆
      ((Fb64ArrayAt p (ws.take i) ⋆
        Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (ws.drop (i + 1))) ⋆ R)) m := by
  rw [fb64ArrayAt_split ws i hi] at hm
  have hm' : (Fb64WordAt (p + BitVec.ofNat 64 (16 * i)) (ws[i]'hi) ⋆
      ((Fb64ArrayAt p (ws.take i) ⋆
        Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (ws.drop (i + 1))) ⋆ R)) m := by
    fperm hm
  exact fb64WordAt_to_slot hm'

/-- Equivalence between one `Fb64WordAt` (16 bytes) and two 64-bit cells (`array64 p [w0, w1]`). -/
theorem fb64WordAt_of_array64_two {p : BitVec 64} {w0 w1 : BitVec 64} {m : Mem 64}
    (hm : array64 p [w0, w1] m) :
    Fb64WordAt p ⟨w0, u64ToU32Lo w1, u64ToU32Hi w1⟩ m := by
  have h1 : (cell64 p w0 ⋆ cell64 (p + 8#64) w1) m := by
    change (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ emp)) m at hm
    fperm hm
  have hsplit := cell64_eq_cell_i32_pair (p + 8#64) w1
  have ha : (p + 8#64) + (4 : BitVec 64) = p + 12#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha] at hsplit
  rw [hsplit] at h1
  unfold Fb64WordAt; fperm h1

theorem fb64WordAt_to_bytes {p : BitVec 64} {w : Fb64Word} {m : Mem 64}
    (hm : Fb64WordAt p w m) :
    ∃ bs : List UInt8, bs.length = 16 ∧ bytes p bs m := by
  unfold Fb64WordAt at hm
  let w1 : BitVec 64 := u32PairToU64 w.rad_m w.exp
  have hsplit := cell_i32_pair_eq_cell64 (p + 8#64) w.rad_m w.exp
  have ha : (p + 8#64) + (4 : BitVec 64) = p + 12#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha] at hsplit
  have h2 : array64 p [w.mid_m, w1] m := by
    change (cell64 p w.mid_m ⋆ (cell64 (p + 8#64) w1 ⋆ emp)) m
    dsimp only [w1]; rw [← hsplit]
    fperm hm
  have h16 : 8 * ([w.mid_m, w1] : List (BitVec 64)).length ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil]; decide
  have hb := array64_eq_bytes p [w.mid_m, w1] h16
  rw [hb] at h2
  exact ⟨bytes64 [w.mid_m, w1], by rw [bytes64_length_eq]; rfl, h2⟩

theorem fb64ArrayAt_of_bytes :
    ∀ (n : Nat) (p : BitVec 64) (bs : List UInt8) (m : Mem 64),
      bs.length = 16 * n → n < 2 ^ 56 → bytes p bs m →
      ∃ ws : List Fb64Word, ws.length = n ∧ Fb64ArrayAt p ws m
  | 0, p, bs, m, hlen, _, hm => by
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact ⟨[], rfl, by rwa [bytes_nil] at hm⟩
  | n + 1, p, bs, m, hlen, hnLt, hm => by
      have h16 : (bs.take 16).length = 16 := List.length_take_of_le (by omega)
      have hrest : (bs.drop 16).length = 16 * n := by simp [hlen]; omega
      have hsp := eq_append_At p (bs.take 16) (bs.drop 16) (by omega)
      rw [List.take_append_drop, h16] at hsp
      dsimp only [bytes] at hm; rw [hsp] at hm
      obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
      obtain ⟨ws2, hws2L, hws2B⟩ := GrindCheckers.Common.exists_words64 2 (bs.take 16) (by omega)
      have h16w : 8 * ws2.length ≤ 2 ^ 64 := by omega
      have hm1a : array64 p ws2 m1 := by
        rw [array64_eq_bytes p ws2 h16w, hws2B]; exact hm1
      rcases ws2 with _ | ⟨w0, _ | ⟨w1, _ | ⟨_, _⟩⟩⟩ <;> simp at hws2L
      have hw : Fb64WordAt p ⟨w0, u64ToU32Lo w1, u64ToU32Hi w1⟩ m1 :=
        fb64WordAt_of_array64_two hm1a
      obtain ⟨restWs, hrestL, hrestM⟩ :=
        fb64ArrayAt_of_bytes n (p + 16#64) (bs.drop 16) m2 hrest (by omega) hm2
      exact ⟨⟨w0, u64ToU32Lo w1, u64ToU32Hi w1⟩ :: restWs,
        by simp [hrestL], sep_iff.mpr ⟨m1, m2, hu, hd, hw, hrestM⟩⟩

theorem fb64ArrayAt_to_bytes :
    ∀ (p : BitVec 64) (ws : List Fb64Word) (m : Mem 64),
      ws.length < 2 ^ 56 → Fb64ArrayAt p ws m →
      ∃ bs : List UInt8, bs.length = 16 * ws.length ∧ bytes p bs m
  | p, [], m, _, hm =>
      ⟨[], rfl, by rw [bytes_nil]; exact hm⟩
  | p, w :: rest, m, hlt, hm => by
      obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
      obtain ⟨b1, hb1L, hb1M⟩ := fb64WordAt_to_bytes hm1
      obtain ⟨b2, hb2L, hb2M⟩ :=
        fb64ArrayAt_to_bytes (p + 16#64) rest m2 (by simp at hlt; omega) hm2
      have hsp := eq_append_At p b1 b2 (by simp at hlt; omega)
      rw [hb1L] at hsp
      refine ⟨b1 ++ b2, by simp [hb1L, hb2L]; omega, ?_⟩
      dsimp only [bytes]; rw [hsp]
      exact sep_iff.mpr ⟨m1, m2, hu, hd, hb1M, hb2M⟩

/-! ## 2. Read-Only `inBuf` (`array64 inPtr ws`) `i64` & `i32` Load Helpers -/

theorem inBuf_load_u64 {inPtr : BitVec 64} {ws : List (BitVec 64)} {k : Nat}
    (hk : k < ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 inPtr ws ⋆ R) m) :
    loadVal m i64 (inPtr + BitVec.ofNat 64 (8 * k)) = some (ws.getD k 0#64) := by
  have hget : ws.getD k 0#64 = ws[k]'hk := by simp [List.getD, hk]
  rw [hget]; rw [array64_eq_array] at hm
  have hld := loadVal_array (t := i64) (i := k) (by decide) hk hm
  simpa [Ty.bytes, Ty.size, i64] using hld

theorem inBuf_load_u32 {inPtr : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (hj : j < 2 * ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 inPtr ws ⋆ R) m) :
    loadVal m i32 (inPtr + BitVec.ofNat 64 (4 * j)) =
      some (BitVec.ofNat 32 (slvs1GetU32 ws 0 j)) := by
  rw [array64_eq_array_i32_unpack inPtr ws] at hm
  have hlen : (unpackU64ToU32 ws).length = 2 * ws.length := unpackU64ToU32_length ws
  have hld := loadVal_array (t := i32) (i := j) (by decide) (by omega) hm
  simp only [Ty.bytes, Ty.size, i32] at hld
  rw [hld]; congr 1
  unfold slvs1GetU32; simp only [Nat.zero_add]
  let q := j / 2
  have hq : q < ws.length := by omega
  have hwsQ : ws.getD q 0#64 = ws[q]'hq := by simp [List.getD, hq]
  rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
  · have hjeq : j = 2 * q := by omega
    have hge : (unpackU64ToU32 ws)[j]'(by omega) = (unpackU64ToU32 ws)[2 * q]'(by omega) := by
      congr 1
    rw [hge, unpackU64ToU32_getElem_even ws q hq, u64ToU32Lo, hwsQ]
    simp only [hev, beq_self_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod]
  · have hjeq : j = 2 * q + 1 := by omega
    have hge : (unpackU64ToU32 ws)[j]'(by omega) = (unpackU64ToU32 ws)[2 * q + 1]'(by omega) := by
      congr 1
    rw [hge, unpackU64ToU32_getElem_odd ws q hq, u64ToU32Hi, hwsQ]
    simp only [hodd, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]

theorem slvs1GetU32_add_word (ws : List (BitVec 64)) (w0 j : Nat) :
    slvs1GetU32 ws w0 j = slvs1GetU32 ws 0 (2 * w0 + j) := by
  unfold slvs1GetU32
  have hdiv : (2 * w0 + j) / 2 = w0 + j / 2 := by omega
  have hmod : (2 * w0 + j) % 2 = j % 2 := by omega
  rw [Nat.zero_add, hdiv, hmod]

theorem inBuf_load_u32_at {inPtr : BitVec 64} {ws : List (BitVec 64)} {w0 j : Nat}
    (hj : 2 * w0 + j < 2 * ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 inPtr ws ⋆ R) m) :
    loadVal m i32 (inPtr + BitVec.ofNat 64 (8 * w0 + 4 * j)) =
      some (BitVec.ofNat 32 (slvs1GetU32 ws w0 j)) := by
  rw [slvs1GetU32_add_word, show 8 * w0 + 4 * j = 4 * (2 * w0 + j) by omega]
  exact inBuf_load_u32 hj hm

/-! ## 3. `Slvs1ValidInput` & Alignment / `Fb64Word` ↔ `KrawIv` Bridges -/

theorem slvs1Align8_div8_mul8 (x : Nat) : (slvs1Align8 x / 8) * 8 = slvs1Align8 x := by
  unfold slvs1Align8; omega

theorem slvs1Align8_bv_eq (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (slvs1Align8 x.toNat) := by
  have hsum : (x + 7#64).toNat = x.toNat + 7 := by
    rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt hx]
  have hlt : slvs1Align8 x.toNat < 2 ^ 64 := by unfold slvs1Align8; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_and, Nat.testBit_and, hsum, BitVec.toNat_not,
    show (7#64 : BitVec 64).toNat = 7 from rfl]
  by_cases hi : i < 3
  · have h0 : (2 ^ 64 - 1 - 7).testBit i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have h1 : (slvs1Align8 x.toNat).testBit i = false := by
      unfold slvs1Align8
      have hdiv : 2 ^ 3 ∣ ((x.toNat + 7) / 8) * 8 := by
        change 8 ∣ ((x.toNat + 7) / 8) * 8; exact Nat.dvd_mul_left 8 _
      have hpow : 2 ^ (i + 1) ∣ 2 ^ 3 := Nat.pow_dvd_pow 2 (by omega)
      have hd := Nat.dvd_trans hpow hdiv
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
      obtain ⟨q, hq⟩ := hd
      rw [h2, Nat.mul_assoc] at hq
      have hq' : ((x.toNat + 7) / 8) * 8 / 2 ^ i = 2 * q := by
        rw [hq, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      rw [hq', Nat.and_comm 1, Nat.and_one_is_mod]
      have hmod0 : (2 * q) % 2 = 0 := Nat.mul_mod_right 2 q
      rw [hmod0]; rfl
    rw [h0, Bool.and_false, h1]
  · by_cases hi64 : i < 64
    · have h1 : (2 ^ 64 - 1 - 7).testBit i = true := by
        have hsub : 2 ^ 64 - 1 - 7 = (2 ^ 61 - 1) * 2 ^ 3 := by decide
        rw [hsub]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hp : 2 ^ i = 2 ^ 3 * 2 ^ (i - 3) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos 3)]
        have htb := Nat.testBit_two_pow_sub_one 61 (i - 3)
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at htb
        rw [htb]; exact decide_eq_true (by omega)
      rw [h1, Bool.and_true]
      unfold slvs1Align8
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ i = 2 ^ 3 * 2 ^ (i - 3) := by rw [← Nat.pow_add]; congr 1; omega
      have h8 : (2 ^ 3 : Nat) = 8 := by decide
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h8,
        Nat.mul_div_cancel _ (by decide)]
    · have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega),
        Nat.testBit_lt_two_pow (by omega), Bool.false_and]

theorem fb64_encloses_iff_inIv {w : Fb64Word} (hfin : w.rad_m ≠ fb64IndetRad) (x : CReal) :
    w.Encloses x ↔ CReal.inIv x (fb64ToKrawIv w) := by
  unfold Fb64Word.Encloses CReal.inIv fb64ToKrawIv
  exact ⟨fun h => h.resolve_left hfin, fun h => Or.inr h⟩

theorem fb64_encloses_of_inIv {w : Fb64Word} {x : CReal}
    (h : CReal.inIv x (fb64ToKrawIv w)) : w.Encloses x :=
  Or.inr h

theorem valPrefixOk_full_to_dagValIvOk {P : Slvs1Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} (h : ValPrefixOk P useBoxRad valWs P.nNodes) :
    DagValIvOk P.toSlvsDag (P.boxXIv useBoxRad) (fb64ListToKrawIv valWs) := by
  intro i
  have hi := (h i i.isLt).2.2
  dsimp only [Slvs1Problem.toSlvsDag]
  exact hi

theorem validInput_extract {ws : List (BitVec 64)} {P : Slvs1Problem}
    (hV : Slvs1ValidInput ws P) :
    slvs1CheckHeader ws = true ∧
    slvs1CheckPayload ws P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards = true ∧
    P.flags = slvs1GetU32 ws 0 2 ∧
    P.nVars = slvs1GetU32 ws 0 3 ∧
    P.mEqs = slvs1GetU32 ws 0 4 ∧
    P.nNodes = slvs1GetU32 ws 0 5 ∧
    P.nConsts = slvs1GetU32 ws 0 6 ∧
    P.nGuards = slvs1GetU32 ws 0 7 ∧
    ws.length * 8 = slvs1ExpectedBytes P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards ∧
    ws.length < 2 ^ 56 ∧
    P.epsRes = f64BitsToRat (ws.getD 4 0#64) ∧
    P.kappaMax = f64BitsToRat (ws.getD 5 0#64) ∧
    (∀ i : Fin P.nNodes, P.nodes i = slvs1ExtractNode ws i.val) ∧
    (∀ k : Fin P.nConsts, P.consts k = f64BitsToRat (ws.getD (8 + 2 * P.nNodes + k.val) 0#64)) ∧
    (let wEq := 8 + 2 * P.nNodes + P.nConsts
     let mU32 := slvs1Align8 (4 * P.mEqs) / 8
     let wFree := wEq + mU32
     let wXStar := wFree + mU32
     let wBRad := wXStar + P.nVars
     let wRMat := wBRad + P.mEqs
     let wXRad := wRMat + (if P.resOnly then 0 else P.mEqs * P.mEqs)
     let wGuard := wXRad + (if P.boxGdt then P.nVars else 0)
     (∀ r : Fin P.mEqs, (P.eqRoots r).val = slvs1GetU32 ws wEq r.val) ∧
     (∀ c : Fin P.mEqs, (P.freeIdx c).val = slvs1GetU32 ws wFree c.val) ∧
     (∀ v : Fin P.nVars, P.xStar v = f64BitsToRat (ws.getD (wXStar + v.val) 0#64) ∧
       f64BitsIsFinite (ws.getD (wXStar + v.val) 0#64) = true) ∧
     (∀ c : Fin P.mEqs, P.boxRad c = f64BitsToRat (ws.getD (wBRad + c.val) 0#64) ∧
       slvs1F64IsNonneg (ws.getD (wBRad + c.val) 0#64) = true) ∧
     (P.resOnly = false → ∀ r c : Fin P.mEqs,
       P.rMat r c = f64BitsToRat (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) ∧
       f64BitsIsFinite (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) = true) ∧
     (P.boxGdt = true → ∀ k : Fin P.nVars,
       P.xRad k = f64BitsToRat (ws.getD (wXRad + k.val) 0#64) ∧
       slvs1F64IsNonneg (ws.getD (wXRad + k.val) 0#64) = true) ∧
     (P.boxGdt = true → ∀ g : Fin P.nGuards,
       (P.guardRoots g).val = slvs1GetU32 ws wGuard g.val)) := by
  unfold Slvs1ValidInput decodeSlvs1Words at hV
  by_cases hhdr : slvs1CheckHeader ws = true
  · rw [dite_eq_left hhdr] at hV
    dsimp only at hV
    by_cases hpay : slvs1CheckPayload ws (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3)
        (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6)
        (slvs1GetU32 ws 0 7) = true
    · rw [dite_eq_left hpay] at hV
      cases hV
      have hH := slvs1CheckHeader_sound hhdr
      have hlenEq : ws.length * 8 = slvs1ExpectedBytes (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3)
          (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) := by
        unfold slvs1CheckHeader at hhdr
        by_cases h8 : ws.length < 8
        · rw [ite_eq_left h8] at hhdr; cases hhdr
        · rw [ite_eq_right h8] at hhdr
          simp only [Bool.and_eq_true] at hhdr
          exact (of_decide_eq_true hhdr.1.1.1.2).2.2
      have hwsLt : ws.length < 2 ^ 56 := by
        have hexpB : slvs1ExpectedBytes (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3)
            (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6)
            (slvs1GetU32 ws 0 7) ≤ 100000000 := by
          unfold slvs1ExpectedBytes slvs1PayloadBytesRaw slvs1Align8
          dsimp only
          have h1 := hH.2.1; have h2 := hH.2.2.1; have h3 := hH.2.2.2.1
          have h4 := hH.2.2.2.2.1; have h5 := hH.2.2.2.2.2.1
          unfold slvs1MaxVars slvs1MaxEqs slvs1MaxNodes slvs1MaxConsts slvs1MaxGuards
            slvs1HdrBytes at *
          have hngLe : slvs1GetU32 ws 0 7 ≤ 2048 := by
            by_cases hbg : (slvs1GetU32 ws 0 2 / 2 % 2 == 1) = true
            · exact h5.1 hbg
            · have := h5.2 (Bool.eq_false_iff.mpr hbg); omega
          have hm8 : 8 * slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4 ≤ 8 * 2048 * 2048 :=
            Nat.mul_le_mul (by omega) h2.2.1
          split
          · split <;> split <;> (try split) <;> omega
          · decide
        omega
      have hpayParts := hpay
      unfold slvs1CheckPayload slvs1CheckPayloadCore slvs1CheckPayloadBaseVecs
        slvs1CheckPayloadGdtVecs at hpayParts
      simp only [Bool.and_eq_true] at hpayParts
      refine ⟨hhdr, hpay, rfl, rfl, rfl, rfl, rfl, rfl, hlenEq, hwsLt, rfl, rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun v => ⟨rfl, slvs1_allFin_sound _ hpayParts.1.2.1.1 v⟩,
        fun c => ⟨rfl, by
          have hc := slvs1_allFin_sound _ hpayParts.1.2.1.2 c
          by_cases hro : (slvs1GetU32 ws 0 2 % 2 == 1) = true
          · rw [ite_eq_left hro] at hc; exact hc
          · rw [ite_eq_right hro] at hc
            unfold slvs1F64IsPos at hc; unfold slvs1F64IsNonneg
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
            exact ⟨hc.1.1, Or.inr hc.1.2⟩⟩,
        fun hnr r c => by
          dsimp only at hnr ⊢
          rw [ite_eq_right (by rw [hnr]; decide)]
          refine ⟨rfl, ?_⟩
          have hrm := hpayParts.1.2.2
          rw [ite_eq_right (by rw [hnr]; decide)] at hrm
          have hidx : r.val * slvs1GetU32 ws 0 4 + c.val <
              slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4 := by
            have hrLt : r.val < slvs1GetU32 ws 0 4 := r.isLt
            have hcLt : c.val < slvs1GetU32 ws 0 4 := c.isLt
            have h1 : (r.val + 1) * slvs1GetU32 ws 0 4 ≤
                slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4 :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          exact slvs1_allFin_sound _ hrm ⟨r.val * slvs1GetU32 ws 0 4 + c.val, hidx⟩,
        fun hbg k => by
          dsimp only; rw [ite_eq_left hbg]
          have hg := hpayParts.2; rw [ite_eq_left hbg] at hg
          simp only [Bool.and_eq_true] at hg
          exact ⟨rfl, slvs1_allFin_sound _ hg.1.1 k⟩,
        fun hbg g => by dsimp only; rw [dite_eq_left hbg]⟩
    · rw [dite_eq_right hpay] at hV; cases hV
  · rw [dite_eq_right hhdr] at hV; cases hV

/-- Pure properties of `slvs1_f64_max_nonneg` for finite nonneg `binary64` words. -/
theorem slvs1_f64_max_nonneg_sound {a b : BitVec 64}
    (haF : f64BitsIsFinite a = true) (haS : a >>> 63 = 0#64)
    (hbF : f64BitsIsFinite b = true) (hbS : b >>> 63 = 0#64) :
    let na := if (a &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else a
    let nb := if (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else b
    let res := if nb ≤ na then na else nb
    f64BitsIsFinite res = true ∧ res >>> 63 = 0#64 ∧
    f64BitsToRat a ≤ f64BitsToRat res ∧
    f64BitsToRat b ≤ f64BitsToRat res ∧
    (f64BitsToRat res = f64BitsToRat a ∨ f64BitsToRat res = f64BitsToRat b) := by
  have hnorm : ∀ u : BitVec 64, f64BitsIsFinite u = true → u >>> 63 = 0#64 →
      (if (u &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else u) = u := by
    intro u _ huS
    by_cases hz : (u &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64
    · rw [ite_eq_left hz]
      have hlt63 : u.toNat < 2 ^ 63 := by
        have hsh := congrArg BitVec.toNat huS
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hsh
        change u.toNat / 2 ^ 63 = 0 at hsh; have := u.isLt; omega
      have hmod := congrArg BitVec.toNat hz
      rw [BitVec.toNat_and, show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl] at hmod
      exact (BitVec.eq_of_toNat_eq (by change u.toNat = 0; omega)).symm
    · rw [ite_eq_right hz]
  dsimp only
  rw [hnorm a haF haS, hnorm b hbF hbS]
  by_cases hle : b ≤ a
  · rw [ite_eq_left hle]
    exact ⟨haF, haS, Rat.le_refl, (slvs_f64_nonneg_le_iff hbF hbS haF haS).mp hle, Or.inl rfl⟩
  · rw [ite_eq_right hle]
    have hab : a ≤ b := by rw [BitVec.le_def] at hle ⊢; omega
    exact ⟨hbF, hbS, (slvs_f64_nonneg_le_iff haF haS hbF hbS).mp hab, Rat.le_refl, Or.inr rfl⟩

end

#assert_std3 fb64WordAt_to_slot
#assert_std3 fb64WordAt_reads
#assert_std3 fb64Slot_store
#assert_std3 fb64ArrayAt_append
#assert_std3 fb64ArrayAt_reads
#assert_std3 fb64ArrayAt_split
#assert_std3 fb64ArrayAt_focus_slot
#assert_std3 fb64ArrayAt_set
#assert_std3 fb64WordAt_of_array64_two
#assert_std3 fb64WordAt_to_bytes
#assert_std3 fb64ArrayAt_of_bytes
#assert_std3 fb64ArrayAt_to_bytes
#assert_std3 inBuf_load_u64
#assert_std3 inBuf_load_u32
#assert_std3 inBuf_load_u32_at
#assert_std3 slvs1GetU32_add_word
#assert_std3 slvs1Align8_div8_mul8
#assert_std3 slvs1Align8_bv_eq
#assert_std3 fb64_encloses_iff_inIv
#assert_std3 fb64_encloses_of_inIv
#assert_std3 validInput_extract
#assert_std3 valPrefixOk_full_to_dagValIvOk
#assert_std3 slvs1_f64_max_nonneg_sound


namespace Kit

open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

public theorem ad_node_a_off {idx : BitVec 64} (hidx : idx.toNat < slvs1MaxNodes) :
    (64#64 + 16#64 * idx + 4#64).toNat = 8 * 8 + 4 * (4 * idx.toNat + 1) := by
  unfold slvs1MaxNodes at hidx
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    show (64#64 : BitVec 64).toNat = 64 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

public theorem ad_node_b_word {idx : BitVec 64} (hidx : idx.toNat < slvs1MaxNodes) :
    (64#64 + 16#64 * idx + 8#64).toNat / 8 = 8 + (4 * idx.toNat + 2) / 2 := by
  unfold slvs1MaxNodes at hidx
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    show (64#64 : BitVec 64).toNat = 64 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

public theorem ad_node_op_le_8 {ws : List (BitVec 64)} {P : Slvs1Problem} {idx : Nat}
    (hV : Slvs1ValidInput ws P) (hidx : idx < P.nNodes) :
    slvs1GetU32 ws 8 (4 * idx) ≤ 8 := by
  have hpay := (validInput_extract hV).2.1
  unfold slvs1CheckPayload slvs1CheckPayloadCore at hpay
  simp only [Bool.and_eq_true] at hpay
  have hchk := slvs1_allFin_sound _ hpay.1.1.1.1.1.1 ⟨idx, hidx⟩
  unfold slvs1CheckNodeWord at hchk; dsimp only at hchk
  by_cases hbad : (slvs1GetU32 ws 8 (4 * idx + 3) != 0 ||
      slvs1GetU32 ws 8 (4 * idx) > 8) = true
  · rw [hbad] at hchk; cases hchk
  · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hbad; omega

public theorem ad_node_op_of_eq {ws : List (BitVec 64)} {P : Slvs1Problem} {idx : Nat}
    (n : Nat) (hidx : idx < P.nNodes) (hNdEq : P.nodes ⟨idx, hidx⟩ = slvs1ExtractNode ws idx)
    (hOpLt : slvs1GetU32 ws 8 (4 * idx) ≤ 8) (hn : n ≤ 8)
    (heq : BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx)) = BitVec.ofNat 32 n) :
    (P.nodes ⟨idx, hidx⟩).op = (SlvsOp.ofNat? n).getD .const := by
  have hEqN : slvs1GetU32 ws 8 (4 * idx) = n := by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  rw [hNdEq]; unfold slvs1ExtractNode; rw [hEqN]

public theorem ad_node_op_word {idx : BitVec 64} (hidx : idx.toNat < slvs1MaxNodes) :
    (64#64 + 16#64 * idx).toNat / 8 = 8 + 4 * idx.toNat / 2 := by
  unfold slvs1MaxNodes at hidx
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

public theorem brep_fb64_sgn_pos_lo {wa : Fb64Word}
    (hpos : ∀ x : CReal, wa.Encloses x → (0 : CReal) < x) :
    wa.rad_m ≠ fb64IndetRad ∧ (0 : Rat) < (fb64ToKrawIv wa).lo := by
  have hfin : wa.rad_m ≠ fb64IndetRad := fun hind => by
    have h0 : (0 : CReal) < 0 := hpos 0 (Or.inl hind)
    exact absurd ((CReal.ofRat_lt_iff 0 0).mp h0) (by decide)
  have hlo := hpos (CReal.ofRat (fb64ToKrawIv wa).lo) (fb64_encloses_endpoints wa).1
  exact ⟨hfin, (CReal.ofRat_lt_iff 0 _).mp hlo⟩

public theorem bv64_align8_4x (n : Nat) (hn : n ≤ 65536) :
    ((4 * (BitVec.ofNat 32 n).setWidth 64 + 7) &&& ~~~7) =
      BitVec.ofNat 64 (slvs1Align8 (4 * n)) := by
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h4n : ((4 : BitVec 64) * (BitVec.ofNat 32 n).setWidth 64).toNat = 4 * n := by
    rw [bv32_setWidth64_ofNat n (by omega), BitVec.toNat_mul,
      show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h := slvs1Align8_bv_eq ((4 : BitVec 64) * (BitVec.ofNat 32 n).setWidth 64) (by omega)
  rw [h4n] at h; exact h

public theorem f64_one_bits :
    f64BitsIsFinite 0x3FF0000000000000#64 = true ∧
    f64BitsToRat 0x3FF0000000000000#64 = 1 := by
  have h := slvs_pack_normal_f64_rat (bexp := 1023) (sig := 2 ^ 52)
    (by decide) (by decide) (by decide) (by decide)
  have heq : BitVec.ofNat 64 (1023 * 2 ^ 52 + (2 ^ 52 - 2 ^ 52)) = 0x3FF0000000000000#64 := by
    decide
  rw [heq] at h
  refine ⟨h.1, ?_⟩
  rw [h.2.2, dyadicVal_eq_zpow]
  have h2 : ((Int.ofNat (2 ^ 52) : Int) : Rat) = (2 : Rat) ^ (52 : Int) := by
    rw [Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.natCast_pow, ← Rat.zpow_natCast]; rfl
  rw [h2, ← Rat.zpow_add (by decide)]
  have hz : (52 : Int) + (Int.ofNat 1023 - 1075) = 0 := by decide
  rw [hz]; rfl

public theorem f64_one_bits_rat :
    f64BitsIsFinite (4607182418800017408 : BitVec 64) = true ∧
    f64BitsToRat (4607182418800017408 : BitVec 64) = 1 := by
  have h := slvs_pack_normal_f64_rat (bexp := 1023) (sig := 2 ^ 52)
    (by decide) (by decide) (by decide) (by decide)
  have hu : BitVec.ofNat 64 (1023 * 2 ^ 52 + (2 ^ 52 - 2 ^ 52)) =
      (4607182418800017408 : BitVec 64) := by decide
  rw [hu] at h
  refine ⟨h.1, ?_⟩
  rw [h.2.2]
  have hs := slvs_dyadicVal_shift_nat 1 52 (-52)
  rw [show (1 : Int) * Int.ofNat (2 ^ 52) = Int.ofNat (2 ^ 52) by decide,
    show (-52 : Int) + Int.ofNat 52 = 0 by decide] at hs
  rw [show (Int.ofNat 1023 : Int) - 1075 = -52 by decide, hs, dyadicVal_eq_zpow,
    show ((1 : Int) : Rat) = 1 from rfl, show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one]

public theorem fb64List_getD_set_ne {ws : List Fb64Word} {i j : Nat} {w : Fb64Word}
    (hne : j ≠ i) :
    (ws.set i w).getD j fb64IndetWord = ws.getD j fb64IndetWord := by
  unfold List.getD; rw [List.getElem?_set_ne (Ne.symm hne)]

public theorem fb64List_getD_set_self {ws : List Fb64Word} {i : Nat} {w : Fb64Word}
    (hi : i < ws.length) :
    (ws.set i w).getD i fb64IndetWord = w := by
  unfold List.getD; rw [List.getElem?_set_self hi]; rfl

public theorem fb64_copy_sep {srcPtr dstPtr : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Fb64WordAt srcPtr w ⋆ Fb64Slot dstPtr ⋆ R) m) :
    let m1 := storeMem m i64 dstPtr w.mid_m
    let m2 := storeMem m1 i32 (dstPtr + 8#64) w.rad_m
    let m3 := storeMem m2 i32 (dstPtr + 12#64) w.exp
    loadVal m i64 srcPtr = some w.mid_m ∧ storeOk m i64 dstPtr ∧
    loadVal m1 i32 (srcPtr + 8#64) = some w.rad_m ∧ storeOk m1 i32 (dstPtr + 8#64) ∧
    loadVal m2 i32 (srcPtr + 12#64) = some w.exp ∧ storeOk m2 i32 (dstPtr + 12#64) ∧
    (Fb64WordAt srcPtr w ⋆ Fb64WordAt dstPtr w ⋆ R) m3 := by
  obtain ⟨mD, mR, hu1, hd1, ⟨dm, dr, de, hDst⟩, hRm⟩ :=
    sep_iff.mp (by fperm hm : (Fb64Slot dstPtr ⋆ (Fb64WordAt srcPtr w ⋆ R)) m)
  have hall : (Fb64WordAt srcPtr w ⋆ (cell64 dstPtr dm ⋆ cell (t := i32) (dstPtr + 8#64) dr ⋆
      cell (t := i32) (dstPtr + 12#64) de) ⋆ R) m :=
    by have h1 := sep_iff.mpr ⟨mD, mR, hu1, hd1, hDst, hRm⟩; fperm h1
  have hLd0 : loadVal m i64 srcPtr = some w.mid_m := by
    unfold Fb64WordAt at hall; exact loadVal_cell64 (by fperm hall : (cell64 srcPtr w.mid_m ⋆ _) m)
  obtain ⟨hok0, hm1⟩ := store_cell64 w.mid_m (by fperm hall : (cell64 dstPtr dm ⋆ _) m)
  have hLd1 : loadVal (storeMem m i64 dstPtr w.mid_m) i32 (srcPtr + 8#64) = some w.rad_m := by
    unfold Fb64WordAt at hm1
    exact loadVal_cell (t := i32) (by decide)
      (by fperm hm1 : (cell (t := i32) (srcPtr + 8#64) _ ⋆ _) _)
  obtain ⟨hok1, hm2⟩ := store_cell (t := i32) w.rad_m (by decide)
    (by fperm hm1 : (cell (t := i32) (dstPtr + 8#64) dr ⋆ _) _)
  have hLd2 : loadVal (storeMem (storeMem m i64 dstPtr w.mid_m) i32 (dstPtr + 8#64) w.rad_m)
      i32 (srcPtr + 12#64) = some w.exp := by
    unfold Fb64WordAt at hm2
    exact loadVal_cell (t := i32) (by decide)
      (by fperm hm2 : (cell (t := i32) (srcPtr + 12#64) _ ⋆ _) _)
  obtain ⟨hok2, hm3⟩ := store_cell (t := i32) w.exp (by decide)
    (by fperm hm2 : (cell (t := i32) (dstPtr + 12#64) de ⋆ _) _)
  refine ⟨hLd0, hok0, hLd1, hok1, hLd2, hok2, ?_⟩
  change (Fb64WordAt srcPtr w ⋆ (cell64 dstPtr w.mid_m ⋆ cell (t := i32) (dstPtr + 8#64) w.rad_m ⋆
    cell (t := i32) (dstPtr + 12#64) w.exp) ⋆ R) _; fperm hm3

public theorem ofInt32_ofBytes_toBytes4 (x : Int) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) = BitVec.ofInt 32 x := by
  have hmod : Int.toBytes 4 x = Int.toBytes 4 (BitVec.ofInt 32 x).toInt := by
    have hbyte : ∀ (a b : Int), a % 256 = b % 256 → UInt8.ofInt a = UInt8.ofInt b := by
      intro a b h; unfold UInt8.ofInt; congr 1; omega
    have hdiv : (BitVec.ofInt 32 x).toInt % (2 ^ 32 : Int) = x % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
      have hlt : (x % ((2 ^ 32 : Nat) : Int)).toNat < 2 ^ 32 := by omega
      split <;> omega
    simp only [Int.toBytes, List.cons.injEq, and_true]
    exact ⟨hbyte _ _ (by omega), hbyte _ _ (by omega), hbyte _ _ (by omega), hbyte _ _ (by omega)⟩
  rw [hmod]
  simpa using BitVec.ofInt_ofBytes_toBytes 32 4 rfl (BitVec.ofInt 32 x)

public theorem scr_focus_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P (tmps.set k w') v2fWs
          valWs resWs dWs jWs ⋆ R) m' := by
  unfold Slvs1ScrMem at hm ⊢
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
    (if P.resOnly then emp
     else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
          Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆ R
  have hm1 : (Fb64ArrayAt scrPtr tmps ⋆ rest) m := by dsimp only [rest]; fperm hm
  have hm2 := fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Fb64ArrayAt scrPtr (tmps.take k) ⋆
      Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (16 * (k + 1))) (tmps.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Fb64ArrayAt scrPtr (tmps.set k w') ⋆ rest) m' := fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [rest] at hm3; fperm hm3

public theorem scr_read_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < tmps.length) (hwf : (tmps.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * j)) (tmps.getD j fb64IndetWord) := by
  unfold Slvs1ScrMem at hm
  have hm' : (Fb64ArrayAt scrPtr tmps ⋆
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

public theorem scr_read_val {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs1Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < valWs.length) (hwf : (valWs.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars) + BitVec.ofNat 64 (16 * j))
      (valWs.getD j fb64IndetWord) := by
  unfold Slvs1ScrMem at hm
  have hm' : (Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
      (array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

public theorem slvs1_valid_word_bounds {ws : List (BitVec 64)} {P : Slvs1Problem}
    (hV : Slvs1ValidInput ws P) :
    let mU32 := slvs1Align8 (4 * P.mEqs) / 8
    let wConsts := 8 + 2 * P.nNodes
    let wEq := wConsts + P.nConsts
    let wFree := wEq + mU32
    let wXStar := wFree + mU32
    let wBRad := wXStar + P.nVars
    let wRMat := wBRad + P.mEqs
    let wXRad := wRMat + (if P.resOnly then 0 else P.mEqs * P.mEqs)
    let wGuard := wXRad + (if P.boxGdt then P.nVars else 0)
    wGuard + (if P.boxGdt ∧ P.nGuards > 0 then slvs1Align8 (4 * P.nGuards) / 8 else 0) =
      ws.length := by
  have hE := validInput_extract hV
  have hlen := hE.2.2.2.2.2.2.2.2.1
  have hfl := P.hflags
  have hws8 : 8 ≤ ws.length := by
    have hh := hE.1; unfold slvs1CheckHeader at hh
    by_cases h8 : ws.length < 8
    · rw [ite_eq_left h8] at hh; cases hh
    · omega
  have hval : slvs1ValidDims P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards = true :=
    Classical.byContradiction fun hnf => by
      have h0 : slvs1ExpectedBytes P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards = 0 := by
        unfold slvs1ExpectedBytes; rw [ite_eq_right hnf]
      omega
  unfold slvs1ExpectedBytes slvs1PayloadBytesRaw slvs1HdrBytes at hlen
  rw [ite_eq_left hval] at hlen
  have ha1 := slvs1Align8_div8_mul8 (4 * P.mEqs)
  have ha2 := slvs1Align8_div8_mul8 (4 * P.nGuards)
  rw [← hfl.2.1, ← hfl.2.2, Nat.mul_assoc 8 P.mEqs P.mEqs] at hlen; dsimp only
  rcases Bool.eq_false_or_eq_true P.resOnly with hro | hro <;>
    rcases Bool.eq_false_or_eq_true P.boxGdt with hbg | hbg <;> by_cases hng0 : 0 < P.nGuards <;>
    simp only [hro, hbg, hng0, Bool.false_eq_true, and_self, and_false, false_and,
      ↓reduceIte] at hlen ⊢ <;> omega

public theorem wp_join0_jump {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {α : Type _} {Inv : α → Mem 64 → Prop} {Jend : Cont []}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hJend : ∀ st m', Inv st m' → Jend () m')
    (hentry : ∀ J : Cont [], (∀ st m', Inv st m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump Jend ()) Blocks.nil) entry) m :=
  wp_join_state0 (α := α) (Inv := Inv) (fun _ st m' hI => hJend st m' hI) hentry

public theorem wp_join1_pure {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

public theorem ad_node_val_ptr_eq (scrPtr : BitVec 64) (nv : Nat) (hnv : nv ≤ 2048) :
    scrPtr + 160 + (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) =
      scrPtr + BitVec.ofNat 64 (slvs1OffVal nv) := by
  rw [bv64_align8_4x nv (by omega)]
  unfold slvs1OffVal slvs1TmpBytes
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    show (160 : BitVec 64).toNat = 160 from rfl]
  rw [Nat.add_mod 160, Nat.mod_mod, ← Nat.add_mod]

public theorem u32_hi_eq {ws : List (BitVec 64)} {k : Nat} (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)))) =
      BitVec.ofNat 32 (slvs1GetU32 ws 0 (2 * k + 1)) := by
  have hdr : List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)) =
      Int.toBytes 4 ((ws[k]'hw).toInt / 256 / 256 / 256 / 256) := rfl
  rw [hdr, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (0 + (2 * k + 1) / 2) 0#64 = ws[k]'hw := by
    have hk : 0 + (2 * k + 1) / 2 = k := by omega
    rw [hk]; simp [List.getD, hw]
  unfold slvs1GetU32
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (1 == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hgetD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := (ws[k]'hw).isLt; split <;> omega

public theorem u32_hi_eq_at {ws : List (BitVec 64)} {k w0 j : Nat}
    (hk : k = w0 + j / 2) (hjod : j % 2 = 1) (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  have hdr : List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)) =
      Int.toBytes 4 ((ws[k]'hw).toInt / 256 / 256 / 256 / 256) := rfl
  rw [hdr, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (w0 + j / 2) 0#64 = ws[k]'hw := by subst hk; simp [List.getD, hw]
  unfold slvs1GetU32
  simp only [hjod, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hgetD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := (ws[k]'hw).isLt; split <;> omega

public theorem u32_lo_eq {ws : List (BitVec 64)} {k : Nat} (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt))) =
      BitVec.ofNat 32 (slvs1GetU32 ws 0 (2 * k)) := by
  have htk : List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt) = Int.toBytes 4 (ws[k]'hw).toInt := rfl
  rw [htk, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (0 + 2 * k / 2) 0#64 = ws[k]'hw := by
    have hk : 0 + 2 * k / 2 = k := by omega
    rw [hk]; simp [List.getD, hw]
  unfold slvs1GetU32
  simp only [show 2 * k % 2 = 0 by omega, beq_self_eq_true, ↓reduceIte, hgetD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := (ws[k]'hw).isLt; split <;> omega

public theorem u32_lo_eq_at {ws : List (BitVec 64)} {k w0 j : Nat}
    (hk : k = w0 + j / 2) (hjev : j % 2 = 0) (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  have htk : List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt) = Int.toBytes 4 (ws[k]'hw).toInt := rfl
  rw [htk, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (w0 + j / 2) 0#64 = ws[k]'hw := by subst hk; simp [List.getD, hw]
  unfold slvs1GetU32; simp only [hjev, beq_self_eq_true, ↓reduceIte, hgetD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := (ws[k]'hw).isLt; split <;> omega

public theorem scr_read_tmp_set0_after1 {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs1Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {w0 w1 : Fb64Word} (hL : tmps.length = slvs1TmpBalls)
    (hwf0 : w0.Wf)
    (hm : (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P ((tmps.set 0 w0).set 1 w1) v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m scrPtr w0 := by
  have h := scr_read_tmp hm (j := 0) (by rw [List.length_set, List.length_set, hL]; decide)
    (by rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide)]
        exact hwf0)
  rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide),
    show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at h
  exact h

public theorem scr_read_tmp_set_self {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs1Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} {w : Fb64Word} (hk : k < tmps.length) (hwf : w.Wf)
    (hm : (array64 inPtr ws ⋆
      Slvs1ScrMem scrPtr P (tmps.set k w) v2fWs valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * k)) w := by
  have h := scr_read_tmp hm (j := k) (by rw [List.length_set]; exact hk)
    (by rw [fb64List_getD_set_self hk]; exact hwf)
  rwa [fb64List_getD_set_self hk] at h

public theorem u32_load_at_eq {ws : List (BitVec 64)} {w0 j off : Nat}
    (hoff : off = 8 * w0 + 4 * j) (hw : 8 * (off / 8) / 8 < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop (off - 8 * (off / 8))
      (Int.toBytes 8 (ws[8 * (off / 8) / 8]'hw).toInt)))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  subst hoff
  have hw' : w0 + j / 2 < ws.length := by omega
  have hget : ws[8 * ((8 * w0 + 4 * j) / 8) / 8]'hw = ws[w0 + j / 2]'hw' := by congr 1; omega
  rw [hget]
  rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
  · rw [show 8 * w0 + 4 * j - 8 * ((8 * w0 + 4 * j) / 8) = 0 by omega, List.drop_zero]
    exact u32_lo_eq_at rfl hev hw'
  · rw [show 8 * w0 + 4 * j - 8 * ((8 * w0 + 4 * j) / 8) = 4 by omega]
    exact u32_hi_eq_at rfl hodd hw'

end Kit

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
