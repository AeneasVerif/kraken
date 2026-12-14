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

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
