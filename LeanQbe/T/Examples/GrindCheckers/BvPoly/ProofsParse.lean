/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.BvPoly.ProofsParse`: SoA Slice, Parser, & Stream-Accumulation WP Proofs

Proves (`set_option framecalc.check true`, `<= std3`) the shared 64-bit SoA term-slice and
parser lemmas plus the parsing/header/stream-accumulation C0 functions of `bvpoly_module`:
`bvpoly_poly_end`, `bvpoly_width_mask`, `bvpoly_mode_ok`, `bvpoly_init_acc`, `bvpoly_acc_pairs`,
and `bvpoly_acc_hyps`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure 64-Bit Array, SoA Term Slice, & Parser Helpers -/

private theorem bv64_addr_mul8 (p x : BitVec 64) :
    p + BitVec.ofNat 64 (8 * x.toNat) = p + x * 8#64 :=
  (Common.addr_mul8 p x x.toNat rfl).symm

private theorem bv64_add1_of_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1).toNat = x.toNat + 1 :=
  Common.bv64_add1_toNat x (Nat.lt_of_le_of_lt h y.isLt)

public theorem bv64_add1_lt {x y : BitVec 64} (hxy : x.toNat < y.toNat) (hy : y.toNat < 2 ^ 30) :
    (x + 1).toNat = x.toNat + 1 :=
  Common.bv64_add1_toNat x (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hxy hy)) (by decide))

public theorem bv64_add1_le {x y : BitVec 64} (hxy : x.toNat ≤ y.toNat) (hy : y.toNat < 2 ^ 30) :
    (x + 1).toNat = x.toNat + 1 :=
  Common.bv64_add1_toNat x (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hxy hy))
    (by decide))

public theorem bv64_sub1_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (show (1#64 : BitVec 64) ≤ x from hx)

public theorem getD0_set_self (ws : List (BitVec 64)) (k : Nat) (v : BitVec 64)
    (hk : k < ws.length) :
    (ws.set k v).getD k 0#64 = v :=
  Common.getD_set_self ws k v 0#64 hk

public theorem getD0_set_ne (ws : List (BitVec 64)) (k j : Nat) (v : BitVec 64) (hne : j ≠ k) :
    (ws.set k v).getD j 0#64 = ws.getD j 0#64 :=
  Common.getD_set_ne ws k j v 0#64 hne

public theorem getD0_eq_getElem (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    ws.getD k 0#64 = ws[k] :=
  Common.getD_eq_getElem ws k 0#64 hk

public theorem getElem_eq_getD0 (ws : List (BitVec 64)) {i j : Nat}
    (hi : i < ws.length) (hij : i = j) :
    ws[i] = ws.getD j 0#64 :=
  Common.getElem_eq_getD ws 0#64 hi hij

private theorem cap_add_lt_mul {k : Nat} (hk : 1 ≤ k) {cap i : Nat} (hi : i < cap) :
    i < k * cap :=
  Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_of_eq (Nat.one_mul cap).symm)
    (Nat.mul_le_mul_right cap hk))

private theorem cap_add_lt_two_mul_add {cap x y : Nat} (hx : x < cap) :
    cap + x < 2 * cap + y :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx cap)
    (Nat.le_trans (Nat.le_of_eq (Nat.two_mul cap).symm) (Nat.le_add_right _ y))

private theorem termAt_write_self (ws : List (BitVec 64)) (cap i : Nat) (c m0 m1 : BitVec 64)
    (hi : i < cap) (hlen : 3 * cap ≤ ws.length) :
    termAt (((ws.set i c).set (cap + i) m0).set (2 * cap + i) m1) cap i = ⟨c, m0, m1⟩ := by
  unfold termAt
  have hlt2 : i < 2 * cap + i :=
    Nat.lt_of_lt_of_le (cap_add_lt_mul (by decide : 1 ≤ 2) hi) (Nat.le_add_right _ i)
  have hlt1 : i < cap + i :=
    Nat.lt_of_lt_of_le hi (Nat.le_add_right cap i)
  have hc : (((ws.set i c).set (cap + i) m0).set (2 * cap + i) m1).getD i 0#64 = c := by
    rw [getD0_set_ne _ (2 * cap + i) i _ (Nat.ne_of_lt hlt2),
      getD0_set_ne _ (cap + i) i _ (Nat.ne_of_lt hlt1),
      getD0_set_self _ i c (Nat.lt_of_lt_of_le (cap_add_lt_mul (by decide : 1 ≤ 3) hi) hlen)]
  have hm0 : (((ws.set i c).set (cap + i) m0).set (2 * cap + i) m1).getD (cap + i) 0#64 = m0 := by
    rw [getD0_set_ne _ (2 * cap + i) (cap + i) _ (Nat.ne_of_lt (cap_add_lt_two_mul_add hi)),
      getD0_set_self _ (cap + i) m0 (by
        rw [List.length_set]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi cap)
          (Nat.le_trans (Nat.le_of_eq (Nat.two_mul cap).symm)
            (Nat.le_trans (Nat.mul_le_mul_right cap (by decide : 2 ≤ 3)) hlen)))]
  have hm1 : (((ws.set i c).set (cap + i) m0).set (2 * cap + i) m1).getD (2 * cap + i) 0#64 =
      m1 := by
    rw [getD0_set_self _ (2 * cap + i) m1 (by
      simp only [List.length_set]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (2 * cap))
        (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul 2 cap).symm) hlen))]
  rw [hc, hm0, hm1]

private theorem termAt_write_ne (ws : List (BitVec 64)) (cap i j : Nat) (c m0 m1 : BitVec 64)
    (hi : i < cap) (hj : j < cap) (hne : j ≠ i) :
    termAt (((ws.set i c).set (cap + i) m0).set (2 * cap + i) m1) cap j = termAt ws cap j := by
  unfold termAt
  have h1 : j < 2 * cap + i :=
    Nat.lt_of_lt_of_le (cap_add_lt_mul (by decide : 1 ≤ 2) hj) (Nat.le_add_right _ i)
  have h2 : j < cap + i := Nat.lt_of_lt_of_le hj (Nat.le_add_right cap i)
  have h3 : i < cap + j := Nat.lt_of_lt_of_le hi (Nat.le_add_right cap j)
  have h4 : i < 2 * cap + j :=
    Nat.lt_of_lt_of_le (cap_add_lt_mul (by decide : 1 ≤ 2) hi) (Nat.le_add_right _ j)
  rw [getD0_set_ne _ (2 * cap + i) j _ (Nat.ne_of_lt h1),
    getD0_set_ne _ (cap + i) j _ (Nat.ne_of_lt h2),
    getD0_set_ne _ i j _ hne,
    getD0_set_ne _ (2 * cap + i) (cap + j) _ (Nat.ne_of_lt (cap_add_lt_two_mul_add hj)),
    getD0_set_ne _ (cap + i) (cap + j) _ (fun h => hne (Nat.add_left_cancel h)),
    getD0_set_ne _ i (cap + j) _ (Nat.ne_of_lt h3).symm,
    getD0_set_ne _ (2 * cap + i) (2 * cap + j) _ (fun h => hne (Nat.add_left_cancel h)),
    getD0_set_ne _ (cap + i) (2 * cap + j) _ (Nat.ne_of_lt (cap_add_lt_two_mul_add hi)).symm,
    getD0_set_ne _ i (2 * cap + j) _ (Nat.ne_of_lt h4).symm]

public theorem termsSlice_snoc (ws : List (BitVec 64)) (cap lo n : Nat) :
    termsSlice ws cap lo (n + 1) = termsSlice ws cap lo n ++ [termAt ws cap (lo + n)] := by
  simp only [termsSlice, List.range_succ, List.map_append, List.map_cons, List.map_nil]

public theorem termsSlice_append (ws : List (BitVec 64)) (cap lo n1 n2 : Nat) :
    termsSlice ws cap lo (n1 + n2) =
      termsSlice ws cap lo n1 ++ termsSlice ws cap (lo + n1) n2 := by
  induction n2 with
  | zero => simp only [Nat.add_zero, termsSlice, List.range_zero, List.map_nil, List.append_nil]
  | succ n2 ih =>
    rw [← Nat.add_assoc, termsSlice_snoc, ih, termsSlice_snoc, List.append_assoc, Nat.add_assoc]

public theorem termsSlice_sub_of_eq {ws1 ws2 : List (BitVec 64)} {cap lo hi : Nat}
    (hle : lo ≤ hi) (h : termsSlice ws1 cap 0 hi = termsSlice ws2 cap 0 hi) :
    termsSlice ws1 cap 0 lo = termsSlice ws2 cap 0 lo ∧
    termsSlice ws1 cap lo (hi - lo) = termsSlice ws2 cap lo (hi - lo) := by
  have h1 := termsSlice_append ws1 cap 0 lo (hi - lo)
  have h2 := termsSlice_append ws2 cap 0 lo (hi - lo)
  simp only [Nat.zero_add, Nat.add_sub_of_le hle] at h1 h2
  rw [h1, h2] at h
  have hlen : (termsSlice ws1 cap 0 lo).length = (termsSlice ws2 cap 0 lo).length := by
    simp only [termsSlice, List.length_map, List.length_range]
  exact List.append_inj h hlen

public theorem termsSlice_write_lt (ws : List (BitVec 64)) (cap lo len idx : Nat)
    (c m0 m1 : BitVec 64) (hhi : lo + len ≤ idx) (hidx : idx < cap) :
    termsSlice (((ws.set idx c).set (cap + idx) m0).set (2 * cap + idx) m1) cap lo len =
      termsSlice ws cap lo len := by
  unfold termsSlice
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact termAt_write_ne ws cap idx (lo + k) c m0 m1 hidx
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk lo) (Nat.le_trans hhi (Nat.le_of_lt hidx)))
    (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk lo) hhi))

public theorem termsSlice_write_snoc (ws : List (BitVec 64)) (cap lo len : Nat)
    (c m0 m1 : BitVec 64) (hhi : lo + len < cap) (hlen : 3 * cap ≤ ws.length) :
    termsSlice (((ws.set (lo + len) c).set (cap + (lo + len)) m0).set
      (2 * cap + (lo + len)) m1) cap lo (len + 1) =
      termsSlice ws cap lo len ++ [⟨c, m0, m1⟩] := by
  rw [termsSlice_snoc, termsSlice_write_lt ws cap lo len (lo + len) c m0 m1 (Nat.le_refl _) hhi,
      termAt_write_self ws cap (lo + len) c m0 m1 hhi hlen]

public theorem termsSlice_take_eq (ws : List (BitVec 64)) (cap lo len : Nat)
    (hhi : lo + len ≤ cap) (_h3 : 3 * cap ≤ ws.length) :
    termsSlice (ws.take (3 * cap)) cap lo len = termsSlice ws cap lo len := by
  unfold termsSlice
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  unfold termAt
  simp only [List.getD_eq_getElem?_getD]
  have hlt : lo + k < cap := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk lo) hhi
  rw [List.getElem?_take_of_lt (cap_add_lt_mul (by decide : 1 ≤ 3) hlt),
      List.getElem?_take_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt cap)
        (Nat.le_trans (Nat.le_of_eq (Nat.two_mul cap).symm)
          (Nat.mul_le_mul_right cap (by decide : 2 ≤ 3)))),
      List.getElem?_take_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt (2 * cap))
        (Nat.le_of_eq (Nat.succ_mul 2 cap).symm))]

private theorem evalSop_snoc {w : Nat} (env : Nat → BitVec w)
    (xs : List (List BvTerm × List BvTerm)) (a b : List BvTerm) :
    evalSop env (xs ++ [(a, b)]) = evalSop env xs + evalPoly env a * evalPoly env b := by
  induction xs with
  | nil => simp only [List.nil_append, evalSop, BitVec.zero_add, BitVec.add_zero]
  | cons x rest ih =>
    rcases x with ⟨u, v⟩
    simp only [List.cons_append, evalSop, ih, BitVec.add_assoc]

private theorem parsePairsAt_add (ws : List (BitVec 64)) :
    ∀ (k1 k2 pos : Nat) {xs ys : List (List BvTerm × List BvTerm)} {pos1 pos2 : Nat},
      parsePairsAt ws k1 pos = some (xs, pos1) →
      parsePairsAt ws k2 pos1 = some (ys, pos2) →
      parsePairsAt ws (k1 + k2) pos = some (xs ++ ys, pos2)
  | 0, k2, pos, xs, ys, pos1, pos2, h1, h2 => by
    simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa only [Nat.zero_add, List.nil_append] using h2
  | k1 + 1, k2, pos, xs, ys, pos1, pos2, h1, h2 => by
    simp only [parsePairsAt, Option.bind_eq_bind] at h1
    cases ha : parsePolyAt ws pos with
    | none => rw [ha] at h1; simp at h1
    | some pa =>
      rcases pa with ⟨a, p1⟩
      rw [ha, Option.bind_some] at h1
      cases hb : parsePolyAt ws p1 with
      | none => rw [hb] at h1; simp at h1
      | some pb =>
        rcases pb with ⟨b, p2⟩
        rw [hb, Option.bind_some] at h1
        cases hr : parsePairsAt ws k1 p2 with
        | none => rw [hr] at h1; simp at h1
        | some pr =>
          rcases pr with ⟨rest, pe⟩
          rw [hr, Option.bind_some] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          rw [Nat.succ_add]
          simp only [parsePairsAt, Option.bind_eq_bind, ha, hb, Option.bind_some]
          rw [parsePairsAt_add ws k1 k2 p2 hr h2]
          simp only [Option.bind_some, List.cons_append]

private theorem parsePolysAt_add (ws : List (BitVec 64)) :
    ∀ (k1 k2 pos : Nat) {xs ys : List (List BvTerm)} {pos1 pos2 : Nat},
      parsePolysAt ws k1 pos = some (xs, pos1) →
      parsePolysAt ws k2 pos1 = some (ys, pos2) →
      parsePolysAt ws (k1 + k2) pos = some (xs ++ ys, pos2)
  | 0, k2, pos, xs, ys, pos1, pos2, h1, h2 => by
    simp only [parsePolysAt, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa only [Nat.zero_add, List.nil_append] using h2
  | k1 + 1, k2, pos, xs, ys, pos1, pos2, h1, h2 => by
    simp only [parsePolysAt, Option.bind_eq_bind] at h1
    cases hp : parsePolyAt ws pos with
    | none => rw [hp] at h1; simp at h1
    | some pa =>
      rcases pa with ⟨a, p1⟩
      rw [hp, Option.bind_some] at h1
      cases hr : parsePolysAt ws k1 p1 with
      | none => rw [hr] at h1; simp at h1
      | some pr =>
        rcases pr with ⟨rest, pe⟩
        rw [hr, Option.bind_some] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [Nat.succ_add]
        simp only [parsePolysAt, Option.bind_eq_bind, hp, Option.bind_some]
        rw [parsePolysAt_add ws k1 k2 p1 hr h2]
        simp only [Option.bind_some, List.cons_append]

public theorem decodeTermsAt_length (ws : List (BitVec 64)) (pos : Nat) :
    ∀ k : Nat, (decodeTermsAt ws pos k).length = k
  | 0 => rfl
  | k + 1 => by simp only [decodeTermsAt, List.length_cons, decodeTermsAt_length ws (pos + 3) k]

public theorem decodeTermsAt_getElem (ws : List (BitVec 64)) :
    ∀ (k pos j : Nat) (hj : j < k),
      (decodeTermsAt ws pos k)[j]'(by rw [decodeTermsAt_length]; exact hj) =
        ⟨ws.getD (pos + 3 * j) 0#64, ws.getD (pos + 3 * j + 1) 0#64,
         ws.getD (pos + 3 * j + 2) 0#64⟩
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, pos, 0, _ => by
    simp only [decodeTermsAt, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
  | k + 1, pos, j + 1, hj => by
    have hj' : j < k := Nat.lt_of_succ_lt_succ hj
    have ih := decodeTermsAt_getElem ws k (pos + 3) j hj'
    change (decodeTermsAt ws (pos + 3) k)[j]'(by rw [decodeTermsAt_length]; exact hj') = _
    have hidx : pos + 3 + 3 * j = pos + 3 * (j + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (3 * j) 3, ← Nat.add_assoc]
    rw [ih, hidx]

private theorem decodeTermsAt_take_eq (ws : List (BitVec 64)) (lo pos : Nat) :
    ∀ (k hi : Nat), pos + 3 * k ≤ hi → lo + hi ≤ ws.length →
      decodeTermsAt ((ws.drop lo).take hi) pos k = decodeTermsAt ws (lo + pos) k
  | 0, _, _, _ => rfl
  | k + 1, hi, hle, hws => by
    simp only [decodeTermsAt]
    have hget : ∀ off, off < hi →
        ((ws.drop lo).take hi).getD off 0#64 = ws.getD (lo + off) 0#64 := by
      intro off hoff
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hoff, List.getElem?_drop]
    have hp3 : pos + 3 + 3 * k ≤ hi := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (3 * k) 3, ← Nat.add_assoc] at hle
      exact hle
    have hp2 : pos + 2 < hi := Nat.lt_of_lt_of_le (Nat.lt_succ_self (pos + 2))
      (Nat.le_trans (Nat.le_add_right (pos + 3) (3 * k)) hp3)
    have hp1 : pos + 1 < hi := Nat.lt_trans (Nat.lt_succ_self (pos + 1)) hp2
    have hp0 : pos < hi := Nat.lt_trans (Nat.lt_succ_self pos) hp1
    rw [hget pos hp0, hget (pos + 1) hp1, hget (pos + 2) hp2,
        decodeTermsAt_take_eq ws lo (pos + 3) k hi hp3 hws,
        ← Nat.add_assoc lo pos 1, ← Nat.add_assoc lo pos 2, ← Nat.add_assoc lo pos 3]

public theorem parsePolyAt_elim {ws : List (BitVec 64)} {lo hi : Nat} {poly : List BvTerm}
    (h : parsePolyAt ws lo = some (poly, hi)) :
    lo < ws.length ∧
    (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
    3 * (ws.getD lo 0#64).toNat ≤ ws.length - lo - 1 ∧
    poly = decodeTermsAt ws (lo + 1) (ws.getD lo 0#64).toNat ∧
    hi = lo + 1 + 3 * (ws.getD lo 0#64).toNat := by
  unfold parsePolyAt at h
  by_cases hlt : lo < ws.length
  · simp only [hlt, ↓reduceIte] at h
    by_cases hok : (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
        3 * (ws.getD lo 0#64).toNat ≤ ws.length - lo - 1
    · simp only [hok, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨hlt, hok.1, hok.2, h.1.symm, h.2.symm⟩
    · simp only [hok, ↓reduceIte] at h; cases h
  · simp only [hlt, ↓reduceIte] at h; cases h

private theorem parsePolyAt_slice {ws : List (BitVec 64)} {lo hi : Nat} {poly : List BvTerm}
    (h : parsePolyAt ws lo = some (poly, hi)) :
    parsePolyAt ((ws.drop lo).take (hi - lo)) 0 = some (poly, hi - lo) := by
  obtain ⟨hlt, hnt, h3, hpoly, hhi⟩ := parsePolyAt_elim h
  have hdiff : hi - lo = 1 + 3 * (ws.getD lo 0#64).toNat := by
    rw [hhi, Nat.add_assoc, Nat.add_sub_cancel_left]
  have h13 : 1 + 3 * (ws.getD lo 0#64).toNat ≤ ws.length - lo := by
    rw [Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add_right h3 1)
      (Nat.le_of_eq (Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)))
  have hlen : ((ws.drop lo).take (hi - lo)).length = 1 + 3 * (ws.getD lo 0#64).toNat := by
    rw [List.length_take, List.length_drop, hdiff, Nat.min_eq_left h13]
  have hlt0 : 0 < hi - lo := by rw [hdiff]; exact Nat.add_pos_left Nat.zero_lt_one _
  have hget0 : ((ws.drop lo).take (hi - lo)).getD 0 0#64 = ws.getD lo 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt0,
      List.getElem?_drop, Nat.add_zero]
  have hpos : 0 < ((ws.drop lo).take (hi - lo)).length := by
    rw [hlen]; exact Nat.add_pos_left Nat.zero_lt_one _
  have hok : (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
      3 * (ws.getD lo 0#64).toNat ≤ ((ws.drop lo).take (hi - lo)).length - 0 - 1 := by
    refine ⟨hnt, ?_⟩
    rw [hlen, Nat.sub_zero, Nat.add_comm 1, Nat.add_sub_cancel]
    exact Nat.le_refl _
  unfold parsePolyAt
  simp only [hpos, hget0, hok, and_self, ↓reduceIte]
  have hdec := decodeTermsAt_take_eq ws lo 1 (ws.getD lo 0#64).toNat (hi - lo)
    (Nat.le_of_eq hdiff.symm) (by
      rw [hdiff]
      exact Nat.le_trans (Nat.add_le_add_left h13 lo)
        (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt hlt))))
  rw [hdec, ← hpoly]
  simp only [Option.some.injEq, Prod.mk.injEq]
  exact ⟨trivial, hdiff.symm⟩

private theorem parsePolyAt_slice_len {ws : List (BitVec 64)} {lo hi : Nat} {poly : List BvTerm}
    (h : parsePolyAt ws lo = some (poly, hi)) :
    parsePolyAt ((ws.drop lo).take (hi - lo)) 0 =
      some (poly, ((ws.drop lo).take (hi - lo)).length) := by
  obtain ⟨hlt, _, h3, _, hhi⟩ := parsePolyAt_elim h
  have hdiff : hi - lo ≤ ws.length - lo := by
    rw [hhi, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add_right h3 1)
      (Nat.le_of_eq (Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)))
  have hlen : ((ws.drop lo).take (hi - lo)).length = hi - lo := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left hdiff]
  rw [hlen]
  exact parsePolyAt_slice h

public theorem evalPoly_take_snoc {w : Nat} (env : Nat → BitVec w) (xs : List BvTerm)
    (i : Nat) (hi : i < xs.length) :
    evalPoly env (xs.take (i + 1)) = evalPoly env (xs.take i) + evalTerm env xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, evalPoly_snoc]

private theorem length_drop_take_lt {α : Type} {xs : List α} {a b N : Nat} (h : xs.length < N) :
    ((xs.drop a).take b).length < N := by
  rw [List.length_take, List.length_drop]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)) h

public theorem array64_split (p : BitVec 64) (ws : List (BitVec 64)) (k : Nat)
    (hk : k ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) p ws =
      (array (t := i64) p (ws.take k) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
  simp only [← array64_eq_array]; exact Common.array64_split p ws k hk hfit

private theorem array64_split_mid (p : BitVec 64) (ws : List (BitVec 64)) (a b : Nat)
    (hab : a ≤ b) (hb : b ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) (p + BitVec.ofNat 64 (8 * a)) (ws.drop a) =
      (array (t := i64) (p + BitVec.ofNat 64 (8 * a)) ((ws.drop a).take (b - a)) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * b)) (ws.drop b)) := by
  have hdLen : (ws.drop a).length = ws.length - a := List.length_drop
  have hba : b - a ≤ (ws.drop a).length := by rw [hdLen]; exact Nat.sub_le_sub_right hb a
  have hdfit : 8 * (ws.drop a).length ≤ 2 ^ 64 := by
    rw [hdLen]; exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.sub_le _ _)) hfit
  have h2 := array64_split (p + BitVec.ofNat 64 (8 * a)) (ws.drop a) (b - a) hba hdfit
  have haddr : p + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * (b - a)) =
      p + BitVec.ofNat 64 (8 * b) := by
    rw [BitVec.add_assoc]; congr 1
    rw [← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_of_le hab]
  rwa [haddr, List.drop_drop, Nat.add_sub_of_le hab] at h2

public theorem array64_split_slice (p : BitVec 64) (ws : List (BitVec 64)) (a b : Nat)
    (hab : a ≤ b) (hb : b ≤ ws.length) (hfit : 8 * ws.length < 2 ^ 64) :
    array (t := i64) p ws =
      (array (t := i64) p (ws.take a) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * a)) ((ws.drop a).take (b - a)) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * b)) (ws.drop b)) := by
  have h1 := array64_split p ws a (Nat.le_trans hab hb) (Nat.le_of_lt hfit)
  have h2 := array64_split_mid p ws a b hab hb (Nat.le_of_lt hfit)
  rw [h2] at h1
  simpa only [sep_assoc] using h1

private theorem array64_split_pair (p : BitVec 64) (ws : List (BitVec 64)) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ ws.length) (hfit : 8 * ws.length < 2 ^ 64) :
    array (t := i64) p ws =
      (array (t := i64) p (ws.take a) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * a)) ((ws.drop a).take (b - a)) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * b)) ((ws.drop b).take (c - b)) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * c)) (ws.drop c)) := by
  have h1 := array64_split_slice p ws a b hab (Nat.le_trans hbc hc) hfit
  have h2 := array64_split_mid p ws b c hbc hc (Nat.le_of_lt hfit)
  rw [h2] at h1
  simpa only [sep_assoc] using h1

/-! ## 2. WP Proofs for Header, Parsing, & Stream Accumulation Primitives -/

/-- `bvpoly_poly_end` satisfies `polyEndSpec`. -/
public theorem bvpoly_poly_end_wp (Γ : Env) :
    ∀ xs m Q X, polyEndSpec xs m Q X → Func.wp Γ bvpoly_poly_end_body xs m Q X := by
  rintro ⟨buf, buflen, pos, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hlen, hlt30, hQ⟩
  unfold Func.wp bvpoly_poly_end_body
  sym =>
    fsteps
    · tactic => intro h; exact absurd rfl h
    · tactic => intro h; exact absurd rfl h
    · tactic => intro h; exact absurd rfl h
    · tactic =>
        rename_i hposLt hntLe
        intro _
        have hposLt' : pos.toNat < bs.length := by wnf_omega
        have hntLe' : (bs.getD pos.toNat 0#64).toNat ≤ 0x10000000 := by
          rw [getD0_eq_getElem bs _ hposLt']; wnf_omega
        have h3Le' : 3 * (bs.getD pos.toNat 0#64).toNat ≤ bs.length - pos.toNat - 1 := by
          rw [getD0_eq_getElem bs _ hposLt']; wnf_omega
        have hend : (pos + 1 + 3 * bs[pos.toNat]'hposLt').toNat =
            pos.toNat + 1 + 3 * (bs.getD pos.toNat 0#64).toNat := by
          rw [← getD0_eq_getElem bs _ hposLt']; wnf_omega
        refine ⟨hposLt', ?_, ?_,
          decodeTermsAt bs (pos.toNat + 1) (bs.getD pos.toNat 0#64).toNat, ?_⟩
        · rw [hend, Nat.add_assoc, Nat.add_comm 1 (3 * (bs.getD pos.toNat 0#64).toNat)]
          exact Nat.le_trans
            (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right h3Le' 1)
              (Nat.le_of_eq (Nat.sub_add_cancel (Nat.sub_pos_of_lt hposLt')))) pos.toNat)
            (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt hposLt')))
        · rw [hend, Nat.add_assoc]
          exact Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.zero_lt_one _)
        unfold parsePolyAt
        simp only [hposLt', hntLe', h3Le', and_self, ↓reduceIte, hend]

/-- `bvpoly_width_mask` satisfies `widthMaskSpec`. -/
public theorem bvpoly_width_mask_wp (Γ : Env) :
    ∀ xs m Q X, widthMaskSpec xs m Q X → Func.wp Γ bvpoly_width_mask_body xs m Q X := by
  rintro ⟨width, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bvpoly_width_mask_body
  sym =>
    fsteps
    · tactic =>
        intro _
        have hw : width.toNat = 8 := by wnf_omega
        rw [hw]; exact ⟨Or.inl rfl, rfl⟩
    · tactic =>
        intro _
        have hw : width.toNat = 16 := by wnf_omega
        rw [hw]; exact ⟨Or.inr (Or.inl rfl), rfl⟩
    · tactic =>
        intro _
        have hw : width.toNat = 32 := by wnf_omega
        rw [hw]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · tactic =>
        intro _
        have hw : width.toNat = 64 := by wnf_omega
        rw [hw]; exact ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · tactic => intro h; exact absurd rfl h

/-- `bvpoly_mode_ok` satisfies `modeOkSpec`. -/
public theorem bvpoly_mode_ok_wp (Γ : Env) :
    ∀ xs m Q X, modeOkSpec xs m Q X → Func.wp Γ bvpoly_mode_ok_body xs m Q X := by
  rintro ⟨mode, nLhs, nRhs, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bvpoly_mode_ok_body
  sym =>
    fsteps
    · tactic =>
        intro _
        have hm0 : mode.toNat = 0 := by wnf_omega
        exact ⟨hm0 ▸ Nat.zero_le 1, fun h => absurd h (by rw [hm0]; decide)⟩
    · tactic =>
        intro _
        have hm1 : mode.toNat = 1 := by wnf_omega
        have hl0 : nLhs.toNat = 0 := by wnf_omega
        have hr0 : nRhs.toNat = 0 := by wnf_omega
        exact ⟨hm1 ▸ Nat.le_refl 1, fun _ => ⟨hl0, hr0⟩⟩
    · tactic => intro h; exact absurd rfl h
    · tactic => intro h; exact absurd rfl h
    · tactic => intro h; exact absurd rfl h

/-- `bvpoly_init_acc` satisfies `initAccSpec`. -/
public theorem bvpoly_init_acc_wp (Γ : Env) :
    ∀ xs m Q X, initAccSpec xs m Q X → Func.wp Γ bvpoly_init_acc_body xs m Q X := by
  rintro ⟨work, cap, mode, ⟨⟩⟩ mem Q X ⟨ws, R, hm, h3, hcapPos, hcapLt, hQ⟩
  unfold Func.wp bvpoly_init_acc_body
  have hws0 : 0 < ws.length := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hcapPos) h3
  have hwsCons : ws = ws[0] :: ws.drop 1 := List.drop_eq_getElem_cons hws0
  rw [hwsCons] at hm
  sym =>
    fsteps
    · tactic =>
        rename_i pk1 pk1_h hpk1 _ _ pk pk_h hpk _
        have hlen : (1#64 :: pk).length = ws.length := by
          rw [List.length_cons, hpk, hpk1, List.length_drop, Nat.sub_add_cancel hws0]
        have hpkEq :
            1#64 :: pk = ((ws.set 0 1#64).set cap.toNat 0#64).set (2 * cap.toNat) 0#64 := by
          have h0 : ws.set 0 1#64 = 1#64 :: ws.drop 1 := by rw [hwsCons]; rfl
          rw [pk_h, pk1_h, ← List.set_cons_succ, ← List.set_cons_succ,
              Nat.sub_add_cancel hcapPos,
              Nat.sub_add_cancel (Nat.mul_pos (by decide : 0 < 2) hcapPos), ← h0]
        refine hQ 1#64 (1#64 :: pk) _ hlen hcapPos (fun w hw env => ?_) (by framecalc)
        have hm1' : mode.toNat = 1 := by wnf_omega
        simp only [hm1', ↓reduceIte]
        have h1 : termsSlice (1#64 :: pk) cap.toNat 0 (1#64).toNat = [⟨1#64, 0#64, 0#64⟩] := by
          have hws := termsSlice_write_snoc ws cap.toNat 0 0 1#64 0#64 0#64 hcapPos h3
          simp only [Nat.add_zero, termsSlice, List.range_zero, List.map_nil,
            List.nil_append] at hws
          rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hpkEq]
          exact hws
        rw [h1]
        simp only [evalPoly, BitVec.add_zero, evalTerm, truncate_one (validWidth_pos hw),
          evalMonom_zero, BitVec.mul_one]
    · tactic =>
        rw [← hwsCons] at hm
        refine hQ 0#64 ws mem rfl (Nat.zero_le _) (fun w _ env => ?_) hm
        have hmNe : mode.toNat ≠ 1 := by wnf_omega
        simp only [hmNe, ↓reduceIte]
        rfl

/-- `bvpoly_acc_pairs` satisfies `accPairsSpec`. -/
public theorem bvpoly_acc_pairs_wp (Γ : Env)
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hMA : Γ.Has "bvpoly_mul_acc" mulAccSpec) :
    ∀ xs m Q X, accPairsSpec xs m Q X → Func.wp Γ bvpoly_acc_pairs_body xs m Q X := by
  rintro ⟨prob, pwords, work, cap, count, sign, ⟨⟩⟩ mem Q X
    ⟨ps, ws, stAcc, stPos, R, hm, hpw, hpsLt, hwl, hcapPos, hcapLt, hstAccCap, hstPosLe, hQ⟩
  unfold Func.wp bvpoly_acc_pairs_body
  have hzeroRet : ∀ ws' ml', ws'.length = ws.length →
      (array (t := i64) prob ps ⋆ array (t := i64) work ws' ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) ml' →
      Q (0#64, ()) ml' :=
    fun ws' ml' hl hm' => hQ 0#64 ws' stAcc stPos ml' hl (Or.inl rfl) hm'
      (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (accL, ppos, j, ()) ml => ∃ (wsL : List (BitVec 64))
            (done : List (List BvTerm × List BvTerm)),
          wsL.length = ws.length ∧
          accL.toNat ≤ cap.toNat ∧
          j.toNat ≤ count.toNat ∧
          ppos.toNat ≤ ps.length ∧
          parsePairsAt ps j.toNat stPos.toNat = some (done, ppos.toNat) ∧
          (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
            evalPoly env (termsSlice wsL cap.toNat 0 accL.toNat) =
              evalPoly env (termsSlice ws cap.toNat 0 stAcc.toNat) +
              sign.truncate w * evalSop env done) ∧
          (array (t := i64) prob ps ⋆ array (t := i64) work wsL ⋆
            array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) ml)
        (fun (_, _, j, ()) _ => count.toNat - j.toNat)
        (fun J hJ => ?_) (fun J (accL, ppos, j, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨ws, [], rfl, hstAccCap, Nat.zero_le _, hstPosLe, rfl, fun w _ env => ?_, hm⟩
            simp only [evalSop, BitVec.mul_zero, BitVec.add_zero]
      · rcases hinv with ⟨wsL, done, hwsLl, haccCap, hjLe, hpposLe, hparse, heval, hml⟩
        sym =>
          fsteps_nogrp
          · fcall hPE
            rename_i p1End hp1End
            fsteps_nogrp
            · tactic => exact hzeroRet wsL ml hwsLl (by framecalc)
            · fcall hPE
              rename_i p2End hp2End
              fsteps_nogrp
              · tactic => exact hzeroRet wsL ml hwsLl (by framecalc)
              · ftactic =>
                  rename_i hjLt hp1Ne
                  obtain ⟨hpposLt, hp1Le, hpposLt1, polyA, hpolyA⟩ := hp1End hp1Ne
                  obtain ⟨hp1Lt, hp2Le, hp1Lt2, polyB, hpolyB⟩ := hp2End hc
                  have hsp := array64_split_pair prob ps ppos.toNat p1End.toNat p2End.toNat
                    (Nat.le_of_lt hpposLt1) (Nat.le_of_lt hp1Lt2) hp2Le
                    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hpsLt (by decide)) (by decide))
                  rw [bv64_addr_mul8 prob ppos, bv64_addr_mul8 prob p1End] at hsp
                  have hml' : (array (t := i64) (prob + ppos * 8#64)
                        ((ps.drop ppos.toNat).take (p1End.toNat - ppos.toNat)) ⋆
                      array (t := i64) (prob + p1End * 8#64)
                        ((ps.drop p1End.toNat).take (p2End.toNat - p1End.toNat)) ⋆
                      array (t := i64) work wsL ⋆
                      (array (t := i64) prob (ps.take ppos.toNat) ⋆
                       array (t := i64) (prob + BitVec.ofNat 64 (8 * p2End.toNat))
                         (ps.drop p2End.toNat) ⋆
                       array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)) ml := by
                    rw [hsp] at hml
                    framecalc using hml
                  have hpaS := parsePolyAt_slice_len hpolyA
                  have hpbS := parsePolyAt_slice_len hpolyB
                  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_of_lt hjLt
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec
                      apply hMA
                      dsimp only [vals, Arg.val]
                      refine ⟨_, _, _, polyA, polyB, _, hml', hpaS, hpbS,
                        length_drop_take_lt hpsLt, length_drop_take_lt hpsLt,
                        by rw [hwsLl, hwl]; exact Nat.mul_le_mul_right cap.toNat (by decide),
                        haccCap, hcapLt, fun accL' wsL' ml' hwsL'l hmlOut haccOk => ?_⟩
                      sym =>
                        fsteps
                        · tactic =>
                            have hmlBack : (array (t := i64) prob ps ⋆ array (t := i64) work wsL' ⋆
                                array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)
                                ml' := by
                              rw [hsp]; framecalc using hmlOut
                            exact hzeroRet wsL' ml' (hwsL'l.trans hwsLl) hmlBack
                        · tactic => rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
                        · tactic =>
                            obtain ⟨_, haccCap', haccEval⟩ := haccOk hc
                            have hmlBack : (array (t := i64) prob ps ⋆ array (t := i64) work wsL' ⋆
                                array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)
                                ml' := by
                              rw [hsp]; framecalc using hmlOut
                            refine ⟨wsL', done ++ [(polyA, polyB)], hwsL'l.trans hwsLl,
                              haccCap', hj1 ▸ hjLt, hp2Le, ?_, fun w hw env => ?_,
                              hmlBack⟩
                            · rw [hj1]
                              exact parsePairsAt_add ps j.toNat 1 stPos.toNat hparse (by
                                simp only [parsePairsAt, Option.bind_eq_bind, hpolyA, hpolyB,
                                  Option.bind_some])
                            · rw [haccEval w hw env, heval w hw env, evalSop_snoc,
                                  BitVec.mul_add, BitVec.add_assoc]
          · fsteps
            tactic =>
              have hjEq : j.toNat = count.toNat := by wnf_omega
              rw [hjEq] at hparse
              refine hQ 1#64 wsL accL ppos _ hwsLl (Or.inr rfl) (by framecalc) (fun _ =>
                ⟨haccCap, hpposLe, done, hparse, heval⟩)

/-- `bvpoly_acc_hyps` satisfies `accHypsSpec`. -/
public theorem bvpoly_acc_hyps_wp (Γ : Env)
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hMA : Γ.Has "bvpoly_mul_acc" mulAccSpec) :
    ∀ xs m Q X, accHypsSpec xs m Q X → Func.wp Γ bvpoly_acc_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, cap, ⟨⟩⟩ mem Q X
    ⟨ps, cs, ws, stAcc, stPos, R, hm, hpw, hcw, hpsGe6, hpsLt, hcsLt, hwl,
      hcapPos, hcapLt, hstAccCap, hstPosLe, hQ⟩
  unfold Func.wp bvpoly_acc_hyps_body
  have hps5 : 5 < ps.length := Nat.lt_of_lt_of_le (by decide) hpsGe6
  have hzeroRet : ∀ ws' ml', ws'.length = ws.length →
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆ array (t := i64) work ws' ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) ml' →
      Q (0#64, ()) ml' :=
    fun ws' ml' hl hm' => hQ 0#64 ws' stAcc stPos ml' hl (Or.inl rfl) hm'
      (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64, i64])
        (fun (accH, pposH, cposH, jH, ()) ml => ∃ (wsH : List (BitVec 64))
            (done : List (List BvTerm)),
          wsH.length = ws.length ∧
          accH.toNat ≤ cap.toNat ∧
          jH.toNat ≤ (ps.getD 5 0#64).toNat ∧
          pposH.toNat ≤ ps.length ∧
          cposH.toNat ≤ cs.length ∧
          parsePolysAt ps jH.toNat stPos.toNat = some (done, pposH.toNat) ∧
          (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
            HypsZero env done →
            evalPoly env (termsSlice wsH cap.toNat 0 accH.toNat) =
              evalPoly env (termsSlice ws cap.toNat 0 stAcc.toNat)) ∧
          (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆ array (t := i64) work wsH ⋆
            array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) ml)
        (fun (_, _, _, jH, ()) _ => (ps.getD 5 0#64).toNat - jH.toNat)
        (fun J hJ => ?_) (fun J (accH, pposH, cposH, jH, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨ws, [], rfl, hstAccCap, Nat.zero_le _, hstPosLe, Nat.zero_le _, rfl,
              fun _ _ _ _ => rfl, hm⟩
      · rcases hinv with ⟨wsH, done, hwsHl, haccCap, hjLe, hpposLe, hcposLe, hparse, heval, hml⟩
        sym =>
          fsteps_nogrp
          · fcall hPE
            rename_i pEnd hpEnd
            fsteps_nogrp
            · tactic => exact hzeroRet wsH ml hwsHl (by framecalc)
            · fcall hPE
              rename_i cEnd hcEnd
              fsteps_nogrp
              · tactic => exact hzeroRet wsH ml hwsHl (by framecalc)
              · ftactic =>
                  rename_i hjLt hpNe
                  obtain ⟨hpposLt, hpLe, hpposLt1, polyP, hpolyP⟩ := hpEnd hpNe
                  obtain ⟨hcposLt, hcLe, hcposLt1, polyQ, hpolyQ⟩ := hcEnd hc
                  have hspP := array64_split_slice prob ps pposH.toNat pEnd.toNat
                    (Nat.le_of_lt hpposLt1) hpLe
                    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hpsLt (by decide)) (by decide))
                  have hspC := array64_split_slice cert cs cposH.toNat cEnd.toNat
                    (Nat.le_of_lt hcposLt1) hcLe
                    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hcsLt (by decide)) (by decide))
                  rw [bv64_addr_mul8 prob pposH] at hspP
                  rw [bv64_addr_mul8 cert cposH] at hspC
                  have hml' : (array (t := i64) (cert + cposH * 8#64)
                        ((cs.drop cposH.toNat).take (cEnd.toNat - cposH.toNat)) ⋆
                      array (t := i64) (prob + pposH * 8#64)
                        ((ps.drop pposH.toNat).take (pEnd.toNat - pposH.toNat)) ⋆
                      array (t := i64) work wsH ⋆
                      (array (t := i64) prob (ps.take pposH.toNat) ⋆
                       array (t := i64) (prob + BitVec.ofNat 64 (8 * pEnd.toNat))
                         (ps.drop pEnd.toNat) ⋆
                       array (t := i64) cert (cs.take cposH.toNat) ⋆
                       array (t := i64) (cert + BitVec.ofNat 64 (8 * cEnd.toNat))
                         (cs.drop cEnd.toNat) ⋆
                       array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)) ml := by
                    rw [hspP, hspC] at hml
                    framecalc using hml
                  have hpqS := parsePolyAt_slice_len hpolyQ
                  have hppS := parsePolyAt_slice_len hpolyP
                  have hj1 : (jH + 1).toNat = jH.toNat + 1 := bv64_add1_of_lt hjLt
                  have hjLt' : jH.toNat < (ps.getD 5 0#64).toNat := by
                    rw [← getD0_eq_getElem ps 5 hps5] at hjLt; exact hjLt
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec
                      apply hMA
                      dsimp only [vals, Arg.val]
                      refine ⟨_, _, _, polyQ, polyP, _, hml', hpqS, hppS,
                        length_drop_take_lt hcsLt, length_drop_take_lt hpsLt,
                        by rw [hwsHl, hwl]; exact Nat.mul_le_mul_right cap.toNat (by decide),
                        haccCap, hcapLt, fun accH' wsH' ml' hwsH'l hmlOut haccOk => ?_⟩
                      sym =>
                        fsteps
                        · tactic =>
                            have hmlBack : (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
                                array (t := i64) work wsH' ⋆
                                array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)
                                ml' := by
                              rw [hspP, hspC]; framecalc using hmlOut
                            exact hzeroRet wsH' ml' (hwsH'l.trans hwsHl) hmlBack
                        · tactic => rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt'
                        · tactic =>
                            obtain ⟨_, haccCap', haccEval⟩ := haccOk hc
                            have hmlBack : (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
                                array (t := i64) work wsH' ⋆
                                array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)
                                ml' := by
                              rw [hspP, hspC]; framecalc using hmlOut
                            refine ⟨wsH', done ++ [polyP], hwsH'l.trans hwsHl,
                              haccCap', hj1 ▸ hjLt', hpLe, hcLe, ?_,
                              fun w hw env hhz => ?_, hmlBack⟩
                            · rw [hj1]
                              exact parsePolysAt_add ps jH.toNat 1 stPos.toNat hparse (by
                                simp only [parsePolysAt, Option.bind_eq_bind, hpolyP,
                                  Option.bind_some])
                            · have hhzPrev : HypsZero env done :=
                                fun h hh => hhz h (List.mem_append_left _ hh)
                              have hhzP : evalPoly env polyP = 0#w :=
                                hhz polyP (List.mem_append_right _ List.mem_cons_self)
                              rw [haccEval w hw env, heval w hw env hhzPrev, hhzP,
                                  BitVec.mul_zero, BitVec.mul_zero, BitVec.add_zero]
          · fsteps
            tactic =>
              rw [← getD0_eq_getElem ps 5 hps5] at hc
              have hjEq : jH.toNat = (ps.getD 5 0#64).toNat := by wnf_omega
              rw [hjEq] at hparse
              refine hQ 1#64 wsH accH pposH _ hwsHl (Or.inr rfl) (by framecalc) (fun _ =>
                ⟨haccCap, hpposLe, done, hparse, heval⟩)

end LeanQbe.T.Examples.GrindCheckers.BvPoly
