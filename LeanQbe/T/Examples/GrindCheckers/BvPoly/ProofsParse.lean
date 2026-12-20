/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.BvPoly.ProofsParse`: SoA Slice, Parser, & Stream-Accumulation WP Proofs

Proves (`<= std3`) the shared 64-bit SoA term-slice and parser lemmas plus the
parsing/header/stream-accumulation C0 functions of `bvpoly_module`:
`bvpoly_poly_end`, `bvpoly_width_mask`, `bvpoly_mode_ok`, `bvpoly_init_acc`, `bvpoly_acc_pairs`,
and `bvpoly_acc_hyps`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common hiding array64_split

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
  | 0, _, _, _, _, _, _, h1, h2 => by
    simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa only [Nat.zero_add, List.nil_append] using h2
  | k1 + 1, k2, pos, _, _, _, _, h1, h2 => by
    simp only [parsePairsAt, Option.bind_eq_bind] at h1
    rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨a, p1⟩, ha, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨b, p2⟩, hb, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨rest, pe⟩, hr, h1⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
    rw [Nat.succ_add]
    simp only [parsePairsAt, Option.bind_eq_bind, ha, hb, Option.bind_some,
      parsePairsAt_add ws k1 k2 p2 hr h2, List.cons_append]

private theorem parsePolysAt_add (ws : List (BitVec 64)) :
    ∀ (k1 k2 pos : Nat) {xs ys : List (List BvTerm)} {pos1 pos2 : Nat},
      parsePolysAt ws k1 pos = some (xs, pos1) →
      parsePolysAt ws k2 pos1 = some (ys, pos2) →
      parsePolysAt ws (k1 + k2) pos = some (xs ++ ys, pos2)
  | 0, _, _, _, _, _, _, h1, h2 => by
    simp only [parsePolysAt, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa only [Nat.zero_add, List.nil_append] using h2
  | k1 + 1, k2, pos, _, _, _, _, h1, h2 => by
    simp only [parsePolysAt, Option.bind_eq_bind] at h1
    rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨a, p1⟩, hp, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨rest, pe⟩, hr, h1⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
    rw [Nat.succ_add]
    simp only [parsePolysAt, Option.bind_eq_bind, hp, Option.bind_some,
      parsePolysAt_add ws k1 k2 p1 hr h2, List.cons_append]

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

/-! ## 2. Head-Only WP & Separation Helpers -/

private theorem i64_bytes_le : i64.bytes ≤ 2 ^ 64 := by decide

private theorem wp_load_a64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hm : (array (t := i64) arrBase xs ⋆ R) m) (hi : idx < xs.length)
    (hc : wp Γ Q X (cont (xs[idx]'hi)) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) k (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) cont) m :=
  wp_step_mul_i64 (wp_step_add_i64
    (wp_load_array (t := i64) (i := idx) i64_bytes_le
      (by dsimp only [Arg.val]; exact ha) hi hm hc))

private theorem wp_store_a64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hm : (array (t := i64) arrBase xs ⋆ R) m) (hi : idx < xs.length)
    (hc : ∀ m', (array (t := i64) arrBase (xs.set idx v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) k (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.store v (Arg.var p2.fst) cont) m :=
  wp_step_mul_i64 (wp_step_add_i64
    (wp_store_array (t := i64) (i := idx) i64_bytes_le
      (by dsimp only [Arg.val]; exact ha) hi hm hc))

private theorem sep_mid3 (A B C : Mem 64 → Prop) : (A ⋆ B ⋆ C) = (B ⋆ (A ⋆ C)) := by
  rw [sep_comm A B, sep_assoc B A C]

private theorem sep_pair_eq (P0 P1 P2 P3 W S R : Mem 64 → Prop) :
    ((P0 ⋆ P1 ⋆ P2 ⋆ P3) ⋆ W ⋆ S ⋆ R) = (P1 ⋆ P2 ⋆ W ⋆ (P0 ⋆ P3 ⋆ S ⋆ R)) := by
  rw [sep_comm P0 P1, sep_assoc P1 P0 P2, sep_comm P0 P2, ← sep_assoc P1 P2 P0,
    sep_assoc (P1 ⋆ P2) P0 P3, sep_assoc (P1 ⋆ P2) (P0 ⋆ P3) W, sep_comm (P0 ⋆ P3) W,
    ← sep_assoc (P1 ⋆ P2) W (P0 ⋆ P3), sep_assoc ((P1 ⋆ P2) ⋆ W) (P0 ⋆ P3) S,
    sep_assoc ((P1 ⋆ P2) ⋆ W) ((P0 ⋆ P3) ⋆ S) R]

private theorem sep_hyps_eq (P0 P1 P2 C0 C1 C2 W S R : Mem 64 → Prop) :
    ((P0 ⋆ P1 ⋆ P2) ⋆ (C0 ⋆ C1 ⋆ C2) ⋆ W ⋆ S ⋆ R) =
      (C1 ⋆ P1 ⋆ W ⋆ (P0 ⋆ P2 ⋆ C0 ⋆ C2 ⋆ S ⋆ R)) := by
  rw [sep_mid3 P0 P1 P2, sep_mid3 C0 C1 C2, sep_assoc P1 (P0 ⋆ P2) (C1 ⋆ (C0 ⋆ C2)),
    ← sep_assoc (P0 ⋆ P2) C1 (C0 ⋆ C2), sep_comm (P0 ⋆ P2) C1,
    sep_assoc C1 (P0 ⋆ P2) (C0 ⋆ C2), ← sep_assoc P1 C1 ((P0 ⋆ P2) ⋆ (C0 ⋆ C2)),
    sep_comm P1 C1, sep_assoc (C1 ⋆ P1) ((P0 ⋆ P2) ⋆ (C0 ⋆ C2)) W,
    sep_comm ((P0 ⋆ P2) ⋆ (C0 ⋆ C2)) W, ← sep_assoc (C1 ⋆ P1) W ((P0 ⋆ P2) ⋆ (C0 ⋆ C2)),
    ← sep_assoc (P0 ⋆ P2) C0 C2, sep_assoc ((C1 ⋆ P1) ⋆ W) (P0 ⋆ P2 ⋆ C0 ⋆ C2) S,
    sep_assoc ((C1 ⋆ P1) ⋆ W) (P0 ⋆ P2 ⋆ C0 ⋆ C2 ⋆ S) R]

/-! ## 3. WP Proofs for Header, Parsing, & Stream Accumulation Primitives -/

/-- `bvpoly_poly_end` satisfies `polyEndSpec`. -/
public theorem bvpoly_poly_end_wp (Γ : Env) :
    ∀ xs m Q X, polyEndSpec xs m Q X → Func.wp Γ bvpoly_poly_end_body xs m Q X := by
  rintro ⟨buf, buflen, pos, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hlen, hlt30, hQ⟩
  dsimp only [Func.wp, bvpoly_poly_end_body, op1, op2]
  have hfail : ∀ m', m' = mem → Q (0xFFFFFFFFFFFFFFFF#64, ()) m' :=
    fun _ h => h ▸ hQ _ (fun hc => absurd rfl hc)
  refine wp_jnz_uge (fun _ => hfail mem rfl) fun hposLt => ?_
  dsimp only [Arg.val] at hposLt
  have hposLt' : pos.toNat < bs.length := hlen ▸ hposLt
  refine wp_load_a64 pos.toNat (addr_mul8_var buf pos) hm hposLt' ?_
  refine wp_step_sub_i64 (wp_step_sub_i64 ?_)
  dsimp only [Arg.val]
  refine wp_jnz_ugt (fun _ => hfail mem rfl) fun hntLe => ?_
  dsimp only [Arg.val] at hntLe
  refine wp_step_mul_i64 ?_
  refine wp_jnz_ugt (fun _ => hfail mem rfl) fun h3Le => ?_
  dsimp only [Arg.val] at h3Le
  refine wp_step_add_i64 (wp_step_mul_i64 (wp_step_add_i64 ?_))
  rw [wp_ret]; dsimp only [vals, Tup.map, Arg.val]
  refine hQ _ fun _ => ?_
  have hntLe' : (bs.getD pos.toNat 0#64).toNat ≤ 0x10000000 :=
    (getD0_eq_getElem bs _ hposLt').symm ▸ hntLe
  have h3nt : (3#64 * bs[pos.toNat]'hposLt').toNat = 3 * (bs[pos.toNat]'hposLt').toNat := by
    rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hntLe) (by decide))]
  have hsub1 : (buflen - pos).toNat = bs.length - pos.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hposLt)), hlen]
  have hrem : (buflen - pos - 1#64).toNat = bs.length - pos.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hsub1.symm ▸ Nat.sub_pos_of_lt hposLt')), hsub1]
    rfl
  have h3Le' : 3 * (bs.getD pos.toNat 0#64).toNat ≤ bs.length - pos.toNat - 1 := by
    rw [getD0_eq_getElem bs _ hposLt', ← h3nt, ← hrem]; exact h3Le
  have hpos1Le : pos.toNat + 1 ≤ bs.length := hposLt'
  have hpos1Lt64 : pos.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hpos1Le hlt30) (by decide)
  have hsumLe : pos.toNat + 1 + 3 * (bs.getD pos.toNat 0#64).toNat ≤ bs.length := by
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact Nat.le_trans
      (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right h3Le' 1)
        (Nat.le_of_eq (Nat.sub_add_cancel (Nat.sub_pos_of_lt hposLt')))) pos.toNat)
      (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt hposLt')))
  have hpos1Eq : (pos + 1).toNat = pos.toNat + 1 := bv64_add1_toNat pos hpos1Lt64
  have hend : (pos + 1 + 3 * bs[pos.toNat]'hposLt').toNat =
      pos.toNat + 1 + 3 * (bs.getD pos.toNat 0#64).toNat := by
    rw [bv64_add_toNat, hpos1Eq, show (3 : BitVec 64) = 3#64 from rfl, h3nt,
      getD0_eq_getElem bs _ hposLt']
    rw [hpos1Eq, show (3 : BitVec 64) = 3#64 from rfl, h3nt, ← getD0_eq_getElem bs _ hposLt']
    exact Nat.lt_trans (Nat.lt_of_le_of_lt hsumLe hlt30) (by decide)
  refine ⟨hposLt', hend.symm ▸ hsumLe,
    hend.symm ▸ Nat.add_assoc pos.toNat 1 _ ▸
      Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.zero_lt_one _),
    decodeTermsAt bs (pos.toNat + 1) (bs.getD pos.toNat 0#64).toNat, ?_⟩
  unfold parsePolyAt
  rw [hend]
  simp only [hposLt', hntLe', h3Le', and_self, ↓reduceIte]

/-- `bvpoly_width_mask` satisfies `widthMaskSpec`. -/
public theorem bvpoly_width_mask_wp (Γ : Env) :
    ∀ xs m Q X, widthMaskSpec xs m Q X → Func.wp Γ bvpoly_width_mask_body xs m Q X := by
  rintro ⟨width, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, bvpoly_width_mask_body, op1, op2]
  refine wp_jnz_eq (fun h => hQ _ fun _ => by
    dsimp only [Arg.val] at h; rw [h]; exact ⟨Or.inl rfl, rfl⟩) fun _ => ?_
  refine wp_jnz_eq (fun h => hQ _ fun _ => by
    dsimp only [Arg.val] at h; rw [h]; exact ⟨Or.inr (Or.inl rfl), rfl⟩) fun _ => ?_
  refine wp_jnz_eq (fun h => hQ _ fun _ => by
    dsimp only [Arg.val] at h; rw [h]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩) fun _ => ?_
  refine wp_jnz_eq (fun h => hQ _ fun _ => by
    dsimp only [Arg.val] at h; rw [h]; exact ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩) fun _ => ?_
  exact hQ _ (fun h => absurd rfl h)

/-- `bvpoly_mode_ok` satisfies `modeOkSpec`. -/
public theorem bvpoly_mode_ok_wp (Γ : Env) :
    ∀ xs m Q X, modeOkSpec xs m Q X → Func.wp Γ bvpoly_mode_ok_body xs m Q X := by
  rintro ⟨mode, nLhs, nRhs, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, bvpoly_mode_ok_body, op1, op2]
  refine wp_jnz_eq (fun h => hQ _ fun _ => by
    dsimp only [Arg.val] at h; rw [h]; exact ⟨Nat.zero_le 1, fun hc => absurd hc (by decide)⟩)
    fun _ => ?_
  refine wp_jnz_eq (fun h1 => ?_) (fun _ => hQ _ fun h => absurd rfl h)
  refine wp_jnz_eq (fun h2 => ?_) (fun _ => hQ _ fun h => absurd rfl h)
  refine wp_jnz_eq (fun h3 => hQ _ fun _ => by
    dsimp only [Arg.val] at h1 h2 h3; rw [h1, h2, h3]; exact ⟨Nat.le_refl 1, fun _ => ⟨rfl, rfl⟩⟩)
    fun _ => hQ _ fun h => absurd rfl h

/-- `bvpoly_init_acc` satisfies `initAccSpec`. -/
public theorem bvpoly_init_acc_wp (Γ : Env) :
    ∀ xs m Q X, initAccSpec xs m Q X → Func.wp Γ bvpoly_init_acc_body xs m Q X := by
  rintro ⟨work, cap, mode, ⟨⟩⟩ mem Q X ⟨ws, R, hm, h3, hcapPos, hcapLt, hQ⟩
  dsimp only [Func.wp, bvpoly_init_acc_body, op1, op2]
  refine wp_jnz_eq (fun hm1 => ?_) fun hmNe => ?_
  · dsimp only [Arg.val] at hm1
    have hws0 : 0 < ws.length := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hcapPos) h3
    have hws1 : cap.toNat < ws.length := by
      have h := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 3) hcapPos
      rw [Nat.one_mul] at h; exact Nat.lt_of_lt_of_le h h3
    have hws2 : 2 * cap.toNat < ws.length :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 3) hcapPos) h3
    have hcap2 : (cap + cap).toNat = 2 * cap.toNat := by
      rw [bv64_add_toNat cap cap (Nat.lt_trans (Nat.add_lt_add hcapLt hcapLt) (by decide)),
        Nat.two_mul]
    refine wp_store_a64 0 (addr_mul8_imm work 0) hm hws0 fun m1 hm1' => ?_
    refine wp_store_a64 cap.toNat (addr_mul8_var work cap) hm1' (set_lt hws1) fun m2 hm2 => ?_
    refine wp_step_add_i64 (wp_store_a64 (2 * cap.toNat)
      (addr_mul8 work (cap + cap) _ hcap2) hm2 (set_lt (set_lt hws2)) fun m3 hm3 => ?_)
    refine hQ 1#64 _ m3 (len_set (len_set (len_set rfl))) hcapPos (fun w hw env => ?_) hm3
    dsimp only [Arg.val]
    rw [hm1, show (1 : BitVec 64).toNat = 1 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl,
      ite_eq_left rfl]
    have h1 := termsSlice_write_snoc ws cap.toNat 0 0 1#64 0#64 0#64 hcapPos h3
    rw [show termsSlice ws cap.toNat 0 0 = [] from rfl] at h1
    simp only [Nat.add_zero, Nat.zero_add, List.nil_append] at h1
    change evalPoly env (termsSlice (((ws.set 0 1#64).set cap.toNat 0#64).set
      (2 * cap.toNat) 0#64) cap.toNat 0 1) = 1#w
    rw [h1]
    simp only [evalPoly, BitVec.add_zero, evalTerm, truncate_one (validWidth_pos hw),
      evalMonom_zero, BitVec.mul_one]
  · dsimp only [Arg.val] at hmNe
    have hmNe' : mode.toNat ≠ 1 := fun h => hmNe (BitVec.eq_of_toNat_eq h)
    refine hQ 0#64 ws mem rfl (Nat.zero_le _) (fun w _ env => ?_) hm
    simp only [hmNe', ↓reduceIte]; rfl

/-- `bvpoly_acc_pairs` satisfies `accPairsSpec`. -/
public theorem bvpoly_acc_pairs_wp (Γ : Env)
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hMA : Γ.Has "bvpoly_mul_acc" mulAccSpec) :
    ∀ xs m Q X, accPairsSpec xs m Q X → Func.wp Γ bvpoly_acc_pairs_body xs m Q X := by
  rintro ⟨prob, pwords, work, cap, count, sign, ⟨⟩⟩ mem Q X
    ⟨ps, ws, stAcc, stPos, R, hm, hpw, hpsLt, hwl, hcapPos, hcapLt, hstAccCap, hstPosLe, hQ⟩
  dsimp only [Func.wp, bvpoly_acc_pairs_body, op1, op2]
  have hzeroRet : ∀ ws' ml', ws'.length = ws.length →
      (array (t := i64) prob ps ⋆ array (t := i64) work ws' ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) ml' →
      Q (0#64, ()) ml' :=
    fun ws' ml' hl hm' => hQ 0#64 ws' stAcc stPos ml' hl (Or.inl rfl) hm'
      (fun h => absurd h (by decide))
  refine wp_step_mul_i64 (wp_mul_add ?_)
  dsimp only [Arg.val]
  refine wp_load_a64 0 (addr_mul8_imm (work + 6#64 * cap * 8#64) 0) (sep3_3 hm) Nat.zero_lt_two ?_
  refine wp_load_a64 1 (addr_mul8_imm (work + 6#64 * cap * 8#64) 1) (sep3_3 hm) Nat.one_lt_two ?_
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (accL, ppos, j, ()) ml => ∃ (wsL : List (BitVec 64))
        (done : List (List BvTerm × List BvTerm)),
      wsL.length = ws.length ∧ accL.toNat ≤ cap.toNat ∧ j.toNat ≤ count.toNat ∧
      ppos.toNat ≤ ps.length ∧
      parsePairsAt ps j.toNat stPos.toNat = some (done, ppos.toNat) ∧
      (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
        evalPoly env (termsSlice wsL cap.toNat 0 accL.toNat) =
          evalPoly env (termsSlice ws cap.toNat 0 stAcc.toNat) +
          sign.truncate w * evalSop env done) ∧
      (array (t := i64) prob ps ⋆ array (t := i64) work wsL ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) ml)
    (fun (_, _, j, ()) _ => count.toNat - j.toNat)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJ _ mem ⟨ws, [], rfl, hstAccCap, Nat.zero_le _, hstPosLe, rfl,
        fun w _ env => by simp only [evalSop, BitVec.mul_zero, BitVec.add_zero]; rfl, hm⟩)
    (fun J ((accL : BitVec 64), (ppos : BitVec 64), (j : BitVec 64), ()) ml hinv ih => ?_)
  rcases hinv with ⟨wsL, done, hwsLl, haccCap, hjLe, hpposLe, hparse, heval, hml⟩
  dsimp only [Blocks.get_here]
  refine wp_jnz_ult (fun hjLt => ?_) fun hjGe => ?_
  · dsimp only [Arg.val] at hjLt
    refine call_step hPE ⟨ps, _, sep3_1 hml, hpw, hpsLt, fun p1End hp1End => ?_⟩
    dsimp only [vals, Tup.map, Arg.val] at hp1End ⊢
    refine wp_jnz_eq (fun _ => hzeroRet wsL ml hwsLl hml) fun hp1Ne => ?_
    refine call_step hPE ⟨ps, _, sep3_1 hml, hpw, hpsLt, fun p2End hp2End => ?_⟩
    dsimp only [vals, Tup.map, Arg.val] at hp2End ⊢
    refine wp_jnz_eq (fun _ => hzeroRet wsL ml hwsLl hml) fun hp2Ne => ?_
    dsimp only [Arg.val] at hp1Ne hp2Ne
    obtain ⟨hpposLt, hp1Le, hpposLt1, polyA, hpolyA⟩ := hp1End hp1Ne
    obtain ⟨hp1Lt, hp2Le, hp1Lt2, polyB, hpolyB⟩ := hp2End hp2Ne
    have hsp := array64_split_pair prob ps ppos.toNat p1End.toNat p2End.toNat
      (Nat.le_of_lt hpposLt1) (Nat.le_of_lt hp1Lt2) hp2Le
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hpsLt (by decide)) (by decide))
    rw [bv64_addr_mul8 prob ppos, bv64_addr_mul8 prob p1End] at hsp
    have hml' := (sep_pair_eq ..) ▸ hsp ▸ hml
    have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_of_lt hjLt
    refine wp_mul_add (wp_mul_add ?_)
    refine call_step hMA ⟨_, _, _, polyA, polyB, _, hml',
      parsePolyAt_slice_len hpolyA, parsePolyAt_slice_len hpolyB,
      length_drop_take_lt hpsLt, length_drop_take_lt hpsLt,
      by rw [hwsLl, hwl]; exact Nat.mul_le_mul_right cap.toNat (by decide),
      haccCap, hcapLt, fun accL' wsL' ml' hwsL'l hmlOut haccOk => ?_⟩
    dsimp only [vals, Tup.map, Arg.val] at hmlOut haccOk ⊢
    have hmlBack := hsp.symm ▸ (sep_pair_eq ..).symm ▸ hmlOut
    refine wp_jnz_eq (fun _ => hzeroRet wsL' ml' (hwsL'l.trans hwsLl) hmlBack) fun haccNe => ?_
    dsimp only [Arg.val] at haccNe
    refine wp_step_add_i64 ?_
    rw [wp_jump]; dsimp only [vals, Arg.val]
    obtain ⟨_, haccCap', haccEval⟩ := haccOk haccNe
    refine ih (accL', p2End, j + 1, ()) ml'
      (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt)
      ⟨wsL', done ++ [(polyA, polyB)], hwsL'l.trans hwsLl, haccCap', hj1 ▸ hjLt, hp2Le,
        by rw [hj1]; exact parsePairsAt_add ps j.toNat 1 stPos.toNat hparse
            (by simp only [parsePairsAt, Option.bind_eq_bind, hpolyA, hpolyB, Option.bind_some]),
        fun w hw env => by
          rw [haccEval w hw env, heval w hw env, evalSop_snoc, BitVec.mul_add, BitVec.add_assoc],
        hmlBack⟩
  · dsimp only [Arg.val] at hjGe
    have hjEq : j.toNat = count.toNat := Nat.le_antisymm hjLe hjGe
    rw [hjEq] at hparse
    refine wp_store_a64 0 (addr_mul8_imm (work + 6#64 * cap * 8#64) 0)
      (sep3_3 hml) Nat.zero_lt_two fun m1 hm1 => ?_
    refine wp_store_a64 1 (addr_mul8_imm (work + 6#64 * cap * 8#64) 1)
      hm1 Nat.one_lt_two fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2
    exact hQ 1#64 wsL accL ppos m2 hwsLl (Or.inr rfl) (sep3_3_back hm2)
      (fun _ => ⟨haccCap, hpposLe, done, hparse, heval⟩)

/-- `bvpoly_acc_hyps` satisfies `accHypsSpec`. -/
public theorem bvpoly_acc_hyps_wp (Γ : Env)
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hMA : Γ.Has "bvpoly_mul_acc" mulAccSpec) :
    ∀ xs m Q X, accHypsSpec xs m Q X → Func.wp Γ bvpoly_acc_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, cap, ⟨⟩⟩ mem Q X
    ⟨ps, cs, ws, stAcc, stPos, R, hm, hpw, hcw, hpsGe6, hpsLt, hcsLt, hwl,
      hcapPos, hcapLt, hstAccCap, hstPosLe, hQ⟩
  dsimp only [Func.wp, bvpoly_acc_hyps_body, op1, op2]
  have hps5 : 5 < ps.length := Nat.lt_of_lt_of_le (by decide) hpsGe6
  have hzeroRet : ∀ ws' ml', ws'.length = ws.length →
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆ array (t := i64) work ws' ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) ml' →
      Q (0#64, ()) ml' :=
    fun ws' ml' hl hm' => hQ 0#64 ws' stAcc stPos ml' hl (Or.inl rfl) hm'
      (fun h => absurd h (by decide))
  refine wp_step_mul_i64 (wp_mul_add ?_)
  dsimp only [Arg.val]
  refine wp_load_a64 0 (addr_mul8_imm (work + 6#64 * cap * 8#64) 0) (sep4_4 hm) Nat.zero_lt_two ?_
  refine wp_load_a64 1 (addr_mul8_imm (work + 6#64 * cap * 8#64) 1) (sep4_4 hm) Nat.one_lt_two ?_
  refine wp_load_a64 5 (addr_mul8_imm prob 5) (sep4_1 hm) hps5 ?_
  refine wp_loop_inv (ts := [i64, i64, i64, i64])
    (fun (accH, pposH, cposH, jH, ()) ml => ∃ (wsH : List (BitVec 64))
        (done : List (List BvTerm)),
      wsH.length = ws.length ∧ accH.toNat ≤ cap.toNat ∧
      jH.toNat ≤ (ps.getD 5 0#64).toNat ∧ pposH.toNat ≤ ps.length ∧ cposH.toNat ≤ cs.length ∧
      parsePolysAt ps jH.toNat stPos.toNat = some (done, pposH.toNat) ∧
      (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
        HypsZero env done →
        evalPoly env (termsSlice wsH cap.toNat 0 accH.toNat) =
          evalPoly env (termsSlice ws cap.toNat 0 stAcc.toNat)) ∧
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆ array (t := i64) work wsH ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) ml)
    (fun (_, _, _, jH, ()) _ => (ps.getD 5 0#64).toNat - jH.toNat)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJ _ mem ⟨ws, [], rfl, hstAccCap, Nat.zero_le _, hstPosLe, Nat.zero_le _, rfl,
        fun _ _ _ _ => rfl, hm⟩)
    (fun J ((accH : BitVec 64), (pposH : BitVec 64), (cposH : BitVec 64), (jH : BitVec 64), ())
      ml hinv ih => ?_)
  rcases hinv with ⟨wsH, done, hwsHl, haccCap, hjLe, hpposLe, hcposLe, hparse, heval, hml⟩
  dsimp only [Blocks.get_here]
  refine wp_jnz_ult (fun hjLt => ?_) fun hjGe => ?_
  · dsimp only [Arg.val] at hjLt
    refine call_step hPE ⟨ps, _, sep4_1 hml, hpw, hpsLt, fun pEnd hpEnd => ?_⟩
    dsimp only [vals, Tup.map, Arg.val] at hpEnd ⊢
    refine wp_jnz_eq (fun _ => hzeroRet wsH ml hwsHl hml) fun hpNe => ?_
    refine call_step hPE ⟨cs, _, sep4_2 hml, hcw, hcsLt, fun cEnd hcEnd => ?_⟩
    dsimp only [vals, Tup.map, Arg.val] at hcEnd ⊢
    refine wp_jnz_eq (fun _ => hzeroRet wsH ml hwsHl hml) fun hcNe => ?_
    dsimp only [Arg.val] at hpNe hcNe
    obtain ⟨hpposLt, hpLe, hpposLt1, polyP, hpolyP⟩ := hpEnd hpNe
    obtain ⟨hcposLt, hcLe, hcposLt1, polyQ, hpolyQ⟩ := hcEnd hcNe
    have hspP := array64_split_slice prob ps pposH.toNat pEnd.toNat (Nat.le_of_lt hpposLt1) hpLe
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hpsLt (by decide)) (by decide))
    have hspC := array64_split_slice cert cs cposH.toNat cEnd.toNat (Nat.le_of_lt hcposLt1) hcLe
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hcsLt (by decide)) (by decide))
    rw [bv64_addr_mul8 prob pposH] at hspP
    rw [bv64_addr_mul8 cert cposH] at hspC
    have hml' := (sep_hyps_eq ..) ▸ hspC ▸ hspP ▸ hml
    have hj1 : (jH + 1).toNat = jH.toNat + 1 := bv64_add1_of_lt hjLt
    have hjLt' : jH.toNat < (ps.getD 5 0#64).toNat := (getD0_eq_getElem ps 5 hps5).symm ▸ hjLt
    refine wp_mul_add (wp_mul_add ?_)
    refine call_step hMA ⟨_, _, _, polyQ, polyP, _, hml',
      parsePolyAt_slice_len hpolyQ, parsePolyAt_slice_len hpolyP,
      length_drop_take_lt hcsLt, length_drop_take_lt hpsLt,
      by rw [hwsHl, hwl]; exact Nat.mul_le_mul_right cap.toNat (by decide),
      haccCap, hcapLt, fun accH' wsH' ml' hwsH'l hmlOut haccOk => ?_⟩
    dsimp only [vals, Tup.map, Arg.val] at hmlOut haccOk ⊢
    have hmlBack := hspP.symm ▸ hspC.symm ▸ (sep_hyps_eq ..).symm ▸ hmlOut
    refine wp_jnz_eq (fun _ => hzeroRet wsH' ml' (hwsH'l.trans hwsHl) hmlBack) fun haccNe => ?_
    dsimp only [Arg.val] at haccNe
    refine wp_step_add_i64 ?_
    rw [wp_jump]; dsimp only [vals, Arg.val]
    obtain ⟨_, haccCap', haccEval⟩ := haccOk haccNe
    refine ih (accH', pEnd, cEnd, jH + 1, ()) ml'
      (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt')
      ⟨wsH', done ++ [polyP], hwsH'l.trans hwsHl, haccCap', hj1 ▸ hjLt', hpLe, hcLe,
        by rw [hj1]; exact parsePolysAt_add ps jH.toNat 1 stPos.toNat hparse
            (by simp only [parsePolysAt, Option.bind_eq_bind, hpolyP, Option.bind_some]),
        fun w hw env hhz => by
          have hhzPrev : HypsZero env done := fun h hh => hhz h (List.mem_append_left _ hh)
          have hhzP : evalPoly env polyP = 0#w :=
            hhz polyP (List.mem_append_right _ List.mem_cons_self)
          rw [haccEval w hw env, heval w hw env hhzPrev, hhzP,
            BitVec.mul_zero, BitVec.mul_zero, BitVec.add_zero],
        hmlBack⟩
  · dsimp only [Arg.val] at hjGe
    have hjGe' : (ps.getD 5 0#64).toNat ≤ jH.toNat := (getD0_eq_getElem ps 5 hps5).symm ▸ hjGe
    have hjEq : jH.toNat = (ps.getD 5 0#64).toNat := Nat.le_antisymm hjLe hjGe'
    rw [hjEq] at hparse
    refine wp_store_a64 0 (addr_mul8_imm (work + 6#64 * cap * 8#64) 0)
      (sep4_4 hml) Nat.zero_lt_two fun m1 hm1 => ?_
    refine wp_store_a64 1 (addr_mul8_imm (work + 6#64 * cap * 8#64) 1)
      hm1 Nat.one_lt_two fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2
    exact hQ 1#64 wsH accH pposH m2 hwsHl (Or.inr rfl) (sep4_4_back hm2)
      (fun _ => ⟨haccCap, hpposLe, done, hparse, heval⟩)

end LeanQbe.T.Examples.GrindCheckers.BvPoly
