/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.BvPoly.Proofs`: Full FrameCalc WP Soundness Proofs (`<= std3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) all 12 C0
functions of `bvpoly_module`:
`bvpoly_copy_range`, `bvpoly_monom_le`, `bvpoly_merge_run`, `bvpoly_merge_pass`, `bvpoly_sort`,
`bvpoly_check_zero`, `bvpoly_poly_end`, `bvpoly_mul_acc`, `bvpoly_width_mask`, `bvpoly_init_acc`,
`bvpoly_check_words`, `bvpoly_check_bytes`, & `bvPolyModule_ok : ModuleOk bvPolyEnv bvpoly_module`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Pure 64-Bit Array, SoA Term Slice, & Parser Helpers -/

private theorem getD0_set_self (ws : List (BitVec 64)) (k : Nat) (v : BitVec 64)
    (hk : k < ws.length) :
    (ws.set k v).getD k 0#64 = v := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem getD0_set_ne (ws : List (BitVec 64)) (k j : Nat) (v : BitVec 64) (hne : j ≠ k) :
    (ws.set k v).getD j 0#64 = ws.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private theorem getD0_eq_getElem (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    ws.getD k 0#64 = ws[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem getElem_eq_getD0 (ws : List (BitVec 64)) {i j : Nat}
    (hi : i < ws.length) (hij : i = j) :
    ws[i] = ws.getD j 0#64 := by
  subst hij
  exact (getD0_eq_getElem ws i hi).symm

private theorem list_set_congr {α : Type} {xs ys : List α} {i j : Nat} {v w : α}
    (hxy : xs = ys) (hij : i = j) (hvw : v = w) :
    xs.set i v = ys.set j w := by
  subst hxy; subst hij; subst hvw; rfl

private theorem termAt_write_self (ws : List (BitVec 64)) (cap i : Nat) (c m0 m1 : BitVec 64)
    (hi : i < cap) (hlen : 3 * cap ≤ ws.length) :
    termAt (((ws.set i c).set (cap + i) m0).set (2 * cap + i) m1) cap i = ⟨c, m0, m1⟩ := by
  unfold termAt
  rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
      getD0_set_self _ _ _ (by omega),
      getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ (by simp; omega),
      getD0_set_self _ _ _ (by simp; omega)]

private theorem termAt_write_ne (ws : List (BitVec 64)) (cap i j : Nat) (c m0 m1 : BitVec 64)
    (hi : i < cap) (hj : j < cap) (hne : j ≠ i) :
    termAt (((ws.set i c).set (cap + i) m0).set (2 * cap + i) m1) cap j = termAt ws cap j := by
  unfold termAt
  rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
      getD0_set_ne _ _ _ _ (by omega),
      getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
      getD0_set_ne _ _ _ _ (by omega),
      getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
      getD0_set_ne _ _ _ _ (by omega)]

private theorem termsSlice_snoc (ws : List (BitVec 64)) (cap lo n : Nat) :
    termsSlice ws cap lo (n + 1) = termsSlice ws cap lo n ++ [termAt ws cap (lo + n)] := by
  simp [termsSlice, List.range_succ]

private theorem termsSlice_append (ws : List (BitVec 64)) (cap lo n1 n2 : Nat) :
    termsSlice ws cap lo (n1 + n2) =
      termsSlice ws cap lo n1 ++ termsSlice ws cap (lo + n1) n2 := by
  induction n2 with
  | zero => simp [termsSlice]
  | succ n2 ih =>
    rw [← Nat.add_assoc, termsSlice_snoc, ih, termsSlice_snoc, List.append_assoc, Nat.add_assoc]

private theorem termsSlice_sub_of_eq {ws1 ws2 : List (BitVec 64)} {cap lo hi : Nat}
    (hle : lo ≤ hi) (h : termsSlice ws1 cap 0 hi = termsSlice ws2 cap 0 hi) :
    termsSlice ws1 cap 0 lo = termsSlice ws2 cap 0 lo ∧
    termsSlice ws1 cap lo (hi - lo) = termsSlice ws2 cap lo (hi - lo) := by
  have h1 := termsSlice_append ws1 cap 0 lo (hi - lo)
  have h2 := termsSlice_append ws2 cap 0 lo (hi - lo)
  simp only [Nat.zero_add, show lo + (hi - lo) = hi by omega] at h1 h2
  rw [h1, h2] at h
  have hlen : (termsSlice ws1 cap 0 lo).length = (termsSlice ws2 cap 0 lo).length := by
    simp [termsSlice]
  exact List.append_inj h hlen

private theorem termsSlice_write_lt (ws : List (BitVec 64)) (cap lo len idx : Nat)
    (c m0 m1 : BitVec 64) (hhi : lo + len ≤ idx) (hidx : idx < cap) :
    termsSlice (((ws.set idx c).set (cap + idx) m0).set (2 * cap + idx) m1) cap lo len =
      termsSlice ws cap lo len := by
  unfold termsSlice
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact termAt_write_ne ws cap idx (lo + k) c m0 m1 hidx (by omega) (by omega)

private theorem termsSlice_write_snoc (ws : List (BitVec 64)) (cap lo len : Nat)
    (c m0 m1 : BitVec 64) (hhi : lo + len < cap) (hlen : 3 * cap ≤ ws.length) :
    termsSlice (((ws.set (lo + len) c).set (cap + (lo + len)) m0).set
      (2 * cap + (lo + len)) m1) cap lo (len + 1) =
      termsSlice ws cap lo len ++ [⟨c, m0, m1⟩] := by
  rw [termsSlice_snoc, termsSlice_write_lt ws cap lo len (lo + len) c m0 m1 (Nat.le_refl _) hhi,
      termAt_write_self ws cap (lo + len) c m0 m1 hhi hlen]

private theorem termsSlice_take_eq (ws : List (BitVec 64)) (cap lo len : Nat)
    (hhi : lo + len ≤ cap) (_h3 : 3 * cap ≤ ws.length) :
    termsSlice (ws.take (3 * cap)) cap lo len = termsSlice ws cap lo len := by
  unfold termsSlice
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  unfold termAt
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_take_of_lt (by omega)]

private theorem evalSop_snoc {w : Nat} (env : Nat → BitVec w)
    (xs : List (List BvTerm × List BvTerm)) (a b : List BvTerm) :
    evalSop env (xs ++ [(a, b)]) = evalSop env xs + evalPoly env a * evalPoly env b := by
  induction xs with
  | nil => simp [evalSop]
  | cons x rest ih =>
    rcases x with ⟨u, v⟩
    simp [evalSop, ih, BitVec.add_assoc]

private theorem parsePairsAt_add (ws : List (BitVec 64)) :
    ∀ (k1 k2 pos : Nat) {xs ys : List (List BvTerm × List BvTerm)} {pos1 pos2 : Nat},
      parsePairsAt ws k1 pos = some (xs, pos1) →
      parsePairsAt ws k2 pos1 = some (ys, pos2) →
      parsePairsAt ws (k1 + k2) pos = some (xs ++ ys, pos2)
  | 0, k2, pos, xs, ys, pos1, pos2, h1, h2 => by
    simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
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
          simp

private theorem parsePolysAt_add (ws : List (BitVec 64)) :
    ∀ (k1 k2 pos : Nat) {xs ys : List (List BvTerm)} {pos1 pos2 : Nat},
      parsePolysAt ws k1 pos = some (xs, pos1) →
      parsePolysAt ws k2 pos1 = some (ys, pos2) →
      parsePolysAt ws (k1 + k2) pos = some (xs ++ ys, pos2)
  | 0, k2, pos, xs, ys, pos1, pos2, h1, h2 => by
    simp only [parsePolysAt, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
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
        simp

private theorem decodeTermsAt_length (ws : List (BitVec 64)) (pos : Nat) :
    ∀ k : Nat, (decodeTermsAt ws pos k).length = k
  | 0 => rfl
  | k + 1 => by simp [decodeTermsAt, decodeTermsAt_length ws (pos + 3) k]

private theorem decodeTermsAt_getElem (ws : List (BitVec 64)) :
    ∀ (k pos j : Nat) (hj : j < k),
      (decodeTermsAt ws pos k)[j]'(by rw [decodeTermsAt_length]; exact hj) =
        ⟨ws.getD (pos + 3 * j) 0#64, ws.getD (pos + 3 * j + 1) 0#64,
         ws.getD (pos + 3 * j + 2) 0#64⟩
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, pos, 0, _ => by simp [decodeTermsAt]
  | k + 1, pos, j + 1, hj => by
    have ih := decodeTermsAt_getElem ws k (pos + 3) j (by omega)
    change (decodeTermsAt ws (pos + 3) k)[j]'(by rw [decodeTermsAt_length]; omega) = _
    rw [ih]
    congr 1 <;> exact congrArg (fun idx => ws.getD idx 0#64) (by omega)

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
    rw [hget pos (by omega), hget (pos + 1) (by omega), hget (pos + 2) (by omega),
        decodeTermsAt_take_eq ws lo (pos + 3) k hi (by omega) hws]
    simp [Nat.add_assoc]

private theorem parsePolyAt_elim {ws : List (BitVec 64)} {lo hi : Nat} {poly : List BvTerm}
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
  have hlen : ((ws.drop lo).take (hi - lo)).length = 1 + 3 * (ws.getD lo 0#64).toNat := by
    rw [List.length_take, List.length_drop]; omega
  have hget0 : ((ws.drop lo).take (hi - lo)).getD 0 0#64 = ws.getD lo 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 0 < hi - lo),
      List.getElem?_drop, Nat.add_zero]
  have hpos : 0 < ((ws.drop lo).take (hi - lo)).length := by omega
  have hok : (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
      3 * (ws.getD lo 0#64).toNat ≤ ((ws.drop lo).take (hi - lo)).length - 0 - 1 := by omega
  unfold parsePolyAt
  simp only [hpos, hget0, hok, and_self, ↓reduceIte]
  have hdec := decodeTermsAt_take_eq ws lo 1 (ws.getD lo 0#64).toNat (hi - lo)
    (by omega) (by omega)
  rw [hdec, ← hpoly]
  simp only [Option.some.injEq, Prod.mk.injEq]
  exact ⟨trivial, by omega⟩

private theorem parsePolyAt_slice_len {ws : List (BitVec 64)} {lo hi : Nat} {poly : List BvTerm}
    (h : parsePolyAt ws lo = some (poly, hi)) :
    parsePolyAt ((ws.drop lo).take (hi - lo)) 0 =
      some (poly, ((ws.drop lo).take (hi - lo)).length) := by
  obtain ⟨hlt, _, h3, _, hhi⟩ := parsePolyAt_elim h
  have hlen : ((ws.drop lo).take (hi - lo)).length = hi - lo := by
    rw [List.length_take, List.length_drop]; omega
  rw [hlen]
  exact parsePolyAt_slice h
private theorem evalPoly_take_snoc {w : Nat} (env : Nat → BitVec w) (xs : List BvTerm)
    (i : Nat) (hi : i < xs.length) :
    evalPoly env (xs.take (i + 1)) = evalPoly env (xs.take i) + evalTerm env xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, evalPoly_snoc]

/-! ## 2. Byte-Buffer & `array64` Splitting Helpers -/

private theorem bytesOf64_length (ws : List (BitVec 64)) :
    (bytesOf (t := i64) ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change (Int.toBytes 8 ((toBits i64 w).setWidth 64).toInt ++
      bytesOf (t := i64) rest).length = 8 * (rest.length + 1)
    rw [List.length_append, Int.toBytes_length, ih]
    omega

private theorem toBytes8_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

private theorem exists_words64 :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words64 k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++
      bytesOf (t := i64) ws = bs
    rw [hbw, toBytes8_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

private theorem array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) p ws = bytes p (bytesOf (t := i64) ws) := by
  funext m
  apply propext
  constructor
  · intro hm
    exact (array_eq_bytesOf (t := i64) p ws h hm).symm
  · intro hm
    rw [← hm]
    exact array_bytes (t := i64) p ws h

private theorem bytesOf64_append (xs ys : List (BitVec 64)) :
    bytesOf (t := i64) (xs ++ ys) = bytesOf (t := i64) xs ++ bytesOf (t := i64) ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) (rest ++ ys) =
      (Int.toBytes 8 x.toInt ++ bytesOf (t := i64) rest) ++ bytesOf (t := i64) ys
    rw [ih, List.append_assoc]

private theorem array64_split (p : BitVec 64) (ws : List (BitVec 64)) (k : Nat)
    (hk : k ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) p ws =
      (array (t := i64) p (ws.take k) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
  have h1 : 8 * (ws.take k).length ≤ 2 ^ 64 := by rw [List.length_take]; omega
  have h2 : 8 * (ws.drop k).length ≤ 2 ^ 64 := by rw [List.length_drop]; omega
  rw [array64_eq_bytes p ws hfit, array64_eq_bytes p (ws.take k) h1,
      array64_eq_bytes _ (ws.drop k) h2]
  have hb : bytesOf (t := i64) ws =
      bytesOf (t := i64) (ws.take k) ++ bytesOf (t := i64) (ws.drop k) := by
    conv => lhs; rw [← List.take_append_drop k ws]
    exact bytesOf64_append _ _
  have hlen : (bytesOf (t := i64) (ws.take k)).length = 8 * k := by
    rw [bytesOf64_length, List.length_take_of_le hk]
  have happ := eq_append_At p (bytesOf (t := i64) (ws.take k)) (bytesOf (t := i64) (ws.drop k))
    (by rw [bytesOf64_length, bytesOf64_length, List.length_take, List.length_drop]; omega)
  change bytes p (bytesOf (t := i64) ws) =
    (bytes p (bytesOf (t := i64) (ws.take k)) ⋆
      bytes (p + BitVec.ofNat 64 (8 * k)) (bytesOf (t := i64) (ws.drop k)))
  rw [hb, ← hlen]
  exact happ

private theorem array64_split_slice (p : BitVec 64) (ws : List (BitVec 64)) (a b : Nat)
    (hab : a ≤ b) (hb : b ≤ ws.length) (hfit : 8 * ws.length < 2 ^ 64) :
    array (t := i64) p ws =
      (array (t := i64) p (ws.take a) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * a)) ((ws.drop a).take (b - a)) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * b)) (ws.drop b)) := by
  have h1 := array64_split p ws a (by omega) (by omega)
  have hdLen : (ws.drop a).length = ws.length - a := List.length_drop
  have h2 := array64_split (p + BitVec.ofNat 64 (8 * a)) (ws.drop a) (b - a)
    (by omega) (by omega)
  have haddr : p + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * (b - a)) =
      p + BitVec.ofNat 64 (8 * b) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr, List.drop_drop, show a + (b - a) = b by omega] at h2
  rw [h1, h2]
  funext m
  exact propext ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem array64_split_pair (p : BitVec 64) (ws : List (BitVec 64)) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ ws.length) (hfit : 8 * ws.length < 2 ^ 64) :
    array (t := i64) p ws =
      (array (t := i64) p (ws.take a) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * a)) ((ws.drop a).take (b - a)) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * b)) ((ws.drop b).take (c - b)) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * c)) (ws.drop c)) := by
  have h1 := array64_split_slice p ws a b hab (by omega) hfit
  have hdLen : (ws.drop b).length = ws.length - b := List.length_drop
  have h2 := array64_split (p + BitVec.ofNat 64 (8 * b)) (ws.drop b) (c - b)
    (by omega) (by omega)
  have haddr : p + BitVec.ofNat 64 (8 * b) + BitVec.ofNat 64 (8 * (c - b)) =
      p + BitVec.ofNat 64 (8 * c) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr, List.drop_drop, show b + (c - b) = c by omega] at h2
  rw [h1, h2]
  funext m
  exact propext ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem bytes_split_prefix (p : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes p bs = (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 k) (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have happ := eq_append_At p (bs.take k) (bs.drop k)
    (by rw [List.length_take, List.length_drop]; omega)
  rw [List.take_append_drop k bs, hlen] at happ
  exact happ

/-! ## 3. WP Proofs for Copy-Range, Sorting, Zero-Check, & Parsing Primitives -/

/-- `bvpoly_copy_range` satisfies `copyRangeSpec`. -/
public theorem bvpoly_copy_range_wp (Γ : Env) :
    ∀ xs m Q X, copyRangeSpec xs m Q X → Func.wp Γ bvpoly_copy_range_body xs m Q X := by
  rintro ⟨src, dst, cap, srcI, srcEnd, dstI, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hsle, hsendc, hdcap, hcapLt, hQ⟩
  unfold Func.wp bvpoly_copy_range_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (s, d, rem, ()) ml => ∃ ds' : List (BitVec 64),
          ds'.length = ds.length ∧
          srcI.toNat ≤ s.toNat ∧ s.toNat ≤ srcEnd.toNat ∧
          rem.toNat = srcEnd.toNat - s.toNat ∧
          d.toNat = dstI.toNat + (s.toNat - srcI.toNat) ∧
          termsSlice ds' cap.toNat 0 dstI.toNat = termsSlice ds cap.toNat 0 dstI.toNat ∧
          termsSlice ds' cap.toNat dstI.toNat (s.toNat - srcI.toNat) =
            termsSlice ss cap.toNat srcI.toNat (s.toNat - srcI.toNat) ∧
          (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
        (fun (_, _, rem, ()) _ => rem.toNat)
        (fun J hJ => ?_) (fun J (s, d, rem, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨ds, rfl, Nat.le_refl _, hsle, by bv_omega, by omega, rfl,
              by simp [termsSlice], hm⟩
      · rcases hinv with ⟨ds', hd'l, hs1, hs2, hremEq, hdEq, hpre, hcopied, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hremPos _ pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
              have hsLt' : s.toNat < srcEnd.toNat := by bv_omega
              have hdLt' : d.toNat < cap.toNat := by omega
              have hs1' : (s + 1).toNat = s.toNat + 1 := by bv_omega
              have hd1' : (d + 1).toNat = d.toNat + 1 := by bv_omega
              have hrem1' : (rem - 1).toNat = rem.toNat - 1 := by bv_omega
              have hd0 : (d * 8#64).toNat / 8 = d.toNat := by bv_omega
              have hdC : ((cap + d) * 8#64).toNat / 8 = cap.toNat + d.toNat := by bv_omega
              have hdC2 : ((cap + cap + d) * 8#64).toNat / 8 = 2 * cap.toNat + d.toNat := by
                bv_omega
              have hs0 : (s * 8#64).toNat / 8 = s.toNat := by bv_omega
              have hsC : ((cap + s) * 8#64).toNat / 8 = cap.toNat + s.toNat := by bv_omega
              have hsC2 : ((cap + cap + s) * 8#64).toNat / 8 = 2 * cap.toNat + s.toNat := by
                bv_omega
              have hpk0 : pk0 = ((ds'.set d.toNat (ss.getD s.toNat 0#64)).set
                  (cap.toNat + d.toNat) (ss.getD (cap.toNat + s.toNat) 0#64)).set
                  (2 * cap.toNat + d.toNat) (ss.getD (2 * cap.toNat + s.toNat) 0#64) := by
                rw [hpkeq0, hpkeq1, hpkeq2]
                refine list_set_congr (list_set_congr (list_set_congr rfl hd0
                  (getElem_eq_getD0 ss _ hs0)) hdC (getElem_eq_getD0 ss _ hsC)) hdC2
                  (getElem_eq_getD0 ss _ hsC2)
              refine ⟨pk0, by simp [hpkeq0, hpkeq1, hpkeq2, hd'l], by omega, by omega,
                by omega, by omega, ?_, ?_, by framecalc⟩
              · rw [hpk0, termsSlice_write_lt _ _ _ _ _ _ _ _ (by omega) (by omega), hpre]
              · rw [hpk0, hs1', show s.toNat + 1 - srcI.toNat = (s.toNat - srcI.toNat) + 1 by omega]
                have hws := termsSlice_write_snoc ds' cap.toNat dstI.toNat (s.toNat - srcI.toNat)
                  (ss.getD s.toNat 0#64) (ss.getD (cap.toNat + s.toNat) 0#64)
                  (ss.getD (2 * cap.toNat + s.toNat) 0#64) (by omega) (by omega)
                rw [show dstI.toNat + (s.toNat - srcI.toNat) = d.toNat by omega] at hws
                rw [hws, hcopied, termsSlice_snoc,
                    show srcI.toNat + (s.toNat - srcI.toNat) = s.toNat by omega]
                rfl
          · tactic =>
              have hrem0 : rem.toNat = 0 := by bv_omega
              have hsEq : s.toNat = srcEnd.toNat := by omega
              have hdRet : d = dstI + (srcEnd - srcI) := by
                apply BitVec.eq_of_toNat_eq; bv_omega
              rw [hdRet]
              exact hQ ds' ml hd'l hpre (hsEq ▸ hcopied) hml

/-- `bvpoly_monom_le` satisfies `monomLeSpec`. -/
public theorem bvpoly_monom_le_wp (Γ : Env) :
    ∀ xs m Q X, monomLeSpec xs m Q X → Func.wp Γ bvpoly_monom_le_body xs m Q X := by
  rintro ⟨am0, am1, bm0, bm1, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bvpoly_monom_le_body
  sym => fsteps

private theorem merge_write_stepP {ss ds ds' pk0 : List (BitVec 64)}
    {cap lo mid hi p q o : BitVec 64}
    (hd'l : ds'.length = ds.length) (hdl : ds.length = 3 * cap.toNat)
    (hlp : lo.toNat ≤ p.toNat) (hpLt : p.toNat < mid.toNat)
    (hmq : mid.toNat ≤ q.toNat) (hqh : q.toNat ≤ hi.toNat)
    (hhic : hi.toNat ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hoEq : o.toNat = p.toNat + (q.toNat - mid.toNat))
    (hpre : termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat)
    (hperm : List.Perm (termsSlice ds' cap.toNat lo.toNat (o.toNat - lo.toNat))
      (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
       termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)))
    (hpk0 : pk0 = ((ds'.set o.toNat (ss.getD p.toNat 0#64)).set
      (cap.toNat + o.toNat) (ss.getD (cap.toNat + p.toNat) 0#64)).set
      (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + p.toNat) 0#64)) :
    pk0.length = ds.length ∧
    lo.toNat ≤ (p + 1).toNat ∧ (p + 1).toNat ≤ mid.toNat ∧
    mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
    (o + 1).toNat = (p + 1).toNat + (q.toNat - mid.toNat) ∧
    termsSlice pk0 cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
    List.Perm (termsSlice pk0 cap.toNat lo.toNat ((o + 1).toNat - lo.toNat))
      (termsSlice ss cap.toNat lo.toNat ((p + 1).toNat - lo.toNat) ++
       termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)) := by
  have hp1 : (p + 1).toNat = p.toNat + 1 := by bv_omega
  have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
  refine ⟨by simp [hpk0, hd'l], by omega, by omega, hmq, hqh, by omega, ?_, ?_⟩
  · rw [hpk0, termsSlice_write_lt _ _ _ _ _ _ _ _ (by omega) (by omega), hpre]
  · rw [hpk0, ho1, hp1, show o.toNat + 1 - lo.toNat = (o.toNat - lo.toNat) + 1 by omega,
        show p.toNat + 1 - lo.toNat = (p.toNat - lo.toNat) + 1 by omega]
    have hws := termsSlice_write_snoc ds' cap.toNat lo.toNat (o.toNat - lo.toNat)
      (ss.getD p.toNat 0#64) (ss.getD (cap.toNat + p.toNat) 0#64)
      (ss.getD (2 * cap.toNat + p.toNat) 0#64) (by omega) (by omega)
    rw [show lo.toNat + (o.toNat - lo.toNat) = o.toNat by omega] at hws
    rw [hws, termsSlice_snoc, show lo.toNat + (p.toNat - lo.toNat) = p.toNat by omega]
    refine (hperm.append_right _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

private theorem merge_write_stepQ {ss ds ds' pk0 : List (BitVec 64)}
    {cap lo mid hi p q o : BitVec 64}
    (hd'l : ds'.length = ds.length) (hdl : ds.length = 3 * cap.toNat)
    (hlp : lo.toNat ≤ p.toNat) (hpm : p.toNat ≤ mid.toNat)
    (hmq : mid.toNat ≤ q.toNat) (hqLt : q.toNat < hi.toNat)
    (hhic : hi.toNat ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hoEq : o.toNat = p.toNat + (q.toNat - mid.toNat))
    (hpre : termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat)
    (hperm : List.Perm (termsSlice ds' cap.toNat lo.toNat (o.toNat - lo.toNat))
      (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
       termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)))
    (hpk0 : pk0 = ((ds'.set o.toNat (ss.getD q.toNat 0#64)).set
      (cap.toNat + o.toNat) (ss.getD (cap.toNat + q.toNat) 0#64)).set
      (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + q.toNat) 0#64)) :
    pk0.length = ds.length ∧
    lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
    mid.toNat ≤ (q + 1).toNat ∧ (q + 1).toNat ≤ hi.toNat ∧
    (o + 1).toNat = p.toNat + ((q + 1).toNat - mid.toNat) ∧
    termsSlice pk0 cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
    List.Perm (termsSlice pk0 cap.toNat lo.toNat ((o + 1).toNat - lo.toNat))
      (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
       termsSlice ss cap.toNat mid.toNat ((q + 1).toNat - mid.toNat)) := by
  have hq1 : (q + 1).toNat = q.toNat + 1 := by bv_omega
  have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
  refine ⟨by simp [hpk0, hd'l], hlp, hpm, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hpk0, termsSlice_write_lt _ _ _ _ _ _ _ _ (by omega) (by omega), hpre]
  · rw [hpk0, ho1, hq1, show o.toNat + 1 - lo.toNat = (o.toNat - lo.toNat) + 1 by omega,
        show q.toNat + 1 - mid.toNat = (q.toNat - mid.toNat) + 1 by omega]
    have hws := termsSlice_write_snoc ds' cap.toNat lo.toNat (o.toNat - lo.toNat)
      (ss.getD q.toNat 0#64) (ss.getD (cap.toNat + q.toNat) 0#64)
      (ss.getD (2 * cap.toNat + q.toNat) 0#64) (by omega) (by omega)
    rw [show lo.toNat + (o.toNat - lo.toNat) = o.toNat by omega] at hws
    rw [hws, termsSlice_snoc, show mid.toNat + (q.toNat - mid.toNat) = q.toNat by omega,
        ← List.append_assoc]
    exact hperm.append_right _

private theorem merge_drain_perm {ss ds ds' ds2 ds3 : List (BitVec 64)}
    {cap lo mid hi p q o : Nat}
    (hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (hoEq : o = p + (q - mid))
    (hpre : termsSlice ds' cap 0 lo = termsSlice ds cap 0 lo)
    (hperm : List.Perm (termsSlice ds' cap lo (o - lo))
      (termsSlice ss cap lo (p - lo) ++ termsSlice ss cap mid (q - mid)))
    (hpre2 : termsSlice ds2 cap 0 o = termsSlice ds' cap 0 o)
    (hcp2 : termsSlice ds2 cap o (mid - p) = termsSlice ss cap p (mid - p))
    (hpre3 : termsSlice ds3 cap 0 (o + (mid - p)) = termsSlice ds2 cap 0 (o + (mid - p)))
    (hcp3 : termsSlice ds3 cap (o + (mid - p)) (hi - q) = termsSlice ss cap q (hi - q)) :
    termsSlice ds3 cap 0 lo = termsSlice ds cap 0 lo ∧
    List.Perm (termsSlice ds3 cap lo (hi - lo)) (termsSlice ss cap lo (hi - lo)) := by
  have ⟨h2lo, h2mid⟩ := termsSlice_sub_of_eq (by omega : lo ≤ o) hpre2
  have ⟨h3o, h3p⟩ := termsSlice_sub_of_eq (by omega : o ≤ o + (mid - p)) hpre3
  have ⟨h3lo, h3mid⟩ := termsSlice_sub_of_eq (by omega : lo ≤ o) h3o
  refine ⟨h3lo.trans (h2lo.trans hpre), ?_⟩
  have hds3 : termsSlice ds3 cap lo (hi - lo) =
      termsSlice ds' cap lo (o - lo) ++ termsSlice ss cap p (mid - p) ++
      termsSlice ss cap q (hi - q) := by
    have ha := termsSlice_append ds3 cap lo (o + (mid - p) - lo) (hi - q)
    rw [show o + (mid - p) - lo + (hi - q) = hi - lo by omega,
        show lo + (o + (mid - p) - lo) = o + (mid - p) by omega] at ha
    have hb := termsSlice_append ds3 cap lo (o - lo) (mid - p)
    rw [show o - lo + (mid - p) = o + (mid - p) - lo by omega,
        show lo + (o - lo) = o by omega] at hb
    rw [show o + (mid - p) - o = mid - p by omega] at h3p
    rw [ha, hb, h3mid, h2mid, h3p, hcp2, hcp3]
  rw [hds3]
  have h1 : List.Perm
      (termsSlice ds' cap lo (o - lo) ++ termsSlice ss cap p (mid - p) ++
        termsSlice ss cap q (hi - q))
      ((termsSlice ss cap lo (p - lo) ++ termsSlice ss cap mid (q - mid)) ++
        termsSlice ss cap p (mid - p) ++ termsSlice ss cap q (hi - q)) :=
    ((hperm.append_right _).append_right _)
  refine h1.trans ?_
  have hswap : List.Perm
      ((termsSlice ss cap lo (p - lo) ++ termsSlice ss cap mid (q - mid)) ++
        termsSlice ss cap p (mid - p))
      ((termsSlice ss cap lo (p - lo) ++ termsSlice ss cap p (mid - p)) ++
        termsSlice ss cap mid (q - mid)) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  refine (hswap.append_right _).trans ?_
  have hleft := termsSlice_append ss cap lo (p - lo) (mid - p)
  rw [show p - lo + (mid - p) = mid - lo by omega, show lo + (p - lo) = p by omega] at hleft
  have hright := termsSlice_append ss cap mid (q - mid) (hi - q)
  rw [show q - mid + (hi - q) = hi - mid by omega, show mid + (q - mid) = q by omega] at hright
  have hfull := termsSlice_append ss cap lo (mid - lo) (hi - mid)
  rw [show mid - lo + (hi - mid) = hi - lo by omega, show lo + (mid - lo) = mid by omega] at hfull
  rw [← hleft, List.append_assoc, ← hright, ← hfull]

/-- `bvpoly_merge_run` satisfies `mergeRunSpec`. -/
public theorem bvpoly_merge_run_wp (Γ : Env)
    (hML : Γ.Has "bvpoly_monom_le" monomLeSpec)
    (hCR : Γ.Has "bvpoly_copy_range" copyRangeSpec) :
    ∀ xs m Q X, mergeRunSpec xs m Q X → Func.wp Γ bvpoly_merge_run_body xs m Q X := by
  rintro ⟨src, dst, cap, lo, mid, hi, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hlom, hmhi, hhic, hcapLt, hQ⟩
  unfold Func.wp bvpoly_merge_run_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (p, q, o, ()) ml => ∃ ds' : List (BitVec 64),
          ds'.length = ds.length ∧
          lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
          mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
          o.toNat = p.toNat + (q.toNat - mid.toNat) ∧
          termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
          List.Perm (termsSlice ds' cap.toNat lo.toNat (o.toNat - lo.toNat))
            (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
             termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)) ∧
          (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
        (fun (p, q, _, ()) _ => (mid.toNat - p.toNat) + (hi.toNat - q.toNat))
        (fun J hJ => ?_) (fun J (p, q, o, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨ds, rfl, Nat.le_refl _, hlom, Nat.le_refl _, hmhi, by omega, rfl,
              by simp [termsSlice], hm⟩
      · rcases hinv with ⟨ds', hd'l, hlp, hpm, hmq, hqh, hoEq, hpre, hperm, hml⟩
        sym =>
          fsteps
          · fcall hML
            rename_i rle
            fsteps
            · tactic => bv_omega
            · tactic =>
                rename_i hpLt hqLt _ pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
                have ho0 : (o * 8#64).toNat / 8 = o.toNat := by bv_omega
                have hoC : ((cap + o) * 8#64).toNat / 8 = cap.toNat + o.toNat := by bv_omega
                have hoC2 : ((cap + cap + o) * 8#64).toNat / 8 =
                    2 * cap.toNat + o.toNat := by bv_omega
                have hp0 : (p * 8#64).toNat / 8 = p.toNat := by bv_omega
                have hpC : ((cap + p) * 8#64).toNat / 8 = cap.toNat + p.toNat := by bv_omega
                have hpC2 : ((cap + cap + p) * 8#64).toNat / 8 =
                    2 * cap.toNat + p.toNat := by bv_omega
                have hpk0 : pk0 = ((ds'.set o.toNat (ss.getD p.toNat 0#64)).set
                    (cap.toNat + o.toNat) (ss.getD (cap.toNat + p.toNat) 0#64)).set
                    (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + p.toNat) 0#64) := by
                  rw [hpkeq0, hpkeq1, hpkeq2]
                  refine list_set_congr (list_set_congr (list_set_congr rfl ho0
                    (getElem_eq_getD0 ss _ hp0)) hoC (getElem_eq_getD0 ss _ hpC)) hoC2
                    (getElem_eq_getD0 ss _ hpC2)
                have hs := merge_write_stepP hd'l hdl hlp (by bv_omega) hmq hqh hhic hcapLt
                  hoEq hpre hperm hpk0
                exact ⟨pk0, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
                  hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2, by framecalc⟩
            · tactic => bv_omega
            · tactic =>
                rename_i hpLt hqLt _ pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
                have ho0 : (o * 8#64).toNat / 8 = o.toNat := by bv_omega
                have hoC : ((cap + o) * 8#64).toNat / 8 = cap.toNat + o.toNat := by bv_omega
                have hoC2 : ((cap + cap + o) * 8#64).toNat / 8 =
                    2 * cap.toNat + o.toNat := by bv_omega
                have hq0 : (q * 8#64).toNat / 8 = q.toNat := by bv_omega
                have hqC : ((cap + q) * 8#64).toNat / 8 = cap.toNat + q.toNat := by bv_omega
                have hqC2 : ((cap + cap + q) * 8#64).toNat / 8 =
                    2 * cap.toNat + q.toNat := by bv_omega
                have hpk0 : pk0 = ((ds'.set o.toNat (ss.getD q.toNat 0#64)).set
                    (cap.toNat + o.toNat) (ss.getD (cap.toNat + q.toNat) 0#64)).set
                    (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + q.toNat) 0#64) := by
                  rw [hpkeq0, hpkeq1, hpkeq2]
                  refine list_set_congr (list_set_congr (list_set_congr rfl ho0
                    (getElem_eq_getD0 ss _ hq0)) hoC (getElem_eq_getD0 ss _ hqC)) hoC2
                    (getElem_eq_getD0 ss _ hqC2)
                have hs := merge_write_stepQ hd'l hdl hlp hpm hmq (by bv_omega) hhic hcapLt
                  hoEq hpre hperm hpk0
                exact ⟨pk0, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
                  hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2, by framecalc⟩
          · fcall hCR
            rename_i _ ds2 ml2 hd2l hpre2 hcp2
            fsteps
            fcall hCR
            rename_i ds3 ml3 hd3l hpre3 hcp3
            fsteps
            tactic =>
              have ho2 : (o + (mid - p)).toNat = o.toNat + (mid.toNat - p.toNat) := by bv_omega
              rw [ho2] at hpre3 hcp3
              have ⟨hlo3, hperm3⟩ := merge_drain_perm hlp hpm hmq hqh hoEq hpre hperm
                hpre2 hcp2 hpre3 hcp3
              exact hQ ds3 ml3 (hd3l.trans (hd2l.trans hd'l)) hlo3 hperm3 (by framecalc using hm)
          · fcall hCR
            rename_i ds2 ml2 hd2l hpre2 hcp2
            fsteps
            fcall hCR
            rename_i ds3 ml3 hd3l hpre3 hcp3
            fsteps
            tactic =>
              have ho2 : (o + (mid - p)).toNat = o.toNat + (mid.toNat - p.toNat) := by bv_omega
              rw [ho2] at hpre3 hcp3
              have ⟨hlo3, hperm3⟩ := merge_drain_perm hlp hpm hmq hqh hoEq hpre hperm
                hpre2 hcp2 hpre3 hcp3
              exact hQ ds3 ml3 (hd3l.trans (hd2l.trans hd'l)) hlo3 hperm3 (by framecalc using hm)

private theorem merge_pass_combine {ss ds2 : List (BitVec 64)} {cap lo hi : Nat}
    (hle : lo ≤ hi)
    (hperm : List.Perm (termsSlice ds2 cap 0 lo) (termsSlice ss cap 0 lo))
    (hrun : List.Perm (termsSlice ds2 cap lo (hi - lo)) (termsSlice ss cap lo (hi - lo))) :
    List.Perm (termsSlice ds2 cap 0 hi) (termsSlice ss cap 0 hi) := by
  have h1 := termsSlice_append ds2 cap 0 lo (hi - lo)
  have h2 := termsSlice_append ss cap 0 lo (hi - lo)
  simp only [Nat.zero_add, show lo + (hi - lo) = hi by omega] at h1 h2
  rw [h1, h2]
  exact hperm.append hrun

/-- `bvpoly_merge_pass` satisfies `mergePassSpec`. -/
public theorem bvpoly_merge_pass_wp (Γ : Env)
    (hMR : Γ.Has "bvpoly_merge_run" mergeRunSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ bvpoly_merge_pass_body xs m Q X := by
  rintro ⟨src, dst, cap, n, width, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hncap, hwPos, hwLt, hcapLt, hQ⟩
  unfold Func.wp bvpoly_merge_pass_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (lo, ()) ml => ∃ ds' : List (BitVec 64),
          ds'.length = ds.length ∧
          lo.toNat ≤ n.toNat ∧
          List.Perm (termsSlice ds' cap.toNat 0 lo.toNat) (termsSlice ss cap.toNat 0 lo.toNat) ∧
          (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
        (fun (lo, ()) _ => n.toNat - lo.toNat)
        (fun J hJ => ?_) (fun J (lo, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ds, rfl, Nat.zero_le _, by simp [termsSlice], hm⟩
      · rcases hinv with ⟨ds', hd'l, hlon, hperm, hml⟩
        sym =>
          fsteps
          · fcall hMR
            rename_i ds2 ml2 hd2l hpre2 hpermRun
            fsteps
            · tactic => bv_omega
            · tactic =>
                exact ⟨ds2, hd2l.trans hd'l, Nat.le_refl _,
                  merge_pass_combine (by omega) (hpre2 ▸ hperm) hpermRun, by framecalc⟩
          · fcall hMR
            rename_i ds2 ml2 hd2l hpre2 hpermRun
            fsteps
            · tactic => bv_omega
            · tactic =>
                exact ⟨ds2, hd2l.trans hd'l, Nat.le_refl _,
                  merge_pass_combine (by omega) (hpre2 ▸ hperm) hpermRun, by framecalc⟩
          · fcall hMR
            rename_i ds2 ml2 hd2l hpre2 hpermRun
            fsteps
            · tactic => bv_omega
            · tactic =>
                exact ⟨ds2, hd2l.trans hd'l, by bv_omega,
                  merge_pass_combine (by bv_omega) (hpre2 ▸ hperm) hpermRun, by framecalc⟩
          · tactic =>
              have hloEq : lo.toNat = n.toNat := by bv_omega
              exact hQ ds' ml hd'l (hloEq ▸ hperm) hml

/-- `bvpoly_sort` satisfies `sortSpec`. -/
public theorem bvpoly_sort_wp (Γ : Env)
    (hMP : Γ.Has "bvpoly_merge_pass" mergePassSpec)
    (hCR : Γ.Has "bvpoly_copy_range" copyRangeSpec) :
    ∀ xs m Q X, sortSpec xs m Q X → Func.wp Γ bvpoly_sort_body xs m Q X := by
  rintro ⟨work, cap, n, ⟨⟩⟩ mem Q X ⟨ws, R, hm, hwl, hncap, hcapLt, hQ⟩
  unfold Func.wp bvpoly_sort_body
  have hfit : 8 * ws.length ≤ 2 ^ 64 := by omega
  have hsplit := array64_split work ws (3 * cap.toNat) (by omega) hfit
  have htmpAddr : work + BitVec.ofNat 64 (8 * (3 * cap.toNat)) = work + 3#64 * cap * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  rw [htmpAddr] at hsplit
  have hmSplit : (array (t := i64) work (ws.take (3 * cap.toNat)) ⋆
      array (t := i64) (work + 3#64 * cap * 8#64) (ws.drop (3 * cap.toNat)) ⋆ R) mem := by
    rw [hsplit] at hm
    framecalc using hm
  have hrejoin : ∀ (a b : List (BitVec 64)) (m' : Mem 64),
      a.length = 3 * cap.toNat → b.length = 3 * cap.toNat →
      (array (t := i64) work a ⋆ array (t := i64) (work + 3#64 * cap * 8#64) b ⋆ R) m' →
      ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
        ws'.take (3 * cap.toNat) = a ∧ (array (t := i64) work ws' ⋆ R) m' := by
    intro a b m' hal hbl hm'
    refine ⟨a ++ b, by simp [hal, hbl, hwl]; omega, by simp [hal], ?_⟩
    have hsp := array64_split work (a ++ b) (3 * cap.toNat) (by simp [hal, hbl])
      (by simp [hal, hbl]; omega)
    rw [htmpAddr, List.take_left' hal, List.drop_left' hal] at hsp
    rw [hsp]
    framecalc using hm'
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (width, ()) ml => ∃ (a b : List (BitVec 64)),
          a.length = 3 * cap.toNat ∧ b.length = 3 * cap.toNat ∧
          0 < width.toNat ∧ width.toNat < 2 ^ 31 ∧
          List.Perm (termsSlice a cap.toNat 0 n.toNat) (termsSlice ws cap.toNat 0 n.toNat) ∧
          (array (t := i64) work a ⋆ array (t := i64) (work + 3#64 * cap * 8#64) b ⋆ R) ml)
        (fun (width, ()) _ => n.toNat - width.toNat)
        (fun J hJ => ?_) (fun J (width, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨ws.take (3 * cap.toNat), ws.drop (3 * cap.toNat),
              by rw [List.length_take]; omega, by rw [List.length_drop]; omega,
              by decide, by decide, ?_, hmSplit⟩
            rw [termsSlice_take_eq ws cap.toNat 0 n.toNat (by omega) (by omega)]
      · rcases hinv with ⟨a, b, hal, hbl, hwPos, hwLt, hperm, hml⟩
        sym =>
          fsteps
          · fcall hMP
            rename_i b1 ml1 hb1l hperm1
            fsteps
            · fcall hMP
              rename_i a2 ml2 ha2l hperm2
              fsteps
              · tactic => bv_omega
              · tactic =>
                  exact ⟨a2, b1, ha2l.trans hal, hb1l.trans hbl, by bv_omega, by bv_omega,
                    hperm2.trans (hperm1.trans hperm), by framecalc⟩
            · fcall hCR
              rename_i a2 ml2 ha2l _ hcopy
              fsteps
              tactic =>
                obtain ⟨ws', hws'l, htk, hmOut⟩ := hrejoin a2 b1 ml2 (ha2l.trans hal)
                  (hb1l.trans hbl) (by framecalc)
                have hpermOut : List.Perm (termsSlice ws' cap.toNat 0 n.toNat)
                    (termsSlice ws cap.toNat 0 n.toNat) := by
                  rw [← termsSlice_take_eq ws' cap.toNat 0 n.toNat (by omega) (by omega), htk]
                  rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] at hcopy
                  rw [hcopy]
                  exact hperm1.trans hperm
                exact hQ ws' ml2 hws'l hpermOut hmOut
          · tactic =>
              obtain ⟨ws', hws'l, htk, hmOut⟩ := hrejoin a b ml hal hbl hml
              have hpermOut : List.Perm (termsSlice ws' cap.toNat 0 n.toNat)
                  (termsSlice ws cap.toNat 0 n.toNat) := by
                rw [← termsSlice_take_eq ws' cap.toNat 0 n.toNat (by omega) (by omega), htk]
                exact hperm
              exact hQ ws' ml hws'l hpermOut hmOut

/-- `bvpoly_check_zero` satisfies `checkZeroSpec`. -/
public theorem bvpoly_check_zero_wp (Γ : Env) :
    ∀ xs m Q X, checkZeroSpec xs m Q X → Func.wp Γ bvpoly_check_zero_body xs m Q X := by
  rintro ⟨work, cap, n, mask, ⟨⟩⟩ mem Q X ⟨ws, w, R, hm, h3, hncap, hcapLt, hvw, hmask, hQ⟩
  unfold Func.wp bvpoly_check_zero_body
  have hwLe64 : w ≤ 64 := validWidth_le64 hvw
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inr rfl
    · tactic =>
        intro _ env
        have hn0 : n.toNat = 0 := by bv_omega
        rw [hn0]; rfl
    · ftactic =>
        have hnPos : 0 < n.toNat := by bv_omega
        have hcapPos : 0 < cap.toNat := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64, i64, i64, i64])
              (fun (km0, km1, sum, i, ()) ml =>
                ml = mem ∧ 1 ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
                ∀ env : Nat → BitVec w,
                  evalPoly env (termsSlice ws cap.toNat 0 i.toNat) =
                    sum.truncate w * evalMonom km0 km1 env)
              (fun (_, _, _, i, ()) _ => n.toNat - i.toNat)
              (fun J hJ => ?_) (fun J (km0, km1, sum, i, ()) ml hinv ih => ?_)
            · sym =>
                fsteps
                tactic =>
                  refine ⟨rfl, Nat.le_refl _, hnPos, fun env => ?_⟩
                  have h1 : termsSlice ws cap.toNat 0 (BitVec.toNat (1 : BitVec 64)) =
                      [termAt ws cap.toNat 0] := by
                    simp [termsSlice]
                  rw [h1]
                  simp only [evalPoly, BitVec.add_zero, evalTerm, termAt, Nat.add_zero,
                    BitVec.truncate]
                  have hc : (cap * 8#64).toNat / 8 = cap.toNat := by bv_omega
                  have hc2 : (2#64 * cap * 8#64).toNat / 8 = 2 * cap.toNat := by bv_omega
                  rw [getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ hc,
                      getElem_eq_getD0 ws _ hc2]
            · rcases hinv with ⟨rfl, hi1, hile, heval⟩
              sym =>
                fsteps
                · tactic => bv_omega
                · tactic =>
                    rename_i hiLt hm0Eq
                    have hi1' : (i + 1).toNat = i.toNat + 1 := by bv_omega
                    have h0 : (i * 8#64).toNat / 8 = i.toNat := by bv_omega
                    have h1N : (cap.toNat + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                        cap.toNat + i.toNat := by omega
                    have h2N : (2 % 2 ^ 64 * cap.toNat + i.toNat) % 2 ^ 64 *
                        (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * cap.toNat + i.toNat := by omega
                    refine ⟨rfl, by omega, by omega, fun env => ?_⟩
                    rw [hi1', termsSlice_snoc, evalPoly_snoc, heval env]
                    simp only [Nat.zero_add, evalTerm, termAt]
                    have hm0' : ws.getD (cap.toNat + i.toNat) 0#64 = km0 := by
                      rw [← getElem_eq_getD0 ws (by omega) h1N]; exact hm0Eq
                    have hm1' : ws.getD (2 * cap.toNat + i.toNat) 0#64 = km1 := by
                      rw [← getElem_eq_getD0 ws (by omega) h2N]; exact hc
                    rw [hm0', hm1', evalTerm_add_same_monom hwLe64 env, ← getElem_eq_getD0 ws _ h0]
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => bv_omega
                · tactic =>
                    have hi1' : (i + 1).toNat = i.toNat + 1 := by bv_omega
                    have h0 : (i * 8#64).toNat / 8 = i.toNat := by bv_omega
                    have h1 : ((cap + i) * 8#64).toNat / 8 = cap.toNat + i.toNat := by bv_omega
                    have h2 : ((2#64 * cap + i) * 8#64).toNat / 8 = 2 * cap.toNat + i.toNat := by
                      bv_omega
                    have hsum0 : BitVec.setWidth w sum = 0#w :=
                      (truncate_eq_zero_iff_and_mask hvw sum).mpr (hmask ▸ hc)
                    refine ⟨rfl, by omega, by omega, fun env => ?_⟩
                    rw [hi1', termsSlice_snoc, evalPoly_snoc, heval env, hsum0,
                        BitVec.zero_mul, BitVec.zero_add]
                    simp only [Nat.zero_add, evalTerm, termAt, BitVec.truncate]
                    rw [getElem_eq_getD0 ws _ h0, getElem_eq_getD0 ws _ h1,
                        getElem_eq_getD0 ws _ h2]
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => bv_omega
                · tactic =>
                    have hi1' : (i + 1).toNat = i.toNat + 1 := by bv_omega
                    have h0 : (i * 8#64).toNat / 8 = i.toNat := by bv_omega
                    have h1 : ((cap + i) * 8#64).toNat / 8 = cap.toNat + i.toNat := by bv_omega
                    have h2 : ((2#64 * cap + i) * 8#64).toNat / 8 = 2 * cap.toNat + i.toNat := by
                      bv_omega
                    have hsum0 : BitVec.setWidth w sum = 0#w :=
                      (truncate_eq_zero_iff_and_mask hvw sum).mpr (hmask ▸ hc)
                    refine ⟨rfl, by omega, by omega, fun env => ?_⟩
                    rw [hi1', termsSlice_snoc, evalPoly_snoc, heval env, hsum0,
                        BitVec.zero_mul, BitVec.zero_add]
                    simp only [Nat.zero_add, evalTerm, termAt, BitVec.truncate]
                    rw [getElem_eq_getD0 ws _ h0, getElem_eq_getD0 ws _ h1,
                        getElem_eq_getD0 ws _ h2]
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => exact Or.inr rfl
                · tactic =>
                    intro _ env
                    have hiEq : i.toNat = n.toNat := by bv_omega
                    have hsum0 : BitVec.setWidth w sum = 0#w :=
                      (truncate_eq_zero_iff_and_mask hvw sum).mpr (hmask ▸ hc)
                    rw [← hiEq, heval env, hsum0, BitVec.zero_mul]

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
        have hposLt' : pos.toNat < bs.length := by bv_omega
        have hidxN : pos.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = pos.toNat := by omega
        have hidxB : (pos * 8#64).toNat / 8 = pos.toNat := by bv_omega
        have hgetN : bs[pos.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) =
            bs.getD pos.toNat 0#64 := getElem_eq_getD0 bs _ hidxN
        have hgetB : bs[(pos * 8#64).toNat / 8]'(by omega) =
            bs.getD pos.toNat 0#64 := getElem_eq_getD0 bs _ hidxB
        have hntLe' : (bs.getD pos.toNat 0#64).toNat ≤ 0x10000000 := by
          rw [← hgetN]; bv_omega
        have h3Le' : 3 * (bs.getD pos.toNat 0#64).toNat ≤ bs.length - pos.toNat - 1 := by
          rw [← hgetN]; bv_omega
        have hend : (pos + 1 + 3 * bs[(pos * 8#64).toNat / 8]'(by omega)).toNat =
            pos.toNat + 1 + 3 * (bs.getD pos.toNat 0#64).toNat := by
          rw [hgetB]; bv_omega
        refine ⟨hposLt', by rw [hend]; omega, by rw [hend]; omega,
          decodeTermsAt bs (pos.toNat + 1) (bs.getD pos.toNat 0#64).toNat, ?_⟩
        unfold parsePolyAt
        simp only [hposLt', hntLe', h3Le', and_self, ↓reduceIte, hend]

/-- `bvpoly_mul_row` satisfies `mulRowSpec`. -/
public theorem bvpoly_mul_row_wp (Γ : Env) :
    ∀ xs m Q X, mulRowSpec xs m Q X → Func.wp Γ bvpoly_mul_row_body xs m Q X := by
  rintro ⟨t1, p2, work, cap, out0, sign, ⟨⟩⟩ mem Q X
    ⟨ts1, ws2, ws, pt2, R, hm, hts1l, hp2, hlt2, h3cap, houtCap, hcapLt, hQ⟩
  obtain ⟨h2pos, h2nt, h23, hpt2Eq, h2len⟩ := parsePolyAt_elim hp2
  have hws2Len : ws2.length = 1 + 3 * ws2[0].toNat := by
    rw [h2len, getD0_eq_getElem _ _ h2pos]
  have h08_2 : (ws2[0 / 8]'(by omega)).toNat = ws2[0].toNat := rfl
  have hn2Eq : ws2[0].toNat = pt2.length := by
    rw [hpt2Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h2pos]
  unfold Func.wp bvpoly_mul_row_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · ftactic =>
        have hmAValid : monomValid (ts1.getD 1 0#64) (ts1.getD 2 0#64) := by
          apply monomValid_of_or_and_eq_zero
          rw [← getElem_eq_getD0 ts1 (by omega) rfl, ← getElem_eq_getD0 ts1 (by omega) rfl]
          exact hc
        have hts0 : ts1[0 / 8]'(by omega) = ts1.getD 0 0#64 := getElem_eq_getD0 ts1 _ rfl
        have hts1 : ts1[8 / 8]'(by omega) = ts1.getD 1 0#64 := getElem_eq_getD0 ts1 _ rfl
        have hts2 : ts1[16 / 8]'(by omega) = ts1.getD 2 0#64 := getElem_eq_getD0 ts1 _ rfl
        refine wp_loop_inv (ts := [i64, i64])
          (fun (out, j, ()) ml => ∃ ws' : List (BitVec 64),
            ws'.length = ws.length ∧
            j.toNat ≤ ws2[0].toNat ∧
            out.toNat = out0.toNat + j.toNat ∧
            (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
              evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
                evalPoly env (termsSlice ws cap.toNat 0 out0.toNat) +
                sign.truncate w *
                  (evalTerm env ⟨ts1.getD 0 0#64, ts1.getD 1 0#64, ts1.getD 2 0#64⟩ *
                    evalPoly env (pt2.take j.toNat))) ∧
            (array (t := i64) t1 ts1 ⋆ array (t := i64) p2 ws2 ⋆
              array (t := i64) work ws' ⋆ R) ml)
          (fun (_, j, ()) _ => ws2[0].toNat - j.toNat)
          (fun J hJ => ?_) (fun J (out, j, ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨ws, rfl, Nat.zero_le _, by simp, fun w _ env => ?_, hm⟩
              simp [evalPoly]
        · rcases hinv with ⟨ws', hws'l, hjLe, houtEq, heval, hml⟩
          sym =>
            fsteps_nogrp
            · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws' ml hws'l hml (fun h => absurd rfl h)
            · tactic =>
                rename_i hjLt
                have : j.toNat < ws2[0].toNat := by omega
                bv_omega
            · tactic =>
                rename_i hjLt _ pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
                have hjLt2 : j.toNat < ws2[0].toNat := by omega
                have hjLtPt2 : j.toNat < pt2.length := by omega
                have houtLt : out.toNat < cap.toNat := by omega
                have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                have hout1 : (out + 1).toNat = out.toNat + 1 := by bv_omega
                have ho0 : (out * 8#64).toNat / 8 = out.toNat := by bv_omega
                have hoC : ((cap + out) * 8#64).toNat / 8 = cap.toNat + out.toNat := by bv_omega
                have hoC2 : ((cap + cap + out) * 8#64).toNat / 8 =
                    2 * cap.toNat + out.toNat := by bv_omega
                have hc2Idx : ((1#64 + 3#64 * j) * 8#64).toNat / 8 = 1 + 3 * j.toNat := by bv_omega
                have hm0bIdx : ((2#64 + 3#64 * j) * 8#64).toNat / 8 = 2 + 3 * j.toNat := by bv_omega
                have hm1bIdx : ((3#64 + 3#64 * j) * 8#64).toNat / 8 = 3 + 3 * j.toNat := by bv_omega
                have hm0bIdxN : (2 + 3 % 2 ^ 64 * j.toNat) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 + 3 * j.toNat := by omega
                have hm1bIdxN : (3 + 3 % 2 ^ 64 * j.toNat) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8 = 3 + 3 * j.toNat := by omega
                have ht2Eq : pt2[j.toNat] =
                    ⟨ws2.getD (1 + 3 * j.toNat) 0#64, ws2.getD (2 + 3 * j.toNat) 0#64,
                     ws2.getD (3 + 3 * j.toNat) 0#64⟩ := by
                  have hd := decodeTermsAt_getElem ws2 (ws2.getD 0 0#64).toNat 1 j.toNat
                    (by rw [getD0_eq_getElem _ _ h2pos]; omega)
                  have hcast : pt2[j.toNat] =
                      (decodeTermsAt ws2 1 (ws2.getD 0 0#64).toNat)[j.toNat]'(by
                        rw [decodeTermsAt_length, getD0_eq_getElem _ _ h2pos]; omega) := by
                    cases hpt2Eq; rfl
                  rw [hcast, hd]
                  congr 1 <;> exact congrArg (fun k => ws2.getD k 0#64) (by omega)
                have hmBValid : monomValid (ws2.getD (2 + 3 * j.toNat) 0#64)
                    (ws2.getD (3 + 3 * j.toNat) 0#64) := by
                  apply monomValid_of_or_and_eq_zero
                  rw [← getElem_eq_getD0 ws2 (by omega) hm0bIdxN,
                      ← getElem_eq_getD0 ws2 (by omega) hm1bIdxN]
                  exact hc
                have hpk0 : pk0 = ((ws'.set out.toNat
                    (ts1.getD 0 0#64 * sign * ws2.getD (1 + 3 * j.toNat) 0#64)).set
                    (cap.toNat + out.toNat)
                    (ts1.getD 1 0#64 + ws2.getD (2 + 3 * j.toNat) 0#64)).set
                    (2 * cap.toNat + out.toNat)
                    (ts1.getD 2 0#64 + ws2.getD (3 + 3 * j.toNat) 0#64) := by
                  rw [hpkeq0, hpkeq1, hpkeq2]
                  refine list_set_congr (list_set_congr (list_set_congr rfl ho0 ?_) hoC ?_) hoC2 ?_
                  · rw [hts0, getElem_eq_getD0 ws2 _ hc2Idx]
                  · rw [hts1, getElem_eq_getD0 ws2 _ hm0bIdx]
                  · rw [hts2, getElem_eq_getD0 ws2 _ hm1bIdx]
                refine ⟨pk0, by simp [hpkeq0, hpkeq1, hpkeq2, hws'l], by omega, by omega,
                  fun w hw env => ?_, by framecalc⟩
                rw [hout1, hj1, hpk0]
                have hwsS := termsSlice_write_snoc ws' cap.toNat 0 out.toNat
                  (ts1.getD 0 0#64 * sign * ws2.getD (1 + 3 * j.toNat) 0#64)
                  (ts1.getD 1 0#64 + ws2.getD (2 + 3 * j.toNat) 0#64)
                  (ts1.getD 2 0#64 + ws2.getD (3 + 3 * j.toNat) 0#64)
                  (by omega) (by omega)
                simp only [Nat.zero_add] at hwsS
                rw [hwsS, evalPoly_snoc, heval w hw env,
                    evalPoly_take_snoc env pt2 j.toNat hjLtPt2,
                    BitVec.mul_add, BitVec.mul_add, BitVec.add_assoc]
                congr 1
                rw [ht2Eq]
                unfold evalTerm
                rw [truncate_mul hw, truncate_mul hw,
                    evalMonom_add _ _ _ _ hmAValid hmBValid env]
                simp only [BitVec.truncate]
                ac_rfl
            · tactic =>
                have hjEq : j.toNat = ws2[0].toNat := by omega
                refine hQ out ws' ml hws'l hml (fun _ => ⟨by omega, fun w hw env => ?_⟩)
                have h := heval w hw env
                rw [hjEq, hn2Eq, List.take_length] at h
                exact h

/-- `bvpoly_mul_acc` satisfies `mulAccSpec`. -/
public theorem bvpoly_mul_acc_wp (Γ : Env)
    (hMR : Γ.Has "bvpoly_mul_row" mulRowSpec) :
    ∀ xs m Q X, mulAccSpec xs m Q X → Func.wp Γ bvpoly_mul_acc_body xs m Q X := by
  rintro ⟨p1, p2, work, cap, accLen, sign, ⟨⟩⟩ mem Q X
    ⟨ws1, ws2, ws, pt1, pt2, R, hm, hp1, hp2, hlt1, hlt2, h3cap, haccCap, hcapLt, hQ⟩
  obtain ⟨h1pos, h1nt, h13, hpt1Eq, h1len⟩ := parsePolyAt_elim hp1
  obtain ⟨h2pos, h2nt, h23, hpt2Eq, h2len⟩ := parsePolyAt_elim hp2
  have hws1Len : ws1.length = 1 + 3 * ws1[0].toNat := by
    rw [h1len, getD0_eq_getElem _ _ h1pos]
  have hws2Len : ws2.length = 1 + 3 * ws2[0].toNat := by
    rw [h2len, getD0_eq_getElem _ _ h2pos]
  have h08_1 : (ws1[0 / 8]'(by omega)).toNat = ws1[0].toNat := rfl
  have h08_2 : (ws2[0 / 8]'(by omega)).toNat = ws2[0].toNat := rfl
  have hn1Eq : ws1[0].toNat = pt1.length := by
    rw [hpt1Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h1pos]
  have hn2Eq : ws2[0].toNat = pt2.length := by
    rw [hpt2Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h2pos]
  unfold Func.wp bvpoly_mul_acc_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn1z : pt1.length = 0 := by rw [← hn1Eq]; bv_omega
        have hnil : pt1 = [] := List.eq_nil_of_length_eq_zero hn1z
        refine hQ accLen ws mem rfl hm (fun _ => ⟨Nat.le_refl _, haccCap, fun w _ env => ?_⟩)
        simp [hnil, evalPoly]
    · tactic =>
        have hn2z : pt2.length = 0 := by rw [← hn2Eq]; bv_omega
        have hnil : pt2 = [] := List.eq_nil_of_length_eq_zero hn2z
        refine hQ accLen ws mem rfl hm (fun _ => ⟨Nat.le_refl _, haccCap, fun w _ env => ?_⟩)
        simp [hnil, evalPoly]
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · ftactic =>
        rename_i hn1Ne hn2Ne hn1Le hn2Le
        simp only [Nat.zero_div] at hn1Ne hn2Ne hn1Le hn2Le hc
        have hn1LeC : ws1[0].toNat ≤ cap.toNat := by bv_omega
        have hn2LeC : ws2[0].toNat ≤ cap.toNat := by bv_omega
        have hmulLt64 : ws1[0].toNat * ws2[0].toNat < 2 ^ 64 := by
          have : ws1[0].toNat * ws2[0].toNat ≤ (2 ^ 30) * (2 ^ 30) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        have hprodLeC : ws1[0].toNat * ws2[0].toNat ≤ cap.toNat - accLen.toNat := by
          rw [Nat.mod_eq_of_lt hmulLt64] at hc
          omega
        refine wp_loop_inv (ts := [i64, i64])
          (fun (out, i, ()) ml => ∃ ws' : List (BitVec 64),
            ws'.length = ws.length ∧
            i.toNat ≤ ws1[0].toNat ∧
            out.toNat = accLen.toNat + i.toNat * ws2[0].toNat ∧
            (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
              evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
                evalPoly env (termsSlice ws cap.toNat 0 accLen.toNat) +
                sign.truncate w * (evalPoly env (pt1.take i.toNat) * evalPoly env pt2)) ∧
            (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
              array (t := i64) work ws' ⋆ R) ml)
          (fun (_, i, ()) _ => ws1[0].toNat - i.toNat)
          (fun J hJ => ?_) (fun J (out, i, ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨ws, rfl, Nat.zero_le _, by simp, fun w _ env => ?_, hm⟩
              simp [evalPoly]
        · rcases hinv with ⟨ws', hws'l, hiLe, houtEq, hevalOut, hml⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt1 : i.toNat < ws1[0].toNat := by omega
                have hiLtPt1 : i.toNat < pt1.length := by omega
                have houtCap : out.toNat + pt2.length ≤ cap.toNat := by
                  have hmul : (i.toNat + 1) * ws2[0].toNat ≤ ws1[0].toNat * ws2[0].toNat :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hmul
                  omega
                have hsp1 := array64_split_slice p1 ws1 (1 + 3 * i.toNat) (4 + 3 * i.toNat)
                  (by omega) (by omega) (by omega)
                have haddrT1 : p1 + BitVec.ofNat 64 (8 * (1 + 3 * i.toNat)) =
                    p1 + (1#64 + 3#64 * i) * 8#64 := by
                  congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                rw [haddrT1] at hsp1
                have hml' : (array (t := i64) (p1 + (1#64 + 3#64 * i) * 8#64)
                      ((ws1.drop (1 + 3 * i.toNat)).take (4 + 3 * i.toNat - (1 + 3 * i.toNat))) ⋆
                    array (t := i64) p2 ws2 ⋆ array (t := i64) work ws' ⋆
                    (array (t := i64) p1 (ws1.take (1 + 3 * i.toNat)) ⋆
                     array (t := i64) (p1 + BitVec.ofNat 64 (8 * (4 + 3 * i.toNat)))
                       (ws1.drop (4 + 3 * i.toNat)) ⋆ R)) ml := by
                  rw [hsp1] at hml
                  framecalc using hml
                sym =>
                  fcall hMR using hml'
                  rename_i out' ws'' ml' hws''l hrowOk
                  fsteps
                  · tactic =>
                      have hmlBack : (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
                          array (t := i64) work ws'' ⋆ R) ml' := by
                        rw [hsp1]; framecalc
                      exact hQ 0xFFFFFFFFFFFFFFFF#64 ws'' ml' (hws''l.trans hws'l) hmlBack
                        (fun h => absurd rfl h)
                  · tactic => bv_omega
                  · tactic =>
                      obtain ⟨hout'Eq, hrowEval⟩ := hrowOk hc
                      have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                      have hmlBack : (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
                          array (t := i64) work ws'' ⋆ R) ml' := by
                        rw [hsp1]; framecalc
                      have hgetT : ∀ k < 3,
                          ((ws1.drop (1 + 3 * i.toNat)).take
                            (4 + 3 * i.toNat - (1 + 3 * i.toNat))).getD k 0#64 =
                          ws1.getD (1 + 3 * i.toNat + k) 0#64 := by
                        intro k hk
                        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                            List.getElem?_take_of_lt (by omega : k < _), List.getElem?_drop]
                      have ht1Eq : pt1[i.toNat] =
                          ⟨ws1.getD (1 + 3 * i.toNat) 0#64, ws1.getD (2 + 3 * i.toNat) 0#64,
                           ws1.getD (3 + 3 * i.toNat) 0#64⟩ := by
                        have hd := decodeTermsAt_getElem ws1 (ws1.getD 0 0#64).toNat 1 i.toNat
                          (by rw [getD0_eq_getElem _ _ h1pos]; omega)
                        have hcast : pt1[i.toNat] =
                            (decodeTermsAt ws1 1 (ws1.getD 0 0#64).toNat)[i.toNat]'(by
                              rw [decodeTermsAt_length, getD0_eq_getElem _ _ h1pos]; omega) := by
                          cases hpt1Eq; rfl
                        rw [hcast, hd]
                        congr 1 <;> exact congrArg (fun k => ws1.getD k 0#64) (by omega)
                      refine ⟨ws'', hws''l.trans hws'l, by omega, ?_, fun w hw env => ?_, hmlBack⟩
                      · rw [hi1, Nat.add_mul, Nat.one_mul]; omega
                      · rw [hi1, hrowEval w hw env, hevalOut w hw env,
                            evalPoly_take_snoc env pt1 i.toNat hiLtPt1,
                            hgetT 0 (by omega), hgetT 1 (by omega), hgetT 2 (by omega)]
                        have htm : (⟨ws1.getD (1 + 3 * i.toNat + 0) 0#64,
                            ws1.getD (1 + 3 * i.toNat + 1) 0#64,
                            ws1.getD (1 + 3 * i.toNat + 2) 0#64⟩ : BvTerm) = pt1[i.toNat] := by
                          rw [ht1Eq]
                          congr 1 <;> exact congrArg (fun k => ws1.getD k 0#64) (by omega)
                        rw [htm, BitVec.add_mul, BitVec.mul_add, BitVec.add_assoc]
            · tactic =>
                have hiEq : i.toNat = ws1[0].toNat := by
                  simp only [Nat.zero_div] at hc; omega
                rw [hiEq] at houtEq
                have houtCap : out.toNat ≤ cap.toNat := by omega
                have houtGe : accLen.toNat ≤ out.toNat := by omega
                refine hQ out ws' ml hws'l hml (fun _ => ⟨houtGe, houtCap, fun w hw env => ?_⟩)
                have h := hevalOut w hw env
                rw [hiEq, hn1Eq, List.take_length] at h
                exact h

/-! ## 4. WP Proofs for Header Helpers, `bvpoly_check_words`, `bvpoly_check_bytes`, & `ModuleOk` -/

/-- `bvpoly_width_mask` satisfies `widthMaskSpec`. -/
public theorem bvpoly_width_mask_wp (Γ : Env) :
    ∀ xs m Q X, widthMaskSpec xs m Q X → Func.wp Γ bvpoly_width_mask_body xs m Q X := by
  rintro ⟨width, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bvpoly_width_mask_body
  sym =>
    fsteps
    · tactic =>
        intro _
        have hw : width.toNat = 8 := by bv_omega
        rw [hw]; exact ⟨Or.inl rfl, rfl⟩
    · tactic =>
        intro _
        have hw : width.toNat = 16 := by bv_omega
        rw [hw]; exact ⟨Or.inr (Or.inl rfl), rfl⟩
    · tactic =>
        intro _
        have hw : width.toNat = 32 := by bv_omega
        rw [hw]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · tactic =>
        intro _
        have hw : width.toNat = 64 := by bv_omega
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
        have hm0 : mode.toNat = 0 := by bv_omega
        exact ⟨by omega, fun h => absurd h (by omega)⟩
    · tactic =>
        intro _
        have hm1 : mode.toNat = 1 := by bv_omega
        have hl0 : nLhs.toNat = 0 := by bv_omega
        have hr0 : nRhs.toNat = 0 := by bv_omega
        exact ⟨by omega, fun _ => ⟨hl0, hr0⟩⟩
    · tactic => intro h; exact absurd rfl h
    · tactic => intro h; exact absurd rfl h
    · tactic => intro h; exact absurd rfl h

/-- `bvpoly_init_acc` satisfies `initAccSpec`. -/
public theorem bvpoly_init_acc_wp (Γ : Env) :
    ∀ xs m Q X, initAccSpec xs m Q X → Func.wp Γ bvpoly_init_acc_body xs m Q X := by
  rintro ⟨work, cap, mode, ⟨⟩⟩ mem Q X ⟨ws, R, hm, h3, hcapPos, hcapLt, hQ⟩
  unfold Func.wp bvpoly_init_acc_body
  sym =>
    fsteps
    · tactic =>
        rename_i _ pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        have hC : (cap * 8#64).toNat / 8 = cap.toNat := by bv_omega
        have hC2 : ((cap + cap) * 8#64).toNat / 8 = 2 * cap.toNat := by bv_omega
        have hpk0 : pk0 = ((ws.set 0 1#64).set cap.toNat 0#64).set (2 * cap.toNat) 0#64 := by
          rw [hpkeq0, hpkeq1, hpkeq2, hC, hC2]
        refine hQ 1#64 pk0 _ (by simp [hpkeq0, hpkeq1, hpkeq2]) (by bv_omega)
          (fun w hw env => ?_) (by framecalc)
        have hm1' : mode.toNat = 1 := by bv_omega
        simp only [hm1', ↓reduceIte]
        have h1 : termsSlice pk0 cap.toNat 0 (1#64).toNat = [⟨1#64, 0#64, 0#64⟩] := by
          have hws := termsSlice_write_snoc ws cap.toNat 0 0 1#64 0#64 0#64 hcapPos h3
          simpa [termsSlice, hpk0] using hws
        rw [h1]
        simp only [evalPoly, BitVec.add_zero, evalTerm, truncate_one (validWidth_pos hw),
          evalMonom_zero, BitVec.mul_one]
    · tactic =>
        refine hQ 0#64 ws mem rfl (by bv_omega) (fun w _ env => ?_) hm
        have hmNe : mode.toNat ≠ 1 := by bv_omega
        simp only [hmNe, ↓reduceIte]
        rfl

private theorem parseProbWords_of_parts {ps : List (BitVec 64)} {w mode nLhs nRhs nHyps : Nat}
    {lhs rhs : List (List BvTerm × List BvTerm)} {hyps : List (List BvTerm)}
    {p1 p2 : Nat}
    (hlen : 6 ≤ ps.length)
    (hmag : ps.getD 0 0#64 = bvPolyMagic)
    (hw : (ps.getD 1 0#64).toNat = w) (hvw : ValidWidth w)
    (hmode : (ps.getD 2 0#64).toNat = mode) (hmodeLe : mode ≤ 1)
    (hnl : (ps.getD 3 0#64).toNat = nLhs)
    (hnr : (ps.getD 4 0#64).toNat = nRhs)
    (hnh : (ps.getD 5 0#64).toNat = nHyps)
    (hm1 : mode = 1 → nLhs = 0 ∧ nRhs = 0)
    (hlhs : parsePairsAt ps nLhs 6 = some (lhs, p1))
    (hrhs : parsePairsAt ps nRhs p1 = some (rhs, p2))
    (hhyps : parsePolysAt ps nHyps p2 = some (hyps, ps.length)) :
    parseProbWords ps = some ⟨w, mode, lhs, rhs, hyps⟩ := by
  have hwBool : (w == 8 || w == 16 || w == 32 || w == 64) = true := by
    rcases hvw with rfl | rfl | rfl | rfl <;> decide
  have hm1Bool : (mode == 1 && (nLhs != 0 || nRhs != 0)) = false := by
    by_cases h1 : mode = 1
    · obtain ⟨hl0, hr0⟩ := hm1 h1
      simp [h1, hl0, hr0]
    · simp [h1]
  unfold parseProbWords
  have hnotlt : ¬ ps.length < 6 := by omega
  have hnotgt : ¬ mode > 1 := by omega
  simp only [hnotlt, hmag, bne_self_eq_false, hw, hwBool, Bool.not_true, hmode, hnotgt,
    hnl, hnr, hnh, hm1Bool, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, hlhs, hrhs, hhyps, Option.bind_some, beq_self_eq_true]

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
            simp [evalSop]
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
                    (by omega) (by omega) hp2Le (by omega)
                  have haddr1 : prob + BitVec.ofNat 64 (8 * ppos.toNat) = prob + ppos * 8#64 := by
                    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                  have haddr2 : prob + BitVec.ofNat 64 (8 * p1End.toNat) = prob + p1End * 8#64 := by
                    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                  rw [haddr1, haddr2] at hsp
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
                  have hlenA : ((ps.drop ppos.toNat).take (p1End.toNat - ppos.toNat)).length =
                      p1End.toNat - ppos.toNat := by
                    rw [List.length_take, List.length_drop]; omega
                  have hlenB : ((ps.drop p1End.toNat).take (p2End.toNat - p1End.toNat)).length =
                      p2End.toNat - p1End.toNat := by
                    rw [List.length_take, List.length_drop]; omega
                  have hpaS := parsePolyAt_slice_len hpolyA
                  have hpbS := parsePolyAt_slice_len hpolyB
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec
                      apply hMA
                      dsimp only [vals, Arg.val]
                      refine ⟨_, _, _, polyA, polyB, _, hml', hpaS, hpbS, by omega, by omega,
                        by omega, haccCap, hcapLt, fun accL' wsL' ml' hwsL'l hmlOut haccOk => ?_⟩
                      sym =>
                        fsteps
                        · tactic =>
                            have hmlBack : (array (t := i64) prob ps ⋆ array (t := i64) work wsL' ⋆
                                array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)
                                ml' := by
                              rw [hsp]; framecalc using hmlOut
                            exact hzeroRet wsL' ml' (hwsL'l.trans hwsLl) hmlBack
                        · tactic => bv_omega
                        · tactic =>
                            obtain ⟨_, haccCap', haccEval⟩ := haccOk hc
                            have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                            have hmlBack : (array (t := i64) prob ps ⋆ array (t := i64) work wsL' ⋆
                                array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)
                                ml' := by
                              rw [hsp]; framecalc using hmlOut
                            refine ⟨wsL', done ++ [(polyA, polyB)], hwsL'l.trans hwsLl,
                              haccCap', by bv_omega, hp2Le, ?_, fun w hw env => ?_, hmlBack⟩
                            · rw [hj1]
                              exact parsePairsAt_add ps j.toNat 1 stPos.toNat hparse (by
                                simp [parsePairsAt, hpolyA, hpolyB])
                            · rw [haccEval w hw env, heval w hw env, evalSop_snoc,
                                  BitVec.mul_add, BitVec.add_assoc]
          · fsteps
            tactic =>
              have hjEq : j.toNat = count.toNat := by bv_omega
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
  have hnhGet : ps[40 / 8]'(by omega) = ps.getD 5 0#64 := getElem_eq_getD0 ps _ rfl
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
                  obtain ⟨hpposLt, hpLe, _, polyP, hpolyP⟩ := hpEnd hpNe
                  obtain ⟨hcposLt, hcLe, _, polyQ, hpolyQ⟩ := hcEnd hc
                  have hspP := array64_split_slice prob ps pposH.toNat pEnd.toNat
                    (by omega) hpLe (by omega)
                  have hspC := array64_split_slice cert cs cposH.toNat cEnd.toNat
                    (by omega) hcLe (by omega)
                  have haddrP : prob + BitVec.ofNat 64 (8 * pposH.toNat) = prob + pposH * 8#64 := by
                    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                  have haddrC : cert + BitVec.ofNat 64 (8 * cposH.toNat) = cert + cposH * 8#64 := by
                    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                  rw [haddrP] at hspP
                  rw [haddrC] at hspC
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
                  have hlenQ : ((cs.drop cposH.toNat).take (cEnd.toNat - cposH.toNat)).length =
                      cEnd.toNat - cposH.toNat := by
                    rw [List.length_take, List.length_drop]; omega
                  have hlenP : ((ps.drop pposH.toNat).take (pEnd.toNat - pposH.toNat)).length =
                      pEnd.toNat - pposH.toNat := by
                    rw [List.length_take, List.length_drop]; omega
                  have hpqS := parsePolyAt_slice_len hpolyQ
                  have hppS := parsePolyAt_slice_len hpolyP
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec
                      apply hMA
                      dsimp only [vals, Arg.val]
                      refine ⟨_, _, _, polyQ, polyP, _, hml', hpqS, hppS, by omega, by omega,
                        by omega, haccCap, hcapLt, fun accH' wsH' ml' hwsH'l hmlOut haccOk => ?_⟩
                      sym =>
                        fsteps
                        · tactic =>
                            have hmlBack : (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
                                array (t := i64) work wsH' ⋆
                                array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)
                                ml' := by
                              rw [hspP, hspC]; framecalc using hmlOut
                            exact hzeroRet wsH' ml' (hwsH'l.trans hwsHl) hmlBack
                        · tactic => rw [hnhGet] at hjLt; bv_omega
                        · tactic =>
                            obtain ⟨_, haccCap', haccEval⟩ := haccOk hc
                            have hj1 : (jH + 1).toNat = jH.toNat + 1 := by
                              rw [hnhGet] at hjLt; bv_omega
                            have hmlBack : (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
                                array (t := i64) work wsH' ⋆
                                array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R)
                                ml' := by
                              rw [hspP, hspC]; framecalc using hmlOut
                            refine ⟨wsH', done ++ [polyP], hwsH'l.trans hwsHl,
                              haccCap', by rw [hnhGet] at hjLt; omega, hpLe, hcLe, ?_,
                              fun w hw env hhz => ?_, hmlBack⟩
                            · rw [hj1]
                              exact parsePolysAt_add ps jH.toNat 1 stPos.toNat hparse (by
                                simp [parsePolysAt, hpolyP])
                            · have hhzPrev : HypsZero env done :=
                                fun h hh => hhz h (List.mem_append_left _ hh)
                              have hhzP : evalPoly env polyP = 0#w :=
                                hhz polyP (List.mem_append_right _ List.mem_cons_self)
                              rw [haccEval w hw env, heval w hw env hhzPrev, hhzP,
                                  BitVec.mul_zero, BitVec.mul_zero, BitVec.add_zero]
          · fsteps
            tactic =>
              have hjEq : jH.toNat = (ps.getD 5 0#64).toNat := by rw [hnhGet] at hc; bv_omega
              rw [hjEq] at hparse
              refine hQ 1#64 wsH accH pposH _ hwsHl (Or.inr rfl) (by framecalc) (fun _ =>
                ⟨haccCap, hpposLe, done, hparse, heval⟩)

/-- `bvpoly_check_words` satisfies `checkWordsSpec`. -/
public theorem bvpoly_check_words_wp (Γ : Env)
    (hWM : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hMO : Γ.Has "bvpoly_mode_ok" modeOkSpec)
    (hIA : Γ.Has "bvpoly_init_acc" initAccSpec)
    (hAP : Γ.Has "bvpoly_acc_pairs" accPairsSpec)
    (hAH : Γ.Has "bvpoly_acc_hyps" accHypsSpec)
    (hST : Γ.Has "bvpoly_sort" sortSpec)
    (hCZ : Γ.Has "bvpoly_check_zero" checkZeroSpec) :
    ∀ xs m Q X, checkWordsSpec xs m Q X → Func.wp Γ bvpoly_check_words_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, cap, ⟨⟩⟩ mem Q X
    ⟨ps, cs, ws, R, hm, hpw, hcw, hwl, hpsLt, hcsLt, hcapLt, hQ⟩
  unfold Func.wp bvpoly_check_words_body
  have hzeroRet : ∀ ws' ml', ws'.length = ws.length →
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
        array (t := i64) work ws' ⋆ R) ml' →
      Q (0#64, ()) ml' :=
    fun ws' ml' hl hm' => hQ 0#64 ws' ml' hl (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hstAddr : work + BitVec.ofNat 64 (8 * (6 * cap.toNat)) = work + 6#64 * cap * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  have hrejoin : ∀ (w6 : List (BitVec 64)) (a b : BitVec 64) (m' : Mem 64),
      w6.length = 6 * cap.toNat →
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆ array (t := i64) work w6 ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [a, b] ⋆ R) m' →
      ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
        (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
          array (t := i64) work ws' ⋆ R) m' := by
    intro w6 a b m' hw6 hm'
    refine ⟨w6 ++ [a, b], by simp [hw6, hwl], ?_⟩
    have hsp := array64_split work (w6 ++ [a, b]) (6 * cap.toNat) (by simp [hw6])
      (by simp [hw6]; omega)
    rw [hstAddr, List.take_left' hw6, List.drop_left' hw6] at hsp
    rw [hsp]
    framecalc using hm'
  sym =>
    fsteps_nogrp
    · tactic => exact hzeroRet ws mem rfl hm
    · tactic => exact hzeroRet ws mem rfl hm
    · tactic => exact hzeroRet ws mem rfl hm
    fcall hWM
    rename_i mask hmaskOk
    fsteps_nogrp
    · tactic => exact hzeroRet ws mem rfl hm
    fcall hMO
    rename_i rmode hmodeOk
    fsteps_nogrp
    · tactic => exact hzeroRet ws mem rfl hm
    fcall hIA
    rename_i acc0 ws0 ml0 hws0l hacc0Cap heval0
    fsteps_nogrp
    ftactic =>
      rename_i hpwGe hcapPos hcapSmall hmagEq hmaskNe _ pk1 hpk1eq hpk1l
        _ m0' pk0 hpk0eq hpk0l hmpk0
      simp only [Nat.zero_div] at hmagEq
      have hpsGe6 : 6 ≤ ps.length := by change ¬ pwords.toNat < 6 at hpwGe; omega
      have hcapPosN : 0 < cap.toNat := by bv_omega
      have ⟨hvw, hmaskEq⟩ :
          ValidWidth (ps.getD 1 0#64).toNat ∧ mask = widthMask (ps.getD 1 0#64).toNat := by
        have h := hmaskOk hmaskNe
        have h1 : ps[8 / 8]'(by omega) = ps.getD 1 0#64 := getElem_eq_getD0 ps _ rfl
        rwa [h1] at h
      let w := (ps.getD 1 0#64).toNat
      have hwLe64 : w ≤ 64 := validWidth_le64 hvw
      have hmagGet : ps.getD 0 0#64 = bvPolyMagic := by
        rw [getD0_eq_getElem _ _ (by omega)]; exact hmagEq
      have hmodeGet : ps[16 / 8]'(by omega) = ps.getD 2 0#64 := getElem_eq_getD0 ps _ rfl
      have hnlGet : ps[24 / 8]'(by omega) = ps.getD 3 0#64 := getElem_eq_getD0 ps _ rfl
      have hnrGet : ps[32 / 8]'(by omega) = ps.getD 4 0#64 := getElem_eq_getD0 ps _ rfl
      have ⟨hmodeLe1, hm1Ok⟩ :
          (ps.getD 2 0#64).toNat ≤ 1 ∧
          ((ps.getD 2 0#64).toNat = 1 →
            (ps.getD 3 0#64).toNat = 0 ∧ (ps.getD 4 0#64).toNat = 0) := by
        have h := hmodeOk hc
        rwa [hmodeGet, hnlGet, hnrGet] at h
      have hidx6 : (6#64 * cap * 8#64).toNat / 8 = 6 * cap.toNat := by bv_omega
      have hidx6_1 : ((6#64 * cap * 8#64).toNat + 8) / 8 = 6 * cap.toNat + 1 := by bv_omega
      have hpk0Eq : pk0 = (ws0.set (6 * cap.toNat) acc0).set (6 * cap.toNat + 1) 6#64 := by
        rw [hpk0eq, hpk1eq, hidx6, hidx6_1]
      have htkEq : pk0.take (6 * cap.toNat) = ws0.take (6 * cap.toNat) := by
        rw [hpk0Eq, List.take_set_of_le (by omega), List.take_set_of_le (Nat.le_refl _)]
      have hdropEq : pk0.drop (6 * cap.toNat) = [acc0, 6#64] := by
        have hdLen : (pk0.drop (6 * cap.toNat)).length = 2 := by
          rw [List.length_drop, hpk0l, hpk1l, hws0l, hwl]; omega
        apply List.ext_getElem (by simpa using hdLen)
        intro i hi1 _
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl
        · simp only [List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
          rw [← getD0_eq_getElem pk0 _ (by omega), hpk0Eq,
              getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ (by omega)]
        · simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [← getD0_eq_getElem pk0 _ (by omega), hpk0Eq,
              getD0_set_self _ _ _ (by simp; omega)]
      have hsp0 := array64_split work pk0 (6 * cap.toNat) (by omega) (by omega)
      rw [hstAddr, htkEq, hdropEq] at hsp0
      have hml0' : (array (t := i64) prob ps ⋆ array (t := i64) work (ws0.take (6 * cap.toNat)) ⋆
          array (t := i64) (work + 6#64 * cap * 8#64) [acc0, 6#64] ⋆
          (array (t := i64) cert cs ⋆ R)) m0' := by
        rw [hsp0] at hmpk0
        framecalc using hmpk0
      have htk0Len : (ws0.take (6 * cap.toNat)).length = 6 * cap.toNat := by
        rw [List.length_take]; omega
      sym =>
        fcall hAP using hml0'
        rename_i rL wsL accL posL mlL hwsLl hrL01 hLhsOk
        fsteps_nogrp
        · tactic =>
            obtain ⟨ws', hws'l, hmOut⟩ := hrejoin wsL accL posL mlL (hwsLl.trans htk0Len)
              (by framecalc using hm)
            exact hzeroRet ws' mlL hws'l hmOut
        fcall hAP
        rename_i rR wsR accR posR mlR hwsRl hrR01 hRhsOk
        fsteps_nogrp
        · tactic =>
            obtain ⟨ws', hws'l, hmOut⟩ := hrejoin wsR accR posR mlR
              (hwsRl.trans (hwsLl.trans htk0Len)) (by framecalc using hm)
            exact hzeroRet ws' mlR hws'l hmOut
        fcall hAH
        rename_i rH wsH accH posH mlH hwsHl hrH01 hHypOk
        fsteps_nogrp
        · tactic =>
            obtain ⟨ws', hws'l, hmOut⟩ := hrejoin wsH accH posH mlH
              (hwsHl.trans (hwsRl.trans (hwsLl.trans htk0Len))) (by framecalc using hm)
            exact hzeroRet ws' mlH hws'l hmOut
        · tactic =>
            obtain ⟨ws', hws'l, hmOut⟩ := hrejoin wsH accH posH mlH
              (hwsHl.trans (hwsRl.trans (hwsLl.trans htk0Len))) (by framecalc using hm)
            exact hzeroRet ws' mlH hws'l hmOut
        fcall hST
        rename_i wsS mlS hwsSl hpermS
        fsteps_nogrp
        fcall hCZ
        rename_i rZero hrZero01 hzeroOk
        fsteps
        tactic =>
          rename_i hrLNe _ hrRNe _ hrHNe
          have hrL1 : rL = 1#64 := hrL01.resolve_left hrLNe
          have hrR1 : rR = 1#64 := hrR01.resolve_left hrRNe
          have hrH1 : rH = 1#64 := hrH01.resolve_left hrHNe
          obtain ⟨haccLCap, hposLLe, lhsProds, hparseL, hevalL⟩ := hLhsOk hrL1
          obtain ⟨haccRCap, hposRLe, rhsProds, hparseR, hevalR⟩ := hRhsOk hrR1
          obtain ⟨haccHCap, hposHLe, hyps, hparseH, hevalH⟩ := hHypOk hrH1
          have hposEnd : posH.toNat = ps.length := by bv_omega
          rw [hnlGet, show (6#64).toNat = 6 from rfl] at hparseL
          rw [hnrGet] at hparseR
          rw [hposEnd] at hparseH
          obtain ⟨ws', hws'l, hmOut⟩ := hrejoin wsS accH posH mlS
            (hwsSl.trans (hwsHl.trans (hwsRl.trans (hwsLl.trans htk0Len))))
            (by framecalc using hm)
          refine hQ rZero ws' mlS hws'l hrZero01 hmOut (fun hr1 => ?_)
          let probParsed : BvPolyProb :=
            ⟨w, (ps.getD 2 0#64).toNat, lhsProds, rhsProds, hyps⟩
          refine ⟨probParsed, ?_, ?_⟩
          · exact parseProbWords_of_parts hpsGe6 hmagGet rfl hvw rfl hmodeLe1 rfl rfl rfl
              hm1Ok hparseL hparseR hparseH
          · refine ⟨hvw, by dsimp [probParsed]; omega, fun hm1 => ?_,
              termsSlice wsH cap.toNat 0 accH.toNat, fun env hhz => ?_,
              termsSlice wsS cap.toNat 0 accH.toNat, hpermS, hzeroOk hr1⟩
            · obtain ⟨hl0, hr0⟩ := hm1Ok hm1
              rw [hl0] at hparseL
              rw [hr0] at hparseR
              simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at hparseL hparseR
              exact ⟨hparseL.1.symm, hparseR.1.symm⟩
            · rw [hevalH w hwLe64 env hhz, hevalR w hwLe64 env, hevalL w hwLe64 env]
              have htkSlice : termsSlice (ws0.take (6 * cap.toNat)) cap.toNat 0 acc0.toNat =
                  termsSlice ws0 cap.toNat 0 acc0.toNat := by
                unfold termsSlice
                apply List.map_congr_left
                intro k hk
                rw [List.mem_range] at hk
                unfold termAt
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
                    List.getElem?_take_of_lt (by omega)]
              rw [htkSlice]
              have h0 := heval0 w hvw env
              rw [hmodeGet] at h0
              have h1t : BitVec.truncate w 1 = 1#w := truncate_one (validWidth_pos hvw)
              have hm1t : BitVec.truncate w 18446744073709551615 = -(1#w) :=
                truncate_neg_one hwLe64
              rw [h0, h1t, BitVec.one_mul, hm1t, BitVec.neg_mul, BitVec.one_mul,
                  BitVec.sub_eq_add_neg]
    tactic => bv_omega

private theorem toNat_mod8_of_and7 (x : BitVec 64) (h : x &&& 7 = 0) : x.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  change x.toNat &&& (2 ^ 3 - 1) = 0 at h1
  rwa [Nat.and_two_pow_sub_one_eq_mod] at h1

private theorem toNat_shr3 (x : BitVec 64) : (x >>> (3 : BitVec 64)).toNat = x.toNat / 8 := by
  change x.toNat >>> 3 = x.toNat / 8
  rw [Nat.shiftRight_eq_div_pow]

private theorem toNat_shr6 (x : BitVec 64) : (x >>> (6 : BitVec 64)).toNat = x.toNat / 64 := by
  change x.toNat >>> 6 = x.toNat / 64
  rw [Nat.shiftRight_eq_div_pow]

/-- `bvpoly_check_bytes` satisfies `checkBytesSpec`. -/
public theorem bvpoly_check_bytes_wp (Γ : Env)
    (hCW : Γ.Has "bvpoly_check_words" checkWordsSpec) :
    ∀ xs m Q X, checkBytesSpec xs m Q X → Func.wp Γ bvpoly_check_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hplLt, hclLt, hwlLt, hQ⟩
  unfold Func.wp bvpoly_check_bytes_body
  have hzero : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    · tactic => exact hzero
    · tactic => exact hzero
    · tactic => exact hzero
    · tactic => exact hzero
    · tactic => exact hzero
    · tactic => exact hzero
    · ftactic =>
        rename_i hpMod hcMod hpSmall hcSmall hwSmall
        have hpMod8 : pb.length % 8 = 0 := hpl ▸ toNat_mod8_of_and7 plen hpMod
        have hcMod8 : cb.length % 8 = 0 := hcl ▸ toNat_mod8_of_and7 clen hcMod
        have hpLt32 : pb.length < 2 ^ 32 := by bv_omega
        have hcLt32 : cb.length < 2 ^ 32 := by bv_omega
        have hwLt32 : wb.length < 2 ^ 32 := by bv_omega
        obtain ⟨ps, hpsLen, hpsBytes⟩ := exists_words64 (pb.length / 8) pb (by omega)
        obtain ⟨cs, hcsLen, hcsBytes⟩ := exists_words64 (cb.length / 8) cb (by omega)
        let capNat := wb.length / 64
        have hcapEq : (wlen >>> (6 : BitVec 64)).toNat = capNat := by
          rw [toNat_shr6, hwl]
        have hcapPos : 0 < capNat := by
          have hneNat : (wlen >>> (6 : BitVec 64)).toNat ≠ 0 :=
            fun h => hc (BitVec.eq_of_toNat_eq h)
          omega
        have h48Le : 48 * capNat + 16 ≤ wb.length := by omega
        obtain ⟨ws, hwsLen, hwsBytes⟩ :=
          exists_words64 (6 * capNat + 2) (wb.take (48 * capNat + 16))
            (by rw [List.length_take_of_le h48Le]; omega)
        have hwbSplit := bytes_split_prefix work wb (48 * capNat + 16) h48Le (by omega)
        have hmArr : (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
            array (t := i64) work ws ⋆
            (bytes (work + BitVec.ofNat 64 (48 * capNat + 16))
              (wb.drop (48 * capNat + 16)) ⋆ R)) mem := by
          rw [array64_eq_bytes prob ps (by omega), array64_eq_bytes cert cs (by omega),
              array64_eq_bytes work ws (by omega), hpsBytes, hcsBytes, hwsBytes]
          rw [hwbSplit] at hm
          framecalc using hm
        have hpw : (plen >>> (3 : BitVec 64)).toNat = ps.length := by
          rw [toNat_shr3, hpl, hpsLen]
        have hcw : (clen >>> (3 : BitVec 64)).toNat = cs.length := by
          rw [toNat_shr3, hcl, hcsLen]
        sym =>
          fcall hCW using hmArr
          rename_i r ws' ml' hws'l hr01 hvalid
          fsteps
          tactic =>
            let wb' := bytesOf (t := i64) ws' ++ wb.drop (48 * capNat + 16)
            have hwb'Len : wb'.length = wb.length := by
              simp only [wb', List.length_append, bytesOf64_length, List.length_drop, hws'l, hwsLen]
              omega
            have hmOut : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ R) ml' := by
              have hbw' := eq_append_At work (bytesOf (t := i64) ws') (wb.drop (48 * capNat + 16))
                (by rw [bytesOf64_length, List.length_drop, hws'l, hwsLen]; omega)
              have hlenPre : (bytesOf (t := i64) ws').length = 48 * capNat + 16 := by
                rw [bytesOf64_length, hws'l, hwsLen]; omega
              rw [hlenPre] at hbw'
              have hwb'Eq : bytes work wb' =
                  (array (t := i64) work ws' ⋆
                    bytes (work + BitVec.ofNat 64 (48 * capNat + 16))
                      (wb.drop (48 * capNat + 16))) := by
                rw [array64_eq_bytes work ws' (by omega)]
                exact hbw'
              rw [hwb'Eq, ← hpsBytes, ← array64_eq_bytes prob ps (by omega),
                  ← hcsBytes, ← array64_eq_bytes cert cs (by omega)]
              framecalc
            refine hQ r wb' ml' hwb'Len hr01 hmOut (fun hr1 => ?_)
            obtain ⟨p, hp, hv⟩ := hvalid hr1
            exact ⟨ps, p, hpsBytes, hp, hv⟩

/-- Contract environment binding all 16 functions of `bvpoly_module`. -/
@[expose] public def bvPolyEnv : Env
  | "bvpoly_copy_range",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => copyRangeSpec
  | "bvpoly_monom_le",
      [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => monomLeSpec
  | "bvpoly_merge_run",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergeRunSpec
  | "bvpoly_merge_pass",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergePassSpec
  | "bvpoly_sort",
      [.bits 64, .bits 64, .bits 64], [.bits 64] => sortSpec
  | "bvpoly_check_zero",
      [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkZeroSpec
  | "bvpoly_poly_end",
      [.bits 64, .bits 64, .bits 64], [.bits 64] => polyEndSpec
  | "bvpoly_mul_row",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mulRowSpec
  | "bvpoly_mul_acc",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mulAccSpec
  | "bvpoly_width_mask",
      [.bits 64], [.bits 64] => widthMaskSpec
  | "bvpoly_mode_ok",
      [.bits 64, .bits 64, .bits 64], [.bits 64] => modeOkSpec
  | "bvpoly_init_acc",
      [.bits 64, .bits 64, .bits 64], [.bits 64] => initAccSpec
  | "bvpoly_acc_pairs",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => accPairsSpec
  | "bvpoly_acc_hyps",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => accHypsSpec
  | "bvpoly_check_words",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkWordsSpec
  | "bvpoly_check_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem bvpoly_module_acyclic : bvpoly_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function of `bvpoly_module` is well formed and satisfies its contract (`<= std3`). -/
public theorem bvPolyModule_ok : ModuleOk bvPolyEnv bvpoly_module := by
  refine Module.moduleOk_of_checkAcyclic bvpoly_module_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [bvpoly_module, bvpoly_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact bvpoly_copy_range_wf
    · exact bvpoly_monom_le_wf
    · exact bvpoly_merge_run_wf
    · exact bvpoly_merge_pass_wf
    · exact bvpoly_sort_wf
    · exact bvpoly_check_zero_wf
    · exact bvpoly_poly_end_wf
    · exact bvpoly_mul_row_wf
    · exact bvpoly_mul_acc_wf
    · exact bvpoly_width_mask_wf
    · exact bvpoly_mode_ok_wf
    · exact bvpoly_init_acc_wf
    · exact bvpoly_acc_pairs_wf
    · exact bvpoly_acc_hyps_wf
    · exact bvpoly_check_words_wf
    · exact bvpoly_check_bytes_wf
  · simp only [bvpoly_module, bvpoly_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact bvpoly_copy_range_wp bvPolyEnv
    · exact bvpoly_monom_le_wp bvPolyEnv
    · exact bvpoly_merge_run_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bvpoly_merge_pass_wp bvPolyEnv (fun _ _ _ _ h => h)
    · exact bvpoly_sort_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bvpoly_check_zero_wp bvPolyEnv
    · exact bvpoly_poly_end_wp bvPolyEnv
    · exact bvpoly_mul_row_wp bvPolyEnv
    · exact bvpoly_mul_acc_wp bvPolyEnv (fun _ _ _ _ h => h)
    · exact bvpoly_width_mask_wp bvPolyEnv
    · exact bvpoly_mode_ok_wp bvPolyEnv
    · exact bvpoly_init_acc_wp bvPolyEnv
    · exact bvpoly_acc_pairs_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bvpoly_acc_hyps_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bvpoly_check_words_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    · exact bvpoly_check_bytes_wp bvPolyEnv (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.BvPoly
