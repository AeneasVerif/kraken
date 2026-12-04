module

public import PolyDenote.Spec

/-!
# `PolyDenote.Records`: record lists as the C0 normalizer sees them

In memory a polynomial is an array of 64-bit words, two per record. This file relates the three
views used in the proofs of the C0 normalizer:

* `List Rec`: the records, each a `(monomial word, coefficient word)` pair of `BitVec 64`;
* `flat`: the words as they lie in memory (`array64 p (flat T)`), and `recsW ws n`, the first
  `n` records of a word array;
* `toLC`: the linear combination a record list stands for (`PolyDenote.Spec`).

It also proves what one step of the normalizer does to the coefficients (`coeff_toLC_snoc`,
`coeff_toLC_set`, `coeff_toLC_filter`) and the two facts about `i64` arithmetic the C0 code
relies on (`toInt_add_of_check`, `toInt_signed`). Lean core only.
-/

set_option autoImplicit false

@[expose] public section

namespace PolyDenote

/-- A record: `(monomial word, coefficient word)`. -/
abbrev Rec := BitVec 64 × BitVec 64

/-- The words of a record list, as they lie in memory. -/
def flat : List Rec → List (BitVec 64)
  | [] => []
  | r :: t => r.1 :: r.2 :: flat t

/-- The linear combination of a record list. -/
def toLC (T : List Rec) : LC := T.map fun r => (r.1.toNat, r.2.toInt)

/-! ## 1. Words of a record list -/

theorem flat_length (T : List Rec) : (flat T).length = 2 * T.length := by
  induction T with
  | nil => rfl
  | cons r t ih => simp only [flat, List.length_cons, ih]; omega

theorem flat_append (T U : List Rec) : flat (T ++ U) = flat T ++ flat U := by
  induction T with
  | nil => rfl
  | cons r t ih => simp only [List.cons_append, flat, ih]

theorem flat_getD_even (T : List Rec) (j : Nat) :
    (flat T).getD (2 * j) 0#64 = (T.getD j (0, 0)).1 := by
  induction T generalizing j with
  | nil => simp [flat]
  | cons r t ih =>
    cases j with
    | zero => simp [flat]
    | succ j =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 from by omega]
      simp only [flat, List.getD_cons_succ, ih]

theorem flat_getD_odd (T : List Rec) (j : Nat) :
    (flat T).getD (2 * j + 1) 0#64 = (T.getD j (0, 0)).2 := by
  induction T generalizing j with
  | nil => simp [flat]
  | cons r t ih =>
    cases j with
    | zero => simp [flat]
    | succ j =>
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 from by omega]
      simp only [flat, List.getD_cons_succ, ih]

theorem flat_set_odd (T : List Rec) (j : Nat) (v : BitVec 64) :
    (flat T).set (2 * j + 1) v = flat (T.set j ((T.getD j (0, 0)).1, v)) := by
  induction T generalizing j with
  | nil => simp [flat]
  | cons r t ih =>
    cases j with
    | zero => simp [flat]
    | succ j =>
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 from by omega]
      simp only [flat, List.set_cons_succ, ih, List.getD_cons_succ]

theorem getD_of_take {α : Type} {ws l : List α} {n : Nat} (h : ws.take n = l) {i : Nat}
    (hi : i < n) (d : α) : ws.getD i d = l.getD i d := by
  subst h
  simp [List.getD_eq_getElem?_getD, hi]

theorem take_set_set {α : Type} (ws : List α) (n : Nat) (a b : α) (h : n + 2 ≤ ws.length) :
    ((ws.set n a).set (n + 1) b).take (n + 2) = ws.take n ++ [a, b] := by
  induction n generalizing ws with
  | zero =>
    match ws, h with
    | x :: y :: rest, _ => simp
  | succ n ih =>
    match ws, h with
    | x :: rest, h =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append, List.cons.injEq,
        true_and]
      exact ih rest (by simpa using h)

/-- The records of a word list (a trailing odd word is dropped). -/
def unflat : List (BitVec 64) → List Rec
  | m :: k :: t => (m, k) :: unflat t
  | _ => []

/-- The first `n` records of the word array `ws`. -/
def recsW (ws : List (BitVec 64)) (n : Nat) : List Rec := unflat (ws.take (2 * n))

theorem unflat_flat (T : List Rec) : unflat (flat T) = T := by
  induction T with
  | nil => rfl
  | cons r t ih => simp only [flat, unflat, ih]

theorem exists_flat (l : List (BitVec 64)) (n : Nat) (h : l.length = 2 * n) :
    ∃ T : List Rec, T.length = n ∧ flat T = l := by
  induction n generalizing l with
  | zero => exact ⟨[], rfl, (List.eq_nil_of_length_eq_zero h).symm⟩
  | succ n ih =>
    match l, h with
    | m :: k :: t, h =>
      obtain ⟨T, hT, rfl⟩ := ih t (by simp only [List.length_cons] at h; omega)
      exact ⟨(m, k) :: T, by simp [hT], rfl⟩

theorem recsW_of_take {ws : List (BitVec 64)} {n : Nat} {T : List Rec}
    (h : ws.take (2 * n) = flat T) : recsW ws n = T := by
  rw [recsW, h, unflat_flat]

theorem recsW_flat (A : List Rec) (n : Nat) (h : A.length = n) : recsW (flat A) n = A :=
  recsW_of_take (List.take_of_length_le (by rw [flat_length]; omega))

/-! ## 2. Coefficients after one step of the normalizer -/

theorem coeff_toLC_snoc (T : List Rec) (r : Rec) (q : Nat) :
    (toLC (T ++ [r])).coeff q = (toLC T).coeff q + if r.1.toNat = q then r.2.toInt else 0 := by
  simp only [toLC, List.map_append, List.map_cons, List.map_nil, LC.coeff_append, LC.coeff]
  omega

theorem coeff_toLC_set (T : List Rec) (j : Nat) (hj : j < T.length) (v : BitVec 64) (q : Nat) :
    (toLC (T.set j ((T.getD j (0, 0)).1, v))).coeff q =
      (toLC T).coeff q +
        if (T.getD j (0, 0)).1.toNat = q then v.toInt - (T.getD j (0, 0)).2.toInt else 0 := by
  induction T generalizing j with
  | nil => simp at hj
  | cons r t ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, List.getD_cons_zero, toLC, List.map_cons, LC.coeff]
      split <;> omega
    | succ j =>
      have := ih j (by simpa using hj)
      simp only [toLC, List.set_cons_succ, List.getD_cons_succ, List.map_cons, LC.coeff] at this ⊢
      omega

theorem coeff_toLC_take_succ (A : List Rec) (i : Nat) (hi : i < A.length) (q : Nat) :
    (toLC (A.take (i + 1))).coeff q =
      (toLC (A.take i)).coeff q +
        if (A.getD i (0, 0)).1.toNat = q then (A.getD i (0, 0)).2.toInt else 0 := by
  have h : A.take (i + 1) = A.take i ++ [A.getD i (0, 0)] := by
    rw [List.take_add_one, List.getD_eq_getElem?_getD]
    simp [List.getElem?_eq_getElem hi]
  rw [h, coeff_toLC_snoc]

/-- Dropping the records with coefficient `0` changes no coefficient. -/
theorem coeff_toLC_filter (T : List Rec) (q : Nat) :
    (toLC (T.filter fun r => r.2 != 0#64)).coeff q = (toLC T).coeff q := by
  induction T with
  | nil => rfl
  | cons r t ih =>
    by_cases hr : r.2 = 0#64
    · have hf : (r :: t).filter (fun r => r.2 != 0#64) = t.filter fun r => r.2 != 0#64 := by
        simp [hr]
      have h0 : r.2.toInt = 0 := by rw [hr]; rfl
      rw [hf, ih]
      simp only [toLC, List.map_cons, LC.coeff, h0]
      split <;> omega
    · have hf : (r :: t).filter (fun r => r.2 != 0#64) = r :: t.filter fun r => r.2 != 0#64 := by
        simp [hr]
      rw [hf]
      simp only [toLC, List.map_cons, LC.coeff] at ih ⊢
      rw [ih]

/-! ## 3. `i64` arithmetic of the C0 code -/

/-- The sign selected by the C0 flag `neg` (`0` adds, anything else subtracts). -/
def sgn (neg : BitVec 64) : Int := if neg = 0 then 1 else -1

/-- The C0 overflow test `(((a ^ s) & (k ^ s)) >> 63) == 0` for `s = a + k` rules out signed
overflow. -/
theorem toInt_add_of_check (a k : BitVec 64)
    (h : ((a ^^^ (a + k)) &&& (k ^^^ (a + k))).msb = false) :
    (a + k).toInt = a.toInt + k.toInt := by
  apply BitVec.toInt_add_of_not_saddOverflow
  rw [BitVec.saddOverflow_eq]
  rw [BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor] at h
  cases ha : a.msb <;> cases hk : k.msb <;> cases hs : (a + k).msb <;> simp_all

/-- The C0 conditional negation `(k ^ mask) - mask` with `mask = 0 - neg`, `neg ∈ {0, 1}`,
guarded by `(k & mask) != INT64_MIN`. -/
theorem toInt_signed (k neg : BitVec 64) (hneg : neg = 0 ∨ neg = 1)
    (h : k &&& (0 - neg) ≠ 9223372036854775808#64) :
    ((k ^^^ (0 - neg)) - (0 - neg)).toInt = sgn neg * k.toInt := by
  rcases hneg with rfl | rfl
  · simp [sgn]
  · have hm : (0 : BitVec 64) - 1 = BitVec.allOnes 64 := by decide
    rw [hm] at h ⊢
    have hk : k ≠ BitVec.intMin 64 := by
      intro hk; apply h; rw [hk]; decide
    have hneg : (k ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = -k := by
      rw [BitVec.xor_allOnes, BitVec.neg_eq_not_add]
      have : (BitVec.allOnes 64 : BitVec 64) = -1 := by decide
      rw [this, BitVec.sub_neg]
      rfl
    rw [hneg, BitVec.toInt_neg_of_ne_intMin hk]
    simp [sgn]

/-- The C0 test `x >> 63 == 0` says the sign bit of `x` is clear. -/
theorem msb_false_of_shr63 (x : BitVec 64) (h : x >>> (63 : BitVec 64) = 0) : x.msb = false := by
  rw [BitVec.ushiftRight_eq'] at h
  have h2 : (x >>> (63 : BitVec 64).toNat).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_ushiftRight, show (63 : BitVec 64).toNat = 63 from rfl,
    Nat.shiftRight_eq_div_pow] at h2
  rw [BitVec.msb_eq_false_iff_two_mul_lt]
  omega

/-- The C0 test `(x & 15) == 0` says `x` is a multiple of 16. -/
theorem toNat_mod16_of_and15 (x : BitVec 64) (h : x &&& 15 = 0) : x.toNat % 16 = 0 := by
  have h2 : (x &&& 15).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and, show (15 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h2
  exact h2

/-- The C0 expression `x >> 4` is `x / 16`. -/
theorem toNat_shr4 (x : BitVec 64) : (x >>> (4 : BitVec 64)).toNat = x.toNat / 16 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.shiftRight_eq_div_pow]

/-- The C0 test `(x & 31) == 0` says `x` is a multiple of 32. -/
theorem toNat_mod32_of_and31 (x : BitVec 64) (h : x &&& 31 = 0) : x.toNat % 32 = 0 := by
  have h2 : (x &&& 31).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and, show (31 : BitVec 64).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h2
  exact h2

/-- The C0 expression `x >> 5` is `x / 32`. -/
theorem toNat_shr5 (x : BitVec 64) : (x >>> (5 : BitVec 64)).toNat = x.toNat / 32 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (5 : BitVec 64).toNat = 5 from rfl,
    Nat.shiftRight_eq_div_pow]

/-! ## 4. One step of `poly_accum`, on the table words -/

/-- The coefficient `poly_accum` adds for the input coefficient `k0`: `k0` or `-k0`. -/
abbrev signedK (k0 neg : BitVec 64) : BitVec 64 := (k0 ^^^ (0 - neg)) - (0 - neg)

/-- `poly_accum` found record `j` with the monomial of input record `i` and added to it. -/
theorem accum_step_set {A T T' : List Rec} {ws' : List (BitVec 64)} {neg : BitVec 64}
    {i j m' : Nat} (hneg : neg = 0 ∨ neg = 1) (hi : i < A.length) (hj : j < m')
    (hTl : T'.length = m') (htake : ws'.take (2 * m') = flat T')
    (hco : ∀ q, (toLC T').coeff q = (toLC T).coeff q + sgn neg * (toLC (A.take i)).coeff q)
    (hmon : ws'.getD (2 * j) 0#64 = (A.getD i (0, 0)).1)
    (hmin : (A.getD i (0, 0)).2 &&& (0 - neg) ≠ 9223372036854775808#64)
    (hov : ((ws'.getD (2 * j + 1) 0#64 ^^^
        (ws'.getD (2 * j + 1) 0#64 + signedK (A.getD i (0, 0)).2 neg)) &&&
      (signedK (A.getD i (0, 0)).2 neg ^^^
        (ws'.getD (2 * j + 1) 0#64 + signedK (A.getD i (0, 0)).2 neg))).msb = false) :
    ∃ T'' : List Rec, T''.length = m' ∧
      (ws'.set (2 * j + 1) (ws'.getD (2 * j + 1) 0#64 + signedK (A.getD i (0, 0)).2 neg)).take
        (2 * m') = flat T'' ∧
      ∀ q, (toLC T'').coeff q =
        (toLC T).coeff q + sgn neg * (toLC (A.take (i + 1))).coeff q := by
  have ha : ws'.getD (2 * j + 1) 0#64 = (T'.getD j (0, 0)).2 := by
    rw [getD_of_take htake (by omega), flat_getD_odd]
  have hm : (T'.getD j (0, 0)).1 = (A.getD i (0, 0)).1 := by
    rw [← hmon, getD_of_take htake (by omega), flat_getD_even]
  rw [ha] at hov ⊢
  refine ⟨T'.set j ((T'.getD j (0, 0)).1, (T'.getD j (0, 0)).2 + signedK (A.getD i (0, 0)).2 neg),
    by rw [List.length_set, hTl], ?_, fun q => ?_⟩
  · rw [List.take_set, htake, flat_set_odd]
  · rw [coeff_toLC_set T' j (by omega), coeff_toLC_take_succ A i hi, hco q, hm,
      toInt_add_of_check _ _ hov, toInt_signed _ _ hneg hmin, Int.mul_add]
    split
    · omega
    · simp

/-- `poly_accum` appended input record `i` to the table. -/
theorem accum_step_push {A T T' : List Rec} {ws' : List (BitVec 64)} {neg : BitVec 64}
    {i m' : Nat} (hneg : neg = 0 ∨ neg = 1) (hi : i < A.length)
    (hTl : T'.length = m') (htake : ws'.take (2 * m') = flat T')
    (hco : ∀ q, (toLC T').coeff q = (toLC T).coeff q + sgn neg * (toLC (A.take i)).coeff q)
    (hmin : (A.getD i (0, 0)).2 &&& (0 - neg) ≠ 9223372036854775808#64)
    (hcap : 2 * m' + 2 ≤ ws'.length) :
    ∃ T'' : List Rec, T''.length = m' + 1 ∧
      ((ws'.set (2 * m') (A.getD i (0, 0)).1).set (2 * m' + 1)
        (signedK (A.getD i (0, 0)).2 neg)).take (2 * (m' + 1)) = flat T'' ∧
      ∀ q, (toLC T'').coeff q =
        (toLC T).coeff q + sgn neg * (toLC (A.take (i + 1))).coeff q := by
  refine ⟨T' ++ [((A.getD i (0, 0)).1, signedK (A.getD i (0, 0)).2 neg)],
    by simp [hTl], ?_, fun q => ?_⟩
  · rw [show 2 * (m' + 1) = 2 * m' + 2 from by omega, take_set_set _ _ _ _ hcap, htake,
      flat_append]
    rfl
  · rw [coeff_toLC_snoc, coeff_toLC_take_succ A i hi, hco q, toInt_signed _ _ hneg hmin,
      Int.mul_add]
    split
    · omega
    · simp

/-! ## 5. One step of `poly_compact`, on the table and output words -/

/-- `poly_compact` skipped record `j` of the table, whose coefficient is `0`. -/
theorem compact_step_skip {T O : List Rec} {ws : List (BitVec 64)} {j m : Nat} (hj : j < m)
    (hTl : T.length = m) (htake : ws.take (2 * m) = flat T)
    (hz : ws.getD (2 * j + 1) 0#64 = 0#64)
    (hco : ∀ q, (toLC O).coeff q = (toLC (T.take j)).coeff q) (q : Nat) :
    (toLC O).coeff q = (toLC (T.take (j + 1))).coeff q := by
  have hk : (T.getD j (0, 0)).2 = 0#64 := by
    rw [← hz, getD_of_take htake (by omega), flat_getD_odd]
  rw [coeff_toLC_take_succ T j (by omega), hco q, hk]
  simp

/-- `poly_compact` copied record `j` of the table to output record `w`. -/
theorem compact_step_copy {T O : List Rec} {ws os' : List (BitVec 64)} {j w m : Nat}
    (hj : j < m) (hTl : T.length = m) (htake : ws.take (2 * m) = flat T)
    (hOl : O.length = w) (hotake : os'.take (2 * w) = flat O)
    (hco : ∀ q, (toLC O).coeff q = (toLC (T.take j)).coeff q)
    (hcap : 2 * w + 2 ≤ os'.length) :
    ∃ O' : List Rec, O'.length = w + 1 ∧
      ((os'.set (2 * w) (ws.getD (2 * j) 0#64)).set (2 * w + 1)
        (ws.getD (2 * j + 1) 0#64)).take (2 * (w + 1)) = flat O' ∧
      ∀ q, (toLC O').coeff q = (toLC (T.take (j + 1))).coeff q := by
  have h1 : ws.getD (2 * j) 0#64 = (T.getD j (0, 0)).1 := by
    rw [getD_of_take htake (by omega), flat_getD_even]
  have h2 : ws.getD (2 * j + 1) 0#64 = (T.getD j (0, 0)).2 := by
    rw [getD_of_take htake (by omega), flat_getD_odd]
  refine ⟨O ++ [T.getD j (0, 0)], by simp [hOl], ?_, fun q => ?_⟩
  · rw [show 2 * (w + 1) = 2 * w + 2 from by omega, take_set_set _ _ _ _ hcap, hotake,
      flat_append, h1, h2]
    rfl
  · rw [coeff_toLC_snoc, coeff_toLC_take_succ T j (by omega), hco q]

/-! ## 6. From memory words to the kernel's `Nat` -/

/-- The little-endian value of a word array: the `Nat` the kernel sees for its bytes. -/
def streamOf : List (BitVec 64) → Nat
  | [] => 0
  | w :: t => w.toNat + 18446744073709551616 * streamOf t

theorem coefK_toNat (k : BitVec 64) : coefK k.toNat = k.toInt := by
  have hlt := k.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  unfold coefK
  cases h : Nat.blt k.toNat 9223372036854775808
  · have h1 : ¬ k.toNat < 9223372036854775808 := fun hlt => by
      have h2 : Nat.blt k.toNat 9223372036854775808 = true := by rw [Nat.blt_eq]; exact hlt
      rw [h] at h2; cases h2
    show Int.negSucc (18446744073709551615 - k.toNat) = _
    rw [ite_eq_right (by omega), Int.negSucc_eq]
    omega
  · have h1 : k.toNat < 9223372036854775808 := by rw [← Nat.blt_eq]; exact h
    show Int.ofNat k.toNat = _
    rw [ite_eq_left (by omega)]
    rfl

/-- The records the kernel reads from the `Nat` of a word array are the array's records. -/
theorem lcOf_streamOf (ws : List (BitVec 64)) (n : Nat) (h : 2 * n ≤ ws.length) :
    lcOf n (streamOf ws) = toLC (recsW ws n) := by
  induction n generalizing ws with
  | zero => rfl
  | succ n ih =>
    match ws, h with
    | m :: k :: t, h =>
      have hm := m.isLt
      have hk := k.isLt
      have hhead : headRec (streamOf (m :: k :: t)) =
          m.toNat + 18446744073709551616 * k.toNat := by
        show Nat.land _ (2 ^ 128 - 1) = _
        rw [show ∀ x, Nat.land x (2 ^ 128 - 1) = x % 2 ^ 128 from
          fun x => Nat.and_two_pow_sub_one_eq_mod x 128]
        simp only [streamOf]
        omega
      have htail : tailRecs (streamOf (m :: k :: t)) = streamOf t := by
        show Nat.shiftRight _ 128 = _
        rw [show ∀ x, Nat.shiftRight x 128 = x / 2 ^ 128 from
          fun x => Nat.shiftRight_eq_div_pow x 128]
        simp only [streamOf]
        omega
      have hmon : recMonWord (m.toNat + 18446744073709551616 * k.toNat) = m.toNat := by
        show Nat.land _ (2 ^ 64 - 1) = _
        rw [show ∀ x, Nat.land x (2 ^ 64 - 1) = x % 2 ^ 64 from
          fun x => Nat.and_two_pow_sub_one_eq_mod x 64]
        omega
      have hcoef : recCoefWord (m.toNat + 18446744073709551616 * k.toNat) = k.toNat := by
        show Nat.shiftRight _ 64 = _
        rw [show ∀ x, Nat.shiftRight x 64 = x / 2 ^ 64 from
          fun x => Nat.shiftRight_eq_div_pow x 64]
        omega
      have hrec : recsW (m :: k :: t) (n + 1) = (m, k) :: recsW t n := by
        simp [recsW, show 2 * (n + 1) = 2 * n + 1 + 1 from by omega, unflat]
      rw [hrec]
      show (_, _) :: lcOf n _ = _
      rw [hhead, htail, hmon, hcoef, coefK_toNat,
        ih t (by simp only [List.length_cons] at h; omega)]
      rfl

/-- Reading `n` records only looks at the low `128 * n` bits of the stream. -/
theorem lcOf_mod (n N k : Nat) (h : 128 * n ≤ k) : lcOf n (N % 2 ^ k) = lcOf n N := by
  induction n generalizing N k with
  | zero => rfl
  | succ n ih =>
    have e : 128 + (k - 128) = k := by omega
    have hk : 2 ^ k = 2 ^ 128 * 2 ^ (k - 128) := by rw [← Nat.pow_add, e]
    have land_eq : ∀ x, Nat.land x (2 ^ 128 - 1) = x % 2 ^ 128 :=
      fun x => Nat.and_two_pow_sub_one_eq_mod x 128
    have shr_eq : ∀ x, Nat.shiftRight x 128 = x / 2 ^ 128 :=
      fun x => Nat.shiftRight_eq_div_pow x 128
    have hhead : headRec (N % 2 ^ k) = headRec N := by
      show Nat.land _ (2 ^ 128 - 1) = Nat.land _ (2 ^ 128 - 1)
      rw [land_eq (N % 2 ^ k), land_eq N, hk, Nat.mod_mul_right_mod]
    have htail : tailRecs (N % 2 ^ k) = tailRecs N % 2 ^ (k - 128) := by
      show Nat.shiftRight _ 128 = Nat.shiftRight _ 128 % _
      rw [shr_eq (N % 2 ^ k), shr_eq N, hk, Nat.mod_mul_right_div_self]
    show (_, _) :: lcOf n _ = (_, _) :: lcOf n _
    rw [hhead, htail, ih (tailRecs N) (k - 128) (by omega)]

/-- **What the C0 normalizer's contract means to the kernel.** If the output words `os` hold
`r` records with `PolyEq out a b`, then in every ring and for every atom context the kernel-fast
denotation of the output bytes is that of `a` minus that of `b`. -/
theorem denoteK_of_polyEq {α : Type} [Lean.Grind.Ring α] (ctx : Lean.Grind.CommRing.Context α)
    {os xs ys : List (BitVec 64)} {r na nb : Nat} (hr : 2 * r ≤ os.length)
    (hx : 2 * na ≤ xs.length) (hy : 2 * nb ≤ ys.length)
    (h : PolyEq (toLC (recsW os r)) (toLC (recsW xs na)) (toLC (recsW ys nb))) :
    denoteK ctx r (streamOf os) =
      denoteK ctx na (streamOf xs) - denoteK ctx nb (streamOf ys) := by
  rw [denoteK_eq_den, denoteK_eq_den, denoteK_eq_den, lcOf_streamOf os r hr,
    lcOf_streamOf xs na hx, lcOf_streamOf ys nb hy]
  exact h.den ctx

end PolyDenote
