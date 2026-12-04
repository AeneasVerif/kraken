module

public import RegexC0.Model
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.Bytes

/-!
# `RegexC0.Decode`: kernel-fast decoding of the `rx_match` input buffers

`rx_match` reads two byte buffers:

* the regex buffer: six header words `r, cap, hb, tcap, cb, kcap`, then `r` records of three
  words `tag, a, b` (post-order, children before parents; tags as in `nodeRE`); the regex is
  the last record;
* the string buffer: one code point per word.

The kernel sees each buffer as one `Nat` (`SizedBytes.toNat`, the little-endian value of the
bytes). It reads word `j` with one `Nat.shiftRight` and one `Nat.land` (`fieldK`), and decodes
with `Nat.rec`/`Bool.rec` only:

* `reK N : RE` is the regex of the last record (`reK_eq`: it is `inRE (xs.drop 6) (wd xs 0 - 1)`
  for the words `xs` of the buffer, the term `matchSem` speaks about);
* `codesK N n : List Nat` is the list of the first `n` words (`codesK_eq`).
-/

set_option autoImplicit false

namespace RegexC0

open RegexSpec LeanQbe.T LeanQbe.T.Native

@[expose] public noncomputable section

/-- Word `j` of the little-endian stream `N`. -/
def fieldK (N j : Nat) : Nat := Nat.land (Nat.shiftRight N (64 * j)) 18446744073709551615

/-- `if b then x else y`, as a `Bool.rec`. -/
abbrev condK (b : Bool) (x y : RE) : RE := @Bool.rec (fun _ => RE) y x b

/-- `nodeRE`, as a chain of `Bool.rec` on `Nat.beq`. -/
def nodeK (t a b : Nat) (d : Nat → RE) : RE :=
  condK (Nat.beq t 0) .empty <|
  condK (Nat.beq t 1) .eps <|
  condK (Nat.beq t 2) (.range a b) <|
  condK (Nat.beq t 3) (.cat (d a) (d b)) <|
  condK (Nat.beq t 4) (.alt (d a) (d b)) <|
  condK (Nat.beq t 5) (.inter (d a) (d b)) <|
  condK (Nat.beq t 6) (.compl (d a)) <|
  condK (Nat.beq t 7) (.star (d a)) .empty

/-- The regex of record `k` of the stream `N` (records start at word 6), with fuel `f`. -/
def decK (N f : Nat) : Nat → RE :=
  Nat.rec (motive := fun _ => Nat → RE) (fun _ => .empty)
    (fun _ ih k =>
      nodeK (fieldK N (3 * k + 6)) (fieldK N (3 * k + 7)) (fieldK N (3 * k + 8))
        (fun j => condK (Nat.blt j k) (ih j) .empty))
    f

/-- The regex of the regex buffer `N`: its last record. -/
def reK (N : Nat) : RE := decK N (fieldK N 0 + 1) (fieldK N 0 - 1)

/-- The first `n` words of the stream `N`. -/
def codesK (N n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih M => fieldK M 0 :: ih (Nat.shiftRight M 64)) n N

end

/-! ## Correctness -/

public theorem nodeK_eq (t a b : Nat) (d : Nat → RE) : nodeK t a b d = nodeRE t a b d := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => rfl

private theorem land_mask (x : Nat) : Nat.land x 18446744073709551615 = x % 2 ^ 64 := by
  change x &&& (2 ^ 64 - 1) = _
  exact Nat.and_two_pow_sub_one_eq_mod x 64

/-- `fieldK` reads the words of a word list (`0` past the end, like `wd`). -/
public theorem fieldK_limbsVal (xs : List (BitVec 64)) (j : Nat) :
    fieldK (limbsVal xs) j = wd xs j := by
  induction xs generalizing j with
  | nil =>
    simp only [fieldK, limbsVal_nil, wd]
    change (0 >>> _) &&& _ = _
    simp
  | cons x t ih =>
    rw [limbsVal_cons]
    have hx := x.isLt
    cases j with
    | zero =>
      simp only [fieldK, Nat.mul_zero, land_mask, wd]
      change (_ >>> 0) % _ = _
      rw [Nat.shiftRight_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      rfl
    | succ j =>
      have h := ih j
      simp only [fieldK, land_mask, wd] at h ⊢
      change ((x.toNat + 2 ^ 64 * limbsVal t) >>> (64 * (j + 1))) % 2 ^ 64 = _
      change (limbsVal t >>> (64 * j)) % 2 ^ 64 = _ at h
      rw [Nat.shiftRight_eq_div_pow] at h ⊢
      rw [show 64 * (j + 1) = 64 + 64 * j by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add, h]
      rfl

private theorem wd_drop6 (xs : List (BitVec 64)) (j : Nat) : wd (xs.drop 6) j = wd xs (j + 6) := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [Nat.add_comm]

theorem decK_eq (N : Nat) (xs : List (BitVec 64)) (hN : ∀ j, fieldK N j = wd xs j) :
    ∀ f k, k < f → decK N f k = inRE (xs.drop 6) k := by
  intro f
  induction f with
  | zero => intro k hk; omega
  | succ f ih =>
    intro k hk
    rw [inRE_eq]
    change nodeK (fieldK N (3 * k + 6)) (fieldK N (3 * k + 7)) (fieldK N (3 * k + 8))
      (fun j => condK (Nat.blt j k) (decK N f j) .empty) = _
    rw [nodeK_eq, hN, hN, hN, wd_drop6, wd_drop6, wd_drop6]
    congr 1
    funext j
    by_cases hj : j < k
    · have hb : Nat.blt j k = true := Nat.blt_eq.mpr hj
      simp only [condK, hb, hj, ite_true]
      exact ih j (by omega)
    · have hb : Nat.blt j k = false := by
        cases h : Nat.blt j k
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hj
      simp only [condK, hb, hj, ite_false]

/-- `reK` decodes the regex `matchSem` speaks about. -/
public theorem reK_eq (xs : List (BitVec 64)) :
    reK (limbsVal xs) = inRE (xs.drop 6) (wd xs 0 - 1) := by
  have hN := fieldK_limbsVal xs
  rw [reK, decK_eq _ xs hN _ _ (by omega), hN]

/-- `codesK` decodes the code points of a word list. -/
public theorem codesK_eq (cs : List (BitVec 64)) :
    codesK (limbsVal cs) cs.length = cs.map BitVec.toNat := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    change fieldK _ 0 :: codesK (Nat.shiftRight (limbsVal (c :: t)) 64) t.length = _
    have h0 := fieldK_limbsVal (c :: t) 0
    rw [h0]
    have hsh : Nat.shiftRight (limbsVal (c :: t)) 64 = limbsVal t := by
      rw [limbsVal_cons]
      change (_ + _) >>> 64 = _
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt c.isLt, Nat.zero_add]
    rw [hsh, ih]
    rfl

/-- The `Nat` of a `SizedBytes` holding the bytes of a word list. -/
public theorem SizedBytes.toNat_of_bytes64 {B : SizedBytes} {xs : List (BitVec 64)}
    (h : bytes64 xs = B.toList) : B.toNat = limbsVal xs := by
  rw [← SizedBytes.littleEndian_toList, ← h,
    LeanQbe.T.Examples.Native.Curve25519Limbs.littleEndian_bytes64]

public theorem SizedBytes.len_of_bytes64 {B : SizedBytes} {xs : List (BitVec 64)}
    (h : bytes64 xs = B.toList) : B.len / 8 = xs.length := by
  have := congrArg List.length h
  rw [bytes64_length, SizedBytes.toList_length] at this
  omega

private theorem toBytes_ofInt64_eq (x : Int) :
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

/-- Every string of `8 * k` bytes is the bytes of `k` words (from `PolyNorm.Bytes`). -/
private theorem exists_words :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytes64 ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++ bytes64 ws = bs
    rw [hbw, toBytes_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

/-- A buffer whose length is a multiple of 8 holds the bytes of a word list. -/
public theorem SizedBytes.exists_words64 (B : SizedBytes) (h : B.len % 8 = 0) :
    ∃ xs : List (BitVec 64), bytes64 xs = B.toList := by
  obtain ⟨ws, _, hws⟩ := exists_words (B.len / 8) B.toList (by rw [SizedBytes.toList_length]; omega)
  exact ⟨ws, hws⟩

/-! ## The encoding direction: the kernel encodes the goal's regex

Decoding the regex buffer needs random access into one big `Nat`: every field read is a shift
of the whole buffer, so `reK` is quadratic in the buffer size. The tactic instead lets the
kernel *encode* the goal's regex `r` by structural recursion (`encP`, `RE.rec`, shifts and
additions only) and compare the result with the buffer in one `Nat` comparison. `encW` is the
same encoding as a list of words; `inRE_encW` says that a word list holding it decodes to `r`.
-/

@[expose] public noncomputable section

/-- A record `(t, a, b)` as a 192-bit number. -/
def recN (t a b : Nat) : Nat := t + Nat.shiftLeft (a + Nat.shiftLeft b 64) 64

/-- A binary node `t` over the encodings `pa` (at `base`) and `fb` (at `base + pa.1`). -/
def binK (t base : Nat) (pa : Nat × Nat) (fb : Nat → Nat × Nat) : Nat × Nat :=
  let na := pa.1
  let pb := fb (base + na)
  let nb := pb.1
  (na + nb + 1, pa.2 + Nat.shiftLeft pb.2 (192 * na) +
    Nat.shiftLeft (recN t (base + na - 1) (base + na + nb - 1)) (192 * (na + nb)))

/-- A unary node `t` over the encoding `pa` (at `base`). -/
def unK (t base : Nat) (pa : Nat × Nat) : Nat × Nat :=
  (pa.1 + 1, pa.2 + Nat.shiftLeft (recN t (base + pa.1 - 1) 0) (192 * pa.1))

/-- `(number of records, records as one little-endian number)` of the post-order encoding of
`r` whose first record has index `base`. -/
def encP (r : RE) : Nat → Nat × Nat :=
  RE.rec (motive := fun _ => Nat → Nat × Nat)
    (fun _ => (1, 0)) (fun _ => (1, 1)) (fun lo hi _ => (1, recN 2 lo hi))
    (fun _ _ ia ib base => binK 3 base (ia base) ib)
    (fun _ _ ia ib base => binK 4 base (ia base) ib)
    (fun _ _ ia ib base => binK 5 base (ia base) ib)
    (fun _ ia base => unK 6 base (ia base))
    (fun _ ia base => unK 7 base (ia base)) r

/-- All range bounds of `r` fit in a word. -/
def okK (r : RE) : Bool :=
  RE.rec (motive := fun _ => Bool) true true
    (fun lo hi => Nat.blt lo 18446744073709551616 && Nat.blt hi 18446744073709551616)
    (fun _ _ x y => x && y) (fun _ _ x y => x && y) (fun _ _ x y => x && y)
    (fun _ x => x) (fun _ x => x) r

end

/-- The number of records of the encoding of `r`. -/
public def cnt : RE → Nat
  | .empty | .eps | .range _ _ => 1
  | .cat a b | .alt a b | .inter a b => cnt a + cnt b + 1
  | .compl a | .star a => cnt a + 1

/-- The words of a binary node `t` over the words `la` (`na` records at `base`) and `lb`
(`nb` records). -/
public def encBinL (t : Nat) (la lb : List Nat) (na nb base : Nat) : List Nat :=
  la ++ lb ++ [t, base + na - 1, base + na + nb - 1]

/-- The encoding of `r` at `base`, as words. -/
public def encW : RE → Nat → List Nat
  | .empty, _ => [0, 0, 0]
  | .eps, _ => [1, 0, 0]
  | .range lo hi, _ => [2, lo, hi]
  | .cat a b, base => encBinL 3 (encW a base) (encW b (base + cnt a)) (cnt a) (cnt b) base
  | .alt a b, base => encBinL 4 (encW a base) (encW b (base + cnt a)) (cnt a) (cnt b) base
  | .inter a b, base => encBinL 5 (encW a base) (encW b (base + cnt a)) (cnt a) (cnt b) base
  | .compl a, base => encW a base ++ [6, base + cnt a - 1, 0]
  | .star a, base => encW a base ++ [7, base + cnt a - 1, 0]

/-- Little-endian value of a list of words. -/
public def limbsNat : List Nat → Nat
  | [] => 0
  | x :: l => x + 2 ^ 64 * limbsNat l

private theorem limbsNat_append (l1 l2 : List Nat) :
    limbsNat (l1 ++ l2) = limbsNat l1 + 2 ^ (64 * l1.length) * limbsNat l2 := by
  induction l1 with
  | nil => simp [limbsNat]
  | cons x l ih =>
    simp only [List.cons_append, limbsNat, ih, List.length_cons]
    rw [show 64 * (l.length + 1) = 64 + 64 * l.length by omega, Nat.pow_add]
    grind

public theorem cnt_pos (r : RE) : 1 ≤ cnt r := by
  cases r <;> simp [cnt]

public theorem encW_length (r : RE) (base : Nat) : (encW r base).length = 3 * cnt r := by
  induction r generalizing base <;> simp_all [encW, encBinL, cnt] <;> omega

private theorem shl (a n : Nat) : Nat.shiftLeft a n = a * 2 ^ n := Nat.shiftLeft_eq a n

private theorem recN_eq (t a b : Nat) : recN t a b = limbsNat [t, a, b] := by
  unfold recN limbsNat limbsNat limbsNat limbsNat
  rw [shl, shl]
  generalize (2 : Nat) ^ 64 = X
  grind

private theorem binK_eq (t base : Nat) (a b : RE) (la : Nat) (fb : Nat → Nat × Nat)
    (hb : ∀ base', fb base' = (cnt b, limbsNat (encW b base'))) :
    binK t base (cnt a, la) fb = (cnt a + cnt b + 1,
      la + 2 ^ (64 * (3 * cnt a)) * limbsNat (encW b (base + cnt a) ++
        [t, base + cnt a - 1, base + cnt a + cnt b - 1])) := by
  simp only [binK, hb, limbsNat_append, encW_length, ← recN_eq, shl]
  rw [show 64 * (3 * cnt b) = 192 * cnt b by omega, show 64 * (3 * cnt a) = 192 * cnt a by omega,
    show 192 * (cnt a + cnt b) = 192 * cnt a + 192 * cnt b by omega, Nat.pow_add]
  generalize (2 : Nat) ^ (192 * cnt a) = P
  generalize (2 : Nat) ^ (192 * cnt b) = Q
  grind

/-- `encP` computes the count and the value of `encW`. -/
public theorem encP_eq (r : RE) (base : Nat) : encP r base = (cnt r, limbsNat (encW r base)) := by
  induction r generalizing base with
  | empty => rfl
  | eps => simp [encP, cnt, encW, limbsNat]
  | range lo hi => simp only [encP, cnt, encW]; rw [recN_eq]
  | cat a b iha ihb =>
    change binK 3 base (encP a base) (encP b) = _
    rw [iha, binK_eq 3 base a b _ _ ihb]
    simp only [cnt, encW, encBinL, List.append_assoc, limbsNat_append, encW_length]
  | alt a b iha ihb =>
    change binK 4 base (encP a base) (encP b) = _
    rw [iha, binK_eq 4 base a b _ _ ihb]
    simp only [cnt, encW, encBinL, List.append_assoc, limbsNat_append, encW_length]
  | inter a b iha ihb =>
    change binK 5 base (encP a base) (encP b) = _
    rw [iha, binK_eq 5 base a b _ _ ihb]
    simp only [cnt, encW, encBinL, List.append_assoc, limbsNat_append, encW_length]
  | compl a iha =>
    change unK 6 base (encP a base) = _
    rw [iha]
    simp only [unK, cnt, encW, limbsNat_append, encW_length, ← recN_eq, shl]
    rw [show 64 * (3 * cnt a) = 192 * cnt a by omega]
    generalize (2 : Nat) ^ (192 * cnt a) = P
    grind
  | star a iha =>
    change unK 7 base (encP a base) = _
    rw [iha]
    simp only [unK, cnt, encW, limbsNat_append, encW_length, ← recN_eq, shl]
    rw [show 64 * (3 * cnt a) = 192 * cnt a by omega]
    generalize (2 : Nat) ^ (192 * cnt a) = P
    grind

/-- The words of the encoding fit in a word when the bounds and indices do. -/
public theorem encW_lt (r : RE) (base : Nat) (hok : okK r = true)
    (hb : base + cnt r ≤ 2 ^ 64) : ∀ x ∈ encW r base, x < 2 ^ 64 := by
  induction r generalizing base with
  | empty | eps => simp [encW]
  | range lo hi =>
    simp only [okK, Bool.and_eq_true, Nat.blt_eq] at hok
    simp only [encW, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) <;> omega
  | cat a b iha ihb | alt a b iha ihb | inter a b iha ihb =>
    have hok' : okK a = true ∧ okK b = true := by
      simpa [okK, Bool.and_eq_true] using hok
    have ha := cnt_pos a
    have hb' := cnt_pos b
    simp only [cnt] at hb
    simp only [encW, encBinL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x ((hx | hx) | rfl | rfl | rfl)
    · exact iha base hok'.1 (by omega) x hx
    · exact ihb (base + cnt a) hok'.2 (by omega) x hx
    all_goals omega
  | compl a iha | star a iha =>
    have hok' : okK a = true := by simpa [okK] using hok
    simp only [cnt] at hb
    simp only [encW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (hx | rfl | rfl | rfl)
    · exact iha base hok' (by omega) x hx
    all_goals omega

/-- `fieldK` reads the words of a list of words that fit in a word. -/
public theorem fieldK_limbsNat (l : List Nat) (hl : ∀ x ∈ l, x < 2 ^ 64) (j : Nat) :
    fieldK (limbsNat l) j = l.getD j 0 := by
  induction l generalizing j with
  | nil =>
    simp only [fieldK, limbsNat]
    change (0 >>> _) &&& _ = _
    simp
  | cons x t ih =>
    have hx := hl x (by simp)
    have ih' := ih (fun y hy => hl y (by simp [hy]))
    simp only [limbsNat]
    cases j with
    | zero =>
      simp only [fieldK, Nat.mul_zero, land_mask]
      change (_ >>> 0) % _ = _
      rw [Nat.shiftRight_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      rfl
    | succ j =>
      have h := ih' j
      simp only [fieldK, land_mask] at h ⊢
      change ((x + 2 ^ 64 * limbsNat t) >>> (64 * (j + 1))) % 2 ^ 64 = _
      change (limbsNat t >>> (64 * j)) % 2 ^ 64 = _ at h
      rw [Nat.shiftRight_eq_div_pow] at h ⊢
      rw [show 64 * (j + 1) = 64 + 64 * j by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add, h]
      rfl

/-- `fieldK` after dropping `m` words. -/
public theorem fieldK_shiftRight (N m j : Nat) :
    fieldK (Nat.shiftRight N (64 * m)) j = fieldK N (j + m) := by
  simp only [fieldK]
  change ((N >>> (64 * m)) >>> (64 * j)) &&& _ = (N >>> (64 * (j + m))) &&& _
  rw [← Nat.shiftRight_add]
  congr 2
  omega

private theorem getD_append_lt (l1 l2 : List Nat) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_ge (l1 l2 : List Nat) (i : Nat) :
    (l1 ++ l2).getD (l1.length + i) 0 = l2.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem bin_words (ys : List (BitVec 64)) (t : Nat) (a b : RE) (base : Nat)
    (h : ∀ i, i < 3 * (cnt a + cnt b + 1) →
      wd ys (3 * base + i) =
        (encBinL t (encW a base) (encW b (base + cnt a)) (cnt a) (cnt b) base).getD i 0) :
    wd ys (3 * (base + cnt a + cnt b)) = t ∧
    wd ys (3 * (base + cnt a + cnt b) + 1) = base + cnt a - 1 ∧
    wd ys (3 * (base + cnt a + cnt b) + 2) = base + cnt a + cnt b - 1 ∧
    (∀ i, i < 3 * cnt a → wd ys (3 * base + i) = (encW a base).getD i 0) ∧
    (∀ i, i < 3 * cnt b → wd ys (3 * (base + cnt a) + i) = (encW b (base + cnt a)).getD i 0) := by
  have hla := encW_length a base
  have hlb := encW_length b (base + cnt a)
  have hab : (encW a base ++ encW b (base + cnt a)).length = 3 * cnt a + 3 * cnt b := by
    simp [hla, hlb]
  have htop : ∀ j, j < 3 → wd ys (3 * (base + cnt a + cnt b) + j) =
      [t, base + cnt a - 1, base + cnt a + cnt b - 1].getD j 0 := by
    intro j hj
    have := h (3 * cnt a + 3 * cnt b + j) (by omega)
    rw [show 3 * base + (3 * cnt a + 3 * cnt b + j) = 3 * (base + cnt a + cnt b) + j by omega,
      encBinL, ← hab, getD_append_ge] at this
    exact this
  refine ⟨by simpa using htop 0 (by omega), by simpa using htop 1 (by omega),
    by simpa using htop 2 (by omega), fun i hi => ?_, fun i hi => ?_⟩
  · have := h i (by omega)
    rw [encBinL, getD_append_lt _ _ _ (by rw [hab]; omega),
      getD_append_lt _ _ _ (by rw [hla]; omega)] at this
    exact this
  · have := h (3 * cnt a + i) (by omega)
    rw [show 3 * base + (3 * cnt a + i) = 3 * (base + cnt a) + i by omega, encBinL,
      getD_append_lt _ _ _ (by rw [hab]; omega), ← hla, getD_append_ge] at this
    exact this

private theorem un_words (ys : List (BitVec 64)) (t : Nat) (a : RE) (base : Nat)
    (h : ∀ i, i < 3 * (cnt a + 1) →
      wd ys (3 * base + i) = (encW a base ++ [t, base + cnt a - 1, 0]).getD i 0) :
    wd ys (3 * (base + cnt a)) = t ∧ wd ys (3 * (base + cnt a) + 1) = base + cnt a - 1 ∧
    (∀ i, i < 3 * cnt a → wd ys (3 * base + i) = (encW a base).getD i 0) := by
  have hla := encW_length a base
  have htop : ∀ j, j < 3 → wd ys (3 * (base + cnt a) + j) =
      [t, base + cnt a - 1, 0].getD j 0 := by
    intro j hj
    have := h (3 * cnt a + j) (by omega)
    rw [show 3 * base + (3 * cnt a + j) = 3 * (base + cnt a) + j by omega, ← hla,
      getD_append_ge] at this
    exact this
  refine ⟨by simpa using htop 0 (by omega), by simpa using htop 1 (by omega), fun i hi => ?_⟩
  have := h i (by omega)
  rw [getD_append_lt _ _ _ (by rw [hla]; omega)] at this
  exact this

/-- A word list holding the encoding of `r` at record `base` decodes to `r`. -/
public theorem inRE_encW (ys : List (BitVec 64)) : ∀ (r : RE) (base : Nat),
    (∀ i, i < 3 * cnt r → wd ys (3 * base + i) = (encW r base).getD i 0) →
    inRE ys (base + cnt r - 1) = r := by
  intro r
  induction r with
  | empty | eps | range lo hi =>
    intro base h
    simp only [cnt, encW] at h ⊢
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    simp only [Nat.add_sub_cancel]
    rw [inRE_eq]
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2]
    rfl
  | cat a b iha ihb | alt a b iha ihb | inter a b iha ihb =>
    intro base h
    obtain ⟨ht, ha', hb', hA, hB⟩ := bin_words ys _ a b base h
    have hpa := cnt_pos a
    have hpb := cnt_pos b
    have ea := iha base hA
    have eb := ihb (base + cnt a) hB
    simp only [cnt]
    rw [show base + (cnt a + cnt b + 1) - 1 = base + cnt a + cnt b by omega, inRE_eq, ht, ha', hb']
    have h1 : base + cnt a - 1 < base + cnt a + cnt b := by omega
    have h2 : base + cnt a + cnt b - 1 < base + cnt a + cnt b := by omega
    simp only [nodeRE, h1, h2, ↓reduceIte, ea]
    rw [show base + cnt a + cnt b - 1 = (base + cnt a) + cnt b - 1 by omega, eb]
  | compl a iha | star a iha =>
    intro base h
    obtain ⟨ht, ha', hA⟩ := un_words ys _ a base h
    have hpa := cnt_pos a
    have ea := iha base hA
    simp only [cnt]
    rw [show base + (cnt a + 1) - 1 = base + cnt a by omega, inRE_eq, ht, ha']
    have h1 : base + cnt a - 1 < base + cnt a := by omega
    simp only [nodeRE, h1, ↓reduceIte, ea]

/-- **The encoding check.** If the buffer `N` (the words `xs`) has the record count of `r` in
word 0 and the encoding of `r` after the six header words, the record words decode to `r`. -/
public theorem inRE_of_encP (xs : List (BitVec 64)) (N : Nat) (r : RE) (hN : N = limbsVal xs)
    (hok : okK r = true) (hcnt : fieldK N 0 = (encP r 0).1)
    (hbody : Nat.shiftRight N 384 = (encP r 0).2) :
    inRE (xs.drop 6) (wd xs 0 - 1) = r := by
  rw [encP_eq] at hcnt hbody
  have h0 : wd xs 0 = cnt r := by rw [← fieldK_limbsVal, ← hN, hcnt]
  have hlt : cnt r < 2 ^ 64 := h0 ▸ (xs.getD 0 0#64).isLt
  have hys : ∀ i, i < 3 * cnt r → wd (xs.drop 6) (3 * 0 + i) = (encW r 0).getD i 0 := by
    intro i _
    rw [Nat.mul_zero, Nat.zero_add, wd_drop6, ← fieldK_limbsVal, ← hN,
      ← fieldK_shiftRight N 6 i, show 64 * 6 = 384 from rfl, hbody,
      fieldK_limbsNat _ (encW_lt r 0 hok (by omega))]
  have := inRE_encW (xs.drop 6) r 0 hys
  rw [Nat.zero_add] at this
  rw [h0, this]

end RegexC0
