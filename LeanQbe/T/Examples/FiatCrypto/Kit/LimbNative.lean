module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# Generic `n`-Limb Native Marshaling & Wrapper Kit (`FiatCrypto.Kit.LimbNative`)

Arch-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer marshaling between little-endian
`List UInt8` (`8 * n` bytes) and `List (BitVec 64)` (`n` 64-bit limbs), generic `NativeAbi` /
`NativeDom` for binary and unary `n`-limb kernels rebased onto `LeanQbe.T.Exec.Abi`, arena
unpacking lemmas, per-limb and 4-limb `< P` upper-bound checkers, and shared wrapper WP /
`QbeCallSpec` builders.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Kit

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bignum

/-! ## 1. Little-Endian `u64` Limb Marshaling (`8 * n` bytes ↔ `n` `BitVec 64` words) -/

/-- Decode `n` consecutive 64-bit little-endian words from a byte list. -/
@[expose] public def decodeLimbs64 : Nat → List UInt8 → List (BitVec 64)
  | 0, _ => []
  | n + 1, bs => BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: decodeLimbs64 n (bs.drop 8)

public theorem decodeLimbs64_length (n : Nat) (bs : List UInt8) :
    (decodeLimbs64 n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [decodeLimbs64, ih]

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

public theorem bytes64_decodeLimbs64 :
    ∀ (n : Nat) (bs : List UInt8), bs.length = 8 * n → bytes64 (decodeLimbs64 n bs) = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; rfl
  | n + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * n := by rw [List.length_drop, hlen]; omega
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++
        bytes64 (decodeLimbs64 n (bs.drop 8)) = bs
    rw [bytes64_decodeLimbs64 n (bs.drop 8) hlen2, toBytes_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

private theorem ofBytes_toBytes_bv64 (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toInt)) = x :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl x

public theorem decodeLimbs64_bytes64 :
    ∀ (xs : List (BitVec 64)), decodeLimbs64 xs.length (bytes64 xs) = xs
  | [] => rfl
  | x :: rest => by
    have hlen : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length 8 x.toInt
    change BitVec.ofInt 64 (Int.ofBytes ((Int.toBytes 8 x.toInt ++ bytes64 rest).take 8)) ::
        decodeLimbs64 rest.length ((Int.toBytes 8 x.toInt ++ bytes64 rest).drop 8) = x :: rest
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, ofBytes_toBytes_bv64, decodeLimbs64_bytes64 rest]

private theorem int_ofBytes_eq_littleEndian (bs : List UInt8) :
    Int.ofBytes bs = (littleEndian bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [Int.ofBytes_cons, littleEndian, ih]
    omega

private theorem littleEndian_int_toBytes8 (x : BitVec 64) :
    littleEndian (Int.toBytes 8 x.toInt) = x.toNat := by
  have h1 : (littleEndian (Int.toBytes 8 x.toInt) : Int) = Int.ofBytes (Int.toBytes 8 x.toInt) :=
    (int_ofBytes_eq_littleEndian _).symm
  rw [ofBytes_toBytes] at h1
  have htake : x.toInt.take 64 = (x.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    have hlt : x.toNat < 2 ^ 64 := x.isLt
    cases x.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    · simp only [↓reduceIte]
      have hsub : (x.toNat : Int) - ((2 : Nat) ^ 64 : Nat) =
          (x.toNat : Int) + (-1 : Int) * (2 : Int) ^ 64 := by
        change (x.toNat : Int) - (2 : Int) ^ 64 = _; omega
      rw [hsub, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [htake] at h1
  exact Int.ofNat.inj h1

/-- Pure `Nat` bridge: little-endian value of `bytes64 xs` equals `limbsVal xs`. -/
public theorem littleEndian_bytes64 (xs : List (BitVec 64)) :
    littleEndian (bytes64 xs) = limbsVal xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change littleEndian (Int.toBytes 8 x.toInt ++ bytes64 rest) = x.toNat + 2 ^ 64 * limbsVal rest
    rw [littleEndian_append, Int.toBytes_length, littleEndian_int_toBytes8, ih]

public theorem limbsVal_decodeLimbs64 {n : Nat} {bs : List UInt8} (hlen : bs.length = 8 * n) :
    limbsVal (decodeLimbs64 n bs) = littleEndian bs := by
  have hl := littleEndian_bytes64 (decodeLimbs64 n bs)
  rw [bytes64_decodeLimbs64 n bs hlen] at hl
  exact hl.symm

public theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 x.toInt ++ bytes64 (rest ++ ys) =
      (Int.toBytes 8 x.toInt ++ bytes64 rest) ++ bytes64 ys
    rw [ih, List.append_assoc]

private theorem bytesOf_i64_eq_bytes64 (xs : List (BitVec 64)) :
    bytesOf (t := i64) xs = bytes64 xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 ((toBits i64 x).setWidth 64).toInt ++ bytesOf (t := i64) rest =
      Int.toBytes 8 x.toInt ++ bytes64 rest
    rw [ih]; rfl

public theorem array64_eq_bytes64_At (p : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = Eq ((bytes64 xs).At p) := by
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p xs h hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 xs))).symm
  · intro hm
    rw [← hm]
    exact array64_bytes p xs h

public theorem eq_At_to_array64_n {p : BitVec 64} {bs : List UInt8} (n : Nat)
    (hn : 8 * n ≤ 2 ^ 64) (hlen : bs.length = 8 * n) :
    Eq (bs.At p) = array64 p (decodeLimbs64 n bs) := by
  rw [array64_eq_bytes64_At p (decodeLimbs64 n bs) (by rw [decodeLimbs64_length]; exact hn),
    bytes64_decodeLimbs64 n bs hlen]

public theorem eq_At_to_array64 {p : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) :
    ∃ xs : List (BitVec 64),
      xs.length = k ∧ limbsVal xs = littleEndian bs ∧ Eq (bs.At p) = array64 p xs :=
  ⟨decodeLimbs64 k bs, decodeLimbs64_length k bs, limbsVal_decodeLimbs64 hlen,
    eq_At_to_array64_n k hk hlen⟩

private theorem toBytes_zero8 : Int.toBytes 8 (0#64).toInt = List.replicate 8 0 := by decide

private theorem replicate_append_eq {α : Type} (x : α) (a b : Nat) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

public theorem bytes64_replicate_zero (n : Nat) :
    bytes64 (List.replicate n 0#64) = List.replicate (8 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.toBytes 8 (0#64).toInt ++ bytes64 (List.replicate n 0#64) =
      List.replicate (8 * (n + 1)) 0
    rw [toBytes_zero8, ih, show 8 * (n + 1) = 8 + 8 * n by omega, replicate_append_eq]

private theorem map_toNat_inj :
    ∀ {xs ys : List (BitVec 64)}, xs.map BitVec.toNat = ys.map BitVec.toNat → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, map_toNat_inj h.2]

public theorem limbs_eq_of_map_toNat {xs ys : List (BitVec 64)}
    (h : xs.map BitVec.toNat = ys.map BitVec.toNat) : xs = ys :=
  map_toNat_inj h

public theorem out_bytes_unique_toNat (n : Nat) {b1 b2 : List UInt8}
    (h1 : b1.length = 8 * n) (h2 : b2.length = 8 * n)
    (hv : (decodeLimbs64 n b1).map BitVec.toNat = (decodeLimbs64 n b2).map BitVec.toNat) :
    b1 = b2 := by
  rw [← bytes64_decodeLimbs64 n b1 h1, ← bytes64_decodeLimbs64 n b2 h2, map_toNat_inj hv]

private theorem list3_bv_eq {xs : List (BitVec 64)} (h : xs.length = 3) :
    ∃ x0 x1 x2, xs = [x0, x1, x2] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, rfl⟩

private theorem list5_bv_eq {xs : List (BitVec 64)} (h : xs.length = 5) :
    ∃ x0 x1 x2 x3 x4, xs = [x0, x1, x2, x3, x4] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, rfl⟩

public theorem limbsBounds3_iff {xs his : List (BitVec 64)} {h0 h1 h2 : Nat}
    (hlen : xs.length = 3) (hhis : his.map BitVec.toNat = [h0, h1, h2]) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (his[i]'(by have := congrArg List.length hhis; simp at this; omega)).toNat) ↔
      (xs[0]?.getD 0#64).toNat ≤ h0 ∧ (xs[1]?.getD 0#64).toNat ≤ h1 ∧
      (xs[2]?.getD 0#64).toNat ≤ h2 := by
  obtain ⟨x0, x1, x2, rfl⟩ := list3_bv_eq hlen
  obtain ⟨b0, b1, b2, rfl⟩ := list3_bv_eq (by have := congrArg List.length hhis; simpa using this)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hhis
  rcases hhis with ⟨rfl, rfl, rfl⟩
  refine ⟨fun hall => ⟨hall 0 (by show 0 < 3; decide), hall 1 (by show 1 < 3; decide),
    hall 2 (by show 2 < 3; decide)⟩, ?_⟩
  rintro ⟨a0, a1, a2⟩ i hi
  rcases i with _ | _ | _ | i
  · exact a0
  · exact a1
  · exact a2
  · exact absurd hi (by omega)

public theorem limbsBounds5_iff {xs his : List (BitVec 64)} {h0 h1 h2 h3 h4 : Nat}
    (hlen : xs.length = 5) (hhis : his.map BitVec.toNat = [h0, h1, h2, h3, h4]) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (his[i]'(by have := congrArg List.length hhis; simp at this; omega)).toNat) ↔
      (xs[0]?.getD 0#64).toNat ≤ h0 ∧ (xs[1]?.getD 0#64).toNat ≤ h1 ∧
      (xs[2]?.getD 0#64).toNat ≤ h2 ∧ (xs[3]?.getD 0#64).toNat ≤ h3 ∧
      (xs[4]?.getD 0#64).toNat ≤ h4 := by
  obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := list5_bv_eq hlen
  obtain ⟨b0, b1, b2, b3, b4, rfl⟩ :=
    list5_bv_eq (by have := congrArg List.length hhis; simpa using this)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hhis
  rcases hhis with ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun hall => ⟨hall 0 (by show 0 < 5; decide), hall 1 (by show 1 < 5; decide),
    hall 2 (by show 2 < 5; decide), hall 3 (by show 3 < 5; decide),
    hall 4 (by show 4 < 5; decide)⟩, ?_⟩
  rintro ⟨a0, a1, a2, a3, a4⟩ i hi
  rcases i with _ | _ | _ | _ | _ | i
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact absurd hi (by omega)

public theorem limbs3_eq_of_getD {xs ys : List (BitVec 64)}
    (hx : xs.length = 3) (hy : ys.length = 3)
    (h0 : (xs[0]?.getD 0#64).toNat = (ys[0]?.getD 0#64).toNat)
    (h1 : (xs[1]?.getD 0#64).toNat = (ys[1]?.getD 0#64).toNat)
    (h2 : (xs[2]?.getD 0#64).toNat = (ys[2]?.getD 0#64).toNat) : xs = ys := by
  obtain ⟨a0, a1, a2, rfl⟩ := list3_bv_eq hx
  obtain ⟨b0, b1, b2, rfl⟩ := list3_bv_eq hy
  rw [BitVec.eq_of_toNat_eq (x := a0) (y := b0) h0,
    BitVec.eq_of_toNat_eq (x := a1) (y := b1) h1,
    BitVec.eq_of_toNat_eq (x := a2) (y := b2) h2]

public theorem limbs5_eq_of_getD {xs ys : List (BitVec 64)}
    (hx : xs.length = 5) (hy : ys.length = 5)
    (h0 : (xs[0]?.getD 0#64).toNat = (ys[0]?.getD 0#64).toNat)
    (h1 : (xs[1]?.getD 0#64).toNat = (ys[1]?.getD 0#64).toNat)
    (h2 : (xs[2]?.getD 0#64).toNat = (ys[2]?.getD 0#64).toNat)
    (h3 : (xs[3]?.getD 0#64).toNat = (ys[3]?.getD 0#64).toNat)
    (h4 : (xs[4]?.getD 0#64).toNat = (ys[4]?.getD 0#64).toNat) : xs = ys := by
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ := list5_bv_eq hx
  obtain ⟨b0, b1, b2, b3, b4, rfl⟩ := list5_bv_eq hy
  rw [BitVec.eq_of_toNat_eq (x := a0) (y := b0) h0,
    BitVec.eq_of_toNat_eq (x := a1) (y := b1) h1,
    BitVec.eq_of_toNat_eq (x := a2) (y := b2) h2,
    BitVec.eq_of_toNat_eq (x := a3) (y := b3) h3,
    BitVec.eq_of_toNat_eq (x := a4) (y := b4) h4]

/-! ## 2. Per-Limb & 4-Limb `< P` Upper-Bound Check Combinators -/

/-- Branch-free check that every limb `x ∈ xs` satisfies `x.toNat ≤ hi`. -/
@[expose] public def checkLimbsLeK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hi : BitVec 64) : List (V i64) → (V .bool → Expr V L rs) → Expr V L rs
  | [], k =>
    .let_ (Op.mk (.copy .bool) (.imm true, ())) fun (t, ()) => k t
  | [x], k =>
    .let_ (Op.mk (OpCode.ule i64) (.var x, .imm hi, ())) fun (c, ()) => k c
  | x :: rest, k =>
    .let_ (Op.mk (OpCode.ule i64) (.var x, .imm hi, ())) fun (c, ()) =>
    checkLimbsLeK hi rest fun cRest =>
    .let_ (Op.mk (.and .bool) (.var c, .var cRest, ())) fun (both, ()) => k both

public theorem checkLimbsLeK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hi : BitVec 64) (xs : List (BitVec 64)) (k : Bool → Expr Val Cont rs)
    (hk : ∀ b : Bool, (b = true ↔ ∀ x ∈ xs, x.toNat ≤ hi.toNat) → wp Γ Q X (k b) m) :
    wp Γ Q X (checkLimbsLeK hi xs k) m := by
  induction xs generalizing k with
  | nil =>
    unfold checkLimbsLeK; t_wp_unfold
    exact hk true (by simp)
  | cons x rest ih =>
    cases rest with
    | nil =>
      unfold checkLimbsLeK; t_wp_unfold
      exact hk (decide (x.toNat ≤ hi.toNat)) (by simp)
    | cons y ys =>
      unfold checkLimbsLeK; t_wp_unfold
      refine ih _ fun b hb => ?_
      t_wp_unfold
      refine hk (decide (x.toNat ≤ hi.toNat) && b) ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, hb, List.mem_cons, forall_eq_or_imp]

/-- Branch-free check that each limb `xs[i]` satisfies `xs[i].toNat ≤ his[i].toNat`. -/
@[expose] public def checkLimbsBoundsK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (BitVec 64) → List (V i64) → (V .bool → Expr V L rs) → Expr V L rs
  | [], [], k =>
    .let_ (Op.mk (.copy .bool) (.imm true, ())) fun (t, ()) => k t
  | [hi], [x], k =>
    .let_ (Op.mk (OpCode.ule i64) (.var x, .imm hi, ())) fun (c, ()) => k c
  | hi :: his, x :: rest, k =>
    .let_ (Op.mk (OpCode.ule i64) (.var x, .imm hi, ())) fun (c, ()) =>
    checkLimbsBoundsK his rest fun cRest =>
    .let_ (Op.mk (.and .bool) (.var c, .var cRest, ())) fun (both, ()) => k both
  | _, _, k =>
    .let_ (Op.mk (.copy .bool) (.imm false, ())) fun (f, ()) => k f

public theorem checkLimbsBoundsK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} :
    ∀ (his xs : List (BitVec 64)) (k : Bool → Expr Val Cont rs) (hlen : his.length = xs.length),
      (∀ b : Bool,
        (b = true ↔ ∀ (i : Nat) (h : i < xs.length),
          xs[i].toNat ≤ (his[i]'(hlen.symm ▸ h)).toNat) →
        wp Γ Q X (k b) m) →
      wp Γ Q X (checkLimbsBoundsK his xs k) m
  | [], [], k, _, hk => by
    unfold checkLimbsBoundsK; t_wp_unfold; exact hk true (by simp)
  | [hi], [x], k, _, hk => by
    unfold checkLimbsBoundsK; t_wp_unfold
    refine hk (decide (x.toNat ≤ hi.toNat))
      ⟨fun h i hi' => ?_, fun h => decide_eq_true (h 0 (by simp))⟩
    match i, hi' with | 0, _ => exact of_decide_eq_true h
  | hi :: hi' :: his, x :: x' :: rest, k, hlen, hk => by
    unfold checkLimbsBoundsK; t_wp_unfold
    refine checkLimbsBoundsK_spec (hi' :: his) (x' :: rest) _
      (by simp only [List.length_cons] at hlen ⊢; omega) fun b hb => ?_
    t_wp_unfold
    refine hk (decide (x.toNat ≤ hi.toNat) && b) ?_
    rw [Bool.and_eq_true, decide_eq_true_eq, hb]
    refine ⟨fun ⟨hx, hrest⟩ i hiL => ?_, fun hall => ⟨hall 0 (by simp), fun j hj =>
      hall (j + 1) (by simp at hj ⊢; omega)⟩⟩
    cases i with
    | zero => exact hx
    | succ j => exact hrest j (by simp at hiL ⊢; omega)
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _
  | [_], _ :: _ :: _, _, hlen, _ | _ :: _ :: _, [_], _, hlen, _ => by simp at hlen

/-- Constant-time 4-limb `< P` comparison via 4-step `subb` borrow chain. -/
@[expose] public def ltLimbs4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c0 c1 c2 c3 : BitVec 64) (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) :
    Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨c0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨c1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨c2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨c3⟩, %w2
    ⟨k w3⟩
  }

public theorem ltLimbs4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c0 c1 c2 c3 : BitVec 64} {P : Nat}
    (hP : limbsVal [c0, c1, c2, c3] = P)
    (x0 x1 x2 x3 : BitVec 64) (k : Bool → Expr Val Cont rs)
    (hk : ∀ w : Bool, (w = true ↔ limbsVal [x0, x1, x2, x3] < P) → wp Γ Q X (k w) m) :
    wp Γ Q X (ltLimbs4K c0 c1 c2 c3 x0 x1 x2 x3 k) m := by
  unfold ltLimbs4K
  repeat (refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  rename_i d0 w0 h0 d1 w1 h1 d2 w2 h2 d3 w3 h3
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  have hsub := sub4_base (B := 2 ^ 64) h0 h1 h2 h3
  have hp : c0.toNat + 2 ^ 64 * (c1.toNat + 2 ^ 64 * (c2.toNat + 2 ^ 64 * c3.toNat)) = P := by
    simpa [limbsVal4_eq] using hP
  have hPlt : P < 2 ^ 256 := hP ▸ limbsVal4_lt_pow256 c0 c1 c2 c3
  have hsum : limbsVal [d0, d1, d2, d3] + P =
      limbsVal [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [limbsVal4_eq, limbsVal4_eq, ← hp,
      show (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) by decide]
    exact hsub
  have hd_lt : limbsVal [d0, d1, d2, d3] < 2 ^ 256 := limbsVal4_lt_pow256 d0 d1 d2 d3
  have hx_lt : limbsVal [x0, x1, x2, x3] < 2 ^ 256 := limbsVal4_lt_pow256 x0 x1 x2 x3
  refine hk w3 ?_
  generalize limbsVal [d0, d1, d2, d3] = dv at hsum hd_lt
  generalize limbsVal [x0, x1, x2, x3] = xv at hsum hx_lt ⊢
  generalize (2 : Nat) ^ 256 = M at hsum hd_lt hx_lt hPlt
  clear h0 h1 h2 h3 hsub hp hP
  cases w3
  · change dv + P = xv + 0 * M at hsum
    exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => by omega⟩
  · change dv + P = xv + 1 * M at hsum
    exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- Void 3-pointer call helper `(out, pa, pb)`. -/
@[expose] public def fiatCallVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, Arg.var c, ())
    (fun _ => k)

/-- Void 2-pointer call helper `(out, pa)`. -/
@[expose] public def fiatCallVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, ())
    (fun _ => k)

/-! ## 3. Generic Binary & Unary Native ABIs, Domains, and Arena Helpers (`Exec.Abi` Rebase) -/

/-- Shared C ABI for binary `(out, pa, alen, pb, blen) -> rc` with `outBytes` scratch/output,
rebased definitionally onto `LeanQbe.T.Exec.NativeAbi.outBuf2`. -/
@[expose] public def fiatBinAbi (outBytes : Nat) : NativeAbi :=
  NativeAbi.outBuf2 outBytes outBytes

/-- Shared C ABI for unary `(out, pa, alen) -> rc` with `outBytes` scratch/output,
rebased definitionally onto `LeanQbe.T.Exec.NativeAbi.ofBufArgs`. -/
@[expose] public def fiatUnaryAbi (outBytes : Nat) : NativeAbi :=
  NativeAbi.ofBufArgs #[.scratchPtr outBytes (some outBytes), .roPtrLen]

/-- Arena domain for binary `n`-limb kernels. -/
@[expose] public def fiatBinDom (outBytes : Nat) : NativeDom :=
  nativeArenaDom (fiatBinAbi outBytes) maxNativeArenaBytes

/-- Arena domain for unary `n`-limb kernels. -/
@[expose] public def fiatUnaryDom (outBytes : Nat) : NativeDom :=
  nativeArenaDom (fiatUnaryAbi outBytes) maxNativeArenaBytes

public theorem fiatBinDom_ins_gt1 {outBytes : Nat} {ins : NativeInputs}
    (hdom : fiatBinDom outBytes ins = true) : 1 < ins.size := by
  unfold fiatBinDom nativeArenaDom at hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  simp [NativeAbi.wellFormed, fiatBinAbi, NativeAbi.outBuf2, NativeAbi.ofBufArgs,
    ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs] at hwf
  omega

public theorem fiatUnaryDom_ins_gt0 {outBytes : Nat} {ins : NativeInputs}
    (hdom : fiatUnaryDom outBytes ins = true) : 0 < ins.size := by
  unfold fiatUnaryDom nativeArenaDom at hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  simp [NativeAbi.wellFormed, fiatUnaryAbi, NativeAbi.ofBufArgs,
    ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs] at hwf
  omega

public theorem arena_unpack_2_1 {ins : NativeInputs} {outBytes : Nat}
    (hdom : fiatBinDom outBytes ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[outBytes])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest p2 b2,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧
      scrBufs = [(p2, b2)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      (∃ _ : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧
      b2 = List.replicate outBytes 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq ((List.replicate outBytes 0).At p2) ⋆
        arenaMem inRest) m := by
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, h1, h2, hl0, hl1, _, hidx, hb2, hm'⟩ :=
    Exec.arenaUnpack_2_1 (fiatBinDom_ins_gt1 hdom) (Exec.nativeArenaDom_sum_scratch hdom rfl)
      hin hscr hm
  exact ⟨p0, b0, p1, b1, inRest, p2, b2, h1, h2, hl0, hl1, hidx, hb2, hm'⟩

public theorem arena_unpack_1_1 {ins : NativeInputs} {outBytes : Nat}
    (hdom : fiatUnaryDom outBytes ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[outBytes])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 inRest p1 b1,
      inBufs = (p0, b0) :: inRest ∧
      scrBufs = [(p1, b1)] ∧
      b0.length ≤ maxNativeArenaBytes ∧
      (∃ _ : 0 < ins.size, b0 = ins[0]) ∧
      b1 = List.replicate outBytes 0 ∧
      (Eq (b0.At p0) ⋆ Eq ((List.replicate outBytes 0).At p1) ⋆ arenaMem inRest) m := by
  obtain ⟨p0, b0, inRest, p1, b1, h1, h2, hl0, _, hidx, hb1, hm'⟩ :=
    Exec.arenaUnpack_1_1 (fiatUnaryDom_ins_gt0 hdom) (Exec.nativeArenaDom_sum_scratch hdom rfl)
      hin hscr hm
  exact ⟨p0, b0, inRest, p1, b1, h1, h2, hl0, hidx, hb1, hm'⟩

public theorem arenaReadsOuts_single_at {m' : Mem 64} {p : BitVec 64} {b outBs : List UInt8}
    {R : Mem 64 → Prop} (houtLen : outBs.length ≤ 2 ^ 64)
    (hm' : (Eq (outBs.At p) ⋆ R) m') :
    ArenaReadsOuts m' [(p, b)] #[(0, outBs.length)] #[outBs] :=
  Exec.arenaReadsOuts_at houtLen hm'

public theorem bv64_ofNat_eq_iff {n target : Nat} (hn : n ≤ maxNativeArenaBytes)
    (ht : target < 2 ^ 64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 target ↔ n = target := by
  have hlt : n < 2 ^ 64 := by unfold maxNativeArenaBytes at hn; omega
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt ht] using this
  · intro h; subst h; rfl

public theorem fiatBinDom_sized (outBytes inBytes : Nat) (x y : SizedBytes)
    (hx : x.len = inBytes) (hy : y.len = inBytes)
    (hsum : inBytes + inBytes + outBytes ≤ maxNativeArenaBytes) :
    fiatBinDom outBytes (sizedInputs #[x, y]) = true := by
  rw [fiatBinDom, nativeArenaDom_sizedInputs]
  have hmsum : (#[x, y].toList.map SizedBytes.len).sum = inBytes + inBytes := by simp [hx, hy]
  have hsz : (#[x, y] : Array SizedBytes).size = 2 := rfl
  simp only [nativeArenaDomSized, fiatBinAbi, NativeAbi.outBuf2, NativeAbi.ofBufArgs,
    ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed, hmsum, hsz, Bool.and_eq_true, decide_eq_true_eq,
    List.all_cons, List.all_nil, List.sum_cons, List.sum_nil]
  simp
  omega

public theorem fiatUnaryDom_sized (outBytes inBytes : Nat) (x : SizedBytes)
    (hx : x.len = inBytes) (hsum : inBytes + outBytes ≤ maxNativeArenaBytes) :
    fiatUnaryDom outBytes (sizedInputs #[x]) = true := by
  rw [fiatUnaryDom, nativeArenaDom_sizedInputs]
  have hmsum : (#[x].toList.map SizedBytes.len).sum = inBytes := by simp [hx]
  have hsz : (#[x] : Array SizedBytes).size = 1 := rfl
  simp only [nativeArenaDomSized, fiatUnaryAbi, NativeAbi.ofBufArgs, ofBufArgsList,
    pushScratchSpec, NativeAbi.ofArgs, NativeAbi.wellFormed, NativeAbi.outsWellFormed, hmsum, hsz,
    Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, List.sum_cons, List.sum_nil]
  simp
  omega

/-! ## 4. Parametric Byte-Buffer Postconditions, Env Specs & String-Free Env Dispatcher -/

/-- Generic binary `n`-limb byte-buffer postcondition parameterized by limb count `n`,
input validity predicate `InPred` on decoded limbs, and output relation `Rel`. -/
@[expose] public def fiatBinPost (n : Nat) (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 8 * n ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 0#64 → obs.outs[0]! = List.replicate (8 * n) 0) ∧
    ((_ : 1 < ins.size) →
      (obs.rc = 1#64 ↔
        ins[0].length = 8 * n ∧ ins[1].length = 8 * n ∧
        InPred (decodeLimbs64 n ins[0]) ∧ InPred (decodeLimbs64 n ins[1]))) ∧
    (obs.rc = 1#64 → (_ : 1 < ins.size) →
      ins[0].length = 8 * n ∧ ins[1].length = 8 * n ∧
      InPred (decodeLimbs64 n ins[0]) ∧ InPred (decodeLimbs64 n ins[1]) ∧
      Rel (decodeLimbs64 n ins[0]) (decodeLimbs64 n ins[1]) (decodeLimbs64 n obs.outs[0]!))

/-- Generic unary `n`-limb byte-buffer postcondition parameterized by limb count `n`,
input validity predicate `InPred` on decoded limbs, and output relation `Rel`. -/
@[expose] public def fiatUnaryPost (n : Nat) (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 8 * n ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 0#64 → obs.outs[0]! = List.replicate (8 * n) 0) ∧
    ((_ : 0 < ins.size) →
      (obs.rc = 1#64 ↔ ins[0].length = 8 * n ∧ InPred (decodeLimbs64 n ins[0]))) ∧
    (obs.rc = 1#64 → (_ : 0 < ins.size) →
      ins[0].length = 8 * n ∧ InPred (decodeLimbs64 n ins[0]) ∧
      Rel (decodeLimbs64 n ins[0]) (decodeLimbs64 n obs.outs[0]!))

/-- Generic binary `n`-limb wrapper QBE environment specification parameterized by limb count `n`,
input validity predicate `InPred` on decoded limbs, and output relation `Rel`. -/
@[expose] public def fiatBinLimbsEnvSpec (n : Nat) (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate (8 * n) 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
        (rc = 1#64 ↔
          in0.length = 8 * n ∧ in1.length = 8 * n ∧
          InPred (decodeLimbs64 n in0) ∧ InPred (decodeLimbs64 n in1)) →
        (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n in1) (decodeLimbs64 n outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m'

/-- Generic unary `n`-limb wrapper QBE environment specification parameterized by limb count `n`,
input validity predicate `InPred` on decoded limbs, and output relation `Rel`. -/
@[expose] public def fiatUnaryLimbsEnvSpec (n : Nat) (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fun (out, pa, alen, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq ((List.replicate (8 * n) 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
        (rc = 1#64 ↔ in0.length = 8 * n ∧ InPred (decodeLimbs64 n in0)) →
        (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' → Q (rc, ()) m'

/-- String-matcher-free `Spec` lookup via boolean `==` comparisons (reduces by `rfl` on concrete
symbols without synthesizing string-literal matcher equations). -/
@[expose] public def lookupSpec {as rs : List Ty} (name : Sym) :
    List (Sym × Spec as rs) → Spec as rs
  | [] => fun _ _ _ _ => False
  | (k, s) :: rest => fun args m Q X =>
      cond (name == k) (s args m Q X) (lookupSpec name rest args m Q X)

/-- Signature-indexed contract environment builder for FiatCrypto native units (avoids per-module
string-literal matcher `.olean` bloat while reducing by `rfl` on concrete symbols). -/
@[expose] public def fiatNativeEnv
    (coreBin : List (Sym × Spec [i64, i64, i64] []))
    (coreUnary : List (Sym × Spec [i64, i64] []))
    (wrapBin : List (Sym × Spec [i64, i64, i64, i64, i64] [i64]))
    (wrapUnary : List (Sym × Spec [i64, i64, i64] [i64]))
    (core4 : List (Sym × Spec [i64, i64, i64, i64] []) := [])
    (wrap6 : List (Sym × Spec [i64, i64, i64, i64, i64, i64] [i64]) := []) : Env
  | name, [.bits 64, .bits 64, .bits 64], [] => lookupSpec name coreBin
  | name, [.bits 64, .bits 64], [] => lookupSpec name coreUnary
  | name, [.bits 64, .bits 64, .bits 64, .bits 64], [] => lookupSpec name core4
  | name, [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => lookupSpec name wrapBin
  | name, [.bits 64, .bits 64, .bits 64], [.bits 64] => lookupSpec name wrapUnary
  | name, [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      lookupSpec name wrap6
  | _, _, _ => fun _ _ _ _ => False

/-! ## 5. Shared `n`-Limb Wrapper Bodies, Unified WP Proofs & `QbeCallSpec` Builders -/

/-- Generic guarded binary `n`-limb wrapper checking `alen = 8 * n`, `blen = 8 * n`, and
`guard pa` / `guard pb`, then invoking `callee(out, pa, pb)`. -/
@[expose] public def fiatBinGuardLimbsBody (n : Nat) (callee : Sym)
    (guard : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      V i64 → (Arg V .bool → Expr V L rs) → Expr V L rs) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm (BitVec.ofNat 64 (8 * n)), ())) fun (oka, ()) =>
    .jnz (.var oka)
      (.let_ (Op.mk (OpCode.eq i64) (.var blen, .imm (BitVec.ofNat 64 (8 * n)), ()))
        fun (okb, ()) =>
       .jnz (.var okb)
         (guard pa fun ba =>
          .jnz ba
            (guard pb fun bb =>
             .jnz bb
               (fiatCallVoid3K callee out pa pb (.ret (.imm 1#64, ())))
               (.ret (.imm 0#64, ())))
            (.ret (.imm 0#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic guarded unary `n`-limb wrapper checking `alen = 8 * n` and `guard pa`,
then invoking `callee(out, pa)`. -/
@[expose] public def fiatUnaryGuardLimbsBody (n : Nat) (callee : Sym)
    (guard : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      V i64 → (Arg V .bool → Expr V L rs) → Expr V L rs) :
    Func [i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm (BitVec.ofNat 64 (8 * n)), ())) fun (oka, ()) =>
    .jnz (.var oka)
      (guard pa fun ba =>
       .jnz ba
         (fiatCallVoid2K callee out pa (.ret (.imm 1#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic length-only binary `n`-limb wrapper checking `alen = 8 * n` and `blen = 8 * n`,
then invoking `callee(out, pa, pb)`. -/
@[expose] public def fiatBinLenLimbsBody (n : Nat) (callee : Sym) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm (BitVec.ofNat 64 (8 * n)), ())) fun (oka, ()) =>
    .jnz (.var oka)
      (.let_ (Op.mk (OpCode.eq i64) (.var blen, .imm (BitVec.ofNat 64 (8 * n)), ()))
        fun (okb, ()) =>
       .jnz (.var okb)
         (fiatCallVoid3K callee out pa pb (.ret (.imm 1#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic length-only unary `n`-limb wrapper checking `alen = 8 * n`,
then invoking `callee(out, pa)`. -/
@[expose] public def fiatUnaryLenLimbsBody (n : Nat) (callee : Sym) :
    Func [i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm (BitVec.ofNat 64 (8 * n)), ())) fun (oka, ()) =>
    .jnz (.var oka)
      (fiatCallVoid2K callee out pa (.ret (.imm 1#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic binary `n`-limb wrapper checking `alen = 8 * n`, `blen = 8 * n`, and per-limb
`checkLimbsBoundsK his`, then invoking `callee(out, pa, pb)`. -/
@[expose] public def fiatBinBoundsLimbsBody (n : Nat) (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fiatBinGuardLimbsBody n callee fun p k =>
    loadNK n p fun xs => checkLimbsBoundsK his xs fun b => k (.var b)

/-- Generic unary `n`-limb wrapper checking `alen = 8 * n` and per-limb `checkLimbsBoundsK his`,
then invoking `callee(out, pa)`. -/
@[expose] public def fiatUnaryBoundsLimbsBody (n : Nat) (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64] [i64] :=
  fiatUnaryGuardLimbsBody n callee fun p k =>
    loadNK n p fun xs => checkLimbsBoundsK his xs fun b => k (.var b)

/-- Generic binary `n`-limb wrapper checking `alen = 8 * n`, `blen = 8 * n`, and uniform per-limb
`checkLimbsLeK inHi`, then invoking `callee(out, pa, pb)`. -/
@[expose] public def fiatBinLeLimbsBody (n : Nat) (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fiatBinGuardLimbsBody n callee fun p k =>
    loadNK n p fun xs => checkLimbsLeK inHi xs fun b => k (.var b)

/-- Generic unary `n`-limb wrapper checking `alen = 8 * n` and uniform per-limb
`checkLimbsLeK inHi`, then invoking `callee(out, pa)`. -/
@[expose] public def fiatUnaryLeLimbsBody (n : Nat) (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64] [i64] :=
  fiatUnaryGuardLimbsBody n callee fun p k =>
    loadNK n p fun xs => checkLimbsLeK inHi xs fun b => k (.var b)

/-- Generic binary 4-limb `< P` wrapper checking `alen = 32`, `blen = 32`, and `ltLimbs4K`. -/
@[expose] public def fiatBinLt4LimbsBody (c0 c1 c2 c3 : BitVec 64) (callee : Sym) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fiatBinGuardLimbsBody 4 callee fun p k =>
    load4K p fun a0 a1 a2 a3 => ltLimbs4K c0 c1 c2 c3 a0 a1 a2 a3 fun w => k (.var w)

/-- Generic unary 4-limb `< P` wrapper checking `alen = 32` and `ltLimbs4K`. -/
@[expose] public def fiatUnaryLt4LimbsBody (c0 c1 c2 c3 : BitVec 64) (callee : Sym) :
    Func [i64, i64, i64] [i64] :=
  fiatUnaryGuardLimbsBody 4 callee fun p k =>
    load4K p fun a0 a1 a2 a3 => ltLimbs4K c0 c1 c2 c3 a0 a1 a2 a3 fun w => k (.var w)

private theorem fiatBinCall_wp_aux {Γ : Env} {n : Nat} (hn : 8 * n < 2 ^ 64) {callee : Sym}
    {InPred : List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hCallee : ∀ args m Q,
      binDisjointSpec n (fun as bs => InPred as ∧ InPred bs) Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64, i64] [] args m Q (fun _ _ _ _ => False))
    {out pa pb : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 in1 : List UInt8} {R : Mem 64 → Prop}
    (hlen0 : in0.length = 8 * n) (hlen1 : in1.length = 8 * n)
    (hAtA : Eq (in0.At pa) = array64 pa (decodeLimbs64 n in0))
    (hAtB : Eq (in1.At pb) = array64 pb (decodeLimbs64 n in1))
    (hm' : (array64 out (List.replicate n 0#64) ⋆ array64 pa (decodeLimbs64 n in0) ⋆
      array64 pb (decodeLimbs64 n in1) ⋆ R) m)
    (hboundA : InPred (decodeLimbs64 n in0)) (hboundB : InPred (decodeLimbs64 n in1))
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
      (rc = 1#64 ↔ in0.length = 8 * n ∧ in1.length = 8 * n ∧
        InPred (decodeLimbs64 n in0) ∧ InPred (decodeLimbs64 n in1)) →
      (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n in1) (decodeLimbs64 n outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X (fiatCallVoid3K callee out pa pb (.ret (.imm 1#64, ()))) m := by
  dsimp only [fiatCallVoid3K, wp, vals, Arg.val]
  refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, pb, ()) m _
    ⟨decodeLimbs64 n in0, decodeLimbs64 n in1, List.replicate n 0#64, R,
      decodeLimbs64_length n in0, decodeLimbs64_length n in1, List.length_replicate,
      ⟨hboundA, hboundB⟩, hm', fun rs m' hrs hrel hm'' => ?_⟩,
    fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
  have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
    array64_eq_bytes64_At out rs (by omega)
  have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
    rw [← hAtRs, hAtA, hAtB]; exact sep_ac hm''
  have hdec : decodeLimbs64 n (bytes64 rs) = rs := by
    simpa [hrs] using decodeLimbs64_bytes64 rs
  exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
    (fun h => absurd h (by decide))
    ⟨fun _ => ⟨hlen0, hlen1, hboundA, hboundB⟩, fun _ => rfl⟩
    (fun _ => hdec.symm ▸ hrel) hmOut

private theorem fiatUnaryCall_wp_aux {Γ : Env} {n : Nat} (hn : 8 * n < 2 ^ 64) {callee : Sym}
    {InPred : List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hCallee : ∀ args m Q,
      unaryDisjointSpec n InPred Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64] [] args m Q (fun _ _ _ _ => False))
    {out pa : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 : List UInt8} {R : Mem 64 → Prop}
    (hlen0 : in0.length = 8 * n)
    (hAtA : Eq (in0.At pa) = array64 pa (decodeLimbs64 n in0))
    (hm' : (array64 out (List.replicate n 0#64) ⋆ array64 pa (decodeLimbs64 n in0) ⋆ R) m)
    (hboundA : InPred (decodeLimbs64 n in0))
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
      (rc = 1#64 ↔ in0.length = 8 * n ∧ InPred (decodeLimbs64 n in0)) →
      (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X (fiatCallVoid2K callee out pa (.ret (.imm 1#64, ()))) m := by
  dsimp only [fiatCallVoid2K, wp, vals, Arg.val]
  refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, ()) m _
    ⟨decodeLimbs64 n in0, List.replicate n 0#64, R,
      decodeLimbs64_length n in0, List.length_replicate,
      hboundA, hm', fun rs m' hrs hrel hm'' => ?_⟩,
    fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
  have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
    array64_eq_bytes64_At out rs (by omega)
  have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ R) m' := by
    rw [← hAtRs, hAtA]; exact sep_ac hm''
  have hdec : decodeLimbs64 n (bytes64 rs) = rs := by
    simpa [hrs] using decodeLimbs64_bytes64 rs
  exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
    (fun h => absurd h (by decide)) ⟨fun _ => ⟨hlen0, hboundA⟩, fun _ => rfl⟩
    (fun _ => hdec.symm ▸ hrel) hmOut

private theorem eq_At_zero_array64 (out : BitVec 64) (n : Nat) (hn : 8 * n ≤ 2 ^ 64) :
    Eq ((List.replicate (8 * n) 0).At out) = array64 out (List.replicate n 0#64) := by
  rw [array64_eq_bytes64_At out (List.replicate n 0#64) (by simp; exact hn),
    bytes64_replicate_zero]

private theorem zero_ne_one64 : (0#64 : BitVec 64) ≠ 1#64 := by decide

private theorem fiatBin_reject {n : Nat} {out pa pb : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {in0 in1 : List UInt8} {R : Mem 64 → Prop} {InPred : List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hm : (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate (8 * n) 0).At out) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
      (rc = 1#64 ↔ in0.length = 8 * n ∧ in1.length = 8 * n ∧
        InPred (decodeLimbs64 n in0) ∧ InPred (decodeLimbs64 n in1)) →
      (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n in1) (decodeLimbs64 n outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m')
    (hfail : ¬ (in0.length = 8 * n ∧ in1.length = 8 * n ∧
      InPred (decodeLimbs64 n in0) ∧ InPred (decodeLimbs64 n in1))) :
    Q (0#64, ()) m :=
  hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
    ⟨fun h => absurd h zero_ne_one64, fun h => absurd h hfail⟩
    (fun h => absurd h zero_ne_one64) (sep_ac hm)

private theorem fiatUnary_reject {n : Nat} {out pa : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {in0 : List UInt8} {R : Mem 64 → Prop} {InPred : List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hm : (Eq (in0.At pa) ⋆ Eq ((List.replicate (8 * n) 0).At out) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
      (rc = 1#64 ↔ in0.length = 8 * n ∧ InPred (decodeLimbs64 n in0)) →
      (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' → Q (rc, ()) m')
    (hfail : ¬ (in0.length = 8 * n ∧ InPred (decodeLimbs64 n in0))) :
    Q (0#64, ()) m :=
  hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
    ⟨fun h => absurd h zero_ne_one64, fun h => absurd h hfail⟩
    (fun h => absurd h zero_ne_one64) (sep_ac hm)

/-- Master WP theorem for any guarded binary `n`-limb wrapper (`fiatBinGuardLimbsBody`) directly
against `fiatBinLimbsEnvSpec`. -/
public theorem fiatBinGuardLimbs_wp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (guard : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      V i64 → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (InPred : List (BitVec 64) → Prop)
    (hGuard : ∀ {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
      {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
      (k : Arg Val .bool → Expr Val Cont rs),
      xs.length = n → (array64 p xs ⋆ R) m →
      (∀ w : Arg Val .bool, (w.val = true ↔ InPred xs) → wp Γ Q X (k w) m) →
      wp Γ Q X (guard p k) m)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      binDisjointSpec n (fun as bs => InPred as ∧ InPred bs) Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatBinLimbsEnvSpec n InPred Rel args m Q X →
      Func.wp Γ (fiatBinGuardLimbsBody n callee guard) args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, fiatBinGuardLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => fiatBin_reject hm hQ
    (fun ⟨h, _⟩ => hoka ((bv64_ofNat_eq_iff hle0 hn).mpr h))⟩
  have hlen0 : in0.length = 8 * n := (bv64_ofNat_eq_iff hle0 hn).mp hoka
  refine ⟨fun hokb => ?_, fun hokb => fiatBin_reject hm hQ
    (fun ⟨_, h, _⟩ => hokb ((bv64_ofNat_eq_iff hle1 hn).mpr h))⟩
  have hlen1 : in1.length = 8 * n := (bv64_ofNat_eq_iff hle1 hn).mp hokb
  have hAtA := eq_At_to_array64_n (p := pa) n (Nat.le_of_lt hn) hlen0
  have hAtB := eq_At_to_array64_n (p := pb) n (Nat.le_of_lt hn) hlen1
  have hAtOut := eq_At_zero_array64 out n (Nat.le_of_lt hn)
  have hm' : (array64 out (List.replicate n 0#64) ⋆ array64 pa (decodeLimbs64 n in0) ⋆
      array64 pb (decodeLimbs64 n in1) ⋆ R) m := by
    rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
  refine hGuard (R := array64 out (List.replicate n 0#64) ⋆
      array64 pb (decodeLimbs64 n in1) ⋆ R) _
    (decodeLimbs64_length n in0) (sep_ac hm') fun wA hwA => ?_
  dsimp only [wp]
  refine ⟨fun hbaT => ?_, fun hbaF => fiatBin_reject hm hQ
    (fun ⟨_, _, h, _⟩ => Bool.false_ne_true (hbaF.symm.trans (hwA.mpr h)))⟩
  refine hGuard (R := array64 out (List.replicate n 0#64) ⋆
      array64 pa (decodeLimbs64 n in0) ⋆ R) _
    (decodeLimbs64_length n in1) (sep_ac hm') fun wB hwB => ?_
  dsimp only [wp]
  exact ⟨fun hbbT => fiatBinCall_wp_aux hn hCallee hlen0 hlen1 hAtA hAtB hm'
      (hwA.mp hbaT) (hwB.mp hbbT) hQ,
    fun hbbF => fiatBin_reject hm hQ
      (fun ⟨_, _, _, h⟩ => Bool.false_ne_true (hbbF.symm.trans (hwB.mpr h)))⟩

/-- Master WP theorem for any guarded unary `n`-limb wrapper (`fiatUnaryGuardLimbsBody`) directly
against `fiatUnaryLimbsEnvSpec`. -/
public theorem fiatUnaryGuardLimbs_wp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (guard : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      V i64 → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (InPred : List (BitVec 64) → Prop)
    (hGuard : ∀ {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
      {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
      (k : Arg Val .bool → Expr Val Cont rs),
      xs.length = n → (array64 p xs ⋆ R) m →
      (∀ w : Arg Val .bool, (w.val = true ↔ InPred xs) → wp Γ Q X (k w) m) →
      wp Γ Q X (guard p k) m)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      unaryDisjointSpec n InPred Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatUnaryLimbsEnvSpec n InPred Rel args m Q X →
      Func.wp Γ (fiatUnaryGuardLimbsBody n callee guard) args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, rfl, hQ⟩
  dsimp only [Func.wp, fiatUnaryGuardLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => fiatUnary_reject hm hQ
    (fun ⟨h, _⟩ => hoka ((bv64_ofNat_eq_iff hle0 hn).mpr h))⟩
  have hlen0 : in0.length = 8 * n := (bv64_ofNat_eq_iff hle0 hn).mp hoka
  have hAtA := eq_At_to_array64_n (p := pa) n (Nat.le_of_lt hn) hlen0
  have hAtOut := eq_At_zero_array64 out n (Nat.le_of_lt hn)
  have hm' : (array64 out (List.replicate n 0#64) ⋆ array64 pa (decodeLimbs64 n in0) ⋆ R) m := by
    rw [← hAtA, ← hAtOut]; exact sep_ac hm
  refine hGuard (R := array64 out (List.replicate n 0#64) ⋆ R) _
    (decodeLimbs64_length n in0) (sep_ac hm') fun wA hwA => ?_
  dsimp only [wp]
  exact ⟨fun hbaT => fiatUnaryCall_wp_aux hn hCallee hlen0 hAtA hm' (hwA.mp hbaT) hQ,
    fun hbaF => fiatUnary_reject hm hQ
      (fun ⟨_, h⟩ => Bool.false_ne_true (hbaF.symm.trans (hwA.mpr h)))⟩

/-- WP theorem for length-only binary `n`-limb wrappers (`fiatBinLenLimbsBody`). -/
public theorem fiatBinLenLimbs_wp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      binDisjointSpec n (fun _ _ => True) Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatBinLimbsEnvSpec n (fun _ => True) Rel args m Q X →
      Func.wp Γ (fiatBinLenLimbsBody n callee) args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, fiatBinLenLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => fiatBin_reject (InPred := fun _ => True) hm hQ
    (fun ⟨h, _⟩ => hoka ((bv64_ofNat_eq_iff hle0 hn).mpr h))⟩
  have hlen0 : in0.length = 8 * n := (bv64_ofNat_eq_iff hle0 hn).mp hoka
  refine ⟨fun hokb => ?_, fun hokb => fiatBin_reject (InPred := fun _ => True) hm hQ
    (fun ⟨_, h, _⟩ => hokb ((bv64_ofNat_eq_iff hle1 hn).mpr h))⟩
  have hlen1 : in1.length = 8 * n := (bv64_ofNat_eq_iff hle1 hn).mp hokb
  have hAtA := eq_At_to_array64_n (p := pa) n (Nat.le_of_lt hn) hlen0
  have hAtB := eq_At_to_array64_n (p := pb) n (Nat.le_of_lt hn) hlen1
  have hAtOut := eq_At_zero_array64 out n (Nat.le_of_lt hn)
  have hm' : (array64 out (List.replicate n 0#64) ⋆ array64 pa (decodeLimbs64 n in0) ⋆
      array64 pb (decodeLimbs64 n in1) ⋆ R) m := by
    rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
  exact fiatBinCall_wp_aux (InPred := fun _ => True) hn
    (by
      rintro args m Q ⟨as, bs, out0, R, has, hbs, ho, _, hm0, hk⟩
      exact hCallee args m Q ⟨as, bs, out0, R, has, hbs, ho, trivial, hm0, hk⟩)
    hlen0 hlen1 hAtA hAtB hm' trivial trivial hQ

/-- WP theorem for length-only unary `n`-limb wrappers (`fiatUnaryLenLimbsBody`). -/
public theorem fiatUnaryLenLimbs_wp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      unaryDisjointSpec n (fun _ => True) Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatUnaryLimbsEnvSpec n (fun _ => True) Rel args m Q X →
      Func.wp Γ (fiatUnaryLenLimbsBody n callee) args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, rfl, hQ⟩
  dsimp only [Func.wp, fiatUnaryLenLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => fiatUnary_reject (InPred := fun _ => True) hm hQ
    (fun ⟨h, _⟩ => hoka ((bv64_ofNat_eq_iff hle0 hn).mpr h))⟩
  have hlen0 : in0.length = 8 * n := (bv64_ofNat_eq_iff hle0 hn).mp hoka
  have hAtA := eq_At_to_array64_n (p := pa) n (Nat.le_of_lt hn) hlen0
  have hAtOut := eq_At_zero_array64 out n (Nat.le_of_lt hn)
  have hm' : (array64 out (List.replicate n 0#64) ⋆ array64 pa (decodeLimbs64 n in0) ⋆ R) m := by
    rw [← hAtA, ← hAtOut]; exact sep_ac hm
  exact fiatUnaryCall_wp_aux (InPred := fun _ => True) hn hCallee hlen0 hAtA hm' trivial hQ

/-- `fiatBinLimbsEnvSpec`-level WP for per-limb bounded binary `n`-limb wrappers. -/
public theorem fiatBinBoundsLimbs_envWp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (his : List (BitVec 64)) (hhisLen : his.length = n)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = n),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      binDisjointSpec n (fun as bs => InPred as ∧ InPred bs) Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatBinLimbsEnvSpec n InPred Rel args m Q X →
      Func.wp Γ (fiatBinBoundsLimbsBody n callee his) args m Q X :=
  fiatBinGuardLimbs_wp Γ n hn callee _ InPred
    (fun _ hlen hm hk => loadNK_spec hlen hm <|
      checkLimbsBoundsK_spec his _ _ (by omega) fun b hb => hk (.var b) (hb.trans (hPred _ hlen)))
    Rel hCallee

/-- `fiatUnaryLimbsEnvSpec`-level WP for per-limb bounded unary `n`-limb wrappers. -/
public theorem fiatUnaryBoundsLimbs_envWp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (his : List (BitVec 64)) (hhisLen : his.length = n)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = n),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      unaryDisjointSpec n InPred Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatUnaryLimbsEnvSpec n InPred Rel args m Q X →
      Func.wp Γ (fiatUnaryBoundsLimbsBody n callee his) args m Q X :=
  fiatUnaryGuardLimbs_wp Γ n hn callee _ InPred
    (fun _ hlen hm hk => loadNK_spec hlen hm <|
      checkLimbsBoundsK_spec his _ _ (by omega) fun b hb => hk (.var b) (hb.trans (hPred _ hlen)))
    Rel hCallee

/-- `fiatBinLimbsEnvSpec`-level WP for uniform-bound binary `n`-limb wrappers. -/
public theorem fiatBinLeLimbs_envWp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (inHiBV : BitVec 64) (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs, xs.length = n → ((∀ x ∈ xs, x.toNat ≤ inHiBV.toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      binDisjointSpec n (fun as bs => InPred as ∧ InPred bs) Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatBinLimbsEnvSpec n InPred Rel args m Q X →
      Func.wp Γ (fiatBinLeLimbsBody n callee inHiBV) args m Q X :=
  fiatBinGuardLimbs_wp Γ n hn callee _ InPred
    (fun _ hlen hm hk => loadNK_spec hlen hm <|
      checkLimbsLeK_spec inHiBV _ _ fun b hb => hk (.var b) (hb.trans (hPred _ hlen)))
    Rel hCallee

/-- `fiatUnaryLimbsEnvSpec`-level WP for uniform-bound unary `n`-limb wrappers. -/
public theorem fiatUnaryLeLimbs_envWp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (inHiBV : BitVec 64) (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs, xs.length = n → ((∀ x ∈ xs, x.toNat ≤ inHiBV.toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      unaryDisjointSpec n InPred Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatUnaryLimbsEnvSpec n InPred Rel args m Q X →
      Func.wp Γ (fiatUnaryLeLimbsBody n callee inHiBV) args m Q X :=
  fiatUnaryGuardLimbs_wp Γ n hn callee _ InPred
    (fun _ hlen hm hk => loadNK_spec hlen hm <|
      checkLimbsLeK_spec inHiBV _ _ fun b hb => hk (.var b) (hb.trans (hPred _ hlen)))
    Rel hCallee

/-- `fiatBinLimbsEnvSpec`-level WP for 4-limb `< P` binary wrappers. -/
public theorem fiatBinLt4Limbs_envWp (Γ : Env) {c0 c1 c2 c3 : BitVec 64} {P : Nat}
    (hP : limbsVal [c0, c1, c2, c3] = P) (callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      binDisjointSpec 4 (fun as bs => limbsVal as < P ∧ limbsVal bs < P) Rel args m Q
        (fun _ _ _ _ => False) →
      Γ callee [i64, i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatBinLimbsEnvSpec 4 (fun xs => limbsVal xs < P) Rel args m Q X →
      Func.wp Γ (fiatBinLt4LimbsBody c0 c1 c2 c3 callee) args m Q X :=
  fiatBinGuardLimbs_wp Γ 4 (by decide) callee _ (fun xs => limbsVal xs < P)
    (fun _ hlen hm hk => by
      obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hlen
      exact load4K_spec x0 x1 x2 x3 hm <|
        ltLimbs4K_spec hP x0 x1 x2 x3 _ fun w hw => hk (.var w) hw)
    Rel hCallee

/-- `fiatUnaryLimbsEnvSpec`-level WP for 4-limb `< P` unary wrappers. -/
public theorem fiatUnaryLt4Limbs_envWp (Γ : Env) {c0 c1 c2 c3 : BitVec 64} {P : Nat}
    (hP : limbsVal [c0, c1, c2, c3] = P) (callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q,
      unaryDisjointSpec 4 (fun as => limbsVal as < P) Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, fiatUnaryLimbsEnvSpec 4 (fun xs => limbsVal xs < P) Rel args m Q X →
      Func.wp Γ (fiatUnaryLt4LimbsBody c0 c1 c2 c3 callee) args m Q X :=
  fiatUnaryGuardLimbs_wp Γ 4 (by decide) callee _ (fun xs => limbsVal xs < P)
    (fun _ hlen hm hk => by
      obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hlen
      exact load4K_spec x0 x1 x2 x3 hm <|
        ltLimbs4K_spec hP x0 x1 x2 x3 _ fun w hw => hk (.var w) hw)
    Rel hCallee

public theorem fiatBinBoundsLimbs_wp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (his : List (BitVec 64)) (hhisLen : his.length = n)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = n),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      binDisjointSpec n (fun as bs => InPred as ∧ InPred bs) Rel args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X)
    {out pa alen pb blen : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 in1 : List UInt8} {R : Mem 64 → Prop}
    (hle0 : in0.length ≤ maxNativeArenaBytes) (hle1 : in1.length ≤ maxNativeArenaBytes)
    (hm : (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate (8 * n) 0).At out) ⋆ R) m)
    (halen : alen = BitVec.ofNat 64 in0.length) (hblen : blen = BitVec.ofNat 64 in1.length)
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
      (rc = 1#64 ↔ in0.length = 8 * n ∧ in1.length = 8 * n ∧
        InPred (decodeLimbs64 n in0) ∧ InPred (decodeLimbs64 n in1)) →
      (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n in1) (decodeLimbs64 n outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m') :
    Func.wp Γ (fiatBinBoundsLimbsBody n callee his) (out, pa, alen, pb, blen, ()) m Q X :=
  fiatBinBoundsLimbs_envWp Γ n hn callee his hhisLen InPred hPred Rel
    (fun args m0 Q0 => hCallee args m0 Q0 _) _ m Q X
    ⟨in0, in1, R, hle0, hle1, hm, halen, hblen, hQ⟩

public theorem fiatUnaryBoundsLimbs_wp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (his : List (BitVec 64)) (hhisLen : his.length = n)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = n),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec n InPred Rel args m Q X → Γ callee [i64, i64] [] args m Q X)
    {out pa alen : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 : List UInt8} {R : Mem 64 → Prop}
    (hle0 : in0.length ≤ maxNativeArenaBytes)
    (hm : (Eq (in0.At pa) ⋆ Eq ((List.replicate (8 * n) 0).At out) ⋆ R) m)
    (halen : alen = BitVec.ofNat 64 in0.length)
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
      (rc = 1#64 ↔ in0.length = 8 * n ∧ InPred (decodeLimbs64 n in0)) →
      (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' → Q (rc, ()) m') :
    Func.wp Γ (fiatUnaryBoundsLimbsBody n callee his) (out, pa, alen, ()) m Q X :=
  fiatUnaryBoundsLimbs_envWp Γ n hn callee his hhisLen InPred hPred Rel
    (fun args m0 Q0 => hCallee args m0 Q0 _) _ m Q X
    ⟨in0, R, hle0, hm, halen, hQ⟩

public theorem fiatBinLeLimbs_wp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (inHiBV : BitVec 64) (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs, xs.length = n → ((∀ x ∈ xs, x.toNat ≤ inHiBV.toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      binDisjointSpec n (fun as bs => InPred as ∧ InPred bs) Rel args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X)
    {out pa alen pb blen : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 in1 : List UInt8} {R : Mem 64 → Prop}
    (hle0 : in0.length ≤ maxNativeArenaBytes) (hle1 : in1.length ≤ maxNativeArenaBytes)
    (hm : (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate (8 * n) 0).At out) ⋆ R) m)
    (halen : alen = BitVec.ofNat 64 in0.length) (hblen : blen = BitVec.ofNat 64 in1.length)
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
      (rc = 1#64 ↔ in0.length = 8 * n ∧ in1.length = 8 * n ∧
        InPred (decodeLimbs64 n in0) ∧ InPred (decodeLimbs64 n in1)) →
      (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n in1) (decodeLimbs64 n outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m') :
    Func.wp Γ (fiatBinLeLimbsBody n callee inHiBV) (out, pa, alen, pb, blen, ()) m Q X :=
  fiatBinLeLimbs_envWp Γ n hn callee inHiBV InPred hPred Rel
    (fun args m0 Q0 => hCallee args m0 Q0 _) _ m Q X
    ⟨in0, in1, R, hle0, hle1, hm, halen, hblen, hQ⟩

public theorem fiatUnaryLeLimbs_wp (Γ : Env) (n : Nat) (hn : 8 * n < 2 ^ 64) (callee : Sym)
    (inHiBV : BitVec 64) (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs, xs.length = n → ((∀ x ∈ xs, x.toNat ≤ inHiBV.toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec n InPred Rel args m Q X → Γ callee [i64, i64] [] args m Q X)
    {out pa alen : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 : List UInt8} {R : Mem 64 → Prop}
    (hle0 : in0.length ≤ maxNativeArenaBytes)
    (hm : (Eq (in0.At pa) ⋆ Eq ((List.replicate (8 * n) 0).At out) ⋆ R) m)
    (halen : alen = BitVec.ofNat 64 in0.length)
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 8 * n → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate (8 * n) 0) →
      (rc = 1#64 ↔ in0.length = 8 * n ∧ InPred (decodeLimbs64 n in0)) →
      (rc = 1#64 → Rel (decodeLimbs64 n in0) (decodeLimbs64 n outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' → Q (rc, ()) m') :
    Func.wp Γ (fiatUnaryLeLimbsBody n callee inHiBV) (out, pa, alen, ()) m Q X :=
  fiatUnaryLeLimbs_envWp Γ n hn callee inHiBV InPred hPred Rel
    (fun args m0 Q0 => hCallee args m0 Q0 _) _ m Q X
    ⟨in0, R, hle0, hm, halen, hQ⟩

public theorem fiatBinLt4Limbs_wp (Γ : Env) {c0 c1 c2 c3 : BitVec 64} {P : Nat}
    (hP : limbsVal [c0, c1, c2, c3] = P) (callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ (as bs out0 : List (BitVec 64)) (R : Mem 64 → Prop) (out pa pb : BitVec 64)
      (m : Mem 64) (Q : Post []),
      as.length = 4 → bs.length = 4 → out0.length = 4 →
      limbsVal as < P → limbsVal bs < P →
      (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m →
      (∀ (rs : List (BitVec 64)) m', rs.length = 4 → Rel as bs rs →
        (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m' → Q () m') →
      Γ callee [i64, i64, i64] [] (out, pa, pb, ()) m Q (fun _ _ _ _ => False))
    {out pa alen pb blen : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 in1 : List UInt8} {R : Mem 64 → Prop}
    (hle0 : in0.length ≤ maxNativeArenaBytes) (hle1 : in1.length ≤ maxNativeArenaBytes)
    (hm : (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m)
    (halen : alen = BitVec.ofNat 64 in0.length) (hblen : blen = BitVec.ofNat 64 in1.length)
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 32 → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate 32 0) →
      (rc = 1#64 ↔
        in0.length = 32 ∧ in1.length = 32 ∧ littleEndian in0 < P ∧ littleEndian in1 < P) →
      (rc = 1#64 → Rel (decodeLimbs64 4 in0) (decodeLimbs64 4 in1) (decodeLimbs64 4 outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m') :
    Func.wp Γ (fiatBinLt4LimbsBody c0 c1 c2 c3 callee) (out, pa, alen, pb, blen, ()) m Q X := by
  refine fiatBinLt4Limbs_envWp Γ hP callee Rel ?_ _ m Q X
    ⟨in0, in1, R, hle0, hle1, hm, halen, hblen, ?_⟩
  · rintro ⟨o, a, b, ⟨⟩⟩ m0 Q0 ⟨as, bs, out0, R0, has, hbs, ho, ⟨ha, hb⟩, hm0, hk⟩
    exact hCallee as bs out0 R0 o a b m0 Q0 has hbs ho ha hb hm0 hk
  · intro rc outBs m' hlen h01 h0eq hiff hrel hmOut
    refine hQ rc outBs m' hlen h01 h0eq (hiff.trans ⟨?_, ?_⟩) hrel hmOut
    · rintro ⟨h0, h1, ha, hb⟩
      exact ⟨h0, h1, limbsVal_decodeLimbs64 (n := 4) h0 ▸ ha,
        limbsVal_decodeLimbs64 (n := 4) h1 ▸ hb⟩
    · rintro ⟨h0, h1, ha, hb⟩
      exact ⟨h0, h1,
        Eq.mp (congrArg (· < P) (limbsVal_decodeLimbs64 (n := 4) h0).symm) ha,
        Eq.mp (congrArg (· < P) (limbsVal_decodeLimbs64 (n := 4) h1).symm) hb⟩

public theorem fiatUnaryLt4Limbs_wp (Γ : Env) {c0 c1 c2 c3 : BitVec 64} {P : Nat}
    (hP : limbsVal [c0, c1, c2, c3] = P) (callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ (as out0 : List (BitVec 64)) (R : Mem 64 → Prop) (out pa : BitVec 64)
      (m : Mem 64) (Q : Post []),
      as.length = 4 → out0.length = 4 → limbsVal as < P →
      (array64 out out0 ⋆ array64 pa as ⋆ R) m →
      (∀ (rs : List (BitVec 64)) m', rs.length = 4 → Rel as rs →
        (array64 out rs ⋆ array64 pa as ⋆ R) m' → Q () m') →
      Γ callee [i64, i64] [] (out, pa, ()) m Q (fun _ _ _ _ => False))
    {out pa alen : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 : List UInt8} {R : Mem 64 → Prop}
    (hle0 : in0.length ≤ maxNativeArenaBytes)
    (hm : (Eq (in0.At pa) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m)
    (halen : alen = BitVec.ofNat 64 in0.length)
    (hQ : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = 32 → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → outBs = List.replicate 32 0) →
      (rc = 1#64 ↔ in0.length = 32 ∧ littleEndian in0 < P) →
      (rc = 1#64 → Rel (decodeLimbs64 4 in0) (decodeLimbs64 4 outBs)) →
      (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' → Q (rc, ()) m') :
    Func.wp Γ (fiatUnaryLt4LimbsBody c0 c1 c2 c3 callee) (out, pa, alen, ()) m Q X := by
  refine fiatUnaryLt4Limbs_envWp Γ hP callee Rel ?_ _ m Q X
    ⟨in0, R, hle0, hm, halen, ?_⟩
  · rintro ⟨o, a, ⟨⟩⟩ m0 Q0 ⟨as, out0, R0, has, ho, ha, hm0, hk⟩
    exact hCallee as out0 R0 o a m0 Q0 has ho ha hm0 hk
  · intro rc outBs m' hlen h01 h0eq hiff hrel hmOut
    refine hQ rc outBs m' hlen h01 h0eq (hiff.trans ⟨?_, ?_⟩) hrel hmOut
    · rintro ⟨h0, ha⟩
      exact ⟨h0, limbsVal_decodeLimbs64 (n := 4) h0 ▸ ha⟩
    · rintro ⟨h0, ha⟩
      exact ⟨h0, Eq.mp (congrArg (· < P) (limbsVal_decodeLimbs64 (n := 4) h0).symm) ha⟩

/-- Build `QbeCallSpec` for any binary `fiatBinAbi outBytes` wrapper via
`Exec.QbeCallSpec.ofOutBuf2`. -/
public theorem fiatBinCallSpec {U : QbeUnit} {fn : Sym} {outBytes : Nat} {post : NativePost}
    {body : Func [i64, i64, i64, i64, i64] [i64]}
    (hmem : (⟨fn, [i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hwp : ∀ {ins : NativeInputs} (_ : 1 < ins.size) (p0 p1 ps : BitVec 64)
      (R : Mem 64 → Prop) (m : Mem 64),
      (ins[0]).length ≤ maxNativeArenaBytes → (ins[1]).length ≤ maxNativeArenaBytes →
      (Eq ((ins[0]).At p0) ⋆ Eq ((ins[1]).At p1) ⋆
        Eq ((List.replicate outBytes 0).At ps) ⋆ R) m →
      Func.wp U.env body
        ⟨ps, p0, BitVec.ofNat 64 (ins[0]).length, p1, BitVec.ofNat 64 (ins[1]).length, ()⟩ m
        (fun vs m' => ∃ (outBs : List UInt8),
          outBs.length = outBytes ∧
          (Eq (outBs.At ps) ⋆ Eq ((ins[0]).At p0) ⋆ Eq ((ins[1]).At p1) ⋆ R) m' ∧
          post ins ⟨vs.1, #[outBs]⟩)
        (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (fiatBinAbi outBytes) (fiatBinDom outBytes) post :=
  Exec.QbeCallSpec.ofOutBuf2 (Nat.le_refl outBytes) hmem (fun _ h => h)
    fun _ hi p0 p1 ps R m hl0 hl1 _ hm =>
      wp_mono (fun _ _ ⟨outBs, hlen, hmOut, hp⟩ =>
        ⟨outBs, Eq ((_ : List UInt8).At p0) ⋆ Eq ((_ : List UInt8).At p1) ⋆ R, hlen,
          sep_ac hmOut, hp⟩)
        (fun _ _ _ _ h => h) _ m (hwp hi p0 p1 ps R m hl0 hl1 hm)

/-- Build `QbeCallSpec` for any unary `fiatUnaryAbi outBytes` wrapper via `arena_unpack_1_1`. -/
public theorem fiatUnaryCallSpec {U : QbeUnit} {fn : Sym} {outBytes : Nat} {post : NativePost}
    (hout : outBytes ≤ 2 ^ 64)
    {body : Func [i64, i64, i64] [i64]}
    (hmem : (⟨fn, [i64, i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hwp : ∀ {ins : NativeInputs} (_ : 0 < ins.size) (p0 ps : BitVec 64)
      (R : Mem 64 → Prop) (m : Mem 64),
      (ins[0]).length ≤ maxNativeArenaBytes →
      (Eq ((ins[0]).At p0) ⋆ Eq ((List.replicate outBytes 0).At ps) ⋆ R) m →
      Func.wp U.env body ⟨ps, p0, BitVec.ofNat 64 (ins[0]).length, ()⟩ m
        (fun vs m' => ∃ (outBs : List UInt8),
          outBs.length = outBytes ∧ (Eq (outBs.At ps) ⋆ Eq ((ins[0]).At p0) ⋆ R) m' ∧
          post ins ⟨vs.1, #[outBs]⟩)
        (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (fiatUnaryAbi outBytes) (fiatUnaryDom outBytes) post := by
  have hswf : (fiatUnaryAbi outBytes).scratchWellFormed = true := by
    simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, fiatUnaryAbi,
      NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs]
  refine ⟨body, hmem, hswf, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, inRest, ps, bs, rfl, rfl, hlen0, ⟨hi, hb0⟩, hbs, hm'⟩ :=
    arena_unpack_1_1 hdom hin hscr hm
  subst hb0
  have htriple := hwp hi p0 ps (arenaMem inRest) m hlen0 hm'
  refine wp_mono (fun vs m' ⟨outBs, houtLen, hmOut, hpost⟩ => ?_)
    (fun _ _ _ _ h => h) _ m htriple
  have hro : ArenaReadsOuts m' [(ps, bs)] (fiatUnaryAbi outBytes).outs #[outBs] := by
    have hr := arenaReadsOuts_single_at (b := bs) (houtLen ▸ hout)
      (sep_ac hmOut : (Eq (outBs.At ps) ⋆ (Eq (ins[0].At p0) ⋆ arenaMem inRest)) m')
    simpa [fiatUnaryAbi, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs,
      houtLen] using hr
  exact ⟨#[outBs], hro, hpost⟩

/-- Lift any binary `n`-limb wrapper in `U : QbeUnit` whose `U.env` contract is
`fiatBinLimbsEnvSpec n InPred Rel` directly to `QbeCallSpec` via `U.modOk`. -/
public theorem fiatBinLimbs_callSpec_of_unit {U : QbeUnit} {fn : Sym} (n : Nat)
    {InPred : List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (body : Func [i64, i64, i64, i64, i64] [i64])
    (hmem : (⟨fn, [i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (henv : ∀ args m Q X, fiatBinLimbsEnvSpec n InPred Rel args m Q X →
      U.env fn [i64, i64, i64, i64, i64] [i64] args m Q X) :
    QbeCallSpec U fn (fiatBinAbi (8 * n)) (fiatBinDom (8 * n)) (fiatBinPost n InPred Rel) := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem
  have hwp := (U.modOk.fnsOk pre _ post hsplit).2.2
  exact fiatBinCallSpec hmem fun _ _ _ _ R m hle0 hle1 hm =>
    hwp _ m _ _ (henv _ m _ _ ⟨_, _, R, hle0, hle1, hm, rfl, rfl,
      fun _ outBs _ hlen h01 h0eq hiff hrel hmOut =>
        ⟨outBs, hlen, hmOut, rfl, hlen, h01, h0eq, fun _ => hiff, fun hrc _ =>
          let ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
          ⟨h1, h2, h3, h4, hrel hrc⟩⟩⟩)

/-- Lift any unary `n`-limb wrapper in `U : QbeUnit` whose `U.env` contract is
`fiatUnaryLimbsEnvSpec n InPred Rel` directly to `QbeCallSpec` via `U.modOk`. -/
public theorem fiatUnaryLimbs_callSpec_of_unit {U : QbeUnit} {fn : Sym} (n : Nat)
    (hout : 8 * n ≤ 2 ^ 64)
    {InPred : List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → Prop}
    (body : Func [i64, i64, i64] [i64])
    (hmem : (⟨fn, [i64, i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (henv : ∀ args m Q X, fiatUnaryLimbsEnvSpec n InPred Rel args m Q X →
      U.env fn [i64, i64, i64] [i64] args m Q X) :
    QbeCallSpec U fn (fiatUnaryAbi (8 * n)) (fiatUnaryDom (8 * n))
      (fiatUnaryPost n InPred Rel) := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem
  have hwp := (U.modOk.fnsOk pre _ post hsplit).2.2
  exact fiatUnaryCallSpec hout hmem fun _ _ _ R m hle0 hm =>
    hwp _ m _ _ (henv _ m _ _ ⟨_, R, hle0, hm, rfl,
      fun _ outBs _ hlen h01 h0eq hiff hrel hmOut =>
        ⟨outBs, hlen, hmOut, rfl, hlen, h01, h0eq, fun _ => hiff, fun hrc _ =>
          let ⟨h1, h2⟩ := hiff.mp hrc
          ⟨h1, h2, hrel hrc⟩⟩⟩)

/-! ## 6. Target-Free Dual-Architecture `Realization` Bundle (`DualArchCert`) -/

@[expose] public section

/-- Arch-parametric dual-ISA (`x86-64` & `AArch64`) `Realization` certificate bundle for a
verified `QbeUnit` (`0` `Target` / ISA imports so downstream per-ISA `byteSem` certificates avoid
`Target` public-export type collisions). -/
structure DualArchCert (x64Sem arm64Sem : NativeSem) (U : QbeUnit) where
  hx64Arch   : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real    : Realization x64Sem U
  arm64Real  : Realization arm64Sem U

end

public section

namespace DualArchCert

theorem dual_spec {x64Sem arm64Sem : NativeSem} {U : QbeUnit}
    (C : DualArchCert x64Sem arm64Sem U) {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost}
    (hx : fn ∈ C.x64Real.exports) (ha : fn ∈ C.arm64Real.exports)
    (hspec : QbeCallSpec U fn abi dom post) :
    C.x64Real.image.Spec x64Sem dom fn abi post ∧
    C.arm64Real.image.Spec arm64Sem dom fn abi post :=
  ⟨C.x64Real.lift hx hspec, C.arm64Real.lift ha hspec⟩

private theorem array_size1_eq {α : Type} [Inhabited α] {a b : Array α}
    (ha : a.size = 1) (hb : b.size = 1) (h0 : a[0]! = b[0]!) : a = b := by
  rcases a with ⟨la⟩; rcases b with ⟨lb⟩
  rcases la with _ | ⟨x, _ | _⟩ <;> simp at ha
  rcases lb with _ | ⟨y, _ | _⟩ <;> simp at hb
  have hxy : x = y := by simpa using h0
  subst hxy; rfl

theorem obs_eq_of_single_out {obsX obsA : NativeObs} {P : Prop} {zeroBs : List UInt8}
    (hszX : obsX.outs.size = 1) (hszA : obsA.outs.size = 1)
    (hrcX : obsX.rc = 0#64 ∨ obsX.rc = 1#64) (hrcA : obsA.rc = 0#64 ∨ obsA.rc = 1#64)
    (h0X : obsX.rc = 0#64 → obsX.outs[0]! = zeroBs)
    (h0A : obsA.rc = 0#64 → obsA.outs[0]! = zeroBs)
    (hiffX : obsX.rc = 1#64 ↔ P) (hiffA : obsA.rc = 1#64 ↔ P)
    (h1eq : obsX.rc = 1#64 → obsA.rc = 1#64 → obsX.outs[0]! = obsA.outs[0]!) :
    obsX = obsA := by
  have hrc_eq : obsX.rc = obsA.rc := by
    rcases hrcX with hx0 | hx1 <;> rcases hrcA with ha0 | ha1
    · rw [hx0, ha0]
    · exact absurd (hiffX.mpr (hiffA.mp ha1)) (by rw [hx0]; decide)
    · exact absurd (hiffA.mpr (hiffX.mp hx1)) (by rw [ha0]; decide)
    · rw [hx1, ha1]
  have hout0_eq : obsX.outs[0]! = obsA.outs[0]! := by
    rcases hrcX with hx0 | hx1
    · rw [h0X hx0, h0A (hrc_eq ▸ hx0)]
    · exact h1eq hx1 (hrc_eq ▸ hx1)
  rcases obsX with ⟨rc1, outs1⟩; rcases obsA with ⟨rc2, outs2⟩
  dsimp only at hrc_eq hszX hszA hout0_eq
  rw [hrc_eq, array_size1_eq hszX hszA hout0_eq]

/-- Generic binary cross-arch observation equality (plus postcondition witness) for any
`fiatBinPost n InPred Rel` whose relation uniquely determines the output limbs. -/
theorem fiatBin_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    {imgX imgA : CodeImage} {fn : Sym} (n : Nat)
    {InPred : List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hs : imgX.Spec x64Sem (fiatBinDom (8 * n)) fn (fiatBinAbi (8 * n))
            (fiatBinPost n InPred Rel) ∧
          imgA.Spec arm64Sem (fiatBinDom (8 * n)) fn (fiatBinAbi (8 * n))
            (fiatBinPost n InPred Rel))
    {ins : NativeInputs} (hdom : fiatBinDom (8 * n) ins = true)
    {obsX obsA : NativeObs}
    (hrX : imgX.Returns x64Sem fn (fiatBinAbi (8 * n)) ins obsX)
    (hrA : imgA.Returns arm64Sem fn (fiatBinAbi (8 * n)) ins obsA)
    (huniq : ∀ a b r1 r2, InPred a → InPred b → Rel a b r1 → Rel a b r2 →
      r1.length = n → r2.length = n → r1 = r2) :
    obsX = obsA ∧ fiatBinPost n InPred Rel ins obsX :=
  let hpX := CodeImage.post_of_returns hs.1 hdom hrX
  let hpA := CodeImage.post_of_returns hs.2 hdom hrA
  let hsz := fiatBinDom_ins_gt1 hdom
  ⟨obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hsz) (hpA.2.2.2.2.1 hsz) fun hx ha => by
      have h1 := hpX.2.2.2.2.2 hx hsz
      have h2 := hpA.2.2.2.2.2 ha hsz
      have hlist := huniq _ _ _ _ h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2 h2.2.2.2.2
        (decodeLimbs64_length n _) (decodeLimbs64_length n _)
      rw [← bytes64_decodeLimbs64 n _ hpX.2.1, ← bytes64_decodeLimbs64 n _ hpA.2.1, hlist],
    hpX⟩

/-- Generic unary cross-arch observation equality (plus postcondition witness) for any
`fiatUnaryPost n InPred Rel` whose relation uniquely determines the output limbs. -/
theorem fiatUnary_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    {imgX imgA : CodeImage} {fn : Sym} (n : Nat)
    {InPred : List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hs : imgX.Spec x64Sem (fiatUnaryDom (8 * n)) fn (fiatUnaryAbi (8 * n))
            (fiatUnaryPost n InPred Rel) ∧
          imgA.Spec arm64Sem (fiatUnaryDom (8 * n)) fn (fiatUnaryAbi (8 * n))
            (fiatUnaryPost n InPred Rel))
    {ins : NativeInputs} (hdom : fiatUnaryDom (8 * n) ins = true)
    {obsX obsA : NativeObs}
    (hrX : imgX.Returns x64Sem fn (fiatUnaryAbi (8 * n)) ins obsX)
    (hrA : imgA.Returns arm64Sem fn (fiatUnaryAbi (8 * n)) ins obsA)
    (huniq : ∀ a r1 r2, InPred a → Rel a r1 → Rel a r2 →
      r1.length = n → r2.length = n → r1 = r2) :
    obsX = obsA ∧ fiatUnaryPost n InPred Rel ins obsX :=
  let hpX := CodeImage.post_of_returns hs.1 hdom hrX
  let hpA := CodeImage.post_of_returns hs.2 hdom hrA
  let hsz := fiatUnaryDom_ins_gt0 hdom
  ⟨obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hsz) (hpA.2.2.2.2.1 hsz) fun hx ha => by
      have h1 := hpX.2.2.2.2.2 hx hsz
      have h2 := hpA.2.2.2.2.2 ha hsz
      have hlist := huniq _ _ _ h1.2.1 h1.2.2 h2.2.2
        (decodeLimbs64_length n _) (decodeLimbs64_length n _)
      rw [← bytes64_decodeLimbs64 n _ hpX.2.1, ← bytes64_decodeLimbs64 n _ hpA.2.1, hlist],
    hpX⟩

end DualArchCert

end

end LeanQbe.T.Examples.FiatCrypto.Kit
