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

public theorem out_bytes_unique_toNat (n : Nat) {b1 b2 : List UInt8}
    (h1 : b1.length = 8 * n) (h2 : b2.length = 8 * n)
    (hv : (decodeLimbs64 n b1).map BitVec.toNat = (decodeLimbs64 n b2).map BitVec.toNat) :
    b1 = b2 := by
  rw [← bytes64_decodeLimbs64 n b1 h1, ← bytes64_decodeLimbs64 n b2 h2, map_toNat_inj hv]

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

/-! ## 4. Shared `n`-Limb Wrapper Bodies, WP Proofs & `QbeCallSpec` Builders -/

/-- Generic binary `n`-limb wrapper checking `alen = 8 * n`, `blen = 8 * n`, and per-limb
`checkLimbsBoundsK his`, then invoking `callee(out, pa, pb)`. -/
@[expose] public def fiatBinBoundsLimbsBody (n : Nat) (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm (BitVec.ofNat 64 (8 * n)), ())) fun (oka, ()) =>
    .jnz (.var oka)
      (.let_ (Op.mk (OpCode.eq i64) (.var blen, .imm (BitVec.ofNat 64 (8 * n)), ()))
        fun (okb, ()) =>
       .jnz (.var okb)
         (loadNK n pa fun xs =>
          checkLimbsBoundsK his xs fun ba =>
          .jnz (.var ba)
            (loadNK n pb fun ys =>
             checkLimbsBoundsK his ys fun bb =>
             .jnz (.var bb)
               (fiatCallVoid3K callee out pa pb (.ret (.imm 1#64, ())))
               (.ret (.imm 0#64, ())))
            (.ret (.imm 0#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic unary `n`-limb wrapper checking `alen = 8 * n` and per-limb `checkLimbsBoundsK his`,
then invoking `callee(out, pa)`. -/
@[expose] public def fiatUnaryBoundsLimbsBody (n : Nat) (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm (BitVec.ofNat 64 (8 * n)), ())) fun (oka, ()) =>
    .jnz (.var oka)
      (loadNK n pa fun xs =>
       checkLimbsBoundsK his xs fun ba =>
       .jnz (.var ba)
         (fiatCallVoid2K callee out pa (.ret (.imm 1#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic binary `n`-limb wrapper checking `alen = 8 * n`, `blen = 8 * n`, and uniform per-limb
`checkLimbsLeK inHi`, then invoking `callee(out, pa, pb)`. -/
@[expose] public def fiatBinLeLimbsBody (n : Nat) (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm (BitVec.ofNat 64 (8 * n)), ())) fun (oka, ()) =>
    .jnz (.var oka)
      (.let_ (Op.mk (OpCode.eq i64) (.var blen, .imm (BitVec.ofNat 64 (8 * n)), ()))
        fun (okb, ()) =>
       .jnz (.var okb)
         (loadNK n pa fun xs =>
          checkLimbsLeK inHi xs fun ba =>
          .jnz (.var ba)
            (loadNK n pb fun ys =>
             checkLimbsLeK inHi ys fun bb =>
             .jnz (.var bb)
               (fiatCallVoid3K callee out pa pb (.ret (.imm 1#64, ())))
               (.ret (.imm 0#64, ())))
            (.ret (.imm 0#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic unary `n`-limb wrapper checking `alen = 8 * n` and uniform per-limb
`checkLimbsLeK inHi`, then invoking `callee(out, pa)`. -/
@[expose] public def fiatUnaryLeLimbsBody (n : Nat) (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm (BitVec.ofNat 64 (8 * n)), ())) fun (oka, ()) =>
    .jnz (.var oka)
      (loadNK n pa fun xs =>
       checkLimbsLeK inHi xs fun ba =>
       .jnz (.var ba)
         (fiatCallVoid2K callee out pa (.ret (.imm 1#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic binary 4-limb `< P` wrapper checking `alen = 32`, `blen = 32`, and `ltLimbs4K`. -/
@[expose] public def fiatBinLt4LimbsBody (c0 c1 c2 c3 : BitVec 64) (callee : Sym) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %pa:l, %alen:l, %pb:l, %blen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %okb =b ceql %blen, 32
      jnz %okb, {
        %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
        %lta:b <- ltLimbs4K(⟨c0⟩, ⟨c1⟩, ⟨c2⟩, ⟨c3⟩, %a0, %a1, %a2, %a3)
        jnz %lta, {
          %b0:l, %b1:l, %b2:l, %b3:l <- load4K(%pb)
          %ltb:b <- ltLimbs4K(⟨c0⟩, ⟨c1⟩, ⟨c2⟩, ⟨c3⟩, %b0, %b1, %b2, %b3)
          jnz %ltb, {
            ⟨fiatCallVoid3K callee out pa pb (.ret (Arg.imm 1#64, ()))⟩
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Generic unary 4-limb `< P` wrapper checking `alen = 32` and `ltLimbs4K`. -/
@[expose] public def fiatUnaryLt4LimbsBody (c0 c1 c2 c3 : BitVec 64) (callee : Sym) :
    Func [i64, i64, i64] [i64] :=
  tqbe(%out:l, %pa:l, %alen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
      %lta:b <- ltLimbs4K(⟨c0⟩, ⟨c1⟩, ⟨c2⟩, ⟨c3⟩, %a0, %a1, %a2, %a3)
      jnz %lta, {
        ⟨fiatCallVoid2K callee out pa (.ret (Arg.imm 1#64, ()))⟩
      }, { ret 0 }
    }, { ret 0 }
  }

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
    Func.wp Γ (fiatBinBoundsLimbsBody n callee his) (out, pa, alen, pb, blen, ()) m Q X := by
  subst halen; subst hblen
  dsimp only [Func.wp, fiatBinBoundsLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 8 * n := (bv64_ofNat_eq_iff hle0 hn).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 8 * n := (bv64_ofNat_eq_iff hle1 hn).mp hokb
      have hAtA := eq_At_to_array64_n (p := pa) n (Nat.le_of_lt hn) hlen0
      have hAtB := eq_At_to_array64_n (p := pb) n (Nat.le_of_lt hn) hlen1
      let out0 : List (BitVec 64) := List.replicate n 0#64
      have hout0 : out0.length = n := List.length_replicate
      have hAtOut : Eq ((List.replicate (8 * n) 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by rw [hout0]; exact Nat.le_of_lt hn),
          bytes64_replicate_zero]
      have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 n in0) ⋆
          array64 pb (decodeLimbs64 n in1) ⋆ R) m := by
        rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      have hdecA := decodeLimbs64_length n in0
      have hdecB := decodeLimbs64_length n in1
      refine loadNK_spec hdecA
        (R := array64 out out0 ⋆ array64 pb (decodeLimbs64 n in1) ⋆ R) (sep_ac hm') ?_
      refine checkLimbsBoundsK_spec his _ _ (by omega) fun ba hba => ?_
      t_wp_unfold
      refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
      · have hboundA : InPred (decodeLimbs64 n in0) := (hPred _ hdecA).mp (hba.mp hbaT)
        refine loadNK_spec hdecB
          (R := array64 out out0 ⋆ array64 pa (decodeLimbs64 n in0) ⋆ R) (sep_ac hm') ?_
        refine checkLimbsBoundsK_spec his _ _ (by omega) fun bb hbb => ?_
        t_wp_unfold
        refine ⟨fun hbbT => ?_, fun hbbF => ?_⟩
        · have hboundB : InPred (decodeLimbs64 n in1) := (hPred _ hdecB).mp (hbb.mp hbbT)
          dsimp only [fiatCallVoid3K, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, pb, ()) m _ _
            ⟨decodeLimbs64 n in0, decodeLimbs64 n in1, out0, R,
              hdecA, hdecB, hout0, ⟨hboundA, hboundB⟩, hm', fun rs m' hrs hrel hm'' => ?_⟩,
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
        · have hnb : ¬ InPred (decodeLimbs64 n in1) := fun h =>
            Bool.false_ne_true (hbbF.symm.trans (hbb.mpr ((hPred _ hdecB).mpr h)))
          exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl)
            (fun _ => rfl) ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hnb⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have hna : ¬ InPred (decodeLimbs64 n in0) := fun h =>
          Bool.false_ne_true (hbaF.symm.trans (hba.mpr ((hPred _ hdecA).mpr h)))
        exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl)
          (fun _ => rfl) ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h hna⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 8 * n := fun h => hokb ((bv64_ofNat_eq_iff hle1 hn).mpr h)
      exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 8 * n := fun h => hoka ((bv64_ofNat_eq_iff hle0 hn).mpr h)
    exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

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
    Func.wp Γ (fiatUnaryBoundsLimbsBody n callee his) (out, pa, alen, ()) m Q X := by
  subst halen
  dsimp only [Func.wp, fiatUnaryBoundsLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 8 * n := (bv64_ofNat_eq_iff hle0 hn).mp hoka
    have hAtA := eq_At_to_array64_n (p := pa) n (Nat.le_of_lt hn) hlen0
    let out0 : List (BitVec 64) := List.replicate n 0#64
    have hout0 : out0.length = n := List.length_replicate
    have hAtOut : Eq ((List.replicate (8 * n) 0).At out) = array64 out out0 := by
      rw [array64_eq_bytes64_At out out0 (by rw [hout0]; exact Nat.le_of_lt hn),
        bytes64_replicate_zero]
    have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 n in0) ⋆ R) m := by
      rw [← hAtA, ← hAtOut]; exact sep_ac hm
    have hdecA := decodeLimbs64_length n in0
    refine loadNK_spec hdecA (R := array64 out out0 ⋆ R) (sep_ac hm') ?_
    refine checkLimbsBoundsK_spec his _ _ (by omega) fun ba hba => ?_
    t_wp_unfold
    refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
    · have hboundA : InPred (decodeLimbs64 n in0) := (hPred _ hdecA).mp (hba.mp hbaT)
      dsimp only [fiatCallVoid2K, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, ()) m _ _
        ⟨decodeLimbs64 n in0, out0, R, hdecA, hout0, hboundA, hm', fun rs m' hrs hrel hm'' => ?_⟩,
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
    · have hna : ¬ InPred (decodeLimbs64 n in0) := fun h =>
        Bool.false_ne_true (hbaF.symm.trans (hba.mpr ((hPred _ hdecA).mpr h)))
      exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hna⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 8 * n := fun h => hoka ((bv64_ofNat_eq_iff hle0 hn).mpr h)
    exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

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
    Func.wp Γ (fiatBinLeLimbsBody n callee inHiBV) (out, pa, alen, pb, blen, ()) m Q X := by
  subst halen; subst hblen
  dsimp only [Func.wp, fiatBinLeLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 8 * n := (bv64_ofNat_eq_iff hle0 hn).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 8 * n := (bv64_ofNat_eq_iff hle1 hn).mp hokb
      have hAtA := eq_At_to_array64_n (p := pa) n (Nat.le_of_lt hn) hlen0
      have hAtB := eq_At_to_array64_n (p := pb) n (Nat.le_of_lt hn) hlen1
      let out0 : List (BitVec 64) := List.replicate n 0#64
      have hout0 : out0.length = n := List.length_replicate
      have hAtOut : Eq ((List.replicate (8 * n) 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by rw [hout0]; exact Nat.le_of_lt hn),
          bytes64_replicate_zero]
      have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 n in0) ⋆
          array64 pb (decodeLimbs64 n in1) ⋆ R) m := by
        rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      have hdecA := decodeLimbs64_length n in0
      have hdecB := decodeLimbs64_length n in1
      refine loadNK_spec hdecA
        (R := array64 out out0 ⋆ array64 pb (decodeLimbs64 n in1) ⋆ R) (sep_ac hm') ?_
      refine checkLimbsLeK_spec inHiBV _ _ fun ba hba => ?_
      t_wp_unfold
      refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
      · have hboundA : InPred (decodeLimbs64 n in0) := (hPred _ hdecA).mp (hba.mp hbaT)
        refine loadNK_spec hdecB
          (R := array64 out out0 ⋆ array64 pa (decodeLimbs64 n in0) ⋆ R) (sep_ac hm') ?_
        refine checkLimbsLeK_spec inHiBV _ _ fun bb hbb => ?_
        t_wp_unfold
        refine ⟨fun hbbT => ?_, fun hbbF => ?_⟩
        · have hboundB : InPred (decodeLimbs64 n in1) := (hPred _ hdecB).mp (hbb.mp hbbT)
          dsimp only [fiatCallVoid3K, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, pb, ()) m _ _
            ⟨decodeLimbs64 n in0, decodeLimbs64 n in1, out0, R,
              hdecA, hdecB, hout0, ⟨hboundA, hboundB⟩, hm', fun rs m' hrs hrel hm'' => ?_⟩,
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
        · have hnb : ¬ InPred (decodeLimbs64 n in1) := fun h =>
            Bool.false_ne_true (hbbF.symm.trans (hbb.mpr ((hPred _ hdecB).mpr h)))
          exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl)
            (fun _ => rfl) ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hnb⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have hna : ¬ InPred (decodeLimbs64 n in0) := fun h =>
          Bool.false_ne_true (hbaF.symm.trans (hba.mpr ((hPred _ hdecA).mpr h)))
        exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl)
          (fun _ => rfl) ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h hna⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 8 * n := fun h => hokb ((bv64_ofNat_eq_iff hle1 hn).mpr h)
      exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 8 * n := fun h => hoka ((bv64_ofNat_eq_iff hle0 hn).mpr h)
    exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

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
    Func.wp Γ (fiatUnaryLeLimbsBody n callee inHiBV) (out, pa, alen, ()) m Q X := by
  subst halen
  dsimp only [Func.wp, fiatUnaryLeLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 8 * n := (bv64_ofNat_eq_iff hle0 hn).mp hoka
    have hAtA := eq_At_to_array64_n (p := pa) n (Nat.le_of_lt hn) hlen0
    let out0 : List (BitVec 64) := List.replicate n 0#64
    have hout0 : out0.length = n := List.length_replicate
    have hAtOut : Eq ((List.replicate (8 * n) 0).At out) = array64 out out0 := by
      rw [array64_eq_bytes64_At out out0 (by rw [hout0]; exact Nat.le_of_lt hn),
        bytes64_replicate_zero]
    have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 n in0) ⋆ R) m := by
      rw [← hAtA, ← hAtOut]; exact sep_ac hm
    have hdecA := decodeLimbs64_length n in0
    refine loadNK_spec hdecA (R := array64 out out0 ⋆ R) (sep_ac hm') ?_
    refine checkLimbsLeK_spec inHiBV _ _ fun ba hba => ?_
    t_wp_unfold
    refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
    · have hboundA : InPred (decodeLimbs64 n in0) := (hPred _ hdecA).mp (hba.mp hbaT)
      dsimp only [fiatCallVoid2K, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, ()) m _ _
        ⟨decodeLimbs64 n in0, out0, R, hdecA, hout0, hboundA, hm', fun rs m' hrs hrel hm'' => ?_⟩,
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
    · have hna : ¬ InPred (decodeLimbs64 n in0) := fun h =>
        Bool.false_ne_true (hbaF.symm.trans (hba.mpr ((hPred _ hdecA).mpr h)))
      exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hna⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 8 * n := fun h => hoka ((bv64_ofNat_eq_iff hle0 hn).mpr h)
    exact hQ 0#64 (List.replicate (8 * n) 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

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
  subst halen; subst hblen
  dsimp only [Func.wp, fiatBinLt4LimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 32 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 32 := (bv64_ofNat_eq_iff hle1 (by decide)).mp hokb
      have hAtA := eq_At_to_array64_n (p := pa) 4 (by decide) hlen0
      have hAtB := eq_At_to_array64_n (p := pb) 4 (by decide) hlen1
      have hvalA := limbsVal_decodeLimbs64 (n := 4) hlen0
      have hvalB := limbsVal_decodeLimbs64 (n := 4) hlen1
      obtain ⟨a0, a1, a2, a3, hdecA⟩ := list4_bv_eq (decodeLimbs64_length 4 in0)
      obtain ⟨b0, b1, b2, b3, hdecB⟩ := list4_bv_eq (decodeLimbs64_length 4 in1)
      let out0 : List (BitVec 64) := List.replicate 4 0#64
      have hout0 : out0.length = 4 := List.length_replicate
      have hAtOut : Eq ((List.replicate 32 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
      have hm' : (array64 out out0 ⋆ array64 pa [a0, a1, a2, a3] ⋆
          array64 pb [b0, b1, b2, b3] ⋆ R) m := by
        rw [← hdecA, ← hdecB, ← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm') ?_
      refine ltLimbs4K_spec hP a0 a1 a2 a3 _ fun wA hwA => ?_
      t_wp_unfold
      refine ⟨fun hta => ?_, fun hta => ?_⟩
      · have haLt : limbsVal [a0, a1, a2, a3] < P := hwA.mp hta
        refine load4K_spec b0 b1 b2 b3 (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm') ?_
        refine ltLimbs4K_spec hP b0 b1 b2 b3 _ fun wB hwB => ?_
        t_wp_unfold
        refine ⟨fun htb => ?_, fun htb => ?_⟩
        · have hbLt : limbsVal [b0, b1, b2, b3] < P := hwB.mp htb
          dsimp only [fiatCallVoid3K, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False,
            hCallee [a0, a1, a2, a3] [b0, b1, b2, b3] out0 R out pa pb m _
              rfl rfl hout0 haLt hbLt hm' (fun rs m' hrs hrel hm'' => ?_),
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [hAtRs, ← hdecA, ← hdecB, ← hAtA, ← hAtB] at hm''; exact hm''
          have hdecRs : decodeLimbs64 4 (bytes64 rs) = rs := by
            simpa [hrs] using decodeLimbs64_bytes64 rs
          rw [← hdecA] at haLt hrel; rw [← hdecB] at hbLt hrel
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            (fun h => absurd h (by decide))
            ⟨fun _ => ⟨hlen0, hlen1, hvalA ▸ haLt, hvalB ▸ hbLt⟩, fun _ => rfl⟩
            (fun _ => hdecRs.symm ▸ hrel) hmOut
        · have hbGe : ¬ littleEndian in1 < P := fun h =>
            Bool.false_ne_true (htb.symm.trans (hwB.mpr (hdecB ▸ hvalB.symm ▸ h)))
          exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hbGe⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have haGe : ¬ littleEndian in0 < P := fun h =>
          Bool.false_ne_true (hta.symm.trans (hwA.mpr (hdecA ▸ hvalA.symm ▸ h)))
        exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h haGe⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 32 := fun h => hokb ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
      exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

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
  subst halen
  dsimp only [Func.wp, fiatUnaryLt4LimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 32 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    have hAtA := eq_At_to_array64_n (p := pa) 4 (by decide) hlen0
    have hvalA := limbsVal_decodeLimbs64 (n := 4) hlen0
    obtain ⟨a0, a1, a2, a3, hdecA⟩ := list4_bv_eq (decodeLimbs64_length 4 in0)
    let out0 : List (BitVec 64) := List.replicate 4 0#64
    have hout0 : out0.length = 4 := List.length_replicate
    have hAtOut : Eq ((List.replicate 32 0).At out) = array64 out out0 := by
      rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
    have hm' : (array64 out out0 ⋆ array64 pa [a0, a1, a2, a3] ⋆ R) m := by
      rw [← hdecA, ← hAtA, ← hAtOut]; exact sep_ac hm
    refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm') ?_
    refine ltLimbs4K_spec hP a0 a1 a2 a3 _ fun wA hwA => ?_
    t_wp_unfold
    refine ⟨fun hta => ?_, fun hta => ?_⟩
    · have haLt : limbsVal [a0, a1, a2, a3] < P := hwA.mp hta
      dsimp only [fiatCallVoid2K, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False,
        hCallee [a0, a1, a2, a3] out0 R out pa m _
          rfl hout0 haLt hm' (fun rs m' hrs hrel hm'' => ?_),
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ R) m' := by
        rw [hAtRs, ← hdecA, ← hAtA] at hm''; exact hm''
      have hdecRs : decodeLimbs64 4 (bytes64 rs) = rs := by
        simpa [hrs] using decodeLimbs64_bytes64 rs
      rw [← hdecA] at haLt hrel
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        (fun h => absurd h (by decide)) ⟨fun _ => ⟨hlen0, hvalA ▸ haLt⟩, fun _ => rfl⟩
        (fun _ => hdecRs.symm ▸ hrel) hmOut
    · have haGe : ¬ littleEndian in0 < P := fun h =>
        Bool.false_ne_true (hta.symm.trans (hwA.mpr (hdecA ▸ hvalA.symm ▸ h)))
      exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h haGe⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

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

/-! ## 5. Target-Free Dual-Architecture `Realization` Bundle (`DualArchCert`) -/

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

end DualArchCert

end

end LeanQbe.T.Examples.FiatCrypto.Kit
