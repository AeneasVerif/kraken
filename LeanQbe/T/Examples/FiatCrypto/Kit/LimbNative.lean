module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# Generic `n`-Limb Native Marshaling & Wrapper Kit (`FiatCrypto.Kit.LimbNative`)

Arch-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer marshaling between little-endian
`List UInt8` (`8 * n` bytes) and `List (BitVec 64)` (`n` 64-bit limbs), generic `NativeAbi` /
`NativeDom` for binary and unary `n`-limb kernels, arena unpacking lemmas, and a branch-free
per-limb upper-bound checker `checkLimbsLeK`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Kit

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil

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

/-! ## 2. Per-Limb Upper-Bound Check Combinator (`checkLimbsLeK`) -/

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

/-! ## 3. Generic Binary & Unary Native ABIs, Domains, and Arena Helpers -/

/-- Shared C ABI for binary `(out, pa, alen, pb, blen) -> rc` with `outBytes` scratch/output. -/
@[expose] public def fiatBinAbi (outBytes : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .len 0, .ptr 1, .len 1]
    #[outBytes]
    #[(0, outBytes)]

/-- Shared C ABI for unary `(out, pa, alen) -> rc` with `outBytes` scratch/output. -/
@[expose] public def fiatUnaryAbi (outBytes : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .len 0]
    #[outBytes]
    #[(0, outBytes)]

/-- Arena domain for binary `n`-limb kernels. -/
@[expose] public def fiatBinDom (outBytes : Nat) : NativeDom :=
  nativeArenaDom (fiatBinAbi outBytes) maxNativeArenaBytes

/-- Arena domain for unary `n`-limb kernels. -/
@[expose] public def fiatUnaryDom (outBytes : Nat) : NativeDom :=
  nativeArenaDom (fiatUnaryAbi outBytes) maxNativeArenaBytes

private theorem list_len0_add_len1_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem list_len0_le_sum {xs : List (List UInt8)} (h : 1 ≤ xs.length) :
    xs[0].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, rest⟩
  · simp at h
  · simp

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
  have hdom' : (fiatBinAbi outBytes).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        (fiatBinAbi outBytes).scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + outBytes ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [fiatBinAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, fiatBinAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, scrRest⟩
    · simp at hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
        have hb1 : b1 = ins[1] := hinEq 1 (by omega)
        have hb2 : b2 = List.replicate outBytes 0 := by simpa using hscrEq 0 (by simp)
        have htl : 2 ≤ ins.toList.length := by simpa using hinsLen
        have hpair := list_len0_add_len1_le_sum (xs := ins.toList) htl
        have hlen0 : b0.length ≤ maxNativeArenaBytes := by
          rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega
        have hlen1 : b1.length ≤ maxNativeArenaBytes := by
          rw [hb1]; change (ins.toList[1]'(by omega)).length ≤ _; omega
        have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq ((List.replicate outBytes 0).At p2) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm
          rw [sep_emp, hb2] at hm
          exact sep_ac hm
        exact ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨hinsLen, hb0, hb1⟩,
          hb2, hm'⟩
      · simp at hscrLen1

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
  have hdom' : (fiatUnaryAbi outBytes).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        (fiatUnaryAbi outBytes).scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + outBytes ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [fiatUnaryAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, fiatUnaryAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen1 : 1 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen1
  · rcases scrBufs with _ | ⟨⟨p1, b1⟩, scrRest⟩
    · simp at hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
        have hb1 : b1 = List.replicate outBytes 0 := by simpa using hscrEq 0 (by simp)
        have htl : 1 ≤ ins.toList.length := by simpa using hinsLen
        have h0 := list_len0_le_sum (xs := ins.toList) htl
        have hlen0 : b0.length ≤ maxNativeArenaBytes := by
          rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega
        have hm' :
            (Eq (b0.At p0) ⋆ Eq ((List.replicate outBytes 0).At p1) ⋆ arenaMem inRest) m := by
          dsimp only [arenaMem] at hm
          rw [sep_emp, hb1] at hm
          exact sep_ac hm
        exact ⟨p0, b0, inRest, p1, b1, rfl, rfl, hlen0, ⟨hinsLen, hb0⟩, hb1, hm'⟩
      · simp at hscrLen1

public theorem arenaReadsOuts_single_at {m' : Mem 64} {p : BitVec 64} {b outBs : List UInt8}
    {R : Mem 64 → Prop} (houtLen : outBs.length ≤ 2 ^ 64)
    (hm' : (Eq (outBs.At p) ⋆ R) m') :
    ArenaReadsOuts m' [(p, b)] #[(0, outBs.length)] #[outBs] :=
  ArenaReadsOuts.singleton (by
    simpa [List.getD] using loadBytes_sep_At houtLen hm')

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
  simp only [nativeArenaDomSized, fiatBinAbi, NativeAbi.ofArgs, NativeAbi.wellFormed,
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
  simp only [nativeArenaDomSized, fiatUnaryAbi, NativeAbi.ofArgs, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed, hmsum, hsz, Bool.and_eq_true, decide_eq_true_eq,
    List.all_cons, List.all_nil, List.sum_cons, List.sum_nil]
  simp
  omega

end LeanQbe.T.Examples.FiatCrypto.Kit
