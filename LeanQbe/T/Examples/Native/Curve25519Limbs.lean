module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free Verified Curve25519 Limb Kernels (`LeanQbe.T.Examples.Native.Curve25519Limbs`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, `<= std3`) QBE-IR Curve25519 limb arithmetic
kernels (`mul4x4`, `addMod25519`, `subMod25519`) packaged as a single `QbeUnit` (`curve25519Unit`)
and three `NativeProc` entry points (`mul4x4Proc`, `addMod25519Proc`, `subMod25519Proc`) using
pure-Lean `SizedBytes` little-endian `u64` limb marshaling (`0` GMP `mpz_t` assumptions) and
returning result limbs via `NativeAbi.outs` / `NativeObs.outs`:
- `mul4x4_limbs(out, pa, alen, pb, blen) -> l`: `4×4 -> 8` exact `u64` limb multiply (`64` B out).
- `addMod25519_limbs(out, pa, alen, pb, blen) -> l`: `(a + b) mod (2^255 - 19)` (`32` B out).
- `subMod25519_limbs(out, pa, alen, pb, blen) -> l`: `(a - b) mod (2^255 - 19)` (`32` B out).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.Curve25519Limbs

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil LeanQbe.T.Examples.Bignum

/-! ## 1. Little-Endian `u64` Limb Marshaling Bridges (`NatBytes` <-> `bytes64` / `limbsVal`) -/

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
        change (x.toNat : Int) - (2 : Int) ^ 64 = _
        omega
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

private theorem bytes_to_words64 :
    ∀ (m : Nat) (bs : List UInt8),
      bs.length = 8 * m → ∃ xs : List (BitVec 64), xs.length = m ∧ bytes64 xs = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], rfl, rfl⟩
  | m + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    let bs1 := bs.take 8
    let bs2 := bs.drop 8
    have hlen1 : bs1.length = 8 := List.length_take_of_le h8
    have hlen2 : bs2.length = 8 * m := by
      dsimp only [bs2]
      rw [List.length_drop, hlen]
      omega
    obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 m bs2 hlen2
    let w : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    refine ⟨w :: xs, by simp [hxs], ?_⟩
    change Int.toBytes 8 w.toInt ++ bytes64 xs = bs
    rw [hbx, show Int.toBytes 8 w.toInt = bs1 from by
      dsimp only [w]
      rw [toBytes_ofInt64_eq]
      have htb := Int.toBytes_ofBytes_all bs1
      rwa [hlen1] at htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64 (xs : List (BitVec 64)) :
    bytesOf (t := i64) xs = bytes64 xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 ((toBits i64 x).setWidth 64).toInt ++ bytesOf (t := i64) rest =
      Int.toBytes 8 x.toInt ++ bytes64 rest
    rw [ih]
    rfl

private theorem array64_eq_bytes64_At (p : BitVec 64) (xs : List (BitVec 64))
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

/-- Any `8 * k`-byte `Eq (bs.At p)` chunk views as `array64 p xs` with
`limbsVal xs = littleEndian bs`. -/
private theorem eq_At_to_array64 {p : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) :
    ∃ xs : List (BitVec 64),
      xs.length = k ∧ limbsVal xs = littleEndian bs ∧ Eq (bs.At p) = array64 p xs := by
  obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 k bs hlen
  refine ⟨xs, hxs, ?_, ?_⟩
  · rw [← hbx, littleEndian_bytes64]
  · rw [array64_eq_bytes64_At p xs (hxs ▸ hk), hbx]

private theorem bytes64_rep4 : bytes64 (List.replicate 4 0#64) = List.replicate 32 0 := by decide
private theorem bytes64_rep8 : bytes64 (List.replicate 8 0#64) = List.replicate 64 0 := by decide

/-! ## 2. QBE Wrapper Module & WP Proofs -/

/-- Constant-time 4-limb comparison `limbsVal [x0, x1, x2, x3] < p25519`. -/
@[expose] public def ltP25519K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨p0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨p1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨p2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨p3⟩, %w2
    ⟨k w3⟩
  }

@[expose] public def callVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, Arg.var c, ())
    (fun _ => k)

/-- Wrapper around `mul4x4(out, pa, pb)` verifying input slice lengths `= 32` (`4` `u64` limbs). -/
@[expose] public def mul4x4LimbsFn : Fn :=
  tqbe $mul4x4_limbs(%out:l, %pa:l, %alen:l, %pb:l, %blen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %okb =b ceql %blen, 32
      jnz %okb, {
        call $mul4x4(%out, %pa, %pb)
        ret 1
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Shared wrapper body around `addMod25519` / `subMod25519` checking input lengths `= 32` and
canonical field range `< 2^255 - 19` before calling `callee(out, pa, pb)`. -/
@[expose] public def mod25519LimbsBody (callee : Sym) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %pa:l, %alen:l, %pb:l, %blen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %okb =b ceql %blen, 32
      jnz %okb, {
        %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
        %lta:b <- ltP25519K(%a0, %a1, %a2, %a3)
        jnz %lta, {
          %b0:l, %b1:l, %b2:l, %b3:l <- load4K(%pb)
          %ltb:b <- ltP25519K(%b0, %b1, %b2, %b3)
          jnz %ltb, {
            ⟨callVoid3K callee out pa pb (.ret (Arg.imm 1#64, ()))⟩
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

@[expose] public def addMod25519LimbsFn : Fn :=
  ⟨"addMod25519_limbs", [i64, i64, i64, i64, i64], [i64], mod25519LimbsBody "addMod25519"⟩

@[expose] public def subMod25519LimbsFn : Fn :=
  ⟨"subMod25519_limbs", [i64, i64, i64, i64, i64], [i64], mod25519LimbsBody "subMod25519"⟩

@[expose] public def curve25519Mod : Module :=
  ⟨[mul4x4Fn, addMod25519Fn, subMod25519Fn,
    mul4x4LimbsFn, addMod25519LimbsFn, subMod25519LimbsFn], [], []⟩

/-! ## 3. Byte-Buffer ABI, Domain, and `Nat`-Level Postconditions -/

/-- Shared C ABI for `(out, pa, alen, pb, blen) -> rc` with `outBytes` zeroed scratch and
output readback `#[(0, outBytes)]`. -/
@[expose] public def curve25519Abi (outBytes : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .len 0, .ptr 1, .len 1]
    #[outBytes]
    #[(0, outBytes)]

/-- Length-only arena domain for Curve25519 limb kernels (`O(1)` kernel shift check in
`runAttested`). -/
@[expose] public def curve25519Dom (outBytes : Nat) : NativeDom :=
  nativeArenaDom (curve25519Abi outBytes) maxNativeArenaBytes

/-- Postcondition for `mul4x4_limbs`: reads back `64` bytes (`8` limbs); `rc = 1#64` iff both
inputs are `32` bytes, and certifies `littleEndian outs[0] = littleEndian ins[0] *
littleEndian ins[1]`. -/
@[expose] public def mul4x4Post : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 64 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) → (obs.rc = 1#64 ↔ ins[0].length = 32 ∧ ins[1].length = 32)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 32 ∧
    littleEndian obs.outs[0]! = littleEndian ins[0] * littleEndian ins[1])

/-- Shared postcondition shape for modular `addMod25519_limbs` / `subMod25519_limbs`. -/
@[expose] public def mod25519Post (op : Nat → Nat → Nat) : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 32 ∧ ins[1].length = 32 ∧
      littleEndian ins[0] < p25519 ∧ littleEndian ins[1] < p25519)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 32 ∧
    littleEndian ins[0] < p25519 ∧ littleEndian ins[1] < p25519 ∧
    littleEndian obs.outs[0]! = op (littleEndian ins[0]) (littleEndian ins[1]) ∧
    littleEndian obs.outs[0]! < p25519)

/-- Pure mathematical reference for `(a + b) mod (2^255 - 19)`. -/
@[expose] public def addMod25519Op (a b : Nat) : Nat := (a + b) % p25519

/-- Pure mathematical reference for `(a - b) mod (2^255 - 19)` when `a, b < 2^255 - 19`. -/
@[expose] public def subMod25519Op (a b : Nat) : Nat :=
  if b ≤ a then a - b else a + p25519 - b

@[expose] public def addMod25519Post : NativePost := mod25519Post addMod25519Op
@[expose] public def subMod25519Post : NativePost := mod25519Post subMod25519Op

/-! ## 4. QBE Module Contract Environment & `ModuleOk` Proof -/

@[expose] public def mul4x4LimbsEnvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 64 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 64 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ in0.length = 32 ∧ in1.length = 32) →
        (rc = 1#64 → littleEndian outBs = littleEndian in0 * littleEndian in1) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def mod25519LimbsEnvSpec (op : Nat → Nat → Nat) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔
          in0.length = 32 ∧ in1.length = 32 ∧
          littleEndian in0 < p25519 ∧ littleEndian in1 < p25519) →
        (rc = 1#64 →
          littleEndian outBs = op (littleEndian in0) (littleEndian in1) ∧
          littleEndian outBs < p25519) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def curve25519Env : Env
  | "mul4x4", [.bits 64, .bits 64, .bits 64], [] => mul4x4Spec
  | "addMod25519", [.bits 64, .bits 64, .bits 64], [] => addMod25519Spec
  | "subMod25519", [.bits 64, .bits 64, .bits 64], [] => subMod25519Spec
  | "mul4x4_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      mul4x4LimbsEnvSpec
  | "addMod25519_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      mod25519LimbsEnvSpec addMod25519Op
  | "subMod25519_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      mod25519LimbsEnvSpec subMod25519Op
  | _, _, _ => fun _ _ _ _ => False

private theorem bv64_ofNat_eq_32_iff {n : Nat} (hn : n ≤ maxNativeArenaBytes) :
    BitVec.ofNat 64 n = 32#64 ↔ n = 32 := by
  have hlt : n < 2 ^ 64 := by unfold maxNativeArenaBytes at hn; omega
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hlt] using this
  · intro h; subst h; decide

private theorem ltP25519K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64) (k : Bool → Expr Val Cont rs)
    (hk : ∀ w : Bool, (w = true ↔ limbsVal [x0, x1, x2, x3] < p25519) →
      wp Γ Q X (k w) m) :
    wp Γ Q X (ltP25519K x0 x1 x2 x3 k) m := by
  unfold ltP25519K
  repeat (refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  rename_i d0 w0 h0 d1 w1 h1 d2 w2 h2 d3 w3 h3
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  have hsub := sub4_base (B := 2 ^ 64) h0 h1 h2 h3
  have hp : p0.toNat + 2 ^ 64 * (p1.toNat + 2 ^ 64 * (p2.toNat + 2 ^ 64 * p3.toNat)) = p25519 := by
    simpa [limbsVal4_eq] using limbsVal_p25519
  have hsum : limbsVal [d0, d1, d2, d3] + p25519 =
      limbsVal [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [limbsVal4_eq, limbsVal4_eq, ← hp,
      show (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) by decide]
    exact hsub
  have hd_lt : limbsVal [d0, d1, d2, d3] < 2 ^ 256 := limbsVal4_lt_pow256 d0 d1 d2 d3
  have hp_lt : p25519 < 2 ^ 256 := by
    have := two_p25519_lt; omega
  refine hk w3 ?_
  generalize limbsVal [d0, d1, d2, d3] = dv at hsum hd_lt
  generalize limbsVal [x0, x1, x2, x3] = xv at hsum ⊢
  generalize (2 : Nat) ^ 256 = M at hsum hd_lt hp_lt
  clear h0 h1 h2 h3 hsub hp
  cases w3
  · change dv + p25519 = xv + 0 * M at hsum
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by omega⟩
  · change dv + p25519 = xv + 1 * M at hsum
    exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem mul4x4Limbs_wp (Γ : Env)
    (hMul : ∀ args m Q X, mul4x4Spec args m Q X → Γ "mul4x4" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, mul4x4LimbsEnvSpec args m Q X →
      Func.wp Γ mul4x4LimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X
    ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, mul4x4LimbsFn]
  t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 32 := (bv64_ofNat_eq_32_iff hle0).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 32 := (bv64_ofNat_eq_32_iff hle1).mp hokb
      obtain ⟨as, has, hvalA, hAtA⟩ := eq_At_to_array64 (p := pa) 4 (by decide) hlen0
      obtain ⟨bs, hbs, hvalB, hAtB⟩ := eq_At_to_array64 (p := pb) 4 (by decide) hlen1
      let out0 : List (BitVec 64) := List.replicate 8 0#64
      have hout0 : out0.length = 8 := List.length_replicate
      have hAtOut : Eq ((List.replicate 64 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), ← bytes64_rep8]
      have hm' : (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m := by
        rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      dsimp only [wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hMul (out, pa, pb, ()) m _ _
        ⟨as, bs, out0, R, has, hbs, hout0, hm', fun rs m' hrs hmul hm'' => ?_⟩,
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
        rw [← hAtRs, hAtA, hAtB]; exact sep_ac hm''
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        ⟨fun _ => ⟨hlen0, hlen1⟩, fun _ => rfl⟩
        (fun _ => by rw [littleEndian_bytes64, hmul, hvalA, hvalB]) hmOut
    · have hne1 : in1.length ≠ 32 := fun h => hokb ((bv64_ofNat_eq_32_iff hle1).mpr h)
      exact hQ 0#64 (List.replicate 64 0) m List.length_replicate (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_32_iff hle0).mpr h)
    exact hQ 0#64 (List.replicate 64 0) m List.length_replicate (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem mod25519Limbs_wp (Γ : Env) (callee : Sym) (op : Nat → Nat → Nat)
    (hCallee : ∀ args m Q X,
      (fun (out, pa, pb, ()) m Q _ =>
        ∃ (as bs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
          as.length = 4 ∧ bs.length = 4 ∧ out0.length = 4 ∧
          limbsVal as < p25519 ∧ limbsVal bs < p25519 ∧
          (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
          ∀ (rs : List (BitVec 64)) m', rs.length = 4 →
            limbsVal rs = op (limbsVal as) (limbsVal bs) →
            limbsVal rs < p25519 →
            (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m' → Q () m')
        args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, mod25519LimbsEnvSpec op args m Q X →
      Func.wp Γ (mod25519LimbsBody callee) args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X
    ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, mod25519LimbsBody]
  t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 32 := (bv64_ofNat_eq_32_iff hle0).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 32 := (bv64_ofNat_eq_32_iff hle1).mp hokb
      obtain ⟨as, has, hvalA, hAtA⟩ := eq_At_to_array64 (p := pa) 4 (by decide) hlen0
      obtain ⟨bs, hbs, hvalB, hAtB⟩ := eq_At_to_array64 (p := pb) 4 (by decide) hlen1
      rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at has
      rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hbs
      let out0 : List (BitVec 64) := List.replicate 4 0#64
      have hout0 : out0.length = 4 := List.length_replicate
      have hAtOut : Eq ((List.replicate 32 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), ← bytes64_rep4]
      have hm' : (array64 out out0 ⋆ array64 pa [a0, a1, a2, a3] ⋆
          array64 pb [b0, b1, b2, b3] ⋆ R) m := by
        rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ array64 pb [b0, b1, b2, b3] ⋆ R)
        (sep_ac hm') ?_
      refine ltP25519K_spec a0 a1 a2 a3 _ fun wA hwA => ?_
      t_wp_unfold
      refine ⟨fun hta => ?_, fun hta => ?_⟩
      · have haLt : limbsVal [a0, a1, a2, a3] < p25519 := hwA.mp hta
        refine load4K_spec b0 b1 b2 b3 (R := array64 out out0 ⋆ array64 pa [a0, a1, a2, a3] ⋆ R)
          (sep_ac hm') ?_
        refine ltP25519K_spec b0 b1 b2 b3 _ fun wB hwB => ?_
        t_wp_unfold
        refine ⟨fun htb => ?_, fun htb => ?_⟩
        · have hbLt : limbsVal [b0, b1, b2, b3] < p25519 := hwB.mp htb
          dsimp only [callVoid3K, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, pb, ()) m _ _
            ⟨[a0, a1, a2, a3], [b0, b1, b2, b3], out0, R, rfl, rfl, hout0, haLt, hbLt, hm',
              fun rs m' hrs hop hlt hm'' => ?_⟩,
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [← hAtRs, hAtA, hAtB]; exact sep_ac hm''
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            ⟨fun _ => ⟨hlen0, hlen1, hvalA ▸ haLt, hvalB ▸ hbLt⟩, fun _ => rfl⟩
            (fun _ => ⟨by rw [littleEndian_bytes64, hop, hvalA, hvalB],
              by rw [littleEndian_bytes64]; exact hlt⟩)
            hmOut
        · have hbGe : ¬ littleEndian in1 < p25519 := by
            rw [← hvalB]; intro h; have h1 := hwB.mpr h; rw [htb] at h1; exact Bool.false_ne_true h1
          exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hbGe⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have haGe : ¬ littleEndian in0 < p25519 := by
          rw [← hvalA]; intro h; have h1 := hwA.mpr h; rw [hta] at h1; exact Bool.false_ne_true h1
        exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h haGe⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 32 := fun h => hokb ((bv64_ofNat_eq_32_iff hle1).mpr h)
      exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_32_iff hle0).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem mul4x4Limbs_wf : Fn.Wf mul4x4LimbsFn := by t_wf_reify
private theorem addMod25519Limbs_wf : Fn.Wf addMod25519LimbsFn := by t_wf_reify
private theorem subMod25519Limbs_wf : Fn.Wf subMod25519LimbsFn := by t_wf_reify
private theorem curve25519Mod_acyclic : curve25519Mod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for the 6-function `curve25519Mod` unit (`<= std3`). -/
public theorem curve25519Mod_ok : ModuleOk curve25519Env curve25519Mod :=
  Module.moduleOk_of_checkAcyclic curve25519Mod_acyclic
    (fun _ h => by
      simp only [curve25519Mod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mul4x4_wf
      · exact addMod25519_wf
      · exact subMod25519_wf
      · exact mul4x4Limbs_wf
      · exact addMod25519Limbs_wf
      · exact subMod25519Limbs_wf)
    (fun _ h xs m Q X hc => by
      simp only [curve25519Mod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mul4x4_correct curve25519Env xs m Q X hc
      · exact addMod25519_correct curve25519Env xs m Q X hc
      · exact subMod25519_correct curve25519Env xs m Q X hc
      · exact mul4x4Limbs_wp curve25519Env (fun _ _ _ _ h => h) xs m Q X hc
      · exact mod25519Limbs_wp curve25519Env "addMod25519" addMod25519Op
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact mod25519Limbs_wp curve25519Env "subMod25519" subMod25519Op
          (fun _ _ _ _ h => h) xs m Q X hc)

/-- Verified QBE unit containing all three Curve25519 limb kernels (`mul4x4`, `addMod25519`,
`subMod25519`) and their byte-buffer `NativeProc` wrappers. -/
@[expose] public def curve25519Unit : QbeUnit :=
  ⟨curve25519Mod, curve25519Env, curve25519Mod_ok⟩

/-! ## 5. `QbeCallSpec` Proofs & Exported `NativeProc`s -/

private theorem list_len0_add_len1_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem arena_unpack_2_1 {ins : NativeInputs} {outBytes : Nat}
    (hdom : curve25519Dom outBytes ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[outBytes])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest p2 b2,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧
      scrBufs = [(p2, b2)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      (∃ h : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧
      b2 = List.replicate outBytes 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq ((List.replicate outBytes 0).At p2) ⋆
        arenaMem inRest) m := by
  have hdom' : (curve25519Abi outBytes).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        (curve25519Abi outBytes).scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + outBytes ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [curve25519Abi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, curve25519Abi, NativeAbi.ofArgs] at hwfAbi; omega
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
        have hb2 : b2 = List.replicate outBytes 0 := by
          simpa using hscrEq 0 (by simp)
        have htl : 2 ≤ ins.toList.length := by simpa using hinsLen
        have hpair : (ins.toList[0]'(by omega)).length + (ins.toList[1]'(by omega)).length ≤
            (ins.toList.map List.length).sum :=
          list_len0_add_len1_le_sum (xs := ins.toList) htl
        have hlen0 : b0.length ≤ maxNativeArenaBytes := by
          rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega
        have hlen1 : b1.length ≤ maxNativeArenaBytes := by
          rw [hb1]; change (ins.toList[1]'(by omega)).length ≤ _; omega
        have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq ((List.replicate outBytes 0).At p2) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm
          rw [sep_emp, hb2] at hm
          exact sep_ac hm
        exact ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨hinsLen, hb0, hb1⟩, hb2,
          hm'⟩
      · simp at hscrLen1

private theorem arenaReadsOuts_single_at {m' : Mem 64} {p2 : BitVec 64} {b2 outBs : List UInt8}
    {R : Mem 64 → Prop} (houtLen : outBs.length ≤ 2 ^ 64)
    (hm' : (Eq (outBs.At p2) ⋆ R) m') :
    ArenaReadsOuts m' [(p2, b2)] #[(0, outBs.length)] #[outBs] :=
  ArenaReadsOuts.singleton (by
    simpa [List.getD] using loadBytes_sep_At houtLen hm')

/-- Arch-free `QbeCallSpec` proof for `mul4x4_limbs`. -/
public theorem mul4x4_callSpec :
    QbeCallSpec curve25519Unit "mul4x4_limbs" (curve25519Abi 64) (curve25519Dom 64) mul4x4Post := by
  refine ⟨mul4x4LimbsFn.body,
    by simp [curve25519Unit, curve25519Mod, mul4x4LimbsFn, nativeSig, curve25519Abi,
      NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨hinsLen, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine mul4x4Limbs_wp curve25519Env (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 64)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' :
        (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' :=
      sep_ac hmOut
    have hr := arenaReadsOuts_single_at (b2 := b2) (by rw [hlen]; decide) hmOut'
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [curve25519Abi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨hl0, hl1⟩ := hiff.mp hrc
      rw [← hb0, ← hb1]
      exact ⟨hl0, hl1, hval hrc⟩⟩

private theorem mod25519_callSpec (callee innerCallee : Sym) (fn : Fn) (op : Nat → Nat → Nat)
    (hsig : fn = ⟨callee, [i64, i64, i64, i64, i64], [i64], mod25519LimbsBody innerCallee⟩)
    (hmem : fn ∈ curve25519Mod.fns)
    (hCallee : ∀ args m Q X,
      (fun (out, pa, pb, ()) m Q _ =>
        ∃ (as bs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
          as.length = 4 ∧ bs.length = 4 ∧ out0.length = 4 ∧
          limbsVal as < p25519 ∧ limbsVal bs < p25519 ∧
          (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
          ∀ (rs : List (BitVec 64)) m', rs.length = 4 →
            limbsVal rs = op (limbsVal as) (limbsVal bs) →
            limbsVal rs < p25519 →
            (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m' → Q () m')
        args m Q X →
      curve25519Env innerCallee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec curve25519Unit callee (curve25519Abi 32) (curve25519Dom 32) (mod25519Post op) := by
  have hmem' : (⟨callee, nativeSig (curve25519Abi 32).args.toList, [i64],
      mod25519LimbsBody innerCallee⟩ : Fn) ∈ curve25519Unit.mod.fns := by
    change ⟨callee, [i64, i64, i64, i64, i64], [i64], mod25519LimbsBody innerCallee⟩ ∈
      curve25519Mod.fns
    exact hsig ▸ hmem
  refine ⟨mod25519LimbsBody innerCallee, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨hinsLen, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine mod25519Limbs_wp curve25519Env innerCallee op hCallee _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' :
        (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' :=
      sep_ac hmOut
    have hr := arenaReadsOuts_single_at (b2 := b2) (by rw [hlen]; decide) hmOut'
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [curve25519Abi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
      have ⟨h5, h6⟩ := hval hrc
      rw [← hb0, ← hb1]
      exact ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Arch-free `QbeCallSpec` proof for `addMod25519_limbs`. -/
public theorem addMod25519_callSpec :
    QbeCallSpec curve25519Unit "addMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
      addMod25519Post :=
  mod25519_callSpec "addMod25519_limbs" "addMod25519" addMod25519LimbsFn addMod25519Op
    rfl (by simp [curve25519Mod]) (fun _ _ _ _ h => h)

/-- Arch-free `QbeCallSpec` proof for `subMod25519_limbs`. -/
public theorem subMod25519_callSpec :
    QbeCallSpec curve25519Unit "subMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
      subMod25519Post :=
  mod25519_callSpec "subMod25519_limbs" "subMod25519" subMod25519LimbsFn subMod25519Op
    rfl (by simp [curve25519Mod]) (fun _ _ _ _ h => h)

/-- Arch-free `NativeProc` for exact `4×4 -> 8` Curve25519 limb multiply (`64`-byte `outs[0]`). -/
@[expose] public def mul4x4Proc : NativeProc where
  unit := curve25519Unit
  fn := "mul4x4_limbs"
  abi := curve25519Abi 64
  dom := curve25519Dom 64
  post := mul4x4Post
  spec := mul4x4_callSpec

/-- Arch-free `NativeProc` for Curve25519 modular addition `(a + b) mod (2^255 - 19)`. -/
@[expose] public def addMod25519Proc : NativeProc where
  unit := curve25519Unit
  fn := "addMod25519_limbs"
  abi := curve25519Abi 32
  dom := curve25519Dom 32
  post := addMod25519Post
  spec := addMod25519_callSpec

/-- Arch-free `NativeProc` for Curve25519 modular subtraction `(a - b) mod (2^255 - 19)`. -/
@[expose] public def subMod25519Proc : NativeProc where
  unit := curve25519Unit
  fn := "subMod25519_limbs"
  abi := curve25519Abi 32
  dom := curve25519Dom 32
  post := subMod25519Post
  spec := subMod25519_callSpec

/-! ## 6. Pure `Nat` `SizedBytes` Helper Theorems (`<= std3`) -/

private theorem sizedInputs2_get0 (x y : SizedBytes) :
    (sizedInputs #[x, y])[0]'(by simp [sizedInputs]) = x.toList := by simp [sizedInputs]
private theorem sizedInputs2_get1 (x y : SizedBytes) :
    (sizedInputs #[x, y])[1]'(by simp [sizedInputs]) = y.toList := by simp [sizedInputs]
private theorem sizedOutputs1_get0 (x : SizedBytes) :
    (sizedOutputs #[x])[0]! = x.toList := by simp [sizedOutputs]

private theorem sizedBytes_sum2 (x y : SizedBytes) (hx : x.len = 32) (hy : y.len = 32) :
    (#[x, y].toList.map SizedBytes.len).sum = 64 := by
  simp [hx, hy]

/-- Domain admission for any two `32`-byte `SizedBytes` inputs (`curve25519Dom outBytes`). -/
public theorem curve25519Dom_sized32 (outBytes : Nat) (a b : Nat)
    (hw : outBytes ≤ 1024) :
    curve25519Dom outBytes (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) =
      true := by
  rw [curve25519Dom, nativeArenaDom_sizedInputs]
  have hsum := sizedBytes_sum2 (SizedBytes.ofNat 32 a) (SizedBytes.ofNat 32 b) rfl rfl
  have hsz : (#[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b] : Array SizedBytes).size = 2 := rfl
  simp only [nativeArenaDomSized, curve25519Abi, NativeAbi.ofArgs, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed, maxNativeArenaBytes, hsum, hsz, Bool.and_eq_true, decide_eq_true_eq,
    List.all_cons, List.all_nil, List.sum_cons, List.sum_nil]
  simp
  omega

/-- Extract exact `Nat` multiplication identity from `mul4x4Post` over `SizedBytes` wire terms. -/
public theorem mul4x4_of_post {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    {outSb : SizedBytes} (hpost : mul4x4Post
      (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b])
      { rc := 1#64, outs := sizedOutputs #[outSb] }) :
    outSb.toNat = a * b := by
  have h := hpost.2.2.2.2 rfl (by simp [sizedInputs])
  have hval := h.2.2
  dsimp only [] at hval
  rw [sizedOutputs1_get0, sizedInputs2_get0, sizedInputs2_get1,
    SizedBytes.littleEndian_toList, SizedBytes.littleEndian_toList,
    SizedBytes.littleEndian_toList, SizedBytes.toNat_ofNat, SizedBytes.toNat_ofNat] at hval
  have h8 : 8 * 32 = 256 := rfl
  rwa [h8, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval

/-- Extract exact `Nat` modular identity from `mod25519Post op` over `SizedBytes` wire terms. -/
public theorem mod25519_of_post {op : Nat → Nat → Nat} {a b : Nat}
    (ha : a < p25519) (hb : b < p25519) {outSb : SizedBytes}
    (hpost : mod25519Post op
      (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b])
      { rc := 1#64, outs := sizedOutputs #[outSb] }) :
    outSb.toNat = op a b ∧ outSb.toNat < p25519 := by
  have ha256 : a < 2 ^ 256 := by have := two_p25519_lt; omega
  have hb256 : b < 2 ^ 256 := by have := two_p25519_lt; omega
  have h := hpost.2.2.2.2 rfl (by simp [sizedInputs])
  have ⟨hval, hlt⟩ := h.2.2.2.2
  dsimp only [] at hval hlt
  rw [sizedOutputs1_get0, SizedBytes.littleEndian_toList] at hlt
  rw [sizedOutputs1_get0, sizedInputs2_get0, sizedInputs2_get1,
    SizedBytes.littleEndian_toList, SizedBytes.littleEndian_toList,
    SizedBytes.littleEndian_toList, SizedBytes.toNat_ofNat, SizedBytes.toNat_ofNat] at hval
  have h8 : 8 * 32 = 256 := rfl
  rw [h8, Nat.mod_eq_of_lt ha256, Nat.mod_eq_of_lt hb256] at hval
  exact ⟨hval, hlt⟩

end LeanQbe.T.Examples.Native.Curve25519Limbs
