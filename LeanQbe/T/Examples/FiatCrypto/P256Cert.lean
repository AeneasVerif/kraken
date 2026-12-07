module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.P256ADX
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Verified `QbeUnit` & `NativeProc` Certificates for `P256ADX` (`P256Cert`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, `<= std3`) byte-buffer wrappers and `QbeUnit`
packaging for `P256ADX` (`p256_mul` and `p256_sqr`):
- `p256MulLimbsFn` (`"p256_mul_limbs"`): verifies `32`-byte lengths and `< p256` bounds before
  invoking branch-free `p256_mul(out, pa, pb)`.
- `p256SqrLimbsFn` (`"p256_sqr_limbs"`): verifies `32`-byte length and `< p256` bound before
  invoking branch-free `p256_sqr(out, pa)`.
- `p256Unit : QbeUnit`, `p256MulProc : NativeProc`, `p256SqrProc : NativeProc` consumed by the
  dual-ISA x86-64 & AArch64 `Realization byteSem` certificates.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256Cert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bignum LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Examples.FiatCrypto.WeightStream LeanQbe.T.Examples.FiatCrypto.P256ADX

/-! ## 1. Little-Endian `u64` Limb Marshaling Bridges -/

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
      dsimp only [bs2]; rw [List.length_drop, hlen]; omega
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
    rw [ih]; rfl

private theorem array64_eq_bytes64_At (p : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = Eq ((bytes64 xs).At p) := by
  funext m; apply propext; constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p xs h hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 xs))).symm
  · intro hm; rw [← hm]; exact array64_bytes p xs h

private theorem eq_At_to_array64 {p : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) :
    ∃ xs : List (BitVec 64),
      xs.length = k ∧ limbsVal xs = littleEndian bs ∧ Eq (bs.At p) = array64 p xs := by
  obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 k bs hlen
  refine ⟨xs, hxs, ?_, ?_⟩
  · rw [← hbx, littleEndian_bytes64]
  · rw [array64_eq_bytes64_At p xs (hxs ▸ hk), hbx]

private theorem bytes64_rep4 : bytes64 (List.replicate 4 0#64) = List.replicate 32 0 := by decide

/-! ## 2. QBE Byte-Buffer Wrappers (`p256_mul_limbs`, `p256_sqr_limbs`) -/

@[expose] public section

/-- Constant-time 4-limb comparison `limbsVal [x0, x1, x2, x3] < p256`. -/
def ltP256K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨p256_0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨p256_1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨p256_2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨p256_3⟩, %w2
    ⟨k w3⟩
  }

def callVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, ()) (fun _ => k)

def callVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, Arg.var c, ())
    (fun _ => k)

/-- Byte-buffer wrapper around `p256_mul(out, pa, pb)` checking 32-byte lengths and `< p256`. -/
def p256MulLimbsFn : Fn :=
  tqbe $p256_mul_limbs(%out:l, %pa:l, %alen:l, %pb:l, %blen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %okb =b ceql %blen, 32
      jnz %okb, {
        %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
        %lta:b <- ltP256K(%a0, %a1, %a2, %a3)
        jnz %lta, {
          %b0:l, %b1:l, %b2:l, %b3:l <- load4K(%pb)
          %ltb:b <- ltP256K(%b0, %b1, %b2, %b3)
          jnz %ltb, {
            ⟨callVoid3K "p256_mul" out pa pb (.ret (Arg.imm 1#64, ()))⟩
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Byte-buffer wrapper around `p256_sqr(out, pa)` checking 32-byte length and `< p256`. -/
def p256SqrLimbsFn : Fn :=
  tqbe $p256_sqr_limbs(%out:l, %pa:l, %alen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
      %lta:b <- ltP256K(%a0, %a1, %a2, %a3)
      jnz %lta, {
        ⟨callVoid2K "p256_sqr" out pa (.ret (Arg.imm 1#64, ()))⟩
      }, { ret 0 }
    }, { ret 0 }
  }

/-- 4-function module bundling `p256_mul`, `p256_sqr`, and their `NativeProc` wrappers. -/
def p256NativeMod : Module :=
  ⟨[p256MulFn, p256SqrFn, p256MulLimbsFn, p256SqrLimbsFn], [], []⟩

/-! ## 3. Native ABIs, Domains, and Postconditions -/

def p256MulAbi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .ptr 1, .len 1] #[32] #[(0, 32)]

def p256SqrAbi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0] #[32] #[(0, 32)]

def p256MulDom : NativeDom := nativeArenaDom p256MulAbi maxNativeArenaBytes
def p256SqrDom : NativeDom := nativeArenaDom p256SqrAbi maxNativeArenaBytes

/-- Byte-level postcondition for `p256_mul_limbs`. -/
def p256MulPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 32 ∧ ins[1].length = 32 ∧
      littleEndian ins[0] < p256 ∧ littleEndian ins[1] < p256)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 32 ∧
    littleEndian ins[0] < p256 ∧ littleEndian ins[1] < p256 ∧
    littleEndian obs.outs[0]! = p256MontMul (littleEndian ins[0]) (littleEndian ins[1]) ∧
    littleEndian obs.outs[0]! < p256)

/-- Byte-level postcondition for `p256_sqr_limbs`. -/
def p256SqrPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 0 < ins.size) →
    (obs.rc = 1#64 ↔ ins[0].length = 32 ∧ littleEndian ins[0] < p256)) ∧
  (obs.rc = 1#64 → (h : 0 < ins.size) →
    ins[0].length = 32 ∧ littleEndian ins[0] < p256 ∧
    littleEndian obs.outs[0]! = p256MontSqr (littleEndian ins[0]) ∧
    littleEndian obs.outs[0]! < p256)

def p256MulLimbsEnvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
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
          littleEndian in0 < p256 ∧ littleEndian in1 < p256) →
        (rc = 1#64 →
          littleEndian outBs = p256MontMul (littleEndian in0) (littleEndian in1) ∧
          littleEndian outBs < p256) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' →
        Q (rc, ()) m'

def p256SqrLimbsEnvSpec : Spec [i64, i64, i64] [i64] :=
  fun (out, pa, alen, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ in0.length = 32 ∧ littleEndian in0 < p256) →
        (rc = 1#64 →
          littleEndian outBs = p256MontSqr (littleEndian in0) ∧
          littleEndian outBs < p256) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' →
        Q (rc, ()) m'

def p256NativeEnv : Env
  | "p256_mul", [.bits 64, .bits 64, .bits 64], [] => p256MulSpec
  | "p256_sqr", [.bits 64, .bits 64], [] => p256SqrSpec
  | "p256_mul_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256MulLimbsEnvSpec
  | "p256_sqr_limbs", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256SqrLimbsEnvSpec
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 4. Wrapper WP Proofs, `ModuleOk`, `QbeUnit`, & `NativeProc`s -/

private theorem bv64_ofNat_eq_32_iff {n : Nat} (hn : n ≤ maxNativeArenaBytes) :
    BitVec.ofNat 64 n = 32#64 ↔ n = 32 := by
  have hlt : n < 2 ^ 64 := by unfold maxNativeArenaBytes at hn; omega
  constructor
  · intro h; have := congrArg BitVec.toNat h; simpa [Nat.mod_eq_of_lt hlt] using this
  · intro h; subst h; decide

private theorem ltP256K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64) (k : Bool → Expr Val Cont rs)
    (hk : ∀ w : Bool, (w = true ↔ limbsVal [x0, x1, x2, x3] < p256) → wp Γ Q X (k w) m) :
    wp Γ Q X (ltP256K x0 x1 x2 x3 k) m := by
  unfold ltP256K
  repeat (refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  rename_i d0 w0 h0 d1 w1 h1 d2 w2 h2 d3 w3 h3
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  have hsub := sub4_base (B := 2 ^ 64) h0 h1 h2 h3
  have hp : p256_0.toNat + 2 ^ 64 * (p256_1.toNat +
      2 ^ 64 * (p256_2.toNat + 2 ^ 64 * p256_3.toNat)) = p256 := by
    simpa [limbsVal4_eq] using limbsVal_p256
  have hsum : limbsVal [d0, d1, d2, d3] + p256 =
      limbsVal [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [limbsVal4_eq, limbsVal4_eq, ← hp,
      show (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) by decide]
    exact hsub
  have hd_lt : limbsVal [d0, d1, d2, d3] < 2 ^ 256 := limbsVal4_lt_pow256 d0 d1 d2 d3
  have hx_lt : limbsVal [x0, x1, x2, x3] < 2 ^ 256 := limbsVal4_lt_pow256 x0 x1 x2 x3
  have hp_lt : p256 < 2 ^ 256 := p256_lt_pow256
  refine hk w3 ?_
  generalize limbsVal [d0, d1, d2, d3] = dv at hsum hd_lt
  generalize limbsVal [x0, x1, x2, x3] = xv at hsum hx_lt ⊢
  generalize (2 : Nat) ^ 256 = M at hsum hd_lt hx_lt hp_lt
  clear h0 h1 h2 h3 hsub hp
  cases w3
  · change dv + p256 = xv + 0 * M at hsum
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by omega⟩
  · change dv + p256 = xv + 1 * M at hsum
    exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem p256MulLimbs_wp (Γ : Env)
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256MulLimbsEnvSpec args m Q X →
      Func.wp Γ p256MulLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X
    ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, p256MulLimbsFn]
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
      refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm') ?_
      refine ltP256K_spec a0 a1 a2 a3 _ fun wA hwA => ?_
      t_wp_unfold
      refine ⟨fun hta => ?_, fun hta => ?_⟩
      · have haLt : limbsVal [a0, a1, a2, a3] < p256 := hwA.mp hta
        refine load4K_spec b0 b1 b2 b3 (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm') ?_
        refine ltP256K_spec b0 b1 b2 b3 _ fun wB hwB => ?_
        t_wp_unfold
        refine ⟨fun htb => ?_, fun htb => ?_⟩
        · have hbLt : limbsVal [b0, b1, b2, b3] < p256 := hwB.mp htb
          dsimp only [callVoid3K, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hMul (out, pa, pb, ()) m _ _
            ⟨[a0, a1, a2, a3], [b0, b1, b2, b3], out0, R, rfl, rfl, hout0, haLt, hbLt, hm',
              fun rs m' hrs hmont _ hlt hm'' => ?_⟩,
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [← hAtRs, hAtA, hAtB]; exact sep_ac hm''
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            ⟨fun _ => ⟨hlen0, hlen1, hvalA ▸ haLt, hvalB ▸ hbLt⟩, fun _ => rfl⟩
            (fun _ => ⟨by rw [littleEndian_bytes64, hmont, hvalA, hvalB],
              by rw [littleEndian_bytes64]; exact hlt⟩)
            hmOut
        · have hbGe : ¬ littleEndian in1 < p256 := by
            rw [← hvalB]; intro h; have h1 := hwB.mpr h; rw [htb] at h1
            exact Bool.false_ne_true h1
          exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hbGe⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have haGe : ¬ littleEndian in0 < p256 := by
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

private theorem p256SqrLimbs_wp (Γ : Env)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X) :
    ∀ args m Q X, p256SqrLimbsEnvSpec args m Q X →
      Func.wp Γ p256SqrLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, rfl, hQ⟩
  dsimp only [Func.wp, p256SqrLimbsFn]
  t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 32 := (bv64_ofNat_eq_32_iff hle0).mp hoka
    obtain ⟨as, has, hvalA, hAtA⟩ := eq_At_to_array64 (p := pa) 4 (by decide) hlen0
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at has
    let out0 : List (BitVec 64) := List.replicate 4 0#64
    have hout0 : out0.length = 4 := List.length_replicate
    have hAtOut : Eq ((List.replicate 32 0).At out) = array64 out out0 := by
      rw [array64_eq_bytes64_At out out0 (by simp [out0]), ← bytes64_rep4]
    have hm' : (array64 out out0 ⋆ array64 pa [a0, a1, a2, a3] ⋆ R) m := by
      rw [← hAtA, ← hAtOut]; exact sep_ac hm
    refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm') ?_
    refine ltP256K_spec a0 a1 a2 a3 _ fun wA hwA => ?_
    t_wp_unfold
    refine ⟨fun hta => ?_, fun hta => ?_⟩
    · have haLt : limbsVal [a0, a1, a2, a3] < p256 := hwA.mp hta
      dsimp only [callVoid2K, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hSqr (out, pa, ()) m _ _
        ⟨[a0, a1, a2, a3], out0, R, rfl, hout0, haLt, hm',
          fun rs m' hrs hmont _ hlt hm'' => ?_⟩,
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ R) m' := by
        rw [← hAtRs, hAtA]; exact sep_ac hm''
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        ⟨fun _ => ⟨hlen0, hvalA ▸ haLt⟩, fun _ => rfl⟩
        (fun _ => ⟨by rw [littleEndian_bytes64, hmont, hvalA],
          by rw [littleEndian_bytes64]; exact hlt⟩)
        hmOut
    · have haGe : ¬ littleEndian in0 < p256 := by
        rw [← hvalA]; intro h; have h1 := hwA.mpr h; rw [hta] at h1; exact Bool.false_ne_true h1
      exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h haGe⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_32_iff hle0).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem p256MulLimbs_wf : Fn.Wf p256MulLimbsFn := by t_wf_reify
private theorem p256SqrLimbs_wf : Fn.Wf p256SqrLimbsFn := by t_wf_reify
private theorem p256NativeMod_acyclic : p256NativeMod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for the 4-function `p256NativeMod` unit (`<= std3`). -/
public theorem p256NativeMod_ok : ModuleOk p256NativeEnv p256NativeMod :=
  Module.moduleOk_of_checkAcyclic p256NativeMod_acyclic
    (fun _ h => by
      simp only [p256NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact p256Mul_wf
      · exact p256Sqr_wf
      · exact p256MulLimbs_wf
      · exact p256SqrLimbs_wf)
    (fun _ h xs m Q X hc => by
      simp only [p256NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact p256Mul_correct p256NativeEnv xs m Q X hc
      · exact p256Sqr_correct p256NativeEnv xs m Q X hc
      · exact p256MulLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact p256SqrLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) xs m Q X hc)

/-- Verified arch-free `QbeUnit` exporting `p256_mul`, `p256_sqr`, `p256_mul_limbs`, and
`p256_sqr_limbs`. -/
@[expose] public def p256Unit : QbeUnit :=
  ⟨p256NativeMod, p256NativeEnv, p256NativeMod_ok⟩

private theorem list_len0_le_sum {xs : List (List UInt8)} (h : 1 ≤ xs.length) :
    xs[0].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, rest⟩
  · simp at h
  · simp

private theorem list_len0_add_len1_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem arena_unpack_2_1 {ins : NativeInputs}
    (hdom : p256MulDom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[32])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest p2 b2,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧ scrBufs = [(p2, b2)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      (∃ h : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧ b2 = List.replicate 32 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq ((List.replicate 32 0).At p2) ⋆
        arenaMem inRest) m := by
  have hdom' : p256MulAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        p256MulAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + 32 ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [p256MulAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, p256MulAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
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
        have hb2 : b2 = List.replicate 32 0 := by simpa using hscrEq 0 (by simp)
        have htl : 2 ≤ ins.toList.length := by simpa using hinsLen
        have hpair := list_len0_add_len1_le_sum (xs := ins.toList) htl
        have hlen0 : b0.length ≤ maxNativeArenaBytes := by
          rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega
        have hlen1 : b1.length ≤ maxNativeArenaBytes := by
          rw [hb1]; change (ins.toList[1]'(by omega)).length ≤ _; omega
        have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq ((List.replicate 32 0).At p2) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hb2] at hm; exact sep_ac hm
        exact ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1,
          ⟨hinsLen, hb0, hb1⟩, hb2, hm'⟩
      · simp at hscrLen1

private theorem arena_unpack_1_1 {ins : NativeInputs}
    (hdom : p256SqrDom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[32])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 inRest p1 b1,
      inBufs = (p0, b0) :: inRest ∧ scrBufs = [(p1, b1)] ∧
      b0.length ≤ maxNativeArenaBytes ∧
      (∃ h : 0 < ins.size, b0 = ins[0]) ∧ b1 = List.replicate 32 0 ∧
      (Eq (b0.At p0) ⋆ Eq ((List.replicate 32 0).At p1) ⋆ arenaMem inRest) m := by
  have hdom' : p256SqrAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        p256SqrAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + 32 ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [p256SqrAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, p256SqrAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen1 : 1 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen1
  · rcases scrBufs with _ | ⟨⟨p1, b1⟩, scrRest⟩
    · simp at hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
        have hb1 : b1 = List.replicate 32 0 := by simpa using hscrEq 0 (by simp)
        have htl : 1 ≤ ins.toList.length := by simpa using hinsLen
        have hone := list_len0_le_sum (xs := ins.toList) htl
        have hlen0 : b0.length ≤ maxNativeArenaBytes := by
          rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega
        have hm' : (Eq (b0.At p0) ⋆ Eq ((List.replicate 32 0).At p1) ⋆ arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hb1] at hm; exact sep_ac hm
        exact ⟨p0, b0, inRest, p1, b1, rfl, rfl, hlen0, ⟨hinsLen, hb0⟩, hb1, hm'⟩
      · simp at hscrLen1

private theorem arenaReadsOuts_single_at {m' : Mem 64} {p2 : BitVec 64} {b2 outBs : List UInt8}
    {R : Mem 64 → Prop} (houtLen : outBs.length ≤ 2 ^ 64) (hm' : (Eq (outBs.At p2) ⋆ R) m') :
    ArenaReadsOuts m' [(p2, b2)] #[(0, outBs.length)] #[outBs] :=
  ArenaReadsOuts.singleton (by simpa [List.getD] using loadBytes_sep_At houtLen hm')

/-- Arch-free `QbeCallSpec` proof for `p256_mul_limbs`. -/
public theorem p256Mul_callSpec :
    QbeCallSpec p256Unit "p256_mul_limbs" p256MulAbi p256MulDom p256MulPost := by
  refine ⟨p256MulLimbsFn.body,
    by simp [p256Unit, p256NativeMod, p256MulLimbsFn, nativeSig, p256MulAbi, NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine p256MulLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hr := arenaReadsOuts_single_at (b2 := b2) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [p256MulAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
      have ⟨h5, h6⟩ := hval hrc
      rw [← hb0, ← hb1]
      exact ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Arch-free `QbeCallSpec` proof for `p256_sqr_limbs`. -/
public theorem p256Sqr_callSpec :
    QbeCallSpec p256Unit "p256_sqr_limbs" p256SqrAbi p256SqrDom p256SqrPost := by
  refine ⟨p256SqrLimbsFn.body,
    by simp [p256Unit, p256NativeMod, p256SqrLimbsFn, nativeSig, p256SqrAbi, NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, inRest, p1, b1, rfl, rfl, hlen0, ⟨_, hb0⟩, _, hm'⟩ :=
    arena_unpack_1_1 hdom hin hscr hm
  refine p256SqrLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, arenaMem inRest, hlen0, hm', rfl,
      fun rc outBs m' hlen h01 hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p1, b1)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some] at hmOut
    have hr := arenaReadsOuts_single_at (b2 := b1) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p1) ⋆ (Eq (b0.At p0) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [p256SqrAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, fun _ => by rw [← hb0]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2⟩ := hiff.mp hrc
      have ⟨h3, h4⟩ := hval hrc
      rw [← hb0]
      exact ⟨h1, h2, h3, h4⟩⟩

@[expose] public def p256MulProc : NativeProc where
  unit := p256Unit
  fn := "p256_mul_limbs"
  abi := p256MulAbi
  dom := p256MulDom
  post := p256MulPost
  spec := p256Mul_callSpec

@[expose] public def p256SqrProc : NativeProc where
  unit := p256Unit
  fn := "p256_sqr_limbs"
  abi := p256SqrAbi
  dom := p256SqrDom
  post := p256SqrPost
  spec := p256Sqr_callSpec

public theorem p256MulDom_sized32 (a b : Nat) :
    p256MulDom (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) = true := by
  rw [p256MulDom, nativeArenaDom_sizedInputs]
  have hsum : (#[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b].toList.map SizedBytes.len).sum =
      64 := rfl
  have hsz : (#[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b] : Array SizedBytes).size = 2 := rfl
  simp only [nativeArenaDomSized, p256MulAbi, NativeAbi.ofArgs, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed, maxNativeArenaBytes, hsum, hsz, Bool.and_eq_true, decide_eq_true_eq,
    List.all_cons, List.all_nil, List.sum_cons, List.sum_nil]
  simp

public theorem p256SqrDom_sized32 (a : Nat) :
    p256SqrDom (sizedInputs #[SizedBytes.ofNat 32 a]) = true := by
  rw [p256SqrDom, nativeArenaDom_sizedInputs]
  have hsum : (#[SizedBytes.ofNat 32 a].toList.map SizedBytes.len).sum = 32 := rfl
  have hsz : (#[SizedBytes.ofNat 32 a] : Array SizedBytes).size = 1 := rfl
  simp only [nativeArenaDomSized, p256SqrAbi, NativeAbi.ofArgs, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed, maxNativeArenaBytes, hsum, hsz, Bool.and_eq_true, decide_eq_true_eq,
    List.all_cons, List.all_nil, List.sum_cons, List.sum_nil]
  simp

/-! ## 5. Strict `<= std3` Axiom Assertions (Arch-Free Layer) -/

#assert_std3 Saturated.addMulSmall_correct
#assert_std3 Saturated.length_mul
#assert_std3 productScanK_spec
#assert_std3 condSubK_spec
#assert_std3 p256Mul_correct
#assert_std3 p256Mul_alias_left
#assert_std3 p256Mul_alias_right
#assert_std3 p256Mul_alias_self
#assert_std3 p256Sqr_correct
#assert_std3 p256Sqr_alias_inplace
#assert_std3 p256Mul_isCT
#assert_std3 p256Sqr_isCT
#assert_std3 p256Unit
#assert_std3 p256MulProc
#assert_std3 p256SqrProc

end LeanQbe.T.Examples.FiatCrypto.P256Cert
