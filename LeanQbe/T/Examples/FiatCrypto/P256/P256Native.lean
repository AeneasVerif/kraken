module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXSpec
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Dual-Arch Bundle for `P256ADX`
(`FiatCrypto.P256.P256Native`)

Portable, ISA-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer wrappers and `QbeUnit`
packaging for `P256ADX` (`p256_mul` and `p256_sqr`):
- `p256MulLimbsFn` (`"p256_mul_limbs"`) and `p256SqrLimbsFn` (`"p256_sqr_limbs"`): validate
  32-byte lengths and `< p256` bounds before invoking branch-free `p256_mul` / `p256_sqr`.
- `p256Unit : QbeUnit`, `p256MulProc : NativeProc`, `p256SqrProc : NativeProc`, reusing
  `Kit.LimbNative` (`fiatBinAbi 32`, `fiatUnaryAbi 32`, `arena_unpack_2_1`, `arena_unpack_1_1`).
- `DualArchP256Cert`: arch-parametric dual-ISA (`x86-64` & `AArch64`) `byteSem` bundle proving
  dual-arch `CodeImage.Spec`, totality (`exists_returns`), and byte-for-byte cross-architecture
  observation agreement (`x86-64 ≡ AArch64`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat

@[expose] public section

/-! ## 1. Byte-Buffer Wrappers (`p256_mul_limbs`, `p256_sqr_limbs`) & Native Contracts -/

/-- Constant-time 4-limb `< p256` comparison (`limbsVal [x0, x1, x2, x3] < p256`). -/
def ltP256K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨P256ADX.p256_0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨P256ADX.p256_1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨P256ADX.p256_2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨P256ADX.p256_3⟩, %w2
    ⟨k w3⟩
  }

/-- Void 2-argument call helper. -/
def callVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, ()) (fun _ => k)

/-- Void 3-argument call helper. -/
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

/-- Binary 32-byte C ABI `(out, pa, alen, pb, blen) -> rc` via `Kit.fiatBinAbi 32`. -/
def p256MulAbi : NativeAbi := fiatBinAbi 32

/-- Unary 32-byte C ABI `(out, pa, alen) -> rc` via `Kit.fiatUnaryAbi 32`. -/
def p256SqrAbi : NativeAbi := fiatUnaryAbi 32

/-- Arena domain for `p256_mul_limbs`. -/
def p256MulDom : NativeDom := fiatBinDom 32

/-- Arena domain for `p256_sqr_limbs`. -/
def p256SqrDom : NativeDom := fiatUnaryDom 32

/-- Byte-level postcondition for `p256_mul_limbs` (pinning exact `obs.outs` bytes on both success
and failure so cross-architecture observations are uniquely determined). -/
def p256MulPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 0#64 → obs.outs[0]! = List.replicate 32 0) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 32 ∧ ins[1].length = 32 ∧
      littleEndian ins[0] < P256ADX.p256 ∧ littleEndian ins[1] < P256ADX.p256)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 32 ∧
    littleEndian ins[0] < P256ADX.p256 ∧ littleEndian ins[1] < P256ADX.p256 ∧
    littleEndian obs.outs[0]! =
      P256ADX.p256MontMul (littleEndian ins[0]) (littleEndian ins[1]) ∧
    littleEndian obs.outs[0]! < P256ADX.p256 ∧
    bvVals (decodeLimbs64 4 obs.outs[0]!) =
      P256ADX.p256Mul (bvVals (decodeLimbs64 4 ins[0])) (bvVals (decodeLimbs64 4 ins[1])))

/-- Byte-level postcondition for `p256_sqr_limbs`. -/
def p256SqrPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 0#64 → obs.outs[0]! = List.replicate 32 0) ∧
  ((h : 0 < ins.size) →
    (obs.rc = 1#64 ↔ ins[0].length = 32 ∧ littleEndian ins[0] < P256ADX.p256)) ∧
  (obs.rc = 1#64 → (h : 0 < ins.size) →
    ins[0].length = 32 ∧ littleEndian ins[0] < P256ADX.p256 ∧
    littleEndian obs.outs[0]! = P256ADX.p256MontSqr (littleEndian ins[0]) ∧
    littleEndian obs.outs[0]! < P256ADX.p256 ∧
    bvVals (decodeLimbs64 4 obs.outs[0]!) =
      P256ADX.p256Sqr (bvVals (decodeLimbs64 4 ins[0])))

/-- Environment specification for `p256_mul_limbs`. -/
def p256MulLimbsEnvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 32 0) →
        (rc = 1#64 ↔
          in0.length = 32 ∧ in1.length = 32 ∧
          littleEndian in0 < P256ADX.p256 ∧ littleEndian in1 < P256ADX.p256) →
        (rc = 1#64 →
          littleEndian outBs = P256ADX.p256MontMul (littleEndian in0) (littleEndian in1) ∧
          littleEndian outBs < P256ADX.p256 ∧
          bvVals (decodeLimbs64 4 outBs) =
            P256ADX.p256Mul (bvVals (decodeLimbs64 4 in0)) (bvVals (decodeLimbs64 4 in1))) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' →
        Q (rc, ()) m'

/-- Environment specification for `p256_sqr_limbs`. -/
def p256SqrLimbsEnvSpec : Spec [i64, i64, i64] [i64] :=
  fun (out, pa, alen, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 32 0) →
        (rc = 1#64 ↔ in0.length = 32 ∧ littleEndian in0 < P256ADX.p256) →
        (rc = 1#64 →
          littleEndian outBs = P256ADX.p256MontSqr (littleEndian in0) ∧
          littleEndian outBs < P256ADX.p256 ∧
          bvVals (decodeLimbs64 4 outBs) = P256ADX.p256Sqr (bvVals (decodeLimbs64 4 in0))) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' →
        Q (rc, ()) m'

/-- Contract environment for `p256NativeMod`. -/
def p256NativeEnv : Env
  | "p256_mul",       [.bits 64, .bits 64, .bits 64], [] => p256MulSpec
  | "p256_sqr",       [.bits 64, .bits 64],           [] => p256SqrSpec
  | "p256_mul_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256MulLimbsEnvSpec
  | "p256_sqr_limbs", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256SqrLimbsEnvSpec
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. Wrapper WP Proofs, `ModuleOk`, `QbeUnit`, & `NativeProc`s -/

public section

private theorem limbsVal_decodeLimbs64_32 {bs : List UInt8} (hlen : bs.length = 32) :
    limbsVal (decodeLimbs64 4 bs) = littleEndian bs := by
  have hb := bytes64_decodeLimbs64 4 bs hlen
  have hl := littleEndian_bytes64 (decodeLimbs64 4 bs)
  rw [hb] at hl
  exact hl.symm

private theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

private theorem limbsVal_p256_bv :
    limbsVal [P256ADX.p256_0, P256ADX.p256_1, P256ADX.p256_2, P256ADX.p256_3] = P256ADX.p256 := by
  decide

private theorem ltP256K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64) (k : Bool → Expr Val Cont rs)
    (hk : ∀ w : Bool, (w = true ↔ limbsVal [x0, x1, x2, x3] < P256ADX.p256) → wp Γ Q X (k w) m) :
    wp Γ Q X (ltP256K x0 x1 x2 x3 k) m := by
  unfold ltP256K
  repeat (refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  rename_i d0 w0 h0 d1 w1 h1 d2 w2 h2 d3 w3 h3
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  have hsub := sub4_base (B := 2 ^ 64) h0 h1 h2 h3
  have hp : P256ADX.p256_0.toNat + 2 ^ 64 * (P256ADX.p256_1.toNat +
      2 ^ 64 * (P256ADX.p256_2.toNat + 2 ^ 64 * P256ADX.p256_3.toNat)) = P256ADX.p256 := by
    simpa [limbsVal4_eq] using limbsVal_p256_bv
  have hsum : limbsVal [d0, d1, d2, d3] + P256ADX.p256 =
      limbsVal [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [limbsVal4_eq, limbsVal4_eq, ← hp,
      show (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) by decide]
    exact hsub
  have hd_lt : limbsVal [d0, d1, d2, d3] < 2 ^ 256 := limbsVal4_lt_pow256 d0 d1 d2 d3
  have hx_lt : limbsVal [x0, x1, x2, x3] < 2 ^ 256 := limbsVal4_lt_pow256 x0 x1 x2 x3
  have hp_lt : P256ADX.p256 < 2 ^ 256 := P256ADX.p256_lt_pow256
  refine hk w3 ?_
  generalize limbsVal [d0, d1, d2, d3] = dv at hsum hd_lt
  generalize limbsVal [x0, x1, x2, x3] = xv at hsum hx_lt ⊢
  generalize (2 : Nat) ^ 256 = M at hsum hd_lt hx_lt hp_lt
  clear h0 h1 h2 h3 hsub hp
  cases w3
  · change dv + P256ADX.p256 = xv + 0 * M at hsum
    exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => by omega⟩
  · change dv + P256ADX.p256 = xv + 1 * M at hsum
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
  · have hlen0 : in0.length = 32 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 32 := (bv64_ofNat_eq_iff hle1 (by decide)).mp hokb
      have hAtA := eq_At_to_array64_n (p := pa) 4 (by decide) hlen0
      have hAtB := eq_At_to_array64_n (p := pb) 4 (by decide) hlen1
      have hvalA := limbsVal_decodeLimbs64_32 hlen0
      have hvalB := limbsVal_decodeLimbs64_32 hlen1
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
      refine ltP256K_spec a0 a1 a2 a3 _ fun wA hwA => ?_
      t_wp_unfold
      refine ⟨fun hta => ?_, fun hta => ?_⟩
      · have haLt : limbsVal [a0, a1, a2, a3] < P256ADX.p256 := hwA.mp hta
        refine load4K_spec b0 b1 b2 b3 (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm') ?_
        refine ltP256K_spec b0 b1 b2 b3 _ fun wB hwB => ?_
        t_wp_unfold
        refine ⟨fun htb => ?_, fun htb => ?_⟩
        · have hbLt : limbsVal [b0, b1, b2, b3] < P256ADX.p256 := hwB.mp htb
          dsimp only [callVoid3K, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hMul (out, pa, pb, ()) m _ _
            (Or.inl ⟨[a0, a1, a2, a3], [b0, b1, b2, b3], out0, R, rfl, rfl, hout0, hbLt, hm',
              fun rs m' hrs ⟨_, hrel_if⟩ hm'' => ?_⟩),
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          obtain ⟨hlt, hmont, hbv⟩ := hrel_if haLt
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [hAtRs, ← hdecA, ← hdecB, ← hAtA, ← hAtB] at hm''; exact hm''
          have hdecRs : decodeLimbs64 4 (bytes64 rs) = rs := by
            simpa [hrs] using decodeLimbs64_bytes64 rs
          rw [← hdecA] at haLt hmont hbv
          rw [← hdecB] at hbLt hmont hbv
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            (fun h => absurd h (by decide))
            ⟨fun _ => ⟨hlen0, hlen1, hvalA ▸ haLt, hvalB ▸ hbLt⟩, fun _ => rfl⟩
            (fun _ => ⟨by rw [littleEndian_bytes64, hmont, hvalA, hvalB],
              by rw [littleEndian_bytes64]; exact hlt,
              by rw [hdecRs]; exact hbv⟩)
            hmOut
        · have hbGe : ¬ littleEndian in1 < P256ADX.p256 := by
            rw [← hvalB, hdecB]; intro h; have h1 := hwB.mpr h; rw [htb] at h1
            exact Bool.false_ne_true h1
          exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
            (fun _ => rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hbGe⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have haGe : ¬ littleEndian in0 < P256ADX.p256 := by
          rw [← hvalA, hdecA]; intro h; have h1 := hwA.mpr h; rw [hta] at h1
          exact Bool.false_ne_true h1
        exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
          (fun _ => rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h haGe⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 32 := fun h => hokb ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
      exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
        (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
      (fun _ => rfl)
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
  · have hlen0 : in0.length = 32 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    have hAtA := eq_At_to_array64_n (p := pa) 4 (by decide) hlen0
    have hvalA := limbsVal_decodeLimbs64_32 hlen0
    obtain ⟨a0, a1, a2, a3, hdecA⟩ := list4_bv_eq (decodeLimbs64_length 4 in0)
    let out0 : List (BitVec 64) := List.replicate 4 0#64
    have hout0 : out0.length = 4 := List.length_replicate
    have hAtOut : Eq ((List.replicate 32 0).At out) = array64 out out0 := by
      rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
    have hm' : (array64 out out0 ⋆ array64 pa [a0, a1, a2, a3] ⋆ R) m := by
      rw [← hdecA, ← hAtA, ← hAtOut]; exact sep_ac hm
    refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm') ?_
    refine ltP256K_spec a0 a1 a2 a3 _ fun wA hwA => ?_
    t_wp_unfold
    refine ⟨fun hta => ?_, fun hta => ?_⟩
    · have haLt : limbsVal [a0, a1, a2, a3] < P256ADX.p256 := hwA.mp hta
      have haSqrBnd : limbsVal [a0, a1, a2, a3] < 2 ^ 256 - 2 ^ 223 :=
        Nat.lt_trans haLt P256ADX.p256_lt_sqr_bound
      dsimp only [callVoid2K, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hSqr (out, pa, ()) m _ _
        (Or.inl ⟨[a0, a1, a2, a3], out0, R, rfl, hout0, haSqrBnd, hm',
          fun rs m' hrs ⟨_, hlt, hmont, hbv⟩ hm'' => ?_⟩),
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ R) m' := by
        rw [hAtRs, ← hdecA, ← hAtA] at hm''; exact hm''
      have hdecRs : decodeLimbs64 4 (bytes64 rs) = rs := by
        simpa [hrs] using decodeLimbs64_bytes64 rs
      rw [← hdecA] at haLt hmont hbv
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        (fun h => absurd h (by decide))
        ⟨fun _ => ⟨hlen0, hvalA ▸ haLt⟩, fun _ => rfl⟩
        (fun _ => ⟨by rw [littleEndian_bytes64, hmont, hvalA],
          by rw [littleEndian_bytes64]; exact hlt,
          by rw [hdecRs]; exact hbv⟩)
        hmOut
    · have haGe : ¬ littleEndian in0 < P256ADX.p256 := by
        rw [← hvalA, hdecA]; intro h; have h1 := hwA.mpr h; rw [hta] at h1
        exact Bool.false_ne_true h1
      exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
        (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h haGe⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl)
      (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem p256MulLimbs_wf : Fn.Wf p256MulLimbsFn := by t_wf_reify
private theorem p256SqrLimbs_wf : Fn.Wf p256SqrLimbsFn := by t_wf_reify
private theorem p256NativeMod_acyclic : p256NativeMod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for the 4-function `p256NativeMod` unit (`<= std3`). -/
theorem p256NativeMod_ok : ModuleOk p256NativeEnv p256NativeMod :=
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
      · exact p256_mul_correct p256NativeEnv xs m Q X hc
      · exact p256_sqr_correct p256NativeEnv xs m Q X hc
      · exact p256MulLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact p256SqrLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) xs m Q X hc)

end

@[expose] public section

/-- Verified arch-free `QbeUnit` exporting `p256_mul`, `p256_sqr`, `p256_mul_limbs`, and
`p256_sqr_limbs`. -/
def p256Unit : QbeUnit :=
  ⟨p256NativeMod, p256NativeEnv, p256NativeMod_ok⟩

end

public section

/-- Arch-free `QbeCallSpec` proof for `p256_mul_limbs`. -/
theorem p256Mul_callSpec :
    QbeCallSpec p256Unit "p256_mul_limbs" p256MulAbi p256MulDom p256MulPost := by
  refine ⟨p256MulLimbsFn.body,
    by simp [p256Unit, p256NativeMod, p256MulLimbsFn, nativeSig, p256MulAbi, fiatBinAbi,
      NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine p256MulLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 h0eq hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hr := arenaReadsOuts_single_at (b := b2) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [p256MulAbi, fiatBinAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, h0eq, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
      have ⟨h5, h6, h7⟩ := hval hrc
      rw [← hb0, ← hb1]
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Arch-free `QbeCallSpec` proof for `p256_sqr_limbs`. -/
theorem p256Sqr_callSpec :
    QbeCallSpec p256Unit "p256_sqr_limbs" p256SqrAbi p256SqrDom p256SqrPost := by
  refine ⟨p256SqrLimbsFn.body,
    by simp [p256Unit, p256NativeMod, p256SqrLimbsFn, nativeSig, p256SqrAbi, fiatUnaryAbi,
      NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, inRest, p1, b1, rfl, rfl, hlen0, ⟨_, hb0⟩, _, hm'⟩ :=
    arena_unpack_1_1 hdom hin hscr hm
  refine p256SqrLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, arenaMem inRest, hlen0, hm', rfl,
      fun rc outBs m' hlen h01 h0eq hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p1, b1)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some] at hmOut
    have hr := arenaReadsOuts_single_at (b := b1) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p1) ⋆ (Eq (b0.At p0) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [p256SqrAbi, fiatUnaryAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, h0eq, fun _ => by rw [← hb0]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2⟩ := hiff.mp hrc
      have ⟨h3, h4, h5⟩ := hval hrc
      rw [← hb0]
      exact ⟨h1, h2, h3, h4, h5⟩⟩

end

@[expose] public section

/-- Verified `NativeProc` for `p256_mul_limbs`. -/
def p256MulProc : NativeProc where
  unit := p256Unit
  fn := "p256_mul_limbs"
  abi := p256MulAbi
  dom := p256MulDom
  post := p256MulPost
  spec := p256Mul_callSpec

/-- Verified `NativeProc` for `p256_sqr_limbs`. -/
def p256SqrProc : NativeProc where
  unit := p256Unit
  fn := "p256_sqr_limbs"
  abi := p256SqrAbi
  dom := p256SqrDom
  post := p256SqrPost
  spec := p256Sqr_callSpec

/-- Arch-parametric dual-ISA (`x86-64` & `AArch64`) `Realization byteSem` certificate bundle for
`p256Unit`. -/
structure DualArchP256Cert (x64Sem arm64Sem : NativeSem) where
  hx64Arch : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real : Realization x64Sem p256Unit
  arm64Real : Realization arm64Sem p256Unit
  hx64Mul : "p256_mul_limbs" ∈ x64Real.exports
  hx64Sqr : "p256_sqr_limbs" ∈ x64Real.exports
  harmMul : "p256_mul_limbs" ∈ arm64Real.exports
  harmSqr : "p256_sqr_limbs" ∈ arm64Real.exports

end

public section

theorem p256MulDom_sized32 (a b : Nat) :
    p256MulDom (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) = true :=
  fiatBinDom_sized 32 32 (SizedBytes.ofNat 32 a) (SizedBytes.ofNat 32 b) rfl rfl (by decide)

theorem p256SqrDom_sized32 (a : Nat) :
    p256SqrDom (sizedInputs #[SizedBytes.ofNat 32 a]) = true :=
  fiatUnaryDom_sized 32 32 (SizedBytes.ofNat 32 a) rfl (by decide)

/-- Dual-architecture `CodeImage.Spec` lifting for `p256_mul_limbs`. -/
theorem DualArchP256Cert.mul_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256MulDom "p256_mul_limbs" p256MulAbi p256MulPost ∧
    c.arm64Real.image.Spec arm64Sem p256MulDom "p256_mul_limbs" p256MulAbi p256MulPost :=
  ⟨c.x64Real.lift c.hx64Mul p256Mul_callSpec,
   c.arm64Real.lift c.harmMul p256Mul_callSpec⟩

/-- Dual-architecture `CodeImage.Spec` lifting for `p256_sqr_limbs`. -/
theorem DualArchP256Cert.sqr_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256SqrDom "p256_sqr_limbs" p256SqrAbi p256SqrPost ∧
    c.arm64Real.image.Spec arm64Sem p256SqrDom "p256_sqr_limbs" p256SqrAbi p256SqrPost :=
  ⟨c.x64Real.lift c.hx64Sqr p256Sqr_callSpec,
   c.arm64Real.lift c.harmSqr p256Sqr_callSpec⟩

private theorem array_size1_eq {α : Type} [Inhabited α] {a b : Array α}
    (ha : a.size = 1) (hb : b.size = 1)
    (h0 : a[0]! = b[0]!) : a = b := by
  rcases a with ⟨la⟩; rcases b with ⟨lb⟩
  rcases la with _ | ⟨x, _ | _⟩ <;> simp at ha
  rcases lb with _ | ⟨y, _ | _⟩ <;> simp at hb
  have hxy : x = y := by simpa using h0
  subst hxy; rfl

private theorem out_bytes_unique {b1 b2 : List UInt8} (h1 : b1.length = 32) (h2 : b2.length = 32)
    (hv : bvVals (decodeLimbs64 4 b1) = bvVals (decodeLimbs64 4 b2)) : b1 = b2 := by
  have hdec := bvVals_inj hv
  rw [← bytes64_decodeLimbs64 4 b1 h1, ← bytes64_decodeLimbs64 4 b2 h2, hdec]

/-- Byte-for-byte cross-architecture observation agreement (`x86-64 ≡ AArch64`) for
`p256_mul_limbs` across the entire `p256MulDom` arena domain. -/
theorem DualArchP256Cert.mul_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256MulDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_mul_limbs" p256MulAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_mul_limbs" p256MulAbi ins obsA) :
    obsX = obsA ∧ p256MulPost ins obsX := by
  have hpX : p256MulPost ins obsX := CodeImage.post_of_returns c.mul_dual_spec.1 hdom hrX
  have hpA : p256MulPost ins obsA := CodeImage.post_of_returns c.mul_dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := p256Mul_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p256MulAbi, fiatBinAbi, NativeAbi.ofArgs] at hwf
    omega
  rcases hpX with ⟨hszX, hlenX, hrcX, h0X, hiffX, h1X⟩
  rcases hpA with ⟨hszA, hlenA, hrcA, h0A, hiffA, h1A⟩
  have hrc_eq : obsX.rc = obsA.rc := by
    rcases hrcX with hx0 | hx1 <;> rcases hrcA with ha0 | ha1
    · rw [hx0, ha0]
    · exfalso
      have := (hiffX hins2).mpr ((hiffA hins2).mp ha1)
      rw [hx0] at this; exact absurd this (by decide)
    · exfalso
      have := (hiffA hins2).mpr ((hiffX hins2).mp hx1)
      rw [ha0] at this; exact absurd this (by decide)
    · rw [hx1, ha1]
  have hout0_eq : obsX.outs[0]! = obsA.outs[0]! := by
    rcases hrcX with hx0 | hx1
    · rw [h0X hx0, h0A (hrc_eq ▸ hx0)]
    · have ha1 : obsA.rc = 1#64 := hrc_eq ▸ hx1
      have hbvX := (h1X hx1 hins2).2.2.2.2.2.2
      have hbvA := (h1A ha1 hins2).2.2.2.2.2.2
      exact out_bytes_unique hlenX hlenA (hbvX.trans hbvA.symm)
  have hobs_eq : obsX = obsA := by
    rcases obsX with ⟨rc1, outs1⟩; rcases obsA with ⟨rc2, outs2⟩
    dsimp only at hrc_eq hszX hszA hout0_eq
    rw [hrc_eq, array_size1_eq hszX hszA hout0_eq]
  exact ⟨hobs_eq, hszX, hlenX, hrcX, h0X, hiffX, h1X⟩

/-- Byte-for-byte cross-architecture observation agreement (`x86-64 ≡ AArch64`) for
`p256_sqr_limbs` across the entire `p256SqrDom` arena domain. -/
theorem DualArchP256Cert.sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256SqrDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_sqr_limbs" p256SqrAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_sqr_limbs" p256SqrAbi ins obsA) :
    obsX = obsA ∧ p256SqrPost ins obsX := by
  have hpX : p256SqrPost ins obsX := CodeImage.post_of_returns c.sqr_dual_spec.1 hdom hrX
  have hpA : p256SqrPost ins obsA := CodeImage.post_of_returns c.sqr_dual_spec.2 hdom hrA
  have hins1 : 0 < ins.size := by
    have hwf := p256Sqr_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p256SqrAbi, fiatUnaryAbi, NativeAbi.ofArgs] at hwf
    omega
  rcases hpX with ⟨hszX, hlenX, hrcX, h0X, hiffX, h1X⟩
  rcases hpA with ⟨hszA, hlenA, hrcA, h0A, hiffA, h1A⟩
  have hrc_eq : obsX.rc = obsA.rc := by
    rcases hrcX with hx0 | hx1 <;> rcases hrcA with ha0 | ha1
    · rw [hx0, ha0]
    · exfalso
      have := (hiffX hins1).mpr ((hiffA hins1).mp ha1)
      rw [hx0] at this; exact absurd this (by decide)
    · exfalso
      have := (hiffA hins1).mpr ((hiffX hins1).mp hx1)
      rw [ha0] at this; exact absurd this (by decide)
    · rw [hx1, ha1]
  have hout0_eq : obsX.outs[0]! = obsA.outs[0]! := by
    rcases hrcX with hx0 | hx1
    · rw [h0X hx0, h0A (hrc_eq ▸ hx0)]
    · have ha1 : obsA.rc = 1#64 := hrc_eq ▸ hx1
      have hbvX := (h1X hx1 hins1).2.2.2.2
      have hbvA := (h1A ha1 hins1).2.2.2.2
      exact out_bytes_unique hlenX hlenA (hbvX.trans hbvA.symm)
  have hobs_eq : obsX = obsA := by
    rcases obsX with ⟨rc1, outs1⟩; rcases obsA with ⟨rc2, outs2⟩
    dsimp only at hrc_eq hszX hszA hout0_eq
    rw [hrc_eq, array_size1_eq hszX hszA hout0_eq]
  exact ⟨hobs_eq, hszX, hlenX, hrcX, h0X, hiffX, h1X⟩

end

end LeanQbe.T.Examples.FiatCrypto.P256
