module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubSpec
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Dual-Arch Bundle for P-256 Add/Sub/Opp/Select
(`FiatCrypto.P256.P256AddSubNative`)

Portable, ISA-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer wrappers and `QbeUnit`
packaging for `p256_add`, `p256_sub`, `p256_opp`, and `p256_selectznz`:
- `p256_{add,sub,opp}_limbs`: validate 32-byte lengths and `< p256` bounds before invoking the
  branch-free core kernels.
- `p256_selectznz_limbs(out, pcond, pa, alen, pb, blen) -> rc`: loads 64-bit `cond` from 8-byte
  `pcond`, validates 32-byte input lengths, and invokes branch-free `p256_selectznz`.
- `p256AddSubUnit : QbeUnit`, 4 `NativeProc`s, and `DualArchP256AddSubCert` proving dual-arch
  `CodeImage.Spec` and byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`).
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

/-! ## 1. Byte-Buffer Wrappers (`p256_{add,sub,opp,selectznz}_limbs`) & Native Contracts -/

/-- Constant-time 4-limb `< p256` comparison (`limbsVal [x0, x1, x2, x3] < p256`). -/
def ltP256ASK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨P256ADX.p256_0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨P256ADX.p256_1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨P256ADX.p256_2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨P256ADX.p256_3⟩, %w2
    ⟨k w3⟩
  }

/-- Void 2-argument call helper. -/
def callVoid2ASK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, ()) (fun _ => k)

/-- Void 3-argument call helper. -/
def callVoid3ASK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, Arg.var c, ())
    (fun _ => k)

/-- Void 4-argument call helper. -/
def callVoid4ASK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c d : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64, i64]) (bs := []) callee
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) (fun _ => k)

/-- Byte-buffer wrapper around `p256_add(out, pa, pb)`. -/
def p256AddLimbsFn : Fn :=
  tqbe $p256_add_limbs(%out:l, %pa:l, %alen:l, %pb:l, %blen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %okb =b ceql %blen, 32
      jnz %okb, {
        %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
        %lta:b <- ltP256ASK(%a0, %a1, %a2, %a3)
        jnz %lta, {
          %b0:l, %b1:l, %b2:l, %b3:l <- load4K(%pb)
          %ltb:b <- ltP256ASK(%b0, %b1, %b2, %b3)
          jnz %ltb, {
            ⟨callVoid3ASK "p256_add" out pa pb (.ret (Arg.imm 1#64, ()))⟩
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Byte-buffer wrapper around `p256_sub(out, pa, pb)`. -/
def p256SubLimbsFn : Fn :=
  tqbe $p256_sub_limbs(%out:l, %pa:l, %alen:l, %pb:l, %blen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %okb =b ceql %blen, 32
      jnz %okb, {
        %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
        %lta:b <- ltP256ASK(%a0, %a1, %a2, %a3)
        jnz %lta, {
          %b0:l, %b1:l, %b2:l, %b3:l <- load4K(%pb)
          %ltb:b <- ltP256ASK(%b0, %b1, %b2, %b3)
          jnz %ltb, {
            ⟨callVoid3ASK "p256_sub" out pa pb (.ret (Arg.imm 1#64, ()))⟩
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Byte-buffer wrapper around `p256_opp(out, pa)`. -/
def p256OppLimbsFn : Fn :=
  tqbe $p256_opp_limbs(%out:l, %pa:l, %alen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %a0:l, %a1:l, %a2:l, %a3:l <- load4K(%pa)
      %lta:b <- ltP256ASK(%a0, %a1, %a2, %a3)
      jnz %lta, {
        ⟨callVoid2ASK "p256_opp" out pa (.ret (Arg.imm 1#64, ()))⟩
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Byte-buffer wrapper around `p256_selectznz(out, cond, pa, pb)` loading 64-bit `cond` from
8-byte `pcond` and checking 32-byte lengths on `pa` and `pb`. -/
def p256SelectznzLimbsFn : Fn :=
  tqbe $p256_selectznz_limbs(%out:l, %pcond:l, %pa:l, %alen:l, %pb:l, %blen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %okb =b ceql %blen, 32
      jnz %okb, {
        ⟨.load i64 (.var pcond) fun cond =>
          callVoid4ASK "p256_selectznz" out cond pa pb (.ret (Arg.imm 1#64, ()))⟩
      }, { ret 0 }
    }, { ret 0 }
  }

/-- 8-function module bundling `p256_{add,sub,opp,selectznz}` and their `NativeProc` wrappers. -/
def p256AddSubNativeMod : Module :=
  ⟨[p256AddFn, p256SubFn, p256OppFn, p256SelectznzFn,
    p256AddLimbsFn, p256SubLimbsFn, p256OppLimbsFn, p256SelectznzLimbsFn], [], []⟩

/-- Binary 32-byte C ABI `(out, pa, alen, pb, blen) -> rc`. -/
def p256ASBinAbi : NativeAbi := fiatBinAbi 32

/-- Unary 32-byte C ABI `(out, pa, alen) -> rc`. -/
def p256ASUnaryAbi : NativeAbi := fiatUnaryAbi 32

/-- 6-arg C ABI `(out, pcond, pa, alen, pb, blen) -> rc` for `p256_selectznz_limbs`. -/
def p256SelectznzAbi : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .ptr 1, .len 1, .ptr 2, .len 2]
    #[32]
    #[(0, 32)]

/-- Arena domain for `p256_add_limbs` and `p256_sub_limbs`. -/
def p256ASBinDom : NativeDom := fiatBinDom 32

/-- Arena domain for `p256_opp_limbs`. -/
def p256ASUnaryDom : NativeDom := fiatUnaryDom 32

/-- Arena domain for `p256_selectznz_limbs` requiring 8-byte `ins[0]` for `cond`. -/
def p256SelectznzDom : NativeDom :=
  p256SelectznzAbi.guardDom fun ins =>
    decide ((ins.toList.map List.length).sum + 32 ≤ maxNativeArenaBytes) &&
    decide (ins[0]?.map List.length == some 8)

/-- Byte-level postcondition for `p256_add_limbs`. -/
def p256AddPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 0#64 → obs.outs[0]! = List.replicate 32 0) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 32 ∧ ins[1].length = 32 ∧
      littleEndian ins[0] < P256AddSubMath.p256 ∧ littleEndian ins[1] < P256AddSubMath.p256)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 32 ∧
    littleEndian ins[0] < P256AddSubMath.p256 ∧ littleEndian ins[1] < P256AddSubMath.p256 ∧
    littleEndian obs.outs[0]! =
      (littleEndian ins[0] + littleEndian ins[1]) % P256AddSubMath.p256 ∧
    littleEndian obs.outs[0]! < P256AddSubMath.p256 ∧
    bvVals (decodeLimbs64 4 obs.outs[0]!) =
      P256AddSubMath.p256_add (bvVals (decodeLimbs64 4 ins[0]))
        (bvVals (decodeLimbs64 4 ins[1])))

/-- Byte-level postcondition for `p256_sub_limbs`. -/
def p256SubPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 0#64 → obs.outs[0]! = List.replicate 32 0) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 32 ∧ ins[1].length = 32 ∧
      littleEndian ins[0] < P256AddSubMath.p256 ∧ littleEndian ins[1] < P256AddSubMath.p256)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 32 ∧
    littleEndian ins[0] < P256AddSubMath.p256 ∧ littleEndian ins[1] < P256AddSubMath.p256 ∧
    (littleEndian obs.outs[0]! : Int) =
      ((littleEndian ins[0] : Int) - (littleEndian ins[1] : Int)) % (P256AddSubMath.p256 : Int) ∧
    littleEndian obs.outs[0]! < P256AddSubMath.p256 ∧
    bvVals (decodeLimbs64 4 obs.outs[0]!) =
      P256AddSubMath.p256_sub (bvVals (decodeLimbs64 4 ins[0]))
        (bvVals (decodeLimbs64 4 ins[1])))

/-- Byte-level postcondition for `p256_opp_limbs`. -/
def p256OppPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 0#64 → obs.outs[0]! = List.replicate 32 0) ∧
  ((h : 0 < ins.size) →
    (obs.rc = 1#64 ↔ ins[0].length = 32 ∧ littleEndian ins[0] < P256AddSubMath.p256)) ∧
  (obs.rc = 1#64 → (h : 0 < ins.size) →
    ins[0].length = 32 ∧ littleEndian ins[0] < P256AddSubMath.p256 ∧
    littleEndian obs.outs[0]! =
      (P256AddSubMath.p256 - littleEndian ins[0]) % P256AddSubMath.p256 ∧
    littleEndian obs.outs[0]! < P256AddSubMath.p256 ∧
    bvVals (decodeLimbs64 4 obs.outs[0]!) =
      P256AddSubMath.p256_opp (bvVals (decodeLimbs64 4 ins[0])))

/-- Byte-level postcondition for `p256_selectznz_limbs`. -/
def p256SelectznzPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 0#64 → obs.outs[0]! = List.replicate 32 0) ∧
  ((h : 2 < ins.size) → (obs.rc = 1#64 ↔ ins[1].length = 32 ∧ ins[2].length = 32)) ∧
  (obs.rc = 1#64 → (h : 2 < ins.size) →
    ins[0].length = 8 ∧ ins[1].length = 32 ∧ ins[2].length = 32 ∧
    obs.outs[0]! = (if littleEndian ins[0] = 0 then ins[1] else ins[2]) ∧
    bvVals (decodeLimbs64 4 obs.outs[0]!) =
      P256AddSubMath.select4 (littleEndian ins[0])
        (bvVals (decodeLimbs64 4 ins[1])) (bvVals (decodeLimbs64 4 ins[2])))

/-- Environment specification for `p256_add_limbs`. -/
def p256AddLimbsEnvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 32 0) →
        (rc = 1#64 ↔
          in0.length = 32 ∧ in1.length = 32 ∧
          littleEndian in0 < P256AddSubMath.p256 ∧ littleEndian in1 < P256AddSubMath.p256) →
        (rc = 1#64 →
          littleEndian outBs = (littleEndian in0 + littleEndian in1) % P256AddSubMath.p256 ∧
          littleEndian outBs < P256AddSubMath.p256 ∧
          bvVals (decodeLimbs64 4 outBs) =
            P256AddSubMath.p256_add (bvVals (decodeLimbs64 4 in0))
              (bvVals (decodeLimbs64 4 in1))) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m'

/-- Environment specification for `p256_sub_limbs`. -/
def p256SubLimbsEnvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 32 0) →
        (rc = 1#64 ↔
          in0.length = 32 ∧ in1.length = 32 ∧
          littleEndian in0 < P256AddSubMath.p256 ∧ littleEndian in1 < P256AddSubMath.p256) →
        (rc = 1#64 →
          (littleEndian outBs : Int) =
            ((littleEndian in0 : Int) - (littleEndian in1 : Int)) % (P256AddSubMath.p256 : Int) ∧
          littleEndian outBs < P256AddSubMath.p256 ∧
          bvVals (decodeLimbs64 4 outBs) =
            P256AddSubMath.p256_sub (bvVals (decodeLimbs64 4 in0))
              (bvVals (decodeLimbs64 4 in1))) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m'

/-- Environment specification for `p256_opp_limbs`. -/
def p256OppLimbsEnvSpec : Spec [i64, i64, i64] [i64] :=
  fun (out, pa, alen, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 32 0) →
        (rc = 1#64 ↔ in0.length = 32 ∧ littleEndian in0 < P256AddSubMath.p256) →
        (rc = 1#64 →
          littleEndian outBs = (P256AddSubMath.p256 - littleEndian in0) % P256AddSubMath.p256 ∧
          littleEndian outBs < P256AddSubMath.p256 ∧
          bvVals (decodeLimbs64 4 outBs) = P256AddSubMath.p256_opp (bvVals (decodeLimbs64 4 in0))) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' → Q (rc, ()) m'

/-- Environment specification for `p256_selectznz_limbs`. -/
def p256SelectznzLimbsEnvSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, pcond, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 in2 : List UInt8) (R : Mem 64 → Prop),
      in0.length = 8 ∧ in1.length ≤ maxNativeArenaBytes ∧ in2.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pcond) ⋆ Eq (in1.At pa) ⋆ Eq (in2.At pb) ⋆
        Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in1.length ∧ blen = BitVec.ofNat 64 in2.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 32 0) →
        (rc = 1#64 ↔ in1.length = 32 ∧ in2.length = 32) →
        (rc = 1#64 →
          outBs = (if littleEndian in0 = 0 then in1 else in2) ∧
          bvVals (decodeLimbs64 4 outBs) =
            P256AddSubMath.select4 (littleEndian in0)
              (bvVals (decodeLimbs64 4 in1)) (bvVals (decodeLimbs64 4 in2))) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pcond) ⋆ Eq (in1.At pa) ⋆ Eq (in2.At pb) ⋆ R) m' →
        Q (rc, ()) m'

/-- Contract environment for `p256AddSubNativeMod`. -/
def p256AddSubNativeEnv : Env
  | "p256_add", [.bits 64, .bits 64, .bits 64], [] => p256AddSpec
  | "p256_sub", [.bits 64, .bits 64, .bits 64], [] => p256SubSpec
  | "p256_opp", [.bits 64, .bits 64],           [] => p256OppSpec
  | "p256_selectznz", [.bits 64, .bits 64, .bits 64, .bits 64], [] => p256SelectznzSpec
  | "p256_add_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256AddLimbsEnvSpec
  | "p256_sub_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256SubLimbsEnvSpec
  | "p256_opp_limbs", [.bits 64, .bits 64, .bits 64], [.bits 64] => p256OppLimbsEnvSpec
  | "p256_selectznz_limbs",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256SelectznzLimbsEnvSpec
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. Wrapper WP Proofs, `ModuleOk`, `QbeUnit`, & `NativeProc`s -/

public section

private theorem limbsVal_decodeLimbs64_32 {bs : List UInt8} (hlen : bs.length = 32) :
    limbsVal (decodeLimbs64 4 bs) = littleEndian bs := by
  have hb := bytes64_decodeLimbs64 4 bs hlen
  have hl := littleEndian_bytes64 (decodeLimbs64 4 bs)
  rw [hb] at hl; exact hl.symm

private theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

private theorem limbsVal_p256_bv :
    limbsVal [P256ADX.p256_0, P256ADX.p256_1, P256ADX.p256_2, P256ADX.p256_3] =
      P256AddSubMath.p256 := by decide

private theorem ltP256ASK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64) (k : Bool → Expr Val Cont rs)
    (hk : ∀ w : Bool, (w = true ↔ limbsVal [x0, x1, x2, x3] < P256AddSubMath.p256) →
      wp Γ Q X (k w) m) :
    wp Γ Q X (ltP256ASK x0 x1 x2 x3 k) m := by
  unfold ltP256ASK
  repeat (refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  rename_i d0 w0 h0 d1 w1 h1 d2 w2 h2 d3 w3 h3
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  have hsub := sub4_base (B := 2 ^ 64) h0 h1 h2 h3
  have hp : P256ADX.p256_0.toNat + 2 ^ 64 * (P256ADX.p256_1.toNat +
      2 ^ 64 * (P256ADX.p256_2.toNat + 2 ^ 64 * P256ADX.p256_3.toNat)) = P256AddSubMath.p256 := by
    simpa [limbsVal4_eq] using limbsVal_p256_bv
  have hsum : limbsVal [d0, d1, d2, d3] + P256AddSubMath.p256 =
      limbsVal [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [limbsVal4_eq, limbsVal4_eq, ← hp,
      show (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) by decide]
    exact hsub
  have hd_lt : limbsVal [d0, d1, d2, d3] < 2 ^ 256 := limbsVal4_lt_pow256 d0 d1 d2 d3
  have hx_lt : limbsVal [x0, x1, x2, x3] < 2 ^ 256 := limbsVal4_lt_pow256 x0 x1 x2 x3
  have hp_lt : P256AddSubMath.p256 < 2 ^ 256 := P256AddSubMath.p256_lt_pow256
  refine hk w3 ?_
  generalize limbsVal [d0, d1, d2, d3] = dv at hsum hd_lt
  generalize limbsVal [x0, x1, x2, x3] = xv at hsum hx_lt ⊢
  generalize (2 : Nat) ^ 256 = M at hsum hd_lt hx_lt hp_lt
  clear h0 h1 h2 h3 hsub hp
  cases w3
  · change dv + P256AddSubMath.p256 = xv + 0 * M at hsum
    exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => by omega⟩
  · change dv + P256AddSubMath.p256 = xv + 1 * M at hsum
    exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem p256AddLimbs_wp (Γ : Env)
    (hAdd : ∀ args m Q X, p256AddSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256AddLimbsEnvSpec args m Q X →
      Func.wp Γ p256AddLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, p256AddLimbsFn]; t_wp_unfold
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
      refine ltP256ASK_spec a0 a1 a2 a3 _ fun wA hwA => ?_
      t_wp_unfold
      refine ⟨fun hta => ?_, fun hta => ?_⟩
      · have haLt : limbsVal [a0, a1, a2, a3] < P256AddSubMath.p256 := hwA.mp hta
        refine load4K_spec b0 b1 b2 b3 (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm') ?_
        refine ltP256ASK_spec b0 b1 b2 b3 _ fun wB hwB => ?_
        t_wp_unfold
        refine ⟨fun htb => ?_, fun htb => ?_⟩
        · have hbLt : limbsVal [b0, b1, b2, b3] < P256AddSubMath.p256 := hwB.mp htb
          dsimp only [callVoid3ASK, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hAdd (out, pa, pb, ()) m _ _
            (Or.inl ⟨[a0, a1, a2, a3], [b0, b1, b2, b3], out0, R, rfl, rfl, hout0,
              ⟨haLt, hbLt⟩, hm', fun rs m' hrs ⟨hbv, hmod, hlt⟩ hm'' => ?_⟩),
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [hAtRs, ← hdecA, ← hdecB, ← hAtA, ← hAtB] at hm''; exact hm''
          have hdecRs : decodeLimbs64 4 (bytes64 rs) = rs := by
            simpa [hrs] using decodeLimbs64_bytes64 rs
          rw [← hdecA] at haLt hmod hbv; rw [← hdecB] at hbLt hmod hbv
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            (fun h => absurd h (by decide))
            ⟨fun _ => ⟨hlen0, hlen1, hvalA ▸ haLt, hvalB ▸ hbLt⟩, fun _ => rfl⟩
            (fun _ => ⟨by rw [littleEndian_bytes64, hmod, hvalA, hvalB],
              by rw [littleEndian_bytes64]; exact hlt, by rw [hdecRs]; exact hbv⟩)
            hmOut
        · have hbGe : ¬ littleEndian in1 < P256AddSubMath.p256 := by
            rw [← hvalB, hdecB]; intro h; have h1 := hwB.mpr h; rw [htb] at h1
            exact Bool.false_ne_true h1
          exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hbGe⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have haGe : ¬ littleEndian in0 < P256AddSubMath.p256 := by
          rw [← hvalA, hdecA]; intro h; have h1 := hwA.mpr h; rw [hta] at h1
          exact Bool.false_ne_true h1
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

private theorem p256SubLimbs_wp (Γ : Env)
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256SubLimbsEnvSpec args m Q X →
      Func.wp Γ p256SubLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, p256SubLimbsFn]; t_wp_unfold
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
      refine ltP256ASK_spec a0 a1 a2 a3 _ fun wA hwA => ?_
      t_wp_unfold
      refine ⟨fun hta => ?_, fun hta => ?_⟩
      · have haLt : limbsVal [a0, a1, a2, a3] < P256AddSubMath.p256 := hwA.mp hta
        refine load4K_spec b0 b1 b2 b3 (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm') ?_
        refine ltP256ASK_spec b0 b1 b2 b3 _ fun wB hwB => ?_
        t_wp_unfold
        refine ⟨fun htb => ?_, fun htb => ?_⟩
        · have hbLt : limbsVal [b0, b1, b2, b3] < P256AddSubMath.p256 := hwB.mp htb
          dsimp only [callVoid3ASK, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hSub (out, pa, pb, ()) m _ _
            (Or.inl ⟨[a0, a1, a2, a3], [b0, b1, b2, b3], out0, R, rfl, rfl, hout0,
              ⟨haLt, hbLt⟩, hm', fun rs m' hrs ⟨hbv, hint, hlt⟩ hm'' => ?_⟩),
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [hAtRs, ← hdecA, ← hdecB, ← hAtA, ← hAtB] at hm''; exact hm''
          have hdecRs : decodeLimbs64 4 (bytes64 rs) = rs := by
            simpa [hrs] using decodeLimbs64_bytes64 rs
          rw [← hdecA] at haLt hint hbv; rw [← hdecB] at hbLt hint hbv
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            (fun h => absurd h (by decide))
            ⟨fun _ => ⟨hlen0, hlen1, hvalA ▸ haLt, hvalB ▸ hbLt⟩, fun _ => rfl⟩
            (fun _ => ⟨by rw [littleEndian_bytes64, hint, hvalA, hvalB],
              by rw [littleEndian_bytes64]; exact hlt, by rw [hdecRs]; exact hbv⟩)
            hmOut
        · have hbGe : ¬ littleEndian in1 < P256AddSubMath.p256 := by
            rw [← hvalB, hdecB]; intro h; have h1 := hwB.mpr h; rw [htb] at h1
            exact Bool.false_ne_true h1
          exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hbGe⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have haGe : ¬ littleEndian in0 < P256AddSubMath.p256 := by
          rw [← hvalA, hdecA]; intro h; have h1 := hwA.mpr h; rw [hta] at h1
          exact Bool.false_ne_true h1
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

private theorem p256OppLimbs_wp (Γ : Env)
    (hOpp : ∀ args m Q X, p256OppSpec args m Q X → Γ "p256_opp" [i64, i64] [] args m Q X) :
    ∀ args m Q X, p256OppLimbsEnvSpec args m Q X →
      Func.wp Γ p256OppLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, rfl, hQ⟩
  dsimp only [Func.wp, p256OppLimbsFn]; t_wp_unfold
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
    refine ltP256ASK_spec a0 a1 a2 a3 _ fun wA hwA => ?_
    t_wp_unfold
    refine ⟨fun hta => ?_, fun hta => ?_⟩
    · have haLt : limbsVal [a0, a1, a2, a3] < P256AddSubMath.p256 := hwA.mp hta
      dsimp only [callVoid2ASK, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hOpp (out, pa, ()) m _ _
        (Or.inl ⟨[a0, a1, a2, a3], out0, R, rfl, hout0, haLt, hm',
          fun rs m' hrs ⟨hbv, hmod, hlt⟩ hm'' => ?_⟩),
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ R) m' := by
        rw [hAtRs, ← hdecA, ← hAtA] at hm''; exact hm''
      have hdecRs : decodeLimbs64 4 (bytes64 rs) = rs := by
        simpa [hrs] using decodeLimbs64_bytes64 rs
      rw [← hdecA] at haLt hmod hbv
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        (fun h => absurd h (by decide))
        ⟨fun _ => ⟨hlen0, hvalA ▸ haLt⟩, fun _ => rfl⟩
        (fun _ => ⟨by rw [littleEndian_bytes64, hmod, hvalA],
          by rw [littleEndian_bytes64]; exact hlt, by rw [hdecRs]; exact hbv⟩)
        hmOut
    · have haGe : ¬ littleEndian in0 < P256AddSubMath.p256 := by
        rw [← hvalA, hdecA]; intro h; have h1 := hwA.mpr h; rw [hta] at h1
        exact Bool.false_ne_true h1
      exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h haGe⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem p256SelectznzLimbs_wp (Γ : Env)
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256SelectznzLimbsEnvSpec args m Q X →
      Func.wp Γ p256SelectznzLimbsFn.body args m Q X := by
  rintro ⟨out, pcond, pa, alen, pb, blen, ⟨⟩⟩ m Q X
    ⟨in0, in1, in2, R, hlen0, hle1, hle2, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, p256SelectznzLimbsFn]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen1 : in1.length = 32 := (bv64_ofNat_eq_iff hle1 (by decide)).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen2 : in2.length = 32 := (bv64_ofNat_eq_iff hle2 (by decide)).mp hokb
      have hAtC := eq_At_to_array64_n (p := pcond) 1 (by decide) hlen0
      have hAtA := eq_At_to_array64_n (p := pa) 4 (by decide) hlen1
      have hAtB := eq_At_to_array64_n (p := pb) 4 (by decide) hlen2
      have hdecC_len : (decodeLimbs64 1 in0).length = 1 := decodeLimbs64_length 1 in0
      rcases hdecC : decodeLimbs64 1 in0 with _ | ⟨c0, _ | _⟩ <;> simp [hdecC] at hdecC_len
      have hc0_nat : c0.toNat = littleEndian in0 := by
        have hb := bytes64_decodeLimbs64 1 in0 hlen0
        have hl := littleEndian_bytes64 (decodeLimbs64 1 in0)
        rw [hb, hdecC] at hl
        simpa [limbsVal] using hl.symm
      obtain ⟨a0, a1, a2, a3, hdecA⟩ := list4_bv_eq (decodeLimbs64_length 4 in1)
      obtain ⟨b0, b1, b2, b3, hdecB⟩ := list4_bv_eq (decodeLimbs64_length 4 in2)
      let out0 : List (BitVec 64) := List.replicate 4 0#64
      have hout0 : out0.length = 4 := List.length_replicate
      have hAtOut : Eq ((List.replicate 32 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
      have hmC : (array64 pcond [c0] ⋆
          (Eq (in1.At pa) ⋆ Eq (in2.At pb) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R)) m := by
        rw [← hdecC, ← hAtC]; exact sep_ac hm
      have hloadC : loadVal m i64 pcond = some c0 := by
        simpa using loadVal_array64 (i := 0) (by simp) hmC
      refine ⟨c0, hloadC, ?_⟩
      have hm' : (array64 out out0 ⋆ array64 pa [a0, a1, a2, a3] ⋆
          array64 pb [b0, b1, b2, b3] ⋆ (Eq (in0.At pcond) ⋆ R)) m := by
        rw [← hdecA, ← hdecB, ← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      dsimp only [callVoid4ASK, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hSel (out, c0, pa, pb, ()) m _ _
        (Or.inl ⟨[a0, a1, a2, a3], [b0, b1, b2, b3], out0, Eq (in0.At pcond) ⋆ R,
          rfl, rfl, hout0, hm', fun rs m' hrs ⟨hif, hbv⟩ hm'' => ?_⟩),
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pcond) ⋆ Eq (in1.At pa) ⋆
          Eq (in2.At pb) ⋆ R) m' := by
        rw [hAtRs, ← hdecA, ← hdecB, ← hAtA, ← hAtB] at hm''; exact sep_ac hm''
      have hdecRs : decodeLimbs64 4 (bytes64 rs) = rs := by
        simpa [hrs] using decodeLimbs64_bytes64 rs
      have hbytes : bytes64 rs = if littleEndian in0 = 0 then in1 else in2 := by
        have hzero : (c0 = 0#64) ↔ (littleEndian in0 = 0) := by
          rw [← hc0_nat]
          exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
        rw [hif, ← hdecA, ← hdecB]
        by_cases hz : c0 = 0#64
        · simp [hz, hzero.mp hz, bytes64_decodeLimbs64 4 in1 hlen1]
        · simp [hz, show littleEndian in0 ≠ 0 from fun h => hz (hzero.mpr h),
            bytes64_decodeLimbs64 4 in2 hlen2]
      rw [← hdecA, ← hdecB, hc0_nat] at hbv
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        (fun h => absurd h (by decide))
        ⟨fun _ => ⟨hlen1, hlen2⟩, fun _ => rfl⟩
        (fun _ => ⟨hbytes, by rw [hdecRs]; exact hbv⟩)
        hmOut
    · have hne2 : in2.length ≠ 32 := fun h => hokb ((bv64_ofNat_eq_iff hle2 (by decide)).mpr h)
      exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hne2⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne1 : in1.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne1⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem p256AddLimbs_wf : Fn.Wf p256AddLimbsFn := by t_wf_reify
private theorem p256SubLimbs_wf : Fn.Wf p256SubLimbsFn := by t_wf_reify
private theorem p256OppLimbs_wf : Fn.Wf p256OppLimbsFn := by t_wf_reify
private theorem p256SelectznzLimbs_wf : Fn.Wf p256SelectznzLimbsFn := by t_wf_reify
private theorem p256AddSubNativeMod_acyclic : p256AddSubNativeMod.checkAcyclic = true := by
  t_kernel_rfl

/-- Closed `ModuleOk` certificate for the 8-function `p256AddSubNativeMod` unit (`<= std3`). -/
theorem p256AddSubNativeMod_ok : ModuleOk p256AddSubNativeEnv p256AddSubNativeMod :=
  Module.moduleOk_of_checkAcyclic p256AddSubNativeMod_acyclic
    (fun _ h => by
      simp only [p256AddSubNativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p256Add_wf
      · exact p256Sub_wf
      · exact p256Opp_wf
      · exact p256Selectznz_wf
      · exact p256AddLimbs_wf
      · exact p256SubLimbs_wf
      · exact p256OppLimbs_wf
      · exact p256SelectznzLimbs_wf)
    (fun _ h xs m Q X hc => by
      simp only [p256AddSubNativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p256_add_correct p256AddSubNativeEnv xs m Q X hc
      · exact p256_sub_correct p256AddSubNativeEnv xs m Q X hc
      · exact p256_opp_correct p256AddSubNativeEnv xs m Q X hc
      · exact p256_selectznz_correct p256AddSubNativeEnv xs m Q X hc
      · exact p256AddLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact p256SubLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact p256OppLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact p256SelectznzLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) xs m Q X hc)

end

@[expose] public section

/-- Verified arch-free `QbeUnit` exporting `p256_{add,sub,opp,selectznz}` and wrappers. -/
def p256AddSubUnit : QbeUnit :=
  ⟨p256AddSubNativeMod, p256AddSubNativeEnv, p256AddSubNativeMod_ok⟩

end

public section

private theorem list_len012_le_sum {xs : List (List UInt8)} (h : 3 ≤ xs.length) :
    xs[1].length + xs[2].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩ <;> simp at h ⊢; omega

/-- Arch-free `QbeCallSpec` proof for `p256_add_limbs`. -/
theorem p256Add_callSpec :
    QbeCallSpec p256AddSubUnit "p256_add_limbs" p256ASBinAbi p256ASBinDom p256AddPost := by
  refine ⟨p256AddLimbsFn.body,
    by simp [p256AddSubUnit, p256AddSubNativeMod, p256AddLimbsFn, nativeSig, p256ASBinAbi,
      fiatBinAbi, NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine p256AddLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 h0eq hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hr := arenaReadsOuts_single_at (b := b2) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [p256ASBinAbi, fiatBinAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, h0eq, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
      have ⟨h5, h6, h7⟩ := hval hrc
      rw [← hb0, ← hb1]; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Arch-free `QbeCallSpec` proof for `p256_sub_limbs`. -/
theorem p256Sub_callSpec :
    QbeCallSpec p256AddSubUnit "p256_sub_limbs" p256ASBinAbi p256ASBinDom p256SubPost := by
  refine ⟨p256SubLimbsFn.body,
    by simp [p256AddSubUnit, p256AddSubNativeMod, p256SubLimbsFn, nativeSig, p256ASBinAbi,
      fiatBinAbi, NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine p256SubLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 h0eq hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hr := arenaReadsOuts_single_at (b := b2) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [p256ASBinAbi, fiatBinAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, h0eq, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
      have ⟨h5, h6, h7⟩ := hval hrc
      rw [← hb0, ← hb1]; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Arch-free `QbeCallSpec` proof for `p256_opp_limbs`. -/
theorem p256Opp_callSpec :
    QbeCallSpec p256AddSubUnit "p256_opp_limbs" p256ASUnaryAbi p256ASUnaryDom p256OppPost := by
  refine ⟨p256OppLimbsFn.body,
    by simp [p256AddSubUnit, p256AddSubNativeMod, p256OppLimbsFn, nativeSig, p256ASUnaryAbi,
      fiatUnaryAbi, NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, inRest, p1, b1, rfl, rfl, hlen0, ⟨_, hb0⟩, _, hm'⟩ :=
    arena_unpack_1_1 hdom hin hscr hm
  refine p256OppLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, arenaMem inRest, hlen0, hm', rfl,
      fun rc outBs m' hlen h01 h0eq hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p1, b1)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some] at hmOut
    have hr := arenaReadsOuts_single_at (b := b1) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p1) ⋆ (Eq (b0.At p0) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [p256ASUnaryAbi, fiatUnaryAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, h0eq, fun _ => by rw [← hb0]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2⟩ := hiff.mp hrc
      have ⟨h3, h4, h5⟩ := hval hrc
      rw [← hb0]; exact ⟨h1, h2, h3, h4, h5⟩⟩

/-- Arch-free `QbeCallSpec` proof for `p256_selectznz_limbs`. -/
theorem p256Selectznz_callSpec :
    QbeCallSpec p256AddSubUnit "p256_selectznz_limbs"
      p256SelectznzAbi p256SelectznzDom p256SelectznzPost := by
  refine ⟨p256SelectznzLimbsFn.body,
    by simp [p256AddSubUnit, p256AddSubNativeMod, p256SelectznzLimbsFn, nativeSig,
      p256SelectznzAbi, NativeAbi.ofArgs],
    rfl,
    fun ins h => by
      have hwf := NativeAbi.wellFormed_of_guardDom h
      have hex := NativeAbi.extra_of_guardDom h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
      simp only [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hwf, by simpa [p256SelectznzAbi, NativeAbi.ofArgs] using hex.1⟩,
    ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' := NativeAbi.extra_of_guardDom hdom
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom'
  have hsum : (ins.toList.map List.length).sum + 32 ≤ maxNativeArenaBytes := hdom'.1
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
  have hinsLen : 3 ≤ ins.size := by
    simp [NativeAbi.wellFormed, p256SelectznzAbi, NativeAbi.ofArgs] at hwfAbi; omega
  have h0len : ins[0].length = 8 := by
    have h0 := hdom'.2
    rw [Array.getElem?_eq_getElem (by omega : 0 < ins.size)] at h0
    simpa using h0
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen3 : 3 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    simpa [p256SelectznzAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hinLen3
  · simp at hinLen3
  · simp at hinLen3
  · rcases scrBufs with _ | ⟨⟨p3, b3⟩, _ | _⟩
    · simp at hscrLen1
    · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
      have hb1 : b1 = ins[1] := hinEq 1 (by omega)
      have hb2 : b2 = ins[2] := hinEq 2 (by omega)
      have hb3 : b3 = List.replicate 32 0 := by
        simpa [p256SelectznzAbi, NativeAbi.ofArgs] using hscrEq 0 (by decide)
      have htl : 3 ≤ ins.toList.length := by simpa using hinsLen
      have hpair := list_len012_le_sum (xs := ins.toList) htl
      have hlen1 : b1.length ≤ maxNativeArenaBytes := by
        rw [hb1]; change (ins.toList[1]'(by omega)).length ≤ _; omega
      have hlen2 : b2.length ≤ maxNativeArenaBytes := by
        rw [hb2]; change (ins.toList[2]'(by omega)).length ≤ _; omega
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆
          Eq ((List.replicate 32 0).At p3) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp, hb3] at hm; exact sep_ac hm
      dsimp only [p256SelectznzAbi, NativeAbi.ofArgs, evalNativeArg, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine p256SelectznzLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) _ m _ _
        ⟨b0, b1, b2, arenaMem inRest, hb0 ▸ h0len, hlen1, hlen2, hm', rfl, rfl,
          fun rc outBs m' hlen h01 h0eq hiff hval hmOut => ?_⟩
      have hro : ArenaReadsOuts m' [(p3, b3)] #[(0, 32)] #[outBs] := by
        simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some] at hmOut
        have hr := arenaReadsOuts_single_at (b := b3) (by rw [hlen]; decide)
          (sep_ac hmOut : (Eq (outBs.At p3) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m')
        rwa [hlen] at hr
      refine ⟨#[outBs], by simpa [p256SelectznzAbi, NativeAbi.ofArgs] using hro,
        rfl, hlen, h01, h0eq, fun _ => by rw [← hb1, ← hb2]; exact hiff,
        fun hrc _ => by
          have ⟨h1, h2⟩ := hiff.mp hrc
          have ⟨h3, h4⟩ := hval hrc
          rw [← hb0, ← hb1, ← hb2]; exact ⟨hb0 ▸ h0len, h1, h2, h3, h4⟩⟩
    · simp at hscrLen1

end

@[expose] public section

/-- Verified `NativeProc` for `p256_add_limbs`. -/
def p256AddProc : NativeProc where
  unit := p256AddSubUnit
  fn := "p256_add_limbs"
  abi := p256ASBinAbi
  dom := p256ASBinDom
  post := p256AddPost
  spec := p256Add_callSpec

/-- Verified `NativeProc` for `p256_sub_limbs`. -/
def p256SubProc : NativeProc where
  unit := p256AddSubUnit
  fn := "p256_sub_limbs"
  abi := p256ASBinAbi
  dom := p256ASBinDom
  post := p256SubPost
  spec := p256Sub_callSpec

/-- Verified `NativeProc` for `p256_opp_limbs`. -/
def p256OppProc : NativeProc where
  unit := p256AddSubUnit
  fn := "p256_opp_limbs"
  abi := p256ASUnaryAbi
  dom := p256ASUnaryDom
  post := p256OppPost
  spec := p256Opp_callSpec

/-- Verified `NativeProc` for `p256_selectznz_limbs`. -/
def p256SelectznzProc : NativeProc where
  unit := p256AddSubUnit
  fn := "p256_selectznz_limbs"
  abi := p256SelectznzAbi
  dom := p256SelectznzDom
  post := p256SelectznzPost
  spec := p256Selectznz_callSpec

/-- Arch-parametric dual-ISA (`x86-64` & `AArch64`) `Realization byteSem` certificate bundle for
`p256AddSubUnit`. -/
structure DualArchP256AddSubCert (x64Sem arm64Sem : NativeSem) where
  hx64Arch : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real : Realization x64Sem p256AddSubUnit
  arm64Real : Realization arm64Sem p256AddSubUnit
  hx64Add : "p256_add_limbs" ∈ x64Real.exports
  hx64Sub : "p256_sub_limbs" ∈ x64Real.exports
  hx64Opp : "p256_opp_limbs" ∈ x64Real.exports
  hx64Sel : "p256_selectznz_limbs" ∈ x64Real.exports
  harmAdd : "p256_add_limbs" ∈ arm64Real.exports
  harmSub : "p256_sub_limbs" ∈ arm64Real.exports
  harmOpp : "p256_opp_limbs" ∈ arm64Real.exports
  harmSel : "p256_selectznz_limbs" ∈ arm64Real.exports

end

public section

theorem p256ASBinDom_sized32 (a b : Nat) :
    p256ASBinDom (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) = true :=
  fiatBinDom_sized 32 32 (SizedBytes.ofNat 32 a) (SizedBytes.ofNat 32 b) rfl rfl (by decide)

theorem p256ASUnaryDom_sized32 (a : Nat) :
    p256ASUnaryDom (sizedInputs #[SizedBytes.ofNat 32 a]) = true :=
  fiatUnaryDom_sized 32 32 (SizedBytes.ofNat 32 a) rfl (by decide)

theorem p256SelectznzDom_sized (cond a b : Nat) :
    p256SelectznzDom
      (sizedInputs #[SizedBytes.ofNat 8 cond, SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) =
      true := by
  simp [p256SelectznzDom, p256SelectznzAbi, NativeAbi.guardDom, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed, NativeAbi.ofArgs, sizedInputs, maxNativeArenaBytes,
    SizedBytes.toList_length, SizedBytes.ofNat]

theorem DualArchP256AddSubCert.add_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256ASBinDom "p256_add_limbs" p256ASBinAbi p256AddPost ∧
    c.arm64Real.image.Spec arm64Sem p256ASBinDom "p256_add_limbs" p256ASBinAbi p256AddPost :=
  ⟨c.x64Real.lift c.hx64Add p256Add_callSpec, c.arm64Real.lift c.harmAdd p256Add_callSpec⟩

theorem DualArchP256AddSubCert.sub_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256ASBinDom "p256_sub_limbs" p256ASBinAbi p256SubPost ∧
    c.arm64Real.image.Spec arm64Sem p256ASBinDom "p256_sub_limbs" p256ASBinAbi p256SubPost :=
  ⟨c.x64Real.lift c.hx64Sub p256Sub_callSpec, c.arm64Real.lift c.harmSub p256Sub_callSpec⟩

theorem DualArchP256AddSubCert.opp_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256ASUnaryDom "p256_opp_limbs" p256ASUnaryAbi p256OppPost ∧
    c.arm64Real.image.Spec arm64Sem p256ASUnaryDom "p256_opp_limbs" p256ASUnaryAbi p256OppPost :=
  ⟨c.x64Real.lift c.hx64Opp p256Opp_callSpec, c.arm64Real.lift c.harmOpp p256Opp_callSpec⟩

theorem DualArchP256AddSubCert.selectznz_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256SelectznzDom "p256_selectznz_limbs"
      p256SelectznzAbi p256SelectznzPost ∧
    c.arm64Real.image.Spec arm64Sem p256SelectznzDom "p256_selectznz_limbs"
      p256SelectznzAbi p256SelectznzPost :=
  ⟨c.x64Real.lift c.hx64Sel p256Selectznz_callSpec,
   c.arm64Real.lift c.harmSel p256Selectznz_callSpec⟩

private theorem array_size1_eq {α : Type} [Inhabited α] {a b : Array α}
    (ha : a.size = 1) (hb : b.size = 1) (h0 : a[0]! = b[0]!) : a = b := by
  rcases a with ⟨la⟩; rcases b with ⟨lb⟩
  rcases la with _ | ⟨x, _ | _⟩ <;> simp at ha
  rcases lb with _ | ⟨y, _ | _⟩ <;> simp at hb
  have hxy : x = y := by simpa using h0
  subst hxy; rfl

private theorem out_bytes_unique {b1 b2 : List UInt8} (h1 : b1.length = 32) (h2 : b2.length = 32)
    (hv : bvVals (decodeLimbs64 4 b1) = bvVals (decodeLimbs64 4 b2)) : b1 = b2 := by
  have hdec := bvVals_inj hv
  rw [← bytes64_decodeLimbs64 4 b1 h1, ← bytes64_decodeLimbs64 4 b2 h2, hdec]

private theorem obs_eq_of_parts {obsX obsA : NativeObs} {P : Prop}
    (hszX : obsX.outs.size = 1) (hszA : obsA.outs.size = 1)
    (hlenX : obsX.outs[0]!.length = 32) (hlenA : obsA.outs[0]!.length = 32)
    (hrcX : obsX.rc = 0#64 ∨ obsX.rc = 1#64) (hrcA : obsA.rc = 0#64 ∨ obsA.rc = 1#64)
    (h0X : obsX.rc = 0#64 → obsX.outs[0]! = List.replicate 32 0)
    (h0A : obsA.rc = 0#64 → obsA.outs[0]! = List.replicate 32 0)
    (hiffX : obsX.rc = 1#64 ↔ P) (hiffA : obsA.rc = 1#64 ↔ P)
    (h1eq : obsX.rc = 1#64 → obsA.rc = 1#64 →
      bvVals (decodeLimbs64 4 obsX.outs[0]!) = bvVals (decodeLimbs64 4 obsA.outs[0]!)) :
    obsX = obsA := by
  have hrc_eq : obsX.rc = obsA.rc := by
    rcases hrcX with hx0 | hx1 <;> rcases hrcA with ha0 | ha1
    · rw [hx0, ha0]
    · exfalso; have := hiffX.mpr (hiffA.mp ha1); rw [hx0] at this; exact absurd this (by decide)
    · exfalso; have := hiffA.mpr (hiffX.mp hx1); rw [ha0] at this; exact absurd this (by decide)
    · rw [hx1, ha1]
  have hout0_eq : obsX.outs[0]! = obsA.outs[0]! := by
    rcases hrcX with hx0 | hx1
    · rw [h0X hx0, h0A (hrc_eq ▸ hx0)]
    · exact out_bytes_unique hlenX hlenA (h1eq hx1 (hrc_eq ▸ hx1))
  rcases obsX with ⟨rc1, outs1⟩; rcases obsA with ⟨rc2, outs2⟩
  dsimp only at hrc_eq hszX hszA hout0_eq
  rw [hrc_eq, array_size1_eq hszX hszA hout0_eq]

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `p256_add_limbs`. -/
theorem DualArchP256AddSubCert.add_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256ASBinDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_add_limbs" p256ASBinAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_add_limbs" p256ASBinAbi ins obsA) :
    obsX = obsA ∧ p256AddPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.add_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.add_dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := p256Add_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p256ASBinAbi, fiatBinAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins2).2.2.2.2.2.2.trans (hpA.2.2.2.2.2 ha hins2).2.2.2.2.2.2.symm, hpX⟩

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `p256_sub_limbs`. -/
theorem DualArchP256AddSubCert.sub_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256ASBinDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_sub_limbs" p256ASBinAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_sub_limbs" p256ASBinAbi ins obsA) :
    obsX = obsA ∧ p256SubPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.sub_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.sub_dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := p256Sub_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p256ASBinAbi, fiatBinAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins2).2.2.2.2.2.2.trans (hpA.2.2.2.2.2 ha hins2).2.2.2.2.2.2.symm, hpX⟩

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `p256_opp_limbs`. -/
theorem DualArchP256AddSubCert.opp_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256ASUnaryDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_opp_limbs" p256ASUnaryAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_opp_limbs" p256ASUnaryAbi ins obsA) :
    obsX = obsA ∧ p256OppPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.opp_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.opp_dual_spec.2 hdom hrA
  have hins1 : 0 < ins.size := by
    have hwf := p256Opp_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p256ASUnaryAbi, fiatUnaryAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins1) (hpA.2.2.2.2.1 hins1) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins1).2.2.2.2.trans (hpA.2.2.2.2.2 ha hins1).2.2.2.2.symm, hpX⟩

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `p256_selectznz_limbs`. -/
theorem DualArchP256AddSubCert.selectznz_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256SelectznzDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_selectznz_limbs" p256SelectznzAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_selectznz_limbs" p256SelectznzAbi ins obsA) :
    obsX = obsA ∧ p256SelectznzPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.selectznz_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.selectznz_dual_spec.2 hdom hrA
  have hins3 : 2 < ins.size := by
    have hwf := p256Selectznz_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p256SelectznzAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins3) (hpA.2.2.2.2.1 hins3) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins3).2.2.2.2.trans (hpA.2.2.2.2.2 ha hins3).2.2.2.2.symm, hpX⟩

end

end LeanQbe.T.Examples.FiatCrypto.P256
