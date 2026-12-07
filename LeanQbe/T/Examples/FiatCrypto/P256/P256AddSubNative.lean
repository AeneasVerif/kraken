module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubSpec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Dual-Arch Bundle for P-256 Add/Sub/Opp/Select
(`FiatCrypto.P256.P256AddSubNative`)

Portable, ISA-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer wrappers and `QbeUnit`
packaging for `p256_add`, `p256_sub`, `p256_opp`, and `p256_selectznz`, rebased onto
`LeanQbe.T.Exec.Abi`, `FiatCrypto.Kit.LimbNative`, and `ArchClaimBundle.DualArchCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat

@[expose] public section

/-! ## 1. Byte-Buffer Wrappers (`p256_{add,sub,opp,selectznz}_limbs`) & Native Contracts -/

def ltP256ASK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  ltLimbs4K P256ADX.p256_0 P256ADX.p256_1 P256ADX.p256_2 P256ADX.p256_3 x0 x1 x2 x3 k

def callVoid2ASK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  fiatCallVoid2K callee a b k

def callVoid3ASK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  fiatCallVoid3K callee a b c k

def callVoid4ASK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c d : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64, i64]) (bs := []) callee
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) (fun _ => k)

def p256AddLimbsFn : Fn :=
  ⟨"p256_add_limbs", [i64, i64, i64, i64, i64], [i64],
    fiatBinLt4LimbsBody P256ADX.p256_0 P256ADX.p256_1 P256ADX.p256_2 P256ADX.p256_3 "p256_add"⟩

def p256SubLimbsFn : Fn :=
  ⟨"p256_sub_limbs", [i64, i64, i64, i64, i64], [i64],
    fiatBinLt4LimbsBody P256ADX.p256_0 P256ADX.p256_1 P256ADX.p256_2 P256ADX.p256_3 "p256_sub"⟩

def p256OppLimbsFn : Fn :=
  ⟨"p256_opp_limbs", [i64, i64, i64], [i64],
    fiatUnaryLt4LimbsBody P256ADX.p256_0 P256ADX.p256_1 P256ADX.p256_2 P256ADX.p256_3 "p256_opp"⟩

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

def p256AddSubNativeMod : Module :=
  ⟨[p256AddFn, p256SubFn, p256OppFn, p256SelectznzFn,
    p256AddLimbsFn, p256SubLimbsFn, p256OppLimbsFn, p256SelectznzLimbsFn], [], []⟩

def p256ASBinAbi : NativeAbi := fiatBinAbi 32
def p256ASUnaryAbi : NativeAbi := fiatUnaryAbi 32

def p256SelectznzAbi : NativeAbi :=
  NativeAbi.ofBufArgs #[.scratchPtr 32 (some 32), .roPtr, .roPtrLen, .roPtrLen]

def p256ASBinDom : NativeDom := fiatBinDom 32
def p256ASUnaryDom : NativeDom := fiatUnaryDom 32

def p256SelectznzDom : NativeDom :=
  p256SelectznzAbi.guardDom fun ins =>
    decide ((ins.toList.map List.length).sum + 32 ≤ maxNativeArenaBytes) &&
    decide (ins[0]?.map List.length == some 8)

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

private theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

private theorem limbsVal_p256_bv :
    limbsVal [P256ADX.p256_0, P256ADX.p256_1, P256ADX.p256_2, P256ADX.p256_3] =
      P256AddSubMath.p256 := by decide

private theorem p256AddLimbs_wp (Γ : Env)
    (hAdd : ∀ args m Q X, p256AddSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256AddLimbsEnvSpec args m Q X →
      Func.wp Γ p256AddLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, halen, hblen, hQ⟩
  refine fiatBinLt4Limbs_wp Γ limbsVal_p256_bv "p256_add" p256AddRel
    (fun as bs out0 R out pa pb m Q has hbs hout0 haLt hbLt hm' hk =>
      hAdd (out, pa, pb, ()) m Q (fun _ _ _ _ => False)
        (Or.inl ⟨as, bs, out0, R, has, hbs, hout0, ⟨haLt, hbLt⟩, hm', hk⟩))
    hle0 hle1 hm halen hblen fun rc outBs m' hlen h01 h0eq hiff hrel hmOut =>
      hQ rc outBs m' hlen h01 h0eq hiff (fun hrc => by
        have ⟨hl0, hl1, _, _⟩ := hiff.mp hrc
        have ⟨hbv, hmod, hlt⟩ := hrel hrc
        rw [limbsVal_decodeLimbs64 (n := 4) hlen] at hmod hlt
        rw [limbsVal_decodeLimbs64 (n := 4) hl0, limbsVal_decodeLimbs64 (n := 4) hl1] at hmod
        exact ⟨hmod, hlt, hbv⟩) hmOut

private theorem p256SubLimbs_wp (Γ : Env)
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256SubLimbsEnvSpec args m Q X →
      Func.wp Γ p256SubLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, halen, hblen, hQ⟩
  refine fiatBinLt4Limbs_wp Γ limbsVal_p256_bv "p256_sub" p256SubRel
    (fun as bs out0 R out pa pb m Q has hbs hout0 haLt hbLt hm' hk =>
      hSub (out, pa, pb, ()) m Q (fun _ _ _ _ => False)
        (Or.inl ⟨as, bs, out0, R, has, hbs, hout0, ⟨haLt, hbLt⟩, hm', hk⟩))
    hle0 hle1 hm halen hblen fun rc outBs m' hlen h01 h0eq hiff hrel hmOut =>
      hQ rc outBs m' hlen h01 h0eq hiff (fun hrc => by
        have ⟨hl0, hl1, _, _⟩ := hiff.mp hrc
        have ⟨hbv, hint, hlt⟩ := hrel hrc
        rw [limbsVal_decodeLimbs64 (n := 4) hlen] at hint hlt
        rw [limbsVal_decodeLimbs64 (n := 4) hl0, limbsVal_decodeLimbs64 (n := 4) hl1] at hint
        exact ⟨hint, hlt, hbv⟩) hmOut

private theorem p256OppLimbs_wp (Γ : Env)
    (hOpp : ∀ args m Q X, p256OppSpec args m Q X → Γ "p256_opp" [i64, i64] [] args m Q X) :
    ∀ args m Q X, p256OppLimbsEnvSpec args m Q X →
      Func.wp Γ p256OppLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, halen, hQ⟩
  refine fiatUnaryLt4Limbs_wp Γ limbsVal_p256_bv "p256_opp" p256OppRel
    (fun as out0 R out pa m Q has hout0 haLt hm' hk =>
      hOpp (out, pa, ()) m Q (fun _ _ _ _ => False)
        (Or.inl ⟨as, out0, R, has, hout0, haLt, hm', hk⟩))
    hle0 hm halen fun rc outBs m' hlen h01 h0eq hiff hrel hmOut =>
      hQ rc outBs m' hlen h01 h0eq hiff (fun hrc => by
        have ⟨hl0, _⟩ := hiff.mp hrc
        have ⟨hbv, hmod, hlt⟩ := hrel hrc
        rw [limbsVal_decodeLimbs64 (n := 4) hlen] at hmod hlt
        rw [limbsVal_decodeLimbs64 (n := 4) hl0] at hmod
        exact ⟨hmod, hlt, hbv⟩) hmOut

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
        have hl := limbsVal_decodeLimbs64 (n := 1) hlen0
        rw [hdecC] at hl; simpa [limbsVal] using hl
      obtain ⟨a0, a1, a2, a3, hdecA⟩ := list4_bv_eq (decodeLimbs64_length 4 in1)
      obtain ⟨b0, b1, b2, b3, hdecB⟩ := list4_bv_eq (decodeLimbs64_length 4 in2)
      let out0 : List (BitVec 64) := List.replicate 4 0#64
      have hout0 : out0.length = 4 := List.length_replicate
      have hAtOut : Eq ((List.replicate 32 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
      have hmC : (array64 pcond [c0] ⋆
          (Eq (in1.At pa) ⋆ Eq (in2.At pb) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R)) m := by
        rw [← hdecC, ← hAtC]; exact sep_ac hm
      refine ⟨c0, by simpa using loadVal_array64 (i := 0) (by simp) hmC, ?_⟩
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
        (fun h => absurd h (by decide)) ⟨fun _ => ⟨hlen1, hlen2⟩, fun _ => rfl⟩
        (fun _ => ⟨hbytes, by rw [hdecRs]; exact hbv⟩) hmOut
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

def p256AddSubUnit : QbeUnit :=
  ⟨p256AddSubNativeMod, p256AddSubNativeEnv, p256AddSubNativeMod_ok⟩

end

public section

theorem p256Add_callSpec :
    QbeCallSpec p256AddSubUnit "p256_add_limbs" p256ASBinAbi p256ASBinDom p256AddPost :=
  fiatBinCallSpec (body := p256AddLimbsFn.body)
    (by simp [p256AddSubUnit, p256AddSubNativeMod, p256AddLimbsFn]) fun _ _ _ _ R m hle0 hle1 hm =>
      p256AddLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) _ m _ _
        ⟨_, _, R, hle0, hle1, hm, rfl, rfl, fun _ outBs _ hlen h01 h0eq hiff hval hmOut =>
          ⟨outBs, hlen, hmOut, rfl, hlen, h01, h0eq, fun _ => hiff, fun hrc _ =>
            let ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
            let ⟨h5, h6, h7⟩ := hval hrc
            ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩⟩

theorem p256Sub_callSpec :
    QbeCallSpec p256AddSubUnit "p256_sub_limbs" p256ASBinAbi p256ASBinDom p256SubPost :=
  fiatBinCallSpec (body := p256SubLimbsFn.body)
    (by simp [p256AddSubUnit, p256AddSubNativeMod, p256SubLimbsFn]) fun _ _ _ _ R m hle0 hle1 hm =>
      p256SubLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) _ m _ _
        ⟨_, _, R, hle0, hle1, hm, rfl, rfl, fun _ outBs _ hlen h01 h0eq hiff hval hmOut =>
          ⟨outBs, hlen, hmOut, rfl, hlen, h01, h0eq, fun _ => hiff, fun hrc _ =>
            let ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
            let ⟨h5, h6, h7⟩ := hval hrc
            ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩⟩

theorem p256Opp_callSpec :
    QbeCallSpec p256AddSubUnit "p256_opp_limbs" p256ASUnaryAbi p256ASUnaryDom p256OppPost :=
  fiatUnaryCallSpec (by decide) (body := p256OppLimbsFn.body)
    (by simp [p256AddSubUnit, p256AddSubNativeMod, p256OppLimbsFn]) fun _ _ _ R m hle0 hm =>
      p256OppLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) _ m _ _
        ⟨_, R, hle0, hm, rfl, fun _ outBs _ hlen h01 h0eq hiff hval hmOut =>
          ⟨outBs, hlen, hmOut, rfl, hlen, h01, h0eq, fun _ => hiff, fun hrc _ =>
            let ⟨h1, h2⟩ := hiff.mp hrc
            let ⟨h3, h4, h5⟩ := hval hrc
            ⟨h1, h2, h3, h4, h5⟩⟩⟩

theorem p256Selectznz_callSpec :
    QbeCallSpec p256AddSubUnit "p256_selectznz_limbs"
      p256SelectznzAbi p256SelectznzDom p256SelectznzPost := by
  refine ⟨p256SelectznzLimbsFn.body,
    by simp [p256AddSubUnit, p256AddSubNativeMod, p256SelectznzLimbsFn, nativeSig,
      p256SelectznzAbi, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs],
    rfl,
    fun ins h => by
      have hwf := NativeAbi.wellFormed_of_guardDom h
      have hex := NativeAbi.extra_of_guardDom h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
      simp only [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hwf, by simpa [p256SelectznzAbi, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs] using hex.1⟩,
    ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' := NativeAbi.extra_of_guardDom hdom
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom'
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
  have hinsLen : 3 ≤ ins.size := by
    simp [NativeAbi.wellFormed, p256SelectznzAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] at hwfAbi; omega
  have h0len : ins[0].length = 8 := by
    have h0 := hdom'.2
    rw [Array.getElem?_eq_getElem (by omega : 0 < ins.size)] at h0
    simpa using h0
  obtain ⟨p0, b0, p1, b1, p2, b2, inRest, p3, b3, rfl, rfl, _, hlen1, hlen2, _,
    ⟨_, hb0, hb1, hb2⟩, _, hm'⟩ := Exec.arenaUnpack_3_1 hinsLen hdom'.1 hin hscr hm
  dsimp only [p256SelectznzAbi, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
    NativeAbi.ofArgs, evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  refine p256SelectznzLimbs_wp p256AddSubNativeEnv (fun _ _ _ _ h => h) _ m _ _
    ⟨b0, b1, b2, arenaMem inRest, hb0 ▸ h0len, hlen1, hlen2, hm', rfl, rfl,
      fun rc outBs m' hlen h01 h0eq hiff hval hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p3, b3)] #[(0, 32)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hr := Exec.arenaReadsOuts_at (bs := b3) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p3) ⋆
        (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [p256SelectznzAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, h0eq, fun _ => by rw [← hb1, ← hb2]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2⟩ := hiff.mp hrc
      have ⟨h3, h4⟩ := hval hrc
      rw [← hb0, ← hb1, ← hb2]; exact ⟨hb0 ▸ h0len, h1, h2, h3, h4⟩⟩

end

@[expose] public section

def p256AddProc : NativeProc where
  unit := p256AddSubUnit; fn := "p256_add_limbs"; abi := p256ASBinAbi; dom := p256ASBinDom
  post := p256AddPost; spec := p256Add_callSpec

def p256SubProc : NativeProc where
  unit := p256AddSubUnit; fn := "p256_sub_limbs"; abi := p256ASBinAbi; dom := p256ASBinDom
  post := p256SubPost; spec := p256Sub_callSpec

def p256OppProc : NativeProc where
  unit := p256AddSubUnit; fn := "p256_opp_limbs"; abi := p256ASUnaryAbi; dom := p256ASUnaryDom
  post := p256OppPost; spec := p256Opp_callSpec

def p256SelectznzProc : NativeProc where
  unit := p256AddSubUnit; fn := "p256_selectznz_limbs"; abi := p256SelectznzAbi
  dom := p256SelectznzDom; post := p256SelectznzPost; spec := p256Selectznz_callSpec

/-- Arch-parametric dual-ISA (`x86-64` & `AArch64`) `Realization byteSem` certificate bundle for
`p256AddSubUnit`, extending `ArchClaimBundle.DualArchCert`. -/
structure DualArchP256AddSubCert (x64Sem arm64Sem : NativeSem) extends
    DualArchCert x64Sem arm64Sem p256AddSubUnit where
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
  simp [p256SelectznzDom, p256SelectznzAbi, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
    NativeAbi.guardDom, NativeAbi.wellFormed, NativeAbi.outsWellFormed, NativeAbi.ofArgs,
    sizedInputs, maxNativeArenaBytes, SizedBytes.toList_length, SizedBytes.ofNat]

theorem DualArchP256AddSubCert.add_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256ASBinDom "p256_add_limbs" p256ASBinAbi p256AddPost ∧
    c.arm64Real.image.Spec arm64Sem p256ASBinDom "p256_add_limbs" p256ASBinAbi p256AddPost :=
  c.dual_spec c.hx64Add c.harmAdd p256Add_callSpec

theorem DualArchP256AddSubCert.sub_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256ASBinDom "p256_sub_limbs" p256ASBinAbi p256SubPost ∧
    c.arm64Real.image.Spec arm64Sem p256ASBinDom "p256_sub_limbs" p256ASBinAbi p256SubPost :=
  c.dual_spec c.hx64Sub c.harmSub p256Sub_callSpec

theorem DualArchP256AddSubCert.opp_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256ASUnaryDom "p256_opp_limbs" p256ASUnaryAbi p256OppPost ∧
    c.arm64Real.image.Spec arm64Sem p256ASUnaryDom "p256_opp_limbs" p256ASUnaryAbi p256OppPost :=
  c.dual_spec c.hx64Opp c.harmOpp p256Opp_callSpec

theorem DualArchP256AddSubCert.selectznz_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256SelectznzDom "p256_selectznz_limbs"
      p256SelectznzAbi p256SelectznzPost ∧
    c.arm64Real.image.Spec arm64Sem p256SelectznzDom "p256_selectznz_limbs"
      p256SelectznzAbi p256SelectznzPost :=
  c.dual_spec c.hx64Sel c.harmSel p256Selectznz_callSpec

theorem DualArchP256AddSubCert.add_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256ASBinDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_add_limbs" p256ASBinAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_add_limbs" p256ASBinAbi ins obsA) :
    obsX = obsA ∧ p256AddPost ins obsX :=
  let hpX := CodeImage.post_of_returns c.add_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns c.add_dual_spec.2 hdom hrA
  let hins2 := fiatBinDom_ins_gt1 hdom
  ⟨DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      out_bytes_unique_toNat 4 hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hins2).2.2.2.2.2.2.trans
          (hpA.2.2.2.2.2 ha hins2).2.2.2.2.2.2.symm), hpX⟩

theorem DualArchP256AddSubCert.sub_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256ASBinDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_sub_limbs" p256ASBinAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_sub_limbs" p256ASBinAbi ins obsA) :
    obsX = obsA ∧ p256SubPost ins obsX :=
  let hpX := CodeImage.post_of_returns c.sub_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns c.sub_dual_spec.2 hdom hrA
  let hins2 := fiatBinDom_ins_gt1 hdom
  ⟨DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      out_bytes_unique_toNat 4 hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hins2).2.2.2.2.2.2.trans
          (hpA.2.2.2.2.2 ha hins2).2.2.2.2.2.2.symm), hpX⟩

theorem DualArchP256AddSubCert.opp_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256AddSubCert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256ASUnaryDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_opp_limbs" p256ASUnaryAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_opp_limbs" p256ASUnaryAbi ins obsA) :
    obsX = obsA ∧ p256OppPost ins obsX :=
  let hpX := CodeImage.post_of_returns c.opp_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns c.opp_dual_spec.2 hdom hrA
  let hins1 := fiatUnaryDom_ins_gt0 hdom
  ⟨DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins1) (hpA.2.2.2.2.1 hins1) fun hx ha =>
      out_bytes_unique_toNat 4 hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hins1).2.2.2.2.trans (hpA.2.2.2.2.2 ha hins1).2.2.2.2.symm), hpX⟩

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
    simp [NativeAbi.wellFormed, p256SelectznzAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] at hwf; omega
  exact ⟨DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins3) (hpA.2.2.2.2.1 hins3) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins3).2.2.2.1.trans (hpA.2.2.2.2.2 ha hins3).2.2.2.1.symm, hpX⟩

end

end LeanQbe.T.Examples.FiatCrypto.P256
