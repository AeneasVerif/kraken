module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXSpec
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
- `p256Unit : QbeUnit`, `p256MulProc : NativeProc`, `p256SqrProc : NativeProc`, rebased onto
  `Kit.LimbNative` (`Exec.Abi`).
- `DualArchP256Cert`: arch-parametric dual-ISA (`x86-64` & `AArch64`) `byteSem` bundle extending
  `ArchClaimBundle.DualArchCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat

@[expose] public section

/-! ## 1. Byte-Buffer Wrappers (`p256_mul_limbs`, `p256_sqr_limbs`) & Native Contracts -/

def ltP256K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨P256ADX.p256_0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨P256ADX.p256_1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨P256ADX.p256_2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨P256ADX.p256_3⟩, %w2
    ⟨k w3⟩
  }

def callVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, ()) (fun _ => k)

def callVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, Arg.var c, ())
    (fun _ => k)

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

def p256NativeMod : Module :=
  ⟨[p256MulFn, p256SqrFn, p256MulLimbsFn, p256SqrLimbsFn], [], []⟩

def p256MulAbi : NativeAbi := fiatBinAbi 32
def p256SqrAbi : NativeAbi := fiatUnaryAbi 32
def p256MulDom : NativeDom := fiatBinDom 32
def p256SqrDom : NativeDom := fiatUnaryDom 32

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

def p256MulLimbsEnvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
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
          littleEndian in0 < P256ADX.p256 ∧ littleEndian in1 < P256ADX.p256) →
        (rc = 1#64 →
          littleEndian outBs = P256ADX.p256MontMul (littleEndian in0) (littleEndian in1) ∧
          littleEndian outBs < P256ADX.p256 ∧
          bvVals (decodeLimbs64 4 outBs) =
            P256ADX.p256Mul (bvVals (decodeLimbs64 4 in0)) (bvVals (decodeLimbs64 4 in1))) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m'

def p256SqrLimbsEnvSpec : Spec [i64, i64, i64] [i64] :=
  fun (out, pa, alen, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 32 0) →
        (rc = 1#64 ↔ in0.length = 32 ∧ littleEndian in0 < P256ADX.p256) →
        (rc = 1#64 →
          littleEndian outBs = P256ADX.p256MontSqr (littleEndian in0) ∧
          littleEndian outBs < P256ADX.p256 ∧
          bvVals (decodeLimbs64 4 outBs) = P256ADX.p256Sqr (bvVals (decodeLimbs64 4 in0))) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' → Q (rc, ()) m'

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

private theorem limbsVal_p256_bv :
    limbsVal [P256ADX.p256_0, P256ADX.p256_1, P256ADX.p256_2, P256ADX.p256_3] = P256ADX.p256 := by
  decide

private theorem p256MulLimbs_wp (Γ : Env)
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256MulLimbsEnvSpec args m Q X →
      Func.wp Γ p256MulLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, halen, hblen, hQ⟩
  refine fiatBinLt4Limbs_wp Γ limbsVal_p256_bv "p256_mul"
    (fun as bs rs => limbsVal rs < P256ADX.p256 ∧
      limbsVal rs = P256ADX.p256MontMul (limbsVal as) (limbsVal bs) ∧
      bvVals rs = P256ADX.p256Mul (bvVals as) (bvVals bs))
    (fun as bs out0 R out pa pb m Q has hbs hout0 haLt hbLt hm' hk =>
      hMul (out, pa, pb, ()) m Q (fun _ _ _ _ => False)
        (Or.inl ⟨as, bs, out0, R, has, hbs, hout0, hbLt, hm',
          fun rs m' hrs ⟨_, hrel_if⟩ hm'' => hk rs m' hrs (hrel_if haLt) hm''⟩))
    hle0 hle1 hm halen hblen fun rc outBs m' hlen h01 h0eq hiff hrel hmOut =>
      hQ rc outBs m' hlen h01 h0eq hiff (fun hrc => by
        have ⟨hl0, hl1, _, _⟩ := hiff.mp hrc
        have ⟨hlt, hmont, hbv⟩ := hrel hrc
        rw [limbsVal_decodeLimbs64 (n := 4) hlen] at hlt hmont
        rw [limbsVal_decodeLimbs64 (n := 4) hl0, limbsVal_decodeLimbs64 (n := 4) hl1] at hmont
        exact ⟨hmont, hlt, hbv⟩) hmOut

private theorem p256SqrLimbs_wp (Γ : Env)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X) :
    ∀ args m Q X, p256SqrLimbsEnvSpec args m Q X →
      Func.wp Γ p256SqrLimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, halen, hQ⟩
  refine fiatUnaryLt4Limbs_wp Γ limbsVal_p256_bv "p256_sqr"
    (fun as rs => limbsVal rs < P256ADX.p256 ∧ limbsVal rs = P256ADX.p256MontSqr (limbsVal as) ∧
      bvVals rs = P256ADX.p256Sqr (bvVals as))
    (fun as out0 R out pa m Q has hout0 haLt hm' hk =>
      hSqr (out, pa, ()) m Q (fun _ _ _ _ => False)
        (Or.inl ⟨as, out0, R, has, hout0, Nat.lt_trans haLt P256ADX.p256_lt_sqr_bound, hm',
          fun rs m' hrs ⟨_, hlt, hmont, hbv⟩ hm'' => hk rs m' hrs ⟨hlt, hmont, hbv⟩ hm''⟩))
    hle0 hm halen fun rc outBs m' hlen h01 h0eq hiff hrel hmOut =>
      hQ rc outBs m' hlen h01 h0eq hiff (fun hrc => by
        have ⟨hl0, _⟩ := hiff.mp hrc
        have ⟨hlt, hmont, hbv⟩ := hrel hrc
        rw [limbsVal_decodeLimbs64 (n := 4) hlen] at hlt hmont
        rw [limbsVal_decodeLimbs64 (n := 4) hl0] at hmont
        exact ⟨hmont, hlt, hbv⟩) hmOut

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

def p256Unit : QbeUnit :=
  ⟨p256NativeMod, p256NativeEnv, p256NativeMod_ok⟩

end

public section

theorem p256Mul_callSpec :
    QbeCallSpec p256Unit "p256_mul_limbs" p256MulAbi p256MulDom p256MulPost :=
  fiatBinCallSpec (body := p256MulLimbsFn.body)
    (by simp [p256Unit, p256NativeMod, p256MulLimbsFn]) fun _ _ _ _ R m hle0 hle1 hm =>
      p256MulLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) _ m _ _
        ⟨_, _, R, hle0, hle1, hm, rfl, rfl, fun _ outBs _ hlen h01 h0eq hiff hval hmOut =>
          ⟨outBs, hlen, hmOut, rfl, hlen, h01, h0eq, fun _ => hiff, fun hrc _ =>
            let ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
            let ⟨h5, h6, h7⟩ := hval hrc
            ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩⟩

theorem p256Sqr_callSpec :
    QbeCallSpec p256Unit "p256_sqr_limbs" p256SqrAbi p256SqrDom p256SqrPost :=
  fiatUnaryCallSpec (by decide) (body := p256SqrLimbsFn.body)
    (by simp [p256Unit, p256NativeMod, p256SqrLimbsFn]) fun _ _ _ R m hle0 hm =>
      p256SqrLimbs_wp p256NativeEnv (fun _ _ _ _ h => h) _ m _ _
        ⟨_, R, hle0, hm, rfl, fun _ outBs _ hlen h01 h0eq hiff hval hmOut =>
          ⟨outBs, hlen, hmOut, rfl, hlen, h01, h0eq, fun _ => hiff, fun hrc _ =>
            let ⟨h1, h2⟩ := hiff.mp hrc
            let ⟨h3, h4, h5⟩ := hval hrc
            ⟨h1, h2, h3, h4, h5⟩⟩⟩

end

@[expose] public section

def p256MulProc : NativeProc where
  unit := p256Unit; fn := "p256_mul_limbs"; abi := p256MulAbi; dom := p256MulDom
  post := p256MulPost; spec := p256Mul_callSpec

def p256SqrProc : NativeProc where
  unit := p256Unit; fn := "p256_sqr_limbs"; abi := p256SqrAbi; dom := p256SqrDom
  post := p256SqrPost; spec := p256Sqr_callSpec

/-- Arch-parametric dual-ISA (`x86-64` & `AArch64`) `Realization byteSem` certificate bundle for
`p256Unit`, extending `ArchClaimBundle.DualArchCert`. -/
structure DualArchP256Cert (x64Sem arm64Sem : NativeSem) extends
    DualArchCert x64Sem arm64Sem p256Unit where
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

theorem DualArchP256Cert.mul_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256MulDom "p256_mul_limbs" p256MulAbi p256MulPost ∧
    c.arm64Real.image.Spec arm64Sem p256MulDom "p256_mul_limbs" p256MulAbi p256MulPost :=
  c.dual_spec c.hx64Mul c.harmMul p256Mul_callSpec

theorem DualArchP256Cert.sqr_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p256SqrDom "p256_sqr_limbs" p256SqrAbi p256SqrPost ∧
    c.arm64Real.image.Spec arm64Sem p256SqrDom "p256_sqr_limbs" p256SqrAbi p256SqrPost :=
  c.dual_spec c.hx64Sqr c.harmSqr p256Sqr_callSpec

theorem DualArchP256Cert.mul_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256MulDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_mul_limbs" p256MulAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_mul_limbs" p256MulAbi ins obsA) :
    obsX = obsA ∧ p256MulPost ins obsX :=
  let hpX := CodeImage.post_of_returns c.mul_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns c.mul_dual_spec.2 hdom hrA
  let hins2 := fiatBinDom_ins_gt1 hdom
  ⟨DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      out_bytes_unique_toNat 4 hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hins2).2.2.2.2.2.2.trans
          (hpA.2.2.2.2.2 ha hins2).2.2.2.2.2.2.symm), hpX⟩

theorem DualArchP256Cert.sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256SqrDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_sqr_limbs" p256SqrAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_sqr_limbs" p256SqrAbi ins obsA) :
    obsX = obsA ∧ p256SqrPost ins obsX :=
  let hpX := CodeImage.post_of_returns c.sqr_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns c.sqr_dual_spec.2 hdom hrA
  let hins1 := fiatUnaryDom_ins_gt0 hdom
  ⟨DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hins1) (hpA.2.2.2.2.1 hins1) fun hx ha =>
      out_bytes_unique_toNat 4 hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hins1).2.2.2.2.trans (hpA.2.2.2.2.2 ha hins1).2.2.2.2.symm), hpX⟩

end

end LeanQbe.T.Examples.FiatCrypto.P256
