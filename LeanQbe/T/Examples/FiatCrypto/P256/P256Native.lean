module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXSpec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Dual-Arch Bundle for `P256ADX`
(`FiatCrypto.P256.P256Native`)

Portable, ISA-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer wrappers and `QbeUnit`
packaging for `P256ADX` (`p256_mul` and `p256_sqr`) via `FiatCrypto.Kit.LimbNative`:
- `p256MulLimbsFn` (`"p256_mul_limbs"`) and `p256SqrLimbsFn` (`"p256_sqr_limbs"`): validate
  32-byte lengths and `< p256` bounds before invoking branch-free `p256_mul` / `p256_sqr`.
- `p256Unit : QbeUnit`, `p256MulProc : NativeProc`, `p256SqrProc : NativeProc`, and
  `DualArchP256Cert` extending `Kit.DualArchCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit

@[expose] public section

/-! ## 1. Byte-Buffer Wrappers (`p256_mul_limbs`, `p256_sqr_limbs`) & Native Contracts -/

def ltP256K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  ltLimbs4K P256ADX.p256_0 P256ADX.p256_1 P256ADX.p256_2 P256ADX.p256_3 x0 x1 x2 x3 k

def p256MulLimbsFn : Fn :=
  ⟨"p256_mul_limbs", [i64, i64, i64, i64, i64], [i64],
    fiatBinLt4LimbsBody P256ADX.p256_0 P256ADX.p256_1 P256ADX.p256_2 P256ADX.p256_3 "p256_mul"⟩

def p256SqrLimbsFn : Fn :=
  ⟨"p256_sqr_limbs", [i64, i64, i64], [i64],
    fiatUnaryLt4LimbsBody P256ADX.p256_0 P256ADX.p256_1 P256ADX.p256_2 P256ADX.p256_3 "p256_sqr"⟩

def p256NativeMod : Module :=
  ⟨[p256MulFn, p256SqrFn, p256MulLimbsFn, p256SqrLimbsFn], [], [], []⟩

def p256MulAbi : NativeAbi := fiatBinAbi 32
def p256SqrAbi : NativeAbi := fiatUnaryAbi 32
def p256MulDom : NativeDom := fiatBinDom 32
def p256SqrDom : NativeDom := fiatUnaryDom 32

def p256MulPost : NativePost :=
  fiatBinPost 4 (fun xs => limbsVal xs < P256ADX.p256) p256MulRel

def p256SqrPost : NativePost :=
  fiatUnaryPost 4 (fun xs => limbsVal xs < P256ADX.p256) p256SqrRel

def p256MulLimbsEnvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLimbsEnvSpec 4 (fun xs => limbsVal xs < P256ADX.p256) p256MulRel

def p256SqrLimbsEnvSpec : Spec [i64, i64, i64] [i64] :=
  fiatUnaryLimbsEnvSpec 4 (fun xs => limbsVal xs < P256ADX.p256) p256SqrRel

def p256NativeEnv : Env :=
  fiatNativeEnv
    [("p256_mul", p256MulSpec)]
    [("p256_sqr", p256SqrSpec)]
    [("p256_mul_limbs", p256MulLimbsEnvSpec)]
    [("p256_sqr_limbs", p256SqrLimbsEnvSpec)]

end

/-! ## 2. Wrapper WP Proofs, `ModuleOk`, `QbeUnit`, & `NativeProc`s -/

public section

private theorem limbsVal_p256_bv :
    limbsVal [P256ADX.p256_0, P256ADX.p256_1, P256ADX.p256_2, P256ADX.p256_3] = P256ADX.p256 := by
  decide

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
      · exact fiatBinLt4Limbs_envWp p256NativeEnv limbsVal_p256_bv "p256_mul" p256MulRel
          (by
            rintro args m0 Q0 ⟨as, bs, out0, R, has, hbs, ho, ⟨_, hb⟩, hm, hk⟩
            exact Or.inl ⟨as, bs, out0, R, has, hbs, ho, hb, hm, hk⟩)
          xs m Q X hc
      · exact fiatUnaryLt4Limbs_envWp p256NativeEnv limbsVal_p256_bv "p256_sqr" p256SqrRel
          (by
            rintro args m0 Q0 ⟨as, out0, R, has, ho, ha, hm, hk⟩
            exact Or.inl ⟨as, out0, R, has, ho,
              Nat.lt_trans ha P256ADX.p256_lt_sqr_bound, hm, hk⟩)
          xs m Q X hc)

end

@[expose] public section

def p256Unit : QbeUnit :=
  ⟨p256NativeMod, p256NativeEnv, p256NativeMod_ok⟩

end

public section

theorem p256Mul_callSpec :
    QbeCallSpec p256Unit "p256_mul_limbs" p256MulAbi p256MulDom p256MulPost :=
  fiatBinLimbs_callSpec_of_unit 4 p256MulLimbsFn.body
    (by simp [p256Unit, p256NativeMod, p256MulLimbsFn]) (fun _ _ _ _ h => h)

theorem p256Sqr_callSpec :
    QbeCallSpec p256Unit "p256_sqr_limbs" p256SqrAbi p256SqrDom p256SqrPost :=
  fiatUnaryLimbs_callSpec_of_unit 4 (by decide) p256SqrLimbsFn.body
    (by simp [p256Unit, p256NativeMod, p256SqrLimbsFn]) (fun _ _ _ _ h => h)

end

@[expose] public section

def p256MulProc : NativeProc where
  unit := p256Unit; fn := "p256_mul_limbs"; abi := p256MulAbi; dom := p256MulDom
  post := p256MulPost; spec := p256Mul_callSpec

def p256SqrProc : NativeProc where
  unit := p256Unit; fn := "p256_sqr_limbs"; abi := p256SqrAbi; dom := p256SqrDom
  post := p256SqrPost; spec := p256Sqr_callSpec

/-- Arch-parametric dual-ISA (`x86-64` & `AArch64`) `Realization byteSem` certificate bundle for
`p256Unit`, extending `Kit.DualArchCert`. -/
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
  DualArchCert.fiatBin_cross_arch_eq 4 c.mul_dual_spec hdom hrX hrA
    (fun _ _ _ _ ha _ h1 h2 _ _ =>
      limbs_eq_of_map_toNat ((h1.2 ha).2.2.trans (h2.2 ha).2.2.symm))

theorem DualArchP256Cert.sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP256Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p256SqrDom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p256_sqr_limbs" p256SqrAbi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p256_sqr_limbs" p256SqrAbi ins obsA) :
    obsX = obsA ∧ p256SqrPost ins obsX :=
  DualArchCert.fiatUnary_cross_arch_eq 4 c.sqr_dual_spec hdom hrX hrA
    (fun _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.2.2.2.trans h2.2.2.2.symm))

end

end LeanQbe.T.Examples.FiatCrypto.P256
