module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Spec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free Verified Native Unit for Curve25519 5×51 (`FiatCrypto.Curve25519.Fe51Native`)

Packages all five Curve25519 5×51 kernels (`fe51_mul`, `fe51_sqr`, `fe51_add`, `fe51_sub`,
`fe51_carry`) and their five byte-buffer C-ABI wrappers (`fe51_*_limbs`) into one closed,
arch-free `QbeUnit` (`fe51Unit`), five `NativeProc` entries, and `DualArchFe51Cert` extending
`Kit.DualArchCert` (`<= std3`, `0` Amd64/Arm64 imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Byte-Buffer Wrapper Kernels (`fe51_*_limbs`) -/

@[expose] public section

def fe51BinLimbsBody (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLeLimbsBody 5 callee inHi

def fe51UnaryLimbsBody (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64] [i64] :=
  fiatUnaryLeLimbsBody 5 callee inHi

def fe51LooseHiBV : BitVec 64 := BitVec.ofNat 64 fe51LooseHi
def fe51TightHiBV : BitVec 64 := BitVec.ofNat 64 fe51TightHi

def fe51MulLimbsFn : Fn :=
  ⟨"fe51_mul_limbs", [i64, i64, i64, i64, i64], [i64],
    fe51BinLimbsBody "fe51_mul" fe51LooseHiBV⟩

def fe51SqrLimbsFn : Fn :=
  ⟨"fe51_sqr_limbs", [i64, i64, i64], [i64],
    fe51UnaryLimbsBody "fe51_sqr" fe51LooseHiBV⟩

def fe51AddLimbsFn : Fn :=
  ⟨"fe51_add_limbs", [i64, i64, i64, i64, i64], [i64],
    fe51BinLimbsBody "fe51_add" fe51TightHiBV⟩

def fe51SubLimbsFn : Fn :=
  ⟨"fe51_sub_limbs", [i64, i64, i64, i64, i64], [i64],
    fe51BinLimbsBody "fe51_sub" fe51TightHiBV⟩

def fe51CarryLimbsFn : Fn :=
  ⟨"fe51_carry_limbs", [i64, i64, i64], [i64],
    fe51UnaryLimbsBody "fe51_carry" fe51LooseHiBV⟩

def fe51NativeMod : Module :=
  ⟨[fe51MulFn, fe51SqrFn, fe51AddFn, fe51SubFn, fe51CarryFn,
    fe51MulLimbsFn, fe51SqrLimbsFn, fe51AddLimbsFn, fe51SubLimbsFn, fe51CarryLimbsFn], [], [], []⟩

/-! ## 2. Byte-Buffer ABIs, Domains, Postconditions & Environment Specs -/

def fe51Abi : NativeAbi := fiatBinAbi 40
def fe51UnaryAbi : NativeAbi := fiatUnaryAbi 40
def fe51Dom : NativeDom := fiatBinDom 40
def fe51UnaryDom : NativeDom := fiatUnaryDom 40

def fe51BinPost (inHi : Nat)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fiatBinPost 5 (fun xs => ∀ x ∈ xs, x.toNat ≤ inHi) Rel

def fe51UnaryPost (inHi : Nat)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fiatUnaryPost 5 (fun xs => ∀ x ∈ xs, x.toNat ≤ inHi) Rel

def fe51MulRel (as bs rs : List (BitVec 64)) : Prop :=
  fe51Eval rs % fe51P = (fe51Eval as * fe51Eval bs) % fe51P ∧ Fe51Tight rs

def fe51SqrRel (as rs : List (BitVec 64)) : Prop :=
  fe51Eval rs % fe51P = (fe51Eval as * fe51Eval as) % fe51P ∧ Fe51Tight rs

def fe51AddRel (as bs rs : List (BitVec 64)) : Prop :=
  fe51Eval rs = fe51Eval as + fe51Eval bs ∧
  fe51Eval rs % fe51P = (fe51Eval as + fe51Eval bs) % fe51P ∧ Fe51Loose rs

def fe51SubRel (as bs rs : List (BitVec 64)) : Prop :=
  (fe51Eval rs : Int) % (fe51P : Int) =
    ((fe51Eval as : Int) - (fe51Eval bs : Int)) % (fe51P : Int) ∧ Fe51Loose rs

def fe51CarryRel (as rs : List (BitVec 64)) : Prop :=
  fe51Eval rs % fe51P = fe51Eval as % fe51P ∧ Fe51Tight rs

def fe51MulPost : NativePost := fe51BinPost fe51LooseHi fe51MulRel
def fe51SqrPost : NativePost := fe51UnaryPost fe51LooseHi fe51SqrRel
def fe51AddPost : NativePost := fe51BinPost fe51TightHi fe51AddRel
def fe51SubPost : NativePost := fe51BinPost fe51TightHi fe51SubRel
def fe51CarryPost : NativePost := fe51UnaryPost fe51LooseHi fe51CarryRel

def fe51BinLimbsEnvSpec (inHi : Nat)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLimbsEnvSpec 5 (fun xs => ∀ x ∈ xs, x.toNat ≤ inHi) Rel

def fe51UnaryLimbsEnvSpec (inHi : Nat)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fiatUnaryLimbsEnvSpec 5 (fun xs => ∀ x ∈ xs, x.toNat ≤ inHi) Rel

def fe51NativeEnv : Env :=
  fiatNativeEnv
    [("fe51_mul", fe51MulSpec), ("fe51_add", fe51AddSpec), ("fe51_sub", fe51SubSpec)]
    [("fe51_sqr", fe51SqrSpec), ("fe51_carry", fe51CarrySpec)]
    [("fe51_mul_limbs", fe51BinLimbsEnvSpec fe51LooseHi fe51MulRel),
     ("fe51_add_limbs", fe51BinLimbsEnvSpec fe51TightHi fe51AddRel),
     ("fe51_sub_limbs", fe51BinLimbsEnvSpec fe51TightHi fe51SubRel)]
    [("fe51_sqr_limbs", fe51UnaryLimbsEnvSpec fe51LooseHi fe51SqrRel),
     ("fe51_carry_limbs", fe51UnaryLimbsEnvSpec fe51LooseHi fe51CarryRel)]

end

/-! ## 3. `ModuleOk`, `QbeUnit`, `QbeCallSpec`, `NativeProc`s & Dual-Arch Bundle -/

private theorem fe51LooseHiBV_toNat : fe51LooseHiBV.toNat = fe51LooseHi := by decide
private theorem fe51TightHiBV_toNat : fe51TightHiBV.toNat = fe51TightHi := by decide
private theorem fe51MulLimbs_wf : Fn.Wf fe51MulLimbsFn := by t_wf_reify
private theorem fe51SqrLimbs_wf : Fn.Wf fe51SqrLimbsFn := by t_wf_reify
private theorem fe51AddLimbs_wf : Fn.Wf fe51AddLimbsFn := by t_wf_reify
private theorem fe51SubLimbs_wf : Fn.Wf fe51SubLimbsFn := by t_wf_reify
private theorem fe51CarryLimbs_wf : Fn.Wf fe51CarryLimbsFn := by t_wf_reify
private theorem fe51NativeMod_acyclic : fe51NativeMod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for all 10 functions of `fe51NativeMod` (`<= std3`). -/
public theorem fe51NativeMod_ok : ModuleOk fe51NativeEnv fe51NativeMod :=
  Module.moduleOk_of_checkAcyclic fe51NativeMod_acyclic
    (fun _ h => by
      simp only [fe51NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fe51Mul_wf
      · exact fe51Sqr_wf
      · exact fe51Add_wf
      · exact fe51Sub_wf
      · exact fe51Carry_wf
      · exact fe51MulLimbs_wf
      · exact fe51SqrLimbs_wf
      · exact fe51AddLimbs_wf
      · exact fe51SubLimbs_wf
      · exact fe51CarryLimbs_wf)
    (fun _ h xs m Q X hc => by
      simp only [fe51NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fe51_mul_correct fe51NativeEnv xs m Q X hc
      · exact fe51_sqr_correct fe51NativeEnv xs m Q X hc
      · exact fe51_add_correct fe51NativeEnv xs m Q X hc
      · exact fe51_sub_correct fe51NativeEnv xs m Q X hc
      · exact fe51_carry_correct fe51NativeEnv xs m Q X hc
      · exact fiatBinLeLimbs_envWp fe51NativeEnv 5 (by decide) "fe51_mul" fe51LooseHiBV _
          (fun _ _ => by rw [fe51LooseHiBV_toNat]; rfl)
          fe51MulRel (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact fiatUnaryLeLimbs_envWp fe51NativeEnv 5 (by decide) "fe51_sqr" fe51LooseHiBV _
          (fun _ _ => by rw [fe51LooseHiBV_toNat]; rfl)
          fe51SqrRel (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact fiatBinLeLimbs_envWp fe51NativeEnv 5 (by decide) "fe51_add" fe51TightHiBV _
          (fun _ _ => by rw [fe51TightHiBV_toNat]; rfl)
          fe51AddRel (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact fiatBinLeLimbs_envWp fe51NativeEnv 5 (by decide) "fe51_sub" fe51TightHiBV _
          (fun _ _ => by rw [fe51TightHiBV_toNat]; rfl)
          fe51SubRel (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact fiatUnaryLeLimbs_envWp fe51NativeEnv 5 (by decide) "fe51_carry" fe51LooseHiBV _
          (fun _ _ => by rw [fe51LooseHiBV_toNat]; rfl)
          fe51CarryRel (fun _ _ _ h => Or.inl h) xs m Q X hc)

/-- Closed arch-free QBE unit containing all 5 Curve25519 5×51 kernels and wrappers. -/
@[expose] public def fe51Unit : QbeUnit :=
  ⟨fe51NativeMod, fe51NativeEnv, fe51NativeMod_ok⟩

public theorem fe51Mul_callSpec :
    QbeCallSpec fe51Unit "fe51_mul_limbs" fe51Abi fe51Dom fe51MulPost :=
  fiatBinLimbs_callSpec_of_unit (InPred := Fe51Loose) (Rel := fe51MulRel) 5 fe51MulLimbsFn.body
    (by simp [fe51Unit, fe51NativeMod, fe51MulLimbsFn]) (fun _ _ _ _ h => h)

public theorem fe51Sqr_callSpec :
    QbeCallSpec fe51Unit "fe51_sqr_limbs" fe51UnaryAbi fe51UnaryDom fe51SqrPost :=
  fiatUnaryLimbs_callSpec_of_unit (InPred := Fe51Loose) (Rel := fe51SqrRel) 5 (by decide)
    fe51SqrLimbsFn.body (by simp [fe51Unit, fe51NativeMod, fe51SqrLimbsFn]) (fun _ _ _ _ h => h)

public theorem fe51Add_callSpec :
    QbeCallSpec fe51Unit "fe51_add_limbs" fe51Abi fe51Dom fe51AddPost :=
  fiatBinLimbs_callSpec_of_unit (InPred := Fe51Tight) (Rel := fe51AddRel) 5 fe51AddLimbsFn.body
    (by simp [fe51Unit, fe51NativeMod, fe51AddLimbsFn]) (fun _ _ _ _ h => h)

public theorem fe51Sub_callSpec :
    QbeCallSpec fe51Unit "fe51_sub_limbs" fe51Abi fe51Dom fe51SubPost :=
  fiatBinLimbs_callSpec_of_unit (InPred := Fe51Tight) (Rel := fe51SubRel) 5 fe51SubLimbsFn.body
    (by simp [fe51Unit, fe51NativeMod, fe51SubLimbsFn]) (fun _ _ _ _ h => h)

public theorem fe51Carry_callSpec :
    QbeCallSpec fe51Unit "fe51_carry_limbs" fe51UnaryAbi fe51UnaryDom fe51CarryPost :=
  fiatUnaryLimbs_callSpec_of_unit (InPred := Fe51Loose) (Rel := fe51CarryRel) 5 (by decide)
    fe51CarryLimbsFn.body (by simp [fe51Unit, fe51NativeMod, fe51CarryLimbsFn]) (fun _ _ _ _ h => h)

@[expose] public section

def fe51MulProc : NativeProc :=
  ⟨fe51Unit, "fe51_mul_limbs", fe51Abi, fe51Dom, fe51MulPost, fe51Mul_callSpec⟩
def fe51SqrProc : NativeProc :=
  ⟨fe51Unit, "fe51_sqr_limbs", fe51UnaryAbi, fe51UnaryDom, fe51SqrPost, fe51Sqr_callSpec⟩
def fe51AddProc : NativeProc :=
  ⟨fe51Unit, "fe51_add_limbs", fe51Abi, fe51Dom, fe51AddPost, fe51Add_callSpec⟩
def fe51SubProc : NativeProc :=
  ⟨fe51Unit, "fe51_sub_limbs", fe51Abi, fe51Dom, fe51SubPost, fe51Sub_callSpec⟩
def fe51CarryProc : NativeProc :=
  ⟨fe51Unit, "fe51_carry_limbs", fe51UnaryAbi, fe51UnaryDom, fe51CarryPost, fe51Carry_callSpec⟩

/-- Dual-architecture host-free `byteSem` certificate bundle for Curve25519 `5×51`,
extending `Kit.DualArchCert`. -/
structure DualArchFe51Cert (x64Sem arm64Sem : NativeSem) extends
    DualArchCert x64Sem arm64Sem fe51Unit where
  hx64Mul   : "fe51_mul_limbs" ∈ x64Real.exports
  hx64Sqr   : "fe51_sqr_limbs" ∈ x64Real.exports
  hx64Add   : "fe51_add_limbs" ∈ x64Real.exports
  hx64Sub   : "fe51_sub_limbs" ∈ x64Real.exports
  hx64Carry : "fe51_carry_limbs" ∈ x64Real.exports
  harmMul   : "fe51_mul_limbs" ∈ arm64Real.exports
  harmSqr   : "fe51_sqr_limbs" ∈ arm64Real.exports
  harmAdd   : "fe51_add_limbs" ∈ arm64Real.exports
  harmSub   : "fe51_sub_limbs" ∈ arm64Real.exports
  harmCarry : "fe51_carry_limbs" ∈ arm64Real.exports

end

public section

theorem DualArchFe51Cert.mul_dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchFe51Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe51Dom "fe51_mul_limbs" fe51Abi fe51MulPost ∧
    C.arm64Real.image.Spec arm64Sem fe51Dom "fe51_mul_limbs" fe51Abi fe51MulPost :=
  C.dual_spec C.hx64Mul C.harmMul fe51Mul_callSpec

theorem DualArchFe51Cert.sqr_dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchFe51Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe51UnaryDom "fe51_sqr_limbs" fe51UnaryAbi fe51SqrPost ∧
    C.arm64Real.image.Spec arm64Sem fe51UnaryDom "fe51_sqr_limbs" fe51UnaryAbi fe51SqrPost :=
  C.dual_spec C.hx64Sqr C.harmSqr fe51Sqr_callSpec

theorem DualArchFe51Cert.add_dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchFe51Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe51Dom "fe51_add_limbs" fe51Abi fe51AddPost ∧
    C.arm64Real.image.Spec arm64Sem fe51Dom "fe51_add_limbs" fe51Abi fe51AddPost :=
  C.dual_spec C.hx64Add C.harmAdd fe51Add_callSpec

theorem DualArchFe51Cert.sub_dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchFe51Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe51Dom "fe51_sub_limbs" fe51Abi fe51SubPost ∧
    C.arm64Real.image.Spec arm64Sem fe51Dom "fe51_sub_limbs" fe51Abi fe51SubPost :=
  C.dual_spec C.hx64Sub C.harmSub fe51Sub_callSpec

theorem DualArchFe51Cert.carry_dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchFe51Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe51UnaryDom "fe51_carry_limbs" fe51UnaryAbi fe51CarryPost ∧
    C.arm64Real.image.Spec arm64Sem fe51UnaryDom "fe51_carry_limbs" fe51UnaryAbi fe51CarryPost :=
  C.dual_spec C.hx64Carry C.harmCarry fe51Carry_callSpec

theorem fe51Dom_sized40 (a b : Nat) :
    fe51Dom (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) = true :=
  fiatBinDom_sized 40 40 (SizedBytes.ofNat 40 a) (SizedBytes.ofNat 40 b) rfl rfl (by decide)

theorem fe51UnaryDom_sized40 (a : Nat) :
    fe51UnaryDom (sizedInputs #[SizedBytes.ofNat 40 a]) = true :=
  fiatUnaryDom_sized 40 40 (SizedBytes.ofNat 40 a) rfl (by decide)

end

end LeanQbe.T.Examples.FiatCrypto.Curve25519
