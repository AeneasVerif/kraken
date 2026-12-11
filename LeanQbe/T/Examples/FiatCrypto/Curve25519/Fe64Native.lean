module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Spec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Dual-Arch Bundle for Curve25519 `4×64` (`Fe64Native`)

Portable, ISA-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer wrappers and `QbeUnit`
packaging for Curve25519 saturated `4×64` Solinas arithmetic (`fe64_mul`, `fe64_sqr`, `fe64_add`,
`fe64_sub`), instantiated from `FiatCrypto.Kit.LimbNative`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.Kit

@[expose] public section

/-! ## 1. Byte-Buffer Wrappers (`fe64_*_limbs`) & Native Contracts -/

def fe64BinLimbsBody (callee : Sym) : Func [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLenLimbsBody 4 callee

def fe64UnaryLimbsBody (callee : Sym) : Func [i64, i64, i64] [i64] :=
  fiatUnaryLenLimbsBody 4 callee

def fe64MulLimbsFn : Fn :=
  ⟨"fe64_mul_limbs", [i64, i64, i64, i64, i64], [i64], fe64BinLimbsBody "fe64_mul"⟩
def fe64SqrLimbsFn : Fn :=
  ⟨"fe64_sqr_limbs", [i64, i64, i64], [i64], fe64UnaryLimbsBody "fe64_sqr"⟩
def fe64AddLimbsFn : Fn :=
  ⟨"fe64_add_limbs", [i64, i64, i64, i64, i64], [i64], fe64BinLimbsBody "fe64_add"⟩
def fe64SubLimbsFn : Fn :=
  ⟨"fe64_sub_limbs", [i64, i64, i64, i64, i64], [i64], fe64BinLimbsBody "fe64_sub"⟩

def fe64NativeMod : Module :=
  ⟨[fe64MulFn, fe64SqrFn, fe64AddFn, fe64SubFn,
    fe64MulLimbsFn, fe64SqrLimbsFn, fe64AddLimbsFn, fe64SubLimbsFn], [], [], []⟩

def fe64Abi : NativeAbi := fiatBinAbi 32
def fe64UnaryAbi : NativeAbi := fiatUnaryAbi 32
def fe64Dom : NativeDom := fiatBinDom 32
def fe64UnaryDom : NativeDom := fiatUnaryDom 32

def fe64BinPost (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    NativePost :=
  fiatBinPost 4 (fun _ => True) Rel

def fe64UnaryPost (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fiatUnaryPost 4 (fun _ => True) Rel

def fe64MulPost : NativePost := fe64BinPost fe64MulRel
def fe64SqrPost : NativePost := fe64UnaryPost fe64SqrRel
def fe64AddPost : NativePost := fe64BinPost fe64AddRel
def fe64SubPost : NativePost := fe64BinPost fe64SubRel

def fe64BinLimbsEnvSpec (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLimbsEnvSpec 4 (fun _ => True) Rel

def fe64UnaryLimbsEnvSpec (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fiatUnaryLimbsEnvSpec 4 (fun _ => True) Rel

def fe64NativeEnv : Env :=
  fiatNativeEnv
    [("fe64_mul", fe64MulSpec), ("fe64_add", fe64AddSpec), ("fe64_sub", fe64SubSpec)]
    [("fe64_sqr", fe64SqrSpec)]
    [("fe64_mul_limbs", fe64BinLimbsEnvSpec fe64MulRel),
     ("fe64_add_limbs", fe64BinLimbsEnvSpec fe64AddRel),
     ("fe64_sub_limbs", fe64BinLimbsEnvSpec fe64SubRel)]
    [("fe64_sqr_limbs", fe64UnaryLimbsEnvSpec fe64SqrRel)]

end

/-! ## 2. `ModuleOk`, `QbeUnit`, `QbeCallSpec`, & `NativeProc`s -/

private theorem fe64MulLimbs_wf : Fn.Wf fe64MulLimbsFn := by t_wf_reify
private theorem fe64SqrLimbs_wf : Fn.Wf fe64SqrLimbsFn := by t_wf_reify
private theorem fe64AddLimbs_wf : Fn.Wf fe64AddLimbsFn := by t_wf_reify
private theorem fe64SubLimbs_wf : Fn.Wf fe64SubLimbsFn := by t_wf_reify
private theorem fe64NativeMod_acyclic : fe64NativeMod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for all 8 functions of `fe64NativeMod` (`<= std3`). -/
public theorem fe64NativeMod_ok : ModuleOk fe64NativeEnv fe64NativeMod :=
  Module.moduleOk_of_checkAcyclic fe64NativeMod_acyclic
    (fun _ h => by
      simp only [fe64NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fe64Mul_wf
      · exact fe64Sqr_wf
      · exact fe64Add_wf
      · exact fe64Sub_wf
      · exact fe64MulLimbs_wf
      · exact fe64SqrLimbs_wf
      · exact fe64AddLimbs_wf
      · exact fe64SubLimbs_wf)
    (fun _ h xs m Q X hc => by
      simp only [fe64NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fe64_mul_correct fe64NativeEnv xs m Q X hc
      · exact fe64_sqr_correct fe64NativeEnv xs m Q X hc
      · exact fe64_add_correct fe64NativeEnv xs m Q X hc
      · exact fe64_sub_correct fe64NativeEnv xs m Q X hc
      · exact fiatBinLenLimbs_wp fe64NativeEnv 4 (by decide) "fe64_mul" fe64MulRel
          (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact fiatUnaryLenLimbs_wp fe64NativeEnv 4 (by decide) "fe64_sqr" fe64SqrRel
          (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact fiatBinLenLimbs_wp fe64NativeEnv 4 (by decide) "fe64_add" fe64AddRel
          (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact fiatBinLenLimbs_wp fe64NativeEnv 4 (by decide) "fe64_sub" fe64SubRel
          (fun _ _ _ h => Or.inl h) xs m Q X hc)

/-- Verified arch-free `QbeUnit` exporting all 4 Curve25519 `4×64` kernels and wrappers. -/
@[expose] public def fe64Unit : QbeUnit :=
  ⟨fe64NativeMod, fe64NativeEnv, fe64NativeMod_ok⟩

public section

theorem fe64Mul_callSpec : QbeCallSpec fe64Unit "fe64_mul_limbs" fe64Abi fe64Dom fe64MulPost :=
  fiatBinLimbs_callSpec_of_unit (InPred := fun _ => True) (Rel := fe64MulRel) 4 fe64MulLimbsFn.body
    (by simp [fe64Unit, fe64NativeMod, fe64MulLimbsFn]) (fun _ _ _ _ h => h)

theorem fe64Sqr_callSpec :
    QbeCallSpec fe64Unit "fe64_sqr_limbs" fe64UnaryAbi fe64UnaryDom fe64SqrPost :=
  fiatUnaryLimbs_callSpec_of_unit (InPred := fun _ => True) (Rel := fe64SqrRel) 4 (by decide)
    fe64SqrLimbsFn.body (by simp [fe64Unit, fe64NativeMod, fe64SqrLimbsFn]) (fun _ _ _ _ h => h)

theorem fe64Add_callSpec : QbeCallSpec fe64Unit "fe64_add_limbs" fe64Abi fe64Dom fe64AddPost :=
  fiatBinLimbs_callSpec_of_unit (InPred := fun _ => True) (Rel := fe64AddRel) 4 fe64AddLimbsFn.body
    (by simp [fe64Unit, fe64NativeMod, fe64AddLimbsFn]) (fun _ _ _ _ h => h)

theorem fe64Sub_callSpec : QbeCallSpec fe64Unit "fe64_sub_limbs" fe64Abi fe64Dom fe64SubPost :=
  fiatBinLimbs_callSpec_of_unit (InPred := fun _ => True) (Rel := fe64SubRel) 4 fe64SubLimbsFn.body
    (by simp [fe64Unit, fe64NativeMod, fe64SubLimbsFn]) (fun _ _ _ _ h => h)

end

@[expose] public section

def fe64MulProc : NativeProc :=
  ⟨fe64Unit, "fe64_mul_limbs", fe64Abi, fe64Dom, fe64MulPost, fe64Mul_callSpec⟩
def fe64SqrProc : NativeProc :=
  ⟨fe64Unit, "fe64_sqr_limbs", fe64UnaryAbi, fe64UnaryDom, fe64SqrPost, fe64Sqr_callSpec⟩
def fe64AddProc : NativeProc :=
  ⟨fe64Unit, "fe64_add_limbs", fe64Abi, fe64Dom, fe64AddPost, fe64Add_callSpec⟩
def fe64SubProc : NativeProc :=
  ⟨fe64Unit, "fe64_sub_limbs", fe64Abi, fe64Dom, fe64SubPost, fe64Sub_callSpec⟩

/-! ## 3. Dual-Architecture (`x86-64` & `AArch64`) `Realization byteSem` Certificate Bundle -/

/-- Dual-architecture host-free `byteSem` certificate bundle for Curve25519 `4×64` Solinas,
extending `Kit.DualArchCert`. -/
structure DualArchFe64Cert (x64Sem arm64Sem : NativeSem) extends
    DualArchCert x64Sem arm64Sem fe64Unit where
  hx64Mul : "fe64_mul_limbs" ∈ x64Real.exports
  hx64Sqr : "fe64_sqr_limbs" ∈ x64Real.exports
  hx64Add : "fe64_add_limbs" ∈ x64Real.exports
  hx64Sub : "fe64_sub_limbs" ∈ x64Real.exports
  harmMul : "fe64_mul_limbs" ∈ arm64Real.exports
  harmSqr : "fe64_sqr_limbs" ∈ arm64Real.exports
  harmAdd : "fe64_add_limbs" ∈ arm64Real.exports
  harmSub : "fe64_sub_limbs" ∈ arm64Real.exports

end

public section

theorem fe64Dom_sized32 (a b : Nat) :
    fe64Dom (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) = true :=
  fiatBinDom_sized 32 32 (SizedBytes.ofNat 32 a) (SizedBytes.ofNat 32 b) rfl rfl (by decide)

theorem fe64UnaryDom_sized32 (a : Nat) :
    fe64UnaryDom (sizedInputs #[SizedBytes.ofNat 32 a]) = true :=
  fiatUnaryDom_sized 32 32 (SizedBytes.ofNat 32 a) rfl (by decide)

namespace DualArchFe64Cert

theorem mul_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe64Dom "fe64_mul_limbs" fe64Abi fe64MulPost ∧
    C.arm64Real.image.Spec arm64Sem fe64Dom "fe64_mul_limbs" fe64Abi fe64MulPost :=
  C.dual_spec C.hx64Mul C.harmMul fe64Mul_callSpec

theorem sqr_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe64UnaryDom "fe64_sqr_limbs" fe64UnaryAbi fe64SqrPost ∧
    C.arm64Real.image.Spec arm64Sem fe64UnaryDom "fe64_sqr_limbs" fe64UnaryAbi fe64SqrPost :=
  C.dual_spec C.hx64Sqr C.harmSqr fe64Sqr_callSpec

theorem add_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe64Dom "fe64_add_limbs" fe64Abi fe64AddPost ∧
    C.arm64Real.image.Spec arm64Sem fe64Dom "fe64_add_limbs" fe64Abi fe64AddPost :=
  C.dual_spec C.hx64Add C.harmAdd fe64Add_callSpec

theorem sub_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe64Dom "fe64_sub_limbs" fe64Abi fe64SubPost ∧
    C.arm64Real.image.Spec arm64Sem fe64Dom "fe64_sub_limbs" fe64Abi fe64SubPost :=
  C.dual_spec C.hx64Sub C.harmSub fe64Sub_callSpec

theorem mul_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : fe64Dom ins = true) (_ : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe64_mul_limbs" fe64Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe64_mul_limbs" fe64Abi ins obsA) :
    obsX = obsA :=
  (DualArchCert.fiatBin_cross_arch_eq (InPred := fun _ => True) (Rel := fe64MulRel) 4
    C.mul_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))).1

theorem add_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : fe64Dom ins = true) (_ : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe64_add_limbs" fe64Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe64_add_limbs" fe64Abi ins obsA) :
    obsX = obsA :=
  (DualArchCert.fiatBin_cross_arch_eq (InPred := fun _ => True) (Rel := fe64AddRel) 4
    C.add_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))).1

theorem sub_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : fe64Dom ins = true) (_ : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe64_sub_limbs" fe64Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe64_sub_limbs" fe64Abi ins obsA) :
    obsX = obsA :=
  (DualArchCert.fiatBin_cross_arch_eq (InPred := fun _ => True) (Rel := fe64SubRel) 4
    C.sub_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))).1

theorem sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : fe64UnaryDom ins = true) (_ : 0 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe64_sqr_limbs" fe64UnaryAbi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe64_sqr_limbs" fe64UnaryAbi ins obsA) :
    obsX = obsA :=
  (DualArchCert.fiatUnary_cross_arch_eq (InPred := fun _ => True) (Rel := fe64SqrRel) 4
    C.sqr_dual_spec hdom hrX hrA
    (fun _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))).1

end DualArchFe64Cert

end

end LeanQbe.T.Examples.FiatCrypto.Curve25519
