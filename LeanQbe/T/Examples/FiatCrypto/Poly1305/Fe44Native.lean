module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Spec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free Verified Native Unit & Dual-Arch Certificate Bundle for Poly1305 3×44 (`Fe44Native`)

Packages all five Poly1305 `3×44` (`44/43/43`, `p = 2^130 - 5`) kernels (`fe44_mul`, `fe44_sqr`,
`fe44_add`, `fe44_sub`, `fe44_carry`) and their five 24-byte C-ABI wrappers (`fe44_*_limbs`) into
`fe44Unit`, five `NativeProc` entries, and `DualArchFe44Cert` via `FiatCrypto.Kit.LimbNative`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Poly1305

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Byte-Buffer Wrapper Kernels (`fe44_*_limbs`, 24-Byte Buffers) -/

@[expose] public section

def fe44BinLimbsBody (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fiatBinBoundsLimbsBody 3 callee his

def fe44UnaryLimbsBody (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64] [i64] :=
  fiatUnaryBoundsLimbsBody 3 callee his

def fe44LooseHisBV : List (BitVec 64) := fe44LooseHis.map (BitVec.ofNat 64)
def fe44TightHisBV : List (BitVec 64) := fe44TightHis.map (BitVec.ofNat 64)

def fe44MulLimbsFn : Fn :=
  ⟨"fe44_mul_limbs", [i64, i64, i64, i64, i64], [i64],
    fe44BinLimbsBody "fe44_mul" fe44LooseHisBV⟩

def fe44SqrLimbsFn : Fn :=
  ⟨"fe44_sqr_limbs", [i64, i64, i64], [i64],
    fe44UnaryLimbsBody "fe44_sqr" fe44LooseHisBV⟩

def fe44AddLimbsFn : Fn :=
  ⟨"fe44_add_limbs", [i64, i64, i64, i64, i64], [i64],
    fe44BinLimbsBody "fe44_add" fe44TightHisBV⟩

def fe44SubLimbsFn : Fn :=
  ⟨"fe44_sub_limbs", [i64, i64, i64, i64, i64], [i64],
    fe44BinLimbsBody "fe44_sub" fe44TightHisBV⟩

def fe44CarryLimbsFn : Fn :=
  ⟨"fe44_carry_limbs", [i64, i64, i64], [i64],
    fe44UnaryLimbsBody "fe44_carry" fe44LooseHisBV⟩

/-- Complete 10-function QBE module (5 core 3×44 kernels + 5 `*_limbs` C-ABI entries). -/
def fe44NativeMod : Module :=
  ⟨[fe44MulFn, fe44SqrFn, fe44AddFn, fe44SubFn, fe44CarryFn,
    fe44MulLimbsFn, fe44SqrLimbsFn, fe44AddLimbsFn, fe44SubLimbsFn, fe44CarryLimbsFn], [], [], []⟩

/-! ## 2. Byte-Buffer ABIs, Domains, Postconditions & Environment Specs -/

def fe44Abi : NativeAbi := fiatBinAbi 24
def fe44UnaryAbi : NativeAbi := fiatUnaryAbi 24
def fe44Dom : NativeDom := fiatBinDom 24
def fe44UnaryDom : NativeDom := fiatUnaryDom 24

def fe44BinPost (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fiatBinPost 3 InPred Rel

def fe44UnaryPost (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fiatUnaryPost 3 InPred Rel

def fe44MulPost : NativePost := fe44BinPost Fe44LooseBV fe44MulRel
def fe44SqrPost : NativePost := fe44UnaryPost Fe44LooseBV fe44SqrRel
def fe44AddPost : NativePost := fe44BinPost Fe44TightBV fe44AddRel
def fe44SubPost : NativePost := fe44BinPost Fe44TightBV fe44SubRel
def fe44CarryPost : NativePost := fe44UnaryPost Fe44LooseBV fe44CarryRel

def fe44BinLimbsEnvSpec (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLimbsEnvSpec 3 InPred Rel

def fe44UnaryLimbsEnvSpec (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fiatUnaryLimbsEnvSpec 3 InPred Rel

def fe44NativeEnv : Env :=
  fiatNativeEnv
    [("fe44_mul", fe44MulSpec), ("fe44_add", fe44AddSpec), ("fe44_sub", fe44SubSpec)]
    [("fe44_sqr", fe44SqrSpec), ("fe44_carry", fe44CarrySpec)]
    [("fe44_mul_limbs", fe44BinLimbsEnvSpec Fe44LooseBV fe44MulRel),
     ("fe44_add_limbs", fe44BinLimbsEnvSpec Fe44TightBV fe44AddRel),
     ("fe44_sub_limbs", fe44BinLimbsEnvSpec Fe44TightBV fe44SubRel)]
    [("fe44_sqr_limbs", fe44UnaryLimbsEnvSpec Fe44LooseBV fe44SqrRel),
     ("fe44_carry_limbs", fe44UnaryLimbsEnvSpec Fe44LooseBV fe44CarryRel)]

end

/-! ## 3. `ModuleOk`, `QbeUnit`, `QbeCallSpec`, & `NativeProc`s -/

private theorem fe44LooseBounds_iff {xs : List (BitVec 64)} (hlen : xs.length = 3) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (fe44LooseHisBV[i]'(by simp [fe44LooseHisBV, fe44LooseHis]; omega)).toNat) ↔
      Fe44LooseBV xs :=
  limbsBounds3_iff hlen (by decide)

private theorem fe44TightBounds_iff {xs : List (BitVec 64)} (hlen : xs.length = 3) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (fe44TightHisBV[i]'(by simp [fe44TightHisBV, fe44TightHis]; omega)).toNat) ↔
      Fe44TightBV xs :=
  limbsBounds3_iff hlen (by decide)

private theorem fe44MulLimbs_wf : Fn.Wf fe44MulLimbsFn := by t_wf_reify
private theorem fe44SqrLimbs_wf : Fn.Wf fe44SqrLimbsFn := by t_wf_reify
private theorem fe44AddLimbs_wf : Fn.Wf fe44AddLimbsFn := by t_wf_reify
private theorem fe44SubLimbs_wf : Fn.Wf fe44SubLimbsFn := by t_wf_reify
private theorem fe44CarryLimbs_wf : Fn.Wf fe44CarryLimbsFn := by t_wf_reify
private theorem fe44NativeMod_acyclic : fe44NativeMod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for all 10 functions of `fe44NativeMod` (`<= std3`). -/
public theorem fe44NativeMod_ok : ModuleOk fe44NativeEnv fe44NativeMod :=
  Module.moduleOk_of_checkAcyclic fe44NativeMod_acyclic
    (fun _ h => by
      simp only [fe44NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fe44Mul_wf
      · exact fe44Sqr_wf
      · exact fe44Add_wf
      · exact fe44Sub_wf
      · exact fe44Carry_wf
      · exact fe44MulLimbs_wf
      · exact fe44SqrLimbs_wf
      · exact fe44AddLimbs_wf
      · exact fe44SubLimbs_wf
      · exact fe44CarryLimbs_wf)
    (fun _ h xs m Q X hc => by
      simp only [fe44NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fe44_mul_correct fe44NativeEnv xs m Q X hc
      · exact fe44_sqr_correct fe44NativeEnv xs m Q X hc
      · exact fe44_add_correct fe44NativeEnv xs m Q X hc
      · exact fe44_sub_correct fe44NativeEnv xs m Q X hc
      · exact fe44_carry_correct fe44NativeEnv xs m Q X hc
      · exact fiatBinBoundsLimbs_envWp fe44NativeEnv 3 (by decide) "fe44_mul" fe44LooseHisBV rfl
          Fe44LooseBV (fun _ => fe44LooseBounds_iff) fe44MulRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatUnaryBoundsLimbs_envWp fe44NativeEnv 3 (by decide) "fe44_sqr" fe44LooseHisBV rfl
          Fe44LooseBV (fun _ => fe44LooseBounds_iff) fe44SqrRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatBinBoundsLimbs_envWp fe44NativeEnv 3 (by decide) "fe44_add" fe44TightHisBV rfl
          Fe44TightBV (fun _ => fe44TightBounds_iff) fe44AddRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatBinBoundsLimbs_envWp fe44NativeEnv 3 (by decide) "fe44_sub" fe44TightHisBV rfl
          Fe44TightBV (fun _ => fe44TightBounds_iff) fe44SubRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatUnaryBoundsLimbs_envWp fe44NativeEnv 3 (by decide) "fe44_carry" fe44LooseHisBV rfl
          Fe44LooseBV (fun _ => fe44LooseBounds_iff) fe44CarryRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc)

/-- Closed arch-free QBE unit containing all 5 Poly1305 3×44 kernels and wrappers. -/
@[expose] public def fe44Unit : QbeUnit :=
  ⟨fe44NativeMod, fe44NativeEnv, fe44NativeMod_ok⟩

public section

theorem fe44Mul_callSpec : QbeCallSpec fe44Unit "fe44_mul_limbs" fe44Abi fe44Dom fe44MulPost :=
  fiatBinLimbs_callSpec_of_unit 3 fe44MulLimbsFn.body
    (by simp [fe44Unit, fe44NativeMod, fe44MulLimbsFn]) (fun _ _ _ _ h => h)

theorem fe44Sqr_callSpec :
    QbeCallSpec fe44Unit "fe44_sqr_limbs" fe44UnaryAbi fe44UnaryDom fe44SqrPost :=
  fiatUnaryLimbs_callSpec_of_unit 3 (by decide) fe44SqrLimbsFn.body
    (by simp [fe44Unit, fe44NativeMod, fe44SqrLimbsFn]) (fun _ _ _ _ h => h)

theorem fe44Add_callSpec : QbeCallSpec fe44Unit "fe44_add_limbs" fe44Abi fe44Dom fe44AddPost :=
  fiatBinLimbs_callSpec_of_unit 3 fe44AddLimbsFn.body
    (by simp [fe44Unit, fe44NativeMod, fe44AddLimbsFn]) (fun _ _ _ _ h => h)

theorem fe44Sub_callSpec : QbeCallSpec fe44Unit "fe44_sub_limbs" fe44Abi fe44Dom fe44SubPost :=
  fiatBinLimbs_callSpec_of_unit 3 fe44SubLimbsFn.body
    (by simp [fe44Unit, fe44NativeMod, fe44SubLimbsFn]) (fun _ _ _ _ h => h)

theorem fe44Carry_callSpec :
    QbeCallSpec fe44Unit "fe44_carry_limbs" fe44UnaryAbi fe44UnaryDom fe44CarryPost :=
  fiatUnaryLimbs_callSpec_of_unit 3 (by decide) fe44CarryLimbsFn.body
    (by simp [fe44Unit, fe44NativeMod, fe44CarryLimbsFn]) (fun _ _ _ _ h => h)

end

@[expose] public section

def fe44MulProc : NativeProc :=
  ⟨fe44Unit, "fe44_mul_limbs", fe44Abi, fe44Dom, fe44MulPost, fe44Mul_callSpec⟩
def fe44SqrProc : NativeProc :=
  ⟨fe44Unit, "fe44_sqr_limbs", fe44UnaryAbi, fe44UnaryDom, fe44SqrPost, fe44Sqr_callSpec⟩
def fe44AddProc : NativeProc :=
  ⟨fe44Unit, "fe44_add_limbs", fe44Abi, fe44Dom, fe44AddPost, fe44Add_callSpec⟩
def fe44SubProc : NativeProc :=
  ⟨fe44Unit, "fe44_sub_limbs", fe44Abi, fe44Dom, fe44SubPost, fe44Sub_callSpec⟩
def fe44CarryProc : NativeProc :=
  ⟨fe44Unit, "fe44_carry_limbs", fe44UnaryAbi, fe44UnaryDom, fe44CarryPost, fe44Carry_callSpec⟩

/-! ## 4. Dual-Architecture (`x86-64` & `AArch64`) `Realization byteSem` Certificate Bundle -/

/-- Dual-architecture host-free `byteSem` certificate bundle for `fe44Unit`, extending
`Kit.DualArchCert`. -/
structure DualArchFe44Cert (x64Sem arm64Sem : NativeSem) extends
    DualArchCert x64Sem arm64Sem fe44Unit where
  hx64Mul   : "fe44_mul_limbs" ∈ x64Real.exports
  hx64Sqr   : "fe44_sqr_limbs" ∈ x64Real.exports
  hx64Add   : "fe44_add_limbs" ∈ x64Real.exports
  hx64Sub   : "fe44_sub_limbs" ∈ x64Real.exports
  hx64Carry : "fe44_carry_limbs" ∈ x64Real.exports
  harmMul   : "fe44_mul_limbs" ∈ arm64Real.exports
  harmSqr   : "fe44_sqr_limbs" ∈ arm64Real.exports
  harmAdd   : "fe44_add_limbs" ∈ arm64Real.exports
  harmSub   : "fe44_sub_limbs" ∈ arm64Real.exports
  harmCarry : "fe44_carry_limbs" ∈ arm64Real.exports

end

public section

theorem fe44Dom_sized24 (a b : Nat) :
    fe44Dom (sizedInputs #[SizedBytes.ofNat 24 a, SizedBytes.ofNat 24 b]) = true :=
  fiatBinDom_sized 24 24 (SizedBytes.ofNat 24 a) (SizedBytes.ofNat 24 b) rfl rfl (by decide)

theorem fe44UnaryDom_sized24 (a : Nat) :
    fe44UnaryDom (sizedInputs #[SizedBytes.ofNat 24 a]) = true :=
  fiatUnaryDom_sized 24 24 (SizedBytes.ofNat 24 a) rfl (by decide)

private theorem eq_of_fe44OfBVList_eq {xs ys : List (BitVec 64)}
    (hx : xs.length = 3) (hy : ys.length = 3)
    (heq : fe44OfBVList xs = fe44OfBVList ys) : xs = ys := by
  have ⟨h0, h1, h2⟩ := Fe44.mk.inj heq
  exact limbs3_eq_of_getD hx hy h0 h1 h2

namespace DualArchFe44Cert

theorem mul_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44Dom "fe44_mul_limbs" fe44Abi fe44MulPost ∧
    C.arm64Real.image.Spec arm64Sem fe44Dom "fe44_mul_limbs" fe44Abi fe44MulPost :=
  C.dual_spec C.hx64Mul C.harmMul fe44Mul_callSpec

theorem sqr_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44UnaryDom "fe44_sqr_limbs" fe44UnaryAbi fe44SqrPost ∧
    C.arm64Real.image.Spec arm64Sem fe44UnaryDom "fe44_sqr_limbs" fe44UnaryAbi fe44SqrPost :=
  C.dual_spec C.hx64Sqr C.harmSqr fe44Sqr_callSpec

theorem add_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44Dom "fe44_add_limbs" fe44Abi fe44AddPost ∧
    C.arm64Real.image.Spec arm64Sem fe44Dom "fe44_add_limbs" fe44Abi fe44AddPost :=
  C.dual_spec C.hx64Add C.harmAdd fe44Add_callSpec

theorem sub_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44Dom "fe44_sub_limbs" fe44Abi fe44SubPost ∧
    C.arm64Real.image.Spec arm64Sem fe44Dom "fe44_sub_limbs" fe44Abi fe44SubPost :=
  C.dual_spec C.hx64Sub C.harmSub fe44Sub_callSpec

theorem carry_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44UnaryDom "fe44_carry_limbs" fe44UnaryAbi fe44CarryPost ∧
    C.arm64Real.image.Spec arm64Sem fe44UnaryDom "fe44_carry_limbs" fe44UnaryAbi fe44CarryPost :=
  C.dual_spec C.hx64Carry C.harmCarry fe44Carry_callSpec

theorem mul_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe44Dom ins = true) (_ : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe44_mul_limbs" fe44Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe44_mul_limbs" fe44Abi ins obsA) :
    obsX = obsA :=
  (DualArchCert.fiatBin_cross_arch_eq 3 C.mul_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 hl1 hl2 => eq_of_fe44OfBVList_eq hl1 hl2 (h1.1.trans h2.1.symm))).1

theorem sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe44UnaryDom ins = true) (_ : 0 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe44_sqr_limbs" fe44UnaryAbi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe44_sqr_limbs" fe44UnaryAbi ins obsA) :
    obsX = obsA :=
  (DualArchCert.fiatUnary_cross_arch_eq 3 C.sqr_dual_spec hdom hrX hrA
    (fun _ _ _ _ h1 h2 hl1 hl2 => eq_of_fe44OfBVList_eq hl1 hl2 (h1.1.trans h2.1.symm))).1

end DualArchFe44Cert

end

end LeanQbe.T.Examples.FiatCrypto.Poly1305
