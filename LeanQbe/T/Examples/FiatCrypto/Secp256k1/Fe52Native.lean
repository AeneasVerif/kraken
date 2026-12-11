module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Spec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free Verified Native Unit & Dual-Arch Certificate Bundle for Secp256k1 5×52 (`Fe52Native`)

Packages all five Secp256k1 `5×52` Dettman kernels (`fe52_mul`, `fe52_sqr`, `fe52_add`,
`fe52_sub`, `fe52_carry`) and their five 40-byte C-ABI wrappers (`fe52_*_limbs`) into `fe52Unit`,
five `NativeProc` entries, and `DualArchFe52Cert` via `FiatCrypto.Kit.LimbNative`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Secp256k1

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Byte-Buffer Wrapper Kernels (`fe52_*_limbs`, 40-Byte Buffers) -/

@[expose] public section

/-- Helper calling a 3-pointer void kernel `(out, pa, pb)`. -/
def fe52CallVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  fiatCallVoid3K callee a b c k

/-- Helper calling a 2-pointer void kernel `(out, pa)`. -/
def fe52CallVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  fiatCallVoid2K callee a b k

/-- Generic binary 5-limb byte-buffer wrapper checking `alen = 40`, `blen = 40`, and
per-limb input upper bounds `his`, then calling `callee(out, pa, pb)`. -/
def fe52BinLimbsBody (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fiatBinBoundsLimbsBody 5 callee his

/-- Generic unary 5-limb byte-buffer wrapper checking `alen = 40` and per-limb input
upper bounds `his`, then calling `callee(out, pa)`. -/
def fe52UnaryLimbsBody (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64] [i64] :=
  fiatUnaryBoundsLimbsBody 5 callee his

def fe52LooseHisBV : List (BitVec 64) := fe52LooseHis.map (BitVec.ofNat 64)
def fe52TightHisBV : List (BitVec 64) := fe52TightHis.map (BitVec.ofNat 64)

def fe52MulLimbsFn : Fn :=
  ⟨"fe52_mul_limbs", [i64, i64, i64, i64, i64], [i64],
    fe52BinLimbsBody "fe52_mul" fe52LooseHisBV⟩

def fe52SqrLimbsFn : Fn :=
  ⟨"fe52_sqr_limbs", [i64, i64, i64], [i64],
    fe52UnaryLimbsBody "fe52_sqr" fe52LooseHisBV⟩

def fe52AddLimbsFn : Fn :=
  ⟨"fe52_add_limbs", [i64, i64, i64, i64, i64], [i64],
    fe52BinLimbsBody "fe52_add" fe52TightHisBV⟩

def fe52SubLimbsFn : Fn :=
  ⟨"fe52_sub_limbs", [i64, i64, i64, i64, i64], [i64],
    fe52BinLimbsBody "fe52_sub" fe52TightHisBV⟩

def fe52CarryLimbsFn : Fn :=
  ⟨"fe52_carry_limbs", [i64, i64, i64], [i64],
    fe52UnaryLimbsBody "fe52_carry" fe52LooseHisBV⟩

/-- Complete 10-function QBE module (5 core 5×52 Dettman kernels + 5 `*_limbs` C-ABI entries). -/
def fe52NativeMod : Module :=
  ⟨[fe52MulFn, fe52SqrFn, fe52AddFn, fe52SubFn, fe52CarryFn,
    fe52MulLimbsFn, fe52SqrLimbsFn, fe52AddLimbsFn, fe52SubLimbsFn, fe52CarryLimbsFn], [], [], []⟩

/-! ## 2. Byte-Buffer ABIs, Domains, Postconditions & Environment Specs -/

def fe52Abi : NativeAbi := fiatBinAbi 40
def fe52UnaryAbi : NativeAbi := fiatUnaryAbi 40
def fe52Dom : NativeDom := fiatBinDom 40
def fe52UnaryDom : NativeDom := fiatUnaryDom 40

def fe52BinPost (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fiatBinPost 5 InPred Rel

def fe52UnaryPost (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fiatUnaryPost 5 InPred Rel

def fe52MulPost : NativePost := fe52BinPost Fe52LooseBV fe52MulRel
def fe52SqrPost : NativePost := fe52UnaryPost Fe52LooseBV fe52SqrRel
def fe52AddPost : NativePost := fe52BinPost Fe52TightBV fe52AddRel
def fe52SubPost : NativePost := fe52BinPost Fe52TightBV fe52SubRel
def fe52CarryPost : NativePost := fe52UnaryPost Fe52LooseBV fe52CarryRel

def fe52BinLimbsEnvSpec (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLimbsEnvSpec 5 InPred Rel

def fe52UnaryLimbsEnvSpec (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fiatUnaryLimbsEnvSpec 5 InPred Rel

def fe52NativeEnv : Env :=
  fiatNativeEnv
    [("fe52_mul", fe52MulSpec), ("fe52_add", fe52AddSpec), ("fe52_sub", fe52SubSpec)]
    [("fe52_sqr", fe52SqrSpec), ("fe52_carry", fe52CarrySpec)]
    [("fe52_mul_limbs", fe52BinLimbsEnvSpec Fe52LooseBV fe52MulRel),
     ("fe52_add_limbs", fe52BinLimbsEnvSpec Fe52TightBV fe52AddRel),
     ("fe52_sub_limbs", fe52BinLimbsEnvSpec Fe52TightBV fe52SubRel)]
    [("fe52_sqr_limbs", fe52UnaryLimbsEnvSpec Fe52LooseBV fe52SqrRel),
     ("fe52_carry_limbs", fe52UnaryLimbsEnvSpec Fe52LooseBV fe52CarryRel)]

end

/-! ## 3. `ModuleOk`, `QbeUnit`, `QbeCallSpec`, & `NativeProc`s -/

private theorem fe52LooseBounds_iff {xs : List (BitVec 64)} (hlen : xs.length = 5) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (fe52LooseHisBV[i]'(by simp [fe52LooseHisBV, fe52LooseHis]; omega)).toNat) ↔
      Fe52LooseBV xs :=
  limbsBounds5_iff hlen (by decide)

private theorem fe52TightBounds_iff {xs : List (BitVec 64)} (hlen : xs.length = 5) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (fe52TightHisBV[i]'(by simp [fe52TightHisBV, fe52TightHis]; omega)).toNat) ↔
      Fe52TightBV xs :=
  limbsBounds5_iff hlen (by decide)

private theorem fe52MulLimbs_wf : Fn.Wf fe52MulLimbsFn := by t_wf_reify
private theorem fe52SqrLimbs_wf : Fn.Wf fe52SqrLimbsFn := by t_wf_reify
private theorem fe52AddLimbs_wf : Fn.Wf fe52AddLimbsFn := by t_wf_reify
private theorem fe52SubLimbs_wf : Fn.Wf fe52SubLimbsFn := by t_wf_reify
private theorem fe52CarryLimbs_wf : Fn.Wf fe52CarryLimbsFn := by t_wf_reify
private theorem fe52NativeMod_acyclic : fe52NativeMod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for all 10 functions of `fe52NativeMod` (`<= std3`). -/
public theorem fe52NativeMod_ok : ModuleOk fe52NativeEnv fe52NativeMod :=
  Module.moduleOk_of_checkAcyclic fe52NativeMod_acyclic
    (fun _ h => by
      simp only [fe52NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fe52Mul_wf
      · exact fe52Sqr_wf
      · exact fe52Add_wf
      · exact fe52Sub_wf
      · exact fe52Carry_wf
      · exact fe52MulLimbs_wf
      · exact fe52SqrLimbs_wf
      · exact fe52AddLimbs_wf
      · exact fe52SubLimbs_wf
      · exact fe52CarryLimbs_wf)
    (fun _ h xs m Q X hc => by
      simp only [fe52NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fe52_mul_correct fe52NativeEnv xs m Q X hc
      · exact fe52_sqr_correct fe52NativeEnv xs m Q X hc
      · exact fe52_add_correct fe52NativeEnv xs m Q X hc
      · exact fe52_sub_correct fe52NativeEnv xs m Q X hc
      · exact fe52_carry_correct fe52NativeEnv xs m Q X hc
      · exact fiatBinBoundsLimbs_envWp fe52NativeEnv 5 (by decide) "fe52_mul" fe52LooseHisBV rfl
          Fe52LooseBV (fun _ => fe52LooseBounds_iff) fe52MulRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatUnaryBoundsLimbs_envWp fe52NativeEnv 5 (by decide) "fe52_sqr" fe52LooseHisBV rfl
          Fe52LooseBV (fun _ => fe52LooseBounds_iff) fe52SqrRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatBinBoundsLimbs_envWp fe52NativeEnv 5 (by decide) "fe52_add" fe52TightHisBV rfl
          Fe52TightBV (fun _ => fe52TightBounds_iff) fe52AddRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatBinBoundsLimbs_envWp fe52NativeEnv 5 (by decide) "fe52_sub" fe52TightHisBV rfl
          Fe52TightBV (fun _ => fe52TightBounds_iff) fe52SubRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatUnaryBoundsLimbs_envWp fe52NativeEnv 5 (by decide) "fe52_carry" fe52LooseHisBV rfl
          Fe52LooseBV (fun _ => fe52LooseBounds_iff) fe52CarryRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc)

/-- Closed arch-free QBE unit containing all 5 Secp256k1 5×52 kernels and wrappers. -/
@[expose] public def fe52Unit : QbeUnit :=
  ⟨fe52NativeMod, fe52NativeEnv, fe52NativeMod_ok⟩

public section

theorem fe52Mul_callSpec : QbeCallSpec fe52Unit "fe52_mul_limbs" fe52Abi fe52Dom fe52MulPost :=
  fiatBinLimbs_callSpec_of_unit 5 fe52MulLimbsFn.body
    (by simp [fe52Unit, fe52NativeMod, fe52MulLimbsFn]) (fun _ _ _ _ h => h)

theorem fe52Sqr_callSpec :
    QbeCallSpec fe52Unit "fe52_sqr_limbs" fe52UnaryAbi fe52UnaryDom fe52SqrPost :=
  fiatUnaryLimbs_callSpec_of_unit 5 (by decide) fe52SqrLimbsFn.body
    (by simp [fe52Unit, fe52NativeMod, fe52SqrLimbsFn]) (fun _ _ _ _ h => h)

theorem fe52Add_callSpec : QbeCallSpec fe52Unit "fe52_add_limbs" fe52Abi fe52Dom fe52AddPost :=
  fiatBinLimbs_callSpec_of_unit 5 fe52AddLimbsFn.body
    (by simp [fe52Unit, fe52NativeMod, fe52AddLimbsFn]) (fun _ _ _ _ h => h)

theorem fe52Sub_callSpec : QbeCallSpec fe52Unit "fe52_sub_limbs" fe52Abi fe52Dom fe52SubPost :=
  fiatBinLimbs_callSpec_of_unit 5 fe52SubLimbsFn.body
    (by simp [fe52Unit, fe52NativeMod, fe52SubLimbsFn]) (fun _ _ _ _ h => h)

theorem fe52Carry_callSpec :
    QbeCallSpec fe52Unit "fe52_carry_limbs" fe52UnaryAbi fe52UnaryDom fe52CarryPost :=
  fiatUnaryLimbs_callSpec_of_unit 5 (by decide) fe52CarryLimbsFn.body
    (by simp [fe52Unit, fe52NativeMod, fe52CarryLimbsFn]) (fun _ _ _ _ h => h)

end

@[expose] public section

def fe52MulProc : NativeProc :=
  ⟨fe52Unit, "fe52_mul_limbs", fe52Abi, fe52Dom, fe52MulPost, fe52Mul_callSpec⟩
def fe52SqrProc : NativeProc :=
  ⟨fe52Unit, "fe52_sqr_limbs", fe52UnaryAbi, fe52UnaryDom, fe52SqrPost, fe52Sqr_callSpec⟩
def fe52AddProc : NativeProc :=
  ⟨fe52Unit, "fe52_add_limbs", fe52Abi, fe52Dom, fe52AddPost, fe52Add_callSpec⟩
def fe52SubProc : NativeProc :=
  ⟨fe52Unit, "fe52_sub_limbs", fe52Abi, fe52Dom, fe52SubPost, fe52Sub_callSpec⟩
def fe52CarryProc : NativeProc :=
  ⟨fe52Unit, "fe52_carry_limbs", fe52UnaryAbi, fe52UnaryDom, fe52CarryPost, fe52Carry_callSpec⟩

/-! ## 4. Dual-Architecture (`x86-64` & `AArch64`) `Realization byteSem` Certificate Bundle -/

/-- Dual-architecture host-free `byteSem` certificate bundle for `fe52Unit`, extending
`Kit.DualArchCert`. -/
structure DualArchFe52Cert (x64Sem arm64Sem : NativeSem) extends
    DualArchCert x64Sem arm64Sem fe52Unit where
  hx64Mul   : "fe52_mul_limbs" ∈ x64Real.exports
  hx64Sqr   : "fe52_sqr_limbs" ∈ x64Real.exports
  hx64Add   : "fe52_add_limbs" ∈ x64Real.exports
  hx64Sub   : "fe52_sub_limbs" ∈ x64Real.exports
  hx64Carry : "fe52_carry_limbs" ∈ x64Real.exports
  harmMul   : "fe52_mul_limbs" ∈ arm64Real.exports
  harmSqr   : "fe52_sqr_limbs" ∈ arm64Real.exports
  harmAdd   : "fe52_add_limbs" ∈ arm64Real.exports
  harmSub   : "fe52_sub_limbs" ∈ arm64Real.exports
  harmCarry : "fe52_carry_limbs" ∈ arm64Real.exports

end

public section

theorem fe52Dom_sized40 (a b : Nat) :
    fe52Dom (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) = true :=
  fiatBinDom_sized 40 40 (SizedBytes.ofNat 40 a) (SizedBytes.ofNat 40 b) rfl rfl (by decide)

theorem fe52UnaryDom_sized40 (a : Nat) :
    fe52UnaryDom (sizedInputs #[SizedBytes.ofNat 40 a]) = true :=
  fiatUnaryDom_sized 40 40 (SizedBytes.ofNat 40 a) rfl (by decide)

private theorem eq_of_fe52OfBVList_eq {xs ys : List (BitVec 64)}
    (hx : xs.length = 5) (hy : ys.length = 5)
    (heq : fe52OfBVList xs = fe52OfBVList ys) : xs = ys := by
  have ⟨h0, h1, h2, h3, h4⟩ := Fe52.mk.inj heq
  exact limbs5_eq_of_getD hx hy h0 h1 h2 h3 h4

namespace DualArchFe52Cert

theorem mul_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52Dom "fe52_mul_limbs" fe52Abi fe52MulPost ∧
    C.arm64Real.image.Spec arm64Sem fe52Dom "fe52_mul_limbs" fe52Abi fe52MulPost :=
  C.dual_spec C.hx64Mul C.harmMul fe52Mul_callSpec

theorem sqr_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52UnaryDom "fe52_sqr_limbs" fe52UnaryAbi fe52SqrPost ∧
    C.arm64Real.image.Spec arm64Sem fe52UnaryDom "fe52_sqr_limbs" fe52UnaryAbi fe52SqrPost :=
  C.dual_spec C.hx64Sqr C.harmSqr fe52Sqr_callSpec

theorem add_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52Dom "fe52_add_limbs" fe52Abi fe52AddPost ∧
    C.arm64Real.image.Spec arm64Sem fe52Dom "fe52_add_limbs" fe52Abi fe52AddPost :=
  C.dual_spec C.hx64Add C.harmAdd fe52Add_callSpec

theorem sub_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52Dom "fe52_sub_limbs" fe52Abi fe52SubPost ∧
    C.arm64Real.image.Spec arm64Sem fe52Dom "fe52_sub_limbs" fe52Abi fe52SubPost :=
  C.dual_spec C.hx64Sub C.harmSub fe52Sub_callSpec

theorem carry_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52UnaryDom "fe52_carry_limbs" fe52UnaryAbi fe52CarryPost ∧
    C.arm64Real.image.Spec arm64Sem fe52UnaryDom "fe52_carry_limbs" fe52UnaryAbi fe52CarryPost :=
  C.dual_spec C.hx64Carry C.harmCarry fe52Carry_callSpec

theorem mul_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe52Dom ins = true) (_ : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe52_mul_limbs" fe52Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe52_mul_limbs" fe52Abi ins obsA) :
    obsX = obsA :=
  (DualArchCert.fiatBin_cross_arch_eq 5 C.mul_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 hl1 hl2 => eq_of_fe52OfBVList_eq hl1 hl2 (h1.1.trans h2.1.symm))).1

theorem sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe52UnaryDom ins = true) (_ : 0 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe52_sqr_limbs" fe52UnaryAbi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe52_sqr_limbs" fe52UnaryAbi ins obsA) :
    obsX = obsA :=
  (DualArchCert.fiatUnary_cross_arch_eq 5 C.sqr_dual_spec hdom hrX hrA
    (fun _ _ _ _ h1 h2 hl1 hl2 => eq_of_fe52OfBVList_eq hl1 hl2 (h1.1.trans h2.1.symm))).1

end DualArchFe52Cert

end

end LeanQbe.T.Examples.FiatCrypto.Secp256k1
