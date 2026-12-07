module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Spec
public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free Verified Native Unit & Dual-Arch Certificate Bundle for Poly1305 3×44 (`Fe44Native`)

Packages all five Poly1305 `3×44` (`44/43/43`, `p = 2^130 - 5`) kernels (`fe44_mul`, `fe44_sqr`,
`fe44_add`, `fe44_sub`, `fe44_carry`) and their five 24-byte C-ABI wrappers (`fe44_*_limbs`) into:
1. Closed arch-free `QbeUnit` (`fe44Unit`, `<= std3`, `0` Amd64/Arm64 imports) and five verified
   `NativeProc` entries (`fe44MulProc`, `fe44SqrProc`, `fe44AddProc`, `fe44SubProc`,
   `fe44CarryProc`), rebased onto `FiatCrypto.Kit.LimbNative` (`Exec.Abi`).
2. `DualArchFe44Cert`: arch-parametric dual-architecture (`x86-64` & `AArch64`) `Realization`
   certificate bundle extending `ArchClaimBundle.DualArchCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Poly1305

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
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
    fe44MulLimbsFn, fe44SqrLimbsFn, fe44AddLimbsFn, fe44SubLimbsFn, fe44CarryLimbsFn], [], []⟩

/-! ## 2. Byte-Buffer ABIs, Domains & Postconditions -/

def fe44Abi : NativeAbi := fiatBinAbi 24
def fe44UnaryAbi : NativeAbi := fiatUnaryAbi 24
def fe44Dom : NativeDom := fiatBinDom 24
def fe44UnaryDom : NativeDom := fiatUnaryDom 24

def fe44BinPost (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 24 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 0#64 → obs.outs[0]! = List.replicate 24 0) ∧
    ((_ : 1 < ins.size) →
      (obs.rc = 1#64 ↔
        ins[0].length = 24 ∧ ins[1].length = 24 ∧
        InPred (decodeLimbs64 3 ins[0]) ∧ InPred (decodeLimbs64 3 ins[1]))) ∧
    (obs.rc = 1#64 → (_ : 1 < ins.size) →
      ins[0].length = 24 ∧ ins[1].length = 24 ∧
      Rel (decodeLimbs64 3 ins[0]) (decodeLimbs64 3 ins[1]) (decodeLimbs64 3 obs.outs[0]!))

def fe44UnaryPost (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 24 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 0#64 → obs.outs[0]! = List.replicate 24 0) ∧
    ((_ : 0 < ins.size) →
      (obs.rc = 1#64 ↔ ins[0].length = 24 ∧ InPred (decodeLimbs64 3 ins[0]))) ∧
    (obs.rc = 1#64 → (_ : 0 < ins.size) →
      ins[0].length = 24 ∧ Rel (decodeLimbs64 3 ins[0]) (decodeLimbs64 3 obs.outs[0]!))

def fe44MulPost : NativePost := fe44BinPost Fe44LooseBV fe44MulRel
def fe44SqrPost : NativePost := fe44UnaryPost Fe44LooseBV fe44SqrRel
def fe44AddPost : NativePost := fe44BinPost Fe44TightBV fe44AddRel
def fe44SubPost : NativePost := fe44BinPost Fe44TightBV fe44SubRel
def fe44CarryPost : NativePost := fe44UnaryPost Fe44LooseBV fe44CarryRel

/-! ## 3. Wrapper Environment Specs & Native Contract Environment -/

def fe44BinLimbsEnvSpec (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 24 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 24 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 24 0) →
        (rc = 1#64 ↔
          in0.length = 24 ∧ in1.length = 24 ∧
          InPred (decodeLimbs64 3 in0) ∧ InPred (decodeLimbs64 3 in1)) →
        (rc = 1#64 → Rel (decodeLimbs64 3 in0) (decodeLimbs64 3 in1) (decodeLimbs64 3 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' →
        Q (rc, ()) m'

def fe44UnaryLimbsEnvSpec (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fun (out, pa, alen, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq ((List.replicate 24 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 24 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 24 0) →
        (rc = 1#64 ↔ in0.length = 24 ∧ InPred (decodeLimbs64 3 in0)) →
        (rc = 1#64 → Rel (decodeLimbs64 3 in0) (decodeLimbs64 3 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' →
        Q (rc, ()) m'

def fe44NativeEnv : Env
  | "fe44_mul",         [.bits 64, .bits 64, .bits 64], [] => fe44MulSpec
  | "fe44_sqr",         [.bits 64, .bits 64],           [] => fe44SqrSpec
  | "fe44_add",         [.bits 64, .bits 64, .bits 64], [] => fe44AddSpec
  | "fe44_sub",         [.bits 64, .bits 64, .bits 64], [] => fe44SubSpec
  | "fe44_carry",       [.bits 64, .bits 64],           [] => fe44CarrySpec
  | "fe44_mul_limbs",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe44BinLimbsEnvSpec Fe44LooseBV fe44MulRel
  | "fe44_sqr_limbs",   [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe44UnaryLimbsEnvSpec Fe44LooseBV fe44SqrRel
  | "fe44_add_limbs",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe44BinLimbsEnvSpec Fe44TightBV fe44AddRel
  | "fe44_sub_limbs",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe44BinLimbsEnvSpec Fe44TightBV fe44SubRel
  | "fe44_carry_limbs", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe44UnaryLimbsEnvSpec Fe44LooseBV fe44CarryRel
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 4. WP Proofs, `ModuleOk`, `QbeCallSpec`, & `NativeProc`s -/

public section

private theorem fe44LooseBounds_iff {xs : List (BitVec 64)} (hlen : xs.length = 3) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (fe44LooseHisBV[i]'(by simp [fe44LooseHisBV, fe44LooseHis]; omega)).toNat) ↔
      Fe44LooseBV xs := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  have h0 : (fe44LooseHisBV[0]'(by decide)).toNat = 0x300000000000 := by decide
  have h1 : (fe44LooseHisBV[1]'(by decide)).toNat = 0x180000000000 := by decide
  have h2 : (fe44LooseHisBV[2]'(by decide)).toNat = 0x180000000000 := by decide
  refine ⟨fun hall => ⟨by simpa [fe44OfBVList, h0] using hall 0 (by simp),
    by simpa [fe44OfBVList, h1] using hall 1 (by simp),
    by simpa [fe44OfBVList, h2] using hall 2 (by simp)⟩, ?_⟩
  rintro ⟨a0, a1, a2⟩ i hi
  match i, hi with
  | 0, _ => simpa [fe44OfBVList, h0] using a0
  | 1, _ => simpa [fe44OfBVList, h1] using a1
  | 2, _ => simpa [fe44OfBVList, h2] using a2

private theorem fe44TightBounds_iff {xs : List (BitVec 64)} (hlen : xs.length = 3) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (fe44TightHisBV[i]'(by simp [fe44TightHisBV, fe44TightHis]; omega)).toNat) ↔
      Fe44TightBV xs := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  have h0 : (fe44TightHisBV[0]'(by decide)).toNat = 0x100000000000 := by decide
  have h1 : (fe44TightHisBV[1]'(by decide)).toNat = 0x80000000000 := by decide
  have h2 : (fe44TightHisBV[2]'(by decide)).toNat = 0x80000000000 := by decide
  refine ⟨fun hall => ⟨by simpa [fe44OfBVList, h0] using hall 0 (by simp),
    by simpa [fe44OfBVList, h1] using hall 1 (by simp),
    by simpa [fe44OfBVList, h2] using hall 2 (by simp)⟩, ?_⟩
  rintro ⟨a0, a1, a2⟩ i hi
  match i, hi with
  | 0, _ => simpa [fe44OfBVList, h0] using a0
  | 1, _ => simpa [fe44OfBVList, h1] using a1
  | 2, _ => simpa [fe44OfBVList, h2] using a2

private theorem fe44MulLimbs_wf : Fn.Wf fe44MulLimbsFn := by t_wf_reify
private theorem fe44SqrLimbs_wf : Fn.Wf fe44SqrLimbsFn := by t_wf_reify
private theorem fe44AddLimbs_wf : Fn.Wf fe44AddLimbsFn := by t_wf_reify
private theorem fe44SubLimbs_wf : Fn.Wf fe44SubLimbsFn := by t_wf_reify
private theorem fe44CarryLimbs_wf : Fn.Wf fe44CarryLimbsFn := by t_wf_reify
private theorem fe44NativeMod_acyclic : fe44NativeMod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for all 10 functions of `fe44NativeMod` (`<= std3`). -/
theorem fe44NativeMod_ok : ModuleOk fe44NativeEnv fe44NativeMod :=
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
      · rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩
        obtain ⟨_, _, _, hle0, hle1, hm, halen, hblen, hQ⟩ := hc
        exact fiatBinBoundsLimbs_wp fe44NativeEnv 3 (by decide) "fe44_mul" fe44LooseHisBV rfl
          Fe44LooseBV (fun _ => fe44LooseBounds_iff) fe44MulRel (fun _ _ _ _ h => Or.inl h)
          hle0 hle1 hm halen hblen hQ
      · rcases xs with ⟨_, _, _, ⟨⟩⟩
        obtain ⟨_, _, hle0, hm, halen, hQ⟩ := hc
        exact fiatUnaryBoundsLimbs_wp fe44NativeEnv 3 (by decide) "fe44_sqr" fe44LooseHisBV rfl
          Fe44LooseBV (fun _ => fe44LooseBounds_iff) fe44SqrRel (fun _ _ _ _ h => Or.inl h)
          hle0 hm halen hQ
      · rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩
        obtain ⟨_, _, _, hle0, hle1, hm, halen, hblen, hQ⟩ := hc
        exact fiatBinBoundsLimbs_wp fe44NativeEnv 3 (by decide) "fe44_add" fe44TightHisBV rfl
          Fe44TightBV (fun _ => fe44TightBounds_iff) fe44AddRel (fun _ _ _ _ h => Or.inl h)
          hle0 hle1 hm halen hblen hQ
      · rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩
        obtain ⟨_, _, _, hle0, hle1, hm, halen, hblen, hQ⟩ := hc
        exact fiatBinBoundsLimbs_wp fe44NativeEnv 3 (by decide) "fe44_sub" fe44TightHisBV rfl
          Fe44TightBV (fun _ => fe44TightBounds_iff) fe44SubRel (fun _ _ _ _ h => Or.inl h)
          hle0 hle1 hm halen hblen hQ
      · rcases xs with ⟨_, _, _, ⟨⟩⟩
        obtain ⟨_, _, hle0, hm, halen, hQ⟩ := hc
        exact fiatUnaryBoundsLimbs_wp fe44NativeEnv 3 (by decide) "fe44_carry" fe44LooseHisBV rfl
          Fe44LooseBV (fun _ => fe44LooseBounds_iff) fe44CarryRel (fun _ _ _ _ h => Or.inl h)
          hle0 hm halen hQ)

end

/-- Closed arch-free QBE unit containing all 5 Poly1305 3×44 kernels and wrappers. -/
@[expose] public def fe44Unit : QbeUnit :=
  ⟨fe44NativeMod, fe44NativeEnv, fe44NativeMod_ok⟩

public section

private theorem fe44Bin_callSpec (callee innerCallee : Sym) (his : List (BitVec 64))
    (hhisLen : his.length = 3) (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 3),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hmem : (⟨callee, [i64, i64, i64, i64, i64], [i64], fe44BinLimbsBody innerCallee his⟩ : Fn) ∈
      fe44Unit.mod.fns)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 3 (fun as bs => InPred as ∧ InPred bs) Rel args m Q X →
      fe44NativeEnv innerCallee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec fe44Unit callee fe44Abi fe44Dom (fe44BinPost InPred Rel) :=
  fiatBinCallSpec hmem fun _ _ _ _ R _ hle0 hle1 hm =>
    fiatBinBoundsLimbs_wp fe44NativeEnv 3 (by decide) innerCallee his hhisLen InPred hPred Rel
      hCallee hle0 hle1 hm rfl rfl fun _ outBs _ hlen h01 hzero hiff hrel hmOut =>
        ⟨outBs, hlen, hmOut, rfl, hlen, h01, hzero, fun _ => hiff, fun hrc _ =>
          ⟨(hiff.mp hrc).1, (hiff.mp hrc).2.1, hrel hrc⟩⟩

private theorem fe44Unary_callSpec (callee innerCallee : Sym) (his : List (BitVec 64))
    (hhisLen : his.length = 3) (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 3),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hmem : (⟨callee, [i64, i64, i64], [i64], fe44UnaryLimbsBody innerCallee his⟩ : Fn) ∈
      fe44Unit.mod.fns)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 3 InPred Rel args m Q X →
      fe44NativeEnv innerCallee [i64, i64] [] args m Q X) :
    QbeCallSpec fe44Unit callee fe44UnaryAbi fe44UnaryDom (fe44UnaryPost InPred Rel) :=
  fiatUnaryCallSpec (by decide) hmem fun _ _ _ R _ hle0 hm =>
    fiatUnaryBoundsLimbs_wp fe44NativeEnv 3 (by decide) innerCallee his hhisLen InPred hPred Rel
      hCallee hle0 hm rfl fun _ outBs _ hlen h01 hzero hiff hrel hmOut =>
        ⟨outBs, hlen, hmOut, rfl, hlen, h01, hzero, fun _ => hiff,
          fun hrc _ => ⟨(hiff.mp hrc).1, hrel hrc⟩⟩

theorem fe44Mul_callSpec : QbeCallSpec fe44Unit "fe44_mul_limbs" fe44Abi fe44Dom fe44MulPost :=
  fe44Bin_callSpec "fe44_mul_limbs" "fe44_mul" fe44LooseHisBV rfl Fe44LooseBV
    (fun _ => fe44LooseBounds_iff) fe44MulRel (by simp [fe44Unit, fe44NativeMod, fe44MulLimbsFn])
    (fun _ _ _ _ h => Or.inl h)

theorem fe44Sqr_callSpec :
    QbeCallSpec fe44Unit "fe44_sqr_limbs" fe44UnaryAbi fe44UnaryDom fe44SqrPost :=
  fe44Unary_callSpec "fe44_sqr_limbs" "fe44_sqr" fe44LooseHisBV rfl Fe44LooseBV
    (fun _ => fe44LooseBounds_iff) fe44SqrRel (by simp [fe44Unit, fe44NativeMod, fe44SqrLimbsFn])
    (fun _ _ _ _ h => Or.inl h)

theorem fe44Add_callSpec : QbeCallSpec fe44Unit "fe44_add_limbs" fe44Abi fe44Dom fe44AddPost :=
  fe44Bin_callSpec "fe44_add_limbs" "fe44_add" fe44TightHisBV rfl Fe44TightBV
    (fun _ => fe44TightBounds_iff) fe44AddRel (by simp [fe44Unit, fe44NativeMod, fe44AddLimbsFn])
    (fun _ _ _ _ h => Or.inl h)

theorem fe44Sub_callSpec : QbeCallSpec fe44Unit "fe44_sub_limbs" fe44Abi fe44Dom fe44SubPost :=
  fe44Bin_callSpec "fe44_sub_limbs" "fe44_sub" fe44TightHisBV rfl Fe44TightBV
    (fun _ => fe44TightBounds_iff) fe44SubRel (by simp [fe44Unit, fe44NativeMod, fe44SubLimbsFn])
    (fun _ _ _ _ h => Or.inl h)

theorem fe44Carry_callSpec :
    QbeCallSpec fe44Unit "fe44_carry_limbs" fe44UnaryAbi fe44UnaryDom fe44CarryPost :=
  fe44Unary_callSpec "fe44_carry_limbs" "fe44_carry" fe44LooseHisBV rfl Fe44LooseBV
    (fun _ => fe44LooseBounds_iff) fe44CarryRel
    (by simp [fe44Unit, fe44NativeMod, fe44CarryLimbsFn]) (fun _ _ _ _ h => Or.inl h)

end

@[expose] public section

def fe44MulProc : NativeProc where
  unit := fe44Unit; fn := "fe44_mul_limbs"; abi := fe44Abi; dom := fe44Dom
  post := fe44MulPost; spec := fe44Mul_callSpec

def fe44SqrProc : NativeProc where
  unit := fe44Unit; fn := "fe44_sqr_limbs"; abi := fe44UnaryAbi; dom := fe44UnaryDom
  post := fe44SqrPost; spec := fe44Sqr_callSpec

def fe44AddProc : NativeProc where
  unit := fe44Unit; fn := "fe44_add_limbs"; abi := fe44Abi; dom := fe44Dom
  post := fe44AddPost; spec := fe44Add_callSpec

def fe44SubProc : NativeProc where
  unit := fe44Unit; fn := "fe44_sub_limbs"; abi := fe44Abi; dom := fe44Dom
  post := fe44SubPost; spec := fe44Sub_callSpec

def fe44CarryProc : NativeProc where
  unit := fe44Unit; fn := "fe44_carry_limbs"; abi := fe44UnaryAbi; dom := fe44UnaryDom
  post := fe44CarryPost; spec := fe44Carry_callSpec

/-! ## 5. Dual-Architecture (`x86-64` & `AArch64`) `Realization byteSem` Certificate Bundle -/

/-- Dual-architecture host-free `byteSem` certificate bundle for `fe44Unit`, extending
`ArchClaimBundle.DualArchCert`. -/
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
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hx
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hy
  simp only [fe44OfBVList, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Fe44.mk.injEq] at heq
  rcases heq with ⟨h0, h1, h2⟩
  simp [BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1, BitVec.eq_of_toNat_eq h2]

private theorem fe44_bytes_eq_of_fe44_eq {b1 b2 : List UInt8}
    (h1 : b1.length = 24) (h2 : b2.length = 24)
    (heq : fe44OfBVList (decodeLimbs64 3 b1) = fe44OfBVList (decodeLimbs64 3 b2)) :
    b1 = b2 := by
  have hlist := eq_of_fe44OfBVList_eq (decodeLimbs64_length 3 b1) (decodeLimbs64_length 3 b2) heq
  rw [← bytes64_decodeLimbs64 3 b1 h1, ← bytes64_decodeLimbs64 3 b2 h2, hlist]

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
    {ins : Array (List UInt8)} (hdom : fe44Dom ins = true) (hsz : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe44_mul_limbs" fe44Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe44_mul_limbs" fe44Abi ins obsA) :
    obsX = obsA :=
  let hpX := CodeImage.post_of_returns C.mul_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns C.mul_dual_spec.2 hdom hrA
  DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hsz) (hpA.2.2.2.2.1 hsz) fun hx ha =>
      fe44_bytes_eq_of_fe44_eq hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hsz).2.2.1.trans (hpA.2.2.2.2.2 ha hsz).2.2.1.symm)

theorem sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe44UnaryDom ins = true) (hsz : 0 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe44_sqr_limbs" fe44UnaryAbi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe44_sqr_limbs" fe44UnaryAbi ins obsA) :
    obsX = obsA :=
  let hpX := CodeImage.post_of_returns C.sqr_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns C.sqr_dual_spec.2 hdom hrA
  DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hsz) (hpA.2.2.2.2.1 hsz) fun hx ha =>
      fe44_bytes_eq_of_fe44_eq hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hsz).2.1.trans (hpA.2.2.2.2.2 ha hsz).2.1.symm)

end DualArchFe44Cert

end

end LeanQbe.T.Examples.FiatCrypto.Poly1305
