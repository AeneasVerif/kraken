module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Spec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free Verified Native Unit & Dual-Arch Certificate Bundle for Secp256k1 5×52 (`Fe52Native`)

Packages all five Secp256k1 `5×52` Dettman kernels (`fe52_mul`, `fe52_sqr`, `fe52_add`,
`fe52_sub`, `fe52_carry`) and their five 40-byte C-ABI wrappers (`fe52_*_limbs`) into:
1. Closed arch-free `QbeUnit` (`fe52Unit`, `<= std3`, `0` Amd64/Arm64 imports) and five verified
   `NativeProc` entries (`fe52MulProc`, `fe52SqrProc`, `fe52AddProc`, `fe52SubProc`,
   `fe52CarryProc`), rebased onto `FiatCrypto.Kit.LimbNative` (`Exec.Abi`).
2. `DualArchFe52Cert`: arch-parametric dual-architecture (`x86-64` & `AArch64`) `Realization`
   certificate bundle extending `ArchClaimBundle.DualArchCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Secp256k1

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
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
    fe52MulLimbsFn, fe52SqrLimbsFn, fe52AddLimbsFn, fe52SubLimbsFn, fe52CarryLimbsFn], [], []⟩

/-! ## 2. Byte-Buffer ABIs, Domains & Postconditions -/

def fe52Abi : NativeAbi := fiatBinAbi 40
def fe52UnaryAbi : NativeAbi := fiatUnaryAbi 40
def fe52Dom : NativeDom := fiatBinDom 40
def fe52UnaryDom : NativeDom := fiatUnaryDom 40

def fe52BinPost (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 40 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 0#64 → obs.outs[0]! = List.replicate 40 0) ∧
    ((_ : 1 < ins.size) →
      (obs.rc = 1#64 ↔
        ins[0].length = 40 ∧ ins[1].length = 40 ∧
        InPred (decodeLimbs64 5 ins[0]) ∧ InPred (decodeLimbs64 5 ins[1]))) ∧
    (obs.rc = 1#64 → (_ : 1 < ins.size) →
      ins[0].length = 40 ∧ ins[1].length = 40 ∧
      Rel (decodeLimbs64 5 ins[0]) (decodeLimbs64 5 ins[1]) (decodeLimbs64 5 obs.outs[0]!))

def fe52UnaryPost (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 40 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 0#64 → obs.outs[0]! = List.replicate 40 0) ∧
    ((_ : 0 < ins.size) →
      (obs.rc = 1#64 ↔ ins[0].length = 40 ∧ InPred (decodeLimbs64 5 ins[0]))) ∧
    (obs.rc = 1#64 → (_ : 0 < ins.size) →
      ins[0].length = 40 ∧ Rel (decodeLimbs64 5 ins[0]) (decodeLimbs64 5 obs.outs[0]!))

def fe52MulPost : NativePost := fe52BinPost Fe52LooseBV fe52MulRel
def fe52SqrPost : NativePost := fe52UnaryPost Fe52LooseBV fe52SqrRel
def fe52AddPost : NativePost := fe52BinPost Fe52TightBV fe52AddRel
def fe52SubPost : NativePost := fe52BinPost Fe52TightBV fe52SubRel
def fe52CarryPost : NativePost := fe52UnaryPost Fe52LooseBV fe52CarryRel

/-! ## 3. Wrapper Environment Specs & Native Contract Environment -/

def fe52BinLimbsEnvSpec (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 40 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 40 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 40 0) →
        (rc = 1#64 ↔
          in0.length = 40 ∧ in1.length = 40 ∧
          InPred (decodeLimbs64 5 in0) ∧ InPred (decodeLimbs64 5 in1)) →
        (rc = 1#64 → Rel (decodeLimbs64 5 in0) (decodeLimbs64 5 in1) (decodeLimbs64 5 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' →
        Q (rc, ()) m'

def fe52UnaryLimbsEnvSpec (InPred : List (BitVec 64) → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fun (out, pa, alen, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq ((List.replicate 40 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 40 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 40 0) →
        (rc = 1#64 ↔ in0.length = 40 ∧ InPred (decodeLimbs64 5 in0)) →
        (rc = 1#64 → Rel (decodeLimbs64 5 in0) (decodeLimbs64 5 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' →
        Q (rc, ()) m'

def fe52NativeEnv : Env
  | "fe52_mul",         [.bits 64, .bits 64, .bits 64], [] => fe52MulSpec
  | "fe52_sqr",         [.bits 64, .bits 64],           [] => fe52SqrSpec
  | "fe52_add",         [.bits 64, .bits 64, .bits 64], [] => fe52AddSpec
  | "fe52_sub",         [.bits 64, .bits 64, .bits 64], [] => fe52SubSpec
  | "fe52_carry",       [.bits 64, .bits 64],           [] => fe52CarrySpec
  | "fe52_mul_limbs",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe52BinLimbsEnvSpec Fe52LooseBV fe52MulRel
  | "fe52_sqr_limbs",   [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe52UnaryLimbsEnvSpec Fe52LooseBV fe52SqrRel
  | "fe52_add_limbs",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe52BinLimbsEnvSpec Fe52TightBV fe52AddRel
  | "fe52_sub_limbs",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe52BinLimbsEnvSpec Fe52TightBV fe52SubRel
  | "fe52_carry_limbs", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe52UnaryLimbsEnvSpec Fe52LooseBV fe52CarryRel
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 4. WP Proofs, `ModuleOk`, `QbeCallSpec`, & `NativeProc`s -/

public section

private theorem fe52LooseBounds_iff {xs : List (BitVec 64)} (hlen : xs.length = 5) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (fe52LooseHisBV[i]'(by simp [fe52LooseHisBV, fe52LooseHis]; omega)).toNat) ↔
      Fe52LooseBV xs := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  have h0 : (fe52LooseHisBV[0]'(by decide)).toNat = 2 * 8 * 0xfffffffffffff := by decide
  have h1 : (fe52LooseHisBV[1]'(by decide)).toNat = 2 * 8 * 0xfffffffffffff := by decide
  have h2 : (fe52LooseHisBV[2]'(by decide)).toNat = 2 * 8 * 0xfffffffffffff := by decide
  have h3 : (fe52LooseHisBV[3]'(by decide)).toNat = 2 * 8 * 0xfffffffffffff := by decide
  have h4 : (fe52LooseHisBV[4]'(by decide)).toNat = 2 * 8 * 0xffffffffffff := by decide
  refine ⟨fun hall => ⟨by simpa [fe52OfBVList, h0] using hall 0 (by simp),
    by simpa [fe52OfBVList, h1] using hall 1 (by simp),
    by simpa [fe52OfBVList, h2] using hall 2 (by simp),
    by simpa [fe52OfBVList, h3] using hall 3 (by simp),
    by simpa [fe52OfBVList, h4] using hall 4 (by simp)⟩, ?_⟩
  rintro ⟨a0, a1, a2, a3, a4⟩ i hi
  match i, hi with
  | 0, _ => simpa [fe52OfBVList, h0] using a0
  | 1, _ => simpa [fe52OfBVList, h1] using a1
  | 2, _ => simpa [fe52OfBVList, h2] using a2
  | 3, _ => simpa [fe52OfBVList, h3] using a3
  | 4, _ => simpa [fe52OfBVList, h4] using a4

private theorem fe52TightBounds_iff {xs : List (BitVec 64)} (hlen : xs.length = 5) :
    (∀ (i : Nat) (h : i < xs.length),
      xs[i].toNat ≤ (fe52TightHisBV[i]'(by simp [fe52TightHisBV, fe52TightHis]; omega)).toNat) ↔
      Fe52TightBV xs := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  have h0 : (fe52TightHisBV[0]'(by decide)).toNat = 2 * 1 * 0xfffffffffffff := by decide
  have h1 : (fe52TightHisBV[1]'(by decide)).toNat = 2 * 1 * 0xfffffffffffff := by decide
  have h2 : (fe52TightHisBV[2]'(by decide)).toNat = 2 * 1 * 0xfffffffffffff := by decide
  have h3 : (fe52TightHisBV[3]'(by decide)).toNat = 2 * 1 * 0xfffffffffffff := by decide
  have h4 : (fe52TightHisBV[4]'(by decide)).toNat = 2 * 1 * 0xffffffffffff := by decide
  refine ⟨fun hall => ⟨by simpa [fe52OfBVList, h0] using hall 0 (by simp),
    by simpa [fe52OfBVList, h1] using hall 1 (by simp),
    by simpa [fe52OfBVList, h2] using hall 2 (by simp),
    by simpa [fe52OfBVList, h3] using hall 3 (by simp),
    by simpa [fe52OfBVList, h4] using hall 4 (by simp)⟩, ?_⟩
  rintro ⟨a0, a1, a2, a3, a4⟩ i hi
  match i, hi with
  | 0, _ => simpa [fe52OfBVList, h0] using a0
  | 1, _ => simpa [fe52OfBVList, h1] using a1
  | 2, _ => simpa [fe52OfBVList, h2] using a2
  | 3, _ => simpa [fe52OfBVList, h3] using a3
  | 4, _ => simpa [fe52OfBVList, h4] using a4

private theorem fe52MulLimbs_wf : Fn.Wf fe52MulLimbsFn := by t_wf_reify
private theorem fe52SqrLimbs_wf : Fn.Wf fe52SqrLimbsFn := by t_wf_reify
private theorem fe52AddLimbs_wf : Fn.Wf fe52AddLimbsFn := by t_wf_reify
private theorem fe52SubLimbs_wf : Fn.Wf fe52SubLimbsFn := by t_wf_reify
private theorem fe52CarryLimbs_wf : Fn.Wf fe52CarryLimbsFn := by t_wf_reify
private theorem fe52NativeMod_acyclic : fe52NativeMod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for all 10 functions of `fe52NativeMod` (`<= std3`). -/
theorem fe52NativeMod_ok : ModuleOk fe52NativeEnv fe52NativeMod :=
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
      · rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩
        obtain ⟨_, _, _, hle0, hle1, hm, halen, hblen, hQ⟩ := hc
        exact fiatBinBoundsLimbs_wp fe52NativeEnv 5 (by decide) "fe52_mul" fe52LooseHisBV rfl
          Fe52LooseBV (fun _ => fe52LooseBounds_iff) fe52MulRel (fun _ _ _ _ h => Or.inl h)
          hle0 hle1 hm halen hblen hQ
      · rcases xs with ⟨_, _, _, ⟨⟩⟩
        obtain ⟨_, _, hle0, hm, halen, hQ⟩ := hc
        exact fiatUnaryBoundsLimbs_wp fe52NativeEnv 5 (by decide) "fe52_sqr" fe52LooseHisBV rfl
          Fe52LooseBV (fun _ => fe52LooseBounds_iff) fe52SqrRel (fun _ _ _ _ h => Or.inl h)
          hle0 hm halen hQ
      · rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩
        obtain ⟨_, _, _, hle0, hle1, hm, halen, hblen, hQ⟩ := hc
        exact fiatBinBoundsLimbs_wp fe52NativeEnv 5 (by decide) "fe52_add" fe52TightHisBV rfl
          Fe52TightBV (fun _ => fe52TightBounds_iff) fe52AddRel (fun _ _ _ _ h => Or.inl h)
          hle0 hle1 hm halen hblen hQ
      · rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩
        obtain ⟨_, _, _, hle0, hle1, hm, halen, hblen, hQ⟩ := hc
        exact fiatBinBoundsLimbs_wp fe52NativeEnv 5 (by decide) "fe52_sub" fe52TightHisBV rfl
          Fe52TightBV (fun _ => fe52TightBounds_iff) fe52SubRel (fun _ _ _ _ h => Or.inl h)
          hle0 hle1 hm halen hblen hQ
      · rcases xs with ⟨_, _, _, ⟨⟩⟩
        obtain ⟨_, _, hle0, hm, halen, hQ⟩ := hc
        exact fiatUnaryBoundsLimbs_wp fe52NativeEnv 5 (by decide) "fe52_carry" fe52LooseHisBV rfl
          Fe52LooseBV (fun _ => fe52LooseBounds_iff) fe52CarryRel (fun _ _ _ _ h => Or.inl h)
          hle0 hm halen hQ)

end

/-- Closed arch-free QBE unit containing all 5 Secp256k1 5×52 kernels and wrappers. -/
@[expose] public def fe52Unit : QbeUnit :=
  ⟨fe52NativeMod, fe52NativeEnv, fe52NativeMod_ok⟩

public section

private theorem fe52Bin_callSpec (callee innerCallee : Sym) (his : List (BitVec 64))
    (hhisLen : his.length = 5) (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 5),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hmem : (⟨callee, [i64, i64, i64, i64, i64], [i64], fe52BinLimbsBody innerCallee his⟩ : Fn) ∈
      fe52Unit.mod.fns)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 5 (fun as bs => InPred as ∧ InPred bs) Rel args m Q X →
      fe52NativeEnv innerCallee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec fe52Unit callee fe52Abi fe52Dom (fe52BinPost InPred Rel) :=
  fiatBinCallSpec hmem fun _ _ _ _ R _ hle0 hle1 hm =>
    fiatBinBoundsLimbs_wp fe52NativeEnv 5 (by decide) innerCallee his hhisLen InPred hPred Rel
      hCallee hle0 hle1 hm rfl rfl fun _ outBs _ hlen h01 hzero hiff hrel hmOut =>
        ⟨outBs, hlen, hmOut, rfl, hlen, h01, hzero, fun _ => hiff, fun hrc _ =>
          ⟨(hiff.mp hrc).1, (hiff.mp hrc).2.1, hrel hrc⟩⟩

private theorem fe52Unary_callSpec (callee innerCallee : Sym) (his : List (BitVec 64))
    (hhisLen : his.length = 5) (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 5),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hmem : (⟨callee, [i64, i64, i64], [i64], fe52UnaryLimbsBody innerCallee his⟩ : Fn) ∈
      fe52Unit.mod.fns)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 5 InPred Rel args m Q X →
      fe52NativeEnv innerCallee [i64, i64] [] args m Q X) :
    QbeCallSpec fe52Unit callee fe52UnaryAbi fe52UnaryDom (fe52UnaryPost InPred Rel) :=
  fiatUnaryCallSpec (by decide) hmem fun _ _ _ R _ hle0 hm =>
    fiatUnaryBoundsLimbs_wp fe52NativeEnv 5 (by decide) innerCallee his hhisLen InPred hPred Rel
      hCallee hle0 hm rfl fun _ outBs _ hlen h01 hzero hiff hrel hmOut =>
        ⟨outBs, hlen, hmOut, rfl, hlen, h01, hzero, fun _ => hiff,
          fun hrc _ => ⟨(hiff.mp hrc).1, hrel hrc⟩⟩

theorem fe52Mul_callSpec : QbeCallSpec fe52Unit "fe52_mul_limbs" fe52Abi fe52Dom fe52MulPost :=
  fe52Bin_callSpec "fe52_mul_limbs" "fe52_mul" fe52LooseHisBV rfl Fe52LooseBV
    (fun _ => fe52LooseBounds_iff) fe52MulRel (by simp [fe52Unit, fe52NativeMod, fe52MulLimbsFn])
    (fun _ _ _ _ h => Or.inl h)

theorem fe52Sqr_callSpec :
    QbeCallSpec fe52Unit "fe52_sqr_limbs" fe52UnaryAbi fe52UnaryDom fe52SqrPost :=
  fe52Unary_callSpec "fe52_sqr_limbs" "fe52_sqr" fe52LooseHisBV rfl Fe52LooseBV
    (fun _ => fe52LooseBounds_iff) fe52SqrRel (by simp [fe52Unit, fe52NativeMod, fe52SqrLimbsFn])
    (fun _ _ _ _ h => Or.inl h)

theorem fe52Add_callSpec : QbeCallSpec fe52Unit "fe52_add_limbs" fe52Abi fe52Dom fe52AddPost :=
  fe52Bin_callSpec "fe52_add_limbs" "fe52_add" fe52TightHisBV rfl Fe52TightBV
    (fun _ => fe52TightBounds_iff) fe52AddRel (by simp [fe52Unit, fe52NativeMod, fe52AddLimbsFn])
    (fun _ _ _ _ h => Or.inl h)

theorem fe52Sub_callSpec : QbeCallSpec fe52Unit "fe52_sub_limbs" fe52Abi fe52Dom fe52SubPost :=
  fe52Bin_callSpec "fe52_sub_limbs" "fe52_sub" fe52TightHisBV rfl Fe52TightBV
    (fun _ => fe52TightBounds_iff) fe52SubRel (by simp [fe52Unit, fe52NativeMod, fe52SubLimbsFn])
    (fun _ _ _ _ h => Or.inl h)

theorem fe52Carry_callSpec :
    QbeCallSpec fe52Unit "fe52_carry_limbs" fe52UnaryAbi fe52UnaryDom fe52CarryPost :=
  fe52Unary_callSpec "fe52_carry_limbs" "fe52_carry" fe52LooseHisBV rfl Fe52LooseBV
    (fun _ => fe52LooseBounds_iff) fe52CarryRel
    (by simp [fe52Unit, fe52NativeMod, fe52CarryLimbsFn]) (fun _ _ _ _ h => Or.inl h)

end

@[expose] public section

def fe52MulProc : NativeProc where
  unit := fe52Unit; fn := "fe52_mul_limbs"; abi := fe52Abi; dom := fe52Dom
  post := fe52MulPost; spec := fe52Mul_callSpec

def fe52SqrProc : NativeProc where
  unit := fe52Unit; fn := "fe52_sqr_limbs"; abi := fe52UnaryAbi; dom := fe52UnaryDom
  post := fe52SqrPost; spec := fe52Sqr_callSpec

def fe52AddProc : NativeProc where
  unit := fe52Unit; fn := "fe52_add_limbs"; abi := fe52Abi; dom := fe52Dom
  post := fe52AddPost; spec := fe52Add_callSpec

def fe52SubProc : NativeProc where
  unit := fe52Unit; fn := "fe52_sub_limbs"; abi := fe52Abi; dom := fe52Dom
  post := fe52SubPost; spec := fe52Sub_callSpec

def fe52CarryProc : NativeProc where
  unit := fe52Unit; fn := "fe52_carry_limbs"; abi := fe52UnaryAbi; dom := fe52UnaryDom
  post := fe52CarryPost; spec := fe52Carry_callSpec

/-! ## 5. Dual-Architecture (`x86-64` & `AArch64`) `Realization byteSem` Certificate Bundle -/

/-- Dual-architecture host-free `byteSem` certificate bundle for `fe52Unit`, extending
`ArchClaimBundle.DualArchCert`. -/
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
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hx
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩⟩ <;> simp at hy
  simp only [fe52OfBVList, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Fe52.mk.injEq] at heq
  rcases heq with ⟨h0, h1, h2, h3, h4⟩
  simp [BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1, BitVec.eq_of_toNat_eq h2,
    BitVec.eq_of_toNat_eq h3, BitVec.eq_of_toNat_eq h4]

private theorem fe52_bytes_eq_of_fe52_eq {b1 b2 : List UInt8}
    (h1 : b1.length = 40) (h2 : b2.length = 40)
    (heq : fe52OfBVList (decodeLimbs64 5 b1) = fe52OfBVList (decodeLimbs64 5 b2)) :
    b1 = b2 := by
  have hlist := eq_of_fe52OfBVList_eq (decodeLimbs64_length 5 b1) (decodeLimbs64_length 5 b2) heq
  rw [← bytes64_decodeLimbs64 5 b1 h1, ← bytes64_decodeLimbs64 5 b2 h2, hlist]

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
    {ins : Array (List UInt8)} (hdom : fe52Dom ins = true) (hsz : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe52_mul_limbs" fe52Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe52_mul_limbs" fe52Abi ins obsA) :
    obsX = obsA :=
  let hpX := CodeImage.post_of_returns C.mul_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns C.mul_dual_spec.2 hdom hrA
  DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hsz) (hpA.2.2.2.2.1 hsz) fun hx ha =>
      fe52_bytes_eq_of_fe52_eq hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hsz).2.2.1.trans (hpA.2.2.2.2.2 ha hsz).2.2.1.symm)

theorem sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe52UnaryDom ins = true) (hsz : 0 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe52_sqr_limbs" fe52UnaryAbi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe52_sqr_limbs" fe52UnaryAbi ins obsA) :
    obsX = obsA :=
  let hpX := CodeImage.post_of_returns C.sqr_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns C.sqr_dual_spec.2 hdom hrA
  DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hsz) (hpA.2.2.2.2.1 hsz) fun hx ha =>
      fe52_bytes_eq_of_fe52_eq hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hsz).2.1.trans (hpA.2.2.2.2.2 ha hsz).2.1.symm)

end DualArchFe52Cert

end

end LeanQbe.T.Examples.FiatCrypto.Secp256k1
