module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51Spec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free Verified Native Unit for Curve25519 5×51 (`FiatCrypto.Curve25519.Fe51Native`)

Packages all five Curve25519 5×51 kernels (`fe51_mul`, `fe51_sqr`, `fe51_add`, `fe51_sub`,
`fe51_carry`) and their five byte-buffer C-ABI wrappers (`fe51_*_limbs`) into one closed,
arch-free `QbeUnit` (`fe51Unit`), five `NativeProc` entries, and `DualArchFe51Cert` extending
`ArchClaimBundle.DualArchCert` (`<= std3`, `0` Amd64/Arm64 imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Byte-Buffer Wrapper Kernels (`fe51_*_limbs`) -/

@[expose] public def callVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  fiatCallVoid3K callee a b c k

@[expose] public def callVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  fiatCallVoid2K callee a b k

@[expose] public def fe51BinLimbsBody (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLeLimbsBody 5 callee inHi

@[expose] public def fe51UnaryLimbsBody (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64] [i64] :=
  fiatUnaryLeLimbsBody 5 callee inHi

@[expose] public def fe51LooseHiBV : BitVec 64 := BitVec.ofNat 64 fe51LooseHi
@[expose] public def fe51TightHiBV : BitVec 64 := BitVec.ofNat 64 fe51TightHi

@[expose] public def fe51MulLimbsFn : Fn :=
  ⟨"fe51_mul_limbs", [i64, i64, i64, i64, i64], [i64],
    fe51BinLimbsBody "fe51_mul" fe51LooseHiBV⟩

@[expose] public def fe51SqrLimbsFn : Fn :=
  ⟨"fe51_sqr_limbs", [i64, i64, i64], [i64],
    fe51UnaryLimbsBody "fe51_sqr" fe51LooseHiBV⟩

@[expose] public def fe51AddLimbsFn : Fn :=
  ⟨"fe51_add_limbs", [i64, i64, i64, i64, i64], [i64],
    fe51BinLimbsBody "fe51_add" fe51TightHiBV⟩

@[expose] public def fe51SubLimbsFn : Fn :=
  ⟨"fe51_sub_limbs", [i64, i64, i64, i64, i64], [i64],
    fe51BinLimbsBody "fe51_sub" fe51TightHiBV⟩

@[expose] public def fe51CarryLimbsFn : Fn :=
  ⟨"fe51_carry_limbs", [i64, i64, i64], [i64],
    fe51UnaryLimbsBody "fe51_carry" fe51LooseHiBV⟩

@[expose] public def fe51NativeMod : Module :=
  ⟨[fe51MulFn, fe51SqrFn, fe51AddFn, fe51SubFn, fe51CarryFn,
    fe51MulLimbsFn, fe51SqrLimbsFn, fe51AddLimbsFn, fe51SubLimbsFn, fe51CarryLimbsFn], [], []⟩

/-! ## 2. Byte-Buffer ABIs, Domains & Postconditions -/

@[expose] public def fe51Abi : NativeAbi := fiatBinAbi 40
@[expose] public def fe51UnaryAbi : NativeAbi := fiatUnaryAbi 40
@[expose] public def fe51Dom : NativeDom := fiatBinDom 40
@[expose] public def fe51UnaryDom : NativeDom := fiatUnaryDom 40

@[expose] public def fe51BinPost (inHi : Nat)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 40 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    ((_ : 1 < ins.size) →
      (obs.rc = 1#64 ↔
        ins[0].length = 40 ∧ ins[1].length = 40 ∧
        (∀ x ∈ decodeLimbs64 5 ins[0], x.toNat ≤ inHi) ∧
        (∀ x ∈ decodeLimbs64 5 ins[1], x.toNat ≤ inHi))) ∧
    (obs.rc = 1#64 → (_ : 1 < ins.size) →
      ins[0].length = 40 ∧ ins[1].length = 40 ∧
      Rel (decodeLimbs64 5 ins[0]) (decodeLimbs64 5 ins[1]) (decodeLimbs64 5 obs.outs[0]!))

@[expose] public def fe51UnaryPost (inHi : Nat)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 40 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    ((_ : 0 < ins.size) →
      (obs.rc = 1#64 ↔
        ins[0].length = 40 ∧
        (∀ x ∈ decodeLimbs64 5 ins[0], x.toNat ≤ inHi))) ∧
    (obs.rc = 1#64 → (_ : 0 < ins.size) →
      ins[0].length = 40 ∧
      Rel (decodeLimbs64 5 ins[0]) (decodeLimbs64 5 obs.outs[0]!))

@[expose] public def fe51MulRel (as bs rs : List (BitVec 64)) : Prop :=
  fe51Eval rs % fe51P = (fe51Eval as * fe51Eval bs) % fe51P ∧ Fe51Tight rs

@[expose] public def fe51SqrRel (as rs : List (BitVec 64)) : Prop :=
  fe51Eval rs % fe51P = (fe51Eval as * fe51Eval as) % fe51P ∧ Fe51Tight rs

@[expose] public def fe51AddRel (as bs rs : List (BitVec 64)) : Prop :=
  fe51Eval rs = fe51Eval as + fe51Eval bs ∧
  fe51Eval rs % fe51P = (fe51Eval as + fe51Eval bs) % fe51P ∧ Fe51Loose rs

@[expose] public def fe51SubRel (as bs rs : List (BitVec 64)) : Prop :=
  (fe51Eval rs : Int) % (fe51P : Int) =
    ((fe51Eval as : Int) - (fe51Eval bs : Int)) % (fe51P : Int) ∧ Fe51Loose rs

@[expose] public def fe51CarryRel (as rs : List (BitVec 64)) : Prop :=
  fe51Eval rs % fe51P = fe51Eval as % fe51P ∧ Fe51Tight rs

@[expose] public def fe51MulPost : NativePost := fe51BinPost fe51LooseHi fe51MulRel
@[expose] public def fe51SqrPost : NativePost := fe51UnaryPost fe51LooseHi fe51SqrRel
@[expose] public def fe51AddPost : NativePost := fe51BinPost fe51TightHi fe51AddRel
@[expose] public def fe51SubPost : NativePost := fe51BinPost fe51TightHi fe51SubRel
@[expose] public def fe51CarryPost : NativePost := fe51UnaryPost fe51LooseHi fe51CarryRel

/-! ## 3. Wrapper Environment Specs, WP Proofs & `ModuleOk` -/

@[expose] public def fe51BinLimbsEnvSpec (inHi : Nat)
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
        (rc = 1#64 ↔
          in0.length = 40 ∧ in1.length = 40 ∧
          (∀ x ∈ decodeLimbs64 5 in0, x.toNat ≤ inHi) ∧
          (∀ x ∈ decodeLimbs64 5 in1, x.toNat ≤ inHi)) →
        (rc = 1#64 → Rel (decodeLimbs64 5 in0) (decodeLimbs64 5 in1) (decodeLimbs64 5 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def fe51UnaryLimbsEnvSpec (inHi : Nat)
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
        (rc = 1#64 ↔
          in0.length = 40 ∧
          (∀ x ∈ decodeLimbs64 5 in0, x.toNat ≤ inHi)) →
        (rc = 1#64 → Rel (decodeLimbs64 5 in0) (decodeLimbs64 5 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def fe51NativeEnv : Env
  | "fe51_mul",         [.bits 64, .bits 64, .bits 64], [] => fe51MulSpec
  | "fe51_sqr",         [.bits 64, .bits 64],           [] => fe51SqrSpec
  | "fe51_add",         [.bits 64, .bits 64, .bits 64], [] => fe51AddSpec
  | "fe51_sub",         [.bits 64, .bits 64, .bits 64], [] => fe51SubSpec
  | "fe51_carry",       [.bits 64, .bits 64],           [] => fe51CarrySpec
  | "fe51_mul_limbs",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe51BinLimbsEnvSpec fe51LooseHi fe51MulRel
  | "fe51_sqr_limbs",   [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe51UnaryLimbsEnvSpec fe51LooseHi fe51SqrRel
  | "fe51_add_limbs",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe51BinLimbsEnvSpec fe51TightHi fe51AddRel
  | "fe51_sub_limbs",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe51BinLimbsEnvSpec fe51TightHi fe51SubRel
  | "fe51_carry_limbs", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe51UnaryLimbsEnvSpec fe51LooseHi fe51CarryRel
  | _, _, _ => fun _ _ _ _ => False

private theorem fe51BinLimbs_wp (Γ : Env) (callee : Sym) (inHi : Nat) (inHiBV : BitVec 64)
    (hinBV : inHiBV.toNat = inHi)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 5
        (fun as bs => (∀ x ∈ as, x.toNat ≤ inHi) ∧ (∀ x ∈ bs, x.toNat ≤ inHi)) Rel args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, fe51BinLimbsEnvSpec inHi Rel args m Q X →
      Func.wp Γ (fe51BinLimbsBody callee inHiBV) args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, halen, hblen, hQ⟩
  exact fiatBinLeLimbs_wp Γ 5 (by decide) callee inHiBV (fun xs => ∀ x ∈ xs, x.toNat ≤ inHi)
    (fun _ _ => by rw [hinBV]) Rel hCallee hle0 hle1 hm halen hblen
    fun rc outBs m' hlen h01 _ hiff hrel hmOut => hQ rc outBs m' hlen h01 hiff hrel hmOut

private theorem fe51UnaryLimbs_wp (Γ : Env) (callee : Sym) (inHi : Nat) (inHiBV : BitVec 64)
    (hinBV : inHiBV.toNat = inHi)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 5 (fun as => ∀ x ∈ as, x.toNat ≤ inHi) Rel args m Q X →
      Γ callee [i64, i64] [] args m Q X) :
    ∀ args m Q X, fe51UnaryLimbsEnvSpec inHi Rel args m Q X →
      Func.wp Γ (fe51UnaryLimbsBody callee inHiBV) args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, halen, hQ⟩
  exact fiatUnaryLeLimbs_wp Γ 5 (by decide) callee inHiBV (fun xs => ∀ x ∈ xs, x.toNat ≤ inHi)
    (fun _ _ => by rw [hinBV]) Rel hCallee hle0 hm halen
    fun rc outBs m' hlen h01 _ hiff hrel hmOut => hQ rc outBs m' hlen h01 hiff hrel hmOut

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
      · exact fe51BinLimbs_wp fe51NativeEnv "fe51_mul" fe51LooseHi fe51LooseHiBV (by decide)
          fe51MulRel (fun _ _ _ _ h => Or.inl h) xs m Q X hc
      · exact fe51UnaryLimbs_wp fe51NativeEnv "fe51_sqr" fe51LooseHi fe51LooseHiBV (by decide)
          fe51SqrRel (fun _ _ _ _ h => Or.inl h) xs m Q X hc
      · exact fe51BinLimbs_wp fe51NativeEnv "fe51_add" fe51TightHi fe51TightHiBV (by decide)
          fe51AddRel (fun _ _ _ _ h => Or.inl h) xs m Q X hc
      · exact fe51BinLimbs_wp fe51NativeEnv "fe51_sub" fe51TightHi fe51TightHiBV (by decide)
          fe51SubRel (fun _ _ _ _ h => Or.inl h) xs m Q X hc
      · exact fe51UnaryLimbs_wp fe51NativeEnv "fe51_carry" fe51LooseHi fe51LooseHiBV (by decide)
          fe51CarryRel (fun _ _ _ _ h => Or.inl h) xs m Q X hc)

/-- Closed arch-free QBE unit containing all 5 Curve25519 5×51 kernels and wrappers. -/
@[expose] public def fe51Unit : QbeUnit :=
  ⟨fe51NativeMod, fe51NativeEnv, fe51NativeMod_ok⟩

/-! ## 4. `QbeCallSpec` Proofs, `NativeProc`s & Dual-Arch Bundle -/

private theorem fe51Bin_callSpec (callee innerCallee : Sym) (inHi : Nat) (inHiBV : BitVec 64)
    (hinBV : inHiBV.toNat = inHi)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hmem : (⟨callee, [i64, i64, i64, i64, i64], [i64], fe51BinLimbsBody innerCallee inHiBV⟩ : Fn) ∈
      fe51Unit.mod.fns)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 5
        (fun as bs => (∀ x ∈ as, x.toNat ≤ inHi) ∧ (∀ x ∈ bs, x.toNat ≤ inHi)) Rel args m Q X →
      fe51NativeEnv innerCallee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec fe51Unit callee fe51Abi fe51Dom (fe51BinPost inHi Rel) :=
  fiatBinCallSpec hmem fun _ _ _ _ R m hle0 hle1 hm =>
    fe51BinLimbs_wp fe51NativeEnv innerCallee inHi inHiBV hinBV Rel hCallee _ m _ _
      ⟨_, _, R, hle0, hle1, hm, rfl, rfl, fun _ outBs _ hlen h01 hiff hrel hmOut =>
        ⟨outBs, hlen, hmOut, rfl, hlen, h01, fun _ => hiff,
          fun hrc _ => ⟨(hiff.mp hrc).1, (hiff.mp hrc).2.1, hrel hrc⟩⟩⟩

private theorem fe51Unary_callSpec (callee innerCallee : Sym) (inHi : Nat) (inHiBV : BitVec 64)
    (hinBV : inHiBV.toNat = inHi)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hmem : (⟨callee, [i64, i64, i64], [i64], fe51UnaryLimbsBody innerCallee inHiBV⟩ : Fn) ∈
      fe51Unit.mod.fns)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 5 (fun as => ∀ x ∈ as, x.toNat ≤ inHi) Rel args m Q X →
      fe51NativeEnv innerCallee [i64, i64] [] args m Q X) :
    QbeCallSpec fe51Unit callee fe51UnaryAbi fe51UnaryDom (fe51UnaryPost inHi Rel) :=
  fiatUnaryCallSpec (by decide) hmem fun _ _ _ R m hle0 hm =>
    fe51UnaryLimbs_wp fe51NativeEnv innerCallee inHi inHiBV hinBV Rel hCallee _ m _ _
      ⟨_, R, hle0, hm, rfl, fun _ outBs _ hlen h01 hiff hrel hmOut =>
        ⟨outBs, hlen, hmOut, rfl, hlen, h01, fun _ => hiff,
          fun hrc _ => ⟨(hiff.mp hrc).1, hrel hrc⟩⟩⟩

public theorem fe51Mul_callSpec :
    QbeCallSpec fe51Unit "fe51_mul_limbs" fe51Abi fe51Dom fe51MulPost :=
  fe51Bin_callSpec "fe51_mul_limbs" "fe51_mul" fe51LooseHi fe51LooseHiBV (by decide) fe51MulRel
    (by simp [fe51Unit, fe51NativeMod, fe51MulLimbsFn]) (fun _ _ _ _ h => Or.inl h)

public theorem fe51Sqr_callSpec :
    QbeCallSpec fe51Unit "fe51_sqr_limbs" fe51UnaryAbi fe51UnaryDom fe51SqrPost :=
  fe51Unary_callSpec "fe51_sqr_limbs" "fe51_sqr" fe51LooseHi fe51LooseHiBV (by decide) fe51SqrRel
    (by simp [fe51Unit, fe51NativeMod, fe51SqrLimbsFn]) (fun _ _ _ _ h => Or.inl h)

public theorem fe51Add_callSpec :
    QbeCallSpec fe51Unit "fe51_add_limbs" fe51Abi fe51Dom fe51AddPost :=
  fe51Bin_callSpec "fe51_add_limbs" "fe51_add" fe51TightHi fe51TightHiBV (by decide) fe51AddRel
    (by simp [fe51Unit, fe51NativeMod, fe51AddLimbsFn]) (fun _ _ _ _ h => Or.inl h)

public theorem fe51Sub_callSpec :
    QbeCallSpec fe51Unit "fe51_sub_limbs" fe51Abi fe51Dom fe51SubPost :=
  fe51Bin_callSpec "fe51_sub_limbs" "fe51_sub" fe51TightHi fe51TightHiBV (by decide) fe51SubRel
    (by simp [fe51Unit, fe51NativeMod, fe51SubLimbsFn]) (fun _ _ _ _ h => Or.inl h)

public theorem fe51Carry_callSpec :
    QbeCallSpec fe51Unit "fe51_carry_limbs" fe51UnaryAbi fe51UnaryDom fe51CarryPost :=
  fe51Unary_callSpec "fe51_carry_limbs" "fe51_carry" fe51LooseHi fe51LooseHiBV (by decide)
    fe51CarryRel (by simp [fe51Unit, fe51NativeMod, fe51CarryLimbsFn]) (fun _ _ _ _ h => Or.inl h)

@[expose] public def fe51MulProc : NativeProc where
  unit := fe51Unit; fn := "fe51_mul_limbs"; abi := fe51Abi; dom := fe51Dom
  post := fe51MulPost; spec := fe51Mul_callSpec

@[expose] public def fe51SqrProc : NativeProc where
  unit := fe51Unit; fn := "fe51_sqr_limbs"; abi := fe51UnaryAbi; dom := fe51UnaryDom
  post := fe51SqrPost; spec := fe51Sqr_callSpec

@[expose] public def fe51AddProc : NativeProc where
  unit := fe51Unit; fn := "fe51_add_limbs"; abi := fe51Abi; dom := fe51Dom
  post := fe51AddPost; spec := fe51Add_callSpec

@[expose] public def fe51SubProc : NativeProc where
  unit := fe51Unit; fn := "fe51_sub_limbs"; abi := fe51Abi; dom := fe51Dom
  post := fe51SubPost; spec := fe51Sub_callSpec

@[expose] public def fe51CarryProc : NativeProc where
  unit := fe51Unit; fn := "fe51_carry_limbs"; abi := fe51UnaryAbi; dom := fe51UnaryDom
  post := fe51CarryPost; spec := fe51Carry_callSpec

@[expose] public section

/-- Dual-architecture host-free `byteSem` certificate bundle for Curve25519 `5×51`,
extending `ArchClaimBundle.DualArchCert`. -/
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
