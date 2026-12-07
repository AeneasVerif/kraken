module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Spec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Dual-Arch Bundle for Curve25519 `4×64` (`Fe64Native`)

Portable, ISA-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer wrappers and `QbeUnit`
packaging for Curve25519 saturated `4×64` Solinas arithmetic (`fe64_mul`, `fe64_sqr`, `fe64_add`,
`fe64_sub`):
- `fe64_{mul,sqr,add,sub}_limbs`: validate 32-byte input lengths and dispatch to branch-free
  `fe64_{mul,sqr,add,sub}`.
- `fe64Unit : QbeUnit` and verified `NativeProc` entries (`fe64{Mul,Sqr,Add,Sub}Proc`), rebased
  onto `FiatCrypto.Kit.LimbNative` (`Exec.Abi`).
- `DualArchFe64Cert`: arch-parametric dual-ISA (`x86-64` & `AArch64`) `byteSem` bundle extending
  `ArchClaimBundle.DualArchCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat

@[expose] public section

/-! ## 1. Byte-Buffer Wrappers (`fe64_*_limbs`) & Native Contracts -/

def fe64CallVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  fiatCallVoid3K callee a b c k

def fe64CallVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  fiatCallVoid2K callee a b k

def fe64BinLimbsBody (callee : Sym) : Func [i64, i64, i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm 32#64, ())) fun (oka, ()) =>
    .jnz (.var oka)
      (.let_ (Op.mk (OpCode.eq i64) (.var blen, .imm 32#64, ())) fun (okb, ()) =>
       .jnz (.var okb)
         (fe64CallVoid3K callee out pa pb (.ret (.imm 1#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

def fe64UnaryLimbsBody (callee : Sym) : Func [i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm 32#64, ())) fun (oka, ()) =>
    .jnz (.var oka)
      (fe64CallVoid2K callee out pa (.ret (.imm 1#64, ())))
      (.ret (.imm 0#64, ()))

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
    fe64MulLimbsFn, fe64SqrLimbsFn, fe64AddLimbsFn, fe64SubLimbsFn], [], []⟩

def fe64Abi : NativeAbi := fiatBinAbi 32
def fe64UnaryAbi : NativeAbi := fiatUnaryAbi 32
def fe64Dom : NativeDom := fiatBinDom 32
def fe64UnaryDom : NativeDom := fiatUnaryDom 32

def fe64BinPost (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 0#64 → obs.outs[0]! = List.replicate 32 0) ∧
    ((_ : 1 < ins.size) → (obs.rc = 1#64 ↔ ins[0].length = 32 ∧ ins[1].length = 32)) ∧
    (obs.rc = 1#64 → (_ : 1 < ins.size) →
      ins[0].length = 32 ∧ ins[1].length = 32 ∧
      Rel (decodeLimbs64 4 ins[0]) (decodeLimbs64 4 ins[1]) (decodeLimbs64 4 obs.outs[0]!))

def fe64UnaryPost (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 0#64 → obs.outs[0]! = List.replicate 32 0) ∧
    ((_ : 0 < ins.size) → (obs.rc = 1#64 ↔ ins[0].length = 32)) ∧
    (obs.rc = 1#64 → (_ : 0 < ins.size) →
      ins[0].length = 32 ∧ Rel (decodeLimbs64 4 ins[0]) (decodeLimbs64 4 obs.outs[0]!))

def fe64MulPost : NativePost := fe64BinPost fe64MulRel
def fe64SqrPost : NativePost := fe64UnaryPost fe64SqrRel
def fe64AddPost : NativePost := fe64BinPost fe64AddRel
def fe64SubPost : NativePost := fe64BinPost fe64SubRel

def fe64BinLimbsEnvSpec (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 32 0) →
        (rc = 1#64 ↔ in0.length = 32 ∧ in1.length = 32) →
        (rc = 1#64 → Rel (decodeLimbs64 4 in0) (decodeLimbs64 4 in1) (decodeLimbs64 4 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m'

def fe64UnaryLimbsEnvSpec (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fun (out, pa, alen, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 32 0) →
        (rc = 1#64 ↔ in0.length = 32) →
        (rc = 1#64 → Rel (decodeLimbs64 4 in0) (decodeLimbs64 4 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ R) m' → Q (rc, ()) m'

def fe64NativeEnv : Env
  | "fe64_mul",       [.bits 64, .bits 64, .bits 64], [] => fe64MulSpec
  | "fe64_sqr",       [.bits 64, .bits 64],           [] => fe64SqrSpec
  | "fe64_add",       [.bits 64, .bits 64, .bits 64], [] => fe64AddSpec
  | "fe64_sub",       [.bits 64, .bits 64, .bits 64], [] => fe64SubSpec
  | "fe64_mul_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe64BinLimbsEnvSpec fe64MulRel
  | "fe64_sqr_limbs", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe64UnaryLimbsEnvSpec fe64SqrRel
  | "fe64_add_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe64BinLimbsEnvSpec fe64AddRel
  | "fe64_sub_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fe64BinLimbsEnvSpec fe64SubRel
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. Wrapper WP Proofs, `ModuleOk`, `QbeUnit`, & `NativeProc`s -/

public section

private theorem fe64BinLimbs_wp (Γ : Env) (callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 4 (fun _ _ => True) Rel args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, fe64BinLimbsEnvSpec Rel args m Q X →
      Func.wp Γ (fe64BinLimbsBody callee) args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, fe64BinLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 32 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 32 := (bv64_ofNat_eq_iff hle1 (by decide)).mp hokb
      have hAtA := eq_At_to_array64_n (p := pa) 4 (by decide) hlen0
      have hAtB := eq_At_to_array64_n (p := pb) 4 (by decide) hlen1
      let out0 : List (BitVec 64) := List.replicate 4 0#64
      have hAtOut : Eq ((List.replicate 32 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
      have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 4 in0) ⋆
          array64 pb (decodeLimbs64 4 in1) ⋆ R) m := by
        rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      dsimp only [fe64CallVoid3K, fiatCallVoid3K, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, pb, ()) m _ _
        ⟨decodeLimbs64 4 in0, decodeLimbs64 4 in1, out0, R, decodeLimbs64_length 4 in0,
          decodeLimbs64_length 4 in1, List.length_replicate, trivial, hm',
          fun rs m' hrs hrel hm'' => ?_⟩,
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
        rw [← hAtRs, hAtA, hAtB]; exact sep_ac hm''
      have hdec : decodeLimbs64 4 (bytes64 rs) = rs := by
        simpa [hrs] using decodeLimbs64_bytes64 rs
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        (fun h => absurd h (by decide)) ⟨fun _ => ⟨hlen0, hlen1⟩, fun _ => rfl⟩
        (fun _ => hdec.symm ▸ hrel) hmOut
    · have hne1 : in1.length ≠ 32 := fun h => hokb ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
      exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem fe64UnaryLimbs_wp (Γ : Env) (callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 4 (fun _ => True) Rel args m Q X →
      Γ callee [i64, i64] [] args m Q X) :
    ∀ args m Q X, fe64UnaryLimbsEnvSpec Rel args m Q X →
      Func.wp Γ (fe64UnaryLimbsBody callee) args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, rfl, hQ⟩
  dsimp only [Func.wp, fe64UnaryLimbsBody]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 32 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    have hAtA := eq_At_to_array64_n (p := pa) 4 (by decide) hlen0
    let out0 : List (BitVec 64) := List.replicate 4 0#64
    have hAtOut : Eq ((List.replicate 32 0).At out) = array64 out out0 := by
      rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
    have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 4 in0) ⋆ R) m := by
      rw [← hAtA, ← hAtOut]; exact sep_ac hm
    dsimp only [fe64CallVoid2K, fiatCallVoid2K, wp, vals, Arg.val]
    refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, ()) m _ _
      ⟨decodeLimbs64 4 in0, out0, R, decodeLimbs64_length 4 in0, List.length_replicate,
        trivial, hm', fun rs m' hrs hrel hm'' => ?_⟩,
      fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
    have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
      array64_eq_bytes64_At out rs (by omega)
    have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ R) m' := by
      rw [← hAtRs, hAtA]; exact sep_ac hm''
    have hdec : decodeLimbs64 4 (bytes64 rs) = rs := by
      simpa [hrs] using decodeLimbs64_bytes64 rs
    exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
      (fun h => absurd h (by decide)) ⟨fun _ => hlen0, fun _ => rfl⟩
      (fun _ => hdec.symm ▸ hrel) hmOut
  · have hne0 : in0.length ≠ 32 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 32 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem fe64MulLimbs_wf : Fn.Wf fe64MulLimbsFn := by t_wf_reify
private theorem fe64SqrLimbs_wf : Fn.Wf fe64SqrLimbsFn := by t_wf_reify
private theorem fe64AddLimbs_wf : Fn.Wf fe64AddLimbsFn := by t_wf_reify
private theorem fe64SubLimbs_wf : Fn.Wf fe64SubLimbsFn := by t_wf_reify
private theorem fe64NativeMod_acyclic : fe64NativeMod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for all 8 functions of `fe64NativeMod` (`<= std3`). -/
theorem fe64NativeMod_ok : ModuleOk fe64NativeEnv fe64NativeMod :=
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
      · exact fe64BinLimbs_wp fe64NativeEnv "fe64_mul" fe64MulRel
          (fun _ _ _ _ h => Or.inl h) xs m Q X hc
      · exact fe64UnaryLimbs_wp fe64NativeEnv "fe64_sqr" fe64SqrRel
          (fun _ _ _ _ h => Or.inl h) xs m Q X hc
      · exact fe64BinLimbs_wp fe64NativeEnv "fe64_add" fe64AddRel
          (fun _ _ _ _ h => Or.inl h) xs m Q X hc
      · exact fe64BinLimbs_wp fe64NativeEnv "fe64_sub" fe64SubRel
          (fun _ _ _ _ h => Or.inl h) xs m Q X hc)

end

/-- Verified arch-free `QbeUnit` exporting all 4 Curve25519 `4×64` kernels and wrappers. -/
@[expose] public def fe64Unit : QbeUnit :=
  ⟨fe64NativeMod, fe64NativeEnv, fe64NativeMod_ok⟩

public section

private theorem fe64Bin_callSpec (callee innerCallee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hmem : (⟨callee, [i64, i64, i64, i64, i64], [i64], fe64BinLimbsBody innerCallee⟩ : Fn) ∈
      fe64Unit.mod.fns)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 4 (fun _ _ => True) Rel args m Q X →
      fe64NativeEnv innerCallee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec fe64Unit callee fe64Abi fe64Dom (fe64BinPost Rel) :=
  fiatBinCallSpec hmem fun _ _ _ _ R m hle0 hle1 hm =>
    fe64BinLimbs_wp fe64NativeEnv innerCallee Rel hCallee _ m _ _
      ⟨_, _, R, hle0, hle1, hm, rfl, rfl, fun _ outBs _ hlen h01 hzero hiff hrel hmOut =>
        ⟨outBs, hlen, hmOut, rfl, hlen, h01, hzero, fun _ => hiff, fun hrc _ =>
          ⟨(hiff.mp hrc).1, (hiff.mp hrc).2, hrel hrc⟩⟩⟩

theorem fe64Mul_callSpec : QbeCallSpec fe64Unit "fe64_mul_limbs" fe64Abi fe64Dom fe64MulPost :=
  fe64Bin_callSpec "fe64_mul_limbs" "fe64_mul" fe64MulRel
    (by simp [fe64Unit, fe64NativeMod, fe64MulLimbsFn]) (fun _ _ _ _ h => Or.inl h)

theorem fe64Sqr_callSpec :
    QbeCallSpec fe64Unit "fe64_sqr_limbs" fe64UnaryAbi fe64UnaryDom fe64SqrPost :=
  fiatUnaryCallSpec (by decide) (by simp [fe64Unit, fe64NativeMod, fe64SqrLimbsFn])
    fun _ _ _ R m hle0 hm =>
      fe64UnaryLimbs_wp fe64NativeEnv "fe64_sqr" fe64SqrRel (fun _ _ _ _ h => Or.inl h) _ m _ _
        ⟨_, R, hle0, hm, rfl, fun _ outBs _ hlen h01 hzero hiff hrel hmOut =>
          ⟨outBs, hlen, hmOut, rfl, hlen, h01, hzero, fun _ => hiff,
            fun hrc _ => ⟨hiff.mp hrc, hrel hrc⟩⟩⟩

theorem fe64Add_callSpec : QbeCallSpec fe64Unit "fe64_add_limbs" fe64Abi fe64Dom fe64AddPost :=
  fe64Bin_callSpec "fe64_add_limbs" "fe64_add" fe64AddRel
    (by simp [fe64Unit, fe64NativeMod, fe64AddLimbsFn]) (fun _ _ _ _ h => Or.inl h)

theorem fe64Sub_callSpec : QbeCallSpec fe64Unit "fe64_sub_limbs" fe64Abi fe64Dom fe64SubPost :=
  fe64Bin_callSpec "fe64_sub_limbs" "fe64_sub" fe64SubRel
    (by simp [fe64Unit, fe64NativeMod, fe64SubLimbsFn]) (fun _ _ _ _ h => Or.inl h)

end

@[expose] public section

def fe64MulProc : NativeProc where
  unit := fe64Unit; fn := "fe64_mul_limbs"; abi := fe64Abi; dom := fe64Dom
  post := fe64MulPost; spec := fe64Mul_callSpec

def fe64SqrProc : NativeProc where
  unit := fe64Unit; fn := "fe64_sqr_limbs"; abi := fe64UnaryAbi; dom := fe64UnaryDom
  post := fe64SqrPost; spec := fe64Sqr_callSpec

def fe64AddProc : NativeProc where
  unit := fe64Unit; fn := "fe64_add_limbs"; abi := fe64Abi; dom := fe64Dom
  post := fe64AddPost; spec := fe64Add_callSpec

def fe64SubProc : NativeProc where
  unit := fe64Unit; fn := "fe64_sub_limbs"; abi := fe64Abi; dom := fe64Dom
  post := fe64SubPost; spec := fe64Sub_callSpec

/-! ## 3. Dual-Architecture (`x86-64` & `AArch64`) `Realization byteSem` Certificate Bundle -/

/-- Dual-architecture host-free `byteSem` certificate bundle for Curve25519 `4×64` Solinas,
extending `ArchClaimBundle.DualArchCert`. -/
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

private theorem bin_cross_arch_eq_aux {x64Sem arm64Sem : NativeSem}
    {imgX imgA : CodeImage} {fn : Sym}
    {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    {det : List Nat → List Nat → List Nat}
    (hdet : ∀ a b r, Rel a b r → bvVals r = det (bvVals a) (bvVals b))
    (hsX : imgX.Spec x64Sem fe64Dom fn fe64Abi (fe64BinPost Rel))
    (hsA : imgA.Spec arm64Sem fe64Dom fn fe64Abi (fe64BinPost Rel))
    {ins : NativeInputs} (hdom : fe64Dom ins = true) (hsz : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : imgX.Returns x64Sem fn fe64Abi ins obsX)
    (hrA : imgA.Returns arm64Sem fn fe64Abi ins obsA) :
    obsX = obsA :=
  let hpX := CodeImage.post_of_returns hsX hdom hrX
  let hpA := CodeImage.post_of_returns hsA hdom hrA
  DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hsz) (hpA.2.2.2.2.1 hsz) fun hx ha =>
      out_bytes_unique_toNat 4 hpX.2.1 hpA.2.1
        ((hdet _ _ _ (hpX.2.2.2.2.2 hx hsz).2.2).trans
          (hdet _ _ _ (hpA.2.2.2.2.2 ha hsz).2.2).symm)

theorem mul_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : fe64Dom ins = true) (hsz : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe64_mul_limbs" fe64Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe64_mul_limbs" fe64Abi ins obsA) :
    obsX = obsA :=
  bin_cross_arch_eq_aux (det := Fe64Math.fe64_mul) (fun _ _ _ h => h.1)
    C.mul_dual_spec.1 C.mul_dual_spec.2 hdom hsz hrX hrA

theorem add_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : fe64Dom ins = true) (hsz : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe64_add_limbs" fe64Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe64_add_limbs" fe64Abi ins obsA) :
    obsX = obsA :=
  bin_cross_arch_eq_aux (det := Fe64Math.fe64_add) (fun _ _ _ h => h.1)
    C.add_dual_spec.1 C.add_dual_spec.2 hdom hsz hrX hrA

theorem sub_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : fe64Dom ins = true) (hsz : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe64_sub_limbs" fe64Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe64_sub_limbs" fe64Abi ins obsA) :
    obsX = obsA :=
  bin_cross_arch_eq_aux (det := Fe64Math.fe64_sub) (fun _ _ _ h => h.1)
    C.sub_dual_spec.1 C.sub_dual_spec.2 hdom hsz hrX hrA

theorem sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe64Cert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : fe64UnaryDom ins = true) (hsz : 0 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe64_sqr_limbs" fe64UnaryAbi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe64_sqr_limbs" fe64UnaryAbi ins obsA) :
    obsX = obsA :=
  let hpX := CodeImage.post_of_returns C.sqr_dual_spec.1 hdom hrX
  let hpA := CodeImage.post_of_returns C.sqr_dual_spec.2 hdom hrA
  DualArchCert.obs_eq_of_single_out hpX.1 hpA.1 hpX.2.2.1 hpA.2.2.1 hpX.2.2.2.1 hpA.2.2.2.1
    (hpX.2.2.2.2.1 hsz) (hpA.2.2.2.2.1 hsz) fun hx ha =>
      out_bytes_unique_toNat 4 hpX.2.1 hpA.2.1
        ((hpX.2.2.2.2.2 hx hsz).2.1.trans (hpA.2.2.2.2.2 ha hsz).2.1.symm)

end DualArchFe64Cert

end

end LeanQbe.T.Examples.FiatCrypto.Curve25519
