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
   `fe44CarryProc`).
2. `DualArchFe44Cert`: arch-parametric dual-architecture (`x86-64` & `AArch64`) `Realization`
   certificate bundle proving dual-arch `CodeImage.Spec` and unconditional byte-for-byte
   cross-architecture agreement (`obsX = obsA`) across operations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Poly1305

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Secp256k1

/-! ## 1. Byte-Buffer Wrapper Kernels (`fe44_*_limbs`, 24-Byte Buffers) -/

@[expose] public section

/-- Generic binary 3-limb byte-buffer wrapper checking `alen = 24`, `blen = 24`, and
per-limb input upper bounds `his`, then calling `callee(out, pa, pb)`. -/
def fe44BinLimbsBody (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm 24#64, ())) fun (oka, ()) =>
    .jnz (.var oka)
      (.let_ (Op.mk (OpCode.eq i64) (.var blen, .imm 24#64, ())) fun (okb, ()) =>
       .jnz (.var okb)
         (loadNK 3 pa fun xs =>
          checkLimbsBoundsK his xs fun ba =>
          .jnz (.var ba)
            (loadNK 3 pb fun ys =>
             checkLimbsBoundsK his ys fun bb =>
             .jnz (.var bb)
               (fe52CallVoid3K callee out pa pb (.ret (.imm 1#64, ())))
               (.ret (.imm 0#64, ())))
            (.ret (.imm 0#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic unary 3-limb byte-buffer wrapper checking `alen = 24` and per-limb input
upper bounds `his`, then calling `callee(out, pa)`. -/
def fe44UnaryLimbsBody (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm 24#64, ())) fun (oka, ()) =>
    .jnz (.var oka)
      (loadNK 3 pa fun xs =>
       checkLimbsBoundsK his xs fun ba =>
       .jnz (.var ba)
         (fe52CallVoid2K callee out pa (.ret (.imm 1#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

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

/-- Binary 3-limb byte-buffer ABI (`(out, pa, alen, pb, blen) -> rc`, 24-byte output). -/
def fe44Abi : NativeAbi := fiatBinAbi 24

/-- Unary 3-limb byte-buffer ABI (`(out, pa, alen) -> rc`, 24-byte output). -/
def fe44UnaryAbi : NativeAbi := fiatUnaryAbi 24

/-- Binary arena domain for `fe44_{mul,add,sub}_limbs`. -/
def fe44Dom : NativeDom := fiatBinDom 24

/-- Unary arena domain for `fe44_{sqr,carry}_limbs`. -/
def fe44UnaryDom : NativeDom := fiatUnaryDom 24

/-- Generic postcondition shape for binary 3-limb byte-buffer kernels. -/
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

/-- Generic postcondition shape for unary 3-limb byte-buffer kernels. -/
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
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · simpa [fe44OfBVList, h0] using hall 0 (by simp)
    · simpa [fe44OfBVList, h1] using hall 1 (by simp)
    · simpa [fe44OfBVList, h2] using hall 2 (by simp)
  · rintro ⟨a0, a1, a2⟩ i hi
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
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · simpa [fe44OfBVList, h0] using hall 0 (by simp)
    · simpa [fe44OfBVList, h1] using hall 1 (by simp)
    · simpa [fe44OfBVList, h2] using hall 2 (by simp)
  · rintro ⟨a0, a1, a2⟩ i hi
    match i, hi with
    | 0, _ => simpa [fe44OfBVList, h0] using a0
    | 1, _ => simpa [fe44OfBVList, h1] using a1
    | 2, _ => simpa [fe44OfBVList, h2] using a2

private theorem fe44BinLimbs_wp (Γ : Env) (callee : Sym)
    (his : List (BitVec 64)) (hhisLen : his.length = 3)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 3),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 3 (fun as bs => InPred as ∧ InPred bs) Rel args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, fe44BinLimbsEnvSpec InPred Rel args m Q X →
      Func.wp Γ (fe44BinLimbsBody callee his) args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, fe44BinLimbsBody]
  t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 24 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 24 := (bv64_ofNat_eq_iff hle1 (by decide)).mp hokb
      have hAtA := eq_At_to_array64_n (p := pa) 3 (by decide) hlen0
      have hAtB := eq_At_to_array64_n (p := pb) 3 (by decide) hlen1
      let out0 : List (BitVec 64) := List.replicate 3 0#64
      have hout0 : out0.length = 3 := List.length_replicate
      have hAtOut : Eq ((List.replicate 24 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
      have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 3 in0) ⋆
          array64 pb (decodeLimbs64 3 in1) ⋆ R) m := by
        rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      have hdecA := decodeLimbs64_length 3 in0
      have hdecB := decodeLimbs64_length 3 in1
      refine loadNK_spec hdecA
        (R := array64 out out0 ⋆ array64 pb (decodeLimbs64 3 in1) ⋆ R) (sep_ac hm') ?_
      refine checkLimbsBoundsK_spec his _ _ (by omega) fun ba hba => ?_
      t_wp_unfold
      refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
      · have hboundA : InPred (decodeLimbs64 3 in0) := (hPred _ hdecA).mp (hba.mp hbaT)
        refine loadNK_spec hdecB
          (R := array64 out out0 ⋆ array64 pa (decodeLimbs64 3 in0) ⋆ R) (sep_ac hm') ?_
        refine checkLimbsBoundsK_spec his _ _ (by omega) fun bb hbb => ?_
        t_wp_unfold
        refine ⟨fun hbbT => ?_, fun hbbF => ?_⟩
        · have hboundB : InPred (decodeLimbs64 3 in1) := (hPred _ hdecB).mp (hbb.mp hbbT)
          dsimp only [fe52CallVoid3K, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, pb, ()) m _ _
            ⟨decodeLimbs64 3 in0, decodeLimbs64 3 in1, out0, R,
              hdecA, hdecB, hout0, ⟨hboundA, hboundB⟩, hm', fun rs m' hrs hrel hm'' => ?_⟩,
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [← hAtRs, hAtA, hAtB]; exact sep_ac hm''
          have hdec : decodeLimbs64 3 (bytes64 rs) = rs := by
            simpa [hrs] using decodeLimbs64_bytes64 rs
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            (fun h => absurd h (by decide))
            ⟨fun _ => ⟨hlen0, hlen1, hboundA, hboundB⟩, fun _ => rfl⟩
            (fun _ => hdec.symm ▸ hrel) hmOut
        · have hnb : ¬ InPred (decodeLimbs64 3 in1) := by
            intro h; have h1 := hbb.mpr ((hPred _ hdecB).mpr h)
            rw [hbbF] at h1; exact Bool.false_ne_true h1
          exact hQ 0#64 (List.replicate 24 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hnb⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have hna : ¬ InPred (decodeLimbs64 3 in0) := by
          intro h; have h1 := hba.mpr ((hPred _ hdecA).mpr h)
          rw [hbaF] at h1; exact Bool.false_ne_true h1
        exact hQ 0#64 (List.replicate 24 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h hna⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 24 := fun h => hokb ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
      exact hQ 0#64 (List.replicate 24 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 24 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 24 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem fe44UnaryLimbs_wp (Γ : Env) (callee : Sym)
    (his : List (BitVec 64)) (hhisLen : his.length = 3)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 3),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 3 InPred Rel args m Q X →
      Γ callee [i64, i64] [] args m Q X) :
    ∀ args m Q X, fe44UnaryLimbsEnvSpec InPred Rel args m Q X →
      Func.wp Γ (fe44UnaryLimbsBody callee his) args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, rfl, hQ⟩
  dsimp only [Func.wp, fe44UnaryLimbsBody]
  t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 24 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    have hAtA := eq_At_to_array64_n (p := pa) 3 (by decide) hlen0
    let out0 : List (BitVec 64) := List.replicate 3 0#64
    have hout0 : out0.length = 3 := List.length_replicate
    have hAtOut : Eq ((List.replicate 24 0).At out) = array64 out out0 := by
      rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
    have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 3 in0) ⋆ R) m := by
      rw [← hAtA, ← hAtOut]; exact sep_ac hm
    have hdecA := decodeLimbs64_length 3 in0
    refine loadNK_spec hdecA (R := array64 out out0 ⋆ R) (sep_ac hm') ?_
    refine checkLimbsBoundsK_spec his _ _ (by omega) fun ba hba => ?_
    t_wp_unfold
    refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
    · have hboundA : InPred (decodeLimbs64 3 in0) := (hPred _ hdecA).mp (hba.mp hbaT)
      dsimp only [fe52CallVoid2K, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, ()) m _ _
        ⟨decodeLimbs64 3 in0, out0, R, hdecA, hout0, hboundA, hm', fun rs m' hrs hrel hm'' => ?_⟩,
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ R) m' := by
        rw [← hAtRs, hAtA]; exact sep_ac hm''
      have hdec : decodeLimbs64 3 (bytes64 rs) = rs := by
        simpa [hrs] using decodeLimbs64_bytes64 rs
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        (fun h => absurd h (by decide))
        ⟨fun _ => ⟨hlen0, hboundA⟩, fun _ => rfl⟩
        (fun _ => hdec.symm ▸ hrel) hmOut
    · have hna : ¬ InPred (decodeLimbs64 3 in0) := by
        intro h; have h1 := hba.mpr ((hPred _ hdecA).mpr h)
        rw [hbaF] at h1; exact Bool.false_ne_true h1
      exact hQ 0#64 (List.replicate 24 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hna⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 24 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 24 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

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
      · exact fe44BinLimbs_wp fe44NativeEnv "fe44_mul" fe44LooseHisBV rfl Fe44LooseBV
          (fun _ hlen => fe44LooseBounds_iff hlen) fe44MulRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fe44UnaryLimbs_wp fe44NativeEnv "fe44_sqr" fe44LooseHisBV rfl Fe44LooseBV
          (fun _ hlen => fe44LooseBounds_iff hlen) fe44SqrRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fe44BinLimbs_wp fe44NativeEnv "fe44_add" fe44TightHisBV rfl Fe44TightBV
          (fun _ hlen => fe44TightBounds_iff hlen) fe44AddRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fe44BinLimbs_wp fe44NativeEnv "fe44_sub" fe44TightHisBV rfl Fe44TightBV
          (fun _ hlen => fe44TightBounds_iff hlen) fe44SubRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fe44UnaryLimbs_wp fe44NativeEnv "fe44_carry" fe44LooseHisBV rfl Fe44LooseBV
          (fun _ hlen => fe44LooseBounds_iff hlen) fe44CarryRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc)

end

/-- Closed arch-free QBE unit containing all 5 Poly1305 3×44 kernels and wrappers. -/
@[expose] public def fe44Unit : QbeUnit :=
  ⟨fe44NativeMod, fe44NativeEnv, fe44NativeMod_ok⟩

public section

private theorem fe44Bin_callSpec (callee innerCallee : Sym) (fn : Fn)
    (his : List (BitVec 64)) (hhisLen : his.length = 3)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 3),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hsig : fn = ⟨callee, [i64, i64, i64, i64, i64], [i64], fe44BinLimbsBody innerCallee his⟩)
    (hmem : fn ∈ fe44NativeMod.fns)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 3 (fun as bs => InPred as ∧ InPred bs) Rel args m Q X →
      fe44NativeEnv innerCallee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec fe44Unit callee fe44Abi fe44Dom (fe44BinPost InPred Rel) := by
  have hmem' : (⟨callee, nativeSig fe44Abi.args.toList, [i64],
      fe44BinLimbsBody innerCallee his⟩ : Fn) ∈ fe44Unit.mod.fns := by
    change ⟨callee, [i64, i64, i64, i64, i64], [i64],
      fe44BinLimbsBody innerCallee his⟩ ∈ fe44NativeMod.fns
    exact hsig ▸ hmem
  refine ⟨fe44BinLimbsBody innerCallee his, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine fe44BinLimbs_wp fe44NativeEnv innerCallee his hhisLen InPred hPred Rel hCallee _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 hzero hiff hrel hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 24)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' :
        (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' :=
      sep_ac hmOut
    have hr := arenaReadsOuts_single_at (b := b2) (by rw [hlen]; decide) hmOut'
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [fe44Abi, fiatBinAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, hzero, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, _, _⟩ := hiff.mp hrc
      rw [← hb0, ← hb1]
      exact ⟨h1, h2, hrel hrc⟩⟩

private theorem fe44Unary_callSpec (callee innerCallee : Sym) (fn : Fn)
    (his : List (BitVec 64)) (hhisLen : his.length = 3)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 3),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hsig : fn = ⟨callee, [i64, i64, i64], [i64], fe44UnaryLimbsBody innerCallee his⟩)
    (hmem : fn ∈ fe44NativeMod.fns)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 3 InPred Rel args m Q X →
      fe44NativeEnv innerCallee [i64, i64] [] args m Q X) :
    QbeCallSpec fe44Unit callee fe44UnaryAbi fe44UnaryDom (fe44UnaryPost InPred Rel) := by
  have hmem' : (⟨callee, nativeSig fe44UnaryAbi.args.toList, [i64],
      fe44UnaryLimbsBody innerCallee his⟩ : Fn) ∈ fe44Unit.mod.fns := by
    change ⟨callee, [i64, i64, i64], [i64],
      fe44UnaryLimbsBody innerCallee his⟩ ∈ fe44NativeMod.fns
    exact hsig ▸ hmem
  refine ⟨fe44UnaryLimbsBody innerCallee his, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, inRest, p1, b1, rfl, rfl, hlen0, ⟨_, hb0⟩, _, hm'⟩ :=
    arena_unpack_1_1 hdom hin hscr hm
  refine fe44UnaryLimbs_wp fe44NativeEnv innerCallee his hhisLen InPred hPred Rel hCallee _ m _ _
    ⟨b0, arenaMem inRest, hlen0, hm', rfl,
      fun rc outBs m' hlen h01 hzero hiff hrel hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p1, b1)] #[(0, 24)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some] at hmOut
    have hmOut' : (Eq (outBs.At p1) ⋆ (Eq (b0.At p0) ⋆ arenaMem inRest)) m' := sep_ac hmOut
    have hr := arenaReadsOuts_single_at (b := b1) (by rw [hlen]; decide) hmOut'
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [fe44UnaryAbi, fiatUnaryAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, hzero, fun _ => by rw [← hb0]; exact hiff,
    fun hrc _ => by
      have ⟨h1, _⟩ := hiff.mp hrc
      rw [← hb0]
      exact ⟨h1, hrel hrc⟩⟩

theorem fe44Mul_callSpec :
    QbeCallSpec fe44Unit "fe44_mul_limbs" fe44Abi fe44Dom fe44MulPost :=
  fe44Bin_callSpec "fe44_mul_limbs" "fe44_mul" fe44MulLimbsFn fe44LooseHisBV rfl Fe44LooseBV
    (fun _ hlen => fe44LooseBounds_iff hlen) fe44MulRel rfl (by simp [fe44NativeMod])
    (fun _ _ _ _ h => Or.inl h)

theorem fe44Sqr_callSpec :
    QbeCallSpec fe44Unit "fe44_sqr_limbs" fe44UnaryAbi fe44UnaryDom fe44SqrPost :=
  fe44Unary_callSpec "fe44_sqr_limbs" "fe44_sqr" fe44SqrLimbsFn fe44LooseHisBV rfl Fe44LooseBV
    (fun _ hlen => fe44LooseBounds_iff hlen) fe44SqrRel rfl (by simp [fe44NativeMod])
    (fun _ _ _ _ h => Or.inl h)

theorem fe44Add_callSpec :
    QbeCallSpec fe44Unit "fe44_add_limbs" fe44Abi fe44Dom fe44AddPost :=
  fe44Bin_callSpec "fe44_add_limbs" "fe44_add" fe44AddLimbsFn fe44TightHisBV rfl Fe44TightBV
    (fun _ hlen => fe44TightBounds_iff hlen) fe44AddRel rfl (by simp [fe44NativeMod])
    (fun _ _ _ _ h => Or.inl h)

theorem fe44Sub_callSpec :
    QbeCallSpec fe44Unit "fe44_sub_limbs" fe44Abi fe44Dom fe44SubPost :=
  fe44Bin_callSpec "fe44_sub_limbs" "fe44_sub" fe44SubLimbsFn fe44TightHisBV rfl Fe44TightBV
    (fun _ hlen => fe44TightBounds_iff hlen) fe44SubRel rfl (by simp [fe44NativeMod])
    (fun _ _ _ _ h => Or.inl h)

theorem fe44Carry_callSpec :
    QbeCallSpec fe44Unit "fe44_carry_limbs" fe44UnaryAbi fe44UnaryDom fe44CarryPost :=
  fe44Unary_callSpec "fe44_carry_limbs" "fe44_carry" fe44CarryLimbsFn fe44LooseHisBV rfl
    Fe44LooseBV (fun _ hlen => fe44LooseBounds_iff hlen) fe44CarryRel rfl (by simp [fe44NativeMod])
    (fun _ _ _ _ h => Or.inl h)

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

/-- Dual-architecture host-free `byteSem` certificate bundle pairing an `x86-64` realization
(`x64Sem.arch = .x86_64`) and an `AArch64` realization (`arm64Sem.arch = .aarch64`) of
`fe44Unit` (`fe44_{mul,sqr,add,sub,carry}_limbs`). -/
structure DualArchFe44Cert (x64Sem arm64Sem : NativeSem) where
  hx64Arch   : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real    : Realization x64Sem fe44Unit
  arm64Real  : Realization arm64Sem fe44Unit
  hx64Mul    : "fe44_mul_limbs" ∈ x64Real.exports
  hx64Sqr    : "fe44_sqr_limbs" ∈ x64Real.exports
  hx64Add    : "fe44_add_limbs" ∈ x64Real.exports
  hx64Sub    : "fe44_sub_limbs" ∈ x64Real.exports
  hx64Carry  : "fe44_carry_limbs" ∈ x64Real.exports
  harmMul    : "fe44_mul_limbs" ∈ arm64Real.exports
  harmSqr    : "fe44_sqr_limbs" ∈ arm64Real.exports
  harmAdd    : "fe44_add_limbs" ∈ arm64Real.exports
  harmSub    : "fe44_sub_limbs" ∈ arm64Real.exports
  harmCarry  : "fe44_carry_limbs" ∈ arm64Real.exports

end

public section

/-- Domain admission for any two 24-byte `SizedBytes` inputs (`fe44Dom`). -/
theorem fe44Dom_sized24 (a b : Nat) :
    fe44Dom (sizedInputs #[SizedBytes.ofNat 24 a, SizedBytes.ofNat 24 b]) = true :=
  fiatBinDom_sized 24 24 (SizedBytes.ofNat 24 a) (SizedBytes.ofNat 24 b) rfl rfl (by decide)

/-- Domain admission for any single 24-byte `SizedBytes` input (`fe44UnaryDom`). -/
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

private theorem array_size1_eq' {α : Type} [Inhabited α] {a b : Array α}
    (ha : a.size = 1) (hb : b.size = 1) (h0 : a[0]! = b[0]!) : a = b := by
  rcases a with ⟨la⟩; rcases b with ⟨lb⟩
  rcases la with _ | ⟨x, _ | _⟩ <;> simp at ha
  rcases lb with _ | ⟨y, _ | _⟩ <;> simp at hb
  have hx : (#[x])[0]! = x := rfl
  have hy : (#[y])[0]! = y := rfl
  rw [hx, hy] at h0
  rw [h0]

namespace DualArchFe44Cert

theorem mul_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44Dom "fe44_mul_limbs" fe44Abi fe44MulPost ∧
    C.arm64Real.image.Spec arm64Sem fe44Dom "fe44_mul_limbs" fe44Abi fe44MulPost :=
  ⟨C.x64Real.lift C.hx64Mul fe44Mul_callSpec, C.arm64Real.lift C.harmMul fe44Mul_callSpec⟩

theorem sqr_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44UnaryDom "fe44_sqr_limbs" fe44UnaryAbi fe44SqrPost ∧
    C.arm64Real.image.Spec arm64Sem fe44UnaryDom "fe44_sqr_limbs" fe44UnaryAbi fe44SqrPost :=
  ⟨C.x64Real.lift C.hx64Sqr fe44Sqr_callSpec, C.arm64Real.lift C.harmSqr fe44Sqr_callSpec⟩

theorem add_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44Dom "fe44_add_limbs" fe44Abi fe44AddPost ∧
    C.arm64Real.image.Spec arm64Sem fe44Dom "fe44_add_limbs" fe44Abi fe44AddPost :=
  ⟨C.x64Real.lift C.hx64Add fe44Add_callSpec, C.arm64Real.lift C.harmAdd fe44Add_callSpec⟩

theorem sub_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44Dom "fe44_sub_limbs" fe44Abi fe44SubPost ∧
    C.arm64Real.image.Spec arm64Sem fe44Dom "fe44_sub_limbs" fe44Abi fe44SubPost :=
  ⟨C.x64Real.lift C.hx64Sub fe44Sub_callSpec, C.arm64Real.lift C.harmSub fe44Sub_callSpec⟩

theorem carry_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe44UnaryDom "fe44_carry_limbs" fe44UnaryAbi fe44CarryPost ∧
    C.arm64Real.image.Spec arm64Sem fe44UnaryDom "fe44_carry_limbs" fe44UnaryAbi fe44CarryPost :=
  ⟨C.x64Real.lift C.hx64Carry fe44Carry_callSpec, C.arm64Real.lift C.harmCarry fe44Carry_callSpec⟩

/-- Byte-for-byte cross-architecture agreement for `fe44_mul_limbs` on x86-64 vs AArch64. -/
theorem mul_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe44Dom ins = true) (hsz : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe44_mul_limbs" fe44Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe44_mul_limbs" fe44Abi ins obsA) :
    obsX = obsA := by
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := fe44MulProc) (ins := ins) C.hx64Mul hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := fe44MulProc) (ins := ins) C.harmMul hdom hrA)
  rcases hpX with ⟨hszX, hlenX, h01X, hzeroX, hiffX, hrelX⟩
  rcases hpA with ⟨hszA, hlenA, h01A, hzeroA, hiffA, hrelA⟩
  have hrcEq : obsX.rc = obsA.rc := by
    rcases h01X with hx0 | hx1 <;> rcases h01A with ha0 | ha1
    · rw [hx0, ha0]
    · exact absurd ((hiffX hsz).mpr ((hiffA hsz).mp ha1)) (by rw [hx0]; decide)
    · exact absurd ((hiffA hsz).mpr ((hiffX hsz).mp hx1)) (by rw [ha0]; decide)
    · rw [hx1, ha1]
  have hout0 : obsX.outs[0]! = obsA.outs[0]! := by
    rcases h01X with hx0 | hx1
    · rw [hzeroX hx0, hzeroA (hrcEq ▸ hx0)]
    · have rX := (hrelX hx1 hsz).2.2.1
      have rA := (hrelA (hrcEq ▸ hx1) hsz).2.2.1
      exact fe44_bytes_eq_of_fe44_eq hlenX hlenA (rX.trans rA.symm)
  cases obsX; cases obsA
  simp only at hszX hszA hrcEq hout0 ⊢
  subst hrcEq
  congr 1
  exact array_size1_eq' hszX hszA hout0

/-- Byte-for-byte cross-architecture agreement for `fe44_sqr_limbs` on x86-64 vs AArch64. -/
theorem sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe44Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe44UnaryDom ins = true) (hsz : 0 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe44_sqr_limbs" fe44UnaryAbi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe44_sqr_limbs" fe44UnaryAbi ins obsA) :
    obsX = obsA := by
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := fe44SqrProc) (ins := ins) C.hx64Sqr hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := fe44SqrProc) (ins := ins) C.harmSqr hdom hrA)
  rcases hpX with ⟨hszX, hlenX, h01X, hzeroX, hiffX, hrelX⟩
  rcases hpA with ⟨hszA, hlenA, h01A, hzeroA, hiffA, hrelA⟩
  have hrcEq : obsX.rc = obsA.rc := by
    rcases h01X with hx0 | hx1 <;> rcases h01A with ha0 | ha1
    · rw [hx0, ha0]
    · exact absurd ((hiffX hsz).mpr ((hiffA hsz).mp ha1)) (by rw [hx0]; decide)
    · exact absurd ((hiffA hsz).mpr ((hiffX hsz).mp hx1)) (by rw [ha0]; decide)
    · rw [hx1, ha1]
  have hout0 : obsX.outs[0]! = obsA.outs[0]! := by
    rcases h01X with hx0 | hx1
    · rw [hzeroX hx0, hzeroA (hrcEq ▸ hx0)]
    · have rX := (hrelX hx1 hsz).2.1
      have rA := (hrelA (hrcEq ▸ hx1) hsz).2.1
      exact fe44_bytes_eq_of_fe44_eq hlenX hlenA (rX.trans rA.symm)
  cases obsX; cases obsA
  simp only at hszX hszA hrcEq hout0 ⊢
  subst hrcEq
  congr 1
  exact array_size1_eq' hszX hszA hout0

end DualArchFe44Cert

end

end LeanQbe.T.Examples.FiatCrypto.Poly1305
