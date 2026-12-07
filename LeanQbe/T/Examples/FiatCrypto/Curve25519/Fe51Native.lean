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
arch-free `QbeUnit` (`fe51Unit`) and five `NativeProc` entries (`<= std3`, `0` Amd64/Arm64 imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Byte-Buffer Wrapper Kernels (`fe51_*_limbs`) -/

@[expose] public def callVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, Arg.var c, ())
    (fun _ => k)

@[expose] public def callVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, ())
    (fun _ => k)

/-- Generic binary 5-limb byte-buffer wrapper checking `alen = 40`, `blen = 40`, and
per-limb input upper bound `≤ inHi`, then calling `callee(out, pa, pb)`. -/
@[expose] public def fe51BinLimbsBody (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm 40#64, ())) fun (oka, ()) =>
    .jnz (.var oka)
      (.let_ (Op.mk (OpCode.eq i64) (.var blen, .imm 40#64, ())) fun (okb, ()) =>
       .jnz (.var okb)
         (loadNK 5 pa fun xs =>
          checkLimbsLeK inHi xs fun ba =>
          .jnz (.var ba)
            (loadNK 5 pb fun ys =>
             checkLimbsLeK inHi ys fun bb =>
             .jnz (.var bb)
               (callVoid3K callee out pa pb (.ret (.imm 1#64, ())))
               (.ret (.imm 0#64, ())))
            (.ret (.imm 0#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic unary 5-limb byte-buffer wrapper checking `alen = 40` and per-limb input
upper bound `≤ inHi`, then calling `callee(out, pa)`. -/
@[expose] public def fe51UnaryLimbsBody (callee : Sym) (inHi : BitVec 64) :
    Func [i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm 40#64, ())) fun (oka, ()) =>
    .jnz (.var oka)
      (loadNK 5 pa fun xs =>
       checkLimbsLeK inHi xs fun ba =>
       .jnz (.var ba)
         (callVoid2K callee out pa (.ret (.imm 1#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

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

/-- Complete 10-function QBE module (5 core 5×51 kernels + 5 byte-buffer `*_limbs` entries). -/
@[expose] public def fe51NativeMod : Module :=
  ⟨[fe51MulFn, fe51SqrFn, fe51AddFn, fe51SubFn, fe51CarryFn,
    fe51MulLimbsFn, fe51SqrLimbsFn, fe51AddLimbsFn, fe51SubLimbsFn, fe51CarryLimbsFn], [], []⟩

/-! ## 2. Byte-Buffer ABIs, Domains & Postconditions -/

/-- Binary 5-limb byte-buffer ABI (`(out, pa, alen, pb, blen) -> rc`, 40-byte output). -/
@[expose] public def fe51Abi : NativeAbi := fiatBinAbi 40

/-- Unary 5-limb byte-buffer ABI (`(out, pa, alen) -> rc`, 40-byte output). -/
@[expose] public def fe51UnaryAbi : NativeAbi := fiatUnaryAbi 40

/-- Binary arena domain for `fe51_{mul,add,sub}_limbs`. -/
@[expose] public def fe51Dom : NativeDom := fiatBinDom 40

/-- Unary arena domain for `fe51_{sqr,carry}_limbs`. -/
@[expose] public def fe51UnaryDom : NativeDom := fiatUnaryDom 40

/-- Generic postcondition shape for binary 5-limb byte-buffer kernels. -/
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

/-- Generic postcondition shape for unary 5-limb byte-buffer kernels. -/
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
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, fe51BinLimbsBody]
  t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 40 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 40 := (bv64_ofNat_eq_iff hle1 (by decide)).mp hokb
      have hAtA := eq_At_to_array64_n (p := pa) 5 (by decide) hlen0
      have hAtB := eq_At_to_array64_n (p := pb) 5 (by decide) hlen1
      let out0 : List (BitVec 64) := List.replicate 5 0#64
      have hout0 : out0.length = 5 := List.length_replicate
      have hAtOut : Eq ((List.replicate 40 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
      have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 5 in0) ⋆
          array64 pb (decodeLimbs64 5 in1) ⋆ R) m := by
        rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      refine loadNK_spec (decodeLimbs64_length 5 in0)
        (R := array64 out out0 ⋆ array64 pb (decodeLimbs64 5 in1) ⋆ R) (sep_ac hm') ?_
      refine checkLimbsLeK_spec inHiBV _ _ fun ba hba => ?_
      t_wp_unfold
      refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
      · have hboundA : ∀ x ∈ decodeLimbs64 5 in0, x.toNat ≤ inHi :=
          hinBV ▸ (hba.mp hbaT)
        refine loadNK_spec (decodeLimbs64_length 5 in1)
          (R := array64 out out0 ⋆ array64 pa (decodeLimbs64 5 in0) ⋆ R) (sep_ac hm') ?_
        refine checkLimbsLeK_spec inHiBV _ _ fun bb hbb => ?_
        t_wp_unfold
        refine ⟨fun hbbT => ?_, fun hbbF => ?_⟩
        · have hboundB : ∀ x ∈ decodeLimbs64 5 in1, x.toNat ≤ inHi :=
            hinBV ▸ (hbb.mp hbbT)
          dsimp only [callVoid3K, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, pb, ()) m _ _
            ⟨decodeLimbs64 5 in0, decodeLimbs64 5 in1, out0, R,
              decodeLimbs64_length 5 in0, decodeLimbs64_length 5 in1, hout0,
              ⟨hboundA, hboundB⟩, hm', fun rs m' hrs hrel hm'' => ?_⟩,
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [← hAtRs, hAtA, hAtB]; exact sep_ac hm''
          have hdec : decodeLimbs64 5 (bytes64 rs) = rs := by
            simpa [hrs] using decodeLimbs64_bytes64 rs
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            ⟨fun _ => ⟨hlen0, hlen1, hboundA, hboundB⟩, fun _ => rfl⟩
            (fun _ => hdec.symm ▸ hrel) hmOut
        · have hnb : ¬ (∀ x ∈ decodeLimbs64 5 in1, x.toNat ≤ inHi) := by
            intro h; have h1 := hbb.mpr (hinBV.symm ▸ h)
            rw [hbbF] at h1; exact Bool.false_ne_true h1
          exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hnb⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have hna : ¬ (∀ x ∈ decodeLimbs64 5 in0, x.toNat ≤ inHi) := by
          intro h; have h1 := hba.mpr (hinBV.symm ▸ h); rw [hbaF] at h1; exact Bool.false_ne_true h1
        exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h hna⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 40 := fun h => hokb ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
      exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 40 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem fe51UnaryLimbs_wp (Γ : Env) (callee : Sym) (inHi : Nat) (inHiBV : BitVec 64)
    (hinBV : inHiBV.toNat = inHi)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 5 (fun as => ∀ x ∈ as, x.toNat ≤ inHi) Rel args m Q X →
      Γ callee [i64, i64] [] args m Q X) :
    ∀ args m Q X, fe51UnaryLimbsEnvSpec inHi Rel args m Q X →
      Func.wp Γ (fe51UnaryLimbsBody callee inHiBV) args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, rfl, hQ⟩
  dsimp only [Func.wp, fe51UnaryLimbsBody]
  t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 40 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    have hAtA := eq_At_to_array64_n (p := pa) 5 (by decide) hlen0
    let out0 : List (BitVec 64) := List.replicate 5 0#64
    have hout0 : out0.length = 5 := List.length_replicate
    have hAtOut : Eq ((List.replicate 40 0).At out) = array64 out out0 := by
      rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
    have hm' : (array64 out out0 ⋆ array64 pa (decodeLimbs64 5 in0) ⋆ R) m := by
      rw [← hAtA, ← hAtOut]; exact sep_ac hm
    refine loadNK_spec (decodeLimbs64_length 5 in0)
      (R := array64 out out0 ⋆ R) (sep_ac hm') ?_
    refine checkLimbsLeK_spec inHiBV _ _ fun ba hba => ?_
    t_wp_unfold
    refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
    · have hboundA : ∀ x ∈ decodeLimbs64 5 in0, x.toNat ≤ inHi :=
        hinBV ▸ (hba.mp hbaT)
      dsimp only [callVoid2K, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, ()) m _ _
        ⟨decodeLimbs64 5 in0, out0, R, decodeLimbs64_length 5 in0, hout0,
          hboundA, hm', fun rs m' hrs hrel hm'' => ?_⟩,
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ R) m' := by
        rw [← hAtRs, hAtA]; exact sep_ac hm''
      have hdec : decodeLimbs64 5 (bytes64 rs) = rs := by
        simpa [hrs] using decodeLimbs64_bytes64 rs
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        ⟨fun _ => ⟨hlen0, hboundA⟩, fun _ => rfl⟩
        (fun _ => hdec.symm ▸ hrel) hmOut
    · have hna : ¬ (∀ x ∈ decodeLimbs64 5 in0, x.toNat ≤ inHi) := by
        intro h; have h1 := hba.mpr (hinBV.symm ▸ h); rw [hbaF] at h1; exact Bool.false_ne_true h1
      exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hna⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 40 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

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

/-! ## 4. `QbeCallSpec` Proofs & Exported `NativeProc`s -/

private theorem fe51Bin_callSpec (callee innerCallee : Sym) (fn : Fn)
    (inHi : Nat) (inHiBV : BitVec 64) (hinBV : inHiBV.toNat = inHi)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hsig : fn = ⟨callee, [i64, i64, i64, i64, i64], [i64], fe51BinLimbsBody innerCallee inHiBV⟩)
    (hmem : fn ∈ fe51NativeMod.fns)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 5
        (fun as bs => (∀ x ∈ as, x.toNat ≤ inHi) ∧ (∀ x ∈ bs, x.toNat ≤ inHi)) Rel args m Q X →
      fe51NativeEnv innerCallee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec fe51Unit callee fe51Abi fe51Dom (fe51BinPost inHi Rel) := by
  have hmem' : (⟨callee, nativeSig fe51Abi.args.toList, [i64],
      fe51BinLimbsBody innerCallee inHiBV⟩ : Fn) ∈ fe51Unit.mod.fns := by
    change ⟨callee, [i64, i64, i64, i64, i64], [i64],
      fe51BinLimbsBody innerCallee inHiBV⟩ ∈ fe51NativeMod.fns
    exact hsig ▸ hmem
  refine ⟨fe51BinLimbsBody innerCallee inHiBV, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨hinsLen, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine fe51BinLimbs_wp fe51NativeEnv innerCallee inHi inHiBV hinBV Rel hCallee _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 hiff hrel hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 40)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' :
        (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' :=
      sep_ac hmOut
    have hr := arenaReadsOuts_single_at (b := b2) (by rw [hlen]; decide) hmOut'
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [fe51Abi, fiatBinAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, _, _⟩ := hiff.mp hrc
      rw [← hb0, ← hb1]
      exact ⟨h1, h2, hrel hrc⟩⟩

private theorem fe51Unary_callSpec (callee innerCallee : Sym) (fn : Fn)
    (inHi : Nat) (inHiBV : BitVec 64) (hinBV : inHiBV.toNat = inHi)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hsig : fn = ⟨callee, [i64, i64, i64], [i64], fe51UnaryLimbsBody innerCallee inHiBV⟩)
    (hmem : fn ∈ fe51NativeMod.fns)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 5 (fun as => ∀ x ∈ as, x.toNat ≤ inHi) Rel args m Q X →
      fe51NativeEnv innerCallee [i64, i64] [] args m Q X) :
    QbeCallSpec fe51Unit callee fe51UnaryAbi fe51UnaryDom (fe51UnaryPost inHi Rel) := by
  have hmem' : (⟨callee, nativeSig fe51UnaryAbi.args.toList, [i64],
      fe51UnaryLimbsBody innerCallee inHiBV⟩ : Fn) ∈ fe51Unit.mod.fns := by
    change ⟨callee, [i64, i64, i64], [i64],
      fe51UnaryLimbsBody innerCallee inHiBV⟩ ∈ fe51NativeMod.fns
    exact hsig ▸ hmem
  refine ⟨fe51UnaryLimbsBody innerCallee inHiBV, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, inRest, p1, b1, rfl, rfl, hlen0, ⟨hinsLen, hb0⟩, _, hm'⟩ :=
    arena_unpack_1_1 hdom hin hscr hm
  refine fe51UnaryLimbs_wp fe51NativeEnv innerCallee inHi inHiBV hinBV Rel hCallee _ m _ _
    ⟨b0, arenaMem inRest, hlen0, hm', rfl,
      fun rc outBs m' hlen h01 hiff hrel hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p1, b1)] #[(0, 40)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some] at hmOut
    have hmOut' : (Eq (outBs.At p1) ⋆ (Eq (b0.At p0) ⋆ arenaMem inRest)) m' := sep_ac hmOut
    have hr := arenaReadsOuts_single_at (b := b1) (by rw [hlen]; decide) hmOut'
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [fe51UnaryAbi, fiatUnaryAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, fun _ => by rw [← hb0]; exact hiff,
    fun hrc _ => by
      have ⟨h1, _⟩ := hiff.mp hrc
      rw [← hb0]
      exact ⟨h1, hrel hrc⟩⟩

public theorem fe51Mul_callSpec :
    QbeCallSpec fe51Unit "fe51_mul_limbs" fe51Abi fe51Dom fe51MulPost :=
  fe51Bin_callSpec "fe51_mul_limbs" "fe51_mul" fe51MulLimbsFn fe51LooseHi fe51LooseHiBV (by decide)
    fe51MulRel rfl (by simp [fe51NativeMod]) (fun _ _ _ _ h => Or.inl h)

public theorem fe51Sqr_callSpec :
    QbeCallSpec fe51Unit "fe51_sqr_limbs" fe51UnaryAbi fe51UnaryDom fe51SqrPost :=
  fe51Unary_callSpec "fe51_sqr_limbs" "fe51_sqr" fe51SqrLimbsFn fe51LooseHi fe51LooseHiBV
    (by decide) fe51SqrRel rfl (by simp [fe51NativeMod]) (fun _ _ _ _ h => Or.inl h)

public theorem fe51Add_callSpec :
    QbeCallSpec fe51Unit "fe51_add_limbs" fe51Abi fe51Dom fe51AddPost :=
  fe51Bin_callSpec "fe51_add_limbs" "fe51_add" fe51AddLimbsFn fe51TightHi fe51TightHiBV (by decide)
    fe51AddRel rfl (by simp [fe51NativeMod]) (fun _ _ _ _ h => Or.inl h)

public theorem fe51Sub_callSpec :
    QbeCallSpec fe51Unit "fe51_sub_limbs" fe51Abi fe51Dom fe51SubPost :=
  fe51Bin_callSpec "fe51_sub_limbs" "fe51_sub" fe51SubLimbsFn fe51TightHi fe51TightHiBV (by decide)
    fe51SubRel rfl (by simp [fe51NativeMod]) (fun _ _ _ _ h => Or.inl h)

public theorem fe51Carry_callSpec :
    QbeCallSpec fe51Unit "fe51_carry_limbs" fe51UnaryAbi fe51UnaryDom fe51CarryPost :=
  fe51Unary_callSpec "fe51_carry_limbs" "fe51_carry" fe51CarryLimbsFn fe51LooseHi fe51LooseHiBV
    (by decide) fe51CarryRel rfl (by simp [fe51NativeMod]) (fun _ _ _ _ h => Or.inl h)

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

/-- Domain admission for any two 40-byte `SizedBytes` inputs (`fe51Dom`). -/
public theorem fe51Dom_sized40 (a b : Nat) :
    fe51Dom (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) = true :=
  fiatBinDom_sized 40 40 (SizedBytes.ofNat 40 a) (SizedBytes.ofNat 40 b) rfl rfl (by decide)

/-- Domain admission for any single 40-byte `SizedBytes` input (`fe51UnaryDom`). -/
public theorem fe51UnaryDom_sized40 (a : Nat) :
    fe51UnaryDom (sizedInputs #[SizedBytes.ofNat 40 a]) = true :=
  fiatUnaryDom_sized 40 40 (SizedBytes.ofNat 40 a) rfl (by decide)

end LeanQbe.T.Examples.FiatCrypto.Curve25519
