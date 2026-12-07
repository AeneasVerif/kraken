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
   `fe52CarryProc`).
2. `DualArchFe52Cert`: arch-parametric dual-architecture (`x86-64` & `AArch64`) `Realization`
   certificate bundle proving dual-arch `CodeImage.Spec`, DOIT safety flags, and unconditional
   byte-for-byte cross-architecture agreement (`obsX = obsA`) across all 5 operations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Secp256k1

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Per-Limb Upper-Bound Check Combinator (`checkLimbsBoundsK`) -/

@[expose] public section

/-- Branch-free check that each limb `xs[i]` satisfies `xs[i].toNat ≤ his[i].toNat`. -/
def checkLimbsBoundsK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (BitVec 64) → List (V i64) → (V .bool → Expr V L rs) → Expr V L rs
  | [], [], k =>
    .let_ (Op.mk (.copy .bool) (.imm true, ())) fun (t, ()) => k t
  | [hi], [x], k =>
    .let_ (Op.mk (OpCode.ule i64) (.var x, .imm hi, ())) fun (c, ()) => k c
  | hi :: his, x :: rest, k =>
    .let_ (Op.mk (OpCode.ule i64) (.var x, .imm hi, ())) fun (c, ()) =>
    checkLimbsBoundsK his rest fun cRest =>
    .let_ (Op.mk (.and .bool) (.var c, .var cRest, ())) fun (both, ()) => k both
  | _, _, k =>
    .let_ (Op.mk (.copy .bool) (.imm false, ())) fun (f, ()) => k f

/-- Helper calling a 3-pointer void kernel `(out, pa, pb)`. -/
def fe52CallVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, Arg.var c, ())
    (fun _ => k)

/-- Helper calling a 2-pointer void kernel `(out, pa)`. -/
def fe52CallVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (Arg.var a, Arg.var b, ())
    (fun _ => k)

/-- Generic binary 5-limb byte-buffer wrapper checking `alen = 40`, `blen = 40`, and
per-limb input upper bounds `his`, then calling `callee(out, pa, pb)`. -/
def fe52BinLimbsBody (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm 40#64, ())) fun (oka, ()) =>
    .jnz (.var oka)
      (.let_ (Op.mk (OpCode.eq i64) (.var blen, .imm 40#64, ())) fun (okb, ()) =>
       .jnz (.var okb)
         (loadNK 5 pa fun xs =>
          checkLimbsBoundsK his xs fun ba =>
          .jnz (.var ba)
            (loadNK 5 pb fun ys =>
             checkLimbsBoundsK his ys fun bb =>
             .jnz (.var bb)
               (fe52CallVoid3K callee out pa pb (.ret (.imm 1#64, ())))
               (.ret (.imm 0#64, ())))
            (.ret (.imm 0#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

/-- Generic unary 5-limb byte-buffer wrapper checking `alen = 40` and per-limb input
upper bounds `his`, then calling `callee(out, pa)`. -/
def fe52UnaryLimbsBody (callee : Sym) (his : List (BitVec 64)) :
    Func [i64, i64, i64] [i64] :=
  fun {_ _} (out, pa, alen, ()) =>
    .let_ (Op.mk (OpCode.eq i64) (.var alen, .imm 40#64, ())) fun (oka, ()) =>
    .jnz (.var oka)
      (loadNK 5 pa fun xs =>
       checkLimbsBoundsK his xs fun ba =>
       .jnz (.var ba)
         (fe52CallVoid2K callee out pa (.ret (.imm 1#64, ())))
         (.ret (.imm 0#64, ())))
      (.ret (.imm 0#64, ()))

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

/-- Binary 5-limb byte-buffer ABI (`(out, pa, alen, pb, blen) -> rc`, 40-byte output). -/
def fe52Abi : NativeAbi := fiatBinAbi 40

/-- Unary 5-limb byte-buffer ABI (`(out, pa, alen) -> rc`, 40-byte output). -/
def fe52UnaryAbi : NativeAbi := fiatUnaryAbi 40

/-- Binary arena domain for `fe52_{mul,add,sub}_limbs`. -/
def fe52Dom : NativeDom := fiatBinDom 40

/-- Unary arena domain for `fe52_{sqr,carry}_limbs`. -/
def fe52UnaryDom : NativeDom := fiatUnaryDom 40

/-- Generic postcondition shape for binary 5-limb byte-buffer kernels. -/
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

/-- Generic postcondition shape for unary 5-limb byte-buffer kernels. -/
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

/-- Specification of the branch-free per-limb upper-bound checker `checkLimbsBoundsK`. -/
theorem checkLimbsBoundsK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (his xs : List (BitVec 64)) (k : Bool → Expr Val Cont rs) (hlen : his.length = xs.length),
      (∀ b : Bool,
        (b = true ↔ ∀ (i : Nat) (h : i < xs.length),
          xs[i].toNat ≤ (his[i]'(hlen.symm ▸ h)).toNat) →
        wp Γ Q X (k b) m) →
      wp Γ Q X (checkLimbsBoundsK his xs k) m
  | [], [], k, _, hk => by
    unfold checkLimbsBoundsK; t_wp_unfold
    exact hk true (by simp)
  | [hi], [x], k, _, hk => by
    unfold checkLimbsBoundsK; t_wp_unfold
    refine hk (decide (x.toNat ≤ hi.toNat)) ?_
    constructor
    · intro h i hi'; match i, hi' with | 0, _ => exact of_decide_eq_true h
    · intro h; exact decide_eq_true (h 0 (by simp))
  | hi :: hi' :: his, x :: x' :: rest, k, hlen, hk => by
    unfold checkLimbsBoundsK; t_wp_unfold
    refine checkLimbsBoundsK_spec (hi' :: his) (x' :: rest) _
      (by simp only [List.length_cons] at hlen ⊢; omega) fun b hb => ?_
    t_wp_unfold
    refine hk (decide (x.toNat ≤ hi.toNat) && b) ?_
    rw [Bool.and_eq_true, decide_eq_true_eq, hb]
    constructor
    · rintro ⟨hx, hrest⟩ i hiL
      cases i with
      | zero => exact hx
      | succ j => exact hrest j (by simp at hiL ⊢; omega)
    · intro hall
      exact ⟨hall 0 (by simp), fun j hj => hall (j + 1) (by simp at hj ⊢; omega)⟩
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [_], _ :: _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], _, hlen, _ => by simp at hlen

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
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [fe52OfBVList, h0] using hall 0 (by simp)
    · simpa [fe52OfBVList, h1] using hall 1 (by simp)
    · simpa [fe52OfBVList, h2] using hall 2 (by simp)
    · simpa [fe52OfBVList, h3] using hall 3 (by simp)
    · simpa [fe52OfBVList, h4] using hall 4 (by simp)
  · rintro ⟨a0, a1, a2, a3, a4⟩ i hi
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
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [fe52OfBVList, h0] using hall 0 (by simp)
    · simpa [fe52OfBVList, h1] using hall 1 (by simp)
    · simpa [fe52OfBVList, h2] using hall 2 (by simp)
    · simpa [fe52OfBVList, h3] using hall 3 (by simp)
    · simpa [fe52OfBVList, h4] using hall 4 (by simp)
  · rintro ⟨a0, a1, a2, a3, a4⟩ i hi
    match i, hi with
    | 0, _ => simpa [fe52OfBVList, h0] using a0
    | 1, _ => simpa [fe52OfBVList, h1] using a1
    | 2, _ => simpa [fe52OfBVList, h2] using a2
    | 3, _ => simpa [fe52OfBVList, h3] using a3
    | 4, _ => simpa [fe52OfBVList, h4] using a4

private theorem fe52BinLimbs_wp (Γ : Env) (callee : Sym)
    (his : List (BitVec 64)) (hhisLen : his.length = 5)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 5),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 5 (fun as bs => InPred as ∧ InPred bs) Rel args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, fe52BinLimbsEnvSpec InPred Rel args m Q X →
      Func.wp Γ (fe52BinLimbsBody callee his) args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, fe52BinLimbsBody]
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
      have hdecA := decodeLimbs64_length 5 in0
      have hdecB := decodeLimbs64_length 5 in1
      refine loadNK_spec hdecA
        (R := array64 out out0 ⋆ array64 pb (decodeLimbs64 5 in1) ⋆ R) (sep_ac hm') ?_
      refine checkLimbsBoundsK_spec his _ _ (by omega) fun ba hba => ?_
      t_wp_unfold
      refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
      · have hboundA : InPred (decodeLimbs64 5 in0) :=
          (hPred _ hdecA).mp (hba.mp hbaT)
        refine loadNK_spec hdecB
          (R := array64 out out0 ⋆ array64 pa (decodeLimbs64 5 in0) ⋆ R) (sep_ac hm') ?_
        refine checkLimbsBoundsK_spec his _ _ (by omega) fun bb hbb => ?_
        t_wp_unfold
        refine ⟨fun hbbT => ?_, fun hbbF => ?_⟩
        · have hboundB : InPred (decodeLimbs64 5 in1) :=
            (hPred _ hdecB).mp (hbb.mp hbbT)
          dsimp only [fe52CallVoid3K, wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, pb, ()) m _ _
            ⟨decodeLimbs64 5 in0, decodeLimbs64 5 in1, out0, R,
              hdecA, hdecB, hout0, ⟨hboundA, hboundB⟩, hm', fun rs m' hrs hrel hm'' => ?_⟩,
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [← hAtRs, hAtA, hAtB]; exact sep_ac hm''
          have hdec : decodeLimbs64 5 (bytes64 rs) = rs := by
            simpa [hrs] using decodeLimbs64_bytes64 rs
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            (fun h => absurd h (by decide))
            ⟨fun _ => ⟨hlen0, hlen1, hboundA, hboundB⟩, fun _ => rfl⟩
            (fun _ => hdec.symm ▸ hrel) hmOut
        · have hnb : ¬ InPred (decodeLimbs64 5 in1) := by
            intro h; have h1 := hbb.mpr ((hPred _ hdecB).mpr h)
            rw [hbbF] at h1; exact Bool.false_ne_true h1
          exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hnb⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have hna : ¬ InPred (decodeLimbs64 5 in0) := by
          intro h; have h1 := hba.mpr ((hPred _ hdecA).mpr h)
          rw [hbaF] at h1; exact Bool.false_ne_true h1
        exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h hna⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 40 := fun h => hokb ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
      exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 40 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem fe52UnaryLimbs_wp (Γ : Env) (callee : Sym)
    (his : List (BitVec 64)) (hhisLen : his.length = 5)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 5),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 5 InPred Rel args m Q X →
      Γ callee [i64, i64] [] args m Q X) :
    ∀ args m Q X, fe52UnaryLimbsEnvSpec InPred Rel args m Q X →
      Func.wp Γ (fe52UnaryLimbsBody callee his) args m Q X := by
  rintro ⟨out, pa, alen, ⟨⟩⟩ m Q X ⟨in0, R, hle0, hm, rfl, hQ⟩
  dsimp only [Func.wp, fe52UnaryLimbsBody]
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
    have hdecA := decodeLimbs64_length 5 in0
    refine loadNK_spec hdecA (R := array64 out out0 ⋆ R) (sep_ac hm') ?_
    refine checkLimbsBoundsK_spec his _ _ (by omega) fun ba hba => ?_
    t_wp_unfold
    refine ⟨fun hbaT => ?_, fun hbaF => ?_⟩
    · have hboundA : InPred (decodeLimbs64 5 in0) := (hPred _ hdecA).mp (hba.mp hbaT)
      dsimp only [fe52CallVoid2K, wp, vals, Arg.val]
      refine ⟨_, fun _ _ _ _ => False, hCallee (out, pa, ()) m _ _
        ⟨decodeLimbs64 5 in0, out0, R, hdecA, hout0, hboundA, hm', fun rs m' hrs hrel hm'' => ?_⟩,
        fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
        array64_eq_bytes64_At out rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ R) m' := by
        rw [← hAtRs, hAtA]; exact sep_ac hm''
      have hdec : decodeLimbs64 5 (bytes64 rs) = rs := by
        simpa [hrs] using decodeLimbs64_bytes64 rs
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
        (fun h => absurd h (by decide))
        ⟨fun _ => ⟨hlen0, hboundA⟩, fun _ => rfl⟩
        (fun _ => hdec.symm ▸ hrel) hmOut
    · have hna : ¬ InPred (decodeLimbs64 5 in0) := by
        intro h; have h1 := hba.mpr ((hPred _ hdecA).mpr h)
        rw [hbaF] at h1; exact Bool.false_ne_true h1
      exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hna⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 40 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 40 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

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
      · exact fe52BinLimbs_wp fe52NativeEnv "fe52_mul" fe52LooseHisBV rfl Fe52LooseBV
          (fun _ hlen => fe52LooseBounds_iff hlen) fe52MulRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fe52UnaryLimbs_wp fe52NativeEnv "fe52_sqr" fe52LooseHisBV rfl Fe52LooseBV
          (fun _ hlen => fe52LooseBounds_iff hlen) fe52SqrRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fe52BinLimbs_wp fe52NativeEnv "fe52_add" fe52TightHisBV rfl Fe52TightBV
          (fun _ hlen => fe52TightBounds_iff hlen) fe52AddRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fe52BinLimbs_wp fe52NativeEnv "fe52_sub" fe52TightHisBV rfl Fe52TightBV
          (fun _ hlen => fe52TightBounds_iff hlen) fe52SubRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fe52UnaryLimbs_wp fe52NativeEnv "fe52_carry" fe52LooseHisBV rfl Fe52LooseBV
          (fun _ hlen => fe52LooseBounds_iff hlen) fe52CarryRel (fun _ _ _ _ h => Or.inl h)
          xs m Q X hc)

end

/-- Closed arch-free QBE unit containing all 5 Secp256k1 5×52 kernels and wrappers. -/
@[expose] public def fe52Unit : QbeUnit :=
  ⟨fe52NativeMod, fe52NativeEnv, fe52NativeMod_ok⟩

public section

private theorem fe52Bin_callSpec (callee innerCallee : Sym) (fn : Fn)
    (his : List (BitVec 64)) (hhisLen : his.length = 5)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 5),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hsig : fn = ⟨callee, [i64, i64, i64, i64, i64], [i64], fe52BinLimbsBody innerCallee his⟩)
    (hmem : fn ∈ fe52NativeMod.fns)
    (hCallee : ∀ args m Q X,
      binDisjointSpec 5 (fun as bs => InPred as ∧ InPred bs) Rel args m Q X →
      fe52NativeEnv innerCallee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec fe52Unit callee fe52Abi fe52Dom (fe52BinPost InPred Rel) := by
  have hmem' : (⟨callee, nativeSig fe52Abi.args.toList, [i64],
      fe52BinLimbsBody innerCallee his⟩ : Fn) ∈ fe52Unit.mod.fns := by
    change ⟨callee, [i64, i64, i64, i64, i64], [i64],
      fe52BinLimbsBody innerCallee his⟩ ∈ fe52NativeMod.fns
    exact hsig ▸ hmem
  refine ⟨fe52BinLimbsBody innerCallee his, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine fe52BinLimbs_wp fe52NativeEnv innerCallee his hhisLen InPred hPred Rel hCallee _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 hzero hiff hrel hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 40)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hmOut' :
        (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' :=
      sep_ac hmOut
    have hr := arenaReadsOuts_single_at (b := b2) (by rw [hlen]; decide) hmOut'
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [fe52Abi, fiatBinAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, hzero, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, _, _⟩ := hiff.mp hrc
      rw [← hb0, ← hb1]
      exact ⟨h1, h2, hrel hrc⟩⟩

private theorem fe52Unary_callSpec (callee innerCallee : Sym) (fn : Fn)
    (his : List (BitVec 64)) (hhisLen : his.length = 5)
    (InPred : List (BitVec 64) → Prop)
    (hPred : ∀ xs (hlen : xs.length = 5),
      ((∀ (i : Nat) (h : i < xs.length), xs[i].toNat ≤ (his[i]'(by omega)).toNat) ↔ InPred xs))
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hsig : fn = ⟨callee, [i64, i64, i64], [i64], fe52UnaryLimbsBody innerCallee his⟩)
    (hmem : fn ∈ fe52NativeMod.fns)
    (hCallee : ∀ args m Q X,
      unaryDisjointSpec 5 InPred Rel args m Q X →
      fe52NativeEnv innerCallee [i64, i64] [] args m Q X) :
    QbeCallSpec fe52Unit callee fe52UnaryAbi fe52UnaryDom (fe52UnaryPost InPred Rel) := by
  have hmem' : (⟨callee, nativeSig fe52UnaryAbi.args.toList, [i64],
      fe52UnaryLimbsBody innerCallee his⟩ : Fn) ∈ fe52Unit.mod.fns := by
    change ⟨callee, [i64, i64, i64], [i64],
      fe52UnaryLimbsBody innerCallee his⟩ ∈ fe52NativeMod.fns
    exact hsig ▸ hmem
  refine ⟨fe52UnaryLimbsBody innerCallee his, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, inRest, p1, b1, rfl, rfl, hlen0, ⟨_, hb0⟩, _, hm'⟩ :=
    arena_unpack_1_1 hdom hin hscr hm
  refine fe52UnaryLimbs_wp fe52NativeEnv innerCallee his hhisLen InPred hPred Rel hCallee _ m _ _
    ⟨b0, arenaMem inRest, hlen0, hm', rfl,
      fun rc outBs m' hlen h01 hzero hiff hrel hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p1, b1)] #[(0, 40)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some] at hmOut
    have hmOut' : (Eq (outBs.At p1) ⋆ (Eq (b0.At p0) ⋆ arenaMem inRest)) m' := sep_ac hmOut
    have hr := arenaReadsOuts_single_at (b := b1) (by rw [hlen]; decide) hmOut'
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [fe52UnaryAbi, fiatUnaryAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, hzero, fun _ => by rw [← hb0]; exact hiff,
    fun hrc _ => by
      have ⟨h1, _⟩ := hiff.mp hrc
      rw [← hb0]
      exact ⟨h1, hrel hrc⟩⟩

theorem fe52Mul_callSpec :
    QbeCallSpec fe52Unit "fe52_mul_limbs" fe52Abi fe52Dom fe52MulPost :=
  fe52Bin_callSpec "fe52_mul_limbs" "fe52_mul" fe52MulLimbsFn fe52LooseHisBV rfl Fe52LooseBV
    (fun _ hlen => fe52LooseBounds_iff hlen) fe52MulRel rfl (by simp [fe52NativeMod])
    (fun _ _ _ _ h => Or.inl h)

theorem fe52Sqr_callSpec :
    QbeCallSpec fe52Unit "fe52_sqr_limbs" fe52UnaryAbi fe52UnaryDom fe52SqrPost :=
  fe52Unary_callSpec "fe52_sqr_limbs" "fe52_sqr" fe52SqrLimbsFn fe52LooseHisBV rfl Fe52LooseBV
    (fun _ hlen => fe52LooseBounds_iff hlen) fe52SqrRel rfl (by simp [fe52NativeMod])
    (fun _ _ _ _ h => Or.inl h)

theorem fe52Add_callSpec :
    QbeCallSpec fe52Unit "fe52_add_limbs" fe52Abi fe52Dom fe52AddPost :=
  fe52Bin_callSpec "fe52_add_limbs" "fe52_add" fe52AddLimbsFn fe52TightHisBV rfl Fe52TightBV
    (fun _ hlen => fe52TightBounds_iff hlen) fe52AddRel rfl (by simp [fe52NativeMod])
    (fun _ _ _ _ h => Or.inl h)

theorem fe52Sub_callSpec :
    QbeCallSpec fe52Unit "fe52_sub_limbs" fe52Abi fe52Dom fe52SubPost :=
  fe52Bin_callSpec "fe52_sub_limbs" "fe52_sub" fe52SubLimbsFn fe52TightHisBV rfl Fe52TightBV
    (fun _ hlen => fe52TightBounds_iff hlen) fe52SubRel rfl (by simp [fe52NativeMod])
    (fun _ _ _ _ h => Or.inl h)

theorem fe52Carry_callSpec :
    QbeCallSpec fe52Unit "fe52_carry_limbs" fe52UnaryAbi fe52UnaryDom fe52CarryPost :=
  fe52Unary_callSpec "fe52_carry_limbs" "fe52_carry" fe52CarryLimbsFn fe52LooseHisBV rfl
    Fe52LooseBV (fun _ hlen => fe52LooseBounds_iff hlen) fe52CarryRel rfl (by simp [fe52NativeMod])
    (fun _ _ _ _ h => Or.inl h)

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

/-- Dual-architecture host-free `byteSem` certificate bundle pairing an `x86-64` realization
(`x64Sem.arch = .x86_64`) and an `AArch64` realization (`arm64Sem.arch = .aarch64`) of
`fe52Unit` (`fe52_{mul,sqr,add,sub,carry}_limbs`). -/
structure DualArchFe52Cert (x64Sem arm64Sem : NativeSem) where
  hx64Arch   : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real    : Realization x64Sem fe52Unit
  arm64Real  : Realization arm64Sem fe52Unit
  hx64Mul    : "fe52_mul_limbs" ∈ x64Real.exports
  hx64Sqr    : "fe52_sqr_limbs" ∈ x64Real.exports
  hx64Add    : "fe52_add_limbs" ∈ x64Real.exports
  hx64Sub    : "fe52_sub_limbs" ∈ x64Real.exports
  hx64Carry  : "fe52_carry_limbs" ∈ x64Real.exports
  harmMul    : "fe52_mul_limbs" ∈ arm64Real.exports
  harmSqr    : "fe52_sqr_limbs" ∈ arm64Real.exports
  harmAdd    : "fe52_add_limbs" ∈ arm64Real.exports
  harmSub    : "fe52_sub_limbs" ∈ arm64Real.exports
  harmCarry  : "fe52_carry_limbs" ∈ arm64Real.exports

end

public section

/-- Domain admission for any two 40-byte `SizedBytes` inputs (`fe52Dom`). -/
theorem fe52Dom_sized40 (a b : Nat) :
    fe52Dom (sizedInputs #[SizedBytes.ofNat 40 a, SizedBytes.ofNat 40 b]) = true :=
  fiatBinDom_sized 40 40 (SizedBytes.ofNat 40 a) (SizedBytes.ofNat 40 b) rfl rfl (by decide)

/-- Domain admission for any single 40-byte `SizedBytes` input (`fe52UnaryDom`). -/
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

private theorem array_size1_eq {α : Type} [Inhabited α] {a b : Array α}
    (ha : a.size = 1) (hb : b.size = 1) (h0 : a[0]! = b[0]!) : a = b := by
  rcases a with ⟨la⟩; rcases b with ⟨lb⟩
  rcases la with _ | ⟨x, _ | _⟩ <;> simp at ha
  rcases lb with _ | ⟨y, _ | _⟩ <;> simp at hb
  have hx : (#[x])[0]! = x := rfl
  have hy : (#[y])[0]! = y := rfl
  rw [hx, hy] at h0
  rw [h0]

namespace DualArchFe52Cert

theorem mul_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52Dom "fe52_mul_limbs" fe52Abi fe52MulPost ∧
    C.arm64Real.image.Spec arm64Sem fe52Dom "fe52_mul_limbs" fe52Abi fe52MulPost :=
  ⟨C.x64Real.lift C.hx64Mul fe52Mul_callSpec, C.arm64Real.lift C.harmMul fe52Mul_callSpec⟩

theorem sqr_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52UnaryDom "fe52_sqr_limbs" fe52UnaryAbi fe52SqrPost ∧
    C.arm64Real.image.Spec arm64Sem fe52UnaryDom "fe52_sqr_limbs" fe52UnaryAbi fe52SqrPost :=
  ⟨C.x64Real.lift C.hx64Sqr fe52Sqr_callSpec, C.arm64Real.lift C.harmSqr fe52Sqr_callSpec⟩

theorem add_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52Dom "fe52_add_limbs" fe52Abi fe52AddPost ∧
    C.arm64Real.image.Spec arm64Sem fe52Dom "fe52_add_limbs" fe52Abi fe52AddPost :=
  ⟨C.x64Real.lift C.hx64Add fe52Add_callSpec, C.arm64Real.lift C.harmAdd fe52Add_callSpec⟩

theorem sub_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52Dom "fe52_sub_limbs" fe52Abi fe52SubPost ∧
    C.arm64Real.image.Spec arm64Sem fe52Dom "fe52_sub_limbs" fe52Abi fe52SubPost :=
  ⟨C.x64Real.lift C.hx64Sub fe52Sub_callSpec, C.arm64Real.lift C.harmSub fe52Sub_callSpec⟩

theorem carry_dual_spec {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem fe52UnaryDom "fe52_carry_limbs" fe52UnaryAbi fe52CarryPost ∧
    C.arm64Real.image.Spec arm64Sem fe52UnaryDom "fe52_carry_limbs" fe52UnaryAbi fe52CarryPost :=
  ⟨C.x64Real.lift C.hx64Carry fe52Carry_callSpec, C.arm64Real.lift C.harmCarry fe52Carry_callSpec⟩

/-- Byte-for-byte cross-architecture agreement for `fe52_mul_limbs` on x86-64 vs AArch64. -/
theorem mul_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe52Dom ins = true) (hsz : 1 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe52_mul_limbs" fe52Abi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe52_mul_limbs" fe52Abi ins obsA) :
    obsX = obsA := by
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := fe52MulProc) (ins := ins) C.hx64Mul hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := fe52MulProc) (ins := ins) C.harmMul hdom hrA)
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
      exact fe52_bytes_eq_of_fe52_eq hlenX hlenA (rX.trans rA.symm)
  cases obsX; cases obsA
  simp only at hszX hszA hrcEq hout0 ⊢
  subst hrcEq
  congr 1
  exact array_size1_eq hszX hszA hout0

/-- Byte-for-byte cross-architecture agreement for `fe52_sqr_limbs` on x86-64 vs AArch64. -/
theorem sqr_cross_arch_eq {x64Sem arm64Sem : NativeSem} (C : DualArchFe52Cert x64Sem arm64Sem)
    {ins : Array (List UInt8)} (hdom : fe52UnaryDom ins = true) (hsz : 0 < ins.size)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "fe52_sqr_limbs" fe52UnaryAbi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "fe52_sqr_limbs" fe52UnaryAbi ins obsA) :
    obsX = obsA := by
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := fe52SqrProc) (ins := ins) C.hx64Sqr hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := fe52SqrProc) (ins := ins) C.harmSqr hdom hrA)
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
      exact fe52_bytes_eq_of_fe52_eq hlenX hlenA (rX.trans rA.symm)
  cases obsX; cases obsA
  simp only at hszX hszA hrcEq hout0 ⊢
  subst hrcEq
  congr 1
  exact array_size1_eq hszX hszA hout0

end DualArchFe52Cert

end

end LeanQbe.T.Examples.FiatCrypto.Secp256k1
