module

public import LeanQbe.T.LeanLCNF.Sem.HPrimCore
import LeanQbe.T.LeanLCNF.Sem.NoSplitTactic

/-!
# Tier-H Built-in Primitive Monotonicity & Fast-Path Lemmas (`HPrim`)

Re-exports `LeanQbe.T.LeanLCNF.Sem.HPrimCore` and provides `HPrim.wp_mono` and
`HNatPrimWp_add_fast`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

public section

/-! ## 3. Primitive Monotonicity & Fast-Path Lemmas -/

private theorem HNatArithSlowWp_mono {rt : BitVec 64} {op : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HNatArithSlowWp rt op a b resW K₁ σ) : HNatArithSlowWp rt op a b resW K₂ σ := by
  ns_hprim_mono

private theorem HNatBitsSlowWp_mono {rt : BitVec 64} {op : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HNatBitsSlowWp rt op a b resW K₁ σ) : HNatBitsSlowWp rt op a b resW K₂ σ := by
  ns_hprim_mono

private theorem HNatReprFastWp_mono {n : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HNatReprFastWp n K₁ X₁ σ) : HNatReprFastWp n K₂ X₂ σ := by
  ns_hprim_mono

private theorem HNatPrimWp_mono {rt : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ)
    {op : String} {as : List Word} {σ : HState}
    (h : HNatPrimWp rt op as K₁ X₁ σ) : HNatPrimWp rt op as K₂ X₂ σ := by
  ns_hprim_mono

private theorem HUintOfNatWp_mono {rt : BitVec 64} {w : Nat} {wa : Word} {decAfter : Bool}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintOfNatWp rt w wa decAfter K₁ σ) : HUintOfNatWp rt w wa decAfter K₂ σ := by
  ns_hprim_mono

private theorem HUintPrimWp_mono {rt : BitVec 64} {w : Nat} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintPrimWp rt w op as K₁ σ) : HUintPrimWp rt w op as K₂ σ := by
  ns_hprim_mono

private theorem HStringAppendWp_mono {s1 s2 : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringAppendWp s1 s2 K₁ X₁ σ) : HStringAppendWp s1 s2 K₂ X₂ σ := by
  ns_hprim_mono

private theorem HStringPrimWp_mono {parts : List String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringPrimWp parts as K₁ X₁ σ) : HStringPrimWp parts as K₂ X₂ σ := by
  ns_hprim_mono

private theorem HArraySetWp_mono {arr idx v : BitVec 64} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HArraySetWp arr idx v K₁ σ) : HArraySetWp arr idx v K₂ σ := by
  ns_hprim_mono

private theorem HArrayPrimWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HArrayPrimWp op as K₁ X₁ σ) : HArrayPrimWp op as K₂ X₂ σ := by
  ns_hprim_mono

private theorem HByteArrayPrimWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HByteArrayPrimWp op as K₁ X₁ σ) : HByteArrayPrimWp op as K₂ X₂ σ := by
  ns_hprim_mono

private theorem HCharPrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HCharPrimWp rt op as K₁ σ) : HCharPrimWp rt op as K₂ σ := by
  ns_hprim_mono

private theorem HIntConvWp_mono {rt : BitVec 64} {code : Nat} {a : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntConvWp rt code a resW K₁ σ) : HIntConvWp rt code a resW K₂ σ := by
  ns_hprim_mono

private theorem HIntAddSubCmpWp_mono {rt : BitVec 64} {code : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntAddSubCmpWp rt code a b resW K₁ σ) : HIntAddSubCmpWp rt code a b resW K₂ σ := by
  ns_hprim_mono

private theorem HIntMulDivWp_mono {rt : BitVec 64} {code : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntMulDivWp rt code a b resW K₁ σ) : HIntMulDivWp rt code a b resW K₂ σ := by
  ns_hprim_mono

private theorem HInt64PrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HInt64PrimWp rt op as K₁ σ) : HInt64PrimWp rt op as K₂ σ := by
  ns_hprim_mono

private theorem HIntPrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntPrimWp rt op as K₁ σ) : HIntPrimWp rt op as K₂ σ := by
  ns_hprim_mono

private theorem HArrayUsetWp_mono {arr idx v : BitVec 64} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HArrayUsetWp arr idx v K₁ σ) : HArrayUsetWp arr idx v K₂ σ := by
  ns_hprim_mono

private theorem HArrayPrimExtWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HArrayPrimExtWp op as K₁ X₁ σ) : HArrayPrimExtWp op as K₂ X₂ σ := by
  ns_hprim_mono

private theorem HByteArrayPrimExtWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HByteArrayPrimExtWp op as K₁ X₁ σ) : HByteArrayPrimExtWp op as K₂ X₂ σ := by
  ns_hprim_mono

private theorem HStringPrimExtWp_mono {parts : List String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringPrimExtWp parts as K₁ X₁ σ) : HStringPrimExtWp parts as K₂ X₂ σ := by
  ns_hprim_mono

theorem HPrim.wp_mono {rt : BitVec 64} {name : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HPrim.wp rt name as K₁ X₁ σ) : HPrim.wp rt name as K₂ X₂ σ := by
  ns_hprim_mono

/-- Fast-path helper for `Nat.add` on small tagged scalars (no overflow). -/
theorem HNatPrimWp_add_fast {rt : BitVec 64} {a b : BitVec 64} {K : HPost} {X : HXPost}
    {σ : HState}
    (ha : (a &&& 1#64) ≠ 0#64) (hb : (b &&& 1#64) ≠ 0#64)
    (hnoovf : ¬(((a - 1#64) + b) < b))
    (hK : K (Word.i64 ((a - 1#64) + b)) σ) :
    HNatPrimWp rt "add" [Word.i64 a, Word.i64 b] K X σ := by
  have hbit0 : ∀ x : BitVec 64, (x &&& 1#64) ≠ 0#64 → x[0] = true := by
    intro x hx
    cases h0 : x[0]
    · exfalso; apply hx; apply BitVec.eq_of_getElem_eq; intro i hi
      cases i with | zero => simp [h0] | succ _ => simp
    · rfl
  have hne : ((a &&& b) &&& 1#64) ≠ 0#64 := by
    intro heq
    have h0 := congrArg (fun x : BitVec 64 => x[0]) heq
    simp [hbit0 a ha, hbit0 b hb] at h0
  have hinfo : natBinSlowInfo? "add" = some (1, 64, false) := rfl
  have hbva : (Word.i64 a).toBV64? = some a := rfl
  have hbvb : (Word.i64 b).toBV64? = some b := rfl
  have hfast : natBinFast? "add" a b = some (Word.i64 ((a - 1#64) + b)) := by
    have hzero : (((a &&& b) &&& 1#64) == 0#64) = false := beq_false_of_ne hne
    have hovf : decide ((a - 1#64) + b < b) = false := decide_eq_false hnoovf
    dsimp only [natBinFast?]
    rw [hzero]
    change (if false = true then none else if (!decide (a - 1#64 + b < b)) = true then
      some (Word.i64 ((a - 1#64) + b)) else none) = _
    rw [hovf]
    rfl
  dsimp only [HNatPrimWp]
  rw [hinfo]
  dsimp only
  rw [hbva, hbvb]
  dsimp only
  rw [hfast]
  exact hK

end

end LeanQbe.T.LeanLCNF.Sem
