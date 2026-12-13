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
  unfold HNatPrimWp at h ⊢
  rcases htag : parseNatOp? op with _ | tag <;> rw [htag] at h
  · exact False.elim h
  dsimp only
  revert h
  suffices ∀ t : NatPrimOp, HNatPrimOpWp rt t as K₁ X₁ σ → HNatPrimOpWp rt t as K₂ X₂ σ from
    this tag
  intro t h
  cases hs : t.slowInfo? with
  | none =>
    cases t <;> (try cases hs) <;>
      rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> (try exact False.elim h)
    · unfold HNatPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
    · unfold HNatPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
    · cases ha : w0.toBV64? with
      | none =>
        unfold HNatPrimOpWp at h; dsimp only [NatPrimOp.slowInfo?] at h
        rw [ha] at h; exact False.elim h
      | some a =>
        unfold HNatPrimOpWp at h ⊢; dsimp only [NatPrimOp.slowInfo?] at h ⊢
        rw [ha] at h ⊢; dsimp only at h ⊢
        exact ite_mono_imp (fun _ => hK _ _) (fun _ => HNatArithSlowWp_mono hK) h
    · cases ha : w0.toBV64? with
      | none =>
        unfold HNatPrimOpWp at h; dsimp only [NatPrimOp.slowInfo?] at h
        rw [ha] at h; exact False.elim h
      | some a =>
        unfold HNatPrimOpWp at h ⊢; dsimp only [NatPrimOp.slowInfo?] at h ⊢
        rw [ha] at h ⊢; exact HNatBitsSlowWp_mono hK h
    · cases hn : w0.toBV64? with
      | none =>
        unfold HNatPrimOpWp at h; dsimp only [NatPrimOp.slowInfo?] at h
        rw [hn] at h; exact False.elim h
      | some n =>
        unfold HNatPrimOpWp at h ⊢; dsimp only [NatPrimOp.slowInfo?] at h ⊢
        rw [hn] at h ⊢; exact HNatReprFastWp_mono hK hX h
  | some info =>
    rcases info with ⟨code, resW, isBits⟩
    rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩
    · unfold HNatPrimOpWp at h; rw [hs] at h; exact False.elim h
    · unfold HNatPrimOpWp at h; rw [hs] at h; exact False.elim h
    · unfold HNatPrimOpWp at h ⊢; rw [hs] at h ⊢; dsimp only at h ⊢
      cases ha : wa.toBV64? with
      | none => rw [ha] at h; exact False.elim h
      | some a =>
        cases hb : wb.toBV64? with
        | none => rw [ha, hb] at h; exact False.elim h
        | some b =>
          rw [ha, hb] at h; dsimp only at h ⊢
          cases hf : (if ((a &&& b) &&& 1#64) == 0#64 then none else natBinFastTag? t a b) with
          | some w => rw [hf] at h; exact hK w σ h
          | none =>
            rw [hf] at h; dsimp only at h ⊢
            cases isBits with
            | false => exact HNatArithSlowWp_mono hK h
            | true => exact HNatBitsSlowWp_mono hK h
    · unfold HNatPrimOpWp at h; rw [hs] at h; exact False.elim h

private theorem HUintOfNatWp_mono {rt : BitVec 64} {w : Nat} {wa : Word} {decAfter : Bool}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintOfNatWp rt w wa decAfter K₁ σ) : HUintOfNatWp rt w wa decAfter K₂ σ := by
  ns_hprim_mono

private theorem HUintPrimWp_mono {rt : BitVec 64} {w : Nat} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintPrimWp rt w op as K₁ σ) : HUintPrimWp rt w op as K₂ σ := by
  unfold HUintPrimWp at h ⊢
  generalize uintPure? w op as = r? at h ⊢
  cases r? with
  | some r => exact hK r σ h
  | none => dsimp only at h ⊢; ns_hprim_mono

private theorem HStringAppendWp_mono {s1 s2 : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringAppendWp s1 s2 K₁ X₁ σ) : HStringAppendWp s1 s2 K₂ X₂ σ := by
  ns_hprim_mono

private theorem HStringPrimWp_mono {parts : List String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringPrimWp parts as K₁ X₁ σ) : HStringPrimWp parts as K₂ X₂ σ := by
  unfold HStringPrimWp at h ⊢
  rcases htag : parseStringOp? parts with _ | tag <;> rw [htag] at h
  · exact False.elim h
  revert h
  suffices ∀ t, HStringPrimOpWp t as K₁ X₁ σ → HStringPrimOpWp t as K₂ X₂ σ from this tag
  intro t h
  cases t <;> rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim h
  · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · exact ⟨h.1, hK _ _ h.2⟩
  · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢
    cases hs1 : w0.toBV64? <;> cases hs2 : w1.toBV64? <;> rw [hs1, hs2] at h <;>
      first | exact False.elim h | exact HStringAppendWp_mono hK hX h
  · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono

private theorem HArraySetWp_mono {arr idx v : BitVec 64} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HArraySetWp arr idx v K₁ σ) : HArraySetWp arr idx v K₂ σ := by
  ns_hprim_mono

private theorem HArrayPrimWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HArrayPrimWp op as K₁ X₁ σ) : HArrayPrimWp op as K₂ X₂ σ := by
  unfold HArrayPrimWp at h ⊢
  rcases htag : parseArrayOp? op with _ | tag <;> rw [htag] at h
  · exact False.elim h
  revert h
  suffices ∀ t, HArrayPrimOpWp t as K₁ X₁ σ → HArrayPrimOpWp t as K₂ X₂ σ from this tag
  intro t h
  cases t <;> rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩ <;>
    try exact False.elim h
  · unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢
    cases h1 : w1.toBV64? <;> cases h2 : w2.toBV64? <;> cases h3 : w3.toBV64? <;>
      rw [h1, h2, h3] at h <;> first | exact False.elim h | exact HArraySetWp_mono hK h
  · unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢
    cases h1 : w1.toBV64? <;> cases h2 : w2.toBV64? <;> cases h3 : w3.toBV64? <;>
      rw [h1, h2, h3] at h <;> first | exact False.elim h | exact HArraySetWp_mono hK h
  · exact ⟨h.1, hK _ _ h.2⟩

private theorem HByteArrayPrimWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HByteArrayPrimWp op as K₁ X₁ σ) : HByteArrayPrimWp op as K₂ X₂ σ := by
  unfold HByteArrayPrimWp at h ⊢
  rcases htag : parseByteArrayOp? op with _ | tag <;> rw [htag] at h
  · exact False.elim h
  revert h
  suffices ∀ t, HByteArrayPrimOpWp t as K₁ X₁ σ → HByteArrayPrimOpWp t as K₂ X₂ σ from this tag
  intro t h
  cases t <;> rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim h
  all_goals unfold HByteArrayPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono

private theorem HCharPrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HCharPrimWp rt op as K₁ σ) : HCharPrimWp rt op as K₂ σ := by
  unfold HCharPrimWp at h ⊢
  rcases htag : parseCharOp? op with _ | tag <;> rw [htag] at h
  · exact False.elim h
  revert h
  suffices ∀ t, HCharPrimOpWp rt t as K₁ σ → HCharPrimOpWp rt t as K₂ σ from this tag
  intro t h
  cases t <;> rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim h
  · unfold HCharPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · refine HUintOfNatWp_mono (fun r σ' hr => ?_) h
    cases htw : r.toWidth 32 with
    | none => rw [htw] at hr; exact False.elim hr
    | some r' => rw [htw] at hr; exact hK r' σ' hr
  · unfold HCharPrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono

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
  unfold HInt64PrimWp at h ⊢
  rcases htag : parseInt64Op? op with _ | tag <;> rw [htag] at h
  · exact False.elim h
  revert h
  suffices ∀ t, HInt64PrimOpWp rt t as K₁ σ → HInt64PrimOpWp rt t as K₂ σ from this tag
  intro t h
  cases t <;> (first
    | (rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim h
       unfold HInt64PrimOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono)
    | (unfold HInt64PrimOpWp at h ⊢; dsimp only [Int64PrimOp.toUintOp?, Option.bind] at h ⊢
       cases hr : uintPureOp? 64 _ as with
       | none => rw [hr] at h; exact False.elim h
       | some r => rw [hr] at h; exact hK r σ h))

private theorem HIntPrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntPrimWp rt op as K₁ σ) : HIntPrimWp rt op as K₂ σ := by
  unfold HIntPrimWp at h ⊢
  rcases htag : parseIntOp? op with _ | tag <;> rw [htag] at h
  · exact False.elim h
  revert h
  suffices ∀ t, HIntPrimOpWp rt t as K₁ σ → HIntPrimOpWp rt t as K₂ σ from this tag
  intro t h
  cases t <;> rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim h
  all_goals
    unfold HIntPrimOpWp at h ⊢; dsimp only at h ⊢
    first
      | (cases ha : w0.toBV64? with
         | none => rw [ha] at h; exact False.elim h
         | some _ => rw [ha] at h; dsimp only at h ⊢
                     first
                       | exact HIntConvWp_mono hK h
                       | exact ite_mono_imp (fun _ => hK _ _) (fun _ => HIntConvWp_mono hK) h)
      | (cases ha : w0.toBV64? <;> cases hb : w1.toBV64? <;> rw [ha, hb] at h <;>
           (try exact False.elim h) <;> dsimp only at h ⊢ <;>
           first
             | exact HIntMulDivWp_mono hK h
             | exact ite_mono_imp (fun _ => hK _ _) (fun _ => HIntAddSubCmpWp_mono hK) h)

private theorem HArrayUsetWp_mono {arr idx v : BitVec 64} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HArrayUsetWp arr idx v K₁ σ) : HArrayUsetWp arr idx v K₂ σ := by
  ns_hprim_mono

private theorem hArrMkBody_mono {wlist : Word} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : hArrMkBody wlist K₁ X₁ σ) : hArrMkBody wlist K₂ X₂ σ := by
  ns_hprim_mono

private theorem hArrToListBody_mono {wa : Word} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : hArrToListBody wa K₁ σ) : hArrToListBody wa K₂ σ := by
  ns_hprim_mono

private theorem hArrReplicateBody_mono {wn wv : Word} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : hArrReplicateBody wn wv K₁ X₁ σ) : hArrReplicateBody wn wv K₂ X₂ σ := by
  ns_hprim_mono

private theorem hArrPopBody_mono {wa : Word} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : hArrPopBody wa K₁ σ) : hArrPopBody wa K₂ σ := by
  ns_hprim_mono

private theorem hArrSwapBody_mono {cb : Bool} {wa wi wj : Word} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : hArrSwapBody cb wa wi wj K₁ X₁ σ) : hArrSwapBody cb wa wi wj K₂ X₂ σ := by
  ns_hprim_mono

private theorem HArrayPrimExtWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HArrayPrimExtWp op as K₁ X₁ σ) : HArrayPrimExtWp op as K₂ X₂ σ := by
  unfold HArrayPrimExtWp at h ⊢
  rcases htag : parseArrayOp? op with _ | tag <;> rw [htag] at h
  · exact False.elim h
  revert h
  suffices ∀ t, HArrayPrimExtOpWp t as K₁ X₁ σ → HArrayPrimExtOpWp t as K₂ X₂ σ from this tag
  intro t h
  cases t <;> rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try exact False.elim h
  · exact hArrMkBody_mono hK hX h
  · exact hArrToListBody_mono hK h
  · exact hArrReplicateBody_mono hK hX h
  · exact HArrayPrimWp_mono (op := "get!Internal") (as := [Word.i64 1#64, Word.i64 1#64, w1, w2])
      hK hX h
  · exact HArrayPrimWp_mono (op := "get!InternalBorrowed")
      (as := [Word.i64 1#64, Word.i64 1#64, w1, w2]) hK hX h
  · unfold HArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢
    cases h1 : w1.toBV64? <;> cases h2 : w2.toBV64? <;> cases h3 : w3.toBV64? <;>
      rw [h1, h2, h3] at h <;> first | exact False.elim h | exact HArrayUsetWp_mono hK h
  · exact hArrPopBody_mono hK h
  · exact hArrSwapBody_mono hK hX h
  · exact hArrSwapBody_mono hK hX h

private theorem hBaMkBody_mono {wa : Word} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : hBaMkBody wa K₁ σ) : hBaMkBody wa K₂ σ := by
  ns_hprim_mono

private theorem hBaDataBody_mono {wba : Word} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : hBaDataBody wba K₁ X₁ σ) : hBaDataBody wba K₂ X₂ σ := by
  ns_hprim_mono

private theorem hBaSetBody_mono {ub : BitVec 64} {wba wi wb : Word} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : hBaSetBody ub wba wi wb K₁ σ) : hBaSetBody ub wba wi wb K₂ σ := by
  ns_hprim_mono

private theorem HByteArrayPrimExtWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HByteArrayPrimExtWp op as K₁ X₁ σ) : HByteArrayPrimExtWp op as K₂ X₂ σ := by
  unfold HByteArrayPrimExtWp at h ⊢
  rcases htag : parseByteArrayOp? op with _ | tag <;> rw [htag] at h
  · exact False.elim h
  revert h
  suffices ∀ t, HByteArrayPrimExtOpWp t as K₁ X₁ σ → HByteArrayPrimExtOpWp t as K₂ X₂ σ from
    this tag
  intro t h
  cases t <;> rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;>
    try exact False.elim h
  · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · exact hBaMkBody_mono hK h
  · exact hBaDataBody_mono hK hX h
  · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · exact hBaSetBody_mono hK h
  · exact hBaSetBody_mono hK h
  · exact hBaSetBody_mono hK h
  · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono
  · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; ns_hprim_mono

private theorem hStrPosOpBody_mono {op : BitVec 64} {rw : Nat} {ws wi we : Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : hStrPosOpBody op rw ws wi we K₁ X₁ σ) : hStrPosOpBody op rw ws wi we K₂ X₂ σ := by
  ns_hprim_mono

private theorem hStrToListBody_mono {ws : Word} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : hStrToListBody ws K₁ σ) : hStrToListBody ws K₂ σ := by
  ns_hprim_mono

private theorem hStrOfListBody_mono {wcs : Word} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : hStrOfListBody wcs K₁ X₁ σ) : hStrOfListBody wcs K₂ X₂ σ := by
  ns_hprim_mono

private theorem hStrPushBody_mono {ws wc : Word} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : hStrPushBody ws wc K₁ X₁ σ) : hStrPushBody ws wc K₂ X₂ σ := by
  ns_hprim_mono

private theorem hStrCompareBody_mono {w1 w2 : Word} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : hStrCompareBody w1 w2 K₁ σ) : hStrCompareBody w1 w2 K₂ σ := by
  ns_hprim_mono

private theorem HStringPrimExtWp_mono {parts : List String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringPrimExtWp parts as K₁ X₁ σ) : HStringPrimExtWp parts as K₂ X₂ σ := by
  unfold HStringPrimExtWp at h ⊢
  generalize hStrExtKind? parts = k? at h ⊢
  rcases k? with _ | k
  · exact False.elim h
  · cases k <;> rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim h
    · exact hStrToListBody_mono hK h
    · exact hStrOfListBody_mono hK hX h
    · exact hStrPushBody_mono hK hX h
    · exact hStrCompareBody_mono hK h
    · exact hStrPosOpBody_mono hK hX h
    · exact hStrPosOpBody_mono hK hX h
    · exact hStrPosOpBody_mono hK hX h
    · exact hStrPosOpBody_mono hK hX h
    · exact hStrPosOpBody_mono hK hX h
    · exact hStrPosOpBody_mono hK hX h
    · exact hStrPosOpBody_mono hK hX h
    · exact hStrPosOpBody_mono hK hX h

/-- Shared elimination lemma for unrecognized `String.*` extension names in `HStringPrimExtWp`. -/
public theorem hStrExt_other_false {parts : List String} {ws : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (h1 : parts ≠ ["toListImpl"] ∧ parts ≠ ["data"])
    (h2 : parts ≠ ["ofList"] ∧ parts ≠ ["mk"])
    (h3 : parts ≠ ["push"])
    (h4 : parts ≠ ["compare"])
    (h5 : parts ≠ ["get"] ∧ parts ≠ ["get!"] ∧ parts ≠ ["Internal", "get"] ∧
      parts ≠ ["Pos", "Raw", "get"] ∧ parts ≠ ["Pos", "Raw", "get!"])
    (h6 : parts ≠ ["get'"] ∧ parts ≠ ["decodeChar"] ∧ parts ≠ ["Pos", "Raw", "get'"])
    (h7 : parts ≠ ["next"] ∧ parts ≠ ["Internal", "next"] ∧ parts ≠ ["Pos", "Raw", "next"])
    (h8 : parts ≠ ["Pos", "next"] ∧ parts ≠ ["Pos", "Raw", "next'"])
    (h9 : parts ≠ ["atEnd"] ∧ parts ≠ ["Internal", "atEnd"] ∧ parts ≠ ["Pos", "Raw", "atEnd"])
    (h10 : parts ≠ ["getUTF8Byte"] ∧ parts ≠ ["getUtf8Byte"] ∧
      parts ≠ ["Internal", "getUTF8Byte"])
    (h11 : parts ≠ ["Pos", "Raw", "isValid"])
    (h12 : parts ≠ ["extract"] ∧ parts ≠ ["Internal", "extract"] ∧
      parts ≠ ["Pos", "Raw", "extract"])
    (hwp : HStringPrimExtWp parts ws K X σ) : False := by
  have hk : hStrExtKind? parts = none := by
    unfold hStrExtKind?
    simp only [beq_iff_eq, Bool.or_eq_true, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      or_self, ↓reduceIte]
  unfold HStringPrimExtWp at hwp
  rw [hk] at hwp
  exact hwp

public theorem HPrim.wp_mono {rt : BitVec 64} {name : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HPrim.wp rt name as K₁ X₁ σ) : HPrim.wp rt name as K₂ X₂ σ := by
  unfold HPrim.wp at h ⊢
  generalize classifyPrimParts (splitDot name) = fam? at h ⊢
  rcases fam? with _ | fam
  · exact False.elim h
  · cases fam with
    | float _ => exact False.elim h
    | nat _ => exact HNatPrimWp_mono hK hX h
    | array _ => exact Or.imp (HArrayPrimWp_mono hK hX) (HArrayPrimExtWp_mono hK hX) h
    | string _ => exact Or.imp (HStringPrimWp_mono hK hX) (HStringPrimExtWp_mono hK hX) h
    | byteArray _ => exact Or.imp (HByteArrayPrimWp_mono hK hX) (HByteArrayPrimExtWp_mono hK hX) h
    | char _ => exact HCharPrimWp_mono hK h
    | int _ => exact HIntPrimWp_mono hK h
    | int64 _ => exact HInt64PrimWp_mono hK h
    | getNumBits => exact hK _ _ h
    | getObjTagNat | outOfBounds => dsimp only at h ⊢; ns_hprim_mono
    | uint w op =>
      dsimp only at h ⊢
      by_cases hr : (op == "repr") = true
      · rw [ite_eq_left hr] at h ⊢
        rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
        refine HUintPrimWp_mono (fun nw σ1 h1 => ?_) h
        generalize nw.toBV64? = n? at h1 ⊢
        cases n? with | none => exact False.elim h1 | some _ => exact HNatReprFastWp_mono hK hX h1
      · rw [ite_eq_right hr] at h ⊢; exact HUintPrimWp_mono hK h

/-- Fast-path helper for `Nat.add` on small tagged scalars (no overflow). -/
public theorem HNatPrimWp_add_fast {rt : BitVec 64} {a b : BitVec 64} {K : HPost} {X : HXPost}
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
  have hzero : (((a &&& b) &&& 1#64) == 0#64) = false := beq_false_of_ne hne
  have hovf : decide ((a - 1#64) + b < b) = false := decide_eq_false hnoovf
  change (match if (((a &&& b) &&& 1#64) == 0#64) = true then none
      else if (!decide (a - 1#64 + b < b)) = true then some (Word.i64 ((a - 1#64) + b))
      else none with
    | some w => K w σ
    | none => HNatArithSlowWp rt 1 a b 64 K σ)
  rw [hzero, hovf]; exact hK

end LeanQbe.T.LeanLCNF.Sem
