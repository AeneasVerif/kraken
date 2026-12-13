/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WP
public import LeanQbe.T.Wf
public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Tup
public import LeanQbe.T.Logic.Rep.Array
public import LeanQbe.T.Logic.Rep.Slice
public import LeanQbe.T.Logic.Rep.Functor
import LeanQbe.T.TyLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rep.FrameCalcTactics
meta import LeanQbe.T.Logic.Rep.FrameCalcTactics

/-!
# Layer-B1 Representation-Polymorphic PHOAS Combinators (`Logic.Rep.OpsRep`)

Verified Layer-B1 PHOAS combinators over `OpsRep α` and `CmpOps`:
* `OpsCode size abi` & `OpsRep α`: computable CPS PHOAS emitters (`emitLoadArg`, `emitSwap`)
  across `.regHandle`, `.sroa` (`SroaFields`), and `.memOnly` (`emitSwapBytes`).
* `CmpOps γ R` & `sortSpec`: strict weak ordering comparator bundle and in-place sort contract.
* `genForEach` & `genHeapSort`: computable PHOAS `Func` generators proved `Wf` and `FuncSatisfies`
  once and for all `R : OpsRep α` across `.regHandle`, `.sroa`, and `.memOnly` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T

/-! ## 1. Core Exposed Structures, PHOAS Emitters, and Layer-B1 Combinators -/

@[expose] public section

/-- Computable field-offset schedule for loading an `.sroa ts` register tuple from a base pointer.
-/
inductive SroaFields : List Ty → Type
  | nil  : SroaFields []
  | cons : {ts : List Ty} → (t : Ty) → (off : Nat) → SroaFields ts → SroaFields (t :: ts)

/-- Emit sequential field loads at fixed byte offsets from `base` into a right-nested `Tup`. -/
def SroaFields.emitLoad {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {ts : List Ty} → SroaFields ts → Arg V i64 →
    (Tup (Arg V) ts → Expr V L rs) → Expr V L rs
  | [], .nil, _, k => k ()
  | _ :: _, .cons t off rest, base, k =>
    .let_ (op2 (.add i64) base (.imm (BitVec.ofNat 64 off))) fun (addr, ()) =>
    .load t (.var addr) fun v => rest.emitLoad base fun tail => k ((.var v, tail))

/-- Byte-slice validity witness linking `SroaFields ts` offsets in `bs` to `Tup Val ts`. -/
def SroaFields.ValidBytes (bs : List UInt8) :
    {ts : List Ty} → SroaFields ts → Tup Val ts → Prop
  | [], .nil, () => True
  | t :: _, .cons _ off rest, (v, vs) =>
    t.size = 8 * t.bytes ∧ off + t.bytes ≤ bs.length ∧
    (bs.drop off).take t.bytes = scalarToBytes t v ∧ rest.ValidBytes bs vs

/-- Computable `loop1` byte-by-byte swapper exchanging `size` bytes between `p₁` and `p₂`. -/
def emitSwapBytes {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (size : Nat) (p₁ p₂ : Arg V i64) (k : Expr V L rs) : Expr V L rs :=
  loop1 (ts := [i64])
    (fun lbl (off, ()) =>
      .let_ (op2 (.ult i64) (.var off) (.imm (BitVec.ofNat 64 size))) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.add i64) p₁ (.var off)) fun (a₁, ()) =>
         .let_ (op2 (.add i64) p₂ (.var off)) fun (a₂, ()) =>
         .load i8 (.var a₁) fun b₁ =>
         .load i8 (.var a₂) fun b₂ =>
         .store (t := i8) (.var b₂) (.var a₁)
           (.store (t := i8) (.var b₁) (.var a₂)
             (.let_ (op2 (.add i64) (.var off) (.imm 1#64)) fun (off', ()) =>
              .jump lbl (.var off', ()))))
        k)
    (fun lbl => .jump lbl (.imm 0#64, ()))

/-- Computable Layer-B1 PHOAS IR emitter bundle indexed by `(size, abi)`. -/
structure OpsCode (size : Nat) (abi : AbiClass) where
  emitLoadArg : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
    Arg V i64 → (Tup (Arg V) abi.valTys → Expr V L rs) → Expr V L rs
  emitSwap : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
    Arg V i64 → Arg V i64 → Expr V L rs → Expr V L rs

/-- Computable `.regHandle t` `OpsCode` (1-load argument read, 4-instruction register swap). -/
def OpsCode.regHandle (size : Nat) (t : Ty) : OpsCode size (.regHandle t) where
  emitLoadArg := fun p k => .load t p fun v => k (.var v, ())
  emitSwap := fun p₁ p₂ k =>
    .load t p₁ fun v₁ => .load t p₂ fun v₂ => .store (.var v₂) p₁ (.store (.var v₁) p₂ k)

/-- Computable scalar `OpsCode t.bytes (.regHandle t)`. -/
def OpsCode.scalar (t : Ty) : OpsCode t.bytes (.regHandle t) := OpsCode.regHandle t.bytes t

/-- Computable `.sroa ts` `OpsCode` (offset-scheduled field loads + byte-loop swap). -/
def OpsCode.sroa (size : Nat) {ts : List Ty} (fields : SroaFields ts) :
    OpsCode size (.sroa ts) where
  emitLoadArg := fun p k => fields.emitLoad p k
  emitSwap := fun p₁ p₂ k => emitSwapBytes size p₁ p₂ k

/-- Computable `.memOnly` `OpsCode` (zero-instruction pointer argument + byte-loop swap). -/
def OpsCode.memOnly (size : Nat) : OpsCode size .memOnly where
  emitLoadArg := fun p k => k (p, ())
  emitSwap := fun p₁ p₂ k => emitSwapBytes size p₁ p₂ k

/-- Verified Layer-B1 representation bundle pairing `rep : Rep α` with `OpsCode` and laws. -/
structure OpsRep (α : Type) where
  rep  : Rep α
  code : OpsCode rep.size rep.abi
  wf_emitLoadArg :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
      {k₁ : Tup (Arg V₁) rep.abi.valTys → Expr V₁ L₁ rs}
      {k₂ : Tup (Arg V₂) rep.abi.valTys → Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ →
      (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) rep.abi.valTys)
         (vs₂ : Tup (Arg V₂) rep.abi.valTys),
        (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
      Wf G D (code.emitLoadArg p₁ k₁) (code.emitLoadArg p₂ k₂)
  wf_emitSwap :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
      {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ → ArgRel G i64 q₁ q₂ → Wf G D k₁ k₂ →
      Wf G D (code.emitSwap p₁ q₁ k₁) (code.emitSwap p₂ q₂ k₂)
  wp_emitLoadArg :
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) rep.abi.valTys → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) rep.abi.valTys) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a → wp Γ Q X (k vs) m) →
      wp Γ Q X (code.emitLoadArg p k) m
  wp_emitSwap :
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p₁ p₂ : Arg Val i64) (a b : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Expr Val Cont rs),
      (rep.atPtr p₁.val a ⋆ rep.atPtr p₂.val b ⋆ F) m →
      (∀ m', (rep.atPtr p₁.val b ⋆ rep.atPtr p₂.val a ⋆ F) m' → wp Γ Q X k m') →
      wp Γ Q X (code.emitSwap p₁ p₂ k) m

/-- Layer-B1 comparator bundle pairing `R : OpsRep α` with `cmpSym` and strict weak order laws. -/
structure CmpOps {α : Type} (γ : Type) (R : OpsRep α) where
  rCmp        : Rep γ
  cmpSym      : Sym
  lt          : γ → α → α → Bool
  irrefl      : ∀ c a, lt c a a = false
  asym        : ∀ c a b, lt c a b = true → lt c b a = false
  trans       : ∀ c a b d, lt c a b = true → lt c b d = true → lt c a d = true
  trans_equiv : ∀ c a b d,
    lt c a b = false → lt c b a = false →
    lt c b d = false → lt c d b = false → lt c a d = false ∧ lt c d a = false

/-- Project the underlying `CmpSpec γ α` from `C : CmpOps γ R`. -/
@[reducible] def CmpOps.toCmpSpec {α γ : Type} {R : OpsRep α} (C : CmpOps γ R) : CmpSpec γ α :=
  ⟨C.rCmp, R.rep, C.lt, C.irrefl, C.asym, C.trans, C.trans_equiv⟩

/-- Build `CmpOps γ R` from an existing `S : CmpSpec γ α` with `S.rElem = R.rep`. -/
@[reducible] def CmpOps.ofSpec {α γ : Type} (R : OpsRep α) (cmpSym : Sym) (S : CmpSpec γ α) :
    CmpOps γ R :=
  ⟨S.rCmp, cmpSym, S.lt, S.irrefl, S.asym, S.trans, S.trans_equiv⟩

/-- Representation-polymorphic in-place sort contract over `arrayBy C.rElem` and `CmpSpec`. -/
def sortSpec {γ α : Type} (C : CmpSpec γ α) : Spec (i64 :: i64 :: C.rCmp.abi.valTys) [] :=
  fun args m Q _ =>
    let pData := args.1; let len := args.2.1; let cmpArgs := args.2.2
    ∃ (xs : List α) (c : γ) (R_fr : Mem 64 → Prop),
      len.toNat = xs.length ∧ C.rElem.Fits pData xs.length ∧
      (arrayBy C.rElem pData xs ⋆ C.rCmp.argPred cmpArgs c ⋆ R_fr) m ∧
      ∀ (xs' : List α) m', xs'.Perm xs → xs'.Pairwise (fun a b => C.lt c b a = false) →
        (arrayBy C.rElem pData xs' ⋆ C.rCmp.argPred cmpArgs c ⋆ R_fr) m' → Q () m'

/-- Functional swap of elements at indices `i` and `j` in `xs : List α`. -/
def listSwap {α : Type} (xs : List α) (i j : Nat) : List α :=
  if h : i < xs.length ∧ j < xs.length then (xs.set i (xs[j]'h.2)).set j (xs[i]'h.1) else xs

/-- Computable Layer-B1 `for_each` PHOAS `Func` body parameterized solely by `OpsCode`. -/
def genForEachBody {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (funAbi : AbiClass) (fnSym : Sym) :
    Func (i64 :: i64 :: funAbi.valTys) [] :=
  fun _V _L args =>
    let pData : Arg _V i64 := .var args.1
    let len   : Arg _V i64 := .var args.2.1
    let fVars : Tup (Arg _V) funAbi.valTys := args.2.2.map (fun _ => Arg.var)
    loop1 (ts := [i64])
      (fun lbl (i, ()) =>
        .let_ (op2 (.ult i64) (.var i) len) fun (cond, ()) =>
        .jnz (.var cond)
          (.let_ (op2 (.mul i64) (.var i) (.imm (BitVec.ofNat 64 size))) fun (off, ()) =>
           .let_ (op2 (.add i64) pData (.var off)) fun (addr, ()) =>
           code.emitLoadArg (.var addr) fun elemArgs =>
           .call fnSym (bs := []) (fVars.append elemArgs) fun _ =>
           .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i', ()) => .jump lbl (.var i', ()))
          (.ret ()))
      (fun lbl => .jump lbl (.imm 0#64, ()))

/-- Layer-B1 `for_each` combinator specialized to `(R : OpsRep α)` and `(F : FunctorSpec)`. -/
abbrev genForEach {γ α σ : Type} (R : OpsRep α) (F : FunctorSpec γ α Unit σ) (fnSym : Sym) :
    Func (i64 :: i64 :: F.rFun.abi.valTys) [] :=
  genForEachBody R.code F.rFun.abi fnSym

/-- Compare distinct array elements `i` and `j` via `cmpSym(cmpVars, a[i], a[j])`. -/
def emitCmpAt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym)
    (pData : Arg V i64) (cmpVars : Tup (Arg V) cmpAbi.valTys)
    (i j : Arg V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  .let_ (op2 (.mul i64) i (.imm (BitVec.ofNat 64 size))) fun (off₁, ()) =>
  .let_ (op2 (.add i64) pData (.var off₁)) fun (a₁, ()) =>
  .let_ (op2 (.mul i64) j (.imm (BitVec.ofNat 64 size))) fun (off₂, ()) =>
  .let_ (op2 (.add i64) pData (.var off₂)) fun (a₂, ()) =>
  code.emitLoadArg (.var a₁) fun vs₁ =>
  code.emitLoadArg (.var a₂) fun vs₂ =>
  .call cmpSym (bs := [.bool]) (cmpVars.append (vs₁.append vs₂)) fun (res, ()) => k res

/-- Swap distinct array elements `i` and `j` in place via `code.emitSwap`. -/
def emitSwapAt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (pData i j : Arg V i64) (k : Expr V L rs) : Expr V L rs :=
  .let_ (op2 (.mul i64) i (.imm (BitVec.ofNat 64 size))) fun (off₁, ()) =>
  .let_ (op2 (.add i64) pData (.var off₁)) fun (a₁, ()) =>
  .let_ (op2 (.mul i64) j (.imm (BitVec.ofNat 64 size))) fun (off₂, ()) =>
  .let_ (op2 (.add i64) pData (.var off₂)) fun (a₂, ()) =>
  code.emitSwap (.var a₁) (.var a₂) k

/-- Max-heap sift-down of `lo` within `[lo, hi)`. -/
def emitSiftDown {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym)
    (pData : Arg V i64) (cmpVars : Tup (Arg V) cmpAbi.valTys)
    (lo hi : Arg V i64) (k : Expr V L rs) : Expr V L rs :=
  .group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
    let exitJ := Js.1
    .let_ (op2 (.lshr i64) hi (.imm 1#64)) fun (half, ()) =>
    loop1 (ts := [i64])
      (fun siftLbl (r, ()) =>
        .let_ (op2 (.ult i64) (.var r) (.var half)) fun (hasLeft, ()) =>
        .jnz (.var hasLeft)
          (.let_ (op2 (.mul i64) (.var r) (.imm 2#64)) fun (r2, ()) =>
           .let_ (op2 (.add i64) (.var r2) (.imm 1#64)) fun (left, ()) =>
           .let_ (op2 (.add i64) (.var left) (.imm 1#64)) fun (right, ()) =>
           .group (sig := [[i64]])
             (fun _ => .cons (fun (best, ()) =>
               emitCmpAt code cmpAbi cmpSym pData cmpVars (.var r) (.var best) fun ltRB =>
               .jnz (.var ltRB)
                 (emitSwapAt code pData (.var r) (.var best) (.jump siftLbl (.var best, ())))
                 (.jump exitJ ())) .nil)
             fun JsPick =>
               let pickJ := JsPick.1
               .let_ (op2 (.ult i64) (.var right) hi) fun (hasRight, ()) =>
               .jnz (.var hasRight)
                 (emitCmpAt code cmpAbi cmpSym pData cmpVars (.var left) (.var right) fun ltLR =>
                  .let_ (op3 (.select i64) (.var ltLR) (.var right) (.var left)) fun (b, ()) =>
                  .jump pickJ (.var b, ()))
                 (.jump pickJ (.var left, ())))
          (.jump exitJ ()))
      (fun siftLbl => .jump siftLbl (lo, ()))

/-- Computable Layer-B1 `O(n log n)` in-place heapsort PHOAS `Func` body. -/
def genHeapSortBody {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym) :
    Func (i64 :: i64 :: cmpAbi.valTys) [] :=
  fun _V _L args =>
    let pData   : Arg _V i64 := .var args.1
    let len     : Arg _V i64 := .var args.2.1
    let cmpVars : Tup (Arg _V) cmpAbi.valTys := args.2.2.map (fun _ => Arg.var)
    .let_ (op2 (.ule i64) len (.imm 1#64)) fun (small, ()) =>
    .jnz (.var small) (.ret ())
      (.let_ (op2 (.lshr i64) len (.imm 1#64)) fun (half, ()) =>
       loop1 (ts := [i64])
         (fun buildLbl (lo, ()) =>
           .let_ (op2 (.ugt i64) (.var lo) (.imm 0#64)) fun (moreBuild, ()) =>
           .jnz (.var moreBuild)
             (.let_ (op2 (.sub i64) (.var lo) (.imm 1#64)) fun (lo', ()) =>
              emitSiftDown code cmpAbi cmpSym pData cmpVars (.var lo') len
                (.jump buildLbl (.var lo', ())))
             (loop1 (ts := [i64])
               (fun extLbl (hi, ()) =>
                 .let_ (op2 (.ugt i64) (.var hi) (.imm 1#64)) fun (moreExt, ()) =>
                 .jnz (.var moreExt)
                   (.let_ (op2 (.sub i64) (.var hi) (.imm 1#64)) fun (hi', ()) =>
                    emitSwapAt code pData (.imm 0#64) (.var hi')
                      (emitSiftDown code cmpAbi cmpSym pData cmpVars (.imm 0#64) (.var hi')
                        (.jump extLbl (.var hi', ()))))
                   (.ret ()))
               (fun extLbl => .jump extLbl (len, ()))))
         (fun buildLbl => .jump buildLbl (.var half, ())))

/-- Layer-B1 once-for-all verified heapsort combinator for `(R : OpsRep α)` and `(C : CmpOps γ R)`.
-/
abbrev genHeapSort {α γ : Type} (R : OpsRep α) (C : CmpOps γ R) :
    Func (i64 :: i64 :: C.rCmp.abi.valTys) [] :=
  genHeapSortBody R.code C.rCmp.abi C.cmpSym

end

/-! ## 2. Private Stepping & `AbiClass`-Parametric Kernel Combinators -/

private theorem wp_ult_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a b : Arg Val i64) (t e : Expr Val Cont rs) (m : Mem 64)
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (op2 (.ult i64) a b) fun (c, ()) => .jnz (.var c) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.le_of_not_lt (of_decide_eq_false h))⟩

private theorem wp_ugt_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a b : Arg Val i64) (t e : Expr Val Cont rs) (m : Mem 64)
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat ≤ b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (op2 (.ugt i64) a b) fun (c, ()) => .jnz (.var c) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.le_of_not_lt (of_decide_eq_false h))⟩

private theorem wp_ule_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a b : Arg Val i64) (t e : Expr Val Cont rs) (m : Mem 64)
    (ht : a.val.toNat ≤ b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat < a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (op2 (.ule i64) a b) fun (c, ()) => .jnz (.var c) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.lt_of_not_le (of_decide_eq_false h))⟩

private theorem wp_loop1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Cont [i64] → Tup Val [i64] → Expr Val Cont rs} {init : Arg Val i64}
    (Inv : Nat → BitVec 64 → Mem 64 → Prop) {n₀ : Nat}
    (hInit : Inv n₀ init.val m)
    (hbody : ∀ (J : Cont [i64]) n x mc,
      (∀ n' y m', n' < n → Inv n' y m' → J (y, ()) m') →
      Inv n x mc → wp Γ Q X (body J (x, ())) mc) :
    wp Γ Q X (loop1 body (fun lbl => .jump lbl (init, ()))) m :=
  wp_loop1 body _ (fun n (x, ()) mc => Inv n x mc)
    (fun J n (x, ()) mc ih h => hbody J n x mc (fun n' y m' hlt hy => ih n' (y, ()) m' hlt hy) h)
    (fun _ hJ => hJ n₀ (init.val, ()) m hInit)

private theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

private theorem bv64_sub1_toNat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem bv64_lshr1_toNat (x : BitVec 64) :
    (x >>> ((1#64).toNat % 64)).toNat = x.toNat / 2 := by
  change (x >>> 1).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem fits_len_lt64 {α : Type} {R : Rep α} {p : BitVec 64} {n : Nat}
    (hf : R.Fits p n) : n < 2 ^ 64 := by
  have := Nat.mul_le_mul_right n R.size_pos
  have := hf.1
  omega

private theorem pureSep_eq_self {α : Type} (x : α) : pureSep (x = x) = emp := by
  rw [propext ⟨fun _ => trivial, fun _ => rfl⟩, pureSep_true]

/-- Unified `.regHandle t` `emitLoadArg` WP combinator covering `scalar`, `bool`, & `mkRegHandle`.
-/
private theorem wp_cell_regHandle_load {α : Type} {sz : Nat} {t : Ty} (hle : t.bytes ≤ 2 ^ 64)
    (atPtr : BitVec 64 → α → Mem 64 → Prop) (argPred : Tup Val [t] → α → Mem 64 → Prop)
    (toReg : α → Val t)
    (hAt : ∀ p c, atPtr p c = cell (t := t) p (toReg c))
    (hArg : ∀ (vs : Tup Val [t]) c, argPred vs c = pureSep (vs.1 = toReg c))
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p : Arg Val i64) (a : α) (F : Mem 64 → Prop) (m : Mem 64)
    (k : Tup (Arg Val) [t] → Expr Val Cont rs)
    (hm : (atPtr p.val a ⋆ F) m)
    (hk : ∀ (vs : Tup (Arg Val) [t]) (B : Mem 64 → Prop),
      (argPred (vals vs) a ⋆ B) = atPtr p.val a → wp Γ Q X (k vs) m) :
    wp Γ Q X ((OpsCode.regHandle sz t).emitLoadArg p k) m := by
  have hmC : (cell (t := t) p.val (toReg a) ⋆ F) m := by rwa [hAt] at hm
  refine ⟨toReg a, loadVal_cell hle hmC, hk (.var (toReg a), ()) (atPtr p.val a) ?_⟩
  rw [hArg]
  dsimp only [vals, Arg.val_var]
  rw [pureSep_eq_self, emp_sep]

/-- Unified `.regHandle t` `emitSwap` WP combinator covering `scalar`, `bool`, & `mkRegHandle`. -/
private theorem wp_cell_regHandle_swap {α : Type} {sz : Nat} {t : Ty} (hle : t.bytes ≤ 2 ^ 64)
    (atPtr : BitVec 64 → α → Mem 64 → Prop) (toReg : α → Val t)
    (hAt : ∀ p c, atPtr p c = cell (t := t) p (toReg c))
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p₁ p₂ : Arg Val i64) (a b : α) (F : Mem 64 → Prop) (m : Mem 64)
    (k : Expr Val Cont rs)
    (hm : (atPtr p₁.val a ⋆ atPtr p₂.val b ⋆ F) m)
    (hk : ∀ m', (atPtr p₁.val b ⋆ atPtr p₂.val a ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X ((OpsCode.regHandle sz t).emitSwap p₁ p₂ k) m := by
  rw [hAt p₁.val a, hAt p₂.val b] at hm
  have hm1 : (cell (t := t) p₁.val (toReg a) ⋆ (cell (t := t) p₂.val (toReg b) ⋆ F)) m := by
    sep_perm_rep hm
  have hm2 : (cell (t := t) p₂.val (toReg b) ⋆ (cell (t := t) p₁.val (toReg a) ⋆ F)) m := by
    sep_perm_rep hm1
  have ⟨hok1, hst1⟩ := store_cell (toReg b) hle hm1
  have hst1' : (cell (t := t) p₂.val (toReg b) ⋆ (cell (t := t) p₁.val (toReg b) ⋆ F))
      (storeMem m t p₁.val (toReg b)) := by sep_perm_rep hst1
  have ⟨hok2, hst2⟩ := store_cell (toReg a) hle hst1'
  refine ⟨toReg a, loadVal_cell hle hm1, toReg b, loadVal_cell hle hm2, hok1, hok2, hk _ ?_⟩
  rw [hAt p₁.val b, hAt p₂.val a]
  sep_perm_rep hst2

/-! ## 3. Relational `Wf` Proofs & Canonical Multi-ABI `OpsRep` Constructors -/

@[simp] public theorem vals_map_var :
    {ts : List Ty} → (xs : Tup Val ts) → vals (xs.map fun _ => Arg.var) = xs
  | [], () => rfl
  | _ :: _, (_, xs) => congrArg (_ , ·) (vals_map_var xs)

public theorem trel_argRel_map_var {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → (xs₁ : Tup V₁ ts) → (xs₂ : Tup V₂ ts) →
    {G : Ctx V₁ V₂} → (∀ q ∈ Tup.zip xs₁ xs₂, q ∈ G) →
    TRel (ArgRel G) (xs₁.map fun _ => Arg.var) (xs₂.map fun _ => Arg.var)
  | [], (), (), _, _ => .nil
  | _ :: _, (_, xs₁), (_, xs₂), _, hG =>
    .cons (.var (hG _ List.mem_cons_self))
      (trel_argRel_map_var xs₁ xs₂ fun q hq => hG q (List.mem_cons_of_mem _ hq))

private theorem sub_id {α : Type} {A : List α} : ∀ q ∈ A, q ∈ A := fun _ h => h

private theorem sub_cons {α : Type} {x : α} {A B : List α} (h : ∀ q ∈ A, q ∈ B) :
    ∀ q ∈ A, q ∈ x :: B := fun q hq => List.mem_cons_of_mem _ (h q hq)

private theorem sub_trans {α : Type} {A B C : List α}
    (h₁ : ∀ q ∈ A, q ∈ B) (h₂ : ∀ q ∈ B, q ∈ C) : ∀ q ∈ A, q ∈ C :=
  fun q hq => h₂ q (h₁ q hq)

private theorem wf_op2 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {t u r : Ty} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (code : OpCode [t, u] [r])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} {b₁ : Arg V₁ u} {b₂ : Arg V₂ u}
    {k₁ : Tup V₁ [r] → Expr V₁ L₁ rs} {k₂ : Tup V₂ [r] → Expr V₂ L₂ rs}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G u b₁ b₂)
    (hk : ∀ (G' : Ctx V₁ V₂) (v₁ : V₁ r) (v₂ : V₂ r),
      (∀ q ∈ G, q ∈ G') → ArgRel G' r (.var v₁) (.var v₂) →
      Wf G' D (k₁ (v₁, ())) (k₂ (v₂, ()))) :
    Wf G D (.let_ (op2 code a₁ b₁) k₁) (.let_ (op2 code a₂ b₂) k₂) :=
  .let_ (.mk _ (.cons ha (.cons hb .nil))) fun (v₁, ()) (v₂, ()) =>
    hk _ v₁ v₂ (sub_cons sub_id) (.var List.mem_cons_self)

private theorem wf_op3 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {t u w r : Ty} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (code : OpCode [t, u, w] [r])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} {b₁ : Arg V₁ u} {b₂ : Arg V₂ u}
    {d₁ : Arg V₁ w} {d₂ : Arg V₂ w}
    {k₁ : Tup V₁ [r] → Expr V₁ L₁ rs} {k₂ : Tup V₂ [r] → Expr V₂ L₂ rs}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G u b₁ b₂) (hd : ArgRel G w d₁ d₂)
    (hk : ∀ (G' : Ctx V₁ V₂) (v₁ : V₁ r) (v₂ : V₂ r),
      (∀ q ∈ G, q ∈ G') → ArgRel G' r (.var v₁) (.var v₂) →
      Wf G' D (k₁ (v₁, ())) (k₂ (v₂, ()))) :
    Wf G D (.let_ (op3 code a₁ b₁ d₁) k₁) (.let_ (op3 code a₂ b₂ d₂) k₂) :=
  .let_ (.mk _ (.cons ha (.cons hb (.cons hd .nil)))) fun (v₁, ()) (v₂, ()) =>
    hk _ v₁ v₂ (sub_cons sub_id) (.var List.mem_cons_self)

private theorem wf_loop1_i64 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {body₁ : L₁ [i64] → Tup V₁ [i64] → Expr V₁ L₁ rs}
    {body₂ : L₂ [i64] → Tup V₂ [i64] → Expr V₂ L₂ rs}
    {init₁ : Arg V₁ i64} {init₂ : Arg V₂ i64} (hInit : ArgRel G i64 init₁ init₂)
    (hBody : ∀ (G' : Ctx V₁ V₂) (D' : Ctx L₁ L₂) (lbl₁ : L₁ [i64]) (lbl₂ : L₂ [i64])
      (x₁ : V₁ i64) (x₂ : V₂ i64),
      (∀ q ∈ G, q ∈ G') → (∀ q ∈ D, q ∈ D') → ⟨[i64], lbl₁, lbl₂⟩ ∈ D' →
      ArgRel G' i64 (.var x₁) (.var x₂) →
      Wf G' D' (body₁ lbl₁ (x₁, ())) (body₂ lbl₂ (x₂, ()))) :
    Wf G D (loop1 body₁ (fun lbl => .jump lbl (init₁, ())))
           (loop1 body₂ (fun lbl => .jump lbl (init₂, ()))) :=
  .group
    (fun (lbl₁, ()) (lbl₂, ()) => .cons
      (fun (x₁, ()) (x₂, ()) => hBody _ _ lbl₁ lbl₂ x₁ x₂
        (sub_cons sub_id) (sub_cons sub_id) List.mem_cons_self (.var List.mem_cons_self))
      .nil)
    (fun _ _ => .jump List.mem_cons_self (.cons hInit .nil))

public theorem wf_emitSwapBytes {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (size : Nat) {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hp : ArgRel G i64 p₁ p₂) (hq : ArgRel G i64 q₁ q₂) (hk : Wf G D k₁ k₂) :
    Wf G D (emitSwapBytes size p₁ q₁ k₁) (emitSwapBytes size p₂ q₂ k₂) :=
  wf_loop1_i64 (.imm _) fun _ _ _ _ _ _ hG0 hD0 hLbl hoff =>
    wf_op2 _ hoff (.imm _) fun _ _ _ h1 hCond =>
      .jnz hCond
        (wf_op2 _ (hp.weaken (sub_trans hG0 h1)) (hoff.weaken h1) fun _ _ _ h2 ha₁ =>
          wf_op2 _ (hq.weaken (sub_trans hG0 (sub_trans h1 h2)))
            (hoff.weaken (sub_trans h1 h2)) fun _ _ _ h3 ha₂ =>
            .load i8 (ha₁.weaken h3) fun _ _ =>
              .load i8 (ha₂.weaken (sub_cons sub_id)) fun _ _ =>
                have s2 := sub_cons (sub_cons sub_id)
                .store (.var List.mem_cons_self) (ha₁.weaken (sub_trans h3 s2))
                  (.store (.var (List.mem_cons_of_mem _ List.mem_cons_self)) (ha₂.weaken s2)
                    (wf_op2 _ (hoff.weaken (sub_trans h1 (sub_trans h2 (sub_trans h3 s2))))
                      (.imm _) fun _ _ _ _ hoff' => .jump hLbl (.cons hoff' .nil))))
        (hk.weaken (sub_trans hG0 h1) hD0)

public theorem SroaFields.wf_emitLoad {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {D : Ctx L₁ L₂} :
    {ts : List Ty} → (fields : SroaFields ts) →
    {G : Ctx V₁ V₂} → {p₁ : Arg V₁ i64} → {p₂ : Arg V₂ i64} →
    {k₁ : Tup (Arg V₁) ts → Expr V₁ L₁ rs} → {k₂ : Tup (Arg V₂) ts → Expr V₂ L₂ rs} →
    ArgRel G i64 p₁ p₂ →
    (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) ts) (vs₂ : Tup (Arg V₂) ts),
      (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
    Wf G D (fields.emitLoad p₁ k₁) (fields.emitLoad p₂ k₂)
  | [], .nil, _, _, _, _, _, _, hk => hk _ () () (fun _ h => h) .nil
  | _ :: _, .cons t off rest, _, _, _, _, _, hp, hk => by
    refine .let_ (.mk _ (.cons hp (.cons (.imm _) .nil))) fun _ _ =>
      .load t (.var List.mem_cons_self) fun v₁ v₂ =>
        rest.wf_emitLoad (hp.weaken fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          fun G' t₁ t₂ hSub hT => hk G' (.var v₁, t₁) (.var v₂, t₂)
            (fun _ h => hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
            (.cons (.var (hSub _ List.mem_cons_self)) hT)

private def byteToVal8 (b : UInt8) : BitVec 8 := scalarFromBytes i8 [b]

private theorem flatMap_byteToVal8 :
    ∀ bs : List UInt8, (bs.map byteToVal8).flatMap (scalarToBytes i8) = bs
  | [] => rfl
  | b :: bs => by
    rw [List.map_cons, List.flatMap_cons]
    change scalarToBytes i8 (scalarFromBytes i8 [b]) ++ _ = b :: bs
    rw [scalarToBytes_fromBytes i8 rfl [b] rfl, List.singleton_append, flatMap_byteToVal8 bs]

private theorem bytes_eq_array_i8 (p : BitVec 64) (bs : List UInt8) (hfit : bs.length ≤ 2 ^ 64) :
    bytes p bs = array (t := i8) p (bs.map byteToVal8) := by
  have hfit' : BytesRep.u8.size * (bs.map byteToVal8).length ≤ 2 ^ 64 := by
    change 1 * (bs.map byteToVal8).length ≤ 2 ^ 64; simpa using hfit
  rw [← arrayBy_u8_eq p (bs.map byteToVal8), arrayBy_eq_bytes BytesRep.u8 p _ hfit']
  change bytes p bs = bytes p ((bs.map byteToVal8).flatMap (scalarToBytes i8))
  rw [flatMap_byteToVal8 bs]

private theorem take_drop_set_step {α : Type} (xs ys : List α) {k : Nat}
    (hx : xs.length = ys.length) (hk : k < xs.length) :
    (ys.take k ++ xs.drop k).set k (ys[k]'(by omega)) = ys.take (k + 1) ++ xs.drop (k + 1) ∧
      (ys.take k ++ xs.drop k)[k]'(by
        rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega) =
      xs[k] := by
  have hlenTake : (ys.take k).length = k := List.length_take_of_le (by omega)
  have hdrop : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  refine ⟨?_, ?_⟩
  · rw [hdrop, List.set_append_right _ _ (by omega), hlenTake, Nat.sub_self, List.set_cons_zero,
      List.take_succ_eq_append_getElem (by omega), List.append_assoc, List.singleton_append]
  · rw [List.getElem_append_right (by omega)]
    simp only [hlenTake, Nat.sub_self, hdrop, List.getElem_cons_zero]

public theorem wp_emitSwapBytes {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (size : Nat) (hsz : size < 2 ^ 64)
    (p₁ p₂ : Arg Val i64) (bs₁ bs₂ : List UInt8)
    (hlen₁ : bs₁.length = size) (hlen₂ : bs₂.length = size)
    (F : Mem 64 → Prop) (m : Mem 64) (k : Expr Val Cont rs)
    (hm : (bytes p₁.val bs₁ ⋆ bytes p₂.val bs₂ ⋆ F) m)
    (hk : ∀ m', (bytes p₁.val bs₂ ⋆ bytes p₂.val bs₁ ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (emitSwapBytes size p₁ p₂ k) m := by
  let ys₁ := bs₁.map byteToVal8; let ys₂ := bs₂.map byteToVal8
  have hy₁ : ys₁.length = size := by simp [ys₁, hlen₁]
  have hy₂ : ys₂.length = size := by simp [ys₂, hlen₂]
  have hle : size ≤ 2 ^ 64 := Nat.le_of_lt hsz
  rw [bytes_eq_array_i8 p₁.val bs₁ (hlen₁ ▸ hle),
    bytes_eq_array_i8 p₂.val bs₂ (hlen₂ ▸ hle)] at hm
  refine wp_loop1_i64
    (fun rem off mc => off.toNat ≤ size ∧ rem = size - off.toNat ∧
      (array (t := i8) p₁.val (ys₂.take off.toNat ++ ys₁.drop off.toNat) ⋆
        array (t := i8) p₂.val (ys₁.take off.toNat ++ ys₂.drop off.toNat) ⋆ F) mc)
    (n₀ := size) ⟨Nat.zero_le _, Nat.sub_zero _, by simpa [ys₁, ys₂] using hm⟩
    fun _ _ off mc ih ⟨hoffLe, hrem, hmc⟩ => ?_
  have hszNat : (BitVec.ofNat 64 size).toNat = size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  refine wp_ult_jnz _ _ _ _ mc (fun hlt0 => ?_) (fun hge0 => ?_)
  · have hlt : off.toNat < size := by simpa [hszNat] using hlt0
    let mix₁ := ys₂.take off.toNat ++ ys₁.drop off.toNat
    let mix₂ := ys₁.take off.toNat ++ ys₂.drop off.toNat
    have hL₁ : off.toNat < mix₁.length := by
      dsimp only [mix₁]; rw [List.length_append, List.length_take_of_le (by omega),
        List.length_drop, hy₁]; omega
    have hL₂ : off.toNat < mix₂.length := by
      dsimp only [mix₂]; rw [List.length_append, List.length_take_of_le (by omega),
        List.length_drop, hy₂]; omega
    have ⟨hset₁, hget₁⟩ := take_drop_set_step ys₁ ys₂ (hy₁.trans hy₂.symm) (hy₁.symm ▸ hlt)
    have ⟨hset₂, hget₂⟩ := take_drop_set_step ys₂ ys₁ (hy₂.trans hy₁.symm) (hy₂.symm ▸ hlt)
    have hoffEq : BitVec.ofNat 64 (i8.bytes * off.toNat) = off := by
      change BitVec.ofNat 64 (1 * off.toNat) = off
      rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hmc1 : (array (t := i8) p₁.val mix₁ ⋆ (array (t := i8) p₂.val mix₂ ⋆ F)) mc := by
      change (array (t := i8) p₁.val mix₁ ⋆ array (t := i8) p₂.val mix₂ ⋆ F) mc at hmc
      sep_perm_rep hmc
    have hmc2 : (array (t := i8) p₂.val mix₂ ⋆ (array (t := i8) p₁.val mix₁ ⋆ F)) mc := by
      sep_perm_rep hmc1
    have hl₁ := loadVal_array (t := i8) (i := off.toNat) (by decide) hL₁ hmc1
    have hl₂ := loadVal_array (t := i8) (i := off.toNat) (by decide) hL₂ hmc2
    have ⟨hok₁, hst₁⟩ := store_array (t := i8) (i := off.toNat) (mix₂[off.toNat]'hL₂)
      (by decide) hL₁ hmc1
    rw [hoffEq] at hl₁ hl₂ hok₁ hst₁
    have hst₁' : (array (t := i8) p₂.val mix₂ ⋆
        (array (t := i8) p₁.val (mix₁.set off.toNat (mix₂[off.toNat]'hL₂)) ⋆ F))
        (storeMem mc i8 (p₁.val + off) (mix₂[off.toNat]'hL₂)) := by sep_perm_rep hst₁
    have ⟨hok₂, hst₂⟩ := store_array (t := i8) (i := off.toNat) (mix₁[off.toNat]'hL₁)
      (by decide) hL₂ hst₁'
    rw [hoffEq] at hok₂ hst₂
    refine ⟨mix₁[off.toNat]'hL₁, hl₁, mix₂[off.toNat]'hL₂, hl₂, hok₁, hok₂, ?_⟩
    apply ih (size - (off.toNat + 1)) (off + 1#64) _ (by omega)
    rw [bv64_add1_toNat (by omega)]
    refine ⟨by omega, rfl, ?_⟩
    have heq₁ : mix₁.set off.toNat (mix₂[off.toNat]'hL₂) =
        ys₂.take (off.toNat + 1) ++ ys₁.drop (off.toNat + 1) := by
      dsimp only [mix₁, mix₂]; rwa [hget₂]
    have heq₂ : mix₂.set off.toNat (mix₁[off.toNat]'hL₁) =
        ys₁.take (off.toNat + 1) ++ ys₂.drop (off.toNat + 1) := by
      dsimp only [mix₁, mix₂]; rwa [hget₁]
    rw [heq₁, heq₂] at hst₂
    sep_perm_rep hst₂
  · have heq : off.toNat = size := by simp only [Arg.val_var, Arg.val_imm, hszNat] at hge0; omega
    rw [heq, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil, List.append_nil,
      ← bytes_eq_array_i8 p₁.val bs₂ (hlen₂ ▸ hle),
      ← bytes_eq_array_i8 p₂.val bs₁ (hlen₁ ▸ hle)] at hmc
    exact hk mc hmc

private theorem loadVal_bytes_slice {p : BitVec 64} {bs : List UInt8}
    {t : Ty} {off : Nat} {v : Val t} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : bs.length ≤ 2 ^ 64) (_ht : t.size = 8 * t.bytes)
    (hoff : off + t.bytes ≤ bs.length)
    (hslice : (bs.drop off).take t.bytes = scalarToBytes t v)
    (hm : (bytes p bs ⋆ F) m) :
    loadVal m t (p + BitVec.ofNat 64 off) = some v := by
  let pre := bs.take off; let mid := (bs.drop off).take t.bytes; let suf := bs.drop (off + t.bytes)
  have hpreL : pre.length = off := List.length_take_of_le (by omega)
  have hmidL : mid.length = t.bytes :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hsufL : suf.length = bs.length - (off + t.bytes) := List.length_drop
  have hbsEq : bs = pre ++ (mid ++ suf) := by
    dsimp only [pre, mid, suf]; rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h1 : bytes p bs = (bytes p pre ⋆ bytes (p + BitVec.ofNat 64 off) (mid ++ suf)) := by
    conv => lhs; rw [hbsEq]
    simpa only [bytes, hpreL] using Mem.At_append_sep pre (mid ++ suf) p
      (by rw [hpreL, List.length_append, hmidL, hsufL]; omega)
  have h2 : bytes (p + BitVec.ofNat 64 off) (mid ++ suf) =
      (cell (t := t) (p + BitVec.ofNat 64 off) v ⋆
        bytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 t.bytes) suf) := by
    have ha := Mem.At_append_sep mid suf (p + BitVec.ofNat 64 off) (by rw [hmidL, hsufL]; omega)
    rw [hmidL] at ha; conv at ha => rhs; rw [show mid = scalarToBytes t v from hslice]
    exact ha
  rw [h1, h2] at hm
  have hmC : (cell (t := t) (p + BitVec.ofNat 64 off) v ⋆
      (bytes p pre ⋆ bytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 t.bytes) suf ⋆ F)) m := by
    sep_perm_rep hm
  exact loadVal_cell (by omega) hmC

public theorem SroaFields.wp_emitLoad {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {bs : List UInt8} (hfit : bs.length ≤ 2 ^ 64) (p : Arg Val i64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (bytes p.val bs ⋆ F) m) :
    {ts : List Ty} → (fields : SroaFields ts) → (regs : Tup Val ts) →
    fields.ValidBytes bs regs → (k : Tup (Arg Val) ts → Expr Val Cont rs) →
    (∀ vs : Tup (Arg Val) ts, vals vs = regs → wp Γ Q X (k vs) m) →
    wp Γ Q X (fields.emitLoad p k) m
  | [], .nil, (), _, _, hk => hk () rfl
  | _ :: _, .cons _ _ rest, (v, vsRegs), hvalid, _, hk =>
    let ⟨ht, hoff, hslice, hrest⟩ := hvalid
    ⟨v, loadVal_bytes_slice hfit ht hoff hslice hm,
      rest.wp_emitLoad hfit p hm vsRegs hrest _ fun tail htail =>
        hk (.var v, tail) (congrArg (v, ·) htail)⟩

public theorem wf_regHandle_emitLoadArg (sz : Nat) (t : Ty) :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
      {k₁ : Tup (Arg V₁) [t] → Expr V₁ L₁ rs} {k₂ : Tup (Arg V₂) [t] → Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ →
      (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) [t]) (vs₂ : Tup (Arg V₂) [t]),
        (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
      Wf G D ((OpsCode.regHandle sz t).emitLoadArg p₁ k₁)
        ((OpsCode.regHandle sz t).emitLoadArg p₂ k₂) :=
  fun hp hk => .load t hp fun _ _ =>
    hk _ _ _ (sub_cons sub_id) (.cons (.var List.mem_cons_self) .nil)

public theorem wf_regHandle_emitSwap (sz : Nat) (t : Ty) :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
      {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ → ArgRel G i64 q₁ q₂ → Wf G D k₁ k₂ →
      Wf G D ((OpsCode.regHandle sz t).emitSwap p₁ q₁ k₁)
        ((OpsCode.regHandle sz t).emitSwap p₂ q₂ k₂) :=
  fun hp hq hk => .load t hp fun _ _ =>
    .load t (hq.weaken (sub_cons sub_id)) fun _ _ =>
      let s2 := sub_cons (sub_cons sub_id)
      .store (.var List.mem_cons_self) (hp.weaken s2)
        (.store (.var (List.mem_cons_of_mem _ List.mem_cons_self)) (hq.weaken s2)
          (hk.weaken s2 sub_id))

public theorem wp_scalar_emitLoadArg (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes)
    (hle : t.bytes ≤ 2 ^ 64) :
    let rep := (BytesRep.scalar t h hpos).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : Val t) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) [t] → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) [t]) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a → wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.scalar t).emitLoadArg p k) m :=
  fun p a F m k hm hk =>
    wp_cell_regHandle_load hle (fun p c => cell (t := t) p c)
      (fun vs c => pureSep (vs.1 = c)) id (fun _ _ => rfl) (fun _ _ => rfl) p a F m k hm hk

public theorem wp_scalar_emitSwap (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes)
    (hle : t.bytes ≤ 2 ^ 64) :
    let rep := (BytesRep.scalar t h hpos).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p₁ p₂ : Arg Val i64) (a b : Val t) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Expr Val Cont rs),
      (rep.atPtr p₁.val a ⋆ rep.atPtr p₂.val b ⋆ F) m →
      (∀ m', (rep.atPtr p₁.val b ⋆ rep.atPtr p₂.val a ⋆ F) m' → wp Γ Q X k m') →
      wp Γ Q X ((OpsCode.scalar t).emitSwap p₁ p₂ k) m :=
  fun p₁ p₂ a b F m k hm hk =>
    wp_cell_regHandle_swap hle (fun p c => cell (t := t) p c) id (fun _ _ => rfl)
      p₁ p₂ a b F m k hm hk

public theorem wp_bool_emitLoadArg :
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : Bool) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) [.bool] → Expr Val Cont rs),
      (Rep.bool.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) [.bool]) (B : Mem 64 → Prop),
        (Rep.bool.argPred (vals vs) a ⋆ B) = Rep.bool.atPtr p.val a → wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.regHandle 1 .bool).emitLoadArg p k) m :=
  fun p a F m k hm hk => wp_cell_regHandle_load (by decide) Rep.bool.atPtr Rep.bool.argPred id
    (fun _ _ => rfl) (fun _ _ => rfl) p a F m k hm hk

public theorem wp_bool_emitSwap :
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p₁ p₂ : Arg Val i64) (a b : Bool) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Expr Val Cont rs),
      (Rep.bool.atPtr p₁.val a ⋆ Rep.bool.atPtr p₂.val b ⋆ F) m →
      (∀ m', (Rep.bool.atPtr p₁.val b ⋆ Rep.bool.atPtr p₂.val a ⋆ F) m' → wp Γ Q X k m') →
      wp Γ Q X ((OpsCode.regHandle 1 .bool).emitSwap p₁ p₂ k) m :=
  fun p₁ p₂ a b F m k hm hk => wp_cell_regHandle_swap (by decide) Rep.bool.atPtr id
    (fun _ _ => rfl) p₁ p₂ a b F m k hm hk

private theorem mkRegHandle_bytes_cell {α : Type} {sz w : Nat} (toReg : α → BitVec w)
    (toBytes : α → List UInt8) (hw : w = 8 * sz) (hszBytes : (Ty.bits w).bytes = sz)
    (hToBytes : ∀ a, Int.toBytes sz (toReg a).toInt = toBytes a) (p : BitVec 64) (c : α) :
    bytes p (toBytes c) = cell (t := .bits w) p (toReg c) := by
  dsimp only [cell, Ty.size, toBits]
  have heqW : 8 * (Ty.bits w).bytes = w := by rw [hszBytes, hw]
  have hInt : ((toReg c).setWidth (8 * (Ty.bits w).bytes)).toInt = (toReg c).toInt := by
    have : ∀ k (hk : k = w), ((toReg c).setWidth k).toInt = (toReg c).toInt := by
      rintro _ rfl; rw [BitVec.setWidth_eq]
    exact this _ heqW
  rw [hInt, hszBytes, hToBytes c]; rfl

public theorem wp_regHandle_emitLoadArg {α : Type} (sz al w : Nat) (toReg : α → BitVec w)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz) (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hw : w = 8 * sz) (hszBytes : (Ty.bits w).bytes = sz) (hszLe : sz ≤ 2 ^ 64)
    (hToBytes : ∀ a, Int.toBytes sz (toReg a).toInt = toBytes a) :
    let rep := (BytesRep.mkRegHandle sz al (.bits w) toReg toBytes fromBytes
      hszPos halPos hdvd hlen hfb surj htf).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) [.bits w] → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) [.bits w]) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a → wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.regHandle sz (.bits w)).emitLoadArg p k) m :=
  fun p a F m k hm hk =>
    wp_cell_regHandle_load (t := .bits w) (hszBytes ▸ hszLe) (fun p c => bytes p (toBytes c))
      (fun vs c => pureSep (vs.1 = toReg c)) toReg
      (mkRegHandle_bytes_cell toReg toBytes hw hszBytes hToBytes) (fun _ _ => rfl) p a F m k hm hk

public theorem wp_regHandle_emitSwap {α : Type} (sz al w : Nat) (toReg : α → BitVec w)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz) (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hw : w = 8 * sz) (hszBytes : (Ty.bits w).bytes = sz) (hszLe : sz ≤ 2 ^ 64)
    (hToBytes : ∀ a, Int.toBytes sz (toReg a).toInt = toBytes a) :
    let rep := (BytesRep.mkRegHandle sz al (.bits w) toReg toBytes fromBytes
      hszPos halPos hdvd hlen hfb surj htf).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p₁ p₂ : Arg Val i64) (a b : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Expr Val Cont rs),
      (rep.atPtr p₁.val a ⋆ rep.atPtr p₂.val b ⋆ F) m →
      (∀ m', (rep.atPtr p₁.val b ⋆ rep.atPtr p₂.val a ⋆ F) m' → wp Γ Q X k m') →
      wp Γ Q X ((OpsCode.regHandle sz (.bits w)).emitSwap p₁ p₂ k) m :=
  fun p₁ p₂ a b F m k hm hk =>
    wp_cell_regHandle_swap (t := .bits w) (hszBytes ▸ hszLe) (fun p c => bytes p (toBytes c)) toReg
      (mkRegHandle_bytes_cell toReg toBytes hw hszBytes hToBytes) p₁ p₂ a b F m k hm hk

public theorem wp_sroa_emitLoadArg {α : Type} (sz al : Nat) {ts : List Ty}
    (fields : SroaFields ts) (toRegs : α → Tup Val ts)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz) (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hszLt : sz < 2 ^ 64) (hValid : ∀ a, fields.ValidBytes (toBytes a) (toRegs a)) :
    let rep := (BytesRep.mkSroa sz al ts toRegs toBytes fromBytes
      hszPos halPos hdvd hlen hfb surj htf).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) ts → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) ts) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a → wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.sroa sz fields).emitLoadArg p k) m := by
  intro rep Γ rs Q X p a F m k hm hk
  refine fields.wp_emitLoad (by rw [hlen a]; exact Nat.le_of_lt hszLt) p hm (toRegs a)
    (hValid a) _ fun vs hvs => hk vs (rep.atPtr p.val a) ?_
  dsimp only [rep, BytesRep.mkSroa]
  rw [hvs, pureSep_eq_self, emp_sep]

public theorem wf_memOnly_emitLoadArg (sz : Nat) :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
      {k₁ : Tup (Arg V₁) [i64] → Expr V₁ L₁ rs} {k₂ : Tup (Arg V₂) [i64] → Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ →
      (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) [i64]) (vs₂ : Tup (Arg V₂) [i64]),
        (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
      Wf G D ((OpsCode.memOnly sz).emitLoadArg p₁ k₁)
        ((OpsCode.memOnly sz).emitLoadArg p₂ k₂) :=
  fun hp hk => hk _ _ _ sub_id (.cons hp .nil)

public theorem wp_memOnly_emitLoadArg {α : Type} (sz al : Nat)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz) (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs) :
    let rep := (BytesRep.mkMemOnly sz al toBytes fromBytes
      hszPos halPos hdvd hlen hfb surj htf).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) [i64] → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) [i64]) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a → wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.memOnly sz).emitLoadArg p k) m :=
  fun p _ _ _ _ _ hk => hk (p, ()) emp (sep_emp _)

@[expose] public section

@[reducible] def OpsRep.ofScalar (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes)
    (hle : t.bytes ≤ 2 ^ 64) : OpsRep (Val t) where
  rep := (BytesRep.scalar t h hpos).toRep
  code := OpsCode.scalar t
  wf_emitLoadArg := wf_regHandle_emitLoadArg t.bytes t
  wf_emitSwap := wf_regHandle_emitSwap t.bytes t
  wp_emitLoadArg := wp_scalar_emitLoadArg t h hpos hle
  wp_emitSwap := wp_scalar_emitSwap t h hpos hle

@[reducible] def OpsRep.ofBool : OpsRep Bool where
  rep := Rep.bool
  code := OpsCode.regHandle 1 .bool
  wf_emitLoadArg := wf_regHandle_emitLoadArg 1 .bool
  wf_emitSwap := wf_regHandle_emitSwap 1 .bool
  wp_emitLoadArg := wp_bool_emitLoadArg
  wp_emitSwap := wp_bool_emitSwap

@[reducible] def OpsRep.ofRegHandle {α : Type} (sz al w : Nat) (toReg : α → BitVec w)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz) (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hw : w = 8 * sz) (hszBytes : (Ty.bits w).bytes = sz) (hszLe : sz ≤ 2 ^ 64)
    (hToBytes : ∀ a, Int.toBytes sz (toReg a).toInt = toBytes a) : OpsRep α where
  rep := (BytesRep.mkRegHandle sz al (.bits w) toReg toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf).toRep
  code := OpsCode.regHandle sz (.bits w)
  wf_emitLoadArg := wf_regHandle_emitLoadArg sz (.bits w)
  wf_emitSwap := wf_regHandle_emitSwap sz (.bits w)
  wp_emitLoadArg := wp_regHandle_emitLoadArg sz al w toReg toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf hw hszBytes hszLe hToBytes
  wp_emitSwap := wp_regHandle_emitSwap sz al w toReg toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf hw hszBytes hszLe hToBytes

@[reducible] def OpsRep.ofSroa {α : Type} (sz al : Nat) {ts : List Ty}
    (fields : SroaFields ts) (toRegs : α → Tup Val ts)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz) (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hszLt : sz < 2 ^ 64) (hValid : ∀ a, fields.ValidBytes (toBytes a) (toRegs a)) : OpsRep α where
  rep := (BytesRep.mkSroa sz al ts toRegs toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf).toRep
  code := OpsCode.sroa sz fields
  wf_emitLoadArg := fun hp hk => fields.wf_emitLoad hp hk
  wf_emitSwap := fun hp hq hk => wf_emitSwapBytes sz hp hq hk
  wp_emitLoadArg := wp_sroa_emitLoadArg sz al fields toRegs toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf hszLt hValid
  wp_emitSwap := fun p₁ p₂ a b F m k hm hk =>
    wp_emitSwapBytes sz hszLt p₁ p₂ (toBytes a) (toBytes b) (hlen a) (hlen b) F m k hm hk

@[reducible] def OpsRep.ofMemOnly {α : Type} (sz al : Nat)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz) (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hszLt : sz < 2 ^ 64) : OpsRep α where
  rep := (BytesRep.mkMemOnly sz al toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf).toRep
  code := OpsCode.memOnly sz
  wf_emitLoadArg := wf_memOnly_emitLoadArg sz
  wf_emitSwap := fun hp hq hk => wf_emitSwapBytes sz hp hq hk
  wp_emitLoadArg := wp_memOnly_emitLoadArg sz al toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf
  wp_emitSwap := fun p₁ p₂ a b F m k hm hk =>
    wp_emitSwapBytes sz hszLt p₁ p₂ (toBytes a) (toBytes b) (hlen a) (hlen b) F m k hm hk

@[reducible] def OpsRep.u8   : OpsRep (BitVec 8)  := OpsRep.ofScalar i8  rfl (by decide) (by decide)
@[reducible] def OpsRep.u16  : OpsRep (BitVec 16) := OpsRep.ofScalar i16 rfl (by decide) (by decide)
@[reducible] def OpsRep.u32  : OpsRep (BitVec 32) := OpsRep.ofScalar i32 rfl (by decide) (by decide)
@[reducible] def OpsRep.u64  : OpsRep (BitVec 64) := OpsRep.ofScalar i64 rfl (by decide) (by decide)
@[reducible] def OpsRep.ptr  : OpsRep (BitVec 64) := OpsRep.u64
@[reducible] def OpsRep.bool : OpsRep Bool        := OpsRep.ofBool

end

/-! ## 4. Pure `listSwap`, `arrayBy` Two-Element Focusing, and Heapsort Algebra -/

private theorem listSwap_eq_set {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    listSwap xs i j = (xs.set i (xs[j]'hj)).set j (xs[i]'hi) :=
  dite_eq_left ⟨hi, hj⟩

@[simp] public theorem listSwap_length {α : Type} (xs : List α) (i j : Nat) :
    (listSwap xs i j).length = xs.length := by
  dsimp only [listSwap]; split <;> simp

public theorem listSwap_self {α : Type} (xs : List α) (i : Nat) :
    listSwap xs i i = xs := by
  dsimp only [listSwap]; split <;> simp

public theorem listSwap_getElem_left {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j)[i]'(by rw [listSwap_length]; exact hi) = xs[j] := by
  have h : (listSwap xs i j)[i]? = some (xs[j]'hj) := by
    rw [listSwap_eq_set xs hi hj]
    by_cases hij : j = i
    · subst hij; simp [hi]
    · rw [List.getElem?_set_ne hij, List.getElem?_set_self hi]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h)

public theorem listSwap_getElem_right {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j)[j]'(by rw [listSwap_length]; exact hj) = xs[i] := by
  have h : (listSwap xs i j)[j]? = some (xs[i]'hi) := by
    rw [listSwap_eq_set xs hi hj, List.getElem?_set_self (by simp [hj])]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h)

public theorem listSwap_getElem_other {α : Type} (xs : List α) {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (listSwap xs i j)[k]'(by rw [listSwap_length]; exact hk) = xs[k] := by
  have h : (listSwap xs i j)[k]? = some (xs[k]'hk) := by
    rw [listSwap_eq_set xs hi hj, List.getElem?_set_ne hkj.symm, List.getElem?_set_ne hki.symm,
      List.getElem?_eq_getElem hk]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h)

public theorem listSwap_comm {α : Type} (xs : List α) (i j : Nat) :
    listSwap xs i j = listSwap xs j i := by
  by_cases h : i < xs.length ∧ j < xs.length
  · rcases h with ⟨hi, hj⟩
    refine List.ext_getElem (by simp) fun k hk₁ _ => ?_
    rw [listSwap_length] at hk₁
    by_cases hki : k = i
    · subst hki; rw [listSwap_getElem_left xs hi hj, listSwap_getElem_right xs hj hi]
    · by_cases hkj : k = j
      · subst hkj; rw [listSwap_getElem_right xs hi hj, listSwap_getElem_left xs hj hi]
      · rw [listSwap_getElem_other xs hi hj hk₁ hki hkj,
          listSwap_getElem_other xs hj hi hk₁ hkj hki]
  · have h' : ¬ (j < xs.length ∧ i < xs.length) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
    dsimp only [listSwap]; rw [dite_eq_right h, dite_eq_right h']

private theorem perm_swap_mid {α : Type} (a b : α) :
    (mid suf : List α) → (a :: (mid ++ b :: suf)).Perm (b :: (mid ++ a :: suf))
  | [], suf => List.Perm.swap b a suf
  | m :: ms, suf =>
    (List.Perm.swap m a (ms ++ b :: suf)).trans
      ((List.Perm.cons m (perm_swap_mid a b ms suf)).trans (List.Perm.swap b m (ms ++ a :: suf)))

private theorem split_two_lt {α : Type} (xs : List α) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    let pre := xs.take i; let mid := (xs.drop (i + 1)).take (j - i - 1); let suf := xs.drop (j + 1)
    xs = pre ++ (xs[i]'(Nat.lt_trans hij hj) :: (mid ++ (xs[j]'hj :: suf))) ∧
      listSwap xs i j = pre ++ (xs[j]'hj :: (mid ++ (xs[i]'(Nat.lt_trans hij hj) :: suf))) ∧
      pre.length = i ∧ mid.length = j - i - 1 := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  let pre := xs.take i; let mid := (xs.drop (i + 1)).take (j - i - 1); let suf := xs.drop (j + 1)
  have hpreL : pre.length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hmidL : mid.length = j - i - 1 := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hxs : xs = pre ++ (xs[i]'hi :: (mid ++ (xs[j]'hj :: suf))) := by
    have h1 : xs = pre ++ (xs[i]'hi :: xs.drop (i + 1)) := by
      dsimp only [pre]; rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have h2 : xs.drop (i + 1) = mid ++ (xs[j]'hj :: suf) := by
      dsimp only [mid, suf]; rw [← List.drop_eq_getElem_cons hj]
      have hd : (xs.drop (i + 1)).drop (j - i - 1) = xs.drop j := by
        rw [List.drop_drop, show i + 1 + (j - i - 1) = j by omega]
      rw [← hd, List.take_append_drop]
    exact h1.trans (congrArg (fun t => pre ++ (xs[i]'hi :: t)) h2)
  refine ⟨hxs, ?_, hpreL, hmidL⟩
  rw [listSwap_eq_set xs hi hj]
  have hset1 : xs.set i (xs[j]'hj) = pre ++ (xs[j]'hj :: (mid ++ (xs[j]'hj :: suf))) := by
    conv => lhs; arg 1; rw [hxs]
    rw [List.set_append_right _ _ (by omega), hpreL, Nat.sub_self, List.set_cons_zero]
  rw [hset1, List.set_append_right _ _ (by omega), show j - pre.length = mid.length + 1 by omega,
    List.set_cons_succ, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]

public theorem listSwap_perm {α : Type} (xs : List α) (i j : Nat) :
    (listSwap xs i j).Perm xs := by
  by_cases h : i < xs.length ∧ j < xs.length
  · rcases h with ⟨hi, hj⟩
    by_cases hij : i = j
    · subst hij; rw [listSwap_self]
    · by_cases hlt : i < j
      · obtain ⟨hxs, hsw, _, _⟩ := split_two_lt xs hlt hj
        rw [hsw]; conv => rhs; rw [hxs]
        exact List.Perm.append_left _ (perm_swap_mid xs[j] xs[i] _ _)
      · obtain ⟨hxs, hsw, _, _⟩ := split_two_lt xs (show j < i by omega) hi
        rw [listSwap_comm, hsw]; conv => rhs; rw [hxs]
        exact List.Perm.append_left _ (perm_swap_mid xs[i] xs[j] _ _)
  · dsimp only [listSwap]; rw [dite_eq_right h]

public theorem listSwap_drop_of_lt {α : Type} (xs : List α) {i j hiBound : Nat}
    (hi : i < hiBound) (hj : j < hiBound) (hbound : hiBound ≤ xs.length) :
    (listSwap xs i j).drop hiBound = xs.drop hiBound := by
  rw [listSwap_eq_set xs (Nat.lt_of_lt_of_le hi hbound) (Nat.lt_of_lt_of_le hj hbound),
    List.drop_set_of_lt hj, List.drop_set_of_lt hi]

public theorem arrayBy_focus2_swap {α : Type} (R : Rep α) (base : BitVec 64)
    (xs : List α) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j) :
    ∃ Frame : Mem 64 → Prop,
      arrayBy R base xs =
        (R.atPtr (base + BitVec.ofNat 64 (R.size * i)) xs[i] ⋆
          R.atPtr (base + BitVec.ofNat 64 (R.size * j)) xs[j] ⋆ Frame) ∧
      arrayBy R base (listSwap xs i j) =
        (R.atPtr (base + BitVec.ofNat 64 (R.size * i)) xs[j] ⋆
          R.atPtr (base + BitVec.ofNat 64 (R.size * j)) xs[i] ⋆ Frame) := by
  suffices hOrd : ∀ {u v : Nat} (huv : u < v) (hv : v < xs.length),
      ∃ Frame : Mem 64 → Prop,
        arrayBy R base xs =
          (R.atPtr (base + BitVec.ofNat 64 (R.size * u)) (xs[u]'(Nat.lt_trans huv hv)) ⋆
            R.atPtr (base + BitVec.ofNat 64 (R.size * v)) (xs[v]'hv) ⋆ Frame) ∧
        arrayBy R base (listSwap xs u v) =
          (R.atPtr (base + BitVec.ofNat 64 (R.size * u)) (xs[v]'hv) ⋆
            R.atPtr (base + BitVec.ofNat 64 (R.size * v)) (xs[u]'(Nat.lt_trans huv hv)) ⋆ Frame) by
    by_cases hlt : i < j
    · exact hOrd hlt hj
    · obtain ⟨Frame, h1, h2⟩ := hOrd (show j < i by omega) hi
      exact ⟨Frame, by rw [h1]; sep_perm_rep, by rw [listSwap_comm, h2]; sep_perm_rep⟩
  intro u v huv hv
  obtain ⟨hxs, hsw, hpreL, hmidL⟩ := split_two_lt xs huv hv
  have hOffV : base + BitVec.ofNat 64 (R.size * u) + BitVec.ofNat 64 R.size +
      BitVec.ofNat 64 (R.size * (v - u - 1)) = base + BitVec.ofNat 64 (R.size * v) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    rw [show R.size * u + (R.size + R.size * (v - u - 1)) =
      R.size * (u + 1 + (v - u - 1)) by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc],
      show u + 1 + (v - u - 1) = v by omega]
  refine ⟨arrayBy R base (xs.take u) ⋆
    arrayBy R (base + BitVec.ofNat 64 (R.size * u) + BitVec.ofNat 64 R.size)
      ((xs.drop (u + 1)).take (v - u - 1)) ⋆
    arrayBy R (base + BitVec.ofNat 64 (R.size * v) + BitVec.ofNat 64 R.size) (xs.drop (v + 1)),
    ?_, ?_⟩
  · conv => lhs; rw [hxs]
    rw [arrayBy_append, hpreL, arrayBy_cons, arrayBy_append, hmidL, hOffV, arrayBy_cons]
    sep_perm_rep
  · rw [hsw, arrayBy_append, hpreL, arrayBy_cons, arrayBy_append, hmidL, hOffV, arrayBy_cons]
    sep_perm_rep

/-! ### Total-Preorder & Max-Heap Invariant Lemmas from `CmpSpec` -/

public theorem CmpSpec.le_refl {γ α : Type} (C : CmpSpec γ α) (c : γ) (a : α) :
    C.lt c a a = false := C.irrefl c a

public theorem CmpSpec.le_of_lt {γ α : Type} (C : CmpSpec γ α) (c : γ) {a b : α}
    (h : C.lt c a b = true) : C.lt c b a = false := C.asym c a b h

public theorem CmpSpec.le_trans {γ α : Type} (C : CmpSpec γ α) (c : γ) {a b d : α}
    (h₁ : C.lt c b a = false) (h₂ : C.lt c d b = false) : C.lt c d a = false := by
  cases hda : C.lt c d a with
  | false => rfl
  | true =>
    have hab : C.lt c a b = false := by
      cases h : C.lt c a b with
      | false => rfl
      | true => rw [C.trans c d a b hda h] at h₂; cases h₂
    have hbd : C.lt c b d = false := by
      cases h : C.lt c b d with
      | false => rfl
      | true => rw [C.trans c b d a h hda] at h₁; cases h₁
    rw [(C.trans_equiv c a b d hab h₁ hbd h₂).2] at hda; cases hda

/-- Max-heap invariant on slice `[lo, hi)` of `xs` (`∀ child < hi` of `p ∈ [lo, hi)`, `ch ≤ p`). -/
public def HeapRange {α : Type} (le : α → α → Prop) (xs : List α) (lo hi : Nat) : Prop :=
  hi ≤ xs.length ∧
    ∀ p ch, lo ≤ p → p < hi → (ch = 2 * p + 1 ∨ ch = 2 * p + 2) → ch < hi →
      ∀ (hcL : ch < xs.length) (hpL : p < xs.length), le (xs[ch]'hcL) (xs[p]'hpL)

private def SiftInv {α : Type} (le : α → α → Prop) (xs : List α) (lo hi r : Nat) : Prop :=
  lo ≤ r ∧ r < hi ∧ hi ≤ xs.length ∧
    (∀ p ch, lo ≤ p → p < hi → p ≠ r → (ch = 2 * p + 1 ∨ ch = 2 * p + 2) → ch < hi →
      ∀ (hcL : ch < xs.length) (hpL : p < xs.length), le (xs[ch]'hcL) (xs[p]'hpL)) ∧
    (∀ par ch, lo ≤ par → par < hi → (r = 2 * par + 1 ∨ r = 2 * par + 2) →
      (ch = 2 * r + 1 ∨ ch = 2 * r + 2) → ch < hi →
      ∀ (hcL : ch < xs.length) (hparL : par < xs.length), le (xs[ch]'hcL) (xs[par]'hparL))

private theorem siftInv_of_succ {α : Type} {le : α → α → Prop} {xs : List α} {lo hi : Nat}
    (hlo : lo < hi) (hHeap : HeapRange le xs (lo + 1) hi) : SiftInv le xs lo hi lo :=
  ⟨Nat.le_refl lo, hlo, hHeap.1,
    fun p ch hpLo hpHi _ hch hchHi hcL hpL => hHeap.2 p ch (by omega) hpHi hch hchHi hcL hpL,
    fun _ _ _ _ hrPar _ _ _ _ => by rcases hrPar with hr | hr <;> omega⟩

private theorem heapRange_of_siftInv_leaf {α : Type} {le : α → α → Prop}
    {xs : List α} {lo hi r : Nat} (hInv : SiftInv le xs lo hi r) (hLeaf : hi ≤ 2 * r + 1) :
    HeapRange le xs lo hi :=
  ⟨hInv.2.2.1, fun p ch hpLo hpHi hch hchHi hcL hpL =>
    if hpr : p = r then by subst hpr; rcases hch with rfl | rfl <;> omega
    else hInv.2.2.2.1 p ch hpLo hpHi hpr hch hchHi hcL hpL⟩

private theorem heapRange_of_siftInv_done {α : Type} {le : α → α → Prop}
    (hleTrans : ∀ {a b d}, le a b → le b d → le a d) {xs : List α} {lo hi r best : Nat}
    (hInv : SiftInv le xs lo hi r) (hbestLen : best < xs.length)
    (hDom : ∀ ch, (ch = 2 * r + 1 ∨ ch = 2 * r + 2) → ch < hi →
      ∀ (hcL : ch < xs.length), le (xs[ch]'hcL) (xs[best]'hbestLen))
    (hDone : ∀ (hrL : r < xs.length), le (xs[best]'hbestLen) (xs[r]'hrL)) :
    HeapRange le xs lo hi :=
  ⟨hInv.2.2.1, fun p ch hpLo hpHi hch hchHi hcL hpL =>
    if hpr : p = r then by subst hpr; exact hleTrans (hDom ch hch hchHi hcL) (hDone hpL)
    else hInv.2.2.2.1 p ch hpLo hpHi hpr hch hchHi hcL hpL⟩

private theorem siftInv_step_swap {α : Type} {le : α → α → Prop}
    {xs : List α} {lo hi r best : Nat} (hInv : SiftInv le xs lo hi r)
    (hbestChild : best = 2 * r + 1 ∨ best = 2 * r + 2)
    (hbestHi : best < hi) (hbestLen : best < xs.length)
    (hDom : ∀ ch, (ch = 2 * r + 1 ∨ ch = 2 * r + 2) → ch < hi →
      ∀ (hcL : ch < xs.length), le (xs[ch]'hcL) (xs[best]'hbestLen))
    (hLt : ∀ (hrL : r < xs.length), le (xs[r]'hrL) (xs[best]'hbestLen)) :
    SiftInv le (listSwap xs r best) lo hi best := by
  rcases hInv with ⟨_, hrHi, hhiLen, hRest, hGrand⟩
  have hrLen : r < xs.length := Nat.lt_of_lt_of_le hrHi hhiLen
  have hloBest : lo ≤ best := by rcases hbestChild with rfl | rfl <;> omega
  refine ⟨hloBest, hbestHi, by rw [listSwap_length]; exact hhiLen, ?_, ?_⟩
  · intro p ch hpLo hpHi hpNeBest hch hchHi hcL' hpL'
    have hpLen : p < xs.length := by simpa only [listSwap_length] using hpL'
    have hchLen : ch < xs.length := by simpa only [listSwap_length] using hcL'
    by_cases hpr : p = r
    · subst hpr; rw [listSwap_getElem_left xs hrLen hbestLen]
      by_cases hchBest : ch = best
      · subst hchBest; rw [listSwap_getElem_right xs hrLen hbestLen]; exact hLt hrLen
      · rw [listSwap_getElem_other xs hrLen hbestLen hchLen
          (by rcases hch with rfl | rfl <;> omega) hchBest]
        exact hDom ch hch hchHi hchLen
    · rw [listSwap_getElem_other xs hrLen hbestLen hpLen hpr hpNeBest]
      by_cases hchR : ch = r
      · subst hchR; rw [listSwap_getElem_left xs hrLen hbestLen]
        exact hGrand p best hpLo hpHi hch hbestChild hbestHi hbestLen hpLen
      · have hchNeBest : ch ≠ best := fun hEq => by
          subst hEq; rcases hch with h1 | h1 <;> rcases hbestChild with h2 | h2 <;> omega
        rw [listSwap_getElem_other xs hrLen hbestLen hchLen hchR hchNeBest]
        exact hRest p ch hpLo hpHi hpr hch hchHi hchLen hpLen
  · intro par ch _ _ hbestPar hchGrand hchHi hcL' _
    have hparEqR : par = r := by
      rcases hbestChild with h1 | h1 <;> rcases hbestPar with h2 | h2 <;> omega
    subst hparEqR
    have hchLen : ch < xs.length := by simpa only [listSwap_length] using hcL'
    rw [listSwap_getElem_left xs hrLen hbestLen,
      listSwap_getElem_other xs hrLen hbestLen hchLen
        (by rcases hbestChild with h1 | h1 <;> rcases hchGrand with h2 | h2 <;> omega)
        (by rcases hchGrand with rfl | rfl <;> omega)]
    exact hRest best ch hloBest hbestHi (by rcases hbestChild with rfl | rfl <;> omega)
      hchGrand hchHi hchLen hbestLen

public theorem heapRange_init_half {α : Type} (le : α → α → Prop) (xs : List α) :
    HeapRange le xs (xs.length / 2) xs.length :=
  ⟨Nat.le_refl _, fun _ _ _ _ hch _ _ _ => by rcases hch with rfl | rfl <;> omega⟩

public theorem heapRange_zero_max {α : Type} {le : α → α → Prop}
    (hleRefl : ∀ a, le a a) (hleTrans : ∀ {a b d}, le a b → le b d → le a d)
    {xs : List α} {hi : Nat} (hHeap : HeapRange le xs 0 hi) :
    ∀ k (_hk : k < hi) (hkL : k < xs.length) (h0L : 0 < xs.length), le (xs[k]'hkL) (xs[0]'h0L) := by
  obtain ⟨hhi, hH⟩ := hHeap
  intro k; induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk hkL h0L
    cases k with
    | zero => exact hleRefl _
    | succ m =>
      have hparLt : m / 2 < m + 1 := by omega
      have hparHi : m / 2 < hi := Nat.lt_trans hparLt hk
      have hparL : m / 2 < xs.length := Nat.lt_of_lt_of_le hparHi hhi
      exact hleTrans (hH (m / 2) (m + 1) (Nat.zero_le _) hparHi (by omega) hk hkL hparL)
        (ih (m / 2) hparLt hparHi hparL h0L)

private theorem heapRange_after_extract_swap {α : Type} {le : α → α → Prop}
    {xs : List α} {hi : Nat} (hhi : 1 < hi) (hHeap : HeapRange le xs 0 hi) :
    HeapRange le (listSwap xs 0 (hi - 1)) 1 (hi - 1) := by
  obtain ⟨hhiLe, hH⟩ := hHeap
  have h0L : 0 < xs.length := Nat.lt_of_lt_of_le (by omega) hhiLe
  have hlastL : hi - 1 < xs.length := Nat.lt_of_lt_of_le (by omega) hhiLe
  refine ⟨by rw [listSwap_length]; omega, fun p ch hpLo hpHi hch hchHi _ _ => ?_⟩
  rw [listSwap_getElem_other xs h0L hlastL (by omega)
      (by rcases hch with rfl | rfl <;> omega) (by omega),
    listSwap_getElem_other xs h0L hlastL (by omega) (by omega) (by omega)]
  exact hH p ch (Nat.zero_le _) (by omega) hch (by omega) (by omega) (by omega)

private theorem drop_pred_cons_getElem {α : Type} (xs : List α) {k : Nat}
    (hkPos : 0 < k) (hkLe : k ≤ xs.length) :
    xs.drop (k - 1) = (xs[k - 1]'(by omega)) :: xs.drop k := by
  conv => rhs; arg 2; rw [show k = (k - 1) + 1 by omega]
  exact List.drop_eq_getElem_cons (by omega)

/-! ## 5. Once-For-All Layer-B1 `Wf` and `WP` Soundness Theorems (`genForEach`, `genHeapSort`) -/

public theorem genForEachBody_wf {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (funAbi : AbiClass) (fnSym : Sym)
    (hwfLoad :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
        {k₁ : Tup (Arg V₁) elemAbi.valTys → Expr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) elemAbi.valTys → Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ →
        (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) elemAbi.valTys)
           (vs₂ : Tup (Arg V₂) elemAbi.valTys),
          (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
        Wf G D (code.emitLoadArg p₁ k₁) (code.emitLoadArg p₂ k₂)) :
    (genForEachBody code funAbi fnSym).Wf := by
  intro V₁ V₂ L₁ L₂ (p₁, n₁, f₁) (p₂, n₂, f₂)
  let G₀ : Ctx V₁ V₂ := ⟨i64, p₁, p₂⟩ :: ⟨i64, n₁, n₂⟩ :: Tup.zip f₁ f₂
  have hp : ArgRel G₀ i64 (.var p₁) (.var p₂) := .var List.mem_cons_self
  have hn : ArgRel G₀ i64 (.var n₁) (.var n₂) := .var (List.mem_cons_of_mem _ List.mem_cons_self)
  have hf := trel_argRel_map_var f₁ f₂ (G := G₀) (sub_cons (sub_cons sub_id))
  dsimp only [genForEachBody]
  apply wf_loop1_i64 (.imm 0#64)
  intro _ _ _ _ _ _ hG0 _ hLbl hi
  refine wf_op2 _ hi (hn.weaken hG0) fun _ _ _ h1 hCond => .jnz hCond ?_ (.ret .nil)
  refine wf_op2 _ (hi.weaken h1) (.imm _) fun _ _ _ h2 hoff =>
    wf_op2 _ (hp.weaken (sub_trans hG0 (sub_trans h1 h2))) hoff fun _ _ _ h3 ha =>
      hwfLoad ha fun _ _ _ h4 hvs =>
        have sI := sub_trans h1 (sub_trans h2 (sub_trans h3 h4))
        .call fnSym ((hf.argRel_weaken (sub_trans hG0 sI)).append hvs) fun () () =>
          wf_op2 _ (hi.weaken sI) (.imm _) fun _ _ _ _ hi' => .jump hLbl (.cons hi' .nil)

public theorem genForEach_wf {γ α σ : Type} (R : OpsRep α) (F : FunctorSpec γ α Unit σ)
    (fnSym : Sym) : (genForEach R F fnSym).Wf :=
  genForEachBody_wf R.code F.rFun.abi fnSym R.wf_emitLoadArg

/-- Once-for-all Layer-B1 soundness theorem for `genForEach` across all ABIs (`<= std3`). -/
public theorem genForEach_spec {γ α σ : Type} (R : OpsRep α) (F : FunctorSpec γ α Unit σ)
    (fnSym : Sym) (hArg : F.rArg = R.rep)
    (Γ : Env) (hFn : EnvHas Γ fnSym F.constVoidSpec) :
    FuncSatisfies Γ (genForEach R F fnSym) (forEachConstSpec F) := by
  rcases F with ⟨rFun, rArg, rRet, extState, hasPre, pre, pre_true, step⟩
  dsimp only at hArg; subst hArg
  intro (pData, len, fArgs) m Q X ⟨xs, c, s₀, R_fr, hlen, hfits, hSeqPre, hm, hQ⟩
  dsimp only at hlen hfits hm hQ
  have hnLt : xs.length < 2 ^ 64 := fits_len_lt64 hfits
  dsimp only [Func.wp, genForEach, genForEachBody]
  refine wp_loop1_i64
    (fun rem i mc => i.toNat ≤ xs.length ∧ rem = xs.length - i.toNat ∧
      ∃ s : σ,
        FoldRel (FunctorSpec.mk rFun R.rep rRet extState hasPre pre pre_true step).VoidStep
          (xs.take i.toNat) c s₀ c s ∧
        (arrayBy R.rep pData xs ⋆ rFun.argPred fArgs c ⋆ extState s ⋆ R_fr) mc)
    (n₀ := xs.length) ⟨Nat.zero_le _, Nat.sub_zero _, s₀, FoldRel.take_zero xs c s₀, hm⟩
    fun _ _ i mc ih ⟨_, _, s, hFold, hmc⟩ => ?_
  refine wp_ult_jnz _ _ _ _ mc (fun hlt0 => ?_) (fun hge0 => ?_)
  · have hiLt : i.toNat < xs.length := by simpa [hlen] using hlt0
    dsimp only [wp_let_op2, OpCode.wp, lift2, Arg.val_var, Arg.val_imm]
    rw [hfits.ptr_index_eq hiLt]
    have hFocus := arrayBy_focus R.rep pData xs hiLt
    let arrRest := arrayBy R.rep pData (xs.take i.toNat) ⋆
      arrayBy R.rep (pData + BitVec.ofNat 64 (R.rep.size * i.toNat + R.rep.size))
        (xs.drop (i.toNat + 1))
    have hmcFocus : (R.rep.atPtr (pData + BitVec.ofNat 64 (R.rep.size * i.toNat)) xs[i.toNat] ⋆
        (arrRest ⋆ rFun.argPred fArgs c ⋆ extState s ⋆ R_fr)) mc := by
      rw [hFocus] at hmc; dsimp only [arrRest]; sep_perm_rep hmc
    refine R.wp_emitLoadArg _ xs[i.toNat] _ mc _ hmcFocus fun elemArgs B hBorrow => ?_
    rw [Arg.val_var] at hBorrow
    refine wp_call_of_spec _ _ (hFn _ mc _ X ?_)
    dsimp only [FunctorSpec.constVoidSpec]
    rw [Tup.vals_append, vals_map_var fArgs, Tup.split_append]
    refine ⟨c, xs[i.toNat], s, B ⋆ arrRest ⋆ R_fr,
      FunctorSpec.seqPre_at (FunctorSpec.mk rFun R.rep rRet extState hasPre pre pre_true step)
        hiLt hSeqPre hFold.void_to_any,
      by rw [← hBorrow] at hmcFocus; sep_perm_rep hmcFocus,
      fun s' m' hStep hm' => ?_⟩
    apply ih (xs.length - (i.toNat + 1)) (i + 1#64) m' (by omega)
    rw [bv64_add1_toNat (by omega)]
    refine ⟨by omega, rfl, s', hFold.take_succ hiLt hStep, ?_⟩
    have hmR : (R.rep.atPtr (pData + BitVec.ofNat 64 (R.rep.size * i.toNat)) xs[i.toNat] ⋆
        arrRest ⋆ rFun.argPred fArgs c ⋆ extState s' ⋆ R_fr) m' := by
      rw [← hBorrow]; sep_perm_rep hm'
    rw [hFocus]; dsimp only [arrRest] at hmR; sep_perm_rep hmR
  · have heq : i.toNat = xs.length := by simp only [Arg.val_var, hlen] at hge0; omega
    rw [heq, List.take_length] at hFold
    exact hQ s mc hFold hmc

public theorem wf_emitCmpAt {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym)
    (hwfLoad :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
        {k₁ : Tup (Arg V₁) elemAbi.valTys → Expr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) elemAbi.valTys → Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ →
        (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) elemAbi.valTys)
           (vs₂ : Tup (Arg V₂) elemAbi.valTys),
          (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
        Wf G D (code.emitLoadArg p₁ k₁) (code.emitLoadArg p₂ k₂))
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {p₁ i₁ j₁ : Arg V₁ i64} {p₂ i₂ j₂ : Arg V₂ i64}
    {c₁ : Tup (Arg V₁) cmpAbi.valTys} {c₂ : Tup (Arg V₂) cmpAbi.valTys}
    {k₁ : V₁ .bool → Expr V₁ L₁ rs} {k₂ : V₂ .bool → Expr V₂ L₂ rs}
    (hp : ArgRel G i64 p₁ p₂) (hc : TRel (ArgRel G) c₁ c₂)
    (hi : ArgRel G i64 i₁ i₂) (hj : ArgRel G i64 j₁ j₂)
    (hk : ∀ (G' : Ctx V₁ V₂) (r₁ : V₁ .bool) (r₂ : V₂ .bool),
      (∀ q ∈ G, q ∈ G') → ⟨.bool, r₁, r₂⟩ ∈ G' → Wf G' D (k₁ r₁) (k₂ r₂)) :
    Wf G D (emitCmpAt code cmpAbi cmpSym p₁ c₁ i₁ j₁ k₁)
           (emitCmpAt code cmpAbi cmpSym p₂ c₂ i₂ j₂ k₂) :=
  wf_op2 _ hi (.imm _) fun _ _ _ h1 hoff₁ =>
    wf_op2 _ (hp.weaken h1) hoff₁ fun _ _ _ h2 ha₁ =>
      wf_op2 _ (hj.weaken (sub_trans h1 h2)) (.imm _) fun _ _ _ h3 hoff₂ =>
        wf_op2 _ (hp.weaken (sub_trans h1 (sub_trans h2 h3))) hoff₂ fun _ _ _ h4 ha₂ =>
          have s4 := sub_trans h1 (sub_trans h2 (sub_trans h3 h4))
          hwfLoad (ha₁.weaken (sub_trans h3 h4)) fun _ _ _ h5 hvs₁ =>
            hwfLoad (ha₂.weaken h5) fun _ _ _ h6 hvs₂ =>
              have s6 := sub_trans s4 (sub_trans h5 h6)
              .call cmpSym ((hc.argRel_weaken s6).append ((hvs₁.argRel_weaken h6).append hvs₂))
                fun (r₁, ()) (r₂, ()) =>
                  hk _ r₁ r₂ (sub_cons s6) List.mem_cons_self

public theorem wf_emitSwapAt {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass} (code : OpsCode size elemAbi)
    (hwfSwap :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
        {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ → ArgRel G i64 q₁ q₂ → Wf G D k₁ k₂ →
        Wf G D (code.emitSwap p₁ q₁ k₁) (code.emitSwap p₂ q₂ k₂))
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {p₁ i₁ j₁ : Arg V₁ i64} {p₂ i₂ j₂ : Arg V₂ i64}
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hp : ArgRel G i64 p₁ p₂) (hi : ArgRel G i64 i₁ i₂) (hj : ArgRel G i64 j₁ j₂)
    (hk : Wf G D k₁ k₂) :
    Wf G D (emitSwapAt code p₁ i₁ j₁ k₁) (emitSwapAt code p₂ i₂ j₂ k₂) :=
  wf_op2 _ hi (.imm _) fun _ _ _ h1 hoff₁ =>
    wf_op2 _ (hp.weaken h1) hoff₁ fun _ _ _ h2 ha₁ =>
      wf_op2 _ (hj.weaken (sub_trans h1 h2)) (.imm _) fun _ _ _ h3 hoff₂ =>
        wf_op2 _ (hp.weaken (sub_trans h1 (sub_trans h2 h3))) hoff₂ fun _ _ _ h4 ha₂ =>
          hwfSwap (ha₁.weaken (sub_trans h3 h4)) ha₂
            (hk.weaken (sub_trans h1 (sub_trans h2 (sub_trans h3 h4))) sub_id)

public theorem wf_emitSiftDown {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym)
    (hwfLoad :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
        {k₁ : Tup (Arg V₁) elemAbi.valTys → Expr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) elemAbi.valTys → Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ →
        (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) elemAbi.valTys)
           (vs₂ : Tup (Arg V₂) elemAbi.valTys),
          (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
        Wf G D (code.emitLoadArg p₁ k₁) (code.emitLoadArg p₂ k₂))
    (hwfSwap :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
        {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ → ArgRel G i64 q₁ q₂ → Wf G D k₁ k₂ →
        Wf G D (code.emitSwap p₁ q₁ k₁) (code.emitSwap p₂ q₂ k₂))
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {p₁ lo₁ hi₁ : Arg V₁ i64} {p₂ lo₂ hi₂ : Arg V₂ i64}
    {c₁ : Tup (Arg V₁) cmpAbi.valTys} {c₂ : Tup (Arg V₂) cmpAbi.valTys}
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hp : ArgRel G i64 p₁ p₂) (hc : TRel (ArgRel G) c₁ c₂)
    (hlo : ArgRel G i64 lo₁ lo₂) (hhi : ArgRel G i64 hi₁ hi₂) (hk : Wf G D k₁ k₂) :
    Wf G D (emitSiftDown code cmpAbi cmpSym p₁ c₁ lo₁ hi₁ k₁)
           (emitSiftDown code cmpAbi cmpSym p₂ c₂ lo₂ hi₂ k₂) := by
  refine .group (fun _ _ => .cons (fun () () => hk.weaken sub_id (sub_cons sub_id)) .nil)
    fun _ _ => wf_op2 _ hhi (.imm _) fun _ _ _ h1 hHalf =>
      wf_loop1_i64 (hlo.weaken h1) fun _ _ _ _ _ _ h2 hD2 hSift hr =>
        have hExit := hD2 _ List.mem_cons_self
        wf_op2 _ hr (hHalf.weaken h2) fun _ _ _ h3 hHasL =>
          .jnz hHasL ?_ (.jump hExit .nil)
  refine wf_op2 _ (hr.weaken h3) (.imm _) fun _ _ _ h4 hr2 =>
    wf_op2 _ hr2 (.imm _) fun _ _ _ h5 hLeft =>
      wf_op2 _ hLeft (.imm _) fun _ _ _ h6 hRight => ?_
  have sR := sub_trans h3 (sub_trans h4 (sub_trans h5 h6))
  have s0 := sub_trans h1 (sub_trans h2 sR)
  refine .group (fun _ _ => .cons (fun (_, ()) (_, ()) => ?_) .nil) fun _ _ => ?_
  · refine wf_emitCmpAt code cmpAbi cmpSym hwfLoad (hp.weaken (sub_cons s0))
      (hc.argRel_weaken (sub_cons s0)) (hr.weaken (sub_cons sR)) (.var List.mem_cons_self)
      fun _ _ _ hC hLtRB => .jnz (.var hLtRB) ?_ (.jump (List.mem_cons_of_mem _ hExit) .nil)
    exact wf_emitSwapAt code hwfSwap (hp.weaken (sub_trans (sub_cons s0) hC))
      (hr.weaken (sub_trans (sub_cons sR) hC)) (.var (hC _ List.mem_cons_self))
      (.jump (List.mem_cons_of_mem _ hSift) (.cons (.var (hC _ List.mem_cons_self)) .nil))
  · refine wf_op2 _ hRight (hhi.weaken s0) fun _ _ _ h7 hHasR =>
      .jnz hHasR ?_ (.jump List.mem_cons_self (.cons (hLeft.weaken (sub_trans h6 h7)) .nil))
    refine wf_emitCmpAt code cmpAbi cmpSym hwfLoad (hp.weaken (sub_trans s0 h7))
      (hc.argRel_weaken (sub_trans s0 h7)) (hLeft.weaken (sub_trans h6 h7)) (hRight.weaken h7)
      fun _ _ _ h8 hLtLR =>
        wf_op3 _ (.var hLtLR) (hRight.weaken (sub_trans h7 h8))
          (hLeft.weaken (sub_trans h6 (sub_trans h7 h8)))
          fun _ _ _ _ hb => .jump List.mem_cons_self (.cons hb .nil)

public theorem genHeapSortBody_wf {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym)
    (hwfLoad :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
        {k₁ : Tup (Arg V₁) elemAbi.valTys → Expr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) elemAbi.valTys → Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ →
        (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) elemAbi.valTys)
           (vs₂ : Tup (Arg V₂) elemAbi.valTys),
          (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
        Wf G D (code.emitLoadArg p₁ k₁) (code.emitLoadArg p₂ k₂))
    (hwfSwap :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
        {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ → ArgRel G i64 q₁ q₂ → Wf G D k₁ k₂ →
        Wf G D (code.emitSwap p₁ q₁ k₁) (code.emitSwap p₂ q₂ k₂)) :
    (genHeapSortBody code cmpAbi cmpSym).Wf := by
  intro V₁ V₂ L₁ L₂ (p₁, n₁, c₁) (p₂, n₂, c₂)
  let G₀ : Ctx V₁ V₂ := ⟨i64, p₁, p₂⟩ :: ⟨i64, n₁, n₂⟩ :: Tup.zip c₁ c₂
  have hp : ArgRel G₀ i64 (.var p₁) (.var p₂) := .var List.mem_cons_self
  have hn : ArgRel G₀ i64 (.var n₁) (.var n₂) := .var (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc := trel_argRel_map_var c₁ c₂ (G := G₀) (sub_cons (sub_cons sub_id))
  refine wf_op2 _ hn (.imm _) fun _ _ _ h1 hSmall => .jnz hSmall (.ret .nil) ?_
  refine wf_op2 _ (hn.weaken h1) (.imm _) fun _ _ _ h2 hHalf =>
    wf_loop1_i64 hHalf fun _ _ _ _ _ _ h3 _ hBuildJ hlo =>
      have s3 := sub_trans h1 (sub_trans h2 h3)
      wf_op2 _ hlo (.imm _) fun _ _ _ h4 hMoreB => .jnz hMoreB ?_ ?_
  · exact wf_op2 _ (hlo.weaken h4) (.imm _) fun _ _ _ h5 hlo' =>
      have s5 := sub_trans s3 (sub_trans h4 h5)
      wf_emitSiftDown code cmpAbi cmpSym hwfLoad hwfSwap (hp.weaken s5) (hc.argRel_weaken s5)
        hlo' (hn.weaken s5) (.jump hBuildJ (.cons hlo' .nil))
  · refine wf_loop1_i64 (hn.weaken (sub_trans s3 h4)) fun _ _ _ _ _ _ h5 _ hExtJ hhi =>
      wf_op2 _ hhi (.imm _) fun _ _ _ h6 hMoreE => .jnz hMoreE ?_ (.ret .nil)
    exact wf_op2 _ (hhi.weaken h6) (.imm _) fun _ _ _ h7 hhi' =>
      have s7 := sub_trans s3 (sub_trans h4 (sub_trans h5 (sub_trans h6 h7)))
      wf_emitSwapAt code hwfSwap (hp.weaken s7) (.imm _) hhi'
        (wf_emitSiftDown code cmpAbi cmpSym hwfLoad hwfSwap (hp.weaken s7) (hc.argRel_weaken s7)
          (.imm _) hhi' (.jump hExtJ (.cons hhi' .nil)))

public theorem genHeapSort_wf {α γ : Type} (R : OpsRep α) (C : CmpOps γ R) :
    (genHeapSort R C).Wf :=
  genHeapSortBody_wf R.code C.rCmp.abi C.cmpSym R.wf_emitLoadArg R.wf_emitSwap

public theorem wp_emitCmpAt {α γ : Type} (R : OpsRep α) (C : CmpOps γ R)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCmp : EnvHas Γ C.cmpSym C.toCmpSpec.cmpSpec)
    (pData : Arg Val i64) (cmpVars : Tup (Arg Val) C.rCmp.abi.valTys)
    (i j : Arg Val i64) (xs : List α) (c : γ) (R_fr : Mem 64 → Prop) (m : Mem 64)
    (hfits : R.rep.Fits pData.val xs.length)
    (hi : i.val.toNat < xs.length) (hj : j.val.toNat < xs.length)
    (hij : i.val.toNat ≠ j.val.toNat)
    (hm : (arrayBy R.rep pData.val xs ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m)
    (k : Val .bool → Expr Val Cont rs)
    (hk : ∀ m', (arrayBy R.rep pData.val xs ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m' →
      wp Γ Q X (k (C.lt c xs[i.val.toNat] xs[j.val.toNat])) m') :
    wp Γ Q X (emitCmpAt R.code C.rCmp.abi C.cmpSym pData cmpVars i j k) m := by
  dsimp only [emitCmpAt, wp_let_op2, OpCode.wp, lift2, Arg.val_var, Arg.val_imm]
  rw [hfits.ptr_index_eq hi, hfits.ptr_index_eq hj]
  obtain ⟨Frame, hArrEq, _⟩ := arrayBy_focus2_swap R.rep pData.val xs hi hj hij
  have hm₁ : (R.rep.atPtr (pData.val + BitVec.ofNat 64 (R.rep.size * i.val.toNat)) xs[i.val.toNat] ⋆
      (R.rep.atPtr (pData.val + BitVec.ofNat 64 (R.rep.size * j.val.toNat)) xs[j.val.toNat] ⋆
        Frame ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr)) m := by
    rw [hArrEq] at hm; sep_perm_rep hm
  refine R.wp_emitLoadArg _ xs[i.val.toNat] _ m _ hm₁ fun vs₁ B₁ hB₁ => ?_
  rw [Arg.val_var] at hB₁
  have hm₂ : (R.rep.atPtr (pData.val + BitVec.ofNat 64 (R.rep.size * j.val.toNat)) xs[j.val.toNat] ⋆
      (R.rep.argPred (vals vs₁) xs[i.val.toNat] ⋆ B₁ ⋆
        Frame ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr)) m := by
    rw [← hB₁] at hm₁; sep_perm_rep hm₁
  refine R.wp_emitLoadArg _ xs[j.val.toNat] _ m _ hm₂ fun vs₂ B₂ hB₂ => ?_
  rw [Arg.val_var] at hB₂
  refine wp_call_of_spec _ _ (hCmp _ m _ X ?_)
  dsimp only [CmpSpec.cmpSpec, CmpOps.toCmpSpec]
  rw [Tup.vals_append, Tup.vals_append, Tup.split_append, Tup.split_append]
  refine ⟨c, xs[i.val.toNat], xs[j.val.toNat], B₁ ⋆ B₂ ⋆ Frame ⋆ R_fr,
    by rw [← hB₂] at hm₂; sep_perm_rep hm₂, fun ok m' hok hm' => ?_⟩
  subst hok; apply hk m'; rw [hArrEq]
  have hmR : (R.rep.atPtr (pData.val + BitVec.ofNat 64 (R.rep.size * i.val.toNat)) xs[i.val.toNat] ⋆
      R.rep.atPtr (pData.val + BitVec.ofNat 64 (R.rep.size * j.val.toNat)) xs[j.val.toNat] ⋆
      Frame ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m' := by
    rw [← hB₁, ← hB₂]; sep_perm_rep hm'
  sep_perm_rep hmR

public theorem wp_emitSwapAt {α : Type} (R : OpsRep α)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (pData i j : Arg Val i64) (xs : List α) (R_fr : Mem 64 → Prop) (m : Mem 64)
    (hfits : R.rep.Fits pData.val xs.length)
    (hi : i.val.toNat < xs.length) (hj : j.val.toNat < xs.length)
    (hij : i.val.toNat ≠ j.val.toNat)
    (hm : (arrayBy R.rep pData.val xs ⋆ R_fr) m)
    (k : Expr Val Cont rs)
    (hk : ∀ m', (arrayBy R.rep pData.val (listSwap xs i.val.toNat j.val.toNat) ⋆ R_fr) m' →
      wp Γ Q X k m') :
    wp Γ Q X (emitSwapAt R.code pData i j k) m := by
  dsimp only [emitSwapAt, wp_let_op2, OpCode.wp, lift2, Arg.val_var, Arg.val_imm]
  rw [hfits.ptr_index_eq hi, hfits.ptr_index_eq hj]
  obtain ⟨Frame, hArrEq, hArrSw⟩ := arrayBy_focus2_swap R.rep pData.val xs hi hj hij
  have hmF : (R.rep.atPtr (pData.val + BitVec.ofNat 64 (R.rep.size * i.val.toNat)) xs[i.val.toNat] ⋆
      R.rep.atPtr (pData.val + BitVec.ofNat 64 (R.rep.size * j.val.toNat)) xs[j.val.toNat] ⋆
      (Frame ⋆ R_fr)) m := by rw [hArrEq] at hm; sep_perm_rep hm
  refine R.wp_emitSwap _ _ xs[i.val.toNat] xs[j.val.toNat] (Frame ⋆ R_fr) m k hmF fun m' hm' => ?_
  rw [Arg.val_var, Arg.val_var] at hm'
  apply hk m'; rw [hArrSw]; sep_perm_rep hm'

public theorem wp_emitSiftDown {α γ : Type} (R : OpsRep α) (C : CmpOps γ R)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCmp : EnvHas Γ C.cmpSym C.toCmpSpec.cmpSpec)
    (pData : Arg Val i64) (cmpVars : Tup (Arg Val) C.rCmp.abi.valTys)
    (lo hi : Arg Val i64) (xs₀ : List α) (c : γ) (R_fr : Mem 64 → Prop) (m₀ : Mem 64)
    (hfits : R.rep.Fits pData.val xs₀.length)
    (hloHi : lo.val.toNat < hi.val.toNat) (hhiLen : hi.val.toNat ≤ xs₀.length)
    (hHeapSucc : HeapRange (fun a b => C.lt c b a = false) xs₀ (lo.val.toNat + 1) hi.val.toNat)
    (hm₀ : (arrayBy R.rep pData.val xs₀ ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m₀)
    (k : Expr Val Cont rs)
    (hk : ∀ (xs' : List α) m', xs'.Perm xs₀ → xs'.drop hi.val.toNat = xs₀.drop hi.val.toNat →
      HeapRange (fun a b => C.lt c b a = false) xs' lo.val.toNat hi.val.toNat →
      (arrayBy R.rep pData.val xs' ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m' → wp Γ Q X k m') :
    wp Γ Q X (emitSiftDown R.code C.rCmp.abi C.cmpSym pData cmpVars lo hi k) m₀ := by
  let le : α → α → Prop := fun a b => C.lt c b a = false
  have hleRefl : ∀ a, le a a := C.toCmpSpec.le_refl c
  have hleTrans : ∀ {a b d}, le a b → le b d → le a d := fun h1 h2 => C.toCmpSpec.le_trans c h1 h2
  have hnLt64 : xs₀.length < 2 ^ 64 := fits_len_lt64 hfits
  intro (exitJ, ()) ⟨hExitRaw, _⟩
  have hHalf : (hi.val >>> ((1#64).toNat % 64)).toNat = hi.val.toNat / 2 := bv64_lshr1_toNat hi.val
  dsimp only [wp_let_op2, OpCode.wp, lift2, Arg.val_var, Arg.val_imm]
  refine wp_loop1_i64
    (fun rem r mc => rem = hi.val.toNat - r.toNat ∧
      ∃ xs : List α, xs.Perm xs₀ ∧ xs.drop hi.val.toNat = xs₀.drop hi.val.toNat ∧
        SiftInv le xs lo.val.toNat hi.val.toNat r.toNat ∧
        (arrayBy R.rep pData.val xs ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) mc)
    (n₀ := hi.val.toNat - lo.val.toNat)
    ⟨rfl, xs₀, .refl _, rfl, siftInv_of_succ hloHi hHeapSucc, hm₀⟩
    fun _ _ r mc ih ⟨_, xs, hPerm, hDrop, hSift, hmc⟩ => ?_
  have hxsLen : xs.length = xs₀.length := hPerm.length_eq
  have hfitsXs : R.rep.Fits pData.val xs.length := hxsLen ▸ hfits
  refine wp_ult_jnz _ _ _ _ mc (fun hrHalf0 => ?_) (fun hNoLeft0 => ?_)
  · have hrHalf : r.toNat < hi.val.toNat / 2 := by simpa only [Arg.val_var, hHalf] using hrHalf0
    let left : BitVec 64 := r * 2#64 + 1#64
    let right : BitVec 64 := left + 1#64
    have hLeftNat : left.toNat = 2 * r.toNat + 1 := by
      have hr2 : (r * 2#64).toNat = 2 * r.toNat := by
        rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      dsimp only [left]; rw [bv64_add1_toNat (by rw [hr2]; omega), hr2]
    have hRightNat : right.toNat = 2 * r.toNat + 2 := by
      dsimp only [right]; rw [bv64_add1_toNat (by omega), hLeftNat]
    have hLeftHi : left.toNat < hi.val.toNat := by omega
    have hLeftLen : left.toNat < xs.length := by omega
    dsimp only [wp_let_op2, OpCode.wp, lift2, Arg.val_var, Arg.val_imm]
    intro (pickJ, ()) ⟨hPickRaw, _⟩
    dsimp only
    have hPick : ∀ (best : BitVec 64) mp,
        (best.toNat = 2 * r.toNat + 1 ∨ best.toNat = 2 * r.toNat + 2) →
        best.toNat < hi.val.toNat →
        (∀ ch, (ch = 2 * r.toNat + 1 ∨ ch = 2 * r.toNat + 2) → ch < hi.val.toNat →
          ∀ (hcL : ch < xs.length) (hbL : best.toNat < xs.length),
            le (xs[ch]'hcL) (xs[best.toNat]'hbL)) →
        (arrayBy R.rep pData.val xs ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) mp →
        pickJ (best, ()) mp := fun best mp hBestCh hBestHi hDom hmp => by
      apply hPickRaw (best, ()) mp
      dsimp only
      have hrLen : r.toNat < xs.length := by omega
      have hBestLen : best.toNat < xs.length := by omega
      have hDomB : ∀ ch, (ch = 2 * r.toNat + 1 ∨ ch = 2 * r.toNat + 2) → ch < hi.val.toNat →
          ∀ (hcL : ch < xs.length), le (xs[ch]'hcL) (xs[best.toNat]'hBestLen) :=
        fun ch hch hchHi hcL => hDom ch hch hchHi hcL hBestLen
      have hrNeBest : r.toNat ≠ best.toNat := by rcases hBestCh with h1 | h1 <;> omega
      refine wp_emitCmpAt R C hCmp pData cmpVars (.var r) (.var best) xs c R_fr mp
        hfitsXs hrLen hBestLen hrNeBest hmp _ fun mp' hmp' => ⟨fun hLtRB => ?_, fun hGeRB => ?_⟩
      · have hmpSw : (arrayBy R.rep pData.val xs ⋆
            (C.rCmp.argPred (vals cmpVars) c ⋆ R_fr)) mp' := by sep_perm_rep hmp'
        refine wp_emitSwapAt R pData (.var r) (.var best) xs
          (C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) mp' hfitsXs hrLen hBestLen hrNeBest hmpSw _
          fun mSw hmSw => ?_
        apply ih (hi.val.toNat - best.toNat) best mSw
          (by rcases hBestCh with h1 | h1 <;> omega)
        exact ⟨rfl, listSwap xs r.toNat best.toNat, (listSwap_perm xs _ _).trans hPerm,
          (listSwap_drop_of_lt xs hSift.2.1 hBestHi (by omega)).trans hDrop,
          siftInv_step_swap hSift hBestCh hBestHi hBestLen hDomB
            (fun _ => C.toCmpSpec.le_of_lt c hLtRB),
          by sep_perm_rep hmSw⟩
      · exact hExitRaw () mp' (hk xs mp' hPerm hDrop
          (heapRange_of_siftInv_done (@hleTrans) hSift hBestLen hDomB (fun _ => hGeRB)) hmp')
    refine wp_ult_jnz _ _ _ _ mc (fun hRightHi0 => ?_) (fun hRightGe0 => ?_)
    · have hRightHi : right.toNat < hi.val.toNat := hRightHi0
      have hRightLen : right.toNat < xs.length := by omega
      refine wp_emitCmpAt R C hCmp pData cmpVars (.var left) (.var right) xs c R_fr mc
        hfitsXs hLeftLen hRightLen (by rw [Arg.val_var, Arg.val_var]; omega) hmc _
        fun mc' hmc' => ?_
      change pickJ (if C.lt c xs[left.toNat] xs[right.toNat] then right else left, ()) mc'
      cases hLR : C.lt c xs[left.toNat] xs[right.toNat] with
      | true =>
        refine hPick right mc' (Or.inr hRightNat) hRightHi (fun ch hch _ _ _ => ?_) hmc'
        rcases hch with rfl | rfl
        · simpa only [hLeftNat, hRightNat] using C.asym c _ _ hLR
        · simpa only [hRightNat] using hleRefl xs[2 * r.toNat + 2]
      | false =>
        refine hPick left mc' (Or.inl hLeftNat) hLeftHi (fun ch hch _ _ _ => ?_) hmc'
        rcases hch with rfl | rfl
        · simpa only [hLeftNat] using hleRefl xs[2 * r.toNat + 1]
        · simpa only [hLeftNat, hRightNat] using hLR
    · have hRightGe : hi.val.toNat ≤ right.toNat := hRightGe0
      refine hPick left mc (Or.inl hLeftNat) hLeftHi (fun ch hch hchHi _ _ => ?_) hmc
      rcases hch with rfl | rfl
      · simpa only [hLeftNat] using hleRefl xs[2 * r.toNat + 1]
      · omega
  · simp only [Arg.val_var, hHalf] at hNoLeft0
    exact hExitRaw () mc (hk xs mc hPerm hDrop (heapRange_of_siftInv_leaf hSift (by omega)) hmc)

private theorem extract_partition_after_sift {α : Type} {le : α → α → Prop}
    (hleRefl : ∀ a, le a a) (hleTrans : ∀ {a b d}, le a b → le b d → le a d)
    {xsE xsE' : List α} {hi k : Nat} (hkEq : k = hi - 1) (hhiGt1 : 1 < hi) (hhiLe : hi ≤ xsE.length)
    (hHrE : HeapRange le xsE 0 hi)
    (hPart : ∀ u v, (hu : u < hi) → (hv : hi ≤ v) → (hvl : v < xsE.length) →
      le (xsE[u]'(Nat.lt_trans hu (Nat.lt_of_le_of_lt hv hvl))) (xsE[v]'hvl))
    (hSortSuf : (xsE.drop hi).Pairwise le)
    (hPermSift : xsE'.Perm (listSwap xsE 0 k))
    (hDropSift : xsE'.drop k = (listSwap xsE 0 k).drop k) :
    (∀ u v, (hu : u < k) → (hv : k ≤ v) → (hvl : v < xsE'.length) →
      le (xsE'[u]'(Nat.lt_trans hu (Nat.lt_of_le_of_lt hv hvl))) (xsE'[v]'hvl)) ∧
    (xsE'.drop k).Pairwise le := by
  let xsSw := listSwap xsE 0 k
  have h0L : 0 < xsE.length := by omega
  have hkL : k < xsE.length := by omega
  have hMax0 := heapRange_zero_max hleRefl hleTrans hHrE
  have hSwAtK : xsSw[k]'(by dsimp only [xsSw]; rw [listSwap_length]; exact hkL) = xsE[0]'h0L :=
    listSwap_getElem_right xsE h0L hkL
  have hPartSw : ∀ x ∈ xsSw.take k, ∀ v, k ≤ v → (hvL : v < xsSw.length) → le x (xsSw[v]'hvL) := by
    intro x hx v hvLo hvL
    obtain ⟨u, huLt, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take_of_le (by dsimp only [xsSw]; rw [listSwap_length]; omega)] at huLt
    rw [List.getElem_take]
    have hxPre : le (xsSw[u]'(by omega)) (xsE[0]'h0L) := by
      by_cases hu0 : u = 0
      · subst hu0; dsimp only [xsSw]; rw [listSwap_getElem_left xsE h0L hkL]
        exact hMax0 k (by omega) hkL h0L
      · dsimp only [xsSw]; rw [listSwap_getElem_other xsE h0L hkL (by omega) hu0 (by omega)]
        exact hMax0 u (by omega) (by omega) h0L
    by_cases hvEq : v = k
    · subst hvEq; simpa [hSwAtK] using hxPre
    · have hvOld : xsSw[v]'hvL =
          xsE[v]'(by dsimp only [xsSw] at hvL; rw [listSwap_length] at hvL; exact hvL) :=
        listSwap_getElem_other xsE h0L hkL _ (by omega) (by omega)
      rw [hvOld]; exact hleTrans hxPre (hPart 0 v (by omega) (by omega) _)
  have hPermTake : (xsE'.take k).Perm (xsSw.take k) := by
    have hApp : (xsE'.take k ++ xsE'.drop k).Perm (xsSw.take k ++ xsSw.drop k) := by
      rw [List.take_append_drop, List.take_append_drop]; exact hPermSift
    rw [hDropSift] at hApp
    exact (List.perm_append_right_iff _).mp hApp
  have hxsE'L : xsE'.length = xsSw.length := hPermSift.length_eq
  have hxsSwL : xsSw.length = xsE.length := listSwap_length xsE 0 k
  refine ⟨fun u v huLt hvLo hvLt => ?_, ?_⟩
  · have huMem : xsE'[u] ∈ xsE'.take k := by
      rw [show xsE'[u] = (xsE'.take k)[u]'(by rw [List.length_take_of_le (by omega)]; exact huLt)
        from List.getElem_take.symm]
      exact List.getElem_mem _
    have hOpt := congrArg (fun l : List α => l[v - k]?) hDropSift
    change (xsE'.drop k)[v - k]? = (xsSw.drop k)[v - k]? at hOpt
    rw [List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
      List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
      List.getElem_drop, List.getElem_drop] at hOpt
    have hvEq : xsE'[v] = xsSw[v]'(by omega) := by
      simpa [show k + (v - k) = v by omega] using Option.some.inj hOpt
    rw [hvEq]; exact hPartSw _ (hPermTake.subset huMem) v hvLo (by omega)
  · rw [hDropSift]
    change (xsSw.drop k).Pairwise le
    rw [hkEq, drop_pred_cons_getElem xsSw (by omega) (by omega)]
    have hDropSw : xsSw.drop hi = xsE.drop hi := by
      dsimp only [xsSw]
      exact listSwap_drop_of_lt xsE (by omega) (by omega) hhiLe
    rw [hDropSw]
    refine List.Pairwise.cons (fun y hy => ?_) hSortSuf
    obtain ⟨off, hoffLt, rfl⟩ := List.getElem_of_mem hy
    rw [List.length_drop] at hoffLt
    rw [List.getElem_drop, show xsSw[hi - 1]'(by omega) = xsE[0]'h0L by simpa [hkEq] using hSwAtK]
    exact hPart 0 (hi + off) (by omega) (by omega) (by omega)

/-- Once-for-all Layer-B1 soundness theorem for `genHeapSort` across all ABIs (`<= std3`). -/
public theorem genHeapSort_spec {α γ : Type} (R : OpsRep α) (C : CmpOps γ R)
    (Γ : Env) (hCmp : EnvHas Γ C.cmpSym C.toCmpSpec.cmpSpec) :
    FuncSatisfies Γ (genHeapSort R C) (sortSpec C.toCmpSpec) := by
  intro (pData, len, cmpArgs) m₀ Q X ⟨xs₀, c, R_fr, hlen, hfits, hm₀, hQ⟩
  dsimp only at hlen hfits hm₀ hQ
  let le : α → α → Prop := fun a b => C.lt c b a = false
  have hleRefl : ∀ a, le a a := C.toCmpSpec.le_refl c
  have hleTrans : ∀ {a b d}, le a b → le b d → le a d := fun h1 h2 => C.toCmpSpec.le_trans c h1 h2
  dsimp only [Func.wp, genHeapSort, genHeapSortBody]
  refine wp_ule_jnz _ _ _ _ m₀ (fun hSmall0 => ?_) (fun hGt10 => ?_)
  · have hSmall : xs₀.length ≤ 1 := by simpa [hlen] using hSmall0
    refine hQ xs₀ m₀ (.refl _) ?_ hm₀
    rcases xs₀ with _ | ⟨_, _ | ⟨_, _⟩⟩
    · exact .nil
    · exact .cons (fun _ h => nomatch h) .nil
    · simp at hSmall
  · have hGt1 : 1 < xs₀.length := by simpa [hlen] using hGt10
    let half : BitVec 64 := len >>> ((1#64).toNat % 64)
    have hHalf : half.toNat = xs₀.length / 2 := (bv64_lshr1_toNat len).trans (hlen ▸ rfl)
    dsimp only [wp_let_op2, OpCode.wp, lift2, Arg.val_var, Arg.val_imm]
    refine wp_loop1_i64
      (fun rem lo mb => lo.toNat ≤ xs₀.length / 2 ∧ rem = lo.toNat ∧
        ∃ xs : List α, xs.Perm xs₀ ∧ HeapRange le xs lo.toNat xs₀.length ∧
          (arrayBy R.rep pData xs ⋆ C.rCmp.argPred cmpArgs c ⋆ R_fr) mb)
      (n₀ := xs₀.length / 2)
      ⟨by change half.toNat ≤ _; omega, hHalf.symm, xs₀, .refl _,
        hHalf ▸ heapRange_init_half le xs₀, hm₀⟩
      fun _ _ lo mb ihB ⟨_, _, xsB, hPermB, hHrB, hmb⟩ => ?_
    refine wp_ugt_jnz _ _ _ _ mb (fun hloPos0 => ?_) (fun hLoZero0 => ?_)
    · have hloPos : 0 < lo.toNat := hloPos0
      have hlo' : (lo - 1#64).toNat = lo.toNat - 1 := bv64_sub1_toNat hloPos
      dsimp only [wp_let_op2, OpCode.wp, lift2, Arg.val_var, Arg.val_imm]
      refine wp_emitSiftDown R C hCmp (.var pData) (cmpArgs.map fun _ => Arg.var)
        (.var (lo - 1#64)) (.var len) xsB c R_fr mb (hPermB.length_eq ▸ hfits)
        (by rw [Arg.val_var, Arg.val_var, hlo', hlen]; omega)
        (by rw [Arg.val_var, hlen, hPermB.length_eq]; exact Nat.le_refl _)
        (by rw [Arg.val_var, Arg.val_var, hlo', Nat.sub_add_cancel hloPos, hlen]; exact hHrB)
        (by rwa [vals_map_var]) _ fun xsB' mb' hPerm' _ hHr' hmbOut => ?_
      rw [vals_map_var] at hmbOut
      apply ihB (lo.toNat - 1) (lo - 1#64) mb' (by omega)
      exact ⟨by omega, hlo'.symm, xsB', hPerm'.trans hPermB,
        by simpa [Arg.val_var, hlen] using hHr', hmbOut⟩
    · have hloZero : lo.toNat = 0 := Nat.eq_zero_of_le_zero hLoZero0
      rw [hloZero] at hHrB
      refine wp_loop1_i64
        (fun remE hi me => 1 ≤ hi.toNat ∧ hi.toNat ≤ xs₀.length ∧ remE = hi.toNat - 1 ∧
          ∃ xsE : List α, xsE.Perm xs₀ ∧ HeapRange le xsE 0 hi.toNat ∧
            (∀ u v, (hu : u < hi.toNat) → (hv : hi.toNat ≤ v) → (hvl : v < xsE.length) →
              le (xsE[u]'(Nat.lt_trans hu (Nat.lt_of_le_of_lt hv hvl))) (xsE[v]'hvl)) ∧
            (xsE.drop hi.toNat).Pairwise le ∧
            (arrayBy R.rep pData xsE ⋆ C.rCmp.argPred cmpArgs c ⋆ R_fr) me)
        (n₀ := xs₀.length - 1)
        ⟨by rw [Arg.val_var, hlen]; omega, by rw [Arg.val_var, hlen]; exact Nat.le_refl _,
          by rw [Arg.val_var, hlen], xsB, hPermB, by rwa [Arg.val_var, hlen],
          fun _ _ _ hvLo hvLt => by
            rw [Arg.val_var, hlen] at hvLo; have := hPermB.length_eq; omega,
          by rw [Arg.val_var, hlen, ← hPermB.length_eq, List.drop_length]; exact .nil, hmb⟩
        fun _ _ hi me ihE ⟨_, hhiLeN, _, xsE, hPermE, hHrE, hPart, hSortSuf, hme⟩ => ?_
      have hxsELen : xsE.length = xs₀.length := hPermE.length_eq
      refine wp_ugt_jnz _ _ _ _ me (fun hhiGt10 => ?_) (fun hLe10 => ?_)
      · have hhiGt1 : 1 < hi.toNat := hhiGt10
        let hi' : BitVec 64 := hi - 1#64
        have hhi' : hi'.toNat = hi.toNat - 1 := bv64_sub1_toNat (by omega)
        dsimp only [wp_let_op2, OpCode.wp, lift2, Arg.val_var, Arg.val_imm]
        have hmeSw : (arrayBy R.rep pData xsE ⋆ (C.rCmp.argPred cmpArgs c ⋆ R_fr)) me := by
          sep_perm_rep hme
        refine wp_emitSwapAt R (.var pData) (.imm 0#64) (.var hi') xsE
          (C.rCmp.argPred cmpArgs c ⋆ R_fr) me (hxsELen ▸ hfits)
          (by change 0 < xsE.length; omega) (by rw [Arg.val_var]; omega)
          (by change 0 ≠ hi'.toNat; omega) hmeSw _ fun mSw hmSw => ?_
        change (arrayBy R.rep pData (listSwap xsE 0 hi'.toNat) ⋆ _) mSw at hmSw
        let xsSw := listSwap xsE 0 hi'.toNat
        have hxsSwLen : xsSw.length = xs₀.length := (listSwap_length _ _ _).trans hxsELen
        have hmSw' : (arrayBy R.rep pData xsSw ⋆
            C.rCmp.argPred (vals (cmpArgs.map fun _ => Arg.var)) c ⋆ R_fr) mSw := by
          rw [vals_map_var]; sep_perm_rep hmSw
        refine wp_emitSiftDown R C hCmp (.var pData) (cmpArgs.map fun _ => Arg.var)
          (.imm 0#64) (.var hi') xsSw c R_fr mSw (hxsSwLen ▸ hfits)
          (by change 0 < hi'.toNat; omega) (by rw [Arg.val_var]; omega)
          (by change HeapRange le xsSw 1 hi'.toNat; dsimp only [xsSw]; rw [hhi']
              exact heapRange_after_extract_swap hhiGt1 hHrE) hmSw' _
          fun xsE' me' hPermSift hDropSift hHrE' hme' => ?_
        rw [Arg.val_var] at hDropSift hHrE' hme'
        rw [vals_map_var] at hme'
        have ⟨hPart', hSort'⟩ := extract_partition_after_sift hleRefl hleTrans hhi' hhiGt1
          (hxsELen.symm ▸ hhiLeN) hHrE hPart hSortSuf hPermSift hDropSift
        apply ihE (hi'.toNat - 1) hi' me' (by omega)
        exact ⟨by omega, by omega, rfl, xsE',
          hPermSift.trans ((listSwap_perm xsE _ _).trans hPermE), hHrE', hPart', hSort', hme'⟩
      · have hLe1 : hi.toNat ≤ 1 := hLe10
        have hhi1 : hi.toNat = 1 := by omega
        rw [hhi1] at hPart hSortSuf
        refine hQ xsE me hPermE ?_ hme
        rw [show xsE = (xsE[0]'(by omega)) :: xsE.drop 1 by
          simpa using drop_pred_cons_getElem xsE (k := 1) (by decide) (by omega)]
        refine List.Pairwise.cons (fun y hy => ?_) hSortSuf
        obtain ⟨off, hoffLt, rfl⟩ := List.getElem_of_mem hy
        rw [List.length_drop] at hoffLt; rw [List.getElem_drop]
        exact hPart 0 (1 + off) (by decide) (by omega) (by omega)

end LeanQbe.T.Rep
