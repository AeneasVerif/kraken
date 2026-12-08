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

/-!
# Layer-B1 Representation-Polymorphic PHOAS Combinators (`Logic.Rep.OpsRep`)

100% pure zero-meta Layer-B1 verified PHOAS combinators over `OpsRep α` and `CmpOps`:
* `OpsCode size abi` & `OpsRep α`: computable CPS PHOAS emitters (`emitLoadArg`, `emitSwap`)
  paired with `Rep α` across `.regHandle`, `.sroa` (`SroaFields`), and `.memOnly`
  (`emitSwapBytes`), with zero `Lean` meta imports and zero `Tup` cast hacks.
* `CmpOps γ R` & `sortSpec`: strict weak ordering comparator bundle and in-place sort contract
  (`Perm` + `Pairwise`).
* `genForEach` & `genHeapSort`: computable PHOAS `Func` generators proved `Wf` and `FuncSatisfies`
  **once and for all** `R : OpsRep α` across `.regHandle`, `.sroa`, and `.memOnly` (`<= std3`).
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
    .load t (.var addr) fun v =>
    rest.emitLoad base fun tail => k ((.var v, tail))

/-- Byte-slice validity witness linking `SroaFields ts` offsets in `bs` to `Tup Val ts`. -/
def SroaFields.ValidBytes (bs : List UInt8) :
    {ts : List Ty} → SroaFields ts → Tup Val ts → Prop
  | [], .nil, () => True
  | t :: _, .cons _ off rest, (v, vs) =>
    t.size = 8 * t.bytes ∧
    off + t.bytes ≤ bs.length ∧
    (bs.drop off).take t.bytes = scalarToBytes t v ∧
    rest.ValidBytes bs vs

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

/-- Computable Layer-B1 PHOAS IR emitter bundle indexed by `(size, abi)` (zero `Prop` fields, so
generated `Func`/`Fn` bodies are 100% computable for `FlatInterp`, `FastInterp`, and `PrintC`). -/
structure OpsCode (size : Nat) (abi : AbiClass) where
  emitLoadArg : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
    Arg V i64 → (Tup (Arg V) abi.valTys → Expr V L rs) → Expr V L rs
  emitSwap : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
    Arg V i64 → Arg V i64 → Expr V L rs → Expr V L rs

/-- Computable `.regHandle t` `OpsCode` (1-load argument read, 4-instruction register swap). -/
def OpsCode.regHandle (size : Nat) (t : Ty) : OpsCode size (.regHandle t) where
  emitLoadArg := fun p k => .load t p fun v => k (.var v, ())
  emitSwap := fun p₁ p₂ k =>
    .load t p₁ fun v₁ =>
    .load t p₂ fun v₂ =>
    .store (.var v₂) p₁ (.store (.var v₁) p₂ k)

/-- Computable scalar `OpsCode t.bytes (.regHandle t)`. -/
def OpsCode.scalar (t : Ty) : OpsCode t.bytes (.regHandle t) :=
  OpsCode.regHandle t.bytes t

/-- Computable `.sroa ts` `OpsCode` (offset-scheduled field loads + byte-loop swap). -/
def OpsCode.sroa (size : Nat) {ts : List Ty} (fields : SroaFields ts) :
    OpsCode size (.sroa ts) where
  emitLoadArg := fun p k => fields.emitLoad p k
  emitSwap := fun p₁ p₂ k => emitSwapBytes size p₁ p₂ k

/-- Computable `.memOnly` `OpsCode` (zero-instruction pointer argument + byte-loop swap). -/
def OpsCode.memOnly (size : Nat) : OpsCode size .memOnly where
  emitLoadArg := fun p k => k (p, ())
  emitSwap := fun p₁ p₂ k => emitSwapBytes size p₁ p₂ k

/-- Verified Layer-B1 representation bundle pairing `rep : Rep α` with computable
`code : OpsCode rep.size rep.abi` and once-for-all `Wf` and `WP` soundness laws across
`.regHandle`, `.sroa`, and `.memOnly`. -/
structure OpsRep (α : Type) where
  rep  : Rep α
  code : OpsCode rep.size rep.abi
  wf_emitLoadArg :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
      {k₁ : Tup (Arg V₁) rep.abi.valTys → Expr V₁ L₁ rs}
      {k₂ : Tup (Arg V₂) rep.abi.valTys → Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ →
      (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) rep.abi.valTys)
         (vs₂ : Tup (Arg V₂) rep.abi.valTys),
        (∀ q ∈ G, q ∈ G') →
        TRel (ArgRel G') vs₁ vs₂ →
        Wf G' D (k₁ vs₁) (k₂ vs₂)) →
      Wf G D (code.emitLoadArg p₁ k₁) (code.emitLoadArg p₂ k₂)
  wf_emitSwap :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
      {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ →
      ArgRel G i64 q₁ q₂ →
      Wf G D k₁ k₂ →
      Wf G D (code.emitSwap p₁ q₁ k₁) (code.emitSwap p₂ q₂ k₂)
  wp_emitLoadArg :
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) rep.abi.valTys → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) rep.abi.valTys) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a →
        wp Γ Q X (k vs) m) →
      wp Γ Q X (code.emitLoadArg p k) m
  wp_emitSwap :
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p₁ p₂ : Arg Val i64) (a b : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Expr Val Cont rs),
      (rep.atPtr p₁.val a ⋆ rep.atPtr p₂.val b ⋆ F) m →
      (∀ m', (rep.atPtr p₁.val b ⋆ rep.atPtr p₂.val a ⋆ F) m' → wp Γ Q X k m') →
      wp Γ Q X (code.emitSwap p₁ p₂ k) m

/-- Layer-B1 comparator bundle pairing an element `R : OpsRep α` with callee `cmpSym` and strict
weak ordering axioms (`CmpSpec γ α`). -/
structure CmpOps {α : Type} (γ : Type) (R : OpsRep α) where
  rCmp        : Rep γ
  cmpSym      : Sym
  lt          : γ → α → α → Bool
  irrefl      : ∀ c a, lt c a a = false
  asym        : ∀ c a b, lt c a b = true → lt c b a = false
  trans       : ∀ c a b d, lt c a b = true → lt c b d = true → lt c a d = true
  trans_equiv : ∀ c a b d,
    lt c a b = false → lt c b a = false →
    lt c b d = false → lt c d b = false →
    lt c a d = false ∧ lt c d a = false

/-- Project the underlying `CmpSpec γ α` from `C : CmpOps γ R`. -/
@[reducible] def CmpOps.toCmpSpec {α γ : Type} {R : OpsRep α} (C : CmpOps γ R) : CmpSpec γ α where
  rCmp := C.rCmp
  rElem := R.rep
  lt := C.lt
  irrefl := C.irrefl
  asym := C.asym
  trans := C.trans
  trans_equiv := C.trans_equiv

/-- Build `CmpOps γ R` from an existing `S : CmpSpec γ α` with `S.rElem = R.rep`. -/
@[reducible] def CmpOps.ofSpec {α γ : Type} (R : OpsRep α) (cmpSym : Sym) (S : CmpSpec γ α) :
    CmpOps γ R where
  rCmp := S.rCmp
  cmpSym := cmpSym
  lt := S.lt
  irrefl := S.irrefl
  asym := S.asym
  trans := S.trans
  trans_equiv := S.trans_equiv

/-- Representation-polymorphic in-place sort contract over `arrayBy C.rElem` and `CmpSpec`. -/
def sortSpec {γ α : Type} (C : CmpSpec γ α) :
    Spec (i64 :: i64 :: C.rCmp.abi.valTys) [] :=
  fun args m Q _ =>
    let pData := args.1
    let len := args.2.1
    let cmpArgs := args.2.2
    ∃ (xs : List α) (c : γ) (R_fr : Mem 64 → Prop),
      len.toNat = xs.length ∧
      C.rElem.Fits pData xs.length ∧
      (arrayBy C.rElem pData xs ⋆ C.rCmp.argPred cmpArgs c ⋆ R_fr) m ∧
      ∀ (xs' : List α) m',
        xs'.Perm xs →
        xs'.Pairwise (fun a b => C.lt c b a = false) →
        (arrayBy C.rElem pData xs' ⋆ C.rCmp.argPred cmpArgs c ⋆ R_fr) m' →
        Q () m'

/-- Functional swap of elements at indices `i` and `j` in `xs : List α`. -/
def listSwap {α : Type} (xs : List α) (i j : Nat) : List α :=
  if h : i < xs.length ∧ j < xs.length then
    (xs.set i (xs[j]'h.2)).set j (xs[i]'h.1)
  else
    xs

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
           .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i', ()) =>
           .jump lbl (.var i', ()))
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
  .call cmpSym (bs := [.bool]) (cmpVars.append (vs₁.append vs₂)) fun (res, ()) =>
  k res

/-- Swap distinct array elements `i` and `j` in place via `code.emitSwap`. -/
def emitSwapAt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (pData i j : Arg V i64) (k : Expr V L rs) : Expr V L rs :=
  .let_ (op2 (.mul i64) i (.imm (BitVec.ofNat 64 size))) fun (off₁, ()) =>
  .let_ (op2 (.add i64) pData (.var off₁)) fun (a₁, ()) =>
  .let_ (op2 (.mul i64) j (.imm (BitVec.ofNat 64 size))) fun (off₂, ()) =>
  .let_ (op2 (.add i64) pData (.var off₂)) fun (a₂, ()) =>
  code.emitSwap (.var a₁) (.var a₂) k

/-- Max-heap sift-down of `lo` within `[lo, hi)` (overflow-free `r < (hi >>> 1)` child check,
zero continuation duplication via forward join `exitJ`). -/
def emitSiftDown {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym)
    (pData : Arg V i64) (cmpVars : Tup (Arg V) cmpAbi.valTys)
    (lo hi : Arg V i64) (k : Expr V L rs) : Expr V L rs :=
  .group (sig := [[]])
    (fun _ => .cons (fun _ => k) .nil)
    (fun Js =>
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
               (fun _ =>
                 .cons
                   (fun (best, ()) =>
                     emitCmpAt code cmpAbi cmpSym pData cmpVars (.var r) (.var best) fun ltRB =>
                     .jnz (.var ltRB)
                       (emitSwapAt code pData (.var r) (.var best)
                         (.jump siftLbl (.var best, ())))
                       (.jump exitJ ()))
                   .nil)
               (fun JsPick =>
                 let pickJ := JsPick.1
                 .let_ (op2 (.ult i64) (.var right) hi) fun (hasRight, ()) =>
                 .jnz (.var hasRight)
                   (emitCmpAt code cmpAbi cmpSym pData cmpVars (.var left) (.var right) fun ltLR =>
                    .let_ (op3 (.select i64) (.var ltLR) (.var right) (.var left)) fun (b, ()) =>
                    .jump pickJ (.var b, ()))
                   (.jump pickJ (.var left, ()))))
            (.jump exitJ ()))
        (fun siftLbl => .jump siftLbl (lo, ())))

/-- Computable Layer-B1 `O(n log n)` in-place heapsort PHOAS `Func` body parameterized solely by
`OpsCode`: Phase 1 Floyd bottom-up heapify + Phase 2 extract-max sift-down. -/
def genHeapSortBody {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym) :
    Func (i64 :: i64 :: cmpAbi.valTys) [] :=
  fun _V _L args =>
    let pData   : Arg _V i64 := .var args.1
    let len     : Arg _V i64 := .var args.2.1
    let cmpVars : Tup (Arg _V) cmpAbi.valTys := args.2.2.map (fun _ => Arg.var)
    .let_ (op2 (.ule i64) len (.imm 1#64)) fun (small, ()) =>
    .jnz (.var small)
      (.ret ())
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

/-! ## 2. Relational `Wf` Proofs & Canonical Multi-ABI `OpsRep` Constructors -/

public section

@[simp] theorem vals_map_var :
    {ts : List Ty} → (xs : Tup Val ts) →
    vals (xs.map fun _ => Arg.var) = xs
  | [], () => rfl
  | _ :: _, (_, xs) => congrArg (_ , ·) (vals_map_var xs)

theorem trel_argRel_map_var {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → (xs₁ : Tup V₁ ts) → (xs₂ : Tup V₂ ts) →
    {G : Ctx V₁ V₂} → (∀ q ∈ Tup.zip xs₁ xs₂, q ∈ G) →
    TRel (ArgRel G) (xs₁.map fun _ => Arg.var) (xs₂.map fun _ => Arg.var)
  | [], (), (), _, _ => .nil
  | _ :: _, (_, xs₁), (_, xs₂), _, hG =>
    .cons (.var (hG _ List.mem_cons_self))
      (trel_argRel_map_var xs₁ xs₂ fun q hq => hG q (List.mem_cons_of_mem _ hq))

private theorem argRel_imm64 {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (c : BitVec 64) :
    ArgRel G i64 (.imm c) (.imm c) :=
  ArgRel.imm (t := i64) c

theorem wf_emitSwapBytes {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (size : Nat) {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hp : ArgRel G i64 p₁ p₂) (hq : ArgRel G i64 q₁ q₂) (hk : Wf G D k₁ k₂) :
    Wf G D (emitSwapBytes size p₁ q₁ k₁) (emitSwapBytes size p₂ q₂ k₂) := by
  dsimp only [emitSwapBytes, loop1]
  refine .group (fun (lbl₁, ()) (lbl₂, ()) => .cons (fun (off₁, ()) (off₂, ()) => ?_) .nil)
    (fun (lbl₁, ()) (lbl₂, ()) => .jump List.mem_cons_self (.cons (argRel_imm64 0#64) .nil))
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (.var List.mem_cons_self)
    (.cons (argRel_imm64 (BitVec.ofNat 64 size)) .nil)))
    fun (c₁, ()) (c₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .jnz (.var List.mem_cons_self) ?_
    (hk.weaken (fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      (fun x hx => List.mem_cons_of_mem _ hx))
  refine .let_ (.mk _ (.cons (hp.weaken fun x hx =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self)) .nil)))
    fun (a₁₁, ()) (a₁₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (hq.weaken fun x hx =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) .nil)))
    fun (a₂₁, ()) (a₂₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .load i8 (.var (List.mem_cons_of_mem _ List.mem_cons_self)) fun b₁₁ b₁₂ => ?_
  refine .load i8 (.var (List.mem_cons_of_mem _ List.mem_cons_self)) fun b₂₁ b₂₂ => ?_
  refine .store (.var List.mem_cons_self)
    (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
  refine .store (.var (List.mem_cons_of_mem _ List.mem_cons_self))
    (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  refine .let_ (.mk _ (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))
    (.cons (argRel_imm64 1#64) .nil))) fun (o₁, ()) (o₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  exact .jump List.mem_cons_self (.cons (.var List.mem_cons_self) .nil)

theorem SroaFields.wf_emitLoad {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {D : Ctx L₁ L₂} :
    {ts : List Ty} → (fields : SroaFields ts) →
    {G : Ctx V₁ V₂} →
    {p₁ : Arg V₁ i64} → {p₂ : Arg V₂ i64} →
    {k₁ : Tup (Arg V₁) ts → Expr V₁ L₁ rs} →
    {k₂ : Tup (Arg V₂) ts → Expr V₂ L₂ rs} →
    ArgRel G i64 p₁ p₂ →
    (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) ts) (vs₂ : Tup (Arg V₂) ts),
      (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
    Wf G D (fields.emitLoad p₁ k₁) (fields.emitLoad p₂ k₂)
  | [], .nil, _, _, _, _, _, hp, hk =>
    let _ := hp
    hk _ () () (fun _ h => h) .nil
  | _ :: _, .cons t off rest, _, _, _, _, _, hp, hk => by
    refine .let_ (.mk _ (.cons hp (.cons (argRel_imm64 (BitVec.ofNat 64 off)) .nil)))
      fun (ad₁, ()) (ad₂, ()) => ?_
    dsimp only [Tup.zip, List.cons_append, List.nil_append]
    refine .load t (.var List.mem_cons_self) fun v₁ v₂ => ?_
    refine rest.wf_emitLoad
      (hp.weaken fun q hq => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)) ?_
    intro G' tail₁ tail₂ hSub hTail
    refine hk G' (.var v₁, tail₁) (.var v₂, tail₂)
      (fun q hq => hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
      (.cons (.var (hSub _ List.mem_cons_self)) hTail)

private def byteToVal8 (b : UInt8) : BitVec 8 :=
  scalarFromBytes i8 [b]

private theorem flatMap_byteToVal8 :
    ∀ bs : List UInt8, (bs.map byteToVal8).flatMap (scalarToBytes i8) = bs
  | [] => rfl
  | b :: bs => by
    rw [List.map_cons, List.flatMap_cons]
    change scalarToBytes i8 (scalarFromBytes i8 [b]) ++
      (bs.map byteToVal8).flatMap (scalarToBytes i8) = b :: bs
    rw [scalarToBytes_fromBytes i8 rfl [b] rfl, List.singleton_append, flatMap_byteToVal8 bs]

private theorem bytes_eq_array_i8 (p : BitVec 64) (bs : List UInt8)
    (hfit : bs.length ≤ 2 ^ 64) :
    bytes p bs = array (t := i8) p (bs.map byteToVal8) := by
  have hfit' : BytesRep.u8.size * (bs.map byteToVal8).length ≤ 2 ^ 64 := by
    change 1 * (bs.map byteToVal8).length ≤ 2 ^ 64
    rw [Nat.one_mul, List.length_map]
    exact hfit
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
  constructor
  · rw [hdrop, List.set_append_right _ _ (by omega), hlenTake, Nat.sub_self, List.set_cons_zero,
      List.take_succ_eq_append_getElem (by omega), List.append_assoc, List.singleton_append]
  · rw [List.getElem_append_right (by omega)]
    simp only [hlenTake, Nat.sub_self, hdrop, List.getElem_cons_zero]

theorem wp_emitSwapBytes {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (size : Nat) (hsz : size < 2 ^ 64)
    (p₁ p₂ : Arg Val i64) (bs₁ bs₂ : List UInt8)
    (hlen₁ : bs₁.length = size) (hlen₂ : bs₂.length = size)
    (F : Mem 64 → Prop) (m : Mem 64) (k : Expr Val Cont rs)
    (hm : (bytes p₁.val bs₁ ⋆ bytes p₂.val bs₂ ⋆ F) m)
    (hk : ∀ m', (bytes p₁.val bs₂ ⋆ bytes p₂.val bs₁ ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (emitSwapBytes size p₁ p₂ k) m := by
  let ys₁ := bs₁.map byteToVal8
  let ys₂ := bs₂.map byteToVal8
  have hy₁ : ys₁.length = size := by simp [ys₁, hlen₁]
  have hy₂ : ys₂.length = size := by simp [ys₂, hlen₂]
  have hle : size ≤ 2 ^ 64 := Nat.le_of_lt hsz
  rw [bytes_eq_array_i8 p₁.val bs₁ (hlen₁ ▸ hle),
    bytes_eq_array_i8 p₂.val bs₂ (hlen₂ ▸ hle)] at hm
  dsimp only [emitSwapBytes]
  refine wp_loop1 _ _
    (fun rem (off, ()) mc =>
      off.toNat ≤ size ∧ rem = size - off.toNat ∧
        (array (t := i8) p₁.val (ys₂.take off.toNat ++ ys₁.drop off.toNat) ⋆
          array (t := i8) p₂.val (ys₁.take off.toNat ++ ys₂.drop off.toNat) ⋆ F) mc)
    (fun J rem (off, ()) mc ih ⟨hoffLe, hrem, hmc⟩ => ?_)
    (fun J hJ => ?_)
  · simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
      CmpOp.evalBits, wp_jnz, Arg.val]
    have hszToNat : (BitVec.ofNat 64 size).toNat = size := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
    constructor
    · intro hltB
      have hlt : off.toNat < size := by
        simp only [BitVec.ult, decide_eq_true_eq, hszToNat] at hltB
        exact hltB
      let mix₁ := ys₂.take off.toNat ++ ys₁.drop off.toNat
      let mix₂ := ys₁.take off.toNat ++ ys₂.drop off.toNat
      have hmix₁Len : mix₁.length = size := by
        dsimp only [mix₁]
        rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, hy₁]
        omega
      have hmix₂Len : mix₂.length = size := by
        dsimp only [mix₂]
        rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, hy₂]
        omega
      have ⟨hset₁, hget₁⟩ := take_drop_set_step ys₁ ys₂ (hy₁.trans hy₂.symm) (hy₁.symm ▸ hlt)
      have ⟨hset₂, hget₂⟩ := take_drop_set_step ys₂ ys₁ (hy₂.trans hy₁.symm) (hy₂.symm ▸ hlt)
      have hoffEq : BitVec.ofNat 64 (i8.bytes * off.toNat) = off := by
        change BitVec.ofNat 64 (1 * off.toNat) = off
        rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [wp_load]
      have hmc1 : (array (t := i8) p₁.val mix₁ ⋆ (array (t := i8) p₂.val mix₂ ⋆ F)) mc := by
        simpa [mix₁, mix₂, sep_assoc] using hmc
      have hl₁ := loadVal_array (t := i8) (i := off.toNat) (by decide) (hmix₁Len.symm ▸ hlt) hmc1
      rw [hoffEq] at hl₁
      refine ⟨mix₁[off.toNat]'(hmix₁Len.symm ▸ hlt), hl₁, ?_⟩
      rw [wp_load]
      have hmc2 : (array (t := i8) p₂.val mix₂ ⋆ (array (t := i8) p₁.val mix₁ ⋆ F)) mc :=
        sep_cast hmc1 (by ac_rfl)
      have hl₂ := loadVal_array (t := i8) (i := off.toNat) (by decide) (hmix₂Len.symm ▸ hlt) hmc2
      rw [hoffEq] at hl₂
      refine ⟨mix₂[off.toNat]'(hmix₂Len.symm ▸ hlt), hl₂, ?_⟩
      rw [wp_store]
      have ⟨hok₁, hst₁⟩ := store_array (t := i8) (i := off.toNat)
        (mix₂[off.toNat]'(hmix₂Len.symm ▸ hlt)) (by decide) (hmix₁Len.symm ▸ hlt) hmc1
      rw [hoffEq] at hok₁ hst₁
      refine ⟨hok₁, ?_⟩
      rw [wp_store]
      have hst₁' : (array (t := i8) p₂.val mix₂ ⋆
          (array (t := i8) p₁.val (mix₁.set off.toNat (mix₂[off.toNat]'(hmix₂Len.symm ▸ hlt))) ⋆
            F)) (storeMem mc i8 (p₁.val + off) (mix₂[off.toNat]'(hmix₂Len.symm ▸ hlt))) :=
        sep_cast hst₁ (by ac_rfl)
      have ⟨hok₂, hst₂⟩ := store_array (t := i8) (i := off.toNat)
        (mix₁[off.toNat]'(hmix₁Len.symm ▸ hlt)) (by decide) (hmix₂Len.symm ▸ hlt) hst₁'
      rw [hoffEq] at hok₂ hst₂
      refine ⟨hok₂, ?_⟩
      simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
        wp_jump, vals, Arg.val]
      have hoff1 : (off + 1#64).toNat = off.toNat + 1 := by
        have hlt64 : off.toNat + 1 < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        change (off.toNat + 1 % 2 ^ 64) % 2 ^ 64 = off.toNat + 1
        rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt hlt64]
      apply ih (size - (off.toNat + 1)) (off + 1#64, ()) _ (by omega)
      refine ⟨by omega, by omega, ?_⟩
      rw [hoff1]
      have heq₁ : mix₁.set off.toNat (mix₂[off.toNat]'(hmix₂Len.symm ▸ hlt)) =
          ys₂.take (off.toNat + 1) ++ ys₁.drop (off.toNat + 1) := by
        dsimp only [mix₁, mix₂]
        rw [hget₂]
        exact hset₁
      have heq₂ : mix₂.set off.toNat (mix₁[off.toNat]'(hmix₁Len.symm ▸ hlt)) =
          ys₁.take (off.toNat + 1) ++ ys₂.drop (off.toNat + 1) := by
        dsimp only [mix₁, mix₂]
        rw [hget₁]
        exact hset₂
      rw [heq₁, heq₂] at hst₂
      exact sep_cast hst₂ (by ac_rfl)
    · intro hgeB
      have hge : size ≤ off.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hszToNat] at hgeB
        omega
      have heq : off.toNat = size := by omega
      rw [heq, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
        List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
        List.append_nil, List.append_nil,
        ← bytes_eq_array_i8 p₁.val bs₂ (hlen₂ ▸ hle),
        ← bytes_eq_array_i8 p₂.val bs₁ (hlen₁ ▸ hle)] at hmc
      exact hk mc hmc
  · rw [wp_jump]
    apply hJ size (0#64, ()) m
    have hz : (0#64).toNat = 0 := rfl
    refine ⟨Nat.zero_le _, by simp [hz], ?_⟩
    simpa [hz, ys₁, ys₂] using hm

private theorem loadVal_bytes_slice {p : BitVec 64} {bs : List UInt8}
    {t : Ty} {off : Nat} {v : Val t} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : bs.length ≤ 2 ^ 64) (ht : t.size = 8 * t.bytes)
    (hoff : off + t.bytes ≤ bs.length)
    (hslice : (bs.drop off).take t.bytes = scalarToBytes t v)
    (hm : (bytes p bs ⋆ F) m) :
    loadVal m t (p + BitVec.ofNat 64 off) = some v := by
  let pre := bs.take off
  let mid := (bs.drop off).take t.bytes
  let suf := bs.drop (off + t.bytes)
  have hpreLen : pre.length = off := List.length_take_of_le (by omega)
  have hmidLen : mid.length = t.bytes := by
    dsimp only [mid]
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hsufLen : suf.length = bs.length - (off + t.bytes) := List.length_drop
  have hbsEq : bs = pre ++ (mid ++ suf) := by
    dsimp only [pre, mid, suf]
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h1 : bytes p bs = (bytes p pre ⋆ bytes (p + BitVec.ofNat 64 off) (mid ++ suf)) := by
    conv => lhs; rw [hbsEq]
    unfold bytes
    have ha := Mem.At_append_sep pre (mid ++ suf) p (by
      rw [hpreLen, List.length_append, hmidLen, hsufLen]; omega)
    rwa [hpreLen] at ha
  have h2 : bytes (p + BitVec.ofNat 64 off) (mid ++ suf) =
      (cell (t := t) (p + BitVec.ofNat 64 off) v ⋆
        bytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 t.bytes) suf) := by
    unfold bytes
    have ha := Mem.At_append_sep mid suf (p + BitVec.ofNat 64 off) (by
      rw [hmidLen, hsufLen]; omega)
    rw [hmidLen] at ha
    conv at ha => rhs; rw [show mid = scalarToBytes t v from hslice]
    let _ := ht
    exact ha
  rw [h1, h2] at hm
  have hmCell : (cell (t := t) (p + BitVec.ofNat 64 off) v ⋆
      (bytes p pre ⋆ bytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 t.bytes) suf ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  exact loadVal_cell (by omega) hmCell

theorem SroaFields.wp_emitLoad {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {bs : List UInt8} (hfit : bs.length ≤ 2 ^ 64) (p : Arg Val i64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (bytes p.val bs ⋆ F) m) :
    {ts : List Ty} → (fields : SroaFields ts) → (regs : Tup Val ts) →
    fields.ValidBytes bs regs →
    (k : Tup (Arg Val) ts → Expr Val Cont rs) →
    (∀ vs : Tup (Arg Val) ts, vals vs = regs → wp Γ Q X (k vs) m) →
    wp Γ Q X (fields.emitLoad p k) m
  | [], .nil, (), _, _, hk => hk () rfl
  | _ :: _, .cons t off rest, (v, vsRegs), hvb, k, hk => by
    rcases hvb with ⟨ht, hoff, hslice, hrest⟩
    unfold SroaFields.emitLoad
    simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
      Arg.val_imm]
    rw [wp_load]
    refine ⟨v, loadVal_bytes_slice hfit ht hoff hslice hm, ?_⟩
    refine rest.wp_emitLoad hfit p hm vsRegs hrest _ ?_
    intro tail htail
    refine hk (.var v, tail) ?_
    dsimp only [vals, Arg.val]
    rw [htail]

theorem wf_regHandle_emitLoadArg (sz : Nat) (t : Ty) :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
      {k₁ : Tup (Arg V₁) [t] → Expr V₁ L₁ rs}
      {k₂ : Tup (Arg V₂) [t] → Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ →
      (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) [t]) (vs₂ : Tup (Arg V₂) [t]),
        (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
      Wf G D ((OpsCode.regHandle sz t).emitLoadArg p₁ k₁)
        ((OpsCode.regHandle sz t).emitLoadArg p₂ k₂) :=
  fun hp hk =>
    .load t hp fun v₁ v₂ =>
      hk (_ :: _) (.var v₁, ()) (.var v₂, ()) (fun _ hq => List.mem_cons_of_mem _ hq)
        (.cons (.var List.mem_cons_self) .nil)

theorem wf_regHandle_emitSwap (sz : Nat) (t : Ty) :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
      {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ → ArgRel G i64 q₁ q₂ → Wf G D k₁ k₂ →
      Wf G D ((OpsCode.regHandle sz t).emitSwap p₁ q₁ k₁)
        ((OpsCode.regHandle sz t).emitSwap p₂ q₂ k₂) :=
  fun hp hq hk =>
    .load t hp fun _ _ =>
      .load t (hq.weaken fun _ hx => List.mem_cons_of_mem _ hx) fun _ _ =>
        .store (.var List.mem_cons_self)
          (hp.weaken fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          (.store (.var (List.mem_cons_of_mem _ List.mem_cons_self))
            (hq.weaken fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
            (hk.weaken_G fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))

theorem wp_scalar_emitLoadArg (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes)
    (hle : t.bytes ≤ 2 ^ 64) :
    let rep := (BytesRep.scalar t h hpos).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : Val t) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) [t] → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) [t]) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a →
        wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.scalar t).emitLoadArg p k) m := by
  intro rep Γ rs Q X p a F m k hm hk
  dsimp only [OpsCode.scalar, OpsCode.regHandle]
  rw [wp_load]
  refine ⟨a, loadVal_cell hle hm, hk (.var a, ()) (rep.atPtr p.val a) ?_⟩
  dsimp only [rep, BytesRep.scalar, vals, Arg.val]
  rw [propext ⟨fun _ => trivial, fun _ => rfl⟩, pureSep_true, emp_sep]

theorem wp_scalar_emitSwap (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes)
    (hle : t.bytes ≤ 2 ^ 64) :
    let rep := (BytesRep.scalar t h hpos).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p₁ p₂ : Arg Val i64) (a b : Val t) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Expr Val Cont rs),
      (rep.atPtr p₁.val a ⋆ rep.atPtr p₂.val b ⋆ F) m →
      (∀ m', (rep.atPtr p₁.val b ⋆ rep.atPtr p₂.val a ⋆ F) m' → wp Γ Q X k m') →
      wp Γ Q X ((OpsCode.scalar t).emitSwap p₁ p₂ k) m := by
  intro rep Γ rs Q X p₁ p₂ a b F m k hm hk
  dsimp only [rep, OpsCode.scalar, OpsCode.regHandle, BytesRep.scalar] at hm ⊢
  rw [wp_load]
  have hm1 : (cell (t := t) p₁.val a ⋆ (cell (t := t) p₂.val b ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  refine ⟨a, loadVal_cell hle hm1, ?_⟩
  rw [wp_load]
  have hm2 : (cell (t := t) p₂.val b ⋆ (cell (t := t) p₁.val a ⋆ F)) m :=
    sep_cast hm1 (by ac_rfl)
  refine ⟨b, loadVal_cell hle hm2, ?_⟩
  rw [wp_store]
  have ⟨hok1, hst1⟩ := store_cell b hle hm1
  refine ⟨hok1, ?_⟩
  rw [wp_store]
  have hst1' : (cell (t := t) p₂.val b ⋆ (cell (t := t) p₁.val b ⋆ F))
      (storeMem m t p₁.val b) := sep_cast hst1 (by ac_rfl)
  have ⟨hok2, hst2⟩ := store_cell a hle hst1'
  exact ⟨hok2, hk _ (sep_cast hst2 (by ac_rfl))⟩

theorem wp_bool_emitLoadArg :
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : Bool) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) [.bool] → Expr Val Cont rs),
      (Rep.bool.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) [.bool]) (B : Mem 64 → Prop),
        (Rep.bool.argPred (vals vs) a ⋆ B) = Rep.bool.atPtr p.val a →
        wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.regHandle 1 .bool).emitLoadArg p k) m := by
  intro Γ rs Q X p a F m k hm hk
  dsimp only [OpsCode.regHandle]
  rw [wp_load]
  refine ⟨a, loadVal_cell (t := .bool) (by decide) hm,
    hk (.var a, ()) (Rep.bool.atPtr p.val a) ?_⟩
  dsimp only [Rep.bool, BytesRep.bool, vals, Arg.val]
  rw [propext ⟨fun _ => trivial, fun _ => rfl⟩, pureSep_true, emp_sep]

theorem wp_bool_emitSwap :
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p₁ p₂ : Arg Val i64) (a b : Bool) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Expr Val Cont rs),
      (Rep.bool.atPtr p₁.val a ⋆ Rep.bool.atPtr p₂.val b ⋆ F) m →
      (∀ m', (Rep.bool.atPtr p₁.val b ⋆ Rep.bool.atPtr p₂.val a ⋆ F) m' → wp Γ Q X k m') →
      wp Γ Q X ((OpsCode.regHandle 1 .bool).emitSwap p₁ p₂ k) m := by
  intro Γ rs Q X p₁ p₂ a b F m k hm hk
  dsimp only [OpsCode.regHandle, Rep.bool, BytesRep.bool] at hm ⊢
  rw [wp_load]
  have hm1 : (cell (t := .bool) p₁.val a ⋆ (cell (t := .bool) p₂.val b ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  refine ⟨a, loadVal_cell (by decide) hm1, ?_⟩
  rw [wp_load]
  have hm2 : (cell (t := .bool) p₂.val b ⋆ (cell (t := .bool) p₁.val a ⋆ F)) m :=
    sep_cast hm1 (by ac_rfl)
  refine ⟨b, loadVal_cell (by decide) hm2, ?_⟩
  rw [wp_store]
  have ⟨hok1, hst1⟩ := store_cell b (by decide) hm1
  refine ⟨hok1, ?_⟩
  rw [wp_store]
  have hst1' : (cell (t := .bool) p₂.val b ⋆ (cell (t := .bool) p₁.val b ⋆ F))
      (storeMem m .bool p₁.val b) := sep_cast hst1 (by ac_rfl)
  have ⟨hok2, hst2⟩ := store_cell a (by decide) hst1'
  exact ⟨hok2, hk _ (sep_cast hst2 (by ac_rfl))⟩

private theorem bv_setWidth_toInt_eq {w m : Nat} (v : BitVec w) (h : m = w) :
    (v.setWidth m).toInt = v.toInt := by
  subst h
  rw [BitVec.setWidth_eq]

theorem wp_regHandle_emitLoadArg {α : Type} (sz al w : Nat) (toReg : α → BitVec w)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz)
    (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool)
    (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hw : w = 8 * sz) (hszBytes : (Ty.bits w).bytes = sz) (hszLe : sz ≤ 2 ^ 64)
    (hToBytes : ∀ a, Int.toBytes sz (toReg a).toInt = toBytes a) :
    let rep := (BytesRep.mkRegHandle sz al (.bits w) toReg toBytes fromBytes
      hszPos halPos hdvd hlen hfb surj htf).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) [.bits w] → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) [.bits w]) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a →
        wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.regHandle sz (.bits w)).emitLoadArg p k) m := by
  intro rep Γ rs Q X p a F m k hm hk
  have hAtCell : rep.atPtr p.val a = cell (t := .bits w) p.val (toReg a) := by
    dsimp only [rep, BytesRep.mkRegHandle, cell, Ty.size, toBits]
    have heqW : 8 * (Ty.bits w).bytes = w := by rw [hszBytes, hw]
    rw [bv_setWidth_toInt_eq (toReg a) heqW, hszBytes, hToBytes a]
  dsimp only [OpsCode.regHandle]
  rw [wp_load]
  have hmC := hm
  rw [hAtCell] at hmC
  have hbw : (Ty.bits w).bytes ≤ 2 ^ 64 := hszBytes ▸ hszLe
  refine ⟨toReg a, loadVal_cell hbw hmC, hk (.var (toReg a), ()) (rep.atPtr p.val a) ?_⟩
  dsimp only [rep, BytesRep.mkRegHandle, vals, Arg.val]
  rw [propext ⟨fun _ => trivial, fun _ => rfl⟩, pureSep_true, emp_sep]

theorem wp_regHandle_emitSwap {α : Type} (sz al w : Nat) (toReg : α → BitVec w)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz)
    (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool)
    (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hw : w = 8 * sz) (hszBytes : (Ty.bits w).bytes = sz) (hszLe : sz ≤ 2 ^ 64)
    (hToBytes : ∀ a, Int.toBytes sz (toReg a).toInt = toBytes a) :
    let rep := (BytesRep.mkRegHandle sz al (.bits w) toReg toBytes fromBytes
      hszPos halPos hdvd hlen hfb surj htf).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p₁ p₂ : Arg Val i64) (a b : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Expr Val Cont rs),
      (rep.atPtr p₁.val a ⋆ rep.atPtr p₂.val b ⋆ F) m →
      (∀ m', (rep.atPtr p₁.val b ⋆ rep.atPtr p₂.val a ⋆ F) m' → wp Γ Q X k m') →
      wp Γ Q X ((OpsCode.regHandle sz (.bits w)).emitSwap p₁ p₂ k) m := by
  intro rep Γ rs Q X p₁ p₂ a b F m k hm hk
  have hAtCell : ∀ p c, rep.atPtr p c = cell (t := .bits w) p (toReg c) := by
    intro p c
    dsimp only [rep, BytesRep.mkRegHandle, cell, Ty.size, toBits]
    have heqW : 8 * (Ty.bits w).bytes = w := by rw [hszBytes, hw]
    rw [bv_setWidth_toInt_eq (toReg c) heqW, hszBytes, hToBytes c]
  dsimp only [OpsCode.regHandle]
  have hbw : (Ty.bits w).bytes ≤ 2 ^ 64 := hszBytes ▸ hszLe
  rw [hAtCell p₁.val a, hAtCell p₂.val b] at hm
  have hm1 : (cell (t := .bits w) p₁.val (toReg a) ⋆
      (cell (t := .bits w) p₂.val (toReg b) ⋆ F)) m := sep_cast hm (by ac_rfl)
  rw [wp_load]
  refine ⟨toReg a, loadVal_cell hbw hm1, ?_⟩
  rw [wp_load]
  have hm2 : (cell (t := .bits w) p₂.val (toReg b) ⋆
      (cell (t := .bits w) p₁.val (toReg a) ⋆ F)) m := sep_cast hm1 (by ac_rfl)
  refine ⟨toReg b, loadVal_cell hbw hm2, ?_⟩
  rw [wp_store]
  have ⟨hok1, hst1⟩ := store_cell (toReg b) hbw hm1
  refine ⟨hok1, ?_⟩
  rw [wp_store]
  have hst1' : (cell (t := .bits w) p₂.val (toReg b) ⋆
      (cell (t := .bits w) p₁.val (toReg b) ⋆ F))
      (storeMem m (.bits w) p₁.val (toReg b)) := sep_cast hst1 (by ac_rfl)
  have ⟨hok2, hst2⟩ := store_cell (toReg a) hbw hst1'
  refine ⟨hok2, hk _ ?_⟩
  rw [hAtCell p₁.val b, hAtCell p₂.val a]
  exact sep_cast hst2 (by ac_rfl)

theorem wp_sroa_emitLoadArg {α : Type} (sz al : Nat) {ts : List Ty}
    (fields : SroaFields ts) (toRegs : α → Tup Val ts)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz)
    (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool)
    (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hszLt : sz < 2 ^ 64)
    (hValid : ∀ a, fields.ValidBytes (toBytes a) (toRegs a)) :
    let rep := (BytesRep.mkSroa sz al ts toRegs toBytes fromBytes
      hszPos halPos hdvd hlen hfb surj htf).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) ts → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) ts) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a →
        wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.sroa sz fields).emitLoadArg p k) m := by
  intro rep Γ rs Q X p a F m k hm hk
  dsimp only [OpsCode.sroa]
  have hfit : (toBytes a).length ≤ 2 ^ 64 := by rw [hlen a]; exact Nat.le_of_lt hszLt
  refine fields.wp_emitLoad hfit p hm (toRegs a) (hValid a) _ ?_
  intro vs hvs
  refine hk vs (rep.atPtr p.val a) ?_
  dsimp only [rep, BytesRep.mkSroa]
  rw [hvs, propext ⟨fun _ => trivial, fun _ => rfl⟩, pureSep_true, emp_sep]

theorem wf_memOnly_emitLoadArg (sz : Nat) :
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
      {k₁ : Tup (Arg V₁) [i64] → Expr V₁ L₁ rs}
      {k₂ : Tup (Arg V₂) [i64] → Expr V₂ L₂ rs},
      ArgRel G i64 p₁ p₂ →
      (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) [i64]) (vs₂ : Tup (Arg V₂) [i64]),
        (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
      Wf G D ((OpsCode.memOnly sz).emitLoadArg p₁ k₁)
        ((OpsCode.memOnly sz).emitLoadArg p₂ k₂) :=
  fun hp hk => hk _ (_, ()) (_, ()) (fun _ hq => hq) (.cons hp .nil)

theorem wp_memOnly_emitLoadArg {α : Type} (sz al : Nat)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz)
    (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool)
    (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs) :
    let rep := (BytesRep.mkMemOnly sz al toBytes fromBytes
      hszPos halPos hdvd hlen hfb surj htf).toRep
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      (p : Arg Val i64) (a : α) (F : Mem 64 → Prop) (m : Mem 64)
      (k : Tup (Arg Val) [i64] → Expr Val Cont rs),
      (rep.atPtr p.val a ⋆ F) m →
      (∀ (vs : Tup (Arg Val) [i64]) (B : Mem 64 → Prop),
        (rep.argPred (vals vs) a ⋆ B) = rep.atPtr p.val a →
        wp Γ Q X (k vs) m) →
      wp Γ Q X ((OpsCode.memOnly sz).emitLoadArg p k) m :=
  fun p _ _ _ _ _ hk =>
    hk (p, ()) emp (by
      dsimp only [BytesRep.mkMemOnly, vals]
      rw [sep_emp])

end

@[expose] public section

/-- Build `OpsRep (Val t)` for any byte-width scalar type `t`. -/
@[reducible] def OpsRep.ofScalar (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes)
    (hle : t.bytes ≤ 2 ^ 64) : OpsRep (Val t) where
  rep := (BytesRep.scalar t h hpos).toRep
  code := OpsCode.scalar t
  wf_emitLoadArg := wf_regHandle_emitLoadArg t.bytes t
  wf_emitSwap := wf_regHandle_emitSwap t.bytes t
  wp_emitLoadArg := wp_scalar_emitLoadArg t h hpos hle
  wp_emitSwap := wp_scalar_emitSwap t h hpos hle

/-- Build `OpsRep Bool` for 1-byte C0 booleans. -/
@[reducible] def OpsRep.ofBool : OpsRep Bool where
  rep := Rep.bool
  code := OpsCode.regHandle 1 .bool
  wf_emitLoadArg := wf_regHandle_emitLoadArg 1 .bool
  wf_emitSwap := wf_regHandle_emitSwap 1 .bool
  wp_emitLoadArg := wp_bool_emitLoadArg
  wp_emitSwap := wp_bool_emitSwap

/-- Build `OpsRep α` for any `.regHandle (.bits w)` struct (e.g. `Wrap32<u32>`, `Box<u32>`). -/
@[reducible] def OpsRep.ofRegHandle {α : Type} (sz al w : Nat) (toReg : α → BitVec w)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz)
    (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool)
    (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hw : w = 8 * sz) (hszBytes : (Ty.bits w).bytes = sz) (hszLe : sz ≤ 2 ^ 64)
    (hToBytes : ∀ a, Int.toBytes sz (toReg a).toInt = toBytes a) :
    OpsRep α where
  rep := (BytesRep.mkRegHandle sz al (.bits w) toReg toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf).toRep
  code := OpsCode.regHandle sz (.bits w)
  wf_emitLoadArg := wf_regHandle_emitLoadArg sz (.bits w)
  wf_emitSwap := wf_regHandle_emitSwap sz (.bits w)
  wp_emitLoadArg := wp_regHandle_emitLoadArg sz al w toReg toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf hw hszBytes hszLe hToBytes
  wp_emitSwap := wp_regHandle_emitSwap sz al w toReg toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf hw hszBytes hszLe hToBytes

/-- Build `OpsRep α` for any `.sroa ts` struct (`TripleU32`, `PairU64`, `PaddedSroa`, etc.). -/
@[reducible] def OpsRep.ofSroa {α : Type} (sz al : Nat) {ts : List Ty}
    (fields : SroaFields ts) (toRegs : α → Tup Val ts)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz)
    (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool)
    (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hszLt : sz < 2 ^ 64)
    (hValid : ∀ a, fields.ValidBytes (toBytes a) (toRegs a)) :
    OpsRep α where
  rep := (BytesRep.mkSroa sz al ts toRegs toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf).toRep
  code := OpsCode.sroa sz fields
  wf_emitLoadArg := fun hp hk => fields.wf_emitLoad hp hk
  wf_emitSwap := fun hp hq hk => wf_emitSwapBytes sz hp hq hk
  wp_emitLoadArg := wp_sroa_emitLoadArg sz al fields toRegs toBytes fromBytes
    hszPos halPos hdvd hlen hfb surj htf hszLt hValid
  wp_emitSwap := fun p₁ p₂ a b F m k hm hk =>
    wp_emitSwapBytes sz hszLt p₁ p₂ (toBytes a) (toBytes b) (hlen a) (hlen b) F m k hm hk

/-- Build `OpsRep α` for any `.memOnly` aggregate (`Chunk24`, `C0Arr`, `fixed_buffer`, etc.). -/
@[reducible] def OpsRep.ofMemOnly {α : Type} (sz al : Nat)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (hszPos : 0 < sz) (halPos : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toBytes a).length = sz)
    (hfb : ∀ a, fromBytes (toBytes a) = a)
    (surj : Bool)
    (htf : surj = true → ∀ bs, bs.length = sz → toBytes (fromBytes bs) = bs)
    (hszLt : sz < 2 ^ 64) :
    OpsRep α where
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

/-! ## 3. Pure `listSwap`, `arrayBy` Two-Element Focusing, and Heapsort Algebra -/

public section

@[simp] theorem listSwap_length {α : Type} (xs : List α) (i j : Nat) :
    (listSwap xs i j).length = xs.length := by
  dsimp only [listSwap]
  split <;> simp

theorem listSwap_self {α : Type} (xs : List α) (i : Nat) :
    listSwap xs i i = xs := by
  dsimp only [listSwap]
  split
  · simp
  · rfl

theorem listSwap_getElem_left {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j)[i]'(by rw [listSwap_length]; exact hi) = xs[j] := by
  have _hsw : listSwap xs i j = (xs.set i (xs[j]'hj)).set j (xs[i]'hi) := dite_eq_left ⟨hi, hj⟩
  have hEq : (listSwap xs i j)[i]'(by rw [listSwap_length]; exact hi) =
      ((xs.set i (xs[j]'hj)).set j (xs[i]'hi))[i]'(by simp [hi]) := by
    congr 1
  rw [hEq]
  by_cases hij : j = i
  · subst hij; simp
  · rw [List.getElem_set_ne hij, List.getElem_set_self]

theorem listSwap_getElem_right {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j)[j]'(by rw [listSwap_length]; exact hj) = xs[i] := by
  have _hsw : listSwap xs i j = (xs.set i (xs[j]'hj)).set j (xs[i]'hi) := dite_eq_left ⟨hi, hj⟩
  have hEq : (listSwap xs i j)[j]'(by rw [listSwap_length]; exact hj) =
      ((xs.set i (xs[j]'hj)).set j (xs[i]'hi))[j]'(by simp [hj]) := by
    congr 1
  rw [hEq, List.getElem_set_self]

theorem listSwap_getElem_other {α : Type} (xs : List α) {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (listSwap xs i j)[k]'(by rw [listSwap_length]; exact hk) = xs[k] := by
  have _hsw : listSwap xs i j = (xs.set i (xs[j]'hj)).set j (xs[i]'hi) := dite_eq_left ⟨hi, hj⟩
  have hEq : (listSwap xs i j)[k]'(by rw [listSwap_length]; exact hk) =
      ((xs.set i (xs[j]'hj)).set j (xs[i]'hi))[k]'(by simp [hk]) := by
    congr 1
  rw [hEq, List.getElem_set_ne hkj.symm, List.getElem_set_ne hki.symm]

theorem listSwap_comm {α : Type} (xs : List α) (i j : Nat) :
    listSwap xs i j = listSwap xs j i := by
  by_cases hi : i < xs.length
  · by_cases hj : j < xs.length
    · apply List.ext_getElem (by simp)
      intro k hk₁ _
      rw [listSwap_length] at hk₁
      by_cases hki : k = i
      · subst hki
        rw [listSwap_getElem_left xs hi hj, listSwap_getElem_right xs hj hi]
      · by_cases hkj : k = j
        · subst hkj
          rw [listSwap_getElem_right xs hi hj, listSwap_getElem_left xs hj hi]
        · rw [listSwap_getElem_other xs hi hj hk₁ hki hkj,
            listSwap_getElem_other xs hj hi hk₁ hkj hki]
    · have h1 : ¬ (i < xs.length ∧ j < xs.length) := fun h => hj h.2
      have h2 : ¬ (j < xs.length ∧ i < xs.length) := fun h => hj h.1
      simp [listSwap, h1, h2]
  · have h1 : ¬ (i < xs.length ∧ j < xs.length) := fun h => hi h.1
    have h2 : ¬ (j < xs.length ∧ i < xs.length) := fun h => hi h.2
    simp [listSwap, h1, h2]

private theorem perm_swap_mid {α : Type} (a b : α) :
    (mid suf : List α) → (a :: (mid ++ b :: suf)).Perm (b :: (mid ++ a :: suf))
  | [], suf => List.Perm.swap b a suf
  | m :: ms, suf => by
    dsimp only [List.cons_append]
    exact (List.Perm.swap m a (ms ++ b :: suf)).trans
      ((List.Perm.cons m (perm_swap_mid a b ms suf)).trans
        (List.Perm.swap b m (ms ++ a :: suf)))

private theorem split_two_lt {α : Type} (xs : List α) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    let pre := xs.take i
    let mid := (xs.drop (i + 1)).take (j - i - 1)
    let suf := xs.drop (j + 1)
    xs = pre ++ (xs[i]'(Nat.lt_trans hij hj) :: (mid ++ (xs[j]'hj :: suf))) ∧
      listSwap xs i j =
        pre ++ (xs[j]'hj :: (mid ++ (xs[i]'(Nat.lt_trans hij hj) :: suf))) ∧
      pre.length = i ∧ mid.length = j - i - 1 := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  let pre := xs.take i
  let mid := (xs.drop (i + 1)).take (j - i - 1)
  let suf := xs.drop (j + 1)
  have hpreLen : pre.length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hmidLen : mid.length = j - i - 1 := by
    dsimp only [mid]
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hxs : xs = pre ++ (xs[i]'hi :: (mid ++ (xs[j]'hj :: suf))) := by
    have h1 : xs = pre ++ (xs[i]'hi :: xs.drop (i + 1)) := by
      dsimp only [pre]
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have h2 : xs.drop (i + 1) = mid ++ (xs[j]'hj :: suf) := by
      dsimp only [mid, suf]
      rw [← List.drop_eq_getElem_cons hj]
      have hd : (xs.drop (i + 1)).drop (j - i - 1) = xs.drop j := by
        rw [List.drop_drop, show i + 1 + (j - i - 1) = j by omega]
      rw [← hd, List.take_append_drop]
    exact h1.trans (congrArg (fun t => pre ++ (xs[i]'hi :: t)) h2)
  refine ⟨hxs, ?_, hpreLen, hmidLen⟩
  unfold listSwap
  rw [dite_eq_left (show i < xs.length ∧ j < xs.length from ⟨hi, hj⟩)]
  have hset1 : xs.set i (xs[j]'hj) = pre ++ (xs[j]'hj :: (mid ++ (xs[j]'hj :: suf))) := by
    conv => lhs; arg 1; rw [hxs]
    rw [List.set_append_right _ _ (by omega), hpreLen, Nat.sub_self, List.set_cons_zero]
  rw [hset1, List.set_append_right _ _ (by omega)]
  have hjsub : j - pre.length = mid.length + 1 := by omega
  rw [hjsub, List.set_cons_succ, List.set_append_right _ _ (Nat.le_refl _),
    Nat.sub_self, List.set_cons_zero]

theorem listSwap_perm {α : Type} (xs : List α) (i j : Nat) :
    (listSwap xs i j).Perm xs := by
  by_cases h : i < xs.length ∧ j < xs.length
  · rcases h with ⟨hi, hj⟩
    by_cases hij : i = j
    · subst hij; rw [listSwap_self]
    · by_cases hlt : i < j
      · obtain ⟨hxs, hsw, _, _⟩ := split_two_lt xs hlt hj
        rw [hsw]
        exact (List.Perm.append_left _ (perm_swap_mid xs[j] xs[i] _ _)).trans
          (by rw [← hxs])
      · have hgt : j < i := by omega
        rw [listSwap_comm]
        obtain ⟨hxs, hsw, _, _⟩ := split_two_lt xs hgt hi
        rw [hsw]
        exact (List.Perm.append_left _ (perm_swap_mid xs[i] xs[j] _ _)).trans
          (by rw [← hxs])
  · unfold listSwap
    rw [dite_eq_right h]

theorem listSwap_drop_of_lt {α : Type} (xs : List α) {i j hiBound : Nat}
    (hi : i < hiBound) (hj : j < hiBound) (hbound : hiBound ≤ xs.length) :
    (listSwap xs i j).drop hiBound = xs.drop hiBound := by
  have hiLen : i < xs.length := Nat.lt_of_lt_of_le hi hbound
  have hjLen : j < xs.length := Nat.lt_of_lt_of_le hj hbound
  unfold listSwap
  rw [dite_eq_left (show i < xs.length ∧ j < xs.length from ⟨hiLen, hjLen⟩),
    List.drop_set_of_lt hj, List.drop_set_of_lt hi]

theorem arrayBy_focus2_swap {α : Type} (R : Rep α) (base : BitVec 64)
    (xs : List α) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j) :
    ∃ Frame : Mem 64 → Prop,
      arrayBy R base xs =
        (R.atPtr (base + BitVec.ofNat 64 (R.size * i)) xs[i] ⋆
          R.atPtr (base + BitVec.ofNat 64 (R.size * j)) xs[j] ⋆ Frame) ∧
      arrayBy R base (listSwap xs i j) =
        (R.atPtr (base + BitVec.ofNat 64 (R.size * i)) xs[j] ⋆
          R.atPtr (base + BitVec.ofNat 64 (R.size * j)) xs[i] ⋆ Frame) := by
  suffices hOrdered : ∀ {u v : Nat} (huv : u < v) (hv : v < xs.length),
      ∃ Frame : Mem 64 → Prop,
        arrayBy R base xs =
          (R.atPtr (base + BitVec.ofNat 64 (R.size * u)) (xs[u]'(Nat.lt_trans huv hv)) ⋆
            R.atPtr (base + BitVec.ofNat 64 (R.size * v)) (xs[v]'hv) ⋆ Frame) ∧
        arrayBy R base (listSwap xs u v) =
          (R.atPtr (base + BitVec.ofNat 64 (R.size * u)) (xs[v]'hv) ⋆
            R.atPtr (base + BitVec.ofNat 64 (R.size * v)) (xs[u]'(Nat.lt_trans huv hv)) ⋆ Frame) by
    by_cases hlt : i < j
    · exact hOrdered hlt hj
    · have hgt : j < i := by omega
      obtain ⟨Frame, h1, h2⟩ := hOrdered hgt hi
      refine ⟨Frame, ?_, ?_⟩
      · rw [h1]; ac_rfl
      · rw [listSwap_comm, h2]; ac_rfl
  intro u v huv hv
  obtain ⟨hxs, hsw, hpreLen, hmidLen⟩ := split_two_lt xs huv hv
  let pre := xs.take u
  let mid := (xs.drop (u + 1)).take (v - u - 1)
  let suf := xs.drop (v + 1)
  have hOffV : base + BitVec.ofNat 64 (R.size * u) + BitVec.ofNat 64 R.size +
      BitVec.ofNat 64 (R.size * (v - u - 1)) =
      base + BitVec.ofNat 64 (R.size * v) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    have h1 : u + 1 + (v - u - 1) = v := by omega
    calc
      R.size * u + (R.size + R.size * (v - u - 1))
          = R.size * (u + 1 + (v - u - 1)) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      _ = R.size * v := by rw [h1]
  refine ⟨arrayBy R base pre ⋆
    arrayBy R (base + BitVec.ofNat 64 (R.size * u) + BitVec.ofNat 64 R.size) mid ⋆
    arrayBy R (base + BitVec.ofNat 64 (R.size * v) + BitVec.ofNat 64 R.size) suf, ?_, ?_⟩
  · conv => lhs; rw [hxs]
    rw [arrayBy_append, hpreLen, arrayBy_cons, arrayBy_append, hmidLen, hOffV, arrayBy_cons]
    ac_rfl
  · rw [hsw, arrayBy_append, hpreLen, arrayBy_cons, arrayBy_append, hmidLen, hOffV, arrayBy_cons]
    ac_rfl

/-! ### Total-Preorder & Max-Heap Invariant Lemmas from `CmpSpec` -/

theorem CmpSpec.le_refl {γ α : Type} (C : CmpSpec γ α) (c : γ) (a : α) :
    C.lt c a a = false :=
  C.irrefl c a

theorem CmpSpec.le_of_lt {γ α : Type} (C : CmpSpec γ α) (c : γ) {a b : α}
    (h : C.lt c a b = true) : C.lt c b a = false :=
  C.asym c a b h

theorem CmpSpec.le_trans {γ α : Type} (C : CmpSpec γ α) (c : γ) {a b d : α}
    (h₁ : C.lt c b a = false) (h₂ : C.lt c d b = false) : C.lt c d a = false := by
  cases hda : C.lt c d a with
  | false => rfl
  | true =>
    have hab : C.lt c a b = false := by
      cases h : C.lt c a b with
      | false => rfl
      | true =>
        have hdb := C.trans c d a b hda h
        rw [h₂] at hdb; cases hdb
    have hbd : C.lt c b d = false := by
      cases h : C.lt c b d with
      | false => rfl
      | true =>
        have hba := C.trans c b d a h hda
        rw [h₁] at hba; cases hba
    have ⟨_, hda'⟩ := C.trans_equiv c a b d hab h₁ hbd h₂
    rw [hda] at hda'; cases hda'

/-- Max-heap invariant on slice `[lo, hi)` of `xs` (`∀ child < hi` of `p ∈ [lo, hi)`, `ch ≤ p`). -/
def HeapRange {α : Type} (le : α → α → Prop) (xs : List α) (lo hi : Nat) : Prop :=
  hi ≤ xs.length ∧
    ∀ p ch, lo ≤ p → p < hi → (ch = 2 * p + 1 ∨ ch = 2 * p + 2) → ch < hi →
      ∀ (hcL : ch < xs.length) (hpL : p < xs.length),
        le (xs[ch]'hcL) (xs[p]'hpL)

/-- Active `siftDown` invariant at hole node `r ∈ [lo, hi)`: every `p ≠ r` in `[lo, hi)` satisfies
the heap condition, and any parent `par ≥ lo` of `r` already dominates `r`'s children `< hi`. -/
def SiftInv {α : Type} (le : α → α → Prop) (xs : List α) (lo hi r : Nat) : Prop :=
  lo ≤ r ∧ r < hi ∧ hi ≤ xs.length ∧
    (∀ p ch, lo ≤ p → p < hi → p ≠ r →
      (ch = 2 * p + 1 ∨ ch = 2 * p + 2) → ch < hi →
      ∀ (hcL : ch < xs.length) (hpL : p < xs.length),
        le (xs[ch]'hcL) (xs[p]'hpL)) ∧
    (∀ par ch, lo ≤ par → par < hi →
      (r = 2 * par + 1 ∨ r = 2 * par + 2) →
      (ch = 2 * r + 1 ∨ ch = 2 * r + 2) → ch < hi →
      ∀ (hcL : ch < xs.length) (hparL : par < xs.length),
        le (xs[ch]'hcL) (xs[par]'hparL))

private theorem siftInv_of_succ {α : Type} {le : α → α → Prop} {xs : List α} {lo hi : Nat}
    (hlo : lo < hi) (hHeap : HeapRange le xs (lo + 1) hi) :
    SiftInv le xs lo hi lo := by
  obtain ⟨hhi, hH⟩ := hHeap
  refine ⟨Nat.le_refl lo, hlo, hhi, ?_, ?_⟩
  · intro p ch hpLo hpHi _ hch hchHi hcL hpL
    exact hH p ch (by omega) hpHi hch hchHi hcL hpL
  · intro par _ hparLo _ hrPar _ _ _ _
    rcases hrPar with hr | hr <;> omega

private theorem heapRange_of_siftInv_leaf {α : Type} {le : α → α → Prop}
    {xs : List α} {lo hi r : Nat}
    (hInv : SiftInv le xs lo hi r) (hLeaf : hi ≤ 2 * r + 1) :
    HeapRange le xs lo hi := by
  rcases hInv with ⟨_, _, hhi, hRest, _⟩
  refine ⟨hhi, ?_⟩
  intro p ch hpLo hpHi hch hchHi hcL hpL
  by_cases hpr : p = r
  · subst hpr; rcases hch with rfl | rfl <;> omega
  · exact hRest p ch hpLo hpHi hpr hch hchHi hcL hpL

private theorem heapRange_of_siftInv_done {α : Type} {le : α → α → Prop}
    (hleTrans : ∀ {a b d}, le a b → le b d → le a d)
    {xs : List α} {lo hi r best : Nat}
    (hInv : SiftInv le xs lo hi r) (hbestLen : best < xs.length)
    (hDom : ∀ ch, (ch = 2 * r + 1 ∨ ch = 2 * r + 2) → ch < hi →
      ∀ (hcL : ch < xs.length), le (xs[ch]'hcL) (xs[best]'hbestLen))
    (hDone : ∀ (hrL : r < xs.length), le (xs[best]'hbestLen) (xs[r]'hrL)) :
    HeapRange le xs lo hi := by
  rcases hInv with ⟨_, _, hhi, hRest, _⟩
  refine ⟨hhi, ?_⟩
  intro p ch hpLo hpHi hch hchHi hcL hpL
  by_cases hpr : p = r
  · subst hpr
    exact hleTrans (hDom ch hch hchHi hcL) (hDone hpL)
  · exact hRest p ch hpLo hpHi hpr hch hchHi hcL hpL

private theorem siftInv_step_swap {α : Type} {le : α → α → Prop}
    {xs : List α} {lo hi r best : Nat}
    (hInv : SiftInv le xs lo hi r)
    (hbestChild : best = 2 * r + 1 ∨ best = 2 * r + 2)
    (hbestHi : best < hi)
    (hbestLen : best < xs.length)
    (hDom : ∀ ch, (ch = 2 * r + 1 ∨ ch = 2 * r + 2) → ch < hi →
      ∀ (hcL : ch < xs.length), le (xs[ch]'hcL) (xs[best]'hbestLen))
    (hLt : ∀ (hrL : r < xs.length), le (xs[r]'hrL) (xs[best]'hbestLen)) :
    SiftInv le (listSwap xs r best) lo hi best := by
  rcases hInv with ⟨hloR, hrHi, hhiLen, hRest, hGrand⟩
  have hrLen : r < xs.length := Nat.lt_of_lt_of_le hrHi hhiLen
  have hloBest : lo ≤ best := by rcases hbestChild with rfl | rfl <;> omega
  have hhiLen' : hi ≤ (listSwap xs r best).length := by rw [listSwap_length]; exact hhiLen
  refine ⟨hloBest, hbestHi, hhiLen', ?_, ?_⟩
  · intro p ch hpLo hpHi hpNeBest hch hchHi hcL' hpL'
    have hpLen : p < xs.length := by rw [listSwap_length] at hpL'; exact hpL'
    have hchLen : ch < xs.length := by rw [listSwap_length] at hcL'; exact hcL'
    by_cases hpr : p = r
    · subst hpr
      rw [listSwap_getElem_left xs hrLen hbestLen]
      by_cases hchBest : ch = best
      · subst hchBest
        rw [listSwap_getElem_right xs hrLen hbestLen]
        exact hLt hrLen
      · have hchNeR : ch ≠ p := by rcases hch with rfl | rfl <;> omega
        rw [listSwap_getElem_other xs hrLen hbestLen hchLen hchNeR hchBest]
        exact hDom ch hch hchHi hchLen
    · rw [listSwap_getElem_other xs hrLen hbestLen hpLen hpr hpNeBest]
      by_cases hchR : ch = r
      · subst hchR
        rw [listSwap_getElem_left xs hrLen hbestLen]
        exact hGrand p best hpLo hpHi hch hbestChild hbestHi hbestLen hpLen
      · have hchNeBest : ch ≠ best := by
          intro hEq
          subst hEq
          rcases hch with h1 | h1 <;> rcases hbestChild with h2 | h2 <;> omega
        rw [listSwap_getElem_other xs hrLen hbestLen hchLen hchR hchNeBest]
        exact hRest p ch hpLo hpHi hpr hch hchHi hchLen hpLen
  · intro par ch hparLo hparHi hbestPar hchGrand hchHi hcL' hparL'
    have hparEqR : par = r := by
      rcases hbestChild with h1 | h1 <;> rcases hbestPar with h2 | h2 <;> omega
    subst hparEqR
    have hchLen : ch < xs.length := by rw [listSwap_length] at hcL'; exact hcL'
    have hchNeR : ch ≠ par := by
      rcases hbestChild with h1 | h1 <;> rcases hchGrand with h2 | h2 <;> omega
    have hchNeBest : ch ≠ best := by rcases hchGrand with rfl | rfl <;> omega
    rw [listSwap_getElem_left xs hrLen hbestLen,
      listSwap_getElem_other xs hrLen hbestLen hchLen hchNeR hchNeBest]
    have hbestNeR : best ≠ par := by rcases hbestChild with rfl | rfl <;> omega
    exact hRest best ch hloBest hbestHi hbestNeR hchGrand hchHi hchLen hbestLen

theorem heapRange_init_half {α : Type} (le : α → α → Prop) (xs : List α) :
    HeapRange le xs (xs.length / 2) xs.length := by
  refine ⟨Nat.le_refl _, ?_⟩
  intro p ch hpLo _ hch hchHi _ _
  rcases hch with rfl | rfl <;> omega

theorem heapRange_zero_max {α : Type} {le : α → α → Prop}
    (hleRefl : ∀ a, le a a)
    (hleTrans : ∀ {a b d}, le a b → le b d → le a d)
    {xs : List α} {hi : Nat} (hHeap : HeapRange le xs 0 hi) :
    ∀ k (_hk : k < hi) (hkL : k < xs.length) (h0L : 0 < xs.length),
      le (xs[k]'hkL) (xs[0]'h0L) := by
  obtain ⟨hhi, hH⟩ := hHeap
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk hkL h0L
    cases k with
    | zero => exact hleRefl _
    | succ m =>
      let par := m / 2
      have hparLt : par < m + 1 := by dsimp only [par]; omega
      have hparHi : par < hi := Nat.lt_trans hparLt hk
      have hparL : par < xs.length := Nat.lt_of_lt_of_le hparHi hhi
      have hChild : m + 1 = 2 * par + 1 ∨ m + 1 = 2 * par + 2 := by dsimp only [par]; omega
      have hStep := hH par (m + 1) (Nat.zero_le _) hparHi hChild hk hkL hparL
      exact hleTrans hStep (ih par hparLt hparHi hparL h0L)

private theorem heapRange_after_extract_swap {α : Type} {le : α → α → Prop}
    {xs : List α} {hi : Nat} (hhi : 1 < hi) (hHeap : HeapRange le xs 0 hi) :
    HeapRange le (listSwap xs 0 (hi - 1)) 1 (hi - 1) := by
  obtain ⟨hhiLe, hH⟩ := hHeap
  have h0Len : 0 < xs.length := Nat.lt_of_lt_of_le (by omega) hhiLe
  have hlastLen : hi - 1 < xs.length := Nat.lt_of_lt_of_le (by omega) hhiLe
  refine ⟨by rw [listSwap_length]; omega, ?_⟩
  intro p ch hpLo hpHi hch hchHi hcL' hpL'
  have hpLen : p < xs.length := by omega
  have hchLen : ch < xs.length := by omega
  rw [listSwap_getElem_other xs h0Len hlastLen hchLen (by rcases hch with rfl | rfl <;> omega)
      (by omega),
    listSwap_getElem_other xs h0Len hlastLen hpLen (by omega) (by omega)]
  exact hH p ch (Nat.zero_le _) (by omega) hch (by omega) hchLen hpLen

private theorem drop_pred_cons_getElem {α : Type} (xs : List α) {k : Nat}
    (hkPos : 0 < k) (hkLe : k ≤ xs.length) :
    xs.drop (k - 1) = (xs[k - 1]'(by omega)) :: xs.drop k := by
  have heq : k = (k - 1) + 1 := by omega
  conv => rhs; arg 2; rw [heq]
  exact List.drop_eq_getElem_cons (by omega)

/-! ## 4. Once-For-All Layer-B1 `Wf` and `WP` Soundness Theorems (`genForEach`, `genHeapSort`) -/

theorem genForEachBody_wf {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (funAbi : AbiClass) (fnSym : Sym)
    (hwfLoad :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
        {k₁ : Tup (Arg V₁) elemAbi.valTys → Expr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) elemAbi.valTys → Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ →
        (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) elemAbi.valTys)
           (vs₂ : Tup (Arg V₂) elemAbi.valTys),
          (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
        Wf G D (code.emitLoadArg p₁ k₁) (code.emitLoadArg p₂ k₂)) :
    (genForEachBody code funAbi fnSym).Wf := by
  intro V₁ V₂ L₁ L₂ (p₁, len₁, f₁) (p₂, len₂, f₂)
  dsimp only [genForEachBody, loop1, Tup.zip]
  refine .group (fun (lbl₁, ()) (lbl₂, ()) => .cons (fun (i₁, ()) (i₂, ()) => ?_) .nil)
    (fun (lbl₁, ()) (lbl₂, ()) => .jump List.mem_cons_self (.cons (argRel_imm64 0#64) .nil))
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (.var List.mem_cons_self)
    (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) .nil)))
    fun (c₁, ()) (c₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .jnz (.var List.mem_cons_self) ?_ (.ret .nil)
  refine .let_ (.mk _ (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self))
    (.cons (argRel_imm64 (BitVec.ofNat 64 size)) .nil))) fun (off₁, ()) (off₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (.var (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    (.cons (.var List.mem_cons_self) .nil))) fun (ad₁, ()) (ad₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine hwfLoad (.var List.mem_cons_self) ?_
  intro G' vs₁ vs₂ hSub hVs
  have hfRel : TRel (ArgRel G') (f₁.map fun _ => Arg.var) (f₂.map fun _ => Arg.var) :=
    trel_argRel_map_var f₁ f₂ fun q hq =>
      hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))))
  refine .call fnSym (hfRel.append hVs) fun () () => ?_
  dsimp only [Tup.zip, List.nil_append]
  have hiMem : ⟨i64, i₁, i₂⟩ ∈ G' :=
    hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine .let_ (.mk _ (.cons (.var hiMem) (.cons (argRel_imm64 1#64) .nil)))
    fun (in₁, ()) (in₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  exact .jump List.mem_cons_self (.cons (.var List.mem_cons_self) .nil)

theorem genForEach_wf {γ α σ : Type} (R : OpsRep α) (F : FunctorSpec γ α Unit σ) (fnSym : Sym) :
    (genForEach R F fnSym).Wf :=
  genForEachBody_wf R.code F.rFun.abi fnSym R.wf_emitLoadArg

/-- Once-for-all Layer-B1 soundness theorem for `genForEach` across `.regHandle`, `.sroa`, and
`.memOnly` (`<= std3`). -/
theorem genForEach_spec {γ α σ : Type} (R : OpsRep α) (F : FunctorSpec γ α Unit σ)
    (fnSym : Sym) (hArg : F.rArg = R.rep)
    (Γ : Env) (hFn : EnvHas Γ fnSym F.constVoidSpec) :
    FuncSatisfies Γ (genForEach R F fnSym) (forEachConstSpec F) := by
  rcases F with ⟨rFun, rArg, rRet, extState, hasPre, pre, pre_true, step⟩
  dsimp only at hArg
  subst hArg
  intro (pData, len, fArgs) m Q X ⟨xs, c, s₀, R_fr, hlen, hfits, hSeqPre, hm, hQ⟩
  dsimp only at hlen hfits hm hQ
  dsimp only [Func.wp, genForEach, genForEachBody]
  refine wp_loop1 _ _
    (fun rem (i, ()) mc =>
      i.toNat ≤ xs.length ∧ rem = xs.length - i.toNat ∧
        ∃ s : σ,
          FoldRel (FunctorSpec.mk rFun R.rep rRet extState hasPre pre pre_true step).VoidStep
            (xs.take i.toNat) c s₀ c s ∧
          (arrayBy R.rep pData xs ⋆ rFun.argPred fArgs c ⋆ extState s ⋆ R_fr) mc)
    (fun _J rem (i, ()) mc ih ⟨_hiLe, _hrem, s, hFold, hmc⟩ => ?_)
    (fun _J hJ => ?_)
  · simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
      CmpOp.evalBits, wp_jnz, Arg.val_var, Arg.val_imm]
    constructor
    · intro hltB
      have hiLt : i.toNat < xs.length := by
        simp only [BitVec.ult, decide_eq_true_eq, hlen] at hltB
        exact hltB
      have hAddr : pData + i * BitVec.ofNat 64 R.rep.size =
          pData + BitVec.ofNat 64 (R.rep.size * i.toNat) :=
        hfits.ptr_index_eq hiLt
      have hFocus := arrayBy_focus R.rep pData xs hiLt
      let arrRest := arrayBy R.rep pData (xs.take i.toNat) ⋆
        arrayBy R.rep (pData + BitVec.ofNat 64 (R.rep.size * i.toNat + R.rep.size))
          (xs.drop (i.toNat + 1))
      have hmcFocus : (R.rep.atPtr (pData + i * BitVec.ofNat 64 R.rep.size) xs[i.toNat] ⋆
          (arrRest ⋆ rFun.argPred fArgs c ⋆ extState s ⋆ R_fr)) mc := by
        rw [hAddr]
        rw [hFocus] at hmc
        dsimp only [arrRest]
        exact sep_cast hmc (by ac_rfl)
      refine R.wp_emitLoadArg (.var (pData + i * BitVec.ofNat 64 R.rep.size)) xs[i.toNat]
        (arrRest ⋆ rFun.argPred fArgs c ⋆ extState s ⋆ R_fr) mc _ hmcFocus ?_
      intro elemArgs B hBorrow
      rw [Arg.val_var] at hBorrow
      refine wp_call_of_spec _ _ (hFn _ mc _ X ?_)
      dsimp only [FunctorSpec.constVoidSpec]
      rw [Tup.vals_append, vals_map_var fArgs, Tup.split_append]
      have hPre : pre c xs[i.toNat] s :=
        FunctorSpec.seqPre_at
          (FunctorSpec.mk rFun R.rep rRet extState hasPre pre pre_true step)
          hiLt hSeqPre hFold.void_to_any
      refine ⟨c, xs[i.toNat], s, B ⋆ arrRest ⋆ R_fr, hPre, ?_, ?_⟩
      · rw [← hBorrow] at hmcFocus
        exact sep_cast hmcFocus (by ac_rfl)
      · intro s' m' hStep hm'
        simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
          wp_jump, vals, Arg.val_var, Arg.val_imm]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          have h1pos := R.rep.size_pos
          have hnLt : xs.length < 2 ^ 64 := by
            have := hfits.1
            have : 1 * xs.length ≤ R.rep.size * xs.length := Nat.mul_le_mul_right _ h1pos
            omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          change (i.toNat + 1 % 2 ^ 64) % 2 ^ 64 = i.toNat + 1
          rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        apply ih (xs.length - (i.toNat + 1)) (i + 1#64, ()) m' (by omega)
        refine ⟨by omega, by omega, s', ?_, ?_⟩
        · rw [hi1]
          exact hFold.take_succ hiLt hStep
        · have hmRecomb : (R.rep.atPtr (pData + BitVec.ofNat 64 (R.rep.size * i.toNat))
              xs[i.toNat] ⋆ arrRest ⋆ rFun.argPred fArgs c ⋆ extState s' ⋆ R_fr) m' := by
            rw [← hAddr, ← hBorrow]
            exact sep_cast hm' (by ac_rfl)
          rw [hFocus]
          dsimp only [arrRest] at hmRecomb
          exact sep_cast hmRecomb (by ac_rfl)
    · intro hgeB
      have heq : i.toNat = xs.length := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hlen] at hgeB
        omega
      rw [wp_ret]
      rw [heq, List.take_length] at hFold
      exact hQ s mc hFold hmc
  · rw [wp_jump]
    apply hJ xs.length (0#64, ()) m
    have hz : (0#64).toNat = 0 := rfl
    exact ⟨Nat.zero_le _, by simp [hz], s₀, by rw [hz]; exact FoldRel.take_zero xs c s₀, hm⟩

/-! ### `Wf` and `WP` Lemmas for `emitCmpAt`, `emitSwapAt`, `emitSiftDown`, and `genHeapSort` -/

theorem wf_emitCmpAt {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym)
    (hwfLoad :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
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
           (emitCmpAt code cmpAbi cmpSym p₂ c₂ i₂ j₂ k₂) := by
  dsimp only [emitCmpAt]
  refine .let_ (.mk _ (.cons hi (.cons (argRel_imm64 (BitVec.ofNat 64 size)) .nil)))
    fun (o1₁, ()) (o1₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (hp.weaken fun _ h => List.mem_cons_of_mem _ h)
    (.cons (.var List.mem_cons_self) .nil))) fun (a1₁, ()) (a1₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (hj.weaken fun _ h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    (.cons (argRel_imm64 (BitVec.ofNat 64 size)) .nil))) fun (o2₁, ()) (o2₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (hp.weaken fun _ h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    (.cons (.var List.mem_cons_self) .nil))) fun (a2₁, ()) (a2₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine hwfLoad (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  intro G₁ vs1₁ vs1₂ hSub₁ hVs₁
  refine hwfLoad (.var (hSub₁ _ List.mem_cons_self)) ?_
  intro G₂ vs2₁ vs2₂ hSub₂ hVs₂
  have hSub0 : ∀ q ∈ G, q ∈ G₂ := fun q hq =>
    hSub₂ _ (hSub₁ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))))
  have hc' : TRel (ArgRel G₂) c₁ c₂ := TRel.argRel_weaken hSub0 hc
  have hVs₁' : TRel (ArgRel G₂) vs1₁ vs1₂ := TRel.argRel_weaken hSub₂ hVs₁
  refine .call cmpSym (hc'.append (hVs₁'.append hVs₂)) fun (r₁, ()) (r₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  exact hk _ r₁ r₂ (fun q hq => List.mem_cons_of_mem _ (hSub0 q hq)) List.mem_cons_self

theorem wf_emitSwapAt {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi)
    (hwfSwap :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
        {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ → ArgRel G i64 q₁ q₂ → Wf G D k₁ k₂ →
        Wf G D (code.emitSwap p₁ q₁ k₁) (code.emitSwap p₂ q₂ k₂))
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {p₁ i₁ j₁ : Arg V₁ i64} {p₂ i₂ j₂ : Arg V₂ i64}
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hp : ArgRel G i64 p₁ p₂) (hi : ArgRel G i64 i₁ i₂) (hj : ArgRel G i64 j₁ j₂)
    (hk : Wf G D k₁ k₂) :
    Wf G D (emitSwapAt code p₁ i₁ j₁ k₁) (emitSwapAt code p₂ i₂ j₂ k₂) := by
  dsimp only [emitSwapAt]
  refine .let_ (.mk _ (.cons hi (.cons (argRel_imm64 (BitVec.ofNat 64 size)) .nil)))
    fun (o1₁, ()) (o1₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (hp.weaken fun _ h => List.mem_cons_of_mem _ h)
    (.cons (.var List.mem_cons_self) .nil))) fun (a1₁, ()) (a1₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (hj.weaken fun _ h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    (.cons (argRel_imm64 (BitVec.ofNat 64 size)) .nil))) fun (o2₁, ()) (o2₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (hp.weaken fun _ h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    (.cons (.var List.mem_cons_self) .nil))) fun (a2₁, ()) (a2₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine hwfSwap (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (.var List.mem_cons_self)
    (hk.weaken_G fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))

theorem wf_emitSiftDown {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym)
    (hwfLoad :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
        {k₁ : Tup (Arg V₁) elemAbi.valTys → Expr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) elemAbi.valTys → Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ →
        (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) elemAbi.valTys)
           (vs₂ : Tup (Arg V₂) elemAbi.valTys),
          (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
        Wf G D (code.emitLoadArg p₁ k₁) (code.emitLoadArg p₂ k₂))
    (hwfSwap :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
        {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ → ArgRel G i64 q₁ q₂ → Wf G D k₁ k₂ →
        Wf G D (code.emitSwap p₁ q₁ k₁) (code.emitSwap p₂ q₂ k₂))
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {p₁ lo₁ hi₁ : Arg V₁ i64} {p₂ lo₂ hi₂ : Arg V₂ i64}
    {c₁ : Tup (Arg V₁) cmpAbi.valTys} {c₂ : Tup (Arg V₂) cmpAbi.valTys}
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hp : ArgRel G i64 p₁ p₂) (hc : TRel (ArgRel G) c₁ c₂)
    (hlo : ArgRel G i64 lo₁ lo₂) (hhi : ArgRel G i64 hi₁ hi₂)
    (hk : Wf G D k₁ k₂) :
    Wf G D (emitSiftDown code cmpAbi cmpSym p₁ c₁ lo₁ hi₁ k₁)
           (emitSiftDown code cmpAbi cmpSym p₂ c₂ lo₂ hi₂ k₂) := by
  dsimp only [emitSiftDown, loop1]
  refine .group
    (fun _ _ => .cons (fun () () => hk.weaken (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h))
      .nil)
    (fun (ex₁, ()) (ex₂, ()) => ?_)
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons hhi (.cons (argRel_imm64 1#64) .nil))) fun (hf₁, ()) (hf₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .group
    (fun (sf₁, ()) (sf₂, ()) => .cons (fun (r₁, ()) (r₂, ()) => ?_) .nil)
    (fun (sf₁, ()) (sf₂, ()) => .jump List.mem_cons_self
      (.cons (hlo.weaken fun _ h => List.mem_cons_of_mem _ h) .nil))
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (.var List.mem_cons_self)
    (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self)) .nil)))
    fun (hl₁, ()) (hl₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .jnz (.var List.mem_cons_self) ?_
    (.jump (List.mem_cons_of_mem _ List.mem_cons_self) .nil)
  refine .let_ (.mk _ (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self))
    (.cons (argRel_imm64 2#64) .nil))) fun (r2₁, ()) (r2₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (.var List.mem_cons_self) (.cons (argRel_imm64 1#64) .nil)))
    fun (lf₁, ()) (lf₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (.var List.mem_cons_self) (.cons (argRel_imm64 1#64) .nil)))
    fun (rt₁, ()) (rt₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  have hBaseSub : ∀ q ∈ G, q ∈
      ⟨i64, rt₁, rt₂⟩ :: ⟨i64, lf₁, lf₂⟩ :: ⟨i64, r2₁, r2₂⟩ ::
        ⟨.bool, hl₁, hl₂⟩ :: ⟨i64, r₁, r₂⟩ :: ⟨i64, hf₁, hf₂⟩ :: G :=
    fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
  refine .group
    (fun (pk₁, ()) (pk₂, ()) => .cons (fun (bs₁, ()) (bs₂, ()) => ?_) .nil)
    (fun (pk₁, ()) (pk₂, ()) => ?_)
  · dsimp only [Tup.zip, List.cons_append, List.nil_append]
    have hSubB : ∀ q ∈ G, q ∈ ⟨i64, bs₁, bs₂⟩ ::
        ⟨i64, rt₁, rt₂⟩ :: ⟨i64, lf₁, lf₂⟩ :: ⟨i64, r2₁, r2₂⟩ ::
          ⟨.bool, hl₁, hl₂⟩ :: ⟨i64, r₁, r₂⟩ :: ⟨i64, hf₁, hf₂⟩ :: G :=
      fun _ h => List.mem_cons_of_mem _ (hBaseSub _ h)
    have hrInB : ⟨i64, r₁, r₂⟩ ∈ ⟨i64, bs₁, bs₂⟩ ::
        ⟨i64, rt₁, rt₂⟩ :: ⟨i64, lf₁, lf₂⟩ :: ⟨i64, r2₁, r2₂⟩ ::
          ⟨.bool, hl₁, hl₂⟩ :: ⟨i64, r₁, r₂⟩ :: ⟨i64, hf₁, hf₂⟩ :: G :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    refine wf_emitCmpAt code cmpAbi cmpSym hwfLoad
      (hp.weaken hSubB) (TRel.argRel_weaken hSubB hc)
      (.var hrInB) (.var List.mem_cons_self) ?_
    intro G' lt₁ lt₂ hSubC hLtMem
    refine .jnz (.var hLtMem) ?_
      (.jump (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) .nil)
    exact wf_emitSwapAt code hwfSwap
      (hp.weaken fun q hq => hSubC _ (hSubB q hq))
      (.var (hSubC _ hrInB)) (.var (hSubC _ List.mem_cons_self))
      (.jump (List.mem_cons_of_mem _ List.mem_cons_self)
        (.cons (.var (hSubC _ List.mem_cons_self)) .nil))
  · dsimp only [Tup.zip, List.cons_append, List.nil_append]
    refine .let_ (.mk _ (.cons (.var List.mem_cons_self)
      (.cons (hhi.weaken hBaseSub) .nil))) fun (hr₁, ()) (hr₂, ()) => ?_
    dsimp only [Tup.zip, List.cons_append, List.nil_append]
    have hSubR : ∀ q ∈ G, q ∈ ⟨.bool, hr₁, hr₂⟩ ::
        ⟨i64, rt₁, rt₂⟩ :: ⟨i64, lf₁, lf₂⟩ :: ⟨i64, r2₁, r2₂⟩ ::
          ⟨.bool, hl₁, hl₂⟩ :: ⟨i64, r₁, r₂⟩ :: ⟨i64, hf₁, hf₂⟩ :: G :=
      fun _ h => List.mem_cons_of_mem _ (hBaseSub _ h)
    have hlfInR : ⟨i64, lf₁, lf₂⟩ ∈ ⟨.bool, hr₁, hr₂⟩ ::
        ⟨i64, rt₁, rt₂⟩ :: ⟨i64, lf₁, lf₂⟩ :: ⟨i64, r2₁, r2₂⟩ ::
          ⟨.bool, hl₁, hl₂⟩ :: ⟨i64, r₁, r₂⟩ :: ⟨i64, hf₁, hf₂⟩ :: G :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrtInR : ⟨i64, rt₁, rt₂⟩ ∈ ⟨.bool, hr₁, hr₂⟩ ::
        ⟨i64, rt₁, rt₂⟩ :: ⟨i64, lf₁, lf₂⟩ :: ⟨i64, r2₁, r2₂⟩ ::
          ⟨.bool, hl₁, hl₂⟩ :: ⟨i64, r₁, r₂⟩ :: ⟨i64, hf₁, hf₂⟩ :: G :=
      List.mem_cons_of_mem _ List.mem_cons_self
    refine .jnz (.var List.mem_cons_self) ?_
      (.jump List.mem_cons_self (.cons (.var hlfInR) .nil))
    refine wf_emitCmpAt code cmpAbi cmpSym hwfLoad
      (hp.weaken hSubR) (TRel.argRel_weaken hSubR hc) (.var hlfInR) (.var hrtInR) ?_
    intro G' lr₁ lr₂ hSubLR hLrMem
    refine .let_ (.mk _ (.cons (.var hLrMem)
      (.cons (.var (hSubLR _ hrtInR)) (.cons (.var (hSubLR _ hlfInR)) .nil))))
      fun (b₁, ()) (b₂, ()) => ?_
    dsimp only [Tup.zip, List.cons_append, List.nil_append]
    exact .jump List.mem_cons_self (.cons (.var List.mem_cons_self) .nil)

theorem genHeapSortBody_wf {size : Nat} {elemAbi : AbiClass}
    (code : OpsCode size elemAbi) (cmpAbi : AbiClass) (cmpSym : Sym)
    (hwfLoad :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64}
        {k₁ : Tup (Arg V₁) elemAbi.valTys → Expr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) elemAbi.valTys → Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ →
        (∀ (G' : Ctx V₁ V₂) (vs₁ : Tup (Arg V₁) elemAbi.valTys)
           (vs₂ : Tup (Arg V₂) elemAbi.valTys),
          (∀ q ∈ G, q ∈ G') → TRel (ArgRel G') vs₁ vs₂ → Wf G' D (k₁ vs₁) (k₂ vs₂)) →
        Wf G D (code.emitLoadArg p₁ k₁) (code.emitLoadArg p₂ k₂))
    (hwfSwap :
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
        {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {p₁ q₁ : Arg V₁ i64} {p₂ q₂ : Arg V₂ i64}
        {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
        ArgRel G i64 p₁ p₂ → ArgRel G i64 q₁ q₂ → Wf G D k₁ k₂ →
        Wf G D (code.emitSwap p₁ q₁ k₁) (code.emitSwap p₂ q₂ k₂)) :
    (genHeapSortBody code cmpAbi cmpSym).Wf := by
  intro V₁ V₂ L₁ L₂ (p₁, len₁, c₁) (p₂, len₂, c₂)
  dsimp only [genHeapSortBody, loop1, Tup.zip]
  refine .let_ (.mk _ (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self))
    (.cons (argRel_imm64 1#64) .nil))) fun (sm₁, ()) (sm₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .jnz (.var List.mem_cons_self) (.ret .nil) ?_
  refine .let_ (.mk _ (.cons (.var (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
    (.cons (argRel_imm64 1#64) .nil))) fun (hf₁, ()) (hf₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .group
    (fun (bLbl₁, ()) (bLbl₂, ()) => .cons (fun (lo₁, ()) (lo₂, ()) => ?_) .nil)
    (fun (bLbl₁, ()) (bLbl₂, ()) =>
      .jump List.mem_cons_self (.cons (.var List.mem_cons_self) .nil))
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .let_ (.mk _ (.cons (.var List.mem_cons_self) (.cons (argRel_imm64 0#64) .nil)))
    fun (mb₁, ()) (mb₂, ()) => ?_
  dsimp only [Tup.zip, List.cons_append, List.nil_append]
  refine .jnz (.var List.mem_cons_self) ?_ ?_
  · refine .let_ (.mk _ (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self))
      (.cons (argRel_imm64 1#64) .nil))) fun (lo'₁, ()) (lo'₂, ()) => ?_
    dsimp only [Tup.zip, List.cons_append, List.nil_append]
    exact wf_emitSiftDown code cmpAbi cmpSym hwfLoad hwfSwap
      (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      (trel_argRel_map_var c₁ c₂ fun _ hq =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))))))
      (.var List.mem_cons_self)
      (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      (.jump List.mem_cons_self (.cons (.var List.mem_cons_self) .nil))
  · refine .group
      (fun (_eLbl₁, ()) (_eLbl₂, ()) => .cons (fun (_hi₁, ()) (_hi₂, ()) => ?_) .nil)
      (fun (_eLbl₁, ()) (_eLbl₂, ()) => .jump List.mem_cons_self
        (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) .nil))
    dsimp only [Tup.zip, List.cons_append, List.nil_append]
    refine .let_ (.mk _ (.cons (.var List.mem_cons_self) (.cons (argRel_imm64 1#64) .nil)))
      fun (_me₁, ()) (_me₂, ()) => ?_
    dsimp only [Tup.zip, List.cons_append, List.nil_append]
    refine .jnz (.var List.mem_cons_self) ?_ (.ret .nil)
    refine .let_ (.mk _ (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self))
      (.cons (argRel_imm64 1#64) .nil))) fun (_hi'₁, ()) (_hi'₂, ()) => ?_
    dsimp only [Tup.zip, List.cons_append, List.nil_append]
    refine wf_emitSwapAt code hwfSwap
      (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))))
      (argRel_imm64 0#64)
      (.var List.mem_cons_self) ?_
    exact wf_emitSiftDown code cmpAbi cmpSym hwfLoad hwfSwap
      (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))))
      (trel_argRel_map_var c₁ c₂ fun _ hq =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ hq)))))))))
      (argRel_imm64 0#64) (.var List.mem_cons_self)
      (.jump List.mem_cons_self (.cons (.var List.mem_cons_self) .nil))

theorem genHeapSort_wf {α γ : Type} (R : OpsRep α) (C : CmpOps γ R) :
    (genHeapSort R C).Wf :=
  genHeapSortBody_wf R.code C.rCmp.abi C.cmpSym R.wf_emitLoadArg R.wf_emitSwap

theorem wp_emitCmpAt {α γ : Type} (R : OpsRep α) (C : CmpOps γ R)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCmp : EnvHas Γ C.cmpSym C.toCmpSpec.cmpSpec)
    (pData : Arg Val i64) (cmpVars : Tup (Arg Val) C.rCmp.abi.valTys)
    (i j : Arg Val i64) (xs : List α) (c : γ) (R_fr : Mem 64 → Prop) (m : Mem 64)
    (hfits : R.rep.Fits pData.val xs.length)
    (hi : i.val.toNat < xs.length) (hj : j.val.toNat < xs.length)
    (hij : i.val.toNat ≠ j.val.toNat)
    (hm : (arrayBy R.rep pData.val xs ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m)
    (k : Val .bool → Expr Val Cont rs)
    (hk : ∀ m',
      (arrayBy R.rep pData.val xs ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m' →
      wp Γ Q X (k (C.lt c xs[i.val.toNat] xs[j.val.toNat])) m') :
    wp Γ Q X (emitCmpAt R.code C.rCmp.abi C.cmpSym pData cmpVars i j k) m := by
  dsimp only [emitCmpAt]
  simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
    Arg.val_var, Arg.val_imm]
  have hAddr₁ : pData.val + i.val * BitVec.ofNat 64 R.rep.size =
      pData.val + BitVec.ofNat 64 (R.rep.size * i.val.toNat) := hfits.ptr_index_eq hi
  have hAddr₂ : pData.val + j.val * BitVec.ofNat 64 R.rep.size =
      pData.val + BitVec.ofNat 64 (R.rep.size * j.val.toNat) := hfits.ptr_index_eq hj
  obtain ⟨Frame, hArrEq, _⟩ := arrayBy_focus2_swap R.rep pData.val xs hi hj hij
  have hm₁ : (R.rep.atPtr (pData.val + i.val * BitVec.ofNat 64 R.rep.size) xs[i.val.toNat] ⋆
      (R.rep.atPtr (pData.val + j.val * BitVec.ofNat 64 R.rep.size) xs[j.val.toNat] ⋆
        Frame ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr)) m := by
    rw [hAddr₁, hAddr₂]
    rw [hArrEq] at hm
    exact sep_cast hm (by ac_rfl)
  refine R.wp_emitLoadArg _ xs[i.val.toNat] _ m _ hm₁ ?_
  intro vs₁ B₁ hB₁
  rw [Arg.val_var] at hB₁
  have hm₂ : (R.rep.atPtr (pData.val + j.val * BitVec.ofNat 64 R.rep.size) xs[j.val.toNat] ⋆
      (R.rep.argPred (vals vs₁) xs[i.val.toNat] ⋆ B₁ ⋆
        Frame ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr)) m := by
    rw [← hB₁] at hm₁
    exact sep_cast hm₁ (by ac_rfl)
  refine R.wp_emitLoadArg _ xs[j.val.toNat] _ m _ hm₂ ?_
  intro vs₂ B₂ hB₂
  rw [Arg.val_var] at hB₂
  refine wp_call_of_spec _ _ (hCmp _ m _ X ?_)
  dsimp only [CmpSpec.cmpSpec, CmpOps.toCmpSpec]
  rw [Tup.vals_append, Tup.vals_append, Tup.split_append, Tup.split_append]
  refine ⟨c, xs[i.val.toNat], xs[j.val.toNat], B₁ ⋆ B₂ ⋆ Frame ⋆ R_fr, ?_, ?_⟩
  · rw [← hB₂] at hm₂
    exact sep_cast hm₂ (by ac_rfl)
  · intro ok m' hok hm'
    subst hok
    apply hk m'
    rw [hArrEq]
    have hmRecomb : (R.rep.atPtr (pData.val + BitVec.ofNat 64 (R.rep.size * i.val.toNat))
          xs[i.val.toNat] ⋆
        R.rep.atPtr (pData.val + BitVec.ofNat 64 (R.rep.size * j.val.toNat))
          xs[j.val.toNat] ⋆ Frame ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m' := by
      rw [← hAddr₁, ← hAddr₂, ← hB₁, ← hB₂]
      exact sep_cast hm' (by ac_rfl)
    exact sep_cast hmRecomb (by ac_rfl)

theorem wp_emitSwapAt {α : Type} (R : OpsRep α)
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
  dsimp only [emitSwapAt]
  simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
    Arg.val_var, Arg.val_imm]
  have hAddr₁ : pData.val + i.val * BitVec.ofNat 64 R.rep.size =
      pData.val + BitVec.ofNat 64 (R.rep.size * i.val.toNat) := hfits.ptr_index_eq hi
  have hAddr₂ : pData.val + j.val * BitVec.ofNat 64 R.rep.size =
      pData.val + BitVec.ofNat 64 (R.rep.size * j.val.toNat) := hfits.ptr_index_eq hj
  obtain ⟨Frame, hArrEq, hArrSw⟩ := arrayBy_focus2_swap R.rep pData.val xs hi hj hij
  have hmFocus : (R.rep.atPtr (pData.val + i.val * BitVec.ofNat 64 R.rep.size) xs[i.val.toNat] ⋆
      R.rep.atPtr (pData.val + j.val * BitVec.ofNat 64 R.rep.size) xs[j.val.toNat] ⋆
      (Frame ⋆ R_fr)) m := by
    rw [hAddr₁, hAddr₂]
    rw [hArrEq] at hm
    exact sep_cast hm (by ac_rfl)
  refine R.wp_emitSwap _ _ xs[i.val.toNat] xs[j.val.toNat] (Frame ⋆ R_fr) m k hmFocus ?_
  intro m' hm'
  rw [Arg.val_var, Arg.val_var] at hm'
  apply hk m'
  rw [hAddr₁, hAddr₂] at hm'
  rw [hArrSw]
  exact sep_cast hm' (by ac_rfl)

theorem wp_emitSiftDown {α γ : Type} (R : OpsRep α) (C : CmpOps γ R)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCmp : EnvHas Γ C.cmpSym C.toCmpSpec.cmpSpec)
    (pData : Arg Val i64) (cmpVars : Tup (Arg Val) C.rCmp.abi.valTys)
    (lo hi : Arg Val i64) (xs₀ : List α) (c : γ) (R_fr : Mem 64 → Prop) (m₀ : Mem 64)
    (hfits : R.rep.Fits pData.val xs₀.length)
    (hloHi : lo.val.toNat < hi.val.toNat)
    (hhiLen : hi.val.toNat ≤ xs₀.length)
    (hHeapSucc : HeapRange (fun a b => C.lt c b a = false) xs₀ (lo.val.toNat + 1) hi.val.toNat)
    (hm₀ : (arrayBy R.rep pData.val xs₀ ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m₀)
    (k : Expr Val Cont rs)
    (hk : ∀ (xs' : List α) m',
      xs'.Perm xs₀ →
      xs'.drop hi.val.toNat = xs₀.drop hi.val.toNat →
      HeapRange (fun a b => C.lt c b a = false) xs' lo.val.toNat hi.val.toNat →
      (arrayBy R.rep pData.val xs' ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m' →
      wp Γ Q X k m') :
    wp Γ Q X (emitSiftDown R.code C.rCmp.abi C.cmpSym pData cmpVars lo hi k) m₀ := by
  let le : α → α → Prop := fun a b => C.lt c b a = false
  have hleRefl : ∀ a, le a a := C.toCmpSpec.le_refl c
  have hleTrans : ∀ {a b d}, le a b → le b d → le a d := fun h1 h2 =>
    C.toCmpSpec.le_trans c h1 h2
  have hnLt64 : xs₀.length < 2 ^ 64 := by
    have h1 := R.rep.size_pos
    have : 1 * xs₀.length ≤ R.rep.size * xs₀.length := Nat.mul_le_mul_right _ h1
    have := hfits.1
    omega
  dsimp only [emitSiftDown]
  change ∀ Js, Closed Γ Q X _ Js → wp Γ Q X _ m₀
  intro (exitJ, ()) ⟨hExitRaw, _⟩
  have hExit : ∀ m',
      (∃ xs' : List α,
        xs'.Perm xs₀ ∧
        xs'.drop hi.val.toNat = xs₀.drop hi.val.toNat ∧
        HeapRange le xs' lo.val.toNat hi.val.toNat ∧
        (arrayBy R.rep pData.val xs' ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) m') →
      exitJ () m' :=
    fun m' ⟨xs', hPerm, hDrop, hHr, hm'⟩ => hExitRaw () m' (hk xs' m' hPerm hDrop hHr hm')
  simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
    Arg.val_imm]
  have h1mod : (1#64).toNat % 64 = 1 := rfl
  let half : BitVec 64 := hi.val >>> ((1#64).toNat % 64)
  have hHalf : half.toNat = hi.val.toNat / 2 := by
    dsimp only [half]
    rw [h1mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine wp_loop1 _ _
    (fun rem (r, ()) mc =>
      rem = hi.val.toNat - r.toNat ∧
      ∃ xs : List α,
        xs.Perm xs₀ ∧
        xs.drop hi.val.toNat = xs₀.drop hi.val.toNat ∧
        SiftInv le xs lo.val.toNat hi.val.toNat r.toNat ∧
        (arrayBy R.rep pData.val xs ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) mc)
    (fun _siftJ _rem (r, ()) mc ih ⟨_hrem, xs, hPerm, hDrop, hSift, hmc⟩ => ?_)
    (fun _siftJ hSiftJ => ?_)
  · have hxsLen : xs.length = xs₀.length := hPerm.length_eq
    have hhiXs : hi.val.toNat ≤ xs.length := hSift.2.2.1
    have hfitsXs : R.rep.Fits pData.val xs.length := hxsLen ▸ hfits
    simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
      CmpOp.evalBits, wp_jnz, Arg.val_var, Arg.val_imm]
    constructor
    · intro hHasLeftB
      have hrHalf : r.toNat < hi.val.toNat / 2 := by
        simp only [BitVec.ult, decide_eq_true_eq] at hHasLeftB
        change r.toNat < half.toNat at hHasLeftB
        omega
      let left : BitVec 64 := r * 2#64 + 1#64
      let right : BitVec 64 := left + 1#64
      have hLeftNat : left.toNat = 2 * r.toNat + 1 := by
        dsimp only [left]
        have hr2 : (r * 2#64).toNat = 2 * r.toNat := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
          change (r.toNat * (2 % 2 ^ 64)) % 2 ^ 64 = 2 * r.toNat
          rw [Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64), Nat.mul_comm,
            Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_add, hr2, BitVec.toNat_ofNat]
        change (2 * r.toNat + 1 % 2 ^ 64) % 2 ^ 64 = 2 * r.toNat + 1
        rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      have hRightNat : right.toNat = 2 * r.toNat + 2 := by
        dsimp only [right]
        rw [BitVec.toNat_add, hLeftNat, BitVec.toNat_ofNat]
        change (2 * r.toNat + 1 + 1 % 2 ^ 64) % 2 ^ 64 = 2 * r.toNat + 2
        rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      have hLeftHi : left.toNat < hi.val.toNat := by omega
      have hLeftLen : left.toNat < xs.length := by omega
      change ∀ JsPick, Closed Γ Q X _ JsPick → wp Γ Q X _ mc
      intro (pickJ, ()) ⟨hPickRaw, _⟩
      have hPick : ∀ (bestTup : Tup Val [i64]) mp,
          ((bestTup.1.toNat = 2 * r.toNat + 1 ∨ bestTup.1.toNat = 2 * r.toNat + 2) ∧
            bestTup.1.toNat < hi.val.toNat ∧
            (∀ ch, (ch = 2 * r.toNat + 1 ∨ ch = 2 * r.toNat + 2) → ch < hi.val.toNat →
              ∀ (hcL : ch < xs.length) (hbL : bestTup.1.toNat < xs.length),
                le (xs[ch]'hcL) (xs[bestTup.1.toNat]'hbL)) ∧
            (arrayBy R.rep pData.val xs ⋆ C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) mp) →
          pickJ bestTup mp := by
        intro (best, ()) mp ⟨hBestCh, hBestHi, hDom, hmp⟩
        dsimp only at hBestCh hBestHi hDom
        apply hPickRaw (best, ()) mp
        have hrLen : r.toNat < xs.length := by omega
        have hBestLen : best.toNat < xs.length := by omega
        have hDomBest : ∀ ch, (ch = 2 * r.toNat + 1 ∨ ch = 2 * r.toNat + 2) →
            ch < hi.val.toNat → ∀ (hcL : ch < xs.length),
              le (xs[ch]'hcL) (xs[best.toNat]'hBestLen) :=
          fun ch hch hchHi hcL => hDom ch hch hchHi hcL hBestLen
        have hrNeBest : r.toNat ≠ best.toNat := by rcases hBestCh with h1 | h1 <;> omega
        refine wp_emitCmpAt R C hCmp pData cmpVars (.var r) (.var best) xs c R_fr mp
          hfitsXs hrLen hBestLen hrNeBest hmp _ ?_
        intro mp' hmp'
        rw [wp_jnz, Arg.val_var]
        constructor
        · intro hLtRB
          have hLeRB : le (xs[r.toNat]'hrLen) (xs[best.toNat]'hBestLen) :=
            C.toCmpSpec.le_of_lt c hLtRB
          have hmpSwap : (arrayBy R.rep pData.val xs ⋆
              (C.rCmp.argPred (vals cmpVars) c ⋆ R_fr)) mp' := sep_cast hmp' (by ac_rfl)
          refine wp_emitSwapAt R pData (.var r) (.var best) xs
            (C.rCmp.argPred (vals cmpVars) c ⋆ R_fr) mp'
            hfitsXs hrLen hBestLen hrNeBest hmpSwap _ ?_
          intro mSw hmSw
          rw [Arg.val_var, Arg.val_var] at hmSw
          rw [wp_jump]
          apply ih (hi.val.toNat - best.toNat) (best, ()) mSw (by
            rcases hBestCh with h1 | h1 <;> omega)
          refine ⟨rfl, listSwap xs r.toNat best.toNat, (listSwap_perm xs _ _).trans hPerm, ?_, ?_,
            sep_cast hmSw (by ac_rfl)⟩
          · rw [listSwap_drop_of_lt xs hSift.2.1 hBestHi (by omega), hDrop]
          · exact siftInv_step_swap hSift hBestCh hBestHi hBestLen hDomBest (fun _ => hLeRB)
        · intro hGeRB
          rw [wp_jump]
          apply hExit mp'
          exact ⟨xs, hPerm, hDrop,
            heapRange_of_siftInv_done (@hleTrans) hSift hBestLen hDomBest (fun _ => hGeRB), hmp'⟩
      simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
        CmpOp.evalBits, wp_jnz, Arg.val_var]
      constructor
      · intro hHasRightB
        have hRightHi : right.toNat < hi.val.toNat := by
          simp only [BitVec.ult, decide_eq_true_eq] at hHasRightB
          change right.toNat < hi.val.toNat at hHasRightB
          exact hHasRightB
        have hRightLen : right.toNat < xs.length := by omega
        refine wp_emitCmpAt R C hCmp pData cmpVars (.var left) (.var right) xs c R_fr mc
          hfitsXs hLeftLen hRightLen (by rw [Arg.val_var, Arg.val_var]; omega) hmc _ ?_
        intro mc' hmc'
        simp only [wp_let_op3, OpCode.wp, wp_jump, vals, Arg.val_var]
        change pickJ (if C.lt c xs[left.toNat] xs[right.toNat] then right else left, ()) mc'
        cases hLR : C.lt c xs[left.toNat] xs[right.toNat] with
        | true =>
          rw [ite_eq_left rfl]
          apply hPick (right, ()) mc'
          refine ⟨Or.inr hRightNat, hRightHi, ?_, hmc'⟩
          intro ch hch _ _hcL _hbL
          rcases hch with rfl | rfl
          · have h1 : C.lt c xs[right.toNat] xs[left.toNat] = false := C.asym c _ _ hLR
            simpa only [hLeftNat, hRightNat] using h1
          · simpa only [hRightNat] using hleRefl xs[2 * r.toNat + 2]
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          apply hPick (left, ()) mc'
          refine ⟨Or.inl hLeftNat, hLeftHi, ?_, hmc'⟩
          intro ch hch _ _hcL _hbL
          rcases hch with rfl | rfl
          · simpa only [hLeftNat] using hleRefl xs[2 * r.toNat + 1]
          · simpa only [hLeftNat, hRightNat] using hLR
      · intro hNoRightB
        have hRightGe : hi.val.toNat ≤ right.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hNoRightB
          change ¬ right.toNat < hi.val.toNat at hNoRightB
          omega
        rw [wp_jump]
        apply hPick (left, ()) mc
        refine ⟨Or.inl hLeftNat, hLeftHi, ?_, hmc⟩
        intro ch hch hchHi _hcL _hbL
        rcases hch with rfl | rfl
        · simpa [hLeftNat] using hleRefl _
        · omega
    · intro hNoLeftB
      have hLeaf : hi.val.toNat ≤ 2 * r.toNat + 1 := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hNoLeftB
        change ¬ r.toNat < half.toNat at hNoLeftB
        omega
      rw [wp_jump]
      apply hExit mc
      exact ⟨xs, hPerm, hDrop, heapRange_of_siftInv_leaf hSift hLeaf, hmc⟩
  · rw [wp_jump]
    apply hSiftJ (hi.val.toNat - lo.val.toNat) (lo.val, ()) m₀
    exact ⟨rfl, xs₀, .refl _, rfl, siftInv_of_succ hloHi hHeapSucc, hm₀⟩

/-- Once-for-all Layer-B1 soundness theorem for `genHeapSort` across `.regHandle`, `.sroa`, and
`.memOnly` (`<= std3`, zero `Tup` cast hacks). -/
theorem genHeapSort_spec {α γ : Type} (R : OpsRep α) (C : CmpOps γ R)
    (Γ : Env) (hCmp : EnvHas Γ C.cmpSym C.toCmpSpec.cmpSpec) :
    FuncSatisfies Γ (genHeapSort R C) (sortSpec C.toCmpSpec) := by
  intro (pData, len, cmpArgs) m₀ Q X ⟨xs₀, c, R_fr, hlen, hfits, hm₀, hQ⟩
  dsimp only at hlen hfits hm₀ hQ
  let le : α → α → Prop := fun a b => C.lt c b a = false
  have hleRefl : ∀ a, le a a := C.toCmpSpec.le_refl c
  have hleTrans : ∀ {a b d}, le a b → le b d → le a d := fun h1 h2 =>
    C.toCmpSpec.le_trans c h1 h2
  have h1Nat : (1#64).toNat = 1 := rfl
  have h0Nat : (0#64).toNat = 0 := rfl
  have h1Mod : (1#64).toNat % 64 = 1 := rfl
  dsimp only [Func.wp, genHeapSort, genHeapSortBody]
  simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
    CmpOp.evalBits, wp_jnz, Arg.val_var, Arg.val_imm]
  constructor
  · intro hSmallB
    have hSmall : xs₀.length ≤ 1 := by
      simp only [BitVec.ule, decide_eq_true_eq, hlen, h1Nat] at hSmallB
      exact hSmallB
    rw [wp_ret]
    apply hQ xs₀ m₀ (.refl _) _ hm₀
    rcases xs₀ with _ | ⟨_, _ | ⟨_, _⟩⟩
    · exact .nil
    · exact .cons (fun _ h => nomatch h) .nil
    · simp at hSmall
  · intro hGt1B
    have hGt1 : 1 < xs₀.length := by
      simp only [BitVec.ule, decide_eq_false_iff_not, hlen, h1Nat] at hGt1B
      omega
    let half : BitVec 64 := len >>> ((1#64).toNat % 64)
    have hHalf : half.toNat = xs₀.length / 2 := by
      dsimp only [half]
      rw [h1Mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hlen]
    refine wp_loop1 _ _
      (fun rem (lo, ()) mb =>
        lo.toNat ≤ xs₀.length / 2 ∧ rem = lo.toNat ∧
        ∃ xs : List α,
          xs.Perm xs₀ ∧
          HeapRange le xs lo.toNat xs₀.length ∧
          (arrayBy R.rep pData xs ⋆ C.rCmp.argPred cmpArgs c ⋆ R_fr) mb)
      (fun _buildJ _rem (lo, ()) mb ihB ⟨_hloLe, _hremB, xsB, hPermB, hHrB, hmb⟩ => ?_)
      (fun _buildJ hBuildJ => ?_)
    · simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
        CmpOp.evalBits, wp_jnz, Arg.val_var, Arg.val_imm]
      constructor
      · intro hMoreB
        have hloPos : 0 < lo.toNat := by
          simp only [BitVec.ult, decide_eq_true_eq, h0Nat] at hMoreB
          exact hMoreB
        have hlo' : (lo - 1#64).toNat = lo.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1Nat]; omega)), h1Nat]
        have hxsBLen : xsB.length = xs₀.length := hPermB.length_eq
        have hmb' : (arrayBy R.rep pData xsB ⋆
            C.rCmp.argPred (vals (cmpArgs.map fun _ => Arg.var)) c ⋆ R_fr) mb := by
          rwa [vals_map_var]
        refine wp_emitSiftDown R C hCmp (.var pData) (cmpArgs.map fun _ => Arg.var)
          (.var (lo - 1#64)) (.var len) xsB c R_fr mb
          (hxsBLen ▸ hfits)
          (by rw [Arg.val_var, Arg.val_var, hlo', hlen]; omega)
          (by rw [Arg.val_var, hlen, hxsBLen]; exact Nat.le_refl _)
          (by rw [Arg.val_var, Arg.val_var, hlo', Nat.sub_add_cancel hloPos, hlen]; exact hHrB)
          hmb' _ ?_
        intro xsB' mb' hPerm' _ hHr' hmbOut
        rw [vals_map_var] at hmbOut
        rw [wp_jump]
        apply ihB (lo.toNat - 1) (lo - 1#64, ()) mb' (by omega)
        refine ⟨by omega, hlo'.symm, xsB', hPerm'.trans hPermB, ?_, hmbOut⟩
        simpa [Arg.val_var, hlen] using hHr'
      · intro hLoZeroB
        have hloZero : lo.toNat = 0 := by
          simp only [BitVec.ult, decide_eq_false_iff_not, h0Nat] at hLoZeroB
          omega
        rw [hloZero] at hHrB
        refine wp_loop1 _ _
          (fun remE (hi, ()) me =>
            1 ≤ hi.toNat ∧ hi.toNat ≤ xs₀.length ∧ remE = hi.toNat - 1 ∧
            ∃ xsE : List α,
              xsE.Perm xs₀ ∧
              HeapRange le xsE 0 hi.toNat ∧
              (∀ u v, (hu : u < hi.toNat) → (hv : hi.toNat ≤ v) → (hvl : v < xsE.length) →
                le (xsE[u]'(Nat.lt_trans hu (Nat.lt_of_le_of_lt hv hvl)))
                   (xsE[v]'hvl)) ∧
              (xsE.drop hi.toNat).Pairwise le ∧
              (arrayBy R.rep pData xsE ⋆ C.rCmp.argPred cmpArgs c ⋆ R_fr) me)
          (fun _extJ _remE (hi, ()) me ihE
            ⟨_hhiGe1, hhiLeN, _hremE, xsE, hPermE, hHrE, hPart, hSortSuf, hme⟩ => ?_)
          (fun _extJ hExtJ => ?_)
        · have hxsELen : xsE.length = xs₀.length := hPermE.length_eq
          simp only [wp_let_op2, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
            CmpOp.evalBits, wp_jnz, Arg.val_var, Arg.val_imm]
          constructor
          · intro hMoreE
            have hhiGt1 : 1 < hi.toNat := by
              simp only [BitVec.ult, decide_eq_true_eq, h1Nat] at hMoreE
              exact hMoreE
            let hi' : BitVec 64 := hi - 1#64
            have hhi' : hi'.toNat = hi.toNat - 1 := by
              dsimp only [hi']
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1Nat]; omega)), h1Nat]
            have h0Lt : (Arg.imm (t := i64) 0#64).val.toNat < xsE.length := by
              rw [Arg.val_imm, h0Nat]; omega
            have h0LtRaw : 0 < xsE.length := by omega
            have hhi'Lt : hi'.toNat < xsE.length := by omega
            have hmeSwap : (arrayBy R.rep pData xsE ⋆
                (C.rCmp.argPred cmpArgs c ⋆ R_fr)) me := sep_cast hme (by ac_rfl)
            refine wp_emitSwapAt R (.var pData) (.imm 0#64) (.var hi') xsE
              (C.rCmp.argPred cmpArgs c ⋆ R_fr) me (hxsELen ▸ hfits)
              h0Lt (by rw [Arg.val_var]; exact hhi'Lt)
              (by rw [Arg.val_imm, Arg.val_var, h0Nat]; omega) hmeSwap _ ?_
            intro mSw hmSw
            rw [Arg.val_var, Arg.val_imm, Arg.val_var, h0Nat] at hmSw
            let xsSw := listSwap xsE 0 hi'.toNat
            have hxsSwLen : xsSw.length = xs₀.length := by
              dsimp only [xsSw]; rw [listSwap_length, hxsELen]
            have hMax0 := heapRange_zero_max hleRefl hleTrans hHrE
            have hHrSw : HeapRange le xsSw 1 hi'.toNat := by
              dsimp only [xsSw]; rw [hhi']
              exact heapRange_after_extract_swap hhiGt1 hHrE
            have hDropHi : xsSw.drop hi.toNat = xsE.drop hi.toNat := by
              dsimp only [xsSw]
              exact listSwap_drop_of_lt xsE (by omega) (by omega) (by omega)
            have hSwAtHi' : xsSw[hi'.toNat]'(by omega) = xsE[0]'h0LtRaw :=
              listSwap_getElem_right xsE h0LtRaw hhi'Lt
            have hPartSw : ∀ x ∈ xsSw.take hi'.toNat, ∀ v, hi'.toNat ≤ v →
                (hvLt : v < xsSw.length) → le x (xsSw[v]'hvLt) := by
              intro x hx v hvLo hvLt
              obtain ⟨u, huLt, rfl⟩ := List.getElem_of_mem hx
              rw [List.length_take_of_le (by omega)] at huLt
              rw [List.getElem_take]
              have hxPre : le (xsSw[u]'(by omega)) (xsE[0]'h0LtRaw) := by
                by_cases hu0 : u = 0
                · subst hu0
                  dsimp only [xsSw]
                  rw [listSwap_getElem_left xsE h0LtRaw hhi'Lt]
                  exact hMax0 hi'.toNat (by omega) hhi'Lt h0LtRaw
                · dsimp only [xsSw]
                  rw [listSwap_getElem_other xsE h0LtRaw hhi'Lt (by omega) hu0 (by omega)]
                  exact hMax0 u (by omega) (by omega) h0LtRaw
              by_cases hvEq : v = hi'.toNat
              · subst hvEq
                simpa [hSwAtHi'] using hxPre
              · have hvGeHi : hi.toNat ≤ v := by omega
                have hvEqOld : xsSw[v]'hvLt = xsE[v]'(by omega) :=
                  listSwap_getElem_other xsE h0LtRaw hhi'Lt (by omega) (by omega) (by omega)
                rw [hvEqOld]
                exact hleTrans hxPre (hPart 0 v (by omega) hvGeHi (by omega))
            have hPairSw : (xsSw.drop hi'.toNat).Pairwise le := by
              rw [hhi', drop_pred_cons_getElem xsSw (by omega) (by omega), hDropHi]
              refine List.Pairwise.cons (fun y hy => ?_) hSortSuf
              obtain ⟨off, hoffLt, rfl⟩ := List.getElem_of_mem hy
              rw [List.length_drop] at hoffLt
              have hIdxEq : (xsE.drop hi.toNat)[off] = xsE[hi.toNat + off]'(by omega) :=
                List.getElem_drop
              rw [hIdxEq, show xsSw[hi.toNat - 1]'(by omega) = xsE[0]'h0LtRaw by
                simpa [hhi'] using hSwAtHi']
              exact hPart 0 (hi.toNat + off) (by omega) (by omega) (by omega)
            have hmSw' : (arrayBy R.rep pData xsSw ⋆
                C.rCmp.argPred (vals (cmpArgs.map fun _ => Arg.var)) c ⋆ R_fr) mSw := by
              rw [vals_map_var]
              exact sep_cast hmSw (by ac_rfl)
            refine wp_emitSiftDown R C hCmp (.var pData) (cmpArgs.map fun _ => Arg.var)
              (.imm 0#64) (.var hi') xsSw c R_fr mSw
              (hxsSwLen ▸ hfits)
              (by rw [Arg.val_imm, Arg.val_var, h0Nat]; omega)
              (by rw [Arg.val_var]; omega)
              (by rw [Arg.val_imm, Arg.val_var, h0Nat]; exact hHrSw) hmSw' _ ?_
            intro xsE' me' hPermSift hDropSift hHrE' hme'
            rw [Arg.val_var] at hDropSift
            rw [Arg.val_imm, Arg.val_var, h0Nat] at hHrE'
            rw [Arg.val_var, vals_map_var] at hme'
            rw [wp_jump]
            apply ihE (hi'.toNat - 1) (hi', ()) me' (by omega)
            have hPermTake : (xsE'.take hi'.toNat).Perm (xsSw.take hi'.toNat) := by
              have h1 := List.take_append_drop hi'.toNat xsE'
              have h2 := List.take_append_drop hi'.toNat xsSw
              have hAppPerm : (xsE'.take hi'.toNat ++ xsE'.drop hi'.toNat).Perm
                  (xsSw.take hi'.toNat ++ xsSw.drop hi'.toNat) := by
                rw [h1, h2]; exact hPermSift
              rw [hDropSift] at hAppPerm
              exact (List.perm_append_right_iff _).mp hAppPerm
            refine ⟨by omega, by omega, rfl, xsE',
              hPermSift.trans ((listSwap_perm xsE _ _).trans hPermE), hHrE', ?_,
              by rwa [hDropSift], hme'⟩
            intro u v huLt hvLo hvLt
            have hxsE'Len : xsE'.length = xsSw.length := hPermSift.length_eq
            have huMemTake : xsE'[u] ∈ xsE'.take hi'.toNat := by
              have hEqTake : xsE'[u] = (xsE'.take hi'.toNat)[u]'(by
                  rw [List.length_take_of_le (by omega)]; exact huLt) :=
                (List.getElem_take).symm
              rw [hEqTake]
              exact List.getElem_mem _
            have huMemSw : xsE'[u] ∈ xsSw.take hi'.toNat := hPermTake.subset huMemTake
            have hvDropEq : xsE'[v] = xsSw[v]'(by omega) := by
              have hOpt := congrArg (fun l : List α => l[v - hi'.toNat]?) hDropSift
              have hL1 : v - hi'.toNat < (xsE'.drop hi'.toNat).length := by
                rw [List.length_drop]; omega
              have hL2 : v - hi'.toNat < (xsSw.drop hi'.toNat).length := by
                rw [List.length_drop]; omega
              rw [List.getElem?_eq_getElem hL1, List.getElem?_eq_getElem hL2,
                List.getElem_drop, List.getElem_drop] at hOpt
              have hVal := Option.some.inj hOpt
              have hIdxSum : hi'.toNat + (v - hi'.toNat) = v := by omega
              simpa [hIdxSum] using hVal
            rw [hvDropEq]
            exact hPartSw _ huMemSw v hvLo (by omega)
          · intro hLe1B
            have hhi1 : hi.toNat = 1 := by
              simp only [BitVec.ult, decide_eq_false_iff_not, h1Nat] at hLe1B
              omega
            rw [wp_ret]
            apply hQ xsE me hPermE _ hme
            rw [hhi1] at hPart hSortSuf
            have hDecomp : xsE = (xsE[0]'(by omega)) :: xsE.drop 1 := by
              simpa using drop_pred_cons_getElem xsE (k := 1) (by decide) (by omega)
            rw [hDecomp]
            refine List.Pairwise.cons (fun y hy => ?_) hSortSuf
            obtain ⟨off, hoffLt, rfl⟩ := List.getElem_of_mem hy
            rw [List.length_drop] at hoffLt
            rw [List.getElem_drop]
            exact hPart 0 (1 + off) (by decide) (by omega) (by omega)
        · rw [wp_jump]
          dsimp only [vals, Arg.val_var]
          apply hExtJ (xs₀.length - 1) (len, ()) mb
          refine ⟨by rw [hlen]; omega, by rw [hlen]; exact Nat.le_refl _, by rw [hlen],
            xsB, hPermB, by rwa [hlen], ?_, ?_, hmb⟩
          · intro _ _ _ hvLo hvLt
            rw [hlen] at hvLo
            have := hPermB.length_eq
            omega
          · rw [hlen, ← hPermB.length_eq, List.drop_length]
            exact .nil
    · rw [wp_jump]
      dsimp only [vals, Arg.val_var]
      apply hBuildJ (xs₀.length / 2) (half, ()) m₀
      exact ⟨by omega, hHalf.symm, xs₀, .refl _, hHalf ▸ heapRange_init_half le xs₀, hm₀⟩

end

end LeanQbe.T.Rep
