module

public import LeanQbe.T.Flat

/-!
# Shared First-Order De Bruijn Variable & Label Shift Kit (`TFlatShiftKit`)

Reusable de Bruijn index shifting over `TFlat` and `TBlocks` (`shiftArgAbove`, `tArgShift`,
`shiftTupAbove`, `shiftTFlat`, `shiftTBlocks`, `shiftLabelsTFlat`, `shiftLabelsTBlocks`), extracted
from `ZeroPeel` so native `TFlat` binder-moving passes (loop peeling, constant-fill widening,
group float-in, etc.) share one canonical implementation and proof kit
(`LeanQbe.T.TFlatShiftKitLemmas`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace TFlatShiftKit

/-- Shift de Bruijn variable indices `≥ d` by `+n` inside an operand. -/
@[expose] def shiftArgAbove (d n : Nat) : {t : Ty} → Arg K t → Arg K t
  | _, .var i => if i >= d then .var (i + n) else .var i
  | _, .imm v => .imm v

/-- Shift all variable indices in an operand by `+n`. -/
abbrev tArgShift (n : Nat) {t : Ty} (a : Arg K t) : Arg K t :=
  shiftArgAbove 0 n a

/-- Shift de Bruijn variable indices `≥ d` by `+n` across an operand tuple. -/
@[expose] def shiftTupAbove (d n : Nat) : {ts : List Ty} → Tup (Arg K) ts → Tup (Arg K) ts
  | [], () => ()
  | _ :: _, (a, as) => (shiftArgAbove d n a, shiftTupAbove d n as)

mutual
/-- Shift free de Bruijn variable indices `≥ d` by `+n` inside a `TFlat` term. -/
@[expose] def shiftTFlat (d n : Nat) : {rs : List Ty} → TFlat rs → TFlat rs
  | _, .let_ (ts := ts) op k =>
    let ⟨code, args⟩ := op
    .let_ ⟨code, shiftTupAbove d n args⟩ (shiftTFlat (d + ts.length) n k)
  | _, .roAddr sym k => .roAddr sym (shiftTFlat (d + 1) n k)
  | _, .fnAddr sym k => .fnAddr sym (shiftTFlat (d + 1) n k)
  | _, .load t a k => .load t (shiftArgAbove d n a) (shiftTFlat (d + 1) n k)
  | _, .store v a k => .store (shiftArgAbove d n v) (shiftArgAbove d n a) (shiftTFlat d n k)
  | _, .call f bs (hint := h) args k =>
    .call f bs (hint := h) (shiftTupAbove d n args) (shiftTFlat (d + bs.length) n k)
  | _, .callTable tbl bs idx args k =>
    .callTable tbl bs (shiftArgAbove d n idx) (shiftTupAbove d n args)
      (shiftTFlat (d + bs.length) n k)
  | _, .callInd fn bs args k =>
    .callInd (shiftArgAbove d n fn) bs (shiftTupAbove d n args)
      (shiftTFlat (d + bs.length) n k)
  | _, .stackalloc size align ts body k =>
    .stackalloc size align ts (shiftTFlat (d + 1) n body) (shiftTFlat (d + ts.length) n k)
  | _, .jnz c t e => .jnz (shiftArgAbove d n c) (shiftTFlat d n t) (shiftTFlat d n e)
  | _, .jump j args => .jump j (shiftTupAbove d n args)
  | _, .ret vs => .ret (shiftTupAbove d n vs)
  | _, .exit f args => .exit f (shiftTupAbove d n args)
  | _, .hlt => .hlt
  | _, .group bs k => .group (shiftTBlocks d n bs) (shiftTFlat d n k)

/-- Block-list companion of `shiftTFlat`. -/
@[expose] def shiftTBlocks (d n : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs => .cons (shiftTFlat (d + ts.length) n b) (shiftTBlocks d n bs)
end

mutual
/-- Shift free de Bruijn label indices `≥ dl` by `+nl` inside a `TFlat` term. -/
@[expose] def shiftLabelsTFlat (dl nl : Nat) : {rs : List Ty} → TFlat rs → TFlat rs
  | _, .let_ op k => .let_ op (shiftLabelsTFlat dl nl k)
  | _, .roAddr sym k => .roAddr sym (shiftLabelsTFlat dl nl k)
  | _, .fnAddr sym k => .fnAddr sym (shiftLabelsTFlat dl nl k)
  | _, .load t a k => .load t a (shiftLabelsTFlat dl nl k)
  | _, .store v a k => .store v a (shiftLabelsTFlat dl nl k)
  | _, .call f bs (hint := h) args k =>
    .call f bs (hint := h) args (shiftLabelsTFlat dl nl k)
  | _, .callTable tbl bs idx args k => .callTable tbl bs idx args (shiftLabelsTFlat dl nl k)
  | _, .callInd fn bs args k => .callInd fn bs args (shiftLabelsTFlat dl nl k)
  | _, .stackalloc size align ts body k => .stackalloc size align ts body (shiftLabelsTFlat dl nl k)
  | _, .jnz c t e => .jnz c (shiftLabelsTFlat dl nl t) (shiftLabelsTFlat dl nl e)
  | _, .jump j args => .jump (if j >= dl then j + nl else j) args
  | _, .ret vs => .ret vs
  | _, .exit f args => .exit f args
  | _, .hlt => .hlt
  | _, .group (sig := sig) bs k =>
    .group (shiftLabelsTBlocks (dl + sig.length) nl bs)
      (shiftLabelsTFlat (dl + sig.length) nl k)

/-- Block-list companion of `shiftLabelsTFlat`. -/
@[expose] def shiftLabelsTBlocks (dl nl : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (shiftLabelsTFlat dl nl b) (shiftLabelsTBlocks dl nl bs)
end

end TFlatShiftKit

end LeanQbe.T
