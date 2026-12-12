/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.TFlatShiftKit

/-!
# Boolean Short-Circuiting & Pure Def Sinking (`OptFlatBranchShortcircuit`)

First-order `TFlat → TFlat` pass (`boolShortcircuitFlat`) eliminating materialized boolean
`or`/`and` branch predicates (`jnz (or c1 c2) T F` → `jnz c1 T (jnz c2 T F)`,
`jnz (and c1 c2) T F` → `jnz c1 (jnz c2 T F) F`, sharing non-trivial `T`/`F` via a 0-arg
`.group` join block to prevent code growth and enable AArch64 `ccmp`) and sinking pure
single-arm defs (plus base-interfering `add`/`sub` immediate bumps) past `jnz` so comparisons
fuse directly into conditional branches without `sete`/`setb`/`orb` (x86-64) or `cset`/`csinc`
(AArch64) materializations or copy trampolines.

Soundness (`boolShortcircuitFlat_wfCheck`, `boolShortcircuitFlat_callsOk`,
`boolShortcircuitFlat_spec`, `Func.boolShortcircuit_{wf,callsOk,spec}`, `<= std3`) lives in
`LeanQbe.T.OptFlatBranchShortcircuitLemmas`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace OptFlatBranch

open TFlatShiftKit

/-! ## 1. Variable Occurrence, Unshifting, and Adjacent-Binder Swapping -/

/-- True iff `a : Arg K t` refers to de Bruijn variable index `d`. -/
def hasVarArg (d : Nat) {t : Ty} : Arg K t → Bool
  | .var i => i == d
  | .imm _ => false

/-- True iff any operand in `args` refers to de Bruijn variable index `d`. -/
def hasVarArgs (d : Nat) : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => false
  | _ :: _, (a, as) => hasVarArg d a || hasVarArgs d as

mutual
/-- True iff free de Bruijn variable index `d` occurs anywhere in `tf`. -/
def hasVarTFlat (d : Nat) {rs : List Ty} : TFlat rs → Bool
  | .let_ (ts := ts) op k => hasVarArgs d op.args || hasVarTFlat (d + ts.length) k
  | .roAddr _ k => hasVarTFlat (d + 1) k
  | .fnAddr _ k => hasVarTFlat (d + 1) k
  | .load _ a k => hasVarArg d a || hasVarTFlat (d + 1) k
  | .store v a k => hasVarArg d v || hasVarArg d a || hasVarTFlat d k
  | .call _ bs args k _ => hasVarArgs d args || hasVarTFlat (d + bs.length) k
  | .callTable _ bs idx args k =>
    hasVarArg d idx || hasVarArgs d args || hasVarTFlat (d + bs.length) k
  | .callInd fn bs args k =>
    hasVarArg d fn || hasVarArgs d args || hasVarTFlat (d + bs.length) k
  | .jnz c t e => hasVarArg d c || hasVarTFlat d t || hasVarTFlat d e
  | .jump _ args => hasVarArgs d args
  | .ret vs => hasVarArgs d vs
  | .exit _ args => hasVarArgs d args
  | .hlt => false
  | .group bs k => hasVarTBlocks d bs || hasVarTFlat d k
  | .stackalloc _ _ ts b k => hasVarTFlat (d + 1) b || hasVarTFlat (d + ts.length) k

/-- Block-list companion of `hasVarTFlat`. -/
def hasVarTBlocks (d : Nat) {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons (ts := ts) b bs => hasVarTFlat (d + ts.length) b || hasVarTBlocks d bs
end

/-- Decrement variable indices `> d` by `1` inside an operand (inverse of `shiftArgAbove d 1`
when `hasVarArg d a = false`). -/
def unshiftArg (d : Nat) {t : Ty} : Arg K t → Arg K t
  | .var i => .var (if i > d then i - 1 else i)
  | .imm v => .imm v

/-- Tuple companion of `unshiftArg`. -/
def unshiftArgs (d : Nat) : {ts : List Ty} → Tup (Arg K) ts → Tup (Arg K) ts
  | [], () => ()
  | _ :: _, (a, as) => (unshiftArg d a, unshiftArgs d as)

mutual
/-- Decrement free variable indices `> d` by `1` inside `tf` (inverse of `shiftTFlat d 1`
when `hasVarTFlat d tf = false`). -/
def unshiftTFlat (d : Nat) {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ (ts := ts) ⟨code, args⟩ k =>
    .let_ ⟨code, unshiftArgs d args⟩ (unshiftTFlat (d + ts.length) k)
  | .roAddr sym k => .roAddr sym (unshiftTFlat (d + 1) k)
  | .fnAddr sym k => .fnAddr sym (unshiftTFlat (d + 1) k)
  | .load t a k => .load t (unshiftArg d a) (unshiftTFlat (d + 1) k)
  | .store v a k => .store (unshiftArg d v) (unshiftArg d a) (unshiftTFlat d k)
  | .call f bs (hint := h) args k =>
    .call f bs (hint := h) (unshiftArgs d args) (unshiftTFlat (d + bs.length) k)
  | .callTable tbl bs idx args k =>
    .callTable tbl bs (unshiftArg d idx) (unshiftArgs d args) (unshiftTFlat (d + bs.length) k)
  | .callInd fn bs args k =>
    .callInd (unshiftArg d fn) bs (unshiftArgs d args) (unshiftTFlat (d + bs.length) k)
  | .jnz c t e => .jnz (unshiftArg d c) (unshiftTFlat d t) (unshiftTFlat d e)
  | .jump j args => .jump j (unshiftArgs d args)
  | .ret vs => .ret (unshiftArgs d vs)
  | .exit f args => .exit f (unshiftArgs d args)
  | .hlt => .hlt
  | .group bs k => .group (unshiftTBlocks d bs) (unshiftTFlat d k)
  | .stackalloc size align ts b k =>
    .stackalloc size align ts (unshiftTFlat (d + 1) b) (unshiftTFlat (d + ts.length) k)

/-- Block-list companion of `unshiftTFlat`. -/
def unshiftTBlocks (d : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs => .cons (unshiftTFlat (d + ts.length) b) (unshiftTBlocks d bs)
end

/-- Swap adjacent de Bruijn variable indices `d` and `d + 1` inside an operand. -/
def swapVarArg (d : Nat) {t : Ty} : Arg K t → Arg K t
  | .var i => .var (if i == d then d + 1 else if i == d + 1 then d else i)
  | .imm v => .imm v

/-- Tuple companion of `swapVarArg`. -/
def swapVarArgs (d : Nat) : {ts : List Ty} → Tup (Arg K) ts → Tup (Arg K) ts
  | [], () => ()
  | _ :: _, (a, as) => (swapVarArg d a, swapVarArgs d as)

mutual
/-- Swap adjacent free de Bruijn variable indices `d` and `d + 1` inside `tf`. -/
def swapVarTFlat (d : Nat) {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ (ts := ts) ⟨code, args⟩ k =>
    .let_ ⟨code, swapVarArgs d args⟩ (swapVarTFlat (d + ts.length) k)
  | .roAddr sym k => .roAddr sym (swapVarTFlat (d + 1) k)
  | .fnAddr sym k => .fnAddr sym (swapVarTFlat (d + 1) k)
  | .load t a k => .load t (swapVarArg d a) (swapVarTFlat (d + 1) k)
  | .store v a k => .store (swapVarArg d v) (swapVarArg d a) (swapVarTFlat d k)
  | .call f bs (hint := h) args k =>
    .call f bs (hint := h) (swapVarArgs d args) (swapVarTFlat (d + bs.length) k)
  | .callTable tbl bs idx args k =>
    .callTable tbl bs (swapVarArg d idx) (swapVarArgs d args) (swapVarTFlat (d + bs.length) k)
  | .callInd fn bs args k =>
    .callInd (swapVarArg d fn) bs (swapVarArgs d args) (swapVarTFlat (d + bs.length) k)
  | .jnz c t e => .jnz (swapVarArg d c) (swapVarTFlat d t) (swapVarTFlat d e)
  | .jump j args => .jump j (swapVarArgs d args)
  | .ret vs => .ret (swapVarArgs d vs)
  | .exit f args => .exit f (swapVarArgs d args)
  | .hlt => .hlt
  | .group bs k => .group (swapVarTBlocks d bs) (swapVarTFlat d k)
  | .stackalloc size align ts b k =>
    .stackalloc size align ts (swapVarTFlat (d + 1) b) (swapVarTFlat (d + ts.length) k)

/-- Block-list companion of `swapVarTFlat`. -/
def swapVarTBlocks (d : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs => .cons (swapVarTFlat (d + ts.length) b) (swapVarTBlocks d bs)
end

/-! ## 2. Opcode Classification & Short-Circuit / Sinking Helpers -/

/-- Pure, deterministic, total opcodes whose `OpCode.wp` is a point evaluation `post r`
(safe to swap past any independent pure `.let_`). -/
def isDetTotalOp {sig ts : List Ty} : OpCode sig ts → Bool
  | .copy _ => true
  | .add t | .sub t | .mul t | .neg t => !t.hasFloat
  | .and _ | .or _ | .xor _ | .not _ => true
  | .shl t | .lshr t | .ashr t | .rotl t | .rotr t => !t.hasFloat
  | .cmp _ t _ _ => !t.hasFloat
  | .select _ | .ofBool _ => true
  | .zext m n | .sext m n => Nat.ble m n
  | .trunc m n => Nat.ble n m
  | _ => false

/-- True iff `code` is a scalar boolean comparison producing `.bool`. -/
def isCmpBool {sig : List Ty} {t : Ty} : OpCode sig [t] → Bool
  | .cmp _ (.bits _) .bool _ => true
  | .cmp _ .bool .bool _ => true
  | _ => false

/-- True iff `code` is `.or .bool` or `.and .bool`. -/
def isBoolOrAnd {sig : List Ty} {t : Ty} : OpCode sig [t] → Bool
  | .or .bool | .and .bool => true
  | _ => false

/-- True iff `code` is a pure `.bits` binary ALU op (used for 2-var cmp-feeding def sinking). -/
def isPureBitsAlu {sig : List Ty} {t : Ty} : OpCode sig [t] → Bool
  | .add (.bits _) | .sub (.bits _) | .and (.bits _) | .or (.bits _) | .xor (.bits _)
  | .shl (.bits _) | .lshr (.bits _) | .ashr (.bits _) => true
  | _ => false

/-- Count `.var` operands in `args`. -/
def countVarArgs : {ts : List Ty} → Tup (Arg K) ts → Nat
  | [], () => 0
  | _ :: _, (.var _, as) => 1 + countVarArgs as
  | _ :: _, (.imm _, as) => countVarArgs as

/-- If `code`/`args` is a 1-var immediate `add`/`sub` on `.bits w`, return its base variable
de Bruijn index `p`. -/
def baseVarOfAddSub? {sig : List Ty} {t : Ty} :
    OpCode sig [t] → Tup (Arg K) sig → Option Nat
  | .add (.bits _), (.var p, .imm _, ()) => some p
  | .add (.bits _), (.imm _, .var p, ()) => some p
  | .sub (.bits _), (.var p, .imm _, ()) => some p
  | _, _ => none

/-- True iff `arm` begins with a short pure chain (≤ `fuel` `.let_`s) ending in a `.jnz` that
consumes variable `d` (either directly or via a `.cmp` feeding that `.jnz`). -/
def isDirectCmpJnz (d : Nat) : Nat → {rs : List Ty} → TFlat rs → Bool
  | 0, _, _ => false
  | _ + 1, _, .jnz c _ _ => hasVarArg d c
  | fuel + 1, _, .let_ (ts := [_]) op k =>
    if hasVarArgs d op.args then
      isCmpBool op.code && isDirectCmpJnz 0 fuel k
    else
      isDirectCmpJnz (d + 1) fuel k
  | _, _, _ => false

/-- True iff `arm` is a single terminator node safe to duplicate directly in a short-circuit branch
without introducing a local `.group` join block. -/
def isSmallArm {rs : List Ty} : TFlat rs → Bool
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | _ => false

/-- Emit short-circuited control flow for `jnz (or a b) T F` (`isOr = true`) or
`jnz (and a b) T F` (`isOr = false`). Orders the earlier-defined variable first (`i > j`) so
the more-recently-defined comparison sinks directly into the second branch, and shares any
non-trivial duplicated arm via a 0-parameter `.group` join block. -/
def mkShortcircuit {rs : List Ty} (isOr : Bool) (a b : Arg K .bool) (T F : TFlat rs) :
    TFlat rs :=
  let (c1, c2) :=
    match a, b with
    | .var i, .var j => if i < j then (b, a) else (a, b)
    | _, _ => (a, b)
  if isOr then
    if isSmallArm T then
      .jnz c1 T (.jnz c2 T F)
    else
      .group (sig := [[]]) (.cons (shiftLabelsTFlat 0 1 T) .nil)
        (.jnz c1 (.jump (ts := []) 0 ())
          (.jnz c2 (.jump (ts := []) 0 ()) (shiftLabelsTFlat 0 1 F)))
  else
    if isSmallArm F then
      .jnz c1 (.jnz c2 T F) F
    else
      .group (sig := [[]]) (.cons (shiftLabelsTFlat 0 1 F) .nil)
        (.jnz c1 (.jnz c2 (shiftLabelsTFlat 0 1 T) (.jump (ts := []) 0 ()))
          (.jump (ts := []) 0 ()))

/-- Predicate selecting pure single-result ops eligible to sink into a single arm of `jnz`. -/
def isSingleArmSinkable {rs : List Ty} {t : Ty} (addSubOnly : Bool)
    (op : Op K [t]) (arm : TFlat rs) : Bool :=
  if addSubOnly then
    (baseVarOfAddSub? op.code op.args).isSome
  else
    isCmpBool op.code ||
    isBoolOrAnd op.code ||
    (isDetTotalOp op.code && countVarArgs op.args ≤ 1) ||
    (isPureBitsAlu op.code && isDirectCmpJnz 0 3 arm)

/-- Predicate selecting pure single-result ops eligible to swap past independent `.let_`s
to reach a downstream `jnz` short-circuit or single-arm sink site. -/
def canSwapPast {t : Ty} (addSubOnly : Bool) (op : Op K [t]) : Bool :=
  if addSubOnly then
    (baseVarOfAddSub? op.code op.args).isSome
  else
    isCmpBool op.code || isBoolOrAnd op.code

/-- Extract `(isOr, a, b)` from `.or .bool` (`true`) or `.and .bool` (`false`). -/
def asBoolOrAnd? : {t : Ty} → Op K [t] → Option (Bool × Arg K .bool × Arg K .bool)
  | .bool, ⟨.or .bool, (a, b, ())⟩ => some (true, a, b)
  | .bool, ⟨.and .bool, (a, b, ())⟩ => some (false, a, b)
  | _, _ => none

/-! ## 3. Core Fuel-Bounded Short-Circuit & Pure-Def Sinking Rewriter -/

/-- Attempt to short-circuit `let w = or/and a b; jnz w T F`, sink a single-result `.let_` past
`.group` / independent `.let_`s / into `jnz` arm(s), or pull a `.cmp` adjacent to its `.jnz`.
Returns `none` if no beneficial rewrite applies. -/
def sinkLet? {rs : List Ty} {t : Ty} (addSubOnly : Bool) :
    Nat → Nat → Bool → Op K [t] → TFlat rs → Option (TFlat rs)
  | 0, _, _, _, _ => none
  | fuel + 1, dupB, moved, op, k =>
    match k with
    | .jnz c T F =>
      if hasVarArg 0 c then
        if !addSubOnly then
          match asBoolOrAnd? op with
          | some (isOr, a, b) =>
            if !hasVarTFlat 0 T && !hasVarTFlat 0 F then
              some (mkShortcircuit isOr a b (unshiftTFlat 0 T) (unshiftTFlat 0 F))
            else none
          | none =>
            if moved && isCmpBool op.code then some (.let_ op (.jnz c T F))
            else none
        else none
      else
        let inT := hasVarTFlat 0 T
        let inF := hasVarTFlat 0 F
        let c' := unshiftArg 0 c
        if !inT && !inF then
          if isDetTotalOp op.code then
            some (.jnz c' (unshiftTFlat 0 T) (unshiftTFlat 0 F))
          else none
        else if inT && !inF then
          if isSingleArmSinkable addSubOnly op T then
            let T' := (sinkLet? addSubOnly fuel dupB false op T).getD (.let_ op T)
            some (.jnz c' T' (unshiftTFlat 0 F))
          else none
        else if !inT && inF then
          if isSingleArmSinkable addSubOnly op F then
            let F' := (sinkLet? addSubOnly fuel dupB false op F).getD (.let_ op F)
            some (.jnz c' (unshiftTFlat 0 T) F')
          else none
        else if dupB > 0 then
          match baseVarOfAddSub? op.code op.args with
          | some p =>
            let pInT := hasVarTFlat (p + 1) T
            let pInF := hasVarTFlat (p + 1) F
            if pInT != pInF then
              let T' := (sinkLet? addSubOnly fuel (dupB - 1) false op T).getD (.let_ op T)
              let F' := (sinkLet? addSubOnly fuel (dupB - 1) false op F).getD (.let_ op F)
              some (.jnz c' T' F')
            else none
          | none => none
        else none
    | .group bs k_in =>
      if !hasVarTBlocks 0 bs then
        match sinkLet? addSubOnly fuel dupB moved op k_in with
        | some k_in' => some (.group (unshiftTBlocks 0 bs) k_in')
        | none =>
          if !addSubOnly && isCmpBool op.code then
            match k_in with
            | .jnz c' _ _ =>
              if hasVarArg 0 c' then some (.group (unshiftTBlocks 0 bs) (.let_ op k_in))
              else none
            | _ => none
          else none
      else none
    | .let_ (ts := [t2]) op2 k_in =>
      if isDetTotalOp op2.code && !hasVarArgs 0 op2.args && canSwapPast addSubOnly op then
        let op2' : Op K [t2] := ⟨op2.code, unshiftArgs 0 op2.args⟩
        let op1' : Op K [t] := ⟨op.code, shiftTupAbove 0 1 op.args⟩
        match sinkLet? addSubOnly fuel dupB true op1' (swapVarTFlat 0 k_in) with
        | some k_in' => some (.let_ op2' k_in')
        | none => none
      else none
    | _ => none

mutual
/-- Bottom-up `TFlat` pass applying `sinkLet?` at every single-result `.let_`. -/
def scWalkTFlat (addSubOnly : Bool) (dupB : Nat) {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ (ts := [_]) op k =>
    let k' := scWalkTFlat addSubOnly dupB k
    (sinkLet? addSubOnly 8 dupB false op k').getD (.let_ op k')
  | .let_ op k => .let_ op (scWalkTFlat addSubOnly dupB k)
  | .roAddr sym k => .roAddr sym (scWalkTFlat addSubOnly dupB k)
  | .fnAddr sym k => .fnAddr sym (scWalkTFlat addSubOnly dupB k)
  | .load t a k => .load t a (scWalkTFlat addSubOnly dupB k)
  | .store v a k => .store v a (scWalkTFlat addSubOnly dupB k)
  | .call f bs (hint := h) args k =>
    .call f bs (hint := h) args (scWalkTFlat addSubOnly dupB k)
  | .callTable tbl bs idx args k =>
    .callTable tbl bs idx args (scWalkTFlat addSubOnly dupB k)
  | .callInd fn bs args k =>
    .callInd fn bs args (scWalkTFlat addSubOnly dupB k)
  | .jnz c t e => .jnz c (scWalkTFlat addSubOnly dupB t) (scWalkTFlat addSubOnly dupB e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bs k =>
    .group (scWalkTBlocks addSubOnly dupB bs) (scWalkTFlat addSubOnly dupB k)
  | .stackalloc size align ts b k =>
    .stackalloc size align ts (scWalkTFlat addSubOnly dupB b) (scWalkTFlat addSubOnly dupB k)

/-- Block-list companion of `scWalkTFlat`. -/
def scWalkTBlocks (addSubOnly : Bool) (dupB : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (scWalkTFlat addSubOnly dupB b) (scWalkTBlocks addSubOnly dupB bs)
end

/-- Native `TFlat` boolean short-circuiting and pure def-sinking pass:
1. Pre-pass (`addSubOnly = true, dupB = 1`) sinks base-interfering `add`/`sub` immediate bumps
   (e.g. `%p1 = add %p, 1` before `jnz %ws`) so both short-circuit branches share a single
   in-place update block without copy trampolines.
2. Main pass (`addSubOnly = false, dupB = 0`) short-circuits `jnz (or/and c1 c2) T F` and sinks
   pure single-arm defs (comparisons, offset `sub`, etc.) directly adjacent to their `jnz`s. -/
def boolShortcircuitFlat {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  scWalkTFlat false 0 (scWalkTFlat true 1 tf)

end OptFlatBranch

/-- PHOAS wrapper for `OptFlatBranch.boolShortcircuitFlat`. -/
def Func.boolShortcircuit {as rs : List Ty} (f : Func as rs) : Func as rs :=
  denoteFunc (as := as) (OptFlatBranch.boolShortcircuitFlat (reifyFunc f))

end LeanQbe.T
