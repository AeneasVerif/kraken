/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.Logic.Arith

/-!
# Shared Representation & Predicate Definitions for `BigNum` (`Runtime.Spec.BigNum.Base`)

Canonical `MPZ`/`Nat`/`Int` representation predicates (`mpzNatCanon`, `natRep`, `mpzIntCanon`,
`intRep`), `DecNatRel`, `BigNumRtWf`, `bigNumRtInv`, and top-level precondition/postcondition
helpers shared across the `34` per-function `Runtime.Spec.BigNum.<c_fn>` leaves.

Zero `: Spec` definitions, zero `LcnfC0BigNum` source imports, zero legacy `LcnfC0*Proof/Spec`
imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec

export LeanQbe.T.LeanLCNF.Runtime.Ref (
  mpzMaxLimbs limbLenNat trimLenLoop cmpLimbsFixed cmpLimbs cmpResult64 natArithRes intMulDivRes)

/-- Boxed canonical MPZ `Nat` invariant (`other = 0`, trimmed limbs, `val ≥ 2^63`). -/
@[expose] def mpzNatCanon (obj : LcnfObj) (n : Nat) : Prop :=
  obj.Wf ∧
  obj.tag = mpzTag ∧
  obj.other = 0 ∧
  obj.arrSize = obj.limbs.length ∧
  1 ≤ obj.limbs.length ∧
  obj.limbs.length ≤ mpzMaxLimbs ∧
  obj.limbs.getLast! ≠ 0#64 ∧
  limbsVal obj.limbs = n ∧
  2 ^ 63 ≤ n

/-- Representation predicate for Lean runtime `Nat` values (`(2*n + 1)` scalar or boxed MPZ). -/
@[expose] def natRep (w : BitVec 64) (n : Nat) (objs : List LcnfObj) : Prop :=
  if n < 2 ^ 63 then w = BitVec.ofNat 64 (2 * n + 1)
  else (w &&& 1#64) = 0#64 ∧ ∃ obj ∈ objs, obj.addr = w ∧ mpzNatCanon obj n

/-- Boxed canonical MPZ `Int` invariant (`other ∈ {0, 1}`, trimmed limbs, `|z| ∉ [-2^62, 2^62)`). -/
@[expose] def mpzIntCanon (obj : LcnfObj) (z : Int) : Prop :=
  obj.Wf ∧
  obj.tag = mpzTag ∧
  (obj.other = 0 ∨ obj.other = 1) ∧
  obj.arrSize = obj.limbs.length ∧
  1 ≤ obj.limbs.length ∧
  obj.limbs.length ≤ mpzMaxLimbs ∧
  obj.limbs.getLast! ≠ 0#64 ∧
  limbsVal obj.limbs = z.natAbs ∧
  (obj.other = 1 ↔ z < 0) ∧
  (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z)

/-- Representation predicate for Lean runtime `Int` values (`[-2^62, 2^62)` scalar or boxed MPZ). -/
@[expose] def intRep (w : BitVec 64) (z : Int) (objs : List LcnfObj) : Prop :=
  if -(2 ^ 62 : Int) ≤ z ∧ z < (2 ^ 62 : Int) then w = BitVec.ofInt 64 (2 * z + 1)
  else (w &&& 1#64) = 0#64 ∧ ∃ obj ∈ objs, obj.addr = w ∧ mpzIntCanon obj z

/-- Outcome of `bn_dec_nat(rt, a)` across scalar, persistent, shared, and exclusive (`rc = 1`)
cases. -/
@[expose] def DecNatRel (a : BitVec 64) (st st' : RtC0State) (objs objs' : List LcnfObj) : Prop :=
  ((a &&& 1#64) ≠ 0#64 ∧ st' = st ∧ objs' = objs) ∨
  ((a &&& 1#64) = 0#64 ∧ ∃ obj ∈ objs, obj.addr = a ∧ obj.rc = 0#32 ∧ st' = st ∧ objs' = objs) ∨
  ((a &&& 1#64) = 0#64 ∧ ∃ (i : Nat) (hi : i < objs.length),
    objs[i].addr = a ∧ 1 < objs[i].rc.toInt ∧ st' = st ∧
    objs' = objs.set i (objs[i].withRc (objs[i].rc - 1#32))) ∨
  ((a &&& 1#64) = 0#64 ∧ st'.PreservesMeta st ∧ st'.rem = st.rem ∧ DecColdRel a objs objs')

/-- Well-formedness of the extended `LcnfC0BigNumRt` slab (`sizeof = 33688`) and non-overflowing
scratch region. -/
@[expose] def BigNumRtWf (rt : BitVec 64) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) : Prop :=
  st.Bounded48 ∧
  rt.toNat + 33688 < 2 ^ 64 ∧
  scr ≠ 0#64 ∧
  scr.toNat % 8 = 0 ∧
  scrLimbs.length < 2 ^ 64 ∧
  scr.toNat + 8 * scrLimbs.length < 2 ^ 64

/-- Separation-logic invariant for `LcnfC0BigNumRt`: R0 slab + trailing `scratch` / `scratch_cap` +
scratch limb array. -/
@[expose] def bigNumRtInv (rt : BitVec 64) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) : Mem 64 → Prop :=
  rtC0Inv rt st ⋆
  cell64 (rt + 33672#64) scr ⋆
  cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
  array64 scr scrLimbs

/-- Allocation capacity predicate covering both small-freelist/large-freelist and bump arena. -/
@[expose] def canAllocBytes (st : RtC0State) (bytes : Nat) : Prop :=
  st.hasFree bytes ∨ bytes ≤ st.rem

@[expose] def natPowOk (aVal bVal scrCap : Nat) (st : RtC0State) : Prop :=
  bVal = 0 ∨ aVal = 0 ∨ aVal = 1 ∨
  (bVal < 2 ^ 63 ∧
   let tn := limbLenNat (aVal ^ bVal)
   tn ≤ mpzMaxLimbs ∧ 4 * (tn + 1) ≤ scrCap ∧
   (2 ^ 63 ≤ aVal ^ bVal → canAllocBytes st (16 + 8 * tn)))

@[expose] def natGcdOk (aVal bVal scrCap : Nat) (st : RtC0State) : Prop :=
  let na := limbLenNat aVal
  let nb := limbLenNat bVal
  let maxn := max na nb
  let g := Nat.gcd aVal bVal
  let tg := limbLenNat g
  (aVal = 0 ∧ bVal = 0) ∨
  (aVal = 0 ∧ bVal ≠ 0 ∧ nb ≤ scrCap ∧ (2 ^ 63 ≤ bVal → canAllocBytes st (16 + 8 * nb))) ∨
  (aVal ≠ 0 ∧ bVal = 0 ∧ na ≤ scrCap ∧ (2 ^ 63 ≤ aVal → canAllocBytes st (16 + 8 * na))) ∨
  (aVal ≠ 0 ∧ bVal ≠ 0 ∧ 4 * maxn ≤ scrCap ∧ (2 ^ 63 ≤ g → canAllocBytes st (16 + 8 * tg)))

@[expose] def natArithOk (op aVal bVal scrCap : Nat) (st : RtC0State) : Prop :=
  let na := limbLenNat aVal
  let nb := limbLenNat bVal
  if op = 17 then
    aVal < 2 ^ 63 ∨
    (2 * na ≤ scrCap ∧ (2 ^ 63 ≤ aVal - 1 → canAllocBytes st (16 + 8 * limbLenNat (aVal - 1))))
  else if op ∈ [1, 2, 3, 4, 5] then
    let res := natArithRes op aVal bVal
    2 * (na + nb) + 2 ≤ scrCap ∧
    limbLenNat res ≤ mpzMaxLimbs ∧
    (2 ^ 63 ≤ res → canAllocBytes st (16 + 8 * limbLenNat res))
  else if op ∈ [6, 7, 8] then
    2 * (na + nb) + 2 ≤ scrCap
  else False

@[expose] def natBitsOk (op : Nat) (aVal : Nat) (bRaw : BitVec 64) (objs : List LcnfObj)
    (scrCap : Nat) (st : RtC0State) : Prop :=
  let na := limbLenNat aVal
  if op = 13 then True
  else if op = 14 then
    2 ^ 63 ≤ aVal → canAllocBytes st 24
  else if op = 19 then True
  else ∃ bVal : Nat, natRep bRaw bVal objs ∧
    if op = 9 then
      let res := aVal >>> bVal
      (aVal < 2 ^ 63 ∨ 2 ^ 63 ≤ bVal ∨ na ≤ bVal / 64) ∨
      (2 * na - bVal / 64 ≤ scrCap ∧ (2 ^ 63 ≤ res → canAllocBytes st (16 + 8 * limbLenNat res)))
    else if op = 15 then
      aVal = 0 ∨
      (bVal < 2 ^ 63 ∧
       na + bVal / 64 + 1 ≤ mpzMaxLimbs ∧
       2 * na + bVal / 64 + 1 ≤ scrCap ∧
       (2 ^ 63 ≤ aVal <<< bVal → canAllocBytes st (16 + 8 * limbLenNat (aVal <<< bVal))))
    else if op ∈ [10, 11, 12] then
      let nb := limbLenNat bVal
      let res := if op = 10 then Nat.land aVal bVal else if op = 11 then Nat.lor aVal bVal
        else Nat.xor aVal bVal
      na + nb + max na nb + 1 ≤ scrCap ∧
      (2 ^ 63 ≤ res → canAllocBytes st (16 + 8 * limbLenNat res))
    else False

@[expose] def natArithPost (op aVal bVal : Nat) (res : BitVec 64) (objs objs' : List LcnfObj) :
    Prop :=
  if op = 6 then res = (if aVal = bVal then 1#64 else 0#64) ∧ objs' = objs
  else if op = 7 then res = (if aVal < bVal then 1#64 else 0#64) ∧ objs' = objs
  else if op = 8 then res = (if aVal ≤ bVal then 1#64 else 0#64) ∧ objs' = objs
  else natRep res (natArithRes op aVal bVal) objs' ∧ (∀ o ∈ objs, o ∈ objs')

@[expose] def natBitsPost (op : Nat) (aVal : Nat) (bRaw : BitVec 64) (res : BitVec 64)
    (objs objs' : List LcnfObj) : Prop :=
  if op = 13 then
    objs' = objs ∧
    res =
      (if bRaw.toNat = 0 then 0#64
       else if 64 ≤ bRaw.toNat then BitVec.ofNat 64 aVal
       else BitVec.ofNat 64 (aVal % 2 ^ bRaw.toNat))
  else if op = 14 then
    natRep res aVal objs' ∧ (∀ o ∈ objs, o ∈ objs')
  else if op = 19 then
    natRep res aVal.log2 objs' ∧ objs' = objs
  else ∃ bVal : Nat, natRep bRaw bVal objs ∧ (∀ o ∈ objs, o ∈ objs') ∧
    if op = 9 then natRep res (aVal >>> bVal) objs'
    else if op = 15 then natRep res (aVal <<< bVal) objs'
    else if op = 10 then natRep res (Nat.land aVal bVal) objs'
    else if op = 11 then natRep res (Nat.lor aVal bVal) objs'
    else if op = 12 then natRep res (Nat.xor aVal bVal) objs'
    else False

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
