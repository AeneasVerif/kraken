/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.NatAllocCompat
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `BigNum` (`Runtime.Spec.BigNum`)

Re-exports all `34` per-function R1 `BigNum` contracts and defines `specs` (`noExit = false`),
`specs_nodup`, `specs_xfree`, `mem_*`, name-keyed `has_*` over `Γ.Sat specs` (via
`Env.Sat.has_of_noExit_false`), plus the `2` R0 extern rows (`externSpecs`, `allSpecs`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

/-! ### `Base` -/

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

/-! ### `rt_scratch` -/

@[expose] def rtScratchSpec : Spec [i64] [i64] := fun (rt, ()) m Q _ =>
  ∃ (scr : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (rt + 33672#64) scr ⋆ R) m ∧ Q (scr, ()) m

theorem rtScratchSpec_xfree : Spec.XFree rtScratchSpec := by xfree

/-! ### `rt_scratch_cap` -/

@[expose] def rtScratchCapSpec : Spec [i64] [i64] := fun (rt, ()) m Q _ =>
  ∃ (cap : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (rt + 33680#64) cap ⋆ R) m ∧ Q (cap, ()) m

theorem rtScratchCapSpec_xfree : Spec.XFree rtScratchCapSpec := by xfree

/-! ### `lcnf_nat_alloc` -/

@[expose] def lcnfNatAllocFullSpec : Spec [i64, i64] [i64] := fun (rt, nlimbs, ()) m Q _ =>
  let n' := max 1 nlimbs.toNat
  let bytes := 16 + 8 * n'
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    nlimbs.toNat ≤ mpzMaxLimbs ∧ st.Bounded48 ∧
    (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ R) m ∧
    ∀ p st' m',
      let obj : LcnfObj :=
        { addr := p
          rc := 1#32
          csSz := if bytes < 65536 then bytes else 0
          other := 0
          tag := mpzTag
          cap := n'
          arrSize := n'
          limbs := List.replicate n' 0#64 }
      obj.Wf → (p &&& 1#64) = 0#64 →
      st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem → st'.Bounded48 →
      (rtC0Inv rt st' ⋆ lcnfObjMem obj ⋆ R) m' → Q (p, ()) m'

theorem lcnfNatAllocFullSpec_xfree : Spec.XFree lcnfNatAllocFullSpec := by xfree

theorem lcnfNatAllocSpec_to_full {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfNatAllocSpec xs m Q X) :
    lcnfNatAllocFullSpec xs m Q X := by
  rcases xs with ⟨rt, nlimbs, ⟨⟩⟩
  rcases h with ⟨st, R, h1, h2, h3, hm, hk⟩
  exact ⟨st, R, h1, h2, h3, hm, fun p st' m' hwf hp8 hpm hle _ hb48 hm' =>
    hk p st' m' hwf hp8 hpm hle hb48 hm'⟩

theorem lcnfNatAllocSpec_le_full : lcnfNatAllocSpec.Le lcnfNatAllocFullSpec :=
  fun _ _ _ _ h => lcnfNatAllocSpec_to_full h

/-! ### `bn_dec_nat` -/

@[expose] def bnDecNatSpec : Spec [i64, i64] [] := fun (rt, a, ()) m Q _ =>
  if (a &&& 1#64) ≠ 0#64 then
    Q () m
  else
    ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
      objs.length ≤ st.workCap ∧
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
      (∃ obj ∈ objs, obj.addr = a) ∧
      (∀ obj ∈ objs, obj.Wf) ∧ lcnfHeapClosed objs ∧
      (∀ obj ∈ objs, obj.addr = a → obj.rc = 1#32 → RcSound a objs) ∧
      ∀ st' objs' m',
        DecNatRel a st st' objs objs' →
        (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q () m'

theorem bnDecNatSpec_xfree : Spec.XFree bnDecNatSpec := by xfree

/-! ### `bn_require_scratch` -/

@[expose] def bnRequireScratchSpec : Spec [i64, i64] [i64] := fun (rt, need, ()) m Q _ =>
  ∃ (scr cap : BitVec 64) (R : Mem 64 → Prop),
    scr ≠ 0#64 ∧ need.toNat ≤ cap.toNat ∧
    (cell64 (rt + 33672#64) scr ⋆ cell64 (rt + 33680#64) cap ⋆ R) m ∧
    Q (scr, ()) m

theorem bnRequireScratchSpec_xfree : Spec.XFree bnRequireScratchSpec := by xfree

/-! ### `bn_trim` -/

@[expose] def bnTrimSpec : Spec [i64, i64] [i64] := fun (buf, n, ()) m Q _ =>
  ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
    n.toNat ≤ xs.length ∧ (array64 buf xs ⋆ R) m ∧
    Q (BitVec.ofNat 64 (trimLenLoop xs n.toNat), ()) m

theorem bnTrimSpec_xfree : Spec.XFree bnTrimSpec := by xfree

/-! ### `bn_copy` -/

@[expose] def bnCopySpec : Spec [i64, i64, i64] [] := fun (dst, src, n, ()) m Q _ =>
  ∃ (dstXs srcXs : List (BitVec 64)) (R : Mem 64 → Prop),
    n.toNat ≤ dstXs.length ∧ n.toNat ≤ srcXs.length ∧
    (array64 dst dstXs ⋆ array64 src srcXs ⋆ R) m ∧
    ∀ m',
      (array64 dst (srcXs.take n.toNat ++ dstXs.drop n.toNat) ⋆ array64 src srcXs ⋆ R) m' →
      Q () m'

theorem bnCopySpec_xfree : Spec.XFree bnCopySpec := by xfree

/-! ### `bn_zero` -/

@[expose] def bnZeroSpec : Spec [i64, i64] [] := fun (dst, n, ()) m Q _ =>
  ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
    n.toNat ≤ xs.length ∧ (array64 dst xs ⋆ R) m ∧
    ∀ m', (array64 dst (List.replicate n.toNat 0#64 ++ xs.drop n.toNat) ⋆ R) m' → Q () m'

theorem bnZeroSpec_xfree : Spec.XFree bnZeroSpec := by xfree

/-! ### `bn_nat_from_limbs` -/

@[expose] def bnNatFromLimbsSpec : Spec [i64, i64, i64] [i64] := fun (rt, buf, n, ()) m Q _ =>
  ∃ (st : RtC0State) (bufXs : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop),
    let val := limbsVal (bufXs.take n.toNat)
    let tn := trimLenLoop bufXs n.toNat
    n.toNat ≤ bufXs.length ∧ n.toNat ≤ mpzMaxLimbs ∧ st.Bounded48 ∧
    (2 ^ 63 ≤ val → st.hasFree (16 + 8 * tn) ∨ 16 + 8 * tn ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ p st' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      natRep p val objs' →
      (val < 2 ^ 63 → objs' = objs) →
      (2 ^ 63 ≤ val → ∃ newObj : LcnfObj, newObj.addr = p ∧ mpzNatCanon newObj val ∧
        objs' = newObj :: objs) →
      (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (p, ()) m'

theorem bnNatFromLimbsSpec_xfree : Spec.XFree bnNatFromLimbsSpec := by xfree

/-! ### `bn_int_from_limbs` -/

@[expose] def bnIntFromLimbsSpec : Spec [i64, i64, i64, i64] [i64] :=
    fun (rt, neg, buf, n, ()) m Q _ =>
  ∃ (st : RtC0State) (bufXs : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop),
    let mag := limbsVal (bufXs.take n.toNat)
    let tn := trimLenLoop bufXs n.toNat
    let val : Int := if tn = 0 then 0 else if neg = 0#64 then (mag : Int) else -(mag : Int)
    n.toNat ≤ bufXs.length ∧ n.toNat ≤ mpzMaxLimbs ∧ st.Bounded48 ∧
    ((val < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ val) →
      st.hasFree (16 + 8 * tn) ∨ 16 + 8 * tn ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ p st' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep p val objs' →
      ((-(2 ^ 62 : Int) ≤ val ∧ val < (2 ^ 62 : Int)) → objs' = objs) →
      ((val < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ val) →
        ∃ newObj : LcnfObj, newObj.addr = p ∧ mpzIntCanon newObj val ∧
          objs' = newObj :: objs) →
      (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (p, ()) m'

theorem bnIntFromLimbsSpec_xfree : Spec.XFree bnIntFromLimbsSpec := by xfree

/-! ### `bn_nat_len` -/

@[expose] def bnNatLenSpec : Spec [i64] [i64] := fun (a, ()) m Q _ =>
  ∃ (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
    natRep a val objs ∧ (lcnfHeap objs ⋆ R) m ∧
    Q (BitVec.ofNat 64 (limbLenNat val), ()) m

theorem bnNatLenSpec_xfree : Spec.XFree bnNatLenSpec := by xfree

/-! ### `bn_int_len` -/

@[expose] def bnIntLenSpec : Spec [i64] [i64] := fun (a, ()) m Q _ =>
  ∃ (val : Int) (objs : List LcnfObj) (R : Mem 64 → Prop),
    intRep a val objs ∧ (lcnfHeap objs ⋆ R) m ∧
    Q (BitVec.ofNat 64 (limbLenNat val.natAbs), ()) m

theorem bnIntLenSpec_xfree : Spec.XFree bnIntLenSpec := by xfree

/-! ### `bn_load_nat` -/

@[expose] def bnLoadNatSpec : Spec [i64, i64] [i64] := fun (a, dst, ()) m Q _ =>
  ∃ (val : Nat) (objs : List LcnfObj) (dstXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let len := limbLenNat val
    natRep a val objs ∧ len ≤ dstXs.length ∧
    (lcnfHeap objs ⋆ array64 dst dstXs ⋆ R) m ∧
    ∀ dstXs' m',
      dstXs'.length = dstXs.length →
      limbsVal (dstXs'.take len) = val →
      dstXs'.drop len = dstXs.drop len →
      (lcnfHeap objs ⋆ array64 dst dstXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 len, ()) m'

theorem bnLoadNatSpec_xfree : Spec.XFree bnLoadNatSpec := by xfree

/-! ### `bn_load_int` -/

@[expose] def bnLoadIntSpec : Spec [i64, i64] [i64] := fun (a, dst, ()) m Q _ =>
  ∃ (val : Int) (objs : List LcnfObj) (dstXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let len := limbLenNat val.natAbs
    let negBit : BitVec 64 := if val < 0 then 1#64 else 0#64
    let info := (BitVec.ofNat 64 len <<< 1) ||| negBit
    intRep a val objs ∧ len ≤ dstXs.length ∧
    (lcnfHeap objs ⋆ array64 dst dstXs ⋆ R) m ∧
    ∀ dstXs' m',
      dstXs'.length = dstXs.length →
      limbsVal (dstXs'.take len) = val.natAbs →
      dstXs'.drop len = dstXs.drop len →
      (lcnfHeap objs ⋆ array64 dst dstXs' ⋆ R) m' →
      Q (info, ()) m'

theorem bnLoadIntSpec_xfree : Spec.XFree bnLoadIntSpec := by xfree

/-! ### `bn_cmp_fixed` -/

@[expose] def bnCmpFixedSpec : Spec [i64, i64, i64] [i64] := fun (a, b, n, ()) m Q _ =>
  ∃ (aXs bXs : List (BitVec 64)) (R : Mem 64 → Prop),
    n.toNat ≤ aXs.length ∧ n.toNat ≤ bXs.length ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ R) m ∧
    Q (cmpResult64 (limbsVal (aXs.take n.toNat)) (limbsVal (bXs.take n.toNat)), ()) m

theorem bnCmpFixedSpec_xfree : Spec.XFree bnCmpFixedSpec := by xfree

/-! ### `bn_cmp` -/

@[expose] def bnCmpSpec : Spec [i64, i64, i64, i64] [i64] := fun (a, na, b, nb, ()) m Q _ =>
  ∃ (aXs bXs : List (BitVec 64)) (R : Mem 64 → Prop),
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ R) m ∧
    Q (cmpResult64 (limbsVal (aXs.take na.toNat)) (limbsVal (bXs.take nb.toNat)), ()) m

theorem bnCmpSpec_xfree : Spec.XFree bnCmpSpec := by xfree

/-! ### `bn_add` -/

@[expose] def bnAddSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, b, nb, out, ()) m Q _ =>
  ∃ (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let sum := limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat)
    let tn := limbLenNat sum
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧
    max na.toNat nb.toNat + 1 ≤ outXs.length ∧ max na.toNat nb.toNat + 1 < 2 ^ 64 ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = sum →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnAddSpec_xfree : Spec.XFree bnAddSpec := by xfree

/-! ### `bn_add_one` -/

@[expose] def bnAddOneSpec : Spec [i64, i64, i64] [i64] := fun (a, na, out, ()) m Q _ =>
  ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let sum := limbsVal (aXs.take na.toNat) + 1
    let tn := limbLenNat sum
    na.toNat ≤ aXs.length ∧ na.toNat + 1 ≤ outXs.length ∧ na.toNat + 1 < 2 ^ 64 ∧
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = sum →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnAddOneSpec_xfree : Spec.XFree bnAddOneSpec := by xfree

/-! ### `bn_sub` -/

@[expose] def bnSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, b, nb, out, ()) m Q _ =>
  ∃ (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let aVal := limbsVal (aXs.take na.toNat)
    let bVal := limbsVal (bXs.take nb.toNat)
    let diff := aVal - bVal
    let tn := limbLenNat diff
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧ na.toNat ≤ outXs.length ∧
    bVal ≤ aVal ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = diff →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnSubSpec_xfree : Spec.XFree bnSubSpec := by xfree

/-! ### `bn_sub_one` -/

@[expose] def bnSubOneSpec : Spec [i64, i64, i64] [i64] := fun (a, na, out, ()) m Q _ =>
  ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let aVal := limbsVal (aXs.take na.toNat)
    let diff := aVal - 1
    let tn := limbLenNat diff
    na.toNat ≤ aXs.length ∧ na.toNat ≤ outXs.length ∧ (na.toNat = 0 ∨ 1 ≤ aVal) ∧
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = diff →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnSubOneSpec_xfree : Spec.XFree bnSubOneSpec := by xfree

/-! ### `bn_mul` -/

@[expose] def bnMulSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, b, nb, out, ()) m Q _ =>
  ∃ (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let prod := limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat)
    let tn := limbLenNat prod
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧
    na.toNat + nb.toNat ≤ outXs.length ∧ na.toNat + nb.toNat < 2 ^ 64 ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = prod →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnMulSpec_xfree : Spec.XFree bnMulSpec := by xfree

/-! ### `bn_bitwise` -/

@[expose] def bnBitwiseSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
    fun (op, a, na, b, nb, out, ()) m Q _ =>
  ∃ (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let aVal := limbsVal (aXs.take na.toNat)
    let bVal := limbsVal (bXs.take nb.toNat)
    let res :=
      if op = 0#64 then Nat.land aVal bVal
      else if op = 1#64 then Nat.lor aVal bVal
      else Nat.xor aVal bVal
    let tn := limbLenNat res
    let needOut := if op = 0#64 then min na.toNat nb.toNat else max na.toNat nb.toNat
    (op = 0#64 ∨ op = 1#64 ∨ op = 2#64) ∧
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧ needOut ≤ outXs.length ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = res →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnBitwiseSpec_xfree : Spec.XFree bnBitwiseSpec := by xfree

/-! ### `bn_shl` -/

@[expose] def bnShlSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, ws, bs, out, ()) m Q _ =>
  ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let res := limbsVal (aXs.take na.toNat) <<< (64 * ws.toNat + bs.toNat)
    let tn := limbLenNat res
    na.toNat ≤ aXs.length ∧ bs.toNat < 64 ∧
    (na.toNat = 0 ∨ ws.toNat + na.toNat + 1 ≤ outXs.length) ∧
    ws.toNat + na.toNat + 1 < 2 ^ 64 ∧
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = res →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnShlSpec_xfree : Spec.XFree bnShlSpec := by xfree

/-! ### `bn_shr` -/

@[expose] def bnShrSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, ws, bs, out, ()) m Q _ =>
  ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let res := limbsVal (aXs.take na.toNat) >>> (64 * ws.toNat + bs.toNat)
    let tn := limbLenNat res
    na.toNat ≤ aXs.length ∧ bs.toNat < 64 ∧
    (na.toNat ≤ ws.toNat ∨ na.toNat - ws.toNat ≤ outXs.length) ∧
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = res →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnShrSpec_xfree : Spec.XFree bnShrSpec := by xfree

/-! ### `bn_divmod` -/

@[expose] def bnDivModSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
    fun (a, na, b, nb, q, r, ()) m Q _ =>
  ∃ (aXs bXs qXs rXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let aVal := limbsVal (aXs.take na.toNat)
    let bVal := limbsVal (bXs.take nb.toNat)
    0 < na.toNat ∧ 0 < nb.toNat ∧
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧
    na.toNat ≤ qXs.length ∧ nb.toNat ≤ rXs.length ∧
    bXs[nb.toNat - 1]! ≠ 0#64 ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m ∧
    ∀ qXs' rXs' m',
      qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) = aVal / bVal →
      limbsVal (rXs'.take nb.toNat) = aVal % bVal →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' →
      Q () m'

theorem bnDivModSpec_xfree : Spec.XFree bnDivModSpec := by xfree

/-! ### `bn_nat_pow` -/

@[expose] def bnNatPowSpec : Spec [i64, i64, i64] [i64] := fun (rt, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (aVal bVal : Nat) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    natRep a aVal objs ∧ natRep b bVal objs ∧
    natPowOk aVal bVal scrLimbs.length st ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natRep res (aVal ^ bVal) objs' →
      (∀ o ∈ objs, o.addr = a ∨ o.addr = b → o ∈ objs') →
      (∀ o ∈ objs, o.addr ≠ res → o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (res, ()) m'

theorem bnNatPowSpec_xfree : Spec.XFree bnNatPowSpec := by xfree

/-! ### `bn_nat_gcd` -/

@[expose] def bnNatGcdSpec : Spec [i64, i64, i64] [i64] := fun (rt, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (aVal bVal : Nat) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    natRep a aVal objs ∧ natRep b bVal objs ∧
    natGcdOk aVal bVal scrLimbs.length st ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natRep res (Nat.gcd aVal bVal) objs' →
      (∀ o ∈ objs, o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (res, ()) m'

theorem bnNatGcdSpec_xfree : Spec.XFree bnNatGcdSpec := by xfree

/-! ### `lcnf_nat_arith` -/

@[expose] def lcnfNatArithSpec : Spec [i64, i64, i64, i64] [i64] := fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (aVal bVal : Nat) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    natRep a aVal objs ∧
    (op.toNat = 17 ∨ natRep b bVal objs) ∧
    natArithOk op.toNat aVal bVal scrLimbs.length st ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost op.toNat aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (res, ()) m'

theorem lcnfNatArithSpec_xfree : Spec.XFree lcnfNatArithSpec := by xfree

/-! ### `lcnf_nat_bits` -/

@[expose] def lcnfNatBitsSpec : Spec [i64, i64, i64, i64] [i64] := fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (aVal : Nat) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    (if op.toNat = 14 then aVal = a.toNat else natRep a aVal objs) ∧
    natBitsOk op.toNat aVal b objs scrLimbs.length st ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natBitsPost op.toNat aVal b res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (res, ()) m'

theorem lcnfNatBitsSpec_xfree : Spec.XFree lcnfNatBitsSpec := by xfree

/-! ### `lcnf_nat_slow` -/

@[expose] def lcnfNatSlowSpec : Spec [i64, i64, i64, i64] [i64] := fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    (if op.toNat ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17] then
      ∃ aVal bVal, natRep a aVal objs ∧ (op.toNat = 17 ∨ natRep b bVal objs) ∧
        natArithOk op.toNat aVal bVal scrLimbs.length st ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natArithPost op.toNat aVal bVal res objs objs' →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat ∈ [9, 10, 11, 12, 13, 14, 15, 19] then
      ∃ aVal, (if op.toNat = 14 then aVal = a.toNat else natRep a aVal objs) ∧
        natBitsOk op.toNat aVal b objs scrLimbs.length st ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natBitsPost op.toNat aVal b res objs objs' →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 16 then
      ∃ aVal bVal, natRep a aVal objs ∧ natRep b bVal objs ∧
        natPowOk aVal bVal scrLimbs.length st ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natRep res (aVal ^ bVal) objs' →
          (∀ o ∈ objs, o.addr ≠ res → o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 18 then
      ∃ aVal bVal, natRep a aVal objs ∧ natRep b bVal objs ∧
        natGcdOk aVal bVal scrLimbs.length st ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natRep res (Nat.gcd aVal bVal) objs' →
          (∀ o ∈ objs, o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else False)

theorem lcnfNatSlowSpec_xfree : Spec.XFree lcnfNatSlowSpec := by xfree

/-! ### `lcnf_int_conv` -/

@[expose] def lcnfIntConvSpec : Spec [i64, i64, i64] [i64] := fun (rt, op, a, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    (if op.toNat = 1 then
      ∃ aVal : Nat, natRep a aVal objs ∧
        ((2 ^ 62 ≤ aVal ∧ aVal < 2 ^ 63) → canAllocBytes st 24) ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          intRep res (aVal : Int) objs' →
          (∀ o ∈ objs, o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 13 then
      let z : Int := a.toInt
      ((z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st 24) ∧
      ∀ res st' scrLimbs' objs' m',
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        intRep res z objs' →
        (∀ o ∈ objs, o ∈ objs') →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 16 then
      ∃ z : Int, intRep a z objs ∧
        ∀ m', (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m' →
          Q (if (0 : Int) ≤ z then 1#64 else 0#64, ()) m'
    else if op.toNat = 2 then
      ∃ aVal : Nat, natRep a aVal objs ∧
        let z := Int.negSucc aVal
        let tn := limbLenNat (aVal + 1)
        tn ≤ mpzMaxLimbs ∧
        (2 ^ 63 ≤ aVal →
          limbLenNat aVal + 1 ≤ scrLimbs.length ∧
          objs.length ≤ st.workCap ∧ (∀ o ∈ objs, o.Wf) ∧ lcnfHeapClosed objs ∧
          (∀ o ∈ objs, o.addr = a → o.rc = 1#32 → RcSound a objs) ∧
          16 + 8 * tn ≤ st.rem) ∧
        ((aVal < 2 ^ 63 ∧ z < -(2 ^ 62 : Int)) → canAllocBytes st 24) ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          intRep res z objs' →
          (∀ o ∈ objs, o.addr ≠ a → ∃ o' ∈ objs', o'.addr = o.addr ∧ o'.tag = o.tag ∧
            o'.other = o.other ∧ o'.arrSize = o.arrSize ∧ o'.cap = o.cap ∧
            o'.limbs = o.limbs ∧ (o.Wf → o'.Wf)) →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 3 then
      ∃ z : Int, intRep a z objs ∧
        (z ≠ 0 → limbLenNat z.natAbs ≤ scrLimbs.length ∧
          ((-z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ -z) →
            canAllocBytes st (16 + 8 * limbLenNat z.natAbs))) ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          intRep res (-z) objs' →
          (∀ o ∈ objs, o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 9 then
      ∃ z : Int, intRep a z objs ∧
        (z ≠ 0 → limbLenNat z.natAbs ≤ scrLimbs.length ∧
          (2 ^ 63 ≤ z.natAbs → canAllocBytes st (16 + 8 * limbLenNat z.natAbs))) ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natRep res z.natAbs objs' →
          (∀ o ∈ objs, o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else False)

theorem lcnfIntConvSpec_xfree : Spec.XFree lcnfIntConvSpec := by xfree

/-! ### `lcnf_int_addsub_cmp` -/

@[expose] def lcnfIntAddSubCmpSpec : Spec [i64, i64, i64, i64] [i64] :=
    fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (aVal bVal : Int) (R : Mem 64 → Prop),
    let na := limbLenNat aVal.natAbs
    let nb := limbLenNat bVal.natAbs
    BigNumRtWf rt st scr scrLimbs ∧
    intRep a aVal objs ∧ intRep b bVal objs ∧
    na + nb + max na nb + 1 ≤ scrLimbs.length ∧
    op.toNat ∈ [4, 5, 10, 11, 12] ∧
    (op.toNat ∈ [4, 5] →
      let z := if op.toNat = 4 then aVal + bVal else aVal - bVal
      let tn := limbLenNat z.natAbs
      tn ≤ mpzMaxLimbs ∧
      ((z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st (16 + 8 * tn))) ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      (if op.toNat = 4 then intRep res (aVal + bVal) objs' ∧ (∀ o ∈ objs, o ∈ objs')
       else if op.toNat = 5 then intRep res (aVal - bVal) objs' ∧ (∀ o ∈ objs, o ∈ objs')
       else if op.toNat = 10 then res = (if aVal = bVal then 1#64 else 0#64) ∧ objs' = objs
       else if op.toNat = 11 then res = (if aVal < bVal then 1#64 else 0#64) ∧ objs' = objs
       else res = (if aVal ≤ bVal then 1#64 else 0#64) ∧ objs' = objs) →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (res, ()) m'

theorem lcnfIntAddSubCmpSpec_xfree : Spec.XFree lcnfIntAddSubCmpSpec := by xfree

/-! ### `lcnf_int_muldiv` -/

@[expose] def lcnfIntMulDivSpec : Spec [i64, i64, i64, i64] [i64] :=
    fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (aVal bVal : Int) (R : Mem 64 → Prop),
    let na := limbLenNat aVal.natAbs
    let nb := limbLenNat bVal.natAbs
    let z := intMulDivRes op.toNat aVal bVal
    let tn := limbLenNat z.natAbs
    BigNumRtWf rt st scr scrLimbs ∧
    intRep a aVal objs ∧ intRep b bVal objs ∧
    op.toNat ∈ [6, 7, 8, 14, 15] ∧
    2 * (na + nb) + max na nb + 2 ≤ scrLimbs.length ∧
    tn ≤ mpzMaxLimbs ∧
    ((z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st (16 + 8 * tn)) ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (res, ()) m'

theorem lcnfIntMulDivSpec_xfree : Spec.XFree lcnfIntMulDivSpec := by xfree

/-! ### `lcnf_int_op` -/

@[expose] def lcnfIntOpSpec : Spec [i64, i64, i64, i64] [i64] := fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    (if op.toNat ∈ [1, 2, 3, 9, 13, 16] then
      lcnfIntConvSpec (rt, op, a, ()) m Q (fun _ _ _ _ => False)
    else if op.toNat ∈ [4, 5, 10, 11, 12] then
      lcnfIntAddSubCmpSpec (rt, op, a, b, ()) m Q (fun _ _ _ _ => False)
    else if op.toNat ∈ [6, 7, 8, 14, 15] then
      lcnfIntMulDivSpec (rt, op, a, b, ()) m Q (fun _ _ _ _ => False)
    else False)

theorem lcnfIntOpSpec_xfree : Spec.XFree lcnfIntOpSpec := by xfree

/-! ### `BigNum` Spec Table & Lemmas -/

/-- Canonical `34`-row `SpecEntry` table aligned 1-to-1 with `rtR1_fns` (`noExit = false`). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"rt_scratch", [i64], [i64], rtScratchSpec, false⟩
  , ⟨"rt_scratch_cap", [i64], [i64], rtScratchCapSpec, false⟩
  , ⟨"lcnf_nat_alloc", [i64, i64], [i64], lcnfNatAllocFullSpec, false⟩
  , ⟨"bn_dec_nat", [i64, i64], [], bnDecNatSpec, false⟩
  , ⟨"bn_require_scratch", [i64, i64], [i64], bnRequireScratchSpec, false⟩
  , ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩
  , ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩
  , ⟨"bn_zero", [i64, i64], [], bnZeroSpec, false⟩
  , ⟨"bn_nat_from_limbs", [i64, i64, i64], [i64], bnNatFromLimbsSpec, false⟩
  , ⟨"bn_int_from_limbs", [i64, i64, i64, i64], [i64], bnIntFromLimbsSpec, false⟩
  , ⟨"bn_nat_len", [i64], [i64], bnNatLenSpec, false⟩
  , ⟨"bn_int_len", [i64], [i64], bnIntLenSpec, false⟩
  , ⟨"bn_load_nat", [i64, i64], [i64], bnLoadNatSpec, false⟩
  , ⟨"bn_load_int", [i64, i64], [i64], bnLoadIntSpec, false⟩
  , ⟨"bn_cmp_fixed", [i64, i64, i64], [i64], bnCmpFixedSpec, false⟩
  , ⟨"bn_cmp", [i64, i64, i64, i64], [i64], bnCmpSpec, false⟩
  , ⟨"bn_add", [i64, i64, i64, i64, i64], [i64], bnAddSpec, false⟩
  , ⟨"bn_add_one", [i64, i64, i64], [i64], bnAddOneSpec, false⟩
  , ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bnSubSpec, false⟩
  , ⟨"bn_sub_one", [i64, i64, i64], [i64], bnSubOneSpec, false⟩
  , ⟨"bn_mul", [i64, i64, i64, i64, i64], [i64], bnMulSpec, false⟩
  , ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseSpec, false⟩
  , ⟨"bn_shl", [i64, i64, i64, i64, i64], [i64], bnShlSpec, false⟩
  , ⟨"bn_shr", [i64, i64, i64, i64, i64], [i64], bnShrSpec, false⟩
  , ⟨"bn_divmod", [i64, i64, i64, i64, i64, i64], [], bnDivModSpec, false⟩
  , ⟨"bn_nat_pow", [i64, i64, i64], [i64], bnNatPowSpec, false⟩
  , ⟨"bn_nat_gcd", [i64, i64, i64], [i64], bnNatGcdSpec, false⟩
  , ⟨"lcnf_nat_arith", [i64, i64, i64, i64], [i64], lcnfNatArithSpec, false⟩
  , ⟨"lcnf_nat_bits", [i64, i64, i64, i64], [i64], lcnfNatBitsSpec, false⟩
  , ⟨"lcnf_nat_slow", [i64, i64, i64, i64], [i64], lcnfNatSlowSpec, false⟩
  , ⟨"lcnf_int_conv", [i64, i64, i64], [i64], lcnfIntConvSpec, false⟩
  , ⟨"lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64], lcnfIntAddSubCmpSpec, false⟩
  , ⟨"lcnf_int_muldiv", [i64, i64, i64, i64], [i64], lcnfIntMulDivSpec, false⟩
  , ⟨"lcnf_int_op", [i64, i64, i64, i64], [i64], lcnfIntOpSpec, false⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

theorem specs_noExit_false : specs.all (fun e => !e.noExit) = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact rtScratchSpec_xfree
  · exact rtScratchCapSpec_xfree
  · exact lcnfNatAllocFullSpec_xfree
  · exact bnDecNatSpec_xfree
  · exact bnRequireScratchSpec_xfree
  · exact bnTrimSpec_xfree
  · exact bnCopySpec_xfree
  · exact bnZeroSpec_xfree
  · exact bnNatFromLimbsSpec_xfree
  · exact bnIntFromLimbsSpec_xfree
  · exact bnNatLenSpec_xfree
  · exact bnIntLenSpec_xfree
  · exact bnLoadNatSpec_xfree
  · exact bnLoadIntSpec_xfree
  · exact bnCmpFixedSpec_xfree
  · exact bnCmpSpec_xfree
  · exact bnAddSpec_xfree
  · exact bnAddOneSpec_xfree
  · exact bnSubSpec_xfree
  · exact bnSubOneSpec_xfree
  · exact bnMulSpec_xfree
  · exact bnBitwiseSpec_xfree
  · exact bnShlSpec_xfree
  · exact bnShrSpec_xfree
  · exact bnDivModSpec_xfree
  · exact bnNatPowSpec_xfree
  · exact bnNatGcdSpec_xfree
  · exact lcnfNatArithSpec_xfree
  · exact lcnfNatBitsSpec_xfree
  · exact lcnfNatSlowSpec_xfree
  · exact lcnfIntConvSpec_xfree
  · exact lcnfIntAddSubCmpSpec_xfree
  · exact lcnfIntMulDivSpec_xfree
  · exact lcnfIntOpSpec_xfree

theorem mem_rt_scratch :
    ⟨"rt_scratch", [i64], [i64], rtScratchSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 0) rfl

theorem has_rt_scratch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "rt_scratch" rtScratchSpec :=
  Env.Sat.has_of_noExit_false h mem_rt_scratch rfl

theorem mem_rt_scratch_cap :
    ⟨"rt_scratch_cap", [i64], [i64], rtScratchCapSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 1) rfl

theorem has_rt_scratch_cap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "rt_scratch_cap" rtScratchCapSpec :=
  Env.Sat.has_of_noExit_false h mem_rt_scratch_cap rfl

theorem mem_lcnf_nat_alloc_full :
    ⟨"lcnf_nat_alloc", [i64, i64], [i64], lcnfNatAllocFullSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 2) rfl

theorem has_lcnf_nat_alloc_full {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_alloc" lcnfNatAllocFullSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_alloc_full rfl

theorem has_lcnf_nat_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec :=
  (has_lcnf_nat_alloc_full h).of_le lcnfNatAllocSpec_le_full

theorem mem_bn_dec_nat :
    ⟨"bn_dec_nat", [i64, i64], [], bnDecNatSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 3) rfl

theorem has_bn_dec_nat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_dec_nat" bnDecNatSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_dec_nat rfl

theorem mem_bn_require_scratch :
    ⟨"bn_require_scratch", [i64, i64], [i64], bnRequireScratchSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 4) rfl

theorem has_bn_require_scratch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_require_scratch" bnRequireScratchSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_require_scratch rfl

theorem mem_bn_trim :
    ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 5) rfl

theorem has_bn_trim {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_trim" bnTrimSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_trim rfl

theorem mem_bn_copy :
    ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 6) rfl

theorem has_bn_copy {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_copy" bnCopySpec :=
  Env.Sat.has_of_noExit_false h mem_bn_copy rfl

theorem mem_bn_zero :
    ⟨"bn_zero", [i64, i64], [], bnZeroSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 7) rfl

theorem has_bn_zero {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_zero" bnZeroSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_zero rfl

theorem mem_bn_nat_from_limbs :
    ⟨"bn_nat_from_limbs", [i64, i64, i64], [i64], bnNatFromLimbsSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 8) rfl

theorem has_bn_nat_from_limbs {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_nat_from_limbs rfl

theorem mem_bn_int_from_limbs :
    ⟨"bn_int_from_limbs", [i64, i64, i64, i64], [i64], bnIntFromLimbsSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 9) rfl

theorem has_bn_int_from_limbs {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_int_from_limbs rfl

theorem mem_bn_nat_len :
    ⟨"bn_nat_len", [i64], [i64], bnNatLenSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 10) rfl

theorem has_bn_nat_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_len" bnNatLenSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_nat_len rfl

theorem mem_bn_int_len :
    ⟨"bn_int_len", [i64], [i64], bnIntLenSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 11) rfl

theorem has_bn_int_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_int_len" bnIntLenSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_int_len rfl

theorem mem_bn_load_nat :
    ⟨"bn_load_nat", [i64, i64], [i64], bnLoadNatSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 12) rfl

theorem has_bn_load_nat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_load_nat" bnLoadNatSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_load_nat rfl

theorem mem_bn_load_int :
    ⟨"bn_load_int", [i64, i64], [i64], bnLoadIntSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 13) rfl

theorem has_bn_load_int {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_load_int" bnLoadIntSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_load_int rfl

theorem mem_bn_cmp_fixed :
    ⟨"bn_cmp_fixed", [i64, i64, i64], [i64], bnCmpFixedSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 14) rfl

theorem has_bn_cmp_fixed {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_cmp_fixed" bnCmpFixedSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_cmp_fixed rfl

theorem mem_bn_cmp :
    ⟨"bn_cmp", [i64, i64, i64, i64], [i64], bnCmpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 15) rfl

theorem has_bn_cmp {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_cmp" bnCmpSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_cmp rfl

theorem mem_bn_add :
    ⟨"bn_add", [i64, i64, i64, i64, i64], [i64], bnAddSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 16) rfl

theorem has_bn_add {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_add" bnAddSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_add rfl

theorem mem_bn_add_one :
    ⟨"bn_add_one", [i64, i64, i64], [i64], bnAddOneSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 17) rfl

theorem has_bn_add_one {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_add_one" bnAddOneSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_add_one rfl

theorem mem_bn_sub :
    ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bnSubSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 18) rfl

theorem has_bn_sub {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_sub" bnSubSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_sub rfl

theorem mem_bn_sub_one :
    ⟨"bn_sub_one", [i64, i64, i64], [i64], bnSubOneSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 19) rfl

theorem has_bn_sub_one {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_sub_one" bnSubOneSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_sub_one rfl

theorem mem_bn_mul :
    ⟨"bn_mul", [i64, i64, i64, i64, i64], [i64], bnMulSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 20) rfl

theorem has_bn_mul {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_mul" bnMulSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_mul rfl

theorem mem_bn_bitwise :
    ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 21) rfl

theorem has_bn_bitwise {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_bitwise" bnBitwiseSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_bitwise rfl

theorem mem_bn_shl :
    ⟨"bn_shl", [i64, i64, i64, i64, i64], [i64], bnShlSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 22) rfl

theorem has_bn_shl {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_shl" bnShlSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_shl rfl

theorem mem_bn_shr :
    ⟨"bn_shr", [i64, i64, i64, i64, i64], [i64], bnShrSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 23) rfl

theorem has_bn_shr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_shr" bnShrSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_shr rfl

theorem mem_bn_divmod :
    ⟨"bn_divmod", [i64, i64, i64, i64, i64, i64], [], bnDivModSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 24) rfl

theorem has_bn_divmod {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_divmod" bnDivModSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_divmod rfl

theorem mem_bn_nat_pow :
    ⟨"bn_nat_pow", [i64, i64, i64], [i64], bnNatPowSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 25) rfl

theorem has_bn_nat_pow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_pow" bnNatPowSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_nat_pow rfl

theorem mem_bn_nat_gcd :
    ⟨"bn_nat_gcd", [i64, i64, i64], [i64], bnNatGcdSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 26) rfl

theorem has_bn_nat_gcd {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_gcd" bnNatGcdSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_nat_gcd rfl

theorem mem_lcnf_nat_arith :
    ⟨"lcnf_nat_arith", [i64, i64, i64, i64], [i64], lcnfNatArithSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 27) rfl

theorem has_lcnf_nat_arith {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_arith" lcnfNatArithSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_arith rfl

theorem mem_lcnf_nat_bits :
    ⟨"lcnf_nat_bits", [i64, i64, i64, i64], [i64], lcnfNatBitsSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 28) rfl

theorem has_lcnf_nat_bits {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_bits" lcnfNatBitsSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_bits rfl

theorem mem_lcnf_nat_slow :
    ⟨"lcnf_nat_slow", [i64, i64, i64, i64], [i64], lcnfNatSlowSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 29) rfl

theorem has_lcnf_nat_slow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_slow" lcnfNatSlowSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_slow rfl

theorem mem_lcnf_int_conv :
    ⟨"lcnf_int_conv", [i64, i64, i64], [i64], lcnfIntConvSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 30) rfl

theorem has_lcnf_int_conv {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_conv" lcnfIntConvSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_int_conv rfl

theorem mem_lcnf_int_addsub_cmp :
    ⟨"lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64], lcnfIntAddSubCmpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 31) rfl

theorem has_lcnf_int_addsub_cmp {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_addsub_cmp" lcnfIntAddSubCmpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_int_addsub_cmp rfl

theorem mem_lcnf_int_muldiv :
    ⟨"lcnf_int_muldiv", [i64, i64, i64, i64], [i64], lcnfIntMulDivSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 32) rfl

theorem has_lcnf_int_muldiv {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_muldiv" lcnfIntMulDivSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_int_muldiv rfl

theorem mem_lcnf_int_op :
    ⟨"lcnf_int_op", [i64, i64, i64, i64], [i64], lcnfIntOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 33) rfl

theorem has_lcnf_int_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_op" lcnfIntOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_int_op rfl

/-- The `2` R0 extern rows required by `rtR1Mod` (`lcnf_alloc`, `lcnf_dec_ref_cold`). -/
@[expose] def externSpecs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ]

theorem externSpecs_nodup : (externSpecs.map SpecEntry.name).Nodup := by decide

theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ externSpecs :=
  List.mem_cons_self

theorem mem_lcnf_dec_ref_cold :
    ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ∈ externSpecs :=
  .tail _ List.mem_cons_self

theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

theorem has_lcnf_alloc_basic {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocSpec :=
  (has_lcnf_alloc h).of_le lcnfAllocSpec_le_rem

theorem has_lcnf_dec_ref_cold {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_dec_ref_cold rfl

/-- Complete `36`-row R1 specification table (`specs ++ externSpecs`, matching
`rtR1SpecEntries`). -/
@[expose] def allSpecs : List SpecEntry := specs ++ externSpecs

theorem allSpecs_nodup : (allSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
