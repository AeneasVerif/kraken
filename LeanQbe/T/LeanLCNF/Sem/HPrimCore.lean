module

public import LeanQbe.T.LeanLCNF.Sem.HBase

/-!
# Core Tier-H Primitive Definitions (`HPrimCore`)

Aligned with `Lower.externPrim`: covers `Nat.*` (tagged-fixnum inline fast paths + `lcnf_nat_slow`
/ `lcnf_nat_to_str`), `UIntN.*`/`USize.*`, `String.*`, `Array.*`, `ByteArray.*`, `getObjTagNat`,
`System.Platform.getNumBits`, and `outOfBounds._redArg` (monotonicity in `HPrim`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-! ## 1. Primitive Classifier and `Nat.*` Semantics -/

/-- Decidable classifier for imported primitive names lowered by `Lower.externPrim`. -/
@[expose] def isPrimName (name : String) : Bool :=
  (classifyPrimParts (splitDot name)).isSome

/-- Slow-path WP for `lcnf_nat_slow(rt, op, a, b)` over `HState` (`natArith` ops `1..8, 17`). -/
@[expose] def HNatArithSlowWp (rt : BitVec 64) (op : Nat) (a b : BitVec 64) (resW : Nat)
    (K : HPost) (σ : HState) : Prop :=
  ∃ aVal bVal,
    natRep a aVal σ.objs ∧ (op = 17 ∨ natRep b bVal σ.objs) ∧
    natArithOk op aVal bVal σ.scrLimbs.length σ.st ∧
    ∀ res st' scrLimbs' objs',
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
      natArithPost op aVal bVal res σ.objs objs' →
      K ⟨.bits resW, res.setWidth resW⟩
        { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }

/-- Slow-path WP for `lcnf_nat_slow(rt, op, a, b)` (`natBits` ops `9..15, 19`). -/
@[expose] def HNatBitsSlowWp (rt : BitVec 64) (op : Nat) (a b : BitVec 64) (resW : Nat)
    (K : HPost) (σ : HState) : Prop :=
  ∃ aVal,
    (if op = 14 then aVal = a.toNat else natRep a aVal σ.objs) ∧
    natBitsOk op aVal b σ.objs σ.scrLimbs.length σ.st ∧
    ∀ res st' scrLimbs' objs',
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
      natBitsPost op aVal b res σ.objs objs' →
      K ⟨.bits resW, res.setWidth resW⟩
        { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }

/-- Fast-path evaluator for binary `NatPrimOp` on already-checked tagged scalars. -/
@[expose] def natBinFastTag? (tag : NatPrimOp) (a b : BitVec 64) : Option Word :=
  let x := (a >>> 1).toNat
  let y := (b >>> 1).toNat
  match tag with
  | .add =>
    let r := (a - 1#64) + b
    if !(r < b) then some (Word.i64 r) else none
  | .sub => some (Word.i64 (if a < b then 1#64 else (a - b) + 1#64))
  | .mul =>
    if x * y < 2 ^ 63 then some (Word.i64 (BitVec.ofNat 64 (2 * (x * y) + 1))) else none
  | .div => some (Word.i64 (if y = 0 then 1#64 else BitVec.ofNat 64 (2 * (x / y) + 1)))
  | .mod => some (Word.i64 (if y = 0 then a else BitVec.ofNat 64 (2 * (x % y) + 1)))
  | .decEq => some (Word.i8 (if a = b then 1#8 else 0#8))
  | .decLt => some (Word.i8 (if a < b then 1#8 else 0#8))
  | .decLe => some (Word.i8 (if a ≤ b then 1#8 else 0#8))
  | .shiftRight =>
    some (Word.i64 (if y < 63 then (((a >>> (y + 1)) <<< 1) ||| 1#64) else 1#64))
  | .land => some (Word.i64 (a &&& b))
  | .lor => some (Word.i64 (a ||| b))
  | .xor => some (Word.i64 ((a ^^^ b) ||| 1#64))
  | .shiftLeft =>
    if y < 63 && x <<< y < 2 ^ 63 then
      some (Word.i64 (BitVec.ofNat 64 (2 * (x <<< y) + 1)))
    else none
  | .pow | .gcd | .pred | .log2 | .reprFast => none

/-- Pure inline tagged-fixnum fast-path evaluator for binary `Nat` primitives (`none` ⇒ slow path).
-/
@[expose] def natBinFast? (op : String) (a b : BitVec 64) : Option Word :=
  if ((a &&& b) &&& 1#64) == 0#64 then none
  else (parseNatOp? op).bind (natBinFastTag? · a b)

/-- Metadata for binary `Nat` ops handled by `natBinFast?` + `lcnf_nat_slow`. -/
@[expose] def natBinSlowInfo? (op : String) : Option (Nat × Nat × Bool) :=
  (parseNatOp? op).bind NatPrimOp.slowInfo?

/-- WP of `lcnf_nat_to_str(rt, n)` (`Nat.reprFast`) over `HState`. -/
@[expose] def HNatReprFastWp (n : BitVec 64) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  ∃ val, NatInHeap n val σ.objs ∧ (∀ o ∈ σ.objs, o.Wf) ∧
    let dec := natToDecimalBytes val
    if (n &&& 1#64) ≠ 0#64 then
      canAllocBytes σ.st (strAllocBytes (dec.length + 1)) ∧
      ∀ s st',
        s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
        StrCanon sObj → K (Word.i64 s) { σ with st := st', objs := sObj :: σ.objs }
    else
      ∃ nObj ∈ σ.objs, nObj.addr = n ∧ MpzCanon nObj ∧
        let cn := trimZeroLimbsLen nObj.limbs nObj.arrSize
        (nObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧ lcnfHeapClosed σ.objs ∧
          RcSound n σ.objs) ∧
        if cn = 0 then
          canAllocBytes σ.st (strAllocBytes 2) ∧
          ∀ s st' objs',
            s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
            let sObj := mkStrObj s 1#32 2 [UInt8.ofNat 48] 1
            StrCanon sObj → DecObjRel n σ.objs objs' →
            K (Word.i64 s) { σ with st := st', objs := sObj :: objs' }
        else if mpzMaxLimbsNat < cn then X panicCapCode σ
        else
          let needRem :=
            mpzAllocBytes cn + sarrayAllocBytes (20 * cn) + strAllocBytes (20 * cn + 1)
          needRem ≤ σ.st.rem ∧
          ∀ s st' objs',
            s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
            let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
            StrCanon sObj → DecObjRel n σ.objs objs' →
            K (Word.i64 s) { σ with st := st', objs := sObj :: objs' }

/-- Inline tagged-fixnum fast path + `lcnf_nat_slow` / `lcnf_nat_to_str` over `NatPrimOp`. -/
@[expose] def HNatPrimOpWp (rt : BitVec 64) (tag : NatPrimOp) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match tag.slowInfo?, as with
  | some (code, resW, isBits), [wa, wb] =>
    match wa.toBV64?, wb.toBV64? with
    | some a, some b =>
      match if ((a &&& b) &&& 1#64) == 0#64 then none else natBinFastTag? tag a b with
      | some w => K w σ
      | none =>
        if isBits then HNatBitsSlowWp rt code a b resW K σ
        else HNatArithSlowWp rt code a b resW K σ
    | _, _ => False
  | none, _ =>
    match tag, as with
    | .pred, [wa] =>
      match wa.toBV64? with
      | some a =>
        if (a &&& 1#64) != 0#64 then
          K (Word.i64 (if a = 1#64 then 1#64 else a - 2#64)) σ
        else HNatArithSlowWp rt 17 a 1#64 64 K σ
      | none => False
    | .pow, [wa, wb] =>
      match wa.toBV64?, wb.toBV64? with
      | some a, some b =>
        ∃ aVal bVal, natRep a aVal σ.objs ∧ natRep b bVal σ.objs ∧
          natPowOk aVal bVal σ.scrLimbs.length σ.st ∧
          ∀ res st' scrLimbs' objs',
            st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
            natRep res (aVal ^ bVal) objs' →
            (∀ o ∈ σ.objs, o.addr ≠ res → o ∈ objs') →
            K (Word.i64 res) { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }
      | _, _ => False
    | .gcd, [wa, wb] =>
      match wa.toBV64?, wb.toBV64? with
      | some a, some b =>
        ∃ aVal bVal, natRep a aVal σ.objs ∧ natRep b bVal σ.objs ∧
          natGcdOk aVal bVal σ.scrLimbs.length σ.st ∧
          ∀ res st' scrLimbs' objs',
            st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
            natRep res (Nat.gcd aVal bVal) objs' →
            (∀ o ∈ σ.objs, o ∈ objs') →
            K (Word.i64 res) { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }
      | _, _ => False
    | .log2, [wa] =>
      match wa.toBV64? with
      | some a => HNatBitsSlowWp rt 19 a 1#64 64 K σ
      | none => False
    | .reprFast, [wn] =>
      match wn.toBV64? with
      | some n => HNatReprFastWp n K X σ
      | none => False
    | _, _ => False
  | _, _ => False

/-- Inline tagged-fixnum fast path + `lcnf_nat_slow` / `lcnf_nat_to_str` slow path for `Nat.*`. -/
@[expose] def HNatPrimWp (rt : BitVec 64) (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match parseNatOp? op with
  | some tag => HNatPrimOpWp rt tag as K X σ
  | none => False

/-! ## 2. `UIntN.*`, `String.*`, `Array.*`, and `ByteArray.*` Semantics -/

/-- Pure bitvector evaluator for `UintPrimOp` arithmetic, comparisons, and casts. -/
@[expose] def uintPureOp? (w : Nat) (tag : UintPrimOp) (as : List Word) : Option Word :=
  let bin (f : BitVec w → BitVec w → BitVec w) : Option Word :=
    match as with
    | [a, b] => match a.toBits? w, b.toBits? w with
      | some av, some bv => some ⟨.bits w, f av bv⟩ | _, _ => none
    | _ => none
  let cmp (p : BitVec w → BitVec w → Bool) : Option Word :=
    match as with
    | [a, b] => match a.toBits? w, b.toBits? w with
      | some av, some bv => some (Word.i8 (if p av bv then 1#8 else 0#8)) | _, _ => none
    | _ => none
  let un (f : BitVec w → Word) : Option Word :=
    match as with | [a] => (a.toBits? w).map f | _ => none
  match tag with
  | .add => bin (· + ·) | .sub => bin (· - ·) | .mul => bin (· * ·)
  | .land => bin (· &&& ·) | .lor => bin (· ||| ·) | .xor => bin (· ^^^ ·)
  | .shiftLeft => bin fun a b => a <<< (b &&& BitVec.ofNat w (w - 1))
  | .shiftRight => bin fun a b => a >>> (b &&& BitVec.ofNat w (w - 1))
  | .div => bin fun a b => if b = 0 then 0 else a / b
  | .mod => bin fun a b => if b = 0 then a else a % b
  | .complement => un fun a => ⟨.bits w, ~~~a⟩
  | .neg => un fun a => ⟨.bits w, -a⟩
  | .decEq => cmp (· == ·)
  | .decLt => cmp (fun a b => decide (a < b))
  | .decLe => cmp (fun a b => decide (a ≤ b))
  | .toUInt8 => un fun a => Word.i8 (a.setWidth 8)
  | .toUInt16 => un fun a => Word.i16 (a.setWidth 16)
  | .toUInt32 => un fun a => Word.i32 (a.setWidth 32)
  | .toUInt64 => un fun a => Word.i64 (a.setWidth 64)
  | .fromNat | .ofNatLT | .ofBitVec | .toNat | .repr | .toFloat => none

/-- Pure bitvector evaluator for `UIntN.*` / `USize.*` arithmetic, comparisons, and casts. -/
@[expose] def uintPure? (w : Nat) (op : String) (as : List Word) : Option Word :=
  (parseUintOp? op).bind (uintPureOp? w · as)

/-- Helper for `UIntN.ofNat` / `ofNatLT` / `ofBitVec`. -/
@[expose] def HUintOfNatWp (rt : BitVec 64) (w : Nat) (wa : Word) (decAfter : Bool)
    (K : HPost) (σ : HState) : Prop :=
  match wa.toBV64? with
  | none => False
  | some a =>
    let cont : HPost :=
      if decAfter then fun r σ' => HDecN a .tobject true 1 (K r) σ' else K
    if (a &&& 1#64) != 0#64 then cont ⟨.bits w, (a >>> 1).setWidth w⟩ σ
    else HNatBitsSlowWp rt 13 a (BitVec.ofNat 64 w) w cont σ

/-- Inline `UIntN.*` / `USize.*` semantics at width `w`. -/
@[expose] def HUintPrimWp (rt : BitVec 64) (w : Nat) (op : String) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match uintPure? w op as with
  | some r => K r σ
  | none =>
    match op, as with
    | "ofNat", [wa] | "ofNatLT", [wa] | "ofNatLT", [wa, _] => HUintOfNatWp rt w wa false K σ
    | "ofBitVec", [wa] => HUintOfNatWp rt w wa true K σ
    | "toNat", [a] | "toBitVec", [a] =>
      match a.toBits? w with
      | none => False
      | some av =>
        let x := av.setWidth 64
        if w < 64 || (x >>> 63) == 0#64 then K (Word.i64 ((x <<< 1) ||| 1#64)) σ
        else HNatBitsSlowWp rt 14 x 0#64 64 K σ
    | _, _ => False

/-- WP of `lcnf_string_append(rt, s1, s2)` over `HState`. -/
@[expose] def HStringAppendWp (s1 s2 : BitVec 64) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
    ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
      (∀ o ∈ σ.objs, o.Wf) ∧
      let p1 := strPayload s1Obj
      let p2 := strPayload s2Obj
      if p2.length = 0 then K (Word.i64 s1) σ
      else if strMaxCap ≤ p1.length + p2.length then X panicCapCode σ
      else
        let newPayload := p1 ++ p2
        let newLen := (s1Obj.strLen + s2Obj.strLen) % 2 ^ 64
        let inPlace := s1Obj.rc = 1#32 ∧ newPayload.length + 1 ≤ s1Obj.cap
        let newCap :=
          if inPlace then s1Obj.cap else strGrowCap s1Obj.rc s1Obj.cap (newPayload.length + 1)
        (¬ inPlace → canAllocBytes σ.st (strAllocBytes newCap) ∧
          (s1Obj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧ lcnfHeapClosed σ.objs ∧
            RcSound s1 σ.objs)) ∧
        ∀ r st' objs',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          (inPlace → r = s1 ∧ st' = σ.st ∧
            objs' = σ.objs.map (fun o =>
              if o.addr = s1 then mkStrObj s1 1#32 s1Obj.cap newPayload newLen else o)) →
          (¬ inPlace → ∃ objs1, DecObjRel s1 σ.objs objs1 ∧
            objs' = mkStrObj r 1#32 newCap newPayload newLen :: objs1) →
          K (Word.i64 r) { σ with st := st', objs := objs' }

/-- Base `String.*` semantics over `StringPrimOp`. -/
@[expose] def HStringPrimOpWp (tag : StringPrimOp) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match tag, as with
  | .length, [ws] =>
    match ws.toBV64? with
    | some s => ∃ sObj ∈ σ.objs, sObj.addr = s ∧ StrCanon sObj ∧
        K (Word.i64 ((BitVec.ofNat 64 sObj.strLen <<< 1) ||| 1#64)) σ
    | none => False
  | .utf8ByteSize, [ws] =>
    match ws.toBV64? with
    | some s => ∃ sObj ∈ σ.objs, sObj.addr = s ∧ StrCanon sObj ∧
        K (Word.i64 ((BitVec.ofNat 64 (sObj.arrSize - 1) <<< 1) ||| 1#64)) σ
    | none => False
  | .propagateMark, [_, w] => w.1 = i64 ∧ K w σ
  | .append, [w1, w2] =>
    match w1.toBV64?, w2.toBV64? with
    | some s1, some s2 => HStringAppendWp s1 s2 K X σ
    | _, _ => False
  | .decEq, [w1, w2] =>
    match w1.toBV64?, w2.toBV64? with
    | some s1, some s2 =>
      if s1 = s2 then K (Word.i8 1#8) σ
      else ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
        ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
          K (Word.i8 ((strCmpOpVal 0#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)) σ
    | _, _ => False
  | .decidableLT, [w1, w2] =>
    match w1.toBV64?, w2.toBV64? with
    | some s1, some s2 =>
      if s1 = s2 then K (Word.i8 0#8) σ
      else ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
        ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
          K (Word.i8 ((strCmpOpVal 1#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)) σ
    | _, _ => False
  | _, _ => False

/-- Inline/runtime `String.*` semantics over `HState`. -/
@[expose] def HStringPrimWp (parts : List String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match parseStringOp? parts with
  | some tag => HStringPrimOpWp tag as K X σ
  | none => False

/-- WP of `lcnf_array_set(rt, arr, idx, v, 0)` over `HState`. -/
@[expose] def HArraySetWp (arr idx v : BitVec 64) (K : HPost) (σ : HState) : Prop :=
  ∃ (k : Nat) (hk : k < σ.objs.length),
    let arrObj := σ.objs[k]'hk
    arrObj.addr = arr ∧ ArrCanon arrObj ∧ arrObj.addr ∉ arrObj.fields ∧
    (∀ o ∈ σ.objs, o.Wf) ∧ lcnfHeapClosed σ.objs ∧
    let iNat := if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat else arrObj.fields.length
    if hlt : iNat < arrObj.fields.length then
      let old := arrObj.fields[iNat]'hlt
      (arrObj.rc ≠ 1#32 →
        canAllocBytes σ.st (arrAllocBytes arrObj.cap) ∧
        (∀ y ∈ σ.objs.eraseIdx k, 0 < y.rc.toInt →
          y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
      (arrObj.rc = 1#32 → old ≠ 0#64 → (old &&& 1#64) = 0#64 →
        let mid2 := mkArrObj arr 1#32 arrObj.cap (arrObj.fields.set iNat v) :: σ.objs.eraseIdx k
        ∀ o2 ∈ mid2, o2.addr = old → o2.rc = 1#32 →
          mid2.length ≤ σ.st.workCap ∧ lcnfHeapClosed mid2 ∧ RcSound old mid2) ∧
      (old ≠ 0#64 → (old &&& 1#64) = 0#64 → (v &&& 1#64) = 0#64 →
        ∃ vo ∈ σ.objs, vo.addr = v) ∧
      ∀ r st' objs',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        (arrObj.rc = 1#32 → r = arr) →
        ∀ (rObj : LcnfObj) (mid1 mid2 : List LcnfObj),
          rObj = mkArrObj r 1#32 arrObj.cap (arrObj.fields.set iNat v) →
          (arrObj.rc = 1#32 → mid1 = σ.objs.eraseIdx k) →
          (arrObj.rc ≠ 1#32 →
            mid1 = (incChildrenObjs arrObj.fields (σ.objs.eraseIdx k)).insertIdx k
              (arrObj.withRc (decNonExclRc arrObj.rc))) →
          mid2 = rObj :: mid1 → DecObjRel old mid2 objs' →
          K (Word.i64 r) { σ with st := st', objs := objs' }
    else
      ((v ≠ 0#64 ∧ (v &&& 1#64) = 0#64) →
        ∃ vo ∈ σ.objs, vo.addr = v ∧
          (vo.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧ RcSound v σ.objs)) ∧
      ∀ st' objs', st'.PreservesMeta σ.st → st'.rem = σ.st.rem → DecObjRel v σ.objs objs' →
        K (Word.i64 arr) { σ with st := st', objs := objs' }

/-- Base `Array.*` semantics over `ArrayPrimOp`. -/
@[expose] def HArrayPrimOpWp (tag : ArrayPrimOp) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match tag, as with
  | .size, [_, wa] =>
    match wa.toBV64? with
    | some arr => ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
        K (Word.i64 ((BitVec.ofNat 64 arrObj.fields.length <<< 1) ||| 1#64)) σ
    | none => False
  | .usize, [_, wa] =>
    match wa.toBV64? with
    | some arr => ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
        K (Word.i64 (BitVec.ofNat 64 arrObj.fields.length)) σ
    | none => False
  | .propagateMark, [_, _, _, ys] => ys.1 = i64 ∧ K ys σ
  | .empty, [_] =>
    canAllocBytes σ.st (arrAllocBytes 0) ∧
    ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
      let arrObj := mkArrObj p 1#32 0 []
      ArrCanon arrObj → K (Word.i64 p) { σ with st := st', objs := arrObj :: σ.objs }
  | .mkEmpty, [_, wc] =>
    match wc.toBV64? with
    | none => False
    | some cap =>
      let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
      if c ≤ arrMaxCap then
        canAllocBytes σ.st (arrAllocBytes c) ∧
        ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let arrObj := mkArrObj p 1#32 c []
          ArrCanon arrObj → K (Word.i64 p) { σ with st := st', objs := arrObj :: σ.objs }
      else X panicCapCode σ
  | .push, [_, wa, wv] =>
    match wa.toBV64?, wv.toBV64? with
    | some arr, some v =>
      ∃ (k : Nat) (hk : k < σ.objs.length),
        let arrObj := σ.objs[k]'hk
        let childObjs := σ.objs.eraseIdx k
        arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
        (arrObj.rc ≠ 1#32 →
          (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
          (∀ y ∈ childObjs, 0 < y.rc.toInt →
            y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
        if arrObj.cap ≤ arrObj.fields.length ∧ arrMaxCap ≤ arrObj.cap then X panicCapCode σ
        else
          let newCap := arrEnsureCap arrObj.fields.length arrObj.cap 1#64
          let needAlloc := arrObj.rc ≠ 1#32 ∨ arrObj.fields.length ≥ arrObj.cap
          (needAlloc → canAllocBytes σ.st (arrAllocBytes newCap)) ∧
          ∀ r st' childObjs',
            r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
            (arrObj.rc = 1#32 → arrObj.fields.length < arrObj.cap → r = arr ∧ st' = σ.st) →
            let rObj := mkArrObj r 1#32 newCap (arrObj.fields ++ [v])
            ArrCanon rObj →
            (arrObj.rc = 1#32 → childObjs' = childObjs) →
            (arrObj.rc ≠ 1#32 → childObjs' = incChildrenObjs arrObj.fields childObjs) →
            let objs' :=
              if arrObj.rc = 1#32 then rObj :: childObjs'
              else rObj :: arrObj.withRc (decNonExclRc arrObj.rc) :: childObjs'
            K (Word.i64 r) { σ with st := st', objs := objs' }
    | _, _ => False
  | .getBang, [_, wdv, wa, wi] =>
    match wdv.toBV64?, wa.toBV64?, wi.toBV64? with
    | some dv, some arr, some idx =>
      ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
        let ret :=
          if (idx &&& 1#64) ≠ 0#64 then
            if h : (idx >>> 1).toNat < arrObj.fields.length then arrObj.fields[(idx >>> 1).toNat]
            else dv
          else dv
        ((ret ≠ 0#64 ∧ (ret &&& 1#64) = 0#64) → ∃ o ∈ σ.objs, o.addr = ret) ∧
        let objs' :=
          if ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then σ.objs
          else σ.objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o
        K (Word.i64 ret) { σ with objs := objs' }
    | _, _, _ => False
  | .getBangBorrowed, [_, wdv, wa, wi] =>
    match wdv.toBV64?, wa.toBV64?, wi.toBV64? with
    | some dv, some arr, some idx =>
      ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
        let ret :=
          if (idx &&& 1#64) ≠ 0#64 then
            if h : (idx >>> 1).toNat < arrObj.fields.length then arrObj.fields[(idx >>> 1).toNat]
            else dv
          else dv
        K (Word.i64 ret) σ
    | _, _, _ => False
  | .setBang, [_, wa, wi, wv] | .set, [_, wa, wi, wv, _] =>
    match wa.toBV64?, wi.toBV64?, wv.toBV64? with
    | some arr, some idx, some v => HArraySetWp arr idx v K σ
    | _, _, _ => False
  | _, _ => False

/-- Inline/runtime `Array.*` semantics over `HState`. -/
@[expose] def HArrayPrimWp (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match parseArrayOp? op with
  | some tag => HArrayPrimOpWp tag as K X σ
  | none => False

/-- Base `ByteArray.*` semantics over `ByteArrayPrimOp`. -/
@[expose] def HByteArrayPrimOpWp (tag : ByteArrayPrimOp) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match tag, as with
  | .size, [wba] =>
    match wba.toBV64? with
    | some ba => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
        K (Word.i64 ((BitVec.ofNat 64 baObj.arrSize <<< 1) ||| 1#64)) σ
    | none => False
  | .usize, [wba] =>
    match wba.toBV64? with
    | some ba => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
        K (Word.i64 (BitVec.ofNat 64 baObj.arrSize)) σ
    | none => False
  | .propagateMark, [_, b] => b.1 = i64 ∧ K b σ
  | .getBang, [wba, wi] | .get, [wba, wi, _] =>
    match wba.toBV64?, wi.toBV64? with
    | some ba, some idx => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
        K (Word.i8 ((baGetVal baObj.scalarData idx 0#64).setWidth 8)) σ
    | _, _ => False
  | .push, [wba, wb] =>
    match wba.toBV64?, wb.toBits? 8 with
    | some ba, some b =>
      ∃ (k : Nat) (hk : k < σ.objs.length),
        let baObj := σ.objs[k]'hk
        baObj.addr = ba ∧ BaCanon baObj ∧
        if baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap then X panicCapCode σ
        else
          let newCap := baEnsureCap baObj.arrSize baObj.cap 1#64
          let needAlloc := baObj.rc ≠ 1#32 ∨ baObj.arrSize ≥ baObj.cap
          (needAlloc → canAllocBytes σ.st (baAllocBytes newCap)) ∧
          ∀ r st',
            r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
            (baObj.rc = 1#32 → baObj.arrSize < baObj.cap → r = ba ∧ st' = σ.st) →
            let rObj := mkBaObj r 1#32 newCap (baObj.scalarData ++ [UInt8.ofNat b.toNat])
            BaCanon rObj →
            let objs' :=
              if baObj.rc = 1#32 then σ.objs.set k rObj
              else rObj :: σ.objs.set k (baObj.withRc (decNonExclRc baObj.rc))
            K (Word.i64 r) { σ with st := st', objs := objs' }
    | _, _ => False
  | _, _ => False

/-- Inline/runtime `ByteArray.*` semantics over `HState`. -/
@[expose] def HByteArrayPrimWp (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match parseByteArrayOp? op with
  | some tag => HByteArrayPrimOpWp tag as K X σ
  | none => False

/-! ## 2b. Extended Tier-H Primitive Semantics (`Char`, `Int64`, `Int`, Containers/Strings) -/

/-- Semantics for `Char.*` primitives over `CharPrimOp`. -/
@[expose] def HCharPrimOpWp (rt : BitVec 64) (tag : CharPrimOp) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match tag, as with
  | .fromNat, [wn] =>
    match wn.toBV64? with
    | some n => K (Word.i32 ((charOpVal 0#64 n).setWidth 32)) σ
    | none => False
  | .ofNatAux, [wn, _] =>
    HUintOfNatWp rt 64 wn false
      (fun r σ' => match r.toWidth 32 with | some r' => K r' σ' | none => False) σ
  | .utf8Size, [wc] =>
    match wc.toBits? 32 with
    | some c => K (Word.i64 (charOpVal 1#64 (c.setWidth 64))) σ
    | none => False
  | _, _ => False

/-- Semantics for `Char.*` primitives (`Lower.charPrim`). -/
@[expose] def HCharPrimWp (rt : BitVec 64) (op : String) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match parseCharOp? op with
  | some tag => HCharPrimOpWp rt tag as K σ
  | none => False

/-- Semantics for `lcnf_int_op` conversion/sign-test group (`op ∈ {1,2,3,9,13,16}`). -/
@[expose] def HIntConvWp (rt : BitVec 64) (code : Nat) (a : BitVec 64) (resW : Nat)
    (K : HPost) (σ : HState) : Prop :=
  match code with
  | 1 =>
    ∃ aVal : Nat, natRep a aVal σ.objs ∧
      ((2 ^ 62 ≤ aVal ∧ aVal < 2 ^ 63) → canAllocBytes σ.st 24) ∧
      ∀ res st' scrLimbs' objs',
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
        intRep res (aVal : Int) objs' → (∀ o ∈ σ.objs, o ∈ objs') →
        K ⟨.bits resW, res.setWidth resW⟩
          { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }
  | 13 =>
    let z : Int := a.toInt
    ((z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes σ.st 24) ∧
    ∀ res st' scrLimbs' objs',
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
      intRep res z objs' → (∀ o ∈ σ.objs, o ∈ objs') →
      K ⟨.bits resW, res.setWidth resW⟩
        { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }
  | 16 =>
    ∃ z : Int, intRep a z σ.objs ∧
      K ⟨.bits resW, (if (0 : Int) ≤ z then 1#64 else 0#64).setWidth resW⟩ σ
  | 2 =>
    ∃ aVal : Nat, natRep a aVal σ.objs ∧
      let z := Int.negSucc aVal
      let tn := limbLenNat (aVal + 1)
      tn ≤ mpzMaxLimbs ∧
      (2 ^ 63 ≤ aVal →
        limbLenNat aVal + 1 ≤ σ.scrLimbs.length ∧
        σ.objs.length ≤ σ.st.workCap ∧ (∀ o ∈ σ.objs, o.Wf) ∧ lcnfHeapClosed σ.objs ∧
        (∀ o ∈ σ.objs, o.addr = a → o.rc = 1#32 → RcSound a σ.objs) ∧
        16 + 8 * tn ≤ σ.st.rem) ∧
      ((aVal < 2 ^ 63 ∧ z < -(2 ^ 62 : Int)) → canAllocBytes σ.st 24) ∧
      ∀ res st' scrLimbs' objs',
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
        intRep res z objs' →
        (∀ o ∈ σ.objs, o.addr ≠ a → ∃ o' ∈ objs', o'.addr = o.addr ∧ o'.tag = o.tag ∧
          o'.other = o.other ∧ o'.arrSize = o.arrSize ∧ o'.cap = o.cap ∧
          o'.limbs = o.limbs ∧ (o.Wf → o'.Wf)) →
        K ⟨.bits resW, res.setWidth resW⟩
          { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }
  | 3 =>
    ∃ z : Int, intRep a z σ.objs ∧
      (z ≠ 0 → limbLenNat z.natAbs ≤ σ.scrLimbs.length ∧
        ((-z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ -z) →
          canAllocBytes σ.st (16 + 8 * limbLenNat z.natAbs))) ∧
      ∀ res st' scrLimbs' objs',
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
        intRep res (-z) objs' → (∀ o ∈ σ.objs, o ∈ objs') →
        K ⟨.bits resW, res.setWidth resW⟩
          { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }
  | 9 =>
    ∃ z : Int, intRep a z σ.objs ∧
      (z ≠ 0 → limbLenNat z.natAbs ≤ σ.scrLimbs.length ∧
        (2 ^ 63 ≤ z.natAbs → canAllocBytes σ.st (16 + 8 * limbLenNat z.natAbs))) ∧
      ∀ res st' scrLimbs' objs',
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
        natRep res z.natAbs objs' → (∀ o ∈ σ.objs, o ∈ objs') →
        K ⟨.bits resW, res.setWidth resW⟩
          { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }
  | _ => False

/-- Semantics for `lcnf_int_op` add/sub/cmp group (`op ∈ {4,5,10,11,12}`). -/
@[expose] def HIntAddSubCmpWp (rt : BitVec 64) (code : Nat) (a b : BitVec 64) (resW : Nat)
    (K : HPost) (σ : HState) : Prop :=
  ∃ aVal bVal : Int,
    let na := limbLenNat aVal.natAbs
    let nb := limbLenNat bVal.natAbs
    intRep a aVal σ.objs ∧ intRep b bVal σ.objs ∧
    na + nb + max na nb + 1 ≤ σ.scrLimbs.length ∧
    code ∈ [4, 5, 10, 11, 12] ∧
    (code ∈ [4, 5] →
      let z := if code = 4 then aVal + bVal else aVal - bVal
      let tn := limbLenNat z.natAbs
      tn ≤ mpzMaxLimbs ∧
      ((z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes σ.st (16 + 8 * tn))) ∧
    ∀ res st' scrLimbs' objs',
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
      (if code = 4 then intRep res (aVal + bVal) objs' ∧ (∀ o ∈ σ.objs, o ∈ objs')
       else if code = 5 then intRep res (aVal - bVal) objs' ∧ (∀ o ∈ σ.objs, o ∈ objs')
       else if code = 10 then res = (if aVal = bVal then 1#64 else 0#64) ∧ objs' = σ.objs
       else if code = 11 then res = (if aVal < bVal then 1#64 else 0#64) ∧ objs' = σ.objs
       else res = (if aVal ≤ bVal then 1#64 else 0#64) ∧ objs' = σ.objs) →
      K ⟨.bits resW, res.setWidth resW⟩
        { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }

/-- Semantics for `lcnf_int_op` mul/div/mod group (`op ∈ {6,7,8,14,15}`). -/
@[expose] def HIntMulDivWp (rt : BitVec 64) (code : Nat) (a b : BitVec 64) (resW : Nat)
    (K : HPost) (σ : HState) : Prop :=
  ∃ aVal bVal : Int,
    let na := limbLenNat aVal.natAbs
    let nb := limbLenNat bVal.natAbs
    let z := intMulDivRes code aVal bVal
    let tn := limbLenNat z.natAbs
    intRep a aVal σ.objs ∧ intRep b bVal σ.objs ∧
    code ∈ [6, 7, 8, 14, 15] ∧
    2 * (na + nb) + max na nb + 2 ≤ σ.scrLimbs.length ∧
    tn ≤ mpzMaxLimbs ∧
    ((z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes σ.st (16 + 8 * tn)) ∧
    ∀ res st' scrLimbs' objs',
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scrLimbs' →
      intRep res z objs' → (∀ o ∈ σ.objs, o ∈ objs') →
      K ⟨.bits resW, res.setWidth resW⟩
        { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }

/-- Semantics for `Int64.*` primitives over `Int64PrimOp`. -/
@[expose] def HInt64PrimOpWp (rt : BitVec 64) (tag : Int64PrimOp) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match tag, as with
  | .fromNat, [wa] => HUintOfNatWp rt 64 wa false K σ
  | .decEq, [wa, wb] =>
    match wa.toBits? 64, wb.toBits? 64 with
    | some a, some b => K (Word.i8 (if a = b then 1#8 else 0#8)) σ
    | _, _ => False
  | .decLt, [wa, wb] =>
    match wa.toBits? 64, wb.toBits? 64 with
    | some a, some b => K (Word.i8 (if a.slt b then 1#8 else 0#8)) σ
    | _, _ => False
  | .decLe, [wa, wb] =>
    match wa.toBits? 64, wb.toBits? 64 with
    | some a, some b => K (Word.i8 (if a.sle b then 1#8 else 0#8)) σ
    | _, _ => False
  | .toInt, [wa] =>
    match wa.toBits? 64 with
    | some x =>
      if (x + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63) then
        K (Word.i64 ((x <<< 1) ||| 1#64)) σ
      else HIntConvWp rt 13 x 64 K σ
    | none => False
  | _, _ =>
    match tag.toUintOp?.bind (uintPureOp? 64 · as) with
    | some r => K r σ
    | none => False

/-- Semantics for `Int64.*` primitives (`Lower.int64Prim`). -/
@[expose] def HInt64PrimWp (rt : BitVec 64) (op : String) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match parseInt64Op? op with
  | some tag => HInt64PrimOpWp rt tag as K σ
  | none => False

/-- Semantics for `Int.*` primitives over `IntPrimOp`. -/
@[expose] def HIntPrimOpWp (rt : BitVec 64) (tag : IntPrimOp) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match tag, as with
  | .fromNat, [wa] | .natAbs, [wa] =>
    match wa.toBV64? with
    | some a =>
      if (a &&& 1#64) ≠ 0#64 ∧ (a >>> 63) = 0#64 then K (Word.i64 a) σ
      else HIntConvWp rt tag.opCode a 64 K σ
    | none => False
  | .add, [wa, wb] | .sub, [wa, wb] =>
    match wa.toBV64?, wb.toBV64? with
    | some a, some b =>
      let res := match tag with
        | .add => a.sshiftRight 1 + b.sshiftRight 1
        | _ => a.sshiftRight 1 - b.sshiftRight 1
      if ((a &&& b) &&& 1#64) ≠ 0#64 ∧
          (res + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63) then
        K (Word.i64 ((res <<< 1) ||| 1#64)) σ
      else HIntAddSubCmpWp rt tag.opCode a b 64 K σ
    | _, _ => False
  | .decEq, [wa, wb] | .decLt, [wa, wb] | .decLe, [wa, wb] =>
    match wa.toBV64?, wb.toBV64? with
    | some a, some b =>
      if ((a &&& b) &&& 1#64) ≠ 0#64 then
        let c := match tag with
          | .decEq => decide (a = b)
          | .decLt => a.slt b
          | _ => a.sle b
        K (Word.i8 (if c then 1#8 else 0#8)) σ
      else HIntAddSubCmpWp rt tag.opCode a b 8 K σ
    | _, _ => False
  | .negSucc, [wa] | .neg, [wa] =>
    match wa.toBV64? with
    | some a => HIntConvWp rt tag.opCode a 64 K σ
    | none => False
  | .decNonneg, [wa] =>
    match wa.toBV64? with
    | some a => HIntConvWp rt 16 a 8 K σ
    | none => False
  | .mul, [wa, wb] | .ediv, [wa, wb] | .emod, [wa, wb]
  | .tdiv, [wa, wb] | .tmod, [wa, wb] | .divExact, [wa, wb, _] =>
    match wa.toBV64?, wb.toBV64? with
    | some a, some b => HIntMulDivWp rt tag.opCode a b 64 K σ
    | _, _ => False
  | _, _ => False

/-- Semantics for `Int.*` primitives (`Lower.intPrim`). -/
@[expose] def HIntPrimWp (rt : BitVec 64) (op : String) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match parseIntOp? op with
  | some tag => HIntPrimOpWp rt tag as K σ
  | none => False

/-- Semantics for unboxed `lcnf_array_set(..., 1)` (`Array.uset`). -/
@[expose] def HArrayUsetWp (arr idx v : BitVec 64) (K : HPost) (σ : HState) : Prop :=
  ∃ (k : Nat) (hk : k < σ.objs.length),
    let arrObj := σ.objs[k]'hk
    arrObj.addr = arr ∧ ArrCanon arrObj ∧ arrObj.addr ∉ arrObj.fields ∧
    (∀ o ∈ σ.objs, o.Wf) ∧ lcnfHeapClosed σ.objs ∧
    if hlt : idx.toNat < arrObj.fields.length then
      let old := arrObj.fields[idx.toNat]'hlt
      (arrObj.rc ≠ 1#32 →
        canAllocBytes σ.st (arrAllocBytes arrObj.cap) ∧
        (∀ y ∈ σ.objs.eraseIdx k, 0 < y.rc.toInt →
          y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
      (arrObj.rc = 1#32 → old ≠ 0#64 → (old &&& 1#64) = 0#64 →
        let mid2 :=
          mkArrObj arr 1#32 arrObj.cap (arrObj.fields.set idx.toNat v) :: σ.objs.eraseIdx k
        ∀ o2 ∈ mid2, o2.addr = old → o2.rc = 1#32 →
          mid2.length ≤ σ.st.workCap ∧ lcnfHeapClosed mid2 ∧ RcSound old mid2) ∧
      (old ≠ 0#64 → (old &&& 1#64) = 0#64 → (v &&& 1#64) = 0#64 →
        ∃ vo ∈ σ.objs, vo.addr = v) ∧
      ∀ r st' objs',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        (arrObj.rc = 1#32 → r = arr) →
        ∀ (rObj : LcnfObj) (mid1 mid2 : List LcnfObj),
          rObj = mkArrObj r 1#32 arrObj.cap (arrObj.fields.set idx.toNat v) →
          (arrObj.rc = 1#32 → mid1 = σ.objs.eraseIdx k) →
          (arrObj.rc ≠ 1#32 →
            mid1 = (incChildrenObjs arrObj.fields (σ.objs.eraseIdx k)).insertIdx k
              (arrObj.withRc (decNonExclRc arrObj.rc))) →
          mid2 = rObj :: mid1 → DecObjRel old mid2 objs' →
          K (Word.i64 r) { σ with st := st', objs := objs' }
    else
      ((v ≠ 0#64 ∧ (v &&& 1#64) = 0#64) →
        ∃ vo ∈ σ.objs, vo.addr = v ∧
          (vo.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧ RcSound v σ.objs)) ∧
      ∀ st' objs', st'.PreservesMeta σ.st → st'.rem = σ.st.rem → DecObjRel v σ.objs objs' →
        K (Word.i64 arr) { σ with st := st', objs := objs' }

/-- Factored `Array.mk` WP body. -/
@[expose] def hArrMkBody (wlist : Word) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match wlist.toBV64? with
  | none => False
  | some list =>
    ∃ elems, IsListInHeap σ.objs list elems ∧
      (∀ o ∈ σ.objs, o.Wf) ∧
      (∀ v ∈ elems, v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = v) ∧
      if arrMaxCap < elems.length then X panicCapCode σ
      else
        let objs1 := incElemsList elems σ.objs
        (list ≠ 1#64 →
          ∃ o ∈ objs1, o.addr = list ∧
            (o.rc = 1#32 → objs1.length ≤ σ.st.workCap ∧
              lcnfHeapClosed objs1 ∧ RcSound list objs1)) ∧
        canAllocBytes σ.st (arrAllocBytes elems.length) ∧
        ∀ arr st' objs',
          arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let arrObj := mkArrObj arr 1#32 elems.length elems
          ArrCanon arrObj → DecObjRel list objs1 objs' →
          K (Word.i64 arr) { σ with st := st', objs := arrObj :: objs' }

/-- Factored `Array.toList` WP body. -/
@[expose] def hArrToListBody (wa : Word) (K : HPost) (σ : HState) : Prop :=
  match wa.toBV64? with
  | none => False
  | some arr =>
    ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
      (∀ o ∈ σ.objs, o.Wf) ∧
      (∀ v ∈ arrObj.fields, v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = v) ∧
      let objs1 := incElemsList arrObj.fields.reverse σ.objs
      (∃ o ∈ objs1, o.addr = arr ∧
        (o.rc = 1#32 → objs1.length ≤ σ.st.workCap ∧
          lcnfHeapClosed objs1 ∧ RcSound arr objs1)) ∧
      24 * arrObj.fields.length ≤ σ.st.rem ∧
      ∀ res st' resObjs objs',
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        ExclListMem res arrObj.fields resObjs → DecObjRel arr objs1 objs' →
        K (Word.i64 res) { σ with st := st', objs := resObjs ++ objs' }

/-- Factored `Array.replicate` WP body. -/
@[expose] def hArrReplicateBody (wn wv : Word) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match wn.toBV64?, wv.toBV64? with
  | none, _ | _, none => False
  | some n, some v =>
    if (n &&& 1#64) = 0#64 ∨ arrMaxCap < (n >>> 1).toNat then X panicCapCode σ
    else
      let cnt := (n >>> 1).toNat
      canAllocBytes σ.st (arrAllocBytes cnt) ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (cnt = 0 ∧ v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 →
        ∃ o ∈ σ.objs, o.addr = v ∧
          (o.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
            lcnfHeapClosed σ.objs ∧ RcSound v σ.objs)) ∧
      (1 < cnt ∧ v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 →
        ∃ o ∈ σ.objs, o.addr = v ∧
          (o.rc ≠ 0#32 ∧ 2147483647 - o.rc.toNat < cnt - 1 →
            σ.objs.length ≤ σ.st.workCap ∧ lcnfHeapClosed σ.objs)) ∧
      ∀ arr st' objs',
        arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        let arrObj := mkArrObj arr 1#32 cnt (List.replicate cnt v)
        ArrCanon arrObj →
        (cnt = 0 → DecObjRel v σ.objs objs') →
        (cnt = 1 → objs' = σ.objs) →
        (1 < cnt →
          if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then objs' = σ.objs
          else ∃ o ∈ σ.objs, o.addr = v ∧
            if o.rc = 0#32 ∨ o.rc.toNat + (cnt - 1) ≤ 2147483647 then
              objs' = addRcObjList v (cnt - 1) σ.objs
            else MarkPersistRel v σ.objs objs') →
        K (Word.i64 arr) { σ with st := st', objs := arrObj :: objs' }

/-- Factored `Array.pop` WP body. -/
@[expose] def hArrPopBody (wa : Word) (K : HPost) (σ : HState) : Prop :=
  match wa.toBV64? with
  | none => False
  | some arr =>
    ∃ (k : Nat) (hk : k < σ.objs.length),
      let arrObj := σ.objs[k]'hk
      arrObj.addr = arr ∧ ArrCanon arrObj ∧ arrObj.addr ∉ arrObj.fields ∧
      (∀ o ∈ σ.objs, o.Wf) ∧ lcnfHeapClosed σ.objs ∧
      (arrObj.rc ≠ 1#32 →
        canAllocBytes σ.st (arrAllocBytes arrObj.cap) ∧
        (∀ y ∈ σ.objs.eraseIdx k, 0 < y.rc.toInt →
          y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
      (∀ hpos : 0 < arrObj.fields.length,
        let old := arrObj.fields[arrObj.fields.length - 1]
        arrObj.rc = 1#32 → old ≠ 0#64 → (old &&& 1#64) = 0#64 →
          let mid2 := mkArrObj arr 1#32 arrObj.cap arrObj.fields.dropLast :: σ.objs.eraseIdx k
          ∀ o2 ∈ mid2, o2.addr = old → o2.rc = 1#32 →
            mid2.length ≤ σ.st.workCap ∧ lcnfHeapClosed mid2 ∧ RcSound old mid2) ∧
      ∀ r st' objs',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        (arrObj.rc = 1#32 → r = arr) →
        ∀ (rObj : LcnfObj) (mid1 mid2 : List LcnfObj),
          rObj = mkArrObj r 1#32 arrObj.cap arrObj.fields.dropLast →
          (arrObj.rc = 1#32 → mid1 = σ.objs.eraseIdx k) →
          (arrObj.rc ≠ 1#32 →
            mid1 = (incChildrenObjs arrObj.fields (σ.objs.eraseIdx k)).insertIdx k
              (arrObj.withRc (decNonExclRc arrObj.rc))) →
          mid2 = rObj :: mid1 →
          (if _ : 0 < arrObj.fields.length then
            DecObjRel (arrObj.fields[arrObj.fields.length - 1]) mid2 objs'
          else objs' = mid2) →
          K (Word.i64 r) { σ with st := st', objs := objs' }

/-- Factored `Array.swap` / `Array.swapIfInBounds` WP body. -/
@[expose] def hArrSwapBody (checkBounds : Bool) (wa wi wj : Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match wa.toBV64?, wi.toBV64?, wj.toBV64? with
  | some arr, some i, some j =>
    ∃ (k : Nat) (hk : k < σ.objs.length),
      let arrObj := σ.objs[k]'hk
      let childObjs := σ.objs.eraseIdx k
      arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
      let ui := (i >>> 1).toNat
      let uj := (j >>> 1).toNat
      if hi : (i &&& 1#64) ≠ 0#64 ∧ (j &&& 1#64) ≠ 0#64 ∧
          ui < arrObj.fields.length ∧ uj < arrObj.fields.length then
        (arrObj.rc ≠ 1#32 →
          canAllocBytes σ.st (arrAllocBytes arrObj.cap) ∧
          (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
          (∀ y ∈ childObjs, 0 < y.rc.toInt →
            y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
        ∀ r st' childObjs',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          (arrObj.rc = 1#32 → r = arr ∧ st' = σ.st) →
          let vi := arrObj.fields[ui]'hi.2.2.1
          let vj := arrObj.fields[uj]'hi.2.2.2
          let rObj := mkArrObj r 1#32 arrObj.cap ((arrObj.fields.set ui vj).set uj vi)
          ArrCanon rObj →
          (arrObj.rc = 1#32 → childObjs' = childObjs) →
          (arrObj.rc ≠ 1#32 → childObjs' = incChildrenObjs arrObj.fields childObjs) →
          let objs' :=
            if arrObj.rc = 1#32 then rObj :: childObjs'
            else rObj :: arrObj.withRc (decNonExclRc arrObj.rc) :: childObjs'
          K (Word.i64 r) { σ with st := st', objs := objs' }
      else if checkBounds then K (Word.i64 arr) σ
      else X panicOobCode σ
  | _, _, _ => False

/-- Extended `Array.*` operations over `ArrayPrimOp`. -/
@[expose] def HArrayPrimExtOpWp (tag : ArrayPrimOp) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match tag, as with
  | .mk, [_, wlist] => hArrMkBody wlist K X σ
  | .toList, [_, wa] => hArrToListBody wa K σ
  | .replicate, [_, wn, wv] => hArrReplicateBody wn wv K X σ
  | .get, [_, wa, wi, _] =>
    HArrayPrimOpWp .getBang [Word.i64 1#64, Word.i64 1#64, wa, wi] K X σ
  | .getBorrowed, [_, wa, wi, _] =>
    HArrayPrimOpWp .getBangBorrowed [Word.i64 1#64, Word.i64 1#64, wa, wi] K X σ
  | .uget, [_, wa, wi, _] =>
    match wa.toBV64?, wi.toBV64? with
    | some arr, some idx =>
      ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
        if h : idx.toNat < arrObj.fields.length then
          let ret := arrObj.fields[idx.toNat]'h
          ((ret ≠ 0#64 ∧ (ret &&& 1#64) = 0#64) → ∃ o ∈ σ.objs, o.addr = ret) ∧
          let objs' :=
            if ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then σ.objs
            else σ.objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o
          K (Word.i64 ret) { σ with objs := objs' }
        else X panicOobCode σ
    | _, _ => False
  | .ugetBorrowed, [_, wa, wi, _] =>
    match wa.toBV64?, wi.toBV64? with
    | some arr, some idx =>
      ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
        if h : idx.toNat < arrObj.fields.length then K (Word.i64 (arrObj.fields[idx.toNat]'h)) σ
        else X panicOobCode σ
    | _, _ => False
  | .uset, [_, wa, wi, wv, _] =>
    match wa.toBV64?, wi.toBV64?, wv.toBV64? with
    | some arr, some idx, some v => HArrayUsetWp arr idx v K σ
    | _, _, _ => False
  | .pop, [_, wa] => hArrPopBody wa K σ
  | .swap, [_, wa, wi, wj, _, _] => hArrSwapBody false wa wi wj K X σ
  | .swapIfInBounds, [_, wa, wi, wj] => hArrSwapBody true wa wi wj K X σ
  | _, _ => False

/-- Extended `Array.*` operations beyond the initial `HArrayPrimWp` set. -/
@[expose] def HArrayPrimExtWp (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match parseArrayOp? op with
  | some tag => HArrayPrimExtOpWp tag as K X σ
  | none => False

/-- Factored `ByteArray.mk` WP body. -/
@[expose] def hBaMkBody (wa : Word) (K : HPost) (σ : HState) : Prop :=
  match wa.toBV64? with
  | none => False
  | some arr =>
    ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
      (∀ f ∈ arrObj.fields, (f &&& 1#64) = 1#64) ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (arrObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
        lcnfHeapClosed σ.objs ∧ RcSound arr σ.objs) ∧
      canAllocBytes σ.st (baAllocBytes arrObj.fields.length) ∧
      ∀ ba st' objs',
        ba ≠ 0#64 → ba.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        let data := arrObj.fields.map fun elem => UInt8.ofNat (elem >>> 1#64).toNat
        let baObj := mkBaObj ba 1#32 arrObj.fields.length data
        BaCanon baObj → DecObjRel arr σ.objs objs' →
        K (Word.i64 ba) { σ with st := st', objs := baObj :: objs' }

/-- Factored `ByteArray.data` WP body. -/
@[expose] def hBaDataBody (wba : Word) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match wba.toBV64? with
  | none => False
  | some ba =>
    ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (baObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
        lcnfHeapClosed σ.objs ∧ RcSound ba σ.objs) ∧
      let n := baObj.scalarData.length
      if arrMaxCap < n then X panicCapCode σ
      else
        canAllocBytes σ.st (arrAllocBytes n) ∧
        ∀ arr st' objs',
          arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let elems := baObj.scalarData.map fun b => boxNat b.toNat
          let arrObj := mkArrObj arr 1#32 n elems
          ArrCanon arrObj → DecObjRel ba σ.objs objs' →
          K (Word.i64 arr) { σ with st := st', objs := arrObj :: objs' }

/-- Factored `ByteArray.set!` / `set` / `uset` WP body. -/
@[expose] def hBaSetBody (unboxed : BitVec 64) (wba wi wb : Word)
    (K : HPost) (σ : HState) : Prop :=
  match wba.toBV64?, wi.toBV64?, wb.toBits? 8 with
  | some ba, some idx, some b =>
    ∃ (k : Nat) (hk : k < σ.objs.length),
      let baObj := σ.objs[k]'hk
      baObj.addr = ba ∧ BaCanon baObj ∧
      let iNat :=
        if unboxed ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else baObj.arrSize
      if iNat ≥ baObj.arrSize then K (Word.i64 ba) σ
      else
        (baObj.rc ≠ 1#32 → canAllocBytes σ.st (baAllocBytes baObj.cap)) ∧
        ∀ r st',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          (baObj.rc = 1#32 → r = ba ∧ st' = σ.st) →
          let rObj := mkBaObj r 1#32 baObj.cap (baObj.scalarData.set iNat (UInt8.ofNat b.toNat))
          BaCanon rObj →
          let objs' :=
            if baObj.rc = 1#32 then σ.objs.set k rObj
            else rObj :: σ.objs.set k (baObj.withRc (decNonExclRc baObj.rc))
          K (Word.i64 r) { σ with st := st', objs := objs' }
  | _, _, _ => False

/-- Extended `ByteArray.*` operations over `ByteArrayPrimOp`. -/
@[expose] def HByteArrayPrimExtOpWp (tag : ByteArrayPrimOp) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match tag, as with
  | .empty, [] =>
    if σ.st.hdr.s_ba_empty ≠ 0#64 then K (Word.i64 σ.st.hdr.s_ba_empty) σ
    else
      1 ≤ σ.st.workCap ∧ canAllocBytes σ.st 24 ∧
      ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMetaExceptBaEmpty σ.st → st'.rem ≤ σ.st.rem → st'.hdr.s_ba_empty = p →
        K (Word.i64 p) { σ with st := st', objs := mkBaObj p 0#32 0 [] :: σ.objs }
  | .emptyWithCapacity, [wc] =>
    match wc.toBV64? with
    | none => False
    | some cap =>
      let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
      if c ≤ baMaxCap then
        canAllocBytes σ.st (baAllocBytes c) ∧
        ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let baObj := mkBaObj p 1#32 c []
          BaCanon baObj → K (Word.i64 p) { σ with st := st', objs := baObj :: σ.objs }
      else X panicCapCode σ
  | .mk, [wa] => hBaMkBody wa K σ
  | .data, [wba] => hBaDataBody wba K X σ
  | .uget, [wba, wi, _] =>
    match wba.toBV64?, wi.toBV64? with
    | some ba, some idx => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
        K (Word.i8 ((baGetVal baObj.scalarData idx 1#64).setWidth 8)) σ
    | _, _ => False
  | .setBang, [wba, wi, wb] | .set, [wba, wi, wb, _] => hBaSetBody 0#64 wba wi wb K σ
  | .uset, [wba, wi, wb, _] => hBaSetBody 1#64 wba wi wb K σ
  | .decEq, [wa, wb] | .decidableLT, [wa, wb] | .compare, [wa, wb] =>
    let code : BitVec 64 := match tag with
      | .decidableLT => 1#64 | .compare => 2#64 | _ => 0#64
    match wa.toBV64?, wb.toBV64? with
    | some a, some b =>
      ∃ aObj ∈ σ.objs, ∃ bObj ∈ σ.objs,
        aObj.addr = a ∧ bObj.addr = b ∧ BaCanon aObj ∧ BaCanon bObj ∧
        K (Word.i8 ((baCmpOpVal code a b aObj.scalarData bObj.scalarData).setWidth 8)) σ
    | _, _ => False
  | _, _ => False

/-- Extended `ByteArray.*` operations beyond the initial `HByteArrayPrimWp` set. -/
@[expose] def HByteArrayPrimExtWp (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match parseByteArrayOp? op with
  | some tag => HByteArrayPrimExtOpWp tag as K X σ
  | none => False

/-- Shared `String.Pos.Raw.*` / cursor WP body factored to avoid 22× `let` zeta-expansion. -/
@[expose] def hStrPosOpBody (op : BitVec 64) (rw : Nat) (ws wi we : Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match ws.toBV64?, wi.toBV64?, we.toBV64? with
  | some s, some idxV, some endV =>
    ∃ (k : Nat) (hk : k < σ.objs.length),
      let sObj := σ.objs[k]'hk
      let objs := σ.objs.eraseIdx k
      sObj.addr = s ∧ StrCanon sObj ∧ (∀ o ∈ objs, o.Wf) ∧
      let bs := strPayload sObj
      if op = 3#64 then
        let range := strPosExtractRange bs idxV endV
        let b := range.1
        let e := range.2
        let sub := if b < e then (bs.take e).drop b else []
        let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
        canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
        ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
          StrCanon rObj →
          K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
      else if op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64) then
        let nextK (newLimbs : List (BitVec 64)) : Prop :=
          if 33554429 < newLimbs.length then X panicCapCode σ
          else
            canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
            ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
              st'.rem ≤ σ.st.rem →
              let rObj := mkMpzObj r 1#32 newLimbs
              MpzCanon rObj →
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
        if (idxV &&& 1#64) = 0#64 then
          ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
            nextK (mpzLimbsSucc (iObj.limbs.take iObj.arrSize))
        else
          nextK [0x8000000000000000#64]
      else
        K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ
  | _, _, _ => False

/-- Factored `String.toListImpl` / `String.data` WP body. -/
@[expose] def hStrToListBody (ws : Word) (K : HPost) (σ : HState) : Prop :=
  match ws.toBV64? with
  | none => False
  | some s =>
    ∃ sObj ∈ σ.objs, sObj.addr = s ∧ StrCanon sObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (sObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧ lcnfHeapClosed σ.objs ∧
        RcSound s σ.objs) ∧
      let cps := utf8DecodeFrom (strPayload sObj) 0
      24 * cps.length ≤ σ.st.rem ∧
      ∀ res st' resObjs objs',
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        ExclListMem res cps resObjs → DecObjRel s σ.objs objs' →
        K (Word.i64 res) { σ with st := st', objs := resObjs ++ objs' }

/-- Factored `String.ofList` / `String.mk` WP body. -/
@[expose] def hStrOfListBody (wcs : Word) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match wcs.toBV64? with
  | none => False
  | some cs =>
    ∃ cps, IsListInHeap σ.objs cs cps ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (cs ≠ 1#64 → ∃ o ∈ σ.objs, o.addr = cs ∧
        (o.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
          lcnfHeapClosed σ.objs ∧ RcSound cs σ.objs)) ∧
      let bs := utf8EncodeList cps
      if strMaxCap ≤ bs.length then X panicCapCode σ
      else
        canAllocBytes σ.st (strAllocBytes (bs.length + 1)) ∧
        ∀ r st' objs',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let rObj := mkStrObj r 1#32 (bs.length + 1) bs (cps.length % 2 ^ 64)
          StrCanon rObj → DecObjRel cs σ.objs objs' →
          K (Word.i64 r) { σ with st := st', objs := rObj :: objs' }

/-- Factored `String.push` WP body. -/
@[expose] def hStrPushBody (ws wc : Word) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match ws.toBV64?, wc.toBits? 32 with
  | some s, some c =>
    ∃ (k : Nat) (hk : k < σ.objs.length),
      let sObj := σ.objs[k]'hk
      sObj.addr = s ∧ StrCanon sObj ∧
      let bs := strPayload sObj ++ utf8EncodeBytes c.toNat
      if strMaxCap ≤ bs.length then X panicCapCode σ
      else
        let inPlace := sObj.rc = 1#32 ∧ bs.length + 1 ≤ sObj.cap
        let newCap := if inPlace then sObj.cap else strGrowCap sObj.rc sObj.cap (bs.length + 1)
        (¬ inPlace → canAllocBytes σ.st (strAllocBytes newCap) ∧
          (sObj.rc = 1#32 → 1 ≤ σ.st.workCap)) ∧
        ∀ r st',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          (inPlace → r = s ∧ st' = σ.st) →
          let rObj := mkStrObj r 1#32 newCap bs ((sObj.strLen + 1) % 2 ^ 64)
          StrCanon rObj →
          let objs' :=
            if sObj.rc = 1#32 then σ.objs.set k rObj
            else rObj :: σ.objs.set k (sObj.withRc (decNonExclRc sObj.rc))
          K (Word.i64 r) { σ with st := st', objs := objs' }
  | _, _ => False

/-- Factored `String.compare` WP body. -/
@[expose] def hStrCompareBody (w1 w2 : Word) (K : HPost) (σ : HState) : Prop :=
  match w1.toBV64?, w2.toBV64? with
  | some s1, some s2 =>
    if s1 = s2 then K (Word.i8 ((strCmpOpVal 2#64 [] []).setWidth 8)) σ
    else ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
      ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
        K (Word.i8 ((strCmpOpVal 2#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)) σ
  | _, _ => False

/-- Compact dispatch tag for `HStringPrimExtWp` (avoids 30-arm `_sparseCasesOn` bloat). -/
inductive HStrExtKind where
  | toList | ofList | push | compare
  | posGet2 | posGet3 | posNext2 | posNext3 | posAtEnd | posIsValid | posExtract | posUtf8Byte

/-- Classifier from `String.*` name segments to `HStrExtKind`. -/
@[expose] def hStrExtKind? (parts : List String) : Option HStrExtKind :=
  if parts == ["toListImpl"] || parts == ["data"] then some .toList
  else if parts == ["ofList"] || parts == ["mk"] then some .ofList
  else if parts == ["push"] then some .push
  else if parts == ["compare"] then some .compare
  else if parts == ["get"] || parts == ["get!"] || parts == ["Internal", "get"] ||
      parts == ["Pos", "Raw", "get"] || parts == ["Pos", "Raw", "get!"] then some .posGet2
  else if parts == ["get'"] || parts == ["decodeChar"] ||
      parts == ["Pos", "Raw", "get'"] then some .posGet3
  else if parts == ["next"] || parts == ["Internal", "next"] ||
      parts == ["Pos", "Raw", "next"] then some .posNext2
  else if parts == ["Pos", "next"] || parts == ["Pos", "Raw", "next'"] then some .posNext3
  else if parts == ["atEnd"] || parts == ["Internal", "atEnd"] ||
      parts == ["Pos", "Raw", "atEnd"] then some .posAtEnd
  else if parts == ["Pos", "Raw", "isValid"] then some .posIsValid
  else if parts == ["extract"] || parts == ["Internal", "extract"] ||
      parts == ["Pos", "Raw", "extract"] then some .posExtract
  else if parts == ["getUTF8Byte"] || parts == ["getUtf8Byte"] ||
      parts == ["Internal", "getUTF8Byte"] then some .posUtf8Byte
  else none

/-- Extended `String.*` and `String.Pos.Raw.*` operations beyond `HStringPrimWp`. -/
@[expose] def HStringPrimExtWp (parts : List String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match hStrExtKind? parts, as with
  | some .toList, [ws] => hStrToListBody ws K σ
  | some .ofList, [wcs] => hStrOfListBody wcs K X σ
  | some .push, [ws, wc] => hStrPushBody ws wc K X σ
  | some .compare, [w1, w2] => hStrCompareBody w1 w2 K σ
  | some .posGet2, [ws, wi] | some .posGet3, [ws, wi, _] =>
    hStrPosOpBody 0#64 32 ws wi (Word.i64 0#64) K X σ
  | some .posNext2, [ws, wi] | some .posNext3, [ws, wi, _] =>
    hStrPosOpBody 1#64 64 ws wi (Word.i64 0#64) K X σ
  | some .posAtEnd, [ws, wi] => hStrPosOpBody 2#64 8 ws wi (Word.i64 0#64) K X σ
  | some .posIsValid, [ws, wi] => hStrPosOpBody 5#64 8 ws wi (Word.i64 0#64) K X σ
  | some .posExtract, [ws, wb, we] => hStrPosOpBody 3#64 64 ws wb we K X σ
  | some .posUtf8Byte, [ws, wi, _] => hStrPosOpBody 4#64 8 ws wi (Word.i64 0#64) K X σ
  | _, _ => False

/-- Top-level dispatch for built-in primitives (`Lower.externPrim`) at Tier H. -/
@[expose] def HPrim.wp (rt : BitVec 64) (name : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match classifyPrimParts (splitDot name) with
  | some (.nat op) => HNatPrimWp rt op as K X σ
  | some (.array op) => HArrayPrimWp op as K X σ ∨ HArrayPrimExtWp op as K X σ
  | some (.string rest) => HStringPrimWp rest as K X σ ∨ HStringPrimExtWp rest as K X σ
  | some (.byteArray op) => HByteArrayPrimWp op as K X σ ∨ HByteArrayPrimExtWp op as K X σ
  | some (.char op) => HCharPrimWp rt op as K σ
  | some (.int op) => HIntPrimWp rt op as K σ
  | some (.int64 op) => HInt64PrimWp rt op as K σ
  | some .getNumBits => K (Word.i64 (BitVec.ofNat 64 (2 * 64 + 1))) σ
  | some .getObjTagNat =>
    let wx? : Option Word := match as with | [_, w] => some w | [w] => some w | _ => none
    match wx?.bind Word.toBV64? with
    | some x =>
      if (x &&& 1#64) ≠ 0#64 then K (Word.i64 x) σ
      else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
        K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
    | none => False
  | some .outOfBounds =>
    match as with
    | [w] =>
      match w.toBV64? with
      | none => False
      | some v =>
        (v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = v ∧ o.Wf) ∧
        let objs' :=
          if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then σ.objs
          else σ.objs.map fun o => if o.addr = v then o.withRc (incRcVal o.rc) else o
        K w { σ with objs := objs' }
    | _ => False
  | some (.uint w op) =>
    if op == "repr" then
      match as with
      | [wa] =>
        HUintPrimWp rt w "toNat" [wa]
          (fun nw σ1 =>
            match nw.toBV64? with | some n => HNatReprFastWp n K X σ1 | none => False) σ
      | _ => False
    else HUintPrimWp rt w op as K σ
  | some (.float _) | none => False


end LeanQbe.T.LeanLCNF.Sem
