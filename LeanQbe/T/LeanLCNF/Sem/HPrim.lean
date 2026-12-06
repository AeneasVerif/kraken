module

public import LeanQbe.T.LeanLCNF.Sem.HBase

/-!
# Tier-H Built-in Primitive Semantics (`HPrim`)

Aligned with `Lower.externPrim`: covers `Nat.*` (tagged-fixnum inline fast paths + `lcnf_nat_slow`
/ `lcnf_nat_to_str`), `UIntN.*`/`USize.*`, `String.*`, `Array.*`, `ByteArray.*`, `getObjTagNat`,
`System.Platform.getNumBits`, and `outOfBounds._redArg`, together with `HPrim.wp_mono` and
`HNatPrimWp_add_fast`.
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
  match splitDot name with
  | ["Nat", _] | ["Array", _] | ["ByteArray", _] | ["Float", _]
  | ["Char", _] | ["Int", _] | ["Int64", _] | ["getObjTagNat"]
  | ["System", "Platform", "getNumBits"] | ["outOfBounds", "_redArg"] => true
  | "String" :: _ => true
  | [ty, _] => (uintWidth? ty).isSome
  | _ => false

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

/-- Pure inline tagged-fixnum fast-path evaluator for binary `Nat` primitives (`none` ⇒ slow path).
-/
@[expose] def natBinFast? (op : String) (a b : BitVec 64) : Option Word :=
  if ((a &&& b) &&& 1#64) == 0#64 then none
  else
    let x := (a >>> 1).toNat
    let y := (b >>> 1).toNat
    match op with
    | "add" =>
      let r := (a - 1#64) + b
      if !(r < b) then some (Word.i64 r) else none
    | "sub" => some (Word.i64 (if a < b then 1#64 else (a - b) + 1#64))
    | "mul" =>
      if x * y < 2 ^ 63 then some (Word.i64 (BitVec.ofNat 64 (2 * (x * y) + 1))) else none
    | "div" =>
      some (Word.i64 (if y = 0 then 1#64 else BitVec.ofNat 64 (2 * (x / y) + 1)))
    | "mod" =>
      some (Word.i64 (if y = 0 then a else BitVec.ofNat 64 (2 * (x % y) + 1)))
    | "decEq" | "beq" => some (Word.i8 (if a = b then 1#8 else 0#8))
    | "decLt" | "blt" => some (Word.i8 (if a < b then 1#8 else 0#8))
    | "decLe" | "ble" => some (Word.i8 (if a ≤ b then 1#8 else 0#8))
    | "shiftRight" =>
      some (Word.i64 (if y < 63 then (((a >>> (y + 1)) <<< 1) ||| 1#64) else 1#64))
    | "land" => some (Word.i64 (a &&& b))
    | "lor" => some (Word.i64 (a ||| b))
    | "xor" => some (Word.i64 ((a ^^^ b) ||| 1#64))
    | "shiftLeft" =>
      if y < 63 && x <<< y < 2 ^ 63 then
        some (Word.i64 (BitVec.ofNat 64 (2 * (x <<< y) + 1)))
      else none
    | _ => none

/-- Metadata for binary `Nat` ops handled by `natBinFast?` + `lcnf_nat_slow`. -/
@[expose] def natBinSlowInfo? : String → Option (Nat × Nat × Bool)
  | "add" => some (1, 64, false) | "sub" => some (2, 64, false)
  | "mul" => some (3, 64, false) | "div" => some (4, 64, false)
  | "mod" => some (5, 64, false)
  | "decEq" | "beq" => some (6, 8, false)
  | "decLt" | "blt" => some (7, 8, false)
  | "decLe" | "ble" => some (8, 8, false)
  | "shiftRight" => some (9, 64, true)
  | "land" => some (10, 64, true) | "lor" => some (11, 64, true)
  | "xor" => some (12, 64, true) | "shiftLeft" => some (15, 64, true)
  | _ => none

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

/-- Inline tagged-fixnum fast path + `lcnf_nat_slow` / `lcnf_nat_to_str` slow path for `Nat.*`. -/
@[expose] def HNatPrimWp (rt : BitVec 64) (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match natBinSlowInfo? op, as with
  | some (code, resW, isBits), [wa, wb] =>
    match wa.toBV64?, wb.toBV64? with
    | some a, some b =>
      match natBinFast? op a b with
      | some w => K w σ
      | none =>
        if isBits then HNatBitsSlowWp rt code a b resW K σ
        else HNatArithSlowWp rt code a b resW K σ
    | _, _ => False
  | none, _ =>
    match op, as with
    | "pred", [wa] =>
      match wa.toBV64? with
      | some a =>
        if (a &&& 1#64) != 0#64 then
          K (Word.i64 (if a = 1#64 then 1#64 else a - 2#64)) σ
        else HNatArithSlowWp rt 17 a 1#64 64 K σ
      | none => False
    | "pow", [wa, wb] =>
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
    | "gcd", [wa, wb] =>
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
    | "log2", [wa] =>
      match wa.toBV64? with
      | some a => HNatBitsSlowWp rt 19 a 1#64 64 K σ
      | none => False
    | "reprFast", [wn] =>
      match wn.toBV64? with
      | some n => HNatReprFastWp n K X σ
      | none => False
    | _, _ => False
  | _, _ => False

/-! ## 2. `UIntN.*`, `String.*`, `Array.*`, and `ByteArray.*` Semantics -/

/-- Pure bitvector evaluator for `UIntN.*` / `USize.*` arithmetic, comparisons, and casts. -/
@[expose] def uintPure? (w : Nat) (op : String) (as : List Word) : Option Word :=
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
  match op with
  | "add" => bin (· + ·) | "sub" => bin (· - ·) | "mul" => bin (· * ·)
  | "land" => bin (· &&& ·) | "lor" => bin (· ||| ·) | "xor" => bin (· ^^^ ·)
  | "shiftLeft" => bin fun a b => a <<< (b &&& BitVec.ofNat w (w - 1))
  | "shiftRight" => bin fun a b => a >>> (b &&& BitVec.ofNat w (w - 1))
  | "div" => bin fun a b => if b = 0 then 0 else a / b
  | "mod" => bin fun a b => if b = 0 then a else a % b
  | "complement" => un fun a => ⟨.bits w, ~~~a⟩
  | "neg" => un fun a => ⟨.bits w, -a⟩
  | "decEq" | "beq" => cmp (· == ·)
  | "decLt" | "blt" => cmp (fun a b => decide (a < b))
  | "decLe" | "ble" => cmp (fun a b => decide (a ≤ b))
  | "toUInt8" => un fun a => Word.i8 (a.setWidth 8)
  | "toUInt16" => un fun a => Word.i16 (a.setWidth 16)
  | "toUInt32" => un fun a => Word.i32 (a.setWidth 32)
  | "toUInt64" | "toUSize" => un fun a => Word.i64 (a.setWidth 64)
  | _ => none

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

/-- Inline/runtime `String.*` semantics over `HState`. -/
@[expose] def HStringPrimWp (parts : List String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match parts, as with
  | ["length"], [ws] | ["Internal", "length"], [ws] =>
    match ws.toBV64? with
    | some s => ∃ sObj ∈ σ.objs, sObj.addr = s ∧ StrCanon sObj ∧
        K (Word.i64 ((BitVec.ofNat 64 sObj.strLen <<< 1) ||| 1#64)) σ
    | none => False
  | ["utf8ByteSize"], [ws] =>
    match ws.toBV64? with
    | some s => ∃ sObj ∈ σ.objs, sObj.addr = s ∧ StrCanon sObj ∧
        K (Word.i64 ((BitVec.ofNat 64 (sObj.arrSize - 1) <<< 1) ||| 1#64)) σ
    | none => False
  | ["propagateMark"], [_, w] => w.1 = i64 ∧ K w σ
  | ["append"], [w1, w2] | ["Internal", "append"], [w1, w2] =>
    match w1.toBV64?, w2.toBV64? with
    | some s1, some s2 => HStringAppendWp s1 s2 K X σ
    | _, _ => False
  | ["decEq"], [w1, w2] =>
    match w1.toBV64?, w2.toBV64? with
    | some s1, some s2 =>
      if s1 = s2 then K (Word.i8 1#8) σ
      else ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
        ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
          K (Word.i8 ((strCmpOpVal 0#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)) σ
    | _, _ => False
  | ["decidableLT"], [w1, w2] =>
    match w1.toBV64?, w2.toBV64? with
    | some s1, some s2 =>
      if s1 = s2 then K (Word.i8 0#8) σ
      else ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
        ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
          K (Word.i8 ((strCmpOpVal 1#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)) σ
    | _, _ => False
  | _, _ => False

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

/-- Inline/runtime `Array.*` semantics over `HState`. -/
@[expose] def HArrayPrimWp (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match op, as with
  | "size", [_, wa] =>
    match wa.toBV64? with
    | some arr => ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
        K (Word.i64 ((BitVec.ofNat 64 arrObj.fields.length <<< 1) ||| 1#64)) σ
    | none => False
  | "usize", [_, wa] =>
    match wa.toBV64? with
    | some arr => ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
        K (Word.i64 (BitVec.ofNat 64 arrObj.fields.length)) σ
    | none => False
  | "propagateMark", [_, _, _, ys] => ys.1 = i64 ∧ K ys σ
  | "empty", [_] =>
    canAllocBytes σ.st (arrAllocBytes 0) ∧
    ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
      let arrObj := mkArrObj p 1#32 0 []
      ArrCanon arrObj → K (Word.i64 p) { σ with st := st', objs := arrObj :: σ.objs }
  | "mkEmpty", [_, wc] | "emptyWithCapacity", [_, wc] =>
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
  | "push", [_, wa, wv] =>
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
  | "get!Internal", [_, wdv, wa, wi] =>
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
  | "get!InternalBorrowed", [_, wdv, wa, wi] =>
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
  | "set!", [_, wa, wi, wv] | "set", [_, wa, wi, wv, _] =>
    match wa.toBV64?, wi.toBV64?, wv.toBV64? with
    | some arr, some idx, some v => HArraySetWp arr idx v K σ
    | _, _, _ => False
  | _, _ => False

/-- Inline/runtime `ByteArray.*` semantics over `HState`. -/
@[expose] def HByteArrayPrimWp (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match op, as with
  | "size", [wba] =>
    match wba.toBV64? with
    | some ba => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
        K (Word.i64 ((BitVec.ofNat 64 baObj.arrSize <<< 1) ||| 1#64)) σ
    | none => False
  | "usize", [wba] =>
    match wba.toBV64? with
    | some ba => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
        K (Word.i64 (BitVec.ofNat 64 baObj.arrSize)) σ
    | none => False
  | "propagateMark", [_, b] => b.1 = i64 ∧ K b σ
  | "get!", [wba, wi] | "get", [wba, wi, _] =>
    match wba.toBV64?, wi.toBV64? with
    | some ba, some idx => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
        K (Word.i8 ((baGetVal baObj.scalarData idx 0#64).setWidth 8)) σ
    | _, _ => False
  | "push", [wba, wb] =>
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

/-! ## 2b. Extended Tier-H Primitive Semantics (`Char`, `Int64`, `Int`, Extended Containers/Strings) -/

/-- Semantics for `Char.*` primitives (`Lower.charPrim`). -/
@[expose] def HCharPrimWp (rt : BitVec 64) (op : String) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match op, as with
  | "ofNat", [wn] =>
    match wn.toBV64? with
    | some n => K (Word.i32 ((charOpVal 0#64 n).setWidth 32)) σ
    | none => False
  | "ofNatAux", [wn, _] =>
    HUintOfNatWp rt 64 wn false
      (fun r σ' => match r.toWidth 32 with | some r' => K r' σ' | none => False) σ
  | "utf8Size", [wc] =>
    match wc.toBits? 32 with
    | some c => K (Word.i64 (charOpVal 1#64 (c.setWidth 64))) σ
    | none => False
  | _, _ => False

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

/-- Semantics for `Int64.*` primitives (`Lower.int64Prim`). -/
@[expose] def HInt64PrimWp (rt : BitVec 64) (op : String) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match op, as with
  | "ofNat", [wa] => HUintOfNatWp rt 64 wa false K σ
  | "decEq", [wa, wb] =>
    match wa.toBits? 64, wb.toBits? 64 with
    | some a, some b => K (Word.i8 (if a = b then 1#8 else 0#8)) σ
    | _, _ => False
  | "decLt", [wa, wb] =>
    match wa.toBits? 64, wb.toBits? 64 with
    | some a, some b => K (Word.i8 (if a.slt b then 1#8 else 0#8)) σ
    | _, _ => False
  | "decLe", [wa, wb] =>
    match wa.toBits? 64, wb.toBits? 64 with
    | some a, some b => K (Word.i8 (if a.sle b then 1#8 else 0#8)) σ
    | _, _ => False
  | "add", _ | "sub", _ | "mul", _ | "land", _ | "lor", _ | "xor", _
  | "neg", _ | "complement", _ => HUintPrimWp rt 64 op as K σ
  | "toInt", [wa] =>
    match wa.toBits? 64 with
    | some x =>
      if (x + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63) then
        K (Word.i64 ((x <<< 1) ||| 1#64)) σ
      else HIntConvWp rt 13 x 64 K σ
    | none => False
  | _, _ => False

/-- Semantics for `Int.*` primitives (`Lower.intPrim`). -/
@[expose] def HIntPrimWp (rt : BitVec 64) (op : String) (as : List Word)
    (K : HPost) (σ : HState) : Prop :=
  match op, as with
  | "ofNat", [wa] | "natAbs", [wa] =>
    match wa.toBV64? with
    | some a =>
      if (a &&& 1#64) ≠ 0#64 ∧ (a >>> 63) = 0#64 then K (Word.i64 a) σ
      else HIntConvWp rt (intOpCode op) a 64 K σ
    | none => False
  | "add", [wa, wb] | "sub", [wa, wb] =>
    match wa.toBV64?, wb.toBV64? with
    | some a, some b =>
      let res := if op = "add" then a.sshiftRight 1 + b.sshiftRight 1
        else a.sshiftRight 1 - b.sshiftRight 1
      if ((a &&& b) &&& 1#64) ≠ 0#64 ∧
          (res + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63) then
        K (Word.i64 ((res <<< 1) ||| 1#64)) σ
      else HIntAddSubCmpWp rt (intOpCode op) a b 64 K σ
    | _, _ => False
  | "decEq", [wa, wb] | "decLt", [wa, wb] | "decLe", [wa, wb] =>
    match wa.toBV64?, wb.toBV64? with
    | some a, some b =>
      if ((a &&& b) &&& 1#64) ≠ 0#64 then
        let c := if op = "decEq" then decide (a = b)
          else if op = "decLt" then a.slt b else a.sle b
        K (Word.i8 (if c then 1#8 else 0#8)) σ
      else HIntAddSubCmpWp rt (intOpCode op) a b 8 K σ
    | _, _ => False
  | "negSucc", [wa] | "neg", [wa] =>
    match wa.toBV64? with
    | some a => HIntConvWp rt (intOpCode op) a 64 K σ
    | none => False
  | "decNonneg", [wa] =>
    match wa.toBV64? with
    | some a => HIntConvWp rt 16 a 8 K σ
    | none => False
  | "mul", [wa, wb] | "ediv", [wa, wb] | "emod", [wa, wb]
  | "tdiv", [wa, wb] | "tmod", [wa, wb] | "divExact", [wa, wb, _] =>
    match wa.toBV64?, wb.toBV64? with
    | some a, some b => HIntMulDivWp rt (intOpCode op) a b 64 K σ
    | _, _ => False
  | _, _ => False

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

/-- Extended `Array.*` operations beyond the initial `HArrayPrimWp` set. -/
@[expose] def HArrayPrimExtWp (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match op, as with
  | "mk", [_, wlist] =>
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
  | "toList", [_, wa] =>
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
  | "replicate", [_, wn, wv] =>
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
  | "getInternal", [_, wa, wi, _] =>
    HArrayPrimWp "get!Internal" [Word.i64 1#64, Word.i64 1#64, wa, wi] K X σ
  | "getInternalBorrowed", [_, wa, wi, _] =>
    HArrayPrimWp "get!InternalBorrowed" [Word.i64 1#64, Word.i64 1#64, wa, wi] K X σ
  | "uget", [_, wa, wi, _] =>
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
  | "ugetBorrowed", [_, wa, wi, _] =>
    match wa.toBV64?, wi.toBV64? with
    | some arr, some idx =>
      ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
        if h : idx.toNat < arrObj.fields.length then K (Word.i64 (arrObj.fields[idx.toNat]'h)) σ
        else X panicOobCode σ
    | _, _ => False
  | "uset", [_, wa, wi, wv, _] =>
    match wa.toBV64?, wi.toBV64?, wv.toBV64? with
    | some arr, some idx, some v => HArrayUsetWp arr idx v K σ
    | _, _, _ => False
  | "pop", [_, wa] =>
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
  | "swap", [_, wa, wi, wj, _, _] | "swapIfInBounds", [_, wa, wi, wj] =>
    let checkBounds := op == "swapIfInBounds"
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
  | _, _ => False

/-- Extended `ByteArray.*` operations beyond the initial `HByteArrayPrimWp` set. -/
@[expose] def HByteArrayPrimExtWp (op : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match op, as with
  | "empty", [] =>
    if σ.st.hdr.s_ba_empty ≠ 0#64 then K (Word.i64 σ.st.hdr.s_ba_empty) σ
    else
      1 ≤ σ.st.workCap ∧ canAllocBytes σ.st 24 ∧
      ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMetaExceptBaEmpty σ.st → st'.rem ≤ σ.st.rem → st'.hdr.s_ba_empty = p →
        K (Word.i64 p) { σ with st := st', objs := mkBaObj p 0#32 0 [] :: σ.objs }
  | "emptyWithCapacity", [wc] =>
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
  | "mk", [wa] =>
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
  | "data", [wba] =>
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
  | "uget", [wba, wi, _] =>
    match wba.toBV64?, wi.toBV64? with
    | some ba, some idx => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
        K (Word.i8 ((baGetVal baObj.scalarData idx 1#64).setWidth 8)) σ
    | _, _ => False
  | "set!", [wba, wi, wb] | "set", [wba, wi, wb, _] | "uset", [wba, wi, wb, _] =>
    let unboxed : BitVec 64 := if op == "uset" then 1#64 else 0#64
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
  | "beq", [wa, wb] | "decEq", [wa, wb] | "decidableLT", [wa, wb] | "compare", [wa, wb] =>
    let code : BitVec 64 :=
      if op == "decidableLT" then 1#64 else if op == "compare" then 2#64 else 0#64
    match wa.toBV64?, wb.toBV64? with
    | some a, some b =>
      ∃ aObj ∈ σ.objs, ∃ bObj ∈ σ.objs,
        aObj.addr = a ∧ bObj.addr = b ∧ BaCanon aObj ∧ BaCanon bObj ∧
        K (Word.i8 ((baCmpOpVal code a b aObj.scalarData bObj.scalarData).setWidth 8)) σ
    | _, _ => False
  | _, _ => False

/-- Extended `String.*` and `String.Pos.Raw.*` operations beyond `HStringPrimWp`. -/
@[expose] def HStringPrimExtWp (parts : List String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  let posOp (op : BitVec 64) (rw : Nat) (ws wi we : Word) : Prop :=
    match ws.toBV64?, wi.toBV64?, we.toBV64? with
    | some s, some idxV, some endV =>
      ∃ (k : Nat) (hk : k < σ.objs.length),
        let sObj := σ.objs[k]'hk
        let objs := σ.objs.eraseIdx k
        sObj.addr = s ∧ StrCanon sObj ∧
        (op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 →
          ∃ iObj ∈ objs, iObj.addr = idxV ∧ iObj.Wf) ∧
        (∀ o ∈ objs, o.Wf) ∧
        let bs := strPayload sObj
        if op = 3#64 then
          let b := strPosClamp idxV bs.length
          let e := strPosClamp endV bs.length
          let sub := if b < e then (bs.take e).drop b else []
          let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
          canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
          ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
            let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
            StrCanon rObj →
            K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
        else
          let σ' :=
            if op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 then
              { σ with objs := sObj :: incObjList idxV objs }
            else σ
          K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ'
    | _, _, _ => False
  match parts, as with
  | ["toListImpl"], [ws] | ["data"], [ws] =>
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
  | ["ofList"], [wcs] | ["mk"], [wcs] =>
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
  | ["push"], [ws, wc] =>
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
  | ["compare"], [w1, w2] =>
    match w1.toBV64?, w2.toBV64? with
    | some s1, some s2 =>
      if s1 = s2 then K (Word.i8 ((strCmpOpVal 2#64 [] []).setWidth 8)) σ
      else ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
        ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
          K (Word.i8 ((strCmpOpVal 2#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)) σ
    | _, _ => False
  | ["Pos", "Raw", "get"], [ws, wi] | ["Pos", "Raw", "get!"], [ws, wi]
  | ["get"], [ws, wi] | ["get!"], [ws, wi] | ["Internal", "get"], [ws, wi]
  | ["Pos", "Raw", "get'"], [ws, wi, _] | ["get'"], [ws, wi, _]
  | ["decodeChar"], [ws, wi, _] => posOp 0#64 32 ws wi (Word.i64 0#64)
  | ["Pos", "Raw", "next"], [ws, wi] | ["next"], [ws, wi]
  | ["Internal", "next"], [ws, wi] | ["Pos", "Raw", "next'"], [ws, wi, _]
  | ["Pos", "next"], [ws, wi, _] => posOp 1#64 64 ws wi (Word.i64 0#64)
  | ["Pos", "Raw", "atEnd"], [ws, wi] | ["atEnd"], [ws, wi]
  | ["Internal", "atEnd"], [ws, wi] => posOp 2#64 8 ws wi (Word.i64 0#64)
  | ["Pos", "Raw", "isValid"], [ws, wi] => posOp 5#64 8 ws wi (Word.i64 0#64)
  | ["Pos", "Raw", "extract"], [ws, wb, we] | ["extract"], [ws, wb, we]
  | ["Internal", "extract"], [ws, wb, we] => posOp 3#64 64 ws wb we
  | ["getUTF8Byte"], [ws, wi, _] | ["getUtf8Byte"], [ws, wi, _]
  | ["Internal", "getUTF8Byte"], [ws, wi, _] => posOp 4#64 8 ws wi (Word.i64 0#64)
  | _, _ => False

/-- Top-level dispatch for built-in primitives (`Lower.externPrim`) at Tier H. -/
@[expose] def HPrim.wp (rt : BitVec 64) (name : String) (as : List Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match splitDot name with
  | ["Nat", op] => HNatPrimWp rt op as K X σ
  | ["Array", op] => HArrayPrimWp op as K X σ ∨ HArrayPrimExtWp op as K X σ
  | "String" :: rest => HStringPrimWp rest as K X σ ∨ HStringPrimExtWp rest as K X σ
  | ["ByteArray", op] => HByteArrayPrimWp op as K X σ ∨ HByteArrayPrimExtWp op as K X σ
  | ["Char", op] => HCharPrimWp rt op as K σ
  | ["Int", op] => HIntPrimWp rt op as K σ
  | ["Int64", op] => HInt64PrimWp rt op as K σ
  | ["System", "Platform", "getNumBits"] => K (Word.i64 (BitVec.ofNat 64 (2 * 64 + 1))) σ
  | ["getObjTagNat"] =>
    let wx? : Option Word := match as with | [_, w] => some w | [w] => some w | _ => none
    match wx?.bind Word.toBV64? with
    | some x =>
      if (x &&& 1#64) ≠ 0#64 then K (Word.i64 x) σ
      else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
        K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
    | none => False
  | ["outOfBounds", "_redArg"] =>
    match as with | [w] => if w.toBV64?.isSome then X panicOobCode σ else False | _ => False
  | [ty, op] =>
    match uintWidth? ty with
    | some w =>
      if op == "repr" then
        match as with
        | [wa] =>
          HUintPrimWp rt w "toNat" [wa]
            (fun nw σ1 => match nw.toBV64? with | some n => HNatReprFastWp n K X σ1 | none => False) σ
        | _ => False
      else HUintPrimWp rt w op as K σ
    | none => False
  | _ => False

/-! ## 3. Primitive Monotonicity & Fast-Path Lemmas -/

private theorem HNatArithSlowWp_mono {rt : BitVec 64} {op : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HNatArithSlowWp rt op a b resW K₁ σ) : HNatArithSlowWp rt op a b resW K₂ σ := by
  rcases h with ⟨aVal, bVal, ha, hb, hok, hk⟩
  exact ⟨aVal, bVal, ha, hb, hok, fun res st' scr' objs' h1 h2 h3 h4 =>
    hK _ _ (hk res st' scr' objs' h1 h2 h3 h4)⟩

private theorem HNatBitsSlowWp_mono {rt : BitVec 64} {op : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HNatBitsSlowWp rt op a b resW K₁ σ) : HNatBitsSlowWp rt op a b resW K₂ σ := by
  rcases h with ⟨aVal, ha, hok, hk⟩
  exact ⟨aVal, ha, hok, fun res st' scr' objs' h1 h2 h3 h4 =>
    hK _ _ (hk res st' scr' objs' h1 h2 h3 h4)⟩

private theorem HNatReprFastWp_mono {n : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HNatReprFastWp n K₁ X₁ σ) : HNatReprFastWp n K₂ X₂ σ := by
  rcases h with ⟨val, hnih, hwf, hrest⟩
  refine ⟨val, hnih, hwf, ?_⟩
  dsimp only at hrest ⊢
  by_cases hsc : (n &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at hrest ⊢
    exact ⟨hrest.1, fun s st' a1 a2 a3 a4 a5 => hK _ _ (hrest.2 s st' a1 a2 a3 a4 a5)⟩
  · rw [ite_eq_right hsc] at hrest ⊢
    rcases hrest with ⟨nObj, hm, had, hc, hrc, hif⟩
    refine ⟨nObj, hm, had, hc, hrc, ?_⟩
    by_cases hcn : trimZeroLimbsLen nObj.limbs nObj.arrSize = 0
    · rw [ite_eq_left hcn] at hif ⊢
      exact ⟨hif.1, fun s st' objs' a1 a2 a3 a4 a5 a6 =>
        hK _ _ (hif.2 s st' objs' a1 a2 a3 a4 a5 a6)⟩
    · rw [ite_eq_right hcn] at hif ⊢
      by_cases hcap : mpzMaxLimbsNat < trimZeroLimbsLen nObj.limbs nObj.arrSize
      · rw [ite_eq_left hcap] at hif ⊢; exact hX _ _ hif
      · rw [ite_eq_right hcap] at hif ⊢
        exact ⟨hif.1, fun s st' objs' a1 a2 a3 a4 a5 a6 =>
          hK _ _ (hif.2 s st' objs' a1 a2 a3 a4 a5 a6)⟩

private theorem HNatPrimWp_mono {rt : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ)
    (op : String) (as : List Word) (σ : HState)
    (h : HNatPrimWp rt op as K₁ X₁ σ) : HNatPrimWp rt op as K₂ X₂ σ := by
  unfold HNatPrimWp at h ⊢
  cases hinfo : natBinSlowInfo? op with
  | some p =>
    rcases p with ⟨code, resW, isBits⟩
    simp only [hinfo] at h ⊢
    cases as with
    | nil => exact False.elim h
    | cons wa rest => cases rest with
      | nil => exact False.elim h
      | cons wb tail => cases tail with
        | cons _ _ => exact False.elim h
        | nil =>
          cases ha : wa.toBV64? with
          | none => simp [ha] at h
          | some a => cases hb : wb.toBV64? with
            | none => simp [ha, hb] at h
            | some b =>
              simp only [ha, hb] at h ⊢
              cases hf : natBinFast? op a b with
              | some w => simp only [hf] at h ⊢; exact hK w σ h
              | none =>
                simp only [hf] at h ⊢
                cases isBits
                · exact HNatArithSlowWp_mono hK h
                · exact HNatBitsSlowWp_mono hK h
  | none =>
    simp only [hinfo] at h ⊢
    by_cases h1 : op = "pred"
    · subst h1; cases as with
      | nil => exact False.elim h
      | cons wa tail => cases tail with
        | cons _ _ => exact False.elim h
        | nil => cases ha : wa.toBV64? with
          | none => simp [ha] at h
          | some a =>
            simp only [ha] at h ⊢
            by_cases hc : ((a &&& 1#64) != 0#64) = true
            · rw [ite_eq_left hc] at h ⊢; exact hK _ _ h
            · rw [ite_eq_right hc] at h ⊢; exact HNatArithSlowWp_mono hK h
    · by_cases h2 : op = "pow"
      · subst h2; cases as with
        | nil => exact False.elim h
        | cons wa rest => cases rest with
          | nil => exact False.elim h
          | cons wb tail => cases tail with
            | cons _ _ => exact False.elim h
            | nil => cases ha : wa.toBV64? with
              | none => simp [ha] at h
              | some _ => cases hb : wb.toBV64? with
                | none => simp [ha, hb] at h
                | some _ =>
                  simp only [ha, hb] at h ⊢
                  rcases h with ⟨aVal, bVal, b1, b2, b3, hk⟩
                  exact ⟨aVal, bVal, b1, b2, b3, fun r st' scr' objs' c1 c2 c3 c4 c5 =>
                    hK _ _ (hk r st' scr' objs' c1 c2 c3 c4 c5)⟩
      · by_cases h3 : op = "gcd"
        · subst h3; cases as with
          | nil => exact False.elim h
          | cons wa rest => cases rest with
            | nil => exact False.elim h
            | cons wb tail => cases tail with
              | cons _ _ => exact False.elim h
              | nil => cases ha : wa.toBV64? with
                | none => simp [ha] at h
                | some _ => cases hb : wb.toBV64? with
                  | none => simp [ha, hb] at h
                  | some _ =>
                    simp only [ha, hb] at h ⊢
                    rcases h with ⟨aVal, bVal, b1, b2, b3, hk⟩
                    exact ⟨aVal, bVal, b1, b2, b3, fun r st' scr' objs' c1 c2 c3 c4 c5 =>
                      hK _ _ (hk r st' scr' objs' c1 c2 c3 c4 c5)⟩
        · by_cases h4 : op = "log2"
          · subst h4; cases as with
            | nil => exact False.elim h
            | cons wa tail => cases tail with
              | cons _ _ => exact False.elim h
              | nil => cases ha : wa.toBV64? with
                | none => simp [ha] at h
                | some _ => simp only [ha] at h ⊢; exact HNatBitsSlowWp_mono hK h
          · by_cases h5 : op = "reprFast"
            · subst h5; cases as with
              | nil => exact False.elim h
              | cons wn tail => cases tail with
                | cons _ _ => exact False.elim h
                | nil => cases hn : wn.toBV64? with
                  | none => simp [hn] at h
                  | some _ => simp only [hn] at h ⊢; exact HNatReprFastWp_mono hK hX h
            · simp [h1, h2, h3, h4, h5] at h

private theorem HUintOfNatWp_mono {rt : BitVec 64} {w : Nat} {wa : Word} {decAfter : Bool}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintOfNatWp rt w wa decAfter K₁ σ) : HUintOfNatWp rt w wa decAfter K₂ σ := by
  unfold HUintOfNatWp at h ⊢
  cases ha : wa.toBV64? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h ⊢
    cases decAfter
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hsc : ((a &&& 1#64) != 0#64) = true
      · rw [ite_eq_left hsc] at h ⊢; exact hK _ _ h
      · rw [ite_eq_right hsc] at h ⊢; exact HNatBitsSlowWp_mono hK h
    · simp only [↓reduceIte] at h ⊢
      have hcont : ∀ r σ', HDecN a .tobject true 1 (K₁ r) σ' →
          HDecN a .tobject true 1 (K₂ r) σ' :=
        fun r σ' hc => HDecN_mono (hK r) 1 σ' hc
      by_cases hsc : ((a &&& 1#64) != 0#64) = true
      · rw [ite_eq_left hsc] at h ⊢; exact hcont _ _ h
      · rw [ite_eq_right hsc] at h ⊢; exact HNatBitsSlowWp_mono hcont h

private theorem HUintPrimWp_mono {rt : BitVec 64} {w : Nat} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintPrimWp rt w op as K₁ σ) : HUintPrimWp rt w op as K₂ σ := by
  unfold HUintPrimWp at h ⊢
  cases hp : uintPure? w op as with
  | some r => simp only [hp] at h ⊢; exact hK r σ h
  | none =>
    simp only [hp] at h ⊢
    by_cases h1 : op = "ofNat"
    · subst h1; cases as with
      | nil => exact False.elim h
      | cons wa tail => cases tail with
        | cons _ _ => exact False.elim h
        | nil => exact HUintOfNatWp_mono hK h
    · by_cases h2 : op = "ofNatLT"
      · subst h2; cases as with
        | nil => exact False.elim h
        | cons wa tail => cases tail with
          | nil => exact HUintOfNatWp_mono hK h
          | cons _ tail2 => cases tail2 with
            | nil => exact HUintOfNatWp_mono hK h
            | cons _ _ => exact False.elim h
      · by_cases h3 : op = "ofBitVec"
        · subst h3; cases as with
          | nil => exact False.elim h
          | cons wa tail => cases tail with
            | cons _ _ => exact False.elim h
            | nil => exact HUintOfNatWp_mono hK h
        · by_cases h4 : op = "toNat" ∨ op = "toBitVec"
          · rcases h4 with rfl | rfl <;> (
              cases as with
              | nil => exact False.elim h
              | cons a tail => cases tail with
                | cons _ _ => exact False.elim h
                | nil => cases hto : a.toBits? w with
                  | none => simp [hto] at h
                  | some av =>
                    simp only [hto] at h ⊢
                    by_cases hc : (w < 64 || (av.setWidth 64 >>> 63) == 0#64) = true
                    · rw [ite_eq_left hc] at h ⊢; exact hK _ _ h
                    · rw [ite_eq_right hc] at h ⊢; exact HNatBitsSlowWp_mono hK h)
          · rcases not_or.mp h4 with ⟨h4a, h4b⟩
            simp [h1, h2, h3, h4a, h4b] at h

private theorem HStringAppendWp_mono {s1 s2 : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringAppendWp s1 s2 K₁ X₁ σ) : HStringAppendWp s1 s2 K₂ X₂ σ := by
  rcases h with ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hwf, hrest⟩
  refine ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hwf, ?_⟩
  dsimp only at hrest ⊢
  by_cases h0 : (strPayload o2).length = 0
  · rw [ite_eq_left h0] at hrest ⊢; exact hK _ _ hrest
  · rw [ite_eq_right h0] at hrest ⊢
    by_cases hcap : strMaxCap ≤ (strPayload o1).length + (strPayload o2).length
    · rw [ite_eq_left hcap] at hrest ⊢; exact hX _ _ hrest
    · rw [ite_eq_right hcap] at hrest ⊢
      exact ⟨hrest.1, fun r st' objs' a1 a2 a3 a4 a5 a6 =>
        hK _ _ (hrest.2 r st' objs' a1 a2 a3 a4 a5 a6)⟩

private theorem HStringPrimWp_mono {parts : List String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringPrimWp parts as K₁ X₁ σ) : HStringPrimWp parts as K₂ X₂ σ := by
  unfold HStringPrimWp at h ⊢
  by_cases h1 : parts = ["length"] ∨ parts = ["Internal", "length"]
  · rcases h1 with rfl | rfl <;> (
      cases as with
      | nil => exact False.elim h
      | cons ws tail => cases tail with
        | cons _ _ => exact False.elim h
        | nil => cases hs : ws.toBV64? with
          | none => simp [hs] at h
          | some _ =>
            simp only [hs] at h ⊢
            rcases h with ⟨o, hm, ha, hc, hk⟩; exact ⟨o, hm, ha, hc, hK _ _ hk⟩)
  · by_cases h2 : parts = ["utf8ByteSize"]
    · subst h2; cases as with
      | nil => exact False.elim h
      | cons ws tail => cases tail with
        | cons _ _ => exact False.elim h
        | nil => cases hs : ws.toBV64? with
          | none => simp [hs] at h
          | some _ =>
            simp only [hs] at h ⊢
            rcases h with ⟨o, hm, ha, hc, hk⟩; exact ⟨o, hm, ha, hc, hK _ _ hk⟩
    · by_cases h3 : parts = ["propagateMark"]
      · subst h3; cases as with
        | nil => exact False.elim h
        | cons _ rest => cases rest with
          | nil => exact False.elim h
          | cons _ tail => cases tail with
            | nil => exact ⟨h.1, hK _ _ h.2⟩
            | cons _ _ => exact False.elim h
      · by_cases h4 : parts = ["append"] ∨ parts = ["Internal", "append"]
        · rcases h4 with rfl | rfl <;> (
            cases as with
            | nil => exact False.elim h
            | cons w1 rest => cases rest with
              | nil => exact False.elim h
              | cons w2 tail => cases tail with
                | cons _ _ => exact False.elim h
                | nil => cases h1' : w1.toBV64? with
                  | none => simp [h1'] at h
                  | some _ => cases h2' : w2.toBV64? with
                    | none => simp [h1', h2'] at h
                    | some _ =>
                      simp only [h1', h2'] at h ⊢; exact HStringAppendWp_mono hK hX h)
        · by_cases h5 : parts = ["decEq"] ∨ parts = ["decidableLT"]
          · rcases h5 with rfl | rfl <;> (
              cases as with
              | nil => exact False.elim h
              | cons w1 rest => cases rest with
                | nil => exact False.elim h
                | cons w2 tail => cases tail with
                  | cons _ _ => exact False.elim h
                  | nil => cases h1' : w1.toBV64? with
                    | none => simp [h1'] at h
                    | some s1 => cases h2' : w2.toBV64? with
                      | none => simp [h1', h2'] at h
                      | some s2 =>
                        simp only [h1', h2'] at h ⊢
                        by_cases heq : s1 = s2
                        · rw [ite_eq_left heq] at h ⊢; exact hK _ _ h
                        · rw [ite_eq_right heq] at h ⊢
                          rcases h with ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hk⟩
                          exact ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hK _ _ hk⟩)
          · rcases not_or.mp h1 with ⟨h1a, h1b⟩
            rcases not_or.mp h4 with ⟨h4a, h4b⟩
            rcases not_or.mp h5 with ⟨h5a, h5b⟩
            cases parts with
            | nil => exact False.elim h
            | cons p ps => cases ps with
              | nil =>
                have : p ≠ "length" ∧ p ≠ "utf8ByteSize" ∧ p ≠ "propagateMark" ∧
                    p ≠ "append" ∧ p ≠ "decEq" ∧ p ≠ "decidableLT" :=
                  ⟨fun e => h1a (by simp [e]), fun e => h2 (by simp [e]),
                   fun e => h3 (by simp [e]), fun e => h4a (by simp [e]),
                   fun e => h5a (by simp [e]), fun e => h5b (by simp [e])⟩
                simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1,
                  this.2.2.2.2.2] at h
              | cons p2 ps2 => cases ps2 with
                | cons _ _ => simp at h
                | nil =>
                  by_cases hp : p = "Internal"
                  · subst hp
                    have : p2 ≠ "length" ∧ p2 ≠ "append" :=
                      ⟨fun e => h1b (by simp [e]), fun e => h4b (by simp [e])⟩
                    simp [this.1, this.2] at h
                  · simp [hp] at h

private theorem HArraySetWp_mono {arr idx v : BitVec 64} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HArraySetWp arr idx v K₁ σ) : HArraySetWp arr idx v K₂ σ := by
  rcases h with ⟨k, hk, a1, a2, a3, hwf, hcl, hif⟩
  refine ⟨k, hk, a1, a2, a3, hwf, hcl, ?_⟩
  dsimp only at hif ⊢
  by_cases hlt :
      (if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat else (σ.objs[k]'hk).fields.length) <
      (σ.objs[k]'hk).fields.length
  · rw [dite_eq_left hlt] at hif ⊢
    rcases hif with ⟨b1, b2, b3, hcont⟩
    exact ⟨b1, b2, b3, fun r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5 =>
      hK _ _ (hcont r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5)⟩
  · rw [dite_eq_right hlt] at hif ⊢
    exact ⟨hif.1, fun st' objs' c1 c2 c3 => hK _ _ (hif.2 st' objs' c1 c2 c3)⟩

private theorem HArrayPrimWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HArrayPrimWp op as K₁ X₁ σ) : HArrayPrimWp op as K₂ X₂ σ := by
  unfold HArrayPrimWp at h ⊢
  by_cases h1 : op = "size" ∨ op = "usize"
  · rcases h1 with rfl | rfl <;> (
      cases as with
      | nil => exact False.elim h
      | cons _ rest => cases rest with
        | nil => exact False.elim h
        | cons wa tail => cases tail with
          | cons _ _ => exact False.elim h
          | nil => cases ha : wa.toBV64? with
            | none => simp [ha] at h
            | some _ =>
              simp only [ha] at h ⊢
              rcases h with ⟨o, hm, ha', hc, hk⟩; exact ⟨o, hm, ha', hc, hK _ _ hk⟩)
  · by_cases h2 : op = "propagateMark"
    · subst h2; cases as with
      | nil => exact False.elim h
      | cons _ r1 => cases r1 with
        | nil => exact False.elim h
        | cons _ r2 => cases r2 with
          | nil => exact False.elim h
          | cons _ r3 => cases r3 with
            | nil => exact False.elim h
            | cons _ tail => cases tail with
              | nil => exact ⟨h.1, hK _ _ h.2⟩
              | cons _ _ => exact False.elim h
    · by_cases h3 : op = "empty"
      · subst h3; cases as with
        | nil => exact False.elim h
        | cons _ tail => cases tail with
          | cons _ _ => exact False.elim h
          | nil => exact ⟨h.1, fun p st' a1 a2 a3 a4 a5 => hK _ _ (h.2 p st' a1 a2 a3 a4 a5)⟩
      · by_cases h4 : op = "mkEmpty" ∨ op = "emptyWithCapacity"
        · rcases h4 with rfl | rfl <;> (
            cases as with
            | nil => exact False.elim h
            | cons _ rest => cases rest with
              | nil => exact False.elim h
              | cons wc tail => cases tail with
                | cons _ _ => exact False.elim h
                | nil => cases hc : wc.toBV64? with
                  | none => simp [hc] at h
                  | some cap =>
                    simp only [hc] at h ⊢
                    by_cases hle :
                        (if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0) ≤ arrMaxCap
                    · rw [ite_eq_left hle] at h ⊢
                      exact ⟨h.1, fun p st' a1 a2 a3 a4 a5 => hK _ _ (h.2 p st' a1 a2 a3 a4 a5)⟩
                    · rw [ite_eq_right hle] at h ⊢; exact hX _ _ h)
        · by_cases h5 : op = "push"
          · subst h5; cases as with
            | nil => exact False.elim h
            | cons _ r1 => cases r1 with
              | nil => exact False.elim h
              | cons wa r2 => cases r2 with
                | nil => exact False.elim h
                | cons wv tail => cases tail with
                  | cons _ _ => exact False.elim h
                  | nil => cases ha : wa.toBV64? with
                    | none => simp [ha] at h
                    | some _ => cases hv : wv.toBV64? with
                      | none => simp [ha, hv] at h
                      | some _ =>
                        simp only [ha, hv] at h ⊢
                        rcases h with ⟨k, hk, a1, a2, hwf, a3, hif⟩
                        refine ⟨k, hk, a1, a2, hwf, a3, ?_⟩
                        by_cases hcap : (σ.objs[k]'hk).cap ≤ (σ.objs[k]'hk).fields.length ∧
                            arrMaxCap ≤ (σ.objs[k]'hk).cap
                        · rw [ite_eq_left hcap] at hif ⊢; exact hX _ _ hif
                        · rw [ite_eq_right hcap] at hif ⊢
                          exact ⟨hif.1, fun r st' ch' b1 b2 b3 b4 b5 b6 b7 b8 =>
                            hK _ _ (hif.2 r st' ch' b1 b2 b3 b4 b5 b6 b7 b8)⟩
          · by_cases h6 : op = "get!Internal" ∨ op = "get!InternalBorrowed"
            · rcases h6 with rfl | rfl <;> (
                cases as with
                | nil => exact False.elim h
                | cons _ r1 => cases r1 with
                  | nil => exact False.elim h
                  | cons wdv r2 => cases r2 with
                    | nil => exact False.elim h
                    | cons wa r3 => cases r3 with
                      | nil => exact False.elim h
                      | cons wi tail => cases tail with
                        | cons _ _ => exact False.elim h
                        | nil => cases hdv : wdv.toBV64? with
                          | none => simp [hdv] at h
                          | some _ => cases ha : wa.toBV64? with
                            | none => simp [hdv, ha] at h
                            | some _ => cases hi : wi.toBV64? with
                              | none => simp [hdv, ha, hi] at h
                              | some _ =>
                                simp only [hdv, ha, hi] at h ⊢
                                first
                                  | (rcases h with ⟨o, hm, ha', hc, hwf, hpre, hk⟩;
                                     exact ⟨o, hm, ha', hc, hwf, hpre, hK _ _ hk⟩)
                                  | (rcases h with ⟨o, hm, ha', hc, hwf, hk⟩;
                                     exact ⟨o, hm, ha', hc, hwf, hK _ _ hk⟩))
            · by_cases h7 : op = "set!" ∨ op = "set"
              · rcases h7 with rfl | rfl <;> (
                  cases as with
                  | nil => exact False.elim h
                  | cons _ r1 => cases r1 with
                    | nil => exact False.elim h
                    | cons wa r2 => cases r2 with
                      | nil => exact False.elim h
                      | cons wi r3 => cases r3 with
                        | nil => exact False.elim h
                        | cons wv tail =>
                          have hstep : (match wa.toBV64?, wi.toBV64?, wv.toBV64? with
                              | some arr, some idx, some v => HArraySetWp arr idx v K₁ σ
                              | _, _, _ => False) →
                            (match wa.toBV64?, wi.toBV64?, wv.toBV64? with
                              | some arr, some idx, some v => HArraySetWp arr idx v K₂ σ
                              | _, _, _ => False) := by
                            intro h'
                            cases ha : wa.toBV64? with
                            | none => simp [ha] at h'
                            | some _ => cases hi : wi.toBV64? with
                              | none => simp [ha, hi] at h'
                              | some _ => cases hv : wv.toBV64? with
                                | none => simp [ha, hi, hv] at h'
                                | some _ =>
                                  simp only [ha, hi, hv] at h' ⊢; exact HArraySetWp_mono hK h'
                          cases tail with
                          | nil => first | exact hstep h | simp at h
                          | cons _ tail2 => cases tail2 with
                            | nil => first | exact hstep h | simp at h
                            | cons _ _ => simp at h)
              · rcases not_or.mp h1 with ⟨h1a, h1b⟩
                rcases not_or.mp h4 with ⟨h4a, h4b⟩
                rcases not_or.mp h6 with ⟨h6a, h6b⟩
                rcases not_or.mp h7 with ⟨h7a, h7b⟩
                simp [h1a, h1b, h2, h3, h4a, h4b, h5, h6a, h6b, h7a, h7b] at h

private theorem HByteArrayPrimWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HByteArrayPrimWp op as K₁ X₁ σ) : HByteArrayPrimWp op as K₂ X₂ σ := by
  unfold HByteArrayPrimWp at h ⊢
  by_cases h1 : op = "size" ∨ op = "usize"
  · rcases h1 with rfl | rfl <;> (
      cases as with
      | nil => exact False.elim h
      | cons wba tail => cases tail with
        | cons _ _ => exact False.elim h
        | nil => cases hba : wba.toBV64? with
          | none => simp [hba] at h
          | some _ =>
            simp only [hba] at h ⊢
            rcases h with ⟨o, hm, ha, hc, hk⟩; exact ⟨o, hm, ha, hc, hK _ _ hk⟩)
  · by_cases h2 : op = "propagateMark"
    · subst h2; cases as with
      | nil => exact False.elim h
      | cons _ rest => cases rest with
        | nil => exact False.elim h
        | cons _ tail => cases tail with
          | nil => exact ⟨h.1, hK _ _ h.2⟩
          | cons _ _ => exact False.elim h
    · by_cases h3 : op = "get!" ∨ op = "get"
      · rcases h3 with rfl | rfl <;> (
          cases as with
          | nil => exact False.elim h
          | cons wba rest => cases rest with
            | nil => exact False.elim h
            | cons wi tail =>
              have hget : (match wba.toBV64?, wi.toBV64? with
                  | some ba, some idx => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
                      K₁ (Word.i8 ((baGetVal baObj.scalarData idx 0#64).setWidth 8)) σ
                  | _, _ => False) →
                (match wba.toBV64?, wi.toBV64? with
                  | some ba, some idx => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
                      K₂ (Word.i8 ((baGetVal baObj.scalarData idx 0#64).setWidth 8)) σ
                  | _, _ => False) := by
                intro h'
                cases hba : wba.toBV64? with
                | none => simp [hba] at h'
                | some _ => cases hi : wi.toBV64? with
                  | none => simp [hba, hi] at h'
                  | some _ =>
                    simp only [hba, hi] at h' ⊢
                    rcases h' with ⟨o, hm, ha, hc, hk⟩; exact ⟨o, hm, ha, hc, hK _ _ hk⟩
              cases tail with
              | nil => first | exact hget h | simp at h
              | cons _ tail2 => cases tail2 with
                | nil => first | exact hget h | simp at h
                | cons _ _ => simp at h)
      · by_cases h4 : op = "push"
        · subst h4; cases as with
          | nil => exact False.elim h
          | cons wba rest => cases rest with
            | nil => exact False.elim h
            | cons wb tail => cases tail with
              | cons _ _ => exact False.elim h
              | nil => cases hba : wba.toBV64? with
                | none => simp [hba] at h
                | some _ => cases hb : wb.toBits? 8 with
                  | none => simp [hba, hb] at h
                  | some _ =>
                    simp only [hba, hb] at h ⊢
                    rcases h with ⟨k, hk, a1, a2, hif⟩
                    refine ⟨k, hk, a1, a2, ?_⟩
                    by_cases hcap :
                        (σ.objs[k]'hk).cap ≤ (σ.objs[k]'hk).arrSize ∧
                        baMaxCap ≤ (σ.objs[k]'hk).cap
                    · rw [ite_eq_left hcap] at hif ⊢; exact hX _ _ hif
                    · rw [ite_eq_right hcap] at hif ⊢
                      exact ⟨hif.1, fun r st' b1 b2 b3 b4 b5 b6 =>
                        hK _ _ (hif.2 r st' b1 b2 b3 b4 b5 b6)⟩
        · rcases not_or.mp h1 with ⟨h1a, h1b⟩
          rcases not_or.mp h3 with ⟨h3a, h3b⟩
          simp [h1a, h1b, h2, h3a, h3b, h4] at h

private theorem HCharPrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HCharPrimWp rt op as K₁ σ) : HCharPrimWp rt op as K₂ σ := by
  unfold HCharPrimWp at h ⊢
  by_cases h1 : op = "ofNat"
  · subst h1; cases as with
    | nil => exact False.elim h
    | cons wn tail => cases tail with
      | cons _ _ => exact False.elim h
      | nil => cases hn : wn.toBV64? with
        | none => simp [hn] at h
        | some _ => simp only [hn] at h ⊢; exact hK _ _ h
  · by_cases h2 : op = "ofNatAux"
    · subst h2; cases as with
      | nil => exact False.elim h
      | cons wn rest => cases rest with
        | nil => exact False.elim h
        | cons _ tail => cases tail with
          | cons _ _ => exact False.elim h
          | nil =>
            refine HUintOfNatWp_mono (fun r σ' hr => ?_) h
            cases htw : r.toWidth 32 with
            | none => simp [htw] at hr
            | some r' => simp only [htw] at hr ⊢; exact hK r' σ' hr
    · by_cases h3 : op = "utf8Size"
      · subst h3; cases as with
        | nil => exact False.elim h
        | cons wc tail => cases tail with
          | cons _ _ => exact False.elim h
          | nil => cases hc : wc.toBits? 32 with
            | none => simp [hc] at h
            | some _ => simp only [hc] at h ⊢; exact hK _ _ h
      · simp [h1, h2, h3] at h

private theorem forall4_mono {α β γ δ : Type}
    {P1 P2 P3 P4 P5 K1 K2 : α → β → γ → δ → Prop}
    (hK : ∀ a b c d, K1 a b c d → K2 a b c d)
    (h : ∀ a b c d, P1 a b c d → P2 a b c d → P3 a b c d →
      P4 a b c d → P5 a b c d → K1 a b c d) :
    ∀ a b c d, P1 a b c d → P2 a b c d → P3 a b c d →
      P4 a b c d → P5 a b c d → K2 a b c d :=
  fun a b c d p1 p2 p3 p4 p5 => hK a b c d (h a b c d p1 p2 p3 p4 p5)

private theorem HIntConvWp_1_mono {rt : BitVec 64} {a : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntConvWp rt 1 a resW K₁ σ) : HIntConvWp rt 1 a resW K₂ σ := by
  dsimp only [HIntConvWp] at h ⊢
  rcases h with ⟨aVal, ha, hcan, hk⟩
  refine ⟨aVal, ha, hcan, ?_⟩
  with_reducible exact forall4_mono (fun _ _ _ _ => hK _ _) hk

private theorem HIntConvWp_2_mono {rt : BitVec 64} {a : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntConvWp rt 2 a resW K₁ σ) : HIntConvWp rt 2 a resW K₂ σ := by
  dsimp only [HIntConvWp] at h ⊢
  rcases h with ⟨aVal, ha, htn, hbig, hsm, hk⟩
  refine ⟨aVal, ha, htn, hbig, hsm, ?_⟩
  with_reducible exact forall4_mono (fun _ _ _ _ => hK _ _) hk

private theorem HIntConvWp_3_mono {rt : BitVec 64} {a : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntConvWp rt 3 a resW K₁ σ) : HIntConvWp rt 3 a resW K₂ σ := by
  dsimp only [HIntConvWp] at h ⊢
  rcases h with ⟨z, hz, hnz, hk⟩
  refine ⟨z, hz, hnz, ?_⟩
  with_reducible exact forall4_mono (fun _ _ _ _ => hK _ _) hk

private theorem HIntConvWp_9_mono {rt : BitVec 64} {a : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntConvWp rt 9 a resW K₁ σ) : HIntConvWp rt 9 a resW K₂ σ := by
  dsimp only [HIntConvWp] at h ⊢
  rcases h with ⟨z, hz, hnz, hk⟩
  refine ⟨z, hz, hnz, ?_⟩
  with_reducible exact forall4_mono (fun _ _ _ _ => hK _ _) hk

private theorem HIntConvWp_13_mono {rt : BitVec 64} {a : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntConvWp rt 13 a resW K₁ σ) : HIntConvWp rt 13 a resW K₂ σ := by
  dsimp only [HIntConvWp] at h ⊢
  rcases h with ⟨hc, hk⟩
  refine ⟨hc, ?_⟩
  with_reducible exact forall4_mono (fun _ _ _ _ => hK _ _) hk

private theorem HIntConvWp_mono {rt : BitVec 64} {code : Nat} {a : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntConvWp rt code a resW K₁ σ) : HIntConvWp rt code a resW K₂ σ := by
  match code with
  | 1 => exact HIntConvWp_1_mono hK h
  | 2 => exact HIntConvWp_2_mono hK h
  | 3 => exact HIntConvWp_3_mono hK h
  | 9 => exact HIntConvWp_9_mono hK h
  | 13 => exact HIntConvWp_13_mono hK h
  | 16 => rcases h with ⟨z, hz, hk⟩; exact ⟨z, hz, hK _ _ hk⟩
  | 0 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 14 | 15 | _ + 17 => exact False.elim h

private theorem HIntAddSubCmpWp_mono {rt : BitVec 64} {code : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntAddSubCmpWp rt code a b resW K₁ σ) : HIntAddSubCmpWp rt code a b resW K₂ σ := by
  rcases h with ⟨aVal, bVal, ha, hb, hscr, hmem, hlin, hk⟩
  exact ⟨aVal, bVal, ha, hb, hscr, hmem, hlin, fun res st' scr' objs' m1 m2 m3 m4 =>
    hK _ _ (hk res st' scr' objs' m1 m2 m3 m4)⟩

private theorem HIntMulDivWp_mono {rt : BitVec 64} {code : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntMulDivWp rt code a b resW K₁ σ) : HIntMulDivWp rt code a b resW K₂ σ := by
  rcases h with ⟨aVal, bVal, ha, hb, hmem, hscr, htn, hcan, hk⟩
  exact ⟨aVal, bVal, ha, hb, hmem, hscr, htn, hcan, fun res st' scr' objs' m1 m2 m3 m4 m5 =>
    hK _ _ (hk res st' scr' objs' m1 m2 m3 m4 m5)⟩

private theorem HInt64PrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HInt64PrimWp rt op as K₁ σ) : HInt64PrimWp rt op as K₂ σ := by
  unfold HInt64PrimWp at h ⊢
  by_cases h1 : op = "ofNat"
  · subst h1; cases as with
    | nil => exact False.elim h
    | cons wa tail => cases tail with
      | cons _ _ => exact False.elim h
      | nil => exact HUintOfNatWp_mono hK h
  · by_cases h2 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
    · rcases h2 with rfl | rfl | rfl <;> (
        cases as with
        | nil => exact False.elim h
        | cons wa rest => cases rest with
          | nil => exact False.elim h
          | cons wb tail => cases tail with
            | cons _ _ => exact False.elim h
            | nil => cases ha : wa.toBits? 64 with
              | none => simp [ha] at h
              | some _ => cases hb : wb.toBits? 64 with
                | none => simp [ha, hb] at h
                | some _ => simp only [ha, hb] at h ⊢; exact hK _ _ h)
    · by_cases h3 : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨
          op = "lor" ∨ op = "xor" ∨ op = "neg" ∨ op = "complement"
      · rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact HUintPrimWp_mono hK h
      · by_cases h4 : op = "toInt"
        · subst h4; cases as with
          | nil => exact False.elim h
          | cons wa tail => cases tail with
            | cons _ _ => exact False.elim h
            | nil =>
              simp only at h ⊢
              cases ha : wa.toBits? 64 with
              | none => simp [ha] at h
              | some _ =>
                simp only [ha] at h ⊢
                split at h
                · next hsm => rw [ite_eq_left hsm]; exact hK _ _ h
                · next hsm => rw [ite_eq_right hsm]; exact HIntConvWp_mono hK h
        · have hne : op ≠ "ofNat" ∧ op ≠ "decEq" ∧ op ≠ "decLt" ∧ op ≠ "decLe" ∧ op ≠ "add" ∧
              op ≠ "sub" ∧ op ≠ "mul" ∧ op ≠ "land" ∧ op ≠ "lor" ∧ op ≠ "xor" ∧ op ≠ "neg" ∧
              op ≠ "complement" ∧ op ≠ "toInt" := by
            clear h hK; simp_all
          simp [hne] at h

private theorem HIntPrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntPrimWp rt op as K₁ σ) : HIntPrimWp rt op as K₂ σ := by
  unfold HIntPrimWp at h ⊢
  by_cases h1 : op = "ofNat" ∨ op = "natAbs"
  · rcases h1 with rfl | rfl <;> (
      cases as with
      | nil => exact False.elim h
      | cons wa tail => cases tail with
        | cons _ _ => exact False.elim h
        | nil => cases ha : wa.toBV64? with
          | none => simp [ha] at h
          | some a =>
            simp only [ha] at h ⊢
            by_cases hsc : (a &&& 1#64) ≠ 0#64 ∧ (a >>> 63) = 0#64
            · rw [ite_eq_left hsc] at h ⊢; exact hK _ _ h
            · rw [ite_eq_right hsc] at h ⊢; exact HIntConvWp_mono hK h)
  · by_cases h2 : op = "add"
    · subst h2; cases as with
      | nil => exact False.elim h
      | cons wa rest => cases rest with
        | nil => exact False.elim h
        | cons wb tail => cases tail with
          | cons _ _ => exact False.elim h
          | nil =>
            simp only at h ⊢
            cases ha : wa.toBV64? with
            | none => simp [ha] at h
            | some a => cases hb : wb.toBV64? with
              | none => simp [ha, hb] at h
              | some b =>
                simp only [ha, hb, ite_true] at h ⊢
                by_cases hsm : ((a &&& b) &&& 1#64) ≠ 0#64 ∧
                    (a.sshiftRight 1 + b.sshiftRight 1 + BitVec.ofNat 64 (2 ^ 62)) <
                      BitVec.ofNat 64 (2 ^ 63)
                · rw [ite_eq_left hsm] at h ⊢; exact hK _ _ h
                · rw [ite_eq_right hsm] at h ⊢; exact HIntAddSubCmpWp_mono hK h
    · by_cases h2b : op = "sub"
      · subst h2b; cases as with
        | nil => exact False.elim h
        | cons wa rest => cases rest with
          | nil => exact False.elim h
          | cons wb tail => cases tail with
            | cons _ _ => exact False.elim h
            | nil =>
              simp only at h ⊢
              cases ha : wa.toBV64? with
              | none => simp [ha] at h
              | some a => cases hb : wb.toBV64? with
                | none => simp [ha, hb] at h
                | some b =>
                  simp only [ha, hb, show ("sub" = "add") = False from by decide, ite_false] at h ⊢
                  by_cases hsm : ((a &&& b) &&& 1#64) ≠ 0#64 ∧
                      (a.sshiftRight 1 - b.sshiftRight 1 + BitVec.ofNat 64 (2 ^ 62)) <
                        BitVec.ofNat 64 (2 ^ 63)
                  · rw [ite_eq_left hsm] at h ⊢; exact hK _ _ h
                  · rw [ite_eq_right hsm] at h ⊢; exact HIntAddSubCmpWp_mono hK h
      · by_cases h3 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
        · rcases h3 with rfl | rfl | rfl <;> (
            cases as with
            | nil => exact False.elim h
            | cons wa rest => cases rest with
              | nil => exact False.elim h
              | cons wb tail => cases tail with
                | cons _ _ => exact False.elim h
                | nil => cases ha : wa.toBV64? with
                  | none => simp [ha] at h
                  | some a => cases hb : wb.toBV64? with
                    | none => simp [ha, hb] at h
                    | some b =>
                      simp only [ha, hb] at h ⊢
                      by_cases hboth : ((a &&& b) &&& 1#64) ≠ 0#64
                      · rw [ite_eq_left hboth] at h ⊢; exact hK _ _ h
                      · rw [ite_eq_right hboth] at h ⊢; exact HIntAddSubCmpWp_mono hK h)
        · by_cases h4 : op = "negSucc" ∨ op = "neg"
          · rcases h4 with rfl | rfl <;> (
              cases as with
              | nil => exact False.elim h
              | cons wa tail => cases tail with
                | cons _ _ => exact False.elim h
                | nil => cases ha : wa.toBV64? with
                  | none => simp [ha] at h
                  | some _ => simp only [ha] at h ⊢; exact HIntConvWp_mono hK h)
          · by_cases h5 : op = "decNonneg"
            · subst h5; cases as with
              | nil => exact False.elim h
              | cons wa tail => cases tail with
                | cons _ _ => exact False.elim h
                | nil => cases ha : wa.toBV64? with
                  | none => simp [ha] at h
                  | some _ => simp only [ha] at h ⊢; exact HIntConvWp_mono hK h
            · by_cases h6 : op = "mul" ∨ op = "ediv" ∨ op = "emod" ∨ op = "tdiv" ∨ op = "tmod"
              · rcases h6 with rfl | rfl | rfl | rfl | rfl <;> (
                  cases as with
                  | nil => exact False.elim h
                  | cons wa rest => cases rest with
                    | nil => exact False.elim h
                    | cons wb tail => cases tail with
                      | cons _ _ => exact False.elim h
                      | nil => cases ha : wa.toBV64? with
                        | none => simp [ha] at h
                        | some _ => cases hb : wb.toBV64? with
                          | none => simp [ha, hb] at h
                          | some _ => simp only [ha, hb] at h ⊢; exact HIntMulDivWp_mono hK h)
              · by_cases h7 : op = "divExact"
                · subst h7; cases as with
                  | nil => exact False.elim h
                  | cons wa r1 => cases r1 with
                    | nil => exact False.elim h
                    | cons wb r2 => cases r2 with
                      | nil => exact False.elim h
                      | cons _ tail => cases tail with
                        | cons _ _ => exact False.elim h
                        | nil => cases ha : wa.toBV64? with
                          | none => simp [ha] at h
                          | some _ => cases hb : wb.toBV64? with
                            | none => simp [ha, hb] at h
                            | some _ => simp only [ha, hb] at h ⊢; exact HIntMulDivWp_mono hK h
                · have hne : op ≠ "ofNat" ∧ op ≠ "natAbs" ∧ op ≠ "add" ∧ op ≠ "sub" ∧
                      op ≠ "decEq" ∧ op ≠ "decLt" ∧ op ≠ "decLe" ∧ op ≠ "negSucc" ∧
                      op ≠ "neg" ∧ op ≠ "decNonneg" ∧ op ≠ "mul" ∧ op ≠ "ediv" ∧
                      op ≠ "emod" ∧ op ≠ "tdiv" ∧ op ≠ "tmod" ∧ op ≠ "divExact" := by
                    clear h hK; simp_all
                  simp [hne] at h

private theorem HArrayUsetWp_mono {arr idx v : BitVec 64} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HArrayUsetWp arr idx v K₁ σ) : HArrayUsetWp arr idx v K₂ σ := by
  rcases h with ⟨k, hk, a1, a2, a3, hwf, hcl, hif⟩
  refine ⟨k, hk, a1, a2, a3, hwf, hcl, ?_⟩
  dsimp only at hif ⊢
  by_cases hlt : idx.toNat < (σ.objs[k]'hk).fields.length
  · rw [dite_eq_left hlt] at hif ⊢
    rcases hif with ⟨b1, b2, b3, hcont⟩
    exact ⟨b1, b2, b3, fun r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5 =>
      hK _ _ (hcont r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5)⟩
  · rw [dite_eq_right hlt] at hif ⊢
    exact ⟨hif.1, fun st' objs' c1 c2 c3 => hK _ _ (hif.2 st' objs' c1 c2 c3)⟩

private theorem HArrayPrimExtWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HArrayPrimExtWp op as K₁ X₁ σ) : HArrayPrimExtWp op as K₂ X₂ σ := by
  unfold HArrayPrimExtWp at h ⊢
  have hswap : ∀ (checkBounds : Bool) (wa wi wj : Word),
      (match wa.toBV64?, wi.toBV64?, wj.toBV64? with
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
               K₁ (Word.i64 r) { σ with st := st', objs := objs' }
           else if checkBounds then K₁ (Word.i64 arr) σ
           else X₁ panicOobCode σ
       | _, _, _ => False) →
      (match wa.toBV64?, wi.toBV64?, wj.toBV64? with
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
               K₂ (Word.i64 r) { σ with st := st', objs := objs' }
           else if checkBounds then K₂ (Word.i64 arr) σ
           else X₂ panicOobCode σ
       | _, _, _ => False) := by
    intro cb wa wi wj hp
    cases ha : wa.toBV64? with | none => simp [ha] at hp | some _ =>
    cases hi : wi.toBV64? with | none => simp [ha, hi] at hp | some idxI =>
    cases hj : wj.toBV64? with | none => simp [ha, hi, hj] at hp | some idxJ =>
    simp only [ha, hi, hj] at hp ⊢
    rcases hp with ⟨k, hk, harr, hcan, hwf, hif⟩
    refine ⟨k, hk, harr, hcan, hwf, ?_⟩
    by_cases hbounds : (idxI &&& 1#64) ≠ 0#64 ∧ (idxJ &&& 1#64) ≠ 0#64 ∧
        (idxI >>> 1).toNat < (σ.objs[k]'hk).fields.length ∧
        (idxJ >>> 1).toNat < (σ.objs[k]'hk).fields.length
    · rw [dite_eq_left hbounds] at hif ⊢
      exact ⟨hif.1, fun r st' ch' c1 c2 c3 c4 c5 c6 c7 c8 =>
        hK _ _ (hif.2 r st' ch' c1 c2 c3 c4 c5 c6 c7 c8)⟩
    · rw [dite_eq_right hbounds] at hif ⊢
      cases cb
      · exact hX _ _ hif
      · exact hK _ _ hif
  by_cases h1 : op = "mk"
  · subst h1; cases as with
    | nil => exact False.elim h
    | cons _ r1 => cases r1 with
      | nil => exact False.elim h
      | cons wlist tail => cases tail with
        | cons _ _ => exact False.elim h
        | nil => cases hl : wlist.toBV64? with
          | none => simp [hl] at h
          | some _ =>
            simp only [hl] at h ⊢
            rcases h with ⟨elems, hlist, hwf, hel, hif⟩
            refine ⟨elems, hlist, hwf, hel, ?_⟩
            by_cases hcap : arrMaxCap < elems.length
            · rw [ite_eq_left hcap] at hif ⊢; exact hX _ _ hif
            · rw [ite_eq_right hcap] at hif ⊢
              exact ⟨hif.1, hif.2.1, fun arr st' objs' c1 c2 c3 c4 c5 c6 =>
                hK _ _ (hif.2.2 arr st' objs' c1 c2 c3 c4 c5 c6)⟩
  · by_cases h2 : op = "toList"
    · subst h2; cases as with
      | nil => exact False.elim h
      | cons _ r1 => cases r1 with
        | nil => exact False.elim h
        | cons wa tail => cases tail with
          | cons _ _ => exact False.elim h
          | nil => cases ha : wa.toBV64? with
            | none => simp [ha] at h
            | some _ =>
              simp only [ha] at h ⊢
              rcases h with ⟨arrObj, hm, ha', hc, hwf, hmem, h1', hrem, hk⟩
              exact ⟨arrObj, hm, ha', hc, hwf, hmem, h1', hrem, fun res st' rO objs' c1 c2 c3 c4 =>
                hK _ _ (hk res st' rO objs' c1 c2 c3 c4)⟩
    · by_cases h3 : op = "replicate"
      · subst h3; cases as with
        | nil => exact False.elim h
        | cons _ r1 => cases r1 with
          | nil => exact False.elim h
          | cons wn r2 => cases r2 with
            | nil => exact False.elim h
            | cons wv tail => cases tail with
              | cons _ _ => exact False.elim h
              | nil => cases hn : wn.toBV64? with
                | none => simp [hn] at h
                | some n => cases hv : wv.toBV64? with
                  | none => simp [hn, hv] at h
                  | some v =>
                    simp only [hn, hv] at h ⊢
                    by_cases hbad : (n &&& 1#64) = 0#64 ∨ arrMaxCap < (n >>> 1).toNat
                    · rw [ite_eq_left hbad] at h ⊢; exact hX _ _ h
                    · rw [ite_eq_right hbad] at h ⊢
                      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
                        fun arr st' objs' c1 c2 c3 c4 c5 c6 c7 c8 =>
                          hK _ _ (h.2.2.2.2 arr st' objs' c1 c2 c3 c4 c5 c6 c7 c8)⟩
      · by_cases h4 : op = "getInternal"
        · subst h4; cases as with
          | nil => exact False.elim h
          | cons _ r1 => cases r1 with
            | nil => exact False.elim h
            | cons wa r2 => cases r2 with
              | nil => exact False.elim h
              | cons wi r3 => cases r3 with
                | nil => exact False.elim h
                | cons _ tail => cases tail with
                  | cons _ _ => exact False.elim h
                  | nil => exact HArrayPrimWp_mono hK hX h
        · by_cases h5 : op = "getInternalBorrowed"
          · subst h5; cases as with
            | nil => exact False.elim h
            | cons _ r1 => cases r1 with
              | nil => exact False.elim h
              | cons wa r2 => cases r2 with
                | nil => exact False.elim h
                | cons wi r3 => cases r3 with
                  | nil => exact False.elim h
                  | cons _ tail => cases tail with
                    | cons _ _ => exact False.elim h
                    | nil => exact HArrayPrimWp_mono hK hX h
          · by_cases h6 : op = "uget"
            · subst h6; cases as with
              | nil => exact False.elim h
              | cons _ r1 => cases r1 with
                | nil => exact False.elim h
                | cons wa r2 => cases r2 with
                  | nil => exact False.elim h
                  | cons wi r3 => cases r3 with
                    | nil => exact False.elim h
                    | cons _ tail => cases tail with
                      | cons _ _ => exact False.elim h
                      | nil => cases ha : wa.toBV64? with
                        | none => simp [ha] at h
                        | some _ => cases hi : wi.toBV64? with
                          | none => simp [ha, hi] at h
                          | some idx =>
                            simp only [ha, hi] at h ⊢
                            rcases h with ⟨arrObj, hm, ha', hc, hwf, hif⟩
                            refine ⟨arrObj, hm, ha', hc, hwf, ?_⟩
                            by_cases hlt : idx.toNat < arrObj.fields.length
                            · rw [dite_eq_left hlt] at hif ⊢; exact ⟨hif.1, hK _ _ hif.2⟩
                            · rw [dite_eq_right hlt] at hif ⊢; exact hX _ _ hif
            · by_cases h7 : op = "ugetBorrowed"
              · subst h7; cases as with
                | nil => exact False.elim h
                | cons _ r1 => cases r1 with
                  | nil => exact False.elim h
                  | cons wa r2 => cases r2 with
                    | nil => exact False.elim h
                    | cons wi r3 => cases r3 with
                      | nil => exact False.elim h
                      | cons _ tail => cases tail with
                        | cons _ _ => exact False.elim h
                        | nil => cases ha : wa.toBV64? with
                          | none => simp [ha] at h
                          | some _ => cases hi : wi.toBV64? with
                            | none => simp [ha, hi] at h
                            | some idx =>
                              simp only [ha, hi] at h ⊢
                              rcases h with ⟨arrObj, hm, ha', hc, hwf, hif⟩
                              refine ⟨arrObj, hm, ha', hc, hwf, ?_⟩
                              by_cases hlt : idx.toNat < arrObj.fields.length
                              · rw [dite_eq_left hlt] at hif ⊢; exact hK _ _ hif
                              · rw [dite_eq_right hlt] at hif ⊢; exact hX _ _ hif
              · by_cases h8 : op = "uset"
                · subst h8; cases as with
                  | nil => exact False.elim h
                  | cons _ r1 => cases r1 with
                    | nil => exact False.elim h
                    | cons wa r2 => cases r2 with
                      | nil => exact False.elim h
                      | cons wi r3 => cases r3 with
                        | nil => exact False.elim h
                        | cons wv r4 => cases r4 with
                          | nil => exact False.elim h
                          | cons _ tail => cases tail with
                            | cons _ _ => exact False.elim h
                            | nil => cases ha : wa.toBV64? with
                              | none => simp [ha] at h
                              | some _ => cases hi : wi.toBV64? with
                                | none => simp [ha, hi] at h
                                | some _ => cases hv : wv.toBV64? with
                                  | none => simp [ha, hi, hv] at h
                                  | some _ =>
                                    simp only [ha, hi, hv] at h ⊢
                                    exact HArrayUsetWp_mono hK h
                · by_cases h9 : op = "pop"
                  · subst h9; cases as with
                    | nil => exact False.elim h
                    | cons _ r1 => cases r1 with
                      | nil => exact False.elim h
                      | cons wa tail => cases tail with
                        | cons _ _ => exact False.elim h
                        | nil => cases ha : wa.toBV64? with
                          | none => simp [ha] at h
                          | some _ =>
                            simp only [ha] at h ⊢
                            rcases h with ⟨k, hk, a1, a2, a3, hwf, hcl, b1, b2, hk'⟩
                            exact ⟨k, hk, a1, a2, a3, hwf, hcl, b1, b2,
                              fun r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5 =>
                                hK _ _ (hk' r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5)⟩
                  · by_cases h10 : op = "swap"
                    · subst h10; cases as with
                      | nil => exact False.elim h
                      | cons _ r1 => cases r1 with
                        | nil => exact False.elim h
                        | cons wa r2 => cases r2 with
                          | nil => exact False.elim h
                          | cons wi r3 => cases r3 with
                            | nil => exact False.elim h
                            | cons wj r4 => cases r4 with
                              | nil => exact False.elim h
                              | cons _ r5 => cases r5 with
                                | nil => exact False.elim h
                                | cons _ tail => cases tail with
                                  | cons _ _ => exact False.elim h
                                  | nil => exact hswap false wa wi wj h
                    · by_cases h11 : op = "swapIfInBounds"
                      · subst h11; cases as with
                        | nil => exact False.elim h
                        | cons _ r1 => cases r1 with
                          | nil => exact False.elim h
                          | cons wa r2 => cases r2 with
                            | nil => exact False.elim h
                            | cons wi r3 => cases r3 with
                              | nil => exact False.elim h
                              | cons wj tail => cases tail with
                                | cons _ _ => exact False.elim h
                                | nil => exact hswap true wa wi wj h
                      · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h

private theorem HByteArrayPrimExtWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HByteArrayPrimExtWp op as K₁ X₁ σ) : HByteArrayPrimExtWp op as K₂ X₂ σ := by
  unfold HByteArrayPrimExtWp at h ⊢
  have hset : ∀ (unboxed : BitVec 64) (wba wi wb : Word),
      (match wba.toBV64?, wi.toBV64?, wb.toBits? 8 with
       | some ba, some idx, some b =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let baObj := σ.objs[k]'hk
           baObj.addr = ba ∧ BaCanon baObj ∧
           let iNat :=
             if unboxed ≠ 0#64 then idx.toNat
             else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
             else baObj.arrSize
           if iNat ≥ baObj.arrSize then K₁ (Word.i64 ba) σ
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
               K₁ (Word.i64 r) { σ with st := st', objs := objs' }
       | _, _, _ => False) →
      (match wba.toBV64?, wi.toBV64?, wb.toBits? 8 with
       | some ba, some idx, some b =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let baObj := σ.objs[k]'hk
           baObj.addr = ba ∧ BaCanon baObj ∧
           let iNat :=
             if unboxed ≠ 0#64 then idx.toNat
             else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
             else baObj.arrSize
           if iNat ≥ baObj.arrSize then K₂ (Word.i64 ba) σ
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
               K₂ (Word.i64 r) { σ with st := st', objs := objs' }
       | _, _, _ => False) := by
    intro unboxed wba wi wb hp
    cases hba : wba.toBV64? with | none => simp [hba] at hp | some _ =>
    cases hi : wi.toBV64? with | none => simp [hba, hi] at hp | some idx =>
    cases hb : wb.toBits? 8 with | none => simp [hba, hi, hb] at hp | some _ =>
    simp only [hba, hi, hb] at hp ⊢
    rcases hp with ⟨k, hk, hba', hcan, hif⟩
    refine ⟨k, hk, hba', hcan, ?_⟩
    by_cases hge :
        (if unboxed ≠ 0#64 then idx.toNat
         else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
         else (σ.objs[k]'hk).arrSize) ≥ (σ.objs[k]'hk).arrSize
    · rw [ite_eq_left hge] at hif ⊢; exact hK _ _ hif
    · rw [ite_eq_right hge] at hif ⊢
      exact ⟨hif.1, fun r st' c1 c2 c3 c4 c5 c6 => hK _ _ (hif.2 r st' c1 c2 c3 c4 c5 c6)⟩
  have hcmp : ∀ (code : BitVec 64) (wa wb : Word),
      (match wa.toBV64?, wb.toBV64? with
       | some a, some b =>
         ∃ aObj ∈ σ.objs, ∃ bObj ∈ σ.objs,
           aObj.addr = a ∧ bObj.addr = b ∧ BaCanon aObj ∧ BaCanon bObj ∧
           K₁ (Word.i8 ((baCmpOpVal code a b aObj.scalarData bObj.scalarData).setWidth 8)) σ
       | _, _ => False) →
      (match wa.toBV64?, wb.toBV64? with
       | some a, some b =>
         ∃ aObj ∈ σ.objs, ∃ bObj ∈ σ.objs,
           aObj.addr = a ∧ bObj.addr = b ∧ BaCanon aObj ∧ BaCanon bObj ∧
           K₂ (Word.i8 ((baCmpOpVal code a b aObj.scalarData bObj.scalarData).setWidth 8)) σ
       | _, _ => False) := by
    intro code wa wb hp
    cases ha : wa.toBV64? with | none => simp [ha] at hp | some _ =>
    cases hb : wb.toBV64? with | none => simp [ha, hb] at hp | some _ =>
    simp only [ha, hb] at hp ⊢
    rcases hp with ⟨aObj, haM, bObj, hbM, ha', hb', hca, hcb, hk⟩
    exact ⟨aObj, haM, bObj, hbM, ha', hb', hca, hcb, hK _ _ hk⟩
  by_cases h1 : op = "empty"
  · subst h1; cases as with
    | cons _ _ => exact False.elim h
    | nil =>
      by_cases hne : σ.st.hdr.s_ba_empty ≠ 0#64
      · rw [ite_eq_left hne] at h ⊢; exact hK _ _ h
      · rw [ite_eq_right hne] at h ⊢
        exact ⟨h.1, h.2.1, fun p st' c1 c2 c3 c4 c5 => hK _ _ (h.2.2 p st' c1 c2 c3 c4 c5)⟩
  · by_cases h2 : op = "emptyWithCapacity"
    · subst h2; cases as with
      | nil => exact False.elim h
      | cons wc tail => cases tail with
        | cons _ _ => exact False.elim h
        | nil => cases hc : wc.toBV64? with
          | none => simp [hc] at h
          | some cap =>
            simp only [hc] at h ⊢
            by_cases hle :
                (if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0) ≤ baMaxCap
            · rw [ite_eq_left hle] at h ⊢
              exact ⟨h.1, fun p st' c1 c2 c3 c4 c5 => hK _ _ (h.2 p st' c1 c2 c3 c4 c5)⟩
            · rw [ite_eq_right hle] at h ⊢; exact hX _ _ h
    · by_cases h3 : op = "mk"
      · subst h3; cases as with
        | nil => exact False.elim h
        | cons wa tail => cases tail with
          | cons _ _ => exact False.elim h
          | nil => cases ha : wa.toBV64? with
            | none => simp [ha] at h
            | some _ =>
              simp only [ha] at h ⊢
              rcases h with ⟨arrObj, hm, ha', hc, hsc, hwf, hrc, hcan, hk⟩
              exact ⟨arrObj, hm, ha', hc, hsc, hwf, hrc, hcan, fun ba st' objs' c1 c2 c3 c4 c5 c6 =>
                hK _ _ (hk ba st' objs' c1 c2 c3 c4 c5 c6)⟩
      · by_cases h4 : op = "data"
        · subst h4; cases as with
          | nil => exact False.elim h
          | cons wba tail => cases tail with
            | cons _ _ => exact False.elim h
            | nil => cases hba : wba.toBV64? with
              | none => simp [hba] at h
              | some _ =>
                simp only [hba] at h ⊢
                rcases h with ⟨baObj, hm, ha, hc, hwf, hrc, hif⟩
                refine ⟨baObj, hm, ha, hc, hwf, hrc, ?_⟩
                by_cases hcap : arrMaxCap < baObj.scalarData.length
                · rw [ite_eq_left hcap] at hif ⊢; exact hX _ _ hif
                · rw [ite_eq_right hcap] at hif ⊢
                  exact ⟨hif.1, fun arr st' objs' c1 c2 c3 c4 c5 c6 =>
                    hK _ _ (hif.2 arr st' objs' c1 c2 c3 c4 c5 c6)⟩
        · by_cases h5 : op = "uget"
          · subst h5; cases as with
            | nil => exact False.elim h
            | cons wba r1 => cases r1 with
              | nil => exact False.elim h
              | cons wi r2 => cases r2 with
                | nil => exact False.elim h
                | cons _ tail => cases tail with
                  | cons _ _ => exact False.elim h
                  | nil => cases hba : wba.toBV64? with
                    | none => simp [hba] at h
                    | some _ => cases hi : wi.toBV64? with
                      | none => simp [hba, hi] at h
                      | some _ =>
                        simp only [hba, hi] at h ⊢
                        rcases h with ⟨baObj, hm, ha, hc, hk⟩; exact ⟨baObj, hm, ha, hc, hK _ _ hk⟩
          · by_cases h6 : op = "set!"
            · subst h6; cases as with
              | nil => exact False.elim h
              | cons wba r1 => cases r1 with
                | nil => exact False.elim h
                | cons wi r2 => cases r2 with
                  | nil => exact False.elim h
                  | cons wb tail => cases tail with
                    | cons _ _ => exact False.elim h
                    | nil => exact hset 0#64 wba wi wb h
            · by_cases h7 : op = "set" ∨ op = "uset"
              · rcases h7 with rfl | rfl <;> (
                  cases as with
                  | nil => exact False.elim h
                  | cons wba r1 => cases r1 with
                    | nil => exact False.elim h
                    | cons wi r2 => cases r2 with
                      | nil => exact False.elim h
                      | cons wb r3 => cases r3 with
                        | nil => exact False.elim h
                        | cons _ tail => cases tail with
                          | cons _ _ => exact False.elim h
                          | nil => first | exact hset 0#64 wba wi wb h | exact hset 1#64 wba wi wb h)
              · by_cases h8 : op = "beq" ∨ op = "decEq" ∨ op = "decidableLT" ∨ op = "compare"
                · rcases h8 with rfl | rfl | rfl | rfl <;> (
                    cases as with
                    | nil => exact False.elim h
                    | cons wa r1 => cases r1 with
                      | nil => exact False.elim h
                      | cons wb tail => cases tail with
                        | cons _ _ => exact False.elim h
                        | nil => first
                          | exact hcmp 0#64 wa wb h
                          | exact hcmp 1#64 wa wb h
                          | exact hcmp 2#64 wa wb h)
                · rcases not_or.mp h7 with ⟨h7a, h7b⟩
                  rcases not_or.mp h8 with ⟨h8a, h8r1⟩
                  rcases not_or.mp h8r1 with ⟨h8b, h8r2⟩
                  rcases not_or.mp h8r2 with ⟨h8c, h8d⟩
                  simp [h1, h2, h3, h4, h5, h6, h7a, h7b, h8a, h8b, h8c, h8d] at h

private theorem HStringPrimExtWp_mono {parts : List String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringPrimExtWp parts as K₁ X₁ σ) : HStringPrimExtWp parts as K₂ X₂ σ := by
  unfold HStringPrimExtWp at h ⊢
  have hpos : ∀ (op : BitVec 64) (rw : Nat) (ws wi we : Word),
      (match ws.toBV64?, wi.toBV64?, we.toBV64? with
       | some s, some idxV, some endV =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let sObj := σ.objs[k]'hk
           let objs := σ.objs.eraseIdx k
           sObj.addr = s ∧ StrCanon sObj ∧
           (op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 →
             ∃ iObj ∈ objs, iObj.addr = idxV ∧ iObj.Wf) ∧
           (∀ o ∈ objs, o.Wf) ∧
           let bs := strPayload sObj
           if op = 3#64 then
             let b := strPosClamp idxV bs.length
             let e := strPosClamp endV bs.length
             let sub := if b < e then (bs.take e).drop b else []
             let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
             canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
             ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
               let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
               StrCanon rObj →
               K₁ ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
           else
             let σ' :=
               if op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 then
                 { σ with objs := sObj :: incObjList idxV objs }
               else σ
             K₁ ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ'
       | _, _, _ => False) →
      (match ws.toBV64?, wi.toBV64?, we.toBV64? with
       | some s, some idxV, some endV =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let sObj := σ.objs[k]'hk
           let objs := σ.objs.eraseIdx k
           sObj.addr = s ∧ StrCanon sObj ∧
           (op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 →
             ∃ iObj ∈ objs, iObj.addr = idxV ∧ iObj.Wf) ∧
           (∀ o ∈ objs, o.Wf) ∧
           let bs := strPayload sObj
           if op = 3#64 then
             let b := strPosClamp idxV bs.length
             let e := strPosClamp endV bs.length
             let sub := if b < e then (bs.take e).drop b else []
             let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
             canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
             ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
               let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
               StrCanon rObj →
               K₂ ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
           else
             let σ' :=
               if op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 then
                 { σ with objs := sObj :: incObjList idxV objs }
               else σ
             K₂ ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ'
       | _, _, _ => False) := by
    intro op rw ws wi we hp
    cases h1 : ws.toBV64? with | none => simp [h1] at hp | some _ =>
    cases h2 : wi.toBV64? with | none => simp [h1, h2] at hp | some _ =>
    cases h3 : we.toBV64? with | none => simp [h1, h2, h3] at hp | some _ =>
    simp only [h1, h2, h3] at hp ⊢
    rcases hp with ⟨k, hk, ha, hc, hi, hwf, hif⟩
    refine ⟨k, hk, ha, hc, hi, hwf, ?_⟩
    by_cases h3' : op = 3#64
    · rw [ite_eq_left h3'] at hif ⊢
      exact ⟨hif.1, fun r st' c1 c2 c3 c4 c5 => hK _ _ (hif.2 r st' c1 c2 c3 c4 c5)⟩
    · rw [ite_eq_right h3'] at hif ⊢; exact hK _ _ hif
  cases parts with
  | nil => simp at h
  | cons p1 ps1 => cases ps1 with
    | nil =>
      by_cases h1 : p1 = "toListImpl" ∨ p1 = "data"
      · rcases h1 with rfl | rfl <;> (
          cases as with
          | nil => exact False.elim h
          | cons ws tail => cases tail with
            | cons _ _ => exact False.elim h
            | nil => cases hs : ws.toBV64? with
              | none => simp [hs] at h
              | some _ =>
                simp only [hs] at h ⊢
                rcases h with ⟨sObj, hm, ha, hc, hwf, hrc, hrem, hk⟩
                exact ⟨sObj, hm, ha, hc, hwf, hrc, hrem, fun res st' rO objs' c1 c2 c3 c4 =>
                  hK _ _ (hk res st' rO objs' c1 c2 c3 c4)⟩)
      · by_cases h2 : p1 = "ofList" ∨ p1 = "mk"
        · rcases h2 with rfl | rfl <;> (
            cases as with
            | nil => exact False.elim h
            | cons wcs tail => cases tail with
              | cons _ _ => exact False.elim h
              | nil => cases hcs : wcs.toBV64? with
                | none => simp [hcs] at h
                | some _ =>
                  simp only [hcs] at h ⊢
                  rcases h with ⟨cps, hl, hwf, hc, hif⟩
                  refine ⟨cps, hl, hwf, hc, ?_⟩
                  by_cases hcap : strMaxCap ≤ (utf8EncodeList cps).length
                  · rw [ite_eq_left hcap] at hif ⊢; exact hX _ _ hif
                  · rw [ite_eq_right hcap] at hif ⊢
                    exact ⟨hif.1, fun r st' objs' c1 c2 c3 c4 c5 c6 =>
                      hK _ _ (hif.2 r st' objs' c1 c2 c3 c4 c5 c6)⟩)
        · by_cases h3 : p1 = "push"
          · subst h3; cases as with
            | nil => exact False.elim h
            | cons ws r1 => cases r1 with
              | nil => exact False.elim h
              | cons wc tail => cases tail with
                | cons _ _ => exact False.elim h
                | nil => cases hs : ws.toBV64? with
                  | none => simp [hs] at h
                  | some _ => cases hc : wc.toBits? 32 with
                    | none => simp [hs, hc] at h
                    | some c =>
                      simp only [hs, hc] at h ⊢
                      rcases h with ⟨k, hk, ha, hcan, hif⟩
                      refine ⟨k, hk, ha, hcan, ?_⟩
                      by_cases hcap :
                          strMaxCap ≤ (strPayload (σ.objs[k]'hk) ++ utf8EncodeBytes c.toNat).length
                      · rw [ite_eq_left hcap] at hif ⊢; exact hX _ _ hif
                      · rw [ite_eq_right hcap] at hif ⊢
                        exact ⟨hif.1, fun r st' c1 c2 c3 c4 c5 c6 =>
                          hK _ _ (hif.2 r st' c1 c2 c3 c4 c5 c6)⟩
          · by_cases h4 : p1 = "compare"
            · subst h4; cases as with
              | nil => exact False.elim h
              | cons w1 r1 => cases r1 with
                | nil => exact False.elim h
                | cons w2 tail => cases tail with
                  | cons _ _ => exact False.elim h
                  | nil => cases h1' : w1.toBV64? with
                    | none => simp [h1'] at h
                    | some s1 => cases h2' : w2.toBV64? with
                      | none => simp [h1', h2'] at h
                      | some s2 =>
                        simp only [h1', h2'] at h ⊢
                        by_cases heq : s1 = s2
                        · rw [ite_eq_left heq] at h ⊢; exact hK _ _ h
                        · rw [ite_eq_right heq] at h ⊢
                          rcases h with ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hk⟩
                          exact ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hK _ _ hk⟩
            · by_cases h5 : p1 = "get" ∨ p1 = "get!"
              · rcases h5 with rfl | rfl <;> (
                  cases as with
                  | nil => exact False.elim h
                  | cons ws r1 => cases r1 with
                    | nil => exact False.elim h
                    | cons wi tail => cases tail with
                      | cons _ _ => exact False.elim h
                      | nil => exact hpos 0#64 32 ws wi (Word.i64 0#64) h)
              · by_cases h6 : p1 = "get'" ∨ p1 = "decodeChar"
                · rcases h6 with rfl | rfl <;> (
                    cases as with
                    | nil => exact False.elim h
                    | cons ws r1 => cases r1 with
                      | nil => exact False.elim h
                      | cons wi r2 => cases r2 with
                        | nil => exact False.elim h
                        | cons _ tail => cases tail with
                          | cons _ _ => exact False.elim h
                          | nil => exact hpos 0#64 32 ws wi (Word.i64 0#64) h)
                · by_cases h7 : p1 = "next"
                  · subst h7; cases as with
                    | nil => exact False.elim h
                    | cons ws r1 => cases r1 with
                      | nil => exact False.elim h
                      | cons wi tail => cases tail with
                        | cons _ _ => exact False.elim h
                        | nil => exact hpos 1#64 64 ws wi (Word.i64 0#64) h
                  · by_cases h8 : p1 = "atEnd"
                    · subst h8; cases as with
                      | nil => exact False.elim h
                      | cons ws r1 => cases r1 with
                        | nil => exact False.elim h
                        | cons wi tail => cases tail with
                          | cons _ _ => exact False.elim h
                          | nil => exact hpos 2#64 8 ws wi (Word.i64 0#64) h
                    · by_cases h9 : p1 = "extract"
                      · subst h9; cases as with
                        | nil => exact False.elim h
                        | cons ws r1 => cases r1 with
                          | nil => exact False.elim h
                          | cons wb r2 => cases r2 with
                            | nil => exact False.elim h
                            | cons we tail => cases tail with
                              | cons _ _ => exact False.elim h
                              | nil => exact hpos 3#64 64 ws wb we h
                      · by_cases h10 : p1 = "getUTF8Byte" ∨ p1 = "getUtf8Byte"
                        · rcases h10 with rfl | rfl <;> (
                            cases as with
                            | nil => exact False.elim h
                            | cons ws r1 => cases r1 with
                              | nil => exact False.elim h
                              | cons wi r2 => cases r2 with
                                | nil => exact False.elim h
                                | cons _ tail => cases tail with
                                  | cons _ _ => exact False.elim h
                                  | nil => exact hpos 4#64 8 ws wi (Word.i64 0#64) h)
                        · have hne : p1 ≠ "toListImpl" ∧ p1 ≠ "data" ∧ p1 ≠ "ofList" ∧
                              p1 ≠ "mk" ∧ p1 ≠ "push" ∧ p1 ≠ "compare" ∧ p1 ≠ "get" ∧
                              p1 ≠ "get!" ∧ p1 ≠ "get'" ∧ p1 ≠ "decodeChar" ∧ p1 ≠ "next" ∧
                              p1 ≠ "atEnd" ∧ p1 ≠ "extract" ∧ p1 ≠ "getUTF8Byte" ∧
                              p1 ≠ "getUtf8Byte" := by
                            clear h hK hX hpos; simp_all
                          simp [hne] at h
    | cons p2 ps2 => cases ps2 with
      | nil =>
        by_cases hi : p1 = "Internal"
        · subst hi
          by_cases h1 : p2 = "get"
          · subst h1; cases as with
            | nil => exact False.elim h
            | cons ws r1 => cases r1 with
              | nil => exact False.elim h
              | cons wi tail => cases tail with
                | cons _ _ => exact False.elim h
                | nil => exact hpos 0#64 32 ws wi (Word.i64 0#64) h
          · by_cases h2 : p2 = "next"
            · subst h2; cases as with
              | nil => exact False.elim h
              | cons ws r1 => cases r1 with
                | nil => exact False.elim h
                | cons wi tail => cases tail with
                  | cons _ _ => exact False.elim h
                  | nil => exact hpos 1#64 64 ws wi (Word.i64 0#64) h
            · by_cases h3 : p2 = "atEnd"
              · subst h3; cases as with
                | nil => exact False.elim h
                | cons ws r1 => cases r1 with
                  | nil => exact False.elim h
                  | cons wi tail => cases tail with
                    | cons _ _ => exact False.elim h
                    | nil => exact hpos 2#64 8 ws wi (Word.i64 0#64) h
              · by_cases h4 : p2 = "extract"
                · subst h4; cases as with
                  | nil => exact False.elim h
                  | cons ws r1 => cases r1 with
                    | nil => exact False.elim h
                    | cons wb r2 => cases r2 with
                      | nil => exact False.elim h
                      | cons we tail => cases tail with
                        | cons _ _ => exact False.elim h
                        | nil => exact hpos 3#64 64 ws wb we h
                · by_cases h5 : p2 = "getUTF8Byte"
                  · subst h5; cases as with
                    | nil => exact False.elim h
                    | cons ws r1 => cases r1 with
                      | nil => exact False.elim h
                      | cons wi r2 => cases r2 with
                        | nil => exact False.elim h
                        | cons _ tail => cases tail with
                          | cons _ _ => exact False.elim h
                          | nil => exact hpos 4#64 8 ws wi (Word.i64 0#64) h
                  · have hne : p2 ≠ "get" ∧ p2 ≠ "next" ∧ p2 ≠ "atEnd" ∧
                        p2 ≠ "extract" ∧ p2 ≠ "getUTF8Byte" := ⟨h1, h2, h3, h4, h5⟩
                    simp [hne] at h
        · by_cases hp : p1 = "Pos" ∧ p2 = "next"
          · rcases hp with ⟨rfl, rfl⟩
            cases as with
            | nil => exact False.elim h
            | cons ws r1 => cases r1 with
              | nil => exact False.elim h
              | cons wi r2 => cases r2 with
                | nil => exact False.elim h
                | cons _ tail => cases tail with
                  | cons _ _ => exact False.elim h
                  | nil => exact hpos 1#64 64 ws wi (Word.i64 0#64) h
          · have hne : p1 ≠ "Internal" ∧ ¬(p1 = "Pos" ∧ p2 = "next") := ⟨hi, hp⟩
            by_cases hp1 : p1 = "Pos"
            · subst hp1
              have h2 : p2 ≠ "next" := fun he => hp ⟨rfl, he⟩
              simp [h2] at h
            · simp [hi, hp1] at h
      | cons p3 ps3 => cases ps3 with
        | cons _ _ => simp at h
        | nil =>
          by_cases hpr : p1 = "Pos" ∧ p2 = "Raw"
          · rcases hpr with ⟨rfl, rfl⟩
            by_cases h1 : p3 = "get" ∨ p3 = "get!"
            · rcases h1 with rfl | rfl <;> (
                cases as with
                | nil => exact False.elim h
                | cons ws r1 => cases r1 with
                  | nil => exact False.elim h
                  | cons wi tail => cases tail with
                    | cons _ _ => exact False.elim h
                    | nil => exact hpos 0#64 32 ws wi (Word.i64 0#64) h)
            · by_cases h2 : p3 = "get'"
              · subst h2; cases as with
                | nil => exact False.elim h
                | cons ws r1 => cases r1 with
                  | nil => exact False.elim h
                  | cons wi r2 => cases r2 with
                    | nil => exact False.elim h
                    | cons _ tail => cases tail with
                      | cons _ _ => exact False.elim h
                      | nil => exact hpos 0#64 32 ws wi (Word.i64 0#64) h
              · by_cases h3 : p3 = "next"
                · subst h3; cases as with
                  | nil => exact False.elim h
                  | cons ws r1 => cases r1 with
                    | nil => exact False.elim h
                    | cons wi tail => cases tail with
                      | cons _ _ => exact False.elim h
                      | nil => exact hpos 1#64 64 ws wi (Word.i64 0#64) h
                · by_cases h4 : p3 = "next'"
                  · subst h4; cases as with
                    | nil => exact False.elim h
                    | cons ws r1 => cases r1 with
                      | nil => exact False.elim h
                      | cons wi r2 => cases r2 with
                        | nil => exact False.elim h
                        | cons _ tail => cases tail with
                          | cons _ _ => exact False.elim h
                          | nil => exact hpos 1#64 64 ws wi (Word.i64 0#64) h
                  · by_cases h5 : p3 = "atEnd"
                    · subst h5; cases as with
                      | nil => exact False.elim h
                      | cons ws r1 => cases r1 with
                        | nil => exact False.elim h
                        | cons wi tail => cases tail with
                          | cons _ _ => exact False.elim h
                          | nil => exact hpos 2#64 8 ws wi (Word.i64 0#64) h
                    · by_cases h6 : p3 = "isValid"
                      · subst h6; cases as with
                        | nil => exact False.elim h
                        | cons ws r1 => cases r1 with
                          | nil => exact False.elim h
                          | cons wi tail => cases tail with
                            | cons _ _ => exact False.elim h
                            | nil => exact hpos 5#64 8 ws wi (Word.i64 0#64) h
                      · by_cases h7 : p3 = "extract"
                        · subst h7; cases as with
                          | nil => exact False.elim h
                          | cons ws r1 => cases r1 with
                            | nil => exact False.elim h
                            | cons wb r2 => cases r2 with
                              | nil => exact False.elim h
                              | cons we tail => cases tail with
                                | cons _ _ => exact False.elim h
                                | nil => exact hpos 3#64 64 ws wb we h
                        · have hne : p3 ≠ "get" ∧ p3 ≠ "get!" ∧ p3 ≠ "get'" ∧
                              p3 ≠ "next" ∧ p3 ≠ "next'" ∧ p3 ≠ "atEnd" ∧
                              p3 ≠ "isValid" ∧ p3 ≠ "extract" := by
                            clear h hK hX hpos; simp_all
                          simp [hne] at h
          · by_cases hp1 : p1 = "Pos"
            · subst hp1
              have h2 : p2 ≠ "Raw" := fun he => hpr ⟨rfl, he⟩
              simp [h2] at h
            · simp [hp1] at h

theorem HPrim.wp_mono {rt : BitVec 64} {name : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HPrim.wp rt name as K₁ X₁ σ) : HPrim.wp rt name as K₂ X₂ σ := by
  unfold HPrim.wp at h ⊢
  generalize splitDot name = parts at h ⊢
  revert h
  split
  · exact HNatPrimWp_mono hK hX _ _ _
  · exact Or.imp (HArrayPrimWp_mono hK hX) (HArrayPrimExtWp_mono hK hX)
  · exact Or.imp (HStringPrimWp_mono hK hX) (HStringPrimExtWp_mono hK hX)
  · exact Or.imp (HByteArrayPrimWp_mono hK hX) (HByteArrayPrimExtWp_mono hK hX)
  · exact HCharPrimWp_mono hK
  · exact HIntPrimWp_mono hK
  · exact HInt64PrimWp_mono hK
  · exact hK _ _
  · intro h
    have hstep : ∀ w : Word,
        (match w.toBV64? with
         | some x =>
           if (x &&& 1#64) ≠ 0#64 then K₁ (Word.i64 x) σ
           else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
             K₁ (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
         | none => False) →
        (match w.toBV64? with
         | some x =>
           if (x &&& 1#64) ≠ 0#64 then K₂ (Word.i64 x) σ
           else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
             K₂ (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
         | none => False) := by
      intro w h'
      cases hw : w.toBV64? with
      | none => simp [hw] at h'
      | some x =>
        simp only [hw] at h' ⊢
        by_cases hsc : (x &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h' ⊢; exact hK _ _ h'
        · rw [ite_eq_right hsc] at h' ⊢
          rcases h' with ⟨o, hm, ha, hwf, hk⟩; exact ⟨o, hm, ha, hwf, hK _ _ hk⟩
    cases as with
    | nil => simp at h
    | cons a tail => cases tail with
      | nil => exact hstep a (by simpa using h)
      | cons b tail2 => cases tail2 with
        | nil => exact hstep b (by simpa using h)
        | cons _ _ => simp at h
  · intro h
    cases as with
    | nil => simp at h
    | cons w tail => cases tail with
      | cons _ _ => simp at h
      | nil =>
        change (if w.toBV64?.isSome then X₁ panicOobCode σ else False) at h
        change (if w.toBV64?.isSome then X₂ panicOobCode σ else False)
        by_cases hbv : w.toBV64?.isSome = true
        · rw [ite_eq_left hbv] at h ⊢; exact hX _ _ h
        · rw [ite_eq_right hbv] at h; exact False.elim h
  · split
    · split
      · intro h
        cases as with
        | nil => simp at h
        | cons wa tl => cases tl with
          | cons _ _ => simp at h
          | nil =>
            refine HUintPrimWp_mono (fun nw σ1 hnat => ?_) h
            cases hn : nw.toBV64? with
            | none => simp [hn] at hnat
            | some _ => simp only [hn] at hnat ⊢; exact HNatReprFastWp_mono hK hX hnat
      · intro h
        exact HUintPrimWp_mono hK h
    · exact False.elim
  · intro h; simp at h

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
  have hfast : natBinFast? "add" a b = some (Word.i64 ((a - 1#64) + b)) := by
    simp [natBinFast?, hne, hnoovf]
  simpa [HNatPrimWp, natBinSlowInfo?, Word.i64, Word.toBV64?, hfast] using hK

end LeanQbe.T.LeanLCNF.Sem
