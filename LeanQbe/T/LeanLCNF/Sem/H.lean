module
public import LeanQbe.T.LeanLCNF.Sem.HBase
public import LeanQbe.T.LeanLCNF.Sem.HPrim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
public import LeanQbe.T.Logic.ProofKit
set_option autoImplicit false
public section
namespace LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open Std.ExtHashMap
/-- Weakest precondition of `LcVal` bound at type `ty`. -/
@[expose] def HVal.wp (Δ : HEnv) (rt : BitVec 64) (ρ : HValEnv) (ty : LcTy)
    (v : LcVal) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match v with
  | .lit (.nat n) =>
    if n < 2 ^ 63 then K (Word.i64 (BitVec.ofNat 64 (2 * n + 1))) σ
    else
      let limbs := natToLimbs n
      let bytes := 16 + 8 * max 1 limbs.length
      limbs.length ≤ mpzMaxLimbs ∧
      canAllocBytes σ.st bytes ∧ σ.objs.length + 1 ≤ σ.st.workCap ∧
      (∀ o ∈ σ.objs, o.Wf) ∧ lcnfHeapClosed σ.objs ∧
      ∀ p st' objs',
        st'.PreservesCallMeta σ.st → st'.workCap = σ.st.workCap →
        st'.rem ≤ σ.st.rem → σ.st.rem - bytes ≤ st'.rem →
        natRep p n objs' → (∃ o ∈ objs', o.addr = p ∧ o.Wf ∧ o.rc = 0#32) →
        (objs' = σ.objs ∧ st' = σ.st ∨
          ∃ newObj : LcnfObj, objs' = newObj :: σ.objs ∧ newObj.addr = p ∧
            newObj.Wf ∧ newObj.rc = 0#32 ∧ newObj.childFields = [] ∧ (∀ o ∈ σ.objs, o.addr ≠ p)) →
        K (Word.i64 p) { σ with st := st', objs := objs' }
  | .lit (.scalar n) => K ⟨ty.toTTy, BitVec.ofNat ty.width n⟩ σ
  | .lit (.str s) =>
    let bs := s.toUTF8.toList
    let bytes := strAllocBytes (bs.length + 1)
    bs.length < strMaxCap ∧ s.length < 2 ^ 64 ∧
    canAllocBytes σ.st bytes ∧ σ.objs.length + 1 ≤ σ.st.workCap ∧
    (∀ o ∈ σ.objs, o.Wf) ∧ lcnfHeapClosed σ.objs ∧
    ∀ p st' objs',
      st'.PreservesCallMeta σ.st → st'.workCap = σ.st.workCap →
      st'.rem ≤ σ.st.rem → σ.st.rem - bytes ≤ st'.rem →
      (∃ o ∈ objs', o.addr = p ∧ o.Wf ∧ StrCanon o ∧ o.rc = 0#32 ∧
        strPayload o = bs ∧ o.strLen = s.length) →
      (objs' = σ.objs ∧ st' = σ.st ∨
        ∃ newObj : LcnfObj, objs' = newObj :: σ.objs ∧ newObj.addr = p ∧
          newObj.Wf ∧ newObj.rc = 0#32 ∧ newObj.childFields = [] ∧ (∀ o ∈ σ.objs, o.addr ≠ p)) →
      K (Word.i64 p) { σ with st := st', objs := objs' }
  | .erased => K ⟨ty.toTTy, BitVec.ofNat ty.width (if ty.isScalar then 0 else 1)⟩ σ
  | .ap f as =>
    match ρ.evalArgOwn (.var f), ρ.evalArgsOwn as with
    | some fw, some ws =>
      if 1 + as.length ≤ regArgs then
        ∃ (P : HPost) (E : HXPost),
          Δ (applySym as.length) (fw :: ws) σ P E ∧
          (∀ r σ', P r σ' → K r σ') ∧ (∀ c σ', E c σ' → X c σ')
      else
        ∀ (extraArgs' : List (BitVec 64)) (hlen : extraArgs'.length = rtExtraSlots),
          let σ_call : HState :=
            { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen } }
          ∃ (P : HPost) (E : HXPost),
            Δ (applySym as.length) (fw :: ws) σ_call P E ∧
            (∀ r σ', P r σ' → K r σ') ∧ (∀ c σ', E c σ' → X c σ')
    | _, _ => False
  | .ctor ci as =>
    if ci.isScalar then
      K ⟨ty.toTTy, BitVec.ofNat ty.width (if ty.isScalar then ci.cidx else 2 * ci.cidx + 1)⟩ σ
    else
      match ρ.evalObjArgs as with
      | none => False
      | some vs =>
        vs.length = ci.size ∧ ci.cidx ≤ 244 ∧ ci.size < 256 ∧
        rtMinObjBytes ≤ ci.byteSize ∧ ci.byteSize < 65536 ∧
        canAllocBytes σ.st ci.byteSize ∧
        ∀ (p : BitVec 64) (st' : RtC0State) (scal : List UInt8),
          p ≠ 0#64 → p.toNat % 8 = 0 → (∀ o ∈ σ.objs, o.addr ≠ p) →
          st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → σ.st.rem - ci.byteSize ≤ st'.rem →
          scal.length = 8 * ci.usize + ci.ssize →
          let newObj : LcnfObj :=
            { addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
              fields := vs, scalarData := scal }
          K (Word.i64 p) { σ with st := st', objs := newObj :: σ.objs }
  | .oproj i x =>
    match ρ.getBV64? x with
    | some addr =>
      ∃ o ∈ σ.objs, o.addr = addr ∧ o.tag ≤ 244 ∧
        ∃ hi : i < o.fields.length, K (Word.i64 (o.fields[i]'hi)) σ
    | none => False
  | .uproj i x =>
    match ρ.getBV64? x with
    | some addr =>
      ∃ o ∈ σ.objs, o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ o.fields.length ≤ i ∧
        let bOff := 8 * (i - o.fields.length)
        bOff + 8 ≤ o.scalarData.length ∧ K (Word.i64 (readBitsLE 64 o.scalarData bOff)) σ
    | none => False
  | .sproj n off x =>
    match ρ.getBV64? x with
    | some addr =>
      ∃ o ∈ σ.objs, o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ o.fields.length ≤ n ∧
        let bOff := 8 * (n - o.fields.length) + off
        bOff + ty.toTTy.bytes ≤ o.scalarData.length ∧
        K ⟨ty.toTTy, readBitsLE ty.width o.scalarData bOff⟩ σ
    | none => False
  | .fap f as =>
    match ρ.evalArgsOwn as with
    | none => False
    | some ws =>
      if isPrimName f then HPrim.wp rt f ws K X σ
      else if as.length ≤ regArgs then
        ∃ (P : HPost) (E : HXPost),
          Δ f ws σ P E ∧
          (∀ r σ', P r σ' → ∃ r', r.toWidth ty.width = some r' ∧ K r' σ') ∧
          (∀ c σ', E c σ' → X c σ')
      else
        ∀ (extraArgs' : List (BitVec 64)) (hlen : extraArgs'.length = rtExtraSlots),
          let σ_call : HState :=
            { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen } }
          ∃ (P : HPost) (E : HXPost),
            Δ f ws σ_call P E ∧
            (∀ r σ', P r σ' → ∃ r', r.toWidth ty.width = some r' ∧ K r' σ') ∧
            (∀ c σ', E c σ' → X c σ')
  | .pap f as =>
    match ρ.evalArgsOwn as with
    | some ws =>
      ∃ (P : HPost) (E : HXPost),
        Δ (papSym f) ws σ P E ∧
        (∀ r σ', P r σ' → K r σ') ∧ (∀ c σ', E c σ' → X c σ')
    | none => False
  | .reset n x =>
    match ρ.getBV64? x with
    | some addr =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.tag ≤ 244 ∧ n ≤ o.fields.length ∧
        if o.rc = 1#32 then HResetRelease addr n K n σ
        else HDecN addr .object false 1 (K (Word.i64 1#64)) σ
    | none => False
  | .reuse x ci upd as =>
    match ρ.getBV64? x, ρ.evalObjArgs as with
    | some addr, some vs =>
      if (addr &&& 1#64) ≠ 0#64 then
        vs.length = ci.size ∧ ci.cidx ≤ 244 ∧ ci.size < 256 ∧
        rtMinObjBytes ≤ ci.byteSize ∧ ci.byteSize < 65536 ∧
        canAllocBytes σ.st ci.byteSize ∧
        ∀ (p : BitVec 64) (st' : RtC0State) (scal : List UInt8),
          p ≠ 0#64 → p.toNat % 8 = 0 → (∀ o ∈ σ.objs, o.addr ≠ p) →
          st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → σ.st.rem - ci.byteSize ≤ st'.rem →
          scal.length = 8 * ci.usize + ci.ssize →
          let newObj : LcnfObj :=
            { addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
              fields := vs, scalarData := scal }
          K (Word.i64 p) { σ with st := st', objs := newObj :: σ.objs }
      else
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.tag ≤ 244 ∧ ci.cidx ≤ 244 ∧ vs.length = o.fields.length ∧
          let o' : LcnfObj := { o with tag := if upd then ci.cidx else o.tag, fields := vs }
          K (Word.i64 addr) { σ with objs := σ.objs.set idx o' }
    | _, _ => False
  | .box t x =>
    match ρ.evalArgAt (.var x) t with
    | none => False
    | some w =>
      match t with
      | .uint64 | .usize | .float =>
        match w.toBV64? with
        | none => False
        | some v =>
          canAllocBytes σ.st 16 ∧
          ∀ (p : BitVec 64) (st' : RtC0State),
            p ≠ 0#64 → p.toNat % 8 = 0 → (∀ o ∈ σ.objs, o.addr ≠ p) →
            st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → σ.st.rem - 16 ≤ st'.rem →
            let newObj : LcnfObj :=
              { addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
                scalarData := writeNatLE v.toNat 8 }
            K (Word.i64 p) { σ with st := st', objs := newObj :: σ.objs }
      | .uint8 | .uint16 | .uint32 =>
        match (w.toWidth 64).bind Word.toBV64? with
        | some x64 => K (Word.i64 ((x64 <<< 1) ||| 1#64)) σ
        | none => False
      | _ => K w σ
  | .unbox x =>
    match ρ.getBV64? x with
    | some addr =>
      match ty with
      | .uint64 | .usize | .float =>
        ∃ o ∈ σ.objs, o.addr = addr ∧ o.Wf ∧ o.tag = 0 ∧ o.fields = [] ∧
          8 ≤ o.scalarData.length ∧ K (Word.i64 (readBitsLE 64 o.scalarData 0)) σ
      | _ => K ⟨ty.toTTy, (addr >>> 1).setWidth ty.width⟩ σ
    | none => False
  | .isShared x =>
    match ρ.getBV64? x with
    | some addr =>
      ∃ o ∈ σ.objs, o.addr = addr ∧ K (Word.i8 (if o.rc ≠ 1#32 then 1#8 else 0#8)) σ
    | none => False
mutual
/-- Total-correctness Tier-H weakest precondition of impure `LcCode`. -/
@[expose] def HWp (Δ : HEnv) (rt : BitVec 64) (retTy : LcTy)
    (J : HJEnv) (ρ : HValEnv) (Q : HPost) (X : HXPost) : LcCode → HState → Prop
  | .let_ x ty v k, σ =>
    HVal.wp Δ rt ρ ty v (fun r σ' => HWp Δ rt retTy J (ρ.set x ty r) Q X k σ') X σ
  | .jp j ps body k, σ =>
    ∀ (Jj : List Word → HState → Prop),
      (∀ as σ', paramsMatch ps as →
        HWp Δ rt retTy (J.set j Jj) (ρ.bindAll ps as) Q X body σ' → Jj as σ') →
      HWp Δ rt retTy (J.set j Jj) ρ Q X k σ
  | .jmp j as, σ =>
    match ρ.evalArgsOwn as with
    | some ws => J j ws σ
    | none => False
  | .cases x alts, σ =>
    ∃ tag, σ.casesTag ρ x tag ∧
      HWpCtorAlts Δ rt retTy J ρ Q X tag alts (HWpDfltAlts Δ rt retTy J ρ Q X alts) σ
  | .ret a, σ =>
    match ρ.evalArgAt a retTy with
    | some w => Q w σ
    | none => False
  | .unreach, σ => X (BitVec.ofNat 64 panicUnreachable) σ
  | .oset x i y k, σ =>
    match ρ.getBV64? x, (ρ.evalArgAt y .tobject).bind Word.toBV64? with
    | some addr, some yv =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.tag ≤ 244 ∧ i < o.fields.length ∧
        HWp Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with fields := o.fields.set i yv } }
    | _, _ => False
  | .uset x i y k, σ =>
    match ρ.getBV64? x, ρ.getBV64? y with
    | some addr, some yv =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.tag ≤ 244 ∧ o.fields.length ≤ i ∧
        let bOff := 8 * (i - o.fields.length)
        bOff + 8 ≤ o.scalarData.length ∧
        let scal' := writeBytesAt o.scalarData bOff (writeNatLE yv.toNat 8)
        HWp Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
    | _, _ => False
  | .sset x n off y ty k, σ =>
    match ρ.getBV64? x, (ρ.evalArgAt (.var y) ty).bind Word.toNat? with
    | some addr, some yNat =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.tag ≤ 244 ∧ o.fields.length ≤ n ∧
        let bOff := 8 * (n - o.fields.length) + off
        let nbytes := ty.toTTy.bytes
        bOff + nbytes ≤ o.scalarData.length ∧
        let scal' := writeBytesAt o.scalarData bOff (writeNatLE yNat nbytes)
        HWp Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
    | _, _ => False
  | .setTag x cidx k, σ =>
    match ρ.getBV64? x with
    | some addr =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.tag ≤ 244 ∧ cidx ≤ 244 ∧
        HWp Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx { o with tag := cidx } }
    | none => False
  | .inc x n chk k, σ =>
    match ρ.getTypedBV64? x with
    | some (ty, addr) =>
      if !ty.needsRc || n == 0 then HWp Δ rt retTy J ρ Q X k σ
      else if (addr &&& 1#64) ≠ 0#64 then
        chk = true ∧ ty = .tobject ∧ HWp Δ rt retTy J ρ Q X k σ
      else
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ (0 < o.rc.toInt → o.rc.toNat + n < 2 ^ 31 - 1) ∧
          let rc' := if 0 < o.rc.toInt then o.rc + BitVec.ofNat 32 n else o.rc
          HWp Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx (o.withRc rc') }
    | none => False
  | .dec x n chk k, σ =>
    match ρ.getTypedBV64? x with
    | some (ty, addr) => HDecN addr ty chk n (HWp Δ rt retTy J ρ Q X k) σ
    | none => False
  | .del x k, σ =>
    match ρ.getBV64? x with
    | some addr =>
      if (addr &&& 1#64) ≠ 0#64 then HWp Δ rt retTy J ρ Q X k σ
      else
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          σ.objs[idx].addr = addr ∧
          ∀ st', st'.PreservesMeta σ.st → st'.rem = σ.st.rem → st'.workBuf = σ.st.workBuf →
            HWp Δ rt retTy J ρ Q X k { σ with st := st', objs := σ.objs.eraseIdx idx }
    | none => False
/-- Pass 1 of `cases` dispatch: match the first `.ctor tag _` alternative, else invoke `kDflt`. -/
@[expose] def HWpCtorAlts (Δ : HEnv) (rt : BitVec 64) (retTy : LcTy)
    (J : HJEnv) (ρ : HValEnv) (Q : HPost) (X : HXPost) (tag : Nat) :
    List (LcPat × LcCode) → (HState → Prop) → HState → Prop
  | [], kDflt, σ => kDflt σ
  | (.ctor ci _, b) :: rest, kDflt, σ =>
    if ci = tag then HWp Δ rt retTy J ρ Q X b σ
    else HWpCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ
  | (.dflt, _) :: rest, kDflt, σ => HWpCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ
/-- Pass 2 of `cases` dispatch: enter the first `.dflt` alternative, or `False`. -/
@[expose] def HWpDfltAlts (Δ : HEnv) (rt : BitVec 64) (retTy : LcTy)
    (J : HJEnv) (ρ : HValEnv) (Q : HPost) (X : HXPost) : List (LcPat × LcCode) → HState → Prop
  | [], _ => False
  | (.dflt, b) :: _, σ => HWp Δ rt retTy J ρ Q X b σ
  | (.ctor _ _, _) :: rest, σ => HWpDfltAlts Δ rt retTy J ρ Q X rest σ
end
/-- Lift a Tier-H contract `S : HSpec` into a `LeanQbe.T.Spec (i64 :: as) [retTy]` (register-only
arguments `as.length ≤ regArgs`), framing arbitrary memory `R` and routing panics to
`X "lcnf_panic" [i64, i64] (rt, code, ())`. -/
@[expose] def liftSpec (S : HSpec) (as : List Ty) (retTy : Ty) : Spec (i64 :: as) [retTy] :=
  fun (rt, xs) m Q X =>
    ∃ (σ : HState) (R : Mem 64 → Prop),
      HInv rt σ ∧ (σ.mem rt ⋆ R) m ∧
      S (wordsOfTup xs) σ
        (fun r σ' =>
          ∃ h : r.1 = retTy, ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m')
        (fun c σ' =>
          ∀ m', (σ'.mem rt ⋆ R) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m')
/-- Decode spilled parameters (`params.drop regArgs`) from `rt->extra_args`. -/
@[expose] def spilledWords (extraArgs : List (BitVec 64)) : List Ty → List Word
  | [] => []
  | t :: ts =>
    match extraArgs with
    | [] => []
    | w :: ws =>
      let word : Word := match t with | .bits n => ⟨.bits n, w.setWidth n⟩ | _ => Word.i64 w
      word :: spilledWords ws ts
/-- Full declaration-signature lifting handling both register parameters (`0..4`) and spilled
parameters (`5..` in `st.extraArgs`). -/
@[expose] def liftDeclSpec (S : HSpec) (params : List LcParam) (retTy : LcTy) :
    Spec (i64 :: (params.map (·.ty.toTTy)).take regArgs) [retTy.toTTy] :=
  fun (rt, xs) m Q X =>
    let spilled := (params.map (·.ty.toTTy)).drop regArgs
    ∃ (σ : HState) (R : Mem 64 → Prop),
      spilled.length ≤ σ.st.extraArgs.length ∧
      HInv rt σ ∧ (σ.mem rt ⋆ R) m ∧
      S (wordsOfTup xs ++ spilledWords σ.st.extraArgs spilled) σ
        (fun r σ' =>
          ∃ h : r.1 = retTy.toTTy, ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m')
        (fun c σ' =>
          ∀ m', (σ'.mem rt ⋆ R) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m')
/-- Lift a Tier-H environment `Δ` for module `m` into a `LeanQbe.T.Env`, mapping `mangleLc d.name`
to `liftDeclSpec (Δ d.name) d.params d.retTy`. -/
@[expose] def liftEnv (m : LcModule) (Δ : HEnv) : Env :=
  fun sym as rs xs mem Q X =>
    ∃ d ∈ m.decls,
      mangleLc d.name = sym ∧
      ∃ (ha : (i64 :: (d.params.map (·.ty.toTTy)).take regArgs) = as)
        (hr : [d.retTy.toTTy] = rs),
        liftDeclSpec (Δ d.name) d.params d.retTy (ha ▸ xs) mem (hr ▸ Q) X
/-- Closed / acyclic Tier-H module correctness: every declaration satisfies its contract in `Δ`. -/
@[expose] def HModuleOk (Δ : HEnv) (m : LcModule) : Prop := ∀ d ∈ m.decls, ∀ rt as σ Q X,
    HInv rt σ → paramsMatch d.params as → Δ d.name as σ Q X →
    HWp Δ rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ
/-- Measure-indexed Tier-H module correctness for recursive / self-tail modules (feeds
`BudgetEnv.semScc` and `LinkedCertScc`). -/
@[expose] def HModuleOkIdx (Δ : Nat → HEnv) (m : LcModule) : Prop :=
  (∀ k, HEnv.le (Δ k) (Δ (k + 1))) ∧
  ∀ k, ∀ d ∈ m.decls, ∀ rt as σ Q X,
    HInv rt σ → paramsMatch d.params as → Δ k d.name as σ Q X →
    HWp (match k with | 0 => HEnv.bot | k' + 1 => Δ k')
      rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ
theorem HVal.wp_conseq {Δ₁ Δ₂ : HEnv} {rt : BitVec 64} {ρ : HValEnv} {ty : LcTy}
    {v : LcVal} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hΔ : HEnv.le Δ₁ Δ₂) (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ)
    {σ : HState} (h : HVal.wp Δ₁ rt ρ ty v K₁ X₁ σ) :
    HVal.wp Δ₂ rt ρ ty v K₂ X₂ σ := by
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      dsimp only [HVal.wp] at h ⊢
      by_cases hlt : n < 2 ^ 63
      · rw [ite_eq_left hlt] at h ⊢; exact hK _ _ h
      · rw [ite_eq_right hlt] at h ⊢
        rcases h with ⟨h1, h2, h3, h4, h5, hk⟩
        exact ⟨h1, h2, h3, h4, h5, fun p st' objs' a1 a2 a3 a4 a5 a6 a7 =>
          hK _ _ (hk p st' objs' a1 a2 a3 a4 a5 a6 a7)⟩
    | scalar _ => exact hK _ _ h
    | str _ =>
      dsimp only [HVal.wp] at h ⊢
      rcases h with ⟨h1, h2, h3, h4, h5, h6, hk⟩
      exact ⟨h1, h2, h3, h4, h5, h6, fun p st' objs' a1 a2 a3 a4 a5 a6 =>
        hK _ _ (hk p st' objs' a1 a2 a3 a4 a5 a6)⟩
  | erased => exact hK _ _ h
  | ap f as =>
    dsimp only [HVal.wp] at h ⊢
    cases hf : ρ.evalArgOwn (.var f) with
    | none => simp [hf] at h
    | some _ => cases has : ρ.evalArgsOwn as with
      | none => simp [hf, has] at h
      | some _ =>
        simp only [hf, has] at h ⊢
        by_cases hle : 1 + as.length ≤ regArgs
        · rw [ite_eq_left hle] at h ⊢
          rcases h with ⟨P, E, hcall, hP, hE⟩
          exact ⟨P, E, hΔ _ _ _ _ _ hcall, fun r σ' hp => hK _ _ (hP r σ' hp),
            fun c σ' he => hX _ _ (hE c σ' he)⟩
        · rw [ite_eq_right hle] at h ⊢
          intro extraArgs' hlen
          rcases h extraArgs' hlen with ⟨P, E, hcall, hP, hE⟩
          exact ⟨P, E, hΔ _ _ _ _ _ hcall, fun r σ' hp => hK _ _ (hP r σ' hp),
            fun c σ' he => hX _ _ (hE c σ' he)⟩
  | ctor ci as =>
    dsimp only [HVal.wp] at h ⊢
    by_cases hsc : ci.isScalar = true
    · rw [ite_eq_left hsc] at h ⊢; exact hK _ _ h
    · rw [ite_eq_right hsc] at h ⊢
      cases has : ρ.evalObjArgs as with
      | none => simp [has] at h
      | some _ =>
        simp only [has] at h ⊢
        rcases h with ⟨h1, h2, h3, h4, h5, h6, hk⟩
        exact ⟨h1, h2, h3, h4, h5, h6, fun p st' scal a1 a2 a3 a4 a5 a6 a7 =>
          hK _ _ (hk p st' scal a1 a2 a3 a4 a5 a6 a7)⟩
  | oproj i x =>
    dsimp only [HVal.wp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx] at h ⊢
      rcases h with ⟨o, hm, ha, ht, hi, hk⟩; exact ⟨o, hm, ha, ht, hi, hK _ _ hk⟩
  | uproj i x =>
    dsimp only [HVal.wp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx] at h ⊢
      rcases h with ⟨o, hm, ha, hwf, ht, hle, hsz, hk⟩
      exact ⟨o, hm, ha, hwf, ht, hle, hsz, hK _ _ hk⟩
  | sproj n off x =>
    dsimp only [HVal.wp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx] at h ⊢
      rcases h with ⟨o, hm, ha, hwf, ht, hle, hsz, hk⟩
      exact ⟨o, hm, ha, hwf, ht, hle, hsz, hK _ _ hk⟩
  | fap f as =>
    dsimp only [HVal.wp] at h ⊢
    cases has : ρ.evalArgsOwn as with
    | none => simp [has] at h
    | some _ =>
      simp only [has] at h ⊢
      by_cases hp : isPrimName f = true
      · rw [ite_eq_left hp] at h ⊢; exact HPrim.wp_mono hK hX h
      · rw [ite_eq_right hp] at h ⊢
        by_cases hle : as.length ≤ regArgs
        · rw [ite_eq_left hle] at h ⊢
          rcases h with ⟨P, E, hcall, hP, hE⟩
          refine ⟨P, E, hΔ _ _ _ _ _ hcall, fun r σ' hp' => ?_,
            fun c σ' he => hX _ _ (hE c σ' he)⟩
          rcases hP r σ' hp' with ⟨r', hr', hk⟩
          exact ⟨r', hr', hK _ _ hk⟩
        · rw [ite_eq_right hle] at h ⊢
          intro extraArgs' hlen
          rcases h extraArgs' hlen with ⟨P, E, hcall, hP, hE⟩
          refine ⟨P, E, hΔ _ _ _ _ _ hcall, fun r σ' hp' => ?_,
            fun c σ' he => hX _ _ (hE c σ' he)⟩
          rcases hP r σ' hp' with ⟨r', hr', hk⟩
          exact ⟨r', hr', hK _ _ hk⟩
  | pap f as =>
    dsimp only [HVal.wp] at h ⊢
    cases has : ρ.evalArgsOwn as with
    | none => simp [has] at h
    | some _ =>
      simp only [has] at h ⊢
      rcases h with ⟨P, E, hcall, hP, hE⟩
      exact ⟨P, E, hΔ _ _ _ _ _ hcall, fun r σ' hp => hK _ _ (hP r σ' hp),
        fun c σ' he => hX _ _ (hE c σ' he)⟩
  | reset n x =>
    dsimp only [HVal.wp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx] at h ⊢
      rcases h with ⟨idx, hidx, ha, ht, hle, hif⟩
      refine ⟨idx, hidx, ha, ht, hle, ?_⟩
      by_cases hrc : (σ.objs[idx]'hidx).rc = 1#32
      · rw [ite_eq_left hrc] at hif ⊢; exact HResetRelease_mono hK n σ hif
      · rw [ite_eq_right hrc] at hif ⊢; exact HDecN_mono (hK _) 1 σ hif
  | reuse x ci upd as =>
    dsimp only [HVal.wp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some addr => cases has : ρ.evalObjArgs as with
      | none => simp [hx, has] at h
      | some _ =>
        simp only [hx, has] at h ⊢
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢
          rcases h with ⟨h1, h2, h3, h4, h5, h6, hk⟩
          exact ⟨h1, h2, h3, h4, h5, h6, fun p st' scal a1 a2 a3 a4 a5 a6 a7 =>
            hK _ _ (hk p st' scal a1 a2 a3 a4 a5 a6 a7)⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, h1, h2, h3, h4, hk⟩
          exact ⟨idx, hidx, h1, h2, h3, h4, hK _ _ hk⟩
  | box t x =>
    dsimp only [HVal.wp] at h ⊢
    cases hx : ρ.evalArgAt (.var x) t with
    | none => simp [hx] at h
    | some w =>
      simp only [hx] at h ⊢
      cases t <;> simp only at h ⊢
      all_goals
        first
          | exact hK _ _ h
          | (cases hbv : w.toBV64? with
             | none => simp [hbv] at h
             | some _ =>
               simp only [hbv] at h ⊢
               exact ⟨h.1, fun p st' a1 a2 a3 a4 a5 a6 => hK _ _ (h.2 p st' a1 a2 a3 a4 a5 a6)⟩)
          | (cases hw : (w.toWidth 64).bind Word.toBV64? with
             | none => simp [hw] at h
             | some _ => simp only [hw] at h ⊢; exact hK _ _ h)
  | unbox x =>
    dsimp only [HVal.wp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx] at h ⊢
      cases ty <;> simp only at h ⊢
      all_goals
        first
          | exact hK _ _ h
          | (rcases h with ⟨o, hm, h1, hwf, h2, h3, h4, hk⟩;
             exact ⟨o, hm, h1, hwf, h2, h3, h4, hK _ _ hk⟩)
  | isShared x =>
    dsimp only [HVal.wp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx] at h ⊢
      rcases h with ⟨o, hm, ha, hk⟩; exact ⟨o, hm, ha, hK _ _ hk⟩
mutual
/-- Unified consequence / monotonicity theorem for `HWp` in `Δ`, `J`, `Q`, and `X`. -/
theorem HWp_conseq {Δ₁ Δ₂ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q₁ Q₂ : HPost} {X₁ X₂ : HXPost}
    (hΔ : HEnv.le Δ₁ Δ₂) (hQ : ∀ r σ, Q₁ r σ → Q₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) :
    ∀ (c : LcCode) {J₁ J₂ : HJEnv}, HJEnv.le J₁ J₂ → ∀ (ρ : HValEnv) (σ : HState),
      HWp Δ₁ rt retTy J₁ ρ Q₁ X₁ c σ → HWp Δ₂ rt retTy J₂ ρ Q₂ X₂ c σ
  | .let_ x ty v k, _, _, hJ, ρ, σ, h =>
    HVal.wp_conseq hΔ (fun r σ' hk => HWp_conseq hΔ hQ hX k hJ (ρ.set x ty r) σ' hk) hX h
  | .jp j ps body k, _, _, hJ, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    intro Jj hcl
    refine HWp_conseq hΔ hQ hX k (HJEnv.le_set hJ j Jj) ρ σ (h Jj fun as σ' hpm hb => ?_)
    exact hcl as σ' hpm
      (HWp_conseq hΔ hQ hX body (HJEnv.le_set hJ j Jj) (ρ.bindAll ps as) σ' hb)
  | .jmp j as, _, _, hJ, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    cases has : ρ.evalArgsOwn as with
    | none => simp [has] at h
    | some ws => simp only [has] at h ⊢; exact hJ j ws σ h
  | .cases x alts, _, _, hJ, ρ, σ, ⟨tag, htag, halts⟩ =>
    ⟨tag, htag, HWpCtorAlts_conseq hΔ hQ hX tag alts
      (fun σ' hd => HWpDfltAlts_conseq hΔ hQ hX alts hJ ρ σ' hd) hJ ρ σ halts⟩
  | .ret a, _, _, _, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    cases ha : ρ.evalArgAt a retTy with
    | none => simp [ha] at h
    | some w => simp only [ha] at h ⊢; exact hQ w σ h
  | .unreach, _, _, _, _, σ, h => hX _ σ h
  | .oset x i y k, _, _, hJ, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ => cases hy : (ρ.evalArgAt y .tobject).bind Word.toBV64? with
      | none => simp [hx, hy] at h
      | some _ =>
        simp only [hx, hy] at h ⊢
        rcases h with ⟨idx, hidx, h1, h2, h3, hk⟩
        exact ⟨idx, hidx, h1, h2, h3, HWp_conseq hΔ hQ hX k hJ ρ _ hk⟩
  | .uset x i y k, _, _, hJ, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ => cases hy : ρ.getBV64? y with
      | none => simp [hx, hy] at h
      | some _ =>
        simp only [hx, hy] at h ⊢
        rcases h with ⟨idx, hidx, h1, h2, h3, h4, hk⟩
        exact ⟨idx, hidx, h1, h2, h3, h4, HWp_conseq hΔ hQ hX k hJ ρ _ hk⟩
  | .sset x n off y ty k, _, _, hJ, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ => cases hy : (ρ.evalArgAt (.var y) ty).bind Word.toNat? with
      | none => simp [hx, hy] at h
      | some _ =>
        simp only [hx, hy] at h ⊢
        rcases h with ⟨idx, hidx, h1, h2, h3, h4, hk⟩
        exact ⟨idx, hidx, h1, h2, h3, h4, HWp_conseq hΔ hQ hX k hJ ρ _ hk⟩
  | .setTag x cidx k, _, _, hJ, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx] at h ⊢
      rcases h with ⟨idx, hidx, h1, h2, h3, hk⟩
      exact ⟨idx, hidx, h1, h2, h3, HWp_conseq hΔ hQ hX k hJ ρ _ hk⟩
  | .inc x n chk k, _, _, hJ, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    cases hx : ρ.getTypedBV64? x with
    | none => simp [hx] at h
    | some p =>
      rcases p with ⟨ty, addr⟩
      simp only [hx] at h ⊢
      by_cases hskip : (!ty.needsRc || n == 0) = true
      · rw [ite_eq_left hskip] at h ⊢; exact HWp_conseq hΔ hQ hX k hJ ρ σ h
      · rw [ite_eq_right hskip] at h ⊢
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢; exact ⟨h.1, h.2.1, HWp_conseq hΔ hQ hX k hJ ρ σ h.2.2⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, h1, hwf, h2, hk⟩
          exact ⟨idx, hidx, h1, hwf, h2, HWp_conseq hΔ hQ hX k hJ ρ _ hk⟩
  | .dec x n chk k, _, _, hJ, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    cases hx : ρ.getTypedBV64? x with
    | none => simp [hx] at h
    | some p =>
      rcases p with ⟨ty, addr⟩
      simp only [hx] at h ⊢
      exact HDecN_mono (fun σ' hk => HWp_conseq hΔ hQ hX k hJ ρ σ' hk) n σ h
  | .del x k, _, _, hJ, ρ, σ, h => by
    dsimp only [HWp] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some addr =>
      simp only [hx] at h ⊢
      by_cases hsc : (addr &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hsc] at h ⊢; exact HWp_conseq hΔ hQ hX k hJ ρ σ h
      · rw [ite_eq_right hsc] at h ⊢
        rcases h with ⟨idx, hidx, ha, hk⟩
        exact ⟨idx, hidx, ha, fun st' h1 h2 h3 =>
          HWp_conseq hΔ hQ hX k hJ ρ _ (hk st' h1 h2 h3)⟩
theorem HWpCtorAlts_conseq {Δ₁ Δ₂ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q₁ Q₂ : HPost} {X₁ X₂ : HXPost}
    (hΔ : HEnv.le Δ₁ Δ₂) (hQ : ∀ r σ, Q₁ r σ → Q₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : HState → Prop},
      (∀ σ, kD₁ σ → kD₂ σ) → ∀ {J₁ J₂ : HJEnv}, HJEnv.le J₁ J₂ → ∀ (ρ : HValEnv) (σ : HState),
      HWpCtorAlts Δ₁ rt retTy J₁ ρ Q₁ X₁ tag alts kD₁ σ →
      HWpCtorAlts Δ₂ rt retTy J₂ ρ Q₂ X₂ tag alts kD₂ σ
  | [], _, _, hkD, _, _, _, _, σ, h => hkD σ h
  | (.ctor ci _, b) :: rest, _, _, hkD, _, _, hJ, ρ, σ, h => by
    dsimp only [HWpCtorAlts] at h ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢; exact HWp_conseq hΔ hQ hX b hJ ρ σ h
    · rw [ite_eq_right hci] at h ⊢; exact HWpCtorAlts_conseq hΔ hQ hX tag rest hkD hJ ρ σ h
  | (.dflt, _) :: rest, _, _, hkD, _, _, hJ, ρ, σ, h =>
    HWpCtorAlts_conseq hΔ hQ hX tag rest hkD hJ ρ σ h
theorem HWpDfltAlts_conseq {Δ₁ Δ₂ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q₁ Q₂ : HPost} {X₁ X₂ : HXPost}
    (hΔ : HEnv.le Δ₁ Δ₂) (hQ : ∀ r σ, Q₁ r σ → Q₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) :
    ∀ (alts : List (LcPat × LcCode)) {J₁ J₂ : HJEnv}, HJEnv.le J₁ J₂ →
      ∀ (ρ : HValEnv) (σ : HState), HWpDfltAlts Δ₁ rt retTy J₁ ρ Q₁ X₁ alts σ →
      HWpDfltAlts Δ₂ rt retTy J₂ ρ Q₂ X₂ alts σ
  | [], _, _, _, _, _, h => False.elim h
  | (.dflt, b) :: _, _, _, hJ, ρ, σ, h => HWp_conseq hΔ hQ hX b hJ ρ σ h
  | (.ctor _ _, _) :: rest, _, _, hJ, ρ, σ, h =>
    HWpDfltAlts_conseq hΔ hQ hX rest hJ ρ σ h
end
/-- Postcondition / exit-postcondition monotonicity of `HWp`. -/
theorem HWp_mono {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {J : HJEnv} {ρ : HValEnv}
    {Q₁ Q₂ : HPost} {X₁ X₂ : HXPost} {c : LcCode} {σ : HState}
    (hQ : ∀ r σ', Q₁ r σ' → Q₂ r σ') (hX : ∀ e σ', X₁ e σ' → X₂ e σ')
    (h : HWp Δ rt retTy J ρ Q₁ X₁ c σ) : HWp Δ rt retTy J ρ Q₂ X₂ c σ :=
  HWp_conseq (HEnv.le_refl Δ) hQ hX c (HJEnv.le_refl J) ρ σ h
/-- Environment monotonicity of `HWp`. -/
theorem HWp_env_mono {Δ₁ Δ₂ : HEnv} {rt : BitVec 64} {retTy : LcTy} {J : HJEnv} {ρ : HValEnv}
    {Q : HPost} {X : HXPost} {c : LcCode} {σ : HState}
    (hΔ : HEnv.le Δ₁ Δ₂) (h : HWp Δ₁ rt retTy J ρ Q X c σ) :
    HWp Δ₂ rt retTy J ρ Q X c σ :=
  HWp_conseq hΔ (fun _ _ h => h) (fun _ _ h => h) c (HJEnv.le_refl J) ρ σ h
/-- Join-environment monotonicity of `HWp`. -/
theorem HWp_jp_mono {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {J₁ J₂ : HJEnv} {ρ : HValEnv}
    {Q : HPost} {X : HXPost} {c : LcCode} {σ : HState}
    (hJ : HJEnv.le J₁ J₂) (h : HWp Δ rt retTy J₁ ρ Q X c σ) :
    HWp Δ rt retTy J₂ ρ Q X c σ :=
  HWp_conseq (HEnv.le_refl Δ) (fun _ _ h => h) (fun _ _ h => h) c hJ ρ σ h
/-- Pure-proposition frame rule for `HWp`. -/
theorem HWp_frame_pure {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {J : HJEnv} {ρ : HValEnv}
    {Q : HPost} {X : HXPost} {c : LcCode} {σ : HState} {φ : Prop}
    (hφ : φ) (h : HWp Δ rt retTy J ρ Q X c σ) :
    HWp Δ rt retTy J ρ (fun r σ' => φ ∧ Q r σ') (fun e σ' => φ ∧ X e σ') c σ :=
  HWp_mono (fun _ _ hq => ⟨hφ, hq⟩) (fun _ _ hx => ⟨hφ, hx⟩) h
/-- Measure-indexed join-point induction rule (mirrors `T.wp_loop_group`). -/
theorem HWp_jp_loop {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {J : HJEnv} {ρ : HValEnv}
    {Q : HPost} {X : HXPost} {j : Nat} {ps : List LcParam} {body k : LcCode} {σ : HState}
    (Inv : Nat → List Word → HState → Prop) (hpm : ∀ n as σ', Inv n as σ' → paramsMatch ps as)
    (hbody : ∀ (Jj : List Word → HState → Prop) n as σ',
      (∀ n' ys σ'', n' < n → Inv n' ys σ'' → Jj ys σ'') → Inv n as σ' →
      HWp Δ rt retTy (J.set j Jj) (ρ.bindAll ps as) Q X body σ')
    (hk : ∀ (Jj : List Word → HState → Prop), (∀ n as σ', Inv n as σ' → Jj as σ') →
      HWp Δ rt retTy (J.set j Jj) ρ Q X k σ) :
    HWp Δ rt retTy J ρ Q X (.jp j ps body k) σ := by
  dsimp only [HWp]
  intro Jj hcl
  refine hk Jj fun n => ?_
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro as σ' hinv
    exact hcl as σ' (hpm n as σ' hinv)
      (hbody Jj n as σ' (fun n' ys σ'' hlt hi => ih n' hlt ys σ'' hi) hinv)
/-- Non-recursive join-point introduction rule (mirrors `T.wp_join_group`). -/
theorem HWp_jp_rule {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {J : HJEnv} {ρ : HValEnv}
    {Q : HPost} {X : HXPost} {j : Nat} {ps : List LcParam} {body k : LcCode} {σ : HState}
    (P : List Word → HState → Prop) (hpm : ∀ as σ', P as σ' → paramsMatch ps as)
    (hbody : ∀ (Jj : List Word → HState → Prop) as σ', P as σ' →
      HWp Δ rt retTy (J.set j Jj) (ρ.bindAll ps as) Q X body σ')
    (hk : ∀ (Jj : List Word → HState → Prop), (∀ as σ', P as σ' → Jj as σ') →
      HWp Δ rt retTy (J.set j Jj) ρ Q X k σ) :
    HWp Δ rt retTy J ρ Q X (.jp j ps body k) σ :=
  HWp_jp_loop (fun _ => P) (fun _ => hpm) (fun Jj _ as σ' _ h => hbody Jj as σ' h)
    (fun Jj hJ => hk Jj (hJ 0))
/-- `Spec.Mono` for `liftSpec`. -/
theorem liftSpec_mono (S : HSpec) (hS : S.Mono) (as : List Ty) (retTy : Ty) :
    (liftSpec S as retTy).Mono := by
  rintro ⟨rt, xs⟩ m Q₁ Q₂ X₁ X₂ hQ hX ⟨σ, R, hinv, hm, hs⟩
  refine ⟨σ, R, hinv, hm, hS _ σ _ _ _ _ ?_ ?_ hs⟩
  · rintro r σ' ⟨heq, hk⟩; exact ⟨heq, fun m' hinv' hm' => hQ _ m' (hk m' hinv' hm')⟩
  · intro c σ' hk m' hm'; exact hX _ _ _ m' (hk m' hm')
/-- `Spec.Mono` for `liftDeclSpec`. -/
theorem liftDeclSpec_mono (S : HSpec) (hS : S.Mono) (params : List LcParam) (retTy : LcTy) :
    (liftDeclSpec S params retTy).Mono := by
  rintro ⟨rt, xs⟩ m Q₁ Q₂ X₁ X₂ hQ hX ⟨σ, R, hsp, hinv, hm, hs⟩
  refine ⟨σ, R, hsp, hinv, hm, hS _ σ _ _ _ _ ?_ ?_ hs⟩
  · rintro r σ' ⟨heq, hk⟩; exact ⟨heq, fun m' hinv' hm' => hQ _ m' (hk m' hinv' hm')⟩
  · intro c σ' hk m' hm'; exact hX _ _ _ m' (hk m' hm')
/-- Refinement monotonicity of `liftSpec` in `S`. -/
theorem liftSpec_of_le {S₁ S₂ : HSpec} (hle : HSpec.le S₁ S₂) (as : List Ty) (retTy : Ty)
    {xs : Tup Val (i64 :: as)} {m : Mem 64} {Q : Post [retTy]} {X : XPost}
    (h : liftSpec S₁ as retTy xs m Q X) : liftSpec S₂ as retTy xs m Q X := by
  rcases xs with ⟨rt, args⟩; rcases h with ⟨σ, R, hinv, hm, hs⟩
  exact ⟨σ, R, hinv, hm, hle _ σ _ _ hs⟩
/-- Refinement monotonicity of `liftDeclSpec` in `S`. -/
theorem liftDeclSpec_of_le {S₁ S₂ : HSpec} (hle : HSpec.le S₁ S₂)
    (params : List LcParam) (retTy : LcTy)
    {xs : Tup Val (i64 :: (params.map (·.ty.toTTy)).take regArgs)}
    {m : Mem 64} {Q : Post [retTy.toTTy]} {X : XPost}
    (h : liftDeclSpec S₁ params retTy xs m Q X) : liftDeclSpec S₂ params retTy xs m Q X := by
  rcases xs with ⟨rt, args⟩; rcases h with ⟨σ, R, hsp, hinv, hm, hs⟩
  exact ⟨σ, R, hsp, hinv, hm, hle _ σ _ _ hs⟩
private theorem sep_elim_l {P F : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ F) m) :
    ∃ m₁, P m₁ ∧ (Eq m₁ ⋆ F) m := by
  have h1 : ((fun ma => ∃ m₁, P m₁ ∧ Eq m₁ ma) ⋆ F) m :=
    sep_mono (fun ma hma => ⟨ma, hma, rfl⟩) h
  obtain ⟨m₁, hm₁⟩ := sep_ex_l.mp h1
  exact ⟨m₁, sep_pure_l.mp hm₁⟩
/-- Separation-logic frame rule for `liftSpec`: an arbitrary disjoint frame `F` can be added
to the memory footprint without modifying the Tier-H proof. -/
theorem liftSpec_frame (S : HSpec) (hS : S.Mono) (as : List Ty) (retTy : Ty)
    {xs : Tup Val (i64 :: as)} {m : Mem 64} {F : Mem 64 → Prop} {Q : Post [retTy]} {X : XPost}
    (h : ((fun m₀ => liftSpec S as retTy xs m₀
      (fun r m₁ => ∀ m', (Eq m₁ ⋆ F) m' → Q r m')
      (fun f cs ys m₁ => ∀ m', (Eq m₁ ⋆ F) m' → X f cs ys m')) ⋆ F) m) :
    liftSpec S as retTy xs m Q X := by
  rcases xs with ⟨rt, args⟩
  have h1 : ((fun m₀ => ∃ (σ : HState) (R : Mem 64 → Prop),
      (HInv rt σ ∧ S (wordsOfTup args) σ
        (fun r σ' => ∃ h : r.1 = retTy,
          ∀ m₁, HInv rt σ' → (σ'.mem rt ⋆ R) m₁ → ∀ m', (Eq m₁ ⋆ F) m' → Q (h ▸ r.2, ()) m')
        (fun c σ' =>
          ∀ m₁, (σ'.mem rt ⋆ R) m₁ →
            ∀ m', (Eq m₁ ⋆ F) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m')) ∧
      (σ.mem rt ⋆ R) m₀) ⋆ F) m :=
    sep_mono (fun _ ⟨σ, R, hinv, hm0, hs⟩ => ⟨σ, R, ⟨hinv, hs⟩, hm0⟩) h
  obtain ⟨σ, h2⟩ := sep_ex_l.mp h1
  obtain ⟨R, h3⟩ := sep_ex_l.mp h2
  obtain ⟨⟨hinv, hs⟩, hm⟩ := sep_pure_l.mp h3
  refine ⟨σ, R ⋆ F, hinv, sep_cast hm (by ac_rfl), hS _ σ _ _ _ _ ?_ ?_ hs⟩
  · rintro r σ' ⟨heq, hk⟩
    refine ⟨heq, fun m' hinv' hm' => ?_⟩
    obtain ⟨m₁, hm₁, heqF⟩ := sep_elim_l (sep_cast hm' (by ac_rfl) : ((σ'.mem rt ⋆ R) ⋆ F) m')
    exact hk m₁ hinv' hm₁ m' heqF
  · intro c σ' hk m' hm'
    obtain ⟨m₁, hm₁, heqF⟩ := sep_elim_l (sep_cast hm' (by ac_rfl) : ((σ'.mem rt ⋆ R) ⋆ F) m')
    exact hk m₁ hm₁ m' heqF
/-- Environment monotonicity of `liftEnv`. -/
theorem liftEnv_mono (m : LcModule) {Δ₁ Δ₂ : HEnv} (hΔ : HEnv.le Δ₁ Δ₂) :
    Env.le (liftEnv m Δ₁) (liftEnv m Δ₂) := by
  rintro sym as rs xs mem Q X ⟨d, hd, hsym, ha, hr, hspec⟩
  exact ⟨d, hd, hsym, ha, hr, liftDeclSpec_of_le (hΔ d.name) d.params d.retTy hspec⟩
/-- Lookup introduction rule for `liftEnv`. -/
theorem liftEnv_of_mem {m : LcModule} {Δ : HEnv} {d : LcDecl} (hd : d ∈ m.decls)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (h : liftDeclSpec (Δ d.name) d.params d.retTy xs mem Q X) : liftEnv m Δ (mangleLc d.name)
      (i64 :: (d.params.map (·.ty.toTTy)).take regArgs) [d.retTy.toTTy] xs mem Q X :=
  ⟨d, hd, rfl, rfl, rfl, h⟩
/-- When a declaration has `≤ regArgs` (`5`) parameters, `liftDeclSpec` reduces to `liftSpec`. -/
theorem liftDeclSpec_iff_liftSpec_of_le (S : HSpec) (params : List LcParam) (retTy : LcTy)
    (hlen : params.length ≤ regArgs)
    (xs : Tup Val (i64 :: (params.map (·.ty.toTTy)).take regArgs))
    (m : Mem 64) (Q : Post [retTy.toTTy]) (X : XPost) : liftDeclSpec S params retTy xs m Q X ↔
      liftSpec S ((params.map (·.ty.toTTy)).take regArgs) retTy.toTTy xs m Q X := by
  have hdrop : (params.map (·.ty.toTTy)).drop regArgs = [] := by
    apply List.drop_eq_nil_of_le
    simpa [List.length_map] using hlen
  rcases xs with ⟨rt, args⟩
  simp only [liftDeclSpec, liftSpec, hdrop, spilledWords, List.append_nil, List.length_nil,
    Nat.zero_le, true_and]
theorem HInv.of_preservesCallMeta {rt : BitVec 64} {σ : HState} {st' : RtC0State}
    (hinv : HInv rt σ) (hp : st'.PreservesCallMeta σ.st) :
    HInv rt { σ with st := st' } := by
  rcases hinv with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, h2, h3, h4, h5, h6⟩
  dsimp only [RtC0State.Bounded48] at h1 ⊢; rw [← hp.1]
  exact h1
theorem HInv.withExtraArgs {rt : BitVec 64} {σ : HState} (hinv : HInv rt σ)
    (extraArgs' : List (BitVec 64)) (hlen : extraArgs'.length = rtExtraSlots) :
    HInv rt { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen } } :=
  ⟨hinv.1, hinv.2⟩
theorem boxNat_and1_ne_zero (n : Nat) :
    (BitVec.ofNat 64 (2 * n + 1) &&& 1#64) ≠ 0#64 := by
  intro h
  have hm := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_zero] at hm
  change ((2 * n + 1) % 2 ^ 64 &&& 1) = 0 at hm
  rw [Nat.and_one_is_mod] at hm
  omega
theorem boxNat_rshift1_toNat {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * n + 1) >>> 1).toNat = n := by
  have hlt : 2 * n + 1 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega
theorem bv64_tagged_bits_eq_ofNat {w : Nat} (hw : w < 64) (v : BitVec w) :
    (BitVec.setWidth 64 v <<< 1 ||| 1#64) = BitVec.ofNat 64 (2 * v.toNat + 1) := by
  have hv : v.toNat < 2 ^ w := v.isLt
  have hp : 2 ^ w ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : 2 * v.toNat + 1 < 2 ^ 64 := by omega
  have hvlt : v.toNat < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]
  simp only [Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt, Nat.mul_comm v.toNat 2]
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have hpow : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow (by omega)
    have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt hpow
    have h1 : (1 : Nat).testBit (k + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rfl
    simp only [Nat.testBit_or, h1, Bool.or_false]
    have h2k : 2 * v.toNat = v.toNat * 2 := Nat.mul_comm _ _
    have h2k1 : 2 * v.toNat + 1 = v.toNat * 2 + 1 := by omega
    have lhs_eq : (2 * v.toNat).testBit (k + 1) = (v.toNat * 2).testBit (k + 1) := by
      rw [h2k]
    have rhs_eq : (2 * v.toNat + 1).testBit (k + 1) = (v.toNat * 2 + 1).testBit (k + 1) := by
      rw [h2k1]
    have hdiv2 : (v.toNat * 2 + 1) / 2 = v.toNat := by omega
    rw [lhs_eq, rhs_eq, Nat.testBit_succ, Nat.testBit_succ]
    simp [hdiv2]
theorem bv64_tagged_bits_and1 {w : Nat} (hw : w < 64) (v : BitVec w) :
    ((BitVec.setWidth 64 v <<< 1 ||| 1#64) &&& 1#64) ≠ 0#64 := by
  rw [bv64_tagged_bits_eq_ofNat hw v]
  exact boxNat_and1_ne_zero v.toNat
theorem bv64_tagged_bits_unbox {w : Nat} (hw : w < 64) (v : BitVec w) :
    BitVec.setWidth w ((BitVec.setWidth 64 v <<< 1 ||| 1#64) >>> 1) = v := by
  rw [bv64_tagged_bits_eq_ofNat hw v]
  have hp : 2 ^ w ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : v.toNat < 2 ^ 63 := Nat.lt_of_lt_of_le v.isLt hp
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, boxNat_rshift1_toNat hlt]
  exact Nat.mod_eq_of_lt v.isLt
theorem writeNatLE_length (n k : Nat) : (writeNatLE n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [writeNatLE, ih]
private theorem readNatLE_cons_succ (b : UInt8) (bs : List UInt8) (off k : Nat) :
    readNatLE (b :: bs) (off + 1) k = readNatLE bs off k := by
  induction k generalizing off with
  | zero => simp [readNatLE]
  | succ k ih =>
    simp only [readNatLE, List.getD_cons_succ]; rw [ih (off + 1)]
theorem readNatLE_writeNatLE (n k : Nat) :
    readNatLE (writeNatLE n k) 0 k = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [readNatLE, Nat.mod_one]
  | succ k ih =>
    simp only [readNatLE, writeNatLE, List.getD, List.getElem?_cons_zero,
      Option.getD_some, readNatLE_cons_succ]
    have hu8 : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      change (BitVec.ofNat 8 (n % 256)).toNat = n % 256
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))
    rw [hu8, ih (n / 256)]
    have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have h1 := Nat.div_add_mod n 256
    have h2 := Nat.div_add_mod (n / 256) (256 ^ k)
    have hlt1 : n % 256 < 256 := Nat.mod_lt n (by decide)
    have hlt2 : n / 256 % 256 ^ k < 256 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hle : 256 * (n / 256 % 256 ^ k + 1) ≤ 256 * 256 ^ k :=
      Nat.mul_le_mul_left 256 (by omega)
    have hltSum : n % 256 + 256 * (n / 256 % 256 ^ k) < 256 * 256 ^ k := by
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    have hn_decomp : n = (256 * 256 ^ k) * (n / 256 / 256 ^ k) +
        (n % 256 + 256 * (n / 256 % 256 ^ k)) := by
      calc n = 256 * (n / 256) + n % 256 := h1.symm
        _ = 256 * (256 ^ k * (n / 256 / 256 ^ k) + n / 256 % 256 ^ k) + n % 256 := by rw [h2]
        _ = (256 * 256 ^ k) * (n / 256 / 256 ^ k) +
            (n % 256 + 256 * (n / 256 % 256 ^ k)) := by
          rw [Nat.mul_add, Nat.mul_assoc]; omega
    have hmod : ((256 * 256 ^ k) * (n / 256 / 256 ^ k) +
        (n % 256 + 256 * (n / 256 % 256 ^ k))) % (256 * 256 ^ k) =
        n % 256 + 256 * (n / 256 % 256 ^ k) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltSum]
    rw [← hn_decomp] at hmod
    exact hmod.symm
theorem readBitsLE_writeNatLE_64 (v : BitVec 64) :
    readBitsLE 64 (writeNatLE v.toNat 8) 0 = v := by
  unfold readBitsLE
  have hlen : (64 + 7) / 8 = 8 := rfl
  rw [hlen, readNatLE_writeNatLE]
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [h256, Nat.mod_eq_of_lt v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem readBitsLE_eq_pval (w : Nat) (bs : List UInt8) (off : Nat) :
    PVal.readBitsLE w bs off = readBitsLE w bs off := by
  have aux : ∀ k bs off, PVal.readNatLE bs off k = readNatLE bs off k := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro bs off
      simp only [PVal.readNatLE, readNatLE]; rw [ih]
  simp only [PVal.readBitsLE, readBitsLE, aux]
theorem writeNatLE_eq_pval (n k : Nat) : PVal.writeNatLE n k = writeNatLE n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [PVal.writeNatLE, writeNatLE, ih]
theorem writeBytesAt_eq_pval (bs : List UInt8) (off : Nat) (patch : List UInt8) :
    PVal.writeBytesAt bs off patch = writeBytesAt bs off patch := rfl
theorem writeBytesAt_length {bs : List UInt8} {off : Nat} {patch : List UInt8}
    (h : off + patch.length ≤ bs.length) :
    (writeBytesAt bs off patch).length = bs.length := by
  unfold writeBytesAt; simp only [List.length_append, List.length_take, List.length_drop]
  omega
theorem bv64_and1_zero_iff_even (x : BitVec 64) :
    (x &&& 1#64 = 0#64) ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_zero] at ht
    change (x.toNat &&& 1) = 0 at ht
    rw [Nat.and_one_is_mod] at ht
    exact ht
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_zero]
    change (x.toNat &&& 1) = 0
    rw [Nat.and_one_is_mod]
    exact h
theorem bv64_and1_zero_of_mod8_val {a : BitVec 64} (h : a.toNat % 8 = 0) :
    (a &&& 1#64) = 0#64 :=
  (bv64_and1_zero_iff_even a).mpr (by omega)
theorem obj_addr_and1_zero {o : LcnfObj} (hwf : o.Wf) : (o.addr &&& 1#64) = 0#64 :=
  bv64_and1_zero_of_mod8_val hwf.2.1
/-- Pure scalar representation at bit-width `w` matching Tier-H `Word`. -/
@[expose] def ScalarRep (w : Nat) (pv : PVal) (word : Word) : Prop :=
  (∃ bv : BitVec w, pv = .bits w bv ∧ word = ⟨.bits w, bv⟩) ∨
  (∃ cidx : Nat, pv = .ctor cidx [] [] ∧ cidx < 2 ^ w ∧ word = ⟨.bits w, BitVec.ofNat w cidx⟩) ∨
  (pv = .erased ∧ word = ⟨.bits w, 0#w⟩)
/-- Closure table mapping target declaration name `f` to `(funId, arity)`. -/
abbrev CloTab := List (String × Nat × Nat)
mutual
/-- Representation of a pure `PVal` as a 64-bit object/tagged word `bv` in `objs` under `ct`. -/
@[expose] def ObjRepWith (ct : CloTab) : PVal → BitVec 64 → List LcnfObj → Prop
  | .erased, bv, _ => bv = 1#64
  | .bits w v, bv, objs =>
      (w < 64 ∧ bv = BitVec.setWidth 64 v <<< 1 ||| 1#64) ∨
      (w = 64 ∧ ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ o.tag = 0 ∧
        o.fields = [] ∧ o.scalarData = writeNatLE v.toNat 8)
  | .nat n, bv, objs => natRep bv n objs
  | .ctor cidx fields scal, bv, objs =>
      (fields = [] ∧ scal = [] ∧ cidx < 2 ^ 63 ∧ bv = BitVec.ofNat 64 (2 * cidx + 1)) ∨
      (¬(fields = [] ∧ scal = []) ∧ ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ o.tag = cidx ∧ o.tag ≤ 244 ∧
          o.scalarData = scal ∧ objFieldsRepWith ct fields o.fields objs)
  | .str s, bv, objs =>
      ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ StrCanon o ∧
        strPayload o = s.toUTF8.toList ∧ o.strLen = s.length
  | .arr xs, bv, objs =>
      ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ ArrCanon o ∧ objFieldsRepWith ct xs o.fields objs
  | .barr bs, bv, objs =>
      ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ BaCanon o ∧ o.scalarData = bs
    | .int _, _, _ => False
  | .clo f arity fixed, bv, objs =>
      if ct.isEmpty then False
      else
        ∃ fid, ct.lookup f = some (fid, arity) ∧ fixed.length < arity ∧ arity ≤ 8188 ∧
          ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ o.tag = closureTag ∧
            o.funId = BitVec.ofNat 64 fid ∧ o.arity = arity ∧
            objFieldsRepWith ct fixed o.fields objs
/-- Elementwise object-field representation for `ctor`, `arr`, and `clo` under `ct`. -/
@[expose] def objFieldsRepWith (ct : CloTab) :
    List PVal → List (BitVec 64) → List LcnfObj → Prop
  | [], [], _ => True
  | p :: ps, b :: bs, objs => ObjRepWith ct p b objs ∧ objFieldsRepWith ct ps bs objs
  | _, _, _ => False
end
mutual
/-- Representation of a pure `PVal` as a 64-bit object/tagged word `bv` in `objs` (`ct = []`). -/
@[expose] def ObjRep : PVal → BitVec 64 → List LcnfObj → Prop
  | .erased, bv, _ => bv = 1#64
  | .bits w v, bv, objs =>
      (w < 64 ∧ bv = BitVec.setWidth 64 v <<< 1 ||| 1#64) ∨
      (w = 64 ∧ ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ o.tag = 0 ∧
        o.fields = [] ∧ o.scalarData = writeNatLE v.toNat 8)
  | .nat n, bv, objs => natRep bv n objs
  | .ctor cidx fields scal, bv, objs =>
      (fields = [] ∧ scal = [] ∧ cidx < 2 ^ 63 ∧ bv = BitVec.ofNat 64 (2 * cidx + 1)) ∨
      (¬(fields = [] ∧ scal = []) ∧ ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ o.tag = cidx ∧ o.tag ≤ 244 ∧
          o.scalarData = scal ∧ objFieldsRep fields o.fields objs)
  | .str s, bv, objs =>
      ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ StrCanon o ∧
        strPayload o = s.toUTF8.toList ∧ o.strLen = s.length
  | .arr xs, bv, objs =>
      ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ ArrCanon o ∧ objFieldsRep xs o.fields objs
  | .barr bs, bv, objs =>
      ∃ o ∈ objs, o.addr = bv ∧ o.Wf ∧ BaCanon o ∧ o.scalarData = bs
  | .int _, _, _ => False
  | .clo _ _ _, _, _ => False
/-- Elementwise object-field representation for `ctor` and `arr` (`ct = []`). -/
@[expose] def objFieldsRep : List PVal → List (BitVec 64) → List LcnfObj → Prop
  | [], [], _ => True
  | p :: ps, b :: bs, objs => ObjRep p b objs ∧ objFieldsRep ps bs objs
  | _, _, _ => False
end
mutual
theorem objRep_eq_objRepWith_nil :
    ∀ (pv : PVal) (bv : BitVec 64) (objs : List LcnfObj),
      ObjRep pv bv objs = ObjRepWith [] pv bv objs
  | .erased, _, _ | .bits _ _, _, _ | .nat _, _, _ | .str _, _, _
  | .barr _, _, _ | .int _, _, _ | .clo _ _ _, _, _ => rfl
  | .ctor cidx fields scal, bv, objs => by
    dsimp only [ObjRep, ObjRepWith]
    have hf : ∀ bs, objFieldsRep fields bs objs = objFieldsRepWith [] fields bs objs :=
      fun bs => objFieldsRep_eq_objFieldsRepWith_nil fields bs objs
    simp only [hf]
  | .arr xs, bv, objs => by
    dsimp only [ObjRep, ObjRepWith]
    have hf : ∀ bs, objFieldsRep xs bs objs = objFieldsRepWith [] xs bs objs :=
      fun bs => objFieldsRep_eq_objFieldsRepWith_nil xs bs objs
    simp only [hf]
theorem objFieldsRep_eq_objFieldsRepWith_nil :
    ∀ (pvs : List PVal) (bvs : List (BitVec 64)) (objs : List LcnfObj),
      objFieldsRep pvs bvs objs = objFieldsRepWith [] pvs bvs objs
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => rfl
  | p :: ps, b :: bs, objs => by
    dsimp only [objFieldsRep, objFieldsRepWith]
    rw [objRep_eq_objRepWith_nil p b objs, objFieldsRep_eq_objFieldsRepWith_nil ps bs objs]
end
theorem objRep_cond_eq (ct : CloTab) (pv : PVal) (bv : BitVec 64) (objs : List LcnfObj) :
    (if ct.isEmpty then ObjRep pv bv objs else ObjRepWith ct pv bv objs) =
      ObjRepWith ct pv bv objs := by
  cases ct with
  | nil => exact objRep_eq_objRepWith_nil pv bv objs
  | cons _ _ => rfl
/-- Typed correspondence between a pure `PVal` and a Tier-H `Word` at LCNF type `ty` (`ct = []`). -/
@[expose] def ValRep (ty : LcTy) (pv : PVal) (w : Word) (objs : List LcnfObj) : Prop :=
  if ty.isScalar then ScalarRep ty.width pv w
  else
    ∃ bv : BitVec 64, w = Word.i64 bv ∧ ObjRep pv bv objs ∧
      (ty = .object → (bv &&& 1#64) = 0#64) ∧
      (ty = .tagged → (bv &&& 1#64) ≠ 0#64)
/-- Typed correspondence between a pure `PVal` and a Tier-H `Word` at LCNF type `ty` under `ct`
(`ValRepWith [] = ValRep` definitionally by `rfl`). -/
@[expose] def ValRepWith (ct : CloTab) (ty : LcTy) (pv : PVal) (w : Word)
    (objs : List LcnfObj) : Prop :=
  match ct with
  | [] => ValRep ty pv w objs
  | _ :: _ =>
    if ty.isScalar then ScalarRep ty.width pv w
    else
      ∃ bv : BitVec 64, w = Word.i64 bv ∧ ObjRepWith ct pv bv objs ∧
        (ty = .object → (bv &&& 1#64) = 0#64) ∧
        (ty = .tagged → (bv &&& 1#64) ≠ 0#64)
theorem valRep_eq_valRepWith_nil : ValRep = ValRepWith [] := rfl
theorem valRepWith_iff {ct : CloTab} {ty : LcTy} {pv : PVal} {w : Word} {objs : List LcnfObj} :
    ValRepWith ct ty pv w objs ↔
      if ty.isScalar then ScalarRep ty.width pv w
      else
        ∃ bv : BitVec 64, w = Word.i64 bv ∧ ObjRepWith ct pv bv objs ∧
          (ty = .object → (bv &&& 1#64) = 0#64) ∧
          (ty = .tagged → (bv &&& 1#64) ≠ 0#64) := by
  cases ct with
  | nil =>
    unfold ValRepWith ValRep; simp only [objRep_eq_objRepWith_nil]
  | cons _ _ => rfl
/-- Non-RC object field equality between two `LcnfObj` snapshots (including closure `funId` and
`arity`). -/
@[expose] def ObjDataEq (o o' : LcnfObj) : Prop :=
  o'.addr = o.addr ∧ o'.Wf ∧ o'.tag = o.tag ∧ o'.fields = o.fields ∧
  o'.scalarData = o.scalarData ∧ o'.arrSize = o.arrSize ∧ o'.strLen = o.strLen ∧
  o'.limbs = o.limbs ∧ o'.cap = o.cap ∧ o'.other = o.other ∧ o'.csSz = o.csSz ∧
  o'.funId = o.funId ∧ o'.arity = o.arity
theorem ObjDataEq.funId_eq {o o' : LcnfObj} (hd : ObjDataEq o o') : o'.funId = o.funId :=
  hd.2.2.2.2.2.2.2.2.2.2.2.1
theorem ObjDataEq.arity_eq {o o' : LcnfObj} (hd : ObjDataEq o o') : o'.arity = o.arity :=
  hd.2.2.2.2.2.2.2.2.2.2.2.2
theorem objDataEq_refl (o : LcnfObj) (hwf : o.Wf) : ObjDataEq o o :=
  ⟨rfl, hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem objDataEq_withRc {o : LcnfObj} (hwf : o.Wf) (rc' : BitVec 32)
    (hrc : 0 ≤ rc'.toInt) : ObjDataEq o (o.withRc rc') := by
  rcases hwf with ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨rfl, ⟨h1, h2, hrc, h4, h5, h6, h7, h8, h9, h10⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem objDataEq_strCanon {o o' : LcnfObj} (hd : ObjDataEq o o') (hc : StrCanon o) :
    StrCanon o' := by
  rcases hd with ⟨ha, hwf, ht, _, hs, has, hsl, _, hc', ho, hcs, _, _⟩
  rcases hc with ⟨hc1, hc2, _, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12⟩
  exact ⟨ha ▸ hc1, ha ▸ hc2, hwf.2.2.1, hcs ▸ hc4, ho ▸ hc5, ht ▸ hc6,
    has ▸ hc7, has ▸ hc' ▸ hc8, hc' ▸ hc9, hs ▸ has ▸ hc10, hs ▸ hc11, hsl ▸ hc12⟩
theorem objDataEq_arrCanon {o o' : LcnfObj} (hd : ObjDataEq o o') (hc : ArrCanon o) :
    ArrCanon o' := by
  rcases hd with ⟨ha, hwf, ht, hf, _, _, _, _, hc', ho, hcs, _, _⟩
  rcases hc with ⟨hc1, hc2, _, hc4, hc5, hc6, hc7, hc8⟩
  exact ⟨ha ▸ hc1, ha ▸ hc2, hwf.2.2.1, hcs ▸ hc4, ho ▸ hc5, ht ▸ hc6,
    hf ▸ hc' ▸ hc7, hc' ▸ hc8⟩
theorem objDataEq_baCanon {o o' : LcnfObj} (hd : ObjDataEq o o') (hc : BaCanon o) :
    BaCanon o' := by
  rcases hd with ⟨ha, hwf, ht, _, hs, has, _, _, hc', ho, hcs, _, _⟩
  rcases hc with ⟨hc1, hc2, _, hc4, hc5, hc6, hc7, hc8, hc9⟩
  exact ⟨ha ▸ hc1, ha ▸ hc2, hwf.2.2.1, hcs ▸ hc4, ho ▸ hc5, ht ▸ hc6,
    has ▸ hs ▸ hc7, has ▸ hc' ▸ hc8, hc' ▸ hc9⟩
theorem objDataEq_mpzNatCanon {o o' : LcnfObj} {n : Nat} (hd : ObjDataEq o o')
    (hc : mpzNatCanon o n) : mpzNatCanon o' n := by
  rcases hd with ⟨_, hwf, ht, _, _, has, _, hl, _, ho, _⟩
  rcases hc with ⟨_, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩
  exact ⟨hwf, ht ▸ hc2, ho ▸ hc3, has ▸ hl ▸ hc4, hl ▸ hc5, hl ▸ hc6, hl ▸ hc7, hl ▸ hc8, hc9⟩
theorem objFieldsRepWith_length {ct : CloTab} {pvs : List PVal} {bvs : List (BitVec 64)}
    {objs : List LcnfObj} (h : objFieldsRepWith ct pvs bvs objs) :
    pvs.length = bvs.length := by
  induction pvs generalizing bvs with
  | nil => cases bvs with | nil => rfl | cons _ _ => exact False.elim h
  | cons p ps ih =>
    cases bvs with
    | nil => exact False.elim h
    | cons b bs =>
      dsimp only [objFieldsRepWith] at h
      simp [ih h.2]
theorem objFieldsRep_length {pvs : List PVal} {bvs : List (BitVec 64)} {objs : List LcnfObj}
    (h : objFieldsRep pvs bvs objs) : pvs.length = bvs.length := by
  rw [objFieldsRep_eq_objFieldsRepWith_nil] at h
  exact objFieldsRepWith_length h
theorem objFieldsRepWith_getElem {ct : CloTab} {pvs : List PVal} {bvs : List (BitVec 64)}
    {objs : List LcnfObj} (h : objFieldsRepWith ct pvs bvs objs)
    {i : Nat} (hi : i < pvs.length) (hb : i < bvs.length) :
    ObjRepWith ct pvs[i] bvs[i] objs := by
  induction pvs generalizing bvs i with
  | nil => cases hi
  | cons p ps ih =>
    cases bvs with
    | nil => exact False.elim h
    | cons b bs =>
      dsimp only [objFieldsRepWith] at h
      cases i with
      | zero => exact h.1
      | succ k => exact ih h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hb)
theorem objFieldsRep_getElem {pvs : List PVal} {bvs : List (BitVec 64)} {objs : List LcnfObj}
    (h : objFieldsRep pvs bvs objs) {i : Nat} (hi : i < pvs.length) (hb : i < bvs.length) :
    ObjRep pvs[i] bvs[i] objs := by
  rw [objFieldsRep_eq_objFieldsRepWith_nil] at h
  rw [objRep_eq_objRepWith_nil]
  exact objFieldsRepWith_getElem h hi hb
theorem objFieldsRepWith_set {ct : CloTab} {pvs : List PVal} {bvs : List (BitVec 64)}
    {objs : List LcnfObj} (h : objFieldsRepWith ct pvs bvs objs) (i : Nat) {pv : PVal}
    {bv : BitVec 64} (hpv : ObjRepWith ct pv bv objs) :
    objFieldsRepWith ct (pvs.set i pv) (bvs.set i bv) objs := by
  induction pvs generalizing bvs i with
  | nil =>
    cases bvs with
    | nil => simp [objFieldsRepWith]
    | cons _ _ => exact False.elim h
  | cons p ps ih =>
    cases bvs with
    | nil => exact False.elim h
    | cons b bs =>
      dsimp only [objFieldsRepWith] at h
      cases i with
      | zero => exact ⟨hpv, h.2⟩
      | succ k => exact ⟨h.1, ih h.2 k⟩
theorem objFieldsRep_set {pvs : List PVal} {bvs : List (BitVec 64)} {objs : List LcnfObj}
    (h : objFieldsRep pvs bvs objs) (i : Nat) {pv : PVal} {bv : BitVec 64}
    (hpv : ObjRep pv bv objs) :
    objFieldsRep (pvs.set i pv) (bvs.set i bv) objs := by
  rw [objFieldsRep_eq_objFieldsRepWith_nil] at h ⊢
  rw [objRep_eq_objRepWith_nil] at hpv
  exact objFieldsRepWith_set h i hpv
private theorem sizeOf_mem_lt_list {α : Type} [SizeOf α] {a : α} {xs : List α} (h : a ∈ xs) :
    sizeOf a < sizeOf xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · change sizeOf a < 1 + sizeOf a + sizeOf xs; omega
    · have ihx := ih hx
      change sizeOf a < 1 + sizeOf x + sizeOf xs; omega
theorem objRepWith_mono_pred {ct : CloTab} {P : BitVec 64 → Prop} {objs objs' : List LcnfObj}
    (hpres : ∀ o ∈ objs, o.Wf → P o.addr → ∃ o' ∈ objs', ObjDataEq o o')
    (hclosed : ∀ o ∈ objs, o.Wf → P o.addr → ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → P f) :
    ∀ (pv : PVal) (bv : BitVec 64),
      ObjRepWith ct pv bv objs → (bv &&& 1#64 = 0#64 → P bv) → ObjRepWith ct pv bv objs' := by
  have hmut :
      ∀ (n : Nat) (pv : PVal) (bv : BitVec 64), sizeOf pv ≤ n →
        ObjRepWith ct pv bv objs → (bv &&& 1#64 = 0#64 → P bv) → ObjRepWith ct pv bv objs' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pv bv hsz hrep hp
      have hfields : ∀ pvs bvs, (∀ p ∈ pvs, sizeOf p < sizeOf pv) →
          objFieldsRepWith ct pvs bvs objs → (∀ f ∈ bvs, (f &&& 1#64) = 0#64 → P f) →
          objFieldsRepWith ct pvs bvs objs' := by
        intro pvs
        induction pvs with
        | nil =>
          intro bvs _ hf _
          cases bvs with | nil => trivial | cons _ _ => exact False.elim hf
        | cons q qs ihqs =>
          intro bvs hqsz hf hpf
          cases bvs with
          | nil => exact False.elim hf
          | cons b bs =>
            dsimp only [objFieldsRepWith] at hf ⊢
            have hqlt : sizeOf q < sizeOf pv := hqsz q List.mem_cons_self
            exact ⟨ih (sizeOf q) (by omega) q b (Nat.le_refl _) hf.1
              (fun hb0 => hpf b List.mem_cons_self hb0),
              ihqs bs (fun r hr => hqsz r (List.mem_cons_of_mem _ hr)) hf.2
                (fun f hfm hf0 => hpf f (List.mem_cons_of_mem _ hfm) hf0)⟩
      cases pv with
      | erased => exact hrep
      | bits w v =>
        rcases hrep with ⟨hw, hbv⟩ | ⟨hw, o, ho, hoa, hwf, ht, hfs, hsd⟩
        · exact Or.inl ⟨hw, hbv⟩
        · have hb0 : bv &&& 1#64 = 0#64 := hoa ▸ obj_addr_and1_zero hwf
          obtain ⟨o', ho', hd⟩ := hpres o ho hwf (hoa ▸ hp hb0)
          exact Or.inr ⟨hw, o', ho', hd.1.trans hoa, hd.2.1,
            hd.2.2.1.trans ht, hd.2.2.2.1.trans hfs, hd.2.2.2.2.1.trans hsd⟩
      | nat m =>
        dsimp only [ObjRepWith] at hrep ⊢
        by_cases hm : m < 2 ^ 63
        · simp only [natRep, hm, ↓reduceIte] at hrep ⊢
          exact hrep
        · simp only [natRep, hm, ↓reduceIte] at hrep ⊢
          rcases hrep with ⟨hb0, o, ho, hoa, hc⟩
          obtain ⟨o', ho', hd⟩ := hpres o ho hc.1 (hoa ▸ hp hb0)
          exact ⟨hb0, o', ho', hd.1.trans hoa, objDataEq_mpzNatCanon hd hc⟩
      | ctor cidx fs sc =>
        rcases hrep with ⟨hfs, hsc, hc63, hbv⟩ | ⟨hne, o, ho, hoa, hwf, ht, ht244, hsc, hfr⟩
        · exact Or.inl ⟨hfs, hsc, hc63, hbv⟩
        · have hb0 : bv &&& 1#64 = 0#64 := hoa ▸ obj_addr_and1_zero hwf
          have hpa : P o.addr := hoa ▸ hp hb0
          obtain ⟨o', ho', hd⟩ := hpres o ho hwf hpa
          have hcf : o.childFields = o.fields := by simp [LcnfObj.childFields, ht244]
          have hszfs : ∀ p ∈ fs, sizeOf p < sizeOf (PVal.ctor cidx fs sc) := by
            intro p hp'
            have := sizeOf_mem_lt_list hp'
            simp only [PVal.ctor.sizeOf_spec]
            omega
          refine Or.inr ⟨hne, o', ho', hd.1.trans hoa, hd.2.1, hd.2.2.1.trans ht,
            hd.2.2.1 ▸ ht244, hd.2.2.2.2.1.trans hsc, hd.2.2.2.1 ▸ ?_⟩
          exact hfields fs o.fields hszfs hfr fun f hf hf0 =>
            hclosed o ho hwf hpa f (hcf ▸ hf) hf0
      | str s =>
        rcases hrep with ⟨o, ho, hoa, hwf, hcan, hpl, hsl⟩
        obtain ⟨o', ho', hd⟩ := hpres o ho hwf (hoa ▸ hp (hoa ▸ obj_addr_and1_zero hwf))
        refine ⟨o', ho', hd.1.trans hoa, hd.2.1, objDataEq_strCanon hd hcan, ?_,
          hd.2.2.2.2.2.2.1.trans hsl⟩
        unfold strPayload at hpl ⊢; rw [hd.2.2.2.2.1]
        exact hpl
      | arr xs =>
        rcases hrep with ⟨o, ho, hoa, hwf, hcan, hfr⟩
        have hb0 : bv &&& 1#64 = 0#64 := hoa ▸ obj_addr_and1_zero hwf
        have hpa : P o.addr := hoa ▸ hp hb0
        obtain ⟨o', ho', hd⟩ := hpres o ho hwf hpa
        have hcf : o.childFields = o.fields := by
          have : o.tag = arrayTag := hcan.2.2.2.2.2.1
          simp [LcnfObj.childFields, this]
        have hszxs : ∀ p ∈ xs, sizeOf p < sizeOf (PVal.arr xs) := by
          intro p hp'
          have := sizeOf_mem_lt_list hp'
          simp only [PVal.arr.sizeOf_spec]
          omega
        refine ⟨o', ho', hd.1.trans hoa, hd.2.1, objDataEq_arrCanon hd hcan, hd.2.2.2.1 ▸ ?_⟩
        exact hfields xs o.fields hszxs hfr fun f hf hf0 =>
          hclosed o ho hwf hpa f (hcf ▸ hf) hf0
      | barr bs =>
        rcases hrep with ⟨o, ho, hoa, hwf, hcan, hsd⟩
        obtain ⟨o', ho', hd⟩ := hpres o ho hwf (hoa ▸ hp (hoa ▸ obj_addr_and1_zero hwf))
        exact ⟨o', ho', hd.1.trans hoa, hd.2.1, objDataEq_baCanon hd hcan, hd.2.2.2.2.1.trans hsd⟩
      | int _ => exact False.elim hrep
      | clo f arity fixed =>
        dsimp only [ObjRepWith] at hrep ⊢
        by_cases hct : ct.isEmpty = true
        · simp [hct] at hrep
        · rw [ite_eq_right hct] at hrep ⊢
          rcases hrep with ⟨fid, hlu, hlt, hmax, o, ho, hoa, hwf, htag, hfid, har, hfr⟩
          have hb0 : bv &&& 1#64 = 0#64 := hoa ▸ obj_addr_and1_zero hwf
          have hpa : P o.addr := hoa ▸ hp hb0
          obtain ⟨o', ho', hd⟩ := hpres o ho hwf hpa
          have hcf : o.childFields = o.fields := by simp [LcnfObj.childFields, htag]
          have hszfx : ∀ p ∈ fixed, sizeOf p < sizeOf (PVal.clo f arity fixed) := by
            intro p hp'
            have := sizeOf_mem_lt_list hp'
            simp only [PVal.clo.sizeOf_spec]
            omega
          refine ⟨fid, hlu, hlt, hmax, o', ho', hd.1.trans hoa, hd.2.1,
            hd.2.2.1.trans htag, hd.funId_eq.trans hfid, hd.arity_eq.trans har, hd.2.2.2.1 ▸ ?_⟩
          exact hfields fixed o.fields hszfx hfr fun fld hfld hf0 =>
            hclosed o ho hwf hpa fld (hcf ▸ hfld) hf0
  exact fun pv bv hrep hp => hmut (sizeOf pv) pv bv (Nat.le_refl _) hrep hp
theorem objRep_mono_pred {P : BitVec 64 → Prop} {objs objs' : List LcnfObj}
    (hpres : ∀ o ∈ objs, o.Wf → P o.addr → ∃ o' ∈ objs', ObjDataEq o o')
    (hclosed : ∀ o ∈ objs, o.Wf → P o.addr → ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → P f) :
    ∀ (pv : PVal) (bv : BitVec 64),
      ObjRep pv bv objs → (bv &&& 1#64 = 0#64 → P bv) → ObjRep pv bv objs' := by
  intro pv bv hrep hp
  rw [objRep_eq_objRepWith_nil] at hrep ⊢
  exact objRepWith_mono_pred hpres hclosed pv bv hrep hp
theorem objFieldsRepWith_mono_pred {ct : CloTab} {P : BitVec 64 → Prop}
    {objs objs' : List LcnfObj}
    (hpres : ∀ o ∈ objs, o.Wf → P o.addr → ∃ o' ∈ objs', ObjDataEq o o')
    (hclosed : ∀ o ∈ objs, o.Wf → P o.addr → ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → P f)
    {pvs : List PVal} {bvs : List (BitVec 64)}
    (hfr : objFieldsRepWith ct pvs bvs objs) (hp : ∀ f ∈ bvs, (f &&& 1#64) = 0#64 → P f) :
    objFieldsRepWith ct pvs bvs objs' := by
  induction pvs generalizing bvs with
  | nil => cases bvs with | nil => trivial | cons _ _ => exact False.elim hfr
  | cons q qs ih =>
    cases bvs with
    | nil => exact False.elim hfr
    | cons b bs =>
      dsimp only [objFieldsRepWith] at hfr ⊢
      exact ⟨objRepWith_mono_pred hpres hclosed q b hfr.1 (fun hb => hp b List.mem_cons_self hb),
        ih hfr.2 (fun f hf => hp f (List.mem_cons_of_mem _ hf))⟩
theorem objFieldsRep_mono_pred {P : BitVec 64 → Prop} {objs objs' : List LcnfObj}
    (hpres : ∀ o ∈ objs, o.Wf → P o.addr → ∃ o' ∈ objs', ObjDataEq o o')
    (hclosed : ∀ o ∈ objs, o.Wf → P o.addr → ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → P f)
    {pvs : List PVal} {bvs : List (BitVec 64)}
    (hfr : objFieldsRep pvs bvs objs) (hp : ∀ f ∈ bvs, (f &&& 1#64) = 0#64 → P f) :
    objFieldsRep pvs bvs objs' := by
  rw [objFieldsRep_eq_objFieldsRepWith_nil] at hfr ⊢
  exact objFieldsRepWith_mono_pred hpres hclosed hfr hp
theorem valRepWith_mono_pred {ct : CloTab} {P : BitVec 64 → Prop} {objs objs' : List LcnfObj}
    (hpres : ∀ o ∈ objs, o.Wf → P o.addr → ∃ o' ∈ objs', ObjDataEq o o')
    (hclosed : ∀ o ∈ objs, o.Wf → P o.addr → ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → P f)
    {ty : LcTy} {pv : PVal} {w : Word} (hvr : ValRepWith ct ty pv w objs)
    (hp : ¬ty.isScalar → ∀ bv, w = Word.i64 bv → (bv &&& 1#64 = 0#64 → P bv)) :
    ValRepWith ct ty pv w objs' := by
  rw [valRepWith_iff] at hvr ⊢
  split at hvr
  · next hsc => rw [ite_eq_left hsc]; exact hvr
  · next hsc =>
    rw [ite_eq_right hsc]
    rcases hvr with ⟨bv, rfl, hrep, hobj, htag⟩
    exact ⟨bv, rfl, objRepWith_mono_pred hpres hclosed pv bv hrep (hp hsc bv rfl), hobj, htag⟩
theorem valRep_mono_pred {P : BitVec 64 → Prop} {objs objs' : List LcnfObj}
    (hpres : ∀ o ∈ objs, o.Wf → P o.addr → ∃ o' ∈ objs', ObjDataEq o o')
    (hclosed : ∀ o ∈ objs, o.Wf → P o.addr → ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → P f)
    {ty : LcTy} {pv : PVal} {w : Word} (hvr : ValRep ty pv w objs)
    (hp : ¬ty.isScalar → ∀ bv, w = Word.i64 bv → (bv &&& 1#64 = 0#64 → P bv)) :
    ValRep ty pv w objs' :=
  valRepWith_mono_pred (ct := []) hpres hclosed hvr hp
mutual
@[expose] def valNodes : PVal → Nat
  | .ctor _ fs _ => 1 + listValNodes fs
  | .arr xs => 1 + listValNodes xs
  | .clo _ _ fs => 1 + listValNodes fs
  | _ => 1
@[expose] def listValNodes : List PVal → Nat
  | [] => 0
  | p :: ps => valNodes p + listValNodes ps
end
private theorem valNodes_pos (pv : PVal) : 1 ≤ valNodes pv := by
  cases pv <;> simp [valNodes] <;> omega
private theorem listValNodes_mem_le {p : PVal} {ps : List PVal} (h : p ∈ ps) :
    valNodes p ≤ listValNodes ps := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp only [listValNodes]; omega
    · have := ih h'; simp only [listValNodes]; omega
private theorem listValNodes_lt_imp_exists {ct : CloTab} {ps qs : List PVal}
    {bs : List (BitVec 64)} {objs : List LcnfObj}
    (hp : objFieldsRepWith ct ps bs objs) (hq : objFieldsRepWith ct qs bs objs)
    (hlt : listValNodes qs < listValNodes ps) : ∃ p ∈ ps, ∃ q ∈ qs, ∃ b : BitVec 64,
      valNodes q < valNodes p ∧ ObjRepWith ct p b objs ∧ ObjRepWith ct q b objs := by
  induction ps generalizing qs bs with
  | nil =>
    cases bs with
    | nil => cases qs with | nil => simp [listValNodes] at hlt | cons _ _ => exact False.elim hq
    | cons _ _ => exact False.elim hp
  | cons p ps ih =>
    cases bs with
    | nil => exact False.elim hp
    | cons b bs =>
      cases qs with
      | nil => exact False.elim hq
      | cons q qs =>
        dsimp only [objFieldsRepWith] at hp hq; simp only [listValNodes] at hlt
        by_cases hqp : valNodes q < valNodes p
        · exact ⟨p, List.mem_cons_self, q, List.mem_cons_self, b, hqp, hp.1, hq.1⟩
        · obtain ⟨p', hp', q', hq', b', hlt', hr1, hr2⟩ := ih hp.2 hq.2 (by omega)
          exact ⟨p', List.mem_cons_of_mem _ hp', q', List.mem_cons_of_mem _ hq', b',
            hlt', hr1, hr2⟩
theorem obj_eq_of_addr_nodup {objs : List LcnfObj} (hnd : (objs.map LcnfObj.addr).Nodup)
    {o1 o2 : LcnfObj} (h1 : o1 ∈ objs) (h2 : o2 ∈ objs) (heq : o1.addr = o2.addr) :
    o1 = o2 :=
  nodup_addr_eq_of_mem hnd h1 h2 heq
private theorem objRepWith_is_even_of_valNodes_gt1 {ct : CloTab} {pv : PVal} {bv : BitVec 64}
    {objs : List LcnfObj} (hrep : ObjRepWith ct pv bv objs) (hgt : 1 < valNodes pv) :
    (bv &&& 1#64) = 0#64 := by
  cases pv with
  | ctor c fs sc =>
    rcases hrep with ⟨rfl, _, _⟩ | ⟨_, o, _, hoa, hwf, _⟩
    · simp [valNodes, listValNodes] at hgt
    · exact hoa ▸ obj_addr_and1_zero hwf
  | arr xs =>
    rcases hrep with ⟨o, _, hoa, hwf, _⟩
    exact hoa ▸ obj_addr_and1_zero hwf
  | clo f arity fixed =>
    dsimp only [ObjRepWith] at hrep
    by_cases hct : ct.isEmpty = true
    · simp [hct] at hrep
    · rw [ite_eq_right hct] at hrep
      rcases hrep with ⟨_, _, _, _, o, _, hoa, hwf, _⟩
      exact hoa ▸ obj_addr_and1_zero hwf
  | _ => simp [valNodes] at hgt
theorem objRepWith_not_smaller {ct : CloTab} {objs : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup) : ∀ (n : Nat) (pv pv' : PVal) (bv : BitVec 64),
      valNodes pv ≤ n → valNodes pv' < valNodes pv →
      ObjRepWith ct pv bv objs → ObjRepWith ct pv' bv objs → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pv pv' bv hsz hlt hr1 hr2
    have hge1 : 1 ≤ valNodes pv' := valNodes_pos pv'
    have hgt : 1 < valNodes pv := by omega
    have hbv0 : bv &&& 1#64 = 0#64 := objRepWith_is_even_of_valNodes_gt1 hr1 hgt
    cases pv with
    | ctor c fs sc =>
      rcases hr1 with ⟨rfl, _, _⟩ | ⟨_, o, ho, hoa, _, _, ht244, _, hfr⟩
      · simp [valNodes, listValNodes] at hgt
      · cases pv' with
        | erased =>
          dsimp only [ObjRepWith] at hr2
          exact absurd (hr2 ▸ hbv0) (by decide)
        | bits w' v' =>
          rcases hr2 with ⟨hw', hbv⟩ | ⟨_, o', ho', hoa', _, _, hfs', _⟩
          · exact bv64_tagged_bits_and1 hw' v' (hbv ▸ hbv0)
          · have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
            subst heq
            have hfl := objFieldsRepWith_length hfr
            rw [hfs'] at hfl
            have hfs0 : fs = [] := List.eq_nil_of_length_eq_zero hfl
            subst hfs0
            simp [valNodes, listValNodes] at hgt
        | nat m =>
          dsimp only [ObjRepWith, natRep] at hr2
          split at hr2
          · exact boxNat_and1_ne_zero m (hr2 ▸ hbv0)
          · rcases hr2 with ⟨_, o', ho', hoa', hc⟩
            have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
            subst heq
            have : mpzTag ≤ 244 := hc.2.1 ▸ ht244
            exact absurd this (by decide)
        | str s =>
          rcases hr2 with ⟨o', ho', hoa', _, hcan, _⟩
          have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : stringTag ≤ 244 := hcan.2.2.2.2.2.1 ▸ ht244
          exact absurd this (by decide)
        | barr bs =>
          rcases hr2 with ⟨o', ho', hoa', _, hcan, _⟩
          have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : sarrayTag ≤ 244 := hcan.2.2.2.2.2.1 ▸ ht244
          exact absurd this (by decide)
        | int _ => exact False.elim hr2
        | clo _ _ _ =>
          dsimp only [ObjRepWith] at hr2
          split at hr2
          · exact False.elim hr2
          · rcases hr2 with ⟨_, _, _, _, o', ho', hoa', _, htag', _⟩
            have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
            subst heq
            have : closureTag ≤ 244 := htag' ▸ ht244
            exact absurd this (by decide)
        | arr xs' =>
          rcases hr2 with ⟨o', ho', hoa', _, hcan, _⟩
          have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : arrayTag ≤ 244 := hcan.2.2.2.2.2.1 ▸ ht244
          exact absurd this (by decide)
        | ctor c' fs' sc' =>
          rcases hr2 with ⟨_, _, _, hbv⟩ | ⟨_, o', ho', hoa', _, _, _, _, hfr'⟩
          · exact boxNat_and1_ne_zero c' (hbv ▸ hbv0)
          · have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
            subst heq; simp only [valNodes] at hlt
            obtain ⟨p, hp, q, _, b, hlt', hrp, hrq⟩ :=
              listValNodes_lt_imp_exists hfr hfr' (by omega)
            have hpsz : valNodes p < valNodes (PVal.ctor c fs sc) := by
              have := listValNodes_mem_le hp
              simp only [valNodes]; omega
            exact ih (valNodes p) (by omega) p q b (Nat.le_refl _) hlt' hrp hrq
    | arr xs =>
      rcases hr1 with ⟨o, ho, hoa, _, hcan, hfr⟩
      have htagA : o.tag = arrayTag := hcan.2.2.2.2.2.1
      cases pv' with
      | erased =>
        dsimp only [ObjRepWith] at hr2
        exact absurd (hr2 ▸ hbv0) (by decide)
      | bits w' v' =>
        rcases hr2 with ⟨hw', hbv⟩ | ⟨_, o', ho', hoa', _, ht', _⟩
        · exact bv64_tagged_bits_and1 hw' v' (hbv ▸ hbv0)
        · have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : arrayTag = 0 := htagA.symm.trans ht'
          exact absurd this (by decide)
      | nat m =>
        dsimp only [ObjRepWith, natRep] at hr2
        split at hr2
        · exact boxNat_and1_ne_zero m (hr2 ▸ hbv0)
        · rcases hr2 with ⟨_, o', ho', hoa', hc⟩
          have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : arrayTag = mpzTag := htagA.symm.trans hc.2.1
          exact absurd this (by decide)
      | str s =>
        rcases hr2 with ⟨o', ho', hoa', _, hcan', _⟩
        have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
        subst heq
        have : arrayTag = stringTag := htagA.symm.trans hcan'.2.2.2.2.2.1
        exact absurd this (by decide)
      | barr bs =>
        rcases hr2 with ⟨o', ho', hoa', _, hcan', _⟩
        have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
        subst heq
        have : arrayTag = sarrayTag := htagA.symm.trans hcan'.2.2.2.2.2.1
        exact absurd this (by decide)
      | int _ => exact False.elim hr2
      | clo _ _ _ =>
        dsimp only [ObjRepWith] at hr2
        split at hr2
        · exact False.elim hr2
        · rcases hr2 with ⟨_, _, _, _, o', ho', hoa', _, htag', _⟩
          have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : arrayTag = closureTag := htagA.symm.trans htag'
          exact absurd this (by decide)
      | ctor c' fs' sc' =>
        rcases hr2 with ⟨_, _, _, hbv⟩ | ⟨_, o', ho', hoa', _, _, ht244, _⟩
        · exact boxNat_and1_ne_zero c' (hbv ▸ hbv0)
        · have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : arrayTag ≤ 244 := htagA ▸ ht244
          exact absurd this (by decide)
      | arr xs' =>
        rcases hr2 with ⟨o', ho', hoa', _, _, hfr'⟩
        have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
        subst heq; simp only [valNodes] at hlt
        obtain ⟨p, hp, q, _, b, hlt', hrp, hrq⟩ :=
          listValNodes_lt_imp_exists hfr hfr' (by omega)
        have hpsz : valNodes p < valNodes (PVal.arr xs) := by
          have := listValNodes_mem_le hp
          simp only [valNodes]; omega
        exact ih (valNodes p) (by omega) p q b (Nat.le_refl _) hlt' hrp hrq
    | clo f arity fixed =>
      dsimp only [ObjRepWith] at hr1
      by_cases hct : ct.isEmpty = true
      · simp [hct] at hr1
      · rw [ite_eq_right hct] at hr1
        rcases hr1 with ⟨_, _, _, _, o, ho, hoa, _, htagC, _, _, hfr⟩
        cases pv' with
        | erased =>
          dsimp only [ObjRepWith] at hr2
          exact absurd (hr2 ▸ hbv0) (by decide)
        | bits w' v' =>
          rcases hr2 with ⟨hw', hbv⟩ | ⟨_, o', ho', hoa', _, ht', _⟩
          · exact bv64_tagged_bits_and1 hw' v' (hbv ▸ hbv0)
          · have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
            subst heq
            have : closureTag = 0 := htagC.symm.trans ht'
            exact absurd this (by decide)
        | nat m =>
          dsimp only [ObjRepWith, natRep] at hr2
          split at hr2
          · exact boxNat_and1_ne_zero m (hr2 ▸ hbv0)
          · rcases hr2 with ⟨_, o', ho', hoa', hc⟩
            have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
            subst heq
            have : closureTag = mpzTag := htagC.symm.trans hc.2.1
            exact absurd this (by decide)
        | str s =>
          rcases hr2 with ⟨o', ho', hoa', _, hcan', _⟩
          have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : closureTag = stringTag := htagC.symm.trans hcan'.2.2.2.2.2.1
          exact absurd this (by decide)
        | barr bs =>
          rcases hr2 with ⟨o', ho', hoa', _, hcan', _⟩
          have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : closureTag = sarrayTag := htagC.symm.trans hcan'.2.2.2.2.2.1
          exact absurd this (by decide)
        | int _ => exact False.elim hr2
        | arr _ =>
          rcases hr2 with ⟨o', ho', hoa', _, hcan', _⟩
          have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq
          have : closureTag = arrayTag := htagC.symm.trans hcan'.2.2.2.2.2.1
          exact absurd this (by decide)
        | ctor c' _ _ =>
          rcases hr2 with ⟨_, _, _, hbv⟩ | ⟨_, o', ho', hoa', _, _, ht244, _⟩
          · exact boxNat_and1_ne_zero c' (hbv ▸ hbv0)
          · have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
            subst heq
            have : closureTag ≤ 244 := htagC ▸ ht244
            exact absurd this (by decide)
        | clo f' arity' fixed' =>
          dsimp only [ObjRepWith] at hr2
          rw [ite_eq_right hct] at hr2
          rcases hr2 with ⟨_, _, _, _, o', ho', hoa', _, _, _, _, hfr'⟩
          have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
          subst heq; simp only [valNodes] at hlt
          obtain ⟨p, hp, q, _, b, hlt', hrp, hrq⟩ :=
            listValNodes_lt_imp_exists hfr hfr' (by omega)
          have hpsz : valNodes p < valNodes (PVal.clo f arity fixed) := by
            have := listValNodes_mem_le hp
            simp only [valNodes]; omega
          exact ih (valNodes p) (by omega) p q b (Nat.le_refl _) hlt' hrp hrq
    | _ => simp [valNodes] at hgt
theorem objRep_not_smaller {objs : List LcnfObj} (hnd : (objs.map LcnfObj.addr).Nodup) :
    ∀ (n : Nat) (pv pv' : PVal) (bv : BitVec 64), valNodes pv ≤ n → valNodes pv' < valNodes pv →
      ObjRep pv bv objs → ObjRep pv' bv objs → False := by
  intro n pv pv' bv hsz hlt hr1 hr2
  rw [objRep_eq_objRepWith_nil] at hr1 hr2
  exact objRepWith_not_smaller hnd n pv pv' bv hsz hlt hr1 hr2
private theorem objFieldsRepWith_mem {ct : CloTab} {ps : List PVal} {bs : List (BitVec 64)}
    {objs : List LcnfObj} {b : BitVec 64} (h : objFieldsRepWith ct ps bs objs) (hb : b ∈ bs) :
    ∃ p ∈ ps, ObjRepWith ct p b objs := by
  induction ps generalizing bs with
  | nil => cases bs with | nil => cases hb | cons _ _ => exact False.elim h
  | cons q qs ih =>
    cases bs with
    | nil => exact False.elim h
    | cons x xs =>
      dsimp only [objFieldsRepWith] at h
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨q, List.mem_cons_self, h.1⟩
      · obtain ⟨r, hr, hrep⟩ := ih h.2 hb'
        exact ⟨r, List.mem_cons_of_mem _ hr, hrep⟩
theorem objRepWith_arr_not_in_fields {ct : CloTab} {xs : List PVal} {bv : BitVec 64}
    {objs : List LcnfObj} (hnd : (objs.map LcnfObj.addr).Nodup)
    {o : LcnfObj} (ho : o ∈ objs) (_hoa : o.addr = bv) (hwf : o.Wf) (hcan : ArrCanon o)
    (hfr : objFieldsRepWith ct xs o.fields objs) :
    o.addr ∉ o.fields := by
  intro hmem
  obtain ⟨p, hp, hrep⟩ := objFieldsRepWith_mem hfr hmem
  have hlt : valNodes p < valNodes (PVal.arr xs) := by
    have := listValNodes_mem_le hp
    simp only [valNodes]; omega
  have harr : ObjRepWith ct (.arr xs) o.addr objs := ⟨o, ho, rfl, hwf, hcan, hfr⟩
  exact objRepWith_not_smaller hnd (valNodes (.arr xs)) (.arr xs) p o.addr
    (Nat.le_refl _) hlt harr hrep
theorem objRep_arr_not_in_fields {xs : List PVal} {bv : BitVec 64} {objs : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup)
    {o : LcnfObj} (ho : o ∈ objs) (hoa : o.addr = bv) (hwf : o.Wf) (hcan : ArrCanon o)
    (hfr : objFieldsRep xs o.fields objs) :
    o.addr ∉ o.fields := by
  rw [objFieldsRep_eq_objFieldsRepWith_nil] at hfr
  exact objRepWith_arr_not_in_fields hnd ho hoa hwf hcan hfr
theorem objRepWith_ctor_not_in_fields {ct : CloTab} {cidx : Nat} {fs : List PVal}
    {sc : List UInt8} {objs : List LcnfObj} (hnd : (objs.map LcnfObj.addr).Nodup)
    {o : LcnfObj} (ho : o ∈ objs) (hwf : o.Wf) (ht : o.tag = cidx) (ht244 : o.tag ≤ 244)
    (hsc : o.scalarData = sc) (hne : ¬(fs = [] ∧ sc = []))
    (hfr : objFieldsRepWith ct fs o.fields objs) :
    o.addr ∉ o.fields := by
  intro hmem
  obtain ⟨p, hp, hrep⟩ := objFieldsRepWith_mem hfr hmem
  have hlt : valNodes p < valNodes (.ctor cidx fs sc) := by
    have := listValNodes_mem_le hp
    simp only [valNodes]; omega
  have hctor : ObjRepWith ct (.ctor cidx fs sc) o.addr objs :=
    Or.inr ⟨hne, o, ho, rfl, hwf, ht, ht244, hsc, hfr⟩
  exact objRepWith_not_smaller hnd (valNodes (.ctor cidx fs sc)) (.ctor cidx fs sc) p o.addr
    (Nat.le_refl _) hlt hctor hrep
theorem objRep_ctor_not_in_fields {cidx : Nat} {fs : List PVal} {sc : List UInt8}
    {objs : List LcnfObj} (hnd : (objs.map LcnfObj.addr).Nodup)
    {o : LcnfObj} (ho : o ∈ objs) (hwf : o.Wf) (ht : o.tag = cidx) (ht244 : o.tag ≤ 244)
    (hsc : o.scalarData = sc) (hne : ¬(fs = [] ∧ sc = [])) (hfr : objFieldsRep fs o.fields objs) :
    o.addr ∉ o.fields := by
  rw [objFieldsRep_eq_objFieldsRepWith_nil] at hfr
  exact objRepWith_ctor_not_in_fields hnd ho hwf ht ht244 hsc hne hfr
theorem objRepWith_clo_not_in_fields {ct : CloTab} {f : String} {arity : Nat}
    {fixed : List PVal} {objs : List LcnfObj} (hnd : (objs.map LcnfObj.addr).Nodup)
    {fid : Nat} (hlu : ct.lookup f = some (fid, arity)) (hlt_ar : fixed.length < arity)
    (hmax : arity ≤ 8188) {o : LcnfObj} (ho : o ∈ objs) (hwf : o.Wf)
    (htag : o.tag = closureTag) (hfid : o.funId = BitVec.ofNat 64 fid)
    (har : o.arity = arity) (hfr : objFieldsRepWith ct fixed o.fields objs) :
    o.addr ∉ o.fields := by
  intro hmem
  have hne : ct.isEmpty = false := by cases ct with | nil => simp at hlu | cons _ _ => rfl
  obtain ⟨p, hp, hrep⟩ := objFieldsRepWith_mem hfr hmem
  have hlt : valNodes p < valNodes (.clo f arity fixed) := by
    have := listValNodes_mem_le hp
    simp only [valNodes]; omega
  have hclo : ObjRepWith ct (.clo f arity fixed) o.addr objs := by
    dsimp only [ObjRepWith]
    rw [ite_eq_right (by simp [hne])]
    exact ⟨fid, hlu, hlt_ar, hmax, o, ho, rfl, hwf, htag, hfid, har, hfr⟩
  exact objRepWith_not_smaller hnd (valNodes (.clo f arity fixed)) (.clo f arity fixed) p o.addr
    (Nat.le_refl _) hlt hclo hrep
/-- Full heap-well-formedness bundle required across Perceus steps (`HInv` plus object
well-formedness, heap closure, worklist capacity, and RC bound). -/
@[expose] def HInvFull (rt : BitVec 64) (σ : HState) : Prop := HInv rt σ ∧ (∀ o ∈ σ.objs, o.Wf) ∧
  lcnfHeapClosed σ.objs ∧
  σ.objs.length ≤ σ.st.workCap ∧
  (∀ o ∈ σ.objs, o.rc.toNat < 2 ^ 31 - 1)
/-- Well-formed Tier-H state plus unique heap object addresses. -/
@[expose] def HeapClean (rt : BitVec 64) (σ : HState) : Prop :=
  HInvFull rt σ ∧ (σ.objs.map LcnfObj.addr).Nodup
/-- Heap pointer `a` is kept alive in `objs` by persistence (`rc = 0`)
or reachability from `roots`. -/
@[expose] def Backed (objs : List LcnfObj) (roots : List (BitVec 64)) (a : BitVec 64) : Prop :=
  (∃ o ∈ objs, o.addr = a ∧ o.rc = 0#32) ∨ ∃ r ∈ roots, NonPersistReach objs r a
/-- Owned heap handles contributed by one `RcVar` in `RcCtx`. -/
@[expose] def varHandles (envH : HValEnv) (v : RcVar) : List (BitVec 64) :=
  if v.noRc || v.persistent || v.resetTok || v.owned == 0 then []
  else match envH v.id with
    | some (_, w) => match w.toBV64? with
      | some bv => if (bv &&& 1#64) == 0#64 then List.replicate v.owned bv else []
      | none => []
    | none => []
/-- Owned heap handles contributed by all variables in `ctx`. -/
@[expose] def localHandles (ctx : RcCtx) (envH : HValEnv) : List (BitVec 64) :=
  (ctx.vars.map (varHandles envH)).flatten
/-- Owned heap handles contributed by all variables in `ctx` except variable `skipId`. -/
@[expose] def localHandlesExcept (ctx : RcCtx) (envH : HValEnv) (skipId : Nat) :
    List (BitVec 64) :=
  ((ctx.vars.filter (fun v => v.id != skipId)).map (varHandles envH)).flatten
/-- Ghost RC tracking state matching `RcCtx`, pure env `envP`, and Tier-H env `envH`. -/
structure RcFrame where
  ctx : RcCtx
  envP : PValEnv
  envH : HValEnv
  extH : List (BitVec 64)
  ghostH : List (BitVec 64)
/-- Total active handle multiset tracked by `rf`. -/
@[expose] def frameHandles (rf : RcFrame) : List (BitVec 64) :=
  localHandles rf.ctx rf.envH ++ rf.extH ++ rf.ghostH
/-- Per-variable ownership, representation, exclusivity, and borrow-backing invariant. -/
@[expose] def VarInv (v : RcVar) (rf : RcFrame) (objs : List LcnfObj) : Prop := v.isLive = true →
    ∃ pv w,
      rf.envP v.id = some pv ∧
      rf.envH v.id = some (v.ty, w) ∧
      ValRep v.ty pv w objs ∧
      (¬v.ty.isScalar → ∃ bv : BitVec 64, w = Word.i64 bv ∧
          (v.noRc = true → (bv &&& 1#64) ≠ 0#64) ∧
          (v.persistent = true → (bv &&& 1#64) = 0#64 → ∃ o ∈ objs, o.addr = bv ∧ o.rc = 0#32) ∧
          (v.excl = true → v.noRc = false ∧ v.persistent = false ∧ v.owned = 1 ∧
              ((bv &&& 1#64) = 0#64 → ∃ o ∈ objs, o.addr = bv ∧ o.rc = 1#32)) ∧
          (v.noRc = false → v.persistent = false → v.borrowed = true → (bv &&& 1#64) = 0#64 →
              Backed objs (frameHandles rf) bv ∧
              match v.parent? with
              | none => Backed objs (rf.extH ++ rf.ghostH) bv
              | some p => ∃ pv, pv ∈ rf.ctx.vars ∧ pv.id = p ∧
                  pv.noRc = false ∧ pv.persistent = false ∧ (0 < pv.owned ∨ pv.borrowed = true) ∧
                  Backed objs ((match rf.envH p with
                    | some (_, w) => match w.toBV64? with | some bp => [bp] | none => []
                    | none => []) ++ (rf.extH ++ rf.ghostH)) bv))
/-- Per-variable ownership, representation, exclusivity, and borrow-backing invariant under `ct`
(`VarInvWith [] = VarInv` definitionally by `rfl`). -/
@[expose] def VarInvWith (ct : CloTab) (v : RcVar) (rf : RcFrame) (objs : List LcnfObj) : Prop :=
  match ct with
  | [] => VarInv v rf objs
  | _ :: _ =>
    v.isLive = true → ∃ pv w,
        rf.envP v.id = some pv ∧
        rf.envH v.id = some (v.ty, w) ∧
        ValRepWith ct v.ty pv w objs ∧
        (¬v.ty.isScalar → ∃ bv : BitVec 64, w = Word.i64 bv ∧
            (v.noRc = true → (bv &&& 1#64) ≠ 0#64) ∧
            (v.persistent = true → (bv &&& 1#64) = 0#64 → ∃ o ∈ objs, o.addr = bv ∧ o.rc = 0#32) ∧
            (v.excl = true → v.noRc = false ∧ v.persistent = false ∧ v.owned = 1 ∧
                ((bv &&& 1#64) = 0#64 → ∃ o ∈ objs, o.addr = bv ∧ o.rc = 1#32)) ∧
            (v.noRc = false → v.persistent = false → v.borrowed = true → (bv &&& 1#64) = 0#64 →
                Backed objs (frameHandles rf) bv ∧
                match v.parent? with
                | none => Backed objs (rf.extH ++ rf.ghostH) bv
                | some p => ∃ pv, pv ∈ rf.ctx.vars ∧ pv.id = p ∧
                    pv.noRc = false ∧ pv.persistent = false ∧
                    (0 < pv.owned ∨ pv.borrowed = true) ∧
                    Backed objs ((match rf.envH p with
                      | some (_, w) => match w.toBV64? with | some bp => [bp] | none => []
                      | none => []) ++ (rf.extH ++ rf.ghostH)) bv))
/-- Invariant for pending `isShared` predicates `(b, x)` recorded in `ctx.sharedPreds`. -/
@[expose] def SharedPredInv (rf : RcFrame) (objs : List LcnfObj) : Prop :=
  ∀ p ∈ rf.ctx.sharedPreds, ∀ vb vx,
    rf.ctx.get? p.1 = some vb →
    rf.ctx.get? p.2 = some vx →
    vb.isLive = true →
    vx.noRc = false →
    vx.persistent = false →
    (((rf.envP p.1).bind PVal.tag? = some 0 → ∃ bv : BitVec 64,
        rf.envH p.2 = some (vx.ty, Word.i64 bv) ∧ (bv &&& 1#64) = 0#64 ∧
        (0 < vx.owned → nonPersistRefs objs bv +
            (localHandlesExcept rf.ctx rf.envH p.2 ++ rf.extH ++ rf.ghostH).count bv = 0 ∧
          ∃ o ∈ objs, o.addr = bv ∧ o.rc.toNat = vx.owned)) ∧
     ((rf.envP p.1).bind PVal.tag? = some 1 → 0 < vx.owned → ∃ bv : BitVec 64,
        rf.envH p.2 = some (vx.ty, Word.i64 bv) ∧ (bv &&& 1#64) = 0#64 ∧
        ∃ o ∈ objs, o.addr = bv ∧ (o.rc = 0#32 ∨ vx.owned < o.rc.toNat)))
/-- Combined heap and Perceus RC soundness invariant at runtime base `rt`. -/
@[expose] def RcInv (rt : BitVec 64) (rf : RcFrame) (σ : HState) : Prop := HeapClean rt σ ∧
  (rf.ctx.vars.map RcVar.id).Nodup ∧
  HandlesRcSound (frameHandles rf) σ.objs ∧
  (∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs) ∧
  SharedPredInv rf σ.objs
/-- Combined heap and Perceus RC soundness invariant at runtime base `rt` under `ct`
(`RcInvWith [] = RcInv` definitionally by `rfl`). -/
@[expose] def RcInvWith (ct : CloTab) (rt : BitVec 64) (rf : RcFrame) (σ : HState) : Prop :=
  match ct with
  | [] => RcInv rt rf σ
  | _ :: _ =>
    HeapClean rt σ ∧
    (rf.ctx.vars.map RcVar.id).Nodup ∧
    HandlesRcSound (frameHandles rf) σ.objs ∧
    (∀ v ∈ rf.ctx.vars, VarInvWith ct v rf σ.objs) ∧
    SharedPredInv rf σ.objs
theorem varInvWith_iff {ct : CloTab} {v : RcVar} {rf : RcFrame} {objs : List LcnfObj} :
    VarInvWith ct v rf objs ↔ (v.isLive = true → ∃ pv w, rf.envP v.id = some pv ∧
          rf.envH v.id = some (v.ty, w) ∧ ValRepWith ct v.ty pv w objs ∧ (¬v.ty.isScalar →
            ∃ bv : BitVec 64, w = Word.i64 bv ∧ (v.noRc = true → (bv &&& 1#64) ≠ 0#64) ∧
              (v.persistent = true → (bv &&& 1#64) = 0#64 →
                ∃ o ∈ objs, o.addr = bv ∧ o.rc = 0#32) ∧ (v.excl = true →
                v.noRc = false ∧ v.persistent = false ∧ v.owned = 1 ∧
                  ((bv &&& 1#64) = 0#64 → ∃ o ∈ objs, o.addr = bv ∧ o.rc = 1#32)) ∧
              (v.noRc = false → v.persistent = false → v.borrowed = true → (bv &&& 1#64) = 0#64 →
                  Backed objs (frameHandles rf) bv ∧
                  match v.parent? with
                  | none => Backed objs (rf.extH ++ rf.ghostH) bv
                  | some p => ∃ pv, pv ∈ rf.ctx.vars ∧ pv.id = p ∧
                      pv.noRc = false ∧ pv.persistent = false ∧
                      (0 < pv.owned ∨ pv.borrowed = true) ∧
                      Backed objs ((match rf.envH p with
                        | some (_, w) => match w.toBV64? with | some bp => [bp] | none => []
                        | none => []) ++ (rf.extH ++ rf.ghostH)) bv))) := by
  cases ct <;> rfl
theorem rcInvWith_iff {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ : HState} :
    RcInvWith ct rt rf σ ↔ HeapClean rt σ ∧ (rf.ctx.vars.map RcVar.id).Nodup ∧
      HandlesRcSound (frameHandles rf) σ.objs ∧ (∀ v ∈ rf.ctx.vars, VarInvWith ct v rf σ.objs) ∧
      SharedPredInv rf σ.objs := by
  cases ct <;> rfl
theorem count_flatten {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (xss : List (List α)), xss.flatten.count a = (xss.map (List.count a)).sum
  | [] => by simp
  | xs :: xss => by simp [List.flatten_cons, List.count_append, count_flatten a xss]
theorem varHandles_count_eq_zero_of_ne {envH : HValEnv} {v : RcVar} {a : BitVec 64}
    (hdiff : ∀ bv, envH v.id = some (v.ty, Word.i64 bv) → bv ≠ a)
    (ht : ∀ ty w, envH v.id = some (ty, w) → w.toBV64? = some a → w = Word.i64 a ∧ ty = v.ty) :
    (varHandles envH v).count a = 0 := by
  unfold varHandles
  split
  · simp
  · rcases he : envH v.id with _ | ⟨ty, w⟩
    · simp
    · rcases hw : w.toBV64? with _ | bv
      · simp [hw]
      · simp only [hw]
        split
        · by_cases hba : bv = a
          · subst hba
            obtain ⟨rfl, rfl⟩ := ht ty w he hw
            exact absurd rfl (hdiff bv he)
          · rw [List.count_eq_zero]
            intro hm
            exact hba (List.eq_of_mem_replicate hm).symm
        · simp
theorem varHandles_subset_eq {envH envH' : HValEnv} {v : RcVar}
    (heq : envH v.id = envH' v.id) : varHandles envH' v = varHandles envH v := by
  simp [varHandles, heq]
private theorem localHandles_perm_filter_list (vars : List RcVar)
    (hnd : (vars.map RcVar.id).Nodup) (envH : HValEnv) (v : RcVar) (hv : v ∈ vars) :
    ((vars.map (varHandles envH)).flatten).Perm (varHandles envH v ++
        ((vars.filter (fun x => x.id != v.id)).map (varHandles envH)).flatten) := by
  induction vars with
  | nil => cases hv
  | cons u us ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hndu := hnd.1
    have hndus := hnd.2
    rcases List.mem_cons.mp hv with rfl | hv'
    · have hflt : List.filter (fun x => x.id != v.id) (v :: us) = us := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_self.mpr]
        intro w hw
        exact bne_iff_ne.mpr fun heq => hndu ⟨w, hw, heq⟩
      simp [hflt]
    · have huv : u.id ≠ v.id := fun heq => hndu ⟨v, hv', heq.symm⟩
      have hubne : (u.id != v.id) = true := bne_iff_ne.mpr huv
      simp only [List.filter_cons, hubne, ↓reduceIte, List.map_cons, List.flatten_cons]
      have hih := ih hndus hv'
      exact (hih.append_left _).trans (List.perm_append_comm_assoc _ _ _)
theorem localHandles_perm_filter {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (envH : HValEnv) (v : RcVar) (hv : v ∈ ctx.vars) :
    (localHandles ctx envH).Perm (varHandles envH v ++ localHandlesExcept ctx envH v.id) :=
  localHandles_perm_filter_list ctx.vars hnd envH v hv
theorem localHandles_count_eq_add {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (envH : HValEnv) {v : RcVar} (hv : v ∈ ctx.vars) (a : BitVec 64) :
    (localHandles ctx envH).count a =
      (varHandles envH v).count a + (localHandlesExcept ctx envH v.id).count a := by
  rw [(localHandles_perm_filter hnd envH v hv).count_eq, List.count_append]
theorem localHandlesExcept_congr_env {ctx : RcCtx} {envH envH' : HValEnv} (x : Nat)
    (hother : ∀ y, y ≠ x → envH' y = envH y) :
    localHandlesExcept ctx envH' x = localHandlesExcept ctx envH x := by
  unfold localHandlesExcept
  congr 1
  apply List.map_congr_left
  intro v hv
  simp only [List.mem_filter, bne_iff_ne] at hv
  exact varHandles_subset_eq (hother v.id hv.2).symm
theorem localHandles_congr_var_env {ctx : RcCtx} {envH envH' : HValEnv} (x : Nat)
    (hother : ∀ y, y ≠ x → envH' y = envH y)
    (hx : ∀ v ∈ ctx.vars, v.id = x → varHandles envH' v = varHandles envH v) :
    localHandles ctx envH' = localHandles ctx envH := by
  unfold localHandles
  congr 1
  apply List.map_congr_left
  intro v hv
  by_cases hvx : v.id = x
  · exact hx v hv hvx
  · exact varHandles_subset_eq (hother v.id hvx).symm
theorem nonPersistReach_mono_pred {P : BitVec 64 → Prop} {objs objs' : List LcnfObj}
    (hpres : ∀ o ∈ objs, o.Wf → P o.addr →
      ∃ o' ∈ objs', o'.addr = o.addr ∧ o'.rc = o.rc ∧ o'.childFields = o.childFields)
    (hclosed : ∀ o ∈ objs, o.Wf → P o.addr → ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → P f)
    (hwf : ∀ o ∈ objs, o.Wf) {r a : BitVec 64} (hr : P r) (hreach : NonPersistReach objs r a) :
    NonPersistReach objs' r a ∧ P a := by
  induction hreach with
  | refl h =>
    rcases h with ⟨o, ho, hoa, hnz⟩
    obtain ⟨o', ho', ha', hrc', _⟩ := hpres o ho (hwf o ho) (hoa ▸ hr)
    exact ⟨NonPersistReach.refl ⟨o', ho', ha'.trans hoa, hrc' ▸ hnz⟩, hr⟩
  | step _ hmem hv0 hnz ih =>
    rcases hmem with ⟨o, ho, hoa, hvcf⟩
    obtain ⟨ihr, hpu⟩ := ih
    obtain ⟨o', ho', ha', _, hcf'⟩ := hpres o ho (hwf o ho) (hoa ▸ hpu)
    have hpv : P _ := hclosed o ho (hwf o ho) (hoa ▸ hpu) _ hvcf hv0
    rcases hnz with ⟨ov, hov, hova, hovnz⟩
    obtain ⟨ov', hov', hva', hvrc', _⟩ := hpres ov hov (hwf ov hov) (hova ▸ hpv)
    exact ⟨NonPersistReach.step ihr ⟨o', ho', ha'.trans hoa, hcf'.symm ▸ hvcf⟩
      hv0 ⟨ov', hov', hva'.trans hova, hvrc' ▸ hovnz⟩, hpv⟩
theorem backed_trans_child {objs : List LcnfObj} (hnd : (objs.map LcnfObj.addr).Nodup)
    (hcl : lcnfHeapClosed objs)
    (hpersist : ∀ p ∈ objs, p.rc = 0#32 → ∀ f ∈ p.childFields, (f &&& 1#64) = 0#64 →
      ∃ q ∈ objs, q.addr = f ∧ q.rc = 0#32) {roots : List (BitVec 64)} {a f : BitVec 64}
    (hb : Backed objs roots a) {o : LcnfObj} (ho : o ∈ objs) (hoa : o.addr = a)
    (hf : f ∈ o.childFields) (hf0 : (f &&& 1#64) = 0#64) :
    Backed objs roots f := by
  by_cases hrc0 : o.rc = 0#32
  · obtain ⟨q, hq, hqa, hqrc⟩ := hpersist o ho hrc0 f hf hf0
    exact Or.inl ⟨q, hq, hqa, hqrc⟩
  · rcases hb with ⟨p, hp, hpa, hprc⟩ | ⟨r, hr, hreach⟩
    · have := obj_eq_of_addr_nodup hnd hp ho (hpa.trans hoa.symm)
      subst this
      exact absurd hprc hrc0
    · obtain ⟨o', ho', ho'a⟩ := hcl o ho f hf hf0
      by_cases ho'rc : o'.rc = 0#32
      · exact Or.inl ⟨o', ho', ho'a, ho'rc⟩
      · exact Or.inr ⟨r, hr, NonPersistReach.step hreach ⟨o, ho, hoa, hf⟩ hf0
          ⟨o', ho', ho'a, ho'rc⟩⟩
theorem backed_trans_child_simple {objs : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup) (hcl : lcnfHeapClosed objs)
    {handles roots : List (BitVec 64)} (hrc : HandlesRcSound handles objs) {a f : BitVec 64}
    (hb : Backed objs roots a) {o : LcnfObj} (ho : o ∈ objs) (hoa : o.addr = a)
    (hf : f ∈ o.childFields) (hf0 : (f &&& 1#64) = 0#64) :
    Backed objs roots f :=
  backed_trans_child hnd hcl hrc.1 hb ho hoa hf hf0
theorem backed_mono_roots {objs : List LcnfObj} {r1 r2 : List (BitVec 64)} {a : BitVec 64}
    (hsub : ∀ r ∈ r1, r ∈ r2) (hb : Backed objs r1 a) : Backed objs r2 a := by
  rcases hb with h | ⟨r, hr, hreach⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hsub r hr, hreach⟩
theorem backed_mono_heap {P : BitVec 64 → Prop} {objs objs' : List LcnfObj}
    (hpres : ∀ o ∈ objs, o.Wf → P o.addr →
      ∃ o' ∈ objs', o'.addr = o.addr ∧ o'.rc = o.rc ∧ o'.childFields = o.childFields)
    (hclosed : ∀ o ∈ objs, o.Wf → P o.addr → ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → P f)
    (hwf : ∀ o ∈ objs, o.Wf) {r1 r2 : List (BitVec 64)} (hsub : ∀ r ∈ r1, r ∈ r2 ∧ P r)
    {a : BitVec 64} (hpa : P a) (hb : Backed objs r1 a) :
    Backed objs' r2 a := by
  rcases hb with ⟨o, ho, hoa, hrc0⟩ | ⟨r, hr, hreach⟩
  · obtain ⟨o', ho', ha', hrc', _⟩ := hpres o ho (hwf o ho) (hoa ▸ hpa)
    exact Or.inl ⟨o', ho', ha'.trans hoa, hrc' ▸ hrc0⟩
  · obtain ⟨hr2, hpr⟩ := hsub r hr
    exact Or.inr ⟨r, hr2, (nonPersistReach_mono_pred hpres hclosed hwf hpr hreach).1⟩
theorem handlesRcSound_of_perm {h1 h2 : List (BitVec 64)} {objs : List LcnfObj}
    (hperm : h1.Perm h2) (hs : HandlesRcSound h1 objs) : HandlesRcSound h2 objs := by
  refine ⟨hs.1, fun y hy hpos => ?_⟩
  have hc := hperm.count_eq y.addr
  rw [← hc]
  exact hs.2 y hy hpos
theorem handlesRcSound_of_count_le {h1 h2 : List (BitVec 64)} {objs : List LcnfObj}
    (hle : ∀ a, h2.count a ≤ h1.count a) (hs : HandlesRcSound h1 objs) :
    HandlesRcSound h2 objs := by
  refine ⟨hs.1, fun y hy hpos => ?_⟩
  have h1y := hs.2 y hy hpos
  have hle_y := hle y.addr
  omega
theorem handlesRcSound_excl_unique {rf : RcFrame} {objs : List LcnfObj}
    (hndCtx : (rf.ctx.vars.map RcVar.id).Nodup) (hs : HandlesRcSound (frameHandles rf) objs)
    {v : RcVar} (hv : v ∈ rf.ctx.vars) (hno : v.noRc = false) (hpers : v.persistent = false)
    (hrtok : v.resetTok = false) (hown : v.owned = 1)
    {bv : BitVec 64} (hev : rf.envH v.id = some (v.ty, Word.i64 bv))
    {o : LcnfObj} (ho : o ∈ objs) (hwf : o.Wf) (hoa : o.addr = bv) (hrc1 : o.rc = 1#32) :
    nonPersistRefs objs bv = 0 ∧
    (localHandlesExcept rf.ctx rf.envH v.id ++ rf.extH ++ rf.ghostH).count bv = 0 ∧
    bv ∉ o.childFields := by
  have hb0 : (bv &&& 1#64) = 0#64 := hoa ▸ obj_addr_and1_zero hwf
  have htobv : (Word.i64 bv).toBV64? = some bv := rfl
  have hvh : varHandles rf.envH v = [bv] := by
    simp [varHandles, hno, hpers, hrtok, hown, hev, htobv, hb0]
  have hperm : (frameHandles rf).Perm
      (bv :: (localHandlesExcept rf.ctx rf.envH v.id ++ rf.extH ++ rf.ghostH)) := by
    unfold frameHandles
    have hp := localHandles_perm_filter hndCtx rf.envH v hv
    rw [hvh] at hp
    simpa [List.append_assoc] using hp.append_right (rf.extH ++ rf.ghostH)
  exact handlesRcSound_exclusive_no_aliases (handlesRcSound_of_perm hperm hs) ho hoa hrc1
private theorem put_go_nodup {v : RcVar} :
    ∀ {xs : List RcVar}, (xs.map RcVar.id).Nodup → ((RcCtx.put.go v xs).map RcVar.id).Nodup
  | [], _ => by simp [RcCtx.put.go]
  | u :: us, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd; unfold RcCtx.put.go
    split
    · next heq =>
      have hid : u.id = v.id := beq_iff_eq.mp heq
      simp only [List.map_cons, List.nodup_cons, List.mem_map, ← hid]
      exact hnd
    · next hne =>
      have hnev : u.id ≠ v.id := fun h => hne (beq_iff_eq.mpr h)
      have ih := put_go_nodup (v := v) hnd.2
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at ih ⊢
      refine ⟨?_, ih⟩
      rintro ⟨w, hw, heqw⟩
      have hmem : ∀ {xs : List RcVar} {w : RcVar}, w ∈ RcCtx.put.go v xs → w = v ∨ w ∈ xs := by
        intro xs
        induction xs with
        | nil => intro w hw'; simp [RcCtx.put.go] at hw'; exact Or.inl hw'
        | cons x xs ihx =>
          intro w hw'
          unfold RcCtx.put.go at hw'
          split at hw'
          · rcases List.mem_cons.mp hw' with rfl | h'
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ h')
          · rcases List.mem_cons.mp hw' with rfl | h'
            · exact Or.inr List.mem_cons_self
            · rcases ihx h' with rfl | hm
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ hm)
      rcases hmem hw with rfl | hmus
      · exact hnev heqw.symm
      · exact hnd.1 ⟨w, hmus, heqw⟩
/-- Kernel-reducible check for reserved closure-dispatch Tier-H environment prefixes
(`lcnf_apply_*` and `lcnf_pap_*`). -/
@[expose] def isReservedHoSym (s : String) : Bool :=
  ['l', 'c', 'n', 'f', '_', 'a', 'p', 'p', 'l', 'y', '_'].isPrefixOf s.toList ||
  ['l', 'c', 'n', 'f', '_', 'p', 'a', 'p', '_'].isPrefixOf s.toList
theorem applyTbl_name (k : Nat) (targets : List CloTarget) :
    (applyTbl k targets).name = applyTblSym k := rfl
theorem applyTbl_length (k : Nat) (targets : List CloTarget) :
    (applyTbl k targets).targets.length = targets.length := by simp [applyTbl]
theorem applyTbl_getElem?_of_ge {k : Nat} {targets : List CloTarget} {i fid : Nat}
    {sym : Sym} {arity : Nat} (hget : targets[i]? = some (fid, sym, arity)) (hle : k ≤ arity) :
    (applyTbl k targets).targets[i]? = some (cloThunkSym k fid) := by simp [applyTbl, hget, hle]
theorem applyTbl_getElem?_of_lt {k : Nat} {targets : List CloTarget} {i fid : Nat}
    {sym : Sym} {arity : Nat} (hget : targets[i]? = some (fid, sym, arity)) (hlt : arity < k) :
    (applyTbl k targets).targets[i]? = some (applyPanicSym k) := by
  simp [applyTbl, hget, Nat.not_le_of_gt hlt]
theorem lowerModuleHo_eq_lowerModule_of_no_closures {m : LcModule}
    (hpap : m.papTargets = []) (hmax : m.maxAp = 0) :
    lowerModuleHo m = lowerModule m := by
  have hclo : m.cloTargets = .ok [] := by simp [LcModule.cloTargets, hpap, Pure.pure, Except.pure]
  unfold lowerModuleHo lowerModule; rw [hclo]
  simp [hmax, Bind.bind, Except.bind, Pure.pure, Except.pure]
theorem papSym_inj {f₁ f₂ : String} : papSym f₁ = papSym f₂ ↔ f₁ = f₂ := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hl := congrArg String.toList h; simp only [papSym, String.toList_append] at hl
  exact String.ext_iff.mpr (List.append_cancel_left hl)
theorem isReservedHoSym_applySym (k : Nat) : isReservedHoSym (applySym k) = true := by
  unfold isReservedHoSym applySym; rw [String.toList_append]
  have hpfx : ['l', 'c', 'n', 'f', '_', 'a', 'p', 'p', 'l', 'y', '_'].isPrefixOf
      ("lcnf_apply_".toList ++ (String.ofList (natDigits 10 k)).toList) = true := by
    change "lcnf_apply_".toList.isPrefixOf
      ("lcnf_apply_".toList ++ (String.ofList (natDigits 10 k)).toList) = true; simp
  rw [hpfx]; rfl
theorem isReservedHoSym_papSym (f : String) : isReservedHoSym (papSym f) = true := by
  unfold isReservedHoSym papSym; rw [String.toList_append]
  have hpfx : ['l', 'c', 'n', 'f', '_', 'p', 'a', 'p', '_'].isPrefixOf
      ("lcnf_pap_".toList ++ f.toList) = true := by
    change "lcnf_pap_".toList.isPrefixOf ("lcnf_pap_".toList ++ f.toList) = true; simp
  rw [hpfx]; simp
theorem applySym_ne_papSym (k : Nat) (f : String) : applySym k ≠ papSym f := by
  intro h; have hl := congrArg (fun s => (s.toList)[5]?) h
  simp [applySym, papSym, String.toList_append] at hl
theorem not_isReservedHoSym_ne {nm : String} (h : !isReservedHoSym nm = true) :
    (∀ k, nm ≠ applySym k) ∧ (∀ f, nm ≠ papSym f) := by
  have hf : isReservedHoSym nm = false := by simpa using h
  exact ⟨fun k heq => by (rw [heq, isReservedHoSym_applySym] at hf; cases hf),
    fun f heq => by (rw [heq, isReservedHoSym_papSym] at hf; cases hf)⟩
/-- Erase a heap closure (`tag = closureTag`) to a canonical `Array` cell (`tag = arrayTag`)
preserving `addr`, `rc`, `Wf`, and `childFields`. -/
@[expose] def eraseCloObj (o : LcnfObj) : LcnfObj :=
  if o.tag = closureTag then
    { addr := o.addr, rc := o.rc, csSz := 0, other := 0, tag := arrayTag,
      cap := o.fields.length, fields := o.fields }
  else o
mutual
/-- Erase `PVal.clo` nodes to `PVal.arr` over the erased capture list. -/
@[expose] def eraseCloPVal : PVal → PVal
  | .ctor cidx fs sc => .ctor cidx (eraseCloPVals fs) sc
  | .arr xs => .arr (eraseCloPVals xs)
  | .clo _ _ fixed => .arr (eraseCloPVals fixed)
  | pv => pv
/-- Elementwise `eraseCloPVal` over a `List PVal`. -/
@[expose] def eraseCloPVals : List PVal → List PVal
  | [] => []
  | p :: ps => eraseCloPVal p :: eraseCloPVals ps
end
/-- Erase closures across a pure `PValEnv`. -/
@[expose] def eraseCloEnvP (ρ : PValEnv) : PValEnv := fun id => (ρ id).map eraseCloPVal
/-- Erase closure objects in `σ.objs` while preserving `st`, `scr`, and `scrLimbs`. -/
@[expose] def eraseCloState (σ : HState) : HState := { σ with objs := σ.objs.map eraseCloObj }
theorem eraseCloPVals_eq_map (ps : List PVal) : eraseCloPVals ps = ps.map eraseCloPVal := by
  induction ps with | nil => rfl | cons p ps ih => simp [eraseCloPVals, ih]
theorem eraseCloPVals_length (ps : List PVal) : (eraseCloPVals ps).length = ps.length := by
  rw [eraseCloPVals_eq_map, List.length_map]
theorem eraseCloPVals_eq_nil_iff {ps : List PVal} : eraseCloPVals ps = [] ↔ ps = [] := by
  cases ps <;> simp [eraseCloPVals]
theorem eraseCloEnvP_set (ρ : PValEnv) (x : Nat) (pv : PVal) :
    eraseCloEnvP (ρ.set x pv) = (eraseCloEnvP ρ).set x (eraseCloPVal pv) := by
  funext z; dsimp only [eraseCloEnvP, PValEnv.set]; split <;> rfl
theorem eraseCloEnvP_bindAll (ρ : PValEnv) (ps : List LcParam) (pvs : List PVal) :
    eraseCloEnvP (ρ.bindAll ps pvs) = (eraseCloEnvP ρ).bindAll ps (pvs.map eraseCloPVal) := by
  induction ps generalizing ρ pvs with
  | nil => cases pvs <;> rfl
  | cons p ps ih =>
    cases pvs with
    | nil => rfl
    | cons pv pvs =>
      simp only [PValEnv.bindAll, List.map_cons, ← eraseCloEnvP_set]; exact ih (ρ.set p.id pv) pvs
theorem eraseCloEnvP_evalArg (ρ : PValEnv) (a : LcArg) :
    (eraseCloEnvP ρ).evalArg a = (ρ.evalArg a).map eraseCloPVal := by cases a <;> rfl
theorem eraseCloEnvP_evalArgs (ρ : PValEnv) (as : List LcArg) :
    (eraseCloEnvP ρ).evalArgs as = (ρ.evalArgs as).map (List.map eraseCloPVal) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [PValEnv.evalArgs, eraseCloEnvP_evalArg, ih]
    cases ρ.evalArg a <;> cases ρ.evalArgs as <;> rfl
theorem eraseCloObj_addr (o : LcnfObj) : (eraseCloObj o).addr = o.addr := by
  unfold eraseCloObj; split <;> rfl
theorem eraseCloObj_rc (o : LcnfObj) : (eraseCloObj o).rc = o.rc := by
  unfold eraseCloObj; split <;> rfl
theorem eraseCloObj_childFields (o : LcnfObj) : (eraseCloObj o).childFields = o.childFields := by
  unfold eraseCloObj; by_cases h : o.tag = closureTag <;> simp [h, LcnfObj.childFields]
theorem eraseCloObj_withRc (o : LcnfObj) (rc' : BitVec 32) :
    eraseCloObj (o.withRc rc') = (eraseCloObj o).withRc rc' := by
  unfold eraseCloObj LcnfObj.withRc; dsimp only; split <;> rfl
theorem eraseCloObj_eq_self {o : LcnfObj} (h : o.tag ≠ closureTag) : eraseCloObj o = o := by
  simp [eraseCloObj, h]
theorem eraseCloObj_wf {o : LcnfObj} (hwf : o.Wf) : (eraseCloObj o).Wf := by
  unfold eraseCloObj
  by_cases htag : o.tag = closureTag
  · simp only [htag, ↓reduceIte]
    have hwf' := hwf
    unfold LcnfObj.Wf at hwf'; simp only [htag, ↓reduceIte] at hwf'
    rcases hwf' with ⟨ha0, hamod, hrc0, _, _, _, _, _, _, _, hflen, _, _⟩
    unfold LcnfObj.Wf LcnfObj.totalBytes
    have hat : arrayTag ≠ closureTag := by decide
    simp only [↓reduceIte, hat]
    refine ⟨ha0, hamod, hrc0, by decide, by decide, by decide, ?_, ?_, ?_,
      Nat.le_refl _, by omega⟩
    · simp [rtMinObjBytes]; omega
    · simp [rtMaxObjBytes]; omega
    · omega
  · simp [htag, hwf]
theorem eraseCloObj_arrCanon {o : LcnfObj} (hwf : o.Wf) (htag : o.tag = closureTag) :
    ArrCanon (eraseCloObj o) := by
  have hwf' := hwf
  unfold LcnfObj.Wf at hwf'; simp only [htag, ↓reduceIte] at hwf'
  rcases hwf' with ⟨ha0, hamod, hrc0, _, _, _, _, _, _, _, hflen, _, _⟩
  simp only [eraseCloObj, htag, ↓reduceIte, ArrCanon, arrMaxCap]
  exact ⟨ha0, hamod, hrc0, trivial, trivial, trivial, Nat.le_refl _, by omega⟩
theorem objDataEq_eraseCloObj {o o' : LcnfObj} (hd : ObjDataEq o o') :
    ObjDataEq (eraseCloObj o) (eraseCloObj o') := by
  rcases hd with ⟨ha, hwf', ht, hf, hs, has, hsl, hl, hc, ho, hcs, hfi, har⟩
  by_cases htag : o.tag = closureTag
  · have htag' : o'.tag = closureTag := ht.trans htag
    have hwf_e : (eraseCloObj o').Wf := eraseCloObj_wf hwf'
    simp only [eraseCloObj, htag, htag', ↓reduceIte] at hwf_e ⊢
    exact ⟨ha, hwf_e, rfl, hf, rfl, rfl, rfl, rfl, hf ▸ rfl, rfl, rfl, rfl, rfl⟩
  · have htag' : o'.tag ≠ closureTag := fun h => htag (ht.symm.trans h)
    simp only [eraseCloObj, htag, htag', ↓reduceIte]
    exact ⟨ha, hwf', ht, hf, hs, has, hsl, hl, hc, ho, hcs, hfi, har⟩
theorem eraseCloPVal_tag? (pv : PVal) : (eraseCloPVal pv).tag? = pv.tag? := by
  cases pv <;> rfl
mutual
theorem objRep_eraseClo {ct : CloTab} :
    ∀ (pv : PVal) (bv : BitVec 64) (objs : List LcnfObj),
      ObjRepWith ct pv bv objs → ObjRep (eraseCloPVal pv) bv (objs.map eraseCloObj)
  | .erased, bv, _, h => h
  | .bits w v, bv, objs, h => by
    dsimp only [ObjRepWith] at h; dsimp only [eraseCloPVal, ObjRep]
    rcases h with ⟨hw, hbv⟩ | ⟨hw, o, ho, hoa, hwf, ht, hfs, hsd⟩
    · exact Or.inl ⟨hw, hbv⟩
    · have hne : o.tag ≠ closureTag := by rw [ht]; decide
      refine Or.inr ⟨hw, eraseCloObj o, List.mem_map_of_mem ho, ?_⟩
      rw [eraseCloObj_eq_self hne]; exact ⟨hoa, hwf, ht, hfs, hsd⟩
  | .nat n, bv, objs, h => by
    dsimp only [ObjRepWith] at h; dsimp only [eraseCloPVal, ObjRep]; unfold natRep at h ⊢
    by_cases hn : n < 2 ^ 63
    · simp only [hn, ↓reduceIte] at h ⊢; exact h
    · simp only [hn, ↓reduceIte] at h ⊢
      rcases h with ⟨hb0, o, ho, hoa, hc⟩
      have hne : o.tag ≠ closureTag := by rw [hc.2.1]; decide
      refine ⟨hb0, eraseCloObj o, List.mem_map_of_mem ho, ?_⟩
      rw [eraseCloObj_eq_self hne]; exact ⟨hoa, hc⟩
  | .ctor cidx fs sc, bv, objs, h => by
    dsimp only [ObjRepWith] at h; dsimp only [eraseCloPVal]; rw [ObjRep.eq_4]
    rcases h with ⟨hfs, hsc, hc63, hbv⟩ | ⟨hne_e, o, ho, hoa, hwf, ht, ht244, hsc, hfr⟩
    · subst hfs; exact Or.inl ⟨rfl, hsc, hc63, hbv⟩
    · have hne_tag : o.tag ≠ closureTag := by unfold closureTag; omega
      have hne_e' : ¬(eraseCloPVals fs = [] ∧ sc = []) := fun ⟨h1, h2⟩ =>
        hne_e ⟨eraseCloPVals_eq_nil_iff.mp h1, h2⟩
      refine Or.inr ⟨hne_e', eraseCloObj o, List.mem_map_of_mem ho, ?_⟩
      rw [eraseCloObj_eq_self hne_tag]
      exact ⟨hoa, hwf, ht, ht244, hsc, objFieldsRep_eraseClo fs o.fields objs hfr⟩
  | .str s, bv, objs, h => by
    rcases h with ⟨o, ho, hoa, hwf, hcan, hpl, hsl⟩
    have hne : o.tag ≠ closureTag := by rw [hcan.2.2.2.2.2.1]; decide
    dsimp only [eraseCloPVal]; rw [ObjRep.eq_5]
    refine ⟨eraseCloObj o, List.mem_map_of_mem ho, ?_⟩
    rw [eraseCloObj_eq_self hne]; exact ⟨hoa, hwf, hcan, hpl, hsl⟩
  | .arr xs, bv, objs, h => by
    rcases h with ⟨o, ho, hoa, hwf, hcan, hfr⟩
    have hne : o.tag ≠ closureTag := by rw [hcan.2.2.2.2.2.1]; decide
    dsimp only [eraseCloPVal]; rw [ObjRep.eq_6]
    refine ⟨eraseCloObj o, List.mem_map_of_mem ho, ?_⟩
    rw [eraseCloObj_eq_self hne]; exact ⟨hoa, hwf, hcan, objFieldsRep_eraseClo xs o.fields objs hfr⟩
  | .barr bs, bv, objs, h => by
    rcases h with ⟨o, ho, hoa, hwf, hcan, hsd⟩
    have hne : o.tag ≠ closureTag := by rw [hcan.2.2.2.2.2.1]; decide
    dsimp only [eraseCloPVal]; rw [ObjRep.eq_7]
    refine ⟨eraseCloObj o, List.mem_map_of_mem ho, ?_⟩
    rw [eraseCloObj_eq_self hne]; exact ⟨hoa, hwf, hcan, hsd⟩
  | .int _, _, _, h => False.elim h
  | .clo f arity fixed, bv, objs, h => by
    dsimp only [ObjRepWith] at h; split at h
    · exact False.elim h
    · rcases h with ⟨_, _, _, _, o, ho, hoa, hwf, htag, _, _, hfr⟩
      dsimp only [eraseCloPVal]; rw [ObjRep.eq_6]
      refine ⟨eraseCloObj o, List.mem_map_of_mem ho, (eraseCloObj_addr o).trans hoa,
        eraseCloObj_wf hwf, eraseCloObj_arrCanon hwf htag, ?_⟩
      have hf_eq : (eraseCloObj o).fields = o.fields := by simp [eraseCloObj, htag]
      rw [hf_eq]; exact objFieldsRep_eraseClo fixed o.fields objs hfr
theorem objFieldsRep_eraseClo {ct : CloTab} :
    ∀ (pvs : List PVal) (bvs : List (BitVec 64)) (objs : List LcnfObj),
      objFieldsRepWith ct pvs bvs objs →
      objFieldsRep (eraseCloPVals pvs) bvs (objs.map eraseCloObj)
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | p :: ps, b :: bs, objs, ⟨h1, h2⟩ =>
    ⟨objRep_eraseClo p b objs h1, objFieldsRep_eraseClo ps bs objs h2⟩
end
theorem valRep_eraseClo {ct : CloTab} {ty : LcTy} {pv : PVal} {w : Word} {objs : List LcnfObj}
    (h : ValRepWith ct ty pv w objs) :
    ValRep ty (eraseCloPVal pv) w (objs.map eraseCloObj) := by
  rw [valRepWith_iff] at h
  unfold ValRep
  by_cases hsc : ty.isScalar = true
  · simp only [hsc, ↓reduceIte] at h ⊢
    rcases h with ⟨bv, rfl, rfl⟩ | ⟨c, rfl, hc, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨bv, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨c, rfl, hc, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases h with ⟨bv, rfl, hobj, h1, h2⟩
    exact ⟨bv, rfl, objRep_eraseClo pv bv objs hobj, h1, h2⟩
theorem valRepWith_cast {ct : CloTab} {ty1 ty2 : LcTy} {pv : PVal} {w : Word}
    {objs : List LcnfObj} (hvr : ValRepWith ct ty1 pv w objs)
    (hsc : ty1.isScalar = ty2.isScalar) (hw : ty1.width = ty2.width)
    (hobj : ty2 = .object → ty1 = .object) (htag : ty2 = .tagged → ty1 = .tagged) :
    ValRepWith ct ty2 pv w objs := by
  rw [valRepWith_iff] at hvr ⊢
  by_cases hs : ty2.isScalar = true
  · have hs1 : ty1.isScalar = true := hsc.trans hs
    simp only [hs1, hs, ↓reduceIte, hw] at hvr ⊢
    exact hvr
  · have hs1 : ty1.isScalar = false := hsc.trans (Bool.eq_false_iff.mpr hs)
    simp only [hs1, Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at hvr ⊢
    rcases hvr with ⟨bv, hweq, hrep, ho1, ht1⟩
    exact ⟨bv, hweq, hrep, fun h => ho1 (hobj h), fun h => ht1 (htag h)⟩
theorem map_addr_eraseCloObj (objs : List LcnfObj) :
    (objs.map eraseCloObj).map LcnfObj.addr = objs.map LcnfObj.addr := by
  rw [List.map_map]
  refine List.map_congr_left fun o _ => eraseCloObj_addr o
theorem mem_eraseCloObj_addr_rc_iff {objs : List LcnfObj} {a : BitVec 64}
    {P : BitVec 32 → Prop} : (∃ o' ∈ objs.map eraseCloObj, o'.addr = a ∧ P o'.rc) ↔
    (∃ o ∈ objs, o.addr = a ∧ P o.rc) := by
  constructor
  · rintro ⟨o', ho', ha, hp⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'
    rw [eraseCloObj_addr] at ha
    rw [eraseCloObj_rc] at hp
    exact ⟨o, ho, ha, hp⟩
  · rintro ⟨o, ho, ha, hp⟩
    exact ⟨eraseCloObj o, List.mem_map_of_mem ho, (eraseCloObj_addr o).trans ha,
      (eraseCloObj_rc o).symm ▸ hp⟩
theorem mem_eraseCloObj_addr_rc_eq_iff {objs : List LcnfObj} {a : BitVec 64} {c : BitVec 32} :
    (∃ o' ∈ objs.map eraseCloObj, o'.addr = a ∧ o'.rc = c) ↔
    (∃ o ∈ objs, o.addr = a ∧ o.rc = c) :=
  mem_eraseCloObj_addr_rc_iff (P := (· = c))
theorem mem_eraseCloObj_addr_rc_ne_iff {objs : List LcnfObj} {a : BitVec 64} {c : BitVec 32} :
    (∃ o' ∈ objs.map eraseCloObj, o'.addr = a ∧ o'.rc ≠ c) ↔
    (∃ o ∈ objs, o.addr = a ∧ o.rc ≠ c) :=
  mem_eraseCloObj_addr_rc_iff (P := (· ≠ c))
theorem mem_eraseCloObj_addr_iff {objs : List LcnfObj} {a : BitVec 64} :
    (∃ o' ∈ objs.map eraseCloObj, o'.addr = a) ↔ (∃ o ∈ objs, o.addr = a) := by
  simpa using mem_eraseCloObj_addr_rc_iff (objs := objs) (a := a) (P := fun _ => True)
theorem objRepWith_even_mem {ct : CloTab} {pv : PVal} {bv : BitVec 64} {objs : List LcnfObj}
    (hrep : ObjRepWith ct pv bv objs) (heven : (bv &&& 1#64) = 0#64) :
    ∃ o ∈ objs, o.addr = bv := by
  cases pv with
  | erased => dsimp only [ObjRepWith] at hrep; rw [hrep] at heven; cases heven
  | bits w v =>
    rcases hrep with ⟨hw, rfl⟩ | ⟨_, o, ho, hoa, _⟩
    · exact absurd heven (bv64_tagged_bits_and1 hw v)
    · exact ⟨o, ho, hoa⟩
  | nat n =>
    dsimp only [ObjRepWith, natRep] at hrep
    by_cases hn : n < 2 ^ 63
    · simp only [hn, ↓reduceIte] at hrep; rw [hrep] at heven
      exact absurd heven (boxNat_and1_ne_zero n)
    · simp only [hn, ↓reduceIte] at hrep; obtain ⟨_, o, ho, hoa, _⟩ := hrep; exact ⟨o, ho, hoa⟩
  | int _ => exact False.elim hrep
  | ctor cidx _ _ =>
    rcases hrep with ⟨_, _, _, rfl⟩ | ⟨_, o, ho, hoa, _⟩
    · exact absurd heven (boxNat_and1_ne_zero cidx)
    · exact ⟨o, ho, hoa⟩
  | str _ | arr _ | barr _ => obtain ⟨o, ho, hoa, _⟩ := hrep; exact ⟨o, ho, hoa⟩
  | clo _ _ _ =>
    dsimp only [ObjRepWith] at hrep
    by_cases hc : ct.isEmpty = true
    · simp [hc] at hrep
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrep
      obtain ⟨_, _, _, _, o, ho, hoa, _⟩ := hrep; exact ⟨o, ho, hoa⟩
theorem map_eraseCloObj_set (objs : List LcnfObj) (idx : Nat) (o' : LcnfObj) :
    (objs.set idx o').map eraseCloObj = (objs.map eraseCloObj).set idx (eraseCloObj o') := by
  induction objs generalizing idx with
  | nil => rfl
  | cons hd tl ih =>
    cases idx with
    | zero => rfl
    | succ k => simp [List.set, ih k]
theorem map_eraseCloObj_eraseIdx (objs : List LcnfObj) (idx : Nat) :
    (objs.eraseIdx idx).map eraseCloObj = (objs.map eraseCloObj).eraseIdx idx := by
  induction objs generalizing idx with
  | nil => rfl
  | cons hd tl ih =>
    cases idx with
    | zero => rfl
    | succ k => simp [List.eraseIdx, ih k]
theorem readNatLE_p_eq (bs : List UInt8) (k off : Nat) :
    PVal.readNatLE bs off k = readNatLE bs off k := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    change (bs.getD off 0).toNat + 256 * PVal.readNatLE bs (off + 1) k =
      (bs.getD off 0).toNat + 256 * readNatLE bs (off + 1) k
    rw [ih]
theorem readBitsLE_p_eq (w : Nat) (bs : List UInt8) (off : Nat) :
    PVal.readBitsLE w bs off = readBitsLE w bs off := by
  unfold PVal.readBitsLE readBitsLE; rw [readNatLE_p_eq]
theorem scalarRep_extract_box {t : LcTy} (ht : t.isScalar = true)
    {pv_y : PVal} {w_y : Word} (hsr : ScalarRep t.width pv_y w_y) :
    ∃ bv : BitVec t.width, w_y = ⟨t.toTTy, bv⟩ ∧ PVal.box t pv_y = some (.bits t.width bv) := by
  rcases hsr with ⟨bv, rfl, rfl⟩ | ⟨c, rfl, _, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨bv, rfl, ?_⟩
    cases t <;> simp_all [PVal.box, LcTy.width, LcTy.isScalar] <;>
      exact congrArg (PVal.bits _) (BitVec.setWidth_eq _)
  · refine ⟨BitVec.ofNat t.width c, rfl, ?_⟩
    cases t <;> simp_all [PVal.box, LcTy.width, LcTy.isScalar]
  · refine ⟨0#t.width, rfl, ?_⟩
    cases t <;> simp_all [PVal.box, LcTy.width, LcTy.isScalar]
@[expose] def noCloRec : PVal → Bool
  | .erased | .bits _ _ | .nat _ | .str _ | .barr _ | .int _ => true
  | .ctor _ [] _ => true
  | _ => false
theorem eraseCloObj_mem_of_tag_ne_array {o_e : LcnfObj} {objs : List LcnfObj}
    (hm : o_e ∈ objs.map eraseCloObj) (hne : o_e.tag ≠ arrayTag) : o_e ∈ objs := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
  by_cases hct : o.tag = closureTag
  · simp [eraseCloObj, hct] at hne
  · rwa [eraseCloObj_eq_self hct]
theorem eraseCloPVal_of_noCloRec {pv : PVal} (h : noCloRec pv = true) :
    eraseCloPVal pv = pv := by
  cases pv with
  | ctor c fs sc => cases fs with | nil => rfl | cons _ _ => simp [noCloRec] at h
  | arr _ | clo _ _ _ => simp [noCloRec] at h
  | _ => rfl
theorem valRepWith_of_noCloRec_erased {ct : CloTab} {ty : LcTy} {pv : PVal} {w : Word}
    {objs : List LcnfObj} (hno : noCloRec pv = true)
    (hvr : ValRep ty (eraseCloPVal pv) w (objs.map eraseCloObj)) :
    ValRepWith ct ty pv w objs := by
  rw [eraseCloPVal_of_noCloRec hno] at hvr
  rw [valRepWith_iff]; unfold ValRep at hvr
  by_cases hsc : ty.isScalar = true
  · simp only [hsc, ↓reduceIte] at hvr ⊢; exact hvr
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hvr ⊢
    rcases hvr with ⟨bv, rfl, hobj, h1, h2⟩
    refine ⟨bv, rfl, ?_, h1, h2⟩
    cases pv with
    | erased => exact hobj
    | bits bw bval =>
      dsimp only [ObjRep] at hobj; dsimp only [ObjRepWith]
      rcases hobj with h_inl | ⟨hw, o_e, ho_e, hoa, hwf, ht, hf, hsd⟩
      · exact Or.inl h_inl
      · exact Or.inr ⟨hw, o_e, eraseCloObj_mem_of_tag_ne_array ho_e (by rw [ht]; decide),
          hoa, hwf, ht, hf, hsd⟩
    | nat n =>
      dsimp only [ObjRep] at hobj; dsimp only [ObjRepWith]; unfold natRep at hobj ⊢
      by_cases hn : n < 2 ^ 63
      · simp only [hn, ↓reduceIte] at hobj ⊢; exact hobj
      · simp only [hn, ↓reduceIte] at hobj ⊢
        rcases hobj with ⟨hb0, o_e, ho_e, hoa, hc⟩
        exact ⟨hb0, o_e, eraseCloObj_mem_of_tag_ne_array ho_e (by rw [hc.2.1]; decide), hoa, hc⟩
    | str s =>
      rw [ObjRep.eq_5] at hobj; rcases hobj with ⟨o_e, ho_e, hoa, hwf, hc, hp, hl⟩
      exact ⟨o_e, eraseCloObj_mem_of_tag_ne_array ho_e (by rw [hc.2.2.2.2.2.1]; decide),
        hoa, hwf, hc, hp, hl⟩
    | barr bs =>
      rw [ObjRep.eq_7] at hobj; rcases hobj with ⟨o_e, ho_e, hoa, hwf, hc, hsd⟩
      exact ⟨o_e, eraseCloObj_mem_of_tag_ne_array ho_e (by rw [hc.2.2.2.2.2.1]; decide),
        hoa, hwf, hc, hsd⟩
    | ctor cidx fs sc =>
      cases fs with
      | cons _ _ => simp [noCloRec] at hno
      | nil =>
        rw [ObjRep.eq_4] at hobj; dsimp only [ObjRepWith]
        rcases hobj with h_inl | ⟨hne_e, o_e, ho_e, hoa, hwf, ht, ht244, hsc_e, hfr_e⟩
        · exact Or.inl h_inl
        · refine Or.inr ⟨hne_e, o_e,
            eraseCloObj_mem_of_tag_ne_array ho_e (by unfold arrayTag; omega),
            hoa, hwf, ht, ht244, hsc_e, ?_⟩
          cases hof : o_e.fields with
          | nil => trivial
          | cons _ _ => rw [hof] at hfr_e; exact False.elim hfr_e
    | int _ => exact False.elim hobj
    | arr _ | clo _ _ _ => simp [noCloRec] at hno
end LeanQbe.T.LeanLCNF.Sem
