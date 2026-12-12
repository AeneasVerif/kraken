module

public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.ExpandPureSound

/-!
# Tier-H Heap / RC Soundness of `expandResetReuse` (`Passes.ResetReuse.ExpandSound`)

Re-exports `ExpandPureSound` (`fbipCode_noResetReuse`, `expandResetReuse_pwp_sound`) and proves
Tier-H heap / reference-counting weakest-precondition preservation (`HWpFbip` and `HWp`) across
`expandResetReuse`, `expandResetReuseDecl`, and `expandResetReuseMod`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.ResetReuse

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes

/-! ## 2. Tier-H Heap / RC Soundness of `expandResetReuse` (`HWpFbip` & `HWp`) -/

private theorem ctor_not_isScalar_of_minBytes {ci : LcCtor}
    (hmin : Runtime.Spec.rtMinObjBytes ≤ ci.byteSize) : ci.isScalar = false := by
  cases hs : ci.isScalar with
  | false => rfl
  | true =>
    simp only [LcCtor.isScalar, Bool.and_eq_true, beq_iff_eq] at hs
    simp only [LcCtor.byteSize, hs.1.1, hs.1.2, hs.2, Runtime.Spec.rtMinObjBytes] at hmin
    omega

private theorem evalArgOwn_and_at_object_of_getBV64 {ρ : HValEnv} {x : Nat} {addr : BitVec 64}
    (h : ρ.getBV64? x = some addr) :
    ρ.evalArgOwn (.var x) = some (Word.i64 addr) ∧
      ρ.evalArgAt (.var x) .object = some (Word.i64 addr) := by
  dsimp only [HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.evalArgAt] at h ⊢
  cases hρ : ρ x with
  | none => simp [hρ] at h
  | some p =>
    rcases p with ⟨ty, ⟨t, v⟩⟩
    simp only [hρ, Option.map_some, Option.bind_some] at h ⊢
    cases t with
    | bits w =>
      by_cases hw : w = 64
      · subst hw
        dsimp only [Word.toBV64?] at h
        injection h with hv; subst hv
        exact ⟨rfl, rfl⟩
      · have hnone : Word.toBV64? ⟨.bits w, v⟩ = none := by
          unfold Word.toBV64?
          split
          · rename_i hEq; cases hEq; exact absurd rfl hw
          · rfl
        rw [hnone] at h; cases h
    | bool | float _ | pair _ _ => cases h

/-- Exclusive-field release loop for `LcVal.reset` carrying constructor tag and arity bounds
needed by `LcVal.oproj` and `LcCode.oset`. -/
@[expose] def HResetReleaseFbip (addr : BitVec 64) (n : Nat) (K : HPost) :
    Nat → HState → Prop
  | 0, σ => K (Word.i64 addr) σ
  | i + 1, σ =>
    let fi := n - 1 - i
    ∃ (idx : Nat) (hidx : idx < σ.objs.length),
      let o := σ.objs[idx]'hidx
      o.addr = addr ∧ o.tag ≤ 244 ∧ fi < o.fields.length ∧
      HDecN (o.fields.getD fi 1#64) .tobject true 1
        (fun σ' =>
          ∃ (idx2 : Nat) (hidx2 : idx2 < σ'.objs.length),
            let o2 := σ'.objs[idx2]'hidx2
            let o2' : LcnfObj := { o2 with fields := o2.fields.set fi 1#64 }
            o2.addr = addr ∧ o2.tag ≤ 244 ∧ fi < o2.fields.length ∧
            HResetReleaseFbip addr n K i { σ' with objs := σ'.objs.set idx2 o2' }) σ

theorem HResetReleaseFbip_mono {addr : BitVec 64} {n : Nat} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) :
    ∀ k σ, HResetReleaseFbip addr n K₁ k σ → HResetReleaseFbip addr n K₂ k σ
  | 0, _, h => hK _ _ h
  | k + 1, _, ⟨idx, hidx, ha, ht, hlt, hdec⟩ =>
    ⟨idx, hidx, ha, ht, hlt, HDecN_mono (fun _ ⟨idx2, hidx2, ha2, ht2, hlt2, hrec⟩ =>
      ⟨idx2, hidx2, ha2, ht2, hlt2, HResetReleaseFbip_mono hK k _ hrec⟩) 1 _ hdec⟩

theorem HResetReleaseFbip_conseq_addr {addr : BitVec 64} {n : Nat} {K₁ : HPost}
    {K₂ : HState → Prop} (hK : ∀ σ, K₁ (Word.i64 addr) σ → K₂ σ) :
    ∀ k σ, HResetReleaseFbip addr n K₁ k σ → HResetReleaseFbip addr n (fun _ σ' => K₂ σ') k σ
  | 0, _, h => hK _ h
  | k + 1, _, ⟨idx, hidx, ha, ht, hlt, hdec⟩ =>
    ⟨idx, hidx, ha, ht, hlt, HDecN_mono (fun _ ⟨idx2, hidx2, ha2, ht2, hlt2, hrec⟩ =>
      ⟨idx2, hidx2, ha2, ht2, hlt2, HResetReleaseFbip_conseq_addr hK k _ hrec⟩) 1 _ hdec⟩

theorem HResetReleaseFbip_to_HResetRelease {addr : BitVec 64} {n : Nat} {K : HPost} :
    ∀ k σ, HResetReleaseFbip addr n K k σ → HResetRelease addr n K k σ
  | 0, _, h => h
  | k + 1, _, ⟨idx, hidx, ha, _, hlt, hdec⟩ =>
    ⟨idx, hidx, ha, hlt, HDecN_mono (fun _ ⟨idx2, hidx2, ha2, _, _, hrec⟩ =>
      ⟨idx2, hidx2, ha2, HResetReleaseFbip_to_HResetRelease k _ hrec⟩) 1 _ hdec⟩

/-- Tier-H value WP strengthening `.reset` and `.reuse` with `LcnfObj.Wf` and `HResetReleaseFbip`
while delegating all other `LcVal` variants directly to `HVal.wp`. -/
@[expose] def HVal.wpFbip (Δ : HEnv) (rt : BitVec 64) (ρ : HValEnv) (ty : LcTy)
    (v : LcVal) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match v with
  | .reset n x =>
    match ρ.getBV64? x with
    | some addr =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ n ≤ o.fields.length ∧
        if o.rc = 1#32 then HResetReleaseFbip addr n K n σ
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
          o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ ci.cidx ≤ 244 ∧ vs.length = o.fields.length ∧
          let o' : LcnfObj := { o with tag := if upd then ci.cidx else o.tag, fields := vs }
          K (Word.i64 addr) { σ with objs := σ.objs.set idx o' }
    | _, _ => False
  | _ => HVal.wp Δ rt ρ ty v K X σ

mutual
/-- Tier-H code WP carrying `LcnfObj.Wf` on `.reset`, `.reuse`, `.setTag`, and `.del` so that
`expandResetReuse` and lowering to `LExpr.wp` (`lcnf_free_obj` / tag byte stores) compose
directly across arbitrary module calls and primitives. -/
@[expose] def HWpFbip (Δ : HEnv) (rt : BitVec 64) (retTy : LcTy)
    (J : HJEnv) (ρ : HValEnv) (Q : HPost) (X : HXPost) : LcCode → HState → Prop
  | .let_ x ty v k, σ =>
    HVal.wpFbip Δ rt ρ ty v (fun r σ' => HWpFbip Δ rt retTy J (ρ.set x ty r) Q X k σ') X σ
  | .jp j ps body k, σ =>
    ∀ (Jj : List Word → HState → Prop),
      (∀ as σ', paramsMatch ps as →
        HWpFbip Δ rt retTy (J.set j Jj) (ρ.bindAll ps as) Q X body σ' → Jj as σ') →
      HWpFbip Δ rt retTy (J.set j Jj) ρ Q X k σ
  | .jmp j as, σ =>
    match ρ.evalArgsOwn as with
    | some ws => J j ws σ
    | none => False
  | .cases x alts, σ =>
    ∃ tag, σ.casesTag ρ x tag ∧
      HWpFbipCtorAlts Δ rt retTy J ρ Q X tag alts (HWpFbipDfltAlts Δ rt retTy J ρ Q X alts) σ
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
        HWpFbip Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with fields := o.fields.set i yv } }
    | _, _ => False
  | .uset x i y k, σ =>
    match ρ.getBV64? x, ρ.getBV64? y with
    | some addr, some yv =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ o.fields.length ≤ i ∧
        let bOff := 8 * (i - o.fields.length)
        bOff + 8 ≤ o.scalarData.length ∧
        let scal' := writeBytesAt o.scalarData bOff (writeNatLE yv.toNat 8)
        HWpFbip Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
    | _, _ => False
  | .sset x n off y ty k, σ =>
    match ρ.getBV64? x, (ρ.evalArgAt (.var y) ty).bind Word.toNat? with
    | some addr, some yNat =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ o.fields.length ≤ n ∧
        let bOff := 8 * (n - o.fields.length) + off
        let nbytes := ty.toTTy.bytes
        bOff + nbytes ≤ o.scalarData.length ∧
        let scal' := writeBytesAt o.scalarData bOff (writeNatLE yNat nbytes)
        HWpFbip Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
    | _, _ => False
  | .setTag x cidx k, σ =>
    match ρ.getBV64? x with
    | some addr =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ cidx ≤ 244 ∧
        HWpFbip Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx { o with tag := cidx } }
    | none => False
  | .inc x n chk k, σ =>
    match ρ.getTypedBV64? x with
    | some (ty, addr) =>
      if !ty.needsRc || n == 0 then HWpFbip Δ rt retTy J ρ Q X k σ
      else if (addr &&& 1#64) ≠ 0#64 then
        chk = true ∧ ty = .tobject ∧ HWpFbip Δ rt retTy J ρ Q X k σ
      else
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ (0 < o.rc.toInt → o.rc.toNat + n < 2 ^ 31 - 1) ∧
          let rc' := if 0 < o.rc.toInt then o.rc + BitVec.ofNat 32 n else o.rc
          HWpFbip Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx (o.withRc rc') }
    | none => False
  | .dec x n chk k, σ =>
    match ρ.getTypedBV64? x with
    | some (ty, addr) => HDecN addr ty chk n (HWpFbip Δ rt retTy J ρ Q X k) σ
    | none => False
  | .del x k, σ =>
    match ρ.getBV64? x with
    | some addr =>
      if (addr &&& 1#64) ≠ 0#64 then HWpFbip Δ rt retTy J ρ Q X k σ
      else
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          σ.objs[idx].addr = addr ∧ (σ.objs[idx]'hidx).Wf ∧
          ∀ st', st'.PreservesMeta σ.st → st'.rem = σ.st.rem → st'.workBuf = σ.st.workBuf →
            HWpFbip Δ rt retTy J ρ Q X k { σ with st := st', objs := σ.objs.eraseIdx idx }
    | none => False

@[expose] def HWpFbipCtorAlts (Δ : HEnv) (rt : BitVec 64) (retTy : LcTy)
    (J : HJEnv) (ρ : HValEnv) (Q : HPost) (X : HXPost) (tag : Nat) :
    List (LcPat × LcCode) → (HState → Prop) → HState → Prop
  | [], kDflt, σ => kDflt σ
  | (.ctor ci _, b) :: rest, kDflt, σ =>
    if ci = tag then HWpFbip Δ rt retTy J ρ Q X b σ
    else HWpFbipCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ
  | (.dflt, _) :: rest, kDflt, σ => HWpFbipCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ

@[expose] def HWpFbipDfltAlts (Δ : HEnv) (rt : BitVec 64) (retTy : LcTy)
    (J : HJEnv) (ρ : HValEnv) (Q : HPost) (X : HXPost) :
    List (LcPat × LcCode) → HState → Prop
  | [], _ => False
  | (.dflt, b) :: _, σ => HWpFbip Δ rt retTy J ρ Q X b σ
  | (.ctor _ _, _) :: rest, σ => HWpFbipDfltAlts Δ rt retTy J ρ Q X rest σ
end

section HWpFbipStepEqs
variable {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {J : HJEnv} {ρ : HValEnv}
variable {Q : HPost} {X : HXPost}

private theorem hResetReleaseFbip_eq_2 {addr : BitVec 64} {n : Nat} {K : HPost}
    {i : Nat} {σ : HState} :
    HResetReleaseFbip addr n K (i + 1) σ =
      (let fi := n - 1 - i
       ∃ (idx : Nat) (hidx : idx < σ.objs.length),
         let o := σ.objs[idx]'hidx
         o.addr = addr ∧ o.tag ≤ 244 ∧ fi < o.fields.length ∧
         HDecN (o.fields.getD fi 1#64) .tobject true 1
           (fun σ' =>
             ∃ (idx2 : Nat) (hidx2 : idx2 < σ'.objs.length),
               let o2 := σ'.objs[idx2]'hidx2
               let o2' : LcnfObj := { o2 with fields := o2.fields.set fi 1#64 }
               o2.addr = addr ∧ o2.tag ≤ 244 ∧ fi < o2.fields.length ∧
               HResetReleaseFbip addr n K i { σ' with objs := σ'.objs.set idx2 o2' }) σ) := rfl

private theorem hwpFbip_eq_1 {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.let_ x ty v k) σ =
      HVal.wpFbip Δ rt ρ ty v (fun r σ' => HWpFbip Δ rt retTy J (ρ.set x ty r) Q X k σ') X σ := rfl
private theorem hwpFbip_eq_2 {j : Nat} {ps : List LcParam} {body k : LcCode} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.jp j ps body k) σ =
      ∀ (Jj : List Word → HState → Prop),
        (∀ as σ', paramsMatch ps as →
          HWpFbip Δ rt retTy (J.set j Jj) (ρ.bindAll ps as) Q X body σ' → Jj as σ') →
        HWpFbip Δ rt retTy (J.set j Jj) ρ Q X k σ := rfl
private theorem hwpFbip_eq_3 {j : Nat} {as : List LcArg} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.jmp j as) σ =
      match ρ.evalArgsOwn as with | some ws => J j ws σ | none => False := rfl
private theorem hwpFbip_eq_4 {x : Nat} {alts : List (LcPat × LcCode)} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.cases x alts) σ =
      ∃ tag, σ.casesTag ρ x tag ∧
        HWpFbipCtorAlts Δ rt retTy J ρ Q X tag alts (HWpFbipDfltAlts Δ rt retTy J ρ Q X alts) σ :=
  rfl
private theorem hwpFbip_eq_5 {a : LcArg} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.ret a) σ =
      match ρ.evalArgAt a retTy with | some w => Q w σ | none => False := rfl
private theorem hwpFbip_eq_6 {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X .unreach σ = X (BitVec.ofNat 64 panicUnreachable) σ := rfl
private theorem hwpFbip_eq_7 {x i : Nat} {y : LcArg} {k : LcCode} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.oset x i y k) σ =
      match ρ.getBV64? x, (ρ.evalArgAt y .tobject).bind Word.toBV64? with
      | some addr, some yv =>
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.tag ≤ 244 ∧ i < o.fields.length ∧
          HWpFbip Δ rt retTy J ρ Q X k
            { σ with objs := σ.objs.set idx { o with fields := o.fields.set i yv } }
      | _, _ => False := rfl
private theorem hwpFbip_eq_8 {x i y : Nat} {k : LcCode} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.uset x i y k) σ =
      match ρ.getBV64? x, ρ.getBV64? y with
      | some addr, some yv =>
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ o.fields.length ≤ i ∧
          let bOff := 8 * (i - o.fields.length)
          bOff + 8 ≤ o.scalarData.length ∧
          let scal' := writeBytesAt o.scalarData bOff (writeNatLE yv.toNat 8)
          HWpFbip Δ rt retTy J ρ Q X k
            { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
      | _, _ => False := rfl
private theorem hwpFbip_eq_9 {x n off y : Nat} {ty : LcTy} {k : LcCode} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.sset x n off y ty k) σ =
      match ρ.getBV64? x, (ρ.evalArgAt (.var y) ty).bind Word.toNat? with
      | some addr, some yNat =>
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ o.fields.length ≤ n ∧
          let bOff := 8 * (n - o.fields.length) + off
          let nbytes := ty.toTTy.bytes
          bOff + nbytes ≤ o.scalarData.length ∧
          let scal' := writeBytesAt o.scalarData bOff (writeNatLE yNat nbytes)
          HWpFbip Δ rt retTy J ρ Q X k
            { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
      | _, _ => False := rfl
private theorem hwpFbip_eq_10 {x cidx : Nat} {k : LcCode} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.setTag x cidx k) σ =
      match ρ.getBV64? x with
      | some addr =>
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ cidx ≤ 244 ∧
          HWpFbip Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx { o with tag := cidx } }
      | none => False := rfl
private theorem hwpFbip_eq_11 {x n : Nat} {chk : Bool} {k : LcCode} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.inc x n chk k) σ =
      match ρ.getTypedBV64? x with
      | some (ty, addr) =>
        if !ty.needsRc || n == 0 then HWpFbip Δ rt retTy J ρ Q X k σ
        else if (addr &&& 1#64) ≠ 0#64 then
          chk = true ∧ ty = .tobject ∧ HWpFbip Δ rt retTy J ρ Q X k σ
        else
          ∃ (idx : Nat) (hidx : idx < σ.objs.length),
            let o := σ.objs[idx]'hidx
            o.addr = addr ∧ o.Wf ∧ (0 < o.rc.toInt → o.rc.toNat + n < 2 ^ 31 - 1) ∧
            let rc' := if 0 < o.rc.toInt then o.rc + BitVec.ofNat 32 n else o.rc
            HWpFbip Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx (o.withRc rc') }
      | none => False := rfl
private theorem hwpFbip_eq_12 {x n : Nat} {chk : Bool} {k : LcCode} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.dec x n chk k) σ =
      match ρ.getTypedBV64? x with
      | some (ty, addr) => HDecN addr ty chk n (HWpFbip Δ rt retTy J ρ Q X k) σ
      | none => False := rfl
private theorem hwpFbip_eq_13 {x : Nat} {k : LcCode} {σ : HState} :
    HWpFbip Δ rt retTy J ρ Q X (.del x k) σ =
      match ρ.getBV64? x with
      | some addr =>
        if (addr &&& 1#64) ≠ 0#64 then HWpFbip Δ rt retTy J ρ Q X k σ
        else
          ∃ (idx : Nat) (hidx : idx < σ.objs.length),
            σ.objs[idx].addr = addr ∧ (σ.objs[idx]'hidx).Wf ∧
            ∀ st', st'.PreservesMeta σ.st → st'.rem = σ.st.rem → st'.workBuf = σ.st.workBuf →
              HWpFbip Δ rt retTy J ρ Q X k { σ with st := st', objs := σ.objs.eraseIdx idx }
      | none => False := rfl
private theorem hwpFbipCtorAlts_eq_1 {tag : Nat} {kDflt : HState → Prop} {σ : HState} :
    HWpFbipCtorAlts Δ rt retTy J ρ Q X tag [] kDflt σ = kDflt σ := rfl
private theorem hwpFbipCtorAlts_eq_2 {tag ci : Nat} {nm : String} {b : LcCode}
    {rest : List (LcPat × LcCode)} {kDflt : HState → Prop} {σ : HState} :
    HWpFbipCtorAlts Δ rt retTy J ρ Q X tag ((.ctor ci nm, b) :: rest) kDflt σ =
      if ci = tag then HWpFbip Δ rt retTy J ρ Q X b σ
      else HWpFbipCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ := rfl
private theorem hwpFbipCtorAlts_eq_3 {tag : Nat} {b : LcCode}
    {rest : List (LcPat × LcCode)} {kDflt : HState → Prop} {σ : HState} :
    HWpFbipCtorAlts Δ rt retTy J ρ Q X tag ((.dflt, b) :: rest) kDflt σ =
      HWpFbipCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ := rfl
private theorem hwpFbipDfltAlts_eq_1 {σ : HState} :
    HWpFbipDfltAlts Δ rt retTy J ρ Q X [] σ = False := rfl
private theorem hwpFbipDfltAlts_eq_2 {b : LcCode} {rest : List (LcPat × LcCode)} {σ : HState} :
    HWpFbipDfltAlts Δ rt retTy J ρ Q X ((.dflt, b) :: rest) σ = HWpFbip Δ rt retTy J ρ Q X b σ :=
  rfl
private theorem hwpFbipDfltAlts_eq_3 {ci : Nat} {nm : String} {b : LcCode}
    {rest : List (LcPat × LcCode)} {σ : HState} :
    HWpFbipDfltAlts Δ rt retTy J ρ Q X ((.ctor ci nm, b) :: rest) σ =
      HWpFbipDfltAlts Δ rt retTy J ρ Q X rest σ := rfl
end HWpFbipStepEqs

theorem HVal.wpFbip_conseq {Δ₁ Δ₂ : HEnv} {rt : BitVec 64} {ρ : HValEnv} {ty : LcTy}
    {v : LcVal} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hΔ : HEnv.le Δ₁ Δ₂) (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ)
    {σ : HState} (h : HVal.wpFbip Δ₁ rt ρ ty v K₁ X₁ σ) :
    HVal.wpFbip Δ₂ rt ρ ty v K₂ X₂ σ := by
  cases v with
  | reset n x =>
    dsimp only [HVal.wpFbip] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx] at h ⊢
      rcases h with ⟨idx, hidx, ha, hwf, ht, hle, hif⟩
      refine ⟨idx, hidx, ha, hwf, ht, hle, ?_⟩
      by_cases hrc : (σ.objs[idx]'hidx).rc = 1#32
      · rw [ite_eq_left hrc] at hif ⊢; exact HResetReleaseFbip_mono hK n σ hif
      · rw [ite_eq_right hrc] at hif ⊢; exact HDecN_mono (hK _) 1 σ hif
  | reuse x ci upd as =>
    dsimp only [HVal.wpFbip] at h ⊢
    cases hx : ρ.getBV64? x with
    | none => simp [hx] at h
    | some addr =>
      cases has : ρ.evalObjArgs as with
      | none => simp [hx, has] at h
      | some _ =>
        simp only [hx, has] at h ⊢
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢
          rcases h with ⟨h1, h2, h3, h4, h5, h6, hk⟩
          exact ⟨h1, h2, h3, h4, h5, h6, fun p st' scal a1 a2 a3 a4 a5 a6 a7 =>
            hK _ _ (hk p st' scal a1 a2 a3 a4 a5 a6 a7)⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, h1, hwf, h2, h3, h4, hk⟩
          exact ⟨idx, hidx, h1, hwf, h2, h3, h4, hK _ _ hk⟩
  | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
  | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
    dsimp only [HVal.wpFbip] at h ⊢
    exact HVal.wp_conseq hΔ hK hX h

theorem HVal.wpFbip_env_agree {Δ : HEnv} {rt : BitVec 64} {ρ₁ ρ₂ : HValEnv} {ty : LcTy}
    {v : LcVal} {K : HPost} {X : HXPost} {σ : HState}
    (hρ : ∀ x, valUsesVar x v = true → ρ₁ x = ρ₂ x)
    (h : HVal.wpFbip Δ rt ρ₁ ty v K X σ) : HVal.wpFbip Δ rt ρ₂ ty v K X σ := by
  cases v with
  | reset _ x =>
    have hx : ρ₁.getBV64? x = ρ₂.getBV64? x := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ x (by simp [valUsesVar])]
    dsimp only [HVal.wpFbip] at h ⊢; rwa [← hx]
  | reuse x _ _ as =>
    have hx : ρ₁.getBV64? x = ρ₂.getBV64? x := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ x (by simp [valUsesVar])]
    have has := HValEnv.evalObjArgs_agree (as := as)
      (fun y hy => hρ y (by simp [valUsesVar, hy]))
    dsimp only [HVal.wpFbip] at h ⊢; rwa [← hx, ← has]
  | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
  | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
    dsimp only [HVal.wpFbip] at h ⊢
    exact HVal.wp_env_agree hρ h

mutual
theorem HWpFbip_env_agree {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {Q : HPost} {X : HXPost} :
    ∀ (c : LcCode) {J₁ J₂ : HJEnv} {ρ₁ ρ₂ : HValEnv} {σ : HState},
      (∀ x, codeUsesVar x c = true → ρ₁ x = ρ₂ x) →
      (∀ j, codeUsesJp j c = true → ∀ ws σ', J₁ j ws σ' → J₂ j ws σ') →
      HWpFbip Δ rt retTy J₁ ρ₁ Q X c σ → HWpFbip Δ rt retTy J₂ ρ₂ Q X c σ
  | .let_ z ty v k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    rw [hwpFbip_eq_1] at h ⊢
    refine HVal.wpFbip_conseq (HEnv.le_refl Δ) (fun r σ' hk => ?_) (fun _ _ hx => hx)
      (HVal.wpFbip_env_agree (fun x hx => hρ x (by simp [codeUsesVar, hx])) h)
    refine HWpFbip_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) hk
    by_cases hxz : x = z
    · subst hxz; simp [HValEnv.set]
    · have hne : (z != x) = true := bne_iff_ne.mpr (Ne.symm hxz)
      simp only [HValEnv.set, hxz, ↓reduceIte]
      exact hρ x (by simp [codeUsesVar, hne, hx])
  | .jp j ps body k, J₁, J₂, ρ₁, ρ₂, _, hρ, hJ, h => by
    rw [hwpFbip_eq_2] at h ⊢
    intro Jj hcl
    have hJset : ∀ i, ((j != i) = true → codeUsesJp i (.jp j ps body k) = true) →
        ∀ ws σ', (J₁.set j Jj) i ws σ' → (J₂.set j Jj) i ws σ' := by
      intro i hi ws σ' h1
      by_cases hij : i = j
      · subst hij; simpa [HJEnv.set] using h1
      · simp only [HJEnv.set, hij, ↓reduceIte] at h1 ⊢
        exact hJ i (hi (bne_iff_ne.mpr (Ne.symm hij))) ws σ' h1
    refine HWpFbip_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun i hi => hJset i fun hne => by simp [codeUsesJp, hne, hi]) (h Jj ?_)
    intro as σ' hpm hb1
    refine hcl as σ' hpm (HWpFbip_env_agree body ?_
      (fun i hi => hJset i fun hne => by simp [codeUsesJp, hne, hi]) hb1)
    intro x hx
    cases hsh : paramsHasId x ps with
    | true => exact HValEnv.bindAll_agree hpm (Or.inl hsh)
    | false => exact HValEnv.bindAll_agree hpm (Or.inr (hρ x (by simp [codeUsesVar, hsh, hx])))
  | .jmp j as, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    rw [hwpFbip_eq_3] at h ⊢
    rw [← HValEnv.evalArgsOwn_agree (fun x hx => hρ x (by simpa [codeUsesVar] using hx))]
    cases hev : ρ₁.evalArgsOwn as <;> simp [hev] at h ⊢
    exact hJ j (by simp [codeUsesJp]) _ _ h
  | .cases y alts, _, _, ρ₁, ρ₂, σ, hρ, hJ, h => by
    rw [hwpFbip_eq_4] at h ⊢
    rcases h with ⟨tag, htag, halts⟩
    have htag2 : σ.casesTag ρ₂ y tag := by
      simpa only [HState.casesTag, ← hρ y (by simp [codeUsesVar])] using htag
    exact ⟨tag, htag2, HWpFbipCtorAlts_env_agree tag alts
      (fun _ hd => HWpFbipDfltAlts_env_agree alts
        (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hd)
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) halts⟩
  | .ret a, _, _, ρ₁, ρ₂, _, hρ, _, h => by
    rw [hwpFbip_eq_5] at h ⊢
    rw [← HValEnv.evalArgAt_agree retTy (fun x hx => hρ x (by simpa [codeUsesVar] using hx))]
    exact h
  | .unreach, _, _, _, _, _, _, _, h => by rw [hwpFbip_eq_6] at h ⊢; exact h
  | .oset y _ a k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    rw [hwpFbip_eq_7] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    rw [← hy, ← HValEnv.evalArgAt_agree .tobject (fun x hx => hρ x (by simp [codeUsesVar, hx]))]
    cases h1 : ρ₁.getBV64? y <;> cases h2 : (ρ₁.evalArgAt a .tobject).bind Word.toBV64? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, HWpFbip_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .uset y _ z k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    rw [hwpFbip_eq_8] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    have hz : ρ₁.getBV64? z = ρ₂.getBV64? z := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ z (by simp [codeUsesVar])]
    rw [← hy, ← hz]
    cases h1 : ρ₁.getBV64? y <;> cases h2 : ρ₁.getBV64? z <;> simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, cwf, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, cwf, c2, c3, c4, HWpFbip_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .sset y _ _ z ty k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    rw [hwpFbip_eq_9] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    have hz : ρ₁.evalArgAt (.var z) ty = ρ₂.evalArgAt (.var z) ty := by
      simp [HValEnv.evalArgAt, hρ z (by simp [codeUsesVar])]
    rw [← hy, ← hz]
    cases h1 : ρ₁.getBV64? y <;> cases h2 : (ρ₁.evalArgAt (.var z) ty).bind Word.toNat? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, cwf, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, cwf, c2, c3, c4, HWpFbip_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .setTag y _ k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    rw [hwpFbip_eq_10] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    rw [← hy]
    cases h1 : ρ₁.getBV64? y <;> simp [h1] at h ⊢
    rcases h with ⟨idx, hidx, c1, cwf, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, cwf, c2, c3, HWpFbip_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .inc y n _ k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    rw [hwpFbip_eq_11] at h ⊢
    have hy : ρ₁.getTypedBV64? y = ρ₂.getTypedBV64? y := by
      simp [HValEnv.getTypedBV64?, hρ y (by simp [codeUsesVar])]
    rw [← hy]
    cases h1 : ρ₁.getTypedBV64? y with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨ty, addr⟩
      simp only [h1] at h ⊢
      by_cases hsk : (!ty.needsRc || n == 0) = true
      · rw [ite_eq_left hsk] at h ⊢
        exact HWpFbip_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
          (fun j hj => hJ j hj) h
      · rw [ite_eq_right hsk] at h ⊢
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢
          exact ⟨h.1, h.2.1, HWpFbip_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
            (fun j hj => hJ j hj) h.2.2⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
          exact ⟨idx, hidx, c1, c2, c3, HWpFbip_env_agree k
            (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .dec y n _ k, _, _, ρ₁, ρ₂, σ, hρ, hJ, h => by
    rw [hwpFbip_eq_12] at h ⊢
    have hy : ρ₁.getTypedBV64? y = ρ₂.getTypedBV64? y := by
      simp [HValEnv.getTypedBV64?, hρ y (by simp [codeUsesVar])]
    rw [← hy]
    cases h1 : ρ₁.getTypedBV64? y <;> simp [h1] at h ⊢
    exact HDecN_mono (fun _ hk => HWpFbip_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk) n σ h
  | .del y k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    rw [hwpFbip_eq_13] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    rw [← hy]
    cases h1 : ρ₁.getBV64? y with
    | none => simp [h1] at h
    | some addr =>
      simp only [h1] at h ⊢
      by_cases hsc : (addr &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hsc] at h ⊢
        exact HWpFbip_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
          (fun j hj => hJ j hj) h
      · rw [ite_eq_right hsc] at h ⊢
        rcases h with ⟨idx, hidx, ha1, hwf, hk⟩
        exact ⟨idx, hidx, ha1, hwf, fun st' m1 m2 m3 => HWpFbip_env_agree k
          (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) (hk st' m1 m2 m3)⟩

theorem HWpFbipCtorAlts_env_agree {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {d₁ d₂ : HState → Prop}, (∀ σ, d₁ σ → d₂ σ) →
      ∀ {J₁ J₂ : HJEnv} {ρ₁ ρ₂ : HValEnv} {σ : HState},
      (∀ x, altsUseVar x alts = true → ρ₁ x = ρ₂ x) →
      (∀ j, altsUseJp j alts = true → ∀ ws σ', J₁ j ws σ' → J₂ j ws σ') →
      HWpFbipCtorAlts Δ rt retTy J₁ ρ₁ Q X tag alts d₁ σ →
      HWpFbipCtorAlts Δ rt retTy J₂ ρ₂ Q X tag alts d₂ σ
  | [], _, _, hd, _, _, _, _, σ, _, _, h => by rw [hwpFbipCtorAlts_eq_1] at h ⊢; exact hd σ h
  | (.ctor ci _, b) :: rest, _, _, hd, _, _, _, _, _, hρ, hJ, h => by
    rw [hwpFbipCtorAlts_eq_2] at h ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢
      exact HWpFbip_env_agree b (fun x hx => hρ x (by simp [altsUseVar, hx]))
        (fun j hj => hJ j (by simp [altsUseJp, hj])) h
    · rw [ite_eq_right hci] at h ⊢
      exact HWpFbipCtorAlts_env_agree tag rest hd
        (fun x hx => hρ x (by simp [altsUseVar, hx]))
        (fun j hj => hJ j (by simp [altsUseJp, hj])) h
  | (.dflt, _) :: rest, _, _, hd, _, _, _, _, _, hρ, hJ, h => by
    rw [hwpFbipCtorAlts_eq_3] at h ⊢
    exact HWpFbipCtorAlts_env_agree tag rest hd
      (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h

theorem HWpFbipDfltAlts_env_agree {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} :
    ∀ (alts : List (LcPat × LcCode)) {J₁ J₂ : HJEnv} {ρ₁ ρ₂ : HValEnv} {σ : HState},
      (∀ x, altsUseVar x alts = true → ρ₁ x = ρ₂ x) →
      (∀ j, altsUseJp j alts = true → ∀ ws σ', J₁ j ws σ' → J₂ j ws σ') →
      HWpFbipDfltAlts Δ rt retTy J₁ ρ₁ Q X alts σ →
      HWpFbipDfltAlts Δ rt retTy J₂ ρ₂ Q X alts σ
  | [], _, _, _, _, _, _, _, h => by rw [hwpFbipDfltAlts_eq_1] at h; exact False.elim h
  | (.dflt, b) :: _, _, _, _, _, _, hρ, hJ, h => by
    rw [hwpFbipDfltAlts_eq_2] at h ⊢
    exact HWpFbip_env_agree b (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h
  | (.ctor _ _, _) :: rest, _, _, _, _, _, hρ, hJ, h => by
    rw [hwpFbipDfltAlts_eq_3] at h ⊢
    exact HWpFbipDfltAlts_env_agree rest
      (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h
end

theorem HWpFbip_jp_rule {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {J : HJEnv} {ρ : HValEnv}
    {Q : HPost} {X : HXPost} {j : Nat} {ps : List LcParam} {body k : LcCode} {σ : HState}
    (P : List Word → HState → Prop)
    (hpm : ∀ as σ', P as σ' → paramsMatch ps as)
    (hbody : ∀ (Jj : List Word → HState → Prop) as σ', P as σ' →
      HWpFbip Δ rt retTy (J.set j Jj) (ρ.bindAll ps as) Q X body σ')
    (hk : ∀ (Jj : List Word → HState → Prop),
      (∀ as σ', P as σ' → Jj as σ') →
      HWpFbip Δ rt retTy (J.set j Jj) ρ Q X k σ) :
    HWpFbip Δ rt retTy J ρ Q X (.jp j ps body k) σ := by
  rw [hwpFbip_eq_2]
  intro Jj hcl
  exact hk Jj fun as σ' hp => hcl as σ' (hpm as σ' hp) (hbody Jj as σ' hp)

mutual
/-- `HWpFbip` always implies standard Tier-H `HWp`. -/
theorem HWpFbip_to_HWp {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} :
    ∀ (c : LcCode) {J : HJEnv} {ρ : HValEnv} {σ : HState},
      HWpFbip Δ rt retTy J ρ Q X c σ → HWp Δ rt retTy J ρ Q X c σ
  | .let_ z ty v k, J, ρ, σ, h => by
    rw [hwpFbip_eq_1] at h; rw [hwp_eq_1]
    cases v with
    | reset n x =>
      dsimp only [HVal.wpFbip, HVal.wp] at h ⊢
      cases hx : ρ.getBV64? x with
      | none => simp [hx] at h
      | some addr =>
        simp only [hx] at h ⊢
        rcases h with ⟨idx, hidx, ha, _, ht, hle, hif⟩
        refine ⟨idx, hidx, ha, ht, hle, ?_⟩
        by_cases hrc : (σ.objs[idx]'hidx).rc = 1#32
        · rw [ite_eq_left hrc] at hif ⊢
          exact HResetReleaseFbip_to_HResetRelease n σ
            (HResetReleaseFbip_mono (fun _ _ hk => HWpFbip_to_HWp k hk) n σ hif)
        · rw [ite_eq_right hrc] at hif ⊢
          exact HDecN_mono (fun _ hk => HWpFbip_to_HWp k hk) 1 σ hif
    | reuse x ci upd as =>
      dsimp only [HVal.wpFbip, HVal.wp] at h ⊢
      cases hx : ρ.getBV64? x <;> cases has : ρ.evalObjArgs as
      · simp [hx, has] at h
      · simp [hx, has] at h
      · simp [hx, has] at h
      · simp only [hx, has] at h ⊢
        rename_i addr vs
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢
          rcases h with ⟨h1, h2, h3, h4, h5, h6, hk⟩
          exact ⟨h1, h2, h3, h4, h5, h6, fun p st' scal a1 a2 a3 a4 a5 a6 a7 =>
            HWpFbip_to_HWp k (hk p st' scal a1 a2 a3 a4 a5 a6 a7)⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, h1, _, h2, h3, h4, hk⟩
          exact ⟨idx, hidx, h1, h2, h3, h4, HWpFbip_to_HWp k hk⟩
    | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
    | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
      dsimp only [HVal.wpFbip] at h
      exact HVal.wp_conseq (HEnv.le_refl Δ) (fun _ _ hk => HWpFbip_to_HWp k hk)
        (fun _ _ hx => hx) h
  | .jp j ps body k, _, _, _, h => by
    rw [hwpFbip_eq_2] at h; rw [hwp_eq_2]
    intro Jj hcl
    exact HWpFbip_to_HWp k (h Jj fun as σ' hpm hb => hcl as σ' hpm (HWpFbip_to_HWp body hb))
  | .jmp _ _, _, _, _, h => by rw [hwpFbip_eq_3] at h; rw [hwp_eq_3]; exact h
  | .cases y alts, _, _, _, ⟨tag, htag, halts⟩ => by
    rw [hwp_eq_4]
    exact ⟨tag, htag, HWpFbipCtorAlts_to_HWp tag alts
      (fun _ hd => HWpFbipDfltAlts_to_HWp alts hd) halts⟩
  | .ret _, _, _, _, h => by rw [hwpFbip_eq_5] at h; rw [hwp_eq_5]; exact h
  | .unreach, _, _, _, h => by rw [hwpFbip_eq_6] at h; rw [hwp_eq_6]; exact h
  | .oset y _ a k, _, ρ, _, h => by
    rw [hwpFbip_eq_7] at h; rw [hwp_eq_7]
    cases h1 : ρ.getBV64? y <;> cases h2 : (ρ.evalArgAt a .tobject).bind Word.toBV64? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, HWpFbip_to_HWp k hk⟩
  | .uset y _ z k, _, ρ, _, h => by
    rw [hwpFbip_eq_8] at h; rw [hwp_eq_8]
    cases h1 : ρ.getBV64? y <;> cases h2 : ρ.getBV64? z <;> simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, _, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, c4, HWpFbip_to_HWp k hk⟩
  | .sset y _ _ z ty k, _, ρ, _, h => by
    rw [hwpFbip_eq_9] at h; rw [hwp_eq_9]
    cases h1 : ρ.getBV64? y <;> cases h2 : (ρ.evalArgAt (.var z) ty).bind Word.toNat? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, _, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, c4, HWpFbip_to_HWp k hk⟩
  | .setTag y _ k, _, ρ, _, h => by
    rw [hwpFbip_eq_10] at h; rw [hwp_eq_10]
    cases h1 : ρ.getBV64? y <;> simp [h1] at h ⊢
    rcases h with ⟨idx, hidx, c1, _, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, HWpFbip_to_HWp k hk⟩
  | .inc y n _ k, _, ρ, _, h => by
    rw [hwpFbip_eq_11] at h; rw [hwp_eq_11]
    cases h1 : ρ.getTypedBV64? y with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨ty, addr⟩
      simp only [h1] at h ⊢
      by_cases hsk : (!ty.needsRc || n == 0) = true
      · rw [ite_eq_left hsk] at h ⊢; exact HWpFbip_to_HWp k h
      · rw [ite_eq_right hsk] at h ⊢
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢; exact ⟨h.1, h.2.1, HWpFbip_to_HWp k h.2.2⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
          exact ⟨idx, hidx, c1, c2, c3, HWpFbip_to_HWp k hk⟩
  | .dec y n _ k, _, ρ, σ, h => by
    rw [hwpFbip_eq_12] at h; rw [hwp_eq_12]
    cases h1 : ρ.getTypedBV64? y <;> simp [h1] at h ⊢
    exact HDecN_mono (fun _ hk => HWpFbip_to_HWp k hk) n σ h
  | .del y k, _, ρ, _, h => by
    rw [hwpFbip_eq_13] at h; rw [hwp_eq_13]
    cases h1 : ρ.getBV64? y with
    | none => simp [h1] at h
    | some addr =>
      simp only [h1] at h ⊢
      by_cases hsc : (addr &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hsc] at h ⊢; exact HWpFbip_to_HWp k h
      · rw [ite_eq_right hsc] at h ⊢
        rcases h with ⟨idx, hidx, ha1, _, hk⟩
        exact ⟨idx, hidx, ha1, fun st' m1 m2 m3 => HWpFbip_to_HWp k (hk st' m1 m2 m3)⟩

theorem HWpFbipCtorAlts_to_HWp {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {d₁ d₂ : HState → Prop}, (∀ σ, d₁ σ → d₂ σ) →
      ∀ {J : HJEnv} {ρ : HValEnv} {σ : HState},
      HWpFbipCtorAlts Δ rt retTy J ρ Q X tag alts d₁ σ →
      HWpCtorAlts Δ rt retTy J ρ Q X tag alts d₂ σ
  | [], _, _, hd, _, _, σ, h => by
    rw [hwpFbipCtorAlts_eq_1] at h; rw [hwpCtorAlts_eq_1]; exact hd σ h
  | (.ctor ci _, b) :: rest, _, _, hd, _, _, _, h => by
    rw [hwpFbipCtorAlts_eq_2] at h; rw [hwpCtorAlts_eq_2]
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢; exact HWpFbip_to_HWp b h
    · rw [ite_eq_right hci] at h ⊢; exact HWpFbipCtorAlts_to_HWp tag rest hd h
  | (.dflt, _) :: rest, _, _, hd, _, _, _, h => by
    rw [hwpFbipCtorAlts_eq_3] at h; rw [hwpCtorAlts_eq_3]
    exact HWpFbipCtorAlts_to_HWp tag rest hd h

theorem HWpFbipDfltAlts_to_HWp {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} :
    ∀ (alts : List (LcPat × LcCode)) {J : HJEnv} {ρ : HValEnv} {σ : HState},
      HWpFbipDfltAlts Δ rt retTy J ρ Q X alts σ →
      HWpDfltAlts Δ rt retTy J ρ Q X alts σ
  | [], _, _, _, h => by rw [hwpFbipDfltAlts_eq_1] at h; exact False.elim h
  | (.dflt, b) :: _, _, _, _, h => by
    rw [hwpFbipDfltAlts_eq_2] at h; rw [hwpDfltAlts_eq_2]; exact HWpFbip_to_HWp b h
  | (.ctor _ _, _) :: rest, _, _, _, h => by
    rw [hwpFbipDfltAlts_eq_3] at h; rw [hwpDfltAlts_eq_3]; exact HWpFbipDfltAlts_to_HWp rest h
end

mutual
/-- Whether `LcCode` contains `.uset`, `.sset`, `.setTag`, or `.del`
(where `HWpFbip` carries `o.Wf`). -/
@[expose] def codeHasTagOrDel : LcCode → Bool
  | .let_ _ _ _ k | .oset _ _ _ k | .inc _ _ _ k | .dec _ _ _ k => codeHasTagOrDel k
  | .jp _ _ b k => codeHasTagOrDel b || codeHasTagOrDel k
  | .cases _ alts => altsHasTagOrDel alts
  | .uset _ _ _ _ | .sset _ _ _ _ _ _ | .setTag _ _ _ | .del _ _ => true
  | .jmp _ _ | .ret _ | .unreach => false

@[expose] def altsHasTagOrDel : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasTagOrDel b || altsHasTagOrDel rest
end

mutual
/-- On `.reset`/`.reuse`/`.setTag`/`.del`-free code (including `isShared` + `oset`/`uset`/`sset`
FBIP programs), standard `HWp` lifts directly to `HWpFbip` across arbitrary calls & primitives. -/
theorem HWp_to_HWpFbip_of_noTagDel {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} :
    ∀ (c : LcCode) {J : HJEnv} {ρ : HValEnv} {σ : HState},
      codeHasResetReuse c = false → codeHasTagOrDel c = false →
      HWp Δ rt retTy J ρ Q X c σ → HWpFbip Δ rt retTy J ρ Q X c σ
  | .let_ _ ty v k, _, ρ, σ, hrr, htd, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at hrr
    simp only [codeHasTagOrDel] at htd
    rw [hwp_eq_1] at h; rw [hwpFbip_eq_1]
    have hvEq : ∀ (K : HPost), HVal.wpFbip Δ rt ρ ty v K X σ = HVal.wp Δ rt ρ ty v K X σ := by
      intro K
      cases v with
      | reset _ _ | reuse _ _ _ _ => simp [valHasResetReuse] at hrr
      | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
      | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ => rfl
    rw [hvEq]
    exact HVal.wp_conseq (HEnv.le_refl Δ)
      (fun _ _ hk => HWp_to_HWpFbip_of_noTagDel k hrr.2 htd hk) (fun _ _ hx => hx) h
  | .jp _ _ body k, _, _, _, hrr, htd, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at hrr
    simp only [codeHasTagOrDel, Bool.or_eq_false_iff] at htd
    rw [hwp_eq_2] at h; rw [hwpFbip_eq_2]
    intro Jj hcl
    exact HWp_to_HWpFbip_of_noTagDel k hrr.2 htd.2
      (h Jj fun as σ' hpm hb =>
        hcl as σ' hpm (HWp_to_HWpFbip_of_noTagDel body hrr.1 htd.1 hb))
  | .jmp _ _, _, _, _, _, _, h => by rw [hwp_eq_3] at h; rw [hwpFbip_eq_3]; exact h
  | .cases _ alts, _, _, _, hrr, htd, ⟨tag, htag, halts⟩ => by
    rw [hwpFbip_eq_4]
    exact ⟨tag, htag, HWpCtorAlts_to_HWpFbip_of_noTagDel tag alts hrr htd
      (fun _ hd => HWpDfltAlts_to_HWpFbip_of_noTagDel alts hrr htd hd) halts⟩
  | .ret _, _, _, _, _, _, h => by rw [hwp_eq_5] at h; rw [hwpFbip_eq_5]; exact h
  | .unreach, _, _, _, _, _, h => by rw [hwp_eq_6] at h; rw [hwpFbip_eq_6]; exact h
  | .oset y _ a k, _, ρ, _, hrr, htd, h => by
    rw [hwp_eq_7] at h; rw [hwpFbip_eq_7]
    cases h1 : ρ.getBV64? y <;> cases h2 : (ρ.evalArgAt a .tobject).bind Word.toBV64? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, HWp_to_HWpFbip_of_noTagDel k hrr htd hk⟩
  | .uset _ _ _ _, _, _, _, _, htd, _ => by simp [codeHasTagOrDel] at htd
  | .sset _ _ _ _ _ _, _, _, _, _, htd, _ => by simp [codeHasTagOrDel] at htd
  | .setTag _ _ _, _, _, _, _, htd, _ => by simp [codeHasTagOrDel] at htd
  | .inc y n _ k, _, ρ, _, hrr, htd, h => by
    rw [hwp_eq_11] at h; rw [hwpFbip_eq_11]
    cases h1 : ρ.getTypedBV64? y with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨ty, addr⟩
      simp only [h1] at h ⊢
      by_cases hsk : (!ty.needsRc || n == 0) = true
      · rw [ite_eq_left hsk] at h ⊢; exact HWp_to_HWpFbip_of_noTagDel k hrr htd h
      · rw [ite_eq_right hsk] at h ⊢
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢
          exact ⟨h.1, h.2.1, HWp_to_HWpFbip_of_noTagDel k hrr htd h.2.2⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
          exact ⟨idx, hidx, c1, c2, c3, HWp_to_HWpFbip_of_noTagDel k hrr htd hk⟩
  | .dec y n _ k, _, ρ, σ, hrr, htd, h => by
    rw [hwp_eq_12] at h; rw [hwpFbip_eq_12]
    cases h1 : ρ.getTypedBV64? y <;> simp [h1] at h ⊢
    exact HDecN_mono (fun _ hk => HWp_to_HWpFbip_of_noTagDel k hrr htd hk) n σ h
  | .del _ _, _, _, _, _, htd, _ => by simp [codeHasTagOrDel] at htd

theorem HWpCtorAlts_to_HWpFbip_of_noTagDel {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {d₁ d₂ : HState → Prop},
      altsHasResetReuse alts = false → altsHasTagOrDel alts = false →
      (∀ σ, d₁ σ → d₂ σ) →
      ∀ {J : HJEnv} {ρ : HValEnv} {σ : HState},
      HWpCtorAlts Δ rt retTy J ρ Q X tag alts d₁ σ →
      HWpFbipCtorAlts Δ rt retTy J ρ Q X tag alts d₂ σ
  | [], _, _, _, _, hd, _, _, σ, h => by
    rw [hwpCtorAlts_eq_1] at h; rw [hwpFbipCtorAlts_eq_1]; exact hd σ h
  | (.ctor ci _, b) :: rest, _, _, hrr, htd, hd, _, _, _, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at hrr
    simp only [altsHasTagOrDel, Bool.or_eq_false_iff] at htd
    rw [hwpCtorAlts_eq_2] at h; rw [hwpFbipCtorAlts_eq_2]
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢; exact HWp_to_HWpFbip_of_noTagDel b hrr.1 htd.1 h
    · rw [ite_eq_right hci] at h ⊢
      exact HWpCtorAlts_to_HWpFbip_of_noTagDel tag rest hrr.2 htd.2 hd h
  | (.dflt, _) :: rest, _, _, hrr, htd, hd, _, _, _, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at hrr
    simp only [altsHasTagOrDel, Bool.or_eq_false_iff] at htd
    rw [hwpCtorAlts_eq_3] at h; rw [hwpFbipCtorAlts_eq_3]
    exact HWpCtorAlts_to_HWpFbip_of_noTagDel tag rest hrr.2 htd.2 hd h

theorem HWpDfltAlts_to_HWpFbip_of_noTagDel {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} :
    ∀ (alts : List (LcPat × LcCode)) {J : HJEnv} {ρ : HValEnv} {σ : HState},
      altsHasResetReuse alts = false → altsHasTagOrDel alts = false →
      HWpDfltAlts Δ rt retTy J ρ Q X alts σ →
      HWpFbipDfltAlts Δ rt retTy J ρ Q X alts σ
  | [], _, _, _, _, _, h => by rw [hwpDfltAlts_eq_1] at h; exact False.elim h
  | (.dflt, b) :: _, _, _, _, hrr, htd, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at hrr
    simp only [altsHasTagOrDel, Bool.or_eq_false_iff] at htd
    rw [hwpDfltAlts_eq_2] at h; rw [hwpFbipDfltAlts_eq_2]
    exact HWp_to_HWpFbip_of_noTagDel b hrr.1 htd.1 h
  | (.ctor _ _, _) :: rest, _, _, _, hrr, htd, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at hrr
    simp only [altsHasTagOrDel, Bool.or_eq_false_iff] at htd
    rw [hwpDfltAlts_eq_3] at h; rw [hwpFbipDfltAlts_eq_3]
    exact HWpDfltAlts_to_HWpFbip_of_noTagDel rest hrr.2 htd.2 h
end

/-! ### Simulation Helpers for `releaseFieldsM`, `osetChain`, and `processResetContM` -/

private theorem releaseFieldsM_hwpFbip {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost}
    (orig n : Nat) (addr : BitVec 64) (hget : ρ.getBV64? orig = some addr) :
    ∀ (fi rem m : Nat) (k : LcCode) (σ : HState),
      fi + rem = n → orig < m → codeMaxId k < m →
      HResetReleaseFbip addr n (fun _ σ' => HWpFbip Δ rt retTy J ρ Q X k σ') rem σ →
      HWpFbip Δ rt retTy J ρ Q X ((releaseFieldsM orig fi rem k).run m).1 σ
  | _, 0, m, k, σ, _, _, _, hrel => by
    unfold releaseFieldsM; rw [passM_pure_run]; exact hrel
  | fi, r + 1, m, k, σ, hsum, horig, hkMax, hrel => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    dsimp only
    rw [hResetReleaseFbip_eq_2] at hrel
    have hfi : n - 1 - r = fi := by omega
    rw [hfi] at hrel
    rcases hrel with ⟨idx, hidx, ha, ht, hlt, hdec⟩
    rw [hwpFbip_eq_1]; dsimp only [HVal.wpFbip, HVal.wp]
    rw [hget]
    refine ⟨σ.objs[idx]'hidx, List.getElem_mem hidx, ha, ht, hlt, ?_⟩
    let fv := (σ.objs[idx]'hidx).fields[fi]'hlt
    have hgetD : (σ.objs[idx]'hidx).fields.getD fi 1#64 = fv := by
      simp [fv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hgetD] at hdec
    let ρ' := ρ.set m .tobject (Word.i64 fv)
    change HWpFbip Δ rt retTy J ρ' Q X _ σ
    rw [hwpFbip_eq_12]
    have htm : ρ'.getTypedBV64? m = some (.tobject, fv) := by
      simp [ρ', HValEnv.getTypedBV64?, HValEnv.set, Word.toBV64?, Word.i64]
    rw [htm]
    refine HDecN_mono (fun σ' ⟨idx2, hidx2, ha2, ht2, hlt2, hrec⟩ => ?_) 1 σ hdec
    rw [hwpFbip_eq_7]
    have horigNe : orig ≠ m := Nat.ne_of_lt horig
    have hget' : ρ'.getBV64? orig = some addr := by
      simp [ρ', HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set, horigNe]
      exact hget
    have her : (ρ'.evalArgAt .erased .tobject).bind Word.toBV64? = some 1#64 := rfl
    rw [hget', her]
    refine ⟨idx2, hidx2, ha2, ht2, hlt2, ?_⟩
    let o2' : LcnfObj :=
      { (σ'.objs[idx2]'hidx2) with fields := (σ'.objs[idx2]'hidx2).fields.set fi 1#64 }
    have ih := releaseFieldsM_hwpFbip orig n addr hget (fi + 1) r (m + 1) k
      { σ' with objs := σ'.objs.set idx2 o2' }
      (by omega) (Nat.lt_succ_of_lt horig) (Nat.lt_succ_of_lt hkMax) hrec
    have hnu := releaseFieldsM_not_uses_lt orig (fi + 1) r (m + 1) m k
      (Nat.lt_succ_self m) horigNe (codeUsesVar_false_of_gt k hkMax)
    exact HWpFbip_env_agree _ (fun x hx => by
      have hxm : x ≠ m := fun heq => by subst heq; rw [hnu] at hx; cases hx
      simp [ρ', HValEnv.set, hxm]) (fun _ _ _ _ hj => hj) ih

private theorem osetChain_hwpFbip {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost}
    (tok : Nat) (addr : BitVec 64) (hget : ρ.getBV64? tok = some addr) :
    ∀ (fi : Nat) (as : List LcArg) (vs : List (BitVec 64)) (k : LcCode)
      (σ : HState) (idx : Nat), idx < σ.objs.length → ∀ (cur : LcnfObj),
      ρ.evalObjArgs as = some vs →
      cur.addr = addr → cur.tag ≤ 244 → fi + vs.length = cur.fields.length →
      HWpFbip Δ rt retTy J ρ Q X k
        { σ with objs := σ.objs.set idx { cur with fields := writeFieldsAt fi vs cur.fields } } →
      HWpFbip Δ rt retTy J ρ Q X (osetChain tok fi as k)
        { σ with objs := σ.objs.set idx cur }
  | _, [], vs, _, _, _, _, cur, hev, _, _, _, hk => by
    simp only [HValEnv.evalObjArgs, Option.some.injEq] at hev
    subst hev
    exact hk
  | fi, a :: as, vs, k, σ, idx, hidx, cur, hev, ha, ht, hsum, hk => by
    dsimp only [HValEnv.evalObjArgs] at hev
    cases haEv : (ρ.evalArgAt a .tobject).bind Word.toBV64? with
    | none => simp [haEv] at hev
    | some v =>
      cases hasEv : ρ.evalObjArgs as with
      | none => simp [haEv, hasEv] at hev
      | some vrest =>
        simp only [haEv, hasEv, Option.some.injEq] at hev
        subst hev
        dsimp only [osetChain]
        rw [hwpFbip_eq_7, hget, haEv]
        have hidxSet : idx < (σ.objs.set idx cur).length := by rw [List.length_set]; exact hidx
        refine ⟨idx, hidxSet, ?_⟩
        rw [List.getElem_set_self]
        simp only [List.length_cons] at hsum
        refine ⟨ha, ht, by omega, ?_⟩
        rw [List.set_set]
        exact osetChain_hwpFbip tok addr hget (fi + 1) as vrest k σ idx hidx
          { cur with fields := cur.fields.set fi v } hasEv ha ht
          (by rw [List.length_set]; omega) (by simpa [writeFieldsAt] using hk)

private theorem pVal_not_any_of_maxParamIds_lt :
    ∀ {ps : List LcParam} {x : Nat}, maxParamIds ps < x → ps.any (·.id == x) = false
  | [], _, _ => rfl
  | p :: ps, _, h => by
    simp only [maxParamIds, Nat.max_lt] at h
    simp [beq_false_of_ne (Nat.ne_of_lt h.1), pVal_not_any_of_maxParamIds_lt h.2]

private theorem hValEnv_bindAll_not_mem :
    ∀ (ps : List LcParam) (ws : List Word) (ρ : HValEnv) {x : Nat},
      ps.any (·.id == x) = false → (ρ.bindAll ps ws) x = ρ x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, w :: ws, ρ, x, hno => by
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [HValEnv.bindAll]
    rw [hValEnv_bindAll_not_mem ps ws (ρ.set p.id p.ty w) hno.2]
    simp [HValEnv.set, Ne.symm hno.1]

mutual
private theorem processResetContM_hwpFbip {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} (tok orig shParam : Nat) :
    ∀ (c : LcCode) (n : Nat) {J : HJEnv} {ρ₁ ρ₂ : HValEnv} {σ : HState} {tokAddr : BitVec 64},
      ResetContWf c = true → NoTokenDec1 tok c = true →
      tok < shParam → orig < shParam → codeMaxId c < shParam → shParam < n →
      ρ₁.getBV64? tok = some tokAddr →
      (∀ x, x < shParam → ρ₂ x = ρ₁ x) →
      ρ₂ shParam = some (.uint8, Word.i8 (if (tokAddr &&& 1#64) ≠ 0#64 then 1#8 else 0#8)) →
      HWpFbip Δ rt retTy J ρ₁ Q X c σ →
      HWpFbip Δ rt retTy J ρ₂ Q X ((processResetContM tok orig shParam c).run n).1 σ
  | .dec y m chk k, n, _, ρ₁, ρ₂, σ, _, hwf, hnd, htok, horig, hmax, hsh, hget, hagr,
      hshVal, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [NoTokenDec1, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    rw [processResetContM_eq_1, passM_bind_run, hnd.1]
    simp only [Bool.false_eq_true, ↓reduceIte, passM_pure_run]
    rw [hwpFbip_eq_12] at h ⊢
    have hyEq : ρ₂.getTypedBV64? y = ρ₁.getTypedBV64? y := by
      simp [HValEnv.getTypedBV64?, hagr y hmax.1]
    rw [hyEq]
    cases h1 : ρ₁.getTypedBV64? y <;> simp [h1] at h ⊢
    exact HDecN_mono (fun _ hk => processResetContM_hwpFbip tok orig shParam k n
      hwf hnd.2 htok horig hmax.2 hsh hget hagr hshVal hk) m σ h
  | .let_ z ty v k, n, J, ρ₁, ρ₂, σ, tokAddr, hwf, hnd, htok, horig, hmax, hsh, hget, hagr,
      hshVal, h => by
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hmax
      simp only [ResetContWf, Bool.and_eq_true] at hwf
      simp only [NoTokenDec1, Bool.and_eq_true, bne_iff_ne] at hnd
      have hzty64 : ty.width = 64 := beq_iff_eq.mp hwf.1.2
      have hzNeSh : z ≠ shParam := Nat.ne_of_lt hmax.1
      have hargsEq : ρ₂.evalObjArgs args = ρ₁.evalObjArgs args :=
        HValEnv.evalObjArgs_agree fun x hx => by
          refine hagr x (Classical.byContradiction fun hge => ?_)
          have hgt : maxArgIds args < x := Nat.lt_of_lt_of_le hmax.2.1.2 (Nat.not_lt.mp hge)
          rw [argsUseVar_false_of_gt hgt] at hx; cases hx
      rw [processResetContM_eq_2, passM_bind_run]
      have hmaxRk := processResetContM_maxId tok orig shParam k n
        (Nat.lt_trans htok hsh) (Nat.lt_trans horig hsh) hsh
        (Nat.lt_trans hmax.2.2 hsh)
      rcases hrk : (processResetContM tok orig shParam k).run n with ⟨k', n'⟩
      rw [hrk] at hmaxRk
      dsimp only at hmaxRk ⊢
      have hsetGet : ∀ r, (ρ₁.set z ty r).getBV64? tok = some tokAddr := fun r => by
        simp [HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set, Ne.symm hnd.1]
        exact hget
      have hsetAgr : ∀ r x, x < shParam → (ρ₂.set z ty r) x = (ρ₁.set z ty r) x := by
        intro r x hx
        by_cases hxz : x = z
        · subst hxz; simp [HValEnv.set]
        · simp [HValEnv.set, hxz, hagr x hx]
      have hsetSh : ∀ r, (ρ₂.set z ty r) shParam =
          some (.uint8, Word.i8 (if (tokAddr &&& 1#64) ≠ 0#64 then 1#8 else 0#8)) := by
        intro r; simp [HValEnv.set, Ne.symm hzNeSh, hshVal]
      by_cases hyt : (y == tok) = true
      · have hyEqTok : y = tok := beq_iff_eq.mp hyt
        subst y
        simp only [beq_self_eq_true, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        rw [hwpFbip_eq_1] at h; dsimp only [HVal.wpFbip] at h
        rw [hget] at h
        cases has : ρ₁.evalObjArgs args with
        | none => simp [has] at h
        | some vs =>
          simp only [has] at h
          have has2 : ρ₂.evalObjArgs args = some vs := hargsEq.trans has
          have hjpFresh : codeUsesJp n' k' = false :=
            codeUsesJp_false_of_gt k' hmaxRk.2
          refine HWpFbip_jp_rule (ps := [{ id := z, ty := ty }])
            (fun ws σ' => ∃ p : BitVec 64, ws = [Word.i64 p] ∧
              HWpFbip Δ rt retTy J (ρ₁.set z ty (Word.i64 p)) Q X k σ')
            (fun ws _ ⟨p, hws, _⟩ => by
              subst hws; simp [paramsMatch, Word.i64, LcTy.toTTy, hzty64])
            (fun Jj ws σ' ⟨p, hws, hk1⟩ => by
              subst hws
              dsimp only [HValEnv.bindAll]
              have hk2 := processResetContM_hwpFbip tok orig shParam k n
                (J := J) (ρ₁ := ρ₁.set z ty (Word.i64 p)) (ρ₂ := ρ₂.set z ty (Word.i64 p))
                hwf.2 hnd.2 htok horig hmax.2.2 hsh (hsetGet (Word.i64 p))
                (hsetAgr (Word.i64 p)) (hsetSh (Word.i64 p)) hk1
              rw [hrk] at hk2
              exact HWpFbip_env_agree k' (fun _ _ => rfl)
                (fun j hj => by
                  have hjne : j ≠ n' := fun heq => by subst heq; rw [hjpFresh] at hj; cases hj
                  simp [HJEnv.set, hjne]) hk2)
            (fun Jj hJ => ?_)
          rw [hwpFbip_eq_4]
          by_cases hsc : (tokAddr &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hsc] at h
            rcases h with ⟨hvslen, hci244, hci256, hmin, hmaxB, hcan, hK⟩
            have hnotSc : ci.isScalar = false := ctor_not_isScalar_of_minBytes hmin
            refine ⟨1, ?_, ?_⟩
            · simp [HState.casesTag, Word.i8, hshVal, hsc, LcTy.isScalar, LcTy.width]
            · rw [hwpFbipCtorAlts_eq_2, ite_eq_right (by decide),
                hwpFbipCtorAlts_eq_2, ite_eq_left rfl]
              rw [hwpFbip_eq_1]; dsimp only [HVal.wpFbip, HVal.wp]
              rw [ite_eq_right (by simp [hnotSc]), has2]; dsimp only
              refine ⟨hvslen, hci244, hci256, hmin, hmaxB, hcan,
                fun p st' scal a1 a2 a3 a4 a5 a6 a7 => ?_⟩
              rw [hwpFbip_eq_3]
              have hevF : (ρ₂.set (n' + 1) ty (Word.i64 p)).evalArgsOwn [.var (n' + 1)] =
                  some [Word.i64 p] := by
                simp [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set]
              rw [hevF]; simp only [HJEnv.set, ↓reduceIte]
              exact hJ [Word.i64 p] _ ⟨p, rfl, hK p st' scal a1 a2 a3 a4 a5 a6 a7⟩
          · rw [ite_eq_right hsc] at h
            have hsc0 : (tokAddr &&& 1#64) = 0#64 := Classical.not_not.mp hsc
            rcases h with ⟨idx, hidx, haddr, hoWf, hotag, hci244, hvslen, hK⟩
            refine ⟨0, ?_, ?_⟩
            · simp [HState.casesTag, Word.i8, hshVal, hsc0, LcTy.isScalar, LcTy.width]
            · rw [hwpFbipCtorAlts_eq_2, ite_eq_left rfl]
              have hget2 : ρ₂.getBV64? tok = some tokAddr := by
                simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hagr tok htok]
                exact hget
              have hown2 : ρ₂.evalArgsOwn [.var tok] = some [Word.i64 tokAddr] := by
                have ho := (evalArgOwn_and_at_object_of_getBV64 hget2).1
                simp [HValEnv.evalArgsOwn, ho]
              let o := σ.objs[idx]'hidx
              let oTag : LcnfObj := { o with tag := if upd then ci.cidx else o.tag }
              let oUpd : LcnfObj := { oTag with fields := writeFieldsAt 0 vs oTag.fields }
              have hjmp : HWpFbip Δ rt retTy (J.set n' Jj) ρ₂ Q X (.jmp n' [.var tok])
                  { σ with objs := σ.objs.set idx oUpd } := by
                have hwf0 : writeFieldsAt 0 vs oTag.fields = vs := writeFieldsAt_zero_eq hvslen
                dsimp only [oUpd]
                rw [hwf0, hwpFbip_eq_3, hown2]
                simp only [HJEnv.set, ↓reduceIte]
                exact hJ [Word.i64 tokAddr] _ ⟨tokAddr, rfl, hK⟩
              have hsets := osetChain_hwpFbip tok tokAddr hget2 0 args vs
                (.jmp n' [.var tok]) σ idx hidx oTag has2 haddr
                (by dsimp only [oTag, o]; cases upd <;> simp [hci244, hotag])
                (by dsimp only [oTag, o]; simpa using hvslen) hjmp
              cases upd
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hself : σ.objs.set idx o = σ.objs := List.set_getElem_self (h := hidx)
                simpa [oTag, o, hself] using hsets
              · simp only [↓reduceIte]
                rw [hwpFbip_eq_10, hget2]
                exact ⟨idx, hidx, haddr, hoWf, hotag, hci244, hsets⟩
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
        rw [hwpFbip_eq_1] at h ⊢
        have hy2 : ρ₂.getBV64? y = ρ₁.getBV64? y := by
          simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hagr y hmax.2.1.1]
        dsimp only [HVal.wpFbip] at h ⊢
        rw [hy2, hargsEq]
        cases h1 : ρ₁.getBV64? y <;> cases h2 : ρ₁.evalObjArgs args
        · simp [h1, h2] at h
        · simp [h1, h2] at h
        · simp [h1, h2] at h
        · simp only [h1, h2] at h ⊢
          rename_i yAddr vs
          by_cases hsc : (yAddr &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hsc] at h ⊢
            rcases h with ⟨c1, c2, c3, c4, c5, c6, hk⟩
            refine ⟨c1, c2, c3, c4, c5, c6, fun p st' scal a1 a2 a3 a4 a5 a6 a7 => ?_⟩
            have ih := processResetContM_hwpFbip tok orig shParam k n hwf.2 hnd.2 htok horig
              hmax.2.2 hsh (hsetGet (Word.i64 p)) (hsetAgr (Word.i64 p)) (hsetSh (Word.i64 p))
              (hk p st' scal a1 a2 a3 a4 a5 a6 a7)
            rwa [hrk] at ih
          · rw [ite_eq_right hsc] at h ⊢
            rcases h with ⟨idx, hidx, c1, cwf, c2, c3, c4, hk⟩
            refine ⟨idx, hidx, c1, cwf, c2, c3, c4, ?_⟩
            have ih := processResetContM_hwpFbip tok orig shParam k n hwf.2 hnd.2 htok horig
              hmax.2.2 hsh (hsetGet (Word.i64 yAddr)) (hsetAgr (Word.i64 yAddr))
              (hsetSh (Word.i64 yAddr)) hk
            rwa [hrk] at ih
    · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      simp only [codeMaxId, Nat.max_lt] at hmax
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
      have hvAgr : ∀ x, valUsesVar x v = true → ρ₁ x = ρ₂ x := fun x hx => by
        refine (hagr x (Classical.byContradiction fun hge => ?_)).symm
        have hgt : valMaxId v < x := Nat.lt_of_lt_of_le hmax.2.1 (Nat.not_lt.mp hge)
        rw [valUsesVar_false_of_gt hgt] at hx; cases hx
      by_cases hzt : (z == tok) = true
      · have hzEq : z = tok := beq_iff_eq.mp hzt
        subst hzEq
        simp only [beq_self_eq_true, ↓reduceIte, passM_pure_run]
        rw [hwpFbip_eq_1] at h ⊢
        refine HVal.wpFbip_conseq (HEnv.le_refl Δ) (fun r σ' hk => ?_) (fun _ _ hx => hx)
          (HVal.wpFbip_env_agree hvAgr h)
        exact HWpFbip_env_agree k (fun x hx => by
          by_cases hxz : x = z
          · subst hxz; simp [HValEnv.set]
          · have hltX : x < shParam := Classical.byContradiction fun hge => by
              have hgt : codeMaxId k < x := Nat.lt_of_lt_of_le hmax.2.2 (Nat.not_lt.mp hge)
              rw [codeUsesVar_false_of_gt k hgt] at hx; cases hx
            simp [HValEnv.set, hxz, hagr x hltX])
          (fun _ _ _ _ hj => hj) hk
      · have hztF := Bool.eq_false_iff.mpr hzt
        have hzNeTok : z ≠ tok := beq_eq_false_iff_ne.mp hztF
        have hzNeSh : z ≠ shParam := Nat.ne_of_lt hmax.1
        have hwfK : ResetContWf k = true := by
          cases v <;> simp only [ResetContWf, Bool.and_eq_true] at hwf <;>
            first | exact hwf.2 | exact hwf
        have hndK : NoTokenDec1 tok k = true := by
          have hd : NoTokenDec1 tok (.let_ z ty v k) = ((z == tok) || NoTokenDec1 tok k) := by
            cases v <;> first | rfl | (exfalso; exact hnr _ _ _ _ rfl)
          rw [hd] at hnd; simpa [hztF] using hnd
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
        rw [hwpFbip_eq_1] at h ⊢
        refine HVal.wpFbip_conseq (HEnv.le_refl Δ) (fun r σ' hk => ?_) (fun _ _ hx => hx)
          (HVal.wpFbip_env_agree hvAgr h)
        refine processResetContM_hwpFbip tok orig shParam k n (tokAddr := tokAddr)
          hwfK hndK htok horig hmax.2.2 hsh ?_ ?_ ?_ hk
        · simp [HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set, Ne.symm hzNeTok]; exact hget
        · intro x hx
          by_cases hxz : x = z
          · subst hxz; simp [HValEnv.set]
          · simp [HValEnv.set, hxz, hagr x hx]
        · simp [HValEnv.set, Ne.symm hzNeSh, hshVal]
  | .jp j ps body k, n, J, ρ₁, ρ₂, _, tokAddr, hwf, hnd, htok, horig, hmax, hsh, hget, hagr,
      hshVal, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [ResetContWf, Bool.and_eq_true] at hwf
    simp only [NoTokenDec1, Bool.and_eq_true] at hnd
    rw [processResetContM_eq_4, passM_bind_run]
    have hrkLe :=
      (processResetContM_maxId tok orig shParam k n
        (Nat.lt_trans htok hsh) (Nat.lt_trans horig hsh) hsh (Nat.lt_trans hmax.2.2.2 hsh)).1
    rcases hrk : (processResetContM tok orig shParam k).run n with ⟨k', n'⟩
    rw [hrk] at hrkLe
    dsimp only at hrkLe ⊢
    have hpsNoSh : ps.any (·.id == shParam) = false := pVal_not_any_of_maxParamIds_lt hmax.2.1
    by_cases hpt : ps.any (·.id == tok) = true
    · simp only [hpt, ↓reduceIte, passM_pure_run]
      rw [hwpFbip_eq_2] at h ⊢
      intro Jj hcl
      have ihK := processResetContM_hwpFbip tok orig shParam k n
        (J := J.set j Jj) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (tokAddr := tokAddr)
        hwf.2 hnd.2 htok horig hmax.2.2.2 hsh hget hagr hshVal
        (h Jj fun as σ' hpm hb1 => hcl as σ' hpm (by
          exact HWpFbip_env_agree body (fun x hx => by
            have hltX : x < shParam := Classical.byContradiction fun hge => by
              have hgt : codeMaxId body < x := Nat.lt_of_lt_of_le hmax.2.2.1 (Nat.not_lt.mp hge)
              rw [codeUsesVar_false_of_gt body hgt] at hx; cases hx
            exact HValEnv.bindAll_agree hpm (Or.inr (hagr x hltX).symm))
            (fun _ _ _ _ hj => hj) hb1))
      rwa [hrk] at ihK
    · have hptF := Bool.eq_false_iff.mpr hpt
      have hndB : NoTokenDec1 tok body = true := by simpa [hptF] using hnd.1
      simp only [hptF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      rw [hwpFbip_eq_2] at h ⊢
      intro Jj hcl
      have ihK := processResetContM_hwpFbip tok orig shParam k n
        (J := J.set j Jj) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (tokAddr := tokAddr)
        hwf.2 hnd.2 htok horig hmax.2.2.2 hsh hget hagr hshVal
        (h Jj fun as σ' hpm hb1 => hcl as σ' hpm (by
          refine processResetContM_hwpFbip tok orig shParam body n'
            (J := J.set j Jj) (ρ₁ := ρ₁.bindAll ps as) (ρ₂ := ρ₂.bindAll ps as)
            (tokAddr := tokAddr)
            hwf.1 hndB htok horig hmax.2.2.1 (Nat.lt_of_lt_of_le hsh hrkLe) ?_ ?_ ?_ hb1
          · rw [HValEnv.getBV64?, HValEnv.evalArgOwn, hValEnv_bindAll_not_mem ps as ρ₁ hptF]
            exact hget
          · intro x hx
            exact HValEnv.bindAll_agree hpm (Or.inr (hagr x hx))
          · rw [hValEnv_bindAll_not_mem ps as ρ₂ hpsNoSh]; exact hshVal))
      rwa [hrk] at ihK
  | .cases discr alts, n, J, ρ₁, ρ₂, σ, _, hwf, hnd, htok, horig, hmax, hsh, hget, hagr,
      hshVal, ⟨tag, htag, halts⟩ => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_4]
    have htag2 : σ.casesTag ρ₂ discr tag := by
      simpa only [HState.casesTag, hagr discr hmax.1] using htag
    have ihA := processResetContAltsM_hwpFbip (Δ := Δ) (rt := rt) (retTy := retTy)
      (Q := Q) (X := X) tok orig shParam alts n (J := J)
      hwf hnd htok horig hmax.2 hsh hget hagr hshVal
    exact ⟨tag, htag2, ihA.1 tag (fun _ hd => ihA.2 hd) halts⟩
  | .oset y _ a k, n, _, ρ₁, ρ₂, _, _, hwf, hnd, htok, horig, hmax, hsh, hget, hagr, hshVal, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_7] at h ⊢
    have hy : ρ₂.getBV64? y = ρ₁.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hagr y hmax.1]
    have ha : ρ₂.evalArgAt a .tobject = ρ₁.evalArgAt a .tobject :=
      HValEnv.evalArgAt_agree .tobject fun x hx => by
        refine hagr x (Classical.byContradiction fun hge => ?_)
        rw [argUsesVar_false_of_gt (Nat.lt_of_lt_of_le hmax.2.1 (Nat.not_lt.mp hge))] at hx
        cases hx
    rw [hy, ha]
    cases h1 : ρ₁.getBV64? y <;> cases h2 : (ρ₁.evalArgAt a .tobject).bind Word.toBV64? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, processResetContM_hwpFbip tok orig shParam k n hwf hnd htok
      horig hmax.2.2 hsh hget hagr hshVal hk⟩
  | .uset y _ w k, n, _, ρ₁, ρ₂, _, _, hwf, hnd, htok, horig, hmax, hsh, hget, hagr, hshVal, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_8] at h ⊢
    have hy : ρ₂.getBV64? y = ρ₁.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hagr y hmax.1]
    have hw : ρ₂.getBV64? w = ρ₁.getBV64? w := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hagr w hmax.2.1]
    rw [hy, hw]
    cases h1 : ρ₁.getBV64? y <;> cases h2 : ρ₁.getBV64? w <;> simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, cwf, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, cwf, c2, c3, c4, processResetContM_hwpFbip tok orig shParam k n hwf hnd
      htok horig hmax.2.2 hsh hget hagr hshVal hk⟩
  | .sset y _ _ w ty k, n, _, ρ₁, ρ₂, _, _, hwf, hnd, htok, horig, hmax, hsh, hget, hagr,
      hshVal, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_9] at h ⊢
    have hy : ρ₂.getBV64? y = ρ₁.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hagr y hmax.1]
    have hw : ρ₂.evalArgAt (.var w) ty = ρ₁.evalArgAt (.var w) ty := by
      simp [HValEnv.evalArgAt, hagr w hmax.2.1]
    rw [hy, hw]
    cases h1 : ρ₁.getBV64? y <;> cases h2 : (ρ₁.evalArgAt (.var w) ty).bind Word.toNat? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, cwf, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, cwf, c2, c3, c4, processResetContM_hwpFbip tok orig shParam k n hwf hnd
      htok horig hmax.2.2 hsh hget hagr hshVal hk⟩
  | .setTag y _ k, n, _, ρ₁, ρ₂, _, _, hwf, hnd, htok, horig, hmax, hsh, hget, hagr, hshVal, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_10] at h ⊢
    have hy : ρ₂.getBV64? y = ρ₁.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hagr y hmax.1]
    rw [hy]
    cases h1 : ρ₁.getBV64? y <;> simp [h1] at h ⊢
    rcases h with ⟨idx, hidx, c1, cwf, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, cwf, c2, c3, processResetContM_hwpFbip tok orig shParam k n hwf hnd htok
      horig hmax.2 hsh hget hagr hshVal hk⟩
  | .inc y m _ k, n, _, ρ₁, ρ₂, _, _, hwf, hnd, htok, horig, hmax, hsh, hget, hagr, hshVal, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_11] at h ⊢
    have hy : ρ₂.getTypedBV64? y = ρ₁.getTypedBV64? y := by
      simp [HValEnv.getTypedBV64?, hagr y hmax.1]
    rw [hy]
    cases h1 : ρ₁.getTypedBV64? y with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨ty, addr⟩
      simp only [h1] at h ⊢
      by_cases hsk : (!ty.needsRc || m == 0) = true
      · rw [ite_eq_left hsk] at h ⊢
        exact processResetContM_hwpFbip tok orig shParam k n hwf hnd htok horig hmax.2 hsh hget
          hagr hshVal h
      · rw [ite_eq_right hsk] at h ⊢
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢
          exact ⟨h.1, h.2.1, processResetContM_hwpFbip tok orig shParam k n hwf hnd htok horig
            hmax.2 hsh hget hagr hshVal h.2.2⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
          exact ⟨idx, hidx, c1, c2, c3, processResetContM_hwpFbip tok orig shParam k n hwf hnd htok
            horig hmax.2 hsh hget hagr hshVal hk⟩
  | .del y k, n, _, ρ₁, ρ₂, _, _, hwf, hnd, htok, horig, hmax, hsh, hget, hagr, hshVal, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_13] at h ⊢
    have hy : ρ₂.getBV64? y = ρ₁.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hagr y hmax.1]
    rw [hy]
    cases h1 : ρ₁.getBV64? y with
    | none => simp [h1] at h
    | some addr =>
      simp only [h1] at h ⊢
      by_cases hsc : (addr &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hsc] at h ⊢
        exact processResetContM_hwpFbip tok orig shParam k n hwf hnd htok horig hmax.2 hsh hget
          hagr hshVal h
      · rw [ite_eq_right hsc] at h ⊢
        rcases h with ⟨idx, hidx, ha1, hwfO, hk⟩
        exact ⟨idx, hidx, ha1, hwfO, fun st' m1 m2 m3 =>
          processResetContM_hwpFbip tok orig shParam k n hwf hnd htok horig hmax.2 hsh hget
            hagr hshVal (hk st' m1 m2 m3)⟩
  | .jmp _ _, _, _, _, _, _, _, _, _, _, _, hmax, _, _, hagr, _, h
  | .ret _, _, _, _, _, _, _, _, _, _, _, hmax, _, _, hagr, _, h
  | .unreach, _, _, _, _, _, _, _, _, _, _, hmax, _, _, hagr, _, h => by
    dsimp only [processResetContM]; rw [passM_pure_run]
    exact HWpFbip_env_agree _ (fun x hx => by
      refine (hagr x (Classical.byContradiction fun hge => ?_)).symm
      rw [codeUsesVar_false_of_gt _ (Nat.lt_of_lt_of_le hmax (Nat.not_lt.mp hge))] at hx
      cases hx) (fun _ _ _ _ hj => hj) h

private theorem processResetContAltsM_hwpFbip {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} (tok orig shParam : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat) {J : HJEnv} {ρ₁ ρ₂ : HValEnv} {tokAddr : BitVec 64},
      altsResetContWf alts = true → altsNoTokenDec1 tok alts = true →
      tok < shParam → orig < shParam → altsMaxId alts < shParam → shParam < n →
      ρ₁.getBV64? tok = some tokAddr →
      (∀ x, x < shParam → ρ₂ x = ρ₁ x) →
      ρ₂ shParam = some (.uint8, Word.i8 (if (tokAddr &&& 1#64) ≠ 0#64 then 1#8 else 0#8)) →
      (∀ (tag : Nat) {d₁ d₂ : HState → Prop} {σ : HState}, (∀ σ', d₁ σ' → d₂ σ') →
        HWpFbipCtorAlts Δ rt retTy J ρ₁ Q X tag alts d₁ σ →
        HWpFbipCtorAlts Δ rt retTy J ρ₂ Q X tag
          ((processResetContAltsM tok orig shParam alts).run n).1 d₂ σ) ∧
      (∀ {σ : HState}, HWpFbipDfltAlts Δ rt retTy J ρ₁ Q X alts σ →
        HWpFbipDfltAlts Δ rt retTy J ρ₂ Q X
          ((processResetContAltsM tok orig shParam alts).run n).1 σ)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    rw [processResetContAltsM_eq_1, passM_pure_run]
    refine ⟨?_, fun {_} h => h⟩
    intro _ _ _ σ hd h
    rw [hwpFbipCtorAlts_eq_1] at h ⊢
    exact hd σ h
  | (pat, b) :: rest, n, J, ρ₁, ρ₂, _, hwf, hnd, htok, horig, hmax, hsh, hget, hagr, hshVal => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsResetContWf, Bool.and_eq_true] at hwf
    simp only [altsNoTokenDec1, Bool.and_eq_true] at hnd
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    have hrbLe :=
      (processResetContM_maxId tok orig shParam b n
        (Nat.lt_trans htok hsh) (Nat.lt_trans horig hsh) hsh (Nat.lt_trans hmax.1 hsh)).1
    have ihB : ∀ {σ}, HWpFbip Δ rt retTy J ρ₁ Q X b σ →
        HWpFbip Δ rt retTy J ρ₂ Q X ((processResetContM tok orig shParam b).run n).1 σ :=
      fun hb => processResetContM_hwpFbip tok orig shParam b n hwf.1 hnd.1 htok horig hmax.1 hsh
        hget hagr hshVal hb
    rcases hrb : (processResetContM tok orig shParam b).run n with ⟨b', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    have ihR := processResetContAltsM_hwpFbip (Δ := Δ) (rt := rt) (retTy := retTy)
      (Q := Q) (X := X) tok orig shParam rest nb (J := J) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      hwf.2 hnd.2 htok horig hmax.2 (Nat.lt_of_lt_of_le hsh hrbLe) hget hagr hshVal
    refine ⟨?_, fun {_} hdf => ?_⟩
    · intro tag _ _ _ hd hct
      cases pat with
      | ctor ci _ =>
        rw [hwpFbipCtorAlts_eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [hwpFbipCtorAlts_eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [hwpFbipDfltAlts_eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [hwpFbipDfltAlts_eq_3] at hdf ⊢; exact ihR.2 hdf
end

/-! ### Top-Level `expandResetReuse` Tier-H Soundness -/

mutual
private theorem expandResetReuseM_hwpFbip {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} :
    ∀ (c : LcCode) (seed : Nat) {J : HJEnv} {ρ : HValEnv} {σ : HState},
      codeMaxId c < seed → ResetContWf c = true →
      HWpFbip Δ rt retTy J ρ Q X c σ →
      HWpFbip Δ rt retTy J ρ Q X ((expandResetReuseM c).run seed).1 σ
  | .let_ tok ty v k, seed, J, ρ, σ, hmax, hwf, h => by
    by_cases hres : ∃ n orig, v = .reset n orig
    · rcases hres with ⟨n, orig, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hmax
      simp only [ResetContWf, Bool.and_eq_true] at hwf
      have hcond : (!ty.isScalar && ty.width == 64 && tok != orig) = true := by
        simp [hwf.1.1.1.1, hwf.1.1.1.2, hwf.1.1.2]
      have hty64 : ty.width = 64 := beq_iff_eq.mp hwf.1.1.1.2
      rw [expandResetReuseM_eq_1, passM_bind_run]
      have hmaxExp := expandResetReuseM_maxId k seed hmax.2.2
      have hwfExp := expandResetReuseM_preserves_wf k seed hmax.2.2 hwf.2
      have ihExp : ∀ {J' ρ' σ'}, HWpFbip Δ rt retTy J' ρ' Q X k σ' →
          HWpFbip Δ rt retTy J' ρ' Q X ((expandResetReuseM k).run seed).1 σ' :=
        fun hk1 => expandResetReuseM_hwpFbip k seed hmax.2.2 hwf.2 hk1
      rcases hrE : (expandResetReuseM k).run seed with ⟨kExp, nExp⟩
      rw [hrE] at hmaxExp hwfExp ihExp
      dsimp only at hmaxExp hwfExp ihExp
      simp only [hcond, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
      have hmaxProc := processResetContM_maxId tok orig (nExp + 1) kExp (nExp + 1 + 1 + 1 + 1)
        (by have := hmaxExp.1; omega) (by have := hmaxExp.1; omega)
        (by omega) (by have := hmaxExp.2; omega)
      have hprFresh := processResetContM_jp_fresh tok orig (nExp + 1) kExp (nExp + 1 + 1 + 1 + 1)
      rcases hrP : (processResetContM tok orig (nExp + 1) kExp).run (nExp + 1 + 1 + 1 + 1) with
        ⟨kProc, nProc⟩
      rw [hrP] at hmaxProc hprFresh
      dsimp only at hmaxProc hprFresh ⊢
      have hjpFresh : codeUsesJp nExp kProc = false :=
        hprFresh.2 (by omega) (codeUsesJp_false_of_gt kExp hmaxExp.2)
      rw [hwpFbip_eq_1] at h; dsimp only [HVal.wpFbip] at h
      cases hgetOrig : ρ.getBV64? orig with
      | none => simp [hgetOrig] at h
      | some addr =>
        simp only [hgetOrig] at h
        rcases h with ⟨idx, hidx, ha, hoWf, ht, hle, hif⟩
        have heven : (addr &&& 1#64) = 0#64 := bv64_and1_eq_zero_of_mod8 (ha ▸ hoWf.2.1)
        refine HWpFbip_jp_rule
          (ps := [{ id := tok, ty := ty }, { id := nExp + 1, ty := .uint8 }])
          (fun ws σ' => ∃ tokA : BitVec 64,
            ws = [Word.i64 tokA, Word.i8 (if (tokA &&& 1#64) ≠ 0#64 then 1#8 else 0#8)] ∧
            HWpFbip Δ rt retTy J (ρ.set tok ty (Word.i64 tokA)) Q X k σ')
          (fun ws _ ⟨tokA, hws, _⟩ => by
            subst hws; simp [paramsMatch, Word.i64, Word.i8, LcTy.toTTy, hty64]; rfl)
          (fun Jj ws σ' ⟨tokA, hws, hk1⟩ => by
            subst hws
            dsimp only [HValEnv.bindAll]
            have hkExp := ihExp hk1
            let ρ₁' := ρ.set tok ty (Word.i64 tokA)
            let ρ₂' := ρ₁'.set (nExp + 1) .uint8
              (Word.i8 (if (tokA &&& 1#64) ≠ 0#64 then 1#8 else 0#8))
            have hkProc := processResetContM_hwpFbip tok orig (nExp + 1) kExp
              (nExp + 1 + 1 + 1 + 1) (J := J) (ρ₁ := ρ₁') (ρ₂ := ρ₂') (tokAddr := tokA)
              hwfExp.1 (hwfExp.2 tok hmax.1 hwf.1.2)
              (by have := hmaxExp.1; omega) (by have := hmaxExp.1; omega)
              (by have := hmaxExp.2; omega) (by omega)
              (by simp [ρ₁', HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set,
                  Word.toBV64?, Word.i64])
              (fun x hx => by
                have hxNeSh : x ≠ nExp + 1 := Nat.ne_of_lt hx
                simp [ρ₂', HValEnv.set, hxNeSh])
              (by simp [ρ₂', HValEnv.set]) hkExp
            rw [hrP] at hkProc
            exact HWpFbip_env_agree kProc (fun _ _ => rfl)
              (fun j hj => by
                have hjne : j ≠ nExp := fun heq => by subst heq; rw [hjpFresh] at hj; cases hj
                simp [HJEnv.set, hjne]) hkProc)
          (fun Jj hJ => ?_)
        rw [hwpFbip_eq_1]; dsimp only [HVal.wpFbip, HVal.wp]
        rw [hgetOrig]
        refine ⟨σ.objs[idx]'hidx, List.getElem_mem hidx, ha, ?_⟩
        let shWord := Word.i8 (if (σ.objs[idx]'hidx).rc ≠ 1#32 then 1#8 else 0#8)
        let ρSh := ρ.set (nExp + 1 + 1) .uint8 shWord
        change HWpFbip Δ rt retTy (J.set nExp Jj) ρSh Q X _ σ
        have horigNeSh : orig ≠ nExp + 1 + 1 := by have := hmaxExp.1; omega
        have hgetOrigSh : ρSh.getBV64? orig = some addr := by
          simp [ρSh, HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set, horigNeSh]
          exact hgetOrig
        obtain ⟨hownOrig, hatOrig⟩ := evalArgOwn_and_at_object_of_getBV64 hgetOrigSh
        rw [hwpFbip_eq_4]
        by_cases hrc : (σ.objs[idx]'hidx).rc = 1#32
        · rw [ite_eq_left hrc] at hif
          refine ⟨0, ?_, ?_⟩
          · simp [HState.casesTag, Word.i8, ρSh, shWord, hrc, HValEnv.set, LcTy.isScalar,
              LcTy.width]
          · rw [hwpFbipCtorAlts_eq_2, ite_eq_left rfl]
            have hjmpMax : codeMaxId (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) < nProc := by
              have := hmaxExp.1; have := hmaxProc.1
              simp only [codeMaxId, maxArgIds, argMaxId, Nat.max_lt]; omega
            refine releaseFieldsM_hwpFbip orig n addr hgetOrigSh 0 n nProc
              (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) σ (Nat.zero_add n)
              (by have := hmaxExp.1; have := hmaxProc.1; omega) hjmpMax
              (HResetReleaseFbip_conseq_addr (fun σ' hk' => ?_) n σ hif)
            rw [hwpFbip_eq_3]
            have hevJ : ρSh.evalArgsOwn [.var orig, .var (nExp + 1 + 1)] =
                some [Word.i64 addr, Word.i8 0#8] := by
              have horigNe : orig ≠ nExp + 1 + 1 := horigNeSh
              rw [HValEnv.evalArgsOwn.eq_2, hownOrig, HValEnv.evalArgsOwn.eq_2,
                HValEnv.evalArgsOwn.eq_1]
              simp [ρSh, shWord, hrc, HValEnv.evalArgOwn, HValEnv.set]
            rw [hevJ]; simp only [HJEnv.set, ↓reduceIte]
            exact hJ [Word.i64 addr, Word.i8 0#8] σ' ⟨addr, by simp [heven], hk'⟩
        · rw [ite_eq_right hrc] at hif
          refine ⟨1, ?_, ?_⟩
          · simp [HState.casesTag, Word.i8, ρSh, shWord, hrc, HValEnv.set, LcTy.isScalar,
              LcTy.width]
          · rw [hwpFbipCtorAlts_eq_2, ite_eq_right (by decide),
              hwpFbipCtorAlts_eq_2, ite_eq_left rfl]
            rw [hwpFbip_eq_1]; dsimp only [HVal.wpFbip, HVal.wp]
            rw [hatOrig]
            let ρObj := ρSh.set (nExp + 1 + 1 + 1) .object (Word.i64 addr)
            change HWpFbip Δ rt retTy (J.set nExp Jj) ρObj Q X _ σ
            rw [hwpFbip_eq_12]
            have htObj : ρObj.getTypedBV64? (nExp + 1 + 1 + 1) = some (.object, addr) := by
              simp [ρObj, HValEnv.getTypedBV64?, HValEnv.set, Word.toBV64?, Word.i64]
            rw [htObj]
            refine HDecN_mono (fun σ' hk' => ?_) 1 σ hif
            rw [hwpFbip_eq_3]
            have hevJ : ρObj.evalArgsOwn [.erased, .var (nExp + 1 + 1)] =
                some [Word.i64 1#64, Word.i8 1#8] := by
              rw [HValEnv.evalArgsOwn.eq_2, HValEnv.evalArgsOwn.eq_2, HValEnv.evalArgsOwn.eq_1]
              simp [HValEnv.evalArgOwn, ρObj, ρSh, shWord, hrc, HValEnv.set]
            rw [hevJ]; simp only [HJEnv.set, ↓reduceIte]
            exact hJ [Word.i64 1#64, Word.i8 1#8] σ'
              ⟨1#64, by decide, hk'⟩
    · have hnr : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      simp only [codeMaxId, Nat.max_lt] at hmax
      rw [expandResetReuseM_eq_2 _ _ _ _ hnr, passM_bind_run, passM_pure_run]
      have hwfK : ResetContWf k = true := by
        cases v <;> simp only [ResetContWf, Bool.and_eq_true] at hwf <;>
          first | exact hwf.2 | exact hwf
      rw [hwpFbip_eq_1] at h ⊢
      exact HVal.wpFbip_conseq (HEnv.le_refl Δ)
        (fun _ _ hk => expandResetReuseM_hwpFbip k seed hmax.2.2 hwfK hk) (fun _ _ hx => hx) h
  | .jp j ps body k, seed, _, _, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [ResetContWf, Bool.and_eq_true] at hwf
    rw [expandResetReuseM_eq_3, passM_bind_run, passM_bind_run, passM_pure_run]
    have hrbLe := (expandResetReuseM_maxId body seed hmax.2.2.1).1
    have ihB : ∀ {J' ρ' σ'}, HWpFbip Δ rt retTy J' ρ' Q X body σ' →
        HWpFbip Δ rt retTy J' ρ' Q X ((expandResetReuseM body).run seed).1 σ' :=
      fun hb => expandResetReuseM_hwpFbip body seed hmax.2.2.1 hwf.1 hb
    rcases hrb : (expandResetReuseM body).run seed with ⟨body', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    rw [hwpFbip_eq_2] at h ⊢
    intro Jj hcl
    exact expandResetReuseM_hwpFbip k nb (Nat.lt_of_lt_of_le hmax.2.2.2 hrbLe) hwf.2
      (h Jj fun as σ' hpm hb => hcl as σ' hpm (ihB hb))
  | .cases _ alts, seed, J, ρ, _, hmax, hwf, ⟨tag, htag, halts⟩ => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_4, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_4]
    have ihA := expandAltsM_hwpFbip (Δ := Δ) (rt := rt) (retTy := retTy)
      (Q := Q) (X := X) alts seed (J := J) (ρ := ρ) hmax.2 hwf
    exact ⟨tag, htag, ihA.1 tag (fun _ hd => ihA.2 hd) halts⟩
  | .oset y _ a k, seed, _, ρ, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_5, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_7] at h ⊢
    cases h1 : ρ.getBV64? y <;> cases h2 : (ρ.evalArgAt a .tobject).bind Word.toBV64? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, expandResetReuseM_hwpFbip k seed hmax.2.2 hwf hk⟩
  | .uset y _ z k, seed, _, ρ, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_6, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_8] at h ⊢
    cases h1 : ρ.getBV64? y <;> cases h2 : ρ.getBV64? z <;> simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, cwf, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, cwf, c2, c3, c4, expandResetReuseM_hwpFbip k seed hmax.2.2 hwf hk⟩
  | .sset y _ _ z ty k, seed, _, ρ, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_7, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_9] at h ⊢
    cases h1 : ρ.getBV64? y <;> cases h2 : (ρ.evalArgAt (.var z) ty).bind Word.toNat? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, cwf, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, cwf, c2, c3, c4, expandResetReuseM_hwpFbip k seed hmax.2.2 hwf hk⟩
  | .setTag y _ k, seed, _, ρ, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_8, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_10] at h ⊢
    cases h1 : ρ.getBV64? y <;> simp [h1] at h ⊢
    rcases h with ⟨idx, hidx, c1, cwf, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, cwf, c2, c3, expandResetReuseM_hwpFbip k seed hmax.2 hwf hk⟩
  | .inc y m _ k, seed, _, ρ, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_9, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_11] at h ⊢
    cases h1 : ρ.getTypedBV64? y with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨ty, addr⟩
      simp only [h1] at h ⊢
      by_cases hsk : (!ty.needsRc || m == 0) = true
      · rw [ite_eq_left hsk] at h ⊢; exact expandResetReuseM_hwpFbip k seed hmax.2 hwf h
      · rw [ite_eq_right hsk] at h ⊢
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢
          exact ⟨h.1, h.2.1, expandResetReuseM_hwpFbip k seed hmax.2 hwf h.2.2⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
          exact ⟨idx, hidx, c1, c2, c3, expandResetReuseM_hwpFbip k seed hmax.2 hwf hk⟩
  | .dec y m _ k, seed, _, ρ, σ, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_10, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_12] at h ⊢
    cases h1 : ρ.getTypedBV64? y <;> simp [h1] at h ⊢
    exact HDecN_mono (fun _ hk => expandResetReuseM_hwpFbip k seed hmax.2 hwf hk) m σ h
  | .del y k, seed, _, ρ, _, hmax, hwf, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_11, passM_bind_run, passM_pure_run]
    rw [hwpFbip_eq_13] at h ⊢
    cases h1 : ρ.getBV64? y with
    | none => simp [h1] at h
    | some addr =>
      simp only [h1] at h ⊢
      by_cases hsc : (addr &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hsc] at h ⊢; exact expandResetReuseM_hwpFbip k seed hmax.2 hwf h
      · rw [ite_eq_right hsc] at h ⊢
        rcases h with ⟨idx, hidx, ha1, hwfO, hk⟩
        exact ⟨idx, hidx, ha1, hwfO, fun st' m1 m2 m3 =>
          expandResetReuseM_hwpFbip k seed hmax.2 hwf (hk st' m1 m2 m3)⟩
  | .jmp _ _, _, _, _, _, _, _, h | .ret _, _, _, _, _, _, _, h
  | .unreach, _, _, _, _, _, _, h => by
    dsimp only [expandResetReuseM]; rw [passM_pure_run]; exact h

private theorem expandAltsM_hwpFbip {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} :
    ∀ (alts : List (LcPat × LcCode)) (seed : Nat) {J : HJEnv} {ρ : HValEnv},
      altsMaxId alts < seed → altsResetContWf alts = true →
      (∀ (tag : Nat) {d₁ d₂ : HState → Prop} {σ : HState}, (∀ σ', d₁ σ' → d₂ σ') →
        HWpFbipCtorAlts Δ rt retTy J ρ Q X tag alts d₁ σ →
        HWpFbipCtorAlts Δ rt retTy J ρ Q X tag ((expandAltsM alts).run seed).1 d₂ σ) ∧
      (∀ {σ : HState}, HWpFbipDfltAlts Δ rt retTy J ρ Q X alts σ →
        HWpFbipDfltAlts Δ rt retTy J ρ Q X ((expandAltsM alts).run seed).1 σ)
  | [], _, _, _, _, _ => by
    rw [expandAltsM_eq_1, passM_pure_run]
    refine ⟨?_, fun {_} h => h⟩
    intro _ _ _ σ hd h
    rw [hwpFbipCtorAlts_eq_1] at h ⊢
    exact hd σ h
  | (pat, b) :: rest, seed, J, ρ, hmax, hwf => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsResetContWf, Bool.and_eq_true] at hwf
    rw [expandAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    have hrbLe := (expandResetReuseM_maxId b seed hmax.1).1
    have ihB : ∀ {σ}, HWpFbip Δ rt retTy J ρ Q X b σ →
        HWpFbip Δ rt retTy J ρ Q X ((expandResetReuseM b).run seed).1 σ :=
      fun hb => expandResetReuseM_hwpFbip b seed hmax.1 hwf.1 hb
    rcases hrb : (expandResetReuseM b).run seed with ⟨b', nb⟩
    rw [hrb] at hrbLe ihB
    dsimp only at hrbLe ihB ⊢
    have ihR := expandAltsM_hwpFbip (Δ := Δ) (rt := rt) (retTy := retTy)
      (Q := Q) (X := X) rest nb (J := J) (ρ := ρ)
      (Nat.lt_of_lt_of_le hmax.2 hrbLe) hwf.2
    refine ⟨?_, fun {_} hdf => ?_⟩
    · intro tag _ _ _ hd hct
      cases pat with
      | ctor ci _ =>
        rw [hwpFbipCtorAlts_eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [hwpFbipCtorAlts_eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [hwpFbipDfltAlts_eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [hwpFbipDfltAlts_eq_3] at hdf ⊢; exact ihR.2 hdf
end

/-- `expandResetReuseAt` preserves `HWpFbip` whenever `codeMaxId c < seed` and
`ResetContWf c = true`. -/
theorem expandResetReuseAt_hwpFbip_sound {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {c : LcCode} {seed : Nat} {σ : HState}
    (hseed : codeMaxId c < seed) (hwf : ResetContWf c = true)
    (h : HWpFbip Δ rt retTy J ρ Q X c σ) :
    HWpFbip Δ rt retTy J ρ Q X (expandResetReuseAt c seed).1 σ :=
  expandResetReuseM_hwpFbip c seed hseed hwf h

/-- **`expandResetReuse` Tier-H `HWpFbip` Soundness**: `expandResetReuse` preserves `HWpFbip`
across both exclusive in-place reuse (`rc = 1` -> `releaseFieldsM`, `setTag`, `osetChain`) and
shared fallback allocation (`rc > 1` -> `box` + `dec` + fresh `ctor`). -/
theorem expandResetReuse_hwpFbip_sound {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {c : LcCode} {σ : HState}
    (hwf : ResetContWf c = true) (h : HWpFbip Δ rt retTy J ρ Q X c σ) :
    HWpFbip Δ rt retTy J ρ Q X (expandResetReuse c) σ :=
  expandResetReuseAt_hwpFbip_sound (Nat.lt_succ_self _) hwf h

/-- `expandResetReuseAt` implies standard Tier-H `HWp`. -/
theorem expandResetReuseAt_hwp_sound {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {c : LcCode} {seed : Nat} {σ : HState}
    (hseed : codeMaxId c < seed) (hwf : ResetContWf c = true)
    (h : HWpFbip Δ rt retTy J ρ Q X c σ) :
    HWp Δ rt retTy J ρ Q X (expandResetReuseAt c seed).1 σ :=
  HWpFbip_to_HWp _ (expandResetReuseAt_hwpFbip_sound hseed hwf h)

/-- **`expandResetReuse` Tier-H `HWp` Soundness**: `expandResetReuse` implies standard Tier-H
heap/RC `HWp` (Perceus heap semantics). -/
theorem expandResetReuse_hwp_sound {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {c : LcCode} {σ : HState}
    (hwf : ResetContWf c = true) (h : HWpFbip Δ rt retTy J ρ Q X c σ) :
    HWp Δ rt retTy J ρ Q X (expandResetReuse c) σ :=
  HWpFbip_to_HWp _ (expandResetReuse_hwpFbip_sound hwf h)

/-- Module-level `HWpFbip` contract for `expandResetReuseMod` (matching `HModuleOk`). -/
@[expose] def HModuleOkFbip (Δ : HEnv) (m : LcModule) : Prop :=
  ∀ d ∈ m.decls, ∀ rt as σ Q X,
    HInv rt σ → paramsMatch d.params as → Δ d.name as σ Q X →
    HWpFbip Δ rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ

/-- Measure-indexed module-level `HWpFbip` contract for `expandResetReuseMod`
(matching `HModuleOkIdx`). -/
@[expose] def HModuleOkIdxFbip (Δ : Nat → HEnv) (m : LcModule) : Prop :=
  (∀ k, HEnv.le (Δ k) (Δ (k + 1))) ∧
  ∀ k, ∀ d ∈ m.decls, ∀ rt as σ Q X,
    HInv rt σ → paramsMatch d.params as → Δ k d.name as σ Q X →
    HWpFbip (match k with | 0 => HEnv.bot | k' + 1 => Δ k')
      rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ

/-- Module-level `HModuleOkFbip` preservation across `expandResetReuseMod`. -/
theorem expandResetReuse_hModuleOkFbip {Δ : HEnv} {m : LcModule}
    (hwf : ∀ d ∈ m.decls, ResetContWf d.body = true)
    (hm : HModuleOkFbip Δ m) :
    HModuleOkFbip Δ (expandResetReuseMod m) := by
  intro d' hd' rt as σ Q X hinv hpm hΔ
  dsimp only [expandResetReuseMod] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  dsimp only [expandResetReuseDecl] at hpm hΔ ⊢
  have hseed : codeMaxId d.body < declMaxId d + 1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  exact expandResetReuseAt_hwpFbip_sound hseed (hwf d hd) (hm d hd rt as σ Q X hinv hpm hΔ)

/-- Module-level standard `HModuleOk` soundness of `expandResetReuseMod`. -/
theorem expandResetReuse_hModuleOk {Δ : HEnv} {m : LcModule}
    (hwf : ∀ d ∈ m.decls, ResetContWf d.body = true)
    (hm : HModuleOkFbip Δ m) :
    HModuleOk Δ (expandResetReuseMod m) := by
  intro d' hd' rt as σ Q X hinv hpm hΔ
  exact HWpFbip_to_HWp _ (expandResetReuse_hModuleOkFbip hwf hm d' hd' rt as σ Q X hinv hpm hΔ)

/-- Measure-indexed module-level `HModuleOkIdxFbip` preservation across `expandResetReuseMod`. -/
theorem expandResetReuse_hModuleOkIdxFbip {Δ : Nat → HEnv} {m : LcModule}
    (hwf : ∀ d ∈ m.decls, ResetContWf d.body = true)
    (hm : HModuleOkIdxFbip Δ m) :
    HModuleOkIdxFbip Δ (expandResetReuseMod m) := by
  refine ⟨hm.1, fun k d' hd' rt as σ Q X hinv hpm hΔ => ?_⟩
  dsimp only [expandResetReuseMod] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  dsimp only [expandResetReuseDecl] at hpm hΔ ⊢
  have hseed : codeMaxId d.body < declMaxId d + 1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  exact expandResetReuseAt_hwpFbip_sound hseed (hwf d hd) (hm.2 k d hd rt as σ Q X hinv hpm hΔ)

/-- Measure-indexed module-level standard `HModuleOkIdx` soundness of `expandResetReuseMod`. -/
theorem expandResetReuse_hModuleOkIdx {Δ : Nat → HEnv} {m : LcModule}
    (hwf : ∀ d ∈ m.decls, ResetContWf d.body = true)
    (hm : HModuleOkIdxFbip Δ m) :
    HModuleOkIdx Δ (expandResetReuseMod m) := by
  refine ⟨hm.1, fun k d' hd' rt as σ Q X hinv hpm hΔ => ?_⟩
  exact HWpFbip_to_HWp _
    ((expandResetReuse_hModuleOkIdxFbip hwf hm).2 k d' hd' rt as σ Q X hinv hpm hΔ)

end LeanQbe.T.LeanLCNF.Passes.ResetReuse

end
