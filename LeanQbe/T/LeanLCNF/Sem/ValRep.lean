module
public import LeanQbe.T.LeanLCNF.Sem.H
public import LeanQbe.T.LeanLCNF.Sem.P
public import LeanQbe.T.LeanLCNF.Sem.RcCheck
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
set_option autoImplicit false
namespace LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
public section
/-- Supported Tier-H primitives whose `HPrim.wp` semantics is exact and `Nodup`-preserving. -/
@[expose] def perceusPrimWf (name : String) (arity : Nat) : Bool :=
  match classifyPrim name with
  | some (.nat op) =>
    match parseNatOp? op with
    | some .pred => arity == 1
    | some tag => tag.slowInfo?.isSome && arity == 2
    | none => false
  | some (.array op) =>
    match parseArrayOp? op, arity with
    | some .size, 2 | some .usize, 2 | some .getBangBorrowed, 4 | some .propagateMark, 4 => true
    | _, _ => false
  | some (.byteArray op) =>
    match parseByteArrayOp? op, arity with
    | some .size, 1 | some .usize, 1 | some .getBang, 2 | some .get, 3
    | some .propagateMark, 2 => true
    | _, _ => false
  | some (.string rest) =>
    match parseStringOp? rest, arity with
    | some .length, 1 | some .utf8ByteSize, 1 | some .propagateMark, 2 => true
    | _, _ => false
  | some .getNumBits => arity == 0
  | some .getObjTagNat => arity == 1 || arity == 2
  | some .outOfBounds => arity == 1
  | some (.uint _ op) =>
    match parseUintOp? op, arity with
    | some .add, 2 | some .sub, 2 | some .mul, 2 | some .land, 2 | some .lor, 2 | some .xor, 2
    | some .shiftLeft, 2 | some .shiftRight, 2 | some .div, 2 | some .mod, 2
    | some .complement, 1 | some .neg, 1
    | some .decEq, 2 | some .decLt, 2 | some .decLe, 2
    | some .toUInt8, 1 | some .toUInt16, 1 | some .toUInt32, 1 | some .toUInt64, 1
    | some .fromNat, 1 | some .ofNatLT, 1 | some .ofNatLT, 2 | some .ofBitVec, 1
    | some .toNat, 1 => true
    | _, _ => false
  | _ => false
@[simp] private theorem lcTy_beq_eq {t1 t2 : LcTy} : (t1 == t2) = true ↔ t1 = t2 := by
  cases t1 <;> cases t2 <;> decide
theorem evalArgs_getElem_pair {envP : PValEnv} {envH : HValEnv}
    {as : List LcArg} {pvs : List PVal} {ws : List Word}
    (hp : envP.evalArgs as = some pvs) (hw : envH.evalArgsOwn as = some ws)
    {i : Nat} (hi : i < as.length) : ∃ (hip : i < pvs.length) (hiw : i < ws.length),
      envP.evalArg (as[i]'hi) = some (pvs[i]'hip) ∧
      envH.evalArgOwn (as[i]'hi) = some (ws[i]'hiw) := by
  induction as generalizing pvs ws i with
  | nil => cases hi
  | cons a rest ih =>
    rw [PValEnv.evalArgs.eq_2] at hp; rw [HValEnv.evalArgsOwn.eq_2] at hw
    cases h1 : envP.evalArg a <;> cases h2 : envP.evalArgs rest <;> simp [h1, h2] at hp
    cases h3 : envH.evalArgOwn a <;> cases h4 : envH.evalArgsOwn rest <;> simp [h3, h4] at hw
    rcases hp with rfl; rcases hw with rfl
    cases i with
    | zero => exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, h1, h3⟩
    | succ j =>
      obtain ⟨hpj, hwj, he1, he2⟩ := ih h2 h4 (Nat.lt_of_succ_lt_succ hi)
      exact ⟨Nat.succ_lt_succ hpj, Nat.succ_lt_succ hwj, he1, he2⟩
theorem evalArgs_len_eq {envP : PValEnv} {as : List LcArg} {pvs : List PVal}
    (hp : envP.evalArgs as = some pvs) : pvs.length = as.length := by
  induction as generalizing pvs with
  | nil => simp [PValEnv.evalArgs] at hp; subst hp; rfl
  | cons a rest ih =>
    rw [PValEnv.evalArgs.eq_2] at hp
    cases h1 : envP.evalArg a <;> cases h2 : envP.evalArgs rest <;> simp [h1, h2] at hp
    subst hp; simp [ih h2]
theorem evalArgsOwn_len_eq {envH : HValEnv} {as : List LcArg} {ws : List Word}
    (hw : envH.evalArgsOwn as = some ws) : ws.length = as.length := by
  induction as generalizing ws with
  | nil => simp [HValEnv.evalArgsOwn] at hw; subst hw; rfl
  | cons a rest ih =>
    rw [HValEnv.evalArgsOwn.eq_2] at hw
    cases h1 : envH.evalArgOwn a <;> cases h2 : envH.evalArgsOwn rest <;> simp [h1, h2] at hw
    subst hw; simp [ih h2]
theorem evalArgs_length_ho {ρ : PValEnv} {as : List LcArg} {pvs : List PVal}
    (h : ρ.evalArgs as = some pvs) : pvs.length = as.length := by
  induction as generalizing pvs with
  | nil => simp [PValEnv.evalArgs] at h; subst h; rfl
  | cons a as ih =>
    simp only [PValEnv.evalArgs] at h
    cases h1 : ρ.evalArg a <;> cases h2 : ρ.evalArgs as <;> simp [h1, h2] at h
    subst h; simp [ih h2]
theorem evalArgs_getElem_ho {ρ : PValEnv} {as : List LcArg} {pvs : List PVal}
    (h : ρ.evalArgs as = some pvs) {i : Nat} (hia : i < as.length) (hip : i < pvs.length) :
    ρ.evalArg (as[i]'hia) = some (pvs[i]'hip) := by
  induction as generalizing pvs i with
  | nil => cases hia
  | cons a as ih =>
    simp only [PValEnv.evalArgs] at h
    cases h1 : ρ.evalArg a <;> cases h2 : ρ.evalArgs as <;> simp [h1, h2] at h
    subst h
    cases i with
    | zero => exact h1
    | succ k => exact ih h2 (Nat.lt_of_succ_lt_succ hia) (Nat.lt_of_succ_lt_succ hip)
theorem evalArgsOwn_getElem_ho {ρ : HValEnv} {as : List LcArg} {ws : List Word}
    (h : ρ.evalArgsOwn as = some ws) {i : Nat} (hia : i < as.length) (hiw : i < ws.length) :
    ρ.evalArgOwn (as[i]'hia) = some (ws[i]'hiw) := by
  induction as generalizing ws i with
  | nil => cases hia
  | cons a as ih =>
    simp only [HValEnv.evalArgsOwn] at h
    cases h1 : ρ.evalArgOwn a <;> cases h2 : ρ.evalArgsOwn as <;> simp [h1, h2] at h
    subst h
    cases i with
    | zero => exact h1
    | succ k => exact ih h2 (Nat.lt_of_succ_lt_succ hia) (Nat.lt_of_succ_lt_succ hiw)
private theorem filter_put_go_eq (v : RcVar) :
    ∀ (vars : List RcVar),
      List.filter (fun u => u.id != v.id) (RcCtx.put.go v vars) =
      List.filter (fun u => u.id != v.id) vars
  | [] => by simp [RcCtx.put.go]
  | u :: us => by
    unfold RcCtx.put.go
    split
    · next heq =>
      have hid : u.id = v.id := beq_iff_eq.mp heq
      simp only [List.filter_cons, bne_self_eq_false, hid, Bool.false_eq_true, ↓reduceIte]
    · next hne =>
      have hne' : (u.id != v.id) = true := bne_iff_ne.mpr fun h => hne (beq_iff_eq.mpr h)
      simp only [List.filter_cons, hne', ↓reduceIte]
      congr 1
      exact filter_put_go_eq v us
theorem localHandlesExcept_put {ctx : RcCtx} (_hnd : (ctx.vars.map RcVar.id).Nodup)
    (envH : HValEnv) (v : RcVar) :
    localHandlesExcept (ctx.put v) envH v.id = localHandlesExcept ctx envH v.id := by
  unfold localHandlesExcept RcCtx.put
  dsimp only
  rw [filter_put_go_eq]
theorem localHandles_put_perm {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (envH : HValEnv) (v : RcVar) : (localHandles (ctx.put v) envH).Perm
      (varHandles envH v ++ localHandlesExcept ctx envH v.id) := by
  have hnd' := ctx.put_nodup hnd v
  have hvmem : v ∈ (ctx.put v).vars := (ctx.put_mem_iff hnd).mpr (Or.inl rfl)
  have hp := localHandles_perm_filter hnd' envH v hvmem
  rwa [localHandlesExcept_put hnd] at hp
theorem localHandles_invalidateChildren {ctx : RcCtx} (envH : HValEnv) (p : Nat) :
    localHandles (ctx.invalidateChildren p) envH = localHandles ctx envH := by
  unfold localHandles RcCtx.invalidateChildren
  dsimp only
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  dsimp only [Function.comp_def]
  split <;> simp [varHandles]
private theorem filter_map_id_congr {α : Type} (q : α → Bool) (f : α → α)
    (hq : ∀ x, q (f x) = q x) : ∀ xs : List α, List.filter q (xs.map f) = (xs.filter q).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter_cons, hq]
    by_cases hx : q x = true
    · simp [hx, filter_map_id_congr q f hq xs]
    · simp [hx, filter_map_id_congr q f hq xs]
theorem localHandlesExcept_invalidateChildren {ctx : RcCtx} (envH : HValEnv) (p s : Nat) :
    localHandlesExcept (ctx.invalidateChildren p) envH s = localHandlesExcept ctx envH s := by
  unfold localHandlesExcept RcCtx.invalidateChildren
  dsimp only
  have hflt := filter_map_id_congr (fun v : RcVar => v.id != s)
    (fun v : RcVar => if (v.parent? == some p) = true then
      { v with borrowed := false, parent? := none } else v)
    (fun v => by split <;> rfl) ctx.vars
  rw [hflt, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  dsimp only [Function.comp_def]
  split <;> simp [varHandles]
@[expose] def nonScalarWords (ps : List LcParam) (as : List Word) : List Word :=
  (ps.zip as).filterMap fun (p, w) => if !p.ty.isScalar then some w else none
@[expose] def setBytesTrue (m : List Bool) (bOff nb : Nat) : List Bool :=
  List.ofFn fun (i : Fin m.length) =>
    if bOff ≤ i.1 && i.1 < bOff + nb then true else m[i]
@[expose] def initScalarBytes (sm : List (Nat × Nat × List Bool))
    (x n off nb : Nat) : List (Nat × Nat × List Bool) :=
  sm.filterMap fun (y, sz, m) =>
    if y == x then
      let m' := setBytesTrue m (8 * (n - sz) + off) nb
      if m'.all id then none else some (y, sz, m')
    else some (y, sz, m)
@[expose] def scalarSlotReady (sm : List (Nat × Nat × List Bool))
    (x n off nb : Nat) : Bool :=
  match sm.find? (·.1 == x) with
  | none => true
  | some (_, sz, m) =>
    let bOff := 8 * (n - sz) + off
    sz ≤ n && bOff + nb ≤ m.length &&
      (List.range nb).all fun d => (m[bOff + d]?).getD false
@[expose] def scalarSlotInBounds (sm : List (Nat × Nat × List Bool))
    (x n off nb : Nat) : Bool :=
  match sm.find? (·.1 == x) with
  | none => true
  | some (_, sz, m) => sz ≤ n && 8 * (n - sz) + off + nb ≤ m.length
@[expose] def isVarScalarInit (sm : List (Nat × Nat × List Bool)) (x : Nat) : Bool :=
  sm.all (·.1 != x)
@[expose] def argScalarInit (sm : List (Nat × Nat × List Bool)) : LcArg → Bool
  | .erased => true
  | .var x => isVarScalarInit sm x
@[expose] def ctorBindMask (x : Nat) (ci : LcCtor)
    (sm : List (Nat × Nat × List Bool)) : List (Nat × Nat × List Bool) :=
  let sm' := sm.filter (·.1 != x)
  let len := 8 * ci.usize + ci.ssize
  if !ci.isScalar && 0 < len then (x, ci.size, List.replicate len false) :: sm' else sm'
@[expose] def valScalarWf (sm : List (Nat × Nat × List Bool)) (ty : LcTy) :
    LcVal → Bool
  | .lit (.nat _) => true
  | .lit (.scalar _) => true
  | .erased => true
  | .ctor _ as => as.all (argScalarInit sm)
  | .oproj _ _ => true
  | .uproj i y => scalarSlotReady sm y i 0 8
  | .sproj n off y => scalarSlotReady sm y n off ty.toTTy.bytes
  | .box _ y => isVarScalarInit sm y
  | .unbox y => isVarScalarInit sm y
  | .isShared _ => true
  | .fap _ as => as.all (argScalarInit sm)
  | _ => false
/-- Higher-order `valScalarWf` permitting `.pap` and `.ap` when all arguments are initialized. -/
@[expose] def valScalarWfHo (sm : List (Nat × Nat × List Bool)) (ty : LcTy) :
    LcVal → Bool
  | .pap _ as => as.all (argScalarInit sm)
  | .ap f as => isVarScalarInit sm f && as.all (argScalarInit sm)
  | v => valScalarWf sm ty v
/-- Return type compatibility for supported primitives. -/
@[expose] def perceusPrimRetWf (name : String) (ty : LcTy) : Bool :=
  match splitDot name with
  | ["Nat", op] =>
    if op == "decEq" || op == "beq" || op == "decLt" || op == "blt" ||
       op == "decLe" || op == "ble" then ty == .uint8
    else ty == .tobject || ty == .tagged
  | ["Array", "size"] => ty == .tobject || ty == .tagged
  | ["Array", "usize"] => ty == .usize || ty == .uint64
  | ["Array", "get!InternalBorrowed"] => ty == .tobject
  | ["Array", "propagateMark"] => ty.needsRc
  | ["ByteArray", "size"] => ty == .tobject || ty == .tagged
  | ["ByteArray", "usize"] => ty == .usize || ty == .uint64
  | ["ByteArray", "get!"] => ty == .uint8
  | ["ByteArray", "get"] => ty == .uint8
  | ["ByteArray", "propagateMark"] => ty.needsRc
  | "String" :: ["length"] => ty == .tobject || ty == .tagged
  | "String" :: ["Internal", "length"] => ty == .tobject || ty == .tagged
  | "String" :: ["utf8ByteSize"] => ty == .tobject || ty == .tagged
  | "String" :: ["propagateMark"] => ty.needsRc
  | ["System", "Platform", "getNumBits"] => ty == .tobject || ty == .tagged
  | ["getObjTagNat"] => ty == .tobject || ty == .tagged
  | ["outOfBounds", "_redArg"] => ty.needsRc || ty == .tagged
  | [u, op] =>
    match uintWidth? u with
    | some w =>
      if op == "decEq" || op == "beq" || op == "decLt" || op == "blt" ||
         op == "decLe" || op == "ble" then ty == .uint8
      else if op == "toNat" || op == "toBitVec" then ty == .tobject || ty == .tagged
      else if op == "toUInt8" then ty == .uint8
      else if op == "toUInt16" then ty == .uint16
      else if op == "toUInt32" then ty == .uint32
      else if op == "toUInt64" then ty == .uint64
      else if op == "toUSize" then ty == .usize
      else ty.isScalar && ty.width == w
    | none => false
  | _ => false
/-- Check `LcArg` list contains only non-scalar variables (or `.erased`). -/
@[expose] def argsNonScalar (ctx : RcCtx) (as : List LcArg) : Bool :=
  as.all fun a => match a with
    | .erased => true
    | .var x => match ctx.get? x with
      | some v => !v.ty.isScalar
      | none => false
/-- Check `LcArg` list contains no variable currently tracked as an active `sharedPreds` target. -/
@[expose] def argsNoSharedTarget (ctx : RcCtx) (as : List LcArg) (bs : List Bool) : Bool :=
  (as.zip bs).all fun (a, br) =>
    if br then true
    else match a with
      | .erased => true
      | .var x => ctx.sharedPreds.all fun (_, tgt) => tgt != x
/-- Check binding `x` does not clobber any live variable, parent backing, or `sharedPreds` entry. -/
@[expose] def binderFreshOwned (ctx : RcCtx) (x : Nat) : Bool :=
  (ctx.vars.all fun u => u.parent? != some x) &&
  (ctx.sharedPreds.all fun p => p.1 != x && p.2 != x) &&
  match ctx.get? x with
  | none => true
  | some v => !v.isLive
/-- Argument-type check for supported primitives matching `HPrim.wp`
scalar/non-scalar representations. -/
@[expose] def perceusPrimArgsWf (ctx : RcCtx) (name : String) (as : List LcArg) : Bool :=
  let argScalarW (a : LcArg) (w : Nat) : Bool := match a with
    | .erased => false
    | .var x => match ctx.get? x with
      | some v => v.ty.isScalar && v.ty.width == w
      | none => false
  let argNonSc (a : LcArg) : Bool := match a with
    | .erased => true
    | .var x => match ctx.get? x with
      | some v => !v.ty.isScalar
      | none => false
  match splitDot name, as with
  | [ty, op], [a] =>
    match uintWidth? ty with
    | some w =>
      if op == "ofNat" || op == "ofNatLT" || op == "ofBitVec" then argNonSc a
      else argScalarW a w
    | none => as.all argNonSc
  | [ty, op], [a, b] =>
    match uintWidth? ty with
    | some w =>
      if op == "ofNatLT" then argNonSc a
      else argScalarW a w && argScalarW b w
    | none => as.all argNonSc
  | _, _ => as.all argNonSc
/-- Check that no exclusive (`excl = true`) variable is passed in a borrowed position to a call. -/
@[expose] def argsNoExclBorrow (ctx : RcCtx) (as : List LcArg) (borrows : List Bool) : Bool :=
  (as.zip borrows).all fun (a, br) =>
    if !br then true
    else match a with
      | .erased => true
      | .var x => match ctx.get? x with
        | some v => !v.excl
        | none => true
/-- Check all borrowed args remain live after `applyArgs` consumes owned positions. -/
@[expose] def argsBorrowSurvive (ctxAfter : RcCtx) (as : List LcArg) (bs : List Bool) : Bool :=
  (as.zip bs).all fun (a, br) =>
    if !br then true
    else match a with
      | .erased => true
      | .var x => match ctxAfter.get? x with
        | some v => v.isLive
        | none => false
/-- Check all borrowed args at a `.jmp` come from caller-backed
(`noRc`/`persistent`/`parent?=none`). -/
@[expose] def argsBorrowFromExt (ctxAfter : RcCtx) (as : List LcArg) (bs : List Bool) : Bool :=
  (as.zip bs).all fun (a, br) =>
    if !br then true
    else match a with
      | .erased => true
      | .var x => match ctxAfter.get? x with
        | some v =>
          v.isLive && (v.noRc || v.persistent || (v.borrowed && v.parent?.isNone))
        | none => false
/-- Check argument variable types match callee parameter types at call/jump sites. -/
@[expose] def argsMatchTys (ctx : RcCtx) (as : List LcArg) (pts : List LcTy) : Bool :=
  as.length == pts.length &&
  (as.zip pts).all fun (a, pt) => match a with
    | .erased => !pt.isScalar && pt != .object && pt != .tagged
    | .var x => match ctx.get? x with
      | some v =>
        v.ty.isScalar == pt.isScalar && v.ty.width == pt.width &&
        (pt == .object → v.ty == .object) && (pt == .tagged → v.ty == .tagged) &&
        (pt.isScalar ||
          (if pt.needsRc then (v.ty.needsRc || (pt == .tobject && v.ty == .tagged))
           else (v.ty == .tagged || v.noRc)))
      | none => false
/-- Check `LcVal` compliance with Tier-H `HVal.wp` preconditions. -/
@[expose] def perceusValWf (env : RcModEnv) (ctx : RcCtx) (x : Nat) (ty : LcTy)
    (v : LcVal) : Bool :=
  binderFreshOwned ctx x &&
  match v with
  | .lit (.nat n) =>
    (decide (n < 2 ^ 63) || (decide ((natToLimbs n).length ≤ mpzMaxLimbs) && ty == .tobject)) &&
      !ty.isScalar && ty != .object
  | .lit (.scalar _) => ty.isScalar
  | .lit (.str s) =>
    decide (s.toUTF8.size < strMaxCap) && decide (s.length < 2 ^ 64) && ty == .tobject
  | .erased => !ty.isScalar && ty != .object
  | .ctor ci as =>
    if ci.isScalar then
      if ty.isScalar then decide (ci.cidx < 2 ^ ty.width)
      else decide (ci.cidx < 2 ^ 63) && ty != .object
    else
      ty.needsRc && decide (ci.cidx ≤ 244) && decide (ci.size < 256) &&
      decide (rtMinObjBytes ≤ ci.byteSize) && decide (ci.byteSize < 65536) &&
      argsNonScalar ctx as && argsNoSharedTarget ctx as (List.replicate as.length false)
  | .oproj _ y =>
    ty == .tobject &&
    (match ctx.get? y with | some vy => !vy.ty.isScalar && vy.ty != .tagged | none => false)
  | .uproj _ y =>
    ty.isScalar && ty.width == 64 &&
    (match ctx.get? y with | some vy => !vy.ty.isScalar && vy.ty != .tagged | none => false)
  | .sproj _ _ y =>
    ty.isScalar &&
    (match ctx.get? y with | some vy => !vy.ty.isScalar && vy.ty != .tagged | none => false)
  | .box t y =>
    t.isScalar &&
    (match ctx.get? y with
    | some vy => vy.ty.isScalar && vy.ty.width == t.width && !ty.isScalar &&
      if t == .uint64 || t == .usize || t == .float then ty.needsRc
      else ty != .object
    | none => false)
  | .unbox y =>
    ty.isScalar &&
    (match ctx.get? y with
    | some vy => !vy.ty.isScalar
    | none => false)
  | .isShared y =>
    ty == .uint8 &&
    (match ctx.get? y with
    | some vy => !vy.ty.isScalar && vy.ty != .tagged && decide (vy.owned ≤ 1)
    | none => false)
  | .fap f as =>
    match env.decls.find? (·.1 == f) with
    | some (_, borrows, pts, rty, isConst) =>
      !(isConst && as.isEmpty) &&
      argsMatchTys ctx as pts && argsNoSharedTarget ctx as borrows &&
      argsNoExclBorrow ctx as borrows &&
      (match ctx.applyArgs as borrows with
      | .ok ctx1 =>
        argsBorrowSurvive ctx1 as borrows &&
        (ctx1.vars.all fun u => !u.excl || as.all fun a => match a with
          | .erased => true
          | .var z => match ctx.get? z with
            | some vz =>
              vz.parent? != some u.id && !(vz.ty.isScalar && vz.ty.width == 64)
            | none => true)
      | .error _ => false) &&
      (ctx.sharedPreds.all fun (b, tgt) =>
        match ctx.get? b, ctx.get? tgt with
        | some vb, some vt =>
          if !vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 then true
          else vt.excl && as.all (· != .var tgt)
        | _, _ => true) &&
      ty.isScalar == rty.isScalar && ty.width == rty.width &&
      (ty.needsRc == rty.needsRc || (ty == .tobject && rty == .tagged)) &&
      (ty == .object → rty == .object) && (ty == .tagged → rty == .tagged)
    | none =>
      perceusPrimWf f as.length && perceusPrimRetWf f ty && perceusPrimArgsWf ctx f as &&
      (if f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
          f == "String.propagateMark" then
        ty == .tobject || match as.getLast? with
          | some (.var y) => match ctx.get? y with | some vy => vy.ty == .object | none => false
          | _ => false
      else if f == "outOfBounds._redArg" then
        ty == .tobject || match as with
          | [.erased] => ty == .tagged
          | [.var y] => match ctx.get? y with | some vy => vy.ty == ty | none => false
          | _ => false
      else true) &&
      (if f == "outOfBounds._redArg" then
        argsNoExclBorrow ctx as [true] &&
        (ctx.sharedPreds.all fun (b, tgt) =>
          match ctx.get? b, ctx.get? tgt with
          | some vb, some vt =>
            if !vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 then true
            else as.all (· != .var tgt)
          | _, _ => true)
      else true) &&
      (match primRcSig f as.length with
      | some (borrows, _) => argsNoSharedTarget ctx as borrows
      | none => false)
  | .pap _ _ => false
  | .ap _ _ => false
  | .reset _ _ => false
  | .reuse _ _ _ _ => false
/-- Check `checkCode` helper returning the `baseCtx` computed for a `.jp` body. -/
@[expose] def jpBaseCtx (env : RcModEnv) (retTy : LcTy) (jps : List RcJpInfo) (ctx : RcCtx)
    (j : Nat) (ps : List LcParam) (k : LcCode) : RcCtx :=
  let jInfo : RcJpInfo := { id := j, params := ps, scopeIds := ctx.vars.map (·.id) }
  match checkCode env retTy (jInfo :: jps) ctx k with
  | .ok jumpsK =>
    let myJumps := (jumpsK.filter (·.1 == j)).map Prod.snd
    match mergeJpList myJumps with
    | .ok (some c) => c
    | _ => ctx
  | .error _ => ctx
mutual
/-- True iff no path reaching `.jmp j _` mutates a variable in `liveIds`. -/
@[expose] def jpLiveNoMut (j : Nat) (liveIds mutated : List Nat) : LcCode → Bool
  | .let_ x _ _ k => jpLiveNoMut j liveIds (x :: mutated) k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => jpLiveNoMut j liveIds mutated k
  | .jp _ ps body k =>
    jpLiveNoMut j liveIds (ps.map (·.id) ++ mutated) body && jpLiveNoMut j liveIds mutated k
  | .jmp j' _ => if j' == j then !mutated.any liveIds.contains else true
  | .cases _ alts => jpAltsLiveNoMut j liveIds mutated alts
  | .ret _ | .unreach => true
  | .oset x _ _ k | .uset x _ _ k | .sset x _ _ _ _ k | .setTag x _ k =>
    jpLiveNoMut j liveIds (x :: mutated) k
@[expose] def jpAltsLiveNoMut (j : Nat) (liveIds mutated : List Nat) :
    List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => jpLiveNoMut j liveIds mutated b && jpAltsLiveNoMut j liveIds mutated rest
end
mutual
/-- Decidable Tier-H syntactic compliance check on `LcCode`, mirroring `checkCode`. -/
@[expose] def perceusCodeWf (env : RcModEnv) (retTy : LcTy) (jps : List RcJpInfo)
    (ctx : RcCtx) (sm : List (Nat × Nat × List Bool)) : LcCode → Bool
  | .let_ x ty v k =>
    perceusValWf env ctx x ty v && valScalarWf sm ty v &&
    match checkVal env ctx x ty v with
    | .ok ctx' =>
      let sm' := match v with
        | .ctor ci _ => ctorBindMask x ci sm
        | _ => sm.filter (·.1 != x)
      perceusCodeWf env retTy jps ctx' sm' k
    | .error _ => false
  | .jp j ps body k =>
    let jInfo : RcJpInfo := { id := j, params := ps, scopeIds := ctx.vars.map (·.id) }
    let baseCtx := jpBaseCtx env retTy jps ctx j ps k
    jps.all (·.id != j) && (ps.map (·.id)).Nodup &&
    ps.all (fun p => binderFreshOwned baseCtx p.id) &&
    baseCtx.vars.all (fun v => !v.isLive || isVarScalarInit sm v.id) &&
    jpLiveNoMut j ((baseCtx.vars.filter (·.isLive)).map (·.id)) [] k &&
    perceusCodeWf env retTy (jInfo :: jps) ctx sm k &&
    perceusCodeWf env retTy jps (baseCtx.bindParams ps) [] body
  | .jmp j as =>
    as.all (argScalarInit sm) &&
    match jps.find? (·.id == j) with
    | none => false
    | some info =>
      let borrows := info.params.map (·.borrow)
      argsMatchTys ctx as (info.params.map (·.ty)) &&
      argsNoSharedTarget ctx as borrows &&
      match ctx.applyArgs as borrows with
      | .ok ctx1 => argsBorrowFromExt ctx1 as borrows | .error _ => false
  | .cases x alts =>
    match ctx.get? x with
    | none => false
    | some vx =>
      perceusAltsWf env retTy jps ctx sm x vx.ty
        ((ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) alts
  | .ret a =>
    argScalarInit sm a &&
    match a with
    | .erased => !retTy.isScalar && retTy != .object && retTy != .tagged
    | .var x => match ctx.get? x with
      | some vx =>
        vx.ty.isScalar == retTy.isScalar && vx.ty.width == retTy.width &&
        (retTy.needsRc == vx.ty.needsRc || (retTy == .tagged && vx.ty == .tobject) ||
          (retTy == .tobject && vx.ty == .tagged) ||
          (!retTy.isScalar && !retTy.needsRc && vx.noRc)) &&
        (retTy == .object → vx.ty == .object) && (retTy == .tagged → vx.ty == .tagged)
      | none => false
  | .unreach => true
  | .oset x _ y k =>
    argScalarInit sm y &&
    (match ctx.get? x, y with
    | some vx, .var yid =>
      !vx.ty.isScalar && vx.ty != .tagged &&
      match ctx.get? yid with
      | some vy => !vy.ty.isScalar && (ctx.sharedPreds.all fun (_, tgt) => tgt != yid)
      | none => false
    | some vx, .erased => !vx.ty.isScalar && vx.ty != .tagged
    | _, _ => false) &&
    match ctx.consumeArg y with
    | .ok ctx1 => perceusCodeWf env retTy jps ctx1 sm k | .error _ => false
  | .uset x i y k =>
    scalarSlotInBounds sm x i 0 8 && isVarScalarInit sm y &&
    (match ctx.get? x, ctx.get? y with
    | some vx, some vy =>
      !vx.ty.isScalar && vx.ty != .tagged && vy.ty.isScalar && vy.ty.width == 64
    | _, _ => false) && perceusCodeWf env retTy jps ctx (initScalarBytes sm x i 0 8) k
  | .sset x n off y ty k =>
    ty.isScalar && scalarSlotInBounds sm x n off ty.toTTy.bytes && isVarScalarInit sm y &&
    (match ctx.get? x, ctx.get? y with
    | some vx, some vy =>
      !vx.ty.isScalar && vx.ty != .tagged && vy.ty.isScalar && vy.ty.width == ty.width
    | _, _ => false) &&
    perceusCodeWf env retTy jps ctx (initScalarBytes sm x n off ty.toTTy.bytes) k
  | .setTag x cidx k =>
    decide (cidx ≤ 244) &&
    (match ctx.get? x with | some vx => !vx.ty.isScalar && vx.ty != .tagged | none => false) &&
    perceusCodeWf env retTy jps ctx sm k
  | .inc x n chk k =>
    isVarScalarInit sm x &&
    match ctx.get? x with
    | none => false
    | some v =>
      v.isLive && (v.ty.width == 64) && (v.ty == .tobject → chk) &&
      if v.noRc || v.persistent || n == 0 then perceusCodeWf env retTy jps ctx sm k
      else (0 < v.owned || ctx.sharedPreds.all (·.2 != x)) &&
        perceusCodeWf env retTy jps (ctx.put { v with owned := v.owned + n, excl := false }) sm k
  | .dec x n chk k =>
    match ctx.get? x with
    | none => false
    | some v =>
      v.isLive && (v.ty.width == 64) && (v.ty == .tobject → chk) &&
      (v.noRc || v.persistent || n == 0 || decide (n < v.owned) ||
        ctx.sharedPreds.all fun (b, tgt) => match ctx.get? b, ctx.get? tgt with
          | some vb, some vt =>
            !vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 || tgt == x || vt.excl
          | _, _ => true) &&
      match ctx.consumeVar x n with
      | .ok ctx1 => perceusCodeWf env retTy jps ctx1 sm k | .error _ => false
  | .del x k =>
    match ctx.consumeVar x with
    | .ok ctx1 => perceusCodeWf env retTy jps ctx1 (sm.filter (·.1 != x)) k | .error _ => false
/-- Branch-wise Tier-H syntactic compliance check mirroring `checkAlts`. -/
@[expose] def perceusAltsWf (env : RcModEnv) (retTy : LcTy) (jps : List RcJpInfo)
    (ctx : RcCtx) (sm : List (Nat × Nat × List Bool)) (scru : Nat) (scruTy : LcTy)
    (target? : Option Nat) : List (LcPat × LcCode) → Bool
  | [] => true
  | (pat, body) :: rest =>
    let patOk := match pat with
      | .ctor _ cname => scruTy == .object → !env.scalarCtors.contains cname | .dflt => true
    let ctx1 := match pat with
      | .ctor _ cname =>
        if env.scalarCtors.contains cname then ctx.markScalarBranch scru else ctx
      | .dflt => ctx
    let ctxBranch := match target?, pat with
      | some tgt, .ctor 0 _ => ctx1.markExcl tgt | _, _ => ctx1
    patOk && perceusCodeWf env retTy jps ctxBranch sm body &&
      perceusAltsWf env retTy jps ctx sm scru scruTy target? rest
end
/-- Module-level Tier-H syntactic compliance check. -/
@[expose] def perceusModWf (m : LcModule) : Bool :=
  let env := mkRcModEnv m
  (m.decls.map (·.name)).Nodup &&
  m.decls.all fun d =>
    !isPrimName d.name &&
    (d.params.map (·.id)).Nodup &&
    perceusCodeWf env d.retTy [] ((RcCtx.mk [] []).bindParams d.params) [] d.body
/-- Check whether `pv : PVal` is represented as an odd tagged word (`bv &&& 1 ≠ 0`) in Tier H. -/
@[expose] def isTaggedPVal : PVal → Bool
  | .erased => true
  | .bits w _ => decide (w < 64)
  | .nat n => decide (n < 2 ^ 63)
  | .ctor cidx [] [] => decide (cidx < 2 ^ 63)
  | _ => false
/-- Check `primP` arguments & results stay inside the small-`Nat` / in-bounds Tier-H envelope. -/
@[expose] def primResSafe (name : String) (as : List PVal) : Prop :=
  let tagValSafe : PVal → Prop
    | .nat n => n < 2 ^ 63 | .bits w _ => w < 64
    | .ctor c _ _ => c < 2 ^ 63 | .erased => True | _ => False
  match classifyPrim name with
  | some (.nat op) =>
    match as with
    | [.nat a, .nat b] =>
      if op == "add" then a + b < 2 ^ 63
      else if op == "mul" then a < 2 ^ 63 ∧ b < 2 ^ 63 ∧ a * b < 2 ^ 63
      else if op == "shiftLeft" then a < 2 ^ 63 ∧ b < 63 ∧ a <<< b < 2 ^ 63
      else a < 2 ^ 63 ∧ b < 2 ^ 63
    | [.nat a] => if op == "pred" then a < 2 ^ 63 else True
    | _ => True
  | some (.string rest) =>
    match parseStringOp? rest, as with
    | some .length, [.str s] => s.length < 2 ^ 63
    | some .utf8ByteSize, [.str s] => s.utf8ByteSize < 2 ^ 63
    | _, _ => True
  | some (.array op) =>
    match parseArrayOp? op, as with
    | some .getBangBorrowed, [_, _, .arr xs, .nat i] => i < 2 ^ 63 ∧ i < xs.length
    | _, _ => True
  | some (.byteArray op) =>
    match parseByteArrayOp? op, as with
    | some .getBang, [.barr _, .nat i] | some .get, [.barr _, .nat i, _] => i < 2 ^ 63
    | _, _ => True
  | some .getObjTagNat =>
    match as with
    | [_, v] | [v] => tagValSafe v
    | _ => True
  | some (.uint _ op) =>
    match as with
    | [.nat n] =>
      (op == "ofNat" ∨ op == "ofNatLT" ∨ op == "ofBitVec") ∧ n < 2 ^ 63
    | [.nat n, _] => if op == "ofNatLT" then True ∧ n < 2 ^ 63 else True
    | [.bits w bv] =>
      match parseUintOp? op with
      | some .toNat => True ∧ (w < 64 ∨ bv.toNat < 2 ^ 63)
      | _ => True
    | _ => True
  | some (.float _) | some (.char _) | some (.int _) | some (.int64 _) =>
    match as with | [.nat _] => False | _ => True
  | some .getNumBits | some .outOfBounds => True
  | none =>
    match splitDot name, as with
    | [_, _], [.nat _] => False
    | _, _ => True
abbrev PResPost := PVal → Nat → Nat → Nat → Prop
abbrev PResXPost := Nat → Nat → Nat → Nat → Prop
abbrev PResSpec := List PVal → Nat → Nat → Nat → PResPost → PResXPost → Prop
abbrev PResEnv := String → PResSpec
abbrev PResJEnv := Nat → List PVal → Nat → Nat → Nat → Prop
@[expose] def PResEnv.bot : PResEnv := fun _ _ _ _ _ _ _ => False
@[expose] def PResEnv.le (Δ₁ Δ₂ : PResEnv) : Prop :=
  ∀ f as rem wr rcr Q X, Δ₁ f as rem wr rcr Q X → Δ₂ f as rem wr rcr Q X
@[expose] def PResJEnv.empty : PResJEnv := fun _ _ _ _ _ => False
@[expose] def PResJEnv.set (J : PResJEnv) (j : Nat) (P : List PVal → Nat → Nat → Nat → Prop) :
    PResJEnv :=
  fun k as rem wr rcr => if k = j then P as rem wr rcr else J k as rem wr rcr
@[expose] def unboxResSafe (ty : LcTy) : PVal → Prop :=
  match ty with
  | .uint64 | .usize | .float => fun pv => ∃ v, pv = .bits 64 v
  | _ => fun
    | .bits w _ => w < 64
    | .nat n => n < 2 ^ 63
    | .ctor c [] [] => c < 2 ^ 63
    | .erased => True
    | _ => False
@[expose] def casesResSafe (ty : LcTy) : PVal → Prop
  | .ctor _ _ _ => True
  | .erased => True
  | .nat n => n < 2 ^ 63 ∧ ty ≠ .object
  | .bits w _ => ty.isScalar = true ∨ w < 64
  | _ => False
/-- Pure resource-checked `LcVal` weakest precondition tracking `(rem, workRoom, rcRoom)`. -/
@[expose] def PRValWp (env : RcModEnv) (Δr : PResEnv) (ρ : PValEnv)
    (ty : LcTy) (v : LcVal) (rem wr rcr : Nat) (K : PResPost) (X : PResXPost) : Prop :=
  match v with
  | .lit (.nat n) =>
    if n < 2 ^ 63 then K (.nat n) rem wr rcr
    else
      let limbs := natToLimbs n
      let bytes := 16 + 8 * max 1 limbs.length
      limbs.length ≤ mpzMaxLimbs ∧ bytes ≤ rem ∧ 1 ≤ wr ∧
      ∀ rem' wr', rem - bytes ≤ rem' → rem' ≤ rem → wr - 1 ≤ wr' → wr' ≤ wr →
        K (.nat n) rem' wr' rcr
  | .lit (.scalar n) => K (.bits ty.width (BitVec.ofNat ty.width n)) rem wr rcr
  | .lit (.str s) =>
    let bs := s.toUTF8.toList
    let bytes := strAllocBytes (bs.length + 1)
    bs.length < strMaxCap ∧ s.length < 2 ^ 64 ∧ bytes ≤ rem ∧ 1 ≤ wr ∧
    ∀ rem' wr', rem - bytes ≤ rem' → rem' ≤ rem → wr - 1 ≤ wr' → wr' ≤ wr →
      K (.str s) rem' wr' rcr
  | .erased => K .erased rem wr rcr
  | .ctor ci as =>
    match ρ.evalArgs as with
    | none => False
    | some vs =>
      match PVal.mkCtor ty ci vs with
      | none => False
      | some r =>
        if ci.isScalar then K r rem wr rcr
        else ci.byteSize ≤ rem ∧ 1 ≤ wr ∧ K r (rem - ci.byteSize) (wr - 1) rcr
  | .oproj i x =>
    match (ρ x).bind (·.getObj? i) with
    | some r => K r rem wr rcr
    | none => False
  | .uproj i x =>
    match (ρ x).bind (·.getUsize? i) with
    | some r => K r rem wr rcr
    | none => False
  | .sproj n off x =>
    match (ρ x).bind (·.getScalar? n off ty) with
    | some r => K r rem wr rcr
    | none => False
  | .box t x =>
    match (ρ x).bind (PVal.box t) with
    | none => False
    | some r =>
      if t == .uint64 || t == .usize || t == .float then
        16 ≤ rem ∧ 1 ≤ wr ∧ K r (rem - 16) (wr - 1) rcr
      else K r rem wr rcr
  | .unbox x =>
    match ρ x, (ρ x).bind (PVal.unbox ty) with
    | some pv, some r => unboxResSafe ty pv ∧ K r rem wr rcr
    | _, _ => False
  | .isShared x =>
    match ρ x with
    | some pv => isTaggedPVal pv = false ∧ ∀ b : Bool, K (PVal.bool b) rem wr rcr
    | none => False
  | .fap f as =>
    match ρ.evalArgs as with
    | none => False
    | some vs =>
      if f == "outOfBounds._redArg" then
        match vs with
        | [dv] => 1 ≤ rcr ∧ K dv rem wr (rcr - 1)
        | _ => False
      else if (env.decls.find? (·.1 == f)).isSome then
        ∃ P E, Δr f vs rem wr rcr P E ∧
          (∀ r rem' wr' rcr', P r rem' wr' rcr' → K r rem' wr' rcr') ∧
          (∀ c rem' wr' rcr', E c rem' wr' rcr' → X c rem' wr' rcr')
      else
        pIsPrimName f = true ∧
        match primP f vs with
        | some r => primResSafe f vs ∧ K r rem wr rcr
        | none => False
  | _ => False
/-- Predicate ensuring `.dec x n` stays safe under Perceus ownership (non-cold or cold drop). -/
@[expose] def safeNonColdDec (ctx : RcCtx) (ρ : PValEnv) (x n : Nat) : Prop :=
  match ctx.get? x, ρ x with
  | some v, some pv =>
    v.noRc = true ∨ v.persistent = true ∨ isTaggedPVal pv = true ∨
    n < v.owned ∨ (∃ b, (b, x) ∈ ctx.sharedPreds ∧ (ρ b).bind PVal.tag? = some 1) ∨
    (v.borrowed = false ∧ n ≤ v.owned)
  | _, _ => False
mutual
/-- Pure resource-aware weakest precondition over `LcCode`. -/
@[expose] def PRWp (m : LcModule) (env : RcModEnv) (retTy : LcTy) (Δr : PResEnv)
    (jps : List RcJpInfo) (ctx : RcCtx) (J : PResJEnv) (ρ : PValEnv)
    (rem wr rcr : Nat) (Q : PResPost) (X : PResXPost) : LcCode → Prop
  | .let_ x ty v k =>
    match checkVal env ctx x ty v with
    | .ok ctx' =>
      PRValWp env Δr ρ ty v rem wr rcr
        (fun r rem' wr' rcr' => PRWp m env retTy Δr jps ctx' J (ρ.set x r) rem' wr' rcr' Q X k) X
    | .error _ => False
  | .jp j ps body k =>
    let jInfo : RcJpInfo := { id := j, params := ps, scopeIds := ctx.vars.map (·.id) }
    let baseCtx := jpBaseCtx env retTy jps ctx j ps k
    ∀ Jj : List PVal → Nat → Nat → Nat → Prop,
      (∀ as rem' wr' rcr', as.length = ps.length →
        PRWp m env retTy Δr jps (baseCtx.bindParams ps) (J.set j Jj)
          (ρ.bindAll ps as) rem' wr' rcr' Q X body → Jj as rem' wr' rcr') →
      PRWp m env retTy Δr (jInfo :: jps) ctx (J.set j Jj) ρ rem wr rcr Q X k
  | .jmp j as =>
    match ρ.evalArgs as with
    | some vs => J j vs rem wr rcr
    | none => False
  | .cases x alts =>
    match ctx.get? x, (ρ x).bind PVal.tag?, ρ x with
    | some vx, some tag, some pv =>
      casesResSafe vx.ty pv ∧
      let target? := (ctx.sharedPreds.find? (·.1 == x)).map Prod.snd
      PRWpCtorAlts m env retTy Δr jps ctx x target? pv J ρ tag rem wr rcr Q X alts
        (PRWpDfltAlts m env retTy Δr jps ctx J ρ rem wr rcr Q X alts)
    | _, _, _ => False
  | .ret a =>
    match ρ.evalArg a with
    | some r => Q r rem wr rcr
    | none => False
  | .unreach => X panicUnreachable rem wr rcr
  | .oset x i y k =>
    match ρ x, ρ.evalArg y, ctx.consumeArg y with
    | some xv, some yv, .ok ctx1 =>
      match xv.setObj i yv with
      | some xv' => PRWp m env retTy Δr jps ctx1 J (ρ.set x xv') rem wr rcr Q X k
      | none => False
    | _, _, _ => False
  | .uset x i y k =>
    match ρ x, ρ y with
    | some xv, some yv =>
      match xv.setUsize i yv with
      | some xv' => PRWp m env retTy Δr jps ctx J (ρ.set x xv') rem wr rcr Q X k
      | none => False
    | _, _ => False
  | .sset x n off y ty k =>
    match ρ x, ρ y with
    | some xv, some yv =>
      match xv.setScalar n off ty yv with
      | some xv' => PRWp m env retTy Δr jps ctx J (ρ.set x xv') rem wr rcr Q X k
      | none => False
    | _, _ => False
  | .setTag x cidx k =>
    match (ρ x).bind (·.setTag cidx) with
    | some xv' => PRWp m env retTy Δr jps ctx J (ρ.set x xv') rem wr rcr Q X k
    | none => False
  | .inc x n _ k =>
    match ctx.get? x with
    | none => False
    | some v =>
      if v.noRc || v.persistent || n == 0 then
        PRWp m env retTy Δr jps ctx J ρ rem wr rcr Q X k
      else
        let v' := { v with owned := v.owned + n, excl := false }
        n ≤ rcr ∧ PRWp m env retTy Δr jps (ctx.put v') J ρ rem wr (rcr - n) Q X k
  | .dec x n _ k =>
    match ctx.consumeVar x n with
    | .ok ctx1 =>
      safeNonColdDec ctx ρ x n ∧ PRWp m env retTy Δr jps ctx1 J ρ rem wr rcr Q X k
    | .error _ => False
  | .del x k =>
    match ctx.consumeVar x with
    | .ok ctx1 => PRWp m env retTy Δr jps ctx1 J ρ rem wr rcr Q X k
    | .error _ => False
@[expose] def PRWpDfltAlts (m : LcModule) (env : RcModEnv) (retTy : LcTy) (Δr : PResEnv)
    (jps : List RcJpInfo) (ctx : RcCtx) (J : PResJEnv) (ρ : PValEnv)
    (rem wr rcr : Nat) (Q : PResPost) (X : PResXPost) : List (LcPat × LcCode) → Prop
  | [] => False
  | (.dflt, b) :: _ => PRWp m env retTy Δr jps ctx J ρ rem wr rcr Q X b
  | (.ctor _ _, _) :: rest => PRWpDfltAlts m env retTy Δr jps ctx J ρ rem wr rcr Q X rest
@[expose] def PRWpCtorAlts (m : LcModule) (env : RcModEnv) (retTy : LcTy) (Δr : PResEnv)
    (jps : List RcJpInfo) (ctx : RcCtx) (scru : Nat) (target? : Option Nat) (pv : PVal)
    (J : PResJEnv) (ρ : PValEnv) (tag rem wr rcr : Nat) (Q : PResPost) (X : PResXPost) :
    List (LcPat × LcCode) → Prop → Prop
  | [], kDflt => kDflt
  | (.ctor ci cname, b) :: rest, kDflt =>
    if ci = tag then
      let ctx1 := if env.scalarCtors.contains cname then ctx.markScalarBranch scru else ctx
      let ctxBranch := match target?, ci with
        | some tgt, 0 => ctx1.markExcl tgt
        | _, _ => ctx1
      (env.scalarCtors.contains cname = true → isTaggedPVal pv = true) ∧
        PRWp m env retTy Δr jps ctxBranch J ρ rem wr rcr Q X b
    else PRWpCtorAlts m env retTy Δr jps ctx scru target? pv J ρ tag rem wr rcr Q X rest kDflt
  | (.dflt, _) :: rest, kDflt =>
    PRWpCtorAlts m env retTy Δr jps ctx scru target? pv J ρ tag rem wr rcr Q X rest kDflt
end
/-- Non-indexed resource soundness for module `m` wrt `Δr`. -/
@[expose] def PResOk (Δr : PResEnv) (m : LcModule) : Prop :=
  let env := mkRcModEnv m
  ∀ d ∈ m.decls, ∀ as rem wr rcr Q X,
    as.length = d.params.length →
    Δr d.name as rem wr rcr Q X →
    PRWp m env d.retTy Δr [] ((RcCtx.mk [] []).bindParams d.params) PResJEnv.empty
      (PValEnv.empty.bindAll d.params as) rem wr rcr Q X d.body
/-- Measure-indexed resource soundness for module `m` wrt `Δr : Nat → PResEnv`. -/
@[expose] def PResOkIdx (Δr : Nat → PResEnv) (m : LcModule) : Prop :=
  let env := mkRcModEnv m
  (∀ k, PResEnv.le (Δr k) (Δr (k + 1))) ∧
  ∀ k, ∀ d ∈ m.decls, ∀ as rem wr rcr Q X,
    as.length = d.params.length →
    Δr k d.name as rem wr rcr Q X →
    PRWp m env d.retTy (match k with | 0 => PResEnv.bot | k' + 1 => Δr k')
      [] ((RcCtx.mk [] []).bindParams d.params) PResJEnv.empty
      (PValEnv.empty.bindAll d.params as) rem wr rcr Q X d.body
/-- Maximum reference count appearing on any live object in `objs`. -/
@[expose] def maxObjRc (objs : List LcnfObj) : Nat :=
  objs.foldl (fun acc o => Nat.max acc o.rc.toNat) 0
theorem le_maxObjRc_of_mem {objs : List LcnfObj} {o : LcnfObj} (ho : o ∈ objs) :
    o.rc.toNat ≤ maxObjRc objs := by
  have hm : ∀ (l' : List LcnfObj) (z : Nat),
      z ≤ l'.foldl (fun u v => Nat.max u v.rc.toNat) z := by
    intro l'
    induction l' with
    | nil => intro z; exact Nat.le_refl z
    | cons y ys ihz =>
      intro z
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ihz _)
  have aux : ∀ (l : List LcnfObj) (acc : Nat), o ∈ l →
      o.rc.toNat ≤ l.foldl (fun a x => Nat.max a x.rc.toNat) acc := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro acc h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact Nat.le_trans (Nat.le_max_right acc o.rc.toNat) (hm xs _)
      · exact ih _ hxs
  exact aux objs 0 ho
/-- Resource capacity relation linking Tier-H `σ` to Tier-P budget `(rem, wr, rcr)`. -/
@[expose] def ResStateInv (σ : HState) (rem wr rcr : Nat) : Prop := rem ≤ σ.st.rem ∧
  σ.objs.length + wr ≤ σ.st.workCap ∧
  Nat.max 1 (maxObjRc σ.objs) + rcr < 2 ^ 31 - 1
/-- Handle multiset returned by a declaration of return type `retTy` with word `rw`. -/
@[expose] def retHandles (retTy : LcTy) (rw : Word) : List (BitVec 64) :=
  if retTy.needsRc && !retTy.isScalar then
    match rw.toBV64? with
    | some bv => if bv &&& 1#64 == 0#64 then [bv] else []
    | none => []
  else []
/-- Structural cleanliness invariant on a single `RcVar` (no `resetTok`, disjoint mode bits). -/
@[expose] def CleanVar (v : RcVar) : Prop := ((v.noRc = true →
    v.persistent = false ∧ v.owned = 0 ∧ v.borrowed = false ∧ v.parent? = none ∧ v.excl = false) ∧
   (v.ty.isScalar = true → v.noRc = true)) ∧
  (v.persistent = true →
    v.noRc = false ∧ v.owned = 0 ∧ v.borrowed = false ∧ v.parent? = none ∧ v.excl = false) ∧
  (v.borrowed = true → v.noRc = false ∧ v.persistent = false ∧ v.excl = false) ∧
  (v.borrowed = false → v.parent? = none) ∧
  v.resetTok = false
/-- Context-wide `CleanVar` invariant. -/
@[expose] def CleanVars (ctx : RcCtx) : Prop := ∀ v ∈ ctx.vars, CleanVar v
/-- Heap address `a` is an un-aliased `rc = 1` cell unreachable from any live local variable. -/
@[expose] def IsolatedAddr (a : BitVec 64) (rf : RcFrame) (objs : List LcnfObj) : Prop :=
  (∀ v ∈ rf.ctx.vars, v.isLive = true → !v.ty.isScalar = true →
    ∀ w, rf.envH v.id = some (v.ty, w) → w.toBV64? ≠ some a) ∧
  nonPersistRefs objs a = 0 ∧
  ∃ o ∈ objs, o.Wf ∧ o.addr = a ∧ o.rc = 1#32
/-- Preservation of runtime metadata and backed heap objects across execution steps. -/
@[expose] def HeapStepRel (ext : List (BitVec 64)) (σ σ' : HState) : Prop :=
  σ'.st.PreservesCallMeta σ.st ∧ σ'.scr = σ.scr ∧ σ'.scrLimbs = σ.scrLimbs ∧
  (∀ o ∈ σ.objs, o.Wf → Backed σ.objs ext o.addr →
    ∃ o' ∈ σ'.objs, ObjDataEq o o' ∧ (o.rc = 0#32 → o'.rc = 0#32) ∧
      (0 < o.rc.toInt → 0 < o'.rc.toInt)) ∧
  (∀ a, Backed σ.objs ext a → Backed σ'.objs ext a)
/-- Full call-boundary preservation (backed objects + isolated caller exclusives). -/
@[expose] def CallPreserve (as : List Word) (ext : List (BitVec 64)) (σ σ' : HState) : Prop :=
  HeapStepRel ext σ σ' ∧
  (∀ o ∈ σ.objs, o.Wf → o.addr ∈ ext → o.rc = 1#32 → nonPersistRefs σ.objs o.addr = 0 →
    (∀ w ∈ as, w.toBV64? ≠ some o.addr) → ∃ o' ∈ σ'.objs, ObjDataEq o o' ∧ o'.rc = 1#32)
/-- Preservation of any isolated external handle across a code fragment. -/
@[expose] def IsolPreserve (rf : RcFrame) (σ σ' : HState) : Prop :=
  ∀ a, a ∈ rf.extH ++ rf.ghostH → IsolatedAddr a rf σ.objs →
    ∃ o' ∈ σ'.objs, o'.Wf ∧ o'.addr = a ∧ o'.rc = 1#32 ∧ nonPersistRefs σ'.objs a = 0 ∧
      ∀ o ∈ σ.objs, o.addr = a → ObjDataEq o o'
/-- Every handle address in `hs` names an allocated object currently in `objs`. -/
@[expose] def HandlesInHeap (hs : List (BitVec 64)) (objs : List LcnfObj) : Prop :=
  ∀ a ∈ hs, ∃ o ∈ objs, o.addr = a
/-- Build initial `RcFrame` for a function entry `d` given argument list `as`, pure args `pvs`,
and caller external handles `extH` + `ghostH`. -/
@[expose] def entryRcFrame (d : LcDecl) (pvs : List PVal) (as : List Word)
    (extH ghostH : List (BitVec 64)) : RcFrame :=
  { ctx := (RcCtx.mk [] []).bindParams d.params
    envP := PValEnv.empty.bindAll d.params pvs
    envH := HValEnv.empty.bindAll d.params as
    extH := extH
    ghostH := ghostH }
/-- Tier-P + resource postcondition lift to Tier-H `HSpec` for `perceus_sound`. -/
@[expose] def hOfP (m : LcModule) (Δp : PEnv) : HEnv :=
  fun fn as σ Q X =>
    ∃ (rt : BitVec 64) (d : LcDecl) (Δr : PResEnv) (pvs : List PVal)
      (extH ghostH : List (BitVec 64)) (rem₀ wr₀ rcr₀ : Nat)
      (Qp : PPost) (Xp : PXPost) (Pr : PResPost) (Er : PResXPost),
      d ∈ m.decls ∧ d.name = fn ∧
      PResOk Δr m ∧
      RcInv rt (entryRcFrame d pvs as extH ghostH) σ ∧
      HandlesInHeap (extH ++ ghostH) σ.objs ∧
      ResStateInv σ rem₀ wr₀ rcr₀ ∧
      pvs.length = d.params.length ∧
      Δp fn pvs Qp Xp ∧
      Δr fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
      (∀ r rw σ' rem' wr' rcr',
        Qp r → Pr r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
        ValRep d.retTy r rw σ'.objs →
        (¬d.retTy.isScalar → ¬d.retTy.needsRc → ∃ bv, rw = Word.i64 bv ∧ (bv &&& 1#64) ≠ 0#64) →
        HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
        CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' →
        Q rw σ') ∧
      (∀ c rem' wr' rcr' σ', Xp c → Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ')
/-- Measure-indexed Tier-P + resource lifter `hOfPIdx` for `perceus_sound_idx`. -/
@[expose] def hOfPIdx (m : LcModule) (Δp : Nat → PEnv) (k : Nat) : HEnv :=
  fun fn as σ Q X =>
    ∃ (rt : BitVec 64) (d : LcDecl) (Δr : Nat → PResEnv) (pvs : List PVal)
      (extH ghostH : List (BitVec 64)) (rem₀ wr₀ rcr₀ : Nat)
      (Qp : PPost) (Xp : PXPost) (Pr : PResPost) (Er : PResXPost),
      d ∈ m.decls ∧ d.name = fn ∧
      PResOkIdx Δr m ∧
      RcInv rt (entryRcFrame d pvs as extH ghostH) σ ∧
      HandlesInHeap (extH ++ ghostH) σ.objs ∧
      ResStateInv σ rem₀ wr₀ rcr₀ ∧
      pvs.length = d.params.length ∧
      Δp k fn pvs Qp Xp ∧
      Δr k fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
      (∀ r rw σ' rem' wr' rcr',
        Qp r → Pr r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
        ValRep d.retTy r rw σ'.objs →
        (¬d.retTy.isScalar → ¬d.retTy.needsRc → ∃ bv, rw = Word.i64 bv ∧ (bv &&& 1#64) ≠ 0#64) →
        HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
        CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' →
        Q rw σ') ∧
      (∀ c rem' wr' rcr' σ', Xp c → Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ')
theorem hOfPIdx_le {m : LcModule} {Δp : Nat → PEnv}
    (hp : ∀ k, PEnv.le (Δp k) (Δp (k + 1))) (k : Nat) :
    HEnv.le (hOfPIdx m Δp k) (hOfPIdx m Δp (k + 1)) :=
  fun _ _ _ _ _ h =>
    h.elim fun rt h => h.elim fun d h => h.elim fun Δr h => h.elim fun pvs h =>
    h.elim fun extH h => h.elim fun ghostH h => h.elim fun rem₀ h => h.elim fun wr₀ h =>
    h.elim fun rcr₀ h => h.elim fun Qp h => h.elim fun Xp h => h.elim fun Pr h =>
    h.elim fun Er h =>
      ⟨rt, d, Δr, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        hp k _ _ _ _ h.2.2.2.2.2.2.2.1, h.2.2.1.1 k _ _ _ _ _ _ _ h.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
private theorem nonPersistRefs_zero_of_not_in_closed {objs : List LcnfObj}
    (hcl : lcnfHeapClosed objs) {a : BitVec 64} (ha0 : (a &&& 1#64) = 0#64)
    (hnot : ∀ o ∈ objs, o.addr ≠ a) : nonPersistRefs objs a = 0 := by
  have haux : ∀ (l : List LcnfObj) (acc : Nat),
      (∀ o ∈ l, ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → ∃ q ∈ objs, q.addr = f) →
      List.foldl (fun acc p => if p.rc = 0#32 then acc else acc + List.count a p.childFields)
        acc l = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc hcl'
      simp only [List.foldl_cons]
      have hcnt : List.count a x.childFields = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        obtain ⟨q, hq, hqa⟩ := hcl' x List.mem_cons_self a hmem ha0
        exact hnot q hq hqa
      simp only [hcnt, Nat.add_zero, ite_self]
      exact ih acc (fun o ho => hcl' o (List.mem_cons_of_mem _ ho))
  exact haux objs 0 hcl
theorem heapClean_fresh_alloc {rt : BitVec 64} {σ : HState}
    (hc : HeapClean rt σ) {newObj : LcnfObj} {st' : RtC0State} {scrLimbs' : List (BitVec 64)}
    (hbn : BigNumRtWf rt st' σ.scr scrLimbs')
    (hwfNew : newObj.Wf) (hrcNew : newObj.rc.toNat < 2 ^ 31 - 1)
    (hfresh : ∀ o ∈ σ.objs, o.addr ≠ newObj.addr) (hwc : σ.objs.length + 1 ≤ st'.workCap)
    (hcfClosed : ∀ f ∈ newObj.childFields, (f &&& 1#64) = 0#64 → ∃ q ∈ σ.objs, q.addr = f) :
    HeapClean rt { st := st', objs := newObj :: σ.objs, scr := σ.scr, scrLimbs := scrLimbs' } := by
  refine ⟨⟨hbn, ?_, ?_, hwc, ?_⟩, ?_⟩
  · intro o ho
    rcases List.mem_cons.mp ho with rfl | ho'
    · exact hwfNew
    · exact hc.1.2.1 o ho'
  · intro o ho f hf hf0
    rcases List.mem_cons.mp ho with rfl | ho'
    · obtain ⟨q, hq, hqa⟩ := hcfClosed f hf hf0
      exact ⟨q, List.mem_cons_of_mem _ hq, hqa⟩
    · obtain ⟨q, hq, hqa⟩ := hc.1.2.2.1 o ho' f hf hf0
      exact ⟨q, List.mem_cons_of_mem _ hq, hqa⟩
  · intro o ho
    rcases List.mem_cons.mp ho with rfl | ho'
    · exact hrcNew
    · exact hc.1.2.2.2.2 o ho'
  · simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨o, ho, hoa⟩ => hfresh o ho hoa, hc.2⟩
theorem handlesRcSound_fresh_alloc {objs : List LcnfObj} {handles newHandles : List (BitVec 64)}
    (hs : HandlesRcSound handles objs) (hcl : lcnfHeapClosed objs) {newObj : LcnfObj}
    (hwfNew : newObj.Wf) (hrcNew : newObj.rc = 1#32) (hfresh : ∀ o ∈ objs, o.addr ≠ newObj.addr)
    (hnotSelf : newObj.addr ∉ newObj.childFields) (hconsNew : newHandles.count newObj.addr ≤ 1)
    (hconsOld : ∀ o ∈ objs, newHandles.count o.addr + newObj.childFields.count o.addr ≤
      handles.count o.addr) :
    HandlesRcSound newHandles (newObj :: objs) := by
  constructor
  · intro p hp hrc0 f hf hf0
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hrcNew] at hrc0; cases hrc0
    · obtain ⟨q, hq, hqa, hqrc⟩ := hs.1 p hp' hrc0 f hf hf0
      exact ⟨q, List.mem_cons_of_mem _ hq, hqa, hqrc⟩
  · intro y hy hpos
    rw [nonPersistRefs_cons]
    rcases List.mem_cons.mp hy with hyeq | hy'
    · rw [hyeq]
      have hnp : nonPersistRefs objs newObj.addr = 0 :=
        nonPersistRefs_zero_of_not_in_closed hcl (obj_addr_and1_zero hwfNew) hfresh
      have hc0 : newObj.childFields.count newObj.addr = 0 := List.count_eq_zero.mpr hnotSelf
      rw [hnp, hc0, hrcNew]
      simpa using hconsNew
    · have hprev := hs.2 y hy' hpos
      have hco := hconsOld y hy'
      have hrcn : newObj.rc ≠ 0#32 := by rw [hrcNew]; decide
      simp only [hrcn, ↓reduceIte]
      omega
theorem maxObjRc_cons {o : LcnfObj} {objs : List LcnfObj} (hrc : o.rc.toNat ≤ 1) :
    Nat.max 1 (maxObjRc (o :: objs)) = Nat.max 1 (maxObjRc objs) := by
  have hm_add : ∀ (l : List LcnfObj) (a : Nat),
      Nat.max 1 (l.foldl (fun u v => Nat.max u v.rc.toNat) a) =
      l.foldl (fun u v => Nat.max u v.rc.toNat) (Nat.max 1 a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons]; rw [ih]
      have hm : Nat.max 1 (Nat.max a x.rc.toNat) = Nat.max (Nat.max 1 a) x.rc.toNat := by
        simp only [Nat.max_def]
        repeat' split
        all_goals omega
      exact congrArg (fun m => List.foldl (fun u v => Nat.max u v.rc.toNat) m xs) hm
  unfold maxObjRc; simp only [List.foldl_cons, Nat.zero_max]
  rw [hm_add objs o.rc.toNat, hm_add objs 0]
  have h1 : Nat.max 1 o.rc.toNat = 1 := Nat.max_eq_left hrc
  have h2 : Nat.max 1 0 = 1 := rfl
  rw [h1, h2]
theorem resStateInv_fresh_alloc {σ : HState} {rem wr rcr bytes : Nat}
    (hres : ResStateInv σ rem wr rcr) (hbytes : bytes ≤ rem) (hwr : 1 ≤ wr)
    {newObj : LcnfObj} (hrc1 : newObj.rc = 1#32) {st' : RtC0State} {scrLimbs' : List (BitVec 64)}
    (hrem' : σ.st.rem - bytes ≤ st'.rem) (hwc' : st'.workCap = σ.st.workCap) :
    ResStateInv { st := st', objs := newObj :: σ.objs, scr := σ.scr, scrLimbs := scrLimbs' }
      (rem - bytes) (wr - 1) rcr := by
  rcases hres with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; omega
  · simp only [List.length_cons, hwc']; omega
  · rw [maxObjRc_cons (by rw [hrc1]; decide)]
    exact h3
theorem binderFresh_varHandles_empty {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    {envH : HValEnv} {x : Nat} (hfr : binderFreshOwned ctx x = true) :
    ∀ v ∈ ctx.vars, v.id = x → varHandles envH v = [] := by
  intro v hv rfl
  simp only [binderFreshOwned, Bool.and_eq_true] at hfr
  have hgx := (RcCtx.mem_get?_iff hnd).mpr hv
  rw [hgx] at hfr
  have hnl : v.isLive = false := by cases h : v.isLive <;> simp_all
  simp only [RcVar.isLive, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt,
    Nat.le_zero] at hnl
  rcases hnl with ⟨⟨⟨⟨h1, h2⟩, h3⟩, _h4⟩, h5⟩
  unfold varHandles; rw [h1, h2, h5, h3]
  rfl
theorem objDataEq_childFields {o o' : LcnfObj} (h : ObjDataEq o o') :
    o'.childFields = o.childFields := by
  rcases h with ⟨_, _, ht, hf, _⟩
  unfold LcnfObj.childFields; rw [ht, hf]
theorem objDataEq_trans {o1 o2 o3 : LcnfObj} (h12 : ObjDataEq o1 o2) (h23 : ObjDataEq o2 o3) :
    ObjDataEq o1 o3 := by
  rcases h12 with ⟨a1, w1, t1, f1, s1, as1, sl1, l1, c1, o1', cs1, fi1, ar1⟩
  rcases h23 with ⟨a2, w2, t2, f2, s2, as2, sl2, l2, c2, o2', cs2, fi2, ar2⟩
  exact ⟨a2.trans a1, w2, t2.trans t1, f2.trans f1, s2.trans s1, as2.trans as1,
    sl2.trans sl1, l2.trans l1, c2.trans c1, o2'.trans o1', cs2.trans cs1,
    fi2.trans fi1, ar2.trans ar1⟩
theorem bigNumRtWf_of_preservesMeta {rt : BitVec 64} {st st' : RtC0State}
    {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    (hwf : BigNumRtWf rt st scr scrLimbs) (hp : st'.PreservesMeta st) :
    BigNumRtWf rt st' scr scrLimbs := by
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, h2, h3, h4, h5, h6⟩
  unfold RtC0State.Bounded48 at h1 ⊢; rw [← hp.2.2.2.1]
  exact h1
theorem bigNumRtWf_of_preservesCallMeta {rt : BitVec 64} {st st' : RtC0State}
    {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    (hwf : BigNumRtWf rt st scr scrLimbs) (hp : st'.PreservesCallMeta st) :
    BigNumRtWf rt st' scr scrLimbs := by
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, h2, h3, h4, h5, h6⟩
  unfold RtC0State.Bounded48 at h1 ⊢; rw [← hp.1]
  exact h1
theorem rc_toInt_pos_of_ne_zero {rc : BitVec 32} (h0 : 0 ≤ rc.toInt) (hne : rc ≠ 0#32) :
    0 < rc.toInt := by
  have hne0 : rc.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
  rw [BitVec.toInt_eq_toNat_cond] at h0 ⊢
  split at h0 <;> omega
theorem backed_of_objPres {ext : List (BitVec 64)} {objs objs' : List LcnfObj}
    (hwf : ∀ o ∈ objs, o.Wf) (hpres : ∀ o ∈ objs, o.Wf → Backed objs ext o.addr →
      ∃ o' ∈ objs', ObjDataEq o o' ∧ (o.rc = 0#32 → o'.rc = 0#32) ∧
        (0 < o.rc.toInt → 0 < o'.rc.toInt)) :
    ∀ a, Backed objs ext a → Backed objs' ext a := by
  intro a ha
  rcases ha with ⟨o, ho, hoa, hrc0⟩ | ⟨r, hr, hreach⟩
  · obtain ⟨o', ho', hd, h0, _⟩ := hpres o ho (hwf o ho) (Or.inl ⟨o, ho, rfl, hrc0⟩)
    exact Or.inl ⟨o', ho', hd.1.trans hoa, h0 hrc0⟩
  · suffices h : NonPersistReach objs' r a from Or.inr ⟨r, hr, h⟩
    induction hreach with
    | refl h =>
      rcases h with ⟨o, ho, hoa, hnz⟩
      have hpos : 0 < o.rc.toInt := rc_toInt_pos_of_ne_zero (hwf o ho).2.2.1 hnz
      have hbo : Backed objs ext o.addr :=
        hoa ▸ Or.inr ⟨r, hr, NonPersistReach.refl ⟨o, ho, hoa, hnz⟩⟩
      obtain ⟨o', ho', hd, _, hpos'⟩ := hpres o ho (hwf o ho) hbo
      have ho'nz : o'.rc ≠ 0#32 := by intro h0; have := hpos' hpos; rw [h0] at this; simp at this
      exact NonPersistReach.refl ⟨o', ho', hd.1.trans hoa, ho'nz⟩
    | @step u v _ hmem hv0 hnz ih =>
      rcases hmem with ⟨o, ho, hoa, hvcf⟩
      have hbu : Backed objs ext u := Or.inr ⟨r, hr, ‹NonPersistReach objs r u›⟩
      obtain ⟨o', ho', hd, _, _⟩ := hpres o ho (hwf o ho) (hoa ▸ hbu)
      rcases hnz with ⟨ov, hov, hova, hovnz⟩
      have hbv : Backed objs ext v :=
        Or.inr ⟨r, hr, NonPersistReach.step ‹_› ⟨o, ho, hoa, hvcf⟩ hv0 ⟨ov, hov, hova, hovnz⟩⟩
      have hvpos : 0 < ov.rc.toInt := rc_toInt_pos_of_ne_zero (hwf ov hov).2.2.1 hovnz
      obtain ⟨ov', hov', hdv, _, hvpos'⟩ := hpres ov hov (hwf ov hov) (hova ▸ hbv)
      have hov'nz : ov'.rc ≠ 0#32 := by
        intro h0; have := hvpos' hvpos; rw [h0] at this; simp at this
      have hcf' := objDataEq_childFields hd
      exact NonPersistReach.step ih ⟨o', ho', hd.1.trans hoa, hcf'.symm ▸ hvcf⟩
        hv0 ⟨ov', hov', hdv.1.trans hova, hov'nz⟩
theorem heapStepRel_refl (ext : List (BitVec 64)) (σ : HState) : HeapStepRel ext σ σ :=
  ⟨RtC0State.PreservesCallMeta.refl σ.st, rfl, rfl,
    fun o ho hwf _ => ⟨o, ho, objDataEq_refl o hwf, fun h => h, fun h => h⟩, fun _ h => h⟩
theorem heapStepRel_trans {ext : List (BitVec 64)} {σ₁ σ₂ σ₃ : HState}
    (h12 : HeapStepRel ext σ₁ σ₂) (h23 : HeapStepRel ext σ₂ σ₃) : HeapStepRel ext σ₁ σ₃ := by
  rcases h12 with ⟨pm12, sc12, sl12, op12, bp12⟩
  rcases h23 with ⟨pm23, sc23, sl23, op23, bp23⟩
  refine ⟨RtC0State.PreservesCallMeta.trans pm12 pm23, sc23.trans sc12, sl23.trans sl12, ?_, ?_⟩
  · intro o ho hwf hb
    obtain ⟨o2, ho2, hd12, h012, hp12⟩ := op12 o ho hwf hb
    have hb2 : Backed σ₂.objs ext o2.addr := hd12.1.symm ▸ bp12 o.addr hb
    obtain ⟨o3, ho3, hd23, h023, hp23⟩ := op23 o2 ho2 hd12.2.1 hb2
    exact ⟨o3, ho3, objDataEq_trans hd12 hd23, fun h => h023 (h012 h), fun h => hp23 (hp12 h)⟩
  · intro a ha; exact bp23 a (bp12 a ha)
theorem heapStepRel_mono_ext {ext₁ ext₂ : List (BitVec 64)} {σ σ' : HState}
    (hwf : ∀ o ∈ σ.objs, o.Wf) (hsub : ∀ a ∈ ext₁, a ∈ ext₂)
    (h : HeapStepRel ext₂ σ σ') : HeapStepRel ext₁ σ σ' := by
  rcases h with ⟨pm, sc, sl, op, _⟩
  have hpres : ∀ o ∈ σ.objs, o.Wf → Backed σ.objs ext₁ o.addr →
      ∃ o' ∈ σ'.objs, ObjDataEq o o' ∧ (o.rc = 0#32 → o'.rc = 0#32) ∧
        (0 < o.rc.toInt → 0 < o'.rc.toInt) :=
    fun o ho hwo hb => op o ho hwo (backed_mono_roots hsub hb)
  exact ⟨pm, sc, sl, hpres, backed_of_objPres hwf hpres⟩
theorem cleanVar_bindOwned (x : Nat) (ty : LcTy) (excl pers : Bool) :
    CleanVar { id := x, ty, noRc := !ty.needsRc
               persistent := if !ty.needsRc then false else pers
               owned := if !ty.needsRc || pers then 0 else 1
               borrowed := false, parent? := none
               excl := if !ty.needsRc || pers then false else excl
               resetTok := false } := by
  cases ty <;> cases pers <;> simp [CleanVar, LcTy.needsRc, LcTy.isScalar]
theorem cleanVar_bindBorrowed (x : Nat) (ty : LcTy) (parent? : Option Nat) (pers : Bool) :
    CleanVar { id := x, ty, noRc := !ty.needsRc
               persistent := if !ty.needsRc then false else pers
               owned := 0, borrowed := !!ty.needsRc && !pers
               parent? := if !ty.needsRc || pers then none else parent?
               excl := false, resetTok := false } := by
  cases ty <;> cases pers <;> simp [CleanVar, LcTy.needsRc, LcTy.isScalar]
theorem cleanVars_put {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hc : CleanVars ctx) {v : RcVar} (hv : CleanVar v) : CleanVars (ctx.put v) := by
  intro w hw
  rcases (RcCtx.put_mem_iff hnd).mp hw with rfl | ⟨hwm, _⟩
  · exact hv
  · exact hc w hwm
theorem cleanVars_invalidateChildren {ctx : RcCtx} (hc : CleanVars ctx) (p : Nat) :
    CleanVars (ctx.invalidateChildren p) := by
  intro w hw
  unfold RcCtx.invalidateChildren at hw; simp only [List.mem_map] at hw
  rcases hw with ⟨u, hu, rfl⟩
  have hcu := hc u hu
  by_cases hp : (u.parent? == some p) = true
  · simp only [hp, ↓reduceIte, CleanVar] at hcu ⊢
    rcases hcu with ⟨h1, h2, _, _, h5⟩
    exact ⟨⟨fun hn => by simp [h1.1 hn], h1.2⟩, fun hps => by simp [h2 hps],
      fun hb => Bool.noConfusion hb, fun _ => True.intro, h5⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact hcu
theorem cleanVars_bindOwned {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hc : CleanVars ctx) (x : Nat) (ty : LcTy) (excl pers : Bool) :
    CleanVars (ctx.bindOwned x ty excl pers false) := by
  have h := cleanVar_bindOwned x ty excl pers
  simpa [RcCtx.bindOwned] using cleanVars_put hnd hc h
theorem cleanVars_bindBorrowed {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hc : CleanVars ctx) (x : Nat) (ty : LcTy) (p? : Option Nat) (pers : Bool) :
    CleanVars (ctx.bindBorrowed x ty p? pers) :=
  cleanVars_put hnd hc (cleanVar_bindBorrowed x ty p? pers)
theorem cleanVars_consumeVar {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hc : CleanVars ctx) {x n : Nat} {ctx' : RcCtx}
    (hcons : ctx.consumeVar x n = .ok ctx') : CleanVars ctx' := by
  unfold RcCtx.consumeVar at hcons
  cases hgx : ctx.get? x with
  | none => simp [hgx] at hcons
  | some v =>
    rw [hgx] at hcons
    have hcv := hc v (RcCtx.get?_mem hgx).1
    by_cases hnop : (v.noRc || v.persistent) = true
    · simp only [hnop, ↓reduceIte, pure] at hcons; cases hcons; exact hc
    · simp only [hnop, Bool.false_eq_true, ↓reduceIte] at hcons
      by_cases hn0 : n == 0
      · simp only [hn0, ↓reduceIte, pure] at hcons; cases hcons; exact hc
      · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hcons
        by_cases hlt : v.owned < n
        · simp [hlt] at hcons
        · simp only [hlt, ↓reduceIte] at hcons
          have hno : v.noRc = false := by cases h : v.noRc <;> simp_all
          have hps : v.persistent = false := by cases h : v.persistent <;> simp_all
          let v' : RcVar :=
            { v with
              owned := v.owned - n
              excl := if v.owned - n == 0 then false else v.excl
              resetTok := if v.owned - n == 0 then false else v.resetTok }
          have hcv' : CleanVar v' := by
            refine ⟨⟨fun h => absurd h (by simp [v', hno]), hcv.1.2⟩,
              fun h => absurd h (by simp [v', hps]),
              fun hb => ⟨by simp [v', hno], by simp [v', hps], ?_⟩,
              fun hnb => hcv.2.2.2.1 hnb, ?_⟩
            · dsimp only [v']; split; rfl; exact (hcv.2.2.1 hb).2.2
            · dsimp only [v']; split; rfl; exact hcv.2.2.2.2
          have hput := cleanVars_put hnd hc hcv'
          change (if (v.owned - n == 0 && !v.borrowed) = true then
            Except.ok ((ctx.put v').invalidateChildren x) else Except.ok (ctx.put v')) =
              Except.ok ctx' at hcons
          by_cases hinv : (v.owned - n == 0 && !v.borrowed) = true
          · rw [ite_eq_left hinv] at hcons; cases hcons; exact cleanVars_invalidateChildren hput x
          · rw [ite_eq_right hinv] at hcons; cases hcons; exact hput
theorem consumeVar_nodup {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    {x n : Nat} {ctx' : RcCtx} (hcons : ctx.consumeVar x n = .ok ctx') :
    (ctx'.vars.map RcVar.id).Nodup := by
  unfold RcCtx.consumeVar at hcons
  cases hgx : ctx.get? x with
  | none => simp [hgx] at hcons
  | some v =>
    rw [hgx] at hcons
    by_cases hnop : (v.noRc || v.persistent) = true
    · simp only [hnop, ↓reduceIte, pure] at hcons; cases hcons; exact hnd
    · simp only [hnop, Bool.false_eq_true, ↓reduceIte] at hcons
      by_cases hn0 : n == 0
      · simp only [hn0, ↓reduceIte, pure] at hcons; cases hcons; exact hnd
      · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hcons
        by_cases hlt : v.owned < n
        · simp [hlt] at hcons
        · simp only [hlt, ↓reduceIte] at hcons
          let v' : RcVar :=
            { v with
              owned := v.owned - n
              excl := if v.owned - n == 0 then false else v.excl
              resetTok := if v.owned - n == 0 then false else v.resetTok }
          have hnd' := ctx.put_nodup hnd v'
          change (if (v.owned - n == 0 && !v.borrowed) = true then
            Except.ok ((ctx.put v').invalidateChildren x) else Except.ok (ctx.put v')) =
              Except.ok ctx' at hcons
          by_cases hinv : (v.owned - n == 0 && !v.borrowed) = true
          · rw [ite_eq_left hinv] at hcons; cases hcons
            unfold RcCtx.invalidateChildren
            dsimp only
            rw [List.map_map]
            have heq : (List.map (RcVar.id ∘ fun v_1 =>
                if v_1.parent? == some x then { v_1 with borrowed := false, parent? := none }
                else v_1) (ctx.put v').vars) = (ctx.put v').vars.map RcVar.id := by
              congr 1; funext u; by_cases hpx : u.parent? = some x <;> simp [hpx]
            rw [heq]; exact hnd'
          · rw [ite_eq_right hinv] at hcons; cases hcons; exact hnd'
theorem cleanVars_applyArgs {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hc : CleanVars ctx) (as : List LcArg) (bs : List Bool) {ctx' : RcCtx}
    (ha : ctx.applyArgs as bs = .ok ctx') :
    CleanVars ctx' ∧ (ctx'.vars.map RcVar.id).Nodup := by
  induction as generalizing ctx bs with
  | nil =>
    cases bs with
    | nil => simp [RcCtx.applyArgs, pure] at ha; cases ha; exact ⟨hc, hnd⟩
    | cons _ _ => simp [RcCtx.applyArgs] at ha
  | cons a as ih =>
    cases bs with
    | nil => simp [RcCtx.applyArgs] at ha
    | cons b bs =>
      simp only [RcCtx.applyArgs, bind, Except.bind] at ha
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte] at ha
        cases hcarg : ctx.checkArgLive a with
        | error e => simp [hcarg] at ha
        | ok u =>
          simp only [hcarg] at ha
          exact ih hnd hc bs ha
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at ha
        cases hcarg : ctx.consumeArg a with
        | error e => simp [hcarg] at ha
        | ok ctx1 =>
          simp only [hcarg] at ha
          have ⟨hc1, hnd1⟩ : CleanVars ctx1 ∧ (ctx1.vars.map RcVar.id).Nodup := by
            cases a with
            | erased => simp [RcCtx.consumeArg, pure] at hcarg; cases hcarg; exact ⟨hc, hnd⟩
            | var id =>
              exact ⟨cleanVars_consumeVar hnd hc hcarg, consumeVar_nodup hnd hcarg⟩
          exact ih hnd1 hc1 bs ha
theorem cleanVars_bindParams {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hc : CleanVars ctx) (ps : List LcParam) :
    CleanVars (ctx.bindParams ps) ∧ ((ctx.bindParams ps).vars.map RcVar.id).Nodup := by
  induction ps generalizing ctx with
  | nil => exact ⟨hc, hnd⟩
  | cons p ps ih =>
    simp only [RcCtx.bindParams, List.foldl_cons]
    by_cases hb : p.borrow = true
    · simp only [hb, ↓reduceIte]
      exact ih (ctx.put_nodup hnd _) (cleanVars_bindBorrowed hnd hc p.id p.ty none false)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih (ctx.put_nodup hnd _) (cleanVars_bindOwned hnd hc p.id p.ty false false)
theorem entryRcFrame_clean (d : LcDecl) :
    CleanVars ((RcCtx.mk [] []).bindParams d.params) ∧
    (((RcCtx.mk [] []).bindParams d.params).vars.map RcVar.id).Nodup :=
  cleanVars_bindParams (by simp : (List.map RcVar.id (RcCtx.mk [] []).vars).Nodup)
    (fun _ h => by cases h) d.params
private theorem filter_eq_self_of {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = true) → xs.filter p = xs
  | [], _ => rfl
  | x :: xs, hp => by
    simp only [List.filter_cons, hp x List.mem_cons_self, ↓reduceIte]
    exact congrArg (x :: ·) (filter_eq_self_of p xs fun y hy => hp y (List.mem_cons_of_mem _ hy))
theorem localHandlesExcept_fresh_perm {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    {envH : HValEnv} {x : Nat} (hfr : binderFreshOwned ctx x = true) :
    (localHandlesExcept ctx envH x).Perm (localHandles ctx envH) := by
  cases hgx : ctx.get? x with
  | some u =>
    have ⟨hum, huid⟩ := RcCtx.get?_mem hgx
    have hperm := localHandles_perm_filter hnd envH u hum
    rw [huid] at hperm
    rw [binderFresh_varHandles_empty hnd hfr u hum huid, List.nil_append] at hperm
    exact hperm.symm
  | none =>
    have hflt : ctx.vars.filter (fun v => v.id != x) = ctx.vars := by
      apply filter_eq_self_of
      intro v hv
      simp only [bne_iff_ne, ne_eq]
      intro rfl
      exact absurd ((RcCtx.mem_get?_iff hnd).mpr hv) (by rw [hgx]; simp)
    unfold localHandlesExcept localHandles; rw [hflt]
theorem localHandlesExcept_put_zero_count {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    {envH envH' : HValEnv} {v : RcVar} (hfr : binderFreshOwned ctx v.id = true)
    (hother : ∀ y, y ≠ v.id → envH' y = envH y) (hv0 : varHandles envH' v = [])
    {s : Nat} (hne : s ≠ v.id) {u : RcVar} (hu : u ∈ ctx.vars) (hus : u.id = s) (a : BitVec 64) :
    (localHandlesExcept (ctx.put v) envH' s).count a =
      (localHandlesExcept ctx envH s).count a := by
  have hnd' := ctx.put_nodup hnd v
  have hu' : u ∈ (ctx.put v).vars := (RcCtx.put_mem_iff hnd).mpr (Or.inr ⟨hu, hus ▸ hne⟩)
  have hp1 := localHandles_put_perm hnd envH' v
  rw [hv0, List.nil_append, localHandlesExcept_congr_env v.id hother] at hp1
  have hp2 := hp1.trans (localHandlesExcept_fresh_perm hnd hfr)
  have hpL := localHandles_perm_filter hnd' envH' u hu'
  have hpR := localHandles_perm_filter hnd envH u hu
  rw [hus] at hpL hpR
  have hvu : varHandles envH' u = varHandles envH u :=
    varHandles_subset_eq (hother u.id (hus ▸ hne)).symm
  have hcEq := hp2.count_eq a
  have hcL := hpL.count_eq a
  have hcR := hpR.count_eq a
  rw [hvu, List.count_append] at hcL
  rw [List.count_append] at hcR
  omega
theorem rcInvWith_put_fresh {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    (hinv : RcInvWith ct rt rf σ) (hclean : CleanVars rf.ctx)
    {x : Nat} (hfr : binderFreshOwned rf.ctx x = true)
    {vx : RcVar} (hxid : vx.id = x) (hcv : CleanVar vx)
    {pv : PVal} {w : Word} {ghostH' : List (BitVec 64)} (hc' : HeapClean rt σ')
    (hpres : ∀ o ∈ σ.objs, o.Wf → ∃ o' ∈ σ'.objs, ObjDataEq o o' ∧ o'.rc = o.rc)
    (hvarX : VarInvWith ct vx { ctx := rf.ctx.put vx, envP := rf.envP.set x pv
                                envH := rf.envH.set x vx.ty w, extH := rf.extH,
                                ghostH := ghostH' } σ'.objs)
    (hhs : HandlesRcSound (varHandles (rf.envH.set x vx.ty w) vx ++
             localHandles rf.ctx rf.envH ++ rf.extH ++ ghostH') σ'.objs)
    (hback : ∀ bv, Backed σ.objs (frameHandles rf) bv →
      Backed σ'.objs (frameHandles { ctx := rf.ctx.put vx, envP := rf.envP.set x pv
                                     envH := rf.envH.set x vx.ty w
                                     extH := rf.extH, ghostH := ghostH' }) bv)
    (hbackExt : ∀ bv, Backed σ.objs (rf.extH ++ rf.ghostH) bv →
      Backed σ'.objs (rf.extH ++ ghostH') bv)
    (hsh : SharedPredInv { ctx := rf.ctx.put vx, envP := rf.envP.set x pv
                           envH := rf.envH.set x vx.ty w, extH := rf.extH, ghostH := ghostH' }
             σ'.objs) :
    let rf' : RcFrame :=
      { ctx := rf.ctx.put vx, envP := rf.envP.set x pv, envH := rf.envH.set x vx.ty w
        extH := rf.extH, ghostH := ghostH' }
    RcInvWith ct rt rf' σ' ∧ CleanVars rf'.ctx := by
  rw [rcInvWith_iff] at hinv
  rcases hinv with ⟨hc, hnd, _, hvars, _⟩
  let rf' : RcFrame :=
    { ctx := rf.ctx.put vx, envP := rf.envP.set x pv, envH := rf.envH.set x vx.ty w
      extH := rf.extH, ghostH := ghostH' }
  have hotherP : ∀ y, y ≠ x → rf'.envP y = rf.envP y := fun y hy => by
    simp [rf', PValEnv.set, hy]
  have hotherH : ∀ y, y ≠ x → rf'.envH y = rf.envH y := fun y hy => by
    simp [rf', HValEnv.set, hy]
  have hpar : ∀ u ∈ rf.ctx.vars, u.parent? ≠ some x := by
    have ha := hfr
    simp only [binderFreshOwned, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at ha
    exact ha.1.1
  have hnd' := rf.ctx.put_nodup hnd vx
  have hpermH : (frameHandles rf').Perm
      (varHandles rf'.envH vx ++ localHandles rf.ctx rf.envH ++ rf.extH ++ ghostH') := by
    unfold frameHandles
    have hp := localHandles_put_perm hnd rf'.envH vx
    rw [hxid, localHandlesExcept_congr_env x hotherH] at hp
    have hp2 := hp.trans ((localHandlesExcept_fresh_perm hnd hfr).append_left _)
    have hp3 := (hp2.append_right rf.extH).append_right ghostH'
    simpa [List.append_assoc] using hp3
  refine ⟨rcInvWith_iff.mpr ⟨hc', hnd', handlesRcSound_of_perm hpermH.symm hhs, ?_, hsh⟩,
    cleanVars_put hnd hclean hcv⟩
  intro u hu
  rw [varInvWith_iff]
  intro hlive
  rcases (RcCtx.put_mem_iff hnd).mp hu with rfl | ⟨hum, hne⟩
  · exact (varInvWith_iff.mp hvarX) hlive
  · rw [hxid] at hne
    obtain ⟨pu, wu, hpu, hwu, hrep, hnon⟩ := (varInvWith_iff.mp (hvars u hum)) hlive
    have hrep' : ValRepWith ct u.ty pu wu σ'.objs :=
      valRepWith_mono_pred (P := fun _ => True)
        (fun o ho hwo _ => let ⟨o', ho', hd, _⟩ := hpres o ho hwo; ⟨o', ho', hd⟩)
        (fun _ _ _ _ _ _ _ => trivial) hrep (fun _ _ _ _ => trivial)
    refine ⟨pu, wu, (hotherP u.id hne).trans hpu, (hotherH u.id hne).trans hwu, hrep', ?_⟩
    intro hns
    obtain ⟨bv, hwbv, hno, hpers, hexcl, hbr⟩ := hnon hns
    refine ⟨bv, hwbv, hno, ?_, ?_, ?_⟩
    · intro hp bv0
      obtain ⟨o, ho, hoa, h0⟩ := hpers hp bv0
      obtain ⟨o', ho', hd, hrc⟩ := hpres o ho (hc.1.2.1 o ho)
      exact ⟨o', ho', hd.1.trans hoa, hrc.symm ▸ h0⟩
    · intro he
      obtain ⟨he1, he2, he3, he4⟩ := hexcl he
      refine ⟨he1, he2, he3, fun bv0 => ?_⟩
      obtain ⟨o, ho, hoa, h1⟩ := he4 bv0
      obtain ⟨o', ho', hd, hrc⟩ := hpres o ho (hc.1.2.1 o ho)
      exact ⟨o', ho', hd.1.trans hoa, hrc.symm ▸ h1⟩
    · intro hno0 hp0 hb0 bv0
      obtain ⟨hb1, hb2⟩ := hbr hno0 hp0 hb0 bv0
      refine ⟨hback bv hb1, ?_⟩
      cases hpar_u : u.parent? with
      | none => rw [hpar_u] at hb2; exact hbackExt bv hb2
      | some p =>
        rw [hpar_u] at hb2
        obtain ⟨pv', hpvm, hpvid, hpv1, hpv2, hpv3, hpback⟩ := hb2
        have hpne : pv'.id ≠ x := by rw [hpvid]; intro rfl; exact hpar u hum hpar_u
        have hpx : p ≠ x := hpvid ▸ hpne
        refine ⟨pv', (RcCtx.put_mem_iff hnd).mpr (Or.inr ⟨hpvm, hxid.symm ▸ hpne⟩),
          hpvid, hpv1, hpv2, hpv3, ?_⟩
        dsimp only
        rw [show rf.envH.set x vx.ty w p = rf.envH p from hotherH p hpx]
        rcases hpback with ⟨o, ho, hoa, hrc0⟩ | ⟨r, hr, hreach⟩
        · obtain ⟨o', ho', hd, hrc⟩ := hpres o ho (hc.1.2.1 o ho)
          exact Or.inl ⟨o', ho', hd.1.trans hoa, hrc.symm ▸ hrc0⟩
        · rcases List.mem_append.mp hr with hhead | htail
          · have hpres' : ∀ o ∈ σ.objs, o.Wf → True →
                ∃ o' ∈ σ'.objs, o'.addr = o.addr ∧ o'.rc = o.rc ∧ o'.childFields = o.childFields :=
              fun o ho hwo _ => let ⟨o', ho', hd, hrc⟩ := hpres o ho hwo;
                ⟨o', ho', hd.1, hrc, objDataEq_childFields hd⟩
            have hr' := (nonPersistReach_mono_pred hpres' (fun _ _ _ _ _ _ _ => trivial)
              hc.1.2.1 trivial hreach).1
            exact Or.inr ⟨r, List.mem_append.mpr (Or.inl hhead), hr'⟩
          · have hbe : Backed σ.objs (rf.extH ++ rf.ghostH) bv := Or.inr ⟨r, htail, hreach⟩
            exact backed_mono_roots
              (fun z hz => List.mem_append.mpr (Or.inr hz)) (hbackExt bv hbe)
theorem rcInv_put_fresh {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    {x : Nat} (hfr : binderFreshOwned rf.ctx x = true)
    {vx : RcVar} (hxid : vx.id = x) (hcv : CleanVar vx)
    {pv : PVal} {w : Word} {ghostH' : List (BitVec 64)} (hc' : HeapClean rt σ')
    (hpres : ∀ o ∈ σ.objs, o.Wf → ∃ o' ∈ σ'.objs, ObjDataEq o o' ∧ o'.rc = o.rc)
    (hvarX : VarInv vx { ctx := rf.ctx.put vx, envP := rf.envP.set x pv
                         envH := rf.envH.set x vx.ty w, extH := rf.extH, ghostH := ghostH' }
               σ'.objs)
    (hhs : HandlesRcSound (varHandles (rf.envH.set x vx.ty w) vx ++
             localHandles rf.ctx rf.envH ++ rf.extH ++ ghostH') σ'.objs)
    (hback : ∀ bv, Backed σ.objs (frameHandles rf) bv →
      Backed σ'.objs (frameHandles { ctx := rf.ctx.put vx, envP := rf.envP.set x pv
                                     envH := rf.envH.set x vx.ty w
                                     extH := rf.extH, ghostH := ghostH' }) bv)
    (hbackExt : ∀ bv, Backed σ.objs (rf.extH ++ rf.ghostH) bv →
      Backed σ'.objs (rf.extH ++ ghostH') bv)
    (hsh : SharedPredInv { ctx := rf.ctx.put vx, envP := rf.envP.set x pv
                           envH := rf.envH.set x vx.ty w, extH := rf.extH, ghostH := ghostH' }
             σ'.objs) :
    let rf' : RcFrame :=
      { ctx := rf.ctx.put vx, envP := rf.envP.set x pv, envH := rf.envH.set x vx.ty w
        extH := rf.extH, ghostH := ghostH' }
    RcInv rt rf' σ' ∧ CleanVars rf'.ctx :=
  rcInvWith_put_fresh (ct := []) hinv hclean hfr hxid hcv hc' hpres hvarX hhs hback hbackExt hsh
theorem sharedPredInv_put_zero {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) {vx : RcVar} {x : Nat} (hxid : vx.id = x)
    (hfr : binderFreshOwned rf.ctx x = true) {pv : PVal} {w : Word}
    (hv0 : varHandles (rf.envH.set x vx.ty w) vx = []) :
    let rf' : RcFrame :=
      { ctx := rf.ctx.put vx, envP := rf.envP.set x pv, envH := rf.envH.set x vx.ty w
        extH := rf.extH, ghostH := rf.ghostH }
    ∀ p ∈ rf.ctx.sharedPreds, ∀ vb vx',
      rf'.ctx.get? p.1 = some vb → rf'.ctx.get? p.2 = some vx' →
      vb.isLive = true → vx'.noRc = false → vx'.persistent = false →
      (((rf'.envP p.1).bind PVal.tag? = some 0 →
        ∃ bv : BitVec 64, rf'.envH p.2 = some (vx'.ty, Word.i64 bv) ∧ (bv &&& 1#64) = 0#64 ∧
        (0 < vx'.owned → nonPersistRefs σ.objs bv +
          (localHandlesExcept rf'.ctx rf'.envH p.2 ++ rf'.extH ++ rf'.ghostH).count bv = 0 ∧
          ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc.toNat = vx'.owned)) ∧
       ((rf'.envP p.1).bind PVal.tag? = some 1 → 0 < vx'.owned →
        ∃ bv : BitVec 64, rf'.envH p.2 = some (vx'.ty, Word.i64 bv) ∧ (bv &&& 1#64) = 0#64 ∧
          ∃ o ∈ σ.objs, o.addr = bv ∧ (o.rc = 0#32 ∨ vx'.owned < o.rc.toNat))) := by
  intro rf' p hp vb vx' hg1 hg2 hbl hno hps
  have hsh := hinv.2.2.2.2 p hp
  have hpreds : p.1 ≠ x ∧ p.2 ≠ x := by
    have ha := hfr
    simp only [binderFreshOwned, Bool.and_eq_true, List.all_eq_true] at ha
    have hpx := ha.1.2 p hp
    simp only [bne_iff_ne] at hpx
    exact hpx
  have hg1' : rf.ctx.get? p.1 = some vb := by
    have he := RcCtx.put_get? hinv.2.1 vx p.1
    rw [hxid, beq_false_of_ne hpreds.1] at he; exact he.symm.trans hg1
  have hg2' : rf.ctx.get? p.2 = some vx' := by
    have he := RcCtx.put_get? hinv.2.1 vx p.2
    rw [hxid, beq_false_of_ne hpreds.2] at he; exact he.symm.trans hg2
  have hep : rf'.envP p.1 = rf.envP p.1 := by simp [rf', PValEnv.set, hpreds.1]
  have heh : rf'.envH p.2 = rf.envH p.2 := by simp [rf', HValEnv.set, hpreds.2]
  have hotherH : ∀ y, y ≠ x → rf'.envH y = rf.envH y := fun y hy => by
    simp [rf', HValEnv.set, hy]
  have hcnt : ∀ bv, (localHandlesExcept rf'.ctx rf'.envH p.2 ++ rf'.extH ++ rf'.ghostH).count bv =
      (localHandlesExcept rf.ctx rf.envH p.2 ++ rf.extH ++ rf.ghostH).count bv := by
    intro bv
    obtain ⟨hm, hid⟩ := RcCtx.get?_mem hg2'
    have hc := localHandlesExcept_put_zero_count hinv.2.1 (hxid.symm ▸ hfr)
      (hxid.symm ▸ hotherH) hv0 (hxid.symm ▸ hpreds.2) hm hid bv
    simp only [List.count_append, rf'] at hc ⊢; omega
  obtain ⟨h0, h1⟩ := hsh vb vx' hg1' hg2' hbl hno hps
  constructor
  · intro hp0
    obtain ⟨bv, hev, hb0, hpos⟩ := h0 (hep ▸ hp0)
    refine ⟨bv, heh.trans hev, hb0, fun hown => ?_⟩
    obtain ⟨hz, hobj⟩ := hpos hown
    rw [hcnt bv]
    exact ⟨hz, hobj⟩
  · intro hp1 hown
    obtain ⟨bv, hev, hb0, hobj⟩ := h1 (hep ▸ hp1) hown
    exact ⟨bv, heh.trans hev, hb0, hobj⟩
/-- Canonical closure table `(name, (funId, arity))` of `m` aligned with `Lower1.cloTargets`. -/
@[expose] def modCloTab (m : LcModule) : CloTab :=
  (m.papTargets.zip (List.range m.papTargets.length)).filterMap fun (f, i) =>
    match m.decls.find? (·.name == f) with
    | some d =>
      if !d.retTy.isScalar && d.params.all (fun p => !p.ty.isScalar) &&
         decide (0 < d.params.length) && decide (d.params.length ≤ 8188) then
        some (f, (i, d.params.length))
      else none
    | none => none
/-- Higher-order `LcVal` compliance extending `perceusValWf` with `.pap` and `.ap`. -/
@[expose] def perceusHoValWf (env : RcModEnv) (ct : CloTab) (ctx : RcCtx) (x : Nat) (ty : LcTy)
    (v : LcVal) : Bool :=
  match v with
  | .pap f as =>
    binderFreshOwned ctx x && ty.needsRc &&
    (match ct.lookup f, env.decls.find? (·.1 == f) with
    | some (_, arity), some (_, _, pts, _, _) =>
      pts.length == arity && decide (as.length < arity) && decide (arity ≤ 8188)
    | _, _ => false) &&
    argsNonScalar ctx as && argsNoSharedTarget ctx as (List.replicate as.length false)
  | .ap f as =>
    let allArgs := LcArg.var f :: as
    let borrows := List.replicate (1 + as.length) false
    binderFreshOwned ctx x && (ty == .tobject) &&
    decide (!as.isEmpty) && decide (1 + as.length ≤ regArgs + rtExtraSlots) &&
    argsNonScalar ctx allArgs && argsNoSharedTarget ctx allArgs borrows &&
    (match ctx.applyArgs allArgs borrows with
    | .ok ctx1 =>
      ctx1.vars.all fun u => !u.excl || allArgs.all fun a => match a with
        | .erased => true
        | .var z => match ctx.get? z with
          | some vz => vz.parent? != some u.id && !(vz.ty.isScalar && vz.ty.width == 64)
          | none => true
    | .error _ => false) &&
    (ctx.sharedPreds.all fun (b, tgt) =>
      match ctx.get? b, ctx.get? tgt with
      | some vb, some vt =>
        if !vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 then true
        else vt.excl && allArgs.all (· != .var tgt)
      | _, _ => true)
  | _ => perceusValWf env ctx x ty v
mutual
/-- Higher-order Tier-H syntactic compliance check on `LcCode` permitting `.pap` and `.ap`. -/
@[expose] def perceusHoCodeWf (env : RcModEnv) (ct : CloTab) (retTy : LcTy)
    (jps : List RcJpInfo) (ctx : RcCtx) (sm : List (Nat × Nat × List Bool)) : LcCode → Bool
  | .let_ x ty v k =>
    perceusHoValWf env ct ctx x ty v && valScalarWfHo sm ty v &&
    match checkVal env ctx x ty v with
    | .ok ctx' =>
      let sm' := match v with
        | .ctor ci _ => ctorBindMask x ci sm
        | _ => sm.filter (·.1 != x)
      perceusHoCodeWf env ct retTy jps ctx' sm' k
    | .error _ => false
  | .jp j ps body k =>
    let jInfo : RcJpInfo := { id := j, params := ps, scopeIds := ctx.vars.map (·.id) }
    let baseCtx := jpBaseCtx env retTy jps ctx j ps k
    jps.all (·.id != j) && (ps.map (·.id)).Nodup &&
    ps.all (fun p => binderFreshOwned baseCtx p.id) &&
    baseCtx.vars.all (fun v => !v.isLive || isVarScalarInit sm v.id) &&
    jpLiveNoMut j ((baseCtx.vars.filter (·.isLive)).map (·.id)) [] k &&
    perceusHoCodeWf env ct retTy (jInfo :: jps) ctx sm k &&
    perceusHoCodeWf env ct retTy jps (baseCtx.bindParams ps) [] body
  | .jmp j as => perceusCodeWf env retTy jps ctx sm (.jmp j as)
  | .cases x alts =>
    match ctx.get? x with
    | none => false
    | some vx =>
      perceusHoAltsWf env ct retTy jps ctx sm x vx.ty
        ((ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) alts
  | .ret a => perceusCodeWf env retTy jps ctx sm (.ret a)
  | .unreach => true
  | .oset x _ y k =>
    argScalarInit sm y &&
    (match ctx.get? x, y with
    | some vx, .var yid =>
      !vx.ty.isScalar && vx.ty != .tagged &&
      match ctx.get? yid with
      | some vy => !vy.ty.isScalar && (ctx.sharedPreds.all fun (_, tgt) => tgt != yid)
      | none => false
    | some vx, .erased => !vx.ty.isScalar && vx.ty != .tagged
    | _, _ => false) &&
    match ctx.consumeArg y with
    | .ok ctx1 => perceusHoCodeWf env ct retTy jps ctx1 sm k | .error _ => false
  | .uset x i y k =>
    scalarSlotInBounds sm x i 0 8 && isVarScalarInit sm y &&
    (match ctx.get? x, ctx.get? y with
    | some vx, some vy =>
      !vx.ty.isScalar && vx.ty != .tagged && vy.ty.isScalar && vy.ty.width == 64
    | _, _ => false) && perceusHoCodeWf env ct retTy jps ctx (initScalarBytes sm x i 0 8) k
  | .sset x n off y ty k =>
    ty.isScalar && scalarSlotInBounds sm x n off ty.toTTy.bytes && isVarScalarInit sm y &&
    (match ctx.get? x, ctx.get? y with
    | some vx, some vy =>
      !vx.ty.isScalar && vx.ty != .tagged && vy.ty.isScalar && vy.ty.width == ty.width
    | _, _ => false) &&
    perceusHoCodeWf env ct retTy jps ctx (initScalarBytes sm x n off ty.toTTy.bytes) k
  | .setTag x cidx k =>
    decide (cidx ≤ 244) &&
    (match ctx.get? x with | some vx => !vx.ty.isScalar && vx.ty != .tagged | none => false) &&
    perceusHoCodeWf env ct retTy jps ctx sm k
  | .inc x n chk k =>
    isVarScalarInit sm x &&
    match ctx.get? x with
    | none => false
    | some v =>
      v.isLive && (v.ty.width == 64) && (v.ty == .tobject → chk) &&
      if v.noRc || v.persistent || n == 0 then perceusHoCodeWf env ct retTy jps ctx sm k
      else (0 < v.owned || ctx.sharedPreds.all (·.2 != x)) &&
        perceusHoCodeWf env ct retTy jps
          (ctx.put { v with owned := v.owned + n, excl := false }) sm k
  | .dec x n chk k =>
    match ctx.get? x with
    | none => false
    | some v =>
      v.isLive && (v.ty.width == 64) && (v.ty == .tobject → chk) &&
      (v.noRc || v.persistent || n == 0 || decide (n < v.owned) ||
        ctx.sharedPreds.all fun (b, tgt) => match ctx.get? b, ctx.get? tgt with
          | some vb, some vt =>
            !vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 || tgt == x || vt.excl
          | _, _ => true) &&
      match ctx.consumeVar x n with
      | .ok ctx1 => perceusHoCodeWf env ct retTy jps ctx1 sm k | .error _ => false
  | .del x k =>
    match ctx.consumeVar x with
    | .ok ctx1 => perceusHoCodeWf env ct retTy jps ctx1 (sm.filter (·.1 != x)) k
    | .error _ => false
/-- Higher-order branch-wise Tier-H syntactic compliance check mirroring `perceusAltsWf`. -/
@[expose] def perceusHoAltsWf (env : RcModEnv) (ct : CloTab) (retTy : LcTy)
    (jps : List RcJpInfo) (ctx : RcCtx) (sm : List (Nat × Nat × List Bool))
    (scru : Nat) (scruTy : LcTy) (target? : Option Nat) : List (LcPat × LcCode) → Bool
  | [] => true
  | (pat, body) :: rest =>
    let patOk := match pat with
      | .ctor _ cname => scruTy == .object → !env.scalarCtors.contains cname | .dflt => true
    let ctx1 := match pat with
      | .ctor _ cname =>
        if env.scalarCtors.contains cname then ctx.markScalarBranch scru else ctx
      | .dflt => ctx
    let ctxBranch := match target?, pat with
      | some tgt, .ctor 0 _ => ctx1.markExcl tgt | _, _ => ctx1
    patOk && perceusHoCodeWf env ct retTy jps ctxBranch sm body &&
      perceusHoAltsWf env ct retTy jps ctx sm scru scruTy target? rest
end
/-- Higher-order module-level Tier-H syntactic compliance check. -/
@[expose] def perceusHoModWf (m : LcModule) : Bool :=
  let env := mkRcModEnv m
  let ct := modCloTab m
  (m.decls.map (·.name)).Nodup &&
  (m.papTargets.Nodup) &&
  m.papTargets.all (fun f => (ct.lookup f).isSome) &&
  m.decls.all fun d =>
    !isPrimName d.name &&
    !isReservedHoSym d.name &&
    (d.params.map (·.id)).Nodup &&
    perceusHoCodeWf env ct d.retTy [] ((RcCtx.mk [] []).bindParams d.params) [] d.body
/-- Compatibility of a pure `PVal` with a non-scalar parameter `LcTy` (`.object` vs `.tagged`). -/
@[expose] def paramPValCompat (ty : LcTy) (pv : PVal) : Prop :=
  (ty = .object → isTaggedPVal pv = false) ∧
  (ty = .tagged → isTaggedPVal pv = true)
/-- Elementwise non-scalar parameter compatibility for saturated closure targets. -/
@[expose] def paramsPValCompat : List LcParam → List PVal → Prop
  | [], [] => True
  | p :: ps, v :: vs => !p.ty.isScalar = true ∧ paramPValCompat p.ty v ∧ paramsPValCompat ps vs
  | _, _ => False
/-- Resource-aware closure application WP matching `PApply` and `Lower1.genApply`. -/
@[expose] def PRApply (m : LcModule) (ct : CloTab) (Δr : PResEnv)
    (fn : PVal) (args : List PVal) (rem wr rcr : Nat)
    (K : PResPost) (X : PResXPost) : Prop :=
  match fn with
  | .clo f arity fixed =>
    let missing := arity - fixed.length
    if args.isEmpty then K (.clo f arity fixed) rem wr rcr
    else if _h0 : missing = 0 then False
    else if _hlt : args.length < missing then
      let sz := 24 + 8 * (fixed.length + args.length)
      (∃ fid, ct.lookup f = some (fid, arity)) ∧ arity ≤ 8188 ∧
      sz ≤ rem ∧ 1 ≤ wr ∧ fixed.length ≤ rcr ∧
      K (.clo f arity (fixed ++ args)) (rem - sz) (wr - 1) (rcr - fixed.length)
    else if _heq : args.length = missing then
      ∃ d ∈ m.decls, d.name = f ∧ d.params.length = arity ∧ !d.retTy.isScalar = true ∧
        (∃ fid, ct.lookup f = some (fid, arity)) ∧ arity ≤ 8188 ∧
        fixed.length ≤ rcr ∧
        paramsPValCompat d.params (fixed ++ args) ∧
        ∃ P E, Δr f (fixed ++ args) rem wr (rcr - fixed.length) P E ∧
          (∀ r rem' wr' rcr', P r rem' wr' rcr' → K r rem' wr' rcr') ∧
          (∀ c rem' wr' rcr', E c rem' wr' rcr' → X c rem' wr' rcr')
    else
      ∃ d ∈ m.decls, d.name = f ∧ d.params.length = arity ∧ !d.retTy.isScalar = true ∧
        (∃ fid, ct.lookup f = some (fid, arity)) ∧ arity ≤ 8188 ∧
        fixed.length ≤ rcr ∧
        paramsPValCompat d.params (fixed ++ args.take missing) ∧
        ∃ P E, Δr f (fixed ++ args.take missing) rem wr (rcr - fixed.length) P E ∧
          (∀ r rem' wr' rcr', P r rem' wr' rcr' →
            PRApply m ct Δr r (args.drop missing) rem' wr' rcr' K X) ∧
          (∀ c rem' wr' rcr', E c rem' wr' rcr' → X c rem' wr' rcr')
  | _ => False
termination_by args.length
decreasing_by
  simp only [List.length_drop]
  omega
/-- Higher-order resource-checked `LcVal` weakest precondition extending `PRValWp` to
`.pap`/`.ap`. -/
@[expose] def PRValWpHo (m : LcModule) (env : RcModEnv) (ct : CloTab) (Δr : PResEnv)
    (ρ : PValEnv) (ty : LcTy) (v : LcVal) (rem wr rcr : Nat)
    (K : PResPost) (X : PResXPost) : Prop :=
  match v with
  | .pap f as =>
    match ct.lookup f, ρ.evalArgs as with
    | some (_, arity), some vs =>
      let sz := 24 + 8 * vs.length
      vs.length < arity ∧ arity ≤ 8188 ∧
      sz ≤ rem ∧ 1 ≤ wr ∧ K (.clo f arity vs) (rem - sz) (wr - 1) rcr
    | _, _ => False
  | .ap f as =>
    match ρ f, ρ.evalArgs as with
    | some fn, some vs => PRApply m ct Δr fn vs rem wr rcr K X
    | _, _ => False
  | _ => PRValWp env Δr ρ ty v rem wr rcr K X
mutual
/-- Higher-order pure resource-aware weakest precondition over `LcCode`. -/
@[expose] def PRWpHo (m : LcModule) (env : RcModEnv) (ct : CloTab) (retTy : LcTy)
    (Δr : PResEnv) (jps : List RcJpInfo) (ctx : RcCtx) (J : PResJEnv) (ρ : PValEnv)
    (rem wr rcr : Nat) (Q : PResPost) (X : PResXPost) : LcCode → Prop
  | .let_ x ty v k =>
    match checkVal env ctx x ty v with
    | .ok ctx' =>
      PRValWpHo m env ct Δr ρ ty v rem wr rcr
        (fun r rem' wr' rcr' =>
          PRWpHo m env ct retTy Δr jps ctx' J (ρ.set x r) rem' wr' rcr' Q X k) X
    | .error _ => False
  | .jp j ps body k =>
    let jInfo : RcJpInfo := { id := j, params := ps, scopeIds := ctx.vars.map (·.id) }
    let baseCtx := jpBaseCtx env retTy jps ctx j ps k
    ∀ Jj : List PVal → Nat → Nat → Nat → Prop,
      (∀ as rem' wr' rcr', as.length = ps.length →
        PRWpHo m env ct retTy Δr jps (baseCtx.bindParams ps) (J.set j Jj)
          (ρ.bindAll ps as) rem' wr' rcr' Q X body → Jj as rem' wr' rcr') →
      PRWpHo m env ct retTy Δr (jInfo :: jps) ctx (J.set j Jj) ρ rem wr rcr Q X k
  | .jmp j as =>
    match ρ.evalArgs as with
    | some vs => J j vs rem wr rcr
    | none => False
  | .cases x alts =>
    match ctx.get? x, (ρ x).bind PVal.tag?, ρ x with
    | some vx, some tag, some pv =>
      casesResSafe vx.ty pv ∧
      let target? := (ctx.sharedPreds.find? (·.1 == x)).map Prod.snd
      PRWpHoCtorAlts m env ct retTy Δr jps ctx x target? pv J ρ tag rem wr rcr Q X alts
        (PRWpHoDfltAlts m env ct retTy Δr jps ctx J ρ rem wr rcr Q X alts)
    | _, _, _ => False
  | .ret a =>
    match ρ.evalArg a with
    | some r => Q r rem wr rcr
    | none => False
  | .unreach => X panicUnreachable rem wr rcr
  | .oset x i y k =>
    match ρ x, ρ.evalArg y, ctx.consumeArg y with
    | some xv, some yv, .ok ctx1 =>
      match xv.setObj i yv with
      | some xv' => PRWpHo m env ct retTy Δr jps ctx1 J (ρ.set x xv') rem wr rcr Q X k
      | none => False
    | _, _, _ => False
  | .uset x i y k =>
    match ρ x, ρ y with
    | some xv, some yv =>
      match xv.setUsize i yv with
      | some xv' => PRWpHo m env ct retTy Δr jps ctx J (ρ.set x xv') rem wr rcr Q X k
      | none => False
    | _, _ => False
  | .sset x n off y ty k =>
    match ρ x, ρ y with
    | some xv, some yv =>
      match xv.setScalar n off ty yv with
      | some xv' => PRWpHo m env ct retTy Δr jps ctx J (ρ.set x xv') rem wr rcr Q X k
      | none => False
    | _, _ => False
  | .setTag x cidx k =>
    match (ρ x).bind (·.setTag cidx) with
    | some xv' => PRWpHo m env ct retTy Δr jps ctx J (ρ.set x xv') rem wr rcr Q X k
    | none => False
  | .inc x n _ k =>
    match ctx.get? x with
    | none => False
    | some v =>
      if v.noRc || v.persistent || n == 0 then
        PRWpHo m env ct retTy Δr jps ctx J ρ rem wr rcr Q X k
      else
        let v' := { v with owned := v.owned + n, excl := false }
        n ≤ rcr ∧ PRWpHo m env ct retTy Δr jps (ctx.put v') J ρ rem wr (rcr - n) Q X k
  | .dec x n _ k =>
    match ctx.consumeVar x n with
    | .ok ctx1 =>
      safeNonColdDec ctx ρ x n ∧ PRWpHo m env ct retTy Δr jps ctx1 J ρ rem wr rcr Q X k
    | .error _ => False
  | .del x k =>
    match ctx.consumeVar x with
    | .ok ctx1 => PRWpHo m env ct retTy Δr jps ctx1 J ρ rem wr rcr Q X k
    | .error _ => False
@[expose] def PRWpHoDfltAlts (m : LcModule) (env : RcModEnv) (ct : CloTab) (retTy : LcTy)
    (Δr : PResEnv) (jps : List RcJpInfo) (ctx : RcCtx) (J : PResJEnv) (ρ : PValEnv)
    (rem wr rcr : Nat) (Q : PResPost) (X : PResXPost) : List (LcPat × LcCode) → Prop
  | [] => False
  | (.dflt, b) :: _ => PRWpHo m env ct retTy Δr jps ctx J ρ rem wr rcr Q X b
  | (.ctor _ _, _) :: rest => PRWpHoDfltAlts m env ct retTy Δr jps ctx J ρ rem wr rcr Q X rest
@[expose] def PRWpHoCtorAlts (m : LcModule) (env : RcModEnv) (ct : CloTab) (retTy : LcTy)
    (Δr : PResEnv) (jps : List RcJpInfo) (ctx : RcCtx) (scru : Nat) (target? : Option Nat)
    (pv : PVal) (J : PResJEnv) (ρ : PValEnv) (tag rem wr rcr : Nat)
    (Q : PResPost) (X : PResXPost) : List (LcPat × LcCode) → Prop → Prop
  | [], kDflt => kDflt
  | (.ctor ci cname, b) :: rest, kDflt =>
    if ci = tag then
      let ctx1 := if env.scalarCtors.contains cname then ctx.markScalarBranch scru else ctx
      let ctxBranch := match target?, ci with
        | some tgt, 0 => ctx1.markExcl tgt
        | _, _ => ctx1
      (env.scalarCtors.contains cname = true → isTaggedPVal pv = true) ∧
        PRWpHo m env ct retTy Δr jps ctxBranch J ρ rem wr rcr Q X b
    else PRWpHoCtorAlts m env ct retTy Δr jps ctx scru target? pv J ρ tag rem wr rcr Q X rest kDflt
  | (.dflt, _) :: rest, kDflt =>
    PRWpHoCtorAlts m env ct retTy Δr jps ctx scru target? pv J ρ tag rem wr rcr Q X rest kDflt
end
/-- Higher-order non-indexed resource soundness for module `m` wrt `Δr`. -/
@[expose] def PResOkHo (Δr : PResEnv) (m : LcModule) : Prop :=
  let env := mkRcModEnv m
  let ct := modCloTab m
  ∀ d ∈ m.decls, ∀ as rem wr rcr Q X,
    as.length = d.params.length →
    Δr d.name as rem wr rcr Q X →
    PRWpHo m env ct d.retTy Δr [] ((RcCtx.mk [] []).bindParams d.params) PResJEnv.empty
      (PValEnv.empty.bindAll d.params as) rem wr rcr Q X d.body
/-- Higher-order measure-indexed resource soundness for module `m` wrt `Δr : Nat → PResEnv`. -/
@[expose] def PResOkHoIdx (Δr : Nat → PResEnv) (m : LcModule) : Prop :=
  let env := mkRcModEnv m
  let ct := modCloTab m
  (∀ k, PResEnv.le (Δr k) (Δr (k + 1))) ∧
  ∀ k, ∀ d ∈ m.decls, ∀ as rem wr rcr Q X,
    as.length = d.params.length →
    Δr k d.name as rem wr rcr Q X →
    PRWpHo m env ct d.retTy (match k with | 0 => PResEnv.bot | k' + 1 => Δr k')
      [] ((RcCtx.mk [] []).bindParams d.params) PResJEnv.empty
      (PValEnv.empty.bindAll d.params as) rem wr rcr Q X d.body
/-- Tier-H contract for `papSym f` (`LcVal.pap f as`, matching `Lower1.lowerPap`). -/
@[expose] def hPapSpec (ct : CloTab) (f : String) : HSpec :=
  fun ws σ Q _ =>
    ∃ (fid arity : Nat) (vs : List (BitVec 64)),
      ct.lookup f = some (fid, arity) ∧
      ws = vs.map Word.i64 ∧
      vs.length < arity ∧ arity ≤ 8188 ∧
      let sz := 24 + 8 * vs.length
      canAllocBytes σ.st sz ∧
      ∀ (p : BitVec 64) (st' : RtC0State),
        p ≠ 0#64 → p.toNat % 8 = 0 → (∀ o ∈ σ.objs, o.addr ≠ p) →
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → σ.st.rem - sz ≤ st'.rem →
        let newObj : LcnfObj :=
          { addr := p, rc := 1#32, csSz := sz, other := 0, tag := closureTag,
            funId := BitVec.ofNat 64 fid, arity := arity, fields := vs }
        Q (Word.i64 p) { σ with st := st', objs := newObj :: σ.objs }
/-- Tier-H contract for `applySym n` (`LcVal.ap f as` with `n = as.length`, matching
`Lower1.genApply n` + `Lower1.genCloThunk n`). -/
@[expose] def hApplyResSpec (m : LcModule) (ct : CloTab) (Δr : PResEnv) (n : Nat) : HSpec :=
  fun allWs σ Q X =>
    ∃ (rt : BitVec 64) (fn : PVal) (pvs : List PVal)
      (fbv : BitVec 64) (bvs extH : List (BitVec 64))
      (rem₀ wr₀ rcr₀ : Nat) (Pr : PResPost) (Er : PResXPost),
      1 ≤ n ∧ n + 1 ≤ regArgs + rtExtraSlots ∧
      pvs.length = n ∧ bvs.length = n ∧
      allWs = (fbv :: bvs).map Word.i64 ∧
      HeapClean rt σ ∧
      HandlesInHeap extH σ.objs ∧
      ResStateInv σ rem₀ wr₀ rcr₀ ∧
      ObjRepWith ct fn fbv σ.objs ∧
      objFieldsRepWith ct pvs bvs σ.objs ∧
      HandlesRcSound ((fbv :: bvs).filter (fun b => b &&& 1#64 == 0#64) ++ extH) σ.objs ∧
      PRApply m ct Δr fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
      (∀ r rw σ' rem' wr' rcr',
        Pr r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
        ValRepWith ct .tobject r rw σ'.objs →
        HandlesRcSound (retHandles .tobject rw ++ extH) σ'.objs →
        CallPreserve allWs extH σ σ' →
        Q rw σ') ∧
      (∀ c rem' wr' rcr' σ', Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ')
theorem hPapSpec_mono (ct : CloTab) (f : String) : (hPapSpec ct f).Mono := by
  intro ws σ Q₁ Q₂ _ _ hQ _ ⟨fid, arity, vs, hlu, hws, hlt, hmax, hcan, hk⟩
  exact ⟨fid, arity, vs, hlu, hws, hlt, hmax, hcan,
    fun p st' a1 a2 a3 a4 a5 a6 => hQ _ _ (hk p st' a1 a2 a3 a4 a5 a6)⟩
theorem PRApply_conseq {m : LcModule} {ct : CloTab} {Δ₁ Δ₂ : PResEnv}
    (hΔ : PResEnv.le Δ₁ Δ₂) : ∀ (fn : PVal) (args : List PVal) {rem wr rcr : Nat}
      {K₁ K₂ : PResPost} {X₁ X₂ : PResXPost},
      (∀ r rem' wr' rcr', K₁ r rem' wr' rcr' → K₂ r rem' wr' rcr') →
      (∀ c rem' wr' rcr', X₁ c rem' wr' rcr' → X₂ c rem' wr' rcr') →
      PRApply m ct Δ₁ fn args rem wr rcr K₁ X₁ →
      PRApply m ct Δ₂ fn args rem wr rcr K₂ X₂ := by
  intro fn args
  cases fn with
  | clo f arity fixed =>
    intro rem wr rcr K₁ K₂ X₁ X₂ hK hX h
    rw [PRApply.eq_1] at h ⊢
    dsimp only at h ⊢
    by_cases hemp : args.isEmpty = true
    · simp only [hemp, ↓reduceIte] at h ⊢; exact hK _ _ _ _ h
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h0 : arity - fixed.length = 0
      · simp [h0] at h
      · simp only [h0, ↓reduceDIte] at h ⊢
        by_cases hlt : args.length < arity - fixed.length
        · simp only [hlt, ↓reduceDIte] at h ⊢
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hK _ _ _ _ h.2.2.2.2.2⟩
        · simp only [hlt, ↓reduceDIte] at h ⊢
          by_cases heq : args.length = arity - fixed.length
          · simp only [heq, ↓reduceDIte] at h ⊢
            rcases h with ⟨d, hd, hnm, hlen, hns, hlu, hmax, hrcr, hcompat, P, E, hcall, hP, hE⟩
            exact ⟨d, hd, hnm, hlen, hns, hlu, hmax, hrcr, hcompat, P, E,
              hΔ _ _ _ _ _ _ _ hcall,
              fun r rem' wr' rcr' hp => hK _ _ _ _ (hP r rem' wr' rcr' hp),
              fun c rem' wr' rcr' he => hX _ _ _ _ (hE c rem' wr' rcr' he)⟩
          · simp only [heq, ↓reduceDIte] at h ⊢
            rcases h with ⟨d, hd, hnm, hlen, hns, hlu, hmax, hrcr, hcompat, P, E, hcall, hP, hE⟩
            refine ⟨d, hd, hnm, hlen, hns, hlu, hmax, hrcr, hcompat, P, E,
              hΔ _ _ _ _ _ _ _ hcall,
              fun r rem' wr' rcr' hp =>
                PRApply_conseq hΔ r (args.drop (arity - fixed.length)) hK hX
                  (hP r rem' wr' rcr' hp),
              fun c rem' wr' rcr' he => hX _ _ _ _ (hE c rem' wr' rcr' he)⟩
  | _ =>
    intro _ _ _ _ _ _ _ _ _ h
    simp [PRApply] at h
termination_by _ args => args.length
decreasing_by
  simp only [List.length_drop]
  omega
theorem hApplyResSpec_mono (m : LcModule) (ct : CloTab) (Δr : PResEnv) (n : Nat) :
    (hApplyResSpec m ct Δr n).Mono :=
  fun _ _ _ _ _ _ hQ hX h =>
    h.elim fun rt h => h.elim fun fn h => h.elim fun pvs h => h.elim fun fbv h =>
    h.elim fun bvs h => h.elim fun extH h => h.elim fun rem₀ h => h.elim fun wr₀ h =>
    h.elim fun rcr₀ h => h.elim fun Pr h => h.elim fun Er h =>
      ⟨rt, fn, pvs, fbv, bvs, extH, rem₀, wr₀, rcr₀, Pr, Er,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.1,
        fun r rw σ' rem' wr' rcr' a1 a2 a3 a4 a5 a6 =>
          hQ _ _ (h.2.2.2.2.2.2.2.2.2.2.2.2.1 r rw σ' rem' wr' rcr' a1 a2 a3 a4 a5 a6),
        fun c rem' wr' rcr' σ' he => hX _ _ (h.2.2.2.2.2.2.2.2.2.2.2.2.2 c rem' wr' rcr' σ' he)⟩
theorem hApplyResSpec_le {m : LcModule} {ct : CloTab} {Δ₁ Δ₂ : PResEnv}
    (hΔ : PResEnv.le Δ₁ Δ₂) (n : Nat) :
    HSpec.le (hApplyResSpec m ct Δ₁ n) (hApplyResSpec m ct Δ₂ n) :=
  fun _ _ _ _ h =>
    h.elim fun rt h => h.elim fun fn h => h.elim fun pvs h => h.elim fun fbv h =>
    h.elim fun bvs h => h.elim fun extH h => h.elim fun rem₀ h => h.elim fun wr₀ h =>
    h.elim fun rcr₀ h => h.elim fun Pr h => h.elim fun Er h =>
      ⟨rt, fn, pvs, fbv, bvs, extH, rem₀, wr₀, rcr₀, Pr, Er,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
        PRApply_conseq hΔ fn pvs (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          h.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
/-- Erase closures in `rf.envP` while preserving `ctx`, `envH`, `extH`, and `ghostH`. -/
@[expose] def eraseCloFrame (rf : RcFrame) : RcFrame := { rf with envP := eraseCloEnvP rf.envP }
theorem isTaggedPVal_eraseCloPVal (pv : PVal) :
    isTaggedPVal (eraseCloPVal pv) = isTaggedPVal pv := by
  cases pv with
  | ctor cidx fs sc =>
    cases fs <;> cases sc <;> rfl
  | _ => rfl
theorem casesResSafe_eraseCloPVal_iff {ty : LcTy} {pv : PVal} :
    casesResSafe ty (eraseCloPVal pv) ↔ casesResSafe ty pv := by
  cases pv <;> rfl
theorem handlesInHeap_eraseCloObj_iff {hs : List (BitVec 64)} {objs : List LcnfObj} :
    HandlesInHeap hs (objs.map eraseCloObj) ↔ HandlesInHeap hs objs := by
  simp only [HandlesInHeap, mem_eraseCloObj_addr_iff]
theorem nonPersistRefs_eraseCloObj (objs : List LcnfObj) (a : BitVec 64) :
    nonPersistRefs (objs.map eraseCloObj) a = nonPersistRefs objs a := by
  have aux : ∀ (l : List LcnfObj) (acc : Nat),
      List.foldl (fun acc p => if p.rc = 0#32 then acc else acc + List.count a p.childFields)
        acc (l.map eraseCloObj) =
      List.foldl (fun acc p => if p.rc = 0#32 then acc else acc + List.count a p.childFields)
        acc l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons o os ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, eraseCloObj_rc, eraseCloObj_childFields]
      exact ih _
  exact aux objs 0
theorem nonPersistReach_eraseCloObj_iff {objs : List LcnfObj} {r a : BitVec 64} :
    NonPersistReach (objs.map eraseCloObj) r a ↔ NonPersistReach objs r a := by
  constructor
  · intro h
    induction h with
    | refl h0 =>
      exact NonPersistReach.refl (mem_eraseCloObj_addr_rc_ne_iff.mp h0)
    | step _ hmem hv0 hnz ih =>
      rcases hmem with ⟨o', ho', ha, hcf⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'
      rw [eraseCloObj_addr] at ha
      rw [eraseCloObj_childFields] at hcf
      exact NonPersistReach.step ih ⟨o, ho, ha, hcf⟩ hv0 (mem_eraseCloObj_addr_rc_ne_iff.mp hnz)
  · intro h
    induction h with
    | refl h0 =>
      exact NonPersistReach.refl (mem_eraseCloObj_addr_rc_ne_iff.mpr h0)
    | step _ hmem hv0 hnz ih =>
      rcases hmem with ⟨o, ho, ha, hcf⟩
      exact NonPersistReach.step ih ⟨eraseCloObj o, List.mem_map_of_mem ho,
        (eraseCloObj_addr o).trans ha, (eraseCloObj_childFields o).symm ▸ hcf⟩ hv0
        (mem_eraseCloObj_addr_rc_ne_iff.mpr hnz)
theorem backed_eraseCloObj_iff {objs : List LcnfObj} {roots : List (BitVec 64)} {a : BitVec 64} :
    Backed (objs.map eraseCloObj) roots a ↔ Backed objs roots a := by
  simp only [Backed, mem_eraseCloObj_addr_rc_eq_iff, nonPersistReach_eraseCloObj_iff]
theorem handlesRcSound_eraseCloObj_iff {hs : List (BitVec 64)} {objs : List LcnfObj} :
    HandlesRcSound hs (objs.map eraseCloObj) ↔ HandlesRcSound hs objs := by
  constructor
  · rintro ⟨hpers, hcnt⟩; refine ⟨fun p hp hrc0 f hf hf0 => ?_, fun y hy hpos => ?_⟩
    · exact mem_eraseCloObj_addr_rc_eq_iff.mp (hpers (eraseCloObj p) (List.mem_map_of_mem hp)
        ((eraseCloObj_rc p).trans hrc0) f ((eraseCloObj_childFields p).symm ▸ hf) hf0)
    · have hc := hcnt (eraseCloObj y) (List.mem_map_of_mem hy) ((eraseCloObj_rc y).symm ▸ hpos)
      rwa [eraseCloObj_addr, eraseCloObj_rc, nonPersistRefs_eraseCloObj] at hc
  · rintro ⟨hpers, hcnt⟩; refine ⟨fun p' hp' hrc0 f hf hf0 => ?_, fun y' hy' hpos => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      rw [eraseCloObj_rc] at hrc0; rw [eraseCloObj_childFields] at hf
      exact mem_eraseCloObj_addr_rc_eq_iff.mpr (hpers p hp hrc0 f hf hf0)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'; rw [eraseCloObj_rc] at hpos
      rw [eraseCloObj_addr, eraseCloObj_rc, nonPersistRefs_eraseCloObj]; exact hcnt y hy hpos
theorem maxObjRc_eraseCloObj (objs : List LcnfObj) :
    maxObjRc (objs.map eraseCloObj) = maxObjRc objs := by
  have aux : ∀ (l : List LcnfObj) (acc : Nat),
      List.foldl (fun a o => Nat.max a o.rc.toNat) acc (l.map eraseCloObj) =
      List.foldl (fun a o => Nat.max a o.rc.toNat) acc l := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons o os ih => intro acc; simp only [List.map_cons, List.foldl_cons, eraseCloObj_rc, ih]
  exact aux objs 0
theorem resStateInv_eraseCloState_iff {σ : HState} {rem wr rcr : Nat} :
    ResStateInv (eraseCloState σ) rem wr rcr ↔ ResStateInv σ rem wr rcr := by
  simp only [ResStateInv, eraseCloState, List.length_map, maxObjRc_eraseCloObj]
theorem lcnfHeapClosed_eraseCloObj_iff {objs : List LcnfObj} :
    lcnfHeapClosed (objs.map eraseCloObj) ↔ lcnfHeapClosed objs := by
  refine ⟨fun hcl o ho f hf hf0 => mem_eraseCloObj_addr_iff.mp
    (hcl (eraseCloObj o) (List.mem_map_of_mem ho) f ((eraseCloObj_childFields o).symm ▸ hf) hf0),
    fun hcl o' ho' f hf hf0 => ?_⟩
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'; rw [eraseCloObj_childFields] at hf
  exact mem_eraseCloObj_addr_iff.mpr (hcl o ho f hf hf0)
theorem heapClean_eraseCloState {rt : BitVec 64} {σ : HState} (hc : HeapClean rt σ) :
    HeapClean rt (eraseCloState σ) := by
  refine ⟨⟨hc.1.1, ?_, lcnfHeapClosed_eraseCloObj_iff.mpr hc.1.2.2.1,
    by simpa [eraseCloState] using hc.1.2.2.2.1, ?_⟩,
    by dsimp only [eraseCloState]; rw [map_addr_eraseCloObj]; exact hc.2⟩
  · intro o' ho'; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'; exact eraseCloObj_wf (hc.1.2.1 o ho)
  · intro o' ho'; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'
    rw [eraseCloObj_rc]; exact hc.1.2.2.2.2 o ho
theorem sharedPredInv_eraseClo_iff {rf : RcFrame} {objs : List LcnfObj} :
    SharedPredInv (eraseCloFrame rf) (objs.map eraseCloObj) ↔ SharedPredInv rf objs := by
  have htag : ∀ id, (eraseCloEnvP rf.envP id).bind PVal.tag? = (rf.envP id).bind PVal.tag? :=
    fun id => by
      dsimp only [eraseCloEnvP]
      cases rf.envP id with | none => rfl | some pv => exact eraseCloPVal_tag? pv
  have h1 : ∀ a n, (∃ o' ∈ objs.map eraseCloObj, o'.addr = a ∧ o'.rc.toNat = n) ↔
      (∃ o ∈ objs, o.addr = a ∧ o.rc.toNat = n) := fun _ n =>
    mem_eraseCloObj_addr_rc_iff (P := fun r => r.toNat = n)
  have h2 : ∀ a n, (∃ o' ∈ objs.map eraseCloObj, o'.addr = a ∧ (o'.rc = 0#32 ∨ n < o'.rc.toNat)) ↔
      (∃ o ∈ objs, o.addr = a ∧ (o.rc = 0#32 ∨ n < o.rc.toNat)) := fun _ n =>
    mem_eraseCloObj_addr_rc_iff (P := fun r => r = 0#32 ∨ n < r.toNat)
  unfold SharedPredInv; dsimp only [eraseCloFrame]
  simp only [htag, nonPersistRefs_eraseCloObj, h1, h2]
theorem rcInv_erased_of_rcInvWith {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (h : RcInvWith ct rt rf σ) :
    RcInv rt (eraseCloFrame rf) (eraseCloState σ) := by
  rw [rcInvWith_iff] at h
  rcases h with ⟨hc, hnd, hhs, hvars, hsp⟩
  refine ⟨heapClean_eraseCloState hc, hnd, handlesRcSound_eraseCloObj_iff.mpr hhs, ?_,
    sharedPredInv_eraseClo_iff.mpr hsp⟩
  intro v hv hlive
  obtain ⟨pv, w, hP, hH, hvr, hnon⟩ := (varInvWith_iff.mp (hvars v hv)) hlive
  refine ⟨eraseCloPVal pv, w, by simp [eraseCloFrame, eraseCloEnvP, hP], hH,
    valRep_eraseClo hvr, fun hns => ?_⟩
  obtain ⟨bv, hwbv, hno, hpers, hexcl, hbr⟩ := hnon hns
  dsimp only [eraseCloState]
  refine ⟨bv, hwbv, hno,
    fun hp hb0 => mem_eraseCloObj_addr_rc_eq_iff.mpr (hpers hp hb0),
    fun he => let ⟨e1, e2, e3, e4⟩ := hexcl he;
      ⟨e1, e2, e3, fun hb0 => mem_eraseCloObj_addr_rc_eq_iff.mpr (e4 hb0)⟩,
    fun hno0 hp0 hb0 hbv0 => ?_⟩
  obtain ⟨hb1, hb2⟩ := hbr hno0 hp0 hb0 hbv0
  refine ⟨backed_eraseCloObj_iff.mpr hb1, ?_⟩
  cases hvp : v.parent? with
  | none => rw [hvp] at hb2; exact backed_eraseCloObj_iff.mpr hb2
  | some p =>
    rw [hvp] at hb2
    rcases hb2 with ⟨pv0, hpvm, hpvid, hp1, hp2, hp3, hpback⟩
    exact ⟨pv0, hpvm, hpvid, hp1, hp2, hp3, backed_eraseCloObj_iff.mpr hpback⟩
theorem rcInvWith_of_rcInv_erased {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hc : HeapClean rt σ) (her : RcInv rt (eraseCloFrame rf) (eraseCloState σ))
    (hrep : ∀ v ∈ rf.ctx.vars, v.isLive = true →
      ∃ pv w, rf.envP v.id = some pv ∧ rf.envH v.id = some (v.ty, w) ∧
        ValRepWith ct v.ty pv w σ.objs) :
    RcInvWith ct rt rf σ := by
  rcases her with ⟨_, hnd, hhs_e, hvars_e, hsp_e⟩
  refine rcInvWith_iff.mpr ⟨hc, hnd, handlesRcSound_eraseCloObj_iff.mp hhs_e, ?_,
    sharedPredInv_eraseClo_iff.mp hsp_e⟩
  intro v hv
  rw [varInvWith_iff]
  intro hlive
  obtain ⟨pv, w, hP, hH, hvr⟩ := hrep v hv hlive
  obtain ⟨_, w_e, _, hH_e, _, hnon_e⟩ := hvars_e v hv hlive
  change rf.envH v.id = some (v.ty, w_e) at hH_e
  rw [hH] at hH_e; cases hH_e
  refine ⟨pv, w, hP, hH, hvr, fun hns => ?_⟩
  obtain ⟨bv, hwbv, hno, hpers, hexcl, hbr⟩ := hnon_e hns
  dsimp only [eraseCloState] at hpers hexcl hbr
  refine ⟨bv, hwbv, hno,
    fun hp hb0 => mem_eraseCloObj_addr_rc_eq_iff.mp (hpers hp hb0),
    fun he => let ⟨e1, e2, e3, e4⟩ := hexcl he;
      ⟨e1, e2, e3, fun hb0 => mem_eraseCloObj_addr_rc_eq_iff.mp (e4 hb0)⟩,
    fun hno0 hp0 hb0 hbv0 => ?_⟩
  obtain ⟨hb1, hb2⟩ := hbr hno0 hp0 hb0 hbv0
  refine ⟨backed_eraseCloObj_iff.mp hb1, ?_⟩
  cases hvp : v.parent? with
  | none => rw [hvp] at hb2; exact backed_eraseCloObj_iff.mp hb2
  | some p =>
    rw [hvp] at hb2
    rcases hb2 with ⟨pv0, hpvm, hpvid, hp1, hp2, hp3, hpback⟩
    exact ⟨pv0, hpvm, hpvid, hp1, hp2, hp3, backed_eraseCloObj_iff.mp hpback⟩
theorem callPreserve_eraseCloState {as : List Word} {ext : List (BitVec 64)} {σ σ' : HState}
    (hwf : ∀ o ∈ σ.objs, o.Wf) (hc : CallPreserve as ext σ σ') :
    CallPreserve as ext (eraseCloState σ) (eraseCloState σ') := by
  have hpres : ∀ o_e ∈ (eraseCloState σ).objs, o_e.Wf →
      Backed (eraseCloState σ).objs ext o_e.addr →
      ∃ o_e' ∈ (eraseCloState σ').objs, ObjDataEq o_e o_e' ∧
        (o_e.rc = 0#32 → o_e'.rc = 0#32) ∧ (0 < o_e.rc.toInt → 0 < o_e'.rc.toInt) := by
    intro o_e ho_e _ hbk_e
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho_e
    rw [eraseCloObj_addr] at hbk_e
    have hbk : Backed σ.objs ext o.addr := backed_eraseCloObj_iff.mp hbk_e
    obtain ⟨o', ho', hd, h0, hpos⟩ := hc.1.2.2.2.1 o ho (hwf o ho) hbk
    refine ⟨eraseCloObj o', List.mem_map_of_mem ho', objDataEq_eraseCloObj hd, ?_, ?_⟩
    · rw [eraseCloObj_rc, eraseCloObj_rc]; exact h0
    · rw [eraseCloObj_rc, eraseCloObj_rc]; exact hpos
  refine ⟨⟨hc.1.1, hc.1.2.1, hc.1.2.2.1, hpres,
    fun a ha => backed_eraseCloObj_iff.mpr (hc.1.2.2.2.2 a (backed_eraseCloObj_iff.mp ha))⟩, ?_⟩
  intro o_e ho_e _ hmem hrc1 hnp0 hdisj
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho_e
  dsimp only [eraseCloState] at hnp0
  rw [eraseCloObj_addr] at hmem hnp0 hdisj
  rw [eraseCloObj_rc] at hrc1
  rw [nonPersistRefs_eraseCloObj] at hnp0
  obtain ⟨o', ho', hd, hrc1'⟩ := hc.2 o ho (hwf o ho) hmem hrc1 hnp0 hdisj
  exact ⟨eraseCloObj o', List.mem_map_of_mem ho', objDataEq_eraseCloObj hd,
    (eraseCloObj_rc o').trans hrc1'⟩
@[expose] def argNonScalarHo (ctx : RcCtx) (a : LcArg) : Bool :=
  match a with
  | .erased => true
  | .var x => match ctx.get? x with | some v => !v.ty.isScalar | none => false
@[expose] def argIsLiveHo (ctx : RcCtx) (a : LcArg) : Prop :=
  match a with | .erased => True | .var id => ∃ v, ctx.get? id = some v ∧ v.isLive = true
theorem evalArg_nonScalar_sim_ho {ct : CloTab} {rf : RcFrame} {objs : List LcnfObj}
    (hvars : ∀ v ∈ rf.ctx.vars, VarInvWith ct v rf objs) {a : LcArg} {pv : PVal}
    (hns : argNonScalarHo rf.ctx a = true) (hlive : argIsLiveHo rf.ctx a)
    (heval : rf.envP.evalArg a = some pv) : ∃ bv : BitVec 64,
      rf.envH.evalArgOwn a = some (Word.i64 bv) ∧
      rf.envH.evalArgAt a .tobject = some (Word.i64 bv) ∧
      ObjRepWith ct pv bv objs := by
  cases a with
  | erased =>
    simp only [PValEnv.evalArg, Option.some.injEq] at heval; subst heval
    exact ⟨1#64, rfl, rfl, rfl⟩
  | var id =>
    obtain ⟨u, hgu, hlu⟩ := hlive
    dsimp only [argNonScalarHo] at hns; rw [hgu] at hns
    have hns' : ¬u.ty.isScalar = true := by simpa using hns
    obtain ⟨pvu, wu, hpu, hwu, hrep, _⟩ := (varInvWith_iff.mp (hvars u (RcCtx.get?_mem hgu).1)) hlu
    rw [(RcCtx.get?_mem hgu).2] at hpu hwu
    simp only [PValEnv.evalArg, hpu, Option.some.injEq] at heval; subst heval
    rw [valRepWith_iff] at hrep
    simp only [Bool.eq_false_iff.mpr hns', Bool.false_eq_true, ↓reduceIte] at hrep
    rcases hrep with ⟨bv, rfl, hobj, _⟩
    exact ⟨bv, by simp [HValEnv.evalArgOwn, hwu],
      by simp [HValEnv.evalArgAt, hwu, Word.i64, LcTy.toTTy, LcTy.width], hobj⟩
theorem evalObjArgs_sim_ho {ct : CloTab} {rf : RcFrame} {objs : List LcnfObj}
    (hvars : ∀ v ∈ rf.ctx.vars, VarInvWith ct v rf objs)
    {as : List LcArg} (hns : argsNonScalar rf.ctx as = true)
    (hlive : ∀ a ∈ as, argIsLiveHo rf.ctx a)
    {pvs : List PVal} (heval : rf.envP.evalArgs as = some pvs) : ∃ bvs : List (BitVec 64),
      rf.envH.evalObjArgs as = some bvs ∧ rf.envH.evalArgsOwn as = some (bvs.map Word.i64) ∧
      objFieldsRepWith ct pvs bvs objs := by
  induction as generalizing pvs with
  | nil =>
    simp only [PValEnv.evalArgs, Option.some.injEq] at heval; subst heval
    exact ⟨[], rfl, rfl, trivial⟩
  | cons a as ih =>
    have hns_c : argNonScalarHo rf.ctx a = true ∧ argsNonScalar rf.ctx as = true := by
      simp only [argsNonScalar, List.all_cons, Bool.and_eq_true] at hns
      exact hns
    simp only [PValEnv.evalArgs] at heval
    cases h1 : rf.envP.evalArg a with
    | none => simp [h1] at heval
    | some pv =>
      cases h2 : rf.envP.evalArgs as with
      | none => simp [h1, h2] at heval
      | some pvs' =>
        simp only [h1, h2, Option.some.injEq] at heval; subst heval
        obtain ⟨bv, hown, hat, hobj⟩ :=
          evalArg_nonScalar_sim_ho hvars hns_c.1 (hlive a List.mem_cons_self) h1
        obtain ⟨bvs, hobjs, howns, hfr⟩ :=
          ih hns_c.2 (fun u hu => hlive u (List.mem_cons_of_mem _ hu)) h2
        refine ⟨bv :: bvs, ?_, ?_, ⟨hobj, hfr⟩⟩
        · simp [HValEnv.evalObjArgs, hat, hobjs, Word.toBV64?, Word.i64]
        · simp [HValEnv.evalArgsOwn, hown, howns]
/-- Tier-H specification induced by resource-aware Tier-P contract `Δr` on module `m`. -/
@[expose] def hOfPR (m : LcModule) (Δr : PResEnv) : HEnv :=
  fun fn as σ Q X =>
    ∃ rt d pvs extH ghostH rem₀ wr₀ rcr₀ Pr Er,
      d ∈ m.decls ∧
      d.name = fn ∧
      RcInv rt (entryRcFrame d pvs as extH ghostH) σ ∧
      HandlesInHeap (extH ++ ghostH) σ.objs ∧
      ResStateInv σ rem₀ wr₀ rcr₀ ∧
      pvs.length = d.params.length ∧
      Δr fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
      (∀ r rw σ' rem' wr' rcr',
        Pr r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
        ValRep d.retTy r rw σ'.objs →
        (¬d.retTy.isScalar = true → ¬d.retTy.needsRc = true →
          ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
        HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
        CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' → Q rw σ') ∧
      (∀ c rem' wr' rcr' σ', Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ')
/-- Measure-indexed resource-aware Tier-H environment induced by `Δr : Nat → PResEnv`. -/
@[expose] def hOfPRIdx (m : LcModule) (Δr : Nat → PResEnv) (k : Nat) : HEnv :=
  fun fn as σ Q X =>
    ∃ rt d pvs extH ghostH rem₀ wr₀ rcr₀ Pr Er,
      d ∈ m.decls ∧
      d.name = fn ∧
      RcInv rt (entryRcFrame d pvs as extH ghostH) σ ∧
      HandlesInHeap (extH ++ ghostH) σ.objs ∧
      ResStateInv σ rem₀ wr₀ rcr₀ ∧
      pvs.length = d.params.length ∧
      Δr k fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
      (∀ r rw σ' rem' wr' rcr',
        Pr r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
        ValRep d.retTy r rw σ'.objs →
        (¬d.retTy.isScalar = true → ¬d.retTy.needsRc = true →
          ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
        HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
        CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' → Q rw σ') ∧
      (∀ c rem' wr' rcr' σ', Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ')
/-- Monotonicity of `hOfPRIdx` along a monotone `PResEnv` family. -/
theorem hOfPRIdx_le {m : LcModule} {Δr : Nat → PResEnv}
    (hmono : ∀ k, (Δr k).le (Δr (k + 1))) :
    ∀ k, (hOfPRIdx m Δr k).le (hOfPRIdx m Δr (k + 1)) :=
  fun k _ _ _ _ _ h =>
    h.elim fun rt h => h.elim fun d h => h.elim fun pvs h => h.elim fun extH h =>
    h.elim fun ghostH h => h.elim fun rem₀ h => h.elim fun wr₀ h => h.elim fun rcr₀ h =>
    h.elim fun Pr h => h.elim fun Er h =>
      ⟨rt, d, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Pr, Er,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        hmono k _ _ _ _ _ _ _ h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
/-- Conjunction of pure Tier-P contract `Δp` and resource contract `Δr`. -/
@[expose] def combinedPRes (Δp : PEnv) (Δr : PResEnv) : PResEnv :=
  fun fn as rem wr rcr Q X =>
    ∃ Qp Xp Pr Er,
      Δp fn as Qp Xp ∧ Δr fn as rem wr rcr Pr Er ∧
      (∀ r rem' wr' rcr', Qp r → Pr r rem' wr' rcr' → Q r rem' wr' rcr') ∧
      (∀ c rem' wr' rcr', Xp c → Er c rem' wr' rcr' → X c rem' wr' rcr')
end
end LeanQbe.T.LeanLCNF.Sem
