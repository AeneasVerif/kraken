module

public import LeanQbe.T.Flat
public import LeanQbe.T.Legal

/-!
# Target-Neutral Fast-Path Legalization on `TFlat` (`LegalFlat`)

* `isDirectScalarTy`, `isDirectLegalOp`, `TFlat.isLegalDirect`: `O(N)` check recognizing source
  functions where every type, signature, memory access, and opcode passes through `Func.legal lt`
  unchanged (`0` PHOAS wrapper allocations).
* `legalTFlatExpr`, `legalTFlatBlocks`, `legalFlatGeneral`: direct first-order `TFlat` traversal
  into `Expr K KL` + `toTFlat` when `tf.isLegalDirect lt` is false (`0` `denoteFunc` polymorphic
  closures, `0` intermediate source `Expr` allocations).
* `legalFlat`: dispatches `O(N)` scalar identity fast-path when `lt.legalSig as = as`,
  `lt.legalSig rs = rs`, and `tf.isLegalDirect lt = true`, falling back directly to
  `legalFlatGeneral lt tf` otherwise.

Simulation proof (`legalFlat_eq`) lives in `LeanQbe.T.LegalFlatLemmas`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- True iff `t` is a single native scalar type invariant under `lt.legalTys` and `lt.widenWidth`
with positive bit width (rejecting `0`-width vectors/scalars and pairs). -/
@[expose] def isDirectScalarTy (lt : LegalTarget) : Ty → Bool
  | .bool => true
  | .bits n => 0 < n && n ∈ lt.bitWidths && lt.widenWidth n == n
  | .float f => f ∈ lt.floatFmts
  | .pair _ _ => false

/-- True iff `op.code` is emitted identically by `legalOp lt` without expansion, masking, sign
extension, pair splitting, or elimination (`copy` / self-cast / `bswap i8` / bool shifts). -/
@[expose] def isDirectLegalOp (lt : LegalTarget) : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .copy _ => false
  | _, _, .add t | _, _, .sub t | _, _, .mul t | _, _, .neg t
  | _, _, .shl t | _, _, .lshr t | _, _, .ashr t | _, _, .rotl t | _, _, .rotr t =>
    match t with
    | .bits n => isDirectScalarTy lt (.bits n)
    | _ => false
  | _, _, .and t | _, _, .or t | _, _, .xor t | _, _, .not t =>
    match t with
    | .bool => true
    | .bits n => isDirectScalarTy lt (.bits n)
    | .float f => lt.scalarFloatBitwise && isDirectScalarTy lt (.float f)
    | .pair _ _ => false
  | _, _, .ternlog t _ =>
    match t with
    | .bits n => lt.scalarTernlog && isDirectScalarTy lt (.bits n)
    | .float f => lt.scalarTernlog && lt.scalarFloatBitwise && isDirectScalarTy lt (.float f)
    | _ => false
  | _, _, .fshl n | _, _, .fshr n
  | _, _, .clz n | _, _, .cls n | _, _, .rbit n | _, _, .ctz n | _, _, .popcnt n
  | _, _, .ofBool n
  | _, _, .addc n | _, _, .subb n | _, _, .umulw n | _, _, .smulw n
  | _, _, .udiv n | _, _, .sdiv n | _, _, .urem n | _, _, .srem n
  | _, _, .udiv0 n | _, _, .sdiv0 n | _, _, .urem0 n | _, _, .srem0 n =>
    isDirectScalarTy lt (.bits n)
  | _, _, .bswap t =>
    match t with
    | .bits n => n != 8 && t.bswapOk && isDirectScalarTy lt (.bits n)
    | _ => false
  | _, _, .cmp _ t _ _ =>
    match t with
    | .bool => lt.boolCmp
    | .bits n => isDirectScalarTy lt (.bits n)
    | _ => false
  | _, _, .select t =>
    match t with
    | .bool => lt.boolSelect
    | .bits n => isDirectScalarTy lt (.bits n)
    | .float f => isDirectScalarTy lt (.float f)
    | _ => false
  | _, _, .zext m n | _, _, .sext m n =>
    m < n && isDirectScalarTy lt (.bits m) && isDirectScalarTy lt (.bits n)
  | _, _, .trunc m n =>
    n < m && isDirectScalarTy lt (.bits m) && isDirectScalarTy lt (.bits n)
  | _, _, .bitcast t u _ =>
    (match tyDecEq t u with | isTrue _ => false | isFalse _ => true) &&
      isDirectScalarTy lt t && isDirectScalarTy lt u
  | _, _, .fadd t | _, _, .fsub t | _, _, .fmul t | _, _, .fdiv t | _, _, .ffma t
  | _, _, .fsqrt t | _, _, .fneg t | _, _, .fabs t | _, _, .fcmp _ t _ _ =>
    match t with
    | .float f => isDirectScalarTy lt (.float f)
    | _ => false
  | _, _, .fptoui f n | _, _, .fptosi f n | _, _, .uitofp n f | _, _, .sitofp n f =>
    isDirectScalarTy lt (.float f) && isDirectScalarTy lt (.bits n)
  | _, _, .mkpair _ _ | _, _, .unpair _ _ | _, _, .blend _ _ _
  | _, _, .shufd _ _ | _, _, .shufb _ | _, _, .alignr _ _ | _, _, .blendw _ _
  | _, _, .sha256rnds2 | _, _, .sha256msg1 | _, _, .sha256msg2 => false
  | _, _, .fcvt f g =>
    isDirectScalarTy lt (.float f) && isDirectScalarTy lt (.float g)
  | _, _, .prefetch _ => lt.widenWidth 64 == 64
  | _, _, .declassify t => isDirectScalarTy lt t

mutual
/-- Structural `O(N)` check guaranteeing `Func.legal lt` acts as the identity on `tf`. -/
@[expose] def TFlat.isLegalDirect (lt : LegalTarget) {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => isDirectLegalOp lt op.code && k.isLegalDirect lt
  | .load t _ k => lt.widenWidth 64 == 64 && isDirectScalarTy lt t && k.isLegalDirect lt
  | .store (t := t) _ _ k =>
    lt.widenWidth 64 == 64 && isDirectScalarTy lt t && k.isLegalDirect lt
  | .call _ (as := as) bs _ k =>
    as.all (isDirectScalarTy lt) && bs.all (isDirectScalarTy lt) && k.isLegalDirect lt
  | .callTable _ _ _ _ _ => false
  | .jnz _ t e => t.isLegalDirect lt && e.isLegalDirect lt
  | .jump (ts := ts) _ _ => ts.all (isDirectScalarTy lt)
  | .ret _ => rs.all (isDirectScalarTy lt)
  | .exit _ (as := as) _ => as.all (isDirectScalarTy lt)
  | .hlt => true
  | .group (sig := sig) bodies k =>
    sig.all (·.all (isDirectScalarTy lt)) && bodies.isLegalDirect lt && k.isLegalDirect lt

/-- Block-list companion of `TFlat.isLegalDirect`. -/
@[expose] def TBlocks.isLegalDirect (lt : LegalTarget) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs =>
    ts.all (isDirectScalarTy lt) && b.isLegalDirect lt && bs.isLegalDirect lt
end

mutual
/-- Direct `TFlat` legalization traversal into `Expr K KL (lt.legalSig rs)`, avoiding intermediate
source `Expr (LVar lt K) (LLab lt KL) rs` tree allocation and polymorphic `denoteFunc` closures. -/
@[expose] def legalTFlatExpr (lt : LegalTarget) {rs : List Ty} :
    TFlat rs → List ((t : Ty) × LVar lt K t) → List ((ts : List Ty) × LLab lt KL ts) →
    Expr K KL (lt.legalSig rs)
  | .let_ op k, vs, ls =>
    match denoteArgs vs op.args with
    | some args' => legalOp lt ⟨op.code, args'⟩ fun res => legalTFlatExpr lt k (pushTup res vs) ls
    | none => .hlt
  | .load t a k, vs, ls =>
    match denoteArg vs a with
    | some a' =>
      if h64 : lt.widenWidth 64 = 64 then
        legalLoad lt t (castArgBits h64 (legalArg lt a').1) fun res =>
          legalTFlatExpr lt k (⟨t, res⟩ :: vs) ls
      else .hlt
    | none => .hlt
  | .store (t := t) v a k, vs, ls =>
    match denoteArg vs v, denoteArg vs a with
    | some v', some a' =>
      if h64 : lt.widenWidth 64 = 64 then
        legalStore lt t (legalArg lt v') (castArgBits h64 (legalArg lt a').1)
          (legalTFlatExpr lt k vs ls)
      else .hlt
    | _, _ => .hlt
  | .call f (as := as) bs args k, vs, ls =>
    match denoteArgs vs args with
    | some args' =>
      .call f (as := lt.legalSig as) (bs := lt.legalSig bs) (joinArgs lt args') fun res =>
        legalTFlatExpr lt k (pushTup (splitParams lt bs res) vs) ls
    | none => .hlt
  | .callTable _ _ _ _ _, _, _ => .hlt
  | .jnz c t e, vs, ls =>
    match denoteArg vs c with
    | some c' => .jnz (legalArg lt c').1 (legalTFlatExpr lt t vs ls) (legalTFlatExpr lt e vs ls)
    | none => .hlt
  | .jump (ts := ts) j args, vs, ls =>
    match lookupL ls ts j, denoteArgs vs args with
    | some j', some args' => .jump j' (joinArgs lt args')
    | _, _ => .hlt
  | .ret vs', vs, _ =>
    match denoteArgs vs vs' with
    | some vs'' => .ret (joinArgs lt vs'')
    | none => .hlt
  | .exit f (as := as) args, vs, _ =>
    match denoteArgs vs args with
    | some args' => .exit f (as := lt.legalSig as) (joinArgs lt args')
    | none => .hlt
  | .hlt, _, _ => .hlt
  | .group (sig := sig) bodies k, vs, ls =>
    .group (sig := sig.map lt.legalSig)
      (fun Js => legalTFlatBlocks lt bodies vs (pushTup (tupLiftMap lt.legalSig KL Js) ls))
      (fun Js => legalTFlatExpr lt k vs (pushTup (tupLiftMap lt.legalSig KL Js) ls))

/-- Block-list companion of `legalTFlatExpr`. -/
@[expose] def legalTFlatBlocks (lt : LegalTarget) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List ((t : Ty) × LVar lt K t) →
    List ((ts : List Ty) × LLab lt KL ts) → Blocks K KL (lt.legalSig rs) (sig.map lt.legalSig)
  | _, .nil, _, _ => .nil
  | _, .cons (ts := ts) b bs, vs, ls =>
    .cons (fun xs => legalTFlatExpr lt b (pushTup (splitParams lt ts xs) vs) ls)
      (legalTFlatBlocks lt bs vs ls)
end

/-- Direct `TFlat` legalization for arbitrary `TFlat` bodies (`0` `denoteFunc` closures, `0`
intermediate source `Expr` allocation). -/
@[expose] def legalFlatGeneral (lt : LegalTarget) {as rs : List Ty} (tf : TFlat rs) :
    TFlat (lt.legalSig rs) :=
  let as' := lt.legalSig as
  toTFlat (legalTFlatExpr lt tf (pushTup (splitParams lt as (Tup.levels as' 0)) []) [])
    as'.length 0

/-- Target-neutral `TFlat` legalization with an `O(N)` scalar identity fast-path and direct
`TFlat` traversal fallback `legalFlatGeneral`. -/
@[expose] def legalFlat (lt : LegalTarget) {as rs : List Ty} (tf : TFlat rs) :
    TFlat (lt.legalSig rs) :=
  match listTyDecEq (lt.legalSig as) as, listTyDecEq (lt.legalSig rs) rs,
        tf.isLegalDirect lt with
  | isTrue _, isTrue hrs, true => cast (congrArg TFlat hrs.symm) tf
  | _, _, _ => legalFlatGeneral lt (as := as) tf

end LeanQbe.T
