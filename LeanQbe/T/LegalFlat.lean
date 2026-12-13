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
  | _, _, .sha256rnds2 | _, _, .sha256msg1 | _, _, .sha256msg2
  | _, _, .pcmpMask _ _ | _, _, .vmovemask _ | _, _, .splat _ _
  | _, _, .insertLane _ _ _ | _, _, .extractLane _ _ _
  | _, _, .perm128 _ _ | _, _, .permd _ _ | _, _, .vfcvt _ _ => false
  | _, _, .fcvt f g =>
    isDirectScalarTy lt (.float f) && isDirectScalarTy lt (.float g)
  | _, _, .prefetch _ => lt.widenWidth 64 == 64
  | _, _, .declassify t => isDirectScalarTy lt t

mutual
/-- Structural `O(N)` check guaranteeing `Func.legal lt ... allowTables` acts as the identity on
`tf`. -/
@[expose] def TFlat.isLegalDirect (lt : LegalTarget) {rs : List Ty} (tf : TFlat rs)
    (allowTables : Bool := false) (allowCallInd : Bool := false) : Bool :=
  match tf with
  | .let_ op k => isDirectLegalOp lt op.code && k.isLegalDirect lt allowTables allowCallInd
  | .roAddr _ k => lt.widenWidth 64 == 64 && k.isLegalDirect lt allowTables allowCallInd
  | .fnAddr _ k =>
    allowCallInd && lt.widenWidth 64 == 64 && k.isLegalDirect lt allowTables allowCallInd
  | .load t _ k =>
    lt.widenWidth 64 == 64 && isDirectScalarTy lt t && k.isLegalDirect lt allowTables allowCallInd
  | .store (t := t) _ _ k =>
    lt.widenWidth 64 == 64 && isDirectScalarTy lt t && k.isLegalDirect lt allowTables allowCallInd
  | .call _ (as := as) bs _ k _ =>
    as.all (isDirectScalarTy lt) && bs.all (isDirectScalarTy lt) &&
      k.isLegalDirect lt allowTables allowCallInd
  | .callTable _ (as := as) bs _ _ k =>
    allowTables && lt.widenWidth 32 == 32 && as.all (isDirectScalarTy lt) &&
      bs.all (isDirectScalarTy lt) && k.isLegalDirect lt allowTables allowCallInd
  | .callInd _ (as := as) bs _ k =>
    allowCallInd && lt.widenWidth 64 == 64 && as.all (isDirectScalarTy lt) &&
      bs.all (isDirectScalarTy lt) && k.isLegalDirect lt allowTables allowCallInd
  | .stackalloc _ _ ts body k =>
    lt.widenWidth 64 == 64 && ts.all (isDirectScalarTy lt) &&
      body.isLegalDirect lt allowTables allowCallInd &&
      k.isLegalDirect lt allowTables allowCallInd
  | .jnz _ t e =>
    t.isLegalDirect lt allowTables allowCallInd && e.isLegalDirect lt allowTables allowCallInd
  | .jump (ts := ts) _ _ => ts.all (isDirectScalarTy lt)
  | .ret _ => rs.all (isDirectScalarTy lt)
  | .exit _ (as := as) _ => as.all (isDirectScalarTy lt)
  | .hlt => true
  | .group (sig := sig) bodies k =>
    sig.all (·.all (isDirectScalarTy lt)) && bodies.isLegalDirect lt allowTables allowCallInd &&
      k.isLegalDirect lt allowTables allowCallInd

/-- Block-list companion of `TFlat.isLegalDirect`. -/
@[expose] def TBlocks.isLegalDirect (lt : LegalTarget) {rs : List Ty} {sig : List (List Ty)}
    (tb : TBlocks rs sig) (allowTables : Bool := false) (allowCallInd : Bool := false) : Bool :=
  match tb with
  | .nil => true
  | .cons (ts := ts) b bs =>
    ts.all (isDirectScalarTy lt) && b.isLegalDirect lt allowTables allowCallInd &&
      bs.isLegalDirect lt allowTables allowCallInd
end

mutual
/-- Direct `TFlat` legalization traversal into `Expr K KL (lt.legalSig rs)`, avoiding intermediate
source `Expr (LVar lt K) (LLab lt KL) rs` tree allocation and polymorphic `denoteFunc` closures. -/
@[expose] def legalTFlatExpr (lt : LegalTarget) {rs : List Ty} (tf : TFlat rs)
    (vs : List ((t : Ty) × LVar lt K t)) (ls : List ((ts : List Ty) × LLab lt KL ts))
    (allowTables : Bool := false) (allowCallInd : Bool := false) : Expr K KL (lt.legalSig rs) :=
  match tf with
  | .let_ op k =>
    match denoteArgs vs op.args with
    | some args' =>
      legalOp lt ⟨op.code, args'⟩ fun res =>
        legalTFlatExpr lt k (pushTup res vs) ls allowTables allowCallInd
    | none => .hlt
  | .roAddr sym k =>
    if h64 : lt.widenWidth 64 = 64 then
      .roAddr sym fun p =>
        legalTFlatExpr lt k (⟨i64, (castArgBits h64.symm (.var p), ())⟩ :: vs) ls
          allowTables allowCallInd
    else .hlt
  | .fnAddr sym k =>
    if allowCallInd then
      if h64 : lt.widenWidth 64 = 64 then
        .fnAddr sym fun p =>
          legalTFlatExpr lt k (⟨i64, (castArgBits h64.symm (.var p), ())⟩ :: vs) ls
            allowTables allowCallInd
      else .hlt
    else .hlt
  | .load t a k =>
    match denoteArg vs a with
    | some a' =>
      if h64 : lt.widenWidth 64 = 64 then
        legalLoad lt t (castArgBits h64 (legalArg lt a').1) fun res =>
          legalTFlatExpr lt k (⟨t, res⟩ :: vs) ls allowTables allowCallInd
      else .hlt
    | none => .hlt
  | .store (t := t) v a k =>
    match denoteArg vs v, denoteArg vs a with
    | some v', some a' =>
      if h64 : lt.widenWidth 64 = 64 then
        legalStore lt t (legalArg lt v') (castArgBits h64 (legalArg lt a').1)
          (legalTFlatExpr lt k vs ls allowTables allowCallInd)
      else .hlt
    | _, _ => .hlt
  | .call f (as := as) bs (hint := h) args k =>
    match denoteArgs vs args with
    | some args' =>
      .call f (as := lt.legalSig as) (bs := lt.legalSig bs) (hint := h) (joinArgs lt args')
        fun res =>
          legalTFlatExpr lt k (pushTup (splitParams lt bs res) vs) ls allowTables allowCallInd
    | none => .hlt
  | .callTable tbl (as := as) bs idx args k =>
    match denoteArg vs idx, denoteArgs vs args with
    | some idx', some args' =>
      if allowTables then
        if h32 : lt.widenWidth 32 = 32 then
          .callTable tbl (as := lt.legalSig as) (bs := lt.legalSig bs)
            (castArgBits h32 (legalArg lt idx').1) (joinArgs lt args') fun res =>
              legalTFlatExpr lt k (pushTup (splitParams lt bs res) vs) ls allowTables allowCallInd
        else .hlt
      else .hlt
    | _, _ => .hlt
  | .callInd fn (as := as) bs args k =>
    match denoteArg vs fn, denoteArgs vs args with
    | some fn', some args' =>
      if allowCallInd then
        if h64 : lt.widenWidth 64 = 64 then
          .callInd (as := lt.legalSig as) (bs := lt.legalSig bs)
            (castArgBits h64 (legalArg lt fn').1) (joinArgs lt args') fun res =>
              legalTFlatExpr lt k (pushTup (splitParams lt bs res) vs) ls allowTables allowCallInd
        else .hlt
      else .hlt
    | _, _ => .hlt
  | .stackalloc size align ts body k =>
    if h64 : lt.widenWidth 64 = 64 then
      .stackalloc size align (ts := lt.legalSig ts)
        (fun p d =>
          legalTFlatExpr lt body (⟨i64, (castArgBits h64.symm (.var p), ())⟩ :: vs)
            [⟨ts, d⟩] allowTables allowCallInd)
        (fun res =>
          legalTFlatExpr lt k (pushTup (splitParams lt ts res) vs) ls allowTables allowCallInd)
    else .hlt
  | .jnz c t e =>
    match denoteArg vs c with
    | some c' =>
      .jnz (legalArg lt c').1 (legalTFlatExpr lt t vs ls allowTables allowCallInd)
        (legalTFlatExpr lt e vs ls allowTables allowCallInd)
    | none => .hlt
  | .jump (ts := ts) j args =>
    match lookupL ls ts j, denoteArgs vs args with
    | some j', some args' => .jump j' (joinArgs lt args')
    | _, _ => .hlt
  | .ret vs' =>
    match denoteArgs vs vs' with
    | some vs'' => .ret (joinArgs lt vs'')
    | none => .hlt
  | .exit f (as := as) args =>
    match denoteArgs vs args with
    | some args' => .exit f (as := lt.legalSig as) (joinArgs lt args')
    | none => .hlt
  | .hlt => .hlt
  | .group (sig := sig) bodies k =>
    .group (sig := sig.map lt.legalSig)
      (fun Js =>
        legalTFlatBlocks lt bodies vs (pushTup (tupLiftMap lt.legalSig KL Js) ls)
          allowTables allowCallInd)
      (fun Js =>
        legalTFlatExpr lt k vs (pushTup (tupLiftMap lt.legalSig KL Js) ls)
          allowTables allowCallInd)

/-- Block-list companion of `legalTFlatExpr`. -/
@[expose] def legalTFlatBlocks (lt : LegalTarget) {rs : List Ty} {sig : List (List Ty)}
    (tb : TBlocks rs sig) (vs : List ((t : Ty) × LVar lt K t))
    (ls : List ((ts : List Ty) × LLab lt KL ts)) (allowTables : Bool := false)
    (allowCallInd : Bool := false) :
    Blocks K KL (lt.legalSig rs) (sig.map lt.legalSig) :=
  match tb with
  | .nil => .nil
  | .cons (ts := ts) b bs =>
    .cons (fun xs =>
        legalTFlatExpr lt b (pushTup (splitParams lt ts xs) vs) ls allowTables allowCallInd)
      (legalTFlatBlocks lt bs vs ls allowTables allowCallInd)
end

/-- Direct `TFlat` legalization for arbitrary `TFlat` bodies (`0` `denoteFunc` closures, `0`
intermediate source `Expr` allocation). -/
@[expose] def legalFlatGeneral (lt : LegalTarget) {as rs : List Ty} (tf : TFlat rs)
    (allowTables : Bool := false) (allowCallInd : Bool := false) : TFlat (lt.legalSig rs) :=
  let as' := lt.legalSig as
  toTFlat
    (legalTFlatExpr lt tf (pushTup (splitParams lt as (Tup.levels as' 0)) []) []
      allowTables allowCallInd)
    as'.length 0

/-- Table-aware target-neutral `TFlat` legalization with an `O(N)` scalar identity fast-path and
direct `TFlat` traversal fallback `legalFlatGeneral ... true`. -/
@[expose] def legalFlatTables (lt : LegalTarget) {as rs : List Ty} (tf : TFlat rs) :
    TFlat (lt.legalSig rs) :=
  match listTyDecEq (lt.legalSig as) as, listTyDecEq (lt.legalSig rs) rs,
        tf.isLegalDirect lt true with
  | isTrue _, isTrue hrs, true => cast (congrArg TFlat hrs.symm) tf
  | _, _, _ => legalFlatGeneral lt (as := as) tf true

/-- Target-neutral `TFlat` legalization with an `O(N)` scalar identity fast-path and direct
`TFlat` traversal fallback `legalFlatGeneral`. -/
@[expose] def legalFlat (lt : LegalTarget) {as rs : List Ty} (tf : TFlat rs) :
    TFlat (lt.legalSig rs) :=
  match listTyDecEq (lt.legalSig as) as, listTyDecEq (lt.legalSig rs) rs,
        tf.isLegalDirect lt false with
  | isTrue _, isTrue hrs, true => cast (congrArg TFlat hrs.symm) tf
  | _, _, _ => legalFlatGeneral lt (as := as) tf false

end LeanQbe.T
