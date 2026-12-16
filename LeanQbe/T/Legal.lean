module

public import LeanQbe.T.LegalTrees
public import LeanQbe.T.WP

/-!
# Target-Parameterized IR Legalization (Part 3: `Func.legal`, `isLegal`)
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T

/-- Legalize `load t ptr k`. -/
def legalLoad (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (ptr : Arg V i64) (k : LVar target V t → Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun u => (LVar target V u → Expr V L rs) → Expr V L rs) t
    (fun k => .load .bool ptr fun v => k (.var v, ()))
    (fun n k =>
      let w := target.widenWidth n
      if n == w then .load (.bits w) ptr fun v => k (.var v, ())
      else emitLoadBits target.bitWidths n w ptr fun r => k (r, ()))
    (fun f k => .load (.float f) ptr fun v => k (.var v, ()))
    (fun a b k =>
      if h : target.keepsPacked (.pair a b) then
        .load (.pair a b) ptr fun v =>
          k (tupToPacked h (.var v, ()))
      else if (Ty.pair a b).isByteAlignedStruct then
        let hf := Bool.eq_false_iff.mpr h
        legalLoad target a ptr fun la =>
        (if a.bytes == 0 then fun cont => cont ptr
         else fun cont => .let_ (op2 (.add i64) ptr (.imm (BitVec.ofNat 64 a.bytes)))
           fun (p2, ()) => cont (.var p2)) fun ptr2 =>
          legalLoad target b ptr2 fun lb =>
            k (tupToSplit hf (tupAppend la lb))
      else
        let bCount := (Ty.pair a b).bytes
        if bCount == 0 then
          unpackWords64ToLeaves target [] 0 (.pair a b) fun fres =>
            packLeavesToLegal target (.pair a b) fres k
        else
          loadByteChunksToWords64 ptr 0 (chunkBytes target.bitWidths bCount) [] (.imm 0#64) 0
            fun words =>
            unpackWords64ToLeaves target words 0 (.pair a b) fun fres =>
              packLeavesToLegal target (.pair a b) fres k)
    k
termination_by structural t

/-- Legalize `store t v ptr k`. -/
def legalStore (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (xs : LVar target V t) (ptr : Arg V i64) (k : Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun u => LVar target V u → Expr V L rs) t
    (fun v => .store (t := .bool) v.1 ptr k)
    (fun n v =>
      let w := target.widenWidth n
      if n == w then .store (t := .bits w) v.1 ptr k
      else emitStoreBits target.bitWidths n w v.1 ptr k)
    (fun f v => .store (t := .float f) v.1 ptr k)
    (fun a b xs =>
      if h : target.keepsPacked (.pair a b) then
        let xs' := packedToTup h xs
        .store (t := .pair a b) xs'.1 ptr k
      else if (Ty.pair a b).isByteAlignedStruct then
        let hf := Bool.eq_false_iff.mpr h
        let (la, lb) := tupSplit (splitToTup hf xs)
        legalStore target a la ptr <|
          if a.bytes == 0 then legalStore target b lb ptr k
          else .let_ (op2 (.add i64) ptr (.imm (BitVec.ofNat 64 a.bytes))) fun (p2, ()) =>
            legalStore target b lb (.var p2) k
      else
        let bCount := (Ty.pair a b).bytes
        if bCount == 0 then k
        else
          splitLegalToLeaves target (.pair a b) xs fun fx =>
          packLeavesToWords64 target (.pair a b) fx fun words =>
            storeByteChunksFromWords64 words ptr 0 (chunkBytes target.bitWidths bCount) k)
    xs
termination_by structural t

mutual
/-- Legalize an expression `Expr (LVar target V) (LLab target L) rs` into `Expr V L (target.legalSig
  rs)`. When `allowTables = true`, `.callTable` is legalized (requiring `widenWidth 32 = 32`);
  when `allowTables = false` (default), `.callTable` fails closed to `.hlt`. -/
def legalExpr (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (e : Expr (LVar target V) (LLab target L) rs) (allowTables : Bool := false)
    (allowCallInd : Bool := false) :
    Expr V L (target.legalSig rs) :=
  Expr.casesOn (motive_1 := fun _ => Expr V L (target.legalSig rs)) e
    (fun {_} op k => legalOp target op fun res => legalExpr target (k res) allowTables allowCallInd)
    (fun sym k =>
      if h64 : target.widenWidth 64 = 64 then
        .roAddr sym fun p =>
          legalExpr target (k (castArgBits h64.symm (.var p), ())) allowTables allowCallInd
      else .hlt)
    (fun sym k =>
      if allowCallInd then
        if h64 : target.widenWidth 64 = 64 then
          .fnAddr sym fun p =>
            legalExpr target (k (castArgBits h64.symm (.var p), ())) allowTables allowCallInd
        else .hlt
      else .hlt)
    (fun t a k =>
      if h64 : target.widenWidth 64 = 64 then
        legalLoad target t (castArgBits h64 (legalArg target a).1) fun res =>
          legalExpr target (k res) allowTables allowCallInd
      else .hlt)
    (fun {t} v a k =>
      if h64 : target.widenWidth 64 = 64 then
        legalStore target t (legalArg target v) (castArgBits h64 (legalArg target a).1)
          (legalExpr target k allowTables allowCallInd)
      else .hlt)
    (fun f {as bs} args k h =>
      .call f (as := target.legalSig as) (bs := target.legalSig bs) (hint := h)
        (joinArgs target args) fun res =>
          legalExpr target (k (splitParams target bs res)) allowTables allowCallInd)
    (fun tbl {as bs} idx args k =>
      if allowTables then
        if h32 : target.widenWidth 32 = 32 then
          .callTable tbl (as := target.legalSig as) (bs := target.legalSig bs)
            (castArgBits h32 (legalArg target idx).1) (joinArgs target args) fun res =>
              legalExpr target (k (splitParams target bs res)) allowTables allowCallInd
        else .hlt
      else .hlt)
    (fun fn {as bs} args k =>
      if allowCallInd then
        if h64 : target.widenWidth 64 = 64 then
          .callInd (as := target.legalSig as) (bs := target.legalSig bs)
            (castArgBits h64 (legalArg target fn).1) (joinArgs target args) fun res =>
              legalExpr target (k (splitParams target bs res)) allowTables allowCallInd
        else .hlt
      else .hlt)
    (fun size align {ts} body k =>
      if h64 : target.widenWidth 64 = 64 then
        .stackalloc size align (ts := target.legalSig ts)
          (fun p d =>
            legalExpr target (body (castArgBits h64.symm (.var p), ()) d) allowTables allowCallInd)
          (fun res => legalExpr target (k (splitParams target ts res)) allowTables allowCallInd)
      else .hlt)
    (fun c t e =>
      .jnz (legalArg target c).1 (legalExpr target t allowTables allowCallInd)
        (legalExpr target e allowTables allowCallInd))
    (fun {_} j args => .jump j (joinArgs target args))
    (fun vs => .ret (joinArgs target vs))
    (fun f {as} args => .exit f (as := target.legalSig as) (joinArgs target args))
    .hlt
    (fun {sig} bodies k =>
      .group (sig := sig.map target.legalSig)
        (fun Js =>
          legalBlocks target (bodies (tupLiftMap target.legalSig L Js)) allowTables allowCallInd)
        (fun Js =>
          legalExpr target (k (tupLiftMap target.legalSig L Js)) allowTables allowCallInd))
termination_by structural e

/-- Legalize a block list `Blocks`. -/
def legalBlocks (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} (bs : Blocks (LVar target V) (LLab target L) rs sig)
    (allowTables : Bool := false) (allowCallInd : Bool := false) :
    Blocks V L (target.legalSig rs) (sig.map target.legalSig) :=
  Blocks.casesOn
    (motive_2 := fun s _ => Blocks V L (target.legalSig rs) (s.map target.legalSig)) bs
    .nil
    (fun {ts} {_} b bs =>
      .cons (fun xs => legalExpr target (b (splitParams target ts xs)) allowTables allowCallInd)
        (legalBlocks target bs allowTables allowCallInd))
termination_by structural bs
end

/-- Legalize a closed typed function `Func as rs` for `target`. -/
def Func.legal (target : LegalTarget) {as rs : List Ty} (f : Func as rs)
    (allowTables : Bool := false) (allowCallInd : Bool := false) :
    Func (target.legalSig as) (target.legalSig rs) :=
  fun V L xs =>
    legalExpr target (f (LVar target V) (LLab target L) (splitParams target as xs))
      allowTables allowCallInd

/-- Table-aware legalization of a closed typed function `Func as rs` for `target`. -/
abbrev Func.legalTables (target : LegalTarget) {as rs : List Ty} (f : Func as rs) :
    Func (target.legalSig as) (target.legalSig rs) :=
  Func.legal target f true

/-- Legalize a named typed function `Fn`. -/
def Fn.legal (target : LegalTarget) (fn : Fn) (allowTables : Bool := false)
    (allowCallInd : Bool := false) : Fn :=
  ⟨fn.name, target.legalSig fn.as, target.legalSig fn.rs,
    Func.legal target fn.body allowTables allowCallInd⟩

/-- Table-aware legalization of a named typed function `Fn`. -/
abbrev Fn.legalTables (target : LegalTarget) (fn : Fn) : Fn :=
  Fn.legal target fn true

/-! ## Decidable `Legal` predicate and `supportsSource` check -/

set_option genCtorIdx true in
/-- Variable kind tracked during `TFlat.isLegal`: normal legal values vs transient pack/unpack
bridges immediately around packed vector boundaries. -/
inductive VarKind
  | normal
  | unpackedBridge
  | packedBridge
  deriving DecidableEq

/-- Check variable index `idx` in `Γ` at expected type `t` and allowed kind predicate. -/
def checkVarKind (Γ : List (Ty × VarKind)) (t : Ty) (allowed : VarKind → Bool) (idx : Nat) : Bool :=
  Option.casesOn (listGet? Γ idx) false fun p =>
    @Decidable.decide _ (tyDecEq p.1 t) && allowed p.2

/-- Check a normal operand in `TFlat.isLegal`. -/
def checkLegalArg (Γ : List (Ty × VarKind)) (t : Ty) (a : Arg K t) : Bool :=
  Arg.casesOn a (fun idx => checkVarKind Γ t (· == .normal) idx) (fun _ => true)

/-- Check a tuple of normal operands in `TFlat.isLegal`. -/
def checkLegalArgs (Γ : List (Ty × VarKind)) {ts : List Ty} (xs : Tup (Arg K) ts) : Bool :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Bool) ts (fun _ => true)
    (fun t _ xs => checkLegalArg Γ t xs.1 && checkLegalArgs Γ xs.2) xs
termination_by structural ts

/-- Push a signature of normal legal variables onto `Γ`. -/
def pushNormal (ts : List Ty) (Γ : List (Ty × VarKind)) : List (Ty × VarKind) :=
  pushTypes (ts.map (·, VarKind.normal)) Γ

/-- Check whether `OpCode` (other than `mkpair`/`unpair`, handled by `VarKind` rules) is legal
under `target`, given whether the right-hand operand of a shift/rotate is a uniform immediate. -/
def LegalTarget.isLegalOp (target : LegalTarget) {as rs : List Ty}
    (code : OpCode as rs) (uniformImmRhs : Bool) : Bool :=
  let bitsPos (n : Nat) : Bool := n ∈ target.bitWidths && 0 < n
  let bitsOrVec {a r : List Ty} (t : Ty) (op : OpCode a r) : Bool :=
    Ty.casesOn t false (fun n => n ∈ target.bitWidths) (fun _ => false)
      (fun x y => target.keepsPacked (.pair x y) &&
        target.vecIntOpSupported op (.pair x y) uniformImmRhs)
  let bitwOp {a r : List Ty} (t : Ty) (op : OpCode a r) : Bool :=
    Ty.casesOn t true (fun n => n ∈ target.bitWidths)
      (fun f => target.scalarFloatBitwise && f ∈ target.floatFmts)
      (fun x y => target.keepsPacked (.pair x y) &&
        target.vecIntOpSupported op (.pair x y) uniformImmRhs)
  let simd128 {a r : List Ty} (t : Ty) (op : OpCode a r) : Bool :=
    target.keepsPacked t && t.size != 0 && t.size % 128 == 0 && target.vecIntOpSupported op t false
  let vecFloat {a r : List Ty} (t : Ty) (op : OpCode a r) : Bool :=
    Ty.casesOn t false (fun _ => false) (fun f => f ∈ target.floatFmts)
      (fun x y => target.keepsPacked (.pair x y) && target.vecFloatOpSupported op (.pair x y))
  let laneOp {a r : List Ty} (v e : Ty) (i : Nat) (op : OpCode a r) : Bool :=
    target.keepsPacked v && target.isNativeTy e &&
      (match factorLanes e v with | some n => decide (i < n) | none => false) &&
      target.vecIntOpSupported op v false
  let extOp (m n : Nat) : Bool := m ∈ target.bitWidths && n ∈ target.bitWidths && m < n
  let convFloat (f : Fmt) (n : Nat) : Bool := f ∈ target.floatFmts && n ∈ target.bitWidths
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    (fun t => target.isLegalTy t)
    (fun t => bitsOrVec t (.add t))
    (fun t => bitsOrVec t (.sub t))
    (fun t => bitsOrVec t (.mul t))
    (fun t => bitsOrVec t (.neg t))
    (fun t => bitwOp t (.and t))
    (fun t => bitwOp t (.or t))
    (fun t => bitwOp t (.xor t))
    (fun t => bitwOp t (.not t))
    (fun t imm =>
      Ty.casesOn t false (fun n => target.scalarTernlog && n ∈ target.bitWidths)
        (fun f => target.scalarTernlog && target.scalarFloatBitwise && f ∈ target.floatFmts)
        (fun a b => target.keepsPacked (.pair a b) &&
          target.vecIntOpSupported (.ternlog t imm) (.pair a b) uniformImmRhs))
    (fun t => bitsOrVec t (.shl t))
    (fun t => bitsOrVec t (.lshr t))
    (fun t => bitsOrVec t (.ashr t))
    (fun t => bitsOrVec t (.rotl t))
    (fun t => bitsOrVec t (.rotr t))
    bitsPos bitsPos
    (fun t => Ty.casesOn t false
      (fun n => n ∈ target.bitWidths && n % 8 == 0 && n > 8) (fun _ => false) (fun _ _ => false))
    bitsPos bitsPos bitsPos bitsPos bitsPos
    (fun _ t _ _ => Ty.casesOn t target.boolCmp
      (fun n => n ∈ target.bitWidths && 0 < n) (fun _ => false) (fun _ _ => false))
    (fun t => Ty.casesOn t target.boolSelect
      (fun n => n ∈ target.bitWidths) (fun f => f ∈ target.floatFmts) (fun _ _ => false))
    (fun _ _ _ => false)
    extOp extOp
    (fun m n => m ∈ target.bitWidths && n ∈ target.bitWidths && n < m)
    bitsPos bitsPos bitsPos bitsPos bitsPos bitsPos bitsPos bitsPos bitsPos
    bitsPos bitsPos bitsPos bitsPos
    (fun _ _ => false) (fun _ _ => false)
    (fun t u _ => target.isLegalTy t && target.isLegalTy u && t != u)
    (fun t imm => simd128 t (.shufd t imm))
    (fun t => simd128 t (.shufb t))
    (fun t imm => simd128 t (.alignr t imm))
    (fun t imm => simd128 t (.blendw t imm))
    (target.sha256Legal .sha256rnds2)
    (target.sha256Legal .sha256msg1)
    (target.sha256Legal .sha256msg2)
    (fun o t => Ty.casesOn t false (fun _ => false) (fun _ => false)
      (fun a b => target.keepsPacked (.pair a b) &&
        target.vecIntOpSupported (.pcmpMask o t) (.pair a b) false))
    (fun t => target.keepsPacked t && (64 ∈ target.bitWidths) && isPosBitsTree t &&
      decide (leafCount t ≤ 64) && target.vecIntOpSupported (.vmovemask t) t false)
    (fun s v => target.keepsPacked v && target.isNativeTy s && (factorLanes s v).isSome &&
      target.vecIntOpSupported (.splat s v) v false)
    (fun v e i => laneOp v e i (.insertLane v e i))
    (fun v e i => laneOp v e i (.extractLane v e i))
    (fun t imm => target.keepsPacked t &&
      Ty.casesOn t false (fun _ => false) (fun _ => false)
        (fun a b => a.beq b && (a.size == 128)) &&
      target.vecIntOpSupported (.perm128 t imm) t false)
    (fun idxTy t => idxTy.beq v8i32 && t.beq v8i32 && target.keepsPacked t &&
      target.vecIntOpSupported (.permd idxTy t) t false)
    (fun t => vecFloat t (.fadd t))
    (fun t => vecFloat t (.fsub t))
    (fun t => vecFloat t (.fmul t))
    (fun t => vecFloat t (.fdiv t))
    (fun t => vecFloat t (.ffma t))
    (fun t => vecFloat t (.fsqrt t))
    (fun t => vecFloat t (.fneg t))
    (fun t => vecFloat t (.fabs t))
    (fun _ t _ _ => Ty.casesOn t false (fun _ => false)
      (fun f => f ∈ target.floatFmts) (fun _ _ => false))
    convFloat convFloat (fun n f => convFloat f n) (fun n f => convFloat f n)
    (fun f g => f ∈ target.floatFmts && g ∈ target.floatFmts)
    (fun s d => Ty.casesOn s false (fun _ => false) (fun _ => false) fun _ _ =>
      Ty.casesOn d false (fun _ => false) (fun _ => false) fun _ _ =>
        target.keepsPacked s && target.keepsPacked d && target.vecFloatOpSupported (.vfcvt s d) d)
    (fun _ => 64 ∈ target.bitWidths)
    (fun t => target.isLegalTy t)

/-- True iff `code` is a shift/rotate whose right-hand operand in `args` is a uniform `.imm`. -/
def isUniformImmShift {as rs : List Ty} (code : OpCode as rs) (args : Tup (Arg K) as) : Bool :=
  let shiftArm (t : Ty) (xs : Tup (Arg K) [t, t]) : Bool :=
    Arg.casesOn xs.2.1 (fun _ => false) fun c => (uniformShiftLeaf? t c).isSome
  let f1 {α : Type} {a : α → List Ty} : (x : α) → Tup (Arg K) (a x) → Bool := fun _ _ => false
  let f2 {α β : Type} {a : α → β → List Ty} : (x : α) → (y : β) → Tup (Arg K) (a x y) → Bool :=
    fun _ _ _ => false
  let f3 {α β γ : Type} {a : α → β → γ → List Ty} :
      (x : α) → (y : β) → (z : γ) → Tup (Arg K) (a x y z) → Bool := fun _ _ _ _ => false
  let f0 {a : List Ty} : Tup (Arg K) a → Bool := fun _ => false
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Bool) code
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f2
    shiftArm shiftArm shiftArm shiftArm shiftArm
    f1 f1 f1 f1 f1 f1 f1 f1
    (fun _ _ _ _ _ => false) f1 (fun _ _ _ _ => false)
    f2 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1
    f2 f2 (fun _ _ _ _ => false) f2 f1 f2 f2 f0 f0 f0
    f2 f1 f2 f3 f3 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1
    (fun _ _ _ _ _ => false) f2 f2 f2 f2 f2 f2 f1 f1
    args

mutual
/-- Total computable legality checker for `TFlat rs` under value context `Γ` and label context `Δ`.
  -/
def TFlat.isLegal (target : LegalTarget) {rs : List Ty}
    (Γ : List (Ty × VarKind)) (Δ : List (List Ty)) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      let defaultArm (_ : Unit) : Bool :=
        target.isLegalOp op.code (isUniformImmShift op.code op.args) && target.isLegalSig ts &&
          checkLegalArgs Γ op.args && k.isLegal target (pushNormal ts Γ) Δ
      let d1 {α : Type} {a : α → List Ty} : (x : α) → Tup (Arg K) (a x) → Bool :=
        fun _ _ => defaultArm ()
      let d2 {α β : Type} {a : α → β → List Ty} : (x : α) → (y : β) → Tup (Arg K) (a x y) → Bool :=
        fun _ _ _ => defaultArm ()
      let d3 {α β γ : Type} {a : α → β → γ → List Ty} :
          (x : α) → (y : β) → (z : γ) → Tup (Arg K) (a x y z) → Bool :=
        fun _ _ _ _ => defaultArm ()
      let d0 {a : List Ty} : Tup (Arg K) a → Bool := fun _ => defaultArm ()
      let ⟨code, args⟩ := op
      OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Bool) code
        d1 d1 d1 d1 d1 d1 d1 d1 d1 d2 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1
        (fun _ _ _ _ _ => defaultArm ()) d1 (fun _ _ _ _ => defaultArm ())
        d2 d2 d2 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1
        (fun a b xs =>
          let chkIn (u : Ty) : Arg K u → Bool
            | .var idx => checkVarKind Γ u
              (fun vk => (vk == .normal && target.isLegalTy u) || vk == .packedBridge) idx
            | .imm _ => target.isLegalTy u
          target.allowPackBridge && target.hasLegalLeaves (.pair a b) &&
            chkIn a xs.1 && chkIn b xs.2.1 &&
            let kres := if target.isLegalTy (.pair a b) then VarKind.normal else .packedBridge
            k.isLegal target ((.pair a b, kres) :: Γ) Δ)
        (fun a b xs =>
          target.allowPackBridge && target.hasLegalLeaves (.pair a b) &&
            (match xs.1 with
             | .var idx => checkVarKind Γ (.pair a b)
               (fun vk => (vk == .normal && target.isLegalTy (.pair a b)) ||
                 vk == .unpackedBridge) idx
             | .imm _ => false) &&
            let ka := if target.isLegalTy a then VarKind.normal else .unpackedBridge
            let kb := if target.isLegalTy b then VarKind.normal else .unpackedBridge
            k.isLegal target (pushTypes [(a, ka), (b, kb)] Γ) Δ)
        (fun _ _ _ _ => defaultArm ()) d2 d1 d2 d2 d0 d0 d0
        d2 d1 d2 d3 d3 d2 d2 d1 d1 d1 d1 d1 d1 d1 d1
        (fun _ _ _ _ _ => defaultArm ()) d2 d2 d2 d2 d2 d2 d1 d1
        args)
    (fun _ k => target.isLegalTy i64 && k.isLegal target ((i64, .normal) :: Γ) Δ)
    (fun _ k => target.isLegalTy i64 && k.isLegal target ((i64, .normal) :: Γ) Δ)
    (fun t a k => target.isLegalTy t && checkLegalArg Γ i64 a &&
      k.isLegal target ((t, .normal) :: Γ) Δ)
    (fun {t} v a k => target.isLegalTy t && checkLegalArg Γ t v && checkLegalArg Γ i64 a &&
      k.isLegal target Γ Δ)
    (fun _ {as} bs args k _ =>
      target.isLegalSig as && target.isLegalSig bs && checkLegalArgs Γ args &&
        k.isLegal target (pushNormal bs Γ) Δ)
    (fun _ {as} bs idx args k =>
      target.isLegalTy i32 && target.isLegalSig as && target.isLegalSig bs &&
        checkLegalArg Γ i32 idx && checkLegalArgs Γ args &&
        k.isLegal target (pushNormal bs Γ) Δ)
    (fun fn {as} bs args k =>
      target.isLegalTy i64 && target.isLegalSig as && target.isLegalSig bs &&
        checkLegalArg Γ i64 fn && checkLegalArgs Γ args &&
        k.isLegal target (pushNormal bs Γ) Δ)
    (fun _ _ ts body k =>
      target.isLegalTy i64 && target.isLegalSig ts &&
        body.isLegal target ((i64, .normal) :: Γ) [ts] &&
        k.isLegal target (pushNormal ts Γ) Δ)
    (fun c t e => checkLegalArg Γ .bool c && t.isLegal target Γ Δ && e.isLegal target Γ Δ)
    (fun {ts} j args =>
      target.isLegalSig ts &&
        (match listGet? Δ j with
         | some ts' => match listTyDecEq ts' ts with | isTrue _ => true | isFalse _ => false
         | none => false) &&
        checkLegalArgs Γ args)
    (fun vs => target.isLegalSig rs && checkLegalArgs Γ vs)
    (fun _ {as} args => target.isLegalSig as && checkLegalArgs Γ args)
    true
    (fun {sig} bodies k =>
      sig.all target.isLegalSig &&
        bodies.isLegal target Γ (pushTypes sig Δ) && k.isLegal target Γ (pushTypes sig Δ))
termination_by structural tf

/-- Total computable legality checker for `TBlocks rs sig`. -/
def TBlocks.isLegal (target : LegalTarget) {rs : List Ty}
    (Γ : List (Ty × VarKind)) (Δ : List (List Ty))
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb true
    (fun {ts} {_} b bs =>
      target.isLegalSig ts && b.isLegal target (pushNormal ts Γ) Δ && bs.isLegal target Γ Δ)
termination_by structural tb
end

/-- Computable `Legal` predicate on a closed `Func as rs` via `toTFlat`. -/
def Func.isLegal (target : LegalTarget) {as rs : List Ty} (f : Func as rs) : Bool :=
  target.isLegalSig as && target.isLegalSig rs &&
    (toTFlat (f K KL (Tup.levels as 0)) as.length 0).isLegal target (pushNormal as []) []

/-! ## Source-program supportability check for `legal_isLegal` -/

/-- True iff `target` supports every scalar leaf width (`∃ w ∈ bitWidths, n ≤ w`) and float
format (`f ∈ floatFmts`, `f.width ≤ 64`) occurring in `t`. -/
def LegalTarget.supportsTy (target : LegalTarget) : Ty → Bool
  | .bool => true
  | .bits n => target.bitWidths.any (n ≤ ·) && n ≤ 64
  | .float f => f ∈ target.floatFmts && f.width ≤ 64
  | .pair a b => target.supportsTy a && target.supportsTy b

/-- Target configuration sanity check (true by `decide` on `aarch64`, `scalar64`, `x64`, etc.). -/
def LegalTarget.valid (target : LegalTarget) : Bool :=
  (8 ∈ target.bitWidths) && (64 ∈ target.bitWidths) &&
    target.bitWidths.all (fun w => 0 < w && w % 8 == 0 && w ≤ 64) &&
    target.floatFmts.all fun f => f.width ∈ target.bitWidths && f.width ≤ 64

/-- Check that every type in `op.code` is supported by `target`. -/
def LegalTarget.supportsOpCode (target : LegalTarget) {as rs : List Ty}
    (code : OpCode as rs) : Bool :=
  let st (t : Ty) : Bool := target.supportsTy t
  let sb (n : Nat) : Bool := target.supportsTy (.bits n)
  let sb2 (m n : Nat) : Bool := target.supportsTy (.bits m) && target.supportsTy (.bits n)
  let st2 (a b : Ty) : Bool := target.supportsTy a && target.supportsTy b
  let shuf (t : Ty) : Bool := target.supportsTy t && (32 ∈ target.bitWidths)
  let sha : Bool := target.supportsTy v4i32 && (32 ∈ target.bitWidths)
  let fp (f : Fmt) (n : Nat) : Bool := target.supportsTy (.float f) && target.supportsTy (.bits n)
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    st st st st st st st st st (fun t _ => st t)
    st st st st st sb sb st sb sb sb sb sb
    (fun _ t _ _ => st t) st (fun t _ _ => st t)
    sb2 sb2 sb2 sb sb sb sb sb sb sb sb sb sb sb sb sb
    st2 st2 (fun t u _ => st2 t u)
    (fun t _ => shuf t) shuf (fun t _ => shuf t) (fun t _ => shuf t)
    sha sha sha
    (fun _ t => st t) (fun t => st t && (64 ∈ target.bitWidths))
    st2 (fun v e _ => st2 v e) (fun v e _ => st2 v e) (fun t _ => st t) st2
    st st st st st st st st (fun _ t _ _ => st t)
    fp fp (fun n f => fp f n) (fun n f => fp f n)
    (fun f g => target.supportsTy (.float f) && target.supportsTy (.float g))
    st2 (fun _ => target.supportsTy i64) st

mutual
/-- Check that every type/operation in a `TFlat` is within `target`'s legalizable domain. -/
def TFlat.supportsSource (target : LegalTarget) {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => target.supportsOpCode op.code && k.supportsSource target
  | .roAddr _ k => k.supportsSource target
  | .fnAddr _ _ => false
  | .load t _ k => target.supportsTy t && t.bytes ≤ 2 ^ 64 && k.supportsSource target
  | .store (t := t) _ _ k => target.supportsTy t && t.bytes ≤ 2 ^ 64 && k.supportsSource target
  | .call _ (as := as) bs _ k _ =>
    as.all target.supportsTy && bs.all target.supportsTy && k.supportsSource target
  | .callTable _ _ _ _ _ => false
  | .callInd _ _ _ _ => false
  | .stackalloc _ _ ts body k =>
    ts.all target.supportsTy && body.supportsSource target && k.supportsSource target
  | .jnz _ t e => t.supportsSource target && e.supportsSource target
  | .jump (ts := ts) _ _ => ts.all target.supportsTy
  | .ret _ => rs.all target.supportsTy
  | .exit _ (as := as) _ => as.all target.supportsTy
  | .hlt => true
  | .group (sig := sig) bodies k =>
    sig.all (·.all target.supportsTy) && bodies.supportsSource target && k.supportsSource target

def TBlocks.supportsSource (target : LegalTarget) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs =>
    ts.all target.supportsTy && b.supportsSource target && bs.supportsSource target
end

/-- Computable check that `f : Func as rs` uses only bit widths/float formats legalizable by
  `target`. -/
def Func.supportsSource (target : LegalTarget) {as rs : List Ty} (f : Func as rs) : Bool :=
  target.valid && as.all target.supportsTy && rs.all target.supportsTy &&
    (toTFlat (f K KL (Tup.levels as 0)) as.length 0).supportsSource target

mutual
/-- Table-aware source-support check extending `TFlat.supportsSource` to `.callTable`
(`32 ∈ target.bitWidths` plus supported argument/return signatures and continuation). -/
def TFlat.supportsSourceTables (target : LegalTarget) {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => target.supportsOpCode op.code && k.supportsSourceTables target
  | .roAddr _ k => k.supportsSourceTables target
  | .fnAddr _ _ => false
  | .load t _ k => target.supportsTy t && t.bytes ≤ 2 ^ 64 && k.supportsSourceTables target
  | .store (t := t) _ _ k =>
    target.supportsTy t && t.bytes ≤ 2 ^ 64 && k.supportsSourceTables target
  | .call _ (as := as) bs _ k _ =>
    as.all target.supportsTy && bs.all target.supportsTy && k.supportsSourceTables target
  | .callTable _ (as := as) bs _ _ k =>
    (32 ∈ target.bitWidths) && as.all target.supportsTy && bs.all target.supportsTy &&
      k.supportsSourceTables target
  | .callInd _ _ _ _ => false
  | .stackalloc _ _ ts body k =>
    ts.all target.supportsTy && body.supportsSourceTables target && k.supportsSourceTables target
  | .jnz _ t e => t.supportsSourceTables target && e.supportsSourceTables target
  | .jump (ts := ts) _ _ => ts.all target.supportsTy
  | .ret _ => rs.all target.supportsTy
  | .exit _ (as := as) _ => as.all target.supportsTy
  | .hlt => true
  | .group (sig := sig) bodies k =>
    sig.all (·.all target.supportsTy) && bodies.supportsSourceTables target &&
      k.supportsSourceTables target

/-- Block-list companion of `TFlat.supportsSourceTables`. -/
def TBlocks.supportsSourceTables (target : LegalTarget) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs =>
    ts.all target.supportsTy && b.supportsSourceTables target && bs.supportsSourceTables target
end

/-- Computable check that `f : Func as rs` (including `.callTable` sites) is within `target`'s
legalizable domain. -/
def Func.supportsSourceTables (target : LegalTarget) {as rs : List Ty} (f : Func as rs) : Bool :=
  target.valid && as.all target.supportsTy && rs.all target.supportsTy &&
    (toTFlat (f K KL (Tup.levels as 0)) as.length 0).supportsSourceTables target

mutual
/-- Generalized source-support check parameterized by `allowTables` and `allowCallInd`
(`.fnAddr` / `.callInd` require `64 ∈ target.bitWidths`, implied by `target.valid`). -/
def TFlat.supportsSourceGen (target : LegalTarget) (allowTables allowCallInd : Bool)
    {rs : List Ty} : TFlat rs → Bool
  | .let_ op k =>
    target.supportsOpCode op.code && k.supportsSourceGen target allowTables allowCallInd
  | .roAddr _ k => k.supportsSourceGen target allowTables allowCallInd
  | .fnAddr _ k => allowCallInd && k.supportsSourceGen target allowTables allowCallInd
  | .load t _ k =>
    target.supportsTy t && t.bytes ≤ 2 ^ 64 && k.supportsSourceGen target allowTables allowCallInd
  | .store (t := t) _ _ k =>
    target.supportsTy t && t.bytes ≤ 2 ^ 64 && k.supportsSourceGen target allowTables allowCallInd
  | .call _ (as := as) bs _ k _ =>
    as.all target.supportsTy && bs.all target.supportsTy &&
      k.supportsSourceGen target allowTables allowCallInd
  | .callTable _ (as := as) bs _ _ k =>
    allowTables && (32 ∈ target.bitWidths) && as.all target.supportsTy &&
      bs.all target.supportsTy && k.supportsSourceGen target allowTables allowCallInd
  | .callInd _ (as := as) bs _ k =>
    allowCallInd && as.all target.supportsTy && bs.all target.supportsTy &&
      k.supportsSourceGen target allowTables allowCallInd
  | .stackalloc _ _ ts body k =>
    ts.all target.supportsTy && body.supportsSourceGen target allowTables allowCallInd &&
      k.supportsSourceGen target allowTables allowCallInd
  | .jnz _ t e =>
    t.supportsSourceGen target allowTables allowCallInd &&
      e.supportsSourceGen target allowTables allowCallInd
  | .jump (ts := ts) _ _ => ts.all target.supportsTy
  | .ret _ => rs.all target.supportsTy
  | .exit _ (as := as) _ => as.all target.supportsTy
  | .hlt => true
  | .group (sig := sig) bodies k =>
    sig.all (·.all target.supportsTy) && bodies.supportsSourceGen target allowTables allowCallInd &&
      k.supportsSourceGen target allowTables allowCallInd

/-- Block-list companion of `TFlat.supportsSourceGen`. -/
def TBlocks.supportsSourceGen (target : LegalTarget) (allowTables allowCallInd : Bool)
    {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs =>
    ts.all target.supportsTy && b.supportsSourceGen target allowTables allowCallInd &&
      bs.supportsSourceGen target allowTables allowCallInd
end

/-- Computable check that `f : Func as rs` (with optional `.callTable` and `.fnAddr`/`.callInd`)
is within `target`'s legalizable domain. -/
def Func.supportsSourceGen (target : LegalTarget) (allowTables allowCallInd : Bool)
    {as rs : List Ty} (f : Func as rs) : Bool :=
  target.valid && as.all target.supportsTy && rs.all target.supportsTy &&
    (toTFlat (f K KL (Tup.levels as 0)) as.length 0).supportsSourceGen target allowTables
      allowCallInd

/-- Lift a source return postcondition `Q : Post rs` to the legalized return tuple. -/
def legalPost (target : LegalTarget) {rs : List Ty} (Q : Post rs) : Post (target.legalSig rs) :=
  fun ys m => ∃ xs : Tup Val rs, encodeTup target rs xs = ys ∧ Q xs m

/-- Lift a source abnormal-exit postcondition `X : XPost` across legalized exit signatures. -/
def legalXPost (target : LegalTarget) (X : XPost) : XPost :=
  fun g cs' ys m => ∃ (cs : List Ty) (hcs : target.legalSig cs = cs') (xs : Tup Val cs),
    cast (congrArg (Tup Val) hcs) (encodeTup target cs xs) = ys ∧ X g cs xs m

/-- Simulation relation between source callee environment `Γsrc` and target environment `Γtgt`. -/
def EnvRefines (target : LegalTarget) (Γsrc Γtgt : Env) : Prop :=
  ∀ f as bs xs m P E,
    Γsrc f as bs xs m P E →
    Γtgt f (target.legalSig as) (target.legalSig bs) (encodeTup target as xs) m
      (legalPost target P) (legalXPost target E)

/-- Canonical legalized environment transforming every source contract via `encodeTup` /
`legalPost` / `legalXPost` (with consequence closure matching `wp_env_mono`). -/
def legalEnv (target : LegalTarget) (Γ : Env) : Env :=
  fun f as' bs' xs' m' Q' X' =>
    ∃ (as bs : List Ty) (has : target.legalSig as = as') (hbs : target.legalSig bs = bs')
      (xs : Tup Val as) (P : Post bs) (E : XPost),
      cast (congrArg (Tup Val) has) (encodeTup target as xs) = xs' ∧
      (∀ r m, legalPost target P r m → Q' (cast (congrArg (Tup Val) hbs) r) m) ∧
      (∀ g cs ys m, legalXPost target E g cs ys m → X' g cs ys m) ∧
      Γ f as bs xs m' P E

end LeanQbe.T
