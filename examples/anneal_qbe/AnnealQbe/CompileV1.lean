module

public import AnnealQbe.ValRel
public import LeanQbe.T.IL
public import LeanQbe.T.Module
meta import LeanQbe.T.Native.Std3Guard

/-!
# Once-and-for-All Verified Profile v1 Compiler (`AnnealQbe.CompileV1`)

Computable compiler `compileProgV1 : Trusted.MirAst.Program → Except String LeanQbe.T.Module`
lowering Anneal Profile v1 MIR bodies (scalars, enums, `char`, `Ordering`, `(T, bool)` overflow
pairs, all 25 scalar `BinOp`s, `UnOp`s, `IntToInt` casts, `Discriminant`, arbitrary CFGs/loops
via `Expr.group`, zero-branch `Assert` elision, `SysrootCall`, and acyclic intra-crate `Call`s)
into `LeanQbe.T.Module`.
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics LeanQbe.T

/-! ## 1. Constant & Operand Lowering -/

/-- Computable enum tag-to-discriminant bit conversion matching `tagBitsToDiscrBits`. -/
@[expose] public def tagToDiscrNat (tagN : Nat) (tagS : Bool) (discrN : Nat)
    (bits : BitVec 128) : Nat :=
  if tagS then
    ((BitVec.ofNat tagN bits.toNat).signExtend discrN).toNat
  else
    (bits.toNat % 2 ^ tagN) % 2 ^ discrN

/-- Computable lookup of `discrVal` inside `ety.discriminants`. -/
@[expose] public def listContainsNat (x : Nat) : List Nat → Bool
  | [] => false
  | d :: ds => (d == x) || listContainsNat x ds

/-- Computable lowering of a Profile v1 `ConstOperand` into a typed immediate `AVal`. -/
@[expose] public def evalConstAVal {V : Ty → Type} (c : ConstOperand) :
    Option ((a : ATy) × AVal V a) :=
  match c.ty, c.lit with
  | .unit, .zeroSized => some ⟨.unit, .unit⟩
  | .bool, .scalar bits =>
    if bits.toNat == 0 then some ⟨.bool, .bool (.imm false)⟩
    else if bits.toNat == 1 then some ⟨.bool, .bool (.imm true)⟩
    else none
  | .int w s, .scalar bits =>
    match wBits w with
    | none => none
    | some n =>
      if bits.toNat < 2 ^ n then
        some ⟨.int w s n, .int (.imm (BitVec.ofNat n bits.toNat))⟩
      else none
  | .char, .scalar bits =>
    if bits.toNat < 2 ^ 32 && isUnicodeScalarC bits.toNat then
      some ⟨.char, .char (.imm (BitVec.ofNat 32 bits.toNat))⟩
    else none
  | .ordering, .scalar bits =>
    if bits.toNat == 255 || bits.toNat == 0 || bits.toNat == 1 then
      some ⟨.ordering, .ordering (.imm (BitVec.ofNat 8 bits.toNat))⟩
    else none
  | .enum ety, .zeroSized =>
    match ATy.ofMirTy (.enum ety) with
    | some (.enumZst ety' dn d0) => some ⟨.enumZst ety' dn d0, .enumZst⟩
    | _ => none
  | .enum ety, .scalar bits =>
    match ATy.ofMirTy (.enum ety), ety.tagRepr with
    | some (.enumScalar ety' dn), .scalar tagW tagS =>
      match wBits tagW with
      | none => none
      | some tn =>
        if bits.toNat < 2 ^ tn then
          let d := tagToDiscrNat tn tagS dn bits
          if listContainsNat d ety'.discriminants then
            some ⟨.enumScalar ety' dn, .enumScalar (.imm (BitVec.ofNat dn d))⟩
          else none
        else none
    | _, _ => none
  | _, _ => none

/-- Computable operand lookup in `AEnv` (or constant evaluation). -/
@[expose] public def evalOperandAVal {V : Ty → Type} {locals : List ATy}
    (env : AEnv V locals) : Operand → Option ((a : ATy) × AVal V a)
  | .copy p | .move p =>
    if p.projection.isEmpty then AEnv.get? env p.localId else none
  | .constant c => evalConstAVal c

/-! ## 2. Repeat-Signature Label Lookup & Block Helpers -/

/-- Look up label `idx` inside `Tup L (List.replicate k ts)`. -/
@[expose] public def lookupRepLabel {L : List Ty → Type} {ts : List Ty} :
    (k : Nat) → Tup L (List.replicate k ts) → Nat → Option (L ts)
  | 0, (), _ => none
  | _ + 1, (j, _), 0 => some j
  | k + 1, (_, js), idx + 1 => lookupRepLabel k js idx

/-- Emit a jump to block `target` passing packed local state `env`, or `.hlt` if out of bounds. -/
@[expose] public def jumpBlock {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {locals : List ATy} {numBlocks : Nat}
    (Js : Tup L (List.replicate numBlocks (flatTysList locals)))
    (target : BasicBlockId) (env : AEnv V locals) : Expr V L rs :=
  match lookupRepLabel numBlocks Js target with
  | some j => .jump j (AEnv.pack env)
  | none => .hlt

/-! ## 3. Scalar OpCode Emission Helpers -/

/-- Emit a single-result operation. -/
@[expose] public def letOp1 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t r : Ty}
    (c : OpCode [t] [r]) (a : Arg V t) (k : Arg V r → Expr V L rs) : Expr V L rs :=
  .let_ (op1 c a) (fun (v, ()) => k (.var v))

/-- Emit a two-operand single-result operation. -/
@[expose] public def letOp2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t u r : Ty}
    (c : OpCode [t, u] [r]) (a : Arg V t) (b : Arg V u)
    (k : Arg V r → Expr V L rs) : Expr V L rs :=
  .let_ (op2 c a b) (fun (v, ()) => k (.var v))

/-- Emit a two-operand two-result operation. -/
@[expose] public def letOp2_2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {t u r1 r2 : Ty} (c : OpCode [t, u] [r1, r2]) (a : Arg V t) (b : Arg V u)
    (k : Arg V r1 → Arg V r2 → Expr V L rs) : Expr V L rs :=
  .let_ (op2 c a b) (fun (v1, v2, ()) => k (.var v1) (.var v2))

/-- Emit a three-operand single-result operation. -/
@[expose] public def letOp3 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t u w r : Ty}
    (c : OpCode [t, u, w] [r]) (a : Arg V t) (b : Arg V u) (d : Arg V w)
    (k : Arg V r → Expr V L rs) : Expr V L rs :=
  .let_ (op3 c a b d) (fun (v, ()) => k (.var v))

/-- Emit a three-operand two-result operation (`addc`/`subb`). -/
@[expose] public def letOp3_2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {t u w r1 r2 : Ty} (c : OpCode [t, u, w] [r1, r2]) (a : Arg V t) (b : Arg V u) (d : Arg V w)
    (k : Arg V r1 → Arg V r2 → Expr V L rs) : Expr V L rs :=
  .let_ (op3 c a b d) (fun (v1, v2, ()) => k (.var v1) (.var v2))

/-- Coerce an integer bitvector of width `nr` to width `nl` via `zext`/`trunc`/id for shifts. -/
@[expose] public def coerceShiftAmt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (nr nl : Nat) (r : Arg V (.bits nr))
    (k : Arg V (.bits nl) → Expr V L rs) : Expr V L rs :=
  if h : nr = nl then
    k (h ▸ r)
  else if nr < nl then
    letOp1 (.zext nr nl) r k
  else
    letOp1 (.trunc nr nl) r k

/-- Emit a three-way comparison returning `i8` (`255 = Less`, `0 = Equal`, `1 = Greater`). -/
@[expose] public def emitCmpOrdering {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (signed : Bool) (a b : Arg V (.bits n))
    (k : Arg V i8 → Expr V L rs) : Expr V L rs :=
  let ltOp : CmpOp := if signed then .slt else .ult
  let gtOp : CmpOp := if signed then .sgt else .ugt
  letOp2 (.cmp ltOp (.bits n)) a b fun isLt =>
    letOp2 (.cmp gtOp (.bits n)) a b fun isGt =>
      letOp3 (.select i8) isGt (.imm 1#8) (.imm 0#8) fun geOrEq =>
        letOp3 (.select i8) isLt (.imm 255#8) geOrEq k

/-- Emit overflowing addition (`addWithOverflow`) for signed or unsigned `n`-bit integers. -/
@[expose] public def emitAddOv {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (signed : Bool) (a b : Arg V (.bits n))
    (k : Arg V (.bits n) → Arg V .bool → Expr V L rs) : Expr V L rs :=
  if signed then
    letOp2 (.add (.bits n)) a b fun r =>
      letOp2 (.xor (.bits n)) a r fun t1 =>
        letOp2 (.xor (.bits n)) b r fun t2 =>
          letOp2 (.and (.bits n)) t1 t2 fun t3 =>
            letOp2 (.cmp .slt (.bits n)) t3 (.imm 0#n) fun ov =>
              k r ov
  else
    letOp3_2 (.addc n) a b (.imm false) k

/-- Emit overflowing subtraction (`subWithOverflow`) for signed or unsigned `n`-bit integers. -/
@[expose] public def emitSubOv {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (signed : Bool) (a b : Arg V (.bits n))
    (k : Arg V (.bits n) → Arg V .bool → Expr V L rs) : Expr V L rs :=
  if signed then
    letOp2 (.sub (.bits n)) a b fun r =>
      letOp2 (.xor (.bits n)) a b fun t1 =>
        letOp2 (.xor (.bits n)) a r fun t2 =>
          letOp2 (.and (.bits n)) t1 t2 fun t3 =>
            letOp2 (.cmp .slt (.bits n)) t3 (.imm 0#n) fun ov =>
              k r ov
  else
    letOp3_2 (.subb n) a b (.imm false) k

/-- Emit overflowing multiplication (`mulWithOverflow`) for signed or unsigned `n`-bit integers. -/
@[expose] public def emitMulOv {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (signed : Bool) (a b : Arg V (.bits n))
    (k : Arg V (.bits n) → Arg V .bool → Expr V L rs) : Expr V L rs :=
  if signed then
    letOp2_2 (.smulw n) a b fun lo hi =>
      letOp2 (.ashr (.bits n)) lo (.imm (BitVec.ofNat n (n - 1))) fun se =>
        letOp2 (.cmp .ne (.bits n)) hi se fun ov =>
          k lo ov
  else
    letOp2_2 (.umulw n) a b fun lo hi =>
      letOp2 (.cmp .ne (.bits n)) hi (.imm 0#n) fun ov =>
        k lo ov

/-- Emit a binary integer operation on `n`-bit operands (non-shift). -/
@[expose] public def emitIntBinOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : BinOp) (w : IntWidth) (s : Bool) (n : Nat)
    (a b : Arg V (.bits n)) (dstTy : ATy)
    (k : AVal V dstTy → Expr V L rs) : Expr V L rs :=
  match op, dstTy with
  | .add, .int wd sd nd | .addUnchecked, .int wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      letOp2 (.add (.bits n)) a b fun r => k (.int (hn ▸ r))
    else .hlt
  | .sub, .int wd sd nd | .subUnchecked, .int wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      letOp2 (.sub (.bits n)) a b fun r => k (.int (hn ▸ r))
    else .hlt
  | .mul, .int wd sd nd | .mulUnchecked, .int wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      letOp2 (.mul (.bits n)) a b fun r => k (.int (hn ▸ r))
    else .hlt
  | .div, .int wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      letOp2 (if s then .sdiv n else .udiv n) a b fun r => k (.int (hn ▸ r))
    else .hlt
  | .rem, .int wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      letOp2 (if s then .srem n else .urem n) a b fun r => k (.int (hn ▸ r))
    else .hlt
  | .bitAnd, .int wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      letOp2 (.and (.bits n)) a b fun r => k (.int (hn ▸ r))
    else .hlt
  | .bitOr, .int wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      letOp2 (.or (.bits n)) a b fun r => k (.int (hn ▸ r))
    else .hlt
  | .bitXor, .int wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      letOp2 (.xor (.bits n)) a b fun r => k (.int (hn ▸ r))
    else .hlt
  | .eq, .bool => letOp2 (.cmp .eq (.bits n)) a b fun r => k (.bool r)
  | .ne, .bool => letOp2 (.cmp .ne (.bits n)) a b fun r => k (.bool r)
  | .lt, .bool => letOp2 (.cmp (if s then .slt else .ult) (.bits n)) a b fun r => k (.bool r)
  | .le, .bool => letOp2 (.cmp (if s then .sle else .ule) (.bits n)) a b fun r => k (.bool r)
  | .gt, .bool => letOp2 (.cmp (if s then .sgt else .ugt) (.bits n)) a b fun r => k (.bool r)
  | .ge, .bool => letOp2 (.cmp (if s then .sge else .uge) (.bits n)) a b fun r => k (.bool r)
  | .cmp, .ordering => emitCmpOrdering n s a b fun r => k (.ordering r)
  | .addWithOverflow, .ovPair wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      emitAddOv n s a b fun r ov => k (.ovPair (hn ▸ r) ov)
    else .hlt
  | .subWithOverflow, .ovPair wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      emitSubOv n s a b fun r ov => k (.ovPair (hn ▸ r) ov)
    else .hlt
  | .mulWithOverflow, .ovPair wd sd nd =>
    if h : intWidthEq w wd && (s == sd) && (n == nd) then
      have hn : n = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      emitMulOv n s a b fun r ov => k (.ovPair (hn ▸ r) ov)
    else .hlt
  | _, _ => .hlt

/-- Emit a binary boolean operation. -/
@[expose] public def emitBoolBinOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : BinOp) (a b : Arg V .bool) (dstTy : ATy)
    (k : AVal V dstTy → Expr V L rs) : Expr V L rs :=
  match dstTy with
  | .bool =>
    match op with
    | .eq => letOp2 (.cmp .eq .bool) a b fun r => k (.bool r)
    | .ne => letOp2 (.cmp .ne .bool) a b fun r => k (.bool r)
    | .lt => letOp2 (.cmp .ult .bool) a b fun r => k (.bool r)
    | .le => letOp2 (.cmp .ule .bool) a b fun r => k (.bool r)
    | .gt => letOp2 (.cmp .ugt .bool) a b fun r => k (.bool r)
    | .ge => letOp2 (.cmp .uge .bool) a b fun r => k (.bool r)
    | .bitAnd => letOp2 (.and .bool) a b fun r => k (.bool r)
    | .bitOr => letOp2 (.or .bool) a b fun r => k (.bool r)
    | .bitXor => letOp2 (.xor .bool) a b fun r => k (.bool r)
    | _ => .hlt
  | _ => .hlt

/-- Emit a binary `char` comparison (`eq..ge`, `cmp`). -/
@[expose] public def emitCharBinOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : BinOp) (a b : Arg V i32) (dstTy : ATy)
    (k : AVal V dstTy → Expr V L rs) : Expr V L rs :=
  match op, dstTy with
  | .eq, .bool => letOp2 (.cmp .eq i32) a b fun r => k (.bool r)
  | .ne, .bool => letOp2 (.cmp .ne i32) a b fun r => k (.bool r)
  | .lt, .bool => letOp2 (.cmp .ult i32) a b fun r => k (.bool r)
  | .le, .bool => letOp2 (.cmp .ule i32) a b fun r => k (.bool r)
  | .gt, .bool => letOp2 (.cmp .ugt i32) a b fun r => k (.bool r)
  | .ge, .bool => letOp2 (.cmp .uge i32) a b fun r => k (.bool r)
  | .cmp, .ordering => emitCmpOrdering 32 false a b fun r => k (.ordering r)
  | _, _ => .hlt

/-- Emit a shift operation (`shl`/`shr`/`shlUnchecked`/`shrUnchecked`) with arbitrary RHS width. -/
@[expose] public def emitShiftBinOp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : BinOp) (wl : IntWidth) (sl : Bool) (nl nr : Nat)
    (a : Arg V (.bits nl)) (b : Arg V (.bits nr)) (dstTy : ATy)
    (k : AVal V dstTy → Expr V L rs) : Expr V L rs :=
  match dstTy with
  | .int wd sd nd =>
    if h : intWidthEq wl wd && (sl == sd) && (nl == nd) then
      have hn : nl = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
      coerceShiftAmt nr nl b fun amt =>
        let code : OpCode [.bits nl, .bits nl] [.bits nl] :=
          match op with
          | .shl | .shlUnchecked => .shl (.bits nl)
          | _ => if sl then .ashr (.bits nl) else .lshr (.bits nl)
        letOp2 code a amt fun r => k (.int (hn ▸ r))
    else .hlt
  | _ => .hlt

/-- Emit an `IntToInt` cast into `dstTy`. -/
@[expose] public def emitIntCast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {srcTy : ATy} (av : AVal V srcTy) (dstTy : ATy)
    (k : AVal V dstTy → Expr V L rs) : Expr V L rs :=
  match av with
  | .int (s := ss) (n := ns) v =>
    match dstTy with
    | .int _ _ nd =>
      if h : ns = nd then
        k (.int (h ▸ v))
      else if ns < nd then
        letOp1 (if ss then .sext ns nd else .zext ns nd) v fun r => k (.int r)
      else
        letOp1 (.trunc ns nd) v fun r => k (.int r)
    | .char =>
      if h : ns = 32 then
        k (.char (h ▸ v : Arg V (.bits 32)))
      else if ns < 32 then
        letOp1 (.zext ns 32) v fun r => k (.char r)
      else
        letOp1 (.trunc ns 32) v fun r => k (.char r)
    | _ => .hlt
  | .bool v =>
    match dstTy with
    | .int _ _ nd => letOp1 (.ofBool nd) v fun r => k (.int r)
    | .char => letOp1 (.ofBool 32) v fun r => k (.char r)
    | _ => .hlt
  | .char v =>
    match dstTy with
    | .int _ _ nd =>
      if h : 32 = nd then
        k (.int (h ▸ (v : Arg V (.bits 32))))
      else if 32 < nd then
        letOp1 (.zext 32 nd) v fun r => k (.int r)
      else
        letOp1 (.trunc 32 nd) v fun r => k (.int r)
    | .char => k (.char v)
    | _ => .hlt
  | _ => .hlt

/-- Emit a Profile v1 `Rvalue` in continuation-passing style. -/
@[expose] public def compileRvalueV1 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {locals : List ATy} (env : AEnv V locals) (dstTy : ATy) (rv : Rvalue)
    (k : AVal V dstTy → Expr V L rs) : Expr V L rs :=
  match rv with
  | .use opnd =>
    match evalOperandAVal env opnd with
    | none => .hlt
    | some ⟨srcTy, av⟩ =>
      if h : srcTy.beq dstTy = true then
        k ((ATy.beq_iff.mp h) ▸ av)
      else .hlt
  | .unaryOp .not opnd =>
    match evalOperandAVal env opnd with
    | none => .hlt
    | some ⟨_, av⟩ =>
      match av with
      | .bool v =>
        match dstTy with
        | .bool => letOp1 (.not .bool) v fun r => k (.bool r)
        | _ => .hlt
      | .int (w := ws) (s := ss) (n := ns) v =>
        match dstTy with
        | .int wd sd nd =>
          if h : intWidthEq ws wd && (ss == sd) && (ns == nd) then
            have hn : ns = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
            letOp1 (.not (.bits ns)) v fun r => k (.int (hn ▸ r))
          else .hlt
        | _ => .hlt
      | _ => .hlt
  | .unaryOp .neg opnd =>
    match evalOperandAVal env opnd with
    | none => .hlt
    | some ⟨_, av⟩ =>
      match av with
      | .int (w := ws) (s := true) (n := ns) v =>
        match dstTy with
        | .int wd true nd =>
          if h : intWidthEq ws wd && (ns == nd) then
            have hn : ns = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
            letOp1 (.neg (.bits ns)) v fun r => k (.int (hn ▸ r))
          else .hlt
        | _ => .hlt
      | _ => .hlt
  | .cast .intToInt opnd castTy =>
    match ATy.ofMirTy castTy with
    | none => .hlt
    | some cTy =>
      match evalOperandAVal env opnd with
      | none => .hlt
      | some ⟨_, av⟩ =>
        if cTy.beq dstTy then emitIntCast av dstTy k else .hlt
  | .discriminant place =>
    if !place.projection.isEmpty then .hlt
    else
      match AEnv.get? env place.localId with
      | none => .hlt
      | some ⟨_, av⟩ =>
        match av with
        | .ordering v =>
          match dstTy with
          | .int .i8 true 8 => k (.int v)
          | _ => .hlt
        | .enumZst (ety := ety) (dn := dn) (d0 := d0) =>
          match dstTy with
          | .int wd sd nd =>
            if intWidthEq ety.discrWidth wd && (ety.discrSigned == sd) && (dn == nd) then
              k (.int (.imm (BitVec.ofNat nd d0)))
            else .hlt
          | _ => .hlt
        | .enumScalar (ety := ety) (dn := dn) v =>
          match dstTy with
          | .int wd sd nd =>
            if h : intWidthEq ety.discrWidth wd && (ety.discrSigned == sd) && (dn == nd) then
              have hn : dn = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
              k (.int (hn ▸ v))
            else .hlt
          | _ => .hlt
        | _ => .hlt
  | .binaryOp op lhs rhs =>
    match evalOperandAVal env lhs with
    | none => .hlt
    | some ⟨_, avl⟩ =>
      match evalOperandAVal env rhs with
      | none => .hlt
      | some ⟨_, avr⟩ =>
        match avl with
        | .int (w := wl) (s := sl) (n := nl) a =>
          match avr with
          | .int (w := wr) (s := sr) (n := nr) b =>
            match op with
            | .shl | .shlUnchecked | .shr | .shrUnchecked =>
              emitShiftBinOp op wl sl nl nr a b dstTy k
            | _ =>
              if h : intWidthEq wl wr && (sl == sr) && (nl == nr) then
                have hn : nr = nl := (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2).symm
                emitIntBinOp op wl sl nl a (hn ▸ b) dstTy k
              else .hlt
          | _ => .hlt
        | .bool a =>
          match avr with
          | .bool b => emitBoolBinOp op a b dstTy k
          | _ => .hlt
        | .char a =>
          match avr with
          | .char b => emitCharBinOp op a b dstTy k
          | _ => .hlt
        | _ => .hlt
  | _ => .hlt

/-! ## 4. Callee Descriptor Table, Statements, Terminators & Whole-Body Lowering -/

/-- Compiled callee signature metadata indexed by `DefId`. -/
public structure CalleeSig where
  name : Sym
  paramTys : List ATy
  retTy : ATy

/-- Evaluate call argument operands against `paramTys`, packing them into `Tup (Arg V)`. -/
@[expose] public def packCallArgs {V : Ty → Type} {locals : List ATy}
    (env : AEnv V locals) :
    (paramTys : List ATy) → List Operand → Option (Tup (Arg V) (flatTysList paramTys))
  | [], [] => some ()
  | pTy :: restTys, opnd :: restOps =>
    match evalOperandAVal env opnd, packCallArgs env restTys restOps with
    | some ⟨a, av⟩, some restPacked =>
      if h : a.beq pTy = true then
        let av' : AVal V pTy := (ATy.beq_iff.mp h) ▸ av
        some (tupAppend av'.toTup restPacked)
      else none
    | _, _ => none
  | _, _ => none

/-- Emit a `SwitchInt` branch chain over `branches` falling back to `otherwise`. -/
@[expose] public def emitSwitchInt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {locals : List ATy} {numBlocks : Nat}
    (Js : Tup L (List.replicate numBlocks (flatTysList locals)))
    (env : AEnv V locals) (otherwise : BasicBlockId) {a : ATy} (av : AVal V a) :
    List (BitVec 128 × BasicBlockId) → Expr V L rs
  | [] => jumpBlock Js otherwise env
  | (cb, tgt) :: rest =>
    match av with
    | .int (w := w) (s := s) (n := n) dv =>
      if cb.toNat < 2 ^ n then
        letOp2 (.cmp .eq (.bits n)) dv (.imm (BitVec.ofNat n cb.toNat)) fun eqB =>
          .jnz eqB (jumpBlock Js tgt env)
            (emitSwitchInt Js env otherwise (a := .int w s n) (.int dv) rest)
      else .hlt
    | .bool dv =>
      if cb.toNat == 0 then
        .jnz dv (emitSwitchInt Js env otherwise (.bool dv) rest) (jumpBlock Js tgt env)
      else if cb.toNat == 1 then
        .jnz dv (jumpBlock Js tgt env) (emitSwitchInt Js env otherwise (.bool dv) rest)
      else .hlt
    | .char dv =>
      if cb.toNat < 2 ^ 32 && isUnicodeScalarC cb.toNat then
        letOp2 (.cmp .eq i32) dv (.imm (BitVec.ofNat 32 cb.toNat)) fun eqB =>
          .jnz eqB (jumpBlock Js tgt env) (emitSwitchInt Js env otherwise (.char dv) rest)
      else .hlt
    | _ => .hlt

/-- Emit a Profile v1 basic block terminator. -/
@[expose] public def compileTermV1 {V : Ty → Type} {L : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig)
    (Js : Tup L (List.replicate numBlocks (flatTysList locals)))
    (env : AEnv V locals) : TerminatorKind → Expr V L retTy.flatTys
  | .goto tgt => jumpBlock Js tgt env
  | .return_ =>
    match AEnv.get? env 0 with
    | some ⟨a0, av0⟩ =>
      if h : a0.beq retTy = true then
        .ret (((ATy.beq_iff.mp h) ▸ av0).toTup)
      else .hlt
    | none => .hlt
  | .unreachable => .hlt
  | .assert _ _ _ tgt _ =>
    -- Under `WellFormed`, every reachable `Assert` holds; emit ZERO branch (CT-safe).
    jumpBlock Js tgt env
  | .switchInt discr targets =>
    match evalOperandAVal env discr with
    | some ⟨_, av⟩ => emitSwitchInt Js env targets.otherwise av targets.branches
    | none => .hlt
  | .sysrootCall op args dst (some tgt) _ =>
    if !dst.projection.isEmpty then .hlt
    else
      match args with
      | [lhs, rhs] =>
        match wBits op.width with
        | none => .hlt
        | some n =>
          let dstTy : ATy := .int op.width op.signed n
          match evalOperandAVal env lhs with
          | none => .hlt
          | some ⟨_, avl⟩ =>
            match evalOperandAVal env rhs with
            | none => .hlt
            | some ⟨_, avr⟩ =>
              match avl with
              | .int (w := wl) (s := sl) (n := nl) a =>
                match avr with
                | .int (w := wr) (s := sr) (n := nr) b =>
                  if h1 : intWidthEq wl op.width && (sl == op.signed) && (nl == n) then
                    if h2 : intWidthEq wr op.width && (sr == op.signed) && (nr == n) then
                      have hnl : nl = n := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h1).2
                      have hnr : nr = n := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h2).2
                      let code : OpCode [.bits n, .bits n] [.bits n] :=
                        match op.kind with
                        | .uncheckedAdd | .wrappingAdd => .add (.bits n)
                        | .uncheckedSub | .wrappingSub => .sub (.bits n)
                        | .uncheckedMul | .wrappingMul => .mul (.bits n)
                      letOp2 code (hnl ▸ a) (hnr ▸ b) fun r =>
                        match AEnv.set? env dst.localId dstTy (.int r) with
                        | some env' => jumpBlock Js tgt env'
                        | none => .hlt
                    else .hlt
                  else .hlt
                | _ => .hlt
              | _ => .hlt
      | _ => .hlt
  | .call callee args dst (some tgt) _ =>
    if !dst.projection.isEmpty then .hlt
    else
      match calleeTable callee with
      | none => .hlt
      | some csig =>
        match packCallArgs env csig.paramTys args with
        | none => .hlt
        | some packedArgs =>
          .call csig.name packedArgs fun resTup =>
            let resVal := AVal.ofTup csig.retTy resTup
            match AEnv.set? env dst.localId csig.retTy resVal with
            | some env' => jumpBlock Js tgt env'
            | none => .hlt
  | _ => .hlt

/-- Emit the statement list of a Profile v1 basic block followed by its terminator. -/
@[expose] public def compileStmtsV1 {V : Ty → Type} {L : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig)
    (Js : Tup L (List.replicate numBlocks (flatTysList locals)))
    (term : TerminatorKind) :
    List StatementKind → AEnv V locals → Expr V L retTy.flatTys
  | [], env => compileTermV1 calleeTable Js env term
  | stmt :: rest, env =>
    match stmt with
    | .nop | .storageLive _ | .storageDead _ =>
      compileStmtsV1 calleeTable Js term rest env
    | .assign dst rv =>
      if !dst.projection.isEmpty then .hlt
      else
        match AEnv.get? env dst.localId with
        | none => .hlt
        | some ⟨dstTy, _⟩ =>
          compileRvalueV1 env dstTy rv fun av =>
            match AEnv.set? env dst.localId dstTy av with
            | some env' => compileStmtsV1 calleeTable Js term rest env'
            | none => .hlt
    | _ => .hlt

/-- Build `Blocks` for a list of basic blocks, all sharing state signature `flatTysList locals`. -/
@[expose] public def compileBlocksV1 {V : Ty → Type} {L : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig)
    (Js : Tup L (List.replicate numBlocks (flatTysList locals))) :
    (bbs : List BasicBlock) →
    Blocks V L retTy.flatTys (List.replicate bbs.length (flatTysList locals))
  | [] => .nil
  | bb :: rest =>
    .cons
      (fun stTup => compileStmtsV1 calleeTable Js bb.terminator bb.statements
        (AEnv.unpack locals stTup))
      (compileBlocksV1 calleeTable Js rest)

/-- Initialize local environment at function entry: `_0` gets default, `_1..argCount` get
unpacked function parameters, remaining locals get defaults. -/
@[expose] public def initEntryEnv {V : Ty → Type}
    (retTy : ATy) (paramTys restTys : List ATy)
    (paramTup : Tup V (flatTysList paramTys)) :
    AEnv V (retTy :: (paramTys ++ restTys)) :=
  let rec go : (ps : List ATy) → Tup V (flatTysList ps) → AEnv V (ps ++ restTys)
    | [], () => AEnv.defaultEnv restTys
    | p :: ps, t =>
      let (hd, tl) := tupSplit p.flatTys t
      (AVal.ofTup p hd, go ps tl)
  (AVal.default retTy, go paramTys paramTup)

/-- Compile a single validated Profile v1 body into a `LeanQbe.T.Func`. -/
@[expose] public def compileBodyFuncV1 (calleeTable : DefId → Option CalleeSig)
    (retTy : ATy) (paramTys restTys : List ATy) (bbs : List BasicBlock) :
    Func (flatTysList paramTys) retTy.flatTys :=
  fun _ _ paramTup =>
    let locals := retTy :: (paramTys ++ restTys)
    let initEnv := initEntryEnv retTy paramTys restTys paramTup
    .group (sig := List.replicate bbs.length (flatTysList locals))
      (fun Js => compileBlocksV1 calleeTable Js bbs)
      (fun Js => jumpBlock Js 0 initEnv)

/-! ## 5. Computable Validation, Topological Sort & Whole-Program Compilation -/

/-- Parse all local types of a body as Profile v1 `ATy`s. -/
@[expose] public def parseLocalsV1 : List MirTy → Option (List ATy)
  | [] => some []
  | ty :: rest =>
    match ATy.ofMirTy ty, parseLocalsV1 rest with
    | some a, some as => if a.isV1 then some (a :: as) else none
    | _, _ => none

/-- Parsed Profile v1 body plan. -/
public structure ParsedBodyV1 where
  defId : DefId
  body : Body
  retTy : ATy
  paramTys : List ATy
  restTys : List ATy

/-- Extract the full local `ATy` list of a `ParsedBodyV1`. -/
@[expose] public def ParsedBodyV1.locals (pb : ParsedBodyV1) : List ATy :=
  pb.retTy :: (pb.paramTys ++ pb.restTys)

/-- Extract the `CalleeSig` of a `ParsedBodyV1`. -/
@[expose] public def ParsedBodyV1.sig (pb : ParsedBodyV1) : CalleeSig :=
  { name := pb.body.identity, paramTys := pb.paramTys, retTy := pb.retTy }

/-- Parse a `Body` into `ParsedBodyV1` (fails closed on external, empty, or unsupported bodies). -/
@[expose] public def parseBodyV1 (defId : DefId) (b : Body) : Option ParsedBodyV1 :=
  if b.isExternal || b.basicBlocks.isEmpty || b.identity.isEmpty ||
      !(b.argumentCount < b.locals.length) then
    none
  else
    match parseLocalsV1 b.locals with
    | some (retTy :: tail) =>
      let paramTys := tail.take b.argumentCount
      let restTys := tail.drop b.argumentCount
      some { defId, body := b, retTy, paramTys, restTys }
    | _ => none

/-- Collect direct intra-crate call `DefId`s referenced by a body. -/
@[expose] public def bodyCallsV1 (b : Body) : List DefId :=
  b.basicBlocks.foldl (fun acc bb =>
    match bb.terminator with
    | .call callee _ _ _ _ => callee :: acc
    | _ => acc) []

/-- Check that `x` appears in `xs`. -/
@[expose] public def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

/-- Computable Kahn topological sort ordering callees BEFORE callers (fails on cycles). -/
@[expose] public def topoSortLoop (edges : List (DefId × List DefId)) :
    Nat → List DefId → List (DefId × List DefId) → Option (List DefId)
  | 0, done, [] => some done.reverse
  | 0, _, _ :: _ => none
  | fuel + 1, done, remaining =>
    if remaining.isEmpty then some done.reverse
    else
      let ready := remaining.filter (fun p => p.2.all (fun c => memNat c done))
      if ready.isEmpty then none
      else
        let nextDone := ready.foldl (fun acc p => p.1 :: acc) done
        let nextRem := remaining.filter (fun p => !p.2.all (fun c => memNat c done))
        topoSortLoop edges fuel nextDone nextRem

/-- Check pairwise distinctness of strings. -/
@[expose] public def stringsNodup : List String → Bool
  | [] => true
  | s :: rest => (!rest.any (· == s)) && stringsNodup rest

/-- Look up a `ParsedBodyV1` by `DefId` in a list. -/
@[expose] public def findParsedV1 (pbs : List ParsedBodyV1) (id : DefId) : Option ParsedBodyV1 :=
  pbs.find? (fun pb => pb.defId == id)

/-- Static check that an operand uses only admitted V1 constant types (`<= 64`-bit). -/
@[expose] public def opndSupportedV1 : Operand → Bool
  | .copy p | .move p => p.projection.isEmpty
  | .constant c =>
    match ATy.ofMirTy c.ty with
    | some a => a.isV1
    | none => false

/-- Check that a terminator's intra-crate call targets are in `allowedIds` and all operands/types
match the compiled fragment. -/
@[expose] public def termCallsIn (allowedIds : List DefId) : TerminatorKind → Bool
  | .call callee args dst (some _) _ =>
    memNat callee allowedIds && dst.projection.isEmpty && args.all opndSupportedV1
  | .call _ _ _ none _ => false
  | .goto _ | .return_ | .unreachable | .assert _ _ _ _ _ => true
  | .switchInt discr _ => opndSupportedV1 discr
  | .sysrootCall op args dst (some _) _ =>
    (wBits op.width).isSome && dst.projection.isEmpty && args.all opndSupportedV1
  | _ => false

/-- Static check that a Profile v1 statement is in the supported compiler fragment. -/
@[expose] public def stmtSupportedV1 (locals : List ATy) : StatementKind → Bool
  | .nop | .storageLive _ | .storageDead _ => true
  | .assign dst rv =>
    if !dst.projection.isEmpty then false
    else
      match locals[dst.localId]? with
      | none => false
      | some _ =>
        match rv with
        | .use o => opndSupportedV1 o
        | .binaryOp _ l r => opndSupportedV1 l && opndSupportedV1 r
        | .unaryOp .not o | .unaryOp .neg o => opndSupportedV1 o
        | .cast .intToInt o castTy =>
          opndSupportedV1 o &&
            match ATy.ofMirTy castTy with
            | some a => a.isV1
            | none => false
        | .discriminant p => p.projection.isEmpty
        | _ => false
  | _ => false

/-- Check that every basic block in `b` only calls `allowedIds`, has `cleanup = false`, and uses
supported Profile v1 statements. -/
@[expose] public def bodyCallsOnlyIn (allowedIds : List DefId) (locals : List ATy)
    (b : Body) : Bool :=
  b.basicBlocks.all (fun bb =>
    !bb.cleanup &&
    bb.statements.all (stmtSupportedV1 locals) &&
    termCallsIn allowedIds bb.terminator)

/-- Compile a `ParsedBodyV1` to a `LeanQbe.T.Fn`. -/
@[expose] public def compileParsedBodyV1 (calleeTable : DefId → Option CalleeSig)
    (pb : ParsedBodyV1) : Fn :=
  { name := pb.body.identity
    as := flatTysList pb.paramTys
    rs := pb.retTy.flatTys
    body := compileBodyFuncV1 calleeTable pb.retTy pb.paramTys pb.restTys pb.body.basicBlocks }

/-- Verify that every body in the topologically sorted list only calls earlier bodies. -/
@[expose] public def checkOrderedBodiesV1 (pbs : List ParsedBodyV1)
    (order : List DefId) : Option (List ParsedBodyV1) :=
  let rec go (seen : List DefId) : List DefId → Option (List ParsedBodyV1)
    | [] => some []
    | id :: rest =>
      match findParsedV1 pbs id with
      | none => none
      | some pb =>
        if !bodyCallsOnlyIn seen pb.locals pb.body then none
        else (go (id :: seen) rest).map (pb :: ·)
  go [] order

/-- Parse all bodies of `p.bodies` indexed by `DefId`. -/
@[expose] public def parseAllBodiesV1 (bodies : List Body) : Option (List ParsedBodyV1) :=
  let rec go (idx : Nat) : List Body → Option (List ParsedBodyV1)
    | [] => some []
    | b :: rest =>
      match parseBodyV1 idx b, go (idx + 1) rest with
      | some pb, some pbs => some (pb :: pbs)
      | _, _ => none
  go 0 bodies

/-- Once-and-for-all computable Profile v1 compiler from Anneal `Program` to `LeanQbe.T.Module`.
Fails closed on unsupported types/ops, wrong profile/pointer width, duplicate identities, or
cyclic intra-crate calls. -/
@[expose] public def compileProgV1 (p : Program) : Except String LeanQbe.T.Module :=
  if p.pointerWidthBits != 64 then
    .error "anneal_qbe: pointerWidthBits must be 64"
  else if p.mirProfileVersion != 1 then
    .error "anneal_qbe: compileProgV1 requires mirProfileVersion = 1"
  else if p.bodies.isEmpty then
    .error "anneal_qbe: program has no bodies"
  else if !(p.entryDefId < p.bodies.length) then
    .error "anneal_qbe: entryDefId out of bounds"
  else if !stringsNodup (p.bodies.map Body.identity) then
    .error "anneal_qbe: duplicate body identities"
  else
    match parseAllBodiesV1 p.bodies with
    | none => .error "anneal_qbe: unsupported local type or body metadata"
    | some pbs =>
      let edges := pbs.map (fun pb => (pb.defId, bodyCallsV1 pb.body))
      match topoSortLoop edges (pbs.length + 1) [] edges with
      | none => .error "anneal_qbe: cyclic or out-of-bounds intra-crate call graph"
      | some order =>
        match checkOrderedBodiesV1 pbs order with
        | none => .error "anneal_qbe: unsupported terminator or call ordering violation"
        | some ordered =>
          if !stringsNodup (ordered.map (fun pb => pb.body.identity)) then
            .error "anneal_qbe: duplicate body identities in compiled order"
          else
            let calleeTable : DefId → Option CalleeSig :=
              fun id => (findParsedV1 pbs id).map ParsedBodyV1.sig
            let fns := ordered.map (compileParsedBodyV1 calleeTable)
            .ok { fns := fns, externs := [], exits := [] }

end AnnealQbe
