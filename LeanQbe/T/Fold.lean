module

public import LeanQbe.T.OptUtil

/-!
# Constant folding, trivial-op simplification, algebraic rules, and strength reduction

PHOAS-to-PHOAS optimisation pass `fold : Nat → Expr (FVal V) L rs → Expr V L rs` where
`FVal V t` carries a replacement operand `out : Arg V t`, a `V`-independent symbolic key
`key : FKey t` (`FKey t = Arg K t`, `K _ = Nat`) so equal variables (`a.fkey == b.fkey`) can be
detected without `DecidableEq V`, and optional `sext`/`zext` provenance `ext : ExtDef V t` for
width-narrowing comparisons.

1. **Constant folding (`OpCode.eval?`)**: evaluates all 64 `OpCode` constructors when all operands
   are immediate and preconditions hold (preserving UB `False` by keeping undefined constant ops).
   For IEEE float operations returning NaN, folds deterministically to the canonical quiet NaN
   `canonNaN f` (`UnpackedFloat.packedNaN`), which refines the universal NaN quantification in `wp`.
2. **Instruction elimination (`Op.simpAct`)**:
   - constant folding (including multi-result ops `addc`, `subb`, `umulw`, `smulw`, `unpair`);
   - `copy t a → a`, `bitcast t t h a → a`, `zext/sext/trunc n n a → a`, `neg .bool a → a`;
   - leaf-wise annihilators, identities, and self-rules across `.bool`, `.bits n`, and non-float
     `pair`/vector trees (`add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `lshr`, `ashr`, `rotl`,
     `rotr`, `cmp`, `select`, `blend`, `ternlog`, `addc`, `subb`, `umulw`, `smulw`, `udiv`/`sdiv`,
     `urem`/`srem`, `udiv0`/`sdiv0`);
   - extreme-bound scalar `.bits` comparison folds (`x <u 0 → false`, `x ≥u 0 → true`,
     `x >u allOnes → false`, `x ≤u allOnes → true`, `x <s intMin → false`, `x ≥s intMin → true`,
     `x >s intMax → false`, `x ≤s intMax → true`), after optional `sext`/`zext` narrowing.
3. **Strength reduction & compare canonicalization (`Op.rewrite`, `Op.foldRewrite`)**:
   - leaf-wise power-of-two `mul t a (2^m) → shl t a m` (both operand orders, scalar & vector);
   - power-of-two `udiv n a (2^m) → lshr n a m` and `urem n a (2^m) → and n a (2^m - 1)`;
   - immediate-on-right `cmp` orientation (`c op x → x op.swap c`), `sext`/`zext` compare width
     narrowing (`cmp (sext m n x) c → cmp x c'`, `cmp (zext m n x) c → cmp_u x c'`, and
     matching-width `ext`-vs-`ext`), and immediate comparison normalization (`x >u 0 → x ≠ 0`,
     `x ≤u 0 → x = 0`, `x >u c → x ≥u c+1`, `x ≤u c → x <u c+1`, `x >s c → x ≥s c+1`,
     `x ≤s c → x <s c+1`) so x64 flag coloring never swaps immediates back onto the left.
4. **Static branches**: `jnz (.imm b) t e` keeps only the taken branch.

Correctness (`LeanQbe/T/FoldLemmas.lean`): `fold_wp`, `fold_wf`, `Func.fold_spec`, `Func.fold_wf`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T

set_option genCtorIdx true in
/-- Kind of widening extension tracked by `ExtDef`. -/
inductive ExtKind
  | sext
  | zext
  deriving DecidableEq

/-- Opcode corresponding to an `ExtKind`. -/
def ExtKind.toOpCode (k : ExtKind) (m n : Nat) : OpCode [.bits m] [.bits n] :=
  ExtKind.casesOn k (.sext m n) (.zext m n)

/-- Provenance recording that a `.bits n` value was produced by `sext m n` or `zext m n` with
`0 < m < n`. -/
structure BitsExt (V : Ty → Type) (n : Nat) : Type where
  kind : ExtKind
  m : Nat
  hpos : 0 < m
  hlt : m < n
  src : Arg V (.bits m)
  srcKey : FKey (.bits m)

/-- Type-indexed extension provenance: `Option (BitsExt V n)` for `.bits n`, trivial otherwise. -/
def ExtDef (V : Ty → Type) (t : Ty) : Type :=
  Ty.casesOn t Unit (fun n => Option (BitsExt V n)) (fun _ => Unit) (fun _ _ => Unit)

/-- Absence of extension provenance at any type `t`. -/
def ExtDef.none {V : Ty → Type} {t : Ty} : ExtDef V t :=
  Ty.casesOn (motive := fun t => ExtDef V t) t () (fun _ => Option.none) (fun _ => ())
    (fun _ _ => ())

set_option genCtorIdx true in
/-- Kind of unary involution tracked by `UnInv`. -/
inductive InvKind
  | not_
  | bswap
  | rbit
  deriving DecidableEq

/-- Provenance recording that a value was produced by a pure unary involution on `src`. -/
structure UnInv (V : Ty → Type) (t : Ty) : Type where
  kind : InvKind
  src : Arg V t
  srcKey : FKey t

set_option genCtorIdx true in
/-- Provenance for scalar `.bits n` carry (`addc`), borrow (`subb`), and 64×64→128 wide-multiply
(`umulw`) idiom recognition in `fold`. -/
inductive BitsIdiom (V : Ty → Type) : Nat → Type
  | none {n : Nat} : BitsIdiom V n
  | addPlain {n : Nat} (a b : Arg V (.bits n)) (ak bk : FKey (.bits n)) : BitsIdiom V n
  | subPlain {n : Nat} (a b : Arg V (.bits n)) (ak bk : FKey (.bits n)) : BitsIdiom V n
  | addcSum {n : Nat} (a b : Arg V (.bits n)) (ak bk : FKey (.bits n))
      (cout : Arg V .bool) (coutKey : FKey .bool) : BitsIdiom V n
  | subbDiff {n : Nat} (a b : Arg V (.bits n)) (ak bk : FKey (.bits n))
      (bout : Arg V .bool) (boutKey : FKey .bool) : BitsIdiom V n
  | addcChain {n : Nat} (s1Key : FKey (.bits n)) (c1Key : FKey .bool)
      (cout : Arg V .bool) (coutKey : FKey .bool) : BitsIdiom V n
  | ofBoolVal {n : Nat} (hpos : 0 < n) (c : Arg V .bool) (ck : FKey .bool) : BitsIdiom V n
  | selectConst {n : Nat} (cond : Arg V .bool) (condKey : FKey .bool)
      (tVal fVal : BitVec n) : BitsIdiom V n
  | addOfBool {n : Nat} (hpos : 0 < n) (a : Arg V (.bits n)) (ak : FKey (.bits n))
      (c : Arg V .bool) (ck : FKey .bool) : BitsIdiom V n
  | subOfBool {n : Nat} (hpos : 0 < n) (a : Arg V (.bits n)) (ak : FKey (.bits n))
      (c : Arg V .bool) (ck : FKey .bool) : BitsIdiom V n
  | trunc64 (src : Arg V i64) (srcKey : FKey i64) : BitsIdiom V 32
  | half32 (isHi : Bool) (src : Arg V i64) (srcKey : FKey i64) : BitsIdiom V 64
  | mulSame32 (isHi : Bool) (a b : Arg V i64) (ak bk : FKey i64) : BitsIdiom V 64
  | mulLoHi32 (u w : Arg V i64) (uk wk : FKey i64) : BitsIdiom V 64
  | p00Lo32 (a b : Arg V i64) (ak bk : FKey i64) : BitsIdiom V 64
  | midPart (m0 m1 m2 : Bool) (a b : Arg V i64) (ak bk : FKey i64) : BitsIdiom V 64
  | midShl32 (a b : Arg V i64) (ak bk : FKey i64) : BitsIdiom V 64
  | crossSum32 (a b : Arg V i64) (ak bk : FKey i64) : BitsIdiom V 64
  | crossShl32 (a b : Arg V i64) (ak bk : FKey i64) : BitsIdiom V 64
  | hiPart (h0 h1 h2 h3 : Bool) (a b : Arg V i64) (ak bk : FKey i64) : BitsIdiom V 64

/-- Provenance for `.bool` carry/borrow chain flags in `fold`. -/
inductive BoolIdiom (V : Ty → Type) : Type
  | none : BoolIdiom V
  | chainFlag2 (c1Key : FKey .bool) (outFlag : Arg V .bool) (outKey : FKey .bool) : BoolIdiom V
  | carry1 (n : Nat) (a b : Arg V (.bits n)) (ak bk : FKey (.bits n)) : BoolIdiom V
  | borrow1 (n : Nat) (a b : Arg V (.bits n)) (ak bk : FKey (.bits n)) : BoolIdiom V
  | borrow2 (n : Nat) (a b : Arg V (.bits n)) (ak bk : FKey (.bits n))
      (bin : Arg V .bool) (bink : FKey .bool) : BoolIdiom V

/-- Type-indexed idiom provenance: `BitsIdiom` for `.bits n`, `BoolIdiom` for `.bool`, trivial
otherwise. -/
@[reducible] def IdiomDef (V : Ty → Type) (t : Ty) : Type :=
  Ty.casesOn t (BoolIdiom V) (fun n => BitsIdiom V n) (fun _ => Unit) (fun _ _ => Unit)

/-- Absence of idiom provenance at any type `t`. -/
def IdiomDef.none {V : Ty → Type} {t : Ty} : IdiomDef V t :=
  Ty.casesOn (motive := fun t => IdiomDef V t) t BoolIdiom.none (fun _ => BitsIdiom.none)
    (fun _ => ()) (fun _ _ => ())

/-- Input representation of a value in `fold`: replacement operand, symbolic key, optional
extension provenance, optional unary-involution provenance, and optional carry/borrow/mulw
idiom provenance. -/
structure FVal (V : Ty → Type) (t : Ty) : Type where
  out : Arg V t
  key : FKey t
  ext : ExtDef V t := .none
  inv : Option (UnInv V t) := none
  idiom : IdiomDef V t := .none

/-- Wrap a fresh bound output variable `v` with symbolic key `next` and no provenance. -/
def FVal.fresh {V : Ty → Type} {t : Ty} (v : V t) (next : Nat) : FVal V t :=
  ⟨.var v, .var next, .none, none, .none⟩

/-- Output operand of an input operand. -/
def Arg.fout {V : Ty → Type} {t : Ty} (a : Arg (FVal V) t) : Arg V t :=
  Arg.casesOn a (fun p => p.out) Arg.imm

/-- Symbolic key of an input operand. -/
def Arg.fkey {V : Ty → Type} {t : Ty} (a : Arg (FVal V) t) : FKey t :=
  Arg.casesOn a (fun p => p.key) Arg.imm

/-- Monomorphic equality decision procedure for `FKey t` without boxed `Nat` closures. -/
@[inline] def fkeyDecEq {t : Ty} (a b : FKey t) : Decidable (a = b) :=
  Arg.casesOn (motive := fun x => Decidable (x = b)) a
    (fun x => Arg.casesOn (motive := fun y => Decidable (.var x = y)) b
      (fun y => if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl))
      (fun _ => isFalse (fun e => by cases e)))
    (fun x => Arg.casesOn (motive := fun y => Decidable (.imm x = y)) b
      (fun _ => isFalse (fun e => by cases e))
      (fun y =>
        letI := Val.decEq t
        if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)))

instance (priority := high) {t : Ty} : DecidableEq (FKey t) := fkeyDecEq

/-- Extension provenance of an input operand. -/
def Arg.fext {V : Ty → Type} {t : Ty} (a : Arg (FVal V) t) : ExtDef V t :=
  Arg.casesOn a (fun p => p.ext) (fun _ => .none)

/-- Involution provenance of an input operand. -/
def Arg.finv {V : Ty → Type} {t : Ty} (a : Arg (FVal V) t) : Option (UnInv V t) :=
  Arg.casesOn a (fun p => p.inv) (fun _ => none)

/-- Idiom provenance of an input operand. -/
def Arg.fidiom {V : Ty → Type} {t : Ty} (a : Arg (FVal V) t) : IdiomDef V t :=
  Arg.casesOn a (fun p => p.idiom) (fun _ => .none)

/-- Constant `FVal` carrying immediate `c`. -/
def fimm {V : Ty → Type} {t : Ty} (c : Val t) : FVal V t :=
  ⟨.imm c, .imm c, .none, none, .none⟩

/-- Dummy `FVal` carrying symbolic key `.var id` for bounded straight-line lookahead. -/
def dummyFVal {V : Ty → Type} {t : Ty} (id : Nat) : FVal V t :=
  ⟨.imm default, .var id, .none, none, .none⟩

/-- Tuple of dummy `FVal`s starting at symbolic key `next`. -/
def dummyFVals {V : Ty → Type} (ts : List Ty) (next : Nat) : Tup (FVal V) ts :=
  List.casesOn (motive := fun s => Tup (FVal V) s) ts () fun _ ts' =>
    (dummyFVal next, dummyFVals ts' (next + 1))
termination_by structural ts

/-- Promote an `Arg (FVal V) t` to `FVal V t`, preserving extension provenance on variables. -/
def Arg.fpair {V : Ty → Type} {t : Ty} (a : Arg (FVal V) t) : FVal V t :=
  Arg.casesOn a (fun p => p) fimm

/-- Wrap bound output variables `xs : Tup V ts` into fresh `FVal V`s starting at `next`. -/
abbrev freshFVals {V : Ty → Type} : (ts : List Ty) → Tup V ts → Nat → Tup (FVal V) ts :=
  tupFreshWith fun x next => FVal.fresh x next

/-! ## Canonical quiet NaN and total computable `OpCode` constant evaluator -/

/-- Canonical quiet NaN bit representation in IEEE format `f`. -/
def canonNaN (f : Fmt) : BitVec f.width :=
  (Float.Model.UnpackedFloat.packedNaN f.format).cast (Fmt.format_numBits f)

def evalFloatLeaf1 (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (f : Fmt) (a : BitVec f.width) : BitVec f.width :=
  let res := op f.format (unpackFloat f a)
  if res.isNaN then canonNaN f else packFloat f res

def evalFloatLeaf2 (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (f : Fmt) (a b : BitVec f.width) : BitVec f.width :=
  let res := op f.format (unpackFloat f a) (unpackFloat f b)
  if res.isNaN then canonNaN f else packFloat f res

def evalFloatLeaf3 (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (f : Fmt) (a b c : BitVec f.width) : BitVec f.width :=
  let res := op f.format (unpackFloat f a) (unpackFloat f b) (unpackFloat f c)
  if res.isNaN then canonNaN f else packFloat f res

def evalFloat1 (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (t : Ty) → Val t → Option (Val t)
  | .float f, a => some (evalFloatLeaf1 op f a)
  | .pair s u, a => do
    let r1 ← evalFloat1 op s a.1
    let r2 ← evalFloat1 op u a.2
    pure (r1, r2)
  | .bool, a => some a
  | .bits _, a => some a

def evalFloat2 (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (t : Ty) → Val t → Val t → Option (Val t)
  | .float f, a, b => some (evalFloatLeaf2 op f a b)
  | .pair s u, a, b => do
    let r1 ← evalFloat2 op s a.1 b.1
    let r2 ← evalFloat2 op u a.2 b.2
    pure (r1, r2)
  | .bool, a, _ => some a
  | .bits _, a, _ => some a

def evalFloat3 (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (t : Ty) → Val t → Val t → Val t → Option (Val t)
  | .float f, a, b, c => some (evalFloatLeaf3 op f a b c)
  | .pair s u, a, b, c => do
    let r1 ← evalFloat3 op s a.1 b.1 c.1
    let r2 ← evalFloat3 op u a.2 b.2 c.2
    pure (r1, r2)
  | .bool, a, _, _ => some a
  | .bits _, a, _, _ => some a

def evalConvertFloat (src dst : Fmt) (b : BitVec src.width) : BitVec dst.width :=
  match unpackFloat src b with
  | .notANumber => canonNaN dst
  | .finite s m e _ => packFloat dst (Float.Model.UnpackedFloat.round dst.format s m e)
  | u => packFloat dst u

def evalConvertFloatTree : (s d : Ty) → Val s → Val d
  | .float f, .float g, a => evalConvertFloat f g a
  | .pair s1 s2, .pair d1 d2, (a1, a2) =>
    (evalConvertFloatTree s1 d1 a1, evalConvertFloatTree s2 d2 a2)
  | _, d, _ => (Val.inhabited d).default

/-- Evaluate an `OpCode` on concrete operand values when defined.
Returns `none` on UB so undefined constant operations are kept in the IR.
For float NaN results, returns `canonNaN` as a valid refinement of `OpCode.wp`. -/
def OpCode.eval? {sig rs : List Ty} (code : OpCode sig rs) : Tup Val sig → Option (Tup Val rs) :=
  OpCode.casesOn (motive := fun s r _ => Tup Val s → Option (Tup Val r)) code
    (fun _ x => some (x.1, ()))
    (fun t x => some (lift2 (· + ·) (· ^^ ·) t x.1 x.2.1, ()))
    (fun t x => some (lift2 (· - ·) (· ^^ ·) t x.1 x.2.1, ()))
    (fun t x => some (lift2 (· * ·) (· && ·) t x.1 x.2.1, ()))
    (fun t x => some (lift1 (- ·) id t x.1, ()))
    (fun t x => some (lift2 (· &&& ·) (· && ·) t x.1 x.2.1, ()))
    (fun t x => some (lift2 (· ||| ·) (· || ·) t x.1 x.2.1, ()))
    (fun t x => some (lift2 (· ^^^ ·) (· ^^ ·) t x.1 x.2.1, ()))
    (fun t x => some (lift1 (~~~ ·) (! ·) t x.1, ()))
    (fun t imm x =>
      some (lift3 (fun a b c => ternaryLogic a b c imm)
        (fun a b c => ternaryLogicBool a b c imm) t x.1 x.2.1 x.2.2.1, ()))
    (fun t x => some (lift2 (fun {n} a b => a <<< (b.toNat % n)) (fun a _ => a) t x.1 x.2.1, ()))
    (fun t x => some (lift2 (fun {n} a b => a >>> (b.toNat % n)) (fun a _ => a) t x.1 x.2.1, ()))
    (fun t x =>
      some (lift2 (fun {n} a b => a.sshiftRight (b.toNat % n)) (fun a _ => a) t x.1 x.2.1, ()))
    (fun t x =>
      some (lift2 (fun {n} a b => a.rotateLeft (b.toNat % n)) (fun a _ => a) t x.1 x.2.1, ()))
    (fun t x =>
      some (lift2 (fun {n} a b => a.rotateRight (b.toNat % n)) (fun a _ => a) t x.1 x.2.1, ()))
    (fun n x => some ((((x.1 ++ x.2.1) <<< (x.2.2.1.toNat % n)).extractLsb' n n), ()))
    (fun n x => some ((((x.1 ++ x.2.1) >>> (x.2.2.1.toNat % n)).extractLsb' 0 n), ()))
    (fun t x => some (lift1 bswapBits id t x.1, ()))
    (fun _ x => some (x.1.clz, ()))
    (fun n x => some ((if x.1.msb then (~~~x.1).clz else x.1.clz) - 1#n, ()))
    (fun _ x => some (x.1.reverse, ()))
    (fun _ x => some (x.1.reverse.clz, ()))
    (fun _ x => some (x.1.cpop, ()))
    (fun o t _ h x =>
      some (cast (congrArg (fun u => Tup Val [u]) h.symm)
        (liftCmp o.evalBits o.evalBool t x.1 x.2.1, ())))
    (fun _ x => some (if x.1 then x.2.1 else x.2.2.1, ()))
    (fun t _ h x => some (blendV t (cast (congrArg Val h) x.1) x.2.1 x.2.2.1, ()))
    (fun _ n x => some (x.1.setWidth n, ()))
    (fun _ n x => some (x.1.signExtend n, ()))
    (fun _ n x => some (x.1.setWidth n, ()))
    (fun n x => some (BitVec.ofNat n x.1.toNat, ()))
    (fun n x =>
      some (x.1 + x.2.1 + BitVec.ofNat n x.2.2.1.toNat,
        decide (2 ^ n ≤ x.1.toNat + x.2.1.toNat + x.2.2.1.toNat), ()))
    (fun n x =>
      some (x.1 - x.2.1 - BitVec.ofNat n x.2.2.1.toNat,
        decide (x.1.toNat < x.2.1.toNat + x.2.2.1.toNat), ()))
    (fun n x => some (x.1 * x.2.1, BitVec.ofNat n (x.1.toNat * x.2.1.toNat / 2 ^ n), ()))
    (fun n x =>
      some (x.1 * x.2.1, (BitVec.ofInt (n + n) (x.1.toInt * x.2.1.toInt)).extractLsb' n n, ()))
    (fun _ x => if x.2.1 ≠ 0 then some (x.1 / x.2.1, ()) else none)
    (fun _ x => if sdivDefined x.1 x.2.1 then some (x.1.sdiv x.2.1, ()) else none)
    (fun _ x => if x.2.1 ≠ 0 then some (x.1 % x.2.1, ()) else none)
    (fun _ x => if sdivDefined x.1 x.2.1 then some (x.1.srem x.2.1, ()) else none)
    (fun _ x => some (if x.2.1 = 0 then 0 else x.1 / x.2.1, ()))
    (fun _ x => some (if x.2.1 = 0 then 0 else x.1.sdiv x.2.1, ()))
    (fun _ x => some (x.1 % x.2.1, ()))
    (fun _ x => some (x.1.srem x.2.1, ()))
    (fun _ _ x => some ((x.1, x.2.1), ()))
    (fun _ _ x => some (x.1.1, x.1.2, ()))
    (fun t u h x => some (ofBits u ((toBits t x.1).cast h), ()))
    (fun t imm x =>
      some (if simd128Ok t then ofBits t (shuffleDwords (toBits t x.1) imm) else x.1, ()))
    (fun t x =>
      some (if simd128Ok t then ofBits t (shuffleBytes (toBits t x.1) (toBits t x.2.1)) else x.1,
        ()))
    (fun t imm x =>
      some (if simd128Ok t then ofBits t (alignBytes (toBits t x.1) (toBits t x.2.1) imm) else x.1,
        ()))
    (fun t imm x =>
      some (if simd128Ok t then ofBits t (blendWords (toBits t x.1) (toBits t x.2.1) imm) else x.1,
        ()))
    (fun x =>
      some (ofBits v4i32
        (Sha256.rounds2 (toBits v4i32 x.1) (toBits v4i32 x.2.1) (toBits v4i32 x.2.2.1)), ()))
    (fun x => some (ofBits v4i32 (Sha256.msg1 (toBits v4i32 x.1) (toBits v4i32 x.2.1)), ()))
    (fun x => some (ofBits v4i32 (Sha256.msg2 (toBits v4i32 x.1) (toBits v4i32 x.2.1)), ()))
    (fun o t x => some (evalPcmpMask o t x.1 x.2.1, ()))
    (fun t x => some (evalVmovemask t x.1, ()))
    (fun s v x => some (evalSplat s v x.1, ()))
    (fun v e i x => some (evalInsertLane v e i x.1 x.2.1, ()))
    (fun v e i x => some (evalExtractLane v e i x.1, ()))
    (fun t imm x => some (evalPerm128 t imm x.1 x.2.1, ()))
    (fun idxTy t x => some (evalPermd idxTy t x.1 x.2.1, ()))
    (fun t x => (evalFloat2 Float.Model.UnpackedFloat.add t x.1 x.2.1).map (·, ()))
    (fun t x => (evalFloat2 Float.Model.UnpackedFloat.sub t x.1 x.2.1).map (·, ()))
    (fun t x => (evalFloat2 Float.Model.UnpackedFloat.mul t x.1 x.2.1).map (·, ()))
    (fun t x => (evalFloat2 Float.Model.UnpackedFloat.div t x.1 x.2.1).map (·, ()))
    (fun t x => (evalFloat3 Float.Model.UnpackedFloat.fma t x.1 x.2.1 x.2.2.1).map (·, ()))
    (fun t x => (evalFloat1 Float.Model.UnpackedFloat.sqrt t x.1).map (·, ()))
    (fun t x => some (liftFloatUnary (fun {n} a => a ^^^ (1#n <<< (n - 1))) t x.1, ()))
    (fun t x => some (liftFloatUnary (fun {n} a => a &&& ~~~(1#n <<< (n - 1))) t x.1, ()))
    (fun o t _ h x => some (cast (congrArg (fun u => Tup Val [u]) h.symm) (liftFCmp o t x.1 x.2.1,
      ())))
    (fun f n x =>
      some (Option.casesOn (truncToInt (unpackFloat f x.1)) 0#n fun z =>
        if 0 ≤ z ∧ z < (2 ^ n : Int) then BitVec.ofInt n z else 0#n, ()))
    (fun f n x =>
      some (if n = 0 then 0#n else Option.casesOn (truncToInt (unpackFloat f x.1)) 0#n fun z =>
        if -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int) then BitVec.ofInt n z else 0#n, ()))
    (fun _ f x => some (packFloat f (Float.Model.UnpackedFloat.ofInt f.format x.1.toNat), ()))
    (fun _ f x => some (packFloat f (Float.Model.UnpackedFloat.ofInt f.format x.1.toInt), ()))
    (fun f g x => some (evalConvertFloat f g x.1, ()))
    (fun s d x => some (evalConvertFloatTree s d x.1, ()))
    (fun _ _ => some ())
    (fun _ x => some (x.1, ()))

/-! ## Leaf-wise constants for algebraic identities and annihilators -/

/-- Leaf-wise additive/bitwise zero (`false` for `bool`, `0#n` for `bits n`). -/
def zeroVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => 0#n
  | .float f => 0#f.width
  | .pair a b => (zeroVal a, zeroVal b)

/-- Leaf-wise all-ones (`true` for `bool`, `allOnes n` for `bits n`). -/
def onesVal : (t : Ty) → Val t
  | .bool => true
  | .bits n => BitVec.allOnes n
  | .float f => BitVec.allOnes f.width
  | .pair a b => (onesVal a, onesVal b)

/-- Leaf-wise multiplicative identity (`true` for `bool`, `1#n` for `bits n`). -/
def oneVal : (t : Ty) → Val t
  | .bool => true
  | .bits n => 1#n
  | .float f => 0#f.width
  | .pair a b => (oneVal a, oneVal b)

/-- Broadcast a `Bool` across a comparison mask tree `Val t.mask`. -/
def splatMaskVal : (t : Ty) → Bool → Val t.mask
  | .bool, b => b
  | .bits _, b => b
  | .float _, b => b
  | .pair s u, b => (splatMaskVal s b, splatMaskVal u b)

def isZeroVal : (t : Ty) → Val t → Bool
  | .bool, v => !v
  | .bits _, v => v == 0
  | .float _, v => v == 0
  | .pair a b, v => isZeroVal a v.1 && isZeroVal b v.2

def isOnesVal : (t : Ty) → Val t → Bool
  | .bool, v => v
  | .bits n, v => v == BitVec.allOnes n
  | .float f, v => v == BitVec.allOnes f.width
  | .pair a b, v => isOnesVal a v.1 && isOnesVal b v.2

def isOneVal : (t : Ty) → Val t → Bool
  | .bool, v => v
  | .bits n, v => v == 1#n
  | .float _, _ => false
  | .pair a b, v => isOneVal a v.1 && isOneVal b v.2

def isZeroArg? {V : Ty → Type} {t : Ty} (a : Arg V t) : Bool :=
  Option.casesOn a.imm? false fun v => isZeroVal t v

def isOnesArg? {V : Ty → Type} {t : Ty} (a : Arg V t) : Bool :=
  Option.casesOn a.imm? false fun v => isOnesVal t v

def isOneArg? {V : Ty → Type} {t : Ty} (a : Arg V t) : Bool :=
  Option.casesOn a.imm? false fun v => isOneVal t v

def CmpOp.isRefl (o : CmpOp) : Bool :=
  CmpOp.casesOn o true false false true false true false true false true

/-- Convert signed comparison predicates to their unsigned counterparts (sound on values known to
be zero-extended from a strictly narrower width `m < n`, whose MSB is `0`). -/
def CmpOp.toUnsigned (o : CmpOp) : CmpOp :=
  CmpOp.casesOn o .eq .ne .ult .ule .ugt .uge .ult .ule .ugt .uge

/-- Maximum signed `n`-bit two's-complement value (`2^(n-1) - 1` for `n > 0`, `0#0` for `0`). -/
def bvIntMax (n : Nat) : BitVec n := ~~~(BitVec.intMin n)

/-- Constant result for a scalar `.bits n` comparison `x o c` at an extreme bound `c`. -/
def cmpImmBound? (o : CmpOp) (n : Nat) (c : BitVec n) : Option Bool :=
  CmpOp.casesOn o none none
    (if c == 0#n then some false else none)
    (if c == BitVec.allOnes n then some true else none)
    (if c == BitVec.allOnes n then some false else none)
    (if c == 0#n then some true else none)
    (if c == BitVec.intMin n then some false else none)
    (if c == bvIntMax n then some true else none)
    (if c == bvIntMax n then some false else none)
    (if c == BitVec.intMin n then some true else none)

/-- Normalize a scalar `.bits n` immediate comparison `x o c` away from `.ugt`/`.ule`/`.sgt`/
`.sle` (which x64 flag-coloring would otherwise swap back to `imm` on the left). -/
def normBitsCmpImm (o : CmpOp) (n : Nat) (c : BitVec n) : CmpOp × BitVec n :=
  CmpOp.casesOn o (o, c) (o, c) (o, c)
    (if c == 0#n then (.eq, 0#n)
     else if c != BitVec.allOnes n then (.ult, c + 1#n)
     else (.ule, c))
    (if c == 0#n then (.ne, 0#n)
     else if c != BitVec.allOnes n then (.uge, c + 1#n)
     else (.ugt, c))
    (o, c) (o, c)
    (if c != bvIntMax n then (.slt, c + 1#n) else (.sle, c))
    (if c != bvIntMax n then (.sge, c + 1#n) else (.sgt, c))
    (o, c)

/-- Scalar `.bits` comparison after immediate-on-right orientation and optional `sext`/`zext`
width narrowing. -/
structure NarrowCmp (V : Ty → Type) : Type where
  w : Nat
  op : CmpOp
  lhs : Arg V (.bits w)
  rhs : Arg V (.bits w)
  lhsKey : FKey (.bits w)
  rhsKey : FKey (.bits w)

/-- Narrow a scalar `.bits n` comparison through `sext` or `zext` once any immediate is on the
right, when the constant fits or both operands share the same extension kind and source width. -/
def narrowCmpCore {V : Ty → Type} (o : CmpOp) (n : Nat)
    (a b : Arg (FVal V) (.bits n)) : NarrowCmp V :=
  let base : NarrowCmp V := ⟨n, o, a.fout, b.fout, a.fkey, b.fkey⟩
  Option.casesOn a.fext base fun ea =>
    Option.casesOn b.fout.imm?
      (Option.casesOn b.fext base fun eb =>
        ExtKind.casesOn ea.kind
          (ExtKind.casesOn eb.kind
            (if h : ea.m = eb.m then ⟨ea.m, o, ea.src, h ▸ eb.src, ea.srcKey, h ▸ eb.srcKey⟩
             else base)
            base)
          (ExtKind.casesOn eb.kind
            base
            (if h : ea.m = eb.m then
              ⟨ea.m, o.toUnsigned, ea.src, h ▸ eb.src, ea.srcKey, h ▸ eb.srcKey⟩
             else base)))
      fun c =>
        let c' := c.setWidth ea.m
        ExtKind.casesOn ea.kind
          (if c'.signExtend n == c then ⟨ea.m, o, ea.src, .imm c', ea.srcKey, .imm c'⟩ else base)
          (if c'.setWidth n == c then ⟨ea.m, o.toUnsigned, ea.src, .imm c', ea.srcKey, .imm c'⟩
           else base)

/-- Orient any immediate to the right and narrow a scalar `.bits n` comparison via
`narrowCmpCore`. -/
def narrowCmp {V : Ty → Type} (o : CmpOp) (n : Nat)
    (a b : Arg (FVal V) (.bits n)) : NarrowCmp V :=
  Option.casesOn a.fout.imm? (narrowCmpCore o n a b) fun _ =>
    Option.casesOn b.fout.imm? (narrowCmpCore o.swap n b a) fun _ => narrowCmpCore o n a b

/-! ## Instruction elimination (`SimpAct`) -/

/-- Replacement for one result of a `let_` instruction: either a constant or an operand of `op`.
Completely independent of `V`, so `Wf` preservation sees identical actions on both sides. -/
inductive SimpElem (u : Ty) (sig : List Ty) : Type
  | imm (c : Val u) : SimpElem u sig
  | arg (i : Member u sig) : SimpElem u sig

/-- Replacement tuple for every result of an eliminated `OpCode sig rs`. -/
abbrev SimpAct (sig rs : List Ty) := Tup (fun u => SimpElem u sig) rs

/-- Convert a concrete result tuple into a constant `SimpAct`. -/
def simpImms {sig : List Ty} {rs : List Ty} : Tup Val rs → SimpAct sig rs :=
  List.casesOn (motive := fun s => Tup Val s → SimpAct sig s) rs
    (fun _ => ()) (fun _ _ cs => (.imm cs.1, simpImms cs.2))
termination_by structural rs

/-- Apply a `SimpAct` to the input operands of `op` to obtain replacement `FVal V`s. -/
def SimpAct.apply {V : Ty → Type} {sig : List Ty} (args : Tup (Arg (FVal V)) sig)
    {rs : List Ty} : SimpAct sig rs → Tup (FVal V) rs :=
  List.casesOn (motive := fun s => SimpAct sig s → Tup (FVal V) s) rs
    (fun _ => ())
    (fun _ _ act =>
      (SimpElem.casesOn act.1 fimm (fun i => (args.get i).fpair), SimpAct.apply args act.2))
termination_by structural rs

/-- Decide whether `op` simplifies away completely into a `SimpAct`. -/
def Op.simpAct {V : Ty → Type} {rs : List Ty} (op : Op (FVal V) rs) : Option (SimpAct op.sig rs) :=
  if op.code.isEffectful then none else
  let outArgs := tupMapArg (fun _ => Arg.fout) op.args
  match (tupImms? outArgs).bind op.code.eval? with
  | some res => some (simpImms res)
  | none =>
    let d1t : ∀ t, Tup (Arg (FVal V)) [t] → Option (SimpAct [t] [t]) := fun _ _ => none
    let d2t : ∀ t, Tup (Arg (FVal V)) [t, t] → Option (SimpAct [t, t] [t]) := fun _ _ => none
    let d1n : ∀ n, Tup (Arg (FVal V)) [.bits n] → Option (SimpAct [.bits n] [.bits n]) :=
      fun _ _ => none
    let d2n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n] → Option (SimpAct [.bits n, .bits n]
        [.bits n]) := fun _ _ => none
    let d3n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n, .bits n] →
        Option (SimpAct [.bits n, .bits n, .bits n] [.bits n]) := fun _ _ => none
    let d2ti : ∀ t, BitVec 8 → Tup (Arg (FVal V)) [t, t] → Option (SimpAct [t, t] [t]) :=
      fun _ _ _ => none
    let dExt (m n : Nat) (_ : Tup (Arg (FVal V)) [.bits m]) :
        Option (SimpAct [.bits m] [.bits n]) :=
      if h : m = n then
        some (cast (congrArg (fun k => SimpAct [.bits m] [.bits k]) h) (.arg .here, ()))
      else none
    let dShift (t : Ty) (x : Tup (Arg (FVal V)) [t, t]) : Option (SimpAct [t, t] [t]) :=
      if t.hasFloat then none
      else if isZeroArg? x.2.1.fout then some (.arg .here, ())
      else if isZeroArg? x.1.fout then some (.imm (zeroVal t), ())
      else none
    let dMulw (n : Nat) (x : Tup (Arg (FVal V)) [.bits n, .bits n]) :
        Option (SimpAct [.bits n, .bits n] [.bits n, .bits n]) :=
      if isZeroArg? x.1.fout || isZeroArg? x.2.1.fout then some (.imm 0#n, .imm 0#n, ()) else none
    OpCode.casesOn
      (motive := fun s r _ => Tup (Arg (FVal V)) s → Option (SimpAct s r)) op.code
      (fun _ _ => some (.arg .here, ()))
      (fun t x =>
        if t.hasFloat then none
        else if isZeroArg? x.2.1.fout then some (.arg .here, ())
        else if isZeroArg? x.1.fout then some (.arg (.there .here), ())
        else none)
      (fun t x =>
        if t.hasFloat then none
        else if x.1.fkey == x.2.1.fkey then some (.imm (zeroVal t), ())
        else if isZeroArg? x.2.1.fout then some (.arg .here, ())
        else none)
      (fun t x =>
        if t.hasFloat then none
        else if isZeroArg? x.1.fout || isZeroArg? x.2.1.fout then some (.imm (zeroVal t), ())
        else if isOneArg? x.2.1.fout then some (.arg .here, ())
        else if isOneArg? x.1.fout then some (.arg (.there .here), ())
        else none)
      (fun t => Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [t] → Option (SimpAct [t] [t])) t
        (fun _ => some (.arg .here, ())) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none))
      (fun t x =>
        if isZeroArg? x.1.fout || isZeroArg? x.2.1.fout then some (.imm (zeroVal t), ())
        else if isOnesArg? x.2.1.fout then some (.arg .here, ())
        else if isOnesArg? x.1.fout then some (.arg (.there .here), ())
        else if x.1.fkey == x.2.1.fkey then some (.arg .here, ())
        else none)
      (fun t x =>
        if isOnesArg? x.1.fout || isOnesArg? x.2.1.fout then some (.imm (onesVal t), ())
        else if isZeroArg? x.2.1.fout then some (.arg .here, ())
        else if isZeroArg? x.1.fout then some (.arg (.there .here), ())
        else if x.1.fkey == x.2.1.fkey then some (.arg .here, ())
        else none)
      (fun t x =>
        if x.1.fkey == x.2.1.fkey then some (.imm (zeroVal t), ())
        else if isZeroArg? x.2.1.fout then some (.arg .here, ())
        else if isZeroArg? x.1.fout then some (.arg (.there .here), ())
        else none)
      d1t
      (fun t imm _ =>
        if imm == 0#8 then some (.imm (zeroVal t), ())
        else if imm == 0xff#8 then some (.imm (onesVal t), ())
        else if imm == 0xf0#8 then some (.arg .here, ())
        else if imm == 0xcc#8 then some (.arg (.there .here), ())
        else if imm == 0xaa#8 then some (.arg (.there (.there .here)), ())
        else none)
      dShift dShift dShift dShift dShift d3n d3n d1t d1n d1n
      d1n d1n d1n
      (fun o t =>
        let onOther (t : Ty) (m : Ty) (h : m = t.mask) (x : Tup (Arg (FVal V)) [t, t]) :
            Option (SimpAct [t, t] [m]) :=
          if !t.hasFloat && x.1.fkey == x.2.1.fkey then
            some (.imm (cast (congrArg Val h.symm) (splatMaskVal t o.isRefl)), ())
          else none
        Ty.casesOn
          (motive := fun t => ∀ m, m = t.mask → Tup (Arg (FVal V)) [t, t] →
            Option (SimpAct [t, t] [m])) t
          (onOther .bool)
          (fun n _ h x =>
            let nc := narrowCmp o n x.1 x.2.1
            if nc.lhsKey == nc.rhsKey then
              some (.imm (cast (congrArg Val h.symm) o.isRefl), ())
            else Option.casesOn (nc.rhs.imm?.bind (cmpImmBound? nc.op nc.w)) none fun res =>
              some (.imm (cast (congrArg Val h.symm) res), ()))
          (fun f => onOther (.float f))
          (fun a b => onOther (.pair a b)))
      (fun t x =>
        Option.casesOn x.1.fout.imm?
          (if x.2.1.fkey == x.2.2.1.fkey then some (.arg (.there .here), ())
           else Ty.casesOn
             (motive := fun t => Tup (Arg (FVal V)) [.bool, t, t] →
               Option (SimpAct [.bool, t, t] [t])) t
             (fun y =>
               if y.2.1.fout.imm? == some true && y.2.2.1.fout.imm? == some false then
                 some (.arg .here, ())
               else none)
             (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) x)
          fun b => Bool.casesOn b
            (some (.arg (.there (.there .here)), ()))
            (some (.arg (.there .here), ())))
      (fun t _ h x =>
        Option.casesOn x.1.fout.imm?
          (if x.2.1.fkey == x.2.2.1.fkey then some (.arg (.there .here), ()) else none)
          fun mc =>
            let mc' : Val t.mask := cast (congrArg Val h) mc
            if mc' == splatMaskVal t true then some (.arg (.there .here), ())
            else if mc' == splatMaskVal t false then some (.arg (.there (.there .here)), ())
            else if x.2.1.fkey == x.2.2.1.fkey then some (.arg (.there .here), ()) else none)
      dExt dExt dExt (fun _ _ => none)
      (fun _ x =>
        if x.2.2.1.fout.imm? == some false then
          if isZeroArg? x.2.1.fout then some (.arg .here, .imm false, ())
          else if isZeroArg? x.1.fout then some (.arg (.there .here), .imm false, ())
          else none
        else none)
      (fun n x =>
        if x.2.2.1.fout.imm? == some false then
          if isZeroArg? x.2.1.fout then some (.arg .here, .imm false, ())
          else if x.1.fkey == x.2.1.fkey then some (.imm 0#n, .imm false, ())
          else none
        else none)
      dMulw dMulw
      (fun n x => if 0 < n && x.2.1.fout.imm? == some 1#n then some (.arg .here, ()) else none)
      (fun n x => if 1 < n && x.2.1.fout.imm? == some 1#n then some (.arg .here, ()) else none)
      (fun n x => if 0 < n && x.2.1.fout.imm? == some 1#n then some (.imm 0#n, ()) else none)
      (fun n x => if 1 < n && x.2.1.fout.imm? == some 1#n then some (.imm 0#n, ()) else none)
      (fun n x =>
        if x.2.1.fout.imm? == some 0#n then some (.imm 0#n, ())
        else if 0 < n && x.2.1.fout.imm? == some 1#n then some (.arg .here, ())
        else none)
      (fun n x =>
        if x.2.1.fout.imm? == some 0#n then some (.imm 0#n, ())
        else if 1 < n && x.2.1.fout.imm? == some 1#n then some (.arg .here, ())
        else none)
      d2n d2n (fun _ _ _ => none) (fun _ _ _ => none)
      (fun t u _ _ =>
        match tyDecEq t u with
        | isTrue htu => some (cast (congrArg (fun k => SimpAct [t] [k]) htu) (.arg .here, ()))
        | isFalse _ => none)
      (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
      d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ => none) d1t
      op.args

/-! ## Strength reduction (`Op.rewrite`) -/

/-- Find `m < limit` such that `x = BitVec.twoPow w m`. -/
def findPow2 (w : Nat) (x : BitVec w) : Nat → Option Nat
  | 0 => none
  | m + 1 => if x = BitVec.twoPow w m then some m else findPow2 w x m

/-- If every leaf of `t` in `v` is a power of two `2^m` (for `.bits n` with `m < n`), return the
leaf-wise shift amount `m`. -/
def leafPow2Shift? : (t : Ty) → Val t → Option (Val t)
  | .bits n, c => (findPow2 n c n).map (BitVec.ofNat n)
  | .pair a b, v => do
    let s1 ← leafPow2Shift? a v.1
    let s2 ← leafPow2Shift? b v.2
    pure (s1, s2)
  | _, _ => none

/-- Rewrite kept operations to cheaper ones with identical `Op.wp`:
power-of-two `mul → shl` (scalar & non-float vector), power-of-two `udiv → lshr`, `urem → and`. -/
def Op.rewrite {V : Ty → Type} {rs : List Ty} (op : Op V rs) : Op V rs :=
  let d1t : ∀ t, Tup (Arg V) [t] → Option (Op V [t]) := fun _ _ => none
  let d2t : ∀ t, Tup (Arg V) [t, t] → Option (Op V [t]) := fun _ _ => none
  let d1n : ∀ n, Tup (Arg V) [.bits n] → Option (Op V [.bits n]) := fun _ _ => none
  let d2n : ∀ n, Tup (Arg V) [.bits n, .bits n] → Option (Op V [.bits n]) := fun _ _ => none
  let d3n : ∀ n, Tup (Arg V) [.bits n, .bits n, .bits n] → Option (Op V [.bits n]) :=
    fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg V) [t, t] → Option (Op V [t]) := fun _ _ _ => none
  let dExt : ∀ m n, Tup (Arg V) [.bits m] → Option (Op V [.bits n]) := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg V) [.bits n, .bits n, .bool] → Option (Op V [.bits n, .bool]) :=
    fun _ _ => none
  let dMulw : ∀ n, Tup (Arg V) [.bits n, .bits n] → Option (Op V [.bits n, .bits n]) :=
    fun _ _ => none
  let r? : Option (Op V rs) :=
    OpCode.casesOn (motive := fun s r _ => Tup (Arg V) s → Option (Op V r)) op.code
      d1t d2t d2t
      (fun t x =>
        some (if t.hasFloat then ⟨.mul t, x⟩
        else match x.2.1.imm?.bind (leafPow2Shift? t) with
        | some s => op2 (.shl t) x.1 (.imm s)
        | none =>
          match x.1.imm?.bind (leafPow2Shift? t) with
          | some s => op2 (.shl t) x.2.1 (.imm s)
          | none => ⟨.mul t, x⟩))
      d1t d2t d2t d2t d1t (fun _ _ _ => none)
      d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n
      d1n d1n d1n (fun _ _ _ _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none)
      dExt dExt dExt (fun _ _ => none)
      dAddc dAddc dMulw dMulw
      (fun n x =>
        Option.casesOn (x.2.1.imm?.bind fun c => findPow2 n c n) none fun m =>
          some (op2 (.lshr (.bits n)) x.1 (.imm (BitVec.ofNat n m))))
      d2n
      (fun n x =>
        Option.casesOn (x.2.1.imm?.bind fun c => findPow2 n c n) none fun m =>
          some (op2 (.and (.bits n)) x.1 (.imm (BitVec.twoPow n m - 1#n))))
      d2n d2n d2n
      d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
      (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
      d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ => none) d1t
      op.args
  Option.casesOn r? op fun r => r

/-- Collapse chained widening `ext k m n (ext k e.m m x) -> ext k e.m n x` when `m < n`,
otherwise record `BitsExt` for `(m, a.fout, a.fkey)` when `0 < m < n`. -/
def extTarget {V : Ty → Type} (k : ExtKind) {m n : Nat}
    (a : Arg (FVal V) (.bits m)) : Option (BitsExt V n) :=
  if hm : m < n then
    Option.casesOn a.fext
      (if hpos : 0 < m then some ⟨k, m, hpos, hm, a.fout, a.fkey⟩ else none)
      fun e =>
        if e.kind == k then some ⟨k, e.m, e.hpos, Nat.lt_trans e.hlt hm, e.src, e.srcKey⟩
        else if hpos : 0 < m then some ⟨k, m, hpos, hm, a.fout, a.fkey⟩
        else none
  else none

/-- Rewrite target for `trunc m n` applied to an extended `.bits m` operand when `n < m`. -/
inductive TruncTarget (V : Ty → Type) (m n : Nat) : Type
  | narrow (w : Nat) (hle : n ≤ w) (src : Arg V (.bits w))
  | lift (ext : BitsExt V n)

/-- When `n < m` and `a` comes from `sext`/`zext e.m m x`, collapse `trunc m n a` to
`trunc e.m n x` (when `n ≤ e.m`) or `sext`/`zext e.m n x` (when `e.m < n`). -/
def truncTarget? {V : Ty → Type} (m n : Nat)
    (a : Arg (FVal V) (.bits m)) : Option (TruncTarget V m n) :=
  if _ : n < m then
    Option.casesOn a.fext none fun e =>
      if hle : n ≤ e.m then some (.narrow e.m hle e.src)
      else some (.lift ⟨e.kind, e.m, e.hpos, Nat.lt_of_not_ge hle, e.src, e.srcKey⟩)
  else none

set_option backward.match.sparseCases true in
/-- Provenance-driven instruction elimination for involutions (`not`, `bswap`, `rbit`),
round-trip `trunc m n (ext n m x) -> x`, unsigned carry tests on `.addc` sums, and two-stage
`.addc` carry chains. -/
def simpProvCarryCmp? {V : Ty → Type} (o : CmpOp) (n : Nat)
    (a b : Arg (FVal V) (.bits n)) : Option (FVal V .bool) :=
  match o with
  | .ult =>
    match a.fidiom with
    | .addcSum x y xk yk cout coutKey =>
      if b.fkey == xk || b.fkey == yk then
        some ⟨cout, coutKey, .none, none, .carry1 n x y xk yk⟩
      else none
    | _ => none
  | .ugt =>
    match b.fidiom with
    | .addcSum x y xk yk cout coutKey =>
      if a.fkey == xk || a.fkey == yk then
        some ⟨cout, coutKey, .none, none, .carry1 n x y xk yk⟩
      else none
    | _ => none
  | .eq =>
    if _ : 0 < n then
      if b.fout.imm? == some 0#n then
        match a.fidiom with
        | .addcSum x y xk yk cout coutKey =>
          if yk == .imm 1#n || xk == .imm 1#n then
            some ⟨cout, coutKey, .none, none, .carry1 n x y xk yk⟩
          else none
        | _ => none
      else if a.fout.imm? == some 0#n then
        match b.fidiom with
        | .addcSum x y xk yk cout coutKey =>
          if yk == .imm 1#n || xk == .imm 1#n then
            some ⟨cout, coutKey, .none, none, .carry1 n x y xk yk⟩
          else none
        | _ => none
      else none
    else none
  | _ => none

set_option backward.match.sparseCases true in
def simpProvBoolOr? {V : Ty → Type} (a b : Arg (FVal V) .bool) :
    Option (FVal V .bool) :=
  match b.fidiom with
  | .chainFlag2 c1Key cout coutKey =>
    if a.fkey == c1Key then some ⟨cout, coutKey, .none, none, .none⟩
    else match a.fidiom with
      | .chainFlag2 c1Key' cout' coutKey' =>
        if b.fkey == c1Key' then some ⟨cout', coutKey', .none, none, .none⟩ else none
      | _ => none
  | _ =>
    match a.fidiom with
    | .chainFlag2 c1Key cout coutKey =>
      if b.fkey == c1Key then some ⟨cout, coutKey, .none, none, .none⟩ else none
    | _ => none

/-- Extract `(cond, condKey, tVal, fVal)` from `selectConst` or `ofBoolVal` (`1#n` / `0#n`). -/
def asSelectConst? {V : Ty → Type} {n : Nat} (id : BitsIdiom V n) :
    Option (Arg V .bool × FKey .bool × BitVec n × BitVec n) :=
  let R (w : Nat) := Option (Arg V .bool × FKey .bool × BitVec w × BitVec w)
  let d4 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) → R w :=
    fun _ _ _ _ => none
  let d5 : ∀ {w}, 0 < w → Arg V (.bits w) → FKey (.bits w) → Arg V .bool → FKey .bool → R w :=
    fun _ _ _ _ _ => none
  let d6 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
      Arg V .bool → FKey .bool → R w := fun _ _ _ _ _ _ => none
  let d4_64 : Arg V i64 → Arg V i64 → FKey i64 → FKey i64 → R 64 := fun _ _ _ _ => none
  BitsIdiom.casesOn (motive := fun w _ => R w) id
    none d4 d4 d6 d6 (fun _ _ _ _ => none)
    (fun {w} _ cond condKey => some (cond, condKey, 1#w, 0#w))
    (fun cond condKey k1 k2 => some (cond, condKey, k1, k2))
    d5 d5 (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ _ => none)
    d4_64 d4_64 (fun _ _ _ _ _ _ _ => none) d4_64 d4_64 d4_64 (fun _ _ _ _ _ _ _ _ => none)

/-- Simplify `cmp o (select c k1 k2) k3` when it collapses to a constant bool or `c`. -/
def simpProvSelectCmpOne? {V : Ty → Type} (o : CmpOp) {n : Nat}
    (a : Arg (FVal V) (.bits n)) (k3 : BitVec n) : Option (FVal V .bool) :=
  Option.casesOn (asSelectConst? a.fidiom) none fun p =>
    let bt := o.evalBits p.2.2.1 k3
    let bf := o.evalBits p.2.2.2 k3
    if bt == bf then some (fimm bt)
    else if bt then some ⟨p.1, p.2.1, .none, none, .none⟩
    else none

/-- Simplify `cmp o (select c k1 k2) k3` (and symmetric `cmp o k3 (select c k1 k2)`) when the
comparison evaluates to a constant bool or `c`. -/
def simpProvSelectCmp? {V : Ty → Type} (o : CmpOp) (n : Nat)
    (a b : Arg (FVal V) (.bits n)) : Option (FVal V .bool) :=
  Option.casesOn b.fout.imm?
    (Option.casesOn a.fout.imm? none fun k3 => simpProvSelectCmpOne? o.swap b k3)
    fun k3 => simpProvSelectCmpOne? o a k3

/-- Match `cmp o (select c k1 k2) k3` evaluating to `!c`. -/
def selectConstNegOne? {V : Ty → Type} (o : CmpOp) {n : Nat}
    (a : Arg (FVal V) (.bits n)) (k3 : BitVec n) : Option (Arg V .bool × FKey .bool) :=
  Option.casesOn (asSelectConst? a.fidiom) none fun p =>
    if !o.evalBits p.2.2.1 k3 && o.evalBits p.2.2.2 k3 then some (p.1, p.2.1) else none

/-- Match `cmp o (select c k1 k2) k3` (or symmetric `cmp o k3 (select c k1 k2)`) evaluating to
`!c`. -/
def selectConstNeg? {V : Ty → Type} (o : CmpOp) (n : Nat)
    (a b : Arg (FVal V) (.bits n)) : Option (Arg V .bool × FKey .bool) :=
  Option.casesOn b.fout.imm?
    (Option.casesOn a.fout.imm? none fun k3 => selectConstNegOne? o.swap b k3)
    fun k3 => selectConstNegOne? o a k3

set_option backward.match.sparseCases true in
/-- Idiom provenance for kept `select (.bits n) c a b`. -/
def selectBitsIdiom {V : Ty → Type} (n : Nat)
    (c : Arg (FVal V) .bool) (a b : Arg (FVal V) (.bits n)) : BitsIdiom V n :=
  if hpos : 0 < n then
    if a.fout.imm? == some 1#n && b.fout.imm? == some 0#n then
      .ofBoolVal hpos c.fout c.fkey
    else match a.fout.imm?, b.fout.imm? with
      | some k1, some k2 => .selectConst c.fout c.fkey k1 k2
      | _, _ => .none
  else match a.fout.imm?, b.fout.imm? with
    | some k1, some k2 => .selectConst c.fout c.fkey k1 k2
    | _, _ => .none

def Op.simpProv? {V : Ty → Type} {rs : List Ty} (op : Op (FVal V) rs) :
    Option (Tup (FVal V) rs) :=
  let d1t : ∀ t, Tup (Arg (FVal V)) [t] → Option (Tup (FVal V) [t]) := fun _ _ => none
  let d2t : ∀ t, Tup (Arg (FVal V)) [t, t] → Option (Tup (FVal V) [t]) := fun _ _ => none
  let d1n : ∀ n, Tup (Arg (FVal V)) [.bits n] → Option (Tup (FVal V) [.bits n]) := fun _ _ => none
  let d2n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n] → Option (Tup (FVal V) [.bits n]) :=
    fun _ _ => none
  let d3n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n, .bits n] →
      Option (Tup (FVal V) [.bits n]) := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg (FVal V)) [t, t] → Option (Tup (FVal V) [t]) :=
    fun _ _ _ => none
  let dExt : ∀ m n, Tup (Arg (FVal V)) [.bits m] → Option (Tup (FVal V) [.bits n]) :=
    fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n, .bool] →
      Option (Tup (FVal V) [.bits n, .bool]) := fun _ _ => none
  let dMulw : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n] →
      Option (Tup (FVal V) [.bits n, .bits n]) := fun _ _ => none
  let checkInv (k : InvKind) {t : Ty} (a : Arg (FVal V) t) : Option (Tup (FVal V) [t]) :=
    Option.casesOn a.finv none fun iv =>
      if iv.kind == k then some (⟨iv.src, iv.srcKey, .none, none, .none⟩, ()) else none
  OpCode.casesOn (motive := fun s r _ => Tup (Arg (FVal V)) s → Option (Tup (FVal V) r)) op.code
    d1t d2t d2t d2t d1t d2t
    (fun t =>
      Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [t, t] → Option (Tup (FVal V) [t])) t
        (fun x => (simpProvBoolOr? x.1 x.2.1).map (·, ()))
        (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none))
    d2t (fun _ x => checkInv .not_ x.1) (fun _ _ _ => none)
    d2t d2t d2t d2t d2t d3n d3n
    (fun t x => if t.bswapOk then checkInv .bswap x.1 else none)
    d1n d1n
    (fun _ x => checkInv .rbit x.1) d1n d1n
    (fun o t =>
      Ty.casesOn
        (motive := fun t => ∀ m, m = t.mask → Tup (Arg (FVal V)) [t, t] →
          Option (Tup (FVal V) [m])) t
        (fun _ _ _ => none)
        (fun n _ h x =>
          Eq.rec (motive := fun m _ => Option (Tup (FVal V) [m]))
            (Option.casesOn (simpProvCarryCmp? o n x.1 x.2.1)
              ((simpProvSelectCmp? o n x.1 x.2.1).map (·, ()))
              fun fv => some (fv, ()))
            h.symm)
        (fun _ _ _ _ => none) (fun _ _ _ _ _ => none))
    (fun _ _ => none) (fun _ _ _ _ => none)
    dExt dExt
    (fun _ n x =>
      Option.casesOn x.1.fext none fun e =>
        if h : e.m = n then some (⟨h ▸ e.src, h ▸ e.srcKey, .none, none, .none⟩, ()) else none)
    (fun _ _ => none)
    dAddc dAddc dMulw dMulw d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
    d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t
    op.args

/-! ## Carry (`addc`), borrow (`subb`), and 64×64→128 wide-multiply (`umulw`) idiom helpers -/

/-- Target-supported scalar carry/borrow/wide-multiply widths (`32` and `64`). -/
def isWideBitsWidth (n : Nat) : Bool := n == 32 || n == 64

/-- Total antisymmetric ordering on `FKey i64` used to orient `umulw 64` operands. -/
def fkey64Le (a b : FKey i64) : Bool :=
  Arg.casesOn a
    (fun i => Arg.casesOn b (fun j => i ≤ j) (fun _ => true))
    (fun c₁ => Arg.casesOn b (fun _ => false) (fun c₂ => c₁.toNat ≤ c₂.toNat))

/-- Order two 64-bit `(Arg, FKey)` pairs canonically by `fkey64Le`. -/
def canonPair64 {V : Ty → Type} (u w : Arg V i64) (uk wk : FKey i64) :
    Arg V i64 × Arg V i64 × FKey i64 × FKey i64 :=
  if fkey64Le uk wk then (u, w, uk, wk) else (w, u, wk, uk)

/-- Combine cross-term boolean pairs `(m1, m2)` and `(n1, n2)` (supporting `uk == wk` squaring). -/
def combineCrossBits? (sameOps m1 m2 n1 n2 : Bool) : Option (Bool × Bool) :=
  if !(m1 && n1) && !(m2 && n2) then some (m1 || n1, m2 || n2)
  else if sameOps && m1 && !m2 && n1 && !n2 then some (true, true)
  else none

/-- View `p11` (`mulSame32 true`) or `hiPart` uniformly as a 4-term `hiPart` tuple. -/
def asHiPart? {V : Ty → Type} (id : BitsIdiom V 64) :
    Option (Bool × Bool × Bool × Bool × Arg V i64 × Arg V i64 × FKey i64 × FKey i64) :=
  let R := Option (Bool × Bool × Bool × Bool × Arg V i64 × Arg V i64 × FKey i64 × FKey i64)
  let d4 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) → R :=
    fun _ _ _ _ => none
  let d5 : ∀ {w}, 0 < w → Arg V (.bits w) → FKey (.bits w) → Arg V .bool → FKey .bool → R :=
    fun _ _ _ _ _ => none
  let d6 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
      Arg V .bool → FKey .bool → R := fun _ _ _ _ _ _ => none
  let d4_64 : Arg V i64 → Arg V i64 → FKey i64 → FKey i64 → R := fun _ _ _ _ => none
  BitsIdiom.casesOn (motive := fun _ _ => R) id
    none d4 d4 d6 d6 (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    d5 d5 (fun _ _ => none) (fun _ _ _ => none)
    (fun isHi a b ak bk => Bool.casesOn isHi none (some (true, false, false, false, a, b, ak, bk)))
    d4_64 d4_64 (fun _ _ _ _ _ _ _ => none) d4_64 d4_64 d4_64
    (fun h0 h1 h2 h3 a b ak bk => some (h0, h1, h2, h3, a, b, ak, bk))

/-- Extract `(a, b, ak, bk)` from an `addPlain` or `addcSum` provenance. -/
def asAddPair? {V : Ty → Type} {n : Nat} (id : BitsIdiom V n) :
    Option (Arg V (.bits n) × Arg V (.bits n) × FKey (.bits n) × FKey (.bits n)) :=
  let R (w : Nat) := Option (Arg V (.bits w) × Arg V (.bits w) × FKey (.bits w) × FKey (.bits w))
  let d5 : ∀ {w}, 0 < w → Arg V (.bits w) → FKey (.bits w) → Arg V .bool → FKey .bool → R w :=
    fun _ _ _ _ _ => none
  let d4_64 : Arg V i64 → Arg V i64 → FKey i64 → FKey i64 → R 64 := fun _ _ _ _ => none
  BitsIdiom.casesOn (motive := fun w _ => R w) id
    none
    (fun a b ak bk => some (a, b, ak, bk))
    (fun _ _ _ _ => none)
    (fun a b ak bk _ _ => some (a, b, ak, bk))
    (fun _ _ _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    d5 d5 (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ _ => none)
    d4_64 d4_64 (fun _ _ _ _ _ _ _ => none) d4_64 d4_64 d4_64 (fun _ _ _ _ _ _ _ _ => none)

/-- Extract `(a, b, ak, bk)` from a `subPlain` or `subbDiff` provenance. -/
def asSubPair? {V : Ty → Type} {n : Nat} (id : BitsIdiom V n) :
    Option (Arg V (.bits n) × Arg V (.bits n) × FKey (.bits n) × FKey (.bits n)) :=
  let R (w : Nat) := Option (Arg V (.bits w) × Arg V (.bits w) × FKey (.bits w) × FKey (.bits w))
  let d5 : ∀ {w}, 0 < w → Arg V (.bits w) → FKey (.bits w) → Arg V .bool → FKey .bool → R w :=
    fun _ _ _ _ _ => none
  let d4_64 : Arg V i64 → Arg V i64 → FKey i64 → FKey i64 → R 64 := fun _ _ _ _ => none
  BitsIdiom.casesOn (motive := fun w _ => R w) id
    none
    (fun _ _ _ _ => none)
    (fun a b ak bk => some (a, b, ak, bk))
    (fun _ _ _ _ _ _ => none)
    (fun a b ak bk _ _ => some (a, b, ak, bk))
    (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    d5 d5 (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ _ => none)
    d4_64 d4_64 (fun _ _ _ _ _ _ _ => none) d4_64 d4_64 d4_64 (fun _ _ _ _ _ _ _ _ => none)

set_option backward.match.sparseCases true in
/-- Idiom provenance for `zext m n a`: recognizes `zext 32 64 (trunc 64 32 x)` as `half32 false`. -/
def zextIdiom {V : Ty → Type} : (m n : Nat) → Arg (FVal V) (.bits m) → BitsIdiom V n
  | 32, 64, a =>
    match a.fidiom with
    | .trunc64 src srcKey => .half32 false src srcKey
    | _ => .none
  | _, _, _ => .none

/-- Idiom provenance for unsimplified `trunc m n a`: records `trunc64` at `64 → 32`. -/
def truncIdiom {V : Ty → Type} : (m n : Nat) → Arg (FVal V) (.bits m) → BitsIdiom V n
  | 64, 32, a => .trunc64 a.fout a.fkey
  | _, _, _ => .none

/-- Idiom provenance for `and (.bits 64) a b` when one operand is `0xFFFFFFFF#64`. -/
def and64MaskIdiom {V : Ty → Type} (x : Arg (FVal V) i64) : BitsIdiom V 64 :=
  let defR : BitsIdiom V 64 := .half32 false x.fout x.fkey
  let d4 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
      BitsIdiom V 64 := fun _ _ _ _ => defR
  let d5 : ∀ {w}, 0 < w → Arg V (.bits w) → FKey (.bits w) → Arg V .bool → FKey .bool →
      BitsIdiom V 64 := fun _ _ _ _ _ => defR
  let d6 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
      Arg V .bool → FKey .bool → BitsIdiom V 64 := fun _ _ _ _ _ _ => defR
  let d4_64 : Arg V i64 → Arg V i64 → FKey i64 → FKey i64 → BitsIdiom V 64 := fun _ _ _ _ => defR
  BitsIdiom.casesOn (motive := fun _ _ => BitsIdiom V 64) x.fidiom
    defR d4 d4 d6 d6 (fun _ _ _ _ => defR) (fun _ _ _ => defR) (fun _ _ _ _ => defR)
    d5 d5 (fun _ _ => defR) (fun _ _ _ => defR)
    (fun isHi u w uk wk => Bool.casesOn isHi (.p00Lo32 u w uk wk) defR)
    (fun u w uk wk =>
      if fkey64Le uk wk then .midPart false true false u w uk wk
      else .midPart false false true w u wk uk)
    d4_64 (fun _ _ _ _ _ _ _ => defR) d4_64 d4_64 d4_64 (fun _ _ _ _ _ _ _ _ => defR)

def and64Idiom {V : Ty → Type} (a b : Arg (FVal V) i64) : BitsIdiom V 64 :=
  if b.fout.imm? == some 0xFFFFFFFF#64 then and64MaskIdiom a
  else if a.fout.imm? == some 0xFFFFFFFF#64 then and64MaskIdiom b
  else .none

/-- Idiom provenance for `lshr (.bits 64) a b` when `b` is `32#64`. -/
def lshr64Idiom {V : Ty → Type} (a b : Arg (FVal V) i64) : BitsIdiom V 64 :=
  if b.fout.imm? == some 32#64 then
    let defR : BitsIdiom V 64 := .half32 true a.fout a.fkey
    let d4 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
        BitsIdiom V 64 := fun _ _ _ _ => defR
    let d5 : ∀ {w}, 0 < w → Arg V (.bits w) → FKey (.bits w) → Arg V .bool → FKey .bool →
        BitsIdiom V 64 := fun _ _ _ _ _ => defR
    let d6 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
        Arg V .bool → FKey .bool → BitsIdiom V 64 := fun _ _ _ _ _ _ => defR
    let d4_64 : Arg V i64 → Arg V i64 → FKey i64 → FKey i64 → BitsIdiom V 64 := fun _ _ _ _ => defR
    BitsIdiom.casesOn (motive := fun _ _ => BitsIdiom V 64) a.fidiom
      defR d4 d4 d6 d6 (fun _ _ _ _ => defR) (fun _ _ _ => defR) (fun _ _ _ _ => defR)
      d5 d5 (fun _ _ => defR) (fun _ _ _ => defR)
      (fun isHi u w uk wk => Bool.casesOn isHi (.midPart true false false u w uk wk) defR)
      (fun u w uk wk =>
        if fkey64Le uk wk then .hiPart false true false false u w uk wk
        else .hiPart false false true false w u wk uk)
      d4_64
      (fun m0 m1 m2 u w uk wk =>
        if m0 && m1 && m2 then .hiPart false false false true u w uk wk else defR)
      d4_64 d4_64 d4_64 (fun _ _ _ _ _ _ _ _ => defR)
  else .none

/-- Idiom provenance for a left shift by `32` (`shl x 32` or `mul x 2^32`). -/
def shl32CoreIdiom {V : Ty → Type} (a : Arg (FVal V) i64) : BitsIdiom V 64 :=
  let d4 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
      BitsIdiom V 64 := fun _ _ _ _ => .none
  let d5 : ∀ {w}, 0 < w → Arg V (.bits w) → FKey (.bits w) → Arg V .bool → FKey .bool →
      BitsIdiom V 64 := fun _ _ _ _ _ => .none
  let d6 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
      Arg V .bool → FKey .bool → BitsIdiom V 64 := fun _ _ _ _ _ _ => .none
  let d4_64 : Arg V i64 → Arg V i64 → FKey i64 → FKey i64 → BitsIdiom V 64 := fun _ _ _ _ => .none
  BitsIdiom.casesOn (motive := fun _ _ => BitsIdiom V 64) a.fidiom
    .none d4 d4 d6 d6 (fun _ _ _ _ => .none) (fun _ _ _ => .none) (fun _ _ _ _ => .none)
    d5 d5 (fun _ _ => .none) (fun _ _ _ => .none) (fun _ _ _ _ _ => .none)
    d4_64 d4_64
    (fun m0 m1 m2 u w uk wk =>
      if m1 && m2 then (if m0 then .midShl32 u w uk wk else .crossShl32 u w uk wk) else .none)
    d4_64 (fun u w uk wk => .crossShl32 u w uk wk) d4_64 (fun _ _ _ _ _ _ _ _ => .none)

def shl64Idiom {V : Ty → Type} (a b : Arg (FVal V) i64) : BitsIdiom V 64 :=
  if b.fout.imm? == some 32#64 then shl32CoreIdiom a else .none

/-- Idiom provenance for kept `mul (.bits 64) a b`. -/
def mul64Idiom {V : Ty → Type} (a b : Arg (FVal V) i64) : BitsIdiom V 64 :=
  if b.fout.imm? == some 0x100000000#64 then shl32CoreIdiom a
  else if a.fout.imm? == some 0x100000000#64 then shl32CoreIdiom b
  else
    let asHalf (id : BitsIdiom V 64) : Option (Bool × Arg V i64 × FKey i64) :=
      let R := Option (Bool × Arg V i64 × FKey i64)
      let d4 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) → R :=
        fun _ _ _ _ => none
      let d5 : ∀ {w}, 0 < w → Arg V (.bits w) → FKey (.bits w) → Arg V .bool → FKey .bool → R :=
        fun _ _ _ _ _ => none
      let d6 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
          Arg V .bool → FKey .bool → R := fun _ _ _ _ _ _ => none
      let d4_64 : Arg V i64 → Arg V i64 → FKey i64 → FKey i64 → R := fun _ _ _ _ => none
      BitsIdiom.casesOn (motive := fun _ _ => R) id
        none d4 d4 d6 d6 (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
        d5 d5 (fun _ _ => none) (fun isHi u uk => some (isHi, u, uk)) (fun _ _ _ _ _ => none)
        d4_64 d4_64 (fun _ _ _ _ _ _ _ => none) d4_64 d4_64 d4_64 (fun _ _ _ _ _ _ _ _ => none)
    Option.casesOn (asHalf a.fidiom) .none fun ha =>
      Option.casesOn (asHalf b.fidiom) .none fun hb =>
        Bool.casesOn ha.1
          (Bool.casesOn hb.1
            (let p := canonPair64 ha.2.1 hb.2.1 ha.2.2 hb.2.2
             .mulSame32 false p.1 p.2.1 p.2.2.1 p.2.2.2)
            (.mulLoHi32 ha.2.1 hb.2.1 ha.2.2 hb.2.2))
          (Bool.casesOn hb.1
            (.mulLoHi32 hb.2.1 ha.2.1 hb.2.2 ha.2.2)
            (let p := canonPair64 ha.2.1 hb.2.1 ha.2.2 hb.2.2
             .mulSame32 true p.1 p.2.1 p.2.2.1 p.2.2.2))

set_option backward.match.sparseCases true in
/-- Idiom provenance for kept `add (.bits 64) a b` on 64×64→128 intermediate sums. -/
def add64MulIdiom? {V : Ty → Type} (a b : Arg (FVal V) i64) : Option (BitsIdiom V 64) :=
  match asHiPart? a.fidiom, asHiPart? b.fidiom with
  | some (h0, h1, h2, h3, u, w, uk, wk), some (k0, k1, k2, k3, _, _, uk', wk') =>
    if uk == uk' && wk == wk' && !(h0 && k0) && !(h3 && k3) then
      match combineCrossBits? (uk == wk) h1 h2 k1 k2 with
      | some (r1, r2) => some (.hiPart (h0 || k0) r1 r2 (h3 || k3) u w uk wk)
      | none => none
    else none
  | _, _ =>
    match a.fidiom, b.fidiom with
    | .midPart m0 m1 m2 u w uk wk, .midPart n0 n1 n2 _ _ uk' wk' =>
      if uk == uk' && wk == wk' && !(m0 && n0) then
        match combineCrossBits? (uk == wk) m1 m2 n1 n2 with
        | some (r1, r2) => some (.midPart (m0 || n0) r1 r2 u w uk wk)
        | none => none
      else none
    | .mulLoHi32 u w uk wk, .mulLoHi32 w' u' wk' uk' =>
      if uk == uk' && wk == wk' then
        let _ := (u', w')
        let (ao, bo, ako, bko) := canonPair64 u w uk wk
        some (.crossSum32 ao bo ako bko)
      else none
    | _, _ => none

set_option backward.match.sparseCases true in
/-- Non-mul idiom provenance for kept `add (.bits n) a b`. -/
def addCarryBaseIdiom {V : Ty → Type} (n : Nat) (a b : Arg (FVal V) (.bits n)) :
    BitsIdiom V n :=
  match b.fidiom with
  | .ofBoolVal hpos cin cink => .addOfBool hpos a.fout a.fkey cin cink
  | _ =>
    match a.fidiom with
    | .ofBoolVal hpos cin cink => .addOfBool hpos b.fout b.fkey cin cink
    | _ => .addPlain a.fout b.fout a.fkey b.fkey

def andBitsIdiom {V : Ty → Type} : (n : Nat) →
    Arg (FVal V) (.bits n) → Arg (FVal V) (.bits n) → BitsIdiom V n
  | 64, a, b => and64Idiom a b
  | _, _, _ => .none

def lshrBitsIdiom {V : Ty → Type} : (n : Nat) →
    Arg (FVal V) (.bits n) → Arg (FVal V) (.bits n) → BitsIdiom V n
  | 64, a, b => lshr64Idiom a b
  | _, _, _ => .none

def shlBitsIdiom {V : Ty → Type} : (n : Nat) →
    Arg (FVal V) (.bits n) → Arg (FVal V) (.bits n) → BitsIdiom V n
  | 64, a, b => shl64Idiom a b
  | _, _, _ => .none

def mulBitsIdiom {V : Ty → Type} : (n : Nat) →
    Arg (FVal V) (.bits n) → Arg (FVal V) (.bits n) → BitsIdiom V n
  | 64, a, b => mul64Idiom a b
  | _, _, _ => .none

/-- Idiom provenance for kept `add (.bits n) a b`. -/
def addBitsIdiom {V : Ty → Type} : (n : Nat) →
    Arg (FVal V) (.bits n) → Arg (FVal V) (.bits n) → BitsIdiom V n
  | 64, a, b =>
    Option.casesOn (add64MulIdiom? a b) (addCarryBaseIdiom 64 a b) fun idm => idm
  | n, a, b => addCarryBaseIdiom n a b

set_option backward.match.sparseCases true in
/-- Idiom provenance for kept `sub (.bits n) a b`. -/
def subBitsIdiom {V : Ty → Type} (n : Nat) (a b : Arg (FVal V) (.bits n)) :
    BitsIdiom V n :=
  match b.fidiom with
  | .ofBoolVal hpos bin bink => .subOfBool hpos a.fout a.fkey bin bink
  | _ => .subPlain a.fout b.fout a.fkey b.fkey

set_option backward.match.sparseCases true in
/-- Idiom provenance for kept `cmp o (.bits n) .bool rfl (a, b)`. -/
def cmpBitsBoolIdiom {V : Ty → Type} (o : CmpOp) (n : Nat)
    (a b : Arg (FVal V) (.bits n)) : BoolIdiom V :=
  match o with
  | .ult =>
    match a.fidiom with
    | .addcChain s1Key c1Key cout coutKey =>
      if b.fkey == s1Key then .chainFlag2 c1Key cout coutKey
      else .borrow1 n a.fout b.fout a.fkey b.fkey
    | _ =>
      match asSubPair? a.fidiom, b.fidiom with
      | some (x, y, xk, yk), .ofBoolVal _ bin bink => .borrow2 n x y xk yk bin bink
      | _, _ => .borrow1 n a.fout b.fout a.fkey b.fkey
  | .ugt =>
    match b.fidiom with
    | .addcChain s1Key c1Key cout coutKey =>
      if a.fkey == s1Key then .chainFlag2 c1Key cout coutKey
      else .borrow1 n b.fout a.fout b.fkey a.fkey
    | _ =>
      match a.fidiom, asSubPair? b.fidiom with
      | .ofBoolVal _ bin bink, some (x, y, xk, yk) => .borrow2 n x y xk yk bin bink
      | _, _ => .borrow1 n b.fout a.fout b.fkey a.fkey
  | _ => .none

/-- Match `lo = (p00 & mask) | (mid << 32)` (either order) for `umulw 64`. -/
def matchMul128LoOr? {V : Ty → Type} (a b : Arg (FVal V) i64) :
    Option (Arg V i64 × Arg V i64) :=
  let asTag (id : BitsIdiom V 64) : Option (Bool × Arg V i64 × Arg V i64 × FKey i64 × FKey i64) :=
    let R := Option (Bool × Arg V i64 × Arg V i64 × FKey i64 × FKey i64)
    let d4 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) → R :=
      fun _ _ _ _ => none
    let d5 : ∀ {w}, 0 < w → Arg V (.bits w) → FKey (.bits w) → Arg V .bool → FKey .bool → R :=
      fun _ _ _ _ _ => none
    let d6 : ∀ {w}, Arg V (.bits w) → Arg V (.bits w) → FKey (.bits w) → FKey (.bits w) →
        Arg V .bool → FKey .bool → R := fun _ _ _ _ _ _ => none
    let d4_64 : Arg V i64 → Arg V i64 → FKey i64 → FKey i64 → R := fun _ _ _ _ => none
    BitsIdiom.casesOn (motive := fun _ _ => R) id
      none d4 d4 d6 d6 (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
      d5 d5 (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ _ => none)
      d4_64 (fun u w uk wk => some (false, u, w, uk, wk)) (fun _ _ _ _ _ _ _ => none)
      (fun u w uk wk => some (true, u, w, uk, wk)) d4_64 d4_64 (fun _ _ _ _ _ _ _ _ => none)
  Option.casesOn (asTag a.fidiom) none fun p1 =>
    Option.casesOn (asTag b.fidiom) none fun p2 =>
      if p1.1 != p2.1 && p1.2.2.2.1 == p2.2.2.2.1 && p1.2.2.2.2 == p2.2.2.2.2 then
        some (p1.2.1, p1.2.2.1)
      else none

set_option backward.match.sparseCases true in
/-- Match `lo` or complete 4-term `hi` on `add (.bits 64) a b` for `umulw 64`.
Returns `(isHi, u, w)` where `isHi = false` selects result 0 (`lo`) and `isHi = true` selects
result 1 (`hi`) of `op2 (.umulw 64) u w`. -/
def matchMul128Add? {V : Ty → Type} (a b : Arg (FVal V) i64) :
    Option (Bool × Arg V i64 × Arg V i64) :=
  match matchMul128LoOr? a b with
  | some (u, w) => some (false, u, w)
  | none =>
    match a.fidiom, b.fidiom with
    | .mulSame32 false u w uk wk, .crossShl32 _ _ uk' wk' =>
      if uk == uk' && wk == wk' then some (false, u, w) else none
    | .crossShl32 u w uk wk, .mulSame32 false _ _ uk' wk' =>
      if uk == uk' && wk == wk' then some (false, u, w) else none
    | _, _ =>
      match asHiPart? a.fidiom, asHiPart? b.fidiom with
      | some (h0, h1, h2, h3, u, w, uk, wk), some (k0, k1, k2, k3, _, _, uk', wk') =>
        if uk == uk' && wk == wk' && !(h0 && k0) && !(h3 && k3) then
          match combineCrossBits? (uk == wk) h1 h2 k1 k2 with
          | some (r1, r2) =>
            if (h0 || k0) && r1 && r2 && (h3 || k3) then some (true, u, w) else none
          | none => none
        else none
      | _, _ => none

/-- Match 3-operand carry-in addition `(x + y) + ofBool cin` (all associations). -/
inductive AddcInMatch (V : Ty → Type) (n : Nat) : Type
  | plain (x y : Arg V (.bits n)) (cin : Arg V .bool)
  | chain (x y : Arg V (.bits n)) (cin : Arg V .bool)
      (s1Key : FKey (.bits n)) (c1Key : FKey .bool)

set_option backward.match.sparseCases true in
def matchAddcIn? {V : Ty → Type} (n : Nat) (a b : Arg (FVal V) (.bits n)) :
    Option (AddcInMatch V n) :=
  match a.fidiom, b.fidiom with
  | .addcSum x y _ _ _ c1Key, .ofBoolVal _ cin _ => some (.chain x y cin a.fkey c1Key)
  | .ofBoolVal _ cin _, .addcSum x y _ _ _ c1Key => some (.chain x y cin b.fkey c1Key)
  | .addPlain x y _ _, .ofBoolVal _ cin _ => some (.plain x y cin)
  | .ofBoolVal _ cin _, .addPlain x y _ _ => some (.plain x y cin)
  | .addOfBool _ x _ cin _, _ => some (.plain x b.fout cin)
  | _, .addOfBool _ x _ cin _ => some (.plain a.fout x cin)
  | _, _ => none

set_option backward.match.sparseCases true in
/-- Match 3-operand borrow-in subtraction `(x - y) - ofBool bin` or `(x - ofBool bin) - y`. -/
def matchSubbIn? {V : Ty → Type} (n : Nat) (a b : Arg (FVal V) (.bits n)) :
    Option (Arg V (.bits n) × Arg V (.bits n) × Arg V .bool) :=
  match asSubPair? a.fidiom, b.fidiom with
  | some (x, y, _, _), .ofBoolVal _ bin _ => some (x, y, bin)
  | _, _ =>
    match a.fidiom with
    | .subOfBool _ x _ bin _ => some (x, b.fout, bin)
    | _ => none

/-- Match two-stage borrow `b1 || b2` (`(x <u y) || ((x - y) <u ofBool bin)`) for `subb n`. -/
inductive BoolOrSubbMatch (V : Ty → Type) : Type
  | mk (n : Nat) (x y : Arg V (.bits n)) (bin : Arg V .bool)

def matchBoolOrSubbDir? {V : Ty → Type} (a b : Arg (FVal V) .bool) :
    Option (BoolOrSubbMatch V) :=
  BoolIdiom.casesOn a.fidiom none (fun _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun n x y xk yk =>
      BoolIdiom.casesOn b.fidiom none (fun _ _ _ => none) (fun _ _ _ _ _ => none)
        (fun _ _ _ _ _ => none)
        (fun n' _ _ xk' yk' bin _ =>
          if h : n = n' then
            if isWideBitsWidth n && xk == (h ▸ xk') && yk == (h ▸ yk') then
              some (.mk n x y bin)
            else none
          else none))
    (fun _ _ _ _ _ _ _ => none)

def matchBoolOrSubb? {V : Ty → Type} (a b : Arg (FVal V) .bool) :
    Option (BoolOrSubbMatch V) :=
  Option.casesOn (matchBoolOrSubbDir? a b) (matchBoolOrSubbDir? b a) some

/-- Rewrite a kept `Op (FVal V) rs` into an output `Op V rs`, applying compare narrowing/
immediate canonicalization, boolean `select false true -> not`, extension chains, and
delegating all other opcodes to `Op.rewrite`. -/
def Op.foldRewrite {V : Ty → Type} {rs : List Ty} (op : Op (FVal V) rs) : Op V rs :=
  let d1t : ∀ t, Tup (Arg (FVal V)) [t] → Option (Op V [t]) := fun _ _ => none
  let d2t : ∀ t, Tup (Arg (FVal V)) [t, t] → Option (Op V [t]) := fun _ _ => none
  let d1n : ∀ n, Tup (Arg (FVal V)) [.bits n] → Option (Op V [.bits n]) := fun _ _ => none
  let d2n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n] → Option (Op V [.bits n]) := fun _ _ => none
  let d3n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n, .bits n] → Option (Op V [.bits n]) :=
    fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg (FVal V)) [t, t] → Option (Op V [t]) := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n, .bool] →
      Option (Op V [.bits n, .bool]) := fun _ _ => none
  let dMulw : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n] →
      Option (Op V [.bits n, .bits n]) := fun _ _ => none
  let r? : Option (Op V rs) :=
    OpCode.casesOn (motive := fun s r _ => Tup (Arg (FVal V)) s → Option (Op V r)) op.code
      d1t d2t d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => none)
      d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n
      d1n d1n d1n
      (fun o t =>
        let onOther (t : Ty) (m : Ty) (h : m = t.mask) (x : Tup (Arg (FVal V)) [t, t]) :
            Option (Op V [m]) :=
          some (if !t.hasFloat && x.1.fout.imm?.isSome && x.2.1.fout.imm?.isNone then
            op2 (.cmp o.swap t m h) x.2.1.fout x.1.fout
          else op2 (.cmp o t m h) x.1.fout x.2.1.fout)
        Ty.casesOn (motive := fun t => ∀ m, m = t.mask → Tup (Arg (FVal V)) [t, t] →
            Option (Op V [m])) t
          (onOther .bool)
          (fun n _ h x =>
            Eq.rec (motive := fun m _ => Option (Op V [m]))
              (some (Option.casesOn (selectConstNeg? o n x.1 x.2.1)
                (let nc := narrowCmp o n x.1 x.2.1
                 Option.casesOn nc.rhs.imm?
                   (op2 (.cmp nc.op (.bits nc.w) .bool rfl) nc.lhs nc.rhs)
                   fun c =>
                     let p := normBitsCmpImm nc.op nc.w c
                     op2 (.cmp p.1 (.bits nc.w) .bool rfl) nc.lhs (.imm p.2))
                fun p => op1 (.not .bool) p.1))
              h.symm)
          (fun f => onOther (.float f))
          (fun a b => onOther (.pair a b)))
      (fun t =>
        Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [.bool, t, t] → Option (Op V [t])) t
          (fun x =>
            some (if x.2.1.fout.imm? == some false && x.2.2.1.fout.imm? == some true then
              op1 (.not .bool) x.1.fout
            else if x.2.1.fout.imm? == some true then op2 (.or .bool) x.1.fout x.2.2.1.fout
            else if x.2.2.1.fout.imm? == some false then op2 (.and .bool) x.1.fout x.2.1.fout
            else op3 (.select .bool) x.1.fout x.2.1.fout x.2.2.1.fout))
          (fun n x =>
            some (if 0 < n && x.2.1.fout.imm? == some 1#n && x.2.2.1.fout.imm? == some 0#n then
              op1 (.ofBool n) x.1.fout
            else op3 (.select (.bits n)) x.1.fout x.2.1.fout x.2.2.1.fout))
          (fun _ _ => none) (fun _ _ _ => none))
      (fun _ _ _ _ => none)
      (fun m n x =>
        some (Option.casesOn (extTarget (n := n) .zext x.1) (op1 (.zext m n) x.1.fout)
          fun tg => op1 (.zext tg.m n) tg.src))
      (fun m n x =>
        some (Option.casesOn (extTarget (n := n) .sext x.1) (op1 (.sext m n) x.1.fout)
          fun tg => op1 (.sext tg.m n) tg.src))
      (fun m n x =>
        some (Option.casesOn (truncTarget? m n x.1) (op1 (.trunc m n) x.1.fout) fun tt =>
          TruncTarget.casesOn tt
            (fun w _ src => op1 (.trunc w n) src)
            (fun tg => op1 (tg.kind.toOpCode tg.m n) tg.src)))
      (fun _ _ => none)
      dAddc dAddc dMulw dMulw d2n d2n d2n d2n d2n d2n
      d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
      (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
      d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ => none) d1t
      op.args
  Option.casesOn r? (⟨op.code, tupMapArg (fun _ => Arg.fout) op.args⟩ : Op V rs).rewrite fun r => r

/-- Wrap the output binders of a kept `let_` operation into `FVal V`s, recording extension,
unary-involution, and carry/borrow/wide-multiply idiom provenances. -/
def Op.foldWrap {V : Ty → Type} {ts : List Ty} (op : Op (FVal V) ts) (next : Nat)
    (xs : Tup V ts) : Tup (FVal V) ts :=
  let d1t : ∀ t, Tup (Arg (FVal V)) [t] → Tup V [t] → Option (Tup (FVal V) [t]) :=
    fun _ _ _ => none
  let d2t : ∀ t, Tup (Arg (FVal V)) [t, t] → Tup V [t] → Option (Tup (FVal V) [t]) :=
    fun _ _ _ => none
  let d1n : ∀ n, Tup (Arg (FVal V)) [.bits n] → Tup V [.bits n] → Option (Tup (FVal V) [.bits n]) :=
    fun _ _ _ => none
  let d2n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n] → Tup V [.bits n] →
      Option (Tup (FVal V) [.bits n]) := fun _ _ _ => none
  let d3n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n, .bits n] → Tup V [.bits n] →
      Option (Tup (FVal V) [.bits n]) := fun _ _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg (FVal V)) [t, t] → Tup V [t] →
      Option (Tup (FVal V) [t]) := fun _ _ _ _ => none
  let dAddc : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n, .bool] → Tup V [.bits n, .bool] →
      Option (Tup (FVal V) [.bits n, .bool]) := fun _ _ _ => none
  let dMulw : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n] → Tup V [.bits n, .bits n] →
      Option (Tup (FVal V) [.bits n, .bits n]) := fun _ _ _ => none
  let onBits2 (fn : ∀ n, Arg (FVal V) (.bits n) → Arg (FVal V) (.bits n) → BitsIdiom V n) (t : Ty) :
      Tup (Arg (FVal V)) [t, t] → Tup V [t] → Option (Tup (FVal V) [t]) :=
    Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [t, t] → Tup V [t] →
        Option (Tup (FVal V) [t])) t
      (fun _ _ => none)
      (fun n x r => some (⟨.var r.1, .var next, .none, none, fn n x.1 x.2.1⟩, ()))
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let r? : Option (Tup (FVal V) ts) :=
    OpCode.casesOn
      (motive := fun s r _ => Tup (Arg (FVal V)) s → Tup V r → Option (Tup (FVal V) r)) op.code
      d1t (onBits2 addBitsIdiom) (onBits2 subBitsIdiom) (onBits2 mulBitsIdiom) d1t
      (onBits2 andBitsIdiom) d2t d2t
      (fun _ x r => some (⟨.var r.1, .var next, .none, some ⟨.not_, x.1.fout, x.1.fkey⟩, .none⟩,
        ()))
      (fun _ _ _ _ => none)
      (onBits2 shlBitsIdiom) (onBits2 lshrBitsIdiom) d2t d2t d2t d3n d3n
      (fun t x r =>
        if t.bswapOk then
          some (⟨.var r.1, .var next, .none, some ⟨.bswap, x.1.fout, x.1.fkey⟩, .none⟩, ())
        else none)
      d1n d1n
      (fun _ x r => some (⟨.var r.1, .var next, .none, some ⟨.rbit, x.1.fout, x.1.fkey⟩, .none⟩,
        ()))
      d1n d1n
      (fun o t =>
        Ty.casesOn (motive := fun t => ∀ m, m = t.mask → Tup (Arg (FVal V)) [t, t] → Tup V [m] →
            Option (Tup (FVal V) [m])) t
          (fun _ _ _ _ => none)
          (fun n _ h x r =>
            Eq.rec (motive := fun m _ => Tup V [m] → Option (Tup (FVal V) [m]))
              (fun r =>
                some (Option.casesOn (selectConstNeg? o n x.1 x.2.1)
                  (⟨.var r.1, .var next, .none, none, cmpBitsBoolIdiom o n x.1 x.2.1⟩, ())
                  fun p => (⟨.var r.1, .var next, .none, some ⟨.not_, p.1, p.2⟩, .none⟩, ())))
              h.symm r)
          (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none))
      (fun t =>
        Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [.bool, t, t] → Tup V [t] →
            Option (Tup (FVal V) [t])) t
          (fun x r =>
            if x.2.1.fout.imm? == some false && x.2.2.1.fout.imm? == some true then
              some (⟨.var r.1, .var next, .none, some ⟨.not_, x.1.fout, x.1.fkey⟩, .none⟩, ())
            else none)
          (fun n x r =>
            some (⟨.var r.1, .var next, .none, none, selectBitsIdiom n x.1 x.2.1 x.2.2.1⟩, ()))
          (fun _ _ _ => none) (fun _ _ _ _ => none))
      (fun _ _ _ _ _ => none)
      (fun m n x r =>
        Option.casesOn (extTarget (n := n) .zext x.1) none fun tg =>
          some (⟨.var r.1, .var next, some tg, none, zextIdiom m n x.1⟩, ()))
      (fun _ n x r =>
        Option.casesOn (extTarget (n := n) .sext x.1) none fun tg =>
          some (⟨.var r.1, .var next, some tg, none, .none⟩, ()))
      (fun m n x r =>
        Option.casesOn (truncTarget? m n x.1)
          (some (⟨.var r.1, .var next, .none, none, truncIdiom m n x.1⟩, ()))
          fun tt => TruncTarget.casesOn tt (fun _ _ _ => none) fun tg =>
            some (⟨.var r.1, .var next, some tg, none, .none⟩, ()))
      (fun n x r =>
        if hpos : 0 < n then
          some (⟨.var r.1, .var next, .none, none, .ofBoolVal hpos x.1.fout x.1.fkey⟩, ())
        else none)
      dAddc dAddc dMulw dMulw d2n d2n d2n d2n d2n d2n
      d2n d2n (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
      (fun _ _ _ _ => none) d2t d2ti d2ti (fun _ _ => none)
      (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) d2ti
      (fun _ _ _ _ => none) d2t
      d2t d2t d2t (fun _ _ _ => none) d1t d1t d1t (fun _ _ _ _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) d1t
      op.args xs
  Option.casesOn r? (freshFVals ts xs next) fun r => r

/-- Output of lowering one kept `.let_` binding in `fold`, allowing 1-result instructions to
widen to 2-result `.addc`, `.subb`, or `.umulw` instructions. -/
structure FoldEmit (V : Ty → Type) (ts : List Ty) : Type where
  ts' : List Ty
  op : Op V ts'
  wrap : Tup V ts' → Tup (FVal V) ts

/-- Helper matching `umulw 64` promotion on `or (.bits n) a b`. -/
def matchMul128LoOrStep? {V : Ty → Type} (next : Nat) :
    (n : Nat) → Arg (FVal V) (.bits n) → Arg (FVal V) (.bits n) → Option (FoldEmit V [.bits n])
  | 64, a, b =>
    Option.casesOn (matchMul128LoOr? a b) none fun p =>
      some ⟨[i64, i64], op2 (.umulw 64) p.1 p.2, fun r => (FVal.fresh r.1 next, ())⟩
  | _, _, _ => none

/-- Helper matching `umulw 64` promotion on `add (.bits n) a b`. -/
def matchMul128AddStep? {V : Ty → Type} (next : Nat) :
    (n : Nat) → Arg (FVal V) (.bits n) → Arg (FVal V) (.bits n) → Option (FoldEmit V [.bits n])
  | 64, a, b =>
    Option.casesOn (matchMul128Add? a b) none fun p =>
      Bool.casesOn p.1
        (some ⟨[i64, i64], op2 (.umulw 64) p.2.1 p.2.2, fun r => (FVal.fresh r.1 next, ())⟩)
        (some ⟨[i64, i64], op2 (.umulw 64) p.2.1 p.2.2,
          fun r => (FVal.fresh r.2.1 (next + 1), ())⟩)
  | _, _, _ => none

/-- Recognized 2-result idiom promotions (`umulw 64`, `addc n`, `subb n`). -/
def Op.idiomEmit? {V : Ty → Type} {ts : List Ty} (op : Op (FVal V) ts) (next : Nat)
    (want2 : Bool) : Option (FoldEmit V ts) :=
  let d1t : ∀ t, Tup (Arg (FVal V)) [t] → Option (FoldEmit V [t]) := fun _ _ => none
  let d2t : ∀ t, Tup (Arg (FVal V)) [t, t] → Option (FoldEmit V [t]) := fun _ _ => none
  let d1n : ∀ n, Tup (Arg (FVal V)) [.bits n] → Option (FoldEmit V [.bits n]) := fun _ _ => none
  let d2n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n] → Option (FoldEmit V [.bits n]) :=
    fun _ _ => none
  let d3n : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n, .bits n] → Option (FoldEmit V [.bits n]) :=
    fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg (FVal V)) [t, t] → Option (FoldEmit V [t]) :=
    fun _ _ _ => none
  let dExt : ∀ m n, Tup (Arg (FVal V)) [.bits m] → Option (FoldEmit V [.bits n]) :=
    fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n, .bool] →
      Option (FoldEmit V [.bits n, .bool]) := fun _ _ => none
  let dMulw : ∀ n, Tup (Arg (FVal V)) [.bits n, .bits n] →
      Option (FoldEmit V [.bits n, .bits n]) := fun _ _ => none
  OpCode.casesOn (motive := fun s r _ => Tup (Arg (FVal V)) s → Option (FoldEmit V r)) op.code
    d1t
    (fun t =>
      Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [t, t] → Option (FoldEmit V [t])) t
        (fun _ => none)
        (fun n x =>
          let a := x.1
          let b := x.2.1
          Option.casesOn (matchMul128AddStep? next n a b)
            (if isWideBitsWidth n then
              Option.casesOn (matchAddcIn? n a b)
                (if want2 then
                  some ⟨[.bits n, .bool], op3 (.addc n) a.fout b.fout (.imm false),
                    fun r =>
                      (⟨.var r.1, .var next, .none, none,
                        .addcSum a.fout b.fout a.fkey b.fkey (.var r.2.1) (.var (next + 1))⟩, ())⟩
                else none)
                fun m => AddcInMatch.casesOn m
                  (fun px py cin =>
                    some ⟨[.bits n, .bool], op3 (.addc n) px py cin,
                      fun r => (FVal.fresh r.1 next, ())⟩)
                  (fun px py cin s1Key c1Key =>
                    some ⟨[.bits n, .bool], op3 (.addc n) px py cin,
                      fun r =>
                        (⟨.var r.1, .var next, .none, none,
                          .addcChain s1Key c1Key (.var r.2.1) (.var (next + 1))⟩, ())⟩)
            else none)
            some)
        (fun _ _ => none) (fun _ _ _ => none))
    (fun t =>
      Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [t, t] → Option (FoldEmit V [t])) t
        (fun _ => none)
        (fun n x =>
          let a := x.1
          let b := x.2.1
          if isWideBitsWidth n then
            Option.casesOn (matchSubbIn? n a b)
              (if want2 then
                some ⟨[.bits n, .bool], op3 (.subb n) a.fout b.fout (.imm false),
                  fun r =>
                    (⟨.var r.1, .var next, .none, none,
                      .subbDiff a.fout b.fout a.fkey b.fkey (.var r.2.1) (.var (next + 1))⟩, ())⟩
              else none)
              fun p =>
                some ⟨[.bits n, .bool], op3 (.subb n) p.1 p.2.1 p.2.2,
                  fun r => (FVal.fresh r.1 next, ())⟩
          else none)
        (fun _ _ => none) (fun _ _ _ => none))
    d2t d1t d2t
    (fun t =>
      Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [t, t] → Option (FoldEmit V [t])) t
        (fun x =>
          Option.casesOn (matchBoolOrSubb? x.1 x.2.1) none fun m =>
            BoolOrSubbMatch.casesOn m fun n px py bin =>
              some ⟨[.bits n, .bool], op3 (.subb n) px py bin,
                fun r => (FVal.fresh r.2.1 (next + 1), ())⟩)
        (fun n x => matchMul128LoOrStep? next n x.1 x.2.1)
        (fun _ _ => none) (fun _ _ _ => none))
    d2t d1t (fun _ _ _ => none)
    d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n
    d1n d1n d1n
    (fun o t =>
      Ty.casesOn (motive := fun t => ∀ m, m = t.mask → Tup (Arg (FVal V)) [t, t] →
          Option (FoldEmit V [m])) t
        (fun _ _ _ => none)
        (fun n _ h x =>
          Eq.rec (motive := fun m _ => Option (FoldEmit V [m]))
            (if isWideBitsWidth n && want2 then
              let a := x.1
              let b := x.2.1
              CmpOp.casesOn o none none
                (some ⟨[.bits n, .bool], op3 (.subb n) a.fout b.fout (.imm false),
                  fun r =>
                    (⟨.var r.2.1, .var (next + 1), .none, none,
                      cmpBitsBoolIdiom .ult n a b⟩, ())⟩)
                none
                (some ⟨[.bits n, .bool], op3 (.subb n) b.fout a.fout (.imm false),
                  fun r =>
                    (⟨.var r.2.1, .var (next + 1), .none, none,
                      cmpBitsBoolIdiom .ugt n a b⟩, ())⟩)
                none none none none none
            else none)
            h.symm)
        (fun _ _ _ _ => none) (fun _ _ _ _ _ => none))
    (fun _ _ => none) (fun _ _ _ _ => none)
    dExt dExt dExt (fun _ _ => none)
    dAddc dAddc dMulw dMulw d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
    d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t
    op.args

/-- Lower one kept `.let_` operation given `want2 : Bool` from bounded straight-line lookahead. -/
def Op.foldEmitCore {V : Ty → Type} {ts : List Ty} (op : Op (FVal V) ts) (next : Nat)
    (want2 : Bool) : FoldEmit V ts :=
  Option.casesOn (op.idiomEmit? next want2) ⟨ts, op.foldRewrite, fun xs => op.foldWrap next xs⟩
    fun step => step

/-! ## Bounded straight-line lookahead for paired carry/borrow promotion -/

/-- Straight-line lookahead budget (`16` instructions, `O(1)` per candidate). -/
def peekBudget : Nat := 16

/-- Bounded straight-line scan collecting `UInt8` flags over `FKey` operands (stops at
branching/control-flow terminators and `.group`s, completely independent of `V` and `L`). -/
def peekFlagsExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (stepFlags : {sig ts : List Ty} → OpCode sig ts → Tup FKey sig → UInt8)
    (fuel nk : Nat) (e : Expr (FVal V) L rs) : UInt8 :=
  Nat.casesOn fuel 0 fun fuel' =>
    Expr.casesOn (motive_1 := fun _ => UInt8) e
      (fun {ts} op k =>
        stepFlags op.code (tupMapArg (fun _ => Arg.fkey) op.args) |||
          peekFlagsExpr stepFlags fuel' (nk + ts.length) (k (dummyFVals ts nk)))
      (fun _ k => peekFlagsExpr stepFlags fuel' (nk + 1) (k (dummyFVal nk)))
      (fun _ k => peekFlagsExpr stepFlags fuel' (nk + 1) (k (dummyFVal nk)))
      (fun _ _ k => peekFlagsExpr stepFlags fuel' (nk + 1) (k (dummyFVal nk)))
      (fun _ _ k => peekFlagsExpr stepFlags fuel' nk k)
      (fun _ _ bs _ k _ => peekFlagsExpr stepFlags fuel' (nk + bs.length) (k (dummyFVals bs nk)))
      (fun _ _ bs _ _ k => peekFlagsExpr stepFlags fuel' (nk + bs.length) (k (dummyFVals bs nk)))
      (fun _ _ bs _ k => peekFlagsExpr stepFlags fuel' (nk + bs.length) (k (dummyFVals bs nk)))
      (fun _ _ _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ _ => 0) 0
      (fun _ _ => 0)
termination_by structural fuel

/-- Step flag predicate detecting unsigned carry test on `sk = ak + bk`. -/
def addCarryFlagStep (n : Nat) (sk ak bk : FKey (.bits n))
    {sig ts : List Ty} (code : OpCode sig ts) : Tup FKey sig → UInt8 :=
  let d1t : ∀ t, Tup FKey [t] → UInt8 := fun _ _ => 0
  let d2t : ∀ t, Tup FKey [t, t] → UInt8 := fun _ _ => 0
  let d1n : ∀ w, Tup FKey [.bits w] → UInt8 := fun _ _ => 0
  let d2n : ∀ w, Tup FKey [.bits w, .bits w] → UInt8 := fun _ _ => 0
  let d3n : ∀ w, Tup FKey [.bits w, .bits w, .bits w] → UInt8 := fun _ _ => 0
  let d2ti : ∀ t, BitVec 8 → Tup FKey [t, t] → UInt8 := fun _ _ _ => 0
  let dExt : ∀ m (_ : Nat), Tup FKey [.bits m] → UInt8 := fun _ _ _ => 0
  let dAddc : ∀ w, Tup FKey [.bits w, .bits w, .bool] → UInt8 := fun _ _ => 0
  OpCode.casesOn (motive := fun s _ _ => Tup FKey s → UInt8) code
    d1t d2t d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => 0)
    d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun o t =>
      Ty.casesOn (motive := fun t => ∀ m, m = t.mask → Tup FKey [t, t] → UInt8) t
        (fun _ _ _ => 0)
        (fun w m _ xy =>
          Ty.casesOn m
            (CmpOp.casesOn o 0 0
              (if h : w = n then
                if (h ▸ xy.1) == sk && ((h ▸ xy.2.1) == ak || (h ▸ xy.2.1) == bk) then 1 else 0
               else 0)
              0
              (if h : w = n then
                if (h ▸ xy.2.1) == sk && ((h ▸ xy.1) == ak || (h ▸ xy.1) == bk) then 1 else 0
               else 0)
              0 0 0 0 0)
            (fun _ => 0) (fun _ => 0) (fun _ _ => 0))
        (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0))
    (fun _ _ => 0) (fun _ _ _ _ => 0) dExt dExt dExt (fun _ _ => 0)
    dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => 0)
    (fun _ _ _ => 0) d2t d2ti d2ti (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) d2ti (fun _ _ _ => 0) d2t
    d2t d2t d2t (fun _ _ => 0) d1t d1t d1t (fun _ _ _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => 0) d1t

/-- Step flag predicate detecting unsigned borrow test `ak <u bk` paired after `ak - bk`. -/
def subBorrowFlagStep (n : Nat) (ak bk : FKey (.bits n))
    {sig ts : List Ty} (code : OpCode sig ts) : Tup FKey sig → UInt8 :=
  let d1t : ∀ t, Tup FKey [t] → UInt8 := fun _ _ => 0
  let d2t : ∀ t, Tup FKey [t, t] → UInt8 := fun _ _ => 0
  let d1n : ∀ w, Tup FKey [.bits w] → UInt8 := fun _ _ => 0
  let d2n : ∀ w, Tup FKey [.bits w, .bits w] → UInt8 := fun _ _ => 0
  let d3n : ∀ w, Tup FKey [.bits w, .bits w, .bits w] → UInt8 := fun _ _ => 0
  let d2ti : ∀ t, BitVec 8 → Tup FKey [t, t] → UInt8 := fun _ _ _ => 0
  let dExt : ∀ m (_ : Nat), Tup FKey [.bits m] → UInt8 := fun _ _ _ => 0
  let dAddc : ∀ w, Tup FKey [.bits w, .bits w, .bool] → UInt8 := fun _ _ => 0
  OpCode.casesOn (motive := fun s _ _ => Tup FKey s → UInt8) code
    d1t d2t d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => 0)
    d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun o t =>
      Ty.casesOn (motive := fun t => ∀ m, m = t.mask → Tup FKey [t, t] → UInt8) t
        (fun _ _ _ => 0)
        (fun w m _ xy =>
          Ty.casesOn m
            (CmpOp.casesOn o 0 0
              (if h : w = n then if (h ▸ xy.1) == ak && (h ▸ xy.2.1) == bk then 1 else 0 else 0)
              0
              (if h : w = n then if (h ▸ xy.1) == bk && (h ▸ xy.2.1) == ak then 1 else 0 else 0)
              0 0 0 0 0)
            (fun _ => 0) (fun _ => 0) (fun _ _ => 0))
        (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0))
    (fun _ _ => 0) (fun _ _ _ _ => 0) dExt dExt dExt (fun _ _ => 0)
    dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => 0)
    (fun _ _ _ => 0) d2t d2ti d2ti (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) d2ti (fun _ _ _ => 0) d2t
    d2t d2t d2t (fun _ _ => 0) d1t d1t d1t (fun _ _ _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => 0) d1t

/-- Step flag predicate detecting borrow subtraction paired with `ck = (ak <u bk)`:
sets `3` if `sub (.bits n) ak bk` appears directly, or `1` when `ck` is materialized to `0/1`
and `2` when any `sub (.bits n)` appears in the block. -/
def cmpBorrowFlagStep (n : Nat) (ck : FKey .bool) (ak bk : FKey (.bits n))
    {sig ts : List Ty} (code : OpCode sig ts) : Tup FKey sig → UInt8 :=
  let d1t : ∀ t, Tup FKey [t] → UInt8 := fun _ _ => 0
  let d2t : ∀ t, Tup FKey [t, t] → UInt8 := fun _ _ => 0
  let d1n : ∀ w, Tup FKey [.bits w] → UInt8 := fun _ _ => 0
  let d2n : ∀ w, Tup FKey [.bits w, .bits w] → UInt8 := fun _ _ => 0
  let d3n : ∀ w, Tup FKey [.bits w, .bits w, .bits w] → UInt8 := fun _ _ => 0
  let d2ti : ∀ t, BitVec 8 → Tup FKey [t, t] → UInt8 := fun _ _ _ => 0
  let dExt : ∀ m (_ : Nat), Tup FKey [.bits m] → UInt8 := fun _ _ _ => 0
  let dAddc : ∀ w, Tup FKey [.bits w, .bits w, .bool] → UInt8 := fun _ _ => 0
  OpCode.casesOn (motive := fun s _ _ => Tup FKey s → UInt8) code
    d1t d2t
    (fun t =>
      Ty.casesOn (motive := fun t => Tup FKey [t, t] → UInt8) t
        (fun _ => 0)
        (fun w xy =>
          if h : w = n then if (h ▸ xy.1) == ak && (h ▸ xy.2.1) == bk then 3 else 2 else 0)
        (fun _ _ => 0) (fun _ _ _ => 0))
    d2t d1t d2t d2t d2t d1t (fun _ _ _ => 0)
    d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun _ _ _ _ _ => 0)
    (fun t =>
      Ty.casesOn (motive := fun t => Tup FKey [.bool, t, t] → UInt8) t
        (fun _ => 0)
        (fun w cxy =>
          if h : w = n then
            if _ : 0 < n then
              if cxy.1 == ck && (h ▸ cxy.2.1) == .imm 1#n && (h ▸ cxy.2.2.1) == .imm 0#n then 1
              else 0
            else 0
          else 0)
        (fun _ _ => 0) (fun _ _ _ => 0))
    (fun _ _ _ _ => 0) dExt dExt dExt
    (fun w c => if w == n && c.1 == ck then 1 else 0)
    dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => 0)
    (fun _ _ _ => 0) d2t d2ti d2ti (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) d2ti (fun _ _ _ => 0) d2t
    d2t d2t d2t (fun _ _ => 0) d1t d1t d1t (fun _ _ _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => 0) d1t

/-- Compute `want2` via bounded straight-line lookahead on `k`. -/
def Op.peekWant2 {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (op : Op (FVal V) ts) (next : Nat) (k : Tup (FVal V) ts → Expr (FVal V) L rs) : Bool :=
  let d1t : ∀ t, Tup (Arg (FVal V)) [t] → (Tup (FVal V) [t] → Expr (FVal V) L rs) → Bool :=
    fun _ _ _ => false
  let d2t : ∀ t, Tup (Arg (FVal V)) [t, t] → (Tup (FVal V) [t] → Expr (FVal V) L rs) → Bool :=
    fun _ _ _ => false
  let d1n : ∀ w, Tup (Arg (FVal V)) [.bits w] →
      (Tup (FVal V) [.bits w] → Expr (FVal V) L rs) → Bool := fun _ _ _ => false
  let d2n : ∀ w, Tup (Arg (FVal V)) [.bits w, .bits w] →
      (Tup (FVal V) [.bits w] → Expr (FVal V) L rs) → Bool := fun _ _ _ => false
  let d3n : ∀ w, Tup (Arg (FVal V)) [.bits w, .bits w, .bits w] →
      (Tup (FVal V) [.bits w] → Expr (FVal V) L rs) → Bool := fun _ _ _ => false
  let d2ti : ∀ t, BitVec 8 → Tup (Arg (FVal V)) [t, t] →
      (Tup (FVal V) [t] → Expr (FVal V) L rs) → Bool := fun _ _ _ _ => false
  let dExt : ∀ m w, Tup (Arg (FVal V)) [.bits m] →
      (Tup (FVal V) [.bits w] → Expr (FVal V) L rs) → Bool := fun _ _ _ _ => false
  let dAddc : ∀ w, Tup (Arg (FVal V)) [.bits w, .bits w, .bool] →
      (Tup (FVal V) [.bits w, .bool] → Expr (FVal V) L rs) → Bool := fun _ _ _ => false
  let dMulw : ∀ w, Tup (Arg (FVal V)) [.bits w, .bits w] →
      (Tup (FVal V) [.bits w, .bits w] → Expr (FVal V) L rs) → Bool := fun _ _ _ => false
  OpCode.casesOn
    (motive := fun s r _ => Tup (Arg (FVal V)) s → (Tup (FVal V) r → Expr (FVal V) L rs) → Bool)
    op.code
    d1t
    (fun t =>
      Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [t, t] →
          (Tup (FVal V) [t] → Expr (FVal V) L rs) → Bool) t
        (fun _ _ => false)
        (fun n x k' =>
          if isWideBitsWidth n then
            peekFlagsExpr (addCarryFlagStep n (.var next) x.1.fkey x.2.1.fkey) peekBudget (next + 1)
              (k' (dummyFVals [.bits n] next)) != 0
          else false)
        (fun _ _ _ => false) (fun _ _ _ _ => false))
    (fun t =>
      Ty.casesOn (motive := fun t => Tup (Arg (FVal V)) [t, t] →
          (Tup (FVal V) [t] → Expr (FVal V) L rs) → Bool) t
        (fun _ _ => false)
        (fun n x k' =>
          if isWideBitsWidth n then
            peekFlagsExpr (subBorrowFlagStep n x.1.fkey x.2.1.fkey) peekBudget (next + 1)
              (k' (dummyFVals [.bits n] next)) != 0
          else false)
        (fun _ _ _ => false) (fun _ _ _ _ => false))
    d2t d1t d2t d2t d2t d1t (fun _ _ _ _ => false)
    d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun o t =>
      Ty.casesOn (motive := fun t => ∀ m, m = t.mask → Tup (Arg (FVal V)) [t, t] →
          (Tup (FVal V) [m] → Expr (FVal V) L rs) → Bool) t
        (fun _ _ _ _ => false)
        (fun n _ h x k' =>
          Eq.rec (motive := fun m _ => (Tup (FVal V) [m] → Expr (FVal V) L rs) → Bool)
            (fun k' =>
              CmpOp.casesOn o false false
                (if isWideBitsWidth n then
                  (peekFlagsExpr (cmpBorrowFlagStep n (.var next) x.1.fkey x.2.1.fkey) peekBudget
                    (next + 1) (k' (dummyFVals [.bool] next)) &&& 3) == 3
                 else false)
                false
                (if isWideBitsWidth n then
                  (peekFlagsExpr (cmpBorrowFlagStep n (.var next) x.2.1.fkey x.1.fkey) peekBudget
                    (next + 1) (k' (dummyFVals [.bool] next)) &&& 3) == 3
                 else false)
                false false false false false)
            h.symm k')
        (fun _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false))
    (fun _ _ _ => false) (fun _ _ _ _ _ => false) dExt dExt dExt (fun _ _ _ => false)
    dAddc dAddc dMulw dMulw d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ => false) d2t d2ti d2ti (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) d2ti
    (fun _ _ _ _ => false) d2t
    d2t d2t d2t (fun _ _ _ => false) d1t d1t d1t (fun _ _ _ _ _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) d1t
    op.args k

/-- Lower one kept `.let_` operation in PHOAS `fold`. -/
def Op.foldEmit {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (op : Op (FVal V) ts) (next : Nat) (k : Tup (FVal V) ts → Expr (FVal V) L rs) :
    FoldEmit V ts :=
  op.foldEmitCore next (op.peekWant2 next k)

/-! ## PHOAS `fold` pass -/

mutual
def fold {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (next : Nat) :
    Expr (FVal V) L rs → Expr V L rs
  | .let_ op k =>
    match op.simpAct with
    | some act => fold next (k (act.apply op.args))
    | none =>
      match op.simpProv? with
      | some res => fold next (k res)
      | none =>
        let step := op.foldEmit next k
        .let_ step.op fun xs => fold (next + step.ts'.length) (k (step.wrap xs))
  | .roAddr sym k =>
    .roAddr sym fun p => fold (next + 1) (k (FVal.fresh p next))
  | .fnAddr sym k =>
    .fnAddr sym fun p => fold (next + 1) (k (FVal.fresh p next))
  | .load t a k =>
    .load t a.fout fun v => fold (next + 1) (k (FVal.fresh v next))
  | .store v a k =>
    .store v.fout a.fout (fold next k)
  | .call f (bs := bs) (hint := h) args k =>
    .call f (hint := h) (tupMapArg (fun _ => Arg.fout) args) fun xs =>
      fold (next + bs.length) (k (freshFVals bs xs next))
  | .callTable tbl (bs := bs) idx args k =>
    match idx.fout with
    | .imm c =>
      match tbl.targets[c.toNat]? with
      | some f =>
        .call f (tupMapArg (fun _ => Arg.fout) args) fun xs =>
          fold (next + bs.length) (k (freshFVals bs xs next))
      | none => .hlt
    | .var v =>
      .callTable tbl (.var v) (tupMapArg (fun _ => Arg.fout) args) fun xs =>
        fold (next + bs.length) (k (freshFVals bs xs next))
  | .callInd (bs := bs) fn args k =>
    .callInd fn.fout (tupMapArg (fun _ => Arg.fout) args) fun xs =>
      fold (next + bs.length) (k (freshFVals bs xs next))
  | .stackalloc size align (ts := ts) body k =>
    .stackalloc size align
      (fun p d => fold (next + 1) (body (FVal.fresh p next) d))
      (fun xs => fold (next + ts.length) (k (freshFVals ts xs next)))
  | .jnz c t e =>
    match c.fout with
    | .imm true => fold next t
    | .imm false => fold next e
    | .var v => .jnz (.var v) (fold next t) (fold next e)
  | .jump j args => .jump j (tupMapArg (fun _ => Arg.fout) args)
  | .ret vs => .ret (tupMapArg (fun _ => Arg.fout) vs)
  | .exit f args => .exit f (tupMapArg (fun _ => Arg.fout) args)
  | .hlt => .hlt
  | .group bodies k =>
    .group (fun Js => foldB next (bodies Js)) (fun Js => fold next (k Js))

def foldB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (next : Nat) :
    {sig : List (List Ty)} → Blocks (FVal V) L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (fun xs => fold (next + ts.length) (b (freshFVals ts xs next))) (foldB next bs)
end

/-- Fold constants, trivial ops, algebraic rules, strength reductions, and static branches. -/
def Func.fold {as rs : List Ty} (f : Func as rs) : Func as rs :=
  fun V L xs => LeanQbe.T.fold as.length (f (FVal V) L (freshFVals as xs 0))

end LeanQbe.T
