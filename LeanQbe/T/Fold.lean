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

@[expose] public section

namespace LeanQbe.T

/-- Kind of widening extension tracked by `ExtDef`. -/
inductive ExtKind
  | sext
  | zext
  deriving DecidableEq, Repr

/-- Opcode corresponding to an `ExtKind`. -/
def ExtKind.toOpCode : ExtKind → (m n : Nat) → OpCode [.bits m] [.bits n]
  | .sext, m, n => .sext m n
  | .zext, m, n => .zext m n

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
def ExtDef (V : Ty → Type) : Ty → Type
  | .bits n => Option (BitsExt V n)
  | .bool | .float _ | .pair _ _ => Unit

/-- Absence of extension provenance at any type `t`. -/
def ExtDef.none {V : Ty → Type} : {t : Ty} → ExtDef V t
  | .bits _ => Option.none
  | .bool | .float _ | .pair _ _ => ()

/-- Kind of unary involution tracked by `UnInv`. -/
inductive InvKind
  | not_
  | bswap
  | rbit
  deriving DecidableEq, Repr

/-- Provenance recording that a value was produced by a pure unary involution on `src`. -/
structure UnInv (V : Ty → Type) (t : Ty) : Type where
  kind : InvKind
  src : Arg V t
  srcKey : FKey t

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
@[reducible] def IdiomDef (V : Ty → Type) : Ty → Type
  | .bits n => BitsIdiom V n
  | .bool => BoolIdiom V
  | .float _ | .pair _ _ => Unit

/-- Absence of idiom provenance at any type `t`. -/
def IdiomDef.none {V : Ty → Type} : {t : Ty} → IdiomDef V t
  | .bits _ => BitsIdiom.none
  | .bool => BoolIdiom.none
  | .float _ | .pair _ _ => ()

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
def Arg.fout {V : Ty → Type} {t : Ty} : Arg (FVal V) t → Arg V t
  | .var p => p.out
  | .imm c => .imm c

/-- Symbolic key of an input operand. -/
def Arg.fkey {V : Ty → Type} {t : Ty} : Arg (FVal V) t → FKey t
  | .var p => p.key
  | .imm c => .imm c

/-- Monomorphic equality decision procedure for `FKey t` without boxed `Nat` closures. -/
@[inline] def fkeyDecEq {t : Ty} : (a b : FKey t) → Decidable (a = b)
  | .var x, .var y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .imm x, .imm y =>
    letI := Val.decEq t
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .var _, .imm _ => isFalse (fun e => by cases e)
  | .imm _, .var _ => isFalse (fun e => by cases e)

instance (priority := high) {t : Ty} : DecidableEq (FKey t) := fkeyDecEq

/-- Extension provenance of an input operand. -/
def Arg.fext {V : Ty → Type} {t : Ty} : Arg (FVal V) t → ExtDef V t
  | .var p => p.ext
  | .imm _ => .none

/-- Involution provenance of an input operand. -/
def Arg.finv {V : Ty → Type} {t : Ty} : Arg (FVal V) t → Option (UnInv V t)
  | .var p => p.inv
  | .imm _ => none

/-- Idiom provenance of an input operand. -/
def Arg.fidiom {V : Ty → Type} {t : Ty} : Arg (FVal V) t → IdiomDef V t
  | .var p => p.idiom
  | .imm _ => .none

/-- Constant `FVal` carrying immediate `c`. -/
def fimm {V : Ty → Type} {t : Ty} (c : Val t) : FVal V t :=
  ⟨.imm c, .imm c, .none, none, .none⟩

/-- Dummy `FVal` carrying symbolic key `.var id` for bounded straight-line lookahead. -/
def dummyFVal {V : Ty → Type} {t : Ty} (id : Nat) : FVal V t :=
  ⟨.imm default, .var id, .none, none, .none⟩

/-- Tuple of dummy `FVal`s starting at symbolic key `next`. -/
def dummyFVals {V : Ty → Type} : (ts : List Ty) → Nat → Tup (FVal V) ts
  | [], _ => ()
  | _ :: ts, next => (dummyFVal next, dummyFVals ts (next + 1))

/-- Promote an `Arg (FVal V) t` to `FVal V t`, preserving extension provenance on variables. -/
def Arg.fpair {V : Ty → Type} {t : Ty} : Arg (FVal V) t → FVal V t
  | .var p => p
  | .imm c => fimm c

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
def OpCode.eval? :
    {sig rs : List Ty} → OpCode sig rs → Tup Val sig → Option (Tup Val rs)
  | _, _, .copy _, (a, ()) => some (a, ())
  | _, _, .add t, (a, b, ()) => some (lift2 (· + ·) (· ^^ ·) t a b, ())
  | _, _, .sub t, (a, b, ()) => some (lift2 (· - ·) (· ^^ ·) t a b, ())
  | _, _, .mul t, (a, b, ()) => some (lift2 (· * ·) (· && ·) t a b, ())
  | _, _, .neg t, (a, ()) => some (lift1 (- ·) id t a, ())
  | _, _, .and t, (a, b, ()) => some (lift2 (· &&& ·) (· && ·) t a b, ())
  | _, _, .or t, (a, b, ()) => some (lift2 (· ||| ·) (· || ·) t a b, ())
  | _, _, .xor t, (a, b, ()) => some (lift2 (· ^^^ ·) (· ^^ ·) t a b, ())
  | _, _, .not t, (a, ()) => some (lift1 (~~~ ·) (! ·) t a, ())
  | _, _, .ternlog t imm, (a, b, c, ()) =>
    some (lift3 (fun x y z => ternaryLogic x y z imm)
      (fun x y z => ternaryLogicBool x y z imm) t a b c, ())
  | _, _, .shl t, (a, b, ()) =>
    some (lift2 (fun {n} x y => x <<< (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .lshr t, (a, b, ()) =>
    some (lift2 (fun {n} x y => x >>> (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .ashr t, (a, b, ()) =>
    some (lift2 (fun {n} x y => x.sshiftRight (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .rotl t, (a, b, ()) =>
    some (lift2 (fun {n} x y => x.rotateLeft (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .rotr t, (a, b, ()) =>
    some (lift2 (fun {n} x y => x.rotateRight (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .fshl n, (a, b, c, ()) =>
    some ((((a ++ b) <<< (c.toNat % n)).extractLsb' n n), ())
  | _, _, .fshr n, (a, b, c, ()) =>
    some ((((a ++ b) >>> (c.toNat % n)).extractLsb' 0 n), ())
  | _, _, .bswap t, (a, ()) => some (lift1 bswapBits id t a, ())
  | _, _, .clz _, (a, ()) => some (a.clz, ())
  | _, _, .cls n, (a, ()) => some ((if a.msb then (~~~a).clz else a.clz) - 1#n, ())
  | _, _, .rbit _, (a, ()) => some (a.reverse, ())
  | _, _, .ctz _, (a, ()) => some (a.reverse.clz, ())
  | _, _, .popcnt _, (a, ()) => some (a.cpop, ())
  | _, _, .cmp o t _ h, (a, b, ()) =>
    some (cast (congrArg (fun u => Tup Val [u]) h.symm)
      (liftCmp o.evalBits o.evalBool t a b, ()))
  | _, _, .select _, (c, a, b, ()) => some (if c then a else b, ())
  | _, _, .blend t _ h, (c, a, b, ()) =>
    some (blendV t (cast (congrArg Val h) c) a b, ())
  | _, _, .zext _ n, (a, ()) => some (a.setWidth n, ())
  | _, _, .sext _ n, (a, ()) => some (a.signExtend n, ())
  | _, _, .trunc _ n, (a, ()) => some (a.setWidth n, ())
  | _, _, .ofBool n, (c, ()) => some (BitVec.ofNat n c.toNat, ())
  | _, _, .addc n, (a, b, c, ()) =>
    some (a + b + BitVec.ofNat n c.toNat,
      decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat), ())
  | _, _, .subb n, (a, b, c, ()) =>
    some (a - b - BitVec.ofNat n c.toNat,
      decide (a.toNat < b.toNat + c.toNat), ())
  | _, _, .umulw n, (a, b, ()) =>
    some (a * b, BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n), ())
  | _, _, .smulw n, (a, b, ()) =>
    some (a * b, (BitVec.ofInt (n + n) (a.toInt * b.toInt)).extractLsb' n n, ())
  | _, _, .udiv _, (a, b, ()) => if b ≠ 0 then some (a / b, ()) else none
  | _, _, .sdiv _, (a, b, ()) => if sdivDefined a b then some (a.sdiv b, ()) else none
  | _, _, .urem _, (a, b, ()) => if b ≠ 0 then some (a % b, ()) else none
  | _, _, .srem _, (a, b, ()) => if sdivDefined a b then some (a.srem b, ()) else none
  | _, _, .udiv0 _, (a, b, ()) => some (if b = 0 then 0 else a / b, ())
  | _, _, .sdiv0 _, (a, b, ()) => some (if b = 0 then 0 else a.sdiv b, ())
  | _, _, .urem0 _, (a, b, ()) => some (a % b, ())
  | _, _, .srem0 _, (a, b, ()) => some (a.srem b, ())
  | _, _, .mkpair _ _, (a, b, ()) => some ((a, b), ())
  | _, _, .unpair _ _, (p, ()) => some (p.1, p.2, ())
  | _, _, .bitcast t u h, (a, ()) => some (ofBits u ((toBits t a).cast h), ())
  | _, _, .shufd t imm, (a, ()) =>
    some (if simd128Ok t then ofBits t (shuffleDwords (toBits t a) imm) else a, ())
  | _, _, .shufb t, (a, m, ()) =>
    some (if simd128Ok t then ofBits t (shuffleBytes (toBits t a) (toBits t m)) else a, ())
  | _, _, .alignr t imm, (hi, lo, ()) =>
    some (if simd128Ok t then ofBits t (alignBytes (toBits t hi) (toBits t lo) imm) else hi, ())
  | _, _, .blendw t imm, (a, b, ()) =>
    some (if simd128Ok t then ofBits t (blendWords (toBits t a) (toBits t b) imm) else a, ())
  | _, _, .sha256rnds2, (cdgh, abef, wk, ()) =>
    some (ofBits v4i32
      (Sha256.rounds2 (toBits v4i32 cdgh) (toBits v4i32 abef) (toBits v4i32 wk)), ())
  | _, _, .sha256msg1, (w0123, w4, ()) =>
    some (ofBits v4i32 (Sha256.msg1 (toBits v4i32 w0123) (toBits v4i32 w4)), ())
  | _, _, .sha256msg2, (sums, w, ()) =>
    some (ofBits v4i32 (Sha256.msg2 (toBits v4i32 sums) (toBits v4i32 w)), ())
  | _, _, .pcmpMask o t, (a, b, ()) => some (evalPcmpMask o t a b, ())
  | _, _, .vmovemask t, (a, ()) => some (evalVmovemask t a, ())
  | _, _, .splat s v, (a, ()) => some (evalSplat s v a, ())
  | _, _, .insertLane v e i, (a, b, ()) => some (evalInsertLane v e i a b, ())
  | _, _, .extractLane v e i, (a, ()) => some (evalExtractLane v e i a, ())
  | _, _, .perm128 t imm, (a, b, ()) => some (evalPerm128 t imm a b, ())
  | _, _, .permd idxTy t, (idx, src, ()) => some (evalPermd idxTy t idx src, ())
  | _, _, .fadd t, (a, b, ()) =>
    (evalFloat2 Float.Model.UnpackedFloat.add t a b).map (·, ())
  | _, _, .fsub t, (a, b, ()) =>
    (evalFloat2 Float.Model.UnpackedFloat.sub t a b).map (·, ())
  | _, _, .fmul t, (a, b, ()) =>
    (evalFloat2 Float.Model.UnpackedFloat.mul t a b).map (·, ())
  | _, _, .fdiv t, (a, b, ()) =>
    (evalFloat2 Float.Model.UnpackedFloat.div t a b).map (·, ())
  | _, _, .ffma t, (a, b, c, ()) =>
    (evalFloat3 Float.Model.UnpackedFloat.fma t a b c).map (·, ())
  | _, _, .fsqrt t, (a, ()) =>
    (evalFloat1 Float.Model.UnpackedFloat.sqrt t a).map (·, ())
  | _, _, .fneg t, (a, ()) =>
    some (liftFloatUnary (fun {n} x => x ^^^ (1#n <<< (n - 1))) t a, ())
  | _, _, .fabs t, (a, ()) =>
    some (liftFloatUnary (fun {n} x => x &&& ~~~(1#n <<< (n - 1))) t a, ())
  | _, _, .fcmp o t _ h, (a, b, ()) =>
    some (cast (congrArg (fun u => Tup Val [u]) h.symm) (liftFCmp o t a b, ()))
  | _, _, .fptoui f n, (a, ()) =>
    some (match truncToInt (unpackFloat f a) with
      | some z => if 0 ≤ z ∧ z < (2 ^ n : Int) then BitVec.ofInt n z else 0#n
      | none => 0#n, ())
  | _, _, .fptosi f n, (a, ()) =>
    some (if n = 0 then 0#n else match truncToInt (unpackFloat f a) with
      | some z =>
        if -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int) then BitVec.ofInt n z else 0#n
      | none => 0#n, ())
  | _, _, .uitofp _ f, (a, ()) =>
    some (packFloat f (Float.Model.UnpackedFloat.ofInt f.format a.toNat), ())
  | _, _, .sitofp _ f, (a, ()) =>
    some (packFloat f (Float.Model.UnpackedFloat.ofInt f.format a.toInt), ())
  | _, _, .fcvt f g, (a, ()) =>
    some (evalConvertFloat f g a, ())
  | _, _, .vfcvt s d, (a, ()) =>
    some (evalConvertFloatTree s d a, ())
  | _, _, .prefetch _, (_, ()) => some ()
  | _, _, .declassify _, (a, ()) => some (a, ())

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
  match a.imm? with
  | some v => isZeroVal t v
  | none => false

def isOnesArg? {V : Ty → Type} {t : Ty} (a : Arg V t) : Bool :=
  match a.imm? with
  | some v => isOnesVal t v
  | none => false

def isOneArg? {V : Ty → Type} {t : Ty} (a : Arg V t) : Bool :=
  match a.imm? with
  | some v => isOneVal t v
  | none => false

def CmpOp.isRefl : CmpOp → Bool
  | .eq | .sle | .sge | .ule | .uge => true
  | .ne | .slt | .sgt | .ult | .ugt => false

/-- Convert signed comparison predicates to their unsigned counterparts (sound on values known to
be zero-extended from a strictly narrower width `m < n`, whose MSB is `0`). -/
def CmpOp.toUnsigned : CmpOp → CmpOp
  | .eq => .eq
  | .ne => .ne
  | .ult | .slt => .ult
  | .ule | .sle => .ule
  | .ugt | .sgt => .ugt
  | .uge | .sge => .uge

/-- Maximum signed `n`-bit two's-complement value (`2^(n-1) - 1` for `n > 0`, `0#0` for `0`). -/
def bvIntMax (n : Nat) : BitVec n := ~~~(BitVec.intMin n)

/-- Constant result for a scalar `.bits n` comparison `x o c` at an extreme bound `c`. -/
def cmpImmBound? (o : CmpOp) (n : Nat) (c : BitVec n) : Option Bool :=
  match o with
  | .ult => if c == 0#n then some false else none
  | .uge => if c == 0#n then some true else none
  | .ugt => if c == BitVec.allOnes n then some false else none
  | .ule => if c == BitVec.allOnes n then some true else none
  | .slt => if c == BitVec.intMin n then some false else none
  | .sge => if c == BitVec.intMin n then some true else none
  | .sgt => if c == bvIntMax n then some false else none
  | .sle => if c == bvIntMax n then some true else none
  | .eq | .ne => none

/-- Normalize a scalar `.bits n` immediate comparison `x o c` away from `.ugt`/`.ule`/`.sgt`/
`.sle` (which x64 flag-coloring would otherwise swap back to `imm` on the left). -/
def normBitsCmpImm (o : CmpOp) (n : Nat) (c : BitVec n) : CmpOp × BitVec n :=
  match o with
  | .ugt =>
    if c == 0#n then (.ne, 0#n)
    else if c != BitVec.allOnes n then (.uge, c + 1#n)
    else (.ugt, c)
  | .ule =>
    if c == 0#n then (.eq, 0#n)
    else if c != BitVec.allOnes n then (.ult, c + 1#n)
    else (.ule, c)
  | .sgt =>
    if c != bvIntMax n then (.sge, c + 1#n)
    else (.sgt, c)
  | .sle =>
    if c != bvIntMax n then (.slt, c + 1#n)
    else (.sle, c)
  | _ => (o, c)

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
  match a.fext with
  | none => base
  | some ea =>
    match b.fout.imm? with
    | some c =>
      let c' := c.setWidth ea.m
      match ea.kind with
      | .sext =>
        if c'.signExtend n == c then ⟨ea.m, o, ea.src, .imm c', ea.srcKey, .imm c'⟩ else base
      | .zext =>
        if c'.setWidth n == c then ⟨ea.m, o.toUnsigned, ea.src, .imm c', ea.srcKey, .imm c'⟩
        else base
    | none =>
      match b.fext with
      | none => base
      | some eb =>
        match ea.kind, eb.kind with
        | .sext, .sext =>
          if h : ea.m = eb.m then ⟨ea.m, o, ea.src, h ▸ eb.src, ea.srcKey, h ▸ eb.srcKey⟩
          else base
        | .zext, .zext =>
          if h : ea.m = eb.m then
            ⟨ea.m, o.toUnsigned, ea.src, h ▸ eb.src, ea.srcKey, h ▸ eb.srcKey⟩
          else base
        | _, _ => base

/-- Orient any immediate to the right and narrow a scalar `.bits n` comparison via
`narrowCmpCore`. -/
def narrowCmp {V : Ty → Type} (o : CmpOp) (n : Nat)
    (a b : Arg (FVal V) (.bits n)) : NarrowCmp V :=
  match a.fout.imm?, b.fout.imm? with
  | some _, none => narrowCmpCore o.swap n b a
  | _, _ => narrowCmpCore o n a b

/-! ## Instruction elimination (`SimpAct`) -/

/-- Replacement for one result of a `let_` instruction: either a constant or an operand of `op`.
Completely independent of `V`, so `Wf` preservation sees identical actions on both sides. -/
inductive SimpElem (u : Ty) (sig : List Ty) : Type
  | imm (c : Val u) : SimpElem u sig
  | arg (i : Member u sig) : SimpElem u sig
  deriving DecidableEq

/-- Replacement tuple for every result of an eliminated `OpCode sig rs`. -/
abbrev SimpAct (sig rs : List Ty) := Tup (fun u => SimpElem u sig) rs

/-- Convert a concrete result tuple into a constant `SimpAct`. -/
def simpImms {sig : List Ty} : {rs : List Ty} → Tup Val rs → SimpAct sig rs
  | [], () => ()
  | _ :: _, (c, cs) => (.imm c, simpImms cs)

/-- Apply a `SimpAct` to the input operands of `op` to obtain replacement `FVal V`s. -/
def SimpAct.apply {V : Ty → Type} {sig : List Ty} (args : Tup (Arg (FVal V)) sig) :
    {rs : List Ty} → SimpAct sig rs → Tup (FVal V) rs
  | [], () => ()
  | _ :: _, (.imm c, act) => (fimm c, SimpAct.apply args act)
  | _ :: _, (.arg i, act) => ((args.get i).fpair, SimpAct.apply args act)

/-- Decide whether `op` simplifies away completely into a `SimpAct`. -/
def Op.simpAct {V : Ty → Type} {rs : List Ty} (op : Op (FVal V) rs) : Option (SimpAct op.sig rs) :=
  if op.code.isEffectful then none else
  let outArgs := tupMapArg (fun _ => Arg.fout) op.args
  match (tupImms? outArgs).bind op.code.eval? with
  | some res => some (simpImms res)
  | none =>
    let ⟨code, args⟩ := op
    match code, args with
    | .copy _, _ => some (.arg .here, ())
    | .add t, (a, b, ()) =>
      if t.hasFloat then none
      else if isZeroArg? b.fout then some (.arg .here, ())
      else if isZeroArg? a.fout then some (.arg (.there .here), ())
      else none
    | .sub t, (a, b, ()) =>
      if t.hasFloat then none
      else if a.fkey == b.fkey then some (.imm (zeroVal t), ())
      else if isZeroArg? b.fout then some (.arg .here, ())
      else none
    | .mul t, (a, b, ()) =>
      if t.hasFloat then none
      else if isZeroArg? a.fout || isZeroArg? b.fout then some (.imm (zeroVal t), ())
      else if isOneArg? b.fout then some (.arg .here, ())
      else if isOneArg? a.fout then some (.arg (.there .here), ())
      else none
    | .neg .bool, _ => some (.arg .here, ())
    | .and t, (a, b, ()) =>
      if isZeroArg? a.fout || isZeroArg? b.fout then some (.imm (zeroVal t), ())
      else if isOnesArg? b.fout then some (.arg .here, ())
      else if isOnesArg? a.fout then some (.arg (.there .here), ())
      else if a.fkey == b.fkey then some (.arg .here, ())
      else none
    | .or t, (a, b, ()) =>
      if isOnesArg? a.fout || isOnesArg? b.fout then some (.imm (onesVal t), ())
      else if isZeroArg? b.fout then some (.arg .here, ())
      else if isZeroArg? a.fout then some (.arg (.there .here), ())
      else if a.fkey == b.fkey then some (.arg .here, ())
      else none
    | .xor t, (a, b, ()) =>
      if a.fkey == b.fkey then some (.imm (zeroVal t), ())
      else if isZeroArg? b.fout then some (.arg .here, ())
      else if isZeroArg? a.fout then some (.arg (.there .here), ())
      else none
    | .ternlog t imm, _ =>
      if imm == 0#8 then some (.imm (zeroVal t), ())
      else if imm == 0xff#8 then some (.imm (onesVal t), ())
      else if imm == 0xf0#8 then some (.arg .here, ())
      else if imm == 0xcc#8 then some (.arg (.there .here), ())
      else if imm == 0xaa#8 then some (.arg (.there (.there .here)), ())
      else none
    | .shl t, (a, b, ()) | .lshr t, (a, b, ()) | .ashr t, (a, b, ())
    | .rotl t, (a, b, ()) | .rotr t, (a, b, ()) =>
      if t.hasFloat then none
      else if isZeroArg? b.fout then some (.arg .here, ())
      else if isZeroArg? a.fout then some (.imm (zeroVal t), ())
      else none
    | .cmp o (.bits n) _ h, (a, b, ()) =>
      let nc := narrowCmp o n a b
      if nc.lhsKey == nc.rhsKey then
        some (.imm (cast (congrArg Val h.symm) o.isRefl), ())
      else match nc.rhs.imm?.bind (cmpImmBound? nc.op nc.w) with
      | some res => some (.imm (cast (congrArg Val h.symm) res), ())
      | none => none
    | .cmp o t _ h, (a, b, ()) =>
      if !t.hasFloat && a.fkey == b.fkey then
        some (.imm (cast (congrArg Val h.symm) (splatMaskVal t o.isRefl)), ())
      else none
    | .select t, (c, a, b, ()) =>
      match c.fout.imm? with
      | some true => some (.arg (.there .here), ())
      | some false => some (.arg (.there (.there .here)), ())
      | none =>
        if a.fkey == b.fkey then some (.arg (.there .here), ())
        else match t with
        | .bool =>
          if a.fout.imm? == some true && b.fout.imm? == some false then some (.arg .here, ())
          else none
        | _ => none
    | .blend t _ h, (c, a, b, ()) =>
      match c.fout.imm? with
      | some mc =>
        let mc' : Val t.mask := cast (congrArg Val h) mc
        if mc' == splatMaskVal t true then some (.arg (.there .here), ())
        else if mc' == splatMaskVal t false then some (.arg (.there (.there .here)), ())
        else if a.fkey == b.fkey then some (.arg (.there .here), ()) else none
      | none => if a.fkey == b.fkey then some (.arg (.there .here), ()) else none
    | .zext m n, _ | .sext m n, _ | .trunc m n, _ =>
      if h : m = n then
        some (cast (congrArg (fun k => SimpAct [.bits m] [.bits k]) h) (.arg .here, ()))
      else none
    | .addc _, (a, b, c, ()) =>
      if c.fout.imm? == some false then
        if isZeroArg? b.fout then some (.arg .here, .imm false, ())
        else if isZeroArg? a.fout then some (.arg (.there .here), .imm false, ())
        else none
      else none
    | .subb n, (a, b, c, ()) =>
      if c.fout.imm? == some false then
        if isZeroArg? b.fout then some (.arg .here, .imm false, ())
        else if a.fkey == b.fkey then some (.imm 0#n, .imm false, ())
        else none
      else none
    | .umulw n, (a, b, ()) | .smulw n, (a, b, ()) =>
      if isZeroArg? a.fout || isZeroArg? b.fout then some (.imm 0#n, .imm 0#n, ()) else none
    | .udiv n, (_, b, ()) =>
      if 0 < n && b.fout.imm? == some 1#n then some (.arg .here, ()) else none
    | .sdiv n, (_, b, ()) =>
      if 1 < n && b.fout.imm? == some 1#n then some (.arg .here, ()) else none
    | .urem n, (_, b, ()) =>
      if 0 < n && b.fout.imm? == some 1#n then some (.imm 0#n, ()) else none
    | .srem n, (_, b, ()) =>
      if 1 < n && b.fout.imm? == some 1#n then some (.imm 0#n, ()) else none
    | .udiv0 n, (_, b, ()) =>
      if b.fout.imm? == some 0#n then some (.imm 0#n, ())
      else if 0 < n && b.fout.imm? == some 1#n then some (.arg .here, ())
      else none
    | .sdiv0 n, (_, b, ()) =>
      if b.fout.imm? == some 0#n then some (.imm 0#n, ())
      else if 1 < n && b.fout.imm? == some 1#n then some (.arg .here, ())
      else none
    | .bitcast t u _, _ =>
      match tyDecEq t u with
      | isTrue htu => some (cast (congrArg (fun k => SimpAct [t] [k]) htu) (.arg .here, ()))
      | isFalse _ => none
    | _, _ => none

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
  let ⟨code, args⟩ := op
  match code, args with
  | .mul t, (a, b, ()) =>
    if t.hasFloat then ⟨.mul t, (a, b, ())⟩
    else match b.imm?.bind (leafPow2Shift? t) with
    | some s => op2 (.shl t) a (.imm s)
    | none =>
      match a.imm?.bind (leafPow2Shift? t) with
      | some s => op2 (.shl t) b (.imm s)
      | none => ⟨.mul t, (a, b, ())⟩
  | .udiv n, (a, b, ()) =>
    match b.imm?.bind (fun c => findPow2 n c n) with
    | some m => op2 (.lshr (.bits n)) a (.imm (BitVec.ofNat n m))
    | none => ⟨.udiv n, (a, b, ())⟩
  | .urem n, (a, b, ()) =>
    match b.imm?.bind (fun c => findPow2 n c n) with
    | some m => op2 (.and (.bits n)) a (.imm (BitVec.twoPow n m - 1#n))
    | none => ⟨.urem n, (a, b, ())⟩
  | code, args => ⟨code, args⟩

/-- Collapse chained widening `ext k m n (ext k e.m m x) -> ext k e.m n x` when `m < n`,
otherwise record `BitsExt` for `(m, a.fout, a.fkey)` when `0 < m < n`. -/
def extTarget {V : Ty → Type} (k : ExtKind) {m n : Nat}
    (a : Arg (FVal V) (.bits m)) : Option (BitsExt V n) :=
  if hm : m < n then
    match a.fext with
    | some e =>
      if e.kind == k then some ⟨k, e.m, e.hpos, Nat.lt_trans e.hlt hm, e.src, e.srcKey⟩
      else if hpos : 0 < m then some ⟨k, m, hpos, hm, a.fout, a.fkey⟩
      else none
    | none =>
      if hpos : 0 < m then some ⟨k, m, hpos, hm, a.fout, a.fkey⟩ else none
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
    match a.fext with
    | some e =>
      if hle : n ≤ e.m then some (.narrow e.m hle e.src)
      else some (.lift ⟨e.kind, e.m, e.hpos, Nat.lt_of_not_ge hle, e.src, e.srcKey⟩)
    | none => none
  else none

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
def asSelectConst? {V : Ty → Type} {n : Nat} : BitsIdiom V n →
    Option (Arg V .bool × FKey .bool × BitVec n × BitVec n)
  | .selectConst cond condKey k1 k2 => some (cond, condKey, k1, k2)
  | .ofBoolVal _ cond condKey => some (cond, condKey, 1#n, 0#n)
  | _ => none

/-- Simplify `cmp o (select c k1 k2) k3` when it collapses to a constant bool or `c`. -/
def simpProvSelectCmpOne? {V : Ty → Type} (o : CmpOp) {n : Nat}
    (a : Arg (FVal V) (.bits n)) (k3 : BitVec n) : Option (FVal V .bool) :=
  match asSelectConst? a.fidiom with
  | some (cond, condKey, k1, k2) =>
    let bt := o.evalBits k1 k3
    let bf := o.evalBits k2 k3
    if bt == bf then some (fimm bt)
    else if bt then some ⟨cond, condKey, .none, none, .none⟩
    else none
  | none => none

/-- Simplify `cmp o (select c k1 k2) k3` (and symmetric `cmp o k3 (select c k1 k2)`) when the
comparison evaluates to a constant bool or `c`. -/
def simpProvSelectCmp? {V : Ty → Type} (o : CmpOp) (n : Nat)
    (a b : Arg (FVal V) (.bits n)) : Option (FVal V .bool) :=
  match b.fout.imm? with
  | some k3 => simpProvSelectCmpOne? o a k3
  | none =>
    match a.fout.imm? with
    | some k3 => simpProvSelectCmpOne? o.swap b k3
    | none => none

/-- Match `cmp o (select c k1 k2) k3` evaluating to `!c`. -/
def selectConstNegOne? {V : Ty → Type} (o : CmpOp) {n : Nat}
    (a : Arg (FVal V) (.bits n)) (k3 : BitVec n) : Option (Arg V .bool × FKey .bool) :=
  match asSelectConst? a.fidiom with
  | some (cond, condKey, k1, k2) =>
    if !o.evalBits k1 k3 && o.evalBits k2 k3 then some (cond, condKey) else none
  | none => none

/-- Match `cmp o (select c k1 k2) k3` (or symmetric `cmp o k3 (select c k1 k2)`) evaluating to
`!c`. -/
def selectConstNeg? {V : Ty → Type} (o : CmpOp) (n : Nat)
    (a b : Arg (FVal V) (.bits n)) : Option (Arg V .bool × FKey .bool) :=
  match b.fout.imm? with
  | some k3 => selectConstNegOne? o a k3
  | none =>
    match a.fout.imm? with
    | some k3 => selectConstNegOne? o.swap b k3
    | none => none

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
  let ⟨code, args⟩ := op
  match code, args with
  | .not _, (a, ()) =>
    match a.finv with
    | some iv =>
      if iv.kind == .not_ then some (⟨iv.src, iv.srcKey, .none, none, .none⟩, ()) else none
    | none => none
  | .bswap t, (a, ()) =>
    if t.bswapOk then
      match a.finv with
      | some iv =>
        if iv.kind == .bswap then some (⟨iv.src, iv.srcKey, .none, none, .none⟩, ()) else none
      | none => none
    else none
  | .rbit _, (a, ()) =>
    match a.finv with
    | some iv =>
      if iv.kind == .rbit then some (⟨iv.src, iv.srcKey, .none, none, .none⟩, ()) else none
    | none => none
  | .trunc _ n, (a, ()) =>
    match a.fext with
    | some e =>
      if h : e.m = n then some (⟨h ▸ e.src, h ▸ e.srcKey, .none, none, .none⟩, ()) else none
    | none => none
  | .cmp o (.bits n) m h, (a, b, ()) =>
    match m, h with
    | .bool, rfl =>
      match simpProvCarryCmp? o n a b with
      | some fv => some (fv, ())
      | none => (simpProvSelectCmp? o n a b).map (·, ())
  | .or .bool, (a, b, ()) =>
    (simpProvBoolOr? a b).map (·, ())
  | _, _ => none

/-! ## Carry (`addc`), borrow (`subb`), and 64×64→128 wide-multiply (`umulw`) idiom helpers -/

/-- Target-supported scalar carry/borrow/wide-multiply widths (`32` and `64`). -/
def isWideBitsWidth (n : Nat) : Bool := n == 32 || n == 64

/-- Total antisymmetric ordering on `FKey i64` used to orient `umulw 64` operands. -/
def fkey64Le : FKey i64 → FKey i64 → Bool
  | .var i, .var j => i ≤ j
  | .var _, .imm _ => true
  | .imm _, .var _ => false
  | .imm c₁, .imm c₂ => c₁.toNat ≤ c₂.toNat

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
def asHiPart? {V : Ty → Type} : BitsIdiom V 64 →
    Option (Bool × Bool × Bool × Bool × Arg V i64 × Arg V i64 × FKey i64 × FKey i64)
  | .mulSame32 true a b ak bk => some (true, false, false, false, a, b, ak, bk)
  | .hiPart h0 h1 h2 h3 a b ak bk => some (h0, h1, h2, h3, a, b, ak, bk)
  | _ => none

/-- Extract `(a, b, ak, bk)` from an `addPlain` or `addcSum` provenance. -/
def asAddPair? {V : Ty → Type} {n : Nat} : BitsIdiom V n →
    Option (Arg V (.bits n) × Arg V (.bits n) × FKey (.bits n) × FKey (.bits n))
  | .addPlain a b ak bk => some (a, b, ak, bk)
  | .addcSum a b ak bk _ _ => some (a, b, ak, bk)
  | _ => none

/-- Extract `(a, b, ak, bk)` from a `subPlain` or `subbDiff` provenance. -/
def asSubPair? {V : Ty → Type} {n : Nat} : BitsIdiom V n →
    Option (Arg V (.bits n) × Arg V (.bits n) × FKey (.bits n) × FKey (.bits n))
  | .subPlain a b ak bk => some (a, b, ak, bk)
  | .subbDiff a b ak bk _ _ => some (a, b, ak, bk)
  | _ => none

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
  match x.fidiom with
  | .mulSame32 false u w uk wk => .p00Lo32 u w uk wk
  | .mulLoHi32 u w uk wk =>
    if fkey64Le uk wk then .midPart false true false u w uk wk
    else .midPart false false true w u wk uk
  | _ => .half32 false x.fout x.fkey

def and64Idiom {V : Ty → Type} (a b : Arg (FVal V) i64) : BitsIdiom V 64 :=
  if b.fout.imm? == some 0xFFFFFFFF#64 then and64MaskIdiom a
  else if a.fout.imm? == some 0xFFFFFFFF#64 then and64MaskIdiom b
  else .none

/-- Idiom provenance for `lshr (.bits 64) a b` when `b` is `32#64`. -/
def lshr64Idiom {V : Ty → Type} (a b : Arg (FVal V) i64) : BitsIdiom V 64 :=
  if b.fout.imm? == some 32#64 then
    match a.fidiom with
    | .mulSame32 false u w uk wk => .midPart true false false u w uk wk
    | .mulLoHi32 u w uk wk =>
      if fkey64Le uk wk then .hiPart false true false false u w uk wk
      else .hiPart false false true false w u wk uk
    | .midPart true true true u w uk wk => .hiPart false false false true u w uk wk
    | _ => .half32 true a.fout a.fkey
  else .none

/-- Idiom provenance for a left shift by `32` (`shl x 32` or `mul x 2^32`). -/
def shl32CoreIdiom {V : Ty → Type} (a : Arg (FVal V) i64) : BitsIdiom V 64 :=
  match a.fidiom with
  | .midPart true true true u w uk wk => .midShl32 u w uk wk
  | .crossSum32 u w uk wk => .crossShl32 u w uk wk
  | .midPart false true true u w uk wk => .crossShl32 u w uk wk
  | _ => .none

def shl64Idiom {V : Ty → Type} (a b : Arg (FVal V) i64) : BitsIdiom V 64 :=
  if b.fout.imm? == some 32#64 then shl32CoreIdiom a else .none

/-- Idiom provenance for kept `mul (.bits 64) a b`. -/
def mul64Idiom {V : Ty → Type} (a b : Arg (FVal V) i64) : BitsIdiom V 64 :=
  if b.fout.imm? == some 0x100000000#64 then shl32CoreIdiom a
  else if a.fout.imm? == some 0x100000000#64 then shl32CoreIdiom b
  else
    match a.fidiom, b.fidiom with
    | .half32 false u uk, .half32 false w wk =>
      let (u', w', uk', wk') := canonPair64 u w uk wk
      .mulSame32 false u' w' uk' wk'
    | .half32 true u uk, .half32 true w wk =>
      let (u', w', uk', wk') := canonPair64 u w uk wk
      .mulSame32 true u' w' uk' wk'
    | .half32 false u uk, .half32 true w wk => .mulLoHi32 u w uk wk
    | .half32 true w wk, .half32 false u uk => .mulLoHi32 u w uk wk
    | _, _ => .none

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
    match add64MulIdiom? a b with
    | some idm => idm
    | none => addCarryBaseIdiom 64 a b
  | n, a, b => addCarryBaseIdiom n a b

/-- Idiom provenance for kept `sub (.bits n) a b`. -/
def subBitsIdiom {V : Ty → Type} (n : Nat) (a b : Arg (FVal V) (.bits n)) :
    BitsIdiom V n :=
  match b.fidiom with
  | .ofBoolVal hpos bin bink => .subOfBool hpos a.fout a.fkey bin bink
  | _ => .subPlain a.fout b.fout a.fkey b.fkey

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
  match a.fidiom, b.fidiom with
  | .p00Lo32 u w uk wk, .midShl32 _ _ uk' wk' =>
    if uk == uk' && wk == wk' then some (u, w) else none
  | .midShl32 u w uk wk, .p00Lo32 _ _ uk' wk' =>
    if uk == uk' && wk == wk' then some (u, w) else none
  | _, _ => none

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
  match a.fidiom, b.fidiom with
  | .borrow1 n x y xk yk, .borrow2 n' _ _ xk' yk' bin _ =>
    if h : n = n' then
      if isWideBitsWidth n && xk == (h ▸ xk') && yk == (h ▸ yk') then
        some (.mk n x y bin)
      else none
    else none
  | _, _ => none

def matchBoolOrSubb? {V : Ty → Type} (a b : Arg (FVal V) .bool) :
    Option (BoolOrSubbMatch V) :=
  match matchBoolOrSubbDir? a b with
  | some m => some m
  | none => matchBoolOrSubbDir? b a

/-- Rewrite a kept `Op (FVal V) rs` into an output `Op V rs`, applying compare narrowing/
immediate canonicalization, boolean `select false true -> not`, extension chains, and
delegating all other opcodes to `Op.rewrite`. -/
def Op.foldRewrite {V : Ty → Type} {rs : List Ty} (op : Op (FVal V) rs) : Op V rs :=
  let ⟨code, args⟩ := op
  match code, args with
  | .cmp o (.bits n) m h, (a, b, ()) =>
    match m, h with
    | .bool, rfl =>
      match selectConstNeg? o n a b with
      | some (cond, _) => op1 (.not .bool) cond
      | none =>
        let nc := narrowCmp o n a b
        match nc.rhs.imm? with
        | some c =>
          let (o', c') := normBitsCmpImm nc.op nc.w c
          op2 (.cmp o' (.bits nc.w) .bool rfl) nc.lhs (.imm c')
        | none =>
          op2 (.cmp nc.op (.bits nc.w) .bool rfl) nc.lhs nc.rhs
  | .cmp o t m h, (a, b, ()) =>
    if !t.hasFloat && a.fout.imm?.isSome && b.fout.imm?.isNone then
      op2 (.cmp o.swap t m h) b.fout a.fout
    else
      op2 (.cmp o t m h) a.fout b.fout
  | .select .bool, (c, a, b, ()) =>
    if a.fout.imm? == some false && b.fout.imm? == some true then op1 (.not .bool) c.fout
    else if a.fout.imm? == some true then op2 (.or .bool) c.fout b.fout
    else if b.fout.imm? == some false then op2 (.and .bool) c.fout a.fout
    else op3 (.select .bool) c.fout a.fout b.fout
  | .select (.bits n), (c, a, b, ()) =>
    if 0 < n && a.fout.imm? == some 1#n && b.fout.imm? == some 0#n then op1 (.ofBool n) c.fout
    else op3 (.select (.bits n)) c.fout a.fout b.fout
  | .sext m n, (a, ()) =>
    match extTarget (n := n) .sext a with
    | some tg => op1 (.sext tg.m n) tg.src
    | none => op1 (.sext m n) a.fout
  | .zext m n, (a, ()) =>
    match extTarget (n := n) .zext a with
    | some tg => op1 (.zext tg.m n) tg.src
    | none => op1 (.zext m n) a.fout
  | .trunc m n, (a, ()) =>
    match truncTarget? m n a with
    | some (.narrow w _ src) => op1 (.trunc w n) src
    | some (.lift tg) => op1 (tg.kind.toOpCode tg.m n) tg.src
    | none => op1 (.trunc m n) a.fout
  | code, args => (⟨code, tupMapArg (fun _ => Arg.fout) args⟩ : Op V rs).rewrite

/-- Wrap the output binders of a kept `let_` operation into `FVal V`s, recording extension,
unary-involution, and carry/borrow/wide-multiply idiom provenances. -/
def Op.foldWrap {V : Ty → Type} {ts : List Ty} (op : Op (FVal V) ts) (next : Nat)
    (xs : Tup V ts) : Tup (FVal V) ts :=
  let ⟨code, args⟩ := op
  match code, args, xs with
  | .sext _ n, (a, ()), (r, ()) =>
    match extTarget (n := n) .sext a with
    | some tg => (⟨.var r, .var next, some tg, none, .none⟩, ())
    | none => freshFVals [.bits n] (r, ()) next
  | .zext m n, (a, ()), (r, ()) =>
    match extTarget (n := n) .zext a with
    | some tg => (⟨.var r, .var next, some tg, none, zextIdiom m n a⟩, ())
    | none => freshFVals [.bits n] (r, ()) next
  | .trunc m n, (a, ()), (r, ()) =>
    match truncTarget? m n a with
    | some (.lift tg) => (⟨.var r, .var next, some tg, none, .none⟩, ())
    | some (.narrow ..) => freshFVals [.bits n] (r, ()) next
    | none => (⟨.var r, .var next, .none, none, truncIdiom m n a⟩, ())
  | .not _, (a, ()), (r, ()) =>
    (⟨.var r, .var next, .none, some ⟨.not_, a.fout, a.fkey⟩, .none⟩, ())
  | .bswap t, (a, ()), (r, ()) =>
    if t.bswapOk then (⟨.var r, .var next, .none, some ⟨.bswap, a.fout, a.fkey⟩, .none⟩, ())
    else freshFVals [t] (r, ()) next
  | .rbit _, (a, ()), (r, ()) =>
    (⟨.var r, .var next, .none, some ⟨.rbit, a.fout, a.fkey⟩, .none⟩, ())
  | .select .bool, (c, a, b, ()), (r, ()) =>
    if a.fout.imm? == some false && b.fout.imm? == some true then
      (⟨.var r, .var next, .none, some ⟨.not_, c.fout, c.fkey⟩, .none⟩, ())
    else freshFVals [.bool] (r, ()) next
  | .select (.bits n), (c, a, b, ()), (r, ()) =>
    (⟨.var r, .var next, .none, none, selectBitsIdiom n c a b⟩, ())
  | .ofBool n, (c, ()), (r, ()) =>
    if hpos : 0 < n then
      (⟨.var r, .var next, .none, none, .ofBoolVal hpos c.fout c.fkey⟩, ())
    else freshFVals [.bits n] (r, ()) next
  | .and (.bits n), (a, b, ()), (r, ()) =>
    (⟨.var r, .var next, .none, none, andBitsIdiom n a b⟩, ())
  | .lshr (.bits n), (a, b, ()), (r, ()) =>
    (⟨.var r, .var next, .none, none, lshrBitsIdiom n a b⟩, ())
  | .shl (.bits n), (a, b, ()), (r, ()) =>
    (⟨.var r, .var next, .none, none, shlBitsIdiom n a b⟩, ())
  | .mul (.bits n), (a, b, ()), (r, ()) =>
    (⟨.var r, .var next, .none, none, mulBitsIdiom n a b⟩, ())
  | .add (.bits n), (a, b, ()), (r, ()) =>
    (⟨.var r, .var next, .none, none, addBitsIdiom n a b⟩, ())
  | .sub (.bits n), (a, b, ()), (r, ()) =>
    (⟨.var r, .var next, .none, none, subBitsIdiom n a b⟩, ())
  | .cmp o (.bits n) m h, (a, b, ()), (r, ()) =>
    match m, h with
    | .bool, rfl =>
      match selectConstNeg? o n a b with
      | some (cond, condKey) =>
        (⟨.var r, .var next, .none, some ⟨.not_, cond, condKey⟩, .none⟩, ())
      | none => (⟨.var r, .var next, .none, none, cmpBitsBoolIdiom o n a b⟩, ())
  | _, _, xs => freshFVals ts xs next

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
    match matchMul128LoOr? a b with
    | some (u, w) =>
      some ⟨[i64, i64], op2 (.umulw 64) u w, fun (r_lo, _, ()) => (FVal.fresh r_lo next, ())⟩
    | none => none
  | _, _, _ => none

/-- Helper matching `umulw 64` promotion on `add (.bits n) a b`. -/
def matchMul128AddStep? {V : Ty → Type} (next : Nat) :
    (n : Nat) → Arg (FVal V) (.bits n) → Arg (FVal V) (.bits n) → Option (FoldEmit V [.bits n])
  | 64, a, b =>
    match matchMul128Add? a b with
    | some (false, u, w) =>
      some ⟨[i64, i64], op2 (.umulw 64) u w,
        fun (r_lo, _, ()) => (FVal.fresh r_lo next, ())⟩
    | some (true, u, w) =>
      some ⟨[i64, i64], op2 (.umulw 64) u w,
        fun (_, r_hi, ()) => (FVal.fresh r_hi (next + 1), ())⟩
    | none => none
  | _, _, _ => none

/-- Recognized 2-result idiom promotions (`umulw 64`, `addc n`, `subb n`). -/
def Op.idiomEmit? {V : Ty → Type} {ts : List Ty} (op : Op (FVal V) ts) (next : Nat)
    (want2 : Bool) : Option (FoldEmit V ts) :=
  let ⟨code, args⟩ := op
  match code, args with
  | .or (.bits n), (a, b, ()) => matchMul128LoOrStep? next n a b
  | .add (.bits n), (a, b, ()) =>
    match matchMul128AddStep? next n a b with
    | some step => some step
    | none =>
      if isWideBitsWidth n then
        match matchAddcIn? n a b with
        | some (.chain x y cin s1Key c1Key) =>
          some ⟨[.bits n, .bool], op3 (.addc n) x y cin,
            fun (r_s, r_c, ()) =>
              (⟨.var r_s, .var next, .none, none,
                .addcChain s1Key c1Key (.var r_c) (.var (next + 1))⟩, ())⟩
        | some (.plain x y cin) =>
          some ⟨[.bits n, .bool], op3 (.addc n) x y cin,
            fun (r_s, _, ()) => (FVal.fresh r_s next, ())⟩
        | none =>
          if want2 then
            some ⟨[.bits n, .bool], op3 (.addc n) a.fout b.fout (.imm false),
              fun (r_s, r_c, ()) =>
                (⟨.var r_s, .var next, .none, none,
                  .addcSum a.fout b.fout a.fkey b.fkey (.var r_c) (.var (next + 1))⟩, ())⟩
          else none
      else none
  | .sub (.bits n), (a, b, ()) =>
    if isWideBitsWidth n then
      match matchSubbIn? n a b with
      | some (x, y, bin) =>
        some ⟨[.bits n, .bool], op3 (.subb n) x y bin,
          fun (r_d, _, ()) => (FVal.fresh r_d next, ())⟩
      | none =>
        if want2 then
          some ⟨[.bits n, .bool], op3 (.subb n) a.fout b.fout (.imm false),
            fun (r_d, r_b, ()) =>
              (⟨.var r_d, .var next, .none, none,
                .subbDiff a.fout b.fout a.fkey b.fkey (.var r_b) (.var (next + 1))⟩, ())⟩
        else none
    else none
  | .cmp o (.bits n) m h, (a, b, ()) =>
    match m, h with
    | .bool, rfl =>
      if isWideBitsWidth n && want2 then
        match o with
        | .ult =>
          some ⟨[.bits n, .bool], op3 (.subb n) a.fout b.fout (.imm false),
            fun (_, r_b, ()) =>
              (⟨.var r_b, .var (next + 1), .none, none,
                cmpBitsBoolIdiom .ult n a b⟩, ())⟩
        | .ugt =>
          some ⟨[.bits n, .bool], op3 (.subb n) b.fout a.fout (.imm false),
            fun (_, r_b, ()) =>
              (⟨.var r_b, .var (next + 1), .none, none,
                cmpBitsBoolIdiom .ugt n a b⟩, ())⟩
        | _ => none
      else none
  | .or .bool, (a, b, ()) =>
    match matchBoolOrSubb? a b with
    | some (.mk n x y bin) =>
      some ⟨[.bits n, .bool], op3 (.subb n) x y bin,
        fun (_, r_b, ()) => (FVal.fresh r_b (next + 1), ())⟩
    | none => none
  | _, _ => none

/-- Lower one kept `.let_` operation given `want2 : Bool` from bounded straight-line lookahead. -/
def Op.foldEmitCore {V : Ty → Type} {ts : List Ty} (op : Op (FVal V) ts) (next : Nat)
    (want2 : Bool) : FoldEmit V ts :=
  match op.idiomEmit? next want2 with
  | some step => step
  | none => ⟨ts, op.foldRewrite, fun xs => op.foldWrap next xs⟩

/-! ## Bounded straight-line lookahead for paired carry/borrow promotion -/

/-- Straight-line lookahead budget (`16` instructions, `O(1)` per candidate). -/
def peekBudget : Nat := 16

/-- Bounded straight-line scan collecting `UInt8` flags over `FKey` operands (stops at
branching/control-flow terminators and `.group`s, completely independent of `V` and `L`). -/
def peekFlagsExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (stepFlags : {sig ts : List Ty} → OpCode sig ts → Tup FKey sig → UInt8) :
    Nat → Nat → Expr (FVal V) L rs → UInt8
  | 0, _, _ => 0
  | fuel + 1, nk, .let_ (ts := ts) op k =>
    stepFlags op.code (tupMapArg (fun _ => Arg.fkey) op.args) |||
      peekFlagsExpr stepFlags fuel (nk + ts.length) (k (dummyFVals ts nk))
  | fuel + 1, nk, .roAddr _ k =>
    peekFlagsExpr stepFlags fuel (nk + 1) (k (dummyFVal nk))
  | fuel + 1, nk, .fnAddr _ k =>
    peekFlagsExpr stepFlags fuel (nk + 1) (k (dummyFVal nk))
  | fuel + 1, nk, .load _ _ k =>
    peekFlagsExpr stepFlags fuel (nk + 1) (k (dummyFVal nk))
  | fuel + 1, nk, .store _ _ k =>
    peekFlagsExpr stepFlags fuel nk k
  | fuel + 1, nk, .call _ (bs := bs) _ k _ =>
    peekFlagsExpr stepFlags fuel (nk + bs.length) (k (dummyFVals bs nk))
  | fuel + 1, nk, .callTable _ (bs := bs) _ _ k =>
    peekFlagsExpr stepFlags fuel (nk + bs.length) (k (dummyFVals bs nk))
  | fuel + 1, nk, .callInd (bs := bs) _ _ k =>
    peekFlagsExpr stepFlags fuel (nk + bs.length) (k (dummyFVals bs nk))
  | _, _, _ => 0

/-- Step flag predicate detecting unsigned carry test on `sk = ak + bk`. -/
def addCarryFlagStep (n : Nat) (sk ak bk : FKey (.bits n)) :
    {sig ts : List Ty} → OpCode sig ts → Tup FKey sig → UInt8
  | _, _, .cmp .ult (.bits w) .bool _, (x, y, ()) =>
    if h : w = n then
      if (h ▸ x) == sk && ((h ▸ y) == ak || (h ▸ y) == bk) then 1 else 0
    else 0
  | _, _, .cmp .ugt (.bits w) .bool _, (x, y, ()) =>
    if h : w = n then
      if (h ▸ y) == sk && ((h ▸ x) == ak || (h ▸ x) == bk) then 1 else 0
    else 0
  | _, _, _, _ => 0

/-- Step flag predicate detecting unsigned borrow test `ak <u bk` paired after `ak - bk`. -/
def subBorrowFlagStep (n : Nat) (ak bk : FKey (.bits n)) :
    {sig ts : List Ty} → OpCode sig ts → Tup FKey sig → UInt8
  | _, _, .cmp .ult (.bits w) .bool _, (x, y, ()) =>
    if h : w = n then
      if (h ▸ x) == ak && (h ▸ y) == bk then 1 else 0
    else 0
  | _, _, .cmp .ugt (.bits w) .bool _, (x, y, ()) =>
    if h : w = n then
      if (h ▸ x) == bk && (h ▸ y) == ak then 1 else 0
    else 0
  | _, _, _, _ => 0

/-- Step flag predicate detecting borrow subtraction paired with `ck = (ak <u bk)`:
sets `3` if `sub (.bits n) ak bk` appears directly, or `1` when `ck` is materialized to `0/1`
and `2` when any `sub (.bits n)` appears in the block. -/
def cmpBorrowFlagStep (n : Nat) (ck : FKey .bool) (ak bk : FKey (.bits n)) :
    {sig ts : List Ty} → OpCode sig ts → Tup FKey sig → UInt8
  | _, _, .sub (.bits w), (x, y, ()) =>
    if h : w = n then
      if (h ▸ x) == ak && (h ▸ y) == bk then 3 else 2
    else 0
  | _, _, .select (.bits w), (c, x, y, ()) =>
    if h : w = n then
      if _ : 0 < n then
        if c == ck && (h ▸ x) == .imm 1#n && (h ▸ y) == .imm 0#n then 1 else 0
      else 0
    else 0
  | _, _, .ofBool w, (c, ()) =>
    if w == n && c == ck then 1 else 0
  | _, _, _, _ => 0

/-- Compute `want2` via bounded straight-line lookahead on `k`. -/
def Op.peekWant2 {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (op : Op (FVal V) ts) (next : Nat) (k : Tup (FVal V) ts → Expr (FVal V) L rs) : Bool :=
  let ⟨code, args⟩ := op
  match code, args with
  | .add (.bits n), (a, b, ()) =>
    if isWideBitsWidth n then
      peekFlagsExpr (addCarryFlagStep n (.var next) a.fkey b.fkey) peekBudget (next + 1)
        (k (dummyFVals [.bits n] next)) != 0
    else false
  | .sub (.bits n), (a, b, ()) =>
    if isWideBitsWidth n then
      peekFlagsExpr (subBorrowFlagStep n a.fkey b.fkey) peekBudget (next + 1)
        (k (dummyFVals [.bits n] next)) != 0
    else false
  | .cmp .ult (.bits n) m h, (a, b, ()) =>
    match m, h with
    | .bool, rfl =>
      if isWideBitsWidth n then
        (peekFlagsExpr (cmpBorrowFlagStep n (.var next) a.fkey b.fkey) peekBudget (next + 1)
          (k (dummyFVals [.bool] next)) &&& 3) == 3
      else false
  | .cmp .ugt (.bits n) m h, (a, b, ()) =>
    match m, h with
    | .bool, rfl =>
      if isWideBitsWidth n then
        (peekFlagsExpr (cmpBorrowFlagStep n (.var next) b.fkey a.fkey) peekBudget (next + 1)
          (k (dummyFVals [.bool] next)) &&& 3) == 3
      else false
  | _, _ => false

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
