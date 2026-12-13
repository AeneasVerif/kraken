module

public import LeanQbe.T.Ty
public import Kraken.Mem

/-!
# Target-neutral typed operations and partial memory

* Operands `Arg V t` (`var` or `imm`), operation structures `Op V rs` pairing a signature-indexed
  `OpCode as rs` with an operand tuple `Tup (Arg V) as`.
* Multi-result target-neutral `OpCode` covering scalar/vector/shuffle/SHA/float opcodes plus
  semantics-only opcodes (integer, FP, and conversion ops). `cmp`, `fcmp`, and `blend` carry
  `(m : Ty := t.mask) (h : m = t.mask := by rfl)` so `deriving DecidableEq` succeeds.
* **Relational** `OpCode.wp` (`UB = False`, `unspecified = ∀`), using Lean's `Float.Model` for
  IEEE floating-point operations (leaving NaN results nondeterministic).
* Partial memory `loadVal`, `storeOk`, `storeMem` over `Kraken.Mem 64`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-! ## Operands -/

/-- An operand: a variable or a typed immediate. -/
inductive Arg (V : Ty → Type) (t : Ty) : Type
  | var (v : V t)
  | imm (c : Val t)

/-- Value of a concrete operand. -/
def Arg.val {t : Ty} : Arg Val t → Val t
  | .var v => v
  | .imm c => c

/-- Rename variables inside an operand. -/
def Arg.mapV {V W : Ty → Type} (f : ∀ t, V t → W t) {t : Ty} : Arg V t → Arg W t
  | .var v => .var (f t v)
  | .imm c => .imm c

/-- Variables mentioned by an operand. -/
def Arg.vars {V : Ty → Type} {t : Ty} : Arg V t → List ((u : Ty) × V u)
  | .var v => [⟨t, v⟩]
  | .imm _ => []

@[inline] instance {V : Ty → Type} {t : Ty} [DecidableEq (V t)] : DecidableEq (Arg V t)
  | .var x, .var y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .imm x, .imm y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .var _, .imm _ => isFalse (fun e => by cases e)
  | .imm _, .var _ => isFalse (fun e => by cases e)

instance {V : Ty → Type} {t : Ty} : Inhabited (Arg V t) := ⟨.imm default⟩

instance {V : Ty → Type} {t : Ty} [Repr (V t)] : Repr (Arg V t) where
  reprPrec
    | .var v, p => Repr.addAppParen ("Arg.var " ++ reprArg v) p
    | .imm c, p => Repr.addAppParen ("Arg.imm " ++ reprArg c) p

/-! ## Comparison predicates and `OpCode` -/

/-- Integer comparison predicates. -/
inductive CmpOp
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Flip an integer comparison predicate so `b (o.swap) a = a o b`. -/
def CmpOp.swap : CmpOp → CmpOp
  | .eq => .eq | .ne => .ne
  | .ult => .ugt | .ule => .uge | .ugt => .ult | .uge => .ule
  | .slt => .sgt | .sle => .sge | .sgt => .slt | .sge => .sle

/-- Negate an integer comparison predicate so `a (o.neg) b = !(a o b)`. -/
def CmpOp.neg : CmpOp → CmpOp
  | .eq => .ne | .ne => .eq
  | .ult => .uge | .ule => .ugt | .ugt => .ule | .uge => .ult
  | .slt => .sge | .sle => .sgt | .sgt => .sle | .sge => .slt

/-- IEEE floating-point comparison predicates.
`eq`, `lt`, `le`, `gt`, `ge` are ordered (returning `false` if either operand is NaN);
`ne` is unordered-or-not-equal (`true` on `lt`, `gt`, or when either operand is NaN, matching
IEEE/C `!=`); `ord` is true iff neither operand is NaN; `uno` is true iff either is NaN. -/
inductive FCmpOp
  | eq | ne | lt | le | gt | ge | ord | uno
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Cache locality hint for non-faulting memory prefetch (`prefetcht0`/`pldl1keep`,
`prefetcht1`/`pldl2keep`). -/
inductive PrefetchHint
  | t0 | t1
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Target-neutral opcodes indexed by operand and result type lists. -/
inductive OpCode : List Ty → List Ty → Type
  /-- Pure copy / identity. -/
  | copy (t : Ty) : OpCode [t] [t]
  /-- Integer arithmetic (leaf-wise on pairs/vectors; bit-level on float leaves). -/
  | add (t : Ty) : OpCode [t, t] [t]
  | sub (t : Ty) : OpCode [t, t] [t]
  | mul (t : Ty) : OpCode [t, t] [t]
  | neg (t : Ty) : OpCode [t] [t]
  /-- Bitwise logic (leaf-wise on any type, including floats). -/
  | and (t : Ty) : OpCode [t, t] [t]
  | or (t : Ty) : OpCode [t, t] [t]
  | xor (t : Ty) : OpCode [t, t] [t]
  | not (t : Ty) : OpCode [t] [t]
  /-- 3-input bitwise function with truth table `imm` (`vpternlogd`). -/
  | ternlog (t : Ty) (imm : BitVec 8) : OpCode [t, t, t] [t]
  /-- Shifts and rotates (count reduced modulo leaf bit width; bit-level on float leaves). -/
  | shl (t : Ty) : OpCode [t, t] [t]
  | lshr (t : Ty) : OpCode [t, t] [t]
  | ashr (t : Ty) : OpCode [t, t] [t]
  | rotl (t : Ty) : OpCode [t, t] [t]
  | rotr (t : Ty) : OpCode [t, t] [t]
  /-- Funnel shifts: `fshl hi lo c` / `fshr hi lo c` (`shld`/`shrd`/`EXTR`). -/
  | fshl (n : Nat) : OpCode [.bits n, .bits n, .bits n] [.bits n]
  | fshr (n : Nat) : OpCode [.bits n, .bits n, .bits n] [.bits n]
  /-- Bit and byte permutations. -/
  | bswap (t : Ty) : OpCode [t] [t]
  | clz (n : Nat) : OpCode [.bits n] [.bits n]
  | cls (n : Nat) : OpCode [.bits n] [.bits n]
  | rbit (n : Nat) : OpCode [.bits n] [.bits n]
  | ctz (n : Nat) : OpCode [.bits n] [.bits n]
  | popcnt (n : Nat) : OpCode [.bits n] [.bits n]
  /-- Leaf-wise integer comparisons, returning a mask of `bool`s. -/
  | cmp (o : CmpOp) (t : Ty) (m : Ty := t.mask) (h : m = t.mask := by rfl) : OpCode [t, t] [m]
  /-- Scalar conditional select (`cmovcc`/`CSEL`). -/
  | select (t : Ty) : OpCode [.bool, t, t] [t]
  /-- Lane-wise select on a mask tree (equality index `h` keeps `DecidableEq` derivable). -/
  | blend (t : Ty) (m : Ty := t.mask) (h : m = t.mask := by rfl) : OpCode [m, t, t] [t]
  /-- Integer width extensions, truncations, and boolean materialisation.
  Total for all widths (`zext`/`trunc` use `BitVec.setWidth`, `sext` uses `BitVec.signExtend`). -/
  | zext (m n : Nat) : OpCode [.bits m] [.bits n]
  | sext (m n : Nat) : OpCode [.bits m] [.bits n]
  | trunc (m n : Nat) : OpCode [.bits m] [.bits n]
  | ofBool (n : Nat) : OpCode [.bool] [.bits n]
  /-- Multi-result carry arithmetic (`adc`/`sbb`/`adcx`/`adox`/`ADCS`/`SBCS`). -/
  | addc (n : Nat) : OpCode [.bits n, .bits n, .bool] [.bits n, .bool]
  | subb (n : Nat) : OpCode [.bits n, .bits n, .bool] [.bits n, .bool]
  /-- Full double-width multiplication (`mul`/`mulx`/`MUL`+`UMULH`/`SMULH`). -/
  | umulw (n : Nat) : OpCode [.bits n, .bits n] [.bits n, .bits n]
  | smulw (n : Nat) : OpCode [.bits n, .bits n] [.bits n, .bits n]
  /-- UB division/remainder (`False` on zero divisor or signed `intMin / -1`). -/
  | udiv (n : Nat) : OpCode [.bits n, .bits n] [.bits n]
  | sdiv (n : Nat) : OpCode [.bits n, .bits n] [.bits n]
  | urem (n : Nat) : OpCode [.bits n, .bits n] [.bits n]
  | srem (n : Nat) : OpCode [.bits n, .bits n] [.bits n]
  /-- Hardware-total division/remainder matching AArch64 `UDIV`/`SDIV`+`MSUB`
  (`x / 0 = 0`, `x % 0 = x`, `(intMin).srem (-1) = 0`). -/
  | udiv0 (n : Nat) : OpCode [.bits n, .bits n] [.bits n]
  | sdiv0 (n : Nat) : OpCode [.bits n, .bits n] [.bits n]
  | urem0 (n : Nat) : OpCode [.bits n, .bits n] [.bits n]
  | srem0 (n : Nat) : OpCode [.bits n, .bits n] [.bits n]
  /-- Pair construction, projection, and bitcast. -/
  | mkpair (a b : Ty) : OpCode [a, b] [.pair a b]
  | unpair (a b : Ty) : OpCode [.pair a b] [a, b]
  | bitcast (t u : Ty) (h : t.size = u.size) : OpCode [t] [u]
  /-- x64 128-bit-lane shuffles and blends (`pshufd`/`pshufb`/`palignr`/`pblendw`;
  identity on first operand when `¬simd128Ok t`). -/
  | shufd (t : Ty) (imm : BitVec 8) : OpCode [t] [t]
  | shufb (t : Ty) : OpCode [t, t] [t]
  | alignr (t : Ty) (imm : BitVec 8) : OpCode [t, t] [t]
  | blendw (t : Ty) (imm : BitVec 8) : OpCode [t, t] [t]
  /-- SHA-256 round / message-schedule opcodes (`sha256rnds2`/`sha256msg1`/`sha256msg2`). -/
  | sha256rnds2 : OpCode [v4i32, v4i32, v4i32] [v4i32]
  | sha256msg1 : OpCode [v4i32, v4i32] [v4i32]
  | sha256msg2 : OpCode [v4i32, v4i32] [v4i32]
  /-- Leaf-wise packed integer comparison returning all-ones (`-1`) or `0` on `.bits n` leaves
  (identity on first operand on `.bool`/`.float` leaves). -/
  | pcmpMask (o : CmpOp) (t : Ty) : OpCode [t, t] [t]
  /-- Collect MSB of every `.bits n` (`0 < n`) leaf in little-endian lane order into low `k ≤ 64`
  bits of `i64` (`0#64` if `t` has non-positive/non-`bits` leaves or `> 64` leaves). -/
  | vmovemask (t : Ty) : OpCode [t] [i64]
  /-- Replicate `x : Val s` into all `s`-typed subtrees of `v` (`default` if `s` is not a uniform
  factor of `v`). -/
  | splat (s v : Ty) : OpCode [s] [v]
  /-- Replace the `i`-th `e`-typed subtree of `v` (`v` unchanged if out-of-range / non-factor). -/
  | insertLane (v e : Ty) (i : Nat) : OpCode [v, e] [v]
  /-- Project the `i`-th `e`-typed subtree of `v` (`default` if out-of-range / non-factor). -/
  | extractLane (v e : Ty) (i : Nat) : OpCode [v] [e]
  /-- 256-bit cross-128-bit lane permute (`vperm2i128`; identity on first operand unless `t` is
  `.pair h h` with `h.size = 128`). -/
  | perm128 (t : Ty) (imm : BitVec 8) : OpCode [t, t] [t]
  /-- 256-bit 8-lane dword variable permute (`vpermd`; identity on second operand unless
  `idxTy = v8i32` and `t = v8i32`). -/
  | permd (idxTy t : Ty) : OpCode [idxTy, t] [t]
  /-- IEEE floating-point operations (leaf-wise on float leaves; NaN payloads unspecified;
  identity on first operand / `false` for `fcmp` on non-float leaves). -/
  | fadd (t : Ty) : OpCode [t, t] [t]
  | fsub (t : Ty) : OpCode [t, t] [t]
  | fmul (t : Ty) : OpCode [t, t] [t]
  | fdiv (t : Ty) : OpCode [t, t] [t]
  | ffma (t : Ty) : OpCode [t, t, t] [t]
  | fsqrt (t : Ty) : OpCode [t] [t]
  | fneg (t : Ty) : OpCode [t] [t]
  | fabs (t : Ty) : OpCode [t] [t]
  | fcmp (o : FCmpOp) (t : Ty) (m : Ty := t.mask) (h : m = t.mask := by rfl) : OpCode [t, t] [m]
  /-- Float-to-unsigned-int truncation toward zero. Unspecified (`∀ v, post (v, ())`) on NaN,
  `±∞`, or truncated integer outside `[0, 2^n)` (values in `(-1, 0)` truncate to `0`). -/
  | fptoui (f : Fmt) (n : Nat) : OpCode [.float f] [.bits n]
  /-- Float-to-signed-int truncation toward zero. Unspecified (`∀ v, post (v, ())`) when `n = 0`,
  on NaN/`±∞`, or on truncated integer outside `[-(2^(n-1)), 2^(n-1))`. -/
  | fptosi (f : Fmt) (n : Nat) : OpCode [.float f] [.bits n]
  | uitofp (n : Nat) (f : Fmt) : OpCode [.bits n] [.float f]
  | sitofp (n : Nat) (f : Fmt) : OpCode [.bits n] [.float f]
  | fcvt (f g : Fmt) : OpCode [.float f] [.float g]
  /-- Packed lane-wise IEEE float conversion between matching float trees (`v4f32 → v4f64`, etc.;
  `default` on mismatched/non-float leaves). -/
  | vfcvt (s d : Ty) : OpCode [s] [d]
  /-- Non-faulting cache prefetch hint (`[i64] → []`, semantic no-op). -/
  | prefetch (hint : PrefetchHint) : OpCode [i64] []
  /-- Explicit declassification / make-public identity (`r = x`, zero runtime cost). -/
  | declassify (t : Ty) : OpCode [t] [t]
  deriving DecidableEq

end LeanQbe.T
end

public section

namespace LeanQbe.T

/-- Convenience wrappers for integer comparison opcodes. -/
@[expose, reducible] def OpCode.eq (t : Ty) : OpCode [t, t] [t.mask] := .cmp .eq t
@[expose, reducible] def OpCode.ne (t : Ty) : OpCode [t, t] [t.mask] := .cmp .ne t
@[expose, reducible] def OpCode.ult (t : Ty) : OpCode [t, t] [t.mask] := .cmp .ult t
@[expose, reducible] def OpCode.ule (t : Ty) : OpCode [t, t] [t.mask] := .cmp .ule t
@[expose, reducible] def OpCode.ugt (t : Ty) : OpCode [t, t] [t.mask] := .cmp .ugt t
@[expose, reducible] def OpCode.uge (t : Ty) : OpCode [t, t] [t.mask] := .cmp .uge t
@[expose, reducible] def OpCode.slt (t : Ty) : OpCode [t, t] [t.mask] := .cmp .slt t
@[expose, reducible] def OpCode.sle (t : Ty) : OpCode [t, t] [t.mask] := .cmp .sle t
@[expose, reducible] def OpCode.sgt (t : Ty) : OpCode [t, t] [t.mask] := .cmp .sgt t
@[expose, reducible] def OpCode.sge (t : Ty) : OpCode [t, t] [t.mask] := .cmp .sge t

/-! ## Operation wrapper and builders -/

/-- An operation with its operand tuple; `rs` are its result types. -/
structure Op (V : Ty → Type) (rs : List Ty) : Type where
  {sig : List Ty}
  code : OpCode sig rs
  args : Tup (Arg V) sig

@[expose]
def op1 {V : Ty → Type} {t : Ty} {rs : List Ty} (c : OpCode [t] rs) (a : Arg V t) : Op V rs :=
  ⟨c, (a, ())⟩

@[expose] def op2 {V : Ty → Type} {t u : Ty} {rs : List Ty} (c : OpCode [t, u] rs) (a : Arg V t)
    (b : Arg V u) : Op V rs :=
  ⟨c, (a, b, ())⟩

@[expose]
def op3 {V : Ty → Type} {t u w : Ty} {rs : List Ty} (c : OpCode [t, u, w] rs) (a : Arg V t)
    (b : Arg V u) (d : Arg V w) : Op V rs :=
  ⟨c, (a, b, d, ())⟩

/-- Evaluate a tuple of concrete operands. -/
@[expose] def vals : {ts : List Ty} → Tup (Arg Val) ts → Tup Val ts
  | [], () => ()
  | _ :: _, (a, as) => (a.val, vals as)

/-- Map a variable renaming across all operands of `op`. -/
@[expose]
def Op.mapV {V W : Ty → Type} (f : ∀ t, V t → W t) {rs : List Ty} (op : Op V rs) : Op W rs :=
  ⟨op.code, op.args.map (fun _ a => a.mapV f)⟩

@[expose] def tupVars {V : Ty → Type} : {ts : List Ty} → Tup (Arg V) ts → List ((t : Ty) × V t)
  | [], () => []
  | _ :: _, (a, as) => a.vars ++ tupVars as

/-- All variables referenced by `op`. -/
@[expose] def Op.vars {V : Ty → Type} {rs : List Ty} (op : Op V rs) : List ((t : Ty) × V t) :=
  tupVars op.args

/-! ## Semantic helpers -/

/-- Lift a binary operation leaf-wise over `Val t`. -/
@[expose] def lift2 (f : ∀ {n}, BitVec n → BitVec n → BitVec n) (g : Bool → Bool → Bool) :
    (t : Ty) → Val t → Val t → Val t
  | .bool, a, b => g a b
  | .bits _, a, b => f a b
  | .float _, a, b => f a b
  | .pair s u, a, b => (lift2 f g s a.1 b.1, lift2 f g u a.2 b.2)

/-- Lift a unary operation leaf-wise over `Val t`. -/
@[expose] def lift1 (f : ∀ {n}, BitVec n → BitVec n) (g : Bool → Bool) : (t : Ty) → Val t → Val t
  | .bool, a => g a
  | .bits _, a => f a
  | .float _, a => f a
  | .pair s u, a => (lift1 f g s a.1, lift1 f g u a.2)

/-- Lift a 3-argument bitwise operation leaf-wise over `Val t`. -/
@[expose] def lift3 (f : ∀ {n}, BitVec n → BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool → Bool) : (t : Ty) → Val t → Val t → Val t → Val t
  | .bool, a, b, c => g a b c
  | .bits _, a, b, c => f a b c
  | .float _, a, b, c => f a b c
  | .pair s u, a, b, c => (lift3 f g s a.1 b.1 c.1, lift3 f g u a.2 b.2 c.2)

/-- Lift a comparison leaf-wise over `Val t`, returning `Val t.mask`. -/
@[expose] def liftCmp (f : ∀ {n}, BitVec n → BitVec n → Bool) (g : Bool → Bool → Bool) :
    (t : Ty) → Val t → Val t → Val t.mask
  | .bool, a, b => g a b
  | .bits _, a, b => f a b
  | .float _, a, b => f a b
  | .pair s u, a, b => (liftCmp f g s a.1 b.1, liftCmp f g u a.2 b.2)

/-- Lane-wise select on a mask tree. -/
@[expose] def blendV : (t : Ty) → Val t.mask → Val t → Val t → Val t
  | .bool, c, a, b => if c then a else b
  | .bits _, c, a, b => if c then a else b
  | .float _, c, a, b => if c then a else b
  | .pair s u, c, a, b => (blendV s c.1 a.1 b.1, blendV u c.2 a.2 b.2)

@[expose] def CmpOp.evalBits {n : Nat} : CmpOp → BitVec n → BitVec n → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .ult, a, b => a.ult b
  | .ule, a, b => a.ule b
  | .ugt, a, b => b.ult a
  | .uge, a, b => b.ule a
  | .slt, a, b => a.slt b
  | .sle, a, b => a.sle b
  | .sgt, a, b => b.slt a
  | .sge, a, b => b.sle a

@[expose] def CmpOp.evalBool : CmpOp → Bool → Bool → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .ult, a, b => !a && b
  | .ule, a, b => !a || b
  | .ugt, a, b => a && !b
  | .uge, a, b => a || !b
  | .slt, a, b => a && !b
  | .sle, a, b => a || !b
  | .sgt, a, b => !a && b
  | .sge, a, b => !a || b

/-- Reverse the `w / 8` bytes of `x`. -/
@[expose] def bswapBits {w : Nat} (x : BitVec w) : BitVec w :=
  let n := w / 8
  (go n).setWidth w
where go : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => (go n ++ x.extractLsb' (8 * n) 8).cast (by omega)

/-- Bitwise ternary logic (`vpternlogd` truth table). -/
@[expose] def ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) : BitVec w :=
  let pick (bit : Bool) (v : BitVec w) := if bit then v else ~~~v
  (List.range 8).foldl (fun acc k =>
    if imm.getLsbD k then
      acc ||| (pick (k / 4 % 2 == 1) a &&& pick (k / 2 % 2 == 1) b &&& pick (k % 2 == 1) c)
    else acc) 0#w

@[expose] def ternaryLogicBool (a b c : Bool) (imm : BitVec 8) : Bool :=
  imm.getLsbD (4 * a.toNat + 2 * b.toNat + c.toNat)

/-- `sdivDefined a b` holds iff `b ≠ 0` and `(a, b) ≠ (intMin, -1)`. -/
@[expose] def sdivDefined {n : Nat} (a b : BitVec n) : Bool :=
  b != 0 && !(a == BitVec.intMin n && b == BitVec.allOnes n)

/-- Lane `i` of `v`, cut into `c`-bit lanes from the least significant end. -/
@[expose] def bvLane {w : Nat} (c i : Nat) (v : BitVec w) : BitVec c :=
  v.extractLsb' (c * i) c

/-- Assemble a `w`-bit vector from `c`-bit lane function `f`. -/
@[expose] def bvOfLanes (w c : Nat) (f : Nat → BitVec c) : BitVec w :=
  (List.range (w / c)).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w

/-- Per 16-byte block dword shuffle (`pshufd`). -/
@[expose] def shuffleDwords {w : Nat} (a : BitVec w) (imm : BitVec 8) : BitVec w :=
  bvOfLanes w 32 fun i => bvLane 32 (4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4) a

/-- Per 16-byte block byte shuffle (`pshufb`). -/
@[expose] def shuffleBytes {w : Nat} (a m : BitVec w) : BitVec w :=
  bvOfLanes w 8 fun i =>
    let index := bvLane 8 i m
    if index.msb then 0#8 else bvLane 8 (16 * (i / 16) + index.toNat % 16) a

/-- Per 16-byte block byte shift-right over `(hi, lo)` (`palignr`). -/
@[expose] def alignBytes {w : Nat} (hi lo : BitVec w) (imm : BitVec 8) : BitVec w :=
  bvOfLanes w 8 fun i =>
    let j := i % 16 + imm.toNat
    if j < 16 then bvLane 8 (16 * (i / 16) + j) lo
    else if j < 32 then bvLane 8 (16 * (i / 16) + j - 16) hi
    else 0#8

/-- Per 16-bit word select controlled by `imm` bits mod 8 (`pblendw`). -/
@[expose] def blendWords {w : Nat} (a b : BitVec w) (imm : BitVec 8) : BitVec w :=
  bvOfLanes w 16 fun i => if imm.getLsbD (i % 8) then bvLane 16 i b else bvLane 16 i a

/-- Leaf-wise packed integer comparison (`vpcmpeq*`/`vpcmpgt*`/`CMEQ`/`CMGT`/`CMHI`):
returns `BitVec.allOnes n` when `o.evalBits a b` holds on `.bits n`, `0#n` when false, and
first operand `a` on `.bool` or `.float` leaves. -/
@[expose] def evalPcmpMask (o : CmpOp) : (t : Ty) → Val t → Val t → Val t
  | .bits n, a, b => if o.evalBits a b then BitVec.allOnes n else 0#n
  | .pair s u, a, b => (evalPcmpMask o s a.1 b.1, evalPcmpMask o u a.2 b.2)
  | .bool, a, _ => a
  | .float _, a, _ => a

/-- True iff every leaf of `t` is `.bits n` with `0 < n`. -/
@[expose] def isPosBitsTree : Ty → Bool
  | .bits n => 0 < n
  | .pair a b => isPosBitsTree a && isPosBitsTree b
  | _ => false

/-- Number of atomic leaves in `t`. -/
@[expose] def leafCount : Ty → Nat
  | .pair a b => leafCount a + leafCount b
  | _ => 1

/-- Collect MSBs of `.bits n` (`0 < n`) leaves in little-endian lane order into `BitVec 64`. -/
@[expose] def collectMsbs : (t : Ty) → Val t → BitVec 64
  | .bits n, x => if 0 < n && x.msb then 1#64 else 0#64
  | .pair a b, x => collectMsbs a x.1 ||| (collectMsbs b x.2 <<< leafCount a)
  | _, _ => 0#64

/-- Total `vmovemask` evaluation (`(v)pmovmskb`/`(v)movmskps`): collects MSBs of `≤ 64` positive
`.bits` leaves in little-endian lane order, falling back to `0#64`. -/
@[expose] def evalVmovemask (t : Ty) (x : Val t) : BitVec 64 :=
  if isPosBitsTree t && leafCount t ≤ 64 then collectMsbs t x else 0#64

/-- Number of `e`-typed subtrees partitioning `v`, or `none` if `e` is not a uniform factor. -/
@[expose] def factorLanes (e : Ty) : Ty → Option Nat
  | .bool => if e.beq .bool then some 1 else none
  | .bits n => if e.beq (.bits n) then some 1 else none
  | .float f => if e.beq (.float f) then some 1 else none
  | .pair a b =>
    if e.beq (.pair a b) then some 1
    else match factorLanes e a, factorLanes e b with
      | some na, some nb => some (na + nb)
      | _, _ => none

/-- Replicate `x : Val s` into all `s`-typed subtrees of `v` when `s` is a uniform factor of `v`. -/
@[expose] def splatVal? (s : Ty) (x : Val s) : (v : Ty) → Option (Val v)
  | .bool => if h : s.beq .bool then some (Ty.beq_iff_eq.mp h ▸ x) else none
  | .bits n => if h : s.beq (.bits n) then some (Ty.beq_iff_eq.mp h ▸ x) else none
  | .float f => if h : s.beq (.float f) then some (Ty.beq_iff_eq.mp h ▸ x) else none
  | .pair a b =>
    if h : s.beq (.pair a b) then some (Ty.beq_iff_eq.mp h ▸ x)
    else match splatVal? s x a, splatVal? s x b with
      | some va, some vb => some (va, vb)
      | _, _ => none

/-- Total `splat` evaluation (`vpbroadcast*`/`DUP`), falling back to `default : Val v`. -/
@[expose] def evalSplat (s v : Ty) (x : Val s) : Val v :=
  (splatVal? s x v).getD default

/-- Replace the `i`-th `e`-typed subtree of `v` when `e` is a uniform factor and `i < lanes`. -/
@[expose] def insertLane? (e : Ty) (y : Val e) : (v : Ty) → Nat → Val v → Option (Val v)
  | .bool, i, _ =>
    if h : e.beq .bool then (if i == 0 then some (Ty.beq_iff_eq.mp h ▸ y) else none) else none
  | .bits n, i, _ =>
    if h : e.beq (.bits n) then (if i == 0 then some (Ty.beq_iff_eq.mp h ▸ y) else none) else none
  | .float f, i, _ =>
    if h : e.beq (.float f) then (if i == 0 then some (Ty.beq_iff_eq.mp h ▸ y) else none) else none
  | .pair a b, i, (xa, xb) =>
    if h : e.beq (.pair a b) then
      if i == 0 then some (Ty.beq_iff_eq.mp h ▸ y) else none
    else match factorLanes e a, factorLanes e b with
      | some na, some nb =>
        if i < na then (insertLane? e y a i xa).map (·, xb)
        else if i < na + nb then (insertLane? e y b (i - na) xb).map (xa, ·)
        else none
      | _, _ => none

/-- Total `insertLane` evaluation (`(v)pinsr*`/`INS`), falling back to `x : Val v`. -/
@[expose] def evalInsertLane (v e : Ty) (i : Nat) (x : Val v) (y : Val e) : Val v :=
  (insertLane? e y v i x).getD x

/-- Project the `i`-th `e`-typed subtree of `v` when `e` is a uniform factor and `i < lanes`. -/
@[expose] def extractLane? (e : Ty) : (v : Ty) → Nat → Val v → Option (Val e)
  | .bool, i, x =>
    if h : e.beq .bool then
      if i == 0 then some ((Ty.beq_iff_eq.mp h).symm ▸ x) else none
    else none
  | .bits n, i, x =>
    if h : e.beq (.bits n) then
      if i == 0 then some ((Ty.beq_iff_eq.mp h).symm ▸ x) else none
    else none
  | .float f, i, x =>
    if h : e.beq (.float f) then
      if i == 0 then some ((Ty.beq_iff_eq.mp h).symm ▸ x) else none
    else none
  | .pair a b, i, (xa, xb) =>
    if h : e.beq (.pair a b) then
      if i == 0 then some ((Ty.beq_iff_eq.mp h).symm ▸ (xa, xb)) else none
    else match factorLanes e a, factorLanes e b with
      | some na, some nb =>
        if i < na then extractLane? e a i xa
        else if i < na + nb then extractLane? e b (i - na) xb
        else none
      | _, _ => none

/-- Total `extractLane` evaluation (`(v)pextr*`/`UMOV`), falling back to `default : Val e`. -/
@[expose] def evalExtractLane (v e : Ty) (i : Nat) (x : Val v) : Val e :=
  (extractLane? e v i x).getD default

/-- Select one 128-bit half from `(x0, x1)` and `(y0, y1)` with zero-mask bit (`vperm2i128`). -/
@[expose] def perm128HalfVal {h : Ty} (x0 x1 y0 y1 z : Val h) (ctl : Nat) (zeroBit : Bool) :
    Val h :=
  if zeroBit then z
  else match ctl % 4 with
    | 0 => x0
    | 1 => x1
    | 2 => y0
    | _ => y1

/-- Bit-level 128-bit half selector for `vperm2i128` (`BitVec 256 → BitVec 128`). -/
@[expose] def perm128Half (x y : BitVec 256) (ctl : Nat) (zeroBit : Bool) : BitVec 128 :=
  if zeroBit then 0#128
  else match ctl % 4 with
    | 0 => bvLane 128 0 x
    | 1 => bvLane 128 1 x
    | 2 => bvLane 128 0 y
    | _ => bvLane 128 1 y

/-- Bit-level 256-bit `vperm2i128` evaluation. -/
@[expose] def perm128Bits (x y : BitVec 256) (imm : BitVec 8) : BitVec 256 :=
  perm128Half x y ((imm.toNat / 16) % 4) (imm.getLsbD 7) ++
    perm128Half x y (imm.toNat % 4) (imm.getLsbD 3)

/-- Total `perm128` evaluation (`vperm2i128`): permutes 128-bit halves when `t = .pair h h` with
`h.size = 128` (zero-masking on `imm[3]`/`imm[7]`), else returns `x`. -/
@[expose] def evalPerm128 : (t : Ty) → BitVec 8 → Val t → Val t → Val t
  | .pair a b, imm, (x0, x1), (y0, y1) =>
    if h : a.beq b then
      if ha : a.size == 128 then
        let heq := Ty.beq_iff_eq.mp h
        let z : Val a := ofBits a (0#128 |>.cast (of_decide_eq_true ha).symm)
        let x1' : Val a := heq ▸ x1
        let y0' : Val a := y0
        let y1' : Val a := heq ▸ y1
        let lo := perm128HalfVal x0 x1' y0' y1' z (imm.toNat % 4) (imm.getLsbD 3)
        let hi := perm128HalfVal x0 x1' y0' y1' z ((imm.toNat / 16) % 4) (imm.getLsbD 7)
        (lo, heq ▸ hi)
      else (x0, x1)
    else (x0, x1)
  | _, _, x, _ => x

/-- Select lane `idx % 8` from 8 `i32` lanes (`vpermd`). -/
@[expose] def pick8Dwords (s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 32) (idx : Nat) : BitVec 32 :=
  match idx % 8 with
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  | 4 => s4 | 5 => s5 | 6 => s6 | _ => s7

/-- Evaluate 8-lane `v8i32` variable dword permutation (`out[i] = src[idx[i] % 8]`). -/
@[expose] def evalPermdVec8 (idx src : Val v8i32) : Val v8i32 :=
  let (((i0, i1), (i2, i3)), ((i4, i5), (i6, i7))) := idx
  let (((s0, s1), (s2, s3)), ((s4, s5), (s6, s7))) := src
  let p := pick8Dwords s0 s1 s2 s3 s4 s5 s6 s7
  (((p i0.toNat, p i1.toNat), (p i2.toNat, p i3.toNat)),
   ((p i4.toNat, p i5.toNat), (p i6.toNat, p i7.toNat)))

/-- Total `permd` evaluation (`vpermd`): permutes `v8i32` lanes when `idxTy = v8i32` and
`t = v8i32`, else returns `src` (never UB). -/
@[expose] def evalPermd (idxTy t : Ty) (idx : Val idxTy) (src : Val t) : Val t :=
  if hi : idxTy.beq v8i32 then
    if ht : t.beq v8i32 then
      let idx' : Val v8i32 := Ty.beq_iff_eq.mp hi ▸ idx
      let src' : Val v8i32 := Ty.beq_iff_eq.mp ht ▸ src
      (Ty.beq_iff_eq.mp ht).symm ▸ evalPermdVec8 idx' src'
    else src
  else src

namespace Sha256

@[expose]
def «Σ₀» (x : BitVec 32) : BitVec 32 := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
@[expose]
def «Σ₁» (x : BitVec 32) : BitVec 32 := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
@[expose] def σ₀ (x : BitVec 32) : BitVec 32 := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3
@[expose] def σ₁ (x : BitVec 32) : BitVec 32 := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10
@[expose] def ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)
@[expose] def maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

structure State where
  (a b c d e f g h : BitVec 32)

@[expose] def State.round (s : State) (wk : BitVec 32) : State :=
  let t := ch s.e s.f s.g + «Σ₁» s.e + wk + s.h
  ⟨t + maj s.a s.b s.c + «Σ₀» s.a, s.a, s.b, s.c, t + s.d, s.e, s.f, s.g⟩

@[expose] def rounds2 (cdgh abef wk : BitVec 128) : BitVec 128 :=
  let s : State := ⟨bvLane 32 3 abef, bvLane 32 2 abef, bvLane 32 3 cdgh, bvLane 32 2 cdgh,
    bvLane 32 1 abef, bvLane 32 0 abef, bvLane 32 1 cdgh, bvLane 32 0 cdgh⟩
  let s1 := s.round (bvLane 32 0 wk)
  let s2 := s1.round (bvLane 32 1 wk)
  bvOfLanes 128 32 fun | 0 => s1.e | 1 => s2.e | 2 => s1.a | _ => s2.a

@[expose] def msg1 (w0123 w4 : BitVec 128) : BitVec 128 :=
  bvOfLanes 128 32 fun i =>
    bvLane 32 i w0123 + σ₀ (if i < 3 then bvLane 32 (i + 1) w0123 else bvLane 32 0 w4)

@[expose] def msg2 (sums w : BitVec 128) : BitVec 128 :=
  let w16 := bvLane 32 0 sums + σ₁ (bvLane 32 2 w)
  let w17 := bvLane 32 1 sums + σ₁ (bvLane 32 3 w)
  let w18 := bvLane 32 2 sums + σ₁ w16
  let w19 := bvLane 32 3 sums + σ₁ w17
  bvOfLanes 128 32 fun | 0 => w16 | 1 => w17 | 2 => w18 | _ => w19

end Sha256

/-! ## IEEE floating-point helpers via `Float.Model` -/

/-- `Float.Model.Format` corresponding to `Fmt`. -/
@[expose, reducible] def Fmt.format : Fmt → Float.Model.Format
  | .h => ⟨10, by decide, 5, by decide⟩
  | .s => Float.Model.Format.binary32
  | .d => Float.Model.Format.binary64
  | .q => ⟨112, by decide, 15, by decide⟩

theorem Fmt.format_numBits (f : Fmt) : f.format.numBits = f.width := by
  cases f <;> rfl

@[expose] def unpackFloat (f : Fmt) (x : BitVec f.width) : Float.Model.UnpackedFloat :=
  Float.Model.UnpackedFloat.unpack f.format (x.cast (Fmt.format_numBits f).symm)

@[expose] def packFloat (f : Fmt) (u : Float.Model.UnpackedFloat) : BitVec f.width :=
  (Float.Model.UnpackedFloat.pack f.format u).cast (Fmt.format_numBits f)

/-- True iff the bit representation encodes a NaN in format `f`. -/
@[expose] def isFloatNaN (f : Fmt) (r : BitVec f.width) : Bool :=
  (unpackFloat f r).isNaN

/-- Relational continuation for a float leaf: NaNs are universally quantified (any NaN encoding),
while non-NaN results are deterministic. -/
@[expose]
def floatResultWp (f : Fmt) (res : Float.Model.UnpackedFloat) (k : BitVec f.width → Prop) : Prop :=
  if res.isNaN then ∀ r : BitVec f.width, isFloatNaN f r = true → k r
  else k (packFloat f res)

@[expose]
def liftFloatRel1 (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (t : Ty) → Val t → (Val t → Prop) → Prop
  | .float f, a, k => floatResultWp f (op f.format (unpackFloat f a)) k
  | .pair s u, a, k =>
    liftFloatRel1 op s a.1 fun r1 => liftFloatRel1 op u a.2 fun r2 => k (r1, r2)
  | .bool, a, k => k a
  | .bits _, a, k => k a

@[expose] def liftFloatRel2 (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (t : Ty) → Val t → Val t → (Val t → Prop) → Prop
  | .float f, a, b, k =>
    floatResultWp f (op f.format (unpackFloat f a) (unpackFloat f b)) k
  | .pair s u, a, b, k =>
    liftFloatRel2 op s a.1 b.1 fun r1 => liftFloatRel2 op u a.2 b.2 fun r2 => k (r1, r2)
  | .bool, a, _, k => k a
  | .bits _, a, _, k => k a

@[expose] def liftFloatRel3 (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (t : Ty) → Val t → Val t → Val t → (Val t → Prop) → Prop
  | .float f, a, b, c, k =>
    floatResultWp f (op f.format (unpackFloat f a) (unpackFloat f b) (unpackFloat f c)) k
  | .pair s u, a, b, c, k =>
    liftFloatRel3 op s a.1 b.1 c.1 fun r1 =>
      liftFloatRel3 op u a.2 b.2 c.2 fun r2 => k (r1, r2)
  | .bool, a, _, _, k => k a
  | .bits _, a, _, _, k => k a

/-- Lift a unary raw-bit float leaf operation (`fneg`/`fabs`), acting as identity on non-float
leaves. -/
@[expose] def liftFloatUnary (f : ∀ {n}, BitVec n → BitVec n) : (t : Ty) → Val t → Val t
  | .float _, a => f a
  | .pair s u, a => (liftFloatUnary f s a.1, liftFloatUnary f u a.2)
  | .bool, a => a
  | .bits _, a => a

/-- True iff `t` has a positive 128-bit-multiple bit size for SIMD shuffle/align/blend ops. -/
@[expose] def simd128Ok (t : Ty) : Bool := t.size != 0 && t.size % 128 == 0

/-- Leaf IEEE comparison: `eq`/`lt`/`le`/`gt`/`ge` are ordered (`false` on NaN); `ne` is
unordered-or-not-equal (`true` on `lt`, `gt`, or NaN). -/
@[expose] def fcmpLeaf (o : FCmpOp) (f : Fmt) (a b : BitVec f.width) : Bool :=
  let c := Float.Model.UnpackedFloat.compare (unpackFloat f a) (unpackFloat f b)
  match o, c with
  | .eq, some .eq => true
  | .ne, some .lt | .ne, some .gt | .ne, none => true
  | .lt, some .lt => true
  | .le, some .lt | .le, some .eq => true
  | .gt, some .gt => true
  | .ge, some .gt | .ge, some .eq => true
  | .ord, some _ => true
  | .uno, none => true
  | _, _ => false

@[expose] def liftFCmp (o : FCmpOp) : (t : Ty) → Val t → Val t → Val t.mask
  | .bool, _, _ => false
  | .bits _, _, _ => false
  | .float f, a, b => fcmpLeaf o f a b
  | .pair s u, a, b => (liftFCmp o s a.1 b.1, liftFCmp o u a.2 b.2)

/-- Truncate a finite/zero unpacked float toward zero; `none` for NaN/Inf. -/
@[expose] def truncToInt : Float.Model.UnpackedFloat → Option Int
  | .zero _ => some 0
  | .finite s m e _ =>
    let absVal : Nat := if 0 ≤ e then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat
    some (s.apply absVal)
  | _ => none

/-- Cast a non-NaN unpacked float to format `dst`. -/
@[expose]
def convertFloat (src dst : Fmt) (b : BitVec src.width) (k : BitVec dst.width → Prop) : Prop :=
  match unpackFloat src b with
  | .notANumber => ∀ r : BitVec dst.width, isFloatNaN dst r = true → k r
  | .finite s m e _ =>
    k (packFloat dst (Float.Model.UnpackedFloat.round dst.format s m e))
  | u => k (packFloat dst u)

/-- Lane-wise IEEE float conversion between matching float trees (`convertFloat` per leaf,
`default` on mismatched or non-float leaves). -/
@[expose]
def convertFloatTree : (s d : Ty) → Val s → (Val d → Prop) → Prop
  | .float f, .float g, a, post => convertFloat f g a post
  | .pair s1 s2, .pair d1 d2, (a1, a2), post =>
    convertFloatTree s1 d1 a1 fun r1 => convertFloatTree s2 d2 a2 fun r2 => post (r1, r2)
  | _, d, _, post => post (Val.inhabited d).default

/-! ## Relational `OpCode.wp` and `Op.wp` -/

/-- Relational weakest-precondition semantics of `OpCode`.
Undefined behaviour (`udiv`/`sdiv`/`urem`/`srem` zero/overflow) is `False`;
unspecified results (NaN payloads, out-of-range/NaN `fptoui`/`fptosi`) quantify `∀`. -/
@[expose] def OpCode.wp : {as rs : List Ty} → OpCode as rs → Tup Val as → (Tup Val rs → Prop) → Prop
  | _, _, .copy _, (a, ()), post => post (a, ())
  | _, _, .add t, (a, b, ()), post =>
      post (lift2 (· + ·) (· ^^ ·) t a b, ())
  | _, _, .sub t, (a, b, ()), post =>
      post (lift2 (· - ·) (· ^^ ·) t a b, ())
  | _, _, .mul t, (a, b, ()), post =>
      post (lift2 (· * ·) (· && ·) t a b, ())
  | _, _, .neg t, (a, ()), post =>
      post (lift1 (- ·) id t a, ())
  | _, _, .and t, (a, b, ()), post => post (lift2 (· &&& ·) (· && ·) t a b, ())
  | _, _, .or t, (a, b, ()), post => post (lift2 (· ||| ·) (· || ·) t a b, ())
  | _, _, .xor t, (a, b, ()), post => post (lift2 (· ^^^ ·) (· ^^ ·) t a b, ())
  | _, _, .not t, (a, ()), post => post (lift1 (~~~ ·) (! ·) t a, ())
  | _, _, .ternlog t imm, (a, b, c, ()), post =>
      post (lift3 (fun x y z => ternaryLogic x y z imm)
        (fun x y z => ternaryLogicBool x y z imm) t a b c, ())
  | _, _, .shl t, (a, b, ()), post =>
      post (lift2 (fun {n} x y => x <<< (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .lshr t, (a, b, ()), post =>
      post (lift2 (fun {n} x y => x >>> (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .ashr t, (a, b, ()), post =>
      post (lift2 (fun {n} x y => x.sshiftRight (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .rotl t, (a, b, ()), post =>
      post (lift2 (fun {n} x y => x.rotateLeft (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .rotr t, (a, b, ()), post =>
      post (lift2 (fun {n} x y => x.rotateRight (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .fshl n, (a, b, c, ()), post =>
      post ((((a ++ b) <<< (c.toNat % n)).extractLsb' n n), ())
  | _, _, .fshr n, (a, b, c, ()), post =>
      post ((((a ++ b) >>> (c.toNat % n)).extractLsb' 0 n), ())
  | _, _, .bswap t, (a, ()), post =>
      post (lift1 bswapBits id t a, ())
  | _, _, .clz _, (a, ()), post => post (a.clz, ())
  | _, _, .cls n, (a, ()), post => post ((if a.msb then (~~~a).clz else a.clz) - 1#n, ())
  | _, _, .rbit _, (a, ()), post => post (a.reverse, ())
  | _, _, .ctz _, (a, ()), post => post (a.reverse.clz, ())
  | _, _, .popcnt _, (a, ()), post => post (a.cpop, ())
  | _, _, .cmp o t _ rfl, (a, b, ()), post =>
      post (liftCmp o.evalBits o.evalBool t a b, ())
  | _, _, .select _, (c, a, b, ()), post => post (if c then a else b, ())
  | _, _, .blend t _ rfl, (c, a, b, ()), post => post (blendV t c a b, ())
  | _, _, .zext _ n, (a, ()), post => post (a.setWidth n, ())
  | _, _, .sext _ n, (a, ()), post => post (a.signExtend n, ())
  | _, _, .trunc _ n, (a, ()), post => post (a.setWidth n, ())
  | _, _, .ofBool n, (c, ()), post => post (BitVec.ofNat n c.toNat, ())
  | _, _, .addc n, (a, b, c, ()), post =>
      post (a + b + BitVec.ofNat n c.toNat, decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat), ())
  | _, _, .subb n, (a, b, c, ()), post =>
      post (a - b - BitVec.ofNat n c.toNat, decide (a.toNat < b.toNat + c.toNat), ())
  | _, _, .umulw n, (a, b, ()), post =>
      post (a * b, BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n), ())
  | _, _, .smulw n, (a, b, ()), post =>
      post (a * b, (BitVec.ofInt (n + n) (a.toInt * b.toInt)).extractLsb' n n, ())
  | _, _, .udiv _, (a, b, ()), post => b ≠ 0 ∧ post (a / b, ())
  | _, _, .sdiv _, (a, b, ()), post => sdivDefined a b = true ∧ post (a.sdiv b, ())
  | _, _, .urem _, (a, b, ()), post => b ≠ 0 ∧ post (a % b, ())
  | _, _, .srem _, (a, b, ()), post => sdivDefined a b = true ∧ post (a.srem b, ())
  | _, _, .udiv0 _, (a, b, ()), post => post (if b = 0 then 0 else a / b, ())
  | _, _, .sdiv0 _, (a, b, ()), post => post (if b = 0 then 0 else a.sdiv b, ())
  | _, _, .urem0 _, (a, b, ()), post => post (a % b, ())
  | _, _, .srem0 _, (a, b, ()), post => post (a.srem b, ())
  | _, _, .mkpair _ _, (a, b, ()), post => post ((a, b), ())
  | _, _, .unpair _ _, (p, ()), post => post (p.1, p.2, ())
  | _, _, .bitcast t u h, (a, ()), post => post (ofBits u ((toBits t a).cast h), ())
  | _, _, .shufd t imm, (a, ()), post =>
      post (if simd128Ok t then ofBits t (shuffleDwords (toBits t a) imm) else a, ())
  | _, _, .shufb t, (a, m, ()), post =>
      post (if simd128Ok t then ofBits t (shuffleBytes (toBits t a) (toBits t m)) else a, ())
  | _, _, .alignr t imm, (hi, lo, ()), post =>
      post (if simd128Ok t then ofBits t (alignBytes (toBits t hi) (toBits t lo) imm) else hi, ())
  | _, _, .blendw t imm, (a, b, ()), post =>
      post (if simd128Ok t then ofBits t (blendWords (toBits t a) (toBits t b) imm) else a, ())
  | _, _, .sha256rnds2, (cdgh, abef, wk, ()), post =>
      post (ofBits v4i32
        (Sha256.rounds2 (toBits v4i32 cdgh) (toBits v4i32 abef) (toBits v4i32 wk)), ())
  | _, _, .sha256msg1, (w0123, w4, ()), post =>
      post (ofBits v4i32 (Sha256.msg1 (toBits v4i32 w0123) (toBits v4i32 w4)), ())
  | _, _, .sha256msg2, (sums, w, ()), post =>
      post (ofBits v4i32 (Sha256.msg2 (toBits v4i32 sums) (toBits v4i32 w)), ())
  | _, _, .pcmpMask o t, (a, b, ()), post =>
      post (evalPcmpMask o t a b, ())
  | _, _, .vmovemask t, (a, ()), post =>
      post (evalVmovemask t a, ())
  | _, _, .splat s v, (a, ()), post =>
      post (evalSplat s v a, ())
  | _, _, .insertLane v e i, (a, b, ()), post =>
      post (evalInsertLane v e i a b, ())
  | _, _, .extractLane v e i, (a, ()), post =>
      post (evalExtractLane v e i a, ())
  | _, _, .perm128 t imm, (a, b, ()), post =>
      post (evalPerm128 t imm a b, ())
  | _, _, .permd idxTy t, (idx, src, ()), post =>
      post (evalPermd idxTy t idx src, ())
  | _, _, .fadd t, (a, b, ()), post =>
      liftFloatRel2 Float.Model.UnpackedFloat.add t a b fun r => post (r, ())
  | _, _, .fsub t, (a, b, ()), post =>
      liftFloatRel2 Float.Model.UnpackedFloat.sub t a b fun r => post (r, ())
  | _, _, .fmul t, (a, b, ()), post =>
      liftFloatRel2 Float.Model.UnpackedFloat.mul t a b fun r => post (r, ())
  | _, _, .fdiv t, (a, b, ()), post =>
      liftFloatRel2 Float.Model.UnpackedFloat.div t a b fun r => post (r, ())
  | _, _, .ffma t, (a, b, c, ()), post =>
      liftFloatRel3 Float.Model.UnpackedFloat.fma t a b c fun r => post (r, ())
  | _, _, .fsqrt t, (a, ()), post =>
      liftFloatRel1 Float.Model.UnpackedFloat.sqrt t a fun r => post (r, ())
  | _, _, .fneg t, (a, ()), post =>
      post (liftFloatUnary (fun {n} x => x ^^^ (1#n <<< (n - 1))) t a, ())
  | _, _, .fabs t, (a, ()), post =>
      post (liftFloatUnary (fun {n} x => x &&& ~~~(1#n <<< (n - 1))) t a, ())
  | _, _, .fcmp o t _ rfl, (a, b, ()), post =>
      post (liftFCmp o t a b, ())
  | _, _, .fptoui f n, (a, ()), post =>
      match truncToInt (unpackFloat f a) with
      | some z =>
        if 0 ≤ z ∧ z < (2 ^ n : Int) then post (BitVec.ofInt n z, ())
        else ∀ v : BitVec n, post (v, ())
      | none => ∀ v : BitVec n, post (v, ())
  | _, _, .fptosi f n, (a, ()), post =>
      if n = 0 then ∀ v : BitVec n, post (v, ())
      else match truncToInt (unpackFloat f a) with
      | some z =>
        if -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int) then post (BitVec.ofInt n z, ())
        else ∀ v : BitVec n, post (v, ())
      | none => ∀ v : BitVec n, post (v, ())
  | _, _, .uitofp _ f, (a, ()), post =>
      post (packFloat f (Float.Model.UnpackedFloat.ofInt f.format a.toNat), ())
  | _, _, .sitofp _ f, (a, ()), post =>
      post (packFloat f (Float.Model.UnpackedFloat.ofInt f.format a.toInt), ())
  | _, _, .fcvt f g, (a, ()), post => convertFloat f g a fun r => post (r, ())
  | _, _, .vfcvt s d, (a, ()), post => convertFloatTree s d a fun r => post (r, ())
  | _, _, .prefetch _, (_, ()), post => post ()
  | _, _, .declassify _, (a, ()), post => post (a, ())

/-- True for opcodes that carry microarchitectural side effects (e.g. non-faulting prefetch hints
and explicit declassifications) and must not be dropped by DCE, folded, or deduplicated by GVN. -/
@[expose] def OpCode.isEffectful {sig rs : List Ty} : OpCode sig rs → Bool
  | .prefetch _ | .declassify _ => true
  | _ => false

/-- Weakest precondition of an operation applied to concrete/variable operands. -/
@[expose] def Op.wp {rs : List Ty} (op : Op Val rs) (post : Tup Val rs → Prop) : Prop :=
  op.code.wp (vals op.args) post

/-! ## Partial memory over `Kraken.Mem 64` -/

/-- Load a value of type `t` from address `a` in partial memory `m`.
Returns `none` (UB) if any byte in `[a, a + t.bytes)` is unmapped, or if `t = .bool` and the
loaded byte is not in `{0, 1}` (i.e., `byte > 1`). -/
@[expose] def loadVal (m : Mem 64) (t : Ty) (a : BitVec 64) : Option (Val t) :=
  (m.loadInt a t.bytes).bind fun i =>
    match t with
    | .bool => if i == 0 || i == 1 then some (i == 1) else none
    | .bits n => some (ofBits (.bits n) (BitVec.ofInt n i))
    | .float f => some (ofBits (.float f) (BitVec.ofInt f.width i))
    | .pair x y => some (ofBits (.pair x y) (BitVec.ofInt (x.size + y.size) i))

/-- Store `v : Val t` at address `a` in little-endian byte order. -/
@[expose] def storeMem (m : Mem 64) (t : Ty) (a : BitVec 64) (v : Val t) : Mem 64 :=
  m.storeInt a t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt

/-- A store of `t` at `a` is defined iff all `t.bytes` bytes at `a` are mapped in `m`. -/
@[expose] def storeOk (m : Mem 64) (t : Ty) (a : BitVec 64) : Prop :=
  ∃ i, m.loadInt a t.bytes = some i

theorem floatResultWp_mono (f : Fmt) (res : Float.Model.UnpackedFloat)
    {p q : BitVec f.width → Prop} (h : ∀ r, p r → q r) :
    floatResultWp f res p → floatResultWp f res q := by
  unfold floatResultWp
  split
  · exact fun hp r hr => h r (hp r hr)
  · exact h _

theorem liftFloatRel1_mono (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a : Val t) (p q : Val t → Prop), (∀ r, p r → q r) →
      liftFloatRel1 op t a p → liftFloatRel1 op t a q
  | .float f, _, _, _, h, hp => floatResultWp_mono f _ h hp
  | .pair s u, a, _, _, h, hp =>
      liftFloatRel1_mono op s a.1 _ _
        (fun r1 => liftFloatRel1_mono op u a.2 _ _ (fun r2 => h (r1, r2))) hp
  | .bool, a, _, _, h, hp => h a hp
  | .bits _, a, _, _, h, hp => h a hp

theorem liftFloatRel2_mono (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b : Val t) (p q : Val t → Prop), (∀ r, p r → q r) →
      liftFloatRel2 op t a b p → liftFloatRel2 op t a b q
  | .float f, _, _, _, _, h, hp => floatResultWp_mono f _ h hp
  | .pair s u, a, b, _, _, h, hp =>
      liftFloatRel2_mono op s a.1 b.1 _ _
        (fun r1 => liftFloatRel2_mono op u a.2 b.2 _ _ (fun r2 => h (r1, r2))) hp
  | .bool, a, _, _, _, h, hp => h a hp
  | .bits _, a, _, _, _, h, hp => h a hp

theorem liftFloatRel3_mono (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b c : Val t) (p q : Val t → Prop), (∀ r, p r → q r) →
      liftFloatRel3 op t a b c p → liftFloatRel3 op t a b c q
  | .float f, _, _, _, _, _, h, hp => floatResultWp_mono f _ h hp
  | .pair s u, a, b, c, _, _, h, hp =>
      liftFloatRel3_mono op s a.1 b.1 c.1 _ _
        (fun r1 => liftFloatRel3_mono op u a.2 b.2 c.2 _ _ (fun r2 => h (r1, r2))) hp
  | .bool, a, _, _, _, _, h, hp => h a hp
  | .bits _, a, _, _, _, _, h, hp => h a hp

theorem convertFloat_mono (src dst : Fmt) (b : BitVec src.width)
    {p q : BitVec dst.width → Prop} (h : ∀ r, p r → q r) :
    convertFloat src dst b p → convertFloat src dst b q := by
  dsimp only [convertFloat]
  split
  · exact fun hp r hr => h r (hp r hr)
  · exact h _
  · exact h _

theorem convertFloatTree_mono : ∀ (s d : Ty) (a : Val s) {p q : Val d → Prop},
    (∀ r, p r → q r) → convertFloatTree s d a p → convertFloatTree s d a q
  | .float f, .float g, a, _, _, h, hp => convertFloat_mono f g a h hp
  | .pair s1 s2, .pair d1 d2, (a1, a2), _, _, h, hp =>
    convertFloatTree_mono s1 d1 a1
      (fun r1 hr1 => convertFloatTree_mono s2 d2 a2 (fun r2 => h (r1, r2)) hr1) hp
  | .bool, _, _, _, _, h, hp | .bits _, _, _, _, _, h, hp
  | .float _, .bool, _, _, _, h, hp | .float _, .bits _, _, _, _, h, hp
  | .float _, .pair _ _, _, _, _, h, hp
  | .pair _ _, .bool, _, _, _, h, hp | .pair _ _, .bits _, _, _, _, h, hp
  | .pair _ _, .float _, _, _, _, h, hp => h _ hp

end LeanQbe.T
