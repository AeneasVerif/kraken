module

public import LeanQbe.T.Notation

/-!
# Track B Saturated PHOAS Combinators (`FiatCrypto.Sat.SatK`)

Pure PHOAS/CPS multi-limb arithmetic combinators over `Arg V i64` and `Arg V .bool`
with static `.imm` folding (per Track B §2.4):
- `(0, y)` / `(x, 0)` product pairs emit `0` instructions;
- `(2^32, x)` / `(x, 2^32)` product pairs emit `shl 32` + `lshr 32` (`0` `umulw`s);
- `a + 0 + false` and `0 + b + false` carry-chain steps fold to `0` instructions;
- `productScanRawK` / `productScanK`, `addChainK` / `addK`, `subBorrowK`, `diagonalK` /
  `addDiagonalK`, `selectNK`, and `condSubK` emit straight-line branch-free LeanQbe IR
  lowering to dual-carry `mulx` + `adcx` + `adox` / `MUL`+`UMULH`+`ADCS` and `cmovcc`/`CSEL`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Sat

open LeanQbe.T

@[expose] public section

/-- True iff `a` is syntactically the immediate constant `0#64` (parametric in `V`). -/
def argIsZero {V : Ty → Type} : Arg V i64 → Bool
  | .imm v => v == 0#64
  | .var _ => false

/-- True iff `a` is syntactically the immediate constant `2^32` (`0x100000000#64`). -/
def argIsPow32 {V : Ty → Type} : Arg V i64 → Bool
  | .imm v => v == 0x100000000#64
  | .var _ => false

/-- True iff `c` is syntactically the immediate boolean `false` (parametric in `V`). -/
def argIsFalse {V : Ty → Type} : Arg V .bool → Bool
  | .imm b => !b
  | .var _ => false

/-- Zero-overhead `addc`: elides `a + 0 + false` and `0 + b + false` at IR construction time. -/
def addcOptK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a b : Arg V i64) (c : Arg V .bool)
    (k : Arg V i64 → Arg V .bool → Expr V L rs) : Expr V L rs :=
  if argIsZero b && argIsFalse c then k a (.imm false)
  else if argIsZero a && argIsFalse c then k b (.imm false)
  else .let_ (Op.mk (.addc 64) (a, b, c, ())) fun (s, co, ()) => k (.var s) (.var co)

/-- Emit `(lo, hi)` for product `x * y` with static `.imm` folding:
- `0` instructions when either factor is `.imm 0#64`,
- `shl 32` + `lshr 32` (`0` multiplies) when either factor is `.imm (2^32)`,
- `umulw 64` (`mulx` / `MUL+UMULH`) otherwise. -/
def prodPairK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x y : Arg V i64) (k : Arg V i64 → Arg V i64 → Expr V L rs) : Expr V L rs :=
  if argIsZero x || argIsZero y then
    k (.imm 0#64) (.imm 0#64)
  else if argIsPow32 x then
    .let_ (Op.mk (.shl i64) (y, .imm 32#64, ())) fun (lo, ()) =>
      .let_ (Op.mk (.lshr i64) (y, .imm 32#64, ())) fun (hi, ()) =>
        k (.var lo) (.var hi)
  else if argIsPow32 y then
    .let_ (Op.mk (.shl i64) (x, .imm 32#64, ())) fun (lo, ()) =>
      .let_ (Op.mk (.lshr i64) (x, .imm 32#64, ())) fun (hi, ()) =>
        k (.var lo) (.var hi)
  else
    .let_ (Op.mk (.umulw 64) (x, y, ())) fun (lo, hi, ()) =>
      k (.var lo) (.var hi)

/-- Dual-carry `WS.productScan'` combinator over `64`-bit limbs (`mulx` + `adcx` + `adox`).
For each `(x, y)` in `pps`, computes `(p, h')`, adds `acc_i + h + c -> (z1, c')` on the first
carry chain, and `z1 + p + o -> (z, o')` on the second carry chain. -/
def productScanRawK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acc : List (Arg V i64)) :
    List (Arg V i64 × Arg V i64) → Arg V i64 → Arg V .bool → Arg V .bool →
    (List (Arg V i64) → Arg V i64 → Arg V .bool → Arg V .bool → Expr V L rs) → Expr V L rs
  | [], h, c, o, k => k [] h c o
  | (x, y) :: pps, h, c, o, k =>
    let ai := acc.headD (.imm 0#64)
    prodPairK x y fun p h' =>
      addcOptK ai h c fun z1 c' =>
        addcOptK z1 p o fun z o' =>
          productScanRawK acc.tail pps h' c' o' fun zs hOut cOut oOut =>
            k (z :: zs) hOut cOut oOut

/-- Full `WS.productScan` combinator: runs `productScanRawK` and collapses `(h', c', o')` into a
single top carry limb `top` (plus overflow flags `(c1, c2)` that vanish whenever `top < 2^64`). -/
def productScanK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acc : List (Arg V i64)) (pps : List (Arg V i64 × Arg V i64))
    (h : Arg V i64) (c o : Arg V .bool)
    (k : List (Arg V i64) → Arg V i64 → Arg V .bool → Arg V .bool → Expr V L rs) :
    Expr V L rs :=
  productScanRawK acc pps h c o fun zs h' c' o' =>
    addcOptK h' (.imm 0#64) c' fun h1 c1 =>
      addcOptK h1 (.imm 0#64) o' fun h2 c2 =>
        k zs h2 c1 c2

/-- Parametric `n`-limb carry-chain addition (`WS.add'`) with carry-in `cin` and carry-out. -/
def addChainK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (Arg V i64) → List (Arg V i64) → Arg V .bool →
    (List (Arg V i64) → Arg V .bool → Expr V L rs) → Expr V L rs
  | [], _, cin, k => k [] cin
  | a :: as, bs, cin, k =>
    let b := bs.headD (.imm 0#64)
    addcOptK a b cin fun s c' =>
      addChainK as bs.tail c' fun ss co => k (s :: ss) co

/-- Parametric `n`-limb addition with initial carry `.imm false`. -/
def addK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (as bs : List (Arg V i64))
    (k : List (Arg V i64) → Arg V .bool → Expr V L rs) : Expr V L rs :=
  addChainK as bs (.imm false) k

/-- Parametric `n`-limb borrow-chain subtraction (`WS.subBorrow`) with borrow-in `bin`. -/
def subBorrowK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (Arg V i64) → List (Arg V i64) → Arg V .bool →
    (List (Arg V i64) → Arg V .bool → Expr V L rs) → Expr V L rs
  | [], _, bin, k => k [] bin
  | a :: as, bs, bin, k =>
    let b := bs.headD (.imm 0#64)
    .let_ (Op.mk (.subb 64) (a, b, bin, ())) fun (d, bo, ()) =>
      subBorrowK as bs.tail (.var bo) fun ds bout => k (.var d :: ds) bout

/-- Standalone diagonal squaring expansion (`WS.diagonal`): `[x_0, ...] ↦ [lo_0, hi_0, ...]`. -/
def diagonalK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (Arg V i64) → (List (Arg V i64) → Expr V L rs) → Expr V L rs
  | [], k => k []
  | x :: xs, k =>
    .let_ (Op.mk (.umulw 64) (x, x, ())) fun (lo, hi, ()) =>
      diagonalK xs fun rest => k (.var lo :: .var hi :: rest)

/-- Register-pressure-optimal fused `WS.addDiagonal`: interleaves each `umulw x_i, x_i` with its
two `addc` steps so only `2` product registers are live at once (`0` spills in `p256_sqr`). -/
def addDiagonalK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (Arg V i64) → List (Arg V i64) → Arg V .bool →
    (List (Arg V i64) → Arg V .bool → Expr V L rs) → Expr V L rs
  | _, [], cin, k => k [] cin
  | acc, x :: xs, cin, k =>
    let a0 := acc.headD (.imm 0#64)
    let a1 := acc.tail.headD (.imm 0#64)
    .let_ (Op.mk (.umulw 64) (x, x, ())) fun (lo, hi, ()) =>
      addcOptK a0 (.var lo) cin fun s0 c0 =>
        addcOptK a1 (.var hi) c0 fun s1 c1 =>
          addDiagonalK acc.tail.tail xs c1 fun rest co => k (s0 :: s1 :: rest) co

/-- Parametric `n`-limb branchless conditional select (`WS.select'`, via `.select i64`). -/
def selectNK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (cond : Arg V .bool) :
    List (Arg V i64) → List (Arg V i64) →
    (List (V i64) → Expr V L rs) → Expr V L rs
  | [], _, k => k []
  | _, [], k => k []
  | t :: ts, e :: es, k =>
    .let_ (Op.mk (.select i64) (cond, t, e, ())) fun (r, ()) =>
      selectNK cond ts es fun rest => k (r :: rest)

/-- Parametric branchless conditional subtraction (`(WS.condSub).take outLen`): computes
`ds = as - bs` with borrow `w` via `subBorrowK`, then selects `if w then as else ds` on the
low `outLen` limbs via `selectNK`. -/
def condSubK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (outLen : Nat) (as bs : List (Arg V i64))
    (k : List (V i64) → Expr V L rs) : Expr V L rs :=
  subBorrowK as bs (.imm false) fun ds borrow =>
    selectNK borrow (as.take outLen) (ds.take outLen) k

end

end LeanQbe.T.Examples.FiatCrypto.Sat
