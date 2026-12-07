module

public import LeanQbe.T.Notation
public import LeanQbe.T.Examples.FiatCrypto.Core.Bounds

/-!
# Memoized Direct-to-PHOAS Lowering (`FiatCrypto.Core.LowerK`)

Structurally recursive CPS lowering `lowerK` from ideal-integer expression trees `E`
directly to PHOAS `LeanQbe.T.Expr`, recovering CSE sharing via a structural cache (with
memoized interval bounds so `E.rng` is never re-traversed on shared subtrees), plus
`lowerSchedK` accepting untrusted `order`, `swap`, and `reload` schedule inputs.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.FiatCrypto.Core

open LeanQbe.T

/-- Lowered representation of an expression node in PHOAS SSA variables. -/
inductive Slot (V : Ty → Type) where
  | k (c : BitVec 64)             -- compile-time constant
  | w (x : V i64)                 -- single 64-bit word, value < 2^64
  | d (lo hi : V i64)             -- 128-bit pair, value = lo + 2^64 * hi < 2^128

/-- Extract an `Arg V i64` from a single-word or constant slot. -/
def Slot.asArg? {V : Ty → Type} : Slot V → Option (Arg V i64)
  | .k c => some (.imm c)
  | .w x => some (.var x)
  | .d _ _ => none

/-- Extract the low 64-bit `Arg V i64` of any slot. -/
def Slot.loArg {V : Ty → Type} : Slot V → Arg V i64
  | .k c => .imm c
  | .w x => .var x
  | .d lo _ => .var lo

/-- Structural memoization cache mapping lowered subtrees to their interval and `Slot`. -/
abbrev Cache (V : Ty → Type) := List (E × (Nat × Nat) × Slot V)

/-- Lookup a subtree in the lowering cache using exposed `E.beq`. -/
def Cache.lookup {V : Ty → Type} (cache : Cache V) (e : E) : Option ((Nat × Nat) × Slot V) :=
  match cache with
  | [] => none
  | (e', r, s) :: rest => if E.beq e' e then some (r, s) else Cache.lookup rest e

/-- Emit single-word addition (or constant-fold `k + k`). -/
def emitAddW {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sa sb : Slot V) (k : Slot V → Expr V L rs) : Expr V L rs :=
  match sa, sb with
  | .k ca, .k cb => k (.k (ca + cb))
  | _, _ =>
    .let_ (Op.mk (.add i64) (sa.loArg, sb.loArg, ())) fun (r, ()) => k (.w r)

/-- Emit double-word addition (`d + d`, `d + w/k`, `w/k + d`, or overflowing `w/k + w/k`). -/
def emitAddD {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sa sb : Slot V) (k : Slot V → Expr V L rs) : Expr V L rs :=
  match sa, sb with
  | .d loa hia, .d lob hib =>
    .let_ (Op.mk (.addc 64) (.var loa, .var lob, .imm false, ())) fun (lo, c, ()) =>
    .let_ (Op.mk (.addc 64) (.var hia, .var hib, .var c, ())) fun (hi, _, ()) =>
    k (.d lo hi)
  | .d loa hia, _ =>
    .let_ (Op.mk (.addc 64) (.var loa, sb.loArg, .imm false, ())) fun (lo, c, ()) =>
    .let_ (Op.mk (.addc 64) (.var hia, .imm 0#64, .var c, ())) fun (hi, _, ()) =>
    k (.d lo hi)
  | _, .d lob hib =>
    .let_ (Op.mk (.addc 64) (.var lob, sa.loArg, .imm false, ())) fun (lo, c, ()) =>
    .let_ (Op.mk (.addc 64) (.var hib, .imm 0#64, .var c, ())) fun (hi, _, ()) =>
    k (.d lo hi)
  | _, _ =>
    .let_ (Op.mk (.addc 64) (sa.loArg, sb.loArg, .imm false, ())) fun (lo, c, ()) =>
    .let_ (Op.mk (.ofBool 64) (.var c, ())) fun (hi, ()) =>
    k (.d lo hi)

/-- Emit single-word subtraction (or constant-fold `k - k`). -/
def emitSubW {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sa sb : Slot V) (k : Slot V → Expr V L rs) : Expr V L rs :=
  match sa, sb with
  | .k ca, .k cb => k (.k (ca - cb))
  | _, _ =>
    .let_ (Op.mk (.sub i64) (sa.loArg, sb.loArg, ())) fun (r, ()) => k (.w r)

/-- Emit single-word multiplication (or constant-fold `k * k`). -/
def emitMulW {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sa sb : Slot V) (k : Slot V → Expr V L rs) : Expr V L rs :=
  match sa, sb with
  | .k ca, .k cb => k (.k (ca * cb))
  | _, _ =>
    .let_ (Op.mk (.mul i64) (sa.loArg, sb.loArg, ())) fun (r, ()) => k (.w r)

/-- Emit widening `64 × 64 → 128` multiplication via `umulw`. -/
def emitMulD {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sa sb : Slot V) (k : Slot V → Expr V L rs) : Expr V L rs :=
  .let_ (Op.mk (.umulw 64) (sa.loArg, sb.loArg, ())) fun (lo, hi, ()) => k (.d lo hi)

/-- Emit logical right shift by `sh` producing a single word (`< 2^64`). -/
def emitShr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sa : Slot V) (sh : Nat) (k : Slot V → Expr V L rs) : Expr V L rs :=
  match sa with
  | .k ca =>
    if sh < 64 then k (.k (ca >>> sh)) else k (.k 0#64)
  | .w x =>
    if sh == 0 then k (.w x)
    else if sh < 64 then
      .let_ (Op.mk (.lshr i64) (.var x, .imm (BitVec.ofNat 64 sh), ())) fun (r, ()) => k (.w r)
    else k (.k 0#64)
  | .d lo hi =>
    if sh == 0 then k (.w lo)
    else if sh < 64 then
      .let_ (Op.mk (.fshr 64) (.var hi, .var lo, .imm (BitVec.ofNat 64 sh), ())) fun (r, ()) =>
        k (.w r)
    else if sh == 64 then k (.w hi)
    else if sh < 128 then
      .let_ (Op.mk (.lshr i64) (.var hi, .imm (BitVec.ofNat 64 (sh - 64)), ())) fun (r, ()) =>
        k (.w r)
    else k (.k 0#64)

/-- Emit low `sh`-bit mask (`a mod 2^sh`, `sh ≤ 64`) producing a single word. -/
def emitLow {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sa : Slot V) (sh : Nat) (k : Slot V → Expr V L rs) : Expr V L rs :=
  if sh == 0 then k (.k 0#64)
  else if sh == 64 then
    match sa with
    | .k ca => k (.k ca)
    | .w x => k (.w x)
    | .d lo _ => k (.w lo)
  else
    let mask : BitVec 64 := BitVec.ofNat 64 (2 ^ sh - 1)
    match sa with
    | .k ca => k (.k (ca &&& mask))
    | _ =>
      .let_ (Op.mk (.and i64) (sa.loArg, .imm mask, ())) fun (r, ()) => k (.w r)

/-- Emit a 64-bit limb load at `p + 8 * off` (omitting `+ 0` when `off = 0`). -/
def emitLoadLimb {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) (off : Nat) (k : V i64 → Expr V L rs) : Expr V L rs :=
  if off == 0 then
    .load i64 (.var p) k
  else
    .let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 (8 * off)), ())) fun (addr, ()) =>
    .load i64 (.var addr) k

/-- Core memoized CPS lowering threading exact bottom-up intervals `(lo, hi)` so `E.rng` is
computed in `O(1)` per DAG node (never re-traversed on shared subtrees). -/
def lowerRecK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (B : Nat → Nat × Nat) (ins : List (V i64 × Nat))
    (swapPred : E → Bool) (reload : Bool) :
    (e : E) → Cache V → ((Nat × Nat) → Slot V → Cache V → Expr V L rs) → Expr V L rs
  | .var i, cache, k =>
    let r := B i
    if !reload then
      match cache.lookup (.var i) with
      | some (r', s) => k r' s cache
      | none =>
        match ins[i]? with
        | some (p, off) =>
          emitLoadLimb p off fun x => k r (.w x) ((.var i, r, .w x) :: cache)
        | none => k r (.k 0#64) cache
    else
      match ins[i]? with
      | some (p, off) =>
        emitLoadLimb p off fun x => k r (.w x) cache
      | none => k r (.k 0#64) cache
  | .const c, cache, k =>
    k (c, c) (.k (BitVec.ofNat 64 c)) cache
  | .add a b, cache, k =>
    let e := E.add a b
    match cache.lookup e with
    | some (r, s) => k r s cache
    | none =>
      if swapPred e then
        lowerRecK B ins swapPred reload b cache fun (lb, hb) sb cache1 =>
        lowerRecK B ins swapPred reload a cache1 fun (la, ha) sa cache2 =>
          let r := (la + lb, ha + hb)
          if W64 ≤ ha + hb then
            emitAddD sb sa fun s => k r s ((e, r, s) :: cache2)
          else
            emitAddW sb sa fun s => k r s ((e, r, s) :: cache2)
      else
        lowerRecK B ins swapPred reload a cache fun (la, ha) sa cache1 =>
        lowerRecK B ins swapPred reload b cache1 fun (lb, hb) sb cache2 =>
          let r := (la + lb, ha + hb)
          if W64 ≤ ha + hb then
            emitAddD sa sb fun s => k r s ((e, r, s) :: cache2)
          else
            emitAddW sa sb fun s => k r s ((e, r, s) :: cache2)
  | .sub a b, cache, k =>
    let e := E.sub a b
    match cache.lookup e with
    | some (r, s) => k r s cache
    | none =>
      lowerRecK B ins swapPred reload a cache fun (la, ha) sa cache1 =>
      lowerRecK B ins swapPred reload b cache1 fun (lb, hb) sb cache2 =>
        let r := (la - hb, ha - lb)
        emitSubW sa sb fun s => k r s ((e, r, s) :: cache2)
  | .mul a b, cache, k =>
    let e := E.mul a b
    match cache.lookup e with
    | some (r, s) => k r s cache
    | none =>
      if swapPred e then
        lowerRecK B ins swapPred reload b cache fun (lb, hb) sb cache1 =>
        lowerRecK B ins swapPred reload a cache1 fun (la, ha) sa cache2 =>
          let r := (la * lb, ha * hb)
          if W64 ≤ ha * hb then
            emitMulD sb sa fun s => k r s ((e, r, s) :: cache2)
          else
            emitMulW sb sa fun s => k r s ((e, r, s) :: cache2)
      else
        lowerRecK B ins swapPred reload a cache fun (la, ha) sa cache1 =>
        lowerRecK B ins swapPred reload b cache1 fun (lb, hb) sb cache2 =>
          let r := (la * lb, ha * hb)
          if W64 ≤ ha * hb then
            emitMulD sa sb fun s => k r s ((e, r, s) :: cache2)
          else
            emitMulW sa sb fun s => k r s ((e, r, s) :: cache2)
  | .shr a sh, cache, k =>
    let e := E.shr a sh
    match cache.lookup e with
    | some (r, s) => k r s cache
    | none =>
      lowerRecK B ins swapPred reload a cache fun (la, ha) sa cache1 =>
        let r := (la / 2 ^ sh, ha / 2 ^ sh)
        emitShr sa sh fun s => k r s ((e, r, s) :: cache1)
  | .low a sh, cache, k =>
    let e := E.low a sh
    match cache.lookup e with
    | some (r, s) => k r s cache
    | none =>
      lowerRecK B ins swapPred reload a cache fun (la, ha) sa cache1 =>
        let m := 2 ^ sh - 1
        let r := if ha ≤ m then (la, ha) else (0, m)
        emitLow sa sh fun s => k r s ((e, r, s) :: cache1)

/-- Core memoized CPS lowering with configurable commutative-operand swap predicate and
per-use load reload flag. -/
def lowerCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (B : Nat → Nat × Nat) (ins : List (V i64 × Nat))
    (swapPred : E → Bool) (reload : Bool)
    (e : E) (cache : Cache V) (k : Slot V → Cache V → Expr V L rs) : Expr V L rs :=
  lowerRecK B ins swapPred reload e cache fun _ s cache' => k s cache'

/-- Default memoized CPS lowering (`swap = false`, `reload = false`). -/
def lowerK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (B : Nat → Nat × Nat) (ins : List (V i64 × Nat))
    (e : E) (cache : Cache V) (k : Slot V → Cache V → Expr V L rs) : Expr V L rs :=
  lowerCoreK B ins (fun _ => false) false e cache k

/-- Collect deduplicated subexpressions of `e` in post-order (children before parent). -/
def E.collectSubterms (acc : List E) : E → List E
  | e@(.var _) | e@(.const _) =>
    if acc.any (E.beq · e) then acc else acc ++ [e]
  | e@(.add a b) | e@(.sub a b) | e@(.mul a b) =>
    if acc.any (E.beq · e) then acc
    else
      let acc1 := a.collectSubterms acc
      let acc2 := b.collectSubterms acc1
      if acc2.any (E.beq · e) then acc2 else acc2 ++ [e]
  | e@(.shr a _) | e@(.low a _) =>
    if acc.any (E.beq · e) then acc
    else
      let acc1 := a.collectSubterms acc
      if acc1.any (E.beq · e) then acc1 else acc1 ++ [e]

/-- Pre-lower a list of subexpressions to populate the cache in a chosen schedule order. -/
def preLowerK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (B : Nat → Nat × Nat) (ins : List (V i64 × Nat))
    (swapPred : E → Bool) (reload : Bool) :
    List E → Cache V → (Cache V → Expr V L rs) → Expr V L rs
  | [], cache, k => k cache
  | e :: rest, cache, k =>
    if e.check B then
      lowerCoreK B ins swapPred reload e cache fun _ cache1 =>
        preLowerK B ins swapPred reload rest cache1 k
    else
      preLowerK B ins swapPred reload rest cache k

/-- Lower a single expression with untrusted schedule (`order`), commutative-operand
flip set (`swap`), and per-use reload mode (`reload`). -/
def lowerSchedK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (B : Nat → Nat × Nat) (ins : List (V i64 × Nat))
    (order swap : List Nat) (reload : Bool)
    (e : E) (cache : Cache V) (k : Slot V → Cache V → Expr V L rs) : Expr V L rs :=
  let subs := e.collectSubterms []
  let pre := order.filterMap (subs[·]?)
  let swapList := swap.filterMap (subs[·]?)
  let swapPred : E → Bool := fun x => swapList.any (E.beq · x)
  preLowerK B ins swapPred reload pre cache fun cache1 =>
    lowerCoreK B ins swapPred reload e cache1 k

/-- Lower a list of output limb expressions in sequence, returning their lowered slots. -/
def lowerListK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (B : Nat → Nat × Nat) (ins : List (V i64 × Nat))
    (swapPred : E → Bool) (reload : Bool) :
    List E → Cache V → (List (Slot V) → Cache V → Expr V L rs) → Expr V L rs
  | [], cache, k => k [] cache
  | e :: rest, cache, k =>
    lowerCoreK B ins swapPred reload e cache fun s cache1 =>
      lowerListK B ins swapPred reload rest cache1 fun ss cache2 =>
        k (s :: ss) cache2

/-- Lower a list of output limb expressions with untrusted `order`, `swap`, and `reload`. -/
def lowerListSchedK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (B : Nat → Nat × Nat) (ins : List (V i64 × Nat))
    (order swap : List Nat) (reload : Bool)
    (es : List E) (cache : Cache V) (k : List (Slot V) → Cache V → Expr V L rs) : Expr V L rs :=
  let subs := es.foldl E.collectSubterms []
  let pre := order.filterMap (subs[·]?)
  let swapList := swap.filterMap (subs[·]?)
  let swapPred : E → Bool := fun x => swapList.any (E.beq · x)
  preLowerK B ins swapPred reload pre cache fun cache1 =>
    lowerListK B ins swapPred reload es cache1 k

end LeanQbe.T.Examples.FiatCrypto.Core
