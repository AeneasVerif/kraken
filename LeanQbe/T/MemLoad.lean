module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.Flat

/-!
# Lexical Memory Load/Store Optimization (`MemLoad`) and `AssumeElim`

1. **`Func.memLoad`**: two-phase PHOAS lexical load CSE, subword store-to-load forwarding, and
   per-target / single-predecessor group cache propagation:
   - Phase 1 (`analyzeMem` / `analyzeMemB` at `K`, `KL`): computes conservative per-target
     `ReachTarget` maps (`MemSummary` + must-hold constant stores `immCache : List SymImmEntry`)
     across `.store`, `.call`, `.jnz`, and `.group`, assigning each block a `BlockEntryPlan` via
     `MemSumTree.blockSeed`:
     * **Case A** (entry-only from `k`): seeded from `rk`'s per-target summary & `imm` facts.
     * **Case B** (unique in-group predecessor `p` that is Case A/C, unreachable directly from
       `k`): seeded from `plan_p.preSum.join rt_{p→i}.sum` and `rt_{p→i}.imm`.
     * **Case C** (multi-predecessor / loop join): seeded from full group summary `sb.join sk`.
   - Phase 2 (`memLoadSweep` / `memLoadSweepB` over `MVal V`): threads `baseOff` and a dominating
     cache of `(ak, ty, val, valKey, low)` entries:
     * `.let_`: updates `baseOff` and propagates narrow `LowView` provenance across `.zext`,
       `.sext`, and `.copy` bindings (`letMVals`).
     * `.load t a k`: forwards exact `(ak, t)` hits, offset-0 `LowView` narrow loads from
       extended wide stores, and byte-slice narrow `.imm` loads from wide `.imm` stores; on miss
       emits `.load` and records `(ak, t, .var v, .var next, none)`.
     * `.store v a k`: filters cache keeping entries sharing `(base, idx, scale)` with provably
       disjoint `BitVec 64` offset spans, and when `t.bytes ≤ 2 ^ 64` inserts
       `(ak, t, v.mout, v.mkey, v.mlow)` for `k`.
     * `.call`: flushes cache (`[]`).
     * `.jnz`: both arms inherit the current cache.
     * `.group bodies k`: applies each block's `MemSumTree.blockSeed` plan via `applySeed`.
2. **`Func.assumeElim` / `TFlat.assumeElim`**: rewrites `.jnz c t .hlt → t` and
   `.jnz c .hlt e → e` bottom-up across `Expr`, `Blocks`, `TFlat`, and `TBlocks`, collapsing
   prefixed non-call unreachable subtrees (`.let_`, `.load`, `.store`, `.group`, `.jnz`) to
   `.hlt` while keeping `.call` intact since callees may exit via `X`.

Correctness (`LeanQbe/T/MemLoadLemmas.lean`): `Func.memLoad_wf`, `Func.memLoad_spec`,
`Func.deadLoadElim_wf`, `Func.deadLoadElim_spec`, `TFlat.wfCheck_assumeElim`,
`TFlat.assumeElim_wp`, `Func.assumeElim_wf`, `Func.assumeElim_spec`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T

/-! ## `MVal`, symbolic `(base, idx, scale, off)` map, and memory cache -/

/-- Narrow low-bit provenance preserved across `zext`/`sext`/`copy` for offset-0 subword
store-to-load forwarding. -/
inductive LowView (V : Ty → Type) : Ty → Type
  | bits (lw mw : Nat) (out : Arg V (.bits lw)) (key : FKey (.bits lw)) : LowView V (.bits mw)

/-- Retype a `LowView` onto a wider bitvector width `.bits mw`. -/
def LowView.castTy {V : Ty → Type} {t : Ty} (lv : LowView V t) (mw : Nat) :
    Option (LowView V (.bits mw)) :=
  LowView.casesOn (motive := fun _ _ => Option (LowView V (.bits mw))) lv
    fun lw _ lout lkey => some (.bits lw mw lout lkey)

/-- Input value representation in `memLoad`: replacement operand paired with symbolic `FKey`
and optional narrow low-bit provenance. -/
structure MVal (V : Ty → Type) (t : Ty) : Type where
  out : Arg V t
  key : FKey t
  low : Option (LowView V t) := none

/-- Wrap a bound output variable `v` with fresh lexical key `next`. -/
def MVal.fresh {V : Ty → Type} {t : Ty} (v : V t) (next : Nat) : MVal V t :=
  ⟨.var v, .var next, none⟩

/-- Output operand of an `Arg (MVal V) t`. -/
def Arg.mout {V : Ty → Type} {t : Ty} (a : Arg (MVal V) t) : Arg V t :=
  Arg.casesOn a (fun m => m.out) .imm

/-- Symbolic key of an `Arg (MVal V) t`. -/
def Arg.mkey {V : Ty → Type} {t : Ty} (a : Arg (MVal V) t) : FKey t :=
  Arg.casesOn a (fun m => m.key) .imm

/-- Narrow low-bit provenance of an `Arg (MVal V) t`. -/
def Arg.mlow {V : Ty → Type} {t : Ty} (a : Arg (MVal V) t) : Option (LowView V t) :=
  Arg.casesOn a (fun m => m.low) (fun _ => none)

/-- Compute narrow low-bit provenance for a widening `zext`/`sext` when byte-aligned. -/
def extLowView {V : Ty → Type} (m n : Nat) (x : Arg (MVal V) (.bits m)) :
    Option (LowView V (.bits n)) :=
  if m ≤ n && 0 < n && n == 8 * (Ty.bits n).bytes then
    Option.casesOn x.mlow
      (if 0 < m && m == 8 * (Ty.bits m).bytes then some (.bits m n x.mout x.mkey) else none)
      fun lv => lv.castTy n
  else none

/-- Compute optional narrow low-bit provenance for a single-result `.let_` operation. -/
def lowOfOp {V : Ty → Type} {t : Ty} {sig : List Ty}
    (code : OpCode sig [t]) (args : Tup (Arg (MVal V)) sig) : Option (LowView V t) :=
  let R (s r : List Ty) := Tup (Arg (MVal V)) s → r = [t] → Option (LowView V t)
  let na {s r : List Ty} : R s r := fun _ _ => none
  let t1 : ∀ u, R [u] [u] := fun _ => na
  let t2 : ∀ u, R [u, u] [u] := fun _ => na
  let b1 : ∀ n, R [.bits n] [.bits n] := fun _ => na
  let b2 : ∀ n, R [.bits n, .bits n] [.bits n] := fun _ => na
  let onCopy (u : Ty) (a : Tup (Arg (MVal V)) [u]) (h : [u] = [t]) : Option (LowView V t) :=
    (List.cons.inj h).1 ▸ a.1.mlow
  let onExt (m n : Nat) (a : Tup (Arg (MVal V)) [.bits m]) (h : [.bits n] = [t]) :
      Option (LowView V t) :=
    (List.cons.inj h).1 ▸ extLowView m n a.1
  OpCode.casesOn (motive := fun s r _ => R s r) code
    onCopy t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ => na) t2 t2 t2 t2 t2
    (fun _ => na) (fun _ => na) t1 b1 b1 b1 b1 b1
    (fun _ _ _ _ => na) (fun _ => na) (fun _ _ _ => na)
    onExt onExt (fun _ _ => na) (fun _ => na) (fun _ => na) (fun _ => na) (fun _ => na)
    (fun _ => na) b2 b2 b2 b2 b2 b2 b2 b2
    (fun _ _ => na) (fun _ _ => na) (fun _ _ _ => na)
    (fun _ _ => na) t2 (fun _ _ => na) (fun _ _ => na) na na na
    (fun _ _ => na) (fun _ => na) (fun _ _ => na) (fun _ _ _ => na) (fun _ _ _ => na)
    (fun _ _ => na) (fun _ _ => na)
    t2 t2 t2 t2 (fun _ => na) t1 t1 t1 (fun _ _ _ _ => na)
    (fun _ _ => na) (fun _ _ => na) (fun _ _ => na) (fun _ _ => na) (fun _ _ => na)
    (fun _ _ => na) (fun _ => na) t1 args rfl

/-- Wrap bound output variables `xs : Tup V ts` into fresh `MVal V`s starting at `next`. -/
abbrev freshMVals {V : Ty → Type} : (ts : List Ty) → Tup V ts → Nat → Tup (MVal V) ts :=
  tupFreshWith fun x next => MVal.fresh x next

/-- Build `MVal V` binders for `.let_` results, propagating `lowOfOp` for single-result ops. -/
def letMVals {V : Ty → Type} {sig : List Ty} (ts : List Ty) : Tup V ts → Nat →
    OpCode sig ts → Tup (Arg (MVal V)) sig → Tup (MVal V) ts :=
  List.casesOn (motive := fun ts =>
      Tup V ts → Nat → OpCode sig ts → Tup (Arg (MVal V)) sig → Tup (MVal V) ts) ts
    (fun _ _ _ _ => ())
    fun t₁ rest =>
      List.casesOn (motive := fun rest =>
          Tup V (t₁ :: rest) → Nat → OpCode sig (t₁ :: rest) → Tup (Arg (MVal V)) sig →
          Tup (MVal V) (t₁ :: rest)) rest
        (fun xs next code args => (⟨.var xs.1, .var next, lowOfOp code args⟩, ()))
        (fun t₂ rest' xs next _ _ => freshMVals (t₁ :: t₂ :: rest') xs next)

/-- Map `Arg.mout` across an operand tuple. -/
abbrev tupMOut {V : Ty → Type} : {ts : List Ty} → Tup (Arg (MVal V)) ts → Tup (Arg V) ts :=
  tupMapArg fun _ => Arg.mout

/-- Extract symbolic keys across an operand tuple. -/
def tupMKey {V : Ty → Type} {ts : List Ty} : Tup (Arg (MVal V)) ts → Tup FKey ts :=
  List.casesOn (motive := fun ts => Tup (Arg (MVal V)) ts → Tup FKey ts) ts
    (fun _ => ())
    (fun _ _ p => (p.1.mkey, tupMKey p.2))
termination_by structural ts

/-- Fast kernel-reducible boolean equality on `FKey i64`. -/
def fkey64Beq (a b : FKey i64) : Bool :=
  Arg.casesOn a
    (fun i => Arg.casesOn b (fun j => i == j) (fun _ => false))
    (fun x => Arg.casesOn b (fun _ => false) (fun y => x == y))

/-- Fast kernel-reducible boolean equality on `FKey (.bits 32)`. -/
def fkey32Beq (a b : FKey (.bits 32)) : Bool :=
  Arg.casesOn a
    (fun i => Arg.casesOn b (fun j => i == j) (fun _ => false))
    (fun x => Arg.casesOn b (fun _ => false) (fun y => x == y))

set_option genInjectivity true in
/-- Symbolic index expression tracked for `(base, idx, scale, off)` addressing. -/
inductive IdxKey : Type
  | none : IdxKey
  | k64 (k : FKey i64) : IdxKey
  | zext32 (k : FKey (.bits 32)) : IdxKey
  | sext32 (k : FKey (.bits 32)) : IdxKey

/-- Fast kernel-reducible boolean equality on `IdxKey`. -/
def idxKeyBeq (a b : IdxKey) : Bool :=
  let f1 {α : Type} : α → Bool := fun _ => false
  IdxKey.casesOn a
    (IdxKey.casesOn b true f1 f1 f1)
    (fun x => IdxKey.casesOn b false (fun y => fkey64Beq x y) f1 f1)
    (fun x => IdxKey.casesOn b false f1 (fun y => fkey32Beq x y) f1)
    (fun x => IdxKey.casesOn b false f1 f1 (fun y => fkey32Beq x y))

set_option genInjectivity true in
/-- Symbolic indexed address key representing `base + idx * scale + off`. -/
structure MemAddrKey : Type where
  base : FKey i64
  idx : IdxKey
  scale : BitVec 64
  off : BitVec 64

/-- Constant `MemAddrKey` representing `0 + 0 * 0 + c`. -/
def MemAddrKey.const (c : BitVec 64) : MemAddrKey :=
  ⟨.imm 0#64, .none, 0#64, c⟩

/-- Variable `MemAddrKey` representing `v + 0 * 0 + 0`. -/
def MemAddrKey.var (i : Nat) : MemAddrKey :=
  ⟨.var i, .none, 0#64, 0#64⟩

/-- True iff two `MemAddrKey`s share identical `(base, idx, scale)`. -/
def MemAddrKey.sameBase (a b : MemAddrKey) : Bool :=
  fkey64Beq a.base b.base && idxKeyBeq a.idx b.idx && a.scale == b.scale

/-- True iff two `MemAddrKey`s share identical `(base, idx, scale, off)`. -/
def MemAddrKey.beq (a b : MemAddrKey) : Bool :=
  a.sameBase b && a.off == b.off

/-- Per-variable symbolic address entry pairing `MemAddrKey` with `zext32`/`sext32` index. -/
structure BaseOffEntry : Type where
  ak : MemAddrKey
  idxSelf : IdxKey

/-- Symbolic address map keyed by de Bruijn variable level (`O(log N)` binary trie). -/
abbrev BaseOffMap := Trie BaseOffEntry

/-- Resolve an `i64` symbolic key against `baseOff` to its `BaseOffEntry`. -/
def resolveEntry (baseOff : BaseOffMap) (k : FKey i64) : BaseOffEntry :=
  Arg.casesOn k
    (fun i => baseOff.getD i ⟨.var i, .k64 (.var i)⟩)
    (fun c => ⟨.const c, if c == 0#64 then .none else .k64 (.imm c)⟩)

/-- Resolve an `i64` symbolic key against `baseOff` to its `MemAddrKey`. -/
def resolveKey (baseOff : BaseOffMap) (k : FKey i64) : MemAddrKey :=
  (resolveEntry baseOff k).ak

/-- Resolve an `i64` symbolic key against `baseOff` to its `IdxKey`. -/
def resolveIdx (baseOff : BaseOffMap) (k : FKey i64) : IdxKey :=
  (resolveEntry baseOff k).idxSelf

/-- Combine two `i64` keys under addition into a canonical `MemAddrKey` when expressible. -/
def addAddr (baseOff : BaseOffMap) (x y : FKey i64) : Option MemAddrKey :=
  let a₁ := resolveKey baseOff x
  let a₂ := resolveKey baseOff y
  if fkey64Beq a₁.base (.imm 0#64) && a₁.scale == 0#64 then
    some { a₂ with off := a₂.off + a₁.off }
  else if fkey64Beq a₂.base (.imm 0#64) && a₂.scale == 0#64 then
    some { a₁ with off := a₁.off + a₂.off }
  else if a₁.scale == 0#64 && fkey64Beq a₂.base (.imm 0#64) then
    some ⟨a₁.base, a₂.idx, a₂.scale, a₁.off + a₂.off⟩
  else if a₂.scale == 0#64 && fkey64Beq a₁.base (.imm 0#64) then
    some ⟨a₂.base, a₁.idx, a₁.scale, a₁.off + a₂.off⟩
  else if a₁.scale == 0#64 && a₂.scale == 0#64 then
    Arg.casesOn a₁.base
      (fun v₁ => Arg.casesOn a₂.base
        (fun v₂ =>
          if v₁ < v₂ then some ⟨.var v₁, resolveIdx baseOff (.var v₂), 1#64, a₁.off + a₂.off⟩
          else if v₂ < v₁ then some ⟨.var v₂, resolveIdx baseOff (.var v₁), 1#64, a₁.off + a₂.off⟩
          else some ⟨.imm 0#64, resolveIdx baseOff (.var v₁), 2#64, a₁.off + a₂.off⟩)
        (fun _ => none))
      (fun _ => none)
  else none

/-- Combine two `i64` keys under subtraction into an `MemAddrKey` when RHS is constant. -/
def subAddr (baseOff : BaseOffMap) (x y : FKey i64) : Option MemAddrKey :=
  let a₁ := resolveKey baseOff x
  let a₂ := resolveKey baseOff y
  if fkey64Beq a₂.base (.imm 0#64) && a₂.scale == 0#64 then
    some { a₁ with off := a₁.off - a₂.off }
  else none

/-- Scale an `i64` key by constant `d` into an `MemAddrKey` when expressible. -/
def scaleAddr (baseOff : BaseOffMap) (arg : FKey i64) (d : BitVec 64) : Option MemAddrKey :=
  if d == 0#64 then some (.const 0#64)
  else
    let a := resolveKey baseOff arg
    if d == 1#64 then some a
    else if fkey64Beq a.base (.imm 0#64) && a.scale == 0#64 then
      some (.const (a.off * d))
    else if fkey64Beq a.base (.imm 0#64) then
      some ⟨.imm 0#64, a.idx, a.scale * d, a.off * d⟩
    else if a.scale == 0#64 then
      some ⟨.imm 0#64, resolveIdx baseOff a.base, d, a.off * d⟩
    else none

/-- Insert `ak` with fresh self-index `.k64 (.var next)` into `baseOff` when `some`. -/
def insertAddrOpt (next : Nat) (baseOff : BaseOffMap) (ak? : Option MemAddrKey) : BaseOffMap :=
  Option.casesOn ak? baseOff fun ak => baseOff.insert next ⟨ak, .k64 (.var next)⟩

/-- Update `baseOff` for `sig = [i64, i64]`, `ts = [i64]` using `DecidableEq` dispatch. -/
def stepBaseOff2 (next : Nat) (baseOff : BaseOffMap)
    (code : OpCode [i64, i64] [i64]) (x y : FKey i64) : BaseOffMap :=
  if code = .add i64 then insertAddrOpt next baseOff (addAddr baseOff x y)
  else if code = .sub i64 then insertAddrOpt next baseOff (subAddr baseOff x y)
  else if code = .mul i64 then
    let ak? := Arg.casesOn y
      (fun _ => Arg.casesOn x (fun _ => none) (fun d => scaleAddr baseOff y d))
      (fun d => scaleAddr baseOff x d)
    insertAddrOpt next baseOff ak?
  else if code = .shl i64 then
    Arg.casesOn y (fun _ => baseOff) fun k =>
      insertAddrOpt next baseOff (scaleAddr baseOff x (BitVec.twoPow 64 (k.toNat % 64)))
  else baseOff

/-- Update `baseOff` across one `let_` binding using symbolic operand keys `kargs`. -/
def stepBaseOff (next : Nat) (baseOff : BaseOffMap)
    {sig ts : List Ty} (code : OpCode sig ts) (kargs : Tup FKey sig) : BaseOffMap :=
  if hs : sig = [i64, i64] then
    if ht : ts = [i64] then
      let p := hs ▸ kargs
      stepBaseOff2 next baseOff (hs ▸ ht ▸ code) p.1 p.2.1
    else baseOff
  else if hs : sig = [i64] then
    if ht : ts = [i64] then
      if (hs ▸ ht ▸ code) = .copy i64 then
        baseOff.insert next (resolveEntry baseOff (hs ▸ kargs).1)
      else baseOff
    else baseOff
  else if hs : sig = [.bits 32] then
    if ht : ts = [i64] then
      let code' : OpCode [.bits 32] [i64] := hs ▸ ht ▸ code
      let (x, ()) := hs ▸ kargs
      if code' = .zext 32 64 then baseOff.insert next ⟨.var next, .zext32 x⟩
      else if code' = .sext 32 64 then baseOff.insert next ⟨.var next, .sext32 x⟩
      else baseOff
    else baseOff
  else baseOff

/-- A dominating memory cache entry `(ak, ty, val, valKey, low)`. -/
structure CacheEntry (V : Ty → Type) : Type where
  ak : MemAddrKey
  ty : Ty
  val : Arg V ty
  valKey : FKey ty
  low : Option (LowView V ty) := none

/-- `BitVec 64` offset-interval disjointness predicate (cancelling shared `base + idx * scale`
even across `2 ^ 64` wraparound). -/
def spanDisjoint (off₁ : BitVec 64) (bytes₁ : Nat) (off₂ : BitVec 64) (bytes₂ : Nat) : Bool :=
  (off₁.toNat + bytes₁ ≤ off₂.toNat && off₂.toNat + bytes₂ ≤ 2 ^ 64) ||
  (off₂.toNat + bytes₂ ≤ off₁.toNat && off₁.toNat + bytes₁ ≤ 2 ^ 64)

/-- True iff `e` shares `(base, idx, scale)` with `akW` and occupies a provably disjoint offset
span from `(akW, bytesW)`. -/
def entryDisjointWrite (akW : MemAddrKey) (bytesW : Nat)
    {V : Ty → Type} (e : CacheEntry V) : Bool :=
  e.ak.sameBase akW && spanDisjoint akW.off bytesW e.ak.off e.ty.bytes

/-- Filter `cache` keeping only entries provably disjoint from `(ak, bytes)`. -/
def filterCacheWrite {V : Ty → Type} (ak : MemAddrKey) (bytes : Nat)
    (cache : List (CacheEntry V)) : List (CacheEntry V) :=
  cache.filter (entryDisjointWrite ak bytes)

/-- Forward a narrow `.bits nw` load from a wide `.bits mw` immediate cache entry `e`
when `[ak.off, ak.off + (Ty.bits nw).bytes) ⊆ [e.ak.off, e.ak.off + e.ty.bytes)`. -/
def matchImmSubword {V : Ty → Type} (ak : MemAddrKey) (t : Ty) (e : CacheEntry V) :
    Option (MVal V t) :=
  Ty.casesOn (motive := fun ty => Arg V ty → Option (MVal V t)) e.ty
    (fun _ => none)
    (fun mw val => Arg.casesOn val (fun _ => none) fun c =>
      Ty.casesOn (motive := fun t => Option (MVal V t)) t
        none
        (fun nw =>
          if 0 < mw && mw == 8 * (Ty.bits mw).bytes && 0 < nw && nw == 8 * (Ty.bits nw).bytes &&
             e.ak.sameBase ak && e.ak.off.toNat ≤ ak.off.toNat &&
             ak.off.toNat + (Ty.bits nw).bytes ≤ e.ak.off.toNat + (Ty.bits mw).bytes &&
             e.ak.off.toNat + (Ty.bits mw).bytes ≤ 2 ^ 64 then
            let sh := 8 * (ak.off.toNat - e.ak.off.toNat)
            let c' : BitVec nw := (c >>> sh).setWidth nw
            some ⟨.imm c', .imm c', none⟩
          else none)
        (fun _ => none) (fun _ _ => none))
    (fun _ _ => none) (fun _ _ _ => none) e.val

/-- Match offset-0 `LowView` provenance against requested bitvector load type `t`. -/
def matchLowView {V : Ty → Type} {ty : Ty} (lv? : Option (LowView V ty)) (t : Ty) :
    Option (MVal V t) :=
  Option.casesOn lv? none fun lv =>
    LowView.casesOn (motive := fun _ _ => Option (MVal V t)) lv fun lw _ lout lkey =>
      Ty.casesOn (motive := fun t => Option (MVal V t)) t
        none
        (fun nw => if hlw : lw = nw then some ⟨hlw ▸ lout, hlw ▸ lkey, none⟩ else none)
        (fun _ => none) (fun _ _ => none)

/-- Attempt exact, offset-0 `LowView`, or immediate byte-slice forwarding from one entry `e`. -/
def matchCacheEntry {V : Ty → Type} (ak : MemAddrKey) (t : Ty) (e : CacheEntry V) :
    Option (MVal V t) :=
  if e.ak.beq ak then
    match tyDecEq e.ty t with
    | isTrue h => some ⟨h ▸ e.val, h ▸ e.valKey, h ▸ e.low⟩
    | isFalse _ => Option.casesOn (matchLowView e.low t) (matchImmSubword ak t e) some
  else matchImmSubword ak t e

/-- Look up a dominating cache entry matching `(ak, t)` (exact or subword). -/
def lookupCache {V : Ty → Type} (ak : MemAddrKey) (t : Ty)
    (cache : List (CacheEntry V)) : Option (MVal V t) :=
  List.casesOn cache none fun e rest =>
    Option.casesOn (matchCacheEntry ak t e) (lookupCache ak t rest) some
termination_by structural cache

/-! ## Phase 1: conservative may-store / may-call group summaries at `(K, KL)` -/

/-- A tracked byte span written by a `.store` instruction. -/
structure WriteSpan : Type where
  ak : MemAddrKey
  bytes : Nat

/-- Conservative may-store / may-call summary of a subexpression or block list. -/
inductive MemSummary : Type
  | exact (writes : List WriteSpan)
  | unknown

/-- Empty (read-only, call-free) summary. -/
def MemSummary.empty : MemSummary := .exact []

/-- Record a `.store` write span into a `MemSummary`. -/
def MemSummary.addWrite (w : WriteSpan) (s : MemSummary) : MemSummary :=
  MemSummary.casesOn s (fun ws => .exact (w :: ws)) .unknown

/-- Join two `MemSummary` values conservatively. -/
def MemSummary.join (s₁ s₂ : MemSummary) : MemSummary :=
  MemSummary.casesOn s₁
    (fun ws₁ => MemSummary.casesOn s₂ (fun ws₂ => .exact (ws₁ ++ ws₂)) .unknown)
    .unknown

/-- True iff entry `e` is provably disjoint from every write in `s` (and `s` has no `.call`). -/
def summaryDisjointEntry (s : MemSummary) {V : Ty → Type} (e : CacheEntry V) : Bool :=
  MemSummary.casesOn s (fun ws => ws.all fun w => entryDisjointWrite w.ak w.bytes e) false

/-- Filter `cache` keeping only entries preserved across summary `s`. -/
def filterCacheSummary {V : Ty → Type} (s : MemSummary) (cache : List (CacheEntry V)) :
    List (CacheEntry V) :=
  cache.filter (summaryDisjointEntry s)

/-- Kernel-reducible check that all variable levels in `IdxKey` are `< next`. -/
def IdxKey.fltBool (next : Nat) (ik : IdxKey) : Bool :=
  let chk {t : Ty} (k : FKey t) : Bool := Arg.casesOn k (fun i => i < next) (fun _ => true)
  IdxKey.casesOn ik true chk chk chk

/-- Kernel-reducible check that all variable levels in `MemAddrKey` are `< next`. -/
def MemAddrKey.fltBool (next : Nat) (ak : MemAddrKey) : Bool :=
  (Arg.casesOn ak.base (fun i => i < next) (fun _ => true)) && ak.idx.fltBool next

/-- Map `f` over all stored values in a `Trie`. -/
def trieMap {α β : Type} (f : α → β) (t : Trie α) : Trie β :=
  Trie.casesOn t .empty fun v e o => .node (v.map f) (trieMap f e) (trieMap f o)
termination_by structural t

/-- Structural union of two `Trie`s combining colliding keys with `f` (`rfl`-safe). -/
def trieMergeWith {α : Type} (f : α → α → α) (t₁ t₂ : Trie α) : Trie α :=
  Trie.casesOn t₁ t₂ fun v₁ e₁ o₁ =>
    Trie.casesOn t₂ (.node v₁ e₁ o₁) fun v₂ e₂ o₂ =>
      let v := Option.casesOn v₁ v₂ fun a => Option.casesOn v₂ (some a) fun b => some (f a b)
      .node v (trieMergeWith f e₁ e₂) (trieMergeWith f o₁ o₂)
termination_by structural t₁

/-- Erase consecutive keys `[nl, nl + count)` from a `Trie`. -/
def trieEraseRange {α : Type} (nl : Nat) : Nat → Trie α → Trie α
  | 0, t => t
  | k + 1, t => trieEraseRange (nl + 1) k (t.erase nl)

/-- Symbolic immediate store fact independent of PHOAS binders. -/
structure SymImmEntry : Type where
  ak : MemAddrKey
  ty : Ty
  val : Val ty

/-- Update dominating constant-store facts across `.store v a`. -/
def stepImmStore (ak : MemAddrKey) {t : Ty} (v : Arg K t)
    (immCache : List SymImmEntry) : List SymImmEntry :=
  let kept := immCache.filter fun e =>
    e.ak.sameBase ak && spanDisjoint ak.off t.bytes e.ak.off e.ty.bytes
  Arg.casesOn v (fun _ => kept) fun c => if t.bytes ≤ 2 ^ 64 then ⟨ak, t, c⟩ :: kept else kept

/-- Prepend symbolic immediate store facts to a `CacheEntry` list. -/
def seedImmCache {V : Ty → Type} (extra : List SymImmEntry)
    (cache : List (CacheEntry V)) : List (CacheEntry V) :=
  (extra.map fun e => ⟨e.ak, e.ty, .imm e.val, .imm e.val, none⟩) ++ cache

/-- Per-target path summary paired with optional must-hold immediate stores. -/
structure ReachTarget : Type where
  sum : MemSummary
  imm : Option (List SymImmEntry)

/-- Conservative join of two reaching paths to the same label. -/
def ReachTarget.join (a b : ReachTarget) : ReachTarget :=
  ⟨a.sum.join b.sum, none⟩

/-- Per-block entry cache seed plan computed for a `.group`. -/
structure BlockEntryPlan : Type where
  preSum : MemSummary
  extra : List SymImmEntry

/-- Scan `rbs` (indexed from `idx`) for a unique block `p ≠ targetIdx`
jumping to `nl + targetIdx`. -/
def uniqueOtherPredAux (nl targetIdx p : Nat) (rbs : List (Trie ReachTarget))
    (acc : Option (Nat × ReachTarget)) : Option (Nat × ReachTarget) :=
  List.casesOn rbs acc fun rb rest =>
    Option.casesOn (rb.find? (nl + targetIdx))
      (uniqueOtherPredAux nl targetIdx (p + 1) rest acc)
      fun rt =>
        if p == targetIdx then none
        else Option.casesOn acc
          (uniqueOtherPredAux nl targetIdx (p + 1) rest (some (p, rt)))
          (fun _ => none)
termination_by structural rbs

/-- Entry plan for block `i` (Case A: entry-only from `k`; Case B: single Case A/C in-group pred;
Case C: conservative `sb.join sk`). -/
def planForBlock (next nl : Nat) (rk rbAll : Trie ReachTarget) (sb sk : MemSummary)
    (blockRBs : List (Trie ReachTarget)) (i : Nat) : BlockEntryPlan :=
  let entryPlan (idx : Nat) : BlockEntryPlan :=
    match rk.find? (nl + idx) with
    | none => ⟨sb.join sk, []⟩
    | some rt => ⟨rt.sum, (rt.imm.getD []).filter (·.ak.fltBool next)⟩
  match rbAll.find? (nl + i) with
  | none => entryPlan i
  | some _ =>
    match rk.find? (nl + i), uniqueOtherPredAux nl i 0 blockRBs none with
    | none, some (p, rt_pi) =>
      if (rk.find? (nl + p)).isSome || (uniqueOtherPredAux nl p 0 blockRBs none).isNone then
        let planP :=
          match rbAll.find? (nl + p) with
          | none => entryPlan p
          | some _ => ⟨sb.join sk, []⟩
        ⟨planP.preSum.join rt_pi.sum, (rt_pi.imm.getD []).filter (·.ak.fltBool next)⟩
      else ⟨sb.join sk, []⟩
    | _, _ => ⟨sb.join sk, []⟩

mutual
/-- Structural summary tree mirroring `Expr` to guide `memLoadSweep` across `.group`s. -/
inductive MemSumTree : Type
  | leaf : MemSumTree
  | node1 (k : MemSumTree) : MemSumTree
  | node2 (t e : MemSumTree) : MemSumTree
  | groupNode (bs : MemSumBlocks) (k : MemSumTree) : MemSumTree
  | blockSeed (preSum : MemSummary) (extra : List SymImmEntry) (body : MemSumTree) : MemSumTree

/-- Structural summary tree mirroring `Blocks`. -/
inductive MemSumBlocks : Type
  | nil : MemSumBlocks
  | cons (hd : MemSumTree) (tl : MemSumBlocks) : MemSumBlocks
end

/-- Wrap every block summary tree in `bs` with its computed `BlockEntryPlan`. -/
def wrapGroupBlocks (next nl : Nat) (rk rbAll : Trie ReachTarget) (sb sk : MemSummary)
    (blockRBs : List (Trie ReachTarget)) (i : Nat) (bs : MemSumBlocks) : MemSumBlocks :=
  MemSumBlocks.casesOn bs .nil fun hd tl =>
    let plan := planForBlock next nl rk rbAll sb sk blockRBs i
    .cons (.blockSeed plan.preSum plan.extra hd)
      (wrapGroupBlocks next nl rk rbAll sb sk blockRBs (i + 1) tl)
termination_by structural bs

/-- Compute combined group reach map (joining `sb.join sk` for outer labels reachable from `bodies`,
keeping `rk` for all other outer labels, and erasing inner labels `[nl, nl + sig.length)`). -/
def combineGroupReach (nl sigLen : Nat) (sb sk : MemSummary)
    (rbAll rk : Trie ReachTarget) : Trie ReachTarget :=
  trieEraseRange nl sigLen
    (trieMergeWith (fun rb _ => rb) (trieMap (fun _ => ⟨sb.join sk, none⟩) rbAll) rk)

mutual
/-- Compute conservative may-store/may-call summary, reach map, and tree over `Expr K KL`. -/
def analyzeMem {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap)
    (immCache : List SymImmEntry) (e : Expr K KL rs) :
    MemSummary × Trie ReachTarget × MemSumTree :=
  let mk1 (r : MemSummary × Trie ReachTarget × MemSumTree) := (r.1, r.2.1, MemSumTree.node1 r.2.2)
  let mkCall (r : MemSummary × Trie ReachTarget × MemSumTree) :=
    (MemSummary.unknown, trieMap (fun rt => { rt with sum := .unknown }) r.2.1,
      MemSumTree.node1 r.2.2)
  Expr.casesOn (motive_1 := fun _ => MemSummary × Trie ReachTarget × MemSumTree) e
    (fun {ts} op k =>
      let baseOff' := stepBaseOff next baseOff op.code op.args
      mk1 (analyzeMem (next + ts.length) nl baseOff' immCache (k (Tup.levels ts next))))
    (fun _ k => mk1 (analyzeMem (next + 1) nl baseOff immCache (k next)))
    (fun _ k => mk1 (analyzeMem (next + 1) nl baseOff immCache (k next)))
    (fun _ _ k => mk1 (analyzeMem (next + 1) nl baseOff immCache (k next)))
    (fun {t} v a k =>
      let ak := resolveKey baseOff a
      let immCache' := stepImmStore ak v immCache
      let r := analyzeMem next nl baseOff immCache' k
      let w : WriteSpan := ⟨ak, t.bytes⟩
      (MemSummary.addWrite w r.1,
        trieMap (fun rt => { rt with sum := rt.sum.addWrite w }) r.2.1, .node1 r.2.2))
    (fun _ _ bs _ k _ =>
      mkCall (analyzeMem (next + bs.length) nl baseOff [] (k (Tup.levels bs next))))
    (fun _ _ bs _ _ k =>
      mkCall (analyzeMem (next + bs.length) nl baseOff [] (k (Tup.levels bs next))))
    (fun _ _ bs _ k =>
      mkCall (analyzeMem (next + bs.length) nl baseOff [] (k (Tup.levels bs next))))
    (fun _ _ {ts} body k =>
      let rb := analyzeMem (next + 1) 1 baseOff [] (body next 0)
      let rk := analyzeMem (next + ts.length) nl baseOff [] (k (Tup.levels ts next))
      (.unknown, trieMap (fun rt => { rt with sum := .unknown }) rk.2.1, .node2 rb.2.2 rk.2.2))
    (fun _ t e =>
      let rt := analyzeMem next nl baseOff immCache t
      let re := analyzeMem next nl baseOff immCache e
      (rt.1.join re.1, trieMergeWith ReachTarget.join rt.2.1 re.2.1, .node2 rt.2.2 re.2.2))
    (fun j _ => (.empty, (Trie.empty).insert j ⟨.empty, some immCache⟩, .leaf))
    (fun _ => (.empty, .empty, .leaf))
    (fun _ _ _ => (.empty, .empty, .leaf))
    (.empty, .empty, .leaf)
    (fun {sig} bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      let rb := analyzeMemB next nl' baseOff (bodies ls)
      let rk := analyzeMem next nl' baseOff immCache (k ls)
      let rbAll := rb.2.1.foldl (trieMergeWith ReachTarget.join) .empty
      let bsWrapped := wrapGroupBlocks next nl rk.2.1 rbAll rb.1 rk.1 rb.2.1 0 rb.2.2
      (rb.1.join rk.1, combineGroupReach nl sig.length rb.1 rk.1 rbAll rk.2.1,
        .groupNode bsWrapped rk.2.2))
termination_by structural e

/-- Block-list companion of `analyzeMem`. -/
def analyzeMemB {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap) {sig : List (List Ty)}
    (bs : Blocks K KL rs sig) : MemSummary × List (Trie ReachTarget) × MemSumBlocks :=
  Blocks.casesOn (motive_2 := fun _ _ => MemSummary × List (Trie ReachTarget) × MemSumBlocks) bs
    (.empty, [], .nil)
    fun {ts} {_} hd tl =>
      let rh := analyzeMem (next + ts.length) nl baseOff [] (hd (Tup.levels ts next))
      let rt := analyzeMemB next nl baseOff tl
      (rh.1.join rt.1, rh.2.1 :: rt.2.1, .cons rh.2.2 rt.2.2)
termination_by structural bs
end

/-! ## Phase 2: `memLoadSweep` and `Func.memLoad` -/

/-- Apply a block-entry cache seed plan if present at the root of `mst`. -/
def applySeed {V : Ty → Type} (cache : List (CacheEntry V)) (mst : MemSumTree) :
    List (CacheEntry V) × MemSumTree :=
  MemSumTree.casesOn mst (cache, .leaf) (fun k => (cache, .node1 k))
    (fun t e => (cache, .node2 t e)) (fun bs k => (cache, .groupNode bs k))
    fun preSum extra body => (seedImmCache extra (filterCacheSummary preSum cache), body)

/-- Strip an outer `.blockSeed` wrapper without touching the cache (for `.call` flush). -/
def mstBody (mst : MemSumTree) : MemSumTree :=
  MemSumTree.casesOn mst .leaf .node1 .node2 .groupNode fun _ _ body => body

/-- Unwrap `.node1` subtree. -/
def mstNode1 (mst : MemSumTree) : MemSumTree :=
  MemSumTree.casesOn mst .leaf id (fun _ _ => .leaf) (fun _ _ => .leaf) (fun _ _ _ => .leaf)

/-- Unwrap left branch of `.node2`. -/
def mstNode2L (mst : MemSumTree) : MemSumTree :=
  MemSumTree.casesOn mst .leaf (fun _ => .leaf) (fun ktt _ => ktt) (fun _ _ => .leaf)
    (fun _ _ _ => .leaf)

/-- Unwrap right branch of `.node2`. -/
def mstNode2R (mst : MemSumTree) : MemSumTree :=
  MemSumTree.casesOn mst .leaf (fun _ => .leaf) (fun _ kte => kte) (fun _ _ => .leaf)
    (fun _ _ _ => .leaf)

/-- Unwrap `.groupNode` block trees. -/
def mstGroupB (mst : MemSumTree) : MemSumBlocks :=
  MemSumTree.casesOn mst .nil (fun _ => .nil) (fun _ _ => .nil) (fun bs _ => bs)
    (fun _ _ _ => .nil)

/-- Unwrap `.groupNode` continuation tree. -/
def mstGroupK (mst : MemSumTree) : MemSumTree :=
  MemSumTree.casesOn mst .leaf (fun _ => .leaf) (fun _ _ => .leaf) (fun _ k => k)
    (fun _ _ _ => .leaf)

mutual
/-- Lexical load-CSE and store-to-load forwarding sweep guided by `MemSumTree`. -/
def memLoadSweep {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (baseOff : BaseOffMap) (cache : List (CacheEntry V))
    (mst : MemSumTree) (e : Expr (MVal V) L rs) : Expr V L rs :=
  Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
    (fun {ts} op k =>
      .let_ ⟨op.code, tupMOut op.args⟩ fun xs =>
        let sc := applySeed cache mst
        let baseOff' := stepBaseOff next baseOff op.code (tupMKey op.args)
        memLoadSweep (next + ts.length) baseOff' sc.1 (mstNode1 sc.2)
          (k (letMVals ts xs next op.code op.args)))
    (fun sym k =>
      .roAddr sym fun p =>
        let sc := applySeed cache mst
        memLoadSweep (next + 1) baseOff sc.1 (mstNode1 sc.2) (k (MVal.fresh p next)))
    (fun sym k =>
      .fnAddr sym fun p =>
        let sc := applySeed cache mst
        memLoadSweep (next + 1) baseOff sc.1 (mstNode1 sc.2) (k (MVal.fresh p next)))
    (fun t a k =>
      let sc := applySeed cache mst
      let ak := resolveKey baseOff a.mkey
      Option.casesOn (lookupCache ak t sc.1)
        (.load t a.mout fun v =>
          let cache' := ⟨ak, t, .var v, .var next, none⟩ :: sc.1
          memLoadSweep (next + 1) baseOff cache' (mstNode1 sc.2) (k (MVal.fresh v next)))
        fun cached => memLoadSweep (next + 1) baseOff sc.1 (mstNode1 sc.2) (k cached))
    (fun {t} v a k =>
      .store v.mout a.mout (
        let sc := applySeed cache mst
        let ak := resolveKey baseOff a.mkey
        let cache' := filterCacheWrite ak t.bytes sc.1
        let cache'' :=
          if t.bytes ≤ 2 ^ 64 then ⟨ak, t, v.mout, v.mkey, v.mlow⟩ :: cache'
          else cache'
        memLoadSweep next baseOff cache'' (mstNode1 sc.2) k))
    (fun f _ bs args k h =>
      .call f (hint := h) (tupMOut args) fun xs =>
        memLoadSweep (next + bs.length) baseOff [] (mstNode1 (mstBody mst))
          (k (freshMVals bs xs next)))
    (fun tbl _ bs idx args k =>
      .callTable tbl idx.mout (tupMOut args) fun xs =>
        memLoadSweep (next + bs.length) baseOff [] (mstNode1 (mstBody mst))
          (k (freshMVals bs xs next)))
    (fun fn _ bs args k =>
      .callInd fn.mout (tupMOut args) fun xs =>
        memLoadSweep (next + bs.length) baseOff [] (mstNode1 (mstBody mst))
          (k (freshMVals bs xs next)))
    (fun size align {ts} body k =>
      let bodyMst := mstBody mst
      .stackalloc size align
        (fun p d =>
          memLoadSweep (next + 1) baseOff [] (mstNode2L bodyMst) (body (MVal.fresh p next) d))
        (fun xs =>
          memLoadSweep (next + ts.length) baseOff [] (mstNode2R bodyMst)
            (k (freshMVals ts xs next))))
    (fun c t e =>
      .jnz c.mout
        (let sc := applySeed cache mst
         memLoadSweep next baseOff sc.1 (mstNode2L sc.2) t)
        (let sc := applySeed cache mst
         memLoadSweep next baseOff sc.1 (mstNode2R sc.2) e))
    (fun j args => .jump j (tupMOut args))
    (fun vs => .ret (tupMOut vs))
    (fun f _ args => .exit f (tupMOut args))
    .hlt
    (fun bodies k =>
      .group
        (fun Js =>
          let sc := applySeed cache mst
          memLoadSweepB next baseOff sc.1 (mstGroupB sc.2) (bodies Js))
        (fun Js =>
          let sc := applySeed cache mst
          memLoadSweep next baseOff sc.1 (mstGroupK sc.2) (k Js)))
termination_by structural e

/-- Block-list companion of `memLoadSweep`. -/
def memLoadSweepB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (baseOff : BaseOffMap) (cache : List (CacheEntry V))
    (bsMST : MemSumBlocks) {sig : List (List Ty)}
    (bs : Blocks (MVal V) L rs sig) : Blocks V L rs sig :=
  Blocks.casesOn (motive_2 := fun s _ => Blocks V L rs s) bs .nil fun {ts} {_} b rest =>
    let pair : MemSumTree × MemSumBlocks :=
      MemSumBlocks.casesOn bsMST (.leaf, .nil) fun kh kt => (kh, kt)
    .cons (fun xs =>
        memLoadSweep (next + ts.length) baseOff cache pair.1 (b (freshMVals ts xs next)))
      (memLoadSweepB next baseOff cache pair.2 rest)
termination_by structural bs
end

/-- Run lexical memory load CSE and store-to-load forwarding on a closed `Func`. -/
def Func.memLoad {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let mst := (analyzeMem as.length 0 .empty [] (f K KL (Tup.levels as 0))).2.2
  fun V L xs => memLoadSweep as.length .empty [] mst (f (MVal V) L (freshMVals as xs 0))

/-! ## `AssumeElim`: `.jnz c t .hlt → t` and `.jnz c .hlt e → e` -/

/-- True iff `e` is `.hlt`. -/
def Expr.isHlt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (e : Expr V L rs) : Bool :=
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  Expr.casesOn (motive_1 := fun _ => Bool) e
    (fun _ _ => false) f2 f2 (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ => false)
    (fun _ => false) (fun _ _ _ => false) true (fun _ _ => false)

/-- Simplify `.jnz c t .hlt → t` and `.jnz c .hlt e → e`. -/
def mkJnzAssume {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t e : Expr V L rs) : Expr V L rs :=
  if e.isHlt then t
  else if t.isHlt then e
  else .jnz c t e

mutual
/-- Eliminate impossible branches leading to `.hlt` anywhere in `Expr`. -/
def assumeElim {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (e : Expr V L rs) : Expr V L rs :=
  Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
    (fun op k => .let_ op fun xs => assumeElim (k xs))
    (fun sym k => .roAddr sym fun p => assumeElim (k p))
    (fun sym k => .fnAddr sym fun p => assumeElim (k p))
    (fun t a k => .load t a fun v => assumeElim (k v))
    (fun v a k =>
      let k' := assumeElim k
      if k'.isHlt then .hlt else .store v a k')
    (fun f _ _ args k h => .call f (hint := h) args fun xs => assumeElim (k xs))
    (fun tbl _ _ idx args k => .callTable tbl idx args fun xs => assumeElim (k xs))
    (fun fn _ _ args k => .callInd fn args fun xs => assumeElim (k xs))
    (fun size align _ body k =>
      .stackalloc size align (fun p d => assumeElim (body p d)) (fun xs => assumeElim (k xs)))
    (fun c t e => mkJnzAssume c (assumeElim t) (assumeElim e))
    (fun j args => .jump j args)
    (fun vs => .ret vs)
    (fun f _ args => .exit f args)
    .hlt
    (fun bodies k => .group (fun Js => assumeElimB (bodies Js)) (fun Js => assumeElim (k Js)))
termination_by structural e

/-- Block-list companion of `assumeElim`. -/
def assumeElimB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks V L rs sig) : Blocks V L rs sig :=
  Blocks.casesOn (motive_2 := fun s _ => Blocks V L rs s) bs .nil fun b rest =>
    .cons (fun xs => assumeElim (b xs)) (assumeElimB rest)
termination_by structural bs
end

/-- True iff every non-call path of `tf : TFlat rs` unconditionally reaches `.hlt`. -/
def TFlat.isHlt {rs : List Ty} : TFlat rs → Bool
  | .hlt => true
  | .let_ _ k | .load _ _ k | .store _ _ k | .group _ k => k.isHlt
  | .jnz _ t e => t.isHlt && e.isHlt
  | _ => false

/-- Simplify `.jnz c t .hlt → t` and `.jnz c .hlt e → e` on `TFlat` (collapsing both-halting to
`.hlt`). -/
def TFlat.mkJnzAssume {rs : List Ty} (c : Arg K .bool) (t e : TFlat rs) : TFlat rs :=
  if e.isHlt then if t.isHlt then .hlt else t
  else if t.isHlt then e
  else .jnz c t e

mutual
/-- Eliminate impossible branches leading to `.hlt` directly on `TFlat rs`, collapsing prefixed
non-call subtrees (`.let_`, `.load`, `.store`, `.group`, `.jnz`) bottom-up to `.hlt` while keeping
`.call` intact since callees may exit abnormally via `X`. -/
def TFlat.assumeElim {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ op k => let k' := k.assumeElim; if k'.isHlt then .hlt else .let_ op k'
  | .roAddr sym k => .roAddr sym k.assumeElim
  | .fnAddr sym k => .fnAddr sym k.assumeElim
  | .load t a k => let k' := k.assumeElim; if k'.isHlt then .hlt else .load t a k'
  | .store v a k => let k' := k.assumeElim; if k'.isHlt then .hlt else .store v a k'
  | .call f bs (hint := h) args k => .call f bs (hint := h) args k.assumeElim
  | .callTable tbl bs idx args k => .callTable tbl bs idx args k.assumeElim
  | .callInd fn bs args k => .callInd fn bs args k.assumeElim
  | .stackalloc size align ts body k => .stackalloc size align ts body.assumeElim k.assumeElim
  | .jnz c t e => TFlat.mkJnzAssume c t.assumeElim e.assumeElim
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
    let k' := k.assumeElim; if k'.isHlt then .hlt else .group bodies.assumeElim k'

/-- Block-list companion of `TFlat.assumeElim`. -/
def TBlocks.assumeElim {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons b.assumeElim bs.assumeElim
end

/-- Run semantic `assumeElim` on a closed `Func` via `TFlat.assumeElim`. -/
def Func.assumeElim {as rs : List Ty} (f : Func as rs) : Func as rs :=
  denoteFunc (TFlat.assumeElim (reifyFunc f))

end LeanQbe.T
