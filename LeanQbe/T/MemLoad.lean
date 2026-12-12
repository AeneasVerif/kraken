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

@[expose] public section

namespace LeanQbe.T

/-! ## `MVal`, symbolic `(base, idx, scale, off)` map, and memory cache -/

/-- Narrow low-bit provenance preserved across `zext`/`sext`/`copy` for offset-0 subword
store-to-load forwarding. -/
inductive LowView (V : Ty → Type) : Ty → Type
  | bits (lw mw : Nat) (out : Arg V (.bits lw)) (key : FKey (.bits lw)) : LowView V (.bits mw)

/-- Retype a `LowView` onto a wider bitvector width `.bits mw`. -/
def LowView.castTy {V : Ty → Type} : {t : Ty} → LowView V t → (mw : Nat) →
    Option (LowView V (.bits mw))
  | .bits _, .bits lw _ lout lkey, mw => some (.bits lw mw lout lkey)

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
def Arg.mout {V : Ty → Type} {t : Ty} : Arg (MVal V) t → Arg V t
  | .var m => m.out
  | .imm c => .imm c

/-- Symbolic key of an `Arg (MVal V) t`. -/
def Arg.mkey {V : Ty → Type} {t : Ty} : Arg (MVal V) t → FKey t
  | .var m => m.key
  | .imm c => .imm c

/-- Narrow low-bit provenance of an `Arg (MVal V) t`. -/
def Arg.mlow {V : Ty → Type} {t : Ty} : Arg (MVal V) t → Option (LowView V t)
  | .var m => m.low
  | .imm _ => none

/-- Compute narrow low-bit provenance for a widening `zext`/`sext` when byte-aligned. -/
def extLowView {V : Ty → Type} (m n : Nat) (x : Arg (MVal V) (.bits m)) :
    Option (LowView V (.bits n)) :=
  if m ≤ n && 0 < n && n == 8 * (Ty.bits n).bytes then
    match x.mlow with
    | some lv => lv.castTy n
    | none =>
      if 0 < m && m == 8 * (Ty.bits m).bytes then some (.bits m n x.mout x.mkey)
      else none
  else none

/-- Compute optional narrow low-bit provenance for a single-result `.let_` operation. -/
def lowOfOp {V : Ty → Type} {t : Ty} {sig : List Ty}
    (code : OpCode sig [t]) (args : Tup (Arg (MVal V)) sig) : Option (LowView V t) :=
  match code with
  | .copy _ => let (x, ()) := args; x.mlow
  | .zext m n => let (x, ()) := args; extLowView m n x
  | .sext m n => let (x, ()) := args; extLowView m n x
  | _ => none

/-- Wrap bound output variables `xs : Tup V ts` into fresh `MVal V`s starting at `next`. -/
abbrev freshMVals {V : Ty → Type} : (ts : List Ty) → Tup V ts → Nat → Tup (MVal V) ts :=
  tupFreshWith fun x next => MVal.fresh x next

/-- Build `MVal V` binders for `.let_` results, propagating `lowOfOp` for single-result ops. -/
def letMVals {V : Ty → Type} {sig : List Ty} : (ts : List Ty) → Tup V ts → Nat →
    OpCode sig ts → Tup (Arg (MVal V)) sig → Tup (MVal V) ts
  | [], (), _, _, _ => ()
  | [_], (x, ()), next, code, args => (⟨.var x, .var next, lowOfOp code args⟩, ())
  | t₁ :: t₂ :: ts, xs, next, _, _ => freshMVals (t₁ :: t₂ :: ts) xs next

/-- Map `Arg.mout` across an operand tuple. -/
abbrev tupMOut {V : Ty → Type} : {ts : List Ty} → Tup (Arg (MVal V)) ts → Tup (Arg V) ts :=
  tupMapArg fun _ => Arg.mout

/-- Extract symbolic keys across an operand tuple. -/
def tupMKey {V : Ty → Type} : {ts : List Ty} → Tup (Arg (MVal V)) ts → Tup FKey ts
  | [], () => ()
  | _ :: _, (a, as) => (a.mkey, tupMKey as)

/-- Fast kernel-reducible boolean equality on `FKey i64`. -/
def fkey64Beq : FKey i64 → FKey i64 → Bool
  | .var i, .var j => i == j
  | .imm a, .imm b => a == b
  | _, _ => false

/-- Fast kernel-reducible boolean equality on `FKey (.bits 32)`. -/
def fkey32Beq : FKey (.bits 32) → FKey (.bits 32) → Bool
  | .var i, .var j => i == j
  | .imm a, .imm b => a == b
  | _, _ => false

/-- Symbolic index expression tracked for `(base, idx, scale, off)` addressing. -/
inductive IdxKey : Type
  | none : IdxKey
  | k64 (k : FKey i64) : IdxKey
  | zext32 (k : FKey (.bits 32)) : IdxKey
  | sext32 (k : FKey (.bits 32)) : IdxKey

/-- Fast kernel-reducible boolean equality on `IdxKey`. -/
def idxKeyBeq : IdxKey → IdxKey → Bool
  | .none, .none => true
  | .k64 a, .k64 b => fkey64Beq a b
  | .zext32 a, .zext32 b => fkey32Beq a b
  | .sext32 a, .sext32 b => fkey32Beq a b
  | _, _ => false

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
def resolveEntry (baseOff : BaseOffMap) : FKey i64 → BaseOffEntry
  | .var i => baseOff.getD i ⟨.var i, .k64 (.var i)⟩
  | .imm c => ⟨.const c, if c == 0#64 then .none else .k64 (.imm c)⟩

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
    match a₁.base, a₂.base with
    | .var v₁, .var v₂ =>
      if v₁ < v₂ then some ⟨.var v₁, resolveIdx baseOff (.var v₂), 1#64, a₁.off + a₂.off⟩
      else if v₂ < v₁ then some ⟨.var v₂, resolveIdx baseOff (.var v₁), 1#64, a₁.off + a₂.off⟩
      else some ⟨.imm 0#64, resolveIdx baseOff (.var v₁), 2#64, a₁.off + a₂.off⟩
    | _, _ => none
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
def insertAddrOpt (next : Nat) (baseOff : BaseOffMap) : Option MemAddrKey → BaseOffMap
  | some ak => baseOff.insert next ⟨ak, .k64 (.var next)⟩
  | none => baseOff

/-- Update `baseOff` for `sig = [i64, i64]`, `ts = [i64]` using `DecidableEq` dispatch. -/
def stepBaseOff2 (next : Nat) (baseOff : BaseOffMap)
    (code : OpCode [i64, i64] [i64]) (x y : FKey i64) : BaseOffMap :=
  if code = .add i64 then insertAddrOpt next baseOff (addAddr baseOff x y)
  else if code = .sub i64 then insertAddrOpt next baseOff (subAddr baseOff x y)
  else if code = .mul i64 then
    let ak? := match y with
      | .imm d => scaleAddr baseOff x d
      | .var _ => match x with | .imm d => scaleAddr baseOff y d | .var _ => none
    insertAddrOpt next baseOff ak?
  else if code = .shl i64 then
    match y with
    | .imm k =>
      insertAddrOpt next baseOff (scaleAddr baseOff x (BitVec.twoPow 64 (k.toNat % 64)))
    | .var _ => baseOff
  else baseOff

/-- Update `baseOff` across one `let_` binding using symbolic operand keys `kargs`. -/
def stepBaseOff (next : Nat) (baseOff : BaseOffMap)
    {sig ts : List Ty} (code : OpCode sig ts) (kargs : Tup FKey sig) : BaseOffMap :=
  if hs : sig = [i64, i64] then
    if ht : ts = [i64] then
      let (x, y, ()) := hs ▸ kargs
      stepBaseOff2 next baseOff (hs ▸ ht ▸ code) x y
    else baseOff
  else if hs : sig = [i64] then
    if ht : ts = [i64] then
      if (hs ▸ ht ▸ code) = .copy i64 then
        let (x, ()) := hs ▸ kargs
        baseOff.insert next (resolveEntry baseOff x)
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
  match e.ty, e.val, t with
  | .bits mw, .imm c, .bits nw =>
    if 0 < mw && mw == 8 * e.ty.bytes && 0 < nw && nw == 8 * (Ty.bits nw).bytes &&
       e.ak.sameBase ak && e.ak.off.toNat ≤ ak.off.toNat &&
       ak.off.toNat + (Ty.bits nw).bytes ≤ e.ak.off.toNat + e.ty.bytes &&
       e.ak.off.toNat + e.ty.bytes ≤ 2 ^ 64 then
      let sh := 8 * (ak.off.toNat - e.ak.off.toNat)
      let c' : BitVec nw := (c >>> sh).setWidth nw
      some ⟨.imm c', .imm c', none⟩
    else none
  | _, _, _ => none

/-- Match offset-0 `LowView` provenance against requested bitvector load type `t`. -/
def matchLowView {V : Ty → Type} : {ty : Ty} → Option (LowView V ty) → (t : Ty) → Option (MVal V t)
  | _, some (.bits lw _ lout lkey), .bits nw =>
    if hlw : lw = nw then some ⟨hlw ▸ lout, hlw ▸ lkey, none⟩ else none
  | _, _, _ => none

/-- Attempt exact, offset-0 `LowView`, or immediate byte-slice forwarding from one entry `e`. -/
def matchCacheEntry {V : Ty → Type} (ak : MemAddrKey) (t : Ty) (e : CacheEntry V) :
    Option (MVal V t) :=
  if e.ak.beq ak then
    match tyDecEq e.ty t with
    | isTrue h => some ⟨h ▸ e.val, h ▸ e.valKey, h ▸ e.low⟩
    | isFalse _ =>
      match matchLowView e.low t with
      | some mv => some mv
      | none => matchImmSubword ak t e
  else matchImmSubword ak t e

/-- Look up a dominating cache entry matching `(ak, t)` (exact or subword). -/
def lookupCache {V : Ty → Type} (ak : MemAddrKey) (t : Ty) :
    List (CacheEntry V) → Option (MVal V t)
  | [] => none
  | e :: rest =>
    match matchCacheEntry ak t e with
    | some mv => some mv
    | none => lookupCache ak t rest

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
def MemSummary.addWrite (w : WriteSpan) : MemSummary → MemSummary
  | .unknown => .unknown
  | .exact ws => .exact (w :: ws)

/-- Join two `MemSummary` values conservatively. -/
def MemSummary.join : MemSummary → MemSummary → MemSummary
  | .unknown, _ | _, .unknown => .unknown
  | .exact ws₁, .exact ws₂ => .exact (ws₁ ++ ws₂)

/-- True iff entry `e` is provably disjoint from every write in `s` (and `s` has no `.call`). -/
def summaryDisjointEntry (s : MemSummary) {V : Ty → Type} (e : CacheEntry V) : Bool :=
  match s with
  | .unknown => false
  | .exact ws => ws.all fun w => entryDisjointWrite w.ak w.bytes e

/-- Filter `cache` keeping only entries preserved across summary `s`. -/
def filterCacheSummary {V : Ty → Type} (s : MemSummary) (cache : List (CacheEntry V)) :
    List (CacheEntry V) :=
  cache.filter (summaryDisjointEntry s)

/-- Kernel-reducible check that all variable levels in `IdxKey` are `< next`. -/
def IdxKey.fltBool (next : Nat) : IdxKey → Bool
  | .none => true
  | .k64 (.var i) | .zext32 (.var i) | .sext32 (.var i) => i < next
  | .k64 (.imm _) | .zext32 (.imm _) | .sext32 (.imm _) => true

/-- Kernel-reducible check that all variable levels in `MemAddrKey` are `< next`. -/
def MemAddrKey.fltBool (next : Nat) (ak : MemAddrKey) : Bool :=
  (match ak.base with | .var i => i < next | .imm _ => true) && ak.idx.fltBool next

/-- Map `f` over all stored values in a `Trie`. -/
def trieMap {α β : Type} (f : α → β) : Trie α → Trie β
  | .empty => .empty
  | .node v e o => .node (v.map f) (trieMap f e) (trieMap f o)

/-- Structural union of two `Trie`s combining colliding keys with `f` (`rfl`-safe). -/
def trieMergeWith {α : Type} (f : α → α → α) : Trie α → Trie α → Trie α
  | .empty, t => t
  | t, .empty => t
  | .node (some a) e₁ o₁, .node (some b) e₂ o₂ =>
    .node (some (f a b)) (trieMergeWith f e₁ e₂) (trieMergeWith f o₁ o₂)
  | .node (some a) e₁ o₁, .node none e₂ o₂ =>
    .node (some a) (trieMergeWith f e₁ e₂) (trieMergeWith f o₁ o₂)
  | .node none e₁ o₁, .node b e₂ o₂ =>
    .node b (trieMergeWith f e₁ e₂) (trieMergeWith f o₁ o₂)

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
  match v with
  | .imm c => if t.bytes ≤ 2 ^ 64 then ⟨ak, t, c⟩ :: kept else kept
  | .var _ => kept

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
def uniqueOtherPredAux (nl targetIdx : Nat) :
    Nat → List (Trie ReachTarget) → Option (Nat × ReachTarget) → Option (Nat × ReachTarget)
  | _, [], acc => acc
  | p, rb :: rest, acc =>
    match rb.find? (nl + targetIdx) with
    | none => uniqueOtherPredAux nl targetIdx (p + 1) rest acc
    | some rt =>
      if p == targetIdx then none
      else match acc with
        | none => uniqueOtherPredAux nl targetIdx (p + 1) rest (some (p, rt))
        | some _ => none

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
    (blockRBs : List (Trie ReachTarget)) : Nat → MemSumBlocks → MemSumBlocks
  | _, .nil => .nil
  | i, .cons hd tl =>
    let plan := planForBlock next nl rk rbAll sb sk blockRBs i
    .cons (.blockSeed plan.preSum plan.extra hd)
      (wrapGroupBlocks next nl rk rbAll sb sk blockRBs (i + 1) tl)

/-- Compute combined group reach map (joining `sb.join sk` for outer labels reachable from `bodies`,
keeping `rk` for all other outer labels, and erasing inner labels `[nl, nl + sig.length)`). -/
def combineGroupReach (nl sigLen : Nat) (sb sk : MemSummary)
    (rbAll rk : Trie ReachTarget) : Trie ReachTarget :=
  trieEraseRange nl sigLen
    (trieMergeWith (fun rb _ => rb) (trieMap (fun _ => ⟨sb.join sk, none⟩) rbAll) rk)

mutual
/-- Compute conservative may-store/may-call summary, reach map, and tree over `Expr K KL`. -/
def analyzeMem {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap)
    (immCache : List SymImmEntry) :
    Expr K KL rs → MemSummary × Trie ReachTarget × MemSumTree
  | .let_ (ts := ts) op k =>
    let baseOff' := stepBaseOff next baseOff op.code op.args
    let (s, r, kt) := analyzeMem (next + ts.length) nl baseOff' immCache (k (Tup.levels ts next))
    (s, r, .node1 kt)
  | .roAddr _ k | .fnAddr _ k | .load _ _ k =>
    let (s, r, kt) := analyzeMem (next + 1) nl baseOff immCache (k next)
    (s, r, .node1 kt)
  | .store (t := t) v a k =>
    let ak := resolveKey baseOff a
    let immCache' := stepImmStore ak v immCache
    let (s, r, kt) := analyzeMem next nl baseOff immCache' k
    let w : WriteSpan := ⟨ak, t.bytes⟩
    (MemSummary.addWrite w s, trieMap (fun rt => { rt with sum := rt.sum.addWrite w }) r, .node1 kt)
  | .call _ (bs := bs) _ k _ =>
    let (_, r, kt) := analyzeMem (next + bs.length) nl baseOff [] (k (Tup.levels bs next))
    (.unknown, trieMap (fun rt => { rt with sum := .unknown }) r, .node1 kt)
  | .callTable _ (bs := bs) _ _ k =>
    let (_, r, kt) := analyzeMem (next + bs.length) nl baseOff [] (k (Tup.levels bs next))
    (.unknown, trieMap (fun rt => { rt with sum := .unknown }) r, .node1 kt)
  | .callInd _ (bs := bs) _ k =>
    let (_, r, kt) := analyzeMem (next + bs.length) nl baseOff [] (k (Tup.levels bs next))
    (.unknown, trieMap (fun rt => { rt with sum := .unknown }) r, .node1 kt)
  | .stackalloc _ _ (ts := ts) body k =>
    let (_, _, ktb) := analyzeMem (next + 1) 1 baseOff [] (body next 0)
    let (_, r, ktk) := analyzeMem (next + ts.length) nl baseOff [] (k (Tup.levels ts next))
    (.unknown, trieMap (fun rt => { rt with sum := .unknown }) r, .node2 ktb ktk)
  | .jnz _ t e =>
    let (st, rt, ktt) := analyzeMem next nl baseOff immCache t
    let (se, re, kte) := analyzeMem next nl baseOff immCache e
    (st.join se, trieMergeWith ReachTarget.join rt re, .node2 ktt kte)
  | .jump j _ => (.empty, (Trie.empty).insert j ⟨.empty, some immCache⟩, .leaf)
  | .ret _ | .exit _ _ | .hlt => (.empty, .empty, .leaf)
  | .group (sig := sig) bodies k =>
    let ls := Tup.levels sig nl
    let nl' := nl + sig.length
    let (sb, blockRBs, rawBs) := analyzeMemB next nl' baseOff (bodies ls)
    let (sk, rk, kt) := analyzeMem next nl' baseOff immCache (k ls)
    let rbAll := blockRBs.foldl (trieMergeWith ReachTarget.join) .empty
    let bsWrapped := wrapGroupBlocks next nl rk rbAll sb sk blockRBs 0 rawBs
    (sb.join sk, combineGroupReach nl sig.length sb sk rbAll rk, .groupNode bsWrapped kt)

/-- Block-list companion of `analyzeMem`. -/
def analyzeMemB {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap) :
    {sig : List (List Ty)} → Blocks K KL rs sig →
    MemSummary × List (Trie ReachTarget) × MemSumBlocks
  | _, .nil => (.empty, [], .nil)
  | _, .cons (ts := ts) hd tl =>
    let (sh, rh, kh) := analyzeMem (next + ts.length) nl baseOff [] (hd (Tup.levels ts next))
    let (st, rts, kt) := analyzeMemB next nl baseOff tl
    (sh.join st, rh :: rts, .cons kh kt)
end

/-! ## Phase 2: `memLoadSweep` and `Func.memLoad` -/

/-- Apply a block-entry cache seed plan if present at the root of `mst`. -/
def applySeed {V : Ty → Type} (cache : List (CacheEntry V)) :
    MemSumTree → List (CacheEntry V) × MemSumTree
  | .blockSeed preSum extra body => (seedImmCache extra (filterCacheSummary preSum cache), body)
  | mst => (cache, mst)

/-- Strip an outer `.blockSeed` wrapper without touching the cache (for `.call` flush). -/
def mstBody : MemSumTree → MemSumTree
  | .blockSeed _ _ body => body
  | mst => mst

/-- Unwrap `.node1` subtree. -/
def mstNode1 : MemSumTree → MemSumTree
  | .node1 kt => kt
  | _ => .leaf

/-- Unwrap left branch of `.node2`. -/
def mstNode2L : MemSumTree → MemSumTree
  | .node2 ktt _ => ktt
  | _ => .leaf

/-- Unwrap right branch of `.node2`. -/
def mstNode2R : MemSumTree → MemSumTree
  | .node2 _ kte => kte
  | _ => .leaf

/-- Unwrap `.groupNode` block trees. -/
def mstGroupB : MemSumTree → MemSumBlocks
  | .groupNode bs _ => bs
  | _ => .nil

/-- Unwrap `.groupNode` continuation tree. -/
def mstGroupK : MemSumTree → MemSumTree
  | .groupNode _ k => k
  | _ => .leaf

mutual
/-- Lexical load-CSE and store-to-load forwarding sweep guided by `MemSumTree`. -/
def memLoadSweep {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (baseOff : BaseOffMap) (cache : List (CacheEntry V))
    (mst : MemSumTree) : Expr (MVal V) L rs → Expr V L rs
  | .let_ (ts := ts) op k =>
    .let_ ⟨op.code, tupMOut op.args⟩ fun xs =>
      let sc := applySeed cache mst
      let baseOff' := stepBaseOff next baseOff op.code (tupMKey op.args)
      memLoadSweep (next + ts.length) baseOff' sc.1 (mstNode1 sc.2)
        (k (letMVals ts xs next op.code op.args))
  | .roAddr sym k =>
    .roAddr sym fun p =>
      let sc := applySeed cache mst
      memLoadSweep (next + 1) baseOff sc.1 (mstNode1 sc.2) (k (MVal.fresh p next))
  | .fnAddr sym k =>
    .fnAddr sym fun p =>
      let sc := applySeed cache mst
      memLoadSweep (next + 1) baseOff sc.1 (mstNode1 sc.2) (k (MVal.fresh p next))
  | .load t a k =>
    let sc := applySeed cache mst
    let ak := resolveKey baseOff a.mkey
    match lookupCache ak t sc.1 with
    | some cached =>
      memLoadSweep (next + 1) baseOff sc.1 (mstNode1 sc.2) (k cached)
    | none =>
      .load t a.mout fun v =>
        let cache' := ⟨ak, t, .var v, .var next, none⟩ :: sc.1
        memLoadSweep (next + 1) baseOff cache' (mstNode1 sc.2) (k (MVal.fresh v next))
  | .store (t := t) v a k =>
    .store v.mout a.mout (
      let sc := applySeed cache mst
      let ak := resolveKey baseOff a.mkey
      let cache' := filterCacheWrite ak t.bytes sc.1
      let cache'' :=
        if t.bytes ≤ 2 ^ 64 then ⟨ak, t, v.mout, v.mkey, v.mlow⟩ :: cache'
        else cache'
      memLoadSweep next baseOff cache'' (mstNode1 sc.2) k)
  | .call f (bs := bs) (hint := h) args k =>
    .call f (hint := h) (tupMOut args) fun xs =>
      memLoadSweep (next + bs.length) baseOff [] (mstNode1 (mstBody mst))
        (k (freshMVals bs xs next))
  | .callTable tbl (bs := bs) idx args k =>
    .callTable tbl idx.mout (tupMOut args) fun xs =>
      memLoadSweep (next + bs.length) baseOff [] (mstNode1 (mstBody mst))
        (k (freshMVals bs xs next))
  | .callInd (bs := bs) fn args k =>
    .callInd fn.mout (tupMOut args) fun xs =>
      memLoadSweep (next + bs.length) baseOff [] (mstNode1 (mstBody mst))
        (k (freshMVals bs xs next))
  | .stackalloc size align (ts := ts) body k =>
    let bodyMst := mstBody mst
    .stackalloc size align
      (fun p d =>
        memLoadSweep (next + 1) baseOff [] (mstNode2L bodyMst) (body (MVal.fresh p next) d))
      (fun xs =>
        memLoadSweep (next + ts.length) baseOff [] (mstNode2R bodyMst)
          (k (freshMVals ts xs next)))
  | .jnz c t e =>
    .jnz c.mout
      (let sc := applySeed cache mst
       memLoadSweep next baseOff sc.1 (mstNode2L sc.2) t)
      (let sc := applySeed cache mst
       memLoadSweep next baseOff sc.1 (mstNode2R sc.2) e)
  | .jump j args => .jump j (tupMOut args)
  | .ret vs => .ret (tupMOut vs)
  | .exit f args => .exit f (tupMOut args)
  | .hlt => .hlt
  | .group bodies k =>
    .group
      (fun Js =>
        let sc := applySeed cache mst
        memLoadSweepB next baseOff sc.1 (mstGroupB sc.2) (bodies Js))
      (fun Js =>
        let sc := applySeed cache mst
        memLoadSweep next baseOff sc.1 (mstGroupK sc.2) (k Js))

/-- Block-list companion of `memLoadSweep`. -/
def memLoadSweepB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (baseOff : BaseOffMap) (cache : List (CacheEntry V))
    (bsMST : MemSumBlocks) : {sig : List (List Ty)} → Blocks (MVal V) L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    let (kh, kt) := match bsMST with | .cons kh kt => (kh, kt) | _ => (.leaf, .nil)
    .cons (fun xs => memLoadSweep (next + ts.length) baseOff cache kh (b (freshMVals ts xs next)))
      (memLoadSweepB next baseOff cache kt bs)
end

/-- Run lexical memory load CSE and store-to-load forwarding on a closed `Func`. -/
def Func.memLoad {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let mst := (analyzeMem as.length 0 .empty [] (f K KL (Tup.levels as 0))).2.2
  fun V L xs => memLoadSweep as.length .empty [] mst (f (MVal V) L (freshMVals as xs 0))

/-! ## `AssumeElim`: `.jnz c t .hlt → t` and `.jnz c .hlt e → e` -/

/-- True iff `e` is `.hlt`. -/
def Expr.isHlt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} : Expr V L rs → Bool
  | .hlt => true
  | _ => false

/-- Simplify `.jnz c t .hlt → t` and `.jnz c .hlt e → e`. -/
def mkJnzAssume {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t e : Expr V L rs) : Expr V L rs :=
  if e.isHlt then t
  else if t.isHlt then e
  else .jnz c t e

mutual
/-- Eliminate impossible branches leading to `.hlt` anywhere in `Expr`. -/
def assumeElim {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} : Expr V L rs → Expr V L rs
  | .let_ op k => .let_ op fun xs => assumeElim (k xs)
  | .roAddr sym k => .roAddr sym fun p => assumeElim (k p)
  | .fnAddr sym k => .fnAddr sym fun p => assumeElim (k p)
  | .load t a k => .load t a fun v => assumeElim (k v)
  | .store v a k =>
    let k' := assumeElim k
    if k'.isHlt then .hlt else .store v a k'
  | .call f (hint := h) args k => .call f (hint := h) args fun xs => assumeElim (k xs)
  | .callTable tbl idx args k => .callTable tbl idx args fun xs => assumeElim (k xs)
  | .callInd fn args k => .callInd fn args fun xs => assumeElim (k xs)
  | .stackalloc size align body k =>
    .stackalloc size align (fun p d => assumeElim (body p d)) (fun xs => assumeElim (k xs))
  | .jnz c t e => mkJnzAssume c (assumeElim t) (assumeElim e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k => .group (fun Js => assumeElimB (bodies Js)) (fun Js => assumeElim (k Js))

/-- Block-list companion of `assumeElim`. -/
def assumeElimB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => assumeElim (b xs)) (assumeElimB bs)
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
  | .let_ op k =>
    let k' := k.assumeElim
    if k'.isHlt then .hlt else .let_ op k'
  | .roAddr sym k => .roAddr sym k.assumeElim
  | .fnAddr sym k => .fnAddr sym k.assumeElim
  | .load t a k =>
    let k' := k.assumeElim
    if k'.isHlt then .hlt else .load t a k'
  | .store v a k =>
    let k' := k.assumeElim
    if k'.isHlt then .hlt else .store v a k'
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
    let k' := k.assumeElim
    if k'.isHlt then .hlt else .group bodies.assumeElim k'

/-- Block-list companion of `TFlat.assumeElim`. -/
def TBlocks.assumeElim {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons b.assumeElim bs.assumeElim
end

/-- Run semantic `assumeElim` on a closed `Func` via `TFlat.assumeElim`. -/
def Func.assumeElim {as rs : List Ty} (f : Func as rs) : Func as rs :=
  denoteFunc (TFlat.assumeElim (reifyFunc f))

end LeanQbe.T
