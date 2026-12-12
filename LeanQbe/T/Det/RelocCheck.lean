/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.Reloc
public import LeanQbe.T.Det.OpDet
import LeanQbe.T.Det.DetTactics

/-!
# Single-Pass `Trie`-Indexed Relocation Checker (`relocCheck`)

Computable, kernel-`rfl`-friendly (`t_kernel_rfl`, no `WellFounded.fix`, no `native_decide`)
single-pass relocation checker over `TFlat` / `Func` / `Fn` / `Module`:
- `VarInfo` & `BranchRef`: per-SSA-level relocation kind plus lexically scoped branch refinements
  (`x <u c`, `x ≥u c`, `p == 0`, `p <u end`, `p ≥u floor`).
- `StructDesc.checkScalarSpan`, `StructDesc.checkHomogPtrSpan`, `checkFieldRangesOnStore`:
  `Trie`-indexed struct cell validation supporting exact offsets, strided scalar intervals
  (Kissat M6 `e[base + g]`), Ext-2 homogeneous pointer arrays (`ArCtx.{tm..pool}[tc/pc]`),
  and Ext-2 store-checked scalar field ranges (`ArCtx.{tc,pc} ∈ [0,1]`).
- `checkOp`: handles all 64 `OpCode`s (rejecting non-`opCodeIsDet` float ops), including
  linear pointer arithmetic (`P r ± S`, `P r - P r = S`), Ext-1 (`optPtr ± S → optPtrOff`),
  Ext-4 (`bndSmallOffset` + `2^k ∣ δ` low-bit extract & alignment masks `& ~31` / `& ~15`),
  canonical wrap guards (`~0ULL - base_r`), and generic pure-scalar fallback.
- `relocCheckFlat` / `Func.relocCheck` / `Fn.relocCheck` / `Module.relocCheck`: single-pass
  checker consuming untrusted block-param hints (`Trie (List RKind)`) and callee signatures,
  with `relocCheck_implies_opsDet` proving every checked term satisfies `TFlat.opsDet = true`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open LeanQbe.T.NvKit

@[expose] public section

/-! ## 1. Struct Span & Ext-2 Field-Range Checkers -/

/-- Structural loop checking `count` consecutive 8-byte slots starting at `q` are all `.scal`. -/
def StructDesc.allScalarSlotsAux (sd : StructDesc) : Nat → Nat → Bool
  | 0, _ => true
  | count + 1, q => sd.isScalarSlot q && sd.allScalarSlotsAux count (q + 1)

/-- Check that every byte in `[lo, hi + width)` lies within `[0, sd.size)` and falls strictly in
`.scal` 8-byte slots (`width > 0`). -/
def StructDesc.checkScalarSpan (sd : StructDesc) (lo hi width : Nat) : Bool :=
  if lo ≤ hi && 0 < width && hi + width ≤ sd.size then
    let qLo := lo / 8
    let qHi := (hi + width - 1) / 8
    sd.allScalarSlotsAux (qHi - qLo + 1) qLo
  else false

/-- Structural loop checking `count` strided 8-byte slots `lo/8, (lo+step)/8, ...` all have
`CellKind` equal to `ck`. -/
def StructDesc.allSameSlotAux (sd : StructDesc) (ck : CellKind) (qStep : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | count + 1, q => (sd.slotKind q == ck) && sd.allSameSlotAux ck qStep (count) (q + qStep)

/-- Ext-2 homogeneous pointer-array check: verifies that every 8-byte access at `off ∈ [lo, hi]`
with `step ∣ (off - lo)` hits an aligned 8-byte slot inside `[0, sd.size)` with the exact same
non-scalar `CellKind`. -/
def StructDesc.checkHomogPtrSpan (sd : StructDesc) (lo hi step : Nat) : Option CellKind :=
  if lo ≤ hi && lo % 8 == 0 && hi + 8 ≤ sd.size then
    let ck := sd.slotKind (lo / 8)
    match ck with
    | .scal => none
    | _ =>
      if lo == hi then some ck
      else if step > 0 && step % 8 == 0 then
        let qStep := step / 8
        let count := (hi - lo) / step + 1
        if sd.allSameSlotAux ck qStep count (lo / 8) then some ck else none
      else none
  else none

/-- True iff byte interval `[lo, hi + width)` overlaps `[fr.off, fr.off + fr.width)`. -/
def FieldRange.overlaps (fr : FieldRange) (lo hi width : Nat) : Bool :=
  lo < fr.off + fr.width && fr.off < hi + width

/-- Check a single `FieldRange` invariant against a scalar store at `[lo, hi + width)`. -/
def FieldRange.checkStore (fr : FieldRange) (t : Ty) (lo hi : Nat) (valKind : RKind) : Bool :=
  if !fr.overlaps lo hi t.bytes then true
  else if lo == fr.off && hi == fr.off && t.bytes == fr.width then
    match t, valKind with
    | .bits _, .scal (.range vlo vhi _) => fr.lo ≤ vlo && vhi ≤ fr.hi
    | _, _ => false
  else false

/-- Check all declared `fieldRanges` of `sd` on a scalar store at `[lo, hi + t.bytes)`. -/
def StructDesc.checkFieldRangesOnStore (sd : StructDesc) (t : Ty) (lo hi : Nat)
    (valKind : RKind) : Bool :=
  sd.fieldRanges.all fun fr => fr.checkStore t lo hi valKind

/-- Look up an exact matching `FieldRange` on a constant-offset scalar load. -/
def StructDesc.findFieldRange (sd : StructDesc) (off width : Nat) : Option FieldRange :=
  sd.fieldRanges.find? fun fr => fr.off == off && fr.width == width

/-! ## 2. Branch Refinements and SSA Environment Entries -/

/-- Lexically scoped refinement fact attached to a `.bool` SSA variable. -/
inductive BranchRef where
  /-- Strengthen scalar variable `lvl` (at `.bits n`) with upper bound `v.toNat ≤ hi`. -/
  | scalLe (lvl : Nat) (hi : Nat)
  /-- Strengthen scalar variable `lvl` (at `.bits n`) with lower bound `lo ≤ v.toNat`. -/
  | scalGe (lvl : Nat) (lo : Nat)
  /-- Strengthen `optPtr r bnd` variable `lvl` to non-null `ptr r (bnd 0 ...)`. -/
  | ptrNonNull (lvl : Nat) (r : RegionId) (bnd : Bool)
  /-- Strengthen `optHdr r off` variable `lvl` to non-null exact `hdr r off off 0`. -/
  | hdrNonNull (lvl : Nat) (r : RegionId) (off : Nat)
  /-- Strengthen `ptr r _` variable `lvl` to `ptr r .strictInReg`. -/
  | ptrStrictInReg (lvl : Nat) (r : RegionId)
  /-- Strengthen `ptr r (.bnd lo' sl)` variable `lvl` to `ptr r (.bnd (max lo' lo) sl)`. -/
  | ptrGeLo (lvl : Nat) (r : RegionId) (lo : Nat)
  /-- Strengthen `optCodePtr as bs aks rks` variable `lvl` to non-null `codePtr`. -/
  | codePtrNonNull (lvl : Nat) (as bs : List Ty) (argKinds retKinds : List RKind)
  deriving DecidableEq, Repr, Inhabited

def BranchRef.lvl : BranchRef → Nat
  | .scalLe l _ => l
  | .scalGe l _ => l
  | .ptrNonNull l _ _ => l
  | .hdrNonNull l _ _ => l
  | .ptrStrictInReg l _ => l
  | .ptrGeLo l _ _ => l
  | .codePtrNonNull l _ _ _ _ => l

/-- Per-variable abstract state stored in the `Trie` environment keyed by de Bruijn level. -/
structure VarInfo where
  kind : RKind
  trueRefs : List BranchRef := []
  falseRefs : List BranchRef := []
  knownBool : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

def VarInfo.ofKind (k : RKind) : VarInfo := ⟨k, [], [], none⟩

def RKind.isScal : RKind → Bool
  | .scal _ => true
  | _ => false

/-- Refine `RKind` with a single verified `BranchRef`. -/
def refineKind (k : RKind) : BranchRef → RKind
  | .scalLe _ hi =>
      match k with
      | .scal .any => .scal (.range 0 hi 1)
      | .scal (.range lo hi' s) =>
          let newHi := min hi' hi
          if lo ≤ newHi then
            .scal (.range lo newHi (if lo == newHi then 0 else s))
          else k
      | _ => k
  | .scalGe _ lo =>
      match k with
      | .scal (.regCap r lo') => .scal (.regCap r (max lo' lo))
      | .scal (.totalCap lo') => .scal (.totalCap (max lo' lo))
      | .scal (.baseCap r lo') => .scal (.baseCap r (max lo' lo))
      | .scal (.range lo' hi s) =>
          let newLo := max lo' lo
          if newLo ≤ hi then
            .scal (.range newLo hi (if newLo == hi then 0 else if lo ≤ lo' then s else 1))
          else k
      | _ => k
  | .ptrNonNull _ r bnd =>
      match k with
      | .optPtr r' bnd' =>
          if r == r' && bnd == bnd' then
            .ptr r (.bnd 0 (if bnd then 0 else relocSlack))
          else k
      | _ => k
  | .hdrNonNull _ r off =>
      match k with
      | .optHdr r' off' => if r == r' && off == off' then .hdr r off off 0 else k
      | _ => k
  | .ptrStrictInReg _ r =>
      match k with
      | .ptr r' _ => if r == r' then .ptr r .strictInReg else k
      | _ => k
  | .ptrGeLo _ r lo =>
      match k with
      | .ptr r' (.bnd lo' sl) =>
          if r == r' then .ptr r (.bnd (max lo' lo) sl) else k
      | _ => k
  | .codePtrNonNull _ as bs aks rks =>
      match k with
      | .optCodePtr as' bs' aks' rks' =>
          if as == as' && bs == bs' && RKind.listBeq aks aks' && RKind.listBeq rks rks' then
            .codePtr as bs aks rks
          else k
      | _ => k

/-- Apply a single `BranchRef` to `env`. -/
def applyBranchRef (env : Trie VarInfo) (ref : BranchRef) : Trie VarInfo :=
  let l := ref.lvl
  match env.find? l with
  | some vi => env.insert l { vi with kind := refineKind vi.kind ref }
  | none => env

/-- Apply a list of `BranchRef`s to `env`. -/
def applyBranchRefs (env : Trie VarInfo) : List BranchRef → Trie VarInfo
  | [] => env
  | ref :: refs => applyBranchRefs (applyBranchRef env ref) refs

/-- Insert a list of `VarInfo`s sequentially starting at level `nv`. -/
def insertVarInfos (env : Trie VarInfo) (nv : Nat) : List VarInfo → Trie VarInfo
  | [] => env
  | vi :: rest => insertVarInfos (env.insert nv vi) (nv + 1) rest

/-- Insert a list of `RKind`s as plain `VarInfo`s starting at level `nv`. -/
def insertRKinds (env : Trie VarInfo) (nv : Nat) : List RKind → Trie VarInfo
  | [] => env
  | k :: rest => insertRKinds (env.insert nv (.ofKind k)) (nv + 1) rest

/-! ## 3. Argument Lookup & Alignment Mask Helpers -/

/-- Return the de Bruijn level of a variable operand if in bounds. -/
def argLevel? (nv : Nat) {t : Ty} : Arg K t → Option Nat
  | .var idx => if idx < nv then some (nv - 1 - idx) else none
  | .imm _ => none

/-- Look up the `VarInfo` of an operand (`Arg.imm` synthesizes a constant scalar range). -/
def argInfo (nv : Nat) (env : Trie VarInfo) (t : Ty) : Arg K t → Option VarInfo
  | .var idx => if idx < nv then env.find? (nv - 1 - idx) else none
  | .imm c =>
      match t, c with
      | .bits _, v => some (.ofKind (.scal (.range v.toNat v.toNat 0)))
      | .bool, b => some ⟨.scal .any, [], [], some b⟩
      | _, _ => some (.ofKind (.scal .any))

/-- Check that every operand in a tuple has a valid `VarInfo` whose `RKind` is a subtype (`le`)
of the corresponding expected `RKind`. -/
def checkArgSubtypes (cfg : RelocCfg) (nv : Nat) (env : Trie VarInfo) :
    {ts : List Ty} → Tup (Arg K) ts → List RKind → Bool
  | [], (), [] => true
  | t :: _, (a, as), k :: ks =>
      match argInfo nv env t a with
      | some vi => vi.kind.le cfg t k && checkArgSubtypes cfg nv env as ks
      | none => false
  | _, _, _ => false

/-- Check that every operand in a tuple is a scalar (`RKind.isScal`). -/
def checkAllScalArgs (nv : Nat) (env : Trie VarInfo) :
    {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | t :: _, (a, as) =>
      match argInfo nv env t a with
      | some vi => vi.kind.isScal && checkAllScalArgs nv env as
      | none => false

/-- Pointwise join of two `RKind` lists of equal length (returns `none` on mismatch). -/
def joinRKindLists : List RKind → List RKind → Option (List RKind)
  | [], [] => some []
  | k₁ :: ks₁, k₂ :: ks₂ =>
      match k₁.join k₂, joinRKindLists ks₁ ks₂ with
      | some k, some ks => some (k :: ks)
      | _, _ => none
  | _, _ => none

/-- Pointwise subtyping check `ks₁ ≤ ks₂` at IR types `ts` under `cfg` (with fast `==` path). -/
def rkindListLe (cfg : RelocCfg) : List Ty → List RKind → List RKind → Bool
  | [], [], [] => true
  | t :: ts, k₁ :: ks₁, k₂ :: ks₂ =>
      (k₁ == k₂ || k₁.le cfg t k₂) && rkindListLe cfg ts ks₁ ks₂
  | _, _, _ => false

/-- Maximum natural-number offset allowed for a `hdr r` pointer (`max relocSlack sd.size`). -/
def maxHdrOff (cfg : RelocCfg) (r : RegionId) : Nat :=
  match cfg.struct? r with
  | some sd => max relocSlack sd.size
  | none => relocSlack

/-- `u64` maximum value `2^64 - 1`. -/
def u64MaxNat : Nat := 18446744073709551615

/-- `2^64` as a literal `Nat` for fast kernel comparisons. -/
def u64ModNat : Nat := 18446744073709551616

/-- Search `k ∈ [0 .. maxK]` for `m == 2^k - 1` (low-bit mask, e.g., `7`, `15`, `31`, `63`). -/
def findLowMaskLog2Aux (m : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
      if m == 2 ^ k - 1 then some k else findLowMaskLog2Aux m fuel (k + 1)

def findLowMaskLog2 (m maxK : Nat) : Option Nat :=
  findLowMaskLog2Aux m (maxK + 1) 0

/-- Search `k ∈ [0 .. maxK]` for `m == (2^64 - 1) - (2^k - 1)` (alignment mask `& ~31`, `& ~15`). -/
def findHighAlignLog2Aux (m : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
      if m == u64MaxNat - (2 ^ k - 1) then some k else findHighAlignLog2Aux m fuel (k + 1)

def findHighAlignLog2 (m maxK : Nat) : Option Nat :=
  findHighAlignLog2Aux m (maxK + 1) 0

/-- Default scalar info for a loaded value of type `t` (tracks exact bit-width range for ≤32b). -/
def loadScalInfo : Ty → ScalInfo
  | .bits 8 => .range 0 255 1
  | .bits 16 => .range 0 65535 1
  | .bits 32 => .range 0 4294967295 1
  | _ => .any

/-! ## 4. Operation Transfer Functions (`checkOp`) -/

/-- `add` transfer on `i64` pointer/header + scalar (`a` is ptr-like, `b` is scalar). -/
def checkAddPtrScal (cfg : RelocCfg) (ka kb : RKind) : Option RKind :=
  match ka, kb with
  | .hdr r lo hi step, .scal (.range a b s) =>
      if r < cfg.numRegions then
        if hi + b ≤ maxHdrOff cfg r then
          some (.hdr r (lo + a) (hi + b) (Nat.gcd step s))
        else some (.ptr r .unbnd)
      else none
  | .hdr r 0 0 0, .scal (.regCap r' lo) =>
      if r < cfg.numRegions && r == r' then some (.ptr r (.bnd lo 0)) else none
  | .hdr r _ _ _, .scal _ =>
      if r < cfg.numRegions then some (.ptr r .unbnd) else none
  | .ptr r .strictInReg, .scal (.range lo hi _) =>
      if r < cfg.numRegions then
        if hi ≤ 1 then some (.ptr r (.bnd lo 0))
        else if hi - 1 ≤ relocSlack then some (.ptr r (.bnd lo (hi - 1)))
        else some (.ptr r .unbnd)
      else none
  | .ptr r (.bnd lo sl), .scal (.range a b _) =>
      if r < cfg.numRegions then
        if sl + b ≤ relocSlack then some (.ptr r (.bnd (lo + a) (sl + b)))
        else some (.ptr r .unbnd)
      else none
  | .ptr r _, .scal _ =>
      if r < cfg.numRegions then some (.ptr r .unbnd) else none
  | .optPtr r _, .scal _ =>
      if r < cfg.numRegions then some (.optPtrOff r) else none
  | .optHdr r _, .scal _ =>
      if r < cfg.numRegions then some (.optPtrOff r) else none
  | .optPtrOff r, .scal _ =>
      if r < cfg.numRegions then some (.optPtrOff r) else none
  | _, _ => none

/-- `and` transfer on `i64` pointer/header + constant mask `m`. -/
def checkAndPtrMask (cfg : RelocCfg) (kp : RKind) (m : Nat) : Option RKind :=
  match kp with
  | .hdr r lo hi _ =>
      if r < cfg.numRegions then
        let maxK := cfg.alignLog2 r
        match findLowMaskLog2 m maxK with
        | some k =>
            if lo == hi && lo % (2 ^ k) == 0 then some (.scal (.range 0 0 0))
            else some (.scal (.range 0 m 1))
        | none =>
            match findHighAlignLog2 m maxK with
            | some k =>
                let p2 := 2 ^ k
                let lo' := lo - lo % p2
                if lo == hi then some (.hdr r lo' lo' 0)
                else some (.hdr r lo' hi 1)
            | none => none
      else none
  | .ptr r bnd =>
      if r < cfg.numRegions then
        let maxK := cfg.alignLog2 r
        match findLowMaskLog2 m maxK with
        | some _ => some (.scal (.range 0 m 1))
        | none =>
            match findHighAlignLog2 m maxK with
            | some k =>
                match bnd with
                | .unbnd => some (.ptr r .unbnd)
                | .strictInReg => some (.ptr r .strictInReg)
                | .bnd lo sl =>
                    if sl ≤ relocSlack then
                      let p2 := 2 ^ k
                      some (.ptr r (.bnd (lo - lo % p2) sl))
                    else some (.ptr r .unbnd)
            | none => none
      else none
  | _ => none

/-- Helper: extract region ID of a bounded non-null pointer (`ptr .bnd`, `ptr .strictInReg`,
or `hdr`). -/
def boundedPtrRegion? : RKind → Option RegionId
  | .ptr r (.bnd _ sl) => if sl ≤ relocSlack then some r else none
  | .ptr r .strictInReg => some r
  | .hdr r _ _ _ => some r
  | _ => none

/-- Helper: true iff `k` is known to lie in `[0, size r]` (`inReg`). -/
def isInRegKind (r : RegionId) : RKind → Bool
  | .ptr r' (.bnd _ 0) => r == r'
  | .ptr r' .strictInReg => r == r'
  | .hdr r' _ 0 _ => r == r'
  | _ => false

/-- Helper: known lower offset of a bounded pointer into region `r`. -/
def ptrLoOff? (r : RegionId) : RKind → Option Nat
  | .ptr r' (.bnd lo _) => if r == r' then some lo else none
  | .hdr r' lo _ _ => if r == r' then some lo else none
  | _ => none

/-- Helper: extract region ID of any non-nullable pointer (`ptr` or `hdr`). -/
def ptrRegion? : RKind → Option RegionId
  | .ptr r _ => some r
  | .hdr r _ _ _ => some r
  | _ => none

/-- Helper: build scalar comparison branch refinements for `lvl <op> c` (`n`-bit unsigned). -/
def scalCmpRefs (o : CmpOp) (lvl c : Nat) : List BranchRef × List BranchRef :=
  match o with
  | .ult => (if c > 0 then [.scalLe lvl (c - 1)] else [], [.scalGe lvl c])
  | .ule => ([.scalLe lvl c], [.scalGe lvl (c + 1)])
  | .ugt => ([.scalGe lvl (c + 1)], [.scalLe lvl c])
  | .uge => ([.scalGe lvl c], if c > 0 then [.scalLe lvl (c - 1)] else [])
  | .eq => ([.scalLe lvl c, .scalGe lvl c], [])
  | _ => ([], [])

/-- Helper: flip `CmpOp` for constant-on-left (`c <op> x` ↔ `x <op.swap> c`). -/
def swapCmpOp : CmpOp → CmpOp
  | .eq => .eq | .ne => .ne
  | .ult => .ugt | .ule => .uge | .ugt => .ult | .uge => .ule
  | .slt => .sgt | .sle => .sge | .sgt => .slt | .sge => .sle

/-- True iff `o` is an unsigned ordering or equality/inequality comparison. -/
def isUnsignedOrEqCmp : CmpOp → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | _ => false

/-- Canonical wrap-guard comparison pairs (`wrapLimit r` vs `regCap`/`totalCap`/`range < slack`,
or exact region base `hdr r 0 0 0` vs `invTotalCap`). -/
def isWrapPair (cfg : RelocCfg) (kl ks : RKind) : Bool :=
  match kl, ks with
  | .wrapLimit r, .scal (.regCap r' _) => r < cfg.numRegions && r == r'
  | .wrapLimit r, .scal (.totalCap _) => r < cfg.numRegions
  | .wrapLimit r, .scal (.baseCap r' _) => r < cfg.numRegions && r == r'
  | .wrapLimit r, .scal (.range _ hi _) => r < cfg.numRegions && hi < relocSlack
  | .hdr r 0 0 0, .scal .invTotalCap => r < cfg.numRegions
  | .hdr r 0 0 0, .scal (.invBaseCap r') => r < cfg.numRegions && r == r'
  | _, _ => false

/-- Sound static truth value for comparing two scalar ranges under `o`, enabling sound
dead-branch pruning on `.jnz` (e.g. `root == 0u` when `root ≥ 1`). -/
def scalCmpKnownBool (o : CmpOp) (sa sb : ScalInfo) : Option Bool :=
  match sa, sb with
  | .range lo₁ hi₁ _, .range lo₂ hi₂ _ =>
      match o with
      | .eq =>
          if hi₁ < lo₂ || hi₂ < lo₁ then some false
          else if lo₁ == hi₁ && lo₂ == hi₂ && lo₁ == lo₂ then some true
          else none
      | .ne =>
          if hi₁ < lo₂ || hi₂ < lo₁ then some true
          else if lo₁ == hi₁ && lo₂ == hi₂ && lo₁ == lo₂ then some false
          else none
      | .ult =>
          if hi₁ < lo₂ then some true
          else if hi₂ ≤ lo₁ then some false
          else none
      | .ule =>
          if hi₁ ≤ lo₂ then some true
          else if hi₂ < lo₁ then some false
          else none
      | .ugt =>
          if hi₂ < lo₁ then some true
          else if hi₁ ≤ lo₂ then some false
          else none
      | .uge =>
          if hi₂ ≤ lo₁ then some true
          else if hi₁ < lo₂ then some false
          else none
      | _ => none
  | _, _ => none

/-- Pointer equality/inequality check body (`o = .eq` or `.ne`, `n = 64`). -/
def checkCmpBitsEqNe (cfg : RelocCfg) (o : CmpOp)
    (la lb : Option Nat) (ka kb : RKind) : Option VarInfo :=
  match ka, kb with
  | .optPtr r bnd, .scal (.range 0 0 _) =>
      if r < cfg.numRegions then
        let refs := match la with | some l => [.ptrNonNull l r bnd] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs, none⟩ else ⟨.scal .any, refs, [], none⟩)
      else none
  | .scal (.range 0 0 _), .optPtr r bnd =>
      if r < cfg.numRegions then
        let refs := match lb with | some l => [.ptrNonNull l r bnd] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs, none⟩ else ⟨.scal .any, refs, [], none⟩)
      else none
  | .optHdr r off, .scal (.range 0 0 _) =>
      if r < cfg.numRegions then
        let refs := match la with | some l => [.hdrNonNull l r off] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs, none⟩ else ⟨.scal .any, refs, [], none⟩)
      else none
  | .scal (.range 0 0 _), .optHdr r off =>
      if r < cfg.numRegions then
        let refs := match lb with | some l => [.hdrNonNull l r off] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs, none⟩ else ⟨.scal .any, refs, [], none⟩)
      else none
  | .optCodePtr as bs aks rks, .scal (.range 0 0 _) =>
      let refs := match la with | some l => [.codePtrNonNull l as bs aks rks] | none => []
      some (if o == .eq then ⟨.scal .any, [], refs, none⟩ else ⟨.scal .any, refs, [], none⟩)
  | .scal (.range 0 0 _), .optCodePtr as bs aks rks =>
      let refs := match lb with | some l => [.codePtrNonNull l as bs aks rks] | none => []
      some (if o == .eq then ⟨.scal .any, [], refs, none⟩ else ⟨.scal .any, refs, [], none⟩)
  | .codePtr _ _ _ _, .scal (.range 0 0 _) | .scal (.range 0 0 _), .codePtr _ _ _ _
  | .codePtr _ _ _ _, .codePtr _ _ _ _ | .codePtr _ _ _ _, .optCodePtr _ _ _ _
  | .optCodePtr _ _ _ _, .codePtr _ _ _ _ | .optCodePtr _ _ _ _, .optCodePtr _ _ _ _ =>
      some (.ofKind (.scal .any))
  | .optPtr r _, .optPtr r' _ =>
      if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
  | .optHdr r _, .optHdr r' _ =>
      if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
  | .optPtr r _, .optHdr r' _ =>
      if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
  | .optHdr r _, .optPtr r' _ =>
      if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
  | .optPtr r _, _ =>
      match boundedPtrRegion? kb with
      | some r' => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
      | none => none
  | _, .optPtr r' _ =>
      match boundedPtrRegion? ka with
      | some r => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
      | none => none
  | .optHdr r _, _ =>
      match boundedPtrRegion? kb with
      | some r' => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
      | none => none
  | _, .optHdr r' _ =>
      match boundedPtrRegion? ka with
      | some r => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
      | none => none
  | _, .scal (.range 0 0 _) =>
      match boundedPtrRegion? ka with
      | some r => if r < cfg.numRegions then some (.ofKind (.scal .any)) else none
      | none => none
  | .scal (.range 0 0 _), _ =>
      match boundedPtrRegion? kb with
      | some r => if r < cfg.numRegions then some (.ofKind (.scal .any)) else none
      | none => none
  | _, _ =>
      match ptrRegion? ka, ptrRegion? kb with
      | some r₁, some r₂ =>
          if r₁ < cfg.numRegions && r₁ == r₂ then some (.ofKind (.scal .any)) else none
      | _, _ => none

/-- Branch refinements emitted for bounded pointer ordering comparisons. -/
def ordCmpRefs (o : CmpOp) (r₁ : RegionId) (la lb : Option Nat) (ka kb : RKind) :
    List BranchRef × List BranchRef :=
  match o with
  | .ult =>
      (if isInRegKind r₁ kb then match la with | some l => [.ptrStrictInReg l r₁] | none => []
       else [],
       match la, ptrLoOff? r₁ kb with | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => [])
  | .uge =>
      (match la, ptrLoOff? r₁ kb with | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => [],
       if isInRegKind r₁ kb then match la with | some l => [.ptrStrictInReg l r₁] | none => []
       else [])
  | .ugt =>
      (if isInRegKind r₁ ka then match lb with | some l => [.ptrStrictInReg l r₁] | none => []
       else [],
       match lb, ptrLoOff? r₁ ka with | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => [])
  | .ule =>
      (match lb, ptrLoOff? r₁ ka with | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => [],
       if isInRegKind r₁ ka then match lb with | some l => [.ptrStrictInReg l r₁] | none => []
       else [])
  | _ => ([], [])

/-- Non-scalar (`n = 64`) comparison checker. -/
def checkCmpBitsNonScal (cfg : RelocCfg) (o : CmpOp)
    (la lb : Option Nat) (ka kb : RKind) : Option VarInfo :=
  if isUnsignedOrEqCmp o && (isWrapPair cfg ka kb || isWrapPair cfg kb ka) then
    some (.ofKind (.scal .any))
  else
    match o with
    | .eq | .ne => checkCmpBitsEqNe cfg o la lb ka kb
    | .ult | .ule | .ugt | .uge =>
        match boundedPtrRegion? ka, boundedPtrRegion? kb with
        | some r₁, some r₂ =>
            if r₁ < cfg.numRegions && r₁ == r₂ then
              let (tStrict, fStrict) := ordCmpRefs o r₁ la lb ka kb
              some ⟨.scal .any, tStrict, fStrict, none⟩
            else none
        | _, _ => none
    | _ => none

/-- Check `.cmp o (.bits n)` on operands `(a, b)`. -/
def checkCmpBits (cfg : RelocCfg) (n : Nat) (o : CmpOp)
    (la lb : Option Nat) (ka kb : RKind) : Option VarInfo :=
  match ka, kb with
  | .scal sa, .scal sb =>
      let (t1, f1) := match la, sb with
        | some lvl, .range lo hi _ => if lo == hi then scalCmpRefs o lvl lo else ([], [])
        | _, _ => ([], [])
      let (t2, f2) := match lb, sa with
        | some lvl, .range lo hi _ =>
            if lo == hi then scalCmpRefs (swapCmpOp o) lvl lo else ([], [])
        | _, _ => ([], [])
      some ⟨.scal .any, t1 ++ t2, f1 ++ f2, scalCmpKnownBool o sa sb⟩
  | _, _ =>
      if n != 64 then none
      else checkCmpBitsNonScal cfg o la lb ka kb

/-- Compute resulting `VarInfo`s for a deterministic `OpCode` applied to operands `args`. -/
def checkOpCode (cfg : RelocCfg) (nv : Nat) (env : Trie VarInfo) :
    {sig rs : List Ty} → OpCode sig rs → Tup (Arg K) sig → Option (List VarInfo)
  | _, _, .copy t, (a, ()) | _, _, .declassify t, (a, ()) =>
      (argInfo nv env t a).map fun vi => [vi]
  | _, _, .prefetch _, (a, ()) =>
      (argInfo nv env i64 a).map fun _ => []
  | _, _, .not .bool, (a, ()) =>
      match argInfo nv env .bool a with
      | some vi =>
          if vi.kind.isScal then
            some [⟨.scal .any, vi.falseRefs, vi.trueRefs, vi.knownBool.map (!·)⟩]
          else none
      | none => none
  | _, _, .not (.bits n), (a, ()) =>
      match argInfo nv env (.bits n) a with
      | some ⟨.scal (.range lo hi _), _, _, _⟩ =>
          if lo == hi && n ≤ 64 && hi < 2 ^ n then
            let c := 2 ^ n - 1 - lo
            some [.ofKind (.scal (.range c c 0))]
          else some [.ofKind (.scal .any)]
      | some ⟨.scal _, _, _, _⟩ => some [.ofKind (.scal .any)]
      | _ => none
  | _, _, .select t, (c, a, b, ()) =>
      match argInfo nv env .bool c, argInfo nv env t a, argInfo nv env t b with
      | some vc, some va, some vb =>
          if vc.kind.isScal then
            (va.kind.join vb.kind).map fun k => [.ofKind k]
          else none
      | _, _, _ => none
  | _, _, .zext m n, (a, ()) =>
      if m ≤ n then
        match argInfo nv env (.bits m) a with
        | some ⟨.scal (.range lo hi s), _, _, _⟩ => some [.ofKind (.scal (.range lo hi s))]
        | some ⟨.scal _, _, _, _⟩ =>
            if m ≤ 63 then some [.ofKind (.scal (.range 0 (2 ^ m - 1) 1))]
            else some [.ofKind (.scal .any)]
        | _ => none
      else none
  | _, _, .sext m n, (a, ()) =>
      if m ≤ n then
        match argInfo nv env (.bits m) a with
        | some ⟨.scal (.range lo hi s), _, _, _⟩ =>
            if 1 ≤ m && m ≤ 64 && hi < 2 ^ (m - 1) then
              some [.ofKind (.scal (.range lo hi s))]
            else some [.ofKind (.scal .any)]
        | some ⟨.scal _, _, _, _⟩ => some [.ofKind (.scal .any)]
        | _ => none
      else none
  | _, _, .trunc m n, (a, ()) =>
      if n ≤ m then
        match argInfo nv env (.bits m) a with
        | some ⟨.scal (.range lo hi s), _, _, _⟩ =>
            if n ≤ 63 && hi < 2 ^ n then some [.ofKind (.scal (.range lo hi s))]
            else if n ≤ 63 then some [.ofKind (.scal (.range 0 (2 ^ n - 1) 1))]
            else some [.ofKind (.scal .any)]
        | some ⟨.scal _, _, _, _⟩ =>
            if n ≤ 63 then some [.ofKind (.scal (.range 0 (2 ^ n - 1) 1))]
            else some [.ofKind (.scal .any)]
        | _ => none
      else none
  | _, _, .ofBool n, (a, ()) =>
      match argInfo nv env .bool a with
      | some vi =>
          if vi.kind.isScal then
            some [.ofKind (.scal (if n ≥ 1 then .range 0 1 1 else .any))]
          else none
      | none => none
  | _, _, .shl (.bits n), (a, b, ()) =>
      match argInfo nv env (.bits n) a, argInfo nv env (.bits n) b with
      | some ⟨.scal sa, _, _, _⟩, some ⟨.scal sb, _, _, _⟩ =>
          let info := match sa, sb with
            | .range lo hi s, .range k k' _ =>
                if k == k' && k < n && n ≤ 64 && hi * (2 ^ k) < 2 ^ n then
                  .range (lo * (2 ^ k)) (hi * (2 ^ k)) (s * (2 ^ k))
                else .any
            | _, _ => .any
          some [.ofKind (.scal info)]
      | _, _ => none
  | _, _, .lshr (.bits n), (a, b, ()) =>
      match argInfo nv env (.bits n) a, argInfo nv env (.bits n) b with
      | some ⟨.scal sa, _, _, _⟩, some ⟨.scal sb, _, _, _⟩ =>
          let info := match sa, sb with
            | .range lo hi _, .range k k' _ =>
                if k == k' && k < n && n ≤ 64 then .range (lo / (2 ^ k)) (hi / (2 ^ k)) 1
                else .any
            | .regCap r _, .range k k' _ =>
                if k == k' && k < n && n == 64 then .regCap r 0 else .any
            | .totalCap _, .range k k' _ =>
                if k == k' && k < n && n == 64 then .totalCap 0 else .any
            | .baseCap r _, .range k k' _ =>
                if k == k' && k < n && n == 64 then .baseCap r 0 else .any
            | _, _ => .any
          some [.ofKind (.scal info)]
      | _, _ => none
  | _, _, .mul (.bits n), (a, b, ()) =>
      match argInfo nv env (.bits n) a, argInfo nv env (.bits n) b with
      | some ⟨.scal sa, _, _, _⟩, some ⟨.scal sb, _, _, _⟩ =>
          let info := match sa, sb with
            | .range lo₁ hi₁ s₁, .range lo₂ hi₂ s₂ =>
                if n ≤ 64 && hi₁ * hi₂ < 2 ^ n then
                  if lo₂ == hi₂ then .range (lo₁ * lo₂) (hi₁ * hi₂) (s₁ * lo₂)
                  else if lo₁ == hi₁ then .range (lo₁ * lo₂) (hi₁ * hi₂) (lo₁ * s₂)
                  else .range (lo₁ * lo₂) (hi₁ * hi₂) 1
                else .any
            | _, _ => .any
          some [.ofKind (.scal info)]
      | _, _ => none
  | _, _, .and (.bits n), (a, b, ()) =>
      match argInfo nv env (.bits n) a, argInfo nv env (.bits n) b with
      | some ⟨.scal sa, _, _, _⟩, some ⟨.scal sb, _, _, _⟩ =>
          let info := match sa, sb with
            | .range lo₁ hi₁ _, .range lo₂ hi₂ _ =>
                if lo₁ == hi₁ && lo₂ == hi₂ then
                  let v := lo₁ &&& lo₂
                  .range v v 0
                else .range 0 (min hi₁ hi₂) 1
            | .regCap r _, _ => if n == 64 then .regCap r 0 else .any
            | _, .regCap r _ => if n == 64 then .regCap r 0 else .any
            | .totalCap _, _ => if n == 64 then .totalCap 0 else .any
            | _, .totalCap _ => if n == 64 then .totalCap 0 else .any
            | .baseCap r _, _ => if n == 64 then .baseCap r 0 else .any
            | _, .baseCap r _ => if n == 64 then .baseCap r 0 else .any
            | .range _ hi _, _ => .range 0 hi 1
            | _, .range _ hi _ => .range 0 hi 1
            | _, _ => .any
          some [.ofKind (.scal info)]
      | some ⟨ka, _, _, _⟩, some ⟨.scal (.range m m' _), _, _, _⟩ =>
          if n == 64 && m == m' then (checkAndPtrMask cfg ka m).map fun k => [.ofKind k]
          else none
      | some ⟨.scal (.range m m' _), _, _, _⟩, some ⟨kb, _, _, _⟩ =>
          if n == 64 && m == m' then (checkAndPtrMask cfg kb m).map fun k => [.ofKind k]
          else none
      | _, _ => none
  | _, _, .add (.bits n), (a, b, ()) =>
      match argInfo nv env (.bits n) a, argInfo nv env (.bits n) b with
      | some ⟨.scal sa, _, _, _⟩, some ⟨.scal sb, _, _, _⟩ =>
          let info := match sa, sb with
            | .range lo₁ hi₁ s₁, .range lo₂ hi₂ s₂ =>
                if n ≤ 64 && hi₁ + hi₂ < 2 ^ n then
                  .range (lo₁ + lo₂) (hi₁ + hi₂) (Nat.gcd s₁ s₂)
                else .any
            | _, _ => .any
          some [.ofKind (.scal info)]
      | some ⟨ka, _, _, _⟩, some ⟨kb, _, _, _⟩ =>
          if n != 64 then none
          else
            match checkAddPtrScal cfg ka kb with
            | some k => some [.ofKind k]
            | none => (checkAddPtrScal cfg kb ka).map fun k => [.ofKind k]
      | _, _ => none
  | _, _, .sub (.bits n), (a, b, ()) =>
      match argInfo nv env (.bits n) a, argInfo nv env (.bits n) b with
      | some ⟨.scal sa, _, _, _⟩, some ⟨.scal sb, _, _, _⟩ =>
          let info := match sa, sb with
            | .range lo₁ hi₁ s₁, .range lo₂ hi₂ _ =>
                if n ≤ 64 && hi₁ < 2 ^ n && hi₂ ≤ lo₁ then
                  .range (lo₁ - hi₂) (hi₁ - lo₂) (if lo₂ == hi₂ then s₁ else 1)
                else .any
            | .range lo₁ hi₁ _, .totalCap _ =>
                if n == 64 && lo₁ == u64MaxNat && hi₁ == u64MaxNat then .invTotalCap else .any
            | .range lo₁ hi₁ _, .baseCap r _ =>
                if n == 64 && lo₁ == u64MaxNat && hi₁ == u64MaxNat then .invBaseCap r else .any
            | .regCap r lo, .range _ hi₂ _ =>
                if n == 64 && hi₂ ≤ lo then .regCap r (lo - hi₂) else .any
            | .totalCap lo, .range _ hi₂ _ =>
                if n == 64 && hi₂ ≤ lo then .totalCap (lo - hi₂) else .any
            | .baseCap r lo, .range _ hi₂ _ =>
                if n == 64 && hi₂ ≤ lo then .baseCap r (lo - hi₂) else .any
            | _, _ => .any
          some [.ofKind (.scal info)]
      | some ⟨.scal (.range lo hi _), _, _, _⟩, some ⟨.hdr r 0 0 0, _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions && lo == u64MaxNat && hi == u64MaxNat then
            some [.ofKind (.wrapLimit r)]
          else none
      | some ⟨.hdr r lo hi step, _, _, _⟩, some ⟨.scal (.range a b _), _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions then
            if b ≤ lo then
              some [.ofKind (.hdr r (lo - b) (hi - a) (if a == b then step else 1))]
            else some [.ofKind (.ptr r .unbnd)]
          else none
      | some ⟨.hdr r _ _ _, _, _, _⟩, some ⟨.scal _, _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions then some [.ofKind (.ptr r .unbnd)] else none
      | some ⟨.ptr r (.bnd lo sl), _, _, _⟩, some ⟨.scal (.range _ b _), _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions then
            if b ≤ lo && sl ≤ relocSlack then some [.ofKind (.ptr r (.bnd (lo - b) sl))]
            else some [.ofKind (.ptr r .unbnd)]
          else none
      | some ⟨.ptr r _, _, _, _⟩, some ⟨.scal _, _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions then some [.ofKind (.ptr r .unbnd)] else none
      | some ⟨.optPtr r _, _, _, _⟩, some ⟨.scal _, _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions then some [.ofKind (.optPtrOff r)] else none
      | some ⟨.optHdr r _, _, _, _⟩, some ⟨.scal _, _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions then some [.ofKind (.optPtrOff r)] else none
      | some ⟨.optPtrOff r, _, _, _⟩, some ⟨.scal _, _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions then some [.ofKind (.optPtrOff r)] else none
      | some ⟨.ptr r (.bnd lo 0), _, _, _⟩, some ⟨.hdr r' 0 0 0, _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions && r == r' then
            some [.ofKind (.scal (.regCap r lo))]
          else none
      | some ⟨.hdr r lo₁ hi₁ _, _, _, _⟩, some ⟨.hdr r' lo₂ hi₂ _, _, _, _⟩ =>
          if n == 64 && r < cfg.numRegions && r == r' then
            if hi₂ ≤ lo₁ && hi₁ < u64ModNat then
              some [.ofKind (.scal (.range (lo₁ - hi₂) (hi₁ - lo₂) 1))]
            else some [.ofKind (.scal .any)]
          else none
      | some ⟨ka, _, _, _⟩, some ⟨kb, _, _, _⟩ =>
          if n == 64 then
            match ptrRegion? ka, ptrRegion? kb with
            | some r₁, some r₂ =>
                if r₁ < cfg.numRegions && r₁ == r₂ then some [.ofKind (.scal .any)] else none
            | _, _ => none
          else none
      | _, _ => none
  | _, _, .cmp o (.bits n) _ rfl, (a, b, ()) =>
      match argInfo nv env (.bits n) a, argInfo nv env (.bits n) b with
      | some va, some vb =>
          (checkCmpBits cfg n o (argLevel? nv a) (argLevel? nv b) va.kind vb.kind).map
            fun vi => [vi]
      | _, _ => none
  | _, _, .cmp o .bool _ rfl, (a, b, ()) =>
      match argInfo nv env .bool a, argInfo nv env .bool b with
      | some va, some vb =>
          if va.kind.isScal && vb.kind.isScal then
            let res := match o, a, b with
              | .eq, .var _, .imm true => ⟨.scal .any, va.trueRefs, va.falseRefs, va.knownBool⟩
              | .eq, .var _, .imm false =>
                  ⟨.scal .any, va.falseRefs, va.trueRefs, va.knownBool.map (!·)⟩
              | .ne, .var _, .imm false => ⟨.scal .any, va.trueRefs, va.falseRefs, va.knownBool⟩
              | .ne, .var _, .imm true =>
                  ⟨.scal .any, va.falseRefs, va.trueRefs, va.knownBool.map (!·)⟩
              | .eq, .imm true, .var _ => ⟨.scal .any, vb.trueRefs, vb.falseRefs, vb.knownBool⟩
              | .eq, .imm false, .var _ =>
                  ⟨.scal .any, vb.falseRefs, vb.trueRefs, vb.knownBool.map (!·)⟩
              | .ne, .imm false, .var _ => ⟨.scal .any, vb.trueRefs, vb.falseRefs, vb.knownBool⟩
              | .ne, .imm true, .var _ =>
                  ⟨.scal .any, vb.falseRefs, vb.trueRefs, vb.knownBool.map (!·)⟩
              | _, _, _ => .ofKind (.scal .any)
            some [res]
          else none
      | _, _ => none
  | _, rs, _, args =>
      if checkAllScalArgs nv env args then
        some (rs.map fun _ => .ofKind (.scal .any))
      else none

/-- Compute the resulting `VarInfo`s for a single `Op K rs`, or `none` if rejected. -/
def checkOp (cfg : RelocCfg) (nv : Nat) (env : Trie VarInfo) {rs : List Ty} (op : Op K rs) :
    Option (List VarInfo) :=
  if !opCodeIsDet op.code then none
  else checkOpCode cfg nv env op.code op.args

/-! ## 5. Single-Pass `TFlat` / `TBlocks` Checker -/

/-- Untrusted block-parameter hint table keyed by sequential block-visit ID. -/
abbrev BlockHints := Trie (List RKind)

/-- Callee relocation signature lookup function. -/
abbrev SigLookup := Sym → Option RelocSig

/-- Full function signature lookup (IR parameter/return types plus `RelocSig`) for `.fnAddr`. -/
abbrev FnSigLookup := Sym → Option (List Ty × List Ty × RelocSig)

/-- Concrete association-list full function signature table for `.fnAddr`. -/
abbrev FnSigTable := List (Sym × List Ty × List Ty × RelocSig)

def FnSigTable.lookup (tbl : FnSigTable) (f : Sym) : Option (List Ty × List Ty × RelocSig) :=
  match tbl with
  | [] => none
  | (nm, as, bs, sig) :: rest => if nm == f then some (as, bs, sig) else rest.lookup f

/-- Build a `FnSigLookup` from a `Module` and a `SigLookup`. -/
def Module.fnSigLookupOf (M : Module) (sigs : SigLookup) : FnSigLookup :=
  fun f =>
    match M.fns.find? (·.name == f), sigs f with
    | some fn, some sig => some (fn.as, fn.rs, sig)
    | _, _ => none

/-- Infer a joined return-kind list across all `targets` of a `.callTable` (`[]` defaults to
`.scal .any` per return type; independent of `cfg` so region extension preserves it). -/
def inferCallTableRetKinds (sigs : SigLookup) (bs : List Ty) : List Sym → Option (List RKind)
  | [] => some (bs.map fun _ => .scal .any)
  | [f] =>
      match sigs f with
      | some sig => if sig.retKinds.length == bs.length then some sig.retKinds else none
      | none => none
  | f :: rest =>
      match sigs f, inferCallTableRetKinds sigs bs rest with
      | some sig, some rks =>
          if sig.retKinds.length == bs.length then joinRKindLists sig.retKinds rks else none
      | _, _ => none

/-- Check that a single `.callTable` target `f` has a signature in `sigs`, matches `(as, bs)`,
accepts `args` via `checkArgSubtypes`, and returns kinds subsumed by `retKs`. -/
def checkCallTableTarget (cfg : RelocCfg) (sigs : SigLookup) (nv : Nat) (env : Trie VarInfo)
    {as : List Ty} (bs : List Ty) (args : Tup (Arg K) as) (retKs : List RKind) (f : Sym) : Bool :=
  match sigs f with
  | some sig =>
      sig.argKinds.length == as.length && sig.retKinds.length == bs.length &&
      checkArgSubtypes cfg nv env args sig.argKinds &&
      rkindListLe cfg bs sig.retKinds retKs
  | none => false

/-- Concrete association-list signature table for kernel-`rfl` checking. -/
abbrev SigTable := List (Sym × RelocSig)

def SigTable.lookup (tbl : SigTable) (f : Sym) : Option RelocSig :=
  match tbl with
  | [] => none
  | (nm, sig) :: rest => if nm == f then some sig else rest.lookup f

/-- Label specification in the checker's frame stack (mirrors `GroupFrame.entries`). -/
abbrev LabelSpec := List Ty × List RKind

/-- Total number of label entries across a checker label-spec stack (`frameEntriesCount`). -/
def labelSpecCount : List (List LabelSpec) → Nat
  | [] => 0
  | frame :: rest => frame.length + labelSpecCount rest

/-- Look up label `j` in the checker's frame stack (exact mirror of `lookupLabel`). -/
def lookupLabelSpec : List (List LabelSpec) → Nat → Option LabelSpec
  | [], _ => none
  | frame :: rest, j =>
      if j < frame.length then listGet? frame j
      else lookupLabelSpec rest (j - frame.length)

/-- Build label specs for `sig` using `hints` at sequential IDs `hid .. hid + sig.length - 1`,
accumulating in reverse order to mirror `pushTBlocks`. Returns `none` if any hint has mismatched
arity. -/
def pushLabelSpecs (hints : BlockHints) :
    List (List Ty) → Nat → List LabelSpec → Option (List LabelSpec)
  | [], _, acc => some acc
  | ts :: rest, hid, acc =>
      let ks := match hints.find? hid with
        | some ks => ks
        | none => ts.map fun _ => .scal .any
      if ks.length == ts.length then
        pushLabelSpecs hints rest (hid + 1) ((ts, ks) :: acc)
      else none

/-- Typed-struct-only `load` check (for `.hdr`-only entry wrappers needing no `GoodPair`). -/
def checkLoadAddrHdr (cfg : RelocCfg) (t : Ty) (ak : RKind) : Option RKind :=
  match ak with
  | .hdr r lo hi step =>
      if r < cfg.numRegions then
        match cfg.struct? r with
        | some sd =>
            if sd.checkScalarSpan lo hi t.bytes then
              let info := match t with
                | .bits n =>
                    if lo == hi && n == 8 * t.bytes then
                      match sd.findFieldRange lo t.bytes with
                      | some fr => .range fr.lo fr.hi 1
                      | none => loadScalInfo t
                    else loadScalInfo t
                | _ => loadScalInfo t
              some (.scal info)
            else if t == i64 then
              (sd.checkHomogPtrSpan lo hi step).map RKind.ofCellKind
            else none
        | none => none
      else none
  | _ => none

/-- Typed-struct-only `store` check (for `.hdr`-only entry wrappers needing no `GoodPair`). -/
def checkStoreAddrHdr (cfg : RelocCfg) (t : Ty) (vk ak : RKind)
    (roRegs : List RegionId := []) : Bool :=
  match ak with
  | .hdr r lo hi step =>
      if r < cfg.numRegions && !roRegs.contains r then
        match cfg.struct? r with
        | some sd =>
            if sd.checkScalarSpan lo hi t.bytes then
              vk.isScal && sd.checkFieldRangesOnStore t lo hi vk
            else if t == i64 then
              match sd.checkHomogPtrSpan lo hi step with
              | some ck =>
                  vk.le cfg t (RKind.ofCellKind ck) &&
                    sd.fieldRanges.all (fun fr => !fr.overlaps lo hi 8)
              | none => false
            else false
        | none => false
      else false
  | _ => false

/-- Check a `load` address kind and compute `(loadedKind, optionalRefinedAddrKind)`. -/
def checkLoadAddr (cfg : RelocCfg) (t : Ty) (ak : RKind) : Option (RKind × Option RKind) :=
  match ak with
  | .hdr r lo hi step =>
      if r < cfg.numRegions then
        match cfg.struct? r with
        | none =>
            if 0 < t.bytes then some (.scal (loadScalInfo t), none) else none
        | some _ => (checkLoadAddrHdr cfg t (.hdr r lo hi step)).map fun rk => (rk, none)
      else none
  | .ptr r _ | .optPtr r _ | .optPtrOff r =>
      if r < cfg.numRegions && cfg.isScalarRegion r && 0 < t.bytes then
        some (.scal (loadScalInfo t), some (.ptr r .strictInReg))
      else none
  | _ => none

/-- Check a `store` value/address pair and compute optional refined address kind.
Statically rejects stores into any region listed in `roRegs`. -/
def checkStoreAddr (cfg : RelocCfg) (t : Ty) (vk ak : RKind)
    (roRegs : List RegionId := []) : Option (Option RKind) :=
  match ak with
  | .hdr r lo hi step =>
      if r < cfg.numRegions && !roRegs.contains r then
        match cfg.struct? r with
        | none =>
            if 0 < t.bytes && vk.isScal then some none else none
        | some _ =>
            if checkStoreAddrHdr cfg t vk (.hdr r lo hi step) roRegs then some none else none
      else none
  | .ptr r _ | .optPtr r _ | .optPtrOff r =>
      if r < cfg.numRegions && !roRegs.contains r && cfg.isScalarRegion r &&
         0 < t.bytes && vk.isScal then
        some (some (.ptr r .strictInReg))
      else none
  | _ => none

/-- Update variable at `lvl` with an optional post-dereference address refinement. -/
def applyAddrRef (env : Trie VarInfo) (lvl? : Option Nat) (rk? : Option RKind) : Trie VarInfo :=
  match lvl?, rk? with
  | some lvl, some rk =>
      match env.find? lvl with
      | some vi => env.insert lvl { vi with kind := rk }
      | none => env
  | _, _ => env

mutual
/-- Single-pass computable checker for `TFlat rs`, threading sequential block-hint ID `hid`.
When `hdrOnly = true`, only `.hdr` struct-region loads/stores are permitted (for entry wrappers
needing no `GoodPair`). Optional `roSyms`/`roRegs`/`fnSigs`/`doneSpec?`/`allowStack` enable
unified `.roAddr`, `.fnAddr`, `.callInd`, and non-escaping `.stackalloc` checking. Returns
`some hid'` on success and `none` on rejection. -/
def relocCheckFlatAux (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    (retKinds : List RKind) {rs : List Ty}
    (ls : List (List LabelSpec)) (nv : Nat) (env : Trie VarInfo) (hid : Nat)
    (tf : TFlat rs) (hdrOnly : Bool := false)
    (roSyms : List (Sym × RegionId × Nat) := [])
    (roRegs : List RegionId := [])
    (fnSigs : FnSigLookup := fun _ => none)
    (doneSpec? : Option LabelSpec := none)
    (allowStack : Bool := false) : Option Nat :=
  match tf with
  | .let_ (ts := ts) op k =>
      match checkOp cfg nv env op with
      | some vis =>
          if vis.length == ts.length then
            relocCheckFlatAux cfg sigs hints retKinds ls (nv + ts.length)
              (insertVarInfos env nv vis) hid k hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
          else none
      | none => none
  | .roAddr sym k =>
      match roSyms.find? (·.1 == sym) with
      | some (_, r, off) =>
          if r < cfg.numRegions then
            relocCheckFlatAux cfg sigs hints retKinds ls (nv + 1)
              (env.insert nv (.ofKind (.hdr r off off 0))) hid k
              hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
          else none
      | none => none
  | .fnAddr sym k =>
      match fnSigs sym with
      | some (as, bs, sig) =>
          if sig.argKinds.length == as.length && sig.retKinds.length == bs.length then
            relocCheckFlatAux cfg sigs hints retKinds ls (nv + 1)
              (env.insert nv (.ofKind (.codePtr as bs sig.argKinds sig.retKinds))) hid k
              hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
          else none
      | none => none
  | .load t a k =>
      match argInfo nv env i64 a with
      | some ai =>
          let ldRes :=
            if hdrOnly then (checkLoadAddrHdr cfg t ai.kind).map fun rk => (rk, none)
            else checkLoadAddr cfg t ai.kind
          match ldRes with
          | some (resK, refK?) =>
              let env' := applyAddrRef env (argLevel? nv a) refK?
              relocCheckFlatAux cfg sigs hints retKinds ls (nv + 1)
                (env'.insert nv (.ofKind resK)) hid k
                hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
          | none => none
      | none => none
  | .store (t := t) v a k =>
      match argInfo nv env t v, argInfo nv env i64 a with
      | some vi, some ai =>
          let stRes :=
            if hdrOnly then
              if checkStoreAddrHdr cfg t vi.kind ai.kind roRegs then some none else none
            else checkStoreAddr cfg t vi.kind ai.kind roRegs
          match stRes with
          | some refK? =>
              let env' := applyAddrRef env (argLevel? nv a) refK?
              relocCheckFlatAux cfg sigs hints retKinds ls nv env' hid k
                hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
          | none => none
      | _, _ => none
  | .call f (as := as) bs args k _ =>
      match sigs f with
      | some sig =>
          if sig.argKinds.length == as.length && sig.retKinds.length == bs.length &&
             checkArgSubtypes cfg nv env args sig.argKinds then
            relocCheckFlatAux cfg sigs hints retKinds ls (nv + bs.length)
              (insertRKinds env nv sig.retKinds) hid k
              hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
          else none
      | none => none
  | .callTable tbl bs idx args k =>
      match argInfo nv env i32 idx with
      | some ii =>
          if ii.kind.isScal then
            match inferCallTableRetKinds sigs bs tbl.targets with
            | some retKs =>
                if retKs.length == bs.length &&
                   tbl.targets.all (checkCallTableTarget cfg sigs nv env bs args retKs) then
                  relocCheckFlatAux cfg sigs hints retKinds ls (nv + bs.length)
                    (insertRKinds env nv retKs) hid k
                    hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
                else none
            | none => none
          else none
      | none => none
  | .callInd fn (as := as) bs args k =>
      match argInfo nv env i64 fn with
      | some ⟨.codePtr as' bs' argKs retKs, _, _, _⟩ =>
          if Ty.listBeq as' as && Ty.listBeq bs' bs &&
             argKs.length == as.length && retKs.length == bs.length &&
             checkArgSubtypes cfg nv env args argKs then
            relocCheckFlatAux cfg sigs hints retKinds ls (nv + bs.length)
              (insertRKinds env nv retKs) hid k
              hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
          else none
      | _ => none
  | .stackalloc size align ts body k =>
      if allowStack && checkStackAllocOk size align then
        let rStk := cfg.numRegions
        let cfg' : RelocCfg := ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
        let doneKs := match hints.find? hid with
          | some ks => ks
          | none => ts.map fun _ => .scal .any
        if doneKs.length == ts.length &&
           !RKind.listMentionsRegion rStk doneKs &&
           !RKind.listMentionsRegion rStk retKinds then
          match relocCheckFlatAux cfg' sigs hints retKinds [] (nv + 1)
              (env.insert nv (.ofKind (.hdr rStk 0 0 0))) (hid + 1) body
              hdrOnly roSyms roRegs fnSigs (some (ts, doneKs)) allowStack with
          | some hid' =>
              relocCheckFlatAux cfg sigs hints retKinds ls (nv + ts.length)
                (insertRKinds env nv doneKs) hid' k
                hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
          | none => none
        else none
      else none
  | .jnz c t e =>
      match argInfo nv env .bool c with
      | some ci =>
          if ci.kind.isScal then
            match ci.knownBool with
            | some true =>
                if (if allowStack then e.opsDetCore else e.opsDet) then
                  let envT := applyBranchRefs env ci.trueRefs
                  relocCheckFlatAux cfg sigs hints retKinds ls nv envT hid t
                    hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
                else none
            | some false =>
                if (if allowStack then t.opsDetCore else t.opsDet) then
                  let envF := applyBranchRefs env ci.falseRefs
                  relocCheckFlatAux cfg sigs hints retKinds ls nv envF hid e
                    hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
                else none
            | none =>
                let envT := applyBranchRefs env ci.trueRefs
                let envF := applyBranchRefs env ci.falseRefs
                match relocCheckFlatAux cfg sigs hints retKinds ls nv envT hid t
                    hdrOnly roSyms roRegs fnSigs doneSpec? allowStack with
                | some hid' =>
                    relocCheckFlatAux cfg sigs hints retKinds ls nv envF hid' e
                      hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
                | none => none
          else none
      | none => none
  | .jump (ts := ts) j args =>
      match lookupLabelSpec ls j with
      | some (ts', paramKinds) =>
          if Ty.listBeq ts' ts && paramKinds.length == ts.length &&
             checkArgSubtypes cfg nv env args paramKinds then some hid
          else none
      | none =>
          match doneSpec? with
          | some (ts', doneKs) =>
              if j == labelSpecCount ls && Ty.listBeq ts' ts &&
                 doneKs.length == ts.length &&
                 checkArgSubtypes cfg nv env args doneKs then some hid
              else none
          | none => none
  | .ret vs' =>
      if retKinds.length == rs.length && checkArgSubtypes cfg nv env vs' retKinds then some hid
      else none
  | .exit _ _ => some hid
  | .hlt => some hid
  | .group (sig := sig) bodies k =>
      match pushLabelSpecs hints sig hid [] with
      | some frame =>
          let ls' := frame :: ls
          let hid₁ := hid + sig.length
          match relocCheckBlocksAux cfg sigs hints retKinds ls' nv env hid hid₁ bodies
              hdrOnly roSyms roRegs fnSigs doneSpec? allowStack with
          | some hid₂ =>
              relocCheckFlatAux cfg sigs hints retKinds ls' nv env hid₂ k
                hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
          | none => none
      | none => none

/-- Check all block bodies in `TBlocks rs sig` using their hinted parameter kinds at
`hintId, hintId + 1, ...` while threading the fresh child-block hint counter `curHid`. -/
def relocCheckBlocksAux (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    (retKinds : List RKind) {rs : List Ty}
    (ls : List (List LabelSpec)) (nv : Nat) (env : Trie VarInfo)
    (hintId curHid : Nat) {sig : List (List Ty)} (bs : TBlocks rs sig)
    (hdrOnly : Bool := false)
    (roSyms : List (Sym × RegionId × Nat) := [])
    (roRegs : List RegionId := [])
    (fnSigs : FnSigLookup := fun _ => none)
    (doneSpec? : Option LabelSpec := none)
    (allowStack : Bool := false) : Option Nat :=
  match sig, bs with
  | [], .nil => some curHid
  | ts :: _, .cons b bs =>
      let ks := match hints.find? hintId with
        | some ks => ks
        | none => ts.map fun _ => .scal .any
      if ks.length == ts.length then
        match relocCheckFlatAux cfg sigs hints retKinds ls (nv + ts.length)
            (insertRKinds env nv ks) curHid b
            hdrOnly roSyms roRegs fnSigs doneSpec? allowStack with
        | some nextHid =>
            relocCheckBlocksAux cfg sigs hints retKinds ls nv env (hintId + 1) nextHid bs
              hdrOnly roSyms roRegs fnSigs doneSpec? allowStack
        | none => none
      else none
end

/-- Top-level `Bool` relocation checker for a `TFlat rs` term. -/
def relocCheckFlat (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    {as rs : List Ty} (sig : RelocSig) (tf : TFlat rs) : Bool :=
  if sig.argKinds.length == as.length && sig.retKinds.length == rs.length then
    (relocCheckFlatAux cfg sigs hints sig.retKinds [] as.length
      (insertRKinds .empty 0 sig.argKinds) 0 tf false).isSome
  else false

/-- Top-level `Bool` entry-mode (`.hdr`-only) relocation checker for a `TFlat rs` term. -/
def relocCheckEntryFlat (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    {as rs : List Ty} (sig : RelocSig) (tf : TFlat rs) : Bool :=
  if sig.argKinds.length == as.length && sig.retKinds.length == rs.length then
    (relocCheckFlatAux cfg sigs hints sig.retKinds [] as.length
      (insertRKinds .empty 0 sig.argKinds) 0 tf true).isSome
  else false

/-- Top-level `Bool` relocation checker for a `Func as rs` (reifies via `reifyFunc`). -/
def Func.relocCheck (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    {as rs : List Ty} (sig : RelocSig) (f : Func as rs) : Bool :=
  relocCheckFlat (as := as) cfg sigs hints sig (reifyFunc f)

/-- Top-level `Bool` entry-mode relocation checker for a `Func as rs`. -/
def Func.relocCheckEntry (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    {as rs : List Ty} (sig : RelocSig) (f : Func as rs) : Bool :=
  relocCheckEntryFlat (as := as) cfg sigs hints sig (reifyFunc f)

/-- Top-level `Bool` relocation checker for a `Fn` (kernel `t_kernel_rfl` target). -/
def Fn.relocCheck (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    (sig : RelocSig) (fn : Fn) : Bool :=
  fn.body.relocCheck cfg sigs hints sig

/-- Entry-mode check: identical to `Fn.relocCheck` except loads/stores only permit `.hdr`
typed-struct accesses (forbidding dynamic `.ptr`/`.optPtr`/`.optPtrOff` derefs), so lockstep
soundness (`RelocBoundary.Fn.relocCheckEntry_sound`) needs NO `GoodPair`. -/
def Fn.relocCheckEntry (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    (sig : RelocSig) (fn : Fn) : Bool :=
  fn.body.relocCheckEntry cfg sigs hints sig

/-- Convenience wrapper for `SigTable` + `Fn` (kernel `t_kernel_rfl` target). -/
def Fn.relocCheckTbl (cfg : RelocCfg) (tbl : SigTable) (hints : BlockHints) (fn : Fn) : Bool :=
  match tbl.lookup fn.name with
  | some sig => fn.relocCheck cfg tbl.lookup hints sig
  | none => false

/-- Whole-module `Bool` relocation check over a `SigTable` and per-function hint map. -/
def Module.relocCheck (cfg : RelocCfg) (tbl : SigTable)
    (hintsOf : Sym → BlockHints) (M : Module) : Bool :=
  M.fns.all fun fn => fn.relocCheckTbl cfg tbl (hintsOf fn.name)

/-- Top-level `Bool` unified relocation checker supporting `.roAddr`, `.fnAddr`, `.callInd`,
and non-escaping `.stackalloc`. -/
def relocCheckFlatRo (rc : RoRelocCfg) (sigs : SigLookup) (fnSigs : FnSigLookup)
    (hints : BlockHints) {as rs : List Ty} (sig : RelocSig) (tf : TFlat rs) : Bool :=
  if sig.argKinds.length == as.length && sig.retKinds.length == rs.length then
    (relocCheckFlatAux rc.cfg sigs hints sig.retKinds [] as.length
      (insertRKinds .empty 0 sig.argKinds) 0 tf
      false rc.roSyms rc.readOnlyRegions fnSigs none true).isSome
  else false

/-- Top-level `Bool` unified relocation checker for a `Func as rs`. -/
def Func.relocCheckRo (rc : RoRelocCfg) (sigs : SigLookup) (fnSigs : FnSigLookup)
    (hints : BlockHints) {as rs : List Ty} (sig : RelocSig) (f : Func as rs) : Bool :=
  relocCheckFlatRo (as := as) rc sigs fnSigs hints sig (reifyFunc f)

/-- Top-level `Bool` unified relocation checker for a `Fn`. -/
def Fn.relocCheckRo (rc : RoRelocCfg) (sigs : SigLookup) (fnSigs : FnSigLookup)
    (hints : BlockHints) (sig : RelocSig) (fn : Fn) : Bool :=
  fn.body.relocCheckRo rc sigs fnSigs hints sig

/-- Convenience wrapper for `SigTable` + `FnSigLookup` + `Fn`. -/
def Fn.relocCheckTblRo (rc : RoRelocCfg) (tbl : SigTable) (fnSigs : FnSigLookup)
    (hints : BlockHints) (fn : Fn) : Bool :=
  match tbl.lookup fn.name with
  | some sig => fn.relocCheckRo rc tbl.lookup fnSigs hints sig
  | none => false

/-- Whole-module unified `Bool` relocation check supporting `.roAddr`, `.fnAddr`, `.callInd`,
and `.stackalloc`. -/
def Module.relocCheckRo (rc : RoRelocCfg) (tbl : SigTable)
    (hintsOf : Sym → BlockHints) (M : Module) : Bool :=
  let fnSigs := M.fnSigLookupOf tbl.lookup
  M.fns.all fun fn => fn.relocCheckTblRo rc tbl fnSigs (hintsOf fn.name)

end

public section

/-! ## 6. `relocCheck` Implies `opsDet` -/

mutual
theorem relocCheckFlatAux_opsDet {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hid hid' : Nat}
    {hdrOnly : Bool} :
    (tf : TFlat rs) →
    relocCheckFlatAux cfg sigs hints retKinds ls nv env hid tf hdrOnly = some hid' →
    tf.opsDet = true
  | .let_ op k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => vis hcop
      split at h
      · have hdet : opCodeIsDet op.code = true := by
          dsimp only [checkOp] at hcop
          cases hd : opCodeIsDet op.code
          · simp [hd] at hcop
          · rfl
        dsimp only [TFlat.opsDet]
        rw [hdet, Bool.true_and]
        exact relocCheckFlatAux_opsDet k h
      · cases h
  | .roAddr _ _, h => by cases h
  | .fnAddr _ _, h => by cases h
  | .load _ a k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel_det h <;> exact relocCheckFlatAux_opsDet k h
  | .store v a k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel_det h <;> exact relocCheckFlatAux_opsDet k h
  | .call f _ _ k _, h => by
      dsimp only [relocCheckFlatAux] at h
      peel_det h
      exact relocCheckFlatAux_opsDet k h
  | .callTable _ _ _ _ k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => ii hii
      split at h
      · peel1 h => retKs hret
        split at h
        · exact relocCheckFlatAux_opsDet k h
        · cases h
      · cases h
  | .callInd _ _ _ k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => fi hfi
      cases fi with | mk fk _ _ _ =>
      cases fk <;> try cases h
      dsimp only at h
      split at h
      · exact relocCheckFlatAux_opsDet k h
      · cases h
  | .stackalloc _ _ _ _ _, h => by cases h
  | .jnz c t e, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => ci hci
      split at h
      · cases hkb : ci.knownBool with
        | some b =>
          rw [hkb] at h
          cases b with
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · next he_det =>
              dsimp only [TFlat.opsDet]
              rw [relocCheckFlatAux_opsDet t h, he_det]; rfl
            · cases h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · next ht_det =>
              dsimp only [TFlat.opsDet]
              rw [ht_det, relocCheckFlatAux_opsDet e h]; rfl
            · cases h
        | none =>
          rw [hkb] at h; dsimp only at h
          peel1 h => hid1 ht
          dsimp only [TFlat.opsDet]
          rw [relocCheckFlatAux_opsDet t ht, relocCheckFlatAux_opsDet e h]; rfl
      · cases h
  | .jump _ _, _ => rfl
  | .ret _, _ => rfl
  | .exit _ _, _ => rfl
  | .hlt, _ => rfl
  | .group bodies k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => frame hps
      peel1 h => hid2 hb
      dsimp only [TFlat.opsDet]
      rw [relocCheckBlocksAux_opsDet bodies hb, relocCheckFlatAux_opsDet k h]; rfl

theorem relocCheckBlocksAux_opsDet {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hintId curHid hid' : Nat}
    {hdrOnly : Bool} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    relocCheckBlocksAux cfg sigs hints retKinds ls nv env hintId curHid bs hdrOnly = some hid' →
    bs.opsDet = true
  | [], .nil, _ => rfl
  | ts :: _, .cons b bs, h => by
      simp only [relocCheckBlocksAux] at h
      generalize hks : (match hints.find? hintId with
        | some ks => ks
        | none => ts.map fun _ => .scal .any) = ks at h
      peel_det h
      rename_i nextHid hb
      dsimp only [TBlocks.opsDet]
      rw [relocCheckFlatAux_opsDet b hb, relocCheckBlocksAux_opsDet bs h]; rfl
end

theorem Fn.opsDet_of_relocCheck {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {sig : RelocSig} {fn : Fn} (h : fn.relocCheck cfg sigs hints sig = true) :
    fn.opsDet = true := by
  dsimp only [Fn.relocCheck, Func.relocCheck, relocCheckFlat] at h
  split at h
  · rcases Option.isSome_iff_exists.mp h with ⟨hid', haux⟩
    exact relocCheckFlatAux_opsDet (reifyFunc fn.body) haux
  · cases h

theorem Fn.opsDet_of_relocCheckEntry {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {sig : RelocSig} {fn : Fn} (h : fn.relocCheckEntry cfg sigs hints sig = true) :
    fn.opsDet = true := by
  dsimp only [Fn.relocCheckEntry, Func.relocCheckEntry, relocCheckEntryFlat] at h
  split at h
  · rcases Option.isSome_iff_exists.mp h with ⟨hid', haux⟩
    exact relocCheckFlatAux_opsDet (reifyFunc fn.body) haux
  · cases h

theorem Module.opsDet_of_relocCheck {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {M : Module}
    (h : M.relocCheck cfg tbl hintsOf = true) :
    M.opsDet = true := by
  rw [Module.opsDet, List.all_eq_true]
  intro fn hfn
  have h1 := List.all_eq_true.mp h fn hfn
  dsimp only [Fn.relocCheckTbl] at h1
  cases hlk : tbl.lookup fn.name with
  | none => rw [hlk] at h1; cases h1
  | some sig =>
    rw [hlk] at h1
    exact Fn.opsDet_of_relocCheck h1

mutual
theorem relocCheckFlatAux_opsDetCore {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hid hid' : Nat}
    {hdrOnly : Bool} {roSyms : List (Sym × RegionId × Nat)} {roRegs : List RegionId}
    {fnSigs : FnSigLookup} {doneSpec? : Option LabelSpec} {allowStack : Bool} :
    (tf : TFlat rs) →
    relocCheckFlatAux cfg sigs hints retKinds ls nv env hid tf
      hdrOnly roSyms roRegs fnSigs doneSpec? allowStack = some hid' →
    tf.opsDetCore = true
  | .let_ op k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => vis hcop
      split at h
      · have hdet : opCodeIsDet op.code = true := by
          dsimp only [checkOp] at hcop
          cases hd : opCodeIsDet op.code
          · simp [hd] at hcop
          · rfl
        dsimp only [TFlat.opsDetCore]
        rw [hdet, Bool.true_and]
        exact relocCheckFlatAux_opsDetCore k h
      · cases h
  | .roAddr _ k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => ent hent
      split at h
      · exact relocCheckFlatAux_opsDetCore k h
      · cases h
  | .fnAddr _ k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => ent hent
      split at h
      · exact relocCheckFlatAux_opsDetCore k h
      · cases h
  | .load _ _ k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel_det h <;> exact relocCheckFlatAux_opsDetCore k h
  | .store _ _ k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel_det h <;> exact relocCheckFlatAux_opsDetCore k h
  | .call _ _ _ k _, h => by
      dsimp only [relocCheckFlatAux] at h
      peel_det h
      exact relocCheckFlatAux_opsDetCore k h
  | .callTable _ _ _ _ k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => ii hii
      split at h
      · peel1 h => retKs hret
        split at h
        · exact relocCheckFlatAux_opsDetCore k h
        · cases h
      · cases h
  | .callInd _ _ _ k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => fi hfi
      cases fi with | mk fk _ _ _ =>
      cases fk <;> try cases h
      dsimp only at h
      split at h
      · exact relocCheckFlatAux_opsDetCore k h
      · cases h
  | .stackalloc _ _ ts body k, h => by
      dsimp only [relocCheckFlatAux] at h
      split at h
      · generalize hdk : (match hints.find? hid with
          | some ks => ks | none => ts.map fun _ => .scal .any) = doneKs at h
        split at h
        · peel1 h => hid1 hb
          dsimp only [TFlat.opsDetCore]
          rw [relocCheckFlatAux_opsDetCore body hb, relocCheckFlatAux_opsDetCore k h]; rfl
        · cases h
      · cases h
  | .jnz _ t e, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => ci hci
      split at h
      · cases hkb : ci.knownBool with
        | some b =>
          rw [hkb] at h
          cases b with
          | true =>
            cases allowStack <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
            · split at h
              · next he_det =>
                dsimp only [TFlat.opsDetCore]
                rw [relocCheckFlatAux_opsDetCore t h, TFlat.opsDetCore_of_opsDet e he_det]; rfl
              · cases h
            · split at h
              · next he_det =>
                dsimp only [TFlat.opsDetCore]
                rw [relocCheckFlatAux_opsDetCore t h, he_det]; rfl
              · cases h
          | false =>
            cases allowStack <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
            · split at h
              · next ht_det =>
                dsimp only [TFlat.opsDetCore]
                rw [TFlat.opsDetCore_of_opsDet t ht_det, relocCheckFlatAux_opsDetCore e h]; rfl
              · cases h
            · split at h
              · next ht_det =>
                dsimp only [TFlat.opsDetCore]
                rw [ht_det, relocCheckFlatAux_opsDetCore e h]; rfl
              · cases h
        | none =>
          rw [hkb] at h; dsimp only at h
          peel1 h => hid1 ht
          dsimp only [TFlat.opsDetCore]
          rw [relocCheckFlatAux_opsDetCore t ht, relocCheckFlatAux_opsDetCore e h]; rfl
      · cases h
  | .jump _ _, _ => rfl
  | .ret _, _ => rfl
  | .exit _ _, _ => rfl
  | .hlt, _ => rfl
  | .group bodies k, h => by
      dsimp only [relocCheckFlatAux] at h
      peel1 h => frame hps
      peel1 h => hid2 hb
      dsimp only [TFlat.opsDetCore]
      rw [relocCheckBlocksAux_opsDetCore bodies hb, relocCheckFlatAux_opsDetCore k h]; rfl

theorem relocCheckBlocksAux_opsDetCore {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hintId curHid hid' : Nat}
    {hdrOnly : Bool} {roSyms : List (Sym × RegionId × Nat)} {roRegs : List RegionId}
    {fnSigs : FnSigLookup} {doneSpec? : Option LabelSpec} {allowStack : Bool} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    relocCheckBlocksAux cfg sigs hints retKinds ls nv env hintId curHid bs
      hdrOnly roSyms roRegs fnSigs doneSpec? allowStack = some hid' →
    bs.opsDetCore = true
  | [], .nil, _ => rfl
  | ts :: _, .cons b bs, h => by
      simp only [relocCheckBlocksAux] at h
      generalize hks : (match hints.find? hintId with
        | some ks => ks
        | none => ts.map fun _ => .scal .any) = ks at h
      peel_det h
      rename_i nextHid hb
      dsimp only [TBlocks.opsDetCore]
      rw [relocCheckFlatAux_opsDetCore b hb, relocCheckBlocksAux_opsDetCore bs h]; rfl
end

end

end LeanQbe.T
