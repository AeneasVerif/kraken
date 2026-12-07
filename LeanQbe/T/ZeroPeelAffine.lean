module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.TFlatShiftKit

/-!
# Mid-End `u32` Affine / Iota Store Widening (`ZeroPeelAffine`)

Detects single-block counted loops (`i32` or `i64` induction variable) storing one or more
affine `u32` sequences `a[i] = k * (u32)i + c` (`a[i] = i + c`, `i - 1`, `(u32)i`, `i * k + c`)
to `base + ((off + i) <<< 2)` and widens consecutive pairs `(i, i + 1)` into unrolled `i64`
stores stepping each packed `i64` cursor by `((2 * k) <<< 32) ||| (2 * k)` (`0x0000000200000002`
for `k = 1`).

Runtime guards at wide-loop entry verify:
1. Initial bound `cmpOp initArg bound` and at least one wide step `rem ≥u stepK`.
2. Safe `rem64 < 2^60` (when `w = 64`), address no-wrap, and pairwise disjointness when
   `stores.length ≥ 2`.
3. No 32-bit low-word carry into bit 32 (`v0 + rem * k < 2^32`) for each non-constant stream.

When `rem < stepK` (including odd-element tails and unsafe/overlapping fallbacks), control transfers
cleanly to the original scalar loop at label `1`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace ZeroPeelAffine

export TFlatShiftKit (shiftArgAbove tArgShift)

/-- True iff `c` is a deterministic, total (UB-free) bitvector/pair/bool opcode whose
weakest precondition unconditionally supplies its computed output tuple. -/
@[expose] def isTotalPureOp : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .copy _ => true
  | _, _, .add t | _, _, .sub t | _, _, .mul t | _, _, .neg t
  | _, _, .shl t | _, _, .lshr t | _, _, .ashr t | _, _, .rotl t | _, _, .rotr t => !t.hasFloat
  | _, _, .and _ | _, _, .or _ | _, _, .xor _ | _, _, .not _
  | _, _, .ternlog _ _ | _, _, .fshl _ | _, _, .fshr _
  | _, _, .clz _ | _, _, .cls _ | _, _, .rbit _ | _, _, .ctz _ | _, _, .popcnt _ => true
  | _, _, .cmp _ t _ _ => !t.hasFloat
  | _, _, .select _ | _, _, .blend _ _ _ | _, _, .ofBool _ => true
  | _, _, .zext m n | _, _, .sext m n => decide (m ≤ n)
  | _, _, .trunc m n => decide (n ≤ m)
  | _, _, .addc _ | _, _, .subb _ | _, _, .umulw _ | _, _, .smulw _
  | _, _, .udiv0 _ | _, _, .sdiv0 _ | _, _, .mkpair _ _ | _, _, .unpair _ _ => true
  | _, _, _ => false

/-- Induction-variable type for `is32 : Bool` (`i32` when `true`, `i64` when `false`). -/
abbrev affIvTy (is32 : Bool) : Ty :=
  if is32 then i32 else i64

/-- Immediate value at `affIvTy is32`. -/
@[expose] def affImm (is32 : Bool) (n : Nat) : Val (affIvTy is32) :=
  match is32 with
  | true => BitVec.ofNat 32 n
  | false => BitVec.ofNat 64 n

/-- Symbolic expression relative to a single-argument (`i : affIvTy is32`) loop body,
tracking affine `i32` expressions `k * i32(i) + varBias? + c` alongside 64-bit address forms. -/
inductive SymAff
  | loopI
  | loopZext64
  | aff32 (k : BitVec 32) (varIdx0? : Option Nat) (c : BitVec 32)
  | outer64 (idx0 : Nat)
  | outer32 (idx0 : Nat)
  | const64 (v : BitVec 64)
  | const32 (v : BitVec 32)
  | add64 (a b : SymAff)
  | shlConst64 (a : SymAff) (s : Nat)
  | cmpU64 (isLt : Bool) (bound : Arg K i64)
  | cmpU32 (isLt : Bool) (bound : Arg K i32)
  | other
  deriving Inhabited

/-- Resolve an operand against loop-local `env` (`loopI` of width `32`/`64` at `env.size`). -/
@[expose] def argToSymAff (is32 : Bool) (env : Array SymAff) : {t : Ty} → Arg K t → SymAff
  | .bits 64, .imm v => .const64 v
  | .bits 32, .imm v => .const32 v
  | t, .var idx =>
    let d := env.size
    if idx < d then env[d - 1 - idx]!
    else if idx == d then
      if (is32 && t == i32) || (!is32 && t == i64) then .loopI else .other
    else if t == i64 then .outer64 (idx - (d + 1))
    else if t == i32 then .outer32 (idx - (d + 1))
    else .other
  | _, .imm _ => .other

/-- Convert a loop-invariant symbolic value to an `Arg K i64` in `.group`-enclosing scope. -/
@[expose] def symToOuterArg64 : SymAff → Option (Arg K i64)
  | .outer64 idx0 => some (.var idx0)
  | .const64 v => some (.imm v)
  | _ => none

/-- Convert a loop-invariant symbolic value to an `Arg K i32` in `.group`-enclosing scope. -/
@[expose] def symToOuterArg32 : SymAff → Option (Arg K i32)
  | .outer32 idx0 => some (.var idx0)
  | .const32 v => some (.imm v)
  | _ => none

/-- Interpret a `SymAff` as an `i32` affine expression `(k, varIdx0?, c)` denoting
`k * i32(i) + varBias + c`. -/
@[expose] def asAff32 (is32 : Bool) : SymAff → Option (BitVec 32 × Option Nat × BitVec 32)
  | .loopI => if is32 then some (1#32, none, 0#32) else none
  | .aff32 k v? c => some (k, v?, c)
  | .outer32 idx0 => some (0#32, some idx0, 0#32)
  | .const32 c => some (0#32, none, c)
  | _ => none

/-- Match the widened 64-bit loop index (`loopZext64` when `is32`, `loopI` when `!is32`). -/
@[expose] def isLoopIdx64 (is32 : Bool) : SymAff → Bool
  | .loopZext64 => is32
  | .loopI => !is32
  | _ => false

/-- Match `loopIdx64` or `off + loopIdx64` / `loopIdx64 + off` with loop-invariant `off`. -/
@[expose] def matchOffLoop (is32 : Bool) : SymAff → Option (Option (Arg K i64))
  | .add64 a b =>
    if isLoopIdx64 is32 a then (symToOuterArg64 b).map some
    else if isLoopIdx64 is32 b then (symToOuterArg64 a).map some
    else none
  | s => if isLoopIdx64 is32 s then some none else none

/-- Match `base + (idx <<< 2)` (or `idx <<< 2 + base`) for `u32` stores. -/
@[expose] def matchAddrU32 (is32 : Bool) : SymAff → Option (Arg K i64 × Option (Arg K i64))
  | .add64 x y =>
    let check (p idx : SymAff) : Option (Arg K i64 × Option (Arg K i64)) :=
      match symToOuterArg64 p, idx with
      | some base, .shlConst64 inner 2 => (matchOffLoop is32 inner).map (base, ·)
      | _, _ => none
    match check x y with
    | some r => some r
    | none => check y x
  | _ => none

/-- Match `loopI + 1` or `1 + loopI` at the IV width (`i32` or `i64`). -/
@[expose] def matchInc1 (is32 : Bool) (s : SymAff) : Bool :=
  if is32 then
    match asAff32 true s with
    | some (k, none, c) => k == 1#32 && c == 1#32
    | _ => false
  else
    match s with
    | .add64 .loopI (.const64 1#64) => true
    | .add64 (.const64 1#64) .loopI => true
    | _ => false

/-- Symbolic evaluator for single-result `i32`/`i64` affine, addressing, and compare ops. -/
@[expose] def evalSymAff1 (is32 : Bool) (env : Array SymAff) {ts : List Ty} (op : Op K ts) :
    Option SymAff :=
  let ⟨code, args⟩ := op
  match code with
  | .copy t =>
    if h : t = i64 then some (argToSymAff is32 env (h ▸ args).1)
    else if h : t = i32 then some (argToSymAff is32 env (h ▸ args).1)
    else none
  | .zext m n =>
    if hm : m = 32 then
      if n == 64 then
        match argToSymAff is32 env (hm ▸ args).1 with
        | .loopI => if is32 then some .loopZext64 else none
        | _ => none
      else none
    else none
  | .trunc m n =>
    if hm : m = 64 then
      if n == 32 then
        if !is32 then
          match argToSymAff false env (hm ▸ args).1 with
          | .loopI => some (.aff32 1#32 none 0#32)
          | .add64 .loopI (.const64 c) => some (.aff32 1#32 none (c.truncate 32))
          | .add64 (.const64 c) .loopI => some (.aff32 1#32 none (c.truncate 32))
          | .const64 c => some (.const32 (c.truncate 32))
          | _ => none
        else none
      else none
    else none
  | .add t =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      some (.add64 (argToSymAff is32 env a) (argToSymAff is32 env b))
    else if h : t = i32 then
      let (a, b, ()) := h ▸ args
      match asAff32 is32 (argToSymAff is32 env a), asAff32 is32 (argToSymAff is32 env b) with
      | some (k1, none, c1), some (k2, v2?, c2) => some (.aff32 (k1 + k2) v2? (c1 + c2))
      | some (k1, v1?, c1), some (k2, none, c2) => some (.aff32 (k1 + k2) v1? (c1 + c2))
      | _, _ => none
    else none
  | .sub t =>
    if h : t = i32 then
      let (a, b, ()) := h ▸ args
      match asAff32 is32 (argToSymAff is32 env a), asAff32 is32 (argToSymAff is32 env b) with
      | some (k1, v1?, c1), some (k2, none, c2) => some (.aff32 (k1 - k2) v1? (c1 - c2))
      | _, _ => none
    else none
  | .mul t =>
    if h : t = i32 then
      let (a, b, ()) := h ▸ args
      match asAff32 is32 (argToSymAff is32 env a), asAff32 is32 (argToSymAff is32 env b) with
      | some (k1, none, c1), some (0#32, none, c2) => some (.aff32 (k1 * c2) none (c1 * c2))
      | some (0#32, none, c1), some (k2, none, c2) => some (.aff32 (c1 * k2) none (c1 * c2))
      | _, _ => none
    else none
  | .shl t =>
    if h : t = i64 then
      let (a, b, ()) := h ▸ args
      some (match argToSymAff is32 env b with
        | .const64 v => .shlConst64 (argToSymAff is32 env a) (v.toNat % 64)
        | _ => .other)
    else if h : t = i32 then
      let (a, b, ()) := h ▸ args
      match asAff32 is32 (argToSymAff is32 env a), argToSymAff is32 env b with
      | some (k1, none, c1), .const32 s =>
        let sh := s.toNat % 32
        some (.aff32 (k1 <<< sh) none (c1 <<< sh))
      | _, _ => none
    else none
  | .cmp o t _ _ =>
    if h : t = i64 then
      if is32 then none
      else
        let (a, b, ()) := h ▸ args
        let sa := argToSymAff false env a
        let sb := argToSymAff false env b
        some <| (match o, sa, sb with
          | .ult, .loopI, _ => (symToOuterArg64 sb).map (SymAff.cmpU64 true)
          | .ule, .loopI, _ => (symToOuterArg64 sb).map (SymAff.cmpU64 false)
          | .ugt, _, .loopI => (symToOuterArg64 sa).map (SymAff.cmpU64 true)
          | .uge, _, .loopI => (symToOuterArg64 sa).map (SymAff.cmpU64 false)
          | _, _, _ => none).getD .other
    else if h : t = i32 then
      if !is32 then none
      else
        let (a, b, ()) := h ▸ args
        let sa := argToSymAff true env a
        let sb := argToSymAff true env b
        some <| (match o, sa, sb with
          | .ult, .loopI, _ => (symToOuterArg32 sb).map (SymAff.cmpU32 true)
          | .ule, .loopI, _ => (symToOuterArg32 sb).map (SymAff.cmpU32 false)
          | .ugt, _, .loopI => (symToOuterArg32 sa).map (SymAff.cmpU32 true)
          | .uge, _, .loopI => (symToOuterArg32 sa).map (SymAff.cmpU32 false)
          | _, _, _ => none).getD .other
    else none
  | _ => none

/-- Abstractly evaluate `op` to a list of `SymAff` values matching `ts.length`. -/
@[expose] def evalSymAff (is32 : Bool) (env : Array SymAff) {ts : List Ty} (op : Op K ts) :
    List SymAff :=
  match ts, evalSymAff1 is32 env op with
  | [_], some s => [s]
  | _, _ => ts.map fun _ => .other

/-- One affine `u32` store stream `a[i] = k * i32(i) + varIdx0? + c`
at `base + ((i + off?) <<< 2)`. -/
structure AffStoreSpec where
  base : Arg K i64
  off? : Option (Arg K i64)
  k : BitVec 32
  varIdx0? : Option Nat
  c : BitVec 32
  deriving Repr, DecidableEq

/-- Loop bound descriptor parameterized by IV width (`i32` or `i64`). -/
inductive AffBound
  | b32 (isLt : Bool) (bnd : Arg K i32)
  | b64 (isLt : Bool) (bnd : Arg K i64)

/-- Verify pure `.let_` tail ending in `.jump 0 (loopI + 1)` at IV width `32`/`64`. -/
@[expose] def checkJump0Inc1Aff (is32 : Bool) (env : Array SymAff) {rs : List Ty} : TFlat rs → Bool
  | .let_ op k =>
    isTotalPureOp op.code &&
      checkJump0Inc1Aff is32 (env ++ (evalSymAff is32 env op).toArray) k
  | .jump (ts := [.bits w]) 0 (nextArg, ()) =>
    w == (if is32 then 32 else 64) && matchInc1 is32 (argToSymAff is32 env nextArg)
  | _ => false

/-- Match `1..8` `i32` affine stores interleaved with pure `.let_`s
ending in `checkJump0Inc1Aff`. -/
@[expose]
def matchAffineBodyTail (is32 : Bool) (env : Array SymAff) (acc : List AffStoreSpec)
    {rs : List Ty} : TFlat rs → Option (List AffStoreSpec)
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchAffineBodyTail is32 (env ++ (evalSymAff is32 env op).toArray) acc k
    else none
  | .store (t := t) valArg addrArg cont =>
    if acc.length ≥ 8 then none
    else if ht : t = i32 then
      match asAff32 is32 (argToSymAff is32 env (ht ▸ valArg)),
          matchAddrU32 is32 (argToSymAff is32 env addrArg) with
      | some (kStep, varIdx0?, cBias), some (base, off?) =>
        let st : AffStoreSpec := { base, off?, k := kStep, varIdx0?, c := cBias }
        if checkJump0Inc1Aff is32 env cont then some (st :: acc).reverse
        else matchAffineBodyTail is32 env (st :: acc) cont
      | _, _ => none
    else none
  | _ => none

/-- Match a pure `.let_` prefix + `.jnz` on `i <u bnd` / `i ≤u bnd` + `matchAffineBodyTail`,
requiring at least one non-constant affine stream (`k ≠ 0`). -/
@[expose] def matchAffineBody (is32 : Bool) (env : Array SymAff) {rs : List Ty} :
    TFlat rs → Option (AffBound × List AffStoreSpec)
  | .let_ op k =>
    if isTotalPureOp op.code then
      matchAffineBody is32 (env ++ (evalSymAff is32 env op).toArray) k
    else none
  | .jnz c t _ =>
    let finish (mk : AffBound) : Option (AffBound × List AffStoreSpec) :=
      match matchAffineBodyTail is32 env [] t with
      | some sts => if sts.all (fun s => s.k != 0#32) then some (mk, sts) else none
      | none => none
    match argToSymAff is32 env c with
    | .cmpU32 isLt bnd => if is32 then finish (.b32 isLt bnd) else none
    | .cmpU64 isLt bnd => if !is32 then finish (.b64 isLt bnd) else none
    | _ => none
  | _ => none

/-- Signature of the wide affine loop: `[affIvTy is32, i64, ..., i64]`. -/
@[expose] def affWideSig (is32 : Bool) (stores : List AffStoreSpec) : List Ty :=
  affIvTy is32 :: stores.map fun _ => i64

/-- Packed 64-bit step `((2 * k) <<< 32) ||| (2 * k)` (`0x0000000200000002` when `k = 1`). -/
@[expose] def affStep64 (k : BitVec 32) : BitVec 64 :=
  let k2 := 2#32 * k
  (k2.setWidth 64 <<< 32) ||| k2.setWidth 64

/-- Emit `u` paired `i64` stores for one affine stream, updating `curValLvl` by `affStep64 st.k`
after each store (`r = 0..u-1`) and passing `(dNext, nextCurLvl)` to `cont`. -/
@[expose] def mkAffStoreChain {rs : List Ty} (k : BitVec 32) (ptrLvl : Nat) :
    Nat → Nat → Nat → Nat → (Nat → Nat → TFlat rs) → TFlat rs
  | _, 0, d, curLvl, cont => cont d curLvl
  | r, n + 1, d, curLvl, cont =>
    let step64 := affStep64 k
    let afterAddr (d1 : Nat) (addrVar : Arg K i64) : TFlat rs :=
      .store (t := i64) (.var (d1 - 1 - curLvl)) addrVar
        (.let_ (op2 (.add i64) (.var (d1 - 1 - curLvl)) (.imm step64))
          (mkAffStoreChain k ptrLvl (r + 1) n (d1 + 1) d1 cont))
    if r == 0 then
      afterAddr d (.var (d - 1 - ptrLvl))
    else
      .let_ (op2 (.add i64) (.var (d - 1 - ptrLvl)) (.imm (BitVec.ofNat 64 (8 * r))))
        (afterAddr (d + 1) (.var 0))

/-- Emit `u` paired `i64` stores for every stream in `stores`, collecting updated `cur` arguments
in CPS at depth `dEnd` before jumping back to label `0` with `i + 2 * u`. -/
@[expose] def emitAffineStreams {rs : List Ty} (is32 : Bool) (u stepK i64Lvl : Nat) :
    (rem : List AffStoreSpec) → (curIdx d : Nat) →
    ((dEnd : Nat) → Tup (Arg K) (rem.map fun _ => i64) → TFlat rs) → TFlat rs
  | [], _, d, cont => cont d ()
  | st :: rest, curIdx, d, cont =>
    let afterOff (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
      .let_ (op2 (.shl i64) idxVar (.imm 2#64))
        (.let_ (op2 (.add i64) (tArgShift (d1 + 1) st.base) (.var 0))
          (mkAffStoreChain st.k (d1 + 1) 0 u (d1 + 2) curIdx fun d2 nextCurLvl =>
            emitAffineStreams is32 u stepK i64Lvl rest (curIdx + 1) d2 fun dEnd restArgs =>
              cont dEnd (.var (dEnd - 1 - nextCurLvl), restArgs)))
    match st.off? with
    | none => afterOff d (.var (d - 1 - i64Lvl))
    | some off =>
      .let_ (op2 (.add i64) (.var (d - 1 - i64Lvl)) (tArgShift d off))
        (afterOff (d + 1) (.var 0))

/-- Wide affine loop body (`label 0` = wide, `label 1` = outer scalar tail).
Parameters at entry: `(i : affIvTy is32, cur_0 : i64, ..., cur_{m-1} : i64)`. -/
@[expose] def mkAffineWideBody {rs : List Ty} (is32 : Bool) (bound : Arg K (affIvTy is32))
    (stores : List AffStoreSpec) (u : Nat) : TFlat rs :=
  let stepK := 2 * u
  let d0 := 1 + stores.length
  let hMask : Ty.bool = (affIvTy is32).mask := by cases is32 <;> rfl
  let emitTail (d1 i64Lvl : Nat) : TFlat rs :=
    emitAffineStreams is32 u stepK i64Lvl stores 1 d1 fun dEnd nextCurs =>
      .let_ (op2 (.add (affIvTy is32)) (.var (dEnd - 1 - 0)) (.imm (affImm is32 stepK)))
        (.jump (ts := affWideSig is32 stores) 0
          (.var 0,
            TFlatShiftKit.shiftTupAbove 0 1 nextCurs))
  let bodyTrue : TFlat rs :=
    if is32 then
      .let_ (op1 (.zext 32 64) (.var (d0 + 2 - 1 - 0)))
        (emitTail (d0 + 3) (d0 + 2))
    else
      emitTail (d0 + 2) 0
  .let_ (op2 (.sub (affIvTy is32)) (tArgShift d0 bound) (.var (d0 - 1 - 0)))
    (.let_ (op2 (.cmp .uge (affIvTy is32) .bool hMask) (.var 0) (.imm (affImm is32 stepK)))
      (.jnz (.var 0) bodyTrue (.jump (ts := [affIvTy is32]) 1 (.var (d0 + 2 - 1 - 0), ()))))

/-- All unordered pairs `(x, y)` with `x` preceding `y` in `xs`. -/
@[expose] def allIdxPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ allIdxPairs xs

/-- Emit pairwise disjointness checks `(hi_a ≤u lo_b) || (hi_b ≤u lo_a)`; jumps to `label 1`
on overlap, or calls `cont d` on success. -/
@[expose] def mkAffPairChecks {rs : List Ty} (is32 : Bool) (initArg : Arg K (affIvTy is32)) :
    List ((Nat × Nat) × (Nat × Nat)) → Nat → (Nat → TFlat rs) → TFlat rs
  | [], d, cont => cont d
  | ((loA, hiA), (loB, hiB)) :: rest, d, cont =>
    let hM : i64.mask = Ty.bool := rfl
    .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - 1 - hiA)) (.var (d - 1 - loB)))
      (.let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - hiB)) (.var (d - loA)))
        (.let_ (op2 (.or .bool) (.var 1) (.var 0))
          (.jnz (.var 0)
            (mkAffPairChecks is32 initArg rest (d + 3) cont)
            (.jump (ts := [affIvTy is32]) 1 (tArgShift (d + 3) initArg, ())))))

/-- Compute `[lo, hi)` bounds (`shift = 2`) for each stream, verify `lo ≤u hi`, check pairwise
disjointness, and continue into `cont dEnd`. -/
@[expose] def mkAffStreamBounds {rs : List Ty} (is32 : Bool) (initArg : Arg K (affIvTy is32))
    (rem64Lvl init64Lvl : Nat) :
    List AffStoreSpec → Nat → List (Nat × Nat) → (Nat → TFlat rs) → TFlat rs
  | [], d, ivs, cont => mkAffPairChecks is32 initArg (allIdxPairs ivs) d cont
  | st :: rest, d, ivs, cont =>
    let hM : i64.mask = Ty.bool := rfl
    let withIdx (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
      .let_ (op2 (.shl i64) idxVar (.imm 2#64))
        (.let_ (op2 (.add i64) (tArgShift (d1 + 1) st.base) (.var 0))
          (let loLvl := d1 + 1
           let d3 := d1 + 2
           .let_ (op2 (.shl i64) (.var (d3 - 1 - rem64Lvl)) (.imm 2#64))
             (.let_ (op2 (.add i64) (.var (d3 + 1 - 1 - loLvl)) (.var 0))
               (let hiLvl := d3 + 1
                let d5 := d3 + 2
                .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d5 - 1 - loLvl)) (.var 0))
                  (.jnz (.var 0)
                    (mkAffStreamBounds is32 initArg rem64Lvl init64Lvl rest (d5 + 1)
                      ((loLvl, hiLvl) :: ivs) cont)
                    (.jump (ts := [affIvTy is32]) 1 (tArgShift (d5 + 1) initArg, ())))))))
    match st.off? with
    | none => withIdx d (.var (d - 1 - init64Lvl))
    | some off =>
      .let_ (op2 (.add i64) (.var (d - 1 - init64Lvl)) (tArgShift d off))
        (withIdx (d + 1) (.var 0))

/-- For each affine stream `st`: compute `v0 = k * init32 + varBias + c`, verify no 32-bit carry
(`v0 + rem * k < 2^32`) when `k ≠ 0`, and pack `cur0 = zext(v0) ||| (zext(v0 + k) <<< 32)`. -/
@[expose] def mkAffInitAndChecks {rs : List Ty} (is32 : Bool) (initArg : Arg K (affIvTy is32))
    (rem64Lvl init32Lvl : Nat) :
    (rem : List AffStoreSpec) → (d : Nat) →
    ((dEnd : Nat) → Tup (Arg K) (rem.map fun _ => i64) → TFlat rs) → TFlat rs
  | [], d, cont => cont d ()
  | st :: rest, d, cont =>
    let hM : i64.mask = Ty.bool := rfl
    let stepV0Mul (k1 : BitVec 32) (next : Nat → Arg K i32 → TFlat rs) : TFlat rs :=
      if k1 == 0#32 then next d (.imm 0#32)
      else if k1 == 1#32 then next d (.var (d - 1 - init32Lvl))
      else
        .let_ (op2 (.mul i32) (.var (d - 1 - init32Lvl)) (.imm k1))
          (next (d + 1) (.var 0))
    let stepVar (d1 : Nat) (term : Arg K i32) (next : Nat → Arg K i32 → TFlat rs) : TFlat rs :=
      match st.varIdx0? with
      | none => next d1 term
      | some idx0 =>
        .let_ (op2 (.add i32) term (.var (d1 + idx0)))
          (next (d1 + 1) (.var 0))
    let stepConst (d2 : Nat) (term : Arg K i32) (next : Nat → Arg K i32 → TFlat rs) : TFlat rs :=
      if st.c == 0#32 then next d2 term
      else
        .let_ (op2 (.add i32) term (.imm st.c))
          (next (d2 + 1) (.var 0))
    let buildCur (d3 : Nat) (v0Arg : Arg K i32) : TFlat rs :=
      let afterMaxCheck (d4 : Nat) (v0Sh : Arg K i32) : TFlat rs :=
        .let_ (op1 (.zext 32 64) v0Sh)
          (let v0_64Lvl := d4
           let d5 := d4 + 1
           let afterSpan (d6 : Nat) (spanArg : Arg K i64) : TFlat rs :=
             .let_ (op2 (.add i64) (.var (d6 - 1 - v0_64Lvl)) spanArg)
               (.let_ (op2 (.cmp .ule i64 .bool hM) (.var 0) (.imm 0xFFFFFFFF#64))
                 (.jnz (.var 0)
                   (let d7 := d6 + 2
                    .let_ (op2 (.add i32) (shiftArgAbove 0 (d7 - d3) v0Arg) (.imm st.k))
                      (.let_ (op1 (.zext 32 64) (.var 0))
                        (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                          (.let_ (op2 (.or i64) (.var (d7 + 3 - 1 - v0_64Lvl)) (.var 0))
                            (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (d7 + 4)
                              fun dEnd restCurs =>
                                cont dEnd (.var (dEnd - 1 - (d7 + 3)), restCurs))))))
                   (.jump (ts := [affIvTy is32]) 1 (tArgShift (d6 + 2) initArg, ()))))
           if st.k == 1#32 then
             afterSpan d5 (.var (d5 - 1 - rem64Lvl))
           else
             .let_ (op2 (.mul i64) (.var (d5 - 1 - rem64Lvl))
                 (.imm (BitVec.ofNat 64 st.k.toNat)))
               (afterSpan (d5 + 1) (.var 0)))
      if st.k == 1#32 then
        afterMaxCheck d3 v0Arg
      else
        let maxRem := (2 ^ 32 - 1) / st.k.toNat
        .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d3 - 1 - rem64Lvl))
            (.imm (BitVec.ofNat 64 maxRem)))
          (.jnz (.var 0)
            (afterMaxCheck (d3 + 1) (shiftArgAbove 0 1 v0Arg))
            (.jump (ts := [affIvTy is32]) 1 (tArgShift (d3 + 1) initArg, ())))
    stepV0Mul st.k fun d1 term1 =>
      stepVar d1 term1 fun d2 term2 =>
        stepConst d2 term2 buildCur

/-- Entry guard for affine wide wrapper: verifies `cmpOp initArg bound`, `rem ≥u stepK`,
safe `rem64 < 2^60`, disjointness (if `≥ 2` streams), and no 32-bit carry; otherwise jumps to
scalar tail loop at label `1`. -/
@[expose] def mkAffineEntryCheck {rs : List Ty} (is32 : Bool) (isLt : Bool)
    (initArg bound : Arg K (affIvTy is32)) (stores : List AffStoreSpec) (u : Nat) : TFlat rs :=
  let stepK := 2 * u
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let hMw : Ty.bool = (affIvTy is32).mask := by cases is32 <;> rfl
  let hM64 : Ty.bool = i64.mask := rfl
  let afterPre (d rem64Lvl init64Lvl init32Lvl : Nat) : TFlat rs :=
    let finish (dEnd : Nat) : TFlat rs :=
      mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl stores dEnd fun dJump curs =>
        .jump (ts := affWideSig is32 stores) 0 (tArgShift dJump initArg, curs)
    if stores.length ≤ 1 then finish d
    else mkAffStreamBounds is32 initArg rem64Lvl init64Lvl stores d [] finish
  let afterStep : TFlat rs :=
    match is32 with
    | true =>
      .let_ (op1 (.zext 32 64) (.var 1))
        (.let_ (op1 (.zext 32 64) (tArgShift 4 initArg))
          (.let_ (op1 (.copy i32) (tArgShift 5 initArg))
            (afterPre 6 3 4 5)))
    | false =>
      .let_ (op2 (.cmp .ule i64 .bool hM64) (.var 1) (.imm (BitVec.ofNat 64 (2 ^ 60 - 1))))
        (.jnz (.var 0)
          (.let_ (op1 (.copy i64) (tArgShift 4 initArg))
            (.let_ (op1 (.trunc 64 32) (.var 0))
              (afterPre 6 1 4 5)))
          (.jump (ts := [affIvTy false]) 1 (tArgShift 4 initArg, ())))
  .let_ (op2 (.cmp cmpOp (affIvTy is32) .bool hMw) initArg bound)
    (.jnz (.var 0)
      (.let_ (op2 (.sub (affIvTy is32)) (tArgShift 1 bound) (tArgShift 1 initArg))
        (.let_ (op2 (.cmp .uge (affIvTy is32) .bool hMw) (.var 0)
            (.imm (affImm is32 stepK)))
          (.jnz (.var 0) afterStep (.jump (ts := [affIvTy is32]) 1 (tArgShift 3 initArg, ())))))
      (.jump (ts := [affIvTy is32]) 1 (tArgShift 1 initArg, ())))

/-- Build affine wide wrapper group (`label 0` = paired `i64` wide loop,
`label 1` = scalar tail). -/
@[expose] def mkAffineWideWrapper {rs : List Ty} (is32 : Bool) (isLt : Bool)
    (initArg bound : Arg K (affIvTy is32)) (stores : List AffStoreSpec) (u : Nat) : TFlat rs :=
  let wb := mkAffineWideBody (rs := rs) is32 bound stores u
  let kCheck := mkAffineEntryCheck (rs := rs) is32 isLt initArg bound stores u
  .group (sig := [affWideSig is32 stores]) (.cons wb .nil) kCheck

/-- Choose the unroll factor `u` (`1 ≤ u ≤ 4`, `stepK = 2 * u` elements per iteration) for
affine widening given `unrollN` (`1 ≤ unrollN ≤ 64`) and stream count. -/
@[expose] def computeAffUnroll (unrollN nStreams : Nat) : Nat :=
  if nStreams ≤ 1 then min unrollN 4 else min unrollN 2

/-- Attempt `u32` affine/iota store widening (`a[i] = k * i + c`) on a single-block group
`(body, k)`. -/
@[expose] def widenAffine (unrollN : Nat) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) :
    Option (TFlat rs) :=
  if unrollN == 0 || unrollN > 64 then none
  else
    match ts0, k with
    | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) =>
      match matchAffineBody true #[] body with
      | some (.b32 isLt bnd, stores) =>
        if 1 ≤ stores.length && stores.length ≤ 8 then
          let u := computeAffUnroll unrollN stores.length
          some (.group (sig := [[i32]]) (.cons body .nil)
            (mkAffineWideWrapper true isLt initArg bnd stores u))
        else none
      | _ => none
    | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
      match matchAffineBody false #[] body with
      | some (.b64 isLt bnd, stores) =>
        if 1 ≤ stores.length && stores.length ≤ 8 then
          let u := computeAffUnroll unrollN stores.length
          some (.group (sig := [[i64]]) (.cons body .nil)
            (mkAffineWideWrapper false isLt initArg bnd stores u))
        else none
      | _ => none
    | _, _ => none

end ZeroPeelAffine

end LeanQbe.T
