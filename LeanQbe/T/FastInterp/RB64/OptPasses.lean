/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.BlockOptCheck

/-!
# Untrusted Native RB64S Mid-Tier Optimizer Passes (`LeanQbe.T.FastInterp.RB64.OptPasses`)

M1-clean, A7-clean (`0` `FastInterp.Instr`/`CallBank` imports, `0` proof imports) native RB64S
implementation of the 3-stage mid-tier optimizer pipeline (`FuseCore ≫ CleanJmp ≫ FuseAmode`)
plus optional `FUSEAMODE-TRUNC-ST4` zero-opcode peepholes (`trunc32 → sw/st4x`,
`andi 0xff → sb/st1x`, and `add → lbu → ld1x`) and `FUSEAMODE-BIGNUM-GUARD` (`op 60` / `op 38`
superop protection):

* When `truncSt4 := false` (and `protFn` supplies kernel-region masks), produces 100% byte-identical
  `optLir` matching legacy `FastInterp.fuse` across all 9 corpus modules.
* Tracks composed per-function offset maps across all 3 stages and builds `FnOptCert` certificates
  consumed by the single trusted symbolic validator `RB64.checkProgOpt`.
* Because soundness relies exclusively on `RB64.checkProgOpt = true`, zero proofs are needed on
  these untrusted heuristics.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-! ## 1. Common Target / Map / Leader Utilities -/

/-- Default empty kernel-protection callback (no functions protected). -/
def noKernelProt (P : Prog) : Array (Array Bool) × Array Bool :=
  (P.fns.map fun fn => Array.replicate fn.codeLen.toNat false,
   Array.replicate P.fns.size false)

/-- Statistics for `FUSEAMODE-TRUNC-ST4` peepholes (`truncSt4 := true`). -/
structure TruncSt4Stats where
  truncSt4Folds : Nat := 0
  truncSt1Folds : Nat := 0
  ld1xFolds : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Combine two `TruncSt4Stats` counters. -/
def TruncSt4Stats.add (a b : TruncSt4Stats) : TruncSt4Stats :=
  { truncSt4Folds := a.truncSt4Folds + b.truncSt4Folds
    truncSt1Folds := a.truncSt1Folds + b.truncSt1Folds
    ld1xFolds := a.ld1xFolds + b.ld1xFolds }

/-- Identity partial offset map `k ↦ some k` of size `n`. -/
def idOptMap (n : Nat) : Array (Option Nat) :=
  Array.ofFn (n := n) fun i => some i.1

/-- Compose two partial offset maps `(a ↦ b)` and `(b ↦ c)` into `(a ↦ c)`. -/
def composeOptMap (m1 m2 : Array (Option Nat)) : Array (Option Nat) :=
  m1.map fun o => o.bind fun j => m2.getD j none

/-- Canonical `jeqi` builder preserving `Instr.canon` (`imm == 0` emits `.core (.beqz ..)`). -/
@[inline] def mkJeqiCanon (a : Slot) (imm : UInt64) (tgt : UInt32) : Instr :=
  if imm == 0 then .core (.beqz a tgt) else .fbr (.jeqi a imm tgt)

/-- Set the branch/jump target PC of `ins` to `tgt` (strict 4-arm outer dispatch). -/
def setInstrTgt (ins : Instr) (tgt : UInt32) : Instr :=
  match ins with
  | .core i => .core (i.remapTgt fun _ => tgt)
  | .opt i => .opt i
  | .amode i => .amode i
  | .fbr i => .fbr (i.remapTgt fun _ => tgt)

/-- Return `true` iff `ins` is an unconditional `.core (.jmp _)`. -/
def isUncondJmp : Instr → Bool
  | .core (.jmp _) => true
  | _ => false

/-- Return `true` iff `ins` is any conditional branch instruction. -/
def isCondBr : Instr → Bool
  | .core (.beqz ..) | .core (.bnez ..) | .core (.beq ..)
  | .core (.bne ..) | .core (.bltu ..) | .core (.bgeu ..) => true
  | .fbr _ => true
  | _ => false

/-- Invert a conditional branch predicate and retarget it to `newTgt` (preserving `Instr.canon`). -/
def invertCond? (ins : Instr) (newTgt : UInt32) : Option Instr :=
  match ins with
  | .core (.bnez c _) => some (.core (.beqz c newTgt))
  | .core (.beqz a _) => some (.core (.bnez a newTgt))
  | .core (.beq a b _) => some (.core (.bne a b newTgt))
  | .core (.bne a b _) => some (.core (.beq a b newTgt))
  | .core (.bltu a b _) => some (.core (.bgeu a b newTgt))
  | .core (.bgeu a b _) => some (.core (.bltu a b newTgt))
  | .fbr (.jeqi a imm _) =>
    if imm == 0 then some (.core (.bnez a newTgt)) else some (.fbr (.jnei a imm newTgt))
  | .fbr (.jnei a imm _) => some (mkJeqiCanon a imm newTgt)
  | .fbr (.jtst a imm _) => some (.fbr (.jntst a imm newTgt))
  | .fbr (.jntst a imm _) => some (.fbr (.jtst a imm newTgt))
  | _ => none

/-- If `ins` branches to an offset within `[entry, entry + len)`, return that local offset. -/
def jmpTgtLocal? (entry len : Nat) (ins : Instr) : Option Nat :=
  match ins.tgt? with
  | some tgt =>
    let tn := tgt.toNat
    if tn ≥ entry && tn - entry < len then some (tn - entry) else none
  | none => none

/-- Remap a local branch/jump target of `ins` via `oldToNew` anchored at `entry`. -/
def remapLocal (oldToNew : Array Nat) (entry : Nat) (ins : Instr) : Instr :=
  match jmpTgtLocal? entry oldToNew.size ins with
  | some tOff => setInstrTgt ins (UInt32.ofNat (entry + oldToNew.getD tOff tOff))
  | none => ins

/-- Remap every local branch target of `slice` from `oldEntry` to `newEntry`. -/
def remapFnSlice (slice : Array Instr) (oldEntry newEntry : Nat) : Array Instr :=
  if oldEntry == newEntry then slice
  else
    slice.map fun ins =>
      match jmpTgtLocal? oldEntry slice.size ins with
      | some tOff => setInstrTgt ins (UInt32.ofNat (newEntry + tOff))
      | none => ins

/-- Sum of `codeLen` across all functions in `P`. -/
def optTotalCodeLen (P : Prog) : Nat :=
  P.fns.foldl (fun acc fn => acc + fn.codeLen.toNat) 0

/-- Pack `0`-based per-function slices sequentially into a contiguous `RB64.Prog`. -/
def packSlicesZero (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (callTables : Array (Array UInt32) := #[]) : Prog :=
  let rec go (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo) : Prog :=
    if hi : i < fns.size then
      let fn := fns[i]
      let sl := slices.getD i #[]
      let remapped := remapFnSlice sl 0 newEntry
      let fn' : FnInfo :=
        { fn with
          entry := UInt32.ofNat newEntry
          codeLen := UInt32.ofNat remapped.size }
      go (i + 1) (newEntry + remapped.size)
        (remapped.foldl Array.push codeAcc) (fnsAcc.push fn')
    else
      { code := codeAcc, fns := fnsAcc, fnNames := fnNames, callTables := callTables }
    termination_by fns.size - i
  let tot := slices.foldl (fun acc s => acc + s.size) 0
  go 0 0 (Array.mkEmpty tot) (Array.mkEmpty fns.size)

/-! ## 2. Stage 1: Untrusted `RB64.fuseCore` Peephole Superinstruction Fusion -/

/-- Resolve commutative `add p a1 a2` when one operand equals `t`. -/
def matchAddComm (a1 a2 t : Slot) : Option Slot :=
  if a2 == t then some a1 else if a1 == t then some a2 else none

/-- Match a single-register zero/nonzero branch, returning `(slot, branchOnNonzero, target)`. -/
def matchZeroBr? : Instr → Option (Slot × Bool × UInt32)
  | .core (.bnez c tgt) => some (c, true, tgt)
  | .fbr (.jnei c 0 tgt) => some (c, true, tgt)
  | .core (.beqz c tgt) => some (c, false, tgt)
  | .fbr (.jeqi c 0 tgt) => some (c, false, tgt)
  | _ => none

/-- Match 4-instruction superinstruction windows (`ld4x`, `st4x`, `jvgt`, `jvge`). -/
def tryMatch4Body (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option Instr :=
  match slice[k]!, slice[k + 1]!, slice[k + 2]!, slice[k + 3]! with
  | .core (.addi u i imm), .core (.slli t u' 2), .core (.add p a1 a2), .core (.lwu d p' 0) =>
    if u' == u && p' == p then
      match matchAddComm a1 a2 t with
      | some b =>
        if u != b && t != b &&
            (u == d || deadAt liveIn (k + 4) u) &&
            (t == d || deadAt liveIn (k + 4) t) &&
            (p == d || deadAt liveIn (k + 4) p) then
          some (.amode (.ld4x d b i (imm <<< 2)))
        else none
      | none => none
    else none
  | .core (.addi u i imm), .core (.slli t u' 2), .core (.add p a1 a2), .core (.sw v p' 0) =>
    if u' == u && p' == p then
      match matchAddComm a1 a2 t with
      | some b =>
        if u != b && u != v && t != b && t != v && p != v &&
            deadAt liveIn (k + 4) u && deadAt liveIn (k + 4) t &&
            deadAt liveIn (k + 4) p then
          some (.amode (.st4x v b i (imm <<< 2)))
        else none
      | none => none
    else none
  | .core (.add p b i), .core (.lbu v p' 0), .opt (.cmpi o c v' imm .w8), br =>
    match matchZeroBr? br with
    | some (c', pos, tgt) =>
      let matchPos := pos && ((imm == 0 && (o == 8 || o == 9)) || (o == 9 && imm == 1))
      let matchNeg := !pos && o == 6 && imm == 0
      if p' == p && v' == v && c' == c && (matchPos || matchNeg) then
        let tgtOff := tgt.toNat - entry
        if deadBr liveIn (k + 4) tgtOff p &&
            deadBr liveIn (k + 4) tgtOff v &&
            deadBr liveIn (k + 4) tgtOff c then
          some (.fbr (if pos && (o == 8 || imm == 1) then .jvgt b i tgt else .jvge b i tgt))
        else none
      else none
    | none => none
  | _, _, _, _ => none

/-- Match 3-instruction superinstruction windows (`ld4x`, `st4x`, `ld1x`, `st1x`, `jtst`, `jntst`,
`incjlt`). -/
def tryMatch3Body (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option Instr :=
  match slice[k]!, slice[k + 1]!, slice[k + 2]! with
  | .core (.slli t i 2), .core (.add p a1 a2), .core (.lwu d p' 0) =>
    if p' == p then
      match matchAddComm a1 a2 t with
      | some b =>
        if t != b &&
            (t == d || deadAt liveIn (k + 3) t) &&
            (p == d || deadAt liveIn (k + 3) p) then
          some (.amode (.ld4x d b i 0))
        else none
      | none => none
    else none
  | .core (.slli t i 2), .core (.add p a1 a2), .core (.sw v p' 0) =>
    if p' == p then
      match matchAddComm a1 a2 t with
      | some b =>
        if t != b && t != v && p != v &&
            deadAt liveIn (k + 3) t && deadAt liveIn (k + 3) p then
          some (.amode (.st4x v b i 0))
        else none
      | none => none
    else none
  | .core (.addi u i imm), .core (.add p a1 a2), .core (.lbu d p' 0) =>
    if p' == p then
      match matchAddComm a1 a2 u with
      | some b =>
        if u != b &&
            (u == d || deadAt liveIn (k + 3) u) &&
            (p == d || deadAt liveIn (k + 3) p) then
          some (.amode (.ld1x d b i imm))
        else none
      | none => none
    else none
  | .core (.addi u i imm), .core (.add p a1 a2), .core (.sb v p' 0) =>
    if p' == p then
      match matchAddComm a1 a2 u with
      | some b =>
        if u != b && u != v && p != v &&
            deadAt liveIn (k + 3) u && deadAt liveIn (k + 3) p then
          some (.amode (.st1x v b i imm))
        else none
      | none => none
    else none
  | .core (.andi t a imm), .opt (.cmpi o c t' imm0 _), br =>
    if imm0 == 0 then
      match matchZeroBr? br with
      | some (c', pos, tgt) =>
        if t' == t && c' == c && (o == 1 || o == 0) then
          let tgtOff := tgt.toNat - entry
          if deadBr liveIn (k + 3) tgtOff t && deadBr liveIn (k + 3) tgtOff c then
            some (.fbr (if pos == (o == 1) then .jtst a imm tgt else .jntst a imm tgt))
          else none
        else none
      | none => none
    else none
  | .core (.addi i i' imm), .opt (.cmp o c a b _), br =>
    if imm == 1 then
      match matchZeroBr? br with
      | some (c', pos, tgt) =>
        if i' == i && c' == c && c != i then
          let lim? :=
            if pos then
              if o == 2 && a == i then some b
              else if o == 4 && b == i then some a
              else none
            else
              if o == 5 && a == i then some b
              else if o == 3 && b == i then some a
              else none
          match lim? with
          | some lim =>
            if deadBr liveIn (k + 3) (tgt.toNat - entry) c then
              some (.fbr (.incjlt i lim tgt))
            else none
          | none => none
        else none
      | none => none
    else none
  | _, _, _ => none

/-- Match 2-instruction superinstruction windows (`ld1x`, `st1x`, `ld`, `sd`, `jtst`, `jntst`,
`beq`, `bne`, `bltu`, `bgeu`, `beqz`, `jeqi`, `jnei`, `jsgt8`, `jslt8`). -/
def tryMatch2Body (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option Instr :=
  match slice[k]!, slice[k + 1]! with
  | .core (.add p b i), .core (.lbu d p' 0) =>
    if p' == p && (p == d || deadAt liveIn (k + 2) p) then
      some (.amode (.ld1x d b i 0))
    else none
  | .core (.add p b i), .core (.sb v p' 0) =>
    if p' == p && p != v && deadAt liveIn (k + 2) p then
      some (.amode (.st1x v b i 0))
    else none
  | .core (.addi p b disp), .core (.ld d p' 0) =>
    if p' == p && (p == d || deadAt liveIn (k + 2) p) then
      some (.core (.ld d b disp))
    else none
  | .core (.addi p b disp), .core (.sd v p' 0) =>
    if p' == p && p != v && deadAt liveIn (k + 2) p then
      some (.core (.sd v b disp))
    else none
  | .core (.andi t a imm), br =>
    match matchZeroBr? br with
    | some (t', pos, tgt) =>
      if t' == t && deadBr liveIn (k + 2) (tgt.toNat - entry) t then
        some (.fbr (if pos then .jtst a imm tgt else .jntst a imm tgt))
      else none
    | none => none
  | .opt (.cmp o c a b _), br =>
    match matchZeroBr? br with
    | some (c', pos, tgt) =>
      if c' == c && deadBr liveIn (k + 2) (tgt.toNat - entry) c then
        if pos then
          match o with
          | 0 => some (.core (.beq a b tgt))
          | 1 => some (.core (.bne a b tgt))
          | 2 => some (.core (.bltu a b tgt))
          | 3 => some (.core (.bgeu b a tgt))
          | 4 => some (.core (.bltu b a tgt))
          | 5 => some (.core (.bgeu a b tgt))
          | _ => none
        else
          match o with
          | 0 => some (.core (.bne a b tgt))
          | 1 => some (.core (.beq a b tgt))
          | 2 => some (.core (.bgeu a b tgt))
          | 3 => some (.core (.bltu b a tgt))
          | 4 => some (.core (.bgeu b a tgt))
          | 5 => some (.core (.bltu a b tgt))
          | _ => none
      else none
    | none => none
  | .opt (.cmpi o c a imm w), br =>
    match matchZeroBr? br with
    | some (c', pos, tgt) =>
      if c' == c && deadBr liveIn (k + 2) (tgt.toNat - entry) c then
        if pos then
          if o == 0 then some (mkJeqiCanon a imm tgt)
          else if o == 1 then some (.fbr (.jnei a imm tgt))
          else if o == 3 && imm == 0 then some (.core (.beqz a tgt))
          else if o == 4 && imm == 0 then some (.fbr (.jnei a 0 tgt))
          else if ((o == 8 && imm == 0) || (o == 9 && imm == 1)) && w == .w8 then
            some (.fbr (.jsgt8 a tgt))
          else if o == 6 && imm == 0 && w == .w8 then some (.fbr (.jslt8 a tgt))
          else none
        else
          if o == 0 then some (.fbr (.jnei a imm tgt))
          else if o == 1 then some (mkJeqiCanon a imm tgt)
          else if o == 3 && imm == 0 then some (.fbr (.jnei a 0 tgt))
          else if o == 4 && imm == 0 then some (.core (.beqz a tgt))
          else if o == 9 && imm == 0 && w == .w8 then some (.fbr (.jslt8 a tgt))
          else none
      else none
    | none => none
  | _, _ => none

/-- Try matching a 4/3/2-instruction superinstruction at local offset `k`. -/
def tryMatch (slice : Array Instr) (liveIn : Array (Array Bool))
    (entry k : Nat) : Option (Nat × Instr) :=
  let m4 := if k + 4 < slice.size then (tryMatch4Body slice liveIn entry k).map (4, ·) else none
  match m4 with
  | some r => some r
  | none =>
    let m3 := if k + 3 < slice.size then (tryMatch3Body slice liveIn entry k).map (3, ·) else none
    match m3 with
    | some r => some r
    | none =>
      if k + 2 < slice.size then (tryMatch2Body slice liveIn entry k).map (2, ·) else none

/-- Check that none of `k + 1 .. k + len - 1` is a branch target. -/
def noInteriorTargets (targets : Array Bool) (k len : Nat) : Bool :=
  match len with
  | 0 | 1 => true
  | 2 => !(targets.getD (k + 1) true)
  | 3 => !(targets.getD (k + 1) true) && !(targets.getD (k + 2) true)
  | _ => !(targets.getD (k + 1) true) && !(targets.getD (k + 2) true) &&
    !(targets.getD (k + 3) true)

/-- Result of scanning and fusing a single function body (pre-target-remap). -/
structure FusedSlice where
  pre : Array Instr
  pcMap : Array Nat
  bounds : Array Bool
  didFuse : Bool

/-- Greedy peephole scanner across `slice`, preserving all branch targets. -/
def scanSlice (targets : Array Bool) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (entry : Nat) : FusedSlice :=
  let rec loop (k : Nat) (pre : Array Instr) (pcMap : Array Nat) (bounds : Array Bool)
      (didFuse : Bool) : FusedSlice :=
    if h : k < slice.size then
      let pcMap' := pcMap.setIfInBounds k pre.size
      let bounds' := bounds.setIfInBounds k true
      match tryMatch slice liveIn entry k with
      | some (len, fused) =>
        if hlen : 1 < len && k + len < slice.size && noInteriorTargets targets k len then
          have : 1 < len := by simp_all
          loop (k + len) (pre.push fused) pcMap' bounds' true
        else
          loop (k + 1) (pre.push slice[k]) pcMap' bounds' didFuse
      | none =>
        loop (k + 1) (pre.push slice[k]) pcMap' bounds' didFuse
    else
      ⟨pre, pcMap, bounds, didFuse⟩
    termination_by slice.size - k
    decreasing_by all_goals omega
  loop 0 #[] (Array.replicate slice.size 0) (Array.replicate slice.size false) false

/-- Untrusted per-function `fuseCore` step returning `(remappedSlice0, optMap, didFuse)`. -/
def fuseCoreFn0 (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array Instr × Array (Option Nat) × Bool :=
  let liveIn := computeLiveHints fns fn slice
  if !(checkFnLive fns fn slice liveIn) then
    (remapFnSlice slice fn.entry.toNat 0, idOptMap slice.size, false)
  else
    let targets := computeTargets fn.entry.toNat slice
    let fs := scanSlice targets slice liveIn fn.entry.toNat
    if !fs.didFuse then
      (remapFnSlice slice fn.entry.toNat 0, idOptMap slice.size, false)
    else
      let remapped0 := fs.pre.map (remapInstr fs.pcMap fn.entry.toNat 0)
      let optMap : Array (Option Nat) := Array.ofFn (n := slice.size) fun i =>
        if fs.bounds.getD i.1 false then some (fs.pcMap.getD i.1 0) else none
      (remapped0, optMap, true)

/-! ## 3. Stage 2: Untrusted `RB64.cleanProgJmps` CFG Threading, Inversion & Chain Layout -/

/-- Follow up to `min slice.size 64` unconditional local `.jmp` hops starting from `start`. -/
def chaseLocal (entry : Nat) (slice : Array Instr) (start : Nat) : Nat :=
  let rec go (fuel cur : Nat) : Nat :=
    match fuel with
    | 0 => cur
    | fuel' + 1 =>
      match slice[cur]? with
      | some (.core (.jmp tgt)) =>
        let tn := tgt.toNat
        if tn ≥ entry then
          let nxt := tn - entry
          if nxt < slice.size && nxt != cur && nxt != start then go fuel' nxt else cur
        else cur
      | _ => cur
  go (min slice.size 64) start

/-- Redirect every local jump/branch target in `slice` to the end of its `.jmp` chain. -/
def threadLocalJmps (entry : Nat) (slice : Array Instr) : Array Instr :=
  let n := slice.size
  slice.map fun ins =>
    match jmpTgtLocal? entry n ins with
    | some tOff => setInstrTgt ins (UInt32.ofNat (entry + chaseLocal entry slice tOff))
    | none => ins

/-- Mark which local instruction offsets have incoming edges (entry `0` or branch targets). -/
def computeHasIn (entry : Nat) (slice : Array Instr) : Array Bool :=
  let n := slice.size
  let init := (Array.replicate n false).setIfInBounds 0 true
  slice.foldl (fun acc ins =>
    match jmpTgtLocal? entry n ins with
    | some tOff => acc.setIfInBounds tOff true
    | none => acc) init

/-- Return `true` iff `ins` is a conditional branch that does not write any register or access
memory (so `ins` is a no-op when its target equals fallthrough `k + 1`). Excludes `.incjlt`,
`.jvgt`, and `.jvge`. -/
def isPureCondBr : Instr → Bool
  | .core (.beqz ..) | .core (.bnez ..) | .core (.beq ..)
  | .core (.bne ..) | .core (.bltu ..) | .core (.bgeu ..) => true
  | .fbr (.incjlt ..) | .fbr (.jvgt ..) | .fbr (.jvge ..) => false
  | .fbr _ => true
  | _ => false

/-- Return `true` iff `ins` is a straight-line non-trapping pure or load instruction with no
memory stores, calls, branches, or terminators (eligible for dead no-store block elimination). -/
def isNoStoreBlockInstr : Instr → Bool
  | .core c =>
    match c with
    | .sb .. | .sh .. | .sw .. | .sd ..
    | .udivt .. | .uremt .. | .sdivt .. | .sremt ..
    | .jmp _ | .beqz .. | .bnez .. | .beq .. | .bne .. | .bltu .. | .bgeu ..
    | .bcall .. | .bcallt .. | .bcalli .. | .bret _ | .trap => false
    | _ => true
  | .opt _ => true
  | .amode a =>
    match a with
    | .ld1x .. | .ld4x .. | .ld8x .. => true
    | .st1x .. | .st4x .. | .st8x .. => false
  | .fbr _ => false

/-- Check that `m` is not the elided `.jmp` second half of an inverted conditional pair. -/
def notInvSecond (invPair : Array Bool) (m : Nat) : Bool :=
  m == 0 || !(invPair.getD (m - 1) false)

/-- Untrusted CFG-step sanity check mirroring legacy `checkCfgStep` for exact heuristic parity. -/
def checkCfgStepRaw (fns : Array FnInfo) (fn : FnInfo) (slice out : Array Instr)
    (o2n : Array Nat) (reach invPair : Array Bool) (truncSt4 : Bool := false) : Bool :=
  let n := slice.size
  0 < n && 0 < out.size && out.size ≤ n &&
  o2n.size == n && reach.size == n && invPair.size == n &&
  reach.getD 0 false && o2n.getD 0 1 == 0 &&
  isTerm (out.getD (out.size - 1) .trap) &&
  wfRange out fns { fn with entry := 0, codeLen := UInt32.ofNat out.size } 0 out.size &&
  allBelow n fun k =>
    if !(reach.getD k false && notInvSecond invPair k) then true
    else
      let j := o2n.getD k out.size
      if !(j < out.size) then false
      else
        let ins := slice[k]!
        if invPair.getD k false then
          k + 2 < n && !(invPair.getD (k + 1) false) &&
          j + 1 < out.size && reach.getD (k + 2) false &&
          o2n.getD (k + 2) out.size == j + 1 &&
          jmpTgtLocal? 0 n ins == some (k + 2) &&
          match slice[k + 1]! with
          | .core (.jmp tgtE) =>
            let eOff := tgtE.toNat
            eOff < n && eOff != k + 1 && reach.getD eOff false &&
            notInvSecond invPair eOff &&
            let eNew := o2n.getD eOff out.size
            eNew < out.size &&
            match invertCond? ins (UInt32.ofNat eNew) with
            | some inv => out[j]! == inv
            | none => false
          | _ => false
        else
          let isDroppedJmp :=
            match ins with
            | .core (.jmp tgt) =>
              k + 1 < n && tgt.toNat == k + 1 &&
              reach.getD (k + 1) false && o2n.getD (k + 1) out.size == j
            | _ =>
              truncSt4 && isPureCondBr ins && k + 1 < n &&
              jmpTgtLocal? 0 n ins == some (k + 1) &&
              reach.getD (k + 1) false && o2n.getD (k + 1) out.size == j
          if isDroppedJmp then true
          else
            let tgtOk :=
              match jmpTgtLocal? 0 n ins with
              | some tOff =>
                tOff < n && reach.getD tOff false &&
                notInvSecond invPair tOff && o2n.getD tOff out.size < out.size
              | none => true
            let fallOk :=
              if isTerm ins then true
              else k + 1 < n && reach.getD (k + 1) false &&
                j + 1 < out.size && o2n.getD (k + 1) out.size == j + 1
            out[j]! == remapLocal o2n 0 ins && tgtOk && fallOk

/-- Untrusted peephole jump cleanup on a `0`-based slice returning
`(out, o2n, invPair, didDropCondBr)`. -/
def peepholeJmpCleanup0Raw (slice : Array Instr) (truncSt4 : Bool := false) :
    Array Instr × Array Nat × Array Bool × Bool :=
  let n := slice.size
  let hasIn := computeHasIn 0 slice
  let rec go (k : Nat) (kept : Array Instr) (o2n : Array Nat) (invP : Array Bool)
      (didDropCond : Bool) : Array Instr × Array Nat × Array Bool × Bool :=
    if hk : k < slice.size then
      let ins := slice[k]
      match ins with
      | .core (.jmp tgt) =>
        if tgt.toNat == k + 1 && k + 1 < slice.size then
          go (k + 1) kept (o2n.setIfInBounds k kept.size) invP didDropCond
        else
          go (k + 1) (kept.push ins) (o2n.setIfInBounds k kept.size) invP didDropCond
      | _ =>
        if truncSt4 && isPureCondBr ins && k + 1 < slice.size &&
            jmpTgtLocal? 0 slice.size ins == some (k + 1) then
          go (k + 1) kept (o2n.setIfInBounds k kept.size) invP true
        else
          let fallback := fun () =>
            go (k + 1) (kept.push ins) (o2n.setIfInBounds k kept.size) invP didDropCond
          if hk2 : k + 2 < slice.size then
            match jmpTgtLocal? 0 slice.size ins with
            | some tOff =>
              if tOff == k + 2 && !(hasIn.getD (k + 1) true) then
                match slice[k + 1] with
                | .core (.jmp tgtE) =>
                  let eOff := tgtE.toNat
                  if eOff < slice.size && eOff != k + 1 then
                    match invertCond? ins tgtE with
                    | some inv =>
                      let idx := kept.size
                      let o2n' := (o2n.setIfInBounds k idx).setIfInBounds (k + 1) (idx + 1)
                      let invP' := invP.setIfInBounds k true
                      go (k + 2) (kept.push inv) o2n' invP' didDropCond
                    | none => fallback ()
                  else fallback ()
                | _ => fallback ()
              else fallback ()
            | none => fallback ()
          else fallback ()
    else
      (kept, o2n, invP, didDropCond)
    termination_by slice.size - k
  let (kept, o2n, invP, didDropCond) :=
    go 0 (Array.mkEmpty n) (Array.replicate n 0) (Array.replicate n false) false
  (kept.map (remapLocal o2n 0), o2n, invP, didDropCond)

/-- Apply peephole jump cleanup with map tracking, returning `(out, mp, didDropCondBr)`. -/
def peepholeJmpCleanupMapped (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (truncSt4 : Bool := false) : Array Instr × Array (Option Nat) × Bool :=
  let n := slice.size
  if n ≤ 1 then (slice, idOptMap n, false)
  else
    let (out, o2n, invP, didDropCond) := peepholeJmpCleanup0Raw slice truncSt4
    let reach := Array.replicate n true
    if checkCfgStepRaw fns fn slice out o2n reach invP truncSt4 then
      let mp : Array (Option Nat) := Array.ofFn (n := n) fun i =>
        if notInvSecond invP i.1 then some (o2n.getD i.1 0) else none
      (out, mp, didDropCond)
    else
      (slice, idOptMap n, false)

/-- BFS reachability across basic blocks starting from block `0` in a `0`-based slice. -/
def bfsReachable0 (n numB : Nat) (slice : Array Instr)
    (blockEnds blockOf : Array Nat) : Array Bool :=
  let rec go (fuel head : Nat) (q : Array Nat) (reach : Array Bool) : Array Bool :=
    match fuel with
    | 0 => reach
    | fuel' + 1 =>
      if h : head < q.size then
        let b := q[head]
        let e := blockEnds.getD b n
        let last := slice.getD (e - 1) .trap
        let (q1, r1) :=
          if !(isTerm last) && e < n then
            let fb := blockOf.getD e 0
            if !(reach.getD fb false) then (q.push fb, reach.setIfInBounds fb true)
            else (q, reach)
          else (q, reach)
        let (q2, r2) :=
          match jmpTgtLocal? 0 n last with
          | some tOff =>
            let tb := blockOf.getD tOff 0
            if !(r1.getD tb false) then (q1.push tb, r1.setIfInBounds tb true)
            else (q1, r1)
          | none => (q1, r1)
        go fuel' (head + 1) q2 r2
      else reach
  go numB 0 #[0] ((Array.replicate numB false).setIfInBounds 0 true)

/-- Follow fallthrough-chain edges starting at block `start`. -/
def walkFallChain (numB : Nat) (fallNext : Array (Option Nat)) (start : Nat) : Array Nat :=
  let rec go (fuel cur : Nat) (acc : Array Nat) : Array Nat :=
    let acc' := acc.push cur
    match fuel with
    | 0 => acc'
    | fuel' + 1 =>
      match fallNext.getD cur none with
      | some nxt => if nxt != cur && nxt != start then go fuel' nxt acc' else acc'
      | none => acc'
  go numB start #[]

/-- Find the next unplaced chain index starting from `start`. -/
def findNextUnplaced (placed : Array Bool) (start : Nat) : Nat × Nat :=
  let rec go (i : Nat) : Nat :=
    if hi : i < placed.size then
      if !(placed[i]) then i else go (i + 1)
    else 0
    termination_by placed.size - i
  let res := go start
  (res, res + 1)

/-- Partition `0`-based `slice` into basic blocks `(blockStarts, blockEnds, blockOf)`. -/
def computeBlocks0 (slice : Array Instr) : Array Nat × Array Nat × Array Nat :=
  let n := slice.size
  let isLeader := Id.run do
    let mut ld := (Array.replicate n false).setIfInBounds 0 true
    for k in [0:n] do
      let ins := slice.getD k .trap
      match jmpTgtLocal? 0 n ins with
      | some tOff => ld := ld.setIfInBounds tOff true
      | none => pure ()
      if (isTerm ins || isCondBr ins) && k + 1 < n then
        ld := ld.setIfInBounds (k + 1) true
    return ld
  Id.run do
    let mut starts : Array Nat := #[]
    let mut ends : Array Nat := #[]
    let mut bOf : Array Nat := Array.replicate n 0
    let mut curStart := 0
    for k in [0:n] do
      if k > 0 && isLeader.getD k false then
        starts := starts.push curStart
        ends := ends.push k
        curStart := k
      bOf := bOf.setIfInBounds k starts.size
    starts := starts.push curStart
    ends := ends.push n
    return (starts, ends, bOf)

/-- Order fallthrough chains greedily to maximize consecutive jumps and invertible pairs. -/
def chooseChainOrder0 (slice : Array Instr) (blockStarts blockEnds blockOf : Array Nat)
    (chains : Array (Array Nat)) (chainIdxOfHead : Array (Option Nat)) : Array Nat :=
  let n := slice.size
  let numC := chains.size
  let hasIn := computeHasIn 0 slice
  Id.run do
    let mut placed := (Array.replicate numC false).setIfInBounds 0 true
    let mut ord : Array Nat := #[0]
    let mut curC := 0
    let mut scanIdx := 1
    for _ in [1:numC] do
      let ch := chains.getD curC #[]
      let lastB := ch.getD (ch.size - 1) 0
      let s := blockStarts.getD lastB 0
      let e := blockEnds.getD lastB n
      let last := slice.getD (e - 1) .trap
      let pref1? : Option Nat :=
        if isUncondJmp last then
          match jmpTgtLocal? 0 n last with
          | some tOff =>
            match chainIdxOfHead.getD (blockOf.getD tOff 0) none with
            | some nextC => if !(placed.getD nextC false) then some nextC else none
            | none => none
          | none => none
        else none
      let pref? : Option Nat :=
        match pref1? with
        | some c => some c
        | none =>
          if ch.size ≥ 2 && s + 1 == e && s > 0 && isUncondJmp last then
            let condIns := slice.getD (s - 1) .trap
            if isCondBr condIns && !(hasIn.getD s true) &&
                (invertCond? condIns 0).isSome then
              match jmpTgtLocal? 0 n condIns, jmpTgtLocal? 0 n last with
              | some tOff, some eOff =>
                if eOff != s then
                  match chainIdxOfHead.getD (blockOf.getD tOff 0) none with
                  | some tC => if !(placed.getD tC false) then some tC else none
                  | none => none
                else none
              | _, _ => none
            else none
          else none
      let (nextC, scanNext) :=
        match pref? with
        | some c => (c, scanIdx)
        | none => findNextUnplaced placed scanIdx
      placed := placed.setIfInBounds nextC true
      ord := ord.push nextC
      curC := nextC
      scanIdx := scanNext
    return ord

/-- Untrusted dead-block pruning and greedy fallthrough-chain layout on a `0`-based slice. -/
def pruneAndChainLayout0Raw (slice : Array Instr) : Array Instr × Array Nat × Array Bool :=
  let n := slice.size
  let (blockStarts, blockEnds, blockOf) := computeBlocks0 slice
  let numB := blockStarts.size
  let reachable := bfsReachable0 n numB slice blockEnds blockOf
  let (fallNext, hasFallPred) := Id.run do
    let mut fn : Array (Option Nat) := Array.replicate numB none
    let mut hfp : Array Bool := Array.replicate numB false
    for b in [0:numB] do
      if reachable.getD b false then
        let e := blockEnds.getD b n
        let last := slice.getD (e - 1) .trap
        if !(isTerm last) && e < n then
          let fb := blockOf.getD e 0
          if reachable.getD fb false && fb != b then
            fn := fn.setIfInBounds b (some fb)
            hfp := hfp.setIfInBounds fb true
    return (fn, hfp)
  let (chains, chainIdxOfHead) := Id.run do
    let mut chs : Array (Array Nat) := #[]
    let mut headMap : Array (Option Nat) := Array.replicate numB none
    for b in [0:numB] do
      if reachable.getD b false && !(hasFallPred.getD b false) then
        headMap := headMap.setIfInBounds b (some chs.size)
        chs := chs.push (walkFallChain numB fallNext b)
    return (chs, headMap)
  if chains.size == 0 then
    (slice, Array.ofFn (fun i : Fin n => i.1), Array.replicate n true)
  else
    let order := chooseChainOrder0 slice blockStarts blockEnds blockOf chains chainIdxOfHead
    let (out0, o2n, rInst) := Id.run do
      let mut acc : Array Instr := Array.mkEmpty n
      let mut o2n : Array Nat := Array.replicate n 0
      let mut rInst : Array Bool := Array.replicate n false
      for cIdx in order do
        let ch := chains.getD cIdx #[]
        for b in ch do
          let s := blockStarts.getD b 0
          let e := blockEnds.getD b n
          for k in [s:e] do
            rInst := rInst.setIfInBounds k true
            o2n := o2n.setIfInBounds k acc.size
            acc := acc.push (slice.getD k .trap)
      return (acc, o2n, rInst)
    (out0.map (remapLocal o2n 0), o2n, rInst)

/-- Apply dead-block pruning & chain layout with map tracking. -/
def pruneAndChainLayoutMapped (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array Instr × Array (Option Nat) :=
  let n := slice.size
  if n ≤ 1 then (slice, idOptMap n)
  else
    let (out, o2n, rInst) := pruneAndChainLayout0Raw slice
    let invP := Array.replicate n false
    if checkCfgStepRaw fns fn slice out o2n rInst invP then
      let mp : Array (Option Nat) := Array.ofFn (n := n) fun i =>
        if rInst.getD i.1 false then some (o2n.getD i.1 0) else none
      (out, mp)
    else
      (slice, idOptMap n)

/-- Eliminate non-entry basic blocks `[s, e)` consisting purely of dead loads / non-trapping pure
ops whose sole exit target is `joinOff ∉ [s, e)` and whose defined slots are all dead at `joinOff`
(e.g. dead C0 prefetch-guard arms in `kissat_search_propagate`). -/
def elimDeadNoStoreBlocks0Mapped (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array Instr × Array (Option Nat) × Bool :=
  let n := slice.size
  if n ≤ 1 then (slice, idOptMap n, false)
  else
    let fn0 : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat n }
    let liveBits := computeLiveHintsBits fns fn0 slice
    let (blockStarts, blockEnds, blockOf) := computeBlocks0 slice
    let numB := blockStarts.size
    let dropJoin : Array (Option Nat) := Id.run do
      let mut dj : Array (Option Nat) := Array.replicate numB none
      for b in [1:numB] do
        let s := blockStarts.getD b 0
        let e := blockEnds.getD b n
        if s > 0 && s < e then
          let mut prefixOk := true
          for k in [s : e - 1] do
            if !(isNoStoreBlockInstr (slice.getD k .trap)) then
              prefixOk := false
          if prefixOk then
            let last := slice.getD (e - 1) .trap
            let joinOff? : Option Nat :=
              if e ≥ n then none
              else if isNoStoreBlockInstr last then some e
              else
                match last with
                | .core (.jmp tgt) => if tgt.toNat == e then some e else none
                | _ => none
            match joinOff? with
            | none => pure ()
            | some joinOff =>
              let joinLive := liveBits.getD joinOff #[]
              let mut defsDead := true
              for k in [s : e] do
                let ins := slice.getD k .trap
                match instrDef0? ins with
                | some d0 =>
                  if liveBitGet joinLive d0.toNat then defsDead := false
                | none => pure ()
                match instrDef1? ins with
                | some d1 =>
                  if liveBitGet joinLive d1.toNat then defsDead := false
                | none => pure ()
              if defsDead then
                dj := dj.setIfInBounds b (some joinOff)
      return dj
    let resolvedDrop : Array (Option Nat) := Id.run do
      let mut rd : Array (Option Nat) := Array.replicate numB none
      for b in [1:numB] do
        match dropJoin.getD b none with
        | none => pure ()
        | some j0 =>
          let mut cur := j0
          let mut fin? : Option Nat := none
          for _ in [:numB] do
            if fin?.isNone then
              let jb := blockOf.getD cur 0
              if blockStarts.getD jb 0 == cur then
                match dropJoin.getD jb none with
                | some nxt => cur := nxt
                | none => fin? := some cur
              else
                fin? := some cur
          rd := rd.setIfInBounds b fin?
      return rd
    if !(resolvedDrop.any Option.isSome) then
      (slice, idOptMap n, false)
    else
      let (kept, pm0) := Id.run do
        let mut acc : Array Instr := Array.mkEmpty n
        let mut pm : Array Nat := Array.replicate n 0
        for b in [0:numB] do
          if (resolvedDrop.getD b none).isNone then
            let s := blockStarts.getD b 0
            let e := blockEnds.getD b n
            for k in [s:e] do
              pm := pm.setIfInBounds k acc.size
              acc := acc.push (slice.getD k .trap)
        return (acc, pm)
      let pm := Id.run do
        let mut p := pm0
        for b in [1:numB] do
          match resolvedDrop.getD b none with
          | none => pure ()
          | some finOff =>
            let dstJ := pm0.getD finOff 0
            let s := blockStarts.getD b 0
            let e := blockEnds.getD b n
            for k in [s:e] do
              p := p.setIfInBounds k dstJ
        return p
      if kept.size == 0 || !isTerm (kept.getD (kept.size - 1) .trap) then
        (slice, idOptMap n, false)
      else
        let out := kept.map (remapInstr pm 0 0)
        let fnOut : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat out.size }
        if !(wfRange out fns fnOut 0 out.size) then
          (slice, idOptMap n, false)
        else
          let mp : Array (Option Nat) := Array.ofFn (n := n) fun i => some (pm.getD i.1 0)
          (out, mp, true)

/-- Pure single-def instructions that emit zero `SymEvent`s and can be dropped when dead after
Stage-2 dead-diamond elimination (so dead guard arithmetic vanishes before `protFn P2`). -/
def isStage2ElimPure : Instr → Option Slot
  | .core (.add d ..) | .core (.addzw d ..)
  | .core (.addi d ..) | .core (.addizw d ..)
  | .core (.slli d ..) | .core (.sllizw d ..)
  | .core (.zextw d _) | .core (.andi d _ _)
  | .core (.mov d _) => some d
  | _ => none

/-- Single round of Stage-2 dead pure-instruction cleanup on a `0`-based slice. -/
def elimDeadPureStage2Once (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array Instr × Array (Option Nat) × Bool :=
  let n := slice.size
  let fn0 : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat n }
  let liveBits := computeLiveHintsBits fns fn0 slice
  let (kept, pm, didDrop) := Id.run do
    let mut out : Array Instr := Array.mkEmpty n
    let mut p : Array Nat := Array.replicate n 0
    let mut chg := false
    for k in [:n] do
      let ins := slice.getD k .trap
      p := p.setIfInBounds k out.size
      let drop :=
        match isStage2ElimPure ins with
        | some d => k + 1 < n && !(liveBitGet (liveBits.getD (k + 1) #[]) d.toNat)
        | none => false
      if drop then chg := true else out := out.push ins
    return (out, p, chg)
  if !didDrop || kept.size == 0 || !isTerm (kept.getD (kept.size - 1) .trap) then
    (slice, idOptMap n, false)
  else
    let out := kept.map (remapInstr pm 0 0)
    let fnOut : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat out.size }
    if !(wfRange out fns fnOut 0 out.size) then
      (slice, idOptMap n, false)
    else
      (out, Array.ofFn (n := n) (fun i => some (pm.getD i.1 0)), true)

/-- Up to 3 rounds of Stage-2 dead pure-instruction cleanup after a dead diamond collapses. -/
def elimDeadPureStage2Mapped (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Array Instr × Array (Option Nat) :=
  let (s1, m1, d1) := elimDeadPureStage2Once fns fn slice
  if !d1 then (s1, m1)
  else
    let (s2, m2, d2) := elimDeadPureStage2Once fns fn s1
    let m12 := composeOptMap m1 m2
    if !d2 then (s2, m12)
    else
      let (s3, m3, _) := elimDeadPureStage2Once fns fn s2
      (s3, composeOptMap m12 m3)

/-- Single CFG jump-cleanup round on a `0`-based function slice with map tracking. -/
def cleanFnOnce0Mapped (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (truncSt4 : Bool := false) : Array Instr × Array (Option Nat) × Bool :=
  if slice.size ≤ 1 then (slice, idOptMap slice.size, false)
  else if !truncSt4 then
    let s1 := threadLocalJmps 0 slice
    let (s2, m2, _) := peepholeJmpCleanupMapped fns fn s1 false
    let (s3, m3) := pruneAndChainLayoutMapped fns fn s2
    let s4 := threadLocalJmps 0 s3
    let (s5, m5, _) := peepholeJmpCleanupMapped fns fn s4 false
    (s5, composeOptMap (composeOptMap m2 m3) m5, false)
  else
    let s1 := threadLocalJmps 0 slice
    let (s2, m2, _) := peepholeJmpCleanupMapped fns fn s1 false
    let (s2b, m2b, db1) := elimDeadNoStoreBlocks0Mapped fns fn s2
    let (s3, m3) := pruneAndChainLayoutMapped fns fn s2b
    let s4 := threadLocalJmps 0 s3
    let (s5, m5, dc5) := peepholeJmpCleanupMapped fns fn s4 db1
    let (s6, m6, db2) := elimDeadNoStoreBlocks0Mapped fns fn s5
    let (s7, m7, dc7) :=
      if db2 then peepholeJmpCleanupMapped fns fn (threadLocalJmps 0 s6) true
      else (s6, idOptMap s6.size, false)
    let mp :=
      composeOptMap
        (composeOptMap (composeOptMap (composeOptMap (composeOptMap m2 m2b) m3) m5) m6) m7
    (s7, mp, db1 || dc5 || db2 || dc7)

/-- Two CFG jump-cleanup rounds on a `0`-based function slice with map tracking. -/
def cleanFnSlice0Mapped (fns : Array FnInfo) (fn : FnInfo) (s0 : Array Instr)
    (truncSt4 : Bool := false) : Array Instr × Array (Option Nat) :=
  let (s1, m1, d1) := cleanFnOnce0Mapped fns fn s0 truncSt4
  if s1.size ≤ 1 then (s1, m1)
  else
    let (s2, m2, d2) := cleanFnOnce0Mapped fns fn s1 truncSt4
    let m12 := composeOptMap m1 m2
    if truncSt4 && (d1 || d2) then
      let (s3, m3) := elimDeadPureStage2Mapped fns fn s2
      (s3, composeOptMap m12 m3)
    else
      (s2, m12)

/-! ## 4. Stage 3: Untrusted `RB64.fuseAmode` + `FUSEAMODE-BIGNUM-GUARD` + `FUSEAMODE-TRUNC-ST4` -/

/-- Block-local symbolic address expression tracked per slot by `fuseAmode`. -/
inductive AddrExpr where
  | scaled (idx : Slot) (scale : UInt8) (disp : UInt64)
  | disp (base : Slot) (off : UInt64)
  | baseIdx (base idx : Slot) (scale : UInt8) (off : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Check that every slot in `e` is `< ns` and its shift scale is valid. -/
def AddrExpr.valid (ns : Nat) : AddrExpr → Bool
  | .scaled i sh _ => decide (i.toNat < ns) && (sh == 2 || sh == 3)
  | .disp b _ => decide (b.toNat < ns)
  | .baseIdx b i sh _ =>
    decide (b.toNat < ns) && decide (i.toNat < ns) && (sh == 0 || sh == 2 || sh == 3)

/-- Check whether `e` references slot index `v`. -/
def AddrExpr.usesSlot (v : Nat) : AddrExpr → Bool
  | .scaled i _ _ => v == i.toNat
  | .disp b _ => v == b.toNat
  | .baseIdx b i _ _ => v == b.toNat || v == i.toNat

/-- True iff `ins` ends a straight-line basic block (branch, jump, call, ret, trap). -/
def isAmodeBarrier (ins : Instr) : Bool :=
  ins.isTerminator || ins.tgt?.isSome ||
    (instrCallInfo? ins).isSome || (instrCallTableInfo? ins).isSome ||
    (instrCallIndInfo? ins).isSome

/-- Invalidate all entries in `env` affected by the destination slot(s) of a non-barrier `ins`. -/
def killAmodeDefs (fns : Array FnInfo) (env : Array (Option AddrExpr)) (ins : Instr) :
    Array (Option AddrExpr) :=
  env.mapIdx fun r oe =>
    if isDefSlot fns ins r then none
    else match oe with
      | none => none
      | some (.scaled i _ _) => if isDefSlot fns ins i.toNat then none else oe
      | some (.disp b _) => if isDefSlot fns ins b.toNat then none else oe
      | some (.baseIdx b i _ _) =>
        if isDefSlot fns ins b.toNat || isDefSlot fns ins i.toNat then none else oe

/-- Compute any new symbolic address binding produced by `ins` from pre-state `env`. -/
def amodeNewDef? (env : Array (Option AddrExpr)) (ins : Instr) : Option (Slot × AddrExpr) :=
  match ins with
  | .core (.mov d a) =>
    match env.getD a.toNat none with
    | some e => some (d, e)
    | none => none
  | .core (.slli d a amt) =>
    if amt == 2 || amt == 3 then
      match env.getD a.toNat none with
      | some (.disp b off) => some (d, .scaled b amt (off <<< amt.toUInt64))
      | _ => some (d, .scaled a amt 0)
    else none
  | .core (.addi d a imm) =>
    match env.getD a.toNat none with
    | some (.disp b off) => some (d, .disp b (off + imm))
    | some (.scaled i sh off) => some (d, .scaled i sh (off + imm))
    | some (.baseIdx b i sh off) => some (d, .baseIdx b i sh (off + imm))
    | none => some (d, .disp a imm)
  | .core (.add d a b) =>
    match env.getD a.toNat none, env.getD b.toNat none with
    | some (.disp base off1), some (.scaled i sh off2) =>
      some (d, .baseIdx base i sh (off1 + off2))
    | some (.scaled i sh off2), some (.disp base off1) =>
      some (d, .baseIdx base i sh (off1 + off2))
    | _, some (.scaled i sh off) => some (d, .baseIdx a i sh off)
    | some (.scaled i sh off), _ => some (d, .baseIdx b i sh off)
    | some (.disp base1 off1), some (.disp base2 off2) =>
      some (d, .baseIdx base1 base2 0 (off1 + off2))
    | some (.disp base off), _ => some (d, .baseIdx base b 0 off)
    | _, some (.disp base off) => some (d, .baseIdx base a 0 off)
    | _, _ => some (d, .baseIdx a b 0 0)
  | _ => none

/-- Advance symbolic address environment `env` across `ins` (clearing at barriers). -/
def amodeStepEnv (fns : Array FnInfo) (ns : Nat) (env : Array (Option AddrExpr))
    (ins : Instr) : Array (Option AddrExpr) :=
  if isAmodeBarrier ins then
    Array.replicate ns none
  else
    let nd := amodeNewDef? env ins
    let env1 := killAmodeDefs fns env ins
    match nd with
    | some (d, e) =>
      if d.toNat < ns && e.valid ns && !e.usesSlot d.toNat then
        env1.setIfInBounds d.toNat (some e)
      else env1
    | none => env1

/-- Check slot fits in packed 1-byte register operand (`< 256`). -/
@[inline] def amodeRegOk (s : Slot) : Bool := s.toNat < 256

/-- Check unsigned displacement fits in packed 32-bit immediate (`≤ 0xffffffff`). -/
@[inline] def amodeDispOk (off : UInt64) : Bool := off ≤ 0xffffffff

/-- Attempt to fold a memory instruction `ins` using symbolic address environment `env`. -/
def foldInstrWithEnv (env : Array (Option AddrExpr)) (ins : Instr) : Option Instr :=
  match ins with
  | .core (.ld d p off0) =>
    if amodeRegOk d then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then
          some (.amode (.ld8x d b i tot))
        else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.core (.ld d b tot)) else none
      | _ => none
    else none
  | .core (.sd v p off0) =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 3 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then
          some (.amode (.st8x v b i tot))
        else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.core (.sd v b tot)) else none
      | _ => none
    else none
  | .core (.lwu d p off0) =>
    if amodeRegOk d then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then
          some (.amode (.ld4x d b i tot))
        else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.core (.lwu d b tot)) else none
      | _ => none
    else none
  | .core (.sw v p off0) =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 2 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then
          some (.amode (.st4x v b i tot))
        else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.core (.sw v b tot)) else none
      | _ => none
    else none
  | .core (.lbu d p off0) =>
    if amodeRegOk d then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then
          some (.amode (.ld1x d b i tot))
        else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.core (.lbu d b tot)) else none
      | _ => none
    else none
  | .core (.sb v p off0) =>
    if amodeRegOk v then
      match env.getD p.toNat none with
      | some (.baseIdx b i 0 off) =>
        let tot := off + off0
        if amodeRegOk b && amodeRegOk i && amodeDispOk tot then
          some (.amode (.st1x v b i tot))
        else none
      | some (.disp b off) =>
        let tot := off + off0
        if amodeRegOk b && amodeDispOk tot then some (.core (.sb v b tot)) else none
      | _ => none
    else none
  | _ => none

/-- Fold an `AddrExpr.disp` binding on the index operand of an indexed `AmodeOp`. -/
def foldIndexedIdxWithEnv (env : Array (Option AddrExpr)) (ins : Instr) : Option Instr :=
  match ins with
  | .amode (.ld8x d b i off0) =>
    if amodeRegOk d && amodeRegOk b then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := (offI <<< 3) + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.amode (.ld8x d b i0 tot)) else none
      | _ => none
    else none
  | .amode (.st8x v b i off0) =>
    if amodeRegOk v && amodeRegOk b then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := (offI <<< 3) + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.amode (.st8x v b i0 tot)) else none
      | _ => none
    else none
  | .amode (.ld4x d b i off0) =>
    if amodeRegOk d && amodeRegOk b then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := (offI <<< 2) + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.amode (.ld4x d b i0 tot)) else none
      | _ => none
    else none
  | .amode (.st4x v b i off0) =>
    if amodeRegOk v && amodeRegOk b then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := (offI <<< 2) + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.amode (.st4x v b i0 tot)) else none
      | _ => none
    else none
  | .amode (.ld1x d b i off0) =>
    if amodeRegOk d && amodeRegOk b then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := offI + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.amode (.ld1x d b i0 tot)) else none
      | _ => none
    else none
  | .amode (.st1x v b i off0) =>
    if amodeRegOk v && amodeRegOk b then
      match env.getD i.toNat none with
      | some (.disp i0 offI) =>
        let tot := offI + off0
        if amodeRegOk i0 && amodeDispOk tot then some (.amode (.st1x v b i0 tot)) else none
      | _ => none
    else none
  | _ => none

/-- Fold an `AddrExpr.disp` binding on the base operand of an indexed `AmodeOp`. -/
def foldIndexedBaseWithEnv (env : Array (Option AddrExpr)) (ins : Instr) : Option Instr :=
  match ins with
  | .amode (.ld8x d b i off0) =>
    if amodeRegOk d && amodeRegOk i then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.amode (.ld8x d b0 i tot)) else none
      | _ => none
    else none
  | .amode (.st8x v b i off0) =>
    if amodeRegOk v && amodeRegOk i then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.amode (.st8x v b0 i tot)) else none
      | _ => none
    else none
  | .amode (.ld4x d b i off0) =>
    if amodeRegOk d && amodeRegOk i then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.amode (.ld4x d b0 i tot)) else none
      | _ => none
    else none
  | .amode (.st4x v b i off0) =>
    if amodeRegOk v && amodeRegOk i then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.amode (.st4x v b0 i tot)) else none
      | _ => none
    else none
  | .amode (.ld1x d b i off0) =>
    if amodeRegOk d && amodeRegOk i then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.amode (.ld1x d b0 i tot)) else none
      | _ => none
    else none
  | .amode (.st1x v b i off0) =>
    if amodeRegOk v && amodeRegOk i then
      match env.getD b.toNat none with
      | some (.disp b0 offB) =>
        let tot := offB + off0
        if amodeRegOk b0 && amodeDispOk tot then some (.amode (.st1x v b0 i tot)) else none
      | _ => none
    else none
  | _ => none

/-- Extract the index register of an indexed `AmodeOp`. -/
def indexedIdxSlot? : Instr → Option Slot
  | .amode (.ld8x _ _ i _) | .amode (.st8x _ _ i _)
  | .amode (.ld4x _ _ i _) | .amode (.st4x _ _ i _)
  | .amode (.ld1x _ _ i _) | .amode (.st1x _ _ i _) => some i
  | _ => none

/-- Extract the base register of an indexed `AmodeOp`. -/
def indexedBaseSlot? : Instr → Option Slot
  | .amode (.ld8x _ b _ _) | .amode (.st8x _ b _ _)
  | .amode (.ld4x _ b _ _) | .amode (.st4x _ b _ _)
  | .amode (.ld1x _ b _ _) | .amode (.st1x _ b _ _) => some b
  | _ => none

/-- Compute pre-state symbolic address environments for all offsets in `slice`. -/
def computeAmodeEnvs (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (targets : Array Bool) : Array (Array (Option AddrExpr)) :=
  let ns := fn.numSlots.toNat
  let rec go (k : Nat) (env : Array (Option AddrExpr))
      (acc : Array (Array (Option AddrExpr))) : Array (Array (Option AddrExpr)) :=
    if hk : k < slice.size then
      let envIn := if k == 0 || targets.getD k false then Array.replicate ns none else env
      let envNext := amodeStepEnv fns ns envIn slice[k]
      go (k + 1) envNext (acc.push envIn)
    else acc
    termination_by slice.size - k
  go 0 (Array.replicate ns none) (Array.mkEmpty slice.size)

/-- Extract the address register read by a foldable load/store instruction. -/
def memAddrSlot? : Instr → Option Slot
  | .core (.ld _ p _) | .core (.sd _ p _)
  | .core (.lwu _ p _) | .core (.sw _ p _)
  | .core (.lbu _ p _) | .core (.sb _ p _) => some p
  | _ => none

/-- Check whether a folded address-mode instruction packs inline into `Pack64`.
Mirrors `PR-R67-1`: admits all 12 flat packed address-mode encodings unconditionally
(`ld8x`/`st8x`/`ld4x`/`st4x`/`ld1x`/`st1x` and displaced `ld`/`sd`/`lwu`/`sw`/`lbu`/`sb`). -/
def isPrimaryPackableAmode (_truncSt4 : Bool) : Instr → Bool
  | .amode (.ld8x d b i disp) | .amode (.st8x d b i disp)
  | .amode (.ld4x d b i disp) | .amode (.st4x d b i disp)
  | .amode (.ld1x d b i disp) | .amode (.st1x d b i disp) =>
    amodeRegOk d && amodeRegOk b && amodeRegOk i && amodeDispOk disp
  | .core (.ld d b disp) | .core (.sd d b disp)
  | .core (.lwu d b disp) | .core (.sw d b disp)
  | .core (.lbu d b disp) | .core (.sb d b disp) =>
    amodeRegOk d && amodeRegOk b && amodeDispOk disp
  | _ => false

/-- `FUSEAMODE-BIGNUM-GUARD`: True iff `slice[k0..k0+2]` forms a non-target `op 60`
(`add + ld + subb`) single-dispatch chained superop. -/
def isOp60SuperAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  k0 + 2 < slice.size && !(targets.getD (k0 + 1) false) && !(targets.getD (k0 + 2) false) &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .core (.add d1 a1 a2), .core (.ld d2 p 0), .core (.subb s1 s2 a b c) =>
      amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 &&
        amodeRegOk d2 && amodeRegOk s1 && amodeRegOk s2 &&
        amodeRegOk a && amodeRegOk b && amodeRegOk c &&
        d1 == p && d2 == a && d2 != b && d2 != c && d1 != b && d1 != c
    | _, _, _ => false

/-- `FUSEAMODE-BIGNUM-GUARD`: Syntactic check for a non-target `op 38` (`add + ld + sd`) triple. -/
def isOp38ShapeAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  k0 + 3 < slice.size && !(targets.getD (k0 + 1) false) && !(targets.getD (k0 + 2) false) &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .core (.add d1 a1 a2), .core (.ld d2 p 0), .core (.sd v dst 0) =>
      amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 &&
        amodeRegOk d2 && amodeRegOk v && amodeRegOk dst &&
        d1 == p && d2 == v && d2 != dst && d1 != dst
    | _, _, _ => false

/-- `FUSEAMODE-BIGNUM-GUARD`: Exact `skipDead = 3` liveness check for `op 38`. -/
def isOp38SuperAt (slice : Array Instr) (targets : Array Bool)
    (origLive : Array (Array UInt64)) (k0 : Nat) : Bool :=
  isOp38ShapeAt slice targets k0 &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap with
    | .core (.add d1 ..), .core (.ld d2 _ 0) =>
      !(liveBitGet (origLive.getD (k0 + 3) #[]) d1.toNat) &&
        !(liveBitGet (origLive.getD (k0 + 3) #[]) d2.toNat)
    | _, _ => false

/-- `PR-R67-1`: True iff `slice[k0..k0+2]` forms a non-target `op 54` (`addM64 + ld1 + jeqI8`)
single-dispatch chained superop (`skipDead = 0`). `jeqI8` lowers from `.core (.beqz ..)` or
`.fbr (.jeqi ..)` with `imm < 256`. -/
def isOp54SuperAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  k0 + 2 < slice.size && !(targets.getD (k0 + 1) false) && !(targets.getD (k0 + 2) false) &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap with
    | .core (.add d1 a1 a2), .core (.lbu d2 p 0) =>
      let regsOk :=
        amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 &&
          amodeRegOk d2 && amodeRegOk p && d1 == p
      if !regsOk then false
      else
        match slice.getD (k0 + 2) .trap with
        | .core (.beqz a _) => amodeRegOk a && d2 == a
        | .fbr (.jeqi a imm _) => amodeRegOk a && d2 == a && imm < 256
        | _ => false
    | _, _ => false

/-- `PR-R67-1`: Syntactic check for a non-target `op 40` (`addM64 + movI32 + st1`) triple. -/
def isOp40ShapeAt (slice : Array Instr) (targets : Array Bool) (k0 : Nat) : Bool :=
  k0 + 3 < slice.size && !(targets.getD (k0 + 1) false) && !(targets.getD (k0 + 2) false) &&
    match slice.getD k0 .trap, slice.getD (k0 + 1) .trap, slice.getD (k0 + 2) .trap with
    | .core (.add d1 a1 a2), .core (.movi d2 imm), .core (.sb v dst 0) =>
      amodeRegOk d1 && amodeRegOk a1 && amodeRegOk a2 &&
        amodeRegOk d2 && amodeRegOk v && amodeRegOk dst &&
        imm ≤ 0xffffffff && d1 != d2 && d2 == v && d1 == dst
    | _, _, _ => false

/-- `PR-R67-1`: Exact `skipDead = 1` liveness check for `op 40` (`d1` dead after the triple). -/
def isOp40SuperAt (slice : Array Instr) (targets : Array Bool)
    (origLive : Array (Array UInt64)) (k0 : Nat) : Bool :=
  isOp40ShapeAt slice targets k0 &&
    match slice.getD k0 .trap with
    | .core (.add d1 ..) => !(liveBitGet (origLive.getD (k0 + 3) #[]) d1.toNat)
    | _ => false

/-- `FUSEAMODE-BIGNUM-GUARD` + `PR-R67-1`: Guard against cannibalizing chained `op 60`/`op 38`/
`op 54`/`op 40` superops. -/
def blocksChainedSuperOp (slice : Array Instr) (targets : Array Bool)
    (origLive : Array (Array UInt64)) (k : Nat) (ins fIns : Instr) : Bool :=
  match ins, fIns with
  | .core (.ld _ _ 0), .amode (.ld8x ..)
  | .core (.ld _ _ 0), .core (.ld ..) =>
    k > 0 && (isOp60SuperAt slice targets (k - 1) || isOp38SuperAt slice targets origLive (k - 1))
  | .core (.sd _ _ 0), .amode (.st8x ..)
  | .core (.sd _ _ 0), .core (.sd ..) =>
    k ≥ 2 && isOp38SuperAt slice targets origLive (k - 2)
  | .core (.lbu _ _ 0), .amode (.ld1x ..)
  | .core (.lbu _ _ 0), .core (.lbu ..) =>
    k > 0 && isOp54SuperAt slice targets (k - 1)
  | .core (.sb _ _ 0), .amode (.st1x ..)
  | .core (.sb _ _ 0), .core (.sb ..) =>
    k ≥ 2 && isOp40SuperAt slice targets origLive (k - 2)
  | _, _ => false

/-- Pure single-def instructions eligible for dead-def elimination in `fuseAmode`.
Matches legacy `addM`/`addI`/`shlI` (both 64-bit and 32-bit `*zw`) in base mode, and additionally
`zextw`/`andi`/`mov` when `truncSt4 := true`. -/
def isElimPure (truncSt4 : Bool) : Instr → Option Slot
  | .core (.add d ..) | .core (.addzw d ..)
  | .core (.addi d ..) | .core (.addizw d ..)
  | .core (.slli d ..) | .core (.sllizw d ..) => some d
  | .core (.zextw d _) | .core (.andi d _ _) | .core (.mov d _) =>
    if truncSt4 then some d else none
  | _ => none

/-- Block-local redundant store-truncation binding `(srcSlot, widthBytes, defPc)`. -/
structure TruncDef where
  src : Slot
  width : UInt8   -- 4 for `zextw` / `andi mask32`, 1 for `andi 0xff`
  defPc : Nat
  deriving DecidableEq, Repr

/-- Advance block-local `truncEnv` across `ins`, clearing at barriers and killing defs. -/
def stepTruncEnv (fns : Array FnInfo) (ns k : Nat) (env : Array (Option TruncDef))
    (ins : Instr) : Array (Option TruncDef) :=
  if isAmodeBarrier ins then Array.replicate ns none
  else
    let newDef? : Option (Slot × TruncDef) :=
      match ins with
      | .core (.zextw d a) =>
        if d != a && amodeRegOk a then some (d, ⟨a, 4, k⟩) else none
      | .core (.andi d a m) =>
        if d != a && amodeRegOk a then
          if (m &&& 0xffffffff) == 0xffffffff then some (d, ⟨a, 4, k⟩)
          else if (m &&& 0xff) == 0xff then some (d, ⟨a, 1, k⟩)
          else none
        else none
      | _ => none
    let env1 := env.mapIdx fun r od =>
      if isDefSlot fns ins r then none
      else match od with
        | none => none
        | some td => if isDefSlot fns ins td.src.toNat then none else some td
    match newDef? with
    | some (d, td) => env1.setIfInBounds d.toNat (some td)
    | none => env1

/-- Rewrite the stored value slot of a 4-byte or 1-byte store if defined by a redundant truncation.
Returns `(rewrittenInstr, defPc, isSt4)`. -/
def foldTruncStore (truncEnv : Array (Option TruncDef)) (ins : Instr) :
    Option (Instr × Nat × Bool) :=
  match ins with
  | .core (.sw v b disp) =>
    match truncEnv.getD v.toNat none with
    | some td => if td.width == 4 then some (.core (.sw td.src b disp), td.defPc, true) else none
    | none => none
  | .amode (.st4x v b i disp) =>
    match truncEnv.getD v.toNat none with
    | some td =>
      if td.width == 4 then some (.amode (.st4x td.src b i disp), td.defPc, true) else none
    | none => none
  | .core (.sb v b disp) =>
    match truncEnv.getD v.toNat none with
    | some td =>
      if td.width == 1 || td.width == 4 then
        some (.core (.sb td.src b disp), td.defPc, false)
      else none
    | none => none
  | .amode (.st1x v b i disp) =>
    match truncEnv.getD v.toNat none with
    | some td =>
      if td.width == 1 || td.width == 4 then
        some (.amode (.st1x td.src b i disp), td.defPc, false)
      else none
    | none => none
  | _ => none

/-- Replace only the value operand of a store instruction (used when addr fold is rejected but
trunc-value fold is profitable, or vice versa). -/
def replaceStoreVal (ins : Instr) (newV : Slot) : Instr :=
  match ins with
  | .core (.sw _ b disp) => .core (.sw newV b disp)
  | .amode (.st4x _ b i disp) => .amode (.st4x newV b i disp)
  | .core (.sb _ b disp) => .core (.sb newV b disp)
  | .amode (.st1x _ b i disp) => .amode (.st1x newV b i disp)
  | other => other

/-- Match `add d a1 a2` computing `base + ((idx + C1) << sh) + off` (`sh ∈ {2, 3}`) when an active
slot `prevP` in `envK` already holds `base + (idx << sh) + off0`, rewriting `add d a1 a2` to
`addi d prevP (off - off0)` (or `mov d prevP`) so `(idx + C1)` + `slli` die and `addi + lwu/ld`
fuses into 1-dispatch `op 20` / `op 52`. -/
def matchScaledBaseReuse? (ns : Nat) (envK : Array (Option AddrExpr))
    (lastDef : Array (Option Nat)) (ins : Instr) : Option (Instr × Nat) :=
  match ins with
  | .core (.add d a1 a2) =>
    if !amodeRegOk d || a1 == a2 then none
    else
      let cand? : Option (Slot × Slot × UInt8 × UInt64 × Slot) :=
        match envK.getD a1.toNat none, envK.getD a2.toNat none with
        | some (.disp base off1), some (.scaled i sh off2) =>
          some (base, i, sh, off1 + off2, a2)
        | some (.scaled i sh off2), some (.disp base off1) =>
          some (base, i, sh, off1 + off2, a1)
        | _, some (.scaled i sh off) => some (a1, i, sh, off, a2)
        | some (.scaled i sh off), _ => some (a2, i, sh, off, a1)
        | _, _ => none
      match cand? with
      | none => none
      | some (b, i, sh, off, sSlot) =>
        if !(sh == 2 || sh == 3) || b == sSlot then none
        else
          match lastDef.getD sSlot.toNat none with
          | none => none
          | some sDpc =>
            Id.run do
              for prevNat in [:ns] do
                let prevP := UInt16.ofNat prevNat
                if amodeRegOk prevP && prevP != sSlot then
                  match envK.getD prevNat none with
                  | some (.baseIdx b0 i0 sh0 off0) =>
                    if b0 == b && i0 == i && sh0 == sh then
                      let delta := off - off0
                      if delta == 0 then
                        return some (.core (.mov d prevP), sDpc)
                      else if amodeDispOk delta then
                        return some (.core (.addi d prevP delta), sDpc)
                  | _ => pure ()
              return none
  | _ => none

/-- Merge branch targets with optional Stage-2 elided-branch join barriers. -/
def mergeTargetBarriers (targets joinBarriers : Array Bool) : Array Bool :=
  if joinBarriers.size == 0 then targets
  else Array.ofFn (n := targets.size) fun i =>
    targets.getD i.1 false || joinBarriers.getD i.1 false

/-- Profitability-filtered Stage-1 `fuseAmode` folding on a single function slice,
with 2-level affine `addI` chain tracking (`FUSEAMODE-AFFINE2`), `FUSEAMODE-BIGNUM-GUARD`,
and optional `FUSEAMODE-TRUNC-ST4` + scaled-base reuse peepholes. -/
def foldAmodeSliceRaw (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot : Array Bool) (truncSt4 : Bool) (joinBarriers : Array Bool := #[]) :
    Array Instr × Bool × TruncSt4Stats :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let targets := mergeTargetBarriers (computeTargets fn.entry.toNat slice) joinBarriers
  let envs := computeAmodeEnvs fns fn slice targets
  let hasChainedCand : Bool := Id.run do
    for k0 in [:n] do
      if isOp38ShapeAt slice targets k0 || isOp40ShapeAt slice targets k0 then return true
    return false
  let origLive := if hasChainedCand then computeLiveHintsBits fns fn slice else #[]
  let (tent, addrOnly, defPc, idxDefPc, baseDefPc, scaleDef, valDefPc, anyTent) := Id.run do
    let mut out : Array Instr := Array.mkEmpty n
    let mut aOnly : Array Instr := Array.mkEmpty n
    let mut lastDef : Array (Option Nat) := Array.replicate ns none
    let mut addrDef : Array (Option Nat) := Array.replicate n none
    let mut idxDef : Array (Option Nat) := Array.replicate n none
    let mut baseDef : Array (Option Nat) := Array.replicate n none
    let mut sDef : Array (Option (Instr × Nat)) := Array.replicate n none
    let mut valDef : Array (Option (Slot × Nat × Bool)) := Array.replicate n none
    let mut tEnv : Array (Option TruncDef) := Array.replicate ns none
    let mut anyF := false
    for k in [:n] do
      if k == 0 || targets.getD k false then
        lastDef := Array.replicate ns none
        tEnv := Array.replicate ns none
      let ins := slice.getD k .trap
      let envK := envs.getD k #[]
      let addrFolded? :=
        if prot.getD k false then none
        else
          match foldInstrWithEnv envK ins with
          | some fIns =>
            if isPrimaryPackableAmode truncSt4 fIns &&
                !(blocksChainedSuperOp slice targets origLive k ins fIns) then
              some fIns
            else none
          | none => none
      let mut ins1 := addrFolded?.getD ins
      aOnly := aOnly.push ins1
      if addrFolded?.isSome then
        anyF := true
        match memAddrSlot? ins with
        | some p => addrDef := addrDef.setIfInBounds k (lastDef.getD p.toNat none)
        | none => pure ()
      else if !(prot.getD k false) then
        match foldIndexedIdxWithEnv envK ins1 with
        | some iIns =>
          if isPrimaryPackableAmode truncSt4 iIns then
            anyF := true
            if let some iSlot := indexedIdxSlot? ins1 then
              idxDef := idxDef.setIfInBounds k (lastDef.getD iSlot.toNat none)
            ins1 := iIns
        | none => pure ()
        match foldIndexedBaseWithEnv envK ins1 with
        | some bIns =>
          if isPrimaryPackableAmode truncSt4 bIns then
            anyF := true
            if let some bSlot := indexedBaseSlot? ins1 then
              baseDef := baseDef.setIfInBounds k (lastDef.getD bSlot.toNat none)
            ins1 := bIns
        | none => pure ()
        if truncSt4 &&
            !(isOp60SuperAt slice targets k || isOp38ShapeAt slice targets k ||
              isOp54SuperAt slice targets k || isOp40ShapeAt slice targets k) then
          match matchScaledBaseReuse? ns envK lastDef ins1 with
          | some (rIns, sDpc) =>
            anyF := true
            sDef := sDef.setIfInBounds k (some (rIns, sDpc))
            ins1 := rIns
          | none => pure ()
      let mut ins2 := ins1
      if truncSt4 && !(prot.getD k false) then
        match foldTruncStore tEnv ins1 with
        | some (vIns, vDefPc, isSt4) =>
          let newV :=
            match vIns with
            | .core (.sw v ..) | .amode (.st4x v ..)
            | .core (.sb v ..) | .amode (.st1x v ..) => v
            | _ => 0
          anyF := true
          valDef := valDef.setIfInBounds k (some (newV, vDefPc, isSt4))
          ins2 := vIns
        | none => pure ()
      out := out.push ins2
      if isAmodeBarrier ins then
        lastDef := Array.replicate ns none
      else
        match isElimPure false ins with
        | some d => lastDef := lastDef.setIfInBounds d.toNat (some k)
        | none =>
          for v in [:ns] do
            if isDefSlot fns ins v then
              lastDef := lastDef.setIfInBounds v none
      if truncSt4 then
        tEnv := stepTruncEnv fns ns k tEnv ins
    return (out, aOnly, addrDef, idxDef, baseDef, sDef, valDef, anyF)
  if !anyTent then (slice, false, {})
  else
    let liveFinal : Array (Array UInt64) := Id.run do
      let mut arr := tent
      let mut liveCur := computeLiveHintsBits fns fn arr
      for _ in [:4] do
        let mut chg := false
        for k in [:n] do
          if !(prot.getD k false) && k + 1 < n then
            match isElimPure truncSt4 (arr.getD k .trap) with
            | some d =>
              if !(liveBitGet (liveCur.getD (k + 1) #[]) d.toNat) then
                arr := arr.setIfInBounds k (.core (.movi d 0))
                chg := true
            | none => pure ()
        if chg then
          liveCur := computeLiveHintsBits fns fn arr
      return liveCur
    let isPureDefDead (dpc? : Option Nat) : Bool :=
      match dpc? with
      | some dpc =>
        if prot.getD dpc false then false
        else
          match isElimPure false (slice.getD dpc .trap) with
          | some d => dpc + 1 < n && !(liveBitGet (liveFinal.getD (dpc + 1) #[]) d.toNat)
          | none => false
      | none => false
    let (finalOut, anyKept, st) := Id.run do
      let mut out : Array Instr := Array.mkEmpty n
      let mut keptAny := false
      let mut nSt4 := 0
      let mut nSt1 := 0
      let mut nLd1x := 0
      for k in [:n] do
        let ins := slice.getD k .trap
        let aIns := addrOnly.getD k ins
        let envK := envs.getD k #[]
        let keepAddr :=
          if aIns == ins then false
          else if !(isPureDefDead (defPc.getD k none)) then false
          else
            match defPc.getD k none with
            | some dpc =>
              match slice.getD dpc .trap with
              | .core (.add _ a1 a2) | .core (.addzw _ a1 a2) =>
                if dpc > 0 && !(targets.getD dpc false) then
                  match slice.getD (dpc - 1) .trap with
                  | .core (.slli shlD _ _) | .core (.sllizw shlD _ _) =>
                    if shlD == a1 || shlD == a2 then
                      !(prot.getD (dpc - 1) false) &&
                        !(liveBitGet (liveFinal.getD dpc #[]) shlD.toNat)
                    else true
                  | _ => true
                else true
              | _ => true
            | none => false
        let mut baseIns := if keepAddr then aIns else ins
        if keepAddr then
          keptAny := true
          match aIns with
          | .amode (.ld1x ..) => nLd1x := nLd1x + 1
          | _ => pure ()
        else
          if isPureDefDead (idxDefPc.getD k none) then
            if let some iIns := foldIndexedIdxWithEnv envK baseIns then
              baseIns := iIns
              keptAny := true
          if isPureDefDead (baseDefPc.getD k none) then
            if let some bIns := foldIndexedBaseWithEnv envK baseIns then
              baseIns := bIns
              keptAny := true
          match scaleDef.getD k none with
          | some (rIns, sDpc) =>
            if isPureDefDead (some sDpc) then
              baseIns := rIns
              keptAny := true
          | none => pure ()
        let mut finalIns := baseIns
        match valDefPc.getD k none with
        | some (newV, vDpc, isSt4) =>
          let keepVal :=
            !(prot.getD vDpc false) && vDpc + 1 < n &&
            match isElimPure true (slice.getD vDpc .trap) with
            | some vd => !(liveBitGet (liveFinal.getD (vDpc + 1) #[]) vd.toNat)
            | none => false
          if keepVal then
            keptAny := true
            if isSt4 then nSt4 := nSt4 + 1 else nSt1 := nSt1 + 1
            finalIns := replaceStoreVal baseIns newV
        | none => pure ()
        out := out.push finalIns
      return (out, keptAny, TruncSt4Stats.mk nSt4 nSt1 nLd1x)
    (finalOut, anyKept, st)

/-- Width in bytes (`4` or `1`) preserved by an in-place self-truncation instruction, if any. -/
def selfTruncWidth? : Instr → Option UInt8
  | .core (.zextw d a) => if d == a then some 4 else none
  | .core (.andi d a m) =>
    if d == a then
      if (m &&& 0xffffffff) == 0xffffffff then some 4
      else if (m &&& 0xff) == 0xff then some 1
      else none
    else none
  | _ => none

/-- Check whether `storeIns` is a 4-byte or 1-byte store whose value slot is `d` and whose
address slot(s) do not read `d`, so an immediately preceding self-truncation of `d` is redundant. -/
def isNarrowStoreOf (d : Slot) (storeIns : Instr) (truncW : UInt8) : Bool :=
  match storeIns with
  | .core (.sw v b _) => truncW == 4 && v == d && b != d
  | .amode (.st4x v b i _) => truncW == 4 && v == d && b != d && i != d
  | .core (.sb v b _) => (truncW == 1 || truncW == 4) && v == d && b != d
  | .amode (.st1x v b i _) => (truncW == 1 || truncW == 4) && v == d && b != d && i != d
  | _ => false

/-- True iff `slice[k]` is an in-place self-truncation of slot `d` immediately feeding a narrow
store of `d` at non-target, non-protected `k + 1`, with `d` dead at `k + 2`. -/
def isSelfTruncStorePair (slice : Array Instr) (targets prot : Array Bool)
    (liveBits : Array (Array UInt64)) (k : Nat) : Bool :=
  k + 2 < slice.size &&
  !(targets.getD (k + 1) true) &&
  !(prot.getD (k + 1) false) &&
  match selfTruncWidth? (slice.getD k .trap) with
  | some w =>
    match slice.getD k .trap with
    | .core (.zextw d _) | .core (.andi d _ _) =>
      isNarrowStoreOf d (slice.getD (k + 1) .trap) w &&
      !(liveBitGet (liveBits.getD (k + 2) #[]) d.toNat)
    | _ => false
  | none => false

/-- `JS8-NORM`: Match a post-`CleanJmp` signed 8-bit `cmpi` + zero/nonzero branch pair
(`sge8(1) -> jsgt8`, `sgt8(0) -> jsgt8`, `slt8(0) -> jslt8`, `¬sge8(0) -> jslt8`) validated
directly by `RB64.BlockOptSym.mkCondOfNonZero`, returning `(cmpSlot, fusedBr, tgt)`. -/
def matchJs8BrPair? (ins1 ins2 : Instr) : Option (Slot × Instr × UInt32) :=
  match ins1, matchZeroBr? ins2 with
  | .opt (.cmpi o c a imm .w8), some (c', pos, tgt) =>
    if c == c' && amodeRegOk c && amodeRegOk a then
      if pos then
        if (o == 8 && imm == 0) || (o == 9 && imm == 1) then
          some (c, .fbr (.jsgt8 a tgt), tgt)
        else if o == 6 && imm == 0 then
          some (c, .fbr (.jslt8 a tgt), tgt)
        else none
      else if o == 9 && imm == 0 then
        some (c, .fbr (.jslt8 a tgt), tgt)
      else none
    else none
  | _, _ => none

/-- Untrusted single-round dead pure-instruction elimination and post-`CleanJmp` `JS8-NORM`
branch folding on a `0`-based slice, returning
`(out, pcMap, updatedProt, updatedJoins, didDrop)`. -/
def elimDeadSlice0Mapped (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot : Array Bool) (truncSt4 : Bool) (joinBarriers : Array Bool := #[]) :
    Array Instr × Array (Option Nat) × Array Bool × Array Bool × Bool :=
  let n := slice.size
  let fn0 : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat n }
  let liveBits := computeLiveHintsBits fns fn0 slice
  let targets := mergeTargetBarriers (computeTargets 0 slice) joinBarriers
  let (kept, pcMap, interior, didDrop) := Id.run do
    let mut out : Array Instr := Array.mkEmpty n
    let mut pm : Array Nat := Array.replicate n 0
    let mut intr : Array Bool := Array.replicate n false
    let mut droppedAny := false
    let mut replaceNext : Option Instr := none
    for k in [:n] do
      let ins := slice.getD k .trap
      pm := pm.setIfInBounds k out.size
      match replaceNext with
      | some repIns =>
        replaceNext := none
        intr := intr.setIfInBounds k true
        out := out.push repIns
      | none =>
        let js8Rep? : Option Instr :=
          if !(prot.getD k false) && k + 2 < n &&
              !(targets.getD (k + 1) true) && !(prot.getD (k + 1) false) then
            match matchJs8BrPair? ins (slice.getD (k + 1) .trap) with
            | some (c, repBr, tgt) =>
              if tgt.toNat < n &&
                  !(liveBitGet (liveBits.getD (k + 2) #[]) c.toNat) &&
                  !(liveBitGet (liveBits.getD tgt.toNat #[]) c.toNat) then
                some repBr
              else none
            | none => none
          else none
        match js8Rep? with
        | some repBr =>
          droppedAny := true
          replaceNext := some repBr
        | none =>
          let canDrop :=
            !(prot.getD k false) &&
            match isElimPure truncSt4 ins with
            | some d =>
              (k + 1 < n && !(liveBitGet (liveBits.getD (k + 1) #[]) d.toNat)) ||
              (truncSt4 && isSelfTruncStorePair slice targets prot liveBits k)
            | none => false
          if canDrop then
            droppedAny := true
          else
            out := out.push ins
    return (out, pm, intr, droppedAny)
  if !didDrop || kept.size == 0 || !isTerm (kept.getD (kept.size - 1) .trap) then
    (slice, idOptMap n, prot, joinBarriers, false)
  else
    let out := kept.map (remapInstr pcMap 0 0)
    let fnOut : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat out.size }
    if !(wfRange out fns fnOut 0 out.size) then
      (slice, idOptMap n, prot, joinBarriers, false)
    else
      let remapFlags (fl : Array Bool) : Array Bool :=
        if fl.size == 0 then #[]
        else Id.run do
          let mut p := Array.replicate out.size false
          for k in [:n] do
            if fl.getD k false then
              let j := pcMap.getD k out.size
              if j < out.size then p := p.setIfInBounds j true
          return p
      let prot' := remapFlags prot
      let joins' := remapFlags joinBarriers
      let mp : Array (Option Nat) := Array.ofFn (n := n) fun i =>
        if interior.getD i.1 false then none else some (pcMap.getD i.1 0)
      (out, mp, prot', joins', true)

/-- Run up to 4 rounds of dead-pure elimination on a `0`-based slice with map tracking
(4th round completes 2-level affine `addI -> addI -> slli -> add` chains; retains name
`elimDeadSlice3Mapped` for `RB64.BlockOpt` stage3b interface compatibility). -/
def elimDeadSlice3Mapped (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot : Array Bool) (truncSt4 : Bool) (joinBarriers : Array Bool := #[]) :
    Array Instr × Array (Option Nat) :=
  let (s1, m1, p1, j1, d1) := elimDeadSlice0Mapped fns fn slice prot truncSt4 joinBarriers
  if !d1 then (s1, m1)
  else
    let (s2, m2, p2, j2, d2) := elimDeadSlice0Mapped fns fn s1 p1 truncSt4 j1
    let m12 := composeOptMap m1 m2
    if !d2 then (s2, m12)
    else
      let (s3, m3, p3, j3, d3) := elimDeadSlice0Mapped fns fn s2 p2 truncSt4 j2
      let m123 := composeOptMap m12 m3
      if !d3 then (s3, m123)
      else
        let (s4, m4, _, _, _) := elimDeadSlice0Mapped fns fn s3 p3 truncSt4 j3
        (s4, composeOptMap m123 m4)

/-- Advance block-local `knownMask` in exact lockstep with `BlockOptSym.mkAndI` and
`srliWidthBytes`. -/
def stepKnownMask (ns : Nat) (km : Array UInt64) (ins : Instr) : Array UInt64 :=
  if isAmodeBarrier ins then Array.replicate ns 0xffffffffffffffff
  else
    let km0 :=
      match instrDef1? ins, instrDef0? ins with
      | some d1, some d0 =>
        (km.setIfInBounds d0.toNat 0xffffffffffffffff).setIfInBounds d1.toNat 0xffffffffffffffff
      | none, some d0 => km.setIfInBounds d0.toNat 0xffffffffffffffff
      | _, _ => km
    let g (s : Slot) : UInt64 := km.getD s.toNat 0xffffffffffffffff
    match ins with
    | .core (.movi d imm) => km0.setIfInBounds d.toNat imm
    | .core (.mov d a) => km0.setIfInBounds d.toNat (g a)
    | .core (.ori d a imm) | .core (.xori d a imm) | .core (.addi d a imm) =>
      if imm == 0 then km0.setIfInBounds d.toNat (g a) else km0
    | .core (.slli d a amt) =>
      if (amt &&& 63) == 0 then km0.setIfInBounds d.toNat (g a) else km0
    | .core (.andi d a m) =>
      let ka := g a
      let kmD := if (ka &&& m) == ka then ka else m
      km0.setIfInBounds d.toNat kmD
    | .core (.zextw d a) =>
      let ka := g a
      let kmD := if (ka &&& 0xffffffff) == ka then ka else 0xffffffff
      km0.setIfInBounds d.toNat kmD
    | .core (.lbu d _ _) | .amode (.ld1x d _ _ _) => km0.setIfInBounds d.toNat 0xff
    | .core (.lhu d _ _) => km0.setIfInBounds d.toNat 0xffff
    | .core (.lwu d _ _) | .amode (.ld4x d _ _ _) => km0.setIfInBounds d.toNat 0xffffffff
    | .core (.srli d _ amt) =>
      let m :=
        match srliWidthBytes amt with
        | 1 => 0xff
        | 2 => 0xffff
        | 4 => 0xffffffff
        | _ => 0xffffffffffffffff
      km0.setIfInBounds d.toNat m
    | .core (.addzw d _ _) | .core (.subzw d _ _) | .core (.mulzw d _ _)
    | .core (.sllzw d _ _) | .core (.srazw d _ _)
    | .core (.addizw d _ _) | .core (.sllizw d _ _)
    | .opt (.mulizw d _ _) | .opt (.subizw d _ _) | .opt (.negzw d _) =>
      km0.setIfInBounds d.toNat 0xffffffff
    | .opt (.cmp _ d _ _ _) | .opt (.cmpi _ d _ _ _) =>
      km0.setIfInBounds d.toNat 1
    | _ => km0

/-- Block-local scalar peephole & `cold255`-elimination pass on a `0`-based slice:
eliminates redundant `zextw` (`op 37`) / `andi` masks, identity `mov`/`ori 0`/`xori 0`/`addi 0`/
`slli 0`, canonicalizes `xori mask64 -> not` (`op 93`), `addizw`, `.w64` `cmpi` (`o ∈ {0,1,3,4}`),
and expands `mulzw`/`negzw` out of `cold255`. -/
def peepholeScalarSlice0Mapped (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (prot joinBarriers : Array Bool) :
    Array Instr × Array (Option Nat) × Array Bool × Array Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let targets := mergeTargetBarriers (computeTargets 0 slice) joinBarriers
  let (kept, pcMap, protOut, chg) := Id.run do
    let mut out : Array Instr := Array.mkEmpty n
    let mut pm : Array Nat := Array.replicate n 0
    let mut pOut : Array Bool := Array.mkEmpty n
    let mut km : Array UInt64 := Array.replicate ns 0xffffffffffffffff
    let mut didChg := false
    for k in [:n] do
      if k == 0 || targets.getD k false then
        km := Array.replicate ns 0xffffffffffffffff
      let ins := slice.getD k .trap
      pm := pm.setIfInBounds k out.size
      if prot.getD k false then
        out := out.push ins
        pOut := pOut.push true
      else
        let emit1 (i' : Instr) (c : Bool) : Array Instr × Array Bool × Bool :=
          (out.push i', pOut.push false, didChg || c)
        let (out', pOut', didChg') :=
          match ins with
          | .core (.mov d a) =>
            if d == a then (out, pOut, true) else emit1 ins false
          | .core (.zextw d a) =>
            let ka := km.getD a.toNat 0xffffffffffffffff
            if (ka &&& 0xffffffff) == ka then
              if d == a then (out, pOut, true) else emit1 (.core (.mov d a)) true
            else emit1 ins false
          | .core (.andi d a m) =>
            let ka := km.getD a.toNat 0xffffffffffffffff
            if m == 0xffffffffffffffff || (ka &&& m) == ka then
              if d == a then (out, pOut, true) else emit1 (.core (.mov d a)) true
            else emit1 ins false
          | .core (.ori d a imm) | .core (.addi d a imm) =>
            if imm == 0 then
              if d == a then (out, pOut, true) else emit1 (.core (.mov d a)) true
            else emit1 ins false
          | .core (.xori d a imm) =>
            if imm == 0 then
              if d == a then (out, pOut, true) else emit1 (.core (.mov d a)) true
            else if imm == 0xffffffffffffffff && amodeRegOk d && amodeRegOk a then
              emit1 (.core (.not d a)) true
            else emit1 ins false
          | .core (.slli d a amt) =>
            if (amt &&& 63) == 0 then
              if d == a then (out, pOut, true) else emit1 (.core (.mov d a)) true
            else emit1 ins false
          | .core (.addizw d a imm) =>
            if imm > 0xffffffff && amodeRegOk d && amodeRegOk a then
              emit1 (.core (.addizw d a (imm &&& 0xffffffff))) true
            else emit1 ins false
          | .core (.mulzw d a b) =>
            if amodeRegOk d && amodeRegOk a && amodeRegOk b then
              ((out.push (.core (.mul d a b))).push (.core (.zextw d d)),
               (pOut.push false).push false, true)
            else emit1 ins false
          | .opt (.negzw d a) =>
            if amodeRegOk d && amodeRegOk a then
              ((out.push (.core (.neg d a))).push (.core (.zextw d d)),
               (pOut.push false).push false, true)
            else emit1 ins false
          | .opt (.cmpi o d a imm .w64) =>
            if amodeRegOk d && amodeRegOk a then
              if o == 0 && imm == 0xffffffffffffffff then
                emit1 (.opt (.cmpi 5 d a 0xffffffffffffffff .w64)) true
              else if o == 1 && imm == 0xffffffffffffffff then
                emit1 (.opt (.cmpi 2 d a 0xffffffffffffffff .w64)) true
              else if o == 3 then
                if imm == 0xffffffffffffffff then emit1 (.core (.movi d 1)) true
                else if imm == 0 then emit1 (.opt (.cmpi 0 d a 0 .w64)) true
                else emit1 (.opt (.cmpi 2 d a (imm + 1) .w64)) true
              else if o == 4 then
                if imm == 0xffffffffffffffff then emit1 (.core (.movi d 0)) true
                else if imm == 0 then emit1 (.opt (.cmpi 1 d a 0 .w64)) true
                else emit1 (.opt (.cmpi 5 d a (imm + 1) .w64)) true
              else emit1 ins false
            else emit1 ins false
          | _ => emit1 ins false
        out := out'
        pOut := pOut'
        didChg := didChg'
      km := stepKnownMask ns km ins
    return (out, pm, pOut, didChg)
  if !chg || kept.size == 0 || !isTerm (kept.getD (kept.size - 1) .trap) then
    (slice, idOptMap n, prot, joinBarriers)
  else
    let out := kept.map (remapInstr pcMap 0 0)
    let fnOut : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat out.size }
    if !(wfRange out fns fnOut 0 out.size) then
      (slice, idOptMap n, prot, joinBarriers)
    else
      let joins' :=
        if joinBarriers.size == 0 then #[]
        else Id.run do
          let mut jb := Array.replicate out.size false
          for k in [:n] do
            if joinBarriers.getD k false then
              let j := pcMap.getD k out.size
              if j < out.size then jb := jb.setIfInBounds j true
          return jb
      let mp : Array (Option Nat) := Array.ofFn (n := n) fun i => some (pcMap.getD i.1 0)
      (out, mp, protOut, joins')

/-- Stage 3b body (`peepholeScalar` when `truncSt4 == true` followed by `elimDeadSlice3Mapped`). -/
def optStage3bBody (fns : Array FnInfo) (fn : FnInfo) (sl : Array Instr)
    (prot joinBarriers : Array Bool) (truncSt4 : Bool) :
    Array Instr × Array (Option Nat) :=
  if !truncSt4 then
    elimDeadSlice3Mapped fns fn sl prot false
  else
    let (sl1, m1, prot1, joins1) := peepholeScalarSlice0Mapped fns fn sl prot joinBarriers
    let (sl2, m2) := elimDeadSlice3Mapped fns fn sl1 prot1 true joins1
    (sl2, composeOptMap m1 m2)

/-! ## 5. Full Untrusted 3-Stage Pipeline & Certificate Construction (`optProgRaw`) -/

/-- Identify destination offsets where a `src0` conditional branch's two arms merged to the exact
same destination offset under `m` (elided branch/diamond join points). -/
def computeElidedJoinLeaders (src0 : Array Instr) (m : Array (Option Nat))
    (dstLen : Nat) : Array Bool := Id.run do
  let n := src0.size
  let mut ld := Array.replicate dstLen false
  for k in [:n] do
    let ins := src0.getD k .trap
    if isCondBr ins then
      match jmpTgtLocal? 0 n ins with
      | some tRaw =>
        let kT := chaseLocal 0 src0 tRaw
        let kF := chaseLocal 0 src0 (k + 1)
        match m.getD kT none, m.getD kF none with
        | some jT, some jF =>
          if jT == jF && jT < dstLen then
            ld := ld.setIfInBounds jT true
        | _, _ => pure ()
      | none => pure ()
  return ld

/-- Compute per-function Stage-2 elided-branch join barriers entering Stage 3. -/
def computeStage2Joins (P : Prog) (slices2 : Array (Array Instr))
    (maps1 maps2 : Array (Array (Option Nat))) (truncSt4 : Bool) : Array (Array Bool) :=
  if !truncSt4 then #[]
  else
    Array.ofFn (n := P.fns.size) fun i =>
      let fn := P.fns[i.1]
      let src0 := rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)
      let m12 := composeOptMap (maps1.getD i.1 #[]) (maps2.getD i.1 #[])
      computeElidedJoinLeaders src0 m12 (slices2.getD i.1 #[]).size

/-- Build `FnOptCert` (`sync` + `liveBits`) from `0`-based `(src0, dst0)` and composed `fullMap`. -/
def buildFnOptCert (fns : Array FnInfo) (fn : FnInfo) (src0 dst0 : Array Instr)
    (fullMap : Array (Option Nat)) (truncSt4 : Bool := false) : FnOptCert :=
  let n := src0.size
  let fn0 : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat n }
  let srcLiveBits := computeLiveHintsBits fns fn0 src0
  let srcLeaders := computeDstLeaders src0
  let dstLeaders0 := computeDstLeaders dst0
  if !truncSt4 then
    let sync : Array (Option Nat) := Array.ofFn (n := n) fun k =>
      if !(srcLeaders.getD k.1 false) then none
      else
        match fullMap.getD k.1 none with
        | some j => if dstLeaders0.getD j false then some j else none
        | none => none
    { sync := sync, liveBits := srcLiveBits }
  else
    let m := dst0.size
    let fnDst0 : FnInfo := { fn with entry := 0, codeLen := UInt32.ofNat m }
    let dstLiveBits := computeLiveHintsBits fns fnDst0 dst0
    let extraJoins := computeElidedJoinLeaders src0 fullMap m
    let sync : Array (Option Nat) := Array.ofFn (n := n) fun k =>
      if !(srcLeaders.getD k.1 false) then none
      else
        match fullMap.getD k.1 none with
        | some j =>
          if j < m && (dstLeaders0.getD j false || extraJoins.getD j false) then some j
          else none
        | none => none
    let liveBits : Array (Array UInt64) := Array.ofFn (n := n) fun k =>
      match sync.getD k.1 none with
      | some j => dstLiveBits.getD j #[]
      | none => srcLiveBits.getD k.1 #[]
    { sync := sync, liveBits := liveBits }

/-- Stage 1 post-processing shared by sequential `optProgWithCerts` and parallel `optProgPar`. -/
def optStage1Finish (P : Prog) (stage1 : Array (Array Instr × Array (Option Nat) × Bool)) :
    Array (Array Instr) × Array (Array (Option Nat)) × Array FnInfo :=
  let anyFused := stage1.any fun r => r.2.2
  if anyFused then
    let sls := stage1.map (·.1)
    let P1 := Prog.copyStackMeta P (packSlicesZero P.fnNames P.fns sls P.callTables)
    if P1.wf && P1.closed then (sls, stage1.map (·.2.1), P1.fns)
    else
      let idSls := P.fns.map fun fn =>
        remapFnSlice (extractSlice P.code fn) fn.entry.toNat 0
      (idSls, idSls.map (fun s => idOptMap s.size), P.fns)
  else
    let idSls := P.fns.map fun fn =>
      remapFnSlice (extractSlice P.code fn) fn.entry.toNat 0
    (idSls, idSls.map (fun s => idOptMap s.size), P.fns)

/-- Stage 2 post-processing shared by sequential `optProgWithCerts` and parallel `optProgPar`. -/
def optStage2Finish (P : Prog) (slices1 : Array (Array Instr)) (fns1 : Array FnInfo)
    (stage2 : Array (Array Instr × Array (Option Nat))) :
    Prog × Array (Array Instr) × Array (Array (Option Nat)) :=
  let slices2Raw := stage2.map (·.1)
  let P2Cand := Prog.copyStackMeta P (packSlicesZero P.fnNames fns1 slices2Raw P.callTables)
  if P2Cand.wf && P2Cand.closed then
    (P2Cand, slices2Raw, stage2.map (·.2))
  else
    let P1 := Prog.copyStackMeta P (packSlicesZero P.fnNames fns1 slices1 P.callTables)
    (P1, slices1, slices1.map (fun s => idOptMap s.size))

/-- Stage 1 per-function step function shared by sequential and parallel drivers. -/
@[expose] def optStage1Fn (P : Prog) (i : Fin P.fns.size) :
    Array Instr × Array (Option Nat) × Bool :=
  let fn := P.fns[i.1]
  fuseCoreFn0 P.fns fn (extractSlice P.code fn)

/-- Stage 2 per-function step function shared by sequential and parallel drivers. -/
@[expose] def optStage2Fn (nFns : Nat) (fns1 : Array FnInfo) (slices1 : Array (Array Instr))
    (truncSt4 : Bool) (i : Fin nFns) : Array Instr × Array (Option Nat) :=
  cleanFnSlice0Mapped fns1 (fns1.getD i.1 default) (slices1.getD i.1 #[]) truncSt4

/-- Stage 3a per-function fold step shared by sequential and parallel drivers. -/
@[expose] def optStage3aFn (nFns : Nat) (P2 : Prog) (slices2 : Array (Array Instr))
    (prot joins2 : Array (Array Bool)) (wholeFn : Array Bool) (truncSt4 : Bool)
    (i : Fin nFns) : Array Instr × Bool × TruncSt4Stats :=
  let fn2 := P2.fns.getD i.1 default
  let sl2 := slices2.getD i.1 #[]
  if wholeFn.getD i.1 false then (sl2, false, {})
  else
    let sl2Glob := remapFnSlice sl2 0 fn2.entry.toNat
    let (foldedGlob, chg, st) :=
      foldAmodeSliceRaw P2.fns fn2 sl2Glob (prot.getD i.1 #[]) truncSt4 (joins2.getD i.1 #[])
    if chg then
      (remapFnSlice foldedGlob fn2.entry.toNat 0, true, st)
    else (sl2, false, {})

/-- Stage 3b per-function scalar-peephole + dead-elim step shared by sequential and parallel
drivers. -/
@[expose] def optStage3bFn (nFns : Nat) (P2 : Prog) (slices3Fold : Array (Array Instr))
    (prot joins2 : Array (Array Bool)) (wholeFn : Array Bool) (truncSt4 : Bool)
    (i : Fin nFns) : Array Instr × Array (Option Nat) :=
  let fn2 := P2.fns.getD i.1 default
  let sl := slices3Fold.getD i.1 #[]
  if wholeFn.getD i.1 false then (sl, idOptMap sl.size)
  else optStage3bBody P2.fns fn2 sl (prot.getD i.1 #[]) (joins2.getD i.1 #[]) truncSt4

/-- Stage 4 per-function cert builder shared by sequential and parallel drivers. -/
@[expose] def optStageCertFn (P : Prog) (slices3 : Array (Array Instr))
    (maps1 maps2 maps3 : Array (Array (Option Nat))) (truncSt4 : Bool)
    (i : Fin P.fns.size) : FnOptCert :=
  let fn := P.fns[i.1]
  let src0 := rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)
  let dst0 := slices3.getD i.1 #[]
  let fullMap := composeOptMap
    (composeOptMap (maps1.getD i.1 #[]) (maps2.getD i.1 #[]))
    (maps3.getD i.1 #[])
  buildFnOptCert P.fns fn src0 dst0 fullMap truncSt4

/-- Untrusted 3-stage optimizer (`FuseCore ≫ CleanJmp ≫ FuseAmode`) returning
`(P_opt, certs, truncSt4Stats)` without running the final trusted validator.
Defaults `truncSt4 := true` (`PR-R67-4`). -/
@[expose] def optProgWithCerts (P : Prog) (truncSt4 : Bool := true)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) :
    Prog × Array FnOptCert × TruncSt4Stats :=
  if !P.wf || !P.closed || P.fns.size == 0 || 2 ^ 32 ≤ optTotalCodeLen P then
    (P, #[], {})
  else
    let nFns := P.fns.size
    let stage1 := Array.ofFn (optStage1Fn P)
    let (slices1, maps1, fns1) := optStage1Finish P stage1
    let stage2 := Array.ofFn (optStage2Fn nFns fns1 slices1 truncSt4)
    let (P2, slices2, maps2) := optStage2Finish P slices1 fns1 stage2
    let joins2 := computeStage2Joins P slices2 maps1 maps2 truncSt4
    let (prot, wholeFn) := protFn P2
    let stage3Fold := Array.ofFn (optStage3aFn nFns P2 slices2 prot joins2 wholeFn truncSt4)
    let foldStats : TruncSt4Stats := stage3Fold.foldl (fun acc r => acc.add r.2.2) {}
    let slices3Fold := stage3Fold.map (·.1)
    let stage3Elim := Array.ofFn (optStage3bFn nFns P2 slices3Fold prot joins2 wholeFn truncSt4)
    let slices3 := stage3Elim.map (·.1)
    let maps3 := stage3Elim.map (·.2)
    let P3 := Prog.copyStackMeta P (packSlicesZero P.fnNames P2.fns slices3 P.callTables)
    let certs := Array.ofFn (optStageCertFn P slices3 maps1 maps2 maps3 truncSt4)
    (P3, certs, foldStats)

end LeanQbe.T.FastInterp.RB64
