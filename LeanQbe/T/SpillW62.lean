module

public import LeanQbe.T.SpillFlags
public import LeanQbe.T.LiveW62

/-!
# Wave 6.2-A Unverified Spill/Hint Passes (`SpillW62`, untrusted)

Heuristic post-coloring / CFG passes feeding verified `Rega` checkers:
* `OPT-10c`: `computeMulHiIps` marks dead-low `umulw`/`smulw` instructions for `Hints.mulHiIps`.
* `OPT-10a`: `computeBlockInZ32` and `computeZextEntries` propagate canonical zero-extended
  `.bits 8/16/32` facts across block edges into `Entry.liveZ` / `Entry.plocZ` and block-entry
  `gather` `isZ32` seeds.
* `OPT-7b`: `hoistLoopConsts` hoists repeated/multi-instruction large constants out of natural
  loops into unused loop GPRs via `Entry.live`.

Untrusted: `Rega.lowerFn` verifies every hint.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Spill

open Live Rega SpillFlags

/-- Build worst-case dummy `PArg`s (all GPR inputs mapped to `r0`, matching `rd = r0`) for probing
`I.gpr.zeroUpper32Op` independently of register assignment. -/
def dummyPArgsZ32 {I : Isa} (r0 : I.Reg) :
    {sig : List Ty} → Tup (Arg VNat) sig → Option (Tup (PArg I.Reg I.VReg I.Cond) sig)
  | [], () => some ()
  | .bool :: _, (.var _, as) => (dummyPArgsZ32 r0 as).map (.gpr r0, ·)
  | .bool :: _, (.imm b, as) => (dummyPArgsZ32 r0 as).map (.imm b, ·)
  | .bits _ :: _, (.var _, as) => (dummyPArgsZ32 r0 as).map (.gpr r0, ·)
  | .bits _ :: _, (.imm c, as) => (dummyPArgsZ32 r0 as).map (.imm c, ·)
  | _, _ => none

def isSextCode {sig ts : List Ty} : OpCode sig ts → Bool
  | .sext _ _ => true
  | _ => false

/-- Build distinct dummy GPR operands for `.select (.bits _)` when `x != y` and a second
allocatable GPR `r1` exists, so `zeroUpper32Op` checks that don't collapse `ra = rb = rd`. -/
private def selectPArgs? (I : Isa) (r0 : I.Reg) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig →
    Option (Tup (PArg I.Reg I.VReg I.Cond) sig)
  | _, _, .select (.bits _), (.var _, .var x, .var y, ()) =>
    let r1 := I.frame.allocatable[1]?.getD r0
    let rb := if x != y && r1 != r0 then r1 else r0
    some (.gpr r0, .gpr r0, .gpr rb, ())
  | _, _, _, _ => none

/-- True when `op` writes `[.bits 32]` to a GPR with bits `32..63` guaranteed zero regardless of
register assignment (excluding `.sext`, which may lower via `tryLoadSext`). -/
def opProducesZ32Static (I : Isa) (r0? : Option I.Reg) {ts : List Ty} (op : Op VNat ts) : Bool :=
  match r0?, ts with
  | some r0, [.bits 32] =>
    let { sig := _, code, args } := op
    if isSextCode code then false
    else
      match selectPArgs? I r0 code args <|> dummyPArgsZ32 r0 args with
      | some pas => I.gpr.zeroUpper32Op code pas (.gpr r0, ())
      | none => false
  | _, _ => false

/-! ## Dead-Low Widening Multiply (`OPT-10c`) -/

mutual
private def collectMulHiTree (I : Isa) (elide : Trie Bool) (dest : Trie I.Loc)
    (saved : List I.Reg) : Tree → Trie Bool → Trie Bool
  | .let_ _ ip nv0 ts op k, acc =>
    let acc1 :=
      if I.gpr.mulHi?.isSome && !elide.getD ip false && !natMem nv0 k.lv then
        let { sig := _, code, args := _ } := op
        match ts, code with
        | [.bits _, .bits _], .umulw n | [.bits _, .bits _], .smulw n =>
          if isGprTy I (.bits n) then
            match dest.find? (nv0 + 1) with
            | some (.gpr dhi) => if isAllocGpr I saved dhi then acc.insert ip true else acc
            | _ => acc
          else acc
        | _, _ => acc
      else acc
    collectMulHiTree I elide dest saved k acc1
  | .load _ _ _ _ _ k, acc | .store _ _ _ _ _ k, acc | .call _ _ _ _ _ _ _ k, acc
  | .skip _ _ k, acc =>
    collectMulHiTree I elide dest saved k acc
  | .jnz _ _ _ _ t e, acc =>
    collectMulHiTree I elide dest saved t (collectMulHiTree I elide dest saved e acc)
  | .group _ bs k, acc =>
    collectMulHiBlocks I elide dest saved bs (collectMulHiTree I elide dest saved k acc)
  | _, acc => acc

private def collectMulHiBlocks (I : Isa) (elide : Trie Bool) (dest : Trie I.Loc)
    (saved : List I.Reg) : TreeBlocks → Trie Bool → Trie Bool
  | .nil, acc => acc
  | .cons _ _ b bs, acc =>
    collectMulHiBlocks I elide dest saved bs (collectMulHiTree I elide dest saved b acc)
end

/-- Mark dead-low `umulw`/`smulw` ops (`nv0 ∉ k.lv`, `nv0+1` allocated in GPR) in `mulHiIps`. -/
def computeMulHiIps (I : Isa) (elide : Trie Bool) (dest : Trie I.Loc) (saved : List I.Reg)
    (t : Tree) : Trie Bool :=
  if I.gpr.mulHi?.isSome then collectMulHiTree I elide dest saved t .empty else .empty

/-! ## Cross-Block Canonical `.gprZ` Entry Propagation (`OPT-10a`) -/

private def isSmallBitsTy : Ty → Bool
  | .bits n => Nat.beq n 8 || Nat.beq n 16 || Nat.beq n 32
  | _ => false

/-- True when `op` writes a single GPR output guaranteed to hold canonical `AbiGprHolds` via
`I.gpr.zeroExtOp` (using dummy `r0` operands, and `r1` for distinct `.select` arms). -/
def opZeroExtStatic (I : Isa) (r0? : Option I.Reg) {ts : List Ty} (op : Op VNat ts) : Bool :=
  match r0?, ts with
  | some r0, [_] =>
    let { sig := _, code, args } := op
    match selectPArgs? I r0 code args <|> dummyPArgsZ32 r0 args with
    | some pas => I.gpr.zeroExtOp code pas (.gpr r0, ())
    | none => false
  | _, _ => false

/-- Conservative predicate: `op` produces a canonical `.gprZ` value at `nv0` when not elided
and not deferred (`tryLoadSext` / `elideRegOp?` edge cases explicitly excluded). -/
private def opProducesCanonZ (I : Isa) (r0? : Option I.Reg) (elide deferJnz deferLea : Trie Bool)
    (noZ32Ips : Trie Bool) (ip : Nat) (ts : List Ty) (op : Op VNat ts) : Bool :=
  if elide.getD ip false || deferJnz.getD ip false || deferLea.getD ip false then false
  else
    let zExt := opZeroExtStatic I r0? op
    let { sig := _, code, args := _ } := op
    match ts, code with
    | [.bits n], .sext _ _ =>
      let _ := n
      false
    | [.bits n], .bitcast (.bits m) (.bits _) _ =>
      zExt && Nat.beq m 32 && Nat.beq n 32 && I.gpr.zeroUpper32Load &&
        opProducesZ32Static I r0? op
    | [.bits n], .zext m _ =>
      zExt && Nat.blt m n && Nat.ble n 64 && (Nat.beq n 16 || Nat.beq n 32 || Nat.beq n 64)
    | [.bits n], .ofBool _ =>
      zExt && Nat.blt 0 n && Nat.ble n 64 && (Nat.beq n 8 || Nat.beq n 16 || Nat.beq n 32)
    | [.bits 32], .copy _ =>
      zExt && I.gpr.zeroUpper32Load && opProducesZ32Static I r0? op
    | [.bits 32], .trunc _ _ =>
      !noZ32Ips.getD ip false && zExt && I.gpr.zeroUpper32Load && opProducesZ32Static I r0? op
    | [.bits 32], _ =>
      I.gpr.zeroUpper32Load && opProducesZ32Static I r0? op &&
        (zExt ||
          (I.gpr.zeroUpper32LeaArith && I.gpr.zeroUpper32AluMem &&
            I.gpr.opAddrScr?.isNone && I.gpr.opScr?.isNone))
    | _, _ => false

private def isSmallNonFlagLoc {R V C : Type} : Loc R V C → Bool
  | .gpr _ => true
  | .slot _ w => slotWidthEq w .w64
  | _ => false

/-- Canonical-Z32 dependency of a variable within a single block:
* `always`: guaranteed canonical `.gprZ` regardless of block-entry facts;
* `slots ss`: canonical `.gprZ` whenever every block-entry slot in `ss` is `.gprZ`;
* `never`: not statically guaranteed `.gprZ`. -/
private inductive DepZ where
  | always
  | slots (ss : List Nat)
  | never

private def depJoin : DepZ → DepZ → DepZ
  | .never, _ | _, .never => .never
  | .always, d | d, .always => d
  | .slots s1, .slots s2 => .slots (union s1 s2)

/-- Resolve static canonical-Z32 dependency of `y` inside a block. -/
private def depOfVar (localZ : Std.HashSet Nat) (depMap : Std.HashMap Nat DepZ)
    (inIdx : Std.HashMap Nat Nat) (y : Nat) : DepZ :=
  if localZ.contains y then .always
  else match depMap.get? y with
    | some d => d
    | none => match inIdx.get? y with
      | some s => .slots [s]
      | none => .never

private def depOfArg32 (localZ : Std.HashSet Nat) (depMap : Std.HashMap Nat DepZ)
    (inIdx : Std.HashMap Nat Nat) : Arg VNat (.bits 32) → DepZ
  | .imm _ => .always
  | .var y => depOfVar localZ depMap inIdx y

/-- Compute `DepZ` propagated by non-`opProducesCanonZ` 32-bit copy/bitcast/shift0/select ops. -/
private def propOpDepZ (I : Isa) (localZ : Std.HashSet Nat) (depMap : Std.HashMap Nat DepZ)
    (inIdx : Std.HashMap Nat Nat) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig → DepZ
  | _, _, .copy (.bits 32), (.var x, ()) =>
    if I.gpr.zeroUpper32Load then depOfVar localZ depMap inIdx x else .never
  | _, _, .bitcast (.bits m) (.bits n) _, (.var x, ()) =>
    if I.gpr.zeroUpper32Load && Nat.beq m 32 && Nat.beq n 32 then
      depOfVar localZ depMap inIdx x
    else .never
  | _, _, .shl (.bits 32), (.var x, .imm cb, ())
  | _, _, .lshr (.bits 32), (.var x, .imm cb, ())
  | _, _, .ashr (.bits 32), (.var x, .imm cb, ())
  | _, _, .rotl (.bits 32), (.var x, .imm cb, ())
  | _, _, .rotr (.bits 32), (.var x, .imm cb, ()) =>
    if I.gpr.zeroUpper32Load && cb.toNat % 32 == 0 then
      depOfVar localZ depMap inIdx x
    else .never
  | _, _, .select (.bits 32), (.imm b, a1, a2, ()) =>
    if I.gpr.zeroUpper32Load then depOfArg32 localZ depMap inIdx (if b then a1 else a2)
    else .never
  | _, _, .select (.bits 32), (.var _, a1, a2, ()) =>
    if I.gpr.zeroUpper32Load then
      depJoin (depOfArg32 localZ depMap inIdx a1) (depOfArg32 localZ depMap inIdx a2)
    else .never
  | _, _, _, _ => .never

private def collectJumpArgsStatic (localZ : Std.HashSet Nat) (depMap : Std.HashMap Nat DepZ)
    (inIdx : Std.HashMap Nat Nat) (isGprPloc : Nat → Bool) (slot : Nat) :
    {ts : List Ty} → Tup (Arg VNat) ts → List DepZ
  | [], () => []
  | t :: _, (.var y, as) =>
    let d := if !isSmallBitsTy t then .never else depOfVar localZ depMap inIdx y
    d :: collectJumpArgsStatic localZ depMap inIdx isGprPloc (slot + 1) as
  | t :: _, (.imm _, as) =>
    let d := if isSmallBitsTy t && isGprPloc slot then .always else .never
    d :: collectJumpArgsStatic localZ depMap inIdx isGprPloc (slot + 1) as

private def addCallRetsZ (nv0 : Nat) : List Ty → Std.HashSet Nat → Std.HashSet Nat
  | [], s => s
  | t :: ts, s =>
    addCallRetsZ (nv0 + 1) ts (if isSmallBitsTy t then s.insert nv0 else s)

private def summarizeOutEdgesZ (I : Isa) (r0? : Option I.Reg) (elide deferJnz deferLea : Trie Bool)
    (noZ32Ips : Trie Bool) (inIdx : Std.HashMap Nat Nat) (blkIdx : Std.HashMap Nat Nat)
    (lTrieArr : Array (List Nat)) (psLenArr : Array Nat) (plocGprArr : Array (Array Bool))
    (localZ : Std.HashSet Nat) (depMap : Std.HashMap Nat DepZ) :
    Tree → List (Nat × List DepZ) → List (Nat × List DepZ)
  | .let_ _ ip nv0 ts op k, acc =>
    let (lz', dm') :=
      if opProducesCanonZ I r0? elide deferJnz deferLea noZ32Ips ip ts op then
        (localZ.insert nv0, depMap)
      else if !elide.getD ip false && !deferJnz.getD ip false && !deferLea.getD ip false then
        match propOpDepZ I localZ depMap inIdx op.code op.args with
        | .always => (localZ.insert nv0, depMap)
        | .slots ss => (localZ, depMap.insert nv0 (.slots ss))
        | .never => (localZ, depMap)
      else (localZ, depMap)
    summarizeOutEdgesZ I r0? elide deferJnz deferLea noZ32Ips inIdx blkIdx lTrieArr psLenArr
      plocGprArr lz' dm' k acc
  | .load _ ip x t _ k, acc =>
    let lz' :=
      if !elide.getD ip false && isSmallBitsTy t &&
          ((I.gpr.zeroExtLoad && isGprTy I t) || (I.gpr.zeroUpper32Load && tyEq t (.bits 32)))
      then localZ.insert x
      else localZ
    summarizeOutEdgesZ I r0? elide deferJnz deferLea noZ32Ips inIdx blkIdx lTrieArr psLenArr
      plocGprArr lz' depMap k acc
  | .call _ _ nv0 _ _ bs _ k, acc =>
    let lz' := if (I.assignRets bs).isSome then addCallRetsZ nv0 bs localZ else localZ
    summarizeOutEdgesZ I r0? elide deferJnz deferLea noZ32Ips inIdx blkIdx lTrieArr psLenArr
      plocGprArr lz' depMap k acc
  | .store _ _ _ _ _ k, acc | .skip _ _ k, acc =>
    summarizeOutEdgesZ I r0? elide deferJnz deferLea noZ32Ips inIdx blkIdx lTrieArr psLenArr
      plocGprArr localZ depMap k acc
  | .jnz _ _ _ _ t e, acc =>
    summarizeOutEdgesZ I r0? elide deferJnz deferLea noZ32Ips inIdx blkIdx lTrieArr psLenArr
      plocGprArr localZ depMap t
      (summarizeOutEdgesZ I r0? elide deferJnz deferLea noZ32Ips inIdx blkIdx lTrieArr psLenArr
        plocGprArr localZ depMap e acc)
  | .group _ _ k, acc =>
    summarizeOutEdgesZ I r0? elide deferJnz deferLea noZ32Ips inIdx blkIdx lTrieArr psLenArr
      plocGprArr localZ depMap k acc
  | .jump _ _ j _ args, acc =>
    match blkIdx.get? j with
    | none => acc
    | some ji =>
      let lvJ := lTrieArr.getD ji []
      let pLen := psLenArr.getD ji 0
      let lvDeps := lvJ.map fun v => depOfVar localZ depMap inIdx v
      let gprFlags := plocGprArr.getD ji #[]
      let rawArgs := collectJumpArgsStatic localZ depMap inIdx (gprFlags.getD · false) 0 args
      let argDeps := rawArgs.take pLen
      let pad := if argDeps.length < pLen then
          List.replicate (pLen - argDeps.length) DepZ.never else []
      (ji, lvDeps ++ argDeps ++ pad) :: acc
  | _, acc => acc

/-- Greatest-fixpoint dataflow for canonical `.gprZ` facts at every block entry, returning
`(blockInZVars, blockInParamZFlags)` over `tBlocks`. -/
def computeBlockInZ32 (I : Isa) (r0? : Option I.Reg) (tys : Trie Ty)
    (fnPs : List (Nat × Ty)) (elide deferJnz deferLea : Trie Bool) (lTrie : Trie (List Nat))
    (t : Tree) (tBlocks : List (Nat × List (Nat × Ty) × Tree))
    (noZ32Ips : Trie Bool := .empty)
    (entry? : Option (Trie (Entry I.Reg I.VReg I.Cond)) := none)
    (assumeImmGpr : Bool := false)
    (badImm : Std.HashSet Nat := {}) :
    Trie (Trie Bool) × Trie (List Bool) :=
  if !(I.gpr.zeroExtLoad && I.gpr.zeroUpper32Load) || tBlocks.isEmpty then (.empty, .empty)
  else Id.run do
    let nBlks := tBlocks.length
    let blkArr := tBlocks.toArray
    let mut blkIdx : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity nBlks
    let mut lTrieArr : Array (List Nat) := Array.mkEmpty nBlks
    let mut psLenArr : Array Nat := Array.mkEmpty nBlks
    let mut plocGprArr : Array (Array Bool) := Array.mkEmpty nBlks
    for i in [0:nBlks] do
      let (l, ps, _) := blkArr[i]!
      let lv := lTrie.getD l []
      blkIdx := blkIdx.insert l i
      lTrieArr := lTrieArr.push lv
      psLenArr := psLenArr.push ps.length
      let gprArr := match entry? with
        | some entry => match entry.find? l with
          | some en =>
            (en.ploc.map fun loc => match loc with | .gpr _ => true | _ => false).toArray
          | none => #[]
        | none =>
          if assumeImmGpr then (ps.map fun (p, _) => !badImm.contains p).toArray
          else Array.replicate ps.length false
      plocGprArr := plocGprArr.push gprArr
    let mut state : Array (Array Bool) := Array.mkEmpty nBlks
    let mut inIdxArr : Array (Std.HashMap Nat Nat) := Array.mkEmpty nBlks
    let mut dependents : Array (Array (List (Nat × Nat))) := Array.mkEmpty nBlks
    let mut totalSlots : Nat := 0
    for i in [0:nBlks] do
      let (_, ps, _) := blkArr[i]!
      let lv := lTrieArr[i]!
      let sz := lv.length + ps.length
      totalSlots := totalSlots + sz
      let mut stI := Array.mkEmpty sz
      let mut idxMap : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity sz
      let mut pos := 0
      for x in lv do
        stI := stI.push (isSmallBitsTy (tys.getD x i64))
        idxMap := idxMap.insert x pos
        pos := pos + 1
      for (p, ty) in ps do
        stI := stI.push (isSmallBitsTy ty)
        idxMap := idxMap.insert p pos
        pos := pos + 1
      state := state.push stI
      inIdxArr := inIdxArr.push idxMap
      dependents := dependents.push (Array.replicate sz [])
    let rootZ0 : Std.HashSet Nat := fnPs.foldl (fun s (p, ty) =>
      if isSmallBitsTy ty then s.insert p else s) {}
    let rootEdges := summarizeOutEdgesZ I r0? elide deferJnz deferLea noZ32Ips {} blkIdx
      lTrieArr psLenArr plocGprArr rootZ0 {} t []
    for (ji, deps) in rootEdges do
      let mut sJ := state[ji]!
      let mut slot := 0
      for d in deps do
        match d with
        | .always => pure ()
        | .slots _ | .never =>
          if slot < sJ.size then sJ := sJ.set! slot false
        slot := slot + 1
      state := state.set! ji sJ
    for i in [0:nBlks] do
      let (_, _, body) := blkArr[i]!
      let edges := summarizeOutEdgesZ I r0? elide deferJnz deferLea noZ32Ips inIdxArr[i]! blkIdx
        lTrieArr psLenArr plocGprArr {} {} body []
      for (ji, deps) in edges do
        let mut sJ := state[ji]!
        let mut slot := 0
        for d in deps do
          if slot < sJ.size then
            match d with
            | .always => pure ()
            | .never => sJ := sJ.set! slot false
            | .slots srcSlots =>
              for srcSlot in srcSlots do
                dependents := dependents.modify i fun dArr =>
                  if srcSlot < dArr.size then dArr.modify srcSlot ((ji, slot) :: ·) else dArr
          slot := slot + 1
        state := state.set! ji sJ
    let mut worklist : List (Nat × Nat) := []
    for i in [0:nBlks] do
      let sI := state[i]!
      let dI := dependents[i]!
      for slot in [0:sI.size] do
        if !sI[slot]! && !(dI[slot]!).isEmpty then
          worklist := (i, slot) :: worklist
    let mut fuel := 2 * totalSlots + 4
    while !worklist.isEmpty && fuel > 0 do
      fuel := fuel - 1
      match worklist with
      | [] => pure ()
      | (u, uSlot) :: rest =>
        worklist := rest
        for (v, vSlot) in dependents[u]![uSlot]! do
          if state[v]![vSlot]! then
            state := state.modify v (·.set! vSlot false)
            worklist := (v, vSlot) :: worklist
    let mut resZ : Trie (Trie Bool) := .empty
    let mut resP : Trie (List Bool) := .empty
    for i in [0:nBlks] do
      let (l, ps, _) := blkArr[i]!
      let lv := lTrieArr[i]!
      let sI := state[i]!
      let mut zMap : Trie Bool := .empty
      let mut pos := 0
      for x in lv do
        if sI[pos]! then zMap := zMap.insert x true
        pos := pos + 1
      let mut pFlagsRev : List Bool := []
      for _ in ps do
        pFlagsRev := sI[pos]! :: pFlagsRev
        pos := pos + 1
      resZ := resZ.insert l zMap
      resP := resP.insert l pFlagsRev.reverse
    (resZ, resP)

/-- Populate `Entry.liveZ` and `Entry.plocZ` across `entry` from `computeBlockInZ32`. -/
def computeZextEntries (I : Isa) (r0? : Option I.Reg) (tys : Trie Ty) (fnPs : List (Nat × Ty))
    (elide deferJnz deferLea : Trie Bool) (lTrie : Trie (List Nat))
    (entry : Trie (Entry I.Reg I.VReg I.Cond)) (t : Tree)
    (tBlocks : List (Nat × List (Nat × Ty) × Tree)) (noZ32Ips : Trie Bool := .empty) :
    Trie (Entry I.Reg I.VReg I.Cond) :=
  let (inZ, inP) := computeBlockInZ32 I r0? tys fnPs elide deferJnz deferLea lTrie t tBlocks
    noZ32Ips (some entry)
  tBlocks.foldl (fun m (l, ps, _) =>
    match m.find? l with
    | none => m
    | some en =>
      let zl := inZ.getD l .empty
      let zp := inP.getD l []
      let liveZ := en.live.map fun (sa, loc) =>
        match sa with
        | .var x => isSmallNonFlagLoc loc && zl.getD x false
        | _ => false
      let plocZ := (en.ploc.zip (ps.zip zp)).map fun (loc, (_, z)) =>
        isSmallNonFlagLoc loc && z
      m.insert l { en with liveZ := liveZ, plocZ := plocZ }) entry

private def addImmJumpArgs (acc : Std.HashSet Nat) :
    List Nat → {ts : List Ty} → Tup (Arg VNat) ts → Std.HashSet Nat
  | [], _, _ | _, [], () => acc
  | _ :: ps, _ :: _, (.var _, as) => addImmJumpArgs acc ps as
  | p :: ps, t :: _, (.imm _, as) =>
    addImmJumpArgs (if isSmallBitsTy t then acc.insert p else acc) ps as

mutual
private def collectImmJumpGo (bparams : Trie (List Nat)) (acc : Std.HashSet Nat) :
    Tree → Std.HashSet Nat
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => collectImmJumpGo bparams acc k
  | .jnz _ _ _ _ t e => collectImmJumpGo bparams (collectImmJumpGo bparams acc t) e
  | .group _ bs k => collectImmJumpGoB bparams (collectImmJumpGo bparams acc k) bs
  | .jump _ _ j _ args => addImmJumpArgs acc (bparams.getD j []) args
  | _ => acc

private def collectImmJumpGoB (bparams : Trie (List Nat)) (acc : Std.HashSet Nat) :
    TreeBlocks → Std.HashSet Nat
  | .nil => acc
  | .cons _ _ b bs => collectImmJumpGoB bparams (collectImmJumpGo bparams acc b) bs
end

/-- Block parameters (`i8/i16/i32`) receiving at least one `.imm` argument on a `.jump`. -/
def collectImmJumpParams (bparams : Trie (List Nat)) (t : Tree) : Std.HashSet Nat :=
  collectImmJumpGo bparams {} t

/-- Build pre-coloring `blkZ32` map from `computeBlockInZ32` (`entry? := none`). -/
def buildBlkZ32 (I : Isa) (r0? : Option I.Reg) (tys : Trie Ty) (fnPs : List (Nat × Ty))
    (elide : Trie Bool) (lTrie : Trie (List Nat)) (t : Tree)
    (tBlocks : List (Nat × List (Nat × Ty) × Tree))
    (noZ32Ips : Trie Bool := .empty) (assumeImmGpr : Bool := false)
    (badImm : Std.HashSet Nat := {}) : Trie (Trie Bool) :=
  if tBlocks.isEmpty then .empty
  else
    let (inZ, inP) := computeBlockInZ32 I r0? tys fnPs elide .empty .empty lTrie t
      tBlocks noZ32Ips none assumeImmGpr badImm
    tBlocks.foldl (fun m (l, ps, _) =>
      let z0 := inZ.getD l .empty
      let zp := inP.getD l []
      m.insert l ((ps.zip zp).foldl (fun z ((p, _), b) =>
        if b then z.insert p true else z) z0)) .empty

/-- Return block parameters `p ∈ immParams` assumed `.gpr` in `blkZ32` yet assigned non-`.gpr`
in `entArr`. -/
def spilledOptZ32ImmParams {R V C : Type} (immParams : Std.HashSet Nat)
    (blkZ32 : Trie (Trie Bool)) (tBlocks : List (Nat × List (Nat × Ty) × Tree))
    (entArr : Array (Option (Entry R V C))) : List Nat :=
  if immParams.isEmpty then []
  else tBlocks.foldl (fun bad (l, ps, _) =>
    match blkZ32.find? l, entArr.getD l none with
    | some zMap, some en =>
      (ps.zip en.ploc).foldl (fun b ((p, _), loc) =>
        if immParams.contains p && zMap.getD p false then
          match loc with | .gpr _ => b | _ => p :: b
        else b) bad
    | _, _ => bad) []

/-! ## Natural-Loop Large Constant Hoisting (`OPT-7b`) -/

private def regOfLoc? {R V C : Type} : Loc R V C → Option R
  | .gpr r => some r
  | _ => none

private def regsOfMove {I : Isa} : I.Move → List I.Reg
  | .mov d s => [d, s]
  | .movi d _ => [d]
  | .ld d _ => [d]
  | .st _ s => [s]
  | .setcc d _ => [d]
  | _ => []

private def regsOfPreStep {I : Isa} (ps : PreStep I.Reg I.VReg I.Cond) : List I.Reg :=
  ps.moves.flatMap regsOfMove

mutual
private def scanLoopTree (I : Isa) (elide : Trie Bool) (dest : Trie I.Loc)
    (pre : Trie (PreStep I.Reg I.VReg I.Cond)) (blkUsed : List I.Reg) (calls : Bool)
    (cands : List (BitVec 64 × Nat)) :
    Tree → List I.Reg × Bool × List (BitVec 64 × Nat)
  | .let_ _ ip nv0 ts op k =>
    let blkUsed1 := (List.range ts.length).foldl (fun rs i =>
      match dest.find? (nv0 + i) with
      | some (.gpr r) => r :: rs | _ => rs) (regsOfPreStep (pre.getD ip {}) ++ blkUsed)
    let cands1 :=
      if elide.getD ip false then cands
      else
        let { sig := _, code, args } := op
        let rec addImm : {ss : List Ty} → Nat → Tup (Arg VNat) ss →
            List (BitVec 64 × Nat) → List (BitVec 64 × Nat)
          | [], _, _, cs => cs
          | .bits w :: _, idx, (.imm c, rest), cs =>
            let c64 := c.setWidth 64
            let cs' :=
              if Nat.ble w 64 && c64 != 0#64 && I.gpr.prefersRegImm code idx w c64 then
                let cost := match I.frame.allocatable.head? with
                  | some r0 => (I.gpr.movi r0 c64).length
                  | none => 1
                (c64, cost) :: cs
              else cs
            addImm (idx + 1) rest cs'
          | _ :: _, idx, (_, rest), cs => addImm (idx + 1) rest cs
        addImm 0 args cands
    scanLoopTree I elide dest pre blkUsed1 calls cands1 k
  | .load _ ip x _ _ k =>
    let blkUsed1 := match dest.find? x with
      | some (.gpr r) => r :: (regsOfPreStep (pre.getD ip {}) ++ blkUsed)
      | _ => regsOfPreStep (pre.getD ip {}) ++ blkUsed
    scanLoopTree I elide dest pre blkUsed1 calls cands k
  | .store _ ip t v _ k =>
    let blkUsed1 := regsOfPreStep (pre.getD ip {}) ++ blkUsed
    let cands1 :=
      if elide.getD ip false then cands
      else match t, v with
        | .bits w, .imm c =>
          let c64 := c.setWidth 64
          if Nat.ble w 64 && c64 != 0#64 && I.gpr.preferStoreRegImm w c64 then
            let cost := match I.frame.allocatable.head? with
              | some r0 => (I.gpr.movi r0 c64).length
              | none => 1
            (c64, cost) :: cands
          else cands
        | _, _ => cands
    scanLoopTree I elide dest pre blkUsed1 calls cands1 k
  | .call _ ip nv0 _ _ bs _ k =>
    let blkUsed1 := (List.range bs.length).foldl (fun rs i =>
      match dest.find? (nv0 + i) with
      | some (.gpr r) => r :: rs | _ => rs) (regsOfPreStep (pre.getD ip {}) ++ blkUsed)
    scanLoopTree I elide dest pre blkUsed1 true cands k
  | .skip _ ip k =>
    scanLoopTree I elide dest pre (regsOfPreStep (pre.getD ip {}) ++ blkUsed) calls cands k
  | .jnz _ ip _ _ t e =>
    let (u1, c1, k1) := scanLoopTree I elide dest pre
      (regsOfPreStep (pre.getD ip {}) ++ blkUsed) calls cands t
    scanLoopTree I elide dest pre u1 c1 k1 e
  | .jump _ ip _ _ _ | .ret _ ip _ _ | .exit _ ip _ _ _ =>
    (regsOfPreStep (pre.getD ip {}) ++ blkUsed, calls, cands)
  | .stop _ => (blkUsed, calls, cands)
  | .group _ _ k =>
    scanLoopTree I elide dest pre blkUsed calls cands k
end

private def insertConstCount (m : List (BitVec 64 × Nat × Nat)) (c : BitVec 64) (w : Nat) :
    List (BitVec 64 × Nat × Nat) :=
  match m with
  | [] => [(c, 1, w)]
  | (c', u', w') :: rest =>
    if c == c' then (c', u' + 1, w' + w) :: rest
    else (c', u', w') :: insertConstCount rest c w

/-! ## Post-Coloring Optimistic `.gprZ` Entry Refinement (`OPT-10a` Back-Edge & Diff-GPR) -/

section PostColorZext

private def isTruncCode {sig ts : List Ty} : OpCode sig ts → Bool
  | .trunc _ _ => true
  | _ => false

private def collectDefVarsTys (nv0 : Nat) : List Ty → Std.HashMap Nat Ty → Std.HashMap Nat Ty
  | [], m => m
  | t :: ts, m => collectDefVarsTys (nv0 + 1) ts (m.insert nv0 t)

mutual
private def scanInnerAndDefs :
    Tree → Std.HashSet Nat × Std.HashMap Nat Ty → Std.HashSet Nat × Std.HashMap Nat Ty
  | .let_ _ _ nv0 ts _ k, (ib, dv) =>
    scanInnerAndDefs k (ib, collectDefVarsTys nv0 ts dv)
  | .load _ _ x t _ k, (ib, dv) =>
    scanInnerAndDefs k (ib, dv.insert x t)
  | .call _ _ nv0 _ _ bs _ k, (ib, dv) =>
    scanInnerAndDefs k (ib, collectDefVarsTys nv0 bs dv)
  | .store _ _ _ _ _ k, acc | .skip _ _ k, acc =>
    scanInnerAndDefs k acc
  | .jnz _ _ _ _ t e, acc =>
    scanInnerAndDefs e (scanInnerAndDefs t acc)
  | .group _ bs k, acc =>
    scanInnerAndDefs k (scanInnerAndDefsB bs acc)
  | _, acc => acc

private def scanInnerAndDefsB :
    TreeBlocks → Std.HashSet Nat × Std.HashMap Nat Ty → Std.HashSet Nat × Std.HashMap Nat Ty
  | .nil, acc => acc
  | .cons l ps b bs, (ib, dv) =>
    let dv' := ps.foldl (fun m (p, ty) => m.insert p ty) dv
    scanInnerAndDefsB bs (scanInnerAndDefs b (ib.insert l, dv'))
end

private def maxSlotOfLoc {R V C : Type} (cur : Nat) : Loc R V C → Nat
  | .slot i w => max cur (i + w.slots)
  | _ => cur

private def maxSlotOfMove {I : Isa} (cur : Nat) : I.Move → Nat
  | .ld _ i | .st i _ => max cur (i + 1)
  | .vld w _ i | .vst w i _ => max cur (i + w.slots)
  | _ => cur

private def mayFuseLoadSext : Tree → Bool
  | .let_ _ _ _ _ op k =>
    if isSextCode op.code then true
    else match k with
      | .jnz _ _ _ _ (.let_ _ _ _ _ opT _) (.let_ _ _ _ _ opE _) =>
        isSextCode opT.code || isSextCode opE.code
      | .jnz _ _ _ _ (.let_ _ _ _ _ opT _) _ => isSextCode opT.code
      | .jnz _ _ _ _ _ (.let_ _ _ _ _ opE _) => isSextCode opE.code
      | _ => false
  | _ => false

private def buildEntryBaseGprZ (I : Isa) (nslots : Nat) :
    List (SymArg × I.Loc) → List Bool → SymState I → Option (SymState I)
  | [], _, st => some st
  | (sa, .gpr r) :: rest, zs, st =>
    if !(I.frame.scratch.contains r) then
      let isZ := zs.headD false && match sa with | .var _ => true | _ => false
      let rl := if isZ then RegLoc.gprZ r else .gpr r
      buildEntryBaseGprZ I nslots rest zs.tail { st with regs := (sa, rl) :: st.regs }
    else none
  | (_, .vec _) :: rest, zs, st =>
    buildEntryBaseGprZ I nslots rest zs.tail st
  | (sa, .flag c) :: rest, zs, st =>
    buildEntryBaseGprZ I nslots rest zs.tail { st with regs := (sa, .flag c) :: st.regs }
  | (sa, .slot i w) :: rest, zs, st =>
    if !Nat.ble (i + w.slots) nslots || !slotWidthEq w .w64 then
      buildEntryBaseGprZ I nslots rest zs.tail st
    else
      let isZ := zs.headD false && match sa with | .var _ => true | _ => false
      let res := if isZ then addSlotZEntry .empty sa true i w st.slots
                 else addSlotEntry .empty sa i w st.slots
      match res with
      | some slots' => buildEntryBaseGprZ I nslots rest zs.tail { st with slots := slots' }
      | none => buildEntryBaseGprZ I nslots rest zs.tail st

private def bindTreeParamsGprZ (I : Isa) (nslots : Nat) :
    List (Nat × Ty) → List I.Loc → List Bool → SymState I → Option (SymState I)
  | [], [], _, st => some st
  | (p, t) :: ps, loc :: locs, zs, st =>
    let isZ := zs.headD false
    match loc with
    | .gpr r =>
      if !(I.frame.scratch.contains r) && isGprTy I t then
        let rl := if isZ then RegLoc.gprZ r else .gpr r
        let zExt :=
          if isZ && tyEq t (.bits 32) then r :: killZeroExt [r] st.zeroExt32
          else killZeroExt [r] st.zeroExt32
        bindTreeParamsGprZ I nslots ps locs zs.tail
          { st with regs := (.var p, rl) :: st.regs, zeroExt32 := zExt }
      else none
    | .vec _ => bindTreeParamsGprZ I nslots ps locs zs.tail st
    | .flag c =>
      bindTreeParamsGprZ I nslots ps locs zs.tail { st with regs := (.var p, .flag c) :: st.regs }
    | .slot i w =>
      if !(Nat.ble (i + w.slots) nslots && isGprTy I t && slotWidthEq w .w64) then
        bindTreeParamsGprZ I nslots ps locs zs.tail st
      else
        let res := if isZ then addSlotZEntry .empty (.var p) true i w st.slots
                   else addSlotEntry .empty (.var p) i w st.slots
        match res with
        | some slots' => bindTreeParamsGprZ I nslots ps locs zs.tail { st with slots := slots' }
        | none => bindTreeParamsGprZ I nslots ps locs zs.tail st
  | _, _, _, _ => none

private def stepMoveZ (I : Isa) (mv : I.Move) (st : SymState I) : SymState I :=
  match mv with
  | .mov d s =>
    if d == s then st
    else
      let zExt := if st.zeroExt32.contains s then d :: killZeroExt [d] st.zeroExt32
                  else killZeroExt [d] st.zeroExt32
      { st with
        regs := (gprTaggedEntries s st.regs).map (fun (sa, z) =>
                  (sa, if z then RegLoc.gprZ d else .gpr d)) ++
                killRegs I [d] [] FlagMask.none st.regs
        zeroExt32 := zExt }
  | .movi d c =>
    let clob := d :: I.frame.scratch
    let zExt := if (c.setWidth 32).setWidth 64 == c then d :: killZeroExt clob st.zeroExt32
                else killZeroExt clob st.zeroExt32
    { st with
      regs := (.immBits 64 c, .gpr d) :: killRegs I clob [] FlagMask.all st.regs
      zeroExt32 := zExt }
  | .ld d i =>
    let copied := match st.slots.find? i with
      | some (.gpr sas) => sas.map (·, RegLoc.gpr d)
      | some (.gprZ sas) => sas.map fun (sa, z) => (sa, if z then .gprZ d else .gpr d)
      | _ => []
    { st with
      regs := copied ++ killRegs I (d :: I.frame.scratch) [] FlagMask.none st.regs
      zeroExt32 := killZeroExt (d :: I.frame.scratch) st.zeroExt32 }
  | .st i s =>
    { st with
      regs := killRegs I I.frame.scratch [] FlagMask.none st.regs
      slots := (clearSlotRange i 1 st.slots).insert i (.gprZ (gprTaggedEntries s st.regs))
      zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32 }
  | .setcc d c =>
    let rl := if I.gpr.zeroExtSetcc then RegLoc.gprZ d else .gpr d
    { st with
      regs := (flagEntries c st.regs).map (·, rl) ++
              killRegs I (d :: I.frame.scratch) [] FlagMask.none st.regs
      zeroExt32 := killZeroExt (d :: I.frame.scratch) st.zeroExt32 }
  | .vmov _ _ _ => st
  | .vmovi _ d _ | .vld _ d _ =>
    { st with
      regs := killRegs I I.frame.scratch (d :: I.vec.vecScratch) FlagMask.none st.regs
      zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32 }
  | .vst w i _ =>
    { st with
      regs := killRegs I I.frame.scratch I.vec.vecScratch FlagMask.none st.regs
      slots := clearSlotRange i w.slots st.slots
      zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32 }

private def stepPreZ (I : Isa) (pre : Trie (PreStep I.Reg I.VReg I.Cond)) (ip : Nat)
    (st : SymState I) : SymState I :=
  match pre.find? ip with
  | none => st
  | some ps =>
    let st1 := ps.moves.foldl (fun s mv => stepMoveZ I mv s) st
    if ps.clearFlags then
      { st1 with
        regs := killRegs I I.frame.scratch [] FlagMask.all st1.regs
        zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32 }
    else st1

private def diffGprProducesZ32 (I : Isa) (st : SymState I) (rd : I.Reg) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig → Bool
  | _, _, code, args =>
    let src? : Option Nat := match code, args with
      | .trunc 64 32, (.var x, ()) => some x
      | .copy (.bits 32), (.var x, ()) => some x
      | .bitcast (.bits 32) (.bits 32) _, (.var x, ()) => some x
      | _, _ => none
    match src?, I.frame.allocatable.find? (· != rd) with
    | some x, some rs =>
      !hasVarGprW I st.regs x rd && (findGprFor I true st.regs (.var x)).isSome &&
        (match code with
         | .trunc 64 32 =>
           I.gpr.zeroExtOp (.trunc 64 32) (.gpr rs, ()) (.gpr rd, ()) &&
             I.gpr.zeroUpper32Op (.trunc 64 32) (.gpr rs, ()) (.gpr rd, ())
         | .copy (.bits 32) =>
           I.gpr.zeroExtOp (.copy (.bits 32)) (.gpr rs, ()) (.gpr rd, ()) &&
             I.gpr.zeroUpper32Op (.copy (.bits 32)) (.gpr rs, ()) (.gpr rd, ())
         | .bitcast (.bits 32) (.bits 32) hsz =>
           I.gpr.zeroExtOp (.bitcast (.bits 32) (.bits 32) hsz) (.gpr rs, ()) (.gpr rd, ()) &&
             I.gpr.zeroUpper32Op (.bitcast (.bits 32) (.bits 32) hsz) (.gpr rs, ()) (.gpr rd, ())
         | _ => false)
    | _, _ => false

private def dstGprsRange (I : Isa) (dest : Trie I.Loc) (nv0 len : Nat) : List I.Reg :=
  (List.range len).filterMap fun k =>
    match dest.find? (nv0 + k) with | some (.gpr r) => some r | _ => none

private def stepPostZTree (I : Isa) (r0? : Option I.Reg) (nslots : Nat) (saved : List I.Reg)
    (elide : Trie Bool) (dest : Trie I.Loc) (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (st0 : SymState I) : Tree → List (Nat × Option (SymState I × List (SymArg × I.Loc))) →
    Trie (Entry I.Reg I.VReg I.Cond) →
    List (Nat × Option (SymState I × List (SymArg × I.Loc)))
  | .let_ _ ip nv0 ts op k, acc, curEn =>
    let st1 := stepPreZ I pre ip st0
    let df? := recordDefC I.gpr.addrCse st1.defs op.code op.args
    let defs1 := match df? with | some df => st1.defs.insert nv0 df | none => st1.defs
    if elide.getD ip false then
      stepPostZTree I r0? nslots saved elide dest pre { st1 with defs := defs1 } k acc curEn
    else
      let mayDefer :=
        (match ts, k with | [.bool], .jnz _ _ _ _ _ _ => true | _, _ => false) ||
        (Rega.isLeaDeferCand I.gpr.deferShiftAlu I.gpr.selectNeg?.isSome
            I.gpr.mulAdd?.isSome op.code &&
          match ts, k with | [_], .let_ _ _ _ _ _ _ => true | _, _ => false)
      let mayRematClob := (opVarIds op).any fun v =>
        (findGprFor I true st1.regs (.var v)).isNone &&
          match st1.defs.find? v with | some (.addImm64 _ _) => true | _ => false
      let st2 : SymState I :=
        if mayRematClob then
          { st1 with regs := [], defs := defs1, zeroExt32 := [] }
        else if mayDefer then
          let clob := dstGprsRange I dest nv0 ts.length ++ I.frame.scratch
          { st1 with
            regs := killRegs I clob [] FlagMask.all st1.regs
            defs := defs1
            zeroExt32 := killZeroExt clob st1.zeroExt32 }
        else match ts, dest.find? nv0 with
          | [t0], some (.gpr rd) =>
            if I.frame.scratch.contains rd then
              { st1 with regs := [], defs := defs1, zeroExt32 := [] }
            else match elideRegOp? I st1 false op.code op.args (.gpr rd, ()) with
              | some (_, true, addZ32) =>
                let zExt1 := if addZ32 && !st1.zeroExt32.contains rd then rd :: st1.zeroExt32
                             else st1.zeroExt32
                { st1 with
                  regs := (.var nv0, .gprZ rd) :: st1.regs
                  defs := defs1
                  zeroExt32 := zExt1 }
              | _ =>
                let clob := rd :: I.frame.scratch
                let killed := killRegs I clob [] FlagMask.all st1.regs
                let zKilled := killZeroExt clob st1.zeroExt32
                let nonTruncCanon :=
                  !isTruncCode op.code &&
                    opProducesCanonZ I r0? elide .empty .empty .empty ip [t0] op
                let prodZ :=
                  nonTruncCanon || diffGprProducesZ32 I st1 rd op.code op.args
                if prodZ then
                  let z32 := tyEq t0 (.bits 32)
                  { st1 with
                    regs := (.var nv0, .gprZ rd) :: killed
                    defs := defs1
                    zeroExt32 := if z32 then rd :: zKilled else zKilled }
                else if isGprTy I t0 then
                  { st1 with
                    regs := (.var nv0, .gpr rd) :: killed
                    defs := defs1
                    zeroExt32 := zKilled }
                else
                  { st1 with regs := killed, defs := defs1, zeroExt32 := zKilled }
          | _, _ =>
            let clob := dstGprsRange I dest nv0 ts.length ++ I.frame.scratch
            { st1 with
              regs := killRegs I clob [] FlagMask.all st1.regs
              defs := defs1
              zeroExt32 := killZeroExt clob st1.zeroExt32 }
      stepPostZTree I r0? nslots saved elide dest pre st2 k acc curEn
  | .load _ ip x t _ k, acc, curEn =>
    let st1 := stepPreZ I pre ip st0
    if elide.getD ip false then
      stepPostZTree I r0? nslots saved elide dest pre st1 k acc curEn
    else if mayFuseLoadSext k then
      let clob := dstGprsRange I dest x 1 ++ I.frame.scratch
      let st2 := { st1 with
        regs := killRegs I clob [] FlagMask.all st1.regs
        zeroExt32 := killZeroExt clob st1.zeroExt32 }
      stepPostZTree I r0? nslots saved elide dest pre st2 k acc curEn
    else
      let st2 := match dest.find? x with
        | some (.gpr d) =>
          if !(I.frame.scratch.contains d) && isGprTy I t then
            let isZ32 := I.gpr.zeroUpper32Load && tyEq t (.bits 32)
            let rl := if I.gpr.zeroExtLoad || isZ32 then RegLoc.gprZ d else .gpr d
            let zExt := killZeroExt (d :: I.frame.scratch) st1.zeroExt32
            { st1 with
              regs := (.var x, rl) :: killRegs I (d :: I.frame.scratch) [] FlagMask.all st1.regs
              zeroExt32 := if isZ32 then d :: zExt else zExt }
          else { st1 with regs := [], zeroExt32 := [] }
        | some (.vec vd) =>
          { st1 with
            regs := killRegs I I.frame.scratch (vd :: I.vec.vecScratch) FlagMask.all st1.regs
            zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32 }
        | _ => { st1 with regs := [], zeroExt32 := [] }
      stepPostZTree I r0? nslots saved elide dest pre st2 k acc curEn
  | .store _ ip _ _ _ k, acc, curEn =>
    let st1 := stepPreZ I pre ip st0
    let st2 := { st1 with
      regs := killRegs I I.frame.scratch [] FlagMask.all st1.regs
      zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32 }
    stepPostZTree I r0? nslots saved elide dest pre st2 k acc curEn
  | .call _ ip nv0 _ _ bs _ k, acc, curEn =>
    let st1 := stepPreZ I pre ip st0
    let stPost := afterCallState I saved st1
    let st2 := match I.assignRets bs with
      | some retLocs => (bindAbiParams I retLocs nv0 stPost).getD { stPost with regs := [] }
      | none => { stPost with regs := [] }
    stepPostZTree I r0? nslots saved elide dest pre st2 k acc curEn
  | .skip _ _ k, acc, curEn =>
    stepPostZTree I r0? nslots saved elide dest pre st0 k acc curEn
  | .jnz _ ip _ _ t e, acc, curEn =>
    let st1 := stepPreZ I pre ip st0
    let stBr := { st1 with
      regs := killRegs I I.frame.scratch [] FlagMask.all st1.regs
      zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32 }
    let acc1 := stepPostZTree I r0? nslots saved elide dest pre stBr t acc curEn
    stepPostZTree I r0? nslots saved elide dest pre stBr e acc1 curEn
  | .group _ _ k, acc, curEn =>
    stepPostZTree I r0? nslots saved elide dest pre st0 k acc curEn
  | .jump _ ip j _ args, acc, curEn =>
    let st1 := stepPreZ I pre ip st0
    match curEn.find? j with
    | none => acc
    | some enJ =>
      let res? := (jumpTargets I args enJ.ploc).bind fun argTgts =>
        (shuffle I nslots saved st1 (enJ.live ++ argTgts) false).map fun (_, st2) =>
          (st2, argTgts)
      (j, res?) :: acc
  | _, acc, _ => acc

private def refinePostColorZextEntries (I : Isa) (gReg : Trie I.Reg) (usedCs : List Nat)
    (elide : Trie Bool) (dest : Trie I.Loc) (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (baseEntry : Trie (Entry I.Reg I.VReg I.Cond))
    (tBlocks : List (Nat × List (Nat × Ty) × Tree)) : Trie (Entry I.Reg I.VReg I.Cond) :=
  if !(I.gpr.zeroExtLoad && I.gpr.zeroUpper32Load) || tBlocks.isEmpty then baseEntry
  else Id.run do
    let r0? := I.frame.allocatable.head?
    let saved := usedCs.filterMap fun rid => gReg.find? rid
    let (innerBlks, blkDefs) := tBlocks.foldl (fun acc (_, _, body) =>
      scanInnerAndDefs body acc) ({}, {})
    let nBlks := tBlocks.length
    let blkArr := tBlocks.toArray
    let mut blkIdx : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity nBlks
    let mut maxSlot : Nat := 0
    for i in [0:nBlks] do
      let (l, _, body) := blkArr[i]!
      blkIdx := blkIdx.insert l i
      if let some en := baseEntry.find? l then
        maxSlot := en.live.foldl (fun m (_, loc) => maxSlotOfLoc m loc) maxSlot
        maxSlot := en.ploc.foldl maxSlotOfLoc maxSlot
      let rec scanPreSlots : Tree → Nat → Nat
        | .let_ _ ip nv0 ts _ k, m =>
          let m1 := (List.range ts.length).foldl (fun a d =>
            match dest.find? (nv0 + d) with | some loc => maxSlotOfLoc a loc | none => a) m
          let m2 := match pre.find? ip with
            | some ps => ps.moves.foldl maxSlotOfMove m1 | none => m1
          scanPreSlots k m2
        | .load _ ip x _ _ k, m =>
          let m1 := match dest.find? x with | some loc => maxSlotOfLoc m loc | none => m
          let m2 := match pre.find? ip with
            | some ps => ps.moves.foldl maxSlotOfMove m1 | none => m1
          scanPreSlots k m2
        | .store _ ip _ _ _ k, m | .call _ ip _ _ _ _ _ k, m | .skip _ ip k, m =>
          let m1 := match pre.find? ip with
            | some ps => ps.moves.foldl maxSlotOfMove m | none => m
          scanPreSlots k m1
        | .jnz _ ip _ _ t e, m =>
          let m1 := match pre.find? ip with
            | some ps => ps.moves.foldl maxSlotOfMove m | none => m
          scanPreSlots e (scanPreSlots t m1)
        | .group _ _ k, m => scanPreSlots k m
        | .jump _ ip _ _ _, m | .ret _ ip _ _, m | .exit _ ip _ _ _, m =>
          match pre.find? ip with | some ps => ps.moves.foldl maxSlotOfMove m | none => m
        | .stop _, m => m
      maxSlot := scanPreSlots body maxSlot
    let nslots := maxSlot + 8
    let mut curEntry := baseEntry
    let mut anyUpgraded := false
    let mut upgradedBits : Nat := 0
    for i in [0:nBlks] do
      let (l, ps, _) := blkArr[i]!
      if let some en := baseEntry.find? l then
        let baseLZ := if en.liveZ.length == en.live.length then en.liveZ
                      else List.replicate en.live.length false
        let basePZ := if en.plocZ.length == en.ploc.length then en.plocZ
                      else List.replicate en.ploc.length false
        let optLZ := (en.live.zip baseLZ).map fun ((sa, loc), bz) =>
          if bz then true
          else match sa with
            | .var x =>
              isSmallNonFlagLoc loc &&
                match blkDefs.get? x with | some ty => isSmallBitsTy ty | none => false
            | _ => false
        let isInner := innerBlks.contains l
        let optPZ := (en.ploc.zip (ps.zip basePZ)).map fun (loc, ((_, ty), bz)) =>
          if bz then true
          else isInner && isSmallNonFlagLoc loc && isSmallBitsTy ty
        if optLZ != baseLZ || optPZ != basePZ then
          anyUpgraded := true
          upgradedBits := upgradedBits + optLZ.length + optPZ.length
          curEntry := curEntry.insert l { en with liveZ := optLZ, plocZ := optPZ }
    if !anyUpgraded then baseEntry
    else
      let mut inQueue : Array Bool := Array.replicate nBlks true
      let mut worklist : List Nat := List.range nBlks
      let mut hasPredInBlks : Array Bool := Array.replicate nBlks false
      let mut fuel := (upgradedBits + nBlks + 4) * 4
      while !worklist.isEmpty && fuel > 0 do
        fuel := fuel - 1
        match worklist with
        | [] => pure ()
        | bi :: rest =>
          worklist := rest
          inQueue := inQueue.set! bi false
          let (l, ps, body) := blkArr[bi]!
          if let some en := curEntry.find? l then
            let initSt? :=
              (buildEntryBaseGprZ I nslots en.live en.liveZ
                { regs := [], slots := .empty, defs := .empty, vecWidths := .empty }).bind
                fun baseSt => bindTreeParamsGprZ I nslots ps en.ploc en.plocZ baseSt
            let initSt := initSt?.getD
              { regs := [], slots := .empty, defs := .empty, vecWidths := .empty }
            let outs := stepPostZTree I r0? nslots saved elide dest pre initSt body [] curEntry
            for (j, res?) in outs do
              if let some ji := blkIdx.get? j then
                hasPredInBlks := hasPredInBlks.set! ji true
                if let some enJ := curEntry.find? j then
                  let baseEnJ := baseEntry.find? j |>.getD enJ
                  let baseLZ := if baseEnJ.liveZ.length == enJ.live.length then baseEnJ.liveZ
                                else List.replicate enJ.live.length false
                  let basePZ := if baseEnJ.plocZ.length == enJ.ploc.length then baseEnJ.plocZ
                                else List.replicate enJ.ploc.length false
                  let (newLZ, newPZ) := match res? with
                    | none =>
                      ((enJ.liveZ.zip baseLZ).map fun (a, b) => a && b,
                       (enJ.plocZ.zip basePZ).map fun (a, b) => a && b)
                    | some (st2, argTgts) =>
                      let lz' := ((enJ.live.zip enJ.liveZ).zip baseLZ).map
                        fun (((sa, loc), z), bz) => z && (bz || holdsZLoc I st2 sa loc)
                      let pz' := ((argTgts.zip enJ.plocZ).zip basePZ).map
                        fun (((sa, loc), z), bz) => z && (bz || holdsZLoc I st2 sa loc)
                      (lz', pz')
                  if newLZ != enJ.liveZ || newPZ != enJ.plocZ then
                    curEntry := curEntry.insert j { enJ with liveZ := newLZ, plocZ := newPZ }
                    if !inQueue[ji]! then
                      inQueue := inQueue.set! ji true
                      worklist := ji :: worklist
      if !worklist.isEmpty then baseEntry
      else
        -- Clamp any block with zero observed predecessors in `tBlocks` back to `baseEntry`.
        for i in [0:nBlks] do
          if !hasPredInBlks[i]! then
            let (l, _, _) := blkArr[i]!
            if let some baseEn := baseEntry.find? l then
              curEntry := curEntry.insert l baseEn
        curEntry

end PostColorZext

private def countJumpsSplit (hdr : Nat) (loopBlks : List Nat) : Tree → Nat × Nat
  | .jump _ _ j _ _ =>
    if j == hdr then (1, 0)
    else if loopBlks.contains j then (0, 1)
    else (0, 0)
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k | .group _ _ k => countJumpsSplit hdr loopBlks k
  | .jnz _ _ _ _ t e =>
    let (h1, s1) := countJumpsSplit hdr loopBlks t
    let (h2, s2) := countJumpsSplit hdr loopBlks e
    (h1 + h2, s1 + s2)
  | .ret .. | .exit .. | .stop _ => (0, 0)

private def ownJumps : Tree → List Nat
  | .jump _ _ j _ _ => [j]
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k | .group _ _ k => ownJumps k
  | .jnz _ _ _ _ t e => union (ownJumps t) (ownJumps e)
  | .ret .. | .exit .. | .stop _ => []

/-- Compute the true natural-loop body of header `hdr` within `cand`: the SCC of `hdr` under
`ownJumps` (blocks both forward-reachable from `hdr` and backward-reaching `hdr` without
crossing an enclosing outer loop header). Excludes both predecessors (like unrolled loops
falling into a scalar tail loop) and post-loop exit blocks. -/
private def naturalLoopBody (hdr hdrPos : Nat) (blkPos : Std.HashMap Nat Nat)
    (loops : Trie Bool) (cand : List Nat) (blkMap : Std.HashMap Nat Tree) : List Nat := Id.run do
  let mut candSet : Std.HashSet Nat := {}
  for b in cand do
    candSet := candSet.insert b
  -- Step 1: Forward reachability from `hdr` within `cand` (not crossing enclosing outer headers).
  let mut fwd : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdr
  let mut work : List Nat := [hdr]
  let mut fuel := cand.length + 1
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => pure ()
    | b :: rest =>
      work := rest
      if let some body := blkMap.get? b then
        for t in ownJumps body do
          let blocked := t != hdr && loops.getD t false && blkPos.getD t hdrPos < hdrPos
          if candSet.contains t && !blocked && !fwd.contains t then
            fwd := fwd.insert t
            work := t :: work
  -- Step 2: Backward reachability to `hdr` restricted to `fwd`.
  let fwdList := cand.filter fun b => fwd.contains b
  let mut inBody : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdr
  let mut changed := true
  let mut fuel2 := fwdList.length + 1
  while changed && fuel2 > 0 do
    fuel2 := fuel2 - 1
    changed := false
    for b in fwdList do
      if !inBody.contains b then
        if let some body := blkMap.get? b then
          if (ownJumps body).any fun t => inBody.contains t then
            inBody := inBody.insert b
            changed := true
  fwdList.filter fun b => inBody.contains b

private def addVarsSet (s : Std.HashSet Nat) (xs : List Nat) : Std.HashSet Nat :=
  xs.foldl (fun a x => a.insert x) s

private def addDefRangeSet (s : Std.HashSet Nat) (nv0 len : Nat) : Std.HashSet Nat :=
  (List.range len).foldl (fun a i => a.insert (nv0 + i)) s

/-- Collect `(usedVars, touchedVars, writeSlots)` in a single block body (consulting `addrDeps`
and `rmwDeps` for elided address/RMW trees, excluding nested `.group` sub-blocks). -/
private def scanLoopVarsAndSlots {I : Isa} (addrDeps rmwDeps : Trie (List Nat))
    (pre : Trie (PreStep I.Reg I.VReg I.Cond)) :
    Tree → Std.HashSet Nat × Std.HashSet Nat × Std.HashSet Nat →
    Std.HashSet Nat × Std.HashSet Nat × Std.HashSet Nat
  | t, acc =>
    let addPreSlots (ip : Nat) (ws : Std.HashSet Nat) : Std.HashSet Nat :=
      match pre.find? ip with
      | none => ws
      | some ps => ps.moves.foldl (fun s mv => match mv with
          | .st i _ => s.insert i
          | .vst w i _ => (List.range w.slots).foldl (fun s' k => s'.insert (i + k)) s
          | _ => s) ws
    match t with
    | .let_ _ ip nv0 ts op k =>
      let (u, tc, ws) := acc
      let vs := opVarIds op ++ addrDeps.getD ip []
      scanLoopVarsAndSlots addrDeps rmwDeps pre k
        (addVarsSet u vs, addDefRangeSet (addVarsSet tc vs) nv0 ts.length, addPreSlots ip ws)
    | .load _ ip x _ a k =>
      let (u, tc, ws) := acc
      let vs := argVarIds a ++ addrDeps.getD ip []
      scanLoopVarsAndSlots addrDeps rmwDeps pre k
        (addVarsSet u vs, (addVarsSet tc vs).insert x, addPreSlots ip ws)
    | .store _ ip _ v a k =>
      let (u, tc, ws) := acc
      let vs := argVarIds v ++ argVarIds a ++ addrDeps.getD ip [] ++ rmwDeps.getD ip []
      scanLoopVarsAndSlots addrDeps rmwDeps pre k
        (addVarsSet u vs, addVarsSet tc vs, addPreSlots ip ws)
    | .call _ ip nv0 _ _ bs args k =>
      let (u, tc, ws) := acc
      let vs := tupVarIds args
      scanLoopVarsAndSlots addrDeps rmwDeps pre k
        (addVarsSet u vs, addDefRangeSet (addVarsSet tc vs) nv0 bs.length, addPreSlots ip ws)
    | .jnz _ ip cx _ t1 t2 =>
      let (u, tc, ws) := acc
      let acc1 := (u.insert cx, tc.insert cx, addPreSlots ip ws)
      scanLoopVarsAndSlots addrDeps rmwDeps pre t2
        (scanLoopVarsAndSlots addrDeps rmwDeps pre t1 acc1)
    | .skip _ ip k =>
      let (u, tc, ws) := acc
      scanLoopVarsAndSlots addrDeps rmwDeps pre k (u, tc, addPreSlots ip ws)
    | .group _ _ k => scanLoopVarsAndSlots addrDeps rmwDeps pre k acc
    | .jump _ ip _ _ args | .exit _ ip _ _ args =>
      let (u, tc, ws) := acc
      let vs := tupVarIds args
      (addVarsSet u vs, addVarsSet tc vs, addPreSlots ip ws)
    | .ret _ ip _ vs =>
      let (u, tc, ws) := acc
      let xs := tupVarIds vs
      (addVarsSet u xs, addVarsSet tc xs, addPreSlots ip ws)
    | .stop _ => acc

/-- Count direct uses of variable `x` inside a single block body (excluding `.group` sub-blocks). -/
private def countVarUsesInTree (addrDeps rmwDeps : Trie (List Nat)) (x : Nat) : Tree → Nat
  | .let_ _ ip _ _ op k =>
    (addrDeps.getD ip (opVarIds op)).foldl (fun n v => if Nat.beq v x then n + 1 else n) 0 +
      countVarUsesInTree addrDeps rmwDeps x k
  | .load _ ip _ _ a k =>
    (addrDeps.getD ip (argVarIds a)).foldl (fun n v => if Nat.beq v x then n + 1 else n) 0 +
      countVarUsesInTree addrDeps rmwDeps x k
  | .store _ ip _ v a k =>
    (argVarIds v ++ addrDeps.getD ip (argVarIds a) ++ rmwDeps.getD ip []).foldl
      (fun n u => if Nat.beq u x then n + 1 else n) 0 + countVarUsesInTree addrDeps rmwDeps x k
  | .call _ _ _ _ _ _ args k =>
    (tupVarIds args).foldl (fun n v => if Nat.beq v x then n + 1 else n) 0 +
      countVarUsesInTree addrDeps rmwDeps x k
  | .jnz _ _ cx _ t e =>
    (if Nat.beq cx x then 1 else 0) +
      countVarUsesInTree addrDeps rmwDeps x t + countVarUsesInTree addrDeps rmwDeps x e
  | .skip _ _ k | .group _ _ k => countVarUsesInTree addrDeps rmwDeps x k
  | .jump _ _ _ _ args | .exit _ _ _ _ args | .ret _ _ _ args =>
    (tupVarIds args).foldl (fun n v => if Nat.beq v x then n + 1 else n) 0
  | .stop _ => 0

/-- Count `.jump` leaves in `t` exiting `loopSet` into a target whose `Entry.live` requires
`(.var x, .gpr r)` (without deduplicating multiple jumps to the same exit label). -/
private def countExitLiveEdges {I : Isa} (loopSet : Std.HashSet Nat)
    (curEntry : Trie (Entry I.Reg I.VReg I.Cond)) (x : Nat) (r : I.Reg) : Tree → Nat
  | .jump _ _ dst _ _ =>
    if loopSet.contains dst then 0
    else match curEntry.find? dst with
      | some enD =>
        if enD.live.any (fun (sa, loc) => symArgEq sa (.var x) && locEq loc (.gpr r)) then 1
        else 0
      | none => 0
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k | .group _ _ k =>
    countExitLiveEdges loopSet curEntry x r k
  | .jnz _ _ _ _ t e =>
    countExitLiveEdges loopSet curEntry x r t + countExitLiveEdges loopSet curEntry x r e
  | .ret .. | .exit .. | .stop _ => 0

/-- Find outer-loop GPR holders `(r, x, alreadyInSlot, exitLiveEdges)` live-through `loopBlks`
with zero uses/defs inside `loopBlks`, sorted by lowest boundary eviction cost first. -/
private def findEvictableHolders (I : Isa) (candsPool : List I.Reg) (loopBlks : List Nat)
    (loopSet : Std.HashSet Nat) (blkMap : Std.HashMap Nat Tree)
    (bodyRegs : List I.Reg) (touchedVars : Std.HashSet Nat)
    (curEntry : Trie (Entry I.Reg I.VReg I.Cond)) (extHdrEntries : Nat) :
    List (I.Reg × Nat × Bool × Nat) :=
  let raw := candsPool.filterMap fun r =>
    if I.frame.scratch.contains r || bodyRegs.contains r then none
    else
      -- Every block in `loopBlks` must hold the exact same single variable `x` in `.gpr r`.
      let checkBlk (b : Nat) : Option Nat :=
        match curEntry.find? b with
        | none => none
        | some en =>
          let hits : List SymArg := en.live.filterMap fun (sa, loc) =>
            if locEq loc (.gpr r) then some sa else none
          match hits with
          | [.var x] => some x
          | _ => none
      match loopBlks with
      | [] => none
      | b0 :: rest =>
        (checkBlk b0).bind fun x =>
          if touchedVars.contains x ||
              !(rest.all fun b => checkBlk b == some x) then none
          else
            let alreadyInSlot := loopBlks.all fun b =>
              match curEntry.find? b with
              | some en => en.live.any fun (sa, loc) =>
                  match sa, loc with
                  | .var y, .slot _ w => Nat.beq y x && slotWidthEq w .w64
                  | _, _ => false
              | none => false
            let exitLiveEdges := loopBlks.foldl (fun n b =>
              match blkMap.get? b with
              | none => n
              | some body => n + countExitLiveEdges loopSet curEntry x r body) 0
            some (r, x, alreadyInSlot, exitLiveEdges)
  raw.mergeSort fun a b =>
    let ca := (if a.2.2.1 then 0 else extHdrEntries) + a.2.2.2
    let cb := (if b.2.2.1 then 0 else extHdrEntries) + b.2.2.2
    Nat.ble ca cb

private def preHasSlotReload {I : Isa} (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (sv ip : Nat) : Bool :=
  match pre.find? ip with
  | none => false
  | some ps => ps.moves.any fun | .ld _ i => Nat.beq i sv | _ => false

/-- True when `t` contains an explicit `.ld _ sv` reload move in `pre` (excluding `.group` defs). -/
private def treeHasSlotReload {I : Isa} (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (sv : Nat) : Tree → Bool
  | .let_ _ ip _ _ _ k | .load _ ip _ _ _ k | .store _ ip _ _ _ k
  | .call _ ip _ _ _ _ _ k | .skip _ ip k =>
    preHasSlotReload pre sv ip || treeHasSlotReload pre sv k
  | .jnz _ ip _ _ t1 t2 =>
    preHasSlotReload pre sv ip || treeHasSlotReload pre sv t1 || treeHasSlotReload pre sv t2
  | .group _ _ k => treeHasSlotReload pre sv k
  | .jump _ ip _ _ _ | .ret _ ip _ _ | .exit _ ip _ _ _ => preHasSlotReload pre sv ip
  | .stop _ => false

/-- Evict variable `x` from register `r` across every block in `loopBlks` (reusing its existing
`.slot` when `alreadyInSlot = true`, reusing `evSlots[x]` if previously evicted, or allocating
fresh slot `nslots`). -/
private def evictRegInLoop {I : Isa} (loopBlks : List Nat) (r : I.Reg) (x : Nat)
    (alreadyInSlot : Bool) (nslots : Nat) (evSlots : Std.HashMap Nat Nat)
    (curEntry : Trie (Entry I.Reg I.VReg I.Cond)) :
    Trie (Entry I.Reg I.VReg I.Cond) × Nat × Std.HashMap Nat Nat :=
  let (slotOpt, nslots', evSlots') :=
    if alreadyInSlot then (none, nslots, evSlots)
    else match evSlots.get? x with
      | some s => (some s, nslots, evSlots)
      | none => (some nslots, nslots + 1, evSlots.insert x nslots)
  let entry' := loopBlks.foldl (fun m b =>
    match m.find? b with
    | none => m
    | some en =>
      let isTarget (sa : SymArg) (loc : I.Loc) : Bool :=
        symArgEq sa (.var x) && locEq loc (.gpr r)
      match slotOpt with
      | none =>
        let (lv', lz') :=
          if en.liveZ.length == en.live.length then
            let pairs := (en.live.zip en.liveZ).filter fun ((sa, loc), _) => !isTarget sa loc
            (pairs.map Prod.fst, pairs.map Prod.snd)
          else
            (en.live.filter fun (sa, loc) => !isTarget sa loc, en.liveZ)
        m.insert b { en with live := lv', liveZ := lz' }
      | some s =>
        let lv' := en.live.map fun (sa, loc) =>
          if isTarget sa loc then (sa, .slot s .w64) else (sa, loc)
        m.insert b { en with live := lv' }) curEntry
  (entry', nslots', evSlots')

/-- Append `(sa, .gpr r)` with `liveZ` flag `z` to every block in `loopBlks`. -/
private def addRegLiveInLoop {I : Isa} (loopBlks : List Nat) (sa : SymArg) (r : I.Reg)
    (zOf : Entry I.Reg I.VReg I.Cond → Bool)
    (curEntry : Trie (Entry I.Reg I.VReg I.Cond)) : Trie (Entry I.Reg I.VReg I.Cond) :=
  loopBlks.foldl (fun m b =>
    match m.find? b with
    | none => m
    | some en =>
      let addZ := if en.liveZ.isEmpty then [] else [zOf en]
      m.insert b { en with
        live := en.live ++ [(sa, .gpr r)]
        liveZ := en.liveZ ++ addZ }) curEntry

/-- Lookup existing `liveZ` flag for `(.var v, .slot sv .w64)` in `en`. -/
private def slotLiveZOf {I : Isa} (en : Entry I.Reg I.VReg I.Cond) (v sv : Nat) : Bool :=
  if en.liveZ.length != en.live.length then false
  else (en.live.zip en.liveZ).any fun ((sa, loc), z) =>
    z && symArgEq sa (.var v) && locEq loc (.slot sv .w64)

/-- Pass 2 of `hoistLoopConsts`: promote spilled loop-invariant scalar GPR variables into GPRs
inside single-entry inner loops by using spare GPRs or evicting 0-inner-use outer-loop GPR/CSR
holders with low exit-reload cost (skipping eviction for already memory-folded x64 compares). -/
private def promoteHotLoopSlots (I : Isa) (isWide : Bool) (tys : Trie Ty)
    (addrDeps rmwDeps : Trie (List Nat)) (gprPool csPool : List I.Reg)
    (pre : Trie (PreStep I.Reg I.VReg I.Cond)) (elide : Trie Bool)
    (dest : Trie I.Loc) (blkMap : Std.HashMap Nat Tree) (blkParams : Std.HashMap Nat (List Nat))
    (tRoot : Tree) (tBlocks : List (Nat × List (Nat × Ty) × Tree))
    (loopHdrsInner : List (Nat × Nat × List Nat))
    (entry0 : Trie (Entry I.Reg I.VReg I.Cond)) (nslots0 : Nat)
    (evSlots0 : Std.HashMap Nat Nat) :
    Trie (Entry I.Reg I.VReg I.Cond) × Nat :=
  let maxSz := if isWide then 24 else 16
  let (eOut, nsOut, _) := loopHdrsInner.foldl (fun (curEntry, curNs, curEvs) (sz, hdr, loopBlks) =>
    if sz > maxSz || !(loopBlks.all fun b => (curEntry.find? b).isSome) then
      (curEntry, curNs, curEvs)
    else
      let (eh0, es0) := countJumpsSplit hdr loopBlks tRoot
      let (extHdrEntries, extSideEntries) := tBlocks.foldl (fun (eh, es) (b, _, body) =>
        if loopBlks.contains b then (eh, es)
        else
          let (h1, s1) := countJumpsSplit hdr loopBlks body
          (eh + h1, es + s1)) (eh0, es0)
      if extSideEntries > 0 || extHdrEntries > 1 then (curEntry, curNs, curEvs)
      else
        let (bodyRegs, hasCall, _) := loopBlks.foldl (fun (us, hc, cs) b =>
          let usEn := match curEntry.find? b with
            | some en => (en.ploc.filterMap regOfLoc?) ++ us
            | none => us
          match blkMap.get? b with
          | some body => scanLoopTree I elide dest pre usEn hc cs body
          | none => (usEn, hc, cs)) ([], false, [])
        if hasCall && !isWide then (curEntry, curNs, curEvs)
        else
          let activePool := if hasCall then csPool else gprPool
          if activePool.isEmpty then (curEntry, curNs, curEvs)
          else
            let (usedVars, touchedVars0, writeSlots) := loopBlks.foldl (fun acc b =>
              let acc1 := match blkMap.get? b with
                | some body => scanLoopVarsAndSlots addrDeps rmwDeps pre body acc
                | none => acc
              let ps := blkParams.getD b []
              (acc1.1, addVarsSet acc1.2.1 ps, acc1.2.2)) ({}, {}, {})
            let hdrLive := match curEntry.find? hdr with | some en => en.live | none => []
            let hdrBody := blkMap.getD hdr (.stop 0)
            let slotCands0 : List (Nat × Bool × Nat × Nat) := hdrLive.filterMap fun (sa, loc) =>
              match sa, loc with
              | .var v, .slot sv w =>
                if !slotWidthEq w .w64 || !isGprTy I (tys.getD v i64) ||
                    !usedVars.contains v || writeSlots.contains sv then none
                else
                  let hdrUses := countVarUsesInTree addrDeps rmwDeps v hdrBody
                  let uCnt := loopBlks.foldl (fun n b =>
                    match blkMap.get? b with
                    | some body => n + countVarUsesInTree addrDeps rmwDeps v body
                    | none => n) 0
                  let useOk := if sz <= 2 && !hasCall then hdrUses >= 1 && uCnt >= 1
                               else uCnt >= 2
                  let inAll := useOk && loopBlks.all fun b =>
                    match curEntry.find? b with
                    | some en =>
                      en.live.any (fun (s', l') =>
                        symArgEq s' (.var v) && locEq l' (.slot sv .w64)) &&
                      !(en.live.any fun (s', l') =>
                        symArgEq s' (.var v) && (regOfLoc? l').isSome) &&
                      !(blkParams.getD b []).contains v
                    | none => false
                  if !inAll then none
                  else
                    let hasRl := !I.supportsCmpMem i64 || loopBlks.any fun b =>
                      match blkMap.get? b with
                      | some body => treeHasSlotReload pre sv body
                      | none => false
                    if !hasRl && uCnt <= 1 then none
                    else some (uCnt, hasRl, v, sv)
              | _, _ => none
            if slotCands0.isEmpty then (curEntry, curNs, curEvs)
            else
              let slotCands := slotCands0.mergeSort fun a b => Nat.ble b.1 a.1
              let liveRegs := loopBlks.foldl (fun rs b =>
                match curEntry.find? b with
                | some en => (en.live.filterMap fun (_, loc) => regOfLoc? loc) ++ rs
                | none => rs) bodyRegs
              let freePool := activePool.filter fun r =>
                !(liveRegs.contains r) && !(I.frame.scratch.contains r)
              let loopSet : Std.HashSet Nat :=
                loopBlks.foldl (fun s b => s.insert b) {}
              let evPool := if hasCall then csPool.reverse else gprPool
              let evCands := findEvictableHolders I evPool loopBlks loopSet blkMap
                bodyRegs touchedVars0 curEntry (max 1 extHdrEntries)
              let effEn := max 1 extHdrEntries
              let maxEv := if isWide then 2 else 1
              let rec tryEvict (ce : Trie (Entry I.Reg I.VReg I.Cond)) (ns : Nat)
                  (esMap : Std.HashMap Nat Nat) (uCnt : Nat) (hasRl : Bool) (v sv : Nat) :
                  List (I.Reg × Nat × Bool × Nat) →
                  Option (Trie (Entry I.Reg I.VReg I.Cond) × Nat × Std.HashMap Nat Nat ×
                    List (I.Reg × Nat × Bool × Nat))
                | [] => none
                | (er, x, inS, nEx) :: evRest =>
                  let maxEx := if isWide && uCnt >= 3 then 3 else 1
                  let ok := (inS || (effEn == 1 && nEx <= maxEx)) && (hasRl || inS)
                  if !ok then tryEvict ce ns esMap uCnt hasRl v sv evRest
                  else
                    let (ce1, ns1, es1) := evictRegInLoop loopBlks er x inS ns esMap ce
                    let ce2 := addRegLiveInLoop loopBlks (.var v) er (slotLiveZOf · v sv) ce1
                    some (ce2, ns1, es1, evRest)
              let rec go (ce : Trie (Entry I.Reg I.VReg I.Cond)) (ns evUsed : Nat)
                  (esMap : Std.HashMap Nat Nat) (fr : List I.Reg)
                  (evs : List (I.Reg × Nat × Bool × Nat)) :
                  List (Nat × Bool × Nat × Nat) →
                  Trie (Entry I.Reg I.VReg I.Cond) × Nat × Std.HashMap Nat Nat
                | [] => (ce, ns, esMap)
                | (uCnt, hasRl, v, sv) :: rest =>
                  -- Prefer spare GPR (on wide targets any free reg; on narrow >= 1 headroom).
                  match (match fr with
                    | r :: frRest => if isWide || !frRest.isEmpty then some (r, frRest) else none
                    | [] => none) with
                  | some (r, frRest) =>
                    let ce1 := addRegLiveInLoop loopBlks (.var v) r (slotLiveZOf · v sv) ce
                    go ce1 ns evUsed esMap frRest evs rest
                  | none =>
                    if evUsed >= maxEv || (!hasRl && !isWide) then (ce, ns, esMap)
                    else match tryEvict ce ns esMap uCnt hasRl v sv evs with
                      | none => (ce, ns, esMap)
                      | some (ce2, ns1, es1, evRest) =>
                        go ce2 ns1 (evUsed + 1) es1 fr evRest rest
              go curEntry curNs 0 curEvs freePool evCands slotCands)
    (entry0, nslots0, evSlots0)
  (eOut, nsOut)

/-- Hoist multi-use, multi-instruction, or single-entry loop constants (including store imms)
into unused GPRs / already-saved CSRs (or evicted 0-inner-use outer-loop GPRs/CSRs when
profitable), then promote spilled loop-invariant GPRs inside hot inner loops via `Entry.live`.
Returns `(entry', nslots')`. -/
def hoistLoopConsts (I : Isa) (gReg : Trie I.Reg) (gAlloc usedCs : List Nat)
    (loops : Trie Bool) (loopReach : Trie (List Nat)) (elide : Trie Bool)
    (dest : Trie I.Loc) (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (entry : Trie (Entry I.Reg I.VReg I.Cond))
    (tBlocks : List (Nat × List (Nat × Ty) × Tree))
    (tys : Trie Ty := .empty) (nslots0 : Nat := 0) (tRoot : Tree := .stop 0)
    (addrDeps : Trie (List Nat) := .empty) (rmwDeps : Trie (List Nat) := .empty) :
    Trie (Entry I.Reg I.VReg I.Cond) × Nat :=
  let entry := refinePostColorZextEntries I gReg usedCs elide dest pre entry tBlocks
  if tBlocks.isEmpty || (usedCs.isEmpty && gAlloc.isEmpty) then (entry, nslots0)
  else
    let (blkMap, blkParams, blkPos, _) := tBlocks.foldl
      (fun (m, pm, pos, idx) (l, ps, body) =>
        (m.insert l body, pm.insert l (ps.map Prod.fst), pos.insert l idx, idx + 1))
      (({} : Std.HashMap Nat Tree), ({} : Std.HashMap Nat (List Nat)),
       ({} : Std.HashMap Nat Nat), 0)
    let loopHdrs0 := tBlocks.filterMap fun (l, _, _) =>
      if loops.getD l false then
        let cand := union [l] (loopReach.getD l [])
        let lbs := naturalLoopBody l (blkPos.getD l 0) blkPos loops cand blkMap
        some (lbs.length, l, lbs)
      else none
    -- Outermost first so outer loops claim shared constants over larger regions cleanly.
    let loopHdrs := loopHdrs0.mergeSort fun a b => Nat.ble b.1 a.1
    let gprPool := (gAlloc.reverse ++ usedCs).filterMap fun rid => gReg.find? rid
    let csPool := usedCs.filterMap fun rid => gReg.find? rid
    let isWide := Nat.ble 12 gAlloc.length
    let (entry1, nslots1, evSlots1) := loopHdrs.foldl
      (fun (curEntry, curNs, curEvs) (_, hdr, loopBlks) =>
        if !(loopBlks.all fun b => (curEntry.find? b).isSome) then (curEntry, curNs, curEvs)
        else
          let (eh0, es0) := countJumpsSplit hdr loopBlks tRoot
          let (extHdrEntries, extSideEntries) := tBlocks.foldl (fun (eh, es) (b, _, body) =>
            if loopBlks.contains b then (eh, es)
            else
              let (h1, s1) := countJumpsSplit hdr loopBlks body
              (eh + h1, es + s1)) (eh0, es0)
          if extSideEntries > 0 then (curEntry, curNs, curEvs)
          else
            let alreadyHoisted : List (BitVec 64) :=
              match curEntry.find? hdr with
              | some en => en.live.filterMap fun (sa, loc) =>
                  match sa, loc with
                  | .immBits _ c, .gpr _ => some c
                  | _, _ => none
              | none => []
            let (bodyRegs, hasCall, rawCands) := loopBlks.foldl (fun (us, hc, cs) b =>
              let usEn := match curEntry.find? b with
                | some en => (en.ploc.filterMap regOfLoc?) ++ us
                | none => us
              match blkMap.get? b with
              | some body => scanLoopTree I elide dest pre usEn hc cs body
              | none => (usEn, hc, cs)) ([], false, [])
            if rawCands.isEmpty then (curEntry, curNs, curEvs)
            else
              let usedRegs := loopBlks.foldl (fun rs b =>
                match curEntry.find? b with
                | some en => (en.live.filterMap fun (_, loc) => regOfLoc? loc) ++ rs
                | none => rs) bodyRegs
              let freeAll := gprPool.filter fun r =>
                !(usedRegs.contains r) && !(I.frame.scratch.contains r)
              let pool := (if hasCall then csPool else gprPool).filter fun r =>
                !(usedRegs.contains r) && !(I.frame.scratch.contains r)
              let effEntries := max 1 extHdrEntries
              let agg := rawCands.foldl (fun acc (c, cost) => insertConstCount acc c cost) []
              let worthy := (agg.filter fun (c, uses, totCost) =>
                !(alreadyHoisted.contains c) &&
                  ((Nat.ble 2 totCost && (Nat.ble 2 uses || Nat.ble effEntries 2)) ||
                   (Nat.ble 1 totCost && Nat.ble effEntries 1))).mergeSort
                fun a b => Nat.ble b.2.2 a.2.2
              if worthy.isEmpty then (curEntry, curNs, curEvs)
              else
                let singleCost (c : BitVec 64) : Nat := match I.frame.allocatable.head? with
                  | some r0 => (I.gpr.movi r0 c).length
                  | none => 1
                let hasCost3 := worthy.any fun (c, _, _) => Nat.ble 3 (singleCost c)
                let maxHoist :=
                  if isWide && hasCost3 then 5
                  else if hasCall then 3
                  else if Nat.ble 6 pool.length then 3
                  else 2
                let headroom :=
                  if isWide || freeAll.length > pool.length then pool.length else pool.length - 1
                let freeBudget := min maxHoist headroom
                let rec assign :
                    List (BitVec 64 × Nat × Nat) → List I.Reg → List (BitVec 64 × I.Reg)
                  | [], _ | _, [] => []
                  | (c, _, _) :: cs, r :: rs => (c, r) :: assign cs rs
                let chosenFree := assign (worthy.take freeBudget) pool
                let curEntry1 := chosenFree.foldl (fun m (c, r) =>
                  addRegLiveInLoop loopBlks (.immBits 64 c) r (fun _ => false) m) curEntry
                let remBudget := maxHoist - chosenFree.length
                let remWorthy := worthy.drop chosenFree.length
                if remBudget == 0 || remWorthy.isEmpty || extHdrEntries > 2 then
                  (curEntry1, curNs, curEvs)
                else
                  let isInnerLoop :=
                    loopHdrs0.any fun (_, oh, olbs) => oh != hdr && olbs.contains hdr
                  let minEvCost := if !hasCall && isInnerLoop then 1 else 2
                  let wantEvict := remWorthy.filter fun (c, _, _) =>
                    let sc := singleCost c
                    Nat.ble 3 sc || (isWide && Nat.ble minEvCost sc && Nat.ble effEntries 1)
                  if wantEvict.isEmpty then (curEntry1, curNs, curEvs)
                  else
                    let (_, touchedVars, _) := loopBlks.foldl (fun acc b =>
                      let acc1 := match blkMap.get? b with
                        | some body => scanLoopVarsAndSlots addrDeps rmwDeps pre body acc
                        | none => acc
                      let ps := blkParams.getD b []
                      (acc1.1, addVarsSet acc1.2.1 ps, acc1.2.2)) ({}, {}, {})
                    let loopSet : Std.HashSet Nat :=
                      loopBlks.foldl (fun s b => s.insert b) {}
                    let evPool := if hasCall then csPool.reverse else gprPool
                    let evCands := findEvictableHolders I evPool loopBlks loopSet blkMap
                      bodyRegs touchedVars curEntry1 effEntries
                    let rec assignEv (ce : Trie (Entry I.Reg I.VReg I.Cond)) (ns rem : Nat)
                        (esMap : Std.HashMap Nat Nat) (evs : List (I.Reg × Nat × Bool × Nat)) :
                        List (BitVec 64 × Nat × Nat) →
                        Trie (Entry I.Reg I.VReg I.Cond) × Nat × Std.HashMap Nat Nat
                      | [] => (ce, ns, esMap)
                      | (c, _, _) :: rest =>
                        if rem == 0 then (ce, ns, esMap)
                        else match evs with
                          | [] => (ce, ns, esMap)
                          | (r, x, inS, nEx) :: evRest =>
                            let sc := singleCost c
                            let ok := (Nat.ble 3 sc && (inS || nEx <= 2)) ||
                              (isWide && Nat.ble minEvCost sc && effEntries <= 1 &&
                                (inS || nEx <= 1))
                            if !ok then assignEv ce ns rem esMap evRest ((c, 0, 0) :: rest)
                            else
                              let (ce1, ns1, es1) := evictRegInLoop loopBlks r x inS ns esMap ce
                              let ce2 :=
                                addRegLiveInLoop loopBlks (.immBits 64 c) r (fun _ => false) ce1
                              assignEv ce2 ns1 (rem - 1) es1 evRest rest
                    assignEv curEntry1 curNs remBudget curEvs evCands wantEvict)
      (entry, nslots0, ({} : Std.HashMap Nat Nat))
    -- Pass 2: inner-loop hot-slot promotion (innermost first).
    let loopHdrsInner := loopHdrs0.mergeSort fun a b => Nat.ble a.1 b.1
    promoteHotLoopSlots I isWide tys addrDeps rmwDeps gprPool csPool pre elide dest blkMap
      blkParams tRoot tBlocks loopHdrsInner entry1 nslots1 evSlots1


/-- Collect `(ip, imm64)` occurrences with `cost >= 3` inside straight-line segments (resetting at
`.call` and recursing independently into `.jnz` arms). -/
private def collectSegImms3 (I : Isa) (elide : Trie Bool) (singleCost : BitVec 64 → Nat) :
    Tree → List (Nat × BitVec 64) → List (List (Nat × BitVec 64))
  | .let_ _ ip _ _ op k, cur =>
    let cur1 :=
      if elide.getD ip false then cur
      else
        let { sig := _, code, args } := op
        let rec addImm : {ss : List Ty} → Nat → Tup (Arg VNat) ss →
            List (Nat × BitVec 64) → List (Nat × BitVec 64)
          | [], _, _, cs => cs
          | .bits w :: _, idx, (.imm c, rest), cs =>
            let c64 := c.setWidth 64
            let cs' :=
              if Nat.ble w 64 && c64 != 0#64 &&
                  I.gpr.prefersRegImm code idx w c64 &&
                  Nat.ble 3 (singleCost c64) then
                (ip, c64) :: cs
              else cs
            addImm (idx + 1) rest cs'
          | _ :: _, idx, (_, rest), cs => addImm (idx + 1) rest cs
        addImm 0 args cur
    collectSegImms3 I elide singleCost k cur1
  | .store _ ip t v _ k, cur =>
    let cur1 :=
      if elide.getD ip false then cur
      else match t, v with
        | .bits w, .imm c =>
          let c64 := c.setWidth 64
          if Nat.ble w 64 && c64 != 0#64 && I.gpr.preferStoreRegImm w c64 &&
              Nat.ble 3 (singleCost c64) then
            (ip, c64) :: cur
          else cur
        | _, _ => cur
    collectSegImms3 I elide singleCost k cur1
  | .load _ _ _ _ _ k, cur | .skip _ _ k, cur | .group _ _ k, cur =>
    collectSegImms3 I elide singleCost k cur
  | .call _ _ _ _ _ _ _ k, cur =>
    let segs := collectSegImms3 I elide singleCost k []
    if cur.isEmpty then segs else cur.reverse :: segs
  | .jnz _ _ _ _ t e, cur =>
    let sT := collectSegImms3 I elide singleCost t []
    let sE := collectSegImms3 I elide singleCost e []
    let rest := sT ++ sE
    if cur.isEmpty then rest else cur.reverse :: rest
  | _, cur => if cur.isEmpty then [] else [cur.reverse]

/-- True if any flag loc appears in `dest` within `t` (excluding `.group` sub-blocks). -/
private def treeHasFlagDest {I : Isa} (dest : Trie I.Loc) : Tree → Bool
  | .let_ _ _ nv0 ts _ k =>
    (List.range ts.length).any (fun i =>
      match dest.find? (nv0 + i) with | some (.flag _) => true | _ => false) ||
    treeHasFlagDest dest k
  | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .call _ _ _ _ _ _ _ k
  | .skip _ _ k | .group _ _ k => treeHasFlagDest dest k
  | .jnz _ _ _ _ t e => treeHasFlagDest dest t || treeHasFlagDest dest e
  | _ => false

/-- Intra-block repeated `imm64` (`cost >= 3`) reuse: when a multi-insn 64-bit constant appears
`>= 2` times in the same call-free straight-line segment of a block and a block-free non-scratch
GPR is available (with no live flags in the block), materialize it once via `PreStep.movi`. -/
def reuseBlockImms (I : Isa) (gReg : Trie I.Reg) (gAlloc usedCs : List Nat)
    (elide : Trie Bool) (dest : Trie I.Loc)
    (entry : Trie (Entry I.Reg I.VReg I.Cond))
    (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (tBlocks : List (Nat × List (Nat × Ty) × Tree)) :
    Trie (PreStep I.Reg I.VReg I.Cond) :=
  if (I.gpr.preferRegImmArg?.isNone && I.gpr.preferRegImm?.isNone) || tBlocks.isEmpty then pre
  else
    let singleCost (c : BitVec 64) : Nat := match I.frame.allocatable.head? with
      | some r0 => (I.gpr.movi r0 c).length
      | none => 1
    let gprPool := (gAlloc.reverse ++ usedCs).filterMap fun rid => gReg.find? rid
    tBlocks.foldl (fun curPre (l, _, body) =>
      match entry.find? l with
      | none => curPre
      | some en =>
        let hasEntryFlag :=
          en.live.any (fun (_, loc) => match loc with | .flag _ => true | _ => false) ||
          en.ploc.any (fun loc => match loc with | .flag _ => true | _ => false)
        if hasEntryFlag || treeHasFlagDest dest body then curPre
        else
          let segs := collectSegImms3 I elide singleCost body []
          if !(segs.any fun seg => seg.length >= 2) then curPre
          else
            let alreadyHoisted : List (BitVec 64) := en.live.filterMap fun (sa, loc) =>
              match sa, loc with | .immBits _ c, .gpr _ => some c | _, _ => none
            let enRegs := (en.live.filterMap fun (_, loc) => regOfLoc? loc) ++
              (en.ploc.filterMap regOfLoc?)
            let (usedRegs, _, _) := scanLoopTree I elide dest curPre enRegs false [] body
            let freeRegs := gprPool.filter fun r =>
              !(usedRegs.contains r) && !(I.frame.scratch.contains r)
            if freeRegs.isEmpty then curPre
            else
              (segs.foldl (fun (pAcc, fr) seg =>
                let counts := seg.foldl (fun (m : List (BitVec 64 × Nat × Nat)) (ip, c) =>
                  if alreadyHoisted.contains c then m
                  else match m.find? fun (c', _, _) => c' == c with
                    | some _ => m.map fun (c', fi, cnt) =>
                        if c' == c then (c', fi, cnt + 1) else (c', fi, cnt)
                    | none => m ++ [(c, ip, 1)]) []
                let reps := counts.filter fun (_, _, cnt) => Nat.ble 2 cnt
                reps.foldl (fun (pA, fR) (c, firstIp, _) =>
                  match fR with
                  | [] => (pA, [])
                  | r :: fRest =>
                    let ps0 := pA.getD firstIp {}
                    let ps1 : PreStep I.Reg I.VReg I.Cond :=
                      { ps0 with moves := .movi r c :: ps0.moves }
                    (pA.insert firstIp ps1, fRest)) (pAcc, fr)) (curPre, freeRegs)).1) pre

private def argIncUse (arr : Array Nat) {t : Ty} : Arg VNat t → Array Nat
  | .var x => if x < arr.size then arr.modify x (· + 1) else arr
  | .imm _ => arr

private def tupIncUses (arr : Array Nat) : {ts : List Ty} → Tup (Arg VNat) ts → Array Nat
  | [], () => arr
  | _ :: _, (a, as) => tupIncUses (argIncUse arr a) as

private def incVarId (arr : Array Nat) (x : Nat) : Array Nat :=
  if x < arr.size then arr.modify x (· + 1) else arr

private def argCountVar (x : Nat) {t : Ty} : Arg VNat t → Nat
  | .var y => if Nat.beq x y then 1 else 0
  | .imm _ => 0

private def tupCountVar (x : Nat) : {ts : List Ty} → Tup (Arg VNat) ts → Nat
  | [], () => 0
  | _ :: _, (a, as) => argCountVar x a + tupCountVar x as

private def incExtraDeps (arr : Array Nat) (ds : List Nat) (skip : Nat → Bool) : Array Nat :=
  ds.foldl (fun a x => if skip x then a else incVarId a x) arr

mutual
private def countRawTreeUsesGo (elide : Trie Bool) (addrDeps rmwDeps : Trie (List Nat)) :
    Tree → Array Nat → Array Nat
  | .let_ _ ip _ _ op k, arr =>
    let arr1 := tupIncUses arr op.args
    let arr2 := if elide.getD ip false then arr1
      else match addrDeps.find? ip with
        | some ds => incExtraDeps arr1 ds (fun x => tupCountVar x op.args != 0)
        | none => arr1
    countRawTreeUsesGo elide addrDeps rmwDeps k arr2
  | .load _ ip _ _ a k, arr =>
    let arr1 := argIncUse arr a
    let arr2 := if elide.getD ip false then arr1
      else match addrDeps.find? ip with
        | some ds => incExtraDeps arr1 ds (fun x => argCountVar x a != 0)
        | none => arr1
    countRawTreeUsesGo elide addrDeps rmwDeps k arr2
  | .store _ ip _ v a k, arr =>
    let arr1 := argIncUse (argIncUse arr v) a
    let arr2 := if elide.getD ip false then arr1
      else
        let extra := addrDeps.getD ip [] ++ rmwDeps.getD ip []
        if extra.isEmpty then arr1
        else incExtraDeps arr1 extra (fun x => argCountVar x v != 0 || argCountVar x a != 0)
    countRawTreeUsesGo elide addrDeps rmwDeps k arr2
  | .call _ _ _ _ _ _ args k, arr =>
    countRawTreeUsesGo elide addrDeps rmwDeps k (tupIncUses arr args)
  | .jnz _ _ cx _ t e, arr =>
    countRawTreeUsesGo elide addrDeps rmwDeps e
      (countRawTreeUsesGo elide addrDeps rmwDeps t (incVarId arr cx))
  | .skip _ _ k, arr => countRawTreeUsesGo elide addrDeps rmwDeps k arr
  | .jump _ _ _ _ args, arr => tupIncUses arr args
  | .ret _ _ _ vs, arr => tupIncUses arr vs
  | .exit _ _ _ _ args, arr => tupIncUses arr args
  | .stop _, arr => arr
  | .group _ bs k, arr =>
    countRawTreeUsesGoB elide addrDeps rmwDeps bs (countRawTreeUsesGo elide addrDeps rmwDeps k arr)

private def countRawTreeUsesGoB (elide : Trie Bool) (addrDeps rmwDeps : Trie (List Nat)) :
    TreeBlocks → Array Nat → Array Nat
  | .nil, arr => arr
  | .cons _ _ b bs, arr =>
    countRawTreeUsesGoB elide addrDeps rmwDeps bs (countRawTreeUsesGo elide addrDeps rmwDeps b arr)
end

private def entryLiveMask {I : Isa} (entry : Trie (Entry I.Reg I.VReg I.Cond))
    (nl nv : Nat) : Array Bool := Id.run do
  let mut mask := Array.replicate nv false
  for l in [0:nl] do
    if let some en := entry.find? l then
      for (sa, _) in en.live do
        if let .var x := sa then
          if x < mask.size then mask := mask.set! x true
  mask

mutual
private def scanDeferTree (I : Isa) (useCnt : Array Nat) (inEntry : Array Bool) :
    Tree → Trie Bool × Trie Bool → Trie Bool × Trie Bool
  | .let_ _ ip nv0 ts op k, (dj, dl) =>
    let dj' := match ts, k with
      | [.bool], .jnz _ _ cx _ _ _ =>
        if Nat.beq cx nv0 && useCnt.getD nv0 0 == 1 && !inEntry.getD nv0 false then
          dj.insert ip true
        else dj
      | _, _ => dj
    let dl' :=
      if !Rega.isLeaDeferCand I.gpr.deferShiftAlu I.gpr.selectNeg?.isSome
          I.gpr.mulAdd?.isSome op.code then dl
      else match ts, k with
        | [_], .let_ _ _ _ _ op2 _ =>
          if !inEntry.getD nv0 false && useCnt.getD nv0 0 == tupCountVar nv0 op2.args then
            dl.insert ip true
          else dl
        | _, _ => dl
    scanDeferTree I useCnt inEntry k (dj', dl')
  | .load _ _ _ _ _ k, acc | .store _ _ _ _ _ k, acc | .call _ _ _ _ _ _ _ k, acc
  | .skip _ _ k, acc => scanDeferTree I useCnt inEntry k acc
  | .jnz _ _ _ _ t e, acc =>
    scanDeferTree I useCnt inEntry t (scanDeferTree I useCnt inEntry e acc)
  | .group _ bs k, acc =>
    scanDeferTreeB I useCnt inEntry bs (scanDeferTree I useCnt inEntry k acc)
  | _, acc => acc

private def scanDeferTreeB (I : Isa) (useCnt : Array Nat) (inEntry : Array Bool) :
    TreeBlocks → Trie Bool × Trie Bool → Trie Bool × Trie Bool
  | .nil, acc => acc
  | .cons _ _ b bs, acc =>
    scanDeferTreeB I useCnt inEntry bs (scanDeferTree I useCnt inEntry b acc)
end

/-- Compute `deferJnz` and `deferLea` in `O(N)` over the un-elided `Live.Tree` `t0`, counting
additional non-syntactic root uses introduced by `addrDeps`/`rmwDeps` on non-elided consumers. -/
def fastAddDeferHints {I : Isa} (h : I.Hints) (t0 : Tree) (nv nl : Nat)
    (addrDeps rmwDeps : Trie (List Nat) := .empty) : I.Hints :=
  let useCnt := countRawTreeUsesGo h.elide addrDeps rmwDeps t0 (Array.replicate nv 0)
  let inEntry := entryLiveMask (I := I) h.entry nl nv
  let (dj, dl) := scanDeferTree I useCnt inEntry t0 (.empty, .empty)
  { h with deferJnz := dj, deferLea := dl }

private def markBadArr (bad : Array Bool) (xs : List Nat) : Array Bool :=
  xs.foldl (fun a x => setArrBool a x true) bad

mutual
private def scanTruncUsesGo (addrDeps rmwDeps : Trie (List Nat)) :
    Tree → Array Bool × List (Nat × Nat) → Array Bool × List (Nat × Nat)
  | .let_ _ ip nv0 ts op k, (bad, cands) =>
    let bad1 := markBadArr bad (addrDeps.getD ip (opVarIds op))
    let cands1 :=
      let { sig := _, code, args } := op
      match ts, code, args with
      | [_], .trunc m n, (.var _, ()) =>
        if Nat.ble n 32 && Nat.blt n m then (ip, nv0) :: cands else cands
      | _, _, _ => cands
    scanTruncUsesGo addrDeps rmwDeps k (bad1, cands1)
  | .load _ ip _ _ a k, (bad, cands) =>
    scanTruncUsesGo addrDeps rmwDeps k (markBadArr bad (addrDeps.getD ip (argVarIds a)), cands)
  | .store _ ip t v a k, (bad, cands) =>
    let bad1 :=
      if (rmwDeps.find? ip).isSome then
        markBadArr bad (storeVarIds addrDeps rmwDeps ip v a)
      else
        let badA := markBadArr bad (addrDeps.getD ip (argVarIds a))
        let narrow := match t with | .bits sw => Nat.ble sw 32 | _ => false
        if narrow then badA else markBadArr badA (argVarIds v)
    scanTruncUsesGo addrDeps rmwDeps k (bad1, cands)
  | .call _ _ _ _ _ _ args k, (bad, cands) =>
    scanTruncUsesGo addrDeps rmwDeps k (markBadArr bad (tupVarIds args), cands)
  | .jnz _ _ cx _ t e, acc =>
    let acc1 := (markBadArr acc.1 [cx], acc.2)
    scanTruncUsesGo addrDeps rmwDeps e (scanTruncUsesGo addrDeps rmwDeps t acc1)
  | .skip _ _ k, acc => scanTruncUsesGo addrDeps rmwDeps k acc
  | .jump _ _ _ _ args, (bad, cands) => (markBadArr bad (tupVarIds args), cands)
  | .ret _ _ _ vs, (bad, cands) => (markBadArr bad (tupVarIds vs), cands)
  | .exit _ _ _ _ args, (bad, cands) => (markBadArr bad (tupVarIds args), cands)
  | .stop _, acc => acc
  | .group _ bs k, acc =>
    scanTruncUsesGoB addrDeps rmwDeps bs (scanTruncUsesGo addrDeps rmwDeps k acc)

private def scanTruncUsesGoB (addrDeps rmwDeps : Trie (List Nat)) :
    TreeBlocks → Array Bool × List (Nat × Nat) → Array Bool × List (Nat × Nat)
  | .nil, acc => acc
  | .cons _ _ b bs, acc =>
    scanTruncUsesGoB addrDeps rmwDeps bs (scanTruncUsesGo addrDeps rmwDeps b acc)
end

/-- Pre-scan `t` for `.trunc m n` (`n ≤ 32`) ops whose result is ONLY ever used as the stored
value of a non-RMW `.store` of width `≤ 32` (never a jump arg, `zext` operand, or address index),
returning `(lazyTruncVars, lazyTruncIps)`. -/
def storeOnlyTruncScan (addrDeps rmwDeps : Trie (List Nat)) (nv : Nat) (t : Tree) :
    Trie Bool × Trie Bool :=
  let (bad, cands) := scanTruncUsesGo addrDeps rmwDeps t (Array.replicate nv false, [])
  cands.foldl (fun (vs, ips) (ip, x) =>
    if bad.getD x false then (vs, ips)
    else (vs.insert x true, ips.insert ip true)) (.empty, .empty)

end Spill
end LeanQbe.T
