module

public import LeanQbe.T.Live
public import LeanQbe.T.LiveW62
public import LeanQbe.T.SpillFlags
public import LeanQbe.T.SpillEmit
public import LeanQbe.T.SpillCoalesce
public import LeanQbe.T.SpillW62
public import LeanQbe.T.SpillFast
public import LeanQbe.T.SpillRemat

/-!
# Priority Graph-Coloring Register Allocator & Spilling Oracle (untrusted)

Priority graph-coloring register allocator over typed banks (`GPR` + `Vec` + local
flag hints): scoped loop-depth & branch-discounted weights, exact dual reload/def pressure points
with callee-saved/flag credit, identity self-jump filtering, dying-operand 2-address + block-edge
coalescing with parallel-move conflict avoidance, per-call live-range splitting (lazy for cold
calls inside or outside loops, eager-backed for loop-crossing invariants), straight-line dead
spill-store elision and spilled-operand register caching, slot-direct block parameters,
`VariantHint.disp` (`lea`) probing, and GPR/Vec parallel-move cycle breaking.

`Spill.Cfg` adds five spill-placement refinements: slot-home stores are deferred past
straight-line code and sunk into `jnz` arms (`sink`), hot join parameters stay out of
slot-direct `Entry.ploc` (`joinGuard`), a spilled variable keeps a soft cache register that
later-colored interfering variables avoid (`cacheHint`), a block may take a spilled live-in
in the register its predecessors hold it in (`regEntry`), and a variable that would be spilled
may instead keep a register outside some `jnz` arms or loops where it is unused, being evicted
to a backup slot on entry and reloaded at their exits (`armEvict`, with `armLoops` for loop
regions and, off by default, `armX` for call-crossing variables).

A spilled operand of a compare / ALU op is read from its slot directly (`Rega.trySlotOp`)
unless it is reused later in the same straight-line region; values that are merely live into a
jump target do not count as reused.

Untrusted: `Rega.lowerFn` checks every hint, so any heuristic bug can only fail lowering.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Spill

open Live Rega SpillFlags

/-! ## Interference, Weights, Pressure Points, and Priority Coloring -/

/-- Gathered weights; `gprPts` records `(budget, liveThrough, creditVars)` where coloring any
`u ∈ creditVars` with a callee-saved register credits `+1` back to that point's caller-saved
budget; `callW` records `(mult, vars live across a call)`; `loopCall` marks vars crossing a call
inside a loop; `defWT` records each var's definition weight; `isBP` marks block parameters;
`brW` records `(mult, multThen, multElse)` of every `jnz`. -/
structure GatherAcc where
  (weights defInterf callW : List (Nat × List Nat) := [])
  (gprPts : List (Nat × List Nat × List Nat) := [])
  (gprPtBlks : List (Option Nat) := [])
  (gprPtIps : List Nat := [])
  (vecPts : List (Nat × List Nat) := [])
  (abiGpr abiVec affEdges antiEdges : List (Nat × Nat × Nat) := [])
  (antiJumps : List (Nat × List (Option Nat) × List Nat) := [])
  (loopCall : Trie Bool := .empty)
  (defWT : Trie Nat := .empty)
  (isBP : Trie Bool := .empty)
  (brW : Trie (Nat × Nat × Nat) := .empty)
  (jmpW inW : Trie Nat := .empty)
  (zextElide : Trie Nat := .empty)
  (zextEdges : List (Nat × Nat) := [])
  (invertJnz : Trie Bool := .empty)
  (ipW : Trie Nat := .empty)
  (ordCmp : Trie Bool := .empty)
  (ipWArr defWArr jmpWArr inWArr : Array Nat := #[])
  (isBPArr invertJnzArr ordCmpArr opUseArr : Array Bool := #[])
  (brWArr : Array (Option (Nat × Nat × Nat)) := #[])
  (zextElideArr : Array (Option Nat) := #[])

def addWeight (mult : Nat) (uses : List Nat) (ws : List (Nat × List Nat)) :
    List (Nat × List Nat) :=
  if uses.isEmpty then ws else (mult, uses) :: ws

/-- GPR pressure point: at most `nGpr - |creditVars|` of `vars` (`live \ creditVars`) may sit in
caller-saved registers initially; each var in `creditVars` assigned a CS register credits `+1` back
to this budget, guaranteeing `|non-CS creditVars|` free caller-saved registers for reload/def. -/
def addGprPtBlk (blk? : Option Nat) (ip : Nat) (allocLen : Nat) (creditVars vars : List Nat)
    (pts : List (Nat × List Nat × List Nat)) (blks : List (Option Nat)) (ips : List Nat) :
    List (Nat × List Nat × List Nat) × List (Option Nat) × List Nat :=
  let need := creditVars.length
  let b := allocLen - need
  if Nat.ble 1 need && Nat.ble (b + 1) vars.length then
    ((b, vars, creditVars) :: pts, blk? :: blks, ip :: ips)
  else (pts, blks, ips)

def addVecPt (allocLen need : Nat) (vars : List Nat) (pts : List (Nat × List Nat)) :
    List (Nat × List Nat) :=
  let b := allocLen - need
  if Nat.ble 1 need && Nat.ble (b + 1) vars.length then
    match pts with
    | (b0, vs0) :: pts' =>
      if vars == vs0 then (if Nat.ble (b + 1) b0 then (b, vs0) :: pts' else pts)
      else (b, vars) :: pts
    | [] => [(b, vars)]
  else pts

def splitBankArr {C : Type} (banks : Trie Bank) (flagHome : Trie C)
    (banksArr : Array Bank) (flagArr : Array Bool) (vs : List Nat) :
    List Nat × List Nat :=
  vs.foldl (fun (gs, vcs) x =>
    let isFl := if h : x < flagArr.size then flagArr[x] else (flagHome.find? x).isSome
    if isFl then (gs, vcs)
    else
      let bk := if h : x < banksArr.size then banksArr[x] else banks.getD x .gpr
      if bk.isVec then (gs, x :: vcs)
      else (x :: gs, vcs)) ([], [])

def isMulLea2Const {n : Nat} (c : BitVec n) : Bool :=
  let c64 := c.setWidth 64
  (Nat.beq n 32 || Nat.beq n 64) && (c64 == 6#64 || c64 == 10#64 || c64 == 12#64)

def mulLea2NextAddVar? {ts : List Ty} (nv0 : Nat) (op : Op VNat ts) (k : Tree) :
    Option (Nat × Nat) :=
  let { sig := _, code, args } := op
  let isM2 := match code, args with
    | .mul (.bits _), (.var _, .imm c, ()) | .mul (.bits _), (.imm c, .var _, ()) =>
      isMulLea2Const c
    | _, _ => false
  if !isM2 then none
  else match k with
    | .let_ _ _ nv2 [_] op2 k2 =>
      if natMem nv0 k2.lv then none
      else
        let { sig := _, code := c2, args := a2 } := op2
        match c2, a2 with
        | .add (.bits _), (.var a, .var b, ()) =>
          if Nat.beq a nv0 then some (nv2, b)
          else if Nat.beq b nv0 then some (nv2, a)
          else none
        | _, _ => none
    | _ => none

mutual
def gatherAtFastGo {I : Isa} (c : Ctx I) (banksArr : Array Bank) (flagArr : Array Bool)
    (jnzMap : Std.HashMap Nat JnzInfo) (blk? : Option Nat)
    (hotVars? : Option (Std.HashSet Nat) := none)
    (rematRoot : Trie Nat := .empty) (rematOpIps : Trie Bool := .empty)
    (blkZ32 : Trie (Trie Bool) := .empty) (lazyTruncVars : Trie Bool := .empty) :
    List Nat → Std.HashSet Nat → List Nat → Std.HashSet Nat → Nat → Nat → Trie Bool →
    Option (List Nat × List Nat) → List Nat → Tree → GatherAcc → GatherAcc
  | lps, lpsS, lr, lrS, mult, loopMult, isZ32, lvBank?, seen, .let_ lv ip nv0 ts op k, acc =>
    let la := k.lv
    let defs := defVarsRange nv0 ts.length
    let uses := dedup (c.addrDeps.getD ip (opVarIds op))
    let (isLazyTrunc, zextSrc?) :=
      gatherZextOrLazyTrunc? I.gpr.elideZext32 lazyTruncVars isZ32 nv0 defs op
    let isDistOp := (c.distinctOps.find? ip).isSome
    let aff0 := if isDistOp then acc.affEdges else match defs with
      | d0 :: _ =>
        (opAffVars op la).foldl (fun a (src, wf) => (d0, src, wf * mult) :: a) acc.affEdges
      | [] => acc.affEdges
    let aff := match zextSrc? with
      | some zx => (nv0, zx, 16 * mult) :: aff0
      | none => aff0
    let isRemOp := rematOpIps.getD ip false
    let baseDi := match mulLea2NextAddVar? nv0 op k with
      | some (nv2, y) => (nv2, [y]) :: (y, [nv2]) :: acc.defInterf
      | none => acc.defInterf
    let di :=
      if isDistOp then
        (nv0, union uses la) :: uses.foldl (fun d s => (s, [nv0]) :: d) baseDi
      else if !isRemOp && ts.length == 1 then
        if natMem nv0 la then
          let la' := match zextSrc? with | some zx => erase zx la | none => la
          (nv0, la') :: baseDi
        else baseDi
      else
        let laFor (x : Nat) := match zextSrc? with
          | some zx => if Nat.beq x nv0 then erase zx la else la
          | none => la
        defs.foldl (fun d x =>
          if isRemOp then (x, union defs (union (laFor x) uses)) :: d
          else if natMem x la || Nat.ble 2 defs.length then (x, union defs (laFor x)) :: d
          else d) baseDi
    let (gUse, vUse) := splitBankArr c.banks c.flagHome banksArr flagArr uses
    let (gDef, vDef) := splitBankArr c.banks c.flagHome banksArr flagArr defs
    let (gLv, vLv) :=
      if gUse.isEmpty && vUse.isEmpty then ([], [])
      else match lvBank? with
        | some p => p
        | none => splitBankArr c.banks c.flagHome banksArr flagArr lv
    let laBank := splitBankArr c.banks c.flagHome banksArr flagArr la
    let (gLa, vLa) := laBank
    let (gPts1, gBlks1, gIps1) :=
      if gUse.isEmpty then (acc.gprPts, acc.gprPtBlks, acc.gprPtIps)
      else addGprPtBlk blk? ip c.nGpr gUse (eraseMany gUse gLv)
        acc.gprPts acc.gprPtBlks acc.gprPtIps
    let (gPts, gBlks, gIps) :=
      if gDef.isEmpty then (gPts1, gBlks1, gIps1)
      else addGprPtBlk blk? ip c.nGpr gDef (eraseMany gDef gLa) gPts1 gBlks1 gIps1
    let vPts1 :=
      if vUse.isEmpty then acc.vecPts
      else addVecPt c.nVec vUse.length (eraseMany vUse vLv) acc.vecPts
    let vPts :=
      if vDef.isEmpty then vPts1
      else addVecPt c.nVec vDef.length (eraseMany vDef vLa) vPts1
    let (dw, dwA) :=
      if 0 < acc.defWArr.size then (acc.defWT, defs.foldl (fun a x => setArr a x mult) acc.defWArr)
      else (defs.foldl (fun t x => t.insert x mult) acc.defWT, acc.defWArr)
    let (ze, zeA, zed) := match zextSrc? with
      | some zx =>
        if 0 < acc.zextElideArr.size then
          (acc.zextElide, setArr acc.zextElideArr ip zx, (nv0, zx) :: acc.zextEdges)
        else (acc.zextElide.insert ip zx, acc.zextElideArr, (nv0, zx) :: acc.zextEdges)
      | none => (acc.zextElide, acc.zextElideArr, acc.zextEdges)
    let isZ32' :=
      if !isLazyTrunc && opProducesZ32Static I c.r0? op then isZ32.insert nv0 true else isZ32
    let defW :=
      if c.cfg.costPrio && I.supportsCmpMem i64 && !lps.isEmpty then
        mult + mult / 2
      else mult
    let useMult :=
      if isFoldCmpCode I op.code then hdrUseMult c hotVars? lps mult uses else mult
    let (wsU, seen1) := addSegUseW useMult (isSelectOpCode op.code) uses seen acc.weights
    let ws' := addWeight defW defs wsU
    let (ipW, ipWA) := if 0 < acc.ipWArr.size then (acc.ipW, setArr acc.ipWArr ip mult)
      else (acc.ipW.insert ip mult, acc.ipWArr)
    let (oc, ocA) :=
      if isOrderCmpOp op then
        if 0 < acc.ordCmpArr.size then (acc.ordCmp, setArr acc.ordCmpArr nv0 true)
        else (acc.ordCmp.insert nv0 true, acc.ordCmpArr)
      else (acc.ordCmp, acc.ordCmpArr)
    gatherAtFastGo c banksArr flagArr jnzMap blk? hotVars? rematRoot rematOpIps blkZ32
      lazyTruncVars lps lpsS lr lrS mult loopMult isZ32' (some laBank) seen1 k
      { acc with
        ipW, ipWArr := ipWA, ordCmp := oc, ordCmpArr := ocA, weights := ws', defInterf := di,
        affEdges := aff, gprPts := gPts, gprPtBlks := gBlks, gprPtIps := gIps, vecPts := vPts,
        defWT := dw, defWArr := dwA, zextElide := ze, zextElideArr := zeA, zextEdges := zed,
        opUseArr := markVarsBool uses acc.opUseArr }
  | lps, lpsS, lr, lrS, mult, loopMult, isZ32, lvBank?, seen, .load lv ip x t a k, acc =>
    let la := k.lv
    let uses := dedup (c.addrDeps.getD ip (argVarIds a))
    let di := if natMem x la then (x, la) :: acc.defInterf else acc.defInterf
    let (gUse, _) := splitBankArr c.banks c.flagHome banksArr flagArr uses
    let (gDef, vDef) := splitBankArr c.banks c.flagHome banksArr flagArr [x]
    let (gLv, _) :=
      if gUse.isEmpty then ([], [])
      else match lvBank? with
        | some p => p
        | none => splitBankArr c.banks c.flagHome banksArr flagArr lv
    let laBank := splitBankArr c.banks c.flagHome banksArr flagArr la
    let (gLa, vLa) := laBank
    let (gPts1, gBlks1, gIps1) :=
      if gUse.isEmpty then (acc.gprPts, acc.gprPtBlks, acc.gprPtIps)
      else addGprPtBlk blk? ip c.nGpr gUse (eraseMany gUse gLv)
        acc.gprPts acc.gprPtBlks acc.gprPtIps
    let (gPts, gBlks, gIps) :=
      if gDef.isEmpty then (gPts1, gBlks1, gIps1)
      else addGprPtBlk blk? ip c.nGpr gDef (eraseMany gDef gLa) gPts1 gBlks1 gIps1
    let vPts :=
      if vDef.isEmpty then acc.vecPts
      else addVecPt c.nVec vDef.length (eraseMany vDef vLa) acc.vecPts
    let isZ32' :=
      if (I.gpr.zeroExtLoad && isGprTy I t) || (I.gpr.zeroUpper32Load && tyEq t (.bits 32)) then
        isZ32.insert x true
      else isZ32
    let (ipW, ipWA) := if 0 < acc.ipWArr.size then (acc.ipW, setArr acc.ipWArr ip mult)
      else (acc.ipW.insert ip mult, acc.ipWArr)
    let (dw, dwA) := if 0 < acc.defWArr.size then (acc.defWT, setArr acc.defWArr x mult)
      else (acc.defWT.insert x mult, acc.defWArr)
    let (wsU, seen1) := addSegUseW mult false uses seen acc.weights
    gatherAtFastGo c banksArr flagArr jnzMap blk? hotVars? rematRoot rematOpIps blkZ32
      lazyTruncVars lps lpsS lr lrS mult loopMult isZ32' (some laBank) seen1 k
      { acc with
        ipW, ipWArr := ipWA, weights := (mult, [x]) :: wsU, defInterf := di,
        gprPts := gPts, gprPtBlks := gBlks, gprPtIps := gIps, vecPts := vPts,
        defWT := dw, defWArr := dwA, opUseArr := markVarsBool uses acc.opUseArr }
  | lps, lpsS, lr, lrS, mult, loopMult, isZ32, lvBank?, seen, .store lv ip _ v a k, acc =>
    let uses := storeVarIds c.addrDeps c.rmwDeps ip v a
    let (gUse, vUse) := splitBankArr c.banks c.flagHome banksArr flagArr uses
    let (gLv, vLv) :=
      if gUse.isEmpty && vUse.isEmpty then ([], [])
      else match lvBank? with
        | some p => p
        | none => splitBankArr c.banks c.flagHome banksArr flagArr lv
    let (gPts, gBlks, gIps) :=
      if gUse.isEmpty then (acc.gprPts, acc.gprPtBlks, acc.gprPtIps)
      else addGprPtBlk blk? ip c.nGpr gUse (eraseMany gUse gLv)
        acc.gprPts acc.gprPtBlks acc.gprPtIps
    let vPts :=
      if vUse.isEmpty then acc.vecPts
      else addVecPt c.nVec vUse.length (eraseMany vUse vLv) acc.vecPts
    let (ipW, ipWA) := if 0 < acc.ipWArr.size then (acc.ipW, setArr acc.ipWArr ip mult)
      else (acc.ipW.insert ip mult, acc.ipWArr)
    let (wsU, seen1) := addSegUseW mult false uses seen acc.weights
    gatherAtFastGo c banksArr flagArr jnzMap blk? hotVars? rematRoot rematOpIps blkZ32
      lazyTruncVars lps lpsS lr lrS mult loopMult isZ32 none seen1 k
      { acc with
        ipW, ipWArr := ipWA, weights := wsU,
        gprPts := gPts, gprPtBlks := gBlks, gprPtIps := gIps, vecPts := vPts,
        opUseArr := markVarsBool uses acc.opUseArr }
  | lps, lpsS, lr, lrS, mult, loopMult, isZ32, _, _, .call _ ip nv0 _ as bs args k, acc =>
    let defs := defVarsRange nv0 bs.length
    let la := k.lv
    let across := eraseMany defs la
    let di := defs.foldl (fun d x =>
      if natMem x la then (x, union defs la) :: d else d) acc.defInterf
    let (ag1, av1) := match I.assignArgs as with
      | some locs =>
        addAbiArgs (tupArgsToList args) (abiIdList c.allGpr c.allVec locs) (4 * mult)
          acc.abiGpr acc.abiVec
      | none => (acc.abiGpr, acc.abiVec)
    let (ag2, av2) := match I.assignRets bs with
      | some locs =>
        addAbiArgs (defs.map some) (abiIdList c.allGpr c.allVec locs) (4 * mult) ag1 av1
      | none => (ag1, av1)
    let (dw, dwA) :=
      if 0 < acc.defWArr.size then (acc.defWT, defs.foldl (fun a x => setArr a x mult) acc.defWArr)
      else (defs.foldl (fun t x => t.insert x mult) acc.defWT, acc.defWArr)
    let lc := if lps.isEmpty then acc.loopCall
      else across.foldl (fun t x => t.insert x true) acc.loopCall
    let isZ32' := (defs.zip bs).foldl (fun z (d, t) =>
      if isGprTy I t then z.insert d true else z) isZ32
    let (ipW, ipWA) := if 0 < acc.ipWArr.size then (acc.ipW, setArr acc.ipWArr ip mult)
      else (acc.ipW.insert ip mult, acc.ipWArr)
    let cUses := mapRematVars rematRoot (tupVarIds args)
    gatherAtFastGo c banksArr flagArr jnzMap blk? hotVars? rematRoot rematOpIps blkZ32
      lazyTruncVars lps lpsS lr lrS mult loopMult isZ32' none [] k
      { acc with
        ipW, ipWArr := ipWA,
        weights := addWeight mult (defs ++ cUses) acc.weights,
        defInterf := di, abiGpr := ag2, abiVec := av2,
        callW := addWeight mult across acc.callW, loopCall := lc,
        defWT := dw, defWArr := dwA, opUseArr := markVarsBool cUses acc.opUseArr }
  | lps, lpsS, lr, lrS, mult, loopMult, isZ32, lvBank?, _, .jnz lv ip cx _ t e, acc =>
    let (gUse, _) := splitBankArr c.banks c.flagHome banksArr flagArr [cx]
    let (gPts, gBlks, gIps) :=
      if gUse.isEmpty then (acc.gprPts, acc.gprPtBlks, acc.gprPtIps)
      else
        let (gLv, _) := match lvBank? with
          | some p => p
          | none => splitBankArr c.banks c.flagHome banksArr flagArr lv
        addGprPtBlk blk? ip c.nGpr gUse (eraseMany gUse gLv)
          acc.gprPts acc.gprPtBlks acc.gprPtIps
    let inLoop := !lps.isEmpty
    let halfM := max 1 (mult / 2)
    let remHalf := max 1 (mult - halfM)
    let exitM := max 1 (mult / 10)
    let keepM := max 1 (mult - exitM)
    let guardM := max 1 (mult / 8)
    let contM := max 1 (mult - guardM)
    let asymM := max 1 (mult / 4)
    let mainM := max 1 (mult - asymM)
    let isWideCold := Nat.ble 12 c.nGpr && inLoop && Nat.ble (10 * baseMult) loopMult
    let coldCallM := if isWideCold then max 1 (mult / 64) else exitM
    let coldAsymM := if isWideCold then max 1 (mult / 64) else asymM
    let tt := isTrivialTerm t; let te := isTrivialTerm e
    let info := jnzMap.getD ip ⟨false, false, false, false, [], [], false, false⟩
    let (mT, mE) :=
      if inLoop then
        let stT := info.jumpsT.any (lpsS.contains ·)
        let stE := info.jumpsE.any (lpsS.contains ·)
        if stT && !stE then (keepM, exitM)
        else if stE && !stT then (exitM, keepM)
        else
          let rT := info.jumpsT.any (lrS.contains ·)
          let rE := info.jumpsE.any (lrS.contains ·)
          if rT && !rE then (keepM, exitM)
          else if rE && !rT then (exitM, keepM)
          else
            let lt := info.hasLoopT; let le := info.hasLoopE
            let ct := info.hasCallT; let ce := info.hasCallE
            let isOrd := if 0 < acc.ordCmpArr.size then acc.ordCmpArr.getD cx false
              else acc.ordCmp.getD cx false
            let isHotInner := Nat.ble (100 * baseMult) mult
            let fastContT := isHotInner && isOrd && !lt && !ct && isShortContinue lpsS 16 t &&
              (le || (isShortContinue lpsS 4 t && !ce &&
                !isShortContinue lpsS 16 e && hasBranchTree e))
            let fastContE := isHotInner && isOrd && !le && lt && !ce && isShortContinue lpsS 16 e
            let fastContM :=
              if Nat.ble 2 mult then (halfM + 1, max 1 (mult - (halfM + 1))) else (1, 1)
            if fastContT && !fastContE then fastContM
            else if fastContE && !fastContT then (fastContM.2, fastContM.1)
            else if isWideCold && !lt && info.coldCallT && !info.coldCallE && !isExitTerm e then
              (if te then (coldCallM, keepM) else (coldAsymM, mainM))
            else if isWideCold && !le && info.coldCallE && !info.coldCallT && !isExitTerm t then
              (if tt then (keepM, coldCallM) else (mainM, coldAsymM))
            else if !lt && !le && ct && !ce && !isExitTerm e && (!isWideCold || !te) then
              (if te then (coldCallM, keepM) else (coldAsymM, mainM))
            else if !lt && !le && ce && !ct && !isExitTerm t && (!isWideCold || !tt) then
              (if tt then (keepM, coldCallM) else (mainM, coldAsymM))
            else if tt && !te || te && !tt then
              let innerW? : Option (Nat × Nat) :=
                if !c.cfg.backEdgeCoal then none
                else blk?.bind fun b => match c.blkLoops.getD b [] with
                  | blps@(h0 :: _ :: _) =>
                    let ih := blps.foldl (fun best lh =>
                      if Nat.blt (c.loopReach.getD lh []).length (c.loopReach.getD best []).length
                      then lh else best) h0
                    let inR := union [ih] (c.loopReach.getD ih [])
                    match (if tt then t else e) with
                    | .jump _ _ j _ _ =>
                      if Nat.beq j ih && !((if tt then info.jumpsE else info.jumpsT).any
                          (natMem · inR)) then
                        some (if tt then (keepM, exitM) else (exitM, keepM))
                      else none
                    | _ => none
                  | _ => none
              innerW?.getD (if tt then (guardM, contM) else (contM, guardM))
            else (halfM, remHalf)
      else
        let lt := info.hasLoopT; let le := info.hasLoopE
        let ct := info.hasCallT; let ce := info.hasCallE
        if lt && !le then (if te then (contM, guardM) else (mainM, asymM))
        else if le && !lt then (if tt then (guardM, contM) else (asymM, mainM))
        else if ct && !ce then (if te then (contM, guardM) else (asymM, mainM))
        else if ce && !ct then (if tt then (guardM, contM) else (mainM, asymM))
        else if tt && !te then (guardM, contM)
        else if te && !tt then (contM, guardM)
        else (halfM, remHalf)
    let (brW, brWA) :=
      if 0 < acc.brWArr.size then (acc.brW, setArr acc.brWArr ip (some (mult, mT, mE)))
      else (acc.brW.insert ip (mult, mT, mE), acc.brWArr)
    let (inv, invA) :=
      if 0 < acc.invertJnzArr.size then
        (acc.invertJnz, if Nat.blt mE mT then setArr acc.invertJnzArr ip true else acc.invertJnzArr)
      else
        (if Nat.blt mE mT then acc.invertJnz.insert ip true else acc.invertJnz, acc.invertJnzArr)
    let acc1 := gatherAtFastGo c banksArr flagArr jnzMap blk? hotVars? rematRoot rematOpIps
      blkZ32 lazyTruncVars lps lpsS lr lrS mE loopMult isZ32 none [] e
      { acc with
        weights := (mult, [cx]) :: acc.weights, gprPts := gPts, gprPtBlks := gBlks,
        gprPtIps := gIps, brW, brWArr := brWA, invertJnz := inv, invertJnzArr := invA,
        opUseArr := markVarsBool [cx] acc.opUseArr }
    gatherAtFastGo c banksArr flagArr jnzMap blk? hotVars? rematRoot rematOpIps blkZ32
      lazyTruncVars lps lpsS lr lrS mT loopMult isZ32 none [] t acc1
  | lps, lpsS, lr, lrS, mult, loopMult, isZ32, lvBank?, seen, .skip _ _ k, acc =>
    gatherAtFastGo c banksArr flagArr jnzMap blk? hotVars? rematRoot rematOpIps blkZ32
      lazyTruncVars lps lpsS lr lrS mult loopMult isZ32 lvBank? seen k acc
  | lps, lpsS, _, _, mult, _, _, _, _, .jump _ ip j _ args, acc =>
    let (jmpW, jmpWA) :=
      if 0 < acc.jmpWArr.size then (acc.jmpW, setArr acc.jmpWArr ip mult)
      else (acc.jmpW.insert ip mult, acc.jmpWArr)
    let (inW, inWA) :=
      if 0 < acc.inWArr.size then
        (acc.inW, setArr acc.inWArr j (acc.inWArr.getD j 0 + mult))
      else (acc.inW.insert j (acc.inW.getD j 0 + mult), acc.inWArr)
    let acc := { acc with jmpW, jmpWArr := jmpWA, inW, inWArr := inWA }
    let as := tupArgsToList args
    let ps := c.bparams.getD j []
    let nonSelf := if ps.isEmpty then mapRematVars rematRoot (tupVarIds args) else
      dedup ((as.zip ps).foldl (fun a (ao, p) =>
        match ao with
        | some x =>
          let x' := rematRoot.getD x x
          if Nat.beq x p then a else x' :: p :: a
        | none => p :: a) [])
    let (aff', antiW) :=
      if c.cfg.backEdgeCoal then
        addJumpAffOnly (lpsS.contains j) lps.length as ps mult acc.affEdges c.cfg.joinCoal
      else
        (addAffZip as ps (8 * mult) acc.affEdges, 2 * mult)
    let antiJmps' := if ps.isEmpty || as.isEmpty then acc.antiJumps
      else (antiW, as, ps) :: acc.antiJumps
    { acc with weights := addWeight mult nonSelf acc.weights,
               affEdges := aff', antiJumps := antiJmps' }
  | _, _, _, _, mult, _, _, _, _, .ret _ ip rs vs, acc =>
    let (ag, av) := match I.assignRets rs with
      | some locs =>
        addAbiArgs (tupArgsToList vs) (abiIdList c.allGpr c.allVec locs) (4 * mult)
          acc.abiGpr acc.abiVec
      | none => (acc.abiGpr, acc.abiVec)
    let (ipW, ipWA) := if 0 < acc.ipWArr.size then (acc.ipW, setArr acc.ipWArr ip mult)
      else (acc.ipW.insert ip mult, acc.ipWArr)
    let rUses := mapRematVars rematRoot (tupVarIds vs)
    { acc with weights := addWeight mult rUses acc.weights,
               abiGpr := ag, abiVec := av, ipW, ipWArr := ipWA,
               opUseArr := markVarsBool rUses acc.opUseArr }
  | _, _, _, _, mult, _, _, _, _, .exit _ ip _ as args, acc =>
    let (ag, av) := match I.assignArgs as with
      | some locs =>
        addAbiArgs (tupArgsToList args) (abiIdList c.allGpr c.allVec locs) (4 * mult)
          acc.abiGpr acc.abiVec
      | none => (acc.abiGpr, acc.abiVec)
    let (ipW, ipWA) := if 0 < acc.ipWArr.size then (acc.ipW, setArr acc.ipWArr ip mult)
      else (acc.ipW.insert ip mult, acc.ipWArr)
    let eUses := mapRematVars rematRoot (tupVarIds args)
    { acc with weights := addWeight mult eUses acc.weights,
               abiGpr := ag, abiVec := av, ipW, ipWArr := ipWA,
               opUseArr := markVarsBool eUses acc.opUseArr }
  | _, _, _, _, _, _, _, _, _, .stop _, acc => acc
  | lps, lpsS, lr, lrS, mult, loopMult, isZ32, _, seen, .group _ bs k, acc =>
    gatherAtFastB c banksArr flagArr jnzMap rematRoot rematOpIps blkZ32 lazyTruncVars
      lps lpsS lr lrS mult loopMult bs
      (gatherAtFastGo c banksArr flagArr jnzMap blk? hotVars? rematRoot rematOpIps blkZ32
        lazyTruncVars lps lpsS lr lrS mult loopMult isZ32 none seen k acc)

def gatherAtFastB {I : Isa} (c : Ctx I) (banksArr : Array Bank) (flagArr : Array Bool)
    (jnzMap : Std.HashMap Nat JnzInfo) (rematRoot : Trie Nat := .empty)
    (rematOpIps : Trie Bool := .empty) (blkZ32 : Trie (Trie Bool) := .empty)
    (lazyTruncVars : Trie Bool := .empty) :
    List Nat → Std.HashSet Nat → List Nat → Std.HashSet Nat → Nat → Nat →
    TreeBlocks → GatherAcc → GatherAcc
  | _, _, _, _, _, _, .nil, acc => acc
  | lps, lpsS, lr, lrS, mult, loopMult, .cons l ps b bs, acc =>
    let pvars := ps.map Prod.fst
    let le := b.lv
    let di := pvars.foldl (fun d p =>
      if natMem p le then (p, union pvars le) :: d else d) acc.defInterf
    let isLoop := c.loops.getD l false
    let blkLps := if c.cfg.backEdgeCoal then c.blkLoops.getD l [] else []
    let dropped := c.cfg.backEdgeCoal && !isLoop && !lps.isEmpty && lps.any (!natMem · blkLps)
    let lps' := if dropped then blkLps else union blkLps (if isLoop then l :: lps else lps)
    let extraDepth := if dropped then 0 else lps'.length - lps.length
    let dropDepth := if dropped then lps.length - lps'.length else 0
    let pow10 : Nat → Nat
      | 0 => 1 | 1 => 10 | 2 => 100 | 3 => 1000 | _ => 10000
    let pow4 : Nat → Nat
      | 0 => 1 | 1 => 4 | 2 => 16 | 3 => 64 | _ => 256
    let mB0 :=
      if Nat.ble 1 extraDepth then
        let coldLoop := c.cfg.coldNest && !lps.isEmpty && Nat.ble (8 * mult) loopMult
        let f := if coldLoop then pow4 extraDepth else pow10 extraDepth
        let scaled := if lps.isEmpty then max (f * mult) (f * baseMult) else f * max mult 1
        min scaled (if coldLoop then max 1 (4 * mult) else 160000)
      else if Nat.ble 1 dropDepth then
        max 1 (mult / pow10 dropDepth)
      else mult
    let loopMult' := if Nat.ble 1 extraDepth || dropped then mB0 else loopMult
    let mB :=
      if Nat.ble 12 c.nGpr && !isLoop && !lps'.isEmpty && isColdCallArm b then
        let inW0 := if 0 < acc.inWArr.size then acc.inWArr.getD l 0 else acc.inW.getD l 0
        if Nat.beq inW0 0 && Nat.ble (10 * baseMult) loopMult' then max 1 (mB0 / 32)
        else if Nat.blt 0 inW0 && Nat.ble (2 * inW0) mB0 then max 1 (min inW0 (mB0 / 32))
        else mB0
      else mB0
    let (lr', lpsS', lrS') :=
      if Nat.ble 1 extraDepth || dropped then
        let lrN := lps'.foldl (fun a lh => union (c.loopReach.getD lh []) a)
          (if dropped then [] else lr)
        (lrN, hashSetOfList lps', hashSetOfList lrN)
      else (lr, lpsS, lrS)
    let (dw, dwA) :=
      if 0 < acc.defWArr.size then (acc.defWT, pvars.foldl (fun a p => setArr a p mB) acc.defWArr)
      else (pvars.foldl (fun t p => t.insert p mB) acc.defWT, acc.defWArr)
    let (bp, bpA) :=
      if 0 < acc.isBPArr.size then (acc.isBP, pvars.foldl (fun a p => setArr a p true) acc.isBPArr)
      else (pvars.foldl (fun t p => t.insert p true) acc.isBP, acc.isBPArr)
    let isSubLoop := !lps.isEmpty && Nat.ble (8 * mult) loopMult
    let hotVars? :=
      if isLoop && !isSubLoop && c.cfg.loopRegIn && c.cfg.backEdgeCoal then
        some (hashSetOfList (c.lTrie.getD l [] ++ pvars))
      else none
    let pW :=
      if !lps'.isEmpty && Nat.blt c.nGpr 12 then max (baseMult / 4) (mB / 4)
      else baseMult / 4
    gatherAtFastB c banksArr flagArr jnzMap rematRoot rematOpIps blkZ32 lazyTruncVars
      lps lpsS lr lrS mult loopMult bs
      (gatherAtFastGo c banksArr flagArr jnzMap (some l) hotVars? rematRoot rematOpIps blkZ32
        lazyTruncVars lps' lpsS' lr' lrS' mB loopMult' (blkZ32.getD l .empty) none [] b
        { acc with weights := addWeight pW pvars acc.weights,
                   defInterf := di, defWT := dw, defWArr := dwA, isBP := bp, isBPArr := bpA })
end

def gatherAtFast {I : Isa} (c : Ctx I) (banksArr : Array Bank) (flagArr : Array Bool)
    (jnzMap : Std.HashMap Nat JnzInfo) (blk? : Option Nat)
    (rematRoot : Trie Nat := .empty) (rematOpIps : Trie Bool := .empty)
    (blkZ32 : Trie (Trie Bool) := .empty) (lazyTruncVars : Trie Bool := .empty)
    (lps : List Nat) (lpsS : Std.HashSet Nat) (lr : List Nat) (lrS : Std.HashSet Nat)
    (mult loopMult : Nat) (isZ32 : Trie Bool) (lvBank? : Option (List Nat × List Nat))
    (seen : List Nat) (t : Tree) (acc : GatherAcc) : GatherAcc :=
  gatherAtFastGo c banksArr flagArr jnzMap blk? none rematRoot rematOpIps blkZ32 lazyTruncVars
    lps lpsS lr lrS mult loopMult isZ32 lvBank? seen t acc

@[expose] def gather {I : Isa} (c : Ctx I) (lps lr : List Nat) (mult : Nat) (isZ32 : Trie Bool)
    (t : Tree) (acc : GatherAcc) (rematRoot : Trie Nat := .empty)
    (rematOpIps : Trie Bool := .empty) (banksArr : Array Bank := #[])
    (flagArr : Array Bool := #[]) (blkZ32 : Trie (Trie Bool) := .empty)
    (lazyTruncVars : Trie Bool := .empty) : GatherAcc :=
  let jnzMap := (preScanJnz c.loops t {}).2.2.2
  let bArr := if banksArr.isEmpty then #[] else banksArr
  let fArr := if flagArr.isEmpty then #[] else flagArr
  gatherAtFast c bArr fArr jnzMap none rematRoot rematOpIps blkZ32 lazyTruncVars
    lps (hashSetOfList lps) lr (hashSetOfList lr) mult 0 isZ32 none [] t acc

/-! ## Arm-Scoped Eviction (`Cfg.armEvict`)

A variable `x` that would otherwise be spilled may take a register that is only held, inside
some `jnz` arms where `x` is live but unused, by variables whose whole live range lies inside
those arms. On entry to such an arm `x` is evicted to a backup slot (stored at its definition
when that is cheaper, `eager`, else at the arm entry) and it is reloaded at the arm's exits. -/

mutual
/-- Single-pass `O(N)` arm collection into `Array ArmInfo` preserving `collectArms` order. -/
def collectArmsGo {I : Isa} (c : Ctx I) (brWArr : Array (Option (Nat × Nat × Nat)) := #[])
    (jmpWArr inWArr : Array Nat := #[]) (lTrieArr : Array (List Nat) := #[]) :
    Tree → Array Nat → Array (Nat × Nat × Nat × List Nat) → Array ArmInfo →
    Nat × Array Nat × Array (Nat × Nat × Nat × List Nat) × Array ArmInfo
  | .let_ _ ip _ _ _ k, ls, js, arms | .load _ ip _ _ _ k, ls, js, arms
  | .store _ ip _ _ _ k, ls, js, arms | .call _ ip _ _ _ _ _ k, ls, js, arms
  | .skip _ ip k, ls, js, arms =>
    let (m, ls1, js1, arms1) := collectArmsGo c brWArr jmpWArr inWArr lTrieArr k ls js arms
    (max ip m, ls1, js1, arms1)
  | .jnz _ ip _ _ t e, ls, js, arms =>
    let (l0, j0) := (ls.size, js.size)
    let (mT, ls1, js1, arms1) := collectArmsGo c brWArr jmpWArr inWArr lTrieArr t ls js arms
    let (l1, j1) := (ls1.size, js1.size)
    let (mE, ls2, js2, arms2) := collectArmsGo c brWArr jmpWArr inWArr lTrieArr e ls1 js1 arms1
    let (l2, j2) := (ls2.size, js2.size)
    let (_, wT, wE) := if brWArr.isEmpty then c.brW.getD ip (0, 0, 0)
      else (brWArr.getD ip none).getD (0, 0, 0)
    let mk (key w m lLo lHi jLo jHi : Nat) (a : Tree) (aa : Array ArmInfo) : Array ArmInfo :=
      if isTrivialTerm a then aa
      else
        let exits := sliceExits ls2 js2 none lLo lHi jLo jHi
        let blocks := sliceArr ls2 lLo lHi
        aa.push { key, lo := firstIp a, hi := m + 1, w, liveIn := a.lv, exits, blocks }
    let arms3 := mk (2 * ip + 1) wT mT l0 l1 j0 j1 t arms2
    let arms4 := mk (2 * ip) wE mE l1 l2 j1 j2 e arms3
    (max ip (max mT mE), ls2, js2, arms4)
  | .group _ bs k, ls, js, arms =>
    let (mB, ls1, js1, arms1) := collectArmsGoB c brWArr jmpWArr inWArr lTrieArr bs ls js arms
    let (mK, ls2, js2, arms2) := collectArmsGo c brWArr jmpWArr inWArr lTrieArr k ls1 js1 arms1
    (max mK mB, ls2, js2, arms2)
  | .jump _ ip j _ args, ls, js, arms =>
    let jw := if jmpWArr.isEmpty then c.jmpW.getD ip 0 else jmpWArr.getD ip 0
    (ip, ls, js.push (ip, j, jw, tupVarIds args), arms)
  | .ret _ ip _ _, ls, js, arms | .exit _ ip _ _ _, ls, js, arms
  | .stop ip, ls, js, arms => (ip, ls, js, arms)

def collectArmsGoB {I : Isa} (c : Ctx I) (brWArr : Array (Option (Nat × Nat × Nat)) := #[])
    (jmpWArr inWArr : Array Nat := #[]) (lTrieArr : Array (List Nat) := #[]) :
    TreeBlocks → Array Nat → Array (Nat × Nat × Nat × List Nat) → Array ArmInfo →
    Nat × Array Nat × Array (Nat × Nat × Nat × List Nat) × Array ArmInfo
  | .nil, ls, js, arms => (0, ls, js, arms)
  | .cons l _ b bs, ls, js, arms =>
    let (mBs, ls1, js1, arms1) := collectArmsGoB c brWArr jmpWArr inWArr lTrieArr bs ls js arms
    let (l0, j0) := (ls1.size, js1.size)
    let (mB, ls2, js2, arms2) := collectArmsGo c brWArr jmpWArr inWArr lTrieArr b ls1 js1 arms1
    let (l2, j2) := (ls2.size, js2.size)
    let arms3 :=
      if !c.cfg.armLoops || isTrivialTerm b || !c.loops.getD l false then arms2
      else
        let inside := l :: sliceArr ls2 l0 l2
        let exits := sliceExits ls2 js2 (some l) l0 l2 j0 j2
        let backW := Id.run (do
          let mut bw := 0
          for i in [j0 : min j2 js2.size] do
            let (_, j, jw, _) := js2[i]!
            if Nat.beq j l then bw := bw + jw
          return bw)
        let w := (if inWArr.isEmpty then c.inW.getD l 0 else inWArr.getD l 0) - backW
        let lvL := if lTrieArr.isEmpty then c.lTrie.getD l [] else lTrieArr.getD l []
        let arm : ArmInfo :=
          { key := blockArmKey l, lo := firstIp b, hi := mB + 1, w,
            liveIn := lvL, exits, blocks := inside }
        arms2.push arm
    (max mB mBs, ls2.push l, js2, arms3)
end

/-- All non-trivial `jnz` arms and blocks of a tree (see `ArmInfo`). -/
def collectArms {I : Isa} (c : Ctx I) (t : Tree) (acc : List ArmInfo)
    (brWArr : Array (Option (Nat × Nat × Nat)) := #[])
    (jmpWArr inWArr : Array Nat := #[]) (lTrieArr : Array (List Nat) := #[]) : List ArmInfo :=
  (collectArmsGo c brWArr jmpWArr inWArr lTrieArr t #[] #[] #[]).2.2.2.toList ++ acc

def extendExtArr (e : Array (Option (Nat × Nat))) (x ip : Nat) :
    Array (Option (Nat × Nat)) :=
  if h : x < e.size then
    match e[x] with
    | some (lo, hi) => e.set x (some (min lo ip, max hi ip))
    | none => e.set x (some (ip, ip))
  else e

def scanNodeArr (ip : Nat) (lv defs uses : List Nat)
    (acc : Array (Option (Nat × Nat)) × Array (List Nat)) :
    Array (Option (Nat × Nat)) × Array (List Nat) :=
  let e1 := lv.foldl (fun e x => extendExtArr e x ip) acc.1
  let e2 := defs.foldl (fun e x => extendExtArr e x ip) e1
  let e3 := uses.foldl (fun e x => extendExtArr e x ip) e2
  let u1 := uses.foldl (fun u x =>
    if h : x < u.size then u.set x (ip :: u[x]) else u) acc.2
  (e3, u1)

mutual
/-- Array-backed variable extent and use-ip scan (O(1) per update, zero `Trie` allocation). -/
def varScanArr {I : Isa} (c : Ctx I) :
    Tree → Array (Option (Nat × Nat)) × Array (List Nat) →
    Array (Option (Nat × Nat)) × Array (List Nat)
  | .let_ lv ip nv0 ts op k, acc =>
    varScanArr c k (scanNodeArr ip lv (defVarsRange nv0 ts.length)
      (c.addrDeps.getD ip (opVarIds op)) acc)
  | .load lv ip x _ a k, acc =>
    varScanArr c k (scanNodeArr ip lv [x] (c.addrDeps.getD ip (argVarIds a)) acc)
  | .store lv ip _ v a k, acc =>
    varScanArr c k (scanNodeArr ip lv [] (storeVarIds c.addrDeps c.rmwDeps ip v a) acc)
  | .call lv ip nv0 _ _ bs args k, acc =>
    varScanArr c k (scanNodeArr ip lv (defVarsRange nv0 bs.length) (tupVarIds args) acc)
  | .jnz lv ip cx _ t e, acc => varScanArr c t (varScanArr c e (scanNodeArr ip lv [] [cx] acc))
  | .skip lv ip k, acc => varScanArr c k (scanNodeArr ip lv [] [] acc)
  | .jump lv ip _ _ args, acc => scanNodeArr ip lv [] (tupVarIds args) acc
  | .ret lv ip _ vs, acc => scanNodeArr ip lv [] (tupVarIds vs) acc
  | .exit lv ip _ _ args, acc => scanNodeArr ip lv [] (tupVarIds args) acc
  | .stop _, acc => acc
  | .group _ bs k, acc => varScanArrB c bs (varScanArr c k acc)

def varScanArrB {I : Isa} (c : Ctx I) :
    TreeBlocks → Array (Option (Nat × Nat)) × Array (List Nat) →
    Array (Option (Nat × Nat)) × Array (List Nat)
  | .nil, acc => acc
  | .cons _ ps b bs, acc =>
    let fi := firstIp b
    varScanArrB c bs (varScanArr c b
      (ps.foldl (fun a (p, _) => (extendExtArr a.1 p fi, a.2)) acc))
end

mutual
def foldIpsSetT (I : Isa) : Tree → Std.HashSet Nat → Std.HashSet Nat
  | .let_ _ ip _ _ op k, acc =>
    foldIpsSetT I k (if isFoldCmpCode I op.code then acc.insert ip else acc)
  | .load _ _ _ _ _ k, acc | .store _ _ _ _ _ k, acc | .call _ _ _ _ _ _ _ k, acc
  | .skip _ _ k, acc => foldIpsSetT I k acc
  | .jnz _ ip _ _ t e, acc =>
    let hasJnzMem := (I.gpr.jnzMem (.baseDisp I.frame.sp 0) false "").isSome
    let acc1 := if hasJnzMem then acc.insert ip else acc
    foldIpsSetT I t (foldIpsSetT I e acc1)
  | .group _ bs k, acc => foldIpsSetTB I bs (foldIpsSetT I k acc)
  | .jump .., acc | .ret .., acc | .exit .., acc | .stop _, acc => acc

def foldIpsSetTB (I : Isa) : TreeBlocks → Std.HashSet Nat → Std.HashSet Nat
  | .nil, acc => acc
  | .cons _ _ b bs, acc => foldIpsSetTB I bs (foldIpsSetT I b acc)
end

/-- Pre-indexed arrays and hash maps shared across `colorVars` / eviction / recoloring passes,
eliminating per-variable `Trie` walks and `O(E + Arms)` linear scans. -/
structure ColorPre (I : Isa) where
  nv : Nat
  numG : Nat
  numV : Nat
  banksArr : Array Bank
  crossArr : Array Bool
  isBPArr : Array Bool
  cwArr : Array Nat
  defWArr : Array Nat
  interfDedup : Array (List Nat)
  interfMult : Array (List (Nat × Nat))
  gVpArr : Array (List Nat)
  gCpArr : Array (List Nat)
  vVpArr : Array (List Nat)
  abiGArr : Array (List (Nat × Nat))
  abiVArr : Array (List (Nat × Nat))
  affArr : Array (List (Nat × Nat))
  affNonInterfArr : Array (List (Nat × Nat)) := #[]
  antiArr : Array (List (Nat × Nat))
  hasAffOrAbi : Array Bool
  zextArr : Array (List Nat)
  fnParamSet : Std.HashSet Nat
  ptBlks : Array (Option Nat)
  ptIps : Array Nat
  armMap : Std.HashMap Nat ArmInfo
  armsByVar : Array (List ArmInfo)
  armExitArgs : Std.HashMap Nat (Std.HashSet Nat)
  armExitIps : Std.HashMap Nat (Std.HashSet Nat)
  varExtArr : Array (Option (Nat × Nat))
  useIpsArr : Array (List Nat)
  foldIpsSet : Std.HashSet Nat
  lTrieSets : Std.HashMap Nat (Std.HashSet Nat)
  blkUsesSets : Std.HashMap Nat (Std.HashSet Nat)
  bparamsSets : Std.HashMap Nat (Std.HashSet Nat)
  edgesBySrc : Std.HashMap Nat (List (Nat × Nat × Nat × List Nat))
  edgesByDst : Std.HashMap Nat (List (Nat × Nat × Nat × List Nat))
  varBlksArr : Array (List Nat)
  useJumps : Bool := false
  varAnti : Array (List AntiVarJump) := #[]
  ipWArr : Array Nat := #[]
  jmpWArr : Array Nat := #[]
  brWArr : Array (Option (Nat × Nat × Nat)) := #[]
  isFnParamArr : Array Bool := #[]
  isRematDefArr : Array Bool := #[]
  loopCallArr : Array Bool := #[]
  opUseArr : Array Bool := #[]

/-- Array-backed mutable-style coloring state converted back to `ColorSt` once at the end. -/
structure ColorStArr (C : Type) where
  hArr : Array (Home C)
  usedCs : List Nat := []
  nslots : Nat := 0
  gPbArr : Array Nat
  vPbArr : Array Nat
  bkArr : Array (Option (Nat × SlotWidth × Bool))
  hintArr : Array (Option (Nat × Nat))
  forceEv : Trie (List Nat) := .empty
  armEvArr : Array (List Nat)
  aSum : Array Nat := #[]
  pSum : Array Nat := #[]

@[inline] def ipWeightOf {I : Isa} (c : Ctx I) (p : ColorPre I) (u : Nat) : Nat :=
  if !p.ipWArr.isEmpty then
    let w0 := p.ipWArr.getD u 0
    if 0 < w0 then w0
    else match p.brWArr.getD u none with
      | some (bw, _, _) => bw
      | none => p.jmpWArr.getD u 0
  else (c.ipW.find? u <|> (c.brW.find? u).map (·.1) <|> c.jmpW.find? u).getD 0

def armInteriorArr (a : ArmInfo) (exitArgs? : Option (Std.HashSet Nat))
    (varExtArr : Array (Option (Nat × Nat))) (y : Nat) : Bool :=
  match varExtArr.getD y none with
  | some (lo, hi) =>
    Nat.ble a.lo lo && Nat.blt hi a.hi &&
      !(match exitArgs? with
        | some s => s.contains y
        | none => a.exits.any fun (_, _, _, args) => natMem y args)
  | none => false

def armShareArr {I : Isa} (p : ColorPre I) (armEvArr : Array (List Nat))
    (owner y : Nat) : Bool :=
  match armEvArr.getD owner [] with
  | [] => false
  | ks => ks.any fun k => match p.armMap.get? k with
    | some a => armInteriorArr a (p.armExitArgs.get? k) p.varExtArr y
    | none => false

/-- Try to give a non-call-crossing GPR `x` a register by evicting it in the smallest set of
maximal arms that contain every conflicting holder of that register (and every exhausted
caller-saved pressure point). Accepted when the eviction cost (backup store plus weighted exit
reloads) beats spilling. -/
def tryArmEvictFast {I : Isa} (c : Ctx I) (p : ColorPre I) (x : Nat) (xI pids : List Nat)
    (hArr : Array (Home I.Cond)) (bkArr : Array (Option (Nat × SlotWidth × Bool)))
    (gPbArr : Array Nat) (armEvArr : Array (List Nat)) (usedCs : List Nat)
    (isBp isX : Bool) (dw cw csThresh wx : Nat) :
    Option (Nat × Nat × Bool × Bool × List Nat × List Nat) :=
  if !c.cfg.armEvict || !Nat.ble (2 * baseMult) wx then none
  else
    let uses := p.useIpsArr.getD x []
    let inA (a : ArmInfo) (ip : Nat) : Bool := Nat.ble a.lo ip && Nat.blt ip a.hi
    let cand := (p.armsByVar.getD x []).filter fun a =>
      let eIps? := p.armExitIps.get? a.key
      uses.all fun u => !inA a u ||
        match eIps? with
        | some s => s.contains u
        | none => a.exits.any fun (jip, _, _, _) => Nat.beq jip u
    if cand.isEmpty then none
    else
      let pick (pred : ArmInfo → Bool) : Option ArmInfo :=
        cand.foldl (fun best a =>
          if pred a then
            match best with
            | some b => if Nat.blt (b.hi - b.lo) (a.hi - a.lo) then some a else best
            | none => some a
          else best) none
      let addArm (as : List ArmInfo) (a : ArmInfo) : List ArmInfo :=
        if as.any (fun b => Nat.beq b.key a.key) then as else a :: as
      let newCs := if Nat.ble csThresh wx then c.csIds.filter (!natMem · usedCs) else []
      let conflByReg : Array (List Nat) := Id.run do
        let mut arr := Array.replicate p.numG []
        for y in xI do
          if let .gpr ry := hArr.getD y .none then
            arr := pushArr arr ry y
        arr
      let callerZeroPts := pids.filter fun pid => !Nat.ble 1 (gPbArr.getD pid 0)
      let isWide := Nat.ble 12 c.nGpr
      let nOutUses := (uses.filter fun u =>
        !p.foldIpsSet.contains u).length
      let evalReg (r : Nat) : Option (Nat × List ArmInfo × Bool) :=
        let isCaller := Nat.blt r c.nGpr
        let confl := (conflByReg.getD r []).filter fun y => !armShareArr p armEvArr y x
        let zeroPts := if isCaller then callerZeroPts else []
        if confl.isEmpty && zeroPts.isEmpty then none
        else
          let need1 := confl.foldl (fun acc y => acc.bind fun as =>
            (pick fun a =>
              armInteriorArr a (p.armExitArgs.get? a.key) p.varExtArr y).map
              (addArm as ·)) (some [])
          let need := zeroPts.foldl (fun acc pid => acc.bind fun as =>
            (pick fun a => inA a (p.ptIps[pid]?.getD 0)).map (addArm as ·)) need1
          need.bind fun as0 =>
            let as := as0.filter fun a => !as0.any fun b =>
              !Nat.beq b.key a.key && Nat.ble b.lo a.lo && Nat.ble a.hi b.hi
            if as.isEmpty then none
            else
              let entryW := as.foldl (fun n a => n + a.w) 0
              let (exitW, nEx) := as.foldl (fun (ew, ne) a =>
                a.exits.foldl (fun (ew2, ne2) (_, j, w, args) =>
                  if (p.lTrieSets.getD j {}).contains x || natMem x args then
                    (ew2 + w, ne2 + 1)
                  else (ew2, ne2)) (ew, ne)) (0, 0)
              let callW := if isX && isCaller then cw else 0
              let eager := !isBp && Nat.ble dw (entryW + callW)
              let isLoopArm := as.any (fun a => Nat.ble (blockArmKey 0) a.key)
              let loopX := if isLoopArm then 2 else 1
              let effReloadW :=
                if isWide && isLoopArm && Nat.ble 1 nEx then
                  min entryW (max exitW (entryW / 2))
                else min exitW entryW
              let splitOps := (if eager then 1 else as.length) + nEx
              let baseOps := (if isBp then 0 else 1) + nOutUses
              let cost := loopX * effReloadW + (if eager then callW else entryW + 2 * callW)
              let singleUseBlowup := isWide && Nat.ble nOutUses 1 && Nat.ble 3 nEx
              if singleUseBlowup ||
                  (isWide && Nat.blt baseOps splitOps && !Nat.ble (3 * entryW) wx) then none
              else some (cost, as, eager)
      let best := (c.gAlloc ++ usedCs ++ newCs).foldl
        (fun (b : Option (Nat × Nat × List ArmInfo × Bool)) r =>
          match evalReg r, b with
          | none, _ => b
          | some (cost, as, eg), some (_, bc, _, _) =>
            if Nat.blt cost bc then some (r, cost, as, eg) else b
          | some (cost, as, eg), none => some (r, cost, as, eg)) none
      match best with
      | none => none
      | some (r, cost, as, eager) =>
        let usesOut := uses.foldl (fun n u =>
          if as.any (inA · u) || p.foldIpsSet.contains u then n
          else n + (ipWeightOf c p u)) 0
        if !Nat.ble (2 * cost + baseMult) usesOut then none
        else
          let isCaller := Nat.blt r c.nGpr
          let outside := pids.filter fun pid => !as.any fun a => inA a (p.ptIps[pid]?.getD 0)
          let (mFbk, ovFbk) := calcForbFbkMaskFast hArr bkArr xI (p.zextArr.getD x [])
          let bSlot := firstFreeSlotMaskFast 1 mFbk ovFbk
          some (r, bSlot, eager, isCaller, outside, as.map (·.key))

/-- Split a spilled GPR variable into a register outside `evBlks` (a high-pressure sub-region where
`x` is unused) by forcing `evIn` eviction on entry and reloading on exit when profitable. -/
def tryEvictSplitFast {I : Isa} (c : Ctx I) (p : ColorPre I) (x : Nat) (xI peers pids : List Nat)
    (hArr : Array (Home I.Cond)) (bkArr : Array (Option (Nat × SlotWidth × Bool)))
    (gPbArr : Array Nat) (hintArr : Array (Option (Nat × Nat)))
    (isBp : Bool) (dw cw wx slotCost : Nat) : Option (Nat × Nat × Bool × List Nat × List Nat) :=
  if !(c.cfg.regEntry && c.cfg.sink) || !Nat.ble (10 * baseMult) wx then none
  else
    let zeroPids := pids.filter fun pid => !Nat.ble 1 (gPbArr.getD pid 0)
    if zeroPids.isEmpty then none
    else
      let badBlksOpt := zeroPids.foldl (fun (acc : Option (List Nat)) pid =>
        match acc, p.ptBlks[pid]? with
        | some bs, some (some b) => some (if natMem b bs then bs else b :: bs)
        | _, _ => none) (some [])
      match badBlksOpt with
      | none => none
      | some badBlks0 =>
        let (evBlks, evBlkSet) : List Nat × Std.HashSet Nat := badBlks0.foldl
          (fun ((acc, evS) : List Nat × Std.HashSet Nat) b =>
            let (acc, evS) := if evS.contains b then (acc, evS) else (b :: acc, evS.insert b)
            let lhdrs0 :=
              if c.cfg.backEdgeCoal then c.blkLoops.getD b []
              else if c.loops.getD b false then [b] else []
            let lhdrs :=
              if !Nat.ble 12 c.nGpr then lhdrs0
              else
                let unusedH := lhdrs0.filter fun lh =>
                  (union [lh] (c.loopReach.getD lh [])).all fun b2 =>
                    !(p.blkUsesSets.getD b2 {}).contains x &&
                      !(isBp && (p.bparamsSets.getD b2 {}).contains x)
                match unusedH.foldl (fun (best : Option (Nat × Nat)) lh =>
                  let sz := (c.loopReach.getD lh []).length
                  match best with
                  | some (_, bsz) => if Nat.blt sz bsz then some (lh, sz) else best
                  | none => some (lh, sz)) none with
                | some (lhMin, _) => [lhMin]
                | none => lhdrs0
            lhdrs.foldl (fun (acc, evS) lh =>
              (union [lh] (c.loopReach.getD lh [])).foldl (fun (a, evS) b2 =>
                if !evS.contains b2 && (p.lTrieSets.getD b2 {}).contains x &&
                    !(p.blkUsesSets.getD b2 {}).contains x &&
                    !(isBp && (p.bparamsSets.getD b2 {}).contains x) then
                  (b2 :: a, evS.insert b2)
                else (a, evS)) (acc, evS)) (acc, evS)) ([], {})
        let okEv := evBlks.all fun b =>
          !(p.blkUsesSets.getD b {}).contains x &&
            !(isBp && (p.bparamsSets.getD b {}).contains x)
        if !okEv then none
        else
          let inEvBlk (pid : Nat) : Bool := match p.ptBlks[pid]? with
            | some (some b) => evBlkSet.contains b | _ => false
          let pidsOut := pids.filter (!inEvBlk ·)
          if !pidsOut.all (fun pid => Nat.ble 1 (gPbArr.getD pid 0)) then none
          else
            let (wEnter, nEnter) := evBlks.foldl (fun (we, ne) b =>
              (p.edgesByDst.getD b []).foldl (fun (we, ne) (src, dst, w, _) =>
                if !evBlkSet.contains src && (p.lTrieSets.getD dst {}).contains x then
                  (we + w, ne + 1)
                else (we, ne)) (we, ne)) (0, 0)
            let (wExit, nExit, exitArgSet) := evBlks.foldl
              (fun ((wx0, nx0, eas) : Nat × Nat × Std.HashSet Nat) b =>
                (p.edgesBySrc.getD b []).foldl
                  (fun ((wx0, nx0, eas) : Nat × Nat × Std.HashSet Nat) (_, dst, w, args) =>
                    if !evBlkSet.contains dst then
                      let inDst := (p.lTrieSets.getD dst {}).contains x
                      let wx1 := if inDst then wx0 + w else wx0
                      let nx1 := if inDst || natMem x args then nx0 + 1 else nx0
                      let eas1 := args.foldl (fun (t : Std.HashSet Nat) v => t.insert v) eas
                      (wx1, nx1, eas1)
                    else (wx0, nx0, eas)) (wx0, nx0, eas)) (0, 0, ({} : Std.HashSet Nat))
            let canEagerEv := !isBp && Nat.ble 1 cw && Nat.ble (dw + 1) (cw + wEnter)
            let evCost := (if canEagerEv then dw + cw else 2 * cw + wEnter) + min wEnter wExit
            let usesOut := (p.varBlksArr.getD x []).foldl (fun a b =>
              if evBlkSet.contains b then a
              else (c.blkUses.getD b []).foldl (fun n y => if Nat.beq y x then n + 1 else n) a) 0
            let splitOps := (if canEagerEv then 1 else nEnter) + nExit
            let baseOps := (if isBp then 0 else 1) + usesOut
            let minUses := 8
            let maxExits := 1
            let outPbOk := pidsOut.all (fun pid => Nat.ble 2 (gPbArr.getD pid 0)) ||
              Nat.ble minUses usesOut
            if !outPbOk || !Nat.ble 1 wEnter || !Nat.ble (evCost + baseMult) slotCost ||
                !Nat.ble nExit maxExits || !Nat.ble minUses usesOut ||
                !Nat.blt (2 * splitOps) baseOps then
              none
            else
              let isInterior (y : Nat) : Bool :=
                !exitArgSet.contains y && (p.varBlksArr.getD y []).all (evBlkSet.contains ·)
              let forb0 := Id.run do
                let mut fb := Array.replicate p.numG false
                for y in xI do
                  if let .gpr r := hArr.getD y .none then
                    if !fb.getD r false && !isInterior y && r < fb.size then fb := fb.set! r true
                for z in peers do
                  if let .gpr r := hArr.getD z .none then
                    if Nat.ble (r + 1) c.nGpr && r < fb.size then fb := fb.set! r true
                fb
              let evCaller := c.gAlloc.filter (!forb0.getD · false)
              let r? := match evCaller with
                | [] => none
                | [r0] => some r0
                | _ =>
                  let affAv := if Nat.blt c.nGpr 12 then p.affArr else p.affNonInterfArr
                  let xIPref := if Nat.blt c.nGpr 12 then xI else []
                  let (pa, _, _, av) := calcScoresFast p.numG x c.cfg.backEdgeCoal hArr hintArr
                    p.abiGArr p.affArr p.antiArr p.interfMult p.hasAffOrAbi
                    (xI := xIPref) (affAvoidArr := affAv)
                  bestRegPrefArr pa av evCaller
              match r? with
              | none => none
              | some r =>
                let (mFbk, ovFbk) := calcForbFbkMaskFast hArr bkArr xI peers
                let bSlot := firstFreeSlotMaskFast 1 mFbk ovFbk
                some (r, bSlot, canEagerEv, pidsOut, evBlks)

/-- Split a spilled GPR variable `x` across multi-block inner loops where `x` is live-in but
completely unused: evict `x` to a backup slot on loop entry and reload on loop exits so `x`
keeps a GPR outside while freeing that GPR for hot inner-loop variables. -/
def tryLoopBoundarySplitFast {I : Isa} (c : Ctx I) (p : ColorPre I) (x : Nat) (xI pids : List Nat)
    (hArr : Array (Home I.Cond)) (bkArr : Array (Option (Nat × SlotWidth × Bool)))
    (gPbArr : Array Nat) (_hintArr : Array (Option (Nat × Nat))) (usedCs : List Nat)
    (isBp isX : Bool) (dw cw csThresh wx _slotCost : Nat) :
    Option (Nat × Nat × Bool × Bool × List Nat × List Nat) :=
  let isWide := Nat.ble 12 c.nGpr
  let wideSplitOk :=
    isWide && Nat.ble ((if !isBp && Nat.ble (dw + 1) cw then dw + cw else 2 * cw) + 1) _slotCost
  if !(c.cfg.regEntry && c.cfg.sink && c.cfg.armEvict && c.cfg.armLoops && c.cfg.backEdgeCoal) ||
      !Nat.ble (2 * baseMult) wx || (isX && !c.cfg.armX && !wideSplitOk) then none
  else
    let unusedLoops := (p.varBlksArr.getD x []).filter fun b =>
      c.loops.getD b false && (p.lTrieSets.getD b {}).contains x &&
        let rch := union [b] (c.loopReach.getD b [])
        rch.all fun b2 =>
          !(p.blkUsesSets.getD b2 {}).contains x &&
            !(isBp && (p.bparamsSets.getD b2 {}).contains x)
    let unusedBlks :=
      if !isWide then []
      else (p.varBlksArr.getD x []).filter fun b =>
        p.lTrieSets.contains b && (p.lTrieSets.getD b {}).contains x &&
          !(p.blkUsesSets.getD b {}).contains x &&
          !(p.bparamsSets.getD b {}).contains x &&
          !((p.edgesBySrc.getD b []).any fun (_, _, _, args) => natMem x args)
    if unusedLoops.isEmpty && unusedBlks.isEmpty then none
    else
      let uses := (p.useIpsArr.getD x []).filter (!p.foldIpsSet.contains ·)
      let usesOut := uses.length
      if Nat.beq usesOut 0 then none
      else
        let usesOutW := uses.foldl (fun n u => n + (ipWeightOf c p u)) 0
        let baseOps := (if isBp then 0 else 1) + usesOut
        let loopInfo0 := unusedLoops.map fun lh =>
          let bs := union [lh] (c.loopReach.getD lh [])
          (lh, bs, hashSetOfList bs)
        let loopInfo :=
          if isWide then loopInfo0.mergeSort fun a b => Nat.ble a.2.1.length b.2.1.length
          else loopInfo0
        let xBlkList := p.varBlksArr.getD x []
        let xBlkSet := hashSetOfList xBlkList
        let loopEvBlks := loopInfo.foldl (fun acc (_, bs, _) => union bs acc) []
        let allEvBlks := if isWide then union unusedBlks loopEvBlks else loopEvBlks
        let allEvSet := hashSetOfList allEvBlks
        let conflByReg : Array (List Nat) := Id.run do
          let mut arr := Array.replicate p.numG []
          for y in xI do
            if let .gpr ry := hArr.getD y .none then
              arr := pushArr arr ry y
          arr
        let callerZeroPts := pids.filter fun pid => !Nat.ble 1 (gPbArr.getD pid 0)
        let csW := if isX then _slotCost else wx
        let newCs := if Nat.ble csThresh csW then c.csIds.filter (!natMem · usedCs) else []
        let addLoop (ls : List (Nat × List Nat × Std.HashSet Nat))
            (e : Nat × List Nat × Std.HashSet Nat) :
            List (Nat × List Nat × Std.HashSet Nat) :=
          if ls.any (fun d => Nat.beq d.1 e.1) then ls else e :: ls
        let closeUnusedBlks (seed : List Nat) : List Nat :=
          seed.foldl (fun acc b =>
            let acc1 := if natMem b acc then acc else b :: acc
            (c.blkLoops.getD b []).foldl (fun a2 lh =>
              match loopInfo.find? (fun (lh', _, _) => Nat.beq lh lh') with
              | some (_, bs, _) => union bs a2
              | none => a2) acc1) []
        let evalReg (r : Nat) : Option (Nat × Bool × List Nat × List Nat) :=
          let isCaller := Nat.blt r c.nGpr
          let confl := conflByReg.getD r []
          let zeroPts := if isCaller then callerZeroPts else []
          if confl.isEmpty && zeroPts.isEmpty then none
          else
            let okAll :=
              confl.all (fun y =>
                let ybs := p.varBlksArr.getD y []
                let ov := if isWide then ybs.filter (xBlkSet.contains ·) else ybs
                !ov.isEmpty && ov.all (allEvSet.contains ·)) &&
              zeroPts.all (fun pid =>
                match p.ptBlks[pid]? with
                | some (some b) => allEvSet.contains b
                | _ => false)
            if !okAll then none
            else
              let evBlks :=
                if isWide then
                  let s1 := confl.foldl (fun acc y =>
                    union ((p.varBlksArr.getD y []).filter (xBlkSet.contains ·)) acc) []
                  let s2 := zeroPts.foldl (fun acc pid =>
                    match p.ptBlks[pid]? with
                    | some (some b) => if natMem b acc then acc else b :: acc
                    | _ => acc) s1
                  closeUnusedBlks s2
                else
                  let need0 : List (Nat × List Nat × Std.HashSet Nat) :=
                    confl.foldl (fun acc y =>
                      let ybs := p.varBlksArr.getD y []
                      match loopInfo.find? (fun (_, _, s) => ybs.all (s.contains ·)) with
                      | some e => addLoop acc e
                      | none =>
                        loopInfo.foldl (fun a2 e@(_, _, s) =>
                          if ybs.any (s.contains ·) then addLoop a2 e else a2) acc) []
                  let need := zeroPts.foldl (fun acc pid =>
                    match p.ptBlks[pid]? with
                    | some (some b) =>
                      match loopInfo.find? (fun (_, _, s) => s.contains b) with
                      | some e => addLoop acc e
                      | none => acc
                    | _ => acc) need0
                  need.foldl (fun acc (_, bs, _) => union bs acc) []
              if evBlks.isEmpty then none
              else
                let evBlkSet := hashSetOfList evBlks
                let (wEnter, nEnter) := evBlks.foldl (fun (we, ne) b =>
                  (p.edgesByDst.getD b []).foldl (fun (we, ne) (src, dst, w, _) =>
                    if !evBlkSet.contains src && (p.lTrieSets.getD dst {}).contains x then
                      (we + w, ne + 1)
                    else (we, ne)) (we, ne)) (0, 0)
                let (wExit, nExit, exitArgSet) := evBlks.foldl
                  (fun ((wx0, nx0, eas) : Nat × Nat × Std.HashSet Nat) b =>
                    (p.edgesBySrc.getD b []).foldl
                      (fun ((wx0, nx0, eas) : Nat × Nat × Std.HashSet Nat) (_, dst, w, args) =>
                        if !evBlkSet.contains dst then
                          let liveOrArg := (p.lTrieSets.getD dst {}).contains x || natMem x args
                          let wx1 := if liveOrArg then wx0 + w else wx0
                          let nx1 := if liveOrArg then nx0 + 1 else nx0
                          let eas1 := args.foldl (fun t v => t.insert v) eas
                          (wx1, nx1, eas1)
                        else (wx0, nx0, eas)) (wx0, nx0, eas)) (0, 0, ({} : Std.HashSet Nat))
                let maxLoopEx := if isWide then 12 else 4
                if !Nat.ble 1 wEnter || !Nat.ble nExit maxLoopEx ||
                    confl.any (exitArgSet.contains ·) then none
                else
                  let callW := if isX && isCaller then cw else 0
                  let canEagerEv := !isBp && Nat.ble dw (wEnter + callW)
                  let exitReloadW :=
                    if isWide && !isX && Nat.ble 1 nExit then
                      min wEnter (max wExit (wEnter / 2))
                    else min wEnter wExit
                  let evCost :=
                    (if canEagerEv then dw + callW else 2 * callW + wEnter) + exitReloadW
                  let splitOps := (if canEagerEv then 1 else nEnter) + nExit
                  let statBad := isWide &&
                    ((Nat.ble usesOut 1 && Nat.ble 3 nExit) ||
                     (!isX && Nat.blt baseOps splitOps && !Nat.ble (3 * wEnter) usesOutW) ||
                     (!canEagerEv && Nat.ble baseOps splitOps))
                  let costOk :=
                    if isWide then
                      !statBad && Nat.ble (evCost + baseMult) _slotCost &&
                        (Nat.blt splitOps baseOps ||
                          Nat.ble (2 * evCost + baseMult) _slotCost)
                    else
                      (Nat.blt splitOps baseOps || Nat.ble (3 * evCost + baseMult) usesOutW) &&
                        Nat.ble (2 * evCost + baseMult) usesOutW
                  if costOk then
                    let inEvBlk (pid : Nat) : Bool := match p.ptBlks[pid]? with
                      | some (some b) => evBlkSet.contains b | _ => false
                    let pidsOut := pids.filter (!inEvBlk ·)
                    if isCaller && !pidsOut.all (fun pid => Nat.ble 1 (gPbArr.getD pid 0)) then
                      none
                    else some (evCost, canEagerEv, pidsOut, evBlks)
                  else none
        let best := (c.gAlloc ++ usedCs ++ newCs).foldl
          (fun (b : Option (Nat × Nat × Bool × List Nat × List Nat)) r =>
            match evalReg r, b with
            | none, _ => b
            | some (cost, eg, pOut, ebs), some (_, bc, _, _, _) =>
              if Nat.blt cost bc then some (r, cost, eg, pOut, ebs) else b
            | some (cost, eg, pOut, ebs), none => some (r, cost, eg, pOut, ebs)) none
        match best with
        | none => none
        | some (r, _, canEagerEv, pidsOut, evBlks) =>
          let isCaller := Nat.blt r c.nGpr
          let (mFbk, ovFbk) := calcForbFbkMaskFast hArr bkArr xI (p.zextArr.getD x [])
          let bSlot := firstFreeSlotMaskFast 1 mFbk ovFbk
          some (r, bSlot, canEagerEv, isCaller, pidsOut, evBlks)

/-- Retroactively evict unused outer-loop holders of register `r` across the tightest inner loop
enclosing hot variable `x` when outer-boundary eviction beats spilling `x` inside the loop. -/
def tryInnerLoopEvictHolderFast {I : Isa} (c : Ctx I) (p : ColorPre I) (x : Nat)
    (xI pids : List Nat) (hArr : Array (Home I.Cond))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (gPbArr : Array Nat)
    (armEvArr : Array (List Nat)) (usedCs : List Nat) (isBp isX : Bool) (wx slotCost : Nat) :
    Option (Nat × Bool × List (Nat × Bool) × List Nat × List Nat) :=
  if !(c.cfg.regEntry && c.cfg.sink && c.cfg.armEvict && c.cfg.armLoops && c.cfg.backEdgeCoal) ||
      !Nat.ble (10 * baseMult) wx then none
  else match p.varBlksArr.getD x [] with
  | [] => none
  | xBlks@(b0 :: _) =>
    let xBaseOps := (if isBp then 0 else 1) +
      ((p.useIpsArr.getD x []).filter (!p.foldIpsSet.contains ·)).length
    let tight? := (c.blkLoops.getD b0 []).foldl
      (fun (best : Option (Nat × List Nat × Std.HashSet Nat)) lh =>
        let bs := union [lh] (c.loopReach.getD lh [])
        let s := hashSetOfList bs
        if !xBlks.all (s.contains ·) then best
        else match best with
          | some b => if Nat.blt bs.length b.1 then some (bs.length, bs, s) else best
          | none => some (bs.length, bs, s)) none
    tight?.bind fun (_, evBlks, evBlkSet) =>
      let exitEdges := evBlks.flatMap fun b =>
        (p.edgesBySrc.getD b []).filter fun (_, dst, _, _) => !evBlkSet.contains dst
      let enterEdges := evBlks.flatMap fun b =>
        (p.edgesByDst.getD b []).filter fun (src, _, _, _) => !evBlkSet.contains src
      if enterEdges.isEmpty || exitEdges.any (fun (_, dst, _, args) =>
          (p.lTrieSets.getD dst {}).contains x || natMem x args) then none
      else
        let conflByReg : Array (List Nat) := Id.run do
          let mut arr := Array.replicate p.numG []
          for y in xI do
            if let .gpr ry := hArr.getD y .none then arr := pushArr arr ry y
          arr
        let evalReg (r : Nat) : Option (Nat × Bool × List (Nat × Bool) × List Nat) :=
          let isCaller := Nat.blt r c.nGpr
          let confl := conflByReg.getD r []
          if confl.isEmpty then none
          else
            let extraPids := if !isCaller then []
              else pids.filter fun pid => !confl.any fun y => natMem pid (p.gVpArr.getD y [])
            if isCaller && !extraPids.all (fun pid => Nat.ble 1 (gPbArr.getD pid 0)) then none
            else
              let resOpt := confl.foldl (fun (acc : Option (Nat × Nat × List (Nat × Bool))) y =>
                acc.bind fun (costAcc, opsAcc, ysAcc) =>
                  let yIsBp := p.isBPArr.getD y false
                  if !(armEvArr.getD y []).isEmpty || !(p.zextArr.getD y []).isEmpty ||
                      !evBlks.all (fun b => (p.lTrieSets.getD b {}).contains y &&
                        !(p.blkUsesSets.getD b {}).contains y &&
                        !(yIsBp && (p.bparamsSets.getD b {}).contains y)) then none
                  else
                    let (wEn, nEn) := enterEdges.foldl (fun (we, ne) (_, dst, w, _) =>
                      if (p.lTrieSets.getD dst {}).contains y then (we + w, ne + 1) else (we, ne))
                      (0, 0)
                    let (wEx, nEx) := exitEdges.foldl (fun (wx0, nx0) (_, dst, w, args) =>
                      if (p.lTrieSets.getD dst {}).contains y || natMem y args then
                        (wx0 + w, nx0 + 1)
                      else (wx0, nx0)) (0, 0)
                    if !Nat.ble 1 wEn || !Nat.ble nEx 2 then none
                    else
                      let (stW, stOps, eg) := match bkArr.getD y none with
                        | some (_, _, true) => (0, 0, true)
                        | some (_, _, false) => (wEn, nEn, false)
                        | none =>
                          let dwY := p.defWArr.getD y baseMult
                          let e := !yIsBp && Nat.ble dwY wEn
                          (if e then dwY else wEn, if e then 1 else nEn, e)
                      some (costAcc + stW + wEx, opsAcc + stOps + nEx, (y, eg) :: ysAcc))
                (some (0, 0, []))
              resOpt.bind fun (totCost, totOps, holders) =>
                if (Nat.blt totOps xBaseOps || Nat.ble (4 * totCost + baseMult) wx) &&
                    Nat.ble (2 * totCost + baseMult) slotCost &&
                    Nat.ble (2 * totCost + baseMult) wx then
                  some (totCost, isCaller, holders, extraPids)
                else none
        let cands := if isX then usedCs else usedCs ++ c.gAlloc
        (cands.foldl (fun (b : Option (Nat × Nat × Bool × List (Nat × Bool) × List Nat)) r =>
          match evalReg r, b with
          | none, _ => b
          | some (cost, ic, hs, ep), some (_, bc, _, _, _) =>
            if Nat.blt cost bc then some (r, cost, ic, hs, ep) else b
          | some (cost, ic, hs, ep), none => some (r, cost, ic, hs, ep)) none).map
          fun (r, _, ic, hs, ep) => (r, ic, hs, ep, evBlks)

def pickSlotFast {C : Type} (affs : List (Nat × Nat)) (hArr : Array (Home C))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (xI peers : List Nat) (w : SlotWidth)
    (avoidMask : UInt64 := 0) : Nat :=
  pickSlotMaskFast affs hArr bkArr xI peers w avoidMask

@[inline] private def updAntiSt {I : Isa} (p : ColorPre I) (x r : Nat)
    (aS pS : Array Nat) : Array Nat × Array Nat :=
  if !p.useJumps then (aS, pS)
  else
    let xE := p.varAnti.getD x []
    if xE.isEmpty then (aS, pS) else addAntiHome p.numG xE r aS pS

@[inline] private def pickGprCandFast {I : Isa} (c : Ctx I) (p : ColorPre I)
    (hArr : Array (Home I.Cond)) (hintArr : Array (Option (Nat × Nat)))
    (aSum pSum : Array Nat) (x : Nat) (usedMask : UInt64 := 0) (remIsXCnt : Nat := 0) :
    List Nat → Option Nat
  | [] => none
  | [r0] => some r0
  | cands@(r0 :: _) =>
    let noAnti := if p.useJumps then (p.varAnti.getD x []).isEmpty
      else (p.antiArr.getD x []).isEmpty
    let affAv := if Nat.blt c.nGpr 12 then p.affArr else p.affNonInterfArr
    let packCaller := Nat.ble 12 c.nGpr && !p.crossArr.getD x false && Nat.ble 3 remIsXCnt
    if (p.abiGArr.getD x []).isEmpty && (p.affArr.getD x []).isEmpty && noAnti then
      if packCaller then
        (cands.find? (hasBit usedMask ·)) <|> some r0
      else
        let im := p.interfMult.getD x []
        if !hasActiveAvoidFast hArr hintArr p.hasAffOrAbi im then some r0
        else
          let av := calcAvoidOnlyFast p.numG x hArr hintArr p.abiGArr affAv
            p.interfMult p.hasAffOrAbi
          bestRegPrefArr (Array.replicate p.numG 0) av cands
    else
      let xIPref := if Nat.blt c.nGpr 12 then p.interfDedup.getD x [] else []
      let (prefArr, _, antiArr, avoidArr0) := calcScoresFast p.numG x c.cfg.backEdgeCoal
        hArr hintArr p.abiGArr p.affArr p.antiArr p.interfMult p.hasAffOrAbi
        p.useJumps p.varAnti aSum pSum xIPref affAv
      let avoidArr :=
        if !packCaller then avoidArr0
        else Id.run do
          let mut av := avoidArr0
          for r in cands do
            if r < c.nGpr && !hasBit usedMask r && r < av.size then
              av := av.set! r (av[r]! + 64 * baseMult)
          av
      if c.cfg.backEdgeCoal then bestRegNetArr prefArr antiArr avoidArr cands
      else bestRegPrefArr prefArr avoidArr cands

/-- Color one variable `x` of weight `wx` with unbundled `ColorStArr` fields so arrays keep
refcount 1 for in-place `Array.set!` mutation. -/
def colorOneFast {I : Isa} (c : Ctx I) (p : ColorPre I) :
    ColorStArr I.Cond → Nat → Nat → (remIsXCnt : Nat := 0) → (remIsXMaxW : Nat := 0) →
    (remNeedCs : Nat := 0) → (usedMask : UInt64 := 0) → ColorStArr I.Cond
  | ⟨hArr, usedCs, nslots, gPbArr, vPbArr, bkArr, hintArr, forceEv, armEvArr, aSum, pSum⟩,
      wx, x, remIsXCnt, remIsXMaxW, remNeedCs, usedMask =>
  let xI := p.interfDedup.getD x []
  let peers := p.zextArr.getD x []
  let isX := p.crossArr.getD x false
  let cw := p.cwArr.getD x 0
  let dw := p.defWArr.getD x baseMult
  let isBp := p.isBPArr.getD x false
  let isWide := Nat.ble 12 c.nGpr
  let isLoopX := p.loopCallArr.getD x false
  let hasOpUse := p.opUseArr.getD x false
  let isLoopInv := isWide && isLoopX && (p.varBlksArr.getD x []).any fun b =>
    c.loops.getD b false && (p.lTrieSets.getD b {}).contains x
  let canEager := isX && !isBp &&
    (Nat.ble (dw + 1) cw ||
      (isWide && isLoopX && (Nat.ble dw baseMult || (isLoopInv && Nat.ble (8 * dw) wx))))
  let splitCost := if canEager then dw + cw else 2 * cw
  let slotCost := wx + if p.isFnParamArr.getD x false then baseMult else 0
  let lazyColdBad :=
    isWide && isX && !canEager && isLoopX && Nat.blt wx (16 * baseMult)
  let splitOk := Nat.ble (splitCost + 1) slotCost && !lazyColdBad
  let hasSpareCs := c.cfg.backEdgeCoal && Nat.blt (usedCs.length + remNeedCs) c.csIds.length
  let yieldCsForLoopBp :=
    isWide && canEager && splitOk && !hasSpareCs && Nat.blt cw (8 * baseMult) &&
      !Nat.ble (160 * baseMult) slotCost
  let blockCheapWide :=
    isWide && isLoopX && hasOpUse && (!canEager || (hasSpareCs && !yieldCsForLoopBp))
  let cheapSplit := isX && splitOk &&
    (yieldCsForLoopBp ||
      (!blockCheapWide &&
        (if !c.cfg.backEdgeCoal then Nat.ble splitCost c.csCost
         else if hasSpareCs then Nat.blt (splitCost + baseMult) c.csCost
         else Nat.blt splitCost c.csCost)))
  match p.banksArr.getD x .gpr with
  | .gpr =>
    let bpSlotPref : Option Nat :=
      if !isBp then none
      else
        let xs := p.affArr.getD x []
        let totAff := xs.foldl (fun a (_, w) => a + w) 0 +
          (p.abiGArr.getD x []).foldl (fun a (_, w) => a + w) 0
        let (mFs, ovFs) := calcForbFsMaskFast hArr bkArr xI peers
        let slotWMap := Id.run do
          let mut acc : Std.HashMap Nat Nat := {}
          for (y, wy) in xs do
            if let .slot b0 .w64 := hArr.getD y .none then
              if slotRangeFreeMask b0 1 mFs ovFs then
                acc := acc.insert b0 (acc.getD b0 0 + wy)
          acc
        let best := slotWMap.fold (fun (b : Option (Nat × Nat)) s0 w0 =>
          match b with
          | some (_, bw) => if Nat.blt bw w0 then some (s0, w0) else b
          | none => some (s0, w0)) none
        match best with
        | some (s0, sw) =>
          if Nat.ble 1 sw && Nat.ble totAff (2 * sw) && Nat.ble (3 * wx) sw then some s0 else none
        | none => none
    match bpSlotPref with
    | some s0 =>
      ⟨hArr.set! x (.slot s0 .w64), usedCs, max nslots (s0 + 1),
        gPbArr, vPbArr, bkArr, hintArr, forceEv, armEvArr, aSum, pSum⟩
    | none =>
      let rec collectForb (fb : UInt64) : List Nat → UInt64
        | [] => fb
        | y :: rest =>
          let fb' := match hArr.getD y .none with
            | .gpr r =>
              if !hasBit fb r &&
                  ((armEvArr.getD y []).isEmpty || !armShareArr p armEvArr y x) then
                fb ||| regBit r
              else fb
            | _ => fb
          collectForb fb' rest
      let forb : UInt64 := collectForb 0 xI
      let pids := p.gVpArr.getD x []
      let cpids := p.gCpArr.getD x []
      let sharedPeerReg? : Option (Nat × List Nat) :=
        if isX then none
        else peers.findSome? fun z =>
          match hArr.getD z .none with
          | .gpr r =>
            if Nat.blt r c.nGpr && (bkArr.getD z none).isNone && !hasBit forb r then
              let zPids := p.gVpArr.getD z []
              let extraPids :=
                if zPids.length > 4 then
                  let zs := hashSetOfList zPids
                  pids.filter (!zs.contains ·)
                else pids.filter (!natMem · zPids)
              if extraPids.all (fun pid => Nat.ble 1 (gPbArr.getD pid 0)) then some (r, extraPids)
              else none
            else none
          | _ => none
      match sharedPeerReg? with
      | some (r, extraPids) =>
        let (aS1, pS1) := updAntiSt p x r aSum pSum
        ⟨hArr.set! x (.gpr r), usedCs, nslots, decPtsArr extraPids gPbArr,
          vPbArr, bkArr, hintArr, forceEv, armEvArr, aS1, pS1⟩
      | none =>
        let callerOk := pids.all (fun pid => Nat.ble 1 (gPbArr.getD pid 0))
        let caller :=
          if !callerOk then []
          else
            let forbCaller : UInt64 :=
              if peers.isEmpty then forb
              else peers.foldl (fun fb z =>
                match hArr.getD z .none with
                | .gpr r =>
                  if ((bkArr.getD z none).isSome || isX) && Nat.ble (r + 1) c.nGpr then
                    fb ||| regBit r
                  else fb
                | _ => fb) forb
            c.gAlloc.filter (!hasBit forbCaller ·)
        let csFree := usedCs.filter (!hasBit forb ·)
        let baseCsThresh :=
          if c.cfg.backEdgeCoal || Nat.ble c.nGpr 8 then 2 * baseMult else 3 * baseMult
        let csThresh := max baseCsThresh c.csCost
        let csW := if c.cfg.backEdgeCoal && isX then slotCost else wx
        let newCs := if Nat.ble csThresh csW then
            c.csIds.filter (fun r => !natMem r usedCs && !hasBit forb r) else []
        let csOkForLocal :=
          Nat.blt c.nGpr 12 ||
          Nat.blt (usedCs.length + remIsXCnt) c.csIds.length ||
          (if isBp || p.isRematDefArr.getD x false then Nat.ble (3 * remIsXMaxW) wx
           else Nat.ble remIsXMaxW wx)
        let newCsLocal := if csOkForLocal then newCs else []
        let pickCand := pickGprCandFast c p hArr hintArr aSum pSum x usedMask remIsXCnt
        let regChoice? : Option (Nat × Bool) :=
          if !isX then
            match pickCand (caller ++ csFree) with
            | some r => some (r, false)
            | none => (pickCand newCsLocal).map (·, true)
          else
            match pickCand csFree with
            | some r => some (r, false)
            | none =>
              match (if cheapSplit then pickCand caller else none) with
              | some r => some (r, false)
              | none =>
                match pickCand newCs with
                | some r => some (r, true)
                | none => (if splitOk then pickCand caller else none).map (·, false)
        match regChoice? with
        | some (r, isNewCs) =>
          let (aS1, pS1) := updAntiSt p x r aSum pSum
          if isNewCs then
            ⟨hArr.set! x (.gpr r), usedCs ++ [r], nslots, incPtsArr cpids gPbArr,
              vPbArr, bkArr, hintArr, forceEv, armEvArr, aS1, pS1⟩
          else if isX && Nat.ble (r + 1) c.nGpr then
            let (mFbk, ovFbk) := calcForbFbkMaskFast hArr bkArr xI peers
            let b := firstFreeSlotMaskFast 1 mFbk ovFbk
            ⟨hArr.set! x (.gpr r), usedCs, max nslots (b + 1), decPtsArr pids gPbArr,
              vPbArr, bkArr.set! x (some (b, .w64, canEager)), hintArr, forceEv, armEvArr,
              aS1, pS1⟩
          else
            let gPb1 :=
              if Nat.ble (r + 1) c.nGpr then decPtsArr pids gPbArr else incPtsArr cpids gPbArr
            ⟨hArr.set! x (.gpr r), usedCs, nslots, gPb1, vPbArr, bkArr, hintArr, forceEv,
              armEvArr, aS1, pS1⟩
        | none =>
          match tryEvictSplitFast c p x xI peers pids hArr bkArr gPbArr hintArr
              isBp dw cw wx slotCost with
          | some (r, bSlot, eager, pidsOut, evBlks) =>
            let fe := evBlks.foldl (fun t b => triePush t b x) forceEv
            let (aS1, pS1) := updAntiSt p x r aSum pSum
            ⟨hArr.set! x (.gpr r), usedCs, max nslots (bSlot + 1), decPtsArr pidsOut gPbArr,
              vPbArr, bkArr.set! x (some (bSlot, .w64, eager)), hintArr, fe, armEvArr, aS1, pS1⟩
          | none =>
            let armEv? :=
              if !peers.isEmpty || (isX && !c.cfg.armX && !(isWide && splitOk)) then none
              else tryArmEvictFast c p x xI pids hArr bkArr gPbArr armEvArr usedCs
                isBp isX dw cw csThresh wx
            match armEv? with
            | some (r, bSlot, eager, isCaller, outside, asKeys) =>
              let usedCs' := if !isCaller && !natMem r usedCs then usedCs ++ [r] else usedCs
              let gPb1 := if isCaller then decPtsArr outside gPbArr else incPtsArr cpids gPbArr
              let (aS1, pS1) := updAntiSt p x r aSum pSum
              ⟨hArr.set! x (.gpr r), usedCs', max nslots (bSlot + 1), gPb1, vPbArr,
                bkArr.set! x (some (bSlot, .w64, eager)), hintArr, forceEv,
                armEvArr.set! x asKeys, aS1, pS1⟩
            | none =>
              let loopEv? := if !peers.isEmpty then none
                else tryLoopBoundarySplitFast c p x xI pids hArr bkArr gPbArr hintArr usedCs
                  isBp isX dw cw csThresh wx slotCost
              match loopEv? with
              | some (r, bSlot, eager, isCaller, pidsOut, evBlks) =>
                let usedCs' := if !isCaller && !natMem r usedCs then usedCs ++ [r] else usedCs
                let fe := evBlks.foldl (fun t b => triePush t b x) forceEv
                let gPb1 := if isCaller then decPtsArr pidsOut gPbArr else incPtsArr cpids gPbArr
                let (aS1, pS1) := updAntiSt p x r aSum pSum
                ⟨hArr.set! x (.gpr r), usedCs', max nslots (bSlot + 1), gPb1, vPbArr,
                  bkArr.set! x (some (bSlot, .w64, eager)), hintArr, fe, armEvArr, aS1, pS1⟩
              | none =>
                let holderEv? := if !peers.isEmpty then none
                  else tryInnerLoopEvictHolderFast c p x xI pids hArr bkArr gPbArr armEvArr
                    usedCs isBp isX wx slotCost
                match holderEv? with
                | some (r, isCaller, holders, extraPids, evBlks) =>
                  let (bkArr', nslots', fe') := holders.foldl
                    (fun (bkA, ns, feAcc) (y, eagerY) =>
                      let (bkA1, ns1) :=
                        if (bkA.getD y none).isSome then (bkA, ns)
                        else
                          let (mFbkY, ovFbkY) := calcForbFbkMaskFast hArr bkA
                            (p.interfDedup.getD y []) (p.zextArr.getD y [])
                          let bSlotY := firstFreeSlotMaskFast 1 mFbkY ovFbkY
                          (bkA.set! y (some (bSlotY, .w64, eagerY)), max ns (bSlotY + 1))
                      let fe1 := evBlks.foldl (fun t b =>
                        if natMem y (t.getD b []) then t else triePush t b y) feAcc
                      (bkA1, ns1, fe1)) (bkArr, nslots, forceEv)
                  let gPb1 :=
                    if isCaller then decPtsArr extraPids gPbArr else incPtsArr cpids gPbArr
                  let (aS1, pS1) := updAntiSt p x r aSum pSum
                  ⟨hArr.set! x (.gpr r), usedCs, nslots', gPb1, vPbArr, bkArr', hintArr, fe',
                    armEvArr, aS1, pS1⟩
                | none =>
                  let avSlot := calcAvoidSlotMaskFast x hArr p.affArr xI
                  let b := pickSlotFast (p.affArr.getD x []) hArr bkArr xI peers .w64 avSlot
                  let hint1 :=
                    if !c.cfg.cacheHint then hintArr
                    else
                      let (prefArr, prefRegs) := calcPrefFast p.numG x hArr p.abiGArr p.affArr
                      let best := prefRegs.foldl (fun (b : Option (Nat × Nat)) r =>
                        let tw := prefArr.getD r 0
                        match b with
                        | some (_, bw) => if Nat.blt bw tw then some (r, tw) else b
                        | none =>
                          if Nat.ble (r + 1) (c.nGpr + c.csIds.length) then some (r, tw) else none)
                        none
                      match best with
                      | some (r, _) => hintArr.set! x (some (r, wx))
                      | none => hintArr
                  ⟨hArr.set! x (.slot b .w64), usedCs, max nslots (b + 1),
                    gPbArr, vPbArr, bkArr, hint1, forceEv, armEvArr, aSum, pSum⟩
  | .vec w =>
    let forb : UInt64 := Id.run do
      let mut fb : UInt64 := 0
      for y in xI do
        if let .vec v := hArr.getD y .none then fb := fb ||| regBit v
      fb
    let pids := p.vVpArr.getD x []
    let cands := if (!isX || splitOk) && pids.all (fun pid => Nat.ble 1 (vPbArr.getD pid 0)) then
        c.vAlloc.filter (!hasBit forb ·) else []
    let v? := match cands with
      | [] => none
      | [v] => some v
      | _ =>
        let (prefArr, avoidArr) := Id.run do
          let mut pa := Array.replicate p.numV 0
          for (v, wv) in p.abiVArr.getD x [] do pa := addRegW pa v wv
          for (y, wy) in p.affArr.getD x [] do
            match hArr.getD y .none with
            | .vec vy => pa := addRegW pa vy wy
            | .none => for (vy, wv) in p.abiVArr.getD y [] do pa := addRegW pa vy (min wy wv / 2)
            | _ => pure ()
          let mut av := Array.replicate p.numV 0
          for (y, wy) in p.antiArr.getD x [] do
            if let .vec vy := hArr.getD y .none then av := addRegW av vy wy
          for (z, mult) in p.interfMult.getD x [] do
            if let .none := hArr.getD z .none then
              for (vz, wz) in p.abiVArr.getD z [] do av := addRegW av vz (mult * wz)
          (pa, av)
        bestRegPrefArr prefArr avoidArr cands
    match v? with
    | some v =>
      let vPb1 := if Nat.ble (v + 1) c.nVec then decPtsArr pids vPbArr else vPbArr
      if isX then
        let (mFbk, ovFbk) := calcForbFbkMaskFast hArr bkArr xI peers
        let b := firstFreeSlotMaskFast w.slots mFbk ovFbk
        ⟨hArr.set! x (.vec v), usedCs, max nslots (b + w.slots), gPbArr, vPb1,
          bkArr.set! x (some (b, w, canEager)), hintArr, forceEv, armEvArr, aSum, pSum⟩
      else
        ⟨hArr.set! x (.vec v), usedCs, nslots, gPbArr, vPb1, bkArr, hintArr, forceEv,
          armEvArr, aSum, pSum⟩
    | none =>
      let b := pickSlotFast (p.affArr.getD x []) hArr bkArr xI peers w
      ⟨hArr.set! x (.slot b w), usedCs, max nslots (b + w.slots),
        gPbArr, vPbArr, bkArr, hintArr, forceEv, armEvArr, aSum, pSum⟩

/-- Array-backed 2-pass iterative recoloring with cross-class `caller ↔ usedCs` coalescing and
cluster recoloring preserving `gPb` pressure budgets and `usedCs` (zero extra CS push/pop). -/
def refineColorsArr {I : Isa} (c : Ctx I) (p : ColorPre I) (order : List (Nat × Nat))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (armEvArr : Array (List Nat))
    (forceEv : Trie (List Nat)) (usedCs : List Nat) (hArr0 : Array (Home I.Cond))
    (aSum0 pSum0 : Array Nat := #[]) (gPbArr0 : Array Nat := #[]) : Array (Home I.Cond) :=
  let forceArr := markForceArr p.nv forceEv
  let shareFn := armShareArr p armEvArr
  let pass := refinePassArrCore c order p.interfDedup p.gVpArr p.gCpArr p.affNonInterfArr
    p.antiArr p.abiGArr p.zextArr armEvArr p.crossArr bkArr forceArr usedCs shareFn p.useJumps
    p.numG p.varAnti
  let (h1, a1, p1, gPb1) := pass (hArr0, aSum0, pSum0, gPbArr0)
  let (h2, a2, p2) :=
    if c.cfg.joinCoal then
      swapColorsArrCore c order p.interfDedup p.affNonInterfArr p.antiArr p.abiGArr p.zextArr
        armEvArr p.varBlksArr forceEv usedCs shareFn p.useJumps p.numG p.varAnti h1 a1 p1
    else (h1, a1, p1)
  let st3 := pass (h2, a2, p2, gPb1)
  let st4 := clusterColorsArrCore c order p.interfDedup p.gVpArr p.gCpArr p.affNonInterfArr
    p.antiArr p.abiGArr p.zextArr armEvArr p.crossArr bkArr forceArr usedCs shareFn p.useJumps
    p.numG p.varAnti st3
  (pass st4).1

def colorVarsArr {I : Isa} (c : Ctx I) (nv : Nat) (banksArr : Array Bank)
    (flagHome : Trie I.Cond) (acc : GatherAcc) (fnParams : List Nat)
    (fnAbi : List (Option (Sum Nat Nat)))
    (arms : List ArmInfo) (varExtArr : Array (Option (Nat × Nat)))
    (useIpsArr : Array (List Nat)) (foldIpsSet : Std.HashSet Nat)
    (lTrieSets blkUsesSets bparamsSets : Std.HashMap Nat (Std.HashSet Nat))
    (edgesBySrc edgesByDst : Std.HashMap Nat (List (Nat × Nat × Nat × List Nat)))
    (varBlksArr : Array (List Nat)) (crossList? : Option (List Nat) := none)
    (isRematDefArr : Array Bool := #[]) :
    ColorStArr I.Cond × Array Nat :=
  let (abiG, abiV) :=
    addAbiArgs (fnParams.map some) fnAbi (4 * baseMult) acc.abiGpr acc.abiVec
  let sumWArr (ws : List (Nat × List Nat)) : Array Nat :=
    ws.foldl (fun arr (w, vs) =>
      vs.foldl (fun a x => if h : x < a.size then a.set x (a[x] + w) else a) arr)
      (Array.replicate nv 0)
  let crossArr := match crossList? with
    | some cl => cl.foldl (fun a x => setArr a x true) (Array.replicate nv false)
    | none => (List.range nv).foldl (fun a x => a.push (c.cross.getD x false)) (Array.mkEmpty nv)
  let isBPArr := if !acc.isBPArr.isEmpty then acc.isBPArr
    else (List.range nv).foldl (fun a x => a.push (acc.isBP.getD x false)) (Array.mkEmpty nv)
  let wArr0 := sumWArr acc.weights
  let wArr :=
    if Nat.blt c.nGpr 12 then wArr0
    else Id.run do
      let mut a := wArr0
      for x in [0:nv] do
        if isBPArr.getD x false && !acc.opUseArr.getD x false then
          a := a.set! x (min (a[x]!) (4 * baseMult))
        else
          let nu := (useIpsArr.getD x []).length
          if 3 < nu then a := a.set! x (a[x]! + (nu - 3) * (4 * baseMult))
      a
  let cwArr := sumWArr acc.callW
  let abiGArr := abiG.foldl (fun a (u, r, w) => pushArr a u (r, w)) (Array.replicate nv [])
  let abiVArr := abiV.foldl (fun a (u, r, w) => pushArr a u (r, w)) (Array.replicate nv [])
  let affArr0 := acc.affEdges.foldl (fun a (u, v, w) =>
    if Nat.beq u v then a else pushArr (pushArr a u (v, w)) v (u, w)) (Array.replicate nv [])
  let hasAffOrAbi0 : Array Bool := Id.run do
    let mut a := Array.mkEmpty nv
    for x in [0:nv] do a := a.push (!((abiGArr[x]!).isEmpty && (affArr0[x]!).isEmpty))
    a
  let di0 := fnParams.foldl (fun d p => (p, fnParams) :: d) acc.defInterf
  let order := sortByWeight nv ((dedupKeysFast nv di0).map fun x => (wArr.getD x 0, x))
  let (interfDedup, interfMult) := buildInterfCSR nv di0 hasAffOrAbi0
  let affNonInterfArr := pruneInterfAff nv interfDedup affArr0
  let affArr := if Nat.blt c.nGpr 12 then affArr0 else affNonInterfArr
  let hasAffOrAbi : Array Bool := if Nat.blt c.nGpr 12 then hasAffOrAbi0 else Id.run do
    let mut a := Array.mkEmpty nv
    for x in [0:nv] do a := a.push (!((abiGArr[x]!).isEmpty && (affArr[x]!).isEmpty))
    a
  let nGprPts := acc.gprPts.length
  let (gPb0, gVpArr, gCpArr, _) := acc.gprPts.foldl
    (fun (pb, vp, cp, pid) (b, vs, cvs) =>
      (pb.push b, vs.foldl (fun a x => pushArr a x pid) vp,
        cvs.foldl (fun a u => pushArr a u pid) cp, pid + 1))
    (Array.mkEmpty nGprPts, Array.replicate nv [], Array.replicate nv [], 0)
  let nVecPts := acc.vecPts.length
  let (vPb0, vVpArr, _) := acc.vecPts.foldl
    (fun (pb, vp, pid) (b, vs) =>
      (pb.push b, vs.foldl (fun a x => pushArr a x pid) vp, pid + 1))
    (Array.mkEmpty nVecPts, Array.replicate nv [], 0)
  let useJumps := !acc.antiJumps.isEmpty && acc.antiEdges.isEmpty
  let (varAnti, nj) := if useJumps then buildAntiJumpArr nv acc.antiJumps else (#[], 0)
  let vecAntiEdges := if !useJumps then acc.antiEdges else
    acc.antiJumps.foldl (fun es (w, as, ps) =>
      if ps.any (fun v => (banksArr.getD v .gpr).isVec) then addAntiZip as ps w es else es) []
  let antiArr := if vecAntiEdges.isEmpty then #[] else aggregateAntiCSR nv vecAntiEdges
  let zextArr := acc.zextEdges.foldl (fun a (u, v) =>
    if Nat.beq u v then a else pushArr (pushArr a u v) v u) (Array.replicate nv [])
  let defWArr := if !acc.defWArr.isEmpty then acc.defWArr
    else (List.range nv).foldl (fun a x => a.push (acc.defWT.getD x baseMult)) (Array.mkEmpty nv)
  let isFnParamArr := fnParams.foldl (fun a p => setArr a p true) (Array.replicate nv false)
  let armMap : Std.HashMap Nat ArmInfo := arms.foldl (fun m a => m.insert a.key a) {}
  let armExitArgs : Std.HashMap Nat (Std.HashSet Nat) := arms.foldl (fun m a =>
    if a.exits.length ≤ 4 then m
    else
      let s := a.exits.foldl (fun t (_, _, _, as) => as.foldl (fun t v => t.insert v) t)
        ({} : Std.HashSet Nat)
      m.insert a.key s) {}
  let armExitIps : Std.HashMap Nat (Std.HashSet Nat) := arms.foldl (fun m a =>
    if a.exits.length ≤ 4 then m
    else
      let s := a.exits.foldl (fun t (jip, _, _, _) => t.insert jip) ({} : Std.HashSet Nat)
      m.insert a.key s) {}
  let loopCallArr := foldTrie acc.loopCall 0 1 (Array.replicate nv false) fun a x b =>
    if b then setArr a x true else a
  let allowArmX := c.cfg.armX || (Nat.ble 12 c.nGpr && loopCallArr.any (· == true))
  let armsByVar : Array (List ArmInfo) :=
    if arms.isEmpty then Array.replicate nv []
    else arms.reverse.foldl (fun arr a =>
      a.liveIn.foldl (fun arr v =>
        if hv : v < arr.size then
          if Nat.ble (2 * baseMult) (wArr.getD v 0) &&
              (allowArmX || !crossArr.getD v false) then
            arr.set v (a :: arr[v])
          else arr
        else arr) arr) (Array.replicate nv [])
  let pre : ColorPre I := {
    nv, numG := c.allGpr.length, numV := c.allVec.length,
    banksArr, crossArr, isBPArr, cwArr, defWArr, interfDedup, interfMult,
    gVpArr, gCpArr, vVpArr, abiGArr, abiVArr, affArr, affNonInterfArr, antiArr, hasAffOrAbi,
    zextArr,
    fnParamSet := hashSetOfList fnParams,
    ptBlks := acc.gprPtBlks.toArray, ptIps := acc.gprPtIps.toArray,
    armMap, armsByVar, armExitArgs, armExitIps, varExtArr, useIpsArr, foldIpsSet,
    lTrieSets, blkUsesSets, bparamsSets, edgesBySrc, edgesByDst, varBlksArr,
    useJumps, varAnti, ipWArr := acc.ipWArr, jmpWArr := acc.jmpWArr, brWArr := acc.brWArr,
    isFnParamArr, isRematDefArr, loopCallArr, opUseArr := acc.opUseArr }
  let initHome := foldTrie flagHome 0 1 (Array.replicate nv .none) fun h x cc =>
    setArr h x (.flag cc)
  let hotIsXThresh := max (10 * baseMult) c.csCost
  let needCsThresh := max (2 * baseMult) c.csCost
  let orderWithRem : List (Nat × Nat × Nat × Nat × Nat) :=
    if c.isLeaf then
      order.map fun (wx, x) => (wx, x, 0, 0, 0)
    else
      let trackHot := !Nat.blt c.nGpr 12
      (order.foldr (fun (wx, x) (accR, cnt, mxW, needCs) =>
        let isXGpr :=
          crossArr.getD x false && !(banksArr.getD x .gpr).isVec &&
            (match initHome.getD x .none with | .flag _ => false | _ => true)
        let isHotX := trackHot && isXGpr && Nat.ble hotIsXThresh wx
        let isNeedCs :=
          if !isXGpr then false
          else
            let sc := wx + if isFnParamArr.getD x false then baseMult else 0
            let cwX := cwArr.getD x 0
            let dwX := defWArr.getD x baseMult
            let isLpX := loopCallArr.getD x false
            let hasOp := acc.opUseArr.getD x false
            let isLpInv := trackHot && isLpX && (varBlksArr.getD x []).any fun b =>
              c.loops.getD b false && (lTrieSets.getD b {}).contains x
            let canEg := !isBPArr.getD x false &&
              (Nat.ble (dwX + 1) cwX ||
                (trackHot && isLpX &&
                  (Nat.ble dwX baseMult || (isLpInv && Nat.ble (8 * dwX) wx))))
            let spC := if canEg then dwX + cwX else 2 * cwX
            let keepForCs :=
              if !trackHot then Nat.ble baseMult spC
              else (!canEg && isLpX && hasOp) || !Nat.blt cwX (8 * baseMult) ||
                Nat.ble (160 * baseMult) sc
            Nat.ble needCsThresh sc && keepForCs
        ((wx, x, cnt, mxW, needCs) :: accR,
          if isHotX then cnt + 1 else cnt,
          if isHotX then max mxW wx else mxW,
          if isNeedCs then needCs + 1 else needCs)) ([], 0, 0, 0)).1
  let (cs0, _) := orderWithRem.foldl (fun (st, uMask) (wx, x, remCnt, remMaxW, remNeedCs) =>
    let ⟨hArr, usedCs, nslots, gPbArr, vPbArr, bkArr, hintArr, forceEv, armEvArr, aS, pS⟩ := st
    match hArr.getD x .none with
    | .flag _ =>
      (⟨hArr, usedCs, nslots, gPbArr, vPbArr, bkArr, hintArr, forceEv, armEvArr, aS, pS⟩, uMask)
    | _ =>
      let st' := colorOneFast c pre
        ⟨hArr, usedCs, nslots, gPbArr, vPbArr, bkArr, hintArr, forceEv, armEvArr, aS, pS⟩
        wx x remCnt remMaxW remNeedCs uMask
      let uMask' := match st'.hArr.getD x .none with
        | .gpr r => if r < 64 then uMask ||| regBit r else uMask
        | _ => uMask
      (st', uMask'))
    (({ hArr := initHome, gPbArr := gPb0, vPbArr := vPb0,
        bkArr := Array.replicate nv none, hintArr := Array.replicate nv none,
        armEvArr := Array.replicate nv [],
        aSum := Array.replicate (nj * c.allGpr.length) 0,
        pSum := Array.replicate (nj * c.allGpr.length) 0 } : ColorStArr I.Cond), (0 : UInt64))
  let hArrRef :=
    if c.cfg.backEdgeCoal then
      refineColorsArr c pre order cs0.bkArr cs0.armEvArr cs0.forceEv cs0.usedCs cs0.hArr
        cs0.aSum cs0.pSum cs0.gPbArr
    else cs0.hArr
  let (hArrFinal, nslotsFinal) :=
    if c.cfg.backEdgeCoal && c.cfg.sink then
      coalescePassThroughSlotBPs nv isBPArr acc.opUseArr interfDedup zextArr cs0.armEvArr
        affArr abiGArr cs0.bkArr cs0.forceEv hArrRef cs0.nslots
    else (hArrRef, cs0.nslots)
  ({ cs0 with hArr := hArrFinal, nslots := nslotsFinal }, wArr)

end Spill
end LeanQbe.T
end

/-! ## Parallel Moves, Slot-Direct Block Params, and Hint Emission

Nothing reduces the untrusted emission code in the kernel, so from here on declarations are
`public` but not `@[expose]`: their bodies stay out of the public `.olean`. -/

public section

namespace LeanQbe.T
namespace Spill

open Live Rega SpillFlags

/-- Number of distinct GPRs statically homed at entry to block `l` (`liveL` plus `ps`). -/
private def blockUsedGpr {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (l : Nat) (ps : List (Nat × Ty)) : Nat :=
  let evL := c.forceEv.getD l []
  let lv := (c.lTrie.getD l []).filter (!natMem · evL)
  (dedup (gprHomes home (lv ++ ps.map Prod.fst))).length

/-- Number of block parameters `ps` needing a fresh GPR in `pickPlocs`, given `useSlot p` (whether
`.slot _ .w64` keeps its slot directly). -/
def countPlocGprs {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (useSlot : Nat → Bool) (ps : List (Nat × Ty)) : Nat :=
  ps.foldl (fun n (p, _) =>
    match home.getD p .none with
    | .flag _ | .gpr _ | .vec _ => n
    | .slot _ .w64 => if useSlot p then n else n + 1
    | _ => if (c.banks.getD p .gpr).isVec then n else n + 1) 0

/-- Enforce `usedG + needPloc <= nGpr + csIds.length` at every block entry by forcing
lowest-weight `bk` live-ins into `forceEv` or demoting lowest-weight non-param GPR live-ins
to fresh slots when spilled parameters cannot use slot-direct `ploc`. -/
@[expose]
def fitBlockGprs {I : Isa} (c : Ctx I) (wTrie : Trie Nat) (bk : Trie (Nat × SlotWidth × Bool))
    (usedCs : List Nat) (nslots0 : Nat) (home0 : Trie (Home I.Cond)) (fe0 : Trie (List Nat))
    (t : Tree) (tBlocks : List (Nat × List (Nat × Ty) × Tree) := t.blocks) :
    Trie (Home I.Cond) × Trie (List Nat) × Nat :=
  let cap := c.nGpr + c.csIds.length
  let bad := scanSlotPlocBad c home0 bk usedCs .empty t
  let pickMin (xs : List Nat) : Option Nat := xs.foldl (fun b x => match b with
    | some y => if Nat.blt (wTrie.getD x 0) (wTrie.getD y 0) then some x else b
    | none => some x) none
  let rec fix (h : Trie (Home I.Cond)) (fe : Trie (List Nat)) (ns : Nat) :
      List (Nat × List (Nat × Ty) × Tree) → Trie (Home I.Cond) × Trie (List Nat) × Nat
    | [] => (h, fe, ns)
    | (l, ps, _) :: rest =>
      let lv := c.lTrie.getD l []
      let pvars := ps.map Prod.fst
      let pvarSet := hashSetOfList pvars
      let needPloc := countPlocGprs c h (fun p => !bad.getD p false) ps
      let rec dropVars (h : Trie (Home I.Cond)) (fe : Trie (List Nat)) (ns : Nat) :
          Nat → Trie (Home I.Cond) × Trie (List Nat) × Nat
        | 0 => (h, fe, ns)
        | fuel + 1 =>
          let evL := fe.getD l []
          let lvAct :=
            if evL.isEmpty then lv
            else
              let evS := hashSetOfList evL
              lv.filter (!evS.contains ·)
          let gprCnts : Std.HashMap Nat Nat :=
            (gprHomes h lvAct ++ gprHomes h pvars).foldl
              (fun m r => m.insert r (m.getD r 0 + 1)) {}
          if Nat.ble (gprCnts.size + needPloc) cap then (h, fe, ns)
          else
            let cands := lvAct.filter fun x =>
              !pvarSet.contains x && match h.getD x .none with
                | .gpr rx => Nat.beq (gprCnts.getD rx 0) 1
                | _ => false
            match pickMin (cands.filter fun x => (bk.find? x).isSome) with
            | some x => dropVars h (triePush fe l x) ns fuel
            | none =>
              match pickMin (cands.filter fun x => (bk.find? x).isNone) with
              | some x => dropVars (h.insert x (.slot ns .w64)) fe (ns + 1) fuel
              | none =>
                let hasP (r : Nat) := pvars.any fun p =>
                  match h.getD p .none with | .gpr rp => Nat.beq rp r | _ => false
                let sharedCands := lvAct.filter fun x => !pvarSet.contains x &&
                  match h.getD x .none with | .gpr rx => !hasP rx | _ => false
                match pickMin sharedCands with
                | none => (h, fe, ns)
                | some x0 =>
                  let rx := match h.getD x0 .none with | .gpr r => r | _ => 0
                  let grp := lvAct.filter fun y => !pvarSet.contains y &&
                    match h.getD y .none with | .gpr ry => Nat.beq ry rx | _ => false
                  let (h1, fe1, ns1) := grp.foldl (fun (hh, ff, nn) y =>
                    if (bk.find? y).isSome then (hh, triePush ff l y, nn)
                    else (hh.insert y (.slot nn .w64), ff, nn + 1)) (h, fe, ns)
                  dropVars h1 fe1 ns1 fuel
      let (h', fe', ns') := dropVars h fe ns (lv.length + 1)
      let evL := fe'.getD l []
      let lvAct := if evL.isEmpty then lv else
        let evS := hashSetOfList evL; lv.filter (!evS.contains ·)
      let gUsed := (dedup (gprHomes h' (lvAct ++ pvars))).length
      let need2 := countPlocGprs c h' (fun p => !bad.getD p false) ps
      let (h'', ns'', _) := ps.foldl (fun (hh, nn, rem) (p, _) =>
        if Nat.ble rem cap then (hh, nn, rem)
        else match hh.getD p .none with
          | .slot _ .w64 => if bad.getD p false then
              (hh.insert p (.slot nn .w64), nn + 1, rem - 1) else (hh, nn, rem)
          | .none => if !(c.banks.getD p .gpr).isVec then
              (hh.insert p (.slot nn .w64), nn + 1, rem - 1) else (hh, nn, rem)
          | _ => (hh, nn, rem)) (h', ns', gUsed + need2)
      fix h'' fe' ns'' rest
  fix home0 fe0 nslots0 tBlocks

/-- Determine which slot-homed GPR block parameters can safely use `.slot s .w64` directly as their
`Entry.ploc` (avoiding jump-edge reload + block-entry store round-trips): safe when no other
incoming jump arg or block live-in variable occupies slot `s`, and every jump needing a temporary
register to materialize an immediate or copy from another slot has a free non-scratch GPR. With
`cfg.joinGuard`, a parameter without a zero-move (same-slot) incoming edge that is read early
in its block on at least half of the block's weight keeps a register `Entry.ploc` instead (bounded
by the block's total GPR budget `nGpr + csIds.length`): the slot-direct form would store on every
edge and reload at once (a join round-trip). -/
def slotPlocMap {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (usedCs : List Nat) (defWT : Trie Nat) (t : Tree)
    (tBlocks : List (Nat × List (Nat × Ty) × Tree) := t.blocks) :
    Trie Bool :=
  let bad := scanSlotPlocBad c home bk usedCs .empty t
  let ident := if c.cfg.joinGuard then scanSlotIdent c.bparams home .empty t else .empty
  let cap := c.nGpr + c.csIds.length
  let rec markOk (ok : Trie Bool) : List (Nat × List (Nat × Ty) × Tree) → Trie Bool
    | [] => ok
    | (l, ps, b) :: rest =>
      let usedG := blockUsedGpr c home l ps
      let fixedNeed := countPlocGprs c home (fun p => !bad.getD p false) ps
      let (ok', _) := ps.foldl (fun (o, rem) (p, _) =>
        match home.getD p .none with
        | .slot _ .w64 =>
          if bad.getD p false then (o, rem)
          else
            let wB := defWT.getD p baseMult
            let hot := c.cfg.joinGuard && !ident.getD p false &&
              Nat.ble wB (2 * firstUseW c p wB b)
            if hot && Nat.ble 1 rem then (o, rem - 1)
            else (o.insert p true, rem)
        | _ => (o, rem)) (ok, cap - (usedG + fixedNeed))
      markOk ok' rest
  markOk .empty tBlocks

/-- Register entries for spilled live-ins (`cfg.regEntry`): from the `(label, var, reg,
deferred, weight)` records of an optimistic emission pass, let block `l` take slot-homed `x` in
register `r` when the predecessors mostly hold it there. `(x, r, false)` enters in the register
only (its slot store stays deferred into the block); `(x, r, true)` enters in slot and register
(no reload at the first read). Each choice must beat the slot-only entry on estimated cost. -/
@[expose] def pickRegIn {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond)) (usedCs : List Nat)
    (slotOk : Trie Bool) (cin : List (Nat × Nat × Nat × Bool × Nat))
    (blocks : List (Nat × List (Nat × Ty) × Tree)) : Trie (List (Nat × Nat × Bool)) :=
  let gprBudget := c.nGpr + usedCs.length
  let cinByLbl : Std.HashMap Nat (List (Nat × Nat × Bool × Nat)) :=
    cin.reverse.foldl (fun m (l, x, r, d, w) => m.insert l ((x, r, d, w) :: m.getD l [])) {}
  let rin0 := blocks.foldl (fun acc (l, ps, body) =>
    let es := cinByLbl.getD l []
    if es.isEmpty then acc
    else
      let wj := c.inW.getD l 0
      let busy0 := dedup (gprHomes home (c.lTrie.getD l [] ++ ps.map Prod.fst))
      let needPloc := countPlocGprs c home (fun p => slotOk.getD p false) ps
      let byVar : Std.HashMap Nat (List (Nat × Bool × Nat)) :=
        es.reverse.foldl (fun m (x, r, d, w) => m.insert x ((r, d, w) :: m.getD x [])) {}
      let (sel, _) := (dedup (es.map Prod.fst)).foldl (fun (sel, busy) x =>
        if !Nat.blt (busy.length + needPloc) gprBudget then (sel, busy)
        else
          let ex := byVar.getD x []
          let (rWeights, wd) := ex.foldl (fun (rw, dSum) (r, d, w) =>
            (rw.insert r (rw.getD r 0 + w), if d then dSum + w else dSum))
            (({} : Std.HashMap Nat Nat), 0)
          let regs := (dedup (ex.map Prod.fst)).filter fun r =>
            !natMem r busy && (Nat.ble (r + 1) c.nGpr || natMem r usedCs)
          let best := regs.foldl (fun (b : Option (Nat × Nat)) r =>
            let wr := rWeights.getD r 0
            match b with
            | some (_, bw) => if Nat.blt bw wr then some (r, wr) else b
            | none => some (r, wr)) none
          match best with
          | none => (sel, busy)
          | some (r, wc) =>
            let miss := wj - wc
            let costS := wd + firstUseW c x wj body
            let costR := sinkCost c x wj false body + miss
            let costSR := wd + miss
            let sharedSlot := match home.getD x .none with
              | .slot sx _ =>
                (c.lTrie.getD l []).any fun y =>
                  !Nat.beq y x && match home.getD y .none with
                    | .slot sy _ => Nat.beq sx sy | _ => false
              | _ => false
            if !sharedSlot && Nat.ble 1 wd && Nat.blt costR costS && Nat.ble costR costSR then
              ((x, r, false) :: sel, r :: busy)
            else if Nat.blt costSR costS then ((x, r, true) :: sel, r :: busy)
            else (sel, busy)) ([], busy0)
      if sel.isEmpty then acc else acc.insert l sel) .empty
  let needMap : Std.HashMap Nat Nat := blocks.foldl (fun m (l, ps, _) =>
    m.insert l (countPlocGprs c home (fun p => slotOk.getD p false) ps)) {}
  addLoopRegIn c home usedCs (fun b => needMap.getD b 0) blocks rin0

private abbrev ColorRes (I : Isa) :=
  Tree × List (Nat × List (Nat × Ty) × Tree) × Ctx I × GatherAcc × FlagHints I.Cond ×
    ColorStArr I.Cond × Nat × Array (List Nat) × Array (Std.HashSet Nat) ×
    Std.HashMap Nat (List Nat) × Trie (List Nat)

private abbrev EmitRes (I : Isa) :=
  FastEmitOut I × Ctx I × GatherAcc × FlagHints I.Cond × Tree × List (Nat × List (Nat × Ty) × Tree)

/-- Compute untrusted `Hints` for `Rega.lowerFn` via per-bank priority graph coloring.  -/
def hints (I : Isa) (f : Fn)
    (condCands : List I.Cond :=
      I.gpr.zeroFlags ++ I.gpr.zeroFlags.map I.gpr.negCond ++ I.gpr.cmpFlags)
    (cfg : Cfg := {}) : I.Hints :=
  let nGpr := I.frame.allocatable.length
  let nCs := I.frame.calleeSaved.length
  let allGpr := I.frame.allocatable ++ I.frame.calleeSaved ++ I.frame.scratch ++
    I.frame.argRegs ++ I.frame.retRegs
  let nVec := I.vec.vecAllocatable.length
  let allVec := I.vec.vecAllocatable ++ I.vec.vecScratch ++ I.vec.vecArgRegs ++ I.vec.vecRetRegs
  let (t0, fnPs, nv, nl, nip, tys) := Tree.ofFn f
  let initZ32 : Trie Bool := fnPs.foldl (fun z (p, ty) =>
    if isGprTy I ty then z.insert p true else z) .empty
  let (t1a, elideIps0, addrDeps0) := elideAddrTreeDeps I t0 initZ32
  let (t1b, elideIps1, addrDeps1) := elideCmpTreeDeps I t1a elideIps0 addrDeps0 (zextAddrVars I t0)
  let (t1c, elideIps2, addrDeps2) := elideLoadTruncDeps I t0 t1b elideIps1 addrDeps1
  let (t1r, elideIpsR, rmwDeps) := elideRmwTreeDeps I t1c elideIps2 addrDeps2
  let (t1_0, elideIps_0, addrDeps_0, aluCands) := elideAluMemTreeDeps I t1r elideIpsR addrDeps2
  let fnAbi := match I.assignArgs f.as with
    | some locs => abiIdList allGpr allVec locs | none => []
  -- Control-flow and bank invariants preserved across `rewriteCmpElide` remat reruns:
  let bsBase := t1_0.blocks
  let bparamsTrie := bsBase.foldl (fun a (l, ps, _) => a.insert l (ps.map Prod.fst)) .empty
  let immJumpParams := collectImmJumpParams bparamsTrie t1_0
  let bparamsArr : Array (List Nat) :=
    bsBase.foldl (fun a (l, ps, _) => setArr a l (ps.map Prod.fst)) (Array.replicate nl [])
  let bparamsSets : Std.HashMap Nat (Std.HashSet Nat) :=
    bsBase.foldl (fun m (l, ps, _) => m.insert l (hashSetOfList (ps.map Prod.fst))) {}
  let (loops, loopReach) := loopBlocksScoped (blocksWithMin t1_0)
  let loopHdrs := bsBase.filterMap fun (l, _, _) => if loops.getD l false then some l else none
  let blkLoops := loopHdrs.foldl (fun m lh =>
    (union [lh] (loopReach.getD lh [])).foldl (fun m b =>
      if natMem lh (m.getD b []) then m else triePush m b lh) m)
    (.empty : Trie (List Nat))
  let latchIps := bsBase.foldl (fun m (l, _, body) =>
    let hdrs := blkLoops.getD l []
    if hdrs.isEmpty then m else collectJmpLatch (hashSetOfList hdrs) body m) .empty
  let gReg := (allGpr.foldl (fun (t, i) r => (t.insert i r, i + 1)) (.empty, 0)).1
  let vReg := (allVec.foldl (fun (t, i) v => (t.insert i v, i + 1)) (.empty, 0)).1
  let gRegArr := allGpr.toArray
  let vRegArr := (allVec.map some).toArray
  let gAlloc := List.range nGpr
  -- On x86-64 (nGpr = 7, nCs = 6, calleeSaved = [rbx, rbp, r12, r13, r14, r15]), allocate
  -- rbx(0), r12(2), r14(4), r15(5) before rbp(1) and r13(3) to avoid +1B disp8=0 encoding.
  let csOrder :=
    if nGpr == 7 && nCs == 6 then [0, 2, 4, 5, 1, 3]
    else List.range nCs
  let csIds := csOrder.map (· + nGpr)
  let vAlloc := List.range nVec
  let gScr := if I.frame.scratch.isEmpty then none else some (nGpr + nCs)
  let vScr := if I.vec.vecScratch.isEmpty then none else some nVec
  let banksArr : Array Bank := (List.range nv).foldl
    (fun a x => a.push (bankOf I (tys.getD x i64))) (Array.mkEmpty nv)
  let banks := (List.range nv).foldl (fun b x => b.insert x (banksArr.getD x .gpr)) .empty
  let rootId := bsBase.foldl (fun m (l, _, _) => max m (l + 1)) 0
  let fnParamIds := fnPs.map Prod.fst
  let csCost := 2 * baseMult
  let rmwDepsArr0 := trieToOptArr nip rmwDeps
  let latchIpsArr0 := trieToArrD nip false latchIps
  let rematDefArr0 : Array Bool :=
    let sc0 := scanRematTree I elideIps_0 addrDeps_0 rmwDeps .empty {} t0
    sc0.cands.foldl (fun a cd =>
      if sc0.bad.getD cd.x false || Nat.beq cd.x cd.base then a else setArr a cd.x true)
      (Array.replicate nv false)
  let colorPass (t1p : Tree) (adp : Trie (List Nat)) (useRemat : Bool) (rematRoot : Trie Nat)
      (rematOpIps : Trie Bool) (dropFlags : List Nat)
      (cachedFh? : Option (FlagHints I.Cond) := none) (assumeZImm : Bool := false)
      (badImm : Std.HashSet Nat := {}) (elideZ : Trie Bool := elideIps_0)
      (badDistinct : Std.HashSet Nat := {}) : ColorRes I :=
    let bs0 := t1p.blocks
    let lTrie := if !useRemat then liveLabels bs0 adp rmwDeps
      else liveLabelsRemat bs0 adp rmwDeps rematRoot
    let (_, t) := if !useRemat then fillLive lTrie adp rmwDeps t1p
      else fillLiveRemat lTrie adp rmwDeps rematRoot t1p
    let tBlocks := t.blocks
    let crossList := acrossCalls t
    let crossTrie := crossList.foldl (fun a x => a.insert x true) .empty
    let isLeaf := crossList.isEmpty
    let fh0 := match cachedFh? with
      | some fhCached => fhCached
      | none =>
        match I.frame.allocatable.head? with
        | some r0 =>
          let r1 := I.frame.allocatable[1]?.getD r0
          let v0 := I.vec.vecAllocatable.head?
          let v1 := I.vec.vecAllocatable[1]? <|> v0
          gatherFlags I r0 r1 v0 v1 condCands nv fnParamIds crossTrie bparamsTrie tys lTrie t
            badDistinct
        | none => {}
    let fh := { fh0 with flagHome := dropFlags.foldl (fun m x => m.erase x) fh0.flagHome }
    let flagArr := foldTrie fh.flagHome 0 1 (Array.replicate nv false) fun a x _ => setArr a x true
    let c : Ctx I := {
      allGpr, allVec, gReg, vReg, nGpr, nVec, gAlloc, csIds, vAlloc, gScr, vScr,
      cross := crossTrie, loops, loopReach, blkLoops, banks, flagHome := fh.flagHome,
      bparams := bparamsTrie, lTrie, addrDeps := adp, rmwDeps, isLeaf, cfg, csCost,
      r0? := I.frame.allocatable.head?, latchIps, distinctOps := fh.distinctOps }
    let regionReused := (buildRegionReused c t .empty).2
    let directVars (tr : Tree) : List Nat := collectDirectVars adp rmwDeps rematRoot tr []
    let (lazyTruncVars, lazyTruncIps) := storeOnlyTruncScan adp rmwDeps nv t
    let blkZ32 := buildBlkZ32 I c.r0? tys fnPs elideZ lTrie t tBlocks lazyTruncIps
      assumeZImm badImm
    let acc0 : GatherAcc := {
      ipWArr := Array.replicate nip 0, defWArr := Array.replicate nv baseMult,
      jmpWArr := Array.replicate nip 0, inWArr := Array.replicate nl 0,
      isBPArr := Array.replicate nv false, invertJnzArr := Array.replicate nip false,
      ordCmpArr := Array.replicate nv false, opUseArr := Array.replicate nv false,
      brWArr := Array.replicate nip none, zextElideArr := Array.replicate nip none }
    let acc := gather c [] [] baseMult initZ32 t acc0 rematRoot rematOpIps banksArr flagArr blkZ32
      lazyTruncVars
    let jmpEdges := collectJmpEdges acc.brWArr rematRoot
    let rootUses := directVars t
    let (blkUses, blkUsesSets) := tBlocks.foldl (fun (m, ms) (l, _, body) =>
      let us := directVars body
      (m.insert l us, ms.insert l (hashSetOfList us)))
      (Trie.empty.insert rootId rootUses,
        ({} : Std.HashMap Nat (Std.HashSet Nat)).insert rootId (hashSetOfList rootUses))
    let lTrieArr := trieToArrD nl [] lTrie
    let lTrieSetArr : Array (Std.HashSet Nat) := Id.run do
      let mut a := Array.replicate nl ({} : Std.HashSet Nat)
      for (l, _, _) in tBlocks do
        let s := hashSetOfList (lTrieArr.getD l [])
        if h : l < a.size then a := a.set l s
      a
    let lTrieSets : Std.HashMap Nat (Std.HashSet Nat) := tBlocks.foldl (fun m (l, _, _) =>
      m.insert l (lTrieSetArr.getD l {})) {}
    let rootVarsSet := rootUses.foldl (fun s x => s.insert x) (hashSetOfList t.lv)
    let varBlksArr0 := rootVarsSet.fold (fun a v => pushArr a v rootId) (Array.replicate nv [])
    let varBlksArr := tBlocks.foldl (fun a (l, ps, _) =>
      let s0 := lTrieSetArr.getD l {}
      let s1 := ps.foldl (fun s (p, _) => s.insert p) s0
      let s2 := (blkUses.getD l []).foldl (fun s v => s.insert v) s1
      s2.fold (fun a v => pushArr a v l) a) varBlksArr0
    let blkEdges := jmpEdges rootId baseMult t ++
      tBlocks.flatMap fun (l, _, body) => jmpEdges l (acc.inWArr.getD l 0) body
    let c := { c with regionReused, blkUses, blkEdges, blkZ32 }
    let (edgesBySrc, edgesByDst) := blkEdges.foldl (fun (bs, bd) e@(src, dst, _, _) =>
      (bs.insert src (e :: bs.getD src []), bd.insert dst (e :: bd.getD dst [])))
      (({} : Std.HashMap Nat (List (Nat × Nat × Nat × List Nat))),
       ({} : Std.HashMap Nat (List (Nat × Nat × Nat × List Nat))))
    let (arms, armT, varExtArr, useIpsArr, foldIpsSet) :=
      if !cfg.armEvict then ([], .empty, Array.replicate nv none, Array.replicate nv [], {})
      else
        let arms := collectArms c t [] acc.brWArr acc.jmpWArr acc.inWArr lTrieArr
        let ext0 := fnPs.foldl (fun e (p, _) => extendExtArr e p (firstIp t))
          (Array.replicate nv none)
        let (vext, uips) := varScanArr c t (ext0, Array.replicate nv [])
        (arms, arms.foldl (fun m a => m.insert a.key a) .empty, vext, uips, foldIpsSetT I t {})
    let c := { c with armT }
    let (cs, wArr) := colorVarsArr c nv banksArr fh.flagHome acc fnParamIds fnAbi
      arms varExtArr useIpsArr foldIpsSet lTrieSets blkUsesSets bparamsSets
      edgesBySrc edgesByDst varBlksArr (some crossList) rematDefArr0
    let (armEvAtMap, fe0) := Id.run do
      let mut aem : Std.HashMap Nat (List Nat) := {}
      let mut fe := cs.forceEv
      for x in [0:nv] do
        let ks := cs.armEvArr[x]!
        if !ks.isEmpty then
          for k in ks do
            aem := aem.insert k (x :: aem.getD k [])
            if let some a := armT.find? k then
              for b in a.blocks do
                if (lTrieSets.getD b {}).contains x then fe := triePush fe b x
      (aem, fe)
    let (hArr1, fe, nslots1) :=
      fitBlockGprsArr c nv banksArr wArr lTrieArr bparamsArr cs.bkArr cs.usedCs cs.nslots
        cs.hArr fe0 t tBlocks
    let c := { c with forceEv := fe, evIn := fe }
    (t, tBlocks, c, acc, fh, { cs with hArr := hArr1 }, nslots1, lTrieArr, lTrieSetArr,
      armEvAtMap, adp)
  let emitWithRefine (res : ColorRes I) : EmitRes I :=
    let (t, tBlocks, c, acc, fh, cs, nslots1, lTrieArr, lTrieSetArr, armEvAtMap, adp) := res
    let out := emitWithRefineArr c nv nl nip banksArr lTrieArr bparamsArr lTrieSetArr
      fnParamIds fnAbi t tBlocks cs.hArr cs.bkArr cs.hintArr cs.usedCs nslots1
      acc.defWArr acc.ipWArr acc.jmpWArr acc.inWArr acc.brWArr acc.zextElideArr
      (trieToOptArr nip adp) rmwDepsArr0 (trieToArrD nip [] c.regionReused)
      (trieToArrD nip false fh.clearAt) latchIpsArr0 gRegArr vRegArr armEvAtMap
      (trieToArrD nl [] c.evIn) (trieToOptArr nip fh.variant) adp
    (out, c, acc, fh, t, tBlocks)
  let rec solveZ32 (fuel : Nat) (assumeImm : Bool) (badImm badD : Std.HashSet Nat)
      (t1C : Tree) (elideC : Trie Bool) (depsC : Trie (List Nat)) :=
    let res0 := colorPass t1C depsC false .empty .empty [] none assumeImm badImm elideC badD
    let em0 := emitWithRefine res0
    let sp := spilledOptZ32ImmParams immJumpParams res0.2.2.1.blkZ32 res0.2.1 em0.1.entArr
    if sp.isEmpty then (assumeImm, badImm, res0, em0)
    else match fuel with
      | 0 =>
        let resF := colorPass t1C depsC false .empty .empty [] none false {} elideC badD
        (false, {}, resF, emitWithRefine resF)
      | fuel' + 1 =>
        solveZ32 fuel' true (sp.foldl (fun s p => s.insert p) badImm) badD t1C elideC depsC
  let rec pruneBadAlu (fuel : Nat) (kept : List (Nat × Nat × Nat × Option Nat × List Nat))
      (t1C : Tree) (elideC : Trie Bool) (depsC : Trie (List Nat))
      (assumeC : Bool) (badC badD : Std.HashSet Nat) (resC : ColorRes I) (emC : EmitRes I) :
      List (Nat × Nat × Nat × Option Nat × List Nat) ×
        Tree × Trie Bool × Trie (List Nat) × Bool × Std.HashSet Nat × ColorRes I × EmitRes I :=
    let (_, _, _, _, fhC, csC, _, _, _, _, _) := resC
    let (outC, cC, _, _, _, _) := emC
    let bad := checkAluBadIpsArr I kept csC.hArr cC outC
    let badDis :=
      distinctBadIps I cC.gReg csC.hArr outC .empty fhC.distinctOps fnParamIds bparamsTrie
    if bad.isEmpty && badDis.isEmpty then (kept, t1C, elideC, depsC, assumeC, badC, resC, emC)
    else
      let badD' := badDis.foldl (fun s ip => s.insert ip) badD
      match fuel with
      | 0 =>
        let badAll := foldTrie fhC.distinctOps 0 1 badD' fun s ip _ => s.insert ip
        let t1K := rewriteCmpElide elideIpsR t1r
        let (aK, bK, resK, emK) := solveZ32 3 assumeC badC badAll t1K elideIpsR addrDeps2
        ([], t1K, elideIpsR, addrDeps2, aK, bK, resK, emK)
      | fuel' + 1 =>
        let (kept', elideK, depsK, t1K) := if bad.isEmpty then (kept, elideC, depsC, t1C) else
          let kept' := kept.filter fun (ipL, _, _, _, _) => !natMem ipL bad
          let (elideK, depsK) := kept'.foldl (fun (eip, adeps) (ipL, ipA, _, ov?, ldeps) =>
            (eip.insert ipL true, adeps.insert ipA (dedup (ldeps ++ ov?.toList))))
            (elideIpsR, addrDeps2)
          (kept', elideK, depsK, rewriteCmpElide elideK t1r)
        let (aK, bK, resK, emK) := solveZ32 3 assumeC badC badD' t1K elideK depsK
        pruneBadAlu fuel' kept' t1K elideK depsK aK bK badD' resK emK
  let (assume0, bad0, baseRes0, emBase0) := solveZ32 3 true {} {} t1_0 elideIps_0 addrDeps_0
  let (keptAlu, t1, elideIps, addrDeps, assumeBase, badImmBase, baseRes,
      (outBase, cBase, accBase, fhBase, tBase, tBlocksBase)) :=
    pruneBadAlu (aluCands.length + 8) aluCands t1_0 elideIps_0 addrDeps_0 assume0 bad0 {}
      baseRes0 emBase0
  let aluBadIps (csA : ColorStArr I.Cond) := checkAluBadIpsArr I keptAlu csA.hArr
  let (_, _, _, _, fhBase0, cs1, _, _, _, _, _) := baseRes
  let scan := scanRematTree I elideIps addrDeps rmwDeps .empty {} t0
  let sel0 := selectRematCandsArr scan cs1.hArr cs1.bkArr
  let (elideIps, outF, c, acc, fh, tFinal, tBlocksFinal) :=
    if sel0.isEmpty then
      (elideIps, outBase, cBase, accBase, fhBase, tBase, tBlocksBase)
    else
      let (wBase, cntBase) :=
        emitSlotMetricsArr accBase.ipWArr outBase.preArr accBase.brWArr accBase.jmpWArr
      let evalInPlace (sel : List RematDef) :
          Option (Trie Bool × FastEmitOut I × Ctx I × GatherAcc × FlagHints I.Cond ×
            Tree × List (Nat × List (Nat × Ty) × Tree) × Nat × Nat × Nat) :=
        -- Monotonic in-place remat: elide candidates whose `base` is already in a GPR with no
        -- backup/eviction and either already live everywhere `x` is live (for caller-saved) or
        -- interference-free on its existing callee-saved register (for callee-saved).
        let kept := sel.filter
          (rematIsSimpleCand scan cs1.hArr cs1.bkArr cs1.armEvArr tBlocksBase cBase.forceEv)
        if kept.isEmpty then none
        else
          let gprCapBase := nGpr + cs1.usedCs.length
          let candSafeOn := rematCandSafeOn nGpr gprCapBase accBase.zextEdges cs1.hArr
            cs1.bkArr banksArr rmwDeps tBase
          let trySet (cur : List RematDef) :
              Option (Trie Bool × FastEmitOut I × Ctx I × GatherAcc × FlagHints I.Cond ×
                Tree × List (Nat × List (Nat × Ty) × Tree) × Nat × Nat × Nat) ×
                List RematDef :=
            if cur.isEmpty then (none, [])
            else
              let rRoot := cur.foldl (fun m cd => m.insert cd.x cd.base) (.empty : Trie Nat)
              let elide2 := cur.foldl (fun m cd => m.insert cd.ip true) elideIps
              let t1p := rewriteCmpElide elide2 t1
              let adp := rewriteRematAddrDeps rRoot addrDeps t1p
              let bs0 := t1p.blocks
              let lTrie2 := liveLabelsRemat bs0 adp rmwDeps rRoot
              let (_, t2) := fillLiveRemat lTrie2 adp rmwDeps rRoot t1p
              let t2Blocks := t2.blocks
              let hArr2 := cur.foldl (fun a cd => setArr a cd.x .none) cs1.hArr
              let crossList2 := acrossCalls t2
              let crossSet2 := hashSetOfList crossList2
              let safeSub := cur.filter (candSafeOn hArr2 crossSet2 adp t2)
              if !Nat.beq safeSub.length cur.length then (none, safeSub)
              else
                let crossTrie2 := crossList2.foldl (fun a x => a.insert x true) .empty
                let flagArr2 := foldTrie fhBase0.flagHome 0 1 (Array.replicate nv false)
                  fun a x _ => setArr a x true
                let c2 : Ctx I := {
                  cBase with cross := crossTrie2, lTrie := lTrie2, addrDeps := adp,
                             isLeaf := crossList2.isEmpty }
                let regionReused2 := (buildRegionReused c2 t2 .empty).2
                let (lazyTruncVars2, lazyTruncIps2) := storeOnlyTruncScan adp rmwDeps nv t2
                let blkZ32_2 := buildBlkZ32 I c2.r0? tys fnPs elide2 lTrie2 t2 t2Blocks
                  lazyTruncIps2 assumeBase badImmBase
                let acc0_2 : GatherAcc := {
                  ipWArr := Array.replicate nip 0, defWArr := Array.replicate nv baseMult,
                  jmpWArr := Array.replicate nip 0, inWArr := Array.replicate nl 0,
                  isBPArr := Array.replicate nv false, invertJnzArr := Array.replicate nip false,
                  ordCmpArr := Array.replicate nv false, opUseArr := Array.replicate nv false,
                  brWArr := Array.replicate nip none, zextElideArr := Array.replicate nip none }
                let acc2 := gather c2 [] [] baseMult initZ32 t2 acc0_2 rRoot .empty
                  banksArr flagArr2 blkZ32_2 lazyTruncVars2
                let lTrieArr2 := trieToArrD nl [] lTrie2
                let lTrieSetArr2 : Array (Std.HashSet Nat) := Id.run do
                  let mut a := Array.replicate nl ({} : Std.HashSet Nat)
                  for (l, _, _) in t2Blocks do
                    let s := hashSetOfList (lTrieArr2.getD l [])
                    if h : l < a.size then a := a.set l s
                  a
                let wArr2 : Array Nat := acc2.weights.foldl (fun arr (w, vs) =>
                  vs.foldl (fun a x => if h : x < a.size then a.set x (a[x] + w) else a) arr)
                  (Array.replicate nv 0)
                let (hArr2', fe2, nslots2) :=
                  fitBlockGprsArr c2 nv banksArr wArr2 lTrieArr2 bparamsArr cs1.bkArr cs1.usedCs
                    cs1.nslots hArr2 cBase.forceEv t2 t2Blocks
                if !(cur.all (rematCandValidArr scan hArr2' cs1.bkArr)) then (none, [])
                else
                  let (_, _, _, _, _, _, _, _, _, armEvAtMapBase, _) := baseRes
                  let c2' := {
                    c2 with regionReused := regionReused2, forceEv := fe2, evIn := fe2,
                            blkZ32 := blkZ32_2 }
                  let cs2' := { cs1 with hArr := hArr2' }
                  let (out2, c2'', acc2', fh2, t2', bs2') := emitWithRefine
                    (t2, t2Blocks, c2', acc2, fhBase0, cs2', nslots2, lTrieArr2, lTrieSetArr2,
                      armEvAtMapBase, adp)
                  let (w2, cnt2) :=
                    emitSlotMetricsArr acc2.ipWArr out2.preArr acc2.brWArr acc2.jmpWArr
                  let z32Ok :=
                    (spilledOptZ32ImmParams immJumpParams blkZ32_2 t2Blocks out2.entArr).isEmpty
                  let rRoot2 := cur.foldl (fun m cd => m.insert cd.x cd.base) (.empty : Trie Nat)
                  let distOk := (distinctBadIps I c2''.gReg cs2'.hArr out2 rRoot2
                    fhBase0.distinctOps fnParamIds bparamsTrie).isEmpty
                  let better := (aluBadIps cs2' c2'' out2).isEmpty && distOk && z32Ok &&
                    (Nat.ble (w2 + 1) wBase ||
                      (Nat.beq w2 wBase && Nat.ble (out2.finalSlots + 1) outBase.finalSlots)) &&
                    Nat.ble out2.finalSlots outBase.finalSlots
                  if better then
                    (some (elide2, out2, c2'', acc2', fh2, t2', bs2', w2, cnt2, cur.length), cur)
                  else (none, [])
          match trySet kept with
          | (some r, _) => some r
          | (none, safeSub) =>
            if safeSub.isEmpty || Nat.ble kept.length safeSub.length then none
            else (trySet safeSub).1
      let evalSel (sel : List RematDef) (seen0 : List (List Nat)) :
          Option (Trie Bool × FastEmitOut I × Ctx I × GatherAcc × FlagHints I.Cond ×
            Tree × List (Nat × List (Nat × Ty) × Tree) × Nat × Nat) × List (List Nat) :=
        let rec evalLoop (seen : List (List Nat)) : Nat → List RematDef →
            Option (Trie Bool × FastEmitOut I × Ctx I × GatherAcc × FlagHints I.Cond ×
              Tree × List (Nat × List (Nat × Ty) × Tree) × Nat × Nat) × List (List Nat)
          | 0, _ | _, [] => (none, seen)
          | fuel + 1, cur =>
            let key := cur.map (·.ip)
            if seen.any (· == key) then (none, seen)
            else
              let seen1 := key :: seen
              let rRoot := cur.foldl (fun m cd => m.insert cd.x cd.base) (.empty : Trie Nat)
              let elide2 := cur.foldl (fun m cd => m.insert cd.ip true) elideIps
              let t1p := rewriteCmpElide elide2 t1
              let adp := rewriteRematAddrDeps rRoot addrDeps t1p
              let (remOpIps, dropFl) := rematPassPrep scan cur
              let runRemat (df : List Nat) (chkNeed : Bool) :=
                let r := colorPass t1p adp true rRoot remOpIps df (some fhBase0)
                  assumeBase badImmBase elide2
                let (_, _, _, acc2, _, cs2, _, _, _, _, _) := r
                let cur' := cur.filter fun cd =>
                  rematCandValidArr scan cs2.hArr cs2.bkArr cd chkNeed
                if !Nat.beq cur'.length cur.length then (none, cur', [])
                else
                  let (out2, c2, acc2', fh2, t2, bs2) := emitWithRefine r
                  let (w2, cnt2) :=
                    emitSlotMetricsArr acc2.ipWArr out2.preArr acc2.brWArr acc2.jmpWArr
                  let ok := (aluBadIps cs2 c2 out2).isEmpty &&
                    (distinctBadIps I c2.gReg cs2.hArr out2 rRoot fhBase0.distinctOps fnParamIds
                      bparamsTrie).isEmpty &&
                    (spilledOptZ32ImmParams immJumpParams c2.blkZ32 bs2 out2.entArr).isEmpty &&
                    (Nat.ble (w2 + 1) wBase ||
                      (Nat.beq w2 wBase && Nat.ble (out2.finalSlots + 1) outBase.finalSlots)) &&
                    Nat.ble cnt2 cntBase && Nat.ble out2.finalSlots outBase.finalSlots
                  let need := if ok && chkNeed then rematNeedDropVars I c2.gReg scan cur out2 t2
                    else []
                  let res? :=
                    if ok then some (elide2, out2, c2, acc2', fh2, t2, bs2, w2, cnt2) else none
                  (res?, cur', need)
              let keepFl? := if dropFl.isEmpty || I.frame.scratch.isEmpty then none else
                match runRemat [] true with
                | (some v, _, []) => some v
                | (some _, _, need0) =>
                  if !Nat.blt need0.length dropFl.length then none
                  else match runRemat need0 true with | (some v1, _, []) => some v1 | _ => none
                | _ => none
              match keepFl? with
              | some v => (some v, seen1)
              | none =>
                let (res?, cur', _) := runRemat dropFl false
                if res?.isSome || Nat.beq cur'.length cur.length then (res?, seen1)
                else evalLoop seen1 fuel cur'
        evalLoop seen0 3 sel
      let pickBetter
          (a b : Option (Trie Bool × FastEmitOut I × Ctx I × GatherAcc × FlagHints I.Cond ×
            Tree × List (Nat × List (Nat × Ty) × Tree) × Nat × Nat)) :=
        match a, b with
        | none, x | x, none => x
        | some ra@(_, outA, _, _, _, _, _, wA, cntA),
          some rb@(_, outB, _, _, _, _, _, wB, cntB) =>
          if Nat.ble (wB + 1) wA || (Nat.beq wB wA && (Nat.ble (cntB + 1) cntA ||
              (Nat.beq cntB cntA && Nat.ble (outB.finalSlots + 1) outA.finalSlots))) then
            some rb
          else some ra
      let inPlaceRaw := evalInPlace sel0
      let inPlaceAll := match inPlaceRaw with
        | some (_, _, _, _, _, _, _, _, _, nEl) => Nat.ble sel0.length nEl
        | none => false
      let inPlaceRes := inPlaceRaw.map fun (el2, o2, c2, a2, fh2, t2, bs2, w2, cnt2, _) =>
        (el2, o2, c2, a2, fh2, t2, bs2, w2, cnt2)
      let recolorRes :=
        if inPlaceAll then none
        else match evalSel sel0 [] with
          | (some r, _) => some r
          | (none, seen1) =>
            if Nat.ble sel0.length 1 then none
            else
              (sel0.foldl (fun (accBest, seen) cd =>
                match evalSel [cd] seen with
                | (none, seen') => (accBest, seen')
                | (some r, seen') => (pickBetter accBest (some r), seen')) (none, seen1)).1
      match pickBetter inPlaceRes recolorRes with
      | some (el2, out2, c2, a2, fh2, t2, bs2, _, _) =>
        (el2, out2, c2, a2, fh2, t2, bs2)
      | none => (elideIps, outBase, cBase, accBase, fhBase, tBase, tBlocksBase)
  let destT := optArrToTrie outF.destArr
  let entryT := optArrToTrie outF.entArr
  let preT := optArrToTrie outF.preArr
  let varT := optArrToTrie outF.variantArr
  let invT := boolArrToTrie acc.invertJnzArr
  let h0 : I.Hints :=
    { dest := destT, entry := entryT, pre := preT, variant := varT, elide := elideIps,
      invertJnz := invT, deadFlags := fh.deadFlags,
      nslots := outF.finalSlots, saved := outF.usedCs.map fun r => c.gReg.getD r I.frame.sp }
  let h1 := fastAddDeferHints h0 t0 nv nl
  let mulHiIps := computeMulHiIps I elideIps destT h1.saved tFinal
  let flagOnlyBool := SpillFlags.computeFlagOnlyBool I elideIps h1.deferJnz h1.deferLea
    fh.deadFlags h1.variant destT tFinal
  let (_, lazyTruncIpsF) := storeOnlyTruncScan c.addrDeps c.rmwDeps nv tFinal
  let entryZ := computeZextEntries I c.r0? tys fnPs elideIps h1.deferJnz h1.deferLea
    c.lTrie entryT tFinal tBlocksFinal lazyTruncIpsF
  let (entryFinal, nslotsFinal) := hoistLoopConsts I c.gReg gAlloc outF.usedCs loops loopReach
    elideIps destT preT entryZ tBlocksFinal tys outF.finalSlots tFinal c.addrDeps c.rmwDeps
  let pre1 := reuseBlockImms I c.gReg gAlloc outF.usedCs elideIps destT entryFinal preT tBlocksFinal
  let (preFinal, varFinal) := csePreReloads I h1.saved elideIps destT fh.distinctOps entryFinal
    pre1 varT tFinal tBlocksFinal
  { h1 with mulHiIps, flagOnlyBool, entry := entryFinal, pre := preFinal, variant := varFinal,
            nslots := nslotsFinal }

end Spill
end LeanQbe.T
