module

public import LeanQbe.T.SpillFast

/-!
# `Base + ConstDisp` Rematerialization Oracle (`SpillRemat`, untrusted)

Split from `LeanQbe.T.Spill`: scans `Live.Tree` for single-instruction `Base + ConstDisp`
rematerialization candidates (`remat1InsnOk`), filters valid remat re-runs, and computes
weighted spill-slot metrics (`emitSlotMetrics`, `emitSlotMetricsArr`).

Untrusted: `Rega.lowerFn` verifies every hint.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Spill

open Live Rega SpillFlags

def mapRematVars (rematRoot : Trie Nat) (xs : List Nat) : List Nat :=
  dedup (xs.map fun x => rematRoot.getD x x)

/-- `true` when `I` rematerializes `rd := rb + disp` in 1 flag-preserving instruction for both
distinct (`rb ≠ rd`) and in-place (`rb = rd`) GPRs. -/
def remat1InsnOk (I : Isa) (disp : BitVec 64) : Bool :=
  match I.frame.allocatable with
  | r0 :: r1 :: _ =>
    (rematAddImm64 I r0 r1 disp).map (fun c => Nat.beq c.length 1) == some true &&
    (rematAddImm64 I r0 r0 disp).map (fun c => Nat.beq c.length 1) == some true
  | r0 :: [] =>
    (rematAddImm64 I r0 r0 disp).map (fun c => Nat.beq c.length 1) == some true
  | [] => false

structure RematDef where
  x : Nat
  ip : Nat
  base : Nat
  disp : BitVec 64

structure RematUse where
  ip : Nat
  dst? : Option Nat
  otherVars : List Nat
  isCmpEqImm : Bool
  isAdd64 : Bool
  isDirect : Bool
  isSlotOpOk : Bool
  isTerm : Bool
  isAddr : Bool
  addrTy? : Option Ty

structure RematScan where
  cands : List RematDef := []
  uses : Trie (List RematUse) := .empty
  bad : Trie Bool := .empty

def addRematUse (u : Nat) (ru : RematUse) (st : RematScan) : RematScan :=
  { st with uses := st.uses.insert u (ru :: st.uses.getD u []) }

def markRematBad (xs : List Nat) (st : RematScan) : RematScan :=
  { st with bad := xs.foldl (fun b x => b.insert x true) st.bad }

def opIsCmpEqImm64 {ts : List Ty} (op : Op VNat ts) : Bool :=
  let { sig := _, code, args } := op
  match code, args with
  | .cmp co (.bits 64) .bool _, (.var _, .imm _, ())
  | .cmp co (.bits 64) .bool _, (.imm _, .var _, ()) => co == .eq || co == .ne
  | _, _ => false

def opIsAdd64VV {ts : List Ty} (op : Op VNat ts) : Bool :=
  let { sig := _, code, args } := op
  match code, args with
  | .add (.bits 64), (.var _, .var _, ()) => true
  | _, _ => false

def opRematSlotOk (I : Isa) {ts : List Ty} (op : Op VNat ts) : Bool :=
  let { sig := _, code, args } := op
  match I.frame.allocatable.head?, code, args with
  | some r0, .cmp co (.bits 64) .bool _, (.var _, .var _, ()) =>
    I.supportsCmpMem i64 &&
    (I.gpr.cmpMem co 64 (.baseDisp I.frame.sp 0) (.gpr r0) (.gpr r0)).isSome &&
    (I.gpr.cmpMem co.swap 64 (.baseDisp I.frame.sp 0) (.gpr r0) (.gpr r0)).isSome
  | _, _, _ => false

mutual
def scanRematTree (I : Isa) (elideIps : Trie Bool) (addrDeps rmwDeps : Trie (List Nat))
    (defs : Trie DefFact) (st : RematScan) : Tree → RematScan
  | .let_ _ ip nv0 ts op k =>
    let df? := recordDefC I.gpr.addrCse defs op.code op.args
    let defs1 := match df? with | some df => defs.insert nv0 df | none => defs
    if elideIps.getD ip false then
      scanRematTree I elideIps addrDeps rmwDeps defs1 st k
    else
      let st0 := match ts, df? with
        | [.bits 64], some (.addImm64 base disp) =>
          if remat1InsnOk I disp then
            { st with cands := ⟨nv0, ip, base, disp⟩ :: st.cands }
          else st
        | _, _ => st
      let st1 :=
        if (addrDeps.find? ip).isSome then
          markRematBad (addrDeps.getD ip []) st0
        else
          let vs := dedup (opVarIds op)
          let allGpr := ts.all (isGprTy I) && op.sig.all (isGprTy I)
          if !allGpr || !Nat.beq ts.length 1 then
            markRematBad vs st0
          else
            let isDir := match ts, df? with
              | [.bits 64], some (.addImm64 _ d') => remat1InsnOk I d'
              | _, _ => false
            let isCmpEq := opIsCmpEqImm64 op
            let isAdd := opIsAdd64VV op
            let isSlOk := opRematSlotOk I op
            vs.foldl (fun s u =>
              let oth := vs.filter (!Nat.beq · u)
              addRematUse u
                ⟨ip, some nv0, oth, isCmpEq, isAdd, isDir, isSlOk, false, false, none⟩ s) st0
      scanRematTree I elideIps addrDeps rmwDeps defs1 st1 k
  | .load _ ip _ t a k =>
    let st1 :=
      if elideIps.getD ip false || (addrDeps.find? ip).isSome then
        markRematBad (addrDeps.getD ip (argVarIds a)) st
      else match a with
        | .var u =>
          addRematUse u ⟨ip, none, [], false, false, false, false, false, true, some t⟩ st
        | .imm _ => st
    scanRematTree I elideIps addrDeps rmwDeps defs st1 k
  | .store _ ip t v a k =>
    let st0 := markRematBad (argVarIds v) st
    let st1 :=
      if (rmwDeps.find? ip).isSome || (addrDeps.find? ip).isSome then
        markRematBad (storeVarIds addrDeps rmwDeps ip v a) st0
      else match a with
        | .var u =>
          addRematUse u ⟨ip, none, [], false, false, false, false, false, true, some t⟩ st0
        | .imm _ => st0
    scanRematTree I elideIps addrDeps rmwDeps defs st1 k
  | .call _ ip _ _ _ _ args k =>
    let st1 := (dedup (tupVarIds args)).foldl (fun s u =>
      addRematUse u ⟨ip, none, [], false, false, false, false, true, false, none⟩ s) st
    scanRematTree I elideIps addrDeps rmwDeps defs st1 k
  | .jnz _ _ cx _ t e =>
    let st1 := scanRematTree I elideIps addrDeps rmwDeps defs (markRematBad [cx] st) t
    scanRematTree I elideIps addrDeps rmwDeps defs st1 e
  | .skip _ _ k => scanRematTree I elideIps addrDeps rmwDeps defs st k
  | .jump _ ip _ _ args | .ret _ ip _ args | .exit _ ip _ _ args =>
    (dedup (tupVarIds args)).foldl (fun s u =>
      addRematUse u ⟨ip, none, [], false, false, false, false, true, false, none⟩ s) st
  | .stop _ => st
  | .group _ bs k =>
    scanRematTree I elideIps addrDeps rmwDeps defs
      (scanRematBlocks I elideIps addrDeps rmwDeps defs st bs) k

def scanRematBlocks (I : Isa) (elideIps : Trie Bool) (addrDeps rmwDeps : Trie (List Nat))
    (defs : Trie DefFact) (st : RematScan) : TreeBlocks → RematScan
  | .nil => st
  | .cons _ _ b bs =>
    scanRematBlocks I elideIps addrDeps rmwDeps defs
      (scanRematTree I elideIps addrDeps rmwDeps defs st b) bs
end

def fillLiveRemat (lTrie : Trie (List Nat)) (addrDeps rmwDeps : Trie (List Nat))
    (rematRoot : Trie Nat) (t : Tree) : List Nat × Tree :=
  let (lv, _, t') := fillLiveAux lTrie addrDeps rmwDeps (mapRematVars rematRoot) t
  (lv, t')

def fillLiveRematB (lTrie : Trie (List Nat)) (addrDeps rmwDeps : Trie (List Nat))
    (rematRoot : Trie Nat) (bs : TreeBlocks) : TreeBlocks :=
  fillLiveAuxB lTrie addrDeps rmwDeps (mapRematVars rematRoot) bs

def liveLabelsRemat (bs0 : List (Nat × List (Nat × Ty) × Tree))
    (addrDeps rmwDeps : Trie (List Nat)) (rematRoot : Trie Nat) : Trie (List Nat) :=
  liveLabelsWith bs0 addrDeps rmwDeps (mapRematVars rematRoot)

def isGprHome {C : Type} (hT : Trie (Home C)) (x : Nat) : Bool :=
  match hT.getD x .none with | .gpr _ => true | _ => false

def isSlotHomeT {C : Type} (hT : Trie (Home C)) (x : Nat) : Bool :=
  match hT.getD x .none with | .slot _ _ => true | _ => false

def rematCandValid {I : Isa} (scan : RematScan) (hT : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (cd : RematDef) : Bool :=
  isGprHome hT cd.base && (bk.find? cd.base).isNone &&
  (scan.uses.getD cd.x []).all fun u =>
    if u.isAddr then
      match u.addrTy? with | some ty => I.supportsAddrDisp ty cd.disp | none => false
    else if u.isTerm || u.isDirect || u.isCmpEqImm || u.isAdd64 || u.otherVars.isEmpty then true
    else if u.isSlotOpOk && u.otherVars.all (isSlotHomeT hT) then true
    else
      (match u.dst? with | some d => isGprHome hT d | none => false) &&
      u.otherVars.all fun ov => isGprHome hT ov || (u.isSlotOpOk && isSlotHomeT hT ov)

def rematCandValidArr {I : Isa} (scan : RematScan) (hArr : Array (Home I.Cond))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (cd : RematDef) : Bool :=
  let isG (x : Nat) : Bool := match hArr.getD x .none with | .gpr _ => true | _ => false
  let isS (x : Nat) : Bool := match hArr.getD x .none with | .slot _ _ => true | _ => false
  isG cd.base && (bkArr.getD cd.base none).isNone &&
  (scan.uses.getD cd.x []).all fun u =>
    if u.isAddr then
      match u.addrTy? with | some ty => I.supportsAddrDisp ty cd.disp | none => false
    else if u.isTerm || u.isDirect || u.isCmpEqImm || u.isAdd64 || u.otherVars.isEmpty then true
    else if u.isSlotOpOk && u.otherVars.all isS then true
    else
      (match u.dst? with | some d => isG d | none => false) &&
      u.otherVars.all fun ov => isG ov || (u.isSlotOpOk && isS ov)

def selectRematCands {I : Isa} (scan : RematScan) (hT : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) : List RematDef :=
  let (sel, _) := scan.cands.reverse.foldl (fun (acc, chosen) cd =>
    if !isSlotHomeT hT cd.x || scan.bad.getD cd.x false || Nat.beq cd.x cd.base ||
       !isGprHome hT cd.base || (bk.find? cd.base).isSome || chosen.getD cd.base false then
      (acc, chosen)
    else
      let us := scan.uses.getD cd.x []
      let ok := !us.isEmpty && us.all fun u =>
        if u.isAddr then
          match u.addrTy? with | some ty => I.supportsAddrDisp ty cd.disp | none => false
        else if u.isTerm then true
        else
          !(u.otherVars.any fun ov => chosen.getD ov false) &&
          (u.isDirect || u.isCmpEqImm || u.isAdd64 || u.otherVars.isEmpty ||
            u.otherVars.all fun ov => isGprHome hT ov || (u.isSlotOpOk && isSlotHomeT hT ov))
      if ok then (cd :: acc, chosen.insert cd.x true) else (acc, chosen))
    ([], (.empty : Trie Bool))
  sel.reverse

def selectRematCandsArr {I : Isa} (scan : RematScan) (hArr : Array (Home I.Cond))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) : List RematDef :=
  let isG (x : Nat) : Bool := match hArr.getD x .none with | .gpr _ => true | _ => false
  let isS (x : Nat) : Bool := match hArr.getD x .none with | .slot _ _ => true | _ => false
  let (sel, _) := scan.cands.reverse.foldl (fun (acc, chosen) cd =>
    if !isS cd.x || scan.bad.getD cd.x false || Nat.beq cd.x cd.base ||
       !isG cd.base || (bkArr.getD cd.base none).isSome || chosen.getD cd.base false then
      (acc, chosen)
    else
      let us := scan.uses.getD cd.x []
      let ok := !us.isEmpty && us.all fun u =>
        if u.isAddr then
          match u.addrTy? with | some ty => I.supportsAddrDisp ty cd.disp | none => false
        else if u.isTerm then true
        else
          !(u.otherVars.any fun ov => chosen.getD ov false) &&
          (u.isDirect || u.isCmpEqImm || u.isAdd64 || u.otherVars.isEmpty ||
            u.otherVars.all fun ov => isG ov || (u.isSlotOpOk && isS ov))
      if ok then (cd :: acc, chosen.insert cd.x true) else (acc, chosen))
    ([], (.empty : Trie Bool))
  sel.reverse

def emitSlotMetrics {I : Isa} (ipW : Trie Nat) (st : EmitSt I) (nip : Nat)
    (brW : Trie (Nat × Nat × Nat) := .empty) (jmpW : Trie Nat := .empty) : Nat × Nat :=
  (List.range nip).foldl (fun (wCost, rawCnt) ip =>
    match st.pre.find? ip with
    | none => (wCost, rawCnt)
    | some ps =>
      let n := ps.moves.foldl (fun k mv =>
        match mv with
        | .st .. | .vst .. | .ld .. | .vld .. => k + 1
        | _ => k) 0
      if Nat.beq n 0 then (wCost, rawCnt)
      else
        let w := (ipW.find? ip <|> (brW.find? ip).map (·.1) <|> jmpW.find? ip).getD 1
        (wCost + n * w, rawCnt + n)) (0, 0)

def emitSlotMetricsArr {I : Isa} (ipWArr : Array Nat)
    (preArr : Array (Option (PreStep I.Reg I.VReg I.Cond)))
    (brWArr : Array (Option (Nat × Nat × Nat)) := #[])
    (jmpWArr : Array Nat := #[]) : Nat × Nat :=
  let rec go (ip wCost rawCnt : Nat) : Nat × Nat :=
    if h : ip < preArr.size then
      match preArr[ip] with
      | none => go (ip + 1) wCost rawCnt
      | some ps =>
        let n := ps.moves.foldl (fun k mv =>
          match mv with | .st .. | .vst .. | .ld .. | .vld .. => k + 1 | _ => k) 0
        if Nat.beq n 0 then go (ip + 1) wCost rawCnt
        else
          let w0 := ipWArr.getD ip 0
          let w := if 0 < w0 then w0
            else match brWArr.getD ip none with
              | some (bw, _, _) => bw
              | none =>
                let jw := jmpWArr.getD ip 0
                if 0 < jw then jw else 1
          go (ip + 1) (wCost + n * w) (rawCnt + n)
    else (wCost, rawCnt)
  go 0 0 0

mutual
def rewriteRematAddrDeps (rematRoot : Trie Nat) (addrDeps : Trie (List Nat)) :
    Tree → Trie (List Nat)
  | .let_ _ ip _ _ op k =>
    let ops := addrDeps.getD ip (opVarIds op)
    let ad1 := if ops.any fun u => (rematRoot.find? u).isSome then
        addrDeps.insert ip (mapRematVars rematRoot ops)
      else addrDeps
    rewriteRematAddrDeps rematRoot ad1 k
  | .load _ ip _ _ a k =>
    let ops := addrDeps.getD ip (argVarIds a)
    let ad1 := if ops.any fun u => (rematRoot.find? u).isSome then
        addrDeps.insert ip (mapRematVars rematRoot ops)
      else addrDeps
    rewriteRematAddrDeps rematRoot ad1 k
  | .store _ ip _ _ a k =>
    let ops := addrDeps.getD ip (argVarIds a)
    let ad1 := if ops.any fun u => (rematRoot.find? u).isSome then
        addrDeps.insert ip (mapRematVars rematRoot ops)
      else addrDeps
    rewriteRematAddrDeps rematRoot ad1 k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => rewriteRematAddrDeps rematRoot addrDeps k
  | .jnz _ _ _ _ t e =>
    rewriteRematAddrDeps rematRoot (rewriteRematAddrDeps rematRoot addrDeps t) e
  | .group _ bs k =>
    rewriteRematAddrDeps rematRoot (rewriteRematAddrDepsB rematRoot addrDeps bs) k
  | .jump .. | .ret .. | .exit .. | .stop _ => addrDeps

def rewriteRematAddrDepsB (rematRoot : Trie Nat) (addrDeps : Trie (List Nat)) :
    TreeBlocks → Trie (List Nat)
  | .nil => addrDeps
  | .cons _ _ b bs =>
    rewriteRematAddrDepsB rematRoot (rewriteRematAddrDeps rematRoot addrDeps b) bs
end

private def varOrPeerMem (base : Nat) (peers lv : List Nat) : Bool :=
  natMem base lv || (!peers.isEmpty && peers.any (natMem · lv))

mutual
/-- `true` when `base` (or a same-register `zext` peer of `base`) is already live at every program
point where `x` is live. -/
def rematBaseCoversTree (x base : Nat) (peers : List Nat) : Tree → Bool
  | .let_ lv _ _ _ _ k | .load lv _ _ _ _ k | .store lv _ _ _ _ k
  | .call lv _ _ _ _ _ _ k | .skip lv _ k =>
    (!natMem x lv || varOrPeerMem base peers lv) && rematBaseCoversTree x base peers k
  | .jnz lv _ _ _ t e =>
    (!natMem x lv || varOrPeerMem base peers lv) &&
      rematBaseCoversTree x base peers t && rematBaseCoversTree x base peers e
  | .group _ bs k =>
    rematBaseCoversBlocks x base peers bs && rematBaseCoversTree x base peers k
  | .jump lv _ _ _ _ | .ret lv _ _ _ | .exit lv _ _ _ _ =>
    !natMem x lv || varOrPeerMem base peers lv
  | .stop _ => true

def rematBaseCoversBlocks (x base : Nat) (peers : List Nat) : TreeBlocks → Bool
  | .nil => true
  | .cons _ _ b bs =>
    rematBaseCoversTree x base peers b && rematBaseCoversBlocks x base peers bs
end

private def noRegConflict {C : Type} (hA : Array (Home C)) (base rb : Nat)
    (peers vs : List Nat) : Bool :=
  vs.all fun y =>
    Nat.beq y base || (!peers.isEmpty && natMem y peers) ||
      match hA.getD y .none with | .gpr r => !Nat.beq r rb | _ => true

mutual
/-- `true` when no non-peer variable live alongside `base` (or defined while `base` stays live)
shares GPR `rb` in `hA`. -/
def rematRegConflictFreeTree {C : Type} (hA : Array (Home C)) (base rb : Nat)
    (peers : List Nat) : Tree → Bool
  | .let_ lv _ nv0 ts _ k =>
    let defs := match ts with | [_] => [nv0] | _ => (List.range ts.length).map (nv0 + ·)
    (!natMem base lv || noRegConflict hA base rb peers lv) &&
    (!natMem base k.lv || noRegConflict hA base rb peers defs) &&
    rematRegConflictFreeTree hA base rb peers k
  | .load lv _ x _ _ k =>
    (!natMem base lv || noRegConflict hA base rb peers lv) &&
    (!natMem base k.lv || noRegConflict hA base rb peers [x]) &&
    rematRegConflictFreeTree hA base rb peers k
  | .store lv _ _ _ _ k | .skip lv _ k =>
    (!natMem base lv || noRegConflict hA base rb peers lv) &&
    rematRegConflictFreeTree hA base rb peers k
  | .call lv _ nv0 _ _ bs _ k =>
    let defs := (List.range bs.length).map (nv0 + ·)
    (!natMem base lv || noRegConflict hA base rb peers lv) &&
    (!natMem base k.lv || noRegConflict hA base rb peers defs) &&
    rematRegConflictFreeTree hA base rb peers k
  | .jnz lv _ _ _ t e =>
    (!natMem base lv || noRegConflict hA base rb peers lv) &&
    rematRegConflictFreeTree hA base rb peers t && rematRegConflictFreeTree hA base rb peers e
  | .group _ bs k =>
    rematRegConflictFreeBlocks hA base rb peers bs && rematRegConflictFreeTree hA base rb peers k
  | .jump lv _ _ _ _ | .ret lv _ _ _ | .exit lv _ _ _ _ =>
    !natMem base lv || noRegConflict hA base rb peers lv
  | .stop _ => true

def rematRegConflictFreeBlocks {C : Type} (hA : Array (Home C)) (base rb : Nat)
    (peers : List Nat) : TreeBlocks → Bool
  | .nil => true
  | .cons _ ps b bs =>
    let allV := ps.map Prod.fst ++ b.lv
    (!natMem base allV || noRegConflict hA base rb peers allV) &&
    rematRegConflictFreeTree hA base rb peers b &&
    rematRegConflictFreeBlocks hA base rb peers bs
end

private def gprPressurePointOk {C : Type} (hA : Array (Home C)) (banksArr : Array Bank)
    (cap : Nat) (lv ops : List Nat) : Bool :=
  let (mask, extra) := lv.foldl (fun (m, e) y =>
    match hA.getD y .none with
    | .gpr r => if r < 64 then (m ||| regBit r, e) else (m, e + 1)
    | _ => (m, e)) (0, 0)
  let need := ops.foldl (fun n u =>
    if (banksArr.getD u .gpr).isVec then n
    else match hA.getD u .none with | .gpr _ | .flag _ => n | _ => n + 1) 0
  Nat.ble (popcount64 mask + extra + need) cap

mutual
/-- `true` when extending caller-saved `base` leaves every program point where `base` is live
within the function's GPR budget `cap`. -/
def rematCallerPressureOkTree {C : Type} (hA : Array (Home C)) (banksArr : Array Bank)
    (addrDeps rmwDeps : Trie (List Nat)) (base cap : Nat) : Tree → Bool
  | .let_ lv ip nv0 ts op k =>
    let ops := addrDeps.getD ip (opVarIds op)
    let defs := match ts with | [_] => [nv0] | _ => (List.range ts.length).map (nv0 + ·)
    (!natMem base lv || gprPressurePointOk hA banksArr cap lv ops) &&
    (!natMem base k.lv || gprPressurePointOk hA banksArr cap k.lv defs) &&
    rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap k
  | .load lv ip x _ a k =>
    let ops := addrDeps.getD ip (argVarIds a)
    (!natMem base lv || gprPressurePointOk hA banksArr cap lv ops) &&
    (!natMem base k.lv || gprPressurePointOk hA banksArr cap k.lv [x]) &&
    rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap k
  | .store lv ip _ v a k =>
    let ops := storeVarIds addrDeps rmwDeps ip v a
    (!natMem base lv || gprPressurePointOk hA banksArr cap lv ops) &&
    rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k =>
    rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap k
  | .jnz lv _ cx _ t e =>
    (!natMem base lv || gprPressurePointOk hA banksArr cap lv [cx]) &&
    rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap t &&
    rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap e
  | .group _ bs k =>
    rematCallerPressureOkBlocks hA banksArr addrDeps rmwDeps base cap bs &&
    rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap k
  | .jump .. | .ret .. | .exit .. | .stop _ => true

def rematCallerPressureOkBlocks {C : Type} (hA : Array (Home C)) (banksArr : Array Bank)
    (addrDeps rmwDeps : Trie (List Nat)) (base cap : Nat) : TreeBlocks → Bool
  | .nil => true
  | .cons _ _ b bs =>
    rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap b &&
    rematCallerPressureOkBlocks hA banksArr addrDeps rmwDeps base cap bs
end

/-- `zext` peers of `base` sharing the same unbacked GPR home `rb`. -/
def rematSameRegPeers {C B : Type} (zextEdges : List (Nat × Nat)) (hArr : Array (Home C))
    (bkArr : Array (Option B)) (base rb : Nat) : List Nat :=
  dedup (zextEdges.filterMap fun (u, v) =>
    let oth? := if Nat.beq u base then some v else if Nat.beq v base then some u else none
    oth?.bind fun y => match hArr.getD y .none with
      | .gpr ry => if Nat.beq ry rb && (bkArr.getD y none).isNone then some y else none
      | _ => none)

/-- Filter `RematDef` candidates eligible for monotonic in-place elision without recoloring. -/
def rematIsSimpleCand {C B : Type} (scan : RematScan) (hArr : Array (Home C))
    (bkArr : Array (Option B)) (armEvArr : Array (List Nat))
    (tBlocks : List (Nat × List (Nat × Ty) × Tree)) (forceEv : Trie (List Nat))
    (cd : RematDef) : Bool :=
  match hArr.getD cd.base .none with
  | .gpr _ =>
    (bkArr.getD cd.base none).isNone &&
    (armEvArr.getD cd.base []).isEmpty &&
    !(tBlocks.any fun (l, _, _) => natMem cd.base (forceEv.getD l [])) &&
    (scan.uses.getD cd.x []).all fun u =>
      let dropBad := match u.dst? with
        | some d => !u.isCmpEqImm &&
            (match hArr.getD d .none with | .flag _ => true | _ => false)
        | none => false
      !dropBad && (u.isAddr || u.isTerm || u.isDirect || u.isCmpEqImm || u.isAdd64 ||
        u.otherVars.isEmpty)
  | _ => false

/-- Check whether eliding `cd` in-place preserves conflict-free GPR homes and caller pressure. -/
def rematCandSafeOn {C B : Type} (nGpr gprCapBase : Nat) (zextEdges : List (Nat × Nat))
    (hArrBase : Array (Home C)) (bkArr : Array (Option B)) (banksArr : Array Bank)
    (rmwDeps : Trie (List Nat)) (tBase : Tree) (hArr2 : Array (Home C))
    (crossSet : Std.HashSet Nat) (adp : Trie (List Nat)) (t2 : Tree) (cd : RematDef) : Bool :=
  match hArr2.getD cd.base .none with
  | .gpr rb =>
    let peers := rematSameRegPeers zextEdges hArrBase bkArr cd.base rb
    if Nat.blt rb nGpr then
      !crossSet.contains cd.base &&
      rematRegConflictFreeTree hArr2 cd.base rb peers t2 &&
      (rematBaseCoversTree cd.x cd.base peers tBase ||
        rematCallerPressureOkTree hArr2 banksArr adp rmwDeps cd.base gprCapBase t2)
    else rematRegConflictFreeTree hArr2 cd.base rb peers t2
  | _ => false

end Spill
end LeanQbe.T
