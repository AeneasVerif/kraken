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

def emitSlotMetrics {I : Isa} (ipW : Trie Nat) (st : EmitSt I) (nip : Nat) : Nat × Nat :=
  (List.range nip).foldl (fun (wCost, rawCnt) ip =>
    match st.pre.find? ip with
    | none => (wCost, rawCnt)
    | some ps =>
      let n := ps.moves.foldl (fun k mv =>
        match mv with
        | .st .. | .vst .. | .ld .. | .vld .. => k + 1
        | _ => k) 0
      if Nat.beq n 0 then (wCost, rawCnt)
      else (wCost + n * ipW.getD ip 1, rawCnt + n)) (0, 0)

def emitSlotMetricsArr {I : Isa} (ipWArr : Array Nat)
    (preArr : Array (Option (PreStep I.Reg I.VReg I.Cond))) : Nat × Nat :=
  let rec go (ip wCost rawCnt : Nat) : Nat × Nat :=
    if h : ip < preArr.size then
      match preArr[ip] with
      | none => go (ip + 1) wCost rawCnt
      | some ps =>
        let n := ps.moves.foldl (fun k mv =>
          match mv with | .st .. | .vst .. | .ld .. | .vld .. => k + 1 | _ => k) 0
        if Nat.beq n 0 then go (ip + 1) wCost rawCnt
        else go (ip + 1) (wCost + n * ipWArr.getD ip 1) (rawCnt + n)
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

end Spill
end LeanQbe.T
