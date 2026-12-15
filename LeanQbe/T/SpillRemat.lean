module

public import LeanQbe.T.SpillCoalesce

/-!
# `Base + ConstDisp` Rematerialization & Shared `Spill` Helpers (`SpillRemat`, untrusted)

Split from `LeanQbe.T.Spill` and `LeanQbe.T.SpillFast`:
1. Single-instruction `Base + ConstDisp` rematerialization candidates (`remat1InsnOk`), remat
   re-run validation, and weighted spill-slot metrics (`emitSlotMetrics`, `emitSlotMetricsArr`).
2. Entry GPR budget & slot-direct block-parameter helpers (`fitBlockGprsArr`, `fitBlockGprs`,
   `slotPlocMap`, `pickRegIn`), bottom-up `computeSinkTree`, and AArch64 `STP`/`LDP` slot pairing
   (`pairW64SlotsFast`).
3. Branch pre-scan (`preScanJnz`), straight-line region reuse (`buildRegionReused`), and arm/block
   live-range eviction helpers (`ColorPre`, `tryArmEvictFast`, `tryEvictSplitFast`).

Untrusted: `Rega.lowerFn` verifies every hint.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Spill

open Live Rega

@[noinline] private partial def _root_.List.lfoldl {α β : Type} (f : β → α → β) :
    β → List α → β
  | a, [] => a | a, x :: xs => List.lfoldl f (f a x) xs
@[noinline] private partial def _root_.List.lmap {α β : Type} (f : α → β) (xs : List α) : List β :=
  (xs.lfoldl (fun a x => f x :: a) []).reverse
@[noinline] private partial def _root_.List.lfilter {α : Type} (p : α → Bool) (xs : List α) :
    List α := (xs.lfoldl (fun a x => if p x then x :: a else a) []).reverse
@[noinline] private partial def _root_.List.lfilterMap {α β : Type} (f : α → Option β)
    (xs : List α) : List β :=
  (xs.lfoldl (fun a x => match f x with | some y => y :: a | none => a) []).reverse
@[noinline] private partial def _root_.List.lany {α : Type} (p : α → Bool) : List α → Bool
  | [] => false | x :: xs => if p x then true else List.lany p xs
@[noinline] private partial def _root_.List.lall {α : Type} (p : α → Bool) : List α → Bool
  | [] => true | x :: xs => if p x then List.lall p xs else false
@[noinline] private partial def _root_.List.lfind? {α : Type} (p : α → Bool) : List α → Option α
  | [] => none | x :: xs => if p x then some x else List.lfind? p xs
@[noinline] private partial def _root_.List.lflatMap {α β : Type} (f : α → List β) (xs : List α) :
    List β := (xs.lfoldl (fun a x => (f x).lfoldl (fun r y => y :: r) a) []).reverse
@[noinline] private partial def _root_.Array.lall {α : Type} (p : α → Bool) (a : Array α) : Bool :=
  go 0 where go (i : Nat) : Bool := if h : i < a.size then p a[i] && go (i + 1) else true
@[noinline] private partial def _root_.Array.lmap {α β : Type} (f : α → β) (a : Array α) :
    Array β := go 0 (Array.mkEmpty a.size) where
  go i acc := if h : i < a.size then go (i + 1) (acc.push (f a[i])) else acc
@[noinline] private partial def foldTB {α : Type} (f : α → Nat → List (Nat × Ty) → Tree → α) :
    α → TreeBlocks → α
  | a, .nil => a | a, .cons l ps b bs => foldTB f (f a l ps b) bs
@[noinline] private partial def allTB (p : Nat → List (Nat × Ty) → Tree → Bool) :
    TreeBlocks → Bool
  | .nil => true | .cons l ps b bs => p l ps b && allTB p bs
def mapRematVars (rematRoot : Trie Nat) (xs : List Nat) : List Nat :=
  dedup (xs.lmap fun x => rematRoot.getD x x)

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

/-- `true` when `I` lowers both scalar `load ty` and `store ty` at `.baseDisp r0 disp` in at most
`maxInsns` flag-preserving instructions (`1` = `I.supportsAddrDisp`, `2` = 1-insn scratch-offset
indexed `[rb, x16]` on AArch64). -/
def rematAddrDispOk (I : Isa) (ty : Ty) (disp : BitVec 64) (maxInsns : Nat := 1) : Bool :=
  I.supportsAddrDisp ty disp ||
  (Nat.ble 2 maxInsns && Nat.ble 2 I.frame.scratch.length &&
    match I.frame.allocatable with
    | r0 :: _ =>
      let d64 := Int64.ofBitVec disp
      let immStoreOk := match ty with
        | .bits 64 =>
          match I.gpr.store (.bits 64) (.imm 0x100000000#64) (.baseDisp r0 d64) with
          | some (_, flI) => flI == FlagMask.none
          | none => false
        | _ => true
      immStoreOk &&
      match I.gpr.load ty r0 (.baseDisp r0 d64), I.gpr.store ty (.gpr r0) (.baseDisp r0 d64) with
      | some (cl, flL), some (cs, flS) =>
        flL == FlagMask.none && flS == FlagMask.none &&
        Nat.ble cl.length maxInsns && Nat.ble cs.length maxInsns
      | _, _ => false
    | [] => false)
def rematAnyAddrDisp2Ok (I : Isa) (disp : BitVec 64) : Bool :=
  rematAddrDispOk I (.bits 64) disp 2 ||
  rematAddrDispOk I (.bits 32) disp 2 ||
  rematAddrDispOk I (.bits 16) disp 2 ||
  rematAddrDispOk I (.bits 8) disp 2 ||
  rematAddrDispOk I .bool disp 2

structure RematDef where
  x : Nat
  ip : Nat
  base : Nat
  disp : BitVec 64
  is1Insn : Bool := true

structure RematUse where
  ip : Nat
  dst? : Option Nat
  otherVars : List Nat
  isCmpEqImm : Bool
  isAdd64 : Bool
  isDirect : Bool
  isSlotOpOk : Bool
  isInPlaceGprOp : Bool := false
  isTerm : Bool
  isAddr : Bool
  addrTy? : Option Ty

structure RematScan where
  cands : List RematDef := []
  uses : Trie (List RematUse) := .empty
  bad : Trie Bool := .empty
  addrOnlyDisp : Trie (BitVec 64) := .empty
def addRematUse (u : Nat) (ru : RematUse) (st : RematScan) : RematScan :=
  { st with uses := st.uses.insert u (ru :: st.uses.getD u []) }
def markRematBad (xs : List Nat) (st : RematScan) : RematScan :=
  { st with bad := xs.lfoldl (fun b x => b.insert x true) st.bad }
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
def opIsInPlaceGprOp {ts : List Ty} (op : Op VNat ts) : Bool :=
  let { sig := _, code, args } := op
  match code, args with
  | .add (.bits _), (.var _, .var _, ())
  | .sub (.bits _), (.var _, .var _, ())
  | .and (.bits _), (.var _, .var _, ())
  | .or  (.bits _), (.var _, .var _, ())
  | .xor (.bits _), (.var _, .var _, ())
  | .cmp _ (.bits _) .bool _, (.var _, .var _, ()) => true
  | .mul (.bits n), (.var _, .var _, ()) => Nat.beq n 32 || Nat.beq n 64
  | _, _ => false
def opRematSlotOk (I : Isa) {ts : List Ty} (op : Op VNat ts) : Bool :=
  let { sig := _, code, args } := op
  match I.frame.allocatable.head?, code, args with
  | some r0, .cmp co (.bits 64) .bool _, (.var _, .var _, ()) =>
    I.supportsCmpMem i64 &&
    (I.gpr.cmpMem co 64 (.baseDisp I.frame.sp 0) (.gpr r0) (.gpr r0)).isSome &&
    (I.gpr.cmpMem co.swap 64 (.baseDisp I.frame.sp 0) (.gpr r0) (.gpr r0)).isSome
  | _, _, _ => false
private def markNonAddrIfAddrOnly (u : Nat) (st : RematScan) : RematScan :=
  if (st.addrOnlyDisp.find? u).isSome then markRematBad [u] st else st
private def checkAddrOnlyUse (I : Isa) (u : Nat) (t : Ty) (st : RematScan) : RematScan :=
  match st.addrOnlyDisp.find? u with
  | some d => if rematAddrDispOk I t d 2 then st else markRematBad [u] st
  | none => st
partial def scanRematTree (I : Isa) (elideIps : Trie Bool) (addrDeps rmwDeps : Trie (List Nat))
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
            { st with cands := ⟨nv0, ip, base, disp, true⟩ :: st.cands }
          else if rematAnyAddrDisp2Ok I disp then
            { st with
              cands := ⟨nv0, ip, base, disp, false⟩ :: st.cands
              addrOnlyDisp := st.addrOnlyDisp.insert nv0 disp }
          else st
        | _, _ => st
      let st1 :=
        if (addrDeps.find? ip).isSome then
          markRematBad (addrDeps.getD ip []) st0
        else
          let vs := dedup (opVarIds op)
          let allGpr := ts.lall (isGprTy I) && op.sig.lall (isGprTy I)
          if !allGpr || !Nat.beq ts.length 1 then
            markRematBad vs st0
          else
            let isDir := match ts, df? with
              | [.bits 64], some (.addImm64 _ d') => remat1InsnOk I d'
              | _, _ => false
            let isCmpEq := opIsCmpEqImm64 op
            let isAdd := opIsAdd64VV op
            let isSlOk := opRematSlotOk I op
            let isIpOk := opIsInPlaceGprOp op
            vs.lfoldl (fun s u =>
              let oth := vs.lfilter (!Nat.beq · u)
              let s1 := markNonAddrIfAddrOnly u s
              addRematUse u
                ⟨ip, some nv0, oth, isCmpEq, isAdd, isDir, isSlOk, isIpOk, false, false, none⟩
                s1) st0
      scanRematTree I elideIps addrDeps rmwDeps defs1 st1 k
  | .load _ ip _ t a k =>
    let st1 :=
      if elideIps.getD ip false || (addrDeps.find? ip).isSome then
        markRematBad (addrDeps.getD ip (argVarIds a)) st
      else match a with
        | .var u =>
          let s1 := checkAddrOnlyUse I u t st
          addRematUse u ⟨ip, none, [], false, false, false, false, false, false, true, some t⟩ s1
        | .imm _ => st
    scanRematTree I elideIps addrDeps rmwDeps defs st1 k
  | .store _ ip t v a k =>
    let st0 := markRematBad (argVarIds v) st
    let st1 :=
      if (rmwDeps.find? ip).isSome || (addrDeps.find? ip).isSome then
        markRematBad (storeVarIds addrDeps rmwDeps ip v a) st0
      else match a with
        | .var u =>
          let s1 := checkAddrOnlyUse I u t st0
          addRematUse u ⟨ip, none, [], false, false, false, false, false, false, true, some t⟩ s1
        | .imm _ => st0
    scanRematTree I elideIps addrDeps rmwDeps defs st1 k
  | .call _ ip _ _ _ _ args k =>
    let st1 := (dedup (tupVarIds args)).lfoldl (fun s u =>
      let s1 := markNonAddrIfAddrOnly u s
      addRematUse u ⟨ip, none, [], false, false, false, false, false, true, false, none⟩ s1) st
    scanRematTree I elideIps addrDeps rmwDeps defs st1 k
  | .jnz _ _ cx _ t e =>
    let st1 := scanRematTree I elideIps addrDeps rmwDeps defs (markRematBad [cx] st) t
    scanRematTree I elideIps addrDeps rmwDeps defs st1 e
  | .skip _ _ k => scanRematTree I elideIps addrDeps rmwDeps defs st k
  | .jump _ ip _ _ args | .ret _ ip _ args | .exit _ ip _ _ args =>
    (dedup (tupVarIds args)).lfoldl (fun s u =>
      let s1 := markNonAddrIfAddrOnly u s
      addRematUse u ⟨ip, none, [], false, false, false, false, false, true, false, none⟩ s1) st
  | .stop _ => st
  | .group _ bs k =>
    let st1 := foldTB (fun s _ _ b => scanRematTree I elideIps addrDeps rmwDeps defs s b) st bs
    scanRematTree I elideIps addrDeps rmwDeps defs st1 k
def scanRematBlocks (I : Isa) (elideIps : Trie Bool) (addrDeps rmwDeps : Trie (List Nat))
    (defs : Trie DefFact) (st : RematScan) (bs : TreeBlocks) : RematScan :=
  foldTB (fun s _ _ b => scanRematTree I elideIps addrDeps rmwDeps defs s b) st bs
def fillLiveRemat (lTrie : Trie (List Nat)) (addrDeps rmwDeps : Trie (List Nat))
    (rematRoot : Trie Nat) (t : Tree) : List Nat × Tree :=
  let (lv, _, t') := fillLiveAux lTrie addrDeps rmwDeps (mapRematVars rematRoot) t
  (lv, t')
def liveLabelsRemat (bs0 : List (Nat × List (Nat × Ty) × Tree))
    (addrDeps rmwDeps : Trie (List Nat)) (rematRoot : Trie Nat) : Trie (List Nat) :=
  liveLabelsWith bs0 addrDeps rmwDeps (mapRematVars rematRoot)

def isGprHome {C : Type} (hT : Trie (Home C)) (x : Nat) : Bool :=
  match hT.getD x .none with | .gpr _ => true | _ => false

def isSlotHomeT {C : Type} (hT : Trie (Home C)) (x : Nat) : Bool :=
  match hT.getD x .none with | .slot _ _ => true | _ => false

private def rematBkExtraCost (I : Isa) (cd : RematDef) (us : List RematUse) : Nat :=
  us.lfoldl (fun acc u =>
    if u.isAddr then
      match u.addrTy? with
      | some ty =>
        if I.supportsAddrDisp ty cd.disp then acc
        else if rematAddrDispOk I ty cd.disp 2 then acc + 1
        else acc + 100
      | none => acc + 100
    else if !cd.is1Insn then acc + 100
    else if u.isDirect || u.isTerm then acc
    else acc + 1) 0

def rematCandValid {I : Isa} (scan : RematScan) (hT : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (cd : RematDef) : Bool :=
  isGprHome hT cd.base && (bk.find? cd.base).isNone &&
  (scan.uses.getD cd.x []).lall fun u =>
    if u.isAddr then
      match u.addrTy? with | some ty => rematAddrDispOk I ty cd.disp 2 | none => false
    else if !cd.is1Insn then false
    else if u.isTerm || u.isDirect || u.isCmpEqImm || u.isAdd64 || u.otherVars.isEmpty then true
    else if u.isSlotOpOk && u.otherVars.lall (isSlotHomeT hT) then true
    else
      match u.dst? with
      | some d =>
        match hT.getD d .none with
        | .gpr rd =>
          u.otherVars.lall fun ov =>
            match hT.getD ov .none with
            | .gpr rov => !Nat.beq rov rd
            | .slot _ _ => u.isSlotOpOk
            | _ => false
        | _ => false
      | none => false

def rematCandValidArr {I : Isa} (scan : RematScan) (hArr : Array (Home I.Cond))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (cd : RematDef)
    (allowFlagDst : Bool := false) : Bool :=
  let isG (x : Nat) : Bool := match hArr.getD x .none with | .gpr _ => true | _ => false
  let isFl (x : Nat) : Bool := match hArr.getD x .none with | .flag _ => true | _ => false
  let isS (x : Nat) : Bool := match hArr.getD x .none with | .slot _ _ => true | _ => false
  isG cd.base && (bkArr.getD cd.base none).isNone &&
  (scan.uses.getD cd.x []).lall fun u =>
    if u.isAddr then
      match u.addrTy? with | some ty => rematAddrDispOk I ty cd.disp 2 | none => false
    else if !cd.is1Insn then false
    else if u.isTerm || u.isDirect || u.isCmpEqImm || u.isAdd64 || u.otherVars.isEmpty then true
    else if u.isSlotOpOk && u.otherVars.lall isS then true
    else if allowFlagDst then
      (match u.dst? with | some d => isG d || isFl d | none => false) &&
      u.otherVars.lall fun ov => isG ov || (u.isSlotOpOk && isS ov)
    else
      match u.dst? with
      | some d =>
        match hArr.getD d .none with
        | .gpr rd =>
          u.otherVars.lall fun ov =>
            match hArr.getD ov .none with
            | .gpr rov => !Nat.beq rov rd
            | .slot _ _ => u.isSlotOpOk
            | _ => false
        | _ => false
      | none => false

def selectRematCands {I : Isa} (scan : RematScan) (hT : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) : List RematDef :=
  let (sel, _) := scan.cands.reverse.lfoldl (fun (acc, chosen) cd =>
    let isSl := isSlotHomeT hT cd.x
    let hasBk := (bk.find? cd.x).isSome
    if !(isSl || hasBk) || scan.bad.getD cd.x false || Nat.beq cd.x cd.base ||
       !isGprHome hT cd.base || (bk.find? cd.base).isSome || chosen.getD cd.base false then
      (acc, chosen)
    else
      let us := scan.uses.getD cd.x []
      let bkOk := isSl || Nat.ble (rematBkExtraCost I cd us) (if cd.is1Insn then 1 else 2)
      let ok := !us.isEmpty && bkOk && us.lall fun u =>
        if u.isAddr then
          match u.addrTy? with | some ty => rematAddrDispOk I ty cd.disp 2 | none => false
        else if !cd.is1Insn then false
        else if u.isTerm then true
        else
          !(u.otherVars.lany fun ov => chosen.getD ov false) &&
          (u.isDirect || u.isCmpEqImm || u.isAdd64 || u.otherVars.isEmpty ||
            u.otherVars.lall fun ov => isGprHome hT ov || (u.isSlotOpOk && isSlotHomeT hT ov))
      if ok then (cd :: acc, chosen.insert cd.x true) else (acc, chosen))
    ([], (.empty : Trie Bool))
  sel.reverse

def selectRematCandsArr {I : Isa} (scan : RematScan) (hArr : Array (Home I.Cond))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) : List RematDef :=
  let isG (x : Nat) : Bool := match hArr.getD x .none with | .gpr _ => true | _ => false
  let isS (x : Nat) : Bool := match hArr.getD x .none with | .slot _ _ => true | _ => false
  let (sel, _) := scan.cands.reverse.lfoldl (fun (acc, chosen) cd =>
    let isSl := isS cd.x
    let hasBk := (bkArr.getD cd.x none).isSome
    if !(isSl || hasBk) || scan.bad.getD cd.x false || Nat.beq cd.x cd.base ||
       !isG cd.base || (bkArr.getD cd.base none).isSome || chosen.getD cd.base false then
      (acc, chosen)
    else
      let us := scan.uses.getD cd.x []
      let bkOk := isSl || Nat.ble (rematBkExtraCost I cd us) (if cd.is1Insn then 1 else 2)
      let ok := !us.isEmpty && bkOk && us.lall fun u =>
        if u.isAddr then
          match u.addrTy? with | some ty => rematAddrDispOk I ty cd.disp 2 | none => false
        else if !cd.is1Insn then false
        else if u.isTerm then true
        else
          !(u.otherVars.lany fun ov => chosen.getD ov false) &&
          (u.isDirect || u.isCmpEqImm || u.isAdd64 || u.otherVars.isEmpty ||
            u.otherVars.lall fun ov => isG ov || (u.isSlotOpOk && isS ov))
      if ok then (cd :: acc, chosen.insert cd.x true) else (acc, chosen))
    ([], (.empty : Trie Bool))
  sel.reverse

def emitSlotMetrics {I : Isa} (ipW : Trie Nat) (st : EmitSt I) (nip : Nat)
    (brW : Trie (Nat × Nat × Nat) := .empty) (jmpW : Trie Nat := .empty) : Nat × Nat :=
  (List.range nip).lfoldl (fun (wCost, rawCnt) ip =>
    match st.pre.find? ip with
    | none => (wCost, rawCnt)
    | some ps =>
      let n := ps.moves.lfoldl (fun k mv =>
        match mv with
        | .st .. | .vst .. | .ld .. | .vld .. => k + 1
        | _ => k) 0
      if Nat.beq n 0 then (wCost, rawCnt)
      else
        let w := (ipW.find? ip <|> (brW.find? ip).map (·.1) <|> jmpW.find? ip).getD 1
        (wCost + n * w, rawCnt + n)) (0, 0)

partial def emitSlotMetricsArr {I : Isa} (ipWArr : Array Nat)
    (preArr : Array (Option (PreStep I.Reg I.VReg I.Cond)))
    (brWArr : Array (Option (Nat × Nat × Nat)) := #[])
    (jmpWArr : Array Nat := #[]) : Nat × Nat :=
  let rec go (ip wCost rawCnt : Nat) : Nat × Nat :=
    if h : ip < preArr.size then
      match preArr[ip] with
      | none => go (ip + 1) wCost rawCnt
      | some ps =>
        let n := ps.moves.lfoldl (fun k mv =>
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

partial def rewriteRematAddrDeps (rematRoot : Trie Nat) (addrDeps : Trie (List Nat)) :
    Tree → Trie (List Nat)
  | .let_ _ ip _ _ op k =>
    let ops := addrDeps.getD ip (opVarIds op)
    let ad1 := if ops.lany fun u => (rematRoot.find? u).isSome then
        addrDeps.insert ip (mapRematVars rematRoot ops)
      else addrDeps
    rewriteRematAddrDeps rematRoot ad1 k
  | .load _ ip _ _ a k =>
    let ops := addrDeps.getD ip (argVarIds a)
    let ad1 := if ops.lany fun u => (rematRoot.find? u).isSome then
        addrDeps.insert ip (mapRematVars rematRoot ops)
      else addrDeps
    rewriteRematAddrDeps rematRoot ad1 k
  | .store _ ip _ _ a k =>
    let ops := addrDeps.getD ip (argVarIds a)
    let ad1 := if ops.lany fun u => (rematRoot.find? u).isSome then
        addrDeps.insert ip (mapRematVars rematRoot ops)
      else addrDeps
    rewriteRematAddrDeps rematRoot ad1 k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => rewriteRematAddrDeps rematRoot addrDeps k
  | .jnz _ _ _ _ t e =>
    rewriteRematAddrDeps rematRoot (rewriteRematAddrDeps rematRoot addrDeps t) e
  | .group _ bs k =>
    let ad1 := foldTB (fun a _ _ b => rewriteRematAddrDeps rematRoot a b) addrDeps bs
    rewriteRematAddrDeps rematRoot ad1 k
  | .jump .. | .ret .. | .exit .. | .stop _ => addrDeps

def rewriteRematAddrDepsB (rematRoot : Trie Nat) (addrDeps : Trie (List Nat))
    (bs : TreeBlocks) : Trie (List Nat) :=
  foldTB (fun a _ _ b => rewriteRematAddrDeps rematRoot a b) addrDeps bs

private def varOrPeerMem (base : Nat) (peers lv : List Nat) : Bool :=
  natMem base lv || (!peers.isEmpty && peers.lany (natMem · lv))

/-- `true` when `base` (or a same-register `zext` peer of `base`) is already live at every program
point where `x` is live. -/
partial def rematBaseCoversTree (x base : Nat) (peers : List Nat) : Tree → Bool
  | .let_ lv _ _ _ _ k | .load lv _ _ _ _ k | .store lv _ _ _ _ k
  | .call lv _ _ _ _ _ _ k | .skip lv _ k =>
    (!natMem x lv || varOrPeerMem base peers lv) && rematBaseCoversTree x base peers k
  | .jnz lv _ _ _ t e =>
    (!natMem x lv || varOrPeerMem base peers lv) &&
      rematBaseCoversTree x base peers t && rematBaseCoversTree x base peers e
  | .group _ bs k =>
    allTB (fun _ _ b => rematBaseCoversTree x base peers b) bs &&
      rematBaseCoversTree x base peers k
  | .jump lv _ _ _ _ | .ret lv _ _ _ | .exit lv _ _ _ _ =>
    !natMem x lv || varOrPeerMem base peers lv
  | .stop _ => true

def rematBaseCoversBlocks (x base : Nat) (peers : List Nat) : TreeBlocks → Bool :=
  allTB (fun _ _ b => rematBaseCoversTree x base peers b)

private def noRegConflict {C : Type} (hA : Array (Home C)) (base rb : Nat)
    (peers vs : List Nat) : Bool :=
  vs.lall fun y =>
    Nat.beq y base || (!peers.isEmpty && natMem y peers) ||
      match hA.getD y .none with | .gpr r => !Nat.beq r rb | _ => true

/-- `true` when no non-peer variable live alongside `base` (or defined while `base` stays live)
shares GPR `rb` in `hA`. -/
partial def rematRegConflictFreeTree {C : Type} (hA : Array (Home C)) (base rb : Nat)
    (peers : List Nat) : Tree → Bool
  | .let_ lv _ nv0 ts _ k =>
    let defs := match ts with | [_] => [nv0] | _ => (List.range ts.length).lmap (nv0 + ·)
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
    let defs := (List.range bs.length).lmap (nv0 + ·)
    (!natMem base lv || noRegConflict hA base rb peers lv) &&
    (!natMem base k.lv || noRegConflict hA base rb peers defs) &&
    rematRegConflictFreeTree hA base rb peers k
  | .jnz lv _ _ _ t e =>
    (!natMem base lv || noRegConflict hA base rb peers lv) &&
    rematRegConflictFreeTree hA base rb peers t && rematRegConflictFreeTree hA base rb peers e
  | .group _ bs k =>
    allTB (fun _ ps b =>
      let allV := ps.lmap Prod.fst ++ b.lv
      (!natMem base allV || noRegConflict hA base rb peers allV) &&
        rematRegConflictFreeTree hA base rb peers b) bs &&
      rematRegConflictFreeTree hA base rb peers k
  | .jump lv _ _ _ _ | .ret lv _ _ _ | .exit lv _ _ _ _ =>
    !natMem base lv || noRegConflict hA base rb peers lv
  | .stop _ => true

def rematRegConflictFreeBlocks {C : Type} (hA : Array (Home C)) (base rb : Nat)
    (peers : List Nat) : TreeBlocks → Bool :=
  allTB fun _ ps b =>
    let allV := ps.lmap Prod.fst ++ b.lv
    (!natMem base allV || noRegConflict hA base rb peers allV) &&
      rematRegConflictFreeTree hA base rb peers b

private def gprPressurePointOk {C : Type} (hA : Array (Home C)) (banksArr : Array Bank)
    (cap : Nat) (lv ops : List Nat) : Bool :=
  let (mask, extra) := lv.lfoldl (fun (m, e) y =>
    match hA.getD y .none with
    | .gpr r => if r < 64 then (m ||| regBit r, e) else (m, e + 1)
    | _ => (m, e)) (0, 0)
  let need := ops.lfoldl (fun n u =>
    if (banksArr.getD u .gpr).isVec then n
    else match hA.getD u .none with | .gpr _ | .flag _ => n | _ => n + 1) 0
  Nat.ble (popcount64 mask + extra + need) cap

/-- `true` when extending caller-saved `base` leaves every program point where `base` is live
within the function's GPR budget `cap`. -/
partial def rematCallerPressureOkTree {C : Type} (hA : Array (Home C)) (banksArr : Array Bank)
    (addrDeps rmwDeps : Trie (List Nat)) (base cap : Nat) : Tree → Bool
  | .let_ lv ip nv0 ts op k =>
    let ops := addrDeps.getD ip (opVarIds op)
    let defs := match ts with | [_] => [nv0] | _ => (List.range ts.length).lmap (nv0 + ·)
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
    allTB (fun _ _ b => rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap b) bs &&
      rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap k
  | .jump .. | .ret .. | .exit .. | .stop _ => true

def rematCallerPressureOkBlocks {C : Type} (hA : Array (Home C)) (banksArr : Array Bank)
    (addrDeps rmwDeps : Trie (List Nat)) (base cap : Nat) : TreeBlocks → Bool :=
  allTB (fun _ _ b => rematCallerPressureOkTree hA banksArr addrDeps rmwDeps base cap b)

/-- `zext` peers of `base` sharing the same unbacked GPR home `rb`. -/
def rematSameRegPeers {C B : Type} (zextEdges : List (Nat × Nat)) (hArr : Array (Home C))
    (bkArr : Array (Option B)) (base rb : Nat) : List Nat :=
  dedup (zextEdges.lfilterMap fun (u, v) =>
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
    !(tBlocks.lany fun (l, _, _) => natMem cd.base (forceEv.getD l [])) &&
    (scan.uses.getD cd.x []).lall fun u =>
      if u.isAddr then true
      else if !cd.is1Insn then false
      else
        let dropBad := match u.dst? with
          | some d => !u.isCmpEqImm &&
              (match hArr.getD d .none with | .flag _ => true | _ => false)
          | none => false
        let inPlaceGprOk := u.isInPlaceGprOp &&
          match u.dst? with
          | some d =>
            match hArr.getD d .none with
            | .gpr rd =>
              u.otherVars.lall fun ov =>
                match hArr.getD ov .none with | .gpr rov => !Nat.beq rov rd | _ => false
            | _ => false
          | none => false
        !dropBad && (u.isTerm || u.isDirect || u.isCmpEqImm || u.isAdd64 ||
          u.otherVars.isEmpty || inPlaceGprOk)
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

/-- Return `true` when an emitted `PreStep` defines GPR `rd`. -/
def preWritesGpr {R V C : Type} [BEq R] (ps? : Option (PreStep R V C)) (rd : R) : Bool :=
  match ps? with
  | none => false
  | some ps => ps.moves.lany fun
    | .mov d _ | .movi d _ | .ld d _ | .setcc d _ => d == rd
    | _ => false

/-- Return `ip`s from `distinctOps` where emitted locations fail to keep `dst` and all
required sources in distinct GPRs. -/
def distinctBadIps (I : Isa) (gReg : Trie I.Reg) (hArr : Array (Home I.Cond))
    (out : FastEmitOut I) (rematRoot : Trie Nat) (distinctOps : Trie (Nat × List Nat))
    (fnParamIds : List Nat) (bparamsTrie : Trie (List Nat)) : List Nat :=
  let gOf (r : Nat) := gReg.getD r I.frame.sp
  let paramSet := fnParamIds.lfoldl (fun (s : Std.HashSet Nat) x => s.insert x) {}
  let bpLocs : Std.HashMap Nat I.Loc :=
    foldTrie bparamsTrie 0 1 {} fun m l ps =>
      match out.entArr.getD l none with
      | some en => (ps.zip en.ploc).lfoldl (fun m (p, loc) => m.insert p loc) m
      | none => m
  foldTrie distinctOps 0 1 [] fun bad ip (nv0, srcs) =>
    let ok : Bool := match out.destArr.getD nv0 none with
      | some (.gpr rd) =>
        !(preWritesGpr (out.preArr.getD ip none) rd) &&
        srcs.lall fun s =>
          (rematRoot.find? s).isNone &&
          match hArr.getD s .none with
          | .gpr rs =>
            let grs := gOf rs
            grs != rd &&
            (paramSet.contains s ||
              bpLocs.get? s == some (.gpr grs) ||
              out.destArr.getD s none == some (.gpr grs))
          | _ => false
      | _ => false
    if ok then bad else ip :: bad

/-- Collect `.flag`-colored compare destinations consuming a rematerialized `cur` variable at `ip`
where local block GPR pressure cannot guarantee a free temp register in
`(allocatable ++ usedCs) \ scratch` for `RegaRemat.rematTempCands`. -/
partial def rematNeedDropVars (I : Isa) (gReg : Trie I.Reg) (scan : RematScan) (cur : List RematDef)
    (out : FastEmitOut I) (t : Tree) : List Nat :=
  let addR (rs : List I.Reg) (r : I.Reg) : List I.Reg := if rs.contains r then rs else r :: rs
  let addN (xs : List Nat) (x : Nat) : List Nat := if xs.contains x then xs else x :: xs
  let savedRegs := out.usedCs.lmap fun r => gReg.getD r I.frame.sp
  let pool := (I.frame.allocatable ++ savedRegs).lfoldl
    (fun acc r => if I.frame.scratch.contains r || acc.contains r then acc else r :: acc) []
  let (remIpVars, remCmpIps) := cur.lfoldl (fun (m, cs) cd =>
    (scan.uses.getD cd.x []).lfoldl (fun (m, cs) u =>
      let m' := m.insert u.ip (addN (m.getD u.ip []) cd.x)
      let cs' := if !u.isAddr && !u.isTerm && !u.isCmpEqImm && u.dst?.isSome then
        cs.insert u.ip else cs
      (m', cs')) (m, cs)) (({} : Std.HashMap Nat (List Nat)), ({} : Std.HashSet Nat))
  let addPre (rs : List I.Reg) (ip : Nat) : List I.Reg :=
    match out.preArr.getD ip none with
    | none => rs
    | some ps => ps.moves.lfoldl (fun a m => match m with
      | .mov d s => addR (addR a d) s
      | .movi d _ | .ld d _ | .setcc d _ => addR a d
      | .st _ s => addR a s
      | _ => a) rs
  let rec addDest (rs : List I.Reg) (nv0 : Nat) : Nat → List I.Reg
    | 0 => rs
    | n + 1 =>
      let rs' := match out.destArr.getD (nv0 + n) none with
        | some (.gpr r) => addR rs r
        | _ => rs
      addDest rs' nv0 n
  let entryRegs (l : Nat) : List I.Reg :=
    match out.entArr.getD l none with
    | none => []
    | some en =>
      let a := en.live.lfoldl
        (fun acc (_, loc) => match loc with | .gpr r => addR acc r | _ => acc) []
      en.ploc.lfoldl (fun acc loc => match loc with | .gpr r => addR acc r | _ => acc) a
  let rec walk (rs : List I.Reg) (rems : List Nat) (bad : List Nat) : Tree → List Nat
    | .let_ _ ip nv0 ts _ k =>
      let rs1 := addPre rs ip
      let usedHere := remIpVars.getD ip []
      let rems' := (usedHere.lfilter (!rems.contains ·)).lfoldl addN rems
      let isFlagDst := match out.destArr.getD nv0 none with
        | some (.flag _) => true | _ => false
      let poolFree := (pool.lfilter (!rs1.contains ·)).length
      let bad' := if remCmpIps.contains ip && isFlagDst &&
          !Nat.ble (rems.length + usedHere.length) poolFree then addN bad nv0 else bad
      walk (addDest rs1 nv0 ts.length) rems' bad' k
    | .load _ ip nv0 _ _ k =>
      let rems' := (remIpVars.getD ip []).lfoldl addN rems
      walk (addDest (addPre rs ip) nv0 1) rems' bad k
    | .store _ ip _ _ _ k =>
      let rems' := (remIpVars.getD ip []).lfoldl addN rems
      walk (addPre rs ip) rems' bad k
    | .skip _ _ k => walk rs rems bad k
    | .call _ ip nv0 _ bs _ _ k =>
      let rs1 := addPre rs ip
      let rs2 := (rs1.lfilter (savedRegs.contains ·)) ++ I.frame.retRegs
      let rems' := ((remIpVars.getD ip []).lfoldl addN rems).take savedRegs.length
      walk (addDest rs2 nv0 bs.length) rems' bad k
    | .jnz _ ip _ _ t e =>
      let rs1 := addPre rs ip
      let rems' := (remIpVars.getD ip []).lfoldl addN rems
      walk rs1 rems' (walk rs1 rems' bad t) e
    | .group _ bs k =>
      foldTB (fun bAcc l _ b => walk (entryRegs l) [] bAcc b) (walk rs rems bad k) bs
    | _ => bad
  walk I.frame.argRegs [] [] t

/-- Collect non-addr/non-term multi-var remat op `ip`s and non-`cmpEqImm` destination vars
whose `.flag` homes normally drop unless free non-scratch GPRs cover `cur`. -/
def rematPassPrep (scan : RematScan) (cur : List RematDef) : Trie Bool × List Nat :=
  cur.lfoldl (fun (oi, df) cd =>
    (scan.uses.getD cd.x []).lfoldl (fun (oi, df) u =>
      if u.isAddr || u.isTerm then (oi, df)
      else
        let oi' := if !u.isDirect && !u.isCmpEqImm && !u.isAdd64 && !u.otherVars.isEmpty then
          oi.insert u.ip true else oi
        let df' := if !u.isCmpEqImm then
          match u.dst? with | some d => d :: df | none => df else df
        (oi', df')) (oi, df)) (.empty, [])

/-! ## Shared Array/Tree Utilities, Block-Entry GPR Fitting, and Sink/Pair Helpers -/

def unionFast (a b : List Nat) : List Nat :=
  if a.length ≤ 4 || b.length ≤ 4 then union a b
  else Id.run do
    let mut s := hashSetOfList b
    let mut pre : List Nat := []
    for x in a do
      if !s.contains x then
        s := s.insert x
        pre := x :: pre
    pre.reverseAux b

partial def fitBlockGprsArr {I : Isa} (c : Ctx I) (nv : Nat) (banksArr : Array Bank)
    (wArr : Array Nat) (lTrieArr bparamsArr : Array (List Nat))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (usedCs : List Nat) (nslots0 : Nat)
    (homeArr0 : Array (Home I.Cond)) (fe0 : Trie (List Nat))
    (t : Tree) (tBlocks : List (Nat × List (Nat × Ty) × Tree)) :
    Array (Home I.Cond) × Trie (List Nat) × Nat :=
  let cap := c.nGpr + c.csIds.length
  let badArr := scanSlotPlocBadFastGo c homeArr0 bkArr lTrieArr bparamsArr usedCs
    (Array.replicate nv false) t
  let pickMin (xs : List Nat) : Option Nat := xs.lfoldl (fun b x => match b with
    | some y => if Nat.blt (wArr.getD x 0) (wArr.getD y 0) then some x else b
    | none => some x) none
  let rec fix (hArr : Array (Home I.Cond)) (fe : Trie (List Nat)) (ns : Nat) :
      List (Nat × List (Nat × Ty) × Tree) → Array (Home I.Cond) × Trie (List Nat) × Nat
    | [] => (hArr, fe, ns)
    | (l, ps, _) :: rest =>
      let lv := lTrieArr.getD l []
      let pvars := ps.lmap Prod.fst
      let pvarSet := hashSetOfList pvars
      let needPloc := countPlocGprsArr (I := I) banksArr hArr
        (fun p => !badArr.getD p false) ps
      let rec dropVars (hArr : Array (Home I.Cond)) (fe : Trie (List Nat)) (ns : Nat) :
          Nat → Array (Home I.Cond) × Trie (List Nat) × Nat
        | 0 => (hArr, fe, ns)
        | fuel + 1 =>
          let evL := fe.getD l []
          let lvAct :=
            if evL.isEmpty then lv
            else
              let evS := hashSetOfList evL
              lv.lfilter (!evS.contains ·)
          let gprCnts : Std.HashMap Nat Nat :=
            (gprHomesArr hArr lvAct ++ gprHomesArr hArr pvars).lfoldl
              (fun m r => m.insert r (m.getD r 0 + 1)) {}
          if Nat.ble (gprCnts.size + needPloc) cap then (hArr, fe, ns)
          else
            let cands := lvAct.lfilter fun x =>
              !pvarSet.contains x && match hArr.getD x .none with
                | .gpr rx => Nat.beq (gprCnts.getD rx 0) 1
                | _ => false
            match pickMin (cands.lfilter fun x => (bkArr.getD x none).isSome) with
            | some x => dropVars hArr (triePush fe l x) ns fuel
            | none =>
              match pickMin (cands.lfilter fun x => (bkArr.getD x none).isNone) with
              | some x => dropVars (setArr hArr x (.slot ns .w64)) fe (ns + 1) fuel
              | none =>
                let hasP (r : Nat) := pvars.lany fun p =>
                  match hArr.getD p .none with | .gpr rp => Nat.beq rp r | _ => false
                let sharedCands := lvAct.lfilter fun x => !pvarSet.contains x &&
                  match hArr.getD x .none with | .gpr rx => !hasP rx | _ => false
                match pickMin sharedCands with
                | none => (hArr, fe, ns)
                | some x0 =>
                  let rx := match hArr.getD x0 .none with | .gpr r => r | _ => 0
                  let grp := lvAct.lfilter fun y =>
                    !pvarSet.contains y && match hArr.getD y .none with
                      | .gpr ry => Nat.beq ry rx | _ => false
                  let (hArr1, fe1, ns1) := grp.lfoldl (fun (ha, ff, nn) y =>
                    if (bkArr.getD y none).isSome then (ha, triePush ff l y, nn)
                    else (setArr ha y (.slot nn .w64), ff, nn + 1)) (hArr, fe, ns)
                  dropVars hArr1 fe1 ns1 fuel
      let (hArr', fe', ns') := dropVars hArr fe ns (lv.length + 1)
      let evL := fe'.getD l []
      let lvAct := if evL.isEmpty then lv else
        let evS := hashSetOfList evL; lv.lfilter (!evS.contains ·)
      let gUsed := (dedup (gprHomesArr hArr' (lvAct ++ pvars))).length
      let need2 := countPlocGprsArr (I := I) banksArr hArr'
        (fun p => !badArr.getD p false) ps
      let (hArr'', ns'', _) := ps.lfoldl (fun (ha, nn, rem) (p, _) =>
        if Nat.ble rem cap then (ha, nn, rem)
        else match ha.getD p .none with
          | .slot _ .w64 =>
            if !(banksArr.getD p .gpr).isVec && badArr.getD p false then
              (setArr ha p (.slot nn .w64), nn + 1, rem - 1)
            else (ha, nn, rem)
          | .none =>
            if !(banksArr.getD p .gpr).isVec then (setArr ha p (.slot nn .w64), nn + 1, rem - 1)
            else (ha, nn, rem)
          | _ => (ha, nn, rem)) (hArr', ns', gUsed + need2)
      fix hArr'' fe' ns'' rest
  fix homeArr0 fe0 nslots0 tBlocks

def fitBlockGprsFast {I : Isa} (c : Ctx I) (nv nl : Nat) (banksArr : Array Bank)
    (wTrie : Trie Nat) (bk : Trie (Nat × SlotWidth × Bool)) (usedCs : List Nat)
    (nslots0 : Nat) (home0 : Trie (Home I.Cond)) (fe0 : Trie (List Nat))
    (t : Tree) (tBlocks : List (Nat × List (Nat × Ty) × Tree)) :
    Trie (Home I.Cond) × Trie (List Nat) × Nat :=
  let (hArr, fe, ns) := fitBlockGprsArr c nv banksArr (trieToArrD nv 0 wTrie)
    (trieToArrD nl [] c.lTrie) (trieToArrD nl [] c.bparams) (trieToOptArr nv bk) usedCs
    nslots0 (trieToArrD nv .none home0) fe0 t tBlocks
  (homeArrToTrie hArr, fe, ns)

/-- Number of distinct GPRs statically homed at entry to block `l` (`liveL` plus `ps`). -/
private def blockUsedGpr {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (l : Nat) (ps : List (Nat × Ty)) : Nat :=
  let evL := c.forceEv.getD l []
  let lv := (c.lTrie.getD l []).lfilter (!natMem · evL)
  (dedup (gprHomes home (lv ++ ps.lmap Prod.fst))).length

private def blockUsedVec {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (l : Nat) (ps : List (Nat × Ty)) : Nat :=
  let evL := c.forceEv.getD l []
  let lv := (c.lTrie.getD l []).lfilter (!natMem · evL)
  (dedup (vecHomes home (lv ++ ps.lmap Prod.fst))).length

/-- Number of block parameters `ps` needing a fresh GPR in `pickPlocs`, given `useSlot p` (whether
`.slot _ .w64` keeps its slot directly). -/
def countPlocGprs {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (useSlot : Nat → Bool) (ps : List (Nat × Ty)) : Nat :=
  ps.lfoldl (fun n (p, _) =>
    if (c.banks.getD p .gpr).isVec then n
    else match home.getD p .none with
      | .flag _ | .gpr _ | .vec _ => n
      | .slot _ .w64 => if useSlot p then n else n + 1
      | _ => n + 1) 0

def countPlocVecs {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (useSlot : Nat → Bool) (ps : List (Nat × Ty)) : Nat :=
  ps.lfoldl (fun n (p, _) =>
    if !(c.banks.getD p .gpr).isVec then n
    else match home.getD p .none with
      | .flag _ | .gpr _ | .vec _ => n
      | .slot _ w => if isDirectSlotWidth w && useSlot p then n else n + 1
      | _ => n + 1) 0

/-- Enforce `usedG + needPloc <= nGpr + csIds.length` at every block entry by forcing
lowest-weight `bk` live-ins into `forceEv` or demoting lowest-weight non-param GPR live-ins
to fresh slots when spilled parameters cannot use slot-direct `ploc`. -/
def fitBlockGprs {I : Isa} (c : Ctx I) (wTrie : Trie Nat) (bk : Trie (Nat × SlotWidth × Bool))
    (usedCs : List Nat) (nslots0 : Nat) (home0 : Trie (Home I.Cond)) (fe0 : Trie (List Nat))
    (t : Tree) (tBlocks : List (Nat × List (Nat × Ty) × Tree) := t.blocks) :
    Trie (Home I.Cond) × Trie (List Nat) × Nat :=
  let bumpK {α : Type} (tr : Trie α) (m : Nat) : Nat :=
    foldTrie tr 0 1 m fun a k _ => max a (k + 1)
  let bumpV (tr : Trie (List Nat)) (m : Nat) : Nat :=
    foldTrie tr 0 1 m fun a _ xs => xs.lfoldl (fun b x => max b (x + 1)) a
  let nv0 := bumpV c.lTrie (bumpV c.bparams
    (bumpK home0 (bumpK bk (bumpK wTrie (bumpK c.banks 0)))))
  let nl0 := bumpK c.lTrie (bumpK c.bparams 0)
  let (nv, nl) := tBlocks.lfoldl (fun (mv, ml) (l, ps, _) =>
    (ps.lfoldl (fun b (p, _) => max b (p + 1)) mv, max ml (l + 1))) (nv0, nl0)
  fitBlockGprsFast c nv nl (trieToArrD nv .gpr c.banks) wTrie bk usedCs nslots0 home0 fe0 t
    tBlocks

/-- Determine which slot-homed GPR and `.w64`/`.w128`/`.w256` vector block parameters can safely use
`.slot s w` directly as their `Entry.ploc` (avoiding jump-edge reload + block-entry store
round-trips). -/
partial def slotPlocMap {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (usedCs : List Nat) (defWT : Trie Nat) (t : Tree)
    (tBlocks : List (Nat × List (Nat × Ty) × Tree) := t.blocks) :
    Trie Bool :=
  let bad := scanSlotPlocBad c home bk usedCs .empty t
  let ident := if c.cfg.joinGuard then scanSlotIdent c.bparams home .empty t else .empty
  let cap := c.nGpr + c.csIds.length
  let vCap := c.nVec
  let rec markOk (ok : Trie Bool) : List (Nat × List (Nat × Ty) × Tree) → Trie Bool
    | [] => ok
    | (l, ps, b) :: rest =>
      let usedG := blockUsedGpr c home l ps
      let fixedNeed := countPlocGprs c home (fun p => !bad.getD p false) ps
      let usedV := blockUsedVec c home l ps
      let fixedNeedV := countPlocVecs c home (fun p => !bad.getD p false) ps
      let (ok', _, _) := ps.lfoldl (fun (o, remG, remV) (p, _) =>
        if (c.banks.getD p .gpr).isVec then
          match home.getD p .none with
          | .slot _ w =>
            if !isDirectSlotWidth w || bad.getD p false then (o, remG, remV)
            else
              let wB := defWT.getD p baseMult
              let hot := c.cfg.joinGuard && !ident.getD p false &&
                Nat.ble wB (2 * firstUseW c p wB b)
              if hot && Nat.ble 1 remV then (o, remG, remV - 1)
              else (o.insert p true, remG, remV)
          | _ => (o, remG, remV)
        else
          match home.getD p .none with
          | .slot _ .w64 =>
            if bad.getD p false then (o, remG, remV)
            else
              let wB := defWT.getD p baseMult
              let hot := c.cfg.joinGuard && !ident.getD p false &&
                Nat.ble wB (2 * firstUseW c p wB b)
              if hot && Nat.ble 1 remG then (o, remG - 1, remV)
              else (o.insert p true, remG, remV)
          | _ => (o, remG, remV)) (ok, cap - (usedG + fixedNeed), vCap - (usedV + fixedNeedV))
      markOk ok' rest
  markOk .empty tBlocks

/-- Register entries for spilled live-ins (`cfg.regEntry`): from the `(label, var, reg,
deferred, weight)` records of an optimistic emission pass, let block `l` take slot-homed `x` in
register `r` when the predecessors mostly hold it there. -/
def pickRegIn {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond)) (usedCs : List Nat)
    (slotOk : Trie Bool) (cin : List (Nat × Nat × Nat × Bool × Nat))
    (blocks : List (Nat × List (Nat × Ty) × Tree)) : Trie (List (Nat × Nat × Bool)) :=
  let gprBudget := c.nGpr + usedCs.length
  let cinByLbl : Std.HashMap Nat (List (Nat × Nat × Bool × Nat)) :=
    cin.reverse.lfoldl (fun m (l, x, r, d, w) => m.insert l ((x, r, d, w) :: m.getD l [])) {}
  let rin0 := blocks.lfoldl (fun acc (l, ps, body) =>
    let es := cinByLbl.getD l []
    if es.isEmpty then acc
    else
      let wj := c.inW.getD l 0
      let busy0 := dedup (gprHomes home (c.lTrie.getD l [] ++ ps.lmap Prod.fst))
      let needPloc := countPlocGprs c home (fun p => slotOk.getD p false) ps
      let byVar : Std.HashMap Nat (List (Nat × Bool × Nat)) :=
        es.reverse.lfoldl (fun m (x, r, d, w) => m.insert x ((r, d, w) :: m.getD x [])) {}
      let (sel, _) := (dedup (es.lmap Prod.fst)).lfoldl (fun (sel, busy) x =>
        if !Nat.blt (busy.length + needPloc) gprBudget then (sel, busy)
        else
          let ex := byVar.getD x []
          let (rWeights, wd) := ex.lfoldl (fun (rw, dSum) (r, d, w) =>
            (rw.insert r (rw.getD r 0 + w), if d then dSum + w else dSum))
            (({} : Std.HashMap Nat Nat), 0)
          let regs := (dedup (ex.lmap Prod.fst)).lfilter fun r =>
            !natMem r busy && (Nat.ble (r + 1) c.nGpr || natMem r usedCs)
          let best := regs.lfoldl (fun (b : Option (Nat × Nat)) r =>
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
                (c.lTrie.getD l []).lany fun y =>
                  !Nat.beq y x && match home.getD y .none with
                    | .slot sy _ => Nat.beq sx sy | _ => false
              | _ => false
            if !sharedSlot && Nat.ble 1 wd && Nat.blt costR costS && Nat.ble costR costSR then
              ((x, r, false) :: sel, r :: busy)
            else if Nat.blt costSR costS then ((x, r, true) :: sel, r :: busy)
            else (sel, busy)) ([], busy0)
      if sel.isEmpty then acc else acc.insert l sel) .empty
  let needMap : Std.HashMap Nat Nat := blocks.lfoldl (fun m (l, ps, _) =>
    m.insert l (countPlocGprs c home (fun p => slotOk.getD p false) ps)) {}
  addLoopRegIn c home usedCs (fun b => needMap.getD b 0) blocks rin0

structure FastEmitSt (I : Isa) where
  destArr : Array (Option I.Loc)
  preArr : Array (Option (PreStep I.Reg I.VReg I.Cond))
  entArr : Array (Option (Entry I.Reg I.VReg I.Cond))
  variantArr : Array (Option VariantHint)
  usedCs : List Nat := []
  cin : List (Nat × Nat × Nat × Bool × Nat) := []
  evArr : List (Nat × Nat × Bool × Bool × Nat) := []
  latchArr : List (Nat × Nat × Nat) := []
  jumpTempForbs : List (Nat × List (Nat × Nat)) := []

def isSlotHomeArr {C : Type} (homeArr : Array (Home C)) (x : Nat) : Bool :=
  match homeArr.getD x .none with | .slot _ _ => true | _ => false

def evalSinkMap (m : Std.HashMap Nat (Bool × Nat)) (w : Nat) : Std.HashMap Nat Nat :=
  m.fold (fun acc x (isSc, v) =>
    let cost := if isSc then v * w else v
    if cost == 0 then acc else acc.insert x cost)
    (Std.HashMap.emptyWithCapacity m.size)

partial def computeSinkTree {I : Isa} (brW : Array (Option (Nat × Nat × Nat)))
    (homeArr : Array (Home I.Cond)) (lTrieArr : Array (List Nat))
    (regInArr : Array (List (Nat × Nat × Bool))) (needJnz : Bool := true) (arm : Bool := false)
    (skipJmp? : Option Nat := none) :
    Tree → Std.HashMap Nat (Std.HashMap Nat Nat × Std.HashMap Nat Nat) →
    Std.HashMap Nat (Bool × Nat) ×
      Std.HashMap Nat (Std.HashMap Nat Nat × Std.HashMap Nat Nat)
  | .let_ _ _ _ _ _ k, jMap | .load _ _ _ _ _ k, jMap | .store _ _ _ _ _ k, jMap
  | .skip _ _ k, jMap =>
    computeSinkTree brW homeArr lTrieArr regInArr needJnz false skipJmp? k jMap
  | .call _ _ _ _ _ _ _ k, jMap =>
    let jMap1 :=
      if needJnz then (computeSinkTree brW homeArr lTrieArr regInArr true false skipJmp? k jMap).2
      else jMap
    let m := k.lv.lfoldl (fun acc x =>
      if isSlotHomeArr homeArr x then acc.insert x (true, 1) else acc)
      (Std.HashMap.emptyWithCapacity 16)
    (m, jMap1)
  | .jnz _ ip _ _ t e, jMap =>
    let (tm, jMap1) := computeSinkTree brW homeArr lTrieArr regInArr needJnz true skipJmp? t jMap
    let (em, jMap2) := computeSinkTree brW homeArr lTrieArr regInArr needJnz true skipJmp? e jMap1
    match brW.getD ip none with
    | some (m, mT, mE) =>
      let tC := evalSinkMap tm mT
      let eC := evalSinkMap em mE
      let jMap3 := if needJnz then jMap2.insert ip (tC, eC) else jMap2
      let comb := tC.fold (fun acc x c1 => acc.insert x (false, min m c1))
        (Std.HashMap.emptyWithCapacity (tC.size + eC.size))
      let comb2 := eC.fold (fun acc x c2 =>
        let prev := match acc.get? x with | some (_, c1) => c1 | none => 0
        acc.insert x (false, min m (prev + c2))) comb
      (comb2, jMap3)
    | none => ({}, jMap2)
  | .jump _ _ j _ _, jMap =>
    if skipJmp? == some j then ({}, jMap)
    else
      let rin := regInArr.getD j []
      let lvJ := lTrieArr.getD j []
      let sc := if arm then 2 else 1
      let m := lvJ.lfoldl (fun acc x =>
        if isSlotHomeArr homeArr x && !(rin.lany fun (y, _, inS) => Nat.beq y x && !inS) then
          acc.insert x (true, sc)
        else acc) (Std.HashMap.emptyWithCapacity 16)
      (m, jMap)
  | .group _ _ k, jMap => computeSinkTree brW homeArr lTrieArr regInArr needJnz arm skipJmp? k jMap
  | _, jMap => ({}, jMap)

def precomputeSinkMaps {I : Isa} (brW : Array (Option (Nat × Nat × Nat)))
    (homeArr : Array (Home I.Cond)) (lTrieArr : Array (List Nat))
    (regInArr : Array (List (Nat × Nat × Bool))) (inWArr : Array Nat) (t : Tree)
    (tBlocks : List (Nat × List (Nat × Ty) × Tree)) (needJnz : Bool := true) :
    Std.HashMap Nat (Std.HashMap Nat Nat × Std.HashMap Nat Nat) ×
      Std.HashMap Nat (Std.HashMap Nat Nat) :=
  let (_, jMap0) :=
    if needJnz then computeSinkTree brW homeArr lTrieArr regInArr true false none t {}
    else ({}, {})
  tBlocks.lfoldl (fun (jm, bm) (l, _, body) =>
    let (m, jm1) := computeSinkTree brW homeArr lTrieArr regInArr needJnz false none body jm
    let bm1 := bm.insert l (evalSinkMap m (inWArr.getD l 0))
    (if needJnz then jm1 else {}, bm1)) (jMap0, {})

/-- Bijective `.w64` stack-slot renumbering on wide targets (`nGpr >= 12`) to place co-stored and
co-reloaded slots into chain-ordered adjacent pairs `(k, k + 1)` for AArch64 `STP`/`LDP`. -/
partial def pairW64SlotsFast {I : Isa} (used : Nat) (t : Tree)
    (tBlocks : List (Nat × List (Nat × Ty) × Tree)) (stF : FastEmitSt I) : FastEmitSt I :=
  if !Nat.ble 2 used || !Nat.ble used 64 then stF
  else
    let allW64Pre := stF.preArr.lall fun
      | none => true
      | some ps => ps.moves.lall fun | .vld .. | .vst .. => false | _ => true
    let locW64 : I.Loc → Bool
      | .slot _ w => slotWidthEq w .w64
      | _ => true
    let allW64Ent := stF.entArr.lall fun
      | none => true
      | some en => en.live.lall (fun (_, loc) => locW64 loc) && en.ploc.lall locW64
    let allW64Dst := stF.destArr.lall fun | none => true | some loc => locW64 loc
    if !(allW64Pre && allW64Ent && allW64Dst) then stF
    else Id.run do
      let mut pairW : Array Nat := Array.replicate (used * used) 0
      let addPair (pw : Array Nat) (a b w : Nat) : Array Nat :=
        if a < used && b < used && !Nat.beq a b then
          let lo := min a b; let hi := max a b; let idx := lo * used + hi
          pw.set! idx (pw[idx]! + w)
        else pw
      let addClique (pw0 : Array Nat) (ss : List Nat) (w : Nat) : Array Nat :=
        let rec go (pw : Array Nat) : List Nat → Array Nat
          | [] => pw
          | s :: rest => go (rest.lfoldl (fun p s2 => addPair p s s2 w) pw) rest
        go pw0 ss
      for ps? in stF.preArr do
        if let some ps := ps? then
          let sts := ps.moves.lfilterMap fun | .st s _ => some s | _ => none
          let lds := ps.moves.lfilterMap fun | .ld _ s => some s | _ => none
          if sts.length ≤ 3 then pairW := addClique pairW sts (if sts.length ≤ 2 then 240 else 120)
          if lds.length ≤ 3 then pairW := addClique pairW lds (if lds.length ≤ 2 then 240 else 120)
      for en? in stF.entArr do
        if let some en := en? then
          let duals := en.live.lfilterMap fun (sa, loc) =>
            match loc with
            | .slot s .w64 =>
              if en.live.lany (fun (sa2, l2) =>
                  symArgEq sa sa2 && match l2 with | .gpr _ => true | _ => false) then some s
              else none
            | _ => none
          pairW := addClique pairW duals 50
      let rec scanAdj (lastSt lastLd : Option (Nat × Nat)) : Tree → Array Nat → Array Nat
        | .let_ _ ip _ _ _ k, pw | .load _ ip _ _ _ k, pw | .store _ ip _ _ _ k, pw
        | .skip _ ip k, pw =>
          let mvs := match stF.preArr.getD ip none with | some ps => ps.moves | none => []
          let sts := mvs.lfilterMap fun | .st s _ => some s | _ => none
          let lds := mvs.lfilterMap fun | .ld _ s => some s | _ => none
          let (pw1, nextSt) := match sts with
            | [s] =>
              let p' := match lastSt with
                | some (ps0, d) => if d ≤ 5 then addPair pw ps0 s (70 - 10 * d) else pw
                | none => pw
              (p', some (s, 0))
            | _ :: _ => (pw, sts.getLast?.map (·, 0))
            | [] => (pw, lastSt.bind fun (ps0, d) => if d < 5 then some (ps0, d + 1) else none)
          let (pw2, nextLd) := match lds with
            | [s] =>
              let p' := match lastLd with
                | some (pl0, d) => if d ≤ 5 then addPair pw1 pl0 s (70 - 10 * d) else pw1
                | none => pw1
              (p', some (s, 0))
            | _ :: _ => (pw1, lds.getLast?.map (·, 0))
            | [] => (pw1, lastLd.bind fun (pl0, d) => if d < 5 then some (pl0, d + 1) else none)
          scanAdj nextSt nextLd k pw2
        | .jnz _ _ _ _ t1 t2, pw => scanAdj lastSt lastLd t2 (scanAdj lastSt lastLd t1 pw)
        | .call _ _ _ _ _ _ _ k, pw => scanAdj none none k pw
        | .group _ _ k, pw => scanAdj lastSt lastLd k pw
        | _, pw => pw
      pairW := scanAdj none none t pairW
      for (_, _, body) in tBlocks do pairW := scanAdj none none body pairW
      let mergeChains (chs0 : List (List Nat)) (pw : Array Nat) : List (List Nat) := Id.run do
        let mut es : List (Nat × Nat × Nat) := []
        for u in [0:used] do
          for v in [u + 1 : used] do
            let w := pw[u * used + v]!
            if 0 < w then es := (w, u, v) :: es
        let mut chs := chs0
        for (_, u, v) in es.mergeSort (fun a b => Nat.ble b.1 a.1) do
          let cu? := chs.find? fun c => c.head? == some u || c.getLast? == some u
          let cv? := chs.find? fun c => c.head? == some v || c.getLast? == some v
          if let (some cu, some cv) := (cu?, cv?) then
            if cu.head? != cv.head? then
              let cu' := if cu.getLast? == some u then cu else cu.reverse
              let cv' := if cv.head? == some v then cv else cv.reverse
              let rest := chs.lfilter fun c => c.head? != cu.head? && c.head? != cv.head?
              chs := (cu' ++ cv') :: rest
        chs
      let chains1 := mergeChains ((List.range used).lmap ([·])) pairW
      let mut pos1 := Array.replicate used 0
      let mut idx1 := 0
      for s in chains1.flatten do pos1 := pos1.set! s idx1; idx1 := idx1 + 1
      let residuals (ss : List Nat) : List Nat :=
        let rec dropPairs : List Nat → List Nat
          | a :: b :: rest =>
            if pos1.getD a 0 + 1 == pos1.getD b 0 then dropPairs rest
            else a :: dropPairs (b :: rest)
          | xs => xs
        dropPairs ((dedup ss).mergeSort fun a b => Nat.ble (pos1.getD a 0) (pos1.getD b 0))
      let mut resW : Array Nat := Array.replicate (used * used) 0
      for ps? in stF.preArr do
        if let some ps := ps? then
          let sts := ps.moves.lfilterMap fun | .st s _ => some s | _ => none
          let lds := ps.moves.lfilterMap fun | .ld _ s => some s | _ => none
          if 3 < sts.length then resW := addClique resW (residuals sts) 120
          if 3 < lds.length then resW := addClique resW (residuals lds) 120
      let chains := mergeChains chains1 resW
      if chains.length == used then stF
      else
        let mut perm := Array.replicate used 0
        let mut nxt := 0
        for s in chains.flatten do
          perm := perm.set! s nxt
          nxt := nxt + 1
        let mapS (s : Nat) : Nat := if s < perm.size then perm[s]! else s
        let mapLoc : I.Loc → I.Loc
          | .slot s .w64 => .slot (mapS s) .w64
          | loc => loc
        let mapMv : I.Move → I.Move
          | .ld r s => .ld r (mapS s)
          | .st s r => .st (mapS s) r
          | mv => mv
        let preArr' := stF.preArr.lmap fun
          | none => none
          | some ps => some { ps with moves := sortParSlotMoves (ps.moves.lmap mapMv) }
        let entArr' := stF.entArr.lmap fun
          | none => none
          | some en => some { en with
              live := en.live.lmap fun (sa, loc) => (sa, mapLoc loc)
              ploc := en.ploc.lmap mapLoc }
        let destArr' := stF.destArr.lmap (·.map mapLoc)
        let njt' := stF.jumpTempForbs.lmap fun (j, fb) =>
          (j, fb.lmap fun (s, k) => (if k == 1 then mapS s else s, k))
        { stF with
          preArr := preArr', entArr := entArr', destArr := destArr', jumpTempForbs := njt' }

/-! ## Branch Pre-Scan, Region Reuse, and Arm/Sub-Region Eviction Helpers -/

/-- True when `op` defines a `.bool` ordering comparison (not `==`/`!=` equality/bitmask guard). -/
def isOrderCmpOp {ts : List Ty} (op : Op VNat ts) : Bool :=
  let { sig := _, code, args := _ } := op
  match ts, code with
  | [.bool], .cmp co (.bits _) .bool _ =>
    match co with
    | .slt | .sle | .sgt | .sge | .ult | .ule | .ugt | .uge => true
    | _ => false
  | _, _ => false

/-- True when `t` contains a `.jnz` or `.group` control-flow split (not straight-line code). -/
partial def hasBranchTree : Tree → Bool
  | .jnz .. | .group .. => true
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => hasBranchTree k
  | _ => false

/-- True when `t` is a small straight-line fast-path (`<= fuel` non-branching nodes) ending in a
direct jump to a label in `lpsS` (or a rotated loop-latch `jnz` whose `then` arm jumps to `lpsS`
and `else` arm exits `lpsS`, as emitted for `continue;` inside C0 `while` loops). -/
partial def isShortContinue (lpsS : Std.HashSet Nat) : Nat → Tree → Bool
  | _, .jump _ _ j _ _ => lpsS.contains j
  | _, .jnz _ _ _ _ (.jump _ _ j1 _ _) (.jump _ _ j2 _ _) =>
    lpsS.contains j1 && !lpsS.contains j2
  | fuel + 1, .let_ _ _ _ _ _ k => isShortContinue lpsS fuel k
  | fuel + 1, .load _ _ _ _ _ k => isShortContinue lpsS fuel k
  | fuel + 1, .store _ _ _ _ _ k => isShortContinue lpsS fuel k
  | fuel + 1, .skip _ _ k => isShortContinue lpsS fuel k
  | _, _ => false

def isTrivialTerm : Tree → Bool
  | .jump .. | .ret .. | .exit .. | .stop _ => true
  | _ => false

def isExitTerm : Tree → Bool
  | .ret .. | .exit .. | .stop _ => true
  | _ => false

def defVarsRange (nv0 : Nat) : Nat → List Nat
  | 0 => [] | 1 => [nv0] | n => (List.range n).lmap (nv0 + ·)

private partial def bytesMatchAt (hay needle : ByteArray) (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => hay.get! (i + j) == needle.get! j && bytesMatchAt hay needle i j

private partial def bytesHasSubstrGo (hay needle : ByteArray) (nn i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 => bytesMatchAt hay needle i nn || bytesHasSubstrGo hay needle nn (i + 1) rem

private def strHasSubstr (hay needle : String) : Bool :=
  let hb := hay.toUTF8
  let nb := needle.toUTF8
  if nb.size == 0 then true
  else if hb.size < nb.size then false
  else bytesHasSubstrGo hb nb nb.size 0 (hb.size + 1 - nb.size)

/-- Heuristic cold-callee recognizer for slow-path / error / cold-init calls inside loops. -/
def isColdCalleeName (sym : Sym) : Bool :=
  strHasSubstr sym "oom" ||
  strHasSubstr sym "abort" ||
  strHasSubstr sym "fatal" ||
  strHasSubstr sym "error" ||
  strHasSubstr sym "panic" ||
  strHasSubstr sym "die" ||
  strHasSubstr sym "_slow" ||
  strHasSubstr sym "slow_" ||
  strHasSubstr sym "overflow" ||
  strHasSubstr sym "realloc" ||
  strHasSubstr sym "enlarge" ||
  strHasSubstr sym "deactivate_variable" ||
  strHasSubstr sym "tiers_init" ||
  strHasSubstr sym "rescale_scores" ||
  strHasSubstr sym "flush_delayed" ||
  strHasSubstr sym "reassign_queue_stamps" ||
  strHasSubstr sym "decision_rate_init"

/-- True when `t` is a cold-call guard arm: reaches `.call` along straight-line code wrapped by at
most `fuel` trivial-exit guard `.jnz`s (as in inlined `PUSH_STACK` / `ENLARGE_STACK` slow paths). -/
partial def isColdCallArmGo : Nat → Tree → Bool
  | _, .call .. => true
  | fuel, .let_ _ _ _ _ _ k | fuel, .load _ _ _ _ _ k | fuel, .store _ _ _ _ _ k
  | fuel, .skip _ _ k | fuel, .group _ _ k => isColdCallArmGo fuel k
  | fuel + 1, .jnz _ _ _ _ t e =>
    (isTrivialTerm e && isColdCallArmGo fuel t) ||
    (isTrivialTerm t && isColdCallArmGo fuel e)
  | _, _ => false

def isColdCallArm (t : Tree) : Bool := isColdCallArmGo 6 t

/-- Precomputed per-`jnz` branch properties (`hasLoop`, `hasCall`, jump targets, cold-call arms)
for O(1) lookup in `gatherAt`, avoiding repeated O(N) subtree traversals on nested branches. -/
structure JnzInfo where
  hasLoopT : Bool
  hasLoopE : Bool
  hasCallT : Bool
  hasCallE : Bool
  jumpsT : List Nat
  jumpsE : List Nat
  coldCallT : Bool := false
  coldCallE : Bool := false
  coldNameT : Bool := false
  coldNameE : Bool := false

private partial def preScanJnzTB (loops : Trie Bool)
    (go : Tree → Std.HashMap Nat JnzInfo → Std.HashSet Nat →
      Bool × Bool × Bool × List Nat × Std.HashMap Nat JnzInfo × Std.HashSet Nat) :
    TreeBlocks → Std.HashMap Nat JnzInfo → Std.HashSet Nat →
    Bool × Bool × Bool × List Nat × Std.HashMap Nat JnzInfo × Std.HashSet Nat
  | .nil, m, cb => (false, false, false, [], m, cb)
  | .cons l _ b bs, m, cb =>
    let (hlB, hhB, hcB, jB, m1, cb1) := go b m cb
    let cb1' :=
      if !loops.getD l false && !hlB && hcB && !hhB && isColdCallArm b then cb1.insert l else cb1
    let (hlBs, hhBs, hcBs, jBs, m2, cb2) := preScanJnzTB loops go bs m1 cb1'
    (loops.getD l false || hlB || hlBs, hhB || hhBs, hcB || hcBs, unionFast jB jBs, m2, cb2)

partial def preScanJnz (loops : Trie Bool) :
    Tree → Std.HashMap Nat JnzInfo → Std.HashSet Nat →
    Bool × Bool × Bool × List Nat × Std.HashMap Nat JnzInfo × Std.HashSet Nat
  | .let_ _ _ _ _ _ k, m, cb | .load _ _ _ _ _ k, m, cb | .store _ _ _ _ _ k, m, cb
  | .skip _ _ k, m, cb =>
    preScanJnz loops k m cb
  | .call _ _ _ g _ _ _ k, m, cb =>
    let (hl, hh, hc, js, m1, cb1) := preScanJnz loops k m cb
    if isColdCalleeName g then (hl, hh, true, js, m1, cb1)
    else (hl, true, hc, js, m1, cb1)
  | .jnz _ ip _ _ t e, m, cb =>
    let (hlT, hhT, hcT, jT, m1, cb1) := preScanJnz loops t m cb
    let (hlE, hhE, hcE, jE, m2, cb2) := preScanJnz loops e m1 cb1
    let hasCT := hhT || hcT
    let hasCE := hhE || hcE
    let armCT := hasCT && isColdCallArm t
    let armCE := hasCE && isColdCallArm e
    let cnT := armCT && !hlT && hcT && !hhT
    let cnE := armCE && !hlE && hcE && !hhE
    let m3 := m2.insert ip ⟨hlT, hlE, hasCT, hasCE, jT, jE, armCT, armCE, cnT, cnE⟩
    (hlT || hlE, hhT || hhE, hcT || hcE, unionFast jT jE, m3, cb2)
  | .group _ bs k, m, cb =>
    let (hlB, hhB, hcB, jB, m1, cb1) := preScanJnzTB loops (preScanJnz loops) bs m cb
    let (hlK, hhK, hcK, jK, m2, cb2) := preScanJnz loops k m1 cb1
    (hlB || hlK, hhB || hhK, hcB || hcK, unionFast jB jK, m2, cb2)
  | .jump _ _ j _ _, m, cb => (false, false, false, [j], m, cb)
  | .ret .., m, cb | .exit .., m, cb | .stop _, m, cb => (false, false, false, [], m, cb)

def preScanJnzB (loops : Trie Bool) :
    TreeBlocks → Std.HashMap Nat JnzInfo → Std.HashSet Nat →
    Bool × Bool × Bool × List Nat × Std.HashMap Nat JnzInfo × Std.HashSet Nat :=
  preScanJnzTB loops (preScanJnz loops)

abbrev RegionVarSet := List Nat × Std.HashSet Nat

private def rvsAdd (s : RegionVarSet) (xs : List Nat) : RegionVarSet :=
  xs.lfoldl (fun (ks, t) x => if t.contains x then (ks, t) else (x :: ks, t.insert x)) s

private def rvsInter (a b : RegionVarSet) : RegionVarSet :=
  let (small, bigM) := if Nat.ble a.1.length b.1.length then (a.1, b.2) else (b.1, a.2)
  small.lfoldl (fun (ks, m) x =>
    if bigM.contains x then (x :: ks, m.insert x) else (ks, m)) ([], {})

/-- Linear bottom-up pass recording, at each `.let_` `ip`, the continuation live-ins reused
within the same straight-line region (or both arms of a `jnz`) by non-compare ops. -/
partial def buildRegionReused {I : Isa} (c : Ctx I) :
    Tree → Trie (List Nat) → RegionVarSet × Trie (List Nat)
  | .let_ _ ip _ _ op k, acc =>
    let ((ksK, mK), acc1) := buildRegionReused c k acc
    let both := k.lv.lfilter (mK.contains ·)
    let acc2 := if both.isEmpty then acc1 else acc1.insert ip both
    let rvs' :=
      if isCmpBitsCode op.code then (ksK, mK)
      else rvsAdd (ksK, mK) (c.addrDeps.getD ip (opVarIds op))
    (rvs', acc2)
  | .load _ ip _ _ a k, acc =>
    let (vsK, acc1) := buildRegionReused c k acc
    (rvsAdd vsK (c.addrDeps.getD ip (argVarIds a)), acc1)
  | .store _ ip _ v a k, acc =>
    let (vsK, acc1) := buildRegionReused c k acc
    (rvsAdd vsK (storeVarIds c.addrDeps c.rmwDeps ip v a), acc1)
  | .skip _ _ k, acc => buildRegionReused c k acc
  | .group _ bs k, acc =>
    let acc1 := foldTB (fun a _ _ b => (buildRegionReused c b a).2) acc bs
    buildRegionReused c k acc1
  | .jnz _ _ cx _ t e, acc =>
    let (vsT, acc1) := buildRegionReused c t acc
    let (vsE, acc2) := buildRegionReused c e acc1
    (rvsAdd (rvsInter vsT vsE) [cx], acc2)
  | .jump _ _ _ _ args, acc =>
    (rvsAdd ([], {}) (tupVarIds args), acc)
  | .call _ _ _ _ _ _ args k, acc =>
    let (_, acc1) := buildRegionReused c k acc
    (rvsAdd ([], {}) (tupVarIds args), acc1)
  | .ret _ _ _ args, acc | .exit _ _ _ _ args, acc =>
    (rvsAdd ([], {}) (tupVarIds args), acc)
  | .stop _, acc => (([], {}), acc)

def buildRegionReusedB {I : Isa} (c : Ctx I) (bs : TreeBlocks) (acc : Trie (List Nat)) :
    Trie (List Nat) :=
  foldTB (fun a _ _ b => (buildRegionReused c b a).2) acc bs

partial def collectJmpLatch (dsts : Std.HashSet Nat) : Tree → Trie Bool → Trie Bool
  | .let_ _ _ _ _ _ k, m | .load _ _ _ _ _ k, m | .store _ _ _ _ _ k, m
  | .call _ _ _ _ _ _ _ k, m | .skip _ _ k, m | .group _ _ k, m => collectJmpLatch dsts k m
  | .jnz _ _ _ _ t e, m => collectJmpLatch dsts t (collectJmpLatch dsts e m)
  | .jump _ ip j _ _, m =>
    if dsts.contains j then m.insert ip true else m
  | _, m => m

partial def collectDirectVars (adp rmwDeps : Trie (List Nat)) (rematRoot : Trie Nat) :
    Tree → List Nat → List Nat
  | .let_ _ ip nv0 ts op k, acc =>
    defVarsRange nv0 ts.length ++
      (adp.getD ip (opVarIds op) ++ collectDirectVars adp rmwDeps rematRoot k acc)
  | .load _ ip x _ a k, acc =>
    x :: (adp.getD ip (argVarIds a) ++ collectDirectVars adp rmwDeps rematRoot k acc)
  | .store _ ip _ v a k, acc =>
    storeVarIds adp rmwDeps ip v a ++ collectDirectVars adp rmwDeps rematRoot k acc
  | .call _ _ nv0 _ _ bs args k, acc =>
    defVarsRange nv0 bs.length ++
      (mapRematVars rematRoot (tupVarIds args) ++ collectDirectVars adp rmwDeps rematRoot k acc)
  | .jnz _ _ cx _ t e, acc =>
    cx :: collectDirectVars adp rmwDeps rematRoot t (collectDirectVars adp rmwDeps rematRoot e acc)
  | .skip _ _ k, acc | .group _ _ k, acc => collectDirectVars adp rmwDeps rematRoot k acc
  | .jump _ _ _ _ args, acc => mapRematVars rematRoot (tupVarIds args) ++ acc
  | .ret _ _ _ vs, acc | .exit _ _ _ _ vs, acc =>
    mapRematVars rematRoot (tupVarIds vs) ++ acc
  | .stop _, acc => acc

partial def collectJmpEdges (brWArr : Array (Option (Nat × Nat × Nat))) (rematRoot : Trie Nat)
    (src : Nat) (w : Nat) : Tree → List (Nat × Nat × Nat × List Nat)
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k | .group _ _ k =>
    collectJmpEdges brWArr rematRoot src w k
  | .jnz _ ip _ _ t e =>
    let (_, mT, mE) := (brWArr.getD ip none).getD (w, w, w)
    collectJmpEdges brWArr rematRoot src mT t ++ collectJmpEdges brWArr rematRoot src mE e
  | .jump _ _ j _ args => [(src, j, w, mapRematVars rematRoot (tupVarIds args))]
  | _ => []

def checkAluBadIpsArr (I : Isa)
    (aluCands : List (Nat × Nat × Nat × Option Nat × List Nat))
    (hArr : Array (Home I.Cond)) (cCtx : Ctx I) (out : FastEmitOut I) : List Nat :=
  if aluCands.isEmpty then []
  else aluCands.lfilterMap fun (ipL, ipA, nv0, pbVar?, ldeps) =>
    let bad : Bool := match out.destArr.getD nv0 none with
      | some (.gpr rd) =>
        let moves := match out.preArr.getD ipA none with
          | some ps => ps.moves | none => []
        let preWrites (r : I.Reg) : Bool := moves.lany fun
          | .mov d _ | .movi d _ | .ld d _ | .setcc d _ => d == r
          | _ => false
        let pbReg? : Option I.Reg := pbVar?.bind fun y =>
          match hArr.getD y .none with
          | .gpr ry => cCtx.gReg.find? ry
          | _ => none
        let pbSpilledNoLoad := match pbVar?, pbReg? with
          | some _, none => !(moves.lany fun | .ld _ _ => true | _ => false)
          | _, _ => false
        let ldepBad := ldeps.lany fun v =>
          match hArr.getD v .none with
          | .gpr rv => match cCtx.gReg.find? rv with
            | some rg => preWrites rg || (pbReg? != some rd && rg == rd)
            | none => true
          | _ => true
        ldepBad || pbSpilledNoLoad || preWrites rd
      | _ => true
    if bad then some ipL else none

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
  coldLoopCallArr : Array Bool := #[]
  opUseArr : Array Bool := #[]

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
        | none => a.exits.lany fun (_, _, _, args) => natMem y args)
  | none => false

def armShareArr {I : Isa} (p : ColorPre I) (armEvArr : Array (List Nat))
    (owner y : Nat) : Bool :=
  match armEvArr.getD owner [] with
  | [] => false
  | ks => ks.lany fun k => match p.armMap.get? k with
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
    let cand := (p.armsByVar.getD x []).lfilter fun a =>
      let eIps? := p.armExitIps.get? a.key
      uses.lall fun u => !inA a u ||
        match eIps? with
        | some s => s.contains u
        | none => a.exits.lany fun (jip, _, _, _) => Nat.beq jip u
    if cand.isEmpty then none
    else
      let pick (pred : ArmInfo → Bool) : Option ArmInfo :=
        cand.lfoldl (fun best a =>
          if pred a then
            match best with
            | some b => if Nat.blt (b.hi - b.lo) (a.hi - a.lo) then some a else best
            | none => some a
          else best) none
      let addArm (as : List ArmInfo) (a : ArmInfo) : List ArmInfo :=
        if as.lany (fun b => Nat.beq b.key a.key) then as else a :: as
      let newCs := if Nat.ble csThresh wx then c.csIds.lfilter (!natMem · usedCs) else []
      let conflByReg : Array (List Nat) := Id.run do
        let mut arr := Array.replicate p.numG []
        for y in xI do
          if let .gpr ry := hArr.getD y .none then
            arr := pushArr arr ry y
        arr
      let callerZeroPts := pids.lfilter fun pid => !Nat.ble 1 (gPbArr.getD pid 0)
      let isWide := Nat.ble 12 c.nGpr
      let nOutUses := (uses.lfilter fun u =>
        !p.foldIpsSet.contains u).length
      let evalReg (r : Nat) : Option (Nat × List ArmInfo × Bool) :=
        let isCaller := Nat.blt r c.nGpr
        let confl := (conflByReg.getD r []).lfilter fun y => !armShareArr p armEvArr y x
        let zeroPts := if isCaller then callerZeroPts else []
        if confl.isEmpty && zeroPts.isEmpty then none
        else
          let need1 := confl.lfoldl (fun acc y => acc.bind fun as =>
            (pick fun a =>
              armInteriorArr a (p.armExitArgs.get? a.key) p.varExtArr y).map
              (addArm as ·)) (some [])
          let need := zeroPts.lfoldl (fun acc pid => acc.bind fun as =>
            (pick fun a => inA a (p.ptIps[pid]?.getD 0)).map (addArm as ·)) need1
          need.bind fun as0 =>
            let as := as0.lfilter fun a => !as0.lany fun b =>
              !Nat.beq b.key a.key && Nat.ble b.lo a.lo && Nat.ble a.hi b.hi
            if as.isEmpty then none
            else
              let entryW := as.lfoldl (fun n a => n + a.w) 0
              let (exitW, nEx) := as.lfoldl (fun (ew, ne) a =>
                a.exits.lfoldl (fun (ew2, ne2) (_, j, w, args) =>
                  if (p.lTrieSets.getD j {}).contains x || natMem x args then
                    (ew2 + w, ne2 + 1)
                  else (ew2, ne2)) (ew, ne)) (0, 0)
              let callW := if isX && isCaller then cw else 0
              let eager := !isBp && Nat.ble dw (entryW + callW)
              let isLoopArm := as.lany (fun a => Nat.ble (blockArmKey 0) a.key)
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
      let best := (c.gAlloc ++ usedCs ++ newCs).lfoldl
        (fun (b : Option (Nat × Nat × List ArmInfo × Bool)) r =>
          match evalReg r, b with
          | none, _ => b
          | some (cost, as, eg), some (_, bc, _, _) =>
            if Nat.blt cost bc then some (r, cost, as, eg) else b
          | some (cost, as, eg), none => some (r, cost, as, eg)) none
      match best with
      | none => none
      | some (r, cost, as, eager) =>
        let usesOut := uses.lfoldl (fun n u =>
          if as.lany (inA · u) || p.foldIpsSet.contains u then n
          else n + (ipWeightOf c p u)) 0
        if !Nat.ble (2 * cost + baseMult) usesOut then none
        else
          let isCaller := Nat.blt r c.nGpr
          let outside := pids.lfilter fun pid => !as.lany fun a => inA a (p.ptIps[pid]?.getD 0)
          let (mFbk, ovFbk) := calcForbFbkMaskFast hArr bkArr xI (p.zextArr.getD x [])
          let bSlot := firstFreeSlotMaskFast 1 mFbk ovFbk
          some (r, bSlot, eager, isCaller, outside, as.lmap (·.key))

/-- Split a spilled GPR variable into a register outside `evBlks` (a high-pressure sub-region where
`x` is unused) by forcing `evIn` eviction on entry and reloading on exit when profitable. -/
def tryEvictSplitFast {I : Isa} (c : Ctx I) (p : ColorPre I) (x : Nat) (xI peers pids : List Nat)
    (hArr : Array (Home I.Cond)) (bkArr : Array (Option (Nat × SlotWidth × Bool)))
    (gPbArr : Array Nat) (hintArr : Array (Option (Nat × Nat)))
    (isBp : Bool) (dw cw wx slotCost : Nat) : Option (Nat × Nat × Bool × List Nat × List Nat) :=
  if !(c.cfg.regEntry && c.cfg.sink) || !Nat.ble (10 * baseMult) wx then none
  else
    let zeroPids := pids.lfilter fun pid => !Nat.ble 1 (gPbArr.getD pid 0)
    if zeroPids.isEmpty then none
    else
      let badBlksOpt := zeroPids.lfoldl (fun (acc : Option (List Nat)) pid =>
        match acc, p.ptBlks[pid]? with
        | some bs, some (some b) => some (if natMem b bs then bs else b :: bs)
        | _, _ => none) (some [])
      match badBlksOpt with
      | none => none
      | some badBlks0 =>
        let (evBlks, evBlkSet) : List Nat × Std.HashSet Nat := badBlks0.lfoldl
          (fun ((acc, evS) : List Nat × Std.HashSet Nat) b =>
            let (acc, evS) := if evS.contains b then (acc, evS) else (b :: acc, evS.insert b)
            let lhdrs0 :=
              if c.cfg.backEdgeCoal then c.blkLoops.getD b []
              else if c.loops.getD b false then [b] else []
            let lhdrs :=
              if !Nat.ble 12 c.nGpr then lhdrs0
              else
                let unusedH := lhdrs0.lfilter fun lh =>
                  (union [lh] (c.loopReach.getD lh [])).lall fun b2 =>
                    !(p.blkUsesSets.getD b2 {}).contains x &&
                      !(isBp && (p.bparamsSets.getD b2 {}).contains x)
                match unusedH.lfoldl (fun (best : Option (Nat × Nat)) lh =>
                  let sz := (c.loopReach.getD lh []).length
                  match best with
                  | some (_, bsz) => if Nat.blt sz bsz then some (lh, sz) else best
                  | none => some (lh, sz)) none with
                | some (lhMin, _) => [lhMin]
                | none => lhdrs0
            lhdrs.lfoldl (fun (acc, evS) lh =>
              (union [lh] (c.loopReach.getD lh [])).lfoldl (fun (a, evS) b2 =>
                if !evS.contains b2 && (p.lTrieSets.getD b2 {}).contains x &&
                    !(p.blkUsesSets.getD b2 {}).contains x &&
                    !(isBp && (p.bparamsSets.getD b2 {}).contains x) then
                  (b2 :: a, evS.insert b2)
                else (a, evS)) (acc, evS)) (acc, evS)) ([], {})
        let okEv := evBlks.lall fun b =>
          !(p.blkUsesSets.getD b {}).contains x &&
            !(isBp && (p.bparamsSets.getD b {}).contains x)
        if !okEv then none
        else
          let inEvBlk (pid : Nat) : Bool := match p.ptBlks[pid]? with
            | some (some b) => evBlkSet.contains b | _ => false
          let pidsOut := pids.lfilter (!inEvBlk ·)
          if !pidsOut.lall (fun pid => Nat.ble 1 (gPbArr.getD pid 0)) then none
          else
            let (wEnter, nEnter) := evBlks.lfoldl (fun (we, ne) b =>
              (p.edgesByDst.getD b []).lfoldl (fun (we, ne) (src, dst, w, _) =>
                if !evBlkSet.contains src && (p.lTrieSets.getD dst {}).contains x then
                  (we + w, ne + 1)
                else (we, ne)) (we, ne)) (0, 0)
            let (wExit, nExit, exitArgSet) := evBlks.lfoldl
              (fun ((wx0, nx0, eas) : Nat × Nat × Std.HashSet Nat) b =>
                (p.edgesBySrc.getD b []).lfoldl
                  (fun ((wx0, nx0, eas) : Nat × Nat × Std.HashSet Nat) (_, dst, w, args) =>
                    if !evBlkSet.contains dst then
                      let inDst := (p.lTrieSets.getD dst {}).contains x
                      let wx1 := if inDst then wx0 + w else wx0
                      let nx1 := if inDst || natMem x args then nx0 + 1 else nx0
                      let eas1 := args.lfoldl (fun (t : Std.HashSet Nat) v => t.insert v) eas
                      (wx1, nx1, eas1)
                    else (wx0, nx0, eas)) (wx0, nx0, eas)) (0, 0, ({} : Std.HashSet Nat))
            let canEagerEv := !isBp && Nat.ble 1 cw && Nat.ble (dw + 1) (cw + wEnter)
            let evCost := (if canEagerEv then dw + cw else 2 * cw + wEnter) + min wEnter wExit
            let usesOut := (p.varBlksArr.getD x []).lfoldl (fun a b =>
              if evBlkSet.contains b then a
              else (c.blkUses.getD b []).lfoldl (fun n y => if Nat.beq y x then n + 1 else n) a) 0
            let splitOps := (if canEagerEv then 1 else nEnter) + nExit
            let baseOps := (if isBp then 0 else 1) + usesOut
            let minUses := 8
            let maxExits := 1
            let outPbOk := pidsOut.lall (fun pid => Nat.ble 2 (gPbArr.getD pid 0)) ||
              Nat.ble minUses usesOut
            if !outPbOk || !Nat.ble 1 wEnter || !Nat.ble (evCost + baseMult) slotCost ||
                !Nat.ble nExit maxExits || !Nat.ble minUses usesOut ||
                !Nat.blt (2 * splitOps) baseOps then
              none
            else
              let isInterior (y : Nat) : Bool :=
                !exitArgSet.contains y && (p.varBlksArr.getD y []).lall (evBlkSet.contains ·)
              let forb0 := Id.run do
                let mut fb := Array.replicate p.numG false
                for y in xI do
                  if let .gpr r := hArr.getD y .none then
                    if !fb.getD r false && !isInterior y && r < fb.size then fb := fb.set! r true
                for z in peers do
                  if let .gpr r := hArr.getD z .none then
                    if Nat.ble (r + 1) c.nGpr && r < fb.size then fb := fb.set! r true
                fb
              let evCaller := c.gAlloc.lfilter (!forb0.getD · false)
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

end Spill
end LeanQbe.T
