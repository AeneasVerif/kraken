module

public import LeanQbe.T.Live
public import Std.Data.HashSet.Basic

/-!
# Local Flag-Web Coloring & Variant Probing (untrusted)

Split from `LeanQbe.T.Spill`: scans `Live.Tree` definitions and candidate live ranges, probes
target opcodes for flag-producing / flag-consuming variants (`decInc`, `adcx`, `adox`, `.disp`),
colors flag webs across `I.Cond` without interference, and inserts / hoists `clearFlags` for
immediate-false carry/borrow inputs.

Untrusted: `Rega.lowerFn` verifies every hint.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace SpillFlags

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
@[noinline] private partial def _root_.List.lfindSome? {α β : Type} (f : α → Option β) :
    List α → Option β
  | [] => none | x :: xs => match f x with | some y => some y | none => List.lfindSome? f xs
@[noinline] private partial def _root_.List.lflatMap {α β : Type} (f : α → List β) (xs : List α) :
    List β := (xs.lfoldl (fun a x => (f x).lfoldl (fun r y => y :: r) a) []).reverse
@[noinline] private partial def _root_.Array.lany {α : Type} (p : α → Bool) (a : Array α) : Bool :=
  go 0 where
  go (i : Nat) : Bool := if h : i < a.size then if p a[i] then true else go (i + 1) else false
@[noinline] private partial def _root_.Array.lmap {α β : Type} (f : α → β) (a : Array α) :
    Array β := go 0 (Array.mkEmpty a.size) where
  go (i : Nat) (acc : Array β) : Array β :=
    if h : i < a.size then go (i + 1) (acc.push (f a[i])) else acc
@[noinline] private partial def foldTB {α : Type} (f : α → Nat → List (Nat × Ty) → Tree → α) :
    α → TreeBlocks → α
  | a, .nil => a | a, .cons l ps b bs => foldTB f (f a l ps b) bs

partial def mkDummyPArgs {I : Isa} (r0 : I.Reg) (v0 : Option I.VReg) (fArg : Nat → Option I.Cond)
    (immF : Option I.Cond) :
    {sig : List Ty} → Tup (Arg VNat) sig → Option (Tup (PArg I.Reg I.VReg I.Cond) sig)
  | [], () => some ()
  | .bool :: _, (.imm b, as) =>
    let pa :=
      if !b then match immF with | some c => .flag c | none => .imm false else .imm true
    (mkDummyPArgs r0 v0 fArg immF as).map (pa, ·)
  | .bool :: _, (.var x, as) =>
    (mkDummyPArgs r0 v0 fArg immF as).map
      (match fArg x with | some c => .flag c | none => .gpr r0, ·)
  | .bits _ :: _, (.var _, as) => (mkDummyPArgs r0 v0 fArg immF as).map (.gpr r0, ·)
  | .bits _ :: _, (.imm c, as) => (mkDummyPArgs r0 v0 fArg immF as).map (.imm c, ·)
  | .pair _ _ :: _, (.var _, as) | .float _ :: _, (.var _, as) =>
    v0.bind fun v => (mkDummyPArgs r0 v0 fArg immF as).map (.vec v, ·)
  | .pair _ _ :: _, (.imm c, as) | .float _ :: _, (.imm c, as) =>
    (mkDummyPArgs r0 v0 fArg immF as).map (.imm c, ·)

partial def mkDummyPDsts {I : Isa} (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (fDst : Nat → Option I.Cond) (nv0 : Nat) :
    (ts : List Ty) → Option (Tup (PDst I.Reg I.VReg I.Cond) ts)
  | [] => some ()
  | .bool :: ts =>
    (mkDummyPDsts r0 r1 v0 v1 fDst (nv0 + 1) ts).map
      (match fDst nv0 with | some c => .flag c | none => .gpr r0, ·)
  | .bits _ :: ts => (mkDummyPDsts r1 r0 v0 v1 fDst (nv0 + 1) ts).map (.gpr r0, ·)
  | .pair _ _ :: ts | .float _ :: ts => v0.bind fun v =>
    (mkDummyPDsts r0 r1 v1 v0 fDst (nv0 + 1) ts).map (.vec v, ·)

def probeOpLen (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (fArg fDst : Nat → Option I.Cond)
    (immF : Option I.Cond) (nv0 : Nat) {ts : List Ty} (op : Op VNat ts)
    (vh : VariantHint) : Option (FlagMask × Nat) :=
  (mkDummyPArgs r0 v0 fArg immF op.args).bind fun pas =>
    (mkDummyPDsts r0 r1 v0 v1 fDst nv0 ts).bind fun dsts =>
      if (tupDstVecs dsts).isEmpty && (tupArgVecs pas).isEmpty then
        ((I.gpr.op op.code pas dsts vh).map fun (ds, m) => (m, ds.length)) <|>
          ((I.vec.vop op.code pas dsts vh).map fun (ds, m) => (m, ds.length))
      else (I.vec.vop op.code pas dsts vh).map fun (ds, m) => (m, ds.length)

def probeOp (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (fArg fDst : Nat → Option I.Cond)
    (immF : Option I.Cond) (nv0 : Nat) {ts : List Ty} (op : Op VNat ts)
    (vh : VariantHint) : Option FlagMask :=
  (probeOpLen I r0 r1 v0 v1 fArg fDst immF nv0 op vh).map Prod.fst

/-- Probe `op` with `dst` in `r1` distinct from argument register `r0` (`r0 != r1`), detecting
3-address flag-free encodings such as x64 `lea` on `shl` imm `{1,2,3}` and `add` reg+reg. -/
def probeDistinctOp (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (fArg fDst : Nat → Option I.Cond) (nv0 : Nat) {ts : List Ty} (op : Op VNat ts)
    (vh : VariantHint) : Option FlagMask :=
  if r0 == r1 then none
  else
    (mkDummyPArgs r0 v0 fArg none op.args).bind fun pas =>
      (mkDummyPDsts r1 r0 v0 v1 fDst nv0 ts).bind fun dsts =>
        if (tupDstVecs dsts).isEmpty && (tupArgVecs pas).isEmpty then
          (I.gpr.op op.code pas dsts vh).map Prod.snd
        else none

/-- True when `op` is a 32/64-bit `shl`-imm or `add`-reg-reg that preserves `reqMask` iff its
GPR destination is kept distinct from its GPR operand registers. -/
def distinctSrcDst? (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (fArg fDst : Nat → Option I.Cond) (nv0 : Nat) (reqMask : FlagMask)
    {ts : List Ty} (op : Op VNat ts) : Option (FlagMask × Nat × List Nat) :=
  match ts with
  | [.bits w] =>
    if !(Nat.beq w 32 || Nat.beq w 64) then none
    else
      let { sig := _, code, args } := op
      let ok := match code, args with
        | .shl (.bits w'), (.var x, .imm _, ()) => Nat.beq w' w && !Nat.beq x nv0
        | .add (.bits w'), (.var x, .var y, ()) =>
          Nat.beq w' w && !Nat.beq x nv0 && !Nat.beq y nv0
        | _, _ => false
      if !ok then none
      else
        (probeDistinctOp I r0 r1 v0 v1 fArg fDst nv0 op .default).bind fun cl =>
          if FlagMask.disjoint reqMask cl then some (cl, nv0, opVarIds op) else none
  | _ => none

def altVariantsFor {ts : List Ty} (op : Op VNat ts) : List VariantHint :=
  let { sig := _, code, args } := op
  match code, args with
  | .umulw _, _ => [.mulxFast]
  | .add (.bits w), (.var _, .imm c, ()) =>
    let dec := if c == 1#w || c == -(1#w) then [.decInc] else []
    if Nat.beq w 64 || Nat.beq w 32 then
      [.disp (Int64.ofBitVec (c.signExtend 64))] ++ dec ++ [.noFlags]
    else dec
  | .add (.bits w), (.imm c, .var _, ()) =>
    let dec := if c == 1#w || c == -(1#w) then [.decInc] else []
    if Nat.beq w 64 || Nat.beq w 32 then
      [.disp (Int64.ofBitVec (c.signExtend 64))] ++ dec ++ [.noFlags]
    else dec
  | .sub (.bits w), (.var _, .imm c, ()) =>
    let dec := if c == 1#w || c == -(1#w) then [.decInc] else []
    if Nat.beq w 64 || Nat.beq w 32 then
      [.disp (Int64.ofBitVec (-(c.signExtend 64)))] ++ dec ++ [.noFlags]
    else dec
  | .add (.bits w), (.var _, .var _, ())
  | .sub (.bits w), (.var _, .var _, ())
  | .sub (.bits w), (.imm _, .var _, ())
  | .and (.bits w), _ =>
    if Nat.beq w 64 || Nat.beq w 32 then [.noFlags] else []
  | _, _ => []

structure FlagHints (Cond : Type) where
  flagHome : Trie Cond := .empty
  variant : Trie VariantHint := .empty
  clearAt : Trie Bool := .empty
  deadFlags : Trie Bool := .empty
  distinctOps : Trie (Nat × List Nat) := .empty

structure ScanInfo where
  badFlag : Trie Bool := .empty
  isBParam : Trie Bool := .empty
  hoistBlocked : Trie Bool := .empty
  defIp : Trie Nat := .empty
  prevIp : Trie Nat := .empty
  anchorOf : Trie Nat := .empty
  nodeAt : Trie Tree := .empty
  jumpEdges : List (Nat × Nat) := []
  immFalseJumps : List (Nat × Nat × Nat) := []
  liveIn : Trie (List Nat) := .empty
  liveAfter : Trie (List Nat) := .empty
  usesOf : Trie (List Nat) := .empty
  interf : Trie (List Nat) := .empty
  varLiveIps : Trie (List Nat) := .empty
private instance : Inhabited ScanInfo := ⟨{}⟩

def trieAdd (t : Trie (List Nat)) (k v : Nat) : Trie (List Nat) :=
  let xs := t.getD k []
  if natMem v xs then t else t.insert k (v :: xs)

def addInterfList (t : Trie (List Nat)) (x : Nat) (ys : List Nat) : Trie (List Nat) :=
  ys.lfoldl (fun a y => if Nat.beq x y then a else trieAdd (trieAdd a x y) y x) t

def carryVhs : {ts : List Ty} → Op VNat ts → List VariantHint
  | _, ⟨.addc _, _⟩ | _, ⟨.subb _, _⟩ => [.default, .adcx, .adox]
  | _, _ => [.default]

def canOpReadFlag (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (nv0 : Nat) {ts : List Ty} (op : Op VNat ts) (x : Nat) : Bool :=
  let fArg (c : I.Cond) (y : Nat) := if Nat.beq y x then some c else none
  let { sig := _, code, args := _ } := op
  conds.lany fun c =>
    (carryVhs op).lany fun vh =>
      (probeOp I r0 r1 v0 v1 (fArg c) (fun _ => none) none nv0 op vh).isSome ||
        match code with
        | .addc _ | .subb _ =>
          let fDst y := if Nat.beq y (nv0 + 1) then some c else none
          (probeOp I r0 r1 v0 v1 (fArg c) fDst none nv0 op vh).isSome
        | .not .bool =>
          conds.lany fun cDst =>
            let fDst y := if Nat.beq y nv0 then some cDst else none
            (probeOp I r0 r1 v0 v1 (fArg c) fDst none nv0 op vh).isSome
        | _ => false

def sameBitsArg {n : Nat} : Arg Rega.VNat (.bits n) → Arg Rega.VNat (.bits n) → Bool
  | .var x, .var y => Nat.beq x y
  | .imm c, .imm d => c == d
  | _, _ => false

def normCmpOpForProbe (I : Isa) (cc? : Option I.Cond) {ts : List Ty}
    (op : Op Rega.VNat ts) : Option (Op Rega.VNat ts) :=
  let { sig := _, code, args } := op
  match code, args with
  | .cmp co (.bits n) .bool hpf, (a, b, ()) =>
    let (co', a', b') := Rega.normCmpExpr co n a b
    match cc? with
    | none => some { code := .cmp co' (.bits n) .bool hpf, args := (a', b', ()) }
    | some cc =>
      if I.gpr.condOfCmp? co' == some cc then
        some { code := .cmp co' (.bits n) .bool hpf, args := (a', b', ()) }
      else if (I.gpr.condOfCmp? co').isSome then
        if co' == co && sameBitsArg a' a && sameBitsArg b' b then some op else none
      else some op
  | _, _ => some op

structure FlagState (Cond : Type) where
  flagHome : Trie Cond := .empty
  variant : Trie VariantHint := .empty
  clearAt : Trie Bool := .empty
  lockedClob : Trie FlagMask := .empty

def maskOf {I : Isa} (fh : Trie I.Cond) (xs : List Nat) : FlagMask :=
  xs.lfoldl
    (fun m x => match fh.find? x with | some c => m ||| I.gpr.condReads c | none => m)
    0#8

def lockVh {C : Type} (ip : Nat) (vh : VariantHint) (cl : FlagMask)
    (st : FlagState C) : FlagState C :=
  { st with
    variant := if vh == .default then st.variant else st.variant.insert ip vh,
    lockedClob := st.lockedClob.insert ip cl }

def expandCmpVar (extSrc : Trie Nat) (x : Nat) : List Nat :=
  match extSrc.find? x with
  | some s => [x, s]
  | none => [x]

def isBitsCmp {ts : List Ty} (op : Op Rega.VNat ts) : Bool :=
  let { sig := _, code, args := _ } := op
  match code with
  | .cmp _ (.bits _) .bool _ => true
  | _ => false

def cmpReuseVars {ts : List Ty} (extSrc : Trie Nat) (op : Op Rega.VNat ts) : List Nat :=
  let { sig := _, code, args } := op
  match code, args with
  | .cmp co (.bits n) .bool _, (a, b, ()) =>
    let (_, a', b') := Rega.normCmpExpr co n a b
    (argVarIds a' ++ argVarIds b').lflatMap (expandCmpVar extSrc)
  | _, _ => []

def nextExtSrc (extSrc : Trie Nat) (nv0 : Nat) {ts : List Ty} (op : Op Rega.VNat ts) :
    Trie Nat :=
  let { sig := _, code, args } := op
  match code, args with
  | .sext _ _, (.var s, ()) | .zext _ _, (.var s, ()) => extSrc.insert nv0 s
  | _, _ => extSrc

def opReuseFlagAction {ts : List Ty} (extSrc : Trie Nat) (nv0 : Nat)
    (op : Op Rega.VNat ts) (avail : List Nat) : Option (List Nat) :=
  let { sig := _, code, args := _ } := op
  match code with
  | .cmp _ (.bits _) .bool _ =>
    let vs := cmpReuseVars extSrc op
    some (if vs.lany avail.contains then union avail vs else vs)
  | .add (.bits _) | .sub (.bits _) => some (nv0 :: avail)
  | .and (.bits _) | .or (.bits _) | .xor (.bits _) | .neg (.bits _) => some [nv0]
  | .copy _ | .sext _ _ | .zext _ _ | .trunc _ _ | .bitcast _ _ _ | .select _ => some avail
  | _ => none

partial def markIfHoist (prevIp : Trie Nat) (hb : Trie Bool) (anc? : Option Nat) (ip : Nat) :
    Trie Bool :=
  let rec go : Nat → Nat → Trie Bool → Trie Bool
    | 0, _, t => t
    | f + 1, cur, t =>
      if Nat.beq cur (anc?.getD ip) then t.insert cur true
      else match prevIp.find? cur with
        | some p => go f p (t.insert cur true)
        | none => t
  match anc? with
  | some a =>
    if Nat.beq a ip then hb
    else match prevIp.find? ip with
      | some p => go (ip + 1) p hb
      | none => hb
  | none => hb

def stepScan (ip : Nat) (lvC afterC : List Nat) (prev? anc? : Option Nat)
    (s : ScanInfo) : ScanInfo :=
  { s with
    prevIp := match prev? with | some p => s.prevIp.insert ip p | none => s.prevIp,
    anchorOf := match anc? with | some a => s.anchorOf.insert ip a | none => s.anchorOf,
    liveIn := s.liveIn.insert ip lvC,
    liveAfter := s.liveAfter.insert ip afterC,
    interf := lvC.lfoldl (fun t x => addInterfList t x lvC) s.interf,
    varLiveIps := afterC.lfoldl (fun t x => trieAdd t x ip) s.varLiveIps }

partial def nextCmpVars (extSrc : Trie Nat) : Tree → List Nat
  | .let_ _ _ nv0 _ op k =>
    if isBitsCmp op then cmpReuseVars extSrc op
    else
      let extSrc' := nextExtSrc extSrc nv0 op
      match opReuseFlagAction extSrc' nv0 op [] with
      | some _ => nextCmpVars extSrc' k
      | none => []
  | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .skip _ _ k => nextCmpVars extSrc k
  | .jnz _ _ _ _ t e => union (nextCmpVars extSrc t) (nextCmpVars extSrc e)
  | _ => []

def protectIp (avail : List Nat) (extSrc : Trie Nat) (ip : Nat) (t : Tree)
    (df : Trie Bool) : Trie Bool :=
  if avail.isEmpty || !(nextCmpVars extSrc t).lany avail.contains then df else df.insert ip false

partial def maxIpTree : Tree → Nat → Nat
  | .let_ _ ip _ _ _ k, m | .load _ ip _ _ _ k, m | .store _ ip _ _ _ k, m
  | .call _ ip _ _ _ _ _ k, m | .skip _ ip k, m => maxIpTree k (max m (ip + 1))
  | .jnz _ ip _ _ t e, m => maxIpTree e (maxIpTree t (max m (ip + 1)))
  | .jump _ ip _ _ _, m | .ret _ ip _ _, m | .exit _ ip _ _ _, m | .stop ip, m => max m (ip + 1)
  | .group _ bs k, m => foldTB (fun a _ _ b => maxIpTree b a) (maxIpTree k m) bs

structure ScanArrInfo where
  nv : Nat
  nip : Nat
  badFlag : Array Bool
  isBParam : Array Bool
  defIp : Array (Option Nat)
  nodeAt : Array (Option Tree)
  jumpEdges : List (Nat × Nat) := []
  immFalseJumps : List (Nat × Nat × Nat) := []
  immFalseByIp : Array (List Nat)
  immFalseByParam : Array (List Nat)
private instance : Inhabited ScanArrInfo :=
  ⟨⟨0, 0, #[], #[], #[], #[], [], [], #[], #[]⟩⟩

structure RangeArrInfo where
  prevIp : Array (Option Nat)
  anchorOf : Array (Option Nat)
  liveIn : Array (List Nat)
  liveAfter : Array (List Nat)
  hoistBlocked : Array Bool
  usesOf : Array (List Nat)
  interf : Array (List Nat)
  varLiveIps : Array (List Nat)
private instance : Inhabited RangeArrInfo :=
  ⟨⟨#[], #[], #[], #[], #[], #[], #[], #[]⟩⟩

def setArrBool (a : Array Bool) (i : Nat) (v : Bool) : Array Bool :=
  if h : i < a.size then a.set i v else a

def pushArrList {α : Type} (a : Array (List α)) (i : Nat) (v : α) : Array (List α) :=
  if i < a.size then a.modify i (v :: ·) else a

partial def scanDefsArr (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (isBoolArr : Array Bool) (bparams : Trie (List Nat)) :
    Tree → ScanArrInfo → ScanArrInfo
  | n@(.let_ _ ip nv0 ts op k), ⟨nv, nip, bf, ibp, di, na, je, ifj, ifi, ifp⟩ =>
    let opN := (normCmpOpForProbe I none op).getD op
    let bf1 := (opVarIds opN).lfoldl (fun b x =>
      if isBoolArr.getD x false && !canOpReadFlag I r0 r1 v0 v1 conds nv0 opN x then
        setArrBool b x true
      else b) bf
    let { sig := _, code, args } := opN
    let (di1, bf2) := match code, args with
      | .cmp _ (.bits _) .bool _, _ => (di.set! nv0 (some ip), bf1)
      | .fcmp _ (.float _) .bool _, (a, b, ()) =>
        let isImmImm := match a, b with | .imm _, .imm _ => true | _, _ => false
        let canFlag := !isImmImm && conds.lany fun cDst =>
          let fDst y := if Nat.beq y nv0 then some cDst else none
          (probeOp I r0 r1 v0 v1 (fun _ => none) fDst none nv0 opN .default).isSome
        if canFlag then (di.set! nv0 (some ip), bf1) else (di, setArrBool bf1 nv0 true)
      | .not .bool, (.var x, ()) =>
        let canFlag := conds.lany fun c => conds.lany fun cDst =>
          let fArg y := if Nat.beq y x then some c else none
          let fDst y := if Nat.beq y nv0 then some cDst else none
          (probeOp I r0 r1 v0 v1 fArg fDst none nv0 opN .default).isSome
        if canFlag then (di.set! nv0 (some ip), bf1) else (di, setArrBool bf1 nv0 true)
      | .addc _, _ | .subb _, _ =>
        (di.set! (nv0 + 1) (some ip), bf1)
      | _, _ =>
        let bf' := (List.range ts.length).lfoldl (fun b i =>
          let d := nv0 + i
          if isBoolArr.getD d false then setArrBool b d true else b) bf1
        (di, bf')
    scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams k
      ⟨nv, nip, bf2, ibp, di1, na.set! ip (some n), je, ifj, ifi, ifp⟩
  | n@(.load _ ip x _ _ k), ⟨nv, nip, bf, ibp, di, na, je, ifj, ifi, ifp⟩ =>
    let bf1 := if isBoolArr.getD x false then setArrBool bf x true else bf
    scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams k
      ⟨nv, nip, bf1, ibp, di, na.set! ip (some n), je, ifj, ifi, ifp⟩
  | n@(.store _ ip t v _ k), ⟨nv, nip, bf, ibp, di, na, je, ifj, ifi, ifp⟩ =>
    let bf1 := if t == .bool then (argVarIds v).lfoldl (fun b x => setArrBool b x true) bf else bf
    scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams k
      ⟨nv, nip, bf1, ibp, di, na.set! ip (some n), je, ifj, ifi, ifp⟩
  | n@(.call _ ip nv0 _ _ bs _ k), ⟨nv, nip, bf, ibp, di, na, je, ifj, ifi, ifp⟩ =>
    let bf1 := (List.range bs.length).lfoldl (fun b i =>
      let d := nv0 + i
      if isBoolArr.getD d false then setArrBool b d true else b) bf
    scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams k
      ⟨nv, nip, bf1, ibp, di, na.set! ip (some n), je, ifj, ifi, ifp⟩
  | n@(.jnz _ ip _ _ t e), ⟨nv, nip, bf, ibp, di, na, je, ifj, ifi, ifp⟩ =>
    scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams t
      (scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams e
        ⟨nv, nip, bf, ibp, di, na.set! ip (some n), je, ifj, ifi, ifp⟩)
  | n@(.skip _ ip k), ⟨nv, nip, bf, ibp, di, na, je, ifj, ifi, ifp⟩ =>
    scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams k
      ⟨nv, nip, bf, ibp, di, na.set! ip (some n), je, ifj, ifi, ifp⟩
  | n@(.jump _ ip j _ args), ⟨nv, nip, bf, ibp, di, na, je, ifj, ifi, ifp⟩ =>
    let rec goArgs : {ts : List Ty} → Tup (Arg VNat) ts → List Nat → ScanArrInfo → ScanArrInfo
      | [], (), _, sc | _ :: _, _, [], sc => sc
      | .bool :: _, (.var v, as), p :: ps,
        ⟨nv', nip', bf', ibp', di', na', je', ifj', ifi', ifp'⟩ =>
        goArgs as ps ⟨nv', nip', bf', ibp', di', na', (p, v) :: je', ifj', ifi', ifp'⟩
      | .bool :: _, (.imm false, as), p :: ps,
        ⟨nv', nip', bf', ibp', di', na', je', ifj', ifi', ifp'⟩ =>
        goArgs as ps ⟨nv', nip', bf', ibp', di', na', je', (ip, j, p) :: ifj',
          pushArrList ifi' ip p, pushArrList ifp' p ip⟩
      | .bool :: _, (.imm true, as), p :: ps,
        ⟨nv', nip', bf', ibp', di', na', je', ifj', ifi', ifp'⟩ =>
        goArgs as ps ⟨nv', nip', setArrBool bf' p true, ibp', di', na', je', ifj', ifi', ifp'⟩
      | _ :: _, (_, as), _ :: ps, sc => goArgs as ps sc
    goArgs args (bparams.getD j []) ⟨nv, nip, bf, ibp, di, na.set! ip (some n), je, ifj, ifi, ifp⟩
  | .group _ bs k, s =>
    foldTB (fun ⟨nv, nip, bf, ibp, di, na, je, ifj, ifi, ifp⟩ _ ps b =>
      let bp := ps.lfoldl (fun t (p, ty) => if ty == .bool then setArrBool t p true else t) ibp
      scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams b
        ⟨nv, nip, bf, bp, di, na, je, ifj, ifi, ifp⟩)
      (scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams k s) bs
  | _, s => s

def scanDefsArrB (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (isBoolArr : Array Bool) (bparams : Trie (List Nat)) (bs : TreeBlocks) (s : ScanArrInfo) :
    ScanArrInfo :=
  foldTB (fun ⟨nv, nip, bf, ibp, di, na, je, ifj, ifi, ifp⟩ _ ps b =>
    let bp := ps.lfoldl (fun t (p, ty) => if ty == .bool then setArrBool t p true else t) ibp
    scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams b
      ⟨nv, nip, bf, bp, di, na, je, ifj, ifi, ifp⟩) s bs

partial def markIfHoistArr (prevIp : Array (Option Nat)) (hb : Array Bool)
    (anc? : Option Nat) (ip : Nat) : Array Bool :=
  let rec go : Nat → Nat → Array Bool → Array Bool
    | 0, _, t => t
    | f + 1, cur, t =>
      if t.getD cur false then t
      else if Nat.beq cur (anc?.getD ip) then setArrBool t cur true
      else match prevIp.getD cur none with
        | some p => go f p (setArrBool t cur true)
        | none => t
  match anc? with
  | some a =>
    if Nat.beq a ip then hb
    else match prevIp.getD ip none with
      | some p => go (ip + 1) p hb
      | none => hb
  | none => hb

def addInterfArr (arr : Array (List Nat)) (x : Nat) (ys : List Nat) : Array (List Nat) :=
  ys.lfoldl (fun a y =>
    if Nat.beq x y then a else pushArrList (pushArrList a x y) y x) arr

def stepScanArr (ip : Nat) (lvC afterC : List Nat) (prev? anc? : Option Nat) :
    RangeArrInfo → RangeArrInfo
  | ⟨pi, ao, li, la, hb, uo, itf, vli⟩ =>
    let p1 := match prev? with | some p => pi.set! ip (some p) | none => pi
    let a1 := match anc? with | some a => ao.set! ip (some a) | none => ao
    let li1 := li.set! ip lvC
    let la1 := la.set! ip afterC
    let int1 := if lvC.length ≤ 1 then itf else lvC.lfoldl (fun t x => addInterfArr t x lvC) itf
    let vli1 := afterC.lfoldl (fun t x => pushArrList t x ip) vli
    ⟨p1, a1, li1, la1, hb, uo, int1, vli1⟩

@[noinline] private def scanRangesArrPrep (isCandArr : Array Bool)
    (baseLi? : Option (Array (List Nat))) (ps : List (Nat × Ty)) (b : Tree)
    (r : RangeArrInfo) : RangeArrInfo :=
  let pC := (ps.lmap Prod.fst).lfilter (isCandArr.getD · false)
  let bC := (match baseLi? with
    | some bl => bl.getD (match b with
      | .let_ _ ip .. | .load _ ip .. | .store _ ip .. | .call _ ip ..
      | .jnz _ ip .. | .skip _ ip _ | .jump _ ip .. | .ret _ ip ..
      | .exit _ ip .. | .stop ip => ip
      | .group .. => 0) b.lv
    | none => b.lv).lfilter (isCandArr.getD · false)
  let ⟨p1, a1, li1, la1, hb1, uo1, int1, vli1⟩ := r
  let interf := pC.lfoldl (fun t p => addInterfArr (addInterfArr t p bC) p pC) int1
  ⟨p1, a1, li1, la1, hb1, uo1, interf, vli1⟩

partial def scanRangesArr (s0 : ScanArrInfo) (isCandArr : Array Bool) (lTrie : Trie (List Nat))
    (baseLi? baseLa? : Option (Array (List Nat))) :
    Option Nat → Option Nat → Tree → RangeArrInfo → RangeArrInfo
  | prev?, anchor?, .let_ lv ip nv0 ts op k, r =>
    let lvC := (match baseLi? with | some bl => bl.getD ip [] | none => lv).lfilter
      (isCandArr.getD · false)
    let anc? := if lvC.isEmpty then some ip else anchor?
    let afterC := match baseLa? with
      | some ba => (ba.getD ip []).lfilter (isCandArr.getD · false)
      | none => k.lv.lfilter fun z =>
          isCandArr.getD z false && !(Nat.ble nv0 z && Nat.blt z (nv0 + ts.length))
    let ⟨p1, a1, li1, la1, hb1, uo1, int1, vli1⟩ := stepScanArr ip lvC afterC prev? anc? r
    let uses := (opVarIds op).lfoldl (fun u x =>
      if isCandArr.getD x false then pushArrList u x ip else u) uo1
    let defHit := (List.range ts.length).lfindSome? fun i =>
      let d := nv0 + i
      if s0.defIp.getD d none == some ip then some d else none
    let interf := match defHit with
      | some d => addInterfArr int1 d afterC
      | none => int1
    let { sig := _, code, args } := op
    let hasImmF := match code, args with
      | .addc _, (_, _, .imm false, ()) | .subb _, (_, _, .imm false, ()) => true
      | _, _ => false
    let hb :=
      if hasImmF && (List.range ts.length).lany (fun i =>
          let d := nv0 + i
          isCandArr.getD d false && s0.defIp.getD d none == some ip) then
        markIfHoistArr p1 hb1 anc? ip
      else hb1
    scanRangesArr s0 isCandArr lTrie baseLi? baseLa? (some ip) anc? k
      ⟨p1, a1, li1, la1, hb, uses, interf, vli1⟩
  | prev?, anchor?, .load lv ip _ _ _ k, r | prev?, anchor?, .store lv ip _ _ _ k, r =>
    let lvC := (match baseLi? with | some bl => bl.getD ip [] | none => lv).lfilter
      (isCandArr.getD · false)
    let afterC := (match baseLa? with | some ba => ba.getD ip [] | none => k.lv).lfilter
      (isCandArr.getD · false)
    let anc? := if lvC.isEmpty then some ip else anchor?
    scanRangesArr s0 isCandArr lTrie baseLi? baseLa? (some ip) anc? k
      (stepScanArr ip lvC afterC prev? anc? r)
  | prev?, _, .call lv ip _ _ _ _ _ k, r =>
    let lvC := (match baseLi? with | some bl => bl.getD ip [] | none => lv).lfilter
      (isCandArr.getD · false)
    scanRangesArr s0 isCandArr lTrie baseLi? baseLa? (some ip) none k
      (stepScanArr ip lvC [] prev? none r)
  | prev?, anchor?, .jnz lv ip cx _ t e, r =>
    let lvC := (match baseLi? with | some bl => bl.getD ip [] | none => lv).lfilter
      (isCandArr.getD · false)
    let anc? := if lvC.isEmpty && !isCandArr.getD cx false then none else anchor?
    let afterC := match baseLa? with
      | some ba => (ba.getD ip []).lfilter (isCandArr.getD · false)
      | none =>
        union (t.lv.lfilter (isCandArr.getD · false)) (e.lv.lfilter (isCandArr.getD · false))
    let ⟨p1, a1, li1, la1, hb1, uo1, int1, vli1⟩ := stepScanArr ip lvC afterC prev? anc? r
    let uses := if isCandArr.getD cx false then pushArrList uo1 cx ip else uo1
    scanRangesArr s0 isCandArr lTrie baseLi? baseLa? (some ip) anc? t
      (scanRangesArr s0 isCandArr lTrie baseLi? baseLa? (some ip) anc? e
        ⟨p1, a1, li1, la1, hb1, uses, int1, vli1⟩)
  | prev?, anchor?, .skip lv ip k, r =>
    let lvC := (match baseLi? with | some bl => bl.getD ip [] | none => lv).lfilter
      (isCandArr.getD · false)
    let anc? := if lvC.isEmpty then some ip else anchor?
    scanRangesArr s0 isCandArr lTrie baseLi? baseLa? (some ip) anc? k
      (stepScanArr ip lvC lvC prev? anc? r)
  | prev?, anchor?, .jump lv ip j _ args, r =>
    let lvC := (match baseLi? with | some bl => bl.getD ip [] | none => lv).lfilter
      (isCandArr.getD · false)
    let anc? := if lvC.isEmpty then some ip else anchor?
    let afterC := (match baseLa? with | some ba => ba.getD ip [] | none => lTrie.getD j []).lfilter
      (isCandArr.getD · false)
    let ⟨p1, a1, li1, la1, hb1, uo1, int1, vli1⟩ := stepScanArr ip lvC afterC prev? anc? r
    let uses := (tupVarIds args).lfoldl (fun u x =>
      if isCandArr.getD x false then pushArrList u x ip else u) uo1
    let hb :=
      if (s0.immFalseByIp.getD ip []).lany (isCandArr.getD · false) then
        markIfHoistArr p1 hb1 anc? ip
      else hb1
    ⟨p1, a1, li1, la1, hb, uses, int1, vli1⟩
  | prev?, _, .ret lv ip _ _, r | prev?, _, .exit lv ip _ _ _, r =>
    let lvC := (match baseLi? with | some bl => bl.getD ip [] | none => lv).lfilter
      (isCandArr.getD · false)
    stepScanArr ip lvC [] prev? none r
  | prev?, anchor?, .group _ bs k, r =>
    foldTB (fun acc _ ps b =>
      scanRangesArr s0 isCandArr lTrie baseLi? baseLa? none none b
        (scanRangesArrPrep isCandArr baseLi? ps b acc))
      (scanRangesArr s0 isCandArr lTrie baseLi? baseLa? prev? anchor? k r) bs
  | _, _, .stop _, r => r

def scanRangesArrB (s0 : ScanArrInfo) (isCandArr : Array Bool) (lTrie : Trie (List Nat))
    (baseLi? baseLa? : Option (Array (List Nat))) (bs : TreeBlocks) (r : RangeArrInfo) :
    RangeArrInfo :=
  foldTB (fun acc _ ps b =>
    scanRangesArr s0 isCandArr lTrie baseLi? baseLa? none none b
      (scanRangesArrPrep isCandArr baseLi? ps b acc)) r bs

private structure FlagArrSt (Cond : Type) where
  flagHome : Array (Option Cond)
  variant : Std.HashMap Nat VariantHint := {}
  clearAt : Std.HashSet Nat := {}
  lockedClob : Std.HashMap Nat FlagMask := {}
  clearProtected : Std.HashSet Nat := {}
  distinctOps : Std.HashMap Nat (Nat × List Nat) := {}
  failed : Std.HashSet Nat := {}
private instance {C : Type} : Inhabited (FlagArrSt C) := ⟨{ flagHome := #[] }⟩

def maskOfArr {I : Isa} (fh : Array (Option I.Cond)) (xs : List Nat) : FlagMask :=
  xs.lfoldl (fun m x =>
    match fh.getD x none with | some c => m ||| I.gpr.condReads c | none => m) 0#8

private def lockVhArr {C : Type} (ip : Nat) (vh : VariantHint) (cl : FlagMask)
    (st : FlagArrSt C) : FlagArrSt C :=
  { st with
    variant := if vh == .default then st.variant else st.variant.insert ip vh,
    lockedClob := st.lockedClob.insert ip cl }

/-- Variables feeding a zero-equality compare (`x == 0` or `x != 0`, modulo `zext`/`sext` in
`extSrc`) that `armAluZeroOut?` / `tryReuseFlagCmp` can elide. -/
def isZeroEqCmp {ts : List Ty} (extSrc : Trie Nat) (op : Op Rega.VNat ts) : List Nat :=
  let { sig := _, code, args } := op
  match code, args with
  | .cmp co (.bits n) .bool _, (a, b, ()) =>
    if co == .eq || co == .ne then
      match a, b with
      | .var x, .imm c | .imm c, .var x =>
        if c == 0#n then expandCmpVar extSrc x else []
      | _, _ => []
    else []
  | _, _ => []

/-- True when `k` contains a downstream `x == 0` / `x != 0` compare on `avail` (before a call or
non-flag-preserving op) so `armAluZeroOut?` flag reuse should be preserved. -/
partial def hasNextZeroCmpVar (avail : List Nat) (extSrc : Trie Nat) : Tree → Bool
  | .let_ _ _ nv0 _ op k =>
    if isBitsCmp op then (isZeroEqCmp extSrc op).lany avail.contains
    else
      let extSrc' := nextExtSrc extSrc nv0 op
      match opReuseFlagAction extSrc' nv0 op [] with
      | some _ => hasNextZeroCmpVar avail extSrc' k
      | none => false
  | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .skip _ _ k => hasNextZeroCmpVar avail extSrc k
  | .jnz _ _ _ _ t e => hasNextZeroCmpVar avail extSrc t || hasNextZeroCmpVar avail extSrc e
  | _ => false

/-- True when `y` (width `w`) is defined by an earlier locked flag-setting `aluZeroOut?` op in
the same straight-line chain with only flag-preserving nodes (`load`/`store`/`skip` or locked
`FlagMask.none` `let_`) and no `clearAt` between it and `ip`. -/
private def hasZeroFlagDef (I : Isa) (r0 : I.Reg) (v0 : Option I.VReg) (s0 : ScanArrInfo)
    (ra : RangeArrInfo) (st : FlagArrSt I.Cond) (y w ip : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, cur =>
      if st.clearAt.contains cur then false
      else match ra.prevIp.getD cur none with
        | none => false
        | some p =>
          match s0.nodeAt.getD p none with
          | some (.let_ _ _ nvD [.bits wD] opD _) =>
            let { sig := _, code := codeD, args := _ } := opD
            let isNonEmpty := match st.lockedClob.get? p with
              | some cl => !(cl == FlagMask.none)
              | none => false
            if Nat.beq nvD y && Nat.beq wD w && isNonEmpty &&
                (I.gpr.aluZeroOut? wD codeD (.gpr r0)).isSome then true
            else if st.lockedClob.get? p == some FlagMask.none then go fuel p
            else false
          | some (.let_ ..) =>
            if st.lockedClob.get? p == some FlagMask.none then go fuel p else false
          | some (.load _ _ _ t _ _) =>
            match I.gpr.load t r0 (.baseDisp r0 0) <|>
                v0.bind (I.vec.vload t · (.baseDisp r0 0)) with
            | some (_, cl) => if cl == FlagMask.none then go fuel p else false
            | none => false
          | some (.store _ _ t _ _ _) =>
            match I.gpr.store t (.gpr r0) (.baseDisp r0 0) <|>
                v0.bind (I.vec.vstore t · (.baseDisp r0 0)) with
            | some (_, cl) => if cl == FlagMask.none then go fuel p else false
            | none => false
          | some (.skip ..) => go fuel p
          | _ => false
  go 16 ip

private def probeInterveningCore (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (conds : List I.Cond) (isCandArr : Array Bool) (s0 : ScanArrInfo) (ra : RangeArrInfo)
    (fArg : Nat → Option I.Cond) (reqMask : FlagMask) (ip : Nat)
    (st : FlagArrSt I.Cond) (badDistinct : Std.HashSet Nat) (allowDistinct : Bool) :
    Option (FlagArrSt I.Cond) :=
  match st.lockedClob.get? ip with
  | some cl => if FlagMask.disjoint reqMask cl then some st else none
  | none => match s0.nodeAt.getD ip none with
    | none => some st
    | some (.let_ _ _ nv0 ts op k) =>
      let opDef := (normCmpOpForProbe I (st.flagHome.getD nv0 none) op).getD op
      let { sig := _, code, args } := opDef
      match code, args with
      | .cmp co (.bits w) .bool _, (a, b, ()) =>
        let singleUseJnz := match k with
          | .jnz _ _ cx _ t e => Nat.beq cx nv0 && !natMem nv0 t.lv && !natMem nv0 e.lv
          | _ => false
        let zCmp? : Option (CmpOp × Nat) := match a, b with
          | .var y, .imm z => if z == 0#w then some (co, y) else none
          | .imm z, .var y => if z == 0#w then some (co.swap, y) else none
          | _, _ => none
        let cmpZeroOk := singleUseJnz && match zCmp? with
          | some (coZ, _) =>
            match I.gpr.cmpZeroJcc coZ w r0 "", I.gpr.cmpZeroJcc coZ.neg w r0 "" with
            | some (_, cl1), some (_, cl2) =>
              FlagMask.disjoint reqMask cl1 && FlagMask.disjoint reqMask cl2
            | _, _ => false
          | none => false
        let reuseZero? : Option (FlagArrSt I.Cond) :=
          if !singleUseJnz || !Nat.ble w 64 || (st.flagHome.getD nv0 none).isSome ||
              !isCandArr.getD nv0 false then none
          else match zCmp? with
            | some (coZ, y) =>
              if !(coZ == .eq || coZ == .ne) || !hasZeroFlagDef I r0 v0 s0 ra st y w ip then none
              else (I.gpr.condOfCmp? coZ).bind fun c =>
                let liveMask := reqMask ||| maskOfArr st.flagHome (ra.liveIn.getD ip [])
                if FlagMask.disjoint (I.gpr.condReads c) liveMask then
                  some { lockVhArr ip .default FlagMask.none st with
                    flagHome := st.flagHome.set! nv0 (some c) }
                else none
            | none => none
        if cmpZeroOk then some st
        else if let some st' := reuseZero? then some st'
        else (probeOp I r0 r1 v0 v1 fArg (st.flagHome.getD · none) none nv0 opDef .default).bind
          fun cl =>
          if FlagMask.disjoint reqMask cl then some st
          else if !isCandArr.getD nv0 false then none
          else conds.lfindSome? fun c =>
            (normCmpOpForProbe I (some c) op).bind fun opC =>
              let fDst x := if Nat.beq x nv0 then some c else none
              (probeOp I r0 r1 v0 v1 fArg fDst none nv0 opC .decInc).bind fun cl' =>
                let usesOk := (ra.usesOf.getD nv0 []).lall fun u =>
                  match s0.nodeAt.getD u none with
                  | some (.let_ _ _ nu _ opU _) =>
                    (carryVhs opU).lany fun vhU =>
                      let fArgU y := if Nat.beq y nv0 then some c else fArg y
                      (probeOp I r0 r1 v0 v1 fArgU (fun _ => none) none nu opU vhU).isSome
                  | some (.jump ..) => !st.clearAt.contains u
                  | _ => true
                if FlagMask.disjoint reqMask cl' && usesOk then
                  some { lockVhArr ip .decInc cl' st with
                    flagHome := st.flagHome.set! nv0 (some c) }
                else none
      | .addc _, (_, _, cin, ()) | .subb _, (_, _, cin, ()) =>
        let cOut := nv0 + 1
        if (st.flagHome.getD cOut none).isSome then none
        else
          let defOk :=
            match probeOp I r0 r1 v0 v1 fArg (fun _ => none) none nv0 op .default with
            | some cl => FlagMask.disjoint reqMask cl
            | none => false
          if defOk then some st
          else
            let cinVar? : Option Nat := match cin with | .var x => some x | _ => none
            let fDst (c : I.Cond) (x : Nat) := if Nat.beq x cOut then some c else none
            let canCarry := isCandArr.getD cOut false && !st.failed.contains cOut &&
              [VariantHint.adcx, .adox].lany fun vh =>
              conds.lany fun c =>
                let immF := if I.gpr.zeroFlags.contains c then some c else none
                let fArg' := match cinVar? with
                  | some x =>
                    if (fArg x).isNone && isCandArr.getD x false && !st.failed.contains x &&
                        FlagMask.disjoint reqMask (I.gpr.condReads c) then
                      fun z => if Nat.beq z x then some c else fArg z
                    else fArg
                  | none => fArg
                match probeOp I r0 r1 v0 v1 fArg' (fDst c) immF nv0 op vh with
                | some cl => FlagMask.disjoint reqMask cl
                | none => false
            if canCarry then some st else none
      | .not .bool, (.var x, ()) =>
        let defOk := match probeOp I r0 r1 v0 v1 fArg (st.flagHome.getD · none) none nv0 op
            .default with
          | some cl => FlagMask.disjoint reqMask cl
          | none => false
        if defOk then some st
        else if (st.flagHome.getD nv0 none).isNone && isCandArr.getD nv0 false &&
            !st.failed.contains nv0 then
          let cSrcs := match fArg x with
            | some c => [c]
            | none =>
              if isCandArr.getD x false && !st.failed.contains x then conds else []
          let ok := cSrcs.lany fun cSrc => conds.lany fun cDst =>
            let fArg' z := if Nat.beq z x then some cSrc else fArg z
            let fDst' z := if Nat.beq z nv0 then some cDst else none
            match probeOp I r0 r1 v0 v1 fArg' fDst' none nv0 op .default with
            | some cl => FlagMask.disjoint reqMask cl
            | none => false
          if ok then some st else none
        else none
      | _, _ =>
        let checkDec (w : Nat) (co : OpCode [.bits w, .bits w] [.bits w]) (okImm : Bool) : Bool :=
          okImm && (I.gpr.aluZeroOut? w co (.gpr r0)).isSome && hasNextZeroCmpVar [nv0] .empty k
        let preferDec := match code, args with
          | .add (.bits w), (.var _, .imm c, ()) =>
            checkDec w (.add (.bits w)) (c == 1#w || c == -(1#w))
          | .add (.bits w), (.imm c, .var _, ()) =>
            checkDec w (.add (.bits w)) (c == 1#w)
          | .sub (.bits w), (.var _, .imm c, ()) =>
            checkDec w (.sub (.bits w)) (c == 1#w || c == -(1#w))
          | _, _ => false
        let dec? :=
          if !preferDec then none
          else (probeOp I r0 r1 v0 v1 fArg (st.flagHome.getD · none) none nv0 op .decInc).bind
            fun cl =>
              if !(cl == FlagMask.none) && FlagMask.disjoint reqMask cl then
                some (lockVhArr ip .decInc cl st)
              else none
        let std? := dec? <|> (VariantHint.default :: altVariantsFor op).lfindSome? fun vh =>
          (probeOp I r0 r1 v0 v1 fArg (st.flagHome.getD · none) none nv0 op vh).bind fun cl =>
            if FlagMask.disjoint reqMask cl then some (lockVhArr ip vh cl st) else none
        match std? with
        | some st' => some st'
        | none =>
          if !allowDistinct || badDistinct.contains ip || (st.flagHome.getD nv0 none).isSome then
            none
          else
            (distinctSrcDst? I r0 r1 v0 v1 fArg (st.flagHome.getD · none) nv0 reqMask op).map
              fun (cl, dNv0, srcs) =>
                let st1 := lockVhArr ip .default cl st
                { st1 with distinctOps := st1.distinctOps.insert ip (dNv0, srcs) }
    | some (.load _ _ _ t _ _) =>
      match I.gpr.load t r0 (.baseDisp r0 0) <|> v0.bind (I.vec.vload t · (.baseDisp r0 0)) with
      | some (_, cl) => if FlagMask.disjoint reqMask cl then some st else none
      | none => none
    | some (.store _ _ t _ _ _) =>
      match
        I.gpr.store t (.gpr r0) (.baseDisp r0 0) <|> v0.bind (I.vec.vstore t · (.baseDisp r0 0))
      with
      | some (_, cl) => if FlagMask.disjoint reqMask cl then some st else none
      | none => none
    | some (.jnz _ _ cx _ _ _) =>
      if (fArg cx).isSome || FlagMask.disjoint reqMask (I.gpr.jnzGpr r0 "").2 then some st
      else none
    | some (.call ..) => none
    | _ => some st

private def probeInterveningArr (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (conds : List I.Cond) (isCandArr : Array Bool) (s0 : ScanArrInfo) (ra : RangeArrInfo)
    (fArg : Nat → Option I.Cond) (reqMask : FlagMask) (ip : Nat)
    (st : FlagArrSt I.Cond) (badDistinct : Std.HashSet Nat := {}) :
    Option (FlagArrSt I.Cond) :=
  probeInterveningCore I r0 r1 v0 v1 conds isCandArr s0 ra fArg reqMask ip st badDistinct true

private partial def placeOrHoistClearCore (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (conds : List I.Cond) (isCandArr : Array Bool) (s0 : ScanArrInfo) (ra : RangeArrInfo)
    (cc : I.Cond) (ip : Nat) (extraLive : Std.HashSet Nat) (st : FlagArrSt I.Cond)
    (badDistinct : Std.HashSet Nat) (allowDistinct : Bool) : Option (FlagArrSt I.Cond) :=
  if !I.gpr.zeroFlags.contains cc then none else
    let noLive (xs : List Nat) :=
      xs.lall fun y => !extraLive.contains y && (st.flagHome.getD y none).isNone
    let safeHere := match s0.nodeAt.getD ip none with
      | some (.let_ ..) => noLive (ra.liveIn.getD ip [])
      | _ => noLive (ra.liveIn.getD ip []) && noLive (ra.liveAfter.getD ip [])
    if safeHere then some { st with clearAt := st.clearAt.insert ip } else
      (ra.anchorOf.getD ip none).bind fun a =>
        if Nat.beq a ip || !noLive (ra.liveIn.getD a []) then none else
          let rec collectPath : Nat → Nat → List Nat → Option (List Nat)
            | 0, _, _ => none
            | f + 1, cur, acc =>
              if Nat.beq cur a then some (a :: acc)
              else (ra.prevIp.getD cur none).bind fun p => collectPath f p (cur :: acc)
          (ra.prevIp.getD ip none).bind fun p => (collectPath (ip + 1) p []).bind fun path =>
            let st'? := path.lfoldl (fun acc? ip' => acc?.bind fun stAcc =>
              let req := I.gpr.condReads cc ||| maskOfArr stAcc.flagHome (ra.liveAfter.getD ip' [])
              let fArg x := if extraLive.contains x then some cc else stAcc.flagHome.getD x none
              probeInterveningCore I r0 r1 v0 v1 conds isCandArr s0 ra fArg req ip' stAcc
                badDistinct allowDistinct)
              (some st)
            st'?.map fun st1 =>
              let cp := (ip :: path).lfoldl (fun s ip' => s.insert ip') st1.clearProtected
              { st1 with clearAt := st1.clearAt.insert a, clearProtected := cp }

private partial def placeOrHoistClearArr (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (conds : List I.Cond) (isCandArr : Array Bool) (s0 : ScanArrInfo) (ra : RangeArrInfo)
    (cc : I.Cond) (ip : Nat) (extraLive : Std.HashSet Nat) (st : FlagArrSt I.Cond)
    (badDistinct : Std.HashSet Nat := {}) : Option (FlagArrSt I.Cond) :=
  placeOrHoistClearCore I r0 r1 v0 v1 conds isCandArr s0 ra cc ip extraLive st badDistinct true

private def tryColorWebCore (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (conds : List I.Cond) (isCandArr : Array Bool) (s0 : ScanArrInfo) (ra : RangeArrInfo)
    (vars : List Nat) (st : FlagArrSt I.Cond) (badDistinct : Std.HashSet Nat)
    (allowDistinct : Bool) : Option (FlagArrSt I.Cond) :=
  let varSet : Std.HashSet Nat := Std.HashSet.ofList vars
  let liveSet : Std.HashSet Nat := vars.lfoldl
    (fun s v => (ra.varLiveIps.getD v []).lfoldl (fun s ip => s.insert ip) s) {}
  let liveIps := if liveSet.size ≤ 1 then liveSet.toList else liveSet.toList.mergeSort (· ≤ ·)
  let rawCmps := vars.lfilterMap fun v =>
    (s0.defIp.getD v none).bind fun ip =>
      match s0.nodeAt.getD ip none with
      | some (.let_ _ _ nv0 [.bool] op _) =>
        let { sig := _, code, args := _ } := op
        match code with
        | .cmp _ (.bits _) .bool _ | .fcmp _ (.float _) .bool _ => some (nv0, op)
        | _ => none
      | _ => none
  let carryPrefs :=
    if !rawCmps.isEmpty then []
    else vars.lfilterMap fun v =>
      (s0.defIp.getD v none).bind fun ip =>
        match s0.nodeAt.getD ip none with
        | some (.let_ _ _ _ _ op _) =>
          let { sig := _, code, args } := op
          match code, args with
          | .addc _, (_, _, .var x, ()) =>
            if varSet.contains x then none else st.flagHome.getD x none
          | _, _ => none
        | _ => none
  let ordConds :=
    if rawCmps.isEmpty then
      if carryPrefs.isEmpty then conds
      else
        let (prefRev, restRev) := conds.lfoldl (fun (p, r) cc =>
          if carryPrefs.contains cc then (cc :: p, r) else (p, cc :: r)) ([], [])
        prefRev.reverse ++ restRev.reverse
    else
      let isFastCmp (cc : I.Cond) : Bool := rawCmps.lall fun (nv0, op) =>
        match normCmpOpForProbe I (some cc) op with
        | none => false
        | some opN =>
          let fDst x := if Nat.beq x nv0 then some cc else none
          match probeOpLen I r0 r1 v0 v1 (st.flagHome.getD · none) fDst none nv0 opN .default with
          | some (_, len) => len ≤ 1
          | none => false
      let (fastCondsRev, slowCondsRev) := conds.lfoldl (fun (f, sl) cc =>
        if isFastCmp cc then (cc :: f, sl) else (f, cc :: sl)) ([], [])
      fastCondsRev.reverse ++ slowCondsRev.reverse
  ordConds.lfindSome? fun cc =>
    let fArg (x : Nat) := if varSet.contains x then some cc else st.flagHome.getD x none
    let interfOk := vars.lall fun v =>
      (ra.interf.getD v []).lall fun y =>
        varSet.contains y ||
          match st.flagHome.getD y none with
          | some cy => FlagMask.disjoint (I.gpr.condReads cc) (I.gpr.condReads cy)
          | none => true
    if !interfOk then none else
    let st1? := vars.lfoldl (fun acc? v => acc?.bind fun stAcc =>
      match s0.defIp.getD v none with
      | none => some stAcc
      | some ip => (s0.nodeAt.getD ip none).bind fun node => match node with
        | .let_ _ _ nv0 _ op _ =>
          let liveOther := (ra.liveAfter.getD ip []).lfilter (!varSet.contains ·)
          let cm := maskOfArr stAcc.flagHome liveOther
          let hasOther := !liveOther.isEmpty || ra.hoistBlocked.getD ip false
          let locked := (stAcc.lockedClob.get? ip).isSome
          (normCmpOpForProbe I (some cc) op).bind fun opN =>
          let { sig := _, code, args } := opN
          match code, args with
          | .cmp _ (.bits _) .bool _, _ =>
            let vhs :=
              if locked then [stAcc.variant.getD ip .default]
              else if hasOther then [.decInc, .default] else [.default, .decInc]
            vhs.lfindSome? fun vh =>
              let fDst x := if Nat.beq x nv0 then some cc else none
              (probeOp I r0 r1 v0 v1 fArg fDst none nv0 opN vh).bind fun cl =>
                if FlagMask.disjoint cm cl then some (lockVhArr ip vh cl stAcc) else none
          | .fcmp _ (.float _) .bool _, _ =>
            let fDst x := if Nat.beq x nv0 then some cc else none
            (probeOp I r0 r1 v0 v1 fArg fDst none nv0 opN .default).bind fun cl =>
              if FlagMask.disjoint cm cl then some (lockVhArr ip .default cl stAcc) else none
          | .not .bool, (.var _, ()) =>
            let fDst z := if Nat.beq z nv0 then some cc else none
            (probeOp I r0 r1 v0 v1 fArg fDst none nv0 opN .default).bind fun cl =>
              if FlagMask.disjoint cm cl then some (lockVhArr ip .default cl stAcc) else none
          | .addc _, (_, _, cin, _)
          | .subb _, (_, _, cin, _) =>
            let vhs :=
              if locked then [stAcc.variant.getD ip .default]
              else if hasOther then [.adcx, .adox, .default] else [.default, .adcx, .adox]
            let tryVh (immF : Option I.Cond) (vh : VariantHint) :=
              let fDst x := if Nat.beq x (nv0 + 1) then some cc else none
              (probeOp I r0 r1 v0 v1 fArg fDst immF nv0 opN vh).bind fun cl =>
                if FlagMask.disjoint cm cl then some cl else none
            let tryPlain (vs : List VariantHint) :=
              vs.lfindSome? fun vh => (tryVh none vh).map (lockVhArr ip vh · stAcc)
            let tryClr (vs : List VariantHint) (skipCl? : Option FlagMask) :=
              vs.lfindSome? fun vh =>
                let immF := if I.gpr.zeroFlags.contains cc then some cc else none
                (tryVh immF vh).bind fun cl =>
                  if skipCl? == some cl then none
                  else
                    (placeOrHoistClearCore I r0 r1 v0 v1 conds isCandArr s0 ra cc ip varSet
                      stAcc badDistinct allowDistinct).map (lockVhArr ip vh cl ·)
            match cin with
            | .imm false =>
              if hasOther then
                match tryVh none .default with
                | some clPlain =>
                  tryClr (vhs.lfilter (· != .default)) (some clPlain) <|>
                    tryPlain vhs <|> tryClr (vhs.lfilter (· == .default)) none
                | none => tryClr vhs none <|> tryPlain vhs
              else tryPlain vhs <|> tryClr vhs none
            | _ => tryPlain vhs
          | _, _ => none
        | _ => none) (some st)
    let st2? := st1?.bind fun st1 => vars.lfoldl (fun acc? v => acc?.bind fun stAcc =>
      (ra.usesOf.getD v []).lfoldl (fun ac? ip_u => ac?.bind fun stU =>
        match s0.nodeAt.getD ip_u none with
        | some (.let_ _ _ nv0 ts op _) =>
          let { sig := _, code, args := _ } := op
          match code with
          | .addc _ | .subb _ =>
            let cOut := nv0 + 1
            if varSet.contains cOut then some stU else
              let vhs :=
                if (stU.lockedClob.get? ip_u).isSome then [stU.variant.getD ip_u .default]
                else [.default, .adcx, .adox]
              let fDst := match stU.flagHome.getD cOut none with
                | some co => (fun x => if Nat.beq x cOut then some co else none)
                | none => (fun _ => none)
              let ok := vhs.lany fun vh =>
                (probeOp I r0 r1 v0 v1 fArg fDst none nv0 op vh).isSome ||
                  (isCandArr.getD cOut false && conds.lany fun co =>
                    let fDst' x := if Nat.beq x cOut then some co else none
                    (probeOp I r0 r1 v0 v1 fArg fDst' none nv0 op vh).isSome)
              if ok then some stU else none
          | .not .bool =>
            if varSet.contains nv0 then some stU else
              let vh := stU.variant.getD ip_u .default
              let ok := match stU.flagHome.getD nv0 none with
                | some co =>
                  let fDst z := if Nat.beq z nv0 then some co else none
                  (probeOp I r0 r1 v0 v1 fArg fDst none nv0 op vh).isSome
                | none =>
                  (probeOp I r0 r1 v0 v1 fArg (fun _ => none) none nv0 op vh).isSome ||
                    (isCandArr.getD nv0 false && conds.lany fun co =>
                      let fDst' z := if Nat.beq z nv0 then some co else none
                      (probeOp I r0 r1 v0 v1 fArg fDst' none nv0 op vh).isSome)
              if ok then some stU else none
          | _ =>
            let vh := stU.variant.getD ip_u .default
            if (probeOp I r0 r1 v0 v1 fArg (stU.flagHome.getD · none) none nv0 op vh).isSome then
              some stU
            else none
        | some (.jump ..) => if stU.clearAt.contains ip_u then none else some stU
        | _ => some stU) (some stAcc)) (some st1)
    let st3? := st2?.bind fun st2 => liveIps.lfoldl (fun acc? ip' => acc?.bind fun stAcc =>
      if stAcc.clearAt.contains ip' then none else
        let liveOther := (ra.liveAfter.getD ip' []).lfilter (!varSet.contains ·)
        let req := I.gpr.condReads cc ||| maskOfArr stAcc.flagHome liveOther
        let fArgAcc x := if varSet.contains x then some cc else stAcc.flagHome.getD x none
        probeInterveningCore I r0 r1 v0 v1 conds isCandArr s0 ra fArgAcc req ip' stAcc
          badDistinct allowDistinct)
      (some st2)
    let st4? := st3?.bind fun st3 =>
      vars.lfoldl (fun acc? p =>
        (s0.immFalseByParam.getD p []).lfoldl (fun acc2? ipJ => acc2?.bind fun stAcc =>
          placeOrHoistClearCore I r0 r1 v0 v1 conds isCandArr s0 ra cc ipJ varSet stAcc
            badDistinct allowDistinct) acc?)
        (some st3)
    st4?.map fun st4 =>
      { st4 with flagHome := vars.lfoldl (fun fh v => fh.set! v (some cc)) st4.flagHome }

private def tryColorWebArr (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (isCandArr : Array Bool) (s0 : ScanArrInfo) (ra : RangeArrInfo) (vars : List Nat)
    (st : FlagArrSt I.Cond) (badDistinct : Std.HashSet Nat := {}) :
    Option (FlagArrSt I.Cond) :=
  tryColorWebCore I r0 r1 v0 v1 conds isCandArr s0 ra vars st badDistinct true

partial def ufFindArr (rep : Array Nat) (x : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, c => c
    | f + 1, c =>
      let p := rep.getD c c
      if Nat.beq p c then c else go f p
  go 64 x

private def colorRoundArr (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (lTrie : Trie (List Nat)) (t : Tree) (s0 : ScanArrInfo) (isCandArr : Array Bool)
    (baseLi? baseLa? : Option (Array (List Nat)) := none)
    (badDistinct : Std.HashSet Nat := {}) :
    FlagArrSt I.Cond × List Nat × Array (List Nat) × Array (List Nat) :=
  let initR : RangeArrInfo := {
    prevIp := Array.replicate s0.nip none,
    anchorOf := Array.replicate s0.nip none,
    liveIn := Array.replicate s0.nip [],
    liveAfter := Array.replicate s0.nip [],
    hoistBlocked := Array.replicate s0.nip false,
    usesOf := Array.replicate s0.nv [],
    interf := Array.replicate s0.nv [],
    varLiveIps := Array.replicate s0.nv [] }
  let hashDedup (xs : List Nat) : List Nat := dedup xs
  let ra0 := scanRangesArr s0 isCandArr lTrie baseLi? baseLa? none none t initR
  let interfDedup := ra0.interf.lmap fun xs => if xs.length > 4 then hashDedup xs else xs
  let ra := { ra0 with interf := interfDedup }
  let rep0 : Array Nat := (List.range s0.nv).toArray
  let rep := s0.jumpEdges.lfoldl (fun rep (p, v) =>
    if isCandArr.getD p false && isCandArr.getD v false then
      let rp := ufFindArr rep p; let rv := ufFindArr rep v
      if Nat.beq rp rv then rep else rep.set! rp rv
    else rep) rep0
  let cands := (List.range s0.nv).lfilter (isCandArr.getD · false)
  let groupsRev := cands.lfoldl (fun (g : Array (List Nat)) x =>
    let r := ufFindArr rep x
    pushArrList g r x) (Array.replicate s0.nv [])
  let roots := hashDedup (cands.lmap (ufFindArr rep))
  let (bpWebs, locWebs) := roots.lfoldl (fun (bps, locs) r =>
    let vs := (groupsRev.getD r []).reverse
    if vs.lany (s0.isBParam.getD · false) then (vs :: bps, locs)
    else (bps, (s0.defIp.getD (vs.headD 0) none |>.getD 0, vs) :: locs)) ([], [])
  let st0 : FlagArrSt I.Cond := { flagHome := Array.replicate s0.nv none }
  let closedBpSubsets (vs : List Nat) (bpsIn : List Nat) : List (List Nat) :=
    let rec bfs : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
      | 0, _, seen | _, [], seen => seen
      | fuel + 1, cur :: rest, seen =>
        let (rest', seen') := s0.jumpEdges.lfoldl (fun (q, sn) (p, v) =>
          if Nat.beq p cur && !sn.contains v then (v :: q, sn.insert v) else (q, sn)) (rest, seen)
        bfs fuel rest' seen'
    let isCycleBp (bp : Nat) : Bool :=
      let rec fwd : Nat → List Nat → Std.HashSet Nat → Bool
        | 0, _, _ | _, [], _ => false
        | fuel + 1, cur :: rest, seen =>
          if s0.jumpEdges.lany (fun (p, v) => Nat.beq p bp && Nat.beq v cur) then true
          else
            let nexts := (ra.usesOf.getD cur []).lfilterMap fun u =>
              match s0.nodeAt.getD u none with
              | some (.let_ _ _ nv0 _ op _) =>
                let { sig := _, code, args := _ } := op
                match code with
                | .addc _ | .subb _ => some (nv0 + 1)
                | .not .bool => some nv0
                | _ => none
              | _ => none
            let nexts := s0.jumpEdges.lfoldl (fun acc (p, v) =>
              if Nat.beq v cur then p :: acc else acc) nexts
            let (rest', seen') := nexts.lfoldl (fun (q, sn) nxt =>
              if !sn.contains nxt then (nxt :: q, sn.insert nxt) else (q, sn)) (rest, seen)
            fwd fuel rest' seen'
      fwd 32 [bp] (({} : Std.HashSet Nat).insert bp)
    let subs := bpsIn.lfilterMap fun bp =>
      let sn := bfs (vs.length + 1) [bp] (({} : Std.HashSet Nat).insert bp)
      let sub := vs.lfilter sn.contains
      let closed := Nat.beq sub.length sn.size && Nat.blt sub.length vs.length
      if closed then some (isCycleBp bp, sub) else none
    (subs.mergeSort (fun (ca, a) (cb, b) =>
      (ca && !cb) || (ca == cb && Nat.ble b.length a.length))).lmap Prod.snd
  let st1 := bpWebs.lfoldl (fun st vs =>
    if vs.lany (fun v => (st.flagHome.getD v none).isSome) then st else
      match tryColorWebArr I r0 r1 v0 v1 conds isCandArr s0 ra vs st badDistinct with
      | some st' => st'
      | none =>
        let bpsIn := vs.lfilter (s0.isBParam.getD · false)
        let stSub :=
          if Nat.ble bpsIn.length 1 then st
          else (closedBpSubsets vs bpsIn).lfoldl (fun stAcc sub =>
            if sub.lany (fun v => (stAcc.flagHome.getD v none).isSome) then stAcc
            else (tryColorWebArr I r0 r1 v0 v1 conds isCandArr s0 ra sub stAcc badDistinct).getD
              stAcc) st
        let stEnd := (vs.lfilter fun v => !s0.isBParam.getD v false &&
            (stSub.flagHome.getD v none).isNone).lfoldl (fun stAcc v =>
          (tryColorWebArr I r0 r1 v0 v1 conds isCandArr s0 ra [v] stAcc badDistinct).getD
            stAcc) stSub
        let failed' := vs.lfoldl (fun f v =>
          if (stEnd.flagHome.getD v none).isNone then f.insert v else f) stEnd.failed
        { stEnd with failed := failed' }) st0
  let st2 := ((locWebs.mergeSort (fun a b => a.1 ≤ b.1)).lmap Prod.snd).lfoldl (fun st vs =>
    if vs.lany (fun v => (st.flagHome.getD v none).isSome) then st
    else match tryColorWebArr I r0 r1 v0 v1 conds isCandArr s0 ra vs st badDistinct with
      | some st' => st'
      | none =>
        { st with failed := vs.lfoldl (fun f v => f.insert v) st.failed }) st1
  (st2, cands, ra0.liveIn, ra0.liveAfter)

partial def jumpHasFlagImm {C : Type} (fh : Array (Option C)) :
    {ts : List Ty} → Tup (Arg VNat) ts → List Nat → Bool
  | [], (), _ | _ :: _, _, [] => false
  | _ :: _, (.imm _, as), p :: ps => (fh.getD p none).isSome || jumpHasFlagImm fh as ps
  | _ :: _, (.var _, as), _ :: ps => jumpHasFlagImm fh as ps

partial def computeDeadFlagsArr {C : Type} (fh : Array (Option C)) (bparams : Trie (List Nat)) :
    Tree → Array Bool → Array Bool
  | .let_ lv ip _ _ _ k, acc =>
    computeDeadFlagsArr fh bparams k
      (setArrBool acc ip (!(lv.lany fun x => (fh.getD x none).isSome)))
  | .load lv ip _ _ _ k, acc | .store lv ip _ _ _ k, acc | .skip lv ip k, acc
  | .call lv ip _ _ _ _ _ k, acc =>
    computeDeadFlagsArr fh bparams k
      (setArrBool acc ip (!(lv.lany fun x => (fh.getD x none).isSome)))
  | .jnz lv ip _ _ t e, acc =>
    computeDeadFlagsArr fh bparams t
      (computeDeadFlagsArr fh bparams e
        (setArrBool acc ip (!(lv.lany fun x => (fh.getD x none).isSome))))
  | .jump lv ip j _ args, acc =>
    let liveFh := lv.lany fun x => (fh.getD x none).isSome
    let paramFh := jumpHasFlagImm fh args (bparams.getD j [])
    setArrBool acc ip (!(liveFh || paramFh))
  | .ret lv ip _ _, acc | .exit lv ip _ _ _, acc =>
    setArrBool acc ip (!(lv.lany fun x => (fh.getD x none).isSome))
  | .group _ bs k, acc =>
    foldTB (fun a _ _ b => computeDeadFlagsArr fh bparams b a)
      (computeDeadFlagsArr fh bparams k acc) bs
  | .stop _, acc => acc

def computeDeadFlagsArrB {C : Type} (fh : Array (Option C)) (bparams : Trie (List Nat))
    (bs : TreeBlocks) (acc : Array Bool) : Array Bool :=
  foldTB (fun a _ _ b => computeDeadFlagsArr fh bparams b a) acc bs

partial def hasNextCmpVar (avail : List Nat) (extSrc : Trie Nat) : Tree → Bool
  | .let_ _ _ nv0 _ op k =>
    if isBitsCmp op then (cmpReuseVars extSrc op).lany avail.contains
    else
      let extSrc' := nextExtSrc extSrc nv0 op
      match opReuseFlagAction extSrc' nv0 op [] with
      | some _ => hasNextCmpVar avail extSrc' k
      | none => false
  | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .skip _ _ k => hasNextCmpVar avail extSrc k
  | .jnz _ _ _ _ t e => hasNextCmpVar avail extSrc t || hasNextCmpVar avail extSrc e
  | _ => false

partial def nextCmpEmptyGo : Tree → Array (Option (List Nat)) →
    Option (List Nat) × Array (Option (List Nat))
  | .let_ _ ip nv0 _ op k, arr =>
    let (kRes, arr1) := nextCmpEmptyGo k arr
    let res : Option (List Nat) :=
      if isBitsCmp op then some (cmpReuseVars .empty op)
      else
        let ext1 := nextExtSrc .empty nv0 op
        match ext1 with
        | .empty =>
          match opReuseFlagAction .empty nv0 op [] with
          | some _ => kRes
          | none => some []
        | _ => none
    (res, arr1.set! ip res)
  | .load _ ip _ _ _ k, arr | .store _ ip _ _ _ k, arr =>
    let (kRes, arr1) := nextCmpEmptyGo k arr
    (kRes, arr1.set! ip kRes)
  | .skip _ _ k, arr => nextCmpEmptyGo k arr
  | .jnz _ ip _ _ l r, arr =>
    let (lRes, arr1) := nextCmpEmptyGo l arr
    let (rRes, arr2) := nextCmpEmptyGo r arr1
    let res := match lRes, rRes with
      | some lv, some rv => some (union lv rv)
      | _, _ => none
    (res, arr2.set! ip res)
  | .group _ bs k, arr =>
    let arr1 := foldTB (fun a _ _ b => (nextCmpEmptyGo b a).2) arr bs
    (some [], (nextCmpEmptyGo k arr1).2)
  | _, arr => (some [], arr)

def nextCmpEmptyGoB (bs : TreeBlocks) (arr : Array (Option (List Nat))) :
    Array (Option (List Nat)) :=
  foldTB (fun a _ _ b => (nextCmpEmptyGo b a).2) arr bs

def nextCmpEmptyArr (t : Tree) (nip : Nat) : Array (Option (List Nat)) :=
  (nextCmpEmptyGo t (Array.replicate nip none)).2

def protectIpArr (emptyArr : Array (Option (List Nat))) (avail : List Nat)
    (extSrc : Trie Nat) (ip : Nat) (t : Tree) (df : Array Bool) : Array Bool :=
  if avail.isEmpty || !df.getD ip false then df
  else
    let hit := match extSrc, emptyArr.getD ip none with
      | .empty, some vs => vs.lany avail.contains
      | _, _ => hasNextCmpVar avail extSrc t
    if hit then setArrBool df ip false else df

partial def protectReuseFlagsArr (emptyArr : Array (Option (List Nat))) (avail : List Nat)
    (extSrc : Trie Nat) : Tree → Array Bool → Array Bool
  | t@(.let_ _ ip nv0 _ op k), df =>
    let df1 := protectIpArr emptyArr avail extSrc ip t df
    let extSrc1 := nextExtSrc extSrc nv0 op
    let avail1 := (opReuseFlagAction extSrc1 nv0 op avail).getD []
    protectReuseFlagsArr emptyArr avail1 extSrc1 k df1
  | t@(.load _ ip _ _ _ k), df =>
    protectReuseFlagsArr emptyArr avail extSrc k (protectIpArr emptyArr avail extSrc ip t df)
  | t@(.store _ ip _ _ _ k), df =>
    protectReuseFlagsArr emptyArr avail extSrc k (protectIpArr emptyArr avail extSrc ip t df)
  | .skip _ _ k, df => protectReuseFlagsArr emptyArr avail extSrc k df
  | t@(.jnz _ ip _ _ l r), df =>
    protectReuseFlagsArr emptyArr avail extSrc r
      (protectReuseFlagsArr emptyArr avail extSrc l
        (protectIpArr emptyArr avail extSrc ip t df))
  | .call _ _ _ _ _ _ _ k, df => protectReuseFlagsArr emptyArr [] extSrc k df
  | .group _ bs k, df =>
    foldTB (fun d _ _ b => protectReuseFlagsArr emptyArr [] .empty b d)
      (protectReuseFlagsArr emptyArr [] extSrc k df) bs
  | _, df => df

def protectReuseFlagsArrB (emptyArr : Array (Option (List Nat)))
    (bs : TreeBlocks) (df : Array Bool) : Array Bool :=
  foldTB (fun d _ _ b => protectReuseFlagsArr emptyArr [] .empty b d) df bs


private partial def maxKeyT {α : Type} : Trie α → Nat → Nat → Nat → Nat
  | .empty, _, _, m => m
  | .node vo e o, k, st, m =>
    let m1 := match vo with | some _ => max m (k + 1) | none => m
    maxKeyT o (k + 2 * st) (st * 2) (maxKeyT e (k + st) (st * 2) m1)

private partial def foldT {α β : Type} [Inhabited β] (f : β → Nat → α → β) :
    Trie α → Nat → Nat → β → β
  | .empty, _, _, a => a
  | .node vo e o, k, st, a =>
    let a1 := match vo with | some v => f a k v | none => a
    foldT f o (k + 2 * st) (st * 2) (foldT f e (k + st) (st * 2) a1)

private def trieToOptArr {α : Type} (n : Nat) (t : Trie α) : Array (Option α) :=
  foldT (fun a i v => if h : i < a.size then a.set i (some v) else a) t 0 1 (Array.replicate n none)

private def trieToArrD {α : Type} (n : Nat) (d : α) (t : Trie α) : Array α :=
  foldT (fun a i v => if h : i < a.size then a.set i v else a) t 0 1 (Array.replicate n d)

private def trieToHM {α : Type} (t : Trie α) : Std.HashMap Nat α :=
  foldT (fun m k v => m.insert k v) t 0 1 {}

private def trieToHS (t : Trie Bool) : Std.HashSet Nat :=
  foldT (fun s k b => if b then s.insert k else s) t 0 1 {}

private partial def arrIdxFold {α β : Type} [Inhabited β] (a : Array α) (init : β)
    (f : β → Nat → α → β) : β := go 0 init where
  go i acc := if h : i < a.size then go (i + 1) (f acc i a[i]) else acc

private def arrOptToTrie {α : Type} (a : Array (Option α)) : Trie α :=
  arrIdxFold a .empty fun t i v? => match v? with | some v => t.insert i v | none => t

private def arrBoolToTrie (a : Array Bool) : Trie Bool :=
  arrIdxFold a .empty fun t i b => if b then t.insert i true else t

private def arrListToTrie (dedupL : Bool) (a : Array (List Nat)) : Trie (List Nat) :=
  arrIdxFold a .empty fun t i xs =>
    if xs.isEmpty then t else t.insert i (if dedupL then dedup xs else xs)

private partial def maxVarTree : Tree → Nat → Nat
  | .let_ lv _ nv0 ts _ k, m =>
    maxVarTree k (lv.lfoldl (fun a v => max a (v + 1)) (max m (nv0 + ts.length + 1)))
  | .load lv _ x _ _ k, m => maxVarTree k (lv.lfoldl (fun a v => max a (v + 1)) (max m (x + 1)))
  | .store lv _ _ _ _ k, m | .skip lv _ k, m =>
    maxVarTree k (lv.lfoldl (fun a v => max a (v + 1)) m)
  | .call lv _ nv0 _ _ bs _ k, m =>
    maxVarTree k (lv.lfoldl (fun a v => max a (v + 1)) (max m (nv0 + bs.length + 1)))
  | .jnz lv _ c _ t e, m =>
    maxVarTree e (maxVarTree t (lv.lfoldl (fun a v => max a (v + 1)) (max m (c + 1))))
  | .jump lv _ _ _ _, m | .ret lv _ _ _, m | .exit lv _ _ _ _, m =>
    lv.lfoldl (fun a v => max a (v + 1)) m
  | .group _ bs k, m =>
    foldTB (fun a _ ps b => maxVarTree b (ps.lfoldl (fun r (p, _) => max r (p + 1)) a))
      (maxVarTree k m) bs
  | .stop _, m => m

private def scanInfoDims (s : ScanInfo) (nv0 nip0 : Nat) : Nat × Nat :=
  let nv := max nv0 (max (maxKeyT s.badFlag 0 1 0) (max (maxKeyT s.isBParam 0 1 0)
    (max (maxKeyT s.defIp 0 1 0) (max (maxKeyT s.usesOf 0 1 0)
      (max (maxKeyT s.interf 0 1 0) (maxKeyT s.varLiveIps 0 1 0))))))
  let nip := max nip0 (max (maxKeyT s.nodeAt 0 1 0) (max (maxKeyT s.prevIp 0 1 0)
    (max (maxKeyT s.anchorOf 0 1 0) (max (maxKeyT s.liveIn 0 1 0)
      (max (maxKeyT s.liveAfter 0 1 0) (maxKeyT s.hoistBlocked 0 1 0))))))
  let nv := s.jumpEdges.lfoldl (fun m (p, v) => max m (max (p + 1) (v + 1))) nv
  let (nv, nip) := s.immFalseJumps.lfoldl
    (fun (mv, mi) (ip, _, p) => (max mv (p + 1), max mi (ip + 1))) (nv, nip)
  (nv, nip)

private def scanInfoToArr (s : ScanInfo) (nv nip : Nat) : ScanArrInfo × RangeArrInfo :=
  let (ifi, ifp) := s.immFalseJumps.reverse.lfoldl
    (fun (ai, ap) (ip, _, p) => (pushArrList ai ip p, pushArrList ap p ip))
    (Array.replicate nip [], Array.replicate nv [])
  ({ nv, nip, badFlag := trieToArrD nv false s.badFlag,
     isBParam := trieToArrD nv false s.isBParam, defIp := trieToOptArr nv s.defIp,
     nodeAt := trieToOptArr nip s.nodeAt, jumpEdges := s.jumpEdges,
     immFalseJumps := s.immFalseJumps, immFalseByIp := ifi, immFalseByParam := ifp },
   { prevIp := trieToOptArr nip s.prevIp, anchorOf := trieToOptArr nip s.anchorOf,
     liveIn := trieToArrD nip [] s.liveIn, liveAfter := trieToArrD nip [] s.liveAfter,
     hoistBlocked := trieToArrD nip false s.hoistBlocked,
     usesOf := trieToArrD nv [] s.usesOf, interf := trieToArrD nv [] s.interf,
     varLiveIps := trieToArrD nv [] s.varLiveIps })

private def arrToScanInfo (s0 : ScanArrInfo) (ra : RangeArrInfo) : ScanInfo :=
  { badFlag := arrBoolToTrie s0.badFlag, isBParam := arrBoolToTrie s0.isBParam,
    hoistBlocked := arrBoolToTrie ra.hoistBlocked, defIp := arrOptToTrie s0.defIp,
    prevIp := arrOptToTrie ra.prevIp, anchorOf := arrOptToTrie ra.anchorOf,
    nodeAt := arrOptToTrie s0.nodeAt, jumpEdges := s0.jumpEdges,
    immFalseJumps := s0.immFalseJumps, liveIn := arrListToTrie false ra.liveIn,
    liveAfter := arrListToTrie false ra.liveAfter, usesOf := arrListToTrie true ra.usesOf,
    interf := arrListToTrie true ra.interf, varLiveIps := arrListToTrie true ra.varLiveIps }

private def flagStToArr {C : Type} (nv : Nat) (st : FlagState C) : FlagArrSt C :=
  { flagHome := trieToOptArr nv st.flagHome, variant := trieToHM st.variant,
    clearAt := trieToHS st.clearAt, lockedClob := trieToHM st.lockedClob }

private def arrToFlagSt {C : Type} (st : FlagArrSt C) : FlagState C :=
  { flagHome := arrOptToTrie st.flagHome,
    variant := st.variant.fold (fun m k v => m.insert k v) .empty,
    clearAt := st.clearAt.fold (fun m k => m.insert k true) .empty,
    lockedClob := st.lockedClob.fold (fun m k v => m.insert k v) .empty }

private def predToArr (nv : Nat) (p : Nat → Bool) : Array Bool :=
  (List.range nv).lfoldl (fun a x => if p x then setArrBool a x true else a)
    (Array.replicate nv false)

def scanDefs (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (isBool : Nat → Bool) (bparams : Trie (List Nat)) (t : Tree) (s : ScanInfo) : ScanInfo :=
  let nvBp := foldT (fun m _ ps => ps.lfoldl (fun a p => max a (p + 1)) m) bparams 0 1 0
  let (nv, nip) := scanInfoDims s (max (maxVarTree t 0) nvBp) (maxIpTree t 0)
  let (s0, ra) := scanInfoToArr s nv nip
  arrToScanInfo (scanDefsArr I r0 r1 v0 v1 conds (predToArr nv isBool) bparams t s0) ra

def scanDefsB (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (isBool : Nat → Bool) (bparams : Trie (List Nat)) (bs : TreeBlocks) (s : ScanInfo) :
    ScanInfo :=
  foldTB (fun sc _ ps b =>
    let bp := ps.lfoldl (fun t (p, ty) => if ty == .bool then t.insert p true else t) sc.isBParam
    scanDefs I r0 r1 v0 v1 conds isBool bparams b { sc with isBParam := bp }) s bs

def scanRanges (isCand : Nat → Bool) (lTrie : Trie (List Nat))
    (prev? anchor? : Option Nat) (t : Tree) (s : ScanInfo) : ScanInfo :=
  let nvL := foldT (fun m _ xs => xs.lfoldl (fun a x => max a (x + 1)) m) lTrie 0 1 0
  let (nv, nip) := scanInfoDims s (max (maxVarTree t 0) nvL) (maxIpTree t 0)
  let (s0, ra0) := scanInfoToArr s nv nip
  arrToScanInfo s0 (scanRangesArr s0 (predToArr nv isCand) lTrie none none prev? anchor? t ra0)

def scanRangesB (isCand : Nat → Bool) (lTrie : Trie (List Nat)) (bs : TreeBlocks) (s : ScanInfo) :
    ScanInfo :=
  foldTB (fun sc _ ps b =>
    let pC := (ps.lmap Prod.fst).lfilter isCand
    let bC := b.lv.lfilter isCand
    let interf := pC.lfoldl (fun t p => addInterfList (addInterfList t p bC) p pC) sc.interf
    scanRanges isCand lTrie none none b { sc with interf := interf }) s bs

def probeIntervening (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (isCand : Nat → Bool) (info : ScanInfo) (fArg : Nat → Option I.Cond) (reqMask : FlagMask)
    (ip : Nat) (st : FlagState I.Cond) : Option (FlagState I.Cond) :=
  let (nv, nip) := scanInfoDims info (maxKeyT st.flagHome 0 1 0) (ip + 1)
  let (s0, ra) := scanInfoToArr info nv nip
  (probeInterveningCore I r0 r1 v0 v1 conds (predToArr nv isCand) s0 ra fArg reqMask ip
    (flagStToArr nv st) {} false).map arrToFlagSt

private def placeOrHoistClear (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (conds : List I.Cond) (isCand : Nat → Bool) (info : ScanInfo) (cc : I.Cond) (ip : Nat)
    (extraLive : Std.HashSet Nat) (st : FlagState I.Cond) : Option (FlagState I.Cond) :=
  let (nv, nip) := scanInfoDims info (maxKeyT st.flagHome 0 1 0) (ip + 1)
  let (s0, ra) := scanInfoToArr info nv nip
  (placeOrHoistClearCore I r0 r1 v0 v1 conds (predToArr nv isCand) s0 ra cc ip extraLive
    (flagStToArr nv st) {} false).map arrToFlagSt

def tryColorWeb (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (isCand : Nat → Bool) (info : ScanInfo) (vars : List Nat) (st : FlagState I.Cond) :
    Option (FlagState I.Cond) :=
  let nvV := vars.lfoldl (fun m v => max m (v + 1)) (maxKeyT st.flagHome 0 1 0)
  let (nv, nip) := scanInfoDims info nvV 0
  let (s0, ra) := scanInfoToArr info nv nip
  (tryColorWebCore I r0 r1 v0 v1 conds (predToArr nv isCand) s0 ra vars
    (flagStToArr nv st) {} false).map arrToFlagSt

def computeDeadFlags {C : Type} (fh : Trie C) (bparams : Trie (List Nat))
    (t : Tree) (acc : Trie Bool) : Trie Bool :=
  let nv := max (maxKeyT fh 0 1 0) (maxVarTree t 0)
  let nip := max (maxIpTree t 0) (maxKeyT acc 0 1 0)
  arrBoolToTrie (computeDeadFlagsArr (trieToOptArr nv fh) bparams t (trieToArrD nip false acc))

def computeDeadFlagsB {C : Type} (fh : Trie C) (bparams : Trie (List Nat))
    (bs : TreeBlocks) (acc : Trie Bool) : Trie Bool :=
  foldTB (fun a _ _ b => computeDeadFlags fh bparams b a) acc bs

def protectReuseFlags (avail : List Nat) (extSrc : Trie Nat) (t : Tree) (df : Trie Bool) :
    Trie Bool :=
  let nip := max (maxIpTree t 0) (maxKeyT df 0 1 0)
  arrBoolToTrie (protectReuseFlagsArr #[] avail extSrc t (trieToArrD nip false df))

def protectReuseFlagsB (bs : TreeBlocks) (df : Trie Bool) : Trie Bool :=
  foldTB (fun d _ _ b => protectReuseFlags [] .empty b d) df bs

partial def ufFind (rep : Trie Nat) (x : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, c => c
    | f + 1, c => match rep.find? c with
      | some p => if Nat.beq p c then c else go f p
      | none => c
  go 64 x

/-- One coloring round with candidates `isCand`; returns the final state and the candidates. -/
def colorRound (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (nv : Nat) (lTrie : Trie (List Nat)) (t : Tree) (s0 : ScanInfo) (bf : Trie Bool)
    (isCand : Nat → Bool) : FlagState I.Cond × List Nat :=
  let info := scanRanges isCand lTrie none none t { s0 with badFlag := bf }
  let rep := info.jumpEdges.lfoldl (fun rep (p, v) =>
    if isCand p && isCand v then
      let rp := ufFind rep p; let rv := ufFind rep v
      if Nat.beq rp rv then rep else rep.insert rp rv
    else rep) (.empty : Trie Nat)
  let cands := (List.range nv).lfilter isCand
  let groups := cands.lfoldl
    (fun (g : Trie (List Nat)) x => let r := ufFind rep x; g.insert r (g.getD r [] ++ [x]))
    .empty
  let (bpWebs, locWebs) := (dedup (cands.lmap (ufFind rep))).lfoldl (fun (bps, locs) r =>
    let vs := groups.getD r []
    if vs.lany (info.isBParam.getD · false) then (vs :: bps, locs)
    else (bps, (info.defIp.getD (vs.headD 0) 0, vs) :: locs)) ([], [])
  let st1 := bpWebs.lfoldl (fun st vs =>
    if vs.lany (fun v => (st.flagHome.find? v).isSome) then st else
      match tryColorWeb I r0 r1 v0 v1 conds isCand info vs st with
      | some st' => st'
      | none =>
        (vs.lfilter (!info.isBParam.getD · false)).lfoldl (fun stAcc v =>
          (tryColorWeb I r0 r1 v0 v1 conds isCand info [v] stAcc).getD stAcc) st) {}
  let st2 := ((locWebs.mergeSort (fun a b => a.1 ≤ b.1)).lmap Prod.snd).lfoldl (fun st vs =>
    if vs.lany (fun v => (st.flagHome.find? v).isSome) then st
    else (tryColorWeb I r0 r1 v0 v1 conds isCand info vs st).getD st) st1
  (st2, cands)

partial def jumpHasFlagImmTrie {C : Type} (fh : Trie C) :
    {ts : List Ty} → Tup (Arg VNat) ts → List Nat → Bool
  | [], (), _ | _ :: _, _, [] => false
  | _ :: _, (.imm _, as), p :: ps => (fh.find? p).isSome || jumpHasFlagImmTrie fh as ps
  | _ :: _, (.var _, as), _ :: ps => jumpHasFlagImmTrie fh as ps

/-- Mark each instruction pointer `ip` whose live-in set contains no flag-homed variable
(nor a flag-homed target block parameter receiving an `.imm` argument on `.jump`) as safe
for flag-clobbering zero-idiom materialization (`Hints.deadFlags`). -/
partial def arrayToDeadTrie (df : Array Bool) : Trie Bool :=
  let rec go (ip : Nat) (t : Trie Bool) : Trie Bool :=
    if h : ip < df.size then go (ip + 1) (if df[ip] then t.insert ip true else t) else t
  go 0 .empty

/-- True when `I` supports a 1-for-1 flag-free `.noFlags` variant for 32/64-bit `.add`/`.sub`/`.and`
(true on Arm64 via `armUsePlainBin`, false on x86-64). -/
def isaHasPlainBinNoFlags (I : Isa) (r0 r1 : I.Reg) : Bool :=
  match I.gpr.op (.add (.bits 64)) (.gpr r0, .gpr r1, ()) (.gpr r0, ()) .default,
        I.gpr.op (.add (.bits 64)) (.gpr r0, .gpr r1, ()) (.gpr r0, ()) .noFlags with
  | some (dDef, mDef), some (dNf, mNf) =>
    !(mDef == FlagMask.none) && (mNf == FlagMask.none) && Nat.ble dNf.length dDef.length
  | _, _ => false

/-- True when `op` is a 32/64-bit `.add`/`.sub`/`.and` eligible for `.noFlags` on Arm64. -/
def isArmFlagAluOp {ts : List Ty} (op : Op Rega.VNat ts) : Bool :=
  let { sig := _, code, args := _ } := op
  match code with
  | .add (.bits w) | .sub (.bits w) | .and (.bits w) => Nat.beq w 32 || Nat.beq w 64
  | _ => false

/-- Populate `.noFlags` on dead-flag 32/64-bit `.add`/`.sub`/`.and` ops when `variant[ip]` is
unset and `nv0` does not feed a downstream zero-compare (`armAluZeroOut?`). -/
partial def fillDeadNoFlags (df : Array Bool) : Tree → Trie VariantHint → Trie VariantHint
  | .let_ _ ip nv0 _ op k, vh =>
    let vh1 :=
      if df.getD ip false && (vh.find? ip).isNone && isArmFlagAluOp op &&
          !hasNextZeroCmpVar [nv0] .empty k then
        vh.insert ip .noFlags
      else vh
    fillDeadNoFlags df k vh1
  | .load _ _ _ _ _ k, vh | .store _ _ _ _ _ k, vh | .skip _ _ k, vh
  | .call _ _ _ _ _ _ _ k, vh => fillDeadNoFlags df k vh
  | .jnz _ _ _ _ t e, vh => fillDeadNoFlags df t (fillDeadNoFlags df e vh)
  | .group _ bs k, vh =>
    foldTB (fun a _ _ b => fillDeadNoFlags df b a) (fillDeadNoFlags df k vh) bs
  | _, vh => vh

def fillDeadNoFlagsB (df : Array Bool) (bs : TreeBlocks) (vh : Trie VariantHint) :
    Trie VariantHint :=
  foldTB (fun a _ _ b => fillDeadNoFlags df b a) vh bs

/-- True when `I` supports a dedicated flag-preserving `.mulxFast` variant on 64-bit `.umulw`
(strictly narrower flag clobber than `.default`: `true` on x86-64 `mulx`, `false` on Arm64). -/
def isaHasMulxFast (I : Isa) (r0 r1 : I.Reg) : Bool :=
  if r0 == r1 then false
  else
    match I.gpr.op (.umulw 64) (.gpr r0, .gpr r1, ()) (.gpr r0, .gpr r1, ()) .default,
          I.gpr.op (.umulw 64) (.gpr r0, .gpr r1, ()) (.gpr r0, .gpr r1, ()) .mulxFast with
    | some (_, mDef), some (_, mFast) => !(mDef == FlagMask.none) && (mFast == FlagMask.none)
    | _, _ => false

/-- Unconditionally set `.mulxFast` on every unlocked `.umulw` node whose `.mulxFast` probe
succeeds (`X1`: avoids `mulq` `%rax`/`%rdx` shuffles even outside live flag webs). -/
partial def fillUmulwMulxFast (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) :
    Tree → Trie VariantHint → Trie VariantHint
  | .let_ _ ip nv0 _ op k, vh =>
    let vh1 :=
      if (vh.find? ip).isNone then
        let { sig := _, code, args := _ } := op
        match code with
        | .umulw _ =>
          if (probeOp I r0 r1 v0 v1 (fun _ => none) (fun _ => none) none nv0 op .mulxFast).isSome
          then vh.insert ip .mulxFast
          else vh
        | _ => vh
      else vh
    fillUmulwMulxFast I r0 r1 v0 v1 k vh1
  | .load _ _ _ _ _ k, vh | .store _ _ _ _ _ k, vh | .skip _ _ k, vh
  | .call _ _ _ _ _ _ _ k, vh => fillUmulwMulxFast I r0 r1 v0 v1 k vh
  | .jnz _ _ _ _ t e, vh =>
    fillUmulwMulxFast I r0 r1 v0 v1 t (fillUmulwMulxFast I r0 r1 v0 v1 e vh)
  | .group _ bs k, vh =>
    foldTB (fun a _ _ b => fillUmulwMulxFast I r0 r1 v0 v1 b a)
      (fillUmulwMulxFast I r0 r1 v0 v1 k vh) bs
  | _, vh => vh

def fillUmulwMulxFastB (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (bs : TreeBlocks) (vh : Trie VariantHint) : Trie VariantHint :=
  foldTB (fun a _ _ b => fillUmulwMulxFast I r0 r1 v0 v1 b a) vh bs

/-- Flag-web coloring to a fixpoint: a candidate left uncolored (e.g. an `.addc`/`.subb` carry-out
whose `adcx`/`adox` variant another web targeted) is demoted to a non-candidate and the round
is rerun, so no colored web relies on an unchosen variant. -/
partial def gatherFlags (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg) (conds : List I.Cond)
    (nv : Nat)
    (fnParams : List Nat) (cross : Trie Bool) (bparams : Trie (List Nat)) (tys : Trie Ty)
    (lTrie : Trie (List Nat)) (t : Tree) (badDistinct : Std.HashSet Nat := {}) :
    FlagHints I.Cond :=
  let nip := maxIpTree t 0
  let emptyNext := nextCmpEmptyArr t nip
  let doPlainNf := isaHasPlainBinNoFlags I r0 r1
  let doMulxFast := isaHasMulxFast I r0 r1
  let isBoolArr : Array Bool := Id.run do
    let mut a := Array.replicate nv false
    for x in [0:nv] do
      match tys.getD x i64 with
      | .bool => a := a.set! x true
      | _ => pure ()
    a
  let hasAnyBool := isBoolArr.lany id
  if !hasAnyBool then
    let df0 := computeDeadFlagsArr (C := I.Cond) (Array.replicate nv none) bparams t
      (Array.replicate nip false)
    let df1 := protectReuseFlagsArr emptyNext [] .empty t df0
    let vh0 := if doPlainNf then fillDeadNoFlags df1 t .empty else .empty
    let vh1 := if doMulxFast then fillUmulwMulxFast I r0 r1 v0 v1 t vh0 else vh0
    { variant := vh1, deadFlags := arrayToDeadTrie df1 }
  else
    let initS : ScanArrInfo := {
      nv, nip,
      badFlag := Array.replicate nv false,
      isBParam := Array.replicate nv false,
      defIp := Array.replicate nv none,
      nodeAt := Array.replicate nip none,
      immFalseByIp := Array.replicate nip [],
      immFalseByParam := Array.replicate nv [] }
    let s0 := scanDefsArr I r0 r1 v0 v1 conds isBoolArr bparams t initS
    let bfArr := Id.run do
      let mut bf := s0.badFlag
      for p in fnParams do
        if isBoolArr.getD p false then bf := setArrBool bf p true
      for x in [0:nv] do
        if isBoolArr[x]! && cross.getD x false then bf := bf.set! x true
      let mut rev : Array (List Nat) := Array.replicate nv []
      for (p, v) in s0.jumpEdges do
        rev := pushArrList rev v p
      let mut q : List Nat := []
      for x in [0:nv] do
        if bf[x]! && !(rev[x]!).isEmpty then
          q := x :: q
      while !q.isEmpty do
        match q with
        | [] => pure ()
        | v :: rest =>
          q := rest
          for p in rev[v]! do
            if !bf.getD p false then
              bf := setArrBool bf p true
              q := p :: q
      bf
    let baseCand : Array Bool := Id.run do
      let mut a := Array.replicate nv false
      for x in [0:nv] do
        a := a.set! x (isBoolArr[x]! && !bfArr[x]!)
      a
    let rec loop : Nat → Array Bool → Option (Array (List Nat)) → Option (Array (List Nat)) →
        FlagArrSt I.Cond
      | 0, isCand, bl?, ba? =>
        (colorRoundArr I r0 r1 v0 v1 conds lTrie t s0 isCand bl? ba? badDistinct).1
      | fuel + 1, isCand, bl?, ba? =>
        let (st, cands, li, la) :=
          colorRoundArr I r0 r1 v0 v1 conds lTrie t s0 isCand bl? ba? badDistinct
        let newFail := cands.lfilter fun x => (st.flagHome.getD x none).isNone
        if newFail.isEmpty then st
        else
          let isCand' := newFail.lfoldl (fun a x => setArrBool a x false) isCand
          loop fuel isCand' (some li) (some la)
    let st := loop (nv + 2) baseCand none none
    let df0 := computeDeadFlagsArr st.flagHome bparams t (Array.replicate nip false)
    let df1 := protectReuseFlagsArr emptyNext [] .empty t df0
    let df2 := st.clearProtected.fold (fun df ip' => setArrBool df ip' false) df1
    let fhTrie := Id.run do
      let mut fh : Trie I.Cond := .empty
      for x in [0:nv] do
        if let some cc := st.flagHome[x]! then
          fh := fh.insert x cc
      fh
    let vhTrie0 := st.variant.fold (fun m ip vh => m.insert ip vh) .empty
    let vhTrie1 := if doPlainNf then fillDeadNoFlags df0 t vhTrie0 else vhTrie0
    let vhTrie := if doMulxFast then fillUmulwMulxFast I r0 r1 v0 v1 t vhTrie1 else vhTrie1
    let clrTrie := st.clearAt.fold (fun m ip => m.insert ip true) .empty
    let distTrie := st.distinctOps.fold (fun m ip v => m.insert ip v) .empty
    { flagHome := fhTrie, variant := vhTrie, clearAt := clrTrie,
      deadFlags := arrayToDeadTrie df2, distinctOps := distTrie }

private def isFlagOnlyCmpUse (nv0 : Nat) {ts : List Ty} (op : Op VNat ts) : Bool :=
  let { sig := _, code, args } := op
  match code, args with
  | .select (.bits _), (.var c, _, _, ())
  | .select (.float _), (.var c, _, _, ()) => Nat.beq c nv0
  | _, _ => false

private def isZeroImmCopy {ts : List Ty} (op : Op VNat ts) : Bool :=
  let { sig := _, code, args } := op
  match code, args with
  | .copy (.bits _), (.imm c, ()) => c == 0#_
  | .copy .bool, (.imm false, ()) => true
  | .ofBool _, (.imm false, ()) => true
  | .bitcast (.bits _) (.bits _) _, (.imm c, ()) => c == 0#_
  | _, _ => false

private partial def checkFlagOnlyUses (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (elide deferJnz deferLea deadFlags : Trie Bool) (variant : Trie VariantHint)
    (dest : Trie I.Loc) (nv0 : Nat) (cc : I.Cond) (reqMask : FlagMask) : Tree → Bool
  | .let_ lv ip2 nv2 _ op2 k2 =>
    if !natMem nv0 lv then true
    else if natMem nv0 (opVarIds op2) && !isFlagOnlyCmpUse nv0 op2 then false
    else if !natMem nv0 k2.lv then true
    else if elide.getD ip2 false then
      checkFlagOnlyUses I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest nv0 cc
        reqMask k2
    else if I.gpr.moviDeadFlags?.isSome && deadFlags.getD ip2 false && isZeroImmCopy op2 then
      false
    else
      let vh := variant.getD ip2 .default
      let fArg := fun x =>
        if Nat.beq x nv0 then some cc
        else match dest.find? x with | some (.flag c) => some c | _ => none
      let fDst := fun x => match dest.find? x with | some (.flag c) => some c | _ => none
      match probeOp I r0 r1 v0 v1 fArg fDst none nv2 op2 vh with
      | some cl =>
        FlagMask.disjoint reqMask cl &&
          checkFlagOnlyUses I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest nv0 cc
            reqMask k2
      | none => false
  | .load lv _ _ t a k2 =>
    if !natMem nv0 lv then true
    else if natMem nv0 (argVarIds a) then false
    else if !natMem nv0 k2.lv then true
    else
      match I.gpr.load t r0 (.baseDisp r0 0) <|> v0.bind (I.vec.vload t · (.baseDisp r0 0)) with
      | some (_, cl) =>
        FlagMask.disjoint reqMask cl &&
          checkFlagOnlyUses I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest nv0 cc
            reqMask k2
      | none => false
  | .store lv _ _ v a k2 =>
    if !natMem nv0 lv then true
    else if natMem nv0 (argVarIds v) || natMem nv0 (argVarIds a) then false
    else if !natMem nv0 k2.lv then true
    else
      match I.gpr.store (.bits 64) (.gpr r0) (.baseDisp r0 0) with
      | some (_, cl) =>
        FlagMask.disjoint reqMask cl &&
          checkFlagOnlyUses I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest nv0 cc
            reqMask k2
      | none => false
  | .jnz lv _ cx _ t2 e2 =>
    if !natMem nv0 lv then true
    else if !natMem nv0 t2.lv && !natMem nv0 e2.lv then true
    else
      let okJnz := Nat.beq cx nv0 ||
        (match dest.find? cx with | some (.flag _) => true | _ => false) ||
        FlagMask.disjoint reqMask (I.gpr.jnzGpr r0 "").2
      okJnz &&
        checkFlagOnlyUses I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest nv0 cc
          reqMask t2 &&
        checkFlagOnlyUses I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest nv0 cc
          reqMask e2
  | .skip lv _ k2 =>
    if !natMem nv0 lv then true
    else
      checkFlagOnlyUses I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest nv0 cc
        reqMask k2
  | cur => !natMem nv0 cur.lv

private partial def collectFlagOnlyTree (I : Isa) (r0 r1 : I.Reg) (v0 v1 : Option I.VReg)
    (elide deferJnz deferLea deadFlags : Trie Bool) (variant : Trie VariantHint)
    (dest : Trie I.Loc) : Tree → Trie Bool → Trie Bool
  | .let_ _ ip nv0 ts op k, acc =>
    let acc1 :=
      if elide.getD ip false || deferLea.getD ip false then acc
      else match dest.find? nv0 with
        | some (.flag _) => acc
        | _ =>
          let { sig := _, code, args } := op
          match code, args with
          | .cmp co (.bits n) .bool _, (a, b, ()) =>
            if Nat.ble n 64 then
              let (co', a', b') := Rega.normCmpExpr co n a b
              let isImmImm := match a', b' with | .imm _, .imm _ => true | _, _ => false
              if isImmImm then acc
              else match I.gpr.condOfCmp? co' with
                | some cc =>
                  if checkFlagOnlyUses I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant
                      dest nv0 cc (I.gpr.condReads cc) k then
                    acc.insert ip true
                  else acc
                | none => acc
            else acc
          | _, _ => acc
    collectFlagOnlyTree I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest k acc1
  | .load _ _ _ _ _ k, acc | .store _ _ _ _ _ k, acc | .call _ _ _ _ _ _ _ k, acc
  | .skip _ _ k, acc =>
    collectFlagOnlyTree I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest k acc
  | .jnz _ _ _ _ t e, acc =>
    collectFlagOnlyTree I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest t
      (collectFlagOnlyTree I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest e acc)
  | .group _ bs k, acc =>
    foldTB (fun a _ _ b =>
      collectFlagOnlyTree I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest b a)
      (collectFlagOnlyTree I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest k acc) bs
  | _, acc => acc

/-- Untrusted `C5 Layer 2` pass: mark `cmp` `ip`s whose `.bool` result is only consumed as a
branch/`select` flag (never materialized into a GPR, no flag clobber between def and use) for
`Hints.flagOnlyBool`. -/
def computeFlagOnlyBool (I : Isa) (elide deferJnz deferLea deadFlags : Trie Bool)
    (variant : Trie VariantHint) (dest : Trie I.Loc) (t : Tree) : Trie Bool :=
  match I.frame.allocatable.head? with
  | some r0 =>
    let r1 := I.frame.allocatable[1]?.getD r0
    let v0 := I.vec.vecAllocatable.head?
    let v1 := I.vec.vecAllocatable[1]? <|> v0
    collectFlagOnlyTree I r0 r1 v0 v1 elide deferJnz deferLea deadFlags variant dest t .empty
  | none => .empty

end SpillFlags
end LeanQbe.T
