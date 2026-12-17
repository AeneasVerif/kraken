module

public import LeanQbe.T.Rega
public import Std.Data.HashSet.Basic
import Std.Data.HashMap.Basic

/-!
# Typed Liveness Analysis (untrusted, reusing `Arg.vars`/`tupVars`/`Op.vars`)

First-order structural mirror `Tree`/`TreeBlocks` of `Expr VNat LNat rs` / `Blocks VNat LNat rs sig`
matching the exact `(nv, nl, ip)` numbering of `Rega.lowerExpr` / `Rega.lowerBlocks`, together with
join-point liveness fixpoint (`liveLabels`), bottom-up `fillLive`, `acrossCalls`, and `loopBlocks`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Live

open Rega

@[noinline] private partial def _root_.List.lfoldl {α β : Type} (f : β → α → β) :
    β → List α → β
  | a, [] => a | a, x :: xs => List.lfoldl f (f a x) xs
@[noinline] private partial def _root_.List.lmap {α β : Type} (f : α → β) (xs : List α) : List β :=
  (xs.lfoldl (fun a x => f x :: a) []).reverse
@[noinline] private partial def _root_.List.lfilter {α : Type} (p : α → Bool) (xs : List α) :
    List α := (xs.lfoldl (fun a x => if p x then x :: a else a) []).reverse
@[noinline] private partial def _root_.List.lany {α : Type} (p : α → Bool) : List α → Bool
  | [] => false | x :: xs => if p x then true else List.lany p xs
@[noinline] private partial def _root_.List.lall {α : Type} (p : α → Bool) : List α → Bool
  | [] => true | x :: xs => if p x then List.lall p xs else false

inductive Bank where
  | gpr | vec (w : SlotWidth)
  deriving DecidableEq, Repr, Inhabited

def bankOf (I : Isa) (t : Ty) : Bank :=
  match vecWidth? I t with | some w => .vec w | none => .gpr

def Bank.isVec : Bank → Bool | .vec _ => true | .gpr => false
def Bank.slots : Bank → Nat | .gpr => 1 | .vec w => w.slots
def Bank.slotWidth : Bank → SlotWidth | .gpr => .w64 | .vec w => w

/-! ## Small `Nat` Set Operations (backed by `Trie Unit` / `Std.HashSet Nat`) -/

def trieOfList (xs : List Nat) : Trie Unit :=
  xs.lfoldl (fun t x => t.insert x ()) .empty

def trieMem (t : Trie Unit) (x : Nat) : Bool :=
  (t.find? x).isSome

def hashSetOfList (xs : List Nat) : Std.HashSet Nat :=
  xs.lfoldl (fun s x => s.insert x) (Std.HashSet.emptyWithCapacity xs.length)

partial def natMem (x : Nat) : List Nat → Bool
  | [] => false | y :: ys => if Nat.beq x y then true else natMem x ys

def erase (x : Nat) (xs : List Nat) : List Nat :=
  if !natMem x xs then xs else xs.lfilter (!Nat.beq · x)

def eraseMany (xs : List Nat) (ys : List Nat) : List Nat :=
  if ys.isEmpty then []
  else match xs with
  | [] => ys
  | [x] => erase x ys
  | [x, y] => ys.lfilter fun z => !Nat.beq z x && !Nat.beq z y
  | _ =>
    let s := hashSetOfList xs
    ys.lfilter (!s.contains ·)

partial def dedup : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | [x, y] => if Nat.beq x y then [x] else [x, y]
  | xs =>
    let rec go (xs : List Nat) (seen : Std.HashSet Nat) (acc : List Nat) : List Nat :=
      match xs with
      | [] => acc.reverse
      | x :: rest =>
        if seen.contains x then go rest seen acc
        else go rest (seen.insert x) (x :: acc)
    go xs (Std.HashSet.emptyWithCapacity xs.length) []

partial def union (a b : List Nat) : List Nat :=
  if b.isEmpty then a
  else if a.isEmpty then dedup b
  else match b with
  | [x] => if natMem x a then a else a ++ [x]
  | [x, y] =>
    let hasX := natMem x a
    let hasY := Nat.beq x y || natMem y a
    if hasX && hasY then a
    else if hasX then a ++ [y]
    else if hasY then a ++ [x]
    else a ++ [x, y]
  | _ =>
    let seen0 := hashSetOfList a
    let rec go (bs : List Nat) (seen : Std.HashSet Nat) (added : List Nat) : List Nat :=
      match bs with
      | [] => if added.isEmpty then a else a ++ added.reverse
      | x :: rest =>
        if seen.contains x then go rest seen added
        else go rest (seen.insert x) (x :: added)
    go b seen0 []

/-- Variable IDs reusing `Ops.lean`'s `Arg.vars`, `tupVars`, and `Op.vars`. -/
def argVarIds {t : Ty} (a : Arg VNat t) : List Nat := a.vars.lmap (·.2)
def tupVarIds {ts : List Ty} (as : Tup (Arg VNat) ts) : List Nat := dedup ((tupVars as).lmap (·.2))
def opVarIds {ts : List Ty} (op : Op VNat ts) : List Nat := dedup (op.vars.lmap (·.2))

def storeVarIds (addrDeps rmwDeps : Trie (List Nat)) (ip : Nat) {t : Ty}
    (v : Arg VNat t) (a : Arg VNat i64) : List Nat :=
  rmwDeps.getD ip (dedup (argVarIds v ++ addrDeps.getD ip (argVarIds a)))

partial def levelTypes (nv : Nat) : List Ty → List (Nat × Ty)
  | [] => [] | t :: ts => (nv, t) :: levelTypes (nv + 1) ts

def recordTypes (ps : List (Nat × Ty)) (tys : Trie Ty) : Trie Ty :=
  ps.lfoldl (fun acc (x, t) => acc.insert x t) tys

/-! ## First-Order Tree Mirroring `Rega.lowerExpr` / `Rega.lowerBlocks` -/

mutual
inductive Tree where
  | let_ (lv : List Nat) (ip nv0 : Nat) (ts : List Ty) (op : Op VNat ts) (k : Tree)
  | load (lv : List Nat) (ip x : Nat) (t : Ty) (a : Arg VNat i64) (k : Tree)
  | store (lv : List Nat) (ip : Nat) (t : Ty) (v : Arg VNat t) (a : Arg VNat i64) (k : Tree)
  | call (lv : List Nat) (ip nv0 : Nat) (g : Sym) (as bs : List Ty)
      (args : Tup (Arg VNat) as) (k : Tree)
  | jnz (lv : List Nat) (ip c l : Nat) (t e : Tree)
  | skip (lv : List Nat) (ip : Nat) (k : Tree)
  | jump (lv : List Nat) (ip j : Nat) (ts : List Ty) (args : Tup (Arg VNat) ts)
  | ret (lv : List Nat) (ip : Nat) (rs : List Ty) (vs : Tup (Arg VNat) rs)
  | exit (lv : List Nat) (ip : Nat) (g : Sym) (as : List Ty) (args : Tup (Arg VNat) as)
  | stop (ip : Nat)
  | group (lv : List Nat) (bs : TreeBlocks) (k : Tree)

inductive TreeBlocks where
  | nil
  | cons (l : Nat) (ps : List (Nat × Ty)) (b : Tree) (bs : TreeBlocks)
end

instance : Inhabited Tree := ⟨.stop 0⟩

private instance : Inhabited TreeBlocks := ⟨.nil⟩
@[noinline] private partial def foldTB {α : Type} (f : α → Nat → List (Nat × Ty) → Tree → α) :
    α → TreeBlocks → α
  | a, .nil => a | a, .cons l ps b bs => foldTB f (f a l ps b) bs
@[noinline] private partial def mapTB (f : Tree → Tree) : TreeBlocks → TreeBlocks
  | .nil => .nil | .cons l ps b bs => .cons l ps (f b) (mapTB f bs)
@[noinline] private partial def mapAccTB {σ : Type} [Inhabited σ]
    (f : Tree → σ → Tree × σ) : TreeBlocks → σ → TreeBlocks × σ
  | .nil, s => (.nil, s)
  | .cons l ps b bs, s =>
    let (b', s1) := f b s; let (bs', s2) := mapAccTB f bs s1; (.cons l ps b' bs', s2)
@[noinline] private partial def collectTB {α : Type} (f : Nat → List (Nat × Ty) → Tree → List α) :
    TreeBlocks → List α
  | .nil => [] | .cons l ps b bs => f l ps b ++ collectTB f bs

def Tree.lv : Tree → List Nat
  | .let_ lv .. | .load lv .. | .store lv .. | .call lv .. | .jnz lv ..
  | .skip lv .. | .jump lv .. | .ret lv .. | .exit lv .. | .group lv .. => lv
  | .stop _ => []

@[noinline] private partial def toTreeBlocksWith {rs : List Ty}
    (go : Expr VNat LNat rs → Nat → Nat → Nat → Trie Ty → Tree × Nat × Nat × Nat × Trie Ty) :
    {sig : List (List Ty)} → Blocks VNat LNat rs sig →
    Nat → Nat → Nat → Nat → Trie Ty → TreeBlocks × Nat × Nat × Nat × Trie Ty
  | _, .nil, _, nv, nl, ip, tys => (.nil, nv, nl, ip, tys)
  | _, .cons (ts := ts) b bs, lid, nv, nl, ip, tys =>
    let ps := levelTypes nv ts
    let (tb, nv1, nl1, ip1, tys2) :=
      go (b (Tup.levels ts nv)) (nv + ts.length) nl ip (recordTypes ps tys)
    let (rest, r) := toTreeBlocksWith go bs (lid + 1) nv1 nl1 ip1 tys2
    (.cons lid ps tb rest, r)

partial def toTreeExpr {rs : List Ty} :
    Expr VNat LNat rs → Nat → Nat → Nat → Trie Ty → Tree × Nat × Nat × Nat × Trie Ty
  | .let_ (ts := ts) op k, nv, nl, ip, tys =>
    let (tk, r) := toTreeExpr (k (Tup.levels ts nv)) (nv + ts.length) nl (ip + 1)
      (recordTypes (levelTypes nv ts) tys)
    (.let_ [] ip nv ts op tk, r)
  | .roAddr _ k, nv, nl, ip, tys =>
    let (tk, r) := toTreeExpr (k nv) (nv + 1) nl (ip + 1) (tys.insert nv i64)
    (.let_ [] ip nv [i64] ⟨.popcnt 64, (.imm 0#64, ())⟩ tk, r)
  | .fnAddr _ k, nv, nl, ip, tys =>
    let (tk, r) := toTreeExpr (k nv) (nv + 1) nl (ip + 1) (tys.insert nv i64)
    (.let_ [] ip nv [i64] ⟨.popcnt 64, (.imm 0#64, ())⟩ tk, r)
  | .load t a k, nv, nl, ip, tys =>
    let (tk, r) := toTreeExpr (k nv) (nv + 1) nl (ip + 1) (tys.insert nv t)
    (.load [] ip nv t a tk, r)
  | .store (t := t) v a k, nv, nl, ip, tys =>
    let (tk, r) := toTreeExpr k nv nl (ip + 1) tys
    (.store [] ip t v a tk, r)
  | .call g (as := as) (bs := bs) args k _, nv, nl, ip, tys =>
    let (tk, r) := toTreeExpr (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1)
      (recordTypes (levelTypes nv bs) tys)
    (.call [] ip nv g as bs args tk, r)
  | .callTable tbl (as := as) (bs := bs) idx args k, nv, nl, ip, tys =>
    let (tk, r) := toTreeExpr (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1)
      (recordTypes (levelTypes nv bs) tys)
    (.call [] ip nv tbl.name (i32 :: as) bs (idx, args) tk, r)
  | .callInd fn (as := as) (bs := bs) args k, nv, nl, ip, tys =>
    let (tk, r) := toTreeExpr (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1)
      (recordTypes (levelTypes nv bs) tys)
    (.call [] ip nv "__call_ind" (i64 :: as) bs (fn, args) tk, r)
  | .stackalloc _ _ (ts := ts) body k, nv, nl, ip, tys =>
    let exitLbl := nl
    let (tb, nv1, nl1, ip1, tys1) :=
      toTreeExpr (body nv exitLbl) (nv + 1) (nl + 1) (ip + 1) (tys.insert nv i64)
    let ps := levelTypes nv1 ts
    let (tk, nv2, nl2, ip2, tys2) :=
      toTreeExpr (k (Tup.levels ts nv1)) (nv1 + ts.length) nl1 ip1 (recordTypes ps tys1)
    (.group [] (.cons exitLbl ps tk .nil)
      (.let_ [] ip nv [i64] ⟨.popcnt 64, (.imm 0#64, ())⟩ tb),
     nv2, nl2, ip2, tys2)
  | .jnz (.imm b) t e, nv, nl, ip, tys =>
    let (tk, r) := if b then toTreeExpr t nv nl (ip + 1) tys else toTreeExpr e nv nl (ip + 1) tys
    (.skip [] ip tk, r)
  | .jnz (.var x) t e, nv, nl, ip, tys =>
    let (te, nv1, nl1, ip1, tys1) := toTreeExpr e nv (nl + 1) (ip + 1) tys
    let (tt, r) := toTreeExpr t nv1 nl1 ip1 tys1
    (.jnz [] ip x nl tt te, r)
  | .jump (ts := ts) j args, nv, nl, ip, tys => (.jump [] ip j ts args, nv, nl, ip + 1, tys)
  | .ret vs, nv, nl, ip, tys => (.ret [] ip rs vs, nv, nl, ip + 1, tys)
  | .exit g (as := as) args, nv, nl, ip, tys => (.exit [] ip g as args, nv, nl, ip + 1, tys)
  | .hlt, nv, nl, ip, tys => (.stop ip, nv, nl, ip + 1, tys)
  | .group (sig := sig) bodies k, nv, nl, ip, tys =>
    let ls := Tup.levels sig nl
    let (tk, nv1, nl1, ip1, tys1) := toTreeExpr (k ls) nv (nl + sig.length) ip tys
    let (bs, nv2, nl2, ip2, tys2) := toTreeBlocksWith toTreeExpr (bodies ls) nl nv1 nl1 ip1 tys1
    (.group [] bs tk, nv2, nl2, ip2, tys2)

def toTreeBlocks {rs : List Ty} :
    {sig : List (List Ty)} → Blocks VNat LNat rs sig →
    Nat → Nat → Nat → Nat → Trie Ty → TreeBlocks × Nat × Nat × Nat × Trie Ty :=
  toTreeBlocksWith toTreeExpr

/-- Convert `f : Fn` to `Tree`, returning `(tree, fnParams, nv, nl, nip, varTypes)`. -/
def Tree.ofFn (f : Fn) : Tree × List (Nat × Ty) × Nat × Nat × Nat × Trie Ty :=
  let ps := levelTypes 0 f.as
  let (t, nv, nl, nip, tys) :=
    toTreeExpr (f.body VNat LNat (Tup.levels f.as 0)) f.as.length 0 0 (recordTypes ps .empty)
  (t, ps, nv, nl, nip, tys)

/-! ## Address-Arithmetic Elision (`[base + idx*scale + disp]`, untrusted) -/

structure ElideCand where
  x : Nat
  ip : Nat
  opVars : List Nat
  df : DefFact
  isAdd64 : Bool := false

structure ElideScan where
  cands : List ElideCand := []
  addrUses : Trie (List Ty) := .empty
  badVars : Trie Bool := .empty
  defs : Trie DefFact := .empty
  z32 : Trie Bool := .empty
  domRoot : Trie Nat := .empty
  domExact : Trie Nat := .empty
  defEpoch : Trie Nat := .empty
  callCross : Trie Bool := .empty
private instance : Inhabited ElideScan := ⟨{}⟩

def isElideCand (I : Isa) : DefFact → Bool
  | .zextVar 32 64 _ => I.supportsAddrZextIdx i64 .s1 0#64
  | df => df.isAddr

partial def dummyPArgsZ32 {I : Isa} (r1 : I.Reg) :
    {sig : List Ty} → Tup (Arg VNat) sig → Option (Tup (PArg I.Reg I.VReg I.Cond) sig)
  | [], () => some ()
  | .bool :: _, (.var _, as) => (dummyPArgsZ32 r1 as).map (.gpr r1, ·)
  | .bool :: _, (.imm b, as) => (dummyPArgsZ32 r1 as).map (.imm b, ·)
  | .bits _ :: _, (.var _, as) => (dummyPArgsZ32 r1 as).map (.gpr r1, ·)
  | .bits _ :: _, (.imm c, as) => (dummyPArgsZ32 r1 as).map (.imm c, ·)
  | _, _ => none

def isCanonZ32Code (I : Isa) :
    {sig : List Ty} → OpCode sig [.bits 32] → Tup (Arg VNat) sig → Bool
  | _, .copy (.bits 32), _ | _, .sext _ _, _ | _, .trunc _ _, _ | _, .bitcast _ _ _, _ => false
  | _, .zext m 32, args =>
    Nat.blt m 32 && I.gpr.zeroUpper32Load &&
      match I.frame.allocatable.head? with
      | some r0 =>
        (dummyPArgsZ32 r0 args).map
          (fun pas => I.gpr.zeroExtOp (.zext m 32) pas (.gpr r0, ())) |>.getD false
      | none => false
  | _, code, args =>
    I.gpr.zeroUpper32Load && I.gpr.zeroUpper32LeaArith && I.gpr.zeroUpper32AluMem &&
      match I.frame.allocatable.head? with
      | some r0 =>
        (dummyPArgsZ32 r0 args).map
          (fun pas => opProducesZ32 I code pas (.gpr r0, ())) |>.getD false
      | none => false

def isCanonZ32Op (I : Isa) (ts : List Ty) (op : Op VNat ts) : Bool :=
  match ts with
  | [.bits 32] => isCanonZ32Code I op.code op.args
  | _ => false

def markBad (xs : List Nat) (st : ElideScan) : ElideScan :=
  { st with badVars := xs.lfoldl (fun b x => b.insert x true) st.badVars }

def addAddrUse (ep : Nat) (t : Ty) (a : Arg VNat i64) (st : ElideScan) : ElideScan :=
  match a with
  | .var x =>
    let cc := match st.defEpoch.find? x with
      | some de => if Nat.beq de ep then st.callCross else st.callCross.insert x true
      | none => st.callCross
    { st with addrUses := st.addrUses.insert x (t :: st.addrUses.getD x []), callCross := cc }
  | .imm _ => st

private partial def scanElideTree (I : Isa) (defs : Trie DefFact) (st : ElideScan) :
    Tree → (roots0 : Std.HashMap (Nat × Nat × Nat) Nat := {}) →
    (rootsD : Std.HashMap (Nat × Nat × Nat × BitVec 64) Nat := {}) → (ep : Nat := 0) → ElideScan
  | .let_ _ ip nv0 ts op k, roots0, rootsD, ep =>
    let df? := if ts == [i64] then
      match recordDefC I.gpr.addrCse defs op.code op.args with
      | some df => if isElideCand I df then some df else none
      | none => none
    else none
    let { sig := _, code, args } := op
    let isAdd64 := match code, args with
      | .add (.bits 64), (.var _, .var _, ()) => true
      | _, _ => false
    let st0 := match df? with
      | some df =>
        { st with
          cands := ⟨nv0, ip, opVarIds op, df, isAdd64⟩ :: st.cands
          defs := st.defs.insert nv0 df
          defEpoch := st.defEpoch.insert nv0 ep }
      | none => markBad (opVarIds op) st
    let (st0', roots1, rootsD1) := match df? with
      | some (.addrSum b i sh d) =>
        if d == 0#64 then
          if roots0.contains (b, i, sh) then (st0, roots0, rootsD)
          else (st0, roots0.insert (b, i, sh) nv0, rootsD)
        else
          let stA := match roots0[(b, i, sh)]? with
            | some p0 => { st0 with domRoot := st0.domRoot.insert nv0 p0 }
            | none => st0
          match rootsD[(b, i, sh, d)]? with
          | some pD => ({ stA with domExact := stA.domExact.insert nv0 pD }, roots0, rootsD)
          | none => (stA, roots0, rootsD.insert (b, i, sh, d) nv0)
      | _ => (st0, roots0, rootsD)
    let st1 :=
      if isCanonZ32Op I ts op then { st0' with z32 := st0'.z32.insert nv0 true } else st0'
    let defs1 := match df? with
      | some df => defs.insert nv0 df
      | none => defs
    scanElideTree I defs1 st1 k roots1 rootsD1 ep
  | .load _ _ x t a k, roots0, rootsD, ep =>
    let st0 := addAddrUse ep t a st
    let st1 :=
      if (I.gpr.zeroExtLoad && isGprTy I t) || (I.gpr.zeroUpper32Load && tyEq t (.bits 32)) then
        { st0 with z32 := st0.z32.insert x true }
      else st0
    scanElideTree I defs st1 k roots0 rootsD ep
  | .store _ _ t v a k, roots0, rootsD, ep =>
    scanElideTree I defs (addAddrUse ep t a (markBad (argVarIds v) st)) k roots0 rootsD ep
  | .call _ _ _ _ _ _ args k, roots0, _, ep =>
    scanElideTree I defs (markBad (tupVarIds args) st) k roots0 {} (ep + 1)
  | .jnz _ _ c _ t e, roots0, rootsD, ep =>
    let stT := scanElideTree I defs (markBad [c] st) t roots0 rootsD ep
    scanElideTree I defs stT e roots0 rootsD ep
  | .skip _ _ k, roots0, rootsD, ep => scanElideTree I defs st k roots0 rootsD ep
  | .jump _ _ _ _ args, _, _, _ => markBad (tupVarIds args) st
  | .ret _ _ _ vs, _, _, _ => markBad (tupVarIds vs) st
  | .exit _ _ _ _ args, _, _, _ => markBad (tupVarIds args) st
  | .stop _, _, _, _ => st
  | .group _ bs k, roots0, rootsD, ep =>
    let st1 := foldTB (fun s _ _ b => scanElideTree I defs s b roots0 rootsD ep) st bs
    scanElideTree I defs st1 k roots0 rootsD ep

private def scanElideBlocks (I : Isa) (defs : Trie DefFact) (st : ElideScan) (bs : TreeBlocks)
    (roots0 : Std.HashMap (Nat × Nat × Nat) Nat := {})
    (rootsD : Std.HashMap (Nat × Nat × Nat × BitVec 64) Nat := {}) (ep : Nat := 0) : ElideScan :=
  foldTB (fun s _ _ b => scanElideTree I defs s b roots0 rootsD ep) st bs

def resolveZextVarRoot (zextOk gprZOnly : Bool) (defs : Trie DefFact) (zx bad : Trie Bool)
    (v : Nat) : List Nat :=
  if zextOk && !bad.getD v false then
    match defs.find? v with
    | some (.zextVar 32 64 idx) => if !gprZOnly || zx.getD idx false then [idx] else [v]
    | _ => [v]
  else [v]

def resolveAddrCand (I : Isa) (defs : Trie DefFact) (zx bad used : Trie Bool) (c : ElideCand)
    (ts : List Ty) : Bool × List Nat :=
  let zextOk := I.supportsAddrZextIdx i64 .s1 0#64
  match c.df with
  | .imm64 _ => (ts.isEmpty && used.getD c.x false, [])
  | .addImm64 b disp =>
    if ts.isEmpty then
      (used.getD c.x false, resolveZextVarRoot zextOk I.addrZextGprZOnly defs zx bad b)
    else (ts.lall (I.supportsAddrDisp · disp), [b])
  | .scaleOff i _ _ =>
    if ts.isEmpty then
      (used.getD c.x false, resolveZextVarRoot zextOk I.addrZextGprZOnly defs zx bad i)
    else (false, [i])
  | .zextVar 32 64 idx =>
    ((!I.addrZextGprZOnly || zx.getD idx false) && ts.isEmpty && used.getD c.x false, [idx])
  | .addrSum b i sh disp =>
    let pairRoots (x y : Nat) := if Nat.beq x y then [x] else [x, y]
    match AddrScale.ofShift? sh with
    | none => (false, pairRoots b i)
    | some sc =>
      let zextMatch := if !zextOk then none else
        match zextAddrSumVar? defs b i sh with
        | some (rb, ridx, zvar) =>
          if !bad.getD zvar false && (!I.addrZextGprZOnly || zx.getD ridx false) &&
              (ts.isEmpty || ts.lall (I.supportsAddrZextIdx · sc disp)) then
            some (rb, ridx)
          else none
        | none => none
      match zextMatch with
      | some (rb, ridx) =>
        let ok := if ts.isEmpty then used.getD c.x false
          else ts.lall (I.supportsAddrZextIdx · sc disp)
        (ok, pairRoots rb ridx)
      | none =>
        let ok := if ts.isEmpty then used.getD c.x false else ts.lall (I.supportsAddrIdx · sc disp)
        (ok, pairRoots b i)
  | _ => (false, [])

partial def collectElideTree (eb : Trie (List Nat)) (eip : Trie Bool)
    (letDeps : Trie (List Nat) := .empty) :
    Tree → Trie (List Nat) → Tree × Trie (List Nat)
  | .let_ lv ip nv0 ts op k, deps =>
    let (k', deps') := collectElideTree eb eip letDeps k deps
    if eip.getD ip false then (.skip lv ip k', deps')
    else
      let deps'' := match letDeps.find? ip with | some ds => deps'.insert ip ds | none => deps'
      (.let_ lv ip nv0 ts op k', deps'')
  | .load lv ip x t (.var a) k, deps =>
    let (k', deps') := collectElideTree eb eip letDeps k deps
    let deps'' := match eb.find? a with | some ds => deps'.insert ip ds | none => deps'
    (.load lv ip x t (.var a) k', deps'')
  | .load lv ip x t a k, deps =>
    let (k', deps') := collectElideTree eb eip letDeps k deps
    (.load lv ip x t a k', deps')
  | .store lv ip t v (.var a) k, deps =>
    let (k', deps') := collectElideTree eb eip letDeps k deps
    let deps'' := match eb.find? a with | some ds => deps'.insert ip ds | none => deps'
    (.store lv ip t v (.var a) k', deps'')
  | .store lv ip t v a k, deps =>
    let (k', deps') := collectElideTree eb eip letDeps k deps
    (.store lv ip t v a k', deps')
  | .call lv ip nv0 g as bs args k, deps =>
    let (k', deps') := collectElideTree eb eip letDeps k deps
    (.call lv ip nv0 g as bs args k', deps')
  | .jnz lv ip c l t e, deps =>
    let (t', deps1) := collectElideTree eb eip letDeps t deps
    let (e', deps2) := collectElideTree eb eip letDeps e deps1
    (.jnz lv ip c l t' e', deps2)
  | .skip lv ip k, deps =>
    let (k', deps') := collectElideTree eb eip letDeps k deps
    (.skip lv ip k', deps')
  | .group lv bs k, deps =>
    let (bs', deps1) := mapAccTB (collectElideTree eb eip letDeps) bs deps
    let (k', deps2) := collectElideTree eb eip letDeps k deps1
    (.group lv bs' k', deps2)
  | t, deps => (t, deps)

def collectElideBlocks (eb : Trie (List Nat)) (eip : Trie Bool)
    (letDeps : Trie (List Nat) := .empty) :
    TreeBlocks → Trie (List Nat) → TreeBlocks × Trie (List Nat) :=
  mapAccTB (collectElideTree eb eip letDeps)

/-- Per shared base `p`: number of memory users `[p]` / `[p, #c]` of `addImm64 p c` links over a
scaled `addrSum p` (`GprIsa.addrCse`, untrusted policy input). -/
def addrCseUses (st : ElideScan) : Trie Nat :=
  let direct (p : Nat) : Nat := (st.addrUses.getD p []).length
  st.cands.lfoldl (fun cnt c =>
    match c.df with
    | .addImm64 p _ =>
      if isScaledAddrSum st.defs p then
        let u := (st.addrUses.getD c.x []).length + (if st.badVars.getD c.x false then 1 else 0)
        if u > 0 then cnt.insert p (cnt.getD p (direct p) + u)
        else cnt
      else cnt
    | _ => cnt) .empty

/-- Per unscaled byte `addrSum` (`sh = 0`) base `p`: total memory accesses of `[p]` plus
`addImm64 p c` children (`!GprIsa.addrCse` byte-SIB cap, untrusted policy input). -/
def addrByteUses (st : ElideScan) : Trie Nat :=
  let direct (p : Nat) : Nat := (st.addrUses.getD p []).length
  st.cands.lfoldl (fun cnt c =>
    match c.df with
    | .addImm64 p _ =>
      let isByte := match st.defs.find? p with
        | some (.addrSum _ _ 0 _) => true
        | _ => false
      if isByte then
        let u := (st.addrUses.getD c.x []).length + (if st.badVars.getD c.x false then 1 else 0)
        if u > 0 then cnt.insert p (cnt.getD p (direct p) + u)
        else cnt
      else cnt
    | _ => cnt) .empty

/-- Untrusted `addrCse` / byte-SIB policy:
* under `I.gpr.addrCse` (Arm64), keep `addImm64 p c` (root `p`) when `sh = 0` or `p` serves ≥ 2
  memory accesses or is materialized anyway, otherwise fold back to the scaled `addrSum`;
* when `!I.gpr.addrCse` (x86-64), unfold `addImm64 p c` over an unmaterialized (`!bad.getD p`)
  `sh = 0` `addrSum b i 0 d` with ≤ 4 memory accesses into `addrSum b i 0 (d + c)`
  (`disp(%rb, %ri, 1)` SIB), keeping 5+ access unrolled loops in a single `lea` base register. -/
def addrCseView (I : Isa) (st : ElideScan) (cnt byteCnt : Trie Nat) (bad : Trie Bool)
    (df : DefFact) : DefFact :=
  match df with
  | .addImm64 p c =>
    if I.gpr.addrCse then
      if Nat.blt (cnt.getD p 0) 2 && !st.badVars.getD p false then
        match st.defs.find? p with
        | some (.addrSum b i sh d) =>
          if !Nat.beq sh 0 && d + c == 0#64 then .addrSum b i sh 0#64 else df
        | _ => df
      else df
    else if Nat.blt (byteCnt.getD p 0) 5 && !bad.getD p false then
      match st.defs.find? p with
      | some (.addrSum b i 0 d) => .addrSum b i 0 (d + c)
      | _ => df
    else df
  | _ => df

/-- Per dominating `d = 0` `addrSum` root `p0` (any shift `sh`, including `sh = 0` byte-indexed
addresses): total memory accesses of dominated `addrSum` siblings with `d ≠ 0` that fit
`I.supportsAddrDisp` (`GprIsa.addrCse`, untrusted policy input). -/
def addrDomNzUses (I : Isa) (st : ElideScan) : Trie Nat :=
  st.cands.lfoldl (fun cnt c =>
    match c.df, st.domRoot.find? c.x with
    | .addrSum _ _ _ d, some p0 =>
      let ts := st.addrUses.getD c.x []
      if !ts.isEmpty && ts.lall (I.supportsAddrDisp · d) then
        cnt.insert p0 (cnt.getD p0 0 + ts.length)
      else cnt
    | _, _ => cnt) .empty

/-- Per dominating non-zero-disp `addrSum b i sh d` (`d ≠ 0`) root `pD`: total memory accesses
of `pD` itself plus dominated identical `(b, i, sh, d)` siblings (`GprIsa.addrCse`, untrusted). -/
def addrDomExactUses (st : ElideScan) : Trie Nat :=
  let base := st.cands.lfoldl (fun cnt c =>
    match c.df with
    | .addrSum _ _ _ d =>
      if d != 0#64 && (st.domExact.find? c.x).isNone then
        let n := (st.addrUses.getD c.x []).length + (if st.badVars.getD c.x false then 1 else 0)
        if n > 0 then cnt.insert c.x n else cnt
      else cnt
    | _ => cnt) .empty
  st.cands.lfoldl (fun cnt c =>
    match st.domExact.find? c.x with
    | some pD =>
      let n := (st.addrUses.getD c.x []).length
      if n > 0 then cnt.insert pD (cnt.getD pD 0 + n) else cnt
    | none => cnt) base

/-- If kept 64-bit `add (.var x, .var y)` has one operand `v` with `.scaleOff z sh 0` (`1 ≤ sh ≤ 3`)
over `.zextVar 32 64 idx` and the other operand `other` is not unwrapped by `Rega.extractLea64` /
`extractLeaZext64` (`imm64`, `scaleOff`, `addImm64`, `zextVar`), return `(v, other, leaf)` where
`leaf` is `idx` (when `leaArithZext` applies and `z` is not bad) or `z` (`extractLea64`). -/
def keptAddScaleZext? (I : Isa) (defs : Trie DefFact) (bad : Trie Bool) (c : ElideCand) :
    Option (Nat × Nat × Nat) :=
  if !c.isAdd64 then none
  else match c.opVars with
    | [x, y] =>
      let leaOk := match I.frame.allocatable.head? with
        | some r0 => (I.gpr.leaArith 64 (some r0) r0 .s2 0 r0).isSome
        | none => false
      if !leaOk then none
      else
        let zextLeaOk := !I.addrZextGprZOnly && I.supportsAddrZextIdx i64 .s1 0#64
        let chk (v other : Nat) : Option (Nat × Nat × Nat) :=
          let otherOk := match defs.find? other with
            | some (.imm64 _) | some (.scaleOff _ _ _)
            | some (.addImm64 _ _) | some (.zextVar _ _ _) => false
            | _ => true
          if !otherOk then none
          else match defs.find? v with
            | some (.scaleOff z sh d) =>
              if d == 0#64 && Nat.blt 0 sh && Nat.ble sh 3 then
                match defs.find? z with
                | some (.zextVar 32 64 idx) =>
                  let leaf := if zextLeaOk && !bad.getD z false then idx else z
                  some (v, other, leaf)
                | _ => if I.gpr.addrCse then some (v, other, z) else none
              else none
            | _ => none
        chk x y <|> chk y x
    | _ => none

/-- Elide address-only `add64`/`sub64`/`shl64` chains whose uses are all valid `[base + disp]` or
SIB `[base + idx*scale + disp]` load/store addresses per `I.supportsAddrDisp`/`I.supportsAddrIdx`,
returning `(rewrittenTree, elideIps, addrDepsByMemIp)`. -/
def elideAddrTreeDeps (I : Isa) (t : Tree) (zxInit : Trie Bool := .empty) :
    Tree × Trie Bool × Trie (List Nat) :=
  let st := scanElideTree I .empty { z32 := zxInit } t
  let cseCnt := addrCseUses st
  let byteCnt := if I.gpr.addrCse then .empty else addrByteUses st
  let domCnt := if I.gpr.addrCse then addrDomNzUses I st else .empty
  let exactCnt := if I.gpr.addrCse then addrDomExactUses st else .empty
  let (_, _, eb, eip, letDeps) := st.cands.lfoldl
    (fun ((bad, used, eb, eip, ldeps) :
        Trie Bool × Trie Bool × Trie (List Nat) × Trie Bool × Trie (List Nat)) c =>
      let ts := st.addrUses.getD c.x []
      let c := { c with df := addrCseView I st cseCnt byteCnt bad c.df }
      let (okUses, roots) := resolveAddrCand I st.defs st.z32 bad used c ts
      let domActive := match st.domRoot.find? c.x, c.df with
        | some p0, .addrSum _ _ _ d =>
          if I.gpr.addrCse && !ts.isEmpty && ts.lall (I.supportsAddrDisp · d) &&
              (!Nat.blt (domCnt.getD p0 0 + cseCnt.getD p0 0) 2 || st.badVars.getD p0 false) then
            some p0
          else none
        | _, _ => none
      let exactActive := match domActive, st.domExact.find? c.x, c.df with
        | none, some pD, .addrSum _ _ _ d =>
          if I.gpr.addrCse && d != 0#64 && !ts.isEmpty && !st.callCross.getD pD false &&
              (!Nat.blt (exactCnt.getD pD 0) 3 || st.badVars.getD pD false) then
            some pD
          else none
        | _, _, _ => none
      let keepMultiNz := match domActive, exactActive, c.df with
        | none, none, .addrSum _ _ _ d =>
          I.gpr.addrCse && d != 0#64 && Nat.ble 3 ts.length && !st.callCross.getD c.x false
        | _, _, _ => false
      if !bad.getD c.x false && (okUses || domActive.isSome || exactActive.isSome) &&
          !keepMultiNz then
        let roots := match domActive <|> exactActive with
          | some p0 => if natMem p0 roots then roots else p0 :: roots
          | none => roots
        let bad' := roots.lfoldl (fun b r => b.insert r true) bad
        let used' := c.opVars.lfoldl (fun u v =>
          if natMem v roots then u else u.insert v true) used
        (bad', used', eb.insert c.x roots, eip.insert c.ip true, ldeps)
      else
        match keptAddScaleZext? I st.defs bad c with
        | some (v, other, leaf) =>
          let bad' := (bad.insert other true).insert leaf true
          let used' := used.insert v true
          let ldeps' := ldeps.insert c.ip (dedup [other, leaf])
          (bad', used', eb, eip, ldeps')
        | none =>
          let bad' := c.opVars.lfoldl (fun b v => b.insert v true) bad
          (bad', used, eb, eip, ldeps))
    (st.badVars, (.empty : Trie Bool), (.empty : Trie (List Nat)), (.empty : Trie Bool),
      (.empty : Trie (List Nat)))
  let (t', deps) := collectElideTree eb eip letDeps t .empty
  (t', eip, deps)

/-- Backward-compatible wrapper returning `(rewrittenTree, elideIps)`. -/
def elideAddrTree (I : Isa) (t : Tree) : Tree × Trie Bool :=
  let (t', eip, _) := elideAddrTreeDeps I t
  (t', eip)

/-- Address variables that `elideAddrTreeDeps` may resolve to a `zext 32 64` scaled index
(`[b, w, uxtw #k]`), which no `AddrArg`-based fused memory operand (`cmpMem`/`testMem`) accepts:
their loads stay out of compare elision (untrusted). Disabled when `I.addrZextGprZOnly` holds. -/
def zextAddrVars (I : Isa) (t : Tree) : Trie Bool :=
  if !I.supportsAddrZextIdx i64 .s1 0#64 || I.addrZextGprZOnly then .empty
  else
    let st := scanElideTree I .empty {} t
    let cnt := addrCseUses st
    let byteCnt := if I.gpr.addrCse then .empty else addrByteUses st
    st.cands.lfoldl (fun z c =>
      match addrCseView I st cnt byteCnt st.badVars c.df with
      | .addrSum b i sh _ =>
        if (zextAddrSumVar? st.defs b i sh).isSome then z.insert c.x true else z
      | _ => z) .empty

/-! ## Compare/Test/Memory-Operand Elision (`test`/`cmpb`/`testl [mem]`, untrusted) -/

inductive CmpElideOp where
  | andVarVar (ip w x y : Nat)
  | andVarImm (ip w x : Nat)
  | sext (ip m n x : Nat)
  | zext (ip m n x : Nat)

def bumpUses (xs : List Nat) (cnt : Trie Nat) : Trie Nat :=
  xs.lfoldl (fun c x => c.insert x (c.getD x 0 + 1)) cnt

partial def countRawUses (addrDeps : Trie (List Nat)) : Tree → Trie Nat → Trie Nat
  | .let_ _ ip _ _ op k, cnt =>
    countRawUses addrDeps k (bumpUses (addrDeps.getD ip (op.vars.lmap (·.2))) cnt)
  | .load _ ip _ _ a k, cnt =>
    countRawUses addrDeps k (bumpUses (addrDeps.getD ip (argVarIds a)) cnt)
  | .store _ ip _ v a k, cnt =>
    let aUses := addrDeps.getD ip (argVarIds a)
    countRawUses addrDeps k (bumpUses (argVarIds v ++ aUses) cnt)
  | .call _ _ _ _ _ _ args k, cnt =>
    countRawUses addrDeps k (bumpUses ((tupVars args).lmap (·.2)) cnt)
  | .jnz _ _ c _ t e, cnt =>
    countRawUses addrDeps e (countRawUses addrDeps t (bumpUses [c] cnt))
  | .skip _ _ k, cnt => countRawUses addrDeps k cnt
  | .jump _ _ _ _ args, cnt => bumpUses ((tupVars args).lmap (·.2)) cnt
  | .ret _ _ _ vs, cnt => bumpUses ((tupVars vs).lmap (·.2)) cnt
  | .exit _ _ _ _ args, cnt => bumpUses ((tupVars args).lmap (·.2)) cnt
  | .stop _, cnt => cnt
  | .group _ bs k, cnt =>
    countRawUses addrDeps k (foldTB (fun c _ _ b => countRawUses addrDeps b c) cnt bs)

def countRawUsesB (addrDeps : Trie (List Nat)) (bs : TreeBlocks) (cnt : Trie Nat) : Trie Nat :=
  foldTB (fun c _ _ b => countRawUses addrDeps b c) cnt bs

structure CmpFold where
  ipCmp : Nat
  opUsed? : Option (Nat × Nat × List Nat)
  opUsed2? : Option (Nat × Nat × List Nat) := none
  extUsed? : Option (Nat × Nat × List Nat) := none
  loadUsed? : Option (Nat × Nat × List Nat)
  otherVars : List Nat

def matchCmpFuse (I : Isa) (useCnt : Trie Nat) (availLoad : Trie (Nat × Nat × List Nat))
    (availOp : Trie CmpElideOp) (ipCmp : Nat) {ts : List Ty} (op : Op VNat ts) :
    Option CmpFold :=
  let { sig := _, code, args } := op
  match code, args with
  | .cmp co (.bits n) .bool _, (a, b, ()) =>
    if !(Nat.ble n 64 && I.frame.bitWidths.contains n) then none
    else
      -- `widenZextCmp` targets lower unsigned/equality narrow compares of a kept `.gprZ` load
      -- better (`cbz`/`cbnz`, no extension) than a fused `cmpMem`: fuse signed compares only.
      let memCo := !(I.gpr.widenZextCmp && cmpIsUnsignedOrEq co)
      let tryTest (t : Nat) : Option CmpFold :=
        if !I.supportsTestFuse then none
        else match availOp.find? t with
          | some (.andVarImm ipA w x) =>
            if !Nat.beq w n then none
            else
              match availLoad.find? x with
              | some (ipL, lw, ldeps) =>
                let l? := if Nat.beq lw n && I.supportsTestMem (.bits n) then
                    some (ipL, x, ldeps) else none
                some { ipCmp, opUsed? := some (ipA, t, [x]), loadUsed? := l?, otherVars := [] }
              | none =>
                match availOp.find? x with
                | some (.zext ipZ m n' u) =>
                  if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.frame.bitWidths.contains m &&
                      I.supportsTestMem (.bits m) then
                    let l? := match availLoad.find? u with
                      | some (ipL, lw, ldeps) => if Nat.beq lw m then some (ipL, u, ldeps) else none
                      | none => none
                    some { ipCmp, opUsed? := some (ipA, t, [x]), extUsed? := some (ipZ, x, [u]),
                           loadUsed? := l?, otherVars := [] }
                  else
                    some { ipCmp, opUsed? := some (ipA, t, [x]),
                           loadUsed? := none, otherVars := [] }
                | _ =>
                  some { ipCmp, opUsed? := some (ipA, t, [x]), loadUsed? := none, otherVars := [] }
          | some (.andVarVar ipA w x y) =>
            if !Nat.beq w n then none
            else
              let chk (u v : Nat) : Option
                  (Option (Nat × Nat × List Nat) × Option (Nat × Nat × List Nat) × List Nat) :=
                match availLoad.find? u with
                | some (ipL, lw, ldeps) =>
                  if Nat.beq lw n && I.supportsTestMem (.bits n) then
                    some (none, some (ipL, u, ldeps), [v])
                  else none
                | none =>
                  match availOp.find? u with
                  | some (.zext ipZ m n' uu) =>
                    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.frame.bitWidths.contains m &&
                        I.supportsTestMem (.bits m) then
                      let l? := match availLoad.find? uu with
                        | some (ipL, lw, ldeps) =>
                          if Nat.beq lw m then some (ipL, uu, ldeps) else none
                        | none => none
                      some (some (ipZ, u, [uu]), l?, [v])
                    else none
                  | _ => none
              let preferX := Nat.beq (useCnt.getD x 0) 1 || !(Nat.beq (useCnt.getD y 0) 1)
              let (e?, l?, otherVars) := match
                  (if preferX then chk x y <|> chk y x else chk y x <|> chk x y) with
                | some res => res
                | none => (none, none, [])
              some { ipCmp, opUsed? := some (ipA, t, dedup [x, y]),
                     extUsed? := e?, loadUsed? := l?, otherVars }
          | _ => none
      let tryExt (co' : CmpOp) (t : Nat) (c : BitVec n) : Option CmpFold :=
        let extRes (ipE m n' x : Nat) (coOk : Bool) (cOk : Bool) :=
          if !(Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.frame.bitWidths.contains m &&
               coOk && cOk) then none
          else match availLoad.find? x with
            | some (ipL, lw, ldeps) =>
              if Nat.beq lw m && memCo && I.supportsCmpMem (.bits m) then
                some { ipCmp, opUsed? := some (ipE, t, [x]),
                       loadUsed? := some (ipL, x, ldeps), otherVars := [] }
              else if I.supportsTestFuse then
                some { ipCmp, opUsed? := some (ipE, t, [x]), loadUsed? := none, otherVars := [] }
              else none
            | none =>
              if I.supportsTestFuse then
                some { ipCmp, opUsed? := some (ipE, t, [x]), loadUsed? := none, otherVars := [] }
              else none
        match availOp.find? t with
        | some (.sext ipE m n' x) =>
          extRes ipE m n' x (cmpIsSignedOrEq co') ((c.truncate m).signExtend n == c)
        | some (.zext ipE m n' x) =>
          extRes ipE m n' x (cmpIsUnsignedOrEq co') ((c.truncate m).zeroExtend n == c)
        | _ => none
      let tryExt2 (t1 t2 : Nat) : Option CmpFold :=
        if Nat.beq t1 t2 || !(Nat.beq (useCnt.getD t1 0) 1 && Nat.beq (useCnt.getD t2 0) 1) then
          none
        else
          let mk (ip1 m1 n1 x ip2 m2 n2 y : Nat) (coOk : Bool) : Option CmpFold :=
            if !(Nat.beq n1 n && Nat.beq n2 n && Nat.beq m1 m2 &&
                 Nat.blt 0 m1 && Nat.blt m1 n && I.frame.bitWidths.contains m1 && coOk &&
                 (I.supportsTestFuse || (memCo && I.supportsCmpMem (.bits m1)))) then none
            else
              let l1? := match availLoad.find? x with
                | some (ipL, lw, ldeps) =>
                  if Nat.beq lw m1 && memCo && I.supportsCmpMem (.bits m1) then
                    some (ipL, x, ldeps, [y]) else none
                | none => none
              let l2? := match availLoad.find? y with
                | some (ipL, lw, ldeps) =>
                  if Nat.beq lw m1 && memCo && I.supportsCmpMem (.bits m1) then
                    some (ipL, y, ldeps, [x]) else none
                | none => none
              let prefer1 := Nat.beq (useCnt.getD x 0) 1 || !(Nat.beq (useCnt.getD y 0) 1)
              match if prefer1 then l1? <|> l2? else l2? <|> l1? with
              | some (ipL, lx, ldeps, ov) =>
                some { ipCmp, opUsed? := some (ip1, t1, [x]),
                       opUsed2? := some (ip2, t2, [y]),
                       loadUsed? := some (ipL, lx, ldeps), otherVars := ov }
              | none =>
                if I.supportsTestFuse then
                  some { ipCmp, opUsed? := some (ip1, t1, [x]),
                         opUsed2? := some (ip2, t2, [y]),
                         loadUsed? := none, otherVars := [] }
                else none
          match availOp.find? t1, availOp.find? t2 with
          | some (.sext ip1 m1 n1 x), some (.sext ip2 m2 n2 y) =>
            mk ip1 m1 n1 x ip2 m2 n2 y (cmpIsSignedOrEq co)
          | some (.zext ip1 m1 n1 x), some (.zext ip2 m2 n2 y) =>
            mk ip1 m1 n1 x ip2 m2 n2 y (cmpIsUnsignedOrEq co)
          | _, _ => none
      let tryMem (x : Nat) (other : Arg VNat (.bits n)) : Option CmpFold :=
        if !(memCo && I.supportsCmpMem (.bits n)) then none
        else match availLoad.find? x with
          | some (ipL, lw, ldeps) =>
            if Nat.beq lw n then
              some { ipCmp, opUsed? := none, loadUsed? := some (ipL, x, ldeps),
                     otherVars := argVarIds other }
            else none
          | none => none
      let tFuse :=
        if co == .eq || co == .ne then
          match a, b with
          | .var t, .imm c => if c == 0#n then tryTest t else none
          | .imm c, .var t => if c == 0#n then tryTest t else none
          | _, _ => none
        else none
      let eFuse := match a, b with
        | .var t, .imm c => tryExt co t c
        | .imm c, .var t => tryExt co.swap t c
        | .var t1, .var t2 => tryExt2 t1 t2
        | _, _ => none
      let mFuse := match a, b with
        | .var x, .var y =>
          if Nat.beq (useCnt.getD x 0) 1 || !(Nat.beq (useCnt.getD y 0) 1) then
            tryMem x b <|> tryMem y a
          else tryMem y a <|> tryMem x b
        | .var x, _ => tryMem x b
        | _, .var y => tryMem y a
        | _, _ => none
      tFuse <|> eFuse <|> mFuse
  | _, _ => none

def recordCmpCand (I : Isa) (ip : Nat) {ts : List Ty} (op : Op VNat ts) :
    Option CmpElideOp :=
  let { sig := _, code, args } := op
  match code, args with
  | .and (.bits n), (a, b, ()) =>
    if !(I.supportsTestFuse && Nat.ble n 64 && I.frame.bitWidths.contains n) then none
    else match a, b with
      | .var x, .var y => some (.andVarVar ip n x y)
      | .var x, .imm _ | .imm _, .var x => some (.andVarImm ip n x)
      | _, _ => none
  | .sext m n, (.var x, ()) =>
    if Nat.blt 0 m && Nat.blt m n && Nat.ble n 64 && I.frame.bitWidths.contains m &&
       (I.supportsTestFuse || I.supportsCmpMem (.bits m)) then
      some (.sext ip m n x)
    else none
  | .zext m n, (.var x, ()) =>
    if Nat.blt 0 m && Nat.blt m n && Nat.ble n 64 && I.frame.bitWidths.contains m &&
       (I.supportsTestFuse || I.supportsCmpMem (.bits m)) then
      some (.zext ip m n x)
    else none
  | _, _ => none

partial def scanCmpElide (I : Isa) (zx : Trie Bool) (useCnt : Trie Nat) (addrDeps : Trie (List Nat))
    (availLoad : Trie (Nat × Nat × List Nat)) (availOp : Trie CmpElideOp) :
    Tree → List CmpFold → List CmpFold
  | .let_ _ ip nv0 _ op k, acc =>
    match matchCmpFuse I useCnt availLoad availOp ip op with
    | some fold => scanCmpElide I zx useCnt addrDeps availLoad availOp k (fold :: acc)
    | none =>
      let availOp' :=
        if useCnt.getD nv0 0 > 0 then
          match recordCmpCand I ip op with
          | some cand => availOp.insert nv0 cand
          | none => availOp
        else availOp
      scanCmpElide I zx useCnt addrDeps availLoad availOp' k acc
  | .load _ ip x t a k, acc =>
    let availLoad' :=
      if useCnt.getD x 0 > 0 then
        match t with
        | .bits w =>
          let isZx := match a with | .var v => zx.getD v false | .imm _ => false
          let okMem := if isZx then
            I.supportsCmpMemZextIdx (.bits w) || I.supportsTestMemZextIdx (.bits w)
          else I.supportsCmpMem (.bits w) || I.supportsTestMem (.bits w)
          if okMem then
            availLoad.insert x (ip, w, addrDeps.getD ip (argVarIds a))
          else availLoad
        | _ => availLoad
      else availLoad
    scanCmpElide I zx useCnt addrDeps availLoad' availOp k acc
  | .store _ _ _ _ _ k, acc =>
    scanCmpElide I zx useCnt addrDeps .empty availOp k acc
  | .call _ _ _ _ _ _ _ k, acc =>
    scanCmpElide I zx useCnt addrDeps .empty availOp k acc
  | .jnz _ _ _ _ t e, acc =>
    let acc1 := scanCmpElide I zx useCnt addrDeps availLoad availOp t acc
    scanCmpElide I zx useCnt addrDeps availLoad availOp e acc1
  | .skip _ _ k, acc =>
    scanCmpElide I zx useCnt addrDeps availLoad availOp k acc
  | .group _ bs k, acc =>
    let acc1 := foldTB (fun a _ _ b => scanCmpElide I zx useCnt addrDeps .empty .empty b a) acc bs
    scanCmpElide I zx useCnt addrDeps availLoad availOp k acc1
  | _, acc => acc

def scanCmpElideB (I : Isa) (zx : Trie Bool) (useCnt : Trie Nat)
    (addrDeps : Trie (List Nat)) (bs : TreeBlocks) (acc : List CmpFold) : List CmpFold :=
  foldTB (fun a _ _ b => scanCmpElide I zx useCnt addrDeps .empty .empty b a) acc bs

def commitCmpFolds (useCnt : Trie Nat) (folds : List CmpFold)
    (init : Trie Bool × Trie (List Nat)) : Trie Bool × Trie (List Nat) :=
  let opCnt0 := folds.lfoldl (fun (acc : Trie Nat) f =>
    match f.opUsed? with
    | some (_, t, _) => acc.insert t (acc.getD t 0 + 1)
    | none => acc) .empty
  let opCnt := folds.lfoldl (fun (acc : Trie Nat) f =>
    match f.opUsed2? with
    | some (_, t, _) => acc.insert t (acc.getD t 0 + 1)
    | none => acc) opCnt0
  let elidedOp (t : Nat) : Bool :=
    let uc := useCnt.getD t 0
    uc > 0 && Nat.beq (opCnt.getD t 0) uc
  let opOk (f : CmpFold) : Bool :=
    match f.opUsed? with
    | some (_, t, _) =>
      elidedOp t && match f.opUsed2? with
        | some (_, t2, _) => elidedOp t2
        | none => true
    | none => false
  -- An elided op `t` contributes 1 folded use to ext `z` iff every fold of `t` saw `z` live.
  let opExtState := folds.lfoldl (fun (acc : Trie (Option Nat)) f =>
    match f.opUsed? with
    | some (_, t, _) =>
      if !opOk f then acc
      else
        let ez? := f.extUsed?.map (·.2.1)
        match acc.find? t with
        | none => acc.insert t ez?
        | some prev? => if prev? == ez? then acc else acc.insert t none
    | none => acc) .empty
  let (extCnt, _) := folds.lfoldl (fun ((cnt, seen) : Trie Nat × Trie Bool) f =>
    match f.opUsed? with
    | some (_, t, _) =>
      if seen.getD t false || !opOk f then (cnt, seen)
      else
        let seen' := seen.insert t true
        match opExtState.getD t none with
        | some z => (cnt.insert z (cnt.getD z 0 + 1), seen')
        | none => (cnt, seen')
    | none => (cnt, seen)) (.empty, .empty)
  let elidedExt (z : Nat) : Bool :=
    let uc := useCnt.getD z 0
    uc > 0 && Nat.beq (extCnt.getD z 0) uc
  -- An elided op `t` (no ext, 1-op) contributes 1 folded use to load `x` iff every fold of `t`
  -- saw `x` live; 2-op folds (`opUsed2?.isSome`, each `useCnt == 1`) are credited directly below.
  let opLoadState := folds.lfoldl (fun (acc : Trie (Option Nat)) f =>
    match f.opUsed?, f.opUsed2?, f.extUsed? with
    | some (_, t, _), none, none =>
      if !elidedOp t then acc
      else
        let lx? := f.loadUsed?.map (·.2.1)
        match acc.find? t with
        | none => acc.insert t lx?
        | some prev? => if prev? == lx? then acc else acc.insert t none
    | _, _, _ => acc) .empty
  -- An elided ext `z` contributes 1 folded use to load `x` iff every fold of `z` saw `x`.
  let extLoadState := folds.lfoldl (fun (acc : Trie (Option Nat)) f =>
    match f.opUsed?, f.extUsed? with
    | some (_, t, _), some (_, z, _) =>
      if !(elidedOp t && elidedExt z) then acc
      else
        let lx? := f.loadUsed?.map (·.2.1)
        match acc.find? z with
        | none => acc.insert z lx?
        | some prev? => if prev? == lx? then acc else acc.insert z none
    | _, _ => acc) .empty
  let loadCnt0 := folds.lfoldl (fun (acc : Trie Nat) f =>
    match f.opUsed?, f.opUsed2?, f.extUsed?, f.loadUsed? with
    | none, _, _, some (_, x, _) => acc.insert x (acc.getD x 0 + 1)
    | some _, some _, none, some (_, x, _) =>
      if opOk f then acc.insert x (acc.getD x 0 + 1) else acc
    | _, _, _, _ => acc) .empty
  let (loadCnt1, _) := folds.lfoldl (fun ((cnt, seen) : Trie Nat × Trie Bool) f =>
    match f.opUsed?, f.opUsed2?, f.extUsed? with
    | some (_, t, _), none, none =>
      if seen.getD t false || !elidedOp t then (cnt, seen)
      else
        let seen' := seen.insert t true
        match opLoadState.getD t none with
        | some x => (cnt.insert x (cnt.getD x 0 + 1), seen')
        | none => (cnt, seen')
    | _, _, _ => (cnt, seen)) (loadCnt0, .empty)
  let (loadCnt, _) := folds.lfoldl (fun ((cnt, seen) : Trie Nat × Trie Bool) f =>
    match f.opUsed?, f.extUsed? with
    | some (_, t, _), some (_, z, _) =>
      if seen.getD z false || !(elidedOp t && elidedExt z) then (cnt, seen)
      else
        let seen' := seen.insert z true
        match extLoadState.getD z none with
        | some x => (cnt.insert x (cnt.getD x 0 + 1), seen')
        | none => (cnt, seen')
    | _, _ => (cnt, seen)) (loadCnt1, .empty)
  let elidedLoad (x : Nat) : Bool :=
    let uc := useCnt.getD x 0
    uc > 0 && Nat.beq (loadCnt.getD x 0) uc
  folds.lfoldl (fun ((eip, deps) : Trie Bool × Trie (List Nat)) f =>
    match f.opUsed? with
    | some (ipOp, _, fallbackDeps) =>
      if !opOk f then (eip, deps)
      else
        let eip0 := eip.insert ipOp true
        let eip1 := match f.opUsed2? with | some (ip2, _, _) => eip0.insert ip2 true | none => eip0
        let fb := match f.opUsed2? with
          | some (_, _, fb2) => dedup (fallbackDeps ++ fb2)
          | none => fallbackDeps
        match f.extUsed? with
        | some (ipZ, z, zDeps) =>
          if elidedExt z then
            let eip2 := eip1.insert ipZ true
            match f.loadUsed? with
            | some (ipL, x, ldeps) =>
              if elidedLoad x then
                (eip2.insert ipL true, deps.insert f.ipCmp (dedup (ldeps ++ f.otherVars)))
              else (eip2, deps.insert f.ipCmp (dedup (zDeps ++ f.otherVars)))
            | none => (eip2, deps.insert f.ipCmp (dedup (zDeps ++ f.otherVars)))
          else (eip1, deps.insert f.ipCmp fb)
        | none =>
          match f.loadUsed? with
          | some (ipL, x, ldeps) =>
            if elidedLoad x then
              (eip1.insert ipL true, deps.insert f.ipCmp (dedup (ldeps ++ f.otherVars)))
            else (eip1, deps.insert f.ipCmp fb)
          | none => (eip1, deps.insert f.ipCmp fb)
    | none =>
      match f.loadUsed? with
      | some (ipL, x, ldeps) =>
        if elidedLoad x then
          (eip.insert ipL true, deps.insert f.ipCmp (dedup (ldeps ++ f.otherVars)))
        else (eip, deps)
      | none => (eip, deps)) init

partial def rewriteCmpElide (eip : Trie Bool) : Tree → Tree
  | .let_ lv ip nv0 ts op k =>
    let k' := rewriteCmpElide eip k
    if eip.getD ip false then .skip lv ip k' else .let_ lv ip nv0 ts op k'
  | .load lv ip x t a k =>
    let k' := rewriteCmpElide eip k
    if eip.getD ip false then .skip lv ip k' else .load lv ip x t a k'
  | .store lv ip t v a k => .store lv ip t v a (rewriteCmpElide eip k)
  | .call lv ip nv0 g as bs args k => .call lv ip nv0 g as bs args (rewriteCmpElide eip k)
  | .jnz lv ip c l t e => .jnz lv ip c l (rewriteCmpElide eip t) (rewriteCmpElide eip e)
  | .skip lv ip k => .skip lv ip (rewriteCmpElide eip k)
  | .group lv bs k => .group lv (mapTB (rewriteCmpElide eip) bs) (rewriteCmpElide eip k)
  | t => t

def rewriteCmpElideB (eip : Trie Bool) : TreeBlocks → TreeBlocks :=
  mapTB (rewriteCmpElide eip)

/-- Elide `and` (into `test`), `sext`/`zext` (into narrow `cmp`), and straight-line `load`
(into memory-operand `cmp`/`test`) when every raw use of the candidate folds before any
intervening `store`/`call`/block boundary and `I` supports it. -/
def elideCmpTreeDeps (I : Isa) (t : Tree) (elideIps : Trie Bool)
    (addrDeps : Trie (List Nat)) (zx : Trie Bool := .empty) :
    Tree × Trie Bool × Trie (List Nat) :=
  let enabled := I.supportsTestFuse ||
    I.frame.bitWidths.lany fun w => I.supportsCmpMem (.bits w) || I.supportsTestMem (.bits w)
  if !enabled then (t, elideIps, addrDeps)
  else
    let useCnt := countRawUses addrDeps t .empty
    let folds := scanCmpElide I zx useCnt addrDeps .empty .empty t []
    let (newEip, newDeps) := commitCmpFolds useCnt folds (elideIps, addrDeps)
    (rewriteCmpElide newEip t, newEip, newDeps)

/-! ## Memory Read-Modify-Write Elision (`load; alu; store -> rmwMem`, untrusted) -/

structure RmwCand where
  ipL : Nat
  ipA : Nat
  w : Nat
  x : Nat
  aL : Arg VNat i64
  ldeps : List Nat
  rhsVars : List Nat
  extraIps : List Nat := []

partial def scanRmwElide (I : Isa) (useCnt : Trie Nat) (addrDeps : Trie (List Nat))
    (defs : Trie DefFact) (elidedVars : Trie Bool)
    (availLoad : Trie (Nat × Nat × Arg VNat i64 × List Nat))
    (availZext : Trie (Nat × Nat × Nat))
    (availNarrowRmw : Trie RmwCand)
    (availRmw : Trie RmwCand) :
    Tree → Trie Bool × Trie (List Nat) → Trie Bool × Trie (List Nat)
  | .let_ _ ip nv0 ts op k, acc =>
    let { sig := _, code, args } := op
    let df? := recordDefC I.gpr.addrCse defs code args
    let defs' := match df? with | some df => defs.insert nv0 df | none => defs
    if acc.1.getD ip false then
      scanRmwElide I useCnt addrDeps defs' (elidedVars.insert nv0 true)
        availLoad availZext availNarrowRmw availRmw k acc
    else
      let r0? := I.frame.allocatable.head?
      let rmwOk (w : Nat) (rop : RmwOp) (isVar : Bool) : Bool :=
        match (if isVar then r0?.map .gpr else some (.imm 0#w)) with
        | some pb => (I.gpr.rmwMem w (rop.toOpCode w) (.baseDisp I.frame.sp 0) pb).isSome
        | none => false
      let availZext' :=
        if Nat.beq (useCnt.getD nv0 0) 1 then
          match df? with
          | some (.zextVar m n x) =>
            if Nat.blt 0 m && Nat.blt m n && Nat.ble n 64 && I.frame.bitWidths.contains m then
              availZext.insert nv0 (ip, m, x)
            else availZext
          | _ => availZext
        else availZext
      let cand? : Option RmwCand :=
        if !(Nat.beq (useCnt.getD nv0 0) 1) then none
        else match ts, df? with
          | [.bits w], some (.truncVar _ n' a) =>
            if Nat.beq w n' then
              (availNarrowRmw.find? a).bind fun c =>
                if Nat.beq c.w w then some { c with extraIps := ip :: c.extraIps } else none
            else none
          | [.bits w], some df =>
            if !(Nat.ble w 64 && I.frame.bitWidths.contains w) then none
            else (rmwFact w df).bind fun (rop, a1, rhs) =>
              let trySide (x : Nat) (rhsVars : List Nat) : Option RmwCand :=
                match availLoad.find? x with
                | some (ipL, lw, aL, ldeps) =>
                  if Nat.beq lw w && !(rhsVars.lany (elidedVars.getD · false)) &&
                     rmwOk w rop !rhsVars.isEmpty then
                    some ⟨ipL, ip, w, x, aL, ldeps, rhsVars, []⟩
                  else none
                | none => none
              let rv1 := match rhs with | .var z => [z] | .imm _ => []
              trySide a1 rv1 <|>
                if rop.isComm then
                  match rhs with | .var a2 => trySide a2 [a1] | .imm _ => none
                else none
          | _, _ => none
      let narrowCand? : Option RmwCand :=
        if !(Nat.beq (useCnt.getD nv0 0) 1) then none
        else match ts, df? with
          | [.bits w], some df =>
            if !(Nat.ble w 64 && I.frame.bitWidths.contains w) then none
            else (rmwFact w df).bind fun (rop, a1, rhs) =>
              let tryZSide (z : Nat) (rhsVars : List Nat) : Option RmwCand :=
                match availZext.find? z with
                | some (ipZ, m, x) =>
                  match availLoad.find? x with
                  | some (ipL, lw, aL, ldeps) =>
                    if Nat.beq lw m && Nat.blt m w && !(rhsVars.lany (elidedVars.getD · false)) &&
                       rmwOk m rop !rhsVars.isEmpty then
                      some ⟨ipL, ip, m, x, aL, ldeps, rhsVars, [ipZ]⟩
                    else none
                  | none => none
                | none => none
              let rv1 := match rhs with | .var v => [v] | .imm _ => []
              tryZSide a1 rv1 <|>
                if rop.isComm then
                  match rhs with | .var a2 => tryZSide a2 [a1] | .imm _ => none
                else none
          | _, _ => none
      let availNarrowRmw' := match narrowCand? with
        | some c => availNarrowRmw.insert nv0 c
        | none => availNarrowRmw
      let availRmw' := match cand? with
        | some c => availRmw.insert nv0 c
        | none => availRmw
      scanRmwElide I useCnt addrDeps defs' elidedVars
        availLoad availZext' availNarrowRmw' availRmw' k acc
  | .load _ ip x t a k, acc =>
    if acc.1.getD ip false then
      scanRmwElide I useCnt addrDeps defs (elidedVars.insert x true)
        availLoad availZext availNarrowRmw availRmw k acc
    else
      let availLoad' :=
        if Nat.beq (useCnt.getD x 0) 1 then
          match t with
          | .bits w =>
            if Nat.ble w 64 && I.frame.bitWidths.contains w then
              availLoad.insert x (ip, w, a, addrDeps.getD ip (argVarIds a))
            else availLoad
          | _ => availLoad
        else availLoad
      scanRmwElide I useCnt addrDeps defs elidedVars
        availLoad' availZext availNarrowRmw availRmw k acc
  | .store _ ip t v a k, (eip, rdeps) =>
    let (eip', rdeps') := match t, v with
      | .bits wS, .var y =>
        match availRmw.find? y with
        | some c =>
          let sameAddr := c.aL == a ||
            (match c.aL, a with
             | .var pL, .var pS =>
               elidedVars.getD pL false && elidedVars.getD pS false &&
                 addrDefOf true defs pL == addrDefOf true defs pS &&
                 (addrDefOf true defs pL).isSome
             | _, _ => false)
          if Nat.beq c.w wS && sameAddr then
            let newEip0 := (eip.insert c.ipL true).insert c.ipA true
            let newEip := c.extraIps.lfoldl (fun e ipX => e.insert ipX true) newEip0
            let newDeps := dedup (c.ldeps ++ c.rhsVars ++ addrDeps.getD ip (argVarIds a))
            (newEip, rdeps.insert ip newDeps)
          else (eip, rdeps)
        | none => (eip, rdeps)
      | _, _ => (eip, rdeps)
    scanRmwElide I useCnt addrDeps defs elidedVars .empty .empty .empty .empty k (eip', rdeps')
  | .call _ _ _ _ _ _ _ k, acc =>
    scanRmwElide I useCnt addrDeps defs elidedVars .empty .empty .empty .empty k acc
  | .jnz _ _ _ _ t e, acc =>
    let acc1 := scanRmwElide I useCnt addrDeps defs elidedVars .empty .empty .empty .empty t acc
    scanRmwElide I useCnt addrDeps defs elidedVars .empty .empty .empty .empty e acc1
  | .skip _ _ k, acc =>
    scanRmwElide I useCnt addrDeps defs elidedVars availLoad availZext availNarrowRmw availRmw k acc
  | .group _ bs k, acc =>
    let acc1 := foldTB (fun a _ _ b =>
      scanRmwElide I useCnt addrDeps defs elidedVars .empty .empty .empty .empty b a) acc bs
    scanRmwElide I useCnt addrDeps defs elidedVars .empty .empty .empty .empty k acc1
  | _, acc => acc

def scanRmwElideB (I : Isa) (useCnt : Trie Nat) (addrDeps : Trie (List Nat))
    (defs : Trie DefFact) (elidedVars : Trie Bool)
    (bs : TreeBlocks) (acc : Trie Bool × Trie (List Nat)) : Trie Bool × Trie (List Nat) :=
  foldTB (fun a _ _ b =>
    scanRmwElide I useCnt addrDeps defs elidedVars .empty .empty .empty .empty b a) acc bs

/-- Elide straight-line `load; alu; store` at the same address when `I.gpr.rmwMem` handles it. -/
def elideRmwTreeDeps (I : Isa) (t : Tree) (elideIps : Trie Bool)
    (addrDeps : Trie (List Nat)) : Tree × Trie Bool × Trie (List Nat) :=
  let enabled := I.frame.bitWidths.lany fun w =>
    (I.gpr.rmwMem w (.add (.bits w)) (.baseDisp I.frame.sp 0) (.imm 0#w)).isSome
  if !enabled then (t, elideIps, .empty)
  else
    let useCnt := countRawUses addrDeps t .empty
    let (newEip, rmwDeps) :=
      scanRmwElide I useCnt addrDeps .empty .empty .empty .empty .empty .empty t (elideIps, .empty)
    (rewriteCmpElide newEip t, newEip, rmwDeps)

/-! ## Memory-Operand Binary ALU Elision (`load; alu -> aluMem`, untrusted) -/

def matchAluMemOp (I : Isa) (r0 : I.Reg) (elideIps : Trie Bool)
    (availLoad : Trie (Nat × Nat × List Nat)) (ipA nv0 : Nat) {ts : List Ty}
    (op : Op VNat ts) :
    Option (Nat × Nat × Nat × Option Nat × List Nat) :=
  if elideIps.getD ipA false then none
  else
    let check {w : Nat} (c0 : OpCode [.bits w, .bits w] [.bits w]) (isSub : Bool)
        (a b : Arg VNat (.bits w)) : Option (Nat × Nat × Nat × Option Nat × List Nat) :=
      if !isStdBitWidth w then none
      else
        let trySide (memRhs : Bool) (x : Nat) (other : Arg VNat (.bits w)) :=
          let wantSide := match other with | .var _ => true | .imm _ => isSub && memRhs
          if !wantSide then none
          else match availLoad.find? x with
            | some (ipL, lw, ldeps) =>
              if !Nat.beq lw w then none
              else
                let (pb, ov?) : PArg I.Reg I.VReg I.Cond (.bits w) × Option Nat :=
                  match other with
                  | .var y => (.gpr r0, some y)
                  | .imm c => (.imm (c.setWidth w), none)
                if (I.gpr.aluMem w c0 memRhs (.baseDisp I.frame.sp 0) pb r0).isSome then
                  some (ipL, ipA, nv0, ov?, ldeps)
                else none
            | none => none
        (match a with | .var x => trySide false x b | _ => none) <|>
          (match b with | .var y => trySide true y a | _ => none)
    let { sig := _, code, args } := op
    match code, args with
    | .add (.bits w), (a, b, ()) => check (.add (.bits w)) false a b
    | .sub (.bits w), (a, b, ()) => check (.sub (.bits w)) true a b
    | .mul (.bits w), (a, b, ()) => check (.mul (.bits w)) false a b
    | .and (.bits w), (a, b, ()) => check (.and (.bits w)) false a b
    | .or  (.bits w), (a, b, ()) => check (.or  (.bits w)) false a b
    | .xor (.bits w), (a, b, ()) => check (.xor (.bits w)) false a b
    | _, _ => none

partial def scanAluMemElide (I : Isa) (r0 : I.Reg) (useCnt : Trie Nat) (elideIps : Trie Bool)
    (addrDeps : Trie (List Nat)) (availLoad : Trie (Nat × Nat × List Nat)) :
    Tree → Trie Bool × Trie (List Nat) × List (Nat × Nat × Nat × Option Nat × List Nat) →
      Trie Bool × Trie (List Nat) × List (Nat × Nat × Nat × Option Nat × List Nat)
  | .let_ _ ip nv0 _ op k, (eip, adeps, cands) =>
    let (eip', adeps', cands') :=
      if (addrDeps.find? ip).isSome then (eip, adeps, cands)
      else match matchAluMemOp I r0 elideIps availLoad ip nv0 op with
        | some c@(ipL, _, _, ov?, ldeps) =>
          (eip.insert ipL true, adeps.insert ip (dedup (ldeps ++ ov?.toList)), c :: cands)
        | none => (eip, adeps, cands)
    scanAluMemElide I r0 useCnt elideIps addrDeps availLoad k (eip', adeps', cands')
  | .load _ ip x t a k, acc =>
    let availLoad' :=
      if !elideIps.getD ip false && Nat.beq (useCnt.getD x 0) 1 then
        match t with
        | .bits w =>
          if isStdBitWidth w then availLoad.insert x (ip, w, addrDeps.getD ip (argVarIds a))
          else availLoad
        | _ => availLoad
      else availLoad
    scanAluMemElide I r0 useCnt elideIps addrDeps availLoad' k acc
  | .store _ _ _ _ _ k, acc | .call _ _ _ _ _ _ _ k, acc =>
    scanAluMemElide I r0 useCnt elideIps addrDeps .empty k acc
  | .jnz _ _ _ _ t e, acc =>
    let acc1 := scanAluMemElide I r0 useCnt elideIps addrDeps availLoad t acc
    scanAluMemElide I r0 useCnt elideIps addrDeps availLoad e acc1
  | .skip _ _ k, acc =>
    scanAluMemElide I r0 useCnt elideIps addrDeps availLoad k acc
  | .group _ bs k, acc =>
    let acc1 := foldTB (fun a _ _ b =>
      scanAluMemElide I r0 useCnt elideIps addrDeps .empty b a) acc bs
    scanAluMemElide I r0 useCnt elideIps addrDeps availLoad k acc1
  | _, acc => acc

def scanAluMemElideB (I : Isa) (r0 : I.Reg) (useCnt : Trie Nat) (elideIps : Trie Bool)
    (addrDeps : Trie (List Nat)) (bs : TreeBlocks)
    (acc : Trie Bool × Trie (List Nat) × List (Nat × Nat × Nat × Option Nat × List Nat)) :
    Trie Bool × Trie (List Nat) × List (Nat × Nat × Nat × Option Nat × List Nat) :=
  foldTB (fun a _ _ b => scanAluMemElide I r0 useCnt elideIps addrDeps .empty b a) acc bs

/-- Elide single-use straight-line `load` into `I.gpr.aluMem` when no interfering `store`/`call`
intervenes, returning `(rewrittenTree, elideIps, addrDeps, aluMemCands)`. -/
def elideAluMemTreeDeps (I : Isa) (t : Tree) (elideIps : Trie Bool)
    (addrDeps : Trie (List Nat)) :
    Tree × Trie Bool × Trie (List Nat) × List (Nat × Nat × Nat × Option Nat × List Nat) :=
  match I.frame.allocatable.head? with
  | none => (t, elideIps, addrDeps, [])
  | some r0 =>
    let enabled := I.frame.bitWidths.lany fun w =>
      isStdBitWidth w &&
        (I.gpr.aluMem w (.add (.bits w)) false (.baseDisp I.frame.sp 0) (.gpr r0) r0).isSome
    if !enabled then (t, elideIps, addrDeps, [])
    else
      let useCnt := countRawUses addrDeps t .empty
      let (newEip, newDeps, cands) := scanAluMemElide I r0 useCnt elideIps addrDeps .empty
        t (elideIps, addrDeps, [])
      (rewriteCmpElide newEip t, newEip, newDeps, cands)

/-! ## Join-Point Liveness Fixpoint, `acrossCalls`, and `loopBlocks` -/

partial def Tree.blocks : Tree → List (Nat × List (Nat × Ty) × Tree)
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => k.blocks
  | .jnz _ _ _ _ t e => t.blocks ++ e.blocks
  | .group _ bs k => collectTB (fun l ps b => (l, ps, b) :: b.blocks) bs ++ k.blocks
  | .jump .. | .ret .. | .exit .. | .stop _ => []

def TreeBlocks.blocks : TreeBlocks → List (Nat × List (Nat × Ty) × Tree) :=
  collectTB (fun l ps b => (l, ps, b) :: b.blocks)

partial def allJumps : Tree → List Nat
  | .jump _ _ j _ _ => [j]
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => allJumps k
  | .jnz _ _ _ _ t e => union (allJumps t) (allJumps e)
  | .group _ bs k => union (foldTB (fun a _ _ b => union a (allJumps b)) [] bs) (allJumps k)
  | .ret .. | .exit .. | .stop _ => []

def allJumpsB (bs : TreeBlocks) : List Nat :=
  foldTB (fun a _ _ b => union a (allJumps b)) [] bs

private partial def unionWithSet (a : List Nat) (aSet : Std.HashSet Nat) (b : List Nat) :
    List Nat × Std.HashSet Nat :=
  match b with
  | [] => (a, aSet)
  | [x] => if aSet.contains x then (a, aSet) else (a ++ [x], aSet.insert x)
  | _ =>
    let rec go (bs : List Nat) (s : Std.HashSet Nat) (added : List Nat) :
        List Nat × Std.HashSet Nat :=
      match bs with
      | [] => if added.isEmpty then (a, s) else (a ++ added.reverse, s)
      | x :: rest =>
        if s.contains x then go rest s added
        else go rest (s.insert x) (x :: added)
    go b aSet []

private def eraseOneWithSet (x : Nat) (a : List Nat) (aSet : Std.HashSet Nat) :
    List Nat × Std.HashSet Nat :=
  if !aSet.contains x then (a, aSet)
  else (a.lfilter (!Nat.beq · x), aSet.erase x)

private partial def eraseRangeWithSet (nv0 n : Nat) (a : List Nat) (aSet : Std.HashSet Nat) :
    List Nat × Std.HashSet Nat :=
  match n with
  | 0 => (a, aSet)
  | 1 => eraseOneWithSet nv0 a aSet
  | _ =>
    let rec rm (i : Nat) (s : Std.HashSet Nat) (hit : Bool) : Std.HashSet Nat × Bool :=
      match i with
      | 0 => (s, hit)
      | k + 1 =>
        let v := nv0 + k
        if s.contains v then rm k (s.erase v) true else rm k s hit
    let (s', hit) := rm n aSet false
    if !hit then (a, s')
    else (a.lfilter (fun z => !(Nat.ble nv0 z && Nat.blt z (nv0 + n))), s')

def defRange (nv0 n : Nat) : List Nat :=
  match n with
  | 0 => []
  | 1 => [nv0]
  | _ => (List.range n).lmap (nv0 + ·)

partial def fillLiveAux (lTrie : Trie (List Nat)) (addrDeps rmwDeps : Trie (List Nat))
    (mapArgs : List Nat → List Nat) : Tree → List Nat × Std.HashSet Nat × Tree
  | .let_ _ ip nv0 ts op k =>
    let (klv, kSet, k) := fillLiveAux lTrie addrDeps rmwDeps mapArgs k
    let ops := addrDeps.getD ip (opVarIds op)
    let (lv0, s0) := eraseRangeWithSet nv0 ts.length klv kSet
    let (lv, s) := unionWithSet lv0 s0 ops
    (lv, s, .let_ lv ip nv0 ts op k)
  | .load _ ip x t a k =>
    let (klv, kSet, k) := fillLiveAux lTrie addrDeps rmwDeps mapArgs k
    let aUses := addrDeps.getD ip (argVarIds a)
    let (lv0, s0) := eraseOneWithSet x klv kSet
    let (lv, s) := unionWithSet lv0 s0 aUses
    (lv, s, .load lv ip x t a k)
  | .store _ ip t v a k =>
    let (klv, kSet, k) := fillLiveAux lTrie addrDeps rmwDeps mapArgs k
    let (lv, s) := unionWithSet klv kSet (storeVarIds addrDeps rmwDeps ip v a)
    (lv, s, .store lv ip t v a k)
  | .call _ ip nv0 g as bs args k =>
    let (klv, kSet, k) := fillLiveAux lTrie addrDeps rmwDeps mapArgs k
    let (lv0, s0) := eraseRangeWithSet nv0 bs.length klv kSet
    let (lv, s) := unionWithSet lv0 s0 (mapArgs (tupVarIds args))
    (lv, s, .call lv ip nv0 g as bs args k)
  | .jnz _ ip c l t e =>
    let (tlv, tSet, t) := fillLiveAux lTrie addrDeps rmwDeps mapArgs t
    let (elv, _, e) := fillLiveAux lTrie addrDeps rmwDeps mapArgs e
    let (lv0, s0) := unionWithSet tlv tSet elv
    let (lv, s) := unionWithSet lv0 s0 [c]
    (lv, s, .jnz lv ip c l t e)
  | .skip _ ip k =>
    let (klv, kSet, k) := fillLiveAux lTrie addrDeps rmwDeps mapArgs k
    (klv, kSet, .skip klv ip k)
  | .jump _ ip j ts args =>
    let a0 := mapArgs (tupVarIds args)
    let (lv, s) := unionWithSet a0 (hashSetOfList a0) (lTrie.getD j [])
    (lv, s, .jump lv ip j ts args)
  | .ret _ ip rs vs =>
    let lv := mapArgs (tupVarIds vs)
    (lv, hashSetOfList lv, .ret lv ip rs vs)
  | .exit _ ip g as args =>
    let lv := mapArgs (tupVarIds args)
    (lv, hashSetOfList lv, .exit lv ip g as args)
  | .stop ip => ([], {}, .stop ip)
  | .group _ bs k =>
    let (klv, kSet, k) := fillLiveAux lTrie addrDeps rmwDeps mapArgs k
    let bs' := mapTB (fun b => (fillLiveAux lTrie addrDeps rmwDeps mapArgs b).2.2) bs
    (klv, kSet, .group klv bs' k)

def fillLiveAuxB (lTrie : Trie (List Nat)) (addrDeps rmwDeps : Trie (List Nat))
    (mapArgs : List Nat → List Nat) : TreeBlocks → TreeBlocks :=
  mapTB (fun b => (fillLiveAux lTrie addrDeps rmwDeps mapArgs b).2.2)

def fillLive (lTrie : Trie (List Nat)) (addrDeps : Trie (List Nat) := .empty)
    (rmwDeps : Trie (List Nat) := .empty) (t : Tree) : List Nat × Tree :=
  let (lv, _, t') := fillLiveAux lTrie addrDeps rmwDeps id t
  (lv, t')

/-- Compact transfer-function skeleton for a block body, collapsing straight-line chains into a
single `(kill, gen)` summary while preserving exact `fillLive` live-set element order. -/
private inductive LiveSkel where
  | seq (kill : Std.HashSet Nat) (gen : List Nat) (tail : LiveSkel)
  | jnz (c : Nat) (t e : LiveSkel)
  | jump (j : Nat) (args : List Nat)
  | const (lv : List Nat)
private instance : Inhabited LiveSkel := ⟨.const []⟩

private def prependSkel (defs uses : List Nat) : LiveSkel → LiveSkel
  | .const lv => .const (union (eraseMany defs lv) uses)
  | .seq kill gen tail =>
    let kill' := defs.lfoldl (fun s x => s.insert x) kill
    let gen' := union (eraseMany defs gen) uses
    .seq kill' gen' tail
  | tail =>
    if defs.isEmpty && uses.isEmpty then tail
    else .seq (hashSetOfList defs) uses tail

private partial def mkLiveSkel (addrDeps rmwDeps : Trie (List Nat))
    (mapArgs : List Nat → List Nat) : Tree → LiveSkel
  | .let_ _ ip nv0 ts op k =>
    prependSkel (defRange nv0 ts.length) (addrDeps.getD ip (opVarIds op))
      (mkLiveSkel addrDeps rmwDeps mapArgs k)
  | .load _ ip x _ a k =>
    prependSkel [x] (addrDeps.getD ip (argVarIds a)) (mkLiveSkel addrDeps rmwDeps mapArgs k)
  | .store _ ip _ v a k =>
    prependSkel [] (storeVarIds addrDeps rmwDeps ip v a) (mkLiveSkel addrDeps rmwDeps mapArgs k)
  | .call _ _ nv0 _ _ bs args k =>
    prependSkel (defRange nv0 bs.length) (mapArgs (tupVarIds args))
      (mkLiveSkel addrDeps rmwDeps mapArgs k)
  | .jnz _ _ c _ t e =>
    let st := mkLiveSkel addrDeps rmwDeps mapArgs t
    let se := mkLiveSkel addrDeps rmwDeps mapArgs e
    match st, se with
    | .const tlv, .const elv => .const (union (union tlv elv) [c])
    | _, _ => .jnz c st se
  | .skip _ _ k | .group _ _ k => mkLiveSkel addrDeps rmwDeps mapArgs k
  | .jump _ _ j _ args => .jump j (mapArgs (tupVarIds args))
  | .ret _ _ _ vs => .const (mapArgs (tupVarIds vs))
  | .exit _ _ _ _ args => .const (mapArgs (tupVarIds args))
  | .stop _ => .const []

private partial def skelJumps : LiveSkel → List Nat → List Nat
  | .seq _ _ tail, acc => skelJumps tail acc
  | .jnz _ t e, acc => skelJumps t (skelJumps e acc)
  | .jump j _, acc => j :: acc
  | .const _, acc => acc

private partial def evalLiveSkel (lt : Std.HashMap Nat (List Nat)) : LiveSkel → List Nat
  | .const lv => lv
  | .jump j args => union args (lt.getD j [])
  | .jnz c t e => union (union (evalLiveSkel lt t) (evalLiveSkel lt e)) [c]
  | .seq kill gen tail =>
    let lv := evalLiveSkel lt tail
    let lv' := if kill.isEmpty then lv else lv.lfilter (!kill.contains ·)
    union lv' gen

/-- Generalized join-point liveness fixpoint over pre-summarized block skeletons. -/
partial def liveLabelsWith (bs0 : List (Nat × List (Nat × Ty) × Tree))
    (addrDeps rmwDeps : Trie (List Nat)) (mapArgs : List Nat → List Nat) :
    Trie (List Nat) :=
  let bs := bs0.lmap fun (l, ps, tb) =>
    let pvars := ps.lmap Prod.fst
    let skel := prependSkel pvars [] (mkLiveSkel addrDeps rmwDeps mapArgs tb)
    (l, skel, dedup (skelJumps skel []))
  let rec go : Nat → Bool → Std.HashMap Nat (List Nat) → Std.HashSet Nat →
      Std.HashMap Nat (List Nat)
    | 0, _, lt, _ => lt
    | fuel + 1, first, lt, prevCh =>
      let (lt', nextCh, ch) := bs.lfoldl (fun (lt, nch, ch) (l, skel, js) =>
        if !(first || js.lany (prevCh.contains ·)) then (lt, nch, ch)
        else
          let lv := evalLiveSkel lt skel
          if Nat.beq lv.length (lt.getD l []).length then (lt, nch, ch)
          else (lt.insert l lv, nch.insert l, true))
        (lt, {}, false)
      if ch then go fuel false lt' nextCh else lt
  let ltMap := go (8 * bs.length + 8) true {} {}
  ltMap.fold (fun t l lv => t.insert l lv) .empty

/-- Live-in variables (excluding own parameters) for every block label, by fixpoint iteration. -/
def liveLabels (bs0 : List (Nat × List (Nat × Ty) × Tree))
    (addrDeps : Trie (List Nat) := .empty) (rmwDeps : Trie (List Nat) := .empty) :
    Trie (List Nat) :=
  liveLabelsWith bs0 addrDeps rmwDeps id

private partial def acrossCallsGo : Tree → List Nat × Std.HashSet Nat → List Nat × Std.HashSet Nat
  | .call _ _ nv0 _ _ bs _ k, (acc, seen) =>
    let (acc1, seen1) := k.lv.lfoldl (fun (a, s) x =>
      if (Nat.ble nv0 x && Nat.blt x (nv0 + bs.length)) || s.contains x then (a, s)
      else (x :: a, s.insert x)) (acc, seen)
    acrossCallsGo k (acc1, seen1)
  | .let_ _ _ _ _ _ k, st | .load _ _ _ _ _ k, st | .store _ _ _ _ _ k, st
  | .skip _ _ k, st => acrossCallsGo k st
  | .jnz _ _ _ _ t e, st => acrossCallsGo e (acrossCallsGo t st)
  | .group _ bs k, st => acrossCallsGo k (foldTB (fun s _ _ b => acrossCallsGo b s) st bs)
  | .jump .., st | .ret .., st | .exit .., st | .stop _, st => st

private def acrossCallsGoB (bs : TreeBlocks) (st : List Nat × Std.HashSet Nat) :
    List Nat × Std.HashSet Nat :=
  foldTB (fun s _ _ b => acrossCallsGo b s) st bs

def acrossCalls (t : Tree) : List Nat :=
  (acrossCallsGo t ([], {})).1.reverse

partial def loopBlocks (bs : List (Nat × List (Nat × Ty) × Tree)) : Trie Bool :=
  let adj := bs.lfoldl (fun a (l, _, tb) => a.insert l (allJumps tb)) (.empty : Trie (List Nat))
  let maxFuel := bs.length * bs.length + bs.length + 1
  let canReach (src target : Nat) : Bool :=
    let rec dfs : Nat → List Nat → Trie Unit → Bool
      | 0, _, _ | _, [], _ => false
      | fuel + 1, x :: xs, vis =>
        if Nat.beq x target then true
        else if trieMem vis x then dfs fuel xs vis
        else dfs fuel (adj.getD x [] ++ xs) (vis.insert x ())
    dfs maxFuel (adj.getD src []) .empty
  bs.lfoldl (fun acc (l, _, _) => if canReach l l then acc.insert l true else acc) .empty

end Live
end LeanQbe.T
