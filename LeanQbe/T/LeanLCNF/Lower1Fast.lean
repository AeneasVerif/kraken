/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Lower1
public import LeanQbe.T.Trie

/-!
# Total Kernel-Reducible `O(N log N)` `LeanLCNF` Lowering (`Lower1Fast`)

Replaces all `O(N²)` association-list lookups, quadratic `++` literal/reference scans, `O(N²)`
deduplication / symbol-uniqueness passes, `O(V²)` `lExprToTFlat` variable resolution, and `O(V²)`
`TFlat.wfCheck` list indexing in `Basic.lean` / `Lower1.lean` with total, kernel-reducible
`StrTrie` / `NatMap` (binary `LeanQbe.T.Trie`, no `Std.TreeMap`) and difference-list
algorithms, accompanied by formal `<= std3` functional equivalence proofs (`lowerModuleFast_eq`,
`lowerModuleHoFast_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx toFlatArg toFlatArgs lExprToTFlat lBlocksToTBlocks TFlatFn)

@[expose] public section

/-! ## 1. `O(N · L)` / `O(N log K)` Maps, Deduplication & Symbol Uniqueness -/

/-- Injective base-`257` numeral of a byte list (digits `b + 1 ∈ [1, 256]`). -/
def bytesKey : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 1 + 257 * bytesKey bs

/-- Injective `Nat` key of a `String` (`bytesKey` of its UTF-8 bytes, `O(L)` bits). -/
def strKey (s : String) : Nat := bytesKey s.toByteArray.data.toList

/-- Total, kernel-reducible `O(L)` string map (binary `Trie` keyed by `strKey`). -/
abbrev StrTrie (α : Type) := Trie α

/-- Empty `StrTrie`. -/
def StrTrie.empty {α : Type} : StrTrie α := Trie.empty

/-- Look up a `String` key in `O(L)`. -/
def StrTrie.find? {α : Type} (t : StrTrie α) (s : String) : Option α := Trie.find? t (strKey s)

/-- Insert a `String` key in `O(L)`. -/
def StrTrie.insert {α : Type} (t : StrTrie α) (s : String) (v : α) : StrTrie α :=
  Trie.insert t (strKey s) v

/-- Total, kernel-reducible `O(log N)` `Nat` map (binary `Trie`). -/
abbrev NatMap (α : Type) := Trie α

/-- Empty `NatMap`. -/
def NatMap.empty {α : Type} : NatMap α := Trie.empty

/-- Look up a `Nat` key in `O(log N)`. -/
def NatMap.find? {α : Type} (t : NatMap α) (n : Nat) : Option α := Trie.find? t n

/-- Insert a `Nat` key in `O(log N)`. -/
def NatMap.insert {α : Type} (t : NatMap α) (n : Nat) (v : α) : NatMap α :=
  Trie.insert t n v

/-- Tail-recursive `StrTrie`-backed string deduplication loop. -/
def dedupStrGo : List String → StrTrie Unit → List String → List String
  | [], _, revAcc => revAcc.reverse
  | x :: xs, seen, revAcc =>
    if (seen.find? x).isSome then dedupStrGo xs seen revAcc
    else dedupStrGo xs (seen.insert x ()) (x :: revAcc)

/-- `O(N · L)` total kernel-reducible string deduplication matching `dedupStr`. -/
def dedupStrFast (xs : List String) : List String :=
  dedupStrGo xs .empty []

/-- Tail-recursive `NatMap`-backed `Nat` deduplication loop. -/
def dedupNatGo : List Nat → NatMap Unit → List Nat → List Nat
  | [], _, revAcc => revAcc.reverse
  | x :: xs, seen, revAcc =>
    if (seen.find? x).isSome then dedupNatGo xs seen revAcc
    else dedupNatGo xs (seen.insert x ()) (x :: revAcc)

/-- `O(N log K)` total kernel-reducible `Nat` deduplication matching `dedupNat`. -/
def dedupNatFast (xs : List Nat) : List Nat :=
  dedupNatGo xs .empty []

/-- Tail-recursive `StrTrie`-backed symbol uniqueness check loop. -/
def symsNodupGo : StrTrie Unit → List String → Bool
  | _, [] => true
  | seen, x :: xs =>
    if (seen.find? x).isSome then false
    else symsNodupGo (seen.insert x ()) xs

/-- `O(N · L)` total kernel-reducible symbol uniqueness check matching `symsNodup`. -/
def symsNodupFast (xs : List String) : Bool :=
  symsNodupGo .empty xs

/-! ## 2. `O(N)` Difference-List Reference, Literal, and Closure-Target Traversals -/

mutual
/-- Accumulate `.pap` targets of `c` onto `ps` in `O(|c|)` (`0` list appends). -/
def papsAcc : LcCode → List String → List String
  | .let_ _ _ v k, ps =>
    let ps' := papsAcc k ps
    match v with
    | .pap g _ => g :: ps'
    | _ => ps'
  | .jp _ _ b k, ps => papsAcc b (papsAcc k ps)
  | .cases _ alts, ps => altsPapsAcc alts ps
  | .oset _ _ _ k, ps | .uset _ _ _ k, ps | .sset _ _ _ _ _ k, ps | .setTag _ _ k, ps
  | .inc _ _ _ k, ps | .dec _ _ _ k, ps | .del _ k, ps => papsAcc k ps
  | .jmp _ _, ps | .ret _, ps | .unreach, ps => ps

/-- `papsAcc` over `cases` alternatives. -/
def altsPapsAcc : List (LcPat × LcCode) → List String → List String
  | [], ps => ps
  | (_, b) :: rest, ps => papsAcc b (altsPapsAcc rest ps)
end

/-- Collect all `.pap` target occurrences across `decls` in `O(N)` without `++`. -/
def collectModulePaps : List LcDecl → List String
  | [] => []
  | d :: ds => papsAcc d.body (collectModulePaps ds)

/-- `O(N · L)` `papTargets` matching `LcModule.papTargets`. -/
def papTargetsFast (m : LcModule) : List String :=
  dedupStrFast (collectModulePaps m.decls)

mutual
/-- Maximum `.ap` arity in `c` in `O(|c|)` (`0` allocations). -/
def maxApCode : LcCode → Nat
  | .let_ _ _ v k =>
    let a := maxApCode k
    match v with
    | .ap _ as => Nat.max a as.length
    | _ => a
  | .jp _ _ b k => Nat.max (maxApCode b) (maxApCode k)
  | .cases _ alts => altsMaxApCode alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => maxApCode k
  | .jmp _ _ | .ret _ | .unreach => 0

/-- `maxApCode` over `cases` alternatives. -/
def altsMaxApCode : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => Nat.max (maxApCode b) (altsMaxApCode rest)
end

/-- `O(N)` `maxAp` matching `LcModule.maxAp`. -/
def maxApFast (m : LcModule) : Nat :=
  m.decls.foldl (fun a d => Nat.max a (maxApCode d.body)) 0

mutual
/-- Accumulate `(string literals, big Nat literals ≥ 2^63)` in `O(|c|)` (`0` list appends). -/
def litsAcc : LcCode → List String × List Nat → List String × List Nat
  | .let_ _ _ v k, acc =>
    let (ss, ns) := litsAcc k acc
    match v with
    | .lit (.str s) => (s :: ss, ns)
    | .lit (.nat n) => if n < 2 ^ 63 then (ss, ns) else (ss, n :: ns)
    | _ => (ss, ns)
  | .jp _ _ b k, acc => litsAcc b (litsAcc k acc)
  | .cases _ alts, acc => altsLitsAcc alts acc
  | .oset _ _ _ k, acc | .uset _ _ _ k, acc | .sset _ _ _ _ _ k, acc | .setTag _ _ k, acc
  | .inc _ _ _ k, acc | .dec _ _ _ k, acc | .del _ k, acc => litsAcc k acc
  | .jmp _ _, acc | .ret _, acc | .unreach, acc => acc

/-- `litsAcc` over `cases` alternatives. -/
def altsLitsAcc : List (LcPat × LcCode) → List String × List Nat → List String × List Nat
  | [], acc => acc
  | (_, b) :: rest, acc => litsAcc b (altsLitsAcc rest acc)
end

/-- Collect all `(string literals, big Nat literals)` across `decls` in `O(N)` (`0` `++`). -/
def collectModuleLits : List LcDecl → List String × List Nat
  | [] => ([], [])
  | d :: ds => litsAcc d.body (collectModuleLits ds)

/-- Build a first-occurrence `StrTrie LcDecl` matching `decls.find? (·.name == f)`. -/
def declsFirstTrie (decls : List LcDecl) : StrTrie LcDecl :=
  decls.foldr (fun d t => t.insert d.name d) .empty

/-- `O(N · L)` closure-target table matching `LcModule.cloTargets`. -/
def cloTargetsFast (m : LcModule) : Except String (List CloTarget) :=
  let paps := papTargetsFast m
  let dmap := declsFirstTrie m.decls
  (paps.zip (List.range paps.length)).mapM fun (f, i) =>
    match dmap.find? f with
    | some d =>
      if d.retTy.width == 64 && d.params.all (·.ty.width == 64) then
        pure (i, mangleLc f, d.params.length)
      else throw s!"LeanLCNF: closure target {f} is not boxed"
    | none => throw s!"LeanLCNF: closure target {f} has no code"

/-! ## 3. `O(V log V)` `lExprToTFlatFast`, `wfCheckFast`, and `finishFnFast` -/

/-- `NatMap`-backed `O(log V)` de Bruijn context mirroring `Frontend.C0.LFlatCtx`. -/
structure LFlatCtxFast where
  vdepth : Nat := 0
  ldepth : Nat := 0
  vars : NatMap (Nat × Ty) := .empty
  lbls : NatMap (Nat × List Ty) := .empty

def LFlatCtxFast.pushVar (c : LFlatCtxFast) (lv : LVar) : LFlatCtxFast :=
  { c with vdepth := c.vdepth + 1, vars := c.vars.insert lv.id (c.vdepth, lv.ty) }

def LFlatCtxFast.pushVars (c : LFlatCtxFast) (lvs : List LVar) : LFlatCtxFast :=
  lvs.foldl LFlatCtxFast.pushVar c

def LFlatCtxFast.pushLbl (c : LFlatCtxFast) (lid : Nat) (ts : List Ty) : LFlatCtxFast :=
  { c with ldepth := c.ldepth + 1, lbls := c.lbls.insert lid (c.ldepth, ts) }

def LFlatCtxFast.lookupVar (c : LFlatCtxFast) (id : Nat) (t : Ty) : Except String (Arg K t) :=
  match c.vars.find? id with
  | some (lvl, t') =>
    if _ : t' = t then pure (.var (c.vdepth - 1 - lvl))
    else throw s!"LFlatCtx: variable {id} type mismatch"
  | none => throw s!"LFlatCtx: unbound variable {id}"

def LFlatCtxFast.lookupLbl (c : LFlatCtxFast) (lid : Nat) (ts : List Ty) : Except String Nat :=
  match c.lbls.find? lid with
  | some (lvl, ts') =>
    if ts' == ts then pure (c.ldepth - 1 - lvl)
    else throw s!"LFlatCtx: label {lid} signature mismatch"
  | none => throw s!"LFlatCtx: unbound label {lid}"

def toFlatArgFast (c : LFlatCtxFast) (t : Ty) : LArg → Except String (Arg K t)
  | .var id t' => if t' == t then c.lookupVar id t else throw s!"toFlatArg: var {id} ty"
  | .imm t' v => if h : t' = t then pure (.imm (h ▸ v)) else throw "toFlatArg: imm ty"

def toFlatArgsFast (c : LFlatCtxFast) :
    (ts : List Ty) → List LArg → Except String (Tup (Arg K) ts)
  | [], [] => pure ()
  | t :: ts, a :: as => do pure (← toFlatArgFast c t a, ← toFlatArgsFast c ts as)
  | _, _ => throw "toFlatArgs: arity mismatch"

mutual
/-- `O(V log V)` conversion from `LExpr` to `TFlat rs` matching `lExprToTFlat`. -/
def lExprToTFlatFast (c : LFlatCtxFast) (rs : List Ty) : LExpr → Except String (TFlat rs)
  | .let_ op binders k => do
    let args ← toFlatArgsFast c op.sig op.args
    pure (.let_ ⟨op.code, args⟩ (← lExprToTFlatFast (c.pushVars binders) rs k))
  | .roAddr sym binder k => do
    if binder.ty == i64 then
      pure (.roAddr sym (← lExprToTFlatFast (c.pushVar binder) rs k))
    else throw s!"lExprToTFlat: roAddr binder {binder.id} must have type i64"
  | .fnAddr sym binder k => do
    if binder.ty == i64 then
      pure (.fnAddr sym (← lExprToTFlatFast (c.pushVar binder) rs k))
    else throw s!"lExprToTFlat: fnAddr binder {binder.id} must have type i64"
  | .callInd as bs fp args binders k => do
    let ffp ← toFlatArgFast c i64 fp
    let fargs ← toFlatArgsFast c as args
    pure (.callInd ffp bs fargs (← lExprToTFlatFast (c.pushVars binders) rs k))
  | .load t addr binder k => do
    pure (.load t (← toFlatArgFast c i64 addr) (← lExprToTFlatFast (c.pushVar binder) rs k))
  | .store t val addr k => do
    pure (.store (← toFlatArgFast c t val) (← toFlatArgFast c i64 addr)
      (← lExprToTFlatFast c rs k))
  | .call f as bs args binders k => do
    let fargs ← toFlatArgsFast c as args
    pure (.call f bs fargs (← lExprToTFlatFast (c.pushVars binders) rs k))
  | .jnz cond t e => do
    pure (.jnz (← toFlatArgFast c .bool cond) (← lExprToTFlatFast c rs t)
      (← lExprToTFlatFast c rs e))
  | .jump lid ts args => do
    pure (.jump (← c.lookupLbl lid ts) (← toFlatArgsFast c ts args))
  | .ret rs' args => do
    if _ : rs' = rs then pure (.ret (← toFlatArgsFast c rs args))
    else throw "lExprToTFlat: return signature mismatch"
  | .exit f as args => do pure (.exit f (← toFlatArgsFast c as args))
  | .hlt => pure .hlt
  | .group blocks k => do
    let c' := blocks.foldl (fun acc (lid, ps, _) => acc.pushLbl lid (ps.map (·.ty))) c
    pure (.group (← lBlocksToTBlocksFast c' rs blocks) (← lExprToTFlatFast c' rs k))
  | .callTable tbl as bs idx args binders k => do
    let fidx ← toFlatArgFast c i32 idx
    let fargs ← toFlatArgsFast c as args
    pure (.callTable tbl bs fidx fargs (← lExprToTFlatFast (c.pushVars binders) rs k))
  | .stackalloc size align ptr doneLbl outs body k => do
    if ptr.ty == i64 then
      let ts := outs.map (·.ty)
      let cBody := ({ (c.pushVar ptr) with ldepth := 0, lbls := .empty }).pushLbl doneLbl ts
      pure (.stackalloc size align ts
        (← lExprToTFlatFast cBody rs body)
        (← lExprToTFlatFast (c.pushVars outs) rs k))
    else throw s!"lExprToTFlat: stackalloc pointer binder {ptr.id} must have type i64"

/-- `lExprToTFlatFast` over `.group` blocks. -/
def lBlocksToTBlocksFast (c : LFlatCtxFast) (rs : List Ty) :
    (blks : List (Nat × List LVar × LExpr)) →
    Except String (TBlocks rs (blks.map fun (_, ps, _) => ps.map (·.ty)))
  | [] => pure .nil
  | (_, ps, b) :: rest => do
    pure (.cons (← lExprToTFlatFast (c.pushVars ps) rs b) (← lBlocksToTBlocksFast c rs rest))
end

/-- Push a list of types onto a `(depth, NatMap)` stack in `pushTypes` order. -/
def pushTypesTrie {α : Type} : List α → Nat × NatMap α → Nat × NatMap α
  | [], st => st
  | a :: as, (d, mp) => pushTypesTrie as (d + 1, mp.insert d a)

/-- `O(log V)` operand check matching `LeanQbe.T.checkArg`. -/
def checkArgFast (vdepth : Nat) (vmap : NatMap Ty) (t : Ty) : Arg K t → Bool
  | .var i =>
    if i < vdepth then
      match vmap.find? (vdepth - 1 - i) with
      | some t' => match tyDecEq t' t with | isTrue _ => true | isFalse _ => false
      | none => false
    else false
  | .imm _ => true

/-- `O(k log V)` operand-tuple check matching `LeanQbe.T.checkArgs`. -/
def checkArgsFast (vdepth : Nat) (vmap : NatMap Ty) : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | t :: _, (a, as) => checkArgFast vdepth vmap t a && checkArgsFast vdepth vmap as

mutual
/-- `O(V log V)` `TFlat.wfCheck` matching `LeanQbe.T.TFlat.wfCheck`. -/
def wfCheckFast {rs : List Ty} (vd : Nat) (vm : NatMap Ty) (Δ : List (List Ty)) : TFlat rs → Bool
  | .let_ (ts := ts) op k =>
    let (vd', vm') := pushTypesTrie ts (vd, vm)
    checkArgsFast vd vm op.args && wfCheckFast vd' vm' Δ k
  | .roAddr _ k | .fnAddr _ k =>
    wfCheckFast (vd + 1) (vm.insert vd i64) Δ k
  | .load t a k =>
    checkArgFast vd vm i64 a && wfCheckFast (vd + 1) (vm.insert vd t) Δ k
  | .store (t := t) v a k =>
    checkArgFast vd vm t v && checkArgFast vd vm i64 a && wfCheckFast vd vm Δ k
  | .call _ bs args k _ =>
    let (vd', vm') := pushTypesTrie bs (vd, vm)
    checkArgsFast vd vm args && wfCheckFast vd' vm' Δ k
  | .callTable _ bs idx args k =>
    let (vd', vm') := pushTypesTrie bs (vd, vm)
    checkArgFast vd vm i32 idx && checkArgsFast vd vm args && wfCheckFast vd' vm' Δ k
  | .callInd fn bs args k =>
    let (vd', vm') := pushTypesTrie bs (vd, vm)
    checkArgFast vd vm i64 fn && checkArgsFast vd vm args && wfCheckFast vd' vm' Δ k
  | .stackalloc _ _ ts body k =>
    let (vd', vm') := pushTypesTrie ts (vd, vm)
    wfCheckFast (vd + 1) (vm.insert vd i64) [ts] body && wfCheckFast vd' vm' Δ k
  | .jnz c t e =>
    checkArgFast vd vm .bool c && wfCheckFast vd vm Δ t && wfCheckFast vd vm Δ e
  | .jump (ts := ts) j args =>
    (match listGet? Δ j with
     | some ts' => match listTyDecEq ts' ts with | isTrue _ => true | isFalse _ => false
     | none => false) && checkArgsFast vd vm args
  | .ret vs => checkArgsFast vd vm vs
  | .exit _ args => checkArgsFast vd vm args
  | .hlt => true
  | .group (sig := sig) bodies k =>
    let Δ' := pushTypes sig Δ
    wfCheckBlocksFast vd vm Δ' bodies && wfCheckFast vd vm Δ' k

/-- `wfCheckFast` over `TBlocks`. -/
def wfCheckBlocksFast {rs : List Ty} (vd : Nat) (vm : NatMap Ty) (Δ : List (List Ty)) :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs =>
    let (vd', vm') := pushTypesTrie ts (vd, vm)
    wfCheckFast vd' vm' Δ b && wfCheckBlocksFast vd vm Δ bs
end

/-- `O(V log V)` function finalizer matching `Lower1.finishFn`. -/
def finishFnFast (name : Sym) (ps : List LVar) (ret : Ty) (body : LExpr) :
    Except String Frontend.C0.TFlatFn := do
  let tf ← lExprToTFlatFast (({} : LFlatCtxFast).pushVars ps) [ret] body
  let as := ps.map (·.ty)
  let (vd0, vm0) := pushTypesTrie as (0, .empty)
  if wfCheckFast vd0 vm0 [] tf then pure { name, as, rs := [ret], flat := tf }
  else throw s!"LeanLCNF: TFlat.wfCheck failed on {name}"

/-! ## 4. `O(N log N)` Module & Code Lowering (`FastLEnv`, `FastLCtx`, `lowerModule{,Ho}Fast`) -/

/-- `StrTrie`/`NatMap`-backed module lowering environment mirroring `LEnv`. -/
structure FastLEnv where
  decls : StrTrie LcDecl
  funIds : StrTrie Nat
  globals : StrTrie Nat
  strLits : StrTrie Nat
  bigNatLits : NatMap Nat

/-- `NatMap`-backed per-function lowering context mirroring `LCtx`. -/
structure FastLCtx where
  fn : String
  rt : LArg
  retTy : LcTy
  params : List LcTy
  vars : NatMap (LArg × LcTy) := .empty
  jps : NatMap (Nat × List LcTy) := .empty
  loop? : Option Nat := none

def FastLCtx.var (c : FastLCtx) (x : Nat) : LM (LArg × LcTy) :=
  match c.vars.find? x with
  | some r => pure r
  | none => lfail s!"LeanLCNF ({c.fn}): unbound variable x.{x}"

def FastLCtx.bind (c : FastLCtx) (x : Nat) (a : LArg) (t : LcTy) : FastLCtx :=
  { c with vars := c.vars.insert x (a, t) }

def FastLCtx.bindAll (c : FastLCtx) (ps : List LcParam) (as : List LArg) : FastLCtx :=
  (ps.zip as).foldl (fun cc (p, a) => cc.bind p.id a p.ty) c

def argAtFast (c : FastLCtx) (a : LcArg) (t : LcTy) : LM LArg :=
  match a with
  | .erased => pure (imm t.width (if t.isScalar then 0 else 1))
  | .var x => do
    let (v, vt) ← c.var x
    if vt.width == t.width then pure v
    else lfail s!"LeanLCNF ({c.fn}): x.{x} has width {vt.width}, expected {t.width}"

def argOwnFast (c : FastLCtx) (a : LcArg) : LM LArg :=
  match a with
  | .erased => pure (imm64 1)
  | .var x => do pure (← c.var x).1

def lowerFapFast (env : FastLEnv) (c : FastLCtx) (f : String) (as : List LcArg) (ty : LcTy)
    (k : LArg → LM LExpr) : LM LExpr := do
  match env.decls.find? f with
  | some d =>
    if d.params.isEmpty && !d.retTy.isScalar then
      match env.globals.find? f with
      | some slot => readConst c.rt (mangleLc f) slot k
      | none => lfail s!"LeanLCNF: constant {f} has no global slot"
    else
      if as.length != d.params.length then lfail s!"LeanLCNF ({c.fn}): fap {f} arity"
      let args ← (as.zip d.params).mapM fun (a, p) => do
        pure (← argAtFast c a p.ty, p.ty.toTTy)
      callFn c.rt (mangleLc f) args d.retTy.toTTy fun r => convW d.retTy.width ty.width r k
  | none =>
    let args ← as.mapM (argOwnFast c)
    externPrim c.rt f args k

def lowerPapFast (env : FastLEnv) (c : FastLCtx) (f : String) (as : List LcArg)
    (k : LArg → LM LExpr) : LM LExpr := do
  let some fid := env.funIds.find? f | lfail s!"LeanLCNF: pap target {f} not in closure table"
  let some d := env.decls.find? f | lfail s!"LeanLCNF: pap target {f} has no code"
  let nfix := as.length
  let sz := 24 + 8 * nfix
  let vs ← as.mapM (argOwnFast c)
  allocObj c.rt sz (1 + sz * 2 ^ 32 + closureTag * 2 ^ 56) fun p =>
    storeAt i64 (imm64 fid) p 8 <|
    storeAt i32 (imm 32 (d.params.length + nfix * 65536)) p 16 <|
    storeAt i32 (imm 32 0) p 20 <|
    storeFields p 24 vs (k p)

def lowerValFast (env : FastLEnv) (c : FastLCtx) (ty : LcTy) (v : LcVal)
    (k : LArg → LM LExpr) : LM LExpr := do
  let w := ty.width
  match v with
  | .lit (.nat n) =>
    if n < 2 ^ 63 then k (imm64 (2 * n + 1))
    else match env.bigNatLits.find? n with
      | some slot => readBigNatLit c.rt slot n k
      | none => lfail s!"LeanLCNF ({c.fn}): big Nat literal {n} has no global slot"
  | .lit (.scalar n) => k (imm w n)
  | .lit (.str s) =>
    match env.strLits.find? s with
    | some slot => readStrLit c.rt slot s k
    | none => lfail s!"LeanLCNF ({c.fn}): string literal has no global slot"
  | .erased => k (imm w (if ty.isScalar then 0 else 1))
  | .ap f as =>
    let (fa, _) ← c.var f
    let vs ← as.mapM (argOwnFast c)
    callFn c.rt (applySym as.length) ((fa :: vs).map (·, i64)) i64 k
  | .ctor ci as =>
    if ci.isScalar then k (imm w (if ty.isScalar then ci.cidx else 2 * ci.cidx + 1))
    else
      let vs ← as.mapM fun a => argAtFast c a .tobject
      allocObj c.rt ci.byteSize ci.header fun p => storeFields p 8 vs (k p)
  | .oproj i x | .uproj i x => do loadAt i64 (← c.var x).1 (8 + 8 * i) k
  | .sproj n off x => do loadAt ty.toTTy (← c.var x).1 (8 + 8 * n + off) k
  | .fap f as => lowerFapFast env c f as ty k
  | .pap f as => lowerPapFast env c f as k
  | .reset n x => do
    lowerReset { fn := c.fn, rt := c.rt, retTy := c.retTy, params := c.params }
      n (← c.var x).1 k
  | .reuse x ci upd as => do
    let vs ← as.mapM fun a => argAtFast c a .tobject
    lowerReuse { fn := c.fn, rt := c.rt, retTy := c.retTy, params := c.params }
      (← c.var x).1 ci upd vs k
  | .box t x =>
    let (xa, _) ← c.var x
    match t with
    | .uint64 | .usize | .float => boxU64 c.rt xa k
    | .uint8 | .uint16 | .uint32 => convW t.width 64 xa fun x64 => boxSmall x64 k
    | _ => k xa
  | .unbox x =>
    let (xa, _) ← c.var x
    match ty with
    | .uint64 | .usize | .float => loadAt i64 xa 8 k
    | _ => lshr64 xa (imm64 1) fun u => convW 64 w u k
  | .isShared x => do
    loadAt i32 (← c.var x).1 0 fun rc => cmpOp .ne 32 rc (imm 32 1) fun b => boolToU8 b k

def selfTailJumpFast? (c : FastLCtx) (code : LcCode) : Option (LM LExpr) :=
  match code, c.loop? with
  | .let_ _ _ (.fap _ as) _, some lbl =>
    if isSelfTail c.fn c.params.length code then
      some do
        let args ← (as.zip c.params).mapM fun (a, t) => argAtFast c a t
        pure (.jump lbl (c.params.map LcTy.toTTy) args)
    else none
  | _, _ => none

def lowerCasesFast (c : FastLCtx) (x : Nat) (alts : List (LcPat × LM LExpr)) : LM LExpr :=
  let v1 := match c.vars.find? x with | some p => [(x, p)] | none => []
  lowerCases { fn := c.fn, rt := c.rt, retTy := c.retTy, params := c.params, vars := v1 } x alts

mutual
/-- `O(|code| log V)` code lowering matching `Lower1.lowerCode`. -/
def lowerCodeFast (env : FastLEnv) (c : FastLCtx) : LcCode → LM LExpr
  | .let_ x ty v k =>
    match selfTailJumpFast? c (.let_ x ty v k) with
    | some jump => jump
    | none => lowerValFast env c ty v fun r => lowerCodeFast env (c.bind x r ty) k
  | .jp j ps body k => do
    let lbl ← fresh
    let pvs ← ps.mapM fun p => freshVar p.ty.toTTy
    let c' := { c with jps := c.jps.insert j (lbl, ps.map (·.ty)) }
    let b ← lowerCodeFast env (c'.bindAll ps (pvs.map vArg)) body
    let kk ← lowerCodeFast env c' k
    pure (.group [(lbl, pvs, b)] kk)
  | .jmp j as => do
    let some (lbl, ts) := c.jps.find? j | lfail s!"LeanLCNF ({c.fn}): unbound join point {j}"
    if as.length != ts.length then lfail s!"LeanLCNF ({c.fn}): jmp arity"
    let args ← (as.zip ts).mapM fun (a, t) => argAtFast c a t
    pure (.jump lbl (ts.map LcTy.toTTy) args)
  | .cases x alts => lowerCasesFast c x (lowerAltsFast env c alts)
  | .ret a => do pure (.ret [c.retTy.toTTy] [← argAtFast c a c.retTy])
  | .unreach => pure (.exit "lcnf_panic" [i64, i64] [c.rt, imm64 panicUnreachable])
  | .oset x i y k => do
    let (xa, _) ← c.var x
    storeAt i64 (← argAtFast c y .tobject) xa (8 + 8 * i) (lowerCodeFast env c k)
  | .uset x i y k => do
    storeAt i64 (← c.var y).1 (← c.var x).1 (8 + 8 * i) (lowerCodeFast env c k)
  | .sset x n off y ty k => do
    storeAt ty.toTTy (← argAtFast c (.var y) ty) (← c.var x).1 (8 + 8 * n + off)
      (lowerCodeFast env c k)
  | .setTag x cidx k => do storeAt i8 (imm 8 cidx) (← c.var x).1 7 (lowerCodeFast env c k)
  | .inc x n chk k => do
    let (xa, xt) ← c.var x
    emitInc xa xt n chk (lowerCodeFast env c k)
  | .dec x n chk k => do
    let (xa, xt) ← c.var x
    emitDec c.rt xa xt n chk (lowerCodeFast env c k)
  | .del x k => do call0 "lcnf_free_obj" [i64, i64] [c.rt, (← c.var x).1] (lowerCodeFast env c k)

/-- `lowerCodeFast` over `cases` alternatives. -/
def lowerAltsFast (env : FastLEnv) (c : FastLCtx) :
    List (LcPat × LcCode) → List (LcPat × LM LExpr)
  | [] => []
  | (p, b) :: rest => (p, lowerCodeFast env c b) :: lowerAltsFast env c rest
end

/-- `O(V log V)` declaration lowering matching `Lower1.lowerDecl`. -/
def lowerDeclFast (env : FastLEnv) (d : LcDecl) : Except String Frontend.C0.TFlatFn := do
  let tys := d.params.map (·.ty.toTTy)
  let act := withParams tys fun rt pargs => do
    let c0 : FastLCtx := { fn := d.name, rt, retTy := d.retTy, params := d.params.map (·.ty) }
    if hasSelfTail d.name d.params.length d.body then
      let lbl ← fresh
      let lvs ← tys.mapM freshVar
      let b ← lowerCodeFast env
        ({ c0 with loop? := some lbl }.bindAll d.params (lvs.map vArg)) d.body
      pure (.group [(lbl, lvs, b)] (.jump lbl tys pargs))
    else lowerCodeFast env (c0.bindAll d.params pargs) d.body
  let ((ps, body), _) ← act.run 1
  finishFnFast (mangleLc d.name) ps d.retTy.toTTy body

/-- `O(nfix)` capture loader matching `genCloThunk`'s `caps` action identically. -/
def loadCloCaps (f : LArg) : Nat → Nat → List LArg → (List LArg → LM LExpr) → LM LExpr
  | 0, _, revCs, kk => kk revCs.reverse
  | rem + 1, i, revCs, kk =>
    loadAt i64 f (24 + 8 * i) fun v => loadCloCaps f rem (i + 1) (v :: revCs) kk

def genCloThunkFast (k : Nat) (t : CloTarget) : Except String Frontend.C0.TFlatFn := do
  let (fid, sym, arity) := t
  if k + 1 > regArgs + rtMaxExtraSlots then
    throw s!"LeanLCNF: clo_apply_{k}_{fid} exceeds extra_args"
  let act := withParams (List.replicate (k + 1) i64) fun rt pargs => do
    let f := pargs.headD (imm64 1)
    let as := pargs.drop 1
    let nfix := arity - k
    let incAll (cs : List LArg) (kk : LM LExpr) : LM LExpr :=
      cs.foldr (fun c acc => emitInc c .tobject 1 true acc) kk
    loadCloCaps f nfix 0 [] fun cs =>
    loadAt i32 f 0 fun rc =>
    cmpOp .eq 32 rc (imm 32 1) fun is1 =>
    withJoin [] (fun _ =>
      callFn rt sym ((cs ++ as).map (·, i64)) i64 fun r => pure (.ret [i64] [r])) fun j => do
      let excl ← call0 "lcnf_free_obj" [i64, i64] [rt, f] (pure (j []))
      let shared ← cmpOp .sgt 32 rc (imm 32 1) fun gt => do
        let dec ← incAll cs <| op1 i32 (.sub i32) [rc, imm 32 1] fun rc' =>
          storeAt i32 rc' f 0 (pure (j []))
        pure (.jnz gt dec (j []))
      pure (.jnz is1 excl shared)
  let ((ps, body), _) ← act.run 1
  finishFnFast (cloThunkSym k fid) ps i64 body

def genApplyPanicFast (k : Nat) : Except String Frontend.C0.TFlatFn := do
  if k + 1 > regArgs + rtMaxExtraSlots then
    throw s!"LeanLCNF: apply_panic_{k} exceeds extra_args"
  let act := withParams (List.replicate (k + 1) i64) fun rt _ =>
    pure (.exit "lcnf_panic" [i64, i64] [rt, imm64 panicBadClosure])
  let ((ps, body), _) ← act.run 1
  finishFnFast (applyPanicSym k) ps i64 body

def genApplyHelpersFast (k : Nat) (targets : List CloTarget) :
    Except String (List Frontend.C0.TFlatFn) := do
  let panicFn ← genApplyPanicFast k
  let exactTs := targets.filter fun t => decide (k ≤ t.2.2)
  let thunks ← exactTs.mapM (genCloThunkFast k)
  pure (panicFn :: thunks)

def genApplyFast (k : Nat) (targets : List CloTarget) :
    Except String Frontend.C0.TFlatFn := do
  if k + 1 > regArgs + rtMaxExtraSlots then
    throw s!"LeanLCNF: apply_{k} exceeds extra_args"
  let ((ps, body), _) ← (genApplyAct k targets).run 1
  finishFnFast (applySym k) ps i64 body

/-- Build the `FastLEnv` of module `m` given `paps`, `consts`, `strs`, and `bigNats`. -/
def buildFastLEnv (decls : List LcDecl) (paps : List String) (consts : List LcDecl)
    (strs : List String) (bigNats : List Nat) : FastLEnv :=
  let strBase := consts.length
  let natBase := strBase + strs.length
  { decls := decls.foldl (fun t d => t.insert d.name d) .empty
    funIds := (paps.zip (List.range paps.length)).foldl (fun t (f, i) => t.insert f i) .empty
    globals := (consts.zip (List.range consts.length)).foldl
      (fun t (d, i) => t.insert d.name i) .empty
    strLits := (strs.zip (List.range strs.length)).foldl
      (fun t (x, i) => t.insert x (strBase + i)) .empty
    bigNatLits := (bigNats.zip (List.range bigNats.length)).foldl
      (fun t (x, i) => t.insert x (natBase + i)) .empty }

/-- `O(N log N)` whole-module lowering matching `Lower1.lowerModule`. -/
def lowerModuleFast (m : LcModule) : Except String (List Frontend.C0.TFlatFn) := do
  let targets ← cloTargetsFast m
  let consts := m.decls.filter fun d => d.params.isEmpty && !d.retTy.isScalar
  let rawLits := collectModuleLits m.decls
  let strs := dedupStrFast rawLits.1
  let bigNats := dedupNatFast rawLits.2
  let totalGlobals := consts.length + strs.length + bigNats.length
  if totalGlobals > rtMaxGlobalSlots then throw "LeanLCNF: too many closed constants/literals"
  let paps := papTargetsFast m
  let env := buildFastLEnv m.decls paps consts strs bigNats
  let fns ← m.decls.mapM (lowerDeclFast env)
  let maxK := if targets.isEmpty then maxApFast m else Nat.max 1 (maxApFast m)
  let applies ← (List.range maxK).mapM fun i => genApplyFast (i + 1) targets
  let all := fns ++ applies
  if !symsNodupFast (all.map (·.name)) then throw "LeanLCNF: mangled symbol collision"
  pure all

/-- One `StrTrie`-backed fixed-point pass matching `apReachingStep`. -/
def apReachingStepFast (infos : List (String × List String × Bool)) (marked : StrTrie Unit) :
    StrTrie Unit × Bool :=
  infos.foldl (fun (acc, chg) (nm, faps, hasAp) =>
    if (acc.find? nm).isSome then (acc, chg)
    else if hasAp || faps.any (fun g => (acc.find? g).isSome) then (acc.insert nm (), true)
    else (acc, chg)) (marked, false)

/-- `StrTrie`-backed fixed-point loop matching `apReachingLoop`. -/
def apReachingLoopFast (infos : List (String × List String × Bool)) :
    Nat → StrTrie Unit → StrTrie Unit
  | 0, marked => marked
  | fuel + 1, marked =>
    let (marked', chg) := apReachingStepFast infos marked
    if chg then apReachingLoopFast infos fuel marked' else marked'

/-- `StrTrie`-backed `.ap`-reaching declaration set matching `apReachingDecls`. -/
def apReachingSetFast (decls : List LcDecl) : StrTrie Unit :=
  let infos := declFapInfos decls
  apReachingLoopFast infos decls.length .empty

/-- `StrTrie`-backed function partition matching `partitionHoFns`. -/
def partitionHoFnsFast (marked : StrTrie Unit) :
    List LcDecl → List Frontend.C0.TFlatFn →
    List Frontend.C0.TFlatFn × List Frontend.C0.TFlatFn
  | d :: ds, f :: fs =>
    let (pre, post) := partitionHoFnsFast marked ds fs
    if (marked.find? d.name).isSome then (pre, f :: post) else (f :: pre, post)
  | _, fs => (fs, [])

/-- `O(N log N)` higher-order whole-module lowering matching `Lower1.lowerModuleHo`. -/
def lowerModuleHoFast (m : LcModule) : Except String (List Frontend.C0.TFlatFn) := do
  let targets ← cloTargetsFast m
  let consts := m.decls.filter fun d => d.params.isEmpty && !d.retTy.isScalar
  let rawLits := collectModuleLits m.decls
  let strs := dedupStrFast rawLits.1
  let bigNats := dedupNatFast rawLits.2
  let totalGlobals := consts.length + strs.length + bigNats.length
  if totalGlobals > rtMaxGlobalSlots then throw "LeanLCNF: too many closed constants/literals"
  let paps := papTargetsFast m
  let env := buildFastLEnv m.decls paps consts strs bigNats
  let fns ← m.decls.mapM (lowerDeclFast env)
  let maxK := if targets.isEmpty then maxApFast m else Nat.max 1 (maxApFast m)
  let all ←
    if maxK == 0 then pure fns
    else do
      let helperGroups ← (List.range maxK).mapM fun i => genApplyHelpersFast (i + 1) targets
      let applies ← (List.range maxK).mapM fun i => genApplyFast (i + 1) targets
      let (preFns, postFns) := partitionHoFnsFast (apReachingSetFast m.decls) m.decls fns
      pure (preFns ++ helperGroups.flatten ++ applies ++ postFns)
  if !symsNodupFast (all.map (·.name)) then throw "LeanLCNF: mangled symbol collision"
  pure all

end

/-! ## 5. Formal Functional Equivalence Proofs (`<= std3`) -/

public section

@[simp] theorem StrTrie.find?_empty {α : Type} (s : String) :
    (StrTrie.empty : StrTrie α).find? s = none := rfl

private theorem bytesKey_inj : ∀ {xs ys : List UInt8}, bytesKey xs = bytesKey ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp only [bytesKey] at h; omega
  | x :: xs, y :: ys, h => by
    simp only [bytesKey] at h
    have := x.toNat_lt; have := y.toNat_lt
    rw [UInt8.toNat_inj.mp (show x.toNat = y.toNat by omega),
      bytesKey_inj (show bytesKey xs = bytesKey ys by omega)]

private theorem strKey_inj {s t : String} (h : strKey s = strKey t) : s = t :=
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (bytesKey_inj h)))

theorem StrTrie.find?_insert {α : Type} (t : StrTrie α) (k q : String) (v : α) :
    (t.insert k v).find? q = if q = k then some v else t.find? q := by
  dsimp only [StrTrie.insert, StrTrie.find?]
  rw [Trie.find?_insert]
  by_cases h : q = k
  · simp [h]
  · rw [ite_eq_right (mt strKey_inj h), ite_eq_right h]

@[simp] theorem NatMap.find?_empty {α : Type} (n : Nat) :
    (NatMap.empty : NatMap α).find? n = none := rfl

theorem NatMap.find?_insert {α : Type} (t : NatMap α) (k q : Nat) (v : α) :
    (t.insert k v).find? q = if q = k then some v else t.find? q :=
  Trie.find?_insert t k q v

theorem NatMap.find?_insert_ne {α : Type} (t : NatMap α) {k q : Nat} (v : α) (h : q ≠ k) :
    (t.insert k v).find? q = t.find? q := by
  rw [NatMap.find?_insert, ite_eq_right h]

private theorem dedupStrGo_eq :
    ∀ (xs : List String) (seen : StrTrie Unit) (revAcc : List String),
      (∀ y, (seen.find? y).isSome = revAcc.reverse.contains y) →
      dedupStrGo xs seen revAcc =
        xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) revAcc.reverse
  | [], _, _, _ => rfl
  | x :: xs, seen, revAcc, hinv => by
    have hx := hinv x
    cases hs : (seen.find? x).isSome
    · have hc : revAcc.reverse.contains x = false := hx.symm.trans hs
      have hinv' : ∀ y, ((seen.insert x ()).find? y).isSome =
          (x :: revAcc).reverse.contains y := by
        intro y
        rw [StrTrie.find?_insert, List.reverse_cons]
        by_cases hy : y = x
        · subst hy; simp [List.contains_eq_mem]
        · have hprev := hinv y
          simp only [List.contains_eq_mem, List.mem_append, List.mem_singleton, hy, or_false]
          simpa [hy, List.contains_eq_mem] using hprev
      simp only [dedupStrGo, hs, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, hc]
      rw [dedupStrGo_eq xs _ (x :: revAcc) hinv', List.reverse_cons]
    · have hc : revAcc.reverse.contains x = true := hx.symm.trans hs
      simp only [dedupStrGo, hs, ↓reduceIte, List.foldl_cons, hc]
      exact dedupStrGo_eq xs seen revAcc hinv

theorem dedupStrFast_eq (xs : List String) : dedupStrFast xs = dedupStr xs :=
  dedupStrGo_eq xs .empty [] (fun _ => by simp)

private theorem dedupNatGo_eq :
    ∀ (xs : List Nat) (seen : NatMap Unit) (revAcc : List Nat),
      (∀ y, (seen.find? y).isSome = revAcc.reverse.contains y) →
      dedupNatGo xs seen revAcc =
        xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) revAcc.reverse
  | [], _, _, _ => rfl
  | x :: xs, seen, revAcc, hinv => by
    have hx := hinv x
    cases hs : (seen.find? x).isSome
    · have hc : revAcc.reverse.contains x = false := hx.symm.trans hs
      have hinv' : ∀ y, ((seen.insert x ()).find? y).isSome =
          (x :: revAcc).reverse.contains y := by
        intro y
        rw [NatMap.find?_insert, List.reverse_cons]
        by_cases hy : y = x
        · subst hy; simp [List.contains_eq_mem]
        · have hprev := hinv y
          simp only [List.contains_eq_mem, List.mem_append, List.mem_singleton, hy, or_false]
          simpa [hy, List.contains_eq_mem] using hprev
      simp only [dedupNatGo, hs, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, hc]
      rw [dedupNatGo_eq xs _ (x :: revAcc) hinv', List.reverse_cons]
    · have hc : revAcc.reverse.contains x = true := hx.symm.trans hs
      simp only [dedupNatGo, hs, ↓reduceIte, List.foldl_cons, hc]
      exact dedupNatGo_eq xs seen revAcc hinv

theorem dedupNatFast_eq (xs : List Nat) : dedupNatFast xs = dedupNat xs :=
  dedupNatGo_eq xs .empty [] (fun _ => by simp)

private theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self,
      list_all_congr xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem all_not_contains_eq :
    ∀ (xs : List String) (x : String), xs.all (fun y => !(y == x)) = !xs.contains x
  | [], _ => rfl
  | y :: ys, x => by
    simp only [List.all_cons, List.contains_cons, Bool.not_or, all_not_contains_eq ys x]
    cases h1 : (y == x) <;> cases h2 : (x == y) <;> simp_all [beq_iff_eq]

private theorem all_and_distrib {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), xs.all (fun y => p y && q y) = (xs.all p && xs.all q)
  | [] => rfl
  | x :: xs => by
    simp only [List.all_cons, all_and_distrib p q xs]
    cases p x <;> cases q x <;> cases xs.all p <;> cases xs.all q <;> rfl

private theorem symsNodupGo_eq :
    ∀ (xs : List String) (seen : StrTrie Unit),
      symsNodupGo seen xs = (xs.all (fun y => !(seen.find? y).isSome) && symsNodup xs)
  | [], _ => rfl
  | x :: xs, seen => by
    simp only [symsNodupGo, symsNodup, List.all_cons]
    cases hs : (seen.find? x).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
        symsNodupGo_eq xs (seen.insert x ())]
      have hcongr : xs.all (fun y => !((seen.insert x ()).find? y).isSome) =
          xs.all (fun y => !(y == x) && !(seen.find? y).isSome) := by
        refine list_all_congr xs fun y _ => ?_
        rw [StrTrie.find?_insert]
        by_cases hy : y = x <;> simp [hy]
      rw [hcongr, all_and_distrib, all_not_contains_eq]
      cases !xs.contains x <;> cases xs.all (fun y => !(seen.find? y).isSome) <;>
        cases symsNodup xs <;> rfl
    · simp

theorem symsNodupFast_eq (xs : List String) : symsNodupFast xs = symsNodup xs := by
  have hall : xs.all (fun y => !((StrTrie.empty : StrTrie Unit).find? y).isSome) = true := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [List.all_cons, StrTrie.find?_empty, ih]; rfl
  unfold symsNodupFast
  rw [symsNodupGo_eq xs .empty, hall, Bool.true_and]

mutual
private theorem papsAcc_eq :
    ∀ (c : LcCode) (ps : List String), papsAcc c ps = c.refs.2.1 ++ ps
  | .let_ _ _ v k, ps => by
    dsimp only [papsAcc, LcCode.refs]; rw [papsAcc_eq k ps]
    cases v <;> rfl
  | .jp _ _ b k, ps => by
    dsimp only [papsAcc, LcCode.refs]; rw [papsAcc_eq k ps, papsAcc_eq b _, List.append_assoc]
  | .cases _ alts, ps => altsPapsAcc_eq alts ps
  | .oset _ _ _ k, ps | .uset _ _ _ k, ps | .sset _ _ _ _ _ k, ps | .setTag _ _ k, ps
  | .inc _ _ _ k, ps | .dec _ _ _ k, ps | .del _ k, ps => papsAcc_eq k ps
  | .jmp _ _, _ | .ret _, _ | .unreach, _ => rfl

private theorem altsPapsAcc_eq :
    ∀ (alts : List (LcPat × LcCode)) (ps : List String),
      altsPapsAcc alts ps = (LcCode.altsRefs alts).2.1 ++ ps
  | [], _ => rfl
  | (_, b) :: rest, ps => by
    dsimp only [altsPapsAcc, LcCode.altsRefs]
    rw [altsPapsAcc_eq rest ps, papsAcc_eq b _, List.append_assoc]
end

private theorem collectModulePaps_eq :
    ∀ (ds : List LcDecl), collectModulePaps ds = ds.flatMap fun d => d.body.refs.2.1
  | [] => rfl
  | d :: ds => by
    dsimp only [collectModulePaps]; rw [List.flatMap_cons, papsAcc_eq, collectModulePaps_eq ds]

theorem papTargetsFast_eq (m : LcModule) : papTargetsFast m = m.papTargets := by
  dsimp only [papTargetsFast, LcModule.papTargets]; rw [dedupStrFast_eq, collectModulePaps_eq]

mutual
private theorem maxApCode_eq : ∀ (c : LcCode), maxApCode c = c.refs.2.2
  | .let_ _ _ v k => by
    dsimp only [maxApCode, LcCode.refs]; rw [maxApCode_eq k]
    cases v <;> rfl
  | .jp _ _ b k => by dsimp only [maxApCode, LcCode.refs]; rw [maxApCode_eq b, maxApCode_eq k]
  | .cases _ alts => altsMaxApCode_eq alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => maxApCode_eq k
  | .jmp _ _ | .ret _ | .unreach => rfl

private theorem altsMaxApCode_eq :
    ∀ (alts : List (LcPat × LcCode)), altsMaxApCode alts = (LcCode.altsRefs alts).2.2
  | [] => rfl
  | (_, b) :: rest => by
    dsimp only [altsMaxApCode, LcCode.altsRefs]; rw [maxApCode_eq b, altsMaxApCode_eq]
end

theorem maxApFast_eq (m : LcModule) : maxApFast m = m.maxAp := by
  unfold maxApFast LcModule.maxAp
  have hfun : (fun a (d : LcDecl) => Nat.max a (maxApCode d.body)) =
      (fun a (d : LcDecl) => Nat.max a d.body.refs.2.2) := by
    funext a d; rw [maxApCode_eq]
  rw [hfun]

mutual
private theorem litsAcc_eq :
    ∀ (c : LcCode) (ss : List String) (ns : List Nat),
      litsAcc c (ss, ns) = (c.lits.1 ++ ss, c.lits.2 ++ ns)
  | .let_ _ _ v k, ss, ns => by
    dsimp only [litsAcc, LcCode.lits]; rw [litsAcc_eq k ss ns]
    cases v with
    | lit l =>
      cases l with
      | str s => rfl
      | nat n => by_cases hn : n < 2 ^ 63 <;> simp [hn]
      | scalar _ => rfl
    | _ => rfl
  | .jp _ _ b k, ss, ns => by
    dsimp only [litsAcc, LcCode.lits]
    rw [litsAcc_eq k ss ns, litsAcc_eq b, List.append_assoc, List.append_assoc]
  | .cases _ alts, ss, ns => altsLitsAcc_eq alts ss ns
  | .oset _ _ _ k, ss, ns | .uset _ _ _ k, ss, ns | .sset _ _ _ _ _ k, ss, ns
  | .setTag _ _ k, ss, ns | .inc _ _ _ k, ss, ns | .dec _ _ _ k, ss, ns
  | .del _ k, ss, ns => litsAcc_eq k ss ns
  | .jmp _ _, _, _ | .ret _, _, _ | .unreach, _, _ => rfl

private theorem altsLitsAcc_eq :
    ∀ (alts : List (LcPat × LcCode)) (ss : List String) (ns : List Nat),
      altsLitsAcc alts (ss, ns) = ((LcCode.altsLits alts).1 ++ ss, (LcCode.altsLits alts).2 ++ ns)
  | [], _, _ => rfl
  | (_, b) :: rest, ss, ns => by
    dsimp only [altsLitsAcc, LcCode.altsLits]
    rw [altsLitsAcc_eq rest ss ns, litsAcc_eq b, List.append_assoc, List.append_assoc]
end

private theorem collectModuleLits_eq :
    ∀ (ds : List LcDecl),
      collectModuleLits ds =
        ((ds.map (·.body.lits)).flatMap (·.1), (ds.map (·.body.lits)).flatMap (·.2))
  | [] => rfl
  | d :: ds => by
    dsimp only [collectModuleLits]; rw [collectModuleLits_eq ds, litsAcc_eq]
    simp only [List.map_cons, List.flatMap_cons]

private theorem declsFirstTrie_find? :
    ∀ (ds : List LcDecl) (f : String), (declsFirstTrie ds).find? f = ds.find? (·.name == f)
  | [], _ => by simp [declsFirstTrie]
  | d :: ds, f => by
    unfold declsFirstTrie
    simp only [List.foldr_cons, StrTrie.find?_insert, List.find?]
    by_cases hf : f = d.name
    · subst hf; simp
    · have hne : (d.name == f) = false := beq_false_of_ne (Ne.symm hf)
      simp only [hf, ↓reduceIte, hne]
      exact declsFirstTrie_find? ds f

theorem cloTargetsFast_eq (m : LcModule) : cloTargetsFast m = m.cloTargets := by
  unfold cloTargetsFast LcModule.cloTargets
  rw [papTargetsFast_eq]
  have hfn :
      (fun (p : String × Nat) =>
        match (declsFirstTrie m.decls).find? p.1 with
        | some d =>
          if d.retTy.width == 64 && d.params.all (·.ty.width == 64) then
            (pure (p.2, mangleLc p.1, d.params.length) : Except String CloTarget)
          else throw s!"LeanLCNF: closure target {p.1} is not boxed"
        | none => throw s!"LeanLCNF: closure target {p.1} has no code") =
      (fun (p : String × Nat) =>
        match m.decls.find? (·.name == p.1) with
        | some d =>
          if d.retTy.width == 64 && d.params.all (·.ty.width == 64) then
            pure (p.2, mangleLc p.1, d.params.length)
          else throw s!"LeanLCNF: closure target {p.1} is not boxed"
        | none => throw s!"LeanLCNF: closure target {p.1} has no code") := by
    funext ⟨f, i⟩; dsimp only; rw [declsFirstTrie_find?]
  exact congrArg (List.mapM · _) hfn

/-! ### `lExprToTFlatFast_eq`, `wfCheckFast_eq`, & `finishFnFast_eq` -/

/-- Structural lookup agreement between `LFlatCtxFast` and `LFlatCtx`. -/
def LFlatCtxRel (fc : LFlatCtxFast) (c : LFlatCtx) : Prop :=
  fc.vdepth = c.vdepth ∧
  fc.ldepth = c.ldepth ∧
  (∀ id, fc.vars.find? id = (c.vars.find? (·.1 == id)).map (·.2)) ∧
  (∀ lid, fc.lbls.find? lid = (c.lbls.find? (·.1 == lid)).map (·.2))

private theorem LFlatCtxRel.empty : LFlatCtxRel {} {} :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

private theorem LFlatCtxRel.pushVar {fc : LFlatCtxFast} {c : LFlatCtx}
    (h : LFlatCtxRel fc c) (lv : LVar) :
    LFlatCtxRel (fc.pushVar lv) (c.pushVar lv) := by
  refine ⟨by simp [LFlatCtxFast.pushVar, LFlatCtx.pushVar, h.1],
    by simp [LFlatCtxFast.pushVar, LFlatCtx.pushVar, h.2.1], fun id => ?_, h.2.2.2⟩
  simp only [LFlatCtxFast.pushVar, LFlatCtx.pushVar, NatMap.find?_insert, List.find?, h.1]
  by_cases hid : id = lv.id
  · subst hid; simp
  · have hne : (lv.id == id) = false := beq_false_of_ne (Ne.symm hid)
    simp [hid, hne, h.2.2.1 id]

private theorem LFlatCtxRel.pushVars :
    ∀ (lvs : List LVar) {fc : LFlatCtxFast} {c : LFlatCtx},
      LFlatCtxRel fc c → LFlatCtxRel (fc.pushVars lvs) (c.pushVars lvs)
  | [], _, _, h => h
  | lv :: lvs, _, _, h => LFlatCtxRel.pushVars lvs (h.pushVar lv)

private theorem LFlatCtxRel.pushLbl {fc : LFlatCtxFast} {c : LFlatCtx}
    (h : LFlatCtxRel fc c) (lid : Nat) (ts : List Ty) :
    LFlatCtxRel (fc.pushLbl lid ts) (c.pushLbl lid ts) := by
  refine ⟨h.1, by simp [LFlatCtxFast.pushLbl, LFlatCtx.pushLbl, h.2.1], h.2.2.1, fun q => ?_⟩
  simp only [LFlatCtxFast.pushLbl, LFlatCtx.pushLbl, NatMap.find?_insert, List.find?, h.2.1]
  by_cases hq : q = lid
  · subst hq; simp
  · have hne : (lid == q) = false := beq_false_of_ne (Ne.symm hq)
    simp [hq, hne, h.2.2.2 q]

private theorem LFlatCtxRel.pushLbls :
    ∀ (blks : List (Nat × List LVar × LExpr)) {fc : LFlatCtxFast} {c : LFlatCtx},
      LFlatCtxRel fc c →
      LFlatCtxRel
        (blks.foldl (fun acc (lid, ps, _) => acc.pushLbl lid (ps.map (·.ty))) fc)
        (blks.foldl (fun acc (lid, ps, _) => acc.pushLbl lid (ps.map (·.ty))) c)
  | [], _, _, h => h
  | (lid, ps, _) :: rest, _, _, h => LFlatCtxRel.pushLbls rest (h.pushLbl lid (ps.map (·.ty)))

private theorem toFlatArgFast_eq {fc : LFlatCtxFast} {c : LFlatCtx}
    (h : LFlatCtxRel fc c) (t : Ty) (a : LArg) :
    toFlatArgFast fc t a = toFlatArg c t a := by
  cases a with
  | imm _ _ => rfl
  | var id t' =>
    dsimp only [toFlatArgFast, toFlatArg]
    cases (t' == t)
    · rfl
    · unfold LFlatCtxFast.lookupVar LFlatCtx.lookupVar
      rw [h.1]
      have hv := h.2.2.1 id
      rcases hfind : c.vars.find? (·.1 == id) with _ | ⟨_, lvl, t''⟩
      · rw [hfind] at hv; dsimp only [Option.map] at hv; rw [hv, hfind]
      · rw [hfind] at hv; dsimp only [Option.map] at hv; rw [hv, hfind]

private theorem toFlatArgsFast_eq {fc : LFlatCtxFast} {c : LFlatCtx} (h : LFlatCtxRel fc c) :
    ∀ (ts : List Ty) (as : List LArg), toFlatArgsFast fc ts as = toFlatArgs c ts as
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | t :: ts, a :: as => by
    dsimp only [toFlatArgsFast, toFlatArgs]; rw [toFlatArgFast_eq h t a, toFlatArgsFast_eq h ts as]

mutual
theorem lExprToTFlatFast_eq :
    ∀ {fc : LFlatCtxFast} {c : LFlatCtx}, LFlatCtxRel fc c →
      ∀ (rs : List Ty) (e : LExpr), lExprToTFlatFast fc rs e = lExprToTFlat c rs e
  | fc, c, h, rs, .let_ op binders k => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]
    rw [toFlatArgsFast_eq h, lExprToTFlatFast_eq (h.pushVars binders) rs k]
  | fc, c, h, rs, .roAddr sym binder k => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]; rw [lExprToTFlatFast_eq (h.pushVar binder) rs k]
  | fc, c, h, rs, .fnAddr sym binder k => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]; rw [lExprToTFlatFast_eq (h.pushVar binder) rs k]
  | fc, c, h, rs, .callInd as bs fp args binders k => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]
    rw [toFlatArgFast_eq h, toFlatArgsFast_eq h, lExprToTFlatFast_eq (h.pushVars binders) rs k]
  | fc, c, h, rs, .load t addr binder k => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]
    rw [toFlatArgFast_eq h, lExprToTFlatFast_eq (h.pushVar binder) rs k]
  | fc, c, h, rs, .store t val addr k => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]
    rw [toFlatArgFast_eq h, toFlatArgFast_eq h, lExprToTFlatFast_eq h rs k]
  | fc, c, h, rs, .call f as bs args binders k => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]
    rw [toFlatArgsFast_eq h, lExprToTFlatFast_eq (h.pushVars binders) rs k]
  | fc, c, h, rs, .jnz cond t e => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]
    rw [toFlatArgFast_eq h, lExprToTFlatFast_eq h rs t, lExprToTFlatFast_eq h rs e]
  | fc, c, h, rs, .jump lid ts args => by
    have hlbl : fc.lookupLbl lid ts = c.lookupLbl lid ts := by
      unfold LFlatCtxFast.lookupLbl LFlatCtx.lookupLbl
      rw [h.2.1]
      have hl := h.2.2.2 lid
      rcases hfind : c.lbls.find? (·.1 == lid) with _ | ⟨_, lvl, ts'⟩
      · rw [hfind] at hl; dsimp only [Option.map] at hl; rw [hl, hfind]
      · rw [hfind] at hl; dsimp only [Option.map] at hl; rw [hl, hfind]
    dsimp only [lExprToTFlatFast, lExprToTFlat]; rw [hlbl, toFlatArgsFast_eq h]
  | fc, c, h, rs, .ret rs' args => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]; rw [toFlatArgsFast_eq h]
  | fc, c, h, _, .exit f as args => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]; rw [toFlatArgsFast_eq h]
  | _, _, _, _, .hlt => rfl
  | fc, c, h, rs, .group blocks k => by
    have h' := h.pushLbls blocks
    dsimp only [lExprToTFlatFast, lExprToTFlat]
    rw [lBlocksToTBlocksFast_eq h' rs blocks, lExprToTFlatFast_eq h' rs k]
  | fc, c, h, rs, .callTable tbl as bs idx args binders k => by
    dsimp only [lExprToTFlatFast, lExprToTFlat]
    rw [toFlatArgFast_eq h, toFlatArgsFast_eq h, lExprToTFlatFast_eq (h.pushVars binders) rs k]
  | fc, c, h, rs, .stackalloc size align ptr doneLbl outs body k => by
    have hClear : LFlatCtxRel
        { vdepth := (fc.pushVar ptr).vdepth, ldepth := 0,
          vars := (fc.pushVar ptr).vars, lbls := .empty }
        { vdepth := (c.pushVar ptr).vdepth, ldepth := 0,
          vars := (c.pushVar ptr).vars, lbls := [] } :=
      ⟨(h.pushVar ptr).1, rfl, (h.pushVar ptr).2.2.1, fun _ => rfl⟩
    have hBody := hClear.pushLbl doneLbl (outs.map (·.ty))
    dsimp only [lExprToTFlatFast, lExprToTFlat]
    rw [lExprToTFlatFast_eq hBody rs body, lExprToTFlatFast_eq (h.pushVars outs) rs k]

theorem lBlocksToTBlocksFast_eq :
    ∀ {fc : LFlatCtxFast} {c : LFlatCtx}, LFlatCtxRel fc c →
      ∀ (rs : List Ty) (blks : List (Nat × List LVar × LExpr)),
        lBlocksToTBlocksFast fc rs blks = lBlocksToTBlocks c rs blks
  | _, _, _, _, [] => rfl
  | _, _, h, rs, (_, ps, b) :: rest => by
    dsimp only [lBlocksToTBlocksFast, lBlocksToTBlocks]
    rw [lExprToTFlatFast_eq (h.pushVars ps) rs b, lBlocksToTBlocksFast_eq h rs rest]
end

/-- Structural lookup agreement between `(vd, vm)` and value-type stack `Γ`. -/
def VStackRel (vd : Nat) (vm : NatMap Ty) (Γ : List Ty) : Prop :=
  vd = Γ.length ∧
  ∀ i, (if i < vd then vm.find? (vd - 1 - i) else none) = listGet? Γ i

private theorem listGet?_ge_none :
    ∀ (xs : List Ty) (i : Nat), xs.length ≤ i → listGet? xs i = none
  | [], _, _ => rfl
  | _ :: xs, i + 1, h => listGet?_ge_none xs i (Nat.le_of_succ_le_succ h)

private theorem VStackRel.empty : VStackRel 0 .empty [] :=
  ⟨rfl, fun _ => rfl⟩

private theorem VStackRel.cons {vd : Nat} {vm : NatMap Ty} {Γ : List Ty}
    (h : VStackRel vd vm Γ) (t : Ty) :
    VStackRel (vd + 1) (vm.insert vd t) (t :: Γ) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  cases i with
  | zero => simp [listGet?, NatMap.find?_insert]
  | succ j =>
    simp only [listGet?]
    by_cases hj : j < vd
    · have hj1 : j + 1 < vd + 1 := Nat.succ_lt_succ hj
      have hsub : vd + 1 - 1 - (j + 1) = vd - 1 - j := by omega
      have hne : vd - 1 - j ≠ vd := by omega
      rw [ite_eq_left hj1, hsub, NatMap.find?_insert_ne _ _ hne, ← h.2 j, ite_eq_left hj]
    · have hj1 : ¬ (j + 1 < vd + 1) := by omega
      rw [ite_eq_right hj1, listGet?_ge_none Γ j (by rw [← h.1]; omega)]

private theorem VStackRel.pushTypes :
    ∀ (ts : List Ty) {vd : Nat} {vm : NatMap Ty} {Γ : List Ty},
      VStackRel vd vm Γ →
      let (vd', vm') := pushTypesTrie ts (vd, vm)
      VStackRel vd' vm' (pushTypes ts Γ)
  | [], _, _, _, h => h
  | t :: ts, _, _, _, h => VStackRel.pushTypes ts (h.cons t)

private theorem checkArgFast_eq {vd : Nat} {vm : NatMap Ty} {Γ : List Ty}
    (h : VStackRel vd vm Γ) (t : Ty) (a : Arg K t) :
    checkArgFast vd vm t a = checkArg Γ t a := by
  cases a with
  | imm _ => rfl
  | var i =>
    have hi := h.2 i
    dsimp only [checkArgFast, checkArg]
    by_cases hlt : i < vd
    · rw [ite_eq_left hlt] at hi ⊢
      rw [hi]
      cases listGet? Γ i with
      | none => rfl
      | some t' => cases tyDecEq t' t <;> rfl
    · rw [ite_eq_right hlt] at hi ⊢
      rw [← hi]

private theorem checkArgsFast_eq {vd : Nat} {vm : NatMap Ty} {Γ : List Ty}
    (h : VStackRel vd vm Γ) :
    ∀ {ts : List Ty} (args : Tup (Arg K) ts), checkArgsFast vd vm args = checkArgs Γ args
  | [], () => rfl
  | t :: _, (a, as) => by simp [checkArgsFast, checkArgs, checkArgFast_eq h t a, checkArgsFast_eq h]

mutual
theorem wfCheckFast_eq {rs : List Ty} :
    ∀ {vd : Nat} {vm : NatMap Ty} {Γ : List Ty}, VStackRel vd vm Γ →
      ∀ (Δ : List (List Ty)) (tf : TFlat rs), wfCheckFast vd vm Δ tf = tf.wfCheck Γ Δ
  | vd, vm, Γ, h, Δ, .let_ (ts := ts) op k => by
    have h' := VStackRel.pushTypes ts h
    rcases hp : pushTypesTrie ts (vd, vm) with ⟨vd', vm'⟩
    rw [hp] at h'
    dsimp only [wfCheckFast, TFlat.wfCheck]
    rw [hp]; dsimp only
    rw [checkArgsFast_eq h, wfCheckFast_eq h' Δ k]
  | vd, vm, Γ, h, Δ, .roAddr _ k | vd, vm, Γ, h, Δ, .fnAddr _ k => by
    dsimp only [wfCheckFast, TFlat.wfCheck]; rw [wfCheckFast_eq (h.cons i64) Δ k]
  | vd, vm, Γ, h, Δ, .load t a k => by
    dsimp only [wfCheckFast, TFlat.wfCheck]; rw [checkArgFast_eq h, wfCheckFast_eq (h.cons t) Δ k]
  | vd, vm, Γ, h, Δ, .store v a k => by
    dsimp only [wfCheckFast, TFlat.wfCheck]
    rw [checkArgFast_eq h, checkArgFast_eq h, wfCheckFast_eq h Δ k]
  | vd, vm, Γ, h, Δ, .call _ bs args k _ => by
    have h' := VStackRel.pushTypes bs h
    rcases hp : pushTypesTrie bs (vd, vm) with ⟨vd', vm'⟩
    rw [hp] at h'
    dsimp only [wfCheckFast, TFlat.wfCheck]
    rw [hp]; dsimp only
    rw [checkArgsFast_eq h, wfCheckFast_eq h' Δ k]
  | vd, vm, Γ, h, Δ, .callTable _ bs idx args k => by
    have h' := VStackRel.pushTypes bs h
    rcases hp : pushTypesTrie bs (vd, vm) with ⟨vd', vm'⟩
    rw [hp] at h'
    dsimp only [wfCheckFast, TFlat.wfCheck]
    rw [hp]; dsimp only
    rw [checkArgFast_eq h, checkArgsFast_eq h, wfCheckFast_eq h' Δ k]
  | vd, vm, Γ, h, Δ, .callInd fn bs args k => by
    have h' := VStackRel.pushTypes bs h
    rcases hp : pushTypesTrie bs (vd, vm) with ⟨vd', vm'⟩
    rw [hp] at h'
    dsimp only [wfCheckFast, TFlat.wfCheck]
    rw [hp]; dsimp only
    rw [checkArgFast_eq h, checkArgsFast_eq h, wfCheckFast_eq h' Δ k]
  | vd, vm, Γ, h, Δ, .stackalloc _ _ ts body k => by
    have h' := VStackRel.pushTypes ts h
    rcases hp : pushTypesTrie ts (vd, vm) with ⟨vd', vm'⟩
    rw [hp] at h'
    dsimp only [wfCheckFast, TFlat.wfCheck]
    rw [hp]; dsimp only
    rw [wfCheckFast_eq (h.cons i64) [ts] body, wfCheckFast_eq h' Δ k]
  | vd, vm, Γ, h, Δ, .jnz c t e => by
    dsimp only [wfCheckFast, TFlat.wfCheck]
    rw [checkArgFast_eq h, wfCheckFast_eq h Δ t, wfCheckFast_eq h Δ e]
  | vd, vm, Γ, h, Δ, .jump (ts := ts) j args => by
    dsimp only [wfCheckFast, TFlat.wfCheck]
    rw [checkArgsFast_eq h]
    cases listGet? Δ j with
    | none => rfl
    | some ts' => cases listTyDecEq ts' ts <;> rfl
  | vd, vm, Γ, h, _, .ret vs => checkArgsFast_eq h vs
  | vd, vm, Γ, h, _, .exit _ args => checkArgsFast_eq h args
  | _, _, _, _, _, .hlt => rfl
  | vd, vm, Γ, h, Δ, .group (sig := sig) bodies k => by
    simp only [wfCheckFast, TFlat.wfCheck, wfCheckBlocksFast_eq h (pushTypes sig Δ) bodies,
      wfCheckFast_eq h (pushTypes sig Δ) k]

theorem wfCheckBlocksFast_eq {rs : List Ty} :
    ∀ {vd : Nat} {vm : NatMap Ty} {Γ : List Ty}, VStackRel vd vm Γ →
      ∀ (Δ : List (List Ty)) {sig : List (List Ty)} (bs : TBlocks rs sig),
        wfCheckBlocksFast vd vm Δ bs = bs.wfCheck Γ Δ
  | _, _, _, _, _, _, .nil => rfl
  | vd, vm, Γ, h, Δ, _, .cons (ts := ts) b bs => by
    have h' := VStackRel.pushTypes ts h
    rcases hp : pushTypesTrie ts (vd, vm) with ⟨vd', vm'⟩
    rw [hp] at h'
    simp only [wfCheckBlocksFast, TBlocks.wfCheck, hp, wfCheckFast_eq h' Δ b,
      wfCheckBlocksFast_eq h Δ bs]
end

theorem finishFnFast_eq (name : Sym) (ps : List LVar) (ret : Ty) (body : LExpr) :
    finishFnFast name ps ret body = finishFn name ps ret body := by
  unfold finishFnFast finishFn
  rw [lExprToTFlatFast_eq (LFlatCtxRel.empty.pushVars ps) [ret] body]
  cases lExprToTFlat (({} : LFlatCtx).pushVars ps) [ret] body with
  | error _ => rfl
  | ok tf =>
    have hst := VStackRel.pushTypes (ps.map (·.ty)) VStackRel.empty
    rcases hp : pushTypesTrie (ps.map (·.ty)) (0, .empty) with ⟨vd0, vm0⟩
    rw [hp] at hst
    simp only [Bind.bind, Except.bind, hp, wfCheckFast_eq hst [] tf]

/-! ### `FastLEnv`, `FastLCtx`, `lowerDeclFast_eq`, & `lowerModule{,Ho}Fast_eq` -/

/-- Structural lookup agreement between `FastLEnv` and `LEnv`. -/
structure LEnvRel (fe : FastLEnv) (e : LEnv) : Prop where
  decls_eq : ∀ f, fe.decls.find? f = e.decls.lookup f
  funIds_eq : ∀ f, fe.funIds.find? f = e.funIds.lookup f
  globals_eq : ∀ f, fe.globals.find? f = e.globals.lookup f
  strLits_eq : ∀ s, fe.strLits.find? s = e.strLits.lookup s
  bigNatLits_eq : ∀ n, fe.bigNatLits.find? n = e.bigNatLits.lookup n

/-- Structural lookup agreement between `FastLCtx` and `LCtx`. -/
structure LCtxRel (fc : FastLCtx) (c : LCtx) : Prop where
  fn_eq : fc.fn = c.fn
  rt_eq : fc.rt = c.rt
  retTy_eq : fc.retTy = c.retTy
  params_eq : fc.params = c.params
  loop_eq : fc.loop? = c.loop?
  vars_eq : ∀ x, fc.vars.find? x = c.vars.lookup x
  jps_eq : ∀ j, fc.jps.find? j = c.jps.lookup j

private theorem LCtxRel.bind {fc : FastLCtx} {c : LCtx} (h : LCtxRel fc c)
    (x : Nat) (a : LArg) (t : LcTy) : LCtxRel (fc.bind x a t) (c.bind x a t) := by
  refine ⟨h.fn_eq, h.rt_eq, h.retTy_eq, h.params_eq, h.loop_eq, fun y => ?_, h.jps_eq⟩
  simp only [FastLCtx.bind, LCtx.bind, NatMap.find?_insert, List.lookup]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy, beq_false_of_ne hy, h.vars_eq y]

private theorem LCtxRel.bindAll :
    ∀ (ps : List LcParam) (as : List LArg) {fc : FastLCtx} {c : LCtx},
      LCtxRel fc c → LCtxRel (fc.bindAll ps as) (c.bindAll ps as)
  | [], _, _, _, h => by simpa [FastLCtx.bindAll, LCtx.bindAll] using h
  | _ :: _, [], _, _, h => by simpa [FastLCtx.bindAll, LCtx.bindAll] using h
  | p :: ps, a :: as, _, _, h => by
    simp only [FastLCtx.bindAll, LCtx.bindAll, List.zip_cons_cons, List.foldl_cons]
    exact LCtxRel.bindAll ps as (h.bind p.id a p.ty)

private theorem LCtxRel.pushJp {fc : FastLCtx} {c : LCtx} (h : LCtxRel fc c)
    (j lbl : Nat) (ts : List LcTy) :
    LCtxRel { fc with jps := fc.jps.insert j (lbl, ts) }
      { c with jps := (j, lbl, ts) :: c.jps } := by
  refine ⟨h.fn_eq, h.rt_eq, h.retTy_eq, h.params_eq, h.loop_eq, h.vars_eq, fun q => ?_⟩
  simp only [NatMap.find?_insert, List.lookup]
  by_cases hq : q = j
  · subst hq; simp
  · simp [hq, beq_false_of_ne hq, h.jps_eq q]

private theorem fastLCtx_var_eq {fc : FastLCtx} {c : LCtx} (hc : LCtxRel fc c) (x : Nat) :
    fc.var x = c.var x := by
  unfold FastLCtx.var LCtx.var
  rw [hc.vars_eq x, hc.fn_eq]
  cases c.vars.lookup x <;> rfl

private theorem argAtFast_eq {fc : FastLCtx} {c : LCtx} (hc : LCtxRel fc c)
    (a : LcArg) (t : LcTy) : argAtFast fc a t = argAt c a t := by
  cases a with
  | erased => rfl
  | var x =>
    dsimp only [argAtFast, argAt]
    rw [fastLCtx_var_eq hc x, hc.fn_eq]

private theorem argOwnFast_eq {fc : FastLCtx} {c : LCtx} (hc : LCtxRel fc c) (a : LcArg) :
    argOwnFast fc a = argOwn c a := by
  cases a with
  | erased => rfl
  | var x =>
    dsimp only [argOwnFast, argOwn]
    rw [fastLCtx_var_eq hc x]

private theorem lowerReset_congr_rt {c₁ c₂ : LCtx} (hrt : c₁.rt = c₂.rt)
    (n : Nat) (x : LArg) (k : LArg → LM LExpr) :
    lowerReset c₁ n x k = lowerReset c₂ n x k := by
  have hdec : ∀ m j, lowerReset.decFields c₁ n x j m = lowerReset.decFields c₂ n x j m := by
    intro m j
    induction m with
    | zero => rfl
    | succ i ih =>
      unfold lowerReset.decFields
      rw [hrt, ih]
  unfold lowerReset
  refine congrArg (withJoin1 i64 k) (funext fun j => ?_)
  rw [hdec n j, hrt]

private theorem lowerReuse_congr_rt {c₁ c₂ : LCtx} (hrt : c₁.rt = c₂.rt)
    (x : LArg) (ci : LcCtor) (upd : Bool) (vs : List LArg) (k : LArg → LM LExpr) :
    lowerReuse c₁ x ci upd vs k = lowerReuse c₂ x ci upd vs k := by
  unfold lowerReuse
  rw [hrt]

private theorem lowerValFast_eq {fe : FastLEnv} {e : LEnv} {fc : FastLCtx} {c : LCtx}
    (he : LEnvRel fe e) (hc : LCtxRel fc c) (ty : LcTy) (v : LcVal) (k : LArg → LM LExpr) :
    lowerValFast fe fc ty v k = lowerVal e c ty v k := by
  have hown : argOwnFast fc = argOwn c := funext (argOwnFast_eq hc)
  have hat : (fun a => argAtFast fc a .tobject) = (fun a => argAt c a .tobject) :=
    funext fun a => argAtFast_eq hc a .tobject
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      dsimp only [lowerValFast, lowerVal]
      rw [he.bigNatLits_eq n, hc.rt_eq, hc.fn_eq]
      by_cases hn : n < 2 ^ 63
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        cases e.bigNatLits.lookup n <;> rfl
    | scalar _ => rfl
    | str s =>
      dsimp only [lowerValFast, lowerVal]
      rw [he.strLits_eq s, hc.rt_eq, hc.fn_eq]
      cases e.strLits.lookup s <;> rfl
  | erased => rfl
  | ap f as =>
    dsimp only [lowerValFast, lowerVal]
    rw [fastLCtx_var_eq hc f, hown, hc.rt_eq]
  | ctor ci as =>
    dsimp only [lowerValFast, lowerVal]
    rw [hat, hc.rt_eq]
  | oproj i x =>
    dsimp only [lowerValFast, lowerVal]
    rw [fastLCtx_var_eq hc x]
  | uproj i x =>
    dsimp only [lowerValFast, lowerVal]
    rw [fastLCtx_var_eq hc x]
  | sproj n off x =>
    dsimp only [lowerValFast, lowerVal]
    rw [fastLCtx_var_eq hc x]
  | fap f as =>
    dsimp only [lowerValFast, lowerVal, lowerFapFast, lowerFap]
    rw [he.decls_eq f, he.globals_eq f, hc.rt_eq, hc.fn_eq, hown]
    cases e.decls.lookup f with
    | none => rfl
    | some d =>
      dsimp only
      by_cases hconst : (d.params.isEmpty && !d.retTy.isScalar) = true
      · simp only [hconst, ↓reduceIte]
        cases e.globals.lookup f <;> rfl
      · simp only [hconst, Bool.false_eq_true, ↓reduceIte]
        have hzip : (fun (p : LcArg × LcParam) => do
            pure (← argAtFast fc p.1 p.2.ty, p.2.ty.toTTy)) =
          (fun (p : LcArg × LcParam) => do
            pure (← argAt c p.1 p.2.ty, p.2.ty.toTTy)) := by
          funext ⟨a, p⟩; dsimp only; rw [argAtFast_eq hc a p.ty]
        rw [hzip]
  | pap f as =>
    dsimp only [lowerValFast, lowerVal, lowerPapFast, lowerPap]
    rw [he.funIds_eq f, he.decls_eq f, hown, hc.rt_eq]
    cases e.funIds.lookup f with
    | none => rfl
    | some fid =>
      dsimp only
      cases e.decls.lookup f <;> rfl
  | reset n x =>
    dsimp only [lowerValFast, lowerVal]
    rw [fastLCtx_var_eq hc x]
    refine congrArg (Bind.bind (c.var x)) (funext fun xv => ?_)
    exact lowerReset_congr_rt hc.rt_eq n xv.1 k
  | reuse x ci upd as =>
    dsimp only [lowerValFast, lowerVal]
    rw [hat, fastLCtx_var_eq hc x]
    refine congrArg (Bind.bind (as.mapM fun a => argAt c a .tobject)) (funext fun vs => ?_)
    refine congrArg (Bind.bind (c.var x)) (funext fun xv => ?_)
    exact lowerReuse_congr_rt hc.rt_eq xv.1 ci upd vs k
  | box t x =>
    dsimp only [lowerValFast, lowerVal]
    rw [fastLCtx_var_eq hc x, hc.rt_eq]
    refine congrArg (Bind.bind (c.var x)) (funext fun ⟨_, _⟩ => ?_)
    cases t <;> rfl
  | unbox x =>
    dsimp only [lowerValFast, lowerVal]
    rw [fastLCtx_var_eq hc x]
    refine congrArg (Bind.bind (c.var x)) (funext fun ⟨_, _⟩ => ?_)
    cases ty <;> rfl
  | isShared x =>
    dsimp only [lowerValFast, lowerVal]
    rw [fastLCtx_var_eq hc x]

private theorem selfTailJumpFast?_eq {fc : FastLCtx} {c : LCtx} (hc : LCtxRel fc c)
    (code : LcCode) : selfTailJumpFast? fc code = selfTailJump? c code := by
  unfold selfTailJumpFast? selfTailJump?
  rw [hc.loop_eq, hc.fn_eq, hc.params_eq]
  cases code with
  | let_ _ _ v _ =>
    cases v with
    | fap _ as =>
      cases c.loop? with
      | none => rfl
      | some lbl =>
        have hzip : (fun (p : LcArg × LcTy) => argAtFast fc p.1 p.2) =
            (fun (p : LcArg × LcTy) => argAt c p.1 p.2) :=
          funext fun ⟨a, t⟩ => argAtFast_eq hc a t
        simp [hzip]
    | _ => rfl
  | _ => rfl

mutual
theorem lowerCodeFast_eq {fe : FastLEnv} {e : LEnv} (he : LEnvRel fe e) :
    ∀ {fc : FastLCtx} {c : LCtx}, LCtxRel fc c →
      ∀ (code : LcCode), lowerCodeFast fe fc code = lowerCode e c code
  | fc, c, hc, .let_ x ty v k => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [selfTailJumpFast?_eq hc]
    cases selfTailJump? c (.let_ x ty v k) with
    | some _ => rfl
    | none =>
      dsimp only
      rw [lowerValFast_eq he hc ty v]
      exact congrArg (lowerVal e c ty v) (funext fun r =>
        lowerCodeFast_eq he (hc.bind x r ty) k)
  | fc, c, hc, .jp j ps body k => by
    dsimp only [lowerCodeFast, lowerCode]
    refine congrArg (Bind.bind fresh) (funext fun lbl => ?_)
    refine congrArg (Bind.bind (ps.mapM fun p => freshVar p.ty.toTTy)) (funext fun pvs => ?_)
    have hc' := hc.pushJp j lbl (ps.map (·.ty))
    rw [lowerCodeFast_eq he (hc'.bindAll ps (pvs.map vArg)) body, lowerCodeFast_eq he hc' k]
  | fc, c, hc, .jmp j as => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [hc.jps_eq j, hc.fn_eq]
    rcases c.jps.lookup j with _ | ⟨lbl, ts⟩
    · rfl
    · have hzip : (fun (p : LcArg × LcTy) => argAtFast fc p.1 p.2) =
          (fun (p : LcArg × LcTy) => argAt c p.1 p.2) :=
        funext fun ⟨a, t⟩ => argAtFast_eq hc a t
      rw [hzip]
  | fc, c, hc, .cases x alts => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [lowerAltsFast_eq he hc alts]
    dsimp only [lowerCasesFast, lowerCases]
    have hvar :
        ({ fn := fc.fn, rt := fc.rt, retTy := fc.retTy, params := fc.params,
           vars := match fc.vars.find? x with | some p => [(x, p)] | none => [] } : LCtx).var x =
        c.var x := by
      unfold LCtx.var
      rw [hc.fn_eq, hc.vars_eq x]
      cases c.vars.lookup x <;> simp [List.lookup]
    rw [hvar]
  | fc, c, hc, .ret a => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [hc.retTy_eq, argAtFast_eq hc a c.retTy]
  | _, _, hc, .unreach => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [hc.rt_eq]
  | fc, c, hc, .oset x i y k => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [fastLCtx_var_eq hc x, argAtFast_eq hc y .tobject, lowerCodeFast_eq he hc k]
  | fc, c, hc, .uset x i y k => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [fastLCtx_var_eq hc x, fastLCtx_var_eq hc y, lowerCodeFast_eq he hc k]
  | fc, c, hc, .sset x n off y ty k => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [fastLCtx_var_eq hc x, argAtFast_eq hc (.var y) ty, lowerCodeFast_eq he hc k]
  | fc, c, hc, .setTag x cidx k => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [fastLCtx_var_eq hc x, lowerCodeFast_eq he hc k]
  | fc, c, hc, .inc x n chk k => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [fastLCtx_var_eq hc x, lowerCodeFast_eq he hc k]
  | fc, c, hc, .dec x n chk k => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [fastLCtx_var_eq hc x, hc.rt_eq, lowerCodeFast_eq he hc k]
  | fc, c, hc, .del x k => by
    dsimp only [lowerCodeFast, lowerCode]
    rw [fastLCtx_var_eq hc x, hc.rt_eq, lowerCodeFast_eq he hc k]

theorem lowerAltsFast_eq {fe : FastLEnv} {e : LEnv} (he : LEnvRel fe e) :
    ∀ {fc : FastLCtx} {c : LCtx}, LCtxRel fc c →
      ∀ (alts : List (LcPat × LcCode)), lowerAltsFast fe fc alts = lowerAlts e c alts
  | _, _, _, [] => rfl
  | _, _, hc, (p, b) :: rest => by
    simp only [lowerAltsFast, lowerAlts, lowerCodeFast_eq he hc b, lowerAltsFast_eq he hc rest]
end

theorem lowerDeclFast_eq {fe : FastLEnv} {e : LEnv} (he : LEnvRel fe e) (d : LcDecl) :
    lowerDeclFast fe d = lowerDecl e d := by
  let ptys : List LcTy := d.params.map LcParam.ty
  let tys : List Ty := d.params.map fun p => p.ty.toTTy
  unfold lowerDeclFast lowerDecl
  have hfn :
      (fun (rt : LArg) (pargs : List LArg) => do
        let c0 : FastLCtx := { fn := d.name, rt, retTy := d.retTy, params := ptys }
        if hasSelfTail d.name d.params.length d.body then
          let lbl ← fresh
          let lvs ← tys.mapM freshVar
          let b ← lowerCodeFast fe
            ({ c0 with loop? := some lbl }.bindAll d.params (lvs.map vArg)) d.body
          pure (LExpr.group [(lbl, lvs, b)] (.jump lbl tys pargs))
        else lowerCodeFast fe (c0.bindAll d.params pargs) d.body) =
      (fun (rt : LArg) (pargs : List LArg) => do
        let c0 : LCtx := { fn := d.name, rt, retTy := d.retTy, params := ptys }
        if hasSelfTail d.name d.params.length d.body then
          let lbl ← fresh
          let lvs ← tys.mapM freshVar
          let b ← lowerCode e
            ({ c0 with loop? := some lbl }.bindAll d.params (lvs.map vArg)) d.body
          pure (LExpr.group [(lbl, lvs, b)] (.jump lbl tys pargs))
        else lowerCode e (c0.bindAll d.params pargs) d.body) := by
    funext rt pargs
    dsimp only
    by_cases hst : hasSelfTail d.name d.params.length d.body = true
    · simp only [hst, ↓reduceIte]
      refine congrArg (Bind.bind fresh) (funext fun lbl => ?_)
      refine congrArg (Bind.bind (tys.mapM freshVar)) (funext fun lvs => ?_)
      have hcl : LCtxRel
          { fn := d.name, rt, retTy := d.retTy, params := ptys, loop? := some lbl }
          { fn := d.name, rt, retTy := d.retTy, params := ptys, loop? := some lbl } :=
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
      rw [lowerCodeFast_eq he (hcl.bindAll d.params (lvs.map vArg)) d.body]
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      have hc0 : LCtxRel
          { fn := d.name, rt, retTy := d.retTy, params := ptys }
          { fn := d.name, rt, retTy := d.retTy, params := ptys } :=
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
      exact lowerCodeFast_eq he (hc0.bindAll d.params pargs) d.body
  change (do
      let ((ps, body), _) ← (withParams tys _).run 1
      finishFnFast (mangleLc d.name) ps d.retTy.toTTy body) =
    (do
      let ((ps, body), _) ← (withParams tys _).run 1
      finishFn (mangleLc d.name) ps d.retTy.toTTy body)
  rw [hfn]
  cases hrun : (withParams tys _).run 1 with
  | error _ => rfl
  | ok val =>
    rcases val with ⟨⟨ps, body⟩, _⟩
    simp [Bind.bind, Except.bind, finishFnFast_eq]

private theorem loadCloCaps_snoc (f : LArg) :
    ∀ (rem i : Nat) (revCs : List LArg) (kk : List LArg → LM LExpr),
      loadCloCaps f rem i revCs
        (fun cs => loadAt i64 f (24 + 8 * (i + rem)) fun v => kk (cs ++ [v])) =
      loadCloCaps f (rem + 1) i revCs kk
  | 0, i, revCs, kk => by
    dsimp only [loadCloCaps]
    have hi0 : i + 0 = i := Nat.add_zero i
    rw [hi0]
    refine congrArg (loadAt i64 f (24 + 8 * i)) (funext fun v => ?_)
    rw [List.reverse_cons]
  | rem + 1, i, revCs, kk => by
    dsimp only [loadCloCaps]
    refine congrArg (loadAt i64 f (24 + 8 * i)) (funext fun w => ?_)
    have hadd : i + (rem + 1) = (i + 1) + rem := by omega
    rw [hadd, loadCloCaps_snoc f rem (i + 1) (w :: revCs) kk]
    rfl

private theorem loadCloCaps_eq_caps (f : LArg) :
    ∀ (n : Nat) (kk : List LArg → LM LExpr),
      loadCloCaps f n 0 [] kk = genCloThunk.caps f n kk
  | 0, _ => rfl
  | n + 1, kk => by
    unfold genCloThunk.caps
    rw [← loadCloCaps_eq_caps f n]
    have h := loadCloCaps_snoc f n 0 [] kk
    simpa only [Nat.zero_add] using h.symm

theorem genCloThunkFast_eq (k : Nat) (t : CloTarget) :
    genCloThunkFast k t = genCloThunk k t := by
  rcases t with ⟨fid, sym, arity⟩
  unfold genCloThunkFast genCloThunk
  by_cases hgt : k + 1 > regArgs + rtMaxExtraSlots
  · simp [hgt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp only [hgt, ↓reduceIte]
    have hact :
        (withParams (List.replicate (k + 1) i64) fun rt pargs => do
          let f := pargs.headD (imm64 1)
          let as := pargs.drop 1
          let nfix := arity - k
          let incAll (cs : List LArg) (kk : LM LExpr) : LM LExpr :=
            cs.foldr (fun c acc => emitInc c .tobject 1 true acc) kk
          loadCloCaps f nfix 0 [] fun cs =>
          loadAt i32 f 0 fun rc =>
          cmpOp .eq 32 rc (imm 32 1) fun is1 =>
          withJoin [] (fun _ =>
            callFn rt sym ((cs ++ as).map (·, i64)) i64 fun r =>
              pure (.ret [i64] [r])) fun j => do
            let excl ← call0 "lcnf_free_obj" [i64, i64] [rt, f] (pure (j []))
            let shared ← cmpOp .sgt 32 rc (imm 32 1) fun gt => do
              let dec ← incAll cs <| op1 i32 (.sub i32) [rc, imm 32 1] fun rc' =>
                storeAt i32 rc' f 0 (pure (j []))
              pure (.jnz gt dec (j []))
            pure (.jnz is1 excl shared)) =
        (withParams (List.replicate (k + 1) i64) fun rt pargs => do
          let f := pargs.headD (imm64 1)
          let as := pargs.drop 1
          let nfix := arity - k
          let incAll (cs : List LArg) (kk : LM LExpr) : LM LExpr :=
            cs.foldr (fun c acc => emitInc c .tobject 1 true acc) kk
          genCloThunk.caps f nfix fun cs =>
          loadAt i32 f 0 fun rc =>
          cmpOp .eq 32 rc (imm 32 1) fun is1 =>
          withJoin [] (fun _ =>
            callFn rt sym ((cs ++ as).map (·, i64)) i64 fun r =>
              pure (.ret [i64] [r])) fun j => do
            let excl ← call0 "lcnf_free_obj" [i64, i64] [rt, f] (pure (j []))
            let shared ← cmpOp .sgt 32 rc (imm 32 1) fun gt => do
              let dec ← incAll cs <| op1 i32 (.sub i32) [rc, imm 32 1] fun rc' =>
                storeAt i32 rc' f 0 (pure (j []))
              pure (.jnz gt dec (j []))
            pure (.jnz is1 excl shared)) :=
      congrArg (withParams (List.replicate (k + 1) i64)) (funext fun rt => funext fun pargs =>
        loadCloCaps_eq_caps (pargs.headD (imm64 1)) (arity - k) _)
    dsimp only [Pure.pure, Except.pure, Bind.bind, Except.bind] at hact ⊢
    rw [hact]
    cases hrun : (withParams (List.replicate (k + 1) i64) _).run 1 with
    | error _ => rfl
    | ok val =>
      rcases val with ⟨⟨ps, body⟩, _⟩
      simp [finishFnFast_eq]

theorem genApplyPanicFast_eq (k : Nat) : genApplyPanicFast k = genApplyPanic k := by
  unfold genApplyPanicFast genApplyPanic
  by_cases hgt : k + 1 > regArgs + rtMaxExtraSlots
  · simp [hgt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp only [hgt, ↓reduceIte]
    cases hrun : (withParams (List.replicate (k + 1) i64) _).run 1 with
    | error _ => rfl
    | ok val =>
      rcases val with ⟨⟨ps, body⟩, _⟩
      simp [Bind.bind, Except.bind, finishFnFast_eq]

theorem genApplyHelpersFast_eq (k : Nat) (targets : List CloTarget) :
    genApplyHelpersFast k targets = genApplyHelpers k targets := by
  unfold genApplyHelpersFast genApplyHelpers
  have hth : genCloThunkFast k = genCloThunk k := funext (genCloThunkFast_eq k)
  rw [genApplyPanicFast_eq, hth]

theorem genApplyFast_eq (k : Nat) (targets : List CloTarget) :
    genApplyFast k targets = genApply k targets := by
  unfold genApplyFast genApply
  by_cases hgt : k + 1 > regArgs + rtMaxExtraSlots
  · simp [hgt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp only [hgt, ↓reduceIte]
    cases hrun : (genApplyAct k targets).run 1 with
    | error _ => rfl
    | ok val =>
      rcases val with ⟨⟨ps, body⟩, _⟩
      simp [Bind.bind, Except.bind, finishFnFast_eq]

private theorem strTrie_foldl_lookup {α β : Type} (key : α → String) (val : α → β) :
    ∀ (xs : List α) (t : StrTrie β) (al : List (String × β)),
      (∀ q, t.find? q = al.lookup q) →
      ∀ q, (xs.foldl (fun acc x => acc.insert (key x) (val x)) t).find? q =
        (xs.foldl (fun acc x => (key x, val x) :: acc) al).lookup q
  | [], _, _, h, q => h q
  | x :: xs, t, al, h, q =>
    strTrie_foldl_lookup key val xs (t.insert (key x) (val x)) ((key x, val x) :: al)
      (fun r => by
        rw [StrTrie.find?_insert, List.lookup]
        by_cases hr : r = key x
        · subst hr; simp
        · simp [hr, beq_false_of_ne hr, h r]) q

private theorem trie_foldl_lookup {α β : Type} (key : α → Nat) (val : α → β) :
    ∀ (xs : List α) (t : NatMap β) (al : List (Nat × β)),
      (∀ q, t.find? q = al.lookup q) →
      ∀ q, (xs.foldl (fun acc x => acc.insert (key x) (val x)) t).find? q =
        (xs.foldl (fun acc x => (key x, val x) :: acc) al).lookup q
  | [], _, _, h, q => h q
  | x :: xs, t, al, h, q =>
    trie_foldl_lookup key val xs (t.insert (key x) (val x)) ((key x, val x) :: al)
      (fun r => by
        rw [NatMap.find?_insert, List.lookup]
        by_cases hr : r = key x
        · subst hr; simp
        · simp [hr, beq_false_of_ne hr, h r]) q

private theorem buildFastLEnv_rel (decls : List LcDecl) (paps : List String)
    (consts : List LcDecl) (strs : List String) (bigNats : List Nat) :
    let strBase := consts.length
    let natBase := strBase + strs.length
    LEnvRel (buildFastLEnv decls paps consts strs bigNats)
      { decls := decls.foldl (fun s d => (d.name, d) :: s) []
        funIds := paps.zip (List.range paps.length) |>.foldl (fun s (f, i) => (f, i) :: s) []
        globals := consts.zip (List.range consts.length) |>.foldl
          (fun s (d, i) => (d.name, i) :: s) []
        strLits := strs.zip (List.range strs.length) |>.foldl
          (fun s (x, i) => (x, strBase + i) :: s) []
        bigNatLits := bigNats.zip (List.range bigNats.length) |>.foldl
          (fun s (x, i) => (x, natBase + i) :: s) [] } := by
  unfold buildFastLEnv
  refine
    { decls_eq := strTrie_foldl_lookup (·.name) id decls .empty [] (fun _ => by simp)
      funIds_eq := ?_
      globals_eq := ?_
      strLits_eq := ?_
      bigNatLits_eq := ?_ }
  · have h1 : (fun (t : StrTrie Nat) (p : String × Nat) => match p with | (f, i) => t.insert f i) =
        (fun t p => t.insert p.1 p.2) := by funext t ⟨_, _⟩; rfl
    have h2 : (fun (s : List (String × Nat)) (p : String × Nat) =>
        match p with | (f, i) => (f, i) :: s) =
        (fun s p => (p.1, p.2) :: s) := by funext s ⟨_, _⟩; rfl
    dsimp only; rw [h1, h2]
    exact strTrie_foldl_lookup (α := String × Nat) (fun p => p.1) (fun p => p.2) _ .empty []
      (fun _ => by simp)
  · have h1 : (fun (t : StrTrie Nat) (p : LcDecl × Nat) =>
        match p with | (d, i) => t.insert d.name i) =
        (fun t p => t.insert p.1.name p.2) := by funext t ⟨_, _⟩; rfl
    have h2 : (fun (s : List (String × Nat)) (p : LcDecl × Nat) =>
        match p with | (d, i) => (d.name, i) :: s) =
        (fun s p => (p.1.name, p.2) :: s) := by funext s ⟨_, _⟩; rfl
    dsimp only; rw [h1, h2]
    exact strTrie_foldl_lookup (α := LcDecl × Nat) (fun p => p.1.name) (fun p => p.2) _ .empty []
      (fun _ => by simp)
  · have h1 : (fun (t : StrTrie Nat) (p : String × Nat) =>
        match p with | (x, i) => t.insert x (consts.length + i)) =
        (fun t p => t.insert p.1 (consts.length + p.2)) := by funext t ⟨_, _⟩; rfl
    have h2 : (fun (s : List (String × Nat)) (p : String × Nat) =>
        match p with | (x, i) => (x, consts.length + i) :: s) =
        (fun s p => (p.1, consts.length + p.2) :: s) := by funext s ⟨_, _⟩; rfl
    dsimp only; rw [h1, h2]
    exact strTrie_foldl_lookup (α := String × Nat) (fun p => p.1)
      (fun p => consts.length + p.2) _ .empty [] (fun _ => by simp)
  · have h1 : (fun (t : NatMap Nat) (p : Nat × Nat) =>
        match p with | (x, i) => t.insert x (consts.length + strs.length + i)) =
        (fun t p => t.insert p.1 (consts.length + strs.length + p.2)) := by funext t ⟨_, _⟩; rfl
    have h2 : (fun (s : List (Nat × Nat)) (p : Nat × Nat) =>
        match p with | (x, i) => (x, consts.length + strs.length + i) :: s) =
        (fun s p => (p.1, consts.length + strs.length + p.2) :: s) := by funext s ⟨_, _⟩; rfl
    dsimp only; rw [h1, h2]
    exact trie_foldl_lookup (α := Nat × Nat) (fun p => p.1)
      (fun p => consts.length + strs.length + p.2) _ .empty [] (fun _ => rfl)

/-- Functional equivalence: `O(N log N)` `lowerModuleFast` produces the exact same `Except` result
as list-based `lowerModule` on every `LcModule`. -/
theorem lowerModuleFast_eq (m : LcModule) : lowerModuleFast m = lowerModule m := by
  dsimp only [lowerModuleFast, lowerModule]
  rw [cloTargetsFast_eq, collectModuleLits_eq]
  dsimp only
  rw [dedupStrFast_eq, dedupNatFast_eq, papTargetsFast_eq, maxApFast_eq]
  cases m.cloTargets with
  | error _ => rfl
  | ok targets =>
    simp only [Bind.bind, Except.bind]
    split
    · rfl
    · let consts := m.decls.filter fun d => d.params.isEmpty && !d.retTy.isScalar
      let strs := dedupStr ((m.decls.map (·.body.lits)).flatMap (·.1))
      let bigNats := dedupNat ((m.decls.map (·.body.lits)).flatMap (·.2))
      let strBase := consts.length
      let natBase := strBase + strs.length
      let env : LEnv :=
        { decls := m.decls.foldl (fun s d => (d.name, d) :: s) []
          funIds := m.papTargets.zip (List.range m.papTargets.length) |>.foldl
            (fun s (f, i) => (f, i) :: s) []
          globals := consts.zip (List.range consts.length) |>.foldl
            (fun s (d, i) => (d.name, i) :: s) []
          strLits := strs.zip (List.range strs.length) |>.foldl
            (fun s (x, i) => (x, strBase + i) :: s) []
          bigNatLits := bigNats.zip (List.range bigNats.length) |>.foldl
            (fun s (x, i) => (x, natBase + i) :: s) [] }
      have hrel : LEnvRel (buildFastLEnv m.decls m.papTargets consts strs bigNats) env :=
        buildFastLEnv_rel m.decls m.papTargets consts strs bigNats
      have hdecl : lowerDeclFast (buildFastLEnv m.decls m.papTargets consts strs bigNats) =
          lowerDecl env := funext (lowerDeclFast_eq hrel)
      have happ : (fun i => genApplyFast (i + 1) targets) =
          (fun i => genApply (i + 1) targets) :=
        funext fun i => genApplyFast_eq (i + 1) targets
      change (do
          let fns ← m.decls.mapM
            (lowerDeclFast (buildFastLEnv m.decls m.papTargets consts strs bigNats))
          let maxK := if targets.isEmpty then m.maxAp else Nat.max 1 m.maxAp
          let applies ← (List.range maxK).mapM fun i => genApplyFast (i + 1) targets
          let all := fns ++ applies
          if !symsNodupFast (all.map Frontend.C0.TFlatFn.name) then
            throw "LeanLCNF: mangled symbol collision"
          pure all) =
        (do
          let fns ← m.decls.mapM (lowerDecl env)
          let maxK := if targets.isEmpty then m.maxAp else Nat.max 1 m.maxAp
          let applies ← (List.range maxK).mapM fun i => genApply (i + 1) targets
          let all := fns ++ applies
          if !symsNodup (all.map Frontend.C0.TFlatFn.name) then
            throw "LeanLCNF: mangled symbol collision"
          pure all)
      rw [hdecl, happ]
      cases m.decls.mapM (lowerDecl env) with
      | error _ => rfl
      | ok fns =>
        dsimp only [Bind.bind, Except.bind]
        cases (List.range (if targets.isEmpty then m.maxAp else Nat.max 1 m.maxAp)).mapM
            (fun i => genApply (i + 1) targets) with
        | error _ => rfl
        | ok applies => simp [symsNodupFast_eq]

private def SetListRel (s : StrTrie Unit) (l : List String) : Prop :=
  ∀ q, (s.find? q).isSome = l.contains q

private theorem setListRel_insert {s : StrTrie Unit} {l : List String} (nm : String)
    (hrel : SetListRel s l) : SetListRel (s.insert nm ()) (nm :: l) := by
  intro q
  rw [StrTrie.find?_insert, List.contains_cons]
  by_cases h : q = nm
  · subst h; simp
  · have hbq : (q == nm) = false := beq_false_of_ne h
    simp [h, hbq, hrel q]

private theorem apReachingStepFast_rel :
    ∀ (infos : List (String × List String × Bool)) (s : StrTrie Unit) (l : List String)
      (chg : Bool),
      SetListRel s l →
      let (s', chgF) := infos.foldl (fun (acc, c) (nm, faps, hasAp) =>
        if (acc.find? nm).isSome then (acc, c)
        else if hasAp || faps.any (fun g => (acc.find? g).isSome) then (acc.insert nm (), true)
        else (acc, c)) (s, chg)
      let (l', chgL) := infos.foldl (fun (acc, c) (nm, faps, hasAp) =>
        if acc.contains nm then (acc, c)
        else if hasAp || faps.any (fun g => acc.contains g) then (nm :: acc, true)
        else (acc, c)) (l, chg)
      SetListRel s' l' ∧ chgF = chgL
  | [], _, _, _, hrel => ⟨hrel, rfl⟩
  | (nm, faps, hasAp) :: rest, s, l, chg, hrel => by
    dsimp only [List.foldl_cons]
    rw [hrel nm]
    by_cases hc : l.contains nm
    · simp only [hc, ↓reduceIte]
      exact apReachingStepFast_rel rest s l chg hrel
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hany : faps.any (fun g => (s.find? g).isSome) = faps.any (fun g => l.contains g) :=
        congrArg faps.any (funext hrel)
      rw [hany]
      cases hcond : hasAp || faps.any (fun g => l.contains g)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact apReachingStepFast_rel rest s l chg hrel
      · simp only [↓reduceIte]
        exact apReachingStepFast_rel rest (s.insert nm ()) (nm :: l) true
          (setListRel_insert nm hrel)

private theorem apReachingLoopFast_rel (infos : List (String × List String × Bool)) :
    ∀ (fuel : Nat) (s : StrTrie Unit) (l : List String),
      SetListRel s l →
      SetListRel (apReachingLoopFast infos fuel s) (apReachingLoop infos fuel l)
  | 0, _, _, hrel => hrel
  | fuel + 1, s, l, hrel => by
    have hstep := apReachingStepFast_rel infos s l false hrel
    change (let pF := apReachingStepFast infos s
      let pL := apReachingStep infos l
      SetListRel pF.1 pL.1 ∧ pF.2 = pL.2) at hstep
    rcases hF : apReachingStepFast infos s with ⟨s', chgF⟩
    rcases hL : apReachingStep infos l with ⟨l', chgL⟩
    rw [hF, hL] at hstep
    dsimp only [apReachingLoopFast, apReachingLoop]
    rw [hF, hL]
    dsimp only
    rcases hstep with ⟨hrel', rfl⟩
    cases chgF
    · exact hrel'
    · exact apReachingLoopFast_rel infos fuel s' l' hrel'

private theorem partitionHoFnsFast_rel {s : StrTrie Unit} {l : List String}
    (hrel : SetListRel s l) :
    ∀ (ds : List LcDecl) (fs : List Frontend.C0.TFlatFn),
      partitionHoFnsFast s ds fs = partitionHoFns l ds fs
  | [], fs => rfl
  | _ :: _, [] => rfl
  | d :: ds, f :: fs => by
    dsimp only [partitionHoFnsFast, partitionHoFns]
    rw [partitionHoFnsFast_rel hrel ds fs, hrel d.name]

theorem partitionHoFnsFast_apReachingSetFast_eq (decls : List LcDecl)
    (fns : List Frontend.C0.TFlatFn) :
    partitionHoFnsFast (apReachingSetFast decls) decls fns =
      partitionHoFns (apReachingDecls decls) decls fns :=
  partitionHoFnsFast_rel
    (apReachingLoopFast_rel (declFapInfos decls) decls.length .empty [] (fun _ => rfl))
    decls fns

/-- Functional equivalence: `O(N log N)` `lowerModuleHoFast` produces the exact same `Except` result
as list-based `lowerModuleHo` on every `LcModule`. -/
theorem lowerModuleHoFast_eq (m : LcModule) : lowerModuleHoFast m = lowerModuleHo m := by
  dsimp only [lowerModuleHoFast, lowerModuleHo]
  rw [cloTargetsFast_eq, collectModuleLits_eq]
  dsimp only
  rw [dedupStrFast_eq, dedupNatFast_eq, papTargetsFast_eq, maxApFast_eq]
  cases m.cloTargets with
  | error _ => rfl
  | ok targets =>
    simp only [Bind.bind, Except.bind]
    split
    · rfl
    · let consts := m.decls.filter fun d => d.params.isEmpty && !d.retTy.isScalar
      let strs := dedupStr ((m.decls.map (·.body.lits)).flatMap (·.1))
      let bigNats := dedupNat ((m.decls.map (·.body.lits)).flatMap (·.2))
      let strBase := consts.length
      let natBase := strBase + strs.length
      let env : LEnv :=
        { decls := m.decls.foldl (fun s d => (d.name, d) :: s) []
          funIds := m.papTargets.zip (List.range m.papTargets.length) |>.foldl
            (fun s (f, i) => (f, i) :: s) []
          globals := consts.zip (List.range consts.length) |>.foldl
            (fun s (d, i) => (d.name, i) :: s) []
          strLits := strs.zip (List.range strs.length) |>.foldl
            (fun s (x, i) => (x, strBase + i) :: s) []
          bigNatLits := bigNats.zip (List.range bigNats.length) |>.foldl
            (fun s (x, i) => (x, natBase + i) :: s) [] }
      have hrel : LEnvRel (buildFastLEnv m.decls m.papTargets consts strs bigNats) env :=
        buildFastLEnv_rel m.decls m.papTargets consts strs bigNats
      have hdecl : lowerDeclFast (buildFastLEnv m.decls m.papTargets consts strs bigNats) =
          lowerDecl env := funext (lowerDeclFast_eq hrel)
      have hhlp : (fun i => genApplyHelpersFast (i + 1) targets) =
          (fun i => genApplyHelpers (i + 1) targets) :=
        funext fun i => genApplyHelpersFast_eq (i + 1) targets
      have happ : (fun i => genApplyFast (i + 1) targets) =
          (fun i => genApply (i + 1) targets) :=
        funext fun i => genApplyFast_eq (i + 1) targets
      change (do
          let fns ← m.decls.mapM
            (lowerDeclFast (buildFastLEnv m.decls m.papTargets consts strs bigNats))
          let maxK := if targets.isEmpty then m.maxAp else Nat.max 1 m.maxAp
          let all ←
            if maxK == 0 then pure fns
            else do
              let helperGroups ← (List.range maxK).mapM fun i =>
                genApplyHelpersFast (i + 1) targets
              let applies ← (List.range maxK).mapM fun i => genApplyFast (i + 1) targets
              let (preFns, postFns) := partitionHoFnsFast (apReachingSetFast m.decls) m.decls fns
              pure (preFns ++ helperGroups.flatten ++ applies ++ postFns)
          if !symsNodupFast (all.map Frontend.C0.TFlatFn.name) then
            throw "LeanLCNF: mangled symbol collision"
          pure all) =
        (do
          let fns ← m.decls.mapM (lowerDecl env)
          let maxK := if targets.isEmpty then m.maxAp else Nat.max 1 m.maxAp
          let all ←
            if maxK == 0 then pure fns
            else do
              let helperGroups ← (List.range maxK).mapM fun i =>
                genApplyHelpers (i + 1) targets
              let applies ← (List.range maxK).mapM fun i => genApply (i + 1) targets
              let (preFns, postFns) := partitionHoFns (apReachingDecls m.decls) m.decls fns
              pure (preFns ++ helperGroups.flatten ++ applies ++ postFns)
          if !symsNodup (all.map Frontend.C0.TFlatFn.name) then
            throw "LeanLCNF: mangled symbol collision"
          pure all)
      rw [hdecl, hhlp, happ]
      cases m.decls.mapM (lowerDecl env) with
      | error _ => rfl
      | ok fns =>
        dsimp only [Bind.bind, Except.bind]
        by_cases hmk : (if targets.isEmpty then m.maxAp else Nat.max 1 m.maxAp) == 0
        · simp only [hmk, ↓reduceIte]
          simp [Pure.pure, Except.pure, symsNodupFast_eq]
        · simp only [hmk, Bool.false_eq_true, ↓reduceIte]
          rw [partitionHoFnsFast_apReachingSetFast_eq]
          cases (List.range (if targets.isEmpty then m.maxAp else Nat.max 1 m.maxAp)).mapM
              (fun i => genApplyHelpers (i + 1) targets) with
          | error _ => rfl
          | ok hg =>
            dsimp only [Bind.bind, Except.bind]
            cases (List.range (if targets.isEmpty then m.maxAp else Nat.max 1 m.maxAp)).mapM
                (fun i => genApply (i + 1) targets) with
            | error _ => rfl
            | ok ap => simp [Pure.pure, Except.pure, symsNodupFast_eq]

end

end LeanQbe.T.LeanLCNF
