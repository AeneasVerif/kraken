module

public import LeanQbe.T.FlatDirect
public import LeanQbe.T.Rega
public import LeanQbe.T.RegaStack

/-!
# First-Order `TFlat` Register-Allocation Lowering (`RegaFlat`)

Direct `TFlat` lowering (`Rega.lowerFlatExpr`, `Rega.lowerFlatBlocks`, `Rega.lowerFlatFn`)
reusing all `Rega` backend state transitions (`stepPre`, `lowerOp`, `lowerLoad`, `lowerStore`,
`lowerTail`, `bindAbiParams`, `buildEntryBase`, `bindBlockParams`, `shuffle`) while maintaining
decoupled lexical environments `(vDepth : Nat, vEnv : Trie Nat, lEnv : List Nat)` alongside
the sequentially threaded fresh counters `(nv, nl, ip)`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T
namespace Rega

/-! ## 1. Lexical Level Environments and First-Order Projection -/

/-- Resolve de Bruijn variable index `idx` to its `Rega` level under `(vDepth, vEnv)`. -/
def flatVar (vDepth : Nat) (vEnv : Trie Nat) (idx : Nat) : Nat :=
  vEnv.getD (vDepth - 1 - idx) 0

/-- Insert `n` consecutive fresh `Rega` levels `[nv, ..., nv + n - 1]` into `vEnv` at trie
keys `[vd, ..., vd + n - 1]`. -/
def insertVLevels : Nat → Nat → Nat → Trie Nat → Trie Nat
  | 0, _, _, env => env
  | n + 1, vd, nv, env => insertVLevels n (vd + 1) (nv + 1) (env.insert vd nv)

/-- Push fresh label levels for group signature `sig` starting at `nl` onto `lEnv`
(`0` = newest label, matching `pushTup (Tup.levels sig nl)`). -/
def pushLLevels (sig : List (List Ty)) (nl : Nat) (lEnv : List Nat) : List Nat :=
  List.casesOn sig lEnv fun _ sig' => pushLLevels sig' (nl + 1) (nl :: lEnv)
termination_by structural sig

/-- Resolve de Bruijn label index `j` to its `Rega` label level under `lEnv`. -/
def flatLabel (lEnv : List Nat) (j : Nat) : Nat :=
  (listGet? lEnv j).getD 0

/-- Project a first-order `Arg K t` to `Arg VNat t`. -/
def flatArg (vDepth : Nat) (vEnv : Trie Nat) {t : Ty} (a : Arg K t) : Arg VNat t :=
  Arg.casesOn a (fun idx => .var (flatVar vDepth vEnv idx)) Arg.imm

/-- Project a first-order argument tuple to `Tup (Arg VNat) ts`. -/
def flatArgs (vDepth : Nat) (vEnv : Trie Nat) {ts : List Ty} (xs : Tup (Arg K) ts) :
    Tup (Arg VNat) ts :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Tup (Arg VNat) s) ts
    (fun _ => ()) (fun _ _ xs => (flatArg vDepth vEnv xs.1, flatArgs vDepth vEnv xs.2)) xs
termination_by structural ts

/-- Project a first-order `Op K ts` to `Op VNat ts`. -/
def flatOp (vDepth : Nat) (vEnv : Trie Nat) {ts : List Ty} (op : Op K ts) : Op VNat ts :=
  ⟨op.code, flatArgs vDepth vEnv op.args⟩

/-! ## 2. Jump Threading, Branch Selection, and Lookaheads on `TFlat` -/

def zeroMoveJump?Flat {rs : List Ty} (I : Isa) (h : I.Hints) (ip : Nat) (st : SymState I)
    (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (tf : TFlat rs) : Option Nat :=
  TFlat.casesOn (motive_1 := fun _ => Option Nat) tf
    (fun {_} _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun {_} _ _ _ => none) (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ _ => none)
    (fun _ {_} _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun {_} j args =>
      if !preEmpty h ip then none
      else
        let jLvl := flatLabel lEnv j
        (h.entry.find? jLvl).bind fun en =>
          (jumpTargets I (flatArgs vDepth vEnv args) en.ploc).bind fun argTgts =>
            if (en.live ++ argTgts).all
                (fun p => jumpLocOk I h.nslots p.2 && holdsLoc I st p.1 p.2) &&
                entryZOk I st en argTgts then
              some jLvl
            else none)
    (fun _ => none) (fun _ {_} _ => none) none (fun {_} _ _ => none)

def firstNonFwdFlat {rs : List Ty} (fwd : Trie Nat) {sig : List (List Ty)}
    (tb : TBlocks rs sig) (lid : Nat) (ft : Option Nat) : Option Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Option Nat) tb ft
    fun {_} {_} _ bs =>
      if (fwd.find? lid).isSome then firstNonFwdFlat fwd bs (lid + 1) ft else some lid
termination_by structural tb

set_option backward.match.sparseCases true in
def jnzModeFlat {rs : List Ty} (I : Isa) (h : I.Hints) (ipT ipE : Nat) (st : SymState I)
    (canInv : Bool) (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (t e : TFlat rs)
    (ft : Option Nat) (fwd : Trie Nat := .empty) : Bool × Option Nat :=
  let jt? := zeroMoveJump?Flat I h ipT st vDepth vEnv lEnv t
  let je? := if canInv then zeroMoveJump?Flat I h ipE st vDepth vEnv lEnv e else none
  match jt?, je? with
  | some jt, some je =>
    if ft == some (tgtLab fwd jt) then (true, some je) else (false, some jt)
  | some jt, none => (false, some jt)
  | none, some je => (true, some je)
  | none, none => (canInv && h.invertJnz.getD (ipE - 1) false, none)

def gprThread?Flat {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (ipT : Nat)
    (st1 : SymState I) (r : I.Reg) (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat)
    (arm : TFlat rs) (fwd : Trie Nat := .empty) : Option Nat :=
  TFlat.casesOn (motive_1 := fun _ => Option Nat) arm
    (fun {_} _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun {_} _ _ _ => none) (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ _ => none)
    (fun _ {_} _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun {_} j args =>
      let jLvl := flatLabel lEnv j
      let cl := (I.gpr.jnzGpr r (lname fn (tgtLab fwd jLvl))).2
      let stB := { st1 with
        regs := killRegs I I.frame.scratch [] cl st1.regs
        zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
        flags := killFlags I cl st1.flags
        scrConsts := []
        scrAddr := none }
      zeroMoveJump?Flat (rs := rs) I h ipT stB vDepth vEnv lEnv (.jump j args))
    (fun _ => none) (fun _ {_} _ => none) none (fun {_} _ _ => none)

def threadFusedArmFlat {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (ipA : Nat)
    (st1 : SymState I) (emit : Sym → Option (List I.Directive × FlagMask))
    (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (arm : TFlat rs)
    (fwd : Trie Nat := .empty) (vClob : List I.VReg := []) :
    Option (Nat × List I.Directive × SymState I) :=
  TFlat.casesOn (motive_1 := fun _ => Option (Nat × List I.Directive × SymState I)) arm
    (fun {_} _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun {_} _ _ _ => none) (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ _ => none)
    (fun _ {_} _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun {_} j _ =>
      let jLvl := flatLabel lEnv j
      (emit (lname fn (tgtLab fwd jLvl))).bind fun p =>
        let stB := { st1 with
          regs := killRegs I I.frame.scratch vClob p.2 st1.regs
          zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
          flags := killFlags I p.2 st1.flags
          scrConsts := []
          scrAddr := none }
        if zeroMoveJump?Flat I h ipA stB vDepth vEnv lEnv arm == some jLvl then
          some (jLvl, p.1, stB)
        else none)
    (fun _ => none) (fun _ {_} _ => none) none (fun {_} _ _ => none)

set_option backward.match.sparseCases true in
def fuseJnzChoiceFlat {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nl ipT ipE : Nat)
    (st1 : SymState I) (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (t e : TFlat rs)
    (ft : Option Nat) (emit : Bool → Sym → Option (List I.Directive × FlagMask))
    (fwd : Trie Nat := .empty) : Option (Bool × Option Nat × List I.Directive × SymState I) :=
  let invChoice := h.invertJnz.getD (ipE - 1) false
  (emit invChoice (lname fn nl)).map fun p =>
    let stNl := { st1 with
      regs := killRegs I I.frame.scratch [] p.2 st1.regs
      zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
      flags := killFlags I p.2 st1.flags
      scrConsts := []
      scrAddr := none }
    let fwd? := threadFusedArmFlat I h fn ipT st1 (emit false) vDepth vEnv lEnv t fwd
    let inv? := threadFusedArmFlat I h fn ipE st1 (emit true) vDepth vEnv lEnv e fwd
    match fwd?, inv? with
    | some (jt, brF, stF), some (je, brI, stI) =>
      if ft == some (tgtLab fwd jt) then (true, some je, brI, stI) else (false, some jt, brF, stF)
    | some (jt, brF, stF), none => (false, some jt, brF, stF)
    | none, some (je, brI, stI) => (true, some je, brI, stI)
    | none, none => (invChoice, none, p.1, stNl)

def finishCmpJnzFlat {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nl ipT ipE : Nat)
    (st1 : SymState I) (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (t e : TFlat rs)
    (ft : Option Nat) (fwd : Trie Nat) (cc : I.Cond) (cmpCode : List I.Directive)
    (cl : FlagMask) (fl : Option FlagFact) :
    Bool × Option Nat × List I.Directive × SymState I :=
  let stCmp := { st1 with
    regs := killRegs I I.frame.scratch [] cl st1.regs
    zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
    flags := fl
    scrConsts := []
    scrAddr := none }
  let stB := { stCmp with
    regs := killRegs I I.frame.scratch [] FlagMask.none stCmp.regs
    zeroExt32 := killZeroExt I.frame.scratch stCmp.zeroExt32
    flags := killFlags I FlagMask.none stCmp.flags
    scrConsts := []
    scrAddr := none }
  let p := jnzModeFlat I h ipT ipE stB true vDepth vEnv lEnv t e ft fwd
  let sym := lname fn (match p.2 with | some j => tgtLab fwd j | none => nl)
  (p.1, p.2, cmpCode ++ I.gpr.jcc (if p.1 then I.gpr.negCond cc else cc) sym, stB)

def jnzSetupFlat {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nl ipT ipE : Nat)
    (st1 : SymState I) (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (t e : TFlat rs)
    (ft : Option Nat) (cond : JnzCond I) (fwd : Trie Nat := .empty) :
    Option (Bool × Option Nat × List I.Directive × SymState I) :=
  JnzCond.casesOn cond
    (fun cc =>
      let stB := { st1 with
        regs := killRegs I I.frame.scratch [] FlagMask.none st1.regs
        zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
        flags := killFlags I FlagMask.none st1.flags
        scrConsts := []
        scrAddr := none }
      let p := jnzModeFlat I h ipT ipE stB true vDepth vEnv lEnv t e ft fwd
      let sym := lname fn (match p.2 with | some j => tgtLab fwd j | none => nl)
      some (p.1, p.2, I.gpr.jcc (if p.1 then I.gpr.negCond cc else cc) sym, stB))
    (fun r =>
      Option.casesOn I.gpr.jnzGprInv?
        (let tg := gprThread?Flat I h fn ipT st1 r vDepth vEnv lEnv t fwd
         let p := I.gpr.jnzGpr r (lname fn (match tg with | some j => tgtLab fwd j | none => nl))
         let stB := { st1 with
           regs := killRegs I I.frame.scratch [] p.2 st1.regs
           zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
           flags := killFlags I p.2 st1.flags
           scrConsts := []
           scrAddr := none }
         some (false, tg, p.1, stB))
        (fun jnzFn =>
          fuseJnzChoiceFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft
            (fun inv l => some (jnzFn r inv l)) fwd))
    (fun idx =>
      let stB := { st1 with
        regs := killRegs I I.frame.scratch [] FlagMask.all st1.regs
        zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
        flags := killFlags I FlagMask.all st1.flags
        scrConsts := []
        scrAddr := none }
      let p := jnzModeFlat I h ipT ipE stB true vDepth vEnv lEnv t e ft fwd
      let sym := lname fn (match p.2 with | some j => tgtLab fwd j | none => nl)
      (I.gpr.jnzMem (spAddr I idx) p.1 sym).bind fun q =>
        if q.2 == FlagMask.all then some (p.1, p.2, q.1, stB) else none)
    (fun co w r =>
      fuseJnzChoiceFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft (fun inv l =>
        I.gpr.cmpZeroJcc (if inv then co.neg else co) w r l) fwd)
    (fun co w x aa cc =>
      fuseJnzChoiceFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft (fun inv l =>
        I.gpr.cmpZeroMemJcc?.bind fun f => f (if inv then co.neg else co) w aa l) fwd <|>
      (I.gpr.cmpMem co w aa (.imm 0#w) (.flag cc)).map fun q =>
        let fl := (cmpMemRes I st1 co w (.var x) (.immBits w 0#64) (.flag cc) q.1 q.2).2.2.1
        finishCmpJnzFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft fwd cc q.1 q.2 fl)
    (fun co w x rb ri sc d cc =>
      fuseJnzChoiceFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft (fun inv l =>
        I.gpr.cmpZeroMemZextIdxJcc?.bind fun f => f (if inv then co.neg else co) w rb ri sc d l)
        fwd <|>
      (I.gpr.cmpMemZextIdx co w rb ri sc d (.imm 0#w) (.flag cc)).map fun q =>
        let fl := (cmpMemRes I st1 co w (.var x) (.immBits w 0#64) (.flag cc) q.1 q.2).2.2.1
        finishCmpJnzFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft fwd cc q.1 q.2 fl)
    (fun co w x r cc =>
      (I.gpr.op (.cmp co (.bits w)) (.gpr r, .imm 0#w, ()) (.flag cc, ()) .default).map
        fun q =>
          let fl := if Nat.ble w 64 then
            match I.gpr.cmpFlagsOut? co w (.gpr r) (.imm 0#w) (.flag cc) with
            | some lf => some (.cmp w (if lf then .var x else .immBits w 0#64)
                                       (if lf then .immBits w 0#64 else .var x) false)
            | none => killFlags I q.2 st1.flags
          else killFlags I q.2 st1.flags
          finishCmpJnzFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft fwd cc q.1 q.2 fl)
    (fun neg w r mask =>
      fuseJnzChoiceFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft (fun inv l =>
        I.gpr.testJcc (if inv then !neg else neg) w r mask l) fwd)
    (fun o pa pb =>
      let inv := o == .eq
      let emit (l : Sym) := I.vec.fcmpJcc?.bind fun fn => fn o .d pa pb inv l
      let thread? :=
        if inv then threadFusedArmFlat I h fn ipE st1 emit vDepth vEnv lEnv e fwd I.vec.vecScratch
        else threadFusedArmFlat I h fn ipT st1 emit vDepth vEnv lEnv t fwd I.vec.vecScratch
      match thread? with
      | some (j, br, stB) => some (inv, some j, br, stB)
      | none =>
        (emit (lname fn nl)).map fun q =>
          let stB := { st1 with
            regs := killRegs I I.frame.scratch I.vec.vecScratch q.2 st1.regs
            zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
            flags := killFlags I q.2 st1.flags
            scrConsts := []
            scrAddr := none }
          (inv, none, q.1, stB))

def finishJnzBranchFlat {rs : List Ty} (I : Isa) (fn : Sym) (lEnv : List Nat) (nl : Nat)
    (tgt? : Option Nat) (b_taken : TFlat rs) (br c_ft c_taken : List I.Directive)
    (nv2 nl2 ip2 : Nat) : Res I :=
  Option.casesOn tgt?
    (.ok (br ++ c_ft ++ [I.frame.label (lname fn nl)] ++ c_taken, nv2, nl2, ip2))
    (fun j =>
      let notJmp : Res I := .error "jnz: not jump"
      TFlat.casesOn (motive_1 := fun _ => Res I) b_taken
        (fun {_} _ _ => notJmp) (fun _ _ => notJmp) (fun _ _ => notJmp) (fun _ _ _ => notJmp)
        (fun {_} _ _ _ => notJmp) (fun _ {_} _ _ _ _ => notJmp) (fun _ {_} _ _ _ _ => notJmp)
        (fun _ {_} _ _ _ => notJmp) (fun _ _ _ _ _ => notJmp) (fun _ _ _ => notJmp)
        (fun {_} j' _ =>
          if Nat.beq (flatLabel lEnv j') j && c_taken.isEmpty then
            .ok (br ++ c_ft, nv2, nl2, ip2)
          else .error "jnz: bad thread")
        (fun _ => notJmp) (fun _ {_} _ => notJmp) notJmp (fun {_} _ _ => notJmp))

def jumpAvoidsFlat {rs : List Ty} {I : Isa} (h : I.Hints) (x vDepth : Nat) (vEnv : Trie Nat)
    (lEnv : List Nat) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {_} _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
    (fun {_} _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false)
    (fun _ {_} _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun {_} j args =>
      !argsHaveVar (flatArgs vDepth vEnv args) x &&
        match h.entry.find? (flatLabel lEnv j) with
        | some en => en.live.all fun (sa, _) => !symArgEq sa (.var x)
        | none => false)
    (fun _ => false) (fun _ {_} _ => false) false (fun {_} _ _ => false)

mutual
/-- Instruction-pointer count consumed by `lowerFlatExpr` on `tf` starting at `(nv, nl)`. -/
def exprIpCountFlat {rs : List Ty} (tf : TFlat rs) (nv nl : Nat) : Nat × Nat × Nat :=
  let step1 (r : Nat × Nat × Nat) : Nat × Nat × Nat := (r.1, r.2.1, r.2.2 + 1)
  let leaf : Nat × Nat × Nat := (nv, nl, 1)
  TFlat.casesOn (motive_1 := fun _ => Nat × Nat × Nat) tf
    (fun {ts} _ k => step1 (exprIpCountFlat k (nv + ts.length) nl))
    (fun _ k => step1 (exprIpCountFlat k (nv + 1) nl))
    (fun _ k => step1 (exprIpCountFlat k (nv + 1) nl))
    (fun _ _ k => step1 (exprIpCountFlat k (nv + 1) nl))
    (fun {_} _ _ k => step1 (exprIpCountFlat k nv nl))
    (fun _ {_} bs _ k _ => step1 (exprIpCountFlat k (nv + bs.length) nl))
    (fun _ {_} bs _ _ k => step1 (exprIpCountFlat k (nv + bs.length) nl))
    (fun _ {_} bs _ k => step1 (exprIpCountFlat k (nv + bs.length) nl))
    (fun _ _ ts body k =>
      let r1 := exprIpCountFlat body (nv + 1) (nl + 1)
      let r2 := exprIpCountFlat k (r1.1 + ts.length) r1.2.1
      (r2.1, r2.2.1, r1.2.2 + r2.2.2 + 1))
    (fun c t e =>
      Arg.casesOn c
        (fun _ =>
          let r1 := exprIpCountFlat e nv (nl + 1)
          let r2 := exprIpCountFlat t r1.1 r1.2.1
          (r2.1, r2.2.1, r1.2.2 + r2.2.2 + 1))
        (fun b =>
          step1 (if b then exprIpCountFlat t nv nl else exprIpCountFlat e nv nl)))
    (fun {_} _ _ => leaf)
    (fun _ => leaf)
    (fun _ {_} _ => leaf)
    leaf
    (fun {sig} bodies k =>
      let r1 := exprIpCountFlat k nv (nl + sig.length)
      let r2 := blocksIpCountFlat bodies r1.1 r1.2.1
      (r2.1, r2.2.1, r1.2.2 + r2.2.2))
termination_by structural tf

def blocksIpCountFlat {rs : List Ty} {sig : List (List Ty)}
    (tb : TBlocks rs sig) (nv nl : Nat) : Nat × Nat × Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat × Nat × Nat) tb (nv, nl, 0)
    fun {ts} {_} b bs =>
      let r1 := exprIpCountFlat b (nv + ts.length) nl
      let r2 := blocksIpCountFlat bs r1.1 r1.2.1
      (r2.1, r2.2.1, r1.2.2 + r2.2.2)
termination_by structural tb
end

def jnzIpTFlat {rs : List Ty} (nv nl ip : Nat) (t e : TFlat rs) : Nat :=
  let dflt := ip + 1
  TFlat.casesOn (motive_1 := fun _ => Nat) t
    (fun {_} _ _ => dflt) (fun _ _ => dflt) (fun _ _ => dflt) (fun _ _ _ => dflt)
    (fun {_} _ _ _ => dflt) (fun _ {_} _ _ _ _ => dflt) (fun _ {_} _ _ _ _ => dflt)
    (fun _ {_} _ _ _ => dflt) (fun _ _ _ _ _ => dflt) (fun _ _ _ => dflt)
    (fun {_} _ _ => ip + 1 + (exprIpCountFlat e nv (nl + 1)).2.2)
    (fun _ => dflt) (fun _ {_} _ => dflt) dflt (fun {_} _ _ => dflt)

set_option backward.match.sparseCases true in
def deferJnzNextFlat {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym)
    (vd' : Nat) (ve' : Trie Nat) (nv nl ip : Nat) (st1 : SymState I)
    {ts : List Ty} (op : Op VNat ts) (k : TFlat rs) : Bool :=
  List.casesOn (motive := fun s => Op VNat s → Bool) ts (fun _ => false)
    (fun t rest op =>
      Ty.casesOn (motive := fun u => Op VNat (u :: rest) → Bool) t
        (fun op =>
          List.casesOn (motive := fun s => Op VNat (.bool :: s) → Bool) rest
            (fun op =>
              TFlat.casesOn (motive_1 := fun _ => Bool) k
                (fun {_} _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
                (fun {_} _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false)
                (fun _ {_} _ _ _ => false) (fun _ _ _ _ _ => false)
                (fun c _ _ =>
                  Arg.casesOn c
                    (fun cx =>
                      Nat.beq (flatVar vd' ve' cx) nv && h.deferJnz.getD ip false &&
                        match lowerOp I h nv ip st1 op true with
                        | some (_, st2) =>
                          match stepPre I h (ip + 1) st2 with
                          | some (_, stAfter) =>
                            match findJnzCond I h.nslots stAfter nv with
                            | some (.flag _) => true
                            | some (.cmpZero co w r) =>
                              (I.gpr.cmpZeroJcc co w r (lname fn nl)).isSome
                            | some (.cmpZeroMem co w _ aa cc) =>
                              h.dest.find? nv != some (.flag cc) ||
                                (I.gpr.cmpZeroMemJcc?.bind fun f => f co w aa (lname fn nl)).isSome
                            | some (.cmpZeroMemZext co w _ rb ri sc d cc) =>
                              h.dest.find? nv != some (.flag cc) ||
                                (I.gpr.cmpZeroMemZextIdxJcc?.bind fun f =>
                                  f co w rb ri sc d (lname fn nl)).isSome
                            | some (.cmpZeroFlag _ _ _ _ cc) => h.dest.find? nv != some (.flag cc)
                            | some (.testImm neg w r mask) =>
                              (I.gpr.testJcc neg w r mask (lname fn nl)).isSome
                            | some (.fcmpF64 o pa pb) =>
                              (I.vec.fcmpJcc?.bind fun f =>
                                f o .d pa pb (o == .eq) (lname fn nl)).isSome
                            | _ => false
                          | none => false
                        | none => false)
                    (fun _ => false))
                (fun {_} _ _ => false) (fun _ => false) (fun _ {_} _ => false) false
                (fun {_} _ _ => false))
            (fun _ _ _ => false) op)
        (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) op)
    op

def deferLeaNextFlat {rs : List Ty} (I : Isa) (h : I.Hints) (vd' : Nat) (ve' : Trie Nat)
    (nv ip : Nat) (st1 : SymState I) {ts : List Ty} (op : Op VNat ts) (k : TFlat rs) : Bool :=
  if !isLeaDeferCand I.gpr.deferShiftAlu I.gpr.selectNeg?.isSome I.gpr.mulAdd?.isSome op.code
  then false
  else
    List.casesOn (motive := fun s => Op VNat s → Bool) ts (fun _ => false)
      (fun t rest op =>
        List.casesOn (motive := fun s => Op VNat (t :: s) → Bool) rest
          (fun op =>
            TFlat.casesOn (motive_1 := fun _ => Bool) k
              (fun {ts2} op2 _ =>
                let op2' := flatOp vd' ve' op2
                match recordDefC I.gpr.addrCse st1.defs op.code op.args with
                | some df =>
                  match stepPre I h (ip + 1) { st1 with defs := st1.defs.insert nv df } with
                  | some (_, stAfter) =>
                    match resolveDsts I h ts2 (nv + 1) with
                    | some dsts2 =>
                      ((tryLeaArith I stAfter op2'.code op2'.args dsts2).isSome ||
                        (tryShiftCmpFuse I stAfter op2'.code op2'.args dsts2).isSome ||
                        (trySelectNeg I stAfter op2'.code op2'.args dsts2).isSome ||
                        (tryMulAdd I stAfter op2'.code op2'.args dsts2).isSome) &&
                        h.deferLea.getD ip false
                    | none => false
                  | none => false
                | none => false)
              (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
              (fun {_} _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false)
              (fun _ {_} _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
              (fun {_} _ _ => false) (fun _ => false) (fun _ {_} _ => false) false
              (fun {_} _ _ => false))
          (fun _ _ _ => false) op)
      op

mutual
/-- Flat mirror of `Rega.exprFreeOfVarL`. -/
def exprFreeOfVarFlat {I : Isa} (h : I.Hints) (x : Nat) {rs : List Ty}
    (tf : TFlat rs) (vd : Nat) (ve : Trie Nat) (le : List Nat) (nv nl : Nat) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      !argsHaveVar (flatArgs vd ve op.args) x &&
        exprFreeOfVarFlat h x k (vd + ts.length) (insertVLevels ts.length vd nv ve) le
          (nv + ts.length) nl)
    (fun _ k => exprFreeOfVarFlat h x k (vd + 1) (ve.insert vd nv) le (nv + 1) nl)
    (fun _ k => exprFreeOfVarFlat h x k (vd + 1) (ve.insert vd nv) le (nv + 1) nl)
    (fun _ a k =>
      !argHasVar (flatArg vd ve a) x &&
        exprFreeOfVarFlat h x k (vd + 1) (ve.insert vd nv) le (nv + 1) nl)
    (fun {_} v a k =>
      !argHasVar (flatArg vd ve v) x && !argHasVar (flatArg vd ve a) x &&
        exprFreeOfVarFlat h x k vd ve le nv nl)
    (fun _ {_} bs args k _ =>
      !argsHaveVar (flatArgs vd ve args) x &&
        exprFreeOfVarFlat h x k (vd + bs.length) (insertVLevels bs.length vd nv ve) le
          (nv + bs.length) nl)
    (fun _ {_} bs idx args k =>
      !argHasVar (flatArg vd ve idx) x && !argsHaveVar (flatArgs vd ve args) x &&
        exprFreeOfVarFlat h x k (vd + bs.length) (insertVLevels bs.length vd nv ve) le
          (nv + bs.length) nl)
    (fun fn {_} bs args k =>
      !argHasVar (flatArg vd ve fn) x && !argsHaveVar (flatArgs vd ve args) x &&
        exprFreeOfVarFlat h x k (vd + bs.length) (insertVLevels bs.length vd nv ve) le
          (nv + bs.length) nl)
    (fun _ _ _ _ _ => false)
    (fun c t e =>
      !argHasVar (flatArg vd ve c) x &&
        exprFreeOfVarFlat h x t vd ve le nv nl && exprFreeOfVarFlat h x e vd ve le nv nl)
    (fun {_} j args =>
      !argsHaveVar (flatArgs vd ve args) x &&
        match h.entry.find? (flatLabel le j) with
        | some en => en.live.all fun (sa, _) => !symArgEq sa (.var x)
        | none => true)
    (fun vs => !argsHaveVar (flatArgs vd ve vs) x)
    (fun _ {_} args => !argsHaveVar (flatArgs vd ve args) x)
    true
    (fun {sig} bodies k =>
      let le' := pushLLevels sig nl le
      exprFreeOfVarFlat h x k vd ve le' nv (nl + sig.length) &&
        blocksFreeOfVarFlat h x bodies vd ve le' nv (nl + sig.length))
termination_by structural tf

def blocksFreeOfVarFlat {I : Isa} (h : I.Hints) (x : Nat) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) (vd : Nat) (ve : Trie Nat)
    (le : List Nat) (nv nl : Nat) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb true
    fun {ts} {_} b bs =>
      exprFreeOfVarFlat h x b (vd + ts.length) (insertVLevels ts.length vd nv ve) le
        (nv + ts.length) nl &&
        blocksFreeOfVarFlat h x bs vd ve le nv nl
termination_by structural tb
end

set_option backward.match.sparseCases true in
/-- Flat mirror of `Rega.loadSextNext`. -/
def loadSextNextFlat {rs : List Ty} (I : Isa) (h : I.Hints) (vDepth : Nat) (vEnv : Trie Nat)
    (lEnv : List Nat) (nv ip : Nat) (st : SymState I) (t : Ty) (a : Arg VNat i64)
    (e : TFlat rs) : Bool :=
  let st' := { st with memDefs := st.memDefs.insert nv (t, a) }
  let sextAt : Nat → Trie Nat → Nat → Nat → TFlat rs → Bool := fun vd' ve' ip' nv' e' =>
    TFlat.casesOn (motive_1 := fun _ => Bool) e'
      (fun {_} op _ =>
        let op' := flatOp vd' ve' op
        match sextVar? op'.code op'.args with
        | some (_, _, x) =>
          Nat.beq x nv && h.dest.find? nv' == h.dest.find? nv && fusesLoad I h st' nv' ip' op'
        | none => false)
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun {_} _ _ _ => false)
      (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun {_} _ _ => false)
      (fun _ => false) (fun _ {_} _ => false) false (fun {_} _ _ => false)
  (isGprTy I t && (sextAt vDepth vEnv (ip + 1) (nv + 1) e ||
    TFlat.casesOn (motive_1 := fun _ => Bool) e
      (fun {ts} op k =>
        let op' := flatOp vDepth vEnv op
        cmpVarImm? op'.code op'.args == some nv &&
          (match h.dest.find? (nv + 1) with | some (.flag _) => true | _ => false) &&
          fusesLoad I h st' (nv + 1) (ip + 1) op' &&
          let vd2 := vDepth + ts.length
          let ve2 := insertVLevels ts.length vDepth (nv + 1) vEnv
          TFlat.casesOn (motive_1 := fun _ => Bool) k
            (fun {_} _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
            (fun {_} _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false)
            (fun _ {_} _ _ _ => false) (fun _ _ _ _ _ => false)
            (fun c tt ee =>
              Arg.casesOn c
                (fun cx =>
                  Nat.beq (flatVar vd2 ve2 cx) (nv + 1) && (h.pre.find? (ip + 2)).isNone &&
                    ((jumpAvoidsFlat h nv vd2 ve2 lEnv tt && sextAt vd2 ve2 (ip + 3) (nv + 2) ee) ||
                      (jumpAvoidsFlat h nv vd2 ve2 lEnv ee && sextAt vd2 ve2 (ip + 4) (nv + 2) tt)))
                (fun _ => false))
            (fun {_} _ _ => false) (fun _ => false) (fun _ {_} _ => false) false
            (fun {_} _ _ => false))
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun {_} _ _ _ => false)
      (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun {_} _ _ => false)
      (fun _ => false) (fun _ {_} _ => false) false (fun {_} _ _ => false))) ||
  ((vecWidth? I t).isSome && (I.vec.vffmaMem?.isSome || I.vec.vfcvtMem?.isSome) &&
    TFlat.casesOn (motive_1 := fun _ => Bool) e
      (fun {ts} op k =>
        let op' := flatOp vDepth vEnv op
        let stv := { st' with vecWidths := match vecWidth? I t with
          | some w => st.vecWidths.insert nv w | none => st.vecWidths }
        let vd2 := vDepth + ts.length
        let ve2 := insertVLevels ts.length vDepth (nv + 1) vEnv
        ffmaLoadOp? I h stv nv (nv + 1) (ip + 1) op' &&
          exprFreeOfVarFlat h nv k vd2 ve2 lEnv (nv + 1 + ts.length) 0)
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun {_} _ _ _ => false)
      (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun {_} _ _ => false)
      (fun _ => false) (fun _ {_} _ => false) false (fun {_} _ _ => false))

set_option backward.match.sparseCases true in
/-- Flat mirror of `Rega.deferExtraNext`. -/
def deferExtraNextFlat {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym)
    (vd' : Nat) (ve' : Trie Nat) (le : List Nat) (nv nl ip : Nat)
    (st1 : SymState I) {ts : List Ty} (op : Op VNat ts) (k : TFlat rs) : Bool :=
  if I.gpr.moviDeadFlags?.isNone && I.gpr.bitfield?.isNone then false
  else
    List.casesOn (motive := fun s => Op VNat s → Bool) ts (fun _ => false)
      (fun t rest op =>
        Ty.casesOn (motive := fun u => Op VNat (u :: rest) → Bool) t
          (fun op =>
            List.casesOn (motive := fun s => Op VNat (.bool :: s) → Bool) rest
              (fun op =>
                TFlat.casesOn (motive_1 := fun _ => Bool) k
                  (fun {ts2} op2 k2 =>
                    let op2' := flatOp vd' ve' op2
                    let vd2 := vd' + ts2.length
                    let ve2 := insertVLevels ts2.length vd' (nv + 1) ve'
                    match recordBoolDef st1.defs op.code op.args with
                    | some df@(.testBitVar _ _ _ mask) =>
                      if I.gpr.bitfield?.isNone && mask != 1#64 then false
                      else
                        match stepPre I h (ip + 1) { st1 with defs := st1.defs.insert nv df } with
                        | some (_, stAfter) =>
                          match resolveDsts I h ts2 (nv + 1) with
                          | some dsts2 =>
                            (trySelectBitMask I stAfter op2'.code op2'.args dsts2).isSome &&
                              exprFreeOfVarFlat h nv k2 vd2 ve2 le (nv + 1 + ts2.length) nl
                          | none => false
                        | none => false
                    | _ => false)
                  (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
                  (fun {_} _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false)
                  (fun _ {_} _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
                  (fun {_} _ _ => false) (fun _ => false) (fun _ {_} _ => false) false
                  (fun {_} _ _ => false))
              (fun _ _ _ => false) op)
          (fun w0 op =>
            List.casesOn (motive := fun s => Op VNat (.bits w0 :: s) → Bool) rest
              (fun op =>
                TFlat.casesOn (motive_1 := fun _ => Bool) k
                  (fun {ts2} op2 k2 =>
                    if I.gpr.moviDeadFlags?.isNone then false
                    else
                    let op2' := flatOp vd' ve' op2
                    let vd2 := vd' + ts2.length
                    let ve2 := insertVLevels ts2.length vd' (nv + 1) ve'
                    let ofBoolDefer :=
                      if !Nat.beq w0 64 then false
                      else match recordDefC I.gpr.addrCse st1.defs op.code op.args with
                        | some df@(.ofBoolVar 64 _) =>
                          match stepPre I h (ip + 1) { st1 with defs := st1.defs.insert nv df } with
                          | some (_, stAfter) =>
                            match resolveDsts I h ts2 (nv + 1) with
                            | some dsts2 =>
                              (tryAddCarry I stAfter op2'.code op2'.args dsts2).isSome &&
                                exprFreeOfVarFlat h nv k2 vd2 ve2 le (nv + 1 + ts2.length) nl
                            | none => false
                          | none => false
                        | _ => false
                    let signShiftDefer :=
                      List.casesOn ts2 false fun t2 r2 =>
                        Ty.casesOn t2
                          (List.casesOn r2
                            (Option.casesOn (signShiftVar? op) false fun p =>
                              let w := p.1; let x := p.2
                              TFlat.casesOn (motive_1 := fun _ => Bool) k2
                                (fun {_} _ _ => false) (fun _ _ => false) (fun _ _ => false)
                                (fun _ _ _ => false) (fun {_} _ _ _ => false)
                                (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false)
                                (fun _ {_} _ _ _ => false) (fun _ _ _ _ _ => false)
                                (fun c t e =>
                                  Arg.casesOn c
                                    (fun cx =>
                                      Nat.beq (flatVar vd2 ve2 cx) (nv + 1) &&
                                        h.deferJnz.getD (ip + 1) false &&
                                        preEmpty h (ip + 1) && preEmpty h (ip + 2) &&
                                        match recordDefC I.gpr.addrCse st1.defs op.code op.args with
                                        | some df =>
                                          let defs1 := st1.defs.insert nv df
                                          match recordBoolDef defs1 op2'.code op2'.args with
                                          | some (.testBitVar neg w' x' mask') =>
                                            Nat.beq w' w && Nat.beq x' x &&
                                              mask' == (1#64 <<< (w - 1)) &&
                                              match findGprFor I true st1.regs (.var x) with
                                              | some rx =>
                                                (I.gpr.testJcc neg w rx (1#w <<< (w - 1))
                                                  (lname fn nl)).isSome &&
                                                  exprFreeOfVarFlat h nv t vd2 ve2 le
                                                    (nv + 2) (nl + 1) &&
                                                  exprFreeOfVarFlat h nv e vd2 ve2 le
                                                    (nv + 2) (nl + 1)
                                              | none => false
                                          | _ => false
                                        | none => false)
                                    (fun _ => false))
                                (fun {_} _ _ => false) (fun _ => false) (fun _ {_} _ => false)
                                false (fun {_} _ _ => false))
                            (fun _ _ => false))
                          (fun _ => false) (fun _ => false) (fun _ _ => false)
                    ofBoolDefer || signShiftDefer)
                  (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
                  (fun {_} _ _ _ => false) (fun _ {_} _ _ _ _ => false)
                  (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ => false)
                  (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun {_} _ _ => false)
                  (fun _ => false) (fun _ {_} _ => false) false (fun {_} _ _ => false))
              (fun _ _ _ => false) op)
          (fun _ _ => false) (fun _ _ _ => false) op)
      op

set_option backward.match.sparseCases true in
def blockTrampoline?Flat {rs : List Ty} (I : Isa) (h : I.Hints) (defs : Trie DefFact)
    (vw : Trie SlotWidth) (lid vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat)
    (nv ip : Nat) (ts : List Ty) (b : TFlat rs) : Option Nat :=
  Option.casesOn (h.entry.find? lid) none fun en =>
    if !entryScopeOk nv en then none
    else Option.casesOn
        (buildEntryBaseZ I h.nslots vw en.live en.liveZ
          { regs := [], slots := .empty, defs := defs, vecWidths := vw })
        none fun baseSt =>
      Option.casesOn (bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt) none fun initSt =>
        TFlat.casesOn (motive_1 := fun _ => Option Nat) b
          (fun {_} _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
          (fun {_} _ _ _ => none) (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ _ => none)
          (fun _ {_} _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
          (fun {_} j' args' =>
            let jLvl' := flatLabel lEnv j'
            let argsV := flatArgs (vDepth + ts.length)
              (insertVLevels ts.length vDepth nv vEnv) args'
            match stepPre I h ip initSt, h.entry.find? jLvl' with
            | some ([], st1), some en' =>
              match jumpTargets I argsV en'.ploc with
              | none => none
              | some argTgts =>
                let tgts := en'.live ++ argTgts
                if !(tgts.all fun (_, loc) => jumpLocOk I h.nslots loc) then none
                else match shuffle I h.nslots h.saved st1 tgts with
                  | some ([], st2) => if entryZOk I st2 en' argTgts then some jLvl' else none
                  | _ => none
            | _, _ => none)
          (fun _ => none) (fun _ {_} _ => none) none (fun {_} _ _ => none)

def collectRawFwdsFlat {rs : List Ty} (I : Isa) (h : I.Hints) (defs : Trie DefFact)
    (vw : Trie SlotWidth) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat)
    {sig : List (List Ty)} (tb : TBlocks rs sig) (lid nv nl ip : Nat)
    (raw : Trie Nat) (lids : List Nat) : Trie Nat × List Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Trie Nat × List Nat) tb (raw, lids)
    fun {ts} {_} b bs =>
      let raw1_lids :=
        if (fwd.find? lid).isNone && !(fwdTgts.getD lid false) then
          match blockTrampoline?Flat I h defs vw lid vDepth vEnv lEnv nv ip ts b with
          | some j' => (raw.insert lid j', lid :: lids)
          | none => (raw, lids)
        else (raw, lids)
      let r := exprIpCountFlat b (nv + ts.length) nl
      collectRawFwdsFlat I h defs vw fwd fwdTgts vDepth vEnv lEnv bs
        (lid + 1) r.1 r.2.1 (ip + r.2.2) raw1_lids.1 raw1_lids.2
termination_by structural tb

def findGroupFwdsFlat {rs : List Ty} (I : Isa) (h : I.Hints) (st : SymState I)
    (vDepth : Nat) (vEnv : Trie Nat) (lEnv' : List Nat)
    {sig : List (List Ty)} (bodies : TBlocks rs sig) (k : TFlat rs)
    (nv nl ip : Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool) : Trie Nat × Trie Bool :=
  let rk := exprIpCountFlat k nv (nl + sig.length)
  let rl :=
    collectRawFwdsFlat I h st.defs st.vecWidths fwd fwdTgts vDepth vEnv lEnv' bodies
      nl rk.1 rk.2.1 (ip + rk.2.2) .empty []
  rl.2.foldl
    (fun acc lid =>
      match resolveTrampoline rl.1 fwd (sig.length + 1) lid with
      | some m =>
        if (rl.1.find? m).isNone && (fwd.find? m).isNone && m != lid then
          (acc.1.insert lid m, acc.2.insert m true)
        else acc
      | none => acc)
    (fwd, fwdTgts)

/-! ## 3. Core First-Order `lowerFlatExpr`, `lowerFlatBlocks`, `lowerFlatFn` -/

def ccmpStepArm?Flat {rs : List Ty} (I : Isa) (h : I.Hints) (ipJump : Nat)
    (st : SymState I) (targetJ : Nat) (brCond : I.Cond) (coStep : CmpOp)
    {w : Nat} (a b : Arg VNat (.bits w))
    (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (jumpArm : TFlat rs) :
    Option (List I.Directive × SymState I × I.Cond × Bool) :=
  if !preEmpty h ipJump then none
  else (ccmpPickStep I st brCond coStep a b).bind fun p =>
    let dstCond := p.1; let code := p.2.1; let cl := p.2.2.1; let isNonCb := p.2.2.2
    let st1 := ccmpKillState I st cl
    match zeroMoveJump?Flat I h ipJump st1 vDepth vEnv lEnv jumpArm with
    | some j => if Nat.beq j targetJ then some (code, st1, dstCond, isNonCb) else none
    | none => none

def ccmpPickArms?Flat {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ipJnz : Nat)
    (st : SymState I) (targetJ : Nat) (brCond : I.Cond) (co : CmpOp)
    {w : Nat} (a b : Arg VNat (.bits w))
    (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (t e : TFlat rs) :
    Option (List I.Directive × SymState I × I.Cond × Bool × Bool × Nat × Nat) :=
  ((ccmpStepArm?Flat I h (jnzIpTFlat nv nl ipJnz t e) st targetJ brCond co a b
      vDepth vEnv lEnv t).map
    fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, true, ipJnz + 1, 1)) <|>
  ((ccmpStepArm?Flat I h (ipJnz + 1) st targetJ brCond co.neg a b
      vDepth vEnv lEnv e).map
    fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, false, ipJnz + 2, 0))

def ccmpCanStep?Flat {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ip : Nat)
    (st : SymState I) (targetJ : Nat) (brCond : I.Cond) (reqNonCb : Bool := false)
    (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      List.casesOn (motive := fun s => Op K s → Bool) ts (fun _ => false)
        (fun t rest op =>
          Ty.casesOn (motive := fun u => Op K (u :: rest) → Bool) t
            (fun op =>
              List.casesOn (motive := fun s => Op K (.bool :: s) → Bool) rest
                (fun op =>
                  let op' := flatOp vDepth vEnv op
                  let vd' := vDepth + 1
                  let ve' := vEnv.insert vDepth nv
                  TFlat.casesOn (motive_1 := fun _ => Bool) k
                    (fun {_} _ _ => false) (fun _ _ => false) (fun _ _ => false)
                    (fun _ _ _ => false) (fun {_} _ _ _ => false) (fun _ {_} _ _ _ _ => false)
                    (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ => false)
                    (fun _ _ _ _ _ => false)
                    (fun c t e =>
                      Arg.casesOn c
                        (fun cx =>
                          Option.casesOn (ccmpAsCmp? op'.code op'.args) false fun sc =>
                            Nat.beq (flatVar vd' ve' cx) nv && h.deferJnz.getD ip false &&
                              preEmpty h ip && preEmpty h (ip + 1) &&
                              match ccmpPickArms?Flat I h (nv + 1) nl (ip + 1) st targetJ brCond
                                  sc.2.1 sc.2.2.1 sc.2.2.2 vd' ve' lEnv t e with
                              | some (_, _, _, ncb, _, _, _) => !reqNonCb || ncb
                              | none => false)
                        (fun _ => false))
                    (fun {_} _ _ => false) (fun _ => false) (fun _ {_} _ => false) false
                    (fun {_} _ _ => false))
                (fun _ _ _ => false) op)
            (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) op)
        op)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun {_} _ _ _ => false)
    (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun c t e =>
      Arg.casesOn c
        (fun cx =>
          let cx' := flatVar vDepth vEnv cx
          preEmpty h ip &&
            Option.casesOn (st.defs.find? cx') false fun df =>
              DefFact.casesOn df
                (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false) (fun _ => false)
                (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false)
                (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
                (fun _ _ _ => false)
                (fun co w y =>
                  match ccmpPickArms?Flat I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w)
                      vDepth vEnv lEnv t e with
                  | some (_, _, _, ncb, _, _, _) => !reqNonCb || ncb
                  | none => false)
                (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false)
                (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
                (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ _ => false))
        (fun _ => false))
    (fun {_} _ _ => false) (fun _ => false) (fun _ {_} _ => false) false (fun {_} _ _ => false)

def ccmpStart?Flat {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ip : Nat)
    (st1 : SymState I) (cond : JnzCond I)
    (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (t e : TFlat rs) :
    Option (List I.Directive × SymState I × I.Cond × Nat × Bool × Nat × Nat) :=
  if I.gpr.ccmp?.isNone then none
  else (ccmpStartCond? I cond).bind fun p =>
    let cc0 := p.1; let c0 := p.2.1; let cl0 := p.2.2.1; let reqNonCb := p.2.2.2
    let st0 := ccmpKillState I st1 cl0
    let tryDir (wantTrue : Bool) (jumpArm restArm : TFlat rs)
        (ipJump ipRest ipExtra0 : Nat) :=
      if !preEmpty h ipJump then none
      else match zeroMoveJump?Flat I h ipJump st0 vDepth vEnv lEnv jumpArm with
        | some targetJ =>
          if !ccmpTargetNoFlag I h targetJ then none
          else
            let br0 := if wantTrue then cc0 else I.gpr.negCond cc0
            if ccmpCanStep?Flat I h nv (nl + 1) ipRest st0 targetJ br0 reqNonCb
                vDepth vEnv lEnv restArm then
              some (c0, st0, br0, targetJ, wantTrue, ipRest, ipExtra0)
            else none
        | none => none
    tryDir true t e (jnzIpTFlat nv nl ip t e) (ip + 1) 1 <|>
      tryDir false e t (ip + 1) (ip + 2) 0

def ccmpTailJcc?Flat {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nv nl ip ipEx : Nat)
    (st1 : SymState I) (br1 : I.Cond) (targetJ : Nat) (ft : Option Nat) (fwd : Trie Nat)
    (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat) (rest : TFlat rs) :
    Option (List I.Directive × Nat × Nat × Nat) :=
  if ft == some (tgtLab fwd targetJ) then
    (zeroMoveJump?Flat I h ip st1 vDepth vEnv lEnv rest).map fun j' =>
      (I.gpr.jcc (I.gpr.negCond br1) (lname fn (tgtLab fwd j')), nv, nl, ip + 1 + ipEx)
  else none

mutual
/-- Flat mirror of `Rega.exprUsesYmm`. -/
def flatUsesYmm {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k => tysHasYmm op.sig || tysHasYmm ts || flatUsesYmm k)
    (fun _ k => flatUsesYmm k)
    (fun _ k => flatUsesYmm k)
    (fun t _ k => tyIsYmm t || flatUsesYmm k)
    (fun {t} _ _ k => tyIsYmm t || flatUsesYmm k)
    (fun _ {as} bs _ k _ => tysHasYmm as || tysHasYmm bs || flatUsesYmm k)
    (fun _ {as} bs _ _ k => tysHasYmm as || tysHasYmm bs || flatUsesYmm k)
    (fun _ {as} bs _ k => tysHasYmm as || tysHasYmm bs || flatUsesYmm k)
    (fun _ _ ts body k => tysHasYmm ts || flatUsesYmm body || flatUsesYmm k)
    (fun _ t e => flatUsesYmm t || flatUsesYmm e)
    (fun {ts} _ _ => tysHasYmm ts)
    (fun _ => tysHasYmm rs)
    (fun _ {as} _ => tysHasYmm as)
    false
    (fun {sig} bodies k => sig.any tysHasYmm || flatBlocksUsesYmm bodies || flatUsesYmm k)
termination_by structural tf

def flatBlocksUsesYmm {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb false
    fun {ts} {_} b bs => tysHasYmm ts || flatUsesYmm b || flatBlocksUsesYmm bs
termination_by structural tb
end

def flatFnUsesYmm {R V C : Type} (h : Hints R V C) (f : TFlatFn) : Bool :=
  hintsUsesYmm h || tysHasYmm f.as || tysHasYmm f.rs || flatUsesYmm f.body

set_option backward.match.sparseCases true in
mutual
/-- First-order register-allocation lowering over `TFlat rs`, maintaining lexical
`(vDepth, vEnv, lEnv)` decoupled from sequential counters `(nv, nl, ip)`. -/
def lowerFlatExpr (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (tf : TFlat rs) (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat)
    (nv nl ip : Nat) (st : SymState I) (ft : Option Nat)
    (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  TFlat.casesOn (motive_1 := fun _ => Res I) tf
    (fun {ts} op k =>
      Option.casesOn (stepPre I h ip st) (.error "let: pre") fun p =>
        let mc := p.1; let st1 := p.2
        let op' := flatOp vDepth vEnv op
        let vd' := vDepth + ts.length
        let ve' := insertVLevels ts.length vDepth nv vEnv
        let df := deferJnzNextFlat I h fn vd' ve' nv nl ip st1 op' k ||
          deferLeaNextFlat I h vd' ve' nv ip st1 op' k ||
          deferExtraNextFlat I h fn vd' ve' lEnv nv nl ip st1 op' k
        Option.casesOn (lowerOp I h nv ip st1 op' df (h.mulHiIps.getD ip false))
          (.error "let: op") fun p2 =>
            prepend (mc ++ p2.1)
              (lowerFlatExpr I h E fn k vd' ve' lEnv (nv + ts.length) nl (ip + 1) p2.2 ft fwd
                fwdTgts tables usesYmm spCur))
    (fun sym k =>
      Option.casesOn (stepPre I h ip st) (.error "roAddr: pre") fun p =>
        Option.casesOn (lowerRoAddr I h nv p.2 sym) (.error "roAddr: target/dst") fun p2 =>
          prepend (p.1 ++ p2.1)
            (lowerFlatExpr I h E fn k (vDepth + 1) (vEnv.insert vDepth nv) lEnv (nv + 1) nl (ip + 1)
              p2.2 ft fwd fwdTgts tables usesYmm spCur))
    (fun sym k =>
      Option.casesOn (stepPre I h ip st) (.error "fnAddr: pre") fun p =>
        Option.casesOn (lowerFnAddr I h nv p.2 sym) (.error "fnAddr: target/dst") fun p2 =>
          prepend (p.1 ++ p2.1)
            (lowerFlatExpr I h E fn k (vDepth + 1) (vEnv.insert vDepth nv) lEnv (nv + 1) nl (ip + 1)
              p2.2 ft fwd fwdTgts tables usesYmm spCur))
    (fun t a k =>
      Option.casesOn (stepPre I h ip st) (.error "load: pre") fun p =>
        let mc := p.1; let st1 := p.2
        let a' := flatArg vDepth vEnv a
        let vd' := vDepth + 1
        let ve' := vEnv.insert vDepth nv
        Option.casesOn
          (lowerLoad I h nv ip st1 t a' (loadSextNextFlat I h vd' ve' lEnv nv ip st1 t a' k))
          (.error "load: dst/addr") fun p2 =>
            prepend (mc ++ p2.1)
              (lowerFlatExpr I h E fn k vd' ve' lEnv (nv + 1) nl (ip + 1) p2.2 ft fwd fwdTgts
                tables usesYmm spCur))
    (fun {t} v a k =>
      Option.casesOn (stepPre I h ip st) (.error "store: pre") fun p =>
        let v' := flatArg vDepth vEnv v
        let a' := flatArg vDepth vEnv a
        Option.casesOn (lowerStore I p.2 (h.variant.getD ip .default) t v' a')
          (.error "store: op/addr") fun p2 =>
            prepend (p.1 ++ p2.1)
              (lowerFlatExpr I h E fn k vDepth vEnv lEnv nv nl (ip + 1) p2.2 ft fwd fwdTgts
                tables usesYmm spCur))
    (fun f {as} bs args k _ =>
      Option.casesOn (stepPre I h ip st) (.error "call: pre") fun p =>
        let mc := p.1; let st1 := p.2
        if !calleeAllowed E f as bs then .error "call: callee"
        else Option.casesOn (I.assignArgs as) (.error "call: abi") fun argLocs =>
          Option.casesOn (I.assignRets bs) (.error "call: abi") fun retLocs =>
            let args' := flatArgs vDepth vEnv args
            Option.casesOn (abiTargets I args' argLocs) (.error "call: imm") fun tgts =>
              Option.casesOn (shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false))
                (.error "call: shuffle") fun p2 =>
                  let sc := p2.1; let st2 := p2.2
                  Option.casesOn (bindAbiParams I retLocs nv (afterCallState I h.saved st2))
                    (.error "call: ret bind") fun st4 =>
                      let vd' := vDepth + bs.length
                      let ve' := insertVLevels bs.length vDepth nv vEnv
                      prepend (mc ++ sc ++
                          canonAbiCode I argLocs
                            (abiSkips I st2.regs st2.zeroExt32 args' argLocs) ++
                          I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                          I.frame.call f)
                        (lowerFlatExpr I h E fn k vd' ve' lEnv (nv + bs.length) nl (ip + 1) st4 ft
                          fwd fwdTgts tables usesYmm spCur))
    (fun tbl {as} bs idx args k =>
      Option.casesOn (stepPre I h ip st) (.error "callTable: pre") fun p =>
        let mc := p.1; let st1 := p.2
        Option.casesOn I.frame.callIdxReg? (.error "callTable: target") fun idxReg =>
          if !(I.isLegalTy i32 && tables.any (CallTable.beq tbl) &&
              tbl.targets.all (fun f => calleeAllowed E f as bs)) then
            .error "callTable: table"
          else
            let idx' := flatArg vDepth vEnv idx
            let args' := flatArgs vDepth vEnv args
            Option.casesOn (I.assignArgs as) (.error "callTable: abi") fun argLocs =>
              Option.casesOn (I.assignRets bs) (.error "callTable: abi") fun retLocs =>
                Option.casesOn (toSymArg I i32 idx') (.error "callTable: abi") fun idxSa =>
                  Option.casesOn (abiTargets I args' argLocs) (.error "callTable: imm") fun tgts =>
                    Option.casesOn
                      (shuffle I h.nslots h.saved st1 ((idxSa, .gpr idxReg) :: tgts)
                        (h.deadFlags.getD ip false))
                      (.error "callTable: shuffle") fun p2 =>
                        let sc := p2.1; let st2 := p2.2
                        Option.casesOn (bindAbiParams I retLocs nv (afterCallState I h.saved st2))
                          (.error "callTable: ret bind") fun st4 =>
                            let vd' := vDepth + bs.length
                            let ve' := insertVLevels bs.length vDepth nv vEnv
                            let idxCanon :=
                              if abiHeld I st2.regs st2.zeroExt32 i32 idxReg idxSa then []
                              else (I.frame.canonAbi i32 idxReg).1
                            prepend (mc ++ sc ++
                                canonAbiCode I argLocs
                                  (abiSkips I st2.regs st2.zeroExt32 args' argLocs) ++
                                idxCanon ++ I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                                I.frame.callTable tbl.name idxReg)
                              (lowerFlatExpr I h E fn k vd' ve' lEnv (nv + bs.length) nl (ip + 1)
                                st4 ft fwd fwdTgts tables usesYmm spCur))
    (fun fnArg {_} bs args k =>
      Option.casesOn (stepPre I h ip st) (.error "callInd: pre") fun p =>
        let fn' := flatArg vDepth vEnv fnArg
        let args' := flatArgs vDepth vEnv args
        Except.casesOn (lowerCallIndStep (bs := bs) I h E nv ip p.2 fn' args' usesYmm)
          Except.error fun p2 =>
            let vd' := vDepth + bs.length
            let ve' := insertVLevels bs.length vDepth nv vEnv
            prepend (p.1 ++ p2.1)
              (lowerFlatExpr I h E fn k vd' ve' lEnv (nv + bs.length) nl (ip + 1) p2.2 ft
                fwd fwdTgts tables usesYmm spCur))
    (fun size align ts body k =>
      Option.casesOn (stepPre I h ip st) (.error "stackalloc: pre") fun p =>
        let mc := p.1; let st1 := p.2
        Option.casesOn I.frame.spOff? (.error "stackalloc: target") fun spOffFn =>
          if !(E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64) then
            .error "stackalloc: ok"
          else
            let relOff := stackAlignUp spCur align
            let spNext := relOff + size
            if !Nat.ble spNext h.allocBytes then .error "stackalloc: bounds"
            else Option.casesOn (h.dest.find? nv) (.error "stackalloc: dst") fun loc =>
              Loc.casesOn loc
                (fun rd =>
                  if !(isAllocGpr I h.saved rd && !(I.frame.scratch.contains rd) &&
                      rd != I.frame.sp) then .error "stackalloc: dst"
                  else
                    let exitLbl := nl
                    Option.casesOn (h.entry.find? exitLbl) (.error "stackalloc: entry") fun en =>
                      if !entryScopeOk nv en then .error "stackalloc: scope"
                      else
                        let stBody : SymState I :=
                          { st1 with
                            regs := (.var nv, .gpr rd) ::
                              killRegs I (rd :: I.frame.scratch) [] FlagMask.none st1.regs
                            memDefs := .empty
                            zeroExt32 := killZeroExt (rd :: I.frame.scratch) st1.zeroExt32
                            flags := none, scrConsts := [], scrAddr := none }
                        Except.casesOn
                          (lowerFlatExpr I h E fn body (vDepth + 1) (vEnv.insert vDepth nv)
                            [exitLbl] (nv + 1) (nl + 1) (ip + 1) stBody (some exitLbl)
                            .empty .empty tables usesYmm spNext)
                          Except.error fun rb =>
                            let cb := rb.1; let nv1 := rb.2.1
                            let nl1 := rb.2.2.1; let ip1 := rb.2.2.2
                            Option.casesOn
                              (buildEntryBaseZ I h.nslots st1.vecWidths en.live en.liveZ
                                { regs := [], slots := .empty, defs := st1.defs,
                                  vecWidths := st1.vecWidths })
                              (.error "stackalloc: live") fun baseSt =>
                                Option.casesOn
                                  (bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv1 baseSt)
                                  (.error "stackalloc: plocs") fun initSt =>
                                    let ptrOff :=
                                      if h.allocBytes == 0 then 0
                                      else 8 * h.slabBaseSlot + relOff
                                    let vd' := vDepth + ts.length
                                    let ve' := insertVLevels ts.length vDepth nv1 vEnv
                                    prepend (mc ++ spOffFn rd ptrOff ++ cb ++
                                        [I.frame.label (lname fn exitLbl)])
                                      (lowerFlatExpr I h E fn k vd' ve' lEnv (nv1 + ts.length) nl1
                                        ip1 initSt ft fwd fwdTgts tables usesYmm spCur))
                (fun _ => .error "stackalloc: dst") (fun _ => .error "stackalloc: dst")
                (fun _ _ => .error "stackalloc: dst"))
    (fun c t e =>
      Arg.casesOn c
        (fun cx =>
          Option.casesOn (stepPre I h ip st) (.error "jnz: pre") fun p =>
            let mc := p.1; let st1 := p.2
            let cx' := flatVar vDepth vEnv cx
            Option.casesOn (findJnzCond I h.nslots st1 cx') (.error "jnz: cond") fun cond =>
              Option.casesOn (ccmpStart?Flat I h nv nl ip st1 cond vDepth vEnv lEnv t e)
                (Option.casesOn
                  (jnzSetupFlat I h fn nl (jnzIpTFlat nv nl ip t e) (ip + 1) st1
                    vDepth vEnv lEnv t e ft cond fwd)
                  (.error "jnz: setup") fun ps =>
                    let inv := ps.1; let tgt? := ps.2.1
                    let br := ps.2.2.1; let stBr := ps.2.2.2
                    let ftT := match tgt? with | some j => some (tgtLab fwd j) | none => ft
                    let ftF := match tgt? with | some _ => ft | none => none
                    Except.casesOn
                      (lowerFlatExpr I h E fn e vDepth vEnv lEnv nv (nl + 1) (ip + 1) stBr
                        (if inv then ftT else ftF) fwd fwdTgts tables usesYmm spCur)
                      Except.error fun re =>
                        let ce := re.1; let nv1 := re.2.1
                        let nl1 := re.2.2.1; let ip1 := re.2.2.2
                        Except.casesOn
                          (lowerFlatExpr I h E fn t vDepth vEnv lEnv nv1 nl1 ip1 stBr
                            (if inv then ftF else ftT) fwd fwdTgts tables usesYmm spCur)
                          Except.error fun rt =>
                            let ct := rt.1; let nv2 := rt.2.1
                            let nl2 := rt.2.2.1; let ip2 := rt.2.2.2
                            prepend mc (if inv then
                              finishJnzBranchFlat I fn lEnv nl tgt? e br ct ce nv2 nl2 ip2
                            else
                              finishJnzBranchFlat I fn lEnv nl tgt? t br ce ct nv2 nl2 ip2))
                (fun pc =>
                  let c0 := pc.1; let st0 := pc.2.1; let br0 := pc.2.2.1
                  let targetJ := pc.2.2.2.1; let wantTrue := pc.2.2.2.2.1
                  let ipRest := pc.2.2.2.2.2.1; let ipEx0 := pc.2.2.2.2.2.2
                  prepend (mc ++ c0)
                    (if wantTrue then
                      lowerCcmpChainFlat I h E fn e vDepth vEnv lEnv nv (nl + 1) ipRest st0 br0
                        targetJ ipEx0 ft fwd fwdTgts tables usesYmm spCur
                     else
                      lowerCcmpChainFlat I h E fn t vDepth vEnv lEnv nv (nl + 1) ipRest st0 br0
                        targetJ ipEx0 ft fwd fwdTgts tables usesYmm spCur)))
        (fun b =>
          Option.casesOn (stepPre I h ip st) (.error "jnz: pre") fun p =>
            prepend p.1 (if b then
              lowerFlatExpr I h E fn t vDepth vEnv lEnv nv nl (ip + 1) p.2 ft fwd fwdTgts
                tables usesYmm spCur
            else
              lowerFlatExpr I h E fn e vDepth vEnv lEnv nv nl (ip + 1) p.2 ft fwd fwdTgts
                tables usesYmm spCur)))
    (fun {_} j args =>
      let jLvl := flatLabel lEnv j
      match stepPre I h ip st, h.entry.find? jLvl with
      | some (mc, st1), some en =>
        let args' := flatArgs vDepth vEnv args
        match jumpTargets I args' en.ploc with
        | none => .error "jump: arity"
        | some argTgts =>
          let tgts := en.live ++ argTgts
          if !(tgts.all fun (_, loc) => jumpLocOk I h.nslots loc) then .error "jump: loc"
          else match shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
            | none => .error "jump: shuffle"
            | some (sc, st2) =>
              if !entryZOk I st2 en argTgts then .error "jump: zext"
              else
                let jt := tgtLab fwd jLvl
                .ok (mc ++ sc ++ (if ft == some jt then [] else I.gpr.jmp (lname fn jt)),
                     nv, nl, ip + 1)
      | _, _ => .error "jump: pre/entry")
    (fun vs =>
      match stepPre I h ip st, I.assignRets rs with
      | some (mc, st1), some retLocs =>
        lowerTail I h E st1 mc I.frame.ret (flatArgs vDepth vEnv vs) retLocs nv nl ip tables
          usesYmm
      | _, _ => .error "ret: pre/abi")
    (fun f {as} args =>
      match stepPre I h ip st, I.assignArgs as with
      | some (mc, st1), some argLocs =>
        if !E.exits.contains f then .error "exit: target"
        else lowerTail I h E st1 mc (I.frame.exitJmp f) (flatArgs vDepth vEnv args) argLocs nv nl
          ip tables usesYmm
      | _, _ => .error "exit: pre/abi")
    (.ok ([], nv, nl, ip + 1))
    (fun {sig} bodies k =>
      let lEnv' := pushLLevels sig nl lEnv
      let (fwd', tgts') :=
        findGroupFwdsFlat I h st vDepth vEnv lEnv' bodies k nv nl ip fwd fwdTgts
      let ftK := firstNonFwdFlat fwd' bodies nl ft
      Except.casesOn
        (lowerFlatExpr I h E fn k vDepth vEnv lEnv' nv (nl + sig.length) ip st
          ftK fwd' tgts' tables usesYmm spCur)
        Except.error fun rk =>
          prepend rk.1
            (lowerFlatBlocks I h E fn bodies nl vDepth vEnv lEnv' rk.2.1 rk.2.2.1 rk.2.2.2
              st.defs st.vecWidths ft fwd' tgts' tables usesYmm spCur))
termination_by structural tf

/-- Mutual companion to `lowerFlatExpr` over `TBlocks rs sig`. -/
def lowerFlatBlocks (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    {sig : List (List Ty)} (bs : TBlocks rs sig) (lid vDepth : Nat) (vEnv : Trie Nat)
    (lEnv : List Nat) (nv nl ip : Nat) (defs : Trie DefFact) (vw : Trie SlotWidth)
    (ft : Option Nat) (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  TBlocks.casesOn (motive_2 := fun _ _ => Res I) bs (.ok ([], nv, nl, ip))
    fun {ts} {_} b bs =>
      Option.casesOn (fwd.find? lid)
        (Option.casesOn (h.entry.find? lid) (.error "block: entry") fun en =>
          if !entryScopeOk nv en then .error "block: scope"
          else Option.casesOn
            (buildEntryBaseZ I h.nslots vw en.live en.liveZ
              { regs := [], slots := .empty, defs := defs, vecWidths := vw })
            (.error "block: live") fun baseSt =>
              Option.casesOn (bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt)
                (.error "block: plocs") fun initSt =>
                  let ftB := firstNonFwdFlat fwd bs (lid + 1) ft
                  let vd' := vDepth + ts.length
                  let ve' := insertVLevels ts.length vDepth nv vEnv
                  Except.casesOn
                    (lowerFlatExpr I h E fn b vd' ve' lEnv (nv + ts.length) nl ip initSt ftB
                      fwd fwdTgts tables usesYmm spCur)
                    Except.error fun rb =>
                      prepend (I.frame.label (lname fn lid) :: rb.1)
                        (lowerFlatBlocks I h E fn bs (lid + 1) vDepth vEnv lEnv
                          rb.2.1 rb.2.2.1 rb.2.2.2 defs vw ft fwd fwdTgts tables usesYmm spCur))
        (fun fwdTgt =>
          Option.casesOn (blockTrampoline?Flat I h defs vw lid vDepth vEnv lEnv nv ip ts b)
            (.error "block: fwd") fun j' =>
              if !(Nat.beq (tgtLab fwd j') fwdTgt && (fwd.find? fwdTgt).isNone) then
                .error "block: fwd"
              else lowerFlatBlocks I h E fn bs (lid + 1) vDepth vEnv lEnv
                (nv + ts.length) nl (ip + 1) defs vw ft fwd fwdTgts tables usesYmm spCur)
termination_by structural bs

def lowerCcmpChainFlat (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (tf : TFlat rs) (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat)
    (nv nl ip : Nat) (st : SymState I) (brCond : I.Cond) (targetJ ipExtra : Nat)
    (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  let err : Res I := .error "ccmp: step"
  TFlat.casesOn (motive_1 := fun _ => Res I) tf
    (fun {ts} op k =>
      List.casesOn (motive := fun s => Op K s → Res I) ts (fun _ => err)
        (fun t rest op =>
          Ty.casesOn (motive := fun u => Op K (u :: rest) → Res I) t
            (fun op =>
              List.casesOn (motive := fun s => Op K (.bool :: s) → Res I) rest
                (fun op =>
                  let op' := flatOp vDepth vEnv op
                  let vd' := vDepth + 1
                  let ve' := vEnv.insert vDepth nv
                  Option.casesOn (ccmpAsCmp? op'.code op'.args) err fun sc =>
                    if !(h.deferJnz.getD ip false && preEmpty h ip) then err
                    else lowerCcmpJnzFlat I h E fn k vd' ve' lEnv (nv + 1) nl (ip + 1) st
                      brCond targetJ ipExtra ft fwd fwdTgts nv sc.2.1 sc.2.2.1 sc.2.2.2
                      tables usesYmm spCur)
                (fun _ _ _ => err) op)
            (fun _ _ => err) (fun _ _ => err) (fun _ _ _ => err) op)
        op)
    (fun _ _ => err) (fun _ _ => err) (fun _ _ _ => err) (fun {_} _ _ _ => err)
    (fun _ {_} _ _ _ _ => err) (fun _ {_} _ _ _ _ => err) (fun _ {_} _ _ _ => err)
    (fun _ _ _ _ _ => err)
    (fun c t eArm =>
      Arg.casesOn c
        (fun cx =>
          if !preEmpty h ip then err
          else
            let cx' := flatVar vDepth vEnv cx
            Option.casesOn (st.defs.find? cx') err fun df =>
              DefFact.casesOn df
                (fun _ _ => err) (fun _ _ _ => err) (fun _ _ _ _ => err) (fun _ => err)
                (fun _ _ _ => err) (fun _ _ _ => err) (fun _ _ _ _ => err) (fun _ _ _ _ => err)
                (fun _ _ _ => err) (fun _ _ _ => err) (fun _ _ _ => err)
                (fun co w y =>
                  Option.casesOn
                    (ccmpPickArms?Flat I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w)
                      vDepth vEnv lEnv t eArm)
                    err fun p =>
                      let nl1 := nl + 1; let ipEx' := ipExtra + p.2.2.2.2.2.2
                      prepend p.1 (if p.2.2.2.2.1 then
                        if ccmpCanStep?Flat I h nv nl1 p.2.2.2.2.2.1 p.2.1 targetJ p.2.2.1 false
                            vDepth vEnv lEnv eArm then
                          lowerCcmpChainFlat I h E fn eArm vDepth vEnv lEnv nv nl1 p.2.2.2.2.2.1
                            p.2.1 p.2.2.1 targetJ ipEx' ft fwd fwdTgts tables usesYmm spCur
                        else Option.casesOn
                          (ccmpTailJcc?Flat I h fn nv nl1 p.2.2.2.2.2.1 ipEx' p.2.1 p.2.2.1 targetJ
                            ft fwd vDepth vEnv lEnv eArm)
                          (finishCcmpTail I fn p.2.2.1 targetJ fwd ipEx'
                            (lowerFlatExpr I h E fn eArm vDepth vEnv lEnv nv nl1 p.2.2.2.2.2.1 p.2.1
                              ft fwd fwdTgts tables usesYmm spCur))
                          Except.ok
                      else
                        if ccmpCanStep?Flat I h nv nl1 p.2.2.2.2.2.1 p.2.1 targetJ p.2.2.1 false
                            vDepth vEnv lEnv t then
                          lowerCcmpChainFlat I h E fn t vDepth vEnv lEnv nv nl1 p.2.2.2.2.2.1
                            p.2.1 p.2.2.1 targetJ ipEx' ft fwd fwdTgts tables usesYmm spCur
                        else Option.casesOn
                          (ccmpTailJcc?Flat I h fn nv nl1 p.2.2.2.2.2.1 ipEx' p.2.1 p.2.2.1 targetJ
                            ft fwd vDepth vEnv lEnv t)
                          (finishCcmpTail I fn p.2.2.1 targetJ fwd ipEx'
                            (lowerFlatExpr I h E fn t vDepth vEnv lEnv nv nl1 p.2.2.2.2.2.1 p.2.1
                              ft fwd fwdTgts tables usesYmm spCur))
                          Except.ok))
                (fun _ _ _ _ => err) (fun _ _ _ => err) (fun _ _ _ _ => err) (fun _ _ => err)
                (fun _ _ _ => err) (fun _ _ _ => err) (fun _ _ => err) (fun _ _ => err)
                (fun _ _ _ _ _ => err))
        (fun _ => err))
    (fun {_} _ _ => err) (fun _ => err) (fun _ {_} _ => err) err (fun {_} _ _ => err)
termination_by structural tf

def lowerCcmpJnzFlat (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (tf : TFlat rs) (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat)
    (nv nl ipJnz : Nat) (st : SymState I) (brCond : I.Cond) (targetJ ipExtra : Nat)
    (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (reqCx : Nat) (co : CmpOp) {w : Nat} (a b : Arg VNat (.bits w))
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  let err : Res I := .error "ccmp: step"
  TFlat.casesOn (motive_1 := fun _ => Res I) tf
    (fun {_} _ _ => err) (fun _ _ => err) (fun _ _ => err) (fun _ _ _ => err)
    (fun {_} _ _ _ => err) (fun _ {_} _ _ _ _ => err) (fun _ {_} _ _ _ _ => err)
    (fun _ {_} _ _ _ => err) (fun _ _ _ _ _ => err)
    (fun c t eArm =>
      Arg.casesOn c
        (fun cx =>
          if !(Nat.beq (flatVar vDepth vEnv cx) reqCx && preEmpty h ipJnz) then err
          else Option.casesOn
            (ccmpPickArms?Flat I h nv nl ipJnz st targetJ brCond co a b vDepth vEnv lEnv t eArm)
            err fun p =>
              let nl1 := nl + 1; let ipEx' := ipExtra + p.2.2.2.2.2.2
              prepend p.1 (if p.2.2.2.2.1 then
                if ccmpCanStep?Flat I h nv nl1 p.2.2.2.2.2.1 p.2.1 targetJ p.2.2.1 false
                    vDepth vEnv lEnv eArm then
                  lowerCcmpChainFlat I h E fn eArm vDepth vEnv lEnv nv nl1 p.2.2.2.2.2.1 p.2.1
                    p.2.2.1 targetJ ipEx' ft fwd fwdTgts tables usesYmm spCur
                else Option.casesOn
                  (ccmpTailJcc?Flat I h fn nv nl1 p.2.2.2.2.2.1 ipEx' p.2.1 p.2.2.1 targetJ ft fwd
                    vDepth vEnv lEnv eArm)
                  (finishCcmpTail I fn p.2.2.1 targetJ fwd ipEx'
                    (lowerFlatExpr I h E fn eArm vDepth vEnv lEnv nv nl1 p.2.2.2.2.2.1 p.2.1 ft fwd
                      fwdTgts tables usesYmm spCur))
                  Except.ok
              else
                if ccmpCanStep?Flat I h nv nl1 p.2.2.2.2.2.1 p.2.1 targetJ p.2.2.1 false
                    vDepth vEnv lEnv t then
                  lowerCcmpChainFlat I h E fn t vDepth vEnv lEnv nv nl1 p.2.2.2.2.2.1 p.2.1
                    p.2.2.1 targetJ ipEx' ft fwd fwdTgts tables usesYmm spCur
                else Option.casesOn
                  (ccmpTailJcc?Flat I h fn nv nl1 p.2.2.2.2.2.1 ipEx' p.2.1 p.2.2.1 targetJ ft fwd
                    vDepth vEnv lEnv t)
                  (finishCcmpTail I fn p.2.2.1 targetJ fwd ipEx'
                    (lowerFlatExpr I h E fn t vDepth vEnv lEnv nv nl1 p.2.2.2.2.2.1 p.2.1 ft fwd
                      fwdTgts tables usesYmm spCur))
                  Except.ok))
        (fun _ => err))
    (fun {_} _ _ => err) (fun _ => err) (fun _ {_} _ => err) err (fun {_} _ _ => err)
termination_by structural tf
end

/-- Table-aware direct `TFlatFn` entry point for `Rega` lowering,
matching `Rega.lowerFn ... tables`. -/
def lowerFlatFnTables (I : Isa) (h : I.Hints) (E : Ext) (f : TFlatFn)
    (tables : List CallTable) : Except String (List I.Directive) :=
  if !(listNodup h.saved && h.saved.all (I.frame.calleeSaved.contains ·)) then .error "fn: saved"
  else Option.casesOn (I.assignArgs f.as) (.error "fn: abi") fun argLocs =>
    Option.casesOn (I.assignRets f.rs) (.error "fn: abi") fun _ =>
      Option.casesOn
        (bindAbiParams I argLocs 0
          { regs := [], slots := .empty, defs := .empty, vecWidths := .empty })
        (.error "fn: abi bind") fun st0 =>
          let vEnv0 := insertVLevels f.as.length 0 0 .empty
          match lowerFlatExpr I h E f.name f.body f.as.length vEnv0 [] f.as.length 0 0 st0 none
              .empty .empty tables (flatFnUsesYmm h f) with
          | .ok (c, _, _, _) =>
            .ok (I.frame.label f.name :: (fnPrologueSave I h E tables ++ c))
          | .error e => .error e

/-- Direct `TFlatFn` entry point for `Rega` lowering, matching `Rega.lowerFn`. -/
def lowerFlatFn (I : Isa) (h : I.Hints) (E : Ext) (f : TFlatFn) :
    Except String (List I.Directive) :=
  lowerFlatFnTables I h E f []

/-! ## Stack-Argument-Aware `TFlat` Lowering (`IC-5`) -/

mutual
/-- Stack-argument-aware `lowerFlatExpr` matching `Rega.lowerExprStack`. -/
def lowerFlatExprStack (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (tf : TFlat rs) (vDepth : Nat) (vEnv : Trie Nat) (lEnv : List Nat)
    (nv nl ip : Nat) (st : SymState I) (ft : Option Nat)
    (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0)
    (k_in : Nat := 0) : Res I :=
  let h' := h.toLocalHints
  TFlat.casesOn (motive_1 := fun _ => Res I) tf
    (fun {ts} op k =>
      Option.casesOn (stepPre I h' ip st) (.error "let: pre") fun p =>
        let mc := p.1; let st1 := p.2
        let op' := flatOp vDepth vEnv op
        let vd' := vDepth + ts.length
        let ve' := insertVLevels ts.length vDepth nv vEnv
        let df := deferJnzNextFlat I h' fn vd' ve' nv nl ip st1 op' k ||
          deferLeaNextFlat I h' vd' ve' nv ip st1 op' k ||
          deferExtraNextFlat I h' fn vd' ve' lEnv nv nl ip st1 op' k
        Option.casesOn (lowerOp I h' nv ip st1 op' df (h'.mulHiIps.getD ip false))
          (.error "let: op") fun p2 =>
            prepend (mc ++ p2.1)
              (lowerFlatExprStack I h E fn k vd' ve' lEnv (nv + ts.length) nl (ip + 1) p2.2 ft fwd
                fwdTgts tables usesYmm spCur k_in))
    (fun sym k =>
      Option.casesOn (stepPre I h' ip st) (.error "roAddr: pre") fun p =>
        Option.casesOn (lowerRoAddr I h' nv p.2 sym) (.error "roAddr: target/dst") fun p2 =>
          prepend (p.1 ++ p2.1)
            (lowerFlatExprStack I h E fn k (vDepth + 1) (vEnv.insert vDepth nv) lEnv (nv + 1) nl
              (ip + 1) p2.2 ft fwd fwdTgts tables usesYmm spCur k_in))
    (fun _ _ => .error "fnAddr: unsupported")
    (fun t a k =>
      Option.casesOn (stepPre I h' ip st) (.error "load: pre") fun p =>
        let mc := p.1; let st1 := p.2
        let a' := flatArg vDepth vEnv a
        let vd' := vDepth + 1
        let ve' := vEnv.insert vDepth nv
        Option.casesOn
          (lowerLoad I h' nv ip st1 t a' (loadSextNextFlat I h' vd' ve' lEnv nv ip st1 t a' k))
          (.error "load: dst/addr") fun p2 =>
            prepend (mc ++ p2.1)
              (lowerFlatExprStack I h E fn k vd' ve' lEnv (nv + 1) nl (ip + 1) p2.2 ft fwd fwdTgts
                tables usesYmm spCur k_in))
    (fun {t} v a k =>
      Option.casesOn (stepPre I h' ip st) (.error "store: pre") fun p =>
        let v' := flatArg vDepth vEnv v
        let a' := flatArg vDepth vEnv a
        Option.casesOn (lowerStore I p.2 (h'.variant.getD ip .default) t v' a')
          (.error "store: op/addr") fun p2 =>
            prepend (p.1 ++ p2.1)
              (lowerFlatExprStack I h E fn k vDepth vEnv lEnv nv nl (ip + 1) p2.2 ft fwd fwdTgts
                tables usesYmm spCur k_in))
    (fun f {as} bs args k _ =>
      Option.casesOn (stepPre I h' ip st) (.error "call: pre") fun p =>
        let mc := p.1; let st1 := p.2
        let kOut := I.stackArgCount as
        if !(calleeAllowed E f as bs && Nat.ble kOut h.outSlots) then .error "call: callee/outSlots"
        else Option.casesOn (I.assignArgsStack as) (.error "call: abi") fun argLocs =>
          Option.casesOn (I.assignRets bs) (.error "call: abi") fun retLocs =>
            let args' := flatArgs vDepth vEnv args
            Option.casesOn (abiTargetsStack I args' argLocs) (.error "call: imm") fun tgts =>
              Option.casesOn (shuffle I h'.nslots h'.saved st1 tgts (h'.deadFlags.getD ip false))
                (.error "call: shuffle") fun p2 =>
                  let sc := p2.1; let st2 := p2.2
                  Option.casesOn
                    (bindAbiParams I retLocs nv (afterCallStateStack I h.saved kOut st2))
                    (.error "call: ret bind") fun st4 =>
                      let vd' := vDepth + bs.length
                      let ve' := insertVLevels bs.length vDepth nv vEnv
                      prepend (mc ++ sc ++
                          canonAbiCodeStack I argLocs
                            (abiSkipsStack I st2.regs st2.zeroExt32 args' argLocs) ++
                          I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                          I.frame.call f)
                        (lowerFlatExprStack I h E fn k vd' ve' lEnv (nv + bs.length) nl (ip + 1)
                          st4 ft fwd fwdTgts tables usesYmm spCur k_in))
    (fun tbl {as} bs idx args k =>
      Option.casesOn (stepPre I h' ip st) (.error "callTable: pre") fun p =>
        let mc := p.1; let st1 := p.2
        Option.casesOn I.frame.callIdxReg? (.error "callTable: target") fun idxReg =>
          let kOut := I.stackArgCount as
          if !(I.isLegalTy i32 && tables.any (CallTable.beq tbl) &&
              tbl.targets.all (fun f => calleeAllowed E f as bs) &&
              Nat.ble kOut h.outSlots) then
            .error "callTable: table/outSlots"
          else
            let idx' := flatArg vDepth vEnv idx
            let args' := flatArgs vDepth vEnv args
            Option.casesOn (I.assignArgsStack as) (.error "callTable: abi") fun argLocs =>
              Option.casesOn (I.assignRets bs) (.error "callTable: abi") fun retLocs =>
                Option.casesOn (toSymArg I i32 idx') (.error "callTable: abi") fun idxSa =>
                  Option.casesOn (abiTargetsStack I args' argLocs) (.error "callTable: imm")
                    fun tgts =>
                      Option.casesOn
                        (shuffle I h'.nslots h'.saved st1 ((idxSa, .gpr idxReg) :: tgts)
                          (h'.deadFlags.getD ip false))
                        (.error "callTable: shuffle") fun p2 =>
                          let sc := p2.1; let st2 := p2.2
                          Option.casesOn
                            (bindAbiParams I retLocs nv (afterCallStateStack I h.saved kOut st2))
                            (.error "callTable: ret bind") fun st4 =>
                              let vd' := vDepth + bs.length
                              let ve' := insertVLevels bs.length vDepth nv vEnv
                              let idxCanon :=
                                if abiHeld I st2.regs st2.zeroExt32 i32 idxReg idxSa then []
                                else (I.frame.canonAbi i32 idxReg).1
                              prepend (mc ++ sc ++
                                  canonAbiCodeStack I argLocs
                                    (abiSkipsStack I st2.regs st2.zeroExt32 args' argLocs) ++
                                  idxCanon ++ I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                                  I.frame.callTable tbl.name idxReg)
                                (lowerFlatExprStack I h E fn k vd' ve' lEnv (nv + bs.length) nl
                                  (ip + 1) st4 ft fwd fwdTgts tables usesYmm spCur k_in))
    (fun _ {_} _ _ _ => .error "callInd: unsupported")
    (fun size align ts body k =>
      Option.casesOn (stepPre I h' ip st) (.error "stackalloc: pre") fun p =>
        let mc := p.1; let st1 := p.2
        Option.casesOn I.frame.spOff? (.error "stackalloc: target") fun spOffFn =>
          if !(E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64) then
            .error "stackalloc: ok"
          else
            let relOff := stackAlignUp spCur align
            let spNext := relOff + size
            if !Nat.ble spNext h'.allocBytes then .error "stackalloc: bounds"
            else Option.casesOn (h'.dest.find? nv) (.error "stackalloc: dst") fun loc =>
              Loc.casesOn loc
                (fun rd =>
                  if !(isAllocGpr I h'.saved rd && !(I.frame.scratch.contains rd) &&
                      rd != I.frame.sp) then .error "stackalloc: dst"
                  else
                    let exitLbl := nl
                    Option.casesOn (h'.entry.find? exitLbl) (.error "stackalloc: entry") fun en =>
                      if !entryScopeOk nv en then .error "stackalloc: scope"
                      else
                        let stBody : SymState I :=
                          { st1 with
                            regs := (.var nv, .gpr rd) ::
                              killRegs I (rd :: I.frame.scratch) [] FlagMask.none st1.regs
                            memDefs := .empty
                            zeroExt32 := killZeroExt (rd :: I.frame.scratch) st1.zeroExt32
                            flags := none, scrConsts := [], scrAddr := none }
                        Except.casesOn
                          (lowerFlatExprStack I h E fn body (vDepth + 1) (vEnv.insert vDepth nv)
                            [exitLbl] (nv + 1) (nl + 1) (ip + 1) stBody (some exitLbl)
                            .empty .empty tables usesYmm spNext k_in)
                          Except.error fun rb =>
                            let cb := rb.1; let nv1 := rb.2.1
                            let nl1 := rb.2.2.1; let ip1 := rb.2.2.2
                            Option.casesOn
                              (buildEntryBaseZ I h'.nslots st1.vecWidths en.live en.liveZ
                                { regs := [], slots := .empty, defs := st1.defs,
                                  vecWidths := st1.vecWidths })
                              (.error "stackalloc: live") fun baseSt =>
                                Option.casesOn
                                  (bindBlockParamsZ I h'.nslots ts en.ploc en.plocZ nv1 baseSt)
                                  (.error "stackalloc: plocs") fun initSt =>
                                    let ptrOff :=
                                      if h'.allocBytes == 0 then 0
                                      else 8 * h'.slabBaseSlot + relOff
                                    let vd' := vDepth + ts.length
                                    let ve' := insertVLevels ts.length vDepth nv1 vEnv
                                    prepend (mc ++ spOffFn rd ptrOff ++ cb ++
                                        [I.frame.label (lname fn exitLbl)])
                                      (lowerFlatExprStack I h E fn k vd' ve' lEnv (nv1 + ts.length)
                                        nl1 ip1 initSt ft fwd fwdTgts tables usesYmm spCur k_in))
                (fun _ => .error "stackalloc: dst") (fun _ => .error "stackalloc: dst")
                (fun _ _ => .error "stackalloc: dst"))
    (fun c t e =>
      Arg.casesOn c
        (fun cx =>
          Option.casesOn (stepPre I h' ip st) (.error "jnz: pre") fun p =>
            let mc := p.1; let st1 := p.2
            let cx' := flatVar vDepth vEnv cx
            Option.casesOn (findJnzCond I h'.nslots st1 cx') (.error "jnz: cond") fun cond =>
              Option.casesOn
                (jnzSetupFlat I h' fn nl (jnzIpTFlat nv nl ip t e) (ip + 1) st1
                  vDepth vEnv lEnv t e ft cond fwd)
                (.error "jnz: setup") fun ps =>
                  let inv := ps.1; let tgt? := ps.2.1
                  let br := ps.2.2.1; let stBr := ps.2.2.2
                  let ftT := Option.casesOn tgt? ft fun j => some (tgtLab fwd j)
                  let ftF := Option.casesOn tgt? none fun _ => ft
                  Except.casesOn
                    (lowerFlatExprStack I h E fn e vDepth vEnv lEnv nv (nl + 1) (ip + 1) stBr
                      (if inv then ftT else ftF) fwd fwdTgts tables usesYmm spCur k_in)
                    Except.error fun re =>
                      let ce := re.1; let nv1 := re.2.1
                      let nl1 := re.2.2.1; let ip1 := re.2.2.2
                      Except.casesOn
                        (lowerFlatExprStack I h E fn t vDepth vEnv lEnv nv1 nl1 ip1 stBr
                          (if inv then ftF else ftT) fwd fwdTgts tables usesYmm spCur k_in)
                        Except.error fun rt =>
                          let ct := rt.1; let nv2 := rt.2.1
                          let nl2 := rt.2.2.1; let ip2 := rt.2.2.2
                          prepend mc (if inv then
                            finishJnzBranchFlat I fn lEnv nl tgt? e br ct ce nv2 nl2 ip2
                          else
                            finishJnzBranchFlat I fn lEnv nl tgt? t br ce ct nv2 nl2 ip2))
        (fun b =>
          Option.casesOn (stepPre I h' ip st) (.error "jnz: pre") fun p =>
            prepend p.1 (if b then
              lowerFlatExprStack I h E fn t vDepth vEnv lEnv nv nl (ip + 1) p.2 ft fwd fwdTgts
                tables usesYmm spCur k_in
            else
              lowerFlatExprStack I h E fn e vDepth vEnv lEnv nv nl (ip + 1) p.2 ft fwd fwdTgts
                tables usesYmm spCur k_in)))
    (fun {_} j args =>
      let jLvl := flatLabel lEnv j
      Option.casesOn (stepPre I h' ip st) (.error "jump: pre/entry") fun p =>
        let mc := p.1; let st1 := p.2
        Option.casesOn (h'.entry.find? jLvl) (.error "jump: pre/entry") fun en =>
          let args' := flatArgs vDepth vEnv args
          Option.casesOn (jumpTargets I args' en.ploc) (.error "jump: arity") fun argTgts =>
            let tgts := en.live ++ argTgts
            if !(tgts.all fun (_, loc) => jumpLocOk I h'.nslots loc) then .error "jump: loc"
            else Option.casesOn (shuffle I h'.nslots h'.saved st1 tgts (h'.deadFlags.getD ip false))
              (.error "jump: shuffle") fun p2 =>
                if !entryZOk I p2.2 en argTgts then .error "jump: zext"
                else
                  let jt := tgtLab fwd jLvl
                  .ok (mc ++ p2.1 ++ (if ft == some jt then [] else I.gpr.jmp (lname fn jt)),
                       nv, nl, ip + 1))
    (fun vs =>
      Option.casesOn (stepPre I h' ip st) (.error "ret: pre/abi") fun p =>
        Option.casesOn (I.assignRets rs) (.error "ret: pre/abi") fun retLocs =>
          lowerTailStack I h E p.2 p.1 I.frame.ret (flatArgs vDepth vEnv vs) retLocs nv nl ip tables
            usesYmm k_in)
    (fun f {as} args =>
      Option.casesOn (stepPre I h' ip st) (.error "exit: pre/abi") fun p =>
        Option.casesOn (I.assignArgs as) (.error "exit: pre/abi") fun argLocs =>
          if !E.exits.contains f then .error "exit: target"
          else lowerTailStack I h E p.2 p.1 (I.frame.exitJmp f) (flatArgs vDepth vEnv args) argLocs
            nv nl ip tables usesYmm k_in)
    (.ok ([], nv, nl, ip + 1))
    (fun {sig} bodies k =>
      let lEnv' := pushLLevels sig nl lEnv
      let (fwd', tgts') :=
        findGroupFwdsFlat I h' st vDepth vEnv lEnv' bodies k nv nl ip fwd fwdTgts
      let ftK := firstNonFwdFlat fwd' bodies nl ft
      Except.casesOn
        (lowerFlatExprStack I h E fn k vDepth vEnv lEnv' nv (nl + sig.length) ip st
          ftK fwd' tgts' tables usesYmm spCur k_in)
        Except.error fun rk =>
          prepend rk.1
            (lowerFlatBlocksStack I h E fn bodies nl vDepth vEnv lEnv' rk.2.1 rk.2.2.1 rk.2.2.2
              st.defs st.vecWidths ft fwd' tgts' tables usesYmm spCur k_in))
termination_by structural tf

/-- Mutual companion to `lowerFlatExprStack` over `TBlocks rs sig`. -/
def lowerFlatBlocksStack (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    {sig : List (List Ty)} (bs : TBlocks rs sig) (lid vDepth : Nat) (vEnv : Trie Nat)
    (lEnv : List Nat) (nv nl ip : Nat) (defs : Trie DefFact) (vw : Trie SlotWidth)
    (ft : Option Nat) (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0)
    (k_in : Nat := 0) : Res I :=
  let h' := h.toLocalHints
  TBlocks.casesOn (motive_2 := fun _ _ => Res I) bs (.ok ([], nv, nl, ip))
    fun {ts} {_} b bs =>
      Option.casesOn (fwd.find? lid)
        (Option.casesOn (h'.entry.find? lid) (.error "block: entry") fun en =>
          if !entryScopeOk nv en then .error "block: scope"
          else Option.casesOn
            (buildEntryBaseZ I h'.nslots vw en.live en.liveZ
              { regs := [], slots := .empty, defs := defs, vecWidths := vw })
            (.error "block: live") fun baseSt =>
              Option.casesOn (bindBlockParamsZ I h'.nslots ts en.ploc en.plocZ nv baseSt)
                (.error "block: plocs") fun initSt =>
                  let ftB := firstNonFwdFlat fwd bs (lid + 1) ft
                  let vd' := vDepth + ts.length
                  let ve' := insertVLevels ts.length vDepth nv vEnv
                  Except.casesOn
                    (lowerFlatExprStack I h E fn b vd' ve' lEnv (nv + ts.length) nl ip initSt ftB
                      fwd fwdTgts tables usesYmm spCur k_in)
                    Except.error fun rb =>
                      prepend (I.frame.label (lname fn lid) :: rb.1)
                        (lowerFlatBlocksStack I h E fn bs (lid + 1) vDepth vEnv lEnv
                          rb.2.1 rb.2.2.1 rb.2.2.2 defs vw ft fwd fwdTgts
                          tables usesYmm spCur k_in))
        (fun fwdTgt =>
          Option.casesOn (blockTrampoline?Flat I h' defs vw lid vDepth vEnv lEnv nv ip ts b)
            (.error "block: fwd") fun j' =>
              if !(Nat.beq (tgtLab fwd j') fwdTgt && (fwd.find? fwdTgt).isNone) then
                .error "block: fwd"
              else lowerFlatBlocksStack I h E fn bs (lid + 1) vDepth vEnv lEnv
                (nv + ts.length) nl (ip + 1) defs vw ft fwd fwdTgts tables usesYmm spCur k_in)
termination_by structural bs
end

/-- Table-aware, stack-argument-capable direct `TFlatFn` lowering matching
`Rega.lowerFnStack ... tables`. -/
def lowerFlatFnTablesStack (I : Isa) (h : I.Hints) (E : Ext) (f : TFlatFn)
    (tables : List CallTable := []) : Except String (List I.Directive) :=
  let k_in := I.stackArgCount f.as
  if !(listNodup h.saved && h.saved.all (I.frame.calleeSaved.contains ·)) then .error "fn: saved"
  else Option.casesOn (I.assignArgsStack f.as) (.error "fn: abi") fun argLocs =>
    Option.casesOn (I.assignRets f.rs) (.error "fn: abi") fun _ =>
      let unpackRes : Except String (List I.Directive) :=
        if k_in == 0 then .ok []
        else if !Nat.ble k_in h.nslots then .error "fn: stack arg slots"
        else Option.casesOn I.frame.callIdxReg? (.error "fn: stack arg tmp") fun tmp =>
          .ok (loadInStackArgs I h tmp k_in)
      Except.casesOn unpackRes Except.error fun unpackCode =>
        Option.casesOn
          (bindAbiParamsStack I h.outSlots h.nslots argLocs 0
            { regs := [], slots := .empty, defs := .empty, vecWidths := .empty })
          (.error "fn: abi bind") fun st0 =>
            let vEnv0 := insertVLevels f.as.length 0 0 .empty
            Except.casesOn
              (lowerFlatExprStack I h E f.name f.body f.as.length vEnv0 [] f.as.length 0 0 st0
                none .empty .empty tables (flatFnUsesYmm h.toLocalHints f) 0 k_in)
              Except.error fun r =>
                .ok (I.frame.label f.name ::
                  (fnPrologueSaveStack I h E tables k_in ++ unpackCode ++ r.1))

end Rega
end LeanQbe.T
