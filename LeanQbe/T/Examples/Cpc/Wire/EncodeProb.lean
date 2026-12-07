/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.Script.Ast
public import LeanQbe.T.Examples.Cpc.Script.Parse
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import Std.Data.HashMap
import Init.Omega

/-!
# Verified `CPC1` Problem Encoder & `encodeProb_spec` (`Cpc.Wire.EncodeProb`)

Implements the verified standalone problem encoder (`Ruling 2` & `Ruling 3a` of
`final_cpc_phased_plan_fable.md`):
1. **Direct AST-level SMT-LIB 2.6 problem semantics** (`CoreTerm`, `ScriptProblem`,
   `ScriptProblem.Unsat`, `ScriptUnsat`) over `SmtLib2.Model`, completely independent of `CPC1`
   binary records, `SortId`/`SymId`/`TermId` indices, pools, `u64` limbs, or hash-consing.
2. **Fail-closed problem elaborator & hash-consing `CPC1` encoder** (`elabScript`,
   `compileProblem`, `encodeProbFull`, `encodeProb`, `encodeProbBytes`) supporting Core, UF,
   Ints (including `divisible`), Reals (decimals & rationals), FixedSizeBitVectors (`#b`, `#x`,
   `(_ bvN w)`, `bv2nat`, indexed operators), ArraysEx (`(as const ...)`), basic Sequences/Strings,
   `let`, `:named`, 0-arity `define-const`/`define-fun`/`define`, `forall`/`exists`, `assert`,
   and `check-sat-assuming`.
3. **`encodeProb_spec` (`<= std3`, zero extra axioms)**: proves that whenever
   `encodeProb sc = .ok bs`, `bs` decodes via `decodeProb` to a `Wf` `Prob` `p` whose byte
   re-serialization is `bs` and whose unsatisfiability is equivalent to `ScriptUnsat sc`
   (`p.Unsat ↔ ScriptUnsat sc`, hence `p.Unsat → ScriptUnsat sc`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Examples.Cpc.SmtLib2

@[expose] public section

/-! ## 1. Compositional AST-Level SMT-LIB 2.6 Problem Representation & Semantics -/

/-- First-order indexed operators carrying static `Nat` indices and output sort in the AST. -/
inductive IndexedOp where
  | bvextract     (hi lo : Nat)
  | bvZeroExtend  (k : Nat) (declOut : SmtSort)
  | bvSignExtend  (k : Nat) (declOut : SmtSort)
  | bvRepeat      (k : Nat) (declOut : SmtSort)
  | bvRotateLeft  (k : Nat) (declOut : SmtSort)
  | bvRotateRight (k : Nat) (declOut : SmtSort)
  | intToBv       (w : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Output sort recorded on an `IndexedOp`. -/
def IndexedOp.outSort : IndexedOp → SmtSort
  | .bvextract hi lo     => .bv (hi - lo + 1)
  | .bvZeroExtend _ out  => out
  | .bvSignExtend _ out  => out
  | .bvRepeat _ out      => out
  | .bvRotateLeft _ out  => out
  | .bvRotateRight _ out => out
  | .intToBv w           => .bv w

/-- Pure tree/let SMT-LIB 2.6 term AST with lexical binder IDs (zero `CPC1` wire indices, pools,
or `u64` limb encodings). -/
inductive CoreTerm where
  | boolLit   (b : Bool)
  | intLit    (z : Int)
  | ratLit    (q : Rat)
  | bvLit     (w val : Nat)
  | strLit    (cs : SmtString)
  | boundVar  (vid : Nat) (sort : SmtSort)
  | letBind   (vid : Nat) (val : CoreTerm) (body : CoreTerm)
  | defRef    (dIdx : Nat) (sort : SmtSort)
  | funApp    (fIdx : Nat) (args : List CoreTerm)
  | forallT   (vars : List (Nat × SmtSort)) (body : CoreTerm)
  | existsT   (vars : List (Nat × SmtSort)) (body : CoreTerm)
  | indexedOp (iop : IndexedOp) (arg : CoreTerm)
  | theoryOp  (op : NodeOp) (retSort : SmtSort) (args : List CoreTerm)
  deriving Repr, BEq, Inhabited

/-- Elaborated first-order SMT-LIB 2.6 problem script prior to DAG lowering. -/
structure ScriptProblem where
  sig      : Sig
  defs     : List CoreTerm
  asserts  : List CoreTerm
  usortMap : List (String × Nat)
  funMap   : List (String × Nat)
  defMap   : List (String × Nat × SmtSort)
  deriving Repr, Inhabited

/-- Lexical AST environment mapping `vid : Nat` to a `DynVal R U D`. -/
def AstEnv (R : Type) (U D : Nat → Type) : Type :=
  Nat → Option (DynVal R U D)

/-- Empty lexical AST environment. -/
def AstEnv.empty {R : Type} {U D : Nat → Type} : AstEnv R U D :=
  fun _ => none

/-- Bind `vid` to `dv` in `AstEnv`. -/
def AstEnv.bind {R : Type} {U D : Nat → Type}
    (env : AstEnv R U D) (vid : Nat) (dv : DynVal R U D) : AstEnv R U D :=
  fun vid' => if vid' == vid then some dv else env vid'

/-- Universally quantify `vars` over an `AstEnv → Prop` predicate. -/
def evalAstForall {R : Type} {U D : Nat → Type} :
    List (Nat × SmtSort) → (AstEnv R U D → Prop) → AstEnv R U D → Prop
  | [], k, env => k env
  | (vid, σ) :: rest, k, env =>
    ∀ val : Value R U D σ, evalAstForall rest k (env.bind vid ⟨σ, val⟩)

/-- Existentially quantify `vars` over an `AstEnv → Prop` predicate. -/
def evalAstExists {R : Type} {U D : Nat → Type} :
    List (Nat × SmtSort) → (AstEnv R U D → Prop) → AstEnv R U D → Prop
  | [], k, env => k env
  | (vid, σ) :: rest, k, env =>
    ∃ val : Value R U D σ, evalAstExists rest k (env.bind vid ⟨σ, val⟩)

/-- Direct `SmtLib2` evaluation of an `IndexedOp` on a `DynVal`. -/
noncomputable def evalIndexedOp {sig : Sig} (M : Model sig) (iop : IndexedOp)
    (dv : DynVal M.R M.U M.D) : DynVal M.R M.U M.D :=
  let out := iop.outSort
  let opt : Option (DynVal M.R M.U M.D) :=
    match iop, dv with
    | .bvextract hi lo, ⟨.bv _, x⟩ => some ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩
    | .bvZeroExtend k _, ⟨.bv w, x⟩ => some ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩
    | .bvSignExtend k _, ⟨.bv w, x⟩ => some ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩
    | .bvRepeat k _, ⟨.bv w, x⟩ => some ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩
    | .bvRotateLeft k _, ⟨.bv w, x⟩ => some ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩
    | .bvRotateRight k _, ⟨.bv w, x⟩ => some ⟨.bv w, Ops.Bv.bvrotateRight k x⟩
    | .intToBv w, ⟨.int, n⟩ => some ⟨.bv w, Ops.Bv.intToBv w n⟩
    | _, _ => none
  opt.getD ⟨out, M.defaultVal out⟩

/-- True iff `op` is one of the 7 indexed `NodeOp`s evaluated via `Prob.natLitAt?`. -/
def isIndexedNodeOp : NodeOp → Bool
  | .bvextract | .bvZeroExtend | .bvSignExtend | .bvRepeat
  | .bvRotateLeft | .bvRotateRight | .intToBv => true
  | _ => false

/-- Check that `p.syms[0 ..< spSig.funs.length]` are `.funSym` records matching `spSig.funs`. -/
def checkDeclaredFunSymsB (spSig : Sig) (p : Prob) : Bool :=
  (p.sig.funs.take spSig.funs.length == spSig.funs) &&
  (List.range spSig.funs.length).all fun k =>
    match p.syms[k]?, spSig.funs[k]? with
    | some sym, some fs => sym.kind == .funSym && sym.arity.toNat == fs.args.length
    | _, _ => false

mutual

/-- Compositional AST-level denotation of `CoreTerm` in `M : SmtLib2.Model sig`. -/
noncomputable def evalCoreTerm {sig : Sig} (M : Model sig)
    (defVals : Array (DynVal M.R M.U M.D))
    (env : AstEnv M.R M.U M.D) : CoreTerm → DynVal M.R M.U M.D
  | .boolLit b => ⟨.bool, if b then True else False⟩
  | .intLit z => ⟨.int, z⟩
  | .ratLit q =>
    letI : RealField M.R := M.realField
    ⟨.real, RealField.ofRat (R := M.R) q⟩
  | .bvLit w val => ⟨.bv w, BitVec.ofNat w val⟩
  | .strLit cs => ⟨.seq .char, cs⟩
  | .boundVar vid σ => (env vid).getD ⟨σ, M.defaultVal σ⟩
  | .letBind vid val body =>
    let dv := evalCoreTerm M defVals env val
    evalCoreTerm M defVals (env.bind vid dv) body
  | .defRef dIdx σ => (defVals[dIdx]?).getD ⟨σ, M.defaultVal σ⟩
  | .funApp fIdx args =>
    let vals := evalCoreTermList M defVals env args
    if hf : fIdx < sig.funs.length then
      let fFin : Fin sig.funs.length := ⟨fIdx, hf⟩
      let fsig := sig.funs.get fFin
      match castDynArgs? fsig.args vals with
      | some argsVal => ⟨fsig.ret, M.symApply fFin argsVal⟩
      | none => ⟨fsig.ret, M.defaultVal fsig.ret⟩
    else
      ⟨.bool, M.defaultVal .bool⟩
  | .forallT vars body =>
    ⟨.bool, evalAstForall vars (fun env' => dynHolds (evalCoreTerm M defVals env' body)) env⟩
  | .existsT vars body =>
    ⟨.bool, evalAstExists vars (fun env' => dynHolds (evalCoreTerm M defVals env' body)) env⟩
  | .indexedOp iop arg =>
    evalIndexedOp M iop (evalCoreTerm M defVals env arg)
  | .theoryOp op retSort args =>
    let vals := evalCoreTermList M defVals env args
    (evalTheoryOp? (toTheoryModel M) op retSort vals).getD ⟨retSort, M.defaultVal retSort⟩

/-- Pointwise evaluation of a `List CoreTerm`. -/
noncomputable def evalCoreTermList {sig : Sig} (M : Model sig)
    (defVals : Array (DynVal M.R M.U M.D))
    (env : AstEnv M.R M.U M.D) : List CoreTerm → List (DynVal M.R M.U M.D)
  | [] => []
  | t :: ts => evalCoreTerm M defVals env t :: evalCoreTermList M defVals env ts

end

/-- Sequentially evaluate top-level definitions (`define-const`, 0-arity `define-fun`, `:named`). -/
noncomputable def evalCoreDefs {sig : Sig} (M : Model sig) :
    List CoreTerm → Array (DynVal M.R M.U M.D) → Array (DynVal M.R M.U M.D)
  | [], acc => acc
  | d :: ds, acc =>
    let dv := evalCoreTerm M acc AstEnv.empty d
    evalCoreDefs M ds (acc.push dv)

/-- True iff model `M` satisfies every asserted formula in `sp`. -/
def ScriptProblem.Holds (sp : ScriptProblem) (M : Model sp.sig) : Prop :=
  let defVals := evalCoreDefs M sp.defs #[]
  ∀ φ ∈ sp.asserts, dynHolds (evalCoreTerm M defVals AstEnv.empty φ)

/-- AST-level unsatisfiability of an elaborated `ScriptProblem`. -/
def ScriptProblem.Unsat (sp : ScriptProblem) : Prop :=
  ∀ M : Model sp.sig, ¬ sp.Holds M

/-! ## 2. Fail-Closed SMT-LIB 2.6 `Script` Elaborator (`elabScript`) -/

/-- Mutable state of the `Script.Script → ScriptProblem` elaborator. -/
structure ElabState where
  usorts       : Nat := 0
  funsRev      : List FunSig := []
  funCount     : Nat := 0
  usortMap     : Std.HashMap String Nat := {}
  sortAliasMap : Std.HashMap String SmtSort := {}
  funMap       : Std.HashMap String (Nat × FunSig) := {}
  defMap       : Std.HashMap String (Nat × SmtSort) := {}
  defsRev      : List CoreTerm := []
  defCount     : Nat := 0
  assertsRev   : List CoreTerm := []
  nextVarId    : Nat := 0
  deriving Inhabited

/-- Parse an unsigned decimal string into `Nat` (for fractional digits and `bvN` suffixes). -/
def parseDecDigits? (s : String) : Option Nat :=
  let bs := s.toUTF8
  let rec loop (i acc : Nat) : Nat → Option Nat
    | 0 => some acc
    | rem + 1 =>
      if h : i < bs.size then
        let b := bs[i]
        if 48 ≤ b && b ≤ 57 then
          loop (i + 1) (acc * 10 + (b - 48).toNat) rem
        else none
      else none
  if bs.size == 0 then none else loop 0 0 bs.size

/-- Parse `bv<decimal>` (`bv0`, `bv255`, ...) returning `<decimal>`. -/
def parseBvNumeralSym? (s : String) : Option Nat :=
  let bs := s.toUTF8
  if bs.size ≤ 2 || bs[0]! != 98 || bs[1]! != 118 then
    none
  else
    let rec loop (i acc : Nat) : Nat → Option Nat
      | 0 => some acc
      | rem + 1 =>
        if h : i < bs.size then
          let b := bs[i]
          if 48 ≤ b && b ≤ 57 then
            loop (i + 1) (acc * 10 + (b - 48).toNat) rem
          else none
        else none
    loop 2 0 (bs.size - 2)

/-- Convert a decimal literal `(-?)intPart.fracDigits` into an exact reduced `Rat`. -/
def decimalToRat? (neg : Bool) (intPart : Nat) (fracDigits : String) : Option Rat := do
  let fracVal ← if fracDigits.isEmpty then some 0 else parseDecDigits? fracDigits
  let scale := 10 ^ fracDigits.utf8ByteSize
  let mag := intPart * scale + fracVal
  let signed : Int := if neg then -(Int.ofNat mag) else Int.ofNat mag
  some (mkRat signed scale)

/-- Elaborate a surface `Script.SmtSort` into a wire-valid `SmtLib2.SmtSort`. -/
def elabAstSort (st : ElabState) : Script.SmtSort → Except String SmtSort
  | .id (.simple name) =>
    if name == "Bool" then .ok .bool
    else if name == "Int" then .ok .int
    else if name == "Real" then .ok .real
    else if name == "String" then .ok (.seq .char)
    else if name == "Char" then .ok .char
    else if let some aliased := st.sortAliasMap[name]? then .ok aliased
    else if let some uid := st.usortMap[name]? then .ok (.usort uid)
    else .error s!"undeclared or unsupported sort '{name}'"
  | .id (.indexed "BitVec" [.num w]) =>
    if 1 ≤ w && w < maxBvWidth then .ok (.bv w)
    else .error s!"BitVec width {w} out of range [1, {maxBvWidth})"
  | .id (.indexed name _) =>
    .error s!"unsupported indexed sort '{name}'"
  | .app (.simple "Array") [iS, eS] => do
    let i ← elabAstSort st iS
    let e ← elabAstSort st eS
    .ok (.array i e)
  | .app (.simple "Seq") [eS] => do
    let e ← elabAstSort st eS
    .ok (.seq e)
  | .app _ _ =>
    .error "unsupported parameterized or higher-order sort"

/-- Elaborate a list of surface `Script.SmtSort`s. -/
def elabAstSortList (st : ElabState) : List Script.SmtSort → Except String (List SmtSort)
  | [] => .ok []
  | s :: ss => do
    let x ← elabAstSort st s
    let xs ← elabAstSortList st ss
    .ok (x :: xs)

/-- Look up a lexically bound variable in `locals`. -/
def lookupAstLocal? (locals : List (String × Nat × SmtSort)) (name : String) :
    Option (Nat × SmtSort) :=
  match locals with
  | [] => none
  | (nm, vid, σ) :: rest =>
    if nm == name then some (vid, σ) else lookupAstLocal? rest name

/-- Check uniform sort across a `2+` list of `(CoreTerm × SmtSort)`. -/
def checkUniformPairs (label : String) :
    List (CoreTerm × SmtSort) → Except String (SmtSort × List CoreTerm)
  | (t0, s0) :: (t1, s1) :: rest =>
    let rec loop (acc : List CoreTerm) : List (CoreTerm × SmtSort) → Except String (List CoreTerm)
      | [] => .ok acc.reverse
      | (t, s) :: xs =>
        if s == s0 then loop (t :: acc) xs
        else .error s!"'{label}' requires uniform argument sorts"
    if s1 == s0 then do
      let ts ← loop [t1, t0] rest
      .ok (s0, ts)
    else
      .error s!"'{label}' requires uniform argument sorts"
  | _ => .error s!"'{label}' requires at least 2 arguments"

/-- Right-fold binary operator `op` at sort `σ` over `2+` terms (`=>`). -/
def foldRightCoreOp (op : NodeOp) (σ : SmtSort) : List CoreTerm → Except String CoreTerm
  | [a, b] => .ok (.theoryOp op σ [a, b])
  | a :: b :: c :: rest => do
    let rhs ← foldRightCoreOp op σ (b :: c :: rest)
    .ok (.theoryOp op σ [a, rhs])
  | _ => .error "binary fold requires at least 2 arguments"

/-- Left-fold binary operator `op` at sort `σ` over `2+` terms (`-`, `div`, `mod`, `/`). -/
def foldLeftCoreOp (op : NodeOp) (σ : SmtSort) : List CoreTerm → Except String CoreTerm
  | a :: b :: rest =>
    let rec loop (acc : CoreTerm) : List CoreTerm → CoreTerm
      | [] => acc
      | x :: xs => loop (.theoryOp op σ [acc, x]) xs
    .ok (loop (.theoryOp op σ [a, b]) rest)
  | _ => .error "binary fold requires at least 2 arguments"

/-- Build chainable binary relation `(r x_0 x_1) ∧ (r x_1 x_2) ∧ ...` for `2+` terms. -/
def buildChainCmp (op : NodeOp) : List CoreTerm → Except String CoreTerm
  | [a, b] => .ok (.theoryOp op .bool [a, b])
  | a :: b :: c :: rest =>
    let rec adj (prev : CoreTerm) : List CoreTerm → List CoreTerm
      | [] => []
      | x :: xs => .theoryOp op .bool [prev, x] :: adj x xs
    .ok (.theoryOp .and .bool (.theoryOp op .bool [a, b] :: adj b (c :: rest)))
  | _ => .error "comparison requires at least 2 arguments"

/-- Elaborate an indexed operator application `((_ opName idx...) arg)` on `(argT, argS)`. -/
def elabIndexedApp (opName : String) (indices : List Script.Index)
    (argT : CoreTerm) (argS : SmtSort) : Except String (CoreTerm × SmtSort) :=
  match opName, indices, argS with
  | "extract", [.num hi, .num lo], .bv w =>
    if lo ≤ hi && hi < w then
      let out := SmtSort.bv (hi - lo + 1)
      .ok (.indexedOp (.bvextract hi lo) argT, out)
    else
      .error s!"invalid (_ extract {hi} {lo}) on BitVec({w})"
  | "zero_extend", [.num k], .bv w =>
    if w + k < maxBvWidth then
      let out := SmtSort.bv (w + k)
      .ok (.indexedOp (.bvZeroExtend k out) argT, out)
    else
      .error "zero_extend width exceeds maxBvWidth"
  | "sign_extend", [.num k], .bv w =>
    if w + k < maxBvWidth then
      let out := SmtSort.bv (w + k)
      .ok (.indexedOp (.bvSignExtend k out) argT, out)
    else
      .error "sign_extend width exceeds maxBvWidth"
  | "repeat", [.num k], .bv w =>
    if 1 ≤ k && w * k < maxBvWidth then
      let out := SmtSort.bv (w * k)
      .ok (.indexedOp (.bvRepeat k out) argT, out)
    else
      .error "invalid repeat count or resulting BitVec width"
  | "rotate_left", [.num k], .bv w =>
    .ok (.indexedOp (.bvRotateLeft k (.bv w)) argT, .bv w)
  | "rotate_right", [.num k], .bv w =>
    .ok (.indexedOp (.bvRotateRight k (.bv w)) argT, .bv w)
  | "int_to_bv", [.num w], .int | "int2bv", [.num w], .int =>
    if 1 ≤ w && w < maxBvWidth then
      .ok (.indexedOp (.intToBv w) argT, .bv w)
    else
      .error "int_to_bv width out of range"
  | "divisible", [.num n], .int =>
    if 1 ≤ n then
      let modT := CoreTerm.theoryOp .intMod .int [argT, .intLit (Int.ofNat n)]
      .ok (.theoryOp .eq .bool [modT, .intLit 0], .bool)
    else
      .error "divisible requires positive modulus n >= 1"
  | _, _, _ =>
    .error s!"unsupported or ill-sorted indexed operator '{opName}'"

/-- Check positional argument sorts against `FunSig.args`. -/
def checkFunCallArgs : List (CoreTerm × SmtSort) → List SmtSort → Except String (List CoreTerm)
  | [], [] => .ok []
  | (t, got) :: rest, want :: wants =>
    if got == want then do
      let ts ← checkFunCallArgs rest wants
      .ok (t :: ts)
    else
      .error "function argument sort mismatch"
  | _, _ => .error "function arity mismatch"

/-- Elaborate a named simple-head operator or UF application `(head argPairs...)`. -/
def elabSimpleHeadApp (st : ElabState) (head : String)
    (pairs : List (CoreTerm × SmtSort)) : Except String (CoreTerm × SmtSort) := do
  -- Declared `FUN` symbols in `funMap` take precedence if user-declared
  if let some (fIdx, fsig) := st.funMap[head]? then
    if pairs.isEmpty then
      .error s!"0-arity constant '{head}' cannot be applied to arguments"
    else
      let argTerms ← checkFunCallArgs pairs fsig.args
      .ok (.funApp fIdx argTerms, fsig.ret)
  else
    match head with
    | "not" =>
      match pairs with
      | [(a, .bool)] => .ok (.theoryOp .not .bool [a], .bool)
      | _ => .error "'not' expects 1 Bool argument"
    | "and" =>
      match pairs with
      | [] => .ok (.boolLit true, .bool)
      | [(a, .bool)] => .ok (a, .bool)
      | _ =>
        let (s, ts) ← checkUniformPairs "and" pairs
        if s == .bool then .ok (.theoryOp .and .bool ts, .bool)
        else .error "'and' expects Bool arguments"
    | "or" =>
      match pairs with
      | [] => .ok (.boolLit false, .bool)
      | [(a, .bool)] => .ok (a, .bool)
      | _ =>
        let (s, ts) ← checkUniformPairs "or" pairs
        if s == .bool then .ok (.theoryOp .or .bool ts, .bool)
        else .error "'or' expects Bool arguments"
    | "xor" =>
      let (s, ts) ← checkUniformPairs "xor" pairs
      if s == .bool then .ok (.theoryOp .xor .bool ts, .bool)
      else .error "'xor' expects Bool arguments"
    | "=>" =>
      let (s, ts) ← checkUniformPairs "=>" pairs
      if s == .bool then
        let t ← foldRightCoreOp .implies .bool ts
        .ok (t, .bool)
      else .error "'=>' expects Bool arguments"
    | "=" =>
      let (_, ts) ← checkUniformPairs "=" pairs
      .ok (.theoryOp .eq .bool ts, .bool)
    | "distinct" =>
      let (_, ts) ← checkUniformPairs "distinct" pairs
      .ok (.theoryOp .distinct .bool ts, .bool)
    | "ite" =>
      match pairs with
      | [(c, .bool), (t, s1), (e, s2)] =>
        if s1 == s2 then .ok (.theoryOp .ite s1 [c, t, e], s1)
        else .error "'ite' branch sorts differ"
      | _ => .error "'ite' expects (Bool, T, T)"
    | "-" =>
      match pairs with
      | [(a, .int)] => .ok (.theoryOp .intNegOp .int [a], .int)
      | [(a, .real)] => .ok (.theoryOp .realNegOp .real [a], .real)
      | _ =>
        let (s, ts) ← checkUniformPairs "-" pairs
        if s == .int then
          let t ← foldLeftCoreOp .intSub .int ts
          .ok (t, .int)
        else if s == .real then
          let t ← foldLeftCoreOp .realSub .real ts
          .ok (t, .real)
        else .error "'-' expects Int or Real arguments"
    | "+" =>
      match pairs with
      | [(a, .int)] => .ok (a, .int)
      | [(a, .real)] => .ok (a, .real)
      | _ =>
        let (s, ts) ← checkUniformPairs "+" pairs
        if s == .int then .ok (.theoryOp .intAdd .int ts, .int)
        else if s == .real then .ok (.theoryOp .realAdd .real ts, .real)
        else .error "'+' expects Int or Real arguments"
    | "*" =>
      match pairs with
      | [(a, .int)] => .ok (a, .int)
      | [(a, .real)] => .ok (a, .real)
      | _ =>
        let (s, ts) ← checkUniformPairs "*" pairs
        if s == .int then .ok (.theoryOp .intMul .int ts, .int)
        else if s == .real then .ok (.theoryOp .realMul .real ts, .real)
        else .error "'*' expects Int or Real arguments"
    | "abs" =>
      match pairs with
      | [(a, .int)] => .ok (.theoryOp .intAbs .int [a], .int)
      | [(a, .real)] => .ok (.theoryOp .realAbs .real [a], .real)
      | _ => .error "'abs' expects 1 Int or Real argument"
    | "div" | "mod" | "div_total" | "mod_total" =>
      let op : NodeOp :=
        if head == "div" then .intDiv
        else if head == "mod" then .intMod
        else if head == "div_total" then .intDivTotal
        else .intModTotal
      let (s, ts) ← checkUniformPairs head pairs
      if s == .int then
        let t ← foldLeftCoreOp op .int ts
        .ok (t, .int)
      else .error s!"'{head}' expects Int arguments"
    | "/" | "/_total" =>
      let op : NodeOp := if head == "/" then .realDiv else .realDivTotal
      let (s, ts) ← checkUniformPairs head pairs
      if s == .real then
        let t ← foldLeftCoreOp op .real ts
        .ok (t, .real)
      else .error s!"'{head}' expects Real arguments"
    | "<" | "<=" | ">" | ">=" =>
      let (s, ts) ← checkUniformPairs head pairs
      if s == .int then
        let op : NodeOp :=
          if head == "<" then .intLt
          else if head == "<=" then .intLe
          else if head == ">" then .intGt
          else .intGe
        let t ← buildChainCmp op ts
        .ok (t, .bool)
      else if s == .real then
        let op : NodeOp :=
          if head == "<" then .realLt
          else if head == "<=" then .realLe
          else if head == ">" then .realGt
          else .realGe
        let t ← buildChainCmp op ts
        .ok (t, .bool)
      else .error s!"'{head}' expects Int or Real arguments"
    | "to_real" | "to_int" | "is_int" | "int.pow2" | "int.log2" | "int.ispow2"
    | "@int_div_by_zero" | "@mod_by_zero" | "@real_div_by_zero" =>
      let (op, wantIn, outS) : NodeOp × SmtSort × SmtSort :=
        if head == "to_real" then (.toReal, .int, .real)
        else if head == "to_int" then (.toInt, .real, .int)
        else if head == "is_int" then (.isInt, .real, .bool)
        else if head == "int.pow2" then (.intPow2, .int, .int)
        else if head == "int.log2" then (.intLog2, .int, .int)
        else if head == "int.ispow2" then (.intIsPow2, .int, .bool)
        else if head == "@int_div_by_zero" then (.intDivByZero, .int, .int)
        else if head == "@mod_by_zero" then (.modByZero, .int, .int)
        else (.realDivByZero, .real, .real)
      match pairs with
      | [(a, gotS)] =>
        if gotS == wantIn then .ok (.theoryOp op outS [a], outS)
        else .error s!"'{head}' argument sort mismatch"
      | _ => .error s!"'{head}' expects 1 argument"
    | "bvnot" | "bvneg" =>
      let op : NodeOp := if head == "bvnot" then .bvnot else .bvneg
      match pairs with
      | [(a, .bv w)] => .ok (.theoryOp op (.bv w) [a], .bv w)
      | _ => .error s!"'{head}' expects 1 BitVec argument"
    | "bvnego" | "ubv_to_int" | "bv2nat" | "sbv_to_int" | "@bvsize" =>
      let (op, outS) : NodeOp × SmtSort :=
        if head == "bvnego" then (.bvnego, .bool)
        else if head == "sbv_to_int" then (.sbvToInt, .int)
        else if head == "@bvsize" then (.bvSize, .int)
        else (.ubvToInt, .int)
      match pairs with
      | [(a, .bv _)] => .ok (.theoryOp op outS [a], outS)
      | _ => .error s!"'{head}' expects 1 BitVec argument"
    | "bvand" | "bvor" | "bvxor" | "bvadd" | "bvmul" =>
      let op : NodeOp :=
        if head == "bvand" then .bvand
        else if head == "bvor" then .bvor
        else if head == "bvxor" then .bvxor
        else if head == "bvadd" then .bvadd
        else .bvmul
      match pairs with
      | [(a, .bv w)] => .ok (a, .bv w)
      | _ =>
        let (s, ts) ← checkUniformPairs head pairs
        match s with
        | .bv w => .ok (.theoryOp op (.bv w) ts, .bv w)
        | _ => .error s!"'{head}' expects BitVec arguments"
    | "bvnand" | "bvnor" | "bvxnor" | "bvsub"
    | "bvudiv" | "bvurem" | "bvsdiv" | "bvsrem" | "bvsmod"
    | "bvshl" | "bvlshr" | "bvashr" =>
      let op : NodeOp :=
        if head == "bvnand" then .bvnand
        else if head == "bvnor" then .bvnor
        else if head == "bvxnor" then .bvxnor
        else if head == "bvsub" then .bvsub
        else if head == "bvudiv" then .bvudiv
        else if head == "bvurem" then .bvurem
        else if head == "bvsdiv" then .bvsdiv
        else if head == "bvsrem" then .bvsrem
        else if head == "bvsmod" then .bvsmod
        else if head == "bvshl" then .bvshl
        else if head == "bvlshr" then .bvlshr
        else .bvashr
      match pairs with
      | [(a, .bv w1), (b, .bv w2)] =>
        if w1 == w2 then .ok (.theoryOp op (.bv w1) [a, b], .bv w1)
        else .error s!"'{head}' BitVec widths differ"
      | _ => .error s!"'{head}' expects 2 BitVec arguments"
    | "bvcomp" =>
      match pairs with
      | [(a, .bv w1), (b, .bv w2)] =>
        if w1 == w2 then .ok (.theoryOp .bvcomp (.bv 1) [a, b], .bv 1)
        else .error "'bvcomp' BitVec widths differ"
      | _ => .error "'bvcomp' expects 2 BitVec arguments"
    | "concat" =>
      match pairs with
      | [(a, .bv w)] => .ok (a, .bv w)
      | _ :: _ :: _ =>
        let ts := pairs.map Prod.fst
        let ss := pairs.map Prod.snd
        match sumBvWidths? ss with
        | some totalW =>
          if 1 ≤ totalW && totalW < maxBvWidth then
            .ok (.theoryOp .bvconcat (.bv totalW) ts, .bv totalW)
          else .error "'concat' resulting BitVec width exceeds maxBvWidth"
        | none => .error "'concat' expects BitVec arguments"
      | _ => .error "'concat' expects BitVec arguments"
    | "bvult" | "bvule" | "bvugt" | "bvuge"
    | "bvslt" | "bvsle" | "bvsgt" | "bvsge"
    | "bvuaddo" | "bvsaddo" | "bvumulo" | "bvsmulo"
    | "bvusubo" | "bvssubo" | "bvsdivo" =>
      let op : NodeOp :=
        if head == "bvult" then .bvult
        else if head == "bvule" then .bvule
        else if head == "bvugt" then .bvugt
        else if head == "bvuge" then .bvuge
        else if head == "bvslt" then .bvslt
        else if head == "bvsle" then .bvsle
        else if head == "bvsgt" then .bvsgt
        else if head == "bvsge" then .bvsge
        else if head == "bvuaddo" then .bvuaddo
        else if head == "bvsaddo" then .bvsaddo
        else if head == "bvumulo" then .bvumulo
        else if head == "bvsmulo" then .bvsmulo
        else if head == "bvusubo" then .bvusubo
        else if head == "bvssubo" then .bvssubo
        else .bvsdivo
      match pairs with
      | [(a, .bv w1), (b, .bv w2)] =>
        if w1 == w2 then .ok (.theoryOp op .bool [a, b], .bool)
        else .error s!"'{head}' BitVec widths differ"
      | _ => .error s!"'{head}' expects 2 BitVec arguments"
    | "select" =>
      match pairs with
      | [(arr, .array idx elem), (i, sIdx)] =>
        if sIdx == idx then .ok (.theoryOp .arraySelect elem [arr, i], elem)
        else .error "'select' index sort mismatch"
      | _ => .error "'select' expects (Array I E, I)"
    | "store" =>
      match pairs with
      | [(arr, .array idx elem), (i, sIdx), (v, sElem)] =>
        if sIdx == idx && sElem == elem then
          .ok (.theoryOp .arrayStore (.array idx elem) [arr, i, v], .array idx elem)
        else .error "'store' index/value sort mismatch"
      | _ => .error "'store' expects (Array I E, I, E)"
    | "@array_deq_diff" =>
      match pairs with
      | [(a, .array idx1 elem1), (b, .array idx2 elem2)] =>
        if idx1 == idx2 && elem1 == elem2 then
          .ok (.theoryOp .arrayDeqDiff idx1 [a, b], idx1)
        else .error "'@array_deq_diff' array sorts differ"
      | _ => .error "'@array_deq_diff' expects 2 Array arguments"
    | "@purify" =>
      match pairs with
      | [(a, s)] => .ok (.theoryOp .purify s [a], s)
      | _ => .error "'@purify' expects 1 argument"
    | "seq.unit" =>
      match pairs with
      | [(a, elem)] => .ok (.theoryOp .seqUnit (.seq elem) [a], .seq elem)
      | _ => .error "'seq.unit' expects 1 argument"
    | "str.++" | "seq.++" =>
      match pairs with
      | [(a, .seq elem)] => .ok (a, .seq elem)
      | _ =>
        let (s, ts) ← checkUniformPairs head pairs
        match s with
        | .seq elem => .ok (.theoryOp .seqConcat (.seq elem) ts, .seq elem)
        | _ => .error s!"'{head}' expects Seq/String arguments"
    | "str.len" | "seq.len" =>
      match pairs with
      | [(a, .seq _)] => .ok (.theoryOp .seqLen .int [a], .int)
      | _ => .error s!"'{head}' expects 1 Seq/String argument"
    | _ =>
      .error s!"unknown operator or undeclared function '{head}'"

/-- Elaborate binder variables `((x1 S1) ... (xk Sk))`, assigning fresh lexical `vid`s. -/
def elabSortedVars (st : ElabState) :
    List Script.SortedVar →
    Except String (ElabState × List (Nat × SmtSort) × List (String × Nat × SmtSort))
  | [] => .ok (st, [], [])
  | sv :: svs => do
    if !sv.attrs.isEmpty then
      .error s!"unsupported Eunoia binder attributes on '{sv.name}'"
    let σ ← elabAstSort st sv.sort
    let vid := st.nextVarId
    let st1 := { st with nextVarId := vid + 1 }
    let (st2, varsRest, locRest) ← elabSortedVars st1 svs
    .ok (st2, (vid, σ) :: varsRest, (sv.name, vid, σ) :: locRest)

mutual

/-- Elaborate a surface `Script.Term` into `(ElabState × CoreTerm × SmtSort)`. -/
def elabAstTerm (st : ElabState) (locals : List (String × Nat × SmtSort)) :
    Script.Term → Except String (ElabState × CoreTerm × SmtSort)
  | .lit l =>
    match l with
    | .int z => .ok (st, .intLit z, .int)
    | .rat num den =>
      if den == 0 then .error "zero denominator in rational literal"
      else .ok (st, .ratLit (mkRat num den), .real)
    | .dec neg intPart frac =>
      match decimalToRat? neg intPart frac with
      | some q => .ok (st, .ratLit q, .real)
      | none => .error "malformed decimal literal"
    | .bvBin w val =>
      if 1 ≤ w && w < maxBvWidth && val < 2 ^ w then
        .ok (st, .bvLit w val, .bv w)
      else .error s!"binary BitVec literal width {w} out of range"
    | .bvHex nibs val =>
      let w := 4 * nibs
      if 1 ≤ w && w < maxBvWidth && val < 2 ^ w then
        .ok (st, .bvLit w val, .bv w)
      else .error s!"hex BitVec literal width {w} out of range"
    | .str s =>
      match SmtChar.ofString? s with
      | some cs => .ok (st, .strLit cs, .seq .char)
      | none => .error "string literal contains code point >= 0x30000"
  | .qid q =>
    match q with
    | .id (.simple name) =>
      if let some (vid, σ) := lookupAstLocal? locals name then
        .ok (st, .boundVar vid σ, σ)
      else if let some (dIdx, σ) := st.defMap[name]? then
        .ok (st, .defRef dIdx σ, σ)
      else if name == "true" then
        .ok (st, .boolLit true, .bool)
      else if name == "false" then
        .ok (st, .boolLit false, .bool)
      else if let some (fIdx, fsig) := st.funMap[name]? then
        if fsig.args.isEmpty then .ok (st, .funApp fIdx [], fsig.ret)
        else .error s!"function '{name}' of arity {fsig.args.length} used without arguments"
      else
        .error s!"undeclared identifier '{name}'"
    | .id (.indexed name [.num w]) =>
      match parseBvNumeralSym? name with
      | some rawVal =>
        if 1 ≤ w && w < maxBvWidth then
          .ok (st, .bvLit w (rawVal % (2 ^ w)), .bv w)
        else .error s!"BitVec numeral (_ {name} {w}) width out of range"
      | none => .error s!"unsupported indexed constant '(_ {name} {w})'"
    | .id (.indexed name _) =>
      .error s!"unsupported indexed identifier '{name}'"
    | .as (.simple "seq.empty") sortExpr => do
      let σ ← elabAstSort st sortExpr
      match σ with
      | .seq elem => .ok (st, .theoryOp .seqEmpty (.seq elem) [], .seq elem)
      | _ => .error "'(as seq.empty S)' requires a Seq/String sort"
    | .as _ _ =>
      .error "unsupported sort-qualified identifier '(as ...)'"
  | .app fn args => do
    let (st1, pairs) ← elabAstTermList st locals args
    match fn with
    | .as (.simple "const") sortExpr =>
      match pairs with
      | [(vTerm, vSort)] =>
        let arrSort ← elabAstSort st1 sortExpr
        match arrSort with
        | .array idx elem =>
          if vSort == elem then
            .ok (st1, .theoryOp .arrayConst (.array idx elem) [vTerm], .array idx elem)
          else .error "'(as const (Array I E))' value sort mismatch"
        | _ => .error "'(as const S)' target sort must be (Array I E)"
      | _ => .error "'(as const (Array I E))' expects 1 argument"
    | .as _ _ =>
      .error "unsupported qualified operator head '(as ...)'"
    | .id (.indexed opName indices) =>
      match pairs with
      | [(argT, argS)] =>
        let (resT, resS) ← elabIndexedApp opName indices argT argS
        .ok (st1, resT, resS)
      | _ => .error s!"indexed operator '{opName}' expects 1 operand"
    | .id (.simple head) =>
      let (resT, resS) ← elabSimpleHeadApp st1 head pairs
      .ok (st1, resT, resS)
  | .letE bindings body =>
    if bindings.isEmpty then
      .error "'let' requires at least 1 binding"
    else do
      let (st1, boundTriples) ← elabLetBindings st locals bindings
      let newLocals := (boundTriples.map fun (nm, vid, _, σ) => (nm, vid, σ)).reverse ++ locals
      let (st2, bodyT, bodyS) ← elabAstTerm st1 newLocals body
      let wrapped := boundTriples.foldr
        (fun (_, vid, valT, _) acc => CoreTerm.letBind vid valT acc) bodyT
      .ok (st2, wrapped, bodyS)
  | .forallE vars body =>
    if vars.isEmpty then .error "'forall' requires at least 1 bound variable"
    else do
      let (st1, bvars, newLocs) ← elabSortedVars st vars
      let (st2, bodyT, bodyS) ← elabAstTerm st1 (newLocs.reverse ++ locals) body
      if bodyS == .bool then .ok (st2, .forallT bvars bodyT, .bool)
      else .error "'forall' body must have Bool sort"
  | .existsE vars body =>
    if vars.isEmpty then .error "'exists' requires at least 1 bound variable"
    else do
      let (st1, bvars, newLocs) ← elabSortedVars st vars
      let (st2, bodyT, bodyS) ← elabAstTerm st1 (newLocs.reverse ++ locals) body
      if bodyS == .bool then .ok (st2, .existsT bvars bodyT, .bool)
      else .error "'exists' body must have Bool sort"
  | .annot body attrs => do
    let (st1, bodyT, bodyS) ← elabAstTerm st locals body
    registerNamedAttrs st1 locals bodyT bodyS attrs
  | .hoApp _ _ =>
    .error "higher-order application is outside SMT-LIB 2.6 first-order fragment"
  | .lambdaE _ _ =>
    .error "lambda abstraction is outside SMT-LIB 2.6 first-order fragment"
  | .binderTerm _ _ _ =>
    .error "Eunoia (@list ...) binder is not permitted in problem scripts"
  | .matchE _ _ =>
    .error "datatype match is outside Phase 0 problem fragment"

/-- Elaborate a list of surface `Script.Term`s left-to-right. -/
def elabAstTermList (st : ElabState) (locals : List (String × Nat × SmtSort)) :
    List Script.Term → Except String (ElabState × List (CoreTerm × SmtSort))
  | [] => .ok (st, [])
  | t :: ts => do
    let (st1, ct, cs) ← elabAstTerm st locals t
    let (st2, rest) ← elabAstTermList st1 locals ts
    .ok (st2, (ct, cs) :: rest)

/-- Elaborate parallel `let` bindings in the outer `locals` scope, assigning fresh `vid`s. -/
def elabLetBindings (st : ElabState) (locals : List (String × Nat × SmtSort)) :
    List (String × Script.Term) →
    Except String (ElabState × List (String × Nat × CoreTerm × SmtSort))
  | [] => .ok (st, [])
  | (nm, valExpr) :: rest => do
    let (st1, valT, valS) ← elabAstTerm st locals valExpr
    let vid := st1.nextVarId
    let st2 := { st1 with nextVarId := vid + 1 }
    let (st3, tail) ← elabLetBindings st2 locals rest
    .ok (st3, (nm, vid, valT, valS) :: tail)

/-- Process `(! body :named sym ...)` attributes, registering closed `:named` definitions. -/
def registerNamedAttrs (st : ElabState) (locals : List (String × Nat × SmtSort))
    (curT : CoreTerm) (curS : SmtSort) :
    List Script.Attr → Except String (ElabState × CoreTerm × SmtSort)
  | [] => .ok (st, curT, curS)
  | attr :: rest =>
    if attr.keyword == "named" then
      if !locals.isEmpty then
        .error "SMT-LIB ':named' annotation is only valid on closed terms"
      else
        match attr.value with
        | some (.atom sym _) =>
          if st.funMap.contains sym || st.defMap.contains sym then
            .error s!"duplicate ':named' symbol '{sym}'"
          else
            let dIdx := st.defCount
            let st' : ElabState :=
              { st with
                defMap := st.defMap.insert sym (dIdx, curS)
                defsRev := curT :: st.defsRev
                defCount := dIdx + 1 }
            registerNamedAttrs st' locals (.defRef dIdx curS) curS rest
        | _ => .error "':named' attribute requires a symbol name"
    else
      registerNamedAttrs st locals curT curS rest

end

/-- Register a declared first-order constant or function symbol in `ElabState`. -/
def registerDeclFun (st : ElabState) (name : String) (args : List SmtSort) (ret : SmtSort) :
    Except String ElabState :=
  if st.funMap.contains name || st.defMap.contains name then
    .error s!"duplicate function/constant declaration '{name}'"
  else if args.length ≥ 0x01000000 then
    .error s!"function '{name}' arity exceeds 24-bit wire limit"
  else
    let fIdx := st.funCount
    let fsig : FunSig := { args, ret }
    .ok { st with
          funsRev := fsig :: st.funsRev
          funCount := fIdx + 1
          funMap := st.funMap.insert name (fIdx, fsig) }

/-- Register a 0-arity term definition (`define-const`, 0-arity `define-fun`, `@t` `define`). -/
def registerZeroArityDef (st : ElabState) (name : String) (body : CoreTerm) (σ : SmtSort) :
    Except String ElabState :=
  if st.funMap.contains name || st.defMap.contains name then
    .error s!"duplicate definition '{name}'"
  else
    let dIdx := st.defCount
    .ok { st with
          defMap := st.defMap.insert name (dIdx, σ)
          defsRev := body :: st.defsRev
          defCount := dIdx + 1 }

/-- Elaborate a list of Bool assertion formulas (used by `assert` and `check-sat-assuming`). -/
def elabAssertList (st : ElabState) : List Script.Term → Except String ElabState
  | [] => .ok st
  | f :: fs => do
    let (st1, fT, fS) ← elabAstTerm st [] f
    if fS != .bool then
      .error "asserted formula must have Bool sort"
    else
      elabAssertList { st1 with assertsRev := fT :: st1.assertsRev } fs

/-- Elaborate one SMT-LIB 2.6 problem command, failing closed on imperative, higher-order,
recursive, datatype, or proof-only commands. -/
def elabCmd (st : ElabState) : Script.Cmd → Except String ElabState
  | .setLogic _ | .setInfo _ | .setOption _
  | .checkSat | .getProof | .getModel | .getUnsatCore | .getAssertions
  | .echo _ | .exit =>
    .ok st
  | .declareSort name arity =>
    if arity != 0 then
      .error s!"parameterized sort '(declare-sort {name} {arity})' is unsupported in v1"
    else if st.usortMap.contains name || st.sortAliasMap.contains name then
      .error s!"duplicate sort declaration '{name}'"
    else
      let uid := st.usorts
      .ok { st with usorts := uid + 1, usortMap := st.usortMap.insert name uid }
  | .defineSort name params body =>
    if !params.isEmpty then
      .error s!"parameterized '(define-sort {name} ...)' is unsupported in v1"
    else if st.usortMap.contains name || st.sortAliasMap.contains name then
      .error s!"duplicate sort definition '{name}'"
    else do
      let σ ← elabAstSort st body
      .ok { st with sortAliasMap := st.sortAliasMap.insert name σ }
  | .declareConst name sortExpr => do
    let ret ← elabAstSort st sortExpr
    registerDeclFun st name [] ret
  | .declareFun name argExprs retExpr => do
    let args ← elabAstSortList st argExprs
    let ret  ← elabAstSort st retExpr
    registerDeclFun st name args ret
  | .defineConst name sortExpr bodyExpr => do
    let wantS ← elabAstSort st sortExpr
    let (st1, bodyT, gotS) ← elabAstTerm st [] bodyExpr
    if gotS == wantS then registerZeroArityDef st1 name bodyT wantS
    else .error s!"'define-const {name}' sort mismatch"
  | .defineFun name [] retExpr bodyExpr => do
    let wantS ← elabAstSort st retExpr
    let (st1, bodyT, gotS) ← elabAstTerm st [] bodyExpr
    if gotS == wantS then registerZeroArityDef st1 name bodyT wantS
    else .error s!"'define-fun {name}' return sort mismatch"
  | .define name [] bodyExpr retOpt => do
    let (st1, bodyT, gotS) ← elabAstTerm st [] bodyExpr
    match retOpt with
    | none => registerZeroArityDef st1 name bodyT gotS
    | some retExpr =>
      let wantS ← elabAstSort st1 retExpr
      if gotS == wantS then registerZeroArityDef st1 name bodyT wantS
      else .error s!"'define {name}' sort mismatch"
  | .assert f =>
    elabAssertList st [f]
  | .checkSatAssuming fs =>
    elabAssertList st fs
  | .defineFun name (_ :: _) _ _ =>
    .error s!"parameterized 'define-fun {name}' is unsupported in PROB encoder"
  | .define name (_ :: _) _ _ =>
    .error s!"parameterized 'define {name}' is unsupported in PROB encoder"
  | .defineFunRec _ _ _ _ =>
    .error "'define-fun-rec' is outside SMT-LIB 2.6 first-order PROB fragment"
  | .declareDatatype _ _ | .declareDatatypes _ _ =>
    .error "algebraic datatypes are deferred to Phase 3"
  | .push _ | .pop _ | .reset | .resetAssertions =>
    .error "incremental push/pop/reset commands are unsupported in standalone PROB encoder"
  | .eval _ | .getValue _ =>
    .error "REPL 'eval'/'get-value' commands are unsupported in standalone PROB encoder"
  | .includeFile _ | .assume _ _ | .assumePush _ _ | .step _ | .stepPop _ | .declareRule _ _ _ =>
    .error "Eunoia/CPC proof commands are not valid in an SMT-LIB problem script"

/-- Fold `elabCmd` across all commands of `sc`. -/
def elabCmdList (st : ElabState) : List Script.Cmd → Except String ElabState
  | [] => .ok st
  | c :: cs => do
    let st' ← elabCmd st c
    elabCmdList st' cs

/-- Elaborate a parsed `Script.Script` into a typed `ScriptProblem` (rejecting wrapped `(get-proof)`
proof scripts and out-of-fragment commands fail-closed). -/
def elabScript (sc : Script.Script) : Except String ScriptProblem := do
  if sc.wrapped then
    .error "wrapped (get-proof) S-expression is a proof script, not an SMT-LIB problem"
  else
    let st ← elabCmdList {} sc.cmds
    .ok { sig      := { usorts := st.usorts, dts := 0, funs := st.funsRev.reverse }
          defs     := st.defsRev.reverse
          asserts  := st.assertsRev.reverse
          usortMap := st.usortMap.toList
          funMap   := st.funMap.toList.map fun (k, idx, _) => (k, idx)
          defMap   := st.defMap.toList.map fun (k, idx, s) => (k, idx, s) }

/-- Top-level semantic unsatisfiability of a parsed `Script.Script`: the script elaborates as a
valid first-order SMT-LIB 2.6 problem and no `SmtLib2.Model` satisfies its assertions. -/
def ScriptUnsat (sc : Script.Script) : Prop :=
  ∃ sp : ScriptProblem, elabScript sc = .ok sp ∧ sp.Unsat

/-! ## 3. Verified Hash-Consing `CPC1` `PROB` Compiler (`compileProblem`, `encodeProb`) -/

/-- Symbol/sort/definition ID map returned alongside `PROB` bytes for Stage-1 integration. -/
structure ProbIdMap where
  sortIds   : List (SmtSort × SortId)
  usortSyms : List (String × SortId)
  funSyms   : List (String × SymId)
  namedDefs : List (String × TermId)
  assertIds : Array TermId
  deriving Repr, Inhabited

mutual

/-- Collect all sorts mentioned inside a `CoreTerm` so `PROB.SORT` is populated upfront. -/
def collectTermSorts : CoreTerm → List SmtSort
  | .boolLit _ => [.bool]
  | .intLit _ => [.int]
  | .ratLit _ => [.real]
  | .bvLit w _ => [.bv w]
  | .strLit _ => [.char, .seq .char]
  | .boundVar _ σ => [σ]
  | .letBind _ val body => collectTermSorts val ++ collectTermSorts body
  | .defRef _ σ => [σ]
  | .funApp _ args => collectTermListSorts args
  | .forallT vars body | .existsT vars body =>
    .bool :: vars.map Prod.snd ++ collectTermSorts body
  | .indexedOp iop arg =>
    .int :: iop.outSort :: collectTermSorts arg
  | .theoryOp _ retSort args =>
    retSort :: collectTermListSorts args

/-- Collect all sorts across a `List CoreTerm`. -/
def collectTermListSorts : List CoreTerm → List SmtSort
  | [] => []
  | t :: ts => collectTermSorts t ++ collectTermListSorts ts

end

/-- Emit a fresh `.varSym` `SymRec` and its `.symRef` `NodeRec` (`ar = .symRef`). -/
def allocFreshVarNode (b : ProbBuilder) (σ : SmtSort) :
    Except String (ProbBuilder × Nat × TermId) := do
  let (b1, sortId) ← internSort σ b
  if b1.syms.size ≥ u32Limit || b1.nodes.size ≥ u32Limit then
    .error "CPC1 PROB symbol/node table exceeds u32 capacity"
  else
    let symNat := b1.syms.size
    let symId := UInt32.ofNat symNat
    let sr : SymRec :=
      { self := symId, kind := .varSym, arity := 0, retSort := sortId, argPoolOff := 0 }
    let b2 := { b1 with syms := b1.syms.push sr }
    let tid := UInt32.ofNat b2.nodes.size
    let nr : NodeRec :=
      { a0 := symId, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId }
    .ok ({ b2 with nodes := b2.nodes.push nr }, symNat, tid)

/-- Emit a quantifier binder node (`forallOp`/`existsOp`, always `.pooled` with `[v_1..v_m,
body]`). -/
def emitBinderNode (b : ProbBuilder) (op : NodeOp) (varTids : List TermId) (bodyTid : TermId)
    (boolSortId : SortId) : Except String (ProbBuilder × TermId) := do
  let children := varTids ++ [bodyTid]
  if varTids.isEmpty || !(children.all (fun c => c.toNat < b.nodes.size)) ||
      children.length ≥ u32Limit then
    .error "invalid binder child list"
  else
    let key := NodeCacheKey.opNode op.toUInt16 children boolSortId
    let (b1, off) ← pushPoolWords b children
    let nr : NodeRec :=
      { a0 := off, a1 := UInt32.ofNat children.length,
        op := op.toUInt16, ar := .pooled, sortId := boolSortId }
    pushNodeRec b1 key nr

/-- Lexical binding target during `CoreTerm → PROB.NODE` compilation. -/
inductive BindTarget where
  | dagVar (symId : Nat) (sort : SmtSort) (varTid : TermId)
  | dagLet (valTid : TermId)
  deriving DecidableEq, Repr, BEq

/-- Look up `vid` in the active lexical binding map `bmap`. -/
def lookupBindTarget? (bmap : List (Nat × BindTarget)) (vid : Nat) : Option BindTarget :=
  match bmap with
  | [] => none
  | (v, tgt) :: rest => if v == vid then some tgt else lookupBindTarget? rest vid

/-- Allocate fresh `.varSym` symbols & `.symRef` nodes for a quantifier binder variable list. -/
def allocBinderVars (b : ProbBuilder) (bmap : List (Nat × BindTarget)) :
    List (Nat × SmtSort) →
    Except String (ProbBuilder × List (Nat × SmtSort) × List TermId × List (Nat × BindTarget))
  | [] => .ok (b, [], [], bmap)
  | (vid, σ) :: rest => do
    if (lookupBindTarget? bmap vid).isSome then
      .error "duplicate lexical binder variable id"
    else
      let (b1, symNat, vTid) ← allocFreshVarNode b σ
      let bmap1 := (vid, .dagVar symNat σ vTid) :: bmap
      let (b2, dagVarsRest, tidsRest, bmap2) ← allocBinderVars b1 bmap1 rest
      .ok (b2, (symNat, σ) :: dagVarsRest, vTid :: tidsRest, bmap2)

/-- `NodeOp` and index numeral for a 1-index `IndexedOp` (`none` for 2-index `bvextract`). -/
def IndexedOp.singleIdxInfo? : IndexedOp → Option (NodeOp × Nat)
  | .bvextract _ _      => none
  | .bvZeroExtend k _   => some (.bvZeroExtend, k)
  | .bvSignExtend k _   => some (.bvSignExtend, k)
  | .bvRepeat k _       => some (.bvRepeat, k)
  | .bvRotateLeft k _   => some (.bvRotateLeft, k)
  | .bvRotateRight k _  => some (.bvRotateRight, k)
  | .intToBv w          => some (.intToBv, w)

mutual

/-- Compile a `CoreTerm` into hash-consed `PROB` DAG records, returning `(b', tid)`. -/
def compileCoreTerm (sig : Sig) (defTids : Array TermId)
    (bmap : List (Nat × BindTarget)) (b : ProbBuilder) :
    CoreTerm → Except String (ProbBuilder × TermId)
  | .boolLit flag => do
    let (b1, boolSid) ← internSort .bool b
    emitOpNode b1 (if flag then .boolTrue else .boolFalse) [] boolSid
  | .intLit z =>
    emitIntConstant b z
  | .ratLit q => do
    let (b1, realSid) ← internSort .real b
    match ratToLimbsLE? q with
    | some limbs => emitLitNode b1 .realLit limbs realSid
    | none => .error "rational literal limb length exceeds encoding limit"
  | .bvLit w val =>
    if 1 ≤ w && w < maxBvWidth && val < 2 ^ w then do
      let (b1, bvSid) ← internSort (.bv w) b
      emitLitNode b1 .bvLit (bvNatToLimbsLE w val) bvSid
    else
      .error "BitVec literal out of range"
  | .strLit cs => do
    let (b1, strSid) ← internSort (.seq .char) b
    emitLitNode b1 .strLit (strToLimbsLE cs) strSid
  | .boundVar vid σ =>
    match lookupBindTarget? bmap vid with
    | some (.dagLet valTid) =>
      if valTid.toNat < b.nodes.size then .ok (b, valTid)
      else .error "let TermId out of bounds"
    | some (.dagVar _ varSort varTid) =>
      if varSort == σ && varTid.toNat < b.nodes.size then .ok (b, varTid)
      else .error "bound variable sort or TermId mismatch"
    | none =>
      .error "unbound lexical variable in CoreTerm"
  | .letBind vid val body =>
    if (lookupBindTarget? bmap vid).isSome then
      .error "duplicate lexical let variable id"
    else do
      let (b1, valTid) ← compileCoreTerm sig defTids bmap b val
      compileCoreTerm sig defTids ((vid, .dagLet valTid) :: bmap) b1 body
  | .defRef dIdx _ =>
    if h : dIdx < defTids.size then
      let tid := defTids[dIdx]
      if tid.toNat < b.nodes.size then .ok (b, tid)
      else .error "definition TermId out of bounds"
    else
      .error "definition index out of bounds"
  | .funApp fIdx args =>
    if hf : fIdx < sig.funs.length then do
      let fsig := sig.funs.get ⟨fIdx, hf⟩
      let (b1, argTids) ← compileCoreTermList sig defTids bmap b args
      let (b2, retSid) ← internSort fsig.ret b1
      if argTids.length != fsig.args.length || fIdx ≥ u32Limit then
        .error "function application arity mismatch"
      else if argTids.isEmpty then
        emitFunRefNode b2 (UInt32.ofNat fIdx) retSid
      else
        emitFunAppNode b2 (UInt32.ofNat fIdx) argTids retSid
    else
      .error "function index out of bounds"
  | .forallT vars body => do
    let (b1, boolSid) ← internSort .bool b
    let (b2, _, varTids, bmap') ← allocBinderVars b1 bmap vars
    let (b3, bodyTid) ← compileCoreTerm sig defTids bmap' b2 body
    emitBinderNode b3 .forallOp varTids bodyTid boolSid
  | .existsT vars body => do
    let (b1, boolSid) ← internSort .bool b
    let (b2, _, varTids, bmap') ← allocBinderVars b1 bmap vars
    let (b3, bodyTid) ← compileCoreTerm sig defTids bmap' b2 body
    emitBinderNode b3 .existsOp varTids bodyTid boolSid
  | .indexedOp iop arg => do
    let (b1, outSid) ← internSort iop.outSort b
    match iop, iop.singleIdxInfo? with
    | .bvextract hi lo, _ =>
      let (b2, hiTid)  ← emitIntConstant b1 (Int.ofNat hi)
      let (b3, loTid)  ← emitIntConstant b2 (Int.ofNat lo)
      let (b4, argTid) ← compileCoreTerm sig defTids bmap b3 arg
      emitOpNode b4 .bvextract [hiTid, loTid, argTid] outSid
    | _, some (op, idx) =>
      let (b2, idxTid) ← emitIntConstant b1 (Int.ofNat idx)
      let (b3, argTid) ← compileCoreTerm sig defTids bmap b2 arg
      emitOpNode b3 op [idxTid, argTid] outSid
    | _, none =>
      .error "unreachable indexedOp"
  | .theoryOp op retSort args =>
    if isBinderNodeOp op || isIndexedNodeOp op || isNonOpNodeTag op then
      .error "invalid theoryOp opcode"
    else do
      let (b1, argTids) ← compileCoreTermList sig defTids bmap b args
      let (b2, retSid)  ← internSort retSort b1
      emitOpNode b2 op argTids retSid

/-- Compile a `List CoreTerm` left-to-right. -/
def compileCoreTermList (sig : Sig) (defTids : Array TermId)
    (bmap : List (Nat × BindTarget)) (b : ProbBuilder) :
    List CoreTerm → Except String (ProbBuilder × List TermId)
  | [] => .ok (b, [])
  | t :: ts => do
    let (b1, tid)  ← compileCoreTerm sig defTids bmap b t
    let (b2, tids) ← compileCoreTermList sig defTids bmap b1 ts
    .ok (b2, tid :: tids)

end

/-- Sequentially compile top-level `sp.defs` into `defTids : Array TermId`. -/
def compileCoreDefs (sig : Sig) (b : ProbBuilder) :
    List CoreTerm → Array TermId → Except String (ProbBuilder × Array TermId)
  | [], acc => .ok (b, acc)
  | d :: ds, acc => do
    let (b1, tid) ← compileCoreTerm sig acc [] b d
    compileCoreDefs sig b1 ds (acc.push tid)

/-- Assemble a `Prob` from `b` and `assertIds` and verify `p.checkWf` and signature prefix. -/
def finalizeProb (spSig : Sig) (b : ProbBuilder) (assertIds : Array TermId) :
    Except String Prob :=
  if b.sorts.size ≥ u32Limit || b.syms.size ≥ u32Limit || b.nodes.size ≥ u32Limit ||
      b.pool.size ≥ u32Limit || b.lits.size ≥ u32Limit || assertIds.size ≥ u32Limit then
    .error "CPC1 PROB section count exceeds u32 capacity"
  else
    let hdr0 : ProbHeader :=
      { magic := probMagic, version := formatVersion,
        nSorts := UInt32.ofNat b.sorts.size, nSyms := UInt32.ofNat b.syms.size,
        nNodes := UInt32.ofNat b.nodes.size, nPool := UInt32.ofNat b.pool.size,
        nLit := UInt32.ofNat b.lits.size, nAsserts := UInt32.ofNat assertIds.size,
        nLemmas := 0, nDt := 0, probBytes := 0, romBytes := 0 }
    let totalBytes := hdr0.layout.totalBytes
    if totalBytes ≥ u32Limit then
      .error "CPC1 PROB byte length exceeds u32 capacity"
    else
      let hdr := { hdr0 with probBytes := UInt32.ofNat totalBytes }
      let p : Prob :=
        { header := hdr, sorts := b.sorts, syms := b.syms, nodes := b.nodes,
          pool := b.pool, lits := b.lits, asserts := assertIds, lemmas := #[], dt := #[] }
      if p.checkWf && checkDeclaredFunSymsB spSig p then
        .ok p
      else
        .error "internal: assembled PROB failed Wf or signature consistency check"

/-- Compile an elaborated `ScriptProblem` into `(Prob, ProbIdMap)`. -/
def compileProblem (sp : ScriptProblem) : Except String (Prob × ProbIdMap) := do
  let b0 ← internDeclaredUsorts {} 0 sp.sig.usorts
  let funSorts := sp.sig.funs.foldr (fun f acc => f.ret :: (f.args ++ acc)) []
  let termSorts := collectTermListSorts sp.defs ++ collectTermListSorts sp.asserts
  let (b1, _) ← internSortList b0 (.bool :: .int :: (funSorts ++ termSorts))
  let b2 ← internDeclaredFuns b1 sp.sig.funs
  let (b3, defTids) ← compileCoreDefs sp.sig b2 sp.defs #[]
  let (b4, assertTids) ← compileCoreTermList sp.sig defTids [] b3 sp.asserts
  let assertArr := assertTids.toArray
  let p ← finalizeProb sp.sig b4 assertArr
  let idMap : ProbIdMap :=
    { sortIds := b4.sortMap.toList
      usortSyms := sp.usortMap.filterMap fun (nm, uid) =>
        b4.sortMap[SmtSort.usort uid]?.map fun sid => (nm, sid)
      funSyms := sp.funMap.map fun (nm, fIdx) => (nm, UInt32.ofNat fIdx)
      namedDefs := sp.defMap.filterMap fun (nm, dIdx, _) =>
        defTids[dIdx]?.map fun tid => (nm, tid)
      assertIds := assertArr }
  .ok (p, idMap)

/-- Verified problem encoder returning `(PROB ByteArray, ProbIdMap)`. -/
def encodeProbFull (sc : Script.Script) : Except String (ByteArray × ProbIdMap) := do
  let sp ← elabScript sc
  let (p, idMap) ← compileProblem sp
  .ok (p.toByteArray, idMap)

/-- Verified `Script → PROB ByteArray` encoder (Ruling 3a). -/
def encodeProb (sc : Script.Script) : Except String ByteArray := do
  let (bs, _) ← encodeProbFull sc
  .ok bs

/-- Parse raw `.smt2` bytes via `Script.parseScriptBytes` and encode to `CPC1` `PROB` bytes. -/
def encodeProbFromSmt2Bytes (smt2 : ByteArray) : Except String ByteArray := do
  match Script.parseScriptBytes smt2 with
  | .error e => .error (toString e)
  | .ok sc => encodeProb sc

/-! ## 4. Monotonic Arena Invariants & `encodeProb_spec` (`<= std3`) -/

/-- Correspondence between top-level compiled `defTids` in `p` and `defVals` in `M`. -/
def DefRel {spSig : Sig} (p : Prob)
    (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
    (M : Model spSig) (b : ProbBuilder)
    (defTids : Array TermId) (defVals : Array (DynVal M.R M.U M.D))
    (dagEnv : VarEnv M.R M.U M.D) : Prop :=
  defTids.size = defVals.size ∧
  ∀ d (hd : d < defTids.size),
    defTids[d].toNat < b.nodes.size ∧
    defVals[d]? = some (p.evalNode (liftModel hPfx M) defTids[d].toNat dagEnv)

/-- Correspondence between active AST lexical bindings (`bmap`, `astEnv`) and `PROB` (`dagEnv`). -/
def BMapRel {spSig : Sig} (p : Prob)
    (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
    (M : Model spSig) (b : ProbBuilder)
    (bmap : List (Nat × BindTarget))
    (astEnv : AstEnv M.R M.U M.D) (dagEnv : VarEnv M.R M.U M.D) : Prop :=
  ∀ vid,
    match lookupBindTarget? bmap vid with
    | none => True
    | some (.dagLet valTid) =>
      valTid.toNat < b.nodes.size ∧
      astEnv vid = some (p.evalNode (liftModel hPfx M) valTid.toNat dagEnv)
    | some (.dagVar symNat varSort varTid) =>
      symNat < b.syms.size ∧
      varTid.toNat < b.nodes.size ∧
      p.varBinderAt? varTid.toNat = some (symNat, varSort) ∧
      p.evalNode (liftModel hPfx M) varTid.toNat dagEnv =
        (astEnv vid).getD ⟨varSort, M.defaultVal varSort⟩

end

public section

private theorem bmapRel_mono {spSig : Sig} {p : Prob}
    {hPfx : p.sig.funs.take spSig.funs.length = spSig.funs}
    {M : Model spSig} {b₁ b₂ : ProbBuilder}
    {bmap : List (Nat × BindTarget)}
    {astEnv : AstEnv M.R M.U M.D} {dagEnv : VarEnv M.R M.U M.D}
    (hext : BuilderExtends b₁ b₂)
    (hrel : BMapRel p hPfx M b₁ bmap astEnv dagEnv) :
    BMapRel p hPfx M b₂ bmap astEnv dagEnv := by
  intro vid
  have hv := hrel vid
  cases hlk : lookupBindTarget? bmap vid with
  | none => trivial
  | some tgt =>
    rw [hlk] at hv
    cases tgt with
    | dagLet valTid =>
      exact ⟨Nat.lt_of_lt_of_le hv.1 hext.2.2.1.1, hv.2⟩
    | dagVar symNat varSort varTid =>
      exact ⟨Nat.lt_of_lt_of_le hv.1 hext.2.1.1,
             Nat.lt_of_lt_of_le hv.2.1 hext.2.2.1.1, hv.2.2.1, hv.2.2.2⟩

private theorem defRel_mono {spSig : Sig} {p : Prob}
    {hPfx : p.sig.funs.take spSig.funs.length = spSig.funs}
    {M : Model spSig} {b₁ b₂ : ProbBuilder}
    {defTids : Array TermId} {defVals : Array (DynVal M.R M.U M.D)}
    {dagEnv : VarEnv M.R M.U M.D}
    (hext : BuilderExtends b₁ b₂)
    (hdef : DefRel p hPfx M b₁ defTids defVals dagEnv) :
    DefRel p hPfx M b₂ defTids defVals dagEnv :=
  ⟨hdef.1, fun d hd => ⟨Nat.lt_of_lt_of_le (hdef.2 d hd).1 hext.2.2.1.1, (hdef.2 d hd).2⟩⟩

/-! ### Quantifier Binder & Factored Case Lemmas -/

private theorem allocFreshVarNode_spec {b b' : ProbBuilder} {σ : SmtSort}
    {symNat : Nat} {vTid : TermId} (hsb : BuilderSymBound b)
    (h : allocFreshVarNode b σ = .ok (b', symNat, vTid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧
    symNat = b.syms.size ∧ symNat < b'.syms.size ∧
    b.nodes.size = vTid.toNat ∧ vTid.toNat < b'.nodes.size ∧
    ∀ {spSig : Sig} (p : Prob) (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
      (M : Model spSig),
      MatchesFinal b' p →
      p.varBinderAt? vTid.toNat = some (symNat, σ) ∧
      (∀ env : VarEnv M.R M.U M.D,
        p.evalNode (liftModel hPfx M) vTid.toNat env =
          ⟨σ, (env symNat σ).getD (M.defaultVal σ)⟩) := by
  unfold allocFreshVarNode at h
  simp only [bind, Except.bind] at h
  cases hs : internSort σ b with
  | error _ => simp [hs] at h
  | ok p1 =>
    rcases p1 with ⟨b1, sortId⟩
    simp only [hs] at h
    rcases internSort_spec σ b hs with ⟨hext1, hsym1, hnod1, hsidLt1, hsidVal1⟩
    by_cases hcap : b1.syms.size ≥ u32Limit || b1.nodes.size ≥ u32Limit
    · simp [hcap] at h
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcap
      have hsymU32 : (UInt32.ofNat b1.syms.size).toNat = b1.syms.size :=
        Nat.mod_eq_of_lt (Nat.lt_of_not_le hcap.1)
      have hnodU32 : (UInt32.ofNat b1.nodes.size).toNat = b1.nodes.size :=
        Nat.mod_eq_of_lt (Nat.lt_of_not_le hcap.2)
      let srVal : SymRec :=
        { self := UInt32.ofNat b1.syms.size, kind := .varSym,
          arity := 0, retSort := sortId, argPoolOff := 0 }
      let nrVal : NodeRec :=
        { a0 := UInt32.ofNat b1.syms.size, a1 := 0,
          op := NodeOp.symRef.toUInt16, ar := .symRef, sortId }
      have hsb1 := symBound_of_eq_nodes_syms hsb hsym1 hnod1
      have hsb' : BuilderSymBound
          { b1 with syms := b1.syms.push srVal, nodes := b1.nodes.push nrVal } := by
        intro j hj r hr
        dsimp only at hj hr ⊢
        rw [Array.size_push] at hj
        by_cases hlt : j < b1.nodes.size
        · have hne : j ≠ b1.nodes.size := Nat.ne_of_lt hlt
          simp only [Array.getElem?_push, hne, ↓reduceIte] at hr
          rw [Array.size_push]
          exact fun har => Nat.lt_trans (hsb1 j hlt r hr har) (Nat.lt_succ_self _)
        · have heq : j = b1.nodes.size := by omega
          subst heq
          simp only [Array.getElem?_push, ↓reduceIte, Option.some.injEq] at hr
          subst hr
          intro _; dsimp [nrVal]; rw [Array.size_push, hsymU32]; exact Nat.lt_succ_self _
      have hext2 : BuilderExtends b1
          { b1 with syms := b1.syms.push srVal, nodes := b1.nodes.push nrVal } :=
        ⟨arrayPrefix_refl _, arrayPrefix_push _ _, arrayPrefix_push _ _,
         arrayPrefix_refl _, arrayPrefix_refl _⟩
      refine ⟨builderExtends_trans hext1 hext2, hsb', congrArg Array.size hsym1,
              by simp, by rw [← congrArg Array.size hnod1, hnodU32], by simp [hnodU32], ?_⟩
      intro spSig p hPfx M hmf
      have hmf1 : MatchesFinal b1 p := matchesFinal_of_extends hext2 hmf
      have hpSort : p.sortOf sortId.toNat = σ := by
        rw [sortOf_eq_of_matchesFinal hmf1 hsidLt1, hsidVal1]
      have hsymLt' : b1.syms.size <
          ({ b1 with syms := b1.syms.push srVal,
                     nodes := b1.nodes.push nrVal } : ProbBuilder).syms.size := by simp
      have hnodLt' : (UInt32.ofNat b1.nodes.size).toNat <
          ({ b1 with syms := b1.syms.push srVal,
                     nodes := b1.nodes.push nrVal } : ProbBuilder).nodes.size := by
        simp [hnodU32]
      have hpSym := hmf.2.1.2 b1.syms.size hsymLt'
      dsimp only at hpSym; rw [Array.getElem_push_eq] at hpSym
      have hpNode := hmf.2.2.1.2 (UInt32.ofNat b1.nodes.size).toNat hnodLt'
      dsimp only at hpNode
      have hpushEq : (b1.nodes.push nrVal)[(UInt32.ofNat b1.nodes.size).toNat]'hnodLt' = nrVal := by
        simp [hnodU32]
      rw [hpushEq] at hpNode
      have hns : p.nodeSort (UInt32.ofNat b1.nodes.size).toNat = σ := by
        unfold Prob.nodeSort; rw [hpNode]; exact hpSort
      constructor
      · unfold Prob.varBinderAt?
        rw [hpNode]; simp only [bind, Option.bind, nrVal, hsymU32, hpSym]
        have harF : (ArityCode.symRef != .symRef ||
            NodeOp.symRef.toUInt16 != NodeOp.symRef.toUInt16 ||
            (0 : UInt32) != 0) = false := rfl
        have hkT : (SymKind.varSym == .varSym && (0 : UInt32) == 0 &&
            sortId == sortId) = true := by
          simp [show (SymKind.varSym == .varSym) = true from rfl]
        rw [harF, hkT]; simp [hpSort]
      · intro env
        rw [Prob.evalNode_eq p (liftModel hPfx M) (UInt32.ofNat b1.nodes.size).toNat env]
        unfold evalNodeStep; dsimp only; rw [hns, hpNode]
        have hpSymLt : b1.syms.size < p.syms.size := Nat.lt_of_lt_of_le hsymLt' hmf.2.1.1
        have hpSymGet : p.syms[b1.syms.size] = srVal :=
          Option.some.inj ((Array.getElem?_eq_getElem hpSymLt).symm.trans hpSym)
        have hkv : (SymKind.varSym == .varSym) = true := rfl
        simp [nrVal, srVal, NodeOp.ofUInt16?_toUInt16, hsymU32, hpSymLt, hpSymGet, hkv]
        rfl

private theorem allocBinderVars_spec {b b' : ProbBuilder} {bmap bmap' : List (Nat × BindTarget)}
    {vars : List (Nat × SmtSort)} {dagVars : List (Nat × SmtSort)} {varTids : List TermId}
    (hsb : BuilderSymBound b)
    (h : allocBinderVars b bmap vars = .ok (b', dagVars, varTids, bmap')) :
    BuilderExtends b b' ∧
    BuilderSymBound b' ∧
    varTids.length = vars.length ∧
    (∀ vt ∈ varTids, vt.toNat < b'.nodes.size) ∧
    (∀ {spSig : Sig} (p : Prob) (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
       (M : Model spSig) (defTids : Array TermId) (defVals : Array (DynVal M.R M.U M.D)),
       MatchesFinal b' p →
       p.resolveBinderVars? (varTids.map UInt32.toNat) = some dagVars ∧
       ∀ {kAst : AstEnv M.R M.U M.D → Prop} {kDag : VarEnv M.R M.U M.D → Prop}
         {astEnv : AstEnv M.R M.U M.D} {dagEnv : VarEnv M.R M.U M.D},
         BMapRel p hPfx M b bmap astEnv dagEnv →
         DefRel p hPfx M b defTids defVals dagEnv →
         (∀ aEnv dEnv,
           BMapRel p hPfx M b' bmap' aEnv dEnv →
           DefRel p hPfx M b' defTids defVals dEnv →
           (kDag dEnv ↔ kAst aEnv)) →
         (evalForallVars dagVars kDag dagEnv ↔ evalAstForall vars kAst astEnv) ∧
         (evalExistsVars dagVars kDag dagEnv ↔ evalAstExists vars kAst astEnv)) := by
  induction vars generalizing b bmap dagVars varTids with
  | nil =>
    simp only [allocBinderVars, Prod.mk.injEq, Except.ok.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨builderExtends_refl b, hsb, rfl, fun _ h => by simp at h, ?_⟩
    intro spSig p hPfx M defTids defVals _
    exact ⟨rfl, fun hbm hdf hbody => ⟨hbody _ _ hbm hdf, hbody _ _ hbm hdf⟩⟩
  | cons vp rest ih =>
    rcases vp with ⟨vid, σ⟩
    simp only [allocBinderVars, bind, Except.bind] at h
    by_cases hdup : (lookupBindTarget? bmap vid).isSome
    · simp [hdup] at h
    · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
      cases ha1 : allocFreshVarNode b σ with
      | error _ => simp [ha1] at h
      | ok t1 =>
        rcases t1 with ⟨b1, symNat, vTid⟩
        simp only [ha1] at h
        cases ha2 : allocBinderVars b1 ((vid, .dagVar symNat σ vTid) :: bmap) rest with
        | error _ => simp [ha2] at h
        | ok t2 =>
          rcases t2 with ⟨b2, dagRest, tidsRest, bmap2⟩
          simp only [ha2, Prod.mk.injEq, Except.ok.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          rcases allocFreshVarNode_spec hsb ha1 with
            ⟨hext1, hsb1, hsymEq, hsymLt1, _, hvTidLt1, hvP⟩
          rcases ih hsb1 ha2 with ⟨hext2, hsb2, hlenRest, hallTidsRest, hrestP⟩
          refine ⟨builderExtends_trans hext1 hext2, hsb2, by simp [hlenRest], ?_, ?_⟩
          · intro vt hvt
            rcases List.mem_cons.mp hvt with rfl | hvt
            · exact Nat.lt_of_lt_of_le hvTidLt1 hext2.2.2.1.1
            · exact hallTidsRest vt hvt
          · intro spSig p hPfx M defTids defVals hmf
            have hmf1 : MatchesFinal b1 p := matchesFinal_of_extends hext2 hmf
            rcases hvP p hPfx M hmf1 with ⟨hvBind, hvEval⟩
            rcases hrestP p hPfx M defTids defVals hmf with ⟨hresRest, hquantRest⟩
            refine ⟨by simp [Prob.resolveBinderVars?, hvBind, hresRest], ?_⟩
            intro kAst kDag astEnv dagEnv hbm hdf hbody
            have hno0 : NoVarGe p b.nodes.size symNat := by
              rw [hsymEq]; exact noVarGe_of_symBound hsb (matchesFinal_of_extends hext1 hmf1)
            have hstepEnv : ∀ val : Value M.R M.U M.D σ,
                BMapRel p hPfx M b1 ((vid, .dagVar symNat σ vTid) :: bmap)
                  (astEnv.bind vid ⟨σ, val⟩) (dagEnv.bind symNat σ val) ∧
                DefRel p hPfx M b1 defTids defVals (dagEnv.bind symNat σ val) := by
              intro val
              have hag : EnvAgreeBelow symNat dagEnv (dagEnv.bind symNat σ val) := by
                intro v' hv' σ'
                simp [VarEnv.bind, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hv')]
              constructor
              · intro v'
                unfold lookupBindTarget?
                by_cases hvv : vid == v'
                · have hvEq : vid = v' := beq_iff_eq.mp hvv; subst hvEq
                  simp only [beq_self_eq_true, ↓reduceIte]
                  refine ⟨hsymLt1, hvTidLt1, hvBind, ?_⟩
                  rw [hvEval (dagEnv.bind symNat σ val)]
                  simp [VarEnv.bind, AstEnv.bind]
                · have hvvF : (vid == v') = false := Bool.eq_false_iff.mpr hvv
                  have hv'vF : (v' == vid) = false :=
                    beq_eq_false_iff_ne.mpr (fun h => hvv (beq_iff_eq.mpr h.symm))
                  rw [hvvF]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have hold := hbm v'
                  cases hlk' : lookupBindTarget? bmap v' with
                  | none => trivial
                  | some tgt =>
                    rw [hlk'] at hold
                    cases tgt with
                    | dagLet valTid =>
                      refine ⟨Nat.lt_of_lt_of_le hold.1 hext1.2.2.1.1, ?_⟩
                      simp only [AstEnv.bind, hv'vF, Bool.false_eq_true, ↓reduceIte]
                      rw [hold.2,
                          Prob.evalNode_env_agree (p := p) (M := liftModel hPfx M) hno0 hold.1 hag]
                    | dagVar sN vS vT =>
                      refine ⟨Nat.lt_of_lt_of_le hold.1 hext1.2.1.1,
                              Nat.lt_of_lt_of_le hold.2.1 hext1.2.2.1.1, hold.2.2.1, ?_⟩
                      simp only [AstEnv.bind, hv'vF, Bool.false_eq_true, ↓reduceIte]
                      rw [← hold.2.2.2,
                          ← Prob.evalNode_env_agree (p := p) (M := liftModel hPfx M)
                              hno0 hold.2.1 hag]
              · refine ⟨hdf.1, fun d hd => ?_⟩
                rcases hdf.2 d hd with ⟨hdLt, hdEq⟩
                refine ⟨Nat.lt_of_lt_of_le hdLt hext1.2.2.1.1, ?_⟩
                rw [hdEq,
                    Prob.evalNode_env_agree (p := p) (M := liftModel hPfx M) hno0 hdLt hag]
            exact ⟨by
                     simp only [evalForallVars, evalAstForall]
                     exact ⟨fun h val =>
                              ((hquantRest (hstepEnv val).1 (hstepEnv val).2 hbody).1).mp (h val),
                            fun h val =>
                              ((hquantRest (hstepEnv val).1 (hstepEnv val).2 hbody).1).mpr (h val)⟩,
                   by
                     simp only [evalExistsVars, evalAstExists]
                     exact ⟨fun ⟨val, hv⟩ =>
                              ⟨val, ((hquantRest (hstepEnv val).1 (hstepEnv val).2 hbody).2).mp hv⟩,
                            fun ⟨val, hv⟩ =>
                              ⟨val, ((hquantRest (hstepEnv val).1 (hstepEnv val).2 hbody).2).mpr
                                hv⟩⟩⟩

private theorem exists_init_last {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ (init : List α) (last : α), xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: zs, _ =>
    let ⟨init, last, h⟩ := exists_init_last (y :: zs) (by simp)
    ⟨x :: init, last, by simp [h]⟩

private theorem emitBinderNode_spec {b b' : ProbBuilder} {op : NodeOp}
    {varTids : List TermId} {bodyTid : TermId} {boolSid : SortId} {tid : TermId}
    (hsb : BuilderSymBound b)
    (h : emitBinderNode b op varTids bodyTid boolSid = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    ∀ p : Prob, MatchesFinal b' p →
      ∃ r : NodeRec,
        p.nodes[tid.toNat]? = some r ∧
        r.ar = .pooled ∧ r.op = op.toUInt16 ∧ r.sortId = boolSid ∧
        ∃ (bVars : List { c : Nat // c < tid.toNat }) (bBody : { c : Nat // c < tid.toNat }),
          extractBoundedPoolChildren? p.pool tid.toNat r.a0.toNat r.a1.toNat =
            some (bVars ++ [bBody]) ∧
          bVars.map Subtype.val = varTids.map UInt32.toNat ∧
          bBody.1 = bodyTid.toNat := by
  unfold emitBinderNode at h; dsimp only at h
  by_cases hbad : (varTids.isEmpty ||
      !((varTids ++ [bodyTid]).all (fun c => c.toNat < b.nodes.size)) ||
      decide ((varTids ++ [bodyTid]).length ≥ u32Limit)) = true
  · rw [hbad] at h; simp at h
  · simp only [Bool.not_eq_true] at hbad; rw [hbad] at h
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at hbad
    let cs := varTids ++ [bodyTid]
    have hallB : ∀ c ∈ cs, c.toNat < b.nodes.size := by
      have hall := List.all_eq_true.mp hbad.1.2
      intro c hc; exact of_decide_eq_true (hall c hc)
    have hlenLt : cs.length < u32Limit := Nat.lt_of_not_le hbad.2
    cases hp1 : pushPoolWords b (varTids ++ [bodyTid]) with
    | error _ => simp [hp1] at h
    | ok p1 =>
      rcases p1 with ⟨b1, off⟩
      simp only [hp1] at h
      rcases pushPoolWords_spec hp1 with ⟨hext1, hsym1, hnod1, _, hoffLim, hget1⟩
      have hsb1 := symBound_of_eq_nodes_syms hsb hsym1 hnod1
      rcases pushNodeRec_spec hsb1 (fun har => by simp at har) h with
        ⟨hext2, hsb2, _, htidEq, htidLt, hrecOpt⟩
      have ha1Nat : (UInt32.ofNat cs.length).toNat = cs.length := Nat.mod_eq_of_lt hlenLt
      refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, fun p hmf => ?_⟩
      have hmf1 : MatchesFinal b1 p := matchesFinal_of_extends hext2 hmf
      have hbNode := Option.some.inj ((Array.getElem?_eq_getElem htidLt).symm.trans hrecOpt)
      have hpNode := hmf.2.2.1.2 tid.toNat htidLt
      rw [hbNode] at hpNode
      have hpoolP : ∀ j < cs.length, p.pool[off.toNat + j]? = cs[j]? := by
        intro j hj
        have hjB1 : off.toNat + j < b1.pool.size := by dsimp only [cs] at hj; omega
        have h1 := hget1 j hj; rw [Array.getElem?_eq_getElem hjB1] at h1
        rw [hmf1.2.2.2.1.2 _ hjB1, h1]
      have hallTid : ∀ c ∈ cs, c.toNat < tid.toNat := by
        intro c hc; rw [htidEq, hnod1]; exact hallB c hc
      rcases extractBoundedPoolChildren?_of_getElem hpoolP hallTid with ⟨bcs, hbcs, hmapVal⟩
      have hbcsLen : bcs.length = varTids.length + 1 := by
        have := congrArg List.length hmapVal; simpa [cs] using this
      have hbcsNe : bcs ≠ [] := by intro he; rw [he] at hbcsLen; simp at hbcsLen
      rcases exists_init_last bcs hbcsNe with ⟨bVars, bBody, rfl⟩
      simp only [cs, List.map_append, List.map_cons, List.map_nil] at hmapVal
      refine ⟨{ a0 := off, a1 := UInt32.ofNat cs.length,
                op := op.toUInt16, ar := .pooled, sortId := boolSid },
              hpNode, rfl, rfl, rfl, bVars, bBody, ?_,
              List.append_inj_left' hmapVal (by simp),
              List.singleton_inj.mp (List.append_inj_right' hmapVal (by simp))⟩
      dsimp only; rw [ha1Nat]; exact hbcs

private theorem checkDeclaredFunSyms_props {spSig : Sig} {p : Prob}
    (hchk : checkDeclaredFunSymsB spSig p = true) :
    p.sig.funs.take spSig.funs.length = spSig.funs ∧
    ∀ fIdx (hf : fIdx < spSig.funs.length),
      ∃ hps : fIdx < p.syms.size,
        p.syms[fIdx].kind = .funSym ∧
        p.syms[fIdx].arity.toNat = (spSig.funs.get ⟨fIdx, hf⟩).args.length := by
  unfold checkDeclaredFunSymsB at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
  refine ⟨hchk.1, fun fIdx hf => ?_⟩
  have hk := hchk.2 fIdx hf
  rw [List.getElem?_eq_getElem hf] at hk
  cases hpsOpt : p.syms[fIdx]? with
  | none => rw [hpsOpt] at hk; simp at hk
  | some sym =>
    rw [hpsOpt] at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    have hpsLt : fIdx < p.syms.size := by
      cases hdec : decide (fIdx < p.syms.size) with
      | true => exact of_decide_eq_true hdec
      | false =>
        rw [Array.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hdec))] at hpsOpt
        cases hpsOpt
    have hsymEq : p.syms[fIdx] = sym :=
      Option.some.inj ((Array.getElem?_eq_getElem hpsLt).symm.trans hpsOpt)
    exact ⟨hpsLt, by rw [hsymEq]; exact symKind_beq_eq_true hk.1, by rw [hsymEq]; exact hk.2⟩

private theorem evalPureOp?_of_not_indexed {sig : Sig} (p : Prob) (M : Model sig)
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (vals : List (DynVal M.R M.U M.D)) (hni : isIndexedNodeOp op = false) :
    evalPureOp? p M op declSort children vals =
      evalTheoryOp? (toTheoryModel M) op declSort vals := by
  cases op <;> first | rfl | simp [isIndexedNodeOp] at hni

private theorem liftModel_sym_apply_eq {spSig : Sig} {p : Prob}
    (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
    (M : Model spSig) {k fIdx : Nat} (hk : k < p.sig.funs.length)
    (hf : fIdx < spSig.funs.length) (hkEq : k = fIdx)
    (vals : List (DynVal M.R M.U M.D)) :
    (do let a ← castDynArgs? (p.sig.funs.get ⟨k, hk⟩).args vals
        some (⟨(p.sig.funs.get ⟨k, hk⟩).ret, (liftModel hPfx M).symApply ⟨k, hk⟩ a⟩ :
              DynVal M.R M.U M.D)).getD
        ⟨(spSig.funs.get ⟨fIdx, hf⟩).ret,
         (liftModel hPfx M).defaultVal (spSig.funs.get ⟨fIdx, hf⟩).ret⟩ =
    ((castDynArgs? (spSig.funs.get ⟨fIdx, hf⟩).args vals).map fun a =>
      (⟨(spSig.funs.get ⟨fIdx, hf⟩).ret, M.symApply ⟨fIdx, hf⟩ a⟩ :
        DynVal M.R M.U M.D)).getD
      ⟨(spSig.funs.get ⟨fIdx, hf⟩).ret,
       M.defaultVal (spSig.funs.get ⟨fIdx, hf⟩).ret⟩ := by
  subst hkEq
  have hstep : ∀ {fs1 fs2 : FunSig} (heq : fs2 = fs1)
      (fn1 : FunVal M.R M.U M.D fs1.args fs1.ret)
      (fn2 : FunVal M.R M.U M.D fs2.args fs2.ret),
      @Eq.ndrec FunSig fs2 (fun fs => FunVal M.R M.U M.D fs.args fs.ret) fn2 fs1 heq = fn1 →
      (do let a ← castDynArgs? fs1.args vals
          some (⟨fs1.ret, fn1.apply a⟩ : DynVal M.R M.U M.D)).getD
        ⟨fs2.ret, M.defaultVal fs2.ret⟩ =
      ((castDynArgs? fs2.args vals).map fun a =>
        (⟨fs2.ret, fn2.apply a⟩ : DynVal M.R M.U M.D)).getD
        ⟨fs2.ret, M.defaultVal fs2.ret⟩ := by
    intro fs1 fs2 heq fn1 fn2 hfn; subst heq; subst hfn
    cases castDynArgs? fs2.args vals <;> rfl
  unfold Model.symApply
  have hdef : (liftModel hPfx M).defaultVal (spSig.funs.get ⟨k, hf⟩).ret =
      M.defaultVal (spSig.funs.get ⟨k, hf⟩).ret := rfl
  rw [hdef]
  refine hstep (fs1 := p.sig.funs.get ⟨k, hk⟩) (fs2 := spSig.funs.get ⟨k, hf⟩)
    (funs_get_eq_of_take hPfx hf).symm ((liftModel hPfx M).sym ⟨k, hk⟩) (M.sym ⟨k, hf⟩) ?_
  dsimp [liftModel]; split
  · rfl
  · rename_i h; exact absurd hf h

private theorem map_subtype_eval {R : Type} {U D : Nat → Type} {bound : Nat}
    (f : Nat → DynVal R U D) (xs : List { c : Nat // c < bound }) :
    (xs.map fun ⟨c, _⟩ => f c) = (xs.map Subtype.val).map f := by
  induction xs with | nil => rfl | cons x _ ih => cases x; dsimp only [List.map]; rw [ih]
private theorem funApp_eval_step {spSig : Sig} {p : Prob} {fIdx : Nat}
    (hf : fIdx < spSig.funs.length)
    (hchk : checkDeclaredFunSymsB spSig p = true)
    (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
    (M : Model spSig) (defVals : Array (DynVal M.R M.U M.D))
    (astEnv : AstEnv M.R M.U M.D) (dagEnv : VarEnv M.R M.U M.D)
    (args : List CoreTerm) {bmap : List (Nat × BindTarget)} {defTids : Array TermId}
    {b b1 b2 b' : ProbBuilder} {argTids : List TermId} {retSid : SortId} {tid : TermId}
    (hext1 : BuilderExtends b b1) (hsb1 : BuilderSymBound b1)
    (hlen1 : argTids.length = args.length)
    (hevals1 : MatchesFinal b1 p →
      BMapRel p hPfx M b bmap astEnv dagEnv → DefRel p hPfx M b defTids defVals dagEnv →
      (argTids.map fun c => p.evalNode (liftModel hPfx M) c.toNat dagEnv) =
        evalCoreTermList M defVals astEnv args)
    (hs : internSort (spSig.funs.get ⟨fIdx, hf⟩).ret b1 = .ok (b2, retSid))
    (hc : (if argTids.length != (spSig.funs.get ⟨fIdx, hf⟩).args.length || fIdx ≥ u32Limit then
             Except.error "function application arity mismatch"
           else if argTids.isEmpty then
             emitFunRefNode b2 (UInt32.ofNat fIdx) retSid
           else
             emitFunAppNode b2 (UInt32.ofNat fIdx) argTids retSid) = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    (MatchesFinal b' p →
      BMapRel p hPfx M b bmap astEnv dagEnv → DefRel p hPfx M b defTids defVals dagEnv →
      p.evalNode (liftModel hPfx M) tid.toNat dagEnv =
        evalCoreTerm M defVals astEnv (.funApp fIdx args)) := by
  rcases internSort_spec (spSig.funs.get ⟨fIdx, hf⟩).ret b1 hs with
    ⟨hext2, hsym2, hnod2, hretLt2, hretVal2⟩
  have hsb2 := symBound_of_eq_nodes_syms hsb1 hsym2 hnod2
  by_cases hbad : (argTids.length != (spSig.funs.get ⟨fIdx, hf⟩).args.length ||
      decide (fIdx ≥ u32Limit)) = true
  · rw [hbad] at hc; simp at hc
  · simp only [Bool.not_eq_true] at hbad; rw [hbad] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at hbad
    have hfU32 : (UInt32.ofNat fIdx).toNat = fIdx :=
      Nat.mod_eq_of_lt (Nat.lt_of_not_le hbad.2)
    by_cases hemp : argTids.isEmpty
    · simp only [hemp, ↓reduceIte] at hc
      rcases emitFunRefNode_spec hsb2 hc with ⟨hext3, hsb3, _, htidLt, hrecP⟩
      refine ⟨builderExtends_trans hext1 (builderExtends_trans hext2 hext3), hsb3, htidLt, ?_⟩
      intro hmf _ _
      have hmf2 := matchesFinal_of_extends hext3 hmf
      have hpRet : p.sortOf retSid.toNat = (spSig.funs.get ⟨fIdx, hf⟩).ret := by
        rw [sortOf_eq_of_matchesFinal hmf2 hretLt2, hretVal2]
      have hr := hrecP p hmf
      have hns : p.nodeSort tid.toNat = (spSig.funs.get ⟨fIdx, hf⟩).ret := by
        unfold Prob.nodeSort; rw [hr]; exact hpRet
      rcases (checkDeclaredFunSyms_props hchk).2 fIdx hf with ⟨hpsLt, hpKind, hpAr⟩
      have hpsU32 : (UInt32.ofNat fIdx).toNat < p.syms.size := by rwa [hfU32]
      have hargNil : argTids = [] := List.isEmpty_iff.mp hemp
      have hargsNil : args = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hlen1, hargNil]; rfl)
      have hfsigNil : (spSig.funs.get ⟨fIdx, hf⟩).args = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hbad.1, hargNil]; rfl)
      have hpAr0 : p.syms[(UInt32.ofNat fIdx).toNat].arity = 0 := by
        apply UInt32.toNat_inj.mp
        change p.syms[(UInt32.ofNat fIdx).toNat].arity.toNat = 0
        simp only [hfU32, hpAr, hfsigNil, List.length_nil]
      rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat dagEnv]; unfold evalNodeStep
      have hvkF : (p.syms[(UInt32.ofNat fIdx).toNat].kind == .varSym) = false := by
        simp only [hfU32, hpKind]; rfl
      have hfkT : (p.syms[(UInt32.ofNat fIdx).toNat].kind == .funSym) = true := by
        simp only [hfU32, hpKind]; rfl
      have hopNe : (NodeOp.symRef != .symRef) = false := rfl
      dsimp only; rw [hns, hr]
      simp only [bind, NodeOp.ofUInt16?_toUInt16, Option.bind_some, hopNe, bne_self_eq_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, hpsU32, ↓reduceDIte, hpAr0, hvkF, hfkT]
      unfold evalCoreTerm
      simp only [hf, ↓reduceDIte, hargsNil]; unfold evalCoreTermList
      have hFinU32 : (UInt32.ofNat fIdx).toNat < p.sig.funs.length := by
        simpa [Prob.sig] using hpsU32
      have heq := liftModel_sym_apply_eq hPfx M hFinU32 hf hfU32 []
      dsimp only [bind] at heq; rw [heq]
      cases castDynArgs? (spSig.funs.get ⟨fIdx, hf⟩).args [] <;> rfl
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hc
      rcases emitFunAppNode_spec hsb2 hc with ⟨hext3, hsb3, htidLt, hrecP⟩
      refine ⟨builderExtends_trans hext1 (builderExtends_trans hext2 hext3), hsb3, htidLt, ?_⟩
      intro hmf hbm hdf
      have hmf2 := matchesFinal_of_extends hext3 hmf
      have hmf1 := matchesFinal_of_extends hext2 hmf2
      have hpRet : p.sortOf retSid.toNat = (spSig.funs.get ⟨fIdx, hf⟩).ret := by
        rw [sortOf_eq_of_matchesFinal hmf2 hretLt2, hretVal2]
      rcases hrecP p hmf with
        ⟨r, hr, har, hop, hsid, ha1, hlim, hoffP, hsym0, hallLt, hpoolArgs⟩
      have hns : p.nodeSort tid.toNat = (spSig.funs.get ⟨fIdx, hf⟩).ret := by
        unfold Prob.nodeSort; rw [hr]; dsimp only [Option.map, Option.getD]; rw [hsid, hpRet]
      rcases (checkDeclaredFunSyms_props hchk).2 fIdx hf with ⟨hpsLt, _, _⟩
      have hneArgs : argTids ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hemp)
      have ha1Ge2 : ¬ (r.a1.toNat < 2) := by
        have := List.length_pos_iff.mpr hneArgs; omega
      have hpool0Eq : p.pool[r.a0.toNat].toNat = fIdx := by
        have hget0 := Option.some.inj ((Array.getElem?_eq_getElem hoffP).symm.trans hsym0)
        rw [hget0, hfU32]
      have hpsPool : p.pool[r.a0.toNat].toNat < p.syms.size := by rwa [hpool0Eq]
      have hcntEq : r.a1.toNat - 1 = argTids.length := by omega
      rcases extractBoundedPoolChildren?_of_getElem hpoolArgs hallLt with
        ⟨bArgs, hbArgs, hmapVal⟩
      rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat dagEnv]; unfold evalNodeStep
      have hopNe : (NodeOp.symApp != .symApp) = false := rfl
      have hcondF : (NodeOp.symApp != .symApp || decide (r.a1.toNat < 2) ||
          decide (r.a0.toNat + r.a1.toNat > p.pool.size)) = false := by
        rw [hopNe]; simp [ha1Ge2, Nat.not_lt.mpr hlim]
      rw [← hcntEq] at hbArgs
      dsimp only; rw [hns, hr]
      simp only [bind, hop, NodeOp.ofUInt16?_toUInt16, Option.bind_some, har,
        hcondF, Bool.false_eq_true, ↓reduceIte, hoffP, ↓reduceDIte, hpsPool, hbArgs]
      have hvalsEq : (bArgs.map fun ⟨c, _⟩ => p.evalNode (liftModel hPfx M) c dagEnv) =
          evalCoreTermList M defVals astEnv args := by
        have hm := map_subtype_eval (fun n => p.evalNode (liftModel hPfx M) n dagEnv) bArgs
        rw [hm, hmapVal, List.map_map]
        exact hevals1 hmf1 hbm hdf
      unfold evalCoreTerm
      simp only [hf, ↓reduceDIte]
      rw [hvalsEq]
      have hFinPool : p.pool[r.a0.toNat].toNat < p.sig.funs.length := by
        simpa [Prob.sig] using hpsPool
      have heq := liftModel_sym_apply_eq hPfx M hFinPool hf hpool0Eq
        (evalCoreTermList M defVals astEnv args)
      dsimp only [bind] at heq; rw [heq]
      cases castDynArgs? (spSig.funs.get ⟨fIdx, hf⟩).args
        (evalCoreTermList M defVals astEnv args) <;> rfl

/-! ### Mutual `CoreTerm` Compilation Soundness Theorem (`<= std3`) -/

mutual

private theorem compileCoreTerm_sound (spSig : Sig) (defTids : Array TermId) :
    ∀ (t : CoreTerm) {b b' : ProbBuilder} {tid : TermId}
      {bmap : List (Nat × BindTarget)},
      BuilderSymBound b →
      compileCoreTerm spSig defTids bmap b t = .ok (b', tid) →
      BuilderExtends b b' ∧
      BuilderSymBound b' ∧
      tid.toNat < b'.nodes.size ∧
      (∀ (p : Prob) (_hchk : checkDeclaredFunSymsB spSig p = true)
         (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
         (M : Model spSig) (defVals : Array (DynVal M.R M.U M.D))
         (astEnv : AstEnv M.R M.U M.D) (dagEnv : VarEnv M.R M.U M.D),
         MatchesFinal b' p →
         BMapRel p hPfx M b bmap astEnv dagEnv →
         DefRel p hPfx M b defTids defVals dagEnv →
         p.evalNode (liftModel hPfx M) tid.toNat dagEnv = evalCoreTerm M defVals astEnv t)
  | .boolLit flag, b, _, _, _, hsb, hc => by
    unfold compileCoreTerm at hc; simp only [bind, Except.bind] at hc
    cases hs : internSort .bool b with
    | error _ => simp [hs] at hc
    | ok p1 =>
      rcases p1 with ⟨b1, boolSid⟩; simp only [hs] at hc
      rcases internSort_spec .bool b hs with ⟨hext1, hsym1, hnod1, hsidLt1, hsidVal1⟩
      have hnb : isBinderNodeOp (if flag then .boolTrue else .boolFalse) = false := by
        cases flag <;> rfl
      rcases emitOpNode_spec (symBound_of_eq_nodes_syms hsb hsym1 hnod1) hnb hc with
        ⟨hext2, hsb2, htidLt, heval⟩
      refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt,
              fun p _ hPfx M _ _ dagEnv hmf _ _ => ?_⟩
      have hpSort : p.sortOf boolSid.toNat = .bool := by
        rw [sortOf_eq_of_matchesFinal (matchesFinal_of_extends hext2 hmf) hsidLt1, hsidVal1]
      unfold evalCoreTerm
      rw [(heval p hPfx M dagEnv hmf).2, hpSort]; cases flag <;> rfl
  | .intLit z, _, _, _, _, hsb, hc => by
    unfold compileCoreTerm at hc
    rcases emitIntConstant_spec hsb hc with ⟨hext, hsb', hlt, hev⟩
    exact ⟨hext, hsb', hlt,
           fun p _ hPfx M _ _ dagEnv hmf _ _ => by
             unfold evalCoreTerm; exact (hev p hPfx M dagEnv hmf).1⟩
  | .ratLit q, b, _, tid, _, hsb, hc => by
    unfold compileCoreTerm at hc; simp only [bind, Except.bind] at hc
    cases hs : internSort .real b with
    | error _ => simp [hs] at hc
    | ok p1 =>
      rcases p1 with ⟨b1, realSid⟩; simp only [hs] at hc
      rcases internSort_spec .real b hs with ⟨hext1, hsym1, hnod1, _, _⟩
      cases hr : ratToLimbsLE? q with
      | none => simp [hr] at hc
      | some limbs =>
        simp only [hr] at hc
        rcases emitLitNode_spec (symBound_of_eq_nodes_syms hsb hsym1 hnod1) hc with
          ⟨hext2, hsb2, hlt, hnode⟩
        refine ⟨builderExtends_trans hext1 hext2, hsb2, hlt,
                fun p _ hPfx M _ _ dagEnv hmf _ _ => ?_⟩
        rcases hnode p hmf with ⟨r, hrNode, har, hop, _, _, hextr⟩
        rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat dagEnv]; unfold evalNodeStep
        unfold evalCoreTerm
        simp [hrNode, hop, NodeOp.ofUInt16?_toUInt16, har, hextr, limbsToRat?_ratToLimbsLE? hr]
  | .bvLit w val, b, _, tid, _, hsb, hc => by
    unfold compileCoreTerm at hc
    by_cases hwv : (decide (1 ≤ w) && decide (w < maxBvWidth) && decide (val < 2 ^ w)) = true
    · rw [hwv] at hc; simp only [↓reduceIte, bind, Except.bind] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwv
      cases hs : internSort (.bv w) b with
      | error _ => simp [hs] at hc
      | ok p1 =>
        rcases p1 with ⟨b1, bvSid⟩; simp only [hs] at hc
        rcases internSort_spec (.bv w) b hs with ⟨hext1, hsym1, hnod1, hsidLt1, hsidVal1⟩
        rcases emitLitNode_spec (symBound_of_eq_nodes_syms hsb hsym1 hnod1) hc with
          ⟨hext2, hsb2, hlt, hnode⟩
        refine ⟨builderExtends_trans hext1 hext2, hsb2, hlt,
                fun p _ hPfx M _ _ dagEnv hmf _ _ => ?_⟩
        rcases hnode p hmf with ⟨r, hrNode, har, hop, hsid, _, hextr⟩
        have hpSort : p.nodeSort tid.toNat = .bv w := by
          unfold Prob.nodeSort; rw [hrNode]; dsimp only; rw [hsid]
          rw [sortOf_eq_of_matchesFinal (matchesFinal_of_extends hext2 hmf) hsidLt1, hsidVal1]
        rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat dagEnv]; unfold evalNodeStep
        dsimp only; rw [hpSort, hrNode]
        unfold evalCoreTerm
        simp [hop, NodeOp.ofUInt16?_toUInt16, har, hextr, limbsToNat_bvNatToLimbsLE hwv.2]
    · simp only [Bool.not_eq_true] at hwv; rw [hwv] at hc; simp at hc
  | .strLit cs, b, _, tid, _, hsb, hc => by
    unfold compileCoreTerm at hc; simp only [bind, Except.bind] at hc
    cases hs : internSort (.seq .char) b with
    | error _ => simp [hs] at hc
    | ok p1 =>
      rcases p1 with ⟨b1, strSid⟩; simp only [hs] at hc
      rcases internSort_spec (.seq .char) b hs with ⟨hext1, hsym1, hnod1, _, _⟩
      rcases emitLitNode_spec (symBound_of_eq_nodes_syms hsb hsym1 hnod1) hc with
        ⟨hext2, hsb2, hlt, hnode⟩
      refine ⟨builderExtends_trans hext1 hext2, hsb2, hlt,
              fun p _ hPfx M _ _ dagEnv hmf _ _ => ?_⟩
      rcases hnode p hmf with ⟨r, hrNode, har, hop, _, _, hextr⟩
      rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat dagEnv]; unfold evalNodeStep
      dsimp only; rw [hrNode]
      unfold evalCoreTerm
      simp [hop, NodeOp.ofUInt16?_toUInt16, har, hextr, limbsToSmtString?_strToLimbsLE]
  | .boundVar vid σ, b, _, _, bmap, hsb, hc => by
    unfold compileCoreTerm at hc
    cases hlk : lookupBindTarget? bmap vid with
    | none => rw [hlk] at hc; simp at hc
    | some tgt =>
      rw [hlk] at hc
      cases tgt with
      | dagLet valTid =>
        dsimp only at hc
        by_cases hlt : valTid.toNat < b.nodes.size
        · simp only [hlt, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          refine ⟨builderExtends_refl b, hsb, hlt, fun _ _ _ _ _ astEnv _ _ hbm _ => ?_⟩
          have hv := hbm vid; rw [hlk] at hv; dsimp only at hv
          unfold evalCoreTerm
          rw [hv.2]; rfl
        · simp [hlt] at hc
      | dagVar _ varSort varTid =>
        dsimp only at hc
        by_cases hcond : (varSort == σ && decide (varTid.toNat < b.nodes.size)) = true
        · rw [hcond] at hc; simp only [↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨rfl, hlt⟩
          refine ⟨builderExtends_refl b, hsb, hlt, fun _ _ _ _ _ _ _ _ hbm _ => ?_⟩
          have hv := hbm vid; rw [hlk] at hv; unfold evalCoreTerm; simpa using hv.2.2.2
        · simp only [Bool.not_eq_true] at hcond; rw [hcond] at hc; simp at hc
  | .letBind vid val body, b, _, _, bmap, hsb, hc => by
    unfold compileCoreTerm at hc
    by_cases hdup : (lookupBindTarget? bmap vid).isSome = true
    · rw [hdup] at hc; simp at hc
    · simp only [Bool.not_eq_true] at hdup; rw [hdup] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hc
      cases hc1 : compileCoreTerm spSig defTids bmap b val with
      | error _ => simp [hc1] at hc
      | ok p1 =>
        rcases p1 with ⟨b1, valTid⟩; simp only [hc1] at hc
        rcases compileCoreTerm_sound spSig defTids val hsb hc1 with ⟨hext1, hsb1, hvalLt, heval1⟩
        rcases compileCoreTerm_sound spSig defTids body hsb1 hc with ⟨hext2, hsb2, htidLt, heval2⟩
        refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, ?_⟩
        intro p hchk hPfx M defVals astEnv dagEnv hmf hbm hdf
        have hdv := heval1 p hchk hPfx M defVals astEnv dagEnv
          (matchesFinal_of_extends hext2 hmf) hbm hdf
        let dv := evalCoreTerm M defVals astEnv val
        have hbm1 : BMapRel p hPfx M b1 ((vid, .dagLet valTid) :: bmap)
            (astEnv.bind vid dv) dagEnv := by
          intro v'; unfold lookupBindTarget?
          by_cases hvv : vid == v'
          · have hvEq : vid = v' := beq_iff_eq.mp hvv; subst hvEq
            simp only [beq_self_eq_true, ↓reduceIte, AstEnv.bind]
            exact ⟨hvalLt, congrArg some hdv.symm⟩
          · have hvvF : (vid == v') = false := Bool.eq_false_iff.mpr hvv
            have hv'vF : (v' == vid) = false :=
              beq_eq_false_iff_ne.mpr (fun h => hvv (beq_iff_eq.mpr h.symm))
            rw [hvvF]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hold := (bmapRel_mono hext1 hbm) v'
            cases hlk' : lookupBindTarget? bmap v' with
            | none => trivial
            | some tgt => rw [hlk'] at hold; cases tgt <;> simpa [AstEnv.bind, hv'vF] using hold
        unfold evalCoreTerm
        exact heval2 p hchk hPfx M defVals (astEnv.bind vid dv) dagEnv hmf
          hbm1 (defRel_mono hext1 hdf)
  | .defRef dIdx _, b, _, _, _, hsb, hc => by
    unfold compileCoreTerm at hc
    by_cases hd : dIdx < defTids.size
    · simp only [hd, ↓reduceDIte] at hc
      by_cases hlt : defTids[dIdx].toNat < b.nodes.size
      · simp only [hlt, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        exact ⟨builderExtends_refl b, hsb, hlt, fun _ _ _ _ _ _ _ _ _ hdf => by
          unfold evalCoreTerm; rw [(hdf.2 dIdx hd).2]; rfl⟩
      · simp [hlt] at hc
    · simp [hd] at hc
  | .funApp fIdx args, b, b', tid, bmap, hsb, hc => by
    unfold compileCoreTerm at hc
    by_cases hf : fIdx < spSig.funs.length
    · simp only [hf, ↓reduceDIte, bind, Except.bind] at hc
      cases hc1 : compileCoreTermList spSig defTids bmap b args with
      | error _ => rw [hc1] at hc; simp at hc
      | ok p1 =>
        rcases p1 with ⟨b1, argTids⟩; rw [hc1] at hc; dsimp only at hc
        rcases compileCoreTermList_sound spSig defTids args hsb hc1 with
          ⟨hext1, hsb1, hlen1, _, hevals1⟩
        cases hs : internSort (spSig.funs.get ⟨fIdx, hf⟩).ret b1 with
        | error _ => rw [hs] at hc; simp at hc
        | ok p2 =>
          rcases p2 with ⟨b2, retSid⟩; rw [hs] at hc; dsimp only at hc
          by_cases hbad : (argTids.length != (spSig.funs.get ⟨fIdx, hf⟩).args.length ||
              decide (fIdx ≥ u32Limit)) = true
          · rw [hbad] at hc; simp at hc
          · have hstep : BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size := by
              have hc' := hc
              simp only [Bool.not_eq_true] at hbad; rw [hbad] at hc'
              simp only [Bool.false_eq_true, ↓reduceIte] at hc'
              by_cases hemp : argTids.isEmpty
              · simp only [hemp, ↓reduceIte] at hc'
                rcases internSort_spec _ b1 hs with ⟨hext2, hsym2, hnod2, _, _⟩
                rcases emitFunRefNode_spec (symBound_of_eq_nodes_syms hsb1 hsym2 hnod2) hc' with
                  ⟨hext3, hsb3, _, hlt, _⟩
                exact ⟨builderExtends_trans hext1 (builderExtends_trans hext2 hext3), hsb3, hlt⟩
              · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hc'
                rcases internSort_spec _ b1 hs with ⟨hext2, hsym2, hnod2, _, _⟩
                rcases emitFunAppNode_spec (symBound_of_eq_nodes_syms hsb1 hsym2 hnod2) hc' with
                  ⟨hext3, hsb3, hlt, _⟩
                exact ⟨builderExtends_trans hext1 (builderExtends_trans hext2 hext3), hsb3, hlt⟩
            refine ⟨hstep.1, hstep.2.1, hstep.2.2, ?_⟩
            intro p hchk hPfx M defVals astEnv dagEnv hmf hbm hdf
            exact (funApp_eval_step hf hchk hPfx M defVals astEnv dagEnv args hext1 hsb1 hlen1
              (hevals1 p hchk hPfx M defVals astEnv dagEnv) hs hc).2.2.2 hmf hbm hdf
    · simp [hf] at hc
  | .forallT vars body, b, _, tid, bmap, hsb, hc => by
    unfold compileCoreTerm at hc; simp only [bind, Except.bind] at hc
    cases hs : internSort .bool b with
    | error _ => simp [hs] at hc
    | ok p1 =>
      rcases p1 with ⟨b1, boolSid⟩; simp only [hs] at hc
      rcases internSort_spec .bool b hs with ⟨hext1, hsym1, hnod1, _, _⟩
      cases ha : allocBinderVars b1 bmap vars with
      | error _ => simp [ha] at hc
      | ok t2 =>
        rcases t2 with ⟨b2, dagVars, varTids, bmap'⟩; simp only [ha] at hc
        rcases allocBinderVars_spec (symBound_of_eq_nodes_syms hsb hsym1 hnod1) ha with
          ⟨hext2, hsb2, _, _, hquantP⟩
        cases hb3 : compileCoreTerm spSig defTids bmap' b2 body with
        | error _ => simp [hb3] at hc
        | ok p3 =>
          rcases p3 with ⟨b3, bodyTid⟩; simp only [hb3] at hc
          rcases compileCoreTerm_sound spSig defTids body hsb2 hb3 with ⟨hext3, hsb3, _, hevB⟩
          rcases emitBinderNode_spec hsb3 hc with ⟨hext4, hsb4, htidLt, hbindP⟩
          refine ⟨builderExtends_trans hext1
                    (builderExtends_trans hext2 (builderExtends_trans hext3 hext4)),
                  hsb4, htidLt, fun p hchk hPfx M defVals astEnv dagEnv hmf hbm hdf => ?_⟩
          have hmf3 := matchesFinal_of_extends hext4 hmf
          rcases hbindP p hmf with ⟨r, hr, har, hop, _, bVars, bBody, hbcs, hmapV, hbVal⟩
          rcases hquantP p hPfx M defTids defVals (matchesFinal_of_extends hext3 hmf3) with
            ⟨hresV, hiff⟩
          rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat dagEnv]; unfold evalNodeStep
          have hfaT : (NodeOp.forallOp == .forallOp) = true := rfl
          unfold evalCoreTerm
          dsimp only; rw [hr]
          simp only [bind, Option.bind, hop, NodeOp.ofUInt16?_toUInt16, har, hbcs,
            hfaT, ↓reduceIte, splitBoundedInitLast?_snoc, hmapV, hresV,
            hbVal, Option.getD_some]
          congr 1; apply propext
          exact (hiff (bmapRel_mono hext1 hbm) (defRel_mono hext1 hdf) (fun aE dE hbE hdE => by
            rw [hevB p hchk hPfx M defVals aE dE hmf3 hbE hdE])).1
  | .existsT vars body, b, _, tid, bmap, hsb, hc => by
    unfold compileCoreTerm at hc; simp only [bind, Except.bind] at hc
    cases hs : internSort .bool b with
    | error _ => simp [hs] at hc
    | ok p1 =>
      rcases p1 with ⟨b1, boolSid⟩; simp only [hs] at hc
      rcases internSort_spec .bool b hs with ⟨hext1, hsym1, hnod1, _, _⟩
      cases ha : allocBinderVars b1 bmap vars with
      | error _ => simp [ha] at hc
      | ok t2 =>
        rcases t2 with ⟨b2, dagVars, varTids, bmap'⟩; simp only [ha] at hc
        rcases allocBinderVars_spec (symBound_of_eq_nodes_syms hsb hsym1 hnod1) ha with
          ⟨hext2, hsb2, _, _, hquantP⟩
        cases hb3 : compileCoreTerm spSig defTids bmap' b2 body with
        | error _ => simp [hb3] at hc
        | ok p3 =>
          rcases p3 with ⟨b3, bodyTid⟩; simp only [hb3] at hc
          rcases compileCoreTerm_sound spSig defTids body hsb2 hb3 with ⟨hext3, hsb3, _, hevB⟩
          rcases emitBinderNode_spec hsb3 hc with ⟨hext4, hsb4, htidLt, hbindP⟩
          refine ⟨builderExtends_trans hext1
                    (builderExtends_trans hext2 (builderExtends_trans hext3 hext4)),
                  hsb4, htidLt, fun p hchk hPfx M defVals astEnv dagEnv hmf hbm hdf => ?_⟩
          have hmf3 := matchesFinal_of_extends hext4 hmf
          rcases hbindP p hmf with ⟨r, hr, har, hop, _, bVars, bBody, hbcs, hmapV, hbVal⟩
          rcases hquantP p hPfx M defTids defVals (matchesFinal_of_extends hext3 hmf3) with
            ⟨hresV, hiff⟩
          rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat dagEnv]; unfold evalNodeStep
          have hnotFa : (NodeOp.existsOp == .forallOp) = false := rfl
          have hexT : (NodeOp.existsOp == .existsOp) = true := rfl
          unfold evalCoreTerm
          dsimp only; rw [hr]
          simp only [bind, Option.bind, hop, NodeOp.ofUInt16?_toUInt16, har, hbcs,
            hnotFa, Bool.false_eq_true, hexT, ↓reduceIte,
            splitBoundedInitLast?_snoc, hmapV, hresV, hbVal, Option.getD_some]
          congr 1; apply propext
          exact (hiff (bmapRel_mono hext1 hbm) (defRel_mono hext1 hdf) (fun aE dE hbE hdE => by
            rw [hevB p hchk hPfx M defVals aE dE hmf3 hbE hdE])).2
  | .indexedOp iop arg, b, _, _, bmap, hsb, hc => by
    unfold compileCoreTerm at hc; simp only [bind, Except.bind] at hc
    cases hs : internSort iop.outSort b with
    | error _ => rw [hs] at hc; simp at hc
    | ok p1 =>
      rcases p1 with ⟨b1, outSid⟩; rw [hs] at hc; dsimp only at hc
      rcases internSort_spec iop.outSort b hs with ⟨hext1, hsym1, hnod1, hsidLt1, hsidVal1⟩
      have hsb1 := symBound_of_eq_nodes_syms hsb hsym1 hnod1
      cases iop with
      | bvextract hi lo =>
        dsimp only [IndexedOp.singleIdxInfo?] at hc
        cases hhi : emitIntConstant b1 (Int.ofNat hi) with
        | error _ => rw [hhi] at hc; simp at hc
        | ok p2 =>
          rcases p2 with ⟨b2, hiTid⟩; rw [hhi] at hc; dsimp only at hc
          rcases emitIntConstant_spec hsb1 hhi with ⟨hext2, hsb2, _, hhiEv⟩
          cases hlo : emitIntConstant b2 (Int.ofNat lo) with
          | error _ => rw [hlo] at hc; simp at hc
          | ok p3 =>
            rcases p3 with ⟨b3, loTid⟩; rw [hlo] at hc; dsimp only at hc
            rcases emitIntConstant_spec hsb2 hlo with ⟨hext3, hsb3, _, hloEv⟩
            cases harg : compileCoreTerm spSig defTids bmap b3 arg with
            | error _ => rw [harg] at hc; simp at hc
            | ok p4 =>
              rcases p4 with ⟨b4, argTid⟩; rw [harg] at hc; dsimp only at hc
              rcases compileCoreTerm_sound spSig defTids arg hsb3 harg with
                ⟨hext4, hsb4, _, hargEv⟩
              have hnbBve : isBinderNodeOp .bvextract = false := rfl
              rcases emitOpNode_spec hsb4 hnbBve hc with ⟨hext5, hsb5, htidLt, hopEv⟩
              have hext13 := builderExtends_trans hext1 (builderExtends_trans hext2 hext3)
              refine ⟨builderExtends_trans hext13 (builderExtends_trans hext4 hext5),
                      hsb5, htidLt, fun p hchk hPfx M defVals astEnv dagEnv hmf hbm hdf => ?_⟩
              have hmf4 := matchesFinal_of_extends hext5 hmf
              have hmf3 := matchesFinal_of_extends hext4 hmf4
              have hmf2 := matchesFinal_of_extends hext3 hmf3
              have hpOut : p.sortOf outSid.toNat = .bv (hi - lo + 1) := by
                rw [sortOf_eq_of_matchesFinal (matchesFinal_of_extends hext2 hmf2) hsidLt1,
                    hsidVal1]; rfl
              rw [(hopEv p hPfx M dagEnv hmf).2, hpOut]
              unfold evalCoreTerm evalPureOp?
              dsimp only [List.map]
              rw [hargEv p hchk hPfx M defVals astEnv dagEnv hmf4
                    (bmapRel_mono hext13 hbm) (defRel_mono hext13 hdf)]
              cases evalCoreTerm M defVals astEnv arg with
              | mk σ _ =>
                cases σ <;>
                  first
                  | rfl
                  | (dsimp only
                     rw [(hhiEv p hPfx M dagEnv hmf2).2 hi rfl,
                         (hloEv p hPfx M dagEnv hmf3).2 lo rfl]
                     rfl)
      | bvZeroExtend k _ | bvSignExtend k _ | bvRepeat k _
      | bvRotateLeft k _ | bvRotateRight k _ | intToBv k =>
        dsimp only [IndexedOp.singleIdxInfo?] at hc
        cases hk : emitIntConstant b1 (Int.ofNat k) with
        | error _ => rw [hk] at hc; simp at hc
        | ok p2 =>
          rcases p2 with ⟨b2, kTid⟩; rw [hk] at hc; dsimp only at hc
          rcases emitIntConstant_spec hsb1 hk with ⟨hext2, hsb2, _, hkEv⟩
          cases harg : compileCoreTerm spSig defTids bmap b2 arg with
          | error _ => rw [harg] at hc; simp at hc
          | ok p3 =>
            rcases p3 with ⟨b3, argTid⟩; rw [harg] at hc; dsimp only at hc
            rcases compileCoreTerm_sound spSig defTids arg hsb2 harg with
              ⟨hext3, hsb3, _, hargEv⟩
            have hext12 := builderExtends_trans hext1 hext2
            rcases emitOpNode_spec hsb3 rfl hc with ⟨hext4, hsb4, htidLt, hopEv⟩
            refine ⟨builderExtends_trans hext12 (builderExtends_trans hext3 hext4),
                    hsb4, htidLt, fun p hchk hPfx M defVals astEnv dagEnv hmf hbm hdf => ?_⟩
            have hmf3 := matchesFinal_of_extends hext4 hmf
            have hmf2 := matchesFinal_of_extends hext3 hmf3
            rw [(hopEv p hPfx M dagEnv hmf).2,
                sortOf_eq_of_matchesFinal (matchesFinal_of_extends hext2 hmf2) hsidLt1, hsidVal1]
            unfold evalCoreTerm evalPureOp?
            dsimp only [List.map]
            rw [hargEv p hchk hPfx M defVals astEnv dagEnv hmf3
                  (bmapRel_mono hext12 hbm) (defRel_mono hext12 hdf)]
            cases evalCoreTerm M defVals astEnv arg with
            | mk σ _ =>
              cases σ <;>
                first
                | rfl
                | (dsimp only; rw [(hkEv p hPfx M dagEnv hmf2).2 k rfl]; rfl)
  | .theoryOp op retSort args, b, _, _, bmap, hsb, hc => by
    unfold compileCoreTerm at hc
    by_cases hbad : (isBinderNodeOp op || isIndexedNodeOp op || isNonOpNodeTag op) = true
    · rw [hbad] at hc; simp at hc
    · simp only [Bool.not_eq_true] at hbad; rw [hbad] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hc
      simp only [Bool.or_eq_false_iff] at hbad
      cases hc1 : compileCoreTermList spSig defTids bmap b args with
      | error _ => simp [hc1] at hc
      | ok p1 =>
        rcases p1 with ⟨b1, argTids⟩; simp only [hc1] at hc
        rcases compileCoreTermList_sound spSig defTids args hsb hc1 with
          ⟨hext1, hsb1, _, _, hevals1⟩
        cases hs : internSort retSort b1 with
        | error _ => simp [hs] at hc
        | ok p2 =>
          rcases p2 with ⟨b2, retSid⟩; simp only [hs] at hc
          rcases internSort_spec retSort b1 hs with ⟨hext2, hsym2, hnod2, hretLt2, hretVal2⟩
          rcases emitOpNode_spec (symBound_of_eq_nodes_syms hsb1 hsym2 hnod2) hbad.1.1 hc with
            ⟨hext3, hsb3, htidLt, hopEv⟩
          refine ⟨builderExtends_trans hext1 (builderExtends_trans hext2 hext3),
                  hsb3, htidLt, fun p hchk hPfx M defVals astEnv dagEnv hmf hbm hdf => ?_⟩
          have hmf2 := matchesFinal_of_extends hext3 hmf
          have hpRet : p.sortOf retSid.toNat = retSort := by
            rw [sortOf_eq_of_matchesFinal hmf2 hretLt2, hretVal2]
          unfold evalCoreTerm
          rw [(hopEv p hPfx M dagEnv hmf).2, hpRet,
              evalPureOp?_of_not_indexed _ _ _ _ _ _ hbad.1.2,
              hevals1 p hchk hPfx M defVals astEnv dagEnv
                (matchesFinal_of_extends hext2 hmf2) hbm hdf]
          rfl

private theorem compileCoreTermList_sound (spSig : Sig) (defTids : Array TermId) :
    ∀ (ts : List CoreTerm) {b b' : ProbBuilder} {tids : List TermId}
      {bmap : List (Nat × BindTarget)},
      BuilderSymBound b →
      compileCoreTermList spSig defTids bmap b ts = .ok (b', tids) →
      BuilderExtends b b' ∧
      BuilderSymBound b' ∧
      tids.length = ts.length ∧
      (∀ c ∈ tids, c.toNat < b'.nodes.size) ∧
      (∀ (p : Prob) (_hchk : checkDeclaredFunSymsB spSig p = true)
         (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
         (M : Model spSig) (defVals : Array (DynVal M.R M.U M.D))
         (astEnv : AstEnv M.R M.U M.D) (dagEnv : VarEnv M.R M.U M.D),
         MatchesFinal b' p →
         BMapRel p hPfx M b bmap astEnv dagEnv →
         DefRel p hPfx M b defTids defVals dagEnv →
         (tids.map fun c => p.evalNode (liftModel hPfx M) c.toNat dagEnv) =
           evalCoreTermList M defVals astEnv ts)
  | [], b, _, _, _, hsb, hc => by
    unfold compileCoreTermList at hc
    simp only [Prod.mk.injEq, Except.ok.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨builderExtends_refl b, hsb, rfl, fun _ h => by simp at h,
           fun _ _ _ _ _ _ _ _ _ _ => by unfold evalCoreTermList; rfl⟩
  | t :: ts, b, _, _, bmap, hsb, hc => by
    unfold compileCoreTermList at hc
    simp only [bind, Except.bind] at hc
    cases hc1 : compileCoreTerm spSig defTids bmap b t with
    | error _ => simp [hc1] at hc
    | ok p1 =>
      rcases p1 with ⟨b1, tid1⟩; simp only [hc1] at hc
      cases hc2 : compileCoreTermList spSig defTids bmap b1 ts with
      | error _ => simp [hc2] at hc
      | ok p2 =>
        rcases p2 with ⟨b2, tids2⟩
        simp only [hc2, Prod.mk.injEq, Except.ok.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        rcases compileCoreTerm_sound spSig defTids t hsb hc1 with ⟨hext1, hsb1, hlt1, hev1⟩
        rcases compileCoreTermList_sound spSig defTids ts hsb1 hc2 with
          ⟨hext2, hsb2, hlen2, hall2, hevs2⟩
        refine ⟨builderExtends_trans hext1 hext2, hsb2, by simp [hlen2], ?_, ?_⟩
        · intro c hcMem
          rcases List.mem_cons.mp hcMem with rfl | hcMem
          · exact Nat.lt_of_lt_of_le hlt1 hext2.2.2.1.1
          · exact hall2 c hcMem
        · intro p hchk hPfx M defVals astEnv dagEnv hmf hbm hdf
          unfold evalCoreTermList
          exact congr
            (congrArg List.cons
              (hev1 p hchk hPfx M defVals astEnv dagEnv
                (matchesFinal_of_extends hext2 hmf) hbm hdf))
            (hevs2 p hchk hPfx M defVals astEnv dagEnv hmf
              (bmapRel_mono hext1 hbm) (defRel_mono hext1 hdf))

end

/-! ### Top-Level Definitions, `compileProblem_sound`, and `encodeProb_spec` (`<= std3`) -/

private theorem evalCoreTermList_getElem? {sig : Sig} (M : Model sig)
    (defVals : Array (DynVal M.R M.U M.D)) (env : AstEnv M.R M.U M.D) :
    ∀ (ts : List CoreTerm) (idx : Nat) (h : idx < ts.length),
      (evalCoreTermList M defVals env ts)[idx]? = some (evalCoreTerm M defVals env ts[idx])
  | [], _, h => by simp at h
  | _ :: _, 0, _ => by unfold evalCoreTermList; rfl
  | _ :: rest, k + 1, h => by
    unfold evalCoreTermList
    exact evalCoreTermList_getElem? M defVals env rest k (Nat.lt_of_succ_lt_succ h)

private theorem compileCoreDefs_sound (spSig : Sig) :
    ∀ (ds : List CoreTerm) {b b' : ProbBuilder} {acc defTids : Array TermId},
      BuilderSymBound b →
      compileCoreDefs spSig b ds acc = .ok (b', defTids) →
      BuilderExtends b b' ∧
      BuilderSymBound b' ∧
      (∀ (p : Prob) (_hchk : checkDeclaredFunSymsB spSig p = true)
         (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
         (M : Model spSig) (accVals : Array (DynVal M.R M.U M.D)),
         MatchesFinal b' p →
         DefRel p hPfx M b acc accVals VarEnv.empty →
         DefRel p hPfx M b' defTids (evalCoreDefs M ds accVals) VarEnv.empty)
  | [], b, _, _, _, hsb, hc => by
    simp only [compileCoreDefs, Prod.mk.injEq, Except.ok.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨builderExtends_refl b, hsb, fun _ _ _ _ _ _ hdf => hdf⟩
  | d :: ds, b, _, acc, _, hsb, hc => by
    simp only [compileCoreDefs, bind, Except.bind] at hc
    cases hc1 : compileCoreTerm spSig acc [] b d with
    | error _ => simp [hc1] at hc
    | ok p1 =>
      rcases p1 with ⟨b1, tid⟩; simp only [hc1] at hc
      rcases compileCoreTerm_sound spSig acc d hsb hc1 with ⟨hext1, hsb1, htidLt, hev1⟩
      rcases compileCoreDefs_sound spSig ds hsb1 hc with ⟨hext2, hsb2, hdefs2⟩
      refine ⟨builderExtends_trans hext1 hext2, hsb2, ?_⟩
      intro p hchk hPfx M accVals hmf hdf
      have hdv := hev1 p hchk hPfx M accVals AstEnv.empty VarEnv.empty
        (matchesFinal_of_extends hext2 hmf) (fun _ => trivial) hdf
      have hdf1 : DefRel p hPfx M b1 (acc.push tid)
          (accVals.push (evalCoreTerm M accVals AstEnv.empty d)) VarEnv.empty := by
        refine ⟨by simp [hdf.1], fun i hi => ?_⟩
        rw [Array.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [Array.getElem_push_lt hlt]
          have hltV : i < accVals.size := by rwa [← hdf.1]
          have hneV : i ≠ accVals.size := Nat.ne_of_lt hltV
          simp only [Array.getElem?_push, hneV, ↓reduceIte]
          exact ⟨Nat.lt_of_lt_of_le (hdf.2 i hlt).1 hext1.2.2.1.1, (hdf.2 i hlt).2⟩
        · have heq : i = acc.size := by omega
          subst heq
          rw [Array.getElem_push_eq]
          simp only [hdf.1, Array.getElem?_push, ↓reduceIte]
          exact ⟨htidLt, congrArg some hdv.symm⟩
      exact hdefs2 p hchk hPfx M _ hmf hdf1

private theorem finalizeProb_spec {spSig : Sig} {b : ProbBuilder} {assertIds : Array TermId}
    {p : Prob} (h : finalizeProb spSig b assertIds = .ok p) :
    p.Wf ∧ checkDeclaredFunSymsB spSig p = true ∧ MatchesFinal b p ∧
    p.nodes = b.nodes ∧ p.asserts = assertIds ∧ p.lemmas = #[] := by
  unfold finalizeProb at h
  by_cases hcap : b.sorts.size ≥ u32Limit || b.syms.size ≥ u32Limit ||
      b.nodes.size ≥ u32Limit || b.pool.size ≥ u32Limit ||
      b.lits.size ≥ u32Limit || assertIds.size ≥ u32Limit
  · simp [hcap] at h
  · simp only [hcap, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp at h
    · split at h
      · rename_i hok
        simp only [Except.ok.injEq] at h; subst h
        simp only [Bool.and_eq_true] at hok
        exact ⟨hok.1, hok.2,
               ⟨arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_refl _,
                arrayPrefix_refl _, arrayPrefix_refl _⟩,
               rfl, rfl, rfl⟩
      · simp at h

/-- Compiler soundness for `compileProblem`: produces a `Wf` `Prob` whose `Unsat` implies
`sp.Unsat`. -/
theorem compileProblem_sound {sp : ScriptProblem} {p : Prob} {idMap : ProbIdMap}
    (hc : compileProblem sp = .ok (p, idMap)) :
    p.Wf ∧ (p.Unsat → sp.Unsat) := by
  unfold compileProblem at hc
  simp only [bind, Except.bind] at hc
  cases hb0 : internDeclaredUsorts {} 0 sp.sig.usorts with
  | error _ => simp [hb0] at hc
  | ok b0 =>
    simp only [hb0] at hc
    cases hb1 : internSortList b0
        (.bool :: .int :: (sp.sig.funs.foldr (fun f acc => f.ret :: (f.args ++ acc)) [] ++
          (collectTermListSorts sp.defs ++ collectTermListSorts sp.asserts))) with
    | error _ => simp [hb1] at hc
    | ok p1 =>
      rcases p1 with ⟨b1, _⟩; simp only [hb1] at hc
      cases hb2 : internDeclaredFuns b1 sp.sig.funs with
      | error _ => simp [hb2] at hc
      | ok b2 =>
        simp only [hb2] at hc
        cases hb3 : compileCoreDefs sp.sig b2 sp.defs #[] with
        | error _ => simp [hb3] at hc
        | ok p3 =>
          rcases p3 with ⟨b3, defTids⟩; simp only [hb3] at hc
          cases hb4 : compileCoreTermList sp.sig defTids [] b3 sp.asserts with
          | error _ => simp [hb4] at hc
          | ok p4 =>
            rcases p4 with ⟨b4, assertTids⟩; simp only [hb4] at hc
            cases hfin : finalizeProb sp.sig b4 assertTids.toArray with
            | error _ => simp [hfin] at hc
            | ok pFin =>
              simp only [hfin, Prod.mk.injEq, Except.ok.injEq] at hc
              rcases hc with ⟨rfl, _⟩
              rcases finalizeProb_spec hfin with
                ⟨hwf, hchk, hmf4, hnodesEq, hassertsEq, hlemmasEq⟩
              have hb2Nodes : b2.nodes = #[] := by
                rw [internDeclaredFuns_nodes_eq _ hb2,
                    internSortList_nodes_eq _ hb1,
                    internDeclaredUsorts_nodes_eq _ _ hb0]
              have hsb2 : BuilderSymBound b2 := by
                intro j hj; rw [hb2Nodes] at hj; simp at hj
              rcases compileCoreDefs_sound sp.sig sp.defs hsb2 hb3 with ⟨_, hsb3, hdefsEv⟩
              rcases compileCoreTermList_sound sp.sig defTids sp.asserts hsb3 hb4 with
                ⟨hext4, _, hlenA, hallA, hassertsEv⟩
              refine ⟨hwf, fun hpUnsat M hspHolds => ?_⟩
              have hPfx := (checkDeclaredFunSyms_props hchk).1
              have hdf0 : DefRel pFin hPfx M b2 #[] #[] VarEnv.empty :=
                ⟨rfl, fun _ hd => by simp at hd⟩
              have hdf3 := hdefsEv pFin hchk hPfx M #[] (matchesFinal_of_extends hext4 hmf4) hdf0
              have hevList := hassertsEv pFin hchk hPfx M (evalCoreDefs M sp.defs #[])
                AstEnv.empty VarEnv.empty hmf4 (fun _ => trivial) hdf3
              apply hpUnsat (liftModel hPfx M)
              refine ⟨?_, ?_⟩
              · rw [Prob.Holds, hassertsEq]
                intro tid htidMem
                simp at htidMem
                refine ⟨by rw [hnodesEq]; exact hallA tid htidMem, ?_⟩
                rcases List.mem_iff_getElem.mp htidMem with ⟨idx, hidxLt, rfl⟩
                have hidxA : idx < sp.asserts.length := by rwa [← hlenA]
                have hmapIdx := congrArg (fun l => l[idx]?) hevList
                simp only [List.getElem?_map, List.getElem?_eq_getElem hidxLt,
                  Option.map_some] at hmapIdx
                have hEq := Option.some.inj (hmapIdx.trans
                  (evalCoreTermList_getElem? M (evalCoreDefs M sp.defs #[])
                    AstEnv.empty sp.asserts idx hidxA))
                unfold Prob.evalTerm
                exact hEq.symm ▸ hspHolds sp.asserts[idx] (List.getElem_mem hidxA)
              · rw [Prob.Holds, hlemmasEq]; intro _ hmem; simp at hmem

/-- **Main Specification Theorem for `Wire.encodeProb` (`Ruling 3a`, `<= std3`)**:
Whenever `encodeProb sc = .ok bs`, `bs` decodes via `decodeProb` to a well-formed `Prob` `p`
(`p.Wf`) whose canonical byte representation is `bs.toList` (exact binary round-trip) and whose
`Unsat` implies `ScriptUnsat sc`. -/
theorem encodeProb_spec {sc : Script.Script} {bs : ByteArray}
    (henc : encodeProb sc = .ok bs) :
    ∃ p : Prob,
      decodeProb bs.toList = some p ∧
      p.toBytes = bs.toList ∧
      p.Wf ∧
      (p.Unsat → ScriptUnsat sc) := by
  unfold encodeProb encodeProbFull at henc
  simp only [bind, Except.bind] at henc
  cases hsp : elabScript sc with
  | error _ => simp [hsp] at henc
  | ok sp =>
    simp only [hsp] at henc
    cases hcp : compileProblem sp with
    | error _ => simp [hcp] at henc
    | ok pair =>
      rcases pair with ⟨p, idMap⟩
      simp only [hcp, Except.ok.injEq] at henc
      subst henc
      rcases compileProblem_sound hcp with ⟨hwf, hunsat⟩
      have htoList : p.toByteArray.toList = p.toBytes := prob_toByteArray_toList p
      refine ⟨p, ?_, htoList.symm, hwf, fun hpU => ⟨sp, hsp, hunsat hpU⟩⟩
      rw [htoList]
      exact decodeProb_toBytes (Prob.wellFramed_of_wf hwf)

/-- Validated decoder corollary: `encodeProb` output always passes `decodeProbWfBytes`. -/
theorem decodeProbWfBytes_encodeProb {sc : Script.Script} {bs : ByteArray}
    (henc : encodeProb sc = .ok bs) :
    ∃ p : Prob, decodeProbWfBytes bs = some p ∧ p.Wf ∧ (p.Unsat → ScriptUnsat sc) := by
  rcases encodeProb_spec henc with ⟨p, hdec, _, hwf, hunsat⟩
  exact ⟨p, decodeProbWf_eq_some_iff.mpr ⟨hdec, hwf⟩, hwf, hunsat⟩

end

end LeanQbe.T.Examples.Cpc.Wire
