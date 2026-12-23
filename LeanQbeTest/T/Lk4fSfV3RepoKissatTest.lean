/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
import LeanQbe.T.Examples.Kissat.Spec.Core
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec

/-!
# Stage-3 `lk_sf_v3_check_single_file_std3` (`LKSF` v2 IndFlags) Repo & Live Kissat Test

Standalone arch-free `[M6]` leaf test (`0` `public import`s, `0` X64/Arm64 imports, `<= std3`,
`0` `sorry`, `0` `axiom`, `0` `maxHeartbeats`, `0` new non-meta `structure`/`inductive`/`class`)
exercising the Stage-3 1-input `std3`-only kernel entrypoint **`lk_sf_v3_check_single_file_std3`**
LIVE via `FastInterp.RB64`:

1. **`LKSF` v2 (`"LKS2"`) Exporter with Exact Lean 4.38 Inductive Flags** directly from
   `Lean.Environment` (`isImpredicative`, `isK`, `hasProjections`, `hasEta`, `hasLargeElim`),
   plus `LKSF` v1 backwards-compatibility and malformed/inconsistent flag rejection tests.
2. **Suite A — Live Real 200–500-Decl Repo Closures:**
   - `Init.Nat.add`, `Init.BitVec`, `Bitblast.BVProgInit.bvpMagic`, `SingleFile.Codec.SfDeclEnc`,
     `Bitblast.Ref.BVProg.wordsToBytesLE`, `Bitblast.Ref.BVProg.parseWords`,
     `Bitblast.Ref.Aig.Wf`, `NativeBvSolveProc.bvSolveBufDom_of_len_le`.
   - Measures exact `rc`, `leaked`, decl count, bytes, runtime, and `(fuel, rec_depth)`
     high-water marks via `lk_sf_v3_check_single_file_std3_budget`, prefix-bisecting any blocker.
3. **Suite B — Live Real Multi-Gate `bv_decide_qbe` Kissat UNSAT & SAT Circuits:**
   - `nb4` single + 9-theorem bundle, `nb5`, and default `mv_kissat` `bs_kissat` (`rc = 0,
     hits >= 1, leaked = 0` on UNSAT; `rc = 3, hits = 1, leaked = 0` on SAT).
4. **Suite C — Security Exploit Regressions (`leaked = 0`):**
   - `bsFakeNonemptyChoiceFalse`, `bsFakeEqIffPropextFalse`, `bsUnsafeDefBadLoop`,
     `bs_kissat_evil_ba_wrapper`, invalid `LKSF` v2 flag bits, and inconsistent `has_eta` flags.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3RepoKissatTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open Std.Tactic.BVDecide

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSfV3RepoKissatTest leaked arch imports: {arch.toList}"

private theorem v3_ptt_eq_refl_succ :
    Eq (α := Nat) (Nat.succ Nat.zero) (Nat.succ Nat.zero) :=
  Eq.refl (Nat.succ Nat.zero)

private theorem v3_ptt_imp_trans {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) : P → R :=
  fun hp => h2 (h1 hp)

private theorem v3_ptt_false_elim_prop {P : Prop} (h : False) : P :=
  False.rec (motive := fun _ => P) h

#assert_std3 v3_ptt_eq_refl_succ
#assert_std3 v3_ptt_imp_trans
#assert_std3 v3_ptt_false_elim_prop

meta section

/-! ## 1. Real Multi-Gate `bv_decide_qbe` BitVec Circuits -/

private abbrev W1 := BVExpr 1
private def w0 : W1 := .const 0#1
private def wNot (x : W1) : W1 := .un .not x
private def wAnd (x y : W1) : W1 := .bin x .and y
private def wOr (x y : W1) : W1 := .bin x .or y
private def wXor (x y : W1) : W1 := .bin x .xor y

private def extractBits {w : Nat} (e : BVExpr w) : Array W1 :=
  Array.ofFn fun (i : Fin w) => .extract i.val 1 e

private def joinBitsAux (bits : Array W1) (lo len : Nat) : BVExpr len :=
  match len with
  | 0 => .const 0#0
  | 1 => bits.getD lo w0
  | n + 2 =>
    let len := n + 2
    let half := len / 2
    .append (joinBitsAux bits (lo + half) (len - half)) (joinBitsAux bits lo half) (by omega)
termination_by len

private def joinBits (w : Nat) (bits : Array W1) : BVExpr w := joinBitsAux bits 0 w

private def fullAdder (a b cin : W1) : W1 × W1 :=
  let p := wXor a b
  (wXor p cin, wOr (wAnd a b) (wAnd p cin))

private def bvRcaAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) c
    out := out.push s; c := c'
  return joinBits w out

private def bvRcaAddBug {w : Nat} (a b : BVExpr w) (bugBit : Nat := 3) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) (if i == bugBit then w0 else c)
    out := out.push s; c := c'
  return joinBits w out

private def bvClaAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  for blkIdx in [:(w + blk - 1) / blk] do
    let off := blkIdx * blk; let len := min blk (w - off)
    let mut ps := Array.emptyWithCapacity len; let mut gs := Array.emptyWithCapacity len
    for j in [:len] do
      let xi := xs.getD (off + j) w0; let yi := ys.getD (off + j) w0
      ps := ps.push (wXor xi yi); gs := gs.push (wAnd xi yi)
    let mut cs := Array.emptyWithCapacity (len + 1); cs := cs.push c
    for j in [:len] do
      let mut term := c
      for k in [:j + 1] do term := wAnd (ps.getD (j - k) w0) term
      let mut curG := gs.getD j w0
      for m in [:j] do
        let mut acc := gs.getD m w0
        for k in [m + 1 : j + 1] do acc := wAnd (ps.getD k w0) acc
        curG := wOr curG acc
      cs := cs.push (wOr curG term)
    for j in [:len] do out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
    c := cs.getD len w0
  return joinBits w out

private structure BvBenchCase where
  name : String
  bits : Nat
  expectUnsat : Bool
  expr : BVLogicalExpr

private def bvNotEq {w : Nat} (lhs rhs : BVExpr w) : BVLogicalExpr :=
  .not (.literal (@BVPred.bin w lhs .eq rhs))

private def bvSub {w : Nat} (a b : BVExpr w) : BVExpr w :=
  .bin a .add (.bin (.un .not b) .add (.const (BitVec.ofNat w 1)))

private def realBvBenchCases : List BvBenchCase :=
  let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1; let z16 : BVExpr 16 := .var 2
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1
  let x6 : BVExpr 6 := .var 0; let y6 : BVExpr 6 := .var 1; let z6 : BVExpr 6 := .var 2
  let x4 : BVExpr 4 := .var 0; let y4 : BVExpr 4 := .var 1
  [ { name := "unit_a1_xor_and_or_16", bits := 16, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin (.bin x16 .and y16) .or (.bin x16 .and (.un .not y16))) .xor z16)
        (.bin x16 .xor z16) }
  , { name := "unit_a2_add_xor_carry_8", bits := 8, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin x8 .xor y8) .add (.shiftLeft (.bin x8 .and y8) (.const 1#8)))
        (.bin x8 .add y8) }
  , { name := "unit_a3_or_sub_and_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvSub (.bin x8 .or y8) (.bin x8 .and y8)) (.bin x8 .xor y8) }
  , { name := "bv_add_comm_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (.bin x8 .add y8) (.bin y8 .add x8) }
  , { name := "bv_add_assoc_6", bits := 6, expectUnsat := true
    , expr := bvNotEq (.bin (.bin x6 .add y6) .add z6) (.bin x6 .add (.bin y6 .add z6)) }
  , { name := "bv_mul_comm_4", bits := 4, expectUnsat := true
    , expr := bvNotEq (.bin x4 .mul y4) (.bin y4 .mul x4) }
  , { name := "adder_rca_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvRcaAdd x8 y8) (.bin x8 .add y8) }
  , { name := "adder_cla_eq_rca_4", bits := 4, expectUnsat := true
    , expr := bvNotEq (bvClaAdd x4 y4 4) (bvRcaAdd x4 y4) }
  , { name := "unit_d6_lt_xor_4", bits := 4, expectUnsat := true
    , expr :=
        let h0 := BVLogicalExpr.literal (@BVPred.bin 4 x4 .ult (.const 2#4))
        let h1 := BVLogicalExpr.literal (@BVPred.bin 4 y4 .ult (.const 2#4))
        let hne := BVLogicalExpr.not (.literal (@BVPred.bin 4 x4 .eq y4))
        .gate .and (.gate .and h0 h1) (.gate .and hne (bvNotEq (.bin x4 .xor y4) (.const 1#4))) }
  , { name := "sat_rca_bug_8", bits := 8, expectUnsat := false
    , expr := bvNotEq (bvRcaAddBug x8 y8 3) (.bin x8 .add y8) }
  , { name := "sat_add_neq_xor_8", bits := 8, expectUnsat := false
    , expr := bvNotEq (.bin x8 .add y8) (.bin x8 .xor y8) }
  ]

/-! ## 2. `Lean.Environment → LKSF v2 ("LKS2" + IndFlags)` Dependency-Closure Exporter -/

open Lean

private def lkSfV1Magic : Nat := 0x46534B4C -- "LKSF" LE
private def lkSfV2Magic : Nat := 0x32534B4C -- "LKS2" LE

private def pushU8 (bs : ByteArray) (v : Nat) : ByteArray := bs.push (UInt8.ofNat (v &&& 0xFF))

private def pushU32LE (bs : ByteArray) (v : Nat) : ByteArray :=
  let bs := pushU8 bs v; let bs := pushU8 bs (v >>> 8)
  let bs := pushU8 bs (v >>> 16); pushU8 bs (v >>> 24)

private def pushU64LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU32LE (pushU32LE bs v) (v >>> 32)

private def pushStrBytes (bs : ByteArray) (s : String) : ByteArray :=
  let utf := s.toUTF8; (pushU32LE bs utf.size) ++ utf

private def pushIdxList (bs : ByteArray) (idxs : List Nat) : ByteArray :=
  idxs.foldl pushU32LE (pushU32LE bs idxs.length)

private partial def natToLimbs64 (n : Nat) : List Nat :=
  if n == 0 then [] else (n % (2 ^ 64)) :: natToLimbs64 (n / (2 ^ 64))

private def decodeKernelErr : Nat → String
  | 0 => "OK" | 1 => "UNKNOWN_CONST" | 2 => "ALREADY_DECLARED" | 3 => "DEF_TYPE_MISMATCH"
  | 4 => "DUP_UNIV_PARAM" | 5 => "EXPR_TYPE_MISMATCH" | 6 => "APP_TYPE_MISMATCH"
  | 7 => "TYPE_EXPECTED" | 8 => "FUNCTION_EXPECTED" | 9 => "DEEP_RECURSION"
  | 10 => "UNDEF_UNIV" | 11 => "IND_ERR" | 12 => "QUOT_ERR" | 13 => "OTHER_OR_GATE"
  | 14 => "FUEL_EXHAUSTED" | 15 => "OOM" | n => s!"ERR_{n}"

private inductive EncExprKey where
  | bvar (i : Nat)
  | sort (l : Nat)
  | const (n : Nat) (ls : List Nat)
  | app (f a : Nat)
  | lam (n t b bi : Nat)
  | forallE (n t b bi : Nat)
  | letE (n t v b nd : Nat)
  | nat64 (v : Nat)
  | natBig (v : Nat)
  | strLit (s : String)
  | proj (n i s : Nat)
  | mdata (e : Nat)
  deriving BEq, Hashable

private structure LksfEncSt where
  names : Array ByteArray := #[]
  nameMap : Std.HashMap Name Nat := {}
  levels : Array ByteArray := #[]
  levelMap : Std.HashMap Level Nat := {}
  exprs : Array ByteArray := #[]
  exprKeyMap : Std.HashMap EncExprKey Nat := {}
  exprMemo : Std.HashMap ExprStructEq Nat := {}
  mdataStripped : Nat := 0

private abbrev LksfEncM := StateT LksfEncSt (Except String)

private partial def internName (n : Name) : LksfEncM Nat := do
  if let some idx := (← get).nameMap[n]? then return idx
  let bytes ← match n with
    | .anonymous => pure (pushU8 ByteArray.empty 0)
    | .str pre s =>
      let pi ← internName pre
      pure (pushStrBytes (pushU32LE (pushU8 ByteArray.empty 1) pi) s)
    | .num pre k =>
      let pi ← internName pre
      pure (pushU64LE (pushU32LE (pushU8 ByteArray.empty 2) pi) k)
  let st ← get; let idx := st.names.size
  set { st with names := st.names.push bytes, nameMap := st.nameMap.insert n idx }
  return idx

private partial def internLevel (lv : Level) : LksfEncM Nat := do
  if let some idx := (← get).levelMap[lv]? then return idx
  let bytes ← match lv with
    | .zero => pure (pushU8 ByteArray.empty 0)
    | .succ u => pure (pushU32LE (pushU8 ByteArray.empty 1) (← internLevel u))
    | .max u v =>
      let ui ← internLevel u; let vi ← internLevel v
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 2) ui) vi)
    | .imax u v =>
      let ui ← internLevel u; let vi ← internLevel v
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 3) ui) vi)
    | .param nm => pure (pushU32LE (pushU8 ByteArray.empty 4) (← internName nm))
    | .mvar _ => throw s!"LKSF encoder encountered Level.mvar: {lv}"
  let st ← get; let idx := st.levels.size
  set { st with levels := st.levels.push bytes, levelMap := st.levelMap.insert lv idx }
  return idx

private def encodeBinderInfo : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

private def internExprKey (key : EncExprKey) (bytes : ByteArray) : LksfEncM Nat := do
  let st ← get
  if let some idx := st.exprKeyMap[key]? then return idx
  let idx := st.exprs.size
  set { st with exprs := st.exprs.push bytes, exprKeyMap := st.exprKeyMap.insert key idx }
  return idx

private partial def internExpr (stripMData : Bool) (e : Expr) : LksfEncM Nat := do
  let se : ExprStructEq := ⟨e⟩
  if let some idx := (← get).exprMemo[se]? then return idx
  let idx ← match e with
    | .bvar bv => internExprKey (.bvar bv) (pushU64LE (pushU8 ByteArray.empty 0) bv)
    | .sort lv =>
      let li ← internLevel lv
      internExprKey (.sort li) (pushU32LE (pushU8 ByteArray.empty 3) li)
    | .const nm lvs =>
      let ni ← internName nm; let lis ← lvs.mapM internLevel
      internExprKey (.const ni lis) (pushIdxList (pushU32LE (pushU8 ByteArray.empty 4) ni) lis)
    | .app f a =>
      let fi ← internExpr stripMData f; let ai ← internExpr stripMData a
      internExprKey (.app fi ai) (pushU32LE (pushU32LE (pushU8 ByteArray.empty 5) fi) ai)
    | .lam nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd; let biN := encodeBinderInfo bi
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 6) ni) ti) bdi) biN
      internExprKey (.lam ni ti bdi biN) bs
    | .forallE nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd; let biN := encodeBinderInfo bi
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 7) ni) ti) bdi) biN
      internExprKey (.forallE ni ti bdi biN) bs
    | .letE nm ty val bd nd =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let vi ← internExpr stripMData val; let bdi ← internExpr stripMData bd
      let ndN := if nd then 1 else 0
      let bs := pushU8
        (pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 8) ni) ti) vi) bdi) ndN
      internExprKey (.letE ni ti vi bdi ndN) bs
    | .lit (.natVal v) =>
      if v < 2 ^ 64 then
        internExprKey (.nat64 v) (pushU64LE (pushU8 ByteArray.empty 9) v)
      else
        let ls := natToLimbs64 v
        internExprKey (.natBig v)
          (ls.foldl pushU64LE (pushU32LE (pushU8 ByteArray.empty 12) ls.length))
    | .lit (.strVal s) => internExprKey (.strLit s) (pushStrBytes (pushU8 ByteArray.empty 10) s)
    | .proj nm fidx s =>
      let ni ← internName nm; let si ← internExpr stripMData s
      internExprKey (.proj ni fidx si)
        (pushU32LE (pushU64LE (pushU32LE (pushU8 ByteArray.empty 11) ni) fidx) si)
    | .mdata _ inner =>
      if stripMData then
        modify fun st => { st with mdataStripped := st.mdataStripped + 1 }
        internExpr stripMData inner
      else
        let ei ← internExpr stripMData inner
        internExprKey (.mdata ei) (pushU32LE (pushU8 ByteArray.empty 13) ei)
    | .fvar _ => throw "LKSF encoder encountered Expr.fvar"
    | .mvar _ => throw "LKSF encoder encountered Expr.mvar"
  modify fun st => { st with exprMemo := st.exprMemo.insert se idx }
  return idx

/-- Exact 1-byte Lean 4.38 inductive flags directly from `Lean.InductiveVal`. -/
private def encodeIndFlags (iv : InductiveVal) : Nat :=
  (if iv.isImpredicative then 1 else 0) |||
  (if iv.isK then 2 else 0) |||
  (if iv.hasProjections then 4 else 0) |||
  (if iv.hasEta then 8 else 0) |||
  (if iv.hasLargeElim then 16 else 0)

private inductive DeclUnit where
  | axU (name : Name) (lparams : List Name) (type : Expr) (isUnsafe : Bool)
  | defnU (v : DefinitionVal)
  | thmU (v : TheoremVal)
  | opaqueU (v : OpaqueVal)
  | quotU
  | mutualDefU (vs : List DefinitionVal)
  | inductU (lparams : List Name) (numParams : Nat) (isUnsafe : Bool)
      (types : List (InductiveVal × List ConstructorVal))

private def DeclUnit.repName : DeclUnit → Name
  | .axU nm _ _ _ => nm | .defnU v => v.name | .thmU v => v.name | .opaqueU v => v.name
  | .quotU => `Quot | .mutualDefU vs => (vs.head?.map (·.name)).getD .anonymous
  | .inductU _ _ _ ts => (ts.head?.map (·.1.name)).getD .anonymous

private def DeclUnit.kindTag : DeclUnit → String
  | .axU .. => "axiom" | .defnU _ => "defn" | .thmU _ => "thm" | .opaqueU _ => "opaque"
  | .quotU => "quot" | .mutualDefU _ => "mutualDef" | .inductU .. => "induct"

private partial def collectExprDeps (e : Expr) (seen : Std.HashSet Expr) (deps : Array Name) :
    Std.HashSet Expr × Array Name :=
  if seen.contains e then (seen, deps)
  else
    let seen := seen.insert e
    match e with
    | .const nm _ => (seen, deps.push nm)
    | .app f a =>
      let (seen, deps) := collectExprDeps f seen deps; collectExprDeps a seen deps
    | .lam _ ty bd _ | .forallE _ ty bd _ =>
      let (seen, deps) := collectExprDeps ty seen deps; collectExprDeps bd seen deps
    | .letE _ ty val bd _ =>
      let (seen, deps) := collectExprDeps ty seen deps
      let (seen, deps) := collectExprDeps val seen deps; collectExprDeps bd seen deps
    | .proj sNm _ inner => collectExprDeps inner seen (deps.push sNm)
    | .mdata _ inner => collectExprDeps inner seen deps
    | .lit (.natVal _) => (seen, deps.push ``Nat)
    | .lit (.strVal _) => (seen, deps.push ``String)
    | _ => (seen, deps)

private def collectExprsDeps (es : List Expr) : Array Name :=
  let (_, raw) := es.foldl (fun acc e => collectExprDeps e acc.1 acc.2) ({}, #[])
  (raw.foldl (fun (acc : Std.HashSet Name × Array Name) n =>
    if acc.1.contains n then acc else (acc.1.insert n, acc.2.push n)) ({}, #[])).2

private partial def canonicalUnitKey (env : Environment) (nm : Name) :
    Except String (Name × DeclUnit) := do
  let some ci := env.find? nm | throw s!"Missing constant in Environment: {nm}"
  match ci with
  | .defnInfo v =>
    if v.all.length > 1 then
      let vs ← v.all.mapM fun n => do
        match env.find? n with | some (.defnInfo dv) => pure dv | _ => throw s!"Missing {n}"
      return (v.all.head!, .mutualDefU vs)
    else return (v.name, .defnU v)
  | .thmInfo v => return (v.name, .thmU v)
  | .opaqueInfo v => return (v.name, .opaqueU v)
  | .quotInfo _ => return (`Quot, .quotU)
  | .ctorInfo cv => canonicalUnitKey env cv.induct
  | .recInfo rv =>
    let some rep := rv.all.head? | throw s!"Empty rec.all: {nm}"
    canonicalUnitKey env rep
  | .inductInfo iv =>
    let ts ← iv.all.mapM fun indNm => do
      let some (.inductInfo iv') := env.find? indNm | throw s!"Missing ind {indNm}"
      let cs ← iv'.ctors.mapM fun cNm => do
        let some (.ctorInfo cv) := env.find? cNm | throw s!"Missing ctor {cNm}"
        pure cv
      pure (iv', cs)
    return (iv.all.headD iv.name, .inductU iv.levelParams iv.numParams iv.isUnsafe ts)
  | other => return (other.name, .axU other.name other.levelParams other.type other.isUnsafe)

private def unitDeps (u : DeclUnit) : Array Name :=
  match u with
  | .axU _ _ ty _ => collectExprsDeps [ty]
  | .defnU v => collectExprsDeps [v.type, v.value]
  | .thmU v => collectExprsDeps [v.type, v.value]
  | .opaqueU v => collectExprsDeps [v.type, v.value]
  | .quotU => #[``Eq]
  | .mutualDefU vs =>
    let selfSet : Std.HashSet Name := vs.foldl (fun s v => s.insert v.name) {}
    let es := vs.foldl (fun a v => v.type :: v.value :: a) []
    (collectExprsDeps es).filter (!selfSet.contains ·)
  | .inductU _ _ _ ts =>
    let selfSet : Std.HashSet Name := ts.foldl (fun s (iv, cs) =>
      cs.foldl (fun s c => s.insert c.name) (s.insert iv.name)) {}
    let es := ts.foldl (fun a (iv, cs) => cs.foldl (fun a c => c.type :: a) (iv.type :: a)) []
    (collectExprsDeps es).filter (!selfSet.contains ·)

private structure ClosureSt where
  color : Std.HashMap Name UInt8 := {}
  order : Array DeclUnit := #[]

private partial def walkClosure (env : Environment) (nm : Name) :
    StateT ClosureSt (Except String) Unit := do
  let (key, unit) ← liftM (canonicalUnitKey env nm)
  if (← get).color[key]?.getD 0 != 0 then return ()
  modify fun st => { st with color := st.color.insert key 1 }
  for dep in unitDeps unit do walkClosure env dep
  modify fun st => { st with color := st.color.insert key 2, order := st.order.push unit }

private def collectClosure (env : Environment) (targets : List Name) :
    Except String (Array DeclUnit) := do
  let (_, st) ← (targets.forM (walkClosure env)).run {}
  return st.order

private def encodeCVal (name : Name) (lparams : List Name) (type : Expr) (stripMData : Bool) :
    LksfEncM ByteArray := do
  let ni ← internName name; let lpis ← lparams.mapM internName
  let ti ← internExpr stripMData type
  return pushU32LE (pushIdxList (pushU32LE ByteArray.empty ni) lpis) ti

private def encodeHints : ReducibilityHints → Nat × Nat
  | .opaque => (0, 0) | .abbrev => (1, 0) | .regular h => (2, h.toNat)

private def encodeSafety : DefinitionSafety → Nat
  | .unsafe => 0 | .safe => 1 | .partial => 2

private def encodeDeclUnit (v2 : Bool) (stripMData : Bool) (u : DeclUnit)
    (overrideFlags? : Option Nat := none) : LksfEncM ByteArray := do
  match u with
  | .axU nm lps ty iu =>
    let cv ← encodeCVal nm lps ty stripMData
    return pushU8 ((pushU8 ByteArray.empty 0) ++ cv) (if iu then 1 else 0)
  | .defnU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    let (hk, hh) := encodeHints v.hints
    let bs := pushU32LE ((pushU8 ByteArray.empty 1) ++ cv) vi
    return pushU8 (pushU32LE (pushU8 bs hk) hh) (encodeSafety v.safety)
  | .thmU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    return pushU32LE ((pushU8 ByteArray.empty 2) ++ cv) vi
  | .opaqueU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    return pushU8 (pushU32LE ((pushU8 ByteArray.empty 3) ++ cv) vi) (if v.isUnsafe then 1 else 0)
  | .quotU => return pushU8 ByteArray.empty 4
  | .mutualDefU vs =>
    let mut bs := pushU32LE (pushU8 ByteArray.empty 5) vs.length
    for v in vs do
      let cv ← encodeCVal v.name v.levelParams v.type stripMData
      let vi ← internExpr stripMData v.value
      let (hk, hh) := encodeHints v.hints
      bs := pushU8 (pushU32LE (pushU8 (pushU32LE (bs ++ cv) vi) hk) hh) (encodeSafety v.safety)
    return bs
  | .inductU lparams numParams isUnsafe ts =>
    let lpis ← lparams.mapM internName
    let mut bs := pushU32LE
      (pushU8 (pushU64LE (pushIdxList (pushU8 ByteArray.empty 6) lpis) numParams)
        (if isUnsafe then 1 else 0))
      ts.length
    for (iv, cs) in ts do
      let ni ← internName iv.name; let ti ← internExpr stripMData iv.type
      bs := pushU32LE (pushU32LE bs ni) ti
      if v2 then bs := pushU8 bs (overrideFlags?.getD (encodeIndFlags iv))
      bs := pushU32LE bs cs.length
      for c in cs do
        let cni ← internName c.name; let cti ← internExpr stripMData c.type
        bs := pushU32LE (pushU32LE bs cni) cti
    return bs

private def appendBA (dst src : ByteArray) : ByteArray := Id.run do
  let mut d := dst
  for i in [:src.size] do d := d.push (src.get! i)
  return d

private def encodeUnitsToLksf (units : Array DeclUnit) (v2 : Bool := true)
    (stripMData : Bool := true) (overrideFlags? : Option Nat := none) :
    Except String (ByteArray × LksfEncSt) := do
  let (declBytes, st) ←
    (units.mapM (fun u => encodeDeclUnit v2 stripMData u overrideFlags?)).run {}
  let mut out := ByteArray.emptyWithCapacity 65536
  out := pushU32LE out (if v2 then lkSfV2Magic else lkSfV1Magic)
  out := pushU32LE out st.names.size
  out := pushU32LE out st.levels.size
  out := pushU32LE out st.exprs.size
  out := pushU32LE out declBytes.size
  for nb in st.names do out := appendBA out nb
  for lb in st.levels do out := appendBA out lb
  for eb in st.exprs do out := appendBA out eb
  for db in declBytes do out := appendBA out db
  return (out, st)

private def loadPrivateEnv (mods : Array Name) : IO Environment := do
  let sp ← searchPathRef.get
  if sp.isEmpty then initSearchPath (← findSysroot)
  let imps := mods.map fun m =>
    { module := m, importAll := true, isExported := true, isMeta := false }
  return (← importModules imps {} (level := .private)).setExporting false

/-! ## 3. Universal `nb4`/`nb5` Kissat Streams + Security Exploit Payloads -/

private def nb4UnivNames (extraThms : List String) : List SfNameEnc :=
  [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ"
  , .str 0 "ByteArray", .str 5 "mk", .str 0 "UInt64", .str 7 "ofNat"
  , .str 0 "sizedToBa", .str 0 "zeroBa", .str 0 "Eq", .str 11 "refl"
  , .str 0 "Qbe3WpSing", .str 13 "mk_any", .str 0 "LeanQbe", .str 15 "Native"
  , .str 16 "evalNativeBinRc", .str 17 "bv_solve_bytes_buf", .str 0 "a", .str 0 "b"
  , .str 0 "b0", .str 0 "b1", .str 0 "w", .str 0 "h", .str 0 "u", .str 0 "α", .str 0 "n"
  ] ++ extraThms.map (.str 0)

private def nb4UnivLevels : List SfLevelEnc := [.zero, .succ 0, .param 25]

private def nb4UnivPreludeExprs : List SfExprEnc :=
  [ .sort 0, .sort 1, .const 2 [], .forallE 19 2 2
  , .const 5 [], .forallE 27 2 4, .const 6 [], .const 7 []
  , .forallE 27 2 7, .const 8 [], .bvar 0, .bvar 1
  , .bvar 2, .bvar 3, .app 6 10, .lam 27 2 14
  , .const 9 [], .const 10 [], .sort 2, .forallE 20 11 0
  , .forallE 19 10 19, .forallE 26 18 20, .const 11 [2]
  , .app 22 11, .app 23 10, .app 24 10, .forallE 19 10 25
  , .forallE 26 18 26, .forallE 23 4 0, .forallE 22 4 28
  , .forallE 21 4 29, .const 13 []
  , .app 31 12, .app 32 11, .app 33 10
  , .forallE 23 4 34, .forallE 22 4 35, .forallE 21 4 36
  , .app 16 12, .app 16 11, .app 17 10
  , .app 31 38, .app 41 39, .app 42 40
  , .forallE 24 43 7, .forallE 23 2 44, .forallE 22 2 45, .forallE 21 2 46
  , .litNat 0, .app 9 48, .lam 24 43 49, .lam 23 2 50
  , .lam 22 2 51, .lam 21 2 52
  , .const 18 [], .const 14 [], .const 11 [1], .const 12 [1] ]

private def nb4UnivPreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])]
  , .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])]
  , .inductDecl [] 0 0 [(7, 1, [(8, 8)])]
  , .defnDecl 9 [] 5 15 2 1 1, .defnDecl 10 [] 5 15 2 1 1
  , .inductDecl [25] 2 0 [(11, 21, [(12, 27)])]
  , .inductDecl [] 0 0 [(13, 30, [(14, 37)])]
  , .defnDecl 18 [] 47 53 2 2 1 ]

private def mkNb4UnivPinsBlob : List UInt8 :=
  let pins : List SfPinEnc :=
    [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1, .ctor 3 [] 2 2 0 0 0 0, .ctor 4 [] 3 2 1 0 1 0
    , .induct 5 [] 1 0 0 [5] [6] 0 0, .ctor 6 [] 5 5 0 0 1 0
    , .induct 7 [] 1 0 0 [7] [8] 0 0, .ctor 8 [] 8 7 0 0 1 0
    , .defn 9 [] 5 15 2 1 1, .defn 10 [] 5 15 2 1 1
    , .induct 13 [] 30 0 3 [13] [14] 0 0, .defn 18 [] 47 53 2 2 1 ]
  kwEncLkmvBlob (nb4UnivNames []) nb4UnivLevels (nb4UnivPreludeExprs.map KwExprEnc.base)
    { rslWpName := 18, evalWpName := 18, resOkHead := 16, prodMkHead := 17
    , csWithinHead := 9, csHead := 31, pins := pins }

private def kwEncExprFull : KwExprEnc → List UInt8
  | .base (.litNatBig n) =>
    let ls := natToLimbs64 n; sfPu8 12 ++ sfPu32 ls.length ++ ls.flatMap sfPu64
  | other => kwEncExpr other

private def kwEncLksfStreamFull (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (decls : List SfDeclEnc) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
  sfPu32 exprs.length ++ sfPu32 decls.length ++
  names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++
  exprs.flatMap kwEncExprFull ++ decls.flatMap sfEncDecl

private def mkNb4UnivLksfStream (claims : List (String × List UInt8 × List UInt8 × Nat × Nat)) :
    List UInt8 := Id.run do
  let names := nb4UnivNames (claims.map (·.1))
  let mut exprs := nb4UnivPreludeExprs; let mut decls := nb4UnivPreludeDecls
  let mut thmIdx := 28
  for (_, progBs, cfgBs, workCap, claimRet) in claims do
    let base := exprs.length
    exprs := exprs ++
      [ .litNatBig (encodeBytes progBs), .litNatBig (encodeBytes cfgBs), .litNat workCap
      , .app 16 (base + 0), .app 16 (base + 1), .app 17 (base + 2)
      , .app 55 (base + 3), .app (base + 6) (base + 4), .app (base + 7) (base + 5)
      , .app 54 (base + 0), .app (base + 9) (base + 1), .app (base + 10) (base + 2)
      , .app (base + 11) (base + 8), .litNat claimRet, .app 9 (base + 13)
      , .app 56 7, .app (base + 15) (base + 12), .app (base + 16) (base + 14)
      , .app 57 7, .app (base + 18) (base + 14) ]
    decls := decls ++ [.thmDecl thmIdx [] (base + 17) (base + 19)]
    thmIdx := thmIdx + 1
  return kwEncLksfStreamFull names nb4UnivLevels (exprs.map KwExprEnc.base) decls

private def nb5UnivNames (extraThms : List String) : List SfNameEnc :=
  [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ"
  , .str 0 "String", .str 5 "mk", .str 0 "UInt64", .str 0 "ByteArray", .str 8 "mk"
  , .str 0 "Eq", .str 10 "refl", .str 0 "NativeBinWp", .str 12 "mk_any"
  , .str 0 "evalNativeBinRc", .str 0 "a", .str 0 "b", .str 0 "sym"
  , .str 0 "b0", .str 0 "b1", .str 0 "w", .str 0 "h", .str 0 "u", .str 0 "α"
  ] ++ extraThms.map (.str 0)

private def nb5UnivLevels : List SfLevelEnc := [.zero, .succ 0, .param 22]

private def nb5UnivPreludeExprs : List KwExprEnc :=
  [ .base (.sort 0), .base (.sort 1), .base (.const 2 []), .base (.forallE 15 2 2)
  , .base (.const 5 []), .base (.forallE 15 2 4), .base (.const 7 []), .base (.const 8 [])
  , .base (.forallE 15 2 7), .base (.const 9 []), .base (.bvar 0), .base (.bvar 1)
  , .base (.bvar 2), .base (.bvar 3), .base (.sort 2), .base (.forallE 16 11 0)
  , .base (.forallE 15 10 15), .base (.forallE 23 14 16), .base (.const 10 [2])
  , .base (.app 18 11), .base (.app 19 10), .base (.app 20 10), .base (.forallE 15 10 21)
  , .base (.forallE 23 14 22), .base (.forallE 20 6 0), .base (.forallE 19 7 24)
  , .base (.forallE 18 7 25), .base (.forallE 17 4 26), .base (.const 12 [])
  , .base (.app 28 13), .base (.app 29 12), .base (.app 30 11), .base (.app 31 10)
  , .base (.forallE 20 6 32), .base (.forallE 19 7 33), .base (.forallE 18 7 34)
  , .base (.forallE 17 4 35), .base (.forallE 21 32 6), .base (.forallE 20 6 37)
  , .base (.forallE 19 7 38), .base (.forallE 18 7 39), .base (.forallE 17 4 40)
  , .base (.litNat 0), .base (.lam 21 32 42), .base (.lam 20 6 43)
  , .base (.lam 19 7 44), .base (.lam 18 7 45), .base (.lam 17 4 46)
  , .base (.const 14 []), .base (.const 13 []), .litStr "bv_solve_bytes_buf"
  , .base (.const 10 [1]), .base (.const 11 [1]) ]

private def nb5UnivPreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])], .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])], .defnDecl 7 [] 1 2 2 1 1
  , .inductDecl [] 0 0 [(8, 1, [(9, 8)])], .inductDecl [22] 2 0 [(10, 17, [(11, 23)])]
  , .inductDecl [] 0 0 [(12, 27, [(13, 36)])], .defnDecl 14 [] 41 47 2 2 1 ]

private def mkNb5UnivPinsBlob : List UInt8 :=
  let pins : List SfPinEnc :=
    [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1, .ctor 3 [] 2 2 0 0 0 0, .ctor 4 [] 3 2 1 0 1 0
    , .induct 5 [] 1 0 0 [5] [6] 0 0, .ctor 6 [] 5 5 0 0 1 0, .defn 7 [] 1 2 2 1 1
    , .induct 8 [] 1 0 0 [8] [9] 0 0, .ctor 9 [] 8 8 0 0 1 0
    , .induct 12 [] 27 0 4 [12] [13] 0 0, .ctor 13 [] 36 12 0 0 4 0
    , .defn 14 [] 41 47 2 2 1 ]
  kwEncLkmvBlob (nb5UnivNames []) nb5UnivLevels nb5UnivPreludeExprs
    { evalWpName := 14, csHead := 28, pins := pins }

private def mkNb5UnivLksfStream (thmNm : String) (progBs cfgBs : List UInt8)
    (workCap claimRet : Nat) : List UInt8 :=
  let base := nb5UnivPreludeExprs.length
  let extra : List KwExprEnc :=
    [ .base (.litNatBig (encodeBytes progBs)), .base (.litNatBig (encodeBytes cfgBs))
    , .base (.litNat workCap), .base (.app 9 (base + 0)), .base (.app 9 (base + 1))
    , .base (.app 49 50), .base (.app (base + 5) (base + 3))
    , .base (.app (base + 6) (base + 4)), .base (.app (base + 7) (base + 2))
    , .base (.app 48 50), .base (.app (base + 9) (base + 3))
    , .base (.app (base + 10) (base + 4)), .base (.app (base + 11) (base + 2))
    , .base (.app (base + 12) (base + 8)), .base (.litNat claimRet)
    , .base (.app 51 6), .base (.app (base + 15) (base + 13))
    , .base (.app (base + 16) (base + 14)), .base (.app 52 6)
    , .base (.app (base + 18) (base + 14)) ]
  kwEncLksfStreamFull (nb5UnivNames [thmNm]) nb5UnivLevels (nb5UnivPreludeExprs ++ extra)
    (nb5UnivPreludeDecls ++ [.thmDecl 24 [] (base + 17) (base + 19)])

/-- Security regression #1: fake `Nonempty` + `Classical.choice` -> `False`. -/
private def bsFakeNonemptyChoiceFalse : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "False", .str 0 "Nonempty", .str 0 "Classical", .str 3 "choice"
    , .str 0 "boom", .str 0 "u", .str 0 "α", .str 0 "p", .str 0 "hp", .str 0 "h" ]
    [.zero, .param 6]
    [ .sort 0, .sort 1, .bvar 0, .bvar 1, .forallE 7 1 0, .forallE 9 2 3, .forallE 8 0 5
    , .lam 7 1 6, .const 2 [1], .app 8 2, .forallE 10 9 3, .forallE 7 1 10, .const 1 []
    , .const 4 [0], .app 13 12, .lam 9 2 2, .lam 8 0 15, .app 14 16 ]
    [ .inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [6] 4 7 2 1 1
    , .axDecl 4 [6] 11 0, .thmDecl 5 [] 12 17 ]

/-- Security regression #2: fake `Iff`/`Eq` + `propext` -> `False`. -/
private def bsFakeEqIffPropextFalse : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "False", .str 0 "Iff", .str 0 "Eq", .str 0 "propext", .str 0 "boom"
    , .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "b", .str 0 "p", .str 0 "hp", .str 0 "h" ]
    [.zero, .succ 0, .param 6]
    [ .sort 0, .sort 2, .bvar 0, .bvar 1, .bvar 2, .const 1 [], .forallE 9 0 0, .forallE 8 0 6
    , .forallE 11 2 3, .forallE 10 0 8, .lam 9 0 9, .lam 8 0 10, .forallE 9 3 0, .forallE 8 2 12
    , .forallE 7 1 13, .lam 9 3 5, .lam 8 2 15, .lam 7 1 16, .const 2 [], .app 18 3, .app 19 2
    , .const 3 [1], .app 21 0, .app 22 4, .app 23 3, .forallE 12 20 24, .forallE 9 0 25
    , .forallE 8 0 26, .const 4 [], .app 28 5, .app 29 5, .lam 11 2 2, .lam 10 0 31, .app 30 32 ]
    [ .inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [] 7 11 2 1 1, .defnDecl 3 [6] 14 17 2 1 1
    , .axDecl 4 [] 27 0, .thmDecl 5 [] 5 33 ]

/-- Security regression #3: `unsafe def badLoop : False := badLoop`. -/
private def bsUnsafeDefBadLoop : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "False", .str 0 "badLoop"] [.zero] [.sort 0, .const 1 [], .const 2 []]
    [.inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [] 1 2 2 1 0]

/-- Security regression #4: `evilBA` wrapper spoofing `ByteArray.mk unsat` over SAT input. -/
private def bs_kissat_evil_ba_wrapper : List UInt8 :=
  let names := kwBaseNames "mk_bv_unsat" "kissat_unsat_ok" ++
    [.str 0 "evilBA", .str 0 "evil_20_eq_10"]
  let baseExprs :=
    kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20
  let extra : List KwExprEnc :=
    [ .base (.lam 17 2 31), .base (.const 26 []), .base (.litNatBig kissatSatProgNat)
    , .base (.app 85 86), .base (.app 62 87), .base (.app 88 33), .base (.app 89 34)
    , .base (.app 90 71), .base (.litNat 10), .base (.app 78 91), .base (.app 93 92)
    , .base (.app 82 92) ]
  kwEncLksfStream names kwBaseLevels (baseExprs ++ extra)
    (kwBasePreludeDecls ++ [.defnDecl 26 [] 8 84 2 1 1, .thmDecl 27 [] 94 95])

/-! ## 4. Live `FastInterp.RB64` (`AVM.run`, Native C) V3 Runner, Budget Probe & Bisector -/

private structure RunV3Result where
  rc : Nat
  hits : Nat
  leaked : Nat
  elapsedMs : Nat

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

private def padMvBytes (bs : List UInt8) (padLen : Nat := 4096) : List UInt8 :=
  if bs.length >= padLen then bs else bs ++ List.replicate (padLen - bs.length) 0

private def v3AuxAddr : Nat := 0x4000
private def v3SlabAddr : Nat := 0x10000
private def v3SmallSlabLen : Nat := 524288     -- 512 KiB fast arena for small closures & Kissat
private def v3BigSlabLen : Nat := 3145728      -- 3 MiB arena for >40 KB 200-500-decl files
private def v3InAddr : Nat := 0x2000_0000      -- non-overlapping input window
private def v3RoBaseNat : Nat := 0x1000_0000

private def materializeV3Ro (mod : LeanQbe.T.Module) :
    IO (List UInt8 × List FastInterp.RoEntry) := do
  let (roBA, symMap, _) ← match FastInterp.materializeRodataBytes mod
      (UInt64.ofNat v3RoBaseNat) with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"materializeRodataBytes failed: {e}")
  return (roBA.data.toList, symMap)

private def compileV3Prog (mod : LeanQbe.T.Module) :
    IO (FastInterp.Prog × List UInt8 × List FastInterp.RoEntry) := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt mod
      (roBase := UInt64.ofNat v3RoBaseNat) with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile failed: {repr e}")
  let (roBs, symMap) ← materializeV3Ro mod
  return (prog, roBs, symMap)

private def runSingleFileV3Budget (prog : FastInterp.Prog) (baseMem : Mem 64)
    (slabLen : Nat) (fileBA : ByteArray) (budgetPacked : Nat := 0)
    (stepCap : Nat := 60000000) : IO RunV3Result := do
  let fileBs := fileBA.data.toList
  let m0 := (baseMem.union (fileBs.At (BitVec.ofNat 64 v3InAddr))).union
    ((List.replicate 64 (0 : UInt8)).At (BitVec.ofNat 64 v3AuxAddr))
  let (entry, args) : String × List UInt64 :=
    if budgetPacked == 0 then
      ("lk_sf_v3_check_single_file_std3",
        [ UInt64.ofNat v3SlabAddr, UInt64.ofNat slabLen, UInt64.ofNat v3InAddr
        , UInt64.ofNat fileBs.length, UInt64.ofNat v3AuxAddr ])
    else
      ("lk_sf_v3_check_single_file_std3_budget",
        [ UInt64.ofNat v3SlabAddr, UInt64.ofNat slabLen, UInt64.ofNat v3InAddr
        , UInt64.ofNat fileBs.length, UInt64.ofNat v3AuxAddr, UInt64.ofNat budgetPacked ])
  let t0 ← IO.monoMsNow
  match FastInterp.AVM.run prog stepCap (FastInterp.AVM.init prog entry args m0) with
  | .done vs mF =>
    let t1 ← IO.monoMsNow
    let [rc] := vs | throw (IO.userError s!"{entry} arity mismatch")
    return { rc := rc.toNat, hits := readU64Mem mF (BitVec.ofNat 64 v3AuxAddr)
           , leaked := readU64Mem mF (BitVec.ofNat 64 (v3SlabAddr + 1576)), elapsedMs := t1 - t0 }
  | .outOfFuel =>
    let t1 ← IO.monoMsNow
    return { rc := 99, hits := 0, leaked := 0, elapsedMs := t1 - t0 }
  | .trap => throw (IO.userError s!"AVM {entry} trapped (len={fileBA.size})")

/-- Exact `(fuel, rec_depth)` high-water mark verifier & galloping binary search.
Checks tight `(fl, rd)` hints first (`pass(rd, fl) ∧ fail(rd-1, maxFl) ∧ fail(128, fl-1)`),
proving exactness in 3 runs instead of ~18, falling back to full galloping bisect otherwise. -/
private def measureBudgetHwm (prog : FastInterp.Prog) (baseMem : Mem 64)
    (slabLen : Nat) (fileBA : ByteArray) (hints : Array (Nat × Nat) := #[])
    (maxFuel : Nat := 256) : IO (Nat × Nat) := do
  for (hFl, hRd) in hints do
    if hRd >= 1 && hRd <= 128 && hFl >= 1 && hFl <= maxFuel then
      let rOk ← runSingleFileV3Budget prog baseMem slabLen fileBA ((hRd <<< 32) ||| hFl)
      if rOk.rc == 0 then
        let rdTight ←
          if hRd == 1 then pure true
          else do
            let bud := ((hRd - 1) <<< 32) ||| maxFuel
            let r ← runSingleFileV3Budget prog baseMem slabLen fileBA bud
            pure (r.rc != 0)
        if rdTight then
          let flTight ←
            if hFl == 1 then pure true
            else do
              let bud := (128 <<< 32) ||| (hFl - 1)
              let r ← runSingleFileV3Budget prog baseMem slabLen fileBA bud
              pure (r.rc != 0)
          if flTight then return (hFl, hRd)
  let mut rdLo : Nat := 1
  let mut rdHi : Nat := 128
  let mut step : Nat := 1
  while step < 128 do
    let r ← runSingleFileV3Budget prog baseMem slabLen fileBA ((step <<< 32) ||| maxFuel)
    if r.rc == 0 then rdHi := step; break
    else rdLo := step + 1; step := min 128 (step * 2)
  while rdLo < rdHi do
    let mid := (rdLo + rdHi) / 2
    let r ← runSingleFileV3Budget prog baseMem slabLen fileBA ((mid <<< 32) ||| maxFuel)
    if r.rc == 0 then rdHi := mid else rdLo := mid + 1
  let mut flLo : Nat := 1
  let mut flHi : Nat := maxFuel
  step := 1
  while step < maxFuel do
    let r ← runSingleFileV3Budget prog baseMem slabLen fileBA ((128 <<< 32) ||| step)
    if r.rc == 0 then flHi := step; break
    else flLo := step + 1; step := min maxFuel (step * 2)
  while flLo < flHi do
    let mid := (flLo + flHi) / 2
    let r ← runSingleFileV3Budget prog baseMem slabLen fileBA ((128 <<< 32) ||| mid)
    if r.rc == 0 then flHi := mid else flLo := mid + 1
  return (flLo, rdLo)

/-- Galloping + binary search for the first failing decl index in `units` on
`lk_sf_v3_check_single_file_std3` (uses fast 512 KiB arena for small prefixes). -/
private def bisectFirstFailureV3 (prog : FastInterp.Prog) (smallMem bigMem : Mem 64)
    (units : Array DeclUnit) (fullRes : RunV3Result) :
    IO (Option (Nat × DeclUnit × RunV3Result)) := do
  if fullRes.rc == 0 then return none
  let checkK (k : Nat) : IO RunV3Result := do
    let (bs, _) ← IO.ofExcept (encodeUnitsToLksf (units.extract 0 k) true true)
    if bs.size > 40000 then
      runSingleFileV3Budget prog bigMem v3BigSlabLen bs 0 15000000
    else
      runSingleFileV3Budget prog smallMem v3SmallSlabLen bs 0 15000000
  let mut lo : Nat := 1
  let mut hi : Nat := units.size
  let mut failRes := fullRes
  let mut step : Nat := 8
  while step < units.size do
    let r ← checkK step
    if r.rc == 0 then
      lo := step + 1
      step := step * 2
    else
      hi := step
      failRes := r
      break
  while lo < hi do
    let mid := (lo + hi) / 2
    let r ← checkK mid
    if r.rc == 0 then lo := mid + 1 else hi := mid; failRes := r
  if lo != hi || failRes.rc == 0 then failRes ← checkK lo
  let some u := units[lo - 1]? | return none
  return some (lo - 1, u, failRes)

/-! ## 5. Live Execution Suites A + B + C (`#eval show CoreM Unit`) -/

private def runSuiteA (env privEnv : Environment) (prog : FastInterp.Prog)
    (smallMem bigMem : Mem 64) : IO Unit := do
  IO.println "=== SUITE A: LKSF v1/v2 PROTOCOL & LIVE 200-500-DECL REPO CLOSURES ==="
  let v1Units ← IO.ofExcept (collectClosure env [``v3_ptt_eq_refl_succ, ``v3_ptt_imp_trans])
  let (bsV1, _) ← IO.ofExcept (encodeUnitsToLksf v1Units false true)
  let rV1 ← runSingleFileV3Budget prog smallMem v3SmallSlabLen bsV1
  IO.println s!"  [compat LKSF v1] decls={v1Units.size} bytes={bsV1.size} \
    rc={rV1.rc} leaked={rV1.leaked} {rV1.elapsedMs}ms"
  if rV1.rc != 0 || rV1.leaked != 0 then
    throw (IO.userError s!"LKSF v1 compat failed: rc={rV1.rc} leaked={rV1.leaked}")
  let fUnits ← IO.ofExcept (collectClosure env [``v3_ptt_false_elim_prop])
  let (bsFalseV2, _) ← IO.ofExcept (encodeUnitsToLksf fUnits true true)
  let rFalse ← runSingleFileV3Budget prog smallMem v3SmallSlabLen bsFalseV2
  IO.println s!"  [LKSF v2 False.rec largeElim] decls={fUnits.size} bytes={bsFalseV2.size} \
    rc={rFalse.rc} leaked={rFalse.leaked} {rFalse.elapsedMs}ms"
  if rFalse.rc != 0 || rFalse.leaked != 0 then
    throw (IO.userError s!"LKSF v2 False.rec failed: rc={rFalse.rc} leaked={rFalse.leaked}")
  let mUnits := v1Units.map fun u =>
    match u with | .thmU tv => .thmU { tv with value := .mdata {} tv.value } | o => o
  let (bsMdRaw, _) ← IO.ofExcept (encodeUnitsToLksf mUnits true false)
  let rMdRaw ← runSingleFileV3Budget prog smallMem v3SmallSlabLen bsMdRaw
  if rMdRaw.rc != 13 || rMdRaw.leaked != 0 then
    throw (IO.userError s!"mdata raw expected rc=13 leaked=0, got rc={rMdRaw.rc} l={rMdRaw.leaked}")
  let repoTargets : List (String × Environment × List Name × Bool) :=
    [ ("Init.Nat.add", privEnv, [``Nat.add], false)
    , ("Init.BitVec", privEnv, [``BitVec], false)
    , ("Bitblast.BVProgInit.bvpMagic", env, [``BVProgInit.bvpMagic], true)
    , ("SingleFile.Codec.SfDeclEnc", env, [``SfDeclEnc], false)
    , ("Bitblast.Ref.BVProg.wordsToBytesLE", privEnv, [``BVProg.wordsToBytesLE], false)
    , ("Bitblast.Ref.BVProg.parseWords", privEnv, [``BVProg.parseWords], false)
    , ("Bitblast.Ref.Aig.Wf", privEnv, [``LeanQbe.T.Examples.Bitblast.Ref.Aig.Wf], false)
    , ("NativeBvSolveProc.bvSolveBufDom_of_len_le", env,
        [``LeanQbe.T.Examples.Native.NativeBvSolveProc.bvSolveBufDom_of_len_le], false) ]
  let mut hwmHints : Array (Nat × Nat) := #[(50, 9), (50, 8), (14, 5)]
  for (label, useEnv, targets, mustPass) in repoTargets do
    let units ← IO.ofExcept (collectClosure useEnv targets)
    let (bs, encSt) ← IO.ofExcept (encodeUnitsToLksf units true true)
    let (useMem, useSlab, useCap) :=
      if bs.size > 40000 then (bigMem, v3BigSlabLen, 200000000)
      else (smallMem, v3SmallSlabLen, 200000000)
    let res ← runSingleFileV3Budget prog useMem useSlab bs 0 useCap
    if res.leaked != 0 then
      throw (IO.userError s!"{label}: memory leak detected ({res.leaked}) rc={res.rc}")
    if res.rc == 0 then
      let (flHwm, rdHwm) ← measureBudgetHwm prog useMem useSlab bs hwmHints
      if !hwmHints.contains (flHwm, rdHwm) then hwmHints := hwmHints.push (flHwm, rdHwm)
      IO.println s!"  PASS {label}: decls={units.size} exprs={encSt.exprs.size} \
        bytes={bs.size} rc=0 leaked=0 hwm=(fuel={flHwm}, rec_depth={rdHwm}) {res.elapsedMs}ms"
    else
      if mustPass then
        throw (IO.userError
          s!"Expected PASS on {label}, got rc={res.rc} ({decodeKernelErr res.rc})")
      match ← bisectFirstFailureV3 prog smallMem bigMem units res with
      | none => throw (IO.userError s!"Inconsistent bisect on {label}")
      | some (idx, failU, fRes) =>
        if fRes.leaked != 0 then
          throw (IO.userError s!"{label}: bisect leak ({fRes.leaked})")
        let hwmStr ←
          if idx > 0 && idx <= 32 then
            let pref := units.extract 0 idx
            let (pBs, _) ← IO.ofExcept (encodeUnitsToLksf pref true true)
            let (flHwm, rdHwm) ← measureBudgetHwm prog smallMem v3SmallSlabLen pBs hwmHints
            if !hwmHints.contains (flHwm, rdHwm) then hwmHints := hwmHints.push (flHwm, rdHwm)
            pure s!"prefix_hwm=(fuel={flHwm}, rec_depth={rdHwm})"
          else pure s!"prefix_ok={idx}"
        IO.println s!"  BLOCKER {label}: decls={units.size} exprs={encSt.exprs.size} \
          bytes={bs.size} full_rc={res.rc}({decodeKernelErr res.rc}) \
          first_fail=[{idx}/{units.size}] decl={failU.repName} \
          ({failU.kindTag}) rc={fRes.rc}({decodeKernelErr fRes.rc}) leaked={fRes.leaked} \
          {hwmStr} {res.elapsedMs}ms"

private def runSuiteB (prog : FastInterp.Prog) (memNb4 memNb5 memDef : Mem 64) : IO Unit := do
  IO.println "=== SUITE B: LIVE REAL KISSAT BITVEC CIRCUITS (lk_sf_v3_check_single_file_std3) ==="
  let cfgBs := kissatFuelBytes; let workCap : Nat := 262144
  let mut unsatClaims : List (String × List UInt8 × List UInt8 × Nat × Nat) := []
  for tc in realBvBenchCases do
    let some ws := BVProg.encode tc.expr | throw (IO.userError s!"encode failed: {tc.name}")
    let progBs := BVProg.wordsToBytesLE ws
    let lksfNb4 := mkNb4UnivLksfStream [(s!"thm_{tc.name}", progBs, cfgBs, workCap, 20)]
    let res ← runSingleFileV3Budget prog memNb4 v3SmallSlabLen ⟨lksfNb4.toArray⟩ 0 400000000
    IO.println s!"  [nb4 v3] {tc.name} ({tc.bits}b, expectUnsat={tc.expectUnsat}): \
      bvp1={progBs.length}B lksf={lksfNb4.length}B rc={res.rc} hits={res.hits} \
      leaked={res.leaked} {res.elapsedMs}ms"
    if res.leaked != 0 || res.hits != 1 then
      throw (IO.userError s!"{tc.name}: hits={res.hits} leaked={res.leaked}")
    if tc.expectUnsat then
      if res.rc != 0 then throw (IO.userError s!"{tc.name}: UNSAT expected rc=0, got {res.rc}")
      unsatClaims := unsatClaims ++ [(s!"thm_{tc.name}", progBs, cfgBs, workCap, 20)]
    else
      if res.rc != 3 then throw (IO.userError s!"{tc.name}: SAT expected rc=3, got {res.rc}")
  let lksfBundle := mkNb4UnivLksfStream unsatClaims
  let rB ← runSingleFileV3Budget prog memNb4 v3SmallSlabLen ⟨lksfBundle.toArray⟩ 0 800000000
  IO.println s!"  [nb4 9-thm bundle] lksf={lksfBundle.length}B rc={rB.rc} hits={rB.hits} \
    leaked={rB.leaked} {rB.elapsedMs}ms"
  if rB.rc != 0 || rB.hits != unsatClaims.length || rB.leaked != 0 then
    throw (IO.userError s!"9-thm bundle failed: rc={rB.rc} hits={rB.hits} leaked={rB.leaked}")
  for targetName in ["adder_rca_eq_add_8", "sat_rca_bug_8"] do
    let some tc := realBvBenchCases.find? (·.name == targetName)
      | throw (IO.userError s!"missing {targetName}")
    let some ws := BVProg.encode tc.expr | throw (IO.userError "encode failed")
    let lksf5 := mkNb5UnivLksfStream s!"thm5_{tc.name}" (BVProg.wordsToBytesLE ws) cfgBs workCap 20
    let r5 ← runSingleFileV3Budget prog memNb5 v3SmallSlabLen ⟨lksf5.toArray⟩ 0 400000000
    IO.println s!"  [nb5 v3] {tc.name}: lksf={lksf5.length}B rc={r5.rc} hits={r5.hits} \
      leaked={r5.leaked} {r5.elapsedMs}ms"
    if r5.leaked != 0 || r5.hits != 1 then
      throw (IO.userError s!"nb5 {tc.name}: hits={r5.hits} leaked={r5.leaked}")
    if tc.expectUnsat && r5.rc != 0 then
      throw (IO.userError s!"nb5 {tc.name}: expected rc=0, got {r5.rc}")
    if !tc.expectUnsat && r5.rc != 3 then
      throw (IO.userError s!"nb5 {tc.name}: expected rc=3, got {r5.rc}")
  let rDef ← runSingleFileV3Budget prog memDef v3SmallSlabLen ⟨bs_kissat.toArray⟩
  IO.println s!"  [default mv_kissat] bs_kissat: rc={rDef.rc} hits={rDef.hits} \
    leaked={rDef.leaked} {rDef.elapsedMs}ms"
  if rDef.rc != 0 || rDef.hits != 1 || rDef.leaked != 0 then
    throw (IO.userError s!"default bs_kissat failed: rc={rDef.rc} hits={rDef.hits}")

private def runSuiteC (env : Environment) (prog : FastInterp.Prog)
    (memDef : Mem 64) : IO Unit := do
  IO.println "=== SUITE C: SECURITY EXPLOIT & INDFLAGS REGRESSIONS (leaked == 0) ==="
  let secCases : List (String × List UInt8 × Option Nat) :=
    [ ("bsFakeNonemptyChoiceFalse", bsFakeNonemptyChoiceFalse, some 13)
    , ("bsFakeEqIffPropextFalse", bsFakeEqIffPropextFalse, some 13)
    , ("bsUnsafeDefBadLoop", bsUnsafeDefBadLoop, some 13)
    , ("bs_kissat_evil_ba_wrapper", bs_kissat_evil_ba_wrapper, none) ]
  for (nm, bs, expRc?) in secCases do
    let r ← runSingleFileV3Budget prog memDef v3SmallSlabLen ⟨bs.toArray⟩
    IO.println s!"  [sec] {nm}: rc={r.rc} ({decodeKernelErr r.rc}) hits={r.hits} \
      leaked={r.leaked} {r.elapsedMs}ms"
    if r.rc == 0 || r.hits != 0 || r.leaked != 0 then
      throw (IO.userError s!"Security regression {nm} failed: rc={r.rc} hits={r.hits} l={r.leaked}")
    if let some exp := expRc? then
      if r.rc != exp then
        throw (IO.userError s!"Security regression {nm}: expected rc={exp}, got {r.rc}")
  let fUnits ← IO.ofExcept (collectClosure env [``v3_ptt_false_elim_prop])
  for (lbl, badFlags) in [("indflags_bit5_0x20", 0x20), ("indflags_0xFF", 0xFF),
      ("indflags_eta_no_proj_0x08", 0x08)] do
    let (bsBad, _) ← IO.ofExcept (encodeUnitsToLksf fUnits true true (some badFlags))
    let r ← runSingleFileV3Budget prog memDef v3SmallSlabLen bsBad
    IO.println s!"  [sec-v2] {lbl} (flags=0x{Nat.toDigits 16 badFlags |> String.ofList}): \
      rc={r.rc} ({decodeKernelErr r.rc}) hits={r.hits} leaked={r.leaked} {r.elapsedMs}ms"
    if r.rc != 13 || r.hits != 0 || r.leaked != 0 then
      throw (IO.userError s!"Bad indflags {lbl} expected rc=13 hits=0 leaked=0, got rc={r.rc}")

#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let (prog, memNb4, bigNb4, memNb5, memDef) ← do
    let allFns := lkSfV3FullMod.fns ++ bvSolveBufUnit.mod.fns
    let roEntry : NativeBinTableEntry :=
      { roNameSym := "lk_sf_v3_repo_ro_bv_solve"
      , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
      , fnSym := "bv_solve_bytes_buf"
      , maxWorkCap := 262144
      , outLen := 0 }
    let mkRo (mv : List UInt8) :=
      mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" [roEntry] (padMvBytes mv)
    let modNb4 : LeanQbe.T.Module :=
      { fns := allFns, externs := [], exits := [], rodata := mkRo mkNb4UnivPinsBlob }
    let (prog, roNb4, symsNb4) ← compileV3Prog modNb4
    let (roNb5, symsNb5) ← materializeV3Ro { modNb4 with rodata := mkRo mkNb5UnivPinsBlob }
    let (roDef, symsDef) ← materializeV3Ro { modNb4 with rodata := mkRo mv_kissat }
    if symsNb4 != symsNb5 || symsNb4 != symsDef then
      throwError "rodata symbol layout mismatch across padded builtinMv blobs"
    let smallSlab : Mem 64 :=
      (List.replicate v3SmallSlabLen (0 : UInt8)).At (BitVec.ofNat 64 v3SlabAddr)
    let bigSlab : Mem 64 :=
      (List.replicate v3BigSlabLen (0 : UInt8)).At (BitVec.ofNat 64 v3SlabAddr)
    let roAddr := BitVec.ofNat 64 v3RoBaseNat
    pure (prog, smallSlab.union (roNb4.At roAddr), bigSlab.union (roNb4.At roAddr),
      smallSlab.union (roNb5.At roAddr), smallSlab.union (roDef.At roAddr))
  let privMods : Array Name :=
    #[ `LeanQbe.T.Examples.Bitblast.Ref.BVProg
     , `LeanQbe.T.Examples.Bitblast.Ref.Aig
     , `LeanQbe.T.Examples.Bitblast.Ref.Tseitin
     , `LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
     , `LeanQbe.T.Examples.Kissat.Spec.Core
     , `LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness ]
  let privEnv ← loadPrivateEnv privMods
  runSuiteA env privEnv prog memNb4 bigNb4
  runSuiteB prog memNb4 memNb5 memDef
  runSuiteC env prog memDef
  IO.println "SF_E6_V3_REPO_KISSAT_TEST_ALL_PASSED"

end

end LeanQbeTest.T.Lk4fSfV3RepoKissatTest
