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
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec

/-!
# Stage-1 `lk_sf_v2_check_single_file_std3` Repo & Live Kissat Test (`Lk4fSfV2RepoKissatTest`)

Standalone arch-free `[M6]` leaf test (`0` `public import`s, `0` X64/Arm64 imports, `<= std3`,
`0` `sorry`, `0` `axiom`, `0` `maxHeartbeats`, `0` open structures) exercising the verified
1-input `std3`-only kernel entrypoint **`lk_sf_v2_check_single_file_std3`** LIVE via
`FastInterp.RB64` on real `leanqbe` repository declarations and real multi-gate Kissat-solved
BitVec circuits BEFORE Stage-3 full-repo upgrades:

1. **Reusable `Lean.Environment → LKSF ByteArray` Dependency-Closure Exporter & Exact Phase-1
   `KernelV2` Compatibility Profiler** (`exportClosureToLksf`, `profileUnits`,
   `profileUnitsCached`):
   - Exact `LKSF` wire format (`magic = "LKSF"`, decl tags `0..6`, expr/level/name DAG interning).
   - Topological `ConstantInfo` dependency closure with optional `stripMData : Bool := true`.
   - Exact Phase-1 `KernelV2` compatibility profile (decl kinds, `.mdata` count, max expr/name depth
     vs `64`, non-Phase-1 inductives, Lean 4.38 inductive-flag gaps, `.proj` / large-elim `.rec`
     usage, and non-`std3` / `LeanQbeAttest` `_native_obs`/`_interp_obs` axioms).
2. **Test Suite A — Live Real Repo Closures Exported Directly from `Lean.Environment`:**
   - Runs `lk_sf_v2_check_single_file_std3` live on real `Init` and `LeanQbe` declarations exported
     directly from `Lean.Environment`, verifying `rc = 0, leaked = 0` on Phase-1-clean closures,
     verifying `stripMData = false` rejects `.mdata` (`rc = 13`) while `stripMData = true` passes,
     and prefix-bisecting failing real closures to exact `(decl, rc, KernelErr, root cause)`.
3. **Test Suite B — Live Real Kissat-Solved Multi-Gate BitVec Circuits (`bv_decide_qbe` /
   `Bitblast`):**
   - Encodes real multi-gate/multi-clause UNSAT & SAT BitVec circuits (from `UnitTest`,
     `AcMulTest`, and `AdderCircuits`: bitwise absorption, carry-split add, add comm/assoc, 4-bit
     mul comm, 8-bit Ripple-Carry Adder vs `+`, 4-bit Carry-Lookahead vs Ripple-Carry Adder,
     multi-predicate `ult`/`xor`, plus mutated-adder SAT counterexamples) into `BVP1` payloads and
     runs **`lk_sf_v2_check_single_file_std3`** LIVE on both 4-arg `.data.rel.ro` (`nb4`) and
     5-arg (`nb5`) `evalNativeBinRc` ABIs + combined 9-theorem single-file stream (`hits = 9`).
4. **Test Suite C — Empirical Stage-3 Upgrade Gap Report Across Real Kissat/Bitblast Closures:**
   - Profiles real repo closures (`NativeBvSolveProc`, `Bitblast.Ref`, `BVProgInitBridge`,
     `Kissat.Spec.Core`, `SingleFile.KissatWitness`, `SingleFile.ConcreteWitnessesCodec`) and
     prints a complete data-driven Stage-3 upgrade table.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2RepoKissatTest

open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSfV2RepoKissatTest leaked arch imports: {arch.toList}"

/-! ## 1. Pure-Lean Repo Theorems (`<= std3`, `#assert_std3`) & Real BitVec Circuits -/

-- Small pure-type-theory real-repo test theorems (in `Lean.Environment`, Phase-1 clean).
private theorem repo_ptt_eq_refl_succ :
    Eq (α := Nat) (Nat.succ Nat.zero) (Nat.succ Nat.zero) :=
  Eq.refl (Nat.succ Nat.zero)

private theorem repo_ptt_imp_trans {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) : P → R :=
  fun hp => h2 (h1 hp)

private theorem repo_ptt_false_elim_prop {P : Prop} (h : False) : P :=
  False.rec (motive := fun _ => P) h

private theorem repo_ptt_bv_binop_eq :
    Eq (α := BVProgInit.BVBinOp) BVProgInit.BVBinOp.xor BVProgInit.BVBinOp.xor :=
  Eq.refl BVProgInit.BVBinOp.xor

private theorem repo_ptt_bv_unop_eq :
    Eq (α := BVProgInit.BVUnOp)
      (BVProgInit.BVUnOp.rotateLeft (Nat.succ Nat.zero))
      (BVProgInit.BVUnOp.rotateLeft (Nat.succ Nat.zero)) :=
  Eq.refl (BVProgInit.BVUnOp.rotateLeft (Nat.succ Nat.zero))

private theorem repo_ptt_sf_level_eq :
    Eq (α := SfLevelEnc) (SfLevelEnc.succ Nat.zero) (SfLevelEnc.succ Nat.zero) :=
  Eq.refl (SfLevelEnc.succ Nat.zero)

private theorem repoKissat_std3_bundle : True := by
  let _ := @repo_ptt_eq_refl_succ
  let _ := @repo_ptt_imp_trans
  let _ := @repo_ptt_false_elim_prop
  let _ := @repo_ptt_bv_binop_eq
  let _ := @repo_ptt_bv_unop_eq
  let _ := @repo_ptt_sf_level_eq
  trivial

#assert_std3 repoKissat_std3_bundle

meta section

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
    let loExpr := joinBitsAux bits lo half
    let hiExpr := joinBitsAux bits (lo + half) (len - half)
    .append hiExpr loExpr (by omega)
termination_by len

private def joinBits (w : Nat) (bits : Array W1) : BVExpr w :=
  joinBitsAux bits 0 w

private def fullAdder (a b cin : W1) : W1 × W1 :=
  let p := wXor a b
  let s := wXor p cin
  let c := wOr (wAnd a b) (wAnd p cin)
  (s, c)

/-- Gate-level Ripple-Carry Adder (`O(w)` gates, from `BvDecideQbeTest.AdderCircuits.bvRcaAdd`). -/
private def bvRcaAdd {w : Nat} (a b : BVExpr w) : BVExpr w :=
  Id.run do
    let xs := extractBits a
    let ys := extractBits b
    let mut c := w0
    let mut out := Array.emptyWithCapacity w
    for i in [:w] do
      let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) c
      out := out.push s
      c := c'
    return joinBits w out

/-- Mutated Ripple-Carry Adder dropping carry-in on bit `bugBit` (for SAT counterexample test). -/
private def bvRcaAddBug {w : Nat} (a b : BVExpr w) (bugBit : Nat := 3) : BVExpr w :=
  Id.run do
    let xs := extractBits a
    let ys := extractBits b
    let mut c := w0
    let mut out := Array.emptyWithCapacity w
    for i in [:w] do
      let cin := if i == bugBit then w0 else c
      let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) cin
      out := out.push s
      c := c'
    return joinBits w out

/-- Gate-level Block Carry-Lookahead Adder (`blk = 4`, from `AdderCircuits.bvClaAdd`). -/
private def bvClaAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w :=
  Id.run do
    let blk := max 1 blk
    let xs := extractBits a
    let ys := extractBits b
    let mut c := w0
    let mut out := Array.emptyWithCapacity w
    let nBlocks := (w + blk - 1) / blk
    for blkIdx in [:nBlocks] do
      let off := blkIdx * blk
      let len := min blk (w - off)
      let mut ps := Array.emptyWithCapacity len
      let mut gs := Array.emptyWithCapacity len
      for j in [:len] do
        let xi := xs.getD (off + j) w0
        let yi := ys.getD (off + j) w0
        ps := ps.push (wXor xi yi)
        gs := gs.push (wAnd xi yi)
      let mut cs := Array.emptyWithCapacity (len + 1)
      cs := cs.push c
      for j in [:len] do
        let mut term := c
        for k in [:j + 1] do
          term := wAnd (ps.getD (j - k) w0) term
        let mut curG := gs.getD j w0
        for m in [:j] do
          let mut acc := gs.getD m w0
          for k in [m + 1 : j + 1] do
            acc := wAnd (ps.getD k w0) acc
          curG := wOr curG acc
        cs := cs.push (wOr curG term)
      for j in [:len] do
        out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
      c := cs.getD len w0
    return joinBits w out

/-- Real BitVec benchmark case derived from `bv_decide_qbe` (`UnitTest`, `AcMulTest`,
`AdderCircuits`). -/
private structure BvBenchCase where
  name : String
  bits : Nat
  expectUnsat : Bool
  expr : BVLogicalExpr

private def bvNotEq {w : Nat} (lhs rhs : BVExpr w) : BVLogicalExpr :=
  .not (.literal (@BVPred.bin w lhs .eq rhs))

private def bvSub {w : Nat} (a b : BVExpr w) : BVExpr w :=
  .bin a .add (.bin (.un .not b) .add (.const (BitVec.ofNat w 1)))

/-- 9 REAL UNSAT multi-gate/multi-clause BitVec circuits + 2 REAL SAT counterexamples. -/
private def realBvBenchCases : List BvBenchCase :=
  let x16 : BVExpr 16 := .var 0
  let y16 : BVExpr 16 := .var 1
  let z16 : BVExpr 16 := .var 2
  let x8 : BVExpr 8 := .var 0
  let y8 : BVExpr 8 := .var 1
  let x6 : BVExpr 6 := .var 0
  let y6 : BVExpr 6 := .var 1
  let z6 : BVExpr 6 := .var 2
  let x4 : BVExpr 4 := .var 0
  let y4 : BVExpr 4 := .var 1
  [ { name := "unit_a1_xor_and_or_16"
    , bits := 16, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin (.bin x16 .and y16) .or (.bin x16 .and (.un .not y16))) .xor z16)
        (.bin x16 .xor z16) }
  , { name := "unit_a2_add_xor_carry_8"
    , bits := 8, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin x8 .xor y8) .add (.shiftLeft (.bin x8 .and y8) (.const 1#8)))
        (.bin x8 .add y8) }
  , { name := "unit_a3_or_sub_and_8"
    , bits := 8, expectUnsat := true
    , expr := bvNotEq
        (bvSub (.bin x8 .or y8) (.bin x8 .and y8))
        (.bin x8 .xor y8) }
  , { name := "bv_add_comm_8"
    , bits := 8, expectUnsat := true
    , expr := bvNotEq (.bin x8 .add y8) (.bin y8 .add x8) }
  , { name := "bv_add_assoc_6"
    , bits := 6, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin x6 .add y6) .add z6)
        (.bin x6 .add (.bin y6 .add z6)) }
  , { name := "bv_mul_comm_4"
    , bits := 4, expectUnsat := true
    , expr := bvNotEq (.bin x4 .mul y4) (.bin y4 .mul x4) }
  , { name := "adder_rca_eq_add_8"
    , bits := 8, expectUnsat := true
    , expr := bvNotEq (bvRcaAdd x8 y8) (.bin x8 .add y8) }
  , { name := "adder_cla_eq_rca_4"
    , bits := 4, expectUnsat := true
    , expr := bvNotEq (bvClaAdd x4 y4 4) (bvRcaAdd x4 y4) }
  , { name := "unit_d6_lt_xor_4"
    , bits := 4, expectUnsat := true
    , expr :=
        let h0 := BVLogicalExpr.literal (@BVPred.bin 4 x4 .ult (.const 2#4))
        let h1 := BVLogicalExpr.literal (@BVPred.bin 4 y4 .ult (.const 2#4))
        let hne := BVLogicalExpr.not (.literal (@BVPred.bin 4 x4 .eq y4))
        let goal := bvNotEq (.bin x4 .xor y4) (.const 1#4)
        .gate .and (.gate .and h0 h1) (.gate .and hne goal) }
  , { name := "sat_rca_bug_8"
    , bits := 8, expectUnsat := false
    , expr := bvNotEq (bvRcaAddBug x8 y8 3) (.bin x8 .add y8) }
  , { name := "sat_add_neq_xor_8"
    , bits := 8, expectUnsat := false
    , expr := bvNotEq (.bin x8 .add y8) (.bin x8 .xor y8) }
  ]

/-! ## 2. Reusable `Lean.Environment → LKSF ByteArray` Exporter & Compatibility Profiler -/

open Lean

private def pushU8 (bs : ByteArray) (v : Nat) : ByteArray :=
  bs.push (UInt8.ofNat (v % 256))

private def pushU32LE (bs : ByteArray) (v : Nat) : ByteArray :=
  let bs := bs.push (UInt8.ofNat (v % 256))
  let bs := bs.push (UInt8.ofNat ((v / 256) % 256))
  let bs := bs.push (UInt8.ofNat ((v / 65536) % 256))
  bs.push (UInt8.ofNat ((v / 16777216) % 256))

private def pushU64LE (bs : ByteArray) (v : Nat) : ByteArray :=
  let lo := v % (2 ^ 32)
  let hi := (v / (2 ^ 32)) % (2 ^ 32)
  pushU32LE (pushU32LE bs lo) hi

private def pushStrBytes (bs : ByteArray) (s : String) : ByteArray :=
  let utf := s.toUTF8
  (pushU32LE bs utf.size) ++ utf

private def pushIdxList (bs : ByteArray) (idxs : List Nat) : ByteArray :=
  idxs.foldl pushU32LE (pushU32LE bs idxs.length)

private partial def natToLimbs64 (n : Nat) : List Nat :=
  if n == 0 then []
  else go n []
where
  go (k : Nat) (acc : List Nat) : List Nat :=
    if k == 0 then acc.reverse
    else
      let lo := k % (2 ^ 64)
      let hi := k / (2 ^ 64)
      if hi == 0 then (lo :: acc).reverse
      else go hi (lo :: acc)

private def nameDepth : Name → Nat
  | .anonymous => 0
  | .str p _ => 1 + nameDepth p
  | .num p _ => 1 + nameDepth p

private def isStd3Axiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def isAttestObsAxiom (n : Name) : Bool :=
  let s := n.toString
  hasSubstr s "_native_obs" || hasSubstr s "_interp_obs" || hasSubstr s "LeanQbeAttest"

/-- Structural key for exact hash-consing of `LKSF` expressions (preserving binder names/info). -/
private inductive EncExprKey where
  | bvar (bv : Nat)
  | sort (li : Nat)
  | const (ni : Nat) (lvs : List Nat)
  | app (fi ai : Nat)
  | lam (ni ti bi binfo : Nat)
  | forallE (ni ti bi binfo : Nat)
  | letE (ni ti vi bdi nd : Nat)
  | nat64 (v : Nat)
  | natBig (v : Nat)
  | strLit (s : String)
  | proj (ni fidx si : Nat)
  | mdata (ei : Nat)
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
  maxLimbs : Nat := 0
  maxStrLen : Nat := 0
  maxListLen : Nat := 0

private abbrev LksfEncM := StateT LksfEncSt (Except String)

private partial def internName (n : Name) : LksfEncM Nat := do
  if let some idx := (← get).nameMap[n]? then
    return idx
  let bytes ← match n with
    | .anonymous => pure (pushU8 ByteArray.empty 0)
    | .str pre s =>
      let pi ← internName pre
      let slen := s.toUTF8.size
      modify fun st => { st with maxStrLen := max st.maxStrLen slen }
      pure (pushStrBytes (pushU32LE (pushU8 ByteArray.empty 1) pi) s)
    | .num pre k =>
      let pi ← internName pre
      pure (pushU64LE (pushU32LE (pushU8 ByteArray.empty 2) pi) k)
  let st ← get
  let idx := st.names.size
  set { st with names := st.names.push bytes, nameMap := st.nameMap.insert n idx }
  return idx

private partial def internLevel (lv : Level) : LksfEncM Nat := do
  if let some idx := (← get).levelMap[lv]? then
    return idx
  let bytes ← match lv with
    | .zero => pure (pushU8 ByteArray.empty 0)
    | .succ u =>
      let ui ← internLevel u
      pure (pushU32LE (pushU8 ByteArray.empty 1) ui)
    | .max u v =>
      let ui ← internLevel u
      let vi ← internLevel v
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 2) ui) vi)
    | .imax u v =>
      let ui ← internLevel u
      let vi ← internLevel v
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 3) ui) vi)
    | .param nm =>
      let ni ← internName nm
      pure (pushU32LE (pushU8 ByteArray.empty 4) ni)
    | .mvar _ => throw s!"LKSF encoder encountered Level.mvar: {lv}"
  let st ← get
  let idx := st.levels.size
  set { st with levels := st.levels.push bytes, levelMap := st.levelMap.insert lv idx }
  return idx

private def encodeBinderInfo : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

private def internExprKey (key : EncExprKey) (bytes : ByteArray) : LksfEncM Nat := do
  let st ← get
  if let some idx := st.exprKeyMap[key]? then
    return idx
  let idx := st.exprs.size
  set { st with exprs := st.exprs.push bytes, exprKeyMap := st.exprKeyMap.insert key idx }
  return idx

private partial def internExpr (stripMData : Bool) (e : Expr) : LksfEncM Nat := do
  let se : ExprStructEq := ⟨e⟩
  if let some idx := (← get).exprMemo[se]? then
    return idx
  let idx ← match e with
    | .bvar bv =>
      internExprKey (.bvar bv) (pushU64LE (pushU8 ByteArray.empty 0) bv)
    | .sort lv =>
      let li ← internLevel lv
      internExprKey (.sort li) (pushU32LE (pushU8 ByteArray.empty 3) li)
    | .const nm lvs =>
      let ni ← internName nm
      let lis ← lvs.mapM internLevel
      modify fun st => { st with maxListLen := max st.maxListLen lis.length }
      internExprKey (.const ni lis) (pushIdxList (pushU32LE (pushU8 ByteArray.empty 4) ni) lis)
    | .app f a =>
      let fi ← internExpr stripMData f
      let ai ← internExpr stripMData a
      internExprKey (.app fi ai) (pushU32LE (pushU32LE (pushU8 ByteArray.empty 5) fi) ai)
    | .lam nm ty bd bi =>
      let ni ← internName nm
      let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd
      let biN := encodeBinderInfo bi
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 6) ni) ti) bdi) biN
      internExprKey (.lam ni ti bdi biN) bs
    | .forallE nm ty bd bi =>
      let ni ← internName nm
      let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd
      let biN := encodeBinderInfo bi
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 7) ni) ti) bdi) biN
      internExprKey (.forallE ni ti bdi biN) bs
    | .letE nm ty val bd nd =>
      let ni ← internName nm
      let ti ← internExpr stripMData ty
      let vi ← internExpr stripMData val
      let bdi ← internExpr stripMData bd
      let ndN := if nd then 1 else 0
      let bs := pushU8
        (pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 8) ni) ti) vi) bdi) ndN
      internExprKey (.letE ni ti vi bdi ndN) bs
    | .lit (.natVal v) =>
      if v < 2 ^ 64 then
        internExprKey (.nat64 v) (pushU64LE (pushU8 ByteArray.empty 9) v)
      else
        let limbs := natToLimbs64 v
        modify fun st => { st with maxLimbs := max st.maxLimbs limbs.length }
        let bs := limbs.foldl pushU64LE (pushU32LE (pushU8 ByteArray.empty 12) limbs.length)
        internExprKey (.natBig v) bs
    | .lit (.strVal s) =>
      modify fun st => { st with maxStrLen := max st.maxStrLen s.toUTF8.size }
      internExprKey (.strLit s) (pushStrBytes (pushU8 ByteArray.empty 10) s)
    | .proj nm fidx s =>
      let ni ← internName nm
      let si ← internExpr stripMData s
      let bs := pushU32LE (pushU64LE (pushU32LE (pushU8 ByteArray.empty 11) ni) fidx) si
      internExprKey (.proj ni fidx si) bs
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

/-- Atomic topological declaration unit emitted to an `LKSF` stream. -/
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
  | .axU nm _ _ _ => nm
  | .defnU v => v.name
  | .thmU v => v.name
  | .opaqueU v => v.name
  | .quotU => `Quot
  | .mutualDefU vs => (vs.head?.map (·.name)).getD `mutual
  | .inductU _ _ _ ts => (ts.head?.map (·.1.name)).getD `induct

private def DeclUnit.kindTag : DeclUnit → String
  | .axU _ _ _ _ => "ax"
  | .defnU v =>
    match v.safety with
    | .safe => "defn"
    | .partial => "partial_defn"
    | .unsafe => "unsafe_defn"
  | .thmU _ => "thm"
  | .opaqueU _ => "opaque"
  | .quotU => "quot"
  | .mutualDefU _ => "mutual_defn"
  | .inductU _ _ iu ts =>
    if iu then "unsafe_induct" else if ts.length > 1 then "mutual_induct" else "induct"

/-- Memoized O(DAG) collector of all constant/implicit dependencies of an `Expr`. -/
private partial def collectExprDeps (e : Expr) (seen : Std.HashSet Expr)
    (deps : Array Name) : Std.HashSet Expr × Array Name :=
  if seen.contains e then (seen, deps)
  else
    let seen := seen.insert e
    match e with
    | .const nm _ => (seen, deps.push nm)
    | .app f a =>
      let (seen, deps) := collectExprDeps f seen deps
      collectExprDeps a seen deps
    | .lam _ ty bd _ | .forallE _ ty bd _ =>
      let (seen, deps) := collectExprDeps ty seen deps
      collectExprDeps bd seen deps
    | .letE _ ty val bd _ =>
      let (seen, deps) := collectExprDeps ty seen deps
      let (seen, deps) := collectExprDeps val seen deps
      collectExprDeps bd seen deps
    | .proj sNm _ inner =>
      collectExprDeps inner seen (deps.push sNm)
    | .mdata _ inner =>
      collectExprDeps inner seen deps
    | .lit (.natVal _) => (seen, deps.push ``Nat)
    | .lit (.strVal _) => (seen, deps.push ``String)
    | _ => (seen, deps)

private def collectExprsDeps (es : List Expr) : Array Name :=
  let (_, raw) := es.foldl (fun (acc : Std.HashSet Expr × Array Name) e =>
    collectExprDeps e acc.1 acc.2) ({}, #[])
  let (_, uniq) := raw.foldl (fun (acc : Std.HashSet Name × Array Name) n =>
    if acc.1.contains n then acc else (acc.1.insert n, acc.2.push n)) ({}, #[])
  uniq

/-- Resolve any `Name` (`ctor`, `rec`, `quot`, `induct`, `mutual`) to its canonical unit key. -/
private partial def canonicalUnitKey (env : Environment) (nm : Name) :
    Except String (Name × DeclUnit) := do
  let some ci := env.find? nm | throw s!"Missing constant in Environment: {nm}"
  match ci with
  | .defnInfo v =>
    if v.all.length > 1 then
      let rep := v.all.head!
      let vs ← v.all.mapM fun n => do
        match env.find? n with
        | some (.defnInfo dv) => pure dv
        | _ => throw s!"Mutual def member missing: {n}"
      return (rep, .mutualDefU vs)
    else
      return (v.name, .defnU v)
  | .thmInfo v => return (v.name, .thmU v)
  | .opaqueInfo v => return (v.name, .opaqueU v)
  | .quotInfo _ => return (`Quot, .quotU)
  | .ctorInfo cv => canonicalUnitKey env cv.induct
  | .recInfo rv =>
    let some rep := rv.all.head? | throw s!"Recursor has empty all: {nm}"
    canonicalUnitKey env rep
  | .inductInfo iv =>
    let rep := iv.all.headD iv.name
    let ts ← iv.all.mapM fun indNm => do
      let some (.inductInfo iv') := env.find? indNm
        | throw s!"Mutual induct member missing: {indNm}"
      let ctors ← iv'.ctors.mapM fun cNm => do
        let some (.ctorInfo cv) := env.find? cNm
          | throw s!"Ctor missing for {indNm}: {cNm}"
        pure cv
      pure (iv', ctors)
    return (rep, .inductU iv.levelParams iv.numParams iv.isUnsafe ts)
  | other =>
    return (other.name, .axU other.name other.levelParams other.type other.isUnsafe)

private def unitDeps (u : DeclUnit) : Array Name :=
  match u with
  | .axU _ _ ty _ => collectExprsDeps [ty]
  | .defnU v => collectExprsDeps [v.type, v.value]
  | .thmU v => collectExprsDeps [v.type, v.value]
  | .opaqueU v => collectExprsDeps [v.type, v.value]
  | .quotU => #[``Eq]
  | .mutualDefU vs =>
    let selfSet : Std.HashSet Name := vs.foldl (fun s v => s.insert v.name) {}
    let es := vs.foldl (fun acc v => v.type :: v.value :: acc) []
    (collectExprsDeps es).filter fun n => !selfSet.contains n
  | .inductU _ _ _ ts =>
    let selfSet : Std.HashSet Name := ts.foldl (fun s (iv, cs) =>
      let s := s.insert iv.name
      cs.foldl (fun s c => s.insert c.name) s) {}
    let es := ts.foldl (fun acc (iv, cs) =>
      let acc := iv.type :: acc
      cs.foldl (fun acc c => c.type :: acc) acc) []
    (collectExprsDeps es).filter fun n => !selfSet.contains n

private structure ClosureCache where
  units : Std.HashMap Name DeclUnit := {}
  deps : Std.HashMap Name (Array Name) := {}

private structure ClosureSt where
  color : Std.HashMap Name UInt8 := {} -- 1 = visiting, 2 = done
  order : Array DeclUnit := #[]
  cache : ClosureCache := {}

private partial def walkClosure (env : Environment) (nm : Name) :
    StateT ClosureSt (Except String) Unit := do
  let (key, unit) ← liftM (canonicalUnitKey env nm)
  let c := (← get).color[key]?.getD 0
  if c != 0 then return ()
  modify fun st => { st with color := st.color.insert key 1 }
  let deps ←
    if let some ds := (← get).cache.deps[key]? then
      pure ds
    else
      let ds := unitDeps unit
      modify fun st => { st with cache := { st.cache with deps := st.cache.deps.insert key ds } }
      pure ds
  for dep in deps do
    walkClosure env dep
  modify fun st =>
    { st with color := st.color.insert key 2, order := st.order.push unit }

private def collectClosureCached (env : Environment) (targets : List Name)
    (cache : ClosureCache := {}) : Except String (Array DeclUnit × ClosureCache) := do
  let (_, st) ← (targets.forM (walkClosure env)).run { cache := cache }
  return (st.order, st.cache)

private def collectClosure (env : Environment) (targets : List Name) :
    Except String (Array DeclUnit) := do
  let (ord, _) ← collectClosureCached env targets {}
  return ord

private def encodeCVal (name : Name) (lparams : List Name) (type : Expr)
    (stripMData : Bool) : LksfEncM ByteArray := do
  let ni ← internName name
  let lpis ← lparams.mapM internName
  modify fun st => { st with maxListLen := max st.maxListLen lpis.length }
  let ti ← internExpr stripMData type
  return pushU32LE (pushIdxList (pushU32LE ByteArray.empty ni) lpis) ti

private def encodeHints : ReducibilityHints → Nat × Nat
  | .opaque => (0, 0)
  | .abbrev => (1, 0)
  | .regular h => (2, h.toNat)

private def encodeSafety : DefinitionSafety → Nat
  | .unsafe => 0
  | .safe => 1
  | .partial => 2

private def encodeDeclUnit (stripMData : Bool) (u : DeclUnit) : LksfEncM ByteArray := do
  match u with
  | .axU nm lps ty iu =>
    let cv ← encodeCVal nm lps ty stripMData
    return pushU8 ((pushU8 ByteArray.empty 0) ++ cv) (if iu then 1 else 0)
  | .defnU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    let (hk, hh) := encodeHints v.hints
    let saf := encodeSafety v.safety
    let bs := pushU32LE ((pushU8 ByteArray.empty 1) ++ cv) vi
    return pushU8 (pushU32LE (pushU8 bs hk) hh) saf
  | .thmU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    return pushU32LE ((pushU8 ByteArray.empty 2) ++ cv) vi
  | .opaqueU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    return pushU8 (pushU32LE ((pushU8 ByteArray.empty 3) ++ cv) vi) (if v.isUnsafe then 1 else 0)
  | .quotU =>
    return pushU8 ByteArray.empty 4
  | .mutualDefU vs =>
    let mut bs := pushU32LE (pushU8 ByteArray.empty 5) vs.length
    for v in vs do
      let cv ← encodeCVal v.name v.levelParams v.type stripMData
      let vi ← internExpr stripMData v.value
      let (hk, hh) := encodeHints v.hints
      let saf := encodeSafety v.safety
      bs := pushU8 (pushU32LE (pushU8 (pushU32LE (bs ++ cv) vi) hk) hh) saf
    return bs
  | .inductU lparams numParams isUnsafe ts =>
    let lpis ← lparams.mapM internName
    modify fun st => { st with maxListLen := max st.maxListLen lpis.length }
    let mut bs := pushU32LE
      (pushU8 (pushU64LE (pushIdxList (pushU8 ByteArray.empty 6) lpis) numParams)
        (if isUnsafe then 1 else 0))
      ts.length
    for (iv, cs) in ts do
      let ni ← internName iv.name
      let ti ← internExpr stripMData iv.type
      bs := pushU32LE (pushU32LE (pushU32LE bs ni) ti) cs.length
      for c in cs do
        let cni ← internName c.name
        let cti ← internExpr stripMData c.type
        bs := pushU32LE (pushU32LE bs cni) cti
    return bs

private def encodeUnitsToLksf (units : Array DeclUnit) (stripMData : Bool := true) :
    Except String (ByteArray × LksfEncSt) := do
  let (declBytes, st) ← (units.mapM (encodeDeclUnit stripMData)).run {}
  let mut out := ByteArray.empty
  out := pushU32LE out 0x46534B4C -- "LKSF" LE
  out := pushU32LE out st.names.size
  out := pushU32LE out st.levels.size
  out := pushU32LE out st.exprs.size
  out := pushU32LE out declBytes.size
  for nb in st.names do out := out ++ nb
  for lb in st.levels do out := out ++ lb
  for eb in st.exprs do out := out ++ eb
  for db in declBytes do out := out ++ db
  return (out, st)

/-- Per-unit cached expression statistics (shared across Suite C targets for 10x+ speedup). -/
private structure UnitExprStats where
  maxDepth : Nat := 0
  maxNameDepth : Nat := 0
  mdataCount : Nat := 0
  projCount : Nat := 0
  largeRecCount : Nat := 0

private partial def analyzeExprDag (env : Environment) (e : Expr)
    (memo : Std.HashMap Expr (Nat × Nat))
    (mdataCnt projCnt largeRecCnt : Nat) :
    (Nat × Nat) × Std.HashMap Expr (Nat × Nat) × Nat × Nat × Nat :=
  match e with
  | .mdata _ inner =>
    let ((di, ni), memo, mc, pc, rc) :=
      analyzeExprDag env inner memo mdataCnt projCnt largeRecCnt
    ((di, ni), memo, mc + 1, pc, rc)
  | _ =>
    if let some res := memo[e]? then
      (res, memo, mdataCnt, projCnt, largeRecCnt)
    else
      let (res, memo, mdataCnt, projCnt, largeRecCnt) :=
        match e with
        | .bvar _ | .lit _ => ((0, 0), memo, mdataCnt, projCnt, largeRecCnt)
        | .fvar _ | .mvar _ | .sort _ => ((0, 0), memo, mdataCnt, projCnt, largeRecCnt)
        | .const nm lvs =>
          let nd := nameDepth nm
          let isLargeRec :=
            match env.find? nm with
            | some (.recInfo rv) =>
              match rv.all.head?.bind env.find? with
              | some (.inductInfo iv) =>
                if rv.levelParams.length > iv.levelParams.length &&
                    lvs.length == rv.levelParams.length then 1 else 0
              | _ => 0
            | _ => 0
          ((0, nd), memo, mdataCnt, projCnt, largeRecCnt + isLargeRec)
        | .app f a =>
          let ((df, nf), memo, mc, pc, rc) :=
            analyzeExprDag env f memo mdataCnt projCnt largeRecCnt
          let ((da, na), memo, mc, pc, rc) :=
            analyzeExprDag env a memo mc pc rc
          ((1 + max df da, max nf na), memo, mc, pc, rc)
        | .lam nm ty bd _ | .forallE nm ty bd _ =>
          let ((dt, nt), memo, mc, pc, rc) :=
            analyzeExprDag env ty memo mdataCnt projCnt largeRecCnt
          let ((db, nb), memo, mc, pc, rc) :=
            analyzeExprDag env bd memo mc pc rc
          ((1 + max dt db, max (nameDepth nm) (max nt nb)), memo, mc, pc, rc)
        | .letE nm ty val bd _ =>
          let ((dt, nt), memo, mc, pc, rc) :=
            analyzeExprDag env ty memo mdataCnt projCnt largeRecCnt
          let ((dv, nv), memo, mc, pc, rc) :=
            analyzeExprDag env val memo mc pc rc
          let ((db, nb), memo, mc, pc, rc) :=
            analyzeExprDag env bd memo mc pc rc
          let d := 1 + max dt (max dv db)
          let nd := max (nameDepth nm) (max nt (max nv nb))
          ((d, nd), memo, mc, pc, rc)
        | .proj nm _ s =>
          let ((ds, ns), memo, mc, pc, rc) :=
            analyzeExprDag env s memo mdataCnt projCnt largeRecCnt
          ((1 + ds, max (nameDepth nm) ns), memo, mc, pc + 1, rc)
        | .mdata _ _ => ((0, 0), memo, mdataCnt, projCnt, largeRecCnt)
      (res, memo.insert e res, mdataCnt, projCnt, largeRecCnt)

/-- Complete Phase-1 `KernelV2` compatibility profile for a transitive closure. -/
private structure V2CompatProfile where
  label : String
  totalDecls : Nat := 0
  axioms : Nat := 0
  defns : Nat := 0
  thms : Nat := 0
  inducts : Nat := 0
  quots : Nat := 0
  opaques : Nat := 0
  mutualDefs : Nat := 0
  unsafeDecls : Nat := 0
  partialDecls : Nat := 0
  mdataCount : Nat := 0
  projCount : Nat := 0
  largeRecCount : Nat := 0
  maxExprDepth : Nat := 0
  worstExprDecl : Name := .anonymous
  exprDepthOver64 : Nat := 0
  maxNameDepth : Nat := 0
  mutualInducts : Array Name := #[]
  nestedInducts : Array Name := #[]
  unsafeInducts : Array Name := #[]
  oversizedInducts : Array Name := #[]
  flagInductsLargeElim : Nat := 0
  flagInductsProj : Nat := 0
  flagInductsK : Nat := 0
  std3Axioms : Array Name := #[]
  attestObsAxioms : Array Name := #[]
  otherNonStd3Axioms : Array Name := #[]
  strippedPubStubs : Nat := 0
  opaqueNames : Array Name := #[]
  wireNames : Nat := 0
  wireLevels : Nat := 0
  wireExprs : Nat := 0
  wireBytes : Nat := 0
  wireOverCap : Bool := false

private def unitExprs (u : DeclUnit) : List Expr :=
  match u with
  | .axU _ _ ty _ => [ty]
  | .defnU v => [v.type, v.value]
  | .thmU v => [v.type, v.value]
  | .opaqueU v => [v.type, v.value]
  | .quotU => []
  | .mutualDefU vs => vs.foldl (fun acc v => v.type :: v.value :: acc) []
  | .inductU _ _ _ ts =>
    ts.foldl (fun acc (iv, cs) =>
      cs.foldl (fun acc c => c.type :: acc) (iv.type :: acc)) []

private def unitNames (u : DeclUnit) : List Name :=
  match u with
  | .axU nm lps _ _ => nm :: lps
  | .defnU v => v.name :: v.levelParams
  | .thmU v => v.name :: v.levelParams
  | .opaqueU v => v.name :: v.levelParams
  | .quotU => [`Quot]
  | .mutualDefU vs => vs.foldl (fun acc v => v.name :: v.levelParams ++ acc) []
  | .inductU lps _ _ ts =>
    lps ++ ts.foldl (fun acc (iv, cs) =>
      iv.name :: cs.map (·.name) ++ acc) []

private def computeUnitStats (env : Environment) (u : DeclUnit) : UnitExprStats := Id.run do
  let mut maxD := 0
  let mut maxND := 0
  let mut mc := 0
  let mut pc := 0
  let mut rc := 0
  let mut memo : Std.HashMap Expr (Nat × Nat) := {}
  for nm in unitNames u do
    maxND := max maxND (nameDepth nm)
  for e in unitExprs u do
    let ((d, nd), memo', mc', pc', rc') := analyzeExprDag env e memo mc pc rc
    memo := memo'
    maxD := max maxD d
    maxND := max maxND nd
    mc := mc'
    pc := pc'
    rc := rc'
  return { maxDepth := maxD, maxNameDepth := maxND, mdataCount := mc
         , projCount := pc, largeRecCount := rc }

private def profileUnitsCached (env : Environment) (label : String) (units : Array DeclUnit)
    (statsCache : Std.HashMap Name UnitExprStats := {})
    (wireBytes : Nat := 0) (encSt? : Option LksfEncSt := none) :
    V2CompatProfile × Std.HashMap Name UnitExprStats := Id.run do
  let mut p : V2CompatProfile := { label := label, totalDecls := units.size }
  let mut cache := statsCache
  for u in units do
    match u with
    | .axU nm _ _ iu =>
      let isStub := match env.find? nm, getOriginalConstKind? env nm with
        | some ci, some k => k != ConstantKind.ofConstantInfo ci
        | _, _ => false
      if isStub then
        p := { p with strippedPubStubs := p.strippedPubStubs + 1 }
      else
        p := { p with axioms := p.axioms + 1 }
        if iu then p := { p with unsafeDecls := p.unsafeDecls + 1 }
        if isStd3Axiom nm then
          p := { p with std3Axioms := p.std3Axioms.push nm }
        else if isAttestObsAxiom nm then
          p := { p with attestObsAxioms := p.attestObsAxioms.push nm }
        else
          p := { p with otherNonStd3Axioms := p.otherNonStd3Axioms.push nm }
    | .defnU v =>
      p := { p with defns := p.defns + 1 }
      match v.safety with
      | .unsafe => p := { p with unsafeDecls := p.unsafeDecls + 1 }
      | .partial => p := { p with partialDecls := p.partialDecls + 1 }
      | .safe => ()
    | .thmU _ =>
      p := { p with thms := p.thms + 1 }
    | .opaqueU v =>
      p := { p with opaques := p.opaques + 1, opaqueNames := p.opaqueNames.push v.name }
      if v.isUnsafe then p := { p with unsafeDecls := p.unsafeDecls + 1 }
    | .quotU =>
      p := { p with quots := p.quots + 1 }
    | .mutualDefU vs =>
      p := { p with mutualDefs := p.mutualDefs + 1 }
      if vs.any (·.safety == .unsafe) then p := { p with unsafeDecls := p.unsafeDecls + 1 }
      if vs.any (·.safety == .partial) then p := { p with partialDecls := p.partialDecls + 1 }
    | .inductU _ numParams isUnsafe ts =>
      p := { p with inducts := p.inducts + 1 }
      if isUnsafe then
        p := { p with
          unsafeDecls := p.unsafeDecls + 1
          unsafeInducts := p.unsafeInducts.push u.repName }
      if ts.length > 1 then
        p := { p with mutualInducts := p.mutualInducts.push u.repName }
      for (iv, cs) in ts do
        if iv.isNested then
          p := { p with nestedInducts := p.nestedInducts.push iv.name }
        let maxF := cs.foldl (fun acc c => max acc c.numFields) 0
        if numParams > 16 || iv.numIndices > 16 || cs.length > 64 || maxF > 64 then
          p := { p with oversizedInducts := p.oversizedInducts.push iv.name }
        let recNm := mkRecName iv.name
        if let some (.recInfo rv) := env.find? recNm then
          if rv.levelParams.length > iv.levelParams.length then
            p := { p with flagInductsLargeElim := p.flagInductsLargeElim + 1 }
          if rv.k then
            p := { p with flagInductsK := p.flagInductsK + 1 }
        if cs.length == 1 && iv.numIndices == 0 && !iv.isRec then
          p := { p with flagInductsProj := p.flagInductsProj + 1 }
    let rep := u.repName
    let us ← match cache[rep]? with
      | some s => pure s
      | none =>
        let s := computeUnitStats env u
        cache := cache.insert rep s
        pure s
    p := { p with
      maxNameDepth := max p.maxNameDepth us.maxNameDepth
      mdataCount := p.mdataCount + us.mdataCount
      projCount := p.projCount + us.projCount
      largeRecCount := p.largeRecCount + us.largeRecCount }
    if us.maxDepth > p.maxExprDepth then
      p := { p with maxExprDepth := us.maxDepth, worstExprDecl := rep }
    if us.maxDepth > 64 then
      p := { p with exprDepthOver64 := p.exprDepthOver64 + 1 }
  if let some st := encSt? then
    let overCap :=
      st.names.size > 65536 || st.levels.size > 65536 ||
      st.exprs.size > 65536 || units.size > 65536 ||
      st.maxLimbs > 4096 || st.maxStrLen > 65536 || st.maxListLen > 256
    p := { p with
      wireNames := st.names.size
      wireLevels := st.levels.size
      wireExprs := st.exprs.size
      wireBytes := wireBytes
      wireOverCap := overCap }
  return (p, cache)

private def profileUnits (env : Environment) (label : String) (units : Array DeclUnit)
    (wireBytes : Nat := 0) (encSt? : Option LksfEncSt := none) : V2CompatProfile :=
  (profileUnitsCached env label units {} wireBytes encSt?).1

private def exportClosureToLksf (env : Environment) (label : String) (targets : List Name)
    (stripMData : Bool := true) :
    Except String (ByteArray × V2CompatProfile × Array DeclUnit) := do
  let units ← collectClosure env targets
  let (bytes, encSt) ← encodeUnitsToLksf units stripMData
  let prof := profileUnits env label units bytes.size (some encSt)
  return (bytes, prof, units)

private def formatProfileRow (p : V2CompatProfile) : String :=
  let blockers :=
    (if p.maxExprDepth > 64 then [s!"depth={p.maxExprDepth}>64({p.exprDepthOver64})"] else []) ++
    (if p.mdataCount > 0 then [s!"mdata={p.mdataCount}"] else []) ++
    (if !p.mutualInducts.isEmpty then [s!"mutInd={p.mutualInducts.size}"] else []) ++
    (if !p.nestedInducts.isEmpty then [s!"nestInd={p.nestedInducts.size}"] else []) ++
    (if !p.oversizedInducts.isEmpty then [s!"bigInd={p.oversizedInducts.size}"] else []) ++
    (if p.opaques > 0 then [s!"opaque={p.opaques}"] else []) ++
    (if p.mutualDefs > 0 then [s!"mutDef={p.mutualDefs}"] else []) ++
    (if p.partialDecls > 0 then [s!"partial={p.partialDecls}"] else []) ++
    (if p.unsafeDecls > 0 then [s!"unsafe={p.unsafeDecls}"] else []) ++
    (if p.largeRecCount > 0 || p.projCount > 0 then
      [s!"indFlags(largeRec={p.largeRecCount},proj={p.projCount})"] else []) ++
    (if !p.attestObsAxioms.isEmpty then [s!"attestObs={p.attestObsAxioms.size}"] else []) ++
    (if !p.otherNonStd3Axioms.isEmpty then [s!"badAx={p.otherNonStd3Axioms.size}"] else []) ++
    (if p.wireOverCap then [s!"wireCap(E={p.wireExprs})"] else [])
  let blkStr := if blockers.isEmpty then "PHASE1_CLEAN" else String.intercalate "," blockers
  s!"{p.label} | decls={p.totalDecls} (ax={p.axioms},def={p.defns},thm={p.thms},\
    ind={p.inducts},q={p.quots},op={p.opaques},mdef={p.mutualDefs}) | mdata={p.mdataCount} | \
    maxD={p.maxExprDepth} nameD={p.maxNameDepth} | bytes={p.wireBytes} | {blkStr}"

private def decodeKernelErr : Nat → String
  | 0 => "OK"
  | 1 => "UNKNOWN_CONSTANT"
  | 2 => "ALREADY_DECLARED"
  | 3 => "DECL_TYPE_MISMATCH"
  | 4 => "DECL_HAS_MVARS"
  | 5 => "DECL_HAS_FVARS"
  | 6 => "FUN_EXPECTED"
  | 7 => "TYPE_EXPECTED"
  | 8 => "LET_TYPE_MISMATCH"
  | 9 => "EXPR_TYPE_MISMATCH"
  | 10 => "APP_TYPE_MISMATCH"
  | 11 => "INVALID_PROJ"
  | 12 => "THM_TYPE_IS_NOT_PROP"
  | 13 => "OTHER/GUARD/LEAK/DECODE"
  | 14 => "DETERMINISTIC_TIMEOUT(FUEL)"
  | 15 => "OOM/EXCESSIVE_MEMORY"
  | 16 => "DEEP_RECURSION"
  | 17 => "INTERRUPTED"
  | k => s!"ERR_{k}"

/-- Load full `.olean.private` environment for target modules (0 `import all` syntax!). -/
private def loadPrivateEnv (mods : Array Name) : IO Environment := do
  let sp ← searchPathRef.get
  if sp.isEmpty then
    initSearchPath (← findSysroot)
  let imps : Array Import := mods.map fun m =>
    { module := m, importAll := true, isExported := true, isMeta := false }
  let env ← importModules imps {} (level := .private)
  return env.setExporting false

/-! ## 3. Universal `nb4`/`nb5` Kissat `LKSF` Builders & `FastInterp.RB64` Harness -/

/-- Universal 4-arg `.data.rel.ro` (`nb4`) `LKMV` pin blob where `Qbe3WpSing.mk_any` is
universally quantified over `(b0 b1 w : ByteArray)` so ONE baked-in `.rodata` blob handles ANY
`BVP1` circuit inside 1-input `lk_sf_v2_check_single_file_std3`! -/
private def nb4UnivNames (extraThms : List String) : List SfNameEnc :=
  [ .anon                       -- 0
  , .str 0 "False"              -- 1
  , .str 0 "Nat"                -- 2
  , .str 2 "zero"               -- 3
  , .str 2 "succ"               -- 4
  , .str 0 "ByteArray"          -- 5
  , .str 5 "mk"                 -- 6
  , .str 0 "UInt64"             -- 7
  , .str 7 "ofNat"              -- 8
  , .str 0 "sizedToBa"          -- 9
  , .str 0 "zeroBa"             -- 10
  , .str 0 "Eq"                 -- 11
  , .str 11 "refl"              -- 12
  , .str 0 "Qbe3WpSing"         -- 13
  , .str 13 "mk_any"            -- 14
  , .str 0 "LeanQbe"            -- 15
  , .str 15 "Native"            -- 16
  , .str 16 "evalNativeBinRc"   -- 17
  , .str 17 "bv_solve_bytes_buf" -- 18
  , .str 0 "a"                  -- 19
  , .str 0 "b"                  -- 20
  , .str 0 "b0"                 -- 21
  , .str 0 "b1"                 -- 22
  , .str 0 "w"                  -- 23
  , .str 0 "h"                  -- 24
  , .str 0 "u"                  -- 25
  , .str 0 "α"                  -- 26
  , .str 0 "n"                  -- 27
  ] ++ extraThms.map (.str 0)

private def nb4UnivLevels : List SfLevelEnc :=
  [.zero, .succ 0, .param 25]

/-- Base expression table (`0..57`) for universal `nb4` prelude (independent of any `BVProg`!). -/
private def nb4UnivPreludeExprs : List SfExprEnc :=
  [ .sort 0, .sort 1, .const 2 [], .forallE 19 2 2           -- 0..3: Prop, Type, Nat, Nat→Nat
  , .const 5 [], .forallE 27 2 4, .const 6 [], .const 7 []   -- 4..7: BA, Nat→BA, BA.mk, U64
  , .forallE 27 2 7, .const 8 [], .bvar 0, .bvar 1           -- 8..11: Nat→U64, U64.ofNat, #0, #1
  , .bvar 2, .bvar 3, .app 6 10, .lam 27 2 14                -- 12..15: #2, #3, BA.mk #0
  , .const 9 [], .const 10 [], .sort 2, .forallE 20 11 0     -- 16..19: sizedToBa, zeroBa, Sort u
  , .forallE 19 10 19, .forallE 26 18 20, .const 11 [2]      -- 20..22: Eq ty, Eq.{u}
  , .app 22 11, .app 23 10, .app 24 10, .forallE 19 10 25    -- 23..26
  , .forallE 26 18 26, .forallE 23 4 0, .forallE 22 4 28     -- 27..29: Eq.refl ty, BA→BA→Prop
  , .forallE 21 4 29, .const 13 []                           -- 30..31: Qbe3WpSing ty, Qbe3WpSing
  , .app 31 12, .app 32 11, .app 33 10                       -- 32..34: Qbe3WpSing #2 #1 #0
  , .forallE 23 4 34, .forallE 22 4 35, .forallE 21 4 36     -- 35..37: ∀ b0 b1 w, Qbe3WpSing
  , .app 16 12, .app 16 11, .app 17 10                       -- 38..40: sizedToBa/zeroBa args
  , .app 31 38, .app 41 39, .app 42 40                       -- 41..43: Qbe3WpSing app
  , .forallE 24 43 7, .forallE 23 2 44, .forallE 22 2 45     -- 44..46
  , .forallE 21 2 46                                         -- 47: evalNativeBinRc ty
  , .litNat 0, .app 9 48, .lam 24 43 49, .lam 23 2 50        -- 48..51: stub ret 0
  , .lam 22 2 51, .lam 21 2 52                               -- 52..53: evalNativeBinRc body
  , .const 18 [], .const 14 [], .const 11 [1], .const 12 [1] -- 54..57: eval, mk_any, Eq, refl
  ]

private def nb4UnivPreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])]
  , .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])]
  , .inductDecl [] 0 0 [(7, 1, [(8, 8)])]
  , .defnDecl 9 [] 5 15 2 1 1
  , .defnDecl 10 [] 5 15 2 1 1
  , .inductDecl [25] 2 0 [(11, 21, [(12, 27)])]
  , .inductDecl [] 0 0 [(13, 30, [(14, 37)])]
  , .defnDecl 18 [] 47 53 2 2 1
  ]

/-- Baked-in universal `LKMV` pin blob for 4-arg `.data.rel.ro` `bv_solve_bytes_buf`. -/
private def mkNb4UnivPinsBlob : List UInt8 :=
  let pins : List SfPinEnc :=
    [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1
    , .ctor 3 [] 2 2 0 0 0 0
    , .ctor 4 [] 3 2 1 0 1 0
    , .induct 5 [] 1 0 0 [5] [6] 0 0
    , .ctor 6 [] 5 5 0 0 1 0
    , .induct 7 [] 1 0 0 [7] [8] 0 0
    , .ctor 8 [] 8 7 0 0 1 0
    , .defn 9 [] 5 15 2 1 1
    , .defn 10 [] 5 15 2 1 1
    , .induct 13 [] 30 0 3 [13] [14] 0 0
    , .defn 18 [] 47 53 2 2 1
    ]
  kwEncLkmvBlob (nb4UnivNames []) nb4UnivLevels
    (nb4UnivPreludeExprs.map KwExprEnc.base)
    { rslWpName := 18, evalWpName := 18
    , resOkHead := 16, prodMkHead := 17, csWithinHead := 9, csHead := 31
    , pins := pins }

/-- Full-width `KwExprEnc` encoder (no 64-limb cap in `sfNatLimbsAux`, matching `Decode.lean`'s
`LK_SF_MAX_LIMBS = 4096`). -/
private def kwEncExprFull : KwExprEnc → List UInt8
  | .base (.litNatBig n) =>
    let ls := natToLimbs64 n
    sfPu8 12 ++ sfPu32 ls.length ++ ls.flatMap sfPu64
  | other => kwEncExpr other

private def kwEncLksfStreamFull (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (decls : List SfDeclEnc) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
  sfPu32 exprs.length ++ sfPu32 decls.length ++
  names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++
  exprs.flatMap kwEncExprFull ++ decls.flatMap sfEncDecl

/-- Build a self-contained `LKSF` stream checking one OR MANY real `BVProg` Kissat claims via
`LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf progNat cfgNat workCap hwp = UInt64.ofNat rc`. -/
private def mkNb4UnivLksfStream (claims : List (String × List UInt8 × List UInt8 × Nat × Nat)) :
    List UInt8 := Id.run do
  let names := nb4UnivNames (claims.map (·.1))
  let mut exprs := nb4UnivPreludeExprs
  let mut decls := nb4UnivPreludeDecls
  let mut thmNameIdx := 28
  for (_, progBs, cfgBs, workCap, claimRet) in claims do
    let b0Nat := encodeBytes progBs
    let b1Nat := encodeBytes cfgBs
    let base := exprs.length
    let addEs : List SfExprEnc :=
      [ .litNatBig b0Nat, .litNatBig b1Nat, .litNat workCap
      , .app 16 (base + 0), .app 16 (base + 1), .app 17 (base + 2)
      , .app 55 (base + 3), .app (base + 6) (base + 4), .app (base + 7) (base + 5)
      , .app 54 (base + 0), .app (base + 9) (base + 1), .app (base + 10) (base + 2)
      , .app (base + 11) (base + 8)
      , .litNat claimRet, .app 9 (base + 13)
      , .app 56 7, .app (base + 15) (base + 12), .app (base + 16) (base + 14)
      , .app 57 7, .app (base + 18) (base + 14) ]
    exprs := exprs ++ addEs
    decls := decls ++ [.thmDecl thmNameIdx [] (base + 17) (base + 19)]
    thmNameIdx := thmNameIdx + 1
  return kwEncLksfStreamFull names nb4UnivLevels (exprs.map KwExprEnc.base) decls

/-- Universal 5-arg (`nb5`) `evalNativeBinRc "bv_solve_bytes_buf" (ByteArray.mk progNat) ...`
prelude & baked-in `LKMV` blob (`NativeBinWp.mk_any` universally quantified!). -/
private def nb5UnivNames (extraThms : List String) : List SfNameEnc :=
  [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ"
  , .str 0 "String", .str 5 "mk", .str 0 "UInt64", .str 0 "ByteArray", .str 8 "mk"
  , .str 0 "Eq", .str 10 "refl", .str 0 "NativeBinWp", .str 12 "mk_any"
  , .str 0 "evalNativeBinRc", .str 0 "a", .str 0 "b", .str 0 "sym"
  , .str 0 "b0", .str 0 "b1", .str 0 "w", .str 0 "h", .str 0 "u", .str 0 "α"
  ] ++ extraThms.map (.str 0)

private def nb5UnivLevels : List SfLevelEnc :=
  [.zero, .succ 0, .param 22]

private def nb5UnivPreludeExprs : List KwExprEnc :=
  [ .base (.sort 0), .base (.sort 1), .base (.const 2 []), .base (.forallE 15 2 2)
  , .base (.const 5 []), .base (.forallE 15 2 4), .base (.const 7 []), .base (.const 8 [])
  , .base (.forallE 15 2 7), .base (.const 9 []), .base (.bvar 0), .base (.bvar 1)
  , .base (.bvar 2), .base (.bvar 3), .base (.sort 2), .base (.forallE 16 11 0)
  , .base (.forallE 15 10 15), .base (.forallE 23 14 16), .base (.const 10 [2])
  , .base (.app 18 11), .base (.app 19 10), .base (.app 20 10), .base (.forallE 15 10 21)
  , .base (.forallE 23 14 22), .base (.forallE 20 6 0), .base (.forallE 19 7 24)
  , .base (.forallE 18 7 25), .base (.forallE 17 4 26), .base (.const 12 [])
  -- 29..36: ∀ sym b0 b1 w, NativeBinWp sym b0 b1 w
  , .base (.app 28 13), .base (.app 29 12), .base (.app 30 11), .base (.app 31 10)
  , .base (.forallE 20 6 32), .base (.forallE 19 7 33), .base (.forallE 18 7 34)
  , .base (.forallE 17 4 35)
  -- 37..41: evalNativeBinRc type
  , .base (.forallE 21 32 6), .base (.forallE 20 6 37), .base (.forallE 19 7 38)
  , .base (.forallE 18 7 39), .base (.forallE 17 4 40)
  -- 42..47: evalNativeBinRc body (stub 0)
  , .base (.litNat 0), .base (.lam 21 32 42), .base (.lam 20 6 43)
  , .base (.lam 19 7 44), .base (.lam 18 7 45), .base (.lam 17 4 46)
  -- 48..52: evalNativeBinRc, mk_any, "bv_solve_bytes_buf", Eq.{1}, Eq.refl.{1}
  , .base (.const 14 []), .base (.const 13 []), .litStr "bv_solve_bytes_buf"
  , .base (.const 10 [1]), .base (.const 11 [1]) ]

private def nb5UnivPreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])]
  , .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])]
  , .defnDecl 7 [] 1 2 2 1 1
  , .inductDecl [] 0 0 [(8, 1, [(9, 8)])]
  , .inductDecl [22] 2 0 [(10, 17, [(11, 23)])]
  , .inductDecl [] 0 0 [(12, 27, [(13, 36)])]
  , .defnDecl 14 [] 41 47 2 2 1 ]

private def mkNb5UnivPinsBlob : List UInt8 :=
  let pins : List SfPinEnc :=
    [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1
    , .ctor 3 [] 2 2 0 0 0 0
    , .ctor 4 [] 3 2 1 0 1 0
    , .induct 5 [] 1 0 0 [5] [6] 0 0
    , .ctor 6 [] 5 5 0 0 1 0
    , .defn 7 [] 1 2 2 1 1
    , .induct 8 [] 1 0 0 [8] [9] 0 0
    , .ctor 9 [] 8 8 0 0 1 0
    , .induct 12 [] 27 0 4 [12] [13] 0 0
    , .ctor 13 [] 36 12 0 0 4 0
    , .defn 14 [] 41 47 2 2 1 ]
  kwEncLkmvBlob (nb5UnivNames []) nb5UnivLevels nb5UnivPreludeExprs
    { evalWpName := 14, csHead := 28, pins := pins }

private def mkNb5UnivLksfStream (thmNm : String) (progBs cfgBs : List UInt8)
    (workCap claimRet : Nat) : List UInt8 :=
  let b0Nat := encodeBytes progBs
  let b1Nat := encodeBytes cfgBs
  let base := nb5UnivPreludeExprs.length -- 53
  let extra : List KwExprEnc :=
    [ .base (.litNatBig b0Nat), .base (.app 9 (base + 0))       -- +0, +1: BA.mk b0Nat
    , .base (.litNatBig b1Nat), .base (.app 9 (base + 2))       -- +2, +3: BA.mk b1Nat
    , .base (.litNat workCap)                                    -- +4: workCap
    , .base (.app 49 50), .base (.app (base + 5) (base + 1))    -- +5, +6
    , .base (.app (base + 6) (base + 3)), .base (.app (base + 7) (base + 4)) -- +7, +8: hwp
    , .base (.app 48 50), .base (.app (base + 9) (base + 1))    -- +9, +10
    , .base (.app (base + 10) (base + 3)), .base (.app (base + 11) (base + 4)) -- +11, +12
    , .base (.app (base + 12) (base + 8))                        -- +13: lhs
    , .base (.litNat claimRet)                                   -- +14: rhs
    , .base (.app 51 6), .base (.app (base + 15) (base + 13))   -- +15, +16
    , .base (.app (base + 16) (base + 14))                       -- +17: Eq U64 lhs rhs
    , .base (.app 52 6), .base (.app (base + 18) (base + 14)) ] -- +18, +19: Eq.refl U64 rhs
  kwEncLksfStreamFull (nb5UnivNames [thmNm]) nb5UnivLevels (nb5UnivPreludeExprs ++ extra)
    (nb5UnivPreludeDecls ++ [.thmDecl 24 [] (base + 17) (base + 19)])

private structure RunV2Result where
  rc : Nat
  hits : Nat
  leaked : Nat
  elapsedMs : Nat

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Pad a self-delimiting `LKMV` blob to fixed size `padLen` so `.rodata` symbol offsets remain
100% identical across `nb4`, `nb5`, and default `mv_kissat`, allowing ONE `RB64` compile! -/
private def padMvBytes (bs : List UInt8) (padLen : Nat := 4096) : List UInt8 :=
  if bs.length >= padLen then bs else bs ++ List.replicate (padLen - bs.length) 0

private def materializeV2Ro (mod : LeanQbe.T.Module) :
    IO (List UInt8 × List (String × Nat)) := do
  let (roBA, symMap, _) ← match FastInterp.materializeRodataBytes mod 0x1000_0000 with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"materializeRodataBytes failed: {e}")
  return (roBA.data.toList, symMap)

private def compileV2Prog (mod : LeanQbe.T.Module) :
    IO (FastInterp.Prog × List UInt8 × List (String × Nat)) := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt mod
      0x1000_0000 0x2000_0000 true true true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile failed: {repr e}")
  let (roBs, symMap) ← materializeV2Ro mod
  return (prog, roBs, symMap)

private def runSingleFileStd3Live (prog : FastInterp.Prog) (zeroSlab : Mem 64)
    (roBs : List UInt8) (slabLen : Nat) (fileBs : List UInt8) (stepCap : Nat := 400000000) :
    IO RunV2Result := do
  let slabAddr : Nat := 0x10000
  let inAddr : Nat := 0x200000
  let auxAddr : Nat := 0x4000
  let m0 := ((zeroSlab.union (roBs.At (BitVec.ofNat 64 0x1000_0000))).union
    (fileBs.At (BitVec.ofNat 64 inAddr))).union
    ((List.replicate 64 (0 : UInt8)).At (BitVec.ofNat 64 auxAddr))
  let args : List UInt64 :=
    [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
    , UInt64.ofNat fileBs.length, UInt64.ofNat auxAddr ]
  let t0 ← IO.monoMsNow
  let (vs, mF) ←
    match FastInterp.AVM.run prog stepCap
        (FastInterp.AVM.init prog "lk_sf_v2_check_single_file_std3" args m0) with
    | .done vs m' => pure (vs, m')
    | _ => throw (IO.userError "AVM lk_sf_v2_check_single_file_std3 did not terminate cleanly")
  let t1 ← IO.monoMsNow
  let [rc] := vs | throw (IO.userError "lk_sf_v2_check_single_file_std3 arity mismatch")
  let hits := readU64Mem mF (BitVec.ofNat 64 auxAddr)
  let leaked := readU64Mem mF (BitVec.ofNat 64 (slabAddr + 1576))
  return { rc := rc.toNat, hits := hits, leaked := leaked, elapsedMs := t1 - t0 }

/-- Binary-search the first failing decl index in `units` on `lk_sf_v2_check_single_file_std3`. -/
private def bisectFirstFailure (prog : FastInterp.Prog) (zeroSlab : Mem 64) (roBs : List UInt8)
    (slabLen : Nat) (units : Array DeclUnit) (stripMData : Bool := true) :
    IO (Option (Nat × DeclUnit × RunV2Result)) := do
  if units.isEmpty then return none
  let checkK (k : Nat) : IO RunV2Result := do
    let pref := units.extract 0 k
    let (bs, _) ← IO.ofExcept (encodeUnitsToLksf pref stripMData)
    runSingleFileStd3Live prog zeroSlab roBs slabLen bs.data.toList
  let fullRes ← checkK units.size
  if fullRes.rc == 0 then return none
  let mut lo : Nat := 1
  let mut hi : Nat := units.size
  let mut failRes := fullRes
  while lo < hi do
    let mid := (lo + hi) / 2
    let r ← checkK mid
    if r.rc == 0 then
      lo := mid + 1
    else
      hi := mid
      failRes := r
  if lo == units.size then
    failRes := fullRes
  else
    failRes ← checkK lo
  let some u := units[lo - 1]? | return none
  return some (lo - 1, u, failRes)

/-! ## 4. Test Suite A + B + C Live Execution (`#eval show CoreM Unit`) -/

private def runSuiteA (env privEnv : Environment) (prog : FastInterp.Prog)
    (zeroSlab : Mem 64) (roBs : List UInt8) (slabLen : Nat) : IO Unit := do
  IO.println "=== SUITE A: REAL REPO CLOSURES EXPORTED FROM Lean.Environment ==="
  -- A1: Real declarations from `Init` & `LeanQbe` that ALREADY pass Phase-1 `KernelV2` (`rc=0`)!
  let passCases : List (String × Environment × List Name) :=
    [ ("Init.False+Nat+Eq", env, [``False, ``Nat, ``Eq])
    , ("Init.propext(std3)", env, [``propext])
    , ("Init.Classical.choice(std3)", env, [``Classical.choice])
    , ("Init.Quot.sound(std3)", env, [``Quot.sound])
    , ("Init.List+Option+Bool", env, [``List, ``Option, ``Bool])
    , ("Init.And+Or+Not+Prod+Sum", env, [``And, ``Or, ``Not, ``Prod, ``Sum])
    , ("Bitblast.BVProgInit.BVBinOp+BVUnOp", env,
        [``BVProgInit.BVBinOp, ``BVProgInit.BVUnOp])
    , ("Bitblast.BVProg.BinTree", env, [``BVProg.BinTree])
    , ("LeanQbe.Core.Ty", env, [``LeanQbe.T.Ty])
    , ("LeanKernel.Spec.LkBinderInfo+LkDefSafety+LkQuotKind", env,
        [ ``LeanQbe.T.Examples.LeanKernel.Core.Spec.LkBinderInfo
        , ``LeanQbe.T.Examples.LeanKernel.Env.Spec.LkDefSafety
        , ``LeanQbe.T.Examples.LeanKernel.Env.Spec.LkQuotKind ])
    , ("SingleFile.Codec.SfLevelEnc+SfPinEnc", env,
        [``SfLevelEnc, ``SfPinEnc])
    , ("Repo.ptt_eq_refl_succ", env, [``repo_ptt_eq_refl_succ])
    , ("Repo.ptt_imp_trans", env, [``repo_ptt_imp_trans])
    , ("Repo.ptt_bv_binop_eq", env, [``repo_ptt_bv_binop_eq])
    , ("Repo.ptt_bv_unop_eq", env, [``repo_ptt_bv_unop_eq])
    , ("Repo.ptt_sf_level_eq", env, [``repo_ptt_sf_level_eq])
    ]
  for (label, useEnv, targets) in passCases do
    let (bs, prof, _) ← IO.ofExcept (exportClosureToLksf useEnv label targets true)
    let res ← runSingleFileStd3Live prog zeroSlab roBs slabLen bs.data.toList
    IO.println s!"  PASS {label}: decls={prof.totalDecls} bytes={bs.size} \
      mdata={prof.mdataCount} maxD={prof.maxExprDepth} rc={res.rc} \
      leaked={res.leaked} {res.elapsedMs}ms"
    if res.rc != 0 || res.leaked != 0 then
      throw (IO.userError
        s!"Suite A expected PASS on {label}, got rc={res.rc} ({decodeKernelErr res.rc}) \
          leaked={res.leaked}")
  -- A2: Verify `stripMData = false` rejects `.mdata` (`rc = 13`) while `stripMData = true` passes!
  let baseUnits ← IO.ofExcept (collectClosure env [``repo_ptt_imp_trans])
  let mdataUnits := baseUnits.map fun u =>
    match u with
    | .thmU tv => .thmU { tv with value := .mdata {} tv.value }
    | other => other
  let (bsRaw, _) ← IO.ofExcept (encodeUnitsToLksf mdataUnits false)
  let (bsStrip, stStrip) ← IO.ofExcept (encodeUnitsToLksf mdataUnits true)
  let resRaw ← runSingleFileStd3Live prog zeroSlab roBs slabLen bsRaw.data.toList
  let resStrip ← runSingleFileStd3Live prog zeroSlab roBs slabLen bsStrip.data.toList
  IO.println s!"  MDATA_GUARD repo_ptt_imp_trans: raw rc={resRaw.rc} \
    ({decodeKernelErr resRaw.rc}) leaked={resRaw.leaked}; stripped(n={stStrip.mdataStripped}) \
    rc={resStrip.rc} leaked={resStrip.leaked}"
  if resRaw.rc != 13 || resRaw.leaked != 0 || resStrip.rc != 0 || resStrip.leaked != 0 then
    throw (IO.userError
      s!"Suite A mdata guard mismatch: raw={resRaw.rc} strip={resStrip.rc}")
  -- A3: Exact prefix-bisection on real closures hitting Phase-1 `KernelV2` limits!
  let failProbes : List (String × Environment × List Name) :=
    [ ("Repo.ptt_false_elim_prop(largeElim)", env, [``repo_ptt_false_elim_prop])
    , ("Bitblast.BVProgInit.bvpMagic(OfNat.proj)", env, [``BVProgInit.bvpMagic])
    , ("SingleFile.Codec.SfDeclEnc(optParam.proj)", env, [``SfDeclEnc])
    , ("Init.Nat.add", privEnv, [``Nat.add])
    , ("Init.BitVec", privEnv, [``BitVec])
    , ("Bitblast.BVProg.wordsToBytesLE", privEnv, [``BVProg.wordsToBytesLE])
    , ("KissatWitness.kissatFuelBytes_length", privEnv, [``kissatFuelBytes_length])
    , ("Codec.sf_const0", privEnv, [``sf_const0])
    ]
  for (label, useEnv, targets) in failProbes do
    let units ← IO.ofExcept (collectClosure useEnv targets)
    let prof := profileUnits useEnv label units
    match ← bisectFirstFailure prog zeroSlab roBs slabLen units true with
    | none =>
      IO.println s!"  PROBE_PASS {label}: ALL {units.size} decls passed! ({formatProfileRow prof})"
    | some (idx, failUnit, res) =>
      IO.println s!"  PROBE_LIMIT {label}: first_fail=[{idx}/{units.size}] \
        decl={failUnit.repName} ({failUnit.kindTag}) rc={res.rc} \
        ({decodeKernelErr res.rc}) leaked={res.leaked} {res.elapsedMs}ms"
      if res.leaked != 0 then
        throw (IO.userError s!"Suite A leak on failing probe {label}: leaked={res.leaked}")

private def runSuiteBNb4 (progNb4 : FastInterp.Prog) (zeroSlab : Mem 64) (roNb4 : List UInt8)
    (slabLen : Nat) : IO Unit := do
  IO.println "=== SUITE B: LIVE REAL KISSAT BITVEC CIRCUITS (lk_sf_v2_check_single_file_std3) ==="
  let cfgBs := kissatFuelBytes
  let workCap : Nat := 262144
  let mut unsatClaims : List (String × List UInt8 × List UInt8 × Nat × Nat) := []
  for tc in realBvBenchCases do
    let some ws := BVProg.encode tc.expr
      | throw (IO.userError s!"BVProg.encode failed on {tc.name}")
    let progBs := BVProg.wordsToBytesLE ws
    if (BVProg.parse progBs).isNone then
      throw (IO.userError s!"BVProg.parse round-trip failed on {tc.name}")
    let lksfNb4 := mkNb4UnivLksfStream [(s!"thm_{tc.name}", progBs, cfgBs, workCap, 20)]
    let res ← runSingleFileStd3Live progNb4 zeroSlab roNb4 slabLen lksfNb4
    IO.println s!"  [nb4 1-input std3] {tc.name} ({tc.bits}b, expectUnsat={tc.expectUnsat}): \
      bvp1={ws.length}w/{progBs.length}B lksf={lksfNb4.length}B rc={res.rc} \
      hits={res.hits} leaked={res.leaked} {res.elapsedMs}ms"
    if res.leaked != 0 then
      throw (IO.userError s!"{tc.name}: memory leak detected ({res.leaked})")
    if tc.expectUnsat then
      if res.rc != 0 || res.hits != 1 then
        throw (IO.userError
          s!"{tc.name}: UNSAT expected rc=0 hits=1, got rc={res.rc} hits={res.hits}")
      unsatClaims := unsatClaims ++ [(s!"thm_{tc.name}", progBs, cfgBs, workCap, 20)]
    else
      if res.rc == 0 || res.hits != 1 then
        throw (IO.userError
          s!"{tc.name}: SAT expected rc!=0 hits=1, got rc={res.rc} hits={res.hits}")
  -- B2: Combined multi-theorem single-file `LKSF` stream checking ALL 9 UNSAT circuits at once!
  let lksfBundle := mkNb4UnivLksfStream unsatClaims
  let rBundle ← runSingleFileStd3Live progNb4 zeroSlab roNb4 slabLen lksfBundle 800000000
  IO.println s!"  [nb4 9-thm single-file] ALL {unsatClaims.length} real UNSAT circuits: \
    lksf={lksfBundle.length}B rc={rBundle.rc} hits={rBundle.hits} \
    leaked={rBundle.leaked} {rBundle.elapsedMs}ms"
  if rBundle.rc != 0 || rBundle.hits != unsatClaims.length || rBundle.leaked != 0 then
    throw (IO.userError
      s!"9-thm bundle failed: rc={rBundle.rc} hits={rBundle.hits} leaked={rBundle.leaked}")

private def runSuiteBNb5 (progNb5 : FastInterp.Prog) (zeroSlab : Mem 64) (roNb5 : List UInt8)
    (slabLen : Nat) : IO Unit := do
  let cfgBs := kissatFuelBytes
  let workCap : Nat := 262144
  for targetName in ["bv_add_comm_8", "adder_cla_eq_rca_4", "sat_rca_bug_8"] do
    let some tc := realBvBenchCases.find? (·.name == targetName)
      | throw (IO.userError s!"missing bench case {targetName}")
    let some ws := BVProg.encode tc.expr | throw (IO.userError "encode failed")
    let progBs := BVProg.wordsToBytesLE ws
    let lksfNb5 := mkNb5UnivLksfStream s!"thm5_{tc.name}" progBs cfgBs workCap 20
    let res5 ← runSingleFileStd3Live progNb5 zeroSlab roNb5 slabLen lksfNb5
    IO.println s!"  [nb5 1-input std3] {tc.name}: bvp1={progBs.length}B \
      lksf={lksfNb5.length}B rc={res5.rc} hits={res5.hits} \
      leaked={res5.leaked} {res5.elapsedMs}ms"
    if res5.leaked != 0 || res5.hits != 1 then
      throw (IO.userError s!"nb5 {tc.name}: hits={res5.hits} leaked={res5.leaked}")
    if tc.expectUnsat && res5.rc != 0 then
      throw (IO.userError s!"nb5 {tc.name}: expected rc=0, got {res5.rc}")
    if !tc.expectUnsat && res5.rc == 0 then
      throw (IO.userError s!"nb5 {tc.name}: expected SAT rejection, got rc=0")

private def runSuiteBDefault (progDef : FastInterp.Prog) (zeroSlab : Mem 64) (roDef : List UInt8)
    (slabLen : Nat) : IO Unit := do
  let rDef ← runSingleFileStd3Live progDef zeroSlab roDef slabLen bs_kissat
  IO.println s!"  [default mv_kissat] bs_kissat: lksf={bs_kissat.length}B \
    rc={rDef.rc} hits={rDef.hits} leaked={rDef.leaked} {rDef.elapsedMs}ms"
  if rDef.rc != 0 || rDef.hits != 1 || rDef.leaked != 0 then
    throw (IO.userError s!"default bs_kissat failed: rc={rDef.rc} hits={rDef.hits}")

private def runSuiteC (env privEnv : Environment) : IO Unit := do
  IO.println "=== SUITE C: EMPIRICAL PHASE-1 GAP REPORT (REAL KISSAT / BITBLAST / SF CLOSURES) ==="
  if !isAttestObsAxiom `LeanQbeAttest.bv_solve._native_obs ||
      !isAttestObsAxiom `Foo._interp_obs ||
      isAttestObsAxiom ``propext then
    throw (IO.userError "isAttestObsAxiom self-check failed")
  -- Lightweight modules profiled on FULL `.olean.private`; `NativeBvSolveProc` profiled on
  -- public+exposed `env` to stay well inside the 8 GiB swarm cgroup cap.
  let privTargets : List (String × Name) :=
    [ ("Bitblast.Ref.Aig.Wf [priv]", ``LeanQbe.T.Examples.Bitblast.Ref.Aig.Wf)
    , ("Bitblast.Ref.BVProg.wordsToBytesLE [priv]", ``BVProg.wordsToBytesLE)
    , ("Bitblast.Ref.BVProg.parseWords [priv]", ``BVProg.parseWords)
    , ("Bitblast.Ref.Tseitin.tseitin [priv]",
        ``LeanQbe.T.Examples.Bitblast.Ref.Tseitin.tseitin)
    , ("Bitblast.BVProgInitBridge.parseWords_eq [priv]",
        ``LeanQbe.T.Examples.Bitblast.Ref.BVProgInit.parseWords_eq)
    , ("Bitblast.BVProgInitBridge.unsat_std_of_init [priv]",
        ``LeanQbe.T.Examples.Bitblast.Ref.BVProgInit.unsat_std_of_init)
    , ("Kissat.Spec.Core.FullHdr.cfg [priv]", ``LeanQbe.T.Examples.Kissat.Spec.FullHdr.cfg)
    , ("SingleFile.KissatWitness.bs_kissat_decode_ok [priv]", ``bs_kissat_decode_ok)
    , ("SingleFile.KissatWitness.kissatUnsatExpr_unsat [priv]", ``kissatUnsatExpr_unsat)
    , ("SingleFile.Codec.decodeLksfStream [priv]", ``decodeLksfStream)
    ]
  let pubTargets : List (String × Name) :=
    [ ("NativeBvSolveProc.unsat_of_bv_solve_buf_sizedBytes [pub]",
        ``LeanQbe.T.Examples.Native.NativeBvSolveProc.unsat_of_bv_solve_buf_sizedBytes)
    , ("NativeBvSolveProc.bvSolveBufDom_of_len_le [pub]",
        ``LeanQbe.T.Examples.Native.NativeBvSolveProc.bvSolveBufDom_of_len_le)
    , ("NativeBvSolveProc.bvSolveBufPost [pub]",
        ``LeanQbe.T.Examples.Native.NativeBvSolveProc.bvSolveBufPost)
    ]
  let runGroup (useEnv : Environment) (targets : List (String × Name)) : IO Unit := do
    let mut depCache : ClosureCache := {}
    let mut statsCache : Std.HashMap Name UnitExprStats := {}
    for (label, nm) in targets do
      let (units, depCache') ← IO.ofExcept (collectClosureCached useEnv [nm] depCache)
      depCache := depCache'
      let (wireBytes, encSt?) ←
        if units.size <= 300 then
          match encodeUnitsToLksf units true with
          | .ok (bs, st) => pure (bs.size, some st)
          | .error _ => pure (0, none)
        else pure (0, none)
      let (prof, statsCache') :=
        profileUnitsCached useEnv label units statsCache wireBytes encSt?
      statsCache := statsCache'
      IO.println s!"  {formatProfileRow prof}"
      if !prof.attestObsAxioms.isEmpty || !prof.otherNonStd3Axioms.isEmpty then
        IO.println s!"    NON_STD3_AXIOMS: attest={prof.attestObsAxioms.toList} \
          other={prof.otherNonStd3Axioms.toList}"
      if !prof.mutualInducts.isEmpty || !prof.nestedInducts.isEmpty ||
          !prof.oversizedInducts.isEmpty then
        IO.println s!"    NON_PHASE1_INDS: mutual={prof.mutualInducts.toList} \
          nested={prof.nestedInducts.toList} oversized={prof.oversizedInducts.toList}"
      let opStr :=
        if prof.opaqueNames.isEmpty then "" else s!" opaques={prof.opaqueNames.toList}"
      let stStr :=
        if prof.strippedPubStubs == 0 then "" else s!" strippedPubStubs={prof.strippedPubStubs}"
      IO.println s!"    DETAIL: worstDepthDecl={prof.worstExprDecl} \
        indFlags(largeElim={prof.flagInductsLargeElim},proj={prof.flagInductsProj},\
        k={prof.flagInductsK}) std3Ax={prof.std3Axioms.toList}{opStr}{stStr}"
  runGroup privEnv privTargets
  runGroup env pubTargets

#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let (prog, roNb4, roNb5, roDef) ← do
    let allFns := lkSfV2FullMod.fns ++ bvSolveBufUnit.mod.fns
    let roEntry : NativeBinTableEntry :=
      { roNameSym := "lk_sf_v2_repo_ro_bv_solve"
      , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
      , fnSym := "bv_solve_bytes_buf"
      , maxWorkCap := 262144
      , outLen := 0 }
    let mkRo (mv : List UInt8) :=
      mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" [roEntry] (padMvBytes mv)
    let modNb4 : LeanQbe.T.Module :=
      { fns := allFns, externs := [], exits := [], rodata := mkRo mkNb4UnivPinsBlob }
    let (prog, roNb4, symsNb4) ← compileV2Prog modNb4
    let (roNb5, symsNb5) ← materializeV2Ro { modNb4 with rodata := mkRo mkNb5UnivPinsBlob }
    let (roDef, symsDef) ← materializeV2Ro { modNb4 with rodata := mkRo mv_kissat }
    if symsNb4 != symsNb5 || symsNb4 != symsDef then
      throwError "rodata symbol layout mismatch across padded builtinMv blobs"
    pure (prog, roNb4, roNb5, roDef)
  let slabLen : Nat := 524288
  let zeroSlab : Mem 64 := (List.replicate slabLen (0 : UInt8)).At (BitVec.ofNat 64 0x10000)
  -- Load `.olean.private` ONCE for lightweight Bitblast/Kissat.Spec/SingleFile modules.
  let privMods : Array Name :=
    #[ `LeanQbe.T.Examples.Bitblast.Ref.BVProg
     , `LeanQbe.T.Examples.Bitblast.Ref.Tseitin
     , `LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
     , `LeanQbe.T.Examples.Kissat.Spec.Core
     , `LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness ]
  let privEnv ← loadPrivateEnv privMods
  runSuiteA env privEnv prog zeroSlab roNb4 slabLen
  runSuiteBNb4 prog zeroSlab roNb4 slabLen
  runSuiteBNb5 prog zeroSlab roNb5 slabLen
  runSuiteBDefault prog zeroSlab roDef slabLen
  runSuiteC env privEnv
  IO.println "SF_E6_V2_REPO_KISSAT_TEST_ALL_PASSED"

end

end LeanQbeTest.T.Lk4fSfV2RepoKissatTest
