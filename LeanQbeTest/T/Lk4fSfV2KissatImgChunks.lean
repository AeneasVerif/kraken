/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2X64Emit
public import LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
public import LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Balanced `94`-Chunk Partition of `1,345`-Fn V2 Kissat `lkSfV2KissatAllX64Code`
(`Lk4fSfV2KissatImgChunks`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
partitions `lkSfV2KissatAllX64Code` (`1,345` fns = `592` L1 + `13` L1b + `136` L2 V2 + `13` L2nb
+ `108` L3b V2 + `483` Kissat/Bitblast) into `94` balanced directive chunks (`22` Rt + `1` Acc +
`10` V2 Tc + `1` V2 NbHelper + `6` V2 Ad + `54` BvSolve) with zero-unfolding structural equality
`lkSfV2KissatAllX64Code_eq_chunks_flatten`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgChunks

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
open LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgChunks"

public section

private theorem append_assoc_right {α : Type} (a b c : List α) :
    (a ++ b) ++ c = a ++ (b ++ c) :=
  List.append_assoc a b c

private theorem append_congr_right {α : Type} (a : List α) {b c : List α} (h : b = c) :
    a ++ b = a ++ c :=
  congrArg (a ++ ·) h

private theorem flatten6 {α : Type} (a0 a1 a2 a3 a4 a5 : List α) :
    (a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ a5))))) = [a0, a1, a2, a3, a4, a5].flatten := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem flatten6_parts {α : Type} {x0 x1 x2 x3 x4 x5 : List α}
    {c0 c2 c4 c5 : List (List α)}
    (h0 : x0 = c0.flatten) (h2 : x2 = c2.flatten) (h4 : x4 = c4.flatten) (h5 : x5 = c5.flatten) :
    x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 = (c0 ++ [x1] ++ c2 ++ [x3] ++ c4 ++ c5).flatten := by
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [h0, h2, h4, h5]

-- Emit `v2TcS0 .. v2TcS9` (`10` balanced chunks of `<= 14` V2 Tc functions each) and prove
-- `lkSfV2TcX64AllCode_eq_tcChunks : lkSfV2TcX64AllCode = lkSfV2TcX64Chunks.flatten`
-- purely via `List.append_assoc` (zero directive unfolding!).
run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk4fSfV2X64TcPlan
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let progTy := Lean.mkConst ``Kraken.X64.Program
  let nilDir := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let nFns : Nat := lkSfV2TcX64PlanMeta.foldl (fun acc p => acc + p.2) 0
  let mkF (i : Nat) : Lean.Expr :=
    Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfV2TcX64_f{i}_code")
  let mkRightChain (es : Array Lean.Expr) : Lean.Expr := Id.run do
    let mut acc := nilDir
    for revI in [:es.size] do
      acc := Lean.mkApp2 appC es[es.size - 1 - revI]! acc
    return acc
  let normAppend (tail tailNorm tailPf : Lean.Expr) (leaves : Array Lean.Expr) :
      Lean.Expr × Lean.Expr := Id.run do
    if leaves.isEmpty then
      return (tailNorm, tailPf)
    else
      let mut curLhs := nilDir
      let mut curNorm := tailNorm
      let mut curPf := tailPf
      for revI in [:leaves.size] do
        let f := leaves[leaves.size - 1 - revI]!
        let prevLhs := curLhs
        let prevNorm := curNorm
        let step1 := Lean.mkAppN (Lean.mkConst ``append_assoc_right [])
          #[dirTy, f, prevLhs, tail]
        let step2 := Lean.mkAppN (Lean.mkConst ``append_congr_right [])
          #[dirTy, f, Lean.mkApp2 appC prevLhs tail, prevNorm, curPf]
        curLhs := Lean.mkApp2 appC f prevLhs
        curNorm := Lean.mkApp2 appC f prevNorm
        curPf := Lean.mkAppN (Lean.mkConst ``Eq.trans [.succ .zero])
          #[progTy, Lean.mkApp2 appC curLhs tail,
            Lean.mkApp2 appC f (Lean.mkApp2 appC prevLhs tail),
            curNorm, step1, step2]
      return (curNorm, curPf)
  let mut allLeaves : Array Lean.Expr := #[]
  for i in [:nFns] do
    allLeaves := allLeaves.push (mkF i)
  let mut flatIdx : Nat := 0
  let mut chunkSpecs : Array (Bool × Lean.Expr × Array Lean.Expr) := #[]
  for ci in [:lkSfV2TcX64PlanMeta.length] do
    let (isAcyc, cnt) := lkSfV2TcX64PlanMeta[ci]!
    if isAcyc then
      let f := mkF flatIdx
      flatIdx := flatIdx + 1
      chunkSpecs := chunkSpecs.push (true, f, #[f])
    else
      let mut sub : Array Lean.Expr := #[]
      for _ in [:cnt] do
        sub := sub.push (mkF flatIdx)
        flatIdx := flatIdx + 1
      let cc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfV2TcX64_c{ci}_code")
      chunkSpecs := chunkSpecs.push (false, cc, sub)
  let mut lhsNorm := nilDir
  let mut lhsTail := nilDir
  let mut lhsPf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) progTy nilDir
  for revI in [:chunkSpecs.size] do
    let (isAcyc, cExpr, sub) := chunkSpecs[chunkSpecs.size - 1 - revI]!
    if isAcyc then
      lhsPf := Lean.mkAppN (Lean.mkConst ``append_congr_right [])
        #[dirTy, cExpr, lhsTail, lhsNorm, lhsPf]
      lhsTail := Lean.mkApp2 appC cExpr lhsTail
      lhsNorm := Lean.mkApp2 appC cExpr lhsNorm
    else
      let (newNorm, newPf) := normAppend lhsTail lhsNorm lhsPf sub
      lhsTail := Lean.mkApp2 appC cExpr lhsTail
      lhsNorm := newNorm
      lhsPf := newPf
  let shardSz := 14
  let mut shardConsts : Array Lean.Expr := #[]
  let mut shardGroups : Array (Array Lean.Expr) := #[]
  let mut i := 0
  while i < allLeaves.size do
    let hi := min allLeaves.size (i + shardSz)
    let grp := allLeaves.extract i hi
    let val := mkRightChain grp
    let sNm := ns ++ Lean.Name.mkSimple s!"v2TcS{shardConsts.size}"
    Lean.Elab.Command.liftCoreM do
      let d := Lean.Declaration.defnDecl {
        name := sNm, levelParams := [], type := progTy, value := val,
        hints := .regular 0, safety := .safe }
      Lean.addDecl d (forceExpose := true)
      Lean.modifyEnv (Lean.addNoncomputable · sNm)
    shardConsts := shardConsts.push (Lean.mkConst sNm)
    shardGroups := shardGroups.push grp
    i := hi
  let mut rhsNorm := nilDir
  let mut rhsTail := nilDir
  let mut rhsPf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) progTy nilDir
  for revI in [:shardConsts.size] do
    let idx := shardConsts.size - 1 - revI
    let sc := shardConsts[idx]!
    let grp := shardGroups[idx]!
    let (newNorm, newPf) := normAppend rhsTail rhsNorm rhsPf grp
    rhsTail := Lean.mkApp2 appC sc rhsTail
    rhsNorm := newNorm
    rhsPf := newPf
  let chunksListE := shardConsts.foldr
    (fun s acc => Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) progTy s acc)
    (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) progTy)
  let tcChunksNm := ns ++ `lkSfV2TcX64Chunks
  Lean.Elab.Command.liftCoreM do
    let d := Lean.Declaration.defnDecl {
      name := tcChunksNm, levelParams := [],
      type := Lean.mkApp (Lean.mkConst ``List [.zero]) progTy,
      value := chunksListE, hints := .abbrev, safety := .safe }
    Lean.addDecl d (forceExpose := true)
    Lean.modifyEnv (Lean.addNoncomputable · tcChunksNm)
  let fullPf := Lean.mkAppN (Lean.mkConst ``Eq.trans [.succ .zero])
    #[progTy, Lean.mkConst (planNs ++ `lkSfV2TcX64AllCode), lhsNorm,
      Lean.mkApp2 (Lean.mkConst ``List.flatten [.zero]) dirTy (Lean.mkConst tcChunksNm),
      lhsPf,
      Lean.mkAppN (Lean.mkConst ``Eq.symm [.succ .zero])
        #[progTy, Lean.mkApp2 (Lean.mkConst ``List.flatten [.zero]) dirTy (Lean.mkConst tcChunksNm),
          lhsNorm, rhsPf]]
  let thmTy := Lean.mkApp3 (Lean.mkConst ``Eq [.succ .zero]) progTy
    (Lean.mkConst (planNs ++ `lkSfV2TcX64AllCode))
    (Lean.mkApp2 (Lean.mkConst ``List.flatten [.zero]) dirTy (Lean.mkConst tcChunksNm))
  Lean.Elab.Command.liftCoreM do
    Lean.addDecl (.thmDecl {
      name := ns ++ `lkSfV2TcX64AllCode_eq_tcChunks, levelParams := [],
      type := thmTy, value := fullPf })

@[expose] def lkSfV2AdX64Chunks : List Kraken.X64.Program :=
  [ lkSfV2AdX64_g0_code, lkSfV2AdX64_g1_code, lkSfV2AdX64_g2_code
  , lkSfV2AdX64_g3_code, lkSfV2AdX64_g4_code, lkSfV2AdX64_g5_code ]

theorem lkSfV2AdX64AllCode_eq_chunks : lkSfV2AdX64AllCode = lkSfV2AdX64Chunks.flatten :=
  flatten6 lkSfV2AdX64_g0_code lkSfV2AdX64_g1_code lkSfV2AdX64_g2_code
    lkSfV2AdX64_g3_code lkSfV2AdX64_g4_code lkSfV2AdX64_g5_code

/-- Exact `94`-chunk partition of the `1,345`-fn V2 Kissat x86-64 stream
`lkSfV2KissatAllX64Code`. -/
@[expose] noncomputable def lkSfV2KissatX64Chunks : List Kraken.X64.Program :=
  lkSfRtX64Chunks ++ [lkSfAccX64AllCode] ++ lkSfV2TcX64Chunks ++
    [lkSfV2NbHelperX64AllCode] ++ lkSfV2AdX64Chunks ++ kissatBvSolveChunks

theorem lkSfV2KissatAllX64Code_eq_chunks_flatten :
    lkSfV2KissatAllX64Code = lkSfV2KissatX64Chunks.flatten :=
  flatten6_parts lkSfRtX64AllCode_eq_chunks lkSfV2TcX64AllCode_eq_tcChunks
    lkSfV2AdX64AllCode_eq_chunks rfl

end

#assert_std3 lkSfV2TcX64AllCode_eq_tcChunks
#assert_std3 lkSfV2AdX64Chunks
#assert_std3 lkSfV2AdX64AllCode_eq_chunks
#assert_std3 lkSfV2KissatX64Chunks
#assert_std3 lkSfV2KissatAllX64Code_eq_chunks_flatten

end LeanQbeTest.T.Lk4fSfV2KissatImgChunks
