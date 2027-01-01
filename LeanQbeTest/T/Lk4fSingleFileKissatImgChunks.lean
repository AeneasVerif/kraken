/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileX64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk4fSingleFileX64TcPlan
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Balanced `43`-Chunk Partition of `899`-Fn `lkSfX64AllCode` (`Lk4fSingleFileKissatImgChunks`)

Arch-isolated (`0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`): partitions the
`899`-fn SingleFile x86-64 stream `lkSfX64AllCode` into `43` small directive chunks
(`22` Rt + `1` Acc + `10` Tc + `6` Ind + `4` Ad) with a purely structural zero-unfolding equality
proof `lkSfX64AllCode_eq_chunks_flatten : lkSfX64AllCode = lkSfX64Chunks.flatten`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgChunks

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64TcPlan
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileX64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgChunks"

public section

private theorem append_assoc_right {α : Type} (a b c : List α) :
    (a ++ b) ++ c = a ++ (b ++ c) :=
  List.append_assoc a b c

private theorem append_congr_right {α : Type} (a : List α) {b c : List α} (h : b = c) :
    a ++ b = a ++ c :=
  congrArg (a ++ ·) h

private theorem flatten4 {α : Type} (a0 a1 a2 a3 : List α) :
    (a0 ++ (a1 ++ (a2 ++ a3))) = [a0, a1, a2, a3].flatten := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem flatten6 {α : Type} (a0 a1 a2 a3 a4 a5 : List α) :
    (a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ a5))))) = [a0, a1, a2, a3, a4, a5].flatten := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem flatten22 {α : Type}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : List α) :
    (a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ (a7 ++ (a8 ++ (a9 ++ (a10 ++
      (a11 ++ (a12 ++ (a13 ++ (a14 ++ (a15 ++ (a16 ++ (a17 ++ (a18 ++ (a19 ++
      (a20 ++ a21))))))))))))))))))))) =
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21].flatten := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem flatten5_parts {α : Type} {x0 x1 x2 x3 x4 : List α}
    {c0 c2 c3 c4 : List (List α)}
    (h0 : x0 = c0.flatten) (h2 : x2 = c2.flatten) (h3 : x3 = c3.flatten) (h4 : x4 = c4.flatten) :
    x0 ++ x1 ++ x2 ++ x3 ++ x4 = (c0 ++ [x1] ++ c2 ++ c3 ++ c4).flatten := by
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [h0, h2, h3, h4]

-- Emit `sfTcS0 .. sfTcS9` (10 balanced chunks of ≤14 Tc functions each) and prove
-- `lkSfTcX64AllCode_eq_tcChunks : lkSfTcX64AllCode = lkSfTcX64Chunks.flatten`
-- purely via `List.append_assoc` (zero directive unfolding!).
run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk4fSingleFileX64TcPlan
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let progTy := Lean.mkConst ``Kraken.X64.Program
  let nilDir := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let nFns : Nat := lkSfTcX64PlanMeta.foldl (fun acc p => acc + p.2) 0
  let mkF (i : Nat) : Lean.Expr :=
    Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfTcX64_f{i}_code")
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
  for ci in [:lkSfTcX64PlanMeta.length] do
    let (isAcyc, cnt) := lkSfTcX64PlanMeta[ci]!
    if isAcyc then
      let f := mkF flatIdx
      flatIdx := flatIdx + 1
      chunkSpecs := chunkSpecs.push (true, f, #[f])
    else
      let mut sub : Array Lean.Expr := #[]
      for _ in [:cnt] do
        sub := sub.push (mkF flatIdx)
        flatIdx := flatIdx + 1
      let cc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfTcX64_c{ci}_code")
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
    let sNm := ns ++ Lean.Name.mkSimple s!"sfTcS{shardConsts.size}"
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
  let tcChunksNm := ns ++ `lkSfTcX64Chunks
  Lean.Elab.Command.liftCoreM do
    let d := Lean.Declaration.defnDecl {
      name := tcChunksNm, levelParams := [],
      type := Lean.mkApp (Lean.mkConst ``List [.zero]) progTy,
      value := chunksListE, hints := .abbrev, safety := .safe }
    Lean.addDecl d (forceExpose := true)
    Lean.modifyEnv (Lean.addNoncomputable · tcChunksNm)
  let fullPf := Lean.mkAppN (Lean.mkConst ``Eq.trans [.succ .zero])
    #[progTy, Lean.mkConst (planNs ++ `lkSfTcX64AllCode), lhsNorm,
      Lean.mkApp2 (Lean.mkConst ``List.flatten [.zero]) dirTy (Lean.mkConst tcChunksNm),
      lhsPf,
      Lean.mkAppN (Lean.mkConst ``Eq.symm [.succ .zero])
        #[progTy, Lean.mkApp2 (Lean.mkConst ``List.flatten [.zero]) dirTy (Lean.mkConst tcChunksNm),
          lhsNorm, rhsPf]]
  let thmTy := Lean.mkApp3 (Lean.mkConst ``Eq [.succ .zero]) progTy
    (Lean.mkConst (planNs ++ `lkSfTcX64AllCode))
    (Lean.mkApp2 (Lean.mkConst ``List.flatten [.zero]) dirTy (Lean.mkConst tcChunksNm))
  Lean.Elab.Command.liftCoreM do
    Lean.addDecl (.thmDecl {
      name := ns ++ `lkSfTcX64AllCode_eq_tcChunks, levelParams := [],
      type := thmTy, value := fullPf })

@[expose] def lkSfRtX64Chunks : List Kraken.X64.Program :=
  [ lkSfRtX64_g0_code, lkSfRtX64_g1_code, lkSfRtX64_g2_code, lkSfRtX64_g3_code
  , lkSfRtX64_g4_code, lkSfRtX64_g5_code, lkSfRtX64_g6_code, lkSfRtX64_g7_code
  , lkSfRtX64_g8_code, lkSfRtX64_g9_code, lkSfRtX64_g10_code, lkSfRtX64_g11_code
  , lkSfRtX64_g12_code, lkSfRtX64_g13_code, lkSfRtX64_g14_code, lkSfRtX64_g15_code
  , lkSfRtX64_g16_code, lkSfRtX64_g17_code, lkSfRtX64_g18_code, lkSfRtX64_g19_code
  , lkSfRtX64_g20_code, lkSfRtX64_g21_code ]

@[expose] def lkSfIndX64Chunks : List Kraken.X64.Program :=
  [ lkSfIndX64_g0_code, lkSfIndX64_g1_code, lkSfIndX64_g2_code
  , lkSfIndX64_g3_code, lkSfIndX64_g4_code, lkSfIndX64_g5_code ]

@[expose] def lkSfAdX64Chunks : List Kraken.X64.Program :=
  [ lkSfAdX64_g0_code, lkSfAdX64_g1_code, lkSfAdX64_g2_code, lkSfAdX64_g3_code ]

theorem lkSfRtX64AllCode_eq_chunks : lkSfRtX64AllCode = lkSfRtX64Chunks.flatten :=
  flatten22 lkSfRtX64_g0_code lkSfRtX64_g1_code lkSfRtX64_g2_code lkSfRtX64_g3_code
    lkSfRtX64_g4_code lkSfRtX64_g5_code lkSfRtX64_g6_code lkSfRtX64_g7_code
    lkSfRtX64_g8_code lkSfRtX64_g9_code lkSfRtX64_g10_code lkSfRtX64_g11_code
    lkSfRtX64_g12_code lkSfRtX64_g13_code lkSfRtX64_g14_code lkSfRtX64_g15_code
    lkSfRtX64_g16_code lkSfRtX64_g17_code lkSfRtX64_g18_code lkSfRtX64_g19_code
    lkSfRtX64_g20_code lkSfRtX64_g21_code

theorem lkSfIndX64AllCode_eq_chunks : lkSfIndX64AllCode = lkSfIndX64Chunks.flatten :=
  flatten6 lkSfIndX64_g0_code lkSfIndX64_g1_code lkSfIndX64_g2_code
    lkSfIndX64_g3_code lkSfIndX64_g4_code lkSfIndX64_g5_code

theorem lkSfAdX64AllCode_eq_chunks : lkSfAdX64AllCode = lkSfAdX64Chunks.flatten :=
  flatten4 lkSfAdX64_g0_code lkSfAdX64_g1_code lkSfAdX64_g2_code lkSfAdX64_g3_code

/-- Exact `43`-chunk partition of the `899`-fn SingleFile x86-64 stream `lkSfX64AllCode`. -/
@[expose] noncomputable def lkSfX64Chunks : List Kraken.X64.Program :=
  [ lkSfRtX64_g0_code, lkSfRtX64_g1_code, lkSfRtX64_g2_code, lkSfRtX64_g3_code
  , lkSfRtX64_g4_code, lkSfRtX64_g5_code, lkSfRtX64_g6_code, lkSfRtX64_g7_code
  , lkSfRtX64_g8_code, lkSfRtX64_g9_code, lkSfRtX64_g10_code, lkSfRtX64_g11_code
  , lkSfRtX64_g12_code, lkSfRtX64_g13_code, lkSfRtX64_g14_code, lkSfRtX64_g15_code
  , lkSfRtX64_g16_code, lkSfRtX64_g17_code, lkSfRtX64_g18_code, lkSfRtX64_g19_code
  , lkSfRtX64_g20_code, lkSfRtX64_g21_code
  , lkSfAccX64AllCode
  , sfTcS0, sfTcS1, sfTcS2, sfTcS3, sfTcS4, sfTcS5, sfTcS6, sfTcS7, sfTcS8, sfTcS9
  , lkSfIndX64_g0_code, lkSfIndX64_g1_code, lkSfIndX64_g2_code
  , lkSfIndX64_g3_code, lkSfIndX64_g4_code, lkSfIndX64_g5_code
  , lkSfAdX64_g0_code, lkSfAdX64_g1_code, lkSfAdX64_g2_code, lkSfAdX64_g3_code ]

private theorem list43_eq {α : Type}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
     a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 : α) :
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21] ++ [a22] ++ [a23, a24, a25, a26, a27, a28, a29, a30, a31, a32] ++
      [a33, a34, a35, a36, a37, a38] ++ [a39, a40, a41, a42] =
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37, a38, a39, a40, a41, a42] := rfl

theorem lkSfX64AllCode_eq_chunks_flatten : lkSfX64AllCode = lkSfX64Chunks.flatten :=
  (flatten5_parts lkSfRtX64AllCode_eq_chunks lkSfTcX64AllCode_eq_tcChunks
    lkSfIndX64AllCode_eq_chunks lkSfAdX64AllCode_eq_chunks).trans
    (congrArg List.flatten (list43_eq
      lkSfRtX64_g0_code lkSfRtX64_g1_code lkSfRtX64_g2_code lkSfRtX64_g3_code
      lkSfRtX64_g4_code lkSfRtX64_g5_code lkSfRtX64_g6_code lkSfRtX64_g7_code
      lkSfRtX64_g8_code lkSfRtX64_g9_code lkSfRtX64_g10_code lkSfRtX64_g11_code
      lkSfRtX64_g12_code lkSfRtX64_g13_code lkSfRtX64_g14_code lkSfRtX64_g15_code
      lkSfRtX64_g16_code lkSfRtX64_g17_code lkSfRtX64_g18_code lkSfRtX64_g19_code
      lkSfRtX64_g20_code lkSfRtX64_g21_code lkSfAccX64AllCode
      sfTcS0 sfTcS1 sfTcS2 sfTcS3 sfTcS4 sfTcS5 sfTcS6 sfTcS7 sfTcS8 sfTcS9
      lkSfIndX64_g0_code lkSfIndX64_g1_code lkSfIndX64_g2_code
      lkSfIndX64_g3_code lkSfIndX64_g4_code lkSfIndX64_g5_code
      lkSfAdX64_g0_code lkSfAdX64_g1_code lkSfAdX64_g2_code lkSfAdX64_g3_code))

#assert_std3 lkSfTcX64AllCode_eq_tcChunks
#assert_std3 lkSfRtX64AllCode_eq_chunks
#assert_std3 lkSfIndX64AllCode_eq_chunks
#assert_std3 lkSfAdX64AllCode_eq_chunks
#assert_std3 lkSfX64AllCode_eq_chunks_flatten

end

end LeanQbeTest.T.Lk4fSingleFileKissatImgChunks
