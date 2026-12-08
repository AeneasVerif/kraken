module

import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Native.Std3Guard

/-!
# `AddrCanon` Unit & Scaling Tests (`LeanQbeTest.T.FrameCalc.AddrCanonTest`)

Covers:
* N = 40 synthetic heap (`10` `array (t := i32)` + `15` `bytes` + `15` `cell64` atoms):
  success, blocked correct candidate, and no-owner failure; verifies failure-path
  `solverProve?` calls drop from `O(M)` (`prune = false`) to `≤ 2` (`prune = true`);
* M5 address shapes (`i <<< 2`, `setWidth 64`, `ofNat 64 (4 * i)`) and polynomial `distinct?`;
* aliased bases via context facts and literal-pinned bases (`0x1000#64`);
* `wnfEvalGround` `!e0.isRawNatLit && (← inferType e0).isConstOf ``Nat` regression test.
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCAddrCanonTest

/-! ## `wnfEvalGround` Nat-Guard Regression Test -/

fc_budget 300 in
theorem wnf_raw_nat_lit_bv64_guard (x : BitVec 64) (h : x + 3#64 = 3#64 + x) :
    x + BitVec.ofNat 64 (1 + 2) = BitVec.ofNat 64 3 + x := by
  wnf at *
  omega

/-! ## M5 Shapes, Alias Facts, Literal-Pinned Bases, and `distinct?` -/

fc_budget 600 in
theorem m5_shift_focus (a : BitVec 64) (i : BitVec 32) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hi : i.toNat < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (a + (i.zeroExtend 64 <<< 2)) v ⋆ F) m := by
  framecalc

fc_budget 400 in
theorem alias_base_via_fact (a b : BitVec 64) (xs ys : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hab : b = a + 8#64) (hxs : 3 < xs.length)
    (hm : (array (t := i32) a xs ⋆ array (t := i32) b ys ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (b + 4#64) v ⋆ F) m := by
  framecalc

fc_budget 400 in
theorem literal_pinned_bases (p q : BitVec 64) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hp : p = 0x1000#64) (hq : q = 0x1000#64)
    (hxs : 2 < xs.length) (hm : (array (t := i32) p xs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (q + 8#64) v ⋆ F) m := by
  framecalc

-- Polynomial distinctness rejects `(p + i * 4 + 8)` vs `(p + (i <<< 2) + 12)` fast.
/-- distinct polynomial offsets -/
#guard_msgs (substring := true) in
example (p i : BitVec 64) (v : BitVec 32) (m : Mem 64)
    (hm : cell (t := i32) (p + i * 4#64 + 8#64) v m) :
    cell (t := i32) (p + (i <<< 2) + 12#64) v m := by
  framecalc


#assert_std3 wnf_raw_nat_lit_bv64_guard
#assert_std3 m5_shift_focus
#assert_std3 alias_base_via_fact
#assert_std3 literal_pinned_bases

end FCAddrCanonTest

meta section

namespace FCAddrCanonBench

open Lean Meta Elab Command Term

private def sepL (atoms : Array Expr) : MetaM Expr :=
  let rest := atoms.extract 1 atoms.size
  rest.foldlM (fun acc a => mkAppM ``Std.ExtHashMap.sep #[acc, a]) atoms[0]!

private partial def withBvPtrs {α} (bvTy : Expr) (pfx : String) (n i : Nat)
    (acc : Array Expr) (k : Array Expr → TermElabM α) : TermElabM α := do
  if i ≥ n then k acc
  else
    withLocalDeclD (Name.mkSimple s!"{pfx}{i}") bvTy fun x =>
      withBvPtrs bvTy pfx n (i + 1) (acc.push x) k

private partial def withListHyps {α} (listTy : Expr) (pfx : String) (n i : Nat)
    (acc : Array Expr) (k : Array Expr → TermElabM α) : TermElabM α := do
  if i ≥ n then k acc
  else
    withLocalDeclD (Name.mkSimple s!"{pfx}{i}") listTy fun x =>
      withListHyps listTy pfx n (i + 1) (acc.push x) k

private def mkBv64Lit (n : Nat) : MetaM Expr :=
  mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit n]

private def runSyntheticN40 (prune : Bool) (mode : String) : TermElabM (Nat × FC.AddrStats) := do
  let memTy := mkApp (mkConst ``Mem) (mkRawNatLit 64)
  let bv64 := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let bv32 := mkApp (mkConst ``BitVec) (mkRawNatLit 32)
  let u8Ty := Lean.mkConst ``UInt8
  let list32 := mkApp (mkConst ``List [Level.zero]) bv32
  let listU8 := mkApp (mkConst ``List [Level.zero]) u8Ty
  let i32Ty := mkApp (mkConst ``LeanQbe.T.Ty.bits) (mkNatLit 32)
  withLocalDeclD `m memTy fun m =>
  withBvPtrs bv64 "b" 10 0 #[] fun bs =>
  withListHyps list32 "xs" 10 0 #[] fun xss =>
  withBvPtrs bv64 "p" 15 0 #[] fun ps =>
  withListHyps listU8 "bss" 15 0 #[] fun bsss =>
  withBvPtrs bv64 "q" 15 0 #[] fun qs =>
  withBvPtrs bv64 "v" 15 0 #[] fun vs =>
  withLocalDeclD `c bv64 fun c =>
  withLocalDeclD `k (mkConst ``Nat) fun kIdx =>
  withLocalDeclD `u0 bv32 fun u0 => do
    let mut srcAtoms : Array Expr := #[]
    for i in [:10] do
      let arrAtom ← mkAppOptM ``LeanQbe.T.array #[some i32Ty, some bs[i]!, some xss[i]!]
      srcAtoms := srcAtoms.push arrAtom
    for i in [:15] do
      srcAtoms := srcAtoms.push (← mkAppM ``LeanQbe.T.bytes #[ps[i]!, bsss[i]!])
    for i in [:15] do
      srcAtoms := srcAtoms.push (← mkAppM ``LeanQbe.T.cell64 #[qs[i]!, vs[i]!])
    let hTy := mkApp (← sepL srcAtoms) m
    let xs9Len ← mkAppM ``List.length #[xss[9]!]
    let hBoundTy ← mkAppM ``LT.lt #[mkNatLit 4, xs9Len]
    let tgtAddr ← match mode with
      | "success" => mkAppM ``HAdd.hAdd #[bs[9]!, ← mkBv64Lit 16]
      | "blocked" =>
        let offN ← mkAppM ``HMul.hMul #[mkNatLit 4, kIdx]
        mkAppM ``HAdd.hAdd #[bs[0]!, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, offN]]
      | _ => mkAppM ``HAdd.hAdd #[c, ← mkBv64Lit 8]
    let tgtTy ←
      if mode == "noOwnerArray" then
        let nilE ← mkAppOptM ``List.nil #[some bv32]
        let ys ← mkAppOptM ``List.cons #[some bv32, some u0, some nilE]
        let atom ← mkAppOptM ``LeanQbe.T.array #[some i32Ty, some tgtAddr, some ys]
        let F ← mkArrow memTy (mkSort .zero)
        withLocalDeclD `F F fun fVar => do
          let sepF ← mkAppM ``Std.ExtHashMap.sep #[atom, fVar]
          mkAppM ``Exists #[← mkLambdaFVars #[fVar] (mkApp sepF m)]
      else
        withLocalDeclD `v bv32 fun v => do
          let atom ← mkAppOptM ``LeanQbe.T.cell #[some i32Ty, some tgtAddr, some v]
          let F ← mkArrow memTy (mkSort .zero)
          withLocalDeclD `F F fun fVar => do
            let sepF ← mkAppM ``Std.ExtHashMap.sep #[atom, fVar]
            let exF ← mkAppM ``Exists #[← mkLambdaFVars #[fVar] (mkApp sepF m)]
            mkAppM ``Exists #[← mkLambdaFVars #[v] exF]
    withLocalDeclD `hm hTy fun _ =>
    withLocalDeclD `hk hBoundTy fun _ => do
      withOptions (fun opts =>
        let opts := FC.framecalc.addr.prune.set opts prune
        FC.framecalc.addr.pruneCheck.set opts false) do
        FC.resetAddrStats
        let g ← mkFreshExprSyntheticOpaqueMVar tgtTy
        let hb0 ← IO.getNumHeartbeats
        let ok ← try
          let res ← FC.frameMeta [g.mvarId!] { check := false }
          pure res.isEmpty
        catch _ =>
          pure false
        let hb := ((← IO.getNumHeartbeats) - hb0) / 1000
        let stats ← FC.getAddrStats
        if mode == "success" && !ok then
          throwError "N=40 success case failed (prune={prune})"
        if mode != "success" && ok then
          throwError "N=40 {mode} case unexpectedly succeeded (prune={prune})"
        return (hb, stats)

#eval show CommandElabM Unit from Command.liftTermElabM do
  for mode in #["success", "blocked", "noOwner", "noOwnerArray"] do
    let (hbBase, stBase) ← runSyntheticN40 false mode
    let (hbPrune, stPrune) ← runSyntheticN40 true mode
    logInfo m!"N=40 {mode}: base=({hbBase} kHB, solver={stBase.totalSolverCalls}, \
      arr={stBase.solverArray}, bytes={stBase.solverBytes}, match={stBase.solverMatch}) \
      -> prune=({hbPrune} kHB, solver={stPrune.totalSolverCalls}, \
      arr={stPrune.solverArray}, bytes={stPrune.solverBytes}, match={stPrune.solverMatch}, \
      pruned={stPrune.candidatesPruned}, addrOk={stPrune.addrGrindSolved}, \
      rescue={stPrune.addrGrindRescued}, falsePrune={stPrune.pruneFalsePrunes})"
    if stPrune.totalSolverCalls > 2 then
      throwError "N=40 {mode}: pruned solverProve? calls {stPrune.totalSolverCalls} > 2!"
    if stPrune.pruneFalsePrunes != 0 then
      throwError "N=40 {mode}: false prunes {stPrune.pruneFalsePrunes} != 0!"

end FCAddrCanonBench

end
