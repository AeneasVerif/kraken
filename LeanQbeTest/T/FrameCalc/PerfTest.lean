module

import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbe.T.Logic.FrameCalc.Std

/-!
# framecalc v2: performance (spike S4, gate G4)

`#fc_perf_ac n budget`: `(P₁ ⋆ … ⋆ Pₙ) m ⊢ (Pₙ ⋆ … ⋆ P₁) m` with opaque atoms (pure AC cost).
`#fc_perf_addr n budget`: `pt (a + 8i) i` against `pt (a + 4i + 4i) i`, reversed (E-graph matching).

Each reports elaboration heartbeats (thousands), milliseconds, kernel milliseconds for the final
proof term and its size; it fails when the heartbeat count exceeds `budget` (G4 gates on
heartbeats; milliseconds are recorded, not gated).
-/

set_option autoImplicit false

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCPerfTest

opaque pt : BitVec 64 → Nat → Mem 64 → Prop

end FCPerfTest

meta section

namespace FCPerfTest

open Lean Meta Elab Command Term

partial def withPredsGo {α} (predTy : Expr) (n i : Nat) (acc : Array Expr)
    (k : Array Expr → TermElabM α) : TermElabM α := do
  if i ≥ n then k acc
  else
    withLocalDeclD (Name.mkSimple s!"P{i}") predTy fun p =>
      withPredsGo predTy n (i + 1) (acc.push p) k

def withPreds {α} (memTy : Expr) (n : Nat) (k : Array Expr → TermElabM α) : TermElabM α := do
  withPredsGo (← mkArrow memTy (mkSort .zero)) n 0 #[] k

def sepL (atoms : Array Expr) : MetaM Expr :=
  let rest := atoms.extract 1 atoms.size
  rest.foldlM (fun acc a => mkAppM ``Std.ExtHashMap.sep #[acc, a]) atoms[0]!

def measure (label : String) (hTy tgtTy : Expr) (budget : Nat) : TermElabM Unit := do
  withLocalDeclD `h hTy fun _ => do
    let g ← mkFreshExprSyntheticOpaqueMVar tgtTy
    let hb0 ← IO.getNumHeartbeats
    let t0 ← IO.monoNanosNow
    let residual ← FC.frameMeta [g.mvarId!] { check := false }
    let t1 ← IO.monoNanosNow
    let hb := (← IO.getNumHeartbeats) - hb0
    unless residual.isEmpty do throwError "{label}: residual goals"
    let pf ← instantiateMVars g
    if pf.hasMVar then
      let ms ← getMVars pf
      throwError "{label}: proof still has metavariables {ms.map mkMVar} \
        (level mvars: {pf.hasLevelMVar})"
    let env ← getEnv
    let lctx ← getLCtx
    let t2 ← IO.monoNanosNow
    match Lean.Kernel.check env lctx pf with
    | .error e => throwError "{label}: kernel rejected the proof: {e.toMessageData (← getOptions)}"
    | .ok _ => pure ()
    let t3 ← IO.monoNanosNow
    let size ← pf.numObjs
    let khb := hb / 1000
    let elabMs := (t1 - t0) / 1000000
    let kernMs := (t3 - t2) / 1000000
    logInfo m!"{label}: {khb}k heartbeats, {elabMs} ms elaboration, \
      {kernMs} ms kernel, {size} term objects"
    if khb > budget then throwError "{label}: {khb}k heartbeats exceed the budget {budget}k"

local syntax (name := fcPerfAcCmd) "#fc_perf_ac " num num : command

@[local command_elab fcPerfAcCmd] def elabFcPerfAc : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let n := stx[1].toNat
    let budget := stx[2].toNat
    let memTy := mkApp (mkConst ``Mem) (mkRawNatLit 64)
    withLocalDeclD `m memTy fun m => withPreds memTy n fun ps => do
      let hTy := mkApp (← sepL ps) m
      let tgtTy := mkApp (← sepL ps.reverse) m
      measure s!"AC n={n}" hTy tgtTy budget

local syntax (name := fcPerfAddrCmd) "#fc_perf_addr " num num : command

@[local command_elab fcPerfAddrCmd] def elabFcPerfAddr : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let n := stx[1].toNat
    let budget := stx[2].toNat
    let memTy := mkApp (mkConst ``Mem) (mkRawNatLit 64)
    let bv := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    withLocalDeclD `m memTy fun m => withLocalDeclD `a bv fun a => do
      let lit (k : Nat) : MetaM Expr := mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit k]
      let mut src := #[]
      let mut tgt := #[]
      for i in [0:n] do
        src := src.push (← mkAppM ``pt #[← mkAppM ``HAdd.hAdd #[a, ← lit (8 * i)], mkNatLit i])
        let a4 ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[a, ← lit (4 * i)], ← lit (4 * i)]
        tgt := tgt.push (← mkAppM ``pt #[a4, mkNatLit i])
      let hTy := mkApp (← sepL src) m
      let tgtTy := mkApp (← sepL tgt.reverse) m
      measure s!"addr n={n}" hTy tgtTy budget

-- Budgets: about twice the measured heartbeats (thousands) on 2026-11-28. AC re-baselined the same
-- day for hash-consing the root proof (`FC.share`, §13): n=40 went from 830k to 1558k heartbeats
-- (47 → 93 ms) for a proof 4× smaller (134k → 33k objects) and a faster kernel check (32 → 21 ms).
#fc_perf_ac 10 300
#fc_perf_ac 20 800
#fc_perf_ac 40 3000
#fc_perf_addr 10 4000
#fc_perf_addr 20 8000
#fc_perf_addr 40 20000

end FCPerfTest

end
