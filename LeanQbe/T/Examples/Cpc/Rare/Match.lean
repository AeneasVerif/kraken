/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Rom
import LeanQbe.T.Logic.PeelTactics
meta import LeanQbe.T.Logic.PeelTactics

/-!
# `Cpc.Rare.Match`: Pure Functional 17-Op `cpc_rare_vm` Executor & `rareVmExec_sound`

Implements the deterministic 17-opcode RARE bytecode VM (`rareVmExecStep` and equational
`rareVmExec`) matching Ruling 4's C0 `cpc_rare_vm` semantics, together with its full soundness
proofs (`<= std3`, `0` sorry, `0` warnings):

* **Machine State**: 32 term registers, 32 wildcard slots, 8 variadic list-slice registers,
  16 `u64` numeric registers, and a 16-deep cursor frame stack (`maxCursorDepth = 16`).
* **Entry Points**:
  - `rareVmExecStep`: general CPC RARE step (`concl`, `prems`, `hints`) over a `"CPCR"` ROM.
  - `rareVmExec`: equational rewrite `lhs => rhs` over a `"CPCR"` ROM (bridged to `rareVmExecStep`
    by `rareVmExecStep_eq_rareVmExec`).
* **Verified Soundness Theorems (`<= std3`)**:
  - `rareVmExecStep_sound`: `rareVmExecStep = true` yields a decoded well-formed `Rule` and
    `Subst` satisfying `PatMatch` on `concl` and `PatListMatch` on `prems`, plus all `guards`.
  - `rareVmExec_sound`: `rareVmExec = true` yields a substitution `subst` such that
    `patEval alg (subst.toSem evalNode) patLhs = some (evalNode lhs)` and
    `patEval alg (subst.toSem evalNode) patRhs = some (evalNode rhs)` for any compatible
    algebra/semantics `alg` (requiring zero DAG sharing assumptions!).
  - `rareVmExec_node_sound`: on any hash-consed `DagView`, `rareVmExec = true` yields `subst`
    with `patEvalNode dag bound subst patLhs = some lhs` and
    `patEvalNode dag bound subst patRhs = some rhs`.
  - `rareVmExec_rewrite_sound`: composes `rareVmExec_sound` with `RewriteRuleSound` to conclude
    `evalNode lhs = evalNode rhs`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Cpc.Rare

/-! ## 1. Write-Once Register File Helpers & Cursor-Stack Machine State -/

/-- Bind register `idx` (< `cap`) on first write, or check equality on subsequent accesses. -/
def bindOrCheck {α : Type} [BEq α] (cap : Nat) (rf : Nat → Option α)
    (idx : Nat) (val : α) : Option (Nat → Option α) :=
  if idx < cap then
    match rf idx with
    | none => some (fun k => if k == idx then some val else rf k)
    | some old => if old == val then some rf else none
  else none

/-- Bind or compare term register `r < 32`. -/
def Subst.bindTerm (σ : Subst) (r : Nat) (nodeId : Nat) : Option Subst :=
  match bindOrCheck maxTermRegs σ.terms r nodeId with
  | some terms' => some { σ with terms := terms' }
  | none => none

/-- Bind or compare wildcard slot `w < 32` (linear wildcards in `Rule.wf` always bind fresh). -/
def Subst.bindWild (σ : Subst) (w : Nat) (nodeId : Nat) : Option Subst :=
  match bindOrCheck maxWildSlots σ.wilds w nodeId with
  | some wilds' => some { σ with wilds := wilds' }
  | none => none

/-- Bind or compare variadic list register `l < 8`. -/
def Subst.bindList (σ : Subst) (l : Nat) (slice : List Nat) : Option Subst :=
  match bindOrCheck maxListRegs σ.lists l slice with
  | some lists' => some { σ with lists := lists' }
  | none => none

/-- Bind or compare `u64` numeric register `rn < 16` (requiring `val < 2^64`). -/
def Subst.bindNum (σ : Subst) (rn : Nat) (val : Nat) : Option Subst :=
  if val < u64Limit then
    match bindOrCheck maxNumRegs σ.nums rn val with
    | some nums' => some { σ with nums := nums' }
    | none => none
  else none

/-- One active ancestor frame on `cpc_rare_vm`'s 16-deep cursor stack. -/
structure CursorFrame where
  children : List Nat
  remItems : Nat
  allowList : Bool
  deriving DecidableEq, Inhabited

/-- Live execution state of `cpc_rare_vm`. -/
structure VmState where
  regs : Subst := {}
  stack : List CursorFrame := []

/-- Read-only per-step inputs to `cpc_rare_vm`. -/
structure VmEnv where
  concl : Nat
  prems : Array Nat
  hints : Array Nat

/-! ## 2. Cursor-Stack Operations & Flat `APPV` Child-Total Scanner -/

/-- Pop one DAG node from the active cursor frame (popping the frame when `remItems = 1`). -/
def popSingleCursor : List CursorFrame → Option (Nat × List CursorFrame)
  | [] => none
  | f :: fs =>
    match f.remItems, f.children with
    | 1, [c] => some (c, fs)
    | rem + 2, c :: cs =>
      some (c, { f with children := cs, remItems := rem + 1 } :: fs)
    | _, _ => none

/-- Pop `k` contiguous children from an active `APPV` cursor frame (`allowList = true`). -/
def popListCursor (k : Nat) : List CursorFrame → Option (List Nat × List CursorFrame)
  | [] => none
  | f :: fs =>
    if f.allowList && k ≤ f.children.length then
      let slice := f.children.take k
      let rest := f.children.drop k
      match f.remItems with
      | 0 => none
      | 1 => if rest.isEmpty then some (slice, fs) else none
      | rem + 2 =>
        some (slice, { f with children := rest, remItems := rem + 1 } :: fs)
    else none

/-- Flat 2-counter scan computing total child count across the `m` direct items of `APPV`. -/
def appvTotalScan (hints : Array Nat) : List Instr → Nat → Nat → Nat → Option Nat
  | _, 0, 0, acc => some acc
  | [], _ + 1, 0, _ => none
  | [], _, _ + 1, _ => none
  | ins :: rest, topRem + 1, 0, acc =>
    match ins with
    | .sort _ _ | .numv _ _ | .width _ _ | .gnum _ _ _ | .glit _ _ _ =>
      appvTotalScan hints rest (topRem + 1) 0 acc
    | .list l =>
      if h : l < hints.size then
        appvTotalScan hints rest topRem 0 (acc + hints[l])
      else none
    | .app _ n =>
      appvTotalScan hints rest topRem n (acc + 1)
    | .appv _ m _ =>
      appvTotalScan hints rest topRem m (acc + 1)
    | .var _ | .const _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ =>
      appvTotalScan hints rest topRem 0 (acc + 1)
    | .end_ | .concl | .prem _ => none
  | ins :: rest, topRem, skip + 1, acc =>
    match ins with
    | .sort _ _ | .numv _ _ | .width _ _ | .gnum _ _ _ | .glit _ _ _ =>
      appvTotalScan hints rest topRem (skip + 1) acc
    | .app _ n =>
      appvTotalScan hints rest topRem (skip + n) acc
    | .appv _ m _ =>
      appvTotalScan hints rest topRem (skip + m) acc
    | .list _ | .var _ | .const _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ =>
      appvTotalScan hints rest topRem skip acc
    | .end_ | .concl | .prem _ => none

/-- Extract the `total` children of `cur` under `APPV op m se` (nil / singleton-elim / spine). -/
def extractAppvChildren (dag : DagView) (op : UInt16) (se : Bool)
    (total : Nat) (cur : Nat) : Option (List Nat) :=
  if total == 0 then
    if dag.nodeIsNil op cur then some [] else none
  else if total == 1 && se then
    some [cur]
  else if (dag.nodeConst cur).isNone && dag.nodeOp cur == op &&
      (dag.nodeArgs cur).size == total then
    some (dag.nodeArgs cur).toList
  else none

/-! ## 3. Non-Recursive Single-Instruction Step (`execStep`) & Loop (`execInstrs`) -/

/-- Execute one guard/extraction instruction (`0x0C`..`0x10`) on `regs`. -/
def execGuardInstr (dag : DagView) (regs : Subst) (ins : Instr) : Option Subst :=
  match ins with
  | .sort r kind =>
    if r < maxTermRegs then
      match regs.terms r with
      | none => none
      | some t =>
        match kind with
        | .bool =>
          if dag.effectiveSort t == .bool && dag.nodeBitWidth t == 0 then some regs else none
        | .int =>
          if dag.effectiveSort t == .int && dag.nodeBitWidth t == 0 then some regs else none
        | .real =>
          if dag.effectiveSort t == .real && dag.nodeBitWidth t == 0 then some regs else none
        | .seq =>
          if dag.effectiveSort t == .seq && dag.nodeBitWidth t == 0 then some regs else none
        | .bv rw =>
          let w := dag.nodeBitWidth t
          if dag.effectiveSort t == .bv && 0 < w && w < u64Limit then
            regs.bindNum rw w
          else none
        | .same r2 =>
          if r2 < maxTermRegs then
            match regs.terms r2 with
            | some t2 =>
              if dag.effectiveSort t == dag.effectiveSort t2 &&
                  dag.nodeBitWidth t == dag.nodeBitWidth t2 &&
                  dag.nodeSortId t == dag.nodeSortId t2 then
                some regs
              else none
            | none => none
          else none
    else none
  | .numv rn r =>
    if r < maxTermRegs then
      match regs.terms r with
      | none => none
      | some t =>
        if (dag.nodeArgs t).size == 0 then
          match dag.nodeConst t with
          | some z =>
            if 0 ≤ z && z < (2 : Int) ^ 64 then regs.bindNum rn z.toNat else none
          | none => none
        else none
    else none
  | .width rn r =>
    if r < maxTermRegs then
      match regs.terms r with
      | none => none
      | some t =>
        let w := dag.nodeBitWidth t
        if 0 < w && w < u64Limit then regs.bindNum rn w else none
    else none
  | .gnum rel e1 e2 =>
    if exprWf e1 && exprWf e2 then
      match evalExpr regs.nums e1, evalExpr regs.nums e2 with
      | some v1, some v2 => if evalNumRel rel v1 v2 then some regs else none
      | _, _ => none
    else none
  | .glit pred r e =>
    if r < maxTermRegs && exprWf e then
      match regs.terms r with
      | none => none
      | some t =>
        if (dag.nodeArgs t).size == 0 then
          match dag.nodeConst t with
          | none => none
          | some z =>
            let w := dag.nodeBitWidth t
            if (w == 0 || (0 ≤ z && z < (2 : Int) ^ w)) &&
                evalLitPred regs.nums pred w z e then
              some regs
            else none
        else none
    else none
  | _ => none

/-- Non-recursive single-instruction state transition for `0x01`..`0x10` (`CONCL`..`GLIT`). -/
def execStep (dag : DagView) (env : VmEnv) (ins : Instr) (rest : List Instr)
    (st : VmState) : Option VmState :=
  match ins with
  | .end_ => none
  | .concl =>
    if st.stack.isEmpty then
      let f : CursorFrame := { children := [env.concl], remItems := 1, allowList := false }
      some { st with stack := [f] }
    else none
  | .prem k =>
    if st.stack.isEmpty then
      if hk : k < env.prems.size then
        let f : CursorFrame := { children := [env.prems[k]], remItems := 1, allowList := false }
        some { st with stack := [f] }
      else none
    else none
  | .var slot =>
    match popSingleCursor st.stack with
    | none => none
    | some (cur, stk') =>
      if slot < maxTermRegs then
        match st.regs.bindTerm slot cur with
        | some regs' => some { regs := regs', stack := stk' }
        | none => none
      else if wildSlotBias ≤ slot && slot < wildSlotBias + maxWildSlots then
        match st.regs.bindWild (slot - wildSlotBias) cur with
        | some regs' => some { regs := regs', stack := stk' }
        | none => none
      else none
  | .app op n =>
    match popSingleCursor st.stack with
    | none => none
    | some (cur, stk') =>
      if n < 256 && (dag.nodeConst cur).isNone &&
          dag.nodeOp cur == op && (dag.nodeArgs cur).size == n then
        if n == 0 then
          some { st with stack := stk' }
        else if stk'.length < maxCursorDepth then
          let f : CursorFrame :=
            { children := (dag.nodeArgs cur).toList, remItems := n, allowList := false }
          some { st with stack := f :: stk' }
        else none
      else none
  | .appv op m se =>
    match popSingleCursor st.stack with
    | none => none
    | some (cur, stk') =>
      if m < 128 then
        match appvTotalScan env.hints rest m 0 0 with
        | none => none
        | some total =>
          match extractAppvChildren dag op se total cur with
          | none => none
          | some children =>
            if m == 0 then
              if children.isEmpty then
                some { st with stack := stk' }
              else none
            else if stk'.length < maxCursorDepth then
              let f : CursorFrame :=
                { children := children, remItems := m, allowList := true }
              some { st with stack := f :: stk' }
            else none
      else none
  | .list l =>
    if hl : l < env.hints.size then
      match popListCursor env.hints[l] st.stack with
      | none => none
      | some (slice, stk') =>
        match st.regs.bindList l slice with
        | some regs' => some { regs := regs', stack := stk' }
        | none => none
    else none
  | .const c =>
    match popSingleCursor st.stack with
    | none => none
    | some (cur, stk') =>
      if (dag.nodeConst cur).isNone &&
          dag.nodeOp cur == c && (dag.nodeArgs cur).size == 0 then
        some { st with stack := stk' }
      else none
  | .num r =>
    match popSingleCursor st.stack with
    | none => none
    | some (cur, stk') =>
      if r < maxTermRegs && dag.nodeBitWidth cur == 0 &&
          (dag.nodeArgs cur).size == 0 && (dag.nodeConst cur).isSome then
        match st.regs.bindTerm r cur with
        | some regs' => some { regs := regs', stack := stk' }
        | none => none
      else none
  | .numx e =>
    match popSingleCursor st.stack with
    | none => none
    | some (cur, stk') =>
      if exprWf e && dag.nodeBitWidth cur == 0 && (dag.nodeArgs cur).size == 0 then
        match evalExpr st.regs.nums e with
        | some v =>
          if dag.nodeConst cur == some (Int.ofNat v) then
            some { st with stack := stk' }
          else none
        | none => none
      else none
  | .bvlit rv rw =>
    match popSingleCursor st.stack with
    | none => none
    | some (cur, stk') =>
      let w := dag.nodeBitWidth cur
      if rv < maxTermRegs && rw < maxNumRegs &&
          0 < w && w < u64Limit && (dag.nodeArgs cur).size == 0 then
        match dag.nodeConst cur with
        | some z =>
          if 0 ≤ z && z < (2 : Int) ^ w then
            match st.regs.bindTerm rv cur with
            | some regs1 =>
              match regs1.bindNum rw w with
              | some regs2 => some { regs := regs2, stack := stk' }
              | none => none
            | none => none
          else none
        | none => none
      else none
  | .bvx k e1 e2 =>
    match popSingleCursor st.stack with
    | none => none
    | some (cur, stk') =>
      if exprWf e1 && exprWf e2 && (dag.nodeArgs cur).size == 0 then
        match evalBvx st.regs.nums k e1 e2 with
        | some (w, z) =>
          if dag.nodeBitWidth cur == w && dag.nodeConst cur == some z then
            some { st with stack := stk' }
          else none
        | none => none
      else none
  | .sort _ _ | .numv _ _ | .width _ _ | .gnum _ _ _ | .glit _ _ _ =>
    match execGuardInstr dag st.regs ins with
    | some regs' => some { st with regs := regs' }
    | none => none

/-- Execute a 17-op `cpc_rare_vm` instruction stream, returning `some finalSubst` on `END`. -/
def execInstrs (dag : DagView) (env : VmEnv) : List Instr → VmState → Option Subst
  | [], _ => none
  | .end_ :: rest, st =>
    if rest.isEmpty && st.stack.isEmpty then some st.regs else none
  | ins :: rest, st =>
    match execStep dag env ins rest st with
    | some st' => execInstrs dag env rest st'
    | none => none

/-- Full general 17-op `cpc_rare_vm` step executor over a `"CPCR"` binary ROM. -/
def rareVmExecStep (dag : DagView) (rom : ByteArray) (ruleId : Nat)
    (concl : Nat) (prems : Array Nat := #[]) (hints : Array Nat := #[]) : Bool :=
  match romLookupEntry rom ruleId with
  | none => false
  | some (ent, ruleWords) =>
    if prems.size == ent.nPrem && hints.size == ent.nList then
      match decodeInstrsWords ruleWords with
      | none => false
      | some inss =>
        match decompileRuleInstrs inss with
        | none => false
        | some r =>
          if r.nPrem == ent.nPrem && r.nList == ent.nList then
            (execInstrs dag ⟨concl, prems, hints⟩ inss {}).isSome
          else false
    else false

/-- Equational rewrite (`lhs => rhs`) 17-op `cpc_rare_vm` executor over a `"CPCR"` binary ROM. -/
def rareVmExec (dag : DagView) (rom : ByteArray) (ruleId : Nat)
    (lhs rhs : Nat) (prems : Array Nat := #[]) (hints : Array Nat := #[])
    (eqOp : UInt16 := defaultEqOp) : Bool :=
  match romLookupEntry rom ruleId with
  | none => false
  | some (ent, ruleWords) =>
    if prems.size == ent.nPrem && hints.size == ent.nList then
      match decodeInstrsWords ruleWords with
      | none => false
      | some inss =>
        match decompileRuleInstrs inss with
        | none => false
        | some r =>
          if r.nPrem == ent.nPrem && r.nList == ent.nList then
            match inss with
            | .concl :: .app op 2 :: tail =>
              if op == eqOp then
                let f : CursorFrame :=
                  { children := [lhs, rhs], remItems := 2, allowList := false }
                (execInstrs dag ⟨0, prems, hints⟩ tail { regs := {}, stack := [f] }).isSome
              else false
            | _ => false
          else false
    else false

/-- Pointwise semantic `patEval` agreement over a list of premise `(Pat, TermId)` pairs. -/
def SemPremEval {V : Type} (alg : Algebra V) (σ : SemSubst V)
    (evalNode : Nat → V) : List Pat → List Nat → Prop
  | [], [] => True
  | p :: ps, pid :: pids =>
    patEval alg σ p = some (evalNode pid) ∧ SemPremEval alg σ evalNode ps pids
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- Expected child count of one direct `APPV` item under `hints`. -/
def appvItemLen (hints : Array Nat) : Pat → Option Nat
  | .list l => if h : l < hints.size then some hints[l] else none
  | .withGuard _ body => appvItemLen hints body
  | _ => some 1

/-- Expected total child count of a list of `APPV` items under `hints`. -/
def appvItemsTotal (hints : Array Nat) : List Pat → Option Nat
  | [] => some 0
  | it :: rest =>
    match appvItemLen hints it, appvItemsTotal hints rest with
    | some k, some tail => some (k + tail)
    | _, _ => none

end LeanQbe.T.Examples.Cpc.Rare

end

namespace LeanQbe.T.Examples.Cpc.Rare

/-! ## 4. Soundness Proofs (`rareVmExecStep_sound` & `rareVmExec_sound`, `<= std3`) -/

/-! ### 4.1 Write-Once Register Binding & Non-`END` Step Helper Lemmas -/

private theorem execInstrs_nonEnd {dag : DagView} {env : VmEnv} {ins : Instr}
    (hne : ins ≠ .end_) (rest : List Instr) (st : VmState) :
    execInstrs dag env (ins :: rest) st =
      match execStep dag env ins rest st with
      | some st' => execInstrs dag env rest st'
      | none => none := by
  cases ins <;> first | exact False.elim (hne rfl) | rfl

private theorem bindOrCheck_props {α : Type} [BEq α] [LawfulBEq α]
    {cap : Nat} {rf rf' : Nat → Option α} {idx : Nat} {val : α}
    (h : bindOrCheck cap rf idx val = some rf') :
    idx < cap ∧ rf' idx = some val ∧ (∀ k v, rf k = some v → rf' k = some v) := by
  dsimp only [bindOrCheck] at h
  by_cases hcap : idx < cap
  · simp only [hcap, ↓reduceIte] at h
    cases hcur : rf idx with
    | none =>
      rw [hcur] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨hcap, by simp only [beq_self_eq_true, ↓reduceIte], ?_⟩
      intro k v hk
      by_cases hki : (k == idx) = true
      · simp only [beq_iff_eq] at hki
        subst hki
        rw [hcur] at hk
        cases hk
      · dsimp only
        rw [ite_eq_right hki]; exact hk
    | some old =>
      rw [hcur] at h
      dsimp only at h
      by_cases heq : (old == val) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [beq_iff_eq] at heq
        subst heq
        exact ⟨hcap, hcur, fun _ _ hk => hk⟩
      · rw [ite_eq_right heq] at h; cases h
  · rw [ite_eq_right hcap] at h; cases h

private theorem bindTerm_props {σ σ' : Subst} {r nodeId : Nat}
    (h : σ.bindTerm r nodeId = some σ') :
    r < maxTermRegs ∧ σ'.terms r = some nodeId ∧ σ.Sub σ' := by
  dsimp only [Subst.bindTerm] at h
  cases hb : bindOrCheck maxTermRegs σ.terms r nodeId with
  | none => rw [hb] at h; cases h
  | some terms' =>
    rw [hb] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hcap, hget, hmono⟩ := bindOrCheck_props hb
    exact ⟨hcap, hget, hmono, fun _ _ hw => hw, fun _ _ hl => hl, fun _ _ hn => hn⟩

private theorem bindWild_props {σ σ' : Subst} {w nodeId : Nat}
    (h : σ.bindWild w nodeId = some σ') :
    w < maxWildSlots ∧ σ'.wilds w = some nodeId ∧ σ.Sub σ' := by
  dsimp only [Subst.bindWild] at h
  cases hb : bindOrCheck maxWildSlots σ.wilds w nodeId with
  | none => rw [hb] at h; cases h
  | some wilds' =>
    rw [hb] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hcap, hget, hmono⟩ := bindOrCheck_props hb
    exact ⟨hcap, hget, fun _ _ ht => ht, hmono, fun _ _ hl => hl, fun _ _ hn => hn⟩

private theorem bindList_props {σ σ' : Subst} {l : Nat} {slice : List Nat}
    (h : σ.bindList l slice = some σ') :
    l < maxListRegs ∧ σ'.lists l = some slice ∧ σ.Sub σ' := by
  dsimp only [Subst.bindList] at h
  cases hb : bindOrCheck maxListRegs σ.lists l slice with
  | none => rw [hb] at h; cases h
  | some lists' =>
    rw [hb] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hcap, hget, hmono⟩ := bindOrCheck_props hb
    exact ⟨hcap, hget, fun _ _ ht => ht, fun _ _ hw => hw, hmono, fun _ _ hn => hn⟩

private theorem bindNum_props {σ σ' : Subst} {rn val : Nat}
    (h : σ.bindNum rn val = some σ') :
    rn < maxNumRegs ∧ val < u64Limit ∧ σ'.nums rn = some val ∧ σ.Sub σ' := by
  dsimp only [Subst.bindNum] at h
  by_cases hlim : val < u64Limit
  · simp only [hlim, ↓reduceIte] at h
    cases hb : bindOrCheck maxNumRegs σ.nums rn val with
    | none => rw [hb] at h; cases h
    | some nums' =>
      rw [hb] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hcap, hget, hmono⟩ := bindOrCheck_props hb
      exact ⟨hcap, hlim, hget, fun _ _ ht => ht, fun _ _ hw => hw, fun _ _ hl => hl, hmono⟩
  · simp only [hlim, ↓reduceIte] at h
    cases h

/-! ### 4.2 Guard & `APPV` Total-Children Scanner Lemmas -/

private theorem execGuardInstr_compileGuard_sound {dag : DagView} {regs regs' : Subst}
    {g : Guard} (h : execGuardInstr dag regs (compileGuard g) = some regs') :
    regs.Sub regs' ∧ guardEval dag regs' g = true := by
  cases g with
  | sort r kind =>
    dsimp only [compileGuard, execGuardInstr] at h
    by_cases hr : r < maxTermRegs
    · simp only [hr, ↓reduceIte] at h
      cases ht : regs.terms r with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h
        dsimp only at h
        cases kind with
        | bool =>
          dsimp only at h
          by_cases hc : (dag.effectiveSort t == .bool && dag.nodeBitWidth t == 0) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact ⟨regs.sub_refl, by dsimp only [guardEval]; simp only [ht, hc]⟩
          · rw [ite_eq_right hc] at h; cases h
        | int =>
          dsimp only at h
          by_cases hc : (dag.effectiveSort t == .int && dag.nodeBitWidth t == 0) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact ⟨regs.sub_refl, by dsimp only [guardEval]; simp only [ht, hc]⟩
          · rw [ite_eq_right hc] at h; cases h
        | real =>
          dsimp only at h
          by_cases hc : (dag.effectiveSort t == .real && dag.nodeBitWidth t == 0) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact ⟨regs.sub_refl, by dsimp only [guardEval]; simp only [ht, hc]⟩
          · rw [ite_eq_right hc] at h; cases h
        | seq =>
          dsimp only at h
          by_cases hc : (dag.effectiveSort t == .seq && dag.nodeBitWidth t == 0) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact ⟨regs.sub_refl, by dsimp only [guardEval]; simp only [ht, hc]⟩
          · rw [ite_eq_right hc] at h; cases h
        | bv rw =>
          dsimp only at h
          by_cases hc :
              (dag.effectiveSort t == .bv &&
                decide (0 < dag.nodeBitWidth t) &&
                decide (dag.nodeBitWidth t < u64Limit)) = true
          · simp only [hc, ↓reduceIte] at h
            obtain ⟨_, _, hnum, hsub⟩ := bindNum_props h
            have ht' := hsub.1 r t ht
            simp only [Bool.and_eq_true] at hc
            refine ⟨hsub, ?_⟩
            dsimp only [guardEval]
            simp only [ht', hnum, hc.1.1, hc.1.2, hc.2, beq_self_eq_true, Bool.and_self]
          · rw [ite_eq_right hc] at h; cases h
        | same r2 =>
          dsimp only at h
          by_cases hr2 : r2 < maxTermRegs
          · simp only [hr2, ↓reduceIte] at h
            cases ht2 : regs.terms r2 with
            | none => rw [ht2] at h; cases h
            | some t2 =>
              rw [ht2] at h
              dsimp only at h
              by_cases hc :
                  (dag.effectiveSort t == dag.effectiveSort t2 &&
                    dag.nodeBitWidth t == dag.nodeBitWidth t2 &&
                    dag.nodeSortId t == dag.nodeSortId t2) = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at h
                subst h
                exact ⟨regs.sub_refl, by dsimp only [guardEval]; simp only [ht, ht2, hc]⟩
              · rw [ite_eq_right hc] at h; cases h
          · rw [ite_eq_right hr2] at h; cases h
    · rw [ite_eq_right hr] at h; cases h
  | numv rn r =>
    dsimp only [compileGuard, execGuardInstr] at h
    by_cases hr : r < maxTermRegs
    · simp only [hr, ↓reduceIte] at h
      cases ht : regs.terms r with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h
        dsimp only at h
        by_cases hsz : ((dag.nodeArgs t).size == 0) = true
        · simp only [hsz, ↓reduceIte] at h
          cases hc : dag.nodeConst t with
          | none => rw [hc] at h; cases h
          | some z =>
            rw [hc] at h
            dsimp only at h
            by_cases hz : (decide (0 ≤ z) && decide (z < (2 : Int) ^ 64)) = true
            · simp only [hz, ↓reduceIte] at h
              obtain ⟨_, hlim, hnum, hsub⟩ := bindNum_props h
              have ht' := hsub.1 r t ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
              refine ⟨hsub, ?_⟩
              dsimp only [guardEval]
              simp only [ht', hnum, hsz, hc, Bool.true_and, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq, Option.some.injEq]
              exact ⟨hlim, by simp only [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hz.1]⟩
            · rw [ite_eq_right hz] at h; cases h
        · rw [ite_eq_right hsz] at h; cases h
    · rw [ite_eq_right hr] at h; cases h
  | width rn r =>
    dsimp only [compileGuard, execGuardInstr] at h
    by_cases hr : r < maxTermRegs
    · simp only [hr, ↓reduceIte] at h
      cases ht : regs.terms r with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h
        dsimp only at h
        by_cases hw :
            (decide (0 < dag.nodeBitWidth t) && decide (dag.nodeBitWidth t < u64Limit)) = true
        · simp only [hw, ↓reduceIte] at h
          obtain ⟨_, _, hnum, hsub⟩ := bindNum_props h
          have ht' := hsub.1 r t ht
          simp only [Bool.and_eq_true] at hw
          refine ⟨hsub, ?_⟩
          dsimp only [guardEval]
          simp only [ht', hnum, hw.1, hw.2, beq_self_eq_true, Bool.and_self]
        · rw [ite_eq_right hw] at h; cases h
    · rw [ite_eq_right hr] at h; cases h
  | gnum rel e1 e2 =>
    dsimp only [compileGuard, execGuardInstr] at h
    by_cases hewf : (exprWf e1 && exprWf e2) = true
    · simp only [hewf, ↓reduceIte] at h
      cases h1 : evalExpr regs.nums e1 with
      | none => rw [h1] at h; cases h
      | some v1 =>
        rw [h1] at h
        cases h2 : evalExpr regs.nums e2 with
        | none => rw [h2] at h; cases h
        | some v2 =>
          rw [h2] at h
          dsimp only at h
          by_cases hrel : evalNumRel rel v1 v2 = true
          · simp only [hrel, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact ⟨regs.sub_refl, by dsimp only [guardEval]; simp only [h1, h2, hrel]⟩
          · rw [ite_eq_right hrel] at h; cases h
    · rw [ite_eq_right hewf] at h; cases h
  | glit pred r e =>
    dsimp only [compileGuard, execGuardInstr] at h
    by_cases hr : (decide (r < maxTermRegs) && exprWf e) = true
    · simp only [hr, ↓reduceIte] at h
      cases ht : regs.terms r with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h
        dsimp only at h
        by_cases hsz : ((dag.nodeArgs t).size == 0) = true
        · simp only [hsz, ↓reduceIte] at h
          cases hc : dag.nodeConst t with
          | none => rw [hc] at h; cases h
          | some z =>
            rw [hc] at h
            dsimp only at h
            by_cases hpred :
                ((dag.nodeBitWidth t == 0 ||
                    (decide (0 ≤ z) && decide (z < (2 : Int) ^ dag.nodeBitWidth t))) &&
                  evalLitPred regs.nums pred (dag.nodeBitWidth t) z e) = true
            · simp only [hpred, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true] at hpred
              exact ⟨regs.sub_refl,
                by dsimp only [guardEval]; simp only [ht, hsz, hc, hpred.1, hpred.2, Bool.and_self]⟩
            · rw [ite_eq_right hpred] at h; cases h
        · rw [ite_eq_right hsz] at h; cases h
    · rw [ite_eq_right hr] at h; cases h

private theorem extractAppvChildren_sound {dag : DagView} {op : UInt16} {se : Bool}
    {total cur : Nat} {children : List Nat}
    (h : extractAppvChildren dag op se total cur = some children) :
    children.length = total ∧ AppvDecomp dag op se cur children := by
  dsimp only [extractAppvChildren] at h
  by_cases h0 : (total == 0) = true
  · rw [ite_eq_left h0] at h
    simp only [beq_iff_eq] at h0
    subst h0
    by_cases hnil : dag.nodeIsNil op cur = true
    · rw [ite_eq_left hnil] at h
      cases h
      exact ⟨rfl, Or.inl ⟨rfl, hnil⟩⟩
    · rw [ite_eq_right hnil] at h; cases h
  · rw [ite_eq_right h0] at h
    by_cases h1 : (total == 1 && se) = true
    · rw [ite_eq_left h1] at h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨by rw [h1.1]; rfl, Or.inr (Or.inl ⟨rfl, h1.2⟩)⟩
    · rw [ite_eq_right h1] at h
      by_cases hsp :
          ((dag.nodeConst cur).isNone && dag.nodeOp cur == op &&
            (dag.nodeArgs cur).size == total) = true
      · rw [ite_eq_left hsp] at h
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hsp
        have hlen : (dag.nodeArgs cur).toList.length = total := by
          simp only [Array.length_toList, hsp.2]
        have hge : 2 ≤ total ∨ (total = 1 ∧ se = false) := by
          by_cases ht1 : total = 1
          · right
            refine ⟨ht1, ?_⟩
            cases se with
            | false => rfl
            | true => subst ht1; exact False.elim (h1 rfl)
          · left
            have hne0 : total ≠ 0 := by intro hz; subst hz; exact h0 rfl
            omega
        refine ⟨hlen, Or.inr (Or.inr ⟨?_, hsp.1.1, hsp.1.2, rfl⟩)⟩
        rw [hlen]
        exact hge
      · rw [ite_eq_right hsp] at h; cases h

private theorem appvTotalScan_skip_compilePat (hints : Array Nat) :
    ∀ (p : Pat) (tail : List Instr) (topRem skip acc : Nat),
      appvTotalScan hints (compilePat p ++ tail) topRem (skip + 1) acc =
        appvTotalScan hints tail topRem skip acc
  | .var _, _, topRem, _, _ => by cases topRem <;> rfl
  | .wild _, _, topRem, _, _ => by cases topRem <;> rfl
  | .list _, _, topRem, _, _ => by cases topRem <;> rfl
  | .const _, _, topRem, _, _ => by cases topRem <;> rfl
  | .num _, _, topRem, _, _ => by cases topRem <;> rfl
  | .numx _, _, topRem, _, _ => by cases topRem <;> rfl
  | .bvlit _ _, _, topRem, _, _ => by cases topRem <;> rfl
  | .bvx _ _ _, _, topRem, _, _ => by cases topRem <;> rfl
  | .withGuard g body, tail, topRem, skip, acc => by
    have ih := appvTotalScan_skip_compilePat hints body tail topRem skip acc
    cases g with
    | sort _ kind => cases kind <;> cases topRem <;> exact ih
    | _ => cases topRem <;> exact ih
  | .app op args, tail, topRem, skip, acc => by
    have hstep :
        appvTotalScan hints (compilePat (.app op args) ++ tail) topRem (skip + 1) acc =
          appvTotalScan hints (compilePat.compilePatList args ++ tail)
            topRem (skip + args.length) acc := by
      cases topRem <;> rfl
    rw [hstep]
    exact appvTotalScan_skip_list args tail topRem skip acc
  | .appv op se items, tail, topRem, skip, acc => by
    have hstep :
        appvTotalScan hints (compilePat (.appv op se items) ++ tail) topRem (skip + 1) acc =
          appvTotalScan hints (compilePat.compilePatList items ++ tail)
            topRem (skip + items.length) acc := by
      cases topRem <;> rfl
    rw [hstep]
    exact appvTotalScan_skip_list items tail topRem skip acc
where
  appvTotalScan_skip_list :
      ∀ (ps : List Pat) (tail : List Instr) (topRem skip acc : Nat),
        appvTotalScan hints (compilePat.compilePatList ps ++ tail) topRem (skip + ps.length) acc =
          appvTotalScan hints tail topRem skip acc
    | [], _, _, _, _ => rfl
    | p :: ps, tail, topRem, skip, acc => by
      dsimp only [compilePat.compilePatList]
      rw [List.append_assoc, List.length_cons]
      have hadd : skip + (ps.length + 1) = (skip + ps.length) + 1 := by omega
      rw [hadd,
        appvTotalScan_skip_compilePat hints p (compilePat.compilePatList ps ++ tail)
          topRem (skip + ps.length) acc,
        appvTotalScan_skip_list ps tail topRem skip acc]

private theorem appvTotalScan_top_item (hints : Array Nat) :
    ∀ (it : Pat) (tail : List Instr) (topRem acc : Nat),
      appvTotalScan hints (compilePat it ++ tail) (topRem + 1) 0 acc =
        match appvItemLen hints it with
        | some k => appvTotalScan hints tail topRem 0 (acc + k)
        | none => none
  | .var _, _, _, _ => rfl
  | .wild _, _, _, _ => rfl
  | .const _, _, _, _ => rfl
  | .num _, _, _, _ => rfl
  | .numx _, _, _, _ => rfl
  | .bvlit _ _, _, _, _ => rfl
  | .bvx _ _ _, _, _, _ => rfl
  | .list l, tail, topRem, acc => by
    dsimp only [compilePat, List.cons_append, List.nil_append, appvTotalScan, appvItemLen]
    by_cases hl : l < hints.size
    · simp only [hl, ↓reduceDIte]
    · simp only [hl, ↓reduceDIte]
  | .withGuard g body, tail, topRem, acc => by
    have ih := appvTotalScan_top_item hints body tail topRem acc
    cases g with
    | sort _ kind => cases kind <;> exact ih
    | _ => exact ih
  | .app op args, tail, topRem, acc => by
    dsimp only [compilePat, List.cons_append, appvTotalScan, appvItemLen]
    simpa only [Nat.zero_add] using
      appvTotalScan_skip_compilePat.appvTotalScan_skip_list hints args tail topRem 0 (acc + 1)
  | .appv op se items, tail, topRem, acc => by
    dsimp only [compilePat, List.cons_append, appvTotalScan, appvItemLen]
    simpa only [Nat.zero_add] using
      appvTotalScan_skip_compilePat.appvTotalScan_skip_list hints items tail topRem 0 (acc + 1)

private theorem appvTotalScan_compilePatList (hints : Array Nat) :
    ∀ (items : List Pat) (tail : List Instr) (acc : Nat),
      appvTotalScan hints (compilePat.compilePatList items ++ tail) items.length 0 acc =
        (appvItemsTotal hints items).map (fun tot => acc + tot)
  | [], tail, _ => by cases tail <;> rfl
  | it :: rest, tail, acc => by
    dsimp only [compilePat.compilePatList]
    rw [List.append_assoc]
    change appvTotalScan hints (compilePat it ++ (compilePat.compilePatList rest ++ tail))
        (rest.length + 1) 0 acc = _
    rw [appvTotalScan_top_item hints it (compilePat.compilePatList rest ++ tail) rest.length acc]
    dsimp only [appvItemsTotal]
    cases appvItemLen hints it with
    | none => rfl
    | some k =>
      dsimp only
      rw [appvTotalScan_compilePatList hints rest tail (acc + k)]
      cases appvItemsTotal hints rest with
      | none => rfl
      | some tot => simp only [Option.map_some, Nat.add_assoc]

private theorem appvItemLen_of_wfFalse (hints : Array Nat) :
    ∀ (p : Pat), p.wfIn false = true → appvItemLen hints p = some 1
  | .list _, h => by cases h
  | .withGuard _ body, h => by
    dsimp only [Pat.wfIn] at h
    simp only [Bool.and_eq_true] at h
    exact appvItemLen_of_wfFalse hints body h.2
  | .var _, _ | .wild _, _ | .const _, _ | .num _, _ | .numx _, _ | .bvlit _ _, _
  | .bvx _ _ _, _ | .app _ _, _ | .appv _ _ _, _ => rfl

private theorem wfIn_false_of_ne_list {p : Pat} (hne : ∀ l, p ≠ .list l)
    (hw : p.wfIn true = true) : p.wfIn false = true := by
  cases p with
  | list l => exact False.elim (hne l rfl)
  | _ => exact hw

private theorem appvItemsMatch_cons_nonList {dag : DagView} {σ : Subst} {p : Pat}
    {rest : List Pat} {c : Nat} {tail : List Nat}
    (hne : ∀ l, p ≠ .list l) (hp : PatMatch dag σ p c)
    (hrest : AppvItemsMatch dag σ rest tail) :
    AppvItemsMatch dag σ (p :: rest) (c :: tail) := by
  cases p with
  | list l => exact False.elim (hne l rfl)
  | _ => exact ⟨c, tail, rfl, hp, hrest⟩

/-! ### 4.3 Core Pattern & Instruction-Stream Soundness Induction -/

private theorem execInstrs_head_nonEnd {dag : DagView} {env : VmEnv} {ins : Instr}
    (hne : ins ≠ .end_) (mid tail : List Instr) (st : VmState) :
    execInstrs dag env ((ins :: mid) ++ tail) st =
      match execStep dag env ins (mid ++ tail) st with
      | some st' => execInstrs dag env (mid ++ tail) st'
      | none => none :=
  execInstrs_nonEnd hne (mid ++ tail) st

mutual
  private theorem execInstrs_compilePat_sound {dag : DagView} {env : VmEnv} :
      ∀ (p : Pat) (tail : List Instr) (st : VmState) (cur : Nat)
        (stkAfter : List CursorFrame) (finalRegs : Subst),
        p.wfIn false = true →
        popSingleCursor st.stack = some (cur, stkAfter) →
        execInstrs dag env (compilePat p ++ tail) st = some finalRegs →
        ∃ midRegs : Subst,
          st.regs.Sub midRegs ∧
          PatMatch dag midRegs p cur ∧
          execInstrs dag env tail { regs := midRegs, stack := stkAfter } = some finalRegs
    | .var r, tail, st, cur, stkAfter, finalRegs, hwf, hpop, hexec => by
      have hr : r < maxTermRegs := by dsimp only [Pat.wfIn] at hwf; exact of_decide_eq_true hwf
      dsimp only [compilePat] at hexec
      rw [execInstrs_head_nonEnd (by intro hc; cases hc) [] tail] at hexec
      dsimp only [execStep, List.nil_append] at hexec; simp only [hpop, hr, ↓reduceIte] at hexec
      peel1 hexec => midRegs hb
      obtain ⟨_, hget, hsub⟩ := bindTerm_props hb; exact ⟨midRegs, hsub, hget, hexec⟩
    | .wild w, tail, st, cur, stkAfter, finalRegs, hwf, hpop, hexec => by
      have hw : w < maxWildSlots := by dsimp only [Pat.wfIn] at hwf; exact of_decide_eq_true hwf
      have hnot : ¬ (wildSlotBias + w < maxTermRegs) := by
        dsimp only [wildSlotBias, maxTermRegs]; omega
      have hlo : wildSlotBias ≤ wildSlotBias + w := by omega
      have hhi : wildSlotBias + w < wildSlotBias + maxWildSlots := by omega
      have hsubIdx : wildSlotBias + w - wildSlotBias = w := by omega
      dsimp only [compilePat] at hexec
      rw [execInstrs_head_nonEnd (by intro hc; cases hc) [] tail] at hexec
      dsimp only [execStep, List.nil_append] at hexec
      simp only [hpop, hnot, ↓reduceIte, hlo, hhi, decide_true, Bool.and_self, hsubIdx] at hexec
      cases hb : st.regs.bindWild w cur with
      | none => rw [hb] at hexec; cases hexec
      | some midRegs =>
        rw [hb] at hexec
        obtain ⟨_, hget, hsub⟩ := bindWild_props hb; exact ⟨midRegs, hsub, hget, hexec⟩
    | .list _, _, _, _, _, _, hwf, _, _ => by cases hwf
    | .const c, tail, st, cur, stkAfter, finalRegs, _, hpop, hexec => by
      dsimp only [compilePat] at hexec
      rw [execInstrs_head_nonEnd (by intro hc; cases hc) [] tail] at hexec
      dsimp only [execStep, List.nil_append] at hexec; simp only [hpop] at hexec
      peel1 hexec => _ hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨st.regs, st.regs.sub_refl, ⟨hc.1.1, hc.1.2, hc.2⟩, hexec⟩
    | .num r, tail, st, cur, stkAfter, finalRegs, _, hpop, hexec => by
      dsimp only [compilePat] at hexec
      rw [execInstrs_head_nonEnd (by intro hc; cases hc) [] tail] at hexec
      dsimp only [execStep, List.nil_append] at hexec; simp only [hpop] at hexec
      peel1 hexec => _ hc; peel1 hexec => midRegs hb; obtain ⟨_, hget, hsub⟩ := bindTerm_props hb
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hc
      exact ⟨midRegs, hsub, ⟨hc.1.1.2, hc.1.2, hc.2, hget⟩, hexec⟩
    | .numx e, tail, st, cur, stkAfter, finalRegs, _, hpop, hexec => by
      dsimp only [compilePat] at hexec
      rw [execInstrs_head_nonEnd (by intro hc; cases hc) [] tail] at hexec
      dsimp only [execStep, List.nil_append] at hexec; simp only [hpop] at hexec
      peel1 hexec => _ hc; peel1 hexec => v he; peel1 hexec => _ hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc hv
      exact ⟨st.regs, st.regs.sub_refl, ⟨v, he, hc.1.2, hc.2, hv⟩, hexec⟩
    | .bvlit rv rw, tail, st, cur, stkAfter, finalRegs, _, hpop, hexec => by
      dsimp only [compilePat] at hexec
      rw [execInstrs_head_nonEnd (by intro hc; cases hc) [] tail] at hexec
      dsimp only [execStep, List.nil_append] at hexec; simp only [hpop] at hexec
      peel1 hexec => _ hc; peel1 hexec => z hconst; peel1 hexec => _ hz
      peel1 hexec => regs1 hb1; peel1 hexec => regs2 hb2
      obtain ⟨_, hterm1, hsub1⟩ := bindTerm_props hb1
      obtain ⟨_, _, hnum2, hsub2⟩ := bindNum_props hb2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc hz
      exact ⟨regs2, Subst.sub_trans hsub1 hsub2, ⟨dag.nodeBitWidth cur, z,
        hc.1.1.2, hc.1.2, hz.1, hz.2, rfl, hc.2, hconst, hsub2.1 rv cur hterm1, hnum2⟩, hexec⟩
    | .bvx k e1 e2, tail, st, cur, stkAfter, finalRegs, _, hpop, hexec => by
      dsimp only [compilePat] at hexec
      rw [execInstrs_head_nonEnd (by intro hc; cases hc) [] tail] at hexec
      dsimp only [execStep, List.nil_append] at hexec; simp only [hpop] at hexec
      peel1 hexec => _ hc; peel1 hexec => ⟨w, z⟩ he; peel1 hexec => _ hwz
      simp only [Bool.and_eq_true, beq_iff_eq] at hc hwz
      exact ⟨st.regs, st.regs.sub_refl, ⟨w, z, he, hwz.1, hc.2, hwz.2⟩, hexec⟩
    | .withGuard g body, tail, st, cur, stkAfter, finalRegs, hwf, hpop, hexec => by
      dsimp only [Pat.wfIn] at hwf; simp only [Bool.and_eq_true] at hwf
      have hneEnd : compileGuard g ≠ .end_ := by
        cases g with
        | sort _ kind => cases kind <;> intro hc <;> cases hc
        | _ => intro hc; cases hc
      have hguardStep : execStep dag env (compileGuard g) (compilePat body ++ tail) st =
          match execGuardInstr dag st.regs (compileGuard g) with
          | some regs' => some { st with regs := regs' } | none => none := by cases g <;> rfl
      dsimp only [compilePat, List.cons_append] at hexec
      rw [execInstrs_nonEnd hneEnd (compilePat body ++ tail) st, hguardStep] at hexec
      peel1 hexec => regs1 hg
      obtain ⟨hsub1, hgeval1⟩ := execGuardInstr_compileGuard_sound hg
      obtain ⟨midRegs, hsub2, hbody, hcont⟩ :=
        execInstrs_compilePat_sound body tail { st with regs := regs1 } cur stkAfter
          finalRegs hwf.2 hpop hexec
      exact ⟨midRegs, Subst.sub_trans hsub1 hsub2, ⟨guardEval_mono hsub2 hgeval1, hbody⟩, hcont⟩
    | .app op args, tail, st, cur, stkAfter, finalRegs, hwf, hpop, hexec => by
      dsimp only [Pat.wfIn] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [compilePat] at hexec
      rw [execInstrs_head_nonEnd (by intro hc; cases hc) _ tail] at hexec
      dsimp only [execStep] at hexec; simp only [hpop] at hexec; peel1 hexec => _ hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      cases args with
      | nil =>
        dsimp only [compilePat.compilePatList, List.nil_append] at hexec
        simp only [List.length_nil, beq_self_eq_true, ↓reduceIte] at hexec
        have hnil : (dag.nodeArgs cur).toList = [] :=
          Array.toList_eq_nil_iff.mpr (Array.eq_empty_of_size_eq_zero hc.2)
        exact ⟨st.regs, st.regs.sub_refl, ⟨hc.1.1.2, hc.1.2, by rw [hnil]; trivial⟩, hexec⟩
      | cons p0 ps =>
        simp only [List.length_cons, Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte] at hexec
        peel1 hexec => _ hdepth
        obtain ⟨midRegs, hsub, hlist, hcont⟩ :=
          execAppArgs_sound (p0 :: ps) (dag.nodeArgs cur).toList tail st.regs stkAfter
            finalRegs (List.cons_ne_nil p0 ps) hwf.2
            (by rw [Array.length_toList]; exact hc.2) hexec
        exact ⟨midRegs, hsub, ⟨hc.1.1.2, hc.1.2, hlist⟩, hcont⟩
    | .appv op se items, tail, st, cur, stkAfter, finalRegs, hwf, hpop, hexec => by
      dsimp only [Pat.wfIn] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hm : items.length < 128 := hwf.1
      dsimp only [compilePat] at hexec
      rw [execInstrs_head_nonEnd (by intro hc; cases hc) _ tail] at hexec
      dsimp only [execStep] at hexec; simp only [hpop, hm, ↓reduceIte] at hexec
      rw [appvTotalScan_compilePatList env.hints items tail 0] at hexec
      peel1 hexec => total htot; simp only [Nat.zero_add] at hexec
      peel1 hexec => children hextr
      obtain ⟨hchLen, hdecomp⟩ := extractAppvChildren_sound hextr
      cases items with
      | nil =>
        dsimp only [appvItemsTotal] at htot; cases htot
        obtain rfl : children = [] := List.eq_nil_of_length_eq_zero hchLen
        dsimp only [compilePat.compilePatList, List.nil_append] at hexec
        simp only [List.length_nil, beq_self_eq_true, List.isEmpty_nil, ↓reduceIte] at hexec
        exact ⟨st.regs, st.regs.sub_refl, ⟨[], hdecomp, rfl⟩, hexec⟩
      | cons it0 its =>
        simp only [List.length_cons, Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte] at hexec
        peel1 hexec => _ hdepth
        obtain ⟨midRegs, hsub, hitems, hcont⟩ :=
          execAppvItems_sound (it0 :: its) children tail st.regs stkAfter finalRegs
            (List.cons_ne_nil it0 its) hwf.2 (by rw [hchLen]; exact htot) hexec
        exact ⟨midRegs, hsub, ⟨children, hdecomp, hitems⟩, hcont⟩

  private theorem argsInWf_cons_eq {b : Bool} {p : Pat} {ps : List Pat}
      (h : Pat.wfIn.argsInWf b (p :: ps) = true) :
      p.wfIn b = true ∧ Pat.wfIn.argsInWf b ps = true := by
    dsimp only [Pat.wfIn.argsInWf] at h
    simp only [Bool.and_eq_true] at h
    exact h

  private theorem execAppArgs_sound {dag : DagView} {env : VmEnv} :
      ∀ (ps : List Pat) (cs : List Nat) (tail : List Instr) (regs0 : Subst)
        (stkAfter : List CursorFrame) (finalRegs : Subst),
        ps ≠ [] → Pat.wfIn.argsInWf false ps = true → cs.length = ps.length →
        execInstrs dag env (compilePat.compilePatList ps ++ tail)
          { regs := regs0,
            stack := { children := cs, remItems := ps.length, allowList := false } :: stkAfter } =
          some finalRegs →
        ∃ midRegs : Subst, regs0.Sub midRegs ∧ PatListMatch dag midRegs ps cs ∧
          execInstrs dag env tail { regs := midRegs, stack := stkAfter } = some finalRegs
    | [], _, _, _, _, _, hne, _, _, _ => (hne rfl).elim
    | [p], cs, tail, regs0, stkAfter, finalRegs, _, hwf, hlen, hexec => by
      rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> try (cases hlen; done)
      dsimp only [Pat.wfIn.argsInWf] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [compilePat.compilePatList] at hexec
      rw [List.append_nil] at hexec
      simp only [List.length_singleton] at hexec
      obtain ⟨midRegs, hsub, hp, hcont⟩ := execInstrs_compilePat_sound p tail
        { regs := regs0,
          stack := { children := [c], remItems := 1, allowList := false } :: stkAfter }
        c stkAfter finalRegs hwf.1 rfl hexec
      exact ⟨midRegs, hsub, ⟨hp, trivial⟩, hcont⟩
    | p :: p2 :: ps', cs, tail, regs0, stkAfter, finalRegs, _, hwf, hlen, hexec => by
      rcases cs with _ | ⟨c, _ | ⟨c2, csRest⟩⟩ <;> try (cases hlen; done)
      obtain ⟨hwf1, hwf2⟩ := argsInWf_cons_eq hwf
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only [compilePat.compilePatList] at hexec
      repeat rw [List.append_assoc] at hexec
      simp only [List.length_cons] at hexec
      let nextFrame : CursorFrame :=
        { children := c2 :: csRest, remItems := ps'.length + 1, allowList := false }
      obtain ⟨regs1, hsub1, hp1, hcont1⟩ := execInstrs_compilePat_sound p
        (compilePat p2 ++ (compilePat.compilePatList ps' ++ tail))
        { regs := regs0,
          stack := { children := c :: c2 :: csRest, remItems := ps'.length + 2,
                     allowList := false } :: stkAfter }
        c (nextFrame :: stkAfter) finalRegs hwf1 rfl hexec
      have hcont1' :
          execInstrs dag env (compilePat.compilePatList (p2 :: ps') ++ tail)
            { regs := regs1, stack := nextFrame :: stkAfter } = some finalRegs := by
        dsimp only [compilePat.compilePatList]
        rw [List.append_assoc]
        exact hcont1
      obtain ⟨midRegs, hsub2, htailMatch, hcont2⟩ := execAppArgs_sound (p2 :: ps') (c2 :: csRest)
        tail regs1 stkAfter finalRegs (List.cons_ne_nil p2 ps') hwf2
        (by simp only [List.length_cons, hlen]) hcont1'
      exact ⟨midRegs, Subst.sub_trans hsub1 hsub2,
        ⟨PatMatch.mono hsub2 p c hp1, htailMatch⟩, hcont2⟩

  private theorem appvItemsTotal_singleton_eq {hints : Array Nat} {it : Pat} {tot : Nat}
      (h : appvItemsTotal hints [it] = some tot) : appvItemLen hints it = some tot := by
    dsimp only [appvItemsTotal] at h
    cases h1 : appvItemLen hints it with
    | none => rw [h1] at h; cases h
    | some k => rw [h1] at h; cases h; rfl

  private theorem appvItemsTotal_cons_eq {hints : Array Nat} {it : Pat} {rest : List Pat}
      {tot : Nat} (h : appvItemsTotal hints (it :: rest) = some tot) :
      ∃ k remLen, appvItemLen hints it = some k ∧
        appvItemsTotal hints rest = some remLen ∧ k + remLen = tot := by
    dsimp only [appvItemsTotal] at h
    cases h1 : appvItemLen hints it with
    | none => rw [h1] at h; cases h
    | some k =>
      cases h2 : appvItemsTotal hints rest with
      | none => rw [h1, h2] at h; cases h
      | some r => rw [h1, h2] at h; cases h; exact ⟨k, r, rfl, rfl, rfl⟩

  private theorem execAppvItems_sound {dag : DagView} {env : VmEnv} :
      ∀ (items : List Pat) (cs : List Nat) (tail : List Instr) (regs0 : Subst)
        (stkAfter : List CursorFrame) (finalRegs : Subst),
        items ≠ [] → Pat.wfIn.argsInWf true items = true →
        appvItemsTotal env.hints items = some cs.length →
        execInstrs dag env (compilePat.compilePatList items ++ tail)
          { regs := regs0,
            stack := { children := cs, remItems := items.length, allowList := true } :: stkAfter } =
          some finalRegs →
        ∃ midRegs : Subst, regs0.Sub midRegs ∧ AppvItemsMatch dag midRegs items cs ∧
          execInstrs dag env tail { regs := midRegs, stack := stkAfter } = some finalRegs
    | [], _, _, _, _, _, hne, _, _, _ => (hne rfl).elim
    | [it], cs, tail, regs0, stkAfter, finalRegs, _, hwf, htot, hexec => by
      dsimp only [Pat.wfIn.argsInWf] at hwf; simp only [Bool.and_eq_true] at hwf
      have hlenIt := appvItemsTotal_singleton_eq htot
      by_cases hlist : ∃ l, it = .list l
      · rcases hlist with ⟨l, rfl⟩; dsimp only [appvItemLen] at hlenIt
        peel1 hlenIt => _ hl; simp only [Option.some.injEq] at hlenIt
        have hkLe : env.hints[l] ≤ cs.length := by omega
        have hkGe : cs.length ≤ env.hints[l] := by omega
        have hdropNil : (cs.drop env.hints[l]).isEmpty = true := by
          simp only [List.drop_eq_nil_of_le hkGe, List.isEmpty_nil]
        have htakeAll : cs.take env.hints[l] = cs := List.take_of_length_le hkGe
        dsimp only [compilePat.compilePatList, compilePat, List.cons_append, List.nil_append]
          at hexec
        rw [execInstrs_nonEnd (by intro hc; cases hc) tail] at hexec
        dsimp only [execStep, popListCursor] at hexec
        simp only [hl, ↓reduceDIte, List.length_singleton, Bool.true_and, hkLe,
          decide_true, ↓reduceIte, hdropNil, htakeAll] at hexec
        peel1 hexec => midRegs hb; obtain ⟨_, hget, hsub⟩ := bindList_props hb
        exact ⟨midRegs, hsub, ⟨cs, [], (List.append_nil cs).symm, hget, rfl⟩, hexec⟩
      · have hne : ∀ l, it ≠ .list l := fun l h => hlist ⟨l, h⟩
        have hwfFalse : it.wfIn false = true := wfIn_false_of_ne_list hne hwf.1
        rw [appvItemLen_of_wfFalse env.hints it hwfFalse, Option.some.injEq] at hlenIt
        have hcs1 : cs.length = 1 := by omega
        rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> try (cases hcs1; done)
        dsimp only [compilePat.compilePatList] at hexec
        rw [List.append_nil] at hexec
        simp only [List.length_singleton] at hexec
        obtain ⟨midRegs, hsub, hp, hcont⟩ := execInstrs_compilePat_sound it tail
          { regs := regs0,
            stack := { children := [c], remItems := 1, allowList := true } :: stkAfter }
          c stkAfter finalRegs hwfFalse rfl hexec
        exact ⟨midRegs, hsub, appvItemsMatch_cons_nonList hne hp rfl, hcont⟩
    | it :: it2 :: its', cs, tail, regs0, stkAfter, finalRegs, _, hwf, htot, hexec => by
      obtain ⟨hwf1, hwf2⟩ := argsInWf_cons_eq hwf
      obtain ⟨k, remLen, hlenIt, hremTot, htotEq⟩ := appvItemsTotal_cons_eq htot
      by_cases hlist : ∃ l, it = .list l
      · rcases hlist with ⟨l, rfl⟩; dsimp only [appvItemLen] at hlenIt
        peel1 hlenIt => _ hl; simp only [Option.some.injEq] at hlenIt
        have hkLe : env.hints[l] ≤ cs.length := by omega
        let slice := cs.take env.hints[l]; let restCs := cs.drop env.hints[l]
        have hsplit : cs = slice ++ restCs := (List.take_append_drop env.hints[l] cs).symm
        have hrestLen : restCs.length = remLen := by
          dsimp only [restCs]; simp only [List.length_drop]; omega
        let nextFrame : CursorFrame :=
          { children := restCs, remItems := its'.length + 1, allowList := true }
        dsimp only [compilePat.compilePatList, compilePat, List.cons_append, List.nil_append]
          at hexec
        repeat rw [List.append_assoc] at hexec
        rw [execInstrs_nonEnd (by intro hc; cases hc)] at hexec
        dsimp only [execStep, popListCursor] at hexec
        simp only [hl, ↓reduceDIte, List.length_cons, Bool.true_and, hkLe,
          decide_true, ↓reduceIte] at hexec
        peel1 hexec => regs1 hb
        have hexec' : execInstrs dag env (compilePat.compilePatList (it2 :: its') ++ tail)
            { regs := regs1, stack := nextFrame :: stkAfter } = some finalRegs := by
          dsimp only [compilePat.compilePatList]
          rw [List.append_assoc]
          exact hexec
        obtain ⟨_, hget1, hsub1⟩ := bindList_props hb
        obtain ⟨midRegs, hsub2, hrestMatch, hcont⟩ := execAppvItems_sound (it2 :: its') restCs
          tail regs1 stkAfter finalRegs (List.cons_ne_nil it2 its') hwf2
          (by rw [hrestLen]; exact hremTot) hexec'
        exact ⟨midRegs, Subst.sub_trans hsub1 hsub2,
          ⟨slice, restCs, hsplit, hsub2.2.2.1 l slice hget1, hrestMatch⟩, hcont⟩
      · have hne : ∀ l, it ≠ .list l := fun l h => hlist ⟨l, h⟩
        have hwfFalse : it.wfIn false = true := wfIn_false_of_ne_list hne hwf1
        rw [appvItemLen_of_wfFalse env.hints it hwfFalse, Option.some.injEq] at hlenIt
        have hkSum : 1 + remLen = cs.length := by omega
        rcases cs with _ | ⟨c, restCs⟩; · simp only [List.length_nil] at hkSum; omega
        simp only [List.length_cons] at hkSum
        have hrestLen : restCs.length = remLen := by omega
        let nextFrame : CursorFrame :=
          { children := restCs, remItems := its'.length + 1, allowList := true }
        dsimp only [compilePat.compilePatList] at hexec
        repeat rw [List.append_assoc] at hexec
        simp only [List.length_cons] at hexec
        obtain ⟨regs1, hsub1, hp1, hcont1⟩ := execInstrs_compilePat_sound it
          (compilePat it2 ++ (compilePat.compilePatList its' ++ tail))
          { regs := regs0,
            stack := { children := c :: restCs, remItems := its'.length + 2,
                       allowList := true } :: stkAfter }
          c (nextFrame :: stkAfter) finalRegs hwfFalse rfl hexec
        have hcont1' : execInstrs dag env (compilePat.compilePatList (it2 :: its') ++ tail)
            { regs := regs1, stack := nextFrame :: stkAfter } = some finalRegs := by
          dsimp only [compilePat.compilePatList]
          rw [List.append_assoc]
          exact hcont1
        obtain ⟨midRegs, hsub2, hrestMatch, hcont2⟩ := execAppvItems_sound (it2 :: its') restCs
          tail regs1 stkAfter finalRegs (List.cons_ne_nil it2 its') hwf2
          (by rw [hrestLen]; exact hremTot) hcont1'
        exact ⟨midRegs, Subst.sub_trans hsub1 hsub2,
          appvItemsMatch_cons_nonList hne (PatMatch.mono hsub2 it c hp1) hrestMatch, hcont2⟩
end

/-! ### 4.4 Premise Sections, Trailing Guards & Main `rareVmExec*_sound` Theorems -/

private theorem execGuardsEnd_sound {dag : DagView} {env : VmEnv} :
    ∀ (gs : List Guard) (regs0 finalRegs : Subst),
      execInstrs dag env (gs.map compileGuard ++ [.end_]) { regs := regs0, stack := [] } =
        some finalRegs →
      regs0.Sub finalRegs ∧ (∀ g ∈ gs, guardEval dag finalRegs g = true)
  | [], regs0, finalRegs, hexec => by
    rw [List.map_nil, List.nil_append] at hexec
    dsimp only [execInstrs] at hexec
    simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte, Option.some.injEq] at hexec
    subst hexec
    exact ⟨regs0.sub_refl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | g :: gs, regs0, finalRegs, hexec => by
    have hneEnd : compileGuard g ≠ .end_ := by
      cases g with
      | sort _ kind => cases kind <;> intro hc <;> cases hc
      | _ => intro hc; cases hc
    have hguardStep :
        execStep dag env (compileGuard g) (gs.map compileGuard ++ [.end_])
          { regs := regs0, stack := [] } =
          match execGuardInstr dag regs0 (compileGuard g) with
          | some regs1 => some { regs := regs1, stack := [] }
          | none => none := by
      cases g <;> rfl
    simp only [List.map_cons, List.cons_append] at hexec
    rw [execInstrs_nonEnd (dag := dag) (env := env) hneEnd
      (gs.map compileGuard ++ [Instr.end_]) { regs := regs0, stack := [] }, hguardStep] at hexec
    cases hg : execGuardInstr dag regs0 (compileGuard g) with
    | none => rw [hg] at hexec; cases hexec
    | some regs1 =>
      rw [hg] at hexec
      dsimp only at hexec
      obtain ⟨hsub1, hge1⟩ := execGuardInstr_compileGuard_sound hg
      obtain ⟨hsub2, hgs⟩ := execGuardsEnd_sound gs regs1 finalRegs hexec
      refine ⟨Subst.sub_trans hsub1 hsub2, ?_⟩
      intro g' hgMem
      rcases List.mem_cons.mp hgMem with rfl | htail
      · exact guardEval_mono hsub2 hge1
      · exact hgs g' htail

private theorem execPrems_sound {dag : DagView} {env : VmEnv} :
    ∀ (ps : List Pat) (idx : Nat) (gs : List Guard) (regs0 finalRegs : Subst),
      ps.all Pat.wf = true →
      idx + ps.length = env.prems.size →
      execInstrs dag env (compilePrems idx ps ++ (gs.map compileGuard ++ [.end_]))
        { regs := regs0, stack := [] } = some finalRegs →
      regs0.Sub finalRegs ∧
      PatListMatch dag finalRegs ps (env.prems.toList.drop idx) ∧
      (∀ g ∈ gs, guardEval dag finalRegs g = true)
  | [], idx, gs, regs0, finalRegs, _, hsz, hexec => by
    simp only [List.length_nil, Nat.add_zero] at hsz
    dsimp only [compilePrems, List.nil_append] at hexec
    obtain ⟨hsub, hgs⟩ := execGuardsEnd_sound gs regs0 finalRegs hexec
    have hdrop : env.prems.toList.drop idx = [] := by
      apply List.drop_eq_nil_of_le
      simp only [Array.length_toList, hsz, Nat.le_refl]
    rw [hdrop]
    exact ⟨hsub, trivial, hgs⟩
  | p :: ps, idx, gs, regs0, finalRegs, hwf, hsz, hexec => by
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    simp only [List.length_cons] at hsz
    have hidx : idx < env.prems.size := by omega
    dsimp only [compilePrems, List.cons_append] at hexec
    rw [List.append_assoc] at hexec
    rw [execInstrs_nonEnd (by intro hc; cases hc)] at hexec
    dsimp only [execStep] at hexec
    simp only [List.isEmpty_nil, ↓reduceIte, hidx, ↓reduceDIte] at hexec
    let pFrame : CursorFrame :=
      { children := [env.prems[idx]], remItems := 1, allowList := false }
    have hpop : popSingleCursor [pFrame] = some (env.prems[idx], []) := rfl
    obtain ⟨regs1, hsub1, hp1, hcont1⟩ :=
      execInstrs_compilePat_sound p
        (compilePrems (idx + 1) ps ++ (gs.map compileGuard ++ [.end_]))
        { regs := regs0, stack := [pFrame] } env.prems[idx] [] finalRegs hwf.1 hpop hexec
    obtain ⟨hsub2, htail, hgs⟩ :=
      execPrems_sound ps (idx + 1) gs regs1 finalRegs hwf.2 (by omega) hcont1
    have hdropCons :
        env.prems.toList.drop idx = env.prems[idx] :: env.prems.toList.drop (idx + 1) := by
      have h1 := List.drop_eq_getElem_cons (l := env.prems.toList) (i := idx)
        (by rw [Array.length_toList]; exact hidx)
      simp only [Array.getElem_toList] at h1
      exact h1
    rw [hdropCons]
    exact ⟨Subst.sub_trans hsub1 hsub2,
      ⟨PatMatch.mono hsub2 p env.prems[idx] hp1, htail⟩, hgs⟩

private theorem concl_ne_compileGuard (g : Guard) :
    Instr.concl ≠ compileGuard g := by
  cases g with
  | sort _ kind => cases kind <;> intro hc <;> cases hc
  | _ => intro hc; cases hc

mutual
  private theorem concl_not_mem_compilePat :
      ∀ (p : Pat), Instr.concl ∉ compilePat p
    | .var _ | .wild _ | .list _ | .const _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ => by
      dsimp only [compilePat]
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm
    | .withGuard g body => by
      dsimp only [compilePat]
      intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · exact concl_ne_compileGuard g h1
      · exact concl_not_mem_compilePat body h2
    | .app _ args => by
      dsimp only [compilePat]
      intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · cases h1
      · exact concl_not_mem_compilePatList args h2
    | .appv _ _ items => by
      dsimp only [compilePat]
      intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · cases h1
      · exact concl_not_mem_compilePatList items h2

  private theorem concl_not_mem_compilePatList :
      ∀ (ps : List Pat), Instr.concl ∉ compilePat.compilePatList ps
    | [] => by dsimp only [compilePat.compilePatList]; exact List.not_mem_nil
    | p :: ps => by
      dsimp only [compilePat.compilePatList]
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact concl_not_mem_compilePat p h1
      · exact concl_not_mem_compilePatList ps h2
end

private theorem concl_not_mem_compilePrems :
    ∀ (idx : Nat) (ps : List Pat), Instr.concl ∉ compilePrems idx ps
  | _, [] => by dsimp only [compilePrems]; exact List.not_mem_nil
  | idx, p :: ps => by
    dsimp only [compilePrems]
    intro hm
    rcases List.mem_cons.mp hm with h1 | hm2
    · cases h1
    · rcases List.mem_append.mp hm2 with h2 | h3
      · exact concl_not_mem_compilePat p h2
      · exact concl_not_mem_compilePrems (idx + 1) ps h3

private theorem concl_not_mem_map_compileGuard :
    ∀ (gs : List Guard), Instr.concl ∉ gs.map compileGuard
  | [] => by dsimp only [List.map]; exact List.not_mem_nil
  | g :: gs => by
    dsimp only [List.map]
    intro hm
    rcases List.mem_cons.mp hm with h1 | h2
    · exact concl_ne_compileGuard g h1
    · exact concl_not_mem_map_compileGuard gs h2

private theorem execStep_concl_irrel {dag : DagView} {c1 c2 : Nat}
    {prems hints : Array Nat} {ins : Instr} (hne : ins ≠ .concl)
    (rest : List Instr) (st : VmState) :
    execStep dag ⟨c1, prems, hints⟩ ins rest st =
      execStep dag ⟨c2, prems, hints⟩ ins rest st := by
  cases ins with
  | concl => exact False.elim (hne rfl)
  | _ => rfl

private theorem execInstrs_concl_irrel {dag : DagView} {c1 c2 : Nat}
    {prems hints : Array Nat} :
    ∀ (code : List Instr) (st : VmState),
      Instr.concl ∉ code →
      execInstrs dag ⟨c1, prems, hints⟩ code st =
        execInstrs dag ⟨c2, prems, hints⟩ code st
  | [], _, _ => rfl
  | .end_ :: _, _, _ => rfl
  | ins :: rest, st, hnot => by
    have hneConcl : ins ≠ .concl := fun h => hnot (h ▸ List.mem_cons_self)
    have hrest : Instr.concl ∉ rest := fun h => hnot (List.mem_cons_of_mem ins h)
    by_cases hEnd : ins = .end_
    · subst hEnd
      rfl
    · rw [execInstrs_nonEnd hEnd rest st, execInstrs_nonEnd hEnd rest st,
          execStep_concl_irrel hneConcl rest st]
      cases execStep dag ⟨c2, prems, hints⟩ ins rest st with
      | none => rfl
      | some st' => exact execInstrs_concl_irrel rest st' hrest

/-- Equivalence between `rareVmExecStep` on an equality DAG node `concl = eqOp(lhs, rhs)` and
`rareVmExec` directly on `(lhs, rhs)`. -/
public theorem rareVmExecStep_eq_rareVmExec (dag : DagView) (rom : ByteArray) (ruleId : Nat)
    (concl lhs rhs : Nat) (prems hints : Array Nat) (eqOp : UInt16)
    (hnc : (dag.nodeConst concl).isNone = true)
    (hop : dag.nodeOp concl = eqOp)
    (hargs : dag.nodeArgs concl = #[lhs, rhs])
    (hrule : ∃ l r ps gs,
      decodeRomRule rom ruleId = some { concl := .app eqOp [l, r], prems := ps, guards := gs }) :
    rareVmExecStep dag rom ruleId concl prems hints =
      rareVmExec dag rom ruleId lhs rhs prems hints eqOp := by
  rcases hrule with ⟨patL, patR, ps, gs, hdec⟩
  dsimp only [decodeRomRule] at hdec
  dsimp only [rareVmExecStep, rareVmExec]
  cases hlook : romLookupEntry rom ruleId with
  | none => rfl
  | some pr =>
    rcases pr with ⟨ent, ruleWords⟩
    rw [hlook] at hdec
    dsimp only at hdec ⊢
    by_cases hsz : (prems.size == ent.nPrem && hints.size == ent.nList) = true
    · simp only [hsz, ↓reduceIte]
      cases hdw : decodeInstrsWords ruleWords with
      | none => rfl
      | some inss =>
        rw [hdw] at hdec
        dsimp only at hdec ⊢
        cases hdr : decompileRuleInstrs inss with
        | none => rfl
        | some r =>
          rw [hdr] at hdec
          dsimp only at hdec ⊢
          by_cases hmeta : (r.nPrem == ent.nPrem && r.nList == ent.nList) = true
          · simp only [hmeta, ↓reduceIte, Option.some.injEq] at hdec ⊢
            subst hdec
            obtain ⟨hcomp, _⟩ := compileRuleInstrs_of_decompileRuleInstrs hdr
            rw [← hcomp]
            have hszArgs : (dag.nodeArgs concl).size = 2 := by rw [hargs]; rfl
            have hlistArgs : (dag.nodeArgs concl).toList = [lhs, rhs] := by rw [hargs]
            let tail :=
              compilePat patL ++
                (compilePat patR ++ (compilePrems 0 ps ++ (gs.map compileGuard ++ [.end_])))
            have hnotMem : Instr.concl ∉ tail := by
              dsimp only [tail]
              simp only [List.mem_append, not_or]
              exact ⟨concl_not_mem_compilePat patL, concl_not_mem_compilePat patR,
                concl_not_mem_compilePrems 0 ps, concl_not_mem_map_compileGuard gs,
                fun h => nomatch h⟩
            dsimp only [compileRuleInstrs, compilePat, compilePat.compilePatList,
              List.cons_append, List.nil_append]
            simp only [List.length_cons, List.length_nil, List.nil_append, List.append_assoc,
              beq_self_eq_true, ↓reduceIte]
            rw [execInstrs_nonEnd (by intro hc; cases hc)]
            dsimp only [execStep]
            simp only [List.isEmpty_nil, ↓reduceIte]
            rw [execInstrs_nonEnd (by intro hc; cases hc)]
            dsimp only [execStep, popSingleCursor, maxCursorDepth]
            simp only [hnc, hop, hszArgs, hlistArgs, beq_self_eq_true]
            have hcond :
                (if (decide (0 + 1 + 1 < 256) && true && true && true) = true then
                  if (0 + 1 + 1 == 0) = true then some ({} : VmState)
                  else if ([] : List CursorFrame).length < 16 then
                    some { stack :=
                      [{ children := [lhs, rhs], remItems := 2, allowList := false }] }
                  else none
                else none) =
                some { stack := [{ children := [lhs, rhs], remItems := 2, allowList := false }] } :=
              rfl
            rw [hcond]
            dsimp only
            rw [execInstrs_concl_irrel (c1 := concl) (c2 := 0) tail _ hnotMem]
          · rw [ite_eq_right hmeta, ite_eq_right hmeta]
    · rw [ite_eq_right hsz, ite_eq_right hsz]

/-- Main general 17-op step soundness theorem (`<= std3`): whenever `rareVmExecStep = true`, the
ROM entry decodes to a well-formed `Rule` and there exists a concrete `Subst` matching `concl`,
all cited `prems`, and all side-condition `guards`. -/
public theorem rareVmExecStep_sound {dag : DagView} {rom : ByteArray} {ruleId concl : Nat}
    {prems hints : Array Nat}
    (hexec : rareVmExecStep dag rom ruleId concl prems hints = true) :
    ∃ (r : Rule) (subst : Subst),
      decodeRomRule rom ruleId = some r ∧
      r.wf = true ∧
      PatMatch dag subst r.concl concl ∧
      PatListMatch dag subst r.prems prems.toList ∧
      (∀ g ∈ r.guards, guardEval dag subst g = true) := by
  dsimp only [rareVmExecStep] at hexec
  cases hlook : romLookupEntry rom ruleId with
  | none => rw [hlook] at hexec; cases hexec
  | some pr =>
    rcases pr with ⟨ent, ruleWords⟩
    rw [hlook] at hexec
    dsimp only at hexec
    by_cases hsz : (prems.size == ent.nPrem && hints.size == ent.nList) = true
    · simp only [hsz, ↓reduceIte] at hexec
      cases hdw : decodeInstrsWords ruleWords with
      | none => rw [hdw] at hexec; cases hexec
      | some inss =>
        rw [hdw] at hexec
        dsimp only at hexec
        cases hdr : decompileRuleInstrs inss with
        | none => rw [hdr] at hexec; cases hexec
        | some r =>
          rw [hdr] at hexec
          dsimp only at hexec
          by_cases hmeta : (r.nPrem == ent.nPrem && r.nList == ent.nList) = true
          · simp only [hmeta, ↓reduceIte, Option.isSome_iff_exists] at hexec
            rcases hexec with ⟨finalRegs, hrun⟩
            obtain ⟨hcomp, hwf⟩ := compileRuleInstrs_of_decompileRuleInstrs hdr
            rw [← hcomp] at hrun
            have hwf0 := hwf
            dsimp only [Rule.wf] at hwf0
            simp only [Bool.and_eq_true] at hwf0
            rcases hwf0 with ⟨⟨⟨⟨⟨⟨hconclWf, _⟩, hpremsWf⟩, _⟩, _⟩, _⟩, _⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hsz hmeta
            have hpremLen : r.prems.length = prems.size := by
              dsimp only [Rule.nPrem] at hmeta
              omega
            dsimp only [compileRuleInstrs, List.cons_append] at hrun
            rw [List.append_assoc] at hrun
            rw [execInstrs_nonEnd (by intro hc; cases hc)] at hrun
            dsimp only [execStep] at hrun
            simp only [List.isEmpty_nil, ↓reduceIte] at hrun
            let cFrame : CursorFrame :=
              { children := [concl], remItems := 1, allowList := false }
            have hpop : popSingleCursor [cFrame] = some (concl, []) := rfl
            obtain ⟨regs1, _, hconclMatch1, hcont1⟩ :=
              execInstrs_compilePat_sound r.concl
                (compilePrems 0 r.prems ++ (r.guards.map compileGuard ++ [.end_]))
                { regs := {}, stack := [cFrame] } concl [] finalRegs hconclWf hpop hrun
            obtain ⟨hsub2, hpremsMatch, hguardsHold⟩ :=
              execPrems_sound r.prems 0 r.guards regs1 finalRegs hpremsWf
                (by rw [Nat.zero_add]; exact hpremLen) hcont1
            have hdecRom : decodeRomRule rom ruleId = some r := by
              dsimp only [decodeRomRule]
              rw [hlook]; dsimp only
              rw [hdw]; dsimp only
              rw [hdr]; dsimp only
              rw [hmeta.1, hmeta.2]
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
            exact ⟨r, finalRegs, hdecRom, hwf,
              PatMatch.mono hsub2 r.concl concl hconclMatch1,
              by rw [List.drop_zero] at hpremsMatch; exact hpremsMatch, hguardsHold⟩
          · rw [ite_eq_right hmeta] at hexec; cases hexec
    · rw [ite_eq_right hsz] at hexec; cases hexec

/-- Concrete DAG-level soundness of equational `rareVmExec` (`<= std3`). -/
public theorem rareVmExec_match_sound {dag : DagView} {rom : ByteArray} {ruleId lhs rhs : Nat}
    {prems hints : Array Nat} {eqOp : UInt16}
    (hexec : rareVmExec dag rom ruleId lhs rhs prems hints eqOp = true) :
    ∃ (patLhs patRhs : Pat) (premsPat : List Pat) (guards : List Guard) (subst : Subst),
      decodeRomRule rom ruleId =
        some { concl := .app eqOp [patLhs, patRhs], prems := premsPat, guards := guards } ∧
      PatMatch dag subst patLhs lhs ∧
      PatMatch dag subst patRhs rhs ∧
      PatListMatch dag subst premsPat prems.toList ∧
      (∀ g ∈ guards, guardEval dag subst g = true) := by
  dsimp only [rareVmExec] at hexec
  cases hlook : romLookupEntry rom ruleId with
  | none => rw [hlook] at hexec; cases hexec
  | some pr =>
    rcases pr with ⟨ent, ruleWords⟩
    rw [hlook] at hexec
    dsimp only at hexec
    by_cases hsz : (prems.size == ent.nPrem && hints.size == ent.nList) = true
    · simp only [hsz, ↓reduceIte] at hexec
      cases hdw : decodeInstrsWords ruleWords with
      | none => rw [hdw] at hexec; cases hexec
      | some inss =>
        rw [hdw] at hexec
        dsimp only at hexec
        cases hdr : decompileRuleInstrs inss with
        | none => rw [hdr] at hexec; cases hexec
        | some r =>
          rw [hdr] at hexec
          dsimp only at hexec
          by_cases hmeta : (r.nPrem == ent.nPrem && r.nList == ent.nList) = true
          · simp only [hmeta, ↓reduceIte] at hexec
            obtain ⟨hcomp, hwf⟩ := compileRuleInstrs_of_decompileRuleInstrs hdr
            have hwf0 := hwf
            dsimp only [Rule.wf] at hwf0
            simp only [Bool.and_eq_true] at hwf0
            rcases hwf0 with ⟨⟨⟨⟨⟨⟨hconclWf, _⟩, hpremsWf⟩, _⟩, _⟩, _⟩, _⟩
            rw [← hcomp] at hexec
            dsimp only [compileRuleInstrs] at hexec
            cases hconclShape : r.concl with
            | var _ | wild _ | appv _ _ _ | list _ | const _ | num _ | numx _
            | bvlit _ _ | bvx _ _ _ =>
              rw [hconclShape] at hexec
              dsimp only [compilePat] at hexec
              cases hexec
            | withGuard g _ =>
              rw [hconclShape] at hexec
              cases g with
              | sort _ kind =>
                cases kind <;> (dsimp only [compilePat, compileGuard] at hexec; cases hexec)
              | _ => dsimp only [compilePat, compileGuard] at hexec; cases hexec
            | app op args =>
              rw [hconclShape] at hconclWf hexec
              cases args with
              | nil => dsimp only [compilePat] at hexec; cases hexec
              | cons patLhs args1 =>
                cases args1 with
                | nil => dsimp only [compilePat] at hexec; cases hexec
                | cons patRhs args2 =>
                  cases args2 with
                  | cons _ _ => dsimp only [compilePat] at hexec; cases hexec
                  | nil =>
                    dsimp only [compilePat, compilePat.compilePatList,
                      List.cons_append, List.nil_append] at hexec
                    simp only [List.length_cons, List.length_nil, List.append_assoc] at hexec
                    by_cases hop : (op == eqOp) = true
                    · simp only [hop, ↓reduceIte, Option.isSome_iff_exists] at hexec
                      simp only [beq_iff_eq] at hop
                      subst hop
                      rcases hexec with ⟨finalRegs, hrun⟩
                      dsimp only [Pat.wf, Pat.wfIn, Pat.wfIn.argsInWf] at hconclWf
                      simp only [Bool.and_eq_true] at hconclWf
                      rcases hconclWf with ⟨_, hLhsWf, hRhsWf, _⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hsz hmeta
                      have hpremLen : r.prems.length = prems.size := by
                        dsimp only [Rule.nPrem] at hmeta
                        omega
                      let f2 : CursorFrame :=
                        { children := [lhs, rhs], remItems := 2, allowList := false }
                      let f1 : CursorFrame :=
                        { children := [rhs], remItems := 1, allowList := false }
                      have hpop1 : popSingleCursor [f2] = some (lhs, [f1]) := rfl
                      obtain ⟨regs1, _, hLhs1, hcont1⟩ :=
                        execInstrs_compilePat_sound patLhs
                          (compilePat patRhs ++
                            (compilePrems 0 r.prems ++ (r.guards.map compileGuard ++ [.end_])))
                          { regs := {}, stack := [f2] } lhs [f1] finalRegs hLhsWf hpop1 hrun
                      have hpop2 : popSingleCursor [f1] = some (rhs, []) := rfl
                      obtain ⟨regs2, hsub2, hRhs2, hcont2⟩ :=
                        execInstrs_compilePat_sound patRhs
                          (compilePrems 0 r.prems ++ (r.guards.map compileGuard ++ [.end_]))
                          { regs := regs1, stack := [f1] } rhs [] finalRegs hRhsWf hpop2 hcont1
                      obtain ⟨hsub3, hpremsMatch, hguardsHold⟩ :=
                        execPrems_sound r.prems 0 r.guards regs2 finalRegs hpremsWf
                          (by rw [Nat.zero_add]; exact hpremLen) hcont2
                      have hdecRom :
                          decodeRomRule rom ruleId =
                            some { concl := .app op [patLhs, patRhs],
                                   prems := r.prems, guards := r.guards } := by
                        dsimp only [decodeRomRule]
                        have hrEq : r = { concl := .app op [patLhs, patRhs],
                                          prems := r.prems, guards := r.guards } := by
                          cases r
                          dsimp only at hconclShape ⊢
                          rw [hconclShape]
                        rw [← hrEq, hlook]; dsimp only
                        rw [hdw]; dsimp only
                        rw [hdr]; dsimp only
                        rw [hmeta.1, hmeta.2]
                        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                      exact ⟨patLhs, patRhs, r.prems, r.guards, finalRegs, hdecRom,
                        PatMatch.mono (Subst.sub_trans hsub2 hsub3) patLhs lhs hLhs1,
                        PatMatch.mono hsub3 patRhs rhs hRhs2,
                        by rw [List.drop_zero] at hpremsMatch; exact hpremsMatch, hguardsHold⟩
                    · rw [ite_eq_right hop] at hexec; cases hexec
          · rw [ite_eq_right hmeta] at hexec; cases hexec
    · rw [ite_eq_right hsz] at hexec; cases hexec

private theorem patListMatch_semPremEval {V : Type} {alg : Algebra V} {dag : DagView}
    {evalNode : Nat → V} (hcomp : alg.Compatible dag evalNode) {σ : Subst} :
    ∀ (ps : List Pat) (pids : List Nat),
      PatListMatch dag σ ps pids →
      SemPremEval alg (σ.toSem evalNode) evalNode ps pids ∧
      (∀ p ∈ ps, patGuardsEval dag σ p = true)
  | [], [], _ => ⟨trivial, fun _ h => False.elim (List.not_mem_nil h)⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | p :: ps, pid :: pids, ⟨hp, hps⟩ => by
    obtain ⟨hsemTail, hguardsTail⟩ := patListMatch_semPremEval hcomp ps pids hps
    refine ⟨⟨PatMatch.patEval_eq hcomp p pid hp, hsemTail⟩, ?_⟩
    intro q hqMem
    rcases List.mem_cons.mp hqMem with rfl | htail
    · exact PatMatch.patGuardsEval_eq_true q pid hp
    · exact hguardsTail q htail

/-- Functional `patEval` soundness of `rareVmExec` (`<= std3`): over ANY `alg : Algebra V`
compatible with `dag` (requiring zero DAG sharing assumptions), `rareVmExec = true` implies
`∃ subst, patEval alg subst patLhs = some (evalNode lhs)` and
`patEval alg subst patRhs = some (evalNode rhs)`. -/
public theorem rareVmExec_sound {V : Type} {alg : Algebra V} {dag : DagView}
    {evalNode : Nat → V} (hcomp : alg.Compatible dag evalNode)
    {rom : ByteArray} {ruleId lhs rhs : Nat} {prems hints : Array Nat} {eqOp : UInt16}
    (hexec : rareVmExec dag rom ruleId lhs rhs prems hints eqOp = true) :
    ∃ (patLhs patRhs : Pat) (premsPat : List Pat) (guards : List Guard) (subst : Subst),
      decodeRomRule rom ruleId =
        some { concl := .app eqOp [patLhs, patRhs], prems := premsPat, guards := guards } ∧
      patEval alg (subst.toSem evalNode) patLhs = some (evalNode lhs) ∧
      patEval alg (subst.toSem evalNode) patRhs = some (evalNode rhs) ∧
      SemPremEval alg (subst.toSem evalNode) evalNode premsPat prems.toList ∧
      (∀ g ∈ guards, guardEval dag subst g = true) ∧
      patGuardsEval dag subst patLhs = true ∧
      patGuardsEval dag subst patRhs = true ∧
      (∀ p ∈ premsPat, patGuardsEval dag subst p = true) := by
  obtain ⟨patLhs, patRhs, premsPat, guards, subst, hdec, hL, hR, hP, hG⟩ :=
    rareVmExec_match_sound hexec
  obtain ⟨hPeval, hPguards⟩ := patListMatch_semPremEval hcomp premsPat prems.toList hP
  exact ⟨patLhs, patRhs, premsPat, guards, subst, hdec,
    PatMatch.patEval_eq hcomp patLhs lhs hL,
    PatMatch.patEval_eq hcomp patRhs rhs hR,
    hPeval, hG,
    PatMatch.patGuardsEval_eq_true patLhs lhs hL,
    PatMatch.patGuardsEval_eq_true patRhs rhs hR,
    hPguards⟩

/-- Direct node-ID `patEvalNode` soundness of `rareVmExec` (`<= std3`): on any hash-consed
`DagView` (`dag.HashConsedOn bound`), `rareVmExec = true` implies
`∃ subst, patEvalNode dag bound subst patLhs = some lhs` and
`patEvalNode dag bound subst patRhs = some rhs`. -/
public theorem rareVmExec_node_sound {dag : DagView} {bound : Nat}
    (hhc : dag.HashConsedOn bound)
    {rom : ByteArray} {ruleId lhs rhs : Nat} {prems hints : Array Nat} {eqOp : UInt16}
    (hlhs : lhs < bound) (hrhs : rhs < bound)
    (hexec : rareVmExec dag rom ruleId lhs rhs prems hints eqOp = true) :
    ∃ (patLhs patRhs : Pat) (premsPat : List Pat) (guards : List Guard) (subst : Subst),
      decodeRomRule rom ruleId =
        some { concl := .app eqOp [patLhs, patRhs], prems := premsPat, guards := guards } ∧
      patEvalNode dag bound subst patLhs = some lhs ∧
      patEvalNode dag bound subst patRhs = some rhs := by
  obtain ⟨patLhs, patRhs, premsPat, guards, subst, hdec, hL, hR, _, _⟩ :=
    rareVmExec_match_sound hexec
  exact ⟨patLhs, patRhs, premsPat, guards, subst, hdec,
    PatMatch.patEvalNode_eq hhc patLhs lhs hL hlhs,
    PatMatch.patEvalNode_eq hhc patRhs rhs hR hrhs⟩

private theorem semPremEval_imp_holds {V : Type} {alg : Algebra V} {Holds : V → Prop}
    {σ : SemSubst V} {evalNode : Nat → V} :
    ∀ (ps : List Pat) (pids : List Nat),
      SemPremEval alg σ evalNode ps pids →
      (∀ pid ∈ pids, Holds (evalNode pid)) →
      ∀ p ∈ ps, ∀ vp, patEval alg σ p = some vp → Holds vp
  | [], [], _, _, _, hpMem, _, _ => False.elim (List.not_mem_nil hpMem)
  | [], _ :: _, h, _, _, _, _, _ => False.elim h
  | _ :: _, [], h, _, _, _, _, _ => False.elim h
  | p :: ps, pid :: pids, ⟨heq, hrest⟩, hpids, q, hqMem, vp, hvp => by
    rcases List.mem_cons.mp hqMem with rfl | htail
    · rw [heq] at hvp
      injection hvp with hveq
      rw [← hveq]
      exact hpids pid (.head _)
    · exact semPremEval_imp_holds ps pids hrest (fun x hx => hpids x (.tail _ hx)) q htail vp hvp

/-- End-to-end semantic rewrite soundness (`<= std3`): composing `rareVmExec_sound` with
`RewriteRuleSound` proves `evalNode lhs = evalNode rhs`. -/
public theorem rareVmExec_rewrite_sound {V : Type} {alg : Algebra V} {Holds : V → Prop}
    {dag : DagView} {evalNode : Nat → V} (hcomp : alg.Compatible dag evalNode)
    {rom : ByteArray} {ruleId lhs rhs : Nat} {prems hints : Array Nat} {eqOp : UInt16}
    {rw : RewriteRule}
    (hdecEq : decodeRomRule rom ruleId = some (rw.toRule eqOp))
    (hsound : RewriteRuleSound alg Holds rw)
    (hpremsHold : ∀ pid ∈ prems.toList, Holds (evalNode pid))
    (hexec : rareVmExec dag rom ruleId lhs rhs prems hints eqOp = true) :
    evalNode lhs = evalNode rhs := by
  obtain ⟨patLhs, patRhs, premsPat, guards, subst, hdec, hL, hR, hPeval, hG, hGL, hGR, hGP⟩ :=
    rareVmExec_sound hcomp hexec
  rw [hdecEq] at hdec
  dsimp only [RewriteRule.toRule] at hdec
  simp only [Option.some.injEq] at hdec
  have h1 : patLhs = rw.lhs ∧ patRhs = rw.rhs ∧ premsPat = rw.prems ∧ guards = rw.guards := by
    injection hdec with hc hp hg
    injection hc with _ hargs
    injection hargs with hl hr'
    injection hr' with hr _
    exact ⟨hl.symm, hr.symm, hp.symm, hg.symm⟩
  rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
  exact hsound dag evalNode subst hcomp hG hGL hGR hGP
    (semPremEval_imp_holds rw.prems prems.toList hPeval hpremsHold)
    (evalNode lhs) (evalNode rhs) hL hR

end LeanQbe.T.Examples.Cpc.Rare
