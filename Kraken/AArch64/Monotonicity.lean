module

public import Kraken.AArch64.LabelSet
public import Kraken.AArch64.Semantics
meta import Lean.Elab.Tactic

open Kraken (Labels)

local syntax (name := unfoldOp) "unfold_op" ("at" ident)? : tactic

private meta def reduceMatchHead (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let some e' ← Lean.Meta.unfoldDefinition? e | return e
  let e'' := (← Lean.Meta.unfoldDefinition? e').getD e'
  Lean.Meta.withConfig (fun c => { c with beta := true, zeta := false, iota := true })
    (Lean.Meta.whnfCore e'')

@[local tactic unfoldOp]
private meta def evalUnfoldOp : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (α, lhs, rhs) := (← g.getType).eq? | throwError "expected equality"
    let fvarOpt ← if stx[1].isNone then pure none
      else pure (some (← Lean.Elab.Tactic.getFVarId stx[1][1]))
    let newTgt := Lean.mkApp3 (Lean.mkConst ``Eq [← Lean.Meta.getLevel α]) α
      (← reduceMatchHead lhs) (← reduceMatchHead rhs)
    let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newTgt (← g.getTag)
    g.assign m
    let mut g' := m.mvarId!
    if let some fvarId := fvarOpt then
      let ty ← fvarId.getType
      if let .forallE n1 t1 (.forallE n2 t2 body bi2) bi1 := ty then
        let args := t2.getAppArgs
        if args.size == 5 then
          let ul' ← reduceMatchHead args[3]!
          let t2' := Lean.mkAppN t2.getAppFn (args.set! 3 ul')
          let ty' := Lean.Expr.forallE n1 t1 (.forallE n2 t2' body bi2) bi1
          g' ← g'.replaceLocalDeclDefEq fvarId ty'
    Lean.Elab.Tactic.replaceMainGoal [g']

variable {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
include hL

theorem ConstExpr.interp!_mono (e : ConstExpr) (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) : @ConstExpr.interp! L₁ e p = @ConstExpr.interp! L₂ e p := by
  induction e with
  | label l => exact Labels.label!_mono hL (hb l List.mem_cons_self)
  | add e1 e2 ih1 ih2 =>
    unfold_op
    rw [ih1 fun l hl => hb l (List.mem_append_left _ hl),
        ih2 fun l hl => hb l (List.mem_append_right _ hl)]
  | sub e1 e2 ih1 ih2 =>
    unfold_op
    rw [ih1 fun l hl => hb l (List.mem_append_left _ hl),
        ih2 fun l hl => hb l (List.mem_append_right _ hl)]
  | pg_hi21 e ih | lo12 e ih =>
    unfold_op
    rw [ih hb]
  | _ => rfl

theorem ConstExpr.evalBranchTarget_mono (e : ConstExpr)
    (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) :
    @ConstExpr.evalBranchTarget L₁ e p = @ConstExpr.evalBranchTarget L₂ e p := by
  cases e with
  | int64 => rfl
  | _ =>
    unfold_op
    rw [ConstExpr.interp!_mono hL _ hb]

theorem ExtOrImmReg.interp_mono {w : RegWidth} (expr : ExtOrImmReg)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : Reg64s) (p : Std.Rco Int64) :
    @ExtOrImmReg.interp L₁ w expr s p = @ExtOrImmReg.interp L₂ w expr s p := by
  cases expr with
  | ext => rfl
  | imm i =>
    unfold_op
    rw [ConstExpr.interp!_mono hL i.imm hb]

theorem AddrExpr.eval_mono (mem : AddrExpr) (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) :
    @AddrExpr.eval L₁ mem s p = @AddrExpr.eval L₂ mem s p := by
  rcases mem with ⟨base, off⟩
  cases off with
  | reg => rfl
  | imm i =>
    unfold_op
    dsimp (config := { zeta := false }) only
    rw [ConstExpr.interp!_mono hL i.imm hb]

theorem AddrExpr.interpLoad_mono {w : MemWidth} (mem : AddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @AddrExpr.interpLoad L₁ w mem s p ret = @AddrExpr.interpLoad L₂ w mem s p ret := by
  unfold_op
  rw [AddrExpr.eval_mono hL mem hb]

theorem AddrExpr.interpStore_mono {w : MemWidth} (mem : AddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) :
    @AddrExpr.interpStore L₁ w mem s p val next = @AddrExpr.interpStore L₂ w mem s p val next := by
  unfold_op
  rw [AddrExpr.eval_mono hL mem hb]

theorem UnscaledAddrExpr.eval_mono (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64) :
    @UnscaledAddrExpr.eval L₁ mem s p = @UnscaledAddrExpr.eval L₂ mem s p := by
  unfold_op
  rw [ConstExpr.interp!_mono hL mem.imm hb]

theorem UnscaledAddrExpr.interpLoad_mono {w : MemWidth} (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @UnscaledAddrExpr.interpLoad L₁ w mem s p ret = @UnscaledAddrExpr.interpLoad L₂ w mem s p ret := by
  unfold_op
  rw [UnscaledAddrExpr.eval_mono hL mem hb]

theorem UnscaledAddrExpr.interpStore_mono {w : MemWidth} (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) :
    @UnscaledAddrExpr.interpStore L₁ w mem s p val next =
      @UnscaledAddrExpr.interpStore L₂ w mem s p val next := by
  unfold_op
  rw [UnscaledAddrExpr.eval_mono hL mem hb]

theorem Literal.interpLoad_mono {w : MemWidth} (expr : Literal)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @Literal.interpLoad L₁ w expr s p ret = @Literal.interpLoad L₂ w expr s p ret := by
  cases expr with
  | addr a =>
    unfold_op
    rw [Labels.label!_mono hL (hb a.label List.mem_cons_self)]
  | pool e =>
    unfold_op
    rw [ConstExpr.interp!_mono hL e.expr hb]

theorem AddrOrLit.interpLoad_mono {w : MemWidth} (expr : AddrOrLit)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @AddrOrLit.interpLoad L₁ w expr s p ret = @AddrOrLit.interpLoad L₂ w expr s p ret := by
  cases expr with
  | addr a => exact AddrExpr.interpLoad_mono hL a hb s p ret
  | lit l => exact Literal.interpLoad_mono hL l hb s p ret

theorem Operation.interp_mono {w : RegWidth} (i : Operation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ w i p s next jmp = @Operation.interp L₂ w i p s next jmp := by
  cases i with
  | LDR _ src | LDRSW _ src =>
    unfold_op at hb; exact AddrOrLit.interpLoad_mono hL src hb s p _
  | STR _ dst | STRB _ dst | STRH _ dst =>
    unfold_op at hb; exact AddrExpr.interpStore_mono hL dst hb s p _ _
  | LDRB _ src | LDRSB _ src | LDRH _ src | LDRSH _ src =>
    unfold_op at hb; exact AddrExpr.interpLoad_mono hL src hb s p _
  | LDUR _ src | LDURB _ src | LDURSB _ src | LDURH _ src | LDURSH _ src | LDURSW _ src =>
    unfold_op at hb; exact UnscaledAddrExpr.interpLoad_mono hL src hb s p _
  | STUR _ dst | STURB _ dst | STURH _ dst =>
    unfold_op at hb; exact UnscaledAddrExpr.interpStore_mono hL dst hb s p _ _
  | ADR _ target | ADRP _ target =>
    unfold_op at hb
    cases target <;>
      first | rfl | (have h := ConstExpr.interp!_mono hL _ hb p; rw [h])
  | _ =>
    first
    | rfl
    | (unfold_op at hb
       simp (config := { zeta := false }) (disch := exact hb) only
         [ConstExpr.interp!_mono hL, ConstExpr.evalBranchTarget_mono hL,
          ExtOrImmReg.interp_mono hL, AddrExpr.eval_mono hL])

theorem Instr.interp_mono (i : Instr) (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Instr.interp L₁ i s p next jmp = @Instr.interp L₂ i s p next jmp := by
  exact congrArg (Kraken.Effects.require_exec_access p)
    (funext fun _ => Operation.interp_mono hL i.operation hb p s next jmp)

theorem Directive.interp_mono (d : Directive) (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L₁ d s p next jmp = @Directive.interp L₂ d s p next jmp := by
  cases d with
  | instr i => exact Instr.interp_mono hL i hb s p next jmp
  | word n _ => cases n <;> rfl
  | _ => rfl

public
theorem Directives.interp_mono (ds : List (Kraken.Sized Directive))
    (hb : ∀ c ∈ ds, ∀ l ∈ c.directive.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects) :
    @Directives.interp L₁ ds s pc ret = @Directives.interp L₂ ds s pc ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    let pc' := pc + Int64.ofNat c.size
    have hd := Directive.interp_mono hL c.directive (hb c List.mem_cons_self) s
      ⟨pc, pc'⟩ (fun s' => @Directives.interp L₁ ds s' pc' ret) ret
    have htl : (fun s' => @Directives.interp L₁ ds s' pc' ret) =
        (fun s' => @Directives.interp L₂ ds s' pc' ret) :=
      funext fun s' => ih (fun c' hc' => hb c' (List.mem_cons_of_mem _ hc')) s' pc'
    exact Eq.trans hd (congrArg (fun k => @Directive.interp L₂ c.directive s ⟨pc, pc'⟩ k ret) htl)
