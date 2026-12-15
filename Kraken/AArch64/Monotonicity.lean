module

public import Kraken.AArch64.LabelSet
public import Kraken.AArch64.Semantics

open Kraken (Labels)

variable {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
include hL

theorem ConstExpr.interp!_mono (e : ConstExpr) (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) : e.interp! p (labels := L₁) = e.interp! p (labels := L₂) := by
  induction e with
  | label l => exact Labels.label!_mono hL (hb l List.mem_cons_self)
  | add e1 e2 ih1 ih2 | sub e1 e2 ih1 ih2 =>
    simp only [usedLabels, List.mem_append] at hb
    simp only [interp!, ih1 fun l hl => hb l (.inl hl), ih2 fun l hl => hb l (.inr hl)]
  | pg_hi21 e ih | lo12 e ih =>
    simp only [interp!, ih hb]
  | _ => rfl

theorem ConstExpr.evalBranchTarget_mono (e : ConstExpr)
    (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) :
    e.evalBranchTarget p (labels := L₁) = e.evalBranchTarget p (labels := L₂) := by
  cases e with
  | int64 => rfl
  | _ => simp only [evalBranchTarget, ConstExpr.interp!_mono hL _ hb]

theorem ExtOrImmReg.interp_mono {w : RegWidth} (expr : ExtOrImmReg)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : Reg64s) (p : Std.Rco Int64) :
    expr.interp (w := w) s p (labels := L₁) = expr.interp (w := w) s p (labels := L₂) := by
  cases expr with
  | ext => rfl
  | imm i => simp only [ExtOrImmReg.interp, ConstExpr.interp!_mono hL i.imm hb]

theorem AddrExpr.eval_mono (mem : AddrExpr) (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) :
    mem.eval s p (labels := L₁) = mem.eval s p (labels := L₂) := by
  rcases mem with ⟨base, off⟩
  cases off with
  | reg => rfl
  | imm i => simp only [AddrExpr.eval, ConstExpr.interp!_mono hL i.imm hb]

theorem AddrExpr.interpLoad_mono {w : MemWidth} (mem : AddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    mem.interpLoad s p ret (labels := L₁) = mem.interpLoad s p ret (labels := L₂) := by
  simp only [AddrExpr.interpLoad, AddrExpr.eval_mono hL mem hb]

theorem AddrExpr.interpStore_mono {w : MemWidth} (mem : AddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) :
    mem.interpStore s p val next (labels := L₁) = mem.interpStore s p val next (labels := L₂) := by
  simp only [AddrExpr.interpStore, AddrExpr.eval_mono hL mem hb]

theorem UnscaledAddrExpr.eval_mono (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64) :
    mem.eval s p (labels := L₁) = mem.eval s p (labels := L₂) := by
  simp only [UnscaledAddrExpr.eval, ConstExpr.interp!_mono hL mem.imm hb]

theorem UnscaledAddrExpr.interpLoad_mono {w : MemWidth} (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    mem.interpLoad s p ret (labels := L₁) = mem.interpLoad s p ret (labels := L₂) := by
  simp only [UnscaledAddrExpr.interpLoad, UnscaledAddrExpr.eval_mono hL mem hb]

theorem UnscaledAddrExpr.interpStore_mono {w : MemWidth} (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) :
    mem.interpStore s p val next (labels := L₁) =
      mem.interpStore s p val next (labels := L₂) := by
  simp only [UnscaledAddrExpr.interpStore, UnscaledAddrExpr.eval_mono hL mem hb]

theorem Literal.interpLoad_mono {w : MemWidth} (expr : Literal)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    expr.interpLoad s p ret (labels := L₁) = expr.interpLoad s p ret (labels := L₂) := by
  cases expr with
  | addr a => simp only [Literal.interpLoad, Labels.label!_mono hL (hb a.label List.mem_cons_self)]
  | pool e => simp only [Literal.interpLoad, ConstExpr.interp!_mono hL e.expr hb]

theorem AddrOrLit.interpLoad_mono {w : MemWidth} (expr : AddrOrLit)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    expr.interpLoad s p ret (labels := L₁) = expr.interpLoad s p ret (labels := L₂) := by
  cases expr with
  | addr a => exact AddrExpr.interpLoad_mono hL a hb s p ret
  | lit l => exact Literal.interpLoad_mono hL l hb s p ret

theorem Operation.interp_mono {w : RegWidth} (i : Operation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    i.interp p s next jmp (labels := L₁) = i.interp p s next jmp (labels := L₂) := by
  cases i with
  | ADR _ target | ADRP _ target =>
    cases target <;>
      simp (disch := exact fun (l : Label) hl => hb l (by simp [Operation.usedLabels, hl])) only
        [Operation.interp, ConstExpr.interp!_mono hL]
  | _ =>
    first
    | rfl
    | simp (disch := exact fun (l : Label) hl => hb l (by simp [Operation.usedLabels, hl])) only
        [Operation.interp, ConstExpr.interp!_mono hL, ConstExpr.evalBranchTarget_mono hL,
         ExtOrImmReg.interp_mono hL, AddrExpr.eval_mono hL, AddrExpr.interpLoad_mono hL,
         AddrExpr.interpStore_mono hL, UnscaledAddrExpr.interpLoad_mono hL,
         UnscaledAddrExpr.interpStore_mono hL, AddrOrLit.interpLoad_mono hL]

theorem Instr.interp_mono (i : Instr) (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    i.interp s p next jmp (labels := L₁) = i.interp s p next jmp (labels := L₂) := by
  simp only [Instr.interp, Operation.interp_mono hL i.operation hb]

theorem Directive.interp_mono (d : Directive) (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    d.interp s p next jmp (labels := L₁) = d.interp s p next jmp (labels := L₂) := by
  cases d with
  | instr i => exact Instr.interp_mono hL i hb s p next jmp
  | word n _ => cases n <;> rfl
  | _ => rfl

public
theorem Directives.interp_mono (ds : List (Kraken.Sized Directive))
    (hb : ∀ c ∈ ds, ∀ l ∈ c.directive.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects) :
    Directives.interp ds s pc ret (labels := L₁) = Directives.interp ds s pc ret (labels := L₂) := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    simp only [Directives.interp, Directive.interp_mono hL c.directive (hb c List.mem_cons_self),
      fun s pc => ih (fun c hc => hb c (List.mem_cons_of_mem _ hc)) s pc]
