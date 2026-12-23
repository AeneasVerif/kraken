module

public import Kraken.AArch64.LabelSet
public import Kraken.AArch64.Semantics

namespace Kraken.AArch64

open Kraken (Labels)

variable {L₁ L₂ : Labels} [SymbolResolver] (hL : L₁ ⊆ L₂)
include hL

theorem ConstExpr.interp!_mono (e : ConstExpr) (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) : @ConstExpr.interp! L₁ _ e p = @ConstExpr.interp! L₂ _ e p := by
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
    @ConstExpr.evalBranchTarget L₁ _ e p = @ConstExpr.evalBranchTarget L₂ _ e p := by
  cases e with
  | int64 => rfl
  | _ => simp only [evalBranchTarget, ConstExpr.interp!_mono hL _ hb]

theorem ExtOrImmReg.interp_mono {w : RegWidth} (expr : ExtOrImmReg)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : Reg64s) (p : Std.Rco Int64) :
    @ExtOrImmReg.interp L₁ _ w expr s p = @ExtOrImmReg.interp L₂ _ w expr s p := by
  cases expr with
  | ext => rfl
  | imm i => simp only [ExtOrImmReg.interp, ConstExpr.interp!_mono hL i.imm hb]

theorem AddrExpr.eval_mono (mem : AddrExpr) (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) :
    @AddrExpr.eval L₁ _ mem s p = @AddrExpr.eval L₂ _ mem s p := by
  rcases mem with ⟨base, off⟩
  cases off with
  | reg => rfl
  | imm i => simp only [AddrExpr.eval, ConstExpr.interp!_mono hL i.imm hb]

theorem AddrExpr.interpLoad_mono {w : MemWidth} (mem : AddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @AddrExpr.interpLoad L₁ _ w mem s p ret = @AddrExpr.interpLoad L₂ _ w mem s p ret := by
  simp only [AddrExpr.interpLoad, AddrExpr.eval_mono hL mem hb]

theorem AddrExpr.interpStore_mono {w : MemWidth} (mem : AddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) :
    @AddrExpr.interpStore L₁ _ w mem s p val next = @AddrExpr.interpStore L₂ _ w mem s p val next := by
  simp only [AddrExpr.interpStore, AddrExpr.eval_mono hL mem hb]

theorem UnscaledAddrExpr.eval_mono (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64) :
    @UnscaledAddrExpr.eval L₁ _ mem s p = @UnscaledAddrExpr.eval L₂ _ mem s p := by
  simp only [UnscaledAddrExpr.eval, ConstExpr.interp!_mono hL mem.imm hb]

theorem UnscaledAddrExpr.interpLoad_mono {w : MemWidth} (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @UnscaledAddrExpr.interpLoad L₁ _ w mem s p ret = @UnscaledAddrExpr.interpLoad L₂ _ w mem s p ret := by
  simp only [UnscaledAddrExpr.interpLoad, UnscaledAddrExpr.eval_mono hL mem hb]

theorem UnscaledAddrExpr.interpStore_mono {w : MemWidth} (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) :
    @UnscaledAddrExpr.interpStore L₁ _ w mem s p val next =
      @UnscaledAddrExpr.interpStore L₂ _ w mem s p val next := by
  simp only [UnscaledAddrExpr.interpStore, UnscaledAddrExpr.eval_mono hL mem hb]

theorem Literal.interpLoad_mono {w : MemWidth} (expr : Literal)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @Literal.interpLoad L₁ _ w expr s p ret = @Literal.interpLoad L₂ _ w expr s p ret := by
  cases expr with
  | addr a => simp only [Literal.interpLoad, Labels.label!_mono hL (hb a.label List.mem_cons_self)]
  | pool e => simp only [Literal.interpLoad, ConstExpr.interp!_mono hL e.expr hb]
  | got_entry => rfl

theorem AddrOrLit.interpLoad_mono {w : MemWidth} (expr : AddrOrLit)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @AddrOrLit.interpLoad L₁ _ w expr s p ret = @AddrOrLit.interpLoad L₂ _ w expr s p ret := by
  cases expr with
  | addr a => exact AddrExpr.interpLoad_mono hL a hb s p ret
  | lit l => exact Literal.interpLoad_mono hL l hb s p ret

theorem Operation.interp_mono [PACFunction] {w : RegWidth} (i : Operation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ _ w i p s next jmp = @Operation.interp L₂ _ _ w i p s next jmp := by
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

theorem Instr.interp_mono [PACFunction] (i : Instr) (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Instr.interp L₁ _ _ i s p next jmp = @Instr.interp L₂ _ _ i s p next jmp := by
  simp only [Instr.interp, Operation.interp_mono hL i.operation hb]

theorem Directive.interp_mono [PACFunction] (d : Directive) (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L₁ _ _ d s p next jmp = @Directive.interp L₂ _ _ d s p next jmp := by
  cases d with
  | instr i => exact Instr.interp_mono hL i hb s p next jmp
  | _ => rfl

public
theorem Directives.interp_mono [PACFunction] (ds : List (Kraken.Sized Directive))
    (hb : ∀ c ∈ ds, ∀ l ∈ c.directive.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects) :
    @Directives.interp L₁ _ _ ds s pc ret = @Directives.interp L₂ _ _ ds s pc ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    simp only [Directives.interp, Directive.interp_mono hL c.directive (hb c List.mem_cons_self),
      fun s pc => ih (fun c hc => hb c (List.mem_cons_of_mem _ hc)) s pc]

end Kraken.AArch64
