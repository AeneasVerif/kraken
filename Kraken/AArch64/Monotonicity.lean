module

public import Kraken.AArch64.LabelSet
public import Kraken.AArch64.Semantics

@[expose] public section

/-- `L₁ ⊆ L₂` means every label resolved by `L₁` resolves to the same address in `L₂`. -/
instance : HasSubset Labels where
  Subset L₁ L₂ := ∀ l a, L₁.label? l = some a → L₂.label? l = some a

variable {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
include hL

theorem ConstExpr.interp?_mono {e : ConstExpr} {p : Std.Rco Int64} {v : Int64}
    (h : @ConstExpr.interp? L₁ e p = some v) : @ConstExpr.interp? L₂ e p = some v := by
  induction e generalizing v with
  | label l => exact hL l v h
  | add e1 e2 ih1 ih2 | sub e1 e2 ih1 ih2 =>
    simp only [interp?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨v1, h1, v2, h2, rfl⟩ := h
    exact ⟨v1, ih1 h1, v2, ih2 h2, rfl⟩
  | pg_hi21 e ih | lo12 e ih =>
    simp only [interp?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨v1, h1, rfl⟩ := h
    exact ⟨v1, ih h1, rfl⟩
  | _ => exact h

omit hL in
theorem ConstExpr.interp?_isSome {L : Labels} {e : ConstExpr}
    (hb : ∀ l ∈ e.usedLabels, (L.label? l).isSome) (p : Std.Rco Int64) :
    (e.interp? p).isSome := by
  induction e with
  | label l => exact hb l (by simp [usedLabels])
  | add e1 e2 ih1 ih2 | sub e1 e2 ih1 ih2 =>
    simp only [usedLabels, List.mem_append] at hb
    obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp (ih1 fun l hl => hb l (.inl hl))
    obtain ⟨v2, h2⟩ := Option.isSome_iff_exists.mp (ih2 fun l hl => hb l (.inr hl))
    simp [interp?, h1, h2]
  | pg_hi21 e ih | lo12 e ih =>
    obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp (ih hb)
    simp [interp?, h1]
  | _ => rfl

theorem ConstExpr.interp!_mono (e : ConstExpr) (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) : @ConstExpr.interp! L₁ e p = @ConstExpr.interp! L₂ e p := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ConstExpr.interp?_isSome hb p)
  rw [ConstExpr.interp!_of_interp? hv, ConstExpr.interp!_of_interp? (ConstExpr.interp?_mono hL hv)]

theorem ConstExpr.evalBranchTarget_mono (e : ConstExpr)
    (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) :
    @ConstExpr.evalBranchTarget L₁ e p = @ConstExpr.evalBranchTarget L₂ e p := by
  cases e with
  | int64 => rfl
  | _ => simp only [evalBranchTarget, ConstExpr.interp!_mono hL _ hb]

theorem Labels.label!_mono {l : Label} (h : (L₁.label? l).isSome) :
    @Labels.label! L₁ l = @Labels.label! L₂ l := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  rw [Labels.label!_of_label? ha, Labels.label!_of_label? (hL l a ha)]

theorem ExtOrImmReg.interp_mono {w : RegWidth} (expr : ExtOrImmReg)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : Reg64s) (p : Std.Rco Int64) :
    @ExtOrImmReg.interp L₁ w expr s p = @ExtOrImmReg.interp L₂ w expr s p := by
  cases expr with
  | ext => rfl
  | imm i => simp only [ExtOrImmReg.interp, ConstExpr.interp!_mono hL i.imm hb]

theorem AddrExpr.eval_mono (mem : AddrExpr) (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) :
    @AddrExpr.eval L₁ mem s p = @AddrExpr.eval L₂ mem s p := by
  rcases mem with ⟨base, off⟩
  cases off with
  | reg => rfl
  | imm i => simp only [AddrExpr.eval, ConstExpr.interp!_mono hL i.imm hb]

theorem AddrExpr.interpLoad_mono {w : MemWidth} (mem : AddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @AddrExpr.interpLoad L₁ w mem s p ret = @AddrExpr.interpLoad L₂ w mem s p ret := by
  simp only [AddrExpr.interpLoad, AddrExpr.eval_mono hL mem hb]

theorem AddrExpr.interpStore_mono {w : MemWidth} (mem : AddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) :
    @AddrExpr.interpStore L₁ w mem s p val next = @AddrExpr.interpStore L₂ w mem s p val next := by
  simp only [AddrExpr.interpStore, AddrExpr.eval_mono hL mem hb]

theorem UnscaledAddrExpr.eval_mono (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64) :
    @UnscaledAddrExpr.eval L₁ mem s p = @UnscaledAddrExpr.eval L₂ mem s p := by
  simp only [UnscaledAddrExpr.eval, ConstExpr.interp!_mono hL mem.imm hb]

theorem UnscaledAddrExpr.interpLoad_mono {w : MemWidth} (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @UnscaledAddrExpr.interpLoad L₁ w mem s p ret = @UnscaledAddrExpr.interpLoad L₂ w mem s p ret := by
  simp only [UnscaledAddrExpr.interpLoad, UnscaledAddrExpr.eval_mono hL mem hb]

theorem UnscaledAddrExpr.interpStore_mono {w : MemWidth} (mem : UnscaledAddrExpr)
    (hb : ∀ l ∈ mem.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) :
    @UnscaledAddrExpr.interpStore L₁ w mem s p val next =
      @UnscaledAddrExpr.interpStore L₂ w mem s p val next := by
  simp only [UnscaledAddrExpr.interpStore, UnscaledAddrExpr.eval_mono hL mem hb]

theorem Literal.interpLoad_mono {w : MemWidth} (expr : Literal)
    (hb : ∀ l ∈ expr.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @Literal.interpLoad L₁ w expr s p ret = @Literal.interpLoad L₂ w expr s p ret := by
  cases expr with
  | addr a => simp only [Literal.interpLoad, Labels.label!_mono hL (hb a.label List.mem_cons_self)]
  | pool e => simp only [Literal.interpLoad, ConstExpr.interp!_mono hL e.expr hb]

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
    @Instr.interp L₁ i s p next jmp = @Instr.interp L₂ i s p next jmp := by
  simp only [Instr.interp, Operation.interp_mono hL i.operation hb]

theorem Directive.interp_mono (d : Directive) (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L₁ d s p next jmp = @Directive.interp L₂ d s p next jmp := by
  cases d with
  | instr i => exact Instr.interp_mono hL i hb s p next jmp
  | word n _ => cases n <;> rfl
  | _ => rfl

theorem Directives.interp_mono (ds : List (Kraken.Sized Directive))
    (hb : ∀ c ∈ ds, ∀ l ∈ c.directive.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects) :
    @Directives.interp L₁ ds s pc ret = @Directives.interp L₂ ds s pc ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    simp only [Directives.interp, Directive.interp_mono hL c.directive (hb c List.mem_cons_self),
      fun s pc => ih (fun c hc => hb c (List.mem_cons_of_mem _ hc)) s pc]
