module

public import Kraken.X64.LabelSet
public import Kraken.X64.Semantics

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
  | _ => rfl

theorem ConstExpr.interp!_mono (e : ConstExpr) (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) : @ConstExpr.interp! L₁ e p = @ConstExpr.interp! L₂ e p := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ConstExpr.interp?_isSome hb p)
  rw [ConstExpr.interp!_of_interp? hv, ConstExpr.interp!_of_interp? (ConstExpr.interp?_mono hL hv)]

theorem AddrExpr.interp_mono [AddressSize] (a : AddrExpr)
    (hb : ∀ l ∈ a.usedLabels, (L₁.label? l).isSome) (s : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp L₁ _ a s p = @AddrExpr.interp L₂ _ a s p := by
  simp only [AddrExpr.interp, ConstExpr.interp!_mono hL a.disp hb]

theorem Labels.label!_mono {l : Label} (h : (L₁.label? l).isSome) :
    @Labels.label! L₁ l = @Labels.label! L₂ l := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  rw [Labels.label!_of_label? ha, Labels.label!_of_label? (hL l a ha)]

theorem RegOrMem.interp_mono {w} [AddressSize] (o : RegOrMem w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @RegOrMem.interp w L₁ _ o s p ret = @RegOrMem.interp w L₂ _ o s p ret := by
  cases o with
  | reg => rfl
  | mem a => simp only [RegOrMem.interp, AddrExpr.interp_mono hL a hb]

theorem AvxRegOrMem.interp_mono {w} [AddressSize] (o : AvxRegOrMem w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (checkAlign : Bool) :
    @AvxRegOrMem.interp w L₁ _ o s p ret checkAlign = @AvxRegOrMem.interp w L₂ _ o s p ret checkAlign := by
  cases o with
  | avx => rfl
  | mem a => simp only [AvxRegOrMem.interp, AddrExpr.interp_mono hL a hb]

theorem MachineData.set_mono {w} [AddressSize] (s : MachineData) (d : Dst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) :
    @MachineData.set w L₁ _ s d v p ret = @MachineData.set w L₂ _ s d v p ret := by
  cases d with
  | reg => rfl
  | mem a => simp only [MachineData.set, AddrExpr.interp_mono hL a hb]

theorem MachineData.setAvx_mono {w} [AddressSize] (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool) :
    @MachineData.setAvx w L₁ _ s d v p ret checkAlign = @MachineData.setAvx w L₂ _ s d v p ret checkAlign := by
  cases d with
  | avx => rfl
  | mem a => simp only [MachineData.setAvx, AddrExpr.interp_mono hL a hb]

theorem MachineData.setAvxLegacy_mono {w} [AddressSize] (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool) :
    @MachineData.setAvxLegacy w L₁ _ s d v p ret checkAlign =
      @MachineData.setAvxLegacy w L₂ _ s d v p ret checkAlign := by
  cases d with
  | avx => rfl
  | mem a => simp only [MachineData.setAvxLegacy, AddrExpr.interp_mono hL a hb]

theorem Operand.interp_mono {w} [AddressSize] (o : Operand w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @Operand.interp w L₁ _ o s p ret = @Operand.interp w L₂ _ o s p ret := by
  cases o with
  | regOrMem o => exact RegOrMem.interp_mono hL o hb s p ret
  | imm c => simp only [Operand.interp, ConstExpr.interp!_mono hL c hb]

theorem AvxOperand.interp_mono {w} [AddressSize] (o : AvxOperand w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (checkAlign : Bool) :
    @AvxOperand.interp w L₁ _ o s p ret checkAlign = @AvxOperand.interp w L₂ _ o s p ret checkAlign := by
  cases o with
  | regOrMem o => exact AvxRegOrMem.interp_mono hL o hb s p ret checkAlign

theorem ShiftCountExpr.interp_mono (c : ShiftCountExpr)
    (hb : ∀ l ∈ c.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64) :
    @ShiftCountExpr.interp L₁ c s p = @ShiftCountExpr.interp L₂ c s p := by
  cases c with
  | cl => rfl
  | imm8 v => simp only [ShiftCountExpr.interp, ConstExpr.interp!_mono hL v hb]

theorem ShiftCountExpr.interpMasked_mono (c : ShiftCountExpr)
    (hb : ∀ l ∈ c.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (w : Width) :
    @ShiftCountExpr.interpMasked L₁ c s p w = @ShiftCountExpr.interpMasked L₂ c s p w := by
  simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp_mono hL c hb]

theorem RelRegOrMem.interp_mono [AddressSize] (o : RelRegOrMem)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 64 → MachineData → Effects) :
    @RelRegOrMem.interp L₁ _ o s p ret = @RelRegOrMem.interp L₂ _ o s p ret := by
  cases o with
  | rel c => simp only [RelRegOrMem.interp, ConstExpr.interp!_mono hL c hb]
  | reg => rfl
  | mem a => simp only [RelRegOrMem.interp, AddrExpr.interp_mono hL a hb]

theorem Operation.interp_mono [address_size : AddressSize] {w} (i : Operation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w i p s next jmp = @Operation.interp L₂ _ w i p s next jmp := by
  cases i <;> (try cases ‹Option (Dst w)›) <;>
    simp (disch := first
        | exact fun (l : Label) hl => hb l (by simp [Operation.usedLabels, hl])
        | exact hb _ List.mem_cons_self) only
      [Operation.interp, Labels.label!_mono hL, RegOrMem.interp_mono hL, Operand.interp_mono hL,
       MachineData.set_mono hL, AddrExpr.interp_mono hL, ShiftCountExpr.interpMasked_mono hL,
       RelRegOrMem.interp_mono hL]

theorem AvxOperation.interp_mono [address_size : AddressSize] {w} (i : AvxOperation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    @AvxOperation.interp L₁ _ w i p s next = @AvxOperation.interp L₂ _ w i p s next := by
  cases i <;>
    simp (disch := first
        | exact fun (l : Label) hl => hb l (by simp [AvxOperation.usedLabels, hl])) only
      [AvxOperation.interp, ConstExpr.interp!_mono hL, RegOrMem.interp_mono hL,
       AvxRegOrMem.interp_mono hL, MachineData.set_mono hL, MachineData.setAvx_mono hL,
       MachineData.setAvxLegacy_mono hL]

theorem Instr.interp_mono (i : Instr) (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Instr.interp L₁ i s p next jmp = @Instr.interp L₂ i s p next jmp := by
  cases i with
  | regular a _ op =>
    simp only [Instr.interp, Operation.interp_mono hL (address_size := ⟨a⟩) op hb]
  | avx a _ op =>
    simp only [Instr.interp, AvxOperation.interp_mono hL (address_size := ⟨a⟩) op hb]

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
