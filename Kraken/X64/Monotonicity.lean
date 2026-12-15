module

public import Kraken.X64.LabelSet
public import Kraken.X64.Semantics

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
  | _ => rfl

theorem AddrExpr.interp_mono (a : AddrExpr)
    (hb : ∀ l ∈ a.usedLabels, (L₁.label? l).isSome) (s : Reg64s) (p : Std.Rco Int64)
    {address_size : AddressSize} :
    a.interp s p (labels := L₁) = a.interp s p (labels := L₂) := by
  simp only [AddrExpr.interp, ConstExpr.interp!_mono hL a.disp hb]

theorem RegOrMem.interp_mono {w} (o : RegOrMem w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) {address_size : AddressSize} :
    o.interp s p ret (labels := L₁) = o.interp s p ret (labels := L₂) := by
  cases o with
  | reg => rfl
  | mem a => simp only [RegOrMem.interp, AddrExpr.interp_mono hL a hb]

theorem AvxRegOrMem.interp_mono {w} (o : AvxRegOrMem w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (checkAlign : Bool)
    {address_size : AddressSize} :
    o.interp s p ret checkAlign (labels := L₁) = o.interp s p ret checkAlign (labels := L₂) := by
  cases o with
  | avx => rfl
  | mem a => simp only [AvxRegOrMem.interp, AddrExpr.interp_mono hL a hb]

theorem MachineData.set_mono {w} (s : MachineData) (d : Dst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) {address_size : AddressSize} :
    s.set d v p ret (labels := L₁) = s.set d v p ret (labels := L₂) := by
  cases d with
  | reg => rfl
  | mem a => simp only [MachineData.set, AddrExpr.interp_mono hL a hb]

theorem MachineData.setAvx_mono {w} (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool) {address_size : AddressSize} :
    s.setAvx d v p ret checkAlign (labels := L₁) = s.setAvx d v p ret checkAlign (labels := L₂) := by
  cases d with
  | avx => rfl
  | mem a => simp only [MachineData.setAvx, AddrExpr.interp_mono hL a hb]

theorem MachineData.setAvxLegacy_mono {w} (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool) {address_size : AddressSize} :
    s.setAvxLegacy d v p ret checkAlign (labels := L₁) =
      s.setAvxLegacy d v p ret checkAlign (labels := L₂) := by
  cases d with
  | avx => rfl
  | mem a => simp only [MachineData.setAvxLegacy, AddrExpr.interp_mono hL a hb]

theorem Operand.interp_mono {w} (o : Operand w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) {address_size : AddressSize} :
    o.interp s p ret (labels := L₁) = o.interp s p ret (labels := L₂) := by
  cases o with
  | regOrMem o => exact RegOrMem.interp_mono hL o hb s p ret
  | imm c => simp only [Operand.interp, ConstExpr.interp!_mono hL c hb]

theorem ShiftCountExpr.interp_mono (c : ShiftCountExpr)
    (hb : ∀ l ∈ c.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64) :
    c.interp s p (labels := L₁) = c.interp s p (labels := L₂) := by
  cases c with
  | cl => rfl
  | imm8 v => simp only [ShiftCountExpr.interp, ConstExpr.interp!_mono hL v hb]

theorem ShiftCountExpr.interpMasked_mono (c : ShiftCountExpr)
    (hb : ∀ l ∈ c.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (w : Width) :
    c.interpMasked s p w (labels := L₁) = c.interpMasked s p w (labels := L₂) := by
  simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp_mono hL c hb]

theorem AvxShiftCount.interp_mono (c : AvxShiftCount)
    (hb : ∀ l ∈ c.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : Nat → MachineData → Effects) (checkAlign : Bool)
    {address_size : AddressSize} :
    c.interp s p ret checkAlign (labels := L₁) = c.interp s p ret checkAlign (labels := L₂) := by
  cases c with
  | regOrMem o => simp only [AvxShiftCount.interp, AvxRegOrMem.interp_mono hL o hb]
  | imm8 v => simp only [AvxShiftCount.interp, ConstExpr.interp!_mono hL v hb]

theorem RelRegOrMem.interp_mono (o : RelRegOrMem)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 64 → MachineData → Effects) {address_size : AddressSize} :
    o.interp s p ret (labels := L₁) = o.interp s p ret (labels := L₂) := by
  cases o with
  | rel c => simp only [RelRegOrMem.interp, ConstExpr.interp!_mono hL c hb]
  | reg => rfl
  | mem a => simp only [RelRegOrMem.interp, AddrExpr.interp_mono hL a hb]

theorem Operation.interp_mono {w} (i : Operation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    {address_size : AddressSize} :
    i.interp p s next jmp (labels := L₁) = i.interp p s next jmp (labels := L₂) := by
  cases i <;> (try cases ‹Option (Dst w)›)
  case btc dst src =>
    cases dst <;> cases src <;> (try cases ‹RegOrMem w›) <;>
      simp (disch := exact fun (l : Label) hl => hb l (by
        simp [Operation.usedLabels, RegOrMem.usedLabels] at hl ⊢ <;>
          first | exact hl | exact .inl hl | exact .inr hl)) only
        [Operation.interp, Operand.interp_mono hL, RegOrMem.interp_mono hL,
         MachineData.set_mono hL, AddrExpr.interp_mono hL]
  all_goals
    simp (disch := first
        | exact fun (l : Label) hl => hb l (by simp [Operation.usedLabels, hl])
        | exact hb _ List.mem_cons_self) only
      [Operation.interp, Labels.label!_mono hL, ConstExpr.interp!_mono hL, RegOrMem.interp_mono hL,
       Operand.interp_mono hL, MachineData.set_mono hL, AddrExpr.interp_mono hL,
       ShiftCountExpr.interpMasked_mono hL, RelRegOrMem.interp_mono hL]

theorem AvxOperation.interp_mono {w} (i : AvxOperation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) {address_size : AddressSize} :
    i.interp p s next (labels := L₁) = i.interp p s next (labels := L₂) := by
  cases i <;>
    simp (disch := first
        | exact fun (l : Label) hl => hb l (by simp [AvxOperation.usedLabels, hl])) only
      [AvxOperation.interp, ConstExpr.interp!_mono hL, RegOrMem.interp_mono hL,
       AvxRegOrMem.interp_mono hL, AvxShiftCount.interp_mono hL, MachineData.set_mono hL,
       MachineData.setAvx_mono hL, MachineData.setAvxLegacy_mono hL]

theorem Instr.interp_mono (i : Instr) (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    i.interp s p next jmp (labels := L₁) = i.interp s p next jmp (labels := L₂) := by
  cases i with
  | regular a _ op =>
    simp only [Instr.interp, Operation.interp_mono hL (address_size := ⟨a⟩) op hb]
  | avx a _ op =>
    simp only [Instr.interp, AvxOperation.interp_mono hL (address_size := ⟨a⟩) op hb]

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
