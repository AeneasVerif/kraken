module

public import Kraken.X64.LabelSet
public import Kraken.X64.Semantics

namespace Kraken.X64

open Kraken (Labels)

variable {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
include hL

theorem ConstExpr.interp!_mono (e : ConstExpr) (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) : @ConstExpr.interp! L₁ e p = @ConstExpr.interp! L₂ e p := by
  induction e with
  | label l => exact Labels.label!_mono hL (hb l List.mem_cons_self)
  | add e1 e2 ih1 ih2 | sub e1 e2 ih1 ih2 =>
    simp only [usedLabels, List.mem_append] at hb
    simp only [interp!, ih1 fun l hl => hb l (.inl hl), ih2 fun l hl => hb l (.inr hl)]
  | _ => rfl

theorem AddrExpr.interp_mono [AddressSize] (a : AddrExpr)
    (hb : ∀ l ∈ a.usedLabels, (L₁.label? l).isSome) (s : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp L₁ _ a s p = @AddrExpr.interp L₂ _ a s p := by
  simp only [AddrExpr.interp, ConstExpr.interp!_mono hL a.disp hb]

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
  | mem a | bcst _ a => simp only [AvxRegOrMem.interp, AddrExpr.interp_mono hL a hb]

theorem MachineData.set_mono {w} [AddressSize] (s : MachineData) (d : Dst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) :
    @MachineData.set w L₁ _ s d v p ret = @MachineData.set w L₂ _ s d v p ret := by
  cases d with
  | reg => rfl
  | mem a => simp only [MachineData.set, AddrExpr.interp_mono hL a hb]

theorem KOperand.interp_mono {w : Width} [AddressSize] (o : KOperand)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @KOperand.interp w L₁ _ o s p ret = @KOperand.interp w L₂ _ o s p ret := by
  cases o with
  | k | reg => rfl
  | mem a => simp only [KOperand.interp, AddrExpr.interp_mono hL a hb]

theorem MachineData.setKOperand_mono {w : Width} [AddressSize] (s : MachineData) (d : KOperand)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) :
    @MachineData.setKOperand w L₁ _ s d v p ret = @MachineData.setKOperand w L₂ _ s d v p ret := by
  cases d with
  | k | reg => rfl
  | mem a => simp only [MachineData.setKOperand, AddrExpr.interp_mono hL a hb]

theorem MachineData.setAvx_mono {w} [AddressSize] (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool) :
    @MachineData.setAvx w L₁ _ s d v p ret checkAlign = @MachineData.setAvx w L₂ _ s d v p ret checkAlign := by
  cases d with
  | avx | bcst => rfl
  | mem a => simp only [MachineData.setAvx, AddrExpr.interp_mono hL a hb]

theorem MachineData.setAvxMasked_mono {w} [AddressSize] (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (mask : AvxMask) (laneW : LaneWidth)
    (v : w.type) (p : Std.Rco Int64) (ret : MachineData → Effects) (checkAlign : Bool)
    (h : laneW.bits ≤ w.bits) :
    @MachineData.setAvxMasked w L₁ _ s d mask laneW v p ret checkAlign h =
      @MachineData.setAvxMasked w L₂ _ s d mask laneW v p ret checkAlign h := by
  cases mask <;>
    simp only [MachineData.setAvxMasked, AvxRegOrMem.interp_mono hL d hb, MachineData.setAvx_mono hL _ d hb]

theorem MachineData.setAvxOptMasked_mono {w} [AddressSize] (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (laneW : Option Width) (mask : AvxMask)
    (v : w.type) (p : Std.Rco Int64) (ret : MachineData → Effects) (checkAlign : Bool) :
    @MachineData.setAvxOptMasked w L₁ _ s d laneW mask v p ret checkAlign =
      @MachineData.setAvxOptMasked w L₂ _ s d laneW mask v p ret checkAlign := by
  cases laneW <;> cases mask <;>
    simp only [MachineData.setAvxOptMasked, MachineData.setAvx_mono hL _ d hb,
      MachineData.setAvxMasked_mono hL _ d hb]

theorem MachineData.setAvxLegacy_mono {w} [AddressSize] (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool) :
    @MachineData.setAvxLegacy w L₁ _ s d v p ret checkAlign =
      @MachineData.setAvxLegacy w L₂ _ s d v p ret checkAlign := by
  cases d with
  | avx | bcst => rfl
  | mem a => simp only [MachineData.setAvxLegacy, AddrExpr.interp_mono hL a hb]

theorem Operand.interp_mono {w} [AddressSize] (o : Operand w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @Operand.interp w L₁ _ o s p ret = @Operand.interp w L₂ _ o s p ret := by
  cases o with
  | regOrMem o => exact RegOrMem.interp_mono hL o hb s p ret
  | imm c => simp only [Operand.interp, ConstExpr.interp!_mono hL c hb]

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

theorem AvxShiftCount.interp_mono [AddressSize] (c : AvxShiftCount)
    (hb : ∀ l ∈ c.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : Nat → MachineData → Effects) (checkAlign : Bool) :
    @AvxShiftCount.interp L₁ _ c s p ret checkAlign = @AvxShiftCount.interp L₂ _ c s p ret checkAlign := by
  cases c with
  | regOrMem o => simp only [AvxShiftCount.interp, AvxRegOrMem.interp_mono hL o hb]
  | imm8 v => simp only [AvxShiftCount.interp, ConstExpr.interp!_mono hL v hb]

theorem RelRegOrMem.interp_mono [AddressSize] (o : RelRegOrMem)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 64 → MachineData → Effects) :
    @RelRegOrMem.interp L₁ _ o s p ret = @RelRegOrMem.interp L₂ _ o s p ret := by
  cases o with
  | rel c => simp only [RelRegOrMem.interp, ConstExpr.interp!_mono hL c hb]
  | reg => rfl
  | mem a => simp only [RelRegOrMem.interp, AddrExpr.interp_mono hL a hb]

theorem MachineData.bitTest_mono {w} [AddressSize] (s : MachineData) (dst : RegOrMem w)
    (src : Operand w) (hd : ∀ l ∈ dst.usedLabels, (L₁.label? l).isSome)
    (hs : ∀ l ∈ src.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64)
    (update : Option (w.type → w.type → w.type)) (next : MachineData → Effects) :
    @MachineData.bitTest w L₁ _ s dst src p update next =
      @MachineData.bitTest w L₂ _ s dst src p update next := by
  cases dst with
  | reg => simp only [MachineData.bitTest, Operand.interp_mono hL src hs]
  | mem a =>
    simp only [MachineData.bitTest, Operand.interp_mono hL src hs, AddrExpr.interp_mono hL a hd]

theorem Operation.interp_mono [address_size : AddressSize] {w} (i : Operation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w i p s next jmp = @Operation.interp L₂ _ w i p s next jmp := by
  cases i <;> (try cases ‹Option (Dst w)›)
  case movbe dst src =>
    cases dst <;> cases src <;>
      simp (disch := exact fun (l : Label) hl => hb l (by
        simpa [Operation.usedLabels, RegOrMem.usedLabels] using hl)) only
        [Operation.interp, AddrExpr.interp_mono hL]
  case xchg dst src =>
    cases dst <;>
      simp (disch := exact fun (l : Label) hl => hb l (by
        simpa [Operation.usedLabels, RegOrMem.usedLabels] using hl)) only
        [Operation.interp, AddrExpr.interp_mono hL]
  all_goals
    simp (disch := first
        | exact fun (l : Label) hl => hb l (by simp [Operation.usedLabels, hl])
        | exact hb _ List.mem_cons_self) only
      [Operation.interp, Labels.label!_mono hL, ConstExpr.interp!_mono hL, RegOrMem.interp_mono hL,
       Operand.interp_mono hL, MachineData.set_mono hL, MachineData.bitTest_mono hL,
       AddrExpr.interp_mono hL, ShiftCountExpr.interpMasked_mono hL, RelRegOrMem.interp_mono hL,
       KOperand.interp_mono hL, MachineData.setKOperand_mono hL]

theorem AvxOperation.interp_mono [address_size : AddressSize] {w} (i : AvxOperation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    @AvxOperation.interp L₁ _ w i p s next = @AvxOperation.interp L₂ _ w i p s next := by
  cases i <;>
    simp (disch := first
        | exact fun (l : Label) hl => hb l (by simp [AvxOperation.usedLabels, hl])) only
      [AvxOperation.interp, ConstExpr.interp!_mono hL, RegOrMem.interp_mono hL,
       AvxRegOrMem.interp_mono hL, AvxShiftCount.interp_mono hL, MachineData.set_mono hL,
       MachineData.setAvx_mono hL, MachineData.setAvxMasked_mono hL,
       MachineData.setAvxOptMasked_mono hL, MachineData.setAvxLegacy_mono hL]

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
  | _ => rfl

public
theorem Directives.interp_mono (ds : List (Kraken.Sized Directive))
    (hb : ∀ c ∈ ds, ∀ l ∈ c.directive.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects) :
    @Directives.interp L₁ ds s pc ret = @Directives.interp L₂ ds s pc ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    simp only [Directives.interp, Directive.interp_mono hL c.directive (hb c List.mem_cons_self),
      fun s pc => ih (fun c hc => hb c (List.mem_cons_of_mem _ hc)) s pc]

end Kraken.X64
