module

import Kraken.Attribute
public import Kraken.Effects
public import Kraken.Layout

public section

namespace Kraken

abbrev InstrInterp (Instr Data : Type) : Type 1 :=
  [Labels] → Instr → Data → Std.Rco Int64 →
    (Data → Effects Data) → (Int64 → Data → Effects Data) → Effects Data

section
variable {Instr Const Data : Type} (interpInstr : InstrInterp Instr Data)

@[expose, kstep] def Directive.interp [Labels]
    (d : Directive Instr Const) (s : Data) (p : Std.Rco Int64)
    (next : Data → Effects Data) (jmp : Int64 → Data → Effects Data) :
    Effects Data :=
  match d with
  | .label _ => next s
  | .instr i => interpInstr i s p next jmp
  | .byteArray bs =>
    if bs.isEmpty then next s
    else .unimplemented s!"Unimplemented: execution reached data block at {p.1}"
  | .word 0 _ => next s
  | .word _ _ => .unimplemented s!"Unimplemented: execution reached data word at {p.1}"

@[expose] def Directives.interp [Labels]
    (ds : List (Sized (Directive Instr Const))) (s : Data) (pc : Int64)
    (ret : Int64 → Data → Effects Data) : Effects Data :=
  match ds with
  | [] => ret pc s
  | {directive, size := sz} :: ds =>
    Directive.interp interpInstr directive s (.mk pc (pc + .ofNat sz))
      (jmp := ret) (next := fun s => Directives.interp ds s (pc + .ofNat sz) ret)

@[expose] def Executable.step (e : Executable Instr Const)
    (s : MachineState Data) (ret : MachineState Data → Effects Data) :
    Effects Data :=
  let := e.labels
  Directives.interp interpInstr (e.directivesAtAddress s.pc) s.data s.pc
    (fun pc s => ret ⟨s, pc⟩)

section
variable {interpInstr}

theorem inert_of_size_zero {prog : Program Instr Const}
    [layout : Layout prog] [Labels] {i : Nat} {d : Directive Instr Const}
    (hd : prog[i]? = some d) (hz : layout.size i = 0) (s : Data) (p : Std.Rco Int64)
    (next : Data → Effects Data) (jmp : Int64 → Data → Effects Data) :
    Directive.interp interpInstr d s p next jmp = next s := by
  unfold Layout.size at hz
  rw [hd] at hz
  cases d with
  | instr _ => exact absurd hz (Nat.ne_of_gt (layout.instrSize_pos i))
  | label _ => rfl
  | byteArray bs => simp [Directive.interp, ByteArray.isEmpty, show bs.size = 0 from hz]
  | word bytes _ => simp [Directive.interp, show bytes = 0 from hz]

theorem Directives.interp_directivesAtAddress_of_zeroSizePrefix [Labels]
    {p : Program Instr Const} [Layout p] {pc : Int64}
    {rest : List (Sized (Directive Instr Const))}
    (h : ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) rest)
    (s : Data) (ret : Int64 → Data → Effects Data) :
    Directives.interp interpInstr (p.toExecutable.directivesAtAddress pc) s pc ret =
      Directives.interp interpInstr rest s pc ret := by
  obtain ⟨pre, hpre, hz⟩ := h
  rw [hpre]
  have hmem := fun c (hc : c ∈ pre) => Program.mem_of_zeroSizePrefix hpre hz hc
  clear hpre hz
  induction pre generalizing s with
  | nil => rfl
  | cons c pre ih =>
    obtain ⟨m, d', hd', rfl, hz0⟩ := hmem c List.mem_cons_self
    simp only [List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero,
      inert_of_size_zero hd' hz0]
    exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

theorem Directives.interp_mono
    (instrUsedLabels : Instr → List Label)
    {L₁ L₂ : Labels}
    (hInstr : ∀ i, (∀ l ∈ instrUsedLabels i, (L₁.label? l).isSome) →
      ∀ s p next jmp, @interpInstr L₁ i s p next jmp = @interpInstr L₂ i s p next jmp)
    (ds : List (Sized (Directive Instr Const)))
    (hb : ∀ c ∈ ds, ∀ i, c.directive = .instr i → ∀ l ∈ instrUsedLabels i, (L₁.label? l).isSome)
    (s : Data) (pc : Int64) (ret : Int64 → Data → Effects Data) :
    @Directives.interp _ _ _ interpInstr L₁ ds s pc ret =
      @Directives.interp _ _ _ interpInstr L₂ ds s pc ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    have hd : ∀ s p next jmp,
        @Directive.interp _ _ _ interpInstr L₁ c.directive s p next jmp =
          @Directive.interp _ _ _ interpInstr L₂ c.directive s p next jmp := by
      cases hc : c.directive with
      | instr i => exact hInstr i (hb c List.mem_cons_self i hc)
      | word n _ => cases n <;> intros <;> rfl
      | _ => intros; rfl
    simp only [Directives.interp, hd,
      fun s pc => ih (fun c hc => hb c (List.mem_cons_of_mem _ hc)) s pc]

end
end

end Kraken
