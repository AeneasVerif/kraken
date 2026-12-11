module

/-
Omnisemantics for x64.
-/

import Kraken.Attribute
public import Kraken.OmniSemantics
public import Kraken.X64.Monotonicity
public import Kraken.X64.Semantics

@[expose] public section

theorem Effects.All_storeAvx {s : MachineData} {addr : BitVec 64} {w : AvxWidth}
    {v : w.type} {i : Int} {ret : MachineData → Effects} {post : MachineState → Prop}
    {checkAlign : Bool} (ha : checkAlign → isAligned w.bytes addr)
    (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (hk : (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post) :
    (s.storeAvx addr v ret checkAlign).All post := by
  unfold MachineData.storeAvx
  split
  · cases checkAlign <;> simp_all
  rw [Kraken.Effects.All_require_write_access]
  simp only [h]
  exact hk

theorem Effects.All_loadAvx {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {i : Int}
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop} {checkAlign : Bool}
    (ha : checkAlign → isAligned w.bytes addr)
    (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (hk : (ret (.ofInt _ i) s).All post) :
    (s.loadAvx addr w ret checkAlign).All post := by
  unfold MachineData.loadAvx
  split
  · cases checkAlign <;> simp_all
  rw [Kraken.Effects.All_require_read_access]
  simp only [h]
  exact hk

def step1 (e : Executable) (s : MachineState) (post : @Post MachineState) : Prop :=
  Kraken.step1 Instr.interp e s post

abbrev FragmentSpec := @Kraken.FragmentSpec _ _ _ step1
abbrev CallSpec := @Kraken.CallSpec _ _ _ step1

theorem step_at {p : Program} [Kraken.WellFormedLayout p] {k : Nat} {d : Directive}
    (hd : p[k]? = some d) {post : @Post MachineState} {s : MachineData}
    (h : letI := p.toExecutable.labels
      (Kraken.Directive.interp Instr.interp d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (Eventually (step1 p.toExecutable) post)) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  Kraken.step_at hd h

@[ksimp] theorem Int64.add_sub_cancel_left (a b : Int64) : a + (b - a) = b := by grind
@[ksimp] theorem Int64.ofBitVec_toBitVec_ksimp (a : Int64) : Int64.ofBitVec a.toBitVec = a :=
  Int64.ofBitVec_toBitVec a

instance : Kraken.StepMono step1 where
  usedLabels := Program.usedLabels
  mono_of_zeroSizePrefix hlabels hbound :=
    Eventually.mono_of_zeroSizePrefix Instr.usedLabels Instr.interp_mono hlabels
      fun i hi _ hl => hbound (List.mem_flatMap.mpr ⟨.instr i, hi, hl⟩)

theorem FragmentSpec.append {p₁ p₂ : Program} [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    {Pre₁ Pre₂ : MachineData → Prop} {Post₁ Post₂ Post : MachineData → MachineData → Prop}
    (hs₁ : ∀ [Kraken.WellFormedLayout p₁], FragmentSpec p₁ Pre₁ Post₁)
    (hs₂ : ∀ [Kraken.WellFormedLayout p₂], FragmentSpec p₂ Pre₂ Post₂)
    (hmid : ∀ s₀ s₁, Pre₁ s₀ → Post₁ s₀ s₁ → Pre₂ s₁ := by grind)
    (hpost : ∀ s₀ s₁ s₂, Pre₁ s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂ := by grind)
    (h₁ : Kraken.StepMono.LabelClosed step1 p₁ := by decide)
    (h₂ : Kraken.StepMono.LabelClosed step1 p₂ := by decide) :
    FragmentSpec (p₁ ++ p₂) Pre₁ Post := by
  intro s₀ hp
  refine eventually_trans _ _ _ _
    (Eventually.append_left p₁ p₂ h₁ (@hs₁ (layout.take p₁) s₀ hp)) ?_
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  have hpc₁ : pc₁ = (layout.drop p₁).start :=
    hpc₁.trans (Kraken.Program.addrOf_take_length p₁ p₂ (l := layout.toLayout))
  subst hpc₁
  refine eventually_weaken _ _ _ _ ?_
    (Eventually.append_right p₁ p₂ h₂ (@hs₂ (layout.drop p₁) s₁ (hmid s₀ s₁ hp hp₁)))
  rintro ⟨s₂, pc₂⟩ ⟨hpc₂, hp₂⟩
  exact ⟨hpc₂.trans ((Kraken.Program.addrOf_drop p₁ p₂ p₂.length (l := layout.toLayout)).trans
      (by rw [List.length_append])),
    hpost s₀ s₁ s₂ hp hp₁ hp₂⟩
