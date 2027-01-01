module

/-
Omnisemantics for RISC-V.
-/

import Kraken.Attribute
public import Kraken.RISCV.Monotonicity
public import Kraken.RISCV.Semantics
public import Kraken.OmniSemantics

@[expose] public section

namespace Kraken.RISCV

attribute [ksimp]
  BitVec.zero_add
  BitVec.xor_self
  BitVec.xor_zero
  BitVec.zero_xor
  BitVec.signExtend_eq
  Int64.ofBitVec_toBitVec
  isAligned_W8
  beq_self_eq_true
  bne_self_eq_false
  eq_self
  Bool.false_eq_true
  Bool.not_true
  Bool.not_false
  ite_true
  ite_false

open Kraken (Layout WellFormedLayout Labels label?_isSome_of_mem
  labels_append_left_subset labels_append_right_subset)

def step1 (cfg : Config) (e : Executable) (s : MachineState cfg.bits)
    (post : @Post (MachineState cfg.bits)) : Prop :=
  (Executable.step cfg e s .done).All post

abbrev FragmentSpec (cfg : Config) := @Kraken.FragmentSpec _ _ _ (step1 cfg)
abbrev CallSpec (cfg : Config) := @Kraken.CallSpec _ _ _ (step1 cfg)

theorem Directives.interp_directivesAtAddress_of_zeroSizePrefix {_ : Labels} (cfg : Config)
    {p : Program} [l : Layout p] {pc : Int64} {rest : List (Kraken.Sized Directive)}
    (h : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) rest)
    (s : MachineData cfg.bits) (ret : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    Directives.interp cfg (p.toExecutable.directivesAtAddress pc) s pc ret =
      Directives.interp cfg rest s pc ret := by
  obtain ⟨pre, hpre, hz⟩ := h
  rw [hpre]
  have hmem := fun c (hc : c ∈ pre) => Kraken.Program.mem_of_zeroSizePrefix hpre hz hc
  clear hpre hz
  induction pre generalizing s with
  | nil => rfl
  | cons c pre ih =>
    obtain ⟨m, d', hd', rfl, hz0⟩ := hmem c List.mem_cons_self
    simp only [List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero]
    rw [inert_of_size_zero cfg hd' hz0 _ _ rfl]
    exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/-- More general version of `step_at` which does not constrain the shape of the postcondition. -/
theorem eventually_of_interp (cfg : Config) {p : Program} [l : WellFormedLayout p]
    {k : Nat} {d : Directive} (hd : p[k]? = some d)
    {post : @Post (MachineState cfg.bits)} {s : MachineData cfg.bits}
    (h : letI := p.toExecutable.labels
      (d.interp cfg s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (step1 cfg p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some { directive := d, size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    apply Eventually.done
    have haddr : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
      simpa [hsize] using hsucc
    simpa [haddr, inert_of_size_zero cfg hd hsize _ ⟨_, _⟩ rfl, Kraken.Effects.All] using h
  | _ + 1 =>
    refine .step _ post ?_ fun _ => .done _
    unfold step1 Executable.step
    dsimp only
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg
      (Kraken.Program.directivesAtAddress_addrOf p hd (by grind only))]
    simpa [Directives.interp, hsucc, hsize] using h

/-- Step over a directive at index `k` of `p`, keeping the goal as an `Eventually`.
Signature matches `Kraken/Tactics.lean`'s `stepAt?`. -/
theorem step_at (cfg : Config) {p : Program} [WellFormedLayout p] {k : Nat} {d : Directive}
    (hd : p[k]? = some d) {post : @Post (MachineState cfg.bits)} {s : MachineData cfg.bits}
    (h : letI := p.toExecutable.labels
      (d.interp cfg s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (Eventually (step1 cfg p.toExecutable) post)) :
    Eventually (step1 cfg p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  eventually_trans _ _ _ _ (eventually_of_interp cfg hd h) fun _ => id

theorem Eventually.mono_of_zeroSizePrefix (cfg : Config) {p q : Program}
    [Kraken.Layout p] [Kraken.Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    (hdirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {post : MachineState cfg.bits → Prop} {init : MachineState cfg.bits}
    (h : Eventually (step1 cfg p.toExecutable) post init) :
    Eventually (step1 cfg q.toExecutable) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · refine .step s mid_p ?_ ih
      dsimp only [step1, Executable.step] at hstep ⊢
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg (hdirs s.pc hpc),
        ← Directives.interp_mono hlabels cfg _ fun c hc l hl => ?_]
      · exact hstep
      · obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
        exact label?_isSome_of_mem (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
    · have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
      dsimp only [step1, Executable.step] at hstep
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hall0,
          Directives.interp, Kraken.Effects.All] at hstep
      exact ih ⟨s.data, s.pc⟩ hstep

theorem Eventually.append_left (cfg : Config) (p₁ p₂ : Program)
    [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₁.usedLabels ⊆ Kraken.Program.labels p₁)
    (post : MachineState cfg.bits → Prop) (init : MachineState cfg.bits)
    (h : letI := layout.take p₁
         Eventually (step1 cfg p₁.toExecutable) post init) :
    Eventually (step1 cfg (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.take p₁
  Eventually.mono_of_zeroSizePrefix cfg (labels_append_left_subset p₁ p₂) hbound
    (fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl, by simp⟩) h

theorem Eventually.append_right (cfg : Config) (p₁ p₂ : Program)
    [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.usedLabels ⊆ Kraken.Program.labels p₂)
    (post : MachineState cfg.bits → Prop) (init : MachineState cfg.bits)
    (h : letI := layout.drop p₁
         Eventually (step1 cfg p₂.toExecutable) post init) :
    Eventually (step1 cfg (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.drop p₁
  Eventually.mono_of_zeroSizePrefix cfg (labels_append_right_subset p₁ p₂) hbound
    (Kraken.Program.directivesAtAddress_append_right p₁ p₂) h

theorem Eventually.mono_config {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    {e : Executable} {post : MachineState cfg₁.bits → Prop} {init : MachineState cfg₁.bits}
    (h : Eventually (step1 cfg₁ e) post init) :
    Eventually (step1 cfg₂ e) (hcfg.bits_eq ▸ post) (hcfg.bits_eq ▸ init) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  obtain ⟨hx, hm, hc, ha, hz, hp, hcf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩ := hcfg
  dsimp only at hx hm hc ha hz hp hcf hzbb hzba hzbs hzbkb hzbkc hzic
  cases hx
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    refine .step s mid_p ?_ ih
    exact @Directives.interp_mono_config e.labels
      ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
      ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
      ⟨rfl, hm, hc, ha, hz, hp, hcf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩
      (e.directivesAtAddress s.pc) s.data s.pc (fun pc data => .done ⟨data, pc⟩) mid_p hstep

/-- info: 'Kraken.RISCV.eventually_of_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eventually_of_interp

/-- info: 'Kraken.RISCV.step_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_at

/-- info: 'Kraken.RISCV.Eventually.mono_of_zeroSizePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Eventually.mono_of_zeroSizePrefix

/-- info: 'Kraken.RISCV.Eventually.append_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Eventually.append_left

/-- info: 'Kraken.RISCV.Eventually.append_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Eventually.append_right

/-- info: 'Kraken.RISCV.Eventually.mono_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Eventually.mono_config

end Kraken.RISCV
