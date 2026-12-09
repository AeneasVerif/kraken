module

/-
Omnisemantics for x64.
-/

import Kraken.Attribute
public import Kraken.OmniSemantics
public import Kraken.X64.Monotonicity
public import Kraken.X64.Semantics

@[expose] public section

open Kraken (Layout WellFormedLayout Labels label?_isSome_of_mem
  labels_append_left_subset labels_append_right_subset)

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
  (Executable.step e s .done).All post

abbrev FragmentSpec := @Kraken.FragmentSpec _ _ _ step1
abbrev CallSpec := @Kraken.CallSpec _ _ _ step1

theorem Directives.interp_directivesAtAddress_of_zeroSizePrefix {_ : Labels}
    {p : Program} [l : Layout p] {pc : Int64} {rest : List (Kraken.Sized Directive)}
    (h : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) rest)
    (s : MachineData) (ret : Int64 → MachineData → Effects) :
    Directives.interp (p.toExecutable.directivesAtAddress pc) s pc ret =
      Directives.interp rest s pc ret := by
  obtain ⟨pre, hpre, hz⟩ := h
  rw [hpre]
  have hmem := fun c (hc : c ∈ pre) => Kraken.Program.mem_of_zeroSizePrefix hpre hz hc
  clear hpre hz
  induction pre generalizing s with
  | nil => rfl
  | cons c pre ih =>
    obtain ⟨m, d', hd', rfl, hz0⟩ := hmem c List.mem_cons_self
    simp only [List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero,
      inert_of_size_zero hd' hz0]
    exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

theorem eventually_of_interp {p : Program} [l : WellFormedLayout p]
    {k : Nat} {d : Directive} (hd : p[k]? = some d) {post : @Post MachineState} {s : MachineData}
    (h : letI := p.toExecutable.labels
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    apply Eventually.done
    simpa [hsucc, hsize, inert_of_size_zero hd hsize, Kraken.Effects.All] using h
  | _ + 1 =>
    refine .step _ post ?_ fun _ => .done _
    unfold step1 Executable.step
    dsimp only
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
      (Kraken.Program.directivesAtAddress_addrOf p hd (by grind only))]
    simpa [Directives.interp, hsucc, hsize] using h

@[ksimp] theorem Int64.add_sub_cancel_left (a b : Int64) : a + (b - a) = b := by grind
@[ksimp] theorem Int64.ofBitVec_toBitVec_ksimp (a : Int64) : Int64.ofBitVec a.toBitVec = a :=
  Int64.ofBitVec_toBitVec a

theorem step_at {p : Program} [WellFormedLayout p] {k : Nat} {d : Directive}
    (hd : p[k]? = some d) {post : @Post MachineState} {s : MachineData}
    (h : letI := p.toExecutable.labels
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (Eventually (step1 p.toExecutable) post)) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  eventually_trans _ _ _ _ (eventually_of_interp hd h) fun _ => id

theorem Eventually.mono_of_zeroSizePrefix {p q : Program} [Kraken.Layout p] [Kraken.Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : p.LabelClosed)
    (hdirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 p.toExecutable) post init) :
    Eventually (step1 q.toExecutable) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · refine .step s mid_p ?_ ih
      dsimp only [step1, Executable.step] at hstep ⊢
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (hdirs s.pc hpc),
        ← Directives.interp_mono hlabels _ fun c hc l hl => ?_]
      · exact hstep
      · obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
        exact label?_isSome_of_mem
          (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
    · have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
      dsimp only [step1, Executable.step] at hstep
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0,
          Directives.interp, Kraken.Effects.All] at hstep
      exact ih ⟨s.data, s.pc⟩ hstep

theorem Eventually.append_left (p₁ p₂ : Program) [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₁.LabelClosed)
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.take p₁
         Eventually (step1 p₁.toExecutable) post init) :
    Eventually (step1 (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.take p₁
  Eventually.mono_of_zeroSizePrefix (labels_append_left_subset p₁ p₂) hbound
    (fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl, by simp⟩) h

theorem Eventually.append_right (p₁ p₂ : Program) [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.LabelClosed)
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.drop p₁
         Eventually (step1 p₂.toExecutable) post init) :
    Eventually (step1 (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.drop p₁
  Eventually.mono_of_zeroSizePrefix (labels_append_right_subset p₁ p₂) hbound
    (Kraken.Program.directivesAtAddress_append_right p₁ p₂) h

theorem FragmentSpec.append {p₁ p₂ : Program} [layout : WellFormedLayout (p₁ ++ p₂)]
    {Pre₁ Pre₂ : MachineData → Prop} {Post₁ Post₂ Post : MachineData → MachineData → Prop}
    (hs₁ : ∀ [WellFormedLayout p₁], FragmentSpec p₁ Pre₁ Post₁)
    (hs₂ : ∀ [WellFormedLayout p₂], FragmentSpec p₂ Pre₂ Post₂)
    (hmid : ∀ s₀ s₁, Pre₁ s₀ → Post₁ s₀ s₁ → Pre₂ s₁ := by grind)
    (hpost : ∀ s₀ s₁ s₂, Pre₁ s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂ := by grind)
    (h₁ : p₁.LabelClosed := by decide) (h₂ : p₂.LabelClosed := by decide) :
    FragmentSpec (p₁ ++ p₂) Pre₁ Post := by
  intro s₀ hp
  refine eventually_trans _ _ _ _
    (Eventually.append_left p₁ p₂ h₁ _ _ (@hs₁ (layout.take p₁) s₀ hp)) ?_
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  have hpc₁ : pc₁ = (layout.drop p₁).start :=
    hpc₁.trans (Kraken.Program.addrOf_take_length p₁ p₂ (l := layout.toLayout))
  subst hpc₁
  refine eventually_weaken _ _ _ _ ?_
    (Eventually.append_right p₁ p₂ h₂ _ _ (@hs₂ (layout.drop p₁) s₁ (hmid s₀ s₁ hp hp₁)))
  rintro ⟨s₂, pc₂⟩ ⟨hpc₂, hp₂⟩
  exact ⟨hpc₂.trans ((Kraken.Program.addrOf_drop p₁ p₂ p₂.length (l := layout.toLayout)).trans
      (by rw [List.length_append])),
    hpost s₀ s₁ s₂ hp hp₁ hp₂⟩

theorem step_label_infix {prog : Program} [WellFormedLayout prog]
    {k : Nat} {l : Label} {rest : Program}
    (hk : (.label l :: rest).IsInfixAt prog k)
    {s : MachineData} {post : @Post MachineState}
    (h : rest.IsInfixAt prog (k + 1) →
      Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have ⟨hd, hrest⟩ := hk.cons
  exact step_at hd (h hrest)

@[simp] theorem bv64_drop0_take64 (x : BitVec 64) :
    (x.drop 0).take 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, BitVec.drop, hi]

@[simp] theorem bv64_toAddressSize64 (x : BitVec 64) :
    letI : AddressSize := ⟨.W64⟩
    x.toAddressSize = x := by
  dsimp [BitVec.toAddressSize]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, hi]

theorem get_low64 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W64) = regs.get64 r := by
  simp only [Reg64s.get, Reg.base, Reg.offset, Width.bits, bv64_drop0_take64]

theorem set_low64 (regs : Reg64s) (r : Reg64) (v : BitVec 64) :
    regs.set (.low r .W64) v = regs.set64 r v := rfl

theorem bv64_ofInt_add_disp (base : BitVec 64) (d : Int64) :
    BitVec.ofInt 64 (base.toInt + 0 + d.toInt) = base + d.toBitVec := by
  rw [Int.add_zero]
  apply BitVec.eq_of_toInt_eq
  change (BitVec.ofInt 64 (base.toInt + d.toBitVec.toInt)).toInt = (base + d.toBitVec).toInt
  simp [BitVec.toInt_ofInt, BitVec.toInt_add]

theorem bv64_ofInt_add_zero (base : BitVec 64) :
    BitVec.ofInt 64 (base.toInt + 0 + (0 : Int64).toInt) = base := by
  rw [bv64_ofInt_add_disp]; simp

theorem bv64_ofInt_rip_rel (upper lbl off : Int64) :
    BitVec.ofInt 64 (upper.toInt + 0 + (lbl + off - upper).toInt) = lbl.toBitVec + off.toBitVec := by
  change BitVec.ofInt 64 (upper.toBitVec.toInt + 0 + (lbl + off - upper).toInt) = _
  rw [bv64_ofInt_add_disp]
  simp only [Int64.toBitVec_sub, Int64.toBitVec_add]
  bv_omega

theorem bv64_ofInt_rip_rel0 (upper lbl : Int64) :
    BitVec.ofInt 64 (upper.toInt + 0 + (lbl + 0 - upper).toInt) = lbl.toBitVec := by
  rw [bv64_ofInt_rip_rel]; simp

theorem rip_addr_interp {_ : Kraken.Labels} {lbl : Label} {laddr off : Int64}
    (hlbl : Kraken.label? lbl = some laddr)
    (regs : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp _ ⟨.W64⟩
      ⟨some .rip, none, .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩
      regs p = laddr.toBitVec + off.toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, Kraken.Labels.label!_of_label? hlbl]
  exact bv64_ofInt_rip_rel p.upper laddr off

theorem reg_addr_interp {_ : Kraken.Labels} (base : Reg64) (off : Int64)
    (regs : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp _ ⟨.W64⟩
      { base := some (.reg base), idx := none, disp := .int64 off }
      regs p = regs.get64 base + off.toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, bv64_toAddressSize64, BitVec.signed]
  exact bv64_ofInt_add_disp (regs.get64 base) off
