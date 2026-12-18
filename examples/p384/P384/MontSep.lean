import P384.AsmB
import P384.MontInstrRules
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.MontCommon

theorem sep_mp {m : DataMem} {P Q : DataMem → Prop} (heq : P = Q) (h : P m) : Q m :=
  heq ▸ h

@[simp] theorem get64_set64_self (regs : Reg64s) (r : Reg64) (v : BitVec 64) :
    (regs.set64 r v).get64 r = v := by
  cases r <;> rfl

theorem get64_set64_ne (regs : Reg64s) {r r' : Reg64} (h : r ≠ r') (v : BitVec 64) :
    (regs.set64 r v).get64 r' = regs.get64 r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

theorem limbs6_p0 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At a x.l0 ⋆ (Word64At (a + 8#64) x.l1 ⋆ Word64At (a + 16#64) x.l2 ⋆
      Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

theorem limbs6_p1 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 8#64) x.l1 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 16#64) x.l2 ⋆
      Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

theorem limbs6_p2 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 16#64) x.l2 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
      Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

theorem limbs6_p3 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 24#64) x.l3 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
      Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

theorem limbs6_p4 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 32#64) x.l4 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
      Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

theorem limbs6_p5 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 40#64) x.l5 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
      Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

theorem neg_int64_toBitVec : (-1 : Int64).toBitVec = 0xffffffffffffffff#64 := rfl
theorem zero_int64_toBitVec : (0 : Int64).toBitVec = 0#64 := rfl

theorem norm_off0 (x : BitVec 64) : x + (0 : Int64).toBitVec = x := by simp
theorem norm_off8 (x : BitVec 64) : x + (8 : Int64).toBitVec = x + 8#64 := rfl
theorem norm_off16 (x : BitVec 64) : x + (16 : Int64).toBitVec = x + 16#64 := rfl
theorem norm_off24 (x : BitVec 64) : x + (24 : Int64).toBitVec = x + 24#64 := rfl
theorem norm_off32 (x : BitVec 64) : x + (32 : Int64).toBitVec = x + 32#64 := rfl
theorem norm_off40 (x : BitVec 64) : x + (40 : Int64).toBitVec = x + 40#64 := rfl
theorem norm_off48 (x : BitVec 64) : x + (48 : Int64).toBitVec = x + 48#64 := rfl
theorem norm_off56 (x : BitVec 64) : x + (56 : Int64).toBitVec = x + 56#64 := rfl
theorem norm_off64 (x : BitVec 64) : x + (64 : Int64).toBitVec = x + 64#64 := rfl
theorem norm_off72 (x : BitVec 64) : x + (72 : Int64).toBitVec = x + 72#64 := rfl
theorem norm_off80 (x : BitVec 64) : x + (80 : Int64).toBitVec = x + 80#64 := rfl
theorem norm_off88 (x : BitVec 64) : x + (88 : Int64).toBitVec = x + 88#64 := rfl
theorem norm_off96 (x : BitVec 64) : x + (96 : Int64).toBitVec = x + 96#64 := rfl

theorem norm_add8_0 (x : BitVec 64) : x + ((8 : Int64) + 0).toBitVec = x + 8#64 := rfl
theorem norm_add8_8 (x : BitVec 64) : x + ((8 : Int64) + 8).toBitVec = x + 16#64 := rfl
theorem norm_add8_16 (x : BitVec 64) : x + ((8 : Int64) + 16).toBitVec = x + 24#64 := rfl
theorem norm_add8_24 (x : BitVec 64) : x + ((8 : Int64) + 24).toBitVec = x + 32#64 := rfl
theorem norm_add8_32 (x : BitVec 64) : x + ((8 : Int64) + 32).toBitVec = x + 40#64 := rfl
theorem norm_add8_40 (x : BitVec 64) : x + ((8 : Int64) + 40).toBitVec = x + 48#64 := rfl

theorem owned48_eq (a : BitVec 64) :
    Owned 48 a =
      Owned 8 a ⋆ Owned 8 (a + 8#64) ⋆ Owned 8 (a + 16#64) ⋆
      Owned 8 (a + 24#64) ⋆ Owned 8 (a + 32#64) ⋆ Owned 8 (a + 40#64) := by
  rw [show (48 : Nat) = 8 + 40 from rfl, Owned.split 8 40 a (by omega)]
  rw [show (40 : Nat) = 8 + 32 from rfl, Owned.split 8 32 _ (by omega)]
  rw [show (32 : Nat) = 8 + 24 from rfl, Owned.split 8 24 _ (by omega)]
  rw [show (24 : Nat) = 8 + 16 from rfl, Owned.split 8 16 _ (by omega)]
  rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)]
  have h16 : a + 8#64 + 8#64 = a + 16#64 := by bv_omega
  have h24 : a + 16#64 + 8#64 = a + 24#64 := by bv_omega
  have h32 : a + 24#64 + 8#64 = a + 32#64 := by bv_omega
  have h40 : a + 32#64 + 8#64 = a + 40#64 := by bv_omega
  simp only [h16, h24, h32, h40]
  ac_rfl

theorem owned48_sub_eq (sp : BitVec 64) :
    Owned 48 (sp - 48#64) =
      Owned 8 (sp - 48#64) ⋆ Owned 8 (sp - 40#64) ⋆ Owned 8 (sp - 32#64) ⋆
      Owned 8 (sp - 24#64) ⋆ Owned 8 (sp - 16#64) ⋆ Owned 8 (sp - 8#64) := by
  rw [owned48_eq]
  have h1 : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
  have h2 : sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega
  have h3 : sp - 48#64 + 24#64 = sp - 24#64 := by bv_omega
  have h4 : sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega
  have h5 : sp - 48#64 + 40#64 = sp - 8#64 := by bv_omega
  rw [h1, h2, h3, h4, h5]

theorem words6_to_owned48 {m : DataMem} {a v0 v1 v2 v3 v4 v5 : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Word64At a v0 ⋆ Word64At (a + 8#64) v1 ⋆ Word64At (a + 16#64) v2 ⋆
              Word64At (a + 24#64) v3 ⋆ Word64At (a + 32#64) v4 ⋆ Word64At (a + 40#64) v5 ⋆ R) :
    m =⋆ Owned 48 a ⋆ R := by
  rw [owned48_eq]
  have h0 := word64_to_owned (a := a) (v := v0)
    (R := Word64At (a + 8#64) v1 ⋆ Word64At (a + 16#64) v2 ⋆ Word64At (a + 24#64) v3 ⋆
          Word64At (a + 32#64) v4 ⋆ Word64At (a + 40#64) v5 ⋆ R) (sep_mp (by ac_rfl) h)
  have h1 := word64_to_owned (a := a + 8#64) (v := v1)
    (R := Owned 8 a ⋆ Word64At (a + 16#64) v2 ⋆ Word64At (a + 24#64) v3 ⋆
          Word64At (a + 32#64) v4 ⋆ Word64At (a + 40#64) v5 ⋆ R) (sep_mp (by ac_rfl) h0)
  have h2 := word64_to_owned (a := a + 16#64) (v := v2)
    (R := Owned 8 a ⋆ Owned 8 (a + 8#64) ⋆ Word64At (a + 24#64) v3 ⋆
          Word64At (a + 32#64) v4 ⋆ Word64At (a + 40#64) v5 ⋆ R) (sep_mp (by ac_rfl) h1)
  have h3 := word64_to_owned (a := a + 24#64) (v := v3)
    (R := Owned 8 a ⋆ Owned 8 (a + 8#64) ⋆ Owned 8 (a + 16#64) ⋆
          Word64At (a + 32#64) v4 ⋆ Word64At (a + 40#64) v5 ⋆ R) (sep_mp (by ac_rfl) h2)
  have h4 := word64_to_owned (a := a + 32#64) (v := v4)
    (R := Owned 8 a ⋆ Owned 8 (a + 8#64) ⋆ Owned 8 (a + 16#64) ⋆
          Owned 8 (a + 24#64) ⋆ Word64At (a + 40#64) v5 ⋆ R) (sep_mp (by ac_rfl) h3)
  have h5 := word64_to_owned (a := a + 40#64) (v := v5)
    (R := Owned 8 a ⋆ Owned 8 (a + 8#64) ⋆ Owned 8 (a + 16#64) ⋆
          Owned 8 (a + 24#64) ⋆ Owned 8 (a + 32#64) ⋆ R) (sep_mp (by ac_rfl) h4)
  exact sep_mp (by ac_rfl) h5

theorem limbs6_to_owned48 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) : m =⋆ Owned 48 a ⋆ R :=
  words6_to_owned48 h

theorem reserve112_eq (sp : BitVec 64) :
    Reserve 112 sp =
      Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆
      Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 48#64) := by
  rw [Reserve, show BitVec.ofNat 64 112 = 112#64 from rfl]
  rw [show (112 : Nat) = 8 + 104 from rfl, Owned.split 8 104 _ (by omega)]
  rw [show (104 : Nat) = 48 + 56 from rfl, Owned.split 48 56 _ (by omega)]
  rw [show (56 : Nat) = 8 + 48 from rfl, Owned.split 8 48 _ (by omega)]
  have h1 : sp - 112#64 + BitVec.ofNat 64 8 = sp - 104#64 := by bv_omega
  have h2 : sp - 104#64 + BitVec.ofNat 64 48 = sp - 56#64 := by bv_omega
  have h3 : sp - 56#64 + BitVec.ofNat 64 8 = sp - 48#64 := by bv_omega
  rw [h1, h2, h3]
  ac_rfl

theorem reserve160_eq (sp : BitVec 64) :
    Reserve 160 sp =
      Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆
      Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 48#64) := by
  rw [Reserve, show BitVec.ofNat 64 160 = 160#64 from rfl]
  rw [show (160 : Nat) = 8 + 152 from rfl, Owned.split 8 152 _ (by omega)]
  rw [show (152 : Nat) = 48 + 104 from rfl, Owned.split 48 104 _ (by omega)]
  rw [show (104 : Nat) = 48 + 56 from rfl, Owned.split 48 56 _ (by omega)]
  rw [show (56 : Nat) = 8 + 48 from rfl, Owned.split 8 48 _ (by omega)]
  have h1 : sp - 160#64 + BitVec.ofNat 64 8 = sp - 152#64 := by bv_omega
  have h2 : sp - 152#64 + BitVec.ofNat 64 48 = sp - 104#64 := by bv_omega
  have h3 : sp - 104#64 + BitVec.ofNat 64 48 = sp - 56#64 := by bv_omega
  have h4 : sp - 56#64 + BitVec.ofNat 64 8 = sp - 48#64 := by bv_omega
  rw [h1, h2, h3, h4]
  ac_rfl

theorem step_mov_mr_owned {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {base src : Reg64} {off : Int64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg base), none, .int64 off⟩)
        (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : MachineState → Prop}
    (hmem : s.dmem =⋆ Owned 8 (s.regs.get64 base + off.toBitVec) ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word64At (s.regs.get64 base + off.toBitVec) (s.regs.get64 src) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases Owned.elim hmem with ⟨bs, hlen, hbs⟩
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  rw [Kraken.Effects.All, get_low64, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact store64_bytes hbs hlen (hk _ (storeInt_bytes hbs hlen))

theorem step_mov_mr_add_owned {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {base src : Reg64} {c1 c2 : Int64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg base), none, .add (.int64 c1) (.int64 c2)⟩)
        (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : MachineState → Prop}
    (hmem : s.dmem =⋆ Owned 8 (s.regs.get64 base + (c1 + c2).toBitVec) ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word64At (s.regs.get64 base + (c1 + c2).toBitVec) (s.regs.get64 src) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases Owned.elim hmem with ⟨bs, hlen, hbs⟩
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  rw [Kraken.Effects.All, get_low64, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact store64_bytes hbs hlen (hk _ (storeInt_bytes hbs hlen))

private theorem prog_split_of_slice {p sub : Program} {k : Nat}
    (hdrop : (p.drop k).take sub.length = sub) :
    p = (p.take k ++ sub) ++ p.drop (k + sub.length) := by
  have h1 : sub ++ p.drop (k + sub.length) = p.drop k := by
    rw [← List.drop_drop]
    exact congrArg (· ++ _) hdrop.symm |>.trans (List.take_append_drop sub.length (p.drop k))
  rw [List.append_assoc, h1, List.take_append_drop]

private theorem addrOf_take_len_add {p : Program} [WellFormedLayout p] {k i : Nat}
    (h : k ≤ p.length ∨ i = 0) :
    p.toExecutable.addrOf ((p.take k).length + i) = p.toExecutable.addrOf (k + i) := by
  by_cases hk : k ≤ p.length
  · rw [List.length_take_of_le hk]
  · have hi : i = 0 := h.resolve_left hk
    subst hi
    rw [List.take_of_length_le (by omega), Nat.add_zero, Nat.add_zero]
    simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore]
    have hlen : p.toExecutable.program.length = p.length := by simp [Kraken.Layout.apply]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem embed_slice (pre sub post : Program)
    [layout : WellFormedLayout ((pre ++ sub) ++ post)] {L : Kraken.Labels}
    (Q : MachineState → Prop) (init : MachineState)
    (h : letI := (layout.take (pre ++ sub)).drop pre
         Eventually (step1 sub.toExecutable L) Q init) :
    Eventually (step1 ((pre ++ sub) ++ post).toExecutable L) Q init :=
  letI := layout.take (pre ++ sub)
  Eventually.append_left (pre ++ sub) post Q init
    (Eventually.append_right pre sub Q init h)

private theorem embed_split_start {L : Kraken.Labels} {p₁ sub p₃ : Program}
    [layout : WellFormedLayout ((p₁ ++ sub) ++ p₃)]
    {s : MachineData} {Q : MachineState → Prop}
    (h : letI l₂ := (layout.take (p₁ ++ sub)).drop p₁
         Eventually (step1 sub.toExecutable L) Q ⟨s, l₂.start⟩) :
    Eventually (step1 ((p₁ ++ sub) ++ p₃).toExecutable L) Q
      ⟨s, ((p₁ ++ sub) ++ p₃).toExecutable.addrOf p₁.length⟩ := by
  let l₁₂ : WellFormedLayout (p₁ ++ sub) := layout.take (p₁ ++ sub)
  let l₂ : WellFormedLayout sub := l₁₂.drop p₁
  have hstart : l₂.start = ((p₁ ++ sub) ++ p₃).toExecutable.addrOf p₁.length := by
    have h1 := Kraken.Program.addrOf_drop p₁ sub 0 (l := l₁₂.toLayout)
    have h2 := Kraken.Program.addrOf_take (p₁ ++ sub) p₃ p₁.length (by simp) (l := layout.toLayout)
    rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h1
    exact h1.trans h2
  exact embed_slice p₁ sub p₃ Q _ (hstart ▸ h)

private theorem step_fragment_split {L : Kraken.Labels} {p₁ sub p₃ : Program}
    [layout : WellFormedLayout ((p₁ ++ sub) ++ p₃)]
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], FragmentSpec sub Pre Post L)
    (hp : Pre s)
    (hcont : ∀ s₁, Post s s₁ →
      Eventually (step1 ((p₁ ++ sub) ++ p₃).toExecutable L) post
        ⟨s₁, ((p₁ ++ sub) ++ p₃).toExecutable.addrOf (p₁.length + sub.length)⟩) :
    Eventually (step1 ((p₁ ++ sub) ++ p₃).toExecutable L) post
      ⟨s, ((p₁ ++ sub) ++ p₃).toExecutable.addrOf p₁.length⟩ := by
  let l₁₂ : WellFormedLayout (p₁ ++ sub) := layout.take (p₁ ++ sub)
  let l₂ : WellFormedLayout sub := l₁₂.drop p₁
  have hend : sub.toExecutable.addrOf sub.length =
      ((p₁ ++ sub) ++ p₃).toExecutable.addrOf (p₁.length + sub.length) :=
    (Kraken.Program.addrOf_drop p₁ sub sub.length (l := l₁₂.toLayout)).trans
      (Kraken.Program.addrOf_take (p₁ ++ sub) p₃ (p₁.length + sub.length)
        (by simp) (l := layout.toLayout))
  refine eventually_trans _ _ _ _ (embed_split_start (@hs l₂ s hp)) ?_
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  dsimp only at hpc₁ hp₁
  rw [hpc₁, hend]
  exact hcont s₁ hp₁

theorem step_fragment_slice {L : Kraken.Labels} {p sub : Program} [layout : WellFormedLayout p]
    {k k' : Nat}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], FragmentSpec sub Pre Post L)
    (hp : Pre s)
    (hcont : ∀ s₁, Post s s₁ →
      Eventually (step1 p.toExecutable L) post ⟨s₁, p.toExecutable.addrOf k'⟩)
    (hk' : k + sub.length = k' := by rfl)
    (hdrop : (p.drop k).take sub.length = sub := by rfl) :
    Eventually (step1 p.toExecutable L) post ⟨s, p.toExecutable.addrOf k⟩ := by
  subst hk'
  have h0 : p.toExecutable.addrOf ((p.take k).length) = p.toExecutable.addrOf k :=
    addrOf_take_len_add (i := 0) (Or.inr rfl)
  have hlen : p.toExecutable.addrOf ((p.take k).length + sub.length) =
      p.toExecutable.addrOf (k + sub.length) := by
    refine addrOf_take_len_add ?_
    by_cases hk : k ≤ p.length
    · exact Or.inl hk
    · right
      have : p.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [this, List.take_nil] at hdrop
      simp [← hdrop]
  rw [← h0]
  have hcont' : ∀ s₁, Post s s₁ →
      Eventually (step1 p.toExecutable L) post
        ⟨s₁, p.toExecutable.addrOf ((p.take k).length + sub.length)⟩ := by
    rw [hlen]; exact hcont
  have hsplit := prog_split_of_slice hdrop
  generalize hp₁ : p.take k = p₁ at hsplit hcont' ⊢
  generalize hp₃ : p.drop (k + sub.length) = p₃ at hsplit
  clear hdrop hp₁ hp₃ h0 hlen
  subst hsplit
  exact step_fragment_split hs hp hcont'

private theorem step_call_split {L : Kraken.Labels} {p₁ sub p₃ : Program}
    [layout : WellFormedLayout ((p₁ ++ sub) ++ p₃)] {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], CallSpec sub ra Pre Post (L := L))
    (hp : Pre s)
    (hcont : ∀ s₁, Post s s₁ → post ⟨s₁, ra⟩) :
    Eventually (step1 ((p₁ ++ sub) ++ p₃).toExecutable L) post
      ⟨s, ((p₁ ++ sub) ++ p₃).toExecutable.addrOf p₁.length⟩ := by
  let l₂ : WellFormedLayout sub := (layout.take (p₁ ++ sub)).drop p₁
  refine eventually_weaken _ _ _ _ ?_ (embed_split_start (@hs l₂ s hp))
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  dsimp only at hpc₁ hp₁
  rw [hpc₁]
  exact hcont s₁ hp₁

theorem step_call_slice {L : Kraken.Labels} {p sub : Program} [layout : WellFormedLayout p]
    {k : Nat} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], CallSpec sub ra Pre Post (L := L))
    (hp : Pre s)
    (hcont : ∀ s₁, Post s s₁ → post ⟨s₁, ra⟩)
    (hdrop : (p.drop k).take sub.length = sub := by rfl) :
    Eventually (step1 p.toExecutable L) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have h0 : p.toExecutable.addrOf ((p.take k).length) = p.toExecutable.addrOf k :=
    addrOf_take_len_add (i := 0) (Or.inr rfl)
  rw [← h0]
  have hsplit := prog_split_of_slice hdrop
  generalize hp₁ : p.take k = p₁ at hsplit ⊢
  generalize hp₃ : p.drop (k + sub.length) = p₃ at hsplit
  clear hdrop hp₁ hp₃ h0
  subst hsplit
  exact step_call_split hs hp hcont

private partial def evalListLen (l : Lean.Expr) (acc : Nat := 0) : Lean.MetaM (Option Nat) := do
  let l ← Lean.Meta.whnf l
  match_expr l with
  | List.nil _ => return some acc
  | List.cons _ _ tl => evalListLen tl (acc + 1)
  | List.append _ a b =>
    let some na ← evalListLen a 0 | return none
    evalListLen b (acc + na)
  | _ => return none

private partial def evalNatExpr (e : Lean.Expr) : Lean.MetaM (Option Nat) := do
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b =>
    let some na ← evalNatExpr a | return none
    let some nb ← evalNatExpr b | return none
    return some (na + nb)
  | _ =>
  let e ← Lean.Meta.whnf e
  if let some n := e.rawNatLit? then return some n
  match_expr e with
  | Nat.zero => return some 0
  | Nat.succ a => return (← evalNatExpr a).map (· + 1)
  | Nat.add a b =>
    let some na ← evalNatExpr a | return none
    let some nb ← evalNatExpr b | return none
    return some (na + nb)
  | List.length _ xs => evalListLen xs
  | _ => return none

private def extractGoalPcIdx (goalTy : Lean.Expr) : Lean.MetaM Nat := do
  let goalTy ← Lean.Meta.whnfR (← Lean.instantiateMVars goalTy)
  let args := goalTy.getAppArgs
  unless goalTy.isAppOf ``Eventually && args.size ≥ 4 do
    Lean.throwError m!"kfrag/kret: expected Eventually goal, got {goalTy}"
  let init ← Lean.Meta.whnf (args[args.size - 1]!)
  let some pcExpr := init.find? (fun e => e.isAppOfArity ``Kraken.Executable.addrOf 4)
    | Lean.throwError m!"kfrag/kret: could not find Executable.addrOf in init state {init}"
  let some kVal ← evalNatExpr (pcExpr.getArg! 3)
    | Lean.throwError m!"kfrag/kret: could not reduce index {pcExpr.getArg! 3} to a Nat literal"
  return kVal

private def normalizeGoalPcIdx (mvarId : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
  mvarId.withContext do
    let ty ← Lean.instantiateMVars (← mvarId.getType)
    let ty' ← Lean.Meta.transform ty (pre := fun e => do
      if e.isAppOfArity ``Kraken.Executable.addrOf 4 then
        if let some kVal ← evalNatExpr (e.getArg! 3) then
          return .done (e.withApp fun fn args => Lean.mkAppN fn (args.set! 3 (Lean.mkNatLit kVal)))
      return .continue)
    mvarId.change ty'

theorem step_append_frag {L : Kraken.Labels} {sub rest : Program}
    [layout : WellFormedLayout (sub ++ rest)]
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], FragmentSpec sub Pre Post L)
    (hp : Pre s)
    (hcont : ∀ [l₂ : WellFormedLayout rest], l₂ = layout.drop sub →
      ∀ s₁, Post s s₁ →
        Eventually (step1 rest.toExecutable L) post ⟨s₁, rest.toExecutable.addrOf 0⟩) :
    Eventually (step1 (sub ++ rest).toExecutable L) post ⟨s, (sub ++ rest).toExecutable.addrOf 0⟩ := by
  let l₁ : WellFormedLayout sub := layout.take sub
  let l₂ : WellFormedLayout rest := layout.drop sub
  have hstart : (sub ++ rest).toExecutable.addrOf 0 = l₁.start :=
    (Kraken.Program.addrOf_take sub rest 0 (Nat.zero_le _) (l := layout.toLayout)).symm.trans
      (Kraken.Executable.addrOf_zero (e := sub.toExecutable))
  have hend : sub.toExecutable.addrOf sub.length = rest.toExecutable.addrOf 0 := by
    have h1 := Kraken.Program.addrOf_take sub rest sub.length (Nat.le_refl _) (l := layout.toLayout)
    have h2 := Kraken.Program.addrOf_drop sub rest 0 (l := layout.toLayout)
    rw [Nat.add_zero] at h2
    exact h1.trans h2.symm
  rw [hstart]
  refine eventually_trans _ _ _ _ (Eventually.append_left sub rest _ _ (@hs l₁ s hp)) ?_
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  dsimp only at hpc₁ hp₁
  rw [hpc₁, hend]
  exact Eventually.append_right sub rest post _ (@hcont l₂ rfl s₁ hp₁)

scoped elab "kfrag " hs:term:max hp:term:max : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let kVal ← extractGoalPcIdx (← goal.getType)
  let kStx := Lean.Syntax.mkNumLit (toString kVal)
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    refine step_fragment_slice (k := $kStx) $hs $hp ?_))
  let goal' ← Lean.Elab.Tactic.getMainGoal
  Lean.Elab.Tactic.replaceMainGoal [← normalizeGoalPcIdx goal']

scoped elab "kret " hs:term:max hp:term:max : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let kVal ← extractGoalPcIdx (← goal.getType)
  let kStx := Lean.Syntax.mkNumLit (toString kVal)
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    refine step_call_slice (k := $kStx) $hs $hp ?_))

end P384.MontCommon

namespace P384.MontSep

open P384.MontCommon

scoped macro "dsimp_regs" loc?:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] $[$loc?:location]?)

scoped macro "reg_frame " hs:ident,+ : tactic => do
  let steps ← hs.getElems.mapM fun h =>
    `(tactic| (first | exact $h | (refine Eq.trans (by apply $h <;> decide) ?_; (repeat rw [get64_set64_ne _ (by decide)]))))
  `(tactic| (
    (repeat rw [get64_set64_ne _ (by decide)])
    $[$steps]*
    try rfl))

scoped macro "sep_lift " hp:term:max hm:term:max : term =>
  `(sep_mp ((Std.ExtHashMap.sep_assoc _ _ _).trans (congrArg _ (Std.ExtHashMap.sep_comm _ _)))
    (Std.ExtHashMap.sep_lift_right $hp (sep_mp (Std.ExtHashMap.sep_comm _ _) $hm)))

scoped macro "step_ld_rm " v:term:max h:tactic : tactic =>
  `(tactic| (refine step_mov_rm rfl (val := $v) (by dsimp only [Reg64s.get64]; $h) ?_; dsimp_regs))

scoped macro "step_regs " e:ident : tactic =>
  `(tactic| (refine $e rfl ?_; dsimp_regs))

scoped macro "reg_ne " h:ident : tactic =>
  `(tactic| intro heq <;> cases heq <;>
    simp only [eq_self, or_true, true_or, not_true_eq_false, and_false, false_and] at $h:ident)

scoped macro "simp_reg" : tactic =>
  `(tactic| simp (disch := first | decide | grind) only [get64_set64_self, get64_set64_ne])

scoped macro "simp_reg" " at " h:ident : tactic =>
  `(tactic| simp (disch := first | decide | grind) only [get64_set64_self, get64_set64_ne] at $h:ident)

end P384.MontSep
