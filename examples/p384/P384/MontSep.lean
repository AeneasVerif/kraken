import P384.AsmB
import P384.MontInstrRules

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.MontCommon

theorem isInfixAt_split_drop {p host : List Directive} {k m : Nat} (hm : m ≤ p.length)
    (hk : p.IsInfixAt host k) : (p.drop m).IsInfixAt host (k + m) := by
  have heq : p.take m ++ p.drop m = p := List.take_append_drop m p
  rw [← heq] at hk
  have h2 := hk.append.2
  rwa [List.length_take, Nat.min_eq_left hm] at h2

theorem isInfixAt_split_take {p host : List Directive} {k len : Nat}
    (hk : p.IsInfixAt host k) : (p.take len).IsInfixAt host k := by
  have heq : p.take len ++ p.drop len = p := List.take_append_drop len p
  rw [← heq] at hk
  exact hk.append.1

theorem isInfixAt_slice {p sub host : List Directive} {k m len : Nat}
    (hm : m ≤ p.length) (hsub : (p.drop m).take len = sub)
    (hk : p.IsInfixAt host k) : sub.IsInfixAt host (k + m) := by
  rw [← hsub]
  exact isInfixAt_split_take (isInfixAt_split_drop hm hk)

theorem get_step {prog p : Program} {k i : Nat} {d : Directive}
    (hk : p.IsInfixAt prog k) (hi : i < p.length) (hd : p[i] = d) :
    prog[k + i]? = some d :=
  List.IsInfixAt.getElem?_eq hk hi hd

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

theorem word64_to_owned {m : DataMem} {a v : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Word64At a v ⋆ R) : m =⋆ Owned 8 a ⋆ R :=
  Owned.intro h (Int.toBytes_length 8 v.toInt)

theorem retcell_to_owned {m : DataMem} {ra : Int64} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ RetCell ra a ⋆ R) : m =⋆ Owned 8 a ⋆ R :=
  Owned.intro h (Int.toBytes_length 8 ra.toBitVec.toInt)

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

theorem step_mov_mr_owned {prog : Program} [WellFormedLayout prog] {k : Nat} {base src : Reg64}
    {off : Int64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg base), none, .int64 off⟩)
        (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Owned 8 (s.regs.get64 base + off.toBitVec) ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word64At (s.regs.get64 base + off.toBitVec) (s.regs.get64 src) ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases Owned.elim hmem with ⟨bs, hlen, hbs⟩
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  rw [Effects.All, get_low64, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact store64_bytes hbs hlen (hk _ (storeInt_bytes hbs hlen))

theorem step_mov_mr_add_owned {prog : Program} [WellFormedLayout prog] {k : Nat}
    {base src : Reg64} {c1 c2 : Int64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg base), none, .add (.int64 c1) (.int64 c2)⟩)
        (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Owned 8 (s.regs.get64 base + (c1 + c2).toBitVec) ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word64At (s.regs.get64 base + (c1 + c2).toBitVec) (s.regs.get64 src) ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases Owned.elim hmem with ⟨bs, hlen, hbs⟩
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  rw [Effects.All, get_low64, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact store64_bytes hbs hlen (hk _ (storeInt_bytes hbs hlen))

theorem ne_of_nodup {l : List Reg64} (h : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) : l[i] ≠ l[j] :=
  fun heq => hij ((List.Nodup.getElem_inj_iff h).mp heq)

end P384.MontCommon
