import P384AArch64.Asm
import P384AArch64.InstrRules

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open P384.FragTactics
open P384.InstrRules

namespace P384.CommonFrags

/-! ### Kernel-safe `MachineData` / `MachineState` projection lemmas
    Using a free variable `vr` (rather than `s.vregs`) avoids Lean 4's kernel
    `is_def_eq_app` attempting structural congruence on `MachineData.mk r' s.vregs sf m' =?= s`. -/

theorem mk_data_vregs (r : Reg64s) (vr : VRegs) (sf : StatusFlags) (dm : DataMem) :
    (MachineData.mk r vr sf dm).vregs = vr := rfl

theorem mk_state_vregs (r : Reg64s) (vr : VRegs) (sf : StatusFlags) (dm : DataMem) (pc : Int64) :
    (Kraken.MachineState.mk (MachineData.mk r vr sf dm) pc).data.vregs = vr := rfl

theorem mk_data_dmem (r : Reg64s) (vr : VRegs) (sf : StatusFlags) (dm : DataMem) :
    (MachineData.mk r vr sf dm).dmem = dm := rfl

/-! ### Stack frame split & save-slot helpers -/

theorem reserve_split_frame (d1 d2 : Nat) (sp : BitVec 64) (h : d1 + d2 ≤ 2 ^ 64) :
    Reserve (d1 + d2) sp =
      Owned d1 (sp - BitVec.ofNat 64 (d1 + d2)) ⋆ Owned d2 (sp - BitVec.ofNat 64 d2) := by
  dsimp only [Reserve]
  rw [Owned.split d1 d2 _ h]
  congr 2
  bv_omega

abbrev Save64At (a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) : DataMem → Prop :=
  Word64At a w0 ⋆ Word64At (a + 8#64) w1 ⋆
  Word64At (a + 16#64) w2 ⋆ Word64At (a + 24#64) w3 ⋆
  Word64At (a + 32#64) w4 ⋆ Word64At (a + 40#64) w5 ⋆
  Word64At (a + 48#64) w6 ⋆ Word64At (a + 56#64) w7

abbrev Save96At (a w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64) : DataMem → Prop :=
  Word64At a w0 ⋆ Word64At (a + 8#64) w1 ⋆
  Word64At (a + 16#64) w2 ⋆ Word64At (a + 24#64) w3 ⋆
  Word64At (a + 32#64) w4 ⋆ Word64At (a + 40#64) w5 ⋆
  Word64At (a + 48#64) w6 ⋆ Word64At (a + 56#64) w7 ⋆
  Word64At (a + 64#64) w8 ⋆ Word64At (a + 72#64) w9 ⋆
  Word64At (a + 80#64) w10 ⋆ Word64At (a + 88#64) w11

theorem owned64_eq (a : BitVec 64) :
    Owned 64 a =
      Owned 8 a ⋆ Owned 8 (a + 8#64) ⋆ Owned 8 (a + 16#64) ⋆ Owned 8 (a + 24#64) ⋆
      Owned 8 (a + 32#64) ⋆ Owned 8 (a + 40#64) ⋆ Owned 8 (a + 48#64) ⋆ Owned 8 (a + 56#64) := by
  rw [show Owned 64 a = Owned (48 + 16) a from rfl, Owned.split 48 16 a (by omega),
      owned48_eq a, show Owned 16 (a + BitVec.ofNat 64 48) = Owned (8 + 8) (a + BitVec.ofNat 64 48) from rfl,
      Owned.split 8 8 _ (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ac_rfl

theorem owned64_to_save64 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Owned 64 a ⋆ R) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, m =⋆ Save64At a w0 w1 w2 w3 w4 w5 w6 w7 ⋆ R := by
  rw [owned64_eq] at h
  rcases owned8_to_word64 (by ecancel using h) with ⟨w0, h0⟩
  rcases owned8_to_word64 (a := a + 8#64) (by ecancel using h0) with ⟨w1, h1⟩
  rcases owned8_to_word64 (a := a + 16#64) (by ecancel using h1) with ⟨w2, h2⟩
  rcases owned8_to_word64 (a := a + 24#64) (by ecancel using h2) with ⟨w3, h3⟩
  rcases owned8_to_word64 (a := a + 32#64) (by ecancel using h3) with ⟨w4, h4⟩
  rcases owned8_to_word64 (a := a + 40#64) (by ecancel using h4) with ⟨w5, h5⟩
  rcases owned8_to_word64 (a := a + 48#64) (by ecancel using h5) with ⟨w6, h6⟩
  rcases owned8_to_word64 (a := a + 56#64) (by ecancel using h6) with ⟨w7, h7⟩
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, by dsimp only [Save64At]; ecancel using h7⟩

theorem save64_to_owned64 {m : DataMem} {a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    {R : DataMem → Prop} (h : m =⋆ Save64At a w0 w1 w2 w3 w4 w5 w6 w7 ⋆ R) :
    m =⋆ Owned 64 a ⋆ R := by
  rw [owned64_eq]
  dsimp only [Save64At] at h
  have h0 := word64_to_owned (a := a) (v := w0) (by ecancel using h)
  have h1 := word64_to_owned (a := a + 8#64) (v := w1) (by ecancel using h0)
  have h2 := word64_to_owned (a := a + 16#64) (v := w2) (by ecancel using h1)
  have h3 := word64_to_owned (a := a + 24#64) (v := w3) (by ecancel using h2)
  have h4 := word64_to_owned (a := a + 32#64) (v := w4) (by ecancel using h3)
  have h5 := word64_to_owned (a := a + 40#64) (v := w5) (by ecancel using h4)
  have h6 := word64_to_owned (a := a + 48#64) (v := w6) (by ecancel using h5)
  have h7 := word64_to_owned (a := a + 56#64) (v := w7) (by ecancel using h6)
  ecancel using h7

theorem owned96_eq (a : BitVec 64) :
    Owned 96 a =
      Owned 8 a ⋆ Owned 8 (a + 8#64) ⋆ Owned 8 (a + 16#64) ⋆ Owned 8 (a + 24#64) ⋆
      Owned 8 (a + 32#64) ⋆ Owned 8 (a + 40#64) ⋆ Owned 8 (a + 48#64) ⋆ Owned 8 (a + 56#64) ⋆
      Owned 8 (a + 64#64) ⋆ Owned 8 (a + 72#64) ⋆ Owned 8 (a + 80#64) ⋆ Owned 8 (a + 88#64) := by
  rw [show Owned 96 a = Owned (64 + 32) a from rfl, Owned.split 64 32 a (by omega),
      owned64_eq a,
      show Owned 32 (a + BitVec.ofNat 64 64) = Owned (8 + 24) (a + BitVec.ofNat 64 64) from rfl,
      Owned.split 8 24 _ (by omega),
      show Owned 24 (a + BitVec.ofNat 64 64 + BitVec.ofNat 64 8) =
        Owned (8 + 16) (a + BitVec.ofNat 64 64 + BitVec.ofNat 64 8) from rfl,
      Owned.split 8 16 _ (by omega),
      show Owned 16 (a + BitVec.ofNat 64 64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) =
        Owned (8 + 8) (a + BitVec.ofNat 64 64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) from rfl,
      Owned.split 8 8 _ (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ac_rfl

theorem owned96_to_save96 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Owned 96 a ⋆ R) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11,
      m =⋆ Save96At a w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 ⋆ R := by
  rw [owned96_eq] at h
  rcases owned8_to_word64 (by ecancel using h) with ⟨w0, h0⟩
  rcases owned8_to_word64 (a := a + 8#64) (by ecancel using h0) with ⟨w1, h1⟩
  rcases owned8_to_word64 (a := a + 16#64) (by ecancel using h1) with ⟨w2, h2⟩
  rcases owned8_to_word64 (a := a + 24#64) (by ecancel using h2) with ⟨w3, h3⟩
  rcases owned8_to_word64 (a := a + 32#64) (by ecancel using h3) with ⟨w4, h4⟩
  rcases owned8_to_word64 (a := a + 40#64) (by ecancel using h4) with ⟨w5, h5⟩
  rcases owned8_to_word64 (a := a + 48#64) (by ecancel using h5) with ⟨w6, h6⟩
  rcases owned8_to_word64 (a := a + 56#64) (by ecancel using h6) with ⟨w7, h7⟩
  rcases owned8_to_word64 (a := a + 64#64) (by ecancel using h7) with ⟨w8, h8⟩
  rcases owned8_to_word64 (a := a + 72#64) (by ecancel using h8) with ⟨w9, h9⟩
  rcases owned8_to_word64 (a := a + 80#64) (by ecancel using h9) with ⟨w10, h10⟩
  rcases owned8_to_word64 (a := a + 88#64) (by ecancel using h10) with ⟨w11, h11⟩
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, by dsimp only [Save96At]; ecancel using h11⟩

theorem save96_to_owned96 {m : DataMem} {a w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64}
    {R : DataMem → Prop} (h : m =⋆ Save96At a w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 ⋆ R) :
    m =⋆ Owned 96 a ⋆ R := by
  rw [owned96_eq]
  dsimp only [Save96At] at h
  have h0 := word64_to_owned (a := a) (v := w0) (by ecancel using h)
  have h1 := word64_to_owned (a := a + 8#64) (v := w1) (by ecancel using h0)
  have h2 := word64_to_owned (a := a + 16#64) (v := w2) (by ecancel using h1)
  have h3 := word64_to_owned (a := a + 24#64) (v := w3) (by ecancel using h2)
  have h4 := word64_to_owned (a := a + 32#64) (v := w4) (by ecancel using h3)
  have h5 := word64_to_owned (a := a + 40#64) (v := w5) (by ecancel using h4)
  have h6 := word64_to_owned (a := a + 48#64) (v := w6) (by ecancel using h5)
  have h7 := word64_to_owned (a := a + 56#64) (v := w7) (by ecancel using h6)
  have h8 := word64_to_owned (a := a + 64#64) (v := w8) (by ecancel using h7)
  have h9 := word64_to_owned (a := a + 72#64) (v := w9) (by ecancel using h8)
  have h10 := word64_to_owned (a := a + 80#64) (v := w10) (by ecancel using h9)
  have h11 := word64_to_owned (a := a + 88#64) (v := w11) (by ecancel using h10)
  ecancel using h11

/-! ### Reusable 6-limb load/store multi-instruction step lemmas -/

theorem step_ldp6_reg {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {d0 d1 d2 d3 d4 d5 base : XReg} {baseOff : Int64} {x : Limbs6} {R : DataMem → Prop}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .LDP (.low (.reg d0) .W64) (.low (.reg d1) .W64)
      ⟨.low (.reg base) .W64, .imm ⟨.int64 baseOff, none⟩⟩⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .LDP (.low (.reg d2) .W64) (.low (.reg d3) .W64)
      ⟨.low (.reg base) .W64, .imm ⟨.int64 (baseOff + 16), none⟩⟩⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .LDP (.low (.reg d4) .W64) (.low (.reg d5) .W64)
      ⟨.low (.reg base) .W64, .imm ⟨.int64 (baseOff + 32), none⟩⟩⟩))
    (hne0 : d0 ≠ base := by decide) (hne1 : d1 ≠ base := by decide)
    (hne2 : d2 ≠ base := by decide) (hne3 : d3 ≠ base := by decide)
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆ Limbs6At ((r.getXReg base).toBitVec + baseOff.toBitVec) x ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨(((((r.setXReg d0 x.l0).setXReg d1 x.l1).setXReg d2 x.l2).setXReg d3 x.l3).setXReg d4 x.l4).setXReg d5 x.l5,
        vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  dsimp only [Limbs6At] at hmem
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmem
  refine step_ldp_reg h0 (v1 := x.l0) (v2 := x.l1) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldp_reg h1 (v1 := x.l2) (v2 := x.l3)
    (by rw [getXReg_setXReg_ne _ hne1, getXReg_setXReg_ne _ hne0, Int64.toBitVec_add]
        simp only [BitVec.add_assoc, BitVec.reduceAdd,
          show (16 : Int64).toBitVec = 16#64 from rfl]
        ecancel using hmem) ?_
  refine step_ldp_reg h2 (v1 := x.l4) (v2 := x.l5)
    (by rw [getXReg_setXReg_ne _ hne3, getXReg_setXReg_ne _ hne2,
            getXReg_setXReg_ne _ hne1, getXReg_setXReg_ne _ hne0, Int64.toBitVec_add]
        simp only [BitVec.add_assoc, BitVec.reduceAdd,
          show (32 : Int64).toBitVec = 32#64 from rfl]
        ecancel using hmem) ?_
  exact hk

theorem step_stp6_reg {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {s0 s1 s2 s3 s4 s5 base : XReg} {baseOff : Int64} {old : Limbs6} {R : DataMem → Prop}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .STP (.low (.reg s0) .W64) (.low (.reg s1) .W64)
      ⟨.low (.reg base) .W64, .imm ⟨.int64 baseOff, none⟩⟩⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .STP (.low (.reg s2) .W64) (.low (.reg s3) .W64)
      ⟨.low (.reg base) .W64, .imm ⟨.int64 (baseOff + 16), none⟩⟩⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .STP (.low (.reg s4) .W64) (.low (.reg s5) .W64)
      ⟨.low (.reg base) .W64, .imm ⟨.int64 (baseOff + 32), none⟩⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆ Limbs6At ((r.getXReg base).toBitVec + baseOff.toBitVec) old ⋆ R)
    (hk : ∀ m' : DataMem,
      (m' =⋆ Limbs6At ((r.getXReg base).toBitVec + baseOff.toBitVec)
        ⟨(r.getXReg s0).toBitVec, (r.getXReg s1).toBitVec,
         (r.getXReg s2).toBitVec, (r.getXReg s3).toBitVec,
         (r.getXReg s4).toBitVec, (r.getXReg s5).toBitVec⟩ ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, m'⟩, prog.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  dsimp only [Limbs6At] at hmem
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmem
  refine step_stp_reg h0 (old1 := old.l0) (old2 := old.l1) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) fun m1 hm1 => ?_
  refine step_stp_reg h1 (old1 := old.l2) (old2 := old.l3)
    (by rw [Int64.toBitVec_add]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, show (16 : Int64).toBitVec = 16#64 from rfl]
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1
        ecancel using hm1) fun m2 hm2 => ?_
  refine step_stp_reg h2 (old1 := old.l4) (old2 := old.l5)
    (by rw [Int64.toBitVec_add]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, show (32 : Int64).toBitVec = 32#64 from rfl]
        simp only [Int64.toBitVec_add, show (16 : Int64).toBitVec = 16#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at hm2
        ecancel using hm2) fun m3 hm3 => ?_
  refine hk m3 ?_
  dsimp only [Limbs6At] at hm3 ⊢
  simp only [Int64.toBitVec_add,
    show (16 : Int64).toBitVec = 16#64 from rfl,
    show (32 : Int64).toBitVec = 32#64 from rfl,
    BitVec.add_assoc, BitVec.reduceAdd] at hm3 ⊢
  ecancel using hm3

theorem step_ldp6_sp {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {d0 d1 d2 d3 d4 d5 : XReg} {baseOff : Int64} {x : Limbs6} {R : DataMem → Prop}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .LDP (.low (.reg d0) .W64) (.low (.reg d1) .W64)
      ⟨.low .SP .W64, .imm ⟨.int64 baseOff, none⟩⟩⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .LDP (.low (.reg d2) .W64) (.low (.reg d3) .W64)
      ⟨.low .SP .W64, .imm ⟨.int64 (baseOff + 16), none⟩⟩⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .LDP (.low (.reg d4) .W64) (.low (.reg d5) .W64)
      ⟨.low .SP .W64, .imm ⟨.int64 (baseOff + 32), none⟩⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hsp : r.SP.toBitVec.toNat % 16 = 0)
    (hmem : dm =⋆ Limbs6At (r.SP.toBitVec + baseOff.toBitVec) x ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨(((((r.setXReg d0 x.l0).setXReg d1 x.l1).setXReg d2 x.l2).setXReg d3 x.l3).setXReg d4 x.l4).setXReg d5 x.l5,
        vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  dsimp only [Limbs6At] at hmem
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmem
  refine step_ldp_sp h0 hsp (v1 := x.l0) (v2 := x.l1) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldp_sp h1 (by simp_xreg; exact hsp) (v1 := x.l2) (v2 := x.l3)
    (by simp_xreg; rw [Int64.toBitVec_add]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, show (16 : Int64).toBitVec = 16#64 from rfl]
        ecancel using hmem) ?_
  refine step_ldp_sp h2 (by simp_xreg; exact hsp) (v1 := x.l4) (v2 := x.l5)
    (by simp_xreg; rw [Int64.toBitVec_add]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, show (32 : Int64).toBitVec = 32#64 from rfl]
        ecancel using hmem) ?_
  exact hk

/-! ### Reusable AAPCS64 Prologue / Epilogue Fragments -/

def save64Prologue : Program := p384_slice 15 5
def restore64Epilogue : Program := p384_slice 42 5
def restore64EpilogueFP : Program := p384_slice 26 6
def save96Prologue : Program := p384_slice 723 7
def restore96EpiloguePoint : Program := p384_slice 862 8
def restore96EpilogueOrd : Program := p384_slice 1672 7

theorem save64Prologue_spec (L : Labels) [WellFormedLayout save64Prologue] (R : DataMem → Prop) :
    FragmentSpec save64Prologue
      (fun t => EntryAligned t ∧ t.dmem =⋆ Owned 64 (t.regs.SP.toBitVec - 64#64) ⋆ R)
      (fun t s =>
        s.regs = (t.regs.setRegOrSp64 .SP (t.regs.SP.toBitVec - 64#64)).setXReg .X29 (t.regs.SP.toBitVec - 64#64) ∧
        s.vregs = t.vregs ∧
        s.dmem =⋆ Save64At (t.regs.SP.toBitVec - 64#64)
          t.regs.X29.toBitVec t.regs.X30.toBitVec
          t.regs.X19.toBitVec t.regs.X20.toBitVec
          t.regs.X21.toBitVec t.regs.X22.toBitVec
          t.regs.X23.toBitVec t.regs.X24.toBitVec ⋆ R) L := by
  rintro t ⟨hsp, hmem⟩
  rw [show Kraken.Layout.start save64Prologue = save64Prologue.toExecutable.addrOf 0 from
    (Kraken.Executable.addrOf_zero (e := save64Prologue.toExecutable)).symm]
  rcases owned64_to_save64 hmem with ⟨w0, w1, w2, w3, w4, w5, w6, w7, hw⟩
  have hsp' : (t.regs.SP.toBitVec - 64#64).toNat % 16 = 0 := aligned16_sub hsp (by decide)
  have hneg64 : (-64 : Int64).toBitVec = -64#64 := rfl
  dsimp only [Save64At] at hw
  refine step_stp_sp_pre (k := 0) rfl hsp (old1 := w0) (old2 := w1)
    (by rw [hneg64, ← BitVec.sub_eq_add_neg]; ecancel using hw) fun m1 hm1 => ?_
  refine step_add_imm (k := 1) rfl ?_
  refine step_stp_sp (k := 2) rfl (by simp_xreg; rw [hneg64, ← BitVec.sub_eq_add_neg]; exact hsp')
    (old1 := w2) (old2 := w3)
    (by simp_xreg; rw [hneg64, ← BitVec.sub_eq_add_neg]
        simp only [show (16 : Int64).toBitVec = 16#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hm1) fun m2 hm2 => ?_
  refine step_stp_sp (k := 3) rfl (by simp_xreg; rw [hneg64, ← BitVec.sub_eq_add_neg]; exact hsp')
    (old1 := w4) (old2 := w5)
    (by simp_xreg; rw [hneg64, ← BitVec.sub_eq_add_neg]
        simp only [show (32 : Int64).toBitVec = 32#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hm2) fun m3 hm3 => ?_
  refine step_stp_sp (k := 4) rfl (by simp_xreg; rw [hneg64, ← BitVec.sub_eq_add_neg]; exact hsp')
    (old1 := w6) (old2 := w7)
    (by simp_xreg; rw [hneg64, ← BitVec.sub_eq_add_neg]
        simp only [show (48 : Int64).toBitVec = 48#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hm3) fun m4 hm4 => ?_
  apply Eventually.done
  refine ⟨congrArg save64Prologue.toExecutable.addrOf rfl, ?_, mk_state_vregs _ _ _ _ _, ?_⟩
  · dsimp only
    rw [setRegOrSp64_reg, hneg64, ← BitVec.sub_eq_add_neg]
    simp only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
  · dsimp only [Save64At] at hm4 ⊢
    simp_xreg at hm4
    dsimp only [Reg64s.getXReg] at hm4
    rw [hneg64, ← BitVec.sub_eq_add_neg] at hm4
    simp only [show (16 : Int64).toBitVec = 16#64 from rfl,
      show (32 : Int64).toBitVec = 32#64 from rfl,
      show (48 : Int64).toBitVec = 48#64 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] at hm4
    ecancel using hm4

theorem restore64Epilogue_spec (L : Labels) [WellFormedLayout restore64Epilogue]
    (ra : Int64) (r29 r19 r20 r21 r22 r23 r24 : BitVec 64) (R : DataMem → Prop) :
    CallSpec restore64Epilogue ra
      (fun s =>
        EntryAligned s ∧
        s.dmem =⋆ Save64At s.regs.SP.toBitVec r29 ra.toBitVec r19 r20 r21 r22 r23 r24 ⋆ R)
      (fun s s' =>
        s'.regs.SP.toBitVec = s.regs.SP.toBitVec + 64#64 ∧
        s'.regs.X19.toBitVec = r19 ∧ s'.regs.X20.toBitVec = r20 ∧
        s'.regs.X21.toBitVec = r21 ∧ s'.regs.X22.toBitVec = r22 ∧
        s'.regs.X23.toBitVec = r23 ∧ s'.regs.X24.toBitVec = r24 ∧
        s'.regs.X25 = s.regs.X25 ∧ s'.regs.X26 = s.regs.X26 ∧
        s'.regs.X27 = s.regs.X27 ∧ s'.regs.X28 = s.regs.X28 ∧
        s'.regs.X29.toBitVec = r29 ∧
        s'.vregs = s.vregs ∧
        s'.dmem =⋆ Owned 64 s.regs.SP.toBitVec ⋆ R) (L := L) := by
  rintro s ⟨hsp, hmem⟩
  dsimp only [CallSpec, Kraken.CallSpec]
  rw [show Kraken.Layout.start restore64Epilogue = restore64Epilogue.toExecutable.addrOf 0 from
    (Kraken.Executable.addrOf_zero (e := restore64Epilogue.toExecutable)).symm]
  dsimp only [Save64At] at hmem
  refine step_ldp_sp (k := 0) rfl hsp (v1 := r19) (v2 := r20)
    (by simp only [show (16 : Int64).toBitVec = 16#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldp_sp (k := 1) rfl (by simp_xreg; exact hsp) (v1 := r21) (v2 := r22)
    (by simp_xreg; simp only [show (32 : Int64).toBitVec = 32#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldp_sp (k := 2) rfl (by simp_xreg; exact hsp) (v1 := r23) (v2 := r24)
    (by simp_xreg; simp only [show (48 : Int64).toBitVec = 48#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldp_sp_post (k := 3) rfl (by simp_xreg; exact hsp) (v1 := r29) (v2 := ra.toBitVec)
    (by simp_xreg; ecancel using hmem) ?_
  refine step_ret (k := 4) rfl (ra := ra) (by simp_xreg) ?_
  refine ⟨rfl, by simp_xreg; rfl,
    by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg,
    by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, mk_state_vregs _ _ _ _ _, ?_⟩
  exact save64_to_owned64 (by dsimp only [Save64At]; ecancel using hmem)

theorem restore64EpilogueFP_spec (L : Labels) [WellFormedLayout restore64EpilogueFP]
    (ra : Int64) (r29 r19 r20 r21 r22 r23 r24 : BitVec 64) (R : DataMem → Prop) :
    CallSpec restore64EpilogueFP ra
      (fun s =>
        s.regs.X29.toBitVec.toNat % 16 = 0 ∧
        s.dmem =⋆ Save64At s.regs.X29.toBitVec r29 ra.toBitVec r19 r20 r21 r22 r23 r24 ⋆ R)
      (fun s s' =>
        s'.regs.SP.toBitVec = s.regs.X29.toBitVec + 64#64 ∧
        s'.regs.X19.toBitVec = r19 ∧ s'.regs.X20.toBitVec = r20 ∧
        s'.regs.X21.toBitVec = r21 ∧ s'.regs.X22.toBitVec = r22 ∧
        s'.regs.X23.toBitVec = r23 ∧ s'.regs.X24.toBitVec = r24 ∧
        s'.regs.X25 = s.regs.X25 ∧ s'.regs.X26 = s.regs.X26 ∧
        s'.regs.X27 = s.regs.X27 ∧ s'.regs.X28 = s.regs.X28 ∧
        s'.regs.X29.toBitVec = r29 ∧
        s'.vregs = s.vregs ∧
        s'.dmem =⋆ Owned 64 s.regs.X29.toBitVec ⋆ R) (L := L) := by
  rintro s ⟨hfp, hmem⟩
  dsimp only [CallSpec, Kraken.CallSpec]
  rw [show Kraken.Layout.start restore64EpilogueFP = restore64EpilogueFP.toExecutable.addrOf 0 from
    (Kraken.Executable.addrOf_zero (e := restore64EpilogueFP.toExecutable)).symm]
  dsimp only [Save64At] at hmem
  refine step_add_imm (k := 0) rfl ?_
  have hsp0 : (s.regs.X29.toBitVec + (0 : Int64).toBitVec) = s.regs.X29.toBitVec := by
    simp [show (0 : Int64).toBitVec = 0#64 from rfl]
  refine step_ldp_reg (k := 1) rfl (v1 := r19) (v2 := r20)
    (by simp_xreg; dsimp only [Reg64s.getXReg]
        simp only [show (16 : Int64).toBitVec = 16#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmem) ?_
  refine step_ldp_reg (k := 2) rfl (v1 := r21) (v2 := r22)
    (by simp_xreg; dsimp only [Reg64s.getXReg]
        simp only [show (32 : Int64).toBitVec = 32#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmem) ?_
  refine step_ldp_reg (k := 3) rfl (v1 := r23) (v2 := r24)
    (by simp_xreg; dsimp only [Reg64s.getXReg]
        simp only [show (48 : Int64).toBitVec = 48#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmem) ?_
  refine step_ldp_sp_post (k := 4) rfl
    (by simp_xreg; dsimp only [Reg64s.getXReg]; rw [hsp0]; exact hfp)
    (v1 := r29) (v2 := ra.toBitVec)
    (by simp_xreg; dsimp only [Reg64s.getXReg]; rw [hsp0]; ecancel using hmem) ?_
  refine step_ret (k := 5) rfl (ra := ra) (by simp_xreg) ?_
  refine ⟨rfl, by simp_xreg; dsimp only [Reg64s.getXReg]; rw [hsp0]; rfl,
    by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg,
    by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, mk_state_vregs _ _ _ _ _, ?_⟩
  exact save64_to_owned64 (by dsimp only [Save64At]; ecancel using hmem)

theorem save96Prologue_spec (L : Labels) [WellFormedLayout save96Prologue] (R : DataMem → Prop) :
    FragmentSpec save96Prologue
      (fun t => EntryAligned t ∧ t.dmem =⋆ Owned 96 (t.regs.SP.toBitVec - 96#64) ⋆ R)
      (fun t s =>
        s.regs = (t.regs.setRegOrSp64 .SP (t.regs.SP.toBitVec - 96#64)).setXReg .X29 (t.regs.SP.toBitVec - 96#64) ∧
        s.vregs = t.vregs ∧
        s.dmem =⋆ Save96At (t.regs.SP.toBitVec - 96#64)
          t.regs.X29.toBitVec t.regs.X30.toBitVec
          t.regs.X19.toBitVec t.regs.X20.toBitVec
          t.regs.X21.toBitVec t.regs.X22.toBitVec
          t.regs.X23.toBitVec t.regs.X24.toBitVec
          t.regs.X25.toBitVec t.regs.X26.toBitVec
          t.regs.X27.toBitVec t.regs.X28.toBitVec ⋆ R) L := by
  rintro t ⟨hsp, hmem⟩
  rw [show Kraken.Layout.start save96Prologue = save96Prologue.toExecutable.addrOf 0 from
    (Kraken.Executable.addrOf_zero (e := save96Prologue.toExecutable)).symm]
  rcases owned96_to_save96 hmem with ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hw⟩
  have hsp' : (t.regs.SP.toBitVec - 96#64).toNat % 16 = 0 := aligned16_sub hsp (by decide)
  have hneg96 : (-96 : Int64).toBitVec = -96#64 := rfl
  dsimp only [Save96At] at hw
  refine step_stp_sp_pre (k := 0) rfl hsp (old1 := w0) (old2 := w1)
    (by rw [hneg96, ← BitVec.sub_eq_add_neg]; ecancel using hw) fun m1 hm1 => ?_
  refine step_add_imm (k := 1) rfl ?_
  refine step_stp_sp (k := 2) rfl (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]; exact hsp')
    (old1 := w2) (old2 := w3)
    (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]
        simp only [show (16 : Int64).toBitVec = 16#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hm1) fun m2 hm2 => ?_
  refine step_stp_sp (k := 3) rfl (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]; exact hsp')
    (old1 := w4) (old2 := w5)
    (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]
        simp only [show (32 : Int64).toBitVec = 32#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hm2) fun m3 hm3 => ?_
  refine step_stp_sp (k := 4) rfl (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]; exact hsp')
    (old1 := w6) (old2 := w7)
    (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]
        simp only [show (48 : Int64).toBitVec = 48#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hm3) fun m4 hm4 => ?_
  refine step_stp_sp (k := 5) rfl (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]; exact hsp')
    (old1 := w8) (old2 := w9)
    (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]
        simp only [show (64 : Int64).toBitVec = 64#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hm4) fun m5 hm5 => ?_
  refine step_stp_sp (k := 6) rfl (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]; exact hsp')
    (old1 := w10) (old2 := w11)
    (by simp_xreg; rw [hneg96, ← BitVec.sub_eq_add_neg]
        simp only [show (80 : Int64).toBitVec = 80#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hm5) fun m6 hm6 => ?_
  apply Eventually.done
  refine ⟨congrArg save96Prologue.toExecutable.addrOf rfl, ?_, mk_state_vregs _ _ _ _ _, ?_⟩
  · dsimp only
    rw [setRegOrSp64_reg, hneg96, ← BitVec.sub_eq_add_neg]
    simp only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
  · dsimp only [Save96At] at hm6 ⊢
    simp_xreg at hm6
    dsimp only [Reg64s.getXReg] at hm6
    rw [hneg96, ← BitVec.sub_eq_add_neg] at hm6
    simp only [show (16 : Int64).toBitVec = 16#64 from rfl,
      show (32 : Int64).toBitVec = 32#64 from rfl,
      show (48 : Int64).toBitVec = 48#64 from rfl,
      show (64 : Int64).toBitVec = 64#64 from rfl,
      show (80 : Int64).toBitVec = 80#64 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] at hm6
    ecancel using hm6

theorem restore96EpiloguePoint_spec (L : Labels) [WellFormedLayout restore96EpiloguePoint]
    (ra : Int64) (r29 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 : BitVec 64) (R : DataMem → Prop) :
    CallSpec restore96EpiloguePoint ra
      (fun s =>
        s.regs.X29.toBitVec.toNat % 16 = 0 ∧
        s.dmem =⋆ Save96At s.regs.X29.toBitVec r29 ra.toBitVec
          r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 ⋆ R)
      (fun s s' =>
        s'.regs.SP.toBitVec = s.regs.X29.toBitVec + 96#64 ∧
        s'.regs.X19.toBitVec = r19 ∧ s'.regs.X20.toBitVec = r20 ∧
        s'.regs.X21.toBitVec = r21 ∧ s'.regs.X22.toBitVec = r22 ∧
        s'.regs.X23.toBitVec = r23 ∧ s'.regs.X24.toBitVec = r24 ∧
        s'.regs.X25.toBitVec = r25 ∧ s'.regs.X26.toBitVec = r26 ∧
        s'.regs.X27.toBitVec = r27 ∧ s'.regs.X28.toBitVec = r28 ∧
        s'.regs.X29.toBitVec = r29 ∧
        s'.vregs = s.vregs ∧
        s'.dmem =⋆ Owned 96 s.regs.X29.toBitVec ⋆ R) (L := L) := by
  rintro s ⟨hfp, hmem⟩
  dsimp only [CallSpec, Kraken.CallSpec]
  rw [show Kraken.Layout.start restore96EpiloguePoint = restore96EpiloguePoint.toExecutable.addrOf 0 from
    (Kraken.Executable.addrOf_zero (e := restore96EpiloguePoint.toExecutable)).symm]
  dsimp only [Save96At] at hmem
  refine step_add_imm (k := 0) rfl ?_
  have hsp0 : (s.regs.X29.toBitVec + (0 : Int64).toBitVec) = s.regs.X29.toBitVec := by
    simp [show (0 : Int64).toBitVec = 0#64 from rfl]
  refine step_ldp_reg (k := 1) rfl (v1 := r19) (v2 := r20)
    (by simp_xreg; dsimp only [Reg64s.getXReg]
        simp only [show (16 : Int64).toBitVec = 16#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmem) ?_
  refine step_ldp_reg (k := 2) rfl (v1 := r21) (v2 := r22)
    (by simp_xreg; dsimp only [Reg64s.getXReg]
        simp only [show (32 : Int64).toBitVec = 32#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmem) ?_
  refine step_ldp_reg (k := 3) rfl (v1 := r23) (v2 := r24)
    (by simp_xreg; dsimp only [Reg64s.getXReg]
        simp only [show (48 : Int64).toBitVec = 48#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmem) ?_
  refine step_ldp_reg (k := 4) rfl (v1 := r25) (v2 := r26)
    (by simp_xreg; dsimp only [Reg64s.getXReg]
        simp only [show (64 : Int64).toBitVec = 64#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmem) ?_
  refine step_ldp_reg (k := 5) rfl (v1 := r27) (v2 := r28)
    (by simp_xreg; dsimp only [Reg64s.getXReg]
        simp only [show (80 : Int64).toBitVec = 80#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmem) ?_
  refine step_ldp_sp_post (k := 6) rfl
    (by simp_xreg; dsimp only [Reg64s.getXReg]; rw [hsp0]; exact hfp)
    (v1 := r29) (v2 := ra.toBitVec)
    (by simp_xreg; dsimp only [Reg64s.getXReg]; rw [hsp0]; ecancel using hmem) ?_
  refine step_ret (k := 7) rfl (ra := ra) (by simp_xreg) ?_
  refine ⟨rfl, by simp_xreg; dsimp only [Reg64s.getXReg]; rw [hsp0]; rfl,
    by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg,
    by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, mk_state_vregs _ _ _ _ _, ?_⟩
  exact save96_to_owned96 (by dsimp only [Save96At]; ecancel using hmem)

theorem restore96EpilogueOrd_spec (L : Labels) [WellFormedLayout restore96EpilogueOrd]
    (ra : Int64) (r29 r30_saved r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 : BitVec 64)
    (R : DataMem → Prop) :
    CallSpec restore96EpilogueOrd ra
      (fun s =>
        EntryAligned s ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Save96At s.regs.SP.toBitVec r29 r30_saved
          r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 ⋆ R)
      (fun s s' =>
        s'.regs.SP.toBitVec = s.regs.SP.toBitVec + 96#64 ∧
        s'.regs.X19.toBitVec = r19 ∧ s'.regs.X20.toBitVec = r20 ∧
        s'.regs.X21.toBitVec = r21 ∧ s'.regs.X22.toBitVec = r22 ∧
        s'.regs.X23.toBitVec = r23 ∧ s'.regs.X24.toBitVec = r24 ∧
        s'.regs.X25.toBitVec = r25 ∧ s'.regs.X26.toBitVec = r26 ∧
        s'.regs.X27.toBitVec = r27 ∧ s'.regs.X28.toBitVec = r28 ∧
        s'.regs.X29.toBitVec = r29 ∧
        s'.vregs = s.vregs ∧
        s'.dmem =⋆ Owned 96 s.regs.SP.toBitVec ⋆ R) (L := L) := by
  rintro s ⟨hsp, hlr, hmem⟩
  dsimp only [CallSpec, Kraken.CallSpec]
  rw [show Kraken.Layout.start restore96EpilogueOrd = restore96EpilogueOrd.toExecutable.addrOf 0 from
    (Kraken.Executable.addrOf_zero (e := restore96EpilogueOrd.toExecutable)).symm]
  dsimp only [Save96At] at hmem
  refine step_ldp_sp (k := 0) rfl hsp (v1 := r19) (v2 := r20)
    (by simp only [show (16 : Int64).toBitVec = 16#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldp_sp (k := 1) rfl (by simp_xreg; exact hsp) (v1 := r21) (v2 := r22)
    (by simp_xreg; simp only [show (32 : Int64).toBitVec = 32#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldp_sp (k := 2) rfl (by simp_xreg; exact hsp) (v1 := r23) (v2 := r24)
    (by simp_xreg; simp only [show (48 : Int64).toBitVec = 48#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldp_sp (k := 3) rfl (by simp_xreg; exact hsp) (v1 := r25) (v2 := r26)
    (by simp_xreg; simp only [show (64 : Int64).toBitVec = 64#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldp_sp (k := 4) rfl (by simp_xreg; exact hsp) (v1 := r27) (v2 := r28)
    (by simp_xreg; simp only [show (80 : Int64).toBitVec = 80#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem) ?_
  refine step_ldr_sp_post (k := 5) rfl (by simp_xreg; exact hsp) (val := r29)
    (by simp_xreg; ecancel using hmem) ?_
  refine step_ret (k := 6) rfl (ra := ra) (by simp_xreg; exact hlr) ?_
  refine ⟨rfl, by simp_xreg; rfl,
    by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg,
    by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, by simp_xreg, mk_state_vregs _ _ _ _ _, ?_⟩
  exact save96_to_owned96 (by dsimp only [Save96At]; ecancel using hmem)

/-! ### Reusable conditional-subtract-`p` + store `[x0]` + `ret` helper
    Shared across `__ecp_nistz384_add_to`, `__ecp_nistz384_mul_mont`, and `__ecp_nistz384_sqr_mont`! -/

theorem step_sub_p_cond_store_ret {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {s0 s1 s2 s3 s4 s5 ctop k1r : XReg}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .ORR_i (.low (.reg .X2) .W64) (.low .XZR .W64) (.int64 4294967295)⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .MOVZ (.low (.reg k1r) .W64) (.int64 1) .LSL0⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .SUBS_s (.low (.reg .X10) .W64) (.low (.reg s0) .W64) ⟨.low (.reg .X2) .W64, 0, .LSL⟩⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .ADCS (.low (.reg .X11) .W64) (.low (.reg s1) .W64) (.low (.reg .X2) .W64)⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .ADCS (.low (.reg .X12) .W64) (.low (.reg s2) .W64) (.low (.reg k1r) .W64)⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .ADCS (.low (.reg .X13) .W64) (.low (.reg s3) .W64) (.low .XZR .W64)⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .ADCS (.low (.reg .X14) .W64) (.low (.reg s4) .W64) (.low .XZR .W64)⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .ADCS (.low (.reg .X15) .W64) (.low (.reg s5) .W64) (.low .XZR .W64)⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .SBCS (.low .XZR .W64) (.low (.reg ctop) .W64) (.low .XZR .W64)⟩))
    (h9  : prog[k + 9]?  = some (.instr ⟨.W64, .CSEL (.low (.reg .X22) .W64) (.low (.reg s5) .W64) (.low (.reg .X15) .W64) .CC⟩))
    (h10 : prog[k + 10]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X21) .W64) (.low (.reg s4) .W64) (.low (.reg .X14) .W64) .CC⟩))
    (h11 : prog[k + 11]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X20) .W64) (.low (.reg s3) .W64) (.low (.reg .X13) .W64) .CC⟩))
    (h12 : prog[k + 12]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X19) .W64) (.low (.reg s2) .W64) (.low (.reg .X12) .W64) .CC⟩))
    (h13 : prog[k + 13]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X17) .W64) (.low (.reg s1) .W64) (.low (.reg .X11) .W64) .CC⟩))
    (h14 : prog[k + 14]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X16) .W64) (.low (.reg s0) .W64) (.low (.reg .X10) .W64) .CC⟩))
    (h15 : prog[k + 15]? = some (.instr ⟨.W64, .STP (.low (.reg .X16) .W64) (.low (.reg .X17) .W64) ⟨.low (.reg .X0) .W64, .imm ⟨.int64 0, none⟩⟩⟩))
    (h16 : prog[k + 16]? = some (.instr ⟨.W64, .STP (.low (.reg .X19) .W64) (.low (.reg .X20) .W64) ⟨.low (.reg .X0) .W64, .imm ⟨.int64 16, none⟩⟩⟩))
    (h17 : prog[k + 17]? = some (.instr ⟨.W64, .STP (.low (.reg .X21) .W64) (.low (.reg .X22) .W64) ⟨.low (.reg .X0) .W64, .imm ⟨.int64 32, none⟩⟩⟩))
    (h18 : prog[k + 18]? = some (.instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩))
    -- Distinctness side conditions (all discharged automatically by `decide`)
    (hdisj :
      s0 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X17, .X19, .X20, .X21, .X22] ∧
      s1 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X19, .X20, .X21, .X22] ∧
      s2 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X20, .X21, .X22] ∧
      s3 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X21, .X22] ∧
      s4 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15, .X22] ∧
      s5 ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15] ∧
      ctop ∉ [.X2, k1r, .X10, .X11, .X12, .X13, .X14, .X15] ∧
      k1r ∉ [.X0, .X2, .X10, .X11, .X12, .X13, .X14, .X15, .X24, .X25, .X26, .X27, .X28, .X29, .X30] := by decide)
    {s : MachineData} {c1 : Bool} {old : Limbs6} {ra : Int64} {R : DataMem → Prop}
    {post : @Post MachineState}
    (hctop : (s.regs.getXReg ctop).toBitVec = BitVec.ofNat 64 c1.toNat)
    (hlr : s.regs.X30.toBitVec = ra.toBitVec)
    (hmem : s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
    (hk : ∀ (t : Limbs6) (c5 : Bool) (st : StatusFlags) (m' : DataMem),
      let sum : Limbs6 :=
        ⟨(s.regs.getXReg s0).toBitVec, (s.regs.getXReg s1).toBitVec,
         (s.regs.getXReg s2).toBitVec, (s.regs.getXReg s3).toBitVec,
         (s.regs.getXReg s4).toBitVec, (s.regs.getXReg s5).toBitVec⟩
      let lo : Bool := !c1 && !c5
      let res : Limbs6 := if lo then sum else t
      ((t.toNat : ℤ) - (if !c5 then (2 ^ 384 : ℤ) else 0) = (sum.toNat : ℤ) - (p : ℤ)) →
      (m' =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R) →
      ∀ s' : MachineData,
        RegLimbs s'.regs = res →
        InternalCC.SavedBase s s' →
        (∀ r : XReg, r ∈ [.X3, .X4, .X5, .X6, .X7, .X8, .X9] → r ≠ k1r → s'.regs.getXReg r = s.regs.getXReg r) →
        s'.dmem = m' →
        post ⟨s', ra⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases hdisj with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hct, hk1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs0 hs1 hs2 hs3 hs4 hs5 hct hk1
  rcases hs0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hs1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hs2 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases hs3 with ⟨_, _, _, _, _, _, _, _, _, _⟩
  rcases hs4 with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases hs5 with ⟨_, _, _, _, _, _, _, _⟩
  rcases hct with ⟨_, _, _, _, _, _, _, _⟩
  rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  let v0 := (s.regs.getXReg s0).toBitVec
  let v1 := (s.regs.getXReg s1).toBitVec
  let v2 := (s.regs.getXReg s2).toBitVec
  let v3 := (s.regs.getXReg s3).toBitVec
  let v4 := (s.regs.getXReg s4).toBitVec
  let v5 := (s.regs.getXReg s5).toBitVec
  refine step_orr_ri h0 ?_
  refine step_movz h1 ?_
  refine step_subs_rr h2 fun t0 c0 st0 hst0 ht0 => ?_
  refine step_adcs_rr h3 fun t1 c1' st1 hst1 ht1 => ?_
  refine step_adcs_rr h4 fun t2 c2 st2 hst2 ht2 => ?_
  refine step_adcs_rr h5 fun t3 c3 st3 hst3 ht3 => ?_
  refine step_adcs_rr h6 fun t4 c4 st4 hst4 ht4 => ?_
  refine step_adcs_rr h7 fun t5 c5 st5 hst5 ht5 => ?_
  refine step_sbcs_rr h8 fun _ cf stf hstf hcf _ => ?_
  refine step_csel h9 ?_
  refine step_csel h10 ?_
  refine step_csel h11 ?_
  refine step_csel h12 ?_
  refine step_csel h13 ?_
  refine step_csel h14 ?_
  -- Clean up the final carry flag condition `(!stf.c) = (!c1 && !c5)`
  have hlo_eq : CondCode.CC.interp stf = (!c1 && !c5) := by
    dsimp only [CondCode.interp]
    rw [hstf, hcf, hst5]
    simp_xreg
    rw [hctop]
    exact sbcs_bit_zero_lo c1 c5
  -- Clean up the 6 subtraction-of-p equations
  have hk2 : (0#64 ||| (4294967295 : Int64).toBitVec) = 0xffffffff#64 := by decide
  have hk1v : (((1 : Int64).toBitVec &&& 0xFFFF#64) <<< (MovShift.LSL0 (w := .W64)).toNat) = 1#64 := by decide
  have hsubp : ((Limbs6.mk t0 t1 t2 t3 t4 t5).toNat : ℤ) - (if !c5 then (2 ^ 384 : ℤ) else 0) =
      ((Limbs6.mk v0 v1 v2 v3 v4 v5).toNat : ℤ) - (p : ℤ) := by
    apply sub_p_aarch64_telescope (c0 := c0) (c1 := c1') (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5)
    · simp_xreg at ht0; rw [hk2] at ht0; exact ht0
    · simp_xreg at ht1; rw [hk2, hst0] at ht1; exact ht1
    · simp_xreg at ht2; rw [hk1v, hst1] at ht2; exact ht2
    · simp_xreg at ht3; rw [hst2] at ht3; exact ht3
    · simp_xreg at ht4; rw [hst3] at ht4; exact ht4
    · simp_xreg at ht5; rw [hst4] at ht5; exact ht5
  -- Now store to `[x0]` and return
  refine step_stp6_reg h15 (by simpa using h16) (by simpa using h17) (old := old)
    (by simp_xreg
        dsimp only [Reg64s.getXReg]
        simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hmem)
    fun m' hm' => ?_
  refine step_ret h18 (ra := ra)
    (by simp_xreg; exact hlr) ?_
  refine hk ⟨t0, t1, t2, t3, t4, t5⟩ c5 stf m' hsubp ?_ _ ?_ ?_ ?_ rfl
  · simp_xreg at hm'
    dsimp only [Reg64s.getXReg] at hm'
    rw [hlo_eq] at hm'
    simp only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm'
    cases hlo : (!c1 && !c5) <;> simp only [hlo, Bool.false_eq_true, ↓reduceIte] at hm' ⊢ <;> exact hm'
  · dsimp only [RegLimbs]
    simp_xreg
    rw [hlo_eq]
    cases hlo : (!c1 && !c5) <;> simp only [hlo, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · dsimp only [InternalCC.SavedBase]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mk_data_vregs _ _ _ _⟩ <;> (simp_xreg; try rfl)
  · intro r hr hrk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp_xreg; try rfl)

end P384.CommonFrags
