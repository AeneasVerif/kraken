module

public import LeanQbe.T.Rv32.IselProofCore
import LeanQbe.T.OpsLemmas

/-!
# Verified RV32IM Instruction Selection Proofs (`LeanQbe.T.Rv32.IselProof`)

Proves `Kraken.RISCV.Program.wp .rv32im` soundness for instruction selection in
`LeanQbe.T.Rv32.Isel` (building on and publicly re-exporting `LeanQbe.T.Rv32.IselProofCore`):
* `emitUnOp_wp`, `emitBinOp_wp` (operand-load / body / slot-store combinators)
* `emitOp_wp` (all whitelisted `OpCode`s in `rv32SupportedOp`)
* `emitLoadHeap_wp` (byte-safe `.bool`, `i8`, `i16`, `i32`, zero heap-address alignment needed)
* `emitStoreHeap_wp` (`i32` full-word `SW` preserving `MemEmb`)
* `emitParallelMoves_wp` (swap-safe, cycle-free two-phase slot moves)

All proofs are strictly `<= std3` (zero `sorry`, zero `bv_decide`, zero `native_decide`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

private theorem scratchOnly_of_pair {r1 r2 : RegFile 32} {a b : Reg}
    (ha : a ∈ [.t0, .t1, .t2, .t3]) (hb : b ∈ [.t0, .t1, .t2, .t3])
    (h : RegsEqOutside [a, b] r1 r2) : ScratchOnly r1 r2 :=
  regsEqOutside_mono (fun _ hr => by
    simp only [scratchRegs]; simp at hr; rcases hr with rfl | rfl <;> assumption) h

private theorem scratchOnly_of_t3 {r1 r2 : RegFile 32}
    (h : RegsEqOutside [.t3] r1 r2) : ScratchOnly r1 r2 :=
  regsEqOutside_mono (fun _ hr => by simp only [scratchRegs]; simp at hr; subst hr; simp) h

/-! ## 1. Unary and Binary Lowering Combinators (`emitUnOp_wp`, `emitBinOp_wp`) -/

private theorem load_preserves_csrs {s : MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {ret : mw.type → MachineData 32 → Effects 32} {P Q : MachineState 32 → Prop}
    (hret : ∀ v s', s'.csrs = s.csrs → (ret v s').All P → (ret v s').All Q)
    (h : (s.load addr (mw := mw) ret).All P) : (s.load addr (mw := mw) ret).All Q := by
  unfold MachineData.load at h ⊢
  cases ha : (!isAligned mw addr) with
  | true => simp only [ha, ite_true, Kraken.Effects.All] at h
  | false =>
    simp only [ha, Bool.false_eq_true, ite_false, Kraken.Effects.All_require_read_access] at h ⊢
    cases hld : Mem.loadInt s.dmem addr mw.bytes with
    | some i => rw [hld] at h; exact hret _ s rfl h
    | none => rw [hld] at h; exact False.elim h

private theorem store_preserves_csrs {s : MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {v : mw.type} {ret : MachineData 32 → Effects 32} {P Q : MachineState 32 → Prop}
    (hret : ∀ s', s'.csrs = s.csrs → (ret s').All P → (ret s').All Q)
    (h : (s.store addr (mw := mw) v ret).All P) : (s.store addr (mw := mw) v ret).All Q := by
  unfold MachineData.store at h ⊢
  cases ha : (!isAligned mw addr) with
  | true => simp only [ha, ite_true, Kraken.Effects.All] at h
  | false =>
    simp only [ha, Bool.false_eq_true, ite_false, Kraken.Effects.All_require_write_access] at h ⊢
    cases hld : Mem.loadInt s.dmem addr mw.bytes with
    | some i => rw [hld] at h; exact hret _ rfl h
    | none => rw [hld] at h; exact False.elim h

private theorem op_rv32im_preserves_csrs [Kraken.Labels] (op : Operation)
    (p : Std.Rco Int64) (s : MachineData 32)
    (next : MachineData 32 → Effects 32) (jmp : Int64 → MachineData 32 → Effects 32)
    {P Q : MachineState 32 → Prop}
    (hnext : ∀ s', s'.csrs = s.csrs → (next s').All P → (next s').All Q)
    (hjmp : ∀ a s', s'.csrs = s.csrs → (jmp a s').All P → (jmp a s').All Q)
    (h : (op.interp .rv32im p s next jmp).All P) :
    (op.interp .rv32im p s next jmp).All Q := by
  cases op with
  | LB _ _ | LH _ _ | LW _ _ | LBU _ _ | LHU _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    exact load_preserves_csrs (fun _ s' hc => hnext _ hc) h
  | SB _ _ | SH _ _ | SW _ _ =>
    exact store_preserves_csrs hnext h
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    unfold Operation.interp at h ⊢; dsimp only at h ⊢
    split at h
    · rename_i hcond; simp only [hcond, ite_true]; exact hjmp _ s rfl h
    · rename_i hcond; simp only [hcond]; exact hnext s rfl h
  | JAL _ _ =>
    exact hjmp _ _ rfl h
  | JALR _ _ _ =>
    dsimp only [Operation.interp, Config.rv32im, MachineData.setReg] at h ⊢
    split at h
    · exact False.elim h
    · rename_i hal; simp only [hal]; exact hjmp _ _ rfl h
  | SLLI _ _ shamt | SRLI _ _ shamt | SRAI _ _ shamt =>
    unfold Operation.interp at h ⊢; dsimp only at h ⊢
    cases hsh : decide (shamt < Config.rv32im.bits) with
    | false => simp only [hsh] at h; exact False.elim h
    | true => simp only [hsh] at h ⊢; exact hnext _ rfl h
  | LUI _ _ | AUIPC _ _ | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _
  | ANDI _ _ _ | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _
  | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _ | FENCE | FENCE_I
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ | DIV _ _ _ | DIVU _ _ _
  | REM _ _ _ | REMU _ _ _ =>
    exact hnext _ rfl h
  | LWU _ _ | LD _ _ | SD _ _ | ADDIW _ _ _ | SLLIW _ _ _ | SRLIW _ _ _ | SRAIW _ _ _
  | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _ | MULW _ _ _ | DIVW _ _ _
  | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ | ECALL | EBREAK | CFLUSH_D_L1
  | LR_W _ _ | SC_W _ _ _ | AMO_W _ _ _ _ | MRET | WFI
  | CSRRW _ _ _ | CSRRS _ _ _ | CSRRC _ _ _ | CSRRWI _ _ _ | CSRRSI _ _ _ | CSRRCI _ _ _ =>
    exact False.elim h

private theorem dirs_rv32im_preserves_csrs [Kraken.Labels]
    (ds : List (Kraken.Sized Directive)) (s : MachineData 32) (pc : Int64)
    (ret : Int64 → MachineData 32 → Effects 32) {P Q : MachineState 32 → Prop}
    (hret : ∀ a s', s'.csrs = s.csrs → (ret a s').All P → (ret a s').All Q)
    (h : (Directives.interp .rv32im ds s pc ret).All P) :
    (Directives.interp .rv32im ds s pc ret).All Q := by
  induction ds generalizing s pc with
  | nil => exact hret pc s rfl h
  | cons d ds ih =>
    rcases d with ⟨dir, sz⟩
    cases dir with
    | label _ => exact ih s _ hret h
    | instr ins =>
      exact op_rv32im_preserves_csrs ins.op _ s _ ret
        (fun s' hc => ih s' _ (fun a s'' hc' => hret a s'' (hc'.trans hc))) hret h
    | byteArray bs =>
      unfold Directives.interp Directive.interp at h ⊢
      cases hemp : bs.isEmpty with
      | true => simp only [hemp, ite_true] at h ⊢; exact ih s _ hret h
      | false => simp only [hemp, Bool.false_eq_true, ite_false] at h; exact False.elim h
    | word w _ =>
      cases w with
      | zero => exact ih s _ hret h
      | succ _ => exact False.elim h

private theorem eventually_rv32im_preserves_csrs (e : Executable)
    {P : MachineState 32 → Prop} {st : MachineState 32}
    (h : Eventually (step1 .rv32im e) P st) :
    Eventually (step1 .rv32im e) (fun st' => P st' ∧ st'.data.csrs = st.data.csrs) st := by
  induction h with
  | done st hp => exact .done st ⟨hp, rfl⟩
  | step st mid hstep _ ih =>
    refine .step st (fun st' => mid st' ∧ st'.data.csrs = st.data.csrs) ?_ ?_
    · unfold step1 Executable.step at hstep ⊢
      exact @dirs_rv32im_preserves_csrs e.labels _ st.data st.pc (fun pc s => .done ⟨s, pc⟩)
        mid (fun st' => mid st' ∧ st'.data.csrs = st.data.csrs)
        (fun a s' hc hm => ⟨hm, hc⟩) hstep
    · intro st' ⟨hmid, hc⟩
      exact eventually_weaken _ _ _ _ (fun _ ⟨hp, hc'⟩ => ⟨hp, hc'.trans hc⟩) (ih st' hmid)

section OpCombinators

variable [Host] {Q : MachineData 32 → Prop} {E : Int64 → MachineData 32 → Prop} {s : MachineData 32}

private theorem wp_rv32im_preserves_csrs {p : Program}
    {Q₁ : MachineData 32 → Prop} {E₁ : Int64 → MachineData 32 → Prop} {s₀ : MachineData 32}
    (h : Program.wp .rv32im p Q₁ E₁ s₀) :
    Program.wp .rv32im p (fun s' => Q₁ s' ∧ s'.csrs = s₀.csrs) E₁ s₀ := by
  intro k hk
  refine eventually_weaken _ _ _ _ ?_ (eventually_rv32im_preserves_csrs Host.exe (h k hk))
  rintro st ⟨(⟨ha, hq⟩ | he), hc⟩
  · exact Or.inl ⟨ha, hq, hc⟩
  · exact Or.inr he

/-- Reusable framing combinator for unary `OpCode` lowering (`emitUnOp`). -/
theorem emitUnOp_wp {t u : Ty} {a : Arg K t} {body : List Directive}
    {dstSlot : Nat} {slotOf : Nat → Nat} {code : List Directive}
    (hemit : emitUnOp t a body dstSlot slotOf = some code)
    {slots : List (BitVec 32)} {R : Mem 32 → Prop} {va : Val t} {vr : Val u}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (harg : ArgHolds slots slotOf a va)
    (hdst : dstSlot < slots.length)
    (hbody : ∀ r1 : RegFile 32,
      ScratchOnly s.regs r1 →
      Rv32ValHolds (r1.get .t0) t va →
      Program.wp .rv32im body
        (fun s2 => s2.dmem = s.dmem ∧ ScratchOnly s.regs s2.regs ∧
          Rv32ValHolds (s2.regs.get .t0) u vr) E { s with regs := r1, dmem := s.dmem })
    (hQ : ∀ r' dmem' w, ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dstSlot w) ⋆ R) →
      Rv32ValHolds w u vr →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im code Q E s := by
  unfold emitUnOp at hemit
  cases hc0 : emitLoadArg .t0 t a slotOf with
  | none => simp [hc0] at hemit
  | some c0 =>
    simp only [hc0, Option.some.injEq] at hemit
    subst hemit
    apply Program.wp_append; apply Program.wp_append
    apply emitLoadArg_wp .t0 (by decide) t a slotOf hc0 hsp hmem harg
    intro r1 h1 hv0
    have hscr1 : ScratchOnly s.regs r1 :=
      scratchOnly_of_pair (by simp) (by simp) h1
    apply Program.wp_mono (cfg := .rv32im)
      (Q₁ := fun s2 => (s2.dmem = s.dmem ∧ ScratchOnly s.regs s2.regs ∧
        Rv32ValHolds (s2.regs.get .t0) u vr) ∧ s2.csrs = s.csrs) (E₁ := E)
    · rintro s2 ⟨⟨hdmem2, hscr2, hvr⟩, hcsrs2⟩
      have hsp2 : s2.regs.get .sp = s.regs.get .sp := scratchOnly_sp hscr2
      apply emitStoreSlot_wp .t0 dstSlot (by decide)
        (by rwa [hsp2]) (by rw [hdmem2, hsp2]; exact hmem) hdst
      intro r3 dmem3 h3 hmem3
      have hscr3 : ScratchOnly s.regs r3 :=
        regsEqOutside_trans hscr2
          (scratchOnly_of_t3 h3)
      rw [hsp2] at hmem3
      have hQ' := hQ r3 dmem3 (s2.regs.get .t0) hscr3 hmem3 hvr
      rwa [← hcsrs2] at hQ'
    · exact fun _ _ h => h
    · exact wp_rv32im_preserves_csrs (hbody r1 hscr1 hv0)

/-- Reusable framing combinator for binary `OpCode` lowering (`emitBinOp`). -/
theorem emitBinOp_wp {t u : Ty} {a b : Arg K t} {body : List Directive}
    {dstSlot : Nat} {slotOf : Nat → Nat} {code : List Directive}
    (hemit : emitBinOp t a b body dstSlot slotOf = some code)
    {slots : List (BitVec 32)} {R : Mem 32 → Prop} {va vb : Val t} {vr : Val u}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (ha : ArgHolds slots slotOf a va)
    (hb : ArgHolds slots slotOf b vb)
    (hdst : dstSlot < slots.length)
    (hbody : ∀ r2 : RegFile 32,
      ScratchOnly s.regs r2 →
      Rv32ValHolds (r2.get .t0) t va →
      Rv32ValHolds (r2.get .t1) t vb →
      Program.wp .rv32im body
        (fun s3 => s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
          Rv32ValHolds (s3.regs.get .t0) u vr) E { s with regs := r2, dmem := s.dmem })
    (hQ : ∀ r' dmem' w, ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dstSlot w) ⋆ R) →
      Rv32ValHolds w u vr →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im code Q E s := by
  unfold emitBinOp at hemit
  cases hc0 : emitLoadArg .t0 t a slotOf with
  | none => simp [hc0] at hemit
  | some c0 =>
    cases hc1 : emitLoadArg .t1 t b slotOf with
    | none => simp [hc0, hc1] at hemit
    | some c1 =>
      simp only [hc0, hc1, Option.some.injEq] at hemit
      subst hemit
      apply Program.wp_append; apply Program.wp_append; apply Program.wp_append
      apply emitLoadArg_wp .t0 (by decide) t a slotOf hc0 hsp hmem ha
      intro r1 h1 hv0
      have hscr1 : ScratchOnly s.regs r1 :=
        scratchOnly_of_pair (by simp) (by simp) h1
      have hsp1 : r1.get .sp = s.regs.get .sp := scratchOnly_sp hscr1
      apply emitLoadArg_wp .t1 (by decide) t b slotOf hc1
        (by rwa [hsp1]) (by rw [hsp1]; exact hmem) hb
      intro r2 h2 hv1
      have hscr2 : ScratchOnly s.regs r2 :=
        regsEqOutside_trans hscr1
          (scratchOnly_of_pair (by simp) (by simp) h2)
      have ht0_pres : r2.get .t0 = r1.get .t0 := h2 .t0 (by simp)
      apply Program.wp_mono (cfg := .rv32im)
        (Q₁ := fun s3 => (s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
          Rv32ValHolds (s3.regs.get .t0) u vr) ∧ s3.csrs = s.csrs) (E₁ := E)
      · rintro s3 ⟨⟨hdmem3, hscr3, hvr⟩, hcsrs3⟩
        have hsp3 : s3.regs.get .sp = s.regs.get .sp := scratchOnly_sp hscr3
        apply emitStoreSlot_wp .t0 dstSlot (by decide)
          (by rwa [hsp3]) (by rw [hdmem3, hsp3]; exact hmem) hdst
        intro r4 dmem4 h4 hmem4
        have hscr4 : ScratchOnly s.regs r4 :=
          regsEqOutside_trans hscr3
            (scratchOnly_of_t3 h4)
        rw [hsp3] at hmem4
        have hQ' := hQ r4 dmem4 (s3.regs.get .t0) hscr4 hmem4 hvr
        rwa [← hcsrs3] at hQ'
      · exact fun _ _ h => h
      · exact wp_rv32im_preserves_csrs (hbody r2 hscr2 (by rw [ht0_pres]; exact hv0) hv1)

end OpCombinators

/-! ## 2. Complete `emitOp_wp` Proof for Every Whitelisted `OpCode` -/

private theorem rv32ValHolds_bits_iff {w : BitVec 32} {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32)
    {v : BitVec n} : Rv32ValHolds w (.bits n) v ↔ w = v.zeroExtend 32 := by
  rcases hn with rfl | rfl | rfl <;> simp [Rv32ValHolds, BitVec.zeroExtend]

private theorem scratchOnly_set_t0 {r1 r2 : RegFile 32} (h : ScratchOnly r1 r2) (v : BitVec 32) :
    ScratchOnly r1 (r2.set .t0 v) :=
  regsEqOutside_set h (by simp [scratchRegs])

private theorem scratchOnly_set_t1 {r1 r2 : RegFile 32} (h : ScratchOnly r1 r2) (v : BitVec 32) :
    ScratchOnly r1 (r2.set .t1 v) :=
  regsEqOutside_set h (by simp [scratchRegs])

private theorem scratchOnly_set_t2 {r1 r2 : RegFile 32} (h : ScratchOnly r1 r2) (v : BitVec 32) :
    ScratchOnly r1 (r2.set .t2 v) :=
  regsEqOutside_set h (by simp [scratchRegs])

private theorem rvDiv32_of_defined {a b : BitVec 32} (h : sdivDefined a b = true) :
    rvDiv a b = a.sdiv b := by
  simp only [sdivDefined, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  have h0 : (b == 0#32) = false := beq_eq_false_iff_ne.mpr h.1
  unfold rvDiv
  rw [h0, h.2]
  rfl

private theorem rvRem32_of_defined {a b : BitVec 32} (h : sdivDefined a b = true) :
    rvRem a b = a.srem b := by
  simp only [sdivDefined, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  have h0 : (b == 0#32) = false := beq_eq_false_iff_ne.mpr h.1
  unfold rvRem
  rw [h0, h.2]
  rfl

private theorem w8_16_32_of_beq {n : Nat} (h : ((n == 8 || n == 16) || n == 32) = true) :
    n = 8 ∨ n = 16 ∨ n = 32 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem w8_16_of_beq {n : Nat} (h : (n == 8 || n == 16) = true) :
    n = 8 ∨ n = 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h

private theorem le32_of_w8_16_32 {n : Nat} (h : n = 8 ∨ n = 16 ∨ n = 32) : n ≤ 32 := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem setWidth_setWidth_grow {m k n : Nat} (hmk : m ≤ k) (a : BitVec m) :
    (a.setWidth k).setWidth n = a.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hm : i < m
  · simp [hm, Nat.lt_of_lt_of_le hm hmk]
  · simp [BitVec.getLsbD_of_ge a i (by omega)]

section EmitOpProof

variable [Host] {Q : MachineData 32 → Prop} {E : Int64 → MachineData 32 → Prop} {s : MachineData 32}

private theorem body_arith_wp {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32)
    {op : Operation} {f32 : BitVec 32 → BitVec 32 → BitVec 32} {fn : BitVec n → BitVec n → BitVec n}
    {r2 : RegFile 32} {a b : BitVec n}
    (hop : ∀ r' : RegFile 32,
      Program.wp .rv32im [.instr ⟨op⟩]
        (fun s' => s' =
          { s with regs := r'.set .t0 (f32 (r'.get .t0) (r'.get .t1)), dmem := s.dmem })
        E { s with regs := r', dmem := s.dmem })
    (hf : ((f32 (a.zeroExtend 32) (b.zeroExtend 32)).setWidth n) = fn a b)
    (hscr : ScratchOnly s.regs r2)
    (ha : Rv32ValHolds (r2.get .t0) (.bits n) a)
    (hb : Rv32ValHolds (r2.get .t1) (.bits n) b) :
    Program.wp .rv32im ([.instr ⟨op⟩] ++ emitMaskWidth .t0 n)
      (fun s3 => s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
        Rv32ValHolds (s3.regs.get .t0) (.bits n) (fn a b))
      E { s with regs := r2, dmem := s.dmem } := by
  have ht0 := (rv32ValHolds_bits_iff hn).mp ha
  have ht1 := (rv32ValHolds_bits_iff hn).mp hb
  apply Program.wp_append
  apply Program.wp_mono (cfg := .rv32im) (Q₁ := fun s' =>
    s' = { s with regs := r2.set .t0 (f32 (r2.get .t0) (r2.get .t1)), dmem := s.dmem }) (E₁ := E)
  · rintro _ rfl
    apply emitMaskWidth_wp .t0 (by decide) hn
    simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide), RegFile.set_set_same,
      ht0, ht1, hf]
    exact ⟨trivial, scratchOnly_set_t0 hscr _, (rv32ValHolds_bits_iff hn).mpr rfl⟩
  · exact fun _ _ h => h
  · exact hop r2

private theorem body_bit_bool_wp {op : Operation}
    {f32 : BitVec 32 → BitVec 32 → BitVec 32} {fb : Bool → Bool → Bool}
    {r2 : RegFile 32} {a b : Bool}
    (hop : ∀ r' : RegFile 32,
      Program.wp .rv32im [.instr ⟨op⟩]
        (fun s' => s' =
          { s with regs := r'.set .t0 (f32 (r'.get .t0) (r'.get .t1)), dmem := s.dmem })
        E { s with regs := r', dmem := s.dmem })
    (hf : f32 (BitVec.ofNat 32 a.toNat) (BitVec.ofNat 32 b.toNat) = BitVec.ofNat 32 (fb a b).toNat)
    (hscr : ScratchOnly s.regs r2)
    (ha : Rv32ValHolds (r2.get .t0) .bool a)
    (hb : Rv32ValHolds (r2.get .t1) .bool b) :
    Program.wp .rv32im [.instr ⟨op⟩]
      (fun s3 => s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
        Rv32ValHolds (s3.regs.get .t0) .bool (fb a b))
      E { s with regs := r2, dmem := s.dmem } := by
  apply Program.wp_mono (cfg := .rv32im) (Q₁ := fun s' =>
    s' = { s with regs := r2.set .t0 (f32 (r2.get .t0) (r2.get .t1)), dmem := s.dmem }) (E₁ := E)
  · rintro _ rfl
    refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
    simp only [Rv32ValHolds, RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide)]
    rw [ha, hb, hf]
  · exact fun _ _ h => h
  · exact hop r2

private theorem body_bit_bits_wp {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32)
    {op : Operation} {f32 : BitVec 32 → BitVec 32 → BitVec 32} {fn : BitVec n → BitVec n → BitVec n}
    {r2 : RegFile 32} {a b : BitVec n}
    (hop : ∀ r' : RegFile 32,
      Program.wp .rv32im [.instr ⟨op⟩]
        (fun s' => s' =
          { s with regs := r'.set .t0 (f32 (r'.get .t0) (r'.get .t1)), dmem := s.dmem })
        E { s with regs := r', dmem := s.dmem })
    (hf : f32 (a.zeroExtend 32) (b.zeroExtend 32) = (fn a b).zeroExtend 32)
    (hscr : ScratchOnly s.regs r2)
    (ha : Rv32ValHolds (r2.get .t0) (.bits n) a)
    (hb : Rv32ValHolds (r2.get .t1) (.bits n) b) :
    Program.wp .rv32im [.instr ⟨op⟩]
      (fun s3 => s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
        Rv32ValHolds (s3.regs.get .t0) (.bits n) (fn a b))
      E { s with regs := r2, dmem := s.dmem } := by
  have ht0 := (rv32ValHolds_bits_iff hn).mp ha
  have ht1 := (rv32ValHolds_bits_iff hn).mp hb
  apply Program.wp_mono (cfg := .rv32im) (Q₁ := fun s' =>
    s' = { s with regs := r2.set .t0 (f32 (r2.get .t0) (r2.get .t1)), dmem := s.dmem }) (E₁ := E)
  · rintro _ rfl
    refine ⟨rfl, scratchOnly_set_t0 hscr _, (rv32ValHolds_bits_iff hn).mpr ?_⟩
    rw [RegFile.get_set_same _ (by decide), ht0, ht1, hf]
  · exact fun _ _ h => h
  · exact hop r2

private theorem body_shl_sub_wp {n : Nat} (hn : n = 8 ∨ n = 16)
    {r2 : RegFile 32} {a b : BitVec n}
    (hscr : ScratchOnly s.regs r2)
    (ha : Rv32ValHolds (r2.get .t0) (.bits n) a)
    (hb : Rv32ValHolds (r2.get .t1) (.bits n) b) :
    Program.wp .rv32im (emitMaskShiftAmt n ++ [.instr ⟨.SLL .t0 .t0 .t1⟩] ++ emitMaskWidth .t0 n)
      (fun s3 => s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
        Rv32ValHolds (s3.regs.get .t0) (.bits n) (a <<< (b.toNat % n)))
      E { s with regs := r2, dmem := s.dmem } := by
  have hn32 : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have hn' : n = 8 ∨ n = 16 ∨ n = 32 := hn.imp id Or.inl
  have ht0 := (rv32ValHolds_bits_iff hn').mp ha
  have ht1 := (rv32ValHolds_bits_iff hn').mp hb
  apply Program.wp_append; apply Program.wp_append
  apply emitMaskShiftAmt_wp hn ht1
  apply wp_sll
  apply emitMaskWidth_wp .t0 (by decide) hn'
  have hmod : (BitVec.ofNat 32 (b.toNat % n)).toNat % 32 = b.toNat % n := by
    simp only [BitVec.toNat_ofNat]
    have hlt : b.toNat % n < 32 := by rcases hn with rfl | rfl <;> omega
    rw [Nat.mod_eq_of_lt (by omega : b.toNat % n < 2 ^ 32), Nat.mod_eq_of_lt hlt]
  simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
    RegFile.get_set_same _ (show Reg.t1 ≠ .x0 by decide),
    RegFile.get_set_of_ne _ (show Reg.t1 ≠ .t0 by decide),
    RegFile.set_set_same, ht0, hmod, shl_subword hn32]
  exact ⟨trivial, scratchOnly_set_t0 (scratchOnly_set_t1 hscr _) _,
    (rv32ValHolds_bits_iff hn').mpr rfl⟩

private theorem body_lshr_sub_wp {n : Nat} (hn : n = 8 ∨ n = 16)
    {r2 : RegFile 32} {a b : BitVec n}
    (hscr : ScratchOnly s.regs r2)
    (ha : Rv32ValHolds (r2.get .t0) (.bits n) a)
    (hb : Rv32ValHolds (r2.get .t1) (.bits n) b) :
    Program.wp .rv32im (emitMaskShiftAmt n ++ [.instr ⟨.SRL .t0 .t0 .t1⟩])
      (fun s3 => s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
        Rv32ValHolds (s3.regs.get .t0) (.bits n) (a >>> (b.toNat % n)))
      E { s with regs := r2, dmem := s.dmem } := by
  have hn32 : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have hn' : n = 8 ∨ n = 16 ∨ n = 32 := hn.imp id Or.inl
  have ht0 := (rv32ValHolds_bits_iff hn').mp ha
  have ht1 := (rv32ValHolds_bits_iff hn').mp hb
  apply Program.wp_append
  apply emitMaskShiftAmt_wp hn ht1
  apply wp_srl
  have hmod : (BitVec.ofNat 32 (b.toNat % n)).toNat % 32 = b.toNat % n := by
    simp only [BitVec.toNat_ofNat]
    have hlt : b.toNat % n < 32 := by rcases hn with rfl | rfl <;> omega
    rw [Nat.mod_eq_of_lt (by omega : b.toNat % n < 2 ^ 32), Nat.mod_eq_of_lt hlt]
  refine ⟨rfl, scratchOnly_set_t0 (scratchOnly_set_t1 hscr _) _, (rv32ValHolds_bits_iff hn').mpr ?_⟩
  simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
    RegFile.get_set_same _ (show Reg.t1 ≠ .x0 by decide),
    RegFile.get_set_of_ne _ (show Reg.t1 ≠ .t0 by decide),
    ht0, hmod, lshr_zeroExtend hn32]
  rfl

private theorem body_ashr_sub_wp {n : Nat} (hn : n = 8 ∨ n = 16)
    {r2 : RegFile 32} {a b : BitVec n}
    (hscr : ScratchOnly s.regs r2)
    (ha : Rv32ValHolds (r2.get .t0) (.bits n) a)
    (hb : Rv32ValHolds (r2.get .t1) (.bits n) b) :
    Program.wp .rv32im (emitSextFrom .t0 n ++ emitMaskShiftAmt n ++ [.instr ⟨.SRA .t0 .t0 .t1⟩] ++
        emitMaskWidth .t0 n)
      (fun s3 => s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
        Rv32ValHolds (s3.regs.get .t0) (.bits n) (a.sshiftRight (b.toNat % n)))
      E { s with regs := r2, dmem := s.dmem } := by
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> decide
  have hn32 : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have hn' : n = 8 ∨ n = 16 ∨ n = 32 := hn.imp id Or.inl
  have ht0 := (rv32ValHolds_bits_iff hn').mp ha
  have ht1 := (rv32ValHolds_bits_iff hn').mp hb
  apply Program.wp_append; apply Program.wp_append; apply Program.wp_append
  apply emitSextFrom_wp .t0 (by decide) hn'
  apply emitMaskShiftAmt_wp hn (by rw [RegFile.get_set_of_ne _ (by decide), ht1])
  apply wp_sra
  apply emitMaskWidth_wp .t0 (by decide) hn'
  have hmod : (BitVec.ofNat 32 (b.toNat % n)).toNat % 32 = b.toNat % n := by
    simp only [BitVec.toNat_ofNat]
    have hlt : b.toNat % n < 32 := by rcases hn with rfl | rfl <;> omega
    rw [Nat.mod_eq_of_lt (by omega : b.toNat % n < 2 ^ 32), Nat.mod_eq_of_lt hlt]
  simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
    RegFile.get_set_same _ (show Reg.t1 ≠ .x0 by decide),
    RegFile.get_set_of_ne _ (show Reg.t1 ≠ .t0 by decide),
    RegFile.set_set_same, ht0, setWidth_zeroExtend_eq hn32, hmod, ashr_subword hn0 hn32]
  exact ⟨trivial, scratchOnly_set_t0 (scratchOnly_set_t1 (scratchOnly_set_t0 hscr _) _) _,
    (rv32ValHolds_bits_iff hn').mpr rfl⟩

private theorem body_sdiv_sub_wp {n : Nat} (hn : n = 8 ∨ n = 16)
    {r2 : RegFile 32} {a b : BitVec n} (hdef : sdivDefined a b = true)
    (hscr : ScratchOnly s.regs r2)
    (ha : Rv32ValHolds (r2.get .t0) (.bits n) a)
    (hb : Rv32ValHolds (r2.get .t1) (.bits n) b) :
    Program.wp .rv32im (emitSextFrom .t0 n ++ emitSextFrom .t1 n ++ [.instr ⟨.DIV .t0 .t0 .t1⟩] ++
        emitMaskWidth .t0 n)
      (fun s3 => s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
        Rv32ValHolds (s3.regs.get .t0) (.bits n) (a.sdiv b))
      E { s with regs := r2, dmem := s.dmem } := by
  have hn32 : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have hn' : n = 8 ∨ n = 16 ∨ n = 32 := hn.imp id Or.inl
  have ht0 := (rv32ValHolds_bits_iff hn').mp ha
  have ht1 := (rv32ValHolds_bits_iff hn').mp hb
  apply Program.wp_append; apply Program.wp_append; apply Program.wp_append
  apply emitSextFrom_wp .t0 (by decide) hn'
  apply emitSextFrom_wp .t1 (by decide) hn'
  apply wp_div
  apply emitMaskWidth_wp .t0 (by decide) hn'
  simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
    RegFile.get_set_same _ (show Reg.t1 ≠ .x0 by decide),
    RegFile.get_set_of_ne _ (show Reg.t0 ≠ .t1 by decide),
    RegFile.get_set_of_ne _ (show Reg.t1 ≠ .t0 by decide),
    RegFile.set_set_same, ht0, ht1, setWidth_zeroExtend_eq hn32, sdiv_subword hn a b hdef]
  exact ⟨trivial, scratchOnly_set_t0 (scratchOnly_set_t1 (scratchOnly_set_t0 hscr _) _) _,
    (rv32ValHolds_bits_iff hn').mpr rfl⟩

private theorem body_srem_sub_wp {n : Nat} (hn : n = 8 ∨ n = 16)
    {r2 : RegFile 32} {a b : BitVec n} (hdef : sdivDefined a b = true)
    (hscr : ScratchOnly s.regs r2)
    (ha : Rv32ValHolds (r2.get .t0) (.bits n) a)
    (hb : Rv32ValHolds (r2.get .t1) (.bits n) b) :
    Program.wp .rv32im (emitSextFrom .t0 n ++ emitSextFrom .t1 n ++ [.instr ⟨.REM .t0 .t0 .t1⟩] ++
        emitMaskWidth .t0 n)
      (fun s3 => s3.dmem = s.dmem ∧ ScratchOnly s.regs s3.regs ∧
        Rv32ValHolds (s3.regs.get .t0) (.bits n) (a.srem b))
      E { s with regs := r2, dmem := s.dmem } := by
  have hn32 : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have hn' : n = 8 ∨ n = 16 ∨ n = 32 := hn.imp id Or.inl
  have ht0 := (rv32ValHolds_bits_iff hn').mp ha
  have ht1 := (rv32ValHolds_bits_iff hn').mp hb
  apply Program.wp_append; apply Program.wp_append; apply Program.wp_append
  apply emitSextFrom_wp .t0 (by decide) hn'
  apply emitSextFrom_wp .t1 (by decide) hn'
  apply wp_rem
  apply emitMaskWidth_wp .t0 (by decide) hn'
  simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
    RegFile.get_set_same _ (show Reg.t1 ≠ .x0 by decide),
    RegFile.get_set_of_ne _ (show Reg.t0 ≠ .t1 by decide),
    RegFile.get_set_of_ne _ (show Reg.t1 ≠ .t0 by decide),
    RegFile.set_set_same, ht0, ht1, setWidth_zeroExtend_eq hn32, srem_subword hn a b hdef]
  exact ⟨trivial, scratchOnly_set_t0 (scratchOnly_set_t1 (scratchOnly_set_t0 hscr _) _) _,
    (rv32ValHolds_bits_iff hn').mpr rfl⟩

private theorem emitOp_select_wp (t : Ty) (c : Arg K .bool) (a b : Arg K t)
    (dst : Nat) (slotOf : Nat → Nat) {prog : List Directive}
    (hemit : emitOp (.select t) (c, a, b, ()) [dst] slotOf = some prog)
    {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    {vc : Val .bool} {va vb : Val t}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hc : ArgHolds slots slotOf c vc) (ha : ArgHolds slots slotOf a va)
    (hb : ArgHolds slots slotOf b vb) (hdst' : dst < slots.length)
    (hwp : ∀ r' dmem' w,
      ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dst w) ⋆ R) →
      Rv32ValHolds w t (if vc then va else vb) →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im prog Q E s := by
  dsimp only [emitOp] at hemit
  cases hc0 : emitLoadArg .t0 .bool c slotOf with
  | none => simp [hc0] at hemit
  | some c0 =>
    cases hc1 : emitLoadArg .t1 t a slotOf with
    | none => simp [hc0, hc1] at hemit
    | some c1 =>
      cases hc2 : emitLoadArg .t2 t b slotOf with
      | none => simp [hc0, hc1, hc2] at hemit
      | some c2 =>
        simp only [hc0, hc1, hc2, Option.some.injEq] at hemit
        subst hemit
        apply Program.wp_append; apply Program.wp_append
        apply Program.wp_append; apply Program.wp_append
        apply emitLoadArg_wp .t0 (by decide) .bool c slotOf hc0 hsp hmem hc
        intro r1 h1 hvc
        have hscr1 : ScratchOnly s.regs r1 :=
          scratchOnly_of_pair (by simp) (by simp) h1
        have hsp1 := scratchOnly_sp hscr1
        apply emitLoadArg_wp .t1 (by decide) t a slotOf hc1
          (by rwa [hsp1]) (by rw [hsp1]; exact hmem) ha
        intro r2 h2 hva
        have hscr2 : ScratchOnly s.regs r2 :=
          regsEqOutside_trans hscr1 (scratchOnly_of_pair (by simp) (by simp) h2)
        have hsp2 := scratchOnly_sp hscr2
        have ht0_2 : r2.get .t0 = r1.get .t0 := h2 .t0 (by simp)
        apply emitLoadArg_wp .t2 (by decide) t b slotOf hc2
          (by rwa [hsp2]) (by rw [hsp2]; exact hmem) hb
        intro r3 h3 hvb
        have hscr3 : ScratchOnly s.regs r3 :=
          regsEqOutside_trans hscr2 (scratchOnly_of_pair (by simp) (by simp) h3)
        have ht0_3 : r3.get .t0 = BitVec.ofNat 32 vc.toNat := by
          rw [h3 .t0 (by simp), ht0_2, hvc]
        have ht1_3 : r3.get .t1 = r2.get .t1 := h3 .t1 (by simp)
        apply Program.wp_cons; apply wp_sub
        apply Program.wp_cons; apply wp_xor
        apply Program.wp_cons; apply wp_and
        apply wp_xor
        have hsel : ∀ (x y : BitVec 32),
            y ^^^ ((x ^^^ y) &&& (0#32 - BitVec.ofNat 32 vc.toNat)) =
              if vc then x else y := by
          intro x y
          cases vc
          · simp
          · have hall : (0#32 - BitVec.ofNat 32 true.toNat) = BitVec.allOnes 32 := by decide
            rw [hall, BitVec.and_allOnes, BitVec.xor_comm x y, ← BitVec.xor_assoc,
              BitVec.xor_self, BitVec.zero_xor]
            rfl
        let r4a := r3.set .t0 (0#32 - r3.get .t0)
        let r4b := r4a.set .t1 (r4a.get .t1 ^^^ r4a.get .t2)
        let r4c := r4b.set .t1 (r4b.get .t1 &&& r4b.get .t0)
        let r4 := r4c.set .t0 (r4c.get .t2 ^^^ r4c.get .t1)
        have hscr4 : ScratchOnly s.regs r4 :=
          scratchOnly_set_t0
            (scratchOnly_set_t1 (scratchOnly_set_t1 (scratchOnly_set_t0 hscr3 _) _) _) _
        have hsp4 := scratchOnly_sp hscr4
        change Program.wp .rv32im (emitStoreSlot .t0 dst) Q E { s with regs := r4, dmem := s.dmem }
        apply emitStoreSlot_wp .t0 dst (by decide)
          (by rwa [hsp4]) (by rw [hsp4]; exact hmem) hdst'
        intro r5 dmem5 h5 hmem5
        have hscr5 : ScratchOnly s.regs r5 :=
          regsEqOutside_trans hscr4 (scratchOnly_of_t3 h5)
        rw [hsp4] at hmem5
        apply hwp r5 dmem5 _ hscr5 hmem5
        simp only [r4, r4c, r4b, r4a, RegFile.get_set_same, RegFile.get_set_of_ne,
          ne_eq, reduceCtorEq, not_false_eq_true, ht0_3, ht1_3, hsel]
        cases vc
        · simpa using hvb
        · simpa using hva

/-- Soundness of `emitOp` for every whitelisted `OpCode` in `rv32SupportedOp`:

if `emitOp code args dstSlots slotOf = some prog`, then `code.wp` implies `Program.wp .rv32im prog`,
writing the canonical result word into the destination slot while preserving all other stack
slots, all heap memory in `R`, and all non-scratch registers (`sp`, `ra`, `s0`–`s11`, `a0`–`a7`). -/
theorem emitOp_wp {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg K) sig) (dstSlots : List Nat) (slotOf : Nat → Nat)
    {prog : List Directive}
    (hemit : emitOp code args dstSlots slotOf = some prog)
    {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    {xs : Tup Val sig}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hargs : ArgsHolds slots slotOf args xs)
    (hdst : ∀ d ∈ dstSlots, d < slots.length)
    (hwp : code.wp xs fun res =>
      match rs, res, dstSlots with
      | [rTy], (v, ()), [dst] =>
        ∀ r' dmem' w,
          ScratchOnly s.regs r' →
          (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dst w) ⋆ R) →
          Rv32ValHolds w rTy v →
          Q { s with regs := r', dmem := dmem' }
      | _, _, _ => False) :
    Program.wp .rv32im prog Q E s := by
  cases dstSlots with
  | nil => cases hemit
  | cons dst rest =>
    cases rest with
    | cons _ _ => cases hemit
    | nil =>
      have hdst' : dst < slots.length := hdst dst (by simp)
      cases code with
      | copy t =>
        rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩
        exact emitUnOp_wp hemit hsp hmem hargs.1 hdst'
          (fun r1 hscr1 hv0 => Program.wp_nil ⟨rfl, hscr1, hv0⟩) hwp
      | declassify _ => cases hemit
      | add t =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn := w8_16_32_of_beq hw
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_arith_wp hn (fun _ => wp_add rfl)
                (add_subword (le32_of_w8_16_32 hn) va vb) hscr ha hb) hwp
          · cases hemit
        | bool | float _ | pair _ _ => cases hemit
      | sub t =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn := w8_16_32_of_beq hw
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_arith_wp hn (fun _ => wp_sub rfl)
                (sub_subword (le32_of_w8_16_32 hn) va vb) hscr ha hb) hwp
          · cases hemit
        | bool | float _ | pair _ _ => cases hemit
      | mul t =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn := w8_16_32_of_beq hw
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_arith_wp hn (fun _ => wp_mul rfl)
                (mul_subword (le32_of_w8_16_32 hn) va vb) hscr ha hb) hwp
          · cases hemit
        | bool | float _ | pair _ _ => cases hemit
      | neg t =>
        rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩
        cases t with
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn := w8_16_32_of_beq hw
            exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              have ht0 := (rv32ValHolds_bits_iff hn).mp ha
              apply Program.wp_append; apply wp_sub
              apply emitMaskWidth_wp .t0 (by decide) hn
              simp only [RegFile.get_x0, RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
                RegFile.set_set_same, ht0, neg_subword (le32_of_w8_16_32 hn)]
              exact ⟨trivial, scratchOnly_set_t0 hscr _, (rv32ValHolds_bits_iff hn).mpr rfl⟩) hwp
          · cases hemit
        | bool | float _ | pair _ _ => cases hemit
      | and t =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bool =>
          exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
            (fun _ hscr ha hb => body_bit_bool_wp (fun _ => wp_and rfl)
              (by cases va <;> cases vb <;> decide) hscr ha hb) hwp
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn := w8_16_32_of_beq hw
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_bit_bits_wp hn (fun _ => wp_and rfl)
                (and_zeroExtend va vb) hscr ha hb) hwp
          · cases hemit
        | float _ | pair _ _ => cases hemit
      | or t =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bool =>
          exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
            (fun _ hscr ha hb => body_bit_bool_wp (fun _ => wp_or rfl)
              (by cases va <;> cases vb <;> decide) hscr ha hb) hwp
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn := w8_16_32_of_beq hw
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_bit_bits_wp hn (fun _ => wp_or rfl)
                (or_zeroExtend va vb) hscr ha hb) hwp
          · cases hemit
        | float _ | pair _ _ => cases hemit
      | xor t =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bool =>
          exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
            (fun _ hscr ha hb => body_bit_bool_wp (fun _ => wp_xor rfl)
              (by cases va <;> cases vb <;> decide) hscr ha hb) hwp
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn := w8_16_32_of_beq hw
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_bit_bits_wp hn (fun _ => wp_xor rfl)
                (xor_zeroExtend va vb) hscr ha hb) hwp
          · cases hemit
        | float _ | pair _ _ => cases hemit
      | not t =>
        rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩
        cases t with
        | bool =>
          exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
            apply wp_xori
            refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
            simp only [Rv32ValHolds, RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide)]
            rw [ha]
            cases va <;> decide) hwp
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn := w8_16_32_of_beq hw
            exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              have ht0 := (rv32ValHolds_bits_iff hn).mp ha
              apply Program.wp_append; apply wp_xori
              apply emitMaskWidth_wp .t0 (by decide) hn
              simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
                RegFile.set_set_same, ht0, not_subword (le32_of_w8_16_32 hn)]
              exact ⟨trivial, scratchOnly_set_t0 hscr _, (rv32ValHolds_bits_iff hn).mpr rfl⟩) hwp
          · cases hemit
        | float _ | pair _ _ => cases hemit
      | shl t =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_shl_sub_wp (w8_16_of_beq hw) hscr ha hb) hwp
          · split at hemit
            · next h32 =>
              have hEq : n = 32 := Nat.eq_of_beq_eq_true h32
              subst hEq
              exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst' (fun r2 hscr ha hb => by
                apply wp_sll
                refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
                simp only [Rv32ValHolds,
                  RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide)] at ha hb ⊢
                rw [ha, hb]; rfl) hwp
            · cases hemit
        | bool | float _ | pair _ _ => cases hemit
      | lshr t =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_lshr_sub_wp (w8_16_of_beq hw) hscr ha hb) hwp
          · split at hemit
            · next h32 =>
              have hEq : n = 32 := Nat.eq_of_beq_eq_true h32
              subst hEq
              exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst' (fun r2 hscr ha hb => by
                apply wp_srl
                refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
                simp only [Rv32ValHolds,
                  RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide)] at ha hb ⊢
                rw [ha, hb]; rfl) hwp
            · cases hemit
        | bool | float _ | pair _ _ => cases hemit
      | ashr t =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_ashr_sub_wp (w8_16_of_beq hw) hscr ha hb) hwp
          · split at hemit
            · next h32 =>
              have hEq : n = 32 := Nat.eq_of_beq_eq_true h32
              subst hEq
              exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst' (fun r2 hscr ha hb => by
                apply wp_sra
                refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
                simp only [Rv32ValHolds,
                  RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide)] at ha hb ⊢
                rw [ha, hb]; rfl) hwp
            · cases hemit
        | bool | float _ | pair _ _ => cases hemit
      | udiv n =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        obtain ⟨hbne, hpost⟩ := hwp
        dsimp only [emitOp] at hemit
        split at hemit
        · next hw =>
          have hn := w8_16_32_of_beq hw
          exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
            (fun _ hscr ha hb => body_bit_bits_wp hn (fun _ => wp_divu rfl)
              (udiv_zeroExtend (le32_of_w8_16_32 hn) va vb hbne) hscr ha hb) hpost
        · cases hemit
      | urem n =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        obtain ⟨hbne, hpost⟩ := hwp
        dsimp only [emitOp] at hemit
        split at hemit
        · next hw =>
          have hn := w8_16_32_of_beq hw
          exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
            (fun _ hscr ha hb => body_bit_bits_wp hn (fun _ => wp_remu rfl)
              (urem_zeroExtend (le32_of_w8_16_32 hn) va vb hbne) hscr ha hb) hpost
        · cases hemit
      | sdiv n =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        obtain ⟨hdef, hpost⟩ := hwp
        dsimp only [emitOp] at hemit
        split at hemit
        · next hw =>
          exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
            (fun _ hscr ha hb => body_sdiv_sub_wp (w8_16_of_beq hw) hdef hscr ha hb) hpost
        · split at hemit
          · next h32 =>
            have hEq : n = 32 := Nat.eq_of_beq_eq_true h32
            subst hEq
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_bit_bits_wp (Or.inr (Or.inr rfl)) (fun _ => wp_div rfl)
                (by simpa [BitVec.zeroExtend] using rvDiv32_of_defined hdef) hscr ha hb) hpost
          · cases hemit
      | srem n =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        obtain ⟨hdef, hpost⟩ := hwp
        dsimp only [emitOp] at hemit
        split at hemit
        · next hw =>
          exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
            (fun _ hscr ha hb => body_srem_sub_wp (w8_16_of_beq hw) hdef hscr ha hb) hpost
        · split at hemit
          · next h32 =>
            have hEq : n = 32 := Nat.eq_of_beq_eq_true h32
            subst hEq
            exact emitBinOp_wp hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun _ hscr ha hb => body_bit_bits_wp (Or.inr (Or.inr rfl)) (fun _ => wp_rem rfl)
                (by simpa [BitVec.zeroExtend] using rvRem32_of_defined hdef) hscr ha hb) hpost
          · cases hemit
      | cmp o t m hm =>
        subst hm
        rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
        cases t with
        | bits n =>
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn := w8_16_32_of_beq hw
            exact emitBinOp_wp (u := .bool) (vr := o.evalBits va vb)
              hemit hsp hmem hargs.1 hargs.2.1 hdst'
              (fun r2 hscr ha hb =>
                emitCmp_wp o hn
                  ((rv32ValHolds_bits_iff hn).mp ha) ((rv32ValHolds_bits_iff hn).mp hb)
                  fun r3 h3 hres =>
                  ⟨rfl, regsEqOutside_trans hscr
                    (scratchOnly_of_pair (by simp) (by simp) h3),
                    hres⟩) hwp
          · cases hemit
        | bool | float _ | pair _ _ => cases hemit
      | select t =>
        rcases args with ⟨c, a, b, ⟨⟩⟩; rcases xs with ⟨vc, va, vb, ⟨⟩⟩
        exact emitOp_select_wp t c a b dst slotOf hemit hsp hmem
          hargs.1 hargs.2.1 hargs.2.2.1 hdst' hwp
      | ofBool n =>
        rcases args with ⟨c, ⟨⟩⟩; rcases xs with ⟨vc, ⟨⟩⟩
        dsimp only [emitOp] at hemit
        split at hemit
        · next hw =>
          have hn := w8_16_32_of_beq hw
          rcases hn with rfl | rfl | rfl
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr hc =>
              Program.wp_nil ⟨rfl, hscr, by
                simp only [Rv32ValHolds] at hc ⊢; rw [hc]; cases vc <;> decide⟩) hwp
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr hc =>
              Program.wp_nil ⟨rfl, hscr, by
                simp only [Rv32ValHolds] at hc ⊢; rw [hc]; cases vc <;> decide⟩) hwp
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr hc =>
              Program.wp_nil ⟨rfl, hscr, by exact hc⟩) hwp
        · cases hemit
      | zext m n =>
        rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩
        have hpost := hwp
        dsimp only [emitOp] at hemit
        split at hemit
        · next hcond =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with (⟨rfl, (rfl | rfl) | rfl⟩ | ⟨rfl, rfl | rfl⟩) | ⟨rfl, rfl⟩
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha =>
              Program.wp_nil ⟨rfl, hscr, by
                simp only [Rv32ValHolds, BitVec.zeroExtend] at ha ⊢
                rw [ha, setWidth_setWidth_grow (by decide)]⟩) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha =>
              Program.wp_nil ⟨rfl, hscr, by simpa [Rv32ValHolds, BitVec.zeroExtend] using ha⟩) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha =>
              Program.wp_nil ⟨rfl, hscr, by
                simp only [Rv32ValHolds, BitVec.zeroExtend] at ha ⊢
                rw [ha, setWidth_setWidth_grow (by decide)]⟩) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha =>
              Program.wp_nil ⟨rfl, hscr, by simpa [Rv32ValHolds, BitVec.zeroExtend] using ha⟩) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha =>
              Program.wp_nil ⟨rfl, hscr, by
                simp only [Rv32ValHolds, BitVec.zeroExtend] at ha ⊢
                rw [ha, setWidth_setWidth_grow (by decide)]⟩) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha =>
              Program.wp_nil ⟨rfl, hscr, by
                simp only [Rv32ValHolds, BitVec.zeroExtend] at ha ⊢; rw [ha]⟩) hpost
        · cases hemit
      | sext m n =>
        rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩
        have hpost := hwp
        dsimp only [emitOp] at hemit
        split at hemit
        · next hcond =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              simp only [Rv32ValHolds] at ha
              apply Program.wp_append
              apply emitSextFrom_wp .t0 (by decide) (Or.inl rfl)
              apply emitMaskWidth_wp .t0 (by decide) (Or.inr (Or.inl rfl))
              simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide), RegFile.set_set_same,
                ha, setWidth_zeroExtend_eq (n := 8) (by decide),
                signExtend_setWidth_le (n := 16) (by decide)]
              exact ⟨trivial, scratchOnly_set_t0 hscr _, rfl⟩) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              simp only [Rv32ValHolds] at ha
              apply Program.wp_append
              apply emitSextFrom_wp .t0 (by decide) (Or.inl rfl)
              apply emitMaskWidth_wp .t0 (by decide) (Or.inr (Or.inr rfl))
              simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide), RegFile.set_set_same,
                ha, setWidth_zeroExtend_eq (n := 8) (by decide),
                BitVec.zeroExtend, BitVec.setWidth_eq]
              exact ⟨trivial, scratchOnly_set_t0 hscr _, rfl⟩) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              simp only [Rv32ValHolds] at ha
              apply Program.wp_append
              apply emitSextFrom_wp .t0 (by decide) (Or.inr (Or.inl rfl))
              apply emitMaskWidth_wp .t0 (by decide) (Or.inr (Or.inr rfl))
              simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide), RegFile.set_set_same,
                ha, setWidth_zeroExtend_eq (n := 16) (by decide),
                BitVec.zeroExtend, BitVec.setWidth_eq]
              exact ⟨trivial, scratchOnly_set_t0 hscr _, rfl⟩) hpost
        · cases hemit
      | trunc m n =>
        rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩
        have hpost := hwp
        dsimp only [emitOp] at hemit
        split at hemit
        · next hcond =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with (⟨rfl, (rfl | rfl) | rfl⟩ | ⟨rfl, rfl | rfl⟩) | ⟨rfl, rfl⟩
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              apply emitMaskWidth_wp .t0 (by decide) (Or.inr (Or.inr rfl))
              refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
              simp only [Rv32ValHolds, BitVec.zeroExtend, BitVec.setWidth_eq] at ha ⊢
              rw [RegFile.get_set_same _ (by decide), ha, zeroExtend64_setWidth_le (by decide),
                  BitVec.setWidth_eq]) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              apply emitMaskWidth_wp .t0 (by decide) (Or.inr (Or.inl rfl))
              refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
              simp only [Rv32ValHolds] at ha ⊢
              rw [RegFile.get_set_same _ (by decide), ha,
                zeroExtend64_setWidth_le (by decide)]) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              apply emitMaskWidth_wp .t0 (by decide) (Or.inl rfl)
              refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
              simp only [Rv32ValHolds] at ha ⊢
              rw [RegFile.get_set_same _ (by decide), ha,
                zeroExtend64_setWidth_le (by decide)]) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              apply emitMaskWidth_wp .t0 (by decide) (Or.inr (Or.inl rfl))
              refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
              simp only [Rv32ValHolds] at ha ⊢
              rw [RegFile.get_set_same _ (by decide), ha]) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              apply emitMaskWidth_wp .t0 (by decide) (Or.inl rfl)
              refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
              simp only [Rv32ValHolds] at ha ⊢
              rw [RegFile.get_set_same _ (by decide), ha]) hpost
          · exact emitUnOp_wp hemit hsp hmem hargs.1 hdst' (fun r1 hscr ha => by
              apply emitMaskWidth_wp .t0 (by decide) (Or.inl rfl)
              refine ⟨rfl, scratchOnly_set_t0 hscr _, ?_⟩
              simp only [Rv32ValHolds] at ha ⊢
              rw [RegFile.get_set_same _ (by decide), ha,
                zeroExtend_setWidth_trans (by decide) (by decide)]) hpost
        · cases hemit
      | ternlog _ _ | rotl _ | rotr _ | fshl _ | fshr _ | bswap _ | clz _ | cls _
      | rbit _ | ctz _ | popcnt _ | blend _ _ _ | addc _ | subb _ | umulw _ | smulw _
      | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | mkpair _ _ | unpair _ _ | bitcast _ _ _
      | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
      | pcmpMask _ _ | vmovemask _ | splat _ _ | insertLane _ _ _ | extractLane _ _ _
      | perm128 _ _ | permd _ _
      | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _
      | fcmp _ _ _ _ | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _
      | prefetch _ =>
        cases hemit

end EmitOpProof

/-! ## 3. Heap Load (`emitLoadHeap_wp`) and Heap Store (`emitStoreHeap_wp`) Proofs -/

private theorem testBit_add_mul_two_pow (x y k i : Nat) (hx : x < 2 ^ k) :
    (y * 2 ^ k + x).testBit i = if i < k then x.testBit i else y.testBit (i - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  split
  · next hik =>
    have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      have : k = i + (1 + (k - i - 1)) := by omega
      conv => lhs; rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hmul : y * 2 ^ k + x = x + (y * (2 * 2 ^ (k - i - 1))) * 2 ^ i := by
      rw [hpow]; ac_rfl
    rw [hmul, Nat.add_mul_div_right _ _ hpos]
    have hmod : (x / 2 ^ i + y * (2 * 2 ^ (k - i - 1))) % 2 = (x / 2 ^ i) % 2 := by
      have : y * (2 * 2 ^ (k - i - 1)) = 2 * (y * 2 ^ (k - i - 1)) := by ac_rfl
      rw [this, Nat.add_mul_mod_self_left]
    rw [hmod]
  · next hge =>
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      have : i = k + (i - k) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (y * 2 ^ k + x) / 2 ^ k = y := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hdiv]

private theorem ofInt8_byte_eq (b : UInt8) :
    BitVec.ofInt 8 (b.toNat : Int) = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, UInt8.toNat]
  have hlt : b.toBitVec.toNat < 2 ^ 8 := b.toBitVec.isLt
  have h1 : ((b.toBitVec.toNat : Int) % (2 : Int) ^ 8).toNat = b.toBitVec.toNat := by omega
  exact h1

private theorem byte_testBit_ge8 (b : UInt8) (k : Nat) (hk : 8 ≤ k) :
    b.toNat.testBit k = false := by
  apply Nat.testBit_lt_two_pow
  have h1 : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  have h2 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

private theorem assemble2_eq (b0 b1 : UInt8) :
    ((BitVec.ofInt 8 (b0.toNat : Int)).zeroExtend 32 |||
      ((BitVec.ofInt 8 (b1.toNat : Int)).zeroExtend 32 <<< 8)) =
    (BitVec.ofInt 16 (Int.ofBytes [b0, b1])).zeroExtend 32 := by
  rw [ofInt8_byte_eq, ofInt8_byte_eq]
  have hob : Int.ofBytes [b0, b1] = ((b1.toNat * 2 ^ 8 + b0.toNat : Nat) : Int) := by
    simp [Int.ofBytes]
  have hval : (BitVec.ofInt 16 (Int.ofBytes [b0, b1])).toNat = b1.toNat * 2 ^ 8 + b0.toNat := by
    rw [hob, BitVec.toNat_ofInt]
    have h0 : b0.toNat < 256 := b0.toBitVec.isLt
    have h1 : b1.toNat < 256 := b1.toBitVec.isLt
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  conv => rhs; rw [BitVec.getLsbD, hval,
    testBit_add_mul_two_pow b0.toNat b1.toNat 8 i b0.toBitVec.isLt]
  simp only [BitVec.getLsbD, UInt8.toNat_toBitVec]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 32 by omega, byte_testBit_ge8 b0 i (by omega)]
    · simp [h8, byte_testBit_ge8 b0 i (by omega), byte_testBit_ge8 b1 (i - 8) (by omega)]

private theorem assemble4_eq (b0 b1 b2 b3 : UInt8) :
    (((((BitVec.ofInt 8 (b0.toNat : Int)).zeroExtend 32 |||
        ((BitVec.ofInt 8 (b1.toNat : Int)).zeroExtend 32 <<< 8)) |||
        ((BitVec.ofInt 8 (b2.toNat : Int)).zeroExtend 32 <<< 16)) |||
        ((BitVec.ofInt 8 (b3.toNat : Int)).zeroExtend 32 <<< 24))) =
    BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) := by
  rw [ofInt8_byte_eq, ofInt8_byte_eq, ofInt8_byte_eq, ofInt8_byte_eq]
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hob : Int.ofBytes [b0, b1, b2, b3] =
      ((((b3.toNat * 2 ^ 8 + b2.toNat) * 2 ^ 8 + b1.toNat) * 2 ^ 8 + b0.toNat : Nat) : Int) := by
    simp [Int.ofBytes]
  have hval : (BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3])).toNat =
      ((b3.toNat * 2 ^ 8 + b2.toNat) * 2 ^ 8 + b1.toNat) * 2 ^ 8 + b0.toNat := by
    rw [hob, BitVec.toNat_ofInt]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  conv => rhs; rw [BitVec.getLsbD, hval, testBit_add_mul_two_pow b0.toNat _ 8 i h0]
  simp only [BitVec.getLsbD, UInt8.toNat_toBitVec]
  by_cases hi8 : i < 8
  · simp [hi8, show i < 16 by omega, show i < 24 by omega]
  · conv => rhs; simp only [hi8, ↓reduceIte]; rw [testBit_add_mul_two_pow b1.toNat _ 8 (i - 8) h1]
    by_cases hi16 : i < 16
    · simp [hi8, hi16, show i < 24 by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega,
        byte_testBit_ge8 b0 i (by omega)]
    · have hnot8 : ¬ (i - 8 < 8) := by omega
      conv => rhs; simp only [hnot8, ↓reduceIte]
      conv => rhs; rw [testBit_add_mul_two_pow b2.toNat b3.toNat 8 (i - 8 - 8) h2]
      by_cases hi24 : i < 24
      · simp [hi8, hi16, hi24, show i - 8 - 8 = i - 16 by omega, show i - 16 < 8 by omega,
          show i - 16 < 32 by omega, byte_testBit_ge8 b0 i (by omega),
          byte_testBit_ge8 b1 (i - 8) (by omega)]
      · simp [hi8, hi16, hi24, show ¬ (i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 = i - 24 by omega, show i - 24 < 32 by omega,
          byte_testBit_ge8 b0 i (by omega), byte_testBit_ge8 b1 (i - 8) (by omega),
          byte_testBit_ge8 b2 (i - 16) (by omega)]

private theorem loadInt1_of_get? {m : Mem 32} {a : BitVec 32} {b : UInt8}
    (h : m[a]? = some b) : m.loadInt a 1 = some (b.toNat : Int) := by
  have hlb : m.loadBytes a 1 = some [b] := by
    apply loadBytes_eq_some_iff.mpr
    refine ⟨rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using h
  simp [mem_loadInt_def, hlb, Int.ofBytes]

section HeapProofs

variable [Host] {Q : MachineData 32 → Prop} {E : Int64 → MachineData 32 → Prop} {s : MachineData 32}

/-- Soundness of byte-safe heap load `emitLoadHeap` for `.bool`, `i8`, `i16`, `i32`
under `MemEmb m32 m64`. Requires ZERO alignment assumption on the heap address `addr64`. -/
theorem emitLoadHeap_wp (t : Ty) (addrArg : Arg K i64) (dstSlot : Nat) (slotOf : Nat → Nat)
    {prog : List Directive}
    (hemit : emitLoadHeap t addrArg dstSlot slotOf = some prog)
    {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {R : Mem 32 → Prop}
    {addr64 : BitVec 64} {v : Val t}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32 ⋆ R)
    (hemb : MemEmb m32 m64)
    (harg : ArgHolds slots slotOf addrArg addr64)
    (hload : loadVal m64 t addr64 = some v)
    (hdst : dstSlot < slots.length)
    (hQ : ∀ r' dmem' w, ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dstSlot w) ⋆ Eq m32 ⋆ R) →
      Rv32ValHolds w t v →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im prog Q E s := by
  have hmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R) := by
    rwa [← sep_assoc]
  have hmem_heap : s.dmem =⋆ Eq m32 ⋆ (SlotMem (s.regs.get .sp) slots ⋆ R) := by
    rw [sep_comm_l] at hmem_slots; exact hmem_slots
  have haddr_w : ∀ r1 : RegFile 32, Rv32ValHolds (r1.get .t0) i64 addr64 →
      r1.get .t0 = addr64.setWidth 32 := by
    intro r1 h1
    simp only [Rv32ValHolds] at h1
    rw [h1, zeroExtend64_setWidth_le (by decide), BitVec.setWidth_eq]
  cases t with
  | bool =>
    dsimp only [emitLoadHeap] at hemit
    cases hc : emitLoadArg .t0 i64 addrArg slotOf with
    | none => simp [hc] at hemit
    | some cAddr =>
      simp only [hc, Option.map_some, Option.some.injEq] at hemit
      subst hemit
      obtain ⟨_, bs, hlb, hlen, hdec⟩ := memEmb_loadVal_of_bits hemb (Or.inl rfl) hload
      cases bs with
      | nil => simp [Ty.bytes, Ty.size] at hlen
      | cons b0 rest =>
        cases rest with
        | cons _ _ => simp [Ty.bytes, Ty.size] at hlen
        | nil =>
          have hget0 : m32[addr64.setWidth 32]? = some b0 := by
            have h := (loadBytes_eq_some_iff.mp hlb).2 0 (by decide)
            simpa using h
          have hd0 : s.dmem.loadInt (addr64.setWidth 32) 1 = some (b0.toNat : Int) :=
            loadInt1_of_get? (mem32_get?_of_union hget0 hmem_heap)
          apply Program.wp_append; apply Program.wp_append
          apply emitLoadArg_wp .t0 (by decide) i64 addrArg slotOf hc hsp hmem_slots harg
          intro r1 h1 haddr1
          have hscr1 : ScratchOnly s.regs r1 :=
            scratchOnly_of_pair (by simp) (by simp) h1
          have ht0 := haddr_w r1 haddr1
          apply wp_lbu (z := (b0.toNat : Int))
          · simpa [ht0] using hd0
          · have hscr2 := scratchOnly_set_t0 hscr1 ((BitVec.ofInt 8 (b0.toNat : Int)).zeroExtend 32)
            have hsp2 := scratchOnly_sp hscr2
            apply emitStoreSlot_wp .t0 dstSlot (by decide) (by rwa [hsp2])
              (by rw [hsp2]; exact hmem_slots) hdst
            intro r3 dmem3 h3 hmem3
            have hscr3 : ScratchOnly s.regs r3 :=
              regsEqOutside_trans hscr2
                (scratchOnly_of_t3 h3)
            rw [hsp2, ← sep_assoc] at hmem3
            apply hQ r3 dmem3 _ hscr3 hmem3
            simp only [Rv32ValHolds, RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide)]
            have hdec' : (b0.toNat : Int) = (v.toNat : Int) := by
              simpa [BytesDecodeVal, Int.ofBytes] using hdec
            rw [hdec']
            cases v <;> decide
  | bits n =>
    by_cases h8 : n = 8
    · subst h8
      dsimp only [emitLoadHeap] at hemit
      cases hc : emitLoadArg .t0 i64 addrArg slotOf with
      | none => simp [hc] at hemit
      | some cAddr =>
        simp only [hc, Option.map_some, Option.some.injEq] at hemit
        subst hemit
        obtain ⟨_, bs, hlb, hlen, hdec⟩ := memEmb_loadVal_of_bits hemb (Or.inr (Or.inl rfl)) hload
        cases bs with
        | nil => simp [Ty.bytes, Ty.size] at hlen
        | cons b0 rest =>
          cases rest with
          | cons _ _ => simp [Ty.bytes, Ty.size] at hlen
          | nil =>
            have hget0 : m32[addr64.setWidth 32]? = some b0 := by
              have h := (loadBytes_eq_some_iff.mp hlb).2 0 (by decide)
              simpa using h
            have hd0 : s.dmem.loadInt (addr64.setWidth 32) 1 = some (b0.toNat : Int) :=
              loadInt1_of_get? (mem32_get?_of_union hget0 hmem_heap)
            apply Program.wp_append; apply Program.wp_append
            apply emitLoadArg_wp .t0 (by decide) i64 addrArg slotOf hc hsp hmem_slots harg
            intro r1 h1 haddr1
            have hscr1 : ScratchOnly s.regs r1 :=
              scratchOnly_of_pair (by simp) (by simp) h1
            have ht0 := haddr_w r1 haddr1
            apply wp_lbu (z := (b0.toNat : Int))
            · simpa [ht0] using hd0
            · have hscr2 :=
                scratchOnly_set_t0 hscr1 ((BitVec.ofInt 8 (b0.toNat : Int)).zeroExtend 32)
              have hsp2 := scratchOnly_sp hscr2
              apply emitStoreSlot_wp .t0 dstSlot (by decide) (by rwa [hsp2])
                (by rw [hsp2]; exact hmem_slots) hdst
              intro r3 dmem3 h3 hmem3
              have hscr3 : ScratchOnly s.regs r3 :=
                regsEqOutside_trans hscr2
                  (scratchOnly_of_t3 h3)
              rw [hsp2, ← sep_assoc] at hmem3
              apply hQ r3 dmem3 _ hscr3 hmem3
              simp only [Rv32ValHolds, RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide)]
              have hdec' : BitVec.ofInt 8 (b0.toNat : Int) = v := by
                simpa [BytesDecodeVal, Int.ofBytes] using hdec
              rw [hdec']
    · by_cases h16 : n = 16
      · subst h16
        dsimp only [emitLoadHeap] at hemit
        cases hc : emitLoadArg .t0 i64 addrArg slotOf with
        | none => simp [hc] at hemit
        | some cAddr =>
          simp only [hc, Option.map_some, Option.some.injEq] at hemit
          subst hemit
          obtain ⟨_, bs, hlb, hlen, hdec⟩ :=
            memEmb_loadVal_of_bits hemb (Or.inr (Or.inr (Or.inl rfl))) hload
          cases bs with
          | nil => simp [Ty.bytes, Ty.size] at hlen
          | cons b0 r1 =>
            cases r1 with
            | nil => simp [Ty.bytes, Ty.size] at hlen
            | cons b1 r2 =>
              cases r2 with
              | cons _ _ => simp [Ty.bytes, Ty.size] at hlen
              | nil =>
                have hget0 : m32[addr64.setWidth 32]? = some b0 := by
                  have h := (loadBytes_eq_some_iff.mp hlb).2 0 (by decide); simpa using h
                have hget1 : m32[addr64.setWidth 32 + 1#32]? = some b1 := by
                  have h := (loadBytes_eq_some_iff.mp hlb).2 1 (by decide); simpa using h
                have hd0 := loadInt1_of_get? (mem32_get?_of_union hget0 hmem_heap)
                have hd1 := loadInt1_of_get? (mem32_get?_of_union hget1 hmem_heap)
                apply Program.wp_append; apply Program.wp_append
                apply emitLoadArg_wp .t0 (by decide) i64 addrArg slotOf hc hsp hmem_slots harg
                intro r1 h1 haddr1
                have hscr1 : ScratchOnly s.regs r1 :=
                  scratchOnly_of_pair (by simp) (by simp) h1
                have ht0 := haddr_w r1 haddr1
                let w0 := (BitVec.ofInt 8 (b0.toNat : Int)).zeroExtend 32
                let w1 := (BitVec.ofInt 8 (b1.toNat : Int)).zeroExtend 32
                apply Program.wp_cons
                apply wp_lbu (z := (b0.toNat : Int)) (by simpa [ht0] using hd0)
                apply Program.wp_cons
                apply wp_lbu (z := (b1.toNat : Int))
                  (by simpa [RegFile.get_set_of_ne _ (show Reg.t1 ≠ .t0 by decide), ht0] using hd1)
                apply Program.wp_cons
                apply wp_slli (by decide)
                apply wp_or
                have hreg_eq :
                    ∀ (rA : RegFile 32),
                      rA = ((((r1.set .t1 w0).set .t2 w1).set .t2 (w1 <<< 8)).set
                        .t0 (w0 ||| (w1 <<< 8))) →
                      Program.wp .rv32im (emitStoreSlot .t0 dstSlot) Q E
                        { s with regs := rA, dmem := s.dmem } := by
                  rintro _ rfl
                  have hscr2 : ScratchOnly s.regs _ :=
                    scratchOnly_set_t0
                      (scratchOnly_set_t2
                        (scratchOnly_set_t2
                          (scratchOnly_set_t1 hscr1 w0)
                          w1)
                        (w1 <<< 8))
                      (w0 ||| (w1 <<< 8))
                  have hsp2 := scratchOnly_sp hscr2
                  apply emitStoreSlot_wp .t0 dstSlot (by decide) (by rwa [hsp2])
                    (by rw [hsp2]; exact hmem_slots) hdst
                  intro r3 dmem3 h3 hmem3
                  have hscr3 : ScratchOnly s.regs r3 :=
                    regsEqOutside_trans hscr2
                      (scratchOnly_of_t3 h3)
                  rw [hsp2, ← sep_assoc] at hmem3
                  apply hQ r3 dmem3 _ hscr3 hmem3
                  simp only [Rv32ValHolds, RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
                    w0, w1, assemble2_eq]
                  simp only [BytesDecodeVal] at hdec
                  rw [hdec]
                apply hreg_eq
                simp only [w0, w1, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq,
                  reduceCtorEq, not_false_eq_true]
      · by_cases h32 : n = 32
        · subst h32
          dsimp only [emitLoadHeap] at hemit
          cases hc : emitLoadArg .t0 i64 addrArg slotOf with
          | none => simp [hc] at hemit
          | some cAddr =>
            simp only [hc, Option.map_some, Option.some.injEq] at hemit
            subst hemit
            obtain ⟨_, bs, hlb, hlen, hdec⟩ :=
              memEmb_loadVal_of_bits hemb (Or.inr (Or.inr (Or.inr rfl))) hload
            cases bs with
            | nil => simp [Ty.bytes, Ty.size] at hlen
            | cons b0 r1 =>
              cases r1 with
              | nil => simp [Ty.bytes, Ty.size] at hlen
              | cons b1 r2 =>
                cases r2 with
                | nil => simp [Ty.bytes, Ty.size] at hlen
                | cons b2 r3 =>
                  cases r3 with
                  | nil => simp [Ty.bytes, Ty.size] at hlen
                  | cons b3 r4 =>
                    cases r4 with
                    | cons _ _ => simp [Ty.bytes, Ty.size] at hlen
                    | nil =>
                      have hget0 : m32[addr64.setWidth 32]? = some b0 := by
                        have h := (loadBytes_eq_some_iff.mp hlb).2 0 (by decide); simpa using h
                      have hget1 : m32[addr64.setWidth 32 + 1#32]? = some b1 := by
                        have h := (loadBytes_eq_some_iff.mp hlb).2 1 (by decide); simpa using h
                      have hget2 : m32[addr64.setWidth 32 + 2#32]? = some b2 := by
                        have h := (loadBytes_eq_some_iff.mp hlb).2 2 (by decide); simpa using h
                      have hget3 : m32[addr64.setWidth 32 + 3#32]? = some b3 := by
                        have h := (loadBytes_eq_some_iff.mp hlb).2 3 (by decide); simpa using h
                      have hd0 := loadInt1_of_get? (mem32_get?_of_union hget0 hmem_heap)
                      have hd1 := loadInt1_of_get? (mem32_get?_of_union hget1 hmem_heap)
                      have hd2 := loadInt1_of_get? (mem32_get?_of_union hget2 hmem_heap)
                      have hd3 := loadInt1_of_get? (mem32_get?_of_union hget3 hmem_heap)
                      apply Program.wp_append; apply Program.wp_append
                      apply emitLoadArg_wp .t0 (by decide) i64 addrArg slotOf hc hsp hmem_slots harg
                      intro r1 h1 haddr1
                      have hscr1 : ScratchOnly s.regs r1 :=
                        scratchOnly_of_pair (by simp) (by simp) h1
                      have ht0 := haddr_w r1 haddr1
                      let w0 := (BitVec.ofInt 8 (b0.toNat : Int)).zeroExtend 32
                      let w1 := (BitVec.ofInt 8 (b1.toNat : Int)).zeroExtend 32
                      let w2 := (BitVec.ofInt 8 (b2.toNat : Int)).zeroExtend 32
                      let w3 := (BitVec.ofInt 8 (b3.toNat : Int)).zeroExtend 32
                      apply Program.wp_cons
                      apply wp_lbu (z := (b0.toNat : Int)) (by simpa [ht0] using hd0)
                      apply Program.wp_cons
                      apply wp_lbu (z := (b1.toNat : Int))
                        (by simpa [RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
                          not_false_eq_true, ht0] using hd1)
                      apply Program.wp_cons
                      apply wp_slli (by decide)
                      apply Program.wp_cons
                      apply wp_or
                      apply Program.wp_cons
                      apply wp_lbu (z := (b2.toNat : Int))
                        (by simpa [RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
                          not_false_eq_true, ht0] using hd2)
                      apply Program.wp_cons
                      apply wp_slli (by decide)
                      apply Program.wp_cons
                      apply wp_or
                      apply Program.wp_cons
                      apply wp_lbu (z := (b3.toNat : Int))
                        (by simpa [RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
                          not_false_eq_true, ht0] using hd3)
                      apply Program.wp_cons
                      apply wp_slli (by decide)
                      apply wp_or
                      have hreg_eq :
                          ∀ (rA : RegFile 32),
                            rA = (((((((((r1.set .t1 w0).set .t2 w1).set .t2 (w1 <<< 8)).set
                              .t1 (w0 ||| (w1 <<< 8))).set .t2 w2).set .t2 (w2 <<< 16)).set
                              .t1 ((w0 ||| (w1 <<< 8)) ||| (w2 <<< 16))).set
                              .t2 w3).set .t2 (w3 <<< 24)).set
                              .t0 (((w0 ||| (w1 <<< 8)) ||| (w2 <<< 16)) ||| (w3 <<< 24)) →
                            Program.wp .rv32im (emitStoreSlot .t0 dstSlot) Q E
                              { s with regs := rA, dmem := s.dmem } := by
                        rintro _ rfl
                        have hscr2 : ScratchOnly s.regs _ :=
                          scratchOnly_set_t0
                            (scratchOnly_set_t2
                              (scratchOnly_set_t2
                                (scratchOnly_set_t1
                                  (scratchOnly_set_t2
                                    (scratchOnly_set_t2
                                      (scratchOnly_set_t1
                                        (scratchOnly_set_t2
                                          (scratchOnly_set_t2
                                            (scratchOnly_set_t1 hscr1 w0)
                                            w1)
                                          (w1 <<< 8))
                                        (w0 ||| (w1 <<< 8)))
                                      w2)
                                    (w2 <<< 16))
                                  ((w0 ||| (w1 <<< 8)) ||| (w2 <<< 16)))
                                w3)
                              (w3 <<< 24))
                            (((w0 ||| (w1 <<< 8)) ||| (w2 <<< 16)) ||| (w3 <<< 24))
                        have hsp2 := scratchOnly_sp hscr2
                        apply emitStoreSlot_wp .t0 dstSlot (by decide) (by rwa [hsp2])
                          (by rw [hsp2]; exact hmem_slots) hdst
                        intro r3 dmem3 h3 hmem3
                        have hscr3 : ScratchOnly s.regs r3 :=
                          regsEqOutside_trans hscr2
                            (scratchOnly_of_t3 h3)
                        rw [hsp2, ← sep_assoc] at hmem3
                        apply hQ r3 dmem3 _ hscr3 hmem3
                        simp only [Rv32ValHolds,
                          RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
                          w0, w1, w2, w3, assemble4_eq]
                        exact hdec
                      apply hreg_eq
                      simp only [w0, w1, w2, w3, RegFile.get_set_same, RegFile.get_set_of_ne,
                        ne_eq, reduceCtorEq, not_false_eq_true]
        · unfold emitLoadHeap at hemit
          match n, h8, h16, h32, hemit with
          | 0, _, _, _, hemit | 1, _, _, _, hemit | 2, _, _, _, hemit | 3, _, _, _, hemit
          | 4, _, _, _, hemit | 5, _, _, _, hemit | 6, _, _, _, hemit | 7, _, _, _, hemit
          | 9, _, _, _, hemit | 10, _, _, _, hemit | 11, _, _, _, hemit | 12, _, _, _, hemit
          | 13, _, _, _, hemit | 14, _, _, _, hemit | 15, _, _, _, hemit
          | 17, _, _, _, hemit | 18, _, _, _, hemit | 19, _, _, _, hemit | 20, _, _, _, hemit
          | 21, _, _, _, hemit | 22, _, _, _, hemit | 23, _, _, _, hemit | 24, _, _, _, hemit
          | 25, _, _, _, hemit | 26, _, _, _, hemit | 27, _, _, _, hemit | 28, _, _, _, hemit
          | 29, _, _, _, hemit | 30, _, _, _, hemit | 31, _, _, _, hemit
          | _ + 33, _, _, _, hemit => cases hemit
  | float _ => cases hemit
  | pair _ _ => cases hemit

/-- Soundness of full-word `SW` heap store `emitStoreHeap` for `i32`, preserving `MemEmb`,
`SlotMem`, outer frame `R`, and all non-scratch registers (requires 4-byte aligned heap address). -/
theorem emitStoreHeap_wp (t : Ty) (valArg : Arg K t) (addrArg : Arg K i64) (slotOf : Nat → Nat)
    {prog : List Directive}
    (hemit : emitStoreHeap t valArg addrArg slotOf = some prog)
    {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {R : Mem 32 → Prop}
    {addr64 : BitVec 64} {v : Val t}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32 ⋆ R)
    (hemb : MemEmb m32 m64)
    (hval : ArgHolds slots slotOf valArg v)
    (haddr : ArgHolds slots slotOf addrArg addr64)
    (hok : storeOk m64 t addr64)
    (halign : isAligned .W32 (addr64.setWidth 32) = true)
    (hQ : ∀ r' dmem' m32', ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32' ⋆ R) →
      MemEmb m32' (storeMem m64 t addr64 v) →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im prog Q E s := by
  cases t with
  | bool | float _ | pair _ _ => cases hemit
  | bits n =>
    match n, valArg, v, hemit, hval, hok, hQ with
    | 32, valArg, v, hemit, hval, hok, hQ =>
      dsimp only [emitStoreHeap] at hemit
      cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
      | none => simp [hcA] at hemit
      | some cAddr =>
        cases hcV : emitLoadArg .t1 (.bits 32) valArg slotOf with
        | none => simp [hcA, hcV] at hemit
        | some cVal =>
          simp only [hcA, hcV, Option.some.injEq] at hemit
          subst hemit
          have hmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R) := by
            rwa [← sep_assoc]
          have hmem_heap : s.dmem =⋆ Eq m32 ⋆ (SlotMem (s.regs.get .sp) slots ⋆ R) := by
            rw [sep_comm_l] at hmem_slots; exact hmem_slots
          obtain ⟨_, ⟨z, hz32⟩, hemb'⟩ := memEmb_storeMem_word32_of_storeOk (v := v) hemb hok
          obtain ⟨hdload, hdst⟩ := mem32_loadInt_of_union hz32 hmem_heap
          apply Program.wp_append; apply Program.wp_append
          apply emitLoadArg_wp .t0 (by decide) i64 addrArg slotOf hcA hsp hmem_slots haddr
          intro r1 h1 haddr1
          have hscr1 : ScratchOnly s.regs r1 :=
            scratchOnly_of_pair (by simp) (by simp) h1
          have hsp1 := scratchOnly_sp hscr1
          have ht0_1 : r1.get .t0 = addr64.setWidth 32 := by
            simp only [Rv32ValHolds] at haddr1
            rw [haddr1, zeroExtend64_setWidth_le (by decide), BitVec.setWidth_eq]
          apply emitLoadArg_wp .t1 (by decide) (.bits 32) valArg slotOf hcV
            (by rwa [hsp1]) (by rw [hsp1]; exact hmem_slots) hval
          intro r2 h2 hv2
          have hscr2 : ScratchOnly s.regs r2 :=
            regsEqOutside_trans hscr1
              (scratchOnly_of_pair (by simp) (by simp) h2)
          have ht0_2 : r2.get .t0 = addr64.setWidth 32 := by rw [h2 .t0 (by simp), ht0_1]
          have ht1_2 : r2.get .t1 = v := hv2
          apply wp_sw
          · simpa [ht0_2] using halign
          · exact ⟨z, by simpa [ht0_2] using hdload⟩
          · have hmem' :
                s.dmem.storeInt (r2.get .t0 + (0 : Int64).toBitVec.setWidth 32) 4
                  (r2.get .t1).toInt =⋆
                SlotMem (s.regs.get .sp) slots ⋆
                  Eq (m32.storeInt (addr64.setWidth 32) 4 v.toInt) ⋆ R := by
              have h0 : r2.get .t0 + (0 : Int64).toBitVec.setWidth 32 = addr64.setWidth 32 := by
                simp [ht0_2]
              rw [h0, ht1_2]
              have hs := hdst v.toInt
              rw [sep_comm_l] at hs
              rwa [sep_assoc]
            exact hQ r2 _ (m32.storeInt (addr64.setWidth 32) 4 v.toInt) hscr2 hmem' hemb'
    | 0, _, _, hemit, _, _, _ | 1, _, _, hemit, _, _, _ | 2, _, _, hemit, _, _, _
    | 3, _, _, hemit, _, _, _ | 4, _, _, hemit, _, _, _ | 5, _, _, hemit, _, _, _
    | 6, _, _, hemit, _, _, _ | 7, _, _, hemit, _, _, _ | 8, _, _, hemit, _, _, _
    | 9, _, _, hemit, _, _, _ | 10, _, _, hemit, _, _, _ | 11, _, _, hemit, _, _, _
    | 12, _, _, hemit, _, _, _ | 13, _, _, hemit, _, _, _ | 14, _, _, hemit, _, _, _
    | 15, _, _, hemit, _, _, _ | 16, _, _, hemit, _, _, _ | 17, _, _, hemit, _, _, _
    | 18, _, _, hemit, _, _, _ | 19, _, _, hemit, _, _, _ | 20, _, _, hemit, _, _, _
    | 21, _, _, hemit, _, _, _ | 22, _, _, hemit, _, _, _ | 23, _, _, hemit, _, _, _
    | 24, _, _, hemit, _, _, _ | 25, _, _, hemit, _, _, _ | 26, _, _, hemit, _, _, _
    | 27, _, _, hemit, _, _, _ | 28, _, _, hemit, _, _, _ | 29, _, _, hemit, _, _, _
    | 30, _, _, hemit, _, _, _ | 31, _, _, hemit, _, _, _
    | _ + 33, _, _, hemit, _, _, _ => cases hemit

end HeapProofs

/-! ## 4. Parallel Slot-to-Slot Moves Proof (`emitParallelMoves_wp`) -/

/-- Pure specification of Phase 1 (`emitCopyToTmp`): writes `orig[src]` into `tmp + k`. -/
def writeTmpSlots (orig slots : List (BitVec 32)) : List (Nat × Nat) → Nat → List (BitVec 32)
  | [], _ => slots
  | (src, _) :: rest, tmp =>
    writeTmpSlots orig (slots.set tmp (orig.getD src 0#32)) rest (tmp + 1)

/-- Pure specification of Phase 2 (`emitCopyFromTmp`): writes `orig[src]` into `dst`. -/
def writeDstSlots (orig slots : List (BitVec 32)) : List (Nat × Nat) → List (BitVec 32)
  | [] => slots
  | (src, dst) :: rest =>
    writeDstSlots orig (slots.set dst (orig.getD src 0#32)) rest

private theorem writeTmpSlots_length (orig slots : List (BitVec 32)) (moves : List (Nat × Nat))
    (tmp : Nat) : (writeTmpSlots orig slots moves tmp).length = slots.length := by
  induction moves generalizing slots tmp with
  | nil => rfl
  | cons m rest ih =>
    rcases m with ⟨src, dst⟩
    simp [writeTmpSlots, ih]

private theorem writeDstSlots_length (orig slots : List (BitVec 32)) (moves : List (Nat × Nat)) :
    (writeDstSlots orig slots moves).length = slots.length := by
  induction moves generalizing slots with
  | nil => rfl
  | cons m rest ih =>
    rcases m with ⟨src, dst⟩
    simp [writeDstSlots, ih]

private theorem writeTmpSlots_getElem?_lt (orig slots : List (BitVec 32))
    (moves : List (Nat × Nat)) (tmp i : Nat) (hi : i < tmp) :
    (writeTmpSlots orig slots moves tmp)[i]? = slots[i]? := by
  induction moves generalizing slots tmp with
  | nil => rfl
  | cons m rest ih =>
    rcases m with ⟨src, dst⟩
    simp only [writeTmpSlots]
    rw [ih _ (tmp + 1) (by omega), List.getElem?_set_ne (by omega)]

private theorem writeTmpSlots_getElem?_tmp (orig slots : List (BitVec 32))
    (moves : List (Nat × Nat)) (tmp k : Nat)
    (hbound : tmp + moves.length ≤ slots.length) (hk : k < moves.length) :
    (writeTmpSlots orig slots moves tmp)[tmp + k]? = some (orig.getD moves[k].1 0#32) := by
  induction moves generalizing slots tmp k with
  | nil => simp at hk
  | cons m rest ih =>
    rcases m with ⟨src, dst⟩
    simp only [writeTmpSlots]
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      rw [writeTmpSlots_getElem?_lt _ _ _ _ _ (by omega),
          List.getElem?_set_self (by simp at hbound; omega)]
      rfl
    | succ k =>
      have hidx : tmp + (k + 1) = (tmp + 1) + k := by omega
      rw [hidx]
      exact ih _ (tmp + 1) k (by simp at hbound ⊢; omega) (by simp at hk ⊢; omega)

private theorem writeDstSlots_getElem?_not_mem (orig slots : List (BitVec 32))
    (moves : List (Nat × Nat)) (i : Nat) (hnot : i ∉ moves.map Prod.snd) :
    (writeDstSlots orig slots moves)[i]? = slots[i]? := by
  induction moves generalizing slots with
  | nil => rfl
  | cons m rest ih =>
    rcases m with ⟨src, dst⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [writeDstSlots]
    rw [ih _ hnot.2, List.getElem?_set_ne (Ne.symm hnot.1)]

private theorem writeDstSlots_getElem?_mem (orig slots : List (BitVec 32))
    (moves : List (Nat × Nat)) (hnodup : (moves.map Prod.snd).Nodup)
    {src dst : Nat} (hmem : (src, dst) ∈ moves) (hdst : dst < slots.length) :
    (writeDstSlots orig slots moves)[dst]? = some (orig.getD src 0#32) := by
  induction moves generalizing slots with
  | nil => cases hmem
  | cons m rest ih =>
    rcases m with ⟨s0, d0⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    simp only [writeDstSlots]
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · rw [writeDstSlots_getElem?_not_mem _ _ _ _ hnodup.1, List.getElem?_set_self hdst]
    · exact ih _ hnodup.2 hrest (by simpa using hdst)

private theorem getD_eq_getElem {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0#32 = xs[i] := by
  simp [List.getD, hi]

section ParallelMovesProof

variable [Host] {Q : MachineData 32 → Prop} {E : Int64 → MachineData 32 → Prop} {s : MachineData 32}

private theorem emitCopyToTmp_wp (moves : List (Nat × Nat)) (origLimit tmpBase : Nat)
    {orig slots : List (BitVec 32)} {R : Mem 32 → Prop}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hlim : origLimit ≤ tmpBase)
    (hsrc : ∀ m ∈ moves, m.1 < origLimit)
    (hbound : tmpBase + moves.length ≤ slots.length)
    (horig : ∀ i < origLimit, slots[i]? = orig[i]?)
    (hQ : ∀ r' dmem', ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) (writeTmpSlots orig slots moves tmpBase) ⋆ R) →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im (emitCopyToTmp moves tmpBase) Q E s := by
  induction moves generalizing s slots tmpBase with
  | nil =>
    exact Program.wp_nil (hQ s.regs s.dmem (regsEqOutside_refl _ _) hmem)
  | cons m rest ih =>
    rcases m with ⟨src, dst⟩
    have hsrc_lt : src < origLimit := hsrc (src, dst) (by simp)
    have hsrc_in : src < slots.length := by simp at hbound; omega
    have htmp_in : tmpBase < slots.length := by simp at hbound; omega
    have hval : slots[src] = orig.getD src 0#32 := by
      have h1 := horig src hsrc_lt
      rw [List.getElem?_eq_getElem hsrc_in] at h1
      cases hor : orig[src]? with
      | none => rw [hor] at h1; cases h1
      | some v =>
        rw [hor] at h1
        simp only [Option.some.injEq] at h1
        obtain ⟨hlt_orig, heq⟩ := List.getElem?_eq_some_iff.mp hor
        rw [getD_eq_getElem hlt_orig, heq, h1]
    unfold emitCopyToTmp
    apply Program.wp_append; apply Program.wp_append
    apply emitLoadSlot_wp .t0 src hsp hmem hsrc_in
    intro r1 h1 ht0
    have hscr1 : ScratchOnly s.regs r1 :=
      scratchOnly_of_pair (by simp) (by simp) h1
    have hsp1 := scratchOnly_sp hscr1
    apply emitStoreSlot_wp .t0 tmpBase (by decide)
      (by rwa [hsp1]) (by rw [hsp1]; exact hmem) htmp_in
    intro r2 dmem2 h2 hmem2
    have hscr2 : ScratchOnly s.regs r2 :=
      regsEqOutside_trans hscr1
        (scratchOnly_of_t3 h2)
    have hsp2 := scratchOnly_sp hscr2
    rw [ht0 (by decide), hval, hsp1] at hmem2
    apply ih (tmpBase := tmpBase + 1) (slots := slots.set tmpBase (orig.getD src 0#32))
      (by rwa [hsp2]) (by rw [hsp2]; exact hmem2) (by omega)
      (fun m' hm' => hsrc m' (List.mem_cons_of_mem _ hm'))
      (by simp at hbound ⊢; omega)
      (fun i hi => by
        rw [List.getElem?_set_ne (by omega)]
        exact horig i hi)
    intro r3 dmem3 hscr3 hmem3
    rw [hsp2] at hmem3
    exact hQ r3 dmem3 (regsEqOutside_trans hscr2 hscr3) hmem3

private theorem emitCopyFromTmp_wp (moves : List (Nat × Nat)) (tmpBase : Nat)
    {orig slots : List (BitVec 32)} {R : Mem 32 → Prop}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hdst : ∀ m ∈ moves, m.2 < tmpBase)
    (hbound : tmpBase + moves.length ≤ slots.length)
    (htmp : ∀ k (hk : k < moves.length), slots[tmpBase + k]? = some (orig.getD moves[k].1 0#32))
    (hQ : ∀ r' dmem', ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) (writeDstSlots orig slots moves) ⋆ R) →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im (emitCopyFromTmp moves tmpBase) Q E s := by
  induction moves generalizing s slots tmpBase with
  | nil =>
    exact Program.wp_nil (hQ s.regs s.dmem (regsEqOutside_refl _ _) hmem)
  | cons m rest ih =>
    rcases m with ⟨src, dst⟩
    have hdst_lt : dst < tmpBase := hdst (src, dst) (by simp)
    have hdst_in : dst < slots.length := by simp at hbound; omega
    have htmp_in : tmpBase < slots.length := by simp at hbound; omega
    have hval : slots[tmpBase] = orig.getD src 0#32 := by
      have h0 := htmp 0 (by simp)
      rw [Nat.add_zero, List.getElem?_eq_getElem htmp_in] at h0
      exact Option.some.inj h0
    unfold emitCopyFromTmp
    apply Program.wp_append; apply Program.wp_append
    apply emitLoadSlot_wp .t0 tmpBase hsp hmem htmp_in
    intro r1 h1 ht0
    have hscr1 : ScratchOnly s.regs r1 :=
      scratchOnly_of_pair (by simp) (by simp) h1
    have hsp1 := scratchOnly_sp hscr1
    apply emitStoreSlot_wp .t0 dst (by decide) (by rwa [hsp1]) (by rw [hsp1]; exact hmem) hdst_in
    intro r2 dmem2 h2 hmem2
    have hscr2 : ScratchOnly s.regs r2 :=
      regsEqOutside_trans hscr1
        (scratchOnly_of_t3 h2)
    have hsp2 := scratchOnly_sp hscr2
    rw [ht0 (by decide), hval, hsp1] at hmem2
    apply ih (tmpBase := tmpBase + 1) (slots := slots.set dst (orig.getD src 0#32))
      (by rwa [hsp2]) (by rw [hsp2]; exact hmem2)
      (fun m' hm' => Nat.lt_trans (hdst m' (List.mem_cons_of_mem _ hm')) (Nat.lt_succ_self _))
      (by simp at hbound ⊢; omega)
      (fun k hk => by
        rw [List.getElem?_set_ne (by omega)]
        have hk' : k + 1 < ((src, dst) :: rest).length := by simp; omega
        have h := htmp (k + 1) hk'
        have hidx : tmpBase + (k + 1) = tmpBase + 1 + k := by omega
        simpa [hidx] using h)
    intro r3 dmem3 hscr3 hmem3
    rw [hsp2] at hmem3
    exact hQ r3 dmem3 (regsEqOutside_trans hscr2 hscr3) hmem3

/-- Soundness of two-phase cycle-free, swap-safe parallel moves `emitParallelMoves`:
copies every `(src, dst) ∈ moves` simultaneously from initial `slots` into `slots'` using
scratch slots `[tmpBaseSlot, tmpBaseSlot + moves.length)`, preserving `R` and all non-scratch
registers (`ScratchOnly`). -/
theorem emitParallelMoves_wp (moves : List (Nat × Nat)) (tmpBaseSlot : Nat)
    {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hbelow : ∀ m ∈ moves, m.1 < tmpBaseSlot ∧ m.2 < tmpBaseSlot)
    (hbound : tmpBaseSlot + moves.length ≤ slots.length)
    (hQ : ∀ r' dmem' (slots' : List (BitVec 32)),
      ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) slots' ⋆ R) →
      slots'.length = slots.length →
      (∀ i < tmpBaseSlot, i ∉ moves.map Prod.snd → slots'[i]? = slots[i]?) →
      ((moves.map Prod.snd).Nodup → ∀ src dst, (src, dst) ∈ moves → slots'[dst]? = slots[src]?) →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im (emitParallelMoves moves tmpBaseSlot) Q E s := by
  unfold emitParallelMoves
  apply Program.wp_append
  apply emitCopyToTmp_wp moves tmpBaseSlot tmpBaseSlot hsp hmem (Nat.le_refl _)
    (fun m hm => (hbelow m hm).1) hbound (fun _ _ => rfl)
  intro r1 dmem1 hscr1 hmem1
  have hsp1 := scratchOnly_sp hscr1
  let slots1 := writeTmpSlots slots slots moves tmpBaseSlot
  have hlen1 : slots1.length = slots.length := writeTmpSlots_length slots slots moves tmpBaseSlot
  apply emitCopyFromTmp_wp moves tmpBaseSlot (by rwa [hsp1]) (by rw [hsp1]; exact hmem1)
    (fun m hm => (hbelow m hm).2) (by rw [hlen1]; exact hbound)
    (fun k hk => writeTmpSlots_getElem?_tmp slots slots moves tmpBaseSlot k hbound hk)
  intro r2 dmem2 hscr2 hmem2
  rw [hsp1] at hmem2
  refine hQ r2 dmem2 (writeDstSlots slots slots1 moves)
    (regsEqOutside_trans hscr1 hscr2) hmem2
    (by rw [writeDstSlots_length, hlen1]) ?_ ?_
  · intro i hi hnot
    rw [writeDstSlots_getElem?_not_mem _ _ _ _ hnot,
        writeTmpSlots_getElem?_lt _ _ _ _ _ hi]
  · intro hnodup src dst hm
    have hsrc_lt : src < slots.length := by have := (hbelow _ hm).1; omega
    have hdst_lt : dst < slots1.length := by rw [hlen1]; have := (hbelow _ hm).2; omega
    rw [writeDstSlots_getElem?_mem slots slots1 moves hnodup hm hdst_lt,
        getD_eq_getElem hsrc_lt, List.getElem?_eq_getElem hsrc_lt]

end ParallelMovesProof

/-! ## 5. Axiom Hygiene Verification (`<= std3`) -/

/-- info:
'LeanQbe.T.Rv32.emitLi32_wp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms emitLi32_wp

/-- info:
'LeanQbe.T.Rv32.emitOp_wp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms emitOp_wp

/-- info:
'LeanQbe.T.Rv32.emitLoadHeap_wp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms emitLoadHeap_wp

/-- info:
'LeanQbe.T.Rv32.emitStoreHeap_wp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms emitStoreHeap_wp

/-- info:
'LeanQbe.T.Rv32.emitParallelMoves_wp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms emitParallelMoves_wp

end LeanQbe.T.Rv32
