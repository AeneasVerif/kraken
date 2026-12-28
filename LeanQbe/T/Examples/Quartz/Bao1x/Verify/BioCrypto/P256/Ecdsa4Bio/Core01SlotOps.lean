/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01FeMulTop
import Kraken.RISCV.Regs
import Kraken.SeparationTactics
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 8-Slot Field Operation Dispatch (`Ecdsa4Bio.Core01SlotOps`)

Provides:
1. `sl_lh` (aligned 16-bit sign-extending load) and `byteStepCT_blt_step` (signed `<` branch).
2. `HalfsAt` (`.rodata` halfword predicate) and `sep_mono_l`/`sep_mono_r`.
3. `Slots8At sp s` (`Fin 8 → List (BitVec 32)`) + unified `c01_slot_op_io` handling `fe_mul`
   (`opc = 0`), `fe_add` (`opc = 1`), and `fe_sub` (`opc = 2`) for all 512 `(dst, a, b) : Fin 8 ^ 3`
   aliasing combinations for both `p256_4core_c0` and `p256_4core_c1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. `LH` & `BLT` Stepping Rules + Halfword Memory Predicate -/

/-- Exact 1-step aligned `LH` (sign-extending 16-bit load) rule for `execStraightLineCT`. -/
theorem sl_lh {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd baseReg : Reg} {imm : Int64}
    {a : BitVec 32} {v : BitVec 16} {R : Mem 32 → Prop}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (ha : rf.get baseReg + imm.toBitVec.setWidth 32 = a)
    (hmem : dm =⋆ Eq ((UInt16.ofBitVec v).At a) ⋆ R) (hal : isAligned .W16 a = true)
    (hcont : ∀ rf' : RegFile 32, rf' = rf.set rd (v.signExtend 32) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .load a .W16]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.LH rd ⟨baseReg, .int64 imm⟩⟩) :: rest) Q := by
  unfold execStraightLineCT execDecodedCT
  dsimp only [Config.bits, Xlen.bits]
  kstep_clean_norm
  rw [pcAt_setWidth32, pcAt_add, ha]
  rw [load_all_u16_sep (v := UInt16.ofBitVec v) (R := R) hmem hal]
  kstep_clean_norm
  exact ⟨rfl, hcont _ rfl⟩

/-- Exact 1-step `BLT` (signed less-than branch) rule for `byteStepCT`. -/
theorem byteStepCT_blt_step {img : ByteArray} {base : BitVec 32}
    {off sz tgtOff : Nat} {rs1 rs2 : Reg} {imm : Int64}
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32} {tr : LeakTrace 32}
    {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.BLT rs1 rs2 (.int64 imm)⟩))
    (htgt : base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hTaken : (rf.get rs1).slt (rf.get rs2) = true →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨⟨rf, dm, csrs⟩, pcAt base tgtOff⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch true]⟩)
    (hFall : (rf.get rs1).slt (rf.get rs2) = false →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨⟨rf, dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch false]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ := by
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff := by
    rw [← htgt]
    unfold pcAt
    generalize base + BitVec.ofNat 32 off = a
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64)]
    have hdiv : 2 ^ 32 ∣ 2 ^ 64 := by decide
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, Nat.mod_eq_of_lt ha]
  refine byteStepCT_fetch_step hfd ?_
  kstep_clean_norm
  simp only [↓reduceIte, pcAt_setWidth32]
  cases hlt : (rf.get rs1).slt (rf.get rs2)
  · simp only [Bool.false_eq_true, ↓reduceIte, pcAt_add]
    exact hFall hlt
  · simp only [↓reduceIte]
    rw [hbranch, ite_eq_left heven]
    exact hTaken hlt

/-- Halfword array separation predicate for `.rodata` bytecodes (2 bytes per `BitVec 16`). -/
noncomputable def HalfsAt (base : BitVec 32) : List (BitVec 16) → Mem 32 → Prop
  | [] => Std.ExtHashMap.emp
  | h :: rest => Eq ((UInt16.ofBitVec h).At base) ⋆ HalfsAt (base + 2#32) rest

/-- 16-bit alignment preserved by adding `2`. -/
theorem isAligned_w16_add2 {a : BitVec 32} (hal : isAligned .W16 a = true) :
    isAligned .W16 (a + 2#32) = true := by
  unfold isAligned at hal ⊢
  wnf_omega

/-- Left/right monotonicity helpers for `Std.ExtHashMap.sep` (`⋆`). -/
theorem sep_mono_l {P P' Q : Mem 32 → Prop} (himp : ∀ m, P m → P' m)
    (dm : Mem 32) (h : (P ⋆ Q) dm) : (P' ⋆ Q) dm :=
  Std.ExtHashMap.sep_mono himp (fun _ hq => hq) h

theorem sep_mono_r {P Q Q' : Mem 32 → Prop} (himp : ∀ m, Q m → Q' m)
    (dm : Mem 32) (h : (P ⋆ Q) dm) : (P ⋆ Q') dm :=
  Std.ExtHashMap.sep_mono (fun _ hp => hp) himp h

/-! ## 2. 8-Slot XYZZ State (`Slots8At`) & Unified Field-Op Dispatch (`c01_slot_op_io`) -/

/-- Address of XYZZ slot `i : Fin 8` relative to base `sp`: `sp + 32 * i`. -/
def slotAddr (sp : BitVec 32) (i : Fin 8) : BitVec 32 :=
  sp + BitVec.ofNat 32 (32 * i.val)

/-- 8-slot XYZZ stack area `[sp, sp + 256)` storing 8 8-word P-256 field elements. -/
noncomputable def Slots8At (sp : BitVec 32) (s : Fin 8 → List (BitVec 32)) : Mem 32 → Prop :=
  WordsAt (slotAddr sp 0) (s 0) ⋆ WordsAt (slotAddr sp 1) (s 1) ⋆
  WordsAt (slotAddr sp 2) (s 2) ⋆ WordsAt (slotAddr sp 3) (s 3) ⋆
  WordsAt (slotAddr sp 4) (s 4) ⋆ WordsAt (slotAddr sp 5) (s 5) ⋆
  WordsAt (slotAddr sp 6) (s 6) ⋆ WordsAt (slotAddr sp 7) (s 7)

/-- All 8 slots hold 8-word field elements. -/
def Slots8Wf (s : Fin 8 → List (BitVec 32)) : Prop :=
  ∀ i : Fin 8, (s i).length = 8

/-- Update slot `dst` in `s : Fin 8 → List (BitVec 32)`. -/
def slotsSet (s : Fin 8 → List (BitVec 32)) (dst : Fin 8) (v : List (BitVec 32)) :
    Fin 8 → List (BitVec 32) :=
  fun i => if i = dst then v else s i

theorem slots8Wf_set {s : Fin 8 → List (BitVec 32)} {dst : Fin 8} {v : List (BitVec 32)}
    (hs : Slots8Wf s) (hv : v.length = 8) : Slots8Wf (slotsSet s dst v) := fun i => by
  unfold slotsSet
  split
  · exact hv
  · exact hs i

/-- Exact 8-word output of bytecode opcode `opc ∈ {0=mul, 1=add, 2=sub}`. -/
def bcOpWords (opc : Nat) (xs ys : List (BitVec 32)) : List (BitVec 32) :=
  match opc with
  | 0 => feMulWords xs ys
  | 1 => feAddWords xs ys
  | _ => feSubWords xs ys

theorem bcOpWords_length (opc : Nat) {xs ys : List (BitVec 32)}
    (hx : xs.length = 8) (hy : ys.length = 8) : (bcOpWords opc xs ys).length = 8 := by
  match opc with
  | 0 => exact (evalWords32_feMulWords hx hy).1
  | 1 =>
    unfold bcOpWords feAddWords lazyFoldAddWords
    rfl
  | _ + 2 =>
    unfold bcOpWords feSubWords lazyFoldSubWords
    rfl

private theorem sep_rot4 (a b c d e : Mem 32 → Prop) :
    (a ⋆ b ⋆ c ⋆ d ⋆ e) = (d ⋆ (a ⋆ b ⋆ c ⋆ e)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l c d, Std.ExtHashMap.sep_comm_l b d, Std.ExtHashMap.sep_comm_l a d]

private theorem sep_ins_slot (a b c d e f : Mem 32 → Prop) :
    (c ⋆ d ⋆ e ⋆ (a ⋆ b) ⋆ f) = (a ⋆ (c ⋆ d ⋆ e ⋆ b ⋆ f)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l e a, Std.ExtHashMap.sep_comm_l d a, Std.ExtHashMap.sep_comm_l c a]

private theorem sep_pull5_to_front (a b c d e f : Mem 32 → Prop) :
    (a ⋆ b ⋆ c ⋆ d ⋆ (e ⋆ f)) = (e ⋆ (a ⋆ b ⋆ c ⋆ d ⋆ f)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l d e, Std.ExtHashMap.sep_comm_l c e,
    Std.ExtHashMap.sep_comm_l b e, Std.ExtHashMap.sep_comm_l a e]

private noncomputable def sepList (ps : List (Mem 32 → Prop)) : Mem 32 → Prop :=
  match ps with
  | [] => Std.ExtHashMap.emp
  | p :: rest => p ⋆ sepList rest

private theorem sepList_mem {ps : List (Mem 32 → Prop)} {p : Mem 32 → Prop} (hp : p ∈ ps) :
    ∃ R : Mem 32 → Prop, ∀ dm, sepList ps dm → (p ⋆ R) dm := by
  induction ps with
  | nil => cases hp
  | cons q rest ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨sepList rest, fun _ h => h⟩
    · obtain ⟨R, hR⟩ := ih hmem
      refine ⟨q ⋆ R, fun dm h => ?_⟩
      have h1 : (q ⋆ (p ⋆ R)) dm := sep_mono_r hR dm h
      rwa [Std.ExtHashMap.sep_comm_l] at h1

private theorem sepList_insert {i : Nat} (p : Mem 32 → Prop) (ps : List (Mem 32 → Prop)) :
    (p ⋆ sepList ps) = sepList (ps.take i ++ p :: ps.drop i) := by
  induction ps generalizing i with
  | nil => simp [sepList]
  | cons q rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, sepList]
      rw [Std.ExtHashMap.sep_comm_l p q, ih (i := k)]

private theorem slots8_eq_sepList (sp : BitVec 32) (s : Fin 8 → List (BitVec 32)) :
    Slots8At sp s =
      sepList ([0, 1, 2, 3, 4, 5, 6, 7].map (fun k => WordsAt (slotAddr sp k) (s k))) := by
  unfold Slots8At
  simp only [List.map, sepList, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_emp]

/-- Pure `O(1)` focus/unfocus theorem for `Slots8At` (zero `ecancel`, zero case blowup!). -/
private theorem sepList_slot_list (sp : BitVec 32) (s : Fin 8 → List (BitVec 32)) (i : Fin 8) :
    let all : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
    let others := (all.filter (· ≠ i)).map (fun k => WordsAt (slotAddr sp k) (s k))
    Slots8At sp s = (WordsAt (slotAddr sp i) (s i) ⋆ sepList others) ∧
    (∀ v, Slots8At sp (slotsSet s i v) = (WordsAt (slotAddr sp i) v ⋆ sepList others)) ∧
    (∀ j : Fin 8, j ≠ i → ∃ R2 : Mem 32 → Prop,
      ∀ dm, sepList others dm → (WordsAt (slotAddr sp j) (s j) ⋆ R2) dm) := by
  intro all others
  have hfin : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 :=
    fun k => by rcases k with ⟨v, hv⟩; omega
  have hMem : ∀ j : Fin 8, j ≠ i →
      WordsAt (slotAddr sp j) (s j) ∈ others := fun j hj => by
    refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨?_, decide_eq_true hj⟩, rfl⟩
    rcases hfin j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [all]
  have hOth : ∀ j : Fin 8, j ≠ i → ∃ R2 : Mem 32 → Prop,
      ∀ dm, sepList others dm → (WordsAt (slotAddr sp j) (s j) ⋆ R2) dm := fun j hj =>
    sepList_mem (hMem j hj)
  have hIns : ∀ (s' : Fin 8 → List (BitVec 32)),
      (∀ k : Fin 8, k ≠ i → s' k = s k) →
      Slots8At sp s' = (WordsAt (slotAddr sp i) (s' i) ⋆ sepList others) := fun s' hEq => by
    rw [slots8_eq_sepList, sepList_insert (i := i.val)]
    congr 1
    rcases hfin i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [others, all, List.filter, List.map, List.take, List.drop, List.append]
      repeat (first | rfl | (congr 1; try (congr 1; exact hEq _ (by decide))))
  refine ⟨hIns s (fun _ _ => rfl), fun v => ?_, hOth⟩
  have h1 := hIns (slotsSet s i v) (fun k hk => by simp [slotsSet, hk])
  simpa only [slotsSet, ↓reduceIte] using h1

/-- Extract `Words8In` from a `WordsAt a ws ⋆ R` separation hypothesis when `ws.length = 8`. -/
theorem words8In_of_wordsAt_sep {dm : Mem 32} {a : BitVec 32}
    {ws : List (BitVec 32)} {R : Mem 32 → Prop}
    (hlen : ws.length = 8) (hmem : dm =⋆ WordsAt a ws ⋆ R) : Words8In dm a ws := by
  match ws, hlen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    refine ⟨rfl, fun k hk => ?_⟩
    have hmem' : (Eq ((UInt32.ofBitVec w0).At a) ⋆
      Eq ((UInt32.ofBitVec w1).At (a + 4#32)) ⋆ Eq ((UInt32.ofBitVec w2).At (a + 8#32)) ⋆
      Eq ((UInt32.ofBitVec w3).At (a + 12#32)) ⋆ Eq ((UInt32.ofBitVec w4).At (a + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w5).At (a + 20#32)) ⋆ Eq ((UInt32.ofBitVec w6).At (a + 24#32)) ⋆
      Eq ((UInt32.ofBitVec w7).At (a + 28#32)) ⋆ (Eq (([] : List UInt8).At (a + 32#32)) ⋆ R)) dm :=
        by
      simp only [WordsAt] at hmem
      have h1 : a + 4#32 + 4#32 = a + 8#32 := by wnf_omega
      have h2 : a + 4#32 + 4#32 + 4#32 = a + 12#32 := by wnf_omega
      have h3 : a + 4#32 + 4#32 + 4#32 + 4#32 = a + 16#32 := by wnf_omega
      have h4 : a + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = a + 20#32 := by wnf_omega
      have h5 : a + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = a + 24#32 := by wnf_omega
      have h6 : a + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = a + 28#32 := by wnf_omega
      have h7 : a + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = a + 32#32 := by
        wnf_omega
      rw [h7, h6, h5, h4, h3, h2, h1] at hmem
      simpa only [Std.ExtHashMap.sep_assoc] using hmem
    let Tail := Eq (([] : List UInt8).At (a + 32#32)) ⋆ R
    have hmem'' : (Eq ((UInt32.ofBitVec w0).At a) ⋆
      Eq ((UInt32.ofBitVec w1).At (a + 4#32)) ⋆ Eq ((UInt32.ofBitVec w2).At (a + 8#32)) ⋆
      Eq ((UInt32.ofBitVec w3).At (a + 12#32)) ⋆ Eq ((UInt32.ofBitVec w4).At (a + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w5).At (a + 20#32)) ⋆ Eq ((UInt32.ofBitVec w6).At (a + 24#32)) ⋆
      Eq ((UInt32.ofBitVec w7).At (a + 28#32)) ⋆ Tail) dm := hmem'
    clear hmem'
    match k, hk with
    | 0, _ => exact ⟨_, by
        change (Eq ((UInt32.ofBitVec w0).At (a + 0#32)) ⋆ _) dm
        rw [BitVec.add_zero]
        simpa only [Std.ExtHashMap.sep_assoc] using hmem''⟩
    | 1, _ => exact ⟨_, by change (Eq ((UInt32.ofBitVec w1).At (a + 4#32)) ⋆ _) dm; ecancel⟩
    | 2, _ => exact ⟨_, by
        change (Eq ((UInt32.ofBitVec w2).At (a + 8#32)) ⋆ _) dm
        ecancel⟩
    | 3, _ => exact ⟨_, by change (Eq ((UInt32.ofBitVec w3).At (a + 12#32)) ⋆ _) dm; ecancel⟩
    | 4, _ => exact ⟨_, by change (Eq ((UInt32.ofBitVec w4).At (a + 16#32)) ⋆ _) dm; ecancel⟩
    | 5, _ => exact ⟨_, by change (Eq ((UInt32.ofBitVec w5).At (a + 20#32)) ⋆ _) dm; ecancel⟩
    | 6, _ => exact ⟨_, by change (Eq ((UInt32.ofBitVec w6).At (a + 24#32)) ⋆ _) dm; ecancel⟩
    | 7, _ => exact ⟨_, by change (Eq ((UInt32.ofBitVec w7).At (a + 28#32)) ⋆ _) dm; ecancel⟩

/-- Exact entry PC of field operation `opc ∈ {0=mul, 1=add, 2=sub}`. -/
def bcOpEntryPc (opc : Nat) : BitVec 32 :=
  match opc with
  | 0 => 0x1c0#32
  | 1 => 0x074#32
  | _ => 0x0c0#32

/-- Exact secret-independent PC trace of field operation `opc ∈ {0=mul, 1=add, 2=sub}`. -/
noncomputable def bcOpPcs (opc : Nat) : List (BitVec 32) :=
  match opc with
  | 0 => feMulPcs
  | 1 => fetchPcsOfLeak (feAddLeak 0#32 0#32 0#32 0#32)
  | _ => fetchPcsOfLeak (feSubLeak 0#32 0#32 0#32 0#32)

/-- Exact private-FIFO I/O trace of field operation `opc ∈ {0=mul, 1=add, 2=sub}`. -/
def bcOpIoOps (fid : FifoId) (opc : Nat) (xs ys : List (BitVec 32)) : List BioIoOp :=
  match opc with
  | 0 => feMulIoOps fid xs ys
  | _ => []

/-- **Unified 8-Slot Field Operation Theorem (`c01_slot_op_io`)**:
Executes `fe_mul` (`opc = 0`), `fe_add` (`opc = 1`), or `fe_sub` (`opc = 2`) on any
`(dst, a, b) : Fin 8 ^ 3` inside `Slots8At slotBase s`, preserving caller `sp` and `ra` and
handling all 512 aliasing combinations automatically! -/
theorem c01_slot_op_io {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {opc : Nat} {slotBase sp ra : BitVec 32} {dst a b : Fin 8}
    {s : Fin 8 → List (BitVec 32)} {stk0 stk1 stk2 : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = Int64.ofBitVec ((bcOpEntryPc opc).zeroExtend 64))
    (hsWf : Slots8Wf s)
    (ha0 : ks₀.data.regs.get .a0 = slotAddr slotBase dst)
    (ha1 : ks₀.data.regs.get .a1 = slotAddr slotBase a)
    (ha2 : ks₀.data.regs.get .a2 = slotAddr slotBase b)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = ra)
    (hslotNe0 : slotAddr slotBase a ≠ 0#32)
    (halSlot : isAligned .W32 slotBase = true) (halSp : isAligned .W32 sp = true)
    (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec stk0).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec stk1).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec stk2).At (sp + (-4#32))) ⋆
      Slots8At slotBase s ⋆ R)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (stk0' stk1' stk2' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (bcOpPcs opc).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (bcOpIoOps (c01PrivFifo cid) opc (s a) (s b)) (bcOpPcs opc)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec stk0').At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec stk1').At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec stk2').At (sp + (-4#32))) ⋆
        Slots8At slotBase (slotsSet s dst (bcOpWords opc (s a) (s b))) ⋆ R) ∧
      ks'.data.regs.get .a0 = slotAddr slotBase dst ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  have halAt : ∀ i : Fin 8, isAligned .W32 (slotAddr slotBase i) = true := fun i =>
    isAligned_w32_add halSlot (32 * i.val) (by omega)
  let Rest : Mem 32 → Prop :=
    sepList ((([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter (· ≠ dst)).map
      (fun k => WordsAt (slotAddr slotBase k) (s k)))
  obtain ⟨hFocEq, hUnfocEq, hOth⟩ := sepList_slot_list slotBase s dst
  have hmemFoc : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec stk0).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec stk1).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec stk2).At (sp + (-4#32))) ⋆
      WordsAt (slotAddr slotBase dst) (s dst) ⋆ (Rest ⋆ R) := by
    rw [hFocEq] at hmem
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  have hW8Slot : ∀ (i : Fin 8) (v0 v1 v2 : BitVec 32) (dm : Mem 32),
      (dm =⋆ Eq ((UInt32.ofBitVec v0).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec v1).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec v2).At (sp + (-4#32))) ⋆
        WordsAt (slotAddr slotBase dst) (s dst) ⋆ (Rest ⋆ R)) →
      Words8In dm (slotAddr slotBase i) (s i) := by
    intro i v0 v1 v2 dm hm
    by_cases hi : i = dst
    · subst hi
      rw [sep_rot4] at hm
      exact words8In_of_wordsAt_sep (hsWf i) hm
    · obtain ⟨Rest2, hRest2⟩ := hOth i hi
      rw [sep_pull5_to_front] at hm
      have h2 := sep_mono_l hRest2 dm hm
      exact words8In_of_wordsAt_sep (hsWf i) (by simpa only [Std.ExtHashMap.sep_assoc] using h2)
  match opc with
  | 0 =>
    obtain ⟨c', sh', ks', hE, hrel', hpc', hmem', ha0', hsp', hra', hfif', hfoth', hdom', hoff'⟩ :=
      c01_fe_mul_io hcid hrel₀ hlocal₀ (by simpa [bcOpEntryPc, pcAt] using hpc₀)
        (hsWf dst) (hsWf a) (hsWf b) ha0 ha1 ha2 hsp hra hslotNe0
        (halAt dst) (halAt a) (halAt b) halSp hraEven hmemFoc (hW8Slot a) (hW8Slot b) hfifEmpty
    refine ⟨c', sh', ks', ra, slotAddr slotBase dst, 0#32, hE, hrel', hpc', ?_, ha0', hsp', hra',
      hfif', hfoth', hdom', hoff'⟩
    rw [hUnfocEq]
    dsimp only [Rest, bcOpWords] at hmem' ⊢
    simpa only [Std.ExtHashMap.sep_assoc] using hmem'
  | 1 =>
    have hAlias : ∀ i : Fin 8,
        AliasSafeSrc (slotAddr slotBase dst) (slotAddr slotBase i) (s dst) (s i)
          (Eq ((UInt32.ofBitVec stk0).At (sp + (-12#32))) ⋆
            Eq ((UInt32.ofBitVec stk1).At (sp + (-8#32))) ⋆
            Eq ((UInt32.ofBitVec stk2).At (sp + (-4#32))) ⋆ Rest ⋆ R) := by
      intro i
      by_cases hi : i = dst
      · subst hi
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨Rest2, hRest2⟩ := hOth i hi
        refine Or.inr ⟨Rest2 ⋆ Eq ((UInt32.ofBitVec stk0).At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec stk1).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec stk2).At (sp + (-4#32))) ⋆ R, fun m hm => ?_⟩
        rw [sep_rot4] at hm
        have h2 := sep_mono_l hRest2 m hm
        simpa only [Std.ExtHashMap.sep_assoc] using h2
    have hmemAdd : ks₀.data.dmem =⋆
        WordsAt (slotAddr slotBase dst) (s dst) ⋆
        (Eq ((UInt32.ofBitVec stk0).At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec stk1).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec stk2).At (sp + (-4#32))) ⋆ Rest ⋆ R) := by
      rw [sep_rot4] at hmemFoc
      simpa only [Std.ExtHashMap.sep_assoc] using hmemFoc
    obtain ⟨c', sh', ks', hE, hrel', hpc', hmem', ha0', hoth', hdom', hoff'⟩ :=
      c01_fe_add_io hrel₀ hlocal₀ (by simpa [bcOpEntryPc, pcAt] using hpc₀)
        (hsWf dst) (hsWf a) (hsWf b) ha0 ha1 ha2 hra (halAt dst) (halAt a) (halAt b) hraEven
        hmemAdd (hAlias a) (hAlias b)
    have hfifEq : sh'.fifos = sh₀.fifos :=
      (hE (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
    refine ⟨c', sh', ks', stk0, stk1, stk2, hE, hrel', hpc', ?_, ha0',
      (hoth' .sp (Or.inr (Or.inl rfl))).trans hsp,
      (hoth' .ra (Or.inl rfl)).trans hra,
      by rw [hfifEq]; exact hfifEmpty, fun _ _ => by rw [hfifEq], hdom', hoff'⟩
    rw [hUnfocEq, sep_ins_slot]
    dsimp only [Rest, bcOpWords] at hmem' ⊢
    exact hmem'
  | _ + 2 =>
    have hmemSub : ks₀.data.dmem =⋆
        WordsAt (slotAddr slotBase dst) (s dst) ⋆
        (Eq ((UInt32.ofBitVec stk0).At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec stk1).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec stk2).At (sp + (-4#32))) ⋆ Rest ⋆ R) := by
      rw [sep_rot4] at hmemFoc
      simpa only [Std.ExtHashMap.sep_assoc] using hmemFoc
    obtain ⟨c', sh', ks', hE, hrel', hpc', hmem', ha0', hoth', hdom', hoff'⟩ :=
      c01_fe_sub_io hrel₀ hlocal₀ (by simpa [bcOpEntryPc, pcAt] using hpc₀)
        (hsWf dst) ha0 ha1 ha2 hra (halAt dst) (halAt a) (halAt b) hraEven
        hmemSub (hW8Slot a stk0 stk1 stk2 ks₀.data.dmem hmemFoc)
        (hW8Slot b stk0 stk1 stk2 ks₀.data.dmem hmemFoc)
    have hfifEq : sh'.fifos = sh₀.fifos :=
      (hE (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
    refine ⟨c', sh', ks', stk0, stk1, stk2, hE, hrel', hpc', ?_, ha0',
      (hoth' .sp (Or.inr (Or.inl rfl))).trans hsp,
      (hoth' .ra (Or.inl rfl)).trans hra,
      by rw [hfifEq]; exact hfifEmpty, fun _ _ => by rw [hfifEq], hdom', hoff'⟩
    rw [hUnfocEq, sep_ins_slot]
    dsimp only [Rest, bcOpWords] at hmem' ⊢
    exact hmem'

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
