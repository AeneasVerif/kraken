/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrMemUtil
import Kraken.RISCV.Regs

/-!
# `is_zero_frozen`, `ct_scan_tbl` & `cneg_lazy` CT Specs (`SubrHelpers`)

1. `ecdh_isZeroFrozen_spec` (`0x844`): freezes `Fe8` in-place,
  returns `0xffffffff#32` iff `0 (mod p)`.
2. `ecdh_ctScanTbl_spec` (`0x268`): CT table scan over `tbl[0..3]` into `(S3, S4)`.
3. `ecdh_cnegLazy_spec` (`0x29c`): CT conditional negation of `Fe8` at `a0` under `a2 ∈ {0, 1}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. `is_zero_frozen` (`0x844`) -/

/-- OR-reduction loop leakage of `is_zero_frozen` (`0x84e..0x856`) for `n` iterations. -/
noncomputable def isZeroOrLoopLeak (ptr : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    [.fetch 0x84e#32 2, .load ptr .W32, .fetch 0x850#32 2, .fetch 0x852#32 2,
     .fetch 0x854#32 2, .fetch 0x856#32 2, .branch (decide (k ≠ 0))] ++
    isZeroOrLoopLeak (ptr + 4#32) k

/-- Full `CtProfile.bao1x` leakage of `is_zero_frozen` (`0x844..0x862`). -/
noncomputable def isZeroFrozenLeak (sp0 ptr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x844#32 2, .store (sp0 + 4#32) .W32, .fetch 0x846#32 2, .fetch 0x848#32 2, .jump] ++
  feFreezeBodyLeak 0xac8#32 ptr ++ [.fetch (0xac8#32 + 84#32) 4, .jump] ++
  lazyFoldAddLeak 0x88c#32 ptr 0x84a#32 ++
  [.fetch 0x84a#32 2, .fetch 0x84c#32 2] ++
  isZeroOrLoopLeak ptr 8 ++
  [.fetch 0x858#32 4, .fetch 0x85c#32 4, .fetch 0x860#32 2, .load (sp0 + 4#32) .W32,
   .fetch 0x862#32 2, .jalr (ra &&& ~~~1#32)]

private theorem orFold_eq_zero_iff (ws : List (BitVec 32)) :
    ws.foldl (· ||| ·) 0#32 = 0#32 ↔ ∀ w ∈ ws, w = 0#32 := by
  suffices ∀ acc, ws.foldl (· ||| ·) acc = 0#32 ↔ acc = 0#32 ∧ ∀ w ∈ ws, w = 0#32 by
    simpa using this 0#32
  induction ws with
  | nil => intro acc; simp
  | cons w rest ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
    have hor0 : acc ||| w = 0#32 ↔ acc = 0#32 ∧ w = 0#32 := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          have := congrArg (fun x => x.getLsbD i) h
          simp [BitVec.getLsbD_or] at this ⊢; exact this.1
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          have := congrArg (fun x => x.getLsbD i) h
          simp [BitVec.getLsbD_or] at this ⊢; exact this.2
      · rintro ⟨rfl, rfl⟩; rfl
    rw [hor0, and_assoc]

private theorem fe8_allZero_iff (x : Fe8) :
    (∀ w ∈ x.toList, w = 0#32) ↔ x.val = 0 := by
  rcases x with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
  simp only [Fe8.toList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Fe8.val]
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · intro h
    refine ⟨BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)⟩

private theorem evalAluOps_orStep (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(2, .OR .a1 .a1 .a3), (2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a2 .a2 (.int64 (-1)))]
    rf'.get .a0 = rf.get .a0 + 4#32 ∧
    rf'.get .a1 = (rf.get .a1 ||| rf.get .a3) ∧
    rf'.get .a2 = rf.get .a2 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp := by
  cases rf; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_orMask (rf : RegFile 32) :
    let rf' := evalAluOps rf [(4, .SLTIU .a0 .a1 (.int64 1)), (4, .SUB .a0 .x0 .a0)]
    rf'.get .a0 = 0#32 - cond ((rf.get .a1).ult 1#32) 1#32 0#32 ∧
    rf'.get .sp = rf.get .sp := by
  cases rf
  exact ⟨rfl, rfl⟩

/-- **`is_zero_frozen` (`0x844`) CT Spec:** freezes `Fe8` in-place at `a0 = ptr`, returns
`a0 = 0xffffffff#32` iff `x.val % p256 = 0` else `0#32`, saving/restoring `ra` at `4(sp)`. -/
theorem ecdh_isZeroFrozen_spec {sp0 ptr oldRa : BitVec 32} {x : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hspAl : isAligned .W32 sp0 = true) (hpAl : isAligned .W32 ptr = true)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = ptr)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec oldRa).At (sp0 + 4#32)) ⋆ fe8At ptr x ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = (if x.val % p256 = 0 then 0xffffffff#32 else 0#32) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = x.val % p256 ∧ out.val < p256 ∧
          st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆
            fe8At ptr out ⋆ R) ∧
        st.leak = tr ++ isZeroFrozenLeak sp0 ptr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x844#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x844#32 0 = pcAt 0#32 0x844 := by unfold pcAt; simp
  rw [hpc0]
  have hsp4Al : isAligned .W32 (sp0 + 4#32) = true := isAligned32_add_const hspAl 4 (by decide)
  refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .ra) (rs1 := .sp) (old := oldRa)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp]; ecancel) (by rw [hsp]; exact hsp4Al) fun dm1 hdm1 => ?_
  rw [hsp] at hdm1
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .a1 .x0 .a0)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 2) (rd := .ra) (delta := 0x280)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcF : pcAt 0#32 (((0x844 + 2 + blockByteSize [(2, .ADD .a1 .x0 .a0)] : Nat) : Int) +
      (0x280 : Int64).toInt).toNat = pcAt 0xac8#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcF]
  refine eventually_trans _ _ _ _ (ecdh_feFreeze_spec (outPtr := ptr) (xPtr := ptr) (x := x) (old :=
    x) hpAl hpAl
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0])
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
          RegFile.get_x0, ha0, BitVec.zero_add])
    (fe8Readable_of_sep (by
      ecancel : dm1 =⋆ fe8At ptr x ⋆ (Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆ R)))
    (by ecancel : dm1 =⋆ fe8At ptr x ⋆ (Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆
      R)))
    fun st1 ⟨hpc1, ha0_1, hsp1, _, ⟨out, houtV, houtLt, hdm1'⟩, hlk1⟩ => ?_
  have hpc84a : st1.ms.pc = pcAt 0#32 0x84a := by
    rw [hpc1]; dsimp only; rw [RegFile.get_set_same _ (by decide)]; unfold pcAt blockByteSize;
      decide
  have hsp1' : st1.ms.data.regs.get .sp = sp0 := by
    rw [hsp1]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]
  rcases st1 with ⟨⟨⟨rf1, dm1', csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc84a ha0_1 hsp1' hdm1' hlk1
  subst hpc84a
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .ADDI .a1 .x0 (.int64 0)), (2, .ADDI .a2 .x0 (.int64 8))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hOrLoop : ∀ (m : Nat) (p : BitVec 32) (acc : BitVec 32) (ws : List (BitVec 32))
      (dm : MachineData 32) (F : Mem 32 → Prop) (t0 : LeakTrace 32),
      ws.length = m + 1 → m < 8 → isAligned .W32 p = true →
      dm.regs.get .a0 = p → dm.regs.get .a1 = acc → dm.regs.get .a2 = BitVec.ofNat 32 (m + 1) →
      (dm.dmem =⋆ wordsAt p ws ⋆ F) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st =>
          st.ms.pc = pcAt 0#32 0x858 ∧
          st.ms.data.regs.get .a1 = ws.foldl (· ||| ·) acc ∧
          st.ms.data.regs.get .sp = dm.regs.get .sp ∧
          st.ms.data.dmem = dm.dmem ∧
          st.leak = t0 ++ isZeroOrLoopLeak p (m + 1))
        ⟨⟨dm, pcAt 0#32 0x84e⟩, t0⟩ := by
    have hdLw : decodeAt ecdhImg 0x84e = some (2, ⟨.LW .a3 ⟨.a0, .int64 0⟩⟩) :=
      ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
    have hdBne : decodeAt ecdhImg 0x856 = some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) :=
      ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
    intro m
    induction m with
    | zero =>
      intro p acc ws dm F t0 hlen _ hpA ha0' ha1' ha2' hm'
      match ws, hlen with
      | [w], _ =>
        dsimp only [wordsAt] at hm'
        refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := w)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw
          (by rw [ha0', BitVec.add_zero]; ecancel) (by rw [ha0', BitVec.add_zero]; exact hpA) ?_
        refine ecdh_aluBlock_step (byteLen := 6)
          [(2, .OR .a1 .a1 .a3), (2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a2 .a2 (.int64 (-1)))]
          (by decide) (by decide) (by decide) (by decide +kernel) ?_
        let rf1 := evalAluOps (dm.regs.set .a3 w)
          [(2, .OR .a1 .a1 .a3), (2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a2 .a2 (.int64 (-1)))]
        have hst := evalAluOps_orStep (dm.regs.set .a3 w)
        have ha1n : rf1.get .a1 = (acc ||| w) := by
          rw [hst.2.1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            ha1']
        have ha2n : rf1.get .a2 = 0#32 := by
          rw [hst.2.2.1, RegFile.get_set_of_ne _ (by decide), ha2']
          decide
        have hspn : rf1.get .sp = dm.regs.get .sp := by
          rw [hst.2.2.2, RegFile.get_set_of_ne _ (by decide)]
        have hnt : (rf1.get .a2 != rf1.get .x0) = false := by
          rw [ha2n, RegFile.get_x0]
          decide
        refine reloc_bne_step (off := 0x856) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -8)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
          hdBne (fun h => by rw [hnt] at h; cases h) (fun h => by rw [hnt] at h; cases h)
          (fun h => by rw [hnt] at h; cases h) ?_
        dsimp only; rw [hnt]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine .done _ ⟨rfl, ha1n, hspn, rfl, ?_⟩
        rw [ha0', BitVec.add_zero]
        dsimp only [isZeroOrLoopLeak, aluBlockLeak, blockByteSize]
        simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]; rfl
    | succ j ih =>
      intro p acc ws dm F t0 hlen hlt8 hpA ha0' ha1' ha2' hm'
      match ws, hlen with
      | w :: wr, hwr =>
        have hwr' : wr.length = j + 1 := Nat.succ.inj hwr
        dsimp only [wordsAt] at hm'
        refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := w)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw
          (by rw [ha0', BitVec.add_zero]; ecancel) (by rw [ha0', BitVec.add_zero]; exact hpA) ?_
        refine ecdh_aluBlock_step (byteLen := 6)
          [(2, .OR .a1 .a1 .a3), (2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a2 .a2 (.int64 (-1)))]
          (by decide) (by decide) (by decide) (by decide +kernel) ?_
        let rf1 := evalAluOps (dm.regs.set .a3 w)
          [(2, .OR .a1 .a1 .a3), (2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a2 .a2 (.int64 (-1)))]
        have hst := evalAluOps_orStep (dm.regs.set .a3 w)
        have ha0n : rf1.get .a0 = p + 4#32 := by
          rw [hst.1, RegFile.get_set_of_ne _ (by decide), ha0']
        have ha1n : rf1.get .a1 = (acc ||| w) := by
          rw [hst.2.1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            ha1']
        have ha2n : rf1.get .a2 = BitVec.ofNat 32 (j + 1) := by
          rw [hst.2.2.1, RegFile.get_set_of_ne _ (by decide), ha2']
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add,
            show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
        have hspn : rf1.get .sp = dm.regs.get .sp := by
          rw [hst.2.2.2, RegFile.get_set_of_ne _ (by decide)]
        have ht : (rf1.get .a2 != rf1.get .x0) = true := by
          rw [ha2n, RegFile.get_x0]
          simp only [bne_iff_ne, ne_eq]
          intro h
          have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat] at this
          omega
        refine reloc_bne_step (off := 0x856) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -8)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
          hdBne (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
        dsimp only
        rw [ht]
        simp only [↓reduceIte]
        have hpcBack : pcAt 0#32 (((0x856 : Nat) : Int) + (-8 : Int64).toInt).toNat =
            pcAt 0#32 0x84e := by unfold pcAt; decide
        rw [hpcBack]
        have hdm_next : dm.dmem =⋆ wordsAt (p + 4#32) wr ⋆
            (Eq ((UInt32.ofBitVec w).At p) ⋆ F) := by
          have heq : (Eq ((UInt32.ofBitVec w).At p) ⋆ wordsAt (p + 4#32) wr ⋆ F) =
              (wordsAt (p + 4#32) wr ⋆ (Eq ((UInt32.ofBitVec w).At p) ⋆ F)) := by ecancel
          exact heq ▸ hm'
        refine eventually_trans _ _ _ _
          (ih (p + 4#32) (acc ||| w) wr { dm with regs := rf1 }
            (Eq ((UInt32.ofBitVec w).At p) ⋆ F) _
            hwr' (by omega) (isAligned32_add_const hpA 4 (by decide)) ha0n ha1n ha2n hdm_next)
          fun st ⟨hpc, ha1f, hspf, hdmf, hlkf⟩ =>
          .done _ ⟨hpc, ha1f, by rw [hspf, hspn], hdmf, ?_⟩
        rw [hlkf, ha0', BitVec.add_zero]
        dsimp only [isZeroOrLoopLeak, aluBlockLeak, blockByteSize]
        simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true,
          List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
  refine eventually_trans _ _ _ _ (hOrLoop 7 ptr 0#32 out.toList _
    (Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆ R) _
    rfl (by decide) hpAl
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0_1])
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
          RegFile.get_x0]; decide)
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide)
    (by rw [← fe8At_eq_wordsAt]; ecancel)) fun st2 ⟨hpc2, ha1_2, hsp2, hdm2, hlk2⟩ => ?_
  have hsp2' : st2.ms.data.regs.get .sp = sp0 := by
    rw [hsp2]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp1']
  rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc2 ha1_2 hsp2' hdm2 hlk2
  subst hpc2
  refine ecdh_aluBlock_step (byteLen := 8)
    [(4, .SLTIU .a0 .a1 (.int64 1)), (4, .SUB .a0 .x0 .a0)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hmk := evalAluOps_orMask rf2
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .ra) (rs1 := .sp) (v := d.regs.get .ra)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hmk.2, hsp2', hdm2]; ecancel)
    (by rw [hmk.2, hsp2']; exact hsp4Al) ?_
  refine reloc_ret_step (sz := 2) (by decide) (by rw [ecdhImg_size]; decide)
    (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  refine .done _ ⟨by rw [RegFile.get_set_same _ (by decide)], ?_,
    by rw [RegFile.get_set_of_ne _ (by decide), hmk.2, hsp2'],
    by rw [RegFile.get_set_same _ (by decide)],
    ⟨out, houtV, houtLt, by dsimp only; rw [hdm2]; ecancel⟩, ?_⟩
  · rw [RegFile.get_set_of_ne _ (by decide), hmk.1, ha1_2]
    have hiff : out.toList.foldl (· ||| ·) 0#32 = 0#32 ↔ x.val % p256 = 0 := by
      rw [orFold_eq_zero_iff, fe8_allZero_iff, houtV]
    by_cases hz : x.val % p256 = 0
    · rw [ite_eq_left hz, hiff.mpr hz]; decide
    · rw [ite_eq_right hz]
      have hne : out.toList.foldl (· ||| ·) 0#32 ≠ 0#32 := fun h => hz (hiff.mp h)
      have hult : (out.toList.foldl (· ||| ·) 0#32).ult 1#32 = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        have : (out.toList.foldl (· ||| ·) 0#32).toNat ≠ 0 :=
          fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      rw [hult]; decide
  · rw [hlk2, hlk1, RegFile.get_set_same _ (by decide), hmk.2, hsp2', hsp]
    dsimp only; rw [RegFile.get_set_same _ (by decide)]
    dsimp only [isZeroFrozenLeak, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

/-! ## 2. `ct_scan_tbl` (`0x268`) -/

/-- Leakage of one iteration of `ct_scan_tbl` (`0x278..0x292`). -/
noncomputable def ctScanIterLeak (sp0 : BitVec 32) (i : Nat) : LeakTrace 32 :=
  aluBlockLeak 0#32 0x278 [(4, .XOR .a3 .s0 .gp), (4, .SLTIU .a3 .a3 (.int64 1)),
    (4, .SUB .t0 .x0 .a3), (2, .ADDI .a0 .sp (.int64 0x80)), (2, .ADD .a1 .x0 .s1)] ++
  [.fetch 0x288#32 2, .jump] ++
  cmov16Leak (sp0 + 0x80#32) (sp0 + BitVec.ofNat 32 (0x140 + 64 * i)) 0x28a#32 ++
  aluBlockLeak 0#32 0x28a [(4, .ADDI .s1 .s1 (.int64 0x40)), (2, .ADDI .s0 .s0 (.int64 1)),
    (2, .ADDI .a3 .x0 (.int64 5))] ++
  [.fetch 0x292#32 4, .branch (decide (i < 3))]

/-- Full `CtProfile.bao1x` leakage of `ct_scan_tbl` (`0x268..0x298`). -/
noncomputable def ctScanTblLeak (sp0 ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x268#32 2, .store (sp0 + 4#32) .W32] ++
  aluBlockLeak 0#32 0x26a [(2, .ADD .gp .x0 .a0), (2, .ADDI .a0 .sp (.int64 0x80)),
    (2, .ADDI .a1 .x0 (.int64 16))] ++
  [.fetch 0x270#32 4, .jump] ++
  zeroWLoopLeak 0xb48#32 (sp0 + 0x80#32) 16 ++ [.fetch (0xb48#32 + 10#32) 2, .jalr 0x274#32] ++
  aluBlockLeak 0#32 0x274 [(2, .ADDI .s0 .x0 (.int64 1)), (2, .ADDI .s1 .sp (.int64 0x140))] ++
  ctScanIterLeak sp0 0 ++ ctScanIterLeak sp0 1 ++ ctScanIterLeak sp0 2 ++ ctScanIterLeak sp0 3 ++
  [.fetch 0x296#32 2, .load (sp0 + 4#32) .W32, .fetch 0x298#32 2, .jalr (ra &&& ~~~1#32)]

private theorem evalAluOps_ctScanPre (rf : RegFile 32) :
    let rf' := evalAluOps rf [(4, .XOR .a3 .s0 .gp), (4, .SLTIU .a3 .a3 (.int64 1)),
      (4, .SUB .t0 .x0 .a3), (2, .ADDI .a0 .sp (.int64 0x80)), (2, .ADD .a1 .x0 .s1)]
    rf'.get .t0 = 0#32 - cond ((rf.get .s0 ^^^ rf.get .gp).ult 1#32) 1#32 0#32 ∧
    rf'.get .a0 = rf.get .sp + 0x80#32 ∧ rf'.get .a1 = 0#32 + rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .gp = rf.get .gp ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_ctScanPost (rf : RegFile 32) :
    let rf' := evalAluOps rf [(4, .ADDI .s1 .s1 (.int64 0x40)), (2, .ADDI .s0 .s0 (.int64 1)),
      (2, .ADDI .a3 .x0 (.int64 5))]
    rf'.get .s1 = rf.get .s1 + 0x40#32 ∧ rf'.get .s0 = rf.get .s0 + 1#32 ∧
    rf'.get .a3 = 5#32 ∧ rf'.get .sp = rf.get .sp ∧ rf'.get .gp = rf.get .gp := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ctMask_eq {idx mag : Nat} (hi : idx ≤ 4) (hm : mag ≤ 4) :
    (0#32 - cond ((BitVec.ofNat 32 idx ^^^ BitVec.ofNat 32 mag).ult 1#32) 1#32 0#32 : BitVec 32) =
      if idx = mag then 0xffffffff#32 else 0#32 := by
  have hx : BitVec.ofNat 32 idx ^^^ BitVec.ofNat 32 mag = 0#32 ↔ idx = mag := by
    constructor
    · intro h
      have heq : BitVec.ofNat 32 idx = BitVec.ofNat 32 mag := by
        have := congrArg (· ^^^ BitVec.ofNat 32 mag) h
        simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using this
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    · rintro rfl
      exact BitVec.xor_self
  by_cases h : idx = mag
  · rw [ite_eq_left h, hx.mpr h]
    decide
  · rw [ite_eq_right h]
    have hne : BitVec.ofNat 32 idx ^^^ BitVec.ofNat 32 mag ≠ 0#32 := fun he => h (hx.mp he)
    have hult : (BitVec.ofNat 32 idx ^^^ BitVec.ofNat 32 mag).ult 1#32 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      have : (BitVec.ofNat 32 idx ^^^ BitVec.ofNat 32 mag).toNat ≠ 0 :=
        fun h0 => hne (BitVec.eq_of_toNat_eq h0)
      omega
    rw [hult]
    decide

private theorem ctScan_iter_spec {sp0 : BitVec 32} {i mag : Nat}
    {curX curY eX eY : Fe8} {d : MachineData 32} {F : Mem 32 → Prop} {tr : LeakTrace 32}
    (hi : i < 4) (hmag : mag ≤ 4) (hspAl : isAligned .W32 sp0 = true)
    (hsp : d.regs.get .sp = sp0) (hgp : d.regs.get .gp = BitVec.ofNat 32 mag)
    (hs0 : d.regs.get .s0 = BitVec.ofNat 32 (i + 1))
    (hs1 : d.regs.get .s1 = sp0 + BitVec.ofNat 32 (0x140 + 64 * i))
    (hmem : d.dmem =⋆ fe8At (sp0 + 0x80#32) curX ⋆ fe8At (sp0 + 0xa0#32) curY ⋆
      fe8At (sp0 + BitVec.ofNat 32 (0x140 + 64 * i)) eX ⋆
      fe8At (sp0 + BitVec.ofNat 32 (0x140 + 64 * i) + 32#32) eY ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = (if i < 3 then pcAt 0#32 0x278 else pcAt 0#32 0x296) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .gp = BitVec.ofNat 32 mag ∧
        st.ms.data.regs.get .s0 = BitVec.ofNat 32 (i + 2) ∧
        st.ms.data.regs.get .s1 = sp0 + BitVec.ofNat 32 (0x140 + 64 * (i + 1)) ∧
        (st.ms.data.dmem =⋆
          fe8At (sp0 + 0x80#32) (if i + 1 = mag then eX else curX) ⋆
          fe8At (sp0 + 0xa0#32) (if i + 1 = mag then eY else curY) ⋆
          fe8At (sp0 + BitVec.ofNat 32 (0x140 + 64 * i)) eX ⋆
          fe8At (sp0 + BitVec.ofNat 32 (0x140 + 64 * i) + 32#32) eY ⋆ F) ∧
        st.leak = tr ++ ctScanIterLeak sp0 i)
      ⟨⟨d, pcAt 0#32 0x278⟩, tr⟩ := by
  refine ecdh_aluBlock_step (byteLen := 16)
    [(4, .XOR .a3 .s0 .gp), (4, .SLTIU .a3 .a3 (.int64 1)),
     (4, .SUB .t0 .x0 .a3), (2, .ADDI .a0 .sp (.int64 0x80)), (2, .ADD .a1 .x0 .s1)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hpre := evalAluOps_ctScanPre d.regs
  have hmaskV : (evalAluOps d.regs [(4, .XOR .a3 .s0 .gp), (4, .SLTIU .a3 .a3 (.int64 1)),
      (4, .SUB .t0 .x0 .a3), (2, .ADDI .a0 .sp (.int64 0x80)), (2, .ADD .a1 .x0 .s1)]).get .t0 =
      (if i + 1 = mag then 0xffffffff#32 else 0#32) := by
    rw [hpre.1, hs0, hgp]; exact ctMask_eq (by omega) hmag
  refine reloc_jal_step (sz := 2) (rd := .ra) (delta := 0x600)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC : pcAt 0#32 (((0x278 + blockByteSize [(4, .XOR .a3 .s0 .gp),
      (4, .SLTIU .a3 .a3 (.int64 1)), (4, .SUB .t0 .x0 .a3), (2, .ADDI .a0 .sp (.int64 0x80)),
      (2, .ADD .a1 .x0 .s1)] : Nat) : Int) + (0x600 : Int64).toInt).toNat = pcAt 0x888#32 0 := by
    unfold pcAt blockByteSize; decide
  rw [hpcC]
  refine eventually_trans _ _ _ _ (ecdh_cmov16_spec (dstPtr := sp0 + 0x80#32)
    (srcPtr := sp0 + BitVec.ofNat 32 (0x140 + 64 * i))
    (mask := if i + 1 = mag then 0xffffffff#32 else 0#32)
    (dx := curX) (dy := curY) (sx := eX) (sy := eY) (R := F)
    (by split <;> simp)
    (isAligned32_add_const hspAl 0x80 (by decide))
    (isAligned32_add_const hspAl (0x140 + 64 * i) (by omega))
    (by rw [RegFile.get_set_of_ne _ (by decide), hpre.2.1, hsp])
    (by rw [RegFile.get_set_of_ne _ (by decide), hpre.2.2.1, BitVec.zero_add, hs1])
    (by rw [RegFile.get_set_of_ne _ (by decide), hmaskV])
    (by rw [BitVec.add_assoc, show (0x80#32 + 32#32 : BitVec 32) = 0xa0#32 by decide]; exact hmem))
    fun st1 ⟨hpc1, hsp1, _, hgp1, hs01, hs11, _, hdm1, hlk1⟩ => ?_
  have hpc28a : st1.ms.pc = pcAt 0#32 0x28a := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt blockByteSize; decide
  have hsp1' : st1.ms.data.regs.get .sp = sp0 := by
    rw [hsp1, RegFile.get_set_of_ne _ (by decide), hpre.2.2.2.1, hsp]
  have hgp1' : st1.ms.data.regs.get .gp = BitVec.ofNat 32 mag := by
    rw [hgp1, RegFile.get_set_of_ne _ (by decide), hpre.2.2.2.2.1, hgp]
  have hs01' : st1.ms.data.regs.get .s0 = BitVec.ofNat 32 (i + 1) := by
    rw [hs01, RegFile.get_set_of_ne _ (by decide), hpre.2.2.2.2.2.1, hs0]
  have hs11' : st1.ms.data.regs.get .s1 = sp0 + BitVec.ofNat 32 (0x140 + 64 * i) := by
    rw [hs11, RegFile.get_set_of_ne _ (by decide), hpre.2.2.2.2.2.2, hs1]
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  dsimp only at hpc28a hsp1' hgp1' hs01' hs11' hdm1 hlk1
  subst hpc28a
  refine ecdh_aluBlock_step (byteLen := 8)
    [(4, .ADDI .s1 .s1 (.int64 0x40)), (2, .ADDI .s0 .s0 (.int64 1)), (2, .ADDI .a3 .x0 (.int64 5))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  let rf2 := evalAluOps d1.regs [(4, .ADDI .s1 .s1 (.int64 0x40)),
    (2, .ADDI .s0 .s0 (.int64 1)), (2, .ADDI .a3 .x0 (.int64 5))]
  have hpost := evalAluOps_ctScanPost d1.regs
  have hs0n : rf2.get .s0 = BitVec.ofNat 32 (i + 2) := by
    rw [hpost.2.1, hs01']
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hs1n : rf2.get .s1 = sp0 + BitVec.ofNat 32 (0x140 + 64 * (i + 1)) := by
    rw [hpost.1, hs11', BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hslt : (rf2.get .s0).slt (rf2.get .a3) = decide (i < 3) := by
    rw [hs0n, hpost.2.2.1]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  refine reloc_blt_step (sz := 4) (rs1 := .s0) (rs2 := .a3) (delta := -26)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only; rw [hslt]
  refine .done _ ⟨?_, by rw [hpost.2.2.2.1, hsp1'], by rw [hpost.2.2.2.2, hgp1'], hs0n, hs1n, ?_,
    ?_⟩
  · by_cases hlt3 : i < 3
    · rw [ite_eq_left hlt3, show decide (i < 3) = true from decide_eq_true hlt3]
      simp only [↓reduceIte]; unfold pcAt blockByteSize; decide
    · rw [ite_eq_right hlt3, show decide (i < 3) = false from decide_eq_false hlt3]
      simp only [Bool.false_eq_true, ↓reduceIte]; unfold pcAt blockByteSize; decide
  · rw [BitVec.add_assoc, show (0x80#32 + 32#32 : BitVec 32) = 0xa0#32 by decide] at hdm1
    by_cases hm : i + 1 = mag
    · simp only [hm, ↓reduceIte, show (0xffffffff#32 == 0#32) = false by decide,
        Bool.false_eq_true] at hdm1 ⊢; exact hdm1
    · simp only [hm, ↓reduceIte, beq_self_eq_true] at hdm1 ⊢; exact hdm1
  · rw [hlk1, RegFile.get_set_same _ (by decide)]
    dsimp only [ctScanIterLeak, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

/-- **`ct_scan_tbl` (`0x268`) CT Spec:** selects entry `mag ∈ {0..4}` from `tbl[0..3]` at
`sp+320..sp+575` into `(S3, S4) = (sp+128, sp+160)` (`(0, 0)` when `mag = 0`, `tbl[mag-1]`
when `1 ≤ mag ≤ 4`), preserving `tbl[0..3]`, `sp`, and `ra`. -/
theorem ecdh_ctScanTbl_spec {sp0 oldRa : BitVec 32} {mag : Nat}
    {s3old s4old : Fe8} {tbl : Fin 4 → Fe8 × Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hmag : mag ≤ 4) (hspAl : isAligned .W32 sp0 = true)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = BitVec.ofNat 32 mag)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec oldRa).At (sp0 + 4#32)) ⋆
      fe8At (sp0 + 0x80#32) s3old ⋆ fe8At (sp0 + 0xa0#32) s4old ⋆
      fe8At (sp0 + 0x140#32) (tbl 0).1 ⋆ fe8At (sp0 + 0x160#32) (tbl 0).2 ⋆
      fe8At (sp0 + 0x180#32) (tbl 1).1 ⋆ fe8At (sp0 + 0x1a0#32) (tbl 1).2 ⋆
      fe8At (sp0 + 0x1c0#32) (tbl 2).1 ⋆ fe8At (sp0 + 0x1e0#32) (tbl 2).2 ⋆
      fe8At (sp0 + 0x200#32) (tbl 3).1 ⋆ fe8At (sp0 + 0x220#32) (tbl 3).2 ⋆ R) :
    let zeroFe : Fe8 := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    let res : Fe8 × Fe8 :=
      if h : 1 ≤ mag ∧ mag ≤ 4 then tbl ⟨mag - 1, by omega⟩ else (zeroFe, zeroFe)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆
          fe8At (sp0 + 0x80#32) res.1 ⋆ fe8At (sp0 + 0xa0#32) res.2 ⋆
          fe8At (sp0 + 0x140#32) (tbl 0).1 ⋆ fe8At (sp0 + 0x160#32) (tbl 0).2 ⋆
          fe8At (sp0 + 0x180#32) (tbl 1).1 ⋆ fe8At (sp0 + 0x1a0#32) (tbl 1).2 ⋆
          fe8At (sp0 + 0x1c0#32) (tbl 2).1 ⋆ fe8At (sp0 + 0x1e0#32) (tbl 2).2 ⋆
          fe8At (sp0 + 0x200#32) (tbl 3).1 ⋆ fe8At (sp0 + 0x220#32) (tbl 3).2 ⋆ R) ∧
        st.leak = tr ++ ctScanTblLeak sp0 (d.regs.get .ra))
      ⟨⟨d, pcAt 0x268#32 0⟩, tr⟩ := by
  dsimp only
  have hpc0 : pcAt 0x268#32 0 = pcAt 0#32 0x268 := by unfold pcAt; simp
  rw [hpc0]
  have hsp4Al : isAligned .W32 (sp0 + 4#32) = true := isAligned32_add_const hspAl 4 (by decide)
  have hs3Al : isAligned .W32 (sp0 + 0x80#32) = true := isAligned32_add_const hspAl 0x80 (by decide)
  refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .ra) (rs1 := .sp) (old := oldRa)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp]; ecancel) (by rw [hsp]; exact hsp4Al) fun dm1 hdm1 => ?_
  rw [hsp] at hdm1
  refine ecdh_aluBlock_step (byteLen := 6)
    [(2, .ADD .gp .x0 .a0), (2, .ADDI .a0 .sp (.int64 0x80)), (2, .ADDI .a1 .x0 (.int64 16))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 4) (rd := .ra) (delta := 0x8d8)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcZ : pcAt 0#32 (((0x268 + 2 + blockByteSize [(2, .ADD .gp .x0 .a0),
      (2, .ADDI .a0 .sp (.int64 0x80)), (2, .ADDI .a1 .x0 (.int64 16))] : Nat) : Int) +
      (0x8d8 : Int64).toInt).toNat = pcAt 0xb48#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcZ]
  have hlen16 : (s3old.toList ++ s4old.toList).length = 16 := rfl
  have h8 : ∀ f : Fe8, f.toList.length = 8 := fun _ => rfl
  have hdm1' : dm1 =⋆ wordsAt (sp0 + 0x80#32) (s3old.toList ++ s4old.toList) ⋆
      (Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆
      fe8At (sp0 + 0x140#32) (tbl 0).1 ⋆ fe8At (sp0 + 0x160#32) (tbl 0).2 ⋆
      fe8At (sp0 + 0x180#32) (tbl 1).1 ⋆ fe8At (sp0 + 0x1a0#32) (tbl 1).2 ⋆
      fe8At (sp0 + 0x1c0#32) (tbl 2).1 ⋆ fe8At (sp0 + 0x1e0#32) (tbl 2).2 ⋆
      fe8At (sp0 + 0x200#32) (tbl 3).1 ⋆ fe8At (sp0 + 0x220#32) (tbl 3).2 ⋆ R) := by
    rw [wordsAt_append _ _ _ (by rw [h8, h8]; decide), ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt,
      show BitVec.ofNat 32 (4 * s3old.toList.length) = 32#32 from rfl, BitVec.add_assoc,
      show (0x80#32 + 32#32 : BitVec 32) = 0xa0#32 by decide]
    ecancel
  refine eventually_trans _ _ _ _ (ecdh_zeroW_gp_spec (dstPtr := sp0 + 0x80#32)
    (dst := s3old.toList ++ s4old.toList)
    (by rw [hlen16]; decide) (by rw [hlen16]; decide) hs3Al
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]; rfl)
    (by rw [hlen16]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
          RegFile.get_x0]; decide)
    hdm1') fun st1 ⟨hpc1, hsp1, _, hgp1, hdm2, hlk1⟩ => ?_
  have hpc274 : st1.ms.pc = pcAt 0#32 0x274 := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt blockByteSize; decide
  have hsp1' : st1.ms.data.regs.get .sp = sp0 := by
    rw [hsp1]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]
  have hgp1' : st1.ms.data.regs.get .gp = BitVec.ofNat 32 mag := by
    rw [hgp1]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
      RegFile.get_x0, ha0, BitVec.zero_add]
  rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc274 hsp1' hgp1' hdm2 hlk1
  subst hpc274
  have hdm2' : dm1 =⋆
      fe8At (sp0 + 0x80#32) ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ ⋆
      fe8At (sp0 + 0xa0#32) ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ ⋆
      fe8At (sp0 + 0x140#32) (tbl 0).1 ⋆ fe8At (sp0 + 0x160#32) (tbl 0).2 ⋆
      fe8At (sp0 + 0x180#32) (tbl 1).1 ⋆ fe8At (sp0 + 0x1a0#32) (tbl 1).2 ⋆
      fe8At (sp0 + 0x1c0#32) (tbl 2).1 ⋆ fe8At (sp0 + 0x1e0#32) (tbl 2).2 ⋆
      fe8At (sp0 + 0x200#32) (tbl 3).1 ⋆ fe8At (sp0 + 0x220#32) (tbl 3).2 ⋆
      (Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆ R) := by
    rw [hlen16, show List.replicate 16 0#32 =
        (⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ : Fe8).toList ++
        (⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ : Fe8).toList from rfl,
      wordsAt_append _ _ _ (by decide), ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt,
      show BitVec.ofNat 32 (4 *
        (⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ : Fe8).toList.length) = 32#32 from rfl,
      BitVec.add_assoc, show (0x80#32 + 32#32 : BitVec 32) = 0xa0#32 by decide] at hdm2
    ecancel
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .ADDI .s0 .x0 (.int64 1)), (2, .ADDI .s1 .sp (.int64 0x140))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  let T0 := fe8At (sp0 + 0x140#32) (tbl 0).1 ⋆ fe8At (sp0 + 0x160#32) (tbl 0).2
  let T1 := fe8At (sp0 + 0x180#32) (tbl 1).1 ⋆ fe8At (sp0 + 0x1a0#32) (tbl 1).2
  let T2 := fe8At (sp0 + 0x1c0#32) (tbl 2).1 ⋆ fe8At (sp0 + 0x1e0#32) (tbl 2).2
  let T3 := fe8At (sp0 + 0x200#32) (tbl 3).1 ⋆ fe8At (sp0 + 0x220#32) (tbl 3).2
  let Rra := Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆ R
  refine eventually_trans _ _ _ _ (ctScan_iter_spec (sp0 := sp0) (i := 0) (mag := mag)
    (curX := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩)
    (curY := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩)
    (eX := (tbl 0).1) (eY := (tbl 0).2) (F := T1 ⋆ T2 ⋆ T3 ⋆ Rra)
    (by decide) hmag hspAl
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp1'])
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hgp1'])
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), RegFile.get_x0]
        decide)
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp1']
        rfl)
    (by dsimp only [T1, T2, T3, Rra]
        rw [show BitVec.ofNat 32 (0x140 + 64 * 0) = 0x140#32 from rfl, BitVec.add_assoc,
          show (0x140#32 + 32#32 : BitVec 32) = 0x160#32 by decide]
        ecancel))
    fun st2 ⟨hpc2, hsp2, hgp2, hs02, hs12, hdm3, hlk2⟩ => ?_
  rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc2 hsp2 hgp2 hs02 hs12 hdm3 hlk2
  simp only [show (0 : Nat) < 3 by decide, ↓reduceIte] at hpc2
  subst hpc2
  have hit1 := ctScan_iter_spec (sp0 := sp0) (i := 1) (mag := mag)
    (eX := (tbl 1).1) (eY := (tbl 1).2) (d := ⟨rf2, dm2, csrs2⟩) (F := T0 ⋆ T2 ⋆ T3 ⋆ Rra)
    (tr := tr2) (by decide) hmag hspAl hsp2 hgp2 hs02 hs12
    (by dsimp only [T0, T1, T2, T3, Rra] at hdm3 ⊢
        rw [show BitVec.ofNat 32 (0x140 + 64 * 1) = 0x180#32 from rfl, BitVec.add_assoc,
          show (0x180#32 + 32#32 : BitVec 32) = 0x1a0#32 by decide]
        rw [show BitVec.ofNat 32 (0x140 + 64 * 0) = 0x140#32 from rfl, BitVec.add_assoc,
          show (0x140#32 + 32#32 : BitVec 32) = 0x160#32 by decide] at hdm3
        ecancel)
  refine eventually_trans _ _ _ _ hit1 fun st3 ⟨hpc3, hsp3, hgp3, hs03, hs13, hdm4, hlk3⟩ => ?_
  rcases st3 with ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩
  dsimp only at hpc3 hsp3 hgp3 hs03 hs13 hdm4 hlk3
  simp only [show (1 : Nat) < 3 by decide, ↓reduceIte] at hpc3
  subst hpc3
  have hit2 := ctScan_iter_spec (sp0 := sp0) (i := 2) (mag := mag)
    (eX := (tbl 2).1) (eY := (tbl 2).2) (d := ⟨rf3, dm3, csrs3⟩) (F := T0 ⋆ T1 ⋆ T3 ⋆ Rra)
    (tr := tr3) (by decide) hmag hspAl hsp3 hgp3 hs03 hs13
    (by dsimp only [T0, T1, T2, T3, Rra] at hdm4 ⊢
        rw [show BitVec.ofNat 32 (0x140 + 64 * 2) = 0x1c0#32 from rfl, BitVec.add_assoc,
          show (0x1c0#32 + 32#32 : BitVec 32) = 0x1e0#32 by decide]
        rw [show BitVec.ofNat 32 (0x140 + 64 * 1) = 0x180#32 from rfl, BitVec.add_assoc,
          show (0x180#32 + 32#32 : BitVec 32) = 0x1a0#32 by decide] at hdm4
        ecancel)
  refine eventually_trans _ _ _ _ hit2 fun st4 ⟨hpc4, hsp4, hgp4, hs04, hs14, hdm5, hlk4⟩ => ?_
  rcases st4 with ⟨⟨⟨rf4, dm4, csrs4⟩, pc4⟩, tr4⟩
  dsimp only at hpc4 hsp4 hgp4 hs04 hs14 hdm5 hlk4
  simp only [show (2 : Nat) < 3 by decide, ↓reduceIte] at hpc4
  subst hpc4
  have hit3 := ctScan_iter_spec (sp0 := sp0) (i := 3) (mag := mag)
    (eX := (tbl 3).1) (eY := (tbl 3).2) (d := ⟨rf4, dm4, csrs4⟩) (F := T0 ⋆ T1 ⋆ T2 ⋆ Rra)
    (tr := tr4) (by decide) hmag hspAl hsp4 hgp4 hs04 hs14
    (by dsimp only [T0, T1, T2, T3, Rra] at hdm5 ⊢
        rw [show BitVec.ofNat 32 (0x140 + 64 * 3) = 0x200#32 from rfl, BitVec.add_assoc,
          show (0x200#32 + 32#32 : BitVec 32) = 0x220#32 by decide]
        rw [show BitVec.ofNat 32 (0x140 + 64 * 2) = 0x1c0#32 from rfl, BitVec.add_assoc,
          show (0x1c0#32 + 32#32 : BitVec 32) = 0x1e0#32 by decide] at hdm5
        ecancel)
  refine eventually_trans _ _ _ _ hit3 fun st5 ⟨hpc5, hsp5, _, _, _, hdm6, hlk5⟩ => ?_
  rcases st5 with ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr5⟩
  dsimp only at hpc5 hsp5 hdm6 hlk5
  simp only [show ¬((3 : Nat) < 3) by decide, ↓reduceIte] at hpc5
  subst hpc5
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .ra) (rs1 := .sp) (v := d.regs.get .ra)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only [Rra] at hdm6; rw [hsp5]; ecancel) (by rw [hsp5]; exact hsp4Al) ?_
  refine reloc_ret_step (sz := 2) (by decide) (by rw [ecdhImg_size]; decide)
    (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  refine .done _ ⟨by rw [RegFile.get_set_same _ (by decide)],
    by rw [RegFile.get_set_of_ne _ (by decide), hsp5],
    by rw [RegFile.get_set_same _ (by decide)], ?_, ?_⟩
  · dsimp only [T0, T1, T2, Rra] at hdm6
    dsimp only
    rw [show BitVec.ofNat 32 (0x140 + 64 * 3) = 0x200#32 from rfl, BitVec.add_assoc,
      show (0x200#32 + 32#32 : BitVec 32) = 0x220#32 by decide] at hdm6
    rcases (by omega : mag = 0 ∨ mag = 1 ∨ mag = 2 ∨ mag = 3 ∨ mag = 4) with
      rfl | rfl | rfl | rfl | rfl
    · rw [dite_eq_right (by decide : ¬(1 ≤ 0 ∧ 0 ≤ 4))]
      simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
        show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, ↓reduceIte] at hdm6
      ecancel
    · rw [dite_eq_left (by decide : 1 ≤ 1 ∧ 1 ≤ 4), show (⟨1 - 1, by omega⟩ : Fin 4) = 0 from rfl]
      simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide,
        show (4 : Nat) ≠ 1 by decide, ↓reduceIte] at hdm6
      ecancel
    · rw [dite_eq_left (by decide : 1 ≤ 2 ∧ 2 ≤ 4), show (⟨2 - 1, by omega⟩ : Fin 4) = 1 from rfl]
      simp only [show (3 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 2 by decide, ↓reduceIte] at hdm6
      ecancel
    · rw [dite_eq_left (by decide : 1 ≤ 3 ∧ 3 ≤ 4), show (⟨3 - 1, by omega⟩ : Fin 4) = 2 from rfl]
      simp only [show (4 : Nat) ≠ 3 by decide, ↓reduceIte] at hdm6
      ecancel
    · rw [dite_eq_left (by decide : 1 ≤ 4 ∧ 4 ≤ 4), show (⟨4 - 1, by omega⟩ : Fin 4) = 3 from rfl]
      simp only [↓reduceIte] at hdm6
      ecancel
  · rw [hlk5, hlk4, hlk3, hlk2, hlk1, hlen16, RegFile.get_set_same _ (by decide), hsp5, hsp]
    dsimp only; rw [RegFile.get_set_same _ (by decide)]
    dsimp only [ctScanTblLeak, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]; rfl

/-! ## 3. `cneg_lazy` (`0x29c`) -/

/-- Full `CtProfile.bao1x` leakage of `cneg_lazy` (`0x29c..0x2bc`). -/
noncomputable def cnegLazyLeak (sp0 ptr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x29c#32 2, .store (sp0 + 4#32) .W32,
   .fetch 0x29e#32 2, .store sp0 .W32,
   .fetch 0x2a0#32 2, .store (sp0 + 0x18#32) .W32,
   .fetch 0x2a2#32 2, .fetch 0x2a4#32 2, .jump] ++
  zero8Leak (sp0 + 0x120#32) 0x2a6#32 ++
  [.fetch 0x2a6#32 2, .fetch 0x2a8#32 2, .fetch 0x2aa#32 2, .load sp0 .W32,
   .fetch 0x2ac#32 2, .jump] ++
  feSubBodyLeak 0xa08#32 (sp0 + 0x120#32) ptr ++ [.fetch (0xa08#32 + 190#32) 2, .jump] ++
  lazyFoldSubLeak 0x8e8#32 (sp0 + 0x120#32) 0x2ae#32 ++
  [.fetch 0x2ae#32 2, .load (sp0 + 0x18#32) .W32, .fetch 0x2b0#32 4,
   .fetch 0x2b4#32 2, .load sp0 .W32, .fetch 0x2b6#32 2, .fetch 0x2b8#32 2, .jump] ++
  cmov8Leak ptr (sp0 + 0x120#32) 0x2ba#32 ++
  [.fetch 0x2ba#32 2, .load (sp0 + 4#32) .W32, .fetch 0x2bc#32 2, .jalr (ra &&& ~~~1#32)]

/-- **`cneg_lazy` (`0x29c`) CT Spec:** conditionally negates `Fe8` at `a0 = ptr` mod `p256`
when `a2 = 1#32` (leaves unchanged when `a2 = 0#32`), using scratch slots `0(sp), 4(sp), 24(sp)`
and `S8 = 0x120(sp)`. -/
theorem ecdh_cnegLazy_spec {sp0 ptr old0 old4 old24 : BitVec 32} {cond : BitVec 32}
    {x s8old : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hcond : cond = 0#32 ∨ cond = 1#32)
    (hspAl : isAligned .W32 sp0 = true) (hpAl : isAligned .W32 ptr = true)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = ptr) (ha2 : d.regs.get .a2 = cond)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec old0).At sp0) ⋆
      Eq ((UInt32.ofBitVec old4).At (sp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec old24).At (sp0 + 0x18#32)) ⋆
      fe8At ptr x ⋆ fe8At (sp0 + 0x120#32) s8old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out s8' : Fe8,
          out.val % p256 = (if cond = 0#32 then x.val % p256 else (p256 - x.val % p256) % p256) ∧
          st.ms.data.dmem =⋆
            Eq ((UInt32.ofBitVec ptr).At sp0) ⋆
            Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec cond).At (sp0 + 0x18#32)) ⋆
            fe8At ptr out ⋆ fe8At (sp0 + 0x120#32) s8' ⋆ R) ∧
        st.leak = tr ++ cnegLazyLeak sp0 ptr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x29c#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x29c#32 0 = pcAt 0#32 0x29c := by unfold pcAt; simp
  rw [hpc0]
  have hsp4Al : isAligned .W32 (sp0 + 4#32) = true := isAligned32_add_const hspAl 4 (by decide)
  have hsp24Al : isAligned .W32 (sp0 + 0x18#32) = true :=
    isAligned32_add_const hspAl 0x18 (by decide)
  have hs8Al : isAligned .W32 (sp0 + 0x120#32) = true :=
    isAligned32_add_const hspAl 0x120 (by decide)
  refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .ra) (rs1 := .sp) (old := old4)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp]; ecancel) (by rw [hsp]; exact hsp4Al) fun dm1 hdm1 => ?_
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a0) (rs1 := .sp) (old := old0)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp, BitVec.add_zero]; ecancel) (by rw [hsp, BitVec.add_zero]; exact hspAl)
    fun dm2 hdm2 => ?_
  refine reloc_sw_off (sz := 2) (off := 0x18) (rs2 := .a2) (rs1 := .sp) (old := old24)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp]; ecancel) (by rw [hsp]; exact hsp24Al) fun dm3 hdm3 => ?_
  rw [hsp, ha0, ha2, BitVec.add_zero] at hdm3
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 0x120))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 2) (rd := .ra) (delta := 0x5c0)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcZ8 : pcAt 0#32 (((0x29c + 2 + 2 + 2 +
    blockByteSize [(2, .ADDI .a0 .sp (.int64 0x120))] : Nat) : Int) +
      (0x5c0 : Int64).toInt).toNat = pcAt 0x864#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcZ8]
  refine eventually_trans _ _ _ _ (ecdh_zero8_spec (dstPtr := sp0 + 0x120#32) (old := s8old) hs8Al
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hsp]; rfl)
    (by ecancel : dm3 =⋆ fe8At (sp0 + 0x120#32) s8old ⋆
      (Eq ((UInt32.ofBitVec ptr).At sp0) ⋆ Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆
       Eq ((UInt32.ofBitVec cond).At (sp0 + 0x18#32)) ⋆ fe8At ptr x ⋆ R)))
    fun st1 ⟨hpc1, hsp1, _, hdm4, hlk1⟩ => ?_
  have hpc2a6 : st1.ms.pc = pcAt 0#32 0x2a6 := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt blockByteSize; decide
  have hsp1' : st1.ms.data.regs.get .sp = sp0 := by
    rw [hsp1]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]
  rcases st1 with ⟨⟨⟨rf1, dm1', csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc2a6 hsp1' hdm4 hlk1
  subst hpc2a6
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x120)), (2, .ADD .a1 .x0 .a0)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a2) (rs1 := .sp) (v := ptr)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hsp1', BitVec.add_zero]; ecancel)
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hsp1', BitVec.add_zero]; exact hspAl) ?_
  refine reloc_jal_step (sz := 2) (rd := .ra) (delta := 0x75c)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcSub : pcAt 0#32 (((0x2a6 + blockByteSize [(2, .ADDI .a0 .sp (.int64 0x120)),
      (2, .ADD .a1 .x0 .a0)] + 2 : Nat) : Int) + (0x75c : Int64).toInt).toNat =
      pcAt 0xa08#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcSub]
  refine eventually_trans _ _ _ _ (ecdh_feSub_spec (outPtr := sp0 + 0x120#32) (aPtr :=
    sp0 + 0x120#32) (bPtr := ptr)
    (a := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩) (b := x)
    (old := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩) hs8Al hs8Al hpAl
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hsp1']; rfl)
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), RegFile.get_x0, RegFile.get_set_same _ (by decide),
          hsp1', BitVec.zero_add]; rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    (fe8Readable_of_sep hdm4)
    (fe8Readable_of_sep (by
      ecancel : dm1' =⋆ fe8At ptr x ⋆
        (fe8At (sp0 + 0x120#32) ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ ⋆
       Eq ((UInt32.ofBitVec ptr).At sp0) ⋆ Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆
       Eq ((UInt32.ofBitVec cond).At (sp0 + 0x18#32)) ⋆ R)))
    hdm4) fun st2 ⟨hpc2, _, hsp2, _, ⟨negX, _, _, hnegMod, hdm5⟩, hlk2⟩ => ?_
  have hpc2ae : st2.ms.pc = pcAt 0#32 0x2ae := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt blockByteSize; decide
  have hsp2' : st2.ms.data.regs.get .sp = sp0 := by
    rw [hsp2]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp1']
  rcases st2 with ⟨⟨⟨rf2, dm2', csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc2ae hsp2' hdm5 hlk2
  subst hpc2ae
  refine reloc_lw_off (sz := 2) (off := 0x18) (rd := .t0) (rs1 := .sp) (v := cond)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp2']; ecancel) (by rw [hsp2']; exact hsp24Al) ?_
  refine ecdh_aluBlock_step (byteLen := 4) [(4, .SUB .t0 .x0 .t0)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a0) (rs1 := .sp) (v := ptr)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hsp2', BitVec.add_zero]; ecancel)
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hsp2', BitVec.add_zero]; exact hspAl) ?_
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a1 .sp (.int64 0x120))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 2) (rd := .ra) (delta := 0x5c4)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCm : pcAt 0#32 (((0x2ae + 2 + blockByteSize [(4, .SUB .t0 .x0 .t0)] + 2 +
      blockByteSize [(2, .ADDI .a1 .sp (.int64 0x120))] : Nat) : Int) +
      (0x5c4 : Int64).toInt).toNat = pcAt 0x87c#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcCm]
  refine eventually_trans _ _ _ _ (ecdh_cmov8_spec (dstPtr := ptr) (srcPtr := sp0 + 0x120#32)
    (mask := 0#32 - cond) (dst := x) (src := negX)
    (by rcases hcond with rfl | rfl <;> simp) hpAl hs8Al
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hsp2']; rfl)
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
          RegFile.get_x0, RegFile.get_set_same _ (by decide)])
    (by ecancel : dm2' =⋆ fe8At ptr x ⋆ fe8At (sp0 + 0x120#32) negX ⋆
      (Eq ((UInt32.ofBitVec ptr).At sp0) ⋆ Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 4#32)) ⋆
       Eq ((UInt32.ofBitVec cond).At (sp0 + 0x18#32)) ⋆ R)))
    fun st3 ⟨hpc3, hsp3, _, _, hdm6, hlk3⟩ => ?_
  have hpc2ba : st3.ms.pc = pcAt 0#32 0x2ba := by
    rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt blockByteSize; decide
  have hsp3' : st3.ms.data.regs.get .sp = sp0 := by
    rw [hsp3]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hsp2']
  rcases st3 with ⟨⟨⟨rf3, dm3', csrs3⟩, pc3⟩, tr3⟩
  dsimp only at hpc2ba hsp3' hdm6 hlk3
  subst hpc2ba
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .ra) (rs1 := .sp) (v := d.regs.get .ra)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp3']; ecancel) (by rw [hsp3']; exact hsp4Al) ?_
  refine reloc_ret_step (sz := 2) (by decide) (by rw [ecdhImg_size]; decide)
    (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  refine .done _ ⟨by rw [RegFile.get_set_same _ (by decide)],
    by rw [RegFile.get_set_of_ne _ (by decide), hsp3'],
    by rw [RegFile.get_set_same _ (by decide)],
    ⟨if (0#32 - cond) == 0#32 then x else negX, negX, ?_, by ecancel⟩, ?_⟩
  · rcases hcond with rfl | rfl
    · simp only [BitVec.sub_zero, beq_self_eq_true, ↓reduceIte]
    · simp only [show ((0#32 - 1#32 : BitVec 32) == 0#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
      have h0v : (⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ : Fe8).val = 0 := fe8_zero_val
      rw [h0v] at hnegMod
      have hp0 : 0 < p256 := by decide
      have hsub : ((negX.val : Int) + (x.val : Int)) % (p256 : Int) = 0 := by
        rw [Int.add_emod, hnegMod, ← Int.add_emod,
          show ((0 : Nat) : Int) - (x.val : Int) + (x.val : Int) = 0 by omega]
        rfl
      have hsum : (negX.val + x.val) % p256 = 0 := by
        have h := Int.natCast_emod (negX.val + x.val) p256
        have hcast : ((negX.val + x.val : Nat) : Int) = (negX.val : Int) + (x.val : Int) := by
          push_cast
          rfl
        rw [hcast, hsub] at h
        exact Int.ofNat.inj h
      have h1 := Nat.mod_lt negX.val hp0
      have h2 := Nat.mod_lt x.val hp0
      have h3 : (negX.val % p256 + x.val % p256) % p256 = 0 := by
        rw [← Nat.add_mod]
        exact hsum
      by_cases hx0 : x.val % p256 = 0
      · rw [hx0, Nat.sub_zero, Nat.mod_self]
        rw [hx0, Nat.add_zero, Nat.mod_eq_of_lt h1] at h3
        exact h3
      · rw [Nat.mod_eq_of_lt (show p256 - x.val % p256 < p256 by omega)]
        by_cases hsum0 : negX.val % p256 + x.val % p256 < p256
        · rw [Nat.mod_eq_of_lt hsum0] at h3
          omega
        · have hlt2 : negX.val % p256 + x.val % p256 - p256 < p256 := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at h3
          omega
  · dsimp only
    rw [hlk3, hlk2, hlk1, RegFile.get_set_same _ (by decide), hsp3', hsp2', hsp]
    dsimp only [evalAluOps, evalAluOp32, cnegLazyLeak, aluBlockLeak, blockByteSize]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide),
      RegFile.get_set_same _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hsp2', hsp1', BitVec.add_zero]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
    rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
