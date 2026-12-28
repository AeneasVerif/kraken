/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverMainMath

/-!
# 1-Core P-256 ECDH: Precomputation Part 1 (`0x0028..0x00a2`)

Verifies `_start` `0x0028..0x00a2`:
1. `2 × to_mont` on `(Px, Py)` into `(S2, S3)`.
2. `T[0] := (Px_m, 2·Py_m)`, `S0 := R`, `run_bc bc_dblu_2y`, `S0 := S5`, `T[1] := (S2, S3)`.
3. 2-iteration `bc_zaddu_2y` loop building co-Z `3P` (`T[2]`, `H_1` at `b0`) and `4P` (`T[3]`,
  `H_2` at `b1`).
4. SafeGCD #1 (`safegcd_inv_p` with `const_e0_mont`) inverting `Z_4 = S7` into `S7 := Z_4⁻¹ · R`,
   plus backward-loop pointer setup (`0xc(sp) = sp+0x200`, `0x18(sp) = sp+0x260`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

private theorem sep_of_ac {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hp : P m) : Q m :=
  h ▸ hp

private theorem slots9At_eq (sp0 : BitVec 32) (S : Fin 9 → Fe8) :
    slots9At sp0 S =
      (fe8At (sp0 + 0x20#32) (S 0) ⋆ fe8At (sp0 + 0x40#32) (S 1) ⋆
       fe8At (sp0 + 0x60#32) (S 2) ⋆ fe8At (sp0 + 0x80#32) (S 3) ⋆
       fe8At (sp0 + 0xa0#32) (S 4) ⋆ fe8At (sp0 + 0xc0#32) (S 5) ⋆
       fe8At (sp0 + 0xe0#32) (S 6) ⋆ fe8At (sp0 + 0x100#32) (S 7) ⋆
       fe8At (sp0 + 0x120#32) (S 8)) := rfl

/-! ## 1. Public Trace Builders (`0x0028..0x00a2`) -/

noncomputable def precompInitLeak : LeakTrace 32 :=
  [.fetch 0x30#32 2, .fetch 0x32#32 2, .fetch 0x34#32 4, .jump] ++
  copy8Leak (ecdhSp0 + 0x60#32) (ecdhSp0 + 0x140#32) 0x38#32 ++
  [.fetch 0x38#32 2, .fetch 0x3a#32 2, .fetch 0x3c#32 2, .fetch 0x3e#32 4, .jump] ++
  feAddBodyLeak 0x944#32 (ecdhSp0 + 0x80#32) (ecdhSp0 + 0x80#32) ++
  [.fetch (0x944#32 + 194#32) 2, .jump] ++
  lazyFoldAddLeak 0x88c#32 (ecdhSp0 + 0x160#32) 0x42#32 ++
  [.fetch 0x42#32 2, .fetch 0x44#32 4, .jump] ++
  copy8RLeak (ecdhSp0 + 0x20#32) 0x48#32

noncomputable def precompPostDbluLeak : LeakTrace 32 :=
  [.fetch 0x52#32 2, .fetch 0x54#32 2, .fetch 0x56#32 4, .jump] ++
  copy8Leak (ecdhSp0 + 0xc0#32) (ecdhSp0 + 0x20#32) 0x5a#32 ++
  [.fetch 0x5a#32 2, .fetch 0x5c#32 2, .fetch 0x5e#32 4, .jump] ++
  copy16Leak (ecdhSp0 + 0x60#32) (ecdhSp0 + 0x180#32) 0x62#32 ++
  [.fetch 0x62#32 2, .fetch 0x64#32 2, .store (ecdhSp0 + 12#32) .W32,
   .fetch 0x66#32 2, .fetch 0x68#32 2, .store (ecdhSp0 + 24#32) .W32]

noncomputable def precompZadduTailLeak (tPtr hPtr : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [.fetch 0x74#32 2, .fetch 0x76#32 2, .load (ecdhSp0 + 12#32) .W32, .fetch 0x78#32 4, .jump] ++
  copy16Leak (ecdhSp0 + 0x60#32) tPtr 0x7c#32 ++
  [.fetch 0x7c#32 2, .store (ecdhSp0 + 12#32) .W32,
   .fetch 0x7e#32 2, .fetch 0x80#32 2, .load (ecdhSp0 + 24#32) .W32, .fetch 0x82#32 4, .jump] ++
  copy8Leak (ecdhSp0 + 0x120#32) hPtr 0x86#32 ++
  [.fetch 0x86#32 2, .store (ecdhSp0 + 24#32) .W32,
   .fetch 0x88#32 2, .fetch 0x8a#32 4, .branch taken]

noncomputable def precompZadduIterPcsObs (tPtr hPtr : BitVec 32) (taken : Bool) :
    List (BitVec 32) × List BioObsStep :=
  let (bp, bo) := runBcPcsObs ecdhSp0 0x0c90#32 0x74#32 bcZaddu2yProg
  let tl := precompZadduTailLeak tPtr hPtr taken
  ([0x6a#32, 0x6e#32, 0x72#32] ++ bp ++ fetchPcsOfLeak tl,
   [mkStepObs 0x6a#32, mkStepObs 0x6e#32, mkStepObs 0x72#32] ++ bo ++ obsTraceOfLeak tl)

noncomputable def precompSafeGcd1PostLeak : LeakTrace 32 :=
  [.fetch 0x9a#32 2, .fetch 0x9c#32 2, .store (ecdhSp0 + 12#32) .W32,
   .fetch 0x9e#32 2, .fetch 0xa0#32 2, .store (ecdhSp0 + 24#32) .W32]

noncomputable def precompPhase1PcsObs : List (BitVec 32) × List BioObsStep :=
  let (m1p, m1o) := toMontPcsObs ecdhSp0 (ecdhSp0 + 0x60#32) 0x2c#32
  let (m2p, m2o) := toMontPcsObs ecdhSp0 (ecdhSp0 + 0x80#32) 0x30#32
  let (dp, do_) := runBcPcsObs ecdhSp0 0x0c70#32 0x52#32 bcDblu2yProg
  ([0x28#32, 0x2a#32] ++ m1p ++ [0x2c#32, 0x2e#32] ++ m2p ++
    fetchPcsOfLeak precompInitLeak ++ [0x48#32, 0x4c#32, 0x50#32] ++ dp ++
    fetchPcsOfLeak precompPostDbluLeak,
   [mkStepObs 0x28#32, mkStepObs 0x2a#32] ++ m1o ++ [mkStepObs 0x2c#32, mkStepObs 0x2e#32] ++ m2o ++
    obsTraceOfLeak precompInitLeak ++ [mkStepObs 0x48#32, mkStepObs 0x4c#32, mkStepObs 0x50#32] ++
    do_ ++ obsTraceOfLeak precompPostDbluLeak)

noncomputable def precompSafeGcd1PcsObs : List (BitVec 32) × List BioObsStep :=
  let sgL := safegcdInvPLeak ecdhSp0 (ecdhSp0 + 256#32) 0x0c30#32 0x9a#32
  ([0x8e#32, 0x90#32, 0x94#32, 0x98#32] ++ fetchPcsOfLeak sgL ++
    fetchPcsOfLeak precompSafeGcd1PostLeak,
   [mkStepObs 0x8e#32, mkStepObs 0x90#32, mkStepObs 0x94#32, mkStepObs 0x98#32] ++
    obsTraceOfLeak sgL ++ obsTraceOfLeak precompSafeGcd1PostLeak)

noncomputable def precompPart1PcsObs : List (BitVec 32) × List BioObsStep :=
  let (p1, o1) := precompPhase1PcsObs
  let (z1p, z1o) := precompZadduIterPcsObs (ecdhSp0 + 0x1c0#32) (ecdhSp0 + 0x240#32) true
  let (z2p, z2o) := precompZadduIterPcsObs (ecdhSp0 + 0x200#32) (ecdhSp0 + 0x260#32) false
  let (gp, go) := precompSafeGcd1PcsObs
  (p1 ++ z1p ++ z2p ++ gp, o1 ++ z1o ++ z2o ++ go)

/-! ## 2. Pure Block Specs (`0x0030..0x0048`, `0x0052..0x006a`, `0x0074..0x008e`,
  `0x009a..0x00a2`) -/

private theorem precompInit_pure {x1m y1m t0x t0y s0 : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop}
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆ fe8At 0xbf0#32 constRModPFe8 ⋆ fe8At (ecdhSp0 + 0x20#32) s0 ⋆
      fe8At (ecdhSp0 + 0x60#32) x1m ⋆ fe8At (ecdhSp0 + 0x80#32) y1m ⋆
      fe8At (ecdhSp0 + 0x140#32) t0x ⋆ fe8At (ecdhSp0 + 0x160#32) t0y ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x48 ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        ∃ twoYm : Fe8, twoYm.val % p256 = (y1m.val + y1m.val) % p256 ∧
          (st.ms.data.dmem =⋆ fe8At 0xbf0#32 constRModPFe8 ⋆
            fe8At (ecdhSp0 + 0x20#32) constRModPFe8 ⋆ fe8At (ecdhSp0 + 0x60#32) x1m ⋆
            fe8At (ecdhSp0 + 0x80#32) y1m ⋆ fe8At (ecdhSp0 + 0x140#32) x1m ⋆
            fe8At (ecdhSp0 + 0x160#32) twoYm ⋆ R)) ∧
        st.leak = [] ++ precompInitLeak) ⟨⟨d, pcAt 0#32 0x30⟩, []⟩ := by
  refine ecdh_aluBlock_step (off := 0x30) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x60)), (2, .ADDI .a1 .sp (.int64 0x140))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x34) (sz := 4) (rd := .ra) (delta := 0x850)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC8 : pcAt 0#32 (((0x34 : Nat) : Int) + (0x850 : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt; decide
  rw [hpcC8]
  refine eventually_trans _ _ _ _
    (ecdh_copy8_spec (srcPtr := ecdhSp0 + 0x60#32) (dstPtr := ecdhSp0 + 0x140#32)
      (src := x1m) (old := t0x)
      (R := fe8At 0xbf0#32 constRModPFe8 ⋆ fe8At (ecdhSp0 + 0x20#32) s0 ⋆
        fe8At (ecdhSp0 + 0x80#32) y1m ⋆ fe8At (ecdhSp0 + 0x160#32) t0y ⋆ R)
      (by decide) (by decide)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (sep_of_ac (by ac_rfl) hmem))
    fun st1 ⟨hpc1, _, _, hsp1, _, hdm1, hlk1⟩ => ?_
  have hpc38 : st1.ms.pc = pcAt 0#32 0x38 := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp1' : st1.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp1]; dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
  rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpc38 hsp1' hdm1 hlk1
  subst hpc38
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  refine ecdh_aluBlock_step (off := 0x38) (byteLen := 6)
    [(2, .ADDI .a0 .sp (.int64 0x160)), (2, .ADDI .a1 .sp (.int64 0x80)),
     (2, .ADD .a2 .x0 .a1)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x3e) (sz := 4) (rd := .ra) (delta := 0x906)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcAdd : pcAt 0#32 (((0x3e : Nat) : Int) + (0x906 : Int64).toInt).toNat =
      pcAt 0x944#32 0 := by unfold pcAt; decide
  rw [hpcAdd]
  have hyR : Fe8Readable dm1 (ecdhSp0 + 0x80#32) y1m :=
    fe8Readable_of_sep (R := fe8At (ecdhSp0 + 0x60#32) x1m ⋆ fe8At (ecdhSp0 + 0x140#32) x1m ⋆
      fe8At 0xbf0#32 constRModPFe8 ⋆ fe8At (ecdhSp0 + 0x20#32) s0 ⋆
      fe8At (ecdhSp0 + 0x160#32) t0y ⋆ R) (sep_of_ac (by ac_rfl) hdm1)
  refine eventually_trans _ _ _ _
    (ecdh_feAdd_spec (outPtr := ecdhSp0 + 0x160#32) (aPtr := ecdhSp0 + 0x80#32)
      (bPtr := ecdhSp0 + 0x80#32) (a := y1m) (b := y1m) (old := t0y)
      (R := fe8At (ecdhSp0 + 0x60#32) x1m ⋆ fe8At (ecdhSp0 + 0x140#32) x1m ⋆
        fe8At 0xbf0#32 constRModPFe8 ⋆ fe8At (ecdhSp0 + 0x20#32) s0 ⋆
        fe8At (ecdhSp0 + 0x80#32) y1m ⋆ R)
      (by decide) (by decide) (by decide)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp1']; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp1']; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
            BitVec.zero_add, ne_eq, reduceCtorEq, not_false_eq_true, hsp1']; rfl)
      hyR hyR (sep_of_ac (by ac_rfl) hdm1))
    fun st2 ⟨hpc2, _, hsp2, _, ⟨twoYm, _, _, h2yMod, hdm2⟩, hlk2⟩ => ?_
  have hpc42 : st2.ms.pc = pcAt 0#32 0x42 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp2' : st2.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp2]; dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1']
  rcases st2 with ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, _⟩; dsimp only at hpc42 hsp2' hdm2 hlk2
  subst hpc42
  rw [RegFile.get_set_same _ (by decide)] at hlk2
  refine ecdh_aluBlock_step (off := 0x42) (byteLen := 2)
    [(2, .ADDI .a0 .sp (.int64 0x20))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x44) (sz := 4) (rd := .ra) (delta := 0x824)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCR : pcAt 0#32 (((0x44 : Nat) : Int) + (0x824 : Int64).toInt).toNat =
      pcAt 0x868#32 0 := by unfold pcAt; decide
  rw [hpcCR]
  refine eventually_trans _ _ _ _
    (ecdh_copy8R_spec (dstPtr := ecdhSp0 + 0x20#32) (old := s0)
      (R := fe8At (ecdhSp0 + 0x160#32) twoYm ⋆ fe8At (ecdhSp0 + 0x60#32) x1m ⋆
        fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x80#32) y1m ⋆ R)
      (by decide)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2']; rfl)
      (sep_of_ac (by ac_rfl) hdm2))
    fun st3 ⟨hpc3, hsp3, _, hdm3, hlk3⟩ => ?_
  refine .done _ ⟨⟨by rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide,
    by rw [hsp3]; dsimp only [evalAluOps, evalAluOp32]
       simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2'],
    twoYm, h2yMod, sep_of_ac (by ac_rfl) hdm3⟩, ?_⟩
  rw [hlk3, hlk2, hlk1, RegFile.get_set_same _ (by decide)]
  dsimp only [precompInitLeak, aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

private theorem precompPostDblu_pure {s0 s2 s3 s5 t1x t1y : Fe8} {oldC old18 : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop}
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s0 ⋆ fe8At (ecdhSp0 + 0x60#32) s2 ⋆
      fe8At (ecdhSp0 + 0x80#32) s3 ⋆ fe8At (ecdhSp0 + 0xc0#32) s5 ⋆
      fe8At (ecdhSp0 + 0x180#32) t1x ⋆ fe8At (ecdhSp0 + 0x1a0#32) t1y ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x6a ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x1c0#32)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x240#32)).At (ecdhSp0 + 24#32)) ⋆
          fe8At (ecdhSp0 + 0x20#32) s5 ⋆ fe8At (ecdhSp0 + 0x60#32) s2 ⋆
          fe8At (ecdhSp0 + 0x80#32) s3 ⋆ fe8At (ecdhSp0 + 0xc0#32) s5 ⋆
          fe8At (ecdhSp0 + 0x180#32) s2 ⋆ fe8At (ecdhSp0 + 0x1a0#32) s3 ⋆ R)) ∧
        st.leak = [] ++ precompPostDbluLeak) ⟨⟨d, pcAt 0#32 0x52⟩, []⟩ := by
  refine ecdh_aluBlock_step (off := 0x52) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0xc0)), (2, .ADDI .a1 .sp (.int64 0x20))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x56) (sz := 4) (rd := .ra) (delta := 0x82e)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC8 : pcAt 0#32 (((0x56 : Nat) : Int) + (0x82e : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt; decide
  rw [hpcC8]
  refine eventually_trans _ _ _ _
    (ecdh_copy8_spec (srcPtr := ecdhSp0 + 0xc0#32) (dstPtr := ecdhSp0 + 0x20#32)
      (src := s5) (old := s0)
      (R := Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
        fe8At (ecdhSp0 + 0x180#32) t1x ⋆ fe8At (ecdhSp0 + 0x1a0#32) t1y ⋆ R)
      (by decide) (by decide)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (sep_of_ac (by ac_rfl) hmem))
    fun st1 ⟨hpc1, _, _, hsp1, _, hdm1, hlk1⟩ => ?_
  have hpc5a : st1.ms.pc = pcAt 0#32 0x5a := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp1' : st1.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp1]; dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
  rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpc5a hsp1' hdm1 hlk1
  subst hpc5a
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  refine ecdh_aluBlock_step (off := 0x5a) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x60)), (2, .ADDI .a1 .sp (.int64 0x180))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x5e) (sz := 4) (rd := .ra) (delta := 0x822)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC16 : pcAt 0#32 (((0x5e : Nat) : Int) + (0x822 : Int64).toInt).toNat =
      pcAt 0x880#32 0 := by unfold pcAt; decide
  rw [hpcC16]
  have h80eq : ecdhSp0 + 0x60#32 + 32#32 = ecdhSp0 + 0x80#32 := by decide
  have h1a0eq : ecdhSp0 + 0x180#32 + 32#32 = ecdhSp0 + 0x1a0#32 := by decide
  refine eventually_trans _ _ _ _
    (ecdh_copy16_spec (srcPtr := ecdhSp0 + 0x60#32) (dstPtr := ecdhSp0 + 0x180#32)
      (sx := s2) (sy := s3) (dx := t1x) (dy := t1y)
      (R := Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) s5 ⋆ fe8At (ecdhSp0 + 0xc0#32) s5 ⋆ R)
      (by decide) (by decide)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp1']; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp1']; rfl)
      (by rw [h80eq, h1a0eq]; exact sep_of_ac (by ac_rfl) hdm1))
    fun st2 ⟨hpc2, _, _, hsp2, _, hdm2, hlk2⟩ => ?_
  have hpc62 : st2.ms.pc = pcAt 0#32 0x62 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp2' : st2.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp2]; dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1']
  rcases st2 with ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, _⟩; dsimp only at hpc62 hsp2' hdm2 hlk2
  subst hpc62
  rw [RegFile.get_set_same _ (by decide)] at hlk2
  rw [h80eq, h1a0eq] at hdm2
  refine ecdh_aluBlock_step (off := 0x62) (byteLen := 2)
    [(2, .ADDI .a3 .sp (.int64 0x1c0))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp3 : (evalAluOps rf2 [(2, .ADDI .a3 .sp (.int64 0x1c0))]).get .sp = ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp2']
  have ha3_3 : (evalAluOps rf2 [(2, .ADDI .a3 .sp (.int64 0x1c0))]).get .a3 =
      ecdhSp0 + 0x1c0#32 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp2']; rfl
  refine reloc_sw_off (pcOff := 0x64) (sz := 2) (off := 12) (rs2 := .a3) (rs1 := .sp) (old := oldC)
    (R := Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s5 ⋆ fe8At (ecdhSp0 + 0x60#32) s2 ⋆
      fe8At (ecdhSp0 + 0x80#32) s3 ⋆ fe8At (ecdhSp0 + 0xc0#32) s5 ⋆
      fe8At (ecdhSp0 + 0x180#32) s2 ⋆ fe8At (ecdhSp0 + 0x1a0#32) s3 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp3]; exact sep_of_ac (by ac_rfl) hdm2)
    (by rw [hsp3]; exact ecdhSp0_off_aligned 12 (by decide)) fun dm3 hdm3 => ?_
  rw [hsp3, ha3_3] at hdm3
  refine ecdh_aluBlock_step (off := 0x66) (byteLen := 2)
    [(2, .ADDI .a3 .sp (.int64 0x240))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp4 : (evalAluOps (evalAluOps rf2 [(2, .ADDI .a3 .sp (.int64 0x1c0))])
      [(2, .ADDI .a3 .sp (.int64 0x240))]).get .sp = ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp2']
  have ha3_4 : (evalAluOps (evalAluOps rf2 [(2, .ADDI .a3 .sp (.int64 0x1c0))])
      [(2, .ADDI .a3 .sp (.int64 0x240))]).get .a3 = ecdhSp0 + 0x240#32 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp2']; rfl
  refine reloc_sw_off (pcOff := 0x68) (sz := 2) (off := 24) (rs2 := .a3) (rs1 := .sp) (old := old18)
    (R := Eq ((UInt32.ofBitVec (ecdhSp0 + 0x1c0#32)).At (ecdhSp0 + 12#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s5 ⋆ fe8At (ecdhSp0 + 0x60#32) s2 ⋆
      fe8At (ecdhSp0 + 0x80#32) s3 ⋆ fe8At (ecdhSp0 + 0xc0#32) s5 ⋆
      fe8At (ecdhSp0 + 0x180#32) s2 ⋆ fe8At (ecdhSp0 + 0x1a0#32) s3 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp4]; exact sep_of_ac (by ac_rfl) hdm3)
    (by rw [hsp4]; exact ecdhSp0_off_aligned 24 (by decide)) fun dm4 hdm4 => ?_
  rw [hsp4, ha3_4] at hdm4
  refine .done _ ⟨⟨rfl, hsp4, sep_of_ac (by ac_rfl) hdm4⟩, ?_⟩
  rw [hlk2, hlk1, hsp3, hsp4]
  dsimp only [precompPostDbluLeak, aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

private theorem precompZadduTail_pure {tPtr hPtr : BitVec 32} {taken : Bool}
    {s2 s3 s8 tx ty hOld : Fe8} {d : MachineData 32} {R : Mem 32 → Prop}
    (htAl : isAligned .W32 tPtr = true) (hhAl : isAligned .W32 hPtr = true)
    (htaken : (hPtr + 32#32 != ecdhSp0 + 0x280#32) = taken)
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
      fe8At (ecdhSp0 + 0x120#32) s8 ⋆
      fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆ fe8At hPtr hOld ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = (if taken then pcAt 0#32 0x6a else pcAt 0#32 0x8e) ∧
        st.ms.data.regs.get .sp = ecdhSp0 ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec (tPtr + 64#32)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (hPtr + 32#32)).At (ecdhSp0 + 24#32)) ⋆
          fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
          fe8At (ecdhSp0 + 0x120#32) s8 ⋆
          fe8At tPtr s2 ⋆ fe8At (tPtr + 32#32) s3 ⋆ fe8At hPtr s8 ⋆ R)) ∧
        st.leak = [] ++ precompZadduTailLeak tPtr hPtr taken) ⟨⟨d, pcAt 0#32 0x74⟩, []⟩ := by
  refine ecdh_aluBlock_step (off := 0x74) (byteLen := 2)
    [(2, .ADDI .a0 .sp (.int64 0x60))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp1 : (evalAluOps d.regs [(2, .ADDI .a0 .sp (.int64 0x60))]).get .sp = ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp]
  have ha0_1 : (evalAluOps d.regs [(2, .ADDI .a0 .sp (.int64 0x60))]).get .a0 =
      ecdhSp0 + 0x60#32 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp]; rfl
  refine reloc_lw_off (pcOff := 0x76) (sz := 2) (off := 12) (rd := .a1) (rs1 := .sp) (v := tPtr)
    (R := Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
      fe8At (ecdhSp0 + 0x120#32) s8 ⋆
      fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆ fe8At hPtr hOld ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1]; exact sep_of_ac (by ac_rfl) hmem)
    (by rw [hsp1]; exact ecdhSp0_off_aligned 12 (by decide)) ?_
  refine reloc_jal_step (off := 0x78) (sz := 4) (rd := .ra) (delta := 0x808)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC16 : pcAt 0#32 (((0x78 : Nat) : Int) + (0x808 : Int64).toInt).toNat =
      pcAt 0x880#32 0 := by unfold pcAt; decide
  rw [hpcC16]
  have h80eq : ecdhSp0 + 0x60#32 + 32#32 = ecdhSp0 + 0x80#32 := by decide
  refine eventually_trans _ _ _ _
    (ecdh_copy16_spec (srcPtr := ecdhSp0 + 0x60#32) (dstPtr := tPtr)
      (sx := s2) (sy := s3) (dx := tx) (dy := ty)
      (R := Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x120#32) s8 ⋆ fe8At hPtr hOld ⋆ R)
      (by decide) htAl
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0_1])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (by rw [h80eq]; exact sep_of_ac (by ac_rfl) hmem))
    fun st1 ⟨hpc1, _, ha1_1, hsp1', _, hdm1, hlk1⟩ => ?_
  have hpc7c : st1.ms.pc = pcAt 0#32 0x7c := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp2 : st1.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp1', RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp1]
  rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpc7c hsp2 ha1_1 hdm1 hlk1
  subst hpc7c
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  rw [h80eq] at hdm1
  refine reloc_sw_off (pcOff := 0x7c) (sz := 2) (off := 12) (rs2 := .a1) (rs1 := .sp) (old := tPtr)
    (R := Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
      fe8At (ecdhSp0 + 0x120#32) s8 ⋆
      fe8At tPtr s2 ⋆ fe8At (tPtr + 32#32) s3 ⋆ fe8At hPtr hOld ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp2]; exact sep_of_ac (by ac_rfl) hdm1)
    (by rw [hsp2]; exact ecdhSp0_off_aligned 12 (by decide)) fun dm2 hdm2 => ?_
  rw [hsp2, ha1_1] at hdm2
  refine ecdh_aluBlock_step (off := 0x7e) (byteLen := 2)
    [(2, .ADDI .a0 .sp (.int64 0x120))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp3 : (evalAluOps rf1 [(2, .ADDI .a0 .sp (.int64 0x120))]).get .sp = ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp2]
  have ha0_3 : (evalAluOps rf1 [(2, .ADDI .a0 .sp (.int64 0x120))]).get .a0 =
      ecdhSp0 + 0x120#32 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp2]; rfl
  refine reloc_lw_off (pcOff := 0x80) (sz := 2) (off := 24) (rd := .a1) (rs1 := .sp) (v := hPtr)
    (R := Eq ((UInt32.ofBitVec (tPtr + 64#32)).At (ecdhSp0 + 12#32)) ⋆
      fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
      fe8At (ecdhSp0 + 0x120#32) s8 ⋆
      fe8At tPtr s2 ⋆ fe8At (tPtr + 32#32) s3 ⋆ fe8At hPtr hOld ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp3]; exact sep_of_ac (by ac_rfl) hdm2)
    (by rw [hsp3]; exact ecdhSp0_off_aligned 24 (by decide)) ?_
  refine reloc_jal_step (off := 0x82) (sz := 4) (rd := .ra) (delta := 0x802)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC8 : pcAt 0#32 (((0x82 : Nat) : Int) + (0x802 : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt; decide
  rw [hpcC8]
  refine eventually_trans _ _ _ _
    (ecdh_copy8_spec (srcPtr := ecdhSp0 + 0x120#32) (dstPtr := hPtr) (src := s8) (old := hOld)
      (R := Eq ((UInt32.ofBitVec (tPtr + 64#32)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
        fe8At tPtr s2 ⋆ fe8At (tPtr + 32#32) s3 ⋆ R)
      (by decide) hhAl
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0_3])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (sep_of_ac (by ac_rfl) hdm2))
    fun st2 ⟨hpc2, _, ha1_2, hsp2', _, hdm3, hlk2⟩ => ?_
  have hpc86 : st2.ms.pc = pcAt 0#32 0x86 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp4 : st2.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp2', RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp3]
  rcases st2 with ⟨⟨⟨rf2, dm3, cs2⟩, pc2⟩, _⟩; dsimp only at hpc86 hsp4 ha1_2 hdm3 hlk2
  subst hpc86
  rw [RegFile.get_set_same _ (by decide)] at hlk2
  refine reloc_sw_off (pcOff := 0x86) (sz := 2) (off := 24) (rs2 := .a1) (rs1 := .sp) (old := hPtr)
    (R := Eq ((UInt32.ofBitVec (tPtr + 64#32)).At (ecdhSp0 + 12#32)) ⋆
      fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
      fe8At (ecdhSp0 + 0x120#32) s8 ⋆
      fe8At tPtr s2 ⋆ fe8At (tPtr + 32#32) s3 ⋆ fe8At hPtr s8 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp4]; exact sep_of_ac (by ac_rfl) hdm3)
    (by rw [hsp4]; exact ecdhSp0_off_aligned 24 (by decide)) fun dm4 hdm4 => ?_
  rw [hsp4, ha1_2] at hdm4
  refine ecdh_aluBlock_step (off := 0x88) (byteLen := 2)
    [(2, .ADDI .a4 .sp (.int64 0x280))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hbne : ((evalAluOps rf2 [(2, .ADDI .a4 .sp (.int64 0x280))]).get .a1 !=
      (evalAluOps rf2 [(2, .ADDI .a4 .sp (.int64 0x280))]).get .a4) = taken := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), ha1_2, RegFile.get_set_same _ (by decide), hsp4]
    exact htaken
  refine reloc_bne_step (off := 0x8a) (sz := 4) (rs1 := .a1) (rs2 := .a4) (delta := -32)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only; rw [hbne]
  refine .done _ ⟨⟨by cases taken <;> (dsimp only [pcAt]; decide),
    by dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp4],
    sep_of_ac (by ac_rfl) hdm4⟩, ?_⟩
  rw [hlk2, hlk1, hsp1, hsp2, hsp3, hsp4]
  dsimp only [precompZadduTailLeak, aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

private theorem precompSafeGcd1Post_pure {oldC old18 : BitVec 32} {d : MachineData 32}
    {R : Mem 32 → Prop}
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0xa2 ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x200#32)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x260#32)).At (ecdhSp0 + 24#32)) ⋆ R)) ∧
        st.leak = [] ++ precompSafeGcd1PostLeak) ⟨⟨d, pcAt 0#32 0x9a⟩, []⟩ := by
  refine ecdh_aluBlock_step (off := 0x9a) (byteLen := 2)
    [(2, .ADDI .a3 .sp (.int64 0x200))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp1 : (evalAluOps d.regs [(2, .ADDI .a3 .sp (.int64 0x200))]).get .sp = ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp]
  have ha3_1 : (evalAluOps d.regs [(2, .ADDI .a3 .sp (.int64 0x200))]).get .a3 =
      ecdhSp0 + 0x200#32 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp]; rfl
  refine reloc_sw_off (pcOff := 0x9c) (sz := 2) (off := 12) (rs2 := .a3) (rs1 := .sp) (old := oldC)
    (R := Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1]; exact sep_of_ac (by ac_rfl) hmem)
    (by rw [hsp1]; exact ecdhSp0_off_aligned 12 (by decide)) fun dm1 hdm1 => ?_
  rw [hsp1, ha3_1] at hdm1
  refine ecdh_aluBlock_step (off := 0x9e) (byteLen := 2)
    [(2, .ADDI .a3 .sp (.int64 0x260))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp2 : (evalAluOps (evalAluOps d.regs [(2, .ADDI .a3 .sp (.int64 0x200))])
      [(2, .ADDI .a3 .sp (.int64 0x260))]).get .sp = ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]
  have ha3_2 : (evalAluOps (evalAluOps d.regs [(2, .ADDI .a3 .sp (.int64 0x200))])
      [(2, .ADDI .a3 .sp (.int64 0x260))]).get .a3 = ecdhSp0 + 0x260#32 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]; rfl
  refine reloc_sw_off (pcOff := 0xa0) (sz := 2) (off := 24) (rs2 := .a3) (rs1 := .sp) (old := old18)
    (R := Eq ((UInt32.ofBitVec (ecdhSp0 + 0x200#32)).At (ecdhSp0 + 12#32)) ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp2]; exact sep_of_ac (by ac_rfl) hdm1)
    (by rw [hsp2]; exact ecdhSp0_off_aligned 24 (by decide)) fun dm2 hdm2 => ?_
  rw [hsp2, ha3_2] at hdm2
  refine .done _ ⟨⟨rfl, hsp2, sep_of_ac (by ac_rfl) hdm2⟩, ?_⟩
  rw [hsp1, hsp2]
  dsimp only [precompSafeGcd1PostLeak, aluBlockLeak, blockByteSize]
  simp only [List.cons_append, List.nil_append, BitVec.zero_add]

/-! ## 3. `EcdhRun` Compositional Specs for Phases 1–3 (`0x0028..0x00a2`) -/

private theorem ecdhPureLeakOk_precompInit : EcdhPureLeakOk precompInitLeak := by
  unfold precompInitLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_copy8 (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_feAddBody _ _))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_lazyFoldAdd (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_copy8R (by decide))

private theorem ecdhPureLeakOk_precompPostDblu : EcdhPureLeakOk precompPostDbluLeak := by
  unfold precompPostDbluLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_copy8 (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_copy16 (by decide)))
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun a _ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide))

private theorem ecdhPureLeakOk_precompZadduTail {tPtr hPtr : BitVec 32} {taken : Bool}
    (htRng : 0x0d30 ≤ tPtr.toNat ∧ tPtr.toNat + 64 ≤ 0x1000)
    (hhRng : 0x0d30 ≤ hPtr.toNat ∧ hPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (precompZadduTailLeak tPtr hPtr taken) := by
  unfold precompZadduTailLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_copy16 htRng))
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun a _ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩; decide)))
      (ecdhPureLeakOk_copy8 hhRng))
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun a _ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩; decide))

private theorem precomp_call_toMont {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {off imm : Nat} {delta : Int64}
    {r0 r1 r2 : BitVec 32} {x : Fe8} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 off) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hoffEv : off % 2 = 0) (hoffEnd : off + 4 ≤ 3054)
    (hSl1 : (bioSliceHws p256_ecdh_1core off (off + 2)).length * 2 = 2)
    (hDec1 : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core off (off + 2)) 0 1 =
      some [(2, .ADDI .a0 .sp (.int64 (Int64.ofNat imm)))])
    (hDec2 : decodeAt ecdhImg (off + 2) = some (2, ⟨.JAL .ra (.int64 delta)⟩))
    (hlo : 0 ≤ ((off + 2 : Nat) : Int) + delta.toInt)
    (htgt : (((off + 2 : Nat) : Int) + delta.toInt).toNat = 0x3b8)
    (hp1 : fastPureEcdhPc (BitVec.ofNat 32 off) = true)
    (hp2 : fastPureEcdhPc (BitVec.ofNat 32 (off + 2)) = true)
    (hretV : fastValidEcdhPc (BitVec.ofNat 32 (off + 4)) = true)
    (hraAnd : (BitVec.ofNat 32 (off + 4) &&& ~~~1#32) = BitVec.ofNat 32 (off + 4))
    (himmAl : imm % 4 = 0) (himmRng : imm + 32 ≤ 0x2c0)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      fe8At (ecdhSp0 + BitVec.ofNat 32 imm) x ⋆ ecdhRodataAt ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let ptr := ecdhSp0 + BitVec.ofNat 32 imm
    let (mp, mo) := toMontPcsObs ecdhSp0 ptr (BitVec.ofNat 32 (off + 4))
    EcdhRun c₀ sh₀ ks₀ ([BitVec.ofNat 32 off, BitVec.ofNat 32 (off + 2)] ++ mp)
      ([mkStepObs (BitVec.ofNat 32 off), mkStepObs (BitVec.ofNat 32 (off + 2))] ++ mo)
      fun ks₁ sh₁ =>
        ks₁.pc = pcAt 0#32 (off + 4) ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
        (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
        sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
        ∃ out : Fe8, out.val % p256 = toMont x.val ∧
          (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 (BitVec.ofNat 32 (off + 4)) ptr ptr ⋆
            fe8At ptr out ⋆ ecdhRodataAt ⋆ R) := by
  dsimp only
  have hS1 := ecdhRun_aluBlock_at (off := off) (byteLen := 2)
    [(2, .ADDI .a0 .sp (.int64 (Int64.ofNat imm)))]
    hrel₀ hdom₀ him₀ hpc
    (by unfold fastPureEcdhPc at hp1; exact (Bool.and_eq_true .. |>.mp hp1).1)
    (by unfold fastPureEcdhPc at hp2; exact (Bool.and_eq_true .. |>.mp hp2).1)
    (by simp only [aluBlockLeak, fetchPcsOfLeak, List.all_cons, List.all_nil, Bool.and_true,
          BitVec.zero_add, hp1])
    rfl (by omega) hSl1 hDec1
  have hfp1 : fetchPcsOfLeak (aluBlockLeak 0#32 off [(2, .ADDI .a0 .sp (.int64
    (Int64.ofNat imm)))]) =
      [BitVec.ofNat 32 off] := by simp [aluBlockLeak, fetchPcsOfLeak, BitVec.zero_add]
  have hob1 : obsTraceOfLeak (aluBlockLeak 0#32 off [(2, .ADDI .a0 .sp (.int64
    (Int64.ofNat imm)))]) =
      [mkStepObs (BitVec.ofNat 32 off)] := by
    simp [aluBlockLeak, obsTraceOfLeak, mkStepObs, BitVec.zero_add]
  dsimp only at hS1
  rw [hfp1, hob1] at hS1
  have hcons : [BitVec.ofNat 32 off, BitVec.ofNat 32 (off + 2)] ++
      (toMontPcsObs ecdhSp0 (ecdhSp0 + BitVec.ofNat 32 imm) (BitVec.ofNat 32 (off + 4))).1 =
      [BitVec.ofNat 32 off] ++ ([BitVec.ofNat 32 (off + 2)] ++
      (toMontPcsObs ecdhSp0 (ecdhSp0 + BitVec.ofNat 32 imm) (BitVec.ofNat 32 (off + 4))).1) := rfl
  have hconsO : [mkStepObs (BitVec.ofNat 32 off), mkStepObs (BitVec.ofNat 32 (off + 2))] ++
      (toMontPcsObs ecdhSp0 (ecdhSp0 + BitVec.ofNat 32 imm) (BitVec.ofNat 32 (off + 4))).2 =
      [mkStepObs (BitVec.ofNat 32 off)] ++ ([mkStepObs (BitVec.ofNat 32 (off + 2))] ++
      (toMontPcsObs ecdhSp0 (ecdhSp0 + BitVec.ofNat 32 imm) (BitVec.ofNat 32 (off + 4))).2) := rfl
  rw [hcons, hconsO]
  refine hS1.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨hpc1, hdm1, hrf1, hff1⟩ => ?_
  have hJal := ecdhRun_jal_at (off := off + 2) (sz := 2) (target := 0x3b8) (delta := delta)
    hrel1 hdom1 him1 hpc1 (by omega) (by omega) (by decide) hDec2 hlo htgt (by decide) hp2
    (by decide)
  refine hJal.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨hpc2, hdm2, hrf2, hff2⟩ => ?_
  have hra2 : ks2.data.regs.get .ra = BitVec.ofNat 32 (off + 4) := by
    rw [hrf2, RegFile.get_set_same _ (by decide)]
  have hTm := ecdh_toMont_exec (sp0 := ecdhSp0) (oldRa := r0) (oldOut := r1) (oldA := r2)
    (ptr := ecdhSp0 + BitVec.ofNat 32 imm) (a := x) (R := ecdhRodataAt ⋆ R)
    hrel2 hdom2 him2 hpc2 ecdhSp0_aligned ecdhSp0_sub16_rng
    (ecdhSp0_off_aligned imm himmAl)
    (stackRange_of_off (lim := 0x2c0) (by decide) himmRng)
    (isValidEcdhPc_of_fast (by rw [hra2, hraAnd]; exact hretV))
    (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), hrf1]
        dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp])
    (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), hrf1]
        dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp]
        congr 1; exact i64_setWidth32_ofNat imm)
    (by rw [hdm2, hdm1]; exact sep_of_ac (by ac_rfl) hmem)
    (fun F dm h => ecdhRodataAt_constR2_readable (F := F ⋆ fe8At (ecdhSp0 + BitVec.ofNat 32 imm) x)
      (R := R) (sep_of_ac (by ac_rfl) h))
    (by rw [hff2, hff1, hf0]) (by rw [hff2, hff1, hf1])
  rw [hra2] at hTm
  refine hTm.conseq fun ks3 sh3 ⟨hp3, hsp3, _, _, hf03, hf13, hf23, hf33, out, hout, hdm3⟩ =>
    ⟨by rw [hp3, hraAnd]; unfold pcAt; rw [BitVec.zero_add], hsp3, hf03, hf13,
      by rw [hf23, hff2, hff1], by rw [hf33, hff2, hff1],
      out, hout, sep_of_ac (by ac_rfl) hdm3⟩

private theorem zaddu_transfer {S S' E : Fin 9 → Nat} {x1 y1 x3 y3 : Nat}
    (hE : ∀ i, fromMont (S' i) % p256 = E i % p256)
    (hZ : E 7 % p256 = fpMul (fromMont (S 7)) (E 8))
    (hP1 : Pt2Y.represents ⟨E 0, E 1, E 7⟩ (.pt x1 y1))
    (hP3 : Pt2Y.represents ⟨E 2, E 3, E 7⟩ (.pt x3 y3)) :
    Pt2Y.represents ⟨fromMont (S' 0), fromMont (S' 1), fromMont (S' 7)⟩ (.pt x1 y1) ∧
    Pt2Y.represents ⟨fromMont (S' 2), fromMont (S' 3), fromMont (S' 7)⟩ (.pt x3 y3) ∧
    FpCong (fromMont (S' 7) : Int) ((fromMont (S 7) : Int) * fromMont (S' 8)) := by
  refine ⟨pt2Y_represents_congr (hE 0).symm (hE 1).symm (hE 7).symm hP1,
    pt2Y_represents_congr (hE 2).symm (hE 3).symm (hE 7).symm hP3, ?_⟩
  have h1 : FpCong (fromMont (S' 7) : Int) (fpMul (fromMont (S 7)) (E 8) : Nat) := by
    unfold FpCong; rw [← Int.natCast_emod, ← Int.natCast_emod, hE 7, hZ,
      Nat.mod_eq_of_lt (fpMul_lt _ _)]
  have h2 : FpCong (E 8 : Int) (fromMont (S' 8) : Int) := by
    unfold FpCong; rw [← Int.natCast_emod, ← Int.natCast_emod, ← hE 8]
  exact fpCong_trans h1 (fpCong_trans (fpMul_int_cast _ _) (fpCong_mul (fpCong_refl _) h2))

private theorem dblu_transfer {S' E : Fin 9 → Nat} {x1 y1 x2 y2 : Nat}
    (hE : ∀ i, fromMont (S' i) % p256 = E i % p256)
    (hP1 : Pt2Y.represents ⟨E 5, E 1, E 7⟩ (.pt x1 y1))
    (hP2 : Pt2Y.represents ⟨E 2, E 3, E 7⟩ (.pt x2 y2)) :
    Pt2Y.represents ⟨fromMont (S' 5), fromMont (S' 1), fromMont (S' 7)⟩ (.pt x1 y1) ∧
    Pt2Y.represents ⟨fromMont (S' 2), fromMont (S' 3), fromMont (S' 7)⟩ (.pt x2 y2) :=
  ⟨pt2Y_represents_congr (hE 5).symm (hE 1).symm (hE 7).symm hP1,
   pt2Y_represents_congr (hE 2).symm (hE 3).symm (hE 7).symm hP2⟩

private theorem fromMont_toMont_fp (a : Nat) : FpCong (fromMont (toMont a) : Int) a := by
  unfold FpCong fromMont toMont
  rw [← Int.natCast_emod, ← Int.natCast_emod]; congr 1
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod a, p256R_mul_RInv, Nat.mul_one, Nat.mod_mod]
  exact Nat.mod_mod a p256

private theorem toMont_mod (a : Nat) : toMont a % p256 = toMont a :=
  Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)

private theorem ecdh_precompPart1a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32}
    {r0 r1 r2 w0 w4 savedT6 wC w10 w14 w18 w1C : BitVec 32}
    {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {b0 b1 b2 kFe : Fe8} {R : Mem 32 → Prop}
    {x y x2 y2 : Nat}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x28) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hxEq : (S 2).val = x) (hyEq : (S 3).val = y)
    (hP : (AffPt.pt x y).onCurve) (hy0 : y ≠ 0)
    (h2add : affAdd (.pt x y) (.pt x y) = .pt x2 y2)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      ecdhHdrAt w0 w4 savedT6 wC w10 w14 w18 w1C ⋆ slots9At ecdhSp0 S ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := precompPhase1PcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x6a ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (fRa fOut fA finPtr : BitVec 32) (x1m twoYm : Fe8) (S4 : Fin 9 → Fe8),
        FpCong (fromMont x1m.val : Int) x ∧
        FpCong (fromMont twoYm.val : Int) (2 * (y : Int)) ∧
        Pt2Y.represents ⟨fromMont (S4 5).val, fromMont (S4 1).val, fromMont (S4 7).val⟩ (.pt x y) ∧
        Pt2Y.represents ⟨fromMont (S4 2).val, fromMont (S4 3).val,
          fromMont (S4 7).val⟩ (.pt x2 y2) ∧
        (ks₁.data.dmem =⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x1c0#32)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x240#32)).At (ecdhSp0 + 24#32)) ⋆
          fe8At (ecdhSp0 + 0x20#32) (S4 5) ⋆ fe8At (ecdhSp0 + 0x60#32) (S4 2) ⋆
          fe8At (ecdhSp0 + 0x80#32) (S4 3) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S4 5) ⋆
          fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
          (feMulFrameAt ecdhSp0 fRa fOut fA ⋆ Eq ((UInt32.ofBitVec finPtr).At ecdhSp0) ⋆
           Eq ((UInt32.ofBitVec 0x52#32).At (ecdhSp0 + 4#32)) ⋆
           Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
           Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
           Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
           Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
           fe8At (ecdhSp0 + 0x40#32) (S4 1) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S4 4) ⋆
           fe8At (ecdhSp0 + 0xe0#32) (S4 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S4 7) ⋆
           fe8At (ecdhSp0 + 0x120#32) (S4 8) ⋆
           fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
           fe8At (ecdhSp0 + 0x1c0#32) (T 2).1 ⋆ fe8At (ecdhSp0 + 0x1e0#32) (T 2).2 ⋆
           fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
           fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
           fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)) := by
  dsimp only [precompPhase1PcsObs]
  generalize hbc1 : runBcPcsObs ecdhSp0 0x0c70#32 0x52#32 bcDblu2yProg = bc1PO
  simp only [List.append_assoc]
  -- Step 1: 0x28..0x2c to_mont S2 (Px)
  have hM1 := precomp_call_toMont (off := 0x28) (imm := 0x60) (delta := 0x38e)
    (r0 := r0) (r1 := r1) (r2 := r2) (x := S 2)
    (R := ecdhHdrAt w0 w4 savedT6 wC w10 w14 w18 w1C ⋆
      fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
      fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
      fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
      fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ R)
    hrel₀ hdom₀ him₀ hpc hsp (by decide) (by decide) (by decide) (by decide +kernel)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [slots9At_eq] at hmem; exact sep_of_ac (by ac_rfl) hmem) hf0 hf1
  simp only [List.cons_append, List.nil_append] at hM1 ⊢
  refine hM1.trans
    fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨hpc1, hsp1, hf01, hf11, hf21, hf31, x1m, hx1m, hdm1⟩ => ?_
  -- Step 2: 0x2c..0x30 to_mont S3 (Py)
  have hM2 := precomp_call_toMont (off := 0x2c) (imm := 0x80) (delta := 0x38a)
    (r0 := 0x2c#32) (r1 := ecdhSp0 + 0x60#32) (r2 := ecdhSp0 + 0x60#32) (x := S 3)
    (R := ecdhHdrAt w0 w4 savedT6 wC w10 w14 w18 w1C ⋆
      fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
      fe8At (ecdhSp0 + 0x60#32) x1m ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
      fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
      fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ R)
    hrel1 hdom1 him1 hpc1 hsp1 (by decide) (by decide) (by decide) (by decide +kernel)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (sep_of_ac (by ac_rfl) hdm1) hf01 hf11
  simp only [List.cons_append, List.nil_append] at hM2
  refine hM2.trans
    fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨hpc2, hsp2, hf02, hf12, hf22, hf32, y1m, hy1m, hdm2⟩ => ?_
  -- Step 3: 0x30..0x48 pure init (copy8 T[0].1, fe_add T[0].2, copy8_r S0)
  have hInitRun := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x48 ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      ∃ twoYm : Fe8, twoYm.val % p256 = (y1m.val + y1m.val) % p256 ∧
        (ms.data.dmem =⋆ fe8At 0xbf0#32 constRModPFe8 ⋆
          fe8At (ecdhSp0 + 0x20#32) constRModPFe8 ⋆ fe8At (ecdhSp0 + 0x60#32) x1m ⋆
          fe8At (ecdhSp0 + 0x80#32) y1m ⋆ fe8At (ecdhSp0 + 0x140#32) x1m ⋆
          fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
          (feMulFrameAt ecdhSp0 0x30#32 (ecdhSp0 + 0x80#32) (ecdhSp0 + 0x80#32) ⋆
           ecdhHdrAt w0 w4 savedT6 wC w10 w14 w18 w1C ⋆
           fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
           fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
           fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
           fe8At (ecdhSp0 + 0x180#32) (T 1).1 ⋆ fe8At (ecdhSp0 + 0x1a0#32) (T 1).2 ⋆
           fe8At (ecdhSp0 + 0x1c0#32) (T 2).1 ⋆ fe8At (ecdhSp0 + 0x1e0#32) (T 2).2 ⋆
           fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
           fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
           fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
           fe8At 0x0c10#32 constR2ModPFe8 ⋆ fe8At 0x0c30#32 constE0MontFe8 ⋆
           fe8At 0x0c50#32 constE0FinFe8 ⋆ hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
           hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
           hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
           hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
           hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R)))
    hrel2 hdom2 him2
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x30#32) hrel2 hpc2]; decide))
    (by rcases ks2 with ⟨d2, pc2⟩; dsimp only at hpc2 hsp2 hdm2; subst hpc2
        unfold tbl4At ecdhRodataAt at hdm2
        exact precompInit_pure hsp2 (sep_of_ac (by ac_rfl) hdm2))
    ecdhPureLeakOk_precompInit (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hInitRun.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨⟨hpc3, hsp3, twoYm, h2yMod, hdm3⟩, hff3⟩ =>
    ?_
  -- Step 4: 0x48..0x52 auipc/addi bc_dblu_2y + jal run_bc
  have hAu1 := ecdhRun_auipc_addi_at (off := 0x48) (rd := .a0) (hi := 1) (lo := -984)
    (addr := 0x0c70#32) hrel3 hdom3 him3 hpc3 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  refine hAu1.trans fun c4 sh4 ks4 hrel4 hdom4 him4 ⟨hpc4, hdm4, hrf4, hff4⟩ => ?_
  have hJal1 := ecdhRun_jal_at (off := 0x50) (sz := 2) (target := 0x2d8) (delta := 0x288)
    hrel4 hdom4 him4 hpc4 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine hJal1.trans fun c5 sh5 ks5 hrel5 hdom5 him5 ⟨hpc5, hdm5, hrf5, hff5⟩ => ?_
  let S3 : Fin 9 → Fe8 := fun i =>
    match i.val with
    | 0 => constRModPFe8 | 1 => S 1 | 2 => x1m | 3 => y1m | 4 => S 4
    | 5 => S 5 | 6 => S 6 | 7 => S 7 | _ => S 8
  have hra5 : ks5.data.regs.get .ra = 0x52#32 := by
    rw [hrf5, RegFile.get_set_same _ (by decide)]
  have hBc1 := ecdh_runBc_exec (sp0 := ecdhSp0) (progPtr := 0x0c70#32)
    (oldRa := 0x30#32) (oldOut := ecdhSp0 + 0x80#32) (oldA := ecdhSp0 + 0x80#32)
    (oldSlot0 := w0) (oldSlot4 := w4) (ops := bcDblu2yProg) (S := S3)
    (R := Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
      Eq ((UInt32.ofBitVec wC).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
      Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
      fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
      fe8At (ecdhSp0 + 0x180#32) (T 1).1 ⋆ fe8At (ecdhSp0 + 0x1a0#32) (T 1).2 ⋆
      fe8At (ecdhSp0 + 0x1c0#32) (T 2).1 ⋆ fe8At (ecdhSp0 + 0x1e0#32) (T 2).2 ⋆
      fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
      fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c10#32 constR2ModPFe8 ⋆
      fe8At 0x0c30#32 constE0MontFe8 ⋆ fe8At 0x0c50#32 constE0FinFe8 ⋆
      hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
      hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
      hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
      hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R)
    hrel5 hdom5 him5 hpc5 ecdhSp0_aligned (by decide) ecdhSp0_rng
    (isValidEcdhPc_of_fast (by rw [hra5]; decide))
    (by rw [hrf5, RegFile.get_set_of_ne _ (by decide), hrf4,
          RegFile.get_set_of_ne _ (by decide), hsp3])
    (by rw [hrf5, RegFile.get_set_of_ne _ (by decide), hrf4, RegFile.get_set_same _ (by decide)])
    (by rw [hdm5, hdm4]; unfold ecdhHdrAt at hdm3; rw [slots9At_eq]; dsimp only [S3]
        exact sep_of_ac (by ac_rfl) hdm3)
    (by rw [hff5, hff4, hff3, hf02]) (by rw [hff5, hff4, hff3, hf12])
  rw [hra5, hbc1] at hBc1
  refine hBc1.trans fun c6 sh6 ks6 hrel6 hdom6 him6
      ⟨hpc6, hsp6, _, hf06, hf16, hf26, hf36, S4, fRa6, fOut6, fA6, finPtr6, hS4, hdm6⟩ => ?_
  have hpc52 : ks6.pc = pcAt 0#32 0x52 := by rw [hpc6]; unfold pcAt; decide
  -- Algebraic meaning of bcDblu2yProg
  have hx1Cong : FpCong (fromMont x1m.val : Int) x := by
    have hmod : x1m.val % p256 = toMont x % p256 := by rw [hx1m, hxEq, toMont_mod]
    rw [fromMont_congr hmod]; exact fromMont_toMont_fp x
  have hy1Cong : FpCong (fromMont y1m.val : Int) y := by
    have hmod : y1m.val % p256 = toMont y % p256 := by rw [hy1m, hyEq, toMont_mod]
    rw [fromMont_congr hmod]; exact fromMont_toMont_fp y
  have h2yCong : FpCong (fromMont twoYm.val : Int) (2 * (y : Int)) := by
    have h1 : FpCong (fromMont twoYm.val : Int) ((fromMont y1m.val : Int) + fromMont y1m.val) := by
      rw [fromMont_congr h2yMod]
      unfold FpCong fromMont
      rw [← Int.natCast_add, ← Int.natCast_emod, ← Int.natCast_emod]
      congr 1
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod]
    exact fpCong_trans h1 (by
      have := fpCong_add hy1Cong hy1Cong; simpa [show (y : Int) + y = 2 * y by omega] using this)
  have hS3_0 : FpCong (fromMont (S3 0).val : Int) 1 := by
    change FpCong (fromMont constRModPFe8.val : Int) 1
    have hc : constRModPFe8.val = p256R % p256 := by decide
    have hmod : constRModPFe8.val % p256 = p256R % p256 := by rw [hc, Nat.mod_mod]
    rw [fromMont_congr hmod, fromMont_p256R]; exact fpCong_refl _
  have ⟨hDbluP, hDblu2P⟩ := bcDblu2y_spec (S :=
    fun j => fromMont (S3 j).val) hP hy0 hS3_0 hx1Cong hy1Cong
  rw [h2add] at hDblu2P
  have ⟨hP_d1, h2P_d1⟩ := dblu_transfer (S' := fun j => (S4 j).val)
    (E := evalBc9Fp bcDblu2yProg (fun j => fromMont (S3 j).val))
    (fun i => pt2Y_representsMont_evalBc9 (S := fun j => (S3 j).val) (S' := fun j => (S4 j).val)
      bcDblu2yProg hS4 i) hDbluP hDblu2P
  -- Step 5: 0x52..0x6a pure post-dblu (copy8 S5→S0, copy16 (S2,S3)→T[1], init ptrs)
  have hPost1 := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x6a ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      (ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec (ecdhSp0 + 0x1c0#32)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (ecdhSp0 + 0x240#32)).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) (S4 5) ⋆ fe8At (ecdhSp0 + 0x60#32) (S4 2) ⋆
        fe8At (ecdhSp0 + 0x80#32) (S4 3) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S4 5) ⋆
        fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
        (feMulFrameAt ecdhSp0 fRa6 fOut6 fA6 ⋆ Eq ((UInt32.ofBitVec finPtr6).At ecdhSp0) ⋆
         Eq ((UInt32.ofBitVec 0x52#32).At (ecdhSp0 + 4#32)) ⋆
         Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
         Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
         Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
         Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
         fe8At (ecdhSp0 + 0x40#32) (S4 1) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S4 4) ⋆
         fe8At (ecdhSp0 + 0xe0#32) (S4 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S4 7) ⋆
         fe8At (ecdhSp0 + 0x120#32) (S4 8) ⋆
         fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
         fe8At (ecdhSp0 + 0x1c0#32) (T 2).1 ⋆ fe8At (ecdhSp0 + 0x1e0#32) (T 2).2 ⋆
         fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
         fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
         fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)))
    hrel6 hdom6 him6
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x52#32) hrel6 hpc52]; decide))
    (by rcases ks6 with ⟨d6, pc6⟩; dsimp only at hpc52 hsp6 hdm6; subst hpc52
        rw [slots9At_eq] at hdm6; unfold ecdhRodataAt
        exact precompPostDblu_pure (s0 := S4 0) (s2 := S4 2) (s3 := S4 3) (s5 := S4 5)
          (t1x := (T 1).1) (t1y := (T 1).2) (oldC := wC) (old18 := w18)
          hsp6 (sep_of_ac (by ac_rfl) hdm6))
    ecdhPureLeakOk_precompPostDblu (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hPost1.conseq fun ks7 sh7 ⟨⟨hpc7, hsp7, hdm7⟩, hff7⟩ =>
    ⟨hpc7, hsp7, by rw [hff7, hf06], by rw [hff7, hf16],
      by rw [hff7, hf26, hff5, hff4, hff3, hf22, hf21],
      by rw [hff7, hf36, hff5, hff4, hff3, hf32, hf31],
      fRa6, fOut6, fA6, finPtr6, x1m, twoYm, S4, hx1Cong, h2yCong, hP_d1, h2P_d1, hdm7⟩

private theorem ecdh_precompPart1b1_exec {c7 : BioCoreState} {sh7 : BioSharedState}
    {ks7 : MachineState 32}
    {fRa6 fOut6 fA6 finPtr6 savedT6 w10 w14 w1C : BitVec 32}
    {x1m twoYm : Fe8} {S4 : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {b0 b1 b2 kFe : Fe8}
    {R : Mem 32 → Prop} {x y x2 y2 x3 y3 : Nat}
    (hrel7 : BioKrakenRelScratch 0 ecdhImg 0#32 c7 sh7 ks7)
    (hdom7 : EcdhDmemDom ks7.data.dmem) (him7 : EcdhImemLoaded sh7.imems)
    (hpc7 : ks7.pc = pcAt 0#32 0x6a) (hsp7 : ks7.data.regs.get .sp = ecdhSp0)
    (hP : (AffPt.pt x y).onCurve) (h2oc : (AffPt.pt x2 y2).onCurve)
    (hx12 : x ≠ x2)
    (h3add : affAdd (.pt x y) (.pt x2 y2) = .pt x3 y3)
    (hP_d1 : Pt2Y.represents ⟨fromMont (S4 5).val, fromMont (S4 1).val,
      fromMont (S4 7).val⟩ (.pt x y))
    (h2P_d1 : Pt2Y.represents ⟨fromMont (S4 2).val, fromMont (S4 3).val,
      fromMont (S4 7).val⟩ (.pt x2 y2))
    (hdm7 : ks7.data.dmem =⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x1c0#32)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x240#32)).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) (S4 5) ⋆ fe8At (ecdhSp0 + 0x60#32) (S4 2) ⋆
      fe8At (ecdhSp0 + 0x80#32) (S4 3) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S4 5) ⋆
      fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
      (feMulFrameAt ecdhSp0 fRa6 fOut6 fA6 ⋆ Eq ((UInt32.ofBitVec finPtr6).At ecdhSp0) ⋆
       Eq ((UInt32.ofBitVec 0x52#32).At (ecdhSp0 + 4#32)) ⋆
       Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
       Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
       Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
       Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
       fe8At (ecdhSp0 + 0x40#32) (S4 1) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S4 4) ⋆
       fe8At (ecdhSp0 + 0xe0#32) (S4 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S4 7) ⋆
       fe8At (ecdhSp0 + 0x120#32) (S4 8) ⋆
       fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
       fe8At (ecdhSp0 + 0x1c0#32) (T 2).1 ⋆ fe8At (ecdhSp0 + 0x1e0#32) (T 2).2 ⋆
       fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
       fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
       fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R))
    (hf06 : (sh7.fifos.get 0).entries = []) (hf16 : (sh7.fifos.get 1).entries = []) :
    let (z1p, z1o) := precompZadduIterPcsObs (ecdhSp0 + 0x1c0#32) (ecdhSp0 + 0x240#32) true
    EcdhRun c7 sh7 ks7 z1p z1o fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x6a ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh7.fifos.get 2 ∧ sh₁.fifos.get 3 = sh7.fifos.get 3 ∧
      ∃ (fRa10 fOut10 fA10 finPtr10 : BitVec 32) (S6 : Fin 9 → Fe8),
        Pt2Y.represents ⟨fromMont (S6 0).val, fromMont (S6 1).val, fromMont (S6 7).val⟩ (.pt x y) ∧
        Pt2Y.represents ⟨fromMont (S6 2).val, fromMont (S6 3).val,
          fromMont (S6 7).val⟩ (.pt x3 y3) ∧
        FpCong (fromMont (S6 7).val : Int) ((fromMont (S4 7).val : Int) * fromMont (S6 8).val) ∧
        (ks₁.data.dmem =⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x1c0#32 + 64#32)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x240#32 + 32#32)).At (ecdhSp0 + 24#32)) ⋆
          fe8At (ecdhSp0 + 0x60#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x80#32) (S6 3) ⋆
          fe8At (ecdhSp0 + 0x120#32) (S6 8) ⋆
          fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1c0#32 + 32#32) (S6 3) ⋆
          fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆
          (feMulFrameAt ecdhSp0 fRa10 fOut10 fA10 ⋆ Eq ((UInt32.ofBitVec finPtr10).At ecdhSp0) ⋆
           Eq ((UInt32.ofBitVec 0x74#32).At (ecdhSp0 + 4#32)) ⋆
           Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
           Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
           Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
           Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
           fe8At (ecdhSp0 + 0x20#32) (S6 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S6 1) ⋆
           fe8At (ecdhSp0 + 0xa0#32) (S6 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S6 5) ⋆
           fe8At (ecdhSp0 + 0xe0#32) (S6 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S6 7) ⋆
           fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
           fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
           fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
           fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
           fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)) := by
  dsimp only [precompZadduIterPcsObs]
  generalize hbc2 : runBcPcsObs ecdhSp0 0x0c90#32 0x74#32 bcZaddu2yProg = bc2PO
  simp only [List.append_assoc]
  -- Step 6: Zaddu iter 1 (0x6a..0x8e): builds 3P (T[2]) and H1 (b0), branches back to 0x6a
  have hAu2 := ecdhRun_auipc_addi_at (off := 0x6a) (rd := .a0) (hi := 1) (lo := -986)
    (addr := 0x0c90#32) hrel7 hdom7 him7 hpc7 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  refine hAu2.trans fun c8 sh8 ks8 hrel8 hdom8 him8 ⟨hpc8, hdm8, hrf8, hff8⟩ => ?_
  have hJal2 := ecdhRun_jal_at (off := 0x72) (sz := 2) (target := 0x2d8) (delta := 0x266)
    hrel8 hdom8 him8 hpc8 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine hJal2.trans fun c9 sh9 ks9 hrel9 hdom9 him9 ⟨hpc9, hdm9, hrf9, hff9⟩ => ?_
  let S5 : Fin 9 → Fe8 := fun i =>
    match i.val with
    | 0 => S4 5 | 1 => S4 1 | 2 => S4 2 | 3 => S4 3 | 4 => S4 4
    | 5 => S4 5 | 6 => S4 6 | 7 => S4 7 | _ => S4 8
  have hra9 : ks9.data.regs.get .ra = 0x74#32 := by
    rw [hrf9, RegFile.get_set_same _ (by decide)]
  have hBc2 := ecdh_runBc_exec (sp0 := ecdhSp0) (progPtr := 0x0c90#32)
    (oldRa := fRa6) (oldOut := fOut6) (oldA := fA6)
    (oldSlot0 := finPtr6) (oldSlot4 := 0x52#32) (ops := bcZaddu2yProg) (S := S5)
    (R := Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x1c0#32)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x240#32)).At (ecdhSp0 + 24#32)) ⋆
      Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
      fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
      fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
      fe8At (ecdhSp0 + 0x1c0#32) (T 2).1 ⋆ fe8At (ecdhSp0 + 0x1e0#32) (T 2).2 ⋆
      fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
      fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c10#32 constR2ModPFe8 ⋆
      fe8At 0x0c30#32 constE0MontFe8 ⋆ fe8At 0x0c50#32 constE0FinFe8 ⋆
      hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
      hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
      hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
      hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R)
    hrel9 hdom9 him9 hpc9 ecdhSp0_aligned (by decide) ecdhSp0_rng
    (isValidEcdhPc_of_fast (by rw [hra9]; decide))
    (by rw [hrf9, RegFile.get_set_of_ne _ (by decide), hrf8,
          RegFile.get_set_of_ne _ (by decide), hsp7])
    (by rw [hrf9, RegFile.get_set_of_ne _ (by decide), hrf8, RegFile.get_set_same _ (by decide)])
    (by rw [hdm9, hdm8]; unfold ecdhRodataAt at hdm7; rw [slots9At_eq]; dsimp only [S5]
        exact sep_of_ac (by ac_rfl) hdm7)
    (by rw [hff9, hff8, hf06]) (by rw [hff9, hff8, hf16])
  rw [hra9, hbc2] at hBc2
  refine hBc2.trans fun c10 sh10 ks10 hrel10 hdom10 him10
      ⟨hpc10, hsp10, _, hf010, hf110, hf210, hf310, S6, fRa10, fOut10, fA10, finPtr10, hS6,
        hdm10⟩ => ?_
  have hpc74 : ks10.pc = pcAt 0#32 0x74 := by rw [hpc10]; unfold pcAt; decide
  have ⟨hZ3eq, hP_z1, h3P_z1⟩ :=
    bcZaddu2y_spec (S := fun j => fromMont (S5 j).val) hP h2oc hx12 hP_d1 h2P_d1
  rw [h3add] at h3P_z1
  have ⟨hP_s6, h3P_s6, hZ3cong⟩ := zaddu_transfer (S := fun j => (S5 j).val)
    (S' := fun j => (S6 j).val) (E := evalBc9Fp bcZaddu2yProg (fun j => fromMont (S5 j).val))
    (fun i => pt2Y_representsMont_evalBc9 (S := fun j => (S5 j).val) (S' := fun j => (S6 j).val)
      bcZaddu2yProg hS6 i) hZ3eq hP_z1 h3P_z1
  have hZt1 := EcdhRun.of_pure (L :=
    precompZadduTailLeak (ecdhSp0 + 0x1c0#32) (ecdhSp0 + 0x240#32) true)
    (P := fun ms => ms.pc = pcAt 0#32 0x6a ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      (ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec (ecdhSp0 + 0x1c0#32 + 64#32)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (ecdhSp0 + 0x240#32 + 32#32)).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x60#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x80#32) (S6 3) ⋆
        fe8At (ecdhSp0 + 0x120#32) (S6 8) ⋆
        fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1c0#32 + 32#32) (S6 3) ⋆
        fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆
        (feMulFrameAt ecdhSp0 fRa10 fOut10 fA10 ⋆ Eq ((UInt32.ofBitVec finPtr10).At ecdhSp0) ⋆
         Eq ((UInt32.ofBitVec 0x74#32).At (ecdhSp0 + 4#32)) ⋆
         Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
         Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
         Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
         Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
         fe8At (ecdhSp0 + 0x20#32) (S6 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S6 1) ⋆
         fe8At (ecdhSp0 + 0xa0#32) (S6 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S6 5) ⋆
         fe8At (ecdhSp0 + 0xe0#32) (S6 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S6 7) ⋆
         fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
         fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
         fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
         fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
         fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)))
    hrel10 hdom10 him10
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x74#32) hrel10 hpc74]; decide))
    (by rcases ks10 with ⟨d10, pc10⟩; dsimp only at hpc74 hsp10 hdm10; subst hpc74
        rw [slots9At_eq] at hdm10
        have h1e0 : ecdhSp0 + 0x1c0#32 + 32#32 = ecdhSp0 + 0x1e0#32 := by decide
        have ht := precompZadduTail_pure (tPtr := ecdhSp0 + 0x1c0#32) (hPtr := ecdhSp0 + 0x240#32)
          (taken := true) (s2 := S6 2) (s3 := S6 3) (s8 := S6 8)
          (tx := (T 2).1) (ty := (T 2).2) (hOld := b0)
          (R := feMulFrameAt ecdhSp0 fRa10 fOut10 fA10 ⋆
            Eq ((UInt32.ofBitVec finPtr10).At ecdhSp0) ⋆
            Eq ((UInt32.ofBitVec 0x74#32).At (ecdhSp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
            Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
            Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
            Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
            fe8At (ecdhSp0 + 0x20#32) (S6 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S6 1) ⋆
            fe8At (ecdhSp0 + 0xa0#32) (S6 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S6 5) ⋆
            fe8At (ecdhSp0 + 0xe0#32) (S6 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S6 7) ⋆
            fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
            fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
            fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
            fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
            fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)
          (by decide) (by decide) (by decide) hsp10
          (by rw [h1e0]; unfold ecdhRodataAt; exact sep_of_ac (by ac_rfl) hdm10)
        simpa only [↓reduceIte] using ht)
    (ecdhPureLeakOk_precompZadduTail (by decide) (by decide))
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hZt1.conseq fun ks11 sh11 ⟨⟨hpc11, hsp11, hdm11⟩, hff11⟩ =>
    ⟨hpc11, hsp11, by rw [hff11, hf010], by rw [hff11, hf110],
      by rw [hff11, hf210, hff9, hff8], by rw [hff11, hf310, hff9, hff8],
      fRa10, fOut10, fA10, finPtr10, S6, hP_s6, h3P_s6, hZ3cong, hdm11⟩

private theorem ecdh_precompPart1b2_exec {c11 : BioCoreState} {sh11 : BioSharedState}
    {ks11 : MachineState 32}
    {fRa10 fOut10 fA10 finPtr10 savedT6 w10 w14 w1C : BitVec 32}
    {x1m twoYm b1 b2 kFe : Fe8} {S4 S6 : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8}
    {R : Mem 32 → Prop} {x y x3 y3 x4 y4 : Nat}
    (hrel11 : BioKrakenRelScratch 0 ecdhImg 0#32 c11 sh11 ks11)
    (hdom11 : EcdhDmemDom ks11.data.dmem) (him11 : EcdhImemLoaded sh11.imems)
    (hpc11 : ks11.pc = pcAt 0#32 0x6a) (hsp11 : ks11.data.regs.get .sp = ecdhSp0)
    (hP : (AffPt.pt x y).onCurve) (h3oc : (AffPt.pt x3 y3).onCurve)
    (hx13 : x ≠ x3)
    (h4add : affAdd (.pt x y) (.pt x3 y3) = .pt x4 y4)
    (hP_s6 : Pt2Y.represents ⟨fromMont (S6 0).val, fromMont (S6 1).val,
      fromMont (S6 7).val⟩ (.pt x y))
    (h3P_s6 : Pt2Y.represents ⟨fromMont (S6 2).val, fromMont (S6 3).val,
      fromMont (S6 7).val⟩ (.pt x3 y3))
    (hdm11 : ks11.data.dmem =⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x1c0#32 + 64#32)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x240#32 + 32#32)).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x60#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x80#32) (S6 3) ⋆
      fe8At (ecdhSp0 + 0x120#32) (S6 8) ⋆
      fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1c0#32 + 32#32) (S6 3) ⋆
      fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆
      (feMulFrameAt ecdhSp0 fRa10 fOut10 fA10 ⋆ Eq ((UInt32.ofBitVec finPtr10).At ecdhSp0) ⋆
       Eq ((UInt32.ofBitVec 0x74#32).At (ecdhSp0 + 4#32)) ⋆
       Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
       Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
       Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
       Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
       fe8At (ecdhSp0 + 0x20#32) (S6 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S6 1) ⋆
       fe8At (ecdhSp0 + 0xa0#32) (S6 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S6 5) ⋆
       fe8At (ecdhSp0 + 0xe0#32) (S6 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S6 7) ⋆
       fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
       fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
       fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
       fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
       fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R))
    (hf010 : (sh11.fifos.get 0).entries = []) (hf110 : (sh11.fifos.get 1).entries = []) :
    let (z2p, z2o) := precompZadduIterPcsObs (ecdhSp0 + 0x200#32) (ecdhSp0 + 0x260#32) false
    EcdhRun c11 sh11 ks11 z2p z2o fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x8e ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh11.fifos.get 2 ∧ sh₁.fifos.get 3 = sh11.fifos.get 3 ∧
      ∃ (fRa14 fOut14 fA14 finPtr14 : BitVec 32) (S7 : Fin 9 → Fe8),
        Pt2Y.represents ⟨fromMont (S7 2).val, fromMont (S7 3).val,
          fromMont (S7 7).val⟩ (.pt x4 y4) ∧
        FpCong (fromMont (S7 7).val : Int) ((fromMont (S6 7).val : Int) * fromMont (S7 8).val) ∧
        (ks₁.data.dmem =⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x200#32 + 64#32)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0x260#32 + 32#32)).At (ecdhSp0 + 24#32)) ⋆
          fe8At (ecdhSp0 + 0x60#32) (S7 2) ⋆ fe8At (ecdhSp0 + 0x80#32) (S7 3) ⋆
          fe8At (ecdhSp0 + 0x120#32) (S7 8) ⋆
          fe8At (ecdhSp0 + 0x200#32) (S7 2) ⋆ fe8At (ecdhSp0 + 0x200#32 + 32#32) (S7 3) ⋆
          fe8At (ecdhSp0 + 0x260#32) (S7 8) ⋆
          (feMulFrameAt ecdhSp0 fRa14 fOut14 fA14 ⋆ Eq ((UInt32.ofBitVec finPtr14).At ecdhSp0) ⋆
           Eq ((UInt32.ofBitVec 0x74#32).At (ecdhSp0 + 4#32)) ⋆
           Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
           Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
           Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
           Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
           fe8At (ecdhSp0 + 0x20#32) (S7 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S7 1) ⋆
           fe8At (ecdhSp0 + 0xa0#32) (S7 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S7 5) ⋆
           fe8At (ecdhSp0 + 0xe0#32) (S7 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S7 7) ⋆
           fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
           fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
           fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1e0#32) (S6 3) ⋆
           fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
           fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)) := by
  dsimp only [precompZadduIterPcsObs]
  generalize hbc3 : runBcPcsObs ecdhSp0 0x0c90#32 0x74#32 bcZaddu2yProg = bc3PO
  simp only [List.append_assoc]
  -- Step 7: Zaddu iter 2 (0x6a..0x8e): builds 4P (T[3]) and H2 (b1), exits to 0x8e
  have h200eq : ecdhSp0 + 0x1c0#32 + 64#32 = ecdhSp0 + 0x200#32 := by decide
  have h260eq : ecdhSp0 + 0x240#32 + 32#32 = ecdhSp0 + 0x260#32 := by decide
  have h1e0eq : ecdhSp0 + 0x1c0#32 + 32#32 = ecdhSp0 + 0x1e0#32 := by decide
  rw [h200eq, h260eq, h1e0eq] at hdm11
  have hAu3 := ecdhRun_auipc_addi_at (off := 0x6a) (rd := .a0) (hi := 1) (lo := -986)
    (addr := 0x0c90#32) hrel11 hdom11 him11 hpc11 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  refine hAu3.trans fun c12 sh12 ks12 hrel12 hdom12 him12 ⟨hpc12, hdm12, hrf12, hff12⟩ => ?_
  have hJal3 := ecdhRun_jal_at (off := 0x72) (sz := 2) (target := 0x2d8) (delta := 0x266)
    hrel12 hdom12 him12 hpc12 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine hJal3.trans fun c13 sh13 ks13 hrel13 hdom13 him13 ⟨hpc13, hdm13, hrf13, hff13⟩ => ?_
  have hra13 : ks13.data.regs.get .ra = 0x74#32 := by
    rw [hrf13, RegFile.get_set_same _ (by decide)]
  have hBc3 := ecdh_runBc_exec (sp0 := ecdhSp0) (progPtr := 0x0c90#32)
    (oldRa := fRa10) (oldOut := fOut10) (oldA := fA10)
    (oldSlot0 := finPtr10) (oldSlot4 := 0x74#32) (ops := bcZaddu2yProg) (S := S6)
    (R := Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x200#32)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x260#32)).At (ecdhSp0 + 24#32)) ⋆
      Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
      fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
      fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
      fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1e0#32) (S6 3) ⋆
      fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2 ⋆
      fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
      fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c10#32 constR2ModPFe8 ⋆
      fe8At 0x0c30#32 constE0MontFe8 ⋆ fe8At 0x0c50#32 constE0FinFe8 ⋆
      hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
      hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
      hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
      hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R)
    hrel13 hdom13 him13 hpc13 ecdhSp0_aligned (by decide) ecdhSp0_rng
    (isValidEcdhPc_of_fast (by rw [hra13]; decide))
    (by rw [hrf13, RegFile.get_set_of_ne _ (by decide), hrf12,
          RegFile.get_set_of_ne _ (by decide), hsp11])
    (by rw [hrf13, RegFile.get_set_of_ne _ (by decide), hrf12, RegFile.get_set_same _ (by decide)])
    (by rw [hdm13, hdm12]; unfold ecdhRodataAt at hdm11; rw [slots9At_eq]
        exact sep_of_ac (by ac_rfl) hdm11)
    (by rw [hff13, hff12, hf010]) (by rw [hff13, hff12, hf110])
  rw [hra13, hbc3] at hBc3
  refine hBc3.trans fun c14 sh14 ks14 hrel14 hdom14 him14
      ⟨hpc14, hsp14, _, hf014, hf114, hf214, hf314, S7, fRa14, fOut14, fA14, finPtr14, hS7,
        hdm14⟩ => ?_
  have hpc74' : ks14.pc = pcAt 0#32 0x74 := by rw [hpc14]; unfold pcAt; decide
  have ⟨hZ4eq, hP_z2, h4P_z2⟩ :=
    bcZaddu2y_spec (S := fun j => fromMont (S6 j).val) hP h3oc hx13 hP_s6 h3P_s6
  rw [h4add] at h4P_z2
  have ⟨_, h4P_s7, hZ4cong⟩ := zaddu_transfer (S := fun j => (S6 j).val)
    (S' := fun j => (S7 j).val) (E := evalBc9Fp bcZaddu2yProg (fun j => fromMont (S6 j).val))
    (fun i => pt2Y_representsMont_evalBc9 (S := fun j => (S6 j).val) (S' := fun j => (S7 j).val)
      bcZaddu2yProg hS7 i) hZ4eq hP_z2 h4P_z2
  have hZt2 := EcdhRun.of_pure (L :=
    precompZadduTailLeak (ecdhSp0 + 0x200#32) (ecdhSp0 + 0x260#32) false)
    (P := fun ms => ms.pc = pcAt 0#32 0x8e ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      (ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec (ecdhSp0 + 0x200#32 + 64#32)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (ecdhSp0 + 0x260#32 + 32#32)).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x60#32) (S7 2) ⋆ fe8At (ecdhSp0 + 0x80#32) (S7 3) ⋆
        fe8At (ecdhSp0 + 0x120#32) (S7 8) ⋆
        fe8At (ecdhSp0 + 0x200#32) (S7 2) ⋆ fe8At (ecdhSp0 + 0x200#32 + 32#32) (S7 3) ⋆
        fe8At (ecdhSp0 + 0x260#32) (S7 8) ⋆
        (feMulFrameAt ecdhSp0 fRa14 fOut14 fA14 ⋆ Eq ((UInt32.ofBitVec finPtr14).At ecdhSp0) ⋆
         Eq ((UInt32.ofBitVec 0x74#32).At (ecdhSp0 + 4#32)) ⋆
         Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
         Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
         Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
         Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
         fe8At (ecdhSp0 + 0x20#32) (S7 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S7 1) ⋆
         fe8At (ecdhSp0 + 0xa0#32) (S7 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S7 5) ⋆
         fe8At (ecdhSp0 + 0xe0#32) (S7 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S7 7) ⋆
         fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
         fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
         fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1e0#32) (S6 3) ⋆
         fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
         fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)))
    hrel14 hdom14 him14
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x74#32) hrel14 hpc74']; decide))
    (by rcases ks14 with ⟨d14, pc14⟩; dsimp only at hpc74' hsp14 hdm14; subst hpc74'
        rw [slots9At_eq] at hdm14
        have h220 : ecdhSp0 + 0x200#32 + 32#32 = ecdhSp0 + 0x220#32 := by decide
        have ht := precompZadduTail_pure (tPtr := ecdhSp0 + 0x200#32) (hPtr := ecdhSp0 + 0x260#32)
          (taken := false) (s2 := S7 2) (s3 := S7 3) (s8 := S7 8)
          (tx := (T 3).1) (ty := (T 3).2) (hOld := b1)
          (R := feMulFrameAt ecdhSp0 fRa14 fOut14 fA14 ⋆
            Eq ((UInt32.ofBitVec finPtr14).At ecdhSp0) ⋆
            Eq ((UInt32.ofBitVec 0x74#32).At (ecdhSp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
            Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
            Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
            Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
            fe8At (ecdhSp0 + 0x20#32) (S7 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S7 1) ⋆
            fe8At (ecdhSp0 + 0xa0#32) (S7 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S7 5) ⋆
            fe8At (ecdhSp0 + 0xe0#32) (S7 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S7 7) ⋆
            fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
            fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
            fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1e0#32) (S6 3) ⋆
            fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
            fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)
          (by decide) (by decide) (by decide) hsp14
          (by rw [h220]; unfold ecdhRodataAt; exact sep_of_ac (by ac_rfl) hdm14)
        simpa only [Bool.false_eq_true, ↓reduceIte] using ht)
    (ecdhPureLeakOk_precompZadduTail (by decide) (by decide))
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hZt2.conseq fun ks15 sh15 ⟨⟨hpc15, hsp15, hdm15⟩, hff15⟩ =>
    ⟨hpc15, hsp15, by rw [hff15, hf014], by rw [hff15, hf114],
      by rw [hff15, hf214, hff13, hff12], by rw [hff15, hf314, hff13, hff12],
      fRa14, fOut14, fA14, finPtr14, S7, h4P_s7, hZ4cong, hdm15⟩

private theorem ecdh_precompPart1c_exec {c15 : BioCoreState} {sh15 : BioSharedState}
    {ks15 : MachineState 32}
    {fRa14 fOut14 fA14 finPtr14 savedT6 w10 w14 w1C : BitVec 32}
    {x1m twoYm b2 kFe : Fe8} {S4 S6 S7 : Fin 9 → Fe8} {R : Mem 32 → Prop}
    {x4 y4 : Nat}
    (hrel15 : BioKrakenRelScratch 0 ecdhImg 0#32 c15 sh15 ks15)
    (hdom15 : EcdhDmemDom ks15.data.dmem) (him15 : EcdhImemLoaded sh15.imems)
    (hpc15 : ks15.pc = pcAt 0#32 0x8e) (hsp15 : ks15.data.regs.get .sp = ecdhSp0)
    (h4P_s7 : Pt2Y.represents ⟨fromMont (S7 2).val, fromMont (S7 3).val,
      fromMont (S7 7).val⟩ (.pt x4 y4))
    (hdm15 : ks15.data.dmem =⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x200#32 + 64#32)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec (ecdhSp0 + 0x260#32 + 32#32)).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x60#32) (S7 2) ⋆ fe8At (ecdhSp0 + 0x80#32) (S7 3) ⋆
      fe8At (ecdhSp0 + 0x120#32) (S7 8) ⋆
      fe8At (ecdhSp0 + 0x200#32) (S7 2) ⋆ fe8At (ecdhSp0 + 0x200#32 + 32#32) (S7 3) ⋆
      fe8At (ecdhSp0 + 0x260#32) (S7 8) ⋆
      (feMulFrameAt ecdhSp0 fRa14 fOut14 fA14 ⋆ Eq ((UInt32.ofBitVec finPtr14).At ecdhSp0) ⋆
       Eq ((UInt32.ofBitVec 0x74#32).At (ecdhSp0 + 4#32)) ⋆
       Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
       Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
       Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
       Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
       fe8At (ecdhSp0 + 0x20#32) (S7 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S7 1) ⋆
       fe8At (ecdhSp0 + 0xa0#32) (S7 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S7 5) ⋆
       fe8At (ecdhSp0 + 0xe0#32) (S7 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S7 7) ⋆
       fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
       fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
       fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1e0#32) (S6 3) ⋆
       fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
       fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R))
    (hf014 : (sh15.fifos.get 0).entries = []) (hf114 : (sh15.fifos.get 1).entries = []) :
    let (sgp, sgo) := precompSafeGcd1PcsObs
    EcdhRun c15 sh15 ks15 sgp sgo fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0xa2 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh15.fifos.get 2 ∧ sh₁.fifos.get 3 = sh15.fifos.get 3 ∧
      ∃ (r0' r1' r2' w0' w4' : BitVec 32) (S8 : Fin 9 → Fe8),
        FpCong ((fromMont (S7 7).val : Int) * fromMont (S8 7).val) 1 ∧
        let T' : Fin 4 → Fe8 × Fe8 := fun i =>
          match i.val with
          | 0 => (x1m, twoYm) | 1 => (S4 2, S4 3) | 2 => (S6 2, S6 3) | _ => (S7 2, S7 3)
        (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
          ecdhHdrAt w0' w4' savedT6 (ecdhSp0 + 0x200#32) w10 w14 (ecdhSp0 + 0x260#32) w1C ⋆
          slots9At ecdhSp0 S8 ⋆ tbl4At T' ⋆
          fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆ fe8At (ecdhSp0 + 0x260#32) (S7 8) ⋆
          fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
          ecdhRodataAt ⋆ R) := by
  dsimp only [precompSafeGcd1PcsObs]
  simp only [List.append_assoc]
  -- Step 8: 0x8e..0xa2 SafeGCD #1 (const_e0_mont) + bwd pointer setup
  have hA1 := ecdhRun_aluBlock_at (off := 0x8e) (byteLen := 2)
    [(2, .ADDI .a1 .sp (.int64 0x100))]
    hrel15 hdom15 him15 hpc15 (by decide) (by decide)
    (by simp [aluBlockLeak, fetchPcsOfLeak, BitVec.zero_add]; decide)
    rfl (by decide) (by decide) (by decide +kernel)
  have hfp8e : fetchPcsOfLeak (aluBlockLeak 0#32 0x8e [(2, .ADDI .a1 .sp (.int64 0x100))]) =
    [0x8e#32] := rfl
  have hob8e : obsTraceOfLeak (aluBlockLeak 0#32 0x8e [(2, .ADDI .a1 .sp (.int64 0x100))]) =
    [mkStepObs 0x8e#32] := rfl
  dsimp only at hA1; rw [hfp8e, hob8e] at hA1
  refine hA1.trans fun c16 sh16 ks16 hrel16 hdom16 him16 ⟨hpc16, hdm16, hrf16, hff16⟩ => ?_
  have hAu4 := ecdhRun_auipc_addi_at (off := 0x90) (rd := .a2) (hi := 1) (lo := -1120)
    (addr := 0x0c30#32) hrel16 hdom16 him16 hpc16 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  refine hAu4.trans fun c17 sh17 ks17 hrel17 hdom17 him17 ⟨hpc17, hdm17, hrf17, hff17⟩ => ?_
  have hJal4 := ecdhRun_jal_at (off := 0x98) (sz := 2) (target := 0x324) (delta := 0x28c)
    hrel17 hdom17 him17 hpc17 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine hJal4.trans fun c18 sh18 ks18 hrel18 hdom18 him18 ⟨hpc18, hdm18, hrf18, hff18⟩ => ?_
  have hra18 : ks18.data.regs.get .ra = 0x9a#32 := by
    rw [hrf18, RegFile.get_set_same _ (by decide)]
  have hSg := ecdh_safegcdInvP_exec (inGPtr := ecdhSp0 + 256#32) (e0Ptr := 0x0c30#32)
    (oldDsRa := fRa14) (old0 := finPtr14) (old4 := 0x74#32)
    (old12 := ecdhSp0 + 0x200#32 + 64#32) (old24 := ecdhSp0 + 0x260#32 + 32#32)
    (inG := S7 7) (e0 := constE0MontFe8) (S := S7)
    (R := Eq ((UInt32.ofBitVec fOut14).At (ecdhSp0 - 12#32)) ⋆
      Eq ((UInt32.ofBitVec fA14).At (ecdhSp0 - 8#32)) ⋆
      Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
      fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
      fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
      fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1e0#32) (S6 3) ⋆
      fe8At (ecdhSp0 + 0x200#32) (S7 2) ⋆ fe8At (ecdhSp0 + 0x220#32) (S7 3) ⋆
      fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆ fe8At (ecdhSp0 + 0x260#32) (S7 8) ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
      fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c10#32 constR2ModPFe8 ⋆
      fe8At 0x0c50#32 constE0FinFe8 ⋆
      hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
      hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
      hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
      hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
      hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R)
    hrel18 hdom18 him18 hpc18 (by decide) (Or.inl ⟨rfl, rfl⟩)
    (isValidEcdhPc_of_fast (by rw [hra18]; decide))
    (by rw [hrf18, RegFile.get_set_of_ne _ (by decide), hrf17,
          RegFile.get_set_of_ne _ (by decide), hrf16]
        dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp15])
    (by rw [hrf18, RegFile.get_set_of_ne _ (by decide), hrf17,
          RegFile.get_set_of_ne _ (by decide), hrf16]
        dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp15]; rfl)
    (by rw [hrf18, RegFile.get_set_of_ne _ (by decide), hrf17, RegFile.get_set_same _ (by decide)])
    (by rw [hdm18, hdm17, hdm16]
        have h220 : ecdhSp0 + 0x200#32 + 32#32 = ecdhSp0 + 0x220#32 := by decide
        rw [h220] at hdm15
        unfold feMulFrameAt ecdhRodataAt at hdm15; rw [slots9At_eq]
        exact sep_of_ac (by ac_rfl) hdm15)
  rw [hra18] at hSg
  refine hSg.trans fun c19 sh19 ks19 hrel19 hdom19 him19
      ⟨hpc19, hsp19, _, hff19, outFe, S8, w0', w4', w24', dsRa', hS8_7, hsgNz, _, hdm19⟩ => ?_
  have hpc9a : ks19.pc = pcAt 0#32 0x9a := by rw [hpc19]; unfold pcAt; decide
  have hPost2 := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0xa2 ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      (ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec (ecdhSp0 + 0x200#32)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (ecdhSp0 + 0x260#32)).At (ecdhSp0 + 24#32)) ⋆
        (feMulFrameAt ecdhSp0 dsRa' fOut14 fA14 ⋆
         Eq ((UInt32.ofBitVec w0').At ecdhSp0) ⋆
         Eq ((UInt32.ofBitVec w4').At (ecdhSp0 + 4#32)) ⋆
         Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
         Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
         Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
         Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
         slots9At ecdhSp0 S8 ⋆
         fe8At (ecdhSp0 + 0x140#32) x1m ⋆ fe8At (ecdhSp0 + 0x160#32) twoYm ⋆
         fe8At (ecdhSp0 + 0x180#32) (S4 2) ⋆ fe8At (ecdhSp0 + 0x1a0#32) (S4 3) ⋆
         fe8At (ecdhSp0 + 0x1c0#32) (S6 2) ⋆ fe8At (ecdhSp0 + 0x1e0#32) (S6 3) ⋆
         fe8At (ecdhSp0 + 0x200#32) (S7 2) ⋆ fe8At (ecdhSp0 + 0x220#32) (S7 3) ⋆
         fe8At (ecdhSp0 + 0x240#32) (S6 8) ⋆ fe8At (ecdhSp0 + 0x260#32) (S7 8) ⋆
         fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)))
    hrel19 hdom19 him19
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x9a#32) hrel19 hpc9a]; decide))
    (by rcases ks19 with ⟨d19, pc19⟩; dsimp only at hpc9a hsp19 hdm19; subst hpc9a
        unfold feMulFrameAt ecdhRodataAt
        exact precompSafeGcd1Post_pure (oldC := 0x9a#32) (old18 := w24')
          hsp19 (sep_of_ac (by ac_rfl) hdm19))
    (ecdhPureLeakOk_of_fetch_store
      (by dsimp only [precompSafeGcd1PostLeak, fetchPcsOfLeak]; decide +kernel)
      (fun a _ h => by
        dsimp only [precompSafeGcd1PostLeak] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide))
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  -- SafeGCD #1 modular inverse conclusion
  have hZ4Inv : FpCong ((fromMont (S7 7).val : Int) * fromMont (S8 7).val) 1 := by
    have hZ4nz : fromMont (S7 7).val % p256 ≠ 0 := h4P_s7.1
    have hZ4modNz : (S7 7).val % p256 ≠ 0 := fun h => hZ4nz ((fromMont_zero_iff _).mpr h)
    have hZm : FpCong ((S7 7).val : Int) ((fromMont (S7 7).val : Int) * p256R) := by
      unfold FpCong fromMont
      rw [← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod]; congr 1
      rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod (S7 7).val,
        show (p256RInv * p256R) % p256 = 1 by rw [Nat.mul_comm]; exact p256R_mul_RInv,
        Nat.mul_one, Nat.mod_mod]
    have hdCong : FpCong ((outFe.val : Int) * (S7 7).val) ((2 ^ 600 : Nat) * constE0Mont) := by
      unfold FpCong
      have he0 : constE0MontFe8.val = constE0Mont := by decide
      have h1 : (outFe.val * (S7 7).val) % p256 = (outFe.val * ((S7 7).val % p256)) % p256 := by
        rw [Nat.mul_mod, Nat.mod_mul_mod]
      rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod,
        h1, hsgNz hZ4modNz, he0]
    rw [hS8_7]
    exact safegcd_e0_mont_recovery hZ4nz hZm hdCong
  refine hPost2.conseq fun ks20 sh20 ⟨⟨hpc20, hsp20, hdm20⟩, hff20⟩ => ?_
  refine ⟨hpc20, hsp20,
    by rw [hff20, hff19, hff18, hff17, hff16, hf014],
    by rw [hff20, hff19, hff18, hff17, hff16, hf114],
    by rw [hff20, hff19, hff18, hff17, hff16],
    by rw [hff20, hff19, hff18, hff17, hff16],
    dsRa', fOut14, fA14, w0', w4', S8, hZ4Inv, ?_⟩
  unfold ecdhHdrAt tbl4At
  exact sep_of_ac (by ac_rfl) hdm20

/-- **Precomputation Part 1 (`0x0028..0x00a2`):**
Builds `T[0] ~ P` (affine 2Y), co-Z `T[1] ~ 2P` (`Z_2`), `T[2] ~ 3P` (`Z_3 = Z_2 · H_1`),
`T[3] ~ 4P` (`Z_4 = Z_3 · H_2`), stores `H_1, H_2` in `b0, b1`, and runs SafeGCD #1 to put
`S 7 ~ Z_4⁻¹` (Montgomery) ready for the 3-step backward Z-recovery loop at `0x00a2`. -/
theorem ecdh_precompPart1_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {r0 r1 r2 w0 w4 savedT6 wC w10 w14 w18 w1C : BitVec 32}
    {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {b0 b1 b2 kFe : Fe8} {R : Mem 32 → Prop}
    {x y : Nat}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x28) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hxEq : (S 2).val = x) (hyEq : (S 3).val = y)
    (hP : (AffPt.pt x y).onCurve) (hOrd : affScalarMul n256 (.pt x y) = .inf)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      ecdhHdrAt w0 w4 savedT6 wC w10 w14 w18 w1C ⋆ slots9At ecdhSp0 S ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := precompPart1PcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0xa2 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (r0' r1' r2' w0' w4' : BitVec 32) (S' : Fin 9 → Fe8) (T' : Fin 4 → Fe8 × Fe8)
        (h1Fe h2Fe : Fe8) (Z2 Z3 Z4 x2 y2 x3 y3 x4 y4 : Nat),
        affScalarMul 2 (.pt x y) = .pt x2 y2 ∧ (AffPt.pt x2 y2).onCurve ∧
        affScalarMul 3 (.pt x y) = .pt x3 y3 ∧ (AffPt.pt x3 y3).onCurve ∧
        affScalarMul 4 (.pt x y) = .pt x4 y4 ∧ (AffPt.pt x4 y4).onCurve ∧
        FpCong (fromMont (T' 0).1.val : Int) x ∧
        FpCong (fromMont (T' 0).2.val : Int) (2 * (y : Int)) ∧
        Pt2Y.represents ⟨fromMont (T' 1).1.val, fromMont (T' 1).2.val, Z2⟩ (.pt x2 y2) ∧
        Pt2Y.represents ⟨fromMont (T' 2).1.val, fromMont (T' 2).2.val, Z3⟩ (.pt x3 y3) ∧
        Pt2Y.represents ⟨fromMont (T' 3).1.val, fromMont (T' 3).2.val, Z4⟩ (.pt x4 y4) ∧
        FpCong (Z3 : Int) ((Z2 : Int) * fromMont h1Fe.val) ∧
        FpCong (Z4 : Int) ((Z3 : Int) * fromMont h2Fe.val) ∧
        FpCong ((Z4 : Int) * fromMont (S' 7).val) 1 ∧
        (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
          ecdhHdrAt w0' w4' savedT6 (ecdhSp0 + 0x200#32) w10 w14 (ecdhSp0 + 0x260#32) w1C ⋆
          slots9At ecdhSp0 S' ⋆ tbl4At T' ⋆
          fe8At (ecdhSp0 + 0x240#32) h1Fe ⋆ fe8At (ecdhSp0 + 0x260#32) h2Fe ⋆
          fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
          ecdhRodataAt ⋆ R) := by
  obtain ⟨hy0, x2, y2, x3, y3, x4, y4, h2eq, h2oc, hx12, h3eq, h3oc, hx13, h4eq, h4oc⟩ :=
    p256_precomp_pts hP hOrd
  have h2add : affAdd (.pt x y) (.pt x y) = .pt x2 y2 := by
    have := affScalarMul_add 1 1 hP; rw [affScalarMul_one] at this; exact this.symm.trans h2eq
  have h3add : affAdd (.pt x y) (.pt x2 y2) = .pt x3 y3 := by
    have := affScalarMul_add 1 2 hP; rw [affScalarMul_one, h2eq] at this; exact this.symm.trans h3eq
  have h4add : affAdd (.pt x y) (.pt x3 y3) = .pt x4 y4 := by
    have := affScalarMul_add 1 3 hP; rw [affScalarMul_one, h3eq] at this; exact this.symm.trans h4eq
  dsimp only [precompPart1PcsObs]
  simp only [List.append_assoc]
  refine
    (ecdh_precompPart1a_exec hrel₀ hdom₀ him₀ hpc hsp hxEq hyEq hP hy0 h2add hmem hf0 hf1).trans
    fun c7 sh7 ks7 hrel7 hdom7 him7
      ⟨hpc7, hsp7, hf07, hf17, hf27, hf37, fRa6, fOut6, fA6, finPtr6, x1m, twoYm, S4,
       hx1Cong, h2yCong, hP_d1, h2P_d1, hdm7⟩ => ?_
  refine (ecdh_precompPart1b1_exec hrel7 hdom7 him7 hpc7 hsp7 hP h2oc hx12 h3add hP_d1 h2P_d1
      hdm7 hf07 hf17).trans fun c11 sh11 ks11 hrel11 hdom11 him11
      ⟨hpc11, hsp11, hf011, hf111, hf211, hf311, fRa10, fOut10, fA10, finPtr10, S6,
       hP_s6, h3P_s6, hZ3, hdm11⟩ => ?_
  refine (ecdh_precompPart1b2_exec hrel11 hdom11 him11 hpc11 hsp11 hP h3oc hx13 h4add hP_s6 h3P_s6
      hdm11 hf011 hf111).trans fun c15 sh15 ks15 hrel15 hdom15 him15
      ⟨hpc15, hsp15, hf015, hf115, hf215, hf315, fRa14, fOut14, fA14, finPtr14, S7,
       h4P_s7, hZ4, hdm15⟩ => ?_
  refine (ecdh_precompPart1c_exec hrel15 hdom15 him15 hpc15 hsp15 h4P_s7 hdm15 hf015 hf115).conseq
    fun ks1 sh1 ⟨hpc1, hsp1, hf01, hf11, hf21, hf31, r0', r1', r2', w0', w4', S8, hInv, hdm1⟩ =>
    ⟨hpc1, hsp1, hf01, hf11,
      hf21.trans (hf215.trans (hf211.trans hf27)),
      hf31.trans (hf315.trans (hf311.trans hf37)),
      r0', r1', r2', w0', w4', S8,
      (fun i => match i.val with
        | 0 => (x1m, twoYm) | 1 => (S4 2, S4 3) | 2 => (S6 2, S6 3) | _ => (S7 2, S7 3)),
      S6 8, S7 8, fromMont (S4 7).val, fromMont (S6 7).val, fromMont (S7 7).val,
      x2, y2, x3, y3, x4, y4,
      h2eq, h2oc, h3eq, h3oc, h4eq, h4oc, hx1Cong, h2yCong,
      h2P_d1, h3P_s6, h4P_s7, hZ3, hZ4, hInv, hdm1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
