/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrRunBcBase

/-!
# 1-Core P-256 ECDH: Single-Op Bytecode Dispatch (`bcOp_exec`, `0x2dc → 0x2dc`)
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

private theorem bc_mem_init {A B C D R : Mem 32 → Prop} {dm : Mem 32}
    (h : dm =⋆ A ⋆ B ⋆ C ⋆ D ⋆ R) : dm =⋆ B ⋆ (A ⋆ C ⋆ D ⋆ R) := by
  have heq : (A ⋆ B ⋆ C ⋆ D ⋆ R) = (B ⋆ (A ⋆ C ⋆ D ⋆ R)) := by ac_rfl
  rwa [heq] at h

private theorem bc_mem_to_mul {A B C D E Rest R : Mem 32 → Prop} {dm : Mem 32}
    (h : dm =⋆ B ⋆ (A ⋆ C ⋆ D ⋆ R))
    (hExt : ∀ (dm : Mem 32) (F : Mem 32 → Prop), (dm =⋆ F ⋆ D) → (dm =⋆ F ⋆ E ⋆ Rest)) :
    dm =⋆ A ⋆ E ⋆ (Rest ⋆ B ⋆ C ⋆ R) := by
  have h1 : dm =⋆ (A ⋆ B ⋆ C ⋆ R) ⋆ D := by
    have heq : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) = ((A ⋆ B ⋆ C ⋆ R) ⋆ D) := by ac_rfl
    rwa [heq] at h
  have h2 := hExt dm _ h1
  have heq2 : ((A ⋆ B ⋆ C ⋆ R) ⋆ E ⋆ Rest) = (A ⋆ E ⋆ (Rest ⋆ B ⋆ C ⋆ R)) := by ac_rfl
  rwa [heq2] at h2

private theorem bc_mem_read_mul {F B C D E Rest R : Mem 32 → Prop} {dm : Mem 32}
    (h : dm =⋆ F ⋆ (E ⋆ (Rest ⋆ B ⋆ C ⋆ R)))
    (hUpd : ∀ (dm : Mem 32) (G : Mem 32 → Prop), (dm =⋆ G ⋆ E ⋆ Rest) → (dm =⋆ G ⋆ D)) :
    dm =⋆ (F ⋆ B ⋆ C) ⋆ (D ⋆ R) := by
  have h1 : dm =⋆ (F ⋆ B ⋆ C ⋆ R) ⋆ E ⋆ Rest := by
    have heq : (F ⋆ (E ⋆ (Rest ⋆ B ⋆ C ⋆ R))) = ((F ⋆ B ⋆ C ⋆ R) ⋆ E ⋆ Rest) := by ac_rfl
    rwa [heq] at h
  have h2 := hUpd dm _ h1
  have heq2 : ((F ⋆ B ⋆ C ⋆ R) ⋆ D) = ((F ⋆ B ⋆ C) ⋆ (D ⋆ R)) := by ac_rfl
  rwa [heq2] at h2

private theorem bc_mem_from_mul {A B C D E Rest R : Mem 32 → Prop} {dm : Mem 32}
    (h : dm =⋆ A ⋆ E ⋆ (Rest ⋆ B ⋆ C ⋆ R))
    (hUpd : ∀ (dm : Mem 32) (G : Mem 32 → Prop), (dm =⋆ G ⋆ E ⋆ Rest) → (dm =⋆ G ⋆ D)) :
    dm =⋆ A ⋆ B ⋆ C ⋆ D ⋆ R := by
  have h1 : dm =⋆ (A ⋆ B ⋆ C ⋆ R) ⋆ E ⋆ Rest := by
    have heq : (A ⋆ E ⋆ (Rest ⋆ B ⋆ C ⋆ R)) = ((A ⋆ B ⋆ C ⋆ R) ⋆ E ⋆ Rest) := by ac_rfl
    rwa [heq] at h
  have h2 := hUpd dm _ h1
  have heq2 : ((A ⋆ B ⋆ C ⋆ R) ⋆ D) = (A ⋆ B ⋆ C ⋆ D ⋆ R) := by ac_rfl
  rwa [heq2] at h2

private theorem bc_mem_to_addsub {A B C D E Rest R : Mem 32 → Prop} {dm : Mem 32}
    (h : dm =⋆ B ⋆ (A ⋆ C ⋆ D ⋆ R))
    (hExt : ∀ (dm : Mem 32) (F : Mem 32 → Prop), (dm =⋆ F ⋆ D) → (dm =⋆ F ⋆ E ⋆ Rest)) :
    dm =⋆ E ⋆ (Rest ⋆ A ⋆ B ⋆ C ⋆ R) := by
  have h1 : dm =⋆ (A ⋆ B ⋆ C ⋆ R) ⋆ D := by
    have heq : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) = ((A ⋆ B ⋆ C ⋆ R) ⋆ D) := by ac_rfl
    rwa [heq] at h
  have h2 := hExt dm _ h1
  have heq2 : ((A ⋆ B ⋆ C ⋆ R) ⋆ E ⋆ Rest) = (E ⋆ (Rest ⋆ A ⋆ B ⋆ C ⋆ R)) := by ac_rfl
  rwa [heq2] at h2

private theorem bc_mem_read_addsub {A B C D R : Mem 32 → Prop} {dm : Mem 32}
    (h : dm =⋆ B ⋆ (A ⋆ C ⋆ D ⋆ R)) :
    dm =⋆ (A ⋆ B ⋆ C) ⋆ (D ⋆ R) := by
  have heq : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) = ((A ⋆ B ⋆ C) ⋆ (D ⋆ R)) := by ac_rfl
  rwa [heq] at h

private theorem bc_mem_from_addsub {A B C D E Rest R : Mem 32 → Prop} {dm : Mem 32}
    (h : dm =⋆ E ⋆ (Rest ⋆ A ⋆ B ⋆ C ⋆ R))
    (hUpd : ∀ (dm : Mem 32) (G : Mem 32 → Prop), (dm =⋆ G ⋆ E ⋆ Rest) → (dm =⋆ G ⋆ D)) :
    dm =⋆ A ⋆ B ⋆ C ⋆ D ⋆ R := by
  have h1 : dm =⋆ (A ⋆ B ⋆ C ⋆ R) ⋆ E ⋆ Rest := by
    have heq : (E ⋆ (Rest ⋆ A ⋆ B ⋆ C ⋆ R)) = ((A ⋆ B ⋆ C ⋆ R) ⋆ E ⋆ Rest) := by ac_rfl
    rwa [heq] at h
  have h2 := hUpd dm _ h1
  have heq2 : ((A ⋆ B ⋆ C ⋆ R) ⋆ D) = (A ⋆ B ⋆ C ⋆ D ⋆ R) := by ac_rfl
  rwa [heq2] at h2

private theorem fn_upd_same {S : Fin 9 → Fe8} (dst : Fin 9) :
    (fun j => if j = dst then S dst else S j) = S := by
  funext j
  by_cases hj : j = dst
  · subst hj; simp
  · simp [hj]

private theorem obsTraceOfLeak_bcOpHead_append (sp0 ptr pc : BitVec 32) (sz : Nat)
    (rest : LeakTrace 32) :
    obsTraceOfLeak (bcOpHeadLeak sp0 ptr ++ .fetch pc sz :: rest) =
      obsTraceOfLeak (bcOpHeadLeak sp0 ptr) ++ obsTraceOfLeak (.fetch pc sz :: rest) := by
  dsimp only [bcOpHeadLeak, bcDecLeak, aluBlockLeak]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem bcOp_exec_add {c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState} {ks₁ : MachineState 32}
    {sp0 ptr savedRa oldRa oldOut oldA : BitVec 32} {dst s1 s2 : Fin 9} {S : Fin 9 → Fe8}
    {R : Mem 32 → Prop}
    (hrel1 : BioKrakenRelScratch 0 ecdhImg 0#32 c₁ sh₁ ks₁)
    (hdom1 : EcdhDmemDom ks₁.data.dmem) (him1 : EcdhImemLoaded sh₁.imems)
    (hspAl : isAligned .W32 sp0 = true)
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ sp0.toNat + 0x140 ≤ 0x1000 ∧
      0x0d30 ≤ sp0.toNat)
    (hpc1 : ks₁.pc = pcAt 0#32 0x302)
    (hdm1 : ks₁.data.dmem =⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
      (feMulFrameAt sp0 oldRa oldOut oldA ⋆ Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
        slots9At sp0 S ⋆ R))
    (hsp1 : ks₁.data.regs.get .sp = sp0) (ht0_1 : ks₁.data.regs.get .t0 = 2#32)
    (ha0_1 : ks₁.data.regs.get .a0 = slotPtr sp0 dst)
    (ha1_1 : ks₁.data.regs.get .a1 = slotPtr sp0 s1)
    (ha2_1 : ks₁.data.regs.get .a2 = slotPtr sp0 s2)
    (hfif1 : sh₁.fifos = sh₀.fifos)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let dL : LeakTrace 32 :=
      [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
       .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch true, .fetch 0x31c#32 2, .jump] ++
      feAddBodyLeak 0x944#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
      [.fetch (0x944#32 + 194#32) 2, .jump] ++
      lazyFoldAddLeak 0x88c#32 (slotPtr sp0 dst) 0x31e#32 ++ [.fetch 0x31e#32 2, .jump]
    EcdhRun c₁ sh₁ ks₁ (fetchPcsOfLeak dL) (obsTraceOfLeak dL) fun ks₂ sh₂ =>
      ks₂.pc = pcAt 0#32 0x2dc ∧ ks₂.data.regs.get .sp = sp0 ∧
      (sh₂.fifos.get 0).entries = [] ∧ (sh₂.fifos.get 1).entries = [] ∧
      sh₂.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₂.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (S' : Fin 9 → Fe8) (nRa nOut nA : BitVec 32),
        (∀ i : Fin 9, (S' i).val % p256 =
          (evalBc9OpMont (.add dst s1 s2) (fun j => (S j).val) i) % p256) ∧
        (ks₂.data.dmem =⋆ feMulFrameAt sp0 nRa nOut nA ⋆
          Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ slots9At sp0 S' ⋆ R) := by
  dsimp only
  let dL : LeakTrace 32 :=
    [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
     .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch true, .fetch 0x31c#32 2, .jump] ++
    feAddBodyLeak 0x944#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
    [.fetch (0x944#32 + 194#32) 2, .jump] ++
    lazyFoldAddLeak 0x88c#32 (slotPtr sp0 dst) 0x31e#32 ++ [.fetch 0x31e#32 2, .jump]
  obtain ⟨Rest, hExt, hUpd⟩ := slots9At_extract (sp0 := sp0) (S := S) dst
  have hEvAdd : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x2dc ∧ st.ms.data.regs.get .sp = sp0 ∧
        ∃ out : Fe8, out.val % p256 = ((S s1).val + (S s2).val) % p256 ∧
          (st.ms.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
            Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
            Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
            slots9At sp0 (fun i => if i = dst then out else S i) ⋆ R)) ∧
        st.leak = [] ++ dL) ⟨ks₁, []⟩ := by
    rcases ks₁ with ⟨d1, pc1⟩; dsimp only at hpc1 hdm1 hsp1 ht0_1 ha0_1 ha1_1 ha2_1; subst hpc1
    refine reloc_beq_step (off := 0x302) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 22)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun h => by rw [ht0_1, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0_1, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0_1, RegFile.get_x0] at h; cases h) ?_
    dsimp only; rw [ht0_1, RegFile.get_x0]
    simp only [show (2#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .t0 .t0 (.int64 (-1)))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have ht0a : (evalAluOps d1.regs [(2, .ADDI .t0 .t0 (.int64 (-1)))]).get .t0 = 1#32 := by
      dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), ht0_1]; decide
    refine reloc_beq_step (off := 0x308) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 14)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun h => by rw [ht0a, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0a, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0a, RegFile.get_x0] at h; cases h) ?_
    dsimp only; rw [ht0a, RegFile.get_x0]
    simp only [show (1#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .t0 .t0 (.int64 (-1)))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have ht0b : (evalAluOps (evalAluOps d1.regs [(2, .ADDI .t0 .t0 (.int64 (-1)))])
        [(2, .ADDI .t0 .t0 (.int64 (-1)))]).get .t0 = 0#32 := by
      dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide), ht0_1]; decide
    refine reloc_beq_step (off := 0x30e) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 14)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only; rw [ht0b, RegFile.get_x0]; simp only [beq_self_eq_true, ↓reduceIte]
    have hpc31c : pcAt 0#32 (((0x30e : Nat) : Int) + (14 : Int64).toInt).toNat =
        pcAt 0#32 0x31c := by unfold pcAt; decide
    rw [hpc31c]
    refine reloc_jal_step (off := 0x31c) (sz := 2) (rd := .ra) (delta := 1576)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    have hpc944 : pcAt 0#32 (((0x31c : Nat) : Int) + (1576 : Int64).toInt).toNat =
        pcAt 0x944#32 0 := by unfold pcAt; decide
    rw [hpc944]
    have hmem1' : d1.dmem =⋆ fe8At (slotPtr sp0 dst) (S dst) ⋆
        (Rest ⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
          Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ R) :=
      bc_mem_to_addsub hdm1 hExt
    have hrS : ∀ i : Fin 9, Fe8Readable d1.dmem (slotPtr sp0 i) (S i) := fun i =>
      slots9At_readable (bc_mem_read_addsub hdm1) i
    refine eventually_trans _ _ _ _ (ecdh_feAdd_spec
      (slotPtr_aligned hspAl dst) (slotPtr_aligned hspAl s1) (slotPtr_aligned hspAl s2)
      (by dsimp only [evalAluOps, evalAluOp32]; simp only [RegFile.get_set_of_ne, ne_eq,
            reduceCtorEq, not_false_eq_true, ha0_1])
      (by dsimp only [evalAluOps, evalAluOp32]; simp only [RegFile.get_set_of_ne, ne_eq,
            reduceCtorEq, not_false_eq_true, ha1_1])
      (by dsimp only [evalAluOps, evalAluOp32]; simp only [RegFile.get_set_of_ne, ne_eq,
            reduceCtorEq, not_false_eq_true, ha2_1])
      (hrS s1) (hrS s2) hmem1') fun st2 ⟨hp2, _, hsp2, _, ⟨out, _, _, houtM, hdm2⟩, hlk2⟩ => ?_
    rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
    dsimp only at hp2 hsp2 hdm2 hlk2
    have hpc31e : pc2 = pcAt 0#32 0x31e := by
      rw [hp2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
    subst hpc31e
    refine reloc_jal_step (off := 0x31e) (sz := 2) (rd := .x0) (delta := -66)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    rw [RegFile.set_x0]
    refine .done _ ⟨⟨by dsimp only [pcAt]; decide, ?_, out, houtM, ?_⟩, ?_⟩
    · rw [hsp2]; dsimp only [evalAluOps, evalAluOp32]
      simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1]
    · exact bc_mem_from_addsub hdm2 (hUpd out)
    · rw [hlk2, RegFile.get_set_same _ (by decide)]
      dsimp only [dL, aluBlockLeak, blockByteSize]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
  have hOkAdd : EcdhPureLeakOk dL := by
    unfold dL
    refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h))
        (ecdhPureLeakOk_feAddBody _ _))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_lazyFoldAdd (slotPtr_in_range ⟨hspRng.2.2, hspRng.2.1⟩ dst)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
  refine (EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x2dc ∧ ms.data.regs.get .sp = sp0 ∧
      ∃ out : Fe8, out.val % p256 = ((S s1).val + (S s2).val) % p256 ∧
        (ms.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
          Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
          slots9At sp0 (fun i => if i = dst then out else S i) ⋆ R))
    hrel1 hdom1 him1
    (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x302#32) hrel1 hpc1]; decide))
    hEvAdd hOkAdd (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))).conseq
    fun ks2 sh2 ⟨⟨hp2, hsp2, out, houtM, hdm2⟩, hff2⟩ => ?_
  refine ⟨hp2, hsp2, by rw [hff2, hfif1, hf0], by rw [hff2, hfif1, hf1],
    by rw [hff2, hfif1], by rw [hff2, hfif1],
    fun i => if i = dst then out else S i, oldRa, oldOut, oldA, ?_, hdm2⟩
  intro i
  dsimp only [evalBc9OpMont, fpAdd]
  split
  · rw [houtM, Nat.mod_mod]
  · rfl

private theorem bcOp_exec_sub {c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState} {ks₁ : MachineState 32}
    {sp0 ptr savedRa oldRa oldOut oldA : BitVec 32} {dst s1 s2 : Fin 9} {S : Fin 9 → Fe8}
    {R : Mem 32 → Prop}
    (hrel1 : BioKrakenRelScratch 0 ecdhImg 0#32 c₁ sh₁ ks₁)
    (hdom1 : EcdhDmemDom ks₁.data.dmem) (him1 : EcdhImemLoaded sh₁.imems)
    (hspAl : isAligned .W32 sp0 = true)
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ sp0.toNat + 0x140 ≤ 0x1000 ∧
      0x0d30 ≤ sp0.toNat)
    (hpc1 : ks₁.pc = pcAt 0#32 0x302)
    (hdm1 : ks₁.data.dmem =⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
      (feMulFrameAt sp0 oldRa oldOut oldA ⋆ Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
        slots9At sp0 S ⋆ R))
    (hsp1 : ks₁.data.regs.get .sp = sp0) (ht0_1 : ks₁.data.regs.get .t0 = 3#32)
    (ha0_1 : ks₁.data.regs.get .a0 = slotPtr sp0 dst)
    (ha1_1 : ks₁.data.regs.get .a1 = slotPtr sp0 s1)
    (ha2_1 : ks₁.data.regs.get .a2 = slotPtr sp0 s2)
    (hfif1 : sh₁.fifos = sh₀.fifos)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let dL : LeakTrace 32 :=
      [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
       .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch false, .fetch 0x312#32 2, .jump] ++
      feSubBodyLeak 0xa08#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
      [.fetch (0xa08#32 + 190#32) 2, .jump] ++
      lazyFoldSubLeak 0x8e8#32 (slotPtr sp0 dst) 0x314#32 ++ [.fetch 0x314#32 2, .jump]
    EcdhRun c₁ sh₁ ks₁ (fetchPcsOfLeak dL) (obsTraceOfLeak dL) fun ks₂ sh₂ =>
      ks₂.pc = pcAt 0#32 0x2dc ∧ ks₂.data.regs.get .sp = sp0 ∧
      (sh₂.fifos.get 0).entries = [] ∧ (sh₂.fifos.get 1).entries = [] ∧
      sh₂.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₂.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (S' : Fin 9 → Fe8) (nRa nOut nA : BitVec 32),
        (∀ i : Fin 9, (S' i).val % p256 =
          (evalBc9OpMont (.sub dst s1 s2) (fun j => (S j).val) i) % p256) ∧
        (ks₂.data.dmem =⋆ feMulFrameAt sp0 nRa nOut nA ⋆
          Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ slots9At sp0 S' ⋆ R) := by
  dsimp only
  let dL : LeakTrace 32 :=
    [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
     .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch false, .fetch 0x312#32 2, .jump] ++
    feSubBodyLeak 0xa08#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
    [.fetch (0xa08#32 + 190#32) 2, .jump] ++
    lazyFoldSubLeak 0x8e8#32 (slotPtr sp0 dst) 0x314#32 ++ [.fetch 0x314#32 2, .jump]
  obtain ⟨Rest, hExt, hUpd⟩ := slots9At_extract (sp0 := sp0) (S := S) dst
  have hEvSub : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x2dc ∧ st.ms.data.regs.get .sp = sp0 ∧
        ∃ out : Fe8, (out.val : Int) % p256 = ((S s1).val - (S s2).val) % p256 ∧
          (st.ms.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
            Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
            Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
            slots9At sp0 (fun i => if i = dst then out else S i) ⋆ R)) ∧
        st.leak = [] ++ dL) ⟨ks₁, []⟩ := by
    rcases ks₁ with ⟨d1, pc1⟩; dsimp only at hpc1 hdm1 hsp1 ht0_1 ha0_1 ha1_1 ha2_1; subst hpc1
    refine reloc_beq_step (off := 0x302) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 22)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun h => by rw [ht0_1, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0_1, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0_1, RegFile.get_x0] at h; cases h) ?_
    dsimp only; rw [ht0_1, RegFile.get_x0]
    simp only [show (3#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .t0 .t0 (.int64 (-1)))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have ht0a : (evalAluOps d1.regs [(2, .ADDI .t0 .t0 (.int64 (-1)))]).get .t0 = 2#32 := by
      dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), ht0_1]; decide
    refine reloc_beq_step (off := 0x308) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 14)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun h => by rw [ht0a, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0a, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0a, RegFile.get_x0] at h; cases h) ?_
    dsimp only; rw [ht0a, RegFile.get_x0]
    simp only [show (2#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .t0 .t0 (.int64 (-1)))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have ht0b : (evalAluOps (evalAluOps d1.regs [(2, .ADDI .t0 .t0 (.int64 (-1)))])
        [(2, .ADDI .t0 .t0 (.int64 (-1)))]).get .t0 = 1#32 := by
      dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide), ht0_1]; decide
    refine reloc_beq_step (off := 0x30e) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 14)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun h => by rw [ht0b, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0b, RegFile.get_x0] at h; cases h)
      (fun h => by rw [ht0b, RegFile.get_x0] at h; cases h) ?_
    dsimp only; rw [ht0b, RegFile.get_x0]
    simp only [show (1#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine reloc_jal_step (off := 0x312) (sz := 2) (rd := .ra) (delta := 1782)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    have hpcA08 : pcAt 0#32 (((0x312 : Nat) : Int) + (1782 : Int64).toInt).toNat =
        pcAt 0xa08#32 0 := by unfold pcAt; decide
    rw [hpcA08]
    have hmem1' : d1.dmem =⋆ fe8At (slotPtr sp0 dst) (S dst) ⋆
        (Rest ⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
          Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ R) :=
      bc_mem_to_addsub hdm1 hExt
    have hrS : ∀ i : Fin 9, Fe8Readable d1.dmem (slotPtr sp0 i) (S i) := fun i =>
      slots9At_readable (bc_mem_read_addsub hdm1) i
    refine eventually_trans _ _ _ _ (ecdh_feSub_spec
      (slotPtr_aligned hspAl dst) (slotPtr_aligned hspAl s1) (slotPtr_aligned hspAl s2)
      (by dsimp only [evalAluOps, evalAluOp32]; simp only [RegFile.get_set_of_ne, ne_eq,
            reduceCtorEq, not_false_eq_true, ha0_1])
      (by dsimp only [evalAluOps, evalAluOp32]; simp only [RegFile.get_set_of_ne, ne_eq,
            reduceCtorEq, not_false_eq_true, ha1_1])
      (by dsimp only [evalAluOps, evalAluOp32]; simp only [RegFile.get_set_of_ne, ne_eq,
            reduceCtorEq, not_false_eq_true, ha2_1])
      (hrS s1) (hrS s2) hmem1') fun st2 ⟨hp2, _, hsp2, _, ⟨out, _, _, houtM, hdm2⟩, hlk2⟩ => ?_
    rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
    dsimp only at hp2 hsp2 hdm2 hlk2
    have hpc314 : pc2 = pcAt 0#32 0x314 := by
      rw [hp2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
    subst hpc314
    refine reloc_jal_step (off := 0x314) (sz := 2) (rd := .x0) (delta := -56)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    rw [RegFile.set_x0]
    refine .done _ ⟨⟨by dsimp only [pcAt]; decide, ?_, out, houtM, ?_⟩, ?_⟩
    · rw [hsp2]; dsimp only [evalAluOps, evalAluOp32]
      simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1]
    · exact bc_mem_from_addsub hdm2 (hUpd out)
    · rw [hlk2, RegFile.get_set_same _ (by decide)]
      dsimp only [dL, aluBlockLeak, blockByteSize]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
  have hOkSub : EcdhPureLeakOk dL := by
    unfold dL
    refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h))
        (ecdhPureLeakOk_feSubBody _ _))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_lazyFoldSub (slotPtr_in_range ⟨hspRng.2.2, hspRng.2.1⟩ dst)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
  refine (EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x2dc ∧ ms.data.regs.get .sp = sp0 ∧
      ∃ out : Fe8, (out.val : Int) % p256 = ((S s1).val - (S s2).val) % p256 ∧
        (ms.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
          Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
          slots9At sp0 (fun i => if i = dst then out else S i) ⋆ R))
    hrel1 hdom1 him1
    (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x302#32) hrel1 hpc1]; decide))
    hEvSub hOkSub (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))).conseq
    fun ks2 sh2 ⟨⟨hp2, hsp2, out, houtM, hdm2⟩, hff2⟩ => ?_
  refine ⟨hp2, hsp2, by rw [hff2, hfif1, hf0], by rw [hff2, hfif1, hf1],
    by rw [hff2, hfif1], by rw [hff2, hfif1],
    fun i => if i = dst then out else S i, oldRa, oldOut, oldA, ?_, hdm2⟩
  intro i
  dsimp only [evalBc9OpMont]
  split
  · exact nat_mod_eq_fpSub_of_int_mod houtM
  · rfl

theorem bcOp_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp0 ptr savedRa oldRa oldOut oldA : BitVec 32} {op : Bc9Op} {S : Fin 9 → Fe8}
    {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x2dc)
    (hspAl : isAligned .W32 sp0 = true)
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ sp0.toNat + 0x140 ≤ 0x1000 ∧
      0x0d30 ≤ sp0.toNat)
    (hptrAl : isAligned .W16 ptr = true)
    (hsp : ks₀.data.regs.get .sp = sp0)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
      Eq ((UInt32.ofBitVec ptr).At sp0) ⋆ Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
      slots9At sp0 S ⋆ R)
    (hhw : ∃ Rhw, ks₀.data.dmem =⋆ Eq ((UInt16.ofBitVec op.encode).At ptr) ⋆ Rhw)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := bcOpPcsObs sp0 ptr op
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x2dc ∧ ks₁.data.regs.get .sp = sp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (S' : Fin 9 → Fe8) (nRa nOut nA : BitVec 32),
        (∀ i : Fin 9, (S' i).val % p256 = (evalBc9OpMont op (fun j => (S j).val) i) % p256) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt sp0 nRa nOut nA ⋆
          Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ slots9At sp0 S' ⋆ R) := by
  rcases hhw with ⟨Rhw, hmemHw⟩
  have hsp16Rng := sp_sub16_rng hspRng
  have hEvHead := bcOp_head_pure (sp0 := sp0) (ptr := ptr) (op := op) (d := ks₀.data)
    (Rhw := Rhw)
    (Rsp := feMulFrameAt sp0 oldRa oldOut oldA ⋆ Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
      slots9At sp0 S ⋆ R)
    (tr := []) hspAl hptrAl hsp (bc_mem_init hmem) hmemHw
  have hRunHead := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x302 ∧
      (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
        (feMulFrameAt sp0 oldRa oldOut oldA ⋆ Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
          slots9At sp0 S ⋆ R)) ∧
      ms.data.regs.get .sp = sp0 ∧
      (match op with
       | .mul dst s1 s2 =>
         ms.data.regs.get .t0 = 0#32 ∧ ms.data.regs.get .a0 = slotPtr sp0 dst ∧
         ms.data.regs.get .a1 = slotPtr sp0 s1 ∧ ms.data.regs.get .a2 = slotPtr sp0 s2
       | .sqr dst s1 =>
         ms.data.regs.get .t0 = 1#32 ∧ ms.data.regs.get .a0 = slotPtr sp0 dst ∧
         ms.data.regs.get .a1 = slotPtr sp0 s1
       | .add dst s1 s2 =>
         ms.data.regs.get .t0 = 2#32 ∧ ms.data.regs.get .a0 = slotPtr sp0 dst ∧
         ms.data.regs.get .a1 = slotPtr sp0 s1 ∧ ms.data.regs.get .a2 = slotPtr sp0 s2
       | .sub dst s1 s2 =>
         ms.data.regs.get .t0 = 3#32 ∧ ms.data.regs.get .a0 = slotPtr sp0 dst ∧
         ms.data.regs.get .a1 = slotPtr sp0 s1 ∧ ms.data.regs.get .a2 = slotPtr sp0 s2))
    hrel₀ hdom₀ him₀
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x2dc#32) hrel₀ hpc]; decide))
    (by
      rcases ks₀ with ⟨d0, pc0⟩; dsimp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ hEvHead fun st ⟨h1, h2, h3, h4, h5⟩ => by
        cases op <;> exact .done _ ⟨⟨h1, h2, h3, h4⟩, h5⟩)
    (ecdhPureLeakOk_bcOpHead ⟨hspRng.2.2, by omega⟩)
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  cases op with
  | mul dst s1 s2 =>
    dsimp only [bcOpPcsObs]
    simp only [List.append_assoc]
    refine hRunHead.trans fun c1 sh1 ks1 hrel1 hdom1 him1
        ⟨⟨hpc1, hdm1, hsp1, ht0_1, ha0_1, ha1_1, ha2_1⟩, hfif1⟩ => ?_
    let dL : LeakTrace 32 := [.fetch 0x302#32 4, .branch true, .fetch 0x318#32 2, .jump]
    have hEvD : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x3c2 ∧ st.ms.data.dmem = ks1.data.dmem ∧
          st.ms.data.regs = ks1.data.regs.set .ra 0x31a#32) ∧ st.leak = [] ++ dL) ⟨ks1, []⟩ := by
      rcases ks1 with ⟨d1, pc1⟩; dsimp only at hpc1 ht0_1; subst hpc1
      refine reloc_beq_step (off := 0x302) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 22)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only
      rw [ht0_1, RegFile.get_x0]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hpc318 : pcAt 0#32 (((0x302 : Nat) : Int) + (22 : Int64).toInt).toNat =
        pcAt 0#32 0x318 := by
        unfold pcAt; decide
      rw [hpc318]
      refine reloc_jal_step (off := 0x318) (sz := 2) (rd := .ra) (delta := 170)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by decide) (by decide) (by decide) ?_
      refine .done _ ⟨⟨by dsimp only [pcAt]; decide, rfl, by congr 1⟩, by dsimp only [dL]; rfl⟩
    have hOkD : EcdhPureLeakOk dL :=
      ecdhPureLeakOk_of_noStore (by dsimp only [dL, fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp [dL] at h)
    have hRunD := EcdhRun.of_pure
      (P := fun ms => ms.pc = pcAt 0#32 0x3c2 ∧ ms.data.dmem = ks1.data.dmem ∧
        ms.data.regs = ks1.data.regs.set .ra 0x31a#32)
      hrel1 hdom1 him1
        (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x302#32) hrel1 hpc1]; decide))
      hEvD hOkD (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
    refine hRunD.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨⟨hpc2, hdm2, hrf2⟩, hfif2⟩ => ?_
    obtain ⟨Rest, hExt, hUpd⟩ := slots9At_extract (sp0 := sp0) (S := S) dst
    have hmem2 : ks2.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
        fe8At (slotPtr sp0 dst) (S dst) ⋆
        (Rest ⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ R) :=
      bc_mem_to_mul (hdm2.symm ▸ hdm1) hExt
    have hread : ∀ (i : Fin 9) (F : Mem 32 → Prop) (dm : Mem 32),
        (dm =⋆ F ⋆ (fe8At (slotPtr sp0 dst) (S dst) ⋆
          (Rest ⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
            Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ R))) →
        Fe8Readable dm (slotPtr sp0 i) (S i) := fun i F dm h =>
      slots9At_readable (bc_mem_read_mul h fun dm' G hg => by
        have h2 := hUpd (S dst) dm' G hg; rwa [fn_upd_same dst] at h2) i
    have hra2 : ks2.data.regs.get .ra = 0x31a#32 := by
      rw [hrf2, RegFile.get_set_same _ (by decide)]
    have hMul := ecdh_feMul_exec (sp0 := sp0) (oldRa := oldRa) (oldOut := oldOut) (oldA := oldA)
      (outPtr := slotPtr sp0 dst) (aPtr := slotPtr sp0 s1) (bPtr := slotPtr sp0 s2)
      (a := S s1) (b := S s2) (old := S dst)
      (R := Rest ⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
        Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ R)
      hrel2 hdom2 him2 hpc2 hspAl hsp16Rng (slotPtr_aligned hspAl dst)
      (slotPtr_in_range ⟨hspRng.2.2, hspRng.2.1⟩ dst)
      (slotPtr_aligned hspAl s1) (slotPtr_aligned hspAl s2)
      (isValidEcdhPc_of_fast (by rw [hra2]; decide))
      (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), hsp1])
      (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), ha0_1])
      (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), ha1_1])
      (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), ha2_1])
      hmem2 (hread s1) (hread s2) (by rw [hfif2, hfif1, hf0]) (by rw [hfif2, hfif1, hf1])
    rw [hra2] at hMul
    refine hMul.trans fun c3 sh3 ks3 hrel3 hdom3 him3
        ⟨hpc3, hsp3, _, _, hf03, hf13, hf23, hf33, out, houtM, hdm3⟩ => ?_
    let tl : LeakTrace 32 := [.fetch 0x31a#32 2, .jump]
    have hEvJ : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x2dc ∧ st.ms.data = ks3.data) ∧ st.leak = [] ++ tl)
        ⟨ks3, []⟩ := by
      rcases ks3 with ⟨d3, pc3⟩; dsimp only at hpc3
      have hp : pc3 = pcAt 0#32 0x31a := by rw [hpc3]; unfold pcAt; decide
      subst hp
      refine reloc_jal_step (off := 0x31a) (sz := 2) (rd := .x0) (delta := -62)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by decide) (by decide) (by decide) ?_
      rw [RegFile.set_x0]
      exact .done _ ⟨⟨by dsimp only [pcAt]; decide, rfl⟩, by dsimp only [tl]; rfl⟩
    have hOkJ : EcdhPureLeakOk tl :=
      ecdhPureLeakOk_of_noStore (by dsimp only [tl, fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp [tl] at h)
    refine (EcdhRun.of_pure
      (P := fun ms => ms.pc = pcAt 0#32 0x2dc ∧ ms.data = ks3.data)
      hrel3 hdom3 him3 (isValidEcdhPc_of_fast (by
        rw [EcdhRun.pc_eq_of_rel (pc :=
          0x31a#32) hrel3 (by rw [hpc3]; unfold pcAt; decide)]; decide))
      hEvJ hOkJ (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))).conseq
      fun ks4 sh4 ⟨⟨hp4, hd4⟩, hff4⟩ => ?_
    refine ⟨hp4, by rw [hd4, hsp3], by rw [hff4, hf03], by rw [hff4, hf13],
      by rw [hff4, hf23, hfif2, hfif1], by rw [hff4, hf33, hfif2, hfif1],
      fun i => if i = dst then out else S i, 0x31a#32, slotPtr sp0 dst, slotPtr sp0 s1, ?_, ?_⟩
    · intro i
      dsimp only [evalBc9OpMont]
      split
      · rw [houtM, Nat.mod_eq_of_lt (montMul_lt _ _)]
      · rfl
    · exact bc_mem_from_mul (by rw [hd4]; exact hdm3) (hUpd out)
  | sqr dst s1 =>
    dsimp only [bcOpPcsObs]
    simp only [List.append_assoc]
    refine hRunHead.trans fun c1 sh1 ks1 hrel1 hdom1 him1
        ⟨⟨hpc1, hdm1, hsp1, ht0_1, ha0_1, ha1_1⟩, hfif1⟩ => ?_
    let dL : LeakTrace 32 :=
      [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch true,
       .fetch 0x316#32 2, .fetch 0x318#32 2, .jump]
    have hEvD : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x3c2 ∧ st.ms.data.dmem = ks1.data.dmem ∧
          st.ms.data.regs =
            ((ks1.data.regs.set .t0 0#32).set .a2 (slotPtr sp0 s1)).set .ra 0x31a#32) ∧
          st.leak = [] ++ dL) ⟨ks1, []⟩ := by
      rcases ks1 with ⟨d1, pc1⟩; dsimp only at hpc1 ht0_1 ha1_1; subst hpc1
      refine reloc_beq_step (off := 0x302) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 22)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun h => by rw [ht0_1, RegFile.get_x0] at h; cases h)
        (fun h => by rw [ht0_1, RegFile.get_x0] at h; cases h)
        (fun h => by rw [ht0_1, RegFile.get_x0] at h; cases h) ?_
      dsimp only
      rw [ht0_1, RegFile.get_x0]
      simp only [show (1#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
      refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .t0 .t0 (.int64 (-1)))]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      have ht0z : (evalAluOps d1.regs [(2, .ADDI .t0 .t0 (.int64 (-1)))]).get .t0 = 0#32 := by
        dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), ht0_1]; decide
      refine reloc_beq_step (off := 0x308) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 14)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only
      rw [ht0z, RegFile.get_x0]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hpc316 : pcAt 0#32 (((0x308 : Nat) : Int) + (14 : Int64).toInt).toNat =
        pcAt 0#32 0x316 := by
        unfold pcAt; decide
      rw [hpc316]
      refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .a2 .x0 .a1)]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      refine reloc_jal_step (off := 0x318) (sz := 2) (rd := .ra) (delta := 170)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by decide) (by decide) (by decide) ?_
      refine .done _ ⟨⟨by dsimp only [pcAt]; decide, rfl, ?_⟩, ?_⟩
      · dsimp only [evalAluOps, evalAluOp32]
        rw [ht0_1, RegFile.get_x0, RegFile.get_set_of_ne _ (by decide), ha1_1, BitVec.zero_add]
        have h1m1 : (1#32 : BitVec 32) + BitVec.setWidth 32 (-1 : Int64).toBitVec = 0#32 := by
          decide
        rw [h1m1]
        congr 1
      · dsimp only [dL, aluBlockLeak, blockByteSize]
        simp only [List.cons_append, List.nil_append, BitVec.zero_add]
    have hOkD : EcdhPureLeakOk dL :=
      ecdhPureLeakOk_of_noStore (by dsimp only [dL, fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp [dL] at h)
    have hRunD := EcdhRun.of_pure
      (P := fun ms => ms.pc = pcAt 0#32 0x3c2 ∧ ms.data.dmem = ks1.data.dmem ∧
        ms.data.regs = ((ks1.data.regs.set .t0 0#32).set .a2 (slotPtr sp0 s1)).set .ra 0x31a#32)
      hrel1 hdom1 him1
        (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x302#32) hrel1 hpc1]; decide))
      hEvD hOkD (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
    refine hRunD.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨⟨hpc2, hdm2, hrf2⟩, hfif2⟩ => ?_
    obtain ⟨Rest, hExt, hUpd⟩ := slots9At_extract (sp0 := sp0) (S := S) dst
    have hmem2 : ks2.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
        fe8At (slotPtr sp0 dst) (S dst) ⋆
        (Rest ⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ R) :=
      bc_mem_to_mul (hdm2.symm ▸ hdm1) hExt
    have hread : ∀ (F : Mem 32 → Prop) (dm : Mem 32),
        (dm =⋆ F ⋆ (fe8At (slotPtr sp0 dst) (S dst) ⋆
          (Rest ⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
            Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ R))) →
        Fe8Readable dm (slotPtr sp0 s1) (S s1) := fun F dm h =>
      slots9At_readable (bc_mem_read_mul h fun dm' G hg => by
        have h2 := hUpd (S dst) dm' G hg; rwa [fn_upd_same dst] at h2) s1
    have hra2 : ks2.data.regs.get .ra = 0x31a#32 := by
      rw [hrf2, RegFile.get_set_same _ (by decide)]
    have hMul := ecdh_feMul_exec (sp0 := sp0) (oldRa := oldRa) (oldOut := oldOut) (oldA := oldA)
      (outPtr := slotPtr sp0 dst) (aPtr := slotPtr sp0 s1) (bPtr := slotPtr sp0 s1)
      (a := S s1) (b := S s1) (old := S dst)
      (R := Rest ⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
        Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ R)
      hrel2 hdom2 him2 hpc2 hspAl hsp16Rng (slotPtr_aligned hspAl dst)
      (slotPtr_in_range ⟨hspRng.2.2, hspRng.2.1⟩ dst)
      (slotPtr_aligned hspAl s1) (slotPtr_aligned hspAl s1)
      (isValidEcdhPc_of_fast (by rw [hra2]; decide))
      (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hsp1])
      (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), ha0_1])
      (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), ha1_1])
      (by rw [hrf2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      hmem2 hread hread (by rw [hfif2, hfif1, hf0]) (by rw [hfif2, hfif1, hf1])
    rw [hra2] at hMul
    refine hMul.trans fun c3 sh3 ks3 hrel3 hdom3 him3
        ⟨hpc3, hsp3, _, _, hf03, hf13, hf23, hf33, out, houtM, hdm3⟩ => ?_
    let tl : LeakTrace 32 := [.fetch 0x31a#32 2, .jump]
    have hEvJ : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x2dc ∧ st.ms.data = ks3.data) ∧ st.leak = [] ++ tl)
        ⟨ks3, []⟩ := by
      rcases ks3 with ⟨d3, pc3⟩; dsimp only at hpc3
      have hp : pc3 = pcAt 0#32 0x31a := by rw [hpc3]; unfold pcAt; decide
      subst hp
      refine reloc_jal_step (off := 0x31a) (sz := 2) (rd := .x0) (delta := -62)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by decide) (by decide) (by decide) ?_
      rw [RegFile.set_x0]
      exact .done _ ⟨⟨by dsimp only [pcAt]; decide, rfl⟩, by dsimp only [tl]; rfl⟩
    have hOkJ : EcdhPureLeakOk tl :=
      ecdhPureLeakOk_of_noStore (by dsimp only [tl, fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp [tl] at h)
    refine (EcdhRun.of_pure
      (P := fun ms => ms.pc = pcAt 0#32 0x2dc ∧ ms.data = ks3.data)
      hrel3 hdom3 him3 (isValidEcdhPc_of_fast (by
        rw [EcdhRun.pc_eq_of_rel (pc :=
          0x31a#32) hrel3 (by rw [hpc3]; unfold pcAt; decide)]; decide))
      hEvJ hOkJ (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))).conseq
      fun ks4 sh4 ⟨⟨hp4, hd4⟩, hff4⟩ => ?_
    refine ⟨hp4, by rw [hd4, hsp3], by rw [hff4, hf03], by rw [hff4, hf13],
      by rw [hff4, hf23, hfif2, hfif1], by rw [hff4, hf33, hfif2, hfif1],
      fun i => if i = dst then out else S i, 0x31a#32, slotPtr sp0 dst, slotPtr sp0 s1, ?_, ?_⟩
    · intro i
      dsimp only [evalBc9OpMont]
      split
      · rw [houtM, Nat.mod_eq_of_lt (montMul_lt _ _)]
      · rfl
    · exact bc_mem_from_mul (by rw [hd4]; exact hdm3) (hUpd out)
  | add dst s1 s2 =>
    dsimp only [bcOpPcsObs]
    let dL : LeakTrace 32 :=
      [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
       .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch true, .fetch 0x31c#32 2, .jump] ++
      feAddBodyLeak 0x944#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
      [.fetch (0x944#32 + 194#32) 2, .jump] ++
      lazyFoldAddLeak 0x88c#32 (slotPtr sp0 dst) 0x31e#32 ++ [.fetch 0x31e#32 2, .jump]
    have hPcs : fetchPcsOfLeak (bcOpHeadLeak sp0 ptr ++ dL) =
        fetchPcsOfLeak (bcOpHeadLeak sp0 ptr) ++ fetchPcsOfLeak dL := fetchPcsOfLeak_append _ _
    have hObs : obsTraceOfLeak (bcOpHeadLeak sp0 ptr ++ dL) =
        obsTraceOfLeak (bcOpHeadLeak sp0 ptr) ++ obsTraceOfLeak dL :=
      obsTraceOfLeak_bcOpHead_append sp0 ptr 0x302#32 4 _
    have hEqL : bcOpHeadLeak sp0 ptr ++ dL =
        bcOpHeadLeak sp0 ptr ++
        [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
         .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch true, .fetch 0x31c#32 2, .jump] ++
        feAddBodyLeak 0x944#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
        [.fetch (0x944#32 + 194#32) 2, .jump] ++
        lazyFoldAddLeak 0x88c#32 (slotPtr sp0 dst) 0x31e#32 ++ [.fetch 0x31e#32 2, .jump] := by
      dsimp only [dL]; simp only [List.append_assoc]
    rw [← hEqL, hPcs, hObs]
    exact hRunHead.trans fun _ _ _ hrel1 hdom1 him1
        ⟨⟨hpc1, hdm1, hsp1, ht0_1, ha0_1, ha1_1, ha2_1⟩, hfif1⟩ =>
      bcOp_exec_add hrel1 hdom1 him1 hspAl hspRng hpc1 hdm1 hsp1 ht0_1 ha0_1 ha1_1 ha2_1
        hfif1 hf0 hf1
  | sub dst s1 s2 =>
    dsimp only [bcOpPcsObs]
    let dL : LeakTrace 32 :=
      [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
       .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch false, .fetch 0x312#32 2, .jump] ++
      feSubBodyLeak 0xa08#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
      [.fetch (0xa08#32 + 190#32) 2, .jump] ++
      lazyFoldSubLeak 0x8e8#32 (slotPtr sp0 dst) 0x314#32 ++ [.fetch 0x314#32 2, .jump]
    have hPcs : fetchPcsOfLeak (bcOpHeadLeak sp0 ptr ++ dL) =
        fetchPcsOfLeak (bcOpHeadLeak sp0 ptr) ++ fetchPcsOfLeak dL := fetchPcsOfLeak_append _ _
    have hObs : obsTraceOfLeak (bcOpHeadLeak sp0 ptr ++ dL) =
        obsTraceOfLeak (bcOpHeadLeak sp0 ptr) ++ obsTraceOfLeak dL :=
      obsTraceOfLeak_bcOpHead_append sp0 ptr 0x302#32 4 _
    have hEqL : bcOpHeadLeak sp0 ptr ++ dL =
        bcOpHeadLeak sp0 ptr ++
        [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
         .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch false, .fetch 0x312#32 2, .jump] ++
        feSubBodyLeak 0xa08#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
        [.fetch (0xa08#32 + 190#32) 2, .jump] ++
        lazyFoldSubLeak 0x8e8#32 (slotPtr sp0 dst) 0x314#32 ++ [.fetch 0x314#32 2, .jump] := by
      dsimp only [dL]; simp only [List.append_assoc]
    rw [← hEqL, hPcs, hObs]
    exact hRunHead.trans fun _ _ _ hrel1 hdom1 him1
        ⟨⟨hpc1, hdm1, hsp1, ht0_1, ha0_1, ha1_1, ha2_1⟩, hfif1⟩ =>
      bcOp_exec_sub hrel1 hdom1 him1 hspAl hspRng hpc1 hdm1 hsp1 ht0_1 ha0_1 ha1_1 ha2_1
        hfif1 hf0 hf1


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
