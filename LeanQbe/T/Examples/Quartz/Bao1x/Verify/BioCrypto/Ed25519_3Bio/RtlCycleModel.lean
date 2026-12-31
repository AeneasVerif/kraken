/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnExecCt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Pure RV32IMC Instruction-Class & Prefetch-Aware PicoRV32 Cycle Model -/

inductive PicoCycleClass where
  | alu
  | load
  | store
  | mul
  | jal
  | jalr
  | branch
  deriving DecidableEq, Repr

def fetchHalfAt (img : BioCryptoImage) (pc : W32) : BitVec 16 :=
  img.textHalfwords.getD (pc.toNat / 2) 0#16

def classifyRv32imcAt (img : BioCryptoImage) (pc : W32) : Nat × PicoCycleClass :=
  let lo := fetchHalfAt img pc
  if lo &&& 3#16 == 3#16 then
    let hi := fetchHalfAt img (pc + 2#32)
    let w : W32 := hi ++ lo
    let opc := w &&& 0x7f#32
    let f7 := w.extractLsb' 25 7
    let cls : PicoCycleClass :=
      if opc == 0x03#32 then .load
      else if opc == 0x23#32 then .store
      else if opc == 0x6f#32 then .jal
      else if opc == 0x67#32 then .jalr
      else if opc == 0x63#32 then .branch
      else if opc == 0x33#32 && f7 == 1#7 then .mul
      else .alu
    (4, cls)
  else
    let q := lo &&& 3#16
    let f3 := lo.extractLsb' 13 3
    let rs2c := lo.extractLsb' 2 5
    let cls : PicoCycleClass :=
      if q == 0#16 then
        if f3 == 2#3 then .load
        else if f3 == 6#3 then .store
        else .alu
      else if q == 1#16 then
        if f3 == 1#3 || f3 == 5#3 then .jal
        else if f3 == 6#3 || f3 == 7#3 then .branch
        else .alu
      else
        if f3 == 2#3 then .load
        else if f3 == 6#3 then .store
        else if f3 == 4#3 && rs2c == 0#5 then .jalr
        else .alu
    (2, cls)

def picoStepCycles (cls : PicoCycleClass) (taken hit : Bool) : Nat :=
  match cls with
  | .alu => 4
  | .load => 7
  | .store => if hit then 5 else 6
  | .mul => 9
  | .jal => if hit then 4 else 5
  | .jalr => 7
  | .branch => if taken then 7 else 4

def picoCyclesAux (img : BioCryptoImage) : Bool → Option (W32) → L32 →
    Nat × Bool × Option (W32)
  | pref, pend, [] => (0, pref, pend)
  | pref, pend, pc :: rest =>
    let (sz, cls) := classifyRv32imcAt img pc
    let seq := pend == some pc
    let hit := seq && pref && (pc.toNat % 4 == 2) && (sz == 2)
    let nextSeq := pc + w32 sz
    let taken :=
      match rest with
      | [] => false
      | pc' :: _ => pc' != nextSeq
    let c := picoStepCycles cls taken hit
    let pref' :=
      match cls with
      | .jal | .jalr => false
      | .branch => if taken then false else (pc.toNat % 4 == 0 && sz == 2)
      | _ => pc.toNat % 4 == 0 && sz == 2
    let (cRest, pf, pe) := picoCyclesAux img pref' (some nextSeq) rest
    (c + cRest, pf, pe)

noncomputable def ed3PicoCycles (c : Fin 3) (pcs : L32) : Nat :=
  (picoCyclesAux (imgOfCore c) false none pcs).1

theorem picoCyclesAux_append_reset (img : BioCryptoImage) (pref : Bool) (pend : Option (W32))
    (a b : L32) (hFlush : (picoCyclesAux img pref pend a).2.1 = false)
    (hb : match a.getLast? with
      | none => True
      | some pcLast => (classifyRv32imcAt img pcLast).2 ≠ .branch) :
    (picoCyclesAux img pref pend (a ++ b)).1 =
      (picoCyclesAux img pref pend a).1 + (picoCyclesAux img false none b).1 := by
  induction a generalizing pref pend with
  | nil =>
    cases b with
    | nil => simp [picoCyclesAux]
    | cons pc' rest =>
      dsimp only [picoCyclesAux] at hFlush ⊢
      subst hFlush
      simp only [List.nil_append, picoCyclesAux, Bool.and_false, Bool.false_and, Nat.zero_add]
  | cons pc rest ih =>
    cases rest with
    | nil =>
      dsimp only [List.cons_append, List.nil_append, picoCyclesAux] at hFlush ⊢
      cases b with
      | nil => simp [picoCyclesAux]
      | cons pc' bRest =>
        have hb' : (classifyRv32imcAt img pc).2 ≠ .branch := by
          simpa [List.getLast?_singleton] using hb
        have hRestEq : ∀ p, (picoCyclesAux img false p (pc' :: bRest)).1 =
            (picoCyclesAux img false none (pc' :: bRest)).1 := fun p => by
          simp only [picoCyclesAux, Bool.and_false, Bool.false_and]
        cases hc : (classifyRv32imcAt img pc).2 <;>
          simp only [hc, picoStepCycles, Nat.add_zero] at hFlush hb' ⊢
        · rw [hFlush, hRestEq]
        · rw [hFlush, hRestEq]
        · rw [hFlush, hRestEq]
        · rw [hFlush, hRestEq]
        · rw [hRestEq]
        · rw [hRestEq]
        · exact absurd rfl hb'
    | cons pc2 rest2 =>
      have hL : (picoCyclesAux img pref pend ((pc :: pc2 :: rest2) ++ b)).1 =
          let (sz, cls) := classifyRv32imcAt img pc
          let hit := (pend == some pc) && pref && (pc.toNat % 4 == 2) && (sz == 2)
          let nextSeq := pc + w32 sz
          let taken := pc2 != nextSeq
          let pref' := match cls with
            | .jal | .jalr => false
            | .branch => if taken then false else (pc.toNat % 4 == 0 && sz == 2)
            | _ => pc.toNat % 4 == 0 && sz == 2
          picoStepCycles cls taken hit +
            (picoCyclesAux img pref' (some nextSeq) ((pc2 :: rest2) ++ b)).1 := rfl
      have hR : (picoCyclesAux img pref pend (pc :: pc2 :: rest2)).1 =
          let (sz, cls) := classifyRv32imcAt img pc
          let hit := (pend == some pc) && pref && (pc.toNat % 4 == 2) && (sz == 2)
          let nextSeq := pc + w32 sz
          let taken := pc2 != nextSeq
          let pref' := match cls with
            | .jal | .jalr => false
            | .branch => if taken then false else (pc.toNat % 4 == 0 && sz == 2)
            | _ => pc.toNat % 4 == 0 && sz == 2
          picoStepCycles cls taken hit +
            (picoCyclesAux img pref' (some nextSeq) (pc2 :: rest2)).1 := rfl
      have hF' : (picoCyclesAux img
          (match (classifyRv32imcAt img pc).2 with
           | .jal | .jalr => false
           | .branch =>
             if (pc2 != pc + w32 (classifyRv32imcAt img pc).1) then false
             else (pc.toNat % 4 == 0 && (classifyRv32imcAt img pc).1 == 2)
           | _ => pc.toNat % 4 == 0 && (classifyRv32imcAt img pc).1 == 2)
          (some (pc + w32 (classifyRv32imcAt img pc).1)) (pc2 :: rest2)).2.1 = false :=
            hFlush
      have hb' : match (pc2 :: rest2).getLast? with
          | none => True
          | some pcLast => (classifyRv32imcAt img pcLast).2 ≠ .branch := by
        simpa [List.getLast?_cons_cons] using hb
      rw [hL, hR]
      dsimp only
      rw [ih _ _ hF' hb', Nat.add_assoc]

theorem ed3PicoCycles_append_reset (c : Fin 3) (a b : L32)
    (hFlush : (picoCyclesAux (imgOfCore c) false none a).2.1 = false)
    (hb : match a.getLast? with
      | none => True
      | some pcLast => (classifyRv32imcAt (imgOfCore c) pcLast).2 ≠ .branch) :
    ed3PicoCycles c (a ++ b) = ed3PicoCycles c a + ed3PicoCycles c b :=
  picoCyclesAux_append_reset (imgOfCore c) false none a b hFlush hb

/-! ## 2. Exact `467 == 467` Cycle Balance Certs for `c0_addsub_ct` & `c1_addsub_ct` -/

def feSubBaFifoPcs : L32 :=
  let pre := [0x08,0x0a,0x0c,0x0e,0x10,0x14,0x16,0x18,0x1c,0x1e,0x20,0x24,0x28,0x2c,0x2e,0x30,0x34]
  let s0  := [0x36,0x38,0x3a,0x3c,0x40,0x44,0x48,0x4a,0x4c]
  let s1  := [0x4e,0x50,0x52,0x54,0x58,0x5c,0x60,0x62,0x64,0x66,0x68,0x6a,0x6c]
  let epi := [0x6e,0x70,0x74,0x76,0x78]
  (pre ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ epi).map w32

def feAddFifoPcs : L32 :=
  let pre := [0x7c,0x7e,0x80,0x82,0x84,0x88,0x8c,0x90,0x92,0x94,0x98,0x9c,0x9e,0xa0,0xa2,0xa4]
  let s0  := [0xa8,0xaa,0xac,0xae,0xb0,0xb4,0xb6,0xb8,0xbc]
  let s1  := [0xbe,0xc0,0xc2,0xc4,0xc6,0xc8,0xcc,0xd0,0xd2,0xd4,0xd6,0xd8,0xda]
  let epi := [0xdc,0xde,0x74,0x76,0x78]
  (pre ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ epi).map w32

def c0AddSubCtPcs (neg : Bool) : L32 :=
  if neg then [0x05c8#32, 0x05d0#32] ++ feAddFifoPcs
  else [0x05c8#32, 0x05cc#32, 0x05ce#32] ++ feSubBaFifoPcs

def c1AddSubCtPcs (neg : Bool) : L32 :=
  if neg then [0x0500#32, 0x0508#32] ++ feSubBaFifoPcs
  else [0x0500#32, 0x0504#32, 0x0506#32] ++ feAddFifoPcs

theorem feSubBaFifo_cycles_c0 : ed3PicoCycles 0 feSubBaFifoPcs = 455 := by decide +kernel
theorem feAddFifo_cycles_c0   : ed3PicoCycles 0 feAddFifoPcs   = 455 := by decide +kernel
theorem feSubBaFifo_cycles_c1 : ed3PicoCycles 1 feSubBaFifoPcs = 455 := by decide +kernel
theorem feAddFifo_cycles_c1   : ed3PicoCycles 1 feAddFifoPcs   = 455 := by decide +kernel

theorem c0AddSubCt_cycles_eq (neg : Bool) :
    ed3PicoCycles 0 (c0AddSubCtPcs neg) = 467 ∧
    (picoCyclesAux (imgOfCore 0) false none (c0AddSubCtPcs neg)).2.1 = false := by
  cases neg <;> decide +kernel

theorem c1AddSubCt_cycles_eq (neg : Bool) :
    ed3PicoCycles 1 (c1AddSubCtPcs neg) = 467 ∧
    (picoCyclesAux (imgOfCore 1) false none (c1AddSubCtPcs neg)).2.1 = false := by
  cases neg <;> decide +kernel

theorem c0AddSubCt_filtered_pcs (neg : Bool) :
    (c0AddSubCtPcs neg).filter (fun pc => !isAddSubCtPc 0 pc) = [0x05c8#32] := by
  cases neg <;> decide +kernel

theorem c1AddSubCt_filtered_pcs (neg : Bool) :
    (c1AddSubCtPcs neg).filter (fun pc => !isAddSubCtPc 1 pc) = [0x0500#32] := by
  cases neg <;> decide +kernel

/-! ## 3. Bridge to Fabricated `qPicoRv32` RTL Cycle Soundness (`KrakenKit.RtlCycleSoundness`) -/

def PicoCycleClass.toKrakenKit : PicoCycleClass → KrakenKit.PicoInsnClass
  | .alu => .alu
  | .load => .load
  | .store => .store
  | .mul => .mul
  | .jal => .jal
  | .jalr => .jalr
  | .branch => .branch

theorem fetchHalfAt_eq_krakenKit (img : BioCryptoImage) (pc : W32) :
    fetchHalfAt img pc = KrakenKit.fetchHalfAtImg img pc := rfl

theorem classifyRv32imcAt_eq_krakenKit (img : BioCryptoImage) (pc : W32)
    (hNoEbreak :
      let lo := fetchHalfAt img pc
      ¬(lo &&& 3#16 == 2#16 ∧ lo.extractLsb' 13 3 == 4#3 ∧
        lo.extractLsb' 2 5 == 0#5 ∧ lo.extractLsb' 7 5 == 0#5)) :
    (classifyRv32imcAt img pc).1 = (KrakenKit.classifyRv32imcAtImg img pc).1 ∧
    (classifyRv32imcAt img pc).2.toKrakenKit = (KrakenKit.classifyRv32imcAtImg img pc).2 := by
  have hAux : ∀ (lo hi : BitVec 16),
      ¬(lo &&& 3#16 == 2#16 ∧ lo.extractLsb' 13 3 == 4#3 ∧
        lo.extractLsb' 2 5 == 0#5 ∧ lo.extractLsb' 7 5 == 0#5) →
      let w : W32 := hi ++ lo
      let p : Nat × PicoCycleClass :=
        if lo &&& 3#16 == 3#16 then
          let opc := w &&& 0x7f#32
          let f7 := w.extractLsb' 25 7
          (4, if opc == 0x03#32 then .load else if opc == 0x23#32 then .store
              else if opc == 0x6f#32 then .jal else if opc == 0x67#32 then .jalr
              else if opc == 0x63#32 then .branch
              else if opc == 0x33#32 && f7 == 1#7 then .mul else .alu)
        else
          let q := lo &&& 3#16
          let f3 := lo.extractLsb' 13 3
          let rs2c := lo.extractLsb' 2 5
          (2, if q == 0#16 then if f3 == 2#3 then .load else if f3 == 6#3 then .store else .alu
              else if q == 1#16 then
                if f3 == 1#3 || f3 == 5#3 then .jal
                else if f3 == 6#3 || f3 == 7#3 then .branch else .alu
              else if f3 == 2#3 then .load else if f3 == 6#3 then .store
                else if f3 == 4#3 && rs2c == 0#5 then .jalr else .alu)
      p.1 = (KrakenKit.classifyRv32imcWords lo w).1 ∧
      p.2.toKrakenKit = (KrakenKit.classifyRv32imcWords lo w).2 := by
    intro lo hi hne
    dsimp only [KrakenKit.classifyRv32imcWords]
    cases h32 : (lo &&& 3#16 == 3#16)
    · simp_ite
      cases hq0 : (lo &&& 3#16 == 0#16)
      · simp_ite
        cases hq1 : (lo &&& 3#16 == 1#16)
        · simp_ite
          have hq2 : (lo &&& 3#16 == 2#16) = true := by
            have hlt : (lo &&& 3#16).toNat < 4 := by
              rw [BitVec.toNat_and, show (3#16).toNat = 2 ^ 2 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]
              omega
            have h2 : lo &&& 3#16 = 2#16 := by
              apply BitVec.eq_of_toNat_eq
              simp only [beq_eq_false_iff_ne] at hq0 hq1 h32
              have h0 : (lo &&& 3#16).toNat ≠ 0 := fun h => hq0 (BitVec.eq_of_toNat_eq h)
              have h1 : (lo &&& 3#16).toNat ≠ 1 := fun h => hq1 (BitVec.eq_of_toNat_eq h)
              have h3 : (lo &&& 3#16).toNat ≠ 3 := fun h => h32 (BitVec.eq_of_toNat_eq h)
              simp only [BitVec.toNat_ofNat]
              omega
            simp [h2]
          cases hf2 : (lo.extractLsb' 13 3 == 2#3) <;>
            cases hf6 : (lo.extractLsb' 13 3 == 6#3) <;>
            cases hf4 : (lo.extractLsb' 13 3 == 4#3) <;>
            cases hrs : (lo.extractLsb' 2 5 == 0#5) <;>
            cases hrd : (lo.extractLsb' 7 5 == 0#5) <;>
            simp [PicoCycleClass.toKrakenKit, bne] at *
          all_goals exact hne hq2 hf4 hrs
        · simp only [↓reduceIte]
          cases (lo.extractLsb' 13 3 == 1#3 || lo.extractLsb' 13 3 == 5#3) <;>
            cases (lo.extractLsb' 13 3 == 6#3 || lo.extractLsb' 13 3 == 7#3) <;>
            simp [PicoCycleClass.toKrakenKit]
      · simp only [↓reduceIte]
        cases (lo.extractLsb' 13 3 == 2#3) <;>
          cases (lo.extractLsb' 13 3 == 6#3) <;> simp [PicoCycleClass.toKrakenKit]
    · simp only [↓reduceIte]
      generalize hi ++ lo = w
      cases (w &&& 0x7f#32 == 0x03#32) <;>
        cases (w &&& 0x7f#32 == 0x23#32) <;>
        cases (w &&& 0x7f#32 == 0x6f#32) <;>
        cases (w &&& 0x7f#32 == 0x67#32) <;>
        cases (w &&& 0x7f#32 == 0x63#32) <;>
        cases (w &&& 0x7f#32 == 0x33#32 && w.extractLsb' 25 7 == 1#7) <;>
        simp [PicoCycleClass.toKrakenKit]
  exact hAux (fetchHalfAt img pc) (fetchHalfAt img (pc + 2#32)) hNoEbreak

theorem ed25519_3bio_addsub_ct_krakenKit_cycles :
    KrakenKit.picoTraceCyclesImg ed25519_3core_c0 (c0AddSubCtPcs false) 0x05dc#32 = 356 ∧
    KrakenKit.picoTraceCyclesImg ed25519_3core_c0 (c0AddSubCtPcs true)  0x05dc#32 = 352 ∧
    KrakenKit.picoTraceCyclesImg ed25519_3core_c1 (c1AddSubCtPcs false) 0x0514#32 = 353 ∧
    KrakenKit.picoTraceCyclesImg ed25519_3core_c1 (c1AddSubCtPcs true)  0x0514#32 = 355 := by
  decide +kernel

theorem ed25519_3bio_qPicoRv32_exact_cycles_trace (c : Fin 3)
    (env : Bio.Verify.BioIsa.BioCoreEnv)
    {pcs : L32}
    {core₀ core' : Bio.Verify.BioIsa.BioCoreState}
    {sh₀ sh' : Bio.Verify.BioIsa.BioSharedState}
    (htr : KrakenKit.ExactCycleTrace (activeCoreId c) (imgOfCore c) env pcs core₀ sh₀ core' sh')
    {q₀ : Bio.Arch.PicoRv32.PicoRv32State}
    (hrdy₀ : KrakenKit.ReadyBoundary (activeCoreId c) q₀ core₀ sh₀) :
    ∃ q' : Bio.Arch.PicoRv32.PicoRv32State,
      Bio.Verify.CoreRefines.runPicoCore (activeCoreId c) q₀ sh₀ env
        (KrakenKit.picoTraceCyclesImg (imgOfCore c) pcs core'.pc) = (q', sh') ∧
      KrakenKit.ReadyBoundary (activeCoreId c) q' core' sh' :=
  KrakenKit.qPicoRv32_exact_cycles_trace (activeCoreId c) (imgOfCore c) env htr hrdy₀

theorem ed25519_3bio_qPicoRv32_equal_cycles (c : Fin 3)
    (env : Bio.Verify.BioIsa.BioCoreEnv)
    {pcs₁ pcs₂ : L32}
    {core₁ core₁' core₂ core₂' : Bio.Verify.BioIsa.BioCoreState}
    {sh₁ sh₁' sh₂ sh₂' : Bio.Verify.BioIsa.BioSharedState}
    {q₁ q₂ : Bio.Arch.PicoRv32.PicoRv32State}
    (hrdy₁ : KrakenKit.ReadyBoundary (activeCoreId c) q₁ core₁ sh₁)
    (hrdy₂ : KrakenKit.ReadyBoundary (activeCoreId c) q₂ core₂ sh₂)
    (htr₁ : KrakenKit.ExactCycleTrace (activeCoreId c) (imgOfCore c) env pcs₁
      core₁ sh₁ core₁' sh₁')
    (htr₂ : KrakenKit.ExactCycleTrace (activeCoreId c) (imgOfCore c) env pcs₂
      core₂ sh₂ core₂' sh₂')
    (hcycEq : KrakenKit.picoTraceCyclesImg (imgOfCore c) pcs₁ core₁'.pc =
      KrakenKit.picoTraceCyclesImg (imgOfCore c) pcs₂ core₂'.pc) :
    let K := KrakenKit.picoTraceCyclesImg (imgOfCore c) pcs₁ core₁'.pc
    ∃ q₁' q₂' : Bio.Arch.PicoRv32.PicoRv32State,
      Bio.Verify.CoreRefines.runPicoCore (activeCoreId c) q₁ sh₁ env K = (q₁', sh₁') ∧
      Bio.Verify.CoreRefines.runPicoCore (activeCoreId c) q₂ sh₂ env K = (q₂', sh₂') ∧
      KrakenKit.ReadyBoundary (activeCoreId c) q₁' core₁' sh₁' ∧
      KrakenKit.ReadyBoundary (activeCoreId c) q₂' core₂' sh₂' :=
  KrakenKit.qPicoRv32_equal_cycles_of_trace_cycles_eq (activeCoreId c) (imgOfCore c) env
    hrdy₁ hrdy₂ htr₁ htr₂ hcycEq

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
