/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1Phases
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01InitMem
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 1 (`p256_4core_c1`) Causal Boot Prefix (`0x0000 → 0x08c8`, Pop `d` & `evSet ev0`)

Purely additive helper exposing Core 1's causal boot prefix (`_start 0x0000 → 0x08c8`:
set `sp = 0x0ed0`, pop 8-word private key `d` from FIFO 1, set `ev0 = 1#24`) **without**
requiring `ev1` to be pre-set, enabling true causal 4-core boot composition from clean
hardware reset (`eventBits = 0#24`): `C1 --(ev0)--> C2 --(ev4)--> C0`.

**Zero Kraken types** appear in any exported signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

@[expose] public section

/-- Exact 41-step secret-independent PC trace of Core 1 causal boot prefix (`0x0000 → 0x08c8`:
`_start`, `sp = 0x0ed0`, pop 8-word secret key `d ← FIFO1`, `evSet ev0 = 1#24`). -/
def c1BootPopDEv0Pcs : List (BitVec 32) :=
  ([0x000, 0x004, 0x8b0, 0x8b2, 0x8b4, 0x8b6, 0x8b8]).map (BitVec.ofNat 32) ++
  (List.replicate 8 ([0x8ba, 0x8be, 0x8c0, 0x8c2].map (BitVec.ofNat 32))).flatten ++
  [0x8c4#32, 0x8c6#32]

theorem c1BootPopDEv0Pcs_length : c1BootPopDEv0Pcs.length = 41 := by decide

end

private theorem c1_popD_loop_io {restF1 : List (BitVec 32)} :
    ∀ (old vs : List (BitVec 32)),
      old.length = vs.length → vs ≠ [] → vs.length ≤ 8 →
      ∀ (c : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
        (ptr : BitVec 32) (R' : Mem 32 → Prop),
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c sh ks →
      BioLocalSramDom ks.data.dmem →
      c.pc = 0x8ba#32 → ks.data.regs.get .sp = c1Sp →
      ks.data.regs.get .a0 = ptr → ks.data.regs.get .a2 = BitVec.ofNat 32 vs.length →
      isAligned .W32 ptr = true →
      (∀ k < vs.length, (ptr + BitVec.ofNat 32 (4 * k)).toNat < 0x1000) →
      (WordsAt ptr old ⋆ R') ks.data.dmem →
      (sh.fifos.get 1).entries = vs ++ restF1 →
      ∃ c' sh' ks',
        (∀ clks : List (BitVec 30),
          clks.length = (List.replicate vs.length ([0x8ba, 0x8be, 0x8c0,
            0x8c2].map (BitVec.ofNat 32))).flatten.length →
          CoreIoExec 1 c sh clks c' sh' (vs.map (.fifoPop 1))
            (List.replicate vs.length ([0x8ba, 0x8be, 0x8c0,
              0x8c2].map (BitVec.ofNat 32))).flatten) ∧
        BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
        ks'.pc = pcAt 0#32 0x8c4 ∧ (WordsAt ptr vs ⋆ R') ks'.data.dmem ∧
        ks'.data.regs.get .sp = c1Sp ∧
        sh'.fifos = sh.fifos.set 1 { entries := restF1, lastRead := vs.getLastD 0#32 } ∧
        sh'.eventBits = sh.eventBits ∧
        (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
        bioOffDmemPreserved 1 ks.data.dmem sh sh' := by
  obtain ⟨_, _, _, hSw, hcStep, hfdBne, _⟩ := c1_main_checks_a
  intro old vs
  induction vs generalizing old with
  | nil =>
    intro _ hne
    exact absurd rfl hne
  | cons v vs ih =>
    intro hlen _ h8 c sh ks ptr R' hrel hloc hpc hsp ha0 ha2 hal hlocP hmem' hfif
    rcases old with _ | ⟨o, old⟩
    · cases hlen
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hmem0 : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec o).At ptr) ⋆
        (WordsAt (ptr + 4#32) old ⋆ R') := by
      simpa only [WordsAt, Std.ExtHashMap.sep_assoc] using hmem'
    have hadd0 : ks.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32 = ptr := by
      rw [ha0]
      exact BitVec.add_zero ptr
    have hloc0 : ptr.toNat < 0x1000 := by simpa using hlocP 0 (by simp)
    obtain ⟨hEs, hrels, hmems, hdoms⟩ :=
      step_sw_popFifo (fid := 1) (base := .a0) (imm := 0) (h0 := 0x8ba / 2) (sz := 4)
        (v := v) (old := o) (rest := vs ++ restF1) hrel (by rw [hpc]) (by decide) hSw (by decide)
        (by simpa using hfif) (hadd0 ▸ hal) (hadd0 ▸ hloc0) (hadd0 ▸ hmem0)
    let cA : BioCoreState := { c with pc := c.pc + BitVec.ofNat 32 4 }
    let shPop : BioSharedState := { sh with fifos := sh.fifos.set 1 (sh.fifos.get 1).pop.2 }
    let shA : BioSharedState :=
      bioWriteWord32 1 shPop (ks.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32) v
    let ksA : MachineState 32 :=
      { data :=
          { ks.data with
            dmem := Mem.storeInt ks.data.dmem
              (ks.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32) 4 v.toInt }
        pc := Int64.ofBitVec ((c.pc + BitVec.ofNat 32 4).zeroExtend 64) }
    have hrelA : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 cA shA ksA := hrels
    have hoffA : bioOffDmemPreserved 1 ks.data.dmem sh shA := by
      dsimp only [shA]
      rw [hadd0]
      exact c1_sw_popFifo_offDmem hal hloc0 hmem0
    have hEA : ∀ clks : List (BitVec 30), clks.length = [0x8ba#32].length →
        CoreIoExec 1 c sh clks cA shA [.fifoPop 1 v] [0x8ba#32] := fun clks hcl => by
      match clks, hcl with
      | [clk], _ => simpa only [hpc, cA, shA, shPop] using hEs clk
    have hsub : BitVec.ofNat 32 (vs.length + 1) + (-1#32) = BitVec.ofNat 32 vs.length := by
      rw [show BitVec.ofNat 32 (vs.length + 1) = BitVec.ofNat 32 vs.length + 1#32 by
            rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, c1_bv32_ofNat_add],
          BitVec.add_assoc, show (1#32 : BitVec 32) + (-1#32) = 0#32 from by decide +kernel,
          BitVec.add_zero]
    let Lst : LeakTrace 32 := [.fetch 0x8be#32 2, .fetch 0x8c0#32 2, .fetch 0x8c2#32 2,
      .branch (decide (vs ≠ []))]
    obtain ⟨cB, shB, ksB, hEB, hrelB, ⟨hpcB, hdmB, hspB, ha0B, ha2B⟩, hdomB, hoffB, hfifB⟩ :=
      step_pure_ev (L := Lst) (pcs := [0x8be#32, 0x8c0#32, 0x8c2#32])
        (P := fun ks' => ks'.pc = pcAt 0#32 (if vs = [] then 0x8c4 else 0x8ba) ∧
          ks'.data.dmem = ksA.data.dmem ∧ ks'.data.regs.get .sp = c1Sp ∧
          ks'.data.regs.get .a0 = ptr + 4#32 ∧ ks'.data.regs.get .a2 = BitVec.ofNat 32 vs.length)
        hrelA (fun a ha => hloc a ((hdoms a).mp ha)) (by simp [Lst, fetchPcsOfLeak])
        (c1_main_pure_sub [0x8be, 0x8c0, 0x8c2] (by decide)) (by
          have hpA : ksA.pc = pcAt 0#32 0x8be := by simp only [ksA, hpc, pcAt]; decide +kernel
          rcases hksA : ksA with ⟨⟨rfA, dmA, csrsA⟩, pA⟩
          rw [hksA] at hpA
          subst hpA
          have hrfA : rfA = ks.data.regs := (congrArg (fun s => s.data.regs) hksA).symm
          have hSt : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x8c2 ∧ st.ms.data.dmem = dmA ∧
                st.ms.data.regs.get .sp = c1Sp ∧ st.ms.data.regs.get .a0 = ptr + 4#32 ∧
                st.ms.data.regs.get .a2 = BitVec.ofNat 32 vs.length ∧
                st.leak = [.fetch 0x8be#32 2, .fetch 0x8c0#32 2])
              ⟨⟨⟨rfA, dmA, csrsA⟩, pcAt 0#32 0x8be⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc) hcStep (by
              refine sl_addi (v := ptr + 4#32) (by rw [hrfA, ha0]; rfl) fun r1 hr1 => ?_
              refine sl_addi (v := BitVec.ofNat 32 vs.length) (by
                simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hrfA, ha2]
                exact hsub) fun r2 hr2 => ?_
              refine ⟨by congr 1, rfl,
                by simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hrfA, hsp],
                by simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp only [hr2, rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp [BitVec.zero_add]⟩)
          refine eventually_trans _ _ _ _ hSt fun st ⟨hp, hdm, hsp', ha0', ha2', hl⟩ => ?_
          rcases st with ⟨⟨⟨rfB, dmB, csrsB⟩, pcB⟩, trB⟩
          dsimp only at hp hdm hsp' ha0' ha2' hl
          rw [hp, hdm, hl]
          refine byteStepCT_bne_step (tgtOff := 0x8ba) hfdBne (by decide +kernel)
            (by decide +kernel) (fun hNe => ?_) (fun hEq => ?_)
          · have hne' : vs ≠ [] := fun hn => by
              subst hn
              exact hNe (by rw [ha2', RegFile.get_x0]; rfl)
            refine .done _ ⟨⟨by simp [hne'], rfl, hsp', ha0', ha2'⟩,
              by simp [Lst, hne', BitVec.zero_add]⟩
          · have hnil : vs = [] := by
              rw [ha2', RegFile.get_x0] at hEq
              have h := congrArg BitVec.toNat hEq
              have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
              rw [BitVec.toNat_ofNat, h0] at h
              have hlt : vs.length < 2 ^ 32 := by simp only [List.length_cons] at h8; omega
              rw [Nat.mod_eq_of_lt hlt] at h
              exact List.eq_nil_of_length_eq_zero h
            refine .done _ ⟨⟨by simp [hnil], rfl, hsp', ha0', ha2'⟩,
              by simp [Lst, hnil, BitVec.zero_add]⟩)
    have hEAB := coreIoExec_forall_nil_right hEA hEB
    have hshAFif : shA.fifos = sh.fifos.set 1 { entries := vs ++ restF1, lastRead := v } := by
      have hpop : (sh.fifos.get 1).pop.2 = { entries := vs ++ restF1, lastRead := v } := by
        unfold BioFifo.pop
        rw [hfif]
        rfl
      have h1 : shA.fifos = shPop.fifos := by
        change (bioWriteMasked 1 shPop _ v 0b1111#4).fifos = shPop.fifos
        unfold bioWriteMasked
        split <;> rfl
      rw [h1]
      simp only [shPop, hpop]
    have hshBFif : shB.fifos = sh.fifos.set 1 { entries := vs ++ restF1, lastRead := v } :=
      hfifB.trans hshAFif
    have hevB : shB.eventBits = sh.eventBits :=
      ((hEB [0#30, 0#30, 0#30] rfl).comm_eq.2.1).trans (hEs 0#30).comm_eq.2.1
    have hdomAB : ∀ a, a ∈ ksB.data.dmem ↔ a ∈ ks.data.dmem := fun a => (hdomB a).trans (hdoms a)
    have hoffAB : bioOffDmemPreserved 1 ks.data.dmem sh shB :=
      bioOffDmemPreserved_trans hdoms (c01_flt hEA) hoffA hoffB
    cases vs with
    | nil =>
      cases old with
      | cons _ _ => cases hlen
      | nil =>
        have hmemB' : (WordsAt ptr [v] ⋆ R') ksB.data.dmem := by
          rw [hdmB]
          dsimp only [ksA]
          rw [hadd0] at hmems ⊢
          have h1 : WordsAt ptr [v] ⋆ R' =
              (Eq ((UInt32.ofBitVec v).At ptr) ⋆ (WordsAt (ptr + 4#32) [] ⋆ R')) := by
            simp only [WordsAt, Std.ExtHashMap.sep_assoc]
          rw [h1]
          exact hmems
        refine ⟨cB, shB, ksB, ?_, hrelB, by simpa using hpcB, hmemB', hspB, hshBFif, hevB,
          hdomAB, hoffAB⟩
        simpa only [List.length_singleton, List.replicate_one, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
          hEAB
    | cons v' vs' =>
      have hcBPc : cB.pc = 0x8ba#32 := by
        have h := hrelB.pcEq
        simp only [List.cons_ne_nil, ↓reduceIte] at hpcB
        rw [hpcB] at h
        unfold pcAt at h
        rw [BitVec.zero_add] at h
        have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
        rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'
        exact h'.symm
      have hmemBSub : (WordsAt (ptr + 4#32) old ⋆
          (Eq ((UInt32.ofBitVec v).At ptr) ⋆ R')) ksB.data.dmem := by
        rw [hdmB]
        dsimp only [ksA]
        rw [hadd0] at hmems ⊢
        rwa [Std.ExtHashMap.sep_comm_l] at hmems
      have hlocP' : ∀ k < (v' :: vs').length,
          (ptr + 4#32 + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 := by
        intro k hk
        have h1 := hlocP (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
        have heq : ptr + 4#32 + BitVec.ofNat 32 (4 * k) = ptr + BitVec.ofNat 32 (4 * (k + 1)) := by
          rw [BitVec.add_assoc]
          apply congrArg (ptr + ·)
          rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, c1_bv32_ofNat_add]
          exact congrArg (BitVec.ofNat 32) (by omega)
        rwa [heq]
      obtain ⟨cC, shC, ksC, hEC, hrelC, hpcC, hmemC, hspC, hfifC, hevC, hdomC, hoffC⟩ :=
        ih old hlen (by simp) (by simp only [List.length_cons] at h8 ⊢; omega) cB shB ksB
          (ptr + 4#32) (Eq ((UInt32.ofBitVec v).At ptr) ⋆ R') hrelB
          (fun a ha => hloc a ((hdomAB a).mp ha)) hcBPc hspB ha0B ha2B
          (isAligned_w32_add hal 4 (by decide)) hlocP' hmemBSub (by rw [hshBFif, Vec4.get_set_same])
      have hEall := coreIoExec_forall_trans hEAB hEC
      have hmemC' : (WordsAt ptr (v :: v' :: vs') ⋆ R') ksC.data.dmem := by
        have h1 : WordsAt ptr (v :: v' :: vs') ⋆ R' =
            (Eq ((UInt32.ofBitVec v).At ptr) ⋆ (WordsAt (ptr + 4#32) (v' :: vs') ⋆ R')) := by
          simp only [WordsAt, Std.ExtHashMap.sep_assoc]
        rw [h1]
        rwa [Std.ExtHashMap.sep_comm_l] at hmemC
      refine ⟨cC, shC, ksC, ?_, hrelC, hpcC, hmemC', hspC,
        by rw [hfifC, hshBFif, c1_vec4_set_set_same]; rfl, hevC.trans hevB,
        fun a => (hdomC a).trans (hdomAB a),
        bioOffDmemPreserved_trans hdomAB (c01_flt hEAB) hoffAB hoffC⟩
      simpa only [List.length_cons, List.replicate_succ, List.flatten_cons, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.append_assoc] using hEall

private theorem c1_imem_rodata_word {sh₀ sh : BioSharedState} {dmem : Mem 32}
    {roWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (him : ImemMatchesImage (sh₀.imems.get 1) (ecdsa4Img 1))
    (hag : bioMemAgrees 1 sh dmem)
    (hroEq : roWs = (initDataWords 1 sh₀).take 374)
    (hmem : (WordsAt 0x0a08#32 roWs ⋆ R) dmem)
    {i : Nat} (hi : i < (imemWordsOfImage (ecdsa4Img 1)).length) (hge : 642 ≤ i) :
    (sh.imems.get 1).readWord (BitVec.ofNat 10 i) = (imemWordsOfImage (ecdsa4Img 1))[i]'hi := by
  have hLenImg : (imemWordsOfImage (ecdsa4Img 1)).length = 943 := ecdsa4ImemWords_length 1
  have hLenRo : roWs.length = 374 := by
    rw [hroEq, List.length_take, initDataWords_length]
    decide
  have hj : i - 642 < roWs.length := by omega
  have hrb := bioMemAgrees_readBioWords_sep (cid := 1) (sh := sh) (dmem := dmem)
    (ws := roWs) (baseAddr := 0x0a08#32) (by decide)
    (by rw [hLenRo]; simp only [BitVec.toNat_ofNat]; omega) hag
    (by rwa [wordsAt_eq_words32ToBytes 0x0a08#32 roWs (by rw [hLenRo]; omega)] at hmem)
  have hloc := readBioWords_localRam_eq_readImemWords 1 sh 0x0a08#32 roWs.length
    (by decide) (by rw [hLenRo]; simp only [BitVec.toNat_ofNat]; omega)
  have hbase : (0x0a08#32 : BitVec 32).toNat / 4 = 642 := by decide
  rw [hbase] at hloc
  have hrim : readImemWords (sh.imems.get 1) 642 roWs.length = roWs := hloc.symm.trans hrb
  have hget : ∀ {xs ys : List (BitVec 32)} (h : xs = ys) (k : Nat) (hk : k < ys.length),
      xs[k]'(h ▸ hk) = ys[k]'hk := by rintro _ _ rfl _ _; rfl
  obtain ⟨k, hkEq⟩ : ∃ k, k = i - 642 := ⟨i - 642, rfl⟩
  have hk : k < roWs.length := by omega
  have hg := hget hrim k hk
  have hread := (readImemWords_getElem (sh.imems.get 1) 642 hk).symm.trans hg
  rw [show 642 + k = i by omega] at hread
  rw [hread]
  have h1 : ∀ (xs : List (BitVec 32)) (m : Nat) (hm : m < (xs.take 374).length),
      (xs.take 374)[m]'hm = xs[m]'(by rw [List.length_take] at hm; omega) :=
    fun _ _ _ => List.getElem_take
  subst hroEq
  rw [h1 (initDataWords 1 sh₀) k hk]
  simp only [initDataWords, List.getElem_map, List.getElem_range]
  rw [show c01TextWordCount 1 + k = i by change 642 + k = i; omega]
  exact him i hi

@[expose] public section

/-- **Core 1 Causal Boot Prefix (`_start 0x0000 → 0x08c8`, ZERO Kraken in Statement):**
Starting from pure `BioIsa` reset (`c.pc = 0#32`,
`ImemMatchesImage (sh.imems.get 1) (ecdsa4Img 1)`), Core 1 boots `sp = 0x0ed0`, pops 8-word private
key `d` from FIFO 1, and signals `ev0` (`1#24`) with **ZERO pre-set event assumption**, preserving
all `.text` + `.rodata` words of `p256_4core_c1`
(`ImemMatchesImage (sh'.imems.get 1) (ecdsa4Img 1)`) and all other cores' IMEMs. -/
theorem core1_boot_popD_setEv0_exact
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (d restF1 : List (BitVec 32))
    (him : ImemMatchesImage (sh₀.imems.get 1) (ecdsa4Img 1))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (hd : d.length = 8) (hfif1 : (sh₀.fifos.get 1).entries = d ++ restF1) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c1BootPopDEv0Pcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh'
          (d.map (.fifoPop 1) ++ [.evSet ((1#32).extractLsb' 0 24)]) c1BootPopDEv0Pcs) ∧
      c'.pc = 0x8c8#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = c1Sp ∧
      sh'.fifos = sh₀.fifos.set 1 { entries := restF1, lastRead := d.getLastD 0#32 } ∧
      sh'.eventBits = sh₀.eventBits ||| ((1#32).extractLsb' 0 24) ∧
      (∀ other : CoreId, other ≠ 1 → sh'.imems.get other = sh₀.imems.get other) ∧
      ImemMatchesImage (sh'.imems.get 1) (ecdsa4Img 1) ∧
      (∀ w : BitVec 30, 1024 ≤ w.toNat → sh'.extMem.readWord w = sh₀.extMem.readWord w) := by
  obtain ⟨hcLui, hfdJ0, hcPro, _, _, _, hcLi1, hEv1, _⟩ := c1_main_checks_a
  obtain ⟨hrel₀, hlocal₀, hmemInit⟩ := bioKrakenRelScratch_init him hnt hnp hpc
  have hwsLen0 : (initDataWords 1 sh₀).length = 382 := by rw [initDataWords_length]; rfl
  obtain ⟨ws, hwsEq, hwsLen⟩ : ∃ ws : List (BitVec 32),
      ws = initDataWords 1 sh₀ ∧ ws.length = 382 := ⟨initDataWords 1 sh₀, rfl, hwsLen0⟩
  have hmemInit' : WordsAt 0x0a08#32 ws (initDmem 1 sh₀) := by rw [hwsEq]; exact hmemInit
  have hsp : ws = ws.take 374 ++ ws.drop 374 := (List.take_append_drop 374 ws).symm
  have hmemSplit : (WordsAt (c1Sp + 0x110#32) (ws.drop 374) ⋆ WordsAt 0x0a08#32 (ws.take 374))
      (initDmem 1 sh₀) := by
    rw [hsp, wordsAt_append 0x0a08#32 _ _ (by
      simp only [List.length_take, List.length_drop, hwsLen]; omega)] at hmemInit'
    have hl : (ws.take 374).length = 374 := by simp only [List.length_take, hwsLen]; omega
    have ha : (0x0a08#32 : BitVec 32) + BitVec.ofNat 32 (4 * 374) = c1Sp + 0x110#32 := by
      decide +kernel
    rw [hl, ha, Std.ExtHashMap.sep_comm] at hmemInit'
    exact hmemInit'
  let L0 : LeakTrace 32 :=
    [.fetch 0x0#32 4, .fetch 0x4#32 4, .jump,
     .fetch 0x8b0#32 2, .fetch 0x8b2#32 2, .fetch 0x8b4#32 2, .fetch 0x8b6#32 2, .fetch 0x8b8#32 2]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, hsp1, ha01, ha21⟩, hdom1, hoff1, hfif1'⟩ :=
    step_pure_ev (L := L0)
      (pcs := ([0x000, 0x004, 0x8b0, 0x8b2, 0x8b4, 0x8b6, 0x8b8]).map (BitVec.ofNat 32))
      (P := fun ks => ks.pc = pcAt 0#32 0x8ba ∧ ks.data.dmem = initDmem 1 sh₀ ∧
        ks.data.regs.get .sp = c1Sp ∧ ks.data.regs.get .a0 = c1Sp + 0x110#32 ∧
        ks.data.regs.get .a2 = 8#32)
      hrel₀ hlocal₀ (by simp [L0, fetchPcsOfLeak])
      (c1_main_pure_sub [0x000, 0x004, 0x8b0, 0x8b2, 0x8b4, 0x8b6, 0x8b8] (by decide)) (by
        have hS0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x004 ∧ st.ms.data.dmem = initDmem 1 sh₀ ∧
              st.ms.data.regs.get .sp = 0x1000#32 ∧ st.leak = [.fetch 0x0#32 4])
            ⟨⟨⟨c₀.toScratchRegFile, initDmem 1 sh₀, {}⟩, pcAt 0#32 0x000⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcLui (by
            refine sl_lui (v := 0x1000#32) (by decide +kernel) fun r1 hr1 => ?_
            refine ⟨by congr 1, rfl,
              by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte], by simp⟩)
        refine eventually_trans _ _ _ _ hS0 fun st0 ⟨hp0, hdm0, hsp0, hl0⟩ => ?_
        rcases st0 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr0⟩
        dsimp only at hp0 hdm0 hsp0 hl0
        rw [hp0, hdm0, hl0]
        refine byteStepCT_jal_step (tgtOff := 0x8b0) hfdJ0 (by decide +kernel)
          (by decide +kernel) ?_
        have hPro : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x8ba ∧ st.ms.data.dmem = initDmem 1 sh₀ ∧
              st.ms.data.regs.get .sp = c1Sp ∧ st.ms.data.regs.get .a0 = c1Sp + 0x110#32 ∧
              st.ms.data.regs.get .a2 = 8#32 ∧
              st.leak = [.fetch 0x8b0#32 2, .fetch 0x8b2#32 2, .fetch 0x8b4#32 2,
                .fetch 0x8b6#32 2, .fetch 0x8b8#32 2])
            ⟨⟨⟨rf1.set .x0 (0#32 + BitVec.ofNat 32 (4 + 4)), initDmem 1 sh₀, csrs1⟩,
              pcAt 0#32 0x8b0⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcPro (by
            refine sl_addi (v := 0#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
            refine sl_addi (v := 0#32) (by rw [RegFile.get_x0]; rfl) fun r2 hr2 => ?_
            refine sl_addi (v := c1Sp) (by
              simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp0]
              decide +kernel) fun r3 hr3 => ?_
            refine sl_addi (v := c1Sp + 0x110#32) (by
              simp only [hr3, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl) fun r4 hr4 => ?_
            refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r5 hr5 => ?_
            refine ⟨by congr 1, rfl,
              by simp only [hr5, hr4, hr3, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr5, hr4, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr5, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _ hPro)
          fun stP ⟨trP', htrP', ⟨hpP, hdmP, hspP, ha0P, ha2P, hlP⟩⟩ =>
            .done _ ⟨⟨hpP, hdmP, hspP, ha0P, ha2P⟩, by
              dsimp only at hlP
              rw [htrP', hlP]
              simp [L0, BitVec.zero_add]⟩)
  have hc1Pc : c1.pc = 0x8ba#32 := by
    have h := hrel1.pcEq
    rw [hpc1] at h
    unfold pcAt at h
    rw [BitVec.zero_add] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'
    exact h'.symm
  have hlocD : ∀ k < d.length, (c1Sp + 0x110#32 + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 := by
    intro k hk
    rw [hd] at hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hmem2, hsp2, hfif2, hev2, hdom2, hoff2⟩ :=
    c1_popD_loop_io (ws.drop 374) d (by simp only [List.length_drop, hwsLen]; omega)
      (by intro hn; rw [hn] at hd; cases hd) (by omega)
      c1 sh1 ks1 (c1Sp + 0x110#32) (WordsAt 0x0a08#32 (ws.take 374)) hrel1
      (by rw [hdm1]; exact hlocal₀) hc1Pc hsp1 ha01 (by rw [hd]; exact ha21)
      (by decide +kernel) hlocD (by rw [hdm1]; exact hmemSplit) (by rw [hfif1']; exact hfif1)
  obtain ⟨c3, sh3, ks3, hE3, hrel3, ⟨hpc3, hdm3, hsp3, ha03⟩, hdom3, hoff3, hfif3⟩ :=
    step_pure_ev (L := [.fetch 0x8c4#32 2]) (pcs := [0x8c4#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x8c6 ∧ ks.data.dmem = ks2.data.dmem ∧
        ks.data.regs.get .sp = c1Sp ∧ ks.data.regs.get .a0 = 1#32)
      hrel2 (fun a ha => hlocal₀ a ((hdom1 a).mp ((hdom2 a).mp ha))) (by simp [fetchPcsOfLeak])
      (c1_main_pure_sub [0x8c4] (by decide)) (by
        rcases hks2 : ks2 with ⟨⟨rf2, dm2, csrs2⟩, p2⟩
        rw [hks2] at hpc2 hsp2
        dsimp only at hpc2 hsp2
        subst hpc2
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcLi1 (by
          refine sl_addi (v := 1#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
          refine ⟨⟨by congr 1, rfl,
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp2],
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte]⟩,
            by simp [BitVec.zero_add]⟩))
  have hc3Pc : c3.pc = 0x8c6#32 := by
    have h := hrel3.pcEq
    rw [hpc3] at h
    unfold pcAt at h
    rw [BitVec.zero_add] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'
    exact h'.symm
  obtain ⟨hE4', hrel4⟩ := step_evSet (h0 := 0x8c6 / 2) (sz := 2) hrel3 (by rw [hc3Pc])
    (by decide) hEv1 (by decide)
  rw [ha03] at hE4' hrel4
  have h8c8 : (0x8c6#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x8c8#32 := by decide +kernel
  let c4 : BioCoreState := { c3 with pc := 0x8c8#32 }
  let sh4 : BioSharedState := { sh3 with eventBits := sh3.eventBits ||| (1#32).extractLsb' 0 24 }
  let ks4 : MachineState 32 :=
    { data := ks3.data, pc := Int64.ofBitVec ((0x8c8#32 : BitVec 32).zeroExtend 64) }
  have hE4 : ∀ clks : List (BitVec 30), clks.length = [0x8c6#32].length →
      CoreIoExec 1 c3 sh3 clks c4 sh4 [.evSet ((1#32).extractLsb' 0 24)] [0x8c6#32] :=
    fun clks hl => by
      match clks, hl with
      | [clk], _ => simpa only [hc3Pc, h8c8, c4] using hE4' clk
  have hrel4' : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c4 sh4 ks4 := by
    simpa only [hc3Pc, h8c8, c4, sh4, ks4] using hrel4
  have hE12 := coreIoExec_forall_nil_left hE1 hE2
  rw [hd] at hE12
  have hE13 := coreIoExec_forall_nil_right hE12 hE3
  have hE14 := coreIoExec_forall_trans hE13 hE4
  have hEx0 := hE14 (List.replicate _ 0#30) (List.length_replicate ..)
  have hev1 : sh1.eventBits = sh₀.eventBits :=
    (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.1
  have hev3 : sh3.eventBits = sh2.eventBits := (hE3 [0#30] rfl).comm_eq.2.1
  have hdom12 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ initDmem 1 sh₀ := fun a => (hdom2 a).trans (hdom1 a)
  have hoff13 : bioOffDmemPreserved 1 (initDmem 1 sh₀) sh₀ sh3 :=
    bioOffDmemPreserved_trans hdom12 (c01_flt hE12)
      (bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2) hoff3
  have hIm4 : ImemMatchesImage (sh4.imems.get 1) (ecdsa4Img 1) := by
    intro i hi
    have hLen : (imemWordsOfImage (ecdsa4Img 1)).length = 943 := ecdsa4ImemWords_length 1
    by_cases htxt : i < c01TextWordCount 1
    · change (sh3.imems.get 1).readWord (BitVec.ofNat 10 i) = _
      rw [hoff13.2.1 (BitVec.ofNat 10 i) (fun k hk hmem => by
        have hsz : (c01TextBytes 1).size = 4 * c01TextWordCount 1 := c01TextBytes_size 1
        have hlt : ((0#20 ++ BitVec.ofNat 10 i ++ 0#2 : BitVec 32) +
            BitVec.ofNat 32 k).toNat < (c01TextBytes 1).size := by
          rw [hsz]
          have h1 : (0#20 ++ BitVec.ofNat 10 i ++ 0#2 : BitVec 32).toNat = 4 * i := by
            have : i < 1024 := by omega
            wnf_omega
          have h2 : ((0#20 ++ BitVec.ofNat 10 i ++ 0#2 : BitVec 32) + BitVec.ofNat 32 k).toNat =
              4 * i + k := by
            simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]
            omega
          omega
        exact hrel₀.codeDisj _ hmem ⟨by simp, by simpa using hlt⟩)]
      exact him i hi
    · exact c1_imem_rodata_word (roWs := ws.take 374) him hrel4'.memEq (by rw [hwsEq])
        (by dsimp only [ks4]; rw [hdm3]; rwa [Std.ExtHashMap.sep_comm] at hmem2)
        hi (by change 642 ≤ i; change ¬(i < 642) at htxt; omega)
  refine ⟨c4, sh4, ?_, rfl, hrel4'.notTrapped, hrel4'.noPending,
    (hrel4'.regsEq .sp (by decide)).symm.trans hsp3,
    by dsimp only [sh4]; rw [hfif3, hfif2, hfif1'],
    by dsimp only [sh4]; rw [hev3, hev2, hev1],
    hEx0.other_imem_eq, hIm4,
    fun w hw => hoff13.2.2 w fun k hk hmem => ?_⟩
  · simpa only [c1BootPopDEv0Pcs, List.append_assoc, List.cons_append, List.nil_append] using hE14
  · have hge : 0x1000 ≤ ((w ++ 0#2 : BitVec 32) + BitVec.ofNat 32 k).toNat := by
      have := w.isLt
      wnf_omega
    exact Nat.not_lt.mpr hge (hlocal₀ _ hmem)

/-- **Core 1 Causal Boot Prefix Constant-Time (`core1_boot_popD_setEv0_ct`, ZERO Kraken):**
For ANY two secret 8-word private keys `d₁, d₂`, Core 1's `corePcTrace` over `0x0000 → 0x08c8`
is bit-for-bit identical (`c1BootPopDEv0Pcs ++ [0x8c8#32]`). -/
theorem core1_boot_popD_setEv0_ct
    (s₁ s₂ : BioSystem) (d₁ d₂ rest₁ rest₂ : List (BitVec 32)) (clks : List (BitVec 30))
    (hen₁ : s₁.coreEnabled.get 1 = true) (hen₂ : s₂.coreEnabled.get 1 = true)
    (him₁ : ImemMatchesImage (s₁.shared.imems.get 1) (ecdsa4Img 1))
    (him₂ : ImemMatchesImage (s₂.shared.imems.get 1) (ecdsa4Img 1))
    (hnt₁ : (s₁.cores.get 1).trapped = false) (hnp₁ : (s₁.cores.get 1).pendingWb = none)
    (hpc₁ : (s₁.cores.get 1).pc = 0#32)
    (hnt₂ : (s₂.cores.get 1).trapped = false) (hnp₂ : (s₂.cores.get 1).pendingWb = none)
    (hpc₂ : (s₂.cores.get 1).pc = 0#32)
    (hd₁ : d₁.length = 8) (hd₂ : d₂.length = 8)
    (hf₁ : (s₁.shared.fifos.get 1).entries = d₁ ++ rest₁)
    (hf₂ : (s₂.shared.fifos.get 1).entries = d₂ ++ rest₂)
    (hcl : clks.length = c1BootPopDEv0Pcs.length) :
    VexPerspective.corePcTrace 1 s₁ (clks.map fun clk => .coreStep 1 clk) =
      VexPerspective.corePcTrace 1 s₂ (clks.map fun clk => .coreStep 1 clk) ∧
    VexPerspective.corePcTrace 1 s₁ (clks.map fun clk => .coreStep 1 clk) =
      c1BootPopDEv0Pcs ++ [0x8c8#32] := by
  obtain ⟨_, _, hE₁, hpc₁', _⟩ :=
    core1_boot_popD_setEv0_exact _ _ d₁ rest₁ him₁ hnt₁ hnp₁ hpc₁ hd₁ hf₁
  obtain ⟨_, _, hE₂, hpc₂', _⟩ :=
    core1_boot_popD_setEv0_exact _ _ d₂ rest₂ him₂ hnt₂ hnp₂ hpc₂ hd₂ hf₂
  have ht₁ := coreIoExec_corePcTrace_self hen₁ (hE₁ clks hcl)
  have ht₂ := coreIoExec_corePcTrace_self hen₂ (hE₂ clks hcl)
  rw [hpc₁'] at ht₁
  rw [hpc₂'] at ht₂
  exact ⟨ht₁.trans ht₂.symm, ht₁⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1
