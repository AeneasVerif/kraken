/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core3SafeGcdIo
import Kraken.RISCV.Regs

/-!
# Core 3 SafeGCD `fg_worker` Round & Final-Round Waves (`Ecdsa4Bio.Core3SafeGcdLoop`)

Completes `fg_worker` (`0x08a8 .. 0x095c`) by proving `fgWorkerRound_io` (`2 ≤ st.rem ≤ 20`)
and `fgWorkerLast_io` (`st.rem = 1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken Kraken.RISCV Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

local notation:max "bv32 " n:arg => BitVec.ofNat 32 n
local notation:max "pc2 " h:arg => pcAt 0#32 (2 * h)
private abbrev u32 (v a : BitVec 32) : Mem 32 → Prop := Eq ((UInt32.ofBitVec v).At a)

private theorem sl_lw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd bReg imm v a} {R : Mem 32 → Prop} {rest Q}
    (ha : rf.get bReg + imm.toBitVec.setWidth 32 = a)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At a) ⋆ R) (hal : isAligned .W32 a = true)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz,
                 .load (rf.get bReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.LW rd ⟨bReg, .int64 imm⟩⟩) :: rest) Q :=
  sl_lw (by rw [ha]; exact hmem) (by rw [ha]; exact hal) hk

private theorem sl_sw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rs2 bReg imm old v a} {R : Mem 32 → Prop} {rest Q}
    (ha : rf.get bReg + imm.toBitVec.setWidth 32 = a) (hv : rf.get rs2 = v)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec old).At a) ⋆ R) (hal : isAligned .W32 a = true)
    (hk : ∀ dm' : Mem 32, (dm' =⋆ Eq ((UInt32.ofBitVec v).At a) ⋆ R) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf, dm', csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz,
                 .store (rf.get bReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.SW rs2 ⟨bReg, .int64 imm⟩⟩) :: rest) Q :=
  sl_sw (old := UInt32.ofBitVec old) (by rw [ha]; exact hmem) (by rw [ha]; exact hal)
    fun dm' h => hk dm' (by rw [ha, hv] at h; exact h)

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

local macro "sl_pcs" : tactic =>
  `(tactic| simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, blockPcs,
    List.cons_append, List.nil_append])

local macro "ec_m " m:term : tactic =>
  `(tactic| (change (_ ⋆ _) $m; ecancel))

private abbrev chkS (h : Nat) (b : List (Nat × Instr)) : Prop :=
  checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop h) b = true

private abbrev chkB (h sz : Nat) (op : Operation) : Prop :=
  checkBioInsnAt (c23TextWords 3) h sz op = true

private theorem wordsAt_split_td (a : BitVec 32) (n : Nat) (ws : List (BitVec 32))
    (hle : n ≤ ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    WordsAt a ws = WordsAt a (ws.take n) ⋆ WordsAt (a + bv32 (4 * n)) (ws.drop n) := by
  have hl : (ws.take n).length = n := by simp [hle]
  have h1 := wordsAt_append a (ws.take n) (ws.drop n) (by simp; omega)
  rwa [List.take_append_drop, hl] at h1

private theorem wordsAt_rep (a : BitVec 32) (n : Nat) (pfx old : List (BitVec 32))
    (hp : pfx.length = n) (hfit : 4 * (n + old.length) ≤ 2 ^ 32) :
    WordsAt a (replacePrefix n pfx old) =
      WordsAt a pfx ⋆ WordsAt (a + bv32 (4 * n)) (old.drop n) := by
  rw [replacePrefix, wordsAt_append a _ _ (by simp [hp]; omega), hp]

private theorem c3_fgLoop_chks :
    chkS 1144 [(2, ⟨.LW .a3 ⟨.sp, .int64 132⟩⟩)] ∧
    chkS 1145 [(2, ⟨.BNE .a3 .x0 (.int64 20)⟩)] ∧
    chkS 1146 fgLimb0Pre1Body ∧
    chkS 1149 [(2, ⟨.JAL .ra (.int64 (-554))⟩)] ∧
    chkB 1150 2 (.ADD (fifoReg 1) .x0 .a3) ∧
    chkS 1151 fgLimb0Pre2Body ∧
    chkS 1153 [(2, ⟨.JAL .ra (.int64 (-562))⟩)] ∧
    chkB 1154 2 (.ADD (fifoReg 1) .x0 .a3) ∧
    chkS 1155 fgShrinkPreBody ∧
    chkS 1158 [(4, ⟨.BGE .a3 .a4 (.int64 12)⟩)] ∧
    chkS 1160 fgShrinkSmallBody ∧
    chkS 1164 fgCall1PreBody ∧
    chkS 1173 [(2, ⟨.JAL .ra (.int64 (-546))⟩)] ∧
    chkS 1174 fgCall2PreBody ∧
    chkS 1184 [(2, ⟨.JAL .ra (.int64 (-568))⟩)] ∧
    chkS 1185 [(2, ⟨.JAL .x0 (.int64 (-138))⟩)] ∧
    chkS 1186 fgLastPreBody ∧
    chkS 1195 [(2, ⟨.JAL .ra (.int64 (-590))⟩)] ∧
    chkB 1196 2 (.ADD (fifoReg 1) .x0 .a5) ∧
    chkS 1197 [(2, ⟨.LW .ra ⟨.sp, .int64 128⟩⟩)] ∧
    chkS 1198 [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] := by
  repeat' (first | apply And.intro | decide +kernel)

private theorem fgShrink_slt_iff {rem' : Nat} (h1 : 1 ≤ rem') (h2 : rem' ≤ 19) :
    (!((bv32 rem').slt 11#32)) = decide (11 ≤ rem') := by
  match rem', h1, h2 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _
  | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _ | 17, _, _
  | 18, _, _ | 19, _, _ => decide
  | 0, h, _ => omega
  | _ + 20, _, h => omega

private theorem fgShrink_small_val {rem' : Nat} (h1 : 1 ≤ rem') (h2 : rem' < 11) :
    (((bv32 rem' + (1 : Int64).toBitVec.setWidth 32) >>> 1) +
      (2 : Int64).toBitVec.setWidth 32) = bv32 (fgShrinkT1 rem') := by
  match rem', h1, h2 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _
  | 10, _, _ => decide
  | 0, h, _ => omega
  | _ + 11, _, h => omega

private theorem fPtr_al {sp : BitVec 32} {st : FgState} (hspAl : isAligned .W32 sp = true) :
    isAligned .W32 (st.pingWord + sp) = true := by
  cases h : st.ping <;> simp only [FgState.pingWord, h, Bool.false_eq_true, ↓reduceIte]
  · rw [BitVec.zero_add]
    exact hspAl
  · rw [BitVec.add_comm]
    exact isAligned_w32_add hspAl 72 (by decide)

private theorem dstPtr_al {sp : BitVec 32} {st : FgState} (hspAl : isAligned .W32 sp = true) :
    isAligned .W32 ((st.pingWord ^^^ 72#32) + sp) = true := by
  cases h : st.ping <;> simp only [FgState.pingWord, h, Bool.false_eq_true, ↓reduceIte]
  · rw [show (0#32 ^^^ 72#32 : BitVec 32) = 72#32 from rfl, BitVec.add_comm]
    exact isAligned_w32_add hspAl 72 (by decide)
  · rw [show (72#32 ^^^ 72#32 : BitVec 32) = 0#32 from rfl, BitVec.zero_add]
    exact hspAl

private theorem fgFrame_split_call1 {sp : BitVec 32} {st : FgState} {R : Mem 32 → Prop}
    {dm₀ : Mem 32} {n : Nat} {fNew : List (BitVec 32)}
    (hwf : st.wf) (hn : n ≤ 9) (hfL : fNew.length = n)
    (hdm : dm₀ =⋆ FgFrame sp st ⋆ R) :
    let dstPtr := (st.pingWord ^^^ 72#32) + sp
    let fPtr := st.pingWord + sp
    let st' : FgState :=
      { st with
        bufA := if st.ping then replacePrefix n fNew st.bufA else st.bufA
        bufB := if st.ping then st.bufB else replacePrefix n fNew st.bufB }
    ∃ R1,
      (dm₀ =⋆ (WordsAt dstPtr (st.fNextBuf.take n) ⋆ WordsAt fPtr (st.fBuf.take n) ⋆
        WordsAt (sp + 36#32) (st.bufG.take n)) ⋆ R1) ∧
      (∀ dm, (dm =⋆ (WordsAt dstPtr fNew ⋆ WordsAt fPtr (st.fBuf.take n) ⋆
          WordsAt (sp + 36#32) (st.bufG.take n)) ⋆ R1) →
        (dm =⋆ FgFrame sp st' ⋆ R)) := by
  have ⟨hA9, hG9, hB9⟩ := hwf
  unfold FgFrame at hdm ⊢
  cases hp : st.ping <;>
    simp only [FgState.pingWord, FgState.fBuf, FgState.fNextBuf, FgState.modeWord, hp,
      Bool.false_eq_true, ↓reduceIte] at hdm ⊢
  · rw [show (0#32 ^^^ 72#32 : BitVec 32) = 72#32 from rfl, BitVec.add_comm 72#32 sp,
      BitVec.zero_add]
    rw [wordsAt_split_td sp n st.bufA (by omega) (by omega),
      wordsAt_split_td (sp + 36#32) n st.bufG (by omega) (by omega),
      wordsAt_split_td (sp + 72#32) n st.bufB (by omega) (by omega)] at hdm
    refine ⟨_, by ecancel, fun dm h => ?_⟩
    rw [wordsAt_split_td sp n st.bufA (by omega) (by omega),
      wordsAt_split_td (sp + 36#32) n st.bufG (by omega) (by omega),
      wordsAt_rep (sp + 72#32) n fNew st.bufB hfL (by omega)]
    ecancel
  · rw [show (72#32 ^^^ 72#32 : BitVec 32) = 0#32 from rfl, BitVec.zero_add,
      BitVec.add_comm 72#32 sp]
    rw [wordsAt_split_td sp n st.bufA (by omega) (by omega),
      wordsAt_split_td (sp + 36#32) n st.bufG (by omega) (by omega),
      wordsAt_split_td (sp + 72#32) n st.bufB (by omega) (by omega)] at hdm
    refine ⟨_, by ecancel, fun dm h => ?_⟩
    rw [wordsAt_rep sp n fNew st.bufA hfL (by omega),
      wordsAt_split_td (sp + 36#32) n st.bufG (by omega) (by omega),
      wordsAt_split_td (sp + 72#32) n st.bufB (by omega) (by omega)]
    ecancel

private theorem fgFrame_split_call2 {sp : BitVec 32} {st : FgState} {R : Mem 32 → Prop}
    {dm₀ : Mem 32} {n : Nat} {gNew : List (BitVec 32)}
    (hwf : st.wf) (hn : n ≤ 9) (hgL : gNew.length = n)
    (hdm : dm₀ =⋆ FgFrame sp { st with ping := !st.ping } ⋆ R) :
    let fPtr := st.pingWord + sp
    let st' : FgState := { st with bufG := replacePrefix n gNew st.bufG, ping := !st.ping }
    ∃ R2,
      (dm₀ =⋆ (WordsAt fPtr (st.fBuf.take n) ⋆ WordsAt (sp + 36#32) (st.bufG.take n)) ⋆ R2) ∧
      (∀ dm, (dm =⋆ (WordsAt fPtr (st.fBuf.take n) ⋆ WordsAt (sp + 36#32) gNew) ⋆ R2) →
        (dm =⋆ FgFrame sp st' ⋆ R)) := by
  have ⟨hA9, hG9, hB9⟩ := hwf
  unfold FgFrame at hdm ⊢
  cases hp : st.ping <;>
    simp only [FgState.pingWord, FgState.fBuf, FgState.modeWord, hp,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hdm ⊢
  · rw [BitVec.zero_add]
    rw [wordsAt_split_td sp n st.bufA (by omega) (by omega),
      wordsAt_split_td (sp + 36#32) n st.bufG (by omega) (by omega)] at hdm
    refine ⟨_, by ecancel, fun dm h => ?_⟩
    rw [wordsAt_split_td sp n st.bufA (by omega) (by omega),
      wordsAt_rep (sp + 36#32) n gNew st.bufG hgL (by omega)]
    ecancel
  · rw [BitVec.add_comm 72#32 sp]
    rw [wordsAt_split_td (sp + 72#32) n st.bufB (by omega) (by omega),
      wordsAt_split_td (sp + 36#32) n st.bufG (by omega) (by omega)] at hdm
    refine ⟨_, by ecancel, fun dm h => ?_⟩
    rw [wordsAt_split_td (sp + 72#32) n st.bufB (by omega) (by omega),
      wordsAt_rep (sp + 36#32) n gNew st.bufG hgL (by omega)]
    ecancel

private theorem wordsAt_head2_eq {a : BitVec 32} {ws : List (BitVec 32)} (hL : 2 ≤ ws.length) :
    WordsAt a ws = u32 (ws.headD 0#32) a ⋆ u32 ((ws.drop 1).headD 0#32) (a + 4#32) ⋆
      WordsAt (a + 4#32 + 4#32) (ws.drop 2) := by
  match ws, hL with
  | w0 :: w1 :: rest, _ =>
    dsimp only [WordsAt, u32, List.headD, List.drop]
    ac_rfl

private theorem fgFrame_focus_l0 {sp : BitVec 32} {st : FgState} {R : Mem 32 → Prop}
    {dm : Mem 32} (hwf : st.wf) (hdm : dm =⋆ FgFrame sp st ⋆ R) :
    ∃ Rl, dm =⋆
      u32 (st.fBuf.headD 0#32) (st.pingWord + sp) ⋆
      u32 ((st.fBuf.drop 1).headD 0#32) (st.pingWord + sp + 4#32) ⋆
      u32 (st.bufG.headD 0#32) (sp + 36#32) ⋆
      u32 ((st.bufG.drop 1).headD 0#32) (sp + 36#32 + 4#32) ⋆ Rl := by
  have ⟨hA9, hG9, hB9⟩ := hwf
  unfold FgFrame at hdm
  rw [wordsAt_head2_eq (a := sp + 36#32) (ws := st.bufG) (by omega)] at hdm
  cases hp : st.ping <;>
    simp only [FgState.fBuf, FgState.pingWord, hp, Bool.false_eq_true, ↓reduceIte]
  · rw [BitVec.zero_add]
    rw [wordsAt_head2_eq (a := sp) (ws := st.bufA) (by omega)] at hdm
    exact ⟨_, by ecancel⟩
  · rw [BitVec.add_comm 72#32 sp]
    rw [wordsAt_head2_eq (a := sp + 72#32) (ws := st.bufB) (by omega)] at hdm
    exact ⟨_, by ecancel⟩

private theorem bioOff_trans_eq {dm₀ dm₁ : Mem 32} {sh₀ sh₁ sh₂ : BioSharedState}
    (hd : dm₁ = dm₀) (hf : sh₁.filter = sh₀.filter)
    (h1 : bioOffDmemPreserved 3 dm₀ sh₀ sh₁) (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) :
    bioOffDmemPreserved 3 dm₀ sh₀ sh₂ :=
  bioOffDmemPreserved_trans'' (fun _ => by rw [hd]) hf h1 h2

private theorem bioOff_refl {dm : Mem 32} {sh : BioSharedState} :
    bioOffDmemPreserved 3 dm sh sh :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Final Round Wave (`st.rem = 1`, `0x08b8 .. 0x095c` -> `ret`):**
runs Phase A (master: `divsteps_n` + push 4w to `x17`; worker: pop 4w from `x19`),
jumps to `.Lfgw_last` (`0x0944`), runs `sg_update_fg` (`t1 = 2`, 3 limbs), pushes top sign word
`a5` to `x17`, reloads `ra` from `128(sp)`, and returns to `st.ra`. -/
theorem fgWorkerLast_io {sp : BitVec 32} {st : FgState}
    {uIn vIn qIn rIn : BitVec 32} {es1 rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1116))
    (hspAl : isAligned .W32 sp = true) (hraEven : st.ra.getLsbD 0 = false)
    (hstWf : st.wf) (hrem : st.rem = 1)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ FgFrame sp st ⋆ R)
    (hf1 : (shared₀.fifos.get 1).entries = es1)
    (hcap1 : es1.length + (if st.mode then 5 else 1) ≤ 8)
    (hpop3 : st.mode = false → (shared₀.fifos.get 3).entries = [uIn, vIn, qIn, rIn] ++ rest3) :
    let res := fgLastStep st (uIn, vIn, qIn, rIn)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fgLastPcs st.mode).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' res.2.1 (fgLastPcs st.mode)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (st.ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ FgFrame sp res.1 ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .ra = st.ra ∧
      (shared'.fifos.get 1).entries =
        (if st.mode then es1 ++ [res.1.u, res.1.v, res.1.q, res.1.r, res.2.2] else es1 ++
          [res.2.2]) ∧
      (st.mode = false → (shared'.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → (st.mode = true ∨ f ≠ 3) → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro res
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cLastPre, cJalSg, cPushA5, cLwRa, cRet⟩ :=
    c3_fgLoop_chks
  have hPhaseA :=
    fgWorkerPhaseA_io hrel₀ hlocal₀ hpc₀ hspAl hstWf (by omega) (by omega) hsp hmem hf1
      (fun hm => by rw [hm] at hcap1; simp only [↓reduceIte] at hcap1; omega) hpop3
  dsimp only [res, fgLastStep] at hPhaseA ⊢
  generalize divstepsNSwar st.delta (st.fBuf.headD 0#32) (st.bufG.headD 0#32) = ds at hPhaseA ⊢
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, _, _, hf1_1, hf3_1, hev1, hfl1, hdom1,
    hoff1⟩ := hPhaseA
  have hpc1' : ks1.pc = pc2 1186 := by
    rw [hpc1, hrem]
    rfl
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  let d' := if st.mode then ds.1 else st.delta
  let u' := if st.mode then ds.2.1 else uIn
  let v' := if st.mode then ds.2.2.1 else vIn
  let q' := if st.mode then ds.2.2.2.1 else qIn
  let r' := if st.mode then ds.2.2.2.2 else rIn
  let dsRa' := if st.mode then bv32 (2 * 1124) else st.dsRa
  let stA : FgState :=
    { st with u := u', v := v', q := q', r := r', rem := st.rem - 1, delta := d', dsRa := dsRa' }
  have hdm1F : ks1.data.dmem =⋆ FgFrame sp stA ⋆ R := hdm1
  let dstPtr := (st.pingWord ^^^ 72#32) + sp
  let fPtr := st.pingWord + sp
  obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, ha0_2, ha1_2, ha2_2, hs0_2, hs1_2, ht1_2, hsp2⟩, _,
    hoff2⟩ :=
    step_pureSL hR1 hloc1 hpc1' cLastPre (P := fun ms =>
      ms.pc = pc2 1195 ∧ ms.data.dmem = ks1.data.dmem ∧
      ms.data.regs.get .a0 = dstPtr ∧ ms.data.regs.get .a1 = fPtr ∧
      ms.data.regs.get .a2 = sp + 36#32 ∧ ms.data.regs.get .s0 = u' ∧
      ms.data.regs.get .s1 = v' ∧ ms.data.regs.get .t1 = 2#32 ∧ ms.data.regs.get .sp = sp) (by
      unfold fgLastPreBody
      clear hdm1; unfold FgFrame at hdm1F
      have hpEq : stA.pingWord = st.pingWord := rfl
      rw [hpEq] at hdm1F; dsimp only [stA] at hdm1F
      refine sl_lw_at (v := st.pingWord) (a := sp + 140#32) (by rw [hsp1]; rfl)
        (by ec_m ks1.data.dmem) (isAligned_w32_add hspAl 140 (by decide)) ?_
      rintro _ rfl
      refine sl_xori (v := st.pingWord ^^^ 72#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_add (v := dstPtr) (by rget_simp; rw [hsp1]) ?_
      rintro _ rfl
      refine sl_add (v := fPtr) (by rget_simp; rw [hsp1]) ?_
      rintro _ rfl
      refine sl_addi (v := sp + 36#32) (by rget_simp; rw [hsp1]; rfl) ?_
      rintro _ rfl
      refine sl_lw_at (v := u') (a := sp + 108#32) (by rget_simp; rw [hsp1]; rfl)
        (by ec_m ks1.data.dmem) (isAligned_w32_add hspAl 108 (by decide)) ?_
      rintro _ rfl
      refine sl_lw_at (v := v') (a := sp + 112#32) (by rget_simp; rw [hsp1]; rfl)
        (by ec_m ks1.data.dmem) (isAligned_w32_add hspAl 112 (by decide)) ?_
      rintro _ rfl
      refine sl_addi (v := 2#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp, by rget_simp,
        by rget_simp, by rget_simp, by rget_simp, by rget_simp; exact hsp1⟩, by sl_pcs⟩)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := hdm2 ▸ hloc1
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hr3, hdm3, _, hoff3⟩ :=
    step_pureJal hR2 hloc2 hpc2 cJalSg (tgtOff := 2 * 900) (by decide) (by decide)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := hdm3 ▸ hloc2
  let sgRes := sgUpdateFgWords u' v' (st.fBuf.take 3) (st.bufG.take 3)
  have hTake3F : (st.fBuf.take 3).length = 3 := by
    cases h : st.ping <;> simp [FgState.fBuf, h, hstWf.1, hstWf.2.2]
  have hTake3N : (st.fNextBuf.take 3).length = 3 := by
    cases h : st.ping <;> simp [FgState.fNextBuf, h, hstWf.1, hstWf.2.2]
  have hTake3G : (st.bufG.take 3).length = 3 := by simp [hstWf.2.1]
  have hSgL : sgRes.1.length = 3 :=
    (sgUpdateFgWords_len u' v' _ _ (by intro h; rw [h] at hTake3F; simp at hTake3F)
      (by omega)).trans hTake3F
  obtain ⟨R3, hMem3, hJoin3⟩ :=
    fgFrame_split_call1 (st := stA) (n := 3) (fNew := sgRes.1) hstWf (by omega) hSgL
      (hdm3 ▸ hdm2 ▸ hdm1F)
  have hfBufA : stA.fBuf = st.fBuf := rfl
  have hfNextA : stA.fNextBuf = st.fNextBuf := rfl
  have hpA : stA.pingWord = st.pingWord := rfl
  rw [hfBufA, hpA] at hMem3 hJoin3
  rw [hfNextA] at hMem3
  dsimp only [stA] at hMem3 hJoin3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hdm4, ha5_4, hsp4, _, _, hdom4, hoff4⟩ :=
    sgUpdateFg_io false (outPtr := dstPtr) (fPtr := fPtr) (gPtr := sp + 36#32)
      (s0 := u') (s1 := v') (sp := sp) (ra := bv32 (2 * 1196)) (x26 := ks3.data.regs.get .x26)
      (f := st.fBuf.take 3) (g := st.bufG.take 3) (outOlds := st.fNextBuf.take 3) (R := R3)
      hR3 hloc3 hpc3 (dstPtr_al hspAl) (fPtr_al hspAl) (isAligned_w32_add hspAl 36 (by decide))
      (by decide) (by omega) (by omega) (by omega) (fun h => by cases h) (fun _ => by omega)
      (by rw [hr3]; rget_simp; exact ha0_2) (by rw [hr3]; rget_simp; exact ha1_2)
      (by rw [hr3]; rget_simp; exact ha2_2) (by rw [hr3]; rget_simp; exact hs0_2)
      (by rw [hr3]; rget_simp; exact hs1_2) (by rw [hr3]; rget_simp; rw [ht1_2, hTake3F])
      (by rw [hr3]; rget_simp; exact hsp2) (by rw [hr3]; rget_simp; decide) rfl
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hMem3)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hdm4' := hJoin3 ks4.data.dmem (by simpa only [Bool.false_eq_true, ↓reduceIte] using hdm4)
  have hloc4 := bioLocalSramDom_of_iff hloc3 hdom4
  let es1Pre := if st.mode then es1 ++ [u', v', q', r'] else es1
  have hf4_1 : (sh4.fifos.get 1).entries = es1Pre := by
    rw [hsh4f, hsh3f, hsh2f]
    cases hm : st.mode <;> simp only [es1Pre, hm, Bool.false_eq_true, ↓reduceIte]
    · rw [(hf3_1 hm).2 1 (by decide)]
      exact hf1
    · exact (hf1_1 hm).1
  have hcap4 : es1Pre.length < 8 := by
    cases hm : st.mode <;> simp only [es1Pre, hm, Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_cons, List.length_nil] at hcap1 ⊢ <;> omega
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hd5, hf5, hf5o, hev5, hfl5, hoff5⟩ :=
    step_pushFifo_ex (v := sgRes.2) hR4 (by rw [hpc4]; decide) (Or.inl rfl) cPushA5
      (by decide) ha5_4 hf4_1 hcap4
  have hdm5 : ks5.data.dmem = ks4.data.dmem := congrArg MachineData.dmem hd5
  have hr5 : ks5.data.regs = ks4.data.regs := congrArg MachineData.regs hd5
  have hloc5 : BioLocalSramDom ks5.data.dmem := hdm5 ▸ hloc4
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, hra6, hsp6⟩, _, hoff6⟩ :=
    step_pureSL hR5 hloc5 hpc5 cLwRa (P := fun ms =>
      ms.pc = pc2 1198 ∧ ms.data.dmem = ks4.data.dmem ∧
      ms.data.regs.get .ra = st.ra ∧ ms.data.regs.get .sp = sp) (by
      unfold FgFrame at hdm4'; dsimp only [stA] at hdm4'
      refine sl_lw_at (v := st.ra) (a := sp + 128#32) (by rw [hr5, hsp4]; rfl)
        (by rw [hdm5]; ecancel) (isAligned_w32_add hspAl 128 (by decide)) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm5, by rget_simp, by rget_simp; rw [hr5]; exact hsp4⟩,
        by sl_pcs⟩)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 : BioLocalSramDom ks6.data.dmem := hdm6 ▸ hloc4
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hd7, _, hoff7⟩ :=
    step_pureJr hR6 hloc6 hpc6 cRet hra6 hraEven
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6) hE7
  have hPcs : ((((((fgPhaseAPcs st.mode ++ blockPcs 0#32 (2 * 1186) fgLastPreBody) ++
      [bv32 (2 * 1195)]) ++ sgUpdateFgPcs ((st.fBuf.take 3).length - 1)) ++
      [bv32 (2 * 1196)]) ++ blockPcs 0#32 (2 * 1197) [(2, ⟨.LW .ra ⟨.sp, .int64 128⟩⟩)]) ++
      [bv32 (2 * 1198)]) = fgLastPcs st.mode := by
    rw [hTake3F]; simp only [fgLastPcs, blockPcs, BitVec.zero_add,
      List.append_assoc, List.cons_append, List.nil_append]
  have d4 : ∀ a, a ∈ ks4.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by
    rw [hdom4 a, hdm3, hdm2, hdom1 a]
  have f5 : sh5.filter = shared₀.filter := by rw [hfl5, hsh4fl, hsh3fl, hsh2fl, hfl1]
  have hoffAll : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh7 :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm6, d4 a]) (by rw [hsh6fl, f5])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, d4 a]) f5
        (bioOffDmemPreserved_trans'' d4 (by rw [hsh4fl, hsh3fl, hsh2fl, hfl1])
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm3, hdm2, hdom1 a])
            (by rw [hsh3fl, hsh2fl, hfl1])
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdom1 a]) (by rw [hsh2fl, hfl1])
              (bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2) hoff3) hoff4) hoff5) hoff6) hoff7
  refine ⟨c7, sh7, ks7, fun clks hlen => ?_, hR7, hpc7, ?_,
    by rw [congrArg MachineData.regs hd7]; exact hsp6,
    by rw [congrArg MachineData.regs hd7]; exact hra6,
    ?_, ?_, ?_, by rw [hsh7e, hsh6e, hev5, hsh4e, hsh3e, hsh2e, hev1],
    by rw [hsh7fl, hsh6fl, f5],
    fun a => by rw [congrArg MachineData.dmem hd7, hdm6, d4 a], hoffAll⟩
  · have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
    cases hm : st.mode <;>
      simpa only [hm, Bool.false_eq_true, ↓reduceIte, u', v', q', r', sgRes,
        List.cons_append, List.nil_append] using h
  · rw [congrArg MachineData.dmem hd7, hdm6]
    cases hm : st.mode <;>
      simpa only [hm, hrem, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, stA, sgRes,
        d', u', v', q', r', dsRa'] using hdm4'
  · rw [hsh7f, hsh6f, hf5]
    cases hm : st.mode <;> simp only [es1Pre, hm, Bool.false_eq_true, ↓reduceIte, sgRes,
      u', v', q', r', List.append_assoc, List.cons_append, List.nil_append]
  · intro hm
    rw [hsh7f, hsh6f, hf5o 3 (by decide), hsh4f, hsh3f, hsh2f]
    exact (hf3_1 hm).1
  · intro f hf1' h3
    rw [hsh7f, hsh6f, hf5o f hf1', hsh4f, hsh3f, hsh2f]
    cases hm : st.mode
    · rcases h3 with h | hne3
      · simp [hm] at h
      · exact (hf3_1 hm).2 f hne3
    · exact (hf1_1 hm).2 f hf1'

private theorem fgWorkerRound_limb0_io {sp : BitVec 32} {stA : FgState}
    {es1 rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {c1 : BioCoreState} {sh1 : BioSharedState} {ks1 : MachineState 32}
    (hR1 : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c1 sh1 ks1)
    (hloc1 : BioLocalSramDom ks1.data.dmem) (hpc1' : ks1.pc = pc2 1144)
    (hspAl : isAligned .W32 sp = true) (hstWf : stA.wf)
    (hsp1 : ks1.data.regs.get .sp = sp)
    (hs0_1 : ks1.data.regs.get .s0 = stA.u) (hs1_1 : ks1.data.regs.get .s1 = stA.v)
    (hdm1 : ks1.data.dmem =⋆ FgFrame sp stA ⋆ R)
    (hcap1 : es1.length + (if stA.mode then 4 else 2) ≤ 8)
    (hf1_1 : stA.mode = true → (sh1.fifos.get 1).entries = es1 ++ [stA.u, stA.v, stA.q, stA.r])
    (hf3_1 : stA.mode = false → (sh1.fifos.get 3).entries = rest3 ∧
      (sh1.fifos.get 1).entries = es1) :
    let f0 := stA.fBuf.headD 0#32; let f1 := (stA.fBuf.drop 1).headD 0#32
    let g0 := stA.bufG.headD 0#32; let g1 := (stA.bufG.drop 1).headD 0#32
    let ops2 : List BioIoOp :=
      if stA.mode then []
      else [.fifoPush 1 (sgLimb0Word stA.u stA.v f0 f1 g0 g1),
            .fifoPush 1 (sgLimb0Word stA.q stA.r f0 f1 g0 g1)]
    let l0Pcs : List (BitVec 32) :=
      if stA.mode then []
      else blockPcs 0#32 (2 * 1146) fgLimb0Pre1Body ++ [bv32 (2 * 1149)] ++ sgLimb0Pcs ++
        [bv32 (2 * 1150)] ++ blockPcs 0#32 (2 * 1151) fgLimb0Pre2Body ++
        [bv32 (2 * 1153)] ++ sgLimb0Pcs ++ [bv32 (2 * 1154)]
    let pcs :=
      (blockPcs 0#32 (2 * 1144) [(2, ⟨.LW .a3 ⟨.sp, .int64 132⟩⟩)] ++ [bv32 (2 * 1145)]) ++ l0Pcs
    ∃ (c4 : BioCoreState) (sh4 : BioSharedState) (ks4 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 c1 sh1 clks c4 sh4 ops2 pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c4 sh4 ks4 ∧
      ks4.pc = pc2 1155 ∧ ks4.data.dmem = ks1.data.dmem ∧ ks4.data.regs.get .sp = sp ∧
      (sh4.fifos.get 1).entries =
        (if stA.mode then es1 ++ [stA.u, stA.v, stA.q, stA.r]
         else es1 ++ [sgLimb0Word stA.u stA.v f0 f1 g0 g1,
                      sgLimb0Word stA.q stA.r f0 f1 g0 g1]) ∧
      (stA.mode = false → (sh4.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → sh4.fifos.get f = sh1.fifos.get f) ∧
      sh4.eventBits = sh1.eventBits ∧ sh4.filter = sh1.filter ∧
      bioOffDmemPreserved 3 ks1.data.dmem sh1 sh4 := by
  intro f0 f1 g0 g1 ops2 l0Pcs pcs
  obtain ⟨cLwM, cBneM, cL0Pre1, cJalL0a, cPushL0a, cL0Pre2, cJalL0b, cPushL0b, _⟩ := c3_fgLoop_chks
  obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, ha3_2, hsp2, hs0_2, hs1_2⟩, _, hoff2⟩ :=
    step_pureSL hR1 hloc1 hpc1' cLwM (P := fun ms =>
      ms.pc = pc2 1145 ∧ ms.data.dmem = ks1.data.dmem ∧ ms.data.regs.get .a3 = stA.modeWord ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .s0 = stA.u ∧ ms.data.regs.get .s1 = stA.v) (by
      unfold FgFrame at hdm1
      refine sl_lw_at (v := stA.modeWord) (a := sp + 132#32) (by rw [hsp1]; rfl)
        (by ec_m ks1.data.dmem) (isAligned_w32_add hspAl 132 (by decide)) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp; exact hsp1,
        by rget_simp; exact hs0_1, by rget_simp; exact hs1_1⟩, by sl_pcs⟩)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := hdm2 ▸ hloc1
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
    step_pureBne hR2 hloc2 hpc2 cBneM (tgtOff := 2 * 1155) (by decide) (by decide)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hr3 : ks3.data.regs = ks2.data.regs := congrArg MachineData.regs hd3
  have hdm3 : ks3.data.dmem = ks1.data.dmem := (congrArg MachineData.dmem hd3).trans hdm2
  have hloc3 : BioLocalSramDom ks3.data.dmem := hdm3 ▸ hloc1
  let fPtr := stA.pingWord + sp
  have hL0 : ∃ c4 sh4 ks4,
      (∀ clks : List (BitVec 30), clks.length = l0Pcs.length →
        CoreIoExec 3 c3 sh3 clks c4 sh4 ops2 l0Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c4 sh4 ks4 ∧
      ks4.pc = pc2 1155 ∧ ks4.data.dmem = ks1.data.dmem ∧ ks4.data.regs.get .sp = sp ∧
      (sh4.fifos.get 1).entries =
        (if stA.mode then es1 ++ [stA.u, stA.v, stA.q, stA.r]
         else es1 ++ [sgLimb0Word stA.u stA.v f0 f1 g0 g1,
                      sgLimb0Word stA.q stA.r f0 f1 g0 g1]) ∧
      (stA.mode = false → (sh4.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → sh4.fifos.get f = sh1.fifos.get f) ∧
      sh4.eventBits = sh1.eventBits ∧ sh4.filter = sh1.filter ∧
      bioOffDmemPreserved 3 ks3.data.dmem sh3 sh4 := by
    cases hm : stA.mode
    · have hpc3' : ks3.pc = pc2 1146 := by
        rw [hpc3, ha3_2, show stA.modeWord = 0#32 by simp [FgState.modeWord, hm], RegFile.get_x0]
        rfl
      obtain ⟨Rl0, hMl0⟩ := fgFrame_focus_l0 hstWf hdm1
      obtain ⟨c3a, sh3a, ks3a, hE3a, hR3a, ⟨hpc3a, hdm3a, ha1_3a, ha2_3a, hs0_3a, hs1_3a, hsp3a⟩,
        _, hoff3a⟩ :=
        step_pureSL hR3 hloc3 hpc3' cL0Pre1 (P := fun ms =>
          ms.pc = pc2 1149 ∧ ms.data.dmem = ks1.data.dmem ∧
          ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = sp + 36#32 ∧
          ms.data.regs.get .s0 = stA.u ∧ ms.data.regs.get .s1 = stA.v ∧
          ms.data.regs.get .sp = sp) (by
          unfold fgLimb0Pre1Body
          unfold FgFrame at hdm1
          refine sl_lw_at (v := stA.pingWord) (a := sp + 140#32) (by rw [hr3, hsp2]; rfl)
            (by rw [hdm3]; ecancel) (isAligned_w32_add hspAl 140 (by decide)) ?_
          rintro _ rfl
          refine sl_add (v := fPtr) (by rget_simp; rw [hr3, hsp2]) ?_
          rintro _ rfl
          refine sl_addi (v := sp + 36#32) (by rget_simp; rw [hr3, hsp2]; rfl) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨⟨rfl, hdm3, by rget_simp, by rget_simp,
            by rget_simp; rw [hr3]; exact hs0_2, by rget_simp; rw [hr3]; exact hs1_2,
            by rget_simp; rw [hr3]; exact hsp2⟩, by sl_pcs⟩)
      have ⟨hsh3af, hsh3ae, hsh3afl⟩ := coreIoExec_comm_nil hE3a
      have hloc3a : BioLocalSramDom ks3a.data.dmem := hdm3a ▸ hloc1
      obtain ⟨c3b, sh3b, ks3b, hE3b, hR3b, hpc3b, hr3b, hdm3b, _, hoff3b⟩ :=
        step_pureJal hR3a hloc3a hpc3a cJalL0a (tgtOff := 2 * 872) (by decide) (by decide)
      have ⟨hsh3bf, hsh3be, hsh3bfl⟩ := coreIoExec_comm_nil hE3b
      have hloc3b : BioLocalSramDom ks3b.data.dmem := hdm3b ▸ hloc3a
      obtain ⟨c3c, sh3c, ks3c, hE3c, hR3c, hpc3c, hdm3c, ha3_3c, ha1_3c, ha2_3c, _, _, hsp3c, _,
        hoff3c⟩ :=
        sgLimb0_io (fPtr := fPtr) (gPtr := sp + 36#32) (s0 := stA.u) (s1 := stA.v) (sp := sp)
          (ra := bv32 (2 * 1150)) (R := Rl0)
          hR3b hloc3b hpc3b (fPtr_al hspAl) (isAligned_w32_add hspAl 36 (by decide)) (by decide)
          (by rw [hr3b]; rget_simp; exact ha1_3a) (by rw [hr3b]; rget_simp; exact ha2_3a)
          (by rw [hr3b]; rget_simp; exact hs0_3a) (by rw [hr3b]; rget_simp; exact hs1_3a)
          (by rw [hr3b]; rget_simp; exact hsp3a) (by rw [hr3b]; rget_simp; rfl)
          (by rw [hdm3b, hdm3a]; exact hMl0)
      have ⟨hsh3cf, hsh3ce, hsh3cfl⟩ := coreIoExec_comm_nil hE3c
      have hcapW : es1.length + 2 ≤ 8 := by
        rw [hm] at hcap1
        simp only [Bool.false_eq_true, ↓reduceIte] at hcap1
        exact hcap1
      obtain ⟨c3d, sh3d, ks3d, hE3d, hR3d, hpc3d, hd3d, hf3d, hf3do, hev3d, hfl3d, hoff3d⟩ :=
        step_pushFifo_ex (v := sgLimb0Word stA.u stA.v f0 f1 g0 g1) (es := es1)
          hR3c (by rw [hpc3c]; decide) (Or.inl rfl) cPushL0a (by decide) ha3_3c
          (by rw [hsh3cf, hsh3bf, hsh3af, hsh3f, hsh2f]; exact (hf3_1 hm).2) (by omega)
      have hdm3d : ks3d.data.dmem = ks1.data.dmem :=
        (congrArg MachineData.dmem hd3d).trans (hdm3c.trans (hdm3b.trans hdm3a))
      have hr3d : ks3d.data.regs = ks3c.data.regs := congrArg MachineData.regs hd3d
      have hloc3d : BioLocalSramDom ks3d.data.dmem := hdm3d ▸ hloc1
      obtain ⟨c3e, sh3e, ks3e, hE3e, hR3e, ⟨hpc3e, hdm3e, ha1_3e, ha2_3e, hs0_3e, hs1_3e, hsp3e⟩,
        _, hoff3e⟩ :=
        step_pureSL hR3d hloc3d hpc3d cL0Pre2 (P := fun ms =>
          ms.pc = pc2 1153 ∧ ms.data.dmem = ks1.data.dmem ∧
          ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = sp + 36#32 ∧
          ms.data.regs.get .s0 = stA.q ∧ ms.data.regs.get .s1 = stA.r ∧
          ms.data.regs.get .sp = sp) (by
          unfold fgLimb0Pre2Body
          unfold FgFrame at hdm1
          refine sl_lw_at (v := stA.q) (a := sp + 116#32) (by rw [hr3d, hsp3c]; rfl)
            (by rw [hdm3d]; ecancel) (isAligned_w32_add hspAl 116 (by decide)) ?_
          rintro _ rfl
          refine sl_lw_at (v := stA.r) (a := sp + 120#32) (by rget_simp; rw [hr3d, hsp3c]; rfl)
            (by rw [hdm3d]; ecancel) (isAligned_w32_add hspAl 120 (by decide)) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨⟨rfl, hdm3d, by rget_simp; rw [hr3d]; exact ha1_3c,
            by rget_simp; rw [hr3d]; exact ha2_3c, by rget_simp, by rget_simp,
            by rget_simp; rw [hr3d]; exact hsp3c⟩, by sl_pcs⟩)
      have ⟨hsh3ef, hsh3ee, hsh3efl⟩ := coreIoExec_comm_nil hE3e
      have hloc3e : BioLocalSramDom ks3e.data.dmem := hdm3e ▸ hloc1
      obtain ⟨c3f, sh3f, ks3f, hE3f, hR3f, hpc3f, hr3f, hdm3f, _, hoff3f⟩ :=
        step_pureJal hR3e hloc3e hpc3e cJalL0b (tgtOff := 2 * 872) (by decide) (by decide)
      have ⟨hsh3ff, hsh3fe, hsh3ffl⟩ := coreIoExec_comm_nil hE3f
      have hloc3f : BioLocalSramDom ks3f.data.dmem := hdm3f ▸ hloc3e
      obtain ⟨c3g, sh3g, ks3g, hE3g, hR3g, hpc3g, hdm3g, ha3_3g, _, _, _, _, hsp3g, _, hoff3g⟩ :=
        sgLimb0_io (fPtr := fPtr) (gPtr := sp + 36#32) (s0 := stA.q) (s1 := stA.r) (sp := sp)
          (ra := bv32 (2 * 1154)) (R := Rl0)
          hR3f hloc3f hpc3f (fPtr_al hspAl) (isAligned_w32_add hspAl 36 (by decide)) (by decide)
          (by rw [hr3f]; rget_simp; exact ha1_3e) (by rw [hr3f]; rget_simp; exact ha2_3e)
          (by rw [hr3f]; rget_simp; exact hs0_3e) (by rw [hr3f]; rget_simp; exact hs1_3e)
          (by rw [hr3f]; rget_simp; exact hsp3e) (by rw [hr3f]; rget_simp; rfl)
          (by rw [hdm3f, hdm3e]; exact hMl0)
      have ⟨hsh3gf, hsh3ge, hsh3gfl⟩ := coreIoExec_comm_nil hE3g
      obtain ⟨c3h, sh3h, ks3h, hE3h, hR3h, hpc3h, hd3h, hf3h, hf3ho, hev3h, hfl3h, hoff3h⟩ :=
        step_pushFifo_ex (v := sgLimb0Word stA.q stA.r f0 f1 g0 g1)
          (es := es1 ++ [sgLimb0Word stA.u stA.v f0 f1 g0 g1]) hR3g (by rw [hpc3g]; decide)
          (Or.inl rfl) cPushL0b (by decide) ha3_3g (by rw [hsh3gf, hsh3ff, hsh3ef]; exact hf3d)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      have hEl0 := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR
        (coreIoExec_chain_nilR (coreIoExec_chain_nilL (coreIoExec_chain_nilR
          (coreIoExec_chain_nilR hE3a hE3b) hE3c) hE3d) hE3e) hE3f) hE3g) hE3h
      have hPl0 : (((((((blockPcs 0#32 (2 * 1146) fgLimb0Pre1Body ++ [bv32 (2 * 1149)]) ++
          sgLimb0Pcs) ++ [bv32 (2 * 1150)]) ++ blockPcs 0#32 (2 * 1151) fgLimb0Pre2Body) ++
          [bv32 (2 * 1153)]) ++ sgLimb0Pcs) ++ [bv32 (2 * 1154)]) = l0Pcs := by
        simp only [l0Pcs, hm, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      have fb : sh3b.filter = sh3.filter := by rw [hsh3bfl, hsh3afl]
      have fc : sh3c.filter = sh3.filter := by rw [hsh3cfl, fb]
      have fd : sh3d.filter = sh3.filter := by rw [hfl3d, fc]
      have fe : sh3e.filter = sh3.filter := by rw [hsh3efl, fd]
      have ff : sh3f.filter = sh3.filter := by rw [hsh3ffl, fe]
      have hoffL0 : bioOffDmemPreserved 3 ks3.data.dmem sh3 sh3h :=
        bioOff_trans_eq (by rw [hdm3g, hdm3f, hdm3e, hdm3]) (by rw [hsh3gfl, ff])
          (bioOff_trans_eq (by rw [hdm3f, hdm3e, hdm3]) ff
            (bioOff_trans_eq (by rw [hdm3e, hdm3]) fe
              (bioOff_trans_eq (by rw [hdm3d, hdm3]) fd
                (bioOff_trans_eq (by rw [hdm3c, hdm3b, hdm3a, hdm3]) fc
                  (bioOff_trans_eq (by rw [hdm3b, hdm3a, hdm3]) fb
                    (bioOff_trans_eq (by rw [hdm3a, hdm3]) hsh3afl hoff3a hoff3b)
                    hoff3c) hoff3d) hoff3e) hoff3f) hoff3g) hoff3h
      refine ⟨c3h, sh3h, ks3h, fun clks hlen => ?_, hR3h, hpc3h,
        by rw [congrArg MachineData.dmem hd3h, hdm3g, hdm3f, hdm3e],
        by rw [congrArg MachineData.regs hd3h]; exact hsp3g,
        by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hf3h, List.append_assoc]; rfl,
        fun _ => by
          rw [hf3ho 3 (by decide), hsh3gf, hsh3ff, hsh3ef, hf3do 3 (by decide),
            hsh3cf, hsh3bf, hsh3af, hsh3f, hsh2f]
          exact (hf3_1 hm).1,
        fun f hf1' => by
          rw [hf3ho f hf1', hsh3gf, hsh3ff, hsh3ef, hf3do f hf1',
            hsh3cf, hsh3bf, hsh3af, hsh3f, hsh2f],
        by rw [hev3h, hsh3ge, hsh3fe, hsh3ee, hev3d, hsh3ce, hsh3be, hsh3ae, hsh3e, hsh2e],
        by rw [hfl3h, hsh3gfl, ff, hsh3fl, hsh2fl], hoffL0⟩
      simpa only [ops2, hm, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        using coreIoExec_castPcs (hEl0 clks (by rw [hPl0]; exact hlen)) hPl0
    · have hpc3' : ks3.pc = pc2 1155 := by
        rw [hpc3, ha3_2, show stA.modeWord = 1#32 by simp [FgState.modeWord, hm], RegFile.get_x0]
        rfl
      exact ⟨c3, sh3, ks3, fun clks hlen => by
          simp only [l0Pcs, hm, ↓reduceIte, List.length_nil] at hlen
          match clks, hlen with
          | [], _ => simpa only [ops2, l0Pcs, hm, ↓reduceIte] using CoreIoExec.refl 3 c3 sh3,
        hR3, hpc3', hdm3, by rw [hr3]; exact hsp2,
        by simp only [↓reduceIte]; rw [hsh3f, hsh2f]; exact hf1_1 hm,
        fun hf => absurd hf (by simp), fun _ _ => by rw [hsh3f, hsh2f],
        by rw [hsh3e, hsh2e], by rw [hsh3fl, hsh2fl], bioOff_refl⟩
  obtain ⟨c4, sh4, ks4, hEL0, hR4, hpc4, hdm4, hsp4, hf4_1, hf4_3, hf4_o, hev4, hfl4, hoff4⟩ := hL0
  exact ⟨c4, sh4, ks4, coreIoExec_chain_nilL (coreIoExec_chain_nilR hE2 hE3) hEL0,
    hR4, hpc4, hdm4, hsp4, hf4_1, hf4_3, hf4_o, hev4, hfl4,
    bioOff_trans_eq hdm3 (by rw [hsh3fl, hsh2fl]) (bioOff_trans_eq hdm2 hsh2fl hoff2 hoff3) hoff4⟩

private theorem fgWorkerRound_shrink_io {sp : BitVec 32} {stA : FgState} {R : Mem 32 → Prop}
    {c4 : BioCoreState} {sh4 : BioSharedState} {ks4 : MachineState 32}
    (hR4 : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c4 sh4 ks4)
    (hloc4 : BioLocalSramDom ks4.data.dmem) (hpc4 : ks4.pc = pc2 1155)
    (hspAl : isAligned .W32 sp = true) (hrem1 : 1 ≤ stA.rem) (hrem19 : stA.rem ≤ 19)
    (hsp4 : ks4.data.regs.get .sp = sp) (hdm4 : ks4.data.dmem =⋆ FgFrame sp stA ⋆ R) :
    let t1 := fgShrinkT1 stA.rem
    let shTailPcs := if 11 ≤ stA.rem then [] else blockPcs 0#32 (2 * 1160) fgShrinkSmallBody
    let pcs := (blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [bv32 (2 * 1158)]) ++ shTailPcs
    ∃ (c7 : BioCoreState) (sh7 : BioSharedState) (ks7 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 c4 sh4 clks c7 sh7 [] pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c7 sh7 ks7 ∧
      ks7.pc = pc2 1164 ∧ ks7.data.dmem = ks4.data.dmem ∧
      ks7.data.regs.get .t1 = bv32 t1 ∧ ks7.data.regs.get .sp = sp ∧
      sh7.fifos = sh4.fifos ∧ sh7.eventBits = sh4.eventBits ∧ sh7.filter = sh4.filter ∧
      bioOffDmemPreserved 3 ks4.data.dmem sh4 sh7 := by
  intro t1 shTailPcs pcs
  obtain ⟨_, _, _, _, _, _, _, _, cShPre, cBgeSh, cShSm, _⟩ := c3_fgLoop_chks
  obtain ⟨c5, sh5, ks5, hE5, hR5, ⟨hpc5, hdm5, ha3_5, ht1_5, ha4_5, hsp5⟩, _, hoff5⟩ :=
    step_pureSL hR4 hloc4 hpc4 cShPre (P := fun ms =>
      ms.pc = pc2 1158 ∧ ms.data.dmem = ks4.data.dmem ∧
      ms.data.regs.get .a3 = bv32 stA.rem ∧ ms.data.regs.get .t1 = 8#32 ∧
      ms.data.regs.get .a4 = 11#32 ∧ ms.data.regs.get .sp = sp) (by
      unfold fgShrinkPreBody
      unfold FgFrame at hdm4
      refine sl_lw_at (v := bv32 stA.rem) (a := sp + 124#32) (by rw [hsp4]; rfl)
        (by ec_m ks4.data.dmem) (isAligned_w32_add hspAl 124 (by decide)) ?_
      rintro _ rfl
      refine sl_addi (v := 8#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := 11#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp, by rget_simp,
        by rget_simp; exact hsp4⟩, by sl_pcs⟩)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem := hdm5 ▸ hloc4
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, hd6, _, hoff6⟩ :=
    step_pureBge hR5 hloc5 hpc5 cBgeSh (tgtOff := 2 * 1164) (by decide) (by decide)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hr6 : ks6.data.regs = ks5.data.regs := congrArg MachineData.regs hd6
  have hdm6 : ks6.data.dmem = ks4.data.dmem := (congrArg MachineData.dmem hd6).trans hdm5
  have hloc6 : BioLocalSramDom ks6.data.dmem := hdm6 ▸ hloc4
  have hSh : ∃ c7 sh7 ks7,
      (∀ clks : List (BitVec 30), clks.length = shTailPcs.length →
        CoreIoExec 3 c6 sh6 clks c7 sh7 [] shTailPcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c7 sh7 ks7 ∧
      ks7.pc = pc2 1164 ∧ ks7.data.dmem = ks4.data.dmem ∧
      ks7.data.regs.get .t1 = bv32 t1 ∧ ks7.data.regs.get .sp = sp ∧
      sh7.fifos = sh6.fifos ∧ sh7.eventBits = sh6.eventBits ∧ sh7.filter = sh6.filter ∧
      bioOffDmemPreserved 3 ks6.data.dmem sh6 sh7 := by
    by_cases h11 : 11 ≤ stA.rem
    · have hpc6' : ks6.pc = pc2 1164 := by
        rw [hpc6, ha3_5, ha4_5, fgShrink_slt_iff hrem1 hrem19, decide_eq_true h11]
        rfl
      exact ⟨c6, sh6, ks6, fun clks hlen => by
          simp only [shTailPcs, h11, ↓reduceIte, List.length_nil] at hlen
          match clks, hlen with
          | [], _ => simpa only [shTailPcs, h11, ↓reduceIte] using CoreIoExec.refl 3 c6 sh6,
        hR6, hpc6', hdm6, by rw [hr6, ht1_5]; simp [t1, fgShrinkT1, h11], by rw [hr6]; exact hsp5,
        rfl, rfl, rfl, bioOff_refl⟩
    · have hpc6' : ks6.pc = pc2 1160 := by
        rw [hpc6, ha3_5, ha4_5, fgShrink_slt_iff hrem1 hrem19, decide_eq_false h11]
        rfl
      obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, ht1_7, hsp7⟩, _, hoff7⟩ :=
        step_pureSL hR6 hloc6 hpc6' cShSm (P := fun ms =>
          ms.pc = pc2 1164 ∧ ms.data.dmem = ks4.data.dmem ∧
          ms.data.regs.get .t1 = bv32 t1 ∧ ms.data.regs.get .sp = sp) (by
          unfold fgShrinkSmallBody
          refine sl_addi (v := bv32 stA.rem + (1 : Int64).toBitVec.setWidth 32)
            (by rw [hr6, ha3_5]) ?_
          rintro _ rfl
          refine sl_srli (v := (bv32 stA.rem + (1 : Int64).toBitVec.setWidth 32) >>> 1) (by decide)
            (by rget_simp; rfl) ?_
          rintro _ rfl
          refine sl_addi (v := bv32 t1) (by rget_simp; exact fgShrink_small_val hrem1 (by omega)) ?_
          rintro _ rfl
          refine sl_add (v := bv32 t1) (by rget_simp) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨⟨rfl, hdm6,
            by rget_simp, by rget_simp; rw [hr6]; exact hsp5⟩,
            by sl_pcs⟩)
      have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
      exact ⟨c7, sh7, ks7, fun clks hlen => by
          simpa only [shTailPcs, h11, ↓reduceIte] using
            hE7 clks (by simpa only [shTailPcs, h11, ↓reduceIte] using hlen),
        hR7, hpc7, hdm7, ht1_7, hsp7, hsh7f, hsh7e, hsh7fl, hoff7⟩
  obtain ⟨c7, sh7, ks7, hESh, hR7, hpc7, hdm7, ht1_7, hsp7, hsh7f, hsh7e, hsh7fl, hoff7⟩ := hSh
  exact ⟨c7, sh7, ks7, coreIoExec_chain_nilR (coreIoExec_chain_nilR hE5 hE6) hESh,
    hR7, hpc7, hdm7, ht1_7, hsp7, by rw [hsh7f, hsh6f, hsh5f], by rw [hsh7e, hsh6e, hsh5e],
    by rw [hsh7fl, hsh6fl, hsh5fl],
    bioOff_trans_eq hdm6 (by rw [hsh6fl, hsh5fl]) (bioOff_trans_eq hdm5 hsh5fl hoff5 hoff6) hoff7⟩

private theorem fgWorkerRound_updates_io {sp : BitVec 32} {stA : FgState} {R : Mem 32 → Prop}
    {c4 : BioCoreState} {sh4 : BioSharedState} {ks4 : MachineState 32}
    (hR4 : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c4 sh4 ks4)
    (hloc4 : BioLocalSramDom ks4.data.dmem) (hpc4 : ks4.pc = pc2 1155)
    (hspAl : isAligned .W32 sp = true) (hstWf : stA.wf)
    (hrem1 : 1 ≤ stA.rem) (hrem19 : stA.rem ≤ 19)
    (hsp4 : ks4.data.regs.get .sp = sp) (hdm4 : ks4.data.dmem =⋆ FgFrame sp stA ⋆ R) :
    let t1 := fgShrinkT1 stA.rem
    let nLimbs := t1 + 1
    let fNew := (sgUpdateFgWords stA.u stA.v (stA.fBuf.take nLimbs) (stA.bufG.take nLimbs)).1
    let gNew := (sgUpdateFgWords stA.q stA.r (stA.fBuf.take nLimbs) (stA.bufG.take nLimbs)).1
    let stFin : FgState :=
      { stA with
        bufA := if stA.ping then replacePrefix nLimbs fNew stA.bufA else stA.bufA
        bufG := replacePrefix nLimbs gNew stA.bufG
        bufB := if stA.ping then stA.bufB else replacePrefix nLimbs fNew stA.bufB
        ping := !stA.ping }
    let shTailPcs := if 11 ≤ stA.rem then [] else blockPcs 0#32 (2 * 1160) fgShrinkSmallBody
    let pcs :=
      (((((((((blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [bv32 (2 * 1158)]) ++ shTailPcs) ++
      blockPcs 0#32 (2 * 1164) fgCall1PreBody) ++ [bv32 (2 * 1173)]) ++ sgUpdateFgPcs t1) ++
      blockPcs 0#32 (2 * 1174) fgCall2PreBody) ++ [bv32 (2 * 1184)]) ++
      sgUpdateFgPcs t1) ++ [bv32 (2 * 1185)])
    ∃ (c14 : BioCoreState) (sh14 : BioSharedState) (ks14 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 c4 sh4 clks c14 sh14 [] pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c14 sh14 ks14 ∧
      ks14.pc = pc2 1116 ∧ (ks14.data.dmem =⋆ FgFrame sp stFin ⋆ R) ∧
      ks14.data.regs.get .sp = sp ∧
      sh14.fifos = sh4.fifos ∧ sh14.eventBits = sh4.eventBits ∧ sh14.filter = sh4.filter ∧
      (∀ a, a ∈ ks14.data.dmem ↔ a ∈ ks4.data.dmem) ∧
      bioOffDmemPreserved 3 ks4.data.dmem sh4 sh14 := by
  intro t1 nLimbs fNew gNew stFin shTailPcs pcs
  have ⟨hA9, hG9, hB9⟩ := hstWf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cC1Pre, cJalC1, cC2Pre, cJalC2, cJmpLoop, _⟩ :=
    c3_fgLoop_chks
  have ht1B := fgShrinkT1_bounds (rem' := stA.rem) hrem1 hrem19
  have hTakeF : (stA.fBuf.take nLimbs).length = nLimbs := by
    cases h : stA.ping <;> simp [FgState.fBuf, h, hA9, hB9]; all_goals omega
  have hTakeN : (stA.fNextBuf.take nLimbs).length = nLimbs := by
    cases h : stA.ping <;> simp [FgState.fNextBuf, h, hA9, hB9]; all_goals omega
  have hTakeG : (stA.bufG.take nLimbs).length = nLimbs := by
    simp [hG9]
    omega
  have hfNewL : fNew.length = nLimbs :=
    (sgUpdateFgWords_len stA.u stA.v _ _ (by intro h; rw [h] at hTakeF; simp at hTakeF)
      (by omega)).trans hTakeF
  have hgNewL : gNew.length = nLimbs :=
    (sgUpdateFgWords_len stA.q stA.r _ _ (by intro h; rw [h] at hTakeF; simp at hTakeF)
      (by omega)).trans hTakeF
  obtain ⟨c7, sh7, ks7, hESh, hR7, hpc7, hdm7, ht1_7, hsp7, hsh7f, hsh7e, hsh7fl, hoff47⟩ :=
    fgWorkerRound_shrink_io hR4 hloc4 hpc4 hspAl hrem1 hrem19 hsp4 hdm4
  have hloc7 : BioLocalSramDom ks7.data.dmem := hdm7 ▸ hloc4
  let dstPtr := (stA.pingWord ^^^ 72#32) + sp
  let fPtr := stA.pingWord + sp
  obtain ⟨c8, sh8, ks8, hE8, hR8, ⟨hpc8, hdm8, hx26_8, ha0_8, ha1_8, ha2_8, hs0_8, hs1_8, ht1_8,
    hsp8⟩, _, hoff8⟩ :=
    step_pureSL hR7 hloc7 hpc7 cC1Pre (P := fun ms =>
      ms.pc = pc2 1173 ∧ ms.data.dmem = ks4.data.dmem ∧
      ms.data.regs.get .x26 = bv32 t1 ∧ ms.data.regs.get .a0 = dstPtr ∧
      ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = sp + 36#32 ∧
      ms.data.regs.get .s0 = stA.u ∧ ms.data.regs.get .s1 = stA.v ∧
      ms.data.regs.get .t1 = bv32 t1 ∧ ms.data.regs.get .sp = sp) (by
      unfold fgCall1PreBody
      unfold FgFrame at hdm4
      refine sl_add (v := bv32 t1) (by rget_simp; exact ht1_7) ?_
      rintro _ rfl
      refine sl_lw_at (v := stA.pingWord) (a := sp + 140#32) (by rget_simp; rw [hsp7]; rfl)
        (by rw [hdm7]; ecancel) (isAligned_w32_add hspAl 140 (by decide)) ?_
      rintro _ rfl
      refine sl_xori (v := stA.pingWord ^^^ 72#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_add (v := dstPtr) (by rget_simp; rw [hsp7]) ?_
      rintro _ rfl
      refine sl_add (v := fPtr) (by rget_simp; rw [hsp7]) ?_
      rintro _ rfl
      refine sl_addi (v := sp + 36#32) (by rget_simp; rw [hsp7]; rfl) ?_
      rintro _ rfl
      refine sl_lw_at (v := stA.u) (a := sp + 108#32) (by rget_simp; rw [hsp7]; rfl)
        (by rw [hdm7]; ecancel) (isAligned_w32_add hspAl 108 (by decide)) ?_
      rintro _ rfl
      refine sl_lw_at (v := stA.v) (a := sp + 112#32) (by rget_simp; rw [hsp7]; rfl)
        (by rw [hdm7]; ecancel) (isAligned_w32_add hspAl 112 (by decide)) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm7, by rget_simp, by rget_simp, by rget_simp,
        by rget_simp, by rget_simp, by rget_simp, by rget_simp; exact ht1_7,
        by rget_simp; exact hsp7⟩, by sl_pcs⟩)
  have ⟨hsh8f, hsh8e, hsh8fl⟩ := coreIoExec_comm_nil hE8
  have hloc8 : BioLocalSramDom ks8.data.dmem := hdm8 ▸ hloc4
  obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, hr9, hdm9, _, hoff9⟩ :=
    step_pureJal hR8 hloc8 hpc8 cJalC1 (tgtOff := 2 * 900) (by decide) (by decide)
  have ⟨hsh9f, hsh9e, hsh9fl⟩ := coreIoExec_comm_nil hE9
  have hloc9 : BioLocalSramDom ks9.data.dmem := hdm9 ▸ hloc8
  let stC1 : FgState :=
    { stA with
      bufA := if stA.ping then replacePrefix nLimbs fNew stA.bufA else stA.bufA
      bufB := if stA.ping then stA.bufB else replacePrefix nLimbs fNew stA.bufB }
  obtain ⟨R1, hMem9, hJoin1⟩ :=
    fgFrame_split_call1 (st := stA) (n := nLimbs) (fNew := fNew) hstWf (by omega) hfNewL
      (hdm9 ▸ hdm8 ▸ hdm4)
  obtain ⟨c10, sh10, ks10, hE10, hR10, hpc10, hdm10, _, hsp10, _, hx26_10, hdom10, hoff10⟩ :=
    sgUpdateFg_io false (outPtr := dstPtr) (fPtr := fPtr) (gPtr := sp + 36#32)
      (s0 := stA.u) (s1 := stA.v) (sp := sp) (ra := bv32 (2 * 1174)) (x26 := bv32 t1)
      (f := stA.fBuf.take nLimbs) (g := stA.bufG.take nLimbs)
      (outOlds := stA.fNextBuf.take nLimbs) (R := R1)
      hR9 hloc9 hpc9 (dstPtr_al hspAl) (fPtr_al hspAl) (isAligned_w32_add hspAl 36 (by decide))
      (by decide) (by omega) (by omega) (by omega) (fun h => by cases h) (fun _ => by omega)
      (by rw [hr9]; rget_simp; exact ha0_8) (by rw [hr9]; rget_simp; exact ha1_8)
      (by rw [hr9]; rget_simp; exact ha2_8) (by rw [hr9]; rget_simp; exact hs0_8)
      (by rw [hr9]; rget_simp; exact hs1_8)
      (by rw [hr9]; rget_simp; rw [ht1_8, hTakeF]; simp [nLimbs])
      (by rw [hr9]; rget_simp; exact hsp8) (by rw [hr9]; rget_simp; decide)
      (by rw [hr9]; rget_simp; exact hx26_8)
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hMem9)
  have ⟨hsh10f, hsh10e, hsh10fl⟩ := coreIoExec_comm_nil hE10
  have hdm10' : ks10.data.dmem =⋆ FgFrame sp stC1 ⋆ R :=
    hJoin1 ks10.data.dmem (by simpa only [Bool.false_eq_true, ↓reduceIte] using hdm10)
  have hloc10 := bioLocalSramDom_of_iff hloc9 hdom10
  let stC1Flip : FgState := { stC1 with ping := !stA.ping }
  have hPingFlip : stA.pingWord ^^^ 72#32 = stC1Flip.pingWord := by
    cases h : stA.ping <;> simp [stC1Flip, FgState.pingWord, h] <;> decide
  obtain ⟨c11, sh11, ks11, hE11, hR11, ⟨hpc11, hdm11, ha0_11, ha1_11, ha2_11, hs0_11, hs1_11,
    ht1_11, hsp11⟩, hdom11, hoff11⟩ :=
    step_pureSL hR10 hloc10 (by rw [hpc10]; decide) cC2Pre (P := fun ms =>
      ms.pc = pc2 1184 ∧ (ms.data.dmem =⋆ FgFrame sp stC1Flip ⋆ R) ∧
      ms.data.regs.get .a0 = sp + 36#32 ∧ ms.data.regs.get .a1 = fPtr ∧
      ms.data.regs.get .a2 = sp + 36#32 ∧ ms.data.regs.get .s0 = stA.q ∧
      ms.data.regs.get .s1 = stA.r ∧ ms.data.regs.get .t1 = bv32 t1 ∧
      ms.data.regs.get .sp = sp) (by
      unfold fgCall2PreBody
      unfold FgFrame at hdm10'
      have hpEq : stC1.pingWord = stA.pingWord := rfl
      have hmEq : stC1.modeWord = stA.modeWord := rfl
      rw [hpEq, hmEq] at hdm10'; dsimp only [stC1] at hdm10'
      refine sl_lw_at (v := stA.pingWord) (a := sp + 140#32) (by rw [hsp10]; rfl)
        (by ec_m ks10.data.dmem) (isAligned_w32_add hspAl 140 (by decide)) ?_
      rintro _ rfl
      refine sl_xori (v := stC1Flip.pingWord) (by rget_simp; exact hPingFlip) ?_
      rintro _ rfl
      refine sl_sw_at (old := stA.pingWord) (v := stC1Flip.pingWord) (a := sp + 140#32)
        (by rget_simp; rw [hsp10]; rfl) (by rget_simp) (by ec_m ks10.data.dmem)
        (isAligned_w32_add hspAl 140 (by decide)) ?_; intro d1 hd1
      refine sl_add (v := fPtr) (by rget_simp; rw [hsp10]) ?_
      rintro _ rfl
      refine sl_addi (v := sp + 36#32) (by rget_simp; rw [hsp10]; rfl) ?_
      rintro _ rfl
      refine sl_add (v := sp + 36#32) (by rget_simp) ?_
      rintro _ rfl
      refine sl_lw_at (v := stA.q) (a := sp + 116#32) (by rget_simp; rw [hsp10]; rfl)
        (by ecancel) (isAligned_w32_add hspAl 116 (by decide)) ?_
      rintro _ rfl
      refine sl_lw_at (v := stA.r) (a := sp + 120#32) (by rget_simp; rw [hsp10]; rfl)
        (by ecancel) (isAligned_w32_add hspAl 120 (by decide)) ?_
      rintro _ rfl
      refine sl_add (v := bv32 t1) (by rget_simp; exact hx26_10) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl,
        by unfold FgFrame; have hmF : stC1Flip.modeWord = stA.modeWord := rfl
           rw [hmF]; generalize stC1Flip.pingWord = pw at hd1 ⊢
           dsimp only [stC1Flip, stC1] at hd1 ⊢
           exact (congrFun (by ac_rfl) _).mp hd1,
        by rget_simp, by rget_simp, by rget_simp, by rget_simp, by rget_simp, by rget_simp,
        by rget_simp; exact hsp10⟩, by sl_pcs⟩)
  have ⟨hsh11f, hsh11e, hsh11fl⟩ := coreIoExec_comm_nil hE11
  have hloc11 := bioLocalSramDom_of_iff hloc10 hdom11
  obtain ⟨c12, sh12, ks12, hE12, hR12, hpc12, hr12, hdm12, _, hoff12⟩ :=
    step_pureJal hR11 hloc11 hpc11 cJalC2 (tgtOff := 2 * 900) (by decide) (by decide)
  have ⟨hsh12f, hsh12e, hsh12fl⟩ := coreIoExec_comm_nil hE12
  have hloc12 : BioLocalSramDom ks12.data.dmem := hdm12 ▸ hloc11
  have hstC1Wf : stC1.wf := by
    refine ⟨?_, hG9, ?_⟩ <;> cases h : stA.ping <;>
      simp [stC1, h, replacePrefix, hfNewL, hA9, hB9] <;> omega
  have hstC1fBuf : stC1.fBuf = stA.fBuf := by
    cases h : stA.ping <;> simp [stC1, FgState.fBuf, h]
  have hstC1ping : stC1.pingWord = stA.pingWord := rfl
  obtain ⟨R2, hMem12, hJoin2⟩ :=
    fgFrame_split_call2 (st := stC1) (n := nLimbs) (gNew := gNew) hstC1Wf (by omega) hgNewL
      (hdm12 ▸ hdm11)
  rw [hstC1fBuf, hstC1ping] at hMem12 hJoin2
  obtain ⟨c13, sh13, ks13, hE13, hR13, hpc13, hdm13, _, hsp13, _, _, hdom13, hoff13⟩ :=
    sgUpdateFg_io true (outPtr := sp + 36#32) (fPtr := fPtr) (gPtr := sp + 36#32)
      (s0 := stA.q) (s1 := stA.r) (sp := sp) (ra := bv32 (2 * 1185)) (x26 :=
        ks12.data.regs.get .x26)
      (f := stA.fBuf.take nLimbs) (g := stA.bufG.take nLimbs) (outOlds := []) (R := R2)
      hR12 hloc12 hpc12 (isAligned_w32_add hspAl 36 (by decide)) (fPtr_al hspAl)
      (isAligned_w32_add hspAl 36 (by decide)) (by decide)
      (by omega) (by omega) (by omega) (fun _ => rfl) (fun h => by cases h)
      (by rw [hr12]; rget_simp; exact ha0_11) (by rw [hr12]; rget_simp; exact ha1_11)
      (by rw [hr12]; rget_simp; exact ha2_11) (by rw [hr12]; rget_simp; exact hs0_11)
      (by rw [hr12]; rget_simp; exact hs1_11)
      (by rw [hr12]; rget_simp; rw [ht1_11, hTakeF]; simp [nLimbs])
      (by rw [hr12]; rget_simp; exact hsp11) (by rw [hr12]; rget_simp; decide) rfl
      (by simpa only [↓reduceIte] using hMem12)
  have ⟨hsh13f, hsh13e, hsh13fl⟩ := coreIoExec_comm_nil hE13
  have hdm13' : ks13.data.dmem =⋆ FgFrame sp stFin ⋆ R :=
    hJoin2 ks13.data.dmem (by simpa only [↓reduceIte] using hdm13)
  have hloc13 := bioLocalSramDom_of_iff hloc12 hdom13
  obtain ⟨c14, sh14, ks14, hE14, hR14, hpc14, hr14, hdm14, _, hoff14⟩ :=
    step_pureJal hR13 hloc13 (by rw [hpc13]; decide) cJmpLoop (tgtOff := 2 * 1116)
      (by decide) (by decide)
  have ⟨hsh14f, hsh14e, hsh14fl⟩ := coreIoExec_comm_nil hE14
  rw [RegFile.set_x0] at hr14
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hESh hE8) hE9) hE10) hE11) hE12) hE13) hE14
  have hPcs : (((((((((blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [bv32 (2 * 1158)]) ++
      shTailPcs) ++ blockPcs 0#32 (2 * 1164) fgCall1PreBody) ++ [bv32 (2 * 1173)]) ++
      sgUpdateFgPcs ((stA.fBuf.take nLimbs).length - 1)) ++
      blockPcs 0#32 (2 * 1174) fgCall2PreBody) ++ [bv32 (2 * 1184)]) ++
      sgUpdateFgPcs ((stA.fBuf.take nLimbs).length - 1)) ++ [bv32 (2 * 1185)]) = pcs := by
    rw [hTakeF]
    dsimp only [pcs, nLimbs]
    rw [Nat.add_sub_cancel]
  have d10 : ∀ a, a ∈ ks10.data.dmem ↔ a ∈ ks4.data.dmem := fun a => by
    rw [hdom10 a, hdm9, hdm8]
  have d11 : ∀ a, a ∈ ks11.data.dmem ↔ a ∈ ks4.data.dmem := fun a => by rw [hdom11 a, d10 a]
  have d13 : ∀ a, a ∈ ks13.data.dmem ↔ a ∈ ks4.data.dmem := fun a => by rw [hdom13 a, hdm12, d11 a]
  have f10 : sh10.filter = sh4.filter := by rw [hsh10fl, hsh9fl, hsh8fl, hsh7fl]
  have f12 : sh12.filter = sh4.filter := by rw [hsh12fl, hsh11fl, f10]
  have hoffAll : bioOffDmemPreserved 3 ks4.data.dmem sh4 sh14 :=
    bioOffDmemPreserved_trans'' d13 (by rw [hsh13fl, f12])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm12, d11 a]) f12
        (bioOffDmemPreserved_trans'' d11 (by rw [hsh11fl, f10])
          (bioOffDmemPreserved_trans'' d10 f10
            (bioOff_trans_eq (by rw [hdm9, hdm8]) (by rw [hsh9fl, hsh8fl, hsh7fl])
              (bioOff_trans_eq hdm8 (by rw [hsh8fl, hsh7fl])
                (bioOff_trans_eq hdm7 hsh7fl hoff47 hoff8) hoff9) hoff10) hoff11) hoff12)
        hoff13) hoff14
  exact ⟨c14, sh14, ks14,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR14, hpc14, by rw [hdm14]; exact hdm13', by rw [hr14]; exact hsp13,
    by rw [hsh14f, hsh13f, hsh12f, hsh11f, hsh10f, hsh9f, hsh8f, hsh7f],
    by rw [hsh14e, hsh13e, hsh12e, hsh11e, hsh10e, hsh9e, hsh8e, hsh7e],
    by rw [hsh14fl, hsh13fl, f12],
    fun a => by rw [hdm14, d13 a], hoffAll⟩

/-- **Non-last round of `fg_worker` (`2 ≤ st.rem ≤ 20`):** executes Phase A, worker `2× sg_limb0`
(if `mode = false`), shrinking `t1` update, `2× sg_update_fg`, flips `ping`, decrements `rem`,
and loops back to `h=1116` (`0x08b8`). Bounded depth-8 FIFO safe: ≤ 4 pushes per wave! -/
theorem fgWorkerRound_io {sp : BitVec 32} {st : FgState}
    {uIn vIn qIn rIn : BitVec 32} {es1 rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1116))
    (hspAl : isAligned .W32 sp = true) (hstWf : st.wf)
    (hrem2 : 2 ≤ st.rem) (hremLt : st.rem ≤ 20)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ FgFrame sp st ⋆ R)
    (hf1 : (shared₀.fifos.get 1).entries = es1)
    (hcap1 : es1.length + (if st.mode then 4 else 2) ≤ 8)
    (hpop3 : st.mode = false → (shared₀.fifos.get 3).entries = [uIn, vIn, qIn, rIn] ++ rest3) :
    let res := fgRoundStep st (uIn, vIn, qIn, rIn)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fgRoundPcs st.mode (st.rem - 1)).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' res.2 (fgRoundPcs st.mode (st.rem - 1))) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1116) ∧
      (ks'.data.dmem =⋆ FgFrame sp res.1 ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      (shared'.fifos.get 1).entries =
        (if st.mode then es1 ++ [res.1.u, res.1.v, res.1.q, res.1.r]
         else es1 ++ [sgLimb0Word uIn vIn (st.fBuf.headD 0#32) ((st.fBuf.drop 1).headD 0#32)
                        (st.bufG.headD 0#32) ((st.bufG.drop 1).headD 0#32),
                      sgLimb0Word qIn rIn (st.fBuf.headD 0#32) ((st.fBuf.drop 1).headD 0#32)
                        (st.bufG.headD 0#32) ((st.bufG.drop 1).headD 0#32)]) ∧
      (st.mode = false → (shared'.fifos.get 3).entries = rest3) ∧
      (∀ f : FifoId, f ≠ 1 → (st.mode = true ∨ f ≠ 3) → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro res
  have hPhaseA :=
    fgWorkerPhaseA_io hrel₀ hlocal₀ hpc₀ hspAl hstWf (by omega) hremLt hsp hmem hf1
      (fun hm => by rw [hm] at hcap1; simp only [↓reduceIte] at hcap1; exact hcap1) hpop3
  dsimp only [res, fgRoundStep] at hPhaseA ⊢
  generalize divstepsNSwar st.delta (st.fBuf.headD 0#32) (st.bufG.headD 0#32) = ds at hPhaseA ⊢
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, hs0_1, hs1_1, hf1_1, hf3_1, hev1, hfl1, hdom1,
    hoff1⟩ := hPhaseA
  have hpc1' : ks1.pc = pc2 1144 := by
    rw [hpc1, beq_false_of_ne (by omega : st.rem ≠ 1), ite_eq_right Bool.false_ne_true]
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  let stA : FgState :=
    { st with
      u := if st.mode then ds.2.1 else uIn
      v := if st.mode then ds.2.2.1 else vIn
      q := if st.mode then ds.2.2.2.1 else qIn
      r := if st.mode then ds.2.2.2.2 else rIn
      rem := st.rem - 1
      delta := if st.mode then ds.1 else st.delta
      dsRa := if st.mode then bv32 (2 * 1124) else st.dsRa }
  have hstAf : stA.fBuf = st.fBuf := rfl
  have hstAr : stA.rem = st.rem - 1 := rfl
  obtain ⟨c4, sh4, ks4, hE14, hR4, hpc4, hdm4, hsp4, hf4_1, hf4_3, hf4_o, hev4, hfl4, hoff14⟩ :=
    fgWorkerRound_limb0_io (stA := stA) (es1 := es1) (rest3 := rest3)
      hR1 hloc1 hpc1' hspAl hstWf hsp1 hs0_1 hs1_1 hdm1 hcap1
      (fun hm => (hf1_1 hm).1)
      (fun hm => ⟨(hf3_1 hm).1, by rw [(hf3_1 hm).2 1 (by decide)]; exact hf1⟩)
  have hloc4 : BioLocalSramDom ks4.data.dmem := hdm4 ▸ hloc1
  obtain ⟨c14, sh14, ks14, hE414, hR14, hpc14, hdm14, hsp14, hf14, hev14, hfl14, hdom14, hoff414⟩ :=
    fgWorkerRound_updates_io (stA := stA) hR4 hloc4 hpc4 hspAl hstWf
      (by rw [hstAr]; omega) (by rw [hstAr]; omega) hsp4 (by rw [hdm4]; exact hdm1)
  rw [hstAf] at hE14 hf4_1 hdm14
  rw [hstAr] at hE414 hdm14
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain hE1 hE14) hE414
  have hPcs : (fgPhaseAPcs st.mode ++
    ((blockPcs 0#32 (2 * 1144) [(2, ⟨.LW .a3 ⟨.sp, .int64 132⟩⟩)] ++ [bv32 (2 * 1145)]) ++
      (if st.mode then [] else blockPcs 0#32 (2 * 1146) fgLimb0Pre1Body ++ [bv32 (2 * 1149)] ++
        sgLimb0Pcs ++ [bv32 (2 * 1150)] ++ blockPcs 0#32 (2 * 1151) fgLimb0Pre2Body ++
        [bv32 (2 * 1153)] ++ sgLimb0Pcs ++ [bv32 (2 * 1154)]))) ++
      (((((((((blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [bv32 (2 * 1158)]) ++
        (if 11 ≤ st.rem - 1 then [] else blockPcs 0#32 (2 * 1160) fgShrinkSmallBody)) ++
        blockPcs 0#32 (2 * 1164) fgCall1PreBody) ++ [bv32 (2 * 1173)]) ++
        sgUpdateFgPcs (fgShrinkT1 (st.rem - 1))) ++
        blockPcs 0#32 (2 * 1174) fgCall2PreBody) ++ [bv32 (2 * 1184)]) ++
        sgUpdateFgPcs (fgShrinkT1 (st.rem - 1))) ++ [bv32 (2 * 1185)]) =
      fgRoundPcs st.mode (st.rem - 1) := by
    simp only [fgRoundPcs, blockPcs, BitVec.zero_add,
      List.append_assoc, List.cons_append, List.nil_append]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, hdom1 a]) (by rw [hfl4, hfl1])
    (bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff14) hoff414
  refine ⟨c14, sh14, ks14, fun clks hlen => ?_, hR14, hpc14, ?_, hsp14, ?_,
    fun hm => by rw [hf14]; exact hf4_3 hm,
    fun f hf1' h3 => by
      rw [hf14, hf4_o f hf1']
      rcases h3 with hm | hne3
      · exact (hf1_1 hm).2 f hf1'
      · cases hm : st.mode
        · exact (hf3_1 hm).2 f hne3
        · exact (hf1_1 hm).2 f hf1',
    by rw [hev14, hev4, hev1], by rw [hfl14, hfl4, hfl1],
    fun a => by rw [hdom14 a, hdm4, hdom1 a], hoffAll⟩
  · have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
    cases hm : st.mode <;>
      simpa only [hm, Bool.false_eq_true, ↓reduceIte, stA,
        List.append_nil, List.cons_append, List.nil_append] using h
  · cases hm : st.mode <;>
      simpa only [hm, Bool.false_eq_true, ↓reduceIte, stA] using hdm14
  · rw [hf14]
    cases hm : st.mode <;> simpa only [hm, Bool.false_eq_true, ↓reduceIte, stA] using hf4_1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
