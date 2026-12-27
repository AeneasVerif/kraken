/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core2Stages
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 2 Full Comb & Phase 4 Prep Driver (`Ed25519_3Bio.Core2CombDriver`)

Zero-Kraken-TCB `CoreIoExec` verification of Core 2 (`ed25519_3core_c2.S`) from `_start` (`pc = 0`)
through:
1. `j = 21` direct 1-mul init (`0x0000` -> `0x0592..0x05de` -> `0x06aa`)
2. `.Lc2_madd_lo` (`0x06aa..0x06c8`)
3. All 21 iterations of `.Lc2_loop` (`j = 20..0`, `0x05e0..0x06c8`)
4. Phase 4 Z-fold + `const_inv2_590` push (`0x06ca..0x070c`),
  leaving `(a0, a1, a2, t2) = (-1, -19, Zf[0], 20)`

Exports exact 100% secret-independent PC trace theorems for the entire Phase 1–4 prep run.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord)

@[expose] public section

/-! ## 1. Pure Core 2 Comb Data Model & Exact IO Traces -/

/-- Valid Core 2 table command word predicate: low 11 bits are a 32-byte-aligned offset `< 2048`. -/
def isC2TblCmd (cmd : BitVec 32) : Prop :=
  (cmd &&& 0x7ff#32).toNat % 32 = 0 ∧ (cmd &&& 0x7ff#32).toNat < 2048

theorem combCmdWord_isC2TblCmd (h : Fin 2) (b j : Nat) :
    isC2TblCmd (combCmdWord h b j) := by
  have hoff := combCmdWord_off h b j
  dsimp only at hoff
  have hh := h.isLt
  exact ⟨by omega, by omega⟩

/-- Exact 8-word `tbl_2dxy` entry addressed by `cmd` in `ed25519_3core_c2.rodataWords`. -/
noncomputable def c2TblWords (cmd : BitVec 32) : List (BitVec 32) :=
  (ed25519_3core_c2.rodataWords.drop ((cmd &&& 0x7ff#32).toNat / 4)).take 8

theorem c2TblWords_length (cmd : BitVec 32) (hcmd : isC2TblCmd cmd) :
    (c2TblWords cmd).length = 8 := by
  have hlen : ed25519_3core_c2.rodataWords.length = 520 := coreRodataLen_exact 2
  dsimp only [c2TblWords]
  simp only [List.length_take, List.length_drop, hlen]
  rcases hcmd with ⟨_, hlt⟩
  omega

theorem c2TblWords_rodata (im : Imem) (cmd : BitVec 32)
    (hload : coreImemLoaded 2 im) (hcmd : isC2TblCmd cmd) :
    readWords im ((cmd &&& 0x7ff#32) + 0x72c#32) 8 = c2TblWords cmd := by
  rcases hcmd with ⟨hmod, hlt⟩
  have hoff : (cmd &&& 0x7ff#32).toNat / 4 + 8 ≤ coreRodataLen 2 := by
    have : coreRodataLen 2 = 520 := rfl
    omega
  have haddr : (cmd &&& 0x7ff#32) + 0x72c#32 =
      BitVec.ofNat 32 (coreRodataBase 2 + 4 * ((cmd &&& 0x7ff#32).toNat / 4)) := by
    apply BitVec.eq_of_toNat_eq
    have hb : coreRodataBase 2 = 0x072c := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  rw [haddr]
  exact readWords_rodata8 2 im ((cmd &&& 0x7ff#32).toNat / 4) hload hoff

/-- Pure result of `.Lc2_madd_lo` given `(d, t2, cmd)`: returns `(z3, fOut, gOut)`. -/
noncomputable def c2MaddLoStep (d t2 : List (BitVec 32)) (cmd : BitVec 32) :
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) :=
  let c := feMulWords t2 (c2TblWords cmd)
  let fRaw := pfSub8Words d c
  let gRaw := pfAdd8Words d c
  let fOut := if cmd.msb then gRaw else fRaw
  let gOut := if cmd.msb then fRaw else gRaw
  (feMulWords fRaw gRaw, fOut, gOut)

/-- Inputs received by Core 2 from Cores 0 & 1 during one `.Lc2_loop` iteration (`j ∈ {20..0}`). -/
structure C2IterInputs where
  x0 : List (BitVec 32)
  y0 : List (BitVec 32)
  g' : List (BitVec 32)
  cmdHi : BitVec 32
  cmdLo : BitVec 32
  t1 : List (BitVec 32)
  z1 : List (BitVec 32)
  hH : List (BitVec 32)
  eH : List (BitVec 32)

/-- Validity predicate for one `.Lc2_loop` iteration's FIFO inputs. -/
def C2IterInputs.Valid (inp : C2IterInputs) : Prop :=
  inp.x0.length = 8 ∧ inp.y0.length = 8 ∧ inp.g'.length = 8 ∧
  isC2TblCmd inp.cmdHi ∧ isC2TblCmd inp.cmdLo ∧
  inp.t1.length = 8 ∧ inp.z1.length = 8 ∧ inp.hH.length = 8 ∧ inp.eH.length = 8

/-- Exact outputs & next `Z` computed by Core 2 in one `.Lc2_loop` iteration from `z0` & `inp`. -/
structure C2IterOutputs where
  s : List (BitVec 32)
  f' : List (BitVec 32)
  fH : List (BitVec 32)
  gH : List (BitVec 32)
  fL : List (BitVec 32)
  gL : List (BitVec 32)
  zNext : List (BitVec 32)

/-- Pure functional model of one `.Lc2_loop` iteration (`0x05e0..0x06c8`). -/
noncomputable def c2IterStep (z0 : List (BitVec 32)) (inp : C2IterInputs) : C2IterOutputs :=
  let s0 := pfAdd8Words inp.x0 inp.y0
  let s := feMulWords s0 s0
  let z2 := feMulWords z0 z0
  let f' := pfDblAdd8Words z2 inp.g'
  let cH := feMulWords inp.t1 (c2TblWords inp.cmdHi)
  let dH := feDbl8Words inp.z1
  let fHRaw := pfSub8Words dH cH
  let gHRaw := pfAdd8Words dH cH
  let fH := if inp.cmdHi.msb then gHRaw else fHRaw
  let gH := if inp.cmdHi.msb then fHRaw else gHRaw
  let z2h := feMulWords fHRaw gHRaw
  let t2 := feMulWords inp.eH inp.hH
  let dL := feDbl8Words z2h
  let ml := c2MaddLoStep dL t2 inp.cmdLo
  { s, f', fH, gH, fL := ml.2.1, gL := ml.2.2, zNext := ml.1 }

/-- Exact IO trace of `.Lc2_madd_lo` (`0x06aa..0x06c8`) pushing `(fOut,gOut)` to `(FIFO2,FIFO3)`. -/
noncomputable def c2MaddLoTrace (fOut gOut : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 [0x06aa, 0x06ac] ++
  c2TblA2Trace ++
  pureOffsTrace 0 [0x06ae, 0x06b0, 0x06b2] ++
  feMulMemTrace 2 ++
  pureOffsTrace 0 [0x06b4, 0x06b6] ++
  c2MaddFgTrace fOut gOut ++
  pureOffsTrace 0 [0x06b8, 0x06ba] ++
  waitEvTrace 0x04c0 false 16#32 ++
  pureOffsTrace 0 [0x06bc, 0x06be] ++
  waitEvTrace 0x04c0 false 2#32 ++
  pureOffsTrace 0 [0x06c0, 0x06c2, 0x06c4, 0x06c6]

/-- Exact IO trace of `.Lc2_loop` W0..W2 (`0x05e0..0x0684`), parameterized by `(s, f')`. -/
noncomputable def c2LoopW0W2Trace (inp : C2IterInputs) (s f' : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  c2W0AddTrace inp.x0 inp.y0 ++
  [(0x0608#32, .pure)] ++
  feSqrTrace 2 ++
  [(0x060a#32, .pure)] ++
  fifoPush7fCTrace 0x0486 ⟨2, by decide⟩ s ++
  [(0x060c#32, .pure), (0x060e#32, .evSet 1#24), (0x0610#32, .pure), (0x0612#32, .pure)] ++
  feSqrTrace 2 ++
  c2W1W2DblAddTrace inp.g' f' ++
  [(0x0672#32, .fifoPop ⟨1, by decide⟩ inp.cmdHi),
   (0x0674#32, .fifoPop ⟨1, by decide⟩ inp.cmdLo),
   (0x0676#32, .pure), (0x0678#32, .pure), (0x067a#32, .pure),
   (0x067c#32, .evSet 4#24), (0x067e#32, .pure)] ++
  c2TblA2Trace ++
  [(0x0680#32, .pure), (0x0682#32, .pure)] ++
  feMulFifoTrace 2 inp.t1

/-- Exact IO trace of `.Lc2_loop` W3..W6 (`0x0684..0x06c8`), parameterized by `(fH, gH, fL, gL)`. -/
noncomputable def c2LoopW3W6Trace (inp : C2IterInputs) (fH gH fL gL : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  [(0x0684#32, .pure), (0x0686#32, .pure)] ++
  waitEvTrace 0x04c0 false 8#32 ++
  [(0x0688#32, .pure), (0x068a#32, .pure), (0x068c#32, .pure)] ++
  feDblFifoTrace inp.z1 ++
  [(0x068e#32, .pure), (0x0690#32, .pure)] ++
  c2MaddFgTrace fH gH ++
  [(0x0692#32, .pure), (0x0694#32, .pure)] ++
  waitEvTrace 0x04c0 false 2#32 ++
  [(0x0696#32, .pure), (0x0698#32, .pure)] ++
  fifoPopCTrace 0x04a0 ⟨3, by decide⟩ inp.hH ++
  [(0x069a#32, .pure), (0x069c#32, .pure), (0x069e#32, .pure)] ++
  waitEvTrace 0x04c0 false 16#32 ++
  [(0x06a0#32, .pure), (0x06a2#32, .pure)] ++
  feMulFifoTrace 2 inp.eH ++
  [(0x06a4#32, .pure), (0x06a6#32, .pure), (0x06a8#32, .pure)] ++
  feDblMemTrace ++
  c2MaddLoTrace fL gL

/-- Exact IO trace of one full `.Lc2_loop` iteration (`0x05e0..0x06c8`). -/
noncomputable def c2LoopIterTrace (z0 : List (BitVec 32)) (inp : C2IterInputs) :
    List (BitVec 32 × BioIoOp) :=
  let out := c2IterStep z0 inp
  c2LoopW0W2Trace inp out.s out.f' ++ c2LoopW3W6Trace inp out.fH out.gH out.fL out.gL

/-- Exact IO trace of the 8-word pop loop from `FIFO2` in Core 2 init (`0x059c..0x05a4`). -/
noncomputable def c2InitPopXTrace : List (BitVec 32) → List (BitVec 32 × BioIoOp)
  | [] => []
  | w :: rest =>
    [(0x059c#32, .fifoPop ⟨2, by decide⟩ w), (0x059e#32, .pure), (0x05a0#32, .pure),
     (0x05a2#32, .pure), (0x05a4#32, .pure)] ++ c2InitPopXTrace rest

/-- Exact IO trace of Core 2 `_start` + `main` init (`0x0000` -> `0x0592..0x05de` -> `0x06aa`). -/
noncomputable def c2InitTrace (cmdLo21 : BitVec 32) (xInit yInit : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  [(0x0000#32, .pure), (0x0004#32, .pure), (0x0592#32, .pure),
   (0x0594#32, .fifoPop ⟨3, by decide⟩ cmdLo21),
   (0x0596#32, .pure), (0x0598#32, .pure), (0x059a#32, .pure)] ++
  c2InitPopXTrace xInit ++
  [(0x05a6#32, .pure), (0x05a8#32, .pure)] ++
  fifoPopCTrace 0x04a0 ⟨3, by decide⟩ yInit ++
  [(0x05aa#32, .pure), (0x05ac#32, .pure), (0x05ae#32, .pure)] ++
  feDblMemTrace ++
  [(0x05b0#32, .pure)] ++
  fifoPushCTrace 0x0490 ⟨2, by decide⟩ (feDbl8Words xInit) ++
  [(0x05b2#32, .pure), (0x05b4#32, .evSet 1#24), (0x05b6#32, .pure), (0x05b8#32, .pure)] ++
  feDblMemTrace ++
  [(0x05ba#32, .pure)] ++
  fifoPushCTrace 0x04b0 ⟨3, by decide⟩ (feDbl8Words yInit) ++
  [(0x05bc#32, .pure), (0x05be#32, .evSet 2#24),
   (0x05c0#32, .pure), (0x05c2#32, .pure), (0x05c4#32, .pure), (0x05c6#32, .pure)] ++
  feMulMemTrace 2 ++
  pureOffsTrace 0 (
    [0x05c8, 0x05ca, 0x05cc, 0x05ce] ++
    (List.replicate 7 [0x05d0, 0x05d4, 0x05d6, 0x05d8]).flatten ++
    [0x05da, 0x05dc, 0x05de])

/-- Pure multi-iteration trace & final `Z` for a list of `.Lc2_loop` iterations. -/
noncomputable def c2LoopRun :
    List (BitVec 32) → List C2IterInputs → List (BitVec 32 × BioIoOp) × List (BitVec 32)
  | z, [] => ([], z)
  | z, inp :: rest =>
    let out := c2IterStep z inp
    let r := c2LoopRun out.zNext rest
    (c2LoopIterTrace z inp ++ r.1, r.2)

/-- Initial `D_init = [8, 0, 0, 0, 0, 0, 0, 0]` (`2 * Z_init = 2 * 4 = 8`) in Core 2 init. -/
def c2InitDWords : List (BitVec 32) := [8#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]

/-- Pure full Core 2 Phase 1–4 prep trace & folded `Zf` from `_start` (`pc = 0`) to `0x070c`. -/
noncomputable def c2CombToPhase4 (cmdLo21 : BitVec 32) (xInit yInit : List (BitVec 32))
    (iters : List C2IterInputs) : List (BitVec 32 × BioIoOp) × List (BitVec 32) :=
  let tInit := feMulWords xInit yInit
  let ml := c2MaddLoStep c2InitDWords tInit cmdLo21
  let lr := c2LoopRun ml.1 iters
  let zf := c2FoldZWords lr.2
  (c2InitTrace cmdLo21 xInit yInit ++ c2MaddLoTrace ml.2.1 ml.2.2 ++ lr.1 ++ c2Phase4PrepTrace zf,
    zf)

theorem c2MaddLoTrace_pcs_indep (f₁ g₁ f₂ g₂ : List (BitVec 32))
    (hf1 : f₁.length = 8) (hg1 : g₁.length = 8) (hf2 : f₂.length = 8) (hg2 : g₂.length = 8) :
    (c2MaddLoTrace f₁ g₁).map Prod.fst = (c2MaddLoTrace f₂ g₂).map Prod.fst := by
  simp only [c2MaddLoTrace, List.map_append]
  rw [c2MaddFgTrace_pcs_indep f₁ g₁ f₂ g₂ hf1 hg1 hf2 hg2]

end

/-! ## 2. `.Lc2_madd_lo` (`0x06aa..0x06c8`) -/

private theorem bv32_add_const_c2d {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem readWords_writeWord_out_c2d (m : Imem) (wAddr base : BitVec 32) (n : Nat)
    (v : BitVec 32)
    (hdisj : ∀ j, j < n →
      wAddr.extractLsb' 2 10 ≠ (base + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) :
    readWords (m.writeWord (wAddr.extractLsb' 2 10) v) base n = readWords m base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : wAddr.extractLsb' 2 10 ≠ base.extractLsb' 2 10 := by
      have := hdisj 0 (Nat.zero_lt_succ k)
      simpa using this
    rw [WordMem.readWord_writeWord_ne m h0 v]
    congr 1
    apply ih
    intro j hj
    have h := hdisj (j + 1) (Nat.succ_lt_succ hj)
    have hadd : base + 4#32 + BitVec.ofNat 32 (4 * j) = base + BitVec.ofNat 32 (4 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rwa [hadd]

private theorem readWords_agree_frame_c2d (im m : Imem) (base : BitVec 32) (n : Nat)
    (hbase : base.toNat + 4 * n ≤ 0x1000)
    (hfr : ∀ k, k < n → m.readWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      im.readWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10)) :
    readWords m base n = readWords im base n := by
  apply List.ext_getElem
  · simp [readWords_length]
  · intro k hk1 _
    have hk : k < n := by
      rw [readWords_length] at hk1
      exact hk1
    rw [readWords_getElem m base n k hk (by omega), readWords_getElem im base n k hk (by omega),
      hfr k hk]

private theorem dec_mlLw1 :
    decodeSLBlock 2 0x06aa 1 = some [(0x06aa, .lw .x14 .x2 104, 2)] := by decide +kernel
private theorem chk_mlCallTbl : checkJalAt 2 0x06ac .x1 (-484) 2 = true := by decide +kernel
private theorem dec_mlMulArgs :
    decodeSLBlock 2 0x06ae 2 = some
      [(0x06ae, .imm .addi .x10 .x2 64, 2), (0x06b0, .imm .addi .x11 .x2 32, 2)] := by
        decide +kernel
private theorem chk_mlCallMul : checkJalAt 2 0x06b2 .x1 (-1610) 2 = true := by decide +kernel
private theorem dec_mlLw2 :
    decodeSLBlock 2 0x06b4 1 = some [(0x06b4, .lw .x14 .x2 104, 2)] := by decide +kernel
private theorem chk_mlCallFg : checkJalAt 2 0x06b6 .x1 (-446) 2 = true := by decide +kernel
private theorem dec_mlLi16 :
    decodeSLBlock 2 0x06b8 1 = some [(0x06b8, .imm .addi .x10 .x0 16, 2)] := by decide +kernel
private theorem chk_mlCallWait1 : checkJalAt 2 0x06ba .x1 (-506) 2 = true := by decide +kernel
private theorem dec_mlLi2 :
    decodeSLBlock 2 0x06bc 1 = some [(0x06bc, .imm .addi .x10 .x0 2, 2)] := by decide +kernel
private theorem chk_mlCallWait2 : checkJalAt 2 0x06be .x1 (-510) 2 = true := by decide +kernel
private theorem dec_mlDecJ :
    decodeSLBlock 2 0x06c0 3 = some
      [(0x06c0, .lw .x5 .x2 96, 2), (0x06c2, .imm .addi .x5 .x5 (-1), 2),
       (0x06c4, .sw .x5 .x2 96, 2)] := by decide +kernel
private theorem chk_mlBgez : checkBranchAt 2 0x06c6 3 .x5 .x0 (-230) 4 = true := by decide +kernel

@[expose] public section

/-- Full `CoreIoExec` specification for Core 2's `.Lc2_madd_lo` (`0x06aa..0x06c8`, `sp = 0x0f90`):
reads `D` at `0(sp)`, `T2` at `32(sp)`, `j` at `96(sp)`, `cmd` at `104(sp)`, computes
`Z3` at `0(sp)`, decrements `j` at `96(sp)`,
  and branches to `0x05e0` (`j > 0`) or `0x06ca` (`j = 0`). -/
theorem c2_madd_lo_exec (st : BioCoreState) (im : Imem)
    (d t2 : List (BitVec 32)) (cmd : BitVec 32) (j : Nat)
    (hdLen : d.length = 8) (htLen : t2.length = 8) (hcmd : isC2TblCmd cmd) (hj : j ≤ 21)
    (hrdD : readWords im 0x0f90#32 8 = d) (hrdT : readWords im 0x0fb0#32 8 = t2)
    (hrdJ : im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hrdCmd : im.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmd)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x06aa#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    let ml := c2MaddLoStep d t2 cmd
    CoreIoExec (activeCoreId 2) (c2MaddLoTrace ml.2.1 ml.2.2)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = ml.1 ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if j = 0 then 0x06ca#32 else 0x05e0#32) ∧ s.regs.X2 = 0x0f90#32) := by
  dsimp only [c2MaddLoStep]
  have hTr : c2MaddLoTrace
      (if cmd.msb then pfAdd8Words d (feMulWords t2 (c2TblWords cmd))
       else pfSub8Words d (feMulWords t2 (c2TblWords cmd)))
      (if cmd.msb then pfSub8Words d (feMulWords t2 (c2TblWords cmd))
       else pfAdd8Words d (feMulWords t2 (c2TblWords cmd))) =
      [(0x06aa#32, .pure)] ++
      ([(0x06ac#32, .pure)] ++
       (c2TblA2Trace ++
        ([(0x06ae#32, .pure), (0x06b0#32, .pure)] ++
         ([(0x06b2#32, .pure)] ++
          (feMulMemTrace 2 ++
           ([(0x06b4#32, .pure)] ++
            ([(0x06b6#32, .pure)] ++
             (c2MaddFgTrace
                (if cmd.msb then pfAdd8Words d (feMulWords t2 (c2TblWords cmd))
                 else pfSub8Words d (feMulWords t2 (c2TblWords cmd)))
                (if cmd.msb then pfSub8Words d (feMulWords t2 (c2TblWords cmd))
                 else pfAdd8Words d (feMulWords t2 (c2TblWords cmd))) ++
              ([(0x06b8#32, .pure)] ++
               ([(0x06ba#32, .pure)] ++
                (waitEvTrace 0x04c0 false 16#32 ++
                 ([(0x06bc#32, .pure)] ++
                  ([(0x06be#32, .pure)] ++
                   (waitEvTrace 0x04c0 false 2#32 ++
                    ([(0x06c0#32, .pure), (0x06c2#32, .pure), (0x06c4#32, .pure)] ++
                     [(0x06c6#32, .pure)]))))))))))))))) := by
    simp only [c2MaddLoTrace, pureOffsTrace, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hLw1 := coreIoExec_of_slBlock 2 0x06aa 1 _ st im [] dec_mlLw1
    hload hnt hnp hpc (by
      dsimp only [SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      rw [hx2]; exact ⟨⟨by decide, by decide⟩, trivial⟩)
  dsimp only [evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLw1
  refine hLw1.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1V : s1.pc = 0x06ac#32 ∧ s1.regs.X2 = 0x0f90#32 ∧ s1.regs.X14 = cmd := by
    have h104 : (0x0f90#32 : BitVec 32) + (104 : Int64).toBitVec.setWidth 32 = 0x0ff8#32 := by
      decide
    refine ⟨by rw [hs1]; dsimp only; rw [hpc]; decide, by rw [hs1]; exact hx2, ?_⟩
    rw [hs1]
    dsimp only
    rw [hx2, h104, hrdCmd]
  have hCallTbl := coreIoExec_jal 2 0x06ac .x1 (-484) 2 0x06ae#32 0x04c8#32 s1 im
    chk_mlCallTbl (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
  refine hCallTbl.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hTbl := c2_tbl_a2_exec s2 im cmd 0x06ae#32 (by decide) hld2 hnt2 hnp2
    (by rw [hs2]) (by rw [hs2]; rfl) (by rw [hs2]; exact hs1V.2.2)
  refine hTbl.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, hx12_3⟩ => ?_
  subst m3
  rw [hs2] at hx2_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_3
  rw [hs1V.2.1] at hx2_3
  rcases s3 with ⟨pc3, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hpc3 hx2_3 hx12_3
  subst tr3
  subst pwb3
  subst hpc3
  subst r2
  subst r12
  let st3 : BioCoreState :=
    ⟨0x06ae#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      (cmd &&& 0x7ff#32) + 0x72c#32, r13, r14, r15⟩, r26, r27, false, none⟩
  have hArgs := coreIoExec_of_slBlock 2 0x06ae 2 _ st3 im [] dec_mlMulArgs
    hld3 rfl rfl rfl
      (by dsimp only [st3, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hArgs
  refine hArgs.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hs4V : s4.pc = 0x06b2#32 ∧ s4.regs.X2 = 0x0f90#32 ∧ s4.regs.X10 = 0x0fd0#32 ∧
      s4.regs.X11 = 0x0fb0#32 ∧ s4.regs.X12 = (cmd &&& 0x7ff#32) + 0x72c#32 := by
    rw [hs4]
    dsimp only
    exact ⟨by decide, rfl, by decide, by decide, rfl⟩
  have hCallMul := coreIoExec_jal 2 0x06b2 .x1 (-1610) 2 0x06b4#32 0x0068#32 s4 im
    chk_mlCallMul (by decide) (by decide) hld4 hnt4 hnp4 hs4V.1
  refine hCallMul.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hTblAddr : ((cmd &&& 0x7ff#32) + 0x72c#32).toNat = (cmd &&& 0x7ff#32).toNat + 0x72c := by
    rcases hcmd with ⟨_, hlt⟩
    rw [BitVec.toNat_add, show (0x72c#32 : BitVec 32).toNat = 0x72c from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hTblRange : isLocalWordRange ((cmd &&& 0x7ff#32) + 0x72c#32) 8 := by
    rcases hcmd with ⟨hmod, hlt⟩
    exact ⟨by omega, by omega⟩
  have hTblDisj : rangesDisjoint ((cmd &&& 0x7ff#32) + 0x72c#32) 32
      (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32) 64 := by
    rcases hcmd with ⟨_, hlt⟩
    left
    rw [hTblAddr, show (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f50 by decide]
    omega
  have hMul := feMul_exec 2 s5 im 0x0f90#32 0x0fd0#32 0x0fb0#32 ((cmd &&& 0x7ff#32) + 0x72c#32)
    0x06b4#32 t2 (c2TblWords cmd) htLen (c2TblWords_length cmd hcmd)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (Or.inl (by decide))
    ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide)) hTblRange hTblDisj
    hrdT (c2TblWords_rodata im cmd hld5 hcmd) (by decide)
    hld5 hnt5 hnp5 (by rw [hs5]; rfl) (by rw [hs5]; rfl)
    (by rw [hs5]; exact hs4V.2.1) (by rw [hs5]; exact hs4V.2.2.1)
    (by rw [hs5]; exact hs4V.2.2.2.1) (by rw [hs5]; exact hs4V.2.2.2.2)
  refine hMul.bind fun s6 m6 ⟨hrdC, hFr6, hld6, hnt6, hnp6, hpc6, hx2_6, _⟩ => ?_
  have hD6 : readWords m6 0x0f90#32 8 = d := by
    rw [← hrdD]
    apply List.ext_getElem
    · simp [readWords_length]
    · intro k hk1 _
      have hk : k < 8 := by
        rw [readWords_length] at hk1
        exact hk1
      rw [readWords_getElem m6 0x0f90#32 8 k hk (by decide),
        readWords_getElem im 0x0f90#32 8 k hk (by decide)]
      apply hFr6
      · have h2 :=
          bv32_add_const_c2d (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
          show (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f50 by decide]; omega
      · have h2 :=
          bv32_add_const_c2d (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]
        omega
  have hJ6 : m6.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hFr6 _ (by decide) (by decide), hrdJ]
  have hCmd6 : m6.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmd := by
    rw [hFr6 _ (by decide) (by decide), hrdCmd]
  have hLw2 := coreIoExec_of_slBlock 2 0x06b4 1 _ s6 m6 [] dec_mlLw2
    hld6 hnt6 hnp6 hpc6 (by
      dsimp only [SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      rw [hx2_6]; exact ⟨⟨by decide, by decide⟩, trivial⟩)
  dsimp only [evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLw2
  refine hLw2.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hs7V : s7.pc = 0x06b6#32 ∧ s7.regs.X2 = 0x0f90#32 ∧ s7.regs.X14 = cmd := by
    have h104 : (0x0f90#32 : BitVec 32) + (104 : Int64).toBitVec.setWidth 32 = 0x0ff8#32 := by
      decide
    refine ⟨by rw [hs7]; dsimp only; rw [hpc6]; decide, by rw [hs7]; exact hx2_6, ?_⟩
    rw [hs7]
    dsimp only
    rw [hx2_6, h104, hCmd6]
  have hCallFg := coreIoExec_jal 2 0x06b6 .x1 (-446) 2 0x06b8#32 0x04f8#32 s7 m6
    chk_mlCallFg (by decide) (by decide) hld7 hnt7 hnp7 hs7V.1
  refine hCallFg.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  have hCLen : (feMulWords t2 (c2TblWords cmd)).length = 8 :=
    (feMulWords_spec t2 (c2TblWords cmd) htLen (c2TblWords_length cmd hcmd)).1
  have hFg := c2_madd_fg_exec s8 m6 0x06b8#32 cmd d (feMulWords t2 (c2TblWords cmd))
    hdLen hCLen hD6 hrdC (by decide) hld8 hnt8 hnp8 (by rw [hs8]) (by rw [hs8]; rfl)
    (by rw [hs8]; exact hs7V.2.1) (by rw [hs8]; exact hs7V.2.2)
  refine hFg.bind fun s9 m9 ⟨hrdZ3, hJ9, _, hld9, hnt9, hnp9, hpc9, hx2_9⟩ => ?_
  rw [hJ6] at hJ9
  have hLi16 := coreIoExec_of_slBlock 2 0x06b8 1 _ s9 m9 [] dec_mlLi16
    hld9 hnt9 hnp9 hpc9 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi16
  refine hLi16.bind fun s10 m10 ⟨hs10, hm10, hld10, hnt10, hnp10⟩ => ?_
  subst m10
  have hCallW1 := coreIoExec_jal 2 0x06ba .x1 (-506) 2 0x06bc#32 0x04c0#32 s10 m9
    chk_mlCallWait1 (by decide) (by decide) hld10 hnt10 hnp10
    (by rw [hs10]; dsimp only; rw [hpc9]; decide)
  refine hCallW1.bind fun s11 m11 ⟨hs11, hm11, hld11, hnt11, hnp11⟩ => ?_
  subst m11
  have hW1 := c2_wait_ev_exec s11 m9 16#32 0x06bc#32 (by decide) (by decide) hld11 hnt11 hnp11
    (by rw [hs11]) (by rw [hs11]; rfl)
      (by rw [hs11, hs10]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW1.bind fun s12 m12 ⟨hm12, hld12, hnt12, hnp12, hpc12, hx2_12, _, _⟩ => ?_
  subst m12
  rw [hs11, hs10] at hx2_12
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_12
  rw [hx2_9] at hx2_12
  have hLi2 := coreIoExec_of_slBlock 2 0x06bc 1 _ s12 m9 [] dec_mlLi2
    hld12 hnt12 hnp12 hpc12
      (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi2
  refine hLi2.bind fun s13 m13 ⟨hs13, hm13, hld13, hnt13, hnp13⟩ => ?_
  subst m13
  have hCallW2 := coreIoExec_jal 2 0x06be .x1 (-510) 2 0x06c0#32 0x04c0#32 s13 m9
    chk_mlCallWait2 (by decide) (by decide) hld13 hnt13 hnp13
    (by rw [hs13]; dsimp only; rw [hpc12]; decide)
  refine hCallW2.bind fun s14 m14 ⟨hs14, hm14, hld14, hnt14, hnp14⟩ => ?_
  subst m14
  have hW2 := c2_wait_ev_exec s14 m9 2#32 0x06c0#32 (by decide) (by decide) hld14 hnt14 hnp14
    (by rw [hs14]) (by rw [hs14]; rfl)
      (by rw [hs14, hs13]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW2.bind fun s15 m15 ⟨hm15, hld15, hnt15, hnp15, hpc15, hx2_15, _, _⟩ => ?_
  subst m15
  rw [hs14, hs13] at hx2_15
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_15
  rw [hx2_12] at hx2_15
  rcases s15 with ⟨pc15,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr15, pwb15⟩
  dsimp only at hnt15 hnp15 hpc15 hx2_15
  subst tr15
  subst pwb15
  subst hpc15
  subst r2'
  let st15 : BioCoreState :=
    ⟨0x06c0#32,
      ⟨r1', 0x0f90#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hDecJ := coreIoExec_of_slBlock 2 0x06c0 3 _ st15 m9 [] dec_mlDecJ
    hld15 rfl rfl rfl (by
      dsimp only [st15, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨⟨by decide, by decide⟩, trivial, ⟨by decide, by decide, by decide⟩, trivial⟩)
  dsimp only [st15, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hDecJ
  refine hDecJ.bind fun s16 m16 ⟨hs16, hm16, hld16, hnt16, hnp16⟩ => ?_
  have hjDec : BitVec.ofNat 32 j + (-1 : Int64).toBitVec.setWidth 32 =
      if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1) := by
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
    rw [hm1]
    cases j with
    | zero => decide
    | succ j' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
  have hs16V : s16.pc = 0x06c6#32 ∧ s16.regs.X2 = 0x0f90#32 ∧
      s16.regs.X5 = (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
      m16 = m9.writeWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10)
        (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) := by
    have h96 : (0x0f90#32 : BitVec 32) + (96 : Int64).toBitVec.setWidth 32 = 0x0ff0#32 := by decide
    rw [hs16, hm16]
    dsimp only
    rw [h96, hJ9, hjDec]
    exact ⟨by decide, rfl, rfl, rfl⟩
  have hBgez := coreIoExec_branch 2 0x06c6 3 .x5 .x0 (-230) 4 0x05e0#32 0x06ca#32 s16 m16
    chk_mlBgez (by decide) (by decide) hld16 hnt16 hnp16 hs16V.1
  refine hBgez.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hpcFin : s.pc = if j = 0 then 0x06ca#32 else 0x05e0#32 := by
    simp only [hs, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs16V.2.2.1]
    cases j with
    | zero => decide
    | succ j' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hnslt : (BitVec.ofNat 32 j').slt 0#32 = false := by
        simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat,
          decide_eq_false_iff_not]
        have hlt : 2 * (j' % 2 ^ 32) < 2 ^ 32 := by omega
        simp only [hlt, ↓reduceIte]
        omega
      simp [hnslt]
  have hrdZ3' : readWords m16 0x0f90#32 8 = feMulWords
    (pfSub8Words d (feMulWords t2 (c2TblWords cmd)))
      (pfAdd8Words d (feMulWords t2 (c2TblWords cmd))) := by
    rw [hs16V.2.2.2, readWords_writeWord_out_c2d _ _ _ _ _ (fun k hk heq => by
      have h1 := congrArg BitVec.toNat heq
      have h2 :=
        bv32_add_const_c2d (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        h2] at h1; omega), hrdZ3]
  have hJFin : m16.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
      (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) := by
    rw [hs16V.2.2.2, WordMem.readWord_writeWord_same]
  exact ⟨hrdZ3', hJFin, hld, hnt', hnp', hpcFin, by rw [hs]; exact hs16V.2.1⟩

end

/-! ## 3. `.Lc2_loop` Body (`0x05e0..0x06c8`): W0..W2 + W3..W6 -/

private theorem chk_lpSqr1 : checkJalAt 2 0x0608 .x1 (-1442) 2 = true := by decide +kernel
private theorem chk_lpPushS : checkJalAt 2 0x060a .x1 (-388) 2 = true := by decide +kernel
private theorem dec_lpEv0 :
    decodeSLBlock 2 0x060c 3 = some
      [(0x060c, .imm .addi .x13 .x0 1, 2), (0x060e, .evSet .x13, 2),
       (0x0610, .bin .add .x11 .x0 .x2, 2)] := by decide +kernel
private theorem chk_lpSqr2 : checkJalAt 2 0x0612 .x1 (-1452) 2 = true := by decide +kernel
private theorem dec_lpCmdsEv2 :
    decodeSLBlock 2 0x0672 6 = some
      [(0x0672, .fifoPop .x14 ⟨1, by decide⟩, 2), (0x0674, .fifoPop .x13 ⟨1, by decide⟩, 2),
       (0x0676, .sw .x14 .x2 100, 2), (0x0678, .sw .x13 .x2 104, 2),
       (0x067a, .imm .addi .x10 .x0 4, 2), (0x067c, .evSet .x10, 2)] := by decide +kernel
private theorem chk_lpTblHi : checkJalAt 2 0x067e .x1 (-438) 2 = true := by decide +kernel
private theorem dec_lpAdd64 :
    decodeSLBlock 2 0x0680 1 = some [(0x0680, .imm .addi .x10 .x2 64, 2)] := by decide +kernel
private theorem chk_lpMulCh : checkJalAt 2 0x0682 .x1 (-764) 2 = true := by decide +kernel
private theorem dec_lpLi8 :
    decodeSLBlock 2 0x0684 1 = some [(0x0684, .imm .addi .x10 .x0 8, 2)] := by decide +kernel
private theorem chk_lpWait3 : checkJalAt 2 0x0686 .x1 (-454) 2 = true := by decide +kernel
private theorem dec_lpDblFifoArgs :
    decodeSLBlock 2 0x0688 2 = some
      [(0x0688, .bin .add .x10 .x0 .x2, 2), (0x068a, .imm .addi .x11 .x0 0, 2)] := by decide +kernel
private theorem chk_lpDblFifo : checkJalAt 2 0x068c .x1 (-1668) 2 = true := by decide +kernel
private theorem dec_lpLwCmdHi :
    decodeSLBlock 2 0x068e 1 = some [(0x068e, .lw .x14 .x2 100, 2)] := by decide +kernel
private theorem chk_lpFgHi : checkJalAt 2 0x0690 .x1 (-408) 2 = true := by decide +kernel
private theorem dec_lpLi2 :
    decodeSLBlock 2 0x0692 1 = some [(0x0692, .imm .addi .x10 .x0 2, 2)] := by decide +kernel
private theorem chk_lpWait1 : checkJalAt 2 0x0694 .x1 (-468) 2 = true := by decide +kernel
private theorem dec_lpAdd64Pop :
    decodeSLBlock 2 0x0696 1 = some [(0x0696, .imm .addi .x10 .x2 64, 2)] := by decide +kernel
private theorem chk_lpPopHh : checkJalAt 2 0x0698 .x1 (-504) 2 = true := by decide +kernel
private theorem dec_lpMvA2Li16 :
    decodeSLBlock 2 0x069a 2 = some
      [(0x069a, .bin .add .x12 .x0 .x10, 2), (0x069c, .imm .addi .x10 .x0 16, 2)] := by
        decide +kernel
private theorem chk_lpWait4 : checkJalAt 2 0x069e .x1 (-478) 2 = true := by decide +kernel
private theorem dec_lpAdd32 :
    decodeSLBlock 2 0x06a0 1 = some [(0x06a0, .imm .addi .x10 .x2 32, 2)] := by decide +kernel
private theorem chk_lpMulT2 : checkJalAt 2 0x06a2 .x1 (-796) 2 = true := by decide +kernel
private theorem dec_lpDblMemArgs :
    decodeSLBlock 2 0x06a4 2 = some
      [(0x06a4, .bin .add .x10 .x0 .x2, 2), (0x06a6, .bin .add .x11 .x0 .x2, 2)] := by
        decide +kernel
private theorem chk_lpDblMem : checkJalAt 2 0x06a8 .x1 (-1696) 2 = true := by decide +kernel

private theorem c2_loop_w0w2_exec (st : BioCoreState) (im : Imem)
    (z0 : List (BitVec 32)) (inp : C2IterInputs) (j : Nat)
    (hzLen : z0.length = 8) (hValid : inp.Valid)
    (hrdZ : readWords im 0x0f90#32 8 = z0)
    (hrdJ : im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x05e0#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    let s0 := pfAdd8Words inp.x0 inp.y0
    let sVal := feMulWords s0 s0
    let f'Val := pfDblAdd8Words (feMulWords z0 z0) inp.g'
    CoreIoExec (activeCoreId 2) (c2LoopW0W2Trace inp sVal f'Val)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0fd0#32 8 = feMulWords inp.t1 (c2TblWords inp.cmdHi) ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
        m.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = inp.cmdHi ∧
        m.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = inp.cmdLo ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x0684#32 ∧ s.regs.X2 = 0x0f90#32) := by
  rcases hValid with ⟨hx0L, hy0L, hg'L, hCmdHi, hCmdLo, ht1L, hz1L, hhHL, heHL⟩
  dsimp only
  let s0 := pfAdd8Words inp.x0 inp.y0
  let sVal := feMulWords s0 s0
  let f'Val := pfDblAdd8Words (feMulWords z0 z0) inp.g'
  have hTr : c2LoopW0W2Trace inp sVal f'Val =
      c2W0AddTrace inp.x0 inp.y0 ++
      ([(0x0608#32, .pure)] ++
       (feSqrTrace 2 ++
        ([(0x060a#32, .pure)] ++
         (fifoPush7fCTrace 0x0486 ⟨2, by decide⟩ sVal ++
          ([(0x060c#32, .pure), (0x060e#32, .evSet 1#24), (0x0610#32, .pure)] ++
           ([(0x0612#32, .pure)] ++
            (feSqrTrace 2 ++
             (c2W1W2DblAddTrace inp.g' f'Val ++
              ([(0x0672#32, .fifoPop ⟨1, by decide⟩ inp.cmdHi),
                (0x0674#32, .fifoPop ⟨1, by decide⟩ inp.cmdLo),
                (0x0676#32, .pure), (0x0678#32, .pure), (0x067a#32, .pure),
                (0x067c#32, .evSet 4#24)] ++
               ([(0x067e#32, .pure)] ++
                (c2TblA2Trace ++
                 ([(0x0680#32, .pure)] ++
                  ([(0x0682#32, .pure)] ++ feMulFifoTrace 2 inp.t1))))))))))))) := by
    simp only [c2LoopW0W2Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hW0 := c2_w0_add_exec st im inp.x0 inp.y0 hx0L hy0L hload hnt hnp hpc hx2
  refine hW0.bind fun s1 m1 ⟨hrdS0, hAg1, hld1, hnt1, hnp1, hpc1, hx2_1, hx10_1, hx11_1⟩ => ?_
  have hZ1 : readWords m1 0x0f90#32 8 = z0 := by
    rw [← hrdZ]
    exact readWords_agree_frame_c2d im m1 0x0f90#32 8 (by decide) fun k hk =>
      hAg1 _ (Or.inl (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hJ1 : m1.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hAg1 _ (Or.inr (by decide)), hrdJ]
  have hCallSqr1 := coreIoExec_jal 2 0x0608 .x1 (-1442) 2 0x060a#32 0x0066#32 s1 m1
    chk_lpSqr1 (by decide) (by decide) hld1 hnt1 hnp1 hpc1
  refine hCallSqr1.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hS0Len : (pfAdd8Words inp.x0 inp.y0).length = 8 :=
    (pfAdd8Words_spec inp.x0 inp.y0 hx0L hy0L).1
  have hSqr1 := feSqr_exec 2 s2 m1 0x0f90#32 0x0fb0#32 0x0fb0#32 0x060a#32
    (pfAdd8Words inp.x0 inp.y0) hS0Len ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide,
      by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide)) hrdS0 (by decide)
    hld2 hnt2 hnp2 (by rw [hs2]; rfl) (by rw [hs2]; rfl)
    (by rw [hs2]; exact hx2_1) (by rw [hs2]; exact hx10_1) (by rw [hs2]; exact hx11_1)
  refine hSqr1.bind fun s3 m3 ⟨hrdS, hFr3, hld3, hnt3, hnp3, hpc3, hx2_3, hx10_3⟩ => ?_
  have hZ3 : readWords m3 0x0f90#32 8 = z0 := by
    rw [← hZ1]
    exact readWords_agree_frame_c2d m1 m3 0x0f90#32 8 (by decide) fun k hk =>
      hFr3 _ (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
          show (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f50 by decide]; omega)
        (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega)
  have hJ3 : m3.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hFr3 _ (by decide) (by decide), hJ1]
  have hCallPushS := coreIoExec_jal 2 0x060a .x1 (-388) 2 0x060c#32 0x0486#32 s3 m3
    chk_lpPushS (by decide) (by decide) hld3 hnt3 hnp3 hpc3
  refine hCallPushS.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hPushS := c2_push_x18_7f_exec s4 m3 0x0fb0#32 0x060c#32 sVal
    ⟨by decide, by decide⟩ hrdS (by decide) hld4 hnt4 hnp4 (by rw [hs4]) (by rw [hs4]; rfl)
    (by rw [hs4]; exact hx10_3)
  refine hPushS.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx2_5, hx10_5⟩ => ?_
  subst m5
  rw [hs4] at hx2_5
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_5
  rw [hx2_3] at hx2_5
  rcases s5 with ⟨pc5, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr5, pwb5⟩
  dsimp only at hnt5 hnp5 hpc5 hx2_5 hx10_5
  subst tr5
  subst pwb5
  subst hpc5
  subst r2
  subst r10
  let st5 : BioCoreState :=
    ⟨0x060c#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, 0x0fb0#32, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hEv0 := coreIoExec_of_slBlock 2 0x060c 3 _ st5 m3 [] dec_lpEv0
    hld5 rfl rfl rfl
      (by dsimp only [st5, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st5, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEv0
  refine hEv0.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hs6V : s6.pc = 0x0612#32 ∧ s6.regs.X2 = 0x0f90#32 ∧ s6.regs.X10 = 0x0fb0#32 ∧
      s6.regs.X11 = 0x0f90#32 := by
    rw [hs6]
    dsimp only
    exact ⟨by decide, rfl, rfl, by decide⟩
  have hCallSqr2 := coreIoExec_jal 2 0x0612 .x1 (-1452) 2 0x0614#32 0x0066#32 s6 m3
    chk_lpSqr2 (by decide) (by decide) hld6 hnt6 hnp6 hs6V.1
  refine hCallSqr2.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hSqr2 := feSqr_exec 2 s7 m3 0x0f90#32 0x0fb0#32 0x0f90#32 0x0614#32 z0 hzLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (Or.inl (by decide))
    ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide)) hZ3 (by decide)
    hld7 hnt7 hnp7 (by rw [hs7]; rfl) (by rw [hs7]; rfl)
    (by rw [hs7]; exact hs6V.2.1) (by rw [hs7]; exact hs6V.2.2.1) (by rw [hs7]; exact hs6V.2.2.2)
  refine hSqr2.bind fun s8 m8 ⟨hrdZ2, hFr8, hld8, hnt8, hnp8, hpc8, hx2_8, _⟩ => ?_
  have hJ8 : m8.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hFr8 _ (by decide) (by decide), hJ3]
  have hZ2Len : (feMulWords z0 z0).length = 8 := (feMulWords_spec z0 z0 hzLen hzLen).1
  have hW1W2 := c2_w1w2_dbl_add_exec s8 m8 (feMulWords z0 z0) inp.g' hZ2Len hg'L hrdZ2
    hld8 hnt8 hnp8 hpc8 hx2_8
  refine hW1W2.bind fun s9 m9 ⟨_, hAg9, hld9, hnt9, hnp9, hpc9, hx2_9⟩ => ?_
  have hJ9 : m9.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hAg9 _ (Or.inr (by decide)), hJ8]
  rcases s9 with ⟨pc9,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr9, pwb9⟩
  dsimp only at hnt9 hnp9 hpc9 hx2_9
  subst tr9
  subst pwb9
  subst hpc9
  subst r2'
  let st9 : BioCoreState :=
    ⟨0x0672#32,
      ⟨r1', 0x0f90#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hCmds := coreIoExec_of_slBlock 2 0x0672 6 _ st9 m9 [inp.cmdHi, inp.cmdLo] dec_lpCmdsEv2
    hld9 rfl rfl rfl (by
      dsimp only [st9, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set, List.tail]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ⟨by decide, by decide, by decide⟩,
        ⟨by decide, by decide, by decide⟩, trivial, trivial, trivial⟩)
  dsimp only [st9, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail] at hCmds
  refine hCmds.bind fun s10 m10 ⟨hs10, hm10, hld10, hnt10, hnp10⟩ => ?_
  have hs10V : s10.pc = 0x067e#32 ∧ s10.regs.X2 = 0x0f90#32 ∧ s10.regs.X14 = inp.cmdHi ∧
      m10 = (m9.writeWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) inp.cmdHi).writeWord
        ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) inp.cmdLo := by
    have h100 : (0x0f90#32 : BitVec 32) + (100 : Int64).toBitVec.setWidth 32 = 0x0ff4#32 := by
      decide
    have h104 : (0x0f90#32 : BitVec 32) + (104 : Int64).toBitVec.setWidth 32 = 0x0ff8#32 := by
      decide
    rw [hs10, hm10]
    dsimp only
    rw [h100, h104]
    exact ⟨by decide, rfl, rfl, rfl⟩
  have hCallTbl := coreIoExec_jal 2 0x067e .x1 (-438) 2 0x0680#32 0x04c8#32 s10 m10
    chk_lpTblHi (by decide) (by decide) hld10 hnt10 hnp10 hs10V.1
  refine hCallTbl.bind fun s11 m11 ⟨hs11, hm11, hld11, hnt11, hnp11⟩ => ?_
  subst m11
  have hTbl := c2_tbl_a2_exec s11 m10 inp.cmdHi 0x0680#32 (by decide) hld11 hnt11 hnp11
    (by rw [hs11]) (by rw [hs11]; rfl) (by rw [hs11]; exact hs10V.2.2.1)
  refine hTbl.bind fun s12 m12 ⟨hm12, hld12, hnt12, hnp12, hpc12, hx2_12, hx12_12⟩ => ?_
  subst m12
  rw [hs11] at hx2_12
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_12
  rw [hs10V.2.1] at hx2_12
  have hAdd64 := coreIoExec_of_slBlock 2 0x0680 1 _ s12 m10 [] dec_lpAdd64
    hld12 hnt12 hnp12 hpc12
      (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd64
  refine hAdd64.bind fun s13 m13 ⟨hs13, hm13, hld13, hnt13, hnp13⟩ => ?_
  subst m13
  have hCallMul := coreIoExec_jal 2 0x0682 .x1 (-764) 2 0x0684#32 0x0386#32 s13 m10
    chk_lpMulCh (by decide) (by decide) hld13 hnt13 hnp13
    (by rw [hs13]; dsimp only; rw [hpc12]; decide)
  refine hCallMul.bind fun s14 m14 ⟨hs14, hm14, hld14, hnt14, hnp14⟩ => ?_
  subst m14
  have hTblAddr : ((inp.cmdHi &&& 0x7ff#32) + 0x72c#32).toNat = (inp.cmdHi &&& 0x7ff#32).toNat +
    0x72c := by
    rcases hCmdHi with ⟨_, hlt⟩
    rw [BitVec.toNat_add, show (0x72c#32 : BitVec 32).toNat = 0x72c from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hTblRange : isLocalWordRange ((inp.cmdHi &&& 0x7ff#32) + 0x72c#32) 8 := by
    rcases hCmdHi with ⟨hmod, hlt⟩
    exact ⟨by omega, by omega⟩
  have hTblDisj : rangesDisjoint ((inp.cmdHi &&& 0x7ff#32) + 0x72c#32) 32
      (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32) 64 := by
    rcases hCmdHi with ⟨_, hlt⟩
    left
    rw [hTblAddr, show (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f50 by decide]
    omega
  have hMulCh := feMulFifo_exec 2 s14 m10 0x0f90#32 0x0fd0#32 ((inp.cmdHi &&& 0x7ff#32) + 0x72c#32)
    0x0684#32 inp.t1 (c2TblWords inp.cmdHi) ht1L (c2TblWords_length inp.cmdHi hCmdHi)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (Or.inl (by decide))
    hTblRange hTblDisj (c2TblWords_rodata m10 inp.cmdHi hld14 hCmdHi) (by decide)
    hld14 hnt14 hnp14 (by rw [hs14]; rfl) (by rw [hs14]; rfl)
    (by rw [hs14, hs13]; exact hx2_12)
    (by rw [hs14, hs13]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_12]; decide)
    (by rw [hs14, hs13]; exact hx12_12)
  refine hMulCh.conseq (fun _ _ h => h) fun s m ⟨hrdCh, hFr, hld, hnt', hnp', hpc', hx2', _⟩ => ?_
  refine ⟨hrdCh, ?_, ?_, ?_, hld, hnt', hnp', hpc', hx2'⟩
  · rw [hFr _ (by decide) (by decide), hs10V.2.2.2, WordMem.readWord_writeWord_ne _ (by decide),
      WordMem.readWord_writeWord_ne _ (by decide), hJ9]
  · rw [hFr _ (by decide) (by decide), hs10V.2.2.2, WordMem.readWord_writeWord_ne _ (by decide),
      WordMem.readWord_writeWord_same]
  · rw [hFr _ (by decide) (by decide), hs10V.2.2.2, WordMem.readWord_writeWord_same]

private theorem c2_loop_w3w6_exec (st : BioCoreState) (im : Imem)
    (inp : C2IterInputs) (j : Nat)
    (hValid : inp.Valid) (hj : j ≤ 21)
    (hrdCh : readWords im 0x0fd0#32 8 = feMulWords inp.t1 (c2TblWords inp.cmdHi))
    (hrdJ : im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hrdHi : im.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = inp.cmdHi)
    (hrdLo : im.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = inp.cmdLo)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x0684#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    let cH := feMulWords inp.t1 (c2TblWords inp.cmdHi)
    let dH := feDbl8Words inp.z1
    let fHRaw := pfSub8Words dH cH
    let gHRaw := pfAdd8Words dH cH
    let fH := if inp.cmdHi.msb then gHRaw else fHRaw
    let gH := if inp.cmdHi.msb then fHRaw else gHRaw
    let z2h := feMulWords fHRaw gHRaw
    let t2 := feMulWords inp.eH inp.hH
    let dL := feDbl8Words z2h
    let ml := c2MaddLoStep dL t2 inp.cmdLo
    CoreIoExec (activeCoreId 2) (c2LoopW3W6Trace inp fH gH ml.2.1 ml.2.2)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = ml.1 ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if j = 0 then 0x06ca#32 else 0x05e0#32) ∧ s.regs.X2 = 0x0f90#32) := by
  rcases hValid with ⟨_, _, _, hCmdHi, hCmdLo, ht1L, hz1L, hhHL, heHL⟩
  dsimp only
  generalize hcH : feMulWords inp.t1 (c2TblWords inp.cmdHi) = cH at hrdCh ⊢
  generalize hdH : feDbl8Words inp.z1 = dH
  generalize hfH : (if inp.cmdHi.msb then pfAdd8Words dH cH else pfSub8Words dH cH) = fH
  generalize hgH : (if inp.cmdHi.msb then pfSub8Words dH cH else pfAdd8Words dH cH) = gH
  generalize hz2h : feMulWords (pfSub8Words dH cH) (pfAdd8Words dH cH) = z2h
  generalize ht2 : feMulWords inp.eH inp.hH = t2
  generalize hdL : feDbl8Words z2h = dL
  generalize hml : c2MaddLoStep dL t2 inp.cmdLo = ml
  rcases ml with ⟨zNext, fL, gL⟩
  dsimp only
  have hTr : c2LoopW3W6Trace inp fH gH fL gL =
      [(0x0684#32, .pure)] ++
      ([(0x0686#32, .pure)] ++
       (waitEvTrace 0x04c0 false 8#32 ++
        ([(0x0688#32, .pure), (0x068a#32, .pure)] ++
         ([(0x068c#32, .pure)] ++
          (feDblFifoTrace inp.z1 ++
           ([(0x068e#32, .pure)] ++
            ([(0x0690#32, .pure)] ++
             (c2MaddFgTrace fH gH ++
              ([(0x0692#32, .pure)] ++
               ([(0x0694#32, .pure)] ++
                (waitEvTrace 0x04c0 false 2#32 ++
                 ([(0x0696#32, .pure)] ++
                  ([(0x0698#32, .pure)] ++
                   (fifoPopCTrace 0x04a0 ⟨3, by decide⟩ inp.hH ++
                    ([(0x069a#32, .pure), (0x069c#32, .pure)] ++
                     ([(0x069e#32, .pure)] ++
                      (waitEvTrace 0x04c0 false 16#32 ++
                       ([(0x06a0#32, .pure)] ++
                        ([(0x06a2#32, .pure)] ++
                         (feMulFifoTrace 2 inp.eH ++
                          ([(0x06a4#32, .pure), (0x06a6#32, .pure)] ++
                           ([(0x06a8#32, .pure)] ++
                            (feDblMemTrace ++
                             c2MaddLoTrace fL gL))))))))))))))))))))))) := by
    simp only [c2LoopW3W6Trace, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hLi8 := coreIoExec_of_slBlock 2 0x0684 1 _ st im [] dec_lpLi8
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi8
  refine hLi8.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hCallW3 := coreIoExec_jal 2 0x0686 .x1 (-454) 2 0x0688#32 0x04c0#32 s1 im
    chk_lpWait3 (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hCallW3.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hW3 := c2_wait_ev_exec s2 im 8#32 0x0688#32 (by decide) (by decide) hld2 hnt2 hnp2
    (by rw [hs2]) (by rw [hs2]; rfl)
      (by rw [hs2, hs1]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW3.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, _, _⟩ => ?_
  subst m3
  rw [hs2, hs1] at hx2_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_3
  rw [hx2] at hx2_3
  rcases s3 with ⟨pc3, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr3, pwb3⟩
  dsimp only at hnt3 hnp3 hpc3 hx2_3
  subst tr3
  subst pwb3
  subst hpc3
  subst r2
  let st3 : BioCoreState :=
    ⟨0x0688#32, ⟨r1, 0x0f90#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hDblArgs := coreIoExec_of_slBlock 2 0x0688 2 _ st3 im [] dec_lpDblFifoArgs
    hld3 rfl rfl rfl
      (by dsimp only [st3, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st3, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hDblArgs
  refine hDblArgs.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hCallDblF := coreIoExec_jal 2 0x068c .x1 (-1668) 2 0x068e#32 0x0008#32 s4 im
    chk_lpDblFifo (by decide) (by decide) hld4 hnt4 hnp4 (by rw [hs4]; dsimp only; decide)
  refine hCallDblF.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hDblF := fe_dbl_fifo_exec s5 im 0x0f90#32 0x068e#32 inp.z1 hz1L
    ⟨by decide, by decide, by decide⟩ (by decide) hld5 hnt5 hnp5
    (by rw [hs5]) (by rw [hs5]; rfl)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs5, hs4]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hDblF.bind fun s6 m6 ⟨hrdDh, hAg6, hld6, hnt6, hnp6, hpc6, hx2_6, _⟩ => ?_
  rw [hdH] at hrdDh
  rw [hs5, hs4] at hx2_6
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_6
  have hCh6 : readWords m6 0x0fd0#32 8 = cH := by
    rw [← hrdCh]
    exact readWords_agree_frame_c2d im m6 0x0fd0#32 8 (by decide) fun k hk =>
      hAg6 _ (Or.inr (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hJ6 : m6.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hAg6 _ (Or.inr (by decide)), hrdJ]
  have hHi6 : m6.readWord ((0x0ff4#32 : BitVec 32).extractLsb' 2 10) = inp.cmdHi := by
    rw [hAg6 _ (Or.inr (by decide)), hrdHi]
  have hLo6 : m6.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = inp.cmdLo := by
    rw [hAg6 _ (Or.inr (by decide)), hrdLo]
  have hLwHi := coreIoExec_of_slBlock 2 0x068e 1 _ s6 m6 [] dec_lpLwCmdHi
    hld6 hnt6 hnp6 hpc6 (by
      dsimp only [SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      rw [hx2_6]; exact ⟨⟨by decide, by decide⟩, trivial⟩)
  dsimp only [evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLwHi
  refine hLwHi.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hCallFg := coreIoExec_jal 2 0x0690 .x1 (-408) 2 0x0692#32 0x04f8#32 s7 m6
    chk_lpFgHi (by decide) (by decide) hld7 hnt7 hnp7
    (by rw [hs7]; dsimp only; rw [hpc6]; decide)
  refine hCallFg.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  have hChLen : cH.length = 8 := by
    rw [← hcH]
    exact (feMulWords_spec inp.t1 (c2TblWords inp.cmdHi) ht1L
      (c2TblWords_length inp.cmdHi hCmdHi)).1
  have hDhLen : dH.length = 8 := by
    rw [← hdH]
    exact (feDbl8Words_spec inp.z1 hz1L).1
  have hFg := c2_madd_fg_exec s8 m6 0x0692#32 inp.cmdHi dH cH hDhLen hChLen hrdDh hCh6 (by decide)
    hld8 hnt8 hnp8 (by rw [hs8]) (by rw [hs8]; rfl) (by rw [hs8, hs7]; exact hx2_6)
    (by
      rw [hs8, hs7]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]
      rw [hx2_6,
        show (0x0f90#32 : BitVec 32) + (100 : Int64).toBitVec.setWidth 32 = 0x0ff4#32 by decide,
          hHi6])
  dsimp only at hFg
  rw [hfH, hgH, hz2h] at hFg
  refine hFg.bind fun s9 m9 ⟨hrdZ2h, hJ9, hLo9, hld9, hnt9, hnp9, hpc9, hx2_9⟩ => ?_
  rw [hJ6] at hJ9
  rw [hLo6] at hLo9
  have hLi2 := coreIoExec_of_slBlock 2 0x0692 1 _ s9 m9 [] dec_lpLi2
    hld9 hnt9 hnp9 hpc9 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hLi2
  refine hLi2.bind fun s10 m10 ⟨hs10, hm10, hld10, hnt10, hnp10⟩ => ?_
  subst m10
  have hCallW1 := coreIoExec_jal 2 0x0694 .x1 (-468) 2 0x0696#32 0x04c0#32 s10 m9
    chk_lpWait1 (by decide) (by decide) hld10 hnt10 hnp10
    (by rw [hs10]; dsimp only; rw [hpc9]; decide)
  refine hCallW1.bind fun s11 m11 ⟨hs11, hm11, hld11, hnt11, hnp11⟩ => ?_
  subst m11
  have hW1 := c2_wait_ev_exec s11 m9 2#32 0x0696#32 (by decide) (by decide) hld11 hnt11 hnp11
    (by rw [hs11]) (by rw [hs11]; rfl)
      (by rw [hs11, hs10]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW1.bind fun s12 m12 ⟨hm12, hld12, hnt12, hnp12, hpc12, hx2_12, _, _⟩ => ?_
  subst m12
  rw [hs11, hs10] at hx2_12
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_12
  rw [hx2_9] at hx2_12
  have hAdd64 := coreIoExec_of_slBlock 2 0x0696 1 _ s12 m9 [] dec_lpAdd64Pop
    hld12 hnt12 hnp12 hpc12
      (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd64
  refine hAdd64.bind fun s13 m13 ⟨hs13, hm13, hld13, hnt13, hnp13⟩ => ?_
  subst m13
  have hCallPop := coreIoExec_jal 2 0x0698 .x1 (-504) 2 0x069a#32 0x04a0#32 s13 m9
    chk_lpPopHh (by decide) (by decide) hld13 hnt13 hnp13
    (by rw [hs13]; dsimp only; rw [hpc12]; decide)
  refine hCallPop.bind fun s14 m14 ⟨hs14, hm14, hld14, hnt14, hnp14⟩ => ?_
  subst m14
  have hPopHh := c2_pop_x19_exec s14 m9 0x0fd0#32 0x069a#32 inp.hH hhHL
    ⟨by decide, by decide, by decide⟩ (by decide) hld14 hnt14 hnp14
    (by rw [hs14]) (by rw [hs14]; rfl)
    (by rw [hs14, hs13]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_12]; decide)
  refine hPopHh.bind fun s15 m15 ⟨hm15, hld15, hnt15, hnp15, hpc15, hx2_15, hx10_15⟩ => ?_
  rw [hs14, hs13] at hx2_15
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_15
  rw [hx2_12] at hx2_15
  have hAg15 : imemAgreeOutside m9 m15 (0x0fd0 / 4) (0x0fd0 / 4 + 8) := by
    rw [hm15]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hhHL]; decide)
      (by rw [hhHL]; decide)
  have hrdHh : readWords m15 0x0fd0#32 8 = inp.hH := by
    rw [hm15]
    have h := readWords_writeWords_same m9 0x0fd0#32 inp.hH (by decide) (by rw [hhHL]; decide)
    rwa [hhHL] at h
  have hZ2h15 : readWords m15 0x0f90#32 8 = z2h := by
    rw [← hrdZ2h]
    exact readWords_agree_frame_c2d m9 m15 0x0f90#32 8 (by decide) fun k hk =>
      hAg15 _ (Or.inl (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hJ15 : m15.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hAg15 _ (Or.inr (by decide)), hJ9]
  have hLo15 : m15.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = inp.cmdLo := by
    rw [hAg15 _ (Or.inr (by decide)), hLo9]
  rcases s15 with ⟨pc15,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr15, pwb15⟩
  dsimp only at hnt15 hnp15 hpc15 hx2_15 hx10_15
  subst tr15
  subst pwb15
  subst hpc15
  subst r2'
  subst r10'
  let st15 : BioCoreState :=
    ⟨0x069a#32,
      ⟨r1', 0x0f90#32, r3', r4', r5', r6', r7', r8', r9', 0x0fd0#32, r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hMv16 := coreIoExec_of_slBlock 2 0x069a 2 _ st15 m15 [] dec_lpMvA2Li16
    hld15 rfl rfl rfl
      (by dsimp only [st15, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st15, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMv16
  refine hMv16.bind fun s16 m16 ⟨hs16, hm16, hld16, hnt16, hnp16⟩ => ?_
  subst m16
  have hCallW4 := coreIoExec_jal 2 0x069e .x1 (-478) 2 0x06a0#32 0x04c0#32 s16 m15
    chk_lpWait4 (by decide) (by decide) hld16 hnt16 hnp16 (by rw [hs16]; dsimp only; decide)
  refine hCallW4.bind fun s17 m17 ⟨hs17, hm17, hld17, hnt17, hnp17⟩ => ?_
  subst m17
  have hW4 := c2_wait_ev_exec s17 m15 16#32 0x06a0#32 (by decide) (by decide) hld17 hnt17 hnp17
    (by rw [hs17]) (by rw [hs17]; rfl)
      (by rw [hs17, hs16]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hW4.bind fun s18 m18 ⟨hm18, hld18, hnt18, hnp18, hpc18, hx2_18, _, hx12_18⟩ => ?_
  subst m18
  have hx2_18' : s18.regs.X2 = 0x0f90#32 := by
    rw [hx2_18, hs17, hs16]
    rfl
  have hx12_18' : s18.regs.X12 = 0x0fd0#32 := by
    rw [hx12_18, hs17, hs16]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    decide
  have hAdd32 := coreIoExec_of_slBlock 2 0x06a0 1 _ s18 m15 [] dec_lpAdd32
    hld18 hnt18 hnp18 hpc18
      (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd32
  refine hAdd32.bind fun s19 m19 ⟨hs19, hm19, hld19, hnt19, hnp19⟩ => ?_
  subst m19
  have hCallT2 := coreIoExec_jal 2 0x06a2 .x1 (-796) 2 0x06a4#32 0x0386#32 s19 m15
    chk_lpMulT2 (by decide) (by decide) hld19 hnt19 hnp19
    (by rw [hs19]; dsimp only; rw [hpc18]; decide)
  refine hCallT2.bind fun s20 m20 ⟨hs20, hm20, hld20, hnt20, hnp20⟩ => ?_
  subst m20
  have hMulT2 := feMulFifo_exec 2 s20 m15 0x0f90#32 0x0fb0#32 0x0fd0#32 0x06a4#32
    inp.eH inp.hH heHL hhHL ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdHh (by decide)
    hld20 hnt20 hnp20 (by rw [hs20]; rfl) (by rw [hs20]; rfl)
    (by rw [hs20, hs19]; exact hx2_18')
    (by rw [hs20, hs19]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_18']; decide)
    (by rw [hs20, hs19]; exact hx12_18')
  refine hMulT2.bind fun s21 m21 ⟨hrdT2, hFr21, hld21, hnt21, hnp21, hpc21, hx2_21, _⟩ => ?_
  rw [ht2] at hrdT2
  have hZ2h21 : readWords m21 0x0f90#32 8 = z2h := by
    rw [← hZ2h15]
    exact readWords_agree_frame_c2d m15 m21 0x0f90#32 8 (by decide) fun k hk =>
      hFr21 _ (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2,
          show (0x0f90#32 + (-64 : Int64).toBitVec.setWidth 32).toNat = 0x0f50 by decide]; omega)
        (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0f90#32) (k := 4 * k) (by show 0x0f90 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega)
  have hJ21 : m21.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hFr21 _ (by decide) (by decide), hJ15]
  have hLo21 : m21.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = inp.cmdLo := by
    rw [hFr21 _ (by decide) (by decide), hLo15]
  rcases s21 with ⟨pc21,
    ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
    r26a, r27a, tr21, pwb21⟩
  dsimp only at hnt21 hnp21 hpc21 hx2_21
  subst tr21
  subst pwb21
  subst hpc21
  subst r2a
  let st21 : BioCoreState :=
    ⟨0x06a4#32,
      ⟨r1a, 0x0f90#32, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
     r26a, r27a, false, none⟩
  have hDblMArgs := coreIoExec_of_slBlock 2 0x06a4 2 _ st21 m21 [] dec_lpDblMemArgs
    hld21 rfl rfl rfl
      (by dsimp only [st21, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st21, evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hDblMArgs
  refine hDblMArgs.bind fun s22 m22 ⟨hs22, hm22, hld22, hnt22, hnp22⟩ => ?_
  subst m22
  have hCallDblM := coreIoExec_jal 2 0x06a8 .x1 (-1696) 2 0x06aa#32 0x0008#32 s22 m21
    chk_lpDblMem (by decide) (by decide) hld22 hnt22 hnp22 (by rw [hs22]; dsimp only; decide)
  refine hCallDblM.bind fun s23 m23 ⟨hs23, hm23, hld23, hnt23, hnp23⟩ => ?_
  subst m23
  have hZ2hLen : z2h.length = 8 := by
    rw [← hz2h]
    exact (feMulWords_spec _ _ (pfSub8Words_spec _ _ hDhLen hChLen).1
      (pfAdd8Words_spec _ _ hDhLen hChLen).1).1
  have hDblM := fe_dbl_mem_exec s23 m21 0x0f90#32 0x0f90#32 0x06aa#32 z2h hZ2hLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (Or.inl rfl) hZ2h21
    (by decide) hld23 hnt23 hnp23 (by rw [hs23]) (by rw [hs23]; rfl)
    (by rw [hs23, hs22]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs23, hs22]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hDblM.bind fun s24 m24 ⟨hrdDl, hAg24, hld24, hnt24, hnp24, hpc24, hx2_24, _⟩ => ?_
  rw [hdL] at hrdDl
  have hx2_24' : s24.regs.X2 = 0x0f90#32 := by
    rw [hx2_24, hs23, hs22]
    rfl
  have hT2_24 : readWords m24 0x0fb0#32 8 = t2 := by
    rw [← hrdT2]
    exact readWords_agree_frame_c2d m21 m24 0x0fb0#32 8 (by decide) fun k hk =>
      hAg24 _ (Or.inr (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0fb0#32) (k := 4 * k) (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hJ24 : m24.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    rw [hAg24 _ (Or.inr (by decide)), hJ21]
  have hLo24 : m24.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = inp.cmdLo := by
    rw [hAg24 _ (Or.inr (by decide)), hLo21]
  have hDlLen : dL.length = 8 := by
    rw [← hdL]
    exact (feDbl8Words_spec _ hZ2hLen).1
  have hT2Len : t2.length = 8 := by
    rw [← ht2]
    exact (feMulWords_spec inp.eH inp.hH heHL hhHL).1
  have hMl := c2_madd_lo_exec s24 m24 dL t2 inp.cmdLo j
    hDlLen hT2Len hCmdLo hj hrdDl hT2_24 hJ24 hLo24 hld24 hnt24 hnp24 hpc24 hx2_24'
  rw [hml] at hMl
  exact hMl

@[expose] public section

/-- Full `CoreIoExec` specification for one `.Lc2_loop` iteration (`0x05e0..0x06c8`, `j ≤ 21`). -/
theorem c2_loop_iter_exec (st : BioCoreState) (im : Imem)
    (z0 : List (BitVec 32)) (inp : C2IterInputs) (j : Nat)
    (hzLen : z0.length = 8) (hValid : inp.Valid) (hj : j ≤ 21)
    (hrdZ : readWords im 0x0f90#32 8 = z0)
    (hrdJ : im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 j)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x05e0#32) (hx2 : st.regs.X2 = 0x0f90#32) :
    CoreIoExec (activeCoreId 2) (c2LoopIterTrace z0 inp)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = (c2IterStep z0 inp).zNext ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) =
          (if j = 0 then (-1#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if j = 0 then 0x06ca#32 else 0x05e0#32) ∧ s.regs.X2 = 0x0f90#32) := by
  dsimp only [c2LoopIterTrace, c2IterStep]
  exact (c2_loop_w0w2_exec st im z0 inp j hzLen hValid hrdZ hrdJ hload hnt hnp hpc hx2).bind
    fun s1 m1 ⟨hrdCh, hJ1, hHi1, hLo1, hld1, hnt1, hnp1, hpc1, hx2_1⟩ =>
      c2_loop_w3w6_exec s1 m1 inp j hValid hj hrdCh hJ1 hHi1 hLo1 hld1 hnt1 hnp1 hpc1 hx2_1

end

/-! ## 4. `_start` + `main` Init (`0x0000->0x06aa`) & Phase 1–4 Prep Driver (`0x0000->0x070c`) -/

private theorem dec_c2Start :
    decodeSLBlock 2 0x0000 1 = some [(0x0000, .imm .lui .x2 .x0 1, 4)] := by decide +kernel
private theorem chk_c2StartJ : checkJalAt 2 0x0004 .x0 1422 2 = true := by decide +kernel
private theorem dec_c2InitPro :
    decodeSLBlock 2 0x0592 5 = some
      [(0x0592, .imm .addi .x2 .x2 (-112), 2), (0x0594, .fifoPop .x14 ⟨3, by decide⟩, 2),
       (0x0596, .sw .x14 .x2 104, 2), (0x0598, .imm .addi .x12 .x2 32, 2),
       (0x059a, .imm .addi .x11 .x0 8, 2)] := by decide +kernel
private theorem dec_c2InitPopXBody :
    decodeSLBlock 2 0x059c 4 = some
      [(0x059c, .fifoPop .x14 ⟨2, by decide⟩, 2), (0x059e, .sw .x14 .x12 0, 2),
       (0x05a0, .imm .addi .x12 .x12 4, 2), (0x05a2, .imm .addi .x11 .x11 (-1), 2)] := by
         decide +kernel
private theorem chk_c2InitPopXBne : checkBranchAt 2 0x05a4 1 .x11 .x0 (-8) 2 = true := by
  decide +kernel
private theorem dec_c2InitA064 :
    decodeSLBlock 2 0x05a6 1 = some [(0x05a6, .imm .addi .x10 .x2 64, 2)] := by decide +kernel
private theorem chk_c2InitPopY : checkJalAt 2 0x05a8 .x1 (-264) 2 = true := by decide +kernel
private theorem dec_c2InitDbl1Args :
    decodeSLBlock 2 0x05aa 2 = some
      [(0x05aa, .bin .add .x10 .x0 .x2, 2), (0x05ac, .imm .addi .x11 .x2 32, 2)] := by
        decide +kernel
private theorem chk_c2InitDbl1 : checkJalAt 2 0x05ae .x1 (-1446) 2 = true := by decide +kernel
private theorem chk_c2InitPush2X : checkJalAt 2 0x05b0 .x1 (-288) 2 = true := by decide +kernel
private theorem dec_c2InitEv0Args :
    decodeSLBlock 2 0x05b2 3 = some
      [(0x05b2, .imm .addi .x13 .x0 1, 2), (0x05b4, .evSet .x13, 2),
       (0x05b6, .imm .addi .x11 .x2 64, 2)] := by decide +kernel
private theorem chk_c2InitDbl2 : checkJalAt 2 0x05b8 .x1 (-1456) 2 = true := by decide +kernel
private theorem chk_c2InitPush2Y : checkJalAt 2 0x05ba .x1 (-266) 2 = true := by decide +kernel
private theorem dec_c2InitEv1Mul :
    decodeSLBlock 2 0x05bc 5 = some
      [(0x05bc, .imm .addi .x13 .x0 2, 2), (0x05be, .evSet .x13, 2),
       (0x05c0, .imm .addi .x10 .x2 32, 2), (0x05c2, .bin .add .x11 .x0 .x10, 2),
       (0x05c4, .imm .addi .x12 .x2 64, 2)] := by decide +kernel
private theorem chk_c2InitMul : checkJalAt 2 0x05c6 .x1 (-1374) 2 = true := by decide +kernel
private theorem dec_c2InitDPre :
    decodeSLBlock 2 0x05c8 4 = some
      [(0x05c8, .imm .addi .x13 .x0 8, 2), (0x05ca, .sw .x13 .x2 0, 2),
       (0x05cc, .imm .addi .x10 .x2 4, 2), (0x05ce, .imm .addi .x11 .x0 7, 2)] := by decide +kernel
private theorem dec_c2InitZeroBody :
    decodeSLBlock 2 0x05d0 3 = some
      [(0x05d0, .sw .x0 .x10 0, 4), (0x05d4, .imm .addi .x10 .x10 4, 2),
       (0x05d6, .imm .addi .x11 .x11 (-1), 2)] := by decide +kernel
private theorem chk_c2InitZeroBne : checkBranchAt 2 0x05d8 1 .x11 .x0 (-8) 2 = true := by
  decide +kernel
private theorem dec_c2InitJ21 :
    decodeSLBlock 2 0x05da 2 = some
      [(0x05da, .imm .addi .x10 .x0 21, 2), (0x05dc, .sw .x10 .x2 96, 2)] := by decide +kernel
private theorem chk_c2InitJMl : checkJalAt 2 0x05de .x0 204 2 = true := by decide +kernel

private theorem c2InitPopXLoop_exec (n : Nat) :
    ∀ (xs : List (BitVec 32)) (st : BioCoreState) (im : Imem) (dst : BitVec 32),
      1 ≤ n → n ≤ 8 → xs.length = n → isCoreStackRange 2 dst n →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x059c#32 → st.regs.X11 = BitVec.ofNat 32 n → st.regs.X12 = dst →
      CoreIoExec (activeCoreId 2) (c2InitPopXTrace xs)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          readWords m dst n = xs ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x05a6#32 ∧ s.regs.X2 = st.regs.X2) := by
  induction n with
  | zero =>
    intro _ _ _ _ hge
    omega
  | succ k ih =>
    intro xs st im dst _ hle hxLen hdst hld hnt hnp hpc hx11 hx12
    cases xs with
    | nil => simp at hxLen
    | cons x xRest =>
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    have hdStk : isCoreStackAddr 2 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx11 hx12
    subst tr
    subst pwb
    subst hpc
    subst r11
    subst r12
    let st0 : BioCoreState :=
      ⟨0x059c#32,
        ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, BitVec.ofNat 32 (k + 1), dst, r13, r14, r15⟩,
       r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 2 0x059c 4 _ st0 im [x] dec_c2InitPopXBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨List.cons_ne_nil _ _, hdStk, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set, List.headD, List.tail] at hBody
    have hTr : c2InitPopXTrace (x :: xRest) =
        [(0x059c#32, .fifoPop ⟨2, by decide⟩ x), (0x059e#32, .pure),
         (0x05a0#32, .pure),
           (0x05a2#32, .pure)] ++ ([(0x05a4#32, .pure)] ++ c2InitPopXTrace xRest) := by
      simp only [c2InitPopXTrace, List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1V : s1.pc = 0x05a4#32 ∧ s1.regs.X2 = r2 ∧
        s1.regs.X11 = BitVec.ofNat 32 k ∧ s1.regs.X12 = dst + 4#32 ∧
        m1 = im.writeWord (dst.extractLsb' 2 10) x := by
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1, hm1]
      dsimp only
      rw [h0i, h4i, hm1i, BitVec.add_zero, hkDec]
      exact ⟨by decide, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 2 0x05a4 1 .x11 .x0 (-8) 2 0x059c#32 0x05a6#32 s1 m1
      chk_c2InitPopXBne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAg1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1V.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      cases xRest with
      | cons _ _ => simp at hxLen
      | nil =>
      have hs2Pc : s2.pc = 0x05a6#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        have hrd1 : readWords m1 dst 1 = [x] := by
          simp only [readWords, hs1V.2.2.2.2, WordMem.readWord_writeWord_same]
        exact ⟨hrd1, hAg1, hld2, hnt2, hnp2, hs2Pc, by rw [hs2]; exact hs1V.2.1⟩
    | succ k' =>
      have hs2Pc : s2.pc = 0x059c#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 := bv32_add_const_c2d (by omega)
      have hRec := ih xRest s2 m1 (dst + 4#32) (by omega) (by omega) (by simpa using hxLen)
        ⟨by omega, by omega, by omega⟩ hld2 hnt2 hnp2 hs2Pc
        (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2.1)
      refine hRec.conseq (fun _ _ h => h) fun s m ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM, hx2M⟩ => ?_
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = x := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1V.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        rw [hAgM idx (by rw [hd4ToNat]; omega)]
        exact hAg1 idx hOut
      rw [hs2] at hx2M
      dsimp only at hx2M
      rw [hs1V.2.1] at hx2M
      refine ⟨?_, hAgAll, hldM, hntM, hnpM, hpcM, hx2M⟩
      show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
      rw [hrd0, hrdM]

private theorem c2InitZeroLoop_exec (n : Nat) :
    ∀ (st : BioCoreState) (im : Imem) (dst : BitVec 32),
      1 ≤ n → n ≤ 7 → isCoreStackRange 2 dst n →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x05d0#32 → st.regs.X10 = dst → st.regs.X11 = BitVec.ofNat 32 n →
      CoreIoExec (activeCoreId 2)
        (pureOffsTrace 0 (List.replicate n [0x05d0, 0x05d4, 0x05d6, 0x05d8]).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          readWords m dst n = List.replicate n 0#32 ∧
          imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + n) ∧
          coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x05da#32 ∧ s.regs.X2 = st.regs.X2) := by
  induction n with
  | zero =>
    intro _ _ _ hge
    omega
  | succ k ih =>
    intro st im dst _ hle hdst hld hnt hnp hpc hx10 hx11
    rcases hdst with ⟨hdLo, hdAl, hdLt⟩
    have hdStk : isCoreStackAddr 2 (dst + (0 : Int64).toBitVec.setWidth 32) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨hdLo, by omega, hdAl⟩
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx10 hx11
    subst tr
    subst pwb
    subst hpc
    subst r10
    subst r11
    let st0 : BioCoreState :=
      ⟨0x05d0#32,
        ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst, BitVec.ofNat 32 (k + 1), r12, r13, r14, r15⟩,
       r26, r27, false, none⟩
    have hBody := coreIoExec_of_slBlock 2 0x05d0 3 _ st0 im [] dec_c2InitZeroBody
      hld rfl rfl rfl (by
        dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hdStk, trivial, trivial, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set] at hBody
    have hTr : pureOffsTrace 0 (List.replicate (k + 1) [0x05d0, 0x05d4, 0x05d6, 0x05d8]).flatten =
        [(0x05d0#32, .pure), (0x05d4#32, .pure), (0x05d6#32, .pure)] ++
        ([(0x05d8#32, .pure)] ++
          pureOffsTrace 0 (List.replicate k [0x05d0, 0x05d4, 0x05d6, 0x05d8]).flatten) := by
      simp only [List.replicate_succ, List.flatten_cons, pureOffsTrace, List.map_cons,
        List.cons_append, List.nil_append]
    rw [hTr]
    refine hBody.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    have hs1V : s1.pc = 0x05d8#32 ∧ s1.regs.X2 = r2 ∧
        s1.regs.X10 = dst + 4#32 ∧ s1.regs.X11 = BitVec.ofNat 32 k ∧
        m1 = im.writeWord (dst.extractLsb' 2 10) 0#32 := by
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hm1i : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
      have hkDec : BitVec.ofNat 32 (k + 1) + (-1#32 : BitVec 32) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]; omega
      rw [hs1, hm1]
      dsimp only
      rw [h0i, h4i, hm1i, BitVec.add_zero, hkDec]
      exact ⟨by decide, rfl, rfl, rfl, rfl⟩
    have hBne := coreIoExec_branch 2 0x05d8 1 .x11 .x0 (-8) 2 0x05d0#32 0x05da#32 s1 m1
      chk_c2InitZeroBne (by decide) (by decide) hld1 hnt1 hnp1 hs1V.1
    refine hBne.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    subst m2
    have hAg1 : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + (k + 1)) := by
      rw [hs1V.2.2.2.2]
      exact imemAgreeOutside_writeWord
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega)
        (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega) _
    cases k with
    | zero =>
      have hs2Pc : s2.pc = 0x05da#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        decide
      exact .nil fun s m ⟨hs, hm⟩ => by
        subst s
        subst m
        have hrd1 : readWords m1 dst 1 = [0#32] := by
          simp only [readWords, hs1V.2.2.2.2, WordMem.readWord_writeWord_same]
        exact ⟨hrd1, hAg1, hld2, hnt2, hnp2, hs2Pc, by rw [hs2]; exact hs1V.2.1⟩
    | succ k' =>
      have hs2Pc : s2.pc = 0x05d0#32 := by
        simp only [hs2, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs1V.2.2.2.1]
        have hne0 : BitVec.ofNat 32 (k' + 1) ≠ 0#32 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [bne_iff_ne, hne0]
      have hd4ToNat : (dst + 4#32).toNat = dst.toNat + 4 := bv32_add_const_c2d (by omega)
      have hRec := ih s2 m1 (dst + 4#32) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
        hld2 hnt2 hnp2 hs2Pc (by rw [hs2]; exact hs1V.2.2.1) (by rw [hs2]; exact hs1V.2.2.2.1)
      refine hRec.conseq (fun _ _ h => h) fun s m ⟨hrdM, hAgM, hldM, hntM, hnpM, hpcM, hx2M⟩ => ?_
      have hrd0 : m.readWord (dst.extractLsb' 2 10) = 0#32 := by
        rw [hAgM (dst.extractLsb' 2 10) (Or.inl (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4ToNat]; omega)),
          hs1V.2.2.2.2, WordMem.readWord_writeWord_same]
      have hAgAll : imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + (k' + 2)) :=
        fun idx hOut => by
        rw [hAgM idx (by rw [hd4ToNat]; omega)]
        exact hAg1 idx hOut
      rw [hs2] at hx2M
      dsimp only at hx2M
      rw [hs1V.2.1] at hx2M
      refine ⟨?_, hAgAll, hldM, hntM, hnpM, hpcM, hx2M⟩
      show m.readWord (dst.extractLsb' 2 10) :: readWords m (dst + 4#32) (k' + 1) = _
      rw [hrd0, hrdM]
      rfl

@[expose] public section

/-- Full `CoreIoExec` specification for Core 2 `_start` + `main` init (`0x0000` -> `0x06aa`). -/
theorem c2_init_exec (st : BioCoreState) (im : Imem)
    (cmdLo21 : BitVec 32) (xInit yInit : List (BitVec 32))
    (hxLen : xInit.length = 8) (hyLen : yInit.length = 8)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    CoreIoExec (activeCoreId 2) (c2InitTrace cmdLo21 xInit yInit)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m 0x0f90#32 8 = c2InitDWords ∧
        readWords m 0x0fb0#32 8 = feMulWords xInit yInit ∧
        m.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = 21#32 ∧
        m.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x06aa#32 ∧ s.regs.X2 = 0x0f90#32) := by
  have hTr : c2InitTrace cmdLo21 xInit yInit =
      [(0x0000#32, .pure)] ++
      ([(0x0004#32, .pure)] ++
       ([(0x0592#32, .pure), (0x0594#32, .fifoPop ⟨3, by decide⟩ cmdLo21),
         (0x0596#32, .pure), (0x0598#32, .pure), (0x059a#32, .pure)] ++
        (c2InitPopXTrace xInit ++
         ([(0x05a6#32, .pure)] ++
          ([(0x05a8#32, .pure)] ++
           (fifoPopCTrace 0x04a0 ⟨3, by decide⟩ yInit ++
            ([(0x05aa#32, .pure), (0x05ac#32, .pure)] ++
             ([(0x05ae#32, .pure)] ++
              (feDblMemTrace ++
               ([(0x05b0#32, .pure)] ++
                (fifoPushCTrace 0x0490 ⟨2, by decide⟩ (feDbl8Words xInit) ++
                 ([(0x05b2#32, .pure), (0x05b4#32, .evSet 1#24), (0x05b6#32, .pure)] ++
                  ([(0x05b8#32, .pure)] ++
                   (feDblMemTrace ++
                    ([(0x05ba#32, .pure)] ++
                     (fifoPushCTrace 0x04b0 ⟨3, by decide⟩ (feDbl8Words yInit) ++
                      ([(0x05bc#32, .pure), (0x05be#32, .evSet 2#24), (0x05c0#32, .pure),
                        (0x05c2#32, .pure), (0x05c4#32, .pure)] ++
                       ([(0x05c6#32, .pure)] ++
                        (feMulMemTrace 2 ++
                         ([(0x05c8#32, .pure), (0x05ca#32, .pure), (0x05cc#32, .pure),
                           (0x05ce#32, .pure)] ++
                          (pureOffsTrace 0
                            (List.replicate 7 [0x05d0, 0x05d4, 0x05d6, 0x05d8]).flatten ++
                           ([(0x05da#32, .pure), (0x05dc#32, .pure)] ++
                            [(0x05de#32, .pure)])))))))))))))))))))))) := by
    simp only [c2InitTrace, pureOffsTrace, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  have hStart := coreIoExec_of_slBlock 2 0x0000 1 _ st im [] dec_c2Start
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hStart
  refine hStart.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hJMain := coreIoExec_jal 2 0x0004 .x0 1422 2 0x0006#32 0x0592#32 s1 im
    chk_c2StartJ (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; rw [hpc]; decide)
  refine hJMain.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hs2V : s2.pc = 0x0592#32 ∧ s2.regs.X2 = 0x1000#32 := by
    refine ⟨by rw [hs2], ?_⟩
    rw [hs2, hs1]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    decide
  rcases s2 with ⟨pc2, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr2, pwb2⟩
  dsimp only at hnt2 hnp2 hs2V
  rcases hs2V with ⟨rfl, rfl⟩
  subst tr2
  subst pwb2
  let st2 : BioCoreState :=
    ⟨0x0592#32, ⟨r1, 0x1000#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPro := coreIoExec_of_slBlock 2 0x0592 5 _ st2 im [cmdLo21] dec_c2InitPro
    hld2 rfl rfl rfl (by
      dsimp only [st2, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, List.cons_ne_nil _ _, ⟨by decide, by decide, by decide⟩, trivial, trivial,
        trivial⟩)
  dsimp only [st2, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail] at hPro
  refine hPro.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  have hs3V : s3.pc = 0x059c#32 ∧ s3.regs.X2 = 0x0f90#32 ∧ s3.regs.X11 = 8#32 ∧
      s3.regs.X12 = 0x0fb0#32 ∧
      m3 = im.writeWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) cmdLo21 := by
    have hff8 : (0x1000#32 : BitVec 32) + (-112 : Int64).toBitVec.setWidth 32 +
        (104 : Int64).toBitVec.setWidth 32 = 0x0ff8#32 := by decide
    rw [hs3, hm3]
    dsimp only
    rw [hff8]
    exact ⟨by decide, by decide, by decide, by decide, rfl⟩
  have hPopX := c2InitPopXLoop_exec 8 xInit s3 m3 0x0fb0#32 (by omega) (by omega) hxLen
    ⟨by decide, by decide, by decide⟩ hld3 hnt3 hnp3 hs3V.1 hs3V.2.2.1 hs3V.2.2.2.1
  refine hPopX.bind fun s4 m4 ⟨hrdX, hAg4, hld4, hnt4, hnp4, hpc4, hx2_4⟩ => ?_
  rw [hs3V.2.1] at hx2_4
  have hCmd4 : m4.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 := by
    rw [hAg4 _ (Or.inr (by decide)), hs3V.2.2.2.2, WordMem.readWord_writeWord_same]
  have hA064 := coreIoExec_of_slBlock 2 0x05a6 1 _ s4 m4 [] dec_c2InitA064
    hld4 hnt4 hnp4 hpc4 (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hA064
  refine hA064.bind fun s5 m5 ⟨hs5, hm5, hld5, hnt5, hnp5⟩ => ?_
  subst m5
  have hCallPopY := coreIoExec_jal 2 0x05a8 .x1 (-264) 2 0x05aa#32 0x04a0#32 s5 m4
    chk_c2InitPopY (by decide) (by decide) hld5 hnt5 hnp5
    (by rw [hs5]; dsimp only; rw [hpc4]; decide)
  refine hCallPopY.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  subst m6
  have hPopY := c2_pop_x19_exec s6 m4 0x0fd0#32 0x05aa#32 yInit hyLen
    ⟨by decide, by decide, by decide⟩ (by decide) hld6 hnt6 hnp6
    (by rw [hs6]) (by rw [hs6]; rfl)
    (by rw [hs6, hs5]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; rw [hx2_4]; decide)
  refine hPopY.bind fun s7 m7 ⟨hm7, hld7, hnt7, hnp7, hpc7, hx2_7, _⟩ => ?_
  rw [hs6, hs5] at hx2_7
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_7
  rw [hx2_4] at hx2_7
  have hAg7 : imemAgreeOutside m4 m7 (0x0fd0 / 4) (0x0fd0 / 4 + 8) := by
    rw [hm7]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by rw [hyLen]; decide)
      (by rw [hyLen]; decide)
  have hrdY7 : readWords m7 0x0fd0#32 8 = yInit := by
    rw [hm7]
    have h := readWords_writeWords_same m4 0x0fd0#32 yInit (by decide) (by rw [hyLen]; decide)
    rwa [hyLen] at h
  have hrdX7 : readWords m7 0x0fb0#32 8 = xInit := by
    rw [← hrdX]
    exact readWords_agree_frame_c2d m4 m7 0x0fb0#32 8 (by decide) fun k hk =>
      hAg7 _ (Or.inl (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0fb0#32) (k := 4 * k) (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hCmd7 : m7.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 := by
    rw [hAg7 _ (Or.inr (by decide)), hCmd4]
  rcases s7 with ⟨pc7,
    ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
    r26', r27', tr7, pwb7⟩
  dsimp only at hnt7 hnp7 hpc7 hx2_7
  subst tr7
  subst pwb7
  subst hpc7
  subst r2'
  let st7 : BioCoreState :=
    ⟨0x05aa#32,
      ⟨r1', 0x0f90#32, r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13', r14', r15'⟩,
     r26', r27', false, none⟩
  have hDbl1Args := coreIoExec_of_slBlock 2 0x05aa 2 _ st7 m7 [] dec_c2InitDbl1Args
    hld7 rfl rfl rfl
      (by dsimp only [st7, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st7, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hDbl1Args
  refine hDbl1Args.bind fun s8 m8 ⟨hs8, hm8, hld8, hnt8, hnp8⟩ => ?_
  subst m8
  have hCallDbl1 := coreIoExec_jal 2 0x05ae .x1 (-1446) 2 0x05b0#32 0x0008#32 s8 m7
    chk_c2InitDbl1 (by decide) (by decide) hld8 hnt8 hnp8 (by rw [hs8]; dsimp only; decide)
  refine hCallDbl1.bind fun s9 m9 ⟨hs9, hm9, hld9, hnt9, hnp9⟩ => ?_
  subst m9
  have hDbl1 := fe_dbl_mem_exec s9 m7 0x0f90#32 0x0fb0#32 0x05b0#32 xInit hxLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
      (Or.inr (Or.inl (by decide)))
    hrdX7 (by decide) hld9 hnt9 hnp9 (by rw [hs9]) (by rw [hs9]; rfl)
    (by rw [hs9, hs8]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs9, hs8]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hDbl1.bind fun s10 m10 ⟨hrd2X, hAg10, hld10, hnt10, hnp10, hpc10, hx2_10, hx10_10⟩ => ?_
  have hx2_10' : s10.regs.X2 = 0x0f90#32 := by
    rw [hx2_10, hs9, hs8]
    rfl
  have hCallPush2X := coreIoExec_jal 2 0x05b0 .x1 (-288) 2 0x05b2#32 0x0490#32 s10 m10
    chk_c2InitPush2X (by decide) (by decide) hld10 hnt10 hnp10 hpc10
  refine hCallPush2X.bind fun s11 m11 ⟨hs11, hm11, hld11, hnt11, hnp11⟩ => ?_
  subst m11
  have hPush2X := c2_push_x18_exec s11 m10 0x0f90#32 0x05b2#32 (feDbl8Words xInit)
    ⟨by decide, by decide⟩ hrd2X (by decide) hld11 hnt11 hnp11
    (by rw [hs11]) (by rw [hs11]; rfl) (by rw [hs11]; exact hx10_10)
  refine hPush2X.bind fun s12 m12 ⟨hm12, hld12, hnt12, hnp12, hpc12, hx2_12, hx10_12⟩ => ?_
  subst m12
  rw [hs11] at hx2_12
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_12
  rw [hx2_10'] at hx2_12
  rcases s12 with ⟨pc12,
    ⟨r1a, r2a, r3a, r4a, r5a, r6a, r7a, r8a, r9a, r10a, r11a, r12a, r13a, r14a, r15a⟩,
    r26a, r27a, tr12, pwb12⟩
  dsimp only at hnt12 hnp12 hpc12 hx2_12 hx10_12
  subst tr12
  subst pwb12
  subst hpc12
  subst r2a
  subst r10a
  let st12 : BioCoreState :=
    ⟨0x05b2#32,
      ⟨r1a, 0x0f90#32, r3a, r4a, r5a, r6a, r7a, r8a, r9a, 0x0f90#32, r11a, r12a, r13a, r14a, r15a⟩,
     r26a, r27a, false, none⟩
  have hEv0 := coreIoExec_of_slBlock 2 0x05b2 3 _ st12 m10 [] dec_c2InitEv0Args
    hld12 rfl rfl rfl
      (by dsimp only [st12, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st12, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hEv0
  refine hEv0.bind fun s13 m13 ⟨hs13, hm13, hld13, hnt13, hnp13⟩ => ?_
  subst m13
  have hCallDbl2 := coreIoExec_jal 2 0x05b8 .x1 (-1456) 2 0x05ba#32 0x0008#32 s13 m10
    chk_c2InitDbl2 (by decide) (by decide) hld13 hnt13 hnp13 (by rw [hs13]; dsimp only; decide)
  refine hCallDbl2.bind fun s14 m14 ⟨hs14, hm14, hld14, hnt14, hnp14⟩ => ?_
  subst m14
  have hrdY10 : readWords m10 0x0fd0#32 8 = yInit := by
    rw [← hrdY7]
    exact readWords_agree_frame_c2d m7 m10 0x0fd0#32 8 (by decide) fun k hk =>
      hAg10 _ (Or.inr (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hDbl2 := fe_dbl_mem_exec s14 m10 0x0f90#32 0x0fd0#32 0x05ba#32 yInit hyLen
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
      (Or.inr (Or.inl (by decide)))
    hrdY10 (by decide) hld14 hnt14 hnp14 (by rw [hs14]) (by rw [hs14]; rfl)
    (by rw [hs14, hs13]; rfl)
      (by rw [hs14, hs13]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hDbl2.bind fun s15 m15 ⟨hrd2Y, hAg15, hld15, hnt15, hnp15, hpc15, hx2_15, hx10_15⟩ => ?_
  have hx2_15' : s15.regs.X2 = 0x0f90#32 := by
    rw [hx2_15, hs14, hs13]
    rfl
  have hCallPush2Y := coreIoExec_jal 2 0x05ba .x1 (-266) 2 0x05bc#32 0x04b0#32 s15 m15
    chk_c2InitPush2Y (by decide) (by decide) hld15 hnt15 hnp15 hpc15
  refine hCallPush2Y.bind fun s16 m16 ⟨hs16, hm16, hld16, hnt16, hnp16⟩ => ?_
  subst m16
  have hPush2Y := c2_push_x19_exec s16 m15 0x0f90#32 0x05bc#32 (feDbl8Words yInit)
    ⟨by decide, by decide⟩ hrd2Y (by decide) hld16 hnt16 hnp16
    (by rw [hs16]) (by rw [hs16]; rfl) (by rw [hs16]; exact hx10_15)
  refine hPush2Y.bind fun s17 m17 ⟨hm17, hld17, hnt17, hnp17, hpc17, hx2_17, _⟩ => ?_
  subst m17
  rw [hs16] at hx2_17
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hx2_17
  rw [hx2_15'] at hx2_17
  rcases s17 with ⟨pc17,
    ⟨r1b, r2b, r3b, r4b, r5b, r6b, r7b, r8b, r9b, r10b, r11b, r12b, r13b, r14b, r15b⟩,
    r26b, r27b, tr17, pwb17⟩
  dsimp only at hnt17 hnp17 hpc17 hx2_17
  subst tr17
  subst pwb17
  subst hpc17
  subst r2b
  let st17 : BioCoreState :=
    ⟨0x05bc#32,
      ⟨r1b, 0x0f90#32, r3b, r4b, r5b, r6b, r7b, r8b, r9b, r10b, r11b, r12b, r13b, r14b, r15b⟩,
     r26b, r27b, false, none⟩
  have hEv1 := coreIoExec_of_slBlock 2 0x05bc 5 _ st17 m15 [] dec_c2InitEv1Mul
    hld17 rfl rfl rfl
      (by dsimp only [st17, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  dsimp only [st17, evalSLBlock, execMini, evalBinOp3, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEv1
  refine hEv1.bind fun s18 m18 ⟨hs18, hm18, hld18, hnt18, hnp18⟩ => ?_
  subst m18
  have hCallMul := coreIoExec_jal 2 0x05c6 .x1 (-1374) 2 0x05c8#32 0x0068#32 s18 m15
    chk_c2InitMul (by decide) (by decide) hld18 hnt18 hnp18 (by rw [hs18]; dsimp only; decide)
  refine hCallMul.bind fun s19 m19 ⟨hs19, hm19, hld19, hnt19, hnp19⟩ => ?_
  subst m19
  have hrdX15 : readWords m15 0x0fb0#32 8 = xInit := by
    rw [← hrdX7]
    exact readWords_agree_frame_c2d m7 m15 0x0fb0#32 8 (by decide) fun k hk => by
      have h2 :=
        bv32_add_const_c2d (a := 0x0fb0#32) (k := 4 * k) (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
      have hout : ((0x0fb0#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat < 0x0f90 / 4 ∨
          0x0f90 / 4 + 8 ≤ ((0x0fb0#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat := by
        right
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]
        omega
      rw [hAg15 _ hout, hAg10 _ hout]
  have hrdY15 : readWords m15 0x0fd0#32 8 = yInit := by
    rw [← hrdY10]
    exact readWords_agree_frame_c2d m10 m15 0x0fd0#32 8 (by decide) fun k hk =>
      hAg15 _ (Or.inr (by
        have h2 :=
          bv32_add_const_c2d (a := 0x0fd0#32) (k := 4 * k) (by show 0x0fd0 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2]; omega))
  have hCmd15 : m15.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 := by
    rw [hAg15 _ (Or.inr (by decide)), hAg10 _ (Or.inr (by decide)), hCmd7]
  have hMul := feMul_exec 2 s19 m15 0x0f90#32 0x0fb0#32 0x0fb0#32 0x0fd0#32 0x05c8#32
    xInit yInit hxLen hyLen ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (Or.inl (by decide)) ⟨by decide, by decide⟩ (by decide) (Or.inr (by decide))
    ⟨by decide, by decide⟩ (Or.inr (by decide)) hrdX15 hrdY15 (by decide)
    hld19 hnt19 hnp19 (by rw [hs19]; rfl) (by rw [hs19]; rfl)
    (by rw [hs19, hs18]; rfl)
    (by rw [hs19, hs18]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs19, hs18]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
    (by rw [hs19, hs18]; dsimp only [X25519_1Bio.setSReg, BioRegs.set]; decide)
  refine hMul.bind fun s20 m20 ⟨hrdT, hFr20, hld20, hnt20, hnp20, hpc20, hx2_20, _⟩ => ?_
  have hCmd20 : m20.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 := by
    rw [hFr20 _ (by decide) (by decide), hCmd15]
  rcases s20 with ⟨pc20,
    ⟨r1c, r2c, r3c, r4c, r5c, r6c, r7c, r8c, r9c, r10c, r11c, r12c, r13c, r14c, r15c⟩,
    r26c, r27c, tr20, pwb20⟩
  dsimp only at hnt20 hnp20 hpc20 hx2_20
  subst tr20
  subst pwb20
  subst hpc20
  subst r2c
  let st20 : BioCoreState :=
    ⟨0x05c8#32,
      ⟨r1c, 0x0f90#32, r3c, r4c, r5c, r6c, r7c, r8c, r9c, r10c, r11c, r12c, r13c, r14c, r15c⟩,
     r26c, r27c, false, none⟩
  have hDPre := coreIoExec_of_slBlock 2 0x05c8 4 _ st20 m20 [] dec_c2InitDPre
    hld20 rfl rfl rfl (by
      dsimp only [st20, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial, trivial, trivial⟩)
  dsimp only [st20, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hDPre
  refine hDPre.bind fun s21 m21 ⟨hs21, hm21, hld21, hnt21, hnp21⟩ => ?_
  have hs21V : s21.pc = 0x05d0#32 ∧ s21.regs.X2 = 0x0f90#32 ∧ s21.regs.X10 = 0x0f94#32 ∧
      s21.regs.X11 = 7#32 ∧
        m21 = m20.writeWord ((0x0f90#32 : BitVec 32).extractLsb' 2 10) 8#32 := by
    have h0i : (0x0f90#32 : BitVec 32) + (0 : Int64).toBitVec.setWidth 32 = 0x0f90#32 := by decide
    have h8i : (0#32 : BitVec 32) + (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    rw [hs21, hm21]
    dsimp only
    rw [h0i, h8i]
    exact ⟨by decide, rfl, by decide, by decide, rfl⟩
  have hZero := c2InitZeroLoop_exec 7 s21 m21 0x0f94#32 (by omega) (by omega)
    ⟨by decide, by decide, by decide⟩ hld21 hnt21 hnp21 hs21V.1 hs21V.2.2.1 hs21V.2.2.2.1
  refine hZero.bind fun s22 m22 ⟨hrdZ7, hAg22, hld22, hnt22, hnp22, hpc22, hx2_22⟩ => ?_
  rw [hs21V.2.1] at hx2_22
  rcases s22 with ⟨pc22,
    ⟨r1d, r2d, r3d, r4d, r5d, r6d, r7d, r8d, r9d, r10d, r11d, r12d, r13d, r14d, r15d⟩,
    r26d, r27d, tr22, pwb22⟩
  dsimp only at hnt22 hnp22 hpc22 hx2_22
  subst tr22
  subst pwb22
  subst hpc22
  subst r2d
  let st22 : BioCoreState :=
    ⟨0x05da#32,
      ⟨r1d, 0x0f90#32, r3d, r4d, r5d, r6d, r7d, r8d, r9d, r10d, r11d, r12d, r13d, r14d, r15d⟩,
     r26d, r27d, false, none⟩
  have hJ21 := coreIoExec_of_slBlock 2 0x05da 2 _ st22 m22 [] dec_c2InitJ21
    hld22 rfl rfl rfl (by
      dsimp only [st22, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial⟩)
  dsimp only [st22, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hJ21
  refine hJ21.bind fun s23 m23 ⟨hs23, hm23, hld23, hnt23, hnp23⟩ => ?_
  have hs23V : s23.pc = 0x05de#32 ∧ s23.regs.X2 = 0x0f90#32 ∧
      m23 = m22.writeWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) 21#32 := by
    have h96 : (0x0f90#32 : BitVec 32) + (96 : Int64).toBitVec.setWidth 32 = 0x0ff0#32 := by decide
    have h21 : (0#32 : BitVec 32) + (21 : Int64).toBitVec.setWidth 32 = 21#32 := by decide
    rw [hs23, hm23]
    dsimp only
    rw [h96, h21]
    exact ⟨by decide, rfl, rfl⟩
  have hJMl := coreIoExec_jal 2 0x05de .x0 204 2 0x05e0#32 0x06aa#32 s23 m23
    chk_c2InitJMl (by decide) (by decide) hld23 hnt23 hnp23 hs23V.1
  refine hJMl.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld, hnt', hnp'⟩ => ?_
  subst m
  have hrdD : readWords m23 0x0f90#32 8 = c2InitDWords := by
    have hD0 : m23.readWord ((0x0f90#32 : BitVec 32).extractLsb' 2 10) = 8#32 := by
      rw [hs23V.2.2, WordMem.readWord_writeWord_ne _ (by decide),
        hAg22 _ (Or.inl (by decide)), hs21V.2.2.2.2, WordMem.readWord_writeWord_same]
    have hD7 : readWords m23 0x0f94#32 7 = List.replicate 7 0#32 := by
      rw [hs23V.2.2, readWords_writeWord_out_c2d _ _ _ _ _ (fun k hk heq => by
        have h1 := congrArg BitVec.toNat heq
        have h2 :=
          bv32_add_const_c2d (a := 0x0f94#32) (k := 4 * k) (by show 0x0f94 + 4 * k < 2 ^ 32; omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega), hrdZ7]
    show m23.readWord ((0x0f90#32 : BitVec 32).extractLsb' 2 10) :: readWords m23
      (0x0f90#32 + 4#32) 7 = _
    rw [hD0, show (0x0f90#32 : BitVec 32) + 4#32 = 0x0f94#32 by decide, hD7]
    rfl
  have hrdT' : readWords m23 0x0fb0#32 8 = feMulWords xInit yInit := by
    rw [← hrdT]
    exact readWords_agree_frame_c2d m20 m23 0x0fb0#32 8 (by decide) fun k hk => by
      have h2 :=
        bv32_add_const_c2d (a := 0x0fb0#32) (k := 4 * k) (by show 0x0fb0 + 4 * k < 2 ^ 32; omega)
      rw [hs23V.2.2, WordMem.readWord_writeWord_ne _ (fun heq => by
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          h2] at h1; omega),
        hAg22 _ (Or.inr (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            h2]; omega)),
        hs21V.2.2.2.2, WordMem.readWord_writeWord_ne _ (fun heq => by
          have h1 := congrArg BitVec.toNat heq
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            h2] at h1; omega)]
  have hJFin : m23.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = 21#32 := by
    rw [hs23V.2.2, WordMem.readWord_writeWord_same]
  have hCmdFin : m23.readWord ((0x0ff8#32 : BitVec 32).extractLsb' 2 10) = cmdLo21 := by
    rw [hs23V.2.2, WordMem.readWord_writeWord_ne _ (by decide),
      hAg22 _ (Or.inr (by decide)), hs21V.2.2.2.2, WordMem.readWord_writeWord_ne _ (by decide),
        hCmd20]
  exact ⟨hrdD, hrdT', hJFin, hCmdFin, hld, hnt', hnp', by rw [hs], by rw [hs]; exact hs23V.2.1⟩

private theorem c2IterStep_zNext_len (z0 : List (BitVec 32)) (inp : C2IterInputs)
    (hV : inp.Valid) : (c2IterStep z0 inp).zNext.length = 8 := by
  rcases hV with ⟨_, _, _, hCmdHi, hCmdLo, ht1L, hz1L, hhHL, heHL⟩
  dsimp only [c2IterStep, c2MaddLoStep]
  have hT1L := c2TblWords_length inp.cmdHi hCmdHi
  have hT2L' := c2TblWords_length inp.cmdLo hCmdLo
  generalize c2TblWords inp.cmdHi = tblHi at hT1L ⊢
  generalize c2TblWords inp.cmdLo = tblLo at hT2L' ⊢
  have hChL := (feMulWords_spec inp.t1 tblHi ht1L hT1L).1
  have hDhL := (feDbl8Words_spec inp.z1 hz1L).1
  have hZ2hL :=
    (feMulWords_spec _ _ (pfSub8Words_spec _ _ hDhL hChL).1 (pfAdd8Words_spec _ _ hDhL hChL).1).1
  have hDlL := (feDbl8Words_spec _ hZ2hL).1
  have hT2L := (feMulWords_spec inp.eH inp.hH heHL hhHL).1
  have hClL := (feMulWords_spec _ tblLo hT2L hT2L').1
  exact (feMulWords_spec _ _ (pfSub8Words_spec _ _ hDlL hClL).1
    (pfAdd8Words_spec _ _ hDlL hClL).1).1

private theorem c2_loop_run_exec (n : Nat) :
    ∀ (iters : List C2IterInputs) (z0 : List (BitVec 32)) (st : BioCoreState) (im : Imem),
      1 ≤ n → n ≤ 21 → iters.length = n → z0.length = 8 →
      (∀ inp ∈ iters, inp.Valid) →
      readWords im 0x0f90#32 8 = z0 →
      im.readWord ((0x0ff0#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 32 (n - 1) →
      coreImemLoaded 2 im → st.trapped = false → st.pendingWb = none →
      st.pc = 0x05e0#32 → st.regs.X2 = 0x0f90#32 →
      CoreIoExec (activeCoreId 2) (c2LoopRun z0 iters).1
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          (c2LoopRun z0 iters).2.length = 8 ∧ readWords m 0x0f90#32 8 = (c2LoopRun z0 iters).2 ∧
          coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x06ca#32 ∧ s.regs.X2 = 0x0f90#32) := by
  induction n with
  | zero =>
    intro _ _ _ _ hge
    omega
  | succ k ih =>
    intro iters z0 st im _ hle hiLen hzLen hAllV hrdZ hrdJ hld hnt hnp hpc hx2
    cases iters with
    | nil => simp at hiLen
    | cons inp rest =>
    have hV : inp.Valid := hAllV inp (List.mem_cons_self ..)
    have hIt := c2_loop_iter_exec st im z0 inp k hzLen hV (by omega) hrdZ
      (by simpa using hrdJ) hld hnt hnp hpc hx2
    have hzNextLen : (c2IterStep z0 inp).zNext.length = 8 := c2IterStep_zNext_len z0 inp hV
    cases k with
    | zero =>
      cases rest with
      | cons _ _ => simp at hiLen
      | nil =>
      dsimp only [c2LoopRun]
      rw [List.append_nil]
      refine hIt.conseq (fun _ _ h => h) fun s m ⟨hrdZ', _, hld', hnt', hnp', hpc', hx2'⟩ => ?_
      exact ⟨hzNextLen, hrdZ', hld', hnt', hnp', by simpa using hpc', hx2'⟩
    | succ k' =>
      dsimp only [c2LoopRun]
      refine hIt.bind fun s1 m1 ⟨hrdZ1, hrdJ1, hld1, hnt1, hnp1, hpc1, hx2_1⟩ => ?_
      exact ih rest (c2IterStep z0 inp).zNext s1 m1 (by omega) (by omega)
        (by simpa using hiLen) hzNextLen (fun x hx => hAllV x (List.mem_cons_of_mem _ hx))
        hrdZ1 (by simpa using hrdJ1) hld1 hnt1 hnp1 (by simpa using hpc1) hx2_1

/-- **Full Core 2 Phase 1–4 Prep `CoreIoExec` Theorem (`0x0000` -> `0x070c`):**
Runs Core 2 from reset (`pc = 0`) through `j = 21` init, `j = 21` `.Lc2_madd_lo`, all 21 iterations
of `.Lc2_loop` (`j = 20..0`), and Phase 4 Z-fold + `const_inv2_590` push (`0x06ca..0x070c`),
leaving `(a0, a1, a2, t2) = (-1, -19, Zf[0], 20)` ready for the 20-round SafeGCD loop. -/
theorem c2_comb_to_phase4_exec (st : BioCoreState) (im : Imem)
    (cmdLo21 : BitVec 32) (xInit yInit : List (BitVec 32)) (iters : List C2IterInputs)
    (hcmd21 : isC2TblCmd cmdLo21) (hxLen : xInit.length = 8) (hyLen : yInit.length = 8)
    (hItLen : iters.length = 21) (hAllV : ∀ inp ∈ iters, inp.Valid)
    (hload : coreImemLoaded 2 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    let r := c2CombToPhase4 cmdLo21 xInit yInit iters
    CoreIoExec (activeCoreId 2) r.1
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        r.2.length = 8 ∧ readWords m 0x0f90#32 8 = r.2 ∧
        coreImemLoaded 2 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0x070c#32 ∧ s.regs.X2 = 0x0f90#32 ∧
        s.regs.X10 = (-1#32 : BitVec 32) ∧ s.regs.X11 = (-19#32 : BitVec 32) ∧
        s.regs.X12 = r.2.getD 0 0#32 ∧ s.regs.X7 = 20#32) := by
  dsimp only [c2CombToPhase4]
  generalize hml : c2MaddLoStep c2InitDWords (feMulWords xInit yInit) cmdLo21 = ml
  generalize hlr : c2LoopRun ml.1 iters = lr
  rw [List.append_assoc, List.append_assoc]
  have hInit := c2_init_exec st im cmdLo21 xInit yInit hxLen hyLen hload hnt hnp hpc
  refine hInit.bind fun s1 m1 ⟨hrdD, hrdT, hrdJ, hrdCmd, hld1, hnt1, hnp1, hpc1, hx2_1⟩ => ?_
  have hTLen : (feMulWords xInit yInit).length = 8 := (feMulWords_spec xInit yInit hxLen hyLen).1
  have hMl := c2_madd_lo_exec s1 m1 c2InitDWords (feMulWords xInit yInit) cmdLo21 21
    rfl hTLen hcmd21 (by omega) hrdD hrdT hrdJ hrdCmd hld1 hnt1 hnp1 hpc1 hx2_1
  rw [hml] at hMl
  refine hMl.bind fun s2 m2 ⟨hrdZ21, hrdJ20, hld2, hnt2, hnp2, hpc2, hx2_2⟩ => ?_
  have hz21Len : ml.1.length = 8 := by
    have := congrArg List.length hrdZ21
    simpa [readWords_length] using this.symm
  have hLp := c2_loop_run_exec 21 iters ml.1 s2 m2 (by omega) (by omega) hItLen hz21Len hAllV
    hrdZ21 (by simpa using hrdJ20) hld2 hnt2 hnp2 (by simpa using hpc2) hx2_2
  rw [hlr] at hLp
  refine hLp.bind fun s3 m3 ⟨hzFinLen, hrdZFin, hld3, hnt3, hnp3, hpc3, hx2_3⟩ => ?_
  have hP4 := c2_phase4_prep_exec s3 m3 lr.2 hzFinLen hrdZFin hld3 hnt3 hnp3 hpc3 hx2_3
  refine hP4.conseq
    (fun _ _ h => h) fun s m ⟨hrdZf, _, hld, hnt', hnp', hpc', hx2', ha0, ha1, ha2, ht2⟩ =>
    ⟨(c2FoldZWords_spec lr.2 hzFinLen).1, hrdZf, hld, hnt', hnp', hpc', hx2', ha0, ha1, ha2, ht2⟩

/-- Full secret-independence of Core 2's PC trace across Phases 1–4 prep (`0x0000` -> `0x070c`). -/
theorem c2CombToPhase4_pcs_indep (cmd₁ cmd₂ : BitVec 32)
    (x₁ y₁ x₂ y₂ : List (BitVec 32)) (it₁ it₂ : List C2IterInputs)
    (hc1 : isC2TblCmd cmd₁) (hc2 : isC2TblCmd cmd₂)
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hx2 : x₂.length = 8) (hy2 : y₂.length = 8)
    (hl1 : it₁.length = 21) (hl2 : it₂.length = 21)
    (hv1 : ∀ i ∈ it₁, i.Valid) (hv2 : ∀ i ∈ it₂, i.Valid) :
    (c2CombToPhase4 cmd₁ x₁ y₁ it₁).1.map Prod.fst =
    (c2CombToPhase4 cmd₂ x₂ y₂ it₂).1.map Prod.fst := by
  have hPopX : ∀ (a b : List (BitVec 32)), a.length = 8 → b.length = 8 →
      (c2InitPopXTrace a).map Prod.fst = (c2InitPopXTrace b).map Prod.fst := by
    intro a b ha hb
    match a, ha, b, hb with
    | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
  have hPushC : ∀ base fid (a b : List (BitVec 32)), a.length = 8 → b.length = 8 →
      (fifoPushCTrace base fid a).map Prod.fst = (fifoPushCTrace base fid b).map Prod.fst := by
    intro base fid a b ha hb
    match a, ha, b, hb with
    | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
  have hPopC : ∀ base fid (a b : List (BitVec 32)), a.length = 8 → b.length = 8 →
      (fifoPopCTrace base fid a).map Prod.fst = (fifoPopCTrace base fid b).map Prod.fst := by
    intro base fid a b ha hb
    match a, ha, b, hb with
    | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
  have hPush7f : ∀ base fid (a b : List (BitVec 32)), a.length = 8 → b.length = 8 →
      (fifoPush7fCTrace base fid a).map Prod.fst = (fifoPush7fCTrace base fid b).map Prod.fst := by
    intro base fid a b ha hb
    match a, ha, b, hb with
    | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
  have hMulFifo : ∀ (a b : List (BitVec 32)),
      (feMulFifoTrace 2 a).map Prod.fst = (feMulFifoTrace 2 b).map Prod.fst :=
    fun a b => feMulFifoTrace_pcs_indep 2 a b
  have hInit : (c2InitTrace cmd₁ x₁ y₁).map Prod.fst = (c2InitTrace cmd₂ x₂ y₂).map Prod.fst := by
    simp only [c2InitTrace, List.map_append]
    rw [hPopX x₁ x₂ hx1 hx2, hPopC 0x04a0 ⟨3, by decide⟩ y₁ y₂ hy1 hy2,
      hPushC 0x0490 ⟨2, by decide⟩ _ _ (feDbl8Words_spec x₁ hx1).1 (feDbl8Words_spec x₂ hx2).1,
      hPushC 0x04b0 ⟨3, by decide⟩ _ _ (feDbl8Words_spec y₁ hy1).1 (feDbl8Words_spec y₂ hy2).1]
    rfl
  have hMaddLoLen : ∀ d t c, d.length = 8 → t.length = 8 → isC2TblCmd c →
      let ml := c2MaddLoStep d t c
      ml.1.length = 8 ∧ ml.2.1.length = 8 ∧ ml.2.2.length = 8 := by
    intro d t c hd ht hc
    dsimp only [c2MaddLoStep]
    have htl := c2TblWords_length c hc
    generalize c2TblWords c = tbl at htl ⊢
    have hcl := (feMulWords_spec t tbl ht htl).1
    have hfl := (pfSub8Words_spec d _ hd hcl).1
    have hgl := (pfAdd8Words_spec d _ hd hcl).1
    refine ⟨(feMulWords_spec _ _ hfl hgl).1, ?_, ?_⟩ <;> (cases c.msb <;> simpa)
  have hIterPcs : ∀ (z₁ z₂ : List (BitVec 32)) (i₁ i₂ : C2IterInputs),
      z₁.length = 8 → z₂.length = 8 → i₁.Valid → i₂.Valid →
      (c2LoopIterTrace z₁ i₁).map Prod.fst = (c2LoopIterTrace z₂ i₂).map Prod.fst ∧
      (c2IterStep z₁ i₁).zNext.length = 8 ∧ (c2IterStep z₂ i₂).zNext.length = 8 := by
    intro z₁ z₂ i₁ i₂ hz1 hz2 hv1' hv2'
    rcases hv1' with ⟨hx1', hy1', hg1', hch1', hcl1', ht1', hz1', hh1', he1'⟩
    rcases hv2' with ⟨hx2', hy2', hg2', hch2', hcl2', ht2', hz2', hh2', he2'⟩
    have hth1 := c2TblWords_length i₁.cmdHi hch1'
    have hth2 := c2TblWords_length i₂.cmdHi hch2'
    dsimp only [c2LoopIterTrace, c2IterStep]
    generalize c2TblWords i₁.cmdHi = tblHi1 at hth1 ⊢
    generalize c2TblWords i₂.cmdHi = tblHi2 at hth2 ⊢
    have hs1L : (feMulWords (pfAdd8Words i₁.x0 i₁.y0) (pfAdd8Words i₁.x0 i₁.y0)).length = 8 :=
      (feMulWords_spec _ _ (pfAdd8Words_spec _ _ hx1' hy1').1 (pfAdd8Words_spec _ _ hx1' hy1').1).1
    have hs2L : (feMulWords (pfAdd8Words i₂.x0 i₂.y0) (pfAdd8Words i₂.x0 i₂.y0)).length = 8 :=
      (feMulWords_spec _ _ (pfAdd8Words_spec _ _ hx2' hy2').1 (pfAdd8Words_spec _ _ hx2' hy2').1).1
    have hf'1L : (pfDblAdd8Words (feMulWords z₁ z₁) i₁.g').length = 8 :=
      (pfDblAdd8Words_spec _ _ (feMulWords_spec _ _ hz1 hz1).1 hg1').1
    have hf'2L : (pfDblAdd8Words (feMulWords z₂ z₂) i₂.g').length = 8 :=
      (pfDblAdd8Words_spec _ _ (feMulWords_spec _ _ hz2 hz2).1 hg2').1
    have hch1L := (feMulWords_spec _ _ ht1' hth1).1
    have hch2L := (feMulWords_spec _ _ ht2' hth2).1
    have hdh1L := (feDbl8Words_spec _ hz1').1
    have hdh2L := (feDbl8Words_spec _ hz2').1
    have hfH1L : (if i₁.cmdHi.msb then pfAdd8Words (feDbl8Words i₁.z1) (feMulWords i₁.t1 tblHi1)
        else pfSub8Words (feDbl8Words i₁.z1) (feMulWords i₁.t1 tblHi1)).length = 8 := by
      cases i₁.cmdHi.msb <;> simp [(pfSub8Words_spec _ _ hdh1L hch1L).1,
        (pfAdd8Words_spec _ _ hdh1L hch1L).1]
    have hgH1L : (if i₁.cmdHi.msb then pfSub8Words (feDbl8Words i₁.z1) (feMulWords i₁.t1 tblHi1)
        else pfAdd8Words (feDbl8Words i₁.z1) (feMulWords i₁.t1 tblHi1)).length = 8 := by
      cases i₁.cmdHi.msb <;> simp [(pfSub8Words_spec _ _ hdh1L hch1L).1,
        (pfAdd8Words_spec _ _ hdh1L hch1L).1]
    have hfH2L : (if i₂.cmdHi.msb then pfAdd8Words (feDbl8Words i₂.z1) (feMulWords i₂.t1 tblHi2)
        else pfSub8Words (feDbl8Words i₂.z1) (feMulWords i₂.t1 tblHi2)).length = 8 := by
      cases i₂.cmdHi.msb <;> simp [(pfSub8Words_spec _ _ hdh2L hch2L).1,
        (pfAdd8Words_spec _ _ hdh2L hch2L).1]
    have hgH2L : (if i₂.cmdHi.msb then pfSub8Words (feDbl8Words i₂.z1) (feMulWords i₂.t1 tblHi2)
        else pfAdd8Words (feDbl8Words i₂.z1) (feMulWords i₂.t1 tblHi2)).length = 8 := by
      cases i₂.cmdHi.msb <;> simp [(pfSub8Words_spec _ _ hdh2L hch2L).1,
        (pfAdd8Words_spec _ _ hdh2L hch2L).1]
    have hml1 := hMaddLoLen _ _ i₁.cmdLo
      (feDbl8Words_spec _
        (feMulWords_spec _ _ (pfSub8Words_spec _ _ hdh1L hch1L).1
          (pfAdd8Words_spec _ _ hdh1L hch1L).1).1).1
      (feMulWords_spec _ _ he1' hh1').1 hcl1'
    have hml2 := hMaddLoLen _ _ i₂.cmdLo
      (feDbl8Words_spec _
        (feMulWords_spec _ _ (pfSub8Words_spec _ _ hdh2L hch2L).1
          (pfAdd8Words_spec _ _ hdh2L hch2L).1).1).1
      (feMulWords_spec _ _ he2' hh2').1 hcl2'
    refine ⟨?_, hml1.1, hml2.1⟩
    simp only [c2LoopW0W2Trace, c2LoopW3W6Trace, List.map_append]
    rw [c2W0AddTrace_pcs_indep _ _ _ _ hx1' hy1' hx2' hy2',
      hPush7f 0x0486 ⟨2, by decide⟩ _ _ hs1L hs2L,
      c2W1W2DblAddTrace_pcs_indep _ _ _ _ hg1' hf'1L hg2' hf'2L,
      hMulFifo i₁.t1 i₂.t1, feDblFifoTrace_pcs_indep _ _ hz1' hz2',
      c2MaddFgTrace_pcs_indep _ _ _ _ hfH1L hgH1L hfH2L hgH2L,
      hPopC 0x04a0 ⟨3, by decide⟩ _ _ hh1' hh2', hMulFifo i₁.eH i₂.eH,
      c2MaddLoTrace_pcs_indep _ _ _ _ hml1.2.1 hml1.2.2 hml2.2.1 hml2.2.2]
    rfl
  have hLoopPcs : ∀ (n : Nat) (l₁ l₂ : List C2IterInputs) (z₁ z₂ : List (BitVec 32)),
      l₁.length = n → l₂.length = n → z₁.length = 8 → z₂.length = 8 →
      (∀ i ∈ l₁, i.Valid) → (∀ i ∈ l₂, i.Valid) →
      (c2LoopRun z₁ l₁).1.map Prod.fst = (c2LoopRun z₂ l₂).1.map Prod.fst ∧
      (c2LoopRun z₁ l₁).2.length = 8 ∧ (c2LoopRun z₂ l₂).2.length = 8 := by
    intro n
    induction n with
    | zero =>
      intro l₁ l₂ z₁ z₂ h1 h2 hz1 hz2 _ _
      cases l₁ <;> cases l₂ <;> simp_all [c2LoopRun]
    | succ k ih =>
      intro l₁ l₂ z₁ z₂ h1 h2 hz1 hz2 hv1' hv2'
      cases l₁ with | nil => simp at h1 | cons a₁ r₁ =>
      cases l₂ with | nil => simp at h2 | cons a₂ r₂ =>
      obtain ⟨hIp, hz1', hz2'⟩ := hIterPcs z₁ z₂ a₁ a₂ hz1 hz2
        (hv1' _ (List.mem_cons_self ..)) (hv2' _ (List.mem_cons_self ..))
      obtain ⟨hRp, hzf1, hzf2⟩ := ih r₁ r₂ _ _ (by simpa using h1) (by simpa using h2) hz1' hz2'
        (fun x hx => hv1' x (List.mem_cons_of_mem _ hx))
          (fun x hx => hv2' x (List.mem_cons_of_mem _ hx))
      dsimp only [c2LoopRun]
      refine ⟨by rw [List.map_append, List.map_append, hIp, hRp], hzf1, hzf2⟩
  have hM1 :=
    hMaddLoLen c2InitDWords (feMulWords x₁ y₁) cmd₁ rfl (feMulWords_spec _ _ hx1 hy1).1 hc1
  have hM2 :=
    hMaddLoLen c2InitDWords (feMulWords x₂ y₂) cmd₂ rfl (feMulWords_spec _ _ hx2 hy2).1 hc2
  dsimp only [c2CombToPhase4]
  generalize c2MaddLoStep c2InitDWords (feMulWords x₁ y₁) cmd₁ = ml1 at hM1 ⊢
  generalize c2MaddLoStep c2InitDWords (feMulWords x₂ y₂) cmd₂ = ml2 at hM2 ⊢
  obtain ⟨hLp, hzf1, hzf2⟩ := hLoopPcs 21 it₁ it₂ ml1.1 ml2.1 hl1 hl2 hM1.1 hM2.1 hv1 hv2
  generalize c2LoopRun ml1.1 it₁ = lr1 at hLp hzf1 ⊢
  generalize c2LoopRun ml2.1 it₂ = lr2 at hLp hzf2 ⊢
  simp only [List.map_append]
  rw [hInit, c2MaddLoTrace_pcs_indep _ _ _ _ hM1.2.1 hM1.2.2 hM2.2.1 hM2.2.2, hLp,
    c2Phase4PrepTrace_pcs_indep _ _ (c2FoldZWords_spec _ hzf1).1 (c2FoldZWords_spec _ hzf2).1]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
