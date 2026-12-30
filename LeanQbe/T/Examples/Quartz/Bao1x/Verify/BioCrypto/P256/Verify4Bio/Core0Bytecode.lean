/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Subrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.CurveMath

/-!
# Core 0 Phase-0 Helpers & 8-Slot Bytecode VM (`P256.Verify4Bio.Core0Bytecode`)

Exact `CoreIoExec 0` verification of:
1. `c0_pop8_x16_x13` (`0x8b0` from existential `x13`),
2. `c0_p0_mul` (`0x942`) & `c0_p0_sqr` (`0x940`),
3. `c0_fetch_const` (`0x94c`), `c0_st_ovl` (`0x964`), `c0_ld_ovl` (`0x96c`),
4. `c0_run_bc` (`0x984..0x9e6`) proving exact algebraic refinement to `evalBcProg` in
   `CurveMath.lean` (`c0BcOncurve`, `c0BcDblu`, `c0BcZaddu`, `c0BcBwdNorm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Pure Communication Specs & Bytecode Model -/

def c0RelI64 (tgt pc : Nat) : Int64 := Int64.ofNat tgt - Int64.ofNat pc

noncomputable def c0MulMasterComm (as bs : L32) : List BioIoOp :=
  (as.drop 3 ++ bs).map (.fifoPush 0) ++
  [.evWait 0x80#32, .evClr 0x80#24] ++
  (slaveProdWords (as.drop 3) bs).map (.fifoPop 0) ++
  [.evSet 0x40#24]

noncomputable def c0P0MulComm (as bs : L32) : List BioIoOp :=
  [.fifoPush 0 1#32] ++ c0MulMasterComm as bs

noncomputable def c0FetchComm (opWord idWord : W32) (ws : L32) : List BioIoOp :=
  [.fifoPush 0 opWord, .fifoPush 0 idWord, .evWait 0x80#32, .evClr 0x80#24] ++
  ws.map (.fifoPop 0) ++ [.evSet 0x40#24]

noncomputable def c0StOvlComm (slot : W32) (ws : L32) : List BioIoOp :=
  [.fifoPush 0 5#32, .fifoPush 0 slot] ++ ws.map (.fifoPush 0)

abbrev C0Slots := Fin 8 → L32

def C0Slots.valid (s : C0Slots) : Prop :=
  ∀ i : Fin 8, (s i).length = 8 ∧ words32Nat (s i) < p256

def C0Slots.validMask (m : Fin 8 → Bool) (s : C0Slots) : Prop :=
  ∀ i : Fin 8, m i = true → (s i).length = 8 ∧ words32Nat (s i) < p256

def c0BcMaskOk : List (BitVec 16) → (Fin 8 → Bool) → Bool
  | [], _ => true
  | hw :: rest, m =>
    let op := (hw.toNat / 4096) % 16
    if op = 15 then true
    else
      let d : Fin 8 := ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩
      let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩
      let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩
      let ok1 := if op = 1 then m s1 else m s1 && m s2
      ok1 && c0BcMaskOk rest (fun i => if i = d then true else m i)

def c0BcMaskOut : List (BitVec 16) → (Fin 8 → Bool) → (Fin 8 → Bool)
  | [], m => m
  | hw :: rest, m =>
    let op := (hw.toNat / 4096) % 16
    if op = 15 then m
    else
      let d : Fin 8 := ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩
      c0BcMaskOut rest (fun i => if i = d then true else m i)

theorem c0BcMaskOk_all_true (prog : List (BitVec 16)) :
    c0BcMaskOk prog (fun _ => true) = true := by
  induction prog with
  | nil => rfl
  | cons hw rest ih =>
    unfold c0BcMaskOk
    dsimp only
    split
    · rfl
    · simp only [Bool.and_true, ite_self, Bool.true_and]
      exact ih

def C0Slots.inMem (im : Imem) (s : C0Slots) : Prop :=
  ∀ i : Fin 8, readWords im (c0Slot i.val) 8 = s i

def setC0Slot (s : C0Slots) (d : Fin 8) (ws : L32) : C0Slots :=
  fun i => if i = d then ws else s i

noncomputable def c0BcInstrSpec (s : C0Slots) (hw : BitVec 16) :
    Option (List BioIoOp × C0Slots) :=
  let op := (hw.toNat / 4096) % 16
  if op = 15 then none
  else
    let d : Fin 8 := ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩
    let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩
    let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩
    if op = 0 then
      let out := natToWords32 8 (montMul (words32Nat (s s1)) (words32Nat (s s2)))
      some (c0P0MulComm (s s1) (s s2), setC0Slot s d out)
    else if op = 1 then
      let out := natToWords32 8 (montMul (words32Nat (s s1)) (words32Nat (s s1)))
      some (c0P0MulComm (s s1) (s s1), setC0Slot s d out)
    else if op = 2 then
      let out := natToWords32 8 (fpAdd (words32Nat (s s1)) (words32Nat (s s2)))
      some ([], setC0Slot s d out)
    else
      let out := natToWords32 8 (fpSub (words32Nat (s s1)) (words32Nat (s s2)))
      some ([], setC0Slot s d out)

noncomputable def c0BcProgSpec : List (BitVec 16) → C0Slots → List BioIoOp × C0Slots
  | [], s => ([], s)
  | hw :: rest, s =>
    match c0BcInstrSpec s hw with
    | none => ([], s)
    | some (comm1, s') =>
      let (comm2, sEnd) := c0BcProgSpec rest s'
      (comm1 ++ comm2, sEnd)

noncomputable def c0SlotsToFp (s : C0Slots) : BcSlots :=
  fun i => toFp (fromMont (words32Nat (s i)))

private theorem words32Nat_natToWords32_p256 {x : Nat} (hx : x < p256) :
    words32Nat (natToWords32 8 x) = x := by
  rw [words32Nat_natToWords32]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))

private theorem c0_setSReg_x13_comm (c : CSt) (r : Reg) (v1 v2 : W32) (hr : r ≠ .x13) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  cases c; cases r <;> try exact absurd rfl hr
  all_goals rfl

theorem c0BcInstrSpec_valid {s : C0Slots} (hv : s.valid) (hw : BitVec 16)
    {comm : List BioIoOp} {s' : C0Slots} (h : c0BcInstrSpec s hw = some (comm, s')) :
    s'.valid := by
  dsimp only [c0BcInstrSpec] at h
  by_cases h15 : (hw.toNat / 4096) % 16 = 15
  · rw [ite_eq_left h15] at h
    cases h
  · rw [ite_eq_right h15] at h
    have hupd : ∀ (d : Fin 8) (x : Nat), x < p256 →
        (setC0Slot s d (natToWords32 8 x)).valid := fun d x hx i => by
      dsimp only [setC0Slot]
      by_cases hi : i = d
      · rw [ite_eq_left hi]
        exact ⟨natToWords32_length ..,
          by
            rw [words32Nat_natToWords32_p256 hx]
            exact hx⟩
      · rw [ite_eq_right hi]
        exact hv i
    by_cases h0 : (hw.toNat / 4096) % 16 = 0
    · rw [ite_eq_left h0] at h
      cases h
      exact hupd _ _ (montMul_lt ..)
    · rw [ite_eq_right h0] at h
      by_cases h1 : (hw.toNat / 4096) % 16 = 1
      · rw [ite_eq_left h1] at h
        cases h
        exact hupd _ _ (montMul_lt ..)
      · rw [ite_eq_right h1] at h
        by_cases h2 : (hw.toNat / 4096) % 16 = 2
        · rw [ite_eq_left h2] at h
          cases h
          exact hupd _ _ (fpAdd_lt ..)
        · rw [ite_eq_right h2] at h
          cases h
          exact hupd _ _ (fpSub_lt ..)

private theorem toFp_fromMont_montMul (a b : Nat) :
    toFp (fromMont (montMul a b)) = toFp (fromMont a) * toFp (fromMont b) := by
  apply Fin.ext
  change fromMont (montMul a b) % p256 = (fromMont a % p256 * (fromMont b % p256)) % p256
  unfold fromMont montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul
  simp only [Nat.mod_mod]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
  refine congrArg (· % p256) ?_
  rw [Nat.mul_assoc a b p256RInv, Nat.mul_comm b p256RInv, ← Nat.mul_assoc a p256RInv b,
    Nat.mul_assoc (a * p256RInv) b p256RInv, Nat.mul_comm p256RInv b]

private theorem toFp_fromMont_fpAdd (a b : Nat) :
    toFp (fromMont (fpAdd a b)) = toFp (fromMont a) + toFp (fromMont b) := by
  apply Fin.ext
  change fromMont (fpAdd a b) % p256 = (fromMont a % p256 + fromMont b % p256) % p256
  unfold fromMont fpAdd
  simp only [Nat.mod_mod]
  rw [Nat.mod_mul_mod, ← Nat.add_mod, Nat.add_mul]

private theorem toFp_fromMont_fpSub (a b : Nat) :
    toFp (fromMont (fpSub a b)) = toFp (fromMont a) - toFp (fromMont b) := by
  have h : toFp (fromMont (fpSub a b)) + toFp (fromMont b) = toFp (fromMont a) := by
    rw [← toFp_fromMont_fpAdd]
    apply Fin.ext
    change fromMont (fpAdd (fpSub a b) b) % p256 = fromMont a % p256
    unfold fromMont fpAdd fpSub
    simp only [Nat.mod_mod]
    have hadd : ((a % p256 + (p256 - b % p256)) % p256 + b) % p256 = a % p256 := by
      have hbm : b % p256 < p256 := Nat.mod_lt b (by decide)
      rw [Nat.mod_add_mod]
      have hdm : b / p256 * p256 + b % p256 = b := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod b p256
      have heq : a % p256 + (p256 - b % p256) + b = a % p256 + (b / p256 + 1) * p256 := by
        rw [Nat.add_mul, Nat.one_mul]
        lia
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [Nat.mul_mod, hadd, ← Nat.mul_mod, Nat.mod_mul_mod]
  grobner

theorem c0BcProgSpec_toFp (prog : List (BitVec 16)) (s : C0Slots) (hv : s.valid) :
    (c0BcProgSpec prog s).2.valid ∧
    c0SlotsToFp (c0BcProgSpec prog s).2 = evalBcProg prog (c0SlotsToFp s) := by
  induction prog generalizing s with
  | nil => exact ⟨hv, rfl⟩
  | cons hw rest ih =>
    unfold c0BcProgSpec evalBcProg
    have hstep : match c0BcInstrSpec s hw, evalBcInstr (c0SlotsToFp s) hw with
        | none, none => True
        | some (_, s'), some f' => s'.valid ∧ c0SlotsToFp s' = f'
        | _, _ => False := by
      dsimp only [c0BcInstrSpec, evalBcInstr]
      by_cases h15 : (hw.toNat / 4096) % 16 = 15
      · rw [ite_eq_left h15, ite_eq_left h15]
        trivial
      · rw [ite_eq_right h15, ite_eq_right h15]
        have hstepV : ∀ (d : Fin 8) (x : Nat), x < p256 →
            (setC0Slot s d (natToWords32 8 x)).valid ∧
            c0SlotsToFp (setC0Slot s d (natToWords32 8 x)) =
              setBcSlot (c0SlotsToFp s) d (toFp (fromMont x)) := fun d x hx => by
          refine ⟨fun i => ?_, funext fun i => ?_⟩
          · dsimp only [setC0Slot]
            by_cases hi : i = d
            · rw [ite_eq_left hi]
              exact ⟨natToWords32_length ..,
                by
                  rw [words32Nat_natToWords32_p256 hx]
                  exact hx⟩
            · rw [ite_eq_right hi]
              exact hv i
          · dsimp only [c0SlotsToFp, setC0Slot, setBcSlot]
            by_cases hi : i = d
            · rw [ite_eq_left hi, ite_eq_left hi, words32Nat_natToWords32_p256 hx]
            · rw [ite_eq_right hi, ite_eq_right hi]
        by_cases h0 : (hw.toNat / 4096) % 16 = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
          obtain ⟨hv', hfp⟩ := hstepV _ _ (montMul_lt _ _)
          refine ⟨hv', hfp.trans (congrArg (setBcSlot (c0SlotsToFp s) _) ?_)⟩
          rw [toFp_fromMont_montMul]
          rfl
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases h1 : (hw.toNat / 4096) % 16 = 1
          · rw [ite_eq_left h1, ite_eq_left h1]
            obtain ⟨hv', hfp⟩ := hstepV _ _ (montMul_lt _ _)
            refine ⟨hv', hfp.trans (congrArg (setBcSlot (c0SlotsToFp s) _) ?_)⟩
            rw [toFp_fromMont_montMul]
            rfl
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : (hw.toNat / 4096) % 16 = 2
            · rw [ite_eq_left h2, ite_eq_left h2]
              obtain ⟨hv', hfp⟩ := hstepV _ _ (fpAdd_lt _ _)
              refine ⟨hv', hfp.trans (congrArg (setBcSlot (c0SlotsToFp s) _) ?_)⟩
              rw [toFp_fromMont_fpAdd]
              rfl
            · rw [ite_eq_right h2, ite_eq_right h2]
              obtain ⟨hv', hfp⟩ := hstepV _ _ (fpSub_lt _ _)
              refine ⟨hv', hfp.trans (congrArg (setBcSlot (c0SlotsToFp s) _) ?_)⟩
              rw [toFp_fromMont_fpSub]
              rfl
    cases hc : c0BcInstrSpec s hw <;> cases he : evalBcInstr (c0SlotsToFp s) hw
    · exact ⟨hv, rfl⟩
    · rw [hc, he] at hstep
      exact False.elim hstep
    · rw [hc, he] at hstep
      exact False.elim hstep
    · rw [hc, he] at hstep
      dsimp only
      obtain ⟨hv2, hfp2⟩ := ih _ hstep.1
      rw [hstep.2] at hfp2
      exact ⟨hv2, hfp2⟩

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }
private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private theorem eval_cons {pc sz op rest c c1 im im1 pops pops1 io cF imF popsF trF}
    (he : execMegaMini op sz c im pops = (c1, im1, pops1, io))
    (h : evalMegaBlock rest c1 im1 pops1 = (cF, imF, popsF, trF)) :
    evalMegaBlock ((pc, op, sz) :: rest) c im pops = (cF, imF, popsF, (w32 pc, io) :: trF) := by
  unfold evalMegaBlock
  rw [he]
  dsimp only
  rw [h]
private theorem pre_lw_val {pc sz rd base ofs ofs32 rest c im pops bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs hv
  unfold stepC at hrest
  exact ⟨hloc, hrest⟩
private theorem pre_lw {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_lhu {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalHalfAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .lhu rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest ((imemReadHalf im (getSReg c base + ofs.toBitVec.setWidth 32)).zeroExtend 32)
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_sw {pc sz rs2 base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 0 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 0 rest (stepPc c sz) im' pops) :
    MegaBlockPre 0 ((pc, .sw rs2 base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    (getSReg c rs2))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private theorem pre_addi {pc sz rd rs1 imm rest c im pops v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hrest : MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_swFifo {pc sz fid base ofs ofs32 rest c im v pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 0 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 0 rest (stepPc c sz) im' pops) :
    MegaBlockPre 0 ((pc, .swFifo fid base ofs, sz) :: rest) c im (v :: pops) := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10) v)
  unfold stepPc at h
  exact ⟨⟨List.cons_ne_nil _ _, hstk⟩, h⟩
private theorem evT_swFifo {pc sz fid base ofs ofs32 rest c im imF v pops cF trF bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : evalMegaBlock rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .swFifo fid base ofs, sz) :: rest) c im (v :: pops) =
      (cF, imF, [], (w32 pc, .fifoPop fid v) :: trF) := by
  subst hb hofs
  unfold stepPc at hr
  exact eval_cons rfl hr
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem) (pops : L32)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_nop {pc sz rest c im imF pops cm P}
    (hr : EvBlk rest (stepPc c sz) im imF pops cm P) :
    EvBlk ((pc, .nop, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_andi {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 &&& imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .andi rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_slli {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 <<< imm.toBitVec.toNat = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_srli {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1.ushiftRight imm.toBitVec.toNat = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .srli rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_add {pc sz rd rs1 rs2 rest c im imF pops cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 h2 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_lhu {pc sz rd base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : (imemReadHalf im (bv + ofs32)).zeroExtend 32 = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .lhu rd base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : EvBlk rest (stepPc c sz) (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF pops cm P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hv hofs
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_push {pc sz fid rs rest c im imF pops cm P v}
    (h1 : getSReg c rs = v) (hr : EvBlk rest (stepPc c sz) im imF pops cm P) :
    EvBlk ((pc, .fifoPush fid rs, sz) :: rest) c im imF pops (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem run_blk {n pc ops c im pops imF cm P}
    (hcert : decodeMegaBlock 0 pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded 0 im)
    (hpre : MegaBlockPre 0 ops c im pops) (hev : EvBlk ops c im imF pops cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 0 trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded 0 im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 0 n pc ops hcert c im pops hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im pops
  have htrF := (evalMegaBlock_trapped ops c im pops).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im pops).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 0 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 0 tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec 0 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _)

/-! ## 2. `c0_pop8_x16_x13_exec`, `c0_p0_mul`/`sqr`, `c0_fetch_const`, `c0_st_ovl`, `c0_ld_ovl` -/

private theorem cert_c0Pop16A_b :
    decodeMegaBlock 0 0x8b0 4 = some (pop8UnrollAOps 0x8b0 0) := by decide
private theorem cert_c0Pop16B_b :
    decodeMegaBlock 0 0x8c0 4 = some (pop8UnrollBOps 0x8b0 0) := by decide
private theorem cert_c0Pop16Ret_b : checkJalrAt 0 0x8d0 .x1 = true := by decide

private noncomputable def c0Pop16Tr (w0 w1 w2 w3 w4 w5 w6 w7 : W32) : IoTr :=
  [(0x8b0#32, .fifoPop 0 w0), (0x8b4#32, .fifoPop 0 w1),
   (0x8b8#32, .fifoPop 0 w2), (0x8bc#32, .fifoPop 0 w3),
   (0x8c0#32, .fifoPop 0 w4), (0x8c4#32, .fifoPop 0 w5),
   (0x8c8#32, .fifoPop 0 w6), (0x8cc#32, .fifoPop 0 w7),
   (0x8d0#32, .pure)]

theorem c0_pop8_x16_x13_exec (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x8b0#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 0) ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧ ∀ reg, getSReg c1 reg = getSReg c0 reg := by
  rcases hwsEq : ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hwsEq] at hwsLen)
  have hstk : ∀ o : Nat, o % 4 = 0 → o < 32 → isMegaStackWordAddr 0 (dstPtr + w32 o) :=
    fun o h4 hlt => addr_off_stack 0 dstPtr o hdLo (by lia) hd4 h4
  let imA := (((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) w0).writeWord
    ((dstPtr + 4#32).extractLsb' 2 10) w1).writeWord
    ((dstPtr + 8#32).extractLsb' 2 10) w2).writeWord ((dstPtr + 12#32).extractLsb' 2 10) w3
  let im1 := (((imA.writeWord ((dstPtr + 16#32).extractLsb' 2 10) w4).writeWord
    ((dstPtr + 20#32).extractLsb' 2 10) w5).writeWord
    ((dstPtr + 24#32).extractLsb' 2 10) w6).writeWord ((dstPtr + 28#32).extractLsb' 2 10) w7
  have hldA : MegaImemLoaded 0 imA :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld
        (hstk 0 (by decide) (by decide))) (hstk 4 (by decide) (by decide)))
      (hstk 8 (by decide) (by decide))) (hstk 12 (by decide) (by decide))
  have hld1 : MegaImemLoaded 0 im1 :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldA
        (hstk 16 (by decide) (by decide))) (hstk 20 (by decide) (by decide)))
      (hstk 24 (by decide) (by decide))) (hstk 28 (by decide) (by decide))
  obtain ⟨hrd1, hag1⟩ := readWords_write8 im0 dstPtr w0 w1 w2 w3 w4 w5 w6 w7 hd4 hdHi
  let c1 := { c0 with pc := ra }
  have hex : CoreIoExec 0 (c0Pop16Tr w0 w1 w2 w3 w4 w5 w6 w7)
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) := by
    apply CoreIoExec.elim_x13
    intro v
    let cv := setSReg c0 .x13 v
    have hpcv : cv.pc = 0x8b0#32 := (setSReg_pc ..).trans hpc
    have hntv : cv.trapped = false := (setSReg_trapped ..).trans hnt
    have hnpv : cv.pendingWb = none := (setSReg_pendingWb ..).trans hnp
    have h10v : getSReg cv .x10 = dstPtr := (getSReg_setSReg_ne c0 (by decide) v).trans h10
    have hrav : getSReg cv .x1 = ra := (getSReg_setSReg_ne c0 (by decide) v).trans hra
    have hpA : MegaBlockPre 0 (pop8UnrollAOps 0x8b0 0) cv im0 [w0, w1, w2, w3] :=
      pre_swFifo h10v (i64w 0 0#32) (hstk 0 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg; exact h10v) (i64w 4 4#32) (hstk 4 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg; exact h10v) (i64w 8 8#32) (hstk 8 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg; exact h10v) (i64w 12 12#32) (hstk 12 (by decide) (by decide)) fun _ =>
        trivial
    let cvA := stepPc (stepPc (stepPc (stepPc cv 4) 4) 4) 4
    have hevA : evalMegaBlock (pop8UnrollAOps 0x8b0 0) cv im0 [w0, w1, w2, w3] =
        (cvA, imA, [],
         [(0x8b0#32, .fifoPop 0 w0), (0x8b4#32, .fifoPop 0 w1),
          (0x8b8#32, .fifoPop 0 w2), (0x8bc#32, .fifoPop 0 w3)]) :=
      evT_swFifo h10v (i64w 0 0#32) <| evT_swFifo (by sreg; exact h10v) (i64w 4 4#32) <|
      evT_swFifo (by sreg; exact h10v) (i64w 8 8#32) <|
      evT_swFifo (by sreg; exact h10v) (i64w 12 12#32) rfl
    have hrunA := coreIoExec_of_megaBlock 0 4 0x8b0 (pop8UnrollAOps 0x8b0 0) cert_c0Pop16A_b
      cv im0 [w0, w1, w2, w3] hpcv hntv hnpv hld hpA
    rw [hevA] at hrunA
    have hpcA : cvA.pc = 0x8c0#32 := by
      have h := evalMegaBlock_pc (pop8UnrollAOps 0x8b0 0) cv im0 [w0, w1, w2, w3]
      rw [hevA, hpcv] at h
      exact h.trans (by decide)
    have h10A : getSReg cvA .x10 = dstPtr := by
      dsimp only [cvA]
      sreg
      exact h10v
    have hpB : MegaBlockPre 0 (pop8UnrollBOps 0x8b0 0) cvA imA [w4, w5, w6, w7] :=
      pre_swFifo h10A (i64w 16 16#32) (hstk 16 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg; exact h10v) (i64w 20 20#32) (hstk 20 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg; exact h10v) (i64w 24 24#32) (hstk 24 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg; exact h10v) (i64w 28 28#32) (hstk 28 (by decide) (by decide)) fun _ =>
        trivial
    let cvB := stepPc (stepPc (stepPc (stepPc cvA 4) 4) 4) 4
    have hevB : evalMegaBlock (pop8UnrollBOps 0x8b0 0) cvA imA [w4, w5, w6, w7] =
        (cvB, im1, [],
         [(0x8c0#32, .fifoPop 0 w4), (0x8c4#32, .fifoPop 0 w5),
          (0x8c8#32, .fifoPop 0 w6), (0x8cc#32, .fifoPop 0 w7)]) :=
      evT_swFifo h10A (i64w 16 16#32) <| evT_swFifo (by sreg; exact h10v) (i64w 20 20#32) <|
      evT_swFifo (by sreg; exact h10v) (i64w 24 24#32) <|
      evT_swFifo (by sreg; exact h10v) (i64w 28 28#32) rfl
    have hrunB := coreIoExec_of_megaBlock 0 4 0x8c0 (pop8UnrollBOps 0x8b0 0) cert_c0Pop16B_b
      cvA imA [w4, w5, w6, w7] hpcA (by unfold cvA stepPc; exact hntv)
      (by unfold cvA stepPc; exact hnpv) hldA hpB
    rw [hevB] at hrunB
    have hpcB : cvB.pc = 0x8d0#32 := by
      have h := evalMegaBlock_pc (pop8UnrollBOps 0x8b0 0) cvA imA [w4, w5, w6, w7]
      rw [hevB, hpcA] at h
      exact h.trans (by decide)
    have hraB : getSReg cvB .x1 = ra := by
      dsimp only [cvB, cvA]
      sreg
      exact hrav
    have hret := coreIoExec_jalr 0 0x8d0 .x1 cert_c0Pop16Ret_b cvB im1 hpcB
      (by unfold cvB cvA stepPc; exact hntv) (by unfold cvB cvA stepPc; exact hnpv) hld1
      (by rw [hraB]; exact hraEv)
    have hfinEq : { cvB with pc := getSReg cvB .x1 } = setSReg c1 .x13 v := by
      rw [hraB]
      unfold cvB cvA stepPc cv c1
      cases c0
      rfl
    exact (ct (ct hrunA hrunB) hret).conseq (fun _ _ h => h)
      (fun _ _ h => ⟨⟨v, hfinEq ▸ h.1⟩, h.2.1⟩)
  exact ⟨c0Pop16Tr w0 w1 w2 w3 w4 w5 w6 w7, c1, im1, rfl, hex, rfl, hnt, hnp, hld1, hag1, hrd1,
    fun _ => rfl⟩

private noncomputable def c0P0MulOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x942, .nop, 2), (0x944, .imm .addi .x13 .x0 1, 2), (0x946, .fifoPush 0 .x13, 2)]
private noncomputable def c0P0SqrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x940, .bin .add .x12 .x0 .x11, 2)] ++ c0P0MulOps
private theorem cert_c0P0Mul : decodeMegaBlock 0 0x942 3 = some c0P0MulOps := by decide
private theorem cert_c0P0Sqr : decodeMegaBlock 0 0x940 4 = some c0P0SqrOps := by decide
private theorem cert_c0P0MulJ : checkJalAt 0 0x948 .x0 (c0RelI64 0x1c8 0x948) 2 = true := by decide

theorem c0_p0_mul_exec (c0 : CSt) (im0 : Imem) (dstPtr aPtr bPtr ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = 0x942#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = c0Sp) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRd : readWords im0 aPtr 8 = as)
    (haDisj : aPtr.toNat + 32 ≤ c0Sp.toNat - 64 ∨ c0Sp.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 bPtr 8 = bs)
    (hbDisj : bPtr.toNat + 32 ≤ c0Sp.toNat - 64 ∨ c0Sp.toNat ≤ bPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = c0P0MulComm as bs ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c0Sp.toNat - 64) / 4 ∨ c0Sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (montMul (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp := by
  obtain ⟨cA, tr0, hcm0, hblk, hpc0, hnt0, hnp0, hsp0, hra0, h10_0, h11_0, h12_0⟩ :=
    run_blk cert_c0P0Mul hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x1 = ra ∧ getSReg c .x10 = dstPtr ∧
        getSReg c .x11 = aPtr ∧ getSReg c .x12 = bPtr)
      ⟨trivial, trivial, trivial, trivial⟩
      (ev_nop <| ev_addi (v := 1#32) (gr_x0 _) (by decide) <| ev_push (v := 1#32) (by sreg) <|
        ev_done ⟨by sreg; exact hsp, by sreg; exact hra, by sreg; exact ha0,
          by sreg; exact ha1, by sreg; exact ha2⟩)
  have hj := coreIoExec_jal_tgt 0 0x948 .x0 (c0RelI64 0x1c8 0x948) 2 0x1c8#32 0x94a#32 cert_c0P0MulJ
    (by decide) (by decide) (by decide) cA im0 (hpc0.trans (by decide)) hnt0 hnp0 hld
  let cJ := { setSReg cA .x0 0x94a#32 with pc := 0x1c8#32 }
  obtain ⟨trM, c1, im1, hcmM, hexM, hrest⟩ :=
    c0_fe_mul_2c_master_exec cJ im0 dstPtr aPtr bPtr c0Sp ra as bs haLen hbLen haLt hbLt
      rfl ((setSReg_trapped ..).trans hnt0) ((setSReg_pendingWb ..).trans hnp0) hld
      ((getSReg_with_pc ..).trans hsp0) ((getSReg_with_pc ..).trans hra0) hraEv
      ((getSReg_with_pc ..).trans h10_0) ((getSReg_with_pc ..).trans h11_0)
      ((getSReg_with_pc ..).trans h12_0) (by decide) (by decide) (by decide)
      hdLo hd4 hdHi ha4 haHi haRd haDisj hb4 hbHi hbRd hbDisj
  refine ⟨_, c1, im1, ?_, ct (ct hblk hj) hexM, hrest⟩
  rw [commProj_append, commProj_append, hcm0, hcmM]
  rfl

theorem c0_p0_sqr_exec (c0 : CSt) (im0 : Imem) (dstPtr aPtr ra : W32) (as : L32)
    (haLen : as.length = 8) (haLt : words32Nat as < p256)
    (hpc : c0.pc = 0x940#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = c0Sp) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRd : readWords im0 aPtr 8 = as)
    (haDisj : aPtr.toNat + 32 ≤ c0Sp.toNat - 64 ∨ c0Sp.toNat ≤ aPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = c0P0MulComm as as ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c0Sp.toNat - 64) / 4 ∨ c0Sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (montMul (words32Nat as) (words32Nat as)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp := by
  obtain ⟨cA, tr0, hcm0, hblk, hpc0, hnt0, hnp0, hsp0, hra0, h10_0, h11_0, h12_0⟩ :=
    run_blk cert_c0P0Sqr hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x1 = ra ∧ getSReg c .x10 = dstPtr ∧
        getSReg c .x11 = aPtr ∧ getSReg c .x12 = aPtr)
      ⟨trivial, trivial, trivial, trivial, trivial⟩
      (ev_add (gr_x0 _) ha1 (BitVec.zero_add aPtr) <| ev_nop <|
        ev_addi (v := 1#32) (gr_x0 _) (by decide) <| ev_push (v := 1#32) (by sreg) <|
        ev_done ⟨by sreg; exact hsp, by sreg; exact hra, by sreg; exact ha0,
          by sreg; exact ha1, by sreg⟩)
  have hj := coreIoExec_jal_tgt 0 0x948 .x0 (c0RelI64 0x1c8 0x948) 2 0x1c8#32 0x94a#32 cert_c0P0MulJ
    (by decide) (by decide) (by decide) cA im0 (hpc0.trans (by decide)) hnt0 hnp0 hld
  let cJ := { setSReg cA .x0 0x94a#32 with pc := 0x1c8#32 }
  obtain ⟨trM, c1, im1, hcmM, hexM, hrest⟩ :=
    c0_fe_mul_2c_master_exec cJ im0 dstPtr aPtr aPtr c0Sp ra as as haLen haLen haLt haLt
      rfl ((setSReg_trapped ..).trans hnt0) ((setSReg_pendingWb ..).trans hnp0) hld
      ((getSReg_with_pc ..).trans hsp0) ((getSReg_with_pc ..).trans hra0) hraEv
      ((getSReg_with_pc ..).trans h10_0) ((getSReg_with_pc ..).trans h11_0)
      ((getSReg_with_pc ..).trans h12_0) (by decide) (by decide) (by decide)
      hdLo hd4 hdHi ha4 haHi haRd haDisj ha4 haHi haRd haDisj
  refine ⟨_, c1, im1, ?_, ct (ct hblk hj) hexM, hrest⟩
  rw [commProj_append, commProj_append, hcm0, hcmM]
  rfl

private noncomputable def c0FetchOps (pc : Nat) (opI : Int64) : List (Nat × MegaMiniOp × Nat) :=
  [(pc, .sw .x1 .x2 288, 4), (pc + 4, .imm .addi .x13 .x0 opI, 2),
   (pc + 6, .fifoPush 0 .x13, 2), (pc + 8, .fifoPush 0 .x11, 2)]
private theorem cert_c0FConstPre : decodeMegaBlock 0 0x94c 4 = some (c0FetchOps 0x94c 4) :=
    by decide
private theorem cert_c0FConstW : checkJalAt 0 0x956 .x1 (c0RelI64 0x89c 0x956) 2 = true := by decide
private theorem cert_c0FConstP : checkJalAt 0 0x958 .x1 (c0RelI64 0x8b0 0x958) 2 = true := by decide
private theorem cert_c0FConstA : checkJalAt 0 0x95a .x1 (c0RelI64 0x8a8 0x95a) 2 = true := by decide
private theorem cert_c0FConstEpi :
    decodeMegaBlock 0 0x95c 1 = some [(0x95c, .lw .x1 .x2 288, 4)] := by decide
private theorem cert_c0FConstRet : checkJalrAt 0 0x960 .x1 = true := by decide
private theorem cert_c0LdOvlPre : decodeMegaBlock 0 0x96c 4 = some (c0FetchOps 0x96c 6) := by decide
private theorem cert_c0LdOvlW : checkJalAt 0 0x976 .x1 (c0RelI64 0x89c 0x976) 2 = true := by decide
private theorem cert_c0LdOvlP : checkJalAt 0 0x978 .x1 (c0RelI64 0x8b0 0x978) 2 = true := by decide
private theorem cert_c0LdOvlA : checkJalAt 0 0x97a .x1 (c0RelI64 0x8a8 0x97a) 2 = true := by decide
private theorem cert_c0LdOvlEpi :
    decodeMegaBlock 0 0x97c 1 = some [(0x97c, .lw .x1 .x2 288, 4)] := by decide
private theorem cert_c0LdOvlRet : checkJalrAt 0 0x980 .x1 = true := by decide

private theorem c0_fetch_generic_exec (pc : Nat) (opI : Int64) (opW : W32)
    (hop : opI.toBitVec.setWidth 32 = opW)
    (hpre : decodeMegaBlock 0 pc 4 = some (c0FetchOps pc opI))
    (hjw : checkJalAt 0 (pc + 10) .x1 (c0RelI64 0x89c (pc + 10)) 2 = true)
    (hjp : checkJalAt 0 (pc + 12) .x1 (c0RelI64 0x8b0 (pc + 12)) 2 = true)
    (hja : checkJalAt 0 (pc + 14) .x1 (c0RelI64 0x8a8 (pc + 14)) 2 = true)
    (hepi : decodeMegaBlock 0 (pc + 16) 1 = some [(pc + 16, .lw .x1 .x2 288, 4)])
    (hret : checkJalrAt 0 (pc + 20) .x1 = true)
    (hpc10 : w32 pc + 10#32 = w32 (pc + 10))
    (hpc12 : w32 (pc + 10) + 2#32 = w32 (pc + 12))
    (hpc14 : w32 (pc + 12) + 2#32 = w32 (pc + 14))
    (hpc16 : w32 (pc + 14) + 2#32 = w32 (pc + 16))
    (hpc20 : w32 (pc + 16) + 4#32 = w32 (pc + 20))
    (htw : w32 (pc + 10) + (c0RelI64 0x89c (pc + 10)).toBitVec.setWidth 32 = 0x89c#32)
    (htp : w32 (pc + 12) + (c0RelI64 0x8b0 (pc + 12)).toBitVec.setWidth 32 = 0x8b0#32)
    (hta : w32 (pc + 14) + (c0RelI64 0x8a8 (pc + 14)).toBitVec.setWidth 32 = 0x8a8#32)
    (hev12 : w32 (pc + 12) &&& ~~~1#32 = w32 (pc + 12))
    (hev14 : w32 (pc + 14) &&& ~~~1#32 = w32 (pc + 14))
    (hev16 : w32 (pc + 16) &&& ~~~1#32 = w32 (pc + 16))
    (c0 : CSt) (im0 : Imem) (dstPtr idW ra : W32) (ws : L32) (hwsL : ws.length = 8)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ (c0Sp + 288#32).toNat)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = idW)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = c0FetchComm opW idW ws ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10, idx.toNat ≠ 1016 →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = ws ∧ getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp := by
  have h288S : isMegaStackWordAddr 0 (c0Sp + 288#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h288L : isLocalWordAddr (c0Sp + 288#32) := isMegaStackWordAddr_local h288S
  let imP := im0.writeWord ((c0Sp + 288#32).extractLsb' 2 10) ra
  have hldP : MegaImemLoaded 0 imP := megaImemLoaded_writeWord_stack hld h288S
  have hagP : imemAgreeOutside im0 imP 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 288#32) (by decide) (by decide) (by decide)
  obtain ⟨cA, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, hsp0, h10_0⟩ :=
    run_blk hpre hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = dstPtr)
      (pre_sw hsp (i64w 288 288#32) h288S fun _ => ⟨trivial, trivial, trivial, trivial⟩)
      (ev_sw hsp hra (i64w 288 288#32) <| ev_addi (v :=
        opW) (gr_x0 _) (by rw [BitVec.zero_add, hop]) <|
        ev_push (v := opW) (by sreg) <| ev_push (v := idW) (by sreg; exact h11) <|
        ev_done ⟨by sreg; exact hsp, by sreg; exact h10⟩)
  have hjW := coreIoExec_jal_tgt 0 (pc + 10) .x1 (c0RelI64 0x89c (pc + 10)) 2 0x89c#32
    (w32 (pc + 12)) hjw hpc12 htw (by decide) cA imP (hpc0.trans hpc10) hnt0 hnp0 hldP
  let cJW := { setSReg cA .x1 (w32 (pc + 12)) with pc := 0x89c#32 }
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hfrW⟩ :=
    c0_wait_c1_exec cJW imP (w32 (pc + 12)) rfl ((setSReg_trapped ..).trans hnt0)
      ((setSReg_pendingWb ..).trans hnp0) hldP
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) hev12
  have hspW : getSReg cW .x2 = c0Sp :=
    (hfrW .x2 (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans hsp0
  have h10W : getSReg cW .x10 = dstPtr :=
    (hfrW .x10 (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10_0
  let cJP := { setSReg cW .x1 (w32 (pc + 14)) with pc := 0x8b0#32 }
  have hjP : CoreIoExec 0 [(w32 (pc + 12), .pure)]
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = imP)
      (fun c im => (∃ v, c = setSReg cJP .x13 v) ∧ im = imP) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 (pc + 12) .x1 (c0RelI64 0x8b0 (pc + 12)) 2 0x8b0#32
      (w32 (pc + 14)) hjp hpc14 htp (by decide) (setSReg cW .x13 v) imP
      ((setSReg_pc ..).trans hpcW) ((setSReg_trapped ..).trans hntW)
      ((setSReg_pendingWb ..).trans hnpW) hldP
    exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by
      rw [h.1, c0_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
  have hdHi4 : dstPtr.toNat + 32 ≤ 0x1000 := by
    have h288 : (c0Sp + 288#32).toNat = 4064 := by decide
    lia
  obtain ⟨trP, cP, im1, hcmP, hexP, hpcP, hntP, hnpP, hld1, hag1, hrd1, hfrP⟩ :=
    c0_pop8_x16_x13_exec cJP imP dstPtr (w32 (pc + 14)) ws hwsL rfl
      ((setSReg_trapped ..).trans hntW) ((setSReg_pendingWb ..).trans hnpW) hldP
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) hev14
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10W)
      hdLo hd4 hdHi4
  have hspP : getSReg cP .x2 = c0Sp :=
    (hfrP .x2).trans <| (getSReg_with_pc ..).trans <|
      (getSReg_setSReg_ne _ (by decide) _).trans hspW
  let cJA := { setSReg cP .x1 (w32 (pc + 16)) with pc := 0x8a8#32 }
  have hjA : CoreIoExec 0 [(w32 (pc + 14), .pure)]
      (fun c im => (∃ v, c = setSReg cP .x13 v) ∧ im = im1)
      (fun c im => (∃ v, c = setSReg cJA .x13 v) ∧ im = im1) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 (pc + 14) .x1 (c0RelI64 0x8a8 (pc + 14)) 2 0x8a8#32
      (w32 (pc + 16)) hja hpc16 hta (by decide) (setSReg cP .x13 v) im1
      ((setSReg_pc ..).trans hpcP) ((setSReg_trapped ..).trans hntP)
      ((setSReg_pendingWb ..).trans hnpP) hld1
    exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by
      rw [h.1, c0_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
  obtain ⟨trA, cA2, hcmA, hexA, hpcA, hntA, hnpA, hfrA⟩ :=
    c0_ack_c1_exec cJA im1 (w32 (pc + 16)) rfl ((setSReg_trapped ..).trans hntP)
      ((setSReg_pendingWb ..).trans hnpP) hld1
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) hev16
  have hspA : getSReg cA2 .x2 = c0Sp :=
    (hfrA .x2 (by decide)).trans <| (getSReg_with_pc ..).trans <|
      (getSReg_setSReg_ne _ (by decide) _).trans hspP
  have hra1 : im1.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
    have h1016 : ((c0Sp + 288#32).extractLsb' 2 10).toNat = 1016 := by decide
    have h288N : (c0Sp + 288#32).toNat = 4064 := by decide
    rw [hag1 _ (Or.inr (by lia))]
    exact WordMem.readWord_writeWord_same ..
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, hraE, hspE⟩ :=
    run_blk hepi hpcA hntA hnpA hld1
      (P := fun c => getSReg c .x1 = ra ∧ getSReg c .x2 = c0Sp)
      (pre_lw hspA (i64w 288 288#32) h288L fun _ => trivial)
      (ev_lw hspA (i64w 288 288#32) hra1 <| ev_done ⟨by sreg, by sreg; exact hspA⟩)
  have hrt := coreIoExec_jalr 0 (pc + 20) .x1 hret cE im1 (hpcE.trans hpc20) hntE hnpE hld1
    (by rw [hraE]; exact hraEv)
  refine ⟨_, { cE with pc := getSReg cE .x1 }, im1, ?_,
    ct (ct (((ct (ct hblk0 hjW) hexW).trans hjP).trans hexP |>.trans hjA |>.trans hexA) hblkE) hrt,
    hraE, hntE, hnpE, hld1,
    fun idx hne hout => (hag1 idx hout).trans (hagP idx (by lia)), hrd1,
    (getSReg_with_pc ..).trans hraE, (getSReg_with_pc ..).trans hspE⟩
  simp only [commProj_append, hcm0, hcmW, hcmP, hcmA, hcmE, commProj, BioIoOp.isComm,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append,
    List.append_assoc, c0FetchComm]

theorem c0_fetch_const_exec (c0 : CSt) (im0 : Imem) (dstPtr cidW ra : W32) (ws : L32)
    (hwsL : ws.length = 8) (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ (c0Sp + 288#32).toNat)
    (hpc : c0.pc = 0x94c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = cidW)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = c0FetchComm 4#32 cidW ws ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10, idx.toNat ≠ 1016 →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = ws ∧ getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp :=
  c0_fetch_generic_exec 0x94c 4 4#32 (by decide) cert_c0FConstPre cert_c0FConstW cert_c0FConstP
    cert_c0FConstA cert_c0FConstEpi cert_c0FConstRet (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    c0 im0 dstPtr cidW ra ws hwsL hdLo hd4 hdHi hpc hnt hnp hld hsp h10 h11 hra hraEv

theorem c0_ld_ovl_exec (c0 : CSt) (im0 : Imem) (dstPtr slotW ra : W32) (ws : L32)
    (hwsL : ws.length = 8) (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ (c0Sp + 288#32).toNat)
    (hpc : c0.pc = 0x96c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = slotW)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = c0FetchComm 6#32 slotW ws ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10, idx.toNat ≠ 1016 →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = ws ∧ getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp :=
  c0_fetch_generic_exec 0x96c 6 6#32 (by decide) cert_c0LdOvlPre cert_c0LdOvlW cert_c0LdOvlP
    cert_c0LdOvlA cert_c0LdOvlEpi cert_c0LdOvlRet (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    c0 im0 dstPtr slotW ra ws hwsL hdLo hd4 hdHi hpc hnt hnp hld hsp h10 h11 hra hraEv

private noncomputable def c0StOvlOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x964, .imm .addi .x13 .x0 5, 2), (0x966, .fifoPush 0 .x13, 2), (0x968, .fifoPush 0 .x11, 2)]
private theorem cert_c0StOvl : decodeMegaBlock 0 0x964 3 = some c0StOvlOps := by decide
private theorem cert_c0StOvlJ : checkJalAt 0 0x96a .x0 (c0RelI64 0x8d4 0x96a) 2 = true := by decide

theorem c0_st_ovl_exec (c0 : CSt) (im0 : Imem) (srcPtr slotW ra : W32) (ws : L32)
    (hwsL : ws.length = 8) (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRd : readWords im0 srcPtr 8 = ws)
    (hpc : c0.pc = 0x964#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (h10 : getSReg c0 .x10 = srcPtr) (h11 : getSReg c0 .x11 = slotW)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = c0StOvlComm slotW ws ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp := by
  obtain ⟨cA, tr0, hcm0, hblk, hpc0, hnt0, hnp0, hra0, hsp0, h10_0⟩ :=
    run_blk cert_c0StOvl hpc hnt hnp hld
      (P := fun c => getSReg c .x1 = ra ∧ getSReg c .x2 = c0Sp ∧ getSReg c .x10 = srcPtr)
      ⟨trivial, trivial, trivial, trivial⟩
      (ev_addi (v := 5#32) (gr_x0 _) (by decide) <| ev_push (v := 5#32) (by sreg) <|
        ev_push (v := slotW) (by sreg; exact h11) <|
        ev_done ⟨by sreg; exact hra, by sreg; exact hsp, by sreg; exact h10⟩)
  have hj := coreIoExec_jal_tgt 0 0x96a .x0 (c0RelI64 0x8d4 0x96a) 2 0x8d4#32 0x96c#32 cert_c0StOvlJ
    (by decide) (by decide) (by decide) cA im0 (hpc0.trans (by decide)) hnt0 hnp0 hld
  let cJ := { setSReg cA .x0 0x96c#32 with pc := 0x8d4#32 }
  obtain ⟨trP, c1, hcmP, hexP, hpc1, hnt1, hnp1, hfrP⟩ :=
    c0_push8_x16_exec cJ im0 srcPtr ra ws hwsL rfl ((setSReg_trapped ..).trans hnt0)
      ((setSReg_pendingWb ..).trans hnp0) hld ((getSReg_with_pc ..).trans hra0) hraEv
      ((getSReg_with_pc ..).trans h10_0) hs4 hsHi hsRd
  refine ⟨_, c1, ?_, ct (ct hblk hj) hexP, hpc1, hnt1, hnp1,
    (hfrP .x1 (by decide)).trans ((getSReg_with_pc ..).trans hra0),
    (hfrP .x2 (by decide)).trans ((getSReg_with_pc ..).trans hsp0)⟩
  rw [commProj_append, commProj_append, hcm0, hcmP]
  rfl

/-! ## 3. `c0_run_bc` (`0x984..0x9e6`) Bytecode Interpreter -/

private noncomputable def c0BcProOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x984, .sw .x1 .x2 288, 4), (0x988, .sw .x10 .x2 292, 4)]
private noncomputable def c0BcFetchOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x98c, .lw .x13 .x2 292, 4), (0x990, .lhu .x14 .x13 0, 4),
   (0x994, .imm .addi .x13 .x13 2, 2), (0x996, .sw .x13 .x2 292, 4),
   (0x99a, .imm .srli .x5 .x14 12, 4), (0x99e, .imm .addi .x15 .x0 15, 2)]
private noncomputable def c0BcDecOpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0x9a4, .imm .andi .x10 .x14 7, 4), (0x9a8, .imm .slli .x10 .x10 5, 2),
   (0x9aa, .bin .add .x10 .x10 .x2, 2), (0x9ac, .imm .srli .x11 .x14 4, 4),
   (0x9b0, .imm .andi .x11 .x11 7, 2), (0x9b2, .imm .slli .x11 .x11 5, 2),
   (0x9b4, .bin .add .x11 .x11 .x2, 2)]
private noncomputable def c0BcDecOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x9b6, .imm .srli .x12 .x14 8, 4), (0x9ba, .imm .andi .x12 .x12 7, 2),
   (0x9bc, .imm .slli .x12 .x12 5, 2), (0x9be, .bin .add .x12 .x12 .x2, 2)]

private theorem cert_bcPro : decodeMegaBlock 0 0x984 2 = some c0BcProOps := by decide
private theorem cert_bcFetch : decodeMegaBlock 0 0x98c 6 = some c0BcFetchOps := by decide
private theorem cert_bcBrEnd : checkBranchAt 0 0x9a0 0 .x5 .x15 66 4 = true := by decide
private theorem cert_bcDecA : decodeMegaBlock 0 0x9a4 7 = some c0BcDecOpsA := by decide
private theorem cert_bcDecB : decodeMegaBlock 0 0x9b6 4 = some c0BcDecOpsB := by decide
private theorem cert_bcBr0 : checkBranchAt 0 0x9c0 0 .x5 .x0 22 4 = true := by decide
private theorem cert_bcDec1 :
    decodeMegaBlock 0 0x9c4 1 = some [(0x9c4, .imm .addi .x5 .x5 (-1), 2)] := by decide
private theorem cert_bcBr1 : checkBranchAt 0 0x9c6 0 .x5 .x0 20 4 = true := by decide
private theorem cert_bcDec2 :
    decodeMegaBlock 0 0x9ca 1 = some [(0x9ca, .imm .addi .x5 .x5 (-1), 2)] := by decide
private theorem cert_bcBr2 : checkBranchAt 0 0x9cc 0 .x5 .x0 18 4 = true := by decide
private theorem cert_bcJSub : checkJalAt 0 0x9d0 .x1 (c0RelI64 0x8 0x9d0) 4 = true := by decide
private theorem cert_bcBkSub : checkJalAt 0 0x9d4 .x0 (c0RelI64 0x98c 0x9d4) 2 = true := by decide
private theorem cert_bcJMul : checkJalAt 0 0x9d6 .x1 (c0RelI64 0x942 0x9d6) 2 = true := by decide
private theorem cert_bcBkMul : checkJalAt 0 0x9d8 .x0 (c0RelI64 0x98c 0x9d8) 2 = true := by decide
private theorem cert_bcJSqr : checkJalAt 0 0x9da .x1 (c0RelI64 0x940 0x9da) 2 = true := by decide
private theorem cert_bcBkSqr : checkJalAt 0 0x9dc .x0 (c0RelI64 0x98c 0x9dc) 2 = true := by decide
private theorem cert_bcJAdd : checkJalAt 0 0x9de .x1 (c0RelI64 0x848 0x9de) 2 = true := by decide
private theorem cert_bcBkAdd : checkJalAt 0 0x9e0 .x0 (c0RelI64 0x98c 0x9e0) 2 = true := by decide
private theorem cert_bcEpi :
    decodeMegaBlock 0 0x9e2 1 = some [(0x9e2, .lw .x1 .x2 288, 4)] := by decide
private theorem cert_bcRet : checkJalrAt 0 0x9e6 .x1 = true := by decide

private theorem bc_hw_decode (hw : BitVec 16) :
    let w := hw.zeroExtend 32
    w.ushiftRight 12 = w32 ((hw.toNat / 4096) % 16) ∧
    (((w &&& 7#32) <<< 5) + c0Sp) = c0Slot (hw.toNat % 8) ∧
    ((((w.ushiftRight 4) &&& 7#32) <<< 5) + c0Sp) = c0Slot ((hw.toNat / 16) % 8) ∧
    ((((w.ushiftRight 8) &&& 7#32) <<< 5) + c0Sp) = c0Slot ((hw.toNat / 256) % 8) := by
  have hlt : hw.toNat < 65536 := hw.isLt
  have hwN : (hw.zeroExtend 32).toNat = hw.toNat := by
    change (hw.setWidth 32).toNat = hw.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
  have hslot : ∀ n : Nat, n < 8 → ((w32 n <<< 5) + c0Sp) = c0Slot n := fun n hn => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      c0Slot_toNat (by lia)]
    have hspN : c0Sp.toNat = 0x0ec0 := by decide
    rw [hspN]
    lia
  have hand7 : ∀ x : W32, x &&& 7#32 = w32 (x.toNat % 8) := fun x => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7#32 : W32).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    have h8 : x.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
    lia
  have hsh : ∀ k : Nat, (hw.zeroExtend 32).ushiftRight k = w32 (hw.toNat / 2 ^ k) := fun k => by
    apply BitVec.eq_of_toNat_eq
    rw [show (hw.zeroExtend 32).ushiftRight k = (hw.zeroExtend 32) >>> k from rfl,
      BitVec.toNat_ushiftRight, hwN, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hd : hw.toNat / 2 ^ k < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by lia)
    exact (Nat.mod_eq_of_lt hd).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsh 12]
    congr 1
    lia
  · rw [hand7, hwN]
    exact hslot _ (Nat.mod_lt _ (by decide))
  · rw [hsh 4, hand7, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show hw.toNat / 2 ^ 4 < 2 ^ 32 by
        rw [show (2 : Nat) ^ 4 = 16 from rfl]
        lia)]
    exact hslot _ (Nat.mod_lt _ (by decide))
  · rw [hsh 8, hand7, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show hw.toNat / 2 ^ 8 < 2 ^ 32 by
        rw [show (2 : Nat) ^ 8 = 256 from rfl]
        lia)]
    exact hslot _ (Nat.mod_lt _ (by decide))

private theorem c0_bc_dispatch_exec (hw : BitVec 16) (cDB : CSt) (imF : Imem)
    (s : C0Slots) (m : Fin 8 → Bool)
    (hop0123 : (hw.toNat / 4096) % 16 = 0 ∨ (hw.toNat / 4096) % 16 = 1 ∨
      (hw.toNat / 4096) % 16 = 2 ∨ (hw.toNat / 4096) % 16 = 3)
    (hms1 : m ⟨(hw.toNat / 16) % 8, by lia⟩ = true)
    (hms2 : (hw.toNat / 4096) % 16 ≠ 1 → m ⟨(hw.toNat / 256) % 8, by lia⟩ = true)
    (hsv : s.validMask m) (hsmF : s.inMem imF)
    (hpcDB : cDB.pc = 0x9c0#32) (hntDB : cDB.trapped = false) (hnpDB : cDB.pendingWb = none)
    (hldF : MegaImemLoaded 0 imF)
    (hregDB : getSReg cDB .x2 = c0Sp ∧ getSReg cDB .x5 = w32 ((hw.toNat / 4096) % 16) ∧
      getSReg cDB .x10 = c0Slot (hw.toNat % 8) ∧
      getSReg cDB .x11 = c0Slot ((hw.toNat / 16) % 8) ∧
      getSReg cDB .x12 = c0Slot ((hw.toNat / 256) % 8)) :
    let d : Fin 8 := ⟨hw.toNat % 8, by lia⟩
    ∃ (comm1 : List BioIoOp) (outWs : L32) (trOp : IoTr) (cOp : CSt) (imOp : Imem),
      outWs.length = 8 ∧ words32Nat outWs < p256 ∧
      c0BcInstrSpec s hw = some (comm1, setC0Slot s d outWs) ∧
      commProj trOp = comm1 ∧
      CoreIoExec 0 trOp (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cOp ∧ im = imOp ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      cOp.pc = 0x98c#32 ∧ cOp.trapped = false ∧ cOp.pendingWb = none ∧
      MegaImemLoaded 0 imOp ∧ getSReg cOp .x2 = c0Sp ∧
      readWords imOp (c0Slot d.val) 8 = outWs ∧
      (∀ w : BitVec 10, (944 ≤ w.toNat) →
        (w.toNat < (c0Slot d.val).toNat / 4 ∨ (c0Slot d.val).toNat / 4 + 8 ≤ w.toNat) →
        imOp.readWord w = imF.readWord w) := by
  let op : Nat := (hw.toNat / 4096) % 16
  let d : Fin 8 := ⟨hw.toNat % 8, by lia⟩
  let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, by lia⟩
  let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, by lia⟩
  change op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 at hop0123
  change getSReg cDB .x2 = c0Sp ∧ getSReg cDB .x5 = w32 op ∧
    getSReg cDB .x10 = c0Slot d.val ∧ getSReg cDB .x11 = c0Slot s1.val ∧
    getSReg cDB .x12 = c0Slot s2.val at hregDB
  have hop15 : op ≠ 15 := by lia
  have hdN := c0Slot_toNat (k := d.val) (by lia)
  have hs1N := c0Slot_toNat (k := s1.val) (by lia)
  have hs2N := c0Slot_toNat (k := s2.val) (by lia)
  have hImg : megaImageBytes 0 = 3576 := by decide
  have hspN : c0Sp.toNat = 0x0ec0 := by decide
  have hbr0 := coreIoExec_branch_tgt 0 0x9c0 0 .x5 .x0 22 4 0x9d6#32 0x9c4#32 cert_bcBr0
    (by decide) (by decide) (by decide) cDB imF hpcDB hntDB hnpDB hldF
  have hStepDec : ∀ (pc : Nat) (hcert : decodeMegaBlock 0 pc 1 =
      some [(pc, .imm .addi .x5 .x5 (-1), 2)]) (c : CSt) (v v' : W32)
      (hpc : c.pc = w32 pc) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
      (h5 : getSReg c .x5 = v) (hv : v + (-1 : Int64).toBitVec.setWidth 32 = v')
      (h2 : getSReg c .x2 = c0Sp) (h10 : getSReg c .x10 = c0Slot d.val)
      (h11 : getSReg c .x11 = c0Slot s1.val) (h12 : getSReg c .x12 = c0Slot s2.val),
      ∃ cF trF, commProj trF = [] ∧
        CoreIoExec 0 trF (fun c' im' => c' = c ∧ im' = imF)
          (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded 0 im') ∧
        cF.pc = w32 pc + 2#32 ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
        getSReg cF .x5 = v' ∧ getSReg cF .x2 = c0Sp ∧ getSReg cF .x10 = c0Slot d.val ∧
        getSReg cF .x11 = c0Slot s1.val ∧ getSReg cF .x12 = c0Slot s2.val :=
    fun pc hcert c v v' hpc hnt hnp h5 hv h2 h10 h11 h12 =>
      run_blk hcert hpc hnt hnp hldF
        (P := fun c' => getSReg c' .x5 = v' ∧ getSReg c' .x2 = c0Sp ∧
          getSReg c' .x10 = c0Slot d.val ∧ getSReg c' .x11 = c0Slot s1.val ∧
          getSReg c' .x12 = c0Slot s2.val)
        ⟨trivial, trivial⟩
        (ev_addi h5 hv <| ev_done ⟨by sreg, by sreg; exact h2, by sreg; exact h10,
          by sreg; exact h11, by sreg; exact h12⟩)
  rcases hop0123 with hop0 | hop1 | hop2 | hop3
  · have hc0T : branchCond 0 (getSReg cDB .x5) (getSReg cDB .x0) = true := by
      rw [hregDB.2.1, hop0, gr_x0]
      rfl
    let cM0 := { cDB with pc := 0x9d6#32 }
    have hbr0' : CoreIoExec 0 [(0x9c0#32, .pure)] (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cM0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc0T, cM0] using hbr0
    have hjM := coreIoExec_jal_tgt 0 0x9d6 .x1 (c0RelI64 0x942 0x9d6) 2 0x942#32 0x9d8#32
      cert_bcJMul (by decide) (by decide) (by decide) cM0 imF rfl hntDB hnpDB hldF
    let cJM := { setSReg cM0 .x1 0x9d8#32 with pc := 0x942#32 }
    obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hagM, hrdM, _, hspM⟩ :=
      c0_p0_mul_exec cJM imF (c0Slot d.val) (c0Slot s1.val) (c0Slot s2.val) 0x9d8#32
        (s s1) (s s2) (hsv s1 hms1).1 (hsv s2 (hms2 (by lia))).1
        (hsv s1 hms1).2 (hsv s2 (hms2 (by lia))).2 rfl
        ((setSReg_trapped ..).trans hntDB) ((setSReg_pendingWb ..).trans hnpDB) hldF
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans hregDB.1)
        ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans hregDB.2.2.1)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans hregDB.2.2.2.1)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans hregDB.2.2.2.2)
        (by lia) (by lia) (by lia) (by lia) (by lia) (hsmF s1) (Or.inr (by lia))
        (by lia) (by lia) (hsmF s2) (Or.inr (by lia))
    have hjBk := coreIoExec_jal_tgt 0 0x9d8 .x0 (c0RelI64 0x98c 0x9d8) 2 0x98c#32 0x9da#32
      cert_bcBkMul (by decide) (by decide) (by decide) cM imM hpcM hntM hnpM hldM
    exact ⟨_, _, _, { setSReg cM .x0 0x9da#32 with pc := 0x98c#32 }, imM,
      natToWords32_length ..,
      by
        rw [words32Nat_natToWords32_p256 (montMul_lt ..)]
        exact montMul_lt ..,
      by
        unfold c0BcInstrSpec
        rw [ite_eq_right hop15, ite_eq_left hop0],
      by
        simp only [commProj_append, hcmM, commProj, BioIoOp.isComm,
          Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
        rfl,
      ct (ct (ct hbr0' hjM) hexM) hjBk, rfl, (setSReg_trapped ..).trans hntM,
      (setSReg_pendingWb ..).trans hnpM, hldM, (getSReg_with_pc ..).trans hspM, hrdM,
      fun w hw944 hout => hagM w (Or.inr (by lia)) hout⟩
  · have hc0F : branchCond 0 (getSReg cDB .x5) (getSReg cDB .x0) = false := by
      rw [hregDB.2.1, hop1, gr_x0]
      rfl
    let cD1 := { cDB with pc := 0x9c4#32 }
    have hbr0' : CoreIoExec 0 [(0x9c0#32, .pure)] (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cD1 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc0F, cD1] using hbr0
    obtain ⟨cR1, trD1, hcmD1, hblkD1, hpcD1, hntD1, hnpD1, h5D1, h2D1, h10D1, h11D1, _⟩ :=
      hStepDec 0x9c4 cert_bcDec1 cD1 1#32 0#32 rfl hntDB hnpDB
        ((getSReg_with_pc ..).trans (hregDB.2.1.trans (by rw [hop1]))) (by decide)
        ((getSReg_with_pc ..).trans hregDB.1) ((getSReg_with_pc ..).trans hregDB.2.2.1)
        ((getSReg_with_pc ..).trans hregDB.2.2.2.1) ((getSReg_with_pc ..).trans hregDB.2.2.2.2)
    have hbr1 := coreIoExec_branch_tgt 0 0x9c6 0 .x5 .x0 20 4 0x9da#32 0x9ca#32 cert_bcBr1
      (by decide) (by decide) (by decide) cR1 imF (hpcD1.trans (by decide)) hntD1 hnpD1 hldF
    have hc1T : branchCond 0 (getSReg cR1 .x5) (getSReg cR1 .x0) = true := by
      rw [h5D1, gr_x0]
      rfl
    let cS0 := { cR1 with pc := 0x9da#32 }
    have hbr1' : CoreIoExec 0 [(0x9c6#32, .pure)] (fun c im => c = cR1 ∧ im = imF)
        (fun c im => c = cS0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc1T, cS0] using hbr1
    have hjS := coreIoExec_jal_tgt 0 0x9da .x1 (c0RelI64 0x940 0x9da) 2 0x940#32 0x9dc#32
      cert_bcJSqr (by decide) (by decide) (by decide) cS0 imF rfl hntD1 hnpD1 hldF
    let cJS := { setSReg cS0 .x1 0x9dc#32 with pc := 0x940#32 }
    obtain ⟨trS, cS, imS, hcmS, hexS, hpcS, hntS, hnpS, hldS, hagS, hrdS, _, hspS⟩ :=
      c0_p0_sqr_exec cJS imF (c0Slot d.val) (c0Slot s1.val) 0x9dc#32 (s s1)
        (hsv s1 hms1).1 (hsv s1 hms1).2 rfl ((setSReg_trapped ..).trans hntD1)
        ((setSReg_pendingWb ..).trans hnpD1) hldF
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans h2D1)
        ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans h10D1)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans h11D1)
        (by lia) (by lia) (by lia) (by lia) (by lia) (hsmF s1) (Or.inr (by lia))
    have hjBk := coreIoExec_jal_tgt 0 0x9dc .x0 (c0RelI64 0x98c 0x9dc) 2 0x98c#32 0x9de#32
      cert_bcBkSqr (by decide) (by decide) (by decide) cS imS hpcS hntS hnpS hldS
    exact ⟨_, _, _, { setSReg cS .x0 0x9de#32 with pc := 0x98c#32 }, imS,
      natToWords32_length ..,
      by
        rw [words32Nat_natToWords32_p256 (montMul_lt ..)]
        exact montMul_lt ..,
      by
        unfold c0BcInstrSpec
        rw [ite_eq_right hop15, ite_eq_right (by lia), ite_eq_left hop1],
      by
        simp only [commProj_append, hcmD1, hcmS, commProj, BioIoOp.isComm,
          Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
        rfl,
      ct (ct (ct (ct (ct hbr0' hblkD1) hbr1') hjS) hexS) hjBk, rfl,
      (setSReg_trapped ..).trans hntS, (setSReg_pendingWb ..).trans hnpS, hldS,
      (getSReg_with_pc ..).trans hspS, hrdS, fun w hw944 hout => hagS w (Or.inr (by lia)) hout⟩
  · have hc0F : branchCond 0 (getSReg cDB .x5) (getSReg cDB .x0) = false := by
      rw [hregDB.2.1, hop2, gr_x0]
      rfl
    let cD1 := { cDB with pc := 0x9c4#32 }
    have hbr0' : CoreIoExec 0 [(0x9c0#32, .pure)] (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cD1 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc0F, cD1] using hbr0
    obtain ⟨cR1, trD1, hcmD1, hblkD1, hpcD1, hntD1, hnpD1, h5D1, h2D1, h10D1, h11D1, h12D1⟩ :=
      hStepDec 0x9c4 cert_bcDec1 cD1 2#32 1#32 rfl hntDB hnpDB
        ((getSReg_with_pc ..).trans (hregDB.2.1.trans (by rw [hop2]))) (by decide)
        ((getSReg_with_pc ..).trans hregDB.1) ((getSReg_with_pc ..).trans hregDB.2.2.1)
        ((getSReg_with_pc ..).trans hregDB.2.2.2.1) ((getSReg_with_pc ..).trans hregDB.2.2.2.2)
    have hbr1 := coreIoExec_branch_tgt 0 0x9c6 0 .x5 .x0 20 4 0x9da#32 0x9ca#32 cert_bcBr1
      (by decide) (by decide) (by decide) cR1 imF (hpcD1.trans (by decide)) hntD1 hnpD1 hldF
    have hc1F : branchCond 0 (getSReg cR1 .x5) (getSReg cR1 .x0) = false := by
      rw [h5D1, gr_x0]
      rfl
    let cD2 := { cR1 with pc := 0x9ca#32 }
    have hbr1' : CoreIoExec 0 [(0x9c6#32, .pure)] (fun c im => c = cR1 ∧ im = imF)
        (fun c im => c = cD2 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc1F, cD2] using hbr1
    obtain ⟨cR2, trD2, hcmD2, hblkD2, hpcD2, hntD2, hnpD2, h5D2, h2D2, h10D2, h11D2, h12D2⟩ :=
      hStepDec 0x9ca cert_bcDec2 cD2 1#32 0#32 rfl hntD1 hnpD1
        ((getSReg_with_pc ..).trans h5D1) (by decide)
        ((getSReg_with_pc ..).trans h2D1) ((getSReg_with_pc ..).trans h10D1)
        ((getSReg_with_pc ..).trans h11D1) ((getSReg_with_pc ..).trans h12D1)
    have hbr2 := coreIoExec_branch_tgt 0 0x9cc 0 .x5 .x0 18 4 0x9de#32 0x9d0#32 cert_bcBr2
      (by decide) (by decide) (by decide) cR2 imF (hpcD2.trans (by decide)) hntD2 hnpD2 hldF
    have hc2T : branchCond 0 (getSReg cR2 .x5) (getSReg cR2 .x0) = true := by
      rw [h5D2, gr_x0]
      rfl
    let cA0 := { cR2 with pc := 0x9de#32 }
    have hbr2' : CoreIoExec 0 [(0x9cc#32, .pure)] (fun c im => c = cR2 ∧ im = imF)
        (fun c im => c = cA0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc2T, cA0] using hbr2
    have hjA := coreIoExec_jal_tgt 0 0x9de .x1 (c0RelI64 0x848 0x9de) 2 0x848#32 0x9e0#32
      cert_bcJAdd (by decide) (by decide) (by decide) cA0 imF rfl hntD2 hnpD2 hldF
    let cJA := { setSReg cA0 .x1 0x9e0#32 with pc := 0x848#32 }
    have hdisj1 : c0Slot d.val = c0Slot s1.val ∨
        (c0Slot d.val).toNat + 32 ≤ (c0Slot s1.val).toNat ∨
        (c0Slot s1.val).toNat + 32 ≤ (c0Slot d.val).toNat := by
      by_cases h : d.val = s1.val
      left
      rw [h]
      right
      lia
    have hdisj2 : c0Slot d.val = c0Slot s2.val ∨
        (c0Slot d.val).toNat + 32 ≤ (c0Slot s2.val).toNat ∨
        (c0Slot s2.val).toNat + 32 ≤ (c0Slot d.val).toNat := by
      by_cases h : d.val = s2.val
      left
      rw [h]
      right
      lia
    obtain ⟨trA, cA, imA, hcmA, hexA, hpcA, hntA, hnpA, hldA, hagA, hrdA, _, hspA⟩ :=
      c0_fe_add_exec cJA imF (c0Slot d.val) (c0Slot s1.val) (c0Slot s2.val) 0x9e0#32
        (s s1) (s s2) (hsv s1 hms1).1 (hsv s2 (hms2 (by lia))).1
        (hsv s1 hms1).2 (hsv s2 (hms2 (by lia))).2
        (by lia) (by lia) (by lia) (by lia) (by lia) (hsmF s1)
        (by lia) (by lia) (hsmF s2) hdisj1 hdisj2 rfl
        ((setSReg_trapped ..).trans hntD2) ((setSReg_pendingWb ..).trans hnpD2) hldF
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans h10D2)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans h11D2)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans h12D2)
        ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
    have hspA' : getSReg cA .x2 = c0Sp :=
      hspA.trans <| (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
        (getSReg_with_pc ..).trans h2D2
    have hjBk := coreIoExec_jal_tgt 0 0x9e0 .x0 (c0RelI64 0x98c 0x9e0) 2 0x98c#32 0x9e2#32
      cert_bcBkAdd (by decide) (by decide) (by decide) cA imA hpcA hntA hnpA hldA
    exact ⟨_, _, _, { setSReg cA .x0 0x9e2#32 with pc := 0x98c#32 }, imA,
      natToWords32_length ..,
      by
        rw [words32Nat_natToWords32_p256 (fpAdd_lt ..)]
        exact fpAdd_lt ..,
      by
        unfold c0BcInstrSpec
        rw [ite_eq_right hop15, ite_eq_right (by lia), ite_eq_right (by lia),
        ite_eq_left hop2],
      by simp only [commProj_append, hcmD1, hcmD2, hcmA, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append],
      ct (ct (ct (ct (ct (ct (ct hbr0' hblkD1) hbr1') hblkD2) hbr2') hjA) hexA) hjBk, rfl,
      (setSReg_trapped ..).trans hntA, (setSReg_pendingWb ..).trans hnpA, hldA,
      (getSReg_with_pc ..).trans hspA', hrdA, fun w _ hout => hagA w hout⟩
  · have hc0F : branchCond 0 (getSReg cDB .x5) (getSReg cDB .x0) = false := by
      rw [hregDB.2.1, hop3, gr_x0]
      rfl
    let cD1 := { cDB with pc := 0x9c4#32 }
    have hbr0' : CoreIoExec 0 [(0x9c0#32, .pure)] (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cD1 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc0F, cD1] using hbr0
    obtain ⟨cR1, trD1, hcmD1, hblkD1, hpcD1, hntD1, hnpD1, h5D1, h2D1, h10D1, h11D1, h12D1⟩ :=
      hStepDec 0x9c4 cert_bcDec1 cD1 3#32 2#32 rfl hntDB hnpDB
        ((getSReg_with_pc ..).trans (hregDB.2.1.trans (by rw [hop3]))) (by decide)
        ((getSReg_with_pc ..).trans hregDB.1) ((getSReg_with_pc ..).trans hregDB.2.2.1)
        ((getSReg_with_pc ..).trans hregDB.2.2.2.1) ((getSReg_with_pc ..).trans hregDB.2.2.2.2)
    have hbr1 := coreIoExec_branch_tgt 0 0x9c6 0 .x5 .x0 20 4 0x9da#32 0x9ca#32 cert_bcBr1
      (by decide) (by decide) (by decide) cR1 imF (hpcD1.trans (by decide)) hntD1 hnpD1 hldF
    have hc1F : branchCond 0 (getSReg cR1 .x5) (getSReg cR1 .x0) = false := by
      rw [h5D1, gr_x0]
      rfl
    let cD2 := { cR1 with pc := 0x9ca#32 }
    have hbr1' : CoreIoExec 0 [(0x9c6#32, .pure)] (fun c im => c = cR1 ∧ im = imF)
        (fun c im => c = cD2 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc1F, cD2] using hbr1
    obtain ⟨cR2, trD2, hcmD2, hblkD2, hpcD2, hntD2, hnpD2, h5D2, h2D2, h10D2, h11D2, h12D2⟩ :=
      hStepDec 0x9ca cert_bcDec2 cD2 2#32 1#32 rfl hntD1 hnpD1
        ((getSReg_with_pc ..).trans h5D1) (by decide)
        ((getSReg_with_pc ..).trans h2D1) ((getSReg_with_pc ..).trans h10D1)
        ((getSReg_with_pc ..).trans h11D1) ((getSReg_with_pc ..).trans h12D1)
    have hbr2 := coreIoExec_branch_tgt 0 0x9cc 0 .x5 .x0 18 4 0x9de#32 0x9d0#32 cert_bcBr2
      (by decide) (by decide) (by decide) cR2 imF (hpcD2.trans (by decide)) hntD2 hnpD2 hldF
    have hc2F : branchCond 0 (getSReg cR2 .x5) (getSReg cR2 .x0) = false := by
      rw [h5D2, gr_x0]
      rfl
    let cSb0 := { cR2 with pc := 0x9d0#32 }
    have hbr2' : CoreIoExec 0 [(0x9cc#32, .pure)] (fun c im => c = cR2 ∧ im = imF)
        (fun c im => c = cSb0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc2F, cSb0] using hbr2
    have hjSb := coreIoExec_jal_tgt 0 0x9d0 .x1 (c0RelI64 0x8 0x9d0) 4 0x8#32 0x9d4#32
      cert_bcJSub (by decide) (by decide) (by decide) cSb0 imF rfl hntD2 hnpD2 hldF
    let cJSb := { setSReg cSb0 .x1 0x9d4#32 with pc := 0x8#32 }
    obtain ⟨trSb, cSb, imSb, hcmSb, hexSb, hpcSb, hntSb, hnpSb, hldSb, hagSb, hrdSb, _, hspSb⟩ :=
      fe_sub_exec 0 (Or.inl rfl) cJSb imF (c0Slot d.val) (c0Slot s1.val) (c0Slot s2.val) 0x9d4#32
        (s s1) (s s2) (hsv s1 hms1).1 (hsv s2 (hms2 (by lia))).1
        (hsv s1 hms1).2 (hsv s2 (hms2 (by lia))).2 rfl
        ((setSReg_trapped ..).trans hntD2) ((setSReg_pendingWb ..).trans hnpD2) hldF
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans h10D2)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans h11D2)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans h12D2)
        ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
        (by lia) (by lia) (by lia) (by lia) (by lia) (hsmF s1)
        (by lia) (by lia) (hsmF s2)
    have hspSb' : getSReg cSb .x2 = c0Sp :=
      hspSb.trans <| (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
        (getSReg_with_pc ..).trans h2D2
    have hjBk := coreIoExec_jal_tgt 0 0x9d4 .x0 (c0RelI64 0x98c 0x9d4) 2 0x98c#32 0x9d6#32
      cert_bcBkSub (by decide) (by decide) (by decide) cSb imSb hpcSb hntSb hnpSb hldSb
    exact ⟨_, _, _, { setSReg cSb .x0 0x9d6#32 with pc := 0x98c#32 }, imSb,
      natToWords32_length ..,
      by
        rw [words32Nat_natToWords32_p256 (fpSub_lt ..)]
        exact fpSub_lt ..,
      by
        unfold c0BcInstrSpec
        rw [ite_eq_right hop15, ite_eq_right (by lia), ite_eq_right (by lia),
        ite_eq_right (by lia)],
      by simp only [commProj_append, hcmD1, hcmD2, hcmSb, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append],
      ct (ct (ct (ct (ct (ct (ct hbr0' hblkD1) hbr1') hblkD2) hbr2') hjSb) hexSb) hjBk, rfl,
      (setSReg_trapped ..).trans hntSb, (setSReg_pendingWb ..).trans hnpSb, hldSb,
      (getSReg_with_pc ..).trans hspSb', hrdSb, fun w _ hout => hagSb w hout⟩

private theorem c0_bc_loop_exec (ra : W32) (hraEv : ra &&& ~~~1#32 = ra) :
    ∀ (prog : List (BitVec 16)) (addr : Nat) (c0 : CSt) (im0 : Imem) (s : C0Slots)
      (m : Fin 8 → Bool),
      0x0d80 ≤ addr → addr + 2 * prog.length ≤ 0x0df8 → addr % 2 = 0 →
      (∀ i (hi : i < prog.length), rodataHalfAt 0 (addr + 2 * i) = prog[i]'hi) →
      (∀ hw ∈ prog, (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat)) →
      (∃ hw ∈ prog, (hw.toNat / 4096) % 16 = 15) →
      c0BcMaskOk prog m = true →
      s.validMask m → s.inMem im0 →
      im0.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra →
      im0.readWord ((c0Sp + 292#32).extractLsb' 2 10) = w32 addr →
      c0.pc = 0x98c#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 0 im0 → getSReg c0 .x2 = c0Sp →
      let (comm, sEnd) := c0BcProgSpec prog s
      ∃ tr c1 im1,
        commProj tr = comm ∧
        CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
        getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp ∧
        sEnd.validMask (c0BcMaskOut prog m) ∧ sEnd.inMem im1 ∧
        (∀ w : BitVec 10, (1008 ≤ w.toNat ∧ w.toNat < 1016) ∨ 1018 ≤ w.toNat →
          im1.readWord w = im0.readWord w) := by
  have h288L : isLocalWordAddr (c0Sp + 288#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h292S : isMegaStackWordAddr 0 (c0Sp + 292#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h292L : isLocalWordAddr (c0Sp + 292#32) := isMegaStackWordAddr_local h292S
  intro prog
  induction prog with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ ⟨_, hm, _⟩
    cases hm
  | cons hw rest ih =>
    intro addr c0 im0 s m hlo hhi heven hread hopM hterm hmOk hsv hsm hraM hptrM hpc hnt hnp hld hsp
    have hhwRd : (imemReadHalf im0 (w32 addr + 0#32)).zeroExtend 32 = hw.zeroExtend 32 := by
      congr 1
      rw [BitVec.add_zero]
      have h1 := c0_rodata_half_read hld hlo (by simp at hhi; lia) heven
      have h0 := hread 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h0
      exact h1.trans h0
    have hlocH : isLocalHalfAddr (w32 addr + 0#32) := by
      rw [BitVec.add_zero]; refine ⟨?_, ?_⟩ <;> simp only [BitVec.toNat_ofNat] <;> lia
    have ha2 : w32 addr + (2 : Int64).toBitVec.setWidth 32 = w32 (addr + 2) := by
      rw [i64w 2 2#32]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    let imF := im0.writeWord ((c0Sp + 292#32).extractLsb' 2 10) (w32 (addr + 2))
    let op := (hw.toNat / 4096) % 16
    have ⟨hsh12, hdEq, hs1Eq, hs2Eq⟩ := bc_hw_decode hw
    obtain ⟨cF, trF, hcmF, hblkF, hpcF, hntF, hnpF, hspF, h5F, h14F, h15F⟩ :=
      run_blk cert_bcFetch hpc hnt hnp hld (imF := imF)
        (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x5 = w32 op ∧
          getSReg c .x14 = hw.zeroExtend 32 ∧ getSReg c .x15 = 15#32)
        (pre_lw_val hsp (i64w 292 292#32) h292L hptrM <|
          pre_lhu (by sreg) (i64w 0 0#32) hlocH fun _ =>
          pre_addi (by sreg) rfl <|
          pre_sw (by sreg; exact hsp) (i64w 292 292#32) h292S fun _ => ⟨trivial, trivial, trivial⟩)
        (ev_lw hsp (i64w 292 292#32) hptrM <|
          ev_lhu (by sreg) (i64w 0 0#32) hhwRd <|
          ev_addi (by sreg) ha2 <|
          ev_sw (by sreg; exact hsp) (by sreg) (i64w 292 292#32) <|
          ev_srli (v := w32 op) (by sreg) (by rw [i64n 12 12]; exact hsh12) <|
          ev_addi (v := 15#32) (gr_x0 _) (by decide) <|
          ev_done ⟨by sreg; exact hsp, by sreg, by sreg, by sreg⟩)
    have hldF : MegaImemLoaded 0 imF := megaImemLoaded_writeWord_stack hld h292S
    have hagF : imemAgreeOutside im0 imF 1017 1018 :=
      imemAgreeOutside_writeWord_addr (a := c0Sp + 292#32) (by decide) (by decide) (by decide)
    have hbrEnd := coreIoExec_branch_tgt 0 0x9a0 0 .x5 .x15 66 4 0x9e2#32 0x9a4#32 cert_bcBrEnd
      (by decide) (by decide) (by decide) cF imF (hpcF.trans (by decide)) hntF hnpF hldF
    have hopIn : op ∈ ([0, 1, 2, 3, 15] : List Nat) := hopM hw List.mem_cons_self
    have hsmF : s.inMem imF := fun j => by
      have hS := c0Slot_toNat (k := j.val) (by lia)
      rw [readWords_eq_of_agreeOutside hagF (by lia) (by lia) (Or.inl (by lia)), hsm j]
    have hraF : imF.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
      rw [hagF _ (Or.inl (by decide)), hraM]
    have hptrF : imF.readWord ((c0Sp + 292#32).extractLsb' 2 10) = w32 (addr + 2) :=
      WordMem.readWord_writeWord_same ..
    by_cases hop15 : op = 15
    · have hbcNone : c0BcInstrSpec s hw = none := by unfold c0BcInstrSpec; exact ite_eq_left hop15
      dsimp only [c0BcProgSpec]
      rw [hbcNone]
      dsimp only
      have hcT : branchCond 0 (getSReg cF .x5) (getSReg cF .x15) = true := by
        rw [h5F, h15F, hop15]
        rfl
      let cE0 := { cF with pc := 0x9e2#32 }
      have hbr' : CoreIoExec 0 [(0x9a0#32, .pure)] (fun c im => c = cF ∧ im = imF)
          (fun c im => c = cE0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hcT, cE0] using hbrEnd
      obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, hraE, hspE⟩ :=
        run_blk cert_bcEpi (c := cE0) rfl hntF hnpF hldF
          (P := fun c => getSReg c .x1 = ra ∧ getSReg c .x2 = c0Sp)
          (pre_lw ((getSReg_with_pc ..).trans hspF) (i64w 288 288#32) h288L fun _ => trivial)
          (ev_lw ((getSReg_with_pc ..).trans hspF) (i64w 288 288#32) hraF <|
            ev_done ⟨gr_same _ rfl _ _,
              (gr_ne _ rfl _ _).trans ((getSReg_with_pc ..).trans hspF)⟩)
      have hrt := coreIoExec_jalr 0 0x9e6 .x1 cert_bcRet cE imF (hpcE.trans (by decide)) hntE hnpE
        hldF
        (by rw [hraE]; exact hraEv)
      refine ⟨_, { cE with pc := getSReg cE .x1 }, imF, ?_,
        ct (ct (ct hblkF hbr') hblkE) hrt, hraE, hntE, hnpE, hldF,
        (getSReg_with_pc ..).trans hraE, (getSReg_with_pc ..).trans hspE,
        by
          dsimp only [c0BcMaskOut]
          rw [ite_eq_left (show (hw.toNat / 4096) % 16 = 15 from hop15)]
          exact hsv,
        hsmF, fun w hw' => hagF w (by lia)⟩
      simp only [commProj_append, hcmF, hcmE, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append]
    · have hrestTerm : ∃ x ∈ rest, (x.toNat / 4096) % 16 = 15 := by
        rcases hterm with ⟨x, hx, h15⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact absurd h15 hop15
        · exact ⟨x, hx', h15⟩
      have hop0123 : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hopIn
        rcases hopIn with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact absurd h hop15
      have hcEndF : branchCond 0 (getSReg cF .x5) (getSReg cF .x15) = false := by
        rw [h5F, h15F]; rcases hop0123 with h | h | h | h <;> rw [h] <;> rfl
      let cDA0 := { cF with pc := 0x9a4#32 }
      have hbrEnd' : CoreIoExec 0 [(0x9a0#32, .pure)] (fun c im => c = cF ∧ im = imF)
          (fun c im => c = cDA0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hcEndF, cDA0] using hbrEnd
      let d : Fin 8 := ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩
      let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩
      let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩
      have hspDA0 : getSReg cDA0 .x2 = c0Sp := (getSReg_with_pc ..).trans hspF
      have h5DA0 : getSReg cDA0 .x5 = w32 op := (getSReg_with_pc ..).trans h5F
      have h14DA0 : getSReg cDA0 .x14 = hw.zeroExtend 32 := (getSReg_with_pc ..).trans h14F
      obtain ⟨cDA, trDA, hcmDA, hblkDA, hpcDA, hntDA, hnpDA, hspDA, h5DA, h14DA, h10DA, h11DA⟩ :=
        run_blk cert_bcDecA (c := cDA0) rfl hntF hnpF hldF
          (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x5 = w32 op ∧
            getSReg c .x14 = hw.zeroExtend 32 ∧
            getSReg c .x10 = c0Slot d.val ∧ getSReg c .x11 = c0Slot s1.val)
          ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
          (ev_andi h14DA0 (by rw [i64w 7 7#32]) <|
            ev_slli (by sreg) (by rw [i64n 5 5]) <|
            ev_add (by sreg) (by sreg; exact hspDA0) hdEq <|
            ev_srli (by sreg; exact h14DA0) (by rw [i64n 4 4]) <|
            ev_andi (by sreg) (by rw [i64w 7 7#32]) <|
            ev_slli (by sreg) (by rw [i64n 5 5]) <|
            ev_add (by sreg) (by sreg; exact hspDA0) hs1Eq <|
            ev_done ⟨by sreg; exact hspDA0, by sreg; exact h5DA0, by sreg; exact h14DA0,
              by sreg, by sreg⟩)
      obtain ⟨cDB, trDB, hcmDB, hblkDB, hpcDB, hntDB, hnpDB, hregDB⟩ :=
        run_blk cert_bcDecB (hpcDA.trans (by decide)) hntDA hnpDA hldF
          (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x5 = w32 op ∧
            getSReg c .x10 = c0Slot d.val ∧ getSReg c .x11 = c0Slot s1.val ∧
            getSReg c .x12 = c0Slot s2.val)
          ⟨trivial, trivial, trivial, trivial, trivial⟩
          (ev_srli h14DA (by rw [i64n 8 8]) <|
            ev_andi (by sreg) (by rw [i64w 7 7#32]) <|
            ev_slli (by sreg) (by rw [i64n 5 5]) <|
            ev_add (by sreg) (by sreg; exact hspDA) hs2Eq <|
            ev_done ⟨by sreg; exact hspDA, by sreg; exact h5DA, by sreg; exact h10DA,
              by sreg; exact h11DA, by sreg⟩)
      have hdN := c0Slot_toNat (k := d.val) (by lia)
      have hmStep : (if op = 1 then m s1 else m s1 && m s2) = true ∧
          c0BcMaskOk rest (fun i => if i = d then true else m i) = true := by
        unfold c0BcMaskOk at hmOk
        rw [ite_eq_right hop15] at hmOk
        simpa only [Bool.and_eq_true, op, d, s1, s2] using hmOk
      have hms1 : m s1 = true := by
        have h := hmStep.1
        by_cases h1 : op = 1
        · rwa [ite_eq_left h1] at h
        · rw [ite_eq_right h1, Bool.and_eq_true] at h
          exact h.1
      have hms2 : op ≠ 1 → m s2 = true := fun h1 => by
        have h := hmStep.1
        rw [ite_eq_right h1, Bool.and_eq_true] at h
        exact h.2
      obtain ⟨comm1, outWs, trOp, cOp, imOp, hoL, hoLt, hspec, hcmOp, hexOp, hpcOp, hntOp,
        hnpOp, hldOp, hspOp, hrdOp, hagOp⟩ :=
        c0_bc_dispatch_exec hw cDB imF s m hop0123 hms1 hms2 hsv hsmF
          (hpcDB.trans (by decide)) hntDB hnpDB hldF hregDB
      let m' : Fin 8 → Bool := fun i => if i = d then true else m i
      have hs'V : (setC0Slot s d outWs).validMask m' := fun i hi => by
        dsimp only [setC0Slot, m'] at hi ⊢
        split
        · exact ⟨hoL, hoLt⟩
        · rename_i hne
          rw [ite_eq_right hne] at hi
          exact hsv i hi
      have hs'M : (setC0Slot s d outWs).inMem imOp := fun i => by
        dsimp only [setC0Slot]
        by_cases hi : i = d
        · subst hi
          rw [ite_eq_left rfl]
          exact hrdOp
        · rw [ite_eq_right hi]
          have hiN := c0Slot_toNat (k := i.val) (by lia)
          have hne : i.val ≠ d.val := fun h => hi (Fin.ext h)
          rw [← hsmF i]
          apply List.ext_getElem (by simp [readWords_length])
          intro k hk _
          rw [readWords_length] at hk
          rw [readWords_getElem imOp _ 8 k hk (by lia), readWords_getElem imF _ 8 k hk (by lia)]
          have hwi : ((c0Slot i.val + w32 (4 * k)).extractLsb' 2 10).toNat =
              (c0Slot i.val).toNat / 4 + k := by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
              Nat.shiftRight_eq_div_pow]
            lia
          exact hagOp _ (by lia) (by lia)
      have hraOp : imOp.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
        have h1016 : ((c0Sp + 288#32).extractLsb' 2 10).toNat = 1016 := by decide
        rw [hagOp _ (by lia) (Or.inr (by lia)), hraF]
      have hptrOp : imOp.readWord ((c0Sp + 292#32).extractLsb' 2 10) = w32 (addr + 2) := by
        have h1017 : ((c0Sp + 292#32).extractLsb' 2 10).toNat = 1017 := by decide
        rw [hagOp _ (by lia) (Or.inr (by lia)), hptrF]
      rcases hrestSpec : c0BcProgSpec rest (setC0Slot s d outWs) with ⟨comm2, sEnd⟩
      obtain ⟨trR, c1, im1, hcmR, hexR, hpc1, hnt1, hnp1, hld1, h1_1, h2_1, hsv1, hsm1, hpresR⟩ :=
        by
        have h := ih (addr + 2) cOp imOp (setC0Slot s d outWs) m' (by lia)
          (by simp at hhi; lia) (by lia)
          (fun i hi => by
            have hr := hread (i + 1) (by simp; lia)
            simpa [show addr + 2 * (i + 1) = addr + 2 + 2 * i by lia] using hr)
          (fun x hx => hopM x (List.mem_cons_of_mem _ hx)) hrestTerm hmStep.2 hs'V hs'M
          hraOp hptrOp hpcOp hntOp hnpOp hldOp hspOp
        rw [hrestSpec] at h
        exact h
      dsimp only [c0BcProgSpec]
      rw [hspec]
      dsimp only
      rw [hrestSpec]
      refine ⟨_, c1, im1, ?_,
        ct (ct (ct (ct (ct hblkF hbrEnd') hblkDA) hblkDB) hexOp) hexR,
        hpc1, hnt1, hnp1, hld1, h1_1, h2_1,
        by
          dsimp only [c0BcMaskOut]
          rw [ite_eq_right (show (hw.toNat / 4096) % 16 ≠ 15 from hop15)]
          exact hsv1,
        hsm1, fun w hw' => by rw [hpresR w hw', hagOp w (by lia) (Or.inr (by lia)),
          hagF w (by lia)]⟩
      simp only [commProj_append, hcmF, hcmDA, hcmDB, hcmOp, hcmR, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append]

theorem c0_run_bc_masked_exec (prog : List (BitVec 16)) (addr : Nat) (c0 : CSt) (im0 : Imem)
    (ra : W32) (s : C0Slots) (m : Fin 8 → Bool)
    (hlo : 0x0d80 ≤ addr) (hhi : addr + 2 * prog.length ≤ 0x0df8) (heven : addr % 2 = 0)
    (hread : ∀ i (hi : i < prog.length), rodataHalfAt 0 (addr + 2 * i) = prog[i]'hi)
    (hopM : ∀ hw ∈ prog, (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat))
    (hterm : ∃ hw ∈ prog, (hw.toNat / 4096) % 16 = 15)
    (hmOk : c0BcMaskOk prog m = true)
    (hsv : s.validMask m) (hsm : s.inMem im0)
    (hpc : c0.pc = 0x984#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (h10 : getSReg c0 .x10 = w32 addr) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    let (comm, sEnd) := c0BcProgSpec prog s
    ∃ tr c1 im1,
      commProj tr = comm ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp ∧
      sEnd.validMask (c0BcMaskOut prog m) ∧ sEnd.inMem im1 ∧
      (∀ w : BitVec 10, (1008 ≤ w.toNat ∧ w.toNat < 1016) ∨ 1018 ≤ w.toNat →
        im1.readWord w = im0.readWord w) := by
  have h288S : isMegaStackWordAddr 0 (c0Sp + 288#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h292S : isMegaStackWordAddr 0 (c0Sp + 292#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let im0a := im0.writeWord ((c0Sp + 288#32).extractLsb' 2 10) ra
  let imP := im0a.writeWord ((c0Sp + 292#32).extractLsb' 2 10) (w32 addr)
  obtain ⟨cA, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, hsp0⟩ :=
    run_blk cert_bcPro hpc hnt hnp hld (imF := imP) (P := fun c => getSReg c .x2 = c0Sp)
      (pre_sw hsp (i64w 288 288#32) h288S fun _ =>
        pre_sw (by sreg; exact hsp) (i64w 292 292#32) h292S fun _ => trivial)
      (ev_sw hsp hra (i64w 288 288#32) <|
        ev_sw (by sreg; exact hsp) (by sreg; exact h10) (i64w 292 292#32) <|
        ev_done (by sreg; exact hsp))
  have hldP : MegaImemLoaded 0 imP :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld h288S) h292S
  have hag0a : imemAgreeOutside im0 im0a 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 288#32) (by decide) (by decide) (by decide)
  have hagP : imemAgreeOutside im0a imP 1017 1018 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 292#32) (by decide) (by decide) (by decide)
  have hsmP : s.inMem imP := fun j => by
    have hS := c0Slot_toNat (k := j.val) (by lia)
    rw [readWords_eq_of_agreeOutside hagP (by lia) (by lia) (Or.inl (by lia)),
      readWords_eq_of_agreeOutside hag0a (by lia) (by lia) (Or.inl (by lia)), hsm j]
  have hraP : imP.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
    rw [hagP _ (Or.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  have hptrP : imP.readWord ((c0Sp + 292#32).extractLsb' 2 10) = w32 addr :=
    WordMem.readWord_writeWord_same ..
  rcases hspec : c0BcProgSpec prog s with ⟨comm, sEnd⟩
  obtain ⟨trL, c1, im1, hcmL, hexL, hpc1, hnt1, hnp1, hld1, h1_1, h2_1, hsv1, hsm1, hpresL⟩ := by
    have h := c0_bc_loop_exec ra hraEv prog addr cA imP s m hlo hhi heven hread hopM hterm
      hmOk hsv hsmP hraP hptrP (hpc0.trans (by decide)) hnt0 hnp0 hldP hsp0
    rw [hspec] at h
    exact h
  dsimp only
  refine ⟨_, c1, im1, by rw [commProj_append, hcm0, hcmL]; rfl, ct hblk0 hexL,
    hpc1, hnt1, hnp1, hld1, h1_1, h2_1, hsv1, hsm1,
    fun w hw' => by rw [hpresL w hw', hagP w (by lia), hag0a w (by lia)]⟩

theorem c0_run_bc_exec (prog : List (BitVec 16)) (addr : Nat) (c0 : CSt) (im0 : Imem)
    (ra : W32) (s : C0Slots)
    (hlo : 0x0d80 ≤ addr) (hhi : addr + 2 * prog.length ≤ 0x0df8) (heven : addr % 2 = 0)
    (hread : ∀ i (hi : i < prog.length), rodataHalfAt 0 (addr + 2 * i) = prog[i]'hi)
    (hopM : ∀ hw ∈ prog, (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat))
    (hterm : ∃ hw ∈ prog, (hw.toNat / 4096) % 16 = 15)
    (hsv : s.valid) (hsm : s.inMem im0)
    (hpc : c0.pc = 0x984#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (h10 : getSReg c0 .x10 = w32 addr) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    let (comm, sEnd) := c0BcProgSpec prog s
    ∃ tr c1 im1,
      commProj tr = comm ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp ∧ sEnd.inMem im1 ∧
      (∀ w : BitVec 10, (1008 ≤ w.toNat ∧ w.toNat < 1016) ∨ 1018 ≤ w.toNat →
        im1.readWord w = im0.readWord w) := by
  have h := c0_run_bc_masked_exec prog addr c0 im0 ra s (fun _ => true)
    hlo hhi heven hread hopM hterm (c0BcMaskOk_all_true prog) (fun i _ => hsv i) hsm
    hpc hnt hnp hld hsp h10 hra hraEv
  dsimp only at h ⊢
  obtain ⟨tr, c1, im1, h1, h2, h3, h4, h5, h6, h7, h8, _, h9, h10⟩ := h
  exact ⟨tr, c1, im1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
