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
    · simp only [Bool.and_true, ite_self, Bool.true_and]; exact ih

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
  · rw [ite_eq_left h15] at h; cases h
  · rw [ite_eq_right h15] at h
    have hupd : ∀ (d : Fin 8) (x : Nat), x < p256 →
        (setC0Slot s d (natToWords32 8 x)).valid := fun d x hx i => by
      dsimp only [setC0Slot]; by_cases hi : i = d
      · rw [ite_eq_left hi]; exact ⟨natToWords32_length ..,
          by rw [words32Nat_natToWords32_p256 hx]; exact hx⟩
      · rw [ite_eq_right hi]; exact hv i
    by_cases h0 : (hw.toNat / 4096) % 16 = 0
    · rw [ite_eq_left h0] at h; cases h; exact hupd _ _ (montMul_lt ..)
    · rw [ite_eq_right h0] at h
      by_cases h1 : (hw.toNat / 4096) % 16 = 1
      · rw [ite_eq_left h1] at h; cases h; exact hupd _ _ (montMul_lt ..)
      · rw [ite_eq_right h1] at h
        by_cases h2 : (hw.toNat / 4096) % 16 = 2
        · rw [ite_eq_left h2] at h; cases h; exact hupd _ _ (fpAdd_lt ..)
        · rw [ite_eq_right h2] at h; cases h; exact hupd _ _ (fpSub_lt ..)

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
        rw [Nat.mul_comm]; exact Nat.div_add_mod b p256
      have heq : a % p256 + (p256 - b % p256) + b = a % p256 + (b / p256 + 1) * p256 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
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
      · rw [ite_eq_left h15, ite_eq_left h15]; trivial
      · rw [ite_eq_right h15, ite_eq_right h15]
        have hstepV : ∀ (d : Fin 8) (x : Nat), x < p256 →
            (setC0Slot s d (natToWords32 8 x)).valid ∧
            c0SlotsToFp (setC0Slot s d (natToWords32 8 x)) =
              setBcSlot (c0SlotsToFp s) d (toFp (fromMont x)) := fun d x hx => by
          refine ⟨fun i => ?_, funext fun i => ?_⟩
          · dsimp only [setC0Slot]; by_cases hi : i = d
            · rw [ite_eq_left hi]; exact ⟨natToWords32_length ..,
                by rw [words32Nat_natToWords32_p256 hx]; exact hx⟩
            · rw [ite_eq_right hi]; exact hv i
          · dsimp only [c0SlotsToFp, setC0Slot, setBcSlot]
            by_cases hi : i = d
            · rw [ite_eq_left hi, ite_eq_left hi, words32Nat_natToWords32_p256 hx]
            · rw [ite_eq_right hi, ite_eq_right hi]
        by_cases h0 : (hw.toNat / 4096) % 16 = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
          obtain ⟨hv', hfp⟩ := hstepV _ _ (montMul_lt _ _)
          refine ⟨hv', hfp.trans (congrArg (setBcSlot (c0SlotsToFp s) _) ?_)⟩
          rw [toFp_fromMont_montMul]; rfl
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases h1 : (hw.toNat / 4096) % 16 = 1
          · rw [ite_eq_left h1, ite_eq_left h1]
            obtain ⟨hv', hfp⟩ := hstepV _ _ (montMul_lt _ _)
            refine ⟨hv', hfp.trans (congrArg (setBcSlot (c0SlotsToFp s) _) ?_)⟩
            rw [toFp_fromMont_montMul]; rfl
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : (hw.toNat / 4096) % 16 = 2
            · rw [ite_eq_left h2, ite_eq_left h2]
              obtain ⟨hv', hfp⟩ := hstepV _ _ (fpAdd_lt _ _)
              refine ⟨hv', hfp.trans (congrArg (setBcSlot (c0SlotsToFp s) _) ?_)⟩
              rw [toFp_fromMont_fpAdd]; rfl
            · rw [ite_eq_right h2, ite_eq_right h2]
              obtain ⟨hv', hfp⟩ := hstepV _ _ (fpSub_lt _ _)
              refine ⟨hv', hfp.trans (congrArg (setBcSlot (c0SlotsToFp s) _) ?_)⟩
              rw [toFp_fromMont_fpSub]; rfl
    cases hc : c0BcInstrSpec s hw <;> cases he : evalBcInstr (c0SlotsToFp s) hw
    · exact ⟨hv, rfl⟩
    · rw [hc, he] at hstep; exact False.elim hstep
    · rw [hc, he] at hstep; exact False.elim hstep
    · rw [hc, he] at hstep
      dsimp only
      obtain ⟨hv2, hfp2⟩ := ih _ hstep.1
      rw [hstep.2] at hfp2
      exact ⟨hv2, hfp2⟩

private theorem c0_getSReg_x0_b (c : CSt) : getSReg c .x0 = 0#32 := rfl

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
  have hw13 : isWritableSReg .x13 = true := by decide
  rcases hwsEq : ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hwsEq] at hwsLen)
  have hstk : ∀ o : Nat, o % 4 = 0 → o < 32 → isMegaStackWordAddr 0 (dstPtr + w32 o) :=
    fun o h4 hlt => by
    have hadd : (dstPtr + w32 o).toNat = dstPtr.toNat + o := w32_add_nat_eq dstPtr o (by omega)
    exact ⟨by omega, by omega, by omega⟩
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
  have hag : ∀ (m : Imem) (o : Nat) (v : W32), o % 4 = 0 → o < 32 →
      imemAgreeOutside m (m.writeWord ((dstPtr + w32 o).extractLsb' 2 10) v)
        (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) := fun m o v h4 hlt => by
    have ha := w32_add_nat_eq dstPtr o (by omega)
    exact imemAgreeOutside_mono
      (imemAgreeOutside_writeWord_addr (a := dstPtr + w32 o)
        (lo := dstPtr.toNat / 4 + o / 4) (hi := dstPtr.toNat / 4 + o / 4 + 1)
        (by rw [ha]; omega) (by rw [ha]; omega) (by rw [ha]; omega))
      (by omega) (by omega)
  have hag1 : imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) :=
    imemAgreeOutside_trans (imemAgreeOutside_trans (imemAgreeOutside_trans
      (imemAgreeOutside_trans (imemAgreeOutside_trans (imemAgreeOutside_trans
        (imemAgreeOutside_trans (hag _ 0 _ (by decide) (by decide)) (hag _ 4 _ (by decide) (by
          decide)))
        (hag _ 8 _ (by decide) (by decide))) (hag _ 12 _ (by decide) (by decide)))
      (hag _ 16 _ (by decide) (by decide))) (hag _ 20 _ (by decide) (by decide)))
    (hag _ 24 _ (by decide) (by decide))) (hag _ 28 _ (by decide) (by decide))
  have hrd1 : readWords im1 dstPtr 8 = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    have hne : ∀ a b : Nat, a < 8 → b < 8 → a ≠ b →
        (dstPtr + w32 (4 * a)).extractLsb' 2 10 ≠ (dstPtr + w32 (4 * b)).extractLsb' 2 10 :=
      fun a b ha hb hab hEq => by
        have h1 := congrArg BitVec.toNat hEq
        have haN := w32_add_nat_eq dstPtr (4 * a) (by omega)
        have hbN := w32_add_nat_eq dstPtr (4 * b) (by omega)
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, hbN,
          Nat.shiftRight_eq_div_pow] at h1
        omega
    apply List.ext_getElem (by simp [readWords_length])
    intro i hi _
    rw [readWords_length] at hi
    rw [readWords_getElem im1 dstPtr 8 i hi hdHi]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    have hrwne : ∀ (m : Imem) (i j : BitVec 10) (v : W32), j ≠ i →
        (m.writeWord i v).readWord j = m.readWord j := fun m i j v h => by
      simp only [WordMem.readWord, WordMem.writeWord, List.lookup, beq_false_of_ne h]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [im1, imA, List.getElem_cons_zero]
      rw [hrwne _ _ _ _ (hne 0 7 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 0 6 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 0 5 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 0 4 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 0 3 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 0 2 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 0 1 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    · simp only [im1, imA, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hrwne _ _ _ _ (hne 1 7 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 1 6 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 1 5 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 1 4 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 1 3 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 1 2 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    · simp only [im1, imA, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hrwne _ _ _ _ (hne 2 7 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 2 6 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 2 5 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 2 4 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 2 3 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    · simp only [im1, imA, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hrwne _ _ _ _ (hne 3 7 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 3 6 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 3 5 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 3 4 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    · simp only [im1, imA, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hrwne _ _ _ _ (hne 4 7 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 4 6 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 4 5 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    · simp only [im1, imA, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hrwne _ _ _ _ (hne 5 7 (by decide) (by decide) (by decide)),
        hrwne _ _ _ _ (hne 5 6 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    · simp only [im1, imA, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hrwne _ _ _ _ (hne 6 7 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    · simp only [im1, imA, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [WordMem.readWord_writeWord_same]
  let c1 := { c0 with pc := ra }
  have hex : CoreIoExec 0 (c0Pop16Tr w0 w1 w2 w3 w4 w5 w6 w7)
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) := by
    apply CoreIoExec.elim_x13
    intro v
    let cv := setSReg c0 .x13 v
    have hpcv : cv.pc = 0x8b0#32 := by simp only [cv, setSReg_pc, hpc]
    have hntv : cv.trapped = false := by simp only [cv, setSReg_trapped, hnt]
    have hnpv : cv.pendingWb = none := by simp only [cv, setSReg_pendingWb, hnp]
    have h10v : getSReg cv .x10 = dstPtr := by
      simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10]
    have hrav : getSReg cv .x1 = ra := by
      simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hra]
    have hpA : MegaBlockPre 0 (pop8UnrollAOps 0x8b0 0) cv im0 [w0, w1, w2, w3] := by
      simp only [pop8UnrollAOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, h10v,
        i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32,
          i64w (12 : Int64) 12#32,
        List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true]
      exact ⟨⟨trivial, hstk 0 (by decide) (by decide)⟩, ⟨trivial, hstk 4 (by decide) (by decide)⟩,
        ⟨trivial, hstk 8 (by decide) (by decide)⟩, ⟨trivial, hstk 12 (by decide) (by decide)⟩,
        trivial⟩
    have hrunA := coreIoExec_of_megaBlock 0 4 0x8b0 (pop8UnrollAOps 0x8b0 0) cert_c0Pop16A_b
      cv im0 [w0, w1, w2, w3] hpcv hntv hnpv hld hpA
    dsimp only at hrunA
    let cvA := { cv with pc := 0x8c0#32 }
    have hcAEq : (evalMegaBlock (pop8UnrollAOps 0x8b0 0) cv im0 [w0, w1, w2, w3]).1 = cvA := by
      have hst : (((0x8b0#32 + 4#32) + 4#32) + 4#32) + 4#32 = 0x8c0#32 := by decide
      simp only [pop8UnrollAOps, evalMegaBlock, execMegaMini, hpcv, hst, cvA]
    have himAEq : (evalMegaBlock (pop8UnrollAOps 0x8b0 0) cv im0 [w0, w1, w2, w3]).2.1 = imA := by
      simp only [pop8UnrollAOps, evalMegaBlock, execMegaMini, getSReg_with_pc, h10v,
        List.headD, List.tail_cons, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32,
        i64w (8 : Int64) 8#32, i64w (12 : Int64) 12#32, imA]
    have hpB : MegaBlockPre 0 (pop8UnrollBOps 0x8b0 0) cvA imA [w4, w5, w6, w7] := by
      simp only [pop8UnrollBOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, cvA,
        h10v, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32,
        i64w (28 : Int64) 28#32, List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true]
      exact ⟨⟨trivial, hstk 16 (by decide) (by decide)⟩, ⟨trivial, hstk 20 (by decide) (by decide)⟩,
        ⟨trivial, hstk 24 (by decide) (by decide)⟩, ⟨trivial, hstk 28 (by decide) (by decide)⟩,
        trivial⟩
    have hrunB := coreIoExec_of_megaBlock 0 4 0x8c0 (pop8UnrollBOps 0x8b0 0) cert_c0Pop16B_b
      cvA imA [w4, w5, w6, w7] rfl hntv hnpv hldA hpB
    dsimp only at hrunB
    let cvB := { cv with pc := 0x8d0#32 }
    have hcBEq : (evalMegaBlock (pop8UnrollBOps 0x8b0 0) cvA imA [w4, w5, w6, w7]).1 = cvB := by
      have hst : (((0x8c0#32 + 4#32) + 4#32) + 4#32) + 4#32 = 0x8d0#32 := by decide
      simp only [pop8UnrollBOps, evalMegaBlock, execMegaMini, cvA, hst, cvB]
    have himBEq : (evalMegaBlock (pop8UnrollBOps 0x8b0 0) cvA imA [w4, w5, w6, w7]).2.1 = im1 := by
      simp only [pop8UnrollBOps, evalMegaBlock, execMegaMini, getSReg_with_pc, cvA, h10v,
        List.headD, List.tail_cons, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32,
        i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32, im1]
    have hret := coreIoExec_jalr 0 0x8d0 .x1 cert_c0Pop16Ret_b cvB im1 rfl hntv hnpv hld1
      (by rw [getSReg_with_pc, hrav]; exact hraEv)
    have htrEq :
        ((evalMegaBlock (pop8UnrollAOps 0x8b0 0) cv im0 [w0, w1, w2, w3]).2.2.2 ++
         (evalMegaBlock (pop8UnrollBOps 0x8b0 0) cvA imA [w4, w5, w6, w7]).2.2.2) ++
        [(0x8d0#32, .pure)] = c0Pop16Tr w0 w1 w2 w3 w4 w5 w6 w7 := rfl
    have hch1 : CoreIoExec 0 (evalMegaBlock (pop8UnrollAOps 0x8b0 0) cv im0 [w0, w1, w2, w3]).2.2.2
        (fun c im => c = cv ∧ im = im0) (fun c im => c = cvA ∧ im = imA) :=
      hrunA.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcAEq ▸ h.1, himAEq ▸ h.2.1⟩)
    have hch2 : CoreIoExec 0 (evalMegaBlock (pop8UnrollBOps 0x8b0 0) cvA imA [w4, w5, w6, w7]).2.2.2
        (fun c im => c = cvA ∧ im = imA) (fun c im => c = cvB ∧ im = im1) :=
      hrunB.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcBEq ▸ h.1, himBEq ▸ h.2.1⟩)
    have hch3 : CoreIoExec 0 [(0x8d0#32, .pure)] (fun c im => c = cvB ∧ im = im1)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) :=
      hret.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by
        rw [h.1, getSReg_with_pc, hrav]; simp only [cvB, cv, c1, setSReg_with_pc]⟩,
        h.2.1⟩)
    have hch := (hch1.trans hch2).trans hch3
    rwa [htrEq] at hch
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
  have hw13 : isWritableSReg .x13 = true := by decide
  let r0 := evalMegaBlock c0P0MulOps c0 im0 []
  have hblk := coreIoExec_of_megaBlock 0 3 0x942 c0P0MulOps cert_c0P0Mul c0 im0 [] hpc hnt hnp hld
    (by simp only [c0P0MulOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblk
  have hpc0 : r0.1.pc = 0x948#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hreg0 : getSReg r0.1 .x2 = c0Sp ∧ getSReg r0.1 .x1 = ra ∧ getSReg r0.1 .x10 = dstPtr ∧
      getSReg r0.1 .x11 = aPtr ∧ getSReg r0.1 .x12 = bPtr := by
    simp only [r0, c0P0MulOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp, hra, ha0, ha1, ha2, and_self]
  have hcm0 : commProj (evalMegaBlock c0P0MulOps c0 im0 []).2.2.2 = [.fifoPush 0 1#32] := by
    simp only [c0P0MulOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, c0_getSReg_x0_b, BitVec.zero_add, i64w (1 : Int64) 1#32,
      commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte]
  have hj := coreIoExec_jal_tgt 0 0x948 .x0 (c0RelI64 0x1c8 0x948) 2 0x1c8#32 0x94a#32 cert_c0P0MulJ
    (by decide) (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
  let cJ := { setSReg r0.1 .x0 0x94a#32 with pc := 0x1c8#32 }
  obtain ⟨trM, c1, im1, hcmM, hexM, hrest⟩ :=
    c0_fe_mul_2c_master_exec cJ im0 dstPtr aPtr bPtr c0Sp ra as bs haLen hbLen haLt hbLt
      rfl (by simp only [cJ, setSReg_trapped, hnt0]) (by simp only [cJ, setSReg_pendingWb, hnp0])
      hld (by rw [getSReg_with_pc]; exact hreg0.1) (by rw [getSReg_with_pc]; exact hreg0.2.1) hraEv
      (by rw [getSReg_with_pc]; exact hreg0.2.2.1) (by rw [getSReg_with_pc]; exact hreg0.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hreg0.2.2.2.2) (by decide) (by decide) (by decide)
      hdLo hd4 hdHi ha4 haHi haRd haDisj hb4 hbHi hbRd hbDisj
  refine ⟨_, c1, im1, ?_,
    (hblk.trans (hj.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), hrest⟩
  simp only [commProj_append, hcm0, show commProj [(0x948#32, .pure)] = [] from rfl, hcmM,
    List.nil_append, List.append_assoc, c0P0MulComm, c0MulMasterComm]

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
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  let r0 := evalMegaBlock c0P0SqrOps c0 im0 []
  have hblk := coreIoExec_of_megaBlock 0 4 0x940 c0P0SqrOps cert_c0P0Sqr c0 im0 [] hpc hnt hnp hld
    (by simp only [c0P0SqrOps, c0P0MulOps, List.cons_append, List.nil_append, MegaBlockPre,
      MegaMiniPre, and_self])
  dsimp only at hblk
  have hpc0 : r0.1.pc = 0x948#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hreg0 : getSReg r0.1 .x2 = c0Sp ∧ getSReg r0.1 .x1 = ra ∧ getSReg r0.1 .x10 = dstPtr ∧
      getSReg r0.1 .x11 = aPtr ∧ getSReg r0.1 .x12 = aPtr := by
    simp only [r0, c0P0SqrOps, c0P0MulOps, List.cons_append, List.nil_append, evalMegaBlock,
      execMegaMini, evalMegaBinOp, getSReg_with_pc, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c0_getSReg_x0_b, BitVec.zero_add,
      hsp, hra, ha0, ha1, and_self]
  have hcm0 : commProj (evalMegaBlock c0P0SqrOps c0 im0 []).2.2.2 = [.fifoPush 0 1#32] := by
    simp only [c0P0SqrOps, c0P0MulOps, List.cons_append, List.nil_append, evalMegaBlock,
      execMegaMini, evalMegaImmOp, getSReg_with_pc, getSReg_setSReg_same _ hw13, c0_getSReg_x0_b,
      BitVec.zero_add, i64w (1 : Int64) 1#32, commProj, BioIoOp.isComm, Bool.false_eq_true,
      ↓reduceIte]
  have hj := coreIoExec_jal_tgt 0 0x948 .x0 (c0RelI64 0x1c8 0x948) 2 0x1c8#32 0x94a#32 cert_c0P0MulJ
    (by decide) (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
  let cJ := { setSReg r0.1 .x0 0x94a#32 with pc := 0x1c8#32 }
  obtain ⟨trM, c1, im1, hcmM, hexM, hrest⟩ :=
    c0_fe_mul_2c_master_exec cJ im0 dstPtr aPtr aPtr c0Sp ra as as haLen haLen haLt haLt
      rfl (by simp only [cJ, setSReg_trapped, hnt0]) (by simp only [cJ, setSReg_pendingWb, hnp0])
      hld (by rw [getSReg_with_pc]; exact hreg0.1) (by rw [getSReg_with_pc]; exact hreg0.2.1) hraEv
      (by rw [getSReg_with_pc]; exact hreg0.2.2.1) (by rw [getSReg_with_pc]; exact hreg0.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hreg0.2.2.2.2) (by decide) (by decide) (by decide)
      hdLo hd4 hdHi ha4 haHi haRd haDisj ha4 haHi haRd haDisj
  refine ⟨_, c1, im1, ?_,
    (hblk.trans (hj.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), hrest⟩
  simp only [commProj_append, hcm0, show commProj [(0x948#32, .pure)] = [] from rfl, hcmM,
    List.nil_append, List.append_assoc, c0P0MulComm, c0MulMasterComm]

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
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h288S : isMegaStackWordAddr 0 (c0Sp + 288#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h288L : isLocalWordAddr (c0Sp + 288#32) := isMegaStackWordAddr_local h288S
  let ops := c0FetchOps pc opI
  let r0 := evalMegaBlock ops c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 4 pc ops hpre c0 im0 [] hpc hnt hnp hld
    (by simp only [ops, c0FetchOps, MegaBlockPre, MegaMiniPre, hsp, i64w (288 : Int64) 288#32,
      h288S, and_self])
  dsimp only at hblk0
  let imP := im0.writeWord ((c0Sp + 288#32).extractLsb' 2 10) ra
  have himP : r0.2.1 = imP := by
    simp only [r0, ops, c0FetchOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp, hra,
      i64w (288 : Int64) 288#32, imP]
  have hldP : MegaImemLoaded 0 imP := megaImemLoaded_writeWord_stack hld h288S
  have hagP : imemAgreeOutside im0 imP 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 288#32) (by decide) (by decide) (by decide)
  have hpc0 : r0.1.pc = w32 (pc + 10) := by
    rw [evalMegaBlock_pc, hpc]; exact hpc10
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hreg0 : getSReg r0.1 .x2 = c0Sp ∧ getSReg r0.1 .x10 = dstPtr := by
    simp only [r0, ops, c0FetchOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp, h10, and_self]
  have hcm0 : commProj (evalMegaBlock ops c0 im0 []).2.2.2 =
      [.fifoPush 0 opW, .fifoPush 0 idW] := by
    simp only [ops, c0FetchOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c0_getSReg_x0_b, BitVec.zero_add,
      hop, h11, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte]
  have hjW := coreIoExec_jal_tgt 0 (pc + 10) .x1 (c0RelI64 0x89c (pc + 10)) 2 0x89c#32
    (w32 (pc + 12)) hjw hpc12 htw (by decide) r0.1 imP hpc0 hnt0 hnp0 hldP
  let cJW := { setSReg r0.1 .x1 (w32 (pc + 12)) with pc := 0x89c#32 }
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hfrW⟩ :=
    c0_wait_c1_exec cJW imP (w32 (pc + 12)) rfl (by simp only [cJW, setSReg_trapped, hnt0])
      (by simp only [cJW, setSReg_pendingWb, hnp0]) hldP
      (by simp only [cJW, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hev12
  have hspW : getSReg cW .x2 = c0Sp := by
    rw [hfrW .x2 (by decide) (by decide)]
    simp only [cJW, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hreg0.1]
  have h10W : getSReg cW .x10 = dstPtr := by
    rw [hfrW .x10 (by decide) (by decide)]
    simp only [cJW, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hreg0.2]
  let cJP := { setSReg cW .x1 (w32 (pc + 14)) with pc := 0x8b0#32 }
  have hjP : CoreIoExec 0 [(w32 (pc + 12), .pure)]
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = imP)
      (fun c im => (∃ v, c = setSReg cJP .x13 v) ∧ im = imP) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 (pc + 12) .x1 (c0RelI64 0x8b0 (pc + 12)) 2 0x8b0#32
      (w32 (pc + 14)) hjp hpc14 htp (by decide) (setSReg cW .x13 v) imP
      (by simp only [setSReg_pc, hpcW]) (by simp only [setSReg_trapped, hntW])
      (by simp only [setSReg_pendingWb, hnpW]) hldP
    exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by
      rw [h.1, c0_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
  have hdHi4 : dstPtr.toNat + 32 ≤ 0x1000 := by
    have h288 : (c0Sp + 288#32).toNat = 4064 := by decide
    omega
  obtain ⟨trP, cP, im1, hcmP, hexP, hpcP, hntP, hnpP, hld1, hag1, hrd1, hfrP⟩ :=
    c0_pop8_x16_x13_exec cJP imP dstPtr (w32 (pc + 14)) ws hwsL rfl
      (by simp only [cJP, setSReg_trapped, hntW]) (by simp only [cJP, setSReg_pendingWb, hnpW])
      hldP (by simp only [cJP, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hev14
      (by simp only [cJP, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h10W])
      hdLo hd4 hdHi4
  have hspP : getSReg cP .x2 = c0Sp := by
    rw [hfrP .x2]
    simp only [cJP, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspW]
  let cJA := { setSReg cP .x1 (w32 (pc + 16)) with pc := 0x8a8#32 }
  have hjA : CoreIoExec 0 [(w32 (pc + 14), .pure)]
      (fun c im => (∃ v, c = setSReg cP .x13 v) ∧ im = im1)
      (fun c im => (∃ v, c = setSReg cJA .x13 v) ∧ im = im1) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 (pc + 14) .x1 (c0RelI64 0x8a8 (pc + 14)) 2 0x8a8#32
      (w32 (pc + 16)) hja hpc16 hta (by decide) (setSReg cP .x13 v) im1
      (by simp only [setSReg_pc, hpcP]) (by simp only [setSReg_trapped, hntP])
      (by simp only [setSReg_pendingWb, hnpP]) hld1
    exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by
      rw [h.1, c0_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
  obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hfrA⟩ :=
    c0_ack_c1_exec cJA im1 (w32 (pc + 16)) rfl (by simp only [cJA, setSReg_trapped, hntP])
      (by simp only [cJA, setSReg_pendingWb, hnpP]) hld1
      (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hev16
  have hspA : getSReg cA .x2 = c0Sp := by
    rw [hfrA .x2 (by decide)]
    simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspP]
  have hra1 : im1.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
    have h1016 : ((c0Sp + 288#32).extractLsb' 2 10).toNat = 1016 := by decide
    have h288N : (c0Sp + 288#32).toNat = 4064 := by decide
    rw [hag1 _ (Or.inr (by omega))]
    exact WordMem.readWord_writeWord_same ..
  let epiOps : List (Nat × MegaMiniOp × Nat) := [(pc + 16, .lw .x1 .x2 288, 4)]
  let rE := evalMegaBlock epiOps cA im1 []
  have hblkE := coreIoExec_of_megaBlock 0 1 (pc + 16) epiOps hepi cA im1 [] hpcA hntA hnpA hld1
    (by simp only [epiOps, MegaBlockPre, MegaMiniPre, hspA, i64w (288 : Int64) 288#32, h288L,
      and_self])
  dsimp only at hblkE
  have hpcE : rE.1.pc = w32 (pc + 20) := by rw [evalMegaBlock_pc, hpcA]; exact hpc20
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntA
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpA
  have hregE : getSReg rE.1 .x1 = ra ∧ getSReg rE.1 .x2 = c0Sp := by
    simp only [rE, epiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspA, i64w (288 : Int64) 288#32,
      hra1, and_self]
  have hrt := coreIoExec_jalr 0 (pc + 20) .x1 hret rE.1 im1 hpcE hntE hnpE hld1
    (by rw [hregE.1]; exact hraEv)
  have hblk0' : CoreIoExec 0 (evalMegaBlock ops c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = r0.1 ∧ im = imP) :=
    hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himP ▸ h.2.1⟩)
  have hrun := (((((((hblk0'.trans hjW).trans
    (hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hjP).trans hexP).trans
    hjA).trans hexA).trans (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hrt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, im1, ?_, hrun, hregE.1, hntE, hnpE, hld1,
    fun idx hne hout => (hag1 idx hout).trans (hagP idx (by omega)), hrd1,
    by rw [getSReg_with_pc]; exact hregE.1, by rw [getSReg_with_pc]; exact hregE.2⟩
  simp only [commProj_append, hcm0, show commProj [(w32 (pc + 10), .pure)] = [] from rfl,
    hcmW, show commProj [(w32 (pc + 12), .pure)] = [] from rfl, hcmP,
    show commProj [(w32 (pc + 14), .pure)] = [] from rfl, hcmA,
    show commProj (evalMegaBlock epiOps cA im1 []).2.2.2 = [] from rfl,
    show commProj [(w32 (pc + 20), .pure)] = [] from rfl,
    List.nil_append, List.append_nil, List.append_assoc, c0FetchComm]
  rfl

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
  have hw13 : isWritableSReg .x13 = true := by decide
  let r0 := evalMegaBlock c0StOvlOps c0 im0 []
  have hblk := coreIoExec_of_megaBlock 0 3 0x964 c0StOvlOps cert_c0StOvl c0 im0 [] hpc hnt hnp hld
    (by simp only [c0StOvlOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblk
  have hpc0 : r0.1.pc = 0x96a#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hreg0 : getSReg r0.1 .x1 = ra ∧ getSReg r0.1 .x2 = c0Sp ∧ getSReg r0.1 .x10 = srcPtr := by
    simp only [r0, c0StOvlOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hra, hsp, h10, and_self]
  have hcm0 : commProj (evalMegaBlock c0StOvlOps c0 im0 []).2.2.2 =
      [.fifoPush 0 5#32, .fifoPush 0 slotW] := by
    simp only [c0StOvlOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c0_getSReg_x0_b, BitVec.zero_add,
      i64w (5 : Int64) 5#32, h11, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte]
  have hj := coreIoExec_jal_tgt 0 0x96a .x0 (c0RelI64 0x8d4 0x96a) 2 0x8d4#32 0x96c#32 cert_c0StOvlJ
    (by decide) (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
  let cJ := { setSReg r0.1 .x0 0x96c#32 with pc := 0x8d4#32 }
  obtain ⟨trP, c1, hcmP, hexP, hpc1, hnt1, hnp1, hfrP⟩ :=
    c0_push8_x16_exec cJ im0 srcPtr ra ws hwsL rfl
      (by simp only [cJ, setSReg_trapped, hnt0]) (by simp only [cJ, setSReg_pendingWb, hnp0]) hld
      (by rw [getSReg_with_pc]; exact hreg0.1) hraEv
      (by rw [getSReg_with_pc]; exact hreg0.2.2) hs4 hsHi hsRd
  refine ⟨_, c1, ?_,
    (hblk.trans (hj.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1,
    by rw [hfrP .x1 (by decide), getSReg_with_pc]; exact hreg0.1,
    by rw [hfrP .x2 (by decide), getSReg_with_pc]; exact hreg0.2.1⟩
  simp only [commProj_append, hcm0, show commProj [(0x96a#32, .pure)] = [] from rfl, hcmP,
    List.nil_append, List.append_assoc, c0StOvlComm]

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
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hslot : ∀ n : Nat, n < 8 → ((w32 n <<< 5) + c0Sp) = c0Slot n := fun n hn => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      c0Slot_toNat (by omega)]
    have hspN : c0Sp.toNat = 0x0ec0 := by decide
    rw [hspN]; omega
  have hand7 : ∀ x : W32, x &&& 7#32 = w32 (x.toNat % 8) := fun x => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7#32 : W32).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    have h8 : x.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
    omega
  have hsh : ∀ k : Nat, (hw.zeroExtend 32).ushiftRight k = w32 (hw.toNat / 2 ^ k) := fun k => by
    apply BitVec.eq_of_toNat_eq
    rw [show (hw.zeroExtend 32).ushiftRight k = (hw.zeroExtend 32) >>> k from rfl,
      BitVec.toNat_ushiftRight, hwN, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hd : hw.toNat / 2 ^ k < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
    exact (Nat.mod_eq_of_lt hd).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsh 12]; congr 1; omega
  · rw [hand7, hwN]; exact hslot _ (Nat.mod_lt _ (by decide))
  · rw [hsh 4, hand7, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show hw.toNat / 2 ^ 4 < 2 ^ 32 by
        rw [show (2 : Nat) ^ 4 = 16 from rfl]; omega)]
    exact hslot _ (Nat.mod_lt _ (by decide))
  · rw [hsh 8, hand7, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show hw.toNat / 2 ^ 8 < 2 ^ 32 by
        rw [show (2 : Nat) ^ 8 = 256 from rfl]; omega)]
    exact hslot _ (Nat.mod_lt _ (by decide))

private theorem c0_bc_dispatch_exec (hw : BitVec 16) (cDB : CSt) (imF : Imem)
    (s : C0Slots) (m : Fin 8 → Bool)
    (hop0123 : (hw.toNat / 4096) % 16 = 0 ∨ (hw.toNat / 4096) % 16 = 1 ∨
      (hw.toNat / 4096) % 16 = 2 ∨ (hw.toNat / 4096) % 16 = 3)
    (hms1 : m ⟨(hw.toNat / 16) % 8, by omega⟩ = true)
    (hms2 : (hw.toNat / 4096) % 16 ≠ 1 → m ⟨(hw.toNat / 256) % 8, by omega⟩ = true)
    (hsv : s.validMask m) (hsmF : s.inMem imF)
    (hpcDB : cDB.pc = 0x9c0#32) (hntDB : cDB.trapped = false) (hnpDB : cDB.pendingWb = none)
    (hldF : MegaImemLoaded 0 imF)
    (hregDB : getSReg cDB .x2 = c0Sp ∧ getSReg cDB .x5 = w32 ((hw.toNat / 4096) % 16) ∧
      getSReg cDB .x10 = c0Slot (hw.toNat % 8) ∧
      getSReg cDB .x11 = c0Slot ((hw.toNat / 16) % 8) ∧
      getSReg cDB .x12 = c0Slot ((hw.toNat / 256) % 8)) :
    let d : Fin 8 := ⟨hw.toNat % 8, by omega⟩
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
  let d : Fin 8 := ⟨hw.toNat % 8, by omega⟩
  let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, by omega⟩
  let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, by omega⟩
  change op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 at hop0123
  change getSReg cDB .x2 = c0Sp ∧ getSReg cDB .x5 = w32 op ∧
    getSReg cDB .x10 = c0Slot d.val ∧ getSReg cDB .x11 = c0Slot s1.val ∧
    getSReg cDB .x12 = c0Slot s2.val at hregDB
  have hop15 : op ≠ 15 := by omega
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hdN := c0Slot_toNat (k := d.val) (by omega)
  have hs1N := c0Slot_toNat (k := s1.val) (by omega)
  have hs2N := c0Slot_toNat (k := s2.val) (by omega)
  have hImg : megaImageBytes 0 = 3576 := by decide
  have hspN : c0Sp.toNat = 0x0ec0 := by decide
  have hFinish : ∀ (comm1 : List BioIoOp) (outWs : L32) (trOp : IoTr) (cOp : CSt) (imOp : Imem),
      outWs.length = 8 → words32Nat outWs < p256 →
      c0BcInstrSpec s hw = some (comm1, setC0Slot s d outWs) →
      commProj trOp = comm1 →
      CoreIoExec 0 trOp (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cOp ∧ im = imOp ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) →
      cOp.pc = 0x98c#32 → cOp.trapped = false → cOp.pendingWb = none →
      MegaImemLoaded 0 imOp → getSReg cOp .x2 = c0Sp →
      readWords imOp (c0Slot d.val) 8 = outWs →
      (∀ w : BitVec 10, (944 ≤ w.toNat) →
        (w.toNat < (c0Slot d.val).toNat / 4 ∨ (c0Slot d.val).toNat / 4 + 8 ≤ w.toNat) →
        imOp.readWord w = imF.readWord w) →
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
          imOp.readWord w = imF.readWord w) :=
    fun comm1 outWs trOp cOp imOp hoL hoLt hspec hcmOp hexOp hpcOp hntOp hnpOp hldOp hspOp
      hrdOp hagOp =>
      ⟨comm1, outWs, trOp, cOp, imOp, hoL, hoLt, hspec, hcmOp, hexOp, hpcOp, hntOp, hnpOp, hldOp,
        hspOp, hrdOp, hagOp⟩
  -- Dispatch on op ∈ {0, 1, 2, 3}
  have hbr0 := coreIoExec_branch_tgt 0 0x9c0 0 .x5 .x0 22 4 0x9d6#32 0x9c4#32 cert_bcBr0
    (by decide) (by decide) (by decide) cDB imF hpcDB hntDB hnpDB hldF
  rcases hop0123 with hop0 | hop1 | hop2 | hop3
  · -- op = 0: mul
    have hc0T : branchCond 0 (getSReg cDB .x5) (getSReg cDB .x0) = true := by
      rw [hregDB.2.1, hop0, c0_getSReg_x0_b]; rfl
    let cM0 := { cDB with pc := 0x9d6#32 }
    have hbr0' : CoreIoExec 0 [(0x9c0#32, .pure)] (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cM0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc0T, cM0] using hbr0
    have hjM := coreIoExec_jal_tgt 0 0x9d6 .x1 (c0RelI64 0x942 0x9d6) 2 0x942#32 0x9d8#32
      cert_bcJMul (by decide) (by decide) (by decide) cM0 imF rfl hntDB hnpDB hldF
    let cJM := { setSReg cM0 .x1 0x9d8#32 with pc := 0x942#32 }
    obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hagM, hrdM, _, hspM⟩ :=
      c0_p0_mul_exec cJM imF (c0Slot d.val) (c0Slot s1.val) (c0Slot s2.val) 0x9d8#32
        (s s1) (s s2) (hsv s1 hms1).1 (hsv s2 (hms2 (by omega))).1
        (hsv s1 hms1).2 (hsv s2 (hms2 (by omega))).2 rfl
        (by simp only [cJM, cM0, setSReg_trapped, hntDB])
        (by simp only [cJM, cM0, setSReg_pendingWb, hnpDB]) hldF
        (by simp only [cJM, cM0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregDB.1])
        (by simp only [cJM, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
        (by simp only [cJM, cM0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregDB.2.2.1])
        (by simp only [cJM, cM0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregDB.2.2.2.1])
        (by simp only [cJM, cM0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregDB.2.2.2.2])
        (by omega) (by omega) (by omega) (by omega) (by omega) (hsmF s1) (Or.inr (by omega))
        (by omega) (by omega) (hsmF s2) (Or.inr (by omega))
    have hjBk := coreIoExec_jal_tgt 0 0x9d8 .x0 (c0RelI64 0x98c 0x9d8) 2 0x98c#32 0x9da#32
      cert_bcBkMul (by decide) (by decide) (by decide) cM imM hpcM hntM hnpM hldM
    have hspec0 : c0BcInstrSpec s hw =
        some (c0P0MulComm (s s1) (s s2),
          setC0Slot s d (natToWords32 8 (montMul (words32Nat (s s1)) (words32Nat (s s2))))) := by
      unfold c0BcInstrSpec; rw [ite_eq_right hop15, ite_eq_left hop0]
    exact hFinish _ _ _ { setSReg cM .x0 0x9da#32 with pc := 0x98c#32 } imM
      (natToWords32_length ..)
      (by rw [words32Nat_natToWords32_p256 (montMul_lt ..)]; exact montMul_lt ..)
      hspec0 (by simp only [commProj_append, show commProj [(0x9c0#32, .pure)] = [] from rfl,
        show commProj [(0x9d6#32, .pure)] = [] from rfl, hcmM,
        show commProj [(0x9d8#32, .pure)] = [] from rfl, List.nil_append, List.append_nil])
      (((hbr0'.trans (hjM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjBk.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
      rfl (by simp only [setSReg_trapped, hntM]) (by simp only [setSReg_pendingWb, hnpM]) hldM
      (by rw [getSReg_with_pc]; exact hspM) hrdM
      (fun w hw944 hout => hagM w (Or.inr (by omega)) hout)
  · -- op = 1: sqr
    have hc0F : branchCond 0 (getSReg cDB .x5) (getSReg cDB .x0) = false := by
      rw [hregDB.2.1, hop1, c0_getSReg_x0_b]; rfl
    let cD1 := { cDB with pc := 0x9c4#32 }
    have hbr0' : CoreIoExec 0 [(0x9c0#32, .pure)] (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cD1 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc0F, cD1] using hbr0
    let dec1Ops : List (Nat × MegaMiniOp × Nat) := [(0x9c4, .imm .addi .x5 .x5 (-1), 2)]
    let rD1 := evalMegaBlock dec1Ops cD1 imF []
    have hblkD1 := coreIoExec_of_megaBlock 0 1 0x9c4 dec1Ops cert_bcDec1 cD1 imF []
      rfl hntDB hnpDB hldF (by simp only [dec1Ops, MegaBlockPre, MegaMiniPre, and_self])
    dsimp only at hblkD1
    have hpcD1 : rD1.1.pc = 0x9c6#32 := by rw [evalMegaBlock_pc]; dsimp [cD1]; decide
    have hntD1 : rD1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDB
    have hnpD1 : rD1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDB
    have h5D1 : getSReg rD1.1 .x5 = 0#32 := by
      simp only [rD1, dec1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_same _ hw5, cD1, hregDB.2.1, hop1]; decide
    have hbr1 := coreIoExec_branch_tgt 0 0x9c6 0 .x5 .x0 20 4 0x9da#32 0x9ca#32 cert_bcBr1
      (by decide) (by decide) (by decide) rD1.1 imF hpcD1 hntD1 hnpD1 hldF
    have hc1T : branchCond 0 (getSReg rD1.1 .x5) (getSReg rD1.1 .x0) = true := by
      rw [h5D1, c0_getSReg_x0_b]; rfl
    let cS0 := { rD1.1 with pc := 0x9da#32 }
    have hbr1' : CoreIoExec 0 [(0x9c6#32, .pure)] (fun c im => c = rD1.1 ∧ im = imF)
        (fun c im => c = cS0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc1T, cS0] using hbr1
    have hjS := coreIoExec_jal_tgt 0 0x9da .x1 (c0RelI64 0x940 0x9da) 2 0x940#32 0x9dc#32
      cert_bcJSqr (by decide) (by decide) (by decide) cS0 imF rfl hntD1 hnpD1 hldF
    let cJS := { setSReg cS0 .x1 0x9dc#32 with pc := 0x940#32 }
    have hregD1 : getSReg rD1.1 .x2 = c0Sp ∧ getSReg rD1.1 .x10 = c0Slot d.val ∧
        getSReg rD1.1 .x11 = c0Slot s1.val := by
      simp only [rD1, dec1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte, cD1, hregDB.1, hregDB.2.2.1,
        hregDB.2.2.2.1, and_self]
    obtain ⟨trS, cS, imS, hcmS, hexS, hpcS, hntS, hnpS, hldS, hagS, hrdS, _, hspS⟩ :=
      c0_p0_sqr_exec cJS imF (c0Slot d.val) (c0Slot s1.val) 0x9dc#32 (s s1)
        (hsv s1 hms1).1 (hsv s1 hms1).2 rfl (by simp only [cJS, cS0, setSReg_trapped, hntD1])
        (by simp only [cJS, cS0, setSReg_pendingWb, hnpD1]) hldF
        (by simp only [cJS, cS0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregD1.1])
        (by simp only [cJS, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
        (by simp only [cJS, cS0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregD1.2.1])
        (by simp only [cJS, cS0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregD1.2.2])
        (by omega) (by omega) (by omega) (by omega) (by omega) (hsmF s1) (Or.inr (by omega))
    have hjBk := coreIoExec_jal_tgt 0 0x9dc .x0 (c0RelI64 0x98c 0x9dc) 2 0x98c#32 0x9de#32
      cert_bcBkSqr (by decide) (by decide) (by decide) cS imS hpcS hntS hnpS hldS
    have hspec1 : c0BcInstrSpec s hw =
        some (c0P0MulComm (s s1) (s s1),
          setC0Slot s d (natToWords32 8 (montMul (words32Nat (s s1)) (words32Nat (s s1))))) := by
      unfold c0BcInstrSpec; rw [ite_eq_right hop15, ite_eq_right (by omega), ite_eq_left hop1]
    exact hFinish _ _ _ { setSReg cS .x0 0x9de#32 with pc := 0x98c#32 } imS
      (natToWords32_length ..)
      (by rw [words32Nat_natToWords32_p256 (montMul_lt ..)]; exact montMul_lt ..)
      hspec1 (by simp only [commProj_append, show commProj [(0x9c0#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock dec1Ops cD1 imF []).2.2.2 = [] from rfl,
        show commProj [(0x9c6#32, .pure)] = [] from rfl,
        show commProj [(0x9da#32, .pure)] = [] from rfl, hcmS,
        show commProj [(0x9dc#32, .pure)] = [] from rfl, List.nil_append, List.append_nil])
      (((((hbr0'.trans (hblkD1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjBk.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
      rfl (by simp only [setSReg_trapped, hntS]) (by simp only [setSReg_pendingWb, hnpS]) hldS
      (by rw [getSReg_with_pc]; exact hspS) hrdS
      (fun w hw944 hout => hagS w (Or.inr (by omega)) hout)
  · -- op = 2: add
    have hc0F : branchCond 0 (getSReg cDB .x5) (getSReg cDB .x0) = false := by
      rw [hregDB.2.1, hop2, c0_getSReg_x0_b]; rfl
    let cD1 := { cDB with pc := 0x9c4#32 }
    have hbr0' : CoreIoExec 0 [(0x9c0#32, .pure)] (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cD1 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc0F, cD1] using hbr0
    let dec1Ops : List (Nat × MegaMiniOp × Nat) := [(0x9c4, .imm .addi .x5 .x5 (-1), 2)]
    let rD1 := evalMegaBlock dec1Ops cD1 imF []
    have hblkD1 := coreIoExec_of_megaBlock 0 1 0x9c4 dec1Ops cert_bcDec1 cD1 imF []
      rfl hntDB hnpDB hldF (by simp only [dec1Ops, MegaBlockPre, MegaMiniPre, and_self])
    dsimp only at hblkD1
    have hpcD1 : rD1.1.pc = 0x9c6#32 := by rw [evalMegaBlock_pc]; dsimp [cD1]; decide
    have hntD1 : rD1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDB
    have hnpD1 : rD1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDB
    have h5D1 : getSReg rD1.1 .x5 = 1#32 := by
      simp only [rD1, dec1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_same _ hw5, cD1, hregDB.2.1, hop2]; decide
    have hbr1 := coreIoExec_branch_tgt 0 0x9c6 0 .x5 .x0 20 4 0x9da#32 0x9ca#32 cert_bcBr1
      (by decide) (by decide) (by decide) rD1.1 imF hpcD1 hntD1 hnpD1 hldF
    have hc1F : branchCond 0 (getSReg rD1.1 .x5) (getSReg rD1.1 .x0) = false := by
      rw [h5D1, c0_getSReg_x0_b]; rfl
    let cD2 := { rD1.1 with pc := 0x9ca#32 }
    have hbr1' : CoreIoExec 0 [(0x9c6#32, .pure)] (fun c im => c = rD1.1 ∧ im = imF)
        (fun c im => c = cD2 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc1F, cD2] using hbr1
    let dec2Ops : List (Nat × MegaMiniOp × Nat) := [(0x9ca, .imm .addi .x5 .x5 (-1), 2)]
    let rD2 := evalMegaBlock dec2Ops cD2 imF []
    have hblkD2 := coreIoExec_of_megaBlock 0 1 0x9ca dec2Ops cert_bcDec2 cD2 imF []
      rfl hntD1 hnpD1 hldF (by simp only [dec2Ops, MegaBlockPre, MegaMiniPre, and_self])
    dsimp only at hblkD2
    have hpcD2 : rD2.1.pc = 0x9cc#32 := by rw [evalMegaBlock_pc]; dsimp [cD2]; decide
    have hntD2 : rD2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntD1
    have hnpD2 : rD2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpD1
    have h5D2 : getSReg rD2.1 .x5 = 0#32 := by
      simp only [rD2, dec2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_same _ hw5, cD2, h5D1]; decide
    have hbr2 := coreIoExec_branch_tgt 0 0x9cc 0 .x5 .x0 18 4 0x9de#32 0x9d0#32 cert_bcBr2
      (by decide) (by decide) (by decide) rD2.1 imF hpcD2 hntD2 hnpD2 hldF
    have hc2T : branchCond 0 (getSReg rD2.1 .x5) (getSReg rD2.1 .x0) = true := by
      rw [h5D2, c0_getSReg_x0_b]; rfl
    let cA0 := { rD2.1 with pc := 0x9de#32 }
    have hbr2' : CoreIoExec 0 [(0x9cc#32, .pure)] (fun c im => c = rD2.1 ∧ im = imF)
        (fun c im => c = cA0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc2T, cA0] using hbr2
    have hjA := coreIoExec_jal_tgt 0 0x9de .x1 (c0RelI64 0x848 0x9de) 2 0x848#32 0x9e0#32
      cert_bcJAdd (by decide) (by decide) (by decide) cA0 imF rfl hntD2 hnpD2 hldF
    let cJA := { setSReg cA0 .x1 0x9e0#32 with pc := 0x848#32 }
    have hregD2 : getSReg rD2.1 .x2 = c0Sp ∧ getSReg rD2.1 .x10 = c0Slot d.val ∧
        getSReg rD2.1 .x11 = c0Slot s1.val ∧ getSReg rD2.1 .x12 = c0Slot s2.val := by
      simp only [rD2, dec2Ops, rD1, dec1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte, cD2, cD1, hregDB.1, hregDB.2.2.1,
        hregDB.2.2.2.1, hregDB.2.2.2.2, and_self]
    have hdisj1 : c0Slot d.val = c0Slot s1.val ∨
        (c0Slot d.val).toNat + 32 ≤ (c0Slot s1.val).toNat ∨
        (c0Slot s1.val).toNat + 32 ≤ (c0Slot d.val).toNat := by
      by_cases h : d.val = s1.val; left; rw [h]; right; omega
    have hdisj2 : c0Slot d.val = c0Slot s2.val ∨
        (c0Slot d.val).toNat + 32 ≤ (c0Slot s2.val).toNat ∨
        (c0Slot s2.val).toNat + 32 ≤ (c0Slot d.val).toNat := by
      by_cases h : d.val = s2.val; left; rw [h]; right; omega
    obtain ⟨trA, cA, imA, hcmA, hexA, hpcA, hntA, hnpA, hldA, hagA, hrdA, _, hspA⟩ :=
      c0_fe_add_exec cJA imF (c0Slot d.val) (c0Slot s1.val) (c0Slot s2.val) 0x9e0#32
        (s s1) (s s2) (hsv s1 hms1).1 (hsv s2 (hms2 (by omega))).1
        (hsv s1 hms1).2 (hsv s2 (hms2 (by omega))).2
        (by omega) (by omega) (by omega) (by omega) (by omega) (hsmF s1)
        (by omega) (by omega) (hsmF s2) hdisj1 hdisj2 rfl
        (by simp only [cJA, cA0, setSReg_trapped, hntD2])
        (by simp only [cJA, cA0, setSReg_pendingWb, hnpD2]) hldF
        (by simp only [cJA, cA0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregD2.2.1])
        (by simp only [cJA, cA0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregD2.2.2.1])
        (by simp only [cJA, cA0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregD2.2.2.2])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    have hspA' : getSReg cA .x2 = c0Sp := by
      rw [hspA]; simp only [cJA, cA0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregD2.1]
    have hjBk := coreIoExec_jal_tgt 0 0x9e0 .x0 (c0RelI64 0x98c 0x9e0) 2 0x98c#32 0x9e2#32
      cert_bcBkAdd (by decide) (by decide) (by decide) cA imA hpcA hntA hnpA hldA
    have hspec2 : c0BcInstrSpec s hw =
        some ([], setC0Slot s d (natToWords32 8 (fpAdd (words32Nat (s s1)) (words32Nat (s s2))))) :=
          by
      unfold c0BcInstrSpec
      rw [ite_eq_right hop15, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hop2]
    exact hFinish _ _ _ { setSReg cA .x0 0x9e2#32 with pc := 0x98c#32 } imA
      (natToWords32_length ..)
      (by rw [words32Nat_natToWords32_p256 (fpAdd_lt ..)]; exact fpAdd_lt ..)
      hspec2 (by simp only [commProj_append, show commProj [(0x9c0#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock dec1Ops cD1 imF []).2.2.2 = [] from rfl,
        show commProj [(0x9c6#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock dec2Ops cD2 imF []).2.2.2 = [] from rfl,
        show commProj [(0x9cc#32, .pure)] = [] from rfl,
        show commProj [(0x9de#32, .pure)] = [] from rfl, hcmA,
        show commProj [(0x9e0#32, .pure)] = [] from rfl, List.nil_append])
      (((((((hbr0'.trans (hblkD1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkD2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjBk.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
      rfl (by simp only [setSReg_trapped, hntA]) (by simp only [setSReg_pendingWb, hnpA]) hldA
      (by rw [getSReg_with_pc]; exact hspA') hrdA (fun w _ hout => hagA w hout)
  · -- op = 3: sub
    have hc0F : branchCond 0 (getSReg cDB .x5) (getSReg cDB .x0) = false := by
      rw [hregDB.2.1, hop3, c0_getSReg_x0_b]; rfl
    let cD1 := { cDB with pc := 0x9c4#32 }
    have hbr0' : CoreIoExec 0 [(0x9c0#32, .pure)] (fun c im => c = cDB ∧ im = imF)
        (fun c im => c = cD1 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc0F, cD1] using hbr0
    let dec1Ops : List (Nat × MegaMiniOp × Nat) := [(0x9c4, .imm .addi .x5 .x5 (-1), 2)]
    let rD1 := evalMegaBlock dec1Ops cD1 imF []
    have hblkD1 := coreIoExec_of_megaBlock 0 1 0x9c4 dec1Ops cert_bcDec1 cD1 imF []
      rfl hntDB hnpDB hldF (by simp only [dec1Ops, MegaBlockPre, MegaMiniPre, and_self])
    dsimp only at hblkD1
    have hpcD1 : rD1.1.pc = 0x9c6#32 := by rw [evalMegaBlock_pc]; dsimp [cD1]; decide
    have hntD1 : rD1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDB
    have hnpD1 : rD1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDB
    have h5D1 : getSReg rD1.1 .x5 = 2#32 := by
      simp only [rD1, dec1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_same _ hw5, cD1, hregDB.2.1, hop3]; decide
    have hbr1 := coreIoExec_branch_tgt 0 0x9c6 0 .x5 .x0 20 4 0x9da#32 0x9ca#32 cert_bcBr1
      (by decide) (by decide) (by decide) rD1.1 imF hpcD1 hntD1 hnpD1 hldF
    have hc1F : branchCond 0 (getSReg rD1.1 .x5) (getSReg rD1.1 .x0) = false := by
      rw [h5D1, c0_getSReg_x0_b]; rfl
    let cD2 := { rD1.1 with pc := 0x9ca#32 }
    have hbr1' : CoreIoExec 0 [(0x9c6#32, .pure)] (fun c im => c = rD1.1 ∧ im = imF)
        (fun c im => c = cD2 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc1F, cD2] using hbr1
    let dec2Ops : List (Nat × MegaMiniOp × Nat) := [(0x9ca, .imm .addi .x5 .x5 (-1), 2)]
    let rD2 := evalMegaBlock dec2Ops cD2 imF []
    have hblkD2 := coreIoExec_of_megaBlock 0 1 0x9ca dec2Ops cert_bcDec2 cD2 imF []
      rfl hntD1 hnpD1 hldF (by simp only [dec2Ops, MegaBlockPre, MegaMiniPre, and_self])
    dsimp only at hblkD2
    have hpcD2 : rD2.1.pc = 0x9cc#32 := by rw [evalMegaBlock_pc]; dsimp [cD2]; decide
    have hntD2 : rD2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntD1
    have hnpD2 : rD2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpD1
    have h5D2 : getSReg rD2.1 .x5 = 1#32 := by
      simp only [rD2, dec2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_same _ hw5, cD2, h5D1]; decide
    have hbr2 := coreIoExec_branch_tgt 0 0x9cc 0 .x5 .x0 18 4 0x9de#32 0x9d0#32 cert_bcBr2
      (by decide) (by decide) (by decide) rD2.1 imF hpcD2 hntD2 hnpD2 hldF
    have hc2F : branchCond 0 (getSReg rD2.1 .x5) (getSReg rD2.1 .x0) = false := by
      rw [h5D2, c0_getSReg_x0_b]; rfl
    let cSb0 := { rD2.1 with pc := 0x9d0#32 }
    have hbr2' : CoreIoExec 0 [(0x9cc#32, .pure)] (fun c im => c = rD2.1 ∧ im = imF)
        (fun c im => c = cSb0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hc2F, cSb0] using hbr2
    have hjSb := coreIoExec_jal_tgt 0 0x9d0 .x1 (c0RelI64 0x8 0x9d0) 4 0x8#32 0x9d4#32
      cert_bcJSub (by decide) (by decide) (by decide) cSb0 imF rfl hntD2 hnpD2 hldF
    let cJSb := { setSReg cSb0 .x1 0x9d4#32 with pc := 0x8#32 }
    have hregD2 : getSReg rD2.1 .x2 = c0Sp ∧ getSReg rD2.1 .x10 = c0Slot d.val ∧
        getSReg rD2.1 .x11 = c0Slot s1.val ∧ getSReg rD2.1 .x12 = c0Slot s2.val := by
      simp only [rD2, dec2Ops, rD1, dec1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte, cD2, cD1, hregDB.1, hregDB.2.2.1,
        hregDB.2.2.2.1, hregDB.2.2.2.2, and_self]
    obtain ⟨trSb, cSb, imSb, hcmSb, hexSb, hpcSb, hntSb, hnpSb, hldSb, hagSb, hrdSb, _, hspSb⟩ :=
      fe_sub_exec 0 (Or.inl rfl) cJSb imF (c0Slot d.val) (c0Slot s1.val) (c0Slot s2.val) 0x9d4#32
        (s s1) (s s2) (hsv s1 hms1).1 (hsv s2 (hms2 (by omega))).1
        (hsv s1 hms1).2 (hsv s2 (hms2 (by omega))).2 rfl
        (by simp only [cJSb, cSb0, setSReg_trapped, hntD2])
        (by simp only [cJSb, cSb0, setSReg_pendingWb, hnpD2]) hldF
        (by simp only [cJSb, cSb0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregD2.2.1])
        (by simp only [cJSb, cSb0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregD2.2.2.1])
        (by simp only [cJSb, cSb0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregD2.2.2.2])
        (by simp only [cJSb, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
        (by omega) (by omega) (by omega) (by omega) (by omega) (hsmF s1)
        (by omega) (by omega) (hsmF s2)
    have hspSb' : getSReg cSb .x2 = c0Sp := by
      rw [hspSb]; simp only [cJSb, cSb0, getSReg_with_pc, getSReg_setSReg_ite _ hw1,
        reduceCtorEq, ↓reduceIte, hregD2.1]
    have hjBk := coreIoExec_jal_tgt 0 0x9d4 .x0 (c0RelI64 0x98c 0x9d4) 2 0x98c#32 0x9d6#32
      cert_bcBkSub (by decide) (by decide) (by decide) cSb imSb hpcSb hntSb hnpSb hldSb
    have hspec3 : c0BcInstrSpec s hw =
        some ([], setC0Slot s d (natToWords32 8 (fpSub (words32Nat (s s1)) (words32Nat (s s2))))) :=
          by
      unfold c0BcInstrSpec
      rw [ite_eq_right hop15, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    exact hFinish _ _ _ { setSReg cSb .x0 0x9d6#32 with pc := 0x98c#32 } imSb
      (natToWords32_length ..)
      (by rw [words32Nat_natToWords32_p256 (fpSub_lt ..)]; exact fpSub_lt ..)
      hspec3 (by simp only [commProj_append, show commProj [(0x9c0#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock dec1Ops cD1 imF []).2.2.2 = [] from rfl,
        show commProj [(0x9c6#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock dec2Ops cD2 imF []).2.2.2 = [] from rfl,
        show commProj [(0x9cc#32, .pure)] = [] from rfl,
        show commProj [(0x9d0#32, .pure)] = [] from rfl, hcmSb,
        show commProj [(0x9d4#32, .pure)] = [] from rfl, List.nil_append])
      (((((((hbr0'.trans (hblkD1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkD2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjSb.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexSb.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjBk.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
      rfl (by simp only [setSReg_trapped, hntSb]) (by simp only [setSReg_pendingWb, hnpSb])
      hldSb (by rw [getSReg_with_pc]; exact hspSb') hrdSb (fun w _ hout => hagSb w hout)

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
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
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
    have hhwRd : imemReadHalf im0 (w32 addr + 0#32) = hw := by
      rw [BitVec.add_zero]
      have h1 := c0_rodata_half_read hld hlo (by simp at hhi; omega) heven
      have h0 := hread 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h0
      exact h1.trans h0
    have hlocH : isLocalHalfAddr (w32 addr + 0#32) := by
      rw [BitVec.add_zero]; refine ⟨?_, ?_⟩ <;> simp only [BitVec.toNat_ofNat] <;> omega
    let rF := evalMegaBlock c0BcFetchOps c0 im0 []
    have hblkF := coreIoExec_of_megaBlock 0 6 0x98c c0BcFetchOps cert_bcFetch c0 im0 []
      hpc hnt hnp hld (by simp only [c0BcFetchOps, MegaBlockPre, MegaMiniPre, execMegaMini,
        evalMegaImmOp, getSReg_with_pc, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
        reduceCtorEq, ↓reduceIte, hsp, i64w (292 : Int64) 292#32, i64w (0 : Int64) 0#32,
        hptrM, h292L, hlocH, h292S, and_self])
    dsimp only at hblkF
    have ha2 : w32 addr + (2 : Int64).toBitVec.setWidth 32 = w32 (addr + 2) := by
      rw [i64w (2 : Int64) 2#32]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    let imF := im0.writeWord ((c0Sp + 292#32).extractLsb' 2 10) (w32 (addr + 2))
    have himF : rF.2.1 = imF := by
      simp only [rF, c0BcFetchOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        hsp, i64w (292 : Int64) 292#32, hptrM, ha2, imF]
    have hldF : MegaImemLoaded 0 imF := megaImemLoaded_writeWord_stack hld h292S
    have hagF : imemAgreeOutside im0 imF 1017 1018 :=
      imemAgreeOutside_writeWord_addr (a := c0Sp + 292#32) (by decide) (by decide) (by decide)
    have hpcF : rF.1.pc = 0x9a0#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntF : rF.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpF : rF.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    let op := (hw.toNat / 4096) % 16
    have ⟨hsh12, hdEq, hs1Eq, hs2Eq⟩ := bc_hw_decode hw
    have hregF : getSReg rF.1 .x2 = c0Sp ∧ getSReg rF.1 .x5 = w32 op ∧
        getSReg rF.1 .x14 = hw.zeroExtend 32 ∧ getSReg rF.1 .x15 = 15#32 := by
      simp only [rF, c0BcFetchOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, c0_getSReg_x0_b, BitVec.zero_add,
        hsp, i64w (292 : Int64) 292#32, i64w (0 : Int64) 0#32, i64n (12 : Int64) 12,
        i64w (15 : Int64) 15#32, hptrM, hhwRd, hsh12, op, and_self]
    have hblkF' : CoreIoExec 0 (evalMegaBlock c0BcFetchOps c0 im0 []).2.2.2
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = rF.1 ∧ im = imF) :=
      hblkF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himF ▸ h.2.1⟩)
    have hbrEnd := coreIoExec_branch_tgt 0 0x9a0 0 .x5 .x15 66 4 0x9e2#32 0x9a4#32 cert_bcBrEnd
      (by decide) (by decide) (by decide) rF.1 imF hpcF hntF hnpF hldF
    have hopIn : op ∈ ([0, 1, 2, 3, 15] : List Nat) := hopM hw List.mem_cons_self
    have hsmF : s.inMem imF := fun j => by
      have hS := c0Slot_toNat (k := j.val) (by omega)
      rw [readWords_eq_of_agreeOutside hagF (by omega) (by omega) (Or.inl (by omega)), hsm j]
    have hraF : imF.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
      rw [hagF _ (Or.inl (by decide)), hraM]
    have hptrF : imF.readWord ((c0Sp + 292#32).extractLsb' 2 10) = w32 (addr + 2) :=
      WordMem.readWord_writeWord_same ..
    by_cases hop15 : op = 15
    · -- Exit: lw ra, 0x120(sp); ret
      have hbcNone : c0BcInstrSpec s hw = none := by
        unfold c0BcInstrSpec; exact ite_eq_left hop15
      dsimp only [c0BcProgSpec]
      rw [hbcNone]
      dsimp only
      have hcT : branchCond 0 (getSReg rF.1 .x5) (getSReg rF.1 .x15) = true := by
        rw [hregF.2.1, hregF.2.2.2, hop15]; rfl
      let cE0 := { rF.1 with pc := 0x9e2#32 }
      have hbr' : CoreIoExec 0 [(0x9a0#32, .pure)] (fun c im => c = rF.1 ∧ im = imF)
          (fun c im => c = cE0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hcT, cE0] using hbrEnd
      let epiOps : List (Nat × MegaMiniOp × Nat) := [(0x9e2, .lw .x1 .x2 288, 4)]
      let rE := evalMegaBlock epiOps cE0 imF []
      have hblkE := coreIoExec_of_megaBlock 0 1 0x9e2 epiOps cert_bcEpi cE0 imF [] rfl hntF hnpF
        hldF (by simp only [epiOps, MegaBlockPre, MegaMiniPre, cE0, getSReg_with_pc, hregF.1,
          i64w (288 : Int64) 288#32, h288L, and_self])
      dsimp only at hblkE
      have hpcE : rE.1.pc = 0x9e6#32 := by rw [evalMegaBlock_pc]; dsimp [cE0]; decide
      have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF
      have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF
      have hregE : getSReg rE.1 .x1 = ra ∧ getSReg rE.1 .x2 = c0Sp := by
        simp only [rE, epiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, cE0, hregF.1,
          i64w (288 : Int64) 288#32, hraF, and_self]
      have hrt := coreIoExec_jalr 0 0x9e6 .x1 cert_bcRet rE.1 imF hpcE hntE hnpE hldF
        (by rw [hregE.1]; exact hraEv)
      refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, imF, ?_,
        ((hblkF'.trans hbr').trans
          (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hrt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hregE.1, hntE, hnpE, hldF, by rw [getSReg_with_pc]; exact hregE.1,
        by rw [getSReg_with_pc]; exact hregE.2,
        by dsimp only [c0BcMaskOut]; rw [ite_eq_left (show (hw.toNat / 4096) % 16 =
          15 from hop15)]; exact hsv,
        hsmF, fun w hw' => hagF w (by omega)⟩
      simp only [commProj_append, show commProj (evalMegaBlock c0BcFetchOps c0 im0 []).2.2.2 =
        [] from rfl, show commProj [(0x9a0#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock epiOps cE0 imF []).2.2.2 = [] from rfl,
        show commProj [(0x9e6#32, .pure)] = [] from rfl, List.nil_append]
    · -- Decode d, s1, s2 and dispatch op ∈ {0, 1, 2, 3}
      have hrestTerm : ∃ x ∈ rest, (x.toNat / 4096) % 16 = 15 := by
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
      have hcEndF : branchCond 0 (getSReg rF.1 .x5) (getSReg rF.1 .x15) = false := by
        rw [hregF.2.1, hregF.2.2.2]
        rcases hop0123 with h | h | h | h <;> rw [h] <;> rfl
      let cDA0 := { rF.1 with pc := 0x9a4#32 }
      have hbrEnd' : CoreIoExec 0 [(0x9a0#32, .pure)] (fun c im => c = rF.1 ∧ im = imF)
          (fun c im => c = cDA0 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hcEndF, cDA0] using hbrEnd
      let rDA := evalMegaBlock c0BcDecOpsA cDA0 imF []
      have hblkDA := coreIoExec_of_megaBlock 0 7 0x9a4 c0BcDecOpsA cert_bcDecA cDA0 imF []
        rfl hntF hnpF hldF (by simp only [c0BcDecOpsA, MegaBlockPre, MegaMiniPre, and_self])
      dsimp only at hblkDA
      have hpcDA : rDA.1.pc = 0x9b6#32 := by rw [evalMegaBlock_pc]; dsimp [cDA0]; decide
      have hntDA : rDA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF
      have hnpDA : rDA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF
      let d : Fin 8 := ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩
      let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩
      let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩
      have hregDA : getSReg rDA.1 .x2 = c0Sp ∧ getSReg rDA.1 .x5 = w32 op ∧
          getSReg rDA.1 .x14 = hw.zeroExtend 32 ∧
          getSReg rDA.1 .x10 = c0Slot d.val ∧ getSReg rDA.1 .x11 = c0Slot s1.val := by
        simp only [rDA, c0BcDecOpsA, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          reduceCtorEq, ↓reduceIte, cDA0, hregF.1, hregF.2.1, hregF.2.2.1,
          i64w (7 : Int64) 7#32, i64n (5 : Int64) 5, i64n (4 : Int64) 4, hdEq, hs1Eq, d, s1,
          and_self]
      let rDB := evalMegaBlock c0BcDecOpsB rDA.1 imF []
      have hblkDB := coreIoExec_of_megaBlock 0 4 0x9b6 c0BcDecOpsB cert_bcDecB rDA.1 imF []
        hpcDA hntDA hnpDA hldF (by simp only [c0BcDecOpsB, MegaBlockPre, MegaMiniPre, and_self])
      dsimp only at hblkDB
      have hpcDB : rDB.1.pc = 0x9c0#32 := by rw [evalMegaBlock_pc, hpcDA]; decide
      have hntDB : rDB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDA
      have hnpDB : rDB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDA
      have hregDB : getSReg rDB.1 .x2 = c0Sp ∧ getSReg rDB.1 .x5 = w32 op ∧
          getSReg rDB.1 .x10 = c0Slot d.val ∧ getSReg rDB.1 .x11 = c0Slot s1.val ∧
          getSReg rDB.1 .x12 = c0Slot s2.val := by
        simp only [rDB, c0BcDecOpsB, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
          hregDA.1, hregDA.2.1, hregDA.2.2.1, hregDA.2.2.2.1, hregDA.2.2.2.2,
          i64n (8 : Int64) 8, i64w (7 : Int64) 7#32, i64n (5 : Int64) 5, hs2Eq, s2, and_self]
      have hpreD := ((hblkF'.trans hbrEnd').trans
        (hblkDA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkDB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
      -- Slot bounds helper
      have hdN := c0Slot_toNat (k := d.val) (by omega)
      have hs1N := c0Slot_toNat (k := s1.val) (by omega)
      have hs2N := c0Slot_toNat (k := s2.val) (by omega)
      have hImg : megaImageBytes 0 = 3576 := by decide
      have hspN : c0Sp.toNat = 0x0ec0 := by decide
      have hmStep : (if op = 1 then m s1 else m s1 && m s2) = true ∧
          c0BcMaskOk rest (fun i => if i = d then true else m i) = true := by
        unfold c0BcMaskOk at hmOk
        rw [ite_eq_right hop15] at hmOk
        simpa only [Bool.and_eq_true, op, d, s1, s2] using hmOk
      have hms1 : m s1 = true := by
        have h := hmStep.1; by_cases h1 : op = 1
        · rwa [ite_eq_left h1] at h
        · rw [ite_eq_right h1, Bool.and_eq_true] at h; exact h.1
      have hms2 : op ≠ 1 → m s2 = true := fun h1 => by
        have h := hmStep.1; rw [ite_eq_right h1, Bool.and_eq_true] at h; exact h.2
      -- Common helper to finish the tail recursion after executing one op
      have hFinish : ∀ (comm1 : List BioIoOp) (outWs : L32) (trOp : IoTr) (cOp : CSt) (imOp : Imem),
          outWs.length = 8 → words32Nat outWs < p256 →
          c0BcInstrSpec s hw = some (comm1, setC0Slot s d outWs) →
          commProj trOp = comm1 →
          CoreIoExec 0 trOp (fun c im => c = rDB.1 ∧ im = imF)
            (fun c im => c = cOp ∧ im = imOp ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 0 im) →
          cOp.pc = 0x98c#32 → cOp.trapped = false → cOp.pendingWb = none →
          MegaImemLoaded 0 imOp → getSReg cOp .x2 = c0Sp →
          readWords imOp (c0Slot d.val) 8 = outWs →
          (∀ w : BitVec 10, (944 ≤ w.toNat) →
            (w.toNat < (c0Slot d.val).toNat / 4 ∨ (c0Slot d.val).toNat / 4 + 8 ≤ w.toNat) →
            imOp.readWord w = imF.readWord w) →
          let (comm, sEnd) := c0BcProgSpec (hw :: rest) s
          ∃ tr c1 im1,
            commProj tr = comm ∧
            CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
              (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
                MegaImemLoaded 0 im) ∧
            c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
            getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp ∧
            sEnd.validMask (c0BcMaskOut (hw :: rest) m) ∧ sEnd.inMem im1 ∧
            (∀ w : BitVec 10, (1008 ≤ w.toNat ∧ w.toNat < 1016) ∨ 1018 ≤ w.toNat →
              im1.readWord w = im0.readWord w) := by
        intro comm1 outWs trOp cOp imOp hoL hoLt hspec hcmOp hexOp hpcOp hntOp hnpOp hldOp hspOp
          hrdOp hagOp
        let m' : Fin 8 → Bool := fun i => if i = d then true else m i
        have hs'V : (setC0Slot s d outWs).validMask m' := fun i hi => by
          dsimp only [setC0Slot, m'] at hi ⊢; split
          · exact ⟨hoL, hoLt⟩
          · rename_i hne; rw [ite_eq_right hne] at hi; exact hsv i hi
        have hs'M : (setC0Slot s d outWs).inMem imOp := fun i => by
          dsimp only [setC0Slot]
          by_cases hi : i = d
          · subst hi; rw [ite_eq_left rfl]; exact hrdOp
          · rw [ite_eq_right hi]
            have hiN := c0Slot_toNat (k := i.val) (by omega)
            have hne : i.val ≠ d.val := fun h => hi (Fin.ext h)
            rw [← hsmF i]
            apply List.ext_getElem (by simp [readWords_length])
            intro k hk _
            rw [readWords_length] at hk
            rw [readWords_getElem imOp _ 8 k hk (by omega),
              readWords_getElem imF _ 8 k hk (by omega)]
            have hwi : ((c0Slot i.val + w32 (4 * k)).extractLsb' 2 10).toNat =
                (c0Slot i.val).toNat / 4 + k := by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
                Nat.shiftRight_eq_div_pow]; omega
            exact hagOp _ (by omega) (by omega)
        have hraOp : imOp.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
          have h1016 : ((c0Sp + 288#32).extractLsb' 2 10).toNat = 1016 := by decide
          rw [hagOp _ (by omega) (Or.inr (by omega)), hraF]
        have hptrOp : imOp.readWord ((c0Sp + 292#32).extractLsb' 2 10) = w32 (addr + 2) := by
          have h1017 : ((c0Sp + 292#32).extractLsb' 2 10).toNat = 1017 := by decide
          rw [hagOp _ (by omega) (Or.inr (by omega)), hptrF]
        rcases hrestSpec : c0BcProgSpec rest (setC0Slot s d outWs) with ⟨comm2, sEnd⟩
        obtain ⟨trR, c1, im1, hcmR, hexR, hpc1, hnt1, hnp1, hld1, h1_1, h2_1, hsv1, hsm1, hpresR⟩ :=
          by
          have h := ih (addr + 2) cOp imOp (setC0Slot s d outWs) m' (by omega)
            (by simp at hhi; omega) (by omega)
            (fun i hi => by
              have hr := hread (i + 1) (by simp; omega)
              simpa [show addr + 2 * (i + 1) = addr + 2 + 2 * i by omega] using hr)
            (fun x hx => hopM x (List.mem_cons_of_mem _ hx)) hrestTerm hmStep.2 hs'V hs'M
            hraOp hptrOp hpcOp hntOp hnpOp hldOp hspOp
          rw [hrestSpec] at h; exact h
        dsimp only [c0BcProgSpec]
        rw [hspec]; dsimp only; rw [hrestSpec]
        refine ⟨_, c1, im1, ?_,
          (hpreD.trans (hexOp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
          hpc1, hnt1, hnp1, hld1, h1_1, h2_1,
          by dsimp only [c0BcMaskOut]; rw [ite_eq_right (show (hw.toNat / 4096) % 16 ≠
            15 from hop15)]; exact hsv1,
          hsm1, fun w hw' => ?_⟩
        · simp only [commProj_append, show commProj (evalMegaBlock c0BcFetchOps c0 im0 []).2.2.2 =
            [] from rfl, show commProj [(0x9a0#32, .pure)] = [] from rfl,
            show commProj (evalMegaBlock c0BcDecOpsA cDA0 imF []).2.2.2 = [] from rfl,
            show commProj (evalMegaBlock c0BcDecOpsB rDA.1 imF []).2.2.2 = [] from rfl,
            hcmOp, hcmR, List.nil_append]
        · rw [hpresR w hw', hagOp w (by omega) (Or.inr (by omega)), hagF w (by omega)]
      obtain ⟨comm1, outWs, trOp, cOp, imOp, hoL, hoLt, hspec, hcmOp, hexOp, hpcOp, hntOp,
        hnpOp, hldOp, hspOp, hrdOp, hagOp⟩ :=
        c0_bc_dispatch_exec hw rDB.1 imF s m hop0123 hms1 hms2 hsv hsmF hpcDB hntDB hnpDB
          hldF hregDB
      exact hFinish comm1 outWs trOp cOp imOp hoL hoLt hspec hcmOp hexOp hpcOp hntOp hnpOp
        hldOp hspOp hrdOp hagOp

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
  let r0 := evalMegaBlock c0BcProOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 2 0x984 c0BcProOps cert_bcPro c0 im0 [] hpc hnt hnp hld
    (by simp only [c0BcProOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, hsp,
      i64w (288 : Int64) 288#32, i64w (292 : Int64) 292#32, h288S, h292S, and_self])
  dsimp only at hblk0
  let im0a := im0.writeWord ((c0Sp + 288#32).extractLsb' 2 10) ra
  let imP := im0a.writeWord ((c0Sp + 292#32).extractLsb' 2 10) (w32 addr)
  have himP : r0.2.1 = imP := by
    simp only [r0, c0BcProOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp, hra, h10,
      i64w (288 : Int64) 288#32, i64w (292 : Int64) 292#32, imP, im0a]
  have hldP : MegaImemLoaded 0 imP :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld h288S) h292S
  have hag0a : imemAgreeOutside im0 im0a 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 288#32) (by decide) (by decide) (by decide)
  have hagP : imemAgreeOutside im0a imP 1017 1018 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 292#32) (by decide) (by decide) (by decide)
  have hpc0 : r0.1.pc = 0x98c#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hsp0 : getSReg r0.1 .x2 = c0Sp := by
    simp only [r0, c0BcProOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp]
  have hsmP : s.inMem imP := fun j => by
    have hS := c0Slot_toNat (k := j.val) (by omega)
    rw [readWords_eq_of_agreeOutside hagP (by omega) (by omega) (Or.inl (by omega)),
      readWords_eq_of_agreeOutside hag0a (by omega) (by omega) (Or.inl (by omega)), hsm j]
  have hraP : imP.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
    rw [hagP _ (Or.inl (by decide))]; exact WordMem.readWord_writeWord_same ..
  have hptrP : imP.readWord ((c0Sp + 292#32).extractLsb' 2 10) = w32 addr :=
    WordMem.readWord_writeWord_same ..
  rcases hspec : c0BcProgSpec prog s with ⟨comm, sEnd⟩
  obtain ⟨trL, c1, im1, hcmL, hexL, hpc1, hnt1, hnp1, hld1, h1_1, h2_1, hsv1, hsm1, hpresL⟩ := by
    have h := c0_bc_loop_exec ra hraEv prog addr r0.1 imP s m hlo hhi heven hread hopM hterm
      hmOk hsv hsmP hraP hptrP hpc0 hnt0 hnp0 hldP hsp0
    rw [hspec] at h; exact h
  have hblk0' : CoreIoExec 0 (evalMegaBlock c0BcProOps c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = r0.1 ∧ im = imP) :=
    hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himP ▸ h.2.1⟩)
  dsimp only
  refine ⟨_, c1, im1, ?_, hblk0'.trans hexL, hpc1, hnt1, hnp1, hld1, h1_1, h2_1, hsv1, hsm1,
    fun w hw' => by rw [hpresL w hw', hagP w (by omega), hag0a w (by omega)]⟩
  simp only [commProj_append, show commProj (evalMegaBlock c0BcProOps c0 im0 []).2.2.2 =
    [] from rfl, hcmL, List.nil_append]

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
