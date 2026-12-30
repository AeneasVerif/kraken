/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2Subrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2LoadY
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2FieldSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulMaster

/-!
# Core 2 Phase-1 Pair-B Master Loop (`P256.Verify4Bio.Core2Phase1`)

Complete `CoreIoExec 2` verification of Core 2's Phase-1 command loop (`.Lc2_p1_lp`, `0x0810`)
through `.Lc2_done` (`0x0930`) and clean `.hword 0x0000` halt (`0x0936`):
1. Reusable slot-addressing & 1/2/3-argument call wrappers (`c2_call_pop18`, `c2_call_push19`,
   `c2_call_pop17`, `c2_call_push17`, `c2_call_mul`, `c2_call_mul_nodisp`, `c2_call_dbl`,
   `c2_call_add`, `c2_call_sub`).
2. `.Lc2_done` (`0x0930..0x0936`), `.Lc2_exch` (`0x0884..0x0890`),
  `.Lc2_dbl_body` (`0x08b4..0x092c`),
   `.Lc2_cmd_load` (`0x0892..0x08ae`), `CMD_MADD` (`0x0826..0x0890`).
3. Inductive `c2_p1_loop_exec` over arbitrary valid Phase-1 command lists `cmds : List C2P1Cmd`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Core 2 Stack Slots & Pure Phase-1 Communication Model -/

def c2Sp : W32 := 0x0ea0#32

def c2Slot (k : Nat) : W32 := w32 (0x0ea0 + 32 * k)

noncomputable def c2LoadYWords (tblYQ : Fin 4 → L32) (cmd : W32)
    (hidx : ((cmd.ushiftRight 2) &&& 31#32).toNat < 20) : L32 :=
  let idx := ((cmd.ushiftRight 2) &&& 31#32).toNat
  let isNeg := ((cmd.ushiftRight 7) &&& 1#32) != 0#32
  let yWs := if h : idx < 16 then tblYGWords ⟨idx, h⟩ else tblYQ ⟨idx - 16, by omega⟩
  if isNeg then natToWords32 8 (fpSub 0 (words32Nat yWs)) else yWs

noncomputable def c2MulComm (as bs : L32) : List BioIoOp :=
  (as.drop 3 ++ bs).map (.fifoPush 1) ++
  [.evWait 0x200#32, .evClr 0x200#24] ++
  (slaveProdWords (as.drop 3) bs).map (.fifoPop 1) ++
  [.evSet 0x100#24]

noncomputable def c2MulNodispComm (as bs : L32) : List BioIoOp :=
  [.evWait 0x200#32, .evClr 0x200#24] ++
  (slaveProdWords (as.drop 3) bs).map (.fifoPop 1) ++
  [.evSet 0x100#24]

noncomputable def c2DblBodySpec (x1 y1 z1 x3 y3 : L32) : List BioIoOp × L32 :=
  let d0 := natToWords32 8 (fpAdd (words32Nat y1) (words32Nat y1))
  let d1 := natToWords32 8 (montMul (words32Nat d0) (words32Nat d0))
  let d := natToWords32 8 (montMul (words32Nat d1) (words32Nat x1))
  let d2 := natToWords32 8 (fpAdd (words32Nat d) (words32Nat d))
  let d3 := natToWords32 8 (fpAdd (words32Nat d2) (words32Nat d))
  let y0 := natToWords32 8 (montMul (words32Nat d1) (words32Nat d1))
  let z3 := natToWords32 8 (montMul (words32Nat z1) (words32Nat d0))
  let ops :=
    d0.map (.fifoPush 1) ++
    c2MulNodispComm d0 d0 ++
    c2MulComm d1 x1 ++
    d2.map (.fifoPush 3) ++
    d3.map (.fifoPush 3) ++
    c2MulComm d1 d1 ++
    y0.map (.fifoPush 3) ++
    (z1.drop 3).map (.fifoPush 1) ++
    c2MulNodispComm z1 d0 ++
    x3.map (.fifoPop 2) ++
    z3.map (.fifoPush 3) ++
    y3.map (.fifoPop 2)
  (ops, z3)

inductive C2P1Cmd where
  | load (cmd : W32) (x1 : L32)
  | dbl (x3 y3 : L32)
  | maddCont (cmd : W32) (z1z1 h hh x3 y3 : L32)
  | maddDbl (cmd : W32) (z1z1 x3 y3 : L32)
  | maddInf (cmd : W32) (z1z1 : L32)

def C2P1Cmd.valid : C2P1Cmd → Prop
  | .load cmd x1 =>
    cmd ≠ 0#32 ∧ (cmd &&& 3#32) = 3#32 ∧ ((cmd.ushiftRight 2) &&& 31#32).toNat < 20 ∧
    x1.length = 8 ∧ words32Nat x1 < p256
  | .dbl x3 y3 =>
    x3.length = 8 ∧ words32Nat x3 < p256 ∧ y3.length = 8 ∧ words32Nat y3 < p256
  | .maddCont cmd z1z1 h hh x3 y3 =>
    cmd ≠ 0#32 ∧ (cmd &&& 3#32) = 2#32 ∧ ((cmd.ushiftRight 2) &&& 31#32).toNat < 20 ∧
    z1z1.length = 8 ∧ words32Nat z1z1 < p256 ∧
    h.length = 8 ∧ words32Nat h < p256 ∧
    hh.length = 8 ∧ words32Nat hh < p256 ∧
    x3.length = 8 ∧ words32Nat x3 < p256 ∧
    y3.length = 8 ∧ words32Nat y3 < p256
  | .maddDbl cmd z1z1 x3 y3 =>
    cmd ≠ 0#32 ∧ (cmd &&& 3#32) = 2#32 ∧ ((cmd.ushiftRight 2) &&& 31#32).toNat < 20 ∧
    z1z1.length = 8 ∧ words32Nat z1z1 < p256 ∧
    x3.length = 8 ∧ words32Nat x3 < p256 ∧
    y3.length = 8 ∧ words32Nat y3 < p256
  | .maddInf cmd z1z1 =>
    cmd ≠ 0#32 ∧ (cmd &&& 3#32) = 2#32 ∧ ((cmd.ushiftRight 2) &&& 31#32).toNat < 20 ∧
    z1z1.length = 8 ∧ words32Nat z1z1 < p256

noncomputable def c2P1StepSpec (tblYQ : Fin 4 → L32) (x1 y1 z1 : L32)
    (c : C2P1Cmd) (hc : c.valid) : List BioIoOp × L32 × L32 × L32 :=
  match c, hc with
  | .load cmd nx, ⟨_, _, hidx, _, _⟩ =>
    let ny := c2LoadYWords tblYQ cmd hidx
    let nz := constRPWords
    let ops :=
      [.fifoPop 2 cmd] ++ nx.map (.fifoPop 2) ++
      ny.map (.fifoPush 3) ++ nz.map (.fifoPush 3)
    (ops, nx, ny, nz)
  | .dbl x3 y3, _ =>
    let (dops, z3) := c2DblBodySpec x1 y1 z1 x3 y3
    ([.fifoPop 2 1#32, .fifoPush 1 1#32] ++ dops, x3, y3, z3)
  | .maddCont cmd z1z1 h hh x3 y3, ⟨_, _, hidx, _, _, _, _, _, _, _, _, _, _⟩ =>
    let y2 := c2LoadYWords tblYQ cmd hidx
    let z13 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1z1))
    let s2 := natToWords32 8 (montMul (words32Nat z13) (words32Nat y2))
    let r := natToWords32 8 (fpSub (words32Nat s2) (words32Nat y1))
    let hhh := natToWords32 8 (montMul (words32Nat h) (words32Nat hh))
    let t2 := natToWords32 8 (montMul (words32Nat y1) (words32Nat hhh))
    let z3 := natToWords32 8 (montMul (words32Nat h) (words32Nat z1))
    let ops :=
      [.fifoPop 2 cmd, .fifoPush 1 2#32] ++
      z1z1.map (.fifoPop 2) ++
      c2MulComm z1 z1z1 ++
      c2MulComm z13 y2 ++
      r.map (.fifoPush 3) ++
      [.fifoPop 2 0#32, .fifoPush 1 0#32] ++
      h.map (.fifoPop 2) ++
      hh.map (.fifoPop 2) ++
      c2MulComm h hh ++
      hhh.map (.fifoPush 3) ++
      c2MulComm y1 hhh ++
      t2.map (.fifoPush 3) ++
      c2MulComm h z1 ++
      x3.map (.fifoPop 2) ++
      z3.map (.fifoPush 3) ++
      y3.map (.fifoPop 2)
    (ops, x3, y3, z3)
  | .maddDbl cmd z1z1 x3 y3, ⟨_, _, hidx, _, _, _, _, _, _⟩ =>
    let y2 := c2LoadYWords tblYQ cmd hidx
    let z13 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1z1))
    let s2 := natToWords32 8 (montMul (words32Nat z13) (words32Nat y2))
    let r := natToWords32 8 (fpSub (words32Nat s2) (words32Nat y1))
    let (dops, z3) := c2DblBodySpec x1 y1 z1 x3 y3
    let ops :=
      [.fifoPop 2 cmd, .fifoPush 1 2#32] ++
      z1z1.map (.fifoPop 2) ++
      c2MulComm z1 z1z1 ++
      c2MulComm z13 y2 ++
      r.map (.fifoPush 3) ++
      [.fifoPop 2 1#32, .fifoPush 1 1#32] ++
      dops
    (ops, x3, y3, z3)
  | .maddInf cmd z1z1, ⟨_, _, hidx, _, _⟩ =>
    let y2 := c2LoadYWords tblYQ cmd hidx
    let z13 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1z1))
    let s2 := natToWords32 8 (montMul (words32Nat z13) (words32Nat y2))
    let r := natToWords32 8 (fpSub (words32Nat s2) (words32Nat y1))
    let ops :=
      [.fifoPop 2 cmd, .fifoPush 1 2#32] ++
      z1z1.map (.fifoPop 2) ++
      c2MulComm z1 z1z1 ++
      c2MulComm z13 y2 ++
      r.map (.fifoPush 3) ++
      [.fifoPop 2 2#32, .fifoPush 1 2#32]
    (ops, x1, y1, z1)

noncomputable def c2P1LoopComm (tblYQ : Fin 4 → L32) (x1 y1 z1 : L32) :
    (cmds : List C2P1Cmd) → (∀ c ∈ cmds, c.valid) → List BioIoOp
  | [], _ => [.fifoPop 2 0#32, .fifoPush 1 0#32, .evSet 0x10#24, .halt]
  | c :: rest, h =>
    let hc := h c List.mem_cons_self
    let (ops, nx, ny, nz) := c2P1StepSpec tblYQ x1 y1 z1 c hc
    ops ++ c2P1LoopComm tblYQ nx ny nz rest (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## 2. Stack-Slot & Call-Wrapper Helpers -/

theorem c2Slot_toNat {k : Nat} (hk : k ≤ 10) : (c2Slot k).toNat = 0x0ea0 + 32 * k := by
  unfold c2Slot
  simp only [BitVec.toNat_ofNat]
  omega

theorem c2Sp_add_slot {k : Nat} (hk : k ≤ 10) : c2Sp + w32 (32 * k) = c2Slot k := by
  apply BitVec.eq_of_toNat_eq
  rw [c2Slot_toNat hk]
  unfold c2Sp
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem c2Slot_agree_ne {im0 im1 : Imem} {d k : Nat} (hd : d ≤ 10) (hk : k ≤ 10) (hne : k ≠ d)
    (hag : imemAgreeOutside im0 im1 ((c2Slot d).toNat / 4) ((c2Slot d).toNat / 4 + 8)) :
    readWords im1 (c2Slot k) 8 = readWords im0 (c2Slot k) 8 := by
  have hdN := c2Slot_toNat hd
  have hkN := c2Slot_toNat hk
  exact readWords_eq_of_agreeOutside hag (by omega) (by omega) (by omega)

theorem c2Slot_agree_mul {im0 im1 : Imem} {d k : Nat} (hd : d ≤ 10) (hk : k ≤ 10) (hne : k ≠ d)
    (scratch : Nat) (_hscr : scratch ≤ 64)
    (hag : ∀ idx : BitVec 10,
      (idx.toNat < (c2Sp.toNat - scratch) / 4 ∨ c2Sp.toNat / 4 ≤ idx.toNat) →
      (idx.toNat < (c2Slot d).toNat / 4 ∨ (c2Slot d).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx) :
    readWords im1 (c2Slot k) 8 = readWords im0 (c2Slot k) 8 := by
  have hdN := c2Slot_toNat hd
  have hkN := c2Slot_toNat hk
  have hspN : c2Sp.toNat = 0x0ea0 := by decide
  apply List.ext_getElem (by rw [readWords_length, readWords_length])
  intro i hi1 _
  have hi : i < 8 := by rw [readWords_length] at hi1; exact hi1
  rw [readWords_getElem im1 (c2Slot k) 8 i hi (by omega),
    readWords_getElem im0 (c2Slot k) 8 i hi (by omega)]
  apply hag
  · right
    have ha : (c2Slot k + w32 (4 * i)).toNat = 0x0ea0 + 32 * k + 4 * i := by
      rw [BitVec.toNat_add, hkN]; simp only [BitVec.toNat_ofNat]; omega
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ha]; omega
  · have ha : (c2Slot k + w32 (4 * i)).toNat = 0x0ea0 + 32 * k + 4 * i := by
      rw [BitVec.toNat_add, hkN]; simp only [BitVec.toNat_ofNat]; omega
    have hex : ((c2Slot k + w32 (4 * i)).extractLsb' 2 10).toNat = (0x0ea0 + 32 * k + 4 * i) / 4 :=
      by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ha]; omega
    rw [hex]
    by_cases hkd : k < d
    · left; omega
    · right; omega

private theorem readWords_eq_getD {im : Imem} {base : W32} {ws : L32}
    (h : readWords im base 8 = ws) (hhi : base.toNat + 32 ≤ 0x1000) (i : Nat) (hi : i < 8) :
    im.readWord ((base + w32 (4 * i)).extractLsb' 2 10) = ws.getD i 0#32 := by
  have h1 := congrArg (fun l => l.getD i 0#32) h
  have hg : (readWords im base 8).getD i 0#32 =
      im.readWord ((base + w32 (4 * i)).extractLsb' 2 10) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [readWords_length]; exact hi), Option.getD_some]
    exact readWords_getElem im base 8 i hi hhi
  rw [← hg, h1]

private theorem fpAdd_lt_p256 (a b : Nat) : fpAdd a b < p256 := by
  unfold fpAdd; exact Nat.mod_lt _ (by decide)

private theorem fpSub_lt_p256 (a b : Nat) : fpSub a b < p256 := by
  unfold fpSub; exact Nat.mod_lt _ (by decide)

private theorem montMul_lt_p256 (a b : Nat) : montMul a b < p256 := by
  unfold montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul
  exact Nat.mod_lt _ (by decide)

theorem c2_tblQ_frame {im0 im1 : Imem} {tblYQ : Fin 4 → L32} {d : Nat} (hd : d ≤ 6)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hag : imemAgreeOutside im0 im1 ((c2Slot d).toNat / 4) ((c2Slot d).toNat / 4 + 8)) :
    ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j := by
  intro j
  have haddr : c2Sp + w32 (224 + 32 * j.val) = c2Slot (7 + j.val) := by
    rw [show 224 + 32 * j.val = 32 * (7 + j.val) by omega, c2Sp_add_slot (by omega)]
  rw [haddr, c2Slot_agree_ne (by omega) (by omega) (by omega) hag, ← haddr]
  exact hQ j

theorem c2_tblQ_frame_mul {im0 im1 : Imem} {tblYQ : Fin 4 → L32} {d scratch : Nat}
    (hd : d ≤ 6) (hscr : scratch ≤ 64)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hag : ∀ idx : BitVec 10,
      (idx.toNat < (c2Sp.toNat - scratch) / 4 ∨ c2Sp.toNat / 4 ≤ idx.toNat) →
      (idx.toNat < (c2Slot d).toNat / 4 ∨ (c2Slot d).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx) :
    ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j := by
  intro j
  have haddr : c2Sp + w32 (224 + 32 * j.val) = c2Slot (7 + j.val) := by
    rw [show 224 + 32 * j.val = 32 * (7 + j.val) by omega, c2Sp_add_slot (by omega)]
  rw [haddr, c2Slot_agree_mul (by omega) (by omega) (by omega) scratch hscr hag, ← haddr]
  exact hQ j

private theorem c2LoadYWords_props (tblYQ : Fin 4 → L32) (cmd : W32)
    (hidx : ((cmd.ushiftRight 2) &&& 31#32).toNat < 20)
    (hQ : ∀ j : Fin 4, (tblYQ j).length = 8 ∧ words32Nat (tblYQ j) < p256) :
    (c2LoadYWords tblYQ cmd hidx).length = 8 ∧ words32Nat (c2LoadYWords tblYQ cmd hidx) < p256 := by
  unfold c2LoadYWords
  dsimp only
  split
  · exact ⟨natToWords32_length 8 _, by
      rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans (fpSub_lt_p256 ..)
        p256_lt_pow256)]
      exact fpSub_lt_p256 ..⟩
  · split
    · rename_i hlt
      exact ⟨by unfold tblYGWords rodataSlice; simp, tblYG_lt_p256 ⟨_, hlt⟩⟩
    · exact hQ _

private theorem natToWords32_fp_props (v : Nat) (hv : v < p256) :
    (natToWords32 8 v).length = 8 ∧ words32Nat (natToWords32 8 v) < p256 :=
  ⟨natToWords32_length 8 _, by
    rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans hv p256_lt_pow256)]
    exact hv⟩

private theorem setSReg_x13_comm (c : CSt) {r : Reg} (hr : r = .x1 ∨ r = .x10) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  rcases hr with rfl | rfl <;> rfl

private theorem setSReg_with_pc' (c : CSt) (r : Reg) (v npc : W32) :
    { setSReg c r v with pc := npc } = setSReg { c with pc := npc } r v := by
  cases r <;> rfl

private theorem commProj_pure (pc : W32) : commProj [(pc, .pure)] = [] := rfl
private theorem commProj_pure_cons (pc : W32) (rest : IoTr) :
    commProj ((pc, .pure) :: rest) = commProj rest := rfl

theorem c2_call_arg1 (pc k tgt : Nat) (ofs : Int64) (sz : Nat) (hk : k ≤ 10)
    (htgtEv : w32 tgt &&& ~~~1#32 = w32 tgt)
    (harg : decodeMegaBlock 2 pc 1 =
      some (if k = 0 then [(pc, .bin .add .x10 .x0 .x2, 2)]
            else [(pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * k)), 2)]))
    (hjal : checkJalAt 2 (pc + 2) .x1 ofs sz = true)
    (htgt : w32 (pc + 2) + ofs.toBitVec.setWidth 32 = w32 tgt)
    (hret : w32 (pc + 2) + w32 sz = w32 (pc + 2 + sz))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    let c1 := { setSReg (setSReg c0 .x10 (c2Slot k)) .x1 (w32 (pc + 2 + sz)) with pc := w32 tgt }
    CoreIoExec 2 [(w32 pc, .pure), (w32 (pc + 2), .pure)] (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 2 im) ∧
    c1.pc = w32 tgt ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
    getSReg c1 .x1 = w32 (pc + 2 + sz) ∧ getSReg c1 .x2 = c2Sp ∧
    getSReg c1 .x10 = c2Slot k ∧
    ∀ r, r ≠ .x1 → r ≠ .x10 → getSReg c1 r = getSReg c0 r := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  let ops := if k = 0 then [(pc, MegaMiniOp.bin .add .x10 .x0 .x2, 2)]
             else [(pc, MegaMiniOp.imm .addi .x10 .x2 (Int64.ofInt (32 * k)), 2)]
  let r0 := evalMegaBlock ops c0 im0 []
  have hblk := coreIoExec_of_megaBlock 2 1 pc ops harg c0 im0 [] hpc hnt hnp hld
    (by dsimp only [ops]; split <;> simp [MegaBlockPre, MegaMiniPre])
  dsimp only at hblk
  have hr0Eq : r0.1 = { setSReg c0 .x10 (c2Slot k) with pc := w32 (pc + 2) } ∧
      r0.2.1 = im0 ∧ r0.2.2.2 = [(w32 pc, .pure)] := by
    have hpc2 : c0.pc + 2#32 = w32 (pc + 2) := by
      rw [hpc]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    dsimp only [r0, ops]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, evalMegaBlock, execMegaMini, evalMegaBinOp, hpc2,
        show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add, hsp]
      exact ⟨rfl, trivial, trivial⟩
    · rw [ite_eq_right hk0]
      simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hpc2, hsp]
      have hi : (Int64.ofInt (32 * k)).toBitVec.setWidth 32 = w32 (32 * k) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, Int64.toBitVec_ofInt, BitVec.toNat_ofInt,
          BitVec.toNat_ofNat]
        omega
      rw [hi, c2Sp_add_slot hk]
      exact ⟨rfl, trivial, trivial⟩
  rw [hr0Eq.1, hr0Eq.2.1, hr0Eq.2.2] at hblk
  have htr0 : ({ setSReg c0 .x10 (c2Slot k) with pc := w32 (pc + 2) }).trapped = false := hnt
  have hnp0 : ({ setSReg c0 .x10 (c2Slot k) with pc := w32 (pc + 2) }).pendingWb = none := hnp
  have hj := coreIoExec_jal_tgt 2 (pc + 2) .x1 ofs sz (w32 tgt) (w32 (pc + 2 + sz))
    hjal hret htgt htgtEv { setSReg c0 .x10 (c2Slot k) with pc := w32 (pc + 2) } im0
    rfl htr0 hnp0 hld
  have hstEq : { setSReg { setSReg c0 .x10 (c2Slot k) with pc := w32 (pc + 2) }
      .x1 (w32 (pc + 2 + sz)) with pc := w32 tgt } =
      { setSReg (setSReg c0 .x10 (c2Slot k)) .x1 (w32 (pc + 2 + sz)) with pc := w32 tgt } := rfl
  rw [hstEq] at hj
  refine ⟨by simpa using hblk.trans (hj.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    rfl, hnt, hnp,
    by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), getSReg_setSReg_ne _ (by decide),
      hsp],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), getSReg_setSReg_same _ hw10],
    fun r h1n h10n => by
      rw [getSReg_with_pc, getSReg_setSReg_ne _ (Ne.symm h1n),
        getSReg_setSReg_ne _ (Ne.symm h10n)]⟩

theorem c2_call_arg2 (pc kd ka tgt : Nat) (ofs : Int64) (sz : Nat)
    (hkd : kd ≤ 10) (hka : ka ≤ 10) (htgtEv : w32 tgt &&& ~~~1#32 = w32 tgt)
    (harg : decodeMegaBlock 2 pc 2 = some
      [if kd = 0 then (pc, .bin .add .x10 .x0 .x2, 2)
         else (pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * kd)), 2),
       if ka = 0 then (pc + 2, .bin .add .x11 .x0 .x2, 2)
         else (pc + 2, .imm .addi .x11 .x2 (Int64.ofInt (32 * ka)), 2)])
    (hjal : checkJalAt 2 (pc + 4) .x1 ofs sz = true)
    (htgt : w32 (pc + 4) + ofs.toBitVec.setWidth 32 = w32 tgt)
    (hret : w32 (pc + 4) + w32 sz = w32 (pc + 4 + sz))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 tgt ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = w32 (pc + 4 + sz) ∧ getSReg c1 .x2 = c2Sp ∧
      getSReg c1 .x10 = c2Slot kd ∧ getSReg c1 .x11 = c2Slot ka := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have step1 : ∀ (op : MegaMiniOp) (rd : Reg) (k : Nat) (c : CSt),
      k ≤ 10 → isWritableSReg rd = true → rd ≠ .x2 → getSReg c .x2 = c2Sp →
      op = (if k = 0 then .bin .add rd .x0 .x2 else .imm .addi rd .x2 (Int64.ofInt (32 * k))) →
      let r := execMegaMini op 2 c im0 []
      r.1.pc = c.pc + 2#32 ∧ r.1.trapped = c.trapped ∧ r.1.pendingWb = c.pendingWb ∧
      getSReg r.1 rd = c2Slot k ∧ (∀ reg, reg ≠ rd → getSReg r.1 reg = getSReg c reg) ∧
      MegaMiniPre 2 op c [] ∧ r.2.1 = im0 ∧ r.2.2.1 = [] ∧ r.2.2.2 = .pure := by
    intro op rd k c hk hwr _ hspc hop
    subst hop
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, execMegaMini, evalMegaBinOp, getSReg_with_pc, MegaMiniPre,
        getSReg_setSReg_same _ hwr, show getSReg c .x0 = 0#32 from rfl, BitVec.zero_add, hspc]
      exact ⟨trivial, by cases rd <;> rfl, by cases rd <;> rfl, rfl,
        fun reg hr => getSReg_setSReg_ne _ (Ne.symm hr) _, trivial, trivial, trivial, trivial⟩
    · rw [ite_eq_right hk0]
      simp only [execMegaMini, evalMegaImmOp, getSReg_with_pc, MegaMiniPre,
        getSReg_setSReg_same _ hwr, hspc]
      have hi : (Int64.ofInt (32 * k)).toBitVec.setWidth 32 = w32 (32 * k) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, Int64.toBitVec_ofInt, BitVec.toNat_ofInt,
          BitVec.toNat_ofNat]
        omega
      rw [hi, c2Sp_add_slot hk]
      exact ⟨trivial, by cases rd <;> rfl, by cases rd <;> rfl, rfl,
        fun reg hr => getSReg_setSReg_ne _ (Ne.symm hr) _, trivial, trivial, trivial, trivial⟩
  let op0 := if kd = 0 then MegaMiniOp.bin .add .x10 .x0 .x2
             else .imm .addi .x10 .x2 (Int64.ofInt (32 * kd))
  let op1 := if ka = 0 then MegaMiniOp.bin .add .x11 .x0 .x2
             else .imm .addi .x11 .x2 (Int64.ofInt (32 * ka))
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, op0, 2), (pc + 2, op1, 2)]
  have harg' : decodeMegaBlock 2 pc 2 = some ops := by
    have heq : [if kd = 0 then (pc, MegaMiniOp.bin .add .x10 .x0 .x2, 2)
                  else (pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * kd)), 2),
                if ka = 0 then (pc + 2, .bin .add .x11 .x0 .x2, 2)
                  else (pc + 2, .imm .addi .x11 .x2 (Int64.ofInt (32 * ka)), 2)] = ops := by
      dsimp only [ops, op0, op1]; split <;> split <;> rfl
    rw [← heq]; exact harg
  have s0 := step1 op0 .x10 kd c0 hkd hw10 (by decide) hsp rfl
  let cA := (execMegaMini op0 2 c0 im0 []).1
  have s1 := step1 op1 .x11 ka cA hka hw11 (by decide)
    ((s0.2.2.2.2.1 .x2 (by decide)).trans hsp) rfl
  have hpre : MegaBlockPre 2 ops c0 im0 [] := by
    dsimp only [ops, MegaBlockPre]
    refine ⟨s0.2.2.2.2.2.1, ?_, trivial⟩
    simpa only [s0.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.1] using s1.2.2.2.2.2.1
  let r0 := evalMegaBlock ops c0 im0 []
  have hblk := coreIoExec_of_megaBlock 2 2 pc ops harg' c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  have hpcB : r0.1.pc = w32 (pc + 4) := by
    rw [show r0.1.pc = c0.pc + w32 (blockBytes ops) from evalMegaBlock_pc .., hpc]
    change w32 pc + 4#32 = w32 (pc + 4)
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have htrB : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpB : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hrEq : r0.1 = (execMegaMini op1 2 cA im0 []).1 ∧ r0.2.1 = im0 ∧ commProj r0.2.2.2 = [] := by
    dsimp only [r0, ops, evalMegaBlock]
    rw [s0.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2]
    change (execMegaMini op1 2 cA im0 []).1 = _ ∧ (execMegaMini op1 2 cA im0 []).2.1 = im0 ∧ _
    rw [s1.2.2.2.2.2.2.1, s1.2.2.2.2.2.2.2.2]
    exact ⟨rfl, rfl, rfl⟩
  have hj := coreIoExec_jal_tgt 2 (pc + 4) .x1 ofs sz (w32 tgt) (w32 (pc + 4 + sz))
    hjal hret htgt htgtEv r0.1 im0 hpcB htrB hnpB hld
  have hblk' : CoreIoExec 2 r0.2.2.2 (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = r0.1 ∧ im = im0) :=
    hblk.conseq (fun _ _ h => h) (fun c im ⟨hc, him, _, _, _⟩ => ⟨hc, him.trans hrEq.2.1⟩)
  refine ⟨_, { setSReg r0.1 .x1 (w32 (pc + 4 + sz)) with pc := w32 tgt },
    by rw [commProj_append, hrEq.2.2]; rfl,
    hblk'.trans hj,
    rfl, htrB, hnpB,
    by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hrEq.1,
        s1.2.2.2.2.1 .x2 (by decide), s0.2.2.2.2.1 .x2 (by decide), hsp],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hrEq.1,
        s1.2.2.2.2.1 .x10 (by decide), s0.2.2.2.1],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hrEq.1, s1.2.2.2.1]⟩

theorem c2_call_arg3 (pc kd ka kb tgt : Nat) (ofs : Int64) (sz : Nat)
    (hkd : kd ≤ 10) (hka : ka ≤ 10) (hkb : kb ≤ 10) (htgtEv : w32 tgt &&& ~~~1#32 = w32 tgt)
    (harg : decodeMegaBlock 2 pc 3 = some
      [if kd = 0 then (pc, .bin .add .x10 .x0 .x2, 2)
         else (pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * kd)), 2),
       if ka = 0 then (pc + 2, .bin .add .x11 .x0 .x2, 2)
         else (pc + 2, .imm .addi .x11 .x2 (Int64.ofInt (32 * ka)), 2),
       if kb = 0 then (pc + 4, .bin .add .x12 .x0 .x2, 2)
         else (pc + 4, .imm .addi .x12 .x2 (Int64.ofInt (32 * kb)), 2)])
    (hjal : checkJalAt 2 (pc + 6) .x1 ofs sz = true)
    (htgt : w32 (pc + 6) + ofs.toBitVec.setWidth 32 = w32 tgt)
    (hret : w32 (pc + 6) + w32 sz = w32 (pc + 6 + sz))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 tgt ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = w32 (pc + 6 + sz) ∧ getSReg c1 .x2 = c2Sp ∧
      getSReg c1 .x10 = c2Slot kd ∧ getSReg c1 .x11 = c2Slot ka ∧ getSReg c1 .x12 = c2Slot kb := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have step1 : ∀ (op : MegaMiniOp) (rd : Reg) (k : Nat) (c : CSt),
      k ≤ 10 → isWritableSReg rd = true → rd ≠ .x2 → getSReg c .x2 = c2Sp →
      op = (if k = 0 then .bin .add rd .x0 .x2 else .imm .addi rd .x2 (Int64.ofInt (32 * k))) →
      let r := execMegaMini op 2 c im0 []
      r.1.pc = c.pc + 2#32 ∧ r.1.trapped = c.trapped ∧ r.1.pendingWb = c.pendingWb ∧
      getSReg r.1 rd = c2Slot k ∧ (∀ reg, reg ≠ rd → getSReg r.1 reg = getSReg c reg) ∧
      MegaMiniPre 2 op c [] ∧ r.2.1 = im0 ∧ r.2.2.1 = [] ∧ r.2.2.2 = .pure := by
    intro op rd k c hk hwr _ hspc hop
    subst hop
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, execMegaMini, evalMegaBinOp, getSReg_with_pc, MegaMiniPre,
        getSReg_setSReg_same _ hwr, show getSReg c .x0 = 0#32 from rfl, BitVec.zero_add, hspc]
      exact ⟨trivial, by cases rd <;> rfl, by cases rd <;> rfl, rfl,
        fun reg hr => getSReg_setSReg_ne _ (Ne.symm hr) _, trivial, trivial, trivial, trivial⟩
    · rw [ite_eq_right hk0]
      simp only [execMegaMini, evalMegaImmOp, getSReg_with_pc, MegaMiniPre,
        getSReg_setSReg_same _ hwr, hspc]
      have hi : (Int64.ofInt (32 * k)).toBitVec.setWidth 32 = w32 (32 * k) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, Int64.toBitVec_ofInt, BitVec.toNat_ofInt,
          BitVec.toNat_ofNat]
        omega
      rw [hi, c2Sp_add_slot hk]
      exact ⟨trivial, by cases rd <;> rfl, by cases rd <;> rfl, rfl,
        fun reg hr => getSReg_setSReg_ne _ (Ne.symm hr) _, trivial, trivial, trivial, trivial⟩
  let op0 := if kd = 0 then MegaMiniOp.bin .add .x10 .x0 .x2
             else .imm .addi .x10 .x2 (Int64.ofInt (32 * kd))
  let op1 := if ka = 0 then MegaMiniOp.bin .add .x11 .x0 .x2
             else .imm .addi .x11 .x2 (Int64.ofInt (32 * ka))
  let op2 := if kb = 0 then MegaMiniOp.bin .add .x12 .x0 .x2
             else .imm .addi .x12 .x2 (Int64.ofInt (32 * kb))
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, op0, 2), (pc + 2, op1, 2), (pc + 4, op2, 2)]
  have harg' : decodeMegaBlock 2 pc 3 = some ops := by
    have heq : [if kd = 0 then (pc, MegaMiniOp.bin .add .x10 .x0 .x2, 2)
                  else (pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * kd)), 2),
                if ka = 0 then (pc + 2, .bin .add .x11 .x0 .x2, 2)
                  else (pc + 2, .imm .addi .x11 .x2 (Int64.ofInt (32 * ka)), 2),
                if kb = 0 then (pc + 4, .bin .add .x12 .x0 .x2, 2)
                  else (pc + 4, .imm .addi .x12 .x2 (Int64.ofInt (32 * kb)), 2)] = ops := by
      dsimp only [ops, op0, op1, op2]; split <;> split <;> split <;> rfl
    rw [← heq]; exact harg
  have s0 := step1 op0 .x10 kd c0 hkd hw10 (by decide) hsp rfl
  let cA := (execMegaMini op0 2 c0 im0 []).1
  have s1 := step1 op1 .x11 ka cA hka hw11 (by decide)
    ((s0.2.2.2.2.1 .x2 (by decide)).trans hsp) rfl
  let cB := (execMegaMini op1 2 cA im0 []).1
  have s2 := step1 op2 .x12 kb cB hkb hw12 (by decide)
    ((s1.2.2.2.2.1 .x2 (by decide)).trans ((s0.2.2.2.2.1 .x2 (by decide)).trans hsp)) rfl
  have hpre : MegaBlockPre 2 ops c0 im0 [] := by
    dsimp only [ops, MegaBlockPre]
    rw [s0.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.1]
    refine ⟨s0.2.2.2.2.2.1, s1.2.2.2.2.2.1, ?_, trivial⟩
    change MegaMiniPre 2 op2 cB (execMegaMini op1 2 cA im0 []).2.2.1
    rw [s1.2.2.2.2.2.2.2.1]
    exact s2.2.2.2.2.2.1
  let r0 := evalMegaBlock ops c0 im0 []
  have hblk := coreIoExec_of_megaBlock 2 3 pc ops harg' c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  have hpcC : r0.1.pc = w32 (pc + 6) := by
    rw [show r0.1.pc = c0.pc + w32 (blockBytes ops) from evalMegaBlock_pc .., hpc]
    change w32 pc + 6#32 = w32 (pc + 6)
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have htrC : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpC : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hrEq : r0.1 = (execMegaMini op2 2 cB im0 []).1 ∧ r0.2.1 = im0 ∧ commProj r0.2.2.2 = [] := by
    dsimp only [r0, ops, evalMegaBlock]
    rw [s0.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2]
    have h1 : (execMegaMini op1 2 cA im0 []).2.1 = im0 := s1.2.2.2.2.2.2.1
    have h2 : (execMegaMini op1 2 cA im0 []).2.2.1 = [] := s1.2.2.2.2.2.2.2.1
    have h3 : (execMegaMini op1 2 cA im0 []).2.2.2 = .pure := s1.2.2.2.2.2.2.2.2
    rw [h1, h2, h3]
    change (execMegaMini op2 2 cB im0 []).1 = _ ∧ (execMegaMini op2 2 cB im0 []).2.1 = im0 ∧ _
    rw [s2.2.2.2.2.2.2.1, s2.2.2.2.2.2.2.2.2]
    exact ⟨rfl, rfl, rfl⟩
  have hj := coreIoExec_jal_tgt 2 (pc + 6) .x1 ofs sz (w32 tgt) (w32 (pc + 6 + sz))
    hjal hret htgt htgtEv r0.1 im0 hpcC htrC hnpC hld
  have hblk' : CoreIoExec 2 r0.2.2.2 (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = r0.1 ∧ im = im0) :=
    hblk.conseq (fun _ _ h => h) (fun c im ⟨hc, him, _, _, _⟩ => ⟨hc, him.trans hrEq.2.1⟩)
  refine ⟨_, { setSReg r0.1 .x1 (w32 (pc + 6 + sz)) with pc := w32 tgt },
    by rw [commProj_append, hrEq.2.2]; rfl,
    hblk'.trans hj,
    rfl, htrC, hnpC,
    by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hrEq.1,
        s2.2.2.2.2.1 .x2 (by decide), s1.2.2.2.2.1 .x2 (by decide),
        s0.2.2.2.2.1 .x2 (by decide), hsp],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hrEq.1,
        s2.2.2.2.2.1 .x10 (by decide), s1.2.2.2.2.1 .x10 (by decide), s0.2.2.2.1],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hrEq.1,
        s2.2.2.2.2.1 .x11 (by decide), s1.2.2.2.1],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hrEq.1, s2.2.2.2.1]⟩

theorem c2_call_pop18 (pc k : Nat) (ofs : Int64) (hk : k ≤ 10)
    (harg : decodeMegaBlock 2 pc 1 =
      some (if k = 0 then [(pc, .bin .add .x10 .x0 .x2, 2)]
            else [(pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * k)), 2)]))
    (hjal : checkJalAt 2 (pc + 2) .x1 ofs 2 = true)
    (htgt : w32 (pc + 2) + ofs.toBitVec.setWidth 32 = 0x6dc#32)
    (hret : w32 (pc + 2) + 2#32 = w32 (pc + 4))
    (hev : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 2) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 4) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 ((c2Slot k).toNat / 4) ((c2Slot k).toNat / 4 + 8) ∧
      readWords im1 (c2Slot k) 8 = ws ∧ getSReg c1 .x2 = c2Sp := by
  have hA := c2_call_arg1 pc k 0x6dc ofs 2 hk (by decide) harg hjal htgt hret c0 im0 hpc hnt hnp hld
    hsp
  have hkN := c2Slot_toNat hk
  obtain ⟨trB, cB, im1, hcmB, hexB, hpcB, hntB, hnpB, hld1, hag1, hrd1, hfrB⟩ :=
    c2_pop8_x18_exec _ im0 (c2Slot k) (w32 (pc + 4)) ws hwsLen hA.2.1 hA.2.2.1 hA.2.2.2.1 hld
      hA.2.2.2.2.1 hev hA.2.2.2.2.2.2.1 (by change 2944 ≤ _; omega) (by omega) (by omega)
  exact ⟨_, cB, im1, by rw [commProj_append, hcmB]; rfl,
    hA.1.trans (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcB, hntB, hnpB, hld1, hag1, hrd1, (hfrB .x2).trans hA.2.2.2.2.2.1⟩

theorem c2_call_push19 (pc k : Nat) (ofs : Int64) (hk : k ≤ 10)
    (harg : decodeMegaBlock 2 pc 1 =
      some (if k = 0 then [(pc, .bin .add .x10 .x0 .x2, 2)]
            else [(pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * k)), 2)]))
    (hjal : checkJalAt 2 (pc + 2) .x1 ofs 2 = true)
    (htgt : w32 (pc + 2) + ofs.toBitVec.setWidth 32 = 0x700#32)
    (hret : w32 (pc + 2) + 2#32 = w32 (pc + 4))
    (hev : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsLen : ws.length = 8)
    (hrd : readWords im0 (c2Slot k) 8 = ws)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 3) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 4) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ getSReg c1 .x2 = c2Sp := by
  have hA := c2_call_arg1 pc k 0x700 ofs 2 hk (by decide) harg hjal htgt hret c0 im0 hpc hnt hnp hld
    hsp
  have hkN := c2Slot_toNat hk
  obtain ⟨trB, cB, hcmB, hexB, hpcB, hntB, hnpB, hfrB⟩ :=
    c2_push8_x19_exec _ im0 (c2Slot k) (w32 (pc + 4)) ws hwsLen hA.2.1 hA.2.2.1 hA.2.2.2.1 hld
      hA.2.2.2.2.1 hev hA.2.2.2.2.2.2.1 (by omega) (by omega) hrd
  exact ⟨_, cB, by rw [commProj_append, hcmB]; rfl,
    hA.1.trans (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcB, hntB, hnpB, (hfrB .x2 (by decide)).trans hA.2.2.2.2.2.1⟩

theorem c2_call_pop17_x13 (pc k : Nat) (ofs : Int64) (hk : k ≤ 10)
    (harg : decodeMegaBlock 2 pc 1 =
      some (if k = 0 then [(pc, .bin .add .x10 .x0 .x2, 2)]
            else [(pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * k)), 2)]))
    (hjal : checkJalAt 2 (pc + 2) .x1 ofs 2 = true)
    (htgt : w32 (pc + 2) + ofs.toBitVec.setWidth 32 = 0x6bc#32)
    (hret : w32 (pc + 2) + 2#32 = w32 (pc + 4))
    (hev : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 1) ∧
      CoreIoExec 2 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 4) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 ((c2Slot k).toNat / 4) ((c2Slot k).toNat / 4 + 8) ∧
      readWords im1 (c2Slot k) 8 = ws ∧ getSReg c1 .x2 = c2Sp := by
  let cA := { setSReg (setSReg c0 .x10 (c2Slot k)) .x1 (w32 (pc + 4)) with pc := 0x6bc#32 }
  have hA0 := c2_call_arg1 pc k 0x6bc ofs 2 hk (by decide) harg hjal htgt hret c0 im0 hpc hnt hnp
    hld hsp
  have hkN := c2Slot_toNat hk
  obtain ⟨trB, cB, im1, hcmB, hexB, hpcB, hntB, hnpB, hld1, hag1, hrd1, hfrB⟩ :=
    c2_pop8_x17_exec cA im0 (c2Slot k) (w32 (pc + 4)) ws hwsLen hA0.2.1 hA0.2.2.1 hA0.2.2.2.1 hld
      hA0.2.2.2.2.1 hev hA0.2.2.2.2.2.2.1 (by change 2944 ≤ _; omega) (by omega) (by omega)
  have hArgEx : CoreIoExec 2 [(w32 pc, .pure), (w32 (pc + 2), .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cA .x13 v) ∧ im = im0) := by
    refine (CoreIoExec.exists_elim (P := fun v c im => c = setSReg c0 .x13 v ∧ im = im0) fun v =>
      ?_).conseq
      (fun c im ⟨⟨v, hv⟩, him⟩ => ⟨v, hv, him⟩) (fun _ _ h => h)
    have hspV : getSReg (setSReg c0 .x13 v) .x2 = c2Sp := by
      rw [getSReg_setSReg_ne _ (by decide)]; exact hsp
    have hAv := c2_call_arg1 pc k 0x6bc ofs 2 hk (by decide) harg hjal htgt hret
      (setSReg c0 .x13 v) im0 hpc hnt hnp hld hspV
    refine hAv.1.conseq (fun _ _ h => h) (fun c im ⟨hc, him, _, _, _⟩ => ⟨⟨v, ?_⟩, him⟩)
    rw [hc, setSReg_x13_comm _ (Or.inr rfl), setSReg_x13_comm _ (Or.inl rfl), setSReg_with_pc']
  exact ⟨_, cB, im1, by rw [commProj_append, hcmB]; rfl, hArgEx.trans hexB,
    hpcB, hntB, hnpB, hld1, hag1, hrd1,
      (hfrB .x2 (by decide) (by decide) (by decide)).trans hA0.2.2.2.2.2.1⟩

theorem c2_call_push17 (pc k : Nat) (ofs : Int64) (hk : k ≤ 10)
    (harg : decodeMegaBlock 2 pc 1 =
      some (if k = 0 then [(pc, .bin .add .x10 .x0 .x2, 2)]
            else [(pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * k)), 2)]))
    (hjal : checkJalAt 2 (pc + 2) .x1 ofs 2 = true)
    (htgt : w32 (pc + 2) + ofs.toBitVec.setWidth 32 = 0x6cc#32)
    (hret : w32 (pc + 2) + 2#32 = w32 (pc + 4))
    (hev : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsLen : ws.length = 8)
    (hrd : readWords im0 (c2Slot k) 8 = ws)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 1) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 4) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ getSReg c1 .x2 = c2Sp := by
  have hA := c2_call_arg1 pc k 0x6cc ofs 2 hk (by decide) harg hjal htgt hret c0 im0 hpc hnt hnp hld
    hsp
  have hkN := c2Slot_toNat hk
  obtain ⟨trB, cB, hcmB, hexB, hpcB, hntB, hnpB, hfrB⟩ :=
    c2_push8_x17_exec _ im0 (c2Slot k) (w32 (pc + 4)) ws hwsLen hA.2.1 hA.2.2.1 hA.2.2.2.1 hld
      hA.2.2.2.2.1 hev hA.2.2.2.2.2.2.1 (by omega) (by omega) hrd
  exact ⟨_, cB, by rw [commProj_append, hcmB]; rfl,
    hA.1.trans (hexB.conseq (fun c im h => ⟨⟨_, h.1.trans (setSReg_x13_self _).symm⟩, h.2.1⟩)
      (fun _ _ h => h)),
    hpcB, hntB, hnpB, (hfrB .x2 (by decide) (by decide) (by decide)).trans hA.2.2.2.2.2.1⟩

private theorem c2_call_mul (pc kd ka kb : Nat) (ofs : Int64)
    (hkd : kd ≤ 10) (hka : ka ≤ 10) (hkb : kb ≤ 10)
    (harg : decodeMegaBlock 2 pc 3 = some
      [if kd = 0 then (pc, .bin .add .x10 .x0 .x2, 2)
         else (pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * kd)), 2),
       if ka = 0 then (pc + 2, .bin .add .x11 .x0 .x2, 2)
         else (pc + 2, .imm .addi .x11 .x2 (Int64.ofInt (32 * ka)), 2),
       if kb = 0 then (pc + 4, .bin .add .x12 .x0 .x2, 2)
         else (pc + 4, .imm .addi .x12 .x2 (Int64.ofInt (32 * kb)), 2)])
    (hjal : checkJalAt 2 (pc + 6) .x1 ofs 2 = true)
    (htgt : w32 (pc + 6) + ofs.toBitVec.setWidth 32 = 0x300#32)
    (hret : w32 (pc + 6) + 2#32 = w32 (pc + 8))
    (hev : w32 (pc + 8) &&& ~~~1#32 = w32 (pc + 8))
    (c0 : CSt) (im0 : Imem) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (haRd : readWords im0 (c2Slot ka) 8 = as) (hbRd : readWords im0 (c2Slot kb) 8 = bs)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr = c2MulComm as bs ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 8) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c2Sp.toNat - 64) / 4 ∨ c2Sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < (c2Slot kd).toNat / 4 ∨ (c2Slot kd).toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 (c2Slot kd) 8 = natToWords32 8 (montMul (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x2 = c2Sp := by
  obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, h1A, h2A, h10A, h11A, h12A⟩ :=
    c2_call_arg3 pc kd ka kb 0x300 ofs 2 hkd hka hkb (by decide) harg hjal htgt hret
      c0 im0 hpc hnt hnp hld hsp
  have hkdN := c2Slot_toNat hkd
  have hkaN := c2Slot_toNat hka
  have hkbN := c2Slot_toNat hkb
  have hspN : c2Sp.toNat = 0x0ea0 := by decide
  obtain ⟨trB, cB, im1, hcmB, hexB, hpcB, hntB, hnpB, hld1, hag1, hrd1, _, h2B⟩ :=
    c2_fe_mul_2c_master_exec cA im0 (c2Slot kd) (c2Slot ka) (c2Slot kb) c2Sp (w32 (pc + 8))
      as bs haLen hbLen haLt hbLt hpcA hntA hnpA hld h2A h1A hev h10A h11A h12A
      (by change 2944 + 64 ≤ _; omega) (by omega) (by omega)
      (by change 2944 ≤ _; omega) (by omega) (by omega)
      (by omega) (by omega) haRd (Or.inr (by omega))
      (by omega) (by omega) hbRd (Or.inr (by omega))
  exact ⟨_, cB, im1, by rw [commProj_append, hcmA, hcmB]; rfl,
    hexA.trans (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcB, hntB, hnpB, hld1, hag1, hrd1, h2B⟩

private theorem c2_call_mul_nodisp (pc kd ka kb : Nat) (ofs : Int64)
    (hkd : kd ≤ 10) (hka : ka ≤ 10) (hkb : kb ≤ 10)
    (harg : decodeMegaBlock 2 pc 3 = some
      [if kd = 0 then (pc, .bin .add .x10 .x0 .x2, 2)
         else (pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * kd)), 2),
       if ka = 0 then (pc + 2, .bin .add .x11 .x0 .x2, 2)
         else (pc + 2, .imm .addi .x11 .x2 (Int64.ofInt (32 * ka)), 2),
       if kb = 0 then (pc + 4, .bin .add .x12 .x0 .x2, 2)
         else (pc + 4, .imm .addi .x12 .x2 (Int64.ofInt (32 * kb)), 2)])
    (hjal : checkJalAt 2 (pc + 6) .x1 ofs 2 = true)
    (htgt : w32 (pc + 6) + ofs.toBitVec.setWidth 32 = 0x338#32)
    (hret : w32 (pc + 6) + 2#32 = w32 (pc + 8))
    (hev : w32 (pc + 8) &&& ~~~1#32 = w32 (pc + 8))
    (c0 : CSt) (im0 : Imem) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (haRd : readWords im0 (c2Slot ka) 8 = as) (hbRd : readWords im0 (c2Slot kb) 8 = bs)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr = c2MulNodispComm as bs ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 8) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c2Sp.toNat - 64) / 4 ∨ c2Sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < (c2Slot kd).toNat / 4 ∨ (c2Slot kd).toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 (c2Slot kd) 8 = natToWords32 8 (montMul (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x2 = c2Sp := by
  obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, h1A, h2A, h10A, h11A, h12A⟩ :=
    c2_call_arg3 pc kd ka kb 0x338 ofs 2 hkd hka hkb (by decide) harg hjal htgt hret
      c0 im0 hpc hnt hnp hld hsp
  have hkdN := c2Slot_toNat hkd
  have hkaN := c2Slot_toNat hka
  have hkbN := c2Slot_toNat hkb
  have hspN : c2Sp.toNat = 0x0ea0 := by decide
  obtain ⟨trB, cB, im1, hcmB, hexB, hpcB, hntB, hnpB, hld1, hag1, hrd1, _, h2B⟩ :=
    c2_fe_mul_2c_nodisp_master_exec cA im0 (c2Slot kd) (c2Slot ka) (c2Slot kb) c2Sp (w32 (pc + 8))
      as bs haLen hbLen haLt hbLt hpcA hntA hnpA hld h2A h1A hev h10A h11A h12A
      (by change 2944 + 64 ≤ _; omega) (by omega) (by omega)
      (by change 2944 ≤ _; omega) (by omega) (by omega)
      (by omega) (by omega) haRd (Or.inr (by omega))
      (by omega) (by omega) hbRd (Or.inr (by omega))
  exact ⟨_, cB, im1, by rw [commProj_append, hcmA, hcmB]; rfl,
    hexA.trans (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcB, hntB, hnpB, hld1, hag1, hrd1, h2B⟩

private theorem c2_call_dbl (pc kd ka : Nat) (ofs : Int64) (hkd : kd ≤ 10) (hka : ka ≤ 10)
    (harg : decodeMegaBlock 2 pc 2 = some
      [if kd = 0 then (pc, .bin .add .x10 .x0 .x2, 2)
         else (pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * kd)), 2),
       if ka = 0 then (pc + 2, .bin .add .x11 .x0 .x2, 2)
         else (pc + 2, .imm .addi .x11 .x2 (Int64.ofInt (32 * ka)), 2)])
    (hjal : checkJalAt 2 (pc + 4) .x1 ofs 2 = true)
    (htgt : w32 (pc + 4) + ofs.toBitVec.setWidth 32 = 0x280#32)
    (hret : w32 (pc + 4) + 2#32 = w32 (pc + 6))
    (hev : w32 (pc + 6) &&& ~~~1#32 = w32 (pc + 6))
    (c0 : CSt) (im0 : Imem) (as : L32) (haLen : as.length = 8) (haLt : words32Nat as < p256)
    (haRd : readWords im0 (c2Slot ka) 8 = as)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 6) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 ((c2Slot kd).toNat / 4) ((c2Slot kd).toNat / 4 + 8) ∧
      readWords im1 (c2Slot kd) 8 = natToWords32 8 (fpAdd (words32Nat as) (words32Nat as)) ∧
      getSReg c1 .x2 = c2Sp := by
  obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, h1A, h2A, h10A, h11A⟩ :=
    c2_call_arg2 pc kd ka 0x280 ofs 2 hkd hka (by decide) harg hjal htgt hret c0 im0 hpc hnt hnp hld
      hsp
  have hkdN := c2Slot_toNat hkd
  have hkaN := c2Slot_toNat hka
  obtain ⟨trB, cB, im1, hcmB, hexB, hpcB, hntB, hnpB, hld1, hag1, hrd1, _, h2B⟩ :=
    c2_fe_double_exec cA im0 (c2Slot kd) (c2Slot ka) (w32 (pc + 6)) as haLen haLt
      hpcA hntA hnpA hld h10A h11A h1A hev
      (by change 2944 ≤ _; omega) (by omega) (by omega) (by omega) (by omega) haRd
  exact ⟨_, cB, im1, by rw [commProj_append, hcmA, hcmB]; rfl,
    hexA.trans (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcB, hntB, hnpB, hld1, hag1, hrd1, h2B.trans h2A⟩

private theorem c2_call_add (pc kd ka kb : Nat) (ofs : Int64)
    (hkd : kd ≤ 10) (hka : ka ≤ 10) (hkb : kb ≤ 10)
    (harg : decodeMegaBlock 2 pc 3 = some
      [if kd = 0 then (pc, .bin .add .x10 .x0 .x2, 2)
         else (pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * kd)), 2),
       if ka = 0 then (pc + 2, .bin .add .x11 .x0 .x2, 2)
         else (pc + 2, .imm .addi .x11 .x2 (Int64.ofInt (32 * ka)), 2),
       if kb = 0 then (pc + 4, .bin .add .x12 .x0 .x2, 2)
         else (pc + 4, .imm .addi .x12 .x2 (Int64.ofInt (32 * kb)), 2)])
    (hjal : checkJalAt 2 (pc + 6) .x1 ofs 2 = true)
    (htgt : w32 (pc + 6) + ofs.toBitVec.setWidth 32 = 0x12c#32)
    (hret : w32 (pc + 6) + 2#32 = w32 (pc + 8))
    (hev : w32 (pc + 8) &&& ~~~1#32 = w32 (pc + 8))
    (c0 : CSt) (im0 : Imem) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (haRd : readWords im0 (c2Slot ka) 8 = as) (hbRd : readWords im0 (c2Slot kb) 8 = bs)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 8) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 ((c2Slot kd).toNat / 4) ((c2Slot kd).toNat / 4 + 8) ∧
      readWords im1 (c2Slot kd) 8 = natToWords32 8 (fpAdd (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x2 = c2Sp := by
  obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, h1A, h2A, h10A, h11A, h12A⟩ :=
    c2_call_arg3 pc kd ka kb 0x12c ofs 2 hkd hka hkb (by decide) harg hjal htgt hret
      c0 im0 hpc hnt hnp hld hsp
  have hkdN := c2Slot_toNat hkd
  have hkaN := c2Slot_toNat hka
  have hkbN := c2Slot_toNat hkb
  obtain ⟨trB, cB, im1, hcmB, hexB, hpcB, hntB, hnpB, hld1, hag1, hrd1, _, h2B⟩ :=
    c2_fe_add_exec cA im0 (c2Slot kd) (c2Slot ka) (c2Slot kb) (w32 (pc + 8)) as bs
      haLen hbLen haLt hbLt hpcA hntA hnpA hld h10A h11A h12A h1A hev
      (by change 2944 ≤ _; omega) (by omega) (by omega)
      (by omega) (by omega) haRd (by omega) (by omega) hbRd
  exact ⟨_, cB, im1, by rw [commProj_append, hcmA, hcmB]; rfl,
    hexA.trans (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcB, hntB, hnpB, hld1, hag1, hrd1, h2B.trans h2A⟩

private theorem c2_call_sub (pc kd ka kb : Nat) (ofs : Int64)
    (hkd : kd ≤ 10) (hka : ka ≤ 10) (hkb : kb ≤ 10)
    (harg : decodeMegaBlock 2 pc 3 = some
      [if kd = 0 then (pc, .bin .add .x10 .x0 .x2, 2)
         else (pc, .imm .addi .x10 .x2 (Int64.ofInt (32 * kd)), 2),
       if ka = 0 then (pc + 2, .bin .add .x11 .x0 .x2, 2)
         else (pc + 2, .imm .addi .x11 .x2 (Int64.ofInt (32 * ka)), 2),
       if kb = 0 then (pc + 4, .bin .add .x12 .x0 .x2, 2)
         else (pc + 4, .imm .addi .x12 .x2 (Int64.ofInt (32 * kb)), 2)])
    (hjal : checkJalAt 2 (pc + 6) .x1 ofs 4 = true)
    (htgt : w32 (pc + 6) + ofs.toBitVec.setWidth 32 = 0x08#32)
    (hret : w32 (pc + 6) + 4#32 = w32 (pc + 10))
    (hev : w32 (pc + 10) &&& ~~~1#32 = w32 (pc + 10))
    (c0 : CSt) (im0 : Imem) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (haRd : readWords im0 (c2Slot ka) 8 = as) (hbRd : readWords im0 (c2Slot kb) 8 = bs)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 10) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 ((c2Slot kd).toNat / 4) ((c2Slot kd).toNat / 4 + 8) ∧
      readWords im1 (c2Slot kd) 8 = natToWords32 8 (fpSub (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x2 = c2Sp := by
  obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, h1A, h2A, h10A, h11A, h12A⟩ :=
    c2_call_arg3 pc kd ka kb 0x08 ofs 4 hkd hka hkb (by decide) harg hjal htgt hret
      c0 im0 hpc hnt hnp hld hsp
  have hkdN := c2Slot_toNat hkd
  have hkaN := c2Slot_toNat hka
  have hkbN := c2Slot_toNat hkb
  obtain ⟨trB, cB, im1, hcmB, hexB, hpcB, hntB, hnpB, hld1, hag1, hrd1, _, h2B⟩ :=
    fe_sub_exec 2 (Or.inr (Or.inr rfl)) cA im0 (c2Slot kd) (c2Slot ka) (c2Slot kb) (w32 (pc + 10))
      as bs haLen hbLen haLt hbLt hpcA hntA hnpA hld h10A h11A h12A h1A hev
      (by change 2944 ≤ _; omega) (by omega) (by omega)
      (by omega) (by omega) haRd (by omega) (by omega) hbRd
  exact ⟨_, cB, im1, by rw [commProj_append, hcmA, hcmB]; rfl,
    hexA.trans (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcB, hntB, hnpB, hld1, hag1, hrd1, h2B.trans h2A⟩

/-! ## 3. `.Lc2_done` (`0x930..0x936`) & `.Lc2_exch` (`0x884..0x890`) -/

private noncomputable def c2DoneOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x930, .imm .addi .x13 .x0 16, 2), (0x932, .evSet .x13, 2),
   (0x934, .imm .addi .x2 .x2 352, 2)]

private theorem cert_c2Done : decodeMegaBlock 2 0x930 3 = some c2DoneOps := by decide
private theorem cert_c2Halt : checkHaltAt 2 0x936 = true := by decide

theorem c2_done_exec (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0x930#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) :
    ∃ tr c1,
      commProj tr = [.evSet 0x10#24, .halt] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = true ∧ c.pc = megaHaltPc 2 ∧
          MegaImemLoaded 2 im) ∧
      c1.trapped = true ∧ c1.pc = megaHaltPc 2 := by
  have hw13 : isWritableSReg .x13 = true := by decide
  let r0 := evalMegaBlock c2DoneOps c0 im0 []
  have hblk := coreIoExec_of_megaBlock 2 3 0x930 c2DoneOps cert_c2Done c0 im0 [] hpc hnt hnp hld
    (by simp [c2DoneOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk
  have hpc1 : r0.1.pc = 0x936#32 := by
    rw [show r0.1.pc = c0.pc + w32 (blockBytes c2DoneOps) from evalMegaBlock_pc .., hpc]; decide
  have hcm0 : commProj r0.2.2.2 = [.evSet 0x10#24] := by
    dsimp only [r0, c2DoneOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj, BioIoOp.isComm]
    simp only [getSReg_with_pc, getSReg_setSReg_same _ hw13,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add]
    decide
  have hhalt := coreIoExec_halt 2 0x936 cert_c2Halt r0.1 im0 hpc1
    ((evalMegaBlock_trapped ..).trans hnt) ((evalMegaBlock_pendingWb ..).trans hnp) hld
  refine ⟨_, { r0.1 with trapped := true },
    by rw [commProj_append, show commProj (evalMegaBlock c2DoneOps c0 im0 []).2.2.2 =
      [.evSet 0x10#24] from hcm0]
       rfl,
    hblk.trans (hhalt.conseq (fun c im h => ⟨h.1, h.2.1⟩)
      (fun c im ⟨hc, him, htr, hpc', hld'⟩ => ⟨hc, him, htr, hpc', hld'⟩)),
    rfl, hpc1⟩

private theorem cert_c2Exch1A :
    decodeMegaBlock 2 0x884 1 = some [(0x884, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c2Exch1J : checkJalAt 2 0x886 .x1 (-426) 2 = true := by decide
private theorem cert_c2Exch2A :
    decodeMegaBlock 2 0x888 1 = some [(0x888, .imm .addi .x10 .x2 64, 2)] := by decide
private theorem cert_c2Exch2J : checkJalAt 2 0x88a .x1 (-394) 2 = true := by decide
private theorem cert_c2Exch3A :
    decodeMegaBlock 2 0x88c 1 = some [(0x88c, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c2Exch3J : checkJalAt 2 0x88e .x1 (-434) 2 = true := by decide
private theorem cert_c2ExchJmp : checkJalAt 2 0x890 .x0 (-128) 2 = true := by decide

private theorem c2_exch_exec (c0 : CSt) (im0 : Imem) (tblYQ : Fin 4 → L32) (z3 x3 y3 : L32)
    (hzLen : z3.length = 8) (hxLen : x3.length = 8) (hyLen : y3.length = 8)
    (hzRd : readWords im0 (c2Slot 2) 8 = z3)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hpc : c0.pc = 0x884#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr = x3.map (.fifoPop 2) ++ z3.map (.fifoPush 3) ++ y3.map (.fifoPop 2) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x810#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 0) 8 = x3 ∧ readWords im1 (c2Slot 1) 8 = y3 ∧
      readWords im1 (c2Slot 2) 8 = z3 ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j := by
  obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hx1, hsp1⟩ :=
    c2_call_pop18 0x884 0 (-426) (by decide) cert_c2Exch1A cert_c2Exch1J (by decide) (by decide)
      (by decide) c0 im0 x3 hxLen hpc hnt hnp hld hsp
  have hz1 : readWords im1 (c2Slot 2) 8 = z3 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hzRd
  obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, hsp2⟩ :=
    c2_call_push19 0x888 2 (-394) (by decide) cert_c2Exch2A cert_c2Exch2J (by decide) (by decide)
      (by decide) c1 im1 z3 hzLen hz1 hpc1 hnt1 hnp1 hld1 hsp1
  obtain ⟨tr3, c3, im2, hcm3, hex3, hpc3, hnt3, hnp3, hld2, hag2, hy2, hsp3⟩ :=
    c2_call_pop18 0x88c 1 (-434) (by decide) cert_c2Exch3A cert_c2Exch3J (by decide) (by decide)
      (by decide) c2 im1 y3 hyLen hpc2 hnt2 hnp2 hld1 hsp2
  have hjmp := coreIoExec_jal_tgt 2 0x890 .x0 (-128) 2 0x810#32 0x892#32 cert_c2ExchJmp
    (by decide) (by decide) (by decide) c3 im2 hpc3 hnt3 hnp3 hld2
  refine ⟨_, { c3 with pc := 0x810#32 }, im2,
    by rw [commProj_append, commProj_append, commProj_append, hcm1, hcm2, hcm3]
       simp [commProj, BioIoOp.isComm, List.append_assoc],
    ((hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjmp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    rfl, hnt3, hnp3, hld2, hsp3,
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hx1, hy2,
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hz1,
    c2_tblQ_frame (by decide) (c2_tblQ_frame (by decide) hQ hag1) hag2⟩

/-! ## 4. `.Lc2_dbl_body` (`0x8b4..0x92c` → `.Lc2_exch`) -/

private noncomputable def c2DblPushD0OpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0x8ba, .imm .addi .x10 .x2 96, 2), (0x8bc, .lwFifo 1 .x10 0, 4),
   (0x8c0, .lwFifo 1 .x10 4, 4), (0x8c4, .lwFifo 1 .x10 8, 4),
   (0x8c8, .lwFifo 1 .x10 12, 4), (0x8cc, .lwFifo 1 .x10 16, 4)]

private noncomputable def c2DblPushD0OpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x8d0, .lw .x13 .x10 20, 2), (0x8d2, .fifoPush 1 .x13, 2),
   (0x8d4, .lwFifo 1 .x10 24, 4), (0x8d8, .lwFifo 1 .x10 28, 4)]

private noncomputable def c2DblPushZ1HiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x90e, .imm .addi .x10 .x2 64, 2), (0x910, .lwFifo 1 .x10 12, 4),
   (0x914, .lwFifo 1 .x10 16, 4), (0x918, .lw .x13 .x10 20, 2),
   (0x91a, .fifoPush 1 .x13, 2), (0x91c, .lwFifo 1 .x10 24, 4),
   (0x920, .lwFifo 1 .x10 28, 4)]

private theorem cert_c2Dbl1A : decodeMegaBlock 2 0x8b4 2 = some
    [(0x8b4, .imm .addi .x10 .x2 96, 2), (0x8b6, .imm .addi .x11 .x2 32, 2)] := by decide
private theorem cert_c2Dbl1J : checkJalAt 2 0x8b8 .x1 (-1592) 2 = true := by decide
private theorem cert_c2DblPushA : decodeMegaBlock 2 0x8ba 6 = some c2DblPushD0OpsA := by decide
private theorem cert_c2DblPushB : decodeMegaBlock 2 0x8d0 4 = some c2DblPushD0OpsB := by decide
private theorem cert_c2Dbl2A : decodeMegaBlock 2 0x8dc 3 = some
    [(0x8dc, .imm .addi .x10 .x2 128, 2), (0x8de, .imm .addi .x11 .x2 96, 2),
     (0x8e0, .imm .addi .x12 .x2 96, 2)] := by decide
private theorem cert_c2Dbl2J : checkJalAt 2 0x8e2 .x1 (-1450) 2 = true := by decide
private theorem cert_c2Dbl3A : decodeMegaBlock 2 0x8e4 3 = some
    [(0x8e4, .imm .addi .x10 .x2 160, 2), (0x8e6, .imm .addi .x11 .x2 128, 2),
     (0x8e8, .bin .add .x12 .x0 .x2, 2)] := by decide
private theorem cert_c2Dbl3J : checkJalAt 2 0x8ea .x1 (-1514) 2 = true := by decide
private theorem cert_c2Dbl4A : decodeMegaBlock 2 0x8ec 2 = some
    [(0x8ec, .imm .addi .x10 .x2 192, 2), (0x8ee, .imm .addi .x11 .x2 160, 2)] := by decide
private theorem cert_c2Dbl4J : checkJalAt 2 0x8f0 .x1 (-1648) 2 = true := by decide
private theorem cert_c2Dbl5A :
    decodeMegaBlock 2 0x8f2 1 = some [(0x8f2, .imm .addi .x10 .x2 192, 2)] := by decide
private theorem cert_c2Dbl5J : checkJalAt 2 0x8f4 .x1 (-500) 2 = true := by decide
private theorem cert_c2Dbl6A : decodeMegaBlock 2 0x8f6 3 = some
    [(0x8f6, .imm .addi .x10 .x2 192, 2), (0x8f8, .imm .addi .x11 .x2 192, 2),
     (0x8fa, .imm .addi .x12 .x2 160, 2)] := by decide
private theorem cert_c2Dbl6J : checkJalAt 2 0x8fc .x1 (-2000) 2 = true := by decide
private theorem cert_c2Dbl7A :
    decodeMegaBlock 2 0x8fe 1 = some [(0x8fe, .imm .addi .x10 .x2 192, 2)] := by decide
private theorem cert_c2Dbl7J : checkJalAt 2 0x900 .x1 (-512) 2 = true := by decide
private theorem cert_c2Dbl8A : decodeMegaBlock 2 0x902 3 = some
    [(0x902, .imm .addi .x10 .x2 192, 2), (0x904, .imm .addi .x11 .x2 128, 2),
     (0x906, .imm .addi .x12 .x2 128, 2)] := by decide
private theorem cert_c2Dbl8J : checkJalAt 2 0x908 .x1 (-1544) 2 = true := by decide
private theorem cert_c2Dbl9A :
    decodeMegaBlock 2 0x90a 1 = some [(0x90a, .imm .addi .x10 .x2 192, 2)] := by decide
private theorem cert_c2Dbl9J : checkJalAt 2 0x90c .x1 (-524) 2 = true := by decide
private theorem cert_c2DblPushZ1 : decodeMegaBlock 2 0x90e 7 = some c2DblPushZ1HiOps := by decide
private theorem cert_c2Dbl10A : decodeMegaBlock 2 0x924 3 = some
    [(0x924, .imm .addi .x10 .x2 64, 2), (0x926, .imm .addi .x11 .x2 64, 2),
     (0x928, .imm .addi .x12 .x2 96, 2)] := by decide
private theorem cert_c2Dbl10J : checkJalAt 2 0x92a .x1 (-1522) 2 = true := by decide
private theorem cert_c2DblJmp : checkJalAt 2 0x92c .x0 (-168) 2 = true := by decide

private theorem c2_dbl_pushD0_exec (c0 : CSt) (im0 : Imem) (d0 : L32)
    (hdLen : d0.length = 8) (hdRd : readWords im0 (c2Slot 3) 8 = d0)
    (hpc : c0.pc = 0x8ba#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1,
      commProj tr = d0.map (.fifoPush 1) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x8dc#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ getSReg c1 .x2 = c2Sp := by
  rcases hEq : d0 with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hEq] at hdLen)
  subst hEq
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hrw : ∀ i : Nat, i < 8 →
      im0.readWord ((c2Slot 3 + w32 (4 * i)).extractLsb' 2 10) =
        ([w0, w1, w2, w3, w4, w5, w6, w7] : L32).getD i 0#32 :=
    fun i hi => readWords_eq_getD hdRd (by decide) i hi
  have hloc : ∀ off : Nat, off ≤ 28 → off % 4 = 0 → isLocalWordAddr (c2Slot 3 + w32 off) := by
    intro off hle h4
    exact addr_off_local (c2Slot 3) off (by change 0x0ea0 + 32 * 3 + off < 0x1000; omega)
      (by change (0x0ea0 + 32 * 3) % 4 = 0; decide) h4
  have hpreA : MegaBlockPre 2 c2DblPushD0OpsA c0 im0 [] := by
    simp only [c2DblPushD0OpsA, MegaBlockPre, MegaMiniPre, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_same _ hw10, hsp,
      show (96 : Int64).toBitVec.setWidth 32 = w32 (32 * 3) from by decide,
      c2Sp_add_slot (k := 3) (by decide),
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32,
      i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32]
    exact ⟨trivial, hloc 0 (by decide) (by decide), hloc 4 (by decide) (by decide),
      hloc 8 (by decide) (by decide), hloc 12 (by decide) (by decide),
      hloc 16 (by decide) (by decide), trivial⟩
  let rA := evalMegaBlock c2DblPushD0OpsA c0 im0 []
  have hblkA := coreIoExec_of_megaBlock 2 6 0x8ba c2DblPushD0OpsA cert_c2DblPushA c0 im0 []
    hpc hnt hnp hld hpreA
  dsimp only at hblkA
  have hpcA : rA.1.pc = 0x8d0#32 := by
    rw [show rA.1.pc = c0.pc + w32 (blockBytes c2DblPushD0OpsA) from evalMegaBlock_pc ..,
      hpc]; decide
  have h10A : getSReg rA.1 .x10 = c2Slot 3 := by
    simp only [rA, c2DblPushD0OpsA, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw10, hsp,
      show (96 : Int64).toBitVec.setWidth 32 = w32 (32 * 3) from by decide,
      c2Sp_add_slot (k := 3) (by decide)]
  have h2A : getSReg rA.1 .x2 = c2Sp := by
    simp only [rA, c2DblPushD0OpsA, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hsp]
  have hcmA : commProj rA.2.2.2 = [w0, w1, w2, w3, w4].map (.fifoPush 1) := by
    simp only [rA, c2DblPushD0OpsA, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj,
      BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte, getSReg_with_pc,
      getSReg_setSReg_same _ hw10, hsp,
      show (96 : Int64).toBitVec.setWidth 32 = w32 (32 * 3) from by decide,
      c2Sp_add_slot (k := 3) (by decide),
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32,
      i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32,
      hrw 0 (by decide), hrw 1 (by decide), hrw 2 (by decide), hrw 3 (by decide), hrw 4 (by decide)]
    rfl
  have hpreB : MegaBlockPre 2 c2DblPushD0OpsB rA.1 im0 [] := by
    simp only [c2DblPushD0OpsB, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10A,
      i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32]
    exact ⟨hloc 20 (by decide) (by decide), trivial, hloc 24 (by decide) (by decide),
      hloc 28 (by decide) (by decide), trivial⟩
  let rB := evalMegaBlock c2DblPushD0OpsB rA.1 im0 []
  have hblkB := coreIoExec_of_megaBlock 2 4 0x8d0 c2DblPushD0OpsB cert_c2DblPushB rA.1 im0 []
    hpcA ((evalMegaBlock_trapped ..).trans hnt) ((evalMegaBlock_pendingWb ..).trans hnp) hld hpreB
  dsimp only at hblkB
  have hpcB : rB.1.pc = 0x8dc#32 := by
    rw [show rB.1.pc = rA.1.pc + w32 (blockBytes c2DblPushD0OpsB) from evalMegaBlock_pc .., hpcA]
    decide
  have hcmB : commProj rB.2.2.2 = [w5, w6, w7].map (.fifoPush 1) := by
    simp only [rB, c2DblPushD0OpsB, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, getSReg_with_pc, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, h10A,
      i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32,
      hrw 5 (by decide), hrw 6 (by decide), hrw 7 (by decide)]
    rfl
  have h2B : getSReg rB.1 .x2 = c2Sp := by
    simp only [rB, c2DblPushD0OpsB, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h2A]
  exact ⟨_, rB.1, by rw [commProj_append, hcmA, hcmB]; rfl,
    hblkA.trans (hblkB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcB, (evalMegaBlock_trapped ..).trans ((evalMegaBlock_trapped ..).trans hnt),
    (evalMegaBlock_pendingWb ..).trans ((evalMegaBlock_pendingWb ..).trans hnp), h2B⟩

private theorem c2_dbl_pushZ1Hi_exec (c0 : CSt) (im0 : Imem) (z1 : L32)
    (hzLen : z1.length = 8) (hzRd : readWords im0 (c2Slot 2) 8 = z1)
    (hpc : c0.pc = 0x90e#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1,
      commProj tr = (z1.drop 3).map (.fifoPush 1) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x924#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ getSReg c1 .x2 = c2Sp := by
  rcases hEq : z1 with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hEq] at hzLen)
  subst hEq
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hrw : ∀ i : Nat, i < 8 →
      im0.readWord ((c2Slot 2 + w32 (4 * i)).extractLsb' 2 10) =
        ([w0, w1, w2, w3, w4, w5, w6, w7] : L32).getD i 0#32 :=
    fun i hi => readWords_eq_getD hzRd (by decide) i hi
  have hloc : ∀ off : Nat, off ≤ 28 → off % 4 = 0 → isLocalWordAddr (c2Slot 2 + w32 off) := by
    intro off hle h4
    exact addr_off_local (c2Slot 2) off (by change 0x0ea0 + 32 * 2 + off < 0x1000; omega)
      (by change (0x0ea0 + 32 * 2) % 4 = 0; decide) h4
  have hpre : MegaBlockPre 2 c2DblPushZ1HiOps c0 im0 [] := by
    simp only [c2DblPushZ1HiOps, MegaBlockPre, MegaMiniPre, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, hsp,
      show (64 : Int64).toBitVec.setWidth 32 = w32 (32 * 2) from by decide,
      c2Sp_add_slot (k := 2) (by decide),
      i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32,
      i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32]
    exact ⟨trivial, hloc 12 (by decide) (by decide), hloc 16 (by decide) (by decide),
      hloc 20 (by decide) (by decide), trivial, hloc 24 (by decide) (by decide),
      hloc 28 (by decide) (by decide), trivial⟩
  let r := evalMegaBlock c2DblPushZ1HiOps c0 im0 []
  have hblk := coreIoExec_of_megaBlock 2 7 0x90e c2DblPushZ1HiOps cert_c2DblPushZ1 c0 im0 []
    hpc hnt hnp hld hpre
  dsimp only at hblk
  have hpc1 : r.1.pc = 0x924#32 := by
    rw [show r.1.pc = c0.pc + w32 (blockBytes c2DblPushZ1HiOps) from evalMegaBlock_pc ..,
      hpc]; decide
  have hcm : commProj r.2.2.2 = [w3, w4, w5, w6, w7].map (.fifoPush 1) := by
    simp only [r, c2DblPushZ1HiOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj,
      BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, reduceCtorEq, hsp,
      show (64 : Int64).toBitVec.setWidth 32 = w32 (32 * 2) from by decide,
      c2Sp_add_slot (k := 2) (by decide),
      i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32,
      i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32,
      hrw 3 (by decide), hrw 4 (by decide), hrw 5 (by decide), hrw 6 (by decide), hrw 7 (by decide)]
    rfl
  have h2 : getSReg r.1 .x2 = c2Sp := by
    simp only [r, c2DblPushZ1HiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp]
  exact ⟨_, r.1, hcm, hblk, hpc1, (evalMegaBlock_trapped ..).trans hnt,
    (evalMegaBlock_pendingWb ..).trans hnp, h2⟩

private theorem c2_dbl_body_core (c0 : CSt) (im0 : Imem) (tblYQ : Fin 4 → L32)
    (x1 y1 z1 x3 y3 d0 d1 d d2 d3 y0 z3 : L32)
    (hd0 : natToWords32 8 (fpAdd (words32Nat y1) (words32Nat y1)) = d0)
    (hd1 : natToWords32 8 (montMul (words32Nat d0) (words32Nat d0)) = d1)
    (hd : natToWords32 8 (montMul (words32Nat d1) (words32Nat x1)) = d)
    (hd2 : natToWords32 8 (fpAdd (words32Nat d) (words32Nat d)) = d2)
    (hd3 : natToWords32 8 (fpAdd (words32Nat d2) (words32Nat d)) = d3)
    (hy0 : natToWords32 8 (montMul (words32Nat d1) (words32Nat d1)) = y0)
    (hz3 : natToWords32 8 (montMul (words32Nat z1) (words32Nat d0)) = z3)
    (hxLen : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hyLen : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzLen : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hx3Len : x3.length = 8) (hy3Len : y3.length = 8)
    (hxRd : readWords im0 (c2Slot 0) 8 = x1) (hyRd : readWords im0 (c2Slot 1) 8 = y1)
    (hzRd : readWords im0 (c2Slot 2) 8 = z1)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hpc : c0.pc = 0x8b4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr =
        d0.map (.fifoPush 1) ++ c2MulNodispComm d0 d0 ++ c2MulComm d1 x1 ++
        d2.map (.fifoPush 3) ++ d3.map (.fifoPush 3) ++ c2MulComm d1 d1 ++
        y0.map (.fifoPush 3) ++ (z1.drop 3).map (.fifoPush 1) ++
        c2MulNodispComm z1 d0 ++ x3.map (.fifoPop 2) ++ z3.map (.fifoPush 3) ++
        y3.map (.fifoPop 2) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x810#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 0) 8 = x3 ∧ readWords im1 (c2Slot 1) 8 = y3 ∧
      readWords im1 (c2Slot 2) 8 = z3 ∧ z3.length = 8 ∧ words32Nat z3 < p256 ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j := by
  have hd0P : d0.length = 8 ∧ words32Nat d0 < p256 :=
    hd0 ▸ natToWords32_fp_props _ (fpAdd_lt_p256 ..)
  have hd1P : d1.length = 8 ∧ words32Nat d1 < p256 :=
    hd1 ▸ natToWords32_fp_props _ (montMul_lt_p256 ..)
  have hdP : d.length = 8 ∧ words32Nat d < p256 := hd ▸ natToWords32_fp_props _ (montMul_lt_p256 ..)
  have hd2P : d2.length = 8 ∧ words32Nat d2 < p256 :=
    hd2 ▸ natToWords32_fp_props _ (fpAdd_lt_p256 ..)
  have hd3P : d3.length = 8 ∧ words32Nat d3 < p256 :=
    hd3 ▸ natToWords32_fp_props _ (fpAdd_lt_p256 ..)
  have hy0P : y0.length = 8 ∧ words32Nat y0 < p256 :=
    hy0 ▸ natToWords32_fp_props _ (montMul_lt_p256 ..)
  have hz3P : z3.length = 8 ∧ words32Nat z3 < p256 :=
    hz3 ▸ natToWords32_fp_props _ (montMul_lt_p256 ..)
  -- Wave 1: D0 = 2*Y1 -> S3, push D0 -> F1, D1 = D0*D0 (nodisp) -> S4
  obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hd0Rd, hsp1⟩ :=
    c2_call_dbl 0x8b4 3 1 (-1592) (by decide) (by decide) cert_c2Dbl1A cert_c2Dbl1J
      (by decide) (by decide) (by decide) c0 im0 y1 hyLen hyLt hyRd hpc hnt hnp hld hsp
  rw [hd0] at hd0Rd
  obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, hsp2⟩ :=
    c2_dbl_pushD0_exec c1 im1 d0 hd0P.1 hd0Rd hpc1 hnt1 hnp1 hld1 hsp1
  obtain ⟨tr3, c3, im2, hcm3, hex3, hpc3, hnt3, hnp3, hld2, hag2, hd1Rd, hsp3⟩ :=
    c2_call_mul_nodisp 0x8dc 4 3 3 (-1450) (by decide) (by decide) (by decide)
      cert_c2Dbl2A cert_c2Dbl2J (by decide) (by decide) (by decide)
      c2 im1 d0 d0 hd0P.1 hd0P.1 hd0P.2 hd0P.2 hd0Rd hd0Rd hpc2 hnt2 hnp2 hld1 hsp2
  rw [hd1] at hd1Rd
  have hx2 : readWords im2 (c2Slot 0) 8 = x1 :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag2).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hxRd)
  have hz2 : readWords im2 (c2Slot 2) 8 = z1 :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag2).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hzRd)
  have hd0_2 : readWords im2 (c2Slot 3) 8 = d0 :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag2).trans hd0Rd
  -- Wave 2: D = D1*X1 -> S5, D2 = 2*D -> S6, push F3, D3 = D2+D -> S6, push F3
  obtain ⟨tr4, c4, im3, hcm4, hex4, hpc4, hnt4, hnp4, hld3, hag3, hdRd, hsp4⟩ :=
    c2_call_mul 0x8e4 5 4 0 (-1514) (by decide) (by decide) (by decide)
      cert_c2Dbl3A cert_c2Dbl3J (by decide) (by decide) (by decide)
      c3 im2 d1 x1 hd1P.1 hxLen hd1P.2 hxLt hd1Rd hx2 hpc3 hnt3 hnp3 hld2 hsp3
  rw [hd] at hdRd
  obtain ⟨tr5, c5, im4, hcm5, hex5, hpc5, hnt5, hnp5, hld4, hag4, hd2Rd, hsp5⟩ :=
    c2_call_dbl 0x8ec 6 5 (-1648) (by decide) (by decide) cert_c2Dbl4A cert_c2Dbl4J
      (by decide) (by decide) (by decide) c4 im3 d hdP.1 hdP.2 hdRd hpc4 hnt4 hnp4 hld3 hsp4
  rw [hd2] at hd2Rd
  obtain ⟨tr6, c6, hcm6, hex6, hpc6, hnt6, hnp6, hsp6⟩ :=
    c2_call_push19 0x8f2 6 (-500) (by decide) cert_c2Dbl5A cert_c2Dbl5J (by decide) (by decide)
      (by decide) c5 im4 d2 hd2P.1 hd2Rd hpc5 hnt5 hnp5 hld4 hsp5
  have hd4 : readWords im4 (c2Slot 5) 8 = d :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans hdRd
  obtain ⟨tr7, c7, im5, hcm7, hex7, hpc7, hnt7, hnp7, hld5, hag5, hd3Rd, hsp7⟩ :=
    c2_call_add 0x8f6 6 6 5 (-2000) (by decide) (by decide) (by decide)
      cert_c2Dbl6A cert_c2Dbl6J (by decide) (by decide) (by decide)
      c6 im4 d2 d hd2P.1 hdP.1 hd2P.2 hdP.2 hd2Rd hd4 hpc6 hnt6 hnp6 hld4 hsp6
  rw [hd3] at hd3Rd
  obtain ⟨tr8, c8, hcm8, hex8, hpc8, hnt8, hnp8, hsp8⟩ :=
    c2_call_push19 0x8fe 6 (-512) (by decide) cert_c2Dbl7A cert_c2Dbl7J (by decide) (by decide)
      (by decide) c7 im5 d3 hd3P.1 hd3Rd hpc7 hnt7 hnp7 hld5 hsp7
  -- Wave 3: Y0 = D1*D1 -> S6, push F3
  have hd1_5 : readWords im5 (c2Slot 4) 8 = d1 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans
        ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans hd1Rd))
  obtain ⟨tr9, c9, im6, hcm9, hex9, hpc9, hnt9, hnp9, hld6, hag6, hy0Rd, hsp9⟩ :=
    c2_call_mul 0x902 6 4 4 (-1544) (by decide) (by decide) (by decide)
      cert_c2Dbl8A cert_c2Dbl8J (by decide) (by decide) (by decide)
      c8 im5 d1 d1 hd1P.1 hd1P.1 hd1P.2 hd1P.2 hd1_5 hd1_5 hpc8 hnt8 hnp8 hld5 hsp8
  rw [hy0] at hy0Rd
  obtain ⟨tr10, c10, hcm10, hex10, hpc10, hnt10, hnp10, hsp10⟩ :=
    c2_call_push19 0x90a 6 (-524) (by decide) cert_c2Dbl9A cert_c2Dbl9J (by decide) (by decide)
      (by decide) c9 im6 y0 hy0P.1 hy0Rd hpc9 hnt9 hnp9 hld6 hsp9
  -- Wave 4: push Z1[3..7] -> F1, Z3 = Z1*D0 (nodisp) -> S2, jump .Lc2_exch
  have hz6 : readWords im6 (c2Slot 2) 8 = z1 :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag6).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans
          ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans hz2)))
  have hd0_6 : readWords im6 (c2Slot 3) 8 = d0 :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag6).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans
          ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans hd0_2)))
  obtain ⟨tr11, c11, hcm11, hex11, hpc11, hnt11, hnp11, hsp11⟩ :=
    c2_dbl_pushZ1Hi_exec c10 im6 z1 hzLen hz6 hpc10 hnt10 hnp10 hld6 hsp10
  obtain ⟨tr12, c12, im7, hcm12, hex12, hpc12, hnt12, hnp12, hld7, hag7, hz3Rd, hsp12⟩ :=
    c2_call_mul_nodisp 0x924 2 2 3 (-1522) (by decide) (by decide) (by decide)
      cert_c2Dbl10A cert_c2Dbl10J (by decide) (by decide) (by decide)
      c11 im6 z1 d0 hzLen hd0P.1 hzLt hd0P.2 hz6 hd0_6 hpc11 hnt11 hnp11 hld6 hsp11
  rw [hz3] at hz3Rd
  have hjmp := coreIoExec_jal_tgt 2 0x92c .x0 (-168) 2 0x884#32 0x92e#32 cert_c2DblJmp
    (by decide) (by decide) (by decide) c12 im7 hpc12 hnt12 hnp12 hld7
  have hQ7 : ∀ j : Fin 4, readWords im7 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j :=
    c2_tblQ_frame_mul (by decide) (by decide)
      (c2_tblQ_frame_mul (by decide) (by decide)
        (c2_tblQ_frame (by decide)
          (c2_tblQ_frame (by decide)
            (c2_tblQ_frame_mul (by decide) (by decide)
              (c2_tblQ_frame_mul (by decide) (by decide)
                (c2_tblQ_frame (by decide) hQ hag1) hag2) hag3) hag4) hag5) hag6) hag7
  obtain ⟨trE, cE, imE, hcmE, hexE, hpcE, hntE, hnpE, hldE, hspE, hxE, hyE, hzE, hQE⟩ :=
    c2_exch_exec { c12 with pc := 0x884#32 } im7 tblYQ z3 x3 y3 hz3P.1 hx3Len hy3Len hz3Rd hQ7
      rfl hnt12 hnp12 hld7 hsp12
  have hrun := ((((((((((((hex1.trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex8.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex9.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex10.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex11.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex12.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjmp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, cE, imE, ?_, hrun, hpcE, hntE, hnpE, hldE, hspE, hxE, hyE, hzE, hz3P.1, hz3P.2, hQE⟩
  simp only [commProj_append, hcm1, hcm2, hcm3, hcm4, hcm5, hcm6, hcm7, hcm8, hcm9, hcm10,
    hcm11, hcm12, hcmE, commProj_pure, List.nil_append, List.append_assoc]

private theorem c2_dbl_body_exec (c0 : CSt) (im0 : Imem) (tblYQ : Fin 4 → L32)
    (x1 y1 z1 x3 y3 : L32)
    (hxLen : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hyLen : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzLen : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hx3Len : x3.length = 8) (hy3Len : y3.length = 8)
    (hxRd : readWords im0 (c2Slot 0) 8 = x1) (hyRd : readWords im0 (c2Slot 1) 8 = y1)
    (hzRd : readWords im0 (c2Slot 2) 8 = z1)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hpc : c0.pc = 0x8b4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    let (ops, z3) := c2DblBodySpec x1 y1 z1 x3 y3
    ∃ tr c1 im1,
      commProj tr = ops ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x810#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 0) 8 = x3 ∧ readWords im1 (c2Slot 1) 8 = y3 ∧
      readWords im1 (c2Slot 2) 8 = z3 ∧ z3.length = 8 ∧ words32Nat z3 < p256 ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j :=
  c2_dbl_body_core c0 im0 tblYQ x1 y1 z1 x3 y3 _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
    hxLen hxLt hyLen hyLt hzLen hzLt hx3Len hy3Len hxRd hyRd hzRd hQ hpc hnt hnp hld hsp

/-! ## 5. `.Lc2_cmd_load` (`0x892..0x8ae`), `CMD_MADD` (`0x826..0x890`), & `.Lc2_p1_lp` (`0x810`) -/

private theorem cert_c2Ld1A :
    decodeMegaBlock 2 0x892 1 = some [(0x892, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c2Ld1J : checkJalAt 2 0x894 .x1 (-368) 2 = true := by decide
private noncomputable def c2LdCopyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x896, .imm .addi .x10 .x2 64, 2), (0x898, .imm .auipc .x11 .x0 0, 4),
   (0x89c, .imm .addi .x11 .x11 200, 4)]
private theorem cert_c2Ld2Ops : decodeMegaBlock 2 0x896 3 = some c2LdCopyOps := by decide
private theorem cert_c2Ld2J : checkJalAt 2 0x8a0 .x1 (-556) 2 = true := by decide
private theorem cert_c2Ld3A :
    decodeMegaBlock 2 0x8a2 1 = some [(0x8a2, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c2Ld3J : checkJalAt 2 0x8a4 .x1 (-456) 2 = true := by decide
private theorem cert_c2Ld4A :
    decodeMegaBlock 2 0x8a6 1 = some [(0x8a6, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c2Ld4J : checkJalAt 2 0x8a8 .x1 (-424) 2 = true := by decide
private theorem cert_c2Ld5A :
    decodeMegaBlock 2 0x8aa 1 = some [(0x8aa, .imm .addi .x10 .x2 64, 2)] := by decide
private theorem cert_c2Ld5J : checkJalAt 2 0x8ac .x1 (-428) 2 = true := by decide
private theorem cert_c2LdJmp : checkJalAt 2 0x8ae .x0 (-158) 2 = true := by decide

private theorem c2_cmd_load_exec (c0 : CSt) (im0 : Imem) (tblYQ : Fin 4 →
    L32) (cmd : W32) (x1 : L32)
    (hidx : ((cmd.ushiftRight 2) &&& 31#32).toNat < 20) (hxLen : x1.length = 8)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hQLen : ∀ j : Fin 4, (tblYQ j).length = 8)
    (hpc : c0.pc = 0x892#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) (h11 : getSReg c0 .x11 = cmd) :
    let ny := c2LoadYWords tblYQ cmd hidx
    ∃ tr c1 im1,
      commProj tr = x1.map (.fifoPop 2) ++ ny.map (.fifoPush 3) ++ constRPWords.map (.fifoPush 3) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x810#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 0) 8 = x1 ∧ readWords im1 (c2Slot 1) 8 = ny ∧
      readWords im1 (c2Slot 2) 8 = constRPWords ∧
      ny.length = 8 ∧ words32Nat ny < p256 ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j := by
  dsimp only
  have hnyP := c2LoadYWords_props tblYQ cmd hidx (fun j => ⟨hQLen j, (hQPos j).2⟩)
  have hA1 := c2_call_arg1 0x892 1 0x724 (-368) 2 (by decide) (by decide) cert_c2Ld1A cert_c2Ld1J
    (by decide) (by decide) c0 im0 hpc hnt hnp hld hsp
  have h11A1 : getSReg _ .x11 = cmd := (hA1.2.2.2.2.2.2.2 .x11 (by decide) (by decide)).trans h11
  obtain ⟨trL, cL, im1, hcmL, hexL, hpcL, hntL, hnpL, hld1, hag1, hy1, _, hspL⟩ :=
    c2_load_y_exec _ im0 (c2Slot 1) c2Sp 0x896#32 cmd tblYQ hidx hQ hQPos
      hA1.2.1 hA1.2.2.1 hA1.2.2.2.1 hld hA1.2.2.2.2.2.1 hA1.2.2.2.2.1 (by decide)
      hA1.2.2.2.2.2.2.1 h11A1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  -- Copy const_R_P (0x0960) -> S2
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  let rC := evalMegaBlock c2LdCopyOps cL im1 []
  have hblkC := coreIoExec_of_megaBlock 2 3 0x896 c2LdCopyOps cert_c2Ld2Ops cL im1 []
    hpcL hntL hnpL hld1 (by simp [c2LdCopyOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkC
  have hpcC : rC.1.pc = 0x8a0#32 := by
    rw [show rC.1.pc = cL.pc + w32 (blockBytes c2LdCopyOps) from evalMegaBlock_pc .., hpcL]; decide
  have hregC : getSReg rC.1 .x2 = c2Sp ∧ getSReg rC.1 .x10 = c2Slot 2 ∧
      getSReg rC.1 .x11 = 0x0960#32 := by
    simp only [rC, c2LdCopyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte,
      hspL, hpcL, show (64 : Int64).toBitVec.setWidth 32 = w32 (32 * 2) from by decide,
      c2Sp_add_slot (k := 2) (by decide)]
    exact ⟨trivial, trivial, by decide⟩
  have htrC : rC.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpC : rC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have hjC := coreIoExec_jal_tgt 2 0x8a0 .x1 (-556) 2 0x674#32 0x8a2#32 cert_c2Ld2J
    (by decide) (by decide) (by decide) rC.1 im1 hpcC htrC hnpC hld1
  let cCJ := { setSReg rC.1 .x1 0x8a2#32 with pc := 0x674#32 }
  obtain ⟨trCp, cCp, im2, hcmCp, hexCp, hpcCp, hntCp, hnpCp, hld2, hag2, hz2, hfrCp⟩ :=
    c2_copy8_exec cCJ im1 (c2Slot 2) 0x0960#32 0x8a2#32 constRPWords rfl rfl htrC hnpC hld1
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregC.2.1])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregC.2.2])
      (by decide) (by decide) (c2_rodata_const_R_P hld1)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr (by decide)))
  have hspCp : getSReg cCp .x2 = c2Sp := by
    rw [hfrCp .x2 (by decide) (by decide) (by decide) (by decide),
      getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregC.1]
  -- Pop X1 -> S0, Push Y1 -> F3, Push Z1 -> F3, jump 0x810
  obtain ⟨trP1, cP1, im3, hcmP1, hexP1, hpcP1, hntP1, hnpP1, hld3, hag3, hx3, hspP1⟩ :=
    c2_call_pop18 0x8a2 0 (-456) (by decide) cert_c2Ld3A cert_c2Ld3J (by decide) (by decide)
      (by decide) cCp im2 x1 hxLen hpcCp hntCp hnpCp hld2 hspCp
  have hy3 : readWords im3 (c2Slot 1) 8 = c2LoadYWords tblYQ cmd hidx :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hy1)
  have hz3 : readWords im3 (c2Slot 2) 8 = constRPWords :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans hz2
  obtain ⟨trP2, cP2, hcmP2, hexP2, hpcP2, hntP2, hnpP2, hspP2⟩ :=
    c2_call_push19 0x8a6 1 (-424) (by decide) cert_c2Ld4A cert_c2Ld4J (by decide) (by decide)
      (by decide) cP1 im3 _ hnyP.1 hy3 hpcP1 hntP1 hnpP1 hld3 hspP1
  obtain ⟨trP3, cP3, hcmP3, hexP3, hpcP3, hntP3, hnpP3, hspP3⟩ :=
    c2_call_push19 0x8aa 2 (-428) (by decide) cert_c2Ld5A cert_c2Ld5J (by decide) (by decide)
      (by decide) cP2 im3 constRPWords rfl hz3 hpcP2 hntP2 hnpP2 hld3 hspP2
  have hjmp := coreIoExec_jal_tgt 2 0x8ae .x0 (-158) 2 0x810#32 0x8b0#32 cert_c2LdJmp
    (by decide) (by decide) (by decide) cP3 im3 hpcP3 hntP3 hnpP3 hld3
  have hQ3 : ∀ j : Fin 4, readWords im3 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j :=
    c2_tblQ_frame (by decide)
      (c2_tblQ_frame (by decide) (c2_tblQ_frame_mul (by decide) (by decide) hQ hag1) hag2) hag3
  have hcmC : commProj (evalMegaBlock c2LdCopyOps cL im1 []).2.2.2 = [] := rfl
  have hrun := (((((((hA1.1.trans
      (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexCp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjmp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, { cP3 with pc := 0x810#32 }, im3, ?_, hrun, rfl, hntP3, hnpP3, hld3, hspP3,
    hx3, hy3, hz3, hnyP.1, hnyP.2, hQ3⟩
  simp only [commProj_append, hcmL, hcmC, hcmCp, hcmP1, hcmP2, hcmP3,
    commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.append_assoc]

private noncomputable def c2MaddHeadOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x826, .imm .addi .x14 .x0 2, 2), (0x828, .fifoPush 1 .x14, 2)]
private noncomputable def c2MaddStatOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x850, .fifoPop .x13 2, 2), (0x852, .fifoPush 1 .x13, 2), (0x854, .imm .addi .x14 .x0 1, 2)]

private theorem cert_c2MdHead : decodeMegaBlock 2 0x826 2 = some c2MaddHeadOps := by decide
private theorem cert_c2MdLdA :
    decodeMegaBlock 2 0x82a 1 = some [(0x82a, .imm .addi .x10 .x2 160, 2)] := by decide
private theorem cert_c2MdLdJ : checkJalAt 2 0x82c .x1 (-264) 2 = true := by decide
private theorem cert_c2MdZ11A :
    decodeMegaBlock 2 0x82e 1 = some [(0x82e, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_c2MdZ11J : checkJalAt 2 0x830 .x1 (-340) 2 = true := by decide
private theorem cert_c2MdW2A : decodeMegaBlock 2 0x832 3 = some
    [(0x832, .imm .addi .x10 .x2 128, 2), (0x834, .imm .addi .x11 .x2 64, 2),
     (0x836, .imm .addi .x12 .x2 96, 2)] := by decide
private theorem cert_c2MdW2J : checkJalAt 2 0x838 .x1 (-1336) 2 = true := by decide
private theorem cert_c2MdW3A : decodeMegaBlock 2 0x83a 3 = some
    [(0x83a, .imm .addi .x10 .x2 128, 2), (0x83c, .imm .addi .x11 .x2 128, 2),
     (0x83e, .imm .addi .x12 .x2 160, 2)] := by decide
private theorem cert_c2MdW3J : checkJalAt 2 0x840 .x1 (-1344) 2 = true := by decide
private theorem cert_c2MdSubA : decodeMegaBlock 2 0x842 3 = some
    [(0x842, .imm .addi .x10 .x2 128, 2), (0x844, .imm .addi .x11 .x2 128, 2),
     (0x846, .imm .addi .x12 .x2 32, 2)] := by decide
private theorem cert_c2MdSubJ : checkJalAt 2 0x848 .x1 (-2112) 4 = true := by decide
private theorem cert_c2MdPushRA :
    decodeMegaBlock 2 0x84c 1 = some [(0x84c, .imm .addi .x10 .x2 128, 2)] := by decide
private theorem cert_c2MdPushRJ : checkJalAt 2 0x84e .x1 (-334) 2 = true := by decide
private theorem cert_c2MdStat : decodeMegaBlock 2 0x850 3 = some c2MaddStatOps := by decide
private theorem cert_c2MdBrDbl : checkBranchAt 2 0x856 0 .x13 .x14 94 4 = true := by decide
private theorem cert_c2MdBrInf : checkBranchAt 2 0x85a 1 .x13 .x0 (-74) 2 = true := by decide
private theorem cert_c2MdPopHA :
    decodeMegaBlock 2 0x85c 1 = some [(0x85c, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_c2MdPopHJ : checkJalAt 2 0x85e .x1 (-386) 2 = true := by decide
private theorem cert_c2MdPopHHA :
    decodeMegaBlock 2 0x860 1 = some [(0x860, .imm .addi .x10 .x2 128, 2)] := by decide
private theorem cert_c2MdPopHHJ : checkJalAt 2 0x862 .x1 (-390) 2 = true := by decide
private theorem cert_c2MdW4A : decodeMegaBlock 2 0x864 3 = some
    [(0x864, .imm .addi .x10 .x2 160, 2), (0x866, .imm .addi .x11 .x2 96, 2),
     (0x868, .imm .addi .x12 .x2 128, 2)] := by decide
private theorem cert_c2MdW4J : checkJalAt 2 0x86a .x1 (-1386) 2 = true := by decide
private theorem cert_c2MdPushHHHA :
    decodeMegaBlock 2 0x86c 1 = some [(0x86c, .imm .addi .x10 .x2 160, 2)] := by decide
private theorem cert_c2MdPushHHHJ : checkJalAt 2 0x86e .x1 (-366) 2 = true := by decide
private theorem cert_c2MdW5A : decodeMegaBlock 2 0x870 3 = some
    [(0x870, .imm .addi .x10 .x2 192, 2), (0x872, .imm .addi .x11 .x2 32, 2),
     (0x874, .imm .addi .x12 .x2 160, 2)] := by decide
private theorem cert_c2MdW5J : checkJalAt 2 0x876 .x1 (-1398) 2 = true := by decide
private theorem cert_c2MdPushT2A :
    decodeMegaBlock 2 0x878 1 = some [(0x878, .imm .addi .x10 .x2 192, 2)] := by decide
private theorem cert_c2MdPushT2J : checkJalAt 2 0x87a .x1 (-378) 2 = true := by decide
private theorem cert_c2MdW6A : decodeMegaBlock 2 0x87c 3 = some
    [(0x87c, .imm .addi .x10 .x2 64, 2), (0x87e, .imm .addi .x11 .x2 96, 2),
     (0x880, .imm .addi .x12 .x2 64, 2)] := by decide
private theorem cert_c2MdW6J : checkJalAt 2 0x882 .x1 (-1410) 2 = true := by decide

private theorem c2_madd_pre_core (c0 : CSt) (im0 : Imem) (tblYQ : Fin 4 → L32)
    (cmd status : W32) (x1 y1 z1 z1z1 y2 z13 s2 r : L32)
    (hidx : ((cmd.ushiftRight 2) &&& 31#32).toNat < 20)
    (hy2 : c2LoadYWords tblYQ cmd hidx = y2)
    (hz13 : natToWords32 8 (montMul (words32Nat z1) (words32Nat z1z1)) = z13)
    (hs2 : natToWords32 8 (montMul (words32Nat z13) (words32Nat y2)) = s2)
    (hr : natToWords32 8 (fpSub (words32Nat s2) (words32Nat y1)) = r)
    (hyLen : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzLen : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hz11Len : z1z1.length = 8) (hz11Lt : words32Nat z1z1 < p256)
    (hxRd : readWords im0 (c2Slot 0) 8 = x1) (hyRd : readWords im0 (c2Slot 1) 8 = y1)
    (hzRd : readWords im0 (c2Slot 2) 8 = z1)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hQLen : ∀ j : Fin 4, (tblYQ j).length = 8)
    (hpc : c0.pc = 0x826#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) (h11 : getSReg c0 .x11 = cmd) :
    ∃ tr c1 im1,
      commProj tr =
        [.fifoPush 1 2#32] ++ z1z1.map (.fifoPop 2) ++
        c2MulComm z1 z1z1 ++ c2MulComm z13 y2 ++ r.map (.fifoPush 3) ++
        [.fifoPop 2 status, .fifoPush 1 status] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x856#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧ getSReg c1 .x13 = status ∧ getSReg c1 .x14 = 1#32 ∧
      readWords im1 (c2Slot 0) 8 = x1 ∧ readWords im1 (c2Slot 1) 8 = y1 ∧
      readWords im1 (c2Slot 2) 8 = z1 ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j := by
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hy2P : y2.length = 8 ∧ words32Nat y2 < p256 :=
    hy2 ▸ c2LoadYWords_props tblYQ cmd hidx (fun j => ⟨hQLen j, (hQPos j).2⟩)
  have hz13P : z13.length = 8 ∧ words32Nat z13 < p256 :=
    hz13 ▸ natToWords32_fp_props _ (montMul_lt_p256 ..)
  have hs2P : s2.length = 8 ∧ words32Nat s2 < p256 :=
    hs2 ▸ natToWords32_fp_props _ (montMul_lt_p256 ..)
  have hrP : r.length = 8 ∧ words32Nat r < p256 :=
    hr ▸ natToWords32_fp_props _ (fpSub_lt_p256 ..)
  -- Push 2 -> F1
  let rH := evalMegaBlock c2MaddHeadOps c0 im0 []
  have hblkH := coreIoExec_of_megaBlock 2 2 0x826 c2MaddHeadOps cert_c2MdHead c0 im0 []
    hpc hnt hnp hld (by simp [c2MaddHeadOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkH
  have hpcH : rH.1.pc = 0x82a#32 := by
    rw [show rH.1.pc = c0.pc + w32 (blockBytes c2MaddHeadOps) from evalMegaBlock_pc .., hpc]; decide
  have htrH : rH.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpH : rH.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hcmH : commProj (evalMegaBlock c2MaddHeadOps c0 im0 []).2.2.2 = [.fifoPush 1 2#32] := by
    dsimp only [c2MaddHeadOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj, BioIoOp.isComm]
    simp only [getSReg_with_pc, getSReg_setSReg_same _ hw14,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add]
    decide
  have hspH : getSReg rH.1 .x2 = c2Sp := by
    simp only [rH, c2MaddHeadOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hsp]
  have h11H : getSReg rH.1 .x11 = cmd := by
    simp only [rH, c2MaddHeadOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h11]
  -- c2_load_y -> S5, pop Z1Z1 -> S3
  have hA1 := c2_call_arg1 0x82a 5 0x724 (-264) 2 (by decide) (by decide) cert_c2MdLdA cert_c2MdLdJ
    (by decide) (by decide) rH.1 im0 hpcH htrH hnpH hld hspH
  have h11A1 : getSReg _ .x11 = cmd := (hA1.2.2.2.2.2.2.2 .x11 (by decide) (by decide)).trans h11H
  obtain ⟨trL, cL, im1, hcmL, hexL, hpcL, hntL, hnpL, hld1, hag1, hy2Rd, _, hspL⟩ :=
    c2_load_y_exec _ im0 (c2Slot 5) c2Sp 0x82e#32 cmd tblYQ hidx hQ hQPos
      hA1.2.1 hA1.2.2.1 hA1.2.2.2.1 hld hA1.2.2.2.2.2.1 hA1.2.2.2.2.1 (by decide)
      hA1.2.2.2.2.2.2.1 h11A1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  change readWords im1 (c2Slot 5) 8 = c2LoadYWords tblYQ cmd hidx at hy2Rd
  rw [hy2] at hy2Rd
  obtain ⟨trZ, cZ, im2, hcmZ, hexZ, hpcZ, hntZ, hnpZ, hld2, hag2, hz11Rd, hspZ⟩ :=
    c2_call_pop18 0x82e 3 (-340) (by decide) cert_c2MdZ11A cert_c2MdZ11J (by decide) (by decide)
      (by decide) cL im1 z1z1 hz11Len hpcL hntL hnpL hld1 hspL
  -- W2: Z1_3 = Z1 * Z1Z1 -> S4; W3: S2 = Z1_3 * y2 -> S4; r = S2 - Y1 -> S4; push r -> F3
  have hz2 : readWords im2 (c2Slot 2) 8 = z1 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
      ((c2Slot_agree_mul (by decide) (by decide) (by decide) 16 (by decide) hag1).trans hzRd)
  obtain ⟨trW2, cW2, im3, hcmW2, hexW2, hpcW2, hntW2, hnpW2, hld3, hag3, hz13Rd, hspW2⟩ :=
    c2_call_mul 0x832 4 2 3 (-1336) (by decide) (by decide) (by decide)
      cert_c2MdW2A cert_c2MdW2J (by decide) (by decide) (by decide)
      cZ im2 z1 z1z1 hzLen hz11Len hzLt hz11Lt hz2 hz11Rd hpcZ hntZ hnpZ hld2 hspZ
  rw [hz13] at hz13Rd
  have hy2_3 : readWords im3 (c2Slot 5) 8 = y2 :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hy2Rd)
  obtain ⟨trW3, cW3, im4, hcmW3, hexW3, hpcW3, hntW3, hnpW3, hld4, hag4, hs2Rd, hspW3⟩ :=
    c2_call_mul 0x83a 4 4 5 (-1344) (by decide) (by decide) (by decide)
      cert_c2MdW3A cert_c2MdW3J (by decide) (by decide) (by decide)
      cW2 im3 z13 y2 hz13P.1 hy2P.1 hz13P.2 hy2P.2 hz13Rd hy2_3 hpcW2 hntW2 hnpW2 hld3 hspW2
  rw [hs2] at hs2Rd
  have hy4 : readWords im4 (c2Slot 1) 8 = y1 :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag4).trans
      ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
          ((c2Slot_agree_mul (by decide) (by decide) (by decide) 16 (by decide) hag1).trans hyRd)))
  obtain ⟨trSub, cSub, im5, hcmSub, hexSub, hpcSub, hntSub, hnpSub, hld5, hag5, hrRd, hspSub⟩ :=
    c2_call_sub 0x842 4 4 1 (-2112) (by decide) (by decide) (by decide)
      cert_c2MdSubA cert_c2MdSubJ (by decide) (by decide) (by decide)
      cW3 im4 s2 y1 hs2P.1 hyLen hs2P.2 hyLt hs2Rd hy4 hpcW3 hntW3 hnpW3 hld4 hspW3
  rw [hr] at hrRd
  obtain ⟨trPR, cPR, hcmPR, hexPR, hpcPR, hntPR, hnpPR, hspPR⟩ :=
    c2_call_push19 0x84c 4 (-334) (by decide) cert_c2MdPushRA cert_c2MdPushRJ (by decide)
      (by decide)
      (by decide) cSub im5 r hrP.1 hrRd hpcSub hntSub hnpSub hld5 hspSub
  -- Pop status -> F2, forward -> F1, li a4, 1
  let rS := evalMegaBlock c2MaddStatOps cPR im5 [status]
  have hblkS := coreIoExec_of_megaBlock 2 3 0x850 c2MaddStatOps cert_c2MdStat cPR im5 [status]
    hpcPR hntPR hnpPR hld5 (by simp [c2MaddStatOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkS
  have hpcS : rS.1.pc = 0x856#32 := by
    rw [show rS.1.pc = cPR.pc + w32 (blockBytes c2MaddStatOps) from evalMegaBlock_pc ..,
      hpcPR]; decide
  have hregS : getSReg rS.1 .x2 = c2Sp ∧ getSReg rS.1 .x13 = status ∧ getSReg rS.1 .x14 = 1#32 := by
    simp only [rS, c2MaddStatOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      List.headD_cons, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      reduceCtorEq, ↓reduceIte, hspPR, show getSReg cPR .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (1 : Int64) 1#32, and_self]
  have hcmS : commProj (evalMegaBlock c2MaddStatOps cPR im5 [status]).2.2.2 =
      [.fifoPop 2 status, .fifoPush 1 status] := by
    dsimp only [c2MaddStatOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm]
    simp only [List.headD_cons, getSReg_with_pc, getSReg_setSReg_same _ hw13,
      Bool.false_eq_true, ↓reduceIte]
  have hx5 : readWords im5 (c2Slot 0) 8 = x1 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans
      ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag4).trans
        ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans
          ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
            ((c2Slot_agree_mul (by decide) (by decide) (by decide) 16 (by decide) hag1).trans
              hxRd))))
  have hy5 : readWords im5 (c2Slot 1) 8 = y1 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hy4
  have hz5 : readWords im5 (c2Slot 2) 8 = z1 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans
      ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag4).trans
        ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans hz2))
  have hQ5 : ∀ j : Fin 4, readWords im5 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j :=
    c2_tblQ_frame (by decide)
      (c2_tblQ_frame_mul (by decide) (by decide)
        (c2_tblQ_frame_mul (by decide) (by decide)
          (c2_tblQ_frame (by decide)
            (c2_tblQ_frame_mul (by decide) (by decide) hQ hag1) hag2) hag3) hag4) hag5
  have hrun := (((((((hblkH.trans
      (hA1.1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexZ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexW2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexW3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexSub.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexPR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, rS.1, im5, ?_, hrun, hpcS, (evalMegaBlock_trapped ..).trans hntPR,
    (evalMegaBlock_pendingWb ..).trans hnpPR, hld5, hregS.1, hregS.2.1, hregS.2.2,
    hx5, hy5, hz5, hQ5⟩
  simp only [commProj_append, hcmH, hcmL, hcmZ, hcmW2, hcmW3, hcmSub, hcmPR, hcmS,
    commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_assoc]

private theorem c2_madd_pre_exec (c0 : CSt) (im0 : Imem) (tblYQ : Fin 4 → L32)
    (cmd status : W32) (x1 y1 z1 z1z1 : L32)
    (hidx : ((cmd.ushiftRight 2) &&& 31#32).toNat < 20)
    (hyLen : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzLen : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hz11Len : z1z1.length = 8) (hz11Lt : words32Nat z1z1 < p256)
    (hxRd : readWords im0 (c2Slot 0) 8 = x1) (hyRd : readWords im0 (c2Slot 1) 8 = y1)
    (hzRd : readWords im0 (c2Slot 2) 8 = z1)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hQLen : ∀ j : Fin 4, (tblYQ j).length = 8)
    (hpc : c0.pc = 0x826#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) (h11 : getSReg c0 .x11 = cmd) :
    let y2 := c2LoadYWords tblYQ cmd hidx
    let z13 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1z1))
    let s2 := natToWords32 8 (montMul (words32Nat z13) (words32Nat y2))
    let r := natToWords32 8 (fpSub (words32Nat s2) (words32Nat y1))
    ∃ tr c1 im1,
      commProj tr =
        [.fifoPush 1 2#32] ++ z1z1.map (.fifoPop 2) ++
        c2MulComm z1 z1z1 ++ c2MulComm z13 y2 ++ r.map (.fifoPush 3) ++
        [.fifoPop 2 status, .fifoPush 1 status] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x856#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧ getSReg c1 .x13 = status ∧ getSReg c1 .x14 = 1#32 ∧
      readWords im1 (c2Slot 0) 8 = x1 ∧ readWords im1 (c2Slot 1) 8 = y1 ∧
      readWords im1 (c2Slot 2) 8 = z1 ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j :=
  c2_madd_pre_core c0 im0 tblYQ cmd status x1 y1 z1 z1z1 _ _ _ _ hidx rfl rfl rfl rfl
    hyLen hyLt hzLen hzLt hz11Len hz11Lt hxRd hyRd hzRd hQ hQPos hQLen hpc hnt hnp hld hsp h11

private theorem c2_madd_cont_tail_core (c0 : CSt) (im0 : Imem) (tblYQ : Fin 4 → L32)
    (y1 z1 h hh x3 y3 hhh t2 z3 : L32)
    (hhhh : natToWords32 8 (montMul (words32Nat h) (words32Nat hh)) = hhh)
    (ht2 : natToWords32 8 (montMul (words32Nat y1) (words32Nat hhh)) = t2)
    (hz3 : natToWords32 8 (montMul (words32Nat h) (words32Nat z1)) = z3)
    (hyLen : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzLen : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hhLen : h.length = 8) (hhLt : words32Nat h < p256)
    (hhhLen : hh.length = 8) (hhhLt : words32Nat hh < p256)
    (hx3Len : x3.length = 8) (hy3Len : y3.length = 8)
    (hyRd : readWords im0 (c2Slot 1) 8 = y1) (hzRd : readWords im0 (c2Slot 2) 8 = z1)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hpc : c0.pc = 0x85c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr =
        h.map (.fifoPop 2) ++ hh.map (.fifoPop 2) ++
        c2MulComm h hh ++ hhh.map (.fifoPush 3) ++
        c2MulComm y1 hhh ++ t2.map (.fifoPush 3) ++
        c2MulComm h z1 ++
        x3.map (.fifoPop 2) ++ z3.map (.fifoPush 3) ++ y3.map (.fifoPop 2) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x810#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 0) 8 = x3 ∧ readWords im1 (c2Slot 1) 8 = y3 ∧
      readWords im1 (c2Slot 2) 8 = z3 ∧ z3.length = 8 ∧ words32Nat z3 < p256 ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j := by
  have hhhP : hhh.length = 8 ∧ words32Nat hhh < p256 :=
    hhhh ▸ natToWords32_fp_props _ (montMul_lt_p256 ..)
  have ht2P : t2.length = 8 ∧ words32Nat t2 < p256 :=
    ht2 ▸ natToWords32_fp_props _ (montMul_lt_p256 ..)
  have hz3P : z3.length = 8 ∧ words32Nat z3 < p256 :=
    hz3 ▸ natToWords32_fp_props _ (montMul_lt_p256 ..)
  obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hhRd, hsp1⟩ :=
    c2_call_pop18 0x85c 3 (-386) (by decide) cert_c2MdPopHA cert_c2MdPopHJ (by decide) (by decide)
      (by decide) c0 im0 h hhLen hpc hnt hnp hld hsp
  obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hag2, hhhRd, hsp2⟩ :=
    c2_call_pop18 0x860 4 (-390) (by decide) cert_c2MdPopHHA cert_c2MdPopHHJ (by decide) (by decide)
      (by decide) c1 im1 hh hhhLen hpc1 hnt1 hnp1 hld1 hsp1
  have hh2 : readWords im2 (c2Slot 3) 8 = h :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hhRd
  obtain ⟨tr3, c3, im3, hcm3, hex3, hpc3, hnt3, hnp3, hld3, hag3, h3Rd, hsp3⟩ :=
    c2_call_mul 0x864 5 3 4 (-1386) (by decide) (by decide) (by decide)
      cert_c2MdW4A cert_c2MdW4J (by decide) (by decide) (by decide)
      c2 im2 h hh hhLen hhhLen hhLt hhhLt hh2 hhhRd hpc2 hnt2 hnp2 hld2 hsp2
  rw [hhhh] at h3Rd
  obtain ⟨tr4, c4, hcm4, hex4, hpc4, hnt4, hnp4, hsp4⟩ :=
    c2_call_push19 0x86c 5 (-366) (by decide) cert_c2MdPushHHHA cert_c2MdPushHHHJ (by decide)
      (by decide) (by decide) c3 im3 hhh hhhP.1 h3Rd hpc3 hnt3 hnp3 hld3 hsp3
  have hy3 : readWords im3 (c2Slot 1) 8 = y1 :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hyRd))
  obtain ⟨tr5, c5, im4, hcm5, hex5, hpc5, hnt5, hnp5, hld4, hag4, ht2Rd, hsp5⟩ :=
    c2_call_mul 0x870 6 1 5 (-1398) (by decide) (by decide) (by decide)
      cert_c2MdW5A cert_c2MdW5J (by decide) (by decide) (by decide)
      c4 im3 y1 hhh hyLen hhhP.1 hyLt hhhP.2 hy3 h3Rd hpc4 hnt4 hnp4 hld3 hsp4
  rw [ht2] at ht2Rd
  obtain ⟨tr6, c6, hcm6, hex6, hpc6, hnt6, hnp6, hsp6⟩ :=
    c2_call_push19 0x878 6 (-378) (by decide) cert_c2MdPushT2A cert_c2MdPushT2J (by decide)
      (by decide) (by decide) c5 im4 t2 ht2P.1 ht2Rd hpc5 hnt5 hnp5 hld4 hsp5
  have hh4 : readWords im4 (c2Slot 3) 8 = h :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag4).trans
      ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans hh2)
  have hz4 : readWords im4 (c2Slot 2) 8 = z1 :=
    (c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag4).trans
      ((c2Slot_agree_mul (by decide) (by decide) (by decide) 64 (by decide) hag3).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
          ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hzRd)))
  obtain ⟨tr7, c7, im5, hcm7, hex7, hpc7, hnt7, hnp7, hld5, hag5, hz3Rd, hsp7⟩ :=
    c2_call_mul 0x87c 2 3 2 (-1410) (by decide) (by decide) (by decide)
      cert_c2MdW6A cert_c2MdW6J (by decide) (by decide) (by decide)
      c6 im4 h z1 hhLen hzLen hhLt hzLt hh4 hz4 hpc6 hnt6 hnp6 hld4 hsp6
  rw [hz3] at hz3Rd
  have hQ5 : ∀ j : Fin 4, readWords im5 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j :=
    c2_tblQ_frame_mul (by decide) (by decide)
      (c2_tblQ_frame_mul (by decide) (by decide)
        (c2_tblQ_frame_mul (by decide) (by decide)
          (c2_tblQ_frame (by decide) (c2_tblQ_frame (by decide) hQ hag1) hag2) hag3) hag4) hag5
  obtain ⟨trE, cE, imE, hcmE, hexE, hpcE, hntE, hnpE, hldE, hspE, hxE, hyE, hzE, hQE⟩ :=
    c2_exch_exec c7 im5 tblYQ z3 x3 y3 hz3P.1 hx3Len hy3Len hz3Rd hQ5 hpc7 hnt7 hnp7 hld5 hsp7
  have hrun := ((((((hex1.trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, cE, imE, ?_, hrun, hpcE, hntE, hnpE, hldE, hspE, hxE, hyE, hzE, hz3P.1, hz3P.2, hQE⟩
  simp only [commProj_append, hcm1, hcm2, hcm3, hcm4, hcm5, hcm6, hcm7, hcmE, List.append_assoc]

private theorem c2_madd_cont_tail_exec (c0 : CSt) (im0 : Imem) (tblYQ : Fin 4 → L32)
    (y1 z1 h hh x3 y3 : L32)
    (hyLen : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzLen : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hhLen : h.length = 8) (hhLt : words32Nat h < p256)
    (hhhLen : hh.length = 8) (hhhLt : words32Nat hh < p256)
    (hx3Len : x3.length = 8) (hy3Len : y3.length = 8)
    (hyRd : readWords im0 (c2Slot 1) 8 = y1) (hzRd : readWords im0 (c2Slot 2) 8 = z1)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hpc : c0.pc = 0x85c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    let hhh := natToWords32 8 (montMul (words32Nat h) (words32Nat hh))
    let t2 := natToWords32 8 (montMul (words32Nat y1) (words32Nat hhh))
    let z3 := natToWords32 8 (montMul (words32Nat h) (words32Nat z1))
    ∃ tr c1 im1,
      commProj tr =
        h.map (.fifoPop 2) ++ hh.map (.fifoPop 2) ++
        c2MulComm h hh ++ hhh.map (.fifoPush 3) ++
        c2MulComm y1 hhh ++ t2.map (.fifoPush 3) ++
        c2MulComm h z1 ++
        x3.map (.fifoPop 2) ++ z3.map (.fifoPush 3) ++ y3.map (.fifoPop 2) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x810#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 0) 8 = x3 ∧ readWords im1 (c2Slot 1) 8 = y3 ∧
      readWords im1 (c2Slot 2) 8 = z3 ∧ z3.length = 8 ∧ words32Nat z3 < p256 ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j :=
  c2_madd_cont_tail_core c0 im0 tblYQ y1 z1 h hh x3 y3 _ _ _ rfl rfl rfl
    hyLen hyLt hzLen hzLt hhLen hhLt hhhLen hhhLt hx3Len hy3Len hyRd hzRd hQ hpc hnt hnp hld hsp

/-! ## 6. Top-Level `.Lc2_p1_lp` (`0x810..0x936`) Inductive Theorem -/

private theorem cert_c2LpPop :
    decodeMegaBlock 2 0x810 1 = some [(0x810, .fifoPop .x11 2, 2)] := by decide
private theorem cert_c2LpBr0 : checkBranchAt 2 0x812 0 .x11 .x0 284 4 = true := by decide
private noncomputable def c2LpMaskOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x816, .imm .andi .x13 .x11 3, 4), (0x81a, .imm .addi .x14 .x0 1, 2)]
private theorem cert_c2LpMask : decodeMegaBlock 2 0x816 2 = some c2LpMaskOps := by decide
private theorem cert_c2LpBr1 : checkBranchAt 2 0x81c 0 .x13 .x14 148 4 = true := by decide
private theorem cert_c2LpLi3 :
    decodeMegaBlock 2 0x820 1 = some [(0x820, .imm .addi .x14 .x0 3, 2)] := by decide
private theorem cert_c2LpBr3 : checkBranchAt 2 0x822 0 .x13 .x14 112 4 = true := by decide
private noncomputable def c2DblCmdOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x8b0, .imm .addi .x14 .x0 1, 2), (0x8b2, .fifoPush 1 .x14, 2)]
private theorem cert_c2DblCmd : decodeMegaBlock 2 0x8b0 2 = some c2DblCmdOps := by decide
private theorem cert_c2ExitPush :
    decodeMegaBlock 2 0x92e 1 = some [(0x92e, .fifoPushZero 1, 2)] := by decide

private theorem c2_p1_dispatch (c0 : CSt) (im0 : Imem) (cmd : W32)
    (hcmd0 : cmd ≠ 0#32)
    (hpc : c0.pc = 0x810#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1,
      commProj tr = [.fifoPop 2 cmd] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = (if (cmd &&& 3#32) = 1#32 then 0x8b0#32
               else if (cmd &&& 3#32) = 3#32 then 0x892#32 else 0x826#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c2Sp ∧ getSReg c1 .x11 = cmd := by
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  let popOps : List (Nat × MegaMiniOp × Nat) := [(0x810, .fifoPop .x11 2, 2)]
  let rP := evalMegaBlock popOps c0 im0 [cmd]
  have hblkP := coreIoExec_of_megaBlock 2 1 0x810 popOps cert_c2LpPop c0 im0 [cmd]
    hpc hnt hnp hld (by simp [popOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkP
  have hpcP : rP.1.pc = 0x812#32 := by
    rw [show rP.1.pc = c0.pc + w32 (blockBytes popOps) from evalMegaBlock_pc .., hpc]; decide
  have htrP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h11P : getSReg rP.1 .x11 = cmd := by
    simp [rP, popOps, evalMegaBlock, execMegaMini, getSReg_with_pc, getSReg_setSReg_same _ hw11]
  have h2P : getSReg rP.1 .x2 = c2Sp := by
    simp only [rP, popOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hsp]
  have hbr0 := coreIoExec_branch_tgt 2 0x812 0 .x11 .x0 284 4 0x92e#32 0x816#32 cert_c2LpBr0
    (by decide) (by decide) (by decide) rP.1 im0 hpcP htrP hnpP hld
  have hc0 : branchCond 0 (getSReg rP.1 .x11) (getSReg rP.1 .x0) = false := by
    rw [h11P, show getSReg rP.1 .x0 = 0#32 from rfl]
    exact beq_false_of_ne hcmd0
  let cM := { rP.1 with pc := 0x816#32 }
  have hbr0' : CoreIoExec 2 [(0x812#32, .pure)] (fun c im => c = rP.1 ∧ im = im0)
      (fun c im => c = cM ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 2 im) := by simpa [hc0, cM] using hbr0
  let rM := evalMegaBlock c2LpMaskOps cM im0 []
  have hblkM := coreIoExec_of_megaBlock 2 2 0x816 c2LpMaskOps cert_c2LpMask cM im0 []
    rfl htrP hnpP hld (by simp [c2LpMaskOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkM
  have hpcM : rM.1.pc = 0x81c#32 := by
    rw [show rM.1.pc = cM.pc + w32 (blockBytes c2LpMaskOps) from evalMegaBlock_pc ..]
    dsimp only [cM]; decide
  have htrM : rM.1.trapped = false := (evalMegaBlock_trapped ..).trans htrP
  have hnpM : rM.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpP
  have hregM : getSReg rM.1 .x2 = c2Sp ∧ getSReg rM.1 .x11 = cmd ∧
      getSReg rM.1 .x13 = (cmd &&& 3#32) ∧ getSReg rM.1 .x14 = 1#32 := by
    simp only [rM, c2LpMaskOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc, cM,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      h2P, h11P, show getSReg rP.1 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (3 : Int64) 3#32, i64w (1 : Int64) 1#32, and_self]
  have hbr1 := coreIoExec_branch_tgt 2 0x81c 0 .x13 .x14 148 4 0x8b0#32 0x820#32 cert_c2LpBr1
    (by decide) (by decide) (by decide) rM.1 im0 hpcM htrM hnpM hld
  have hcmP : commProj (evalMegaBlock popOps c0 im0 [cmd]).2.2.2 = [.fifoPop 2 cmd] := rfl
  have hcmM : commProj (evalMegaBlock c2LpMaskOps cM im0 []).2.2.2 = [] := rfl
  by_cases h1 : (cmd &&& 3#32) = 1#32
  · have hc1 : branchCond 0 (getSReg rM.1 .x13) (getSReg rM.1 .x14) = true := by
      rw [hregM.2.2.1, hregM.2.2.2, h1]; rfl
    have hbr1' : CoreIoExec 2 [(0x81c#32, .pure)] (fun c im => c = rM.1 ∧ im = im0)
        (fun c im => c = { rM.1 with pc := 0x8b0#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 2 im) := by simpa [hc1] using hbr1
    refine ⟨_, { rM.1 with pc := 0x8b0#32 }, ?_,
      ((hblkP.trans (hbr0'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      by simp [h1], htrM, hnpM, hregM.1, hregM.2.1⟩
    simp only [commProj_append, hcmP, hcmM, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]
  · have hc1 : branchCond 0 (getSReg rM.1 .x13) (getSReg rM.1 .x14) = false := by
      rw [hregM.2.2.1, hregM.2.2.2]; exact beq_false_of_ne h1
    let cL3 := { rM.1 with pc := 0x820#32 }
    have hbr1' : CoreIoExec 2 [(0x81c#32, .pure)] (fun c im => c = rM.1 ∧ im = im0)
        (fun c im => c = cL3 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hc1, cL3] using hbr1
    let li3Ops : List (Nat × MegaMiniOp × Nat) := [(0x820, .imm .addi .x14 .x0 3, 2)]
    let rL3 := evalMegaBlock li3Ops cL3 im0 []
    have hblkL3 := coreIoExec_of_megaBlock 2 1 0x820 li3Ops cert_c2LpLi3 cL3 im0 []
      rfl htrM hnpM hld (by simp [li3Ops, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkL3
    have hpcL3 : rL3.1.pc = 0x822#32 := by
      rw [show rL3.1.pc = cL3.pc + w32 (blockBytes li3Ops) from evalMegaBlock_pc ..]
      dsimp only [cL3]; decide
    have htrL3 : rL3.1.trapped = false := (evalMegaBlock_trapped ..).trans htrM
    have hnpL3 : rL3.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpM
    have hregL3 : getSReg rL3.1 .x2 = c2Sp ∧ getSReg rL3.1 .x11 = cmd ∧
        getSReg rL3.1 .x13 = (cmd &&& 3#32) ∧ getSReg rL3.1 .x14 = 3#32 := by
      simp only [rL3, li3Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc, cL3,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        hregM.1, hregM.2.1, hregM.2.2.1, show getSReg rM.1 .x0 = 0#32 from rfl, BitVec.zero_add,
        i64w (3 : Int64) 3#32, and_self]
    have hbr3 := coreIoExec_branch_tgt 2 0x822 0 .x13 .x14 112 4 0x892#32 0x826#32 cert_c2LpBr3
      (by decide) (by decide) (by decide) rL3.1 im0 hpcL3 htrL3 hnpL3 hld
    have hcmL3 : commProj (evalMegaBlock li3Ops cL3 im0 []).2.2.2 = [] := rfl
    have hc3 : branchCond 0 (getSReg rL3.1 .x13) (getSReg rL3.1 .x14) =
        decide ((cmd &&& 3#32) = 3#32) := by
      rw [hregL3.2.2.1, hregL3.2.2.2]; rfl
    have hbr3' : CoreIoExec 2 [(0x822#32, .pure)] (fun c im => c = rL3.1 ∧ im = im0)
        (fun c im => c = { rL3.1 with pc := if (cmd &&& 3#32) = 3#32 then 0x892#32 else 0x826#32 } ∧
          im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 2 im) := by
      simpa [hc3] using hbr3
    refine ⟨_, { rL3.1 with pc := if (cmd &&& 3#32) = 3#32 then 0x892#32 else 0x826#32 }, ?_,
      ((((hblkP.trans (hbr0'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkL3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbr3'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      by simp [h1], htrL3, hnpL3, hregL3.1, hregL3.2.1⟩
    simp only [commProj_append, hcmP, hcmM, hcmL3, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]

private theorem c2_p1_step_exec (c0 : CSt) (im0 : Imem) (tblYQ : Fin 4 → L32)
    (x1 y1 z1 : L32) (cmd : C2P1Cmd) (hcmd : cmd.valid)
    (hxLen : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hyLen : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzLen : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hxRd : readWords im0 (c2Slot 0) 8 = x1) (hyRd : readWords im0 (c2Slot 1) 8 = y1)
    (hzRd : readWords im0 (c2Slot 2) 8 = z1)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hQLen : ∀ j : Fin 4, (tblYQ j).length = 8)
    (hpc : c0.pc = 0x810#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    let (ops, nx, ny, nz) := c2P1StepSpec tblYQ x1 y1 z1 cmd hcmd
    ∃ tr c1 im1,
      commProj tr = ops ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x810#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      nx.length = 8 ∧ words32Nat nx < p256 ∧
      ny.length = 8 ∧ words32Nat ny < p256 ∧
      nz.length = 8 ∧ words32Nat nz < p256 ∧
      readWords im1 (c2Slot 0) 8 = nx ∧ readWords im1 (c2Slot 1) 8 = ny ∧
      readWords im1 (c2Slot 2) 8 = nz ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j := by
  have hw14 : isWritableSReg .x14 = true := by decide
  cases cmd with
  | load w nx =>
    rcases hcmd with ⟨hw0, hw3, hidx, hnxLen, hnxLt⟩
    dsimp only [c2P1StepSpec]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, hspD, h11D⟩ :=
      c2_p1_dispatch c0 im0 w hw0 hpc hnt hnp hld hsp
    have hpcD' : cD.pc = 0x892#32 := by
      have hne1 : (w &&& 3#32) ≠ 1#32 := by rw [hw3]; decide
      simpa [hne1, hw3] using hpcD
    obtain ⟨trL, cL, im1, hcmL, hexL, hpcL, hntL, hnpL, hld1, hspL, hx1, hy1, hz1,
      hnyL, hnyLt, hQ1⟩ :=
      c2_cmd_load_exec cD im0 tblYQ w nx hidx hnxLen hQ hQPos hQLen hpcD' hntD hnpD hld hspD h11D
    refine ⟨_, cL, im1, by rw [commProj_append, hcmD, hcmL]; simp [List.append_assoc],
      hexD.trans (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpcL, hntL, hnpL, hld1, hspL, hnxLen, hnxLt, hnyL, hnyLt, rfl,
      by rw [words32Nat_constRP]; decide, hx1, hy1, hz1, hQ1⟩
  | dbl x3 y3 =>
    rcases hcmd with ⟨hx3Len, hx3Lt, hy3Len, hy3Lt⟩
    dsimp only [c2P1StepSpec]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, hspD, _⟩ :=
      c2_p1_dispatch c0 im0 1#32 (by decide) hpc hnt hnp hld hsp
    have hpcD' : cD.pc = 0x8b0#32 := by simpa using hpcD
    let rC := evalMegaBlock c2DblCmdOps cD im0 []
    have hblkC := coreIoExec_of_megaBlock 2 2 0x8b0 c2DblCmdOps cert_c2DblCmd cD im0 []
      hpcD' hntD hnpD hld (by simp [c2DblCmdOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkC
    have hpcC : rC.1.pc = 0x8b4#32 := by
      rw [show rC.1.pc = cD.pc + w32 (blockBytes c2DblCmdOps) from evalMegaBlock_pc ..,
        hpcD']; decide
    have hcmC : commProj (evalMegaBlock c2DblCmdOps cD im0 []).2.2.2 = [.fifoPush 1 1#32] := by
      dsimp only [c2DblCmdOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj, BioIoOp.isComm]
      simp only [getSReg_with_pc, getSReg_setSReg_same _ hw14,
        show getSReg cD .x0 = 0#32 from rfl, BitVec.zero_add]
      decide
    have hspC : getSReg rC.1 .x2 = c2Sp := by
      simp only [rC, c2DblCmdOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspD]
    obtain ⟨trB, cB, im1, hcmB, hexB, hpcB, hntB, hnpB, hld1, hspB, hx1, hy1, hz1,
      hzL, hzLt', hQ1⟩ :=
      c2_dbl_body_exec rC.1 im0 tblYQ x1 y1 z1 x3 y3 hxLen hxLt hyLen hyLt hzLen hzLt
        hx3Len hy3Len hxRd hyRd hzRd hQ hpcC
        ((evalMegaBlock_trapped ..).trans hntD) ((evalMegaBlock_pendingWb ..).trans hnpD) hld hspC
    refine ⟨_, cB, im1, by rw [commProj_append, commProj_append, hcmD, hcmC, hcmB]; rfl,
      (hexD.trans (hblkC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpcB, hntB, hnpB, hld1, hspB, hx3Len, hx3Lt, hy3Len, hy3Lt, hzL, hzLt', hx1, hy1, hz1, hQ1⟩
  | maddCont w z1z1 h hh x3 y3 =>
    rcases hcmd with ⟨hw0, hw2, hidx, hz11L, hz11Lt, hhL, hhLt, hhhL, hhhLt, hx3L, hx3Lt, hy3L,
      hy3Lt⟩
    dsimp only [c2P1StepSpec]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, hspD, h11D⟩ :=
      c2_p1_dispatch c0 im0 w hw0 hpc hnt hnp hld hsp
    have hpcD' : cD.pc = 0x826#32 := by
      have hne1 : (w &&& 3#32) ≠ 1#32 := by rw [hw2]; decide
      have hne3 : (w &&& 3#32) ≠ 3#32 := by rw [hw2]; decide
      simpa [hne1, hne3] using hpcD
    obtain ⟨trP, cP, im1, hcmP, hexP, hpcP, hntP, hnpP, hld1, hspP, h13P, h14P, _, hy1, hz1, hQ1⟩ :=
      c2_madd_pre_exec cD im0 tblYQ w 0#32 x1 y1 z1 z1z1 hidx hyLen hyLt hzLen hzLt hz11L hz11Lt
        hxRd hyRd hzRd hQ hQPos hQLen hpcD' hntD hnpD hld hspD h11D
    have hbrD := coreIoExec_branch_tgt 2 0x856 0 .x13 .x14 94 4 0x8b4#32 0x85a#32 cert_c2MdBrDbl
      (by decide) (by decide) (by decide) cP im1 hpcP hntP hnpP hld1
    have hcd : branchCond 0 (getSReg cP .x13) (getSReg cP .x14) = false := by
      rw [h13P, h14P]; rfl
    let cI := { cP with pc := 0x85a#32 }
    have hbrD' : CoreIoExec 2 [(0x856#32, .pure)] (fun c im => c = cP ∧ im = im1)
        (fun c im => c = cI ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hcd, cI] using hbrD
    have hbrI := coreIoExec_branch_tgt 2 0x85a 1 .x13 .x0 (-74) 2 0x810#32 0x85c#32 cert_c2MdBrInf
      (by decide) (by decide) (by decide) cI im1 rfl hntP hnpP hld1
    have hci : branchCond 1 (getSReg cI .x13) (getSReg cI .x0) = false := by
      rw [show getSReg cI .x13 = 0#32 from h13P, show getSReg cI .x0 = 0#32 from rfl]; rfl
    let cT := { cI with pc := 0x85c#32 }
    have hbrI' : CoreIoExec 2 [(0x85a#32, .pure)] (fun c im => c = cI ∧ im = im1)
        (fun c im => c = cT ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hci, cT] using hbrI
    obtain ⟨trT, cEnd, im2, hcmT, hexT, hpcT, hntT, hnpT, hld2, hspT, hx2, hy2, hz2,
      hzL, hzLt', hQ2⟩ :=
      c2_madd_cont_tail_exec cT im1 tblYQ y1 z1 h hh x3 y3 hyLen hyLt hzLen hzLt hhL hhLt
        hhhL hhhLt hx3L hy3L hy1 hz1 hQ1 rfl hntP hnpP hld1 hspP
    refine ⟨_, cEnd, im2, ?_,
      (((hexD.trans (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbrD'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbrI'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpcT, hntT, hnpT, hld2, hspT, hx3L, hx3Lt, hy3L, hy3Lt, hzL, hzLt', hx2, hy2, hz2, hQ2⟩
    simp only [commProj_append, hcmD, hcmP, hcmT, commProj_pure_cons,
      List.nil_append, List.cons_append, List.append_assoc]
  | maddDbl w z1z1 x3 y3 =>
    rcases hcmd with ⟨hw0, hw2, hidx, hz11L, hz11Lt, hx3L, hx3Lt, hy3L, hy3Lt⟩
    dsimp only [c2P1StepSpec]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, hspD, h11D⟩ :=
      c2_p1_dispatch c0 im0 w hw0 hpc hnt hnp hld hsp
    have hpcD' : cD.pc = 0x826#32 := by
      have hne1 : (w &&& 3#32) ≠ 1#32 := by rw [hw2]; decide
      have hne3 : (w &&& 3#32) ≠ 3#32 := by rw [hw2]; decide
      simpa [hne1, hne3] using hpcD
    obtain ⟨trP, cP, im1, hcmP, hexP, hpcP, hntP, hnpP, hld1, hspP, h13P, h14P, hx1, hy1, hz1,
      hQ1⟩ :=
      c2_madd_pre_exec cD im0 tblYQ w 1#32 x1 y1 z1 z1z1 hidx hyLen hyLt hzLen hzLt hz11L hz11Lt
        hxRd hyRd hzRd hQ hQPos hQLen hpcD' hntD hnpD hld hspD h11D
    have hbrD := coreIoExec_branch_tgt 2 0x856 0 .x13 .x14 94 4 0x8b4#32 0x85a#32 cert_c2MdBrDbl
      (by decide) (by decide) (by decide) cP im1 hpcP hntP hnpP hld1
    have hcd : branchCond 0 (getSReg cP .x13) (getSReg cP .x14) = true := by
      rw [h13P, h14P]; rfl
    have hbrD' : CoreIoExec 2 [(0x856#32, .pure)] (fun c im => c = cP ∧ im = im1)
        (fun c im => c = { cP with pc := 0x8b4#32 } ∧ im = im1 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 2 im) := by simpa [hcd] using hbrD
    obtain ⟨trB, cB, im2, hcmB, hexB, hpcB, hntB, hnpB, hld2, hspB, hx2, hy2, hz2,
      hzL, hzLt', hQ2⟩ :=
      c2_dbl_body_exec { cP with pc := 0x8b4#32 } im1 tblYQ x1 y1 z1 x3 y3 hxLen hxLt hyLen hyLt
        hzLen hzLt hx3L hy3L hx1 hy1 hz1 hQ1 rfl hntP hnpP hld1 hspP
    refine ⟨_, cB, im2, ?_,
      ((hexD.trans (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbrD'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpcB, hntB, hnpB, hld2, hspB, hx3L, hx3Lt, hy3L, hy3Lt, hzL, hzLt', hx2, hy2, hz2, hQ2⟩
    have hcmB' : commProj trB = (c2DblBodySpec x1 y1 z1 x3 y3).1 := hcmB
    simp only [commProj_append, hcmD, hcmP, hcmB', commProj_pure_cons,
      List.nil_append, List.cons_append, List.append_assoc]
  | maddInf w z1z1 =>
    rcases hcmd with ⟨hw0, hw2, hidx, hz11L, hz11Lt⟩
    dsimp only [c2P1StepSpec]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, hspD, h11D⟩ :=
      c2_p1_dispatch c0 im0 w hw0 hpc hnt hnp hld hsp
    have hpcD' : cD.pc = 0x826#32 := by
      have hne1 : (w &&& 3#32) ≠ 1#32 := by rw [hw2]; decide
      have hne3 : (w &&& 3#32) ≠ 3#32 := by rw [hw2]; decide
      simpa [hne1, hne3] using hpcD
    obtain ⟨trP, cP, im1, hcmP, hexP, hpcP, hntP, hnpP, hld1, hspP, h13P, h14P, hx1, hy1, hz1,
      hQ1⟩ :=
      c2_madd_pre_exec cD im0 tblYQ w 2#32 x1 y1 z1 z1z1 hidx hyLen hyLt hzLen hzLt hz11L hz11Lt
        hxRd hyRd hzRd hQ hQPos hQLen hpcD' hntD hnpD hld hspD h11D
    have hbrD := coreIoExec_branch_tgt 2 0x856 0 .x13 .x14 94 4 0x8b4#32 0x85a#32 cert_c2MdBrDbl
      (by decide) (by decide) (by decide) cP im1 hpcP hntP hnpP hld1
    have hcd : branchCond 0 (getSReg cP .x13) (getSReg cP .x14) = false := by
      rw [h13P, h14P]; rfl
    let cI := { cP with pc := 0x85a#32 }
    have hbrD' : CoreIoExec 2 [(0x856#32, .pure)] (fun c im => c = cP ∧ im = im1)
        (fun c im => c = cI ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hcd, cI] using hbrD
    have hbrI := coreIoExec_branch_tgt 2 0x85a 1 .x13 .x0 (-74) 2 0x810#32 0x85c#32 cert_c2MdBrInf
      (by decide) (by decide) (by decide) cI im1 rfl hntP hnpP hld1
    have hci : branchCond 1 (getSReg cI .x13) (getSReg cI .x0) = true := by
      rw [show getSReg cI .x13 = 2#32 from h13P, show getSReg cI .x0 = 0#32 from rfl]; rfl
    have hbrI' : CoreIoExec 2 [(0x85a#32, .pure)] (fun c im => c = cI ∧ im = im1)
        (fun c im => c = { cI with pc := 0x810#32 } ∧ im = im1 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 2 im) := by simpa [hci] using hbrI
    refine ⟨_, { cI with pc := 0x810#32 }, im1, ?_,
      ((hexD.trans (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbrD'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbrI'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      rfl, hntP, hnpP, hld1, hspP, hxLen, hxLt, hyLen, hyLt, hzLen, hzLt, hx1, hy1, hz1, hQ1⟩
    simp only [commProj_append, hcmD, hcmP, commProj_pure_cons, commProj_nil,
      List.nil_append, List.cons_append, List.append_assoc]

theorem c2_p1_loop_exec (tblYQ : Fin 4 → L32)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hQLen : ∀ j : Fin 4, (tblYQ j).length = 8) :
    ∀ (cmds : List C2P1Cmd) (hcmds : ∀ c ∈ cmds, c.valid)
      (c0 : CSt) (im0 : Imem) (x1 y1 z1 : L32),
      x1.length = 8 → words32Nat x1 < p256 →
      y1.length = 8 → words32Nat y1 < p256 →
      z1.length = 8 → words32Nat z1 < p256 →
      readWords im0 (c2Slot 0) 8 = x1 → readWords im0 (c2Slot 1) 8 = y1 →
      readWords im0 (c2Slot 2) 8 = z1 →
      (∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j) →
      c0.pc = 0x810#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 2 im0 → getSReg c0 .x2 = c2Sp →
      ∃ tr cEnd imEnd,
        commProj tr = c2P1LoopComm tblYQ x1 y1 z1 cmds hcmds ∧
        CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cEnd ∧ im = imEnd ∧ c.trapped = true ∧ c.pc = megaHaltPc 2 ∧
            MegaImemLoaded 2 im) ∧
        cEnd.trapped = true ∧ cEnd.pc = megaHaltPc 2 := by
  intro cmds
  induction cmds with
  | nil =>
    intro hcmds c0 im0 x1 y1 z1 _ _ _ _ _ _ _ _ _ _ hpc hnt hnp hld hsp
    have hw11 : isWritableSReg .x11 = true := by decide
    let popOps : List (Nat × MegaMiniOp × Nat) := [(0x810, .fifoPop .x11 2, 2)]
    let rP := evalMegaBlock popOps c0 im0 [0#32]
    have hblkP := coreIoExec_of_megaBlock 2 1 0x810 popOps cert_c2LpPop c0 im0 [0#32]
      hpc hnt hnp hld (by simp [popOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkP
    have hpcP : rP.1.pc = 0x812#32 := by
      rw [show rP.1.pc = c0.pc + w32 (blockBytes popOps) from evalMegaBlock_pc .., hpc]; decide
    have htrP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have h11P : getSReg rP.1 .x11 = 0#32 := by
      simp [rP, popOps, evalMegaBlock, execMegaMini, getSReg_with_pc, getSReg_setSReg_same _ hw11]
    have hbr0 := coreIoExec_branch_tgt 2 0x812 0 .x11 .x0 284 4 0x92e#32 0x816#32 cert_c2LpBr0
      (by decide) (by decide) (by decide) rP.1 im0 hpcP htrP hnpP hld
    have hc0 : branchCond 0 (getSReg rP.1 .x11) (getSReg rP.1 .x0) = true := by
      rw [h11P, show getSReg rP.1 .x0 = 0#32 from rfl]; rfl
    let cE0 := { rP.1 with pc := 0x92e#32 }
    have hbr0' : CoreIoExec 2 [(0x812#32, .pure)] (fun c im => c = rP.1 ∧ im = im0)
        (fun c im => c = cE0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hc0, cE0] using hbr0
    let pushOps : List (Nat × MegaMiniOp × Nat) := [(0x92e, .fifoPushZero 1, 2)]
    let rZ := evalMegaBlock pushOps cE0 im0 []
    have hblkZ := coreIoExec_of_megaBlock 2 1 0x92e pushOps cert_c2ExitPush cE0 im0 []
      rfl htrP hnpP hld (by simp [pushOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkZ
    have hpcZ : rZ.1.pc = 0x930#32 := by
      rw [show rZ.1.pc = cE0.pc + w32 (blockBytes pushOps) from evalMegaBlock_pc ..]
      dsimp only [cE0]; decide
    obtain ⟨trD, cEnd, hcmD, hexD, htrE, hpcE⟩ :=
      c2_done_exec rZ.1 im0 hpcZ ((evalMegaBlock_trapped ..).trans htrP)
        ((evalMegaBlock_pendingWb ..).trans hnpP) hld
    have hcmP : commProj (evalMegaBlock popOps c0 im0 [0#32]).2.2.2 = [.fifoPop 2 0#32] := rfl
    have hcmZ : commProj (evalMegaBlock pushOps cE0 im0 []).2.2.2 = [.fifoPush 1 0#32] := rfl
    refine ⟨_, cEnd, im0, ?_,
      ((hblkP.trans (hbr0'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkZ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      htrE, hpcE⟩
    simp only [c2P1LoopComm, commProj_append, hcmP, hcmZ, hcmD, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
  | cons hd tl ih =>
    intro hcmds c0 im0 x1 y1 z1 hxL hxLt hyL hyLt hzL hzLt hxRd hyRd hzRd hQ hpc hnt hnp hld hsp
    have hhd : hd.valid := hcmds hd List.mem_cons_self
    have htl : ∀ c ∈ tl, c.valid := fun c hc => hcmds c (List.mem_cons_of_mem _ hc)
    rcases hst : c2P1StepSpec tblYQ x1 y1 z1 hd hhd with ⟨ops, nx, ny, nz⟩
    obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hsp1,
      hnxL, hnxLt, hnyL, hnyLt, hnzL, hnzLt, hx1, hy1, hz1, hQ1⟩ := by
      have h1 := c2_p1_step_exec c0 im0 tblYQ x1 y1 z1 hd hhd hxL hxLt hyL hyLt hzL hzLt
        hxRd hyRd hzRd hQ hQPos hQLen hpc hnt hnp hld hsp
      rw [hst] at h1
      exact h1
    obtain ⟨tr2, cEnd, imEnd, hcm2, hex2, htrE, hpcE⟩ :=
      ih htl c1 im1 nx ny nz hnxL hnxLt hnyL hnyLt hnzL hnzLt hx1 hy1 hz1 hQ1
        hpc1 hnt1 hnp1 hld1 hsp1
    refine ⟨_, cEnd, imEnd, ?_,
      hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), htrE, hpcE⟩
    dsimp only [c2P1LoopComm]
    rw [hst]
    dsimp only
    rw [commProj_append, hcm1, hcm2]

/-- Entry-point wrapper for `.Lc2_p1_lp` (`0x810`) requiring NO precondition on `(X1, Y1, Z1)`
when `cmds` is empty or starts with `C2P1Cmd.load`. -/
theorem c2_p1_entry_exec (tblYQ : Fin 4 → L32) (x1 y1 z1 : L32)
    (cmds : List C2P1Cmd) (hcmds : ∀ c ∈ cmds, c.valid)
    (hhead : ∀ c, cmds.head? = some c → ∃ w nx, c = .load w nx)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hQLen : ∀ j : Fin 4, (tblYQ j).length = 8)
    (c0 : CSt) (im0 : Imem)
    (hQ : ∀ j : Fin 4, readWords im0 (c2Sp + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hpc : c0.pc = 0x810#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr cEnd imEnd,
      commProj tr = c2P1LoopComm tblYQ x1 y1 z1 cmds hcmds ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cEnd ∧ im = imEnd ∧ c.trapped = true ∧ c.pc = megaHaltPc 2 ∧
          MegaImemLoaded 2 im) ∧
      cEnd.trapped = true ∧ cEnd.pc = megaHaltPc 2 := by
  cases cmds with
  | nil =>
    have hw11 : isWritableSReg .x11 = true := by decide
    let popOps : List (Nat × MegaMiniOp × Nat) := [(0x810, .fifoPop .x11 2, 2)]
    let rP := evalMegaBlock popOps c0 im0 [0#32]
    have hblkP := coreIoExec_of_megaBlock 2 1 0x810 popOps cert_c2LpPop c0 im0 [0#32]
      hpc hnt hnp hld (by simp [popOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkP
    have hpcP : rP.1.pc = 0x812#32 := by
      rw [show rP.1.pc = c0.pc + w32 (blockBytes popOps) from evalMegaBlock_pc .., hpc]; decide
    have htrP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have h11P : getSReg rP.1 .x11 = 0#32 := by
      simp [rP, popOps, evalMegaBlock, execMegaMini, getSReg_with_pc, getSReg_setSReg_same _ hw11]
    have hbr0 := coreIoExec_branch_tgt 2 0x812 0 .x11 .x0 284 4 0x92e#32 0x816#32 cert_c2LpBr0
      (by decide) (by decide) (by decide) rP.1 im0 hpcP htrP hnpP hld
    have hc0 : branchCond 0 (getSReg rP.1 .x11) (getSReg rP.1 .x0) = true := by
      rw [h11P, show getSReg rP.1 .x0 = 0#32 from rfl]; rfl
    let cE0 := { rP.1 with pc := 0x92e#32 }
    have hbr0' : CoreIoExec 2 [(0x812#32, .pure)] (fun c im => c = rP.1 ∧ im = im0)
        (fun c im => c = cE0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hc0, cE0] using hbr0
    let pushOps : List (Nat × MegaMiniOp × Nat) := [(0x92e, .fifoPushZero 1, 2)]
    let rZ := evalMegaBlock pushOps cE0 im0 []
    have hblkZ := coreIoExec_of_megaBlock 2 1 0x92e pushOps cert_c2ExitPush cE0 im0 []
      rfl htrP hnpP hld (by simp [pushOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkZ
    have hpcZ : rZ.1.pc = 0x930#32 := by
      rw [show rZ.1.pc = cE0.pc + w32 (blockBytes pushOps) from evalMegaBlock_pc ..]
      dsimp only [cE0]; decide
    obtain ⟨trD, cEnd, hcmD, hexD, htrE, hpcE⟩ :=
      c2_done_exec rZ.1 im0 hpcZ ((evalMegaBlock_trapped ..).trans htrP)
        ((evalMegaBlock_pendingWb ..).trans hnpP) hld
    have hcmP : commProj (evalMegaBlock popOps c0 im0 [0#32]).2.2.2 = [.fifoPop 2 0#32] := rfl
    have hcmZ : commProj (evalMegaBlock pushOps cE0 im0 []).2.2.2 = [.fifoPush 1 0#32] := rfl
    refine ⟨_, cEnd, im0, ?_,
      ((hblkP.trans (hbr0'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkZ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      htrE, hpcE⟩
    simp only [c2P1LoopComm, commProj_append, hcmP, hcmZ, hcmD, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
  | cons hd tl =>
    obtain ⟨w, nx, rfl⟩ := hhead hd rfl
    have hhd : (C2P1Cmd.load w nx).valid := hcmds _ List.mem_cons_self
    have htl : ∀ c ∈ tl, c.valid := fun c hc => hcmds c (List.mem_cons_of_mem _ hc)
    rcases hhd with ⟨hw0, hw3, hidx, hnxLen, hnxLt⟩
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, hspD, h11D⟩ :=
      c2_p1_dispatch c0 im0 w hw0 hpc hnt hnp hld hsp
    have hpcD' : cD.pc = 0x892#32 := by
      have hne1 : (w &&& 3#32) ≠ 1#32 := by rw [hw3]; decide
      simpa [hne1, hw3] using hpcD
    obtain ⟨trL, cL, im1, hcmL, hexL, hpcL, hntL, hnpL, hld1, hspL, hx1, hy1, hz1,
      hnyL, hnyLt, hQ1⟩ :=
      c2_cmd_load_exec cD im0 tblYQ w nx hidx hnxLen hQ hQPos hQLen hpcD' hntD hnpD hld hspD h11D
    obtain ⟨tr2, cEnd, imEnd, hcm2, hex2, htrE, hpcE⟩ :=
      c2_p1_loop_exec tblYQ hQPos hQLen tl htl cL im1 nx (c2LoadYWords tblYQ w hidx) constRPWords
        hnxLen hnxLt hnyL hnyLt rfl (by rw [words32Nat_constRP]; decide) hx1 hy1 hz1 hQ1
        hpcL hntL hnpL hld1 hspL
    refine ⟨_, cEnd, imEnd, ?_,
      (hexD.trans (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      htrE, hpcE⟩
    unfold c2P1LoopComm c2P1StepSpec
    simp only [commProj_append, hcmD, hcmL, hcm2, List.append_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
