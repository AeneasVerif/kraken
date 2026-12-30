/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.StepEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.FieldMath

/-!
# Block Execution Composition, Memory Frame, & DWMAC Helpers (`P256.Verify4Bio.BlockKit`)

Shared helper lemmas for composing `CoreIoExec` straight-line blocks (`evalMegaBlock_append`,
`MegaBlockPre_append`), chaining `imemAgreeOutside` stack frames, updating/reading 8-word
buffers, and proving 32-bit `DWMAC_A0` / `ROW7` arithmetic steps across all 4 cores.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne
   readWords readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. `evalMegaBlock` & `MegaBlockPre` Append Lemmas -/

theorem megaBlockPre_append (cid : CoreId) (a b : List (Nat × MegaMiniOp × Nat))
    (c0 : CSt) (im0 : Imem) (pops0 : L32) :
    MegaBlockPre cid (a ++ b) c0 im0 pops0 ↔
      MegaBlockPre cid a c0 im0 pops0 ∧
      let r := evalMegaBlock a c0 im0 pops0
      MegaBlockPre cid b r.1 r.2.1 r.2.2.1 := by
  induction a generalizing c0 im0 pops0 with
  | nil => simp [MegaBlockPre, evalMegaBlock]
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.cons_append, MegaBlockPre, evalMegaBlock]
    rw [ih]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem evalMegaBlock_append (a b : List (Nat × MegaMiniOp × Nat))
    (c0 : CSt) (im0 : Imem) (pops0 : L32) :
    let r1 := evalMegaBlock a c0 im0 pops0
    let r2 := evalMegaBlock b r1.1 r1.2.1 r1.2.2.1
    evalMegaBlock (a ++ b) c0 im0 pops0 = (r2.1, r2.2.1, r2.2.2.1, r1.2.2.2 ++ r2.2.2.2) := by
  induction a generalizing c0 im0 pops0 with
  | nil => simp [evalMegaBlock]
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.cons_append, evalMegaBlock]
    have h := ih (execMegaMini op sz c0 im0 pops0).1
      (execMegaMini op sz c0 im0 pops0).2.1 (execMegaMini op sz c0 im0 pops0).2.2.1
    dsimp only at h
    rw [h]

theorem decodeMegaBlock_split {cid : CoreId} {pc0 n1 n2 : Nat}
    {ops1 ops2 : List (Nat × MegaMiniOp × Nat)}
    (h : decodeMegaBlock cid pc0 (n1 + n2) = some (ops1 ++ ops2))
    (h1len : ops1.length = n1) :
    decodeMegaBlock cid pc0 n1 = some ops1 := by
  induction n1 generalizing pc0 ops1 with
  | zero =>
    have hnil : ops1 = [] := List.eq_nil_of_length_eq_zero h1len
    subst hnil
    rfl
  | succ m ih =>
    cases ops1 with
    | nil => cases h1len
    | cons hd tl =>
      rw [Nat.succ_add] at h
      unfold decodeMegaBlock at h ⊢
      cases hd1 : decodeMegaMiniAt cid pc0 with
      | none => rw [hd1] at h; cases h
      | some p1 =>
        rcases p1 with ⟨op, sz⟩
        rw [hd1] at h
        dsimp only at h ⊢
        cases hd2 : decodeMegaBlock cid (pc0 + sz) (m + n2) with
        | none => rw [hd2] at h; cases h
        | some rest =>
          rw [hd2] at h
          injection h with hEq
          simp only [List.cons_append] at hEq
          injection hEq with hHd hTl
          subst hHd
          rw [ih (hTl ▸ hd2) (Nat.succ.inj h1len)]

/-! ## 2. `imemAgreeOutside` & Stack Address Helpers -/

theorem imemAgreeOutside_refl (im : Imem) (lo hi : Nat) :
    imemAgreeOutside im im lo hi := fun _ _ => rfl

theorem imemAgreeOutside_trans {im1 im2 im3 : Imem} {lo hi : Nat}
    (h1 : imemAgreeOutside im1 im2 lo hi) (h2 : imemAgreeOutside im2 im3 lo hi) :
    imemAgreeOutside im1 im3 lo hi := fun a ha => (h2 a ha).trans (h1 a ha)

theorem imemAgreeOutside_mono {im1 im2 : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (h : imemAgreeOutside im1 im2 lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    imemAgreeOutside im1 im2 lo2 hi2 := fun a ha =>
  h a (by rcases ha with hlt | hge; exact Or.inl (by omega); exact Or.inr (by omega))

theorem imemAgreeOutside_writeWord_addr {im : Imem} {a v : W32} {lo hi : Nat}
    (ha : a.toNat < 0x1000) (hlo : 4 * lo ≤ a.toNat) (hhi : a.toNat < 4 * hi) :
    imemAgreeOutside im (im.writeWord (a.extractLsb' 2 10) v) lo hi := by
  apply imemAgreeOutside_writeWord
  · simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega

theorem imemAgreeOutside_writeHalf_addr {im : Imem} {a : W32} {v : BitVec 16} {lo hi : Nat}
    (ha : a.toNat < 0x1000) (hlo : 4 * lo ≤ a.toNat) (hhi : a.toNat < 4 * hi) :
    imemAgreeOutside im (imemWriteHalf im a v) lo hi := by
  intro idx hidx
  unfold imemWriteHalf WordMem.writeMasked
  have hne : idx ≠ a.extractLsb' 2 10 := by
    intro heq
    subst heq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hidx
    rcases hidx with h1 | h2 <;> omega
  cases a.getLsbD 1
  · simp only [show (0b0011#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      WordMem.readWord_writeWord_ne _ (Ne.symm hne)]
  · simp only [show (0b1100#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      WordMem.readWord_writeWord_ne _ (Ne.symm hne)]

theorem isMegaStackWordAddr_of_bounds {cid : CoreId} {a : W32}
    (hlo : megaImageBytes cid ≤ a.toNat) (hhi : a.toNat < 0x1000) (hal : a.toNat % 4 = 0) :
    isMegaStackWordAddr cid a := ⟨hlo, hhi, hal⟩

theorem isLocalWordAddr_of_bounds {a : W32} (hhi : a.toNat < 0x1000) (hal : a.toNat % 4 = 0) :
    isLocalWordAddr a := ⟨hhi, hal⟩

theorem bv32_add_toNat_of_lt {a b : W32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv32_sub_toNat_of_le {a : W32} {k : Nat} (hle : k ≤ a.toNat) :
    (a + w32 (2 ^ 32 - k)).toNat = a.toNat - k := by
  have ha := a.isLt
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - k < 2 ^ 32)]
    have hsum : a.toNat + (2 ^ 32 - k) = (a.toNat - k) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem readWord_of_readWords {im : Imem} {base : W32} {n i : Nat}
    (hi : i < n) (hbound : base.toNat + 4 * n ≤ 0x1000) :
    im.readWord ((base + w32 (4 * i)).extractLsb' 2 10) =
      (readWords im base n)[i]'(by rw [readWords_length]; exact hi) :=
  (readWords_getElem im base n i hi (by omega)).symm

theorem readWords_cons (im : Imem) (base : W32) (n : Nat)
    (hbound : base.toNat + 4 * (n + 1) ≤ 0x1000) :
    readWords im base (n + 1) =
      im.readWord (base.extractLsb' 2 10) :: readWords im (base + 4#32) n := by
  apply List.ext_getElem
  · simp [readWords_length]
  · intro i hi _
    have hilt : i < n + 1 := by rw [readWords_length] at hi; exact hi
    rw [readWords_getElem im base (n + 1) i hilt (by omega)]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      congr 1
      simp
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [readWords_getElem im (base + 4#32) n j (by omega)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
      omega

theorem readWords_eq_of_pointwise {im : Imem} {base : W32} {ws : L32}
    (hbound : base.toNat + 4 * ws.length ≤ 0x1000)
    (h : ∀ (i : Nat) (hi : i < ws.length),
      im.readWord ((base + w32 (4 * i)).extractLsb' 2 10) = ws[i]'hi) :
    readWords im base ws.length = ws := by
  apply List.ext_getElem
  · simp [readWords_length]
  · intro i hi _
    have hilt : i < ws.length := by rw [readWords_length] at hi; exact hi
    rw [readWords_getElem im base ws.length i hilt (by omega)]
    exact h i hilt

/-! ## 3. 32-Bit MAC & Carry-Chain Arithmetic Lemmas -/

/-- Exact 1-limb `DWMAC_A0` identity:
`(lo, cout)` computed by `mul`, `mulhu`, `add cIn`, `add wDst`, `sltu`, `sltu`, `add`, `add`
satisfies `lo + cout * 2^32 = ai * bj + wDst + cIn` with zero 32-bit overflow in `cout`. -/
theorem dwmac32_exact (ai bj wDst cIn : W32) :
    let pLo := ai * bj
    let pHi := mulhu32 ai bj
    let s1 := pLo + cIn
    let lo := wDst + s1
    let c1 : W32 := if s1.ult cIn then 1#32 else 0#32
    let c2 : W32 := if lo.ult s1 then 1#32 else 0#32
    let cout := pHi + c1 + c2
    lo.toNat + cout.toNat * 2 ^ 32 = ai.toNat * bj.toNat + wDst.toNat + cIn.toNat := by
  dsimp only
  have hm := bv32_mul_mulhu32 ai bj
  have h1 := bv32_add_carry (ai * bj) cIn
  have h2 := bv32_add_carry wDst (ai * bj + cIn)
  have hai := ai.isLt
  have hbj := bj.isLt
  have hw := wDst.isLt
  have hci := cIn.isLt
  generalize hb1 : (ai * bj + cIn).ult cIn = b1 at h1 ⊢
  generalize hb2 : (wDst + (ai * bj + cIn)).ult (ai * bj + cIn) = b2 at h2 ⊢
  have hc1n : (if b1 then (1#32 : W32) else 0#32).toNat = if b1 then 1 else 0 := by
    cases b1 <;> rfl
  have hc2n : (if b2 then (1#32 : W32) else 0#32).toNat = if b2 then 1 else 0 := by
    cases b2 <;> rfl
  have hsum : (wDst + (ai * bj + cIn)).toNat +
      ((mulhu32 ai bj).toNat + (if b1 then 1 else 0) + (if b2 then 1 else 0)) * 2 ^ 32 =
      ai.toNat * bj.toNat + wDst.toNat + cIn.toNat := by
    grind
  have hprod : ai.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlt : (mulhu32 ai bj).toNat + (if b1 then 1 else 0) + (if b2 then 1 else 0) < 2 ^ 32 := by
    omega
  have hcout : (mulhu32 ai bj + (if b1 then 1#32 else 0#32) + (if b2 then 1#32 else 0#32)).toNat =
      (mulhu32 ai bj).toNat + (if b1 then 1 else 0) + (if b2 then 1 else 0) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hc1n, hc2n]
    have hinner : ((mulhu32 ai bj).toNat + if b1 then 1 else 0) % 2 ^ 32 =
        (mulhu32 ai bj).toNat + if b1 then 1 else 0 := Nat.mod_eq_of_lt (by omega)
    rw [hinner, Nat.mod_eq_of_lt (by omega)]
  rw [hcout]
  exact hsum

/-- Exact 1-limb `CM2_ROW7` / `p2a` MAC identity (`pLo + pa + cin`). -/
theorem row7_mac32_exact (s0 bj pa cin : W32) :
    let pLo := s0 * bj
    let pHi := mulhu32 s0 bj
    let s1 := pLo + pa
    let c1 : W32 := if s1.ult pa then 1#32 else 0#32
    let lo := s1 + cin
    let c2 : W32 := if lo.ult cin then 1#32 else 0#32
    let cout := (pHi + c1) + c2
    lo.toNat + cout.toNat * 2 ^ 32 = s0.toNat * bj.toNat + pa.toNat + cin.toNat := by
  have h := dwmac32_exact s0 bj cin pa
  dsimp only at h ⊢
  have hcomm : s0 * bj + pa + cin = cin + (s0 * bj + pa) := BitVec.add_comm _ _
  have hult : (cin + (s0 * bj + pa)).ult cin = (cin + (s0 * bj + pa)).ult (s0 * bj + pa) := by
    have h1 := bv32_add_carry (s0 * bj + pa) cin
    have h2 := bv32_add_carry cin (s0 * bj + pa)
    rw [hcomm] at h1
    cases hb1 : (cin + (s0 * bj + pa)).ult cin <;>
    cases hb2 : (cin + (s0 * bj + pa)).ult (s0 * bj + pa) <;>
    simp_all <;> omega
  rw [hcomm, hult]
  omega

/-- Exact 1-limb head MAC identity (`s0 * a0 + t1`). -/
theorem head_mac32_exact (s0 a0 t1 : W32) :
    let lo := s0 * a0 + t1
    let c1 : W32 := if lo.ult t1 then 1#32 else 0#32
    let cout := mulhu32 s0 a0 + c1
    lo.toNat + cout.toNat * 2 ^ 32 = s0.toNat * a0.toNat + t1.toNat := by
  have h := dwmac32_exact s0 a0 0#32 t1
  dsimp only at h ⊢
  have h0 : (0#32 : W32) + (s0 * a0 + t1) = s0 * a0 + t1 := BitVec.zero_add _
  have hu0 : (s0 * a0 + t1).ult (s0 * a0 + t1) = false := by simp [BitVec.ult]
  rw [h0, hu0] at h
  simpa using h

theorem setSReg_pc (c : CSt) (r : Reg) (v : W32) : (setSReg c r v).pc = c.pc := by
  cases r <;> rfl

theorem getSReg_with_pc (c : CSt) (npc : W32) (r : Reg) :
    getSReg { c with pc := npc } r = getSReg c r := by
  cases r <;> rfl

theorem getSReg_setSReg_ite (c : CSt) {rd : Reg} (hw : isWritableSReg rd = true)
    (r : Reg) (v : W32) :
    getSReg (setSReg c rd v) r = if r = rd then v else getSReg c r := by
  by_cases h : r = rd
  · subst h
    simp [getSReg_setSReg_same c hw v]
  · simp [h, getSReg_setSReg_ne c (Ne.symm h) v]

theorem execMegaMini_pc (op : MegaMiniOp) (sz : Nat) (c : CSt) (im : Imem) (pops : L32) :
    (execMegaMini op sz c im pops).1.pc = c.pc + w32 sz := by
  cases op <;> rfl

def blockBytes : List (Nat × MegaMiniOp × Nat) → Nat
  | [] => 0
  | (_, _, sz) :: rest => sz + blockBytes rest

theorem evalMegaBlock_pc (ops : List (Nat × MegaMiniOp × Nat))
    (c : CSt) (im : Imem) (pops : L32) :
    (evalMegaBlock ops c im pops).1.pc = c.pc + w32 (blockBytes ops) := by
  induction ops generalizing c im pops with
  | nil => simp [evalMegaBlock, blockBytes]
  | cons hd tl ih =>
    rcases hd with ⟨_, op, sz⟩
    simp only [evalMegaBlock, blockBytes]
    rw [ih, execMegaMini_pc, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]

theorem setSReg_trapped (c : CSt) (r : Reg) (v : W32) : (setSReg c r v).trapped = c.trapped := by
  cases r <;> rfl

theorem setSReg_pendingWb (c : CSt) (r : Reg) (v : W32) :
    (setSReg c r v).pendingWb = c.pendingWb := by
  cases r <;> rfl

theorem execMegaMini_trapped (op : MegaMiniOp) (sz : Nat) (c : CSt) (im : Imem) (pops : L32) :
    (execMegaMini op sz c im pops).1.trapped = c.trapped := by
  cases op <;> simp [execMegaMini, setSReg_trapped]

theorem execMegaMini_pendingWb (op : MegaMiniOp) (sz : Nat) (c : CSt) (im : Imem) (pops : L32) :
    (execMegaMini op sz c im pops).1.pendingWb = c.pendingWb := by
  cases op <;> simp [execMegaMini, setSReg_pendingWb]

theorem evalMegaBlock_trapped (ops : List (Nat × MegaMiniOp × Nat))
    (c : CSt) (im : Imem) (pops : L32) :
    (evalMegaBlock ops c im pops).1.trapped = c.trapped := by
  induction ops generalizing c im pops with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, op, sz⟩
    simp only [evalMegaBlock]
    rw [ih, execMegaMini_trapped]

theorem evalMegaBlock_pendingWb (ops : List (Nat × MegaMiniOp × Nat))
    (c : CSt) (im : Imem) (pops : L32) :
    (evalMegaBlock ops c im pops).1.pendingWb = c.pendingWb := by
  induction ops generalizing c im pops with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, op, sz⟩
    simp only [evalMegaBlock]
    rw [ih, execMegaMini_pendingWb]

theorem coreIoExec_megaBlock_step {cid : CoreId} {n pc0 : Nat}
    {ops : List (Nat × MegaMiniOp × Nat)}
    (hblk : decodeMegaBlock cid pc0 n = some ops)
    {c0 : CSt} {im0 : Imem} {pops0 : L32}
    (hpc0 : c0.pc = w32 pc0) (hnt0 : c0.trapped = false) (hnp0 : c0.pendingWb = none)
    (hld0 : MegaImemLoaded cid im0)
    (hpre : MegaBlockPre cid ops c0 im0 pops0) :
    let r := evalMegaBlock ops c0 im0 pops0
    CoreIoExec cid r.2.2.2
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = r.1 ∧ im = r.2.1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im) :=
  coreIoExec_of_megaBlock cid n pc0 ops hblk c0 im0 pops0 hpc0 hnt0 hnp0 hld0 hpre

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
