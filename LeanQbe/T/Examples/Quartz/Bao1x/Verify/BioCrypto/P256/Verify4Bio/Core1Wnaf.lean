/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Dbl
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.WnafInvMath

/-!
# Core 1 Sparse wNAF Encoder (`P256.Verify4Bio.Core1Wnaf`)

Exact `CoreIoExec 1` verification of `c1_wnaf_enc` (`0x054c` → `ret` at `0x0606`) in
`p256_verify_mega_c1.S`, proving exact agreement with `wnafEnc w u` from `WnafInvMath.lean`
and exact halfword encoding `(bitPos <<< 7) ||| (isNeg <<< 5) ||| ((absVal >>> 1) + baseIdx)`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
   readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Halfword Record Encoding & Pure Arithmetic Helpers -/

def wnafRecHw (baseIdx : Nat) (r : WnafRec) : BitVec 16 :=
  BitVec.ofNat 16
    ((r.bitPos <<< 7) ||| (if r.isNeg then 1 <<< 5 else 0) ||| ((r.absVal >>> 1) + baseIdx))

def readWnafHws (im : Imem) (base : W32) (n : Nat) : List (BitVec 16) :=
  List.ofFn (fun i : Fin n => imemReadHalf im (base + w32 (2 * i.val)))

theorem readWnafHws_length (im : Imem) (base : W32) (n : Nat) :
    (readWnafHws im base n).length = n := by
  simp [readWnafHws]

theorem readWnafHws_getElem (im : Imem) (base : W32) (n i : Nat) (hi : i < n) :
    (readWnafHws im base n)[i]'(by rw [readWnafHws_length]; exact hi) =
      imemReadHalf im (base + w32 (2 * i)) := by
  simp [readWnafHws]

theorem readWnafHws_eq_of_agreeOutside {im0 im1 : Imem} {base : W32} {n lo hi : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) (hb2 : base.toNat % 2 = 0)
    (hhi : base.toNat + 2 * n ≤ 0x1000)
    (hdisj : (base.toNat + 2 * n + 3) / 4 ≤ lo ∨ hi ≤ base.toNat / 4) :
    readWnafHws im1 base n = readWnafHws im0 base n := by
  apply List.ext_getElem (by simp [readWnafHws_length])
  intro i hi1 _
  have hin : i < n := by simpa [readWnafHws_length] using hi1
  rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
  have haN : (base + w32 (2 * i)).toNat = base.toNat + 2 * i :=
    w32_add_nat_eq base (2 * i) (by lia)
  have hex : ((base + w32 (2 * i)).extractLsb' 2 10).toNat = (base.toNat + 2 * i) / 4 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, Nat.shiftRight_eq_div_pow]
    lia
  unfold imemReadHalf
  rw [hag _ (by rcases hdisj with h | h; exact Or.inl (by lia); exact Or.inr (by lia))]

private theorem bit1_eq_mod4 (a : W32) : a.getLsbD 1 = decide (a.toNat % 4 / 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.and_comm, Nat.and_one_is_mod, show a.toNat / 2 % 2 = a.toNat % 4 / 2 by lia]
  have : a.toNat % 4 / 2 < 2 := by lia
  rcases h : a.toNat % 4 / 2 with _ | _ | k
  · rfl
  · rfl
  · lia

private theorem halfAddr_ne_of_lt {a b : W32} (ha2 : a.toNat % 2 = 0) (hb2 : b.toNat % 2 = 0)
    (haHi : a.toNat < 0x1000) (hbHi : b.toNat < 0x1000) (hne : a.toNat ≠ b.toNat) :
    a.extractLsb' 2 10 ≠ b.extractLsb' 2 10 ∨ a.getLsbD 1 ≠ b.getLsbD 1 := by
  by_cases hq : a.toNat / 4 = b.toNat / 4
  · right
    intro heq
    rw [bit1_eq_mod4, bit1_eq_mod4] at heq
    have hma : a.toNat % 4 = 0 ∨ a.toNat % 4 = 2 := by lia
    have hmb : b.toNat % 4 = 0 ∨ b.toNat % 4 = 2 := by lia
    rcases hma with hma | hma <;> rcases hmb with hmb | hmb <;> simp [hma, hmb] at heq <;> lia
  · left
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
    lia

private theorem or_eq_zero_iff (a b : W32) : a ||| b = 0#32 ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi
                     have := congrArg (fun x => x.getLsbD i) h
                     simp [BitVec.getLsbD_or] at this
                     simp [this])
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem foldl_or_eq_zero_iff (acc : W32) (ws : L32) :
    ws.foldl (· ||| ·) acc = 0#32 ↔ acc = 0#32 ∧ words32Nat ws = 0 := by
  induction ws generalizing acc with
  | nil => simp [words32Nat]
  | cons w tl ih =>
    simp only [List.foldl_cons, ih, or_eq_zero_iff, words32Nat_cons]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, htl⟩
      exact ⟨rfl, by simp [htl]⟩
    · rintro ⟨rfl, hsum⟩
      have hw0 : w.toNat = 0 := by lia
      exact ⟨⟨rfl, BitVec.eq_of_toNat_eq hw0⟩, by lia⟩

private theorem add_carry_step (w c : W32) :
    let s := w + c
    let c' : W32 := if s.ult c then 1#32 else 0#32
    s.toNat + c'.toNat * 2 ^ 32 = w.toNat + c.toNat := by
  dsimp only
  rw [BitVec.toNat_add]
  by_cases h : w.toNat + c.toNat < 2 ^ 32
  · have hult : ((w + c).ult c) = false := by
      simp only [BitVec.ult, BitVec.toNat_add, Nat.mod_eq_of_lt h, decide_eq_false_iff_not]
      lia
    rw [hult]
    simp [Nat.mod_eq_of_lt h]
  · have := w.isLt
    have := c.isLt
    have hmod : (w.toNat + c.toNat) % 2 ^ 32 = w.toNat + c.toNat - 2 ^ 32 := by lia
    have hult : ((w + c).ult c) = true := by
      simp only [BitVec.ult, BitVec.toNat_add, hmod, decide_eq_true_eq]
      lia
    rw [hult]
    simp [hmod]
    lia

private theorem w32_shift_merge (lo hi : W32) (sh : Nat) (_hsh1 : 1 ≤ sh) (hsh31 : sh ≤ 31) :
    let w := (lo.ushiftRight sh) ||| (hi <<< (32 - sh))
    w.toNat * 2 ^ sh + lo.toNat % 2 ^ sh = lo.toNat + (hi.toNat % 2 ^ sh) * 2 ^ 32 := by
  dsimp only
  have h1 : (lo.ushiftRight sh).toNat = lo.toNat / 2 ^ sh := by
    rw [show lo.ushiftRight sh = lo >>> sh from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have h2 : (hi <<< (32 - sh)).toNat = (hi.toNat % 2 ^ sh) * 2 ^ (32 - sh) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hpow : 2 ^ 32 = 2 ^ sh * 2 ^ (32 - sh) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by lia)]
    rw [hpow, Nat.mul_mod_mul_right]
  have hloLt : lo.toNat / 2 ^ sh < 2 ^ (32 - sh) := by
    have hpow : 2 ^ 32 = 2 ^ (32 - sh) * 2 ^ sh := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by lia)]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact lo.isLt)
  have hor : ((lo.ushiftRight sh) ||| (hi <<< (32 - sh))).toNat =
      lo.toNat / 2 ^ sh + (hi.toNat % 2 ^ sh) * 2 ^ (32 - sh) := by
    rw [BitVec.toNat_or, h1, h2]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases hi32 : i < 32 - sh
    · have hmul : ((hi.toNat % 2 ^ sh) * 2 ^ (32 - sh)).testBit i = false := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp [show ¬ (32 - sh ≤ i) by lia]
      have hadd : (lo.toNat / 2 ^ sh + (hi.toNat % 2 ^ sh) * 2 ^ (32 - sh)).testBit i =
          (lo.toNat / 2 ^ sh).testBit i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hloLt]
        simp [hi32]
      rw [hmul, Bool.or_false, hadd]
    · have hlo0 : (lo.toNat / 2 ^ sh).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hloLt (Nat.pow_le_pow_right (by decide)
          (by lia)))
      have hadd : (lo.toNat / 2 ^ sh + (hi.toNat % 2 ^ sh) * 2 ^ (32 - sh)).testBit i =
          ((hi.toNat % 2 ^ sh) * 2 ^ (32 - sh)).testBit i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hloLt]
        have hlt : ¬ i < 32 - sh := hi32
        simp only [hlt, ↓reduceIte]
        symm
        rw [Nat.testBit_two_pow_mul]
        simp [show 32 - sh ≤ i by lia]
      rw [hlo0, Bool.false_or, hadd]
  rw [hor, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by lia)]
  have hdiv := Nat.div_add_mod lo.toNat (2 ^ sh)
  rw [Nat.mul_comm] at hdiv
  lia

private theorem wnaf_hw_pack (bitPos baseIdx absVal : Nat) (isNeg : Bool)
    (hbp : bitPos ≤ 256) (_habs : absVal < 32) (hbase : baseIdx + absVal / 2 < 32) :
    let a4 : W32 := (w32 bitPos <<< 7) ||| ((if isNeg then 1#32 else 0#32) <<< 5) |||
      ((w32 absVal).ushiftRight 1 + w32 baseIdx)
    a4.extractLsb' 0 16 = wnafRecHw baseIdx ⟨bitPos, isNeg, absVal⟩ := by
  dsimp only [wnafRecHw]
  apply BitVec.eq_of_toNat_eq
  have h1 : (w32 bitPos <<< 7).toNat = bitPos <<< 7 := by
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    lia
  have h2 : ((if isNeg then 1#32 else 0#32) <<< 5).toNat = if isNeg then 1 <<< 5 else 0 := by
    cases isNeg <;> decide
  have h3 : ((w32 absVal).ushiftRight 1 + w32 baseIdx).toNat = (absVal >>> 1) + baseIdx := by
    simp [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    lia
  have hlt16 : ((bitPos <<< 7) ||| (if isNeg then 1 <<< 5 else 0) |||
      ((absVal >>> 1) + baseIdx)) < 2 ^ 16 := by
    have ha : bitPos <<< 7 < 2 ^ 16 := by
      rw [Nat.shiftLeft_eq]
      lia
    have hb : (if isNeg then 1 <<< 5 else 0) < 2 ^ 16 := by cases isNeg <;> decide
    have hc : (absVal >>> 1) + baseIdx < 2 ^ 16 := by
      rw [Nat.shiftRight_eq_div_pow]
      lia
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow ha hb) hc
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_or, Nat.shiftRight_zero,
    h1, h2, h3, Nat.mod_eq_of_lt hlt16]

/-! ## 2. Compact Continuation Step Kit -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }

private def regNotIn (r : Reg) (rs : List Reg) : Bool := rs.all (· != r)

private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne' (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_ne_mem {c : CSt} {r r2 : Reg} {rs : List Reg} {v v' : W32} {sz : Nat}
    (hni : regNotIn r rs = true) (hm : rs.any (· == r2) = true)
    (h : getSReg c r = v') : getSReg (stepC c r2 v sz) r = v' := by
  unfold stepC
  have hne : r2 ≠ r := by
    intro heq
    subst heq
    induction rs with
    | nil => cases hm
    | cons a t ih =>
      simp only [List.any_cons, Bool.or_eq_true] at hm
      simp only [regNotIn, List.all_cons, Bool.and_eq_true] at hni
      rcases hm with ha | ht
      · rw [bne, ha] at hni
        cases hni.1
      · exact ih ht hni.2
  rw [getSReg_with_pc, getSReg_setSReg_ne c hne v, h]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private theorem pre_bin_skip {pc sz bop rd rs1 rs2 rest c im pops}
    (hrest : ∀ v, MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops := by
  have h := hrest (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2))
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_lw {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_sw {pc sz rs2 base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 1 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 1 rest (stepPc c sz) im' pops) :
    MegaBlockPre 1 ((pc, .sw rs2 base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    (getSReg c rs2))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private theorem pre_sh {pc sz rs2 base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackHalfAddr 1 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 1 rest (stepPc c sz) im' pops) :
    MegaBlockPre 1 ((pc, .sh rs2 base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (imemWriteHalf im (getSReg c base + ofs.toBitVec.setWidth 32)
    ((getSReg c rs2).setWidth 16))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem)
    (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im [] = (cF, imF, [], trF) ∧ commProj trF = [] ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) : EvBlk [] c im im P :=
  ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : evalMegaBinOp bop v1 v2 = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 h2 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_add {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_sub {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 - v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .sub rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_sltu {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : (if v1.ult v2 then 1#32 else 0#32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .sltu rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_or {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 ||| v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .or rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_and {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 &&& v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .and rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_sll {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : (v1 <<< (v2.toNat % 32)) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .sll rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_srl {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : v1.ushiftRight (v2.toNat % 32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .srl rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_imm {pc sz iop rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_addi {pc sz rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF P := ev_imm h1 hv hrest
private theorem ev_andi {pc sz rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : (v1 &&& imm.toBitVec.setWidth 32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm .andi rd rs1 imm, sz) :: rest) c im imF P := ev_imm h1 hv hrest
private theorem ev_srli {pc sz rd rs1 imm rest c im imF P v1} {n : Nat}
    (h1 : getSReg c rs1 = v1) (hn : imm.toBitVec.toNat = n)
    (hrest : EvBlk rest (stepC c rd (v1.ushiftRight n) sz) im imF P) :
    EvBlk ((pc, .imm .srli rd rs1 imm, sz) :: rest) c im imF P :=
  ev_imm h1 (by change v1.ushiftRight imm.toBitVec.toNat = _; rw [hn]) hrest
private theorem ev_slli {pc sz rd rs1 imm rest c im imF P v1} {n : Nat}
    (h1 : getSReg c rs1 = v1) (hn : imm.toBitVec.toNat = n)
    (hrest : EvBlk rest (stepC c rd (v1 <<< n) sz) im imF P) :
    EvBlk ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im imF P :=
  ev_imm h1 (by change v1 <<< imm.toBitVec.toNat = _; rw [hn]) hrest
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32) (hv : getSReg c rs2 = v)
    (hrest : EvBlk rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ _ []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_sh {pc sz rs2 base ofs ofs32 rest c im imF P bv v} {hw : BitVec 16}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : getSReg c rs2 = v) (h16 : v.setWidth 16 = hw)
    (hrest : EvBlk rest (stepPc c sz) (imemWriteHalf im (bv + ofs32) hw) imF P) :
    EvBlk ((pc, .sh rs2 base ofs, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv h16
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ _ []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem run_blk {n pc : Nat} {pc' : W32} {ops : List (Nat × MegaMiniOp × Nat)}
    (hcert : decodeMegaBlock 1 pc n = some ops) {c0 : CSt} {im0 imF : Imem} {P : CSt → Prop}
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hpre : MegaBlockPre 1 ops c0 im0 [])
    (hpc' : w32 pc + w32 (blockBytes ops) = pc') (hev : EvBlk ops c0 im0 imF P) :
    ∃ cF trF, commProj trF = [] ∧
      CoreIoExec 1 trF (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cF.pc = pc' ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 1 n pc ops hcert c0 im0 [] hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c0 im0 []
  have htrF := (evalMegaBlock_trapped ops c0 im0 []).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c0 im0 []).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  dsimp only at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF.trans hpc', htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 : IoTr} {P : CSt → Imem → Prop} {c1 c2 : CSt} {im1 im2 : Imem}
    (h1 : CoreIoExec 1 tr1 P (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded 1 im))
    (h2 : CoreIoExec 1 tr2 (fun c im => c = c1 ∧ im = im1)
      (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 1 im)) :
    CoreIoExec 1 (tr1 ++ tr2) P (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded 1 im) :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne' _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

local macro "sframe" h:ident : tactic =>
  `(tactic| (repeat first
    | apply (gr_pc _ _ _).trans
    | apply gr_ne_mem $h rfl) <;> rfl)

/-! ## 3. Certified Code Blocks & 3 Inner Loops of `c1_wnaf_enc` -/

private noncomputable def wnafProOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x54c, .sw .x1 .x2 548, 4), (0x550, .bin .add .x8 .x0 .x10, 2),
   (0x552, .bin .add .x9 .x0 .x12, 2), (0x554, .bin .add .x3 .x0 .x13, 2),
   (0x556, .imm .addi .x10 .x2 64, 2)]
private noncomputable def wnafPostCopyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x55a, .sw .x0 .x2 96, 2), (0x55c, .imm .addi .x4 .x0 0, 2),
   (0x55e, .imm .addi .x7 .x0 0, 2)]
private noncomputable def wnafZeroInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x560, .imm .addi .x10 .x2 64, 2), (0x562, .imm .addi .x13 .x0 0, 2),
   (0x564, .imm .addi .x14 .x0 9, 2)]
private noncomputable def wnafZeroBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x566, .lw .x15 .x10 0, 2), (0x568, .bin .or .x13 .x13 .x15, 2),
   (0x56a, .imm .addi .x10 .x10 4, 2), (0x56c, .imm .addi .x14 .x14 (-1), 2)]
private noncomputable def wnafParityOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x572, .lw .x13 .x2 64, 2), (0x574, .imm .andi .x14 .x13 1, 4)]
private noncomputable def wnafOddPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x57e, .imm .addi .x14 .x0 1, 2), (0x580, .bin .sll .x15 .x14 .x9, 4),
   (0x584, .imm .addi .x14 .x15 (-1), 4), (0x588, .bin .and .x13 .x13 .x14, 2),
   (0x58a, .imm .srli .x14 .x15 1, 4)]
private noncomputable def wnafAddInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x592, .bin .sub .x13 .x15 .x13, 4), (0x596, .imm .addi .x5 .x0 1, 2),
   (0x598, .imm .addi .x10 .x2 64, 2), (0x59a, .bin .add .x6 .x0 .x13, 2),
   (0x59c, .imm .addi .x14 .x0 9, 2)]
private noncomputable def wnafAddBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x59e, .lw .x15 .x10 0, 2), (0x5a0, .bin .add .x15 .x15 .x6, 2),
   (0x5a2, .bin .sltu .x6 .x15 .x6, 4), (0x5a6, .sw .x15 .x10 0, 2),
   (0x5a8, .imm .addi .x10 .x10 4, 2), (0x5aa, .imm .addi .x14 .x14 (-1), 2)]
private noncomputable def wnafPosOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5b0, .lw .x15 .x2 64, 2), (0x5b2, .bin .sub .x15 .x15 .x13, 2),
   (0x5b4, .sw .x15 .x2 64, 2), (0x5b6, .imm .addi .x5 .x0 0, 2)]
private noncomputable def wnafEmitAOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5b8, .imm .slli .x14 .x4 7, 4), (0x5bc, .imm .slli .x5 .x5 5, 2),
   (0x5be, .imm .srli .x13 .x13 1, 2), (0x5c0, .bin .add .x13 .x13 .x3, 2),
   (0x5c2, .bin .or .x14 .x14 .x5, 4), (0x5c6, .bin .or .x14 .x14 .x13, 2)]
private noncomputable def wnafEmitBOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5c8, .sh .x14 .x8 0, 4), (0x5cc, .imm .addi .x8 .x8 2, 2),
   (0x5ce, .imm .addi .x7 .x7 1, 2), (0x5d0, .bin .add .x14 .x0 .x9, 2)]
private noncomputable def wnafShInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5d2, .bin .add .x4 .x4 .x14, 2), (0x5d4, .imm .addi .x15 .x0 32, 4),
   (0x5d8, .bin .sub .x15 .x15 .x14, 2), (0x5da, .imm .addi .x10 .x2 64, 2),
   (0x5dc, .imm .addi .x5 .x0 8, 2)]
private noncomputable def wnafShBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5de, .lw .x11 .x10 0, 2), (0x5e0, .lw .x12 .x10 4, 2),
   (0x5e2, .bin .srl .x11 .x11 .x14, 4), (0x5e6, .bin .sll .x12 .x12 .x15, 4),
   (0x5ea, .bin .or .x11 .x11 .x12, 2), (0x5ec, .sw .x11 .x10 0, 2),
   (0x5ee, .imm .addi .x10 .x10 4, 2), (0x5f0, .imm .addi .x5 .x5 (-1), 2)]
private noncomputable def wnafShTailOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5f6, .lw .x11 .x2 96, 2), (0x5f8, .bin .srl .x11 .x11 .x14, 4),
   (0x5fc, .sw .x11 .x2 96, 2)]
private noncomputable def wnafEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x600, .bin .add .x10 .x0 .x7, 2), (0x602, .lw .x1 .x2 548, 4)]
private theorem cert_wnafPro : decodeMegaBlock 1 0x54c 5 = some wnafProOps := by decide
private theorem cert_wnafCopyJ : checkJalAt 1 0x558 .x1 (0x4b8 - 0x558) 2 = true := by decide
private theorem cert_wnafPostCopy : decodeMegaBlock 1 0x55a 3 = some wnafPostCopyOps := by decide
private theorem cert_wnafZeroInit : decodeMegaBlock 1 0x560 3 = some wnafZeroInitOps := by decide
private theorem cert_wnafZeroBody : decodeMegaBlock 1 0x566 4 = some wnafZeroBodyOps := by decide
private theorem cert_wnafZeroBr : checkBranchAt 1 0x56e 1 .x14 .x0 (-8) 2 = true := by decide
private theorem cert_wnafExitBr : checkBranchAt 1 0x570 0 .x13 .x0 144 2 = true := by decide
private theorem cert_wnafParity : decodeMegaBlock 1 0x572 2 = some wnafParityOps := by decide
private theorem cert_wnafOddBr : checkBranchAt 1 0x578 1 .x14 .x0 6 2 = true := by decide
private theorem cert_wnafEvenSet :
    decodeMegaBlock 1 0x57a 1 = some [(0x57a, .imm .addi .x14 .x0 1, 2)] := by decide
private theorem cert_wnafEvenJ : checkJalAt 1 0x57c .x0 86 2 = true := by decide
private theorem cert_wnafOddPre : decodeMegaBlock 1 0x57e 5 = some wnafOddPreOps := by decide
private theorem cert_wnafPosBr : checkBranchAt 1 0x58e 4 .x13 .x14 34 4 = true := by decide
private theorem cert_wnafAddInit : decodeMegaBlock 1 0x592 5 = some wnafAddInitOps := by decide
private theorem cert_wnafAddBody : decodeMegaBlock 1 0x59e 6 = some wnafAddBodyOps := by decide
private theorem cert_wnafAddBr : checkBranchAt 1 0x5ac 1 .x14 .x0 (-14) 2 = true := by decide
private theorem cert_wnafAddJ : checkJalAt 1 0x5ae .x0 10 2 = true := by decide
private theorem cert_wnafPos : decodeMegaBlock 1 0x5b0 4 = some wnafPosOps := by decide
private theorem cert_wnafEmitA : decodeMegaBlock 1 0x5b8 6 = some wnafEmitAOps := by decide
private theorem cert_wnafEmitB : decodeMegaBlock 1 0x5c8 4 = some wnafEmitBOps := by decide
private theorem cert_wnafShInit : decodeMegaBlock 1 0x5d2 5 = some wnafShInitOps := by decide
private theorem cert_wnafShBody : decodeMegaBlock 1 0x5de 8 = some wnafShBodyOps := by decide
private theorem cert_wnafShBr : checkBranchAt 1 0x5f2 1 .x5 .x0 (-20) 4 = true := by decide
private theorem cert_wnafShTail : decodeMegaBlock 1 0x5f6 3 = some wnafShTailOps := by decide
private theorem cert_wnafLoopJ : checkJalAt 1 0x5fe .x0 (-158) 2 = true := by decide
private theorem cert_wnafEpi : decodeMegaBlock 1 0x600 2 = some wnafEpiOps := by decide
private theorem cert_wnafRet : checkJalrAt 1 0x606 .x1 = true := by decide

private theorem w32_add_neg1 (m : Nat) :
    w32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 m := by
  have h : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

private theorem wnaf_zero_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (c0 : CSt) (im0 : Imem) (ptr acc : W32) (ws : L32) (hwsL : ws.length = k)
    (hptr4 : ptr.toNat % 4 = 0) (hptrHi : ptr.toNat + 4 * k ≤ 0x1000)
    (hrd : readWords im0 ptr k = ws)
    (hpc : c0.pc = 0x566#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (h10 : getSReg c0 .x10 = ptr) (h13 : getSReg c0 .x13 = acc) (h14 : getSReg c0 .x14 = w32 k) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x570#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = ws.foldl (· ||| ·) acc ∧
      ∀ r, regNotIn r [.x10, .x13, .x14, .x15] = true → getSReg c1 r = getSReg c0 r := by
  induction k generalizing c0 ptr acc ws with
  | zero => lia
  | succ m ih =>
    rcases ws with _ | ⟨w, tl⟩
    · simp at hwsL
    have hsp := readWords_cons im0 ptr m (by lia)
    rw [hrd] at hsp
    injection hsp with hwEq htlRd
    obtain ⟨cB, trB, hcmB, hblkB, hpcB, hntB, hnpB, h10B, h13B, h14B, hfrB⟩ :=
      run_blk (P := fun s => getSReg s .x10 = ptr + 4#32 ∧ getSReg s .x13 = acc ||| w ∧
          getSReg s .x14 = w32 m ∧
          ∀ r, regNotIn r [.x10, .x13, .x14, .x15] = true → getSReg s r = getSReg c0 r)
        (imF := im0) (pc' := 0x56e#32) cert_wnafZeroBody hpc hnt hnp hld
        (pre_lw h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ⟨by lia, hptr4⟩) fun _ =>
          ⟨trivial, trivial, trivial, trivial⟩)
        (by decide) (by
          dsimp only [wnafZeroBodyOps]
          apply ev_lw (v := w) h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hwEq.symm)
          apply ev_or (by sreg) (by sreg)
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (w32_add_neg1 m)
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
    have hbr := coreIoExec_branch_tgt 1 0x56e 1 .x14 .x0 (-8) 2 0x566#32 0x570#32
      cert_wnafZeroBr (by decide) (by decide) (by decide) cB im0 hpcB hntB hnpB hld
    cases m with
    | zero =>
      cases tl with
      | cons _ _ => simp at hwsL
      | nil =>
        have hc0 : branchCond 1 (getSReg cB .x14) (getSReg cB .x0) = false := by
          rw [h14B, gr_x0]
          rfl
        have hbr' : CoreIoExec 1 [(0x56e#32, .pure)] (fun c im => c = cB ∧ im = im0)
            (fun c im => c = { cB with pc := 0x570#32 } ∧ im = im0 ∧
              c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
          simpa [hc0] using hbr
        refine ⟨_, { cB with pc := 0x570#32 }, by rw [commProj_append, hcmB]; rfl,
          ct hblkB hbr', rfl, hntB, hnpB, by rw [getSReg_with_pc, h13B]; rfl,
          fun r hr => (getSReg_with_pc ..).trans (hfrB r hr)⟩
    | succ m' =>
      have hc1 : branchCond 1 (getSReg cB .x14) (getSReg cB .x0) = true := by
        rw [h14B, gr_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat] at this
          lia
        simpa [branchCond] using hne
      let cN := { cB with pc := 0x566#32 }
      have hbr' : CoreIoExec 1 [(0x56e#32, .pure)] (fun c im => c = cB ∧ im = im0)
          (fun c im => c = cN ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc1, cN] using hbr
      have hp4N : (ptr + 4#32).toNat = ptr.toNat + 4 := w32_add_nat_eq ptr 4 (by lia)
      obtain ⟨trT, cEnd, hcmT, hexT, hpcE, hntE, hnpE, h13E, hfrE⟩ :=
        ih (by lia) (by lia) cN (ptr + 4#32) (acc ||| w) tl (by simpa using hwsL)
          (by lia) (by lia) htlRd.symm rfl hntB hnpB
          (by rw [getSReg_with_pc]; exact h10B) (by rw [getSReg_with_pc]; exact h13B)
          (by rw [getSReg_with_pc]; exact h14B)
      refine ⟨_, cEnd, by rw [commProj_append, commProj_append, hcmB, hcmT]; rfl,
        ct (ct hblkB hbr') hexT, hpcE, hntE, hnpE, h13E,
        fun r hr => (hfrE r hr).trans ((getSReg_with_pc ..).trans (hfrB r hr))⟩

private theorem wnaf_check_zero_exec (c0 : CSt) (im0 : Imem) (ws9 : L32)
    (hwsL : ws9.length = 9) (hrd : readWords im0 (c1Slot 2) 9 = ws9)
    (hpc : c0.pc = 0x560#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = (if words32Nat ws9 = 0 then 0x600#32 else 0x572#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ r, regNotIn r [.x10, .x13, .x14, .x15] = true → getSReg c1 r = getSReg c0 r := by
  obtain ⟨cZI, trZI, hcmZI, hblkZI, hpcZI, hntZI, hnpZI, h10ZI, h13ZI, h14ZI, hfrZI⟩ :=
    run_blk (P := fun s => getSReg s .x10 = c1Slot 2 ∧ getSReg s .x13 = 0#32 ∧
        getSReg s .x14 = w32 9 ∧
        ∀ r, regNotIn r [.x10, .x13, .x14, .x15] = true → getSReg s r = getSReg c0 r)
      (imF := im0) (pc' := 0x566#32) cert_wnafZeroInit hpc hnt hnp hld
      ⟨trivial, trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [wnafZeroInitOps]
        apply ev_addi (v := c1Slot 2) hsp (by decide)
        apply ev_addi (v := 0#32) (gr_x0 _) (by decide)
        apply ev_addi (v := w32 9) (gr_x0 _) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, h13Z, hfrZ⟩ :=
    wnaf_zero_loop_exec 9 (by decide) (by decide) cZI im0 (c1Slot 2) 0#32 ws9 hwsL
      (by decide) (by decide) hrd hpcZI hntZI hnpZI hld h10ZI h13ZI h14ZI
  have hbrExit := coreIoExec_branch_tgt 1 0x570 0 .x13 .x0 144 2 0x600#32 0x572#32
    cert_wnafExitBr (by decide) (by decide) (by decide) cZ im0 hpcZ hntZ hnpZ hld
  have hcond : branchCond 0 (getSReg cZ .x13) (getSReg cZ .x0) = decide (words32Nat ws9 = 0) := by
    rw [h13Z, gr_x0]
    by_cases h0 : words32Nat ws9 = 0
    · rw [decide_eq_true h0, (foldl_or_eq_zero_iff 0#32 ws9).mpr ⟨rfl, h0⟩]
      rfl
    · have hne : ws9.foldl (· ||| ·) 0#32 ≠ 0#32 := fun heq =>
        h0 ((foldl_or_eq_zero_iff 0#32 ws9).mp heq).2
      simp [branchCond, hne, h0]
  let npc := if branchCond 0 (getSReg cZ .x13) (getSReg cZ .x0) then 0x600#32 else 0x572#32
  refine ⟨_, { cZ with pc := npc }, by rw [commProj_append, commProj_append, hcmZI, hcmZ]; rfl,
    ct (ct hblkZI hexZ) hbrExit,
    by dsimp only [npc]; rw [hcond]; by_cases h : words32Nat ws9 = 0 <;> simp [h],
    hntZ, hnpZ, fun r hr => (getSReg_with_pc ..).trans ((hfrZ r hr).trans (hfrZI r hr))⟩

private theorem wnaf_add_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (c0 : CSt) (im0 : Imem) (ptr carry : W32) (ws : L32) (hwsL : ws.length = k)
    (hptrLo : megaImageBytes 1 ≤ ptr.toNat) (hptr4 : ptr.toNat % 4 = 0)
    (hptrHi : ptr.toNat + 4 * k ≤ 0x1000) (hrd : readWords im0 ptr k = ws)
    (hpc : c0.pc = 0x59e#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (h10 : getSReg c0 .x10 = ptr) (h6 : getSReg c0 .x6 = carry) (h14 : getSReg c0 .x14 = w32 k) :
    ∃ tr c1 im1 ws1, ∃ cOut : W32,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x5ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      ws1.length = k ∧ readWords im1 ptr k = ws1 ∧
      imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + k) ∧
      words32Nat ws1 + cOut.toNat * 2 ^ (32 * k) = words32Nat ws + carry.toNat ∧
      ∀ r, regNotIn r [.x6, .x10, .x14, .x15] = true → getSReg c1 r = getSReg c0 r := by
  induction k generalizing c0 im0 ptr carry ws with
  | zero => lia
  | succ m ih =>
    rcases ws with _ | ⟨w, tl⟩
    · simp at hwsL
    have hstk : isMegaStackWordAddr 1 ptr := ⟨hptrLo, by lia, hptr4⟩
    have hsp := readWords_cons im0 ptr m (by lia)
    rw [hrd] at hsp
    injection hsp with hwEq htlRd
    let w' := w + carry
    let c' : W32 := if w'.ult carry then 1#32 else 0#32
    let imB := im0.writeWord (ptr.extractLsb' 2 10) w'
    obtain ⟨cB, trB, hcmB, hblkB, hpcB, hntB, hnpB, h6B, h10B, h14B, hfrB⟩ :=
      run_blk (P := fun s => getSReg s .x6 = c' ∧ getSReg s .x10 = ptr + 4#32 ∧
          getSReg s .x14 = w32 m ∧
          ∀ r, regNotIn r [.x6, .x10, .x14, .x15] = true → getSReg s r = getSReg c0 r)
        (imF := imB) (pc' := 0x5ac#32) cert_wnafAddBody hpc hnt hnp hld
        (pre_lw h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact isMegaStackWordAddr_local hstk)
          fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
          pre_sw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hstk) fun _ =>
          ⟨trivial, trivial, trivial⟩)
        (by decide) (by
          dsimp only [wnafAddBodyOps]
          apply ev_lw (v := w) h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hwEq.symm)
          apply ev_add (by sreg) (by sreg)
          apply ev_sltu (by sreg) (by sreg)
          apply ev_sw (by sreg) (i64w 0 0#32) (by sreg)
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (w32_add_neg1 m)
          rw [BitVec.add_zero]
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
    have hldB : MegaImemLoaded 1 imB := megaImemLoaded_writeWord_stack hld hstk
    have hagB : imemAgreeOutside im0 imB (ptr.toNat / 4) (ptr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hbr := coreIoExec_branch_tgt 1 0x5ac 1 .x14 .x0 (-14) 2 0x59e#32 0x5ae#32
      cert_wnafAddBr (by decide) (by decide) (by decide) cB imB hpcB hntB hnpB hldB
    have hstepA := add_carry_step w carry
    cases m with
    | zero =>
      cases tl with
      | cons _ _ => simp at hwsL
      | nil =>
        have hc0 : branchCond 1 (getSReg cB .x14) (getSReg cB .x0) = false := by
          rw [h14B, gr_x0]
          rfl
        have hbr' : CoreIoExec 1 [(0x5ac#32, .pure)] (fun c im => c = cB ∧ im = imB)
            (fun c im => c = { cB with pc := 0x5ae#32 } ∧ im = imB ∧
              c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
          simpa [hc0] using hbr
        refine ⟨_, { cB with pc := 0x5ae#32 }, imB, [w'], c',
          by
            rw [commProj_append, hcmB]
            rfl, ct hblkB hbr', rfl, hntB, hnpB, hldB, rfl, ?_, hagB,
          ?_, fun r hr => (getSReg_with_pc ..).trans (hfrB r hr)⟩
        · rw [readWords_cons imB ptr 0 (by lia)]
          simp [readWords, imB, WordMem.readWord_writeWord_same]
        · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
          exact hstepA
    | succ m' =>
      have hc1 : branchCond 1 (getSReg cB .x14) (getSReg cB .x0) = true := by
        rw [h14B, gr_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat] at this
          lia
        simpa [branchCond] using hne
      let cN := { cB with pc := 0x59e#32 }
      have hbr' : CoreIoExec 1 [(0x5ac#32, .pure)] (fun c im => c = cB ∧ im = imB)
          (fun c im => c = cN ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc1, cN] using hbr
      have hp4N : (ptr + 4#32).toNat = ptr.toNat + 4 := w32_add_nat_eq ptr 4 (by lia)
      have htlRdB : readWords imB (ptr + 4#32) (m' + 1) = tl := by
        rw [htlRd]
        exact readWords_eq_of_agreeOutside hagB (by rw [hp4N]; lia) (by rw [hp4N]; lia)
          (Or.inr (by rw [hp4N]; lia))
      obtain ⟨trT, cEnd, imEnd, wsT, cOut, hcmT, hexT, hpcE, hntE, hnpE, hldE, hwsTL, hrdT,
          hagT, hmathT, hfrE⟩ :=
        ih (by lia) (by lia) cN imB (ptr + 4#32) c' tl (by simpa using hwsL)
          (by lia) (by lia) (by lia) htlRdB rfl hntB hnpB hldB
          (by rw [getSReg_with_pc]; exact h10B) (by rw [getSReg_with_pc]; exact h6B)
          (by rw [getSReg_with_pc]; exact h14B)
      have hagAll : imemAgreeOutside im0 imEnd (ptr.toNat / 4) (ptr.toNat / 4 + (m' + 2)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hagB (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hagT (by lia) (by lia))
      have hrdAll : readWords imEnd ptr (m' + 2) = w' :: wsT := by
        rw [readWords_cons imEnd ptr (m' + 1) (by lia), hrdT,
          hagT _ (Or.inl (by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hp4N]
            lia))]
        simp [imB, WordMem.readWord_writeWord_same]
      refine ⟨_, cEnd, imEnd, w' :: wsT, cOut,
        by
          rw [commProj_append, commProj_append, hcmB, hcmT]
          rfl,
        ct (ct hblkB hbr') hexT, hpcE, hntE, hnpE, hldE, by simp [hwsTL], hrdAll, hagAll, ?_,
        fun r hr => (hfrE r hr).trans ((getSReg_with_pc ..).trans (hfrB r hr))⟩
      rw [words32Nat_cons, words32Nat_cons,
        show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by lia, Nat.pow_add]
      have hmul := congrArg (2 ^ 32 * ·) hmathT
      rw [Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32)] at hmul
      have hassoc : cOut.toNat * (2 ^ 32 * 2 ^ (32 * (m' + 1))) =
          2 ^ 32 * (cOut.toNat * 2 ^ (32 * (m' + 1))) := Nat.mul_left_comm ..
      have hcarry : 2 ^ 32 * c'.toNat = c'.toNat * 2 ^ 32 := Nat.mul_comm ..
      rw [hassoc, Nat.add_assoc (w'.toNat), hmul, hcarry]
      dsimp only [w', c'] at hstepA ⊢
      lia

private theorem wnaf_sh_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (sh : Nat)
    (hsh1 : 1 ≤ sh) (hsh31 : sh ≤ 31)
    (c0 : CSt) (im0 : Imem) (ptr : W32) (ws : L32) (wNext : W32) (hwsL : ws.length = k)
    (hptrLo : megaImageBytes 1 ≤ ptr.toNat) (hptr4 : ptr.toNat % 4 = 0)
    (hptrHi : ptr.toNat + 4 * (k + 1) ≤ 0x1000)
    (hrd : readWords im0 ptr (k + 1) = ws ++ [wNext])
    (hpc : c0.pc = 0x5de#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (h5 : getSReg c0 .x5 = w32 k) (h10 : getSReg c0 .x10 = ptr)
    (h14 : getSReg c0 .x14 = w32 sh) (h15 : getSReg c0 .x15 = w32 (32 - sh)) :
    ∃ tr c1 im1 ws1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x5f6#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      ws1.length = k ∧ readWords im1 ptr k = ws1 ∧
      imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + k) ∧
      words32Nat ws1 * 2 ^ sh + (words32Nat ws) % 2 ^ sh =
        words32Nat ws + (wNext.toNat % 2 ^ sh) * 2 ^ (32 * k) ∧
      ∀ r, regNotIn r [.x5, .x10, .x11, .x12] = true → getSReg c1 r = getSReg c0 r := by
  induction k generalizing c0 im0 ptr ws with
  | zero => lia
  | succ m ih =>
    rcases ws with _ | ⟨w, tl⟩
    · simp at hwsL
    have hstk : isMegaStackWordAddr 1 ptr := ⟨hptrLo, by lia, hptr4⟩
    have hloc4 : isLocalWordAddr (ptr + 4#32) := addr_off_local ptr 4 (by lia) hptr4 (by decide)
    have hsp1 := readWords_cons im0 ptr (m + 1) (by lia)
    rw [hrd] at hsp1
    simp only [List.cons_append] at hsp1
    injection hsp1 with hw0Eq htlAll
    have hsp2 := readWords_cons im0 (ptr + 4#32) m (by rw [w32_add_nat_eq ptr 4 (by lia)]; lia)
    rw [← htlAll] at hsp2
    let w1 : W32 := match tl with | [] => wNext | u :: _ => u
    have hw1Eq : im0.readWord ((ptr + 4#32).extractLsb' 2 10) = w1 := by
      cases tl with
      | nil =>
        simp only [List.nil_append] at hsp2
        injection hsp2 with h _
        exact h.symm
      | cons u _ =>
        simp only [List.cons_append] at hsp2
        injection hsp2 with h _
        exact h.symm
    let w' : W32 := (w.ushiftRight sh) ||| (w1 <<< (32 - sh))
    let imB := im0.writeWord (ptr.extractLsb' 2 10) w'
    have hshMod : (w32 sh).toNat % 32 = sh := by
      simp [BitVec.toNat_ofNat]
      lia
    have h32mMod : (w32 (32 - sh)).toNat % 32 = 32 - sh := by
      simp [BitVec.toNat_ofNat]
      lia
    obtain ⟨cB, trB, hcmB, hblkB, hpcB, hntB, hnpB, h5B, h10B, hfrB⟩ :=
      run_blk (P := fun s => getSReg s .x5 = w32 m ∧ getSReg s .x10 = ptr + 4#32 ∧
          ∀ r, regNotIn r [.x5, .x10, .x11, .x12] = true → getSReg s r = getSReg c0 r)
        (imF := imB) (pc' := 0x5f2#32) cert_wnafShBody hpc hnt hnp hld
        (pre_lw h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact isMegaStackWordAddr_local hstk)
          fun _ => pre_lw (by sreg) (i64w 4 4#32) hloc4 fun _ =>
          pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
          pre_sw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hstk) fun _ =>
          ⟨trivial, trivial, trivial⟩)
        (by decide) (by
          dsimp only [wnafShBodyOps]
          apply ev_lw (v := w) h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hw0Eq.symm)
          apply ev_lw (v := w1) (by sreg) (i64w 4 4#32) hw1Eq
          apply ev_srl (v := w.ushiftRight sh) (by sreg) (by sreg) (by rw [hshMod])
          apply ev_sll (v := w1 <<< (32 - sh)) (by sreg) (by sreg) (by rw [h32mMod])
          apply ev_or (by sreg) (by sreg)
          apply ev_sw (by sreg) (i64w 0 0#32) (by sreg)
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (w32_add_neg1 m)
          rw [BitVec.add_zero]
          apply ev_done
          exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
    have hldB : MegaImemLoaded 1 imB := megaImemLoaded_writeWord_stack hld hstk
    have hagB : imemAgreeOutside im0 imB (ptr.toNat / 4) (ptr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hbr := coreIoExec_branch_tgt 1 0x5f2 1 .x5 .x0 (-20) 4 0x5de#32 0x5f6#32
      cert_wnafShBr (by decide) (by decide) (by decide) cB imB hpcB hntB hnpB hldB
    have hmg := w32_shift_merge w w1 sh hsh1 hsh31
    dsimp only at hmg
    cases m with
    | zero =>
      cases tl with
      | cons _ _ => simp at hwsL
      | nil =>
        have hc0 : branchCond 1 (getSReg cB .x5) (getSReg cB .x0) = false := by
          rw [h5B, gr_x0]
          rfl
        have hbr' : CoreIoExec 1 [(0x5f2#32, .pure)] (fun c im => c = cB ∧ im = imB)
            (fun c im => c = { cB with pc := 0x5f6#32 } ∧ im = imB ∧
              c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
          simpa [hc0] using hbr
        refine ⟨_, { cB with pc := 0x5f6#32 }, imB, [w'],
          by
            rw [commProj_append, hcmB]
            rfl, ct hblkB hbr', rfl, hntB, hnpB, hldB, rfl, ?_, hagB,
          ?_, fun r hr => (getSReg_with_pc ..).trans (hfrB r hr)⟩
        · rw [readWords_cons imB ptr 0 (by lia)]
          simp [readWords, imB, WordMem.readWord_writeWord_same]
        · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
          exact hmg
    | succ m' =>
      cases tl with
      | nil => simp at hwsL
      | cons u tl' =>
        have hc1 : branchCond 1 (getSReg cB .x5) (getSReg cB .x0) = true := by
          rw [h5B, gr_x0]
          have hne : w32 (m' + 1) ≠ 0#32 := by
            intro heq
            have := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat] at this
            lia
          simpa [branchCond] using hne
        let cN := { cB with pc := 0x5de#32 }
        have hbr' : CoreIoExec 1 [(0x5f2#32, .pure)] (fun c im => c = cB ∧ im = imB)
            (fun c im => c = cN ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 1 im) := by simpa [hc1, cN] using hbr
        have hp4N : (ptr + 4#32).toNat = ptr.toNat + 4 := w32_add_nat_eq ptr 4 (by lia)
        have htlRdB : readWords imB (ptr + 4#32) (m' + 2) = (u :: tl') ++ [wNext] := by
          rw [← htlAll.symm]
          exact readWords_eq_of_agreeOutside hagB (by rw [hp4N]; lia) (by rw [hp4N]; lia)
            (Or.inr (by rw [hp4N]; lia))
        obtain ⟨trT, cEnd, imEnd, wsT, hcmT, hexT, hpcE, hntE, hnpE, hldE, hwsTL, hrdT,
            hagT, hmathT, hfrE⟩ :=
          ih (by lia) (by lia) cN imB (ptr + 4#32) (u :: tl') (by simpa using hwsL)
            (by lia) (by lia) (by lia) htlRdB rfl hntB hnpB hldB
            (by rw [getSReg_with_pc]; exact h5B) (by rw [getSReg_with_pc]; exact h10B)
            (by rw [getSReg_with_pc, hfrB .x14 rfl]; exact h14)
            (by rw [getSReg_with_pc, hfrB .x15 rfl]; exact h15)
        have hagAll : imemAgreeOutside im0 imEnd (ptr.toNat / 4) (ptr.toNat / 4 + (m' + 2)) :=
          imemAgreeOutside_trans
            (imemAgreeOutside_mono hagB (Nat.le_refl _) (by lia))
            (imemAgreeOutside_mono hagT (by lia) (by lia))
        have hrdAll : readWords imEnd ptr (m' + 2) = w' :: wsT := by
          rw [readWords_cons imEnd ptr (m' + 1) (by lia), hrdT,
            hagT _ (Or.inl (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hp4N]
              lia))]
          simp [imB, WordMem.readWord_writeWord_same]
        have hmod32 : ∀ (a b : Nat), (a + 2 ^ 32 * b) % 2 ^ sh = a % 2 ^ sh := fun a b => by
          have hpow : 2 ^ 32 = 2 ^ (32 - sh) * 2 ^ sh := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by lia)]
          rw [hpow, Nat.mul_right_comm, Nat.add_mul_mod_self_right]
        refine ⟨_, cEnd, imEnd, w' :: wsT,
          by
            rw [commProj_append, commProj_append, hcmB, hcmT]
            rfl,
          ct (ct hblkB hbr') hexT, hpcE, hntE, hnpE, hldE, by simp [hwsTL], hrdAll, hagAll, ?_,
          fun r hr => (hfrE r hr).trans ((getSReg_with_pc ..).trans (hfrB r hr))⟩
        rw [words32Nat_cons, words32Nat_cons, hmod32,
          show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by lia, Nat.pow_add]
        rw [show words32Nat (u :: tl') % 2 ^ sh = u.toNat % 2 ^ sh by
          rw [words32Nat_cons, hmod32]] at hmathT
        have hmul := congrArg (· * 2 ^ 32) hmathT
        have h1 : (w'.toNat + 2 ^ 32 * words32Nat wsT) * 2 ^ sh =
            w'.toNat * 2 ^ sh + words32Nat wsT * 2 ^ sh * 2 ^ 32 := by
          rw [Nat.add_mul, Nat.mul_comm (2 ^ 32), Nat.mul_right_comm]
        have h2 : (wNext.toNat % 2 ^ sh) * (2 ^ 32 * 2 ^ (32 * (m' + 1))) =
            (wNext.toNat % 2 ^ sh) * 2 ^ (32 * (m' + 1)) * 2 ^ 32 := by
          rw [Nat.mul_comm (2 ^ 32), ← Nat.mul_assoc]
        have h3 : (2 ^ 32 * words32Nat (u :: tl')) = words32Nat (u :: tl') * 2 ^ 32 :=
          Nat.mul_comm ..
        have hmg' : w'.toNat * 2 ^ sh + w.toNat % 2 ^ sh = w.toNat + u.toNat % 2 ^ sh * 2 ^ 32 :=
          hmg
        rw [Nat.add_mul, Nat.add_mul] at hmul
        rw [h1, h2, h3]
        lia

/-! ## 4. Main `c1_wnaf_enc` Loop & Entrypoint Theorem (`0x054c` → `0x0606`) -/

private theorem wnaf_shift9_exec (sh : Nat) (hsh1 : 1 ≤ sh) (hsh31 : sh ≤ 31)
    (c0 : CSt) (im0 : Imem) (ws9 : L32) (bitPos : Nat) (hwsL : ws9.length = 9)
    (hrd : readWords im0 (c1Slot 2) 9 = ws9)
    (hpc : c0.pc = 0x5d2#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (h4 : getSReg c0 .x4 = w32 bitPos) (h14 : getSReg c0 .x14 = w32 sh) :
    ∃ tr c1 im1 ws9',
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x560#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      ws9'.length = 9 ∧ readWords im1 (c1Slot 2) 9 = ws9' ∧
      words32Nat ws9' = words32Nat ws9 / 2 ^ sh ∧
      imemAgreeOutside im0 im1 896 905 ∧
      getSReg c1 .x4 = w32 (bitPos + sh) ∧
      ∀ r, regNotIn r [.x4, .x5, .x10, .x11, .x12, .x15] = true →
        getSReg c1 r = getSReg c0 r := by
  have hadd : w32 bitPos + w32 sh = w32 (bitPos + sh) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_add]
  have hsub : 32#32 - w32 sh = w32 (32 - sh) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; lia)]
    simp [BitVec.toNat_ofNat]
    lia
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, hntI, hnpI, h4I, h5I, h10I, h14I, h15I, hfrI⟩ :=
    run_blk (P := fun s => getSReg s .x4 = w32 (bitPos + sh) ∧ getSReg s .x5 = w32 8 ∧
        getSReg s .x10 = c1Slot 2 ∧ getSReg s .x14 = w32 sh ∧ getSReg s .x15 = w32 (32 - sh) ∧
        ∀ r, regNotIn r [.x4, .x5, .x10, .x15] = true → getSReg s r = getSReg c0 r)
      (imF := im0) (pc' := 0x5de#32) cert_wnafShInit hpc hnt hnp hld
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [wnafShInitOps]
        apply ev_add h4 h14 hadd
        apply ev_addi (v := 32#32) (gr_x0 _) (by decide)
        apply ev_sub (by sreg) (by sreg) hsub
        apply ev_addi (v := c1Slot 2) (by sreg) (by decide)
        apply ev_addi (v := w32 8) (gr_x0 _) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hsp8 : ws9 = ws9.take 8 ++ [ws9[8]'(by lia)] := by
    apply List.ext_getElem (by simp [hwsL])
    intro i hi1 _
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by simp [hwsL]; lia), List.getElem_take]
    · have hi8 : i = 8 := by lia
      subst hi8
      rw [List.getElem_append_right (by simp [hwsL])]
      simp [hwsL]
  let w8 := ws9[8]'(by lia)
  obtain ⟨trL, cL, imL, ws8', hcmL, hexL, hpcL, hntL, hnpL, hldL, hws8L, hrd8L, hagL, hmathL,
    hfrL⟩ :=
    wnaf_sh_loop_exec 8 (by decide) (by decide) sh hsh1 hsh31 cI im0 (c1Slot 2) (ws9.take 8) w8
      (by simp [hwsL]) (by decide) (by decide) (by decide) (hrd.trans hsp8) hpcI hntI hnpI hld
      h5I h10I h14I h15I
  have hspL : getSReg cL .x2 = c1Sp := (hfrL .x2 rfl).trans ((hfrI .x2 rfl).trans hsp)
  have h14L : getSReg cL .x14 = w32 sh := (hfrL .x14 rfl).trans h14I
  have h96S : isMegaStackWordAddr 1 (c1Sp + 96#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hw8L : imL.readWord ((c1Sp + 96#32).extractLsb' 2 10) = w8 := by
    rw [hagL _ (Or.inr (by simp [c1Slot]; decide))]
    have h8g := readWords_getElem im0 (c1Slot 2) 9 8 (by decide) (by decide)
    have haddr : c1Slot 2 + w32 (4 * 8) = c1Sp + 96#32 := by decide
    rw [haddr] at h8g
    simpa [hrd] using h8g.symm
  let w8' := w8.ushiftRight sh
  let imT := imL.writeWord ((c1Sp + 96#32).extractLsb' 2 10) w8'
  have hshMod : (w32 sh).toNat % 32 = sh := by
    simp [BitVec.toNat_ofNat]
    lia
  obtain ⟨cT, trT, hcmT, hblkT, hpcT, hntT, hnpT, hfrT⟩ :=
    run_blk (P := fun s => ∀ r, regNotIn r [.x11] = true → getSReg s r = getSReg cL r)
      (imF := imT) (pc' := 0x5fe#32) cert_wnafShTail hpcL hntL hnpL hldL
      (pre_lw hspL (i64w 96 96#32) (isMegaStackWordAddr_local h96S) fun _ =>
        pre_bin_skip fun _ => pre_sw (by sreg) (i64w 96 96#32) h96S fun _ => trivial)
      (by decide) (by
        dsimp only [wnafShTailOps]
        apply ev_lw hspL (i64w 96 96#32) hw8L
        apply ev_srl (v := w8') (by sreg) (by sreg) (by rw [hshMod])
        apply ev_sw (by sreg) (i64w 96 96#32) (by sreg)
        apply ev_done
        exact fun r hr => by sframe hr)
  have hldT : MegaImemLoaded 1 imT := megaImemLoaded_writeWord_stack hldL h96S
  have hjmp := coreIoExec_jal_tgt 1 0x5fe .x0 (-158) 2 0x560#32 0x600#32 cert_wnafLoopJ
    (by decide) (by decide) (by decide) cT imT hpcT hntT hnpT hldT
  have hagT : imemAgreeOutside imL imT 904 905 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 96#32) (by decide) (by decide) (by decide)
  have hagAll : imemAgreeOutside im0 imT 896 905 :=
    imemAgreeOutside_trans (imemAgreeOutside_mono hagL (by decide) (by decide))
      (imemAgreeOutside_mono hagT (by decide) (by decide))
  have hrdAll : readWords imT (c1Slot 2) 9 = ws8' ++ [w8'] := by
    rw [readWords_append imT (c1Slot 2) 8 1 (by decide)]
    have h8eq : readWords imT (c1Slot 2) 8 = ws8' := by
      rw [← hrd8L]
      exact readWords_eq_of_agreeOutside hagT (by decide) (by decide) (Or.inl (by decide))
    have h1eq : readWords imT (c1Slot 2 + 32#32) 1 = [w8'] := by
      rw [readWords_cons imT (c1Slot 2 + 32#32) 0 (by decide)]
      have haddr : c1Slot 2 + 32#32 = c1Sp + 96#32 := by decide
      simp [readWords, haddr, imT, WordMem.readWord_writeWord_same]
    rw [h8eq, h1eq]
  have hdivEq : words32Nat (ws8' ++ [w8']) = words32Nat ws9 / 2 ^ sh := by
    have h256 : 32 * 8 = 256 := rfl
    have hw8Sh : w8'.toNat * 2 ^ sh + w8.toNat % 2 ^ sh = w8.toNat := by
      dsimp only [w8']
      rw [show w8.ushiftRight sh = w8 >>> sh from rfl, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.mul_comm]
      exact Nat.div_add_mod w8.toNat (2 ^ sh)
    have htot : words32Nat (ws8' ++ [w8']) * 2 ^ sh + words32Nat (ws9.take 8) % 2 ^ sh =
        words32Nat ws9 := by
      have hsp8W : words32Nat ws9 = words32Nat (ws9.take 8 ++ [w8]) := congrArg words32Nat hsp8
      rw [hsp8W, words32Nat_append, words32Nat_append, hws8L,
        show (ws9.take 8).length = 8 by simp [hwsL], h256]
      simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
      rw [h256] at hmathL
      have h1 : (words32Nat ws8' + 2 ^ 256 * w8'.toNat) * 2 ^ sh =
          words32Nat ws8' * 2 ^ sh + (w8'.toNat * 2 ^ sh) * 2 ^ 256 := by
        rw [Nat.add_mul, Nat.mul_comm (2 ^ 256), Nat.mul_right_comm]
      have h2 := congrArg (· * 2 ^ 256) hw8Sh
      rw [Nat.add_mul] at h2
      lia
    have hltMod : words32Nat (ws9.take 8) % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ (Nat.two_pow_pos sh)
    have hq := congrArg (· / 2 ^ sh) htot
    rw [Nat.mul_comm _ (2 ^ sh), Nat.mul_add_div (Nat.two_pow_pos sh),
      Nat.div_eq_of_lt hltMod, Nat.add_zero] at hq
    exact hq
  refine ⟨_, { setSReg cT .x0 0x600#32 with pc := 0x560#32 }, imT, ws8' ++ [w8'],
    by
      rw [commProj_append, commProj_append, commProj_append, hcmI, hcmL, hcmT]
      rfl,
    ct (ct (ct hblkI hexL) hblkT) hjmp, rfl, hntT, hnpT, hldT, by simp [hws8L], hrdAll, hdivEq,
    hagAll, by simp only [setSReg, getSReg_with_pc]; rw [hfrT .x4 rfl, hfrL .x4 rfl, h4I], ?_⟩
  intro r hr
  simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
  rcases hr with ⟨hr4, hr5, hr10, hr11, hr12, hr15⟩
  simp only [setSReg, getSReg_with_pc]
  rw [hfrT r (by simp [regNotIn, hr11]), hfrL r (by simp [regNotIn, hr5, hr10, hr11, hr12]),
    hfrI r (by simp [regNotIn, hr4, hr5, hr10, hr15])]

private theorem readWnafHws_cons (im : Imem) (base : W32) (n : Nat)
    (_hhi : base.toNat + 2 * (n + 1) ≤ 0x1000) :
    readWnafHws im base (n + 1) =
      imemReadHalf im base :: readWnafHws im (base + 2#32) n := by
  apply List.ext_getElem (by simp [readWnafHws_length])
  intro i hi1 _
  have hin : i < n + 1 := by simpa [readWnafHws_length] using hi1
  rw [readWnafHws_getElem _ _ _ _ hin]
  cases i with
  | zero =>
    simp only [Nat.mul_zero, List.getElem_cons_zero]
    rw [BitVec.add_zero]
  | succ j =>
    simp only [List.getElem_cons_succ]
    rw [readWnafHws_getElem _ _ _ _ (by lia)]
    have hadd : base + w32 (2 * (j + 1)) = base + 2#32 + w32 (2 * j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    rw [hadd]

private theorem imemReadHalf_of_agreeOutside {im0 im1 : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) {a : W32}
    (haHi : a.toNat < 0x1000) (hdisj : a.toNat / 4 < lo ∨ hi ≤ a.toNat / 4) :
    imemReadHalf im1 a = imemReadHalf im0 a := by
  unfold imemReadHalf
  have hex : (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    lia
  rw [hag _ (by lia)]

private theorem wnaf_emit_shift_exec (w baseIdx : Nat) (hw : w = 4 ∨ w = 6)
    (hbase : (w = 6 ∧ baseIdx = 0) ∨ (w = 4 ∧ baseIdx = 16))
    (bitPos cnt absVal : Nat) (isNeg : Bool)
    (cB : CSt) (imB : Imem) (outPtr : W32) (wsB : L32)
    (hbp : bitPos ≤ 256) (habsLt : absVal < 2 ^ (w - 1)) (_hcnt : cnt + 1 < 2 ^ 32)
    (houtLo : megaImageBytes 1 ≤ outPtr.toNat) (hout2 : outPtr.toNat % 2 = 0)
    (houtHi : outPtr.toNat + 2 ≤ 0x0fe0) (houtDisj : 905 * 4 ≤ outPtr.toNat)
    (hwsBL : wsB.length = 9) (hrdB : readWords imB (c1Slot 2) 9 = wsB)
    (hpcB : cB.pc = 0x5b8#32) (hntB : cB.trapped = false) (hnpB : cB.pendingWb = none)
    (hldB : MegaImemLoaded 1 imB) (hspB : getSReg cB .x2 = c1Sp)
    (h3B : getSReg cB .x3 = w32 baseIdx) (h4B : getSReg cB .x4 = w32 bitPos)
    (h5B : getSReg cB .x5 = if isNeg then 1#32 else 0#32)
    (h7B : getSReg cB .x7 = w32 cnt) (h8B : getSReg cB .x8 = outPtr)
    (h9B : getSReg cB .x9 = w32 w) (h13B : getSReg cB .x13 = w32 absVal) :
    ∃ tr cSh imSh ws9',
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = cB ∧ im = imB)
        (fun c im => c = cSh ∧ im = imSh ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cSh.pc = 0x560#32 ∧ cSh.trapped = false ∧ cSh.pendingWb = none ∧ MegaImemLoaded 1 imSh ∧
      ws9'.length = 9 ∧ readWords imSh (c1Slot 2) 9 = ws9' ∧
      words32Nat ws9' = words32Nat wsB / 2 ^ w ∧
      imemReadHalf imSh outPtr = wnafRecHw baseIdx ⟨bitPos, isNeg, absVal⟩ ∧
      getSReg cSh .x2 = c1Sp ∧ getSReg cSh .x3 = w32 baseIdx ∧
      getSReg cSh .x4 = w32 (bitPos + w) ∧ getSReg cSh .x7 = w32 (cnt + 1) ∧
      getSReg cSh .x8 = outPtr + 2#32 ∧ getSReg cSh .x9 = w32 w ∧
      (∀ a : W32, a.toNat % 2 = 0 → a.toNat < 0x1000 →
        ¬ (896 ≤ a.toNat / 4 ∧ a.toNat / 4 < 905) → a.toNat ≠ outPtr.toNat →
        imemReadHalf imSh a = imemReadHalf imB a) ∧
      (∀ wIdx : BitVec 10, ¬ (896 ≤ wIdx.toNat ∧ wIdx.toNat < 905) →
        wIdx.toNat ≠ outPtr.toNat / 4 → imSh.readWord wIdx = imB.readWord wIdx) := by
  let packW : W32 := (w32 bitPos <<< 7) ||| ((if isNeg then 1#32 else 0#32) <<< 5) |||
    ((w32 absVal).ushiftRight 1 + w32 baseIdx)
  obtain ⟨cEA, trEA, hcmEA, hblkEA, hpcEA, hntEA, hnpEA, h14EA, hfrEA⟩ :=
    run_blk (P := fun s => getSReg s .x14 = packW ∧
        ∀ r, regNotIn r [.x5, .x13, .x14] = true → getSReg s r = getSReg cB r)
      (imF := imB) (pc' := 0x5c8#32) cert_wnafEmitA hpcB hntB hnpB hldB
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [wnafEmitAOps]
        apply ev_slli h4B (i64n 7 7)
        apply ev_slli (by sreg) (i64n 5 5)
        apply ev_srli (by sreg) (i64n 1 1)
        apply ev_add (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg)
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  let hw0 := wnafRecHw baseIdx ⟨bitPos, isNeg, absVal⟩
  have hset16 : packW.setWidth 16 = hw0 := by
    have hp := wnaf_hw_pack bitPos baseIdx absVal isNeg (by lia)
      (by rcases hw with rfl | rfl <;> lia)
      (by rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> lia)
    dsimp only [hw0]
    rw [← hp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rfl
  have hshHalf : isMegaStackHalfAddr 1 outPtr := ⟨houtLo, by lia, hout2⟩
  let imEB := imemWriteHalf imB outPtr hw0
  have h8EA := (hfrEA .x8 rfl).trans h8B
  have h7EA := (hfrEA .x7 rfl).trans h7B
  have h9EA := (hfrEA .x9 rfl).trans h9B
  have hcnt1 : w32 cnt + 1#32 = w32 (cnt + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  obtain ⟨cEB, trEB, hcmEB, hblkEB, hpcEB, hntEB, hnpEB, h7EB, h8EB, h14EB, hfrEB⟩ :=
    run_blk (P := fun s => getSReg s .x7 = w32 (cnt + 1) ∧ getSReg s .x8 = outPtr + 2#32 ∧
        getSReg s .x14 = w32 w ∧
        ∀ r, regNotIn r [.x7, .x8, .x14] = true → getSReg s r = getSReg cEA r)
      (imF := imEB) (pc' := 0x5d2#32) cert_wnafEmitB hpcEA hntEA hnpEA hldB
      (pre_sh h8EA (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hshHalf) fun _ =>
        ⟨trivial, trivial, trivial, trivial⟩)
      (by decide) (by
        dsimp only [wnafEmitBOps]
        apply ev_sh h8EA (i64w 0 0#32) h14EA hset16
        apply ev_addi (by sreg) (by rw [i64w 2 2#32])
        apply ev_addi (by sreg) (by rw [i64w 1 1#32, hcnt1])
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        rw [BitVec.add_zero]
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hldEB : MegaImemLoaded 1 imEB := megaImemLoaded_writeHalf_stack hldB hshHalf
  have hagEB : imemAgreeOutside imB imEB (outPtr.toNat / 4) (outPtr.toNat / 4 + 1) :=
    imemAgreeOutside_writeHalf_addr (by lia) (by lia) (by lia)
  have hrdEB : readWords imEB (c1Slot 2) 9 = wsB := by
    rw [← hrdB]
    exact readWords_eq_of_agreeOutside hagEB (by decide) (by decide)
      (Or.inl (by simp only [c1Slot, BitVec.toNat_ofNat]; lia))
  obtain ⟨trSh, cSh, imSh, ws9', hcmSh, hexSh, hpcSh, hntSh, hnpSh, hldSh, hws9'L,
      hrdSh, hdivSh, hagSh, h4Sh, hfrSh⟩ :=
    wnaf_shift9_exec w (by lia) (by lia) cEB imEB wsB bitPos hwsBL hrdEB hpcEB
      hntEB hnpEB hldEB ((hfrEB .x2 rfl).trans ((hfrEA .x2 rfl).trans hspB))
      ((hfrEB .x4 rfl).trans ((hfrEA .x4 rfl).trans h4B)) h14EB
  refine ⟨_, cSh, imSh, ws9',
    by
      rw [commProj_append, commProj_append, hcmEA, hcmEB, hcmSh]
      rfl,
    ct (ct hblkEA hblkEB) hexSh, hpcSh, hntSh, hnpSh, hldSh, hws9'L, hrdSh, hdivSh,
    by rw [imemReadHalf_of_agreeOutside hagSh (by lia) (Or.inr (by lia))]
       exact imemReadHalf_writeHalf_same imB outPtr hw0,
    (hfrSh .x2 rfl).trans ((hfrEB .x2 rfl).trans ((hfrEA .x2 rfl).trans hspB)),
    (hfrSh .x3 rfl).trans ((hfrEB .x3 rfl).trans ((hfrEA .x3 rfl).trans h3B)),
    h4Sh, (hfrSh .x7 rfl).trans h7EB, (hfrSh .x8 rfl).trans h8EB,
    (hfrSh .x9 rfl).trans ((hfrEB .x9 rfl).trans h9EA), ?_, ?_⟩
  · intro a ha2 haHi haNotBuf haNe
    rw [imemReadHalf_of_agreeOutside hagSh haHi (by lia)]
    exact imemReadHalf_writeHalf_ne imB hw0 (halfAddr_ne_of_lt hout2 ha2 (by lia) haHi haNe.symm)
  · intro wIdx hNotBuf hNe
    rw [hagSh wIdx (by lia), hagEB wIdx (by lia)]

private theorem wnaf_odd_prep_exec (w n : Nat) (hw : w = 4 ∨ w = 6) (hn : n ≤ 256)
    (c0 : CSt) (im0 : Imem) (ws9 : L32) (w0 : W32) (wsTl : L32)
    (hwsCons : ws9 = w0 :: wsTl) (hwsL : ws9.length = 9)
    (huLe : words32Nat ws9 ≤ 2 ^ n) (hodd : words32Nat ws9 % 2 = 1)
    (hrd : readWords im0 (c1Slot 2) 9 = ws9)
    (hpc : c0.pc = 0x57e#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (h9 : getSReg c0 .x9 = w32 w) (h13 : getSReg c0 .x13 = w0) :
    let raw := words32Nat ws9 % 2 ^ w
    let isNeg := decide (¬ raw < 2 ^ (w - 1))
    let absVal := if raw < 2 ^ (w - 1) then raw else 2 ^ w - raw
    let uNew := if raw < 2 ^ (w - 1) then words32Nat ws9 - raw else words32Nat ws9 + (2 ^ w - raw)
    ∃ tr cB imB wsB,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cB ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cB.pc = 0x5b8#32 ∧ cB.trapped = false ∧ cB.pendingWb = none ∧ MegaImemLoaded 1 imB ∧
      wsB.length = 9 ∧ readWords imB (c1Slot 2) 9 = wsB ∧
      words32Nat wsB = uNew ∧
      imemAgreeOutside im0 imB 896 905 ∧
      absVal < 2 ^ (w - 1) ∧
      getSReg cB .x5 = (if isNeg then 1#32 else 0#32) ∧
      getSReg cB .x13 = w32 absVal ∧
      ∀ r, regNotIn r [.x5, .x6, .x10, .x13, .x14, .x15] = true →
        getSReg cB r = getSReg c0 r := by
  dsimp only
  have h2w : (1#32 : W32) <<< ((w32 w).toNat % 32) = w32 (2 ^ w) := by
    rcases hw with rfl | rfl <;> decide
  have hhalfW : (w32 (2 ^ w)).ushiftRight 1 = w32 (2 ^ (w - 1)) := by
    rcases hw with rfl | rfl <;> decide
  have hmodW : words32Nat ws9 % 2 ^ w = w0.toNat % 2 ^ w := by
    rw [hwsCons, words32Nat_cons]
    have hpow : 2 ^ 32 = 2 ^ (32 - w) * 2 ^ w := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by lia)]
    rw [hpow, Nat.mul_right_comm, Nat.add_mul_mod_self_right]
  have hrawMod : (w0 &&& w32 (2 ^ w - 1)) = w32 (words32Nat ws9 % 2 ^ w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,
      show (w32 (2 ^ w - 1)).toNat = 2 ^ w - 1 by rcases hw with rfl | rfl <;> decide,
      Nat.and_two_pow_sub_one_eq_mod, hmodW]
    have hlt : w0.toNat % 2 ^ w < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos w))
      (by rcases hw with rfl | rfl <;> decide)
    simp [Nat.mod_eq_of_lt hlt]
  obtain ⟨cOP, trOP, hcmOP, hblkOP, hpcOP, hntOP, hnpOP, h13OP, h14OP, h15OP, hfrOP⟩ :=
    run_blk (P := fun s => getSReg s .x13 = w32 (words32Nat ws9 % 2 ^ w) ∧
        getSReg s .x14 = w32 (2 ^ (w - 1)) ∧ getSReg s .x15 = w32 (2 ^ w) ∧
        ∀ r, regNotIn r [.x13, .x14, .x15] = true → getSReg s r = getSReg c0 r)
      (imF := im0) (pc' := 0x58e#32) cert_wnafOddPre hpc hnt hnp hld
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [wnafOddPreOps]
        apply ev_addi (v := 1#32) (gr_x0 _) (by decide)
        apply ev_sll (gr_same _ rfl _ _) ((gr_ne' _ rfl _ _).trans h9) h2w
        apply ev_addi (v := w32 (2 ^ w - 1)) (gr_same _ rfl _ _)
          (by rcases hw with rfl | rfl <;> decide)
        apply ev_and (by sreg) (by sreg) hrawMod
        apply ev_srli (by sreg) (i64n 1 1)
        apply ev_done
        exact ⟨by sreg, (gr_same _ rfl _ _).trans hhalfW, by sreg, fun r hr => by sframe hr⟩)
  have hbrPos := coreIoExec_branch_tgt 1 0x58e 4 .x13 .x14 34 4 0x5b0#32 0x592#32
    cert_wnafPosBr (by decide) (by decide) (by decide) cOP im0 hpcOP hntOP hnpOP hld
  have hrawLt2w : words32Nat ws9 % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have h2wLt32 : 2 ^ w < 2 ^ 32 := by rcases hw with rfl | rfl <;> decide
  have hrawToNat : (w32 (words32Nat ws9 % 2 ^ w)).toNat = words32Nat ws9 % 2 ^ w := by
    simp [Nat.mod_eq_of_lt (Nat.lt_trans hrawLt2w h2wLt32)]
  have hhalfToNat : (w32 (2 ^ (w - 1))).toNat = 2 ^ (w - 1) := by
    rcases hw with rfl | rfl <;> decide
  have hcondPos : branchCond 4 (getSReg cOP .x13) (getSReg cOP .x14) =
      decide (words32Nat ws9 % 2 ^ w < 2 ^ (w - 1)) := by
    rw [h13OP, h14OP]
    simp [branchCond, BitVec.ult, hrawToNat, hhalfToNat]
  by_cases hpos : words32Nat ws9 % 2 ^ w < 2 ^ (w - 1)
  · simp only [hpos, not_true_eq_false, decide_false, ↓reduceIte]
    have hcPos : branchCond 4 (getSReg cOP .x13) (getSReg cOP .x14) = true := by
      rw [hcondPos, decide_eq_true hpos]
    let cPos0 := { cOP with pc := 0x5b0#32 }
    have hbrP' : CoreIoExec 1 [(0x58e#32, .pure)] (fun c im => c = cOP ∧ im = im0)
        (fun c im => c = cPos0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hcPos, cPos0] using hbrPos
    have hloc64 : isLocalWordAddr (c1Sp + 64#32) := by refine ⟨?_, ?_⟩ <;> decide
    have hstk64 : isMegaStackWordAddr 1 (c1Sp + 64#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
    have hspP0 : getSReg cPos0 .x2 = c1Sp := (getSReg_with_pc ..).trans ((hfrOP .x2 rfl).trans hsp)
    have h13P0 : getSReg cPos0 .x13 = w32 (words32Nat ws9 % 2 ^ w) :=
      (getSReg_with_pc ..).trans h13OP
    have hw0Rd : im0.readWord ((c1Sp + 64#32).extractLsb' 2 10) = w0 := by
      have h0 := readWords_getElem im0 (c1Slot 2) 9 0 (by decide) (by decide)
      have ha : c1Slot 2 + w32 (4 * 0) = c1Sp + 64#32 := by decide
      rw [ha] at h0
      simpa [hrd, hwsCons] using h0.symm
    let w0' := w0 - w32 (words32Nat ws9 % 2 ^ w)
    let imB := im0.writeWord ((c1Sp + 64#32).extractLsb' 2 10) w0'
    obtain ⟨cPos, trPos, hcmPos, hblkPos, hpcPos, hntPos, hnpPos, h5Pos, h13Pos, hfrPos⟩ :=
      run_blk (P := fun s => getSReg s .x5 = 0#32 ∧
          getSReg s .x13 = w32 (words32Nat ws9 % 2 ^ w) ∧
          ∀ r, regNotIn r [.x5, .x15] = true → getSReg s r = getSReg cPos0 r)
        (imF := imB) (pc' := 0x5b8#32) cert_wnafPos (c0 := cPos0) rfl hntOP hnpOP hld
        (pre_lw hspP0 (i64w 64 64#32) hloc64 fun _ => pre_bin_skip fun _ =>
          pre_sw (by sreg) (i64w 64 64#32) hstk64 fun _ => ⟨trivial, trivial⟩)
        (by decide) (by
          dsimp only [wnafPosOps]
          apply ev_lw hspP0 (i64w 64 64#32) hw0Rd
          apply ev_sub (by sreg) (by sreg)
          apply ev_sw (by sreg) (i64w 64 64#32) (by sreg)
          apply ev_addi (v := 0#32) (gr_x0 _) (by decide)
          apply ev_done
          exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
    have hldB : MegaImemLoaded 1 imB := megaImemLoaded_writeWord_stack hld hstk64
    have hagB : imemAgreeOutside im0 imB 896 905 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 64#32) (by decide) (by decide) (by decide)
    have hrdB : readWords imB (c1Slot 2) 9 = w0' :: wsTl := by
      rw [readWords_cons imB (c1Slot 2) 8 (by decide)]
      have hhd : imB.readWord ((c1Slot 2).extractLsb' 2 10) = w0' := by
        rw [show c1Slot 2 = c1Sp + 64#32 by decide]
        exact WordMem.readWord_writeWord_same _ _ _
      have htl : readWords imB (c1Slot 2 + 4#32) 8 = wsTl := by
        have hsp0 := readWords_cons im0 (c1Slot 2) 8 (by decide)
        rw [hrd, hwsCons] at hsp0
        injection hsp0 with _ htl0
        rw [htl0]
        have hag1 : imemAgreeOutside im0 imB 896 897 :=
          imemAgreeOutside_writeWord_addr (a := c1Sp + 64#32) (by decide) (by decide) (by decide)
        exact readWords_eq_of_agreeOutside hag1 (by decide) (by decide) (Or.inr (by decide))
      rw [hhd, htl]
    have hnatB : words32Nat (w0' :: wsTl) = words32Nat ws9 - words32Nat ws9 % 2 ^ w := by
      have hle : words32Nat ws9 % 2 ^ w ≤ w0.toNat := by
        rw [hmodW]
        exact Nat.mod_le _ _
      have hw0'N : w0'.toNat = w0.toNat - words32Nat ws9 % 2 ^ w := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hrawToNat]; lia), hrawToNat]
      have hwsN : words32Nat ws9 = w0.toNat + 2 ^ 32 * words32Nat wsTl := by
        rw [hwsCons, words32Nat_cons]
      rw [words32Nat_cons, hw0'N]
      lia
    refine ⟨_, cPos, imB, w0' :: wsTl, by rw [commProj_append, commProj_append, hcmOP, hcmPos]; rfl,
      ct (ct hblkOP hbrP') hblkPos, hpcPos, hntPos, hnpPos, hldB,
      by
        rw [hwsCons] at hwsL
        simpa using hwsL, hrdB, hnatB, hagB, trivial, h5Pos, h13Pos, ?_⟩
    intro r hr
    simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
    rcases hr with ⟨hr5, _, _, hr13, hr14, hr15⟩
    exact (hfrPos r (by simp [regNotIn, hr5, hr15])).trans
      ((getSReg_with_pc ..).trans (hfrOP r (by simp [regNotIn, hr13, hr14, hr15])))
  · simp only [hpos, not_false_eq_true, decide_true, ↓reduceIte]
    have hcPos : branchCond 4 (getSReg cOP .x13) (getSReg cOP .x14) = false := by
      rw [hcondPos, decide_eq_false hpos]
    let cNeg0 := { cOP with pc := 0x592#32 }
    have hbrP' : CoreIoExec 1 [(0x58e#32, .pure)] (fun c im => c = cOP ∧ im = im0)
        (fun c im => c = cNeg0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hcPos, cNeg0] using hbrPos
    have hspN0 : getSReg cNeg0 .x2 = c1Sp := (getSReg_with_pc ..).trans ((hfrOP .x2 rfl).trans hsp)
    have h13N0 : getSReg cNeg0 .x13 = w32 (words32Nat ws9 % 2 ^ w) :=
      (getSReg_with_pc ..).trans h13OP
    have h15N0 : getSReg cNeg0 .x15 = w32 (2 ^ w) := (getSReg_with_pc ..).trans h15OP
    have hdSub : w32 (2 ^ w) - w32 (words32Nat ws9 % 2 ^ w) =
        w32 (2 ^ w - words32Nat ws9 % 2 ^ w) := by
      have h2wN : (w32 (2 ^ w)).toNat = 2 ^ w := by rcases hw with rfl | rfl <;> decide
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, h2wN, hrawToNat]; lia),
        h2wN, hrawToNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) h2wLt32)]
    obtain ⟨cAI, trAI, hcmAI, hblkAI, hpcAI, hntAI, hnpAI, h5AI, h6AI, h10AI, h13AI, h14AI,
      hfrAI⟩ :=
      run_blk (P := fun s => getSReg s .x5 = 1#32 ∧
          getSReg s .x6 = w32 (2 ^ w - words32Nat ws9 % 2 ^ w) ∧ getSReg s .x10 = c1Slot 2 ∧
          getSReg s .x13 = w32 (2 ^ w - words32Nat ws9 % 2 ^ w) ∧ getSReg s .x14 = w32 9 ∧
          ∀ r, regNotIn r [.x5, .x6, .x10, .x13, .x14] = true → getSReg s r = getSReg cNeg0 r)
        (imF := im0) (pc' := 0x59e#32) cert_wnafAddInit (c0 := cNeg0) rfl hntOP hnpOP hld
        ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
          dsimp only [wnafAddInitOps]
          apply ev_sub h15N0 h13N0 hdSub
          apply ev_addi (v := 1#32) (gr_x0 _) (by decide)
          apply ev_addi (v := c1Slot 2) (by sreg) (by decide)
          apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
          apply ev_addi (v := w32 9) (gr_x0 _) (by decide)
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
    obtain ⟨trAdd, cAdd, imB, wsB, cOut, hcmAdd, hexAdd, hpcAdd, hntAdd, hnpAdd, hldB,
        hwsBL, hrdB, hagB, hsumAdd, hfrAdd⟩ :=
      wnaf_add_loop_exec 9 (by decide) (by decide) cAI im0 (c1Slot 2)
        (w32 (2 ^ w - words32Nat ws9 % 2 ^ w)) ws9 hwsL (by decide) (by decide) (by decide) hrd
        hpcAI hntAI hnpAI hld h10AI h6AI h14AI
    have hjAdd := coreIoExec_jal_tgt 1 0x5ae .x0 10 2 0x5b8#32 0x5b0#32 cert_wnafAddJ
      (by decide) (by decide) (by decide) cAdd imB hpcAdd hntAdd hnpAdd hldB
    let cB := { setSReg cAdd .x0 0x5b0#32 with pc := 0x5b8#32 }
    have hdLtHalf : 2 ^ w - words32Nat ws9 % 2 ^ w < 2 ^ (w - 1) := by
      have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rcases hw with rfl | rfl <;> decide
      have hneHalf : words32Nat ws9 % 2 ^ w ≠ 2 ^ (w - 1) := by
        intro heq
        have hpar : (words32Nat ws9 % 2 ^ w) % 2 = words32Nat ws9 % 2 := by
          have hdvd : 2 ∣ 2 ^ w := by rcases hw with rfl | rfl <;> decide
          exact Nat.mod_mod_of_dvd _ hdvd
        rw [heq] at hpar
        have hev : 2 ^ (w - 1) % 2 = 0 := by rcases hw with rfl | rfl <;> decide
        lia
      lia
    have hnatB : words32Nat wsB = words32Nat ws9 + (2 ^ w - words32Nat ws9 % 2 ^ w) := by
      have h256 : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hn
      have hgap : 2 ^ 256 + 64 < 2 ^ (32 * 9) := by decide
      have hd64 : 2 ^ w - words32Nat ws9 % 2 ^ w ≤ 64 := by rcases hw with rfl | rfl <;> lia
      have hwN : (w32 (2 ^ w - words32Nat ws9 % 2 ^ w)).toNat =
          2 ^ w - words32Nat ws9 % 2 ^ w := by
        simp [Nat.mod_eq_of_lt (by lia : 2 ^ w - words32Nat ws9 % 2 ^ w < 2 ^ 32)]
      rw [hwN] at hsumAdd
      have hc0 : cOut.toNat = 0 := by
        by_cases hne : cOut.toNat = 0
        · exact hne
        · have : 2 ^ (32 * 9) ≤ cOut.toNat * 2 ^ (32 * 9) := Nat.le_mul_of_pos_left _ (by lia)
          lia
      rw [hc0, Nat.zero_mul, Nat.add_zero] at hsumAdd
      exact hsumAdd
    refine ⟨_, cB, imB, wsB,
      by
        rw [commProj_append, commProj_append, commProj_append, commProj_append,
          hcmOP, hcmAI, hcmAdd]
        rfl,
      ct (ct (ct (ct hblkOP hbrP') hblkAI) hexAdd) hjAdd, rfl, hntAdd, hnpAdd, hldB,
      hwsBL, hrdB, hnatB,
      (by
        have h896 : (c1Slot 2).toNat / 4 = 896 := by decide
        rw [h896] at hagB
        exact hagB),
      hdLtHalf,
      by
        simp only [cB, setSReg, getSReg_with_pc]
        rw [hfrAdd .x5 rfl, h5AI],
      by
        simp only [cB, setSReg, getSReg_with_pc]
        rw [hfrAdd .x13 rfl, h13AI], ?_⟩
    intro r hr
    simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
    rcases hr with ⟨hr5, hr6, hr10, hr13, hr14, hr15⟩
    simp only [cB, setSReg, getSReg_with_pc]
    rw [hfrAdd r (by simp [regNotIn, hr6, hr10, hr14, hr15]),
      hfrAI r (by simp [regNotIn, hr5, hr6, hr10, hr13, hr14]),
      getSReg_with_pc, hfrOP r (by simp [regNotIn, hr13, hr14, hr15])]

private theorem wnaf_loop_exec (w baseIdx : Nat) (hw : w = 4 ∨ w = 6)
    (hbase : (w = 6 ∧ baseIdx = 0) ∨ (w = 4 ∧ baseIdx = 16))
    (n : Nat) (hn : n ≤ 256) (fuel : Nat) (hfuel : n + 1 ≤ fuel)
    (c0 : CSt) (im0 : Imem) (outPtr : W32) (ws9 : L32) (bitPos cnt : Nat)
    (hwsL : ws9.length = 9) (huLe : words32Nat ws9 ≤ 2 ^ n)
    (hbp : bitPos + n ≤ 256) (hcnt : cnt + (256 - bitPos) / w + 1 < 2 ^ 32)
    (houtLo : megaImageBytes 1 ≤ outPtr.toNat) (hout2 : outPtr.toNat % 2 = 0)
    (houtHi : outPtr.toNat + 2 * ((256 - bitPos) / w + 1) ≤ 0x0fe0)
    (houtDisj : 905 * 4 ≤ outPtr.toNat)
    (hrd : readWords im0 (c1Slot 2) 9 = ws9)
    (hpc : c0.pc = 0x560#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (h3 : getSReg c0 .x3 = w32 baseIdx) (h4 : getSReg c0 .x4 = w32 bitPos)
    (h7 : getSReg c0 .x7 = w32 cnt) (h8 : getSReg c0 .x8 = outPtr)
    (h9 : getSReg c0 .x9 = w32 w) :
    let recs := wnafEncAux w fuel (words32Nat ws9) bitPos
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x600#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x7 = w32 (cnt + recs.length) ∧
      recs.length ≤ (256 - bitPos) / w + 1 ∧
      readWnafHws im1 outPtr recs.length = recs.map (wnafRecHw baseIdx) ∧
      (∀ a : W32, a.toNat % 2 = 0 → a.toNat < 0x1000 →
        ¬ (896 ≤ a.toNat / 4 ∧ a.toNat / 4 < 905) →
        ¬ (outPtr.toNat ≤ a.toNat ∧ a.toNat < outPtr.toNat + 2 * recs.length) →
        imemReadHalf im1 a = imemReadHalf im0 a) ∧
      (∀ wIdx : BitVec 10, ¬ (896 ≤ wIdx.toNat ∧ wIdx.toNat < 905) →
        ¬ (outPtr.toNat / 4 ≤ wIdx.toNat ∧
          wIdx.toNat < (outPtr.toNat + 2 * recs.length + 3) / 4) →
        im1.readWord wIdx = im0.readWord wIdx) := by
  induction n using Nat.strongRecOn generalizing fuel c0 im0 outPtr ws9 bitPos cnt with
  | ind n ih =>
    cases fuel with
    | zero => lia
    | succ fuel' =>
      dsimp only [wnafEncAux]
      obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, hfrZ⟩ :=
        wnaf_check_zero_exec c0 im0 ws9 hwsL hrd hpc hnt hnp hld hsp
      by_cases hu0 : words32Nat ws9 = 0
      · rw [ite_eq_left hu0] at hpcZ ⊢
        refine ⟨trZ, cZ, im0, hcmZ, hexZ, hpcZ, hntZ, hnpZ, hld,
          (hfrZ .x2 rfl).trans hsp, by rw [hfrZ .x7 rfl, h7]; simp,
          by simp, by simp [readWnafHws], fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
      · rw [ite_eq_right hu0] at hpcZ ⊢
        rcases hwsCons : ws9 with _ | ⟨w0, wsTl⟩
        · simp [hwsCons] at hwsL
        have hw0Rd : im0.readWord ((c1Sp + 64#32).extractLsb' 2 10) = w0 := by
          have h0 := readWords_getElem im0 (c1Slot 2) 9 0 (by decide) (by decide)
          have ha : c1Slot 2 + w32 (4 * 0) = c1Sp + 64#32 := by decide
          rw [ha] at h0
          simpa [hrd, hwsCons] using h0.symm
        have hloc64 : isLocalWordAddr (c1Sp + 64#32) := by refine ⟨?_, ?_⟩ <;> decide
        have hspZ := (hfrZ .x2 rfl).trans hsp
        obtain ⟨cP, trP, hcmP, hblkP, hpcP, hntP, hnpP, h13P, h14P, hfrP⟩ :=
          run_blk (P := fun s => getSReg s .x13 = w0 ∧ getSReg s .x14 = w0 &&& 1#32 ∧
              ∀ r, regNotIn r [.x13, .x14] = true → getSReg s r = getSReg cZ r)
            (imF := im0) (pc' := 0x578#32) cert_wnafParity hpcZ hntZ hnpZ hld
            (pre_lw hspZ (i64w 64 64#32) hloc64 fun _ => ⟨trivial, trivial⟩) (by decide) (by
              dsimp only [wnafParityOps]
              apply ev_lw hspZ (i64w 64 64#32) hw0Rd
              apply ev_andi (by sreg) (by rw [i64w 1 1#32])
              apply ev_done
              exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
        have hbrOdd := coreIoExec_branch_tgt 1 0x578 1 .x14 .x0 6 2 0x57e#32 0x57a#32
          cert_wnafOddBr (by decide) (by decide) (by decide) cP im0 hpcP hntP hnpP hld
        have hmod2Eq : words32Nat ws9 % 2 = w0.toNat % 2 := by
          rw [hwsCons, words32Nat_cons, show (2 ^ 32 : Nat) = 2 ^ 31 * 2 from by decide,
            Nat.mul_right_comm, Nat.add_mul_mod_self_right]
        have hw0And1 : (w0 &&& 1#32).toNat = w0.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#32 : W32).toNat = 1 from rfl, Nat.and_one_is_mod]
        have hpreP := ct hexZ hblkP
        by_cases heven : words32Nat ws9 % 2 = 0
        · rw [ite_eq_left (hwsCons ▸ heven)]
          have h14P0 : getSReg cP .x14 = 0#32 := by
            rw [h14P]
            apply BitVec.eq_of_toNat_eq
            rw [hw0And1, show (0#32 : W32).toNat = 0 from rfl]
            lia
          have hcOdd : branchCond 1 (getSReg cP .x14) (getSReg cP .x0) = false := by
            rw [h14P0, gr_x0]
            rfl
          let cEv0 := { cP with pc := 0x57a#32 }
          have hbrO' : CoreIoExec 1 [(0x578#32, .pure)] (fun c im => c = cP ∧ im = im0)
              (fun c im => c = cEv0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
                MegaImemLoaded 1 im) := by simpa [hcOdd, cEv0] using hbrOdd
          obtain ⟨cEv, trEv, hcmEv, hblkEv, hpcEv, hntEv, hnpEv, h14Ev, hfrEv⟩ :=
            run_blk (P := fun s => getSReg s .x14 = w32 1 ∧
                ∀ r, regNotIn r [.x14] = true → getSReg s r = getSReg cEv0 r)
              (imF := im0) (pc' := 0x57c#32) cert_wnafEvenSet (c0 := cEv0) rfl hntP hnpP hld
              ⟨trivial, trivial⟩ (by decide) (by
                apply ev_addi (v := w32 1) (gr_x0 _) (by decide)
                apply ev_done
                exact ⟨by sreg, fun r hr => by sframe hr⟩)
          have hjEv := coreIoExec_jal_tgt 1 0x57c .x0 86 2 0x5d2#32 0x57e#32 cert_wnafEvenJ
            (by decide) (by decide) (by decide) cEv im0 hpcEv hntEv hnpEv hld
          let cSh0 := { setSReg cEv .x0 0x57e#32 with pc := 0x5d2#32 }
          have hfrSh0 : ∀ r, regNotIn r [.x10, .x13, .x14, .x15] = true →
              getSReg cSh0 r = getSReg c0 r := fun r hr => by
            simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
            rcases hr with ⟨hr10, hr13, hr14, hr15⟩
            exact (getSReg_with_pc ..).trans ((hfrEv r (by simp [regNotIn, hr14])).trans
              ((getSReg_with_pc ..).trans ((hfrP r (by simp [regNotIn, hr13, hr14])).trans
                (hfrZ r (by simp [regNotIn, hr10, hr13, hr14, hr15])))))
          obtain ⟨trSh, cSh, imSh, ws9', hcmSh, hexSh, hpcSh, hntSh, hnpSh, hldSh, hws9'L,
              hrdSh, hdivSh, hagSh, h4Sh, hfrSh⟩ :=
            wnaf_shift9_exec 1 (by decide) (by decide) cSh0 im0 ws9 bitPos hwsL hrd rfl hntEv
              hnpEv hld ((hfrSh0 .x2 rfl).trans hsp) ((hfrSh0 .x4 rfl).trans h4)
              ((getSReg_with_pc ..).trans h14Ev)
          have hn1 : 1 ≤ n := by
            by_cases hn0 : n = 0
            · subst hn0
              simp only [Nat.pow_zero] at huLe
              lia
            · lia
          have huLe' : words32Nat ws9' ≤ 2 ^ (n - 1) := by
            rw [hdivSh, Nat.pow_one]
            have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
              cases n with
              | zero => lia
              | succ m => simp [Nat.pow_succ, Nat.mul_comm]
            rw [hpow] at huLe
            lia
          have hdivMono : (256 - (bitPos + 1)) / w ≤ (256 - bitPos) / w :=
            Nat.div_le_div_right (by lia)
          obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, h7E, hlenR,
              hhwsR, hhalfR, hpresR⟩ :=
            ih (n - 1) (by lia) (by lia) fuel' (by lia) cSh imSh outPtr ws9' (bitPos + 1) cnt
              hws9'L huLe' (by lia) (by lia) houtLo hout2 (by lia) houtDisj hrdSh hpcSh hntSh
              hnpSh hldSh ((hfrSh .x2 rfl).trans ((hfrSh0 .x2 rfl).trans hsp))
              ((hfrSh .x3 rfl).trans ((hfrSh0 .x3 rfl).trans h3)) h4Sh
              ((hfrSh .x7 rfl).trans ((hfrSh0 .x7 rfl).trans h7))
              ((hfrSh .x8 rfl).trans ((hfrSh0 .x8 rfl).trans h8))
              ((hfrSh .x9 rfl).trans ((hfrSh0 .x9 rfl).trans h9))
          rw [hdivSh, Nat.pow_one] at h7E hlenR hhwsR hhalfR hpresR
          rw [← hwsCons]
          refine ⟨_, cEnd, imEnd,
            by
              simp only [commProj_append, hcmZ, hcmP, hcmEv, hcmSh, hcmR]
              rfl,
            ct (ct (ct (ct (ct hpreP hbrO') hblkEv) hjEv) hexSh) hexR,
            hpcE, hntE, hnpE, hldE, hspE, h7E, by lia, hhwsR, ?_, ?_⟩
          · intro a ha2 haHi haNotBuf haNotOut
            rw [hhalfR a ha2 haHi haNotBuf haNotOut]
            exact imemReadHalf_of_agreeOutside hagSh haHi (by lia)
          · intro wIdx hNotBuf hNotOut
            rw [hpresR wIdx hNotBuf hNotOut]
            exact hagSh wIdx (by lia)
        · rw [ite_eq_right (hwsCons ▸ heven)]
          have hodd : words32Nat ws9 % 2 = 1 := by lia
          have h14P1 : getSReg cP .x14 = 1#32 := by
            rw [h14P]
            apply BitVec.eq_of_toNat_eq
            rw [hw0And1, show (1#32 : W32).toNat = 1 from rfl]
            lia
          have hcOdd : branchCond 1 (getSReg cP .x14) (getSReg cP .x0) = true := by
            rw [h14P1, gr_x0]
            rfl
          let cOdd0 := { cP with pc := 0x57e#32 }
          have hbrO' : CoreIoExec 1 [(0x578#32, .pure)] (fun c im => c = cP ∧ im = im0)
              (fun c im => c = cOdd0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
                MegaImemLoaded 1 im) := by simpa [hcOdd, cOdd0] using hbrOdd
          have hfrO0 : ∀ r, regNotIn r [.x10, .x13, .x14, .x15] = true →
              getSReg cOdd0 r = getSReg c0 r := fun r hr => by
            simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
            rcases hr with ⟨hr10, hr13, hr14, hr15⟩
            exact (getSReg_with_pc ..).trans ((hfrP r (by simp [regNotIn, hr13, hr14])).trans
              (hfrZ r (by simp [regNotIn, hr10, hr13, hr14, hr15])))
          obtain ⟨trOdd, cB, imB, wsB, hcmOdd, hexOdd, hpcB, hntB, hnpB, hldB, hwsBL, hrdB,
              hnatB, hagB, habsLt, h5B, h13B, hfrOdd⟩ :=
            wnaf_odd_prep_exec w n hw hn cOdd0 im0 ws9 w0 wsTl hwsCons hwsL huLe hodd hrd
              rfl hntP hnpP hld ((hfrO0 .x2 rfl).trans hsp) ((hfrO0 .x9 rfl).trans h9)
              ((getSReg_with_pc ..).trans h13P)
          let raw := words32Nat ws9 % 2 ^ w
          let isNeg := decide (¬ raw < 2 ^ (w - 1))
          let absVal := if raw < 2 ^ (w - 1) then raw else 2 ^ w - raw
          have hdiv0 : 0 ≤ (256 - bitPos) / w := Nat.zero_le _
          obtain ⟨trES, cSh, imSh, ws9', hcmES, hexES, hpcSh, hntSh, hnpSh, hldSh, hws9'L,
              hrdSh, hdivSh, hhwOut, hspSh, h3Sh, h4Sh, h7Sh, h8Sh, h9Sh, hhalfES, hwordES⟩ :=
            wnaf_emit_shift_exec w baseIdx hw hbase bitPos cnt absVal isNeg cB imB outPtr wsB
              (by lia) habsLt (by lia) houtLo hout2 (by lia) houtDisj hwsBL hrdB
              hpcB hntB hnpB hldB ((hfrOdd .x2 rfl).trans ((hfrO0 .x2 rfl).trans hsp))
              ((hfrOdd .x3 rfl).trans ((hfrO0 .x3 rfl).trans h3))
              ((hfrOdd .x4 rfl).trans ((hfrO0 .x4 rfl).trans h4)) h5B
              ((hfrOdd .x7 rfl).trans ((hfrO0 .x7 rfl).trans h7))
              ((hfrOdd .x8 rfl).trans ((hfrO0 .x8 rfl).trans h8))
              ((hfrOdd .x9 rfl).trans ((hfrO0 .x9 rfl).trans h9)) h13B
          have hpreSh := ct (ct (ct hpreP hbrO') hexOdd) hexES
          have hrecEq :
              (if words32Nat ws9 % 2 ^ w < 2 ^ (w - 1) then
                ⟨bitPos, false, words32Nat ws9 % 2 ^ w⟩ ::
                  wnafEncAux w fuel' ((words32Nat ws9 - words32Nat ws9 % 2 ^ w) / 2 ^ w)
                    (bitPos + w)
              else
                ⟨bitPos, true, 2 ^ w - words32Nat ws9 % 2 ^ w⟩ ::
                  wnafEncAux w fuel' ((words32Nat ws9 + (2 ^ w - words32Nat ws9 % 2 ^ w)) / 2 ^ w)
                    (bitPos + w)) =
              ⟨bitPos, isNeg, absVal⟩ :: wnafEncAux w fuel' (words32Nat ws9') (bitPos + w) := by
            rw [hdivSh, hnatB]
            by_cases hlt : words32Nat ws9 % 2 ^ w < 2 ^ (w - 1) <;> simp [raw, isNeg, absVal, hlt]
          rw [← hwsCons, hrecEq]
          by_cases hwn : w ≤ n
          · have huLe' : words32Nat ws9' ≤ 2 ^ (n - w) := by
              rw [hdivSh, hnatB]
              have hpow : 2 ^ n = 2 ^ (n - w) * 2 ^ w := by
                rw [← Nat.pow_add, Nat.sub_add_cancel hwn]
              by_cases hlt : words32Nat ws9 % 2 ^ w < 2 ^ (w - 1)
              · rw [ite_eq_left hlt]
                have hle : words32Nat ws9 - words32Nat ws9 % 2 ^ w ≤ 2 ^ (n - w) * 2 ^ w := by lia
                exact Nat.le_trans (Nat.div_le_div_right hle)
                  (by rw [Nat.mul_div_cancel _ (Nat.two_pow_pos w)]; exact Nat.le_refl _)
              · rw [ite_eq_right hlt]
                have hnePow : words32Nat ws9 ≠ 2 ^ n := by
                  intro heq
                  have hev : 2 ^ n % 2 = 0 := by
                    rw [show n = (n - 1) + 1 by lia, Nat.pow_succ, Nat.mul_mod_left]
                  lia
                have hdivLt : words32Nat ws9 / 2 ^ w < 2 ^ (n - w) :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; lia)
                have haddEq : words32Nat ws9 + (2 ^ w - words32Nat ws9 % 2 ^ w) =
                    (words32Nat ws9 / 2 ^ w + 1) * 2 ^ w := by
                  have hdm := Nat.div_add_mod (words32Nat ws9) (2 ^ w)
                  have hmlt := Nat.mod_lt (words32Nat ws9) (Nat.two_pow_pos w)
                  have hmul : (words32Nat ws9 / 2 ^ w + 1) * 2 ^ w =
                      2 ^ w * (words32Nat ws9 / 2 ^ w) + 2 ^ w := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
                  lia
                rw [haddEq, Nat.mul_div_cancel _ (Nat.two_pow_pos w)]
                lia
            have hout2N : (outPtr + 2#32).toNat = outPtr.toNat + 2 :=
              w32_add_nat_eq outPtr 2 (by lia)
            have hdivStep : (256 - (bitPos + w)) / w + 1 = (256 - bitPos) / w := by
              have hsub : 256 - bitPos = (256 - (bitPos + w)) + w := by lia
              rw [hsub, Nat.add_div_right _ (by lia)]
            obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, h7E, hlenR,
                hhwsR, hhalfR, hpresR⟩ :=
              ih (n - w) (by lia) (by lia) fuel' (by lia) cSh imSh (outPtr + 2#32) ws9'
                (bitPos + w) (cnt + 1) hws9'L huLe' (by lia) (by lia)
                (by rw [hout2N]; lia) (by rw [hout2N]; lia)
                (by rw [hout2N, hdivStep]; lia) (by rw [hout2N]; lia) hrdSh hpcSh hntSh hnpSh
                hldSh hspSh h3Sh h4Sh h7Sh h8Sh h9Sh
            refine ⟨_, cEnd, imEnd,
              by
                simp only [commProj_append, hcmZ, hcmP, hcmOdd, hcmES, hcmR]
                rfl,
              ct hpreSh hexR, hpcE, hntE, hnpE, hldE, hspE,
              by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using h7E,
              by
                simp only [List.length_cons]
                lia, ?_, ?_, ?_⟩
            · simp only [List.length_cons, List.map_cons]
              rw [readWnafHws_cons _ _ _ (by lia), hhwsR]
              congr 1
              rw [hhalfR outPtr hout2 (by lia) (by lia) (by lia), hhwOut]
            · intro a ha2 haHi haNotBuf haNotOut
              rw [hhalfR a ha2 haHi haNotBuf (by simp only [List.length_cons] at haNotOut; lia)]
              rw [hhalfES a ha2 haHi haNotBuf (by simp only [List.length_cons] at haNotOut; lia)]
              exact imemReadHalf_of_agreeOutside hagB haHi (by lia)
            · intro wIdx hNotBuf hNotOut
              rw [hpresR wIdx hNotBuf (by simp only [List.length_cons] at hNotOut; lia)]
              rw [hwordES wIdx hNotBuf (by simp only [List.length_cons] at hNotOut; lia)]
              exact hagB wIdx (by lia)
          · have hltHalf : words32Nat ws9 < 2 ^ (w - 1) := by
              have hpowLe : 2 ^ n ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by lia)
              have hevHalf : 2 ^ (w - 1) % 2 = 0 := by rcases hw with rfl | rfl <;> decide
              lia
            have hrawEq : words32Nat ws9 % 2 ^ w = words32Nat ws9 :=
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hltHalf
                (Nat.pow_le_pow_right (by decide) (by lia)))
            have hws9'Zero : words32Nat ws9' = 0 := by
              rw [hdivSh, hnatB, ite_eq_left (by rw [hrawEq]; exact hltHalf), hrawEq, Nat.sub_self,
                Nat.zero_div]
            have htailNil : wnafEncAux w fuel' (words32Nat ws9') (bitPos + w) = [] := by
              rw [hws9'Zero]
              cases fuel' <;> simp [wnafEncAux]
            rw [htailNil]
            obtain ⟨trZ2, cEnd, hcmZ2, hexZ2, hpcE, hntE, hnpE, hfrZ2⟩ :=
              wnaf_check_zero_exec cSh imSh ws9' hws9'L hrdSh hpcSh hntSh hnpSh hldSh hspSh
            rw [ite_eq_left hws9'Zero] at hpcE
            refine ⟨_, cEnd, imSh,
              by
                simp only [commProj_append, hcmZ, hcmP, hcmOdd, hcmES, hcmZ2]
                rfl,
              ct hpreSh hexZ2, hpcE, hntE, hnpE, hldSh,
              (hfrZ2 .x2 rfl).trans hspSh, (hfrZ2 .x7 rfl).trans h7Sh, by simp, ?_, ?_, ?_⟩
            · simp only [List.length_singleton, List.map_singleton]
              rw [readWnafHws_cons _ _ _ (by lia), hhwOut]
              rfl
            · intro a ha2 haHi haNotBuf haNotOut
              simp only [List.length_singleton] at haNotOut
              rw [hhalfES a ha2 haHi haNotBuf (by lia)]
              exact imemReadHalf_of_agreeOutside hagB haHi (by lia)
            · intro wIdx hNotBuf hNotOut
              simp only [List.length_singleton] at hNotOut
              rw [hwordES wIdx hNotBuf (by lia)]
              exact hagB wIdx (by lia)

/-- Exact `CoreIoExec 1` specification of `c1_wnaf_enc` (`0x054c` → `ret` at `0x0606`):
encodes the 8-word scalar `ws` at `srcPtr` into sparse wNAF halfwords at `outPtr` matching
`wnafEnc w (words32Nat ws)` and returns `a0 = (wnafEnc w (words32Nat ws)).length`. -/
theorem c1_wnaf_enc_exec (w baseIdx : Nat) (hw : w = 4 ∨ w = 6)
    (hbase : (w = 6 ∧ baseIdx = 0) ∨ (w = 4 ∧ baseIdx = 16))
    (c0 : CSt) (im0 : Imem) (outPtr srcPtr ra : W32) (ws : L32)
    (hwsL : ws.length = 8)
    (houtLo : megaImageBytes 1 ≤ outPtr.toNat) (hout2 : outPtr.toNat % 2 = 0)
    (houtHi : outPtr.toNat + 2 * (256 / w + 1) ≤ 0x0fe0) (houtDisj : 905 * 4 ≤ outPtr.toNat)
    (hsrc4 : srcPtr.toNat % 4 = 0) (hsrcHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsrcDisj : srcPtr.toNat + 32 ≤ (c1Slot 2).toNat ∨ (c1Slot 2).toNat + 32 ≤ srcPtr.toNat)
    (hsrcRd : readWords im0 srcPtr 8 = ws)
    (hsrcNotRa : srcPtr.toNat + 32 ≤ (c1Sp + 548#32).toNat ∨
      (c1Sp + 548#32).toNat + 4 ≤ srcPtr.toNat)
    (hpc : c0.pc = 0x54c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = outPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = w32 w) (h13 : getSReg c0 .x13 = w32 baseIdx) :
    let recs := wnafEnc w (words32Nat ws)
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x10 = w32 recs.length ∧
      recs.length ≤ 256 / w + 1 ∧
      readWnafHws im1 outPtr recs.length = recs.map (wnafRecHw baseIdx) ∧
      (∀ wIdx : BitVec 10, ¬ (896 ≤ wIdx.toNat ∧ wIdx.toNat < 905) →
        wIdx.toNat ≠ 1017 →
        ¬ (outPtr.toNat / 4 ≤ wIdx.toNat ∧
          wIdx.toNat < (outPtr.toNat + 2 * recs.length + 3) / 4) →
        im1.readWord wIdx = im0.readWord wIdx) := by
  dsimp only
  have hw1 : isWritableSReg .x1 = true := by decide
  have h548S : isMegaStackWordAddr 1 (c1Sp + 548#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h548L : isLocalWordAddr (c1Sp + 548#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h96S : isMegaStackWordAddr 1 (c1Sp + 96#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let imPro := im0.writeWord ((c1Sp + 548#32).extractLsb' 2 10) ra
  obtain ⟨cPro, trPro, hcmPro, hblkPro, hpcPro, hntPro, hnpPro, hspPro, h3Pro, h8Pro, h9Pro,
      h10Pro, h11Pro⟩ :=
    run_blk (P := fun s => getSReg s .x2 = c1Sp ∧ getSReg s .x3 = w32 baseIdx ∧
        getSReg s .x8 = outPtr ∧ getSReg s .x9 = w32 w ∧ getSReg s .x10 = c1Slot 2 ∧
        getSReg s .x11 = srcPtr)
      (imF := imPro) (pc' := 0x558#32) cert_wnafPro hpc hnt hnp hld
      (pre_sw hsp (i64w 548 548#32) h548S fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩)
      (by decide) (by
        dsimp only [wnafProOps]
        apply ev_sw hsp (i64w 548 548#32) hra
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_addi (v := c1Slot 2) (by sreg) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg⟩)
  have hldPro : MegaImemLoaded 1 imPro := megaImemLoaded_writeWord_stack hld h548S
  have hagPro : imemAgreeOutside im0 imPro 1017 1018 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 548#32) (by decide) (by decide) (by decide)
  have hjCp := coreIoExec_jal_tgt 1 0x558 .x1 (0x4b8 - 0x558) 2 0x4b8#32 0x55a#32 cert_wnafCopyJ
    (by decide) (by decide) (by decide) cPro imPro hpcPro hntPro hnpPro hldPro
  let cJCp := { setSReg cPro .x1 0x55a#32 with pc := 0x4b8#32 }
  have hsrcRdPro : readWords imPro srcPtr 8 = ws := by
    rw [← hsrcRd]
    exact readWords_eq_of_agreeOutside hagPro hsrcHi hsrc4
      (by rcases hsrcNotRa with h1 | h2
          · exact Or.inl (by simp [c1Sp] at h1; lia)
          · exact Or.inr (by simp [c1Sp] at h2; lia))
  obtain ⟨trCp, cCp, imCp, hcmCp, hexCp, hpcCp, hntCp, hnpCp, hldCp, hagCp, hrdCp, hfrCp⟩ :=
    c1_copy8_exec cJCp imPro (c1Slot 2) srcPtr 0x55a#32 ws hwsL rfl
      (by simp only [cJCp, setSReg_trapped, hntPro])
      (by simp only [cJCp, setSReg_pendingWb, hnpPro]) hldPro
      (by simp only [cJCp, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by dsimp only [cJCp]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10Pro])
      (by dsimp only [cJCp]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11Pro])
      hsrc4 hsrcHi hsrcRdPro (by decide) (by decide) (by decide)
      (Or.inr (by rcases hsrcDisj with h1 | h2; exact Or.inr h1; exact Or.inl h2))
  have hspCp : getSReg cCp .x2 = c1Sp :=
    (hfrCp .x2 (by decide) (by decide) (by decide) (by decide)).trans
      (by dsimp only [cJCp]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspPro])
  have h3Cp : getSReg cCp .x3 = w32 baseIdx :=
    (hfrCp .x3 (by decide) (by decide) (by decide) (by decide)).trans
      (by dsimp only [cJCp]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h3Pro])
  have h8Cp : getSReg cCp .x8 = outPtr :=
    (hfrCp .x8 (by decide) (by decide) (by decide) (by decide)).trans
      (by dsimp only [cJCp]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h8Pro])
  have h9Cp : getSReg cCp .x9 = w32 w :=
    (hfrCp .x9 (by decide) (by decide) (by decide) (by decide)).trans
      (by dsimp only [cJCp]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h9Pro])
  let imPC := imCp.writeWord ((c1Sp + 96#32).extractLsb' 2 10) 0#32
  obtain ⟨cPC, trPC, hcmPC, hblkPC, hpcPC, hntPC, hnpPC, hspPC, h3PC, h4PC, h7PC, h8PC, h9PC⟩ :=
    run_blk (P := fun s => getSReg s .x2 = c1Sp ∧ getSReg s .x3 = w32 baseIdx ∧
        getSReg s .x4 = w32 0 ∧ getSReg s .x7 = w32 0 ∧ getSReg s .x8 = outPtr ∧
        getSReg s .x9 = w32 w)
      (imF := imPC) (pc' := 0x560#32) cert_wnafPostCopy hpcCp hntCp hnpCp hldCp
      (pre_sw hspCp (i64w 96 96#32) h96S fun _ => ⟨trivial, trivial, trivial⟩) (by decide) (by
        dsimp only [wnafPostCopyOps]
        apply ev_sw hspCp (i64w 96 96#32) (gr_x0 _)
        apply ev_addi (v := w32 0) (gr_x0 _) (by decide)
        apply ev_addi (v := w32 0) (gr_x0 _) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg⟩)
  have hldPC : MegaImemLoaded 1 imPC := megaImemLoaded_writeWord_stack hldCp h96S
  have hagPC : imemAgreeOutside imCp imPC 904 905 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 96#32) (by decide) (by decide) (by decide)
  have hrd9 : readWords imPC (c1Slot 2) 9 = ws ++ [0#32] := by
    rw [readWords_append imPC (c1Slot 2) 8 1 (by decide)]
    have h8eq : readWords imPC (c1Slot 2) 8 = ws := by
      rw [readWords_eq_of_agreeOutside hagPC (by decide) (by decide) (Or.inl (by decide)), hrdCp]
    have h1eq : readWords imPC (c1Slot 2 + 32#32) 1 = [0#32] := by
      rw [readWords_cons imPC (c1Slot 2 + 32#32) 0 (by decide),
        show c1Slot 2 + 32#32 = c1Sp + 96#32 by decide]
      exact congrArg (· :: []) (WordMem.readWord_writeWord_same _ _ _)
    rw [h8eq, h1eq]
  have hnat9 : words32Nat (ws ++ [0#32]) = words32Nat ws := by
    rw [words32Nat_append]
    simp [words32Nat]
  obtain ⟨trLp, cLp, imLp, hcmLp, hexLp, hpcLp, hntLp, hnpLp, hldLp, hspLp, h7Lp, hlenLp,
      hhwsLp, _, hpresLp⟩ :=
    wnaf_loop_exec w baseIdx hw hbase 256 (Nat.le_refl _) 260 (by decide) cPC imPC outPtr
      (ws ++ [0#32]) 0 0 (by simp [hwsL])
      (by rw [hnat9]; exact Nat.le_of_lt (by simpa [hwsL] using words32Nat_lt ws))
      (by decide) (by rcases hw with rfl | rfl <;> decide) houtLo hout2 (by simpa using houtHi)
      houtDisj hrd9 hpcPC hntPC hnpPC hldPC hspPC h3PC h4PC h7PC h8PC h9PC
  rw [hnat9] at h7Lp hlenLp hhwsLp hpresLp
  have hraLp : imLp.readWord ((c1Sp + 548#32).extractLsb' 2 10) = ra := by
    have hi : ((c1Sp + 548#32).extractLsb' 2 10).toNat = 1017 := by decide
    have houtLt : (outPtr.toNat + 2 * (wnafEnc w (words32Nat ws)).length + 3) / 4 ≤ 1016 := by
      have : (wnafEnc w (words32Nat ws)).length ≤ 256 / w + 1 := by simpa [wnafEnc] using hlenLp
      lia
    rw [hpresLp _ (by rw [hi]; lia)
      (by rw [hi]; simpa [wnafEnc] using show ¬ (outPtr.toNat / 4 ≤ 1017 ∧
        1017 < (outPtr.toNat + 2 * (wnafEnc w (words32Nat ws)).length + 3) / 4) by lia)]
    rw [hagPC _ (Or.inr (by rw [hi]; lia)), hagCp _ (Or.inr (by rw [hi]; decide))]
    exact WordMem.readWord_writeWord_same _ _ _
  obtain ⟨cEpi, trEpi, hcmEpi, hblkEpi, hpcEpi, hntEpi, hnpEpi, h1Epi, h2Epi, h10Epi⟩ :=
    run_blk (P := fun s => getSReg s .x1 = ra ∧ getSReg s .x2 = c1Sp ∧
        getSReg s .x10 = w32 (wnafEnc w (words32Nat ws)).length)
      (imF := imLp) (pc' := 0x606#32) cert_wnafEpi hpcLp hntLp hnpLp hldLp
      (pre_bin_skip fun _ => pre_lw (by sreg) (i64w 548 548#32) h548L fun _ => trivial)
      (by decide) (by
        dsimp only [wnafEpiOps]
        apply ev_add (v := w32 (wnafEnc w (words32Nat ws)).length) (gr_x0 _) h7Lp
          (by rw [BitVec.zero_add, Nat.zero_add]; rfl)
        apply ev_lw (by sreg) (i64w 548 548#32) hraLp
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg⟩)
  have hret := coreIoExec_jalr 1 0x606 .x1 cert_wnafRet cEpi imLp hpcEpi hntEpi hnpEpi hldLp
    (by rw [h1Epi]; exact hraEv)
  refine ⟨_, { cEpi with pc := getSReg cEpi .x1 }, imLp,
    by
      simp only [commProj_append, hcmPro, hcmCp, hcmPC, hcmLp, hcmEpi]
      rfl,
    ct (ct (ct (ct (ct (ct hblkPro hjCp) hexCp) hblkPC) hexLp) hblkEpi) hret,
    h1Epi, hntEpi, hnpEpi, hldLp,
    by rw [getSReg_with_pc]; exact h2Epi, by rw [getSReg_with_pc]; exact h10Epi,
    by simpa [wnafEnc] using hlenLp, by simpa [wnafEnc] using hhwsLp, ?_⟩
  intro wIdx hNotBuf hNotRa hNotOut
  have h896 : (c1Slot 2).toNat / 4 = 896 := by decide
  rw [h896] at hagCp
  rw [hpresLp wIdx hNotBuf (by simpa [wnafEnc] using hNotOut),
    hagPC wIdx (by lia), hagCp wIdx (by lia), hagPro wIdx (by lia)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
