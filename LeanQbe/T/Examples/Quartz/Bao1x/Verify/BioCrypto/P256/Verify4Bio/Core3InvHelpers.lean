/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3ModN
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvFg
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvDeMod
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.WnafInvMath

/-!
# Core 3 Unified Inverter Sub-Loops & Epilogue (`P256.Verify4Bio.Core3InvHelpers`)

Helper `CoreIoExec 3` theorems for the sub-loops and exit path of `inv_var_unified`:
1. `c3_iv_g_or_loop_exec` (`0x400..0x410`): OR-reduction checking `words32Int gs = 0`.
2. `c3_iv_trim_loop_exec` (`0x4d2..0x524`): adaptive `n_fg` shrinking loop preserving
   `words32Int` and tight magnitude bounds.
3. `c3_iv_sh30_loop_exec` (`0x560..0x56c`): repeated `shift_left_30_mod` scaling loop.
4. `c3_iv_exit_exec` (`0x540..0x594`): sign-fix (`f = -1 → d := M - d`), shift to 20 batches,
   final `fe_mul_mod_n` (`mode = 0`) or `c3_copy_w` (`mode = 1`), and stack epilogue.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
     readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

private theorem mp0 {cid c im p} : MegaBlockPre cid [] c im p = True := rfl
private theorem mpC {cid pc op sz r c im p} :
    MegaBlockPre cid ((pc, op, sz) :: r) c im p =
      (MegaMiniPre cid op c p ∧
       let q := execMegaMini op sz c im p
       MegaBlockPre cid r q.1 q.2.1 q.2.2.1) := rfl
private theorem mpB {cid b d r1 r2 c p} : MegaMiniPre cid (.bin b d r1 r2) c p = True := rfl
private theorem mpI {cid i d r1 v c p} : MegaMiniPre cid (.imm i d r1 v) c p = True := rfl
private theorem mpL {cid d b o c p} :
    MegaMiniPre cid (.lw d b o) c p = isLocalWordAddr (getSReg c b + o.toBitVec.setWidth 32) :=
  rfl
private theorem mpS {cid s b o c p} :
    MegaMiniPre cid (.sw s b o) c p =
      isMegaStackWordAddr cid (getSReg c b + o.toBitVec.setWidth 32) := rfl
private theorem ev0 {c im p} : evalMegaBlock [] c im p = (c, im, p, []) := rfl
private theorem evC {pc op sz r c im p} :
    evalMegaBlock ((pc, op, sz) :: r) c im p =
      let q := execMegaMini op sz c im p
      let t := evalMegaBlock r q.1 q.2.1 q.2.2.1
      (t.1, t.2.1, t.2.2.1, (w32 pc, q.2.2.2) :: t.2.2.2) := rfl
private theorem exB {b d r1 r2 sz c im p} :
    execMegaMini (.bin b d r1 r2) sz c im p =
      ({ setSReg c d (evalMegaBinOp b (getSReg c r1) (getSReg c r2))
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exI {i d r1 v sz c im p} :
    execMegaMini (.imm i d r1 v) sz c im p =
      ({ setSReg c d (evalMegaImmOp c.pc i (getSReg c r1) v)
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exL {d b o sz c im p} :
    execMegaMini (.lw d b o) sz c im p =
      ({ setSReg c d (im.readWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10))
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exS {s b o sz c im p} :
    execMegaMini (.sw s b o) sz c im p =
      ({ c with pc := c.pc + w32 sz },
       im.writeWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10) (getSReg c s),
       p, .pure) := rfl
private theorem ebA {a b} : evalMegaBinOp .add a b = a + b := rfl
private theorem ebS {a b} : evalMegaBinOp .sub a b = a - b := rfl
private theorem ebO {a b} : evalMegaBinOp .or a b = (a ||| b) := rfl
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl
private theorem eiSl {pc a v} : evalMegaImmOp pc .slli a v = a <<< v.toBitVec.toNat := rfl
private theorem eiSa {pc a v} :
    evalMegaImmOp pc .srai a v = a.sshiftRight v.toBitVec.toNat := rfl
private theorem eiU {pc a v} :
    evalMegaImmOp pc .auipc a v = pc + ((v.toBitVec.setWidth 32) <<< 12) := rfl


/-! ## 1. Pure Address, BitVec & `words32Int` Helpers -/

private theorem c3iv_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c3iv_w32_toNat {k : Nat} (hk : k < 2 ^ 32) : (w32 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem c3iv_add_sub4 (p : W32) (k : Nat) (hk : 1 ≤ k) (hhi : 4 * k < 2 ^ 32) :
    p + w32 (4 * k) + (-4 : Int64).toBitVec.setWidth 32 = p + w32 (4 * (k - 1)) := by
  rw [BitVec.add_assoc]
  refine congrArg (p + ·) (BitVec.eq_of_toNat_eq ?_)
  have h4 : ((-4 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 4 := by decide
  rw [BitVec.toNat_add, h4, c3iv_w32_toNat hhi, c3iv_w32_toNat (by lia)]
  have heq : 4 * k + (2 ^ 32 - 4) = 4 * (k - 1) + 2 ^ 32 := by lia
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]

private theorem c3iv_extract_add (p : W32) (off : Nat) (h4 : p.toNat % 4 = 0)
    (hoff4 : off % 4 = 0) (hhi : p.toNat + off < 0x1000) :
    ((p + w32 off).extractLsb' 2 10).toNat = p.toNat / 4 + off / 4 := by
  rw [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, c3iv_w32_toNat (by lia)]
  lia

private theorem c3iv_sp_local (sp : W32) (off : Nat) (hsp4 : sp.toNat % 4 = 0)
    (hoff4 : off % 4 = 0) (hhi : sp.toNat + off + 4 ≤ 0x1000) :
    isLocalWordAddr (sp + w32 off) := by
  have hn : (sp + w32 off).toNat = sp.toNat + off := by
    rw [BitVec.toNat_add, c3iv_w32_toNat (by lia)]; lia
  exact ⟨by lia, by lia⟩

private theorem c3iv_w32_ne_zero {k : Nat} (hk1 : 1 ≤ k) (hkLt : k < 2 ^ 32) :
    w32 k ≠ 0#32 := by
  intro h0
  have := congrArg BitVec.toNat h0
  rw [c3iv_w32_toNat hkLt, show (0#32).toNat = 0 from rfl] at this
  lia

theorem c3iv_addr_local (p : W32) (off : Nat) (_hlo : megaImageBytes 3 ≤ p.toNat)
    (h4 : p.toNat % 4 = 0) (hoff4 : off % 4 = 0) (hhi : p.toNat + off + 4 ≤ 0x1000) :
    isLocalWordAddr (p + w32 off) := by
  have hn : (p + w32 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  exact ⟨by lia, by lia⟩

theorem c3iv_addr_stack (p : W32) (off : Nat) (hlo : megaImageBytes 3 ≤ p.toNat)
    (h4 : p.toNat % 4 = 0) (hoff4 : off % 4 = 0) (hhi : p.toNat + off + 4 ≤ 0x1000) :
    isMegaStackWordAddr 3 (p + w32 off) := by
  have hn : (p + w32 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  exact ⟨by lia, by lia, by lia⟩

theorem c3iv_dec1_nat (k : Nat) :
    w32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 k := by
  have h1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

theorem c3iv_sub4_addr (p : W32) (hlo : 4 ≤ p.toNat) :
    p + (-4 : Int64).toBitVec.setWidth 32 = w32 (p.toNat - 4) := by
  have h4 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  rw [h4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := p.isLt
  lia

theorem c3iv_all_zero_iff_words32Int_zero (ws : L32) (hne : ws ≠ []) :
    (∀ w ∈ ws, w = 0#32) ↔ words32Int ws = 0 := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton, forall_eq, words32Int]
      constructor
      · rintro rfl; rfl
      · intro h; have h1 := bv32_toInt_ofInt_eq h; simpa using h1
    | cons b tl2 =>
      rw [words32Int_cons_ne_nil a (List.cons_ne_nil _ _)]
      have hih := ih (List.cons_ne_nil _ _)
      constructor
      · intro hall
        have ha : a = 0#32 := hall a (List.Mem.head ..)
        have htl : words32Int (b :: tl2) = 0 :=
          hih.mp (fun w hw => hall w (List.Mem.tail _ hw))
        rw [ha, htl]; rfl
      · intro h0 w hw
        have haLt := a.isLt
        have ha0 : a.toNat = 0 := by lia
        have htl0 : words32Int (b :: tl2) = 0 := by lia
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact BitVec.eq_of_toNat_eq (by simpa using ha0)
        · exact hih.mpr htl0 w hw'

theorem c3iv_words32Int_head_of_unit (ws : L32) (hne : ws ≠ []) {v : Int}
    (hv : v = 1 ∨ v = -1) (h : words32Int ws = v) :
    (ws.head hne).toInt = v := by
  rcases ws with _ | ⟨a, tl⟩; · exact absurd rfl hne
  cases tl with
  | nil => simpa [words32Int] using h
  | cons b tl2 =>
    rw [words32Int_cons_ne_nil a (List.cons_ne_nil _ _)] at h
    have haLt := a.isLt
    have hb := bv32_toInt_eq a
    rcases hv with rfl | rfl
    · have ha1 : a.toNat = 1 := by lia
      simp only [List.head_cons]; rw [hb, ha1]; decide
    · have haF : a.toNat = 2 ^ 32 - 1 := by lia
      simp only [List.head_cons]; rw [hb, haF]; decide

theorem c3iv_words32Int_bound_of_len_le7 (ws : L32) (hle : ws.length ≤ 7) :
    -(2 ^ 223 : Int) ≤ words32Int ws ∧ words32Int ws < 2 ^ 223 := by
  have hgen : ∀ (l : L32) (hne : l ≠ []),
      -(2 ^ (32 * l.length - 1) : Int) ≤ words32Int l ∧
      words32Int l < 2 ^ (32 * l.length - 1) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a tl ih =>
      intro _
      cases tl with
      | nil => simpa [words32Int] using bv32_toInt_bounds a
      | cons b tl2 =>
        have hih := ih (List.cons_ne_nil _ _)
        rw [words32Int_cons_ne_nil a (List.cons_ne_nil _ _)]
        have haLt := a.isLt
        have hlen : (a :: b :: tl2).length = (b :: tl2).length + 1 := rfl
        have hpow : (2 : Int) ^ (32 * (a :: b :: tl2).length - 1) =
            2 ^ 32 * 2 ^ (32 * (b :: tl2).length - 1) := by
          rw [hlen, show 32 * ((b :: tl2).length + 1) - 1 = 32 + (32 * (b :: tl2).length - 1) by
            simp; lia, Int.pow_add]
        rw [hpow]; lia
  rcases ws with _ | ⟨a, tl⟩
  · simp [words32Int]
  · have h1 := hgen (a :: tl) (List.cons_ne_nil _ _)
    have hexp : 32 * (a :: tl).length - 1 ≤ 223 := by lia
    have hpow : (2 : Int) ^ (32 * (a :: tl).length - 1) ≤ (2 : Int) ^ 223 := by
      have hN : (2 : Nat) ^ (32 * (a :: tl).length - 1) ≤ 2 ^ 223 :=
        Nat.pow_le_pow_right (by decide) hexp
      exact_mod_cast hN
    lia

theorem c3iv_words32Int_append_zero (ws : L32) :
    words32Int (ws ++ [0#32]) = (words32Nat ws : Int) := by
  induction ws with
  | nil => rfl
  | cons a tl ih =>
    rw [List.cons_append, words32Int_cons_ne_nil a (List.append_ne_nil_of_right_ne_nil _
      (List.cons_ne_nil _ _)),
      ih, words32Nat_cons]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl]

/-! ## 2. OR-Reduction Loop Checking `g == 0` (`0x400..0x410`) -/

private noncomputable def c3IvOrInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x402, .lw .x12 .x2 240, 2), (0x404, .bin .add .x13 .x0 .x2, 2)]

private noncomputable def c3IvOrStepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x406, .lw .x15 .x13 0, 2), (0x408, .bin .or .x14 .x14 .x15, 2),
   (0x40a, .imm .addi .x13 .x13 4, 2), (0x40c, .imm .addi .x12 .x12 (-1), 2)]

private theorem cert_ivBrGnz : checkBranchAt 3 0x400 1 .x14 .x0 16 2 = true := by decide
private theorem cert_ivOrInit : decodeMegaBlock 3 0x402 2 = some c3IvOrInitOps := by decide
private theorem cert_ivOrStep : decodeMegaBlock 3 0x406 4 = some c3IvOrStepOps := by decide
private theorem cert_ivOrBr : checkBranchAt 3 0x40e 1 .x12 .x0 (-8) 2 = true := by decide

private theorem c3_iv_or_scan_exec (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (p acc : W32) (ws : L32),
      ws.length = n →
      c0.pc = 0x406#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x12 = w32 n → getSReg c0 .x13 = p → getSReg c0 .x14 = acc →
      megaImageBytes 3 ≤ p.toNat → p.toNat % 4 = 0 → p.toNat + 4 * n ≤ 0x1000 →
      readWords im0 p n = ws →
      ∃ tr c1 orOut,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x410#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
        getSReg c1 .x14 = orOut ∧
        (orOut = 0#32 ↔ acc = 0#32 ∧ ∀ w ∈ ws, w = 0#32) ∧
        getSReg c1 .x2 = getSReg c0 .x2 ∧
        getSReg c1 .x26 = getSReg c0 .x26 ∧ getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction n with
  | zero => lia
  | succ m ih =>
    intro c0 im0 p acc ws hwsL hpc hnt hnp hld h12 h13 h14 hpLo hp4 hpHi hpRd
    rcases ws with _ | ⟨w0, wsTl⟩; · simp at hwsL
    have hwsTlL : wsTl.length = m := by simpa using hwsL
    have hw0Rd : im0.readWord (p.extractLsb' 2 10) = w0 := by
      have h := congrArg List.head? hpRd; rw [readWords_cons im0 p m (by lia)] at h; simpa using h
    have hwTlRd : readWords im0 (p + 4#32) m = wsTl := by
      have h := congrArg List.tail hpRd; rw [readWords_cons im0 p m (by lia)] at h; simpa using h
    have hpLoc : isLocalWordAddr p := by
      have h := c3iv_addr_local p 0 hpLo hp4 (by decide) (by lia); simpa using h
    let rS := evalMegaBlock c3IvOrStepOps c0 im0 []
    have hblkS := coreIoExec_of_megaBlock 3 4 0x406 c3IvOrStepOps cert_ivOrStep c0 im0 []
      hpc hnt hnp hld (by simp only [c3IvOrStepOps, mpC, mp0, mpB, mpI, mpL, h13,
                i64w (0 : Int64) 0#32, BitVec.add_zero, hpLoc, and_self])
    dsimp only at hblkS
    have hpcS : rS.1.pc = 0x40e#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntS : rS.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpS : rS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregS : getSReg rS.1 .x12 = w32 m ∧ getSReg rS.1 .x13 = p + 4#32 ∧
        getSReg rS.1 .x14 = (acc ||| w0) := by
      simp only [rS, c3IvOrStepOps, evC, ev0, exB, exI, exL, ebO, eiA,
          getSReg_with_pc, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
          ↓reduceIte, h12, h13, h14, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32,
          BitVec.add_zero, hw0Rd, c3iv_dec1_nat, and_self]
    have h2S : getSReg rS.1 .x2 = getSReg c0 .x2 :=
      c3_evalMegaBlock_preserves_reg .x2 c3IvOrStepOps (by decide) c0 im0
    have h26S : getSReg rS.1 .x26 = getSReg c0 .x26 :=
      c3_evalMegaBlock_preserves_reg .x26 c3IvOrStepOps (by decide) c0 im0
    have h27S : getSReg rS.1 .x27 = getSReg c0 .x27 :=
      c3_evalMegaBlock_preserves_reg .x27 c3IvOrStepOps (by decide) c0 im0
    have hor0 : (acc ||| w0) = 0#32 ↔ acc = 0#32 ∧ w0 = 0#32 := by
      constructor
      · intro h
        constructor
        · apply BitVec.eq_of_getLsbD_eq; intro i _
          have hi0 := congrArg (fun x => x.getLsbD i) h
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi0 ⊢
          exact hi0.1
        · apply BitVec.eq_of_getLsbD_eq; intro i _
          have hi0 := congrArg (fun x => x.getLsbD i) h
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi0 ⊢
          exact hi0.2
      · rintro ⟨rfl, rfl⟩; rfl
    have hbr := coreIoExec_branch_tgt 3 0x40e 1 .x12 .x0 (-8) 2 0x406#32 0x410#32 cert_ivOrBr
      (by decide) (by decide) (by decide) rS.1 im0 hpcS hntS hnpS hld
    cases m with
    | zero =>
      cases wsTl
      · have hcF : branchCond 1 (getSReg rS.1 .x12) (getSReg rS.1 .x0) = false := by
          rw [hregS.1, c3iv_getSReg_x0]; rfl
        have hbr' : CoreIoExec 3 [(0x40e#32, .pure)] (fun c im => c = rS.1 ∧ im = im0)
            (fun c im => c = { rS.1 with pc := 0x410#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
        refine ⟨_, { rS.1 with pc := 0x410#32 }, acc ||| w0, ?_,
          (hblkS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbr',
          rfl, hntS, hnpS, by rw [getSReg_with_pc]; exact hregS.2.2,
          by simp [hor0],
          by rw [getSReg_with_pc]; exact h2S,
          by rw [getSReg_with_pc]; exact h26S,
          by rw [getSReg_with_pc]; exact h27S⟩
        simp only [commProj_append,
          c3_commProj_evalMegaBlock_free c3IvOrStepOps (by decide),
          show commProj [(0x40e#32, .pure)] = [] from rfl, List.nil_append]
      · simp at hwsTlL
    | succ m' =>
      have hcT : branchCond 1 (getSReg rS.1 .x12) (getSReg rS.1 .x0) = true := by
        rw [hregS.1, c3iv_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; lia
      have hbr' : CoreIoExec 3 [(0x40e#32, .pure)] (fun c im => c = rS.1 ∧ im = im0)
          (fun c im => c = { rS.1 with pc := 0x406#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hp4N : (p + 4#32).toNat = p.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      obtain ⟨trR, c1, orOut, hcmR, hexR, hpc1, hnt1, hnp1, h14_1, hiffR, h2_1, h26_1, h27_1⟩ :=
        ih (by lia) (by lia) { rS.1 with pc := 0x406#32 } im0 (p + 4#32) (acc ||| w0) wsTl
          hwsTlL rfl hntS hnpS hld
          (by rw [getSReg_with_pc]; exact hregS.1)
          (by rw [getSReg_with_pc]; exact hregS.2.1)
          (by rw [getSReg_with_pc]; exact hregS.2.2)
          (by lia) (by lia) (by lia) hwTlRd
      refine ⟨_, c1, orOut, ?_,
        ((hblkS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, h14_1, ?_,
        h2_1.trans (by rw [getSReg_with_pc]; exact h2S),
        h26_1.trans (by rw [getSReg_with_pc]; exact h26S),
        h27_1.trans (by rw [getSReg_with_pc]; exact h27S)⟩
      · simp only [commProj_append,
          c3_commProj_evalMegaBlock_free c3IvOrStepOps (by decide),
          show commProj [(0x40e#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · rw [hiffR, hor0]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'; exact h2; exact h3 w hw'
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2 w0 (List.Mem.head ..)⟩, fun w hw => h2 w (List.Mem.tail _ hw)⟩

theorem c3_iv_g_or_loop_exec (c0 : CSt) (im0 : Imem) (sp : W32) (nFg : Nat) (gs : L32)
    (hn1 : 1 ≤ nFg) (hn8 : nFg ≤ 8) (hgsL : gs.length = nFg + 1)
    (hspLo : megaImageBytes 3 ≤ sp.toNat) (hsp4 : sp.toNat % 4 = 0)
    (hspHi : sp.toNat + 288 ≤ 0x1000)
    (hgRd : readWords im0 sp (nFg + 1) = gs)
    (hnfgRd : im0.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg)
    (h14 : gs.getLast? = some (getSReg c0 .x14))
    (hpc : c0.pc = 0x400#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp) :
    ∃ tr c1 orOut,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = 0x410#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x14 = orOut ∧
      (orOut = 0#32 ↔ words32Int gs = 0) ∧
      getSReg c1 .x2 = sp ∧
      getSReg c1 .x26 = getSReg c0 .x26 ∧ getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hgsNe : gs ≠ [] := fun h => by simp [h] at hgsL
  have hlastMem : getSReg c0 .x14 ∈ gs := by
    rw [List.getLast?_eq_some_getLast hgsNe] at h14
    injection h14 with h14'
    rw [← h14']; exact List.getLast_mem hgsNe
  have hbr := coreIoExec_branch_tgt 3 0x400 1 .x14 .x0 16 2 0x410#32 0x402#32 cert_ivBrGnz
    (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  by_cases htop0 : getSReg c0 .x14 = 0#32
  · have hcF : branchCond 1 (getSReg c0 .x14) (getSReg c0 .x0) = false := by
      rw [htop0, c3iv_getSReg_x0]; rfl
    have hbr' : CoreIoExec 3 [(0x400#32, .pure)] (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = { c0 with pc := 0x402#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
    have h240Loc : isLocalWordAddr (sp + 240#32) :=
      c3iv_addr_local sp 240 hspLo hsp4 (by decide) (by lia)
    let rI := evalMegaBlock c3IvOrInitOps { c0 with pc := 0x402#32 } im0 []
    have hblkI := coreIoExec_of_megaBlock 3 2 0x402 c3IvOrInitOps cert_ivOrInit
      { c0 with pc := 0x402#32 } im0 [] rfl hnt hnp hld
      (by simp only [c3IvOrInitOps, mpC, mp0, mpB, mpL, getSReg_with_pc, hsp,
              i64w (240 : Int64) 240#32, h240Loc, and_self])
    dsimp only at hblkI
    have hpcI : rI.1.pc = 0x406#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregI : getSReg rI.1 .x12 = w32 nFg ∧ getSReg rI.1 .x13 = sp ∧
        getSReg rI.1 .x14 = 0#32 := by
      simp only [rI, c3IvOrInitOps, evC, ev0, exB, exL, ebA, getSReg_with_pc,
          getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, reduceCtorEq,
          ↓reduceIte, c3iv_getSReg_x0, BitVec.zero_add, hsp, i64w (240 : Int64) 240#32,
          hnfgRd, htop0, and_self]
    have h2I : getSReg rI.1 .x2 = sp := by
      rw [c3_evalMegaBlock_preserves_reg .x2 c3IvOrInitOps (by decide), getSReg_with_pc, hsp]
    have h26I : getSReg rI.1 .x26 = getSReg c0 .x26 := by
      rw [c3_evalMegaBlock_preserves_reg .x26 c3IvOrInitOps (by decide), getSReg_with_pc]
    have h27I : getSReg rI.1 .x27 = getSReg c0 .x27 := by
      rw [c3_evalMegaBlock_preserves_reg .x27 c3IvOrInitOps (by decide), getSReg_with_pc]
    have hgsSplit : gs = gs.take nFg ++ [0#32] := by
      have htk := List.take_append_drop nFg gs
      have hdrop : gs.drop nFg = [getSReg c0 .x14] := by
        have hlen : (gs.drop nFg).length = 1 := by simp [hgsL]
        rcases hd : gs.drop nFg with _ | ⟨x, _ | _⟩ <;> try (simp [hd] at hlen)
        have hx : x = gs.getLast hgsNe := by
          have := congrArg List.getLast? htk
          simp only [hd, List.getLast?_append, List.getLast?_singleton] at this
          rw [List.getLast?_eq_some_getLast hgsNe] at this
          exact Option.some.inj this
        rw [List.getLast?_eq_some_getLast hgsNe] at h14
        rw [hx, ← Option.some.inj h14]
      rw [hdrop, htop0] at htk; exact htk.symm
    have htakeRd : readWords im0 sp nFg = gs.take nFg := by
      have h := readWords_append im0 sp nFg 1 (by lia)
      rw [hgRd] at h
      have hlen : (readWords im0 sp nFg).length = nFg := readWords_length ..
      have h1 := congrArg (List.take nFg) h
      rw [List.take_left' hlen] at h1
      exact h1.symm
    obtain ⟨trS, c1, orOut, hcmS, hexS, hpc1, hnt1, hnp1, h14_1, hiffS, h2_1, h26_1, h27_1⟩ :=
      c3_iv_or_scan_exec nFg hn1 hn8 rI.1 im0 sp 0#32 (gs.take nFg) (by simp [hgsL])
        hpcI hntI hnpI hld hregI.1 hregI.2.1 hregI.2.2 hspLo hsp4 (by lia) htakeRd
    refine ⟨_, c1, orOut, ?_,
      ((hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexS,
      hpc1, hnt1, hnp1, h14_1, ?_, h2_1.trans h2I, h26_1.trans h26I, h27_1.trans h27I⟩
    · simp only [commProj_append, show commProj [(0x400#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3IvOrInitOps (by decide), hcmS, List.nil_append]
    · rw [hiffS, ← c3iv_all_zero_iff_words32Int_zero gs hgsNe]
      constructor
      · rintro ⟨_, htk⟩ w hw
        rw [hgsSplit] at hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact htk w hw1
        · simpa using hw2
      · intro hall; exact ⟨rfl, fun w hw => hall w (List.mem_of_mem_take hw)⟩
  · have hcT : branchCond 1 (getSReg c0 .x14) (getSReg c0 .x0) = true := by
      rw [c3iv_getSReg_x0]; simp only [branchCond, bne_iff_ne]; exact htop0
    have hbr' : CoreIoExec 3 [(0x400#32, .pure)] (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = { c0 with pc := 0x410#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
    refine ⟨_, { c0 with pc := 0x410#32 }, getSReg c0 .x14, rfl, hbr', rfl, hnt, hnp,
      by rw [getSReg_with_pc], ?_, by rw [getSReg_with_pc]; exact hsp,
      by rw [getSReg_with_pc], by rw [getSReg_with_pc]⟩
    rw [← c3iv_all_zero_iff_words32Int_zero gs hgsNe]
    exact ⟨fun h => absurd h htop0, fun hall => absurd (hall _ hlastMem) htop0⟩

/-! ## 3. Adaptive `n_fg` Trim Loop (`0x4d2..0x524`) -/

private noncomputable def c3IvTrimInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4d2, .lw .x5 .x2 240, 2), (0x4d4, .lw .x11 .x2 224, 2)]
private noncomputable def c3IvTrimLi1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x4d6, .imm .addi .x13 .x0 1, 2)]
private noncomputable def c3IvTrimF1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x4dc, .imm .slli .x12 .x5 2, 4), (0x4e0, .bin .add .x13 .x11 .x12, 4),
   (0x4e4, .lw .x14 .x13 0, 2), (0x4e6, .lw .x15 .x13 (-4), 4),
   (0x4ea, .imm .srai .x6 .x15 31, 4)]
private noncomputable def c3IvTrimF2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x4f2, .imm .srai .x6 .x15 15, 4), (0x4f6, .imm .srai .x6 .x6 15, 4)]
private noncomputable def c3IvTrimG1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x4fe, .bin .add .x13 .x2 .x12, 4), (0x502, .lw .x14 .x13 0, 2),
   (0x504, .lw .x15 .x13 (-4), 4), (0x508, .imm .srai .x6 .x15 31, 4)]
private noncomputable def c3IvTrimG2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x510, .imm .srai .x6 .x15 15, 4), (0x514, .imm .srai .x6 .x6 15, 4)]
private noncomputable def c3IvTrimDecOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x51c, .imm .addi .x5 .x5 (-1), 2)]
private noncomputable def c3IvTrimDoneOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x520, .sw .x5 .x2 240, 2)]

private theorem cert_trimInit : decodeMegaBlock 3 0x4d2 2 = some c3IvTrimInitOps := by decide
private theorem cert_trimLi1 : decodeMegaBlock 3 0x4d6 1 = some c3IvTrimLi1Ops := by decide
private theorem cert_trimBrLe : checkBranchAt 3 0x4d8 3 .x13 .x5 72 4 = true := by decide
private theorem cert_trimF1 : decodeMegaBlock 3 0x4dc 5 = some c3IvTrimF1Ops := by decide
private theorem cert_trimBrF1 : checkBranchAt 3 0x4ee 1 .x14 .x6 50 4 = true := by decide
private theorem cert_trimF2 : decodeMegaBlock 3 0x4f2 2 = some c3IvTrimF2Ops := by decide
private theorem cert_trimBrF2 : checkBranchAt 3 0x4fa 1 .x14 .x6 38 4 = true := by decide
private theorem cert_trimG1 : decodeMegaBlock 3 0x4fe 4 = some c3IvTrimG1Ops := by decide
private theorem cert_trimBrG1 : checkBranchAt 3 0x50c 1 .x14 .x6 20 4 = true := by decide
private theorem cert_trimG2 : decodeMegaBlock 3 0x510 2 = some c3IvTrimG2Ops := by decide
private theorem cert_trimBrG2 : checkBranchAt 3 0x518 1 .x14 .x6 8 4 = true := by decide
private theorem cert_trimDec : decodeMegaBlock 3 0x51c 1 = some c3IvTrimDecOps := by decide
private theorem cert_trimJLoop : checkJalAt 3 0x51e .x0 (-72) 2 = true := by decide
private theorem cert_trimDone : decodeMegaBlock 3 0x520 1 = some c3IvTrimDoneOps := by decide
private theorem cert_trimJMain : checkJalAt 3 0x522 .x0 (-338) 2 = true := by decide

private theorem c3_iv_trim_body_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (sp pF : W32) (fs gs : L32),
      fs.length = k + 1 → gs.length = k + 1 →
      (words32Int fs).natAbs < 2 ^ (32 * (k + 1) - 1) →
      (words32Int gs).natAbs < 2 ^ (32 * (k + 1) - 1) →
      c0.pc = 0x4d6#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x2 = sp → getSReg c0 .x5 = w32 k → getSReg c0 .x11 = pF →
      megaImageBytes 3 ≤ sp.toNat → sp.toNat % 4 = 0 → sp.toNat + 288 ≤ 0x1000 →
      megaImageBytes 3 ≤ pF.toNat → pF.toNat % 4 = 0 → pF.toNat + 4 * (k + 1) ≤ 0x1000 →
      readWords im0 pF (k + 1) = fs → readWords im0 sp (k + 1) = gs →
      ∃ tr c1 k' fs' gs',
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x520#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
        getSReg c1 .x2 = sp ∧ getSReg c1 .x5 = w32 k' ∧
        1 ≤ k' ∧ k' ≤ k ∧
        fs'.length = k' + 1 ∧ gs'.length = k' + 1 ∧
        readWords im0 pF (k' + 1) = fs' ∧ readWords im0 sp (k' + 1) = gs' ∧
        words32Int fs' = words32Int fs ∧ words32Int gs' = words32Int gs ∧
        (words32Int fs').natAbs < 2 ^ (32 * (k' + 1) - 1) ∧
        (words32Int gs').natAbs < 2 ^ (32 * (k' + 1) - 1) := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hsh2 : (2 : Int64).toBitVec.toNat = 2 := rfl
  have hsh15 : (15 : Int64).toBitVec.toNat = 15 := rfl
  have hsh31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  induction k with
  | zero => lia
  | succ m ih =>
    intro c0 im0 sp pF fs gs hfsL hgsL hfB hgB hpc hnt hnp hld hsp h5 h11
      hspLo hsp4 hspHi hfLo hf4 hfHi hfRd hgRd
    let rL := evalMegaBlock c3IvTrimLi1Ops c0 im0 []
    have hblkL := coreIoExec_of_megaBlock 3 1 0x4d6 c3IvTrimLi1Ops cert_trimLi1 c0 im0 []
      hpc hnt hnp hld (by simp [c3IvTrimLi1Ops, mpC, mp0, mpI])
    dsimp only at hblkL
    have hpcL : rL.1.pc = 0x4d8#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntL : rL.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpL : rL.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregL : getSReg rL.1 .x2 = sp ∧ getSReg rL.1 .x5 = w32 (m + 1) ∧
        getSReg rL.1 .x11 = pF ∧ getSReg rL.1 .x13 = 1#32 := by
      simp only [rL, c3IvTrimLi1Ops, evC, ev0, exI, eiA, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c3iv_getSReg_x0,
          BitVec.zero_add, hsp, h5, h11, i64w (1 : Int64) 1#32, and_self]
    have hbrLe := coreIoExec_branch_tgt 3 0x4d8 3 .x13 .x5 72 4 0x520#32 0x4dc#32 cert_trimBrLe
      (by decide) (by decide) (by decide) rL.1 im0 hpcL hntL hnpL hld
    cases m with
    | zero =>
      have hcT : branchCond 3 (getSReg rL.1 .x13) (getSReg rL.1 .x5) = true := by
        rw [hregL.2.2.2, hregL.2.1]; decide
      have hbrLe' : CoreIoExec 3 [(0x4d8#32, .pure)] (fun c im => c = rL.1 ∧ im = im0)
          (fun c im => c = { rL.1 with pc := 0x520#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrLe
      refine ⟨_, { rL.1 with pc := 0x520#32 }, 1, fs, gs, ?_,
        (hblkL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbrLe',
        rfl, hntL, hnpL, by rw [getSReg_with_pc]; exact hregL.1,
        by rw [getSReg_with_pc]; exact hregL.2.1, Nat.le_refl _, Nat.le_refl _,
        hfsL, hgsL, hfRd, hgRd, rfl, rfl, hfB, hgB⟩
      simp only [commProj_append, c3_commProj_evalMegaBlock_free c3IvTrimLi1Ops (by decide),
        show commProj [(0x4d8#32, .pure)] = [] from rfl, List.nil_append]
    | succ m' =>
      have hregL5 : getSReg rL.1 .x5 = w32 (m' + 2) := hregL.2.1
      have h4k : (w32 (m' + 2) <<< 2) = w32 (4 * (m' + 2)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, c3iv_w32_toNat (by lia), c3iv_w32_toNat (by lia),
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by lia)]
        lia
      have hcF : branchCond 3 (getSReg rL.1 .x13) (getSReg rL.1 .x5) = false := by
        rw [hregL.2.2.2, hregL5]
        have hkN : (w32 (m' + 2)).toNat = m' + 2 := c3iv_w32_toNat (by lia)
        have hkI : (w32 (m' + 2)).toInt = ((m' + 2 : Nat) : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, hkN]
          have : 2 * (m' + 2) < 2 ^ 32 := by lia
          simp [this]
        have hlt : (1#32 : W32).toInt < (w32 (m' + 2)).toInt := by
          rw [show (1#32 : W32).toInt = 1 from rfl, hkI]; lia
        simp only [branchCond, BitVec.slt, decide_eq_true hlt]; rfl
      have hbrLe' : CoreIoExec 3 [(0x4d8#32, .pure)] (fun c im => c = rL.1 ∧ im = im0)
          (fun c im => c = { rL.1 with pc := 0x4dc#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrLe
      have hfkLoc : isLocalWordAddr (pF + w32 (4 * (m' + 2))) :=
        c3iv_addr_local pF (4 * (m' + 2)) hfLo hf4 (by lia) (by lia)
      have hfkSub : pF + w32 (4 * (m' + 2)) + (-4 : Int64).toBitVec.setWidth 32 =
          pF + w32 (4 * (m' + 1)) :=
        c3iv_add_sub4 pF (m' + 2) (by lia) (by lia)
      have hfkpLoc : isLocalWordAddr (pF + w32 (4 * (m' + 1))) :=
        c3iv_addr_local pF (4 * (m' + 1)) hfLo hf4 (by lia) (by lia)
      have hfkRd : im0.readWord ((pF + w32 (4 * (m' + 2))).extractLsb' 2 10) =
          fs[m' + 2]'(by lia) := by
        have h := readWords_getElem im0 pF (m' + 3) (m' + 2) (by lia) hfHi
        simp only [hfRd] at h; exact h.symm
      have hfkpRd : im0.readWord ((pF + w32 (4 * (m' + 1))).extractLsb' 2 10) =
          fs[m' + 1]'(by lia) := by
        have h := readWords_getElem im0 pF (m' + 3) (m' + 1) (by lia) hfHi
        simp only [hfRd] at h; exact h.symm
      let rF1 := evalMegaBlock c3IvTrimF1Ops { rL.1 with pc := 0x4dc#32 } im0 []
      have hblkF1 := coreIoExec_of_megaBlock 3 5 0x4dc c3IvTrimF1Ops cert_trimF1
        { rL.1 with pc := 0x4dc#32 } im0 [] rfl hntL hnpL hld
        (by simp only [c3IvTrimF1Ops, mpC, mp0, mpB, mpI, mpL, exB,
                exI, exL, eiSl, eiSa, ebA, getSReg_with_pc,
                getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
                getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hregL5,
                hregL.2.2.1, hsh2, h4k, i64w (0 : Int64) 0#32, BitVec.add_zero,
                hfkLoc, hfkSub, hfkpLoc, and_self])
      dsimp only at hblkF1
      have hpcF1 : rF1.1.pc = 0x4ee#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
      have hntF1 : rF1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
      have hnpF1 : rF1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
      let fTop := fs[m' + 2]'(by lia)
      let fPen := fs[m' + 1]'(by lia)
      have hregF1 : getSReg rF1.1 .x2 = sp ∧ getSReg rF1.1 .x5 = w32 (m' + 2) ∧
          getSReg rF1.1 .x11 = pF ∧ getSReg rF1.1 .x12 = w32 (4 * (m' + 2)) ∧
          getSReg rF1.1 .x14 = fTop ∧ getSReg rF1.1 .x15 = fPen ∧
          getSReg rF1.1 .x6 = fPen.sshiftRight 31 := by
        simp only [rF1, c3IvTrimF1Ops, evC, ev0, exB, exI, exL, eiSl,
            eiSa, ebA, getSReg_with_pc, getSReg_setSReg_ite _ hw6,
            getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
            getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
            ↓reduceIte, hregL.1, hregL5, hregL.2.2.1, hsh2, hsh31, h4k,
            i64w (0 : Int64) 0#32, BitVec.add_zero, hfkSub, hfkRd, hfkpRd, fTop, fPen,
            and_self]
      have hbrF1 := coreIoExec_branch_tgt 3 0x4ee 1 .x14 .x6 50 4 0x520#32 0x4f2#32 cert_trimBrF1
        (by decide) (by decide) (by decide) rF1.1 im0 hpcF1 hntF1 hnpF1 hld
      by_cases hf1 : fTop = fPen.sshiftRight 31
      · have hcF1 : branchCond 1 (getSReg rF1.1 .x14) (getSReg rF1.1 .x6) = false := by
          rw [hregF1.2.2.2.2.1, hregF1.2.2.2.2.2.2, hf1]; simp [branchCond]
        have hbrF1' : CoreIoExec 3 [(0x4ee#32, .pure)] (fun c im => c = rF1.1 ∧ im = im0)
            (fun c im => c = { rF1.1 with pc := 0x4f2#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF1] using hbrF1
        let rF2 := evalMegaBlock c3IvTrimF2Ops { rF1.1 with pc := 0x4f2#32 } im0 []
        have hblkF2 := coreIoExec_of_megaBlock 3 2 0x4f2 c3IvTrimF2Ops cert_trimF2
          { rF1.1 with pc := 0x4f2#32 } im0 [] rfl hntF1 hnpF1 hld
          (by simp [c3IvTrimF2Ops, mpC, mp0, mpI])
        dsimp only at hblkF2
        have hpcF2 : rF2.1.pc = 0x4fa#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
        have hntF2 : rF2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF1
        have hnpF2 : rF2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF1
        have hregF2 : getSReg rF2.1 .x2 = sp ∧ getSReg rF2.1 .x5 = w32 (m' + 2) ∧
            getSReg rF2.1 .x11 = pF ∧ getSReg rF2.1 .x12 = w32 (4 * (m' + 2)) ∧
            getSReg rF2.1 .x14 = fTop ∧
            getSReg rF2.1 .x6 = (fPen.sshiftRight 15).sshiftRight 15 := by
          simp only [rF2, c3IvTrimF2Ops, evC, ev0, exI, eiSa, getSReg_with_pc,
              getSReg_setSReg_ite _ hw6, reduceCtorEq, ↓reduceIte, hregF1.1,
              hregF1.2.1, hregF1.2.2.1, hregF1.2.2.2.1, hregF1.2.2.2.2.1,
              hregF1.2.2.2.2.2.1, hsh15, and_self]
        have hbrF2 := coreIoExec_branch_tgt 3 0x4fa 1 .x14 .x6 38 4 0x520#32 0x4fe#32 cert_trimBrF2
          (by decide) (by decide) (by decide) rF2.1 im0 hpcF2 hntF2 hnpF2 hld
        by_cases hf2 : fTop = (fPen.sshiftRight 15).sshiftRight 15
        · have hcF2 : branchCond 1 (getSReg rF2.1 .x14) (getSReg rF2.1 .x6) = false := by
            rw [hregF2.2.2.2.2.1, hregF2.2.2.2.2.2, hf2]; simp [branchCond]
          have hbrF2' : CoreIoExec 3 [(0x4fa#32, .pure)] (fun c im => c = rF2.1 ∧ im = im0)
              (fun c im => c = { rF2.1 with pc := 0x4fe#32 } ∧ im = im0 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF2] using hbrF2
          have hgkLoc : isLocalWordAddr (sp + w32 (4 * (m' + 2))) :=
            c3iv_addr_local sp (4 * (m' + 2)) hspLo hsp4 (by lia) (by lia)
          have hgkSub : sp + w32 (4 * (m' + 2)) + (-4 : Int64).toBitVec.setWidth 32 =
              sp + w32 (4 * (m' + 1)) :=
            c3iv_add_sub4 sp (m' + 2) (by lia) (by lia)
          have hgkpLoc : isLocalWordAddr (sp + w32 (4 * (m' + 1))) :=
            c3iv_addr_local sp (4 * (m' + 1)) hspLo hsp4 (by lia) (by lia)
          have hgkRd : im0.readWord ((sp + w32 (4 * (m' + 2))).extractLsb' 2 10) =
              gs[m' + 2]'(by lia) := by
            have h := readWords_getElem im0 sp (m' + 3) (m' + 2) (by lia) (by lia)
            simp only [hgRd] at h; exact h.symm
          have hgkpRd : im0.readWord ((sp + w32 (4 * (m' + 1))).extractLsb' 2 10) =
              gs[m' + 1]'(by lia) := by
            have h := readWords_getElem im0 sp (m' + 3) (m' + 1) (by lia) (by lia)
            simp only [hgRd] at h; exact h.symm
          let rG1 := evalMegaBlock c3IvTrimG1Ops { rF2.1 with pc := 0x4fe#32 } im0 []
          have hblkG1 := coreIoExec_of_megaBlock 3 4 0x4fe c3IvTrimG1Ops cert_trimG1
            { rF2.1 with pc := 0x4fe#32 } im0 [] rfl hntF2 hnpF2 hld
            (by simp only [c3IvTrimG1Ops, mpC, mp0, mpB, mpI, mpL, exB,
                exI, exL, ebA, getSReg_with_pc,
                getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
                reduceCtorEq, ↓reduceIte, hregF2.1, hregF2.2.2.2.1,
                i64w (0 : Int64) 0#32, BitVec.add_zero, hgkLoc, hgkSub, hgkpLoc,
                and_self])
          dsimp only at hblkG1
          have hpcG1 : rG1.1.pc = 0x50c#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
          have hntG1 : rG1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF2
          have hnpG1 : rG1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF2
          let gTop := gs[m' + 2]'(by lia)
          let gPen := gs[m' + 1]'(by lia)
          have hregG1 : getSReg rG1.1 .x2 = sp ∧ getSReg rG1.1 .x5 = w32 (m' + 2) ∧
              getSReg rG1.1 .x11 = pF ∧ getSReg rG1.1 .x14 = gTop ∧ getSReg rG1.1 .x15 = gPen ∧
              getSReg rG1.1 .x6 = gPen.sshiftRight 31 := by
            simp only [rG1, c3IvTrimG1Ops, evC, ev0, exB, exI, exL, eiSa,
                ebA, getSReg_with_pc, getSReg_setSReg_ite _ hw6,
                getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
                getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hregF2.1,
                hregF2.2.1, hregF2.2.2.1, hregF2.2.2.2.1, hsh31,
                i64w (0 : Int64) 0#32, BitVec.add_zero, hgkSub, hgkRd, hgkpRd,
                gTop, gPen, and_self]
          have hbrG1 := coreIoExec_branch_tgt 3 0x50c 1 .x14 .x6 20 4 0x520#32 0x510#32
            cert_trimBrG1
            (by decide) (by decide) (by decide) rG1.1 im0 hpcG1 hntG1 hnpG1 hld
          by_cases hg1 : gTop = gPen.sshiftRight 31
          · have hcG1 : branchCond 1 (getSReg rG1.1 .x14) (getSReg rG1.1 .x6) = false := by
              rw [hregG1.2.2.2.1, hregG1.2.2.2.2.2, hg1]; simp [branchCond]
            have hbrG1' : CoreIoExec 3 [(0x50c#32, .pure)] (fun c im => c = rG1.1 ∧ im = im0)
                (fun c im => c = { rG1.1 with pc := 0x510#32 } ∧ im = im0 ∧ c.trapped = false ∧
                  c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcG1] using hbrG1
            let rG2 := evalMegaBlock c3IvTrimG2Ops { rG1.1 with pc := 0x510#32 } im0 []
            have hblkG2 := coreIoExec_of_megaBlock 3 2 0x510 c3IvTrimG2Ops cert_trimG2
              { rG1.1 with pc := 0x510#32 } im0 [] rfl hntG1 hnpG1 hld
              (by simp [c3IvTrimG2Ops, mpC, mp0, mpI])
            dsimp only at hblkG2
            have hpcG2 : rG2.1.pc = 0x518#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
            have hntG2 : rG2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntG1
            have hnpG2 : rG2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpG1
            have hregG2 : getSReg rG2.1 .x2 = sp ∧ getSReg rG2.1 .x5 = w32 (m' + 2) ∧
                getSReg rG2.1 .x11 = pF ∧ getSReg rG2.1 .x14 = gTop ∧
                getSReg rG2.1 .x6 = (gPen.sshiftRight 15).sshiftRight 15 := by
              simp only [rG2, c3IvTrimG2Ops, evC, ev0, exI, eiSa, getSReg_with_pc,
                getSReg_setSReg_ite _ hw6, reduceCtorEq, ↓reduceIte, hregG1.1,
                hregG1.2.1, hregG1.2.2.1, hregG1.2.2.2.1, hregG1.2.2.2.2.1, hsh15,
                and_self]
            have hbrG2 := coreIoExec_branch_tgt 3 0x518 1 .x14 .x6 8 4 0x520#32 0x51c#32
              cert_trimBrG2
              (by decide) (by decide) (by decide) rG2.1 im0 hpcG2 hntG2 hnpG2 hld
            by_cases hg2 : gTop = (gPen.sshiftRight 15).sshiftRight 15
            · have hcG2 : branchCond 1 (getSReg rG2.1 .x14) (getSReg rG2.1 .x6) = false := by
                rw [hregG2.2.2.2.1, hregG2.2.2.2.2, hg2]; simp [branchCond]
              have hbrG2' : CoreIoExec 3 [(0x518#32, .pure)] (fun c im => c = rG2.1 ∧ im = im0)
                  (fun c im => c = { rG2.1 with pc := 0x51c#32 } ∧ im = im0 ∧ c.trapped = false ∧
                    c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcG2] using hbrG2
              let rD := evalMegaBlock c3IvTrimDecOps { rG2.1 with pc := 0x51c#32 } im0 []
              have hblkD := coreIoExec_of_megaBlock 3 1 0x51c c3IvTrimDecOps cert_trimDec
                { rG2.1 with pc := 0x51c#32 } im0 [] rfl hntG2 hnpG2 hld
                (by simp [c3IvTrimDecOps, mpC, mp0, mpI])
              dsimp only at hblkD
              have hpcD : rD.1.pc = 0x51e#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
              have hntD : rD.1.trapped = false := (evalMegaBlock_trapped ..).trans hntG2
              have hnpD : rD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpG2
              have hregD : getSReg rD.1 .x2 = sp ∧ getSReg rD.1 .x5 = w32 (m' + 1) ∧
                  getSReg rD.1 .x11 = pF := by
                simp only [rD, c3IvTrimDecOps, evC, ev0, exI, eiA, getSReg_with_pc,
                getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte, hregG2.1,
                hregG2.2.1, hregG2.2.2.1, c3iv_dec1_nat, and_self]
              have hj := coreIoExec_jal_tgt 3 0x51e .x0 (-72) 2 0x4d6#32 0x520#32 cert_trimJLoop
                (by decide) (by decide) (by decide) rD.1 im0 hpcD hntD hnpD hld
              have hshF := words32Int_shrink_bound fs (by lia) hfsL hf1 hf2
              have hshG := words32Int_shrink_bound gs (by lia) hgsL hg1 hg2
              have hfLt' : (words32Int (fs.take (m' + 2))).natAbs < 2 ^ (32 * (m' + 2) - 1) :=
                Nat.lt_of_le_of_lt hshF.2 (Nat.pow_lt_pow_right (by decide) (by lia))
              have hgLt' : (words32Int (gs.take (m' + 2))).natAbs < 2 ^ (32 * (m' + 2) - 1) :=
                Nat.lt_of_le_of_lt hshG.2 (Nat.pow_lt_pow_right (by decide) (by lia))
              have hfTakeRd : readWords im0 pF (m' + 2) = fs.take (m' + 2) := by
                have h := readWords_append im0 pF (m' + 2) 1 hfHi
                rw [hfRd] at h
                have h1 := congrArg (List.take (m' + 2)) h
                rw [List.take_left' (readWords_length ..)] at h1; exact h1.symm
              have hgTakeRd : readWords im0 sp (m' + 2) = gs.take (m' + 2) := by
                have h := readWords_append im0 sp (m' + 2) 1 (by lia)
                rw [hgRd] at h
                have h1 := congrArg (List.take (m' + 2)) h
                rw [List.take_left' (readWords_length ..)] at h1; exact h1.symm
              obtain ⟨trR, c1, k', fs', gs', hcmR, hexR, hpc1, hnt1, hnp1, hsp1, h5_1,
                hk1', hkLe', hfsL', hgsL', hfRd', hgRd', hfEq', hgEq', hfB', hgB'⟩ :=
                ih (by lia) (by lia) { rD.1 with pc := 0x4d6#32 } im0 sp pF
                  (fs.take (m' + 2)) (gs.take (m' + 2)) (by simp [hfsL]) (by simp [hgsL])
                  hfLt' hgLt' rfl hntD hnpD hld
                  (by rw [getSReg_with_pc]; exact hregD.1)
                  (by rw [getSReg_with_pc]; exact hregD.2.1)
                  (by rw [getSReg_with_pc]; exact hregD.2.2)
                  hspLo hsp4 hspHi hfLo hf4 (by lia) hfTakeRd hgTakeRd
              have hexPre : CoreIoExec 3 _ (fun c im => c = c0 ∧ im = im0)
                  (fun c im => c = { rD.1 with pc := 0x4d6#32 } ∧ im = im0) :=
                ((((((((((hblkL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
                  (hbrLe'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hblkF1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hbrF1'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hblkF2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hbrF2'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hblkG1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hbrG1'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hblkG2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hbrG2'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans
                  (hblkD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
                  (hj.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
              refine ⟨_, c1, k', fs', gs', ?_, hexPre.trans hexR, hpc1, hnt1, hnp1, hsp1, h5_1,
                hk1', by lia, hfsL', hgsL', hfRd', hgRd', hfEq'.trans hshF.1, hgEq'.trans hshG.1,
                hfB', hgB'⟩
              simp only [commProj_append,
                c3_commProj_evalMegaBlock_free c3IvTrimLi1Ops (by decide),
                show commProj [(0x4d8#32, .pure)] = [] from rfl,
                c3_commProj_evalMegaBlock_free c3IvTrimF1Ops (by decide),
                show commProj [(0x4ee#32, .pure)] = [] from rfl,
                c3_commProj_evalMegaBlock_free c3IvTrimF2Ops (by decide),
                show commProj [(0x4fa#32, .pure)] = [] from rfl,
                c3_commProj_evalMegaBlock_free c3IvTrimG1Ops (by decide),
                show commProj [(0x50c#32, .pure)] = [] from rfl,
                c3_commProj_evalMegaBlock_free c3IvTrimG2Ops (by decide),
                show commProj [(0x518#32, .pure)] = [] from rfl,
                c3_commProj_evalMegaBlock_free c3IvTrimDecOps (by decide),
                show commProj [(0x51e#32, .pure)] = [] from rfl, hcmR, List.nil_append]
            · have hcG2 : branchCond 1 (getSReg rG2.1 .x14) (getSReg rG2.1 .x6) = true := by
                rw [hregG2.2.2.2.1, hregG2.2.2.2.2]; simp only [branchCond, bne_iff_ne]; exact hg2
              have hbrG2' : CoreIoExec 3 [(0x518#32, .pure)] (fun c im => c = rG2.1 ∧ im = im0)
                  (fun c im => c = { rG2.1 with pc := 0x520#32 } ∧ im = im0 ∧ c.trapped = false ∧
                    c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcG2] using hbrG2
              refine ⟨_, { rG2.1 with pc := 0x520#32 }, m' + 2, fs, gs, ?_,
                ((((((((hblkL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
                  (hbrLe'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hblkF1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hbrF1'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hblkF2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hbrF2'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hblkG1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hbrG1'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                  (hblkG2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans hbrG2',
                rfl, hntG2, hnpG2, by rw [getSReg_with_pc]; exact hregG2.1,
                by rw [getSReg_with_pc]; exact hregG2.2.1, by lia, Nat.le_refl _,
                hfsL, hgsL, hfRd, hgRd, rfl, rfl, hfB, hgB⟩
              simp only [commProj_append,
                c3_commProj_evalMegaBlock_free c3IvTrimLi1Ops (by decide),
                show commProj [(0x4d8#32, .pure)] = [] from rfl,
                c3_commProj_evalMegaBlock_free c3IvTrimF1Ops (by decide),
                show commProj [(0x4ee#32, .pure)] = [] from rfl,
                c3_commProj_evalMegaBlock_free c3IvTrimF2Ops (by decide),
                show commProj [(0x4fa#32, .pure)] = [] from rfl,
                c3_commProj_evalMegaBlock_free c3IvTrimG1Ops (by decide),
                show commProj [(0x50c#32, .pure)] = [] from rfl,
                c3_commProj_evalMegaBlock_free c3IvTrimG2Ops (by decide),
                show commProj [(0x518#32, .pure)] = [] from rfl, List.nil_append]
          · have hcG1 : branchCond 1 (getSReg rG1.1 .x14) (getSReg rG1.1 .x6) = true := by
              rw [hregG1.2.2.2.1, hregG1.2.2.2.2.2]; simp only [branchCond, bne_iff_ne]; exact hg1
            have hbrG1' : CoreIoExec 3 [(0x50c#32, .pure)] (fun c im => c = rG1.1 ∧ im = im0)
                (fun c im => c = { rG1.1 with pc := 0x520#32 } ∧ im = im0 ∧ c.trapped = false ∧
                  c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcG1] using hbrG1
            refine ⟨_, { rG1.1 with pc := 0x520#32 }, m' + 2, fs, gs, ?_,
              ((((((hblkL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
                (hbrLe'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                (hblkF1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                (hbrF1'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                (hblkF2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                (hbrF2'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
                (hblkG1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans hbrG1',
              rfl, hntG1, hnpG1, by rw [getSReg_with_pc]; exact hregG1.1,
              by rw [getSReg_with_pc]; exact hregG1.2.1, by lia, Nat.le_refl _,
              hfsL, hgsL, hfRd, hgRd, rfl, rfl, hfB, hgB⟩
            simp only [commProj_append,
              c3_commProj_evalMegaBlock_free c3IvTrimLi1Ops (by decide),
              show commProj [(0x4d8#32, .pure)] = [] from rfl,
              c3_commProj_evalMegaBlock_free c3IvTrimF1Ops (by decide),
              show commProj [(0x4ee#32, .pure)] = [] from rfl,
              c3_commProj_evalMegaBlock_free c3IvTrimF2Ops (by decide),
              show commProj [(0x4fa#32, .pure)] = [] from rfl,
              c3_commProj_evalMegaBlock_free c3IvTrimG1Ops (by decide),
              show commProj [(0x50c#32, .pure)] = [] from rfl, List.nil_append]
        · have hcF2 : branchCond 1 (getSReg rF2.1 .x14) (getSReg rF2.1 .x6) = true := by
            rw [hregF2.2.2.2.2.1, hregF2.2.2.2.2.2]; simp only [branchCond, bne_iff_ne]; exact hf2
          have hbrF2' : CoreIoExec 3 [(0x4fa#32, .pure)] (fun c im => c = rF2.1 ∧ im = im0)
              (fun c im => c = { rF2.1 with pc := 0x520#32 } ∧ im = im0 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF2] using hbrF2
          refine ⟨_, { rF2.1 with pc := 0x520#32 }, m' + 2, fs, gs, ?_,
            ((((hblkL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
              (hbrLe'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
              (hblkF1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
              (hbrF1'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
              (hblkF2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans hbrF2',
            rfl, hntF2, hnpF2, by rw [getSReg_with_pc]; exact hregF2.1,
            by rw [getSReg_with_pc]; exact hregF2.2.1, by lia, Nat.le_refl _,
            hfsL, hgsL, hfRd, hgRd, rfl, rfl, hfB, hgB⟩
          simp only [commProj_append,
            c3_commProj_evalMegaBlock_free c3IvTrimLi1Ops (by decide),
            show commProj [(0x4d8#32, .pure)] = [] from rfl,
            c3_commProj_evalMegaBlock_free c3IvTrimF1Ops (by decide),
            show commProj [(0x4ee#32, .pure)] = [] from rfl,
            c3_commProj_evalMegaBlock_free c3IvTrimF2Ops (by decide),
            show commProj [(0x4fa#32, .pure)] = [] from rfl, List.nil_append]
      · have hcF1 : branchCond 1 (getSReg rF1.1 .x14) (getSReg rF1.1 .x6) = true := by
          rw [hregF1.2.2.2.2.1, hregF1.2.2.2.2.2.2]; simp only [branchCond, bne_iff_ne]; exact hf1
        have hbrF1' : CoreIoExec 3 [(0x4ee#32, .pure)] (fun c im => c = rF1.1 ∧ im = im0)
            (fun c im => c = { rF1.1 with pc := 0x520#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF1] using hbrF1
        refine ⟨_, { rF1.1 with pc := 0x520#32 }, m' + 2, fs, gs, ?_,
          ((hblkL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
            (hbrLe'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
            (hblkF1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans hbrF1',
          rfl, hntF1, hnpF1, by rw [getSReg_with_pc]; exact hregF1.1,
          by rw [getSReg_with_pc]; exact hregF1.2.1, by lia, Nat.le_refl _,
          hfsL, hgsL, hfRd, hgRd, rfl, rfl, hfB, hgB⟩
        simp only [commProj_append,
          c3_commProj_evalMegaBlock_free c3IvTrimLi1Ops (by decide),
          show commProj [(0x4d8#32, .pure)] = [] from rfl,
          c3_commProj_evalMegaBlock_free c3IvTrimF1Ops (by decide),
          show commProj [(0x4ee#32, .pure)] = [] from rfl, List.nil_append]

theorem c3_iv_trim_loop_exec (c0 : CSt) (im0 : Imem) (sp pF : W32) (nFg : Nat) (fs gs : L32)
    (hn1 : 1 ≤ nFg) (hn8 : nFg ≤ 8) (hfsL : fs.length = nFg + 1) (hgsL : gs.length = nFg + 1)
    (hfB : (words32Int fs).natAbs < 2 ^ (32 * (nFg + 1) - 1))
    (hgB : (words32Int gs).natAbs < 2 ^ (32 * (nFg + 1) - 1))
    (hspLo : megaImageBytes 3 ≤ sp.toNat) (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 288 ≤
      0x1000)
    (hfLo : megaImageBytes 3 ≤ pF.toNat) (hf4 : pF.toNat % 4 = 0) (hfHi : pF.toNat + 4 * (nFg + 1) ≤
      0x1000)
    (hfRd : readWords im0 pF (nFg + 1) = fs) (hgRd : readWords im0 sp (nFg + 1) = gs)
    (hnfgRd : im0.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg)
    (hpfRd : im0.readWord ((sp + 224#32).extractLsb' 2 10) = pF)
    (hpc : c0.pc = 0x4d2#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp) :
    ∃ tr c1 im1 k' fs' gs',
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = 0x3d0#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧
      im1 = im0.writeWord ((sp + 240#32).extractLsb' 2 10) (w32 k') ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4 + 60) (sp.toNat / 4 + 61) ∧
      1 ≤ k' ∧ k' ≤ nFg ∧
      fs'.length = k' + 1 ∧ gs'.length = k' + 1 ∧
      readWords im0 pF (k' + 1) = fs' ∧ readWords im0 sp (k' + 1) = gs' ∧
      words32Int fs' = words32Int fs ∧ words32Int gs' = words32Int gs ∧
      (words32Int fs').natAbs < 2 ^ (32 * (k' + 1) - 1) ∧
      (words32Int gs').natAbs < 2 ^ (32 * (k' + 1) - 1) := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have h240Loc : isLocalWordAddr (sp + 240#32) :=
    c3iv_addr_local sp 240 hspLo hsp4 (by decide) (by lia)
  have h224Loc : isLocalWordAddr (sp + 224#32) :=
    c3iv_addr_local sp 224 hspLo hsp4 (by decide) (by lia)
  have h240Stk : isMegaStackWordAddr 3 (sp + 240#32) :=
    c3iv_addr_stack sp 240 hspLo hsp4 (by decide) (by lia)
  let rI := evalMegaBlock c3IvTrimInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 3 2 0x4d2 c3IvTrimInitOps cert_trimInit c0 im0 []
    hpc hnt hnp hld (by simp only [c3IvTrimInitOps, mpC, mp0, mpL, exL, getSReg_with_pc,
                getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte, hsp,
                i64w (240 : Int64) 240#32, i64w (224 : Int64) 224#32, h240Loc,
                h224Loc, and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x4d6#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregI : getSReg rI.1 .x2 = sp ∧ getSReg rI.1 .x5 = w32 nFg ∧ getSReg rI.1 .x11 = pF := by
    simp only [rI, c3IvTrimInitOps, evC, ev0, exL, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte,
        hsp, i64w (240 : Int64) 240#32, i64w (224 : Int64) 224#32, hnfgRd, hpfRd, and_self]
  obtain ⟨trB, cB, k', fs', gs', hcmB, hexB, hpcB, hntB, hnpB, hspB, h5B, hk1', hkLe',
    hfsL', hgsL', hfRd', hgRd', hfEq', hgEq', hfB', hgB'⟩ :=
    c3_iv_trim_body_exec nFg hn1 hn8 rI.1 im0 sp pF fs gs hfsL hgsL hfB hgB hpcI hntI hnpI hld
      hregI.1 hregI.2.1 hregI.2.2 hspLo hsp4 hspHi hfLo hf4 hfHi hfRd hgRd
  let rD := evalMegaBlock c3IvTrimDoneOps cB im0 []
  have hblkD := coreIoExec_of_megaBlock 3 1 0x520 c3IvTrimDoneOps cert_trimDone cB im0 []
    hpcB hntB hnpB hld (by
      simp only [c3IvTrimDoneOps, mpC, mp0, mpS, hspB, i64w (240 : Int64) 240#32,
                h240Stk, and_self])
  dsimp only at hblkD
  let im1 := im0.writeWord ((sp + 240#32).extractLsb' 2 10) (w32 k')
  have him1 : rD.2.1 = im1 := by
    simp only [rD, c3IvTrimDoneOps, evC, ev0, exS, hspB, h5B, i64w (240 : Int64) 240#32,
        im1]
  have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld h240Stk
  have hpcD : rD.1.pc = 0x522#32 := by rw [evalMegaBlock_pc, hpcB]; decide
  have hntD : rD.1.trapped = false := (evalMegaBlock_trapped ..).trans hntB
  have hnpD : rD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB
  have hj := coreIoExec_jal_tgt 3 0x522 .x0 (-338) 2 0x3d0#32 0x524#32 cert_trimJMain
    (by decide) (by decide) (by decide) rD.1 im1 hpcD hntD hnpD hld1
  have h240N : (sp + 240#32).toNat = sp.toNat + 240 := by
    rw [BitVec.toNat_add, show (240#32).toNat = 240 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hag1 : imemAgreeOutside im0 im1 (sp.toNat / 4 + 60) (sp.toNat / 4 + 61) :=
    imemAgreeOutside_writeWord_addr (im := im0) (a := sp + 240#32) (v := w32 k')
      (by rw [h240N]; lia) (by rw [h240N]; lia) (by rw [h240N]; lia)
  refine ⟨_, { rD.1 with pc := 0x3d0#32 }, im1, k', fs', gs', ?_,
    (((hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hexB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩))).trans hj,
    rfl, hntD, hnpD, hld1,
    by rw [getSReg_with_pc, c3_evalMegaBlock_preserves_reg .x2 c3IvTrimDoneOps (by decide), hspB],
    rfl, hag1, hk1', hkLe', hfsL', hgsL', hfRd', hgRd', hfEq', hgEq', hfB', hgB'⟩
  simp only [commProj_append,
    c3_commProj_evalMegaBlock_free c3IvTrimInitOps (by decide), hcmB,
    c3_commProj_evalMegaBlock_free c3IvTrimDoneOps (by decide),
    show commProj [(0x522#32, .pure)] = [] from rfl, List.nil_append]

/-! ## 4. Shift-Left-30 Scaling Loop & Unified Exit (`0x540..0x594`) -/

private noncomputable def c3IvSignInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x540, .bin .add .x8 .x0 .x10, 2), (0x542, .lw .x13 .x2 224, 2), (0x544, .lw .x13 .x13 0, 2)]
private noncomputable def c3IvNegPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x54a, .bin .add .x10 .x0 .x8, 2), (0x54c, .lw .x11 .x2 264, 4), (0x550, .bin .add .x12 .x0 .x8,
    2)]
private noncomputable def c3IvShChkOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x554, .lw .x5 .x2 248, 2), (0x556, .imm .addi .x13 .x0 20, 2)]
private noncomputable def c3IvShCntOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x55c, .bin .sub .x9 .x13 .x5, 4)]
private noncomputable def c3IvShPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x560, .bin .add .x10 .x0 .x8, 2), (0x562, .lw .x7 .x2 268, 4)]
private noncomputable def c3IvShDecOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x568, .imm .addi .x9 .x9 (-1), 2)]
private noncomputable def c3IvShRedPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x56c, .lw .x12 .x2 264, 4)]
private noncomputable def c3IvFinChkOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x572, .lw .x13 .x2 268, 4)]
private noncomputable def c3IvFinNOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x578, .lw .x10 .x2 216, 2), (0x57a, .bin .add .x11 .x0 .x8, 2),
   (0x57c, .imm .auipc .x12 .x0 0, 4), (0x580, .imm .addi .x12 .x12 1352, 4)]
private noncomputable def c3IvFinPOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x588, .lw .x10 .x2 216, 2), (0x58a, .bin .add .x11 .x0 .x8, 2),
   (0x58c, .imm .addi .x12 .x0 8, 2)]
private noncomputable def c3IvEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x590, .lw .x1 .x2 208, 2), (0x592, .imm .addi .x2 .x2 288, 2)]

private theorem cert_ivSignInit : decodeMegaBlock 3 0x540 3 = some c3IvSignInitOps := by decide
private theorem cert_ivBrPos : checkBranchAt 3 0x546 3 .x13 .x0 14 4 = true := by decide
private theorem cert_ivNegPrep : decodeMegaBlock 3 0x54a 3 = some c3IvNegPrepOps := by decide
private theorem cert_ivJSub : checkJalAt 3 0x552 .x1 (-794) 2 = true := by decide
private theorem cert_ivShChk : decodeMegaBlock 3 0x554 2 = some c3IvShChkOps := by decide
private theorem cert_ivBrGe20 : checkBranchAt 3 0x558 3 .x5 .x13 26 4 = true := by decide
private theorem cert_ivShCnt : decodeMegaBlock 3 0x55c 1 = some c3IvShCntOps := by decide
private theorem cert_ivShPrep : decodeMegaBlock 3 0x560 2 = some c3IvShPrepOps := by decide
private theorem cert_ivJSh30 : checkJalAt 3 0x566 .x1 950 2 = true := by decide
private theorem cert_ivShDec : decodeMegaBlock 3 0x568 1 = some c3IvShDecOps := by decide
private theorem cert_ivShBr : checkBranchAt 3 0x56a 1 .x9 .x0 (-10) 2 = true := by decide
private theorem cert_ivShRedPrep : decodeMegaBlock 3 0x56c 1 = some c3IvShRedPrepOps := by decide
private theorem cert_ivJShRed : checkJalAt 3 0x570 .x1 (-780) 2 = true := by decide
private theorem cert_ivFinChk : decodeMegaBlock 3 0x572 1 = some c3IvFinChkOps := by decide
private theorem cert_ivBrModeP : checkBranchAt 3 0x576 1 .x13 .x0 18 2 = true := by decide
private theorem cert_ivFinN : decodeMegaBlock 3 0x578 4 = some c3IvFinNOps := by decide
private theorem cert_ivJMulN : checkJalAt 3 0x584 .x1 (-764) 2 = true := by decide
private theorem cert_ivJExit : checkJalAt 3 0x586 .x0 10 2 = true := by decide
private theorem cert_ivFinP : decodeMegaBlock 3 0x588 3 = some c3IvFinPOps := by decide
private theorem cert_ivJCopyP : checkJalAt 3 0x58e .x1 (-870) 2 = true := by decide
private theorem cert_ivEpi : decodeMegaBlock 3 0x590 2 = some c3IvEpiOps := by decide
private theorem cert_ivRet : checkJalrAt 3 0x594 .x1 = true := by decide

theorem c3_iv_sh30_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk20 : k ≤ 20) :
    ∀ (c0 : CSt) (im0 : Imem) (sp pD mode : W32) (ws : L32),
      ws.length = 8 →
      c0.pc = 0x560#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x2 = sp → getSReg c0 .x8 = pD → getSReg c0 .x9 = w32 k →
      megaImageBytes 3 ≤ sp.toNat → sp.toNat % 4 = 0 → sp.toNat + 288 ≤ 0x1000 →
      megaImageBytes 3 ≤ pD.toNat → pD.toNat % 4 = 0 → pD.toNat + 32 ≤ sp.toNat + 172 →
      readWords im0 pD 8 = ws →
      im0.readWord ((sp + 268#32).extractLsb' 2 10) = mode →
      let M : Nat := if mode = 0#32 then n256 else p256
      ∃ tr c1 im1 os,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x56c#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        getSReg c1 .x2 = sp ∧ getSReg c1 .x8 = pD ∧
        imemAgreeOutside im0 im1 (pD.toNat / 4) (pD.toNat / 4 + 8) ∧
        os.length = 8 ∧ readWords im1 pD 8 = os ∧
        words32Nat os % M = (2 ^ (30 * k) * words32Nat ws) % M := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  induction k with
  | zero => lia
  | succ m ih =>
    intro c0 im0 sp pD mode ws hwsL hpc hnt hnp hld hsp h8 h9
      hspLo hsp4 hspHi hdLo hd4 hdHi hdRd hmodeRd
    have h268Loc : isLocalWordAddr (sp + 268#32) :=
      c3iv_addr_local sp 268 hspLo hsp4 (by decide) (by lia)
    let rP := evalMegaBlock c3IvShPrepOps c0 im0 []
    have hblkP := coreIoExec_of_megaBlock 3 2 0x560 c3IvShPrepOps cert_ivShPrep c0 im0 []
      hpc hnt hnp hld (by simp only [c3IvShPrepOps, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw10, reduceCtorEq,
                ↓reduceIte, hsp, i64w (268 : Int64) 268#32, h268Loc, and_self])
    dsimp only at hblkP
    have hpcP : rP.1.pc = 0x566#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregP : getSReg rP.1 .x2 = sp ∧ getSReg rP.1 .x7 = mode ∧ getSReg rP.1 .x8 = pD ∧
        getSReg rP.1 .x9 = w32 (m + 1) ∧ getSReg rP.1 .x10 = pD := by
      simp only [rP, c3IvShPrepOps, evC, ev0, exB, exL, ebA, getSReg_with_pc,
          getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw10, reduceCtorEq,
          ↓reduceIte, c3iv_getSReg_x0, BitVec.zero_add, hsp, h8, h9,
          i64w (268 : Int64) 268#32, hmodeRd, and_self]
    have hjS := coreIoExec_jal_tgt 3 0x566 .x1 950 2 0x91c#32 0x568#32 cert_ivJSh30
      (by decide) (by decide) (by decide) rP.1 im0 hpcP hntP hnpP hld
    let cJS := { setSReg rP.1 .x1 0x568#32 with pc := 0x91c#32 }
    obtain ⟨trS, cS, im1, os1, hcmS, hexS, hpcS, hntS, hnpS, hld1, hag1, hos1L, hrd1, hmod1,
      h2S, _, h8S, h9S⟩ :=
      c3_shift_left_30_mod_exec cJS im0 pD mode 0x568#32 ws hwsL rfl
        (by simp only [cJS, setSReg_trapped, hntP])
        (by simp only [cJS, setSReg_pendingWb, hnpP]) hld
        (by simp only [cJS, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
        (by simp only [cJS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregP.2.2.2.2])
        (by simp only [cJS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregP.2.1])
        hdLo hd4 (by lia) hdRd
    have h2S' : getSReg cS .x2 = sp := by
      rw [h2S]; simp only [cJS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregP.1]
    have h8S' : getSReg cS .x8 = pD := by
      rw [h8S]; simp only [cJS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregP.2.2.1]
    have h9S' : getSReg cS .x9 = w32 (m + 1) := by
      rw [h9S]; simp only [cJS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregP.2.2.2.1]
    let rD := evalMegaBlock c3IvShDecOps cS im1 []
    have hblkD := coreIoExec_of_megaBlock 3 1 0x568 c3IvShDecOps cert_ivShDec cS im1 []
      hpcS hntS hnpS hld1 (by simp [c3IvShDecOps, mpC, mp0, mpI])
    dsimp only at hblkD
    have hpcD : rD.1.pc = 0x56a#32 := by rw [evalMegaBlock_pc, hpcS]; decide
    have hntD : rD.1.trapped = false := (evalMegaBlock_trapped ..).trans hntS
    have hnpD : rD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpS
    have hregD : getSReg rD.1 .x2 = sp ∧ getSReg rD.1 .x8 = pD ∧ getSReg rD.1 .x9 = w32 m := by
      simp only [rD, c3IvShDecOps, evC, ev0, exI, eiA, getSReg_with_pc,
          getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, h2S', h8S', h9S',
          c3iv_dec1_nat, and_self]
    obtain ⟨cD, hcD⟩ : ∃ x, x = rD.1 := ⟨_, rfl⟩
    rw [← hcD] at hblkD hpcD hntD hnpD hregD
    have hbr := coreIoExec_branch_tgt 3 0x56a 1 .x9 .x0 (-10) 2 0x560#32 0x56c#32 cert_ivShBr
      (by decide) (by decide) (by decide) cD im1 hpcD hntD hnpD hld1
    cases m with
    | zero =>
      have hcF : branchCond 1 (getSReg cD .x9) (getSReg cD .x0) = false := by
        rw [hregD.2.2, c3iv_getSReg_x0]; rfl
      have hbr' : CoreIoExec 3 [(0x56a#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x56c#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
      refine ⟨_, { cD with pc := 0x56c#32 }, im1, os1, ?_,
        ((((hblkP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hjS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hblkD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hbr',
        rfl, hntD, hnpD, hld1, by rw [getSReg_with_pc]; exact hregD.1,
        by rw [getSReg_with_pc]; exact hregD.2.1, hag1, hos1L, hrd1, hmod1⟩
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3IvShPrepOps (by decide),
        show commProj [(0x566#32, .pure)] = [] from rfl, hcmS,
        c3_commProj_evalMegaBlock_free c3IvShDecOps (by decide),
        show commProj [(0x56a#32, .pure)] = [] from rfl, List.nil_append]
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x9) (getSReg cD .x0) = true := by
        rw [hregD.2.2, c3iv_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        exact c3iv_w32_ne_zero (Nat.succ_pos m') (by clear hmod1; lia)
      have hbr' : CoreIoExec 3 [(0x56a#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x560#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hmode1 : im1.readWord ((sp + 268#32).extractLsb' 2 10) = mode := by
        have hidx : ((sp + 268#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 67 :=
          c3iv_extract_add sp 268 hsp4 (by decide) (by clear hmod1; lia)
        rw [hag1 _ (Or.inr (by clear hmod1; lia)), hmodeRd]
      obtain ⟨trR, c1, imEnd, osEnd, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hsp1, h8_1, hagR,
        hosEndL, hrdEnd, hmodR⟩ :=
        ih (Nat.succ_pos m') (by clear hmod1; lia) { cD with pc :=
          0x560#32 } im1 sp pD mode os1 hos1L rfl hntD hnpD
          hld1 (by rw [getSReg_with_pc]; exact hregD.1) (by rw [getSReg_with_pc]; exact hregD.2.1)
          (by rw [getSReg_with_pc]; exact hregD.2.2) hspLo hsp4 hspHi hdLo hd4 hdHi hrd1 hmode1
      refine ⟨_, c1, imEnd, osEnd, ?_,
        (((((hblkP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hjS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hblkD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hldEnd, hsp1, h8_1, imemAgreeOutside_trans hag1 hagR,
        hosEndL, hrdEnd, ?_⟩
      · simp only [commProj_append,
          c3_commProj_evalMegaBlock_free c3IvShPrepOps (by decide),
          show commProj [(0x566#32, .pure)] = [] from rfl, hcmS,
          c3_commProj_evalMegaBlock_free c3IvShDecOps (by decide),
          show commProj [(0x56a#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · let M : Nat := if mode = 0#32 then n256 else p256
        change words32Nat osEnd % M = (2 ^ (30 * (m' + 1 + 1)) * words32Nat ws) % M
        change words32Nat osEnd % M = (2 ^ (30 * (m' + 1)) * words32Nat os1) % M at hmodR
        change words32Nat os1 % M = (2 ^ 30 * words32Nat ws) % M at hmod1
        rw [hmodR, Nat.mul_mod, hmod1, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_add,
          show 30 * (m' + 1) + 30 = 30 * (m' + 1 + 1) by lia]

private theorem c3_iv_exit_fin_exec (c20 : CSt) (im20 : Imem) (sp0 sp dstPtr pD mode : W32)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (x0 : Nat) (hx1 : 1 ≤ x0) (hxM : x0 < if mode = 0#32 then n256 else p256)
    (ds20 : L32) (hds20L : ds20.length = 8)
    (hd20Lt : words32Nat ds20 < if mode = 0#32 then n256 else p256)
    (hd20Mod : (words32Nat ds20 * x0) % (if mode = 0#32 then n256 else p256) =
      2 ^ 600 % (if mode = 0#32 then n256 else p256))
    (hspN : sp.toNat = sp0.toNat - 288)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000) (hsp4' : sp.toNat % 4 = 0)
    (hspHi' : sp.toNat + 288 ≤ 0x1000) (hspLo160 : megaImageBytes 3 + 0x40 ≤ sp.toNat)
    (hdstLo : megaImageBytes 3 ≤ dstPtr.toNat) (hdst4 : dstPtr.toNat % 4 = 0)
    (hdstHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdstDisj : sp0.toNat ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hdstDisjSp : sp.toNat + 288 ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp.toNat - 0x40)
    (hdLo : sp.toNat ≤ pD.toNat) (hd4 : pD.toNat % 4 = 0) (hdHi : pD.toNat + 32 ≤ sp.toNat + 172)
    (hrd20 : readWords im20 pD 8 = ds20)
    (h268_20 : im20.readWord ((sp + 268#32).extractLsb' 2 10) = mode)
    (h216_20 : im20.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr)
    (hpc20 : c20.pc = 0x572#32) (hnt20 : c20.trapped = false) (hnp20 : c20.pendingWb = none)
    (hld20 : MegaImemLoaded 3 im20) (hsp20 : getSReg c20 .x2 = sp) (h8_20 : getSReg c20 .x8 = pD) :
    ∃ trFin cFin imFin osFin,
      commProj trFin = [] ∧
      CoreIoExec 3 trFin (fun c im => c = c20 ∧ im = im20) (fun c im => c = cFin ∧ im = imFin) ∧
      cFin.pc = 0x590#32 ∧ cFin.trapped = false ∧ cFin.pendingWb = none ∧ MegaImemLoaded 3 imFin ∧
      getSReg cFin .x2 = sp ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp.toNat / 4 ≤ w.toNat) →
        (w.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ w.toNat) →
        imFin.readWord w = im20.readWord w) ∧
      osFin.length = 8 ∧ readWords imFin dstPtr 8 = osFin ∧
      (if mode = 0#32 then
         words32Nat osFin = (ordInvChain x0 * 2 ^ 256) % n256
       else
         words32Nat osFin < p256 ∧ (words32Nat osFin * x0) % p256 = 2 ^ 600 % p256) := by
  have _ := hspHi
  let M : Nat := if mode = 0#32 then n256 else p256
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h268Loc : isLocalWordAddr (sp + 268#32) :=
    c3iv_sp_local sp 268 hsp4' (by decide) (by clear hd20Mod; lia)
  have h216Loc : isLocalWordAddr (sp + 216#32) :=
    c3iv_sp_local sp 216 hsp4' (by decide) (by clear hd20Mod; lia)
  let rFC := evalMegaBlock c3IvFinChkOps c20 im20 []
  have hblkFC := coreIoExec_of_megaBlock 3 1 0x572 c3IvFinChkOps cert_ivFinChk c20 im20 []
    hpc20 hnt20 hnp20 hld20 (by
      simp only [c3IvFinChkOps, mpC, mp0, mpL, hsp20, i64w (268 : Int64) 268#32,
                h268Loc, and_self])
  dsimp only at hblkFC
  have hpcFC : rFC.1.pc = 0x576#32 := by rw [evalMegaBlock_pc, hpc20]; decide
  have hntFC : rFC.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt20
  have hnpFC : rFC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp20
  have hregFC : getSReg rFC.1 .x2 = sp ∧ getSReg rFC.1 .x8 = pD ∧ getSReg rFC.1 .x13 = mode := by
    simp only [rFC, c3IvFinChkOps, evC, ev0, exL, getSReg_with_pc,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp20, h8_20,
        i64w (268 : Int64) 268#32, h268_20, and_self]
  have hbrM := coreIoExec_branch_tgt 3 0x576 1 .x13 .x0 18 2 0x588#32 0x578#32 cert_ivBrModeP
    (by decide) (by decide) (by decide) rFC.1 im20 hpcFC hntFC hnpFC hld20
  rcases hmode with rfl | rfl
  · have hcF : branchCond 1 (getSReg rFC.1 .x13) (getSReg rFC.1 .x0) = false := by
      rw [hregFC.2.2, c3iv_getSReg_x0]; rfl
    have hbrMA : CoreIoExec 3 [(0x576#32, .pure)] (fun c im => c = rFC.1 ∧ im = im20)
        (fun c im => c = { rFC.1 with pc := 0x578#32 } ∧ im = im20 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrM
    have hbrM' : CoreIoExec 3 [(0x576#32, .pure)] (fun c im => c = rFC.1 ∧ im = im20)
        (fun c im => c = { rFC.1 with pc := 0x578#32 } ∧ im = im20) :=
      hbrMA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
    let rFN := evalMegaBlock c3IvFinNOps { rFC.1 with pc := 0x578#32 } im20 []
    have hblkFN := coreIoExec_of_megaBlock 3 4 0x578 c3IvFinNOps cert_ivFinN
      { rFC.1 with pc := 0x578#32 } im20 [] rfl hntFC hnpFC hld20
      (by simp only [c3IvFinNOps, mpC, mp0, mpB, mpI, mpL, getSReg_with_pc,
              hregFC.1, i64w (216 : Int64) 216#32, h216Loc, and_self])
    dsimp only at hblkFN
    have hpcFN : rFN.1.pc = 0x584#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntFN : rFN.1.trapped = false := (evalMegaBlock_trapped ..).trans hntFC
    have hnpFN : rFN.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpFC
    have hpcInv2 : (0x578#32 + 2#32 + 2#32 + (0#32 <<< 12) + 1352#32 : W32) = 0x0ac4#32 := by decide
    have hregFN : getSReg rFN.1 .x2 = sp ∧ getSReg rFN.1 .x10 = dstPtr ∧
        getSReg rFN.1 .x11 = pD ∧ getSReg rFN.1 .x12 = 0x0ac4#32 := by
      simp only [rFN, c3IvFinNOps, evC, ev0, exB, exI, exL, ebA, eiA,
          eiU, getSReg_with_pc, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
          ↓reduceIte, c3iv_getSReg_x0, BitVec.zero_add, hregFC.1, hregFC.2.1,
          i64w (216 : Int64) 216#32, i64w (0 : Int64) 0#32, i64w (1352 : Int64) 1352#32,
          h216_20, hpcInv2, and_self]
    have hjMN := coreIoExec_jal_tgt 3 0x584 .x1 (-764) 2 0x288#32 0x586#32 cert_ivJMulN
      (by decide) (by decide) (by decide) rFN.1 im20 hpcFN hntFN hnpFN hld20
    let cJMN := { setSReg rFN.1 .x1 0x586#32 with pc := 0x288#32 }
    have hInv2L : constInv2NR2Words.length = 8 := by decide
    have hInv2Lt : words32Nat constInv2NR2Words < n256 := by decide
    obtain ⟨trMN, cMN, imMN, hcmMN, hexMN, hpcMN, hntMN, hnpMN, hldMN, _, hspMN, hpresMN, hrdMN⟩ :=
      fe_mul_mod_n_exec cJMN im20 dstPtr pD 0x0ac4#32 sp 0x586#32 ds20 constInv2NR2Words
        hds20L hInv2L hd20Lt hInv2Lt hspLo160 hsp4'
          (Nat.le_trans (Nat.le_add_right sp.toNat 288) hspHi')
        hdstLo hdst4 hdstHi
        (by rcases hdstDisjSp with h1 | h2
            · exact Or.inl (Nat.le_trans (Nat.le_add_right sp.toNat 288) h1)
            · exact Or.inr h2)
        hd4 (Nat.le_trans hdHi (Nat.le_trans (Nat.add_le_add_left (by decide : 172 ≤ 288) sp.toNat)
          hspHi'))
        hrd20 (Or.inl hdLo) (by decide) (by decide)
        (c3_rodata_const_Inv2NR2 hld20)
        (Or.inr (Nat.le_trans (by decide : (0x0ac4#32).toNat + 32 ≤ megaImageBytes 3)
          (Nat.le_sub_of_add_le hspLo160)))
        rfl (by simp only [cJMN, setSReg_trapped, hntFN])
        (by simp only [cJMN, setSReg_pendingWb, hnpFN]) hld20
        (by simp only [cJMN, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregFN.1])
        (by simp only [cJMN, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
        (by simp only [cJMN, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregFN.2.1])
        (by simp only [cJMN, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregFN.2.2.1])
        (by simp only [cJMN, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregFN.2.2.2])
    have hjEx := coreIoExec_jal_tgt 3 0x586 .x0 10 2 0x590#32 0x588#32 cert_ivJExit
      (by decide) (by decide) (by decide) cMN imMN hpcMN hntMN hnpMN hldMN
    have hspecN : ordMontMul (words32Nat ds20) (words32Nat constInv2NR2Words) =
        (ordInvChain x0 * 2 ^ 256) % n256 := by
      have hxN : x0 < n256 := by simpa using hxM
      have hMeq : M = n256 := rfl
      have hd20N : (words32Nat ds20 * x0) % n256 = 2 ^ 600 % n256 := by
        simpa only [↓reduceIte] using hd20Mod
      have h1 := invVar_modN_spec hx1 hxN hd20N
      have hRR : (2 ^ 256 * n256RInv) % n256 = 1 := n256R_mul_RInv_mod
      have h1' := h1.2 1 (by decide)
      unfold ordMontMul ordMul at h1'
      have hl : (ordMontMul (words32Nat ds20) (words32Nat constInv2NR2Words) * n256RInv) % n256 =
          ordInvChain x0 % n256 := by simpa [ordMontMul, Nat.one_mul] using h1'
      have hlt : ordMontMul (words32Nat ds20) (words32Nat constInv2NR2Words) < n256 := h1.1
      obtain ⟨y, hy⟩ : ∃ y, y = ordMontMul (words32Nat ds20) (words32Nat constInv2NR2Words) :=
        ⟨_, rfl⟩
      rw [← hy] at hl hlt ⊢
      have hstep1 : y = (y * (2 ^ 256 * n256RInv)) % n256 := by
        rw [Nat.mul_mod, hRR, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
      have hstep2 : y * (2 ^ 256 * n256RInv) = (y * n256RInv) * 2 ^ 256 := by
        rw [Nat.mul_comm (2 ^ 256), Nat.mul_assoc]
      rw [hstep1, hstep2, Nat.mul_mod, hl, ← Nat.mul_mod]
    have hresLt : ordMontMul (words32Nat ds20) (words32Nat constInv2NR2Words) < 2 ^ 256 :=
      Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_pow256
    refine ⟨_, { cMN with pc := 0x590#32 }, imMN,
      natToWords32 8 (ordMontMul (words32Nat ds20) (words32Nat constInv2NR2Words)), ?_,
      ((((hblkFC.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbrM').trans
        (hblkFN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjMN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        ((hexMN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hjEx.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))),
      rfl, hntMN, hnpMN, hldMN, by rw [getSReg_with_pc]; exact hspMN,
      fun w hw1 hw2 => hpresMN w
        (by clear hd20Mod
            rcases hw1 with h | h; exact Or.inl (by lia); exact Or.inr h) hw2,
      natToWords32_length .., hrdMN, ?_⟩
    · simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3IvFinChkOps (by decide),
        show commProj [(0x576#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3IvFinNOps (by decide),
        show commProj [(0x584#32, .pure)] = [] from rfl, hcmMN,
        show commProj [(0x586#32, .pure)] = [] from rfl, List.nil_append]
    · simp only [↓reduceIte]
      rw [words32Nat_natToWords32,
        Nat.mod_eq_of_lt (show ordMontMul (words32Nat ds20) (words32Nat constInv2NR2Words) <
          2 ^ (32 * 8) from hresLt),
        hspecN]
  · have hcT : branchCond 1 (getSReg rFC.1 .x13) (getSReg rFC.1 .x0) = true := by
      rw [hregFC.2.2, c3iv_getSReg_x0]; decide
    have hbrMA : CoreIoExec 3 [(0x576#32, .pure)] (fun c im => c = rFC.1 ∧ im = im20)
        (fun c im => c = { rFC.1 with pc := 0x588#32 } ∧ im = im20 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrM
    have hbrM' : CoreIoExec 3 [(0x576#32, .pure)] (fun c im => c = rFC.1 ∧ im = im20)
        (fun c im => c = { rFC.1 with pc := 0x588#32 } ∧ im = im20) :=
      hbrMA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
    let rFP := evalMegaBlock c3IvFinPOps { rFC.1 with pc := 0x588#32 } im20 []
    have hblkFP := coreIoExec_of_megaBlock 3 3 0x588 c3IvFinPOps cert_ivFinP
      { rFC.1 with pc := 0x588#32 } im20 [] rfl hntFC hnpFC hld20
      (by simp only [c3IvFinPOps, mpC, mp0, mpB, mpI, mpL, getSReg_with_pc,
              hregFC.1, i64w (216 : Int64) 216#32, h216Loc, and_self])
    dsimp only at hblkFP
    have hpcFP : rFP.1.pc = 0x58e#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntFP : rFP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntFC
    have hnpFP : rFP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpFC
    have hregFP : getSReg rFP.1 .x2 = sp ∧ getSReg rFP.1 .x10 = dstPtr ∧
        getSReg rFP.1 .x11 = pD ∧ getSReg rFP.1 .x12 = 8#32 := by
      simp only [rFP, c3IvFinPOps, evC, ev0, exB, exI, exL, ebA, eiA,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, c3iv_getSReg_x0,
          BitVec.zero_add, hregFC.1, hregFC.2.1, i64w (216 : Int64) 216#32,
          i64w (8 : Int64) 8#32, h216_20, and_self]
    have hjCP := coreIoExec_jal_tgt 3 0x58e .x1 (-870) 2 0x228#32 0x590#32 cert_ivJCopyP
      (by decide) (by decide) (by decide) rFP.1 im20 hpcFP hntFP hnpFP hld20
    let cJCP := { setSReg rFP.1 .x1 0x590#32 with pc := 0x228#32 }
    obtain ⟨trCP, cCP, imCP, hcmCP, hexCP, hpcCP, hntCP, hnpCP, hldCP, hagCP, hrdCP, hfrCP⟩ :=
      c3_copy_w_exec 8 (by decide) (by decide) cJCP im20 dstPtr pD 0x590#32 ds20 hds20L rfl
        (by simp only [cJCP, setSReg_trapped, hntFP])
        (by simp only [cJCP, setSReg_pendingWb, hnpFP]) hld20
        (by simp only [cJCP, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
        (by simp only [cJCP, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregFP.2.1])
        (by simp only [cJCP, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregFP.2.2.1])
        (by simp only [cJCP, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregFP.2.2.2])
        hd4 (by clear hd20Mod; lia) hrd20 hdstLo hdst4 hdstHi
        (by clear hd20Mod
            rcases hdstDisj with h1 | h2
            · exact Or.inr (Or.inr (by lia))
            · exact Or.inr (Or.inl (by lia)))
    refine ⟨_, cCP, imCP, ds20, ?_,
      ((((hblkFC.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbrM').trans
        (hblkFP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjCP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexCP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
      hpcCP, hntCP, hnpCP, hldCP,
      by rw [hfrCP .x2 (by decide) (by decide) (by decide) (by decide)]
         simp only [cJCP, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
           hregFP.1],
      fun w _ hw2 => hagCP w hw2, hds20L, hrdCP,
      (by have hne : (1#32 = 0#32) = False := by decide
          exact ⟨by simpa only [hne, ↓reduceIte] using hd20Lt,
            by simpa only [hne, ↓reduceIte] using hd20Mod⟩)⟩
    simp only [commProj_append,
      c3_commProj_evalMegaBlock_free c3IvFinChkOps (by decide),
      show commProj [(0x576#32, .pure)] = [] from rfl,
      c3_commProj_evalMegaBlock_free c3IvFinPOps (by decide),
      show commProj [(0x58e#32, .pure)] = [] from rfl, hcmCP, List.nil_append]

private theorem c3_iv_exit_epi_exec (cFin : CSt) (imFin : Imem) (sp sp0 ra : W32)
    (h208Loc : isLocalWordAddr (sp + 208#32))
    (h208Fin : imFin.readWord ((sp + 208#32).extractLsb' 2 10) = ra)
    (hspAdd288 : sp + 288#32 = sp0) (hraEv : ra &&& ~~~1#32 = ra)
    (hpcFin : cFin.pc = 0x590#32) (hntFin : cFin.trapped = false) (hnpFin : cFin.pendingWb = none)
    (hldFin : MegaImemLoaded 3 imFin) (hspFin : getSReg cFin .x2 = sp) :
    ∃ trE cE,
      commProj trE = [] ∧
      CoreIoExec 3 trE (fun c im => c = cFin ∧ im = imFin)
        (fun c im => c = cE ∧ im = imFin ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cE.pc = ra ∧ cE.trapped = false ∧ cE.pendingWb = none ∧
      getSReg cE .x1 = ra ∧ getSReg cE .x2 = sp0 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  let rE := evalMegaBlock c3IvEpiOps cFin imFin []
  have hblkE := coreIoExec_of_megaBlock 3 2 0x590 c3IvEpiOps cert_ivEpi cFin imFin []
    hpcFin hntFin hnpFin hldFin (by simp only [c3IvEpiOps, mpC, mp0, mpI, mpL, hspFin,
                i64w (208 : Int64) 208#32, h208Loc, and_self])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x594#32 := by rw [evalMegaBlock_pc, hpcFin]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntFin
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpFin
  have hregE : getSReg rE.1 .x1 = ra ∧ getSReg rE.1 .x2 = sp0 := by
    simp only [rE, c3IvEpiOps, evC, ev0, exI, exL, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte,
        hspFin, i64w (208 : Int64) 208#32, i64w (288 : Int64) 288#32, h208Fin, hspAdd288,
        and_self]
  have hret := coreIoExec_jalr 3 0x594 .x1 cert_ivRet rE.1 imFin hpcE hntE hnpE hldFin
    (by rw [hregE.1]; exact hraEv)
  have hret' : CoreIoExec 3 [(0x594#32, .pure)] (fun c im => c = rE.1 ∧ im = imFin)
      (fun c im => c = { rE.1 with pc := ra } ∧ im = imFin ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hregE.1] using hret
  refine ⟨_, { rE.1 with pc := ra }, ?_,
    (hblkE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hret',
    rfl, hntE, hnpE, by rw [getSReg_with_pc]; exact hregE.1,
    by rw [getSReg_with_pc]; exact hregE.2⟩
  simp only [commProj_append, c3_commProj_evalMegaBlock_free c3IvEpiOps (by decide),
    show commProj [(0x594#32, .pure)] = [] from rfl, List.nil_append]

theorem c3_iv_exit_exec (c0 : CSt) (im0 : Imem) (sp0 dstPtr pD pF ra mode : W32)
    (B : Nat) (hB1 : 1 ≤ B) (hB20 : B ≤ 20) (hmode : mode = 0#32 ∨ mode = 1#32)
    (x0 : Nat) (hx1 : 1 ≤ x0) (hxM : x0 < if mode = 0#32 then n256 else p256)
    (ds : L32) (hdsL : ds.length = 8) (hdLt : words32Nat ds < if mode = 0#32 then n256 else p256)
    (fB : Int) (hfUnit : fB = 1 ∨ fB = -1)
    (hinv : ((words32Nat ds : Int) * (x0 : Int)) % ((if mode =
      0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * fB) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hdstLo : megaImageBytes 3 ≤ dstPtr.toNat) (hdst4 : dstPtr.toNat % 4 = 0)
    (hdstHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdstDisj : sp0.toNat ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hspD : let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
      sp.toNat ≤ pD.toNat ∧ pD.toNat % 4 = 0 ∧ pD.toNat + 32 ≤ sp.toNat + 172 ∧
      readWords im0 pD 8 = ds ∧
      megaImageBytes 3 ≤ pF.toNat ∧ pF.toNat % 4 = 0 ∧ pF.toNat + 4 ≤ sp.toNat + 108 ∧
      (im0.readWord (pF.extractLsb' 2 10)).toInt = fB ∧
      im0.readWord ((sp + 208#32).extractLsb' 2 10) = ra ∧
      im0.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr ∧
      im0.readWord ((sp + 224#32).extractLsb' 2 10) = pF ∧
      im0.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B ∧
      im0.readWord ((sp + 264#32).extractLsb' 2 10) =
        (if mode = 0#32 then 0x0a90#32 else 0x0a70#32) ∧
      im0.readWord ((sp + 268#32).extractLsb' 2 10) = mode)
    (hraEv : ra &&& ~~~1#32 = ra)
    (hpc : c0.pc = 0x540#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hsp : getSReg c0 .x2 = sp0 + (-288 : Int64).toBitVec.setWidth 32)
    (h10 : getSReg c0 .x10 = pD) :
    ∃ tr c1 im1 os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        (w.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ w.toNat) →
        im1.readWord w = im0.readWord w) ∧
      os.length = 8 ∧ readWords im1 dstPtr 8 = os ∧
      (if mode = 0#32 then
         words32Nat os = (ordInvChain x0 * 2 ^ 256) % n256
       else
         words32Nat os < p256 ∧ (words32Nat os * x0) % p256 = 2 ^ 600 % p256) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  rw [← hspDef] at hsp hspD
  have hspN : sp.toNat = sp0.toNat - 288 := by
    have hm : ((-288 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 288 := by decide
    rw [hspDef, BitVec.toNat_add, hm]
    have heq : sp0.toNat + (2 ^ 32 - 288) = (sp0.toNat - 288) + 2 ^ 32 := by lia
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
  have hsp4' : sp.toNat % 4 = 0 := by clear hinv hdLt hxM; lia
  have hspLo' : megaImageBytes 3 ≤ sp.toNat := by
    rw [hspN]
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 288 ≤
      0x160) _) hspLo)
  have hspHi' : sp.toNat + 288 ≤ 0x1000 := by clear hinv hdLt hxM; lia
  have hspAdd288 : sp + 288#32 = sp0 := by
    rw [hspDef, BitVec.add_assoc,
      show ((-288 : Int64).toBitVec.setWidth 32 + 288#32 : W32) = 0#32 from by decide,
      BitVec.add_zero]
  rcases hspD with ⟨hdLo, hd4, hdHi, hdRd, hfLo, hf4, hfHi, hf0Rd, hraRd, hdstRd, hpfRd,
    hBRd, hmodPtrRd, hmodeRd⟩
  have hdLoImg : megaImageBytes 3 ≤ pD.toNat := Nat.le_trans hspLo' hdLo
  have hspLo160 : megaImageBytes 3 + 0x40 ≤ sp.toNat := by clear hinv hdLt hxM; lia
  have hdstDisjSp : sp.toNat + 288 ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp.toNat - 0x40 := by
    clear hinv hdLt hxM
    rcases hdstDisj with h1 | h2
    · exact Or.inl (by lia)
    · exact Or.inr (by lia)
  let M : Nat := if mode = 0#32 then n256 else p256
  let pM : W32 := if mode = 0#32 then 0x0a90#32 else 0x0a70#32
  let ms : L32 := if mode = 0#32 then constNWords else constPWords
  have hM_odd : M % 2 = 1 := by rcases hmode with rfl | rfl <;> decide
  have hM_gt1 : 1 < M := by rcases hmode with rfl | rfl <;> decide
  have hmsL : ms.length = 8 := by rcases hmode with rfl | rfl <;> decide
  have hmsVal : words32Nat ms = M := by
    rcases hmode with rfl | rfl
    · simpa [ms, M] using words32Nat_constN
    · simpa [ms, M] using words32Nat_constP
  have hmsRd : ∀ im, MegaImemLoaded 3 im → readWords im pM 8 = ms := fun im hldI => by
    rcases hmode with rfl | rfl
    · exact c3_rodata_const_N hldI
    · exact c3_rodata_const_P hldI
  have hpM4 : pM.toNat % 4 = 0 := by rcases hmode with rfl | rfl <;> decide
  have hpMHi : pM.toNat + 32 ≤ 0x1000 := by rcases hmode with rfl | rfl <;> decide
  have hpMDisj : pM.toNat + 32 ≤ pD.toNat := by
    have hlo : pM.toNat + 32 ≤ megaImageBytes 3 := by rcases hmode with rfl | rfl <;> decide
    exact Nat.le_trans hlo hdLoImg
  -- 1. Sign fix (`0x540..0x554`)
  have h224Loc : isLocalWordAddr (sp + 224#32) :=
    c3iv_sp_local sp 224 hsp4' (by decide) (by clear hinv hdLt; lia)
  have hfLoc : isLocalWordAddr pF := by
    have h := c3iv_sp_local pF 0 hf4 (by decide) (by clear hinv hdLt; lia); simpa using h
  let rSI := evalMegaBlock c3IvSignInitOps c0 im0 []
  have hblkSI := coreIoExec_of_megaBlock 3 3 0x540 c3IvSignInitOps cert_ivSignInit c0 im0 []
    hpc hnt hnp hld (by simp only [c3IvSignInitOps, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw8,
                getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp,
                i64w (224 : Int64) 224#32, i64w (0 : Int64) 0#32, BitVec.add_zero,
                h224Loc, hpfRd, hfLoc, and_self])
  dsimp only at hblkSI
  have hpcSI : rSI.1.pc = 0x546#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntSI : rSI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpSI : rSI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregSI : getSReg rSI.1 .x2 = sp ∧ getSReg rSI.1 .x8 = pD ∧
      getSReg rSI.1 .x13 = im0.readWord (pF.extractLsb' 2 10) := by
    simp only [rSI, c3IvSignInitOps, evC, ev0, exB, exL, ebA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
        c3iv_getSReg_x0, BitVec.zero_add, hsp, h10, i64w (224 : Int64) 224#32,
        i64w (0 : Int64) 0#32, BitVec.add_zero, hpfRd, and_self]
  have hbrPos := coreIoExec_branch_tgt 3 0x546 3 .x13 .x0 14 4 0x554#32 0x54a#32 cert_ivBrPos
    (by decide) (by decide) (by decide) rSI.1 im0 hpcSI hntSI hnpSI hld
  have hfix := de_mod_sign_fix hM_odd hM_gt1 hdLt hfUnit hinv
  dsimp only at hfix
  obtain ⟨trSF, cSF, imSF, dsSF, hcmSF, hexSF, hpcSF, hntSF, hnpSF, hldSF, hspSF, h8SF,
    hagSF, hdsSFL, hrdSF, hdSFLt, hdSFMod⟩ :
      ∃ trSF cSF imSF dsSF,
        commProj trSF = [] ∧
        CoreIoExec 3 trSF (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cSF ∧ im = imSF) ∧
        cSF.pc = 0x554#32 ∧ cSF.trapped = false ∧ cSF.pendingWb = none ∧ MegaImemLoaded 3 imSF ∧
        getSReg cSF .x2 = sp ∧ getSReg cSF .x8 = pD ∧
        imemAgreeOutside im0 imSF (pD.toNat / 4) (pD.toNat / 4 + 8) ∧
        dsSF.length = 8 ∧ readWords imSF pD 8 = dsSF ∧
        words32Nat dsSF < M ∧ (words32Nat dsSF * x0) % M = 2 ^ (30 * B) % M := by
    rcases hfUnit with rfl | rfl
    · have hcT : branchCond 3 (getSReg rSI.1 .x13) (getSReg rSI.1 .x0) = true := by
        rw [hregSI.2.2, c3iv_getSReg_x0]; simp only [branchCond, BitVec.slt, hf0Rd]; decide
      have hbrPosA : CoreIoExec 3 [(0x546#32, .pure)] (fun c im => c = rSI.1 ∧ im = im0)
          (fun c im => c = { rSI.1 with pc := 0x554#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrPos
      have hbrPos' : CoreIoExec 3 [(0x546#32, .pure)] (fun c im => c = rSI.1 ∧ im = im0)
          (fun c im => c = { rSI.1 with pc := 0x554#32 } ∧ im = im0) :=
        hbrPosA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      simp only [show ¬ ((1 : Int) < 0) by decide, ↓reduceIte] at hfix
      refine ⟨_, { rSI.1 with pc := 0x554#32 }, im0, ds, ?_,
        (hblkSI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbrPos',
        rfl, hntSI, hnpSI, hld, by rw [getSReg_with_pc]; exact hregSI.1,
        by rw [getSReg_with_pc]; exact hregSI.2.1, fun _ _ => rfl, hdsL, hdRd, hfix.1, hfix.2⟩
      simp only [commProj_append, c3_commProj_evalMegaBlock_free c3IvSignInitOps (by decide),
        show commProj [(0x546#32, .pure)] = [] from rfl, List.nil_append]
    · have hcF : branchCond 3 (getSReg rSI.1 .x13) (getSReg rSI.1 .x0) = false := by
        rw [hregSI.2.2, c3iv_getSReg_x0]; simp only [branchCond, BitVec.slt, hf0Rd]; decide
      have hbrPosA : CoreIoExec 3 [(0x546#32, .pure)] (fun c im => c = rSI.1 ∧ im = im0)
          (fun c im => c = { rSI.1 with pc := 0x54a#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrPos
      have hbrPos' : CoreIoExec 3 [(0x546#32, .pure)] (fun c im => c = rSI.1 ∧ im = im0)
          (fun c im => c = { rSI.1 with pc := 0x54a#32 } ∧ im = im0) :=
        hbrPosA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      have h264Loc : isLocalWordAddr (sp + 264#32) :=
        c3iv_sp_local sp 264 hsp4' (by decide) (by clear hinv hdLt hfix; lia)
      let rNP := evalMegaBlock c3IvNegPrepOps { rSI.1 with pc := 0x54a#32 } im0 []
      have hblkNP := coreIoExec_of_megaBlock 3 3 0x54a c3IvNegPrepOps cert_ivNegPrep
        { rSI.1 with pc := 0x54a#32 } im0 [] rfl hntSI hnpSI hld
        (by simp only [c3IvNegPrepOps, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw10, reduceCtorEq,
                ↓reduceIte, hregSI.1, i64w (264 : Int64) 264#32, h264Loc, and_self])
      dsimp only at hblkNP
      have hpcNP : rNP.1.pc = 0x552#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
      have hntNP : rNP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSI
      have hnpNP : rNP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSI
      have hregNP : getSReg rNP.1 .x2 = sp ∧ getSReg rNP.1 .x8 = pD ∧ getSReg rNP.1 .x10 = pD ∧
          getSReg rNP.1 .x11 = pM ∧ getSReg rNP.1 .x12 = pD := by
        simp only [rNP, c3IvNegPrepOps, evC, ev0, exB, exL, ebA, getSReg_with_pc,
            getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
            getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, c3iv_getSReg_x0,
            BitVec.zero_add, hregSI.1, hregSI.2.1, i64w (264 : Int64) 264#32,
            hmodPtrRd, pM, and_self]
      have hjSb := coreIoExec_jal_tgt 3 0x552 .x1 (-794) 2 0x238#32 0x554#32 cert_ivJSub
        (by decide) (by decide) (by decide) rNP.1 im0 hpcNP hntNP hnpNP hld
      let cJSb := { setSReg rNP.1 .x1 0x554#32 with pc := 0x238#32 }
      obtain ⟨trSb, cSb, imSb, hcmSb, hexSb, hpcSb, hntSb, hnpSb, hldSb, hagSb, hrdSb, _, hfrSb⟩ :=
        c3_sub8_exec cJSb im0 pD pM pD 0x554#32 ms ds hmsL hdsL hdLoImg hd4 (by lia)
          hpM4 hpMHi (hmsRd im0 hld) hd4 (by lia) hdRd (Or.inr (Or.inr hpMDisj)) (Or.inl rfl)
          rfl (by simp only [cJSb, setSReg_trapped, hntNP])
          (by simp only [cJSb, setSReg_pendingWb, hnpNP]) hld
          (by simp only [cJSb, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            hregNP.2.2.1])
          (by simp only [cJSb, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            hregNP.2.2.2.1])
          (by simp only [cJSb, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            hregNP.2.2.2.2])
          (by simp only [cJSb, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      simp only [show ((-1 : Int) < 0) by decide, ↓reduceIte] at hfix
      have hMlt256 : M < 2 ^ 256 := by rcases hmode with rfl | rfl <;> decide
      have hmodSub : (words32Nat ms + 2 ^ 256 - words32Nat ds) % 2 ^ 256 = M - words32Nat ds := by
        rw [hmsVal]
        have heq : M + 2 ^ 256 - words32Nat ds = (M - words32Nat ds) + 2 ^ 256 := by lia
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
      rw [hmodSub] at hrdSb
      have hvalSb : words32Nat (natToWords32 8 (M - words32Nat ds)) = M - words32Nat ds := by
        rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (by lia)]
      refine ⟨_, cSb, imSb, natToWords32 8 (M - words32Nat ds), ?_,
        ((((hblkSI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbrPos').trans
          (hblkNP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjSb.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexSb.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
        hpcSb, hntSb, hnpSb, hldSb,
        by rw [hfrSb .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide) (by decide)]
           simp only [cJSb, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
             hregNP.1],
        by rw [hfrSb .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide) (by decide)]
           simp only [cJSb, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
             hregNP.2.1],
        hagSb, natToWords32_length .., hrdSb, by rw [hvalSb]; exact hfix.1,
        by rw [hvalSb]; exact hfix.2⟩
      simp only [commProj_append, c3_commProj_evalMegaBlock_free c3IvSignInitOps (by decide),
        show commProj [(0x546#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3IvNegPrepOps (by decide),
        show commProj [(0x552#32, .pure)] = [] from rfl, hcmSb, List.nil_append]
  -- 2. Shift to 20 batches (`0x554..0x572`)
  have h248SF : imSF.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B := by
    have hidx : ((sp + 248#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 62 :=
      c3iv_extract_add sp 248 hsp4' (by decide) (by lia)
    rw [hagSF _ (Or.inr (by lia)), hBRd]
  have h264SF : imSF.readWord ((sp + 264#32).extractLsb' 2 10) = pM := by
    have hidx : ((sp + 264#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 66 :=
      c3iv_extract_add sp 264 hsp4' (by decide) (by lia)
    rw [hagSF _ (Or.inr (by lia)), hmodPtrRd]
  have h268SF : imSF.readWord ((sp + 268#32).extractLsb' 2 10) = mode := by
    have hidx : ((sp + 268#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 67 :=
      c3iv_extract_add sp 268 hsp4' (by decide) (by lia)
    rw [hagSF _ (Or.inr (by lia)), hmodeRd]
  have h248Loc : isLocalWordAddr (sp + 248#32) :=
    c3iv_sp_local sp 248 hsp4' (by decide) (by clear hinv hdLt hfix; lia)
  let rSC := evalMegaBlock c3IvShChkOps cSF imSF []
  have hblkSC := coreIoExec_of_megaBlock 3 2 0x554 c3IvShChkOps cert_ivShChk cSF imSF []
    hpcSF hntSF hnpSF hldSF (by simp only [c3IvShChkOps, mpC, mp0, mpI, mpL, hspSF,
                i64w (248 : Int64) 248#32, h248Loc, and_self])
  dsimp only at hblkSC
  have hpcSC : rSC.1.pc = 0x558#32 := by rw [evalMegaBlock_pc, hpcSF]; decide
  have hntSC : rSC.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSF
  have hnpSC : rSC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSF
  have hregSC : getSReg rSC.1 .x2 = sp ∧ getSReg rSC.1 .x5 = w32 B ∧
      getSReg rSC.1 .x8 = pD ∧ getSReg rSC.1 .x13 = 20#32 := by
    simp only [rSC, c3IvShChkOps, evC, ev0, exI, exL, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
        c3iv_getSReg_x0, BitVec.zero_add, hspSF, h8SF, i64w (248 : Int64) 248#32,
        i64w (20 : Int64) 20#32, h248SF, and_self]
  have hbr20 := coreIoExec_branch_tgt 3 0x558 3 .x5 .x13 26 4 0x572#32 0x55c#32 cert_ivBrGe20
    (by decide) (by decide) (by decide) rSC.1 imSF hpcSC hntSC hnpSC hldSF
  obtain ⟨tr20, c20, im20, ds20, hcm20, hex20, hpc20, hnt20, hnp20, hld20, hsp20, h8_20,
    hag20, hds20L, hrd20, hd20Lt, hd20Mod⟩ :
      ∃ tr20 c20 im20 ds20,
        commProj tr20 = [] ∧
        CoreIoExec 3 tr20 (fun c im => c = cSF ∧ im = imSF) (fun c im => c = c20 ∧ im = im20) ∧
        c20.pc = 0x572#32 ∧ c20.trapped = false ∧ c20.pendingWb = none ∧ MegaImemLoaded 3 im20 ∧
        getSReg c20 .x2 = sp ∧ getSReg c20 .x8 = pD ∧
        imemAgreeOutside imSF im20 (pD.toNat / 4) (pD.toNat / 4 + 8) ∧
        ds20.length = 8 ∧ readWords im20 pD 8 = ds20 ∧
        words32Nat ds20 < M ∧ (words32Nat ds20 * x0) % M = 2 ^ 600 % M := by
    by_cases hB20Eq : B = 20
    · have hcT : branchCond 3 (getSReg rSC.1 .x5) (getSReg rSC.1 .x13) = true := by
        rw [hregSC.2.1, hregSC.2.2.2, hB20Eq]; decide
      have hbr20A : CoreIoExec 3 [(0x558#32, .pure)] (fun c im => c = rSC.1 ∧ im = imSF)
          (fun c im => c = { rSC.1 with pc := 0x572#32 } ∧ im = imSF ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr20
      have hbr20' : CoreIoExec 3 [(0x558#32, .pure)] (fun c im => c = rSC.1 ∧ im = imSF)
          (fun c im => c = { rSC.1 with pc := 0x572#32 } ∧ im = imSF) :=
        hbr20A.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      refine ⟨_, { rSC.1 with pc := 0x572#32 }, imSF, dsSF, ?_,
        (hblkSC.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbr20',
        rfl, hntSC, hnpSC, hldSF, by rw [getSReg_with_pc]; exact hregSC.1,
        by rw [getSReg_with_pc]; exact hregSC.2.2.1, fun _ _ => rfl, hdsSFL, hrdSF, hdSFLt,
        by rw [hB20Eq, show 30 * 20 = 600 from rfl] at hdSFMod; exact hdSFMod⟩
      simp only [commProj_append, c3_commProj_evalMegaBlock_free c3IvShChkOps (by decide),
        show commProj [(0x558#32, .pure)] = [] from rfl, List.nil_append]
    · have hcF : branchCond 3 (getSReg rSC.1 .x5) (getSReg rSC.1 .x13) = false := by
        rw [hregSC.2.1, hregSC.2.2.2]
        have hBN : (w32 B).toNat = B := c3iv_w32_toNat (by clear hinv hdLt hfix hdSFMod; lia)
        have hBI : (w32 B).toInt = (B : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, hBN]
          have : 2 * B < 2 ^ 32 := by clear hinv hdLt hfix hdSFMod; lia
          simp [this]
        simp only [branchCond, BitVec.slt, hBI, show (20#32 : W32).toInt = 20 from rfl]
        have : (B : Int) < 20 := by clear hinv hdLt hfix hdSFMod; lia
        simp [this]
      have hbr20A : CoreIoExec 3 [(0x558#32, .pure)] (fun c im => c = rSC.1 ∧ im = imSF)
          (fun c im => c = { rSC.1 with pc := 0x55c#32 } ∧ im = imSF ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr20
      have hbr20' : CoreIoExec 3 [(0x558#32, .pure)] (fun c im => c = rSC.1 ∧ im = imSF)
          (fun c im => c = { rSC.1 with pc := 0x55c#32 } ∧ im = imSF) :=
        hbr20A.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      let rCnt := evalMegaBlock c3IvShCntOps { rSC.1 with pc := 0x55c#32 } imSF []
      have hblkCnt := coreIoExec_of_megaBlock 3 1 0x55c c3IvShCntOps cert_ivShCnt
        { rSC.1 with pc := 0x55c#32 } imSF [] rfl hntSC hnpSC hldSF
        (by simp [c3IvShCntOps, mpC, mp0, mpB])
      dsimp only at hblkCnt
      have hpcCnt : rCnt.1.pc = 0x560#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
      have hntCnt : rCnt.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSC
      have hnpCnt : rCnt.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSC
      have hsub20 : (20#32 : W32) - w32 B = w32 (20 - B) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, show (20#32).toNat = 20 from rfl, c3iv_w32_toNat (by lia),
          c3iv_w32_toNat (by lia)]
        have heq : 2 ^ 32 - B + 20 = (20 - B) + 2 ^ 32 := by lia
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
      have hregCnt : getSReg rCnt.1 .x2 = sp ∧ getSReg rCnt.1 .x8 = pD ∧
          getSReg rCnt.1 .x9 = w32 (20 - B) := by
        simp only [rCnt, c3IvShCntOps, evC, ev0, exB, ebS, getSReg_with_pc,
            getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, hregSC.1, hregSC.2.1,
            hregSC.2.2.1, hregSC.2.2.2, hsub20, and_self]
      obtain ⟨trSL, cSL, imSL, osSL, hcmSL, hexSL, hpcSL, hntSL, hnpSL, hldSL, hspSL, h8SL,
        hagSL, hosSLL, hrdSL, hmodSL⟩ :=
        c3_iv_sh30_loop_exec (20 - B) (by clear hinv hdLt hfix hdSFMod; lia)
          (by clear hinv hdLt hfix hdSFMod; lia) rCnt.1 imSF sp pD mode dsSF hdsSFL
          hpcCnt hntCnt hnpCnt hldSF hregCnt.1 hregCnt.2.1 hregCnt.2.2 hspLo' hsp4'
            (by clear hinv hdLt hfix hdSFMod; lia)
          hdLoImg hd4 hdHi hrdSF h268SF
      have h264Loc : isLocalWordAddr (sp + 264#32) :=
        c3iv_sp_local sp 264 hsp4' (by decide) (by clear hinv hdLt hfix hdSFMod hmodSL; lia)
      have h264SL : imSL.readWord ((sp + 264#32).extractLsb' 2 10) = pM := by
        have hidx : ((sp + 264#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 66 :=
          c3iv_extract_add sp 264 hsp4' (by decide) (by lia)
        rw [hagSL _ (Or.inr (by lia)), h264SF]
      let rRP := evalMegaBlock c3IvShRedPrepOps cSL imSL []
      have hblkRP := coreIoExec_of_megaBlock 3 1 0x56c c3IvShRedPrepOps cert_ivShRedPrep cSL imSL []
        hpcSL hntSL hnpSL hldSL (by
          simp only [c3IvShRedPrepOps, mpC, mp0, mpL, hspSL, i64w (264 : Int64) 264#32,
                h264Loc, and_self])
      dsimp only at hblkRP
      have hpcRP : rRP.1.pc = 0x570#32 := by rw [evalMegaBlock_pc, hpcSL]; decide
      have hntRP : rRP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSL
      have hnpRP : rRP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSL
      have hregRP : getSReg rRP.1 .x2 = sp ∧ getSReg rRP.1 .x8 = pD ∧ getSReg rRP.1 .x12 = pM := by
        simp only [rRP, c3IvShRedPrepOps, evC, ev0, exL, getSReg_with_pc,
            getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hspSL, h8SL,
            i64w (264 : Int64) 264#32, h264SL, and_self]
      have hjRd := coreIoExec_jal_tgt 3 0x570 .x1 (-780) 2 0x264#32 0x572#32 cert_ivJShRed
        (by decide) (by decide) (by decide) rRP.1 imSL hpcRP hntRP hnpRP hldSL
      let cJRd := { setSReg rRP.1 .x1 0x572#32 with pc := 0x264#32 }
      obtain ⟨trRd, cRd, imRd, hcmRd, hexRd, hpcRd, hntRd, hnpRd, hldRd, hagRd, hrdRd, hspRd,
        h8Rd⟩ :=
        c3_red_once_exec cJRd imSL pD pM 0x572#32 osSL ms hosSLL hmsL hdLoImg hd4
          (by clear hinv hdLt hfix hdSFMod hmodSL; lia) hrdSL
          hpM4 hpMHi (hmsRd imSL hldSL) (Or.inr (Or.inr hpMDisj)) rfl
          (by simp only [cJRd, setSReg_trapped, hntRP])
          (by simp only [cJRd, setSReg_pendingWb, hnpRP]) hldSL
          (by simp only [cJRd, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            hregRP.2.1])
          (by simp only [cJRd, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            hregRP.2.2])
          (by simp only [cJRd, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      let osRed := if words32Nat osSL < M then osSL else natToWords32 8 (words32Nat osSL - M)
      have hosSL256 : words32Nat osSL < 2 ^ 256 := words32Nat_lt_pow256 hosSLL
      have h2M : 2 ^ 256 < 2 * M := by rcases hmode with rfl | rfl <;> decide
      have hosRedProps : osRed.length = 8 ∧ words32Nat osRed < M ∧
        words32Nat osRed % M = words32Nat osSL % M := by
        dsimp only [osRed]
        by_cases hlt : words32Nat osSL < M
        · rw [ite_eq_left hlt]; exact ⟨hosSLL, hlt, rfl⟩
        · rw [ite_eq_right hlt]
          have hsubLt : words32Nat osSL - M < M := by lia
          have hMlt256 : M < 2 ^ 256 := by rcases hmode with rfl | rfl <;> decide
          have hv : words32Nat (natToWords32 8 (words32Nat osSL - M)) = words32Nat osSL - M := by
            rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (by lia)]
          refine ⟨natToWords32_length .., by rw [hv]; exact hsubLt, ?_⟩
          rw [hv, Nat.mod_eq_of_lt hsubLt]
          have heq : words32Nat osSL = (words32Nat osSL - M) + M := by lia
          conv => rhs; rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsubLt]
      have hprodMod : (words32Nat osRed * x0) % M = 2 ^ 600 % M := by
        change words32Nat osSL % M = (2 ^ (30 * (20 - B)) * words32Nat dsSF) % M at hmodSL
        rw [Nat.mul_mod, hosRedProps.2.2, hmodSL, ← Nat.mul_mod, Nat.mul_assoc,
          Nat.mul_mod (2 ^ (30 * (20 - B))), hdSFMod, ← Nat.mul_mod, ← Nat.pow_add,
          show 30 * (20 - B) + 30 * B = 600 by clear hinv hdLt hfix hdSFMod hmodSL; lia]
      refine ⟨_, cRd, imRd, osRed, ?_,
        ((((((hblkSC.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbr20').trans
          (hblkCnt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexSL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hblkRP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjRd.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexRd.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
        hpcRd, hntRd, hnpRd, hldRd,
        by rw [hspRd]; simp only [cJRd, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregRP.1],
        h8Rd, imemAgreeOutside_trans hagSL hagRd, hosRedProps.1,
          by rw [hmsVal] at hrdRd; exact hrdRd,
        hosRedProps.2.1, hprodMod⟩
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3IvShChkOps (by decide),
        show commProj [(0x558#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3IvShCntOps (by decide), hcmSL,
        c3_commProj_evalMegaBlock_free c3IvShRedPrepOps (by decide),
        show commProj [(0x570#32, .pure)] = [] from rfl, hcmRd, List.nil_append]
  -- 3. Final scale (`0x572..0x590`) + Epilogue (`0x590..0x594`)
  have hagAllSF20 : imemAgreeOutside im0 im20 (pD.toNat / 4) (pD.toNat / 4 + 8) :=
    imemAgreeOutside_trans hagSF hag20
  have h268_20 : im20.readWord ((sp + 268#32).extractLsb' 2 10) = mode := by
    have hidx : ((sp + 268#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 67 :=
      c3iv_extract_add sp 268 hsp4' (by decide) (by lia)
    rw [hagAllSF20 _ (Or.inr (by lia)), hmodeRd]
  have h216_20 : im20.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr := by
    have hidx : ((sp + 216#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 54 :=
      c3iv_extract_add sp 216 hsp4' (by decide) (by lia)
    rw [hagAllSF20 _ (Or.inr (by lia)), hdstRd]
  have h208_20 : im20.readWord ((sp + 208#32).extractLsb' 2 10) = ra := by
    have hidx : ((sp + 208#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 52 :=
      c3iv_extract_add sp 208 hsp4' (by decide) (by lia)
    rw [hagAllSF20 _ (Or.inr (by lia)), hraRd]
  have h208Loc : isLocalWordAddr (sp + 208#32) :=
    c3iv_sp_local sp 208 hsp4' (by decide) (by clear hinv hdLt hfix hdSFMod hd20Mod; lia)
  have hd20Mod' : (words32Nat ds20 * x0) % (if mode = 0#32 then n256 else p256) =
      2 ^ 600 % (if mode = 0#32 then n256 else p256) := by
    dsimp only [M] at hd20Mod
    exact hd20Mod
  obtain ⟨trFin, cFin, imFin, osFin, hcmFin, hexFin, hpcFin, hntFin, hnpFin, hldFin, hspFin,
    hpresFin, hosFinL, hrdFin, hspecFin⟩ :=
    c3_iv_exit_fin_exec c20 im20 sp0 sp dstPtr pD mode hmode x0 hx1 hxM ds20 hds20L hd20Lt
      hd20Mod' hspN hspLo hsp4 hspHi hsp4' hspHi' hspLo160 hdstLo hdst4 hdstHi hdstDisj
      hdstDisjSp hdLo hd4 hdHi hrd20 h268_20 h216_20 hpc20 hnt20 hnp20 hld20 hsp20 h8_20
  -- Epilogue (`0x590..0x594`)
  have h208Fin : imFin.readWord ((sp + 208#32).extractLsb' 2 10) = ra := by
    clear hinv hdLt hfix hdSFMod hd20Mod hspecFin
    have hidx : ((sp + 208#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 52 :=
      c3iv_extract_add sp 208 hsp4' (by decide) (by lia)
    have hdstOut : sp.toNat / 4 + 52 < dstPtr.toNat / 4 ∨
      dstPtr.toNat / 4 + 8 ≤ sp.toNat / 4 + 52 := by
      rcases hdstDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia)
    rw [hpresFin _ (Or.inr (by lia)) (by rw [hidx]; exact hdstOut), h208_20]
  obtain ⟨trE, cE, hcmE, hexE, hpcE, hntE, hnpE, h1E, h2E⟩ :=
    c3_iv_exit_epi_exec cFin imFin sp sp0 ra h208Loc h208Fin hspAdd288 hraEv
      hpcFin hntFin hnpFin hldFin hspFin
  refine ⟨_, cE, imFin, osFin, ?_, ((hexSF.trans hex20).trans hexFin).trans hexE,
    hpcE, hntE, hnpE, hldFin, h1E, h2E, ?_, hosFinL, hrdFin, hspecFin⟩
  · simp only [commProj_append, hcmSF, hcm20, hcmFin, hcmE, List.nil_append]
  · intro w hw1 hw2
    have hwOutSp : w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp.toNat / 4 ≤ w.toNat := by
      clear hinv hdLt hfix hdSFMod hd20Mod
      rcases hw1 with h | h; exact Or.inl h; exact Or.inr (by lia)
    have hwOutPd : w.toNat < pD.toNat / 4 ∨ pD.toNat / 4 + 8 ≤ w.toNat := by
      clear hinv hdLt hfix hdSFMod hd20Mod
      rcases hw1 with h | h; exact Or.inl (by lia); exact Or.inr (by lia)
    rw [hpresFin w hwOutSp hw2, hagAllSF20 w hwOutPd]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
