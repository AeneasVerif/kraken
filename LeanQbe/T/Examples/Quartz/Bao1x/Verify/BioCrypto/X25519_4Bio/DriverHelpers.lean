/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedAddSub
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Shared Helpers for the 4 Per-Core Drivers (`X25519_4Bio.DriverHelpers`)

Provides reusable zero-Kraken-TCB lemmas shared across `Core0Driver`, `Core1Driver`,
`Core2Driver`, and `Core3Driver`:
- `coreIoExec_of_forall`: lifts pointwise `CoreIoExec` to arbitrary state predicates.
- `ladder4Round_all_lens`, `ladder4Loop_lens`, `sg4Run_lens`: length preservation for all
  protocol intermediates (needed for secret-independent PC traces and subroutine preconditions).
- `drv_readWords_eq_of_agree`, `drv_wr_ne`, `drv_wr_eq`: fast concrete stack frame helpers.
- `packedWord` + `packedWord_step`: exact 2-bit alternating packed ladder counter (`iter << 9 |
b_cur_all`)
  used identically by Core 2 (`128(sp)`) and Core 3 (`96(sp)`).
- `scalarBitWord` + `scalarBitMask_of_shift`: exact bit-extraction invariant for Core 0 & Core 1's
  MSB-first scalar shift loop (`bit_idx`, `word_idx`, `k_word`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)

@[expose] public section

/-! ## 1. `CoreIoExec` Universal Precondition Combinator & Memory Frame Helpers -/

theorem coreIoExec_of_forall {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {P Q : BioCoreState → Imem → Prop}
    (h : ∀ c0 im0, P c0 im0 → CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0) Q) :
    CoreIoExec cid tr P Q := by
  have h1 := coreIoExec_exists_left (α := { p : BioCoreState × Imem // P p.1 p.2 })
    (P := fun s c im => c = s.1.1 ∧ im = s.1.2)
    (fun s => h s.1.1 s.1.2 s.2)
  exact h1.conseq (fun c im hp => ⟨⟨(c, im), hp⟩, rfl, rfl⟩) (fun _ _ hq => hq)

theorem drv_wr_ne (im : Imem) (i j : BitVec 10) (v : BitVec 32) (h : (j == i) = false) :
    (im.writeWord i v).readWord j = im.readWord j := by
  rw [readWord_writeWord_ite, h]; rfl

theorem drv_wr_eq (im : Imem) (i j : BitVec 10) (v : BitVec 32) (h : i = j) :
    (im.writeWord i v).readWord j = v := by
  subst h; rw [readWord_writeWord_ite, beq_self_eq_true]; rfl

theorem drv_readWords_eq_of_agree {imA imB : Imem} {base : BitVec 32} {n lo hi : Nat}
    (hb : base.toNat + 4 * n ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (hag : imemAgreeOutside imA imB lo hi)
    (hdisj : base.toNat / 4 + n ≤ lo ∨ hi ≤ base.toNat / 4) :
    readWords imB base n = readWords imA base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords, List.cons.injEq]
    have hidx : (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have : base.toNat / 4 < 1024 := by omega
      rw [Nat.mod_eq_of_lt this]
    have h4 : (base + 4#32).toNat = base.toNat + 4 := by
      rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
    have hdisj' : (base + 4#32).toNat / 4 + k ≤ lo ∨ hi ≤ (base + 4#32).toNat / 4 := by
      rcases hdisj with hd | hd
      · left; omega
      · right; omega
    refine ⟨hag _ (by rcases hdisj with hd | hd <;> omega), ih (by omega) (by omega) hdisj'⟩

theorem drv_isStackAddr (cid : CoreId) (sp : BitVec 32) (ofs : Nat)
    (hspLo : coreStackBase cid ≤ sp.toNat) (hhi : sp.toNat + ofs + 4 ≤ 0x1000)
    (hal : sp.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (sp + BitVec.ofNat 32 ofs) := by
  have ht : (sp + BitVec.ofNat 32 ofs).toNat = sp.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, by omega⟩

theorem drv_isLocalAddr (sp : BitVec 32) (ofs : Nat)
    (hhi : sp.toNat + ofs + 4 ≤ 0x1000) (hal : sp.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (sp + BitVec.ofNat 32 ofs) := by
  have ht : (sp + BitVec.ofNat 32 ofs).toNat = sp.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

/-! ## 2. Ladder & SafeGCD Length Preservation -/

theorem drv_clampK4_len {k : List (BitVec 32)} (hk : k.length = 8) : (clampK4 k).length = 8 := by
  rcases k with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hk; done)
  rfl

theorem drv_clearU4_len {u : List (BitVec 32)} (hu : u.length = 8) : (clearU4 u).length = 8 := by
  rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hu; done)
  rfl

theorem drv_cswap8_eq_cswapWords (mask : BitVec 32) {a b : List (BitVec 32)}
    (ha : a.length = 8) (hb : b.length = 8) :
    cswap8 mask a b = cswapWords a b mask := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at ha; done)
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hb; done)
  rfl

theorem drv_ladder4Round_lens {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8) :
    let rd := ladder4Round u' kt st
    rd.x2s.length = 8 ∧ rd.z2s.length = 8 ∧ rd.x3s.length = 8 ∧ rd.z3s.length = 8 ∧
    rd.A.length = 8 ∧ rd.B.length = 8 ∧ rd.C.length = 8 ∧ rd.D.length = 8 ∧
    rd.AA.length = 8 ∧ rd.BB.length = 8 ∧ rd.DA.length = 8 ∧ rd.CB.length = 8 ∧
    rd.tSq.length = 8 ∧ rd.rMid.length = 11 ∧ rd.rHi.length = 11 ∧
    rd.next.x2.length = 8 ∧ rd.next.z2.length = 8 ∧ rd.next.x3.length = 8 ∧ rd.next.z3.length =
      8 := by
  dsimp only [ladder4Round]
  have hx2s : (cswapWords st.x2 st.x3 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hx2.trans hx3.symm), hx2]
  have hz2s : (cswapWords st.z2 st.z3 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hz2.trans hz3.symm), hz2]
  have hx3s : (cswapWords st.x3 st.x2 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hx3.trans hx2.symm), hx3]
  have hz3s : (cswapWords st.z3 st.z2 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hz3.trans hz2.symm), hz3]
  have hA := (pfAdd8_mod hx2s hz2s).1
  have hB := (pfSub8_mod hx2s hz2s).1
  have hC := (pfAdd8_mod hx3s hz3s).1
  have hD := (pfSub8_mod hx3s hz3s).1
  have hAA := (feSqr8_mod hA).1
  have hBB := (feSqr8_mod hB).1
  have hDA := (feMul8_mod hD hA).1
  have hCB := (feMul8_mod hC hB).1
  have hE := (pfSub8_mod hAA hBB).1
  have ha24E := (maddA24_8_mod hE hAA).1
  have hx3Sum := (pfAdd8_mod hDA hCB).1
  have hz3Diff := (pfSub8_mod hDA hCB).1
  have htSq := (feSqr8_mod hz3Diff).1
  let tSq := reduce512_8 (combaSqr16 (pfSub8
    (reduce512_8 (win4Mul16 (pfSub8 (cswapWords st.x3 st.x2 (st.swap ^^^ kt))
      (cswapWords st.z3 st.z2 (st.swap ^^^ kt)))
      (pfAdd8 (cswapWords st.x2 st.x3 (st.swap ^^^ kt))
        (cswapWords st.z2 st.z3 (st.swap ^^^ kt)))))
    (reduce512_8 (win4Mul16 (pfAdd8 (cswapWords st.x3 st.x2 (st.swap ^^^ kt))
      (cswapWords st.z3 st.z2 (st.swap ^^^ kt)))
      (pfSub8 (cswapWords st.x2 st.x3 (st.swap ^^^ kt))
        (cswapWords st.z2 st.z3 (st.swap ^^^ kt)))))))
  have hrMid := (mul3Rows11_exact hu (tSq.getD 2 0#32) (tSq.getD 3 0#32) (tSq.getD 4 0#32)).1
  have hrHi := (mul3Rows11_exact hu (tSq.getD 5 0#32) (tSq.getD 6 0#32) (tSq.getD 7 0#32)).1
  have hz3' : (reduce512_8 (mulLo2Merge16 u' (tSq.getD 0 0#32) (tSq.getD 1 0#32)
      (mul3Rows11 u' (tSq.getD 2 0#32) (tSq.getD 3 0#32) (tSq.getD 4 0#32))
      (mul3Rows11 u' (tSq.getD 5 0#32) (tSq.getD 6 0#32) (tSq.getD 7 0#32)))).length = 8 := by
    change tSq.length = 8 at htSq
    rcases tSq with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      (try simp at htSq; done)
    have hml := mulLo2Merge16_exact hu (show [t0, t1, t2, t3, t4, t5, t6, t7].length = 8 from rfl)
    exact (reduce512_8_mod hml.1).1
  exact ⟨hx2s, hz2s, hx3s, hz3s, hA, hB, hC, hD, hAA, hBB, hDA, hCB, htSq, hrMid, hrHi,
    (feMul8_mod hAA hBB).1, (feMul8_mod hE ha24E).1, (feSqr8_mod hx3Sum).1, hz3'⟩

theorem drv_ladder4Loop_lens (n : Nat) {k' u' : List (BitVec 32)} (hu : u'.length = 8)
    {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8) :
    let st' := ladder4Loop k' u' n st
    st'.x2.length = 8 ∧ st'.z2.length = 8 ∧ st'.x3.length = 8 ∧ st'.z3.length = 8 := by
  induction n generalizing st with
  | zero => exact ⟨hx2, hz2, hx3, hz3⟩
  | succ m ih =>
    have hl := drv_ladder4Round_lens hu (kt := scalarBitMask k' m) hx2 hz2 hx3 hz3
    exact ih hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem drv_sgUpdateFg_len (u v : BitVec 32) (f g : List (BitVec 32))
    (hl : f.length = g.length) (h2 : 2 ≤ f.length) :
    (sgUpdateFg u v f g).length = f.length := by
  rcases f with _ | ⟨f0, fs⟩; · simp at h2
  rcases g with _ | ⟨g0, gs⟩; · simp at hl
  have hfl : ∀ (a b : List (BitVec 32)) (p c : BitVec 32),
      a.length = b.length → 1 ≤ a.length → (sgFgLoop u v a b p c).length = a.length + 1 := by
    intro a; induction a with
    | nil => intro _ _ _ _ h1; simp at h1
    | cons ah at' iha =>
      intro b p c hab _
      cases b with
      | nil => simp at hab
      | cons bh bt' =>
        cases at' with
        | nil => cases bt' with | nil => rfl | cons _ _ => simp at hab
        | cons ah2 at2 =>
          cases bt' with
          | nil => simp at hab
          | cons bh2 bt2 =>
            simp only [sgFgLoop, List.length_cons]
            rw [iha (bh2 :: bt2) _ _ (by simpa using hab) (by simp)]
            simp only [List.length_cons]
  unfold sgUpdateFg; dsimp only
  rw [hfl fs gs _ _ (by simpa using hl) (by simp at h2; omega)]
  simp

theorem drv_sgUpdateDeBv_len (u v : BitVec 32) (d e : List (BitVec 32))
    (hd : d.length = 8) (he : e.length = 8) :
    (sgUpdateDeBv u v d e).length = 8 := by
  rcases d with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, _ | ⟨d7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hd; done)
  rcases e with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at he; done)
  rfl

theorem drv_sg4Run_lens {z2fr : List (BitVec 32)} (hz : z2fr.length = 8) :
    ∀ r ≤ 19,
      let st := sg4Run z2fr r
      st.f.length = (if r = 0 then 9 else sgNu (r - 1) + 1) ∧
      st.g.length = (if r = 0 then 9 else sgNu (r - 1) + 1) ∧
      st.d.length = 8 ∧ st.e.length = 8 := by
  intro r
  induction r with
  | zero => intro _; simp [sg4Run, sg4Init, p25519Limbs, hz, e0Words]
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hfL, hgL, hdL, heL⟩
    have hnuLe : sgNu k + 1 ≤ (if k = 0 then 9 else sgNu (k - 1) + 1) := by
      have : ∀ j : Nat, j < 19 → sgNu j + 1 ≤ (if j = 0 then 9 else sgNu (j - 1) + 1) := by
        intro j hj
        match j with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
            decide
        | n + 19 => omega
      exact this k (by omega)
    have hnuGe : 2 ≤ sgNu k + 1 := by unfold sgNu; split <;> omega
    have hftL : ((sg4Run z2fr k).f.take (sgNu k + 1)).length = sgNu k + 1 := by
      rw [List.length_take, hfL, Nat.min_eq_left hnuLe]
    have hgtL : ((sg4Run z2fr k).g.take (sgNu k + 1)).length = sgNu k + 1 := by
      rw [List.length_take, hgL, Nat.min_eq_left hnuLe]
    simp only [sg4Run, sg4Step, Nat.add_sub_cancel, show ¬(k + 1 = 0) by omega, ↓reduceIte]
    exact ⟨by rw [drv_sgUpdateFg_len _ _ _ _ (hftL.trans hgtL.symm) (by omega), hftL],
      by rw [drv_sgUpdateFg_len _ _ _ _ (hftL.trans hgtL.symm) (by omega), hftL],
      drv_sgUpdateDeBv_len _ _ _ _ hdL heL, drv_sgUpdateDeBv_len _ _ _ _ hdL heL⟩

/-! ## 3. Packed Ladder Counter (`iter << 9 | b_cur_all`) Helpers for Core 2 & Core 3 -/

def drvPackedWord (iter : Nat) : BitVec 32 :=
  (BitVec.ofNat 32 iter <<< 9) ||| (if iter % 2 = 0 then 0xaa#32 else 0x154#32)

theorem drv_packed_step (iter : Nat) (h : iter ≤ 254) :
    (drvPackedWord iter &&& 96#32) = (if iter % 2 = 0 then 32#32 else 64#32) ∧
    (drvPackedWord iter &&& 6#32) = (if iter % 2 = 0 then 2#32 else 4#32) ∧
    (0 < iter → (drvPackedWord iter ^^^ 0x1fe#32) + (-512 : Int64).toBitVec.setWidth 32 =
      drvPackedWord (iter - 1)) ∧
    (((drvPackedWord iter ^^^ 0x1fe#32) + (-512 : Int64).toBitVec.setWidth 32).slt 0#32 =
      decide (iter = 0)) := by
  have hm512 : (-512 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - 512) := by decide
  have hpacked_val : ∀ (n : Nat), n ≤ 254 → ∀ (m : BitVec 32), m.toNat < 512 →
      ((BitVec.ofNat 32 n <<< 9) ||| m).toNat = n * 512 + m.toNat := by
    intro n hn m hm
    have hshn : (BitVec.ofNat 32 n <<< 9).toNat = n * 512 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_or, hshn]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    by_cases hi : i < 9
    · have hpow : 512 = 2 ^ (9 - i) * 2 ^ i := by
        have : 2 ^ 9 = 512 := by decide
        rw [← this, ← Nat.pow_add]; congr 1; omega
      have heven : 2 ^ (9 - i) % 2 = 0 := by
        have : 9 - i = (8 - i) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos i),
        Nat.add_comm (n * _ * _), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
        Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod, bne_self_eq_false, Bool.false_or,
        Nat.add_mod, Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    · have hge : 9 ≤ i := by omega
      have hpow : 2 ^ i = 512 * 2 ^ (i - 9) := by
        have : 2 ^ 9 = 512 := by decide
        rw [← this, ← Nat.pow_add]; congr 1; omega
      have hlt : m.toNat < 2 ^ i := by
        calc m.toNat < 2 ^ 9 := by omega
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two,
        Nat.div_eq_of_lt hlt, Nat.zero_mod, bne_self_eq_false, Bool.or_false]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel _ (by decide : 0 < 512), Nat.add_comm (n * 512),
        Nat.add_mul_div_right _ _ (by decide : 0 < 512), Nat.div_eq_of_lt hm, Nat.zero_add]
  have hdist_and : ∀ (a m : BitVec 32), m.toNat < 512 →
      ((BitVec.ofNat 32 iter <<< 9) ||| a) &&& m = a &&& m := by
    intro a m hm
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h9 : i < 9
    · simp [h9]
    · have hmb : m.getLsbD i = false := by
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 512 ≤ 2 ^ i := calc 512 = 2 ^ 9 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega)]; rfl
      simp [hmb]
  have hxor_lo : ∀ (a b : BitVec 32), a.toNat < 512 → b.toNat < 512 →
      ((BitVec.ofNat 32 iter <<< 9) ||| a) ^^^ b = (BitVec.ofNat 32 iter <<< 9) ||| (a ^^^ b) := by
    intro a b ha hb
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h9 : i < 9
    · simp [h9]
    · have hab : a.getLsbD i = false ∧ b.getLsbD i = false := by
        have h512 : 512 ≤ 2 ^ i := calc 512 = 2 ^ 9 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        refine ⟨?_, ?_⟩
        · simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_eq_of_lt (by omega)]; rfl
        · simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_eq_of_lt (by omega)]; rfl
      simp [hab.1, hab.2]
  have hpv : (drvPackedWord iter ^^^ 0x1fe#32).toNat =
      iter * 512 + (if iter % 2 = 0 then 0x154 else 0xaa) := by
    unfold drvPackedWord
    by_cases hev : iter % 2 = 0
    · simp only [hev, ↓reduceIte]
      rw [hxor_lo 0xaa#32 0x1fe#32 (by decide) (by decide),
        show (0xaa#32 : BitVec 32) ^^^ 0x1fe#32 = 0x154#32 from rfl,
        hpacked_val iter h 0x154#32 (by decide)]; rfl
    · simp only [hev, ↓reduceIte]
      rw [hxor_lo 0x154#32 0x1fe#32 (by decide) (by decide),
        show (0x154#32 : BitVec 32) ^^^ 0x1fe#32 = 0xaa#32 from rfl,
        hpacked_val iter h 0xaa#32 (by decide)]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold drvPackedWord
    by_cases hev : iter % 2 = 0 <;> simp only [hev, ↓reduceIte, hdist_and _ 96#32 (by decide)] <;>
      decide
  · unfold drvPackedWord
    by_cases hev : iter % 2 = 0 <;> simp only [hev, ↓reduceIte, hdist_and _ 6#32 (by decide)] <;>
      decide
  · intro hpos
    apply BitVec.eq_of_toNat_eq
    rw [hm512, BitVec.toNat_add, hpv, BitVec.toNat_ofNat]
    have hprev : (drvPackedWord (iter - 1)).toNat =
        (iter - 1) * 512 + (if (iter - 1) % 2 = 0 then 0xaa else 0x154) := by
      unfold drvPackedWord
      by_cases hev : (iter - 1) % 2 = 0
      · simp only [hev, ↓reduceIte]; rw [hpacked_val (iter - 1) (by omega) 0xaa#32 (by decide)]; rfl
      · simp only [hev, ↓reduceIte]; rw [hpacked_val (iter - 1) (by omega) 0x154#32 (by decide)]
        rfl
    rw [hprev]
    by_cases hev : iter % 2 = 0
    · have hne : ¬((iter - 1) % 2 = 0) := by omega
      simp only [hev, hne, ↓reduceIte]; omega
    · have hne : (iter - 1) % 2 = 0 := by omega
      simp only [hev, hne, ↓reduceIte]; omega
  · rw [hm512, BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, hpv, BitVec.toNat_ofNat,
      show (0#32 : BitVec 32).toInt = 0 from rfl]
    by_cases hz : iter = 0
    · subst hz; decide
    · simp only [hz, decide_false, decide_eq_false_iff_not]
      by_cases hev : iter % 2 = 0
      · simp only [hev, ↓reduceIte]; split <;> omega
      · simp only [hev, ↓reduceIte]; split <;> omega

/-! ## 4. Core 0 & Core 1 MSB-First Scalar Shift Loop Helpers -/

/-- Remaining shifted scalar word held in `k_word` (`44(sp)` on C0, `172(sp)` on C1) at the
start of ladder iteration `iter ∈ 0..254`: bit `31` of `k_word` is bit `iter - 1` when
`iter % 32 > 0`, and `k_word = (k'[iter / 32]) <<< (32 - iter % 32)`. -/
def drvKWord (k' : List (BitVec 32)) (iter : Nat) : BitVec 32 :=
  (k'.getD (iter / 32) 0#32) <<< (32 - iter % 32)

theorem drv_srai31_eq_bitMask (w : BitVec 32) (sh : Nat) (hsh : sh < 32) :
    (w <<< sh).sshiftRight 31 = if w.getLsbD (31 - sh) then 0xffffffff#32 else 0#32 := by
  have hb : (w <<< sh).getLsbD 31 = w.getLsbD (31 - sh) := by
    simp only [BitVec.getLsbD_shiftLeft, show (31 : Nat) < 32 by decide, decide_true,
      show ¬(31 < sh) by omega, decide_false, Bool.not_false, Bool.true_and]
  have haux : ∀ x : BitVec 32,
      x.sshiftRight 31 = if x.getLsbD 31 then 0xffffffff#32 else 0#32 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_sshiftRight]
    by_cases h0 : i = 0
    · subst h0
      cases hx : x.getLsbD 31 <;> simp
    · have hge : ¬(31 + i < 32) := by omega
      simp only [hge, ↓reduceIte, BitVec.msb_eq_getLsbD_last]
      cases hx : x.getLsbD 31
      · simp
      · simp only [↓reduceIte, show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl,
          BitVec.getLsbD_allOnes, hi, decide_true, show ¬(32 ≤ i) by omega, decide_false,
          Bool.not_false, Bool.true_and]
  rw [haux, hb]

theorem drv_kWord_init (k' : List (BitVec 32)) :
    ((k'.getD 7 0#32) <<< 1).sshiftRight 31 = scalarBitMask k' 254 ∧
    ((k'.getD 7 0#32) <<< 1) <<< 1 = drvKWord k' 254 := by
  refine ⟨?_, ?_⟩
  · rw [drv_srai31_eq_bitMask _ 1 (by decide)]
    rfl
  · unfold drvKWord
    simp only [show 254 / 32 = 7 from rfl, show 32 - 254 % 32 = 2 from rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h2 : i < 2
    · by_cases h1 : i < 1
      · simp [h1, h2]
      · have hi1 : i = 1 := by omega
        subst hi1
        simp
    · simp [h2, show ¬(i < 1) by omega, show ¬(i - 1 < 1) by omega, show i - 1 < 32 by omega,
        show i - 1 - 1 = i - 2 by omega]

theorem drv_kWord_step (k' : List (BitVec 32)) (iter : Nat) (hpos : 0 < iter) (hle : iter ≤ 254) :
    let w := if iter % 32 = 0 then k'.getD (iter / 32 - 1) 0#32 else drvKWord k' iter
    w.sshiftRight 31 = scalarBitMask k' (iter - 1) ∧
    w <<< 1 = drvKWord k' (iter - 1) := by
  by_cases h0 : iter % 32 = 0
  · simp only [h0, ↓reduceIte]
    have hd : (iter - 1) / 32 = iter / 32 - 1 := by omega
    have hm : (iter - 1) % 32 = 31 := by omega
    refine ⟨?_, ?_⟩
    · have h := drv_srai31_eq_bitMask (k'.getD (iter / 32 - 1) 0#32) 0 (by decide)
      simp only [BitVec.shiftLeft_zero] at h
      rw [h]; unfold scalarBitMask; rw [hd, hm]
    · unfold drvKWord; rw [hd, hm]
  · simp only [h0, ↓reduceIte]
    have hd : (iter - 1) / 32 = iter / 32 := by omega
    have hm : (iter - 1) % 32 = iter % 32 - 1 := by omega
    have hsh : 32 - iter % 32 < 32 := by omega
    refine ⟨?_, ?_⟩
    · unfold drvKWord scalarBitMask
      rw [drv_srai31_eq_bitMask _ (32 - iter % 32) hsh, hd, hm, show 31 - (32 - iter % 32) =
        iter % 32 - 1 by omega]
    · unfold drvKWord; rw [hd, hm]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      have h1 : 32 - (iter % 32 - 1) = (32 - iter % 32) + 1 := by omega
      rw [h1]
      by_cases hlt : i < 32 - iter % 32 + 1
      · by_cases hi0 : i = 0
        · subst hi0; simp [show 0 < 32 - iter % 32 + 1 by omega]
        · simp [hlt, show i - 1 < 32 - iter % 32 by omega, show ¬(i < 1) by omega,
            show i - 1 < 32 by omega]
      · simp [hlt, show ¬(i < 1) by omega, show ¬(i - 1 < 32 - iter % 32) by omega,
          show i - 1 < 32 by omega, show i - 1 - (32 - iter % 32) = i - (32 - iter % 32 +
            1) by omega]

/-! ## 5. Exact Commutativity of `pfAdd8` and `win4Mul16` -/

theorem drv_limbs32Val_inj : ∀ {l1 l2 : List (BitVec 32)},
    l1.length = l2.length → limbs32Val l1 = limbs32Val l2 → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: as, b :: bs, hlen, hval => by
    simp only [limbs32Val] at hval
    have ha := a.isLt
    have hb := b.isLt
    have hab : a = b := BitVec.eq_of_toNat_eq (by omega)
    have htail : limbs32Val as = limbs32Val bs := by omega
    rw [hab, drv_limbs32Val_inj (Nat.succ.inj hlen) htail]

private theorem drv_bv32_add_ult_eq (a b : BitVec 32) :
    (a + b).ult b = decide (2 ^ 32 ≤ a.toNat + b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  omega

theorem drv_pfAdd8_comm (a b : List (BitVec 32)) : pfAdd8 a b = pfAdd8 b a := by
  have hult : ∀ x y : BitVec 32, (x + y).ult y = (y + x).ult x := fun x y => by
    rw [drv_bv32_add_ult_eq, drv_bv32_add_ult_eq, Nat.add_comm]
  have hStepA : ∀ x y c : BitVec 32, pfAddStepA x y c = pfAddStepA y x c := by
    intro x y c
    dsimp only [pfAddStepA]
    rw [hult x y, BitVec.add_comm x y]
  have hStepB : ∀ x y c : BitVec 32, pfAddStepB x y c = pfAddStepB y x c := by
    intro x y c
    dsimp only [pfAddStepB]
    have hsum : x + c + y = y + c + x := by
      rw [BitVec.add_assoc, BitVec.add_comm c y, ← BitVec.add_assoc, BitVec.add_comm x y,
        BitVec.add_assoc, BitVec.add_comm x c, ← BitVec.add_assoc]
    have hcar : (if (x + c + y).ult y then 1#32 else 0#32) +
        (if (x + c).ult c then 1#32 else 0#32) =
        (if (y + c + x).ult x then 1#32 else 0#32) +
        (if (y + c).ult c then 1#32 else 0#32) := by
      have hval : ∀ u v w : BitVec 32,
          ((if (u + w + v).ult v then 1#32 else 0#32) +
           (if (u + w).ult w then 1#32 else 0#32)).toNat =
          (u.toNat + v.toNat + w.toNat) / 2 ^ 32 := by
        intro u v w
        have hu := u.isLt
        have hv := v.isLt
        have hw := w.isLt
        rw [drv_bv32_add_ult_eq (u + w) v, drv_bv32_add_ult_eq u w]
        have huw : (u + w).toNat = (u.toNat + w.toNat) % 2 ^ 32 := BitVec.toNat_add u w
        by_cases hc1 : 2 ^ 32 ≤ u.toNat + w.toNat <;>
          by_cases hc2 : 2 ^ 32 ≤ (u + w).toNat + v.toNat <;>
          (simp only [hc1, hc2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
           simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
           omega)
      apply BitVec.eq_of_toNat_eq
      rw [hval x y c, hval y x c, Nat.add_comm x.toNat y.toNat]
    exact Prod.ext hsum hcar
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try rfl
  dsimp only [pfAdd8]
  rw [hult a7 b7, BitVec.add_comm a7 b7]
  simp only [hStepA a0 b0, hStepB a1 b1, hStepA a2 b2, hStepB a3 b3,
    hStepA a4 b4, hStepB a5 b5, hStepA a6 b6]

theorem drv_win4Mul16_comm {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    win4Mul16 a b = win4Mul16 b a := by
  have h1 := win4Mul16_exact ha hb
  have h2 := win4Mul16_exact hb ha
  exact drv_limbs32Val_inj (h1.1.trans h2.1.symm)
    (by rw [h1.2, h2.2, Nat.mul_comm])

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
