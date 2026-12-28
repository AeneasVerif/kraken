/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrSgDe
import Kraken.RISCV.Regs

/-!
# `safegcd_inv_p` (`0x324`) CT & `EcdhExec` Spec (`Ecdh1Bio.SubrSafeGcd`)

Verifies the complete 600-step SafeGCD modular inversion subroutine `safegcd_inv_p` (`0x324..0x3a6`)
of `p256_ecdh_1core` for BOTH nonzero inputs (`(out.val * z) % p256 = (2^600 * e0.val) % p256`)
and zero inputs (`z % p256 = 0 → out.val % p256 = 0`), reusing `SubrDivsteps`, `SubrSgFg`,
`SubrSgDe`, `SubrHelpers.ecdh_cnegLazy_spec`, `P256SafeGcdMath.divstep2_600_converges_p256`,
and lifting to `EcdhExec` via `ecdhExec_of_eventually_pred`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (divstep2Iter divstep2Spec)

@[expose] public section

/-! ## 1. SafeGCD Mathematical Invariant Bridges (`mDivstep2N` ↔ `divstep2Iter`) -/

private theorem sep_of_ac {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hp : P m) : Q m :=
  h ▸ hp

private theorem sep_eq_empty_right (a w : BitVec 32) :
    (Eq ((UInt32.ofBitVec w).At a) ⋆ Eq ∅) = Eq ((UInt32.ofBitVec w).At a) := by
  have h1 : (Eq ((UInt32.ofBitVec w).At a) ⋆ Eq ∅) = wordsAt a [w] := rfl
  rw [h1, wordsAt_eq_bytesAt_pub _ _ (by simp), UInt32.At]
  have hbytes : (UInt32.ofBitVec w).toBytes = words32ToBytes [w] := by
    have hbyte : ∀ (x : Int) (k : Nat),
        x % 256 = (((w.toNat / 2 ^ k) % 256 : Nat) : Int) →
        (x.take 8).toNat.toUInt8 = UInt8.ofBitVec (w.extractLsb' k 8) := fun x k hx => by
      have htake : x.take 8 = x % 256 := rfl
      rw [htake, hx, Int.toNat_natCast]
      apply UInt8.toBitVec_inj.mp; rw [UInt8.toBitVec_ofBitVec]; apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 8 ((w.toNat / 2 ^ k) % 256)).toNat = (w.extractLsb' k 8).toNat
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    have hw := w.isLt
    have hmod : w.toInt = (w.toNat : Int) ∨ w.toInt = (w.toNat : Int) - 2 ^ 32 := by
      rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]; split <;> omega
    simp only [words32ToBytes, List.append_nil, u32ToLEBytes, UInt32.toBytes, Int.toBytes]
    rw [hbyte _ 0 (by rcases hmod with h | h <;> omega),
      hbyte _ 8 (by rcases hmod with h | h <;> omega),
      hbyte _ 16 (by rcases hmod with h | h <;> omega),
      hbyte _ 24 (by rcases hmod with h | h <;> omega)]
  rw [hbytes]

private theorem fe8_evalWords32_toList (x : Fe8) : evalWords32 x.toList = x.val := by
  rcases x with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
  simp only [Fe8.val, Fe8.toList, evalWords32_cons, evalWords32_nil]; omega

private theorem safegcd_pos_mod_eq {out dn g e0 : Nat}
    (hout : out % p256 = dn % p256)
    (hdn : ((dn : Int) * (g % p256 : Nat)) % p256 = ((2 ^ 600 : Int) * e0) % p256) :
    (out * (g % p256)) % p256 = (2 ^ 600 * e0) % p256 := by
  have hcast : (((out * (g % p256)) % p256 : Nat) : Int) = (((2 ^ 600 * e0) % p256 : Nat) : Int) :=
    by
    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
    rw [Int.mul_emod, ← Int.natCast_emod, hout, Int.natCast_emod, ← Int.mul_emod]
    exact hdn
  exact Int.ofNat.inj hcast

private theorem safegcd_neg_mod_eq {out dn g e0 : Nat}
    (hout : out % p256 = (p256 - dn % p256) % p256)
    (hdn : ((dn : Int) * (g % p256 : Nat)) % p256 = ((2 ^ 600 : Int) * e0 * -1) % p256) :
    (out * (g % p256)) % p256 = (2 ^ 600 * e0) % p256 := by
  have hp0 : (0 : Nat) < p256 := p256_pos
  have hlt := Nat.mod_lt dn hp0
  have hnegI : ((out : Int) % (p256 : Int)) = (-(dn : Int)) % (p256 : Int) := by
    rw [← Int.natCast_emod, hout]
    by_cases h0 : dn % p256 = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self]
      have hdvd : (p256 : Int) ∣ (-(dn : Int)) := by
        have hdm := Nat.div_add_mod dn p256
        exact ⟨-((dn / p256 : Nat) : Int), by grind⟩
      exact (Int.emod_eq_zero_of_dvd hdvd).symm
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hq : -(dn : Int) =
          (p256 : Int) * (-((dn / p256 : Nat) : Int) - 1) + ((p256 - dn % p256 : Nat) : Int) := by
        have hdm := Nat.div_add_mod dn p256; grind
      rw [hq, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))]
  have hcast : (((out * (g % p256)) % p256 : Nat) : Int) = (((2 ^ 600 * e0) % p256 : Nat) : Int) :=
    by
    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
    rw [Int.mul_emod, hnegI, ← Int.mul_emod,
      show -(dn : Int) * (g % p256 : Nat) = -((dn : Int) * (g % p256 : Nat)) by grind]
    have h1 : (-((dn : Int) * (g % p256 : Nat))) % (p256 : Int) =
        (-((2 ^ 600 : Int) * (e0 : Int) * -1)) % (p256 : Int) := by
      have hsub : -((dn : Int) * (g % p256 : Nat)) =
          (-((2 ^ 600 : Int) * (e0 : Int) * -1)) -
            (((dn : Int) * (g % p256 : Nat)) - ((2 ^ 600 : Int) * (e0 : Int) * -1)) := by grind
      have hdvd : (p256 : Int) ∣ (((dn : Int) * (g % p256 : Nat)) -
        ((2 ^ 600 : Int) * (e0 : Int) * -1)) :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hdn, Int.sub_self, Int.zero_emod])
      rcases hdvd with ⟨k, hk⟩
      rw [hsub, hk, show (-((2 ^ 600 : Int) * (e0 : Int) * -1)) - (p256 : Int) * k =
        (-((2 ^ 600 : Int) * (e0 : Int) * -1)) + (p256 : Int) * (-k) by grind,
        Int.add_mul_emod_self_left]
    rw [h1,
      show -((2 ^ 600 : Int) * (e0 : Int) * -1) = ((2 : Nat) : Int) ^ 600 * (e0 : Int) by grind]
  exact Int.ofNat.inj hcast

private theorem mDivstep2N_m_bounds (k : Nat) (s : DivstepState) :
    (mDivstep2N k s).m.natAbs ≤ s.m.natAbs + 2 * k := by
  induction k generalizing s with
  | zero => simp [mDivstep2N]
  | succ n ih =>
    have hstep : (mDivstep2Step s).m.natAbs ≤ s.m.natAbs + 2 := by
      unfold mDivstep2Step
      by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
      · rw [ite_eq_left h1]; dsimp only; omega
      · rw [ite_eq_right h1]
        by_cases h2 : s.g % 2 ≠ 0
        · rw [ite_eq_left h2]; dsimp only; omega
        · rw [ite_eq_right h2]; dsimp only; omega
    have := ih (mDivstep2Step s)
    dsimp only [mDivstep2N]
    omega

private theorem mDivstep2Step_bounds {s : DivstepState} {B : Int}
    (hf : s.f.natAbs ≤ B.toNat) (hg : s.g.natAbs ≤ B.toNat) :
    (mDivstep2Step s).f.natAbs ≤ B.toNat ∧ (mDivstep2Step s).g.natAbs ≤ B.toNat := by
  unfold mDivstep2Step
  by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
  · rw [ite_eq_left h1]; dsimp only; omega
  · rw [ite_eq_right h1]
    by_cases h2 : s.g % 2 ≠ 0
    · rw [ite_eq_left h2]; dsimp only; omega
    · rw [ite_eq_right h2]; dsimp only; omega

private theorem mDivstep2N_bounds (k : Nat) {s : DivstepState} {B : Nat}
    (hf : s.f.natAbs ≤ B) (hg : s.g.natAbs ≤ B) :
    (mDivstep2N k s).f.natAbs ≤ B ∧ (mDivstep2N k s).g.natAbs ≤ B := by
  induction k generalizing s with
  | zero => exact ⟨hf, hg⟩
  | succ n ih =>
    have h1 := mDivstep2Step_bounds (B := (B : Int)) (by simpa using hf) (by simpa using hg)
    exact ih (by simpa using h1.1) (by simpa using h1.2)

private theorem mDivstep2Step_f_odd {s : DivstepState} (hf : s.f % 2 ≠ 0) :
    (mDivstep2Step s).f % 2 ≠ 0 := by
  unfold mDivstep2Step
  by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
  · rw [ite_eq_left h1]; exact h1.2
  · rw [ite_eq_right h1]
    by_cases h2 : s.g % 2 ≠ 0
    · rw [ite_eq_left h2]; exact hf
    · rw [ite_eq_right h2]; exact hf

private theorem mDivstep2N_f_odd (k : Nat) {s : DivstepState} (hf : s.f % 2 ≠ 0) :
    (mDivstep2N k s).f % 2 ≠ 0 := by
  induction k generalizing s with
  | zero => exact hf
  | succ n ih => exact ih (mDivstep2Step_f_odd hf)

private theorem mDivstep2N_zero_g (k : Nat) (m f : Int) :
    let s := mDivstep2N k ⟨m, f, 0, SwarMat.id⟩
    s.f = f ∧ s.g = 0 ∧ s.mat.v = 0 ∧ s.mat.q = 0 ∧ s.mat.r = 1 := by
  suffices ∀ (n : Nat) (s : DivstepState), s.g = 0 → s.mat.v = 0 → s.mat.q = 0 → s.mat.r = 1 →
      let sn := mDivstep2N n s
      sn.f = s.f ∧ sn.g = 0 ∧ sn.mat.v = 0 ∧ sn.mat.q = 0 ∧ sn.mat.r = 1 by
    exact this k ⟨m, f, 0, SwarMat.id⟩ rfl rfl rfl rfl
  intro n
  induction n with
  | zero => intro s hg hv hq hr; exact ⟨rfl, hg, hv, hq, hr⟩
  | succ j ih =>
    intro s hg hv hq hr
    have hstep : mDivstep2Step s = ⟨s.m - 1, s.f, 0, ⟨2 * s.mat.u, 2 * s.mat.v, s.mat.q,
      s.mat.r⟩⟩ := by
      unfold mDivstep2Step
      rw [hg]
      simp
    rw [mDivstep2N, hstep]
    exact ih _ rfl (by dsimp only; omega) hq hr

private theorem byDivstep2N_succ_right (n : Nat) (st : DivstepState) :
    byDivstep2N (n + 1) st = byDivstep2Step (byDivstep2N n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih => exact ih (byDivstep2Step st)

private theorem divstep2Iter_eq_mDivstep2N (k : Nat) (m f g : Int) :
    let s := mDivstep2N k ⟨m, f, g, SwarMat.id⟩
    let res := divstep2Iter k (-(2 * m + 1)) f g
    res.1 = -(2 * s.m + 1) ∧ res.2.1 = s.f ∧ res.2.2.1 = s.g := by
  have heq := mDivstep2N_equiv_byDivstep2N k ⟨m, f, g, SwarMat.id⟩
  suffices ∀ (n : Nat) (st : DivstepState),
      let b := byDivstep2N n st
      let r := divstep2Iter n st.m st.f st.g
      r.1 = b.m ∧ r.2.1 = b.f ∧ r.2.2.1 = b.g by
    have h := this k (⟨m, f, g, SwarMat.id⟩ : DivstepState).toBY
    dsimp only [DivstepState.toBY] at h heq
    rw [heq] at h
    exact h
  intro n st
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    rw [byDivstep2N_succ_right]
    dsimp only [divstep2Iter]
    rcases hr : divstep2Iter j st.m st.f st.g with ⟨d1, f1, g1, m1⟩
    rw [hr] at ih
    dsimp only at ih
    obtain ⟨hd1, hf1, hg1⟩ := ih
    dsimp only
    rw [hd1, hf1, hg1]
    grind [byDivstep2Step, divstep2Spec]

private theorem mDivstep2N_step_block (k1 k2 : Nat) (s0 : DivstepState) :
    let st := mDivstep2N k1 s0
    let sk := mDivstep2N k2 ⟨st.m, st.f, st.g, SwarMat.id⟩
    mDivstep2N (k1 + k2) s0 = ⟨sk.m, sk.f, sk.g, sk.mat.mul st.mat⟩ := by
  rw [mDivstep2N_add]
  have h := mDivstep2N_mul_right k2
    ⟨(mDivstep2N k1 s0).m, (mDivstep2N k1 s0).f, (mDivstep2N k1 s0).g, SwarMat.id⟩
    (mDivstep2N k1 s0).mat
  dsimp only [DivstepState.mulRight] at h
  rw [SwarMat.mul_id_left] at h
  exact h

private theorem evalWords32Int_top_le_one {ws : List (BitVec 32)} (h9 : ws.length = 9)
    (hb : (evalWords32Int ws).natAbs < 2 ^ 256) :
    (ws[8]'(by omega)).toInt.natAbs ≤ 1 := by
  match ws, h9 with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8], _ =>
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, evalWords32Int] at hb ⊢
    have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
    have := w4.isLt; have := w5.isLt; have := w6.isLt; have := w7.isLt
    omega

/-! ## 2. SafeGCD Stack Layout & Leakage Definitions -/

/-- Exact 56-word (`S0..S6`, `sp0+32..sp0+255`) workspace split into SafeGCD slots
`(g9, f9, fnew9, d8, e8, dnew8, m, q, r, rem, pad)`. -/
noncomputable def sgWorkAt (sp0 : BitVec 32)
    (gs fs fns : List (BitVec 32)) (dFe eFe dnFe : Fe8)
    (mv qv rv remv padv : BitVec 32) : Mem 32 → Prop :=
  wordsAt (sp0 + 32#32) gs ⋆
  wordsAt (sp0 + 68#32) fs ⋆
  wordsAt (sp0 + 104#32) fns ⋆
  fe8At (sp0 + 140#32) dFe ⋆
  fe8At (sp0 + 172#32) eFe ⋆
  fe8At (sp0 + 204#32) dnFe ⋆
  Eq ((UInt32.ofBitVec mv).At (sp0 + 236#32)) ⋆
  Eq ((UInt32.ofBitVec qv).At (sp0 + 240#32)) ⋆
  Eq ((UInt32.ofBitVec rv).At (sp0 + 244#32)) ⋆
  Eq ((UInt32.ofBitVec remv).At (sp0 + 248#32)) ⋆
  Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32))

/-- Repack 7 consecutive `Fe8` slots `S0..S6` (`sp0+32..sp0+255`) into `sgWorkAt` with exact
first 9 words `s0.toList ++ [s1.l0]`. -/
theorem fe8_s0_to_s6_eq_sgWork {sp0 : BitVec 32} {s0 s1 s2 s3 s4 s5 s6 : Fe8} :
    ∃ (fs fns : List (BitVec 32)) (dFe eFe dnFe : Fe8) (mv qv rv remv padv : BitVec 32),
      fs.length = 9 ∧ fns.length = 9 ∧
      (fe8At (sp0 + 32#32) s0 ⋆ fe8At (sp0 + 64#32) s1 ⋆ fe8At (sp0 + 96#32) s2 ⋆
       fe8At (sp0 + 128#32) s3 ⋆ fe8At (sp0 + 160#32) s4 ⋆ fe8At (sp0 + 192#32) s5 ⋆
       fe8At (sp0 + 224#32) s6) =
      sgWorkAt sp0 (s0.toList ++ [s1.l0]) fs fns dFe eFe dnFe mv qv rv remv padv := by
  let all56 := s0.toList ++ s1.toList ++ s2.toList ++ s3.toList ++
    s4.toList ++ s5.toList ++ s6.toList
  have hallLen : all56.length = 56 := by simp [all56, Fe8.toList]
  have hgsEq : all56.take 9 = s0.toList ++ [s1.l0] := by
    rcases s0 with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rcases s1 with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    rfl
  have hL : wordsAt (sp0 + 32#32) all56 =
      (fe8At (sp0 + 32#32) s0 ⋆ fe8At (sp0 + 64#32) s1 ⋆ fe8At (sp0 + 96#32) s2 ⋆
       fe8At (sp0 + 128#32) s3 ⋆ fe8At (sp0 + 160#32) s4 ⋆ fe8At (sp0 + 192#32) s5 ⋆
       fe8At (sp0 + 224#32) s6) := by
    have h8 : ∀ f : Fe8, f.toList.length = 8 := fun _ => rfl
    dsimp only [all56]
    repeat (rw [wordsAt_append _ _ _ (by simp [h8])])
    simp only [List.length_append, h8, ← fe8At_eq_wordsAt, BitVec.add_assoc,
      show (32#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = 64#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8)) : BitVec 32) = 96#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8 + 8)) : BitVec 32) = 128#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8 + 8 + 8)) : BitVec 32) = 160#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8 + 8 + 8 + 8)) : BitVec 32) = 192#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8 + 8 + 8 + 8 + 8)) : BitVec 32) = 224#32 by decide,
      Std.ExtHashMap.sep_assoc]
  let gs := all56.take 9
  let fs := (all56.drop 9).take 9
  let fns := (all56.drop 18).take 9
  let ds := (all56.drop 27).take 8
  let es := (all56.drop 35).take 8
  let dns := (all56.drop 43).take 8
  let tail5 := all56.drop 51
  have hgs : gs.length = 9 := by simp [gs, hallLen]
  have hfs : fs.length = 9 := by simp [fs, hallLen]
  have hfns : fns.length = 9 := by simp [fns, hallLen]
  have hds : ds.length = 8 := by simp [ds, hallLen]
  have hes : es.length = 8 := by simp [es, hallLen]
  have hdns : dns.length = 8 := by simp [dns, hallLen]
  have ht5 : tail5.length = 5 := by simp [tail5, hallLen]
  obtain ⟨dFe, hdFe⟩ := fe8_ofList_toList ds hds
  obtain ⟨eFe, heFe⟩ := fe8_ofList_toList es hes
  obtain ⟨dnFe, hdnFe⟩ := fe8_ofList_toList dns hdns
  rcases htail5 : all56.drop 51 with _ | ⟨mv, _ | ⟨qv, _ | ⟨rv, _ | ⟨remv, _ | ⟨padv, _ | _⟩⟩⟩⟩⟩
  · simp [tail5, htail5] at ht5
  · simp [tail5, htail5] at ht5
  · simp [tail5, htail5] at ht5
  · simp [tail5, htail5] at ht5
  · simp [tail5, htail5] at ht5
  · have hsplit : all56 = gs ++ fs ++ fns ++ dFe.toList ++ eFe.toList ++ dnFe.toList ++
        [mv, qv, rv, remv, padv] := by
      rw [hdFe, heFe, hdnFe]
      have h1 := List.take_append_drop 9 all56
      have h2 := List.take_append_drop 9 (all56.drop 9)
      have h3 := List.take_append_drop 9 (all56.drop 18)
      have h4 := List.take_append_drop 8 (all56.drop 27)
      have h5 := List.take_append_drop 8 (all56.drop 35)
      have h6 := List.take_append_drop 8 (all56.drop 43)
      simp only [List.drop_drop, Nat.reduceAdd] at h2 h3 h4 h5 h6
      dsimp only [gs, fs, fns, ds, es, dns]
      calc all56 = all56.take 9 ++ all56.drop 9 := h1.symm
        _ = all56.take 9 ++ ((all56.drop 9).take 9 ++ all56.drop 18) := by rw [h2]
        _ = all56.take 9 ++ ((all56.drop 9).take 9 ++
              ((all56.drop 18).take 9 ++ all56.drop 27)) := by rw [h3]
        _ = all56.take 9 ++ ((all56.drop 9).take 9 ++ ((all56.drop 18).take 9 ++
              ((all56.drop 27).take 8 ++ all56.drop 35))) := by rw [h4]
        _ = all56.take 9 ++ ((all56.drop 9).take 9 ++ ((all56.drop 18).take 9 ++
              ((all56.drop 27).take 8 ++ ((all56.drop 35).take 8 ++ all56.drop 43)))) := by rw [h5]
        _ = all56.take 9 ++ ((all56.drop 9).take 9 ++ ((all56.drop 18).take 9 ++
              ((all56.drop 27).take 8 ++ ((all56.drop 35).take 8 ++
                ((all56.drop 43).take 8 ++ all56.drop 51))))) := by rw [h6]
        _ = _ := by rw [htail5]; simp only [List.append_assoc]
    have hR : wordsAt (sp0 + 32#32) all56 =
        sgWorkAt sp0 gs fs fns dFe eFe dnFe mv qv rv remv padv := by
      rw [hsplit]
      have h8 : ∀ f : Fe8, f.toList.length = 8 := fun _ => rfl
      repeat (rw [wordsAt_append _ _ _ (by simp [hgs, hfs, hfns, h8])])
      simp only [List.length_append, hgs, hfs, hfns, h8, ← fe8At_eq_wordsAt, BitVec.add_assoc,
        show (32#32 + BitVec.ofNat 32 (4 * 9) : BitVec 32) = 68#32 by decide,
        show (32#32 + BitVec.ofNat 32 (4 * (9 + 9)) : BitVec 32) = 104#32 by decide,
        show (32#32 + BitVec.ofNat 32 (4 * (9 + 9 + 9)) : BitVec 32) = 140#32 by decide,
        show (32#32 + BitVec.ofNat 32 (4 * (9 + 9 + 9 + 8)) : BitVec 32) = 172#32 by decide,
        show (32#32 + BitVec.ofNat 32 (4 * (9 + 9 + 9 + 8 + 8)) : BitVec 32) = 204#32 by decide,
        show (32#32 + BitVec.ofNat 32 (4 * (9 + 9 + 9 + 8 + 8 + 8)) : BitVec 32) = 236#32 by decide]
      dsimp only [sgWorkAt, wordsAt]
      simp only [BitVec.add_assoc,
        show (236#32 + 4#32 : BitVec 32) = 240#32 by decide,
        show (240#32 + 4#32 : BitVec 32) = 244#32 by decide,
        show (244#32 + 4#32 : BitVec 32) = 248#32 by decide,
        show (248#32 + 4#32 : BitVec 32) = 252#32 by decide]
      rw [sep_eq_empty_right]
      simp only [Std.ExtHashMap.sep_assoc]
    dsimp only [gs] at hR
    rw [hgsEq] at hR
    exact ⟨fs, fns, dFe, eFe, dnFe, mv, qv, rv, remv, padv, hfs, hfns, hL.symm.trans hR⟩
  · simp [tail5, htail5] at ht5

/-- Repack `sgWorkAt` back into 7 arbitrary `Fe8` slots `S0..S6`. -/
theorem sgWork_eq_fe8_s0_to_s6 {sp0 : BitVec 32} {gs fs fns : List (BitVec 32)}
    {dFe eFe dnFe : Fe8} {mv qv rv remv padv : BitVec 32}
    (hgs : gs.length = 9) (hfs : fs.length = 9) (hfns : fns.length = 9) :
    ∃ s0 s1 s2 s3 s4 s5 s6 : Fe8,
      sgWorkAt sp0 gs fs fns dFe eFe dnFe mv qv rv remv padv =
      (fe8At (sp0 + 32#32) s0 ⋆ fe8At (sp0 + 64#32) s1 ⋆ fe8At (sp0 + 96#32) s2 ⋆
       fe8At (sp0 + 128#32) s3 ⋆ fe8At (sp0 + 160#32) s4 ⋆ fe8At (sp0 + 192#32) s5 ⋆
       fe8At (sp0 + 224#32) s6) := by
  let all56 := gs ++ fs ++ fns ++ dFe.toList ++ eFe.toList ++ dnFe.toList ++
    [mv, qv, rv, remv, padv]
  have h8 : ∀ f : Fe8, f.toList.length = 8 := fun _ => rfl
  have hallLen : all56.length = 56 := by simp [all56, hgs, hfs, hfns, h8]
  obtain ⟨s0, hs0⟩ := fe8_ofList_toList (all56.take 8) (by simp [hallLen])
  obtain ⟨s1, hs1⟩ := fe8_ofList_toList ((all56.drop 8).take 8) (by simp [hallLen])
  obtain ⟨s2, hs2⟩ := fe8_ofList_toList ((all56.drop 16).take 8) (by simp [hallLen])
  obtain ⟨s3, hs3⟩ := fe8_ofList_toList ((all56.drop 24).take 8) (by simp [hallLen])
  obtain ⟨s4, hs4⟩ := fe8_ofList_toList ((all56.drop 32).take 8) (by simp [hallLen])
  obtain ⟨s5, hs5⟩ := fe8_ofList_toList ((all56.drop 40).take 8) (by simp [hallLen])
  obtain ⟨s6, hs6⟩ := fe8_ofList_toList (all56.drop 48) (by simp [hallLen])
  have hR : wordsAt (sp0 + 32#32) all56 =
      sgWorkAt sp0 gs fs fns dFe eFe dnFe mv qv rv remv padv := by
    dsimp only [all56]
    repeat (rw [wordsAt_append _ _ _ (by simp [hgs, hfs, hfns, h8])])
    simp only [List.length_append, hgs, hfs, hfns, h8, ← fe8At_eq_wordsAt, BitVec.add_assoc,
      show (32#32 + BitVec.ofNat 32 (4 * 9) : BitVec 32) = 68#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (9 + 9)) : BitVec 32) = 104#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (9 + 9 + 9)) : BitVec 32) = 140#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (9 + 9 + 9 + 8)) : BitVec 32) = 172#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (9 + 9 + 9 + 8 + 8)) : BitVec 32) = 204#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (9 + 9 + 9 + 8 + 8 + 8)) : BitVec 32) = 236#32 by decide]
    dsimp only [sgWorkAt, wordsAt]
    simp only [BitVec.add_assoc,
      show (236#32 + 4#32 : BitVec 32) = 240#32 by decide,
      show (240#32 + 4#32 : BitVec 32) = 244#32 by decide,
      show (244#32 + 4#32 : BitVec 32) = 248#32 by decide,
      show (248#32 + 4#32 : BitVec 32) = 252#32 by decide]
    rw [sep_eq_empty_right]
    simp only [Std.ExtHashMap.sep_assoc]
  have hsplit : all56 = s0.toList ++ s1.toList ++ s2.toList ++ s3.toList ++
      s4.toList ++ s5.toList ++ s6.toList := by
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6]
    have h1 := List.take_append_drop 8 all56
    have h2 := List.take_append_drop 8 (all56.drop 8)
    have h3 := List.take_append_drop 8 (all56.drop 16)
    have h4 := List.take_append_drop 8 (all56.drop 24)
    have h5 := List.take_append_drop 8 (all56.drop 32)
    have h6 := List.take_append_drop 8 (all56.drop 40)
    simp only [List.drop_drop] at h2 h3 h4 h5 h6
    simp only [List.append_assoc]
    rw [h6, h5, h4, h3, h2, h1]
  have hL : wordsAt (sp0 + 32#32) all56 =
      (fe8At (sp0 + 32#32) s0 ⋆ fe8At (sp0 + 64#32) s1 ⋆ fe8At (sp0 + 96#32) s2 ⋆
       fe8At (sp0 + 128#32) s3 ⋆ fe8At (sp0 + 160#32) s4 ⋆ fe8At (sp0 + 192#32) s5 ⋆
       fe8At (sp0 + 224#32) s6) := by
    rw [hsplit]
    repeat (rw [wordsAt_append _ _ _ (by simp [h8])])
    simp only [List.length_append, h8, ← fe8At_eq_wordsAt, BitVec.add_assoc,
      show (32#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = 64#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8)) : BitVec 32) = 96#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8 + 8)) : BitVec 32) = 128#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8 + 8 + 8)) : BitVec 32) = 160#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8 + 8 + 8 + 8)) : BitVec 32) = 192#32 by decide,
      show (32#32 + BitVec.ofNat 32 (4 * (8 + 8 + 8 + 8 + 8 + 8)) : BitVec 32) = 224#32 by decide,
      Std.ExtHashMap.sep_assoc]
  exact ⟨s0, s1, s2, s3, s4, s5, s6, hR.symm.trans hL⟩

/-- Leakage of one round of `.Lsg_lp` (`isLast = true` on round 20 when `rem' = 0`). -/
noncomputable def sgRoundLeak (sp0 : BitVec 32) (isLast : Bool) : LeakTrace 32 :=
  [.fetch 0x358#32 2, .load (sp0 + 236#32) .W32,
   .fetch 0x35a#32 2, .load (sp0 + 68#32) .W32,
   .fetch 0x35c#32 2, .load (sp0 + 32#32) .W32,
   .fetch 0x35e#32 2, .jump] ++
  ecdhDivstepsNLeak sp0 0x360#32 ++
  [.fetch 0x360#32 2, .store (sp0 + 236#32) .W32,
   .fetch 0x362#32 2, .store (sp0 + 240#32) .W32,
   .fetch 0x364#32 2, .store (sp0 + 244#32) .W32,
   .fetch 0x366#32 2, .load (sp0 + 248#32) .W32,
   .fetch 0x368#32 2,
   .fetch 0x36a#32 2, .store (sp0 + 248#32) .W32,
   .fetch 0x36c#32 2, .fetch 0x36e#32 2, .jump] ++
  sgFg6832Leak sp0 (sp0 + 104#32) 0x370#32 ++
  [.fetch 0x370#32 2, .fetch 0x372#32 2, .jump] ++
  sgDe140172Leak sp0 (sp0 + 204#32) 0x374#32 ++
  [.fetch 0x374#32 2, .load (sp0 + 248#32) .W32,
   .fetch 0x376#32 4, .branch isLast] ++
  (if isLast then [] else
    [.fetch 0x37a#32 2, .load (sp0 + 240#32) .W32,
     .fetch 0x37c#32 2, .load (sp0 + 244#32) .W32,
     .fetch 0x37e#32 2, .fetch 0x380#32 2, .jump] ++
    sgFg6832Leak sp0 (sp0 + 32#32) 0x382#32 ++
    [.fetch 0x382#32 2, .fetch 0x384#32 2, .jump] ++
    sgDe140172Leak sp0 (sp0 + 172#32) 0x386#32 ++
    [.fetch 0x386#32 2, .fetch 0x388#32 2, .fetch 0x38a#32 2, .fetch 0x38c#32 2, .jump] ++
    copyWLoopLeak 0xb20#32 (sp0 + 104#32) (sp0 + 68#32) 9 ++
    [.fetch (0xb20#32 + 12#32) 2, .jalr 0x38e#32,
     .fetch 0x38e#32 2, .fetch 0x390#32 2, .fetch 0x392#32 2, .jump] ++
    copy8Leak (sp0 + 204#32) (sp0 + 140#32) 0x394#32 ++
    [.fetch 0x394#32 2, .jump])

/-- Loop leakage of `.Lsg_lp` for `n` remaining rounds (`n = 20` down to `1`). -/
noncomputable def sgLoopLeak (sp0 : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 => sgRoundLeak sp0 (decide (k = 0)) ++ sgLoopLeak sp0 k

/-- Full `CtProfile.bao1x` leakage of `safegcd_inv_p` (`0x324..0x3a6`). -/
noncomputable def safegcdInvPLeak (sp0 inGPtr e0Ptr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x324#32 2, .store (sp0 + 12#32) .W32,
   .fetch 0x326#32 2, .store sp0 .W32,
   .fetch 0x328#32 2, .fetch 0x32a#32 2, .jump] ++
  feFreezeBodyLeak 0xac8#32 inGPtr ++ [.fetch (0xac8#32 + 84#32) 4, .jump] ++
  lazyFoldAddLeak 0x88c#32 (sp0 + 32#32) 0x32c#32 ++
  [.fetch 0x32c#32 2, .store (sp0 + 64#32) .W32,
   .fetch 0x32e#32 2, .fetch 0x330#32 2, .fetch 0x332#32 4, .jump] ++
  zeroWLoopLeak 0xb48#32 (sp0 + 68#32) 9 ++ [.fetch (0xb48#32 + 10#32) 2, .jalr 0x336#32,
   .fetch 0x336#32 2, .fetch 0x338#32 2,
   .fetch 0x33a#32 2, .store (sp0 + 68#32) .W32,
   .fetch 0x33c#32 2, .store (sp0 + 72#32) .W32,
   .fetch 0x33e#32 2, .store (sp0 + 76#32) .W32,
   .fetch 0x340#32 2,
   .fetch 0x342#32 2, .store (sp0 + 92#32) .W32,
   .fetch 0x344#32 2, .store (sp0 + 96#32) .W32,
   .fetch 0x346#32 2, .fetch 0x348#32 2, .jump] ++
  zero8Leak (sp0 + 140#32) 0x34a#32 ++
  [.fetch 0x34a#32 2, .load sp0 .W32, .fetch 0x34c#32 2, .fetch 0x34e#32 2, .jump] ++
  copy8Leak e0Ptr (sp0 + 172#32) 0x350#32 ++
  [.fetch 0x350#32 2, .fetch 0x352#32 2, .store (sp0 + 236#32) .W32,
   .fetch 0x354#32 2, .fetch 0x356#32 2, .store (sp0 + 248#32) .W32] ++
  sgLoopLeak sp0 20 ++
  [.fetch 0x396#32 2, .fetch 0x398#32 2, .fetch 0x39a#32 2, .jump] ++
  copy8Leak (sp0 + 204#32) (sp0 + 256#32) 0x39c#32 ++
  [.fetch 0x39c#32 2, .load (sp0 + 136#32) .W32, .fetch 0x39e#32 2,
   .fetch 0x3a0#32 2, .fetch 0x3a2#32 2, .jump] ++
  cnegLazyLeak sp0 (sp0 + 256#32) 0x3a4#32 ++
  [.fetch 0x3a4#32 2, .load (sp0 + 12#32) .W32, .fetch 0x3a6#32 2, .jalr (ra &&& ~~~1#32)]

/-! ## 3. Single-Round Step & 20-Round Loop of `safegcd_inv_p` -/

/-- Round-start invariant at round `t` (`0 ≤ t ≤ 20`, `rem = 20 - t`) of `safegcd_inv_p`. -/
def SgRoundInv (z e0 t : Nat) (fs gs : List (BitVec 32)) (dFe eFe : Fe8) (mv : BitVec 32) : Prop :=
  let st := mDivstep2N (30 * t) ⟨-1, (p256 : Int), (z : Int), SwarMat.id⟩
  fs.length = 9 ∧ gs.length = 9 ∧
  evalWords32Int fs = st.f ∧ evalWords32Int gs = st.g ∧
  mv = BitVec.ofInt 32 st.m ∧
  ((dFe.val : Int) * (z : Int)) % (p256 : Int) =
    ((2 ^ (30 * t) : Int) * (e0 : Int) * st.f) % (p256 : Int) ∧
  ((eFe.val : Int) * (z : Int)) % (p256 : Int) =
    ((2 ^ (30 * t) : Int) * (e0 : Int) * st.g) % (p256 : Int) ∧
  (z = 0 → dFe.val = 0)

private theorem sgRound_continue_spec {sp0 : BitVec 32} {z e0 t rem : Nat}
    {st0 s30 : DivstepState}
    {f0 g0 : BitVec 32} {fr gr fns' : List (BitVec 32)} {dFe eFe dnFe' : Fe8}
    {padv : BitVec 32} {rf3' : RegFile 32} {dm7 : Mem 32} {csrs3 : CsrFile 32}
    {F : Mem 32 → Prop} {tr3' : LeakTrace 32}
    (hrem1 : rem ≠ 1) (hspAl : isAligned .W32 sp0 = true)
    (hsp3' : rf3'.get .sp = sp0)
    (hfr : (f0 :: fr).length = 9) (hgr : (g0 :: gr).length = 9) (hfns'9 : fns'.length = 9)
    (hfTop : ((f0 :: fr)[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28)
    (hgTop : ((g0 :: gr)[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28)
    (hfEq : evalWords32Int (f0 :: fr) = st0.f)
    (hgEq : evalWords32Int (g0 :: gr) = st0.g)
    (hdInv : ((dFe.val : Int) * (z : Int)) % (p256 : Int) =
      ((2 ^ (30 * t) : Int) * (e0 : Int) * st0.f) % (p256 : Int))
    (heInv : ((eFe.val : Int) * (z : Int)) % (p256 : Int) =
      ((2 ^ (30 * t) : Int) * (e0 : Int) * st0.g) % (p256 : Int))
    (hs30 : mDivstep2N (30 * (t + 1)) ⟨-1, (p256 : Int), (z : Int), SwarMat.id⟩ =
      { m := s30.m, f := s30.f, g := s30.g, mat := s30.mat.mul st0.mat })
    (hl1q : s30.mat.q.natAbs + s30.mat.r.natAbs ≤ 2 ^ 30)
    (hq32 : (BitVec.ofInt 32 s30.mat.q).toInt = s30.mat.q)
    (hr32 : (BitVec.ofInt 32 s30.mat.r).toInt = s30.mat.r)
    (hinvG : 2 ^ 30 * s30.g = s30.mat.q * st0.f + s30.mat.r * st0.g)
    (hfnVal : evalWords32Int fns' = s30.f)
    (hdnInv : ((dnFe'.val : Int) * (z : Int)) % (p256 : Int) =
      ((2 ^ (30 * (t + 1)) : Int) * (e0 : Int) * s30.f) % (p256 : Int))
    (hdnZero : z = 0 → dnFe'.val = 0)
    (hdm7 : dm7 =⋆ fe8At (sp0 + 204#32) dnFe' ⋆ fe8At (sp0 + 140#32) dFe ⋆
      fe8At (sp0 + 172#32) eFe ⋆ wordsAt (sp0 + 104#32) fns' ⋆
      wordsAt (sp0 + 68#32) (f0 :: fr) ⋆ wordsAt (sp0 + 32#32) (g0 :: gr) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (rem - 1))).At (sp0 + 248#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.r)).At (sp0 + 244#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.q)).At (sp0 + 240#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.m)).At (sp0 + 236#32)) ⋆
      Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
      Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = (if rem = 1 then pcAt 0#32 0x396 else pcAt 0#32 0x358) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        (∃ (gs' fs' fns'' : List (BitVec 32)) (dFe' eFe' dnFe'' : Fe8) (mv' qv' rv' : BitVec 32),
          gs'.length = 9 ∧ fs'.length = 9 ∧ fns''.length = 9 ∧
          (rem = 1 →
            let sFin := mDivstep2N 600 ⟨-1, (p256 : Int), (z : Int), SwarMat.id⟩
            evalWords32Int fns'' = sFin.f ∧
            ((dnFe''.val : Int) * (z : Int)) % (p256 : Int) =
              ((2 ^ 600 : Int) * (e0 : Int) * sFin.f) % (p256 : Int) ∧
            (z = 0 → dnFe''.val = 0)) ∧
          (rem ≠ 1 → SgRoundInv z e0 (t + 1) fs' gs' dFe' eFe' mv') ∧
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
            sgWorkAt sp0 gs' fs' fns'' dFe' eFe' dnFe'' mv' qv' rv'
              (BitVec.ofNat 32 (rem - 1)) padv ⋆ F)) ∧
        st.leak = tr3' ++
          ([.fetch 0x37a#32 2, .load (sp0 + 240#32) .W32,
            .fetch 0x37c#32 2, .load (sp0 + 244#32) .W32,
            .fetch 0x37e#32 2, .fetch 0x380#32 2, .jump] ++
           sgFg6832Leak sp0 (sp0 + 32#32) 0x382#32 ++
           [.fetch 0x382#32 2, .fetch 0x384#32 2, .jump] ++
           sgDe140172Leak sp0 (sp0 + 172#32) 0x386#32 ++
           [.fetch 0x386#32 2, .fetch 0x388#32 2, .fetch 0x38a#32 2,
            .fetch 0x38c#32 2, .jump] ++
           copyWLoopLeak 0xb20#32 (sp0 + 104#32) (sp0 + 68#32) 9 ++
           [.fetch (0xb20#32 + 12#32) 2, .jalr 0x38e#32,
            .fetch 0x38e#32 2, .fetch 0x390#32 2, .fetch 0x392#32 2, .jump] ++
           copy8Leak (sp0 + 204#32) (sp0 + 140#32) 0x394#32 ++
           [.fetch 0x394#32 2, .jump]))
      ⟨⟨⟨rf3', dm7, csrs3⟩, pcAt 0#32 0x37a⟩, tr3'⟩ := by
  have hal : ∀ k : Nat, k % 4 = 0 → isAligned .W32 (sp0 + BitVec.ofNat 32 k) = true :=
    fun k hk => isAligned32_add_const hspAl k hk
  have hqrB : (BitVec.ofInt 32 s30.mat.q).toInt.natAbs +
      (BitVec.ofInt 32 s30.mat.r).toInt.natAbs ≤ 2 ^ 30 := by
    rw [hq32, hr32]; exact hl1q
  refine reloc_lw_off (sz := 2) (off := 240) (rd := .s0) (rs1 := .sp)
    (v := BitVec.ofInt 32 s30.mat.q)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp3']; ecancel) (by rw [hsp3']; exact hal 240 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 244) (rd := .s1) (rs1 := .sp)
    (v := BitVec.ofInt 32 s30.mat.r)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [RegFile.get_set_of_ne _ (by decide), hsp3']; ecancel)
    (by rw [RegFile.get_set_of_ne _ (by decide), hsp3']; exact hal 244 (by decide)) ?_
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 32))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x380) (sz := 2) (rd := .ra) (delta := 0x28)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcFg2 : pcAt 0#32 (((0x380 : Nat) : Int) + (0x28 : Int64).toInt).toNat =
      pcAt 0x3a8#32 0 := by unfold pcAt; decide
  rw [hpcFg2]
  have hG1 : (2 ^ 30 : Int) ∣ (BitVec.ofInt 32 s30.mat.q).toInt * evalWords32Int (f0 :: fr) +
      (BitVec.ofInt 32 s30.mat.r).toInt * evalWords32Int (g0 :: gr) := by
    rw [hq32, hr32, hfEq, hgEq]
    exact ⟨s30.g, hinvG.symm⟩
  refine eventually_trans _ _ _ _
    (ecdh_sgFg6832_spec true hgr hfr hgr (fun _ => rfl) hspAl (hal 32 (by decide))
      hqrB hfTop hgTop hG1
      (R := fe8At (sp0 + 204#32) dnFe' ⋆ fe8At (sp0 + 140#32) dFe ⋆ fe8At (sp0 + 172#32) eFe ⋆
        wordsAt (sp0 + 104#32) fns' ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (rem - 1))).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.r)).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.q)).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.m)).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
        Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp3'])
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp3']; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)])
      (by dsimp only; rw [ite_eq_left rfl]; exact sep_of_ac (by ac_rfl) hdm7))
    fun st4 ⟨hpc4, hs04, hs14, hsp4, _, ⟨gs', hgs'9, hgs'Eq, hdm8⟩, hlk4⟩ => ?_
  have hpc382 : st4.ms.pc = pcAt 0#32 0x382 := by
    rw [hpc4, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st4 with ⟨⟨⟨rf4, dm8, csrs4⟩, pc4⟩, tr4⟩
  dsimp only at hpc382 hs04 hs14 hsp4 hdm8 hlk4
  subst hpc382
  rw [RegFile.get_set_same _ (by decide)] at hlk4
  rw [ite_eq_left rfl] at hdm8
  have hgnVal : evalWords32Int gs' = s30.g := by
    rw [hq32, hr32, hfEq, hgEq] at hgs'Eq
    exact Int.eq_of_mul_eq_mul_left (by decide) (hgs'Eq.trans hinvG.symm)
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 172))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x384) (sz := 2) (rd := .ra) (delta := 0x2c)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcDe2 : pcAt 0#32 (((0x384 : Nat) : Int) + (0x2c : Int64).toInt).toNat =
      pcAt 0x3b0#32 0 := by unfold pcAt; decide
  rw [hpcDe2]
  refine eventually_trans _ _ _ _
    (ecdh_sgDe140172_spec true (old := eFe) (dFe := dFe) (eFe := eFe)
      (fun _ => rfl) hspAl (hal 172 (by decide)) hqrB
      (R := wordsAt (sp0 + 32#32) gs' ⋆ wordsAt (sp0 + 68#32) (f0 :: fr) ⋆
        fe8At (sp0 + 204#32) dnFe' ⋆ wordsAt (sp0 + 104#32) fns' ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (rem - 1))).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.r)).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.q)).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.m)).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
        Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp4])
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hsp4]; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs04])
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs14])
      (by dsimp only; rw [ite_eq_left rfl]; exact sep_of_ac (by ac_rfl) hdm8))
    fun st5 ⟨hpc5, _, _, hsp5, _, ⟨eFe', he'Eq, _, _, hdm9⟩, hlk5⟩ => ?_
  have hpc386 : st5.ms.pc = pcAt 0#32 0x386 := by
    rw [hpc5, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st5 with ⟨⟨⟨rf5, dm9, csrs5⟩, pc5⟩, tr5⟩
  dsimp only at hpc386 hsp5 hdm9 hlk5
  subst hpc386
  rw [RegFile.get_set_same _ (by decide)] at hlk5
  rw [ite_eq_left rfl] at hdm9
  have he'Inv : ((eFe'.val : Int) * (z : Int)) % (p256 : Int) =
      ((2 ^ (30 * (t + 1)) : Int) * (e0 : Int) * s30.g) % (p256 : Int) := by
    rw [hq32, hr32] at he'Eq
    rw [he'Eq, show 30 * (t + 1) = 30 * t + 30 by omega]
    exact safegcd_batch_invariant_step p256_add_delta (by decide) p256Delta_lt_pow224
      s30.mat.q s30.mat.r st0.f st0.g s30.g z e0 dFe.val eFe.val (30 * t) 30
      (Fe8.val_lt dFe) (Fe8.val_lt eFe) hl1q hdInv heInv hinvG
  refine ecdh_aluBlock_step (byteLen := 6)
    [(2, .ADDI .a0 .sp (.int64 104)), (2, .ADDI .a1 .sp (.int64 68)),
     (2, .ADDI .a2 .x0 (.int64 9))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x38c) (sz := 2) (rd := .ra) (delta := 0x794)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCw : pcAt 0#32 (((0x38c : Nat) : Int) + (0x794 : Int64).toInt).toNat =
      pcAt 0xb20#32 0 := by unfold pcAt; decide
  rw [hpcCw]
  refine eventually_trans _ _ _ _
    (ecdh_copyW_spec (srcPtr := sp0 + 104#32) (dstPtr := sp0 + 68#32)
      (src := fns') (dst := f0 :: fr)
      (R := fe8At (sp0 + 140#32) dFe ⋆ fe8At (sp0 + 172#32) eFe' ⋆
        wordsAt (sp0 + 32#32) gs' ⋆ fe8At (sp0 + 204#32) dnFe' ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (rem - 1))).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.r)).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.q)).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.m)).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
        Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
      (by rw [hfns'9]; decide) (by rw [hfns'9]; decide)
      (by rw [hfns'9, hfr]) (hal 104 (by decide)) (hal 68 (by decide))
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hsp5]; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp5]; rfl)
      (by rw [hfns'9]; dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_x0]; decide)
      (by dsimp only; exact sep_of_ac (by ac_rfl) hdm9))
    fun st6 ⟨hpc6, hsp6, _, hdm10, hlk6⟩ => ?_
  have hpc38e : st6.ms.pc = pcAt 0#32 0x38e := by
    rw [hpc6, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp6' : st6.ms.data.regs.get .sp = sp0 := by
    rw [hsp6]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp5]
  rcases st6 with ⟨⟨⟨rf6, dm10, csrs6⟩, pc6⟩, tr6⟩
  dsimp only at hpc38e hsp6' hdm10 hlk6
  subst hpc38e
  rw [RegFile.get_set_same _ (by decide), hfns'9] at hlk6
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 204)), (2, .ADDI .a1 .sp (.int64 140))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x392) (sz := 2) (rd := .ra) (delta := 0x4f2)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC8 : pcAt 0#32 (((0x392 : Nat) : Int) + (0x4f2 : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt; decide
  rw [hpcC8]
  refine eventually_trans _ _ _ _
    (ecdh_copy8_spec (srcPtr := sp0 + 204#32) (dstPtr := sp0 + 140#32)
      (src := dnFe') (old := dFe)
      (R := wordsAt (sp0 + 104#32) fns' ⋆ wordsAt (sp0 + 68#32) fns' ⋆
        fe8At (sp0 + 172#32) eFe' ⋆ wordsAt (sp0 + 32#32) gs' ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (rem - 1))).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.r)).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.q)).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.m)).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
        Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
      (hal 204 (by decide)) (hal 140 (by decide))
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), hsp6']; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hsp6']; rfl)
      (by dsimp only; exact sep_of_ac (by ac_rfl) hdm10))
    fun st7 ⟨hpc7, _, _, hsp7, _, hdm11, hlk7⟩ => ?_
  have hpc394 : st7.ms.pc = pcAt 0#32 0x394 := by
    rw [hpc7, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp7' : st7.ms.data.regs.get .sp = sp0 := by
    rw [hsp7]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hsp6']
  rcases st7 with ⟨⟨⟨rf7, dm11, csrs7⟩, pc7⟩, tr7⟩
  dsimp only at hpc394 hsp7' hdm11 hlk7
  subst hpc394
  rw [RegFile.get_set_same _ (by decide)] at hlk7
  refine reloc_jal_step (off := 0x394) (sz := 2) (rd := .x0) (delta := -60)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  rw [RegFile.set_x0]
  refine .done _ ⟨by rw [ite_eq_right hrem1]; dsimp only [pcAt]; decide, hsp7',
    ⟨gs', fns', fns', dnFe', eFe', dnFe', BitVec.ofInt 32 s30.m,
      BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, hgs'9, hfns'9, hfns'9,
      fun h1 => absurd h1 hrem1,
      fun _ => ⟨hfns'9, hgs'9, by rw [hs30]; exact hfnVal, by rw [hs30]; exact hgnVal,
        by rw [hs30], by rw [hs30]; exact hdnInv, by rw [hs30]; exact he'Inv, hdnZero⟩,
      by dsimp only [sgWorkAt]; exact sep_of_ac (by ac_rfl) hdm11⟩, ?_⟩
  rw [hlk7, hlk6, hlk5, hlk4]
  simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp3']
  dsimp only [aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
    show (BitVec.ofNat 32 (896 + 2) : BitVec 32) = 898#32 from rfl,
    show (BitVec.ofNat 32 (900 + 2) : BitVec 32) = 902#32 from rfl,
    show (BitVec.ofNat 32 (902 + 2) : BitVec 32) = 904#32 from rfl,
    show (BitVec.ofNat 32 (902 + 2 + 2) : BitVec 32) = 906#32 from rfl,
    show (BitVec.ofNat 32 (908 + 2) : BitVec 32) = 910#32 from rfl,
    show (910#32 &&& ~~~1#32 : BitVec 32) = 910#32 from rfl,
    show (BitVec.ofNat 32 (910 + 2) : BitVec 32) = 912#32 from rfl,
    show (BitVec.ofNat 32 (914 + 2) : BitVec 32) = 916#32 from rfl]

private theorem sgRound_step_spec {sp0 : BitVec 32} {z e0 t rem : Nat}
    {gs fs fns : List (BitVec 32)} {dFe eFe dnFe : Fe8}
    {mv qv rv padv oldRaDs : BitVec 32} {d : MachineData 32} {F : Mem 32 → Prop} {tr : LeakTrace 32}
    (hzLt : z < p256) (hremPos : 1 ≤ rem) (htRem : t + rem = 20)
    (hspAl : isAligned .W32 sp0 = true) (hsp : d.regs.get .sp = sp0)
    (hfnsLen : fns.length = 9) (hinv : SgRoundInv z e0 t fs gs dFe eFe mv)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec oldRaDs).At (sp0 - 16#32)) ⋆
      sgWorkAt sp0 gs fs fns dFe eFe dnFe mv qv rv (BitVec.ofNat 32 rem) padv ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = (if rem = 1 then pcAt 0#32 0x396 else pcAt 0#32 0x358) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        (∃ (gs' fs' fns' : List (BitVec 32)) (dFe' eFe' dnFe' : Fe8) (mv' qv' rv' : BitVec 32),
          gs'.length = 9 ∧ fs'.length = 9 ∧ fns'.length = 9 ∧
          (rem = 1 →
            let sFin := mDivstep2N 600 ⟨-1, (p256 : Int), (z : Int), SwarMat.id⟩
            evalWords32Int fns' = sFin.f ∧
            ((dnFe'.val : Int) * (z : Int)) % (p256 : Int) =
              ((2 ^ 600 : Int) * (e0 : Int) * sFin.f) % (p256 : Int) ∧
            (z = 0 → dnFe'.val = 0)) ∧
          (rem ≠ 1 → SgRoundInv z e0 (t + 1) fs' gs' dFe' eFe' mv') ∧
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
            sgWorkAt sp0 gs' fs' fns' dFe' eFe' dnFe' mv' qv' rv'
              (BitVec.ofNat 32 (rem - 1)) padv ⋆ F)) ∧
        st.leak = tr ++ sgRoundLeak sp0 (decide (rem = 1)))
      ⟨⟨d, pcAt 0#32 0x358⟩, tr⟩ := by
  obtain ⟨hfs9, hgs9, hfEq, hgEq, hmEq, hdInv, heInv, hz0⟩ := hinv
  let st0 := mDivstep2N (30 * t) ⟨-1, (p256 : Int), (z : Int), SwarMat.id⟩
  have hpOddI : (p256 : Int) % 2 ≠ 0 := by decide
  have hst0Odd : st0.f % 2 ≠ 0 := mDivstep2N_f_odd (30 * t) hpOddI
  have hst0B : st0.f.natAbs ≤ p256 ∧ st0.g.natAbs ≤ p256 :=
    mDivstep2N_bounds (30 * t) (by simp) (by simp only [Int.natAbs_natCast]; omega)
  have hpLt := p256_lt_pow256
  have hfTop : (fs[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28 := by
    have h1 := evalWords32Int_top_le_one hfs9 (by rw [hfEq]; exact Nat.lt_of_le_of_lt hst0B.1 hpLt)
    omega
  have hgTop : (gs[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28 := by
    have h1 := evalWords32Int_top_le_one hgs9 (by rw [hgEq]; exact Nat.lt_of_le_of_lt hst0B.2 hpLt)
    omega
  rcases fs with _ | ⟨f0, fr⟩
  · cases hfs9
  rcases gs with _ | ⟨g0, gr⟩
  · cases hgs9
  have hfr : (f0 :: fr).length = 9 := hfs9
  have hgr : (g0 :: gr).length = 9 := hgs9
  have hal : ∀ k : Nat, k % 4 = 0 → isAligned .W32 (sp0 + BitVec.ofNat 32 k) = true :=
    fun k hk => isAligned32_add_const hspAl k hk
  have hfrNe : fr ≠ [] := by intro h; rw [h] at hfr; cases hfr
  have hgrNe : gr ≠ [] := by intro h; rw [h] at hgr; cases hgr
  have hf0Eq : f0 = BitVec.ofInt 32 st0.f := by
    rw [← hfEq]; exact (evalWords32Int_mod_pow32 f0 fr hfrNe).symm
  have hg0Eq : g0 = BitVec.ofInt 32 st0.g := by
    rw [← hgEq]; exact (evalWords32Int_mod_pow32 g0 gr hgrNe).symm
  refine reloc_lw_off (sz := 2) (off := 236) (rd := .a0) (rs1 := .sp) (v := mv)
    (R := Eq ((UInt32.ofBitVec oldRaDs).At (sp0 - 16#32)) ⋆
      wordsAt (sp0 + 32#32) (g0 :: gr) ⋆ wordsAt (sp0 + 68#32) (f0 :: fr) ⋆
      wordsAt (sp0 + 104#32) fns ⋆ fe8At (sp0 + 140#32) dFe ⋆ fe8At (sp0 + 172#32) eFe ⋆
      fe8At (sp0 + 204#32) dnFe ⋆ Eq ((UInt32.ofBitVec qv).At (sp0 + 240#32)) ⋆
      Eq ((UInt32.ofBitVec rv).At (sp0 + 244#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem)).At (sp0 + 248#32)) ⋆
      Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only [sgWorkAt] at hmem; rw [hsp]; ecancel)
      (by rw [hsp]; exact hal 236 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 68) (rd := .a1) (rs1 := .sp) (v := f0)
    (R := Eq ((UInt32.ofBitVec oldRaDs).At (sp0 - 16#32)) ⋆
      wordsAt (sp0 + 32#32) (g0 :: gr) ⋆ wordsAt (sp0 + 68#32 + 4#32) fr ⋆
      wordsAt (sp0 + 104#32) fns ⋆ fe8At (sp0 + 140#32) dFe ⋆ fe8At (sp0 + 172#32) eFe ⋆
      fe8At (sp0 + 204#32) dnFe ⋆ Eq ((UInt32.ofBitVec mv).At (sp0 + 236#32)) ⋆
      Eq ((UInt32.ofBitVec qv).At (sp0 + 240#32)) ⋆
      Eq ((UInt32.ofBitVec rv).At (sp0 + 244#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem)).At (sp0 + 248#32)) ⋆
      Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only [sgWorkAt, wordsAt] at hmem ⊢; rw [RegFile.get_set_of_ne _ (by decide),
      hsp]; ecancel)
    (by rw [RegFile.get_set_of_ne _ (by decide), hsp]; exact hal 68 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 32) (rd := .a2) (rs1 := .sp) (v := g0)
    (R := Eq ((UInt32.ofBitVec oldRaDs).At (sp0 - 16#32)) ⋆
      wordsAt (sp0 + 32#32 + 4#32) gr ⋆ wordsAt (sp0 + 68#32) (f0 :: fr) ⋆
      wordsAt (sp0 + 104#32) fns ⋆ fe8At (sp0 + 140#32) dFe ⋆ fe8At (sp0 + 172#32) eFe ⋆
      fe8At (sp0 + 204#32) dnFe ⋆ Eq ((UInt32.ofBitVec mv).At (sp0 + 236#32)) ⋆
      Eq ((UInt32.ofBitVec qv).At (sp0 + 240#32)) ⋆
      Eq ((UInt32.ofBitVec rv).At (sp0 + 244#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 rem)).At (sp0 + 248#32)) ⋆
      Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only [sgWorkAt, wordsAt] at hmem ⊢
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]; ecancel)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]
        exact hal 32 (by decide)) ?_
  refine reloc_jal_step (off := 0x35e) (sz := 2) (rd := .ra) (delta := 0x3fa)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcDs : pcAt 0#32 (((0x35e : Nat) : Int) + (0x3fa : Int64).toInt).toNat =
      pcAt 0x758#32 0 := by unfold pcAt; decide
  rw [hpcDs]
  rcases (⟨mDivstep2N 30 ⟨st0.m, st0.f, st0.g, SwarMat.id⟩, rfl⟩ :
      ∃ s30, s30 = mDivstep2N 30 ⟨st0.m, st0.f, st0.g, SwarMat.id⟩) with ⟨s30, hs30⟩
  have hstNext : mDivstep2N (30 * (t + 1)) ⟨-1, (p256 : Int), (z : Int), SwarMat.id⟩ =
      ⟨s30.m, s30.f, s30.g, s30.mat.mul st0.mat⟩ := by
    have hmul : 30 * (t + 1) = 30 * t + 30 := by omega
    rw [hmul, hs30]
    exact mDivstep2N_step_block (30 * t) 30 ⟨-1, (p256 : Int), (z : Int), SwarMat.id⟩
  have hinv30 := mDivstep2N_matrix_invariant 30 st0.m st0.f st0.g hst0Odd
  have hl1 := mDivstep2N_l1_bounds 30 st0.m st0.f st0.g
  have h32 := divsteps_30_s32_exact st0.m st0.f st0.g
  rw [← hs30] at hinv30 hl1 h32
  have hmBd : st0.m.natAbs ≤ 1 + 2 * (30 * t) :=
    mDivstep2N_m_bounds (30 * t) ⟨-1, (p256 : Int), (z : Int), SwarMat.id⟩
  refine eventually_trans _ _ _ _
    (ecdh_divstepsN_spec (sp0 := sp0) (oldRa := oldRaDs) (m := st0.m) (f := st0.f) (g := st0.g)
      (R := sgWorkAt sp0 (g0 :: gr) (f0 :: fr) fns dFe eFe dnFe mv qv rv
        (BitVec.ofNat 32 rem) padv ⋆ F)
      hspAl
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hmEq])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), hf0Eq])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hg0Eq])
      hst0Odd (by omega) (by omega) (by dsimp only; ecancel))
    fun st1 ⟨hpc1, hsp1, _, ha01, hs01, hs11, ht01, ht11, hdm1, hlk1⟩ => ?_
  have hpc360 : st1.ms.pc = pcAt 0#32 0x360 := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc360 hsp1 ha01 hs01 hs11 ht01 ht11 hdm1 hlk1
  subst hpc360
  rw [RegFile.get_set_same _ (by decide)] at hdm1 hlk1
  have h360eq : (0#32 + BitVec.ofNat 32 (0x35e + 2) : BitVec 32) = 0x360#32 := by decide
  rw [h360eq] at hdm1 hlk1
  rw [← hs30] at ha01 hs01 hs11 ht01 ht11
  generalize hmv30 : BitVec.ofInt 32 s30.m = mv30 at ha01
  generalize hqv30 : BitVec.ofInt 32 s30.mat.q = qv30 at ht01
  generalize hrv30 : BitVec.ofInt 32 s30.mat.r = rv30 at ht11
  refine reloc_sw_off (sz := 2) (off := 236) (rs2 := .a0) (rs1 := .sp) (old := mv)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only [sgWorkAt] at hdm1; rw [hsp1]; ecancel)
    (by rw [hsp1]; exact hal 236 (by decide)) fun dm2 hdm2 => ?_
  rw [hsp1, ha01] at hdm2
  refine reloc_sw_off (sz := 2) (off := 240) (rs2 := .t0) (rs1 := .sp) (old := qv)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1]; ecancel) (by rw [hsp1]; exact hal 240 (by decide)) fun dm3 hdm3 => ?_
  rw [hsp1, ht01] at hdm3
  refine reloc_sw_off (sz := 2) (off := 244) (rs2 := .t1) (rs1 := .sp) (old := rv)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1]; ecancel) (by rw [hsp1]; exact hal 244 (by decide)) fun dm4 hdm4 => ?_
  rw [hsp1, ht11] at hdm4
  refine reloc_lw_off (sz := 2) (off := 248) (rd := .t0) (rs1 := .sp) (v := BitVec.ofNat 32 rem)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1]; ecancel) (by rw [hsp1]; exact hal 248 (by decide)) ?_
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .t0 .t0 (.int64 (-1)))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hremNext : (evalAluOps (rf1.set .t0 (BitVec.ofNat 32 rem))
      [(2, .ADDI .t0 .t0 (.int64 (-1)))]).get .t0 = BitVec.ofNat 32 (rem - 1) := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hrf1' : ∀ r : Reg, r ≠ .t0 →
      (evalAluOps (rf1.set .t0 (BitVec.ofNat 32 rem))
        [(2, .ADDI .t0 .t0 (.int64 (-1)))]).get r = rf1.get r := fun r hr => by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ hr.symm, RegFile.get_set_of_ne _ hr.symm]
  refine reloc_sw_off (sz := 2) (off := 248) (rs2 := .t0) (rs1 := .sp) (old := BitVec.ofNat 32 rem)
    (R := Eq ((UInt32.ofBitVec rv30).At (sp0 + 244#32)) ⋆
      Eq ((UInt32.ofBitVec qv30).At (sp0 + 240#32)) ⋆
      Eq ((UInt32.ofBitVec mv30).At (sp0 + 236#32)) ⋆
      Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
      wordsAt (sp0 + 32#32) (g0 :: gr) ⋆ wordsAt (sp0 + 68#32) (f0 :: fr) ⋆
      wordsAt (sp0 + 104#32) fns ⋆ fe8At (sp0 + 140#32) dFe ⋆ fe8At (sp0 + 172#32) eFe ⋆
      fe8At (sp0 + 204#32) dnFe ⋆ Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only; rw [hrf1' .sp (by decide), hsp1]
        exact sep_of_ac (by ac_rfl) hdm4)
    (by rw [hrf1' .sp (by decide), hsp1]; exact hal 248 (by decide)) fun dm5 hdm5 => ?_
  rw [hrf1' .sp (by decide), hsp1, hremNext, ← hmv30, ← hqv30, ← hrv30] at hdm5
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 104))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x36e) (sz := 2) (rd := .ra) (delta := 0x3a)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcFg1 : pcAt 0#32 (((0x36e : Nat) : Int) + (0x3a : Int64).toInt).toNat =
      pcAt 0x3a8#32 0 := by unfold pcAt; decide
  rw [hpcFg1]
  have huvB : (BitVec.ofInt 32 s30.mat.u).toInt.natAbs +
    (BitVec.ofInt 32 s30.mat.v).toInt.natAbs ≤ 2 ^ 30 := by
    rw [h32.2.2.1, h32.2.2.2.1]; exact hl1.1
  have hqrB : (BitVec.ofInt 32 s30.mat.q).toInt.natAbs +
    (BitVec.ofInt 32 s30.mat.r).toInt.natAbs ≤ 2 ^ 30 := by
    rw [h32.2.2.2.2.1, h32.2.2.2.2.2]; exact hl1.2
  have hF1 : (2 ^ 30 : Int) ∣ (BitVec.ofInt 32 s30.mat.u).toInt * evalWords32Int (f0 :: fr) +
      (BitVec.ofInt 32 s30.mat.v).toInt * evalWords32Int (g0 :: gr) := by
    rw [h32.2.2.1, h32.2.2.2.1, hfEq, hgEq]
    exact ⟨s30.f, hinv30.2.1.symm⟩
  refine eventually_trans _ _ _ _
    (ecdh_sgFg6832_spec false hfnsLen hfr hgr (fun h => nomatch h) hspAl (hal 104 (by decide))
      huvB hfTop hgTop hF1
      (R := Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (rem - 1))).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.r)).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.q)).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.m)).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
        fe8At (sp0 + 140#32) dFe ⋆ fe8At (sp0 + 172#32) eFe ⋆
        fe8At (sp0 + 204#32) dnFe ⋆ Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1])
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp1]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs01])
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hs11])
      (by dsimp only; rw [ite_eq_right (by decide)]; exact sep_of_ac (by ac_rfl) hdm5))
    fun st2 ⟨hpc2, hs02, hs12, hsp2, _, ⟨fns', hfns'9, hfns'Eq, hdm6⟩, hlk2⟩ => ?_
  have hpc370 : st2.ms.pc = pcAt 0#32 0x370 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st2 with ⟨⟨⟨rf2, dm6, csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc370 hs02 hs12 hsp2 hdm6 hlk2
  subst hpc370
  rw [RegFile.get_set_same _ (by decide)] at hlk2
  have hfnVal : evalWords32Int fns' = s30.f := by
    rw [h32.2.2.1, h32.2.2.2.1, hfEq, hgEq] at hfns'Eq
    exact Int.eq_of_mul_eq_mul_left (by decide) (hfns'Eq.trans hinv30.2.1.symm)
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 204))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x372) (sz := 2) (rd := .ra) (delta := 0x3e)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcDe1 : pcAt 0#32 (((0x372 : Nat) : Int) + (0x3e : Int64).toInt).toNat =
      pcAt 0x3b0#32 0 := by unfold pcAt; decide
  rw [hpcDe1]
  refine eventually_trans _ _ _ _
    (ecdh_sgDe140172_spec false (old := dnFe) (dFe := dFe) (eFe := eFe)
      (fun h => nomatch h) hspAl (hal 204 (by decide)) huvB
      (R := wordsAt (sp0 + 104#32) fns' ⋆ wordsAt (sp0 + 68#32) (f0 :: fr) ⋆
        wordsAt (sp0 + 32#32) (g0 :: gr) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (rem - 1))).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.r)).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.mat.q)).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofInt 32 s30.m)).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
        Eq ((UInt32.ofBitVec padv).At (sp0 + 252#32)) ⋆ F)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp2])
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hsp2]; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs02])
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs12])
      (by dsimp only; rw [ite_eq_right (by decide)]
          rw [ite_eq_right (by decide)] at hdm6
          exact sep_of_ac (by ac_rfl) hdm6))
    fun st3 ⟨hpc3, _, _, hsp3, _, ⟨dnFe', hdnEq, _, _, hdm7⟩, hlk3⟩ => ?_
  have hpc374 : st3.ms.pc = pcAt 0#32 0x374 := by
    rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st3 with ⟨⟨⟨rf3, dm7, csrs3⟩, pc3⟩, tr3⟩
  dsimp only at hpc374 hsp3 hdm7 hlk3
  subst hpc374
  rw [RegFile.get_set_same _ (by decide)] at hlk3
  rw [ite_eq_right (by decide)] at hdm7
  have hdnInv : ((dnFe'.val : Int) * (z : Int)) % (p256 : Int) =
      ((2 ^ (30 * (t + 1)) : Int) * (e0 : Int) * s30.f) % (p256 : Int) := by
    rw [h32.2.2.1, h32.2.2.2.1] at hdnEq
    rw [hdnEq, show 30 * (t + 1) = 30 * t + 30 by omega]
    exact safegcd_batch_invariant_step p256_add_delta (by decide) p256Delta_lt_pow224
      s30.mat.u s30.mat.v st0.f st0.g s30.f z e0 dFe.val eFe.val (30 * t) 30
      (Fe8.val_lt dFe) (Fe8.val_lt eFe) hl1.1 hdInv heInv hinv30.2.1
  have hdnZero : z = 0 → dnFe'.val = 0 := fun hz => by
    rw [h32.2.2.1, h32.2.2.2.1] at hdnEq
    have hzst := mDivstep2N_zero_g (30 * t) (-1) (p256 : Int)
    have hz30 := mDivstep2N_zero_g 30 st0.m st0.f
    have hzg : st0.g = 0 := by subst hz; exact hzst.2.1
    have hzv : s30.mat.v = 0 := by rw [hs30, hzg]; exact hz30.2.2.1
    rw [hz0 hz, hzv] at hdnEq
    dsimp only [sgUpdateDe2Fold] at hdnEq
    simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.add_zero] at hdnEq
    exact Int.ofNat.inj hdnEq
  refine reloc_lw_off (sz := 2) (off := 248) (rd := .t0) (rs1 := .sp)
    (v := BitVec.ofNat 32 (rem - 1))
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp3]; ecancel) (by rw [hsp3]; exact hal 248 (by decide)) ?_
  have hbeqRem : ((rf3.set .t0 (BitVec.ofNat 32 (rem - 1))).get .t0 ==
      (rf3.set .t0 (BitVec.ofNat 32 (rem - 1))).get .x0) = decide (rem = 1) := by
    rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
    by_cases h1 : rem = 1
    · subst h1; decide
    · rw [decide_eq_false h1, beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat] at this
      omega
  refine reloc_beq_step (off := 0x376) (sz := 4) (rs1 := .t0) (rs2 := .x0) (delta := 32)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only
  rw [hbeqRem]
  by_cases hrem1 : rem = 1
  · rw [ite_eq_left hrem1, show decide (rem = 1) = true from decide_eq_true hrem1]
    simp only [↓reduceIte]
    have ht19 : 30 * (t + 1) = 600 := by omega
    refine .done _ ⟨by dsimp only [pcAt]; decide,
      by rw [RegFile.get_set_of_ne _ (by decide), hsp3],
      ⟨g0 :: gr, f0 :: fr, fns', dFe, eFe, dnFe', BitVec.ofInt 32 s30.m,
        BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, hgr, hfr, hfns'9,
        fun _ => ⟨by rw [← ht19, hstNext]; exact hfnVal,
          by rw [← ht19, hstNext]; exact hdnInv, hdnZero⟩,
        fun hne => absurd hrem1 hne,
        by dsimp only [sgWorkAt]; ecancel⟩, ?_⟩
    rw [hlk3, hlk2, hlk1, hsp3, hsp1,
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hsp, hrf1' .sp (by decide), hsp1]
    dsimp only [sgRoundLeak, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add, ↓reduceIte]
  · rw [show decide (rem = 1) = false from decide_eq_false hrem1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsp3' : (rf3.set .t0 (BitVec.ofNat 32 (rem - 1))).get .sp = sp0 := by
      rw [RegFile.get_set_of_ne _ (by decide), hsp3]
    refine eventually_trans _ _ _ _
      (sgRound_continue_spec (st0 := st0) (s30 := s30) (padv := padv) (F := F)
        hrem1 hspAl hsp3' hfr hgr hfns'9
        hfTop hgTop hfEq hgEq hdInv heInv hstNext hl1.2 h32.2.2.2.2.1 h32.2.2.2.2.2
        hinv30.2.2 hfnVal hdnInv hdnZero (sep_of_ac (by ac_rfl) hdm7))
      fun stF ⟨hpF, hspF, hExF, hlkF⟩ => .done _ ⟨hpF, hspF, hExF, ?_⟩
    rw [hlkF, hlk3, hlk2, hlk1]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      hsp3, hsp1, hsp, hrf1' .sp (by decide)]
    dsimp only [sgRoundLeak, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
      Bool.false_eq_true, ↓reduceIte,
      show (BitVec.ofNat 32 (856 + 2) : BitVec 32) = 858#32 from rfl,
      show (BitVec.ofNat 32 (856 + 2 + 2) : BitVec 32) = 860#32 from rfl,
      show (BitVec.ofNat 32 (864 + 2) : BitVec 32) = 866#32 from rfl,
      show (BitVec.ofNat 32 (864 + 2 + 2) : BitVec 32) = 868#32 from rfl,
      show (BitVec.ofNat 32 (864 + 2 + 2 + 2) : BitVec 32) = 870#32 from rfl,
      show (BitVec.ofNat 32 (864 + 2 + 2 + 2 + 2) : BitVec 32) = 872#32 from rfl,
      show (BitVec.ofNat 32 (864 + 2 + 2 + 2 + 2 + (2 + 0)) : BitVec 32) = 874#32 from rfl,
      show (BitVec.ofNat 32 (864 + 2 + 2 + 2 + 2 + (2 + 0) + 2) : BitVec 32) = 876#32 from rfl,
      show (BitVec.ofNat 32 (878 + 2) : BitVec 32) = 880#32 from rfl,
      show (BitVec.ofNat 32 (882 + 2) : BitVec 32) = 884#32 from rfl]

/-! ## 4. 20-Round Induction & Full `safegcd_inv_p` (`0x324..0x3a6`) CT Spec -/

private theorem sgLoop_spec {sp0 : BitVec 32} {z e0 : Nat} (hzLt : z < p256)
    (hspAl : isAligned .W32 sp0 = true) :
    ∀ (rem : Nat), 1 ≤ rem → rem ≤ 20 →
      ∀ (t : Nat), t + rem = 20 →
        ∀ (gs fs fns : List (BitVec 32)) (dFe eFe dnFe : Fe8)
          (mv qv rv padv oldRaDs : BitVec 32) (d : MachineData 32)
          (F : Mem 32 → Prop) (tr : LeakTrace 32),
          d.regs.get .sp = sp0 → fns.length = 9 →
          SgRoundInv z e0 t fs gs dFe eFe mv →
          (d.dmem =⋆ Eq ((UInt32.ofBitVec oldRaDs).At (sp0 - 16#32)) ⋆
            sgWorkAt sp0 gs fs fns dFe eFe dnFe mv qv rv (BitVec.ofNat 32 rem) padv ⋆ F) →
          Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
            (fun st =>
              st.ms.pc = pcAt 0#32 0x396 ∧
              st.ms.data.regs.get .sp = sp0 ∧
              (∃ (gs' fs' fns' : List (BitVec 32)) (dFe' eFe' dnFe' : Fe8)
                (mv' qv' rv' : BitVec 32),
                gs'.length = 9 ∧ fs'.length = 9 ∧ fns'.length = 9 ∧
                (let sFin := mDivstep2N 600 ⟨-1, (p256 : Int), (z : Int), SwarMat.id⟩
                 evalWords32Int fns' = sFin.f ∧
                 ((dnFe'.val : Int) * (z : Int)) % (p256 : Int) =
                   ((2 ^ 600 : Int) * (e0 : Int) * sFin.f) % (p256 : Int) ∧
                 (z = 0 → dnFe'.val = 0)) ∧
                (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
                  sgWorkAt sp0 gs' fs' fns' dFe' eFe' dnFe' mv' qv' rv' 0#32 padv ⋆ F)) ∧
              st.leak = tr ++ sgLoopLeak sp0 rem)
            ⟨⟨d, pcAt 0#32 0x358⟩, tr⟩ := by
  intro rem
  induction rem with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hle20 t htRem gs fs fns dFe eFe dnFe mv qv rv padv oldRaDs d F tr
      hsp hfnsLen hinv hmem
    have hstep := sgRound_step_spec (tr := tr) hzLt (by omega) htRem hspAl hsp hfnsLen hinv hmem
    refine eventually_trans _ _ _ _ hstep fun st1
        ⟨hpc1, hsp1, ⟨gs', fs', fns', dFe', eFe', dnFe', mv', qv', rv', hgs'9, hfs'9, hfns'9,
          hlast, hcont, hdm1⟩, hlk1⟩ => ?_
    rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
    dsimp only at hpc1 hsp1 hdm1 hlk1
    cases k with
    | zero =>
      simp only [↓reduceIte] at hpc1
      subst hpc1
      have hfin := hlast rfl
      refine .done _ ⟨rfl, hsp1,
        ⟨gs', fs', fns', dFe', eFe', dnFe', mv', qv', rv',
          hgs'9, hfs'9, hfns'9, hfin,
          by simpa using hdm1⟩, ?_⟩
      rw [hlk1]
      dsimp only [sgLoopLeak]
      simp only [List.append_nil]
    | succ j =>
      simp only [show j + 1 + 1 ≠ 1 by omega, ↓reduceIte] at hpc1
      subst hpc1
      have hinvNext := hcont (by omega)
      refine eventually_trans _ _ _ _
        (ih (by omega) (by omega) (t + 1) (by omega) gs' fs' fns' dFe' eFe' dnFe'
          mv' qv' rv' padv 0x360#32 ⟨rf1, dm1, csrs1⟩ F tr1 hsp1 hfns'9 hinvNext
          (by simpa [show j + 1 + 1 - 1 = j + 1 by omega] using hdm1))
        fun st2 ⟨hpc2, hsp2, hout, hlk2⟩ =>
          .done _ ⟨hpc2, hsp2, hout, by
            rw [hlk2, hlk1]
            dsimp only [sgLoopLeak]
            simp only [show decide (j + 1 + 1 = 1) = decide (j + 1 = 0) by
              simp only [show j + 1 + 1 ≠ 1 by omega, Nat.succ_ne_zero, decide_false],
              List.append_assoc]⟩

/-- **`safegcd_inv_p` (`0x324`) CT Spec:** computes the 600-step SafeGCD modular inverse of
`inG` (at `S7 = sp0 + 256` or `S2 = sp0 + 96`) scaled by `e0`, storing the result in
`S7 = sp0 + 256` while preserving `e0` and `R`:
- if `inG.val % p256 ≠ 0`: `(out.val * (inG.val % p256)) % p256 = (2^600 * e0.val) % p256`,
- if `inG.val % p256 = 0`: `out.val % p256 = 0`. -/
private theorem safegcdInvP_epilogue_spec
    {sp0 e0Ptr savedRa old4 old24 mvF qvF rvF padv0 : BitVec 32}
    {inG zFe e0 s7 s8 dFeF eFeF dnFeF : Fe8} {gsF fsF fnsF : List (BitVec 32)}
    {rf5 : RegFile 32} {dm15 : Mem 32} {csrs5 : CsrFile 32}
    {R : Mem 32 → Prop} {tr5 : LeakTrace 32}
    (hspAl : isAligned .W32 sp0 = true) (hsp5 : rf5.get .sp = sp0)
    (hzFeVal : zFe.val = inG.val % p256)
    (hgsF9 : gsF.length = 9) (hfsF9 : fsF.length = 9) (hfnsF9 : fnsF.length = 9)
    (hfnFEq : evalWords32Int fnsF =
      (mDivstep2N 600 ⟨-1, (p256 : Int), (zFe.val : Int), SwarMat.id⟩).f)
    (hdnFInv : ((dnFeF.val : Int) * (zFe.val : Int)) % (p256 : Int) =
      ((2 ^ 600 : Int) * (e0.val : Int) *
        (mDivstep2N 600 ⟨-1, (p256 : Int), (zFe.val : Int), SwarMat.id⟩).f) % (p256 : Int))
    (hdnFZero : zFe.val = 0 → dnFeF.val = 0)
    (hdm15 : dm15 =⋆ Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
      sgWorkAt sp0 gsF fsF fnsF dFeF eFeF dnFeF mvF qvF rvF 0#32 padv0 ⋆
      (Eq ((UInt32.ofBitVec e0Ptr).At sp0) ⋆
       Eq ((UInt32.ofBitVec old4).At (sp0 + 4#32)) ⋆
       Eq ((UInt32.ofBitVec savedRa).At (sp0 + 12#32)) ⋆
       Eq ((UInt32.ofBitVec old24).At (sp0 + 24#32)) ⋆
       fe8At (sp0 + 256#32) s7 ⋆ fe8At (sp0 + 288#32) s8 ⋆ fe8At e0Ptr e0 ⋆ R)) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .ra = savedRa ∧
        (∃ (out s0' s1' s2' s3' s4' s5' s6' s8' : Fe8) (r0' r4' r24' dsRa' : BitVec 32),
          out.val < 2 ^ 256 ∧
          (inG.val % p256 ≠ 0 →
            (out.val * (inG.val % p256)) % p256 = (2 ^ 600 * e0.val) % p256) ∧
          (inG.val % p256 = 0 → out.val % p256 = 0) ∧
          (st.ms.data.dmem =⋆
            Eq ((UInt32.ofBitVec dsRa').At (sp0 - 16#32)) ⋆
            Eq ((UInt32.ofBitVec r0').At sp0) ⋆
            Eq ((UInt32.ofBitVec r4').At (sp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec savedRa).At (sp0 + 12#32)) ⋆
            Eq ((UInt32.ofBitVec r24').At (sp0 + 24#32)) ⋆
            fe8At (sp0 + 32#32) s0' ⋆ fe8At (sp0 + 64#32) s1' ⋆ fe8At (sp0 + 96#32) s2' ⋆
            fe8At (sp0 + 128#32) s3' ⋆ fe8At (sp0 + 160#32) s4' ⋆ fe8At (sp0 + 192#32) s5' ⋆
            fe8At (sp0 + 224#32) s6' ⋆ fe8At (sp0 + 256#32) out ⋆ fe8At (sp0 + 288#32) s8' ⋆
            fe8At e0Ptr e0 ⋆ R)) ∧
        st.leak = tr5 ++
          ([.fetch 0x396#32 2, .fetch 0x398#32 2, .fetch 0x39a#32 2, .jump] ++
           copy8Leak (sp0 + 204#32) (sp0 + 256#32) 0x39c#32 ++
           [.fetch 0x39c#32 2, .load (sp0 + 136#32) .W32,
            .fetch 0x39e#32 2, .fetch 0x3a0#32 2, .fetch 0x3a2#32 2, .jump] ++
           cnegLazyLeak sp0 (sp0 + 256#32) 0x3a4#32 ++
           [.fetch 0x3a4#32 2, .load (sp0 + 12#32) .W32,
            .fetch 0x3a6#32 2, .jalr (savedRa &&& ~~~1#32)]))
      ⟨⟨⟨rf5, dm15, csrs5⟩, pcAt 0#32 0x396⟩, tr5⟩ := by
  have hal : ∀ k : Nat, k % 4 = 0 → isAligned .W32 (sp0 + BitVec.ofNat 32 k) = true :=
    fun k hk => isAligned32_add_const hspAl k hk
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 204)), (2, .ADDI .a1 .sp (.int64 256))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x39a) (sz := 2) (rd := .ra) (delta := 0x4ea)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC8f : pcAt 0#32 (((0x39a : Nat) : Int) + (0x4ea : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt; decide
  rw [hpcC8f]
  refine eventually_trans _ _ _ _
    (ecdh_copy8_spec (srcPtr := sp0 + 204#32) (dstPtr := sp0 + 256#32) (src := dnFeF) (old := s7)
      (R := Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
        wordsAt (sp0 + 32#32) gsF ⋆ wordsAt (sp0 + 68#32) fsF ⋆ wordsAt (sp0 + 104#32) fnsF ⋆
        fe8At (sp0 + 140#32) dFeF ⋆ fe8At (sp0 + 172#32) eFeF ⋆
        Eq ((UInt32.ofBitVec mvF).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec qvF).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec rvF).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec padv0).At (sp0 + 252#32)) ⋆
        Eq ((UInt32.ofBitVec e0Ptr).At sp0) ⋆
        Eq ((UInt32.ofBitVec old4).At (sp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec savedRa).At (sp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec old24).At (sp0 + 24#32)) ⋆
        fe8At (sp0 + 288#32) s8 ⋆ fe8At e0Ptr e0 ⋆ R)
      (hal 204 (by decide)) (hal 256 (by decide))
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), hsp5]; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hsp5]; rfl)
      (by dsimp only [sgWorkAt] at hdm15; dsimp only; ecancel))
    fun st6 ⟨hpc6, _, _, hsp6, _, hdm16, hlk6⟩ => ?_
  have hpc39c : st6.ms.pc = pcAt 0#32 0x39c := by
    rw [hpc6, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp6' : st6.ms.data.regs.get .sp = sp0 := by
    rw [hsp6]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hsp5]
  rcases st6 with ⟨⟨⟨rf6, dm16, csrs6⟩, pc6⟩, tr6⟩
  dsimp only at hpc39c hsp6' hdm16 hlk6
  subst hpc39c
  rw [RegFile.get_set_same _ (by decide)] at hlk6
  let fnTop := fnsF[8]'(by omega)
  have hfnSplit : wordsAt (sp0 + 104#32) fnsF =
      (wordsAt (sp0 + 104#32) (fnsF.take 8) ⋆ Eq ((UInt32.ofBitVec fnTop).At (sp0 + 136#32))) := by
    have hsplit : fnsF = fnsF.take 8 ++ [fnTop] := by
      dsimp only [fnTop]
      rcases fnsF with
        _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8,
          _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        try (simp at hfnsF9)
      rfl
    conv => lhs; rw [hsplit]
    rw [wordsAt_append _ _ _ (by simp [hfnsF9]),
      show (fnsF.take 8).length = 8 by simp [hfnsF9], BitVec.add_assoc,
      show (104#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = 136#32 by decide]
    dsimp only [wordsAt]
    rw [sep_eq_empty_right]
  refine reloc_lw_off (sz := 2) (off := 136) (rd := .a2) (rs1 := .sp) (v := fnTop)
    (R := wordsAt (sp0 + 104#32) (fnsF.take 8) ⋆
      fe8At (sp0 + 204#32) dnFeF ⋆ fe8At (sp0 + 256#32) dnFeF ⋆
      Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
      wordsAt (sp0 + 32#32) gsF ⋆ wordsAt (sp0 + 68#32) fsF ⋆
      fe8At (sp0 + 140#32) dFeF ⋆ fe8At (sp0 + 172#32) eFeF ⋆
      Eq ((UInt32.ofBitVec mvF).At (sp0 + 236#32)) ⋆
      Eq ((UInt32.ofBitVec qvF).At (sp0 + 240#32)) ⋆
      Eq ((UInt32.ofBitVec rvF).At (sp0 + 244#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 248#32)) ⋆
      Eq ((UInt32.ofBitVec padv0).At (sp0 + 252#32)) ⋆
      Eq ((UInt32.ofBitVec e0Ptr).At sp0) ⋆
      Eq ((UInt32.ofBitVec old4).At (sp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec savedRa).At (sp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec old24).At (sp0 + 24#32)) ⋆
      fe8At (sp0 + 288#32) s8 ⋆ fe8At e0Ptr e0 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hfnSplit] at hdm16; dsimp only; rw [hsp6']; ecancel)
    (by rw [hsp6']; exact hal 136 (by decide)) ?_
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .SRLI .a2 .a2 31), (2, .ADDI .a0 .sp (.int64 256))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x3a2) (sz := 2) (rd := .ra) (delta := -262)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCn : pcAt 0#32 (((0x3a2 : Nat) : Int) + (-262 : Int64).toInt).toNat =
      pcAt 0x29c#32 0 := by unfold pcAt; decide
  rw [hpcCn]
  have hsignBit : fnTop.ushiftRight 31 =
      if evalWords32Int fnsF < 0 then 1#32 else 0#32 :=
    evalWords32Int_top_signBit hfnsF9
  refine eventually_trans _ _ _ _
    (ecdh_cnegLazy_spec (sp0 := sp0) (ptr := sp0 + 256#32)
      (old0 := e0Ptr) (old4 := old4) (old24 := old24)
      (cond := fnTop.ushiftRight 31) (x := dnFeF) (s8old := s8)
      (R := fe8At (sp0 + 204#32) dnFeF ⋆ Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
        wordsAt (sp0 + 32#32) gsF ⋆ wordsAt (sp0 + 68#32) fsF ⋆ wordsAt (sp0 + 104#32) fnsF ⋆
        fe8At (sp0 + 140#32) dFeF ⋆ fe8At (sp0 + 172#32) eFeF ⋆
        Eq ((UInt32.ofBitVec mvF).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec qvF).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec rvF).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec padv0).At (sp0 + 252#32)) ⋆
        Eq ((UInt32.ofBitVec savedRa).At (sp0 + 12#32)) ⋆
        fe8At e0Ptr e0 ⋆ R)
      (by rw [hsignBit]; split <;> simp) hspAl (hal 256 (by decide))
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp6'])
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp6']; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)])
      (by dsimp only; ecancel))
    fun st7 ⟨hpc7, hsp7, _, ⟨outFe, s8', houtMod, hdm17⟩, hlk7⟩ => ?_
  have hpc3a4 : st7.ms.pc = pcAt 0#32 0x3a4 := by
    rw [hpc7, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st7 with ⟨⟨⟨rf7, dm17, csrs7⟩, pc7⟩, tr7⟩
  dsimp only at hpc3a4 hsp7 hdm17 hlk7
  subst hpc3a4
  rw [RegFile.get_set_same _ (by decide)] at hlk7
  refine reloc_lw_off (sz := 2) (off := 12) (rd := .ra) (rs1 := .sp) (v := savedRa)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp7]; ecancel) (by rw [hsp7]; exact hal 12 (by decide)) ?_
  refine reloc_ret_step (off := 0x3a6) (sz := 2)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  obtain ⟨s0', s1', s2', s3', s4', s5', s6', hrepack⟩ :=
    sgWork_eq_fe8_s0_to_s6 (sp0 := sp0) (dFe := dFeF) (eFe := eFeF) (dnFe := dnFeF)
      (mv := mvF) (qv := qvF) (rv := rvF) (remv := 0#32) (padv := padv0) hgsF9 hfsF9 hfnsF9
  have hfinalMem : dm17 =⋆
      Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
      Eq ((UInt32.ofBitVec (sp0 + 256#32)).At sp0) ⋆
      Eq ((UInt32.ofBitVec 0x3a4#32).At (sp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec savedRa).At (sp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec (fnTop.ushiftRight 31)).At (sp0 + 24#32)) ⋆
      fe8At (sp0 + 32#32) s0' ⋆ fe8At (sp0 + 64#32) s1' ⋆ fe8At (sp0 + 96#32) s2' ⋆
      fe8At (sp0 + 128#32) s3' ⋆ fe8At (sp0 + 160#32) s4' ⋆ fe8At (sp0 + 192#32) s5' ⋆
      fe8At (sp0 + 224#32) s6' ⋆ fe8At (sp0 + 256#32) outFe ⋆ fe8At (sp0 + 288#32) s8' ⋆
      fe8At e0Ptr e0 ⋆ R := by
    rw [RegFile.get_set_same _ (by decide)] at hdm17
    have h3a4 : (0#32 + BitVec.ofNat 32 (0x3a2 + 2) : BitVec 32) = 0x3a4#32 := by decide
    rw [h3a4] at hdm17
    have hdmW : dm17 =⋆
        sgWorkAt sp0 gsF fsF fnsF dFeF eFeF dnFeF mvF qvF rvF 0#32 padv0 ⋆
        Eq ((UInt32.ofBitVec 0x360#32).At (sp0 - 16#32)) ⋆
        Eq ((UInt32.ofBitVec (sp0 + 256#32)).At sp0) ⋆
        Eq ((UInt32.ofBitVec 0x3a4#32).At (sp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec savedRa).At (sp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (fnTop.ushiftRight 31)).At (sp0 + 24#32)) ⋆
        fe8At (sp0 + 256#32) outFe ⋆ fe8At (sp0 + 288#32) s8' ⋆
        fe8At e0Ptr e0 ⋆ R := by
      dsimp only [sgWorkAt]
      ecancel
    rw [hrepack] at hdmW
    exact sep_of_ac (by ac_rfl) hdmW
  have hresNz : inG.val % p256 ≠ 0 →
      (outFe.val * (inG.val % p256)) % p256 = (2 ^ 600 * e0.val) % p256 := fun hnz => by
    have hconv := divstep2_600_converges_p256 inG.val hnz
    have hiter := divstep2Iter_eq_mDivstep2N 600 (-1) (p256 : Int) ((inG.val % p256 : Nat) : Int)
    rcases hres : divstep2Iter 600 1 (p256 : Int) ((inG.val % p256 : Nat) : Int) with
      ⟨dk, fk, gk, mat⟩
    have ⟨hfk, _⟩ := hconv dk fk gk mat hres
    rw [show -(2 * (-1 : Int) + 1) = 1 from rfl, hres] at hiter
    have hsf : (mDivstep2N 600 ⟨-1, (p256 : Int), (zFe.val : Int), SwarMat.id⟩).f = 1 ∨
        (mDivstep2N 600 ⟨-1, (p256 : Int), (zFe.val : Int), SwarMat.id⟩).f = -1 := by
      rw [hzFeVal, ← hiter.2.1]; exact hfk
    rw [hsignBit, hfnFEq] at houtMod
    rcases hsf with hf1 | hfm1
    · rw [hf1, ite_eq_right (show ¬((1 : Int) < 0) by decide), ite_eq_left rfl] at houtMod
      rw [hf1, Int.mul_one, hzFeVal] at hdnFInv
      exact safegcd_pos_mod_eq houtMod hdnFInv
    · rw [hfm1, ite_eq_left (show (-1 : Int) < 0 by decide),
        ite_eq_right (show (1#32 : BitVec 32) ≠ 0#32 by decide)] at houtMod
      rw [hfm1, hzFeVal] at hdnFInv
      exact safegcd_neg_mod_eq houtMod hdnFInv
  have hresZ : inG.val % p256 = 0 → outFe.val % p256 = 0 := fun hz => by
    have hzF0 : zFe.val = 0 := hzFeVal.trans hz
    have hd0 := hdnFZero hzF0
    rw [hd0, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, ite_self] at houtMod
    exact houtMod
  refine .done _ ⟨by rw [RegFile.get_set_same _ (by decide)],
    by rw [RegFile.get_set_of_ne _ (by decide), hsp7],
    by rw [RegFile.get_set_same _ (by decide)],
    ⟨outFe, s0', s1', s2', s3', s4', s5', s6', s8', sp0 + 256#32, 0x3a4#32,
      fnTop.ushiftRight 31, 0x360#32, Fe8.val_lt outFe, hresNz, hresZ, hfinalMem⟩, ?_⟩
  rw [hlk7, hlk6, RegFile.get_set_same _ (by decide), hsp7, hsp6']
  dsimp only [aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

private theorem sgInv_snoc (sp0 : BitVec 32) (zFe : Fe8) (w : BitVec 32) :
    wordsAt (sp0 + 32#32) (zFe.toList ++ [w]) =
      (fe8At (sp0 + 32#32) zFe ⋆ Eq ((UInt32.ofBitVec w).At (sp0 + 64#32))) := by
  rw [wordsAt_append _ _ _ (by simp [Fe8.toList]), ← fe8At_eq_wordsAt,
    show BitVec.ofNat 32 (4 * zFe.toList.length) = 32#32 from rfl, BitVec.add_assoc,
    show (32#32 + 32#32 : BitVec 32) = 64#32 by decide]
  dsimp only [wordsAt]
  rw [sep_eq_empty_right]

theorem ecdh_safegcdInvP_spec {sp0 inGPtr e0Ptr oldDsRa old0 old4 old12 old24 : BitVec 32}
    {inG e0 s0 s1 s2 s3 s4 s5 s6 s7 s8 : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hspAl : isAligned .W32 sp0 = true) (he0Al : isAligned .W32 e0Ptr = true)
    (hinEq : (inGPtr = sp0 + 256#32 ∧ inG = s7) ∨ (inGPtr = sp0 + 96#32 ∧ inG = s2))
    (hsp : d.regs.get .sp = sp0) (ha1 : d.regs.get .a1 = inGPtr) (ha2 : d.regs.get .a2 = e0Ptr)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec oldDsRa).At (sp0 - 16#32)) ⋆
      Eq ((UInt32.ofBitVec old0).At sp0) ⋆
      Eq ((UInt32.ofBitVec old4).At (sp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec old12).At (sp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec old24).At (sp0 + 24#32)) ⋆
      fe8At (sp0 + 32#32) s0 ⋆ fe8At (sp0 + 64#32) s1 ⋆ fe8At (sp0 + 96#32) s2 ⋆
      fe8At (sp0 + 128#32) s3 ⋆ fe8At (sp0 + 160#32) s4 ⋆ fe8At (sp0 + 192#32) s5 ⋆
      fe8At (sp0 + 224#32) s6 ⋆ fe8At (sp0 + 256#32) s7 ⋆ fe8At (sp0 + 288#32) s8 ⋆
      fe8At e0Ptr e0 ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ (out s0' s1' s2' s3' s4' s5' s6' s8' : Fe8) (r0' r4' r24' dsRa' : BitVec 32),
          out.val < 2 ^ 256 ∧
          (inG.val % p256 ≠ 0 →
            (out.val * (inG.val % p256)) % p256 = (2 ^ 600 * e0.val) % p256) ∧
          (inG.val % p256 = 0 → out.val % p256 = 0) ∧
          (st.ms.data.dmem =⋆
            Eq ((UInt32.ofBitVec dsRa').At (sp0 - 16#32)) ⋆
            Eq ((UInt32.ofBitVec r0').At sp0) ⋆
            Eq ((UInt32.ofBitVec r4').At (sp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 12#32)) ⋆
            Eq ((UInt32.ofBitVec r24').At (sp0 + 24#32)) ⋆
            fe8At (sp0 + 32#32) s0' ⋆ fe8At (sp0 + 64#32) s1' ⋆ fe8At (sp0 + 96#32) s2' ⋆
            fe8At (sp0 + 128#32) s3' ⋆ fe8At (sp0 + 160#32) s4' ⋆ fe8At (sp0 + 192#32) s5' ⋆
            fe8At (sp0 + 224#32) s6' ⋆ fe8At (sp0 + 256#32) out ⋆ fe8At (sp0 + 288#32) s8' ⋆
            fe8At e0Ptr e0 ⋆ R)) ∧
        st.leak = tr ++ safegcdInvPLeak sp0 inGPtr e0Ptr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x324#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x324#32 0 = pcAt 0#32 0x324 := by unfold pcAt; simp
  rw [hpc0]
  have hal : ∀ k : Nat, k % 4 = 0 → isAligned .W32 (sp0 + BitVec.ofNat 32 k) = true :=
    fun k hk => isAligned32_add_const hspAl k hk
  have hinAl : isAligned .W32 inGPtr = true := by
    rcases hinEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hal 256 (by decide)
    · exact hal 96 (by decide)
  refine reloc_sw_off (sz := 2) (off := 12) (rs2 := .ra) (rs1 := .sp) (old := old12)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp]; ecancel) (by rw [hsp]; exact hal 12 (by decide)) fun dm1 hdm1 => ?_
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a2) (rs1 := .sp) (old := old0)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp, BitVec.add_zero]; ecancel) (by rw [hsp, BitVec.add_zero]; exact hspAl)
    fun dm2 hdm2 => ?_
  rw [hsp, ha2, BitVec.add_zero] at hdm2
  have hinR2 : Fe8Readable dm2 inGPtr inG := by
    rcases hinEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fe8Readable_of_sep (by ecancel)
    · exact fe8Readable_of_sep (by ecancel)
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 32))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x32a) (sz := 2) (rd := .ra) (delta := 0x79e)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcFz : pcAt 0#32 (((0x32a : Nat) : Int) + (0x79e : Int64).toInt).toNat =
      pcAt 0xac8#32 0 := by unfold pcAt; decide
  rw [hpcFz]
  refine eventually_trans _ _ _ _
    (ecdh_feFreeze_spec (outPtr := sp0 + 32#32) (xPtr := inGPtr) (x := inG) (old := s0)
      (R := Eq ((UInt32.ofBitVec oldDsRa).At (sp0 - 16#32)) ⋆
        Eq ((UInt32.ofBitVec e0Ptr).At sp0) ⋆
        Eq ((UInt32.ofBitVec old4).At (sp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec old24).At (sp0 + 24#32)) ⋆
        fe8At (sp0 + 64#32) s1 ⋆ fe8At (sp0 + 96#32) s2 ⋆
        fe8At (sp0 + 128#32) s3 ⋆ fe8At (sp0 + 160#32) s4 ⋆ fe8At (sp0 + 192#32) s5 ⋆
        fe8At (sp0 + 224#32) s6 ⋆ fe8At (sp0 + 256#32) s7 ⋆ fe8At (sp0 + 288#32) s8 ⋆
        fe8At e0Ptr e0 ⋆ R)
      (hal 32 (by decide)) hinAl
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hsp]; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha1])
      hinR2 (by dsimp only; ecancel))
    fun st1 ⟨hpc1, _, hsp1, _, ⟨zFe, hzFeVal, hzFeLt, hdm3⟩, hlk1⟩ => ?_
  have hpc32c : st1.ms.pc = pcAt 0#32 0x32c := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp1' : st1.ms.data.regs.get .sp = sp0 := by
    rw [hsp1]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]
  rcases st1 with ⟨⟨⟨rf1, dm3, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc32c hsp1' hdm3 hlk1
  subst hpc32c
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  obtain ⟨fs0, fns0, dFe0, eFe0, dnFe0, mv0, qv0, rv0, remv0, padv0, hfs0, hfns0, hwork0⟩ :=
    fe8_s0_to_s6_eq_sgWork (sp0 := sp0) (s0 := zFe) (s1 := s1) (s2 := s2)
      (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
  let Rest : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec oldDsRa).At (sp0 - 16#32)) ⋆ Eq ((UInt32.ofBitVec e0Ptr).At sp0) ⋆
    Eq ((UInt32.ofBitVec old4).At (sp0 + 4#32)) ⋆
    Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 12#32)) ⋆
    Eq ((UInt32.ofBitVec old24).At (sp0 + 24#32)) ⋆
    fe8At (sp0 + 256#32) s7 ⋆ fe8At (sp0 + 288#32) s8 ⋆ fe8At e0Ptr e0 ⋆ R
  have hdm3_w : dm3 =⋆ sgWorkAt sp0 (zFe.toList ++ [s1.l0]) fs0 fns0 dFe0 eFe0 dnFe0
      mv0 qv0 rv0 remv0 padv0 ⋆ Rest := by
    rw [← hwork0]
    dsimp only [Rest]
    ecancel
  have hsnoc := sgInv_snoc sp0 zFe
  refine reloc_sw_off (sz := 2) (off := 64) (rs2 := .x0) (rs1 := .sp) (old := s1.l0)
    (R := fe8At (sp0 + 32#32) zFe ⋆ wordsAt (sp0 + 68#32) fs0 ⋆ wordsAt (sp0 + 104#32) fns0 ⋆
      fe8At (sp0 + 140#32) dFe0 ⋆ fe8At (sp0 + 172#32) eFe0 ⋆ fe8At (sp0 + 204#32) dnFe0 ⋆
      Eq ((UInt32.ofBitVec mv0).At (sp0 + 236#32)) ⋆
      Eq ((UInt32.ofBitVec qv0).At (sp0 + 240#32)) ⋆
      Eq ((UInt32.ofBitVec rv0).At (sp0 + 244#32)) ⋆
      Eq ((UInt32.ofBitVec remv0).At (sp0 + 248#32)) ⋆
      Eq ((UInt32.ofBitVec padv0).At (sp0 + 252#32)) ⋆ Rest)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only [sgWorkAt] at hdm3_w; rw [hsnoc] at hdm3_w; dsimp only; rw [hsp1']; ecancel)
    (by rw [hsp1']; exact hal 64 (by decide)) fun dm4 hdm4 => ?_
  rw [hsp1', RegFile.get_x0] at hdm4
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 68)), (2, .ADDI .a1 .x0 (.int64 9))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x332) (sz := 4) (rd := .ra) (delta := 0x816)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcZw : pcAt 0#32 (((0x332 : Nat) : Int) + (0x816 : Int64).toInt).toNat =
      pcAt 0xb48#32 0 := by unfold pcAt; decide
  rw [hpcZw]
  refine eventually_trans _ _ _ _
    (ecdh_zeroW_spec (dstPtr := sp0 + 68#32) (dst := fs0)
      (R := Eq ((UInt32.ofBitVec 0#32).At (sp0 + 64#32)) ⋆ fe8At (sp0 + 32#32) zFe ⋆
        wordsAt (sp0 + 104#32) fns0 ⋆ fe8At (sp0 + 140#32) dFe0 ⋆ fe8At (sp0 + 172#32) eFe0 ⋆
        fe8At (sp0 + 204#32) dnFe0 ⋆ Eq ((UInt32.ofBitVec mv0).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec qv0).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec rv0).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec remv0).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec padv0).At (sp0 + 252#32)) ⋆ Rest)
      (by rw [hfs0]; decide) (by rw [hfs0]; decide) (hal 68 (by decide))
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), hsp1']; rfl)
      (by rw [hfs0]; dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_x0]; decide)
      (by dsimp only; ecancel))
    fun st2 ⟨hpc2, hsp2, _, hdm5, hlk2⟩ => ?_
  have hpc336 : st2.ms.pc = pcAt 0#32 0x336 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp2' : st2.ms.data.regs.get .sp = sp0 := by
    rw [hsp2]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hsp1']
  rcases st2 with ⟨⟨⟨rf2, dm5, csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc336 hsp2' hdm5 hlk2
  subst hpc336
  rw [RegFile.get_set_same _ (by decide), hfs0] at hlk2
  rw [hfs0] at hdm5
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 68)), (2, .ADDI .a3 .x0 (.int64 (-1)))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  let rf2' := evalAluOps rf2 [(2, .ADDI .a0 .sp (.int64 68)), (2, .ADDI .a3 .x0 (.int64 (-1)))]
  have hrf2' : rf2'.get .a0 = sp0 + 68#32 ∧ rf2'.get .a3 = 0xffffffff#32 ∧ rf2'.get .sp = sp0 := by
    dsimp only [rf2', evalAluOps, evalAluOp32]
    refine ⟨by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hsp2']; rfl,
      by rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide,
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp2']⟩
  have hz9 : wordsAt (sp0 + 68#32) (List.replicate 9 0#32) =
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 68#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 72#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 76#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 80#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 84#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 88#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 92#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 96#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 100#32)) := by
    dsimp only [List.replicate, wordsAt]
    simp only [BitVec.add_assoc,
      show (68#32 + 4#32 : BitVec 32) = 72#32 by decide,
      show (72#32 + 4#32 : BitVec 32) = 76#32 by decide,
      show (76#32 + 4#32 : BitVec 32) = 80#32 by decide,
      show (80#32 + 4#32 : BitVec 32) = 84#32 by decide,
      show (84#32 + 4#32 : BitVec 32) = 88#32 by decide,
      show (88#32 + 4#32 : BitVec 32) = 92#32 by decide,
      show (92#32 + 4#32 : BitVec 32) = 96#32 by decide,
      show (96#32 + 4#32 : BitVec 32) = 100#32 by decide]
    rw [sep_eq_empty_right]
    simp only [Std.ExtHashMap.sep_assoc]
  rw [hz9] at hdm5
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a0) (old := 0#32)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrf2'.1, BitVec.add_zero]; ecancel)
      (by rw [hrf2'.1, BitVec.add_zero]; exact hal 68 (by decide))
    fun dm6 hdm6 => ?_
  rw [hrf2'.1, hrf2'.2.1, BitVec.add_zero] at hdm6
  refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .a3) (rs1 := .a0) (old := 0#32)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrf2'.1, BitVec.add_assoc, show (68#32 + 4#32 : BitVec 32) = 72#32 by decide]; ecancel)
    (by rw [hrf2'.1, BitVec.add_assoc,
      show (68#32 + 4#32 : BitVec 32) = 72#32 by decide]; exact hal 72 (by decide))
    fun dm7 hdm7 => ?_
  rw [hrf2'.1, hrf2'.2.1, BitVec.add_assoc,
    show (68#32 + 4#32 : BitVec 32) = 72#32 by decide] at hdm7
  refine reloc_sw_off (sz := 2) (off := 8) (rs2 := .a3) (rs1 := .a0) (old := 0#32)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrf2'.1, BitVec.add_assoc, show (68#32 + 8#32 : BitVec 32) = 76#32 by decide]; ecancel)
    (by rw [hrf2'.1, BitVec.add_assoc,
      show (68#32 + 8#32 : BitVec 32) = 76#32 by decide]; exact hal 76 (by decide))
    fun dm8 hdm8 => ?_
  rw [hrf2'.1, hrf2'.2.1, BitVec.add_assoc,
    show (68#32 + 8#32 : BitVec 32) = 76#32 by decide] at hdm8
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a4 .x0 (.int64 1))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  let rf2'' := evalAluOps rf2' [(2, .ADDI .a4 .x0 (.int64 1))]
  have hrf2'' : rf2''.get .a0 = sp0 + 68#32 ∧ rf2''.get .a3 = 0xffffffff#32 ∧
      rf2''.get .a4 = 1#32 ∧ rf2''.get .sp = sp0 := by
    dsimp only [rf2'', evalAluOps, evalAluOp32]
    exact ⟨by rw [RegFile.get_set_of_ne _ (by decide), hrf2'.1],
      by rw [RegFile.get_set_of_ne _ (by decide), hrf2'.2.1],
      by rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide,
      by rw [RegFile.get_set_of_ne _ (by decide), hrf2'.2.2]⟩
  refine reloc_sw_off (sz := 2) (off := 24) (rs2 := .a4) (rs1 := .a0) (old := 0#32)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrf2''.1, BitVec.add_assoc,
      show (68#32 + 24#32 : BitVec 32) = 92#32 by decide]; ecancel)
    (by rw [hrf2''.1, BitVec.add_assoc,
      show (68#32 + 24#32 : BitVec 32) = 92#32 by decide]; exact hal 92 (by decide))
    fun dm9 hdm9 => ?_
  rw [hrf2''.1, hrf2''.2.2.1, BitVec.add_assoc,
    show (68#32 + 24#32 : BitVec 32) = 92#32 by decide] at hdm9
  refine reloc_sw_off (sz := 2) (off := 28) (rs2 := .a3) (rs1 := .a0) (old := 0#32)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrf2''.1, BitVec.add_assoc,
      show (68#32 + 28#32 : BitVec 32) = 96#32 by decide]; ecancel)
    (by rw [hrf2''.1, BitVec.add_assoc,
      show (68#32 + 28#32 : BitVec 32) = 96#32 by decide]; exact hal 96 (by decide))
    fun dm10 hdm10 => ?_
  rw [hrf2''.1, hrf2''.2.1, BitVec.add_assoc,
    show (68#32 + 28#32 : BitVec 32) = 96#32 by decide] at hdm10
  have hp9Eq : wordsAt (sp0 + 68#32) p256Words9 =
      Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 68#32)) ⋆
      Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 72#32)) ⋆
      Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 76#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 80#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 84#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 88#32)) ⋆
      Eq ((UInt32.ofBitVec 1#32).At (sp0 + 92#32)) ⋆
      Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 96#32)) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp0 + 100#32)) := by
    dsimp only [p256Words9, wordsAt]
    simp only [BitVec.add_assoc,
      show (68#32 + 4#32 : BitVec 32) = 72#32 by decide,
      show (72#32 + 4#32 : BitVec 32) = 76#32 by decide,
      show (76#32 + 4#32 : BitVec 32) = 80#32 by decide,
      show (80#32 + 4#32 : BitVec 32) = 84#32 by decide,
      show (84#32 + 4#32 : BitVec 32) = 88#32 by decide,
      show (88#32 + 4#32 : BitVec 32) = 92#32 by decide,
      show (92#32 + 4#32 : BitVec 32) = 96#32 by decide,
      show (96#32 + 4#32 : BitVec 32) = 100#32 by decide]
    rw [sep_eq_empty_right]
    simp only [Std.ExtHashMap.sep_assoc]
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 140))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x348) (sz := 2) (rd := .ra) (delta := 0x51c)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcZ8 : pcAt 0#32 (((0x348 : Nat) : Int) + (0x51c : Int64).toInt).toNat =
      pcAt 0x864#32 0 := by unfold pcAt; decide
  rw [hpcZ8]
  refine eventually_trans _ _ _ _
    (ecdh_zero8_spec (dstPtr := sp0 + 140#32) (old := dFe0)
      (R := Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 68#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 72#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 76#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 80#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 84#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 88#32)) ⋆
        Eq ((UInt32.ofBitVec 1#32).At (sp0 + 92#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 96#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 100#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 64#32)) ⋆
        fe8At (sp0 + 32#32) zFe ⋆ wordsAt (sp0 + 104#32) fns0 ⋆
        fe8At (sp0 + 172#32) eFe0 ⋆ fe8At (sp0 + 204#32) dnFe0 ⋆
        Eq ((UInt32.ofBitVec mv0).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec qv0).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec rv0).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec remv0).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec padv0).At (sp0 + 252#32)) ⋆ Rest)
      (hal 140 (by decide))
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2']; rfl)
      (by dsimp only; ecancel))
    fun st3 ⟨hpc3, hsp3, _, hdm11, hlk3⟩ => ?_
  have hpc34a : st3.ms.pc = pcAt 0#32 0x34a := by
    rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp3' : st3.ms.data.regs.get .sp = sp0 := by
    rw [hsp3]; dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2']
  rcases st3 with ⟨⟨⟨rf3, dm11, csrs3⟩, pc3⟩, tr3⟩
  dsimp only at hpc34a hsp3' hdm11 hlk3
  subst hpc34a
  rw [RegFile.get_set_same _ (by decide)] at hlk3
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a0) (rs1 := .sp) (v := e0Ptr)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by dsimp only [Rest] at hdm11; rw [hsp3', BitVec.add_zero]; ecancel)
    (by rw [hsp3', BitVec.add_zero]; exact hspAl) ?_
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a1 .sp (.int64 172))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x34e) (sz := 2) (rd := .ra) (delta := 0x536)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC8 : pcAt 0#32 (((0x34e : Nat) : Int) + (0x536 : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt; decide
  rw [hpcC8]
  refine eventually_trans _ _ _ _
    (ecdh_copy8_spec (srcPtr := e0Ptr) (dstPtr := sp0 + 172#32) (src := e0) (old := eFe0)
      (R := fe8At (sp0 + 140#32) ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 68#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 72#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 76#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 80#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 84#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 88#32)) ⋆
        Eq ((UInt32.ofBitVec 1#32).At (sp0 + 92#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp0 + 96#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 100#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp0 + 64#32)) ⋆
        fe8At (sp0 + 32#32) zFe ⋆ wordsAt (sp0 + 104#32) fns0 ⋆
        fe8At (sp0 + 204#32) dnFe0 ⋆
        Eq ((UInt32.ofBitVec mv0).At (sp0 + 236#32)) ⋆
        Eq ((UInt32.ofBitVec qv0).At (sp0 + 240#32)) ⋆
        Eq ((UInt32.ofBitVec rv0).At (sp0 + 244#32)) ⋆
        Eq ((UInt32.ofBitVec remv0).At (sp0 + 248#32)) ⋆
        Eq ((UInt32.ofBitVec padv0).At (sp0 + 252#32)) ⋆
        Eq ((UInt32.ofBitVec oldDsRa).At (sp0 - 16#32)) ⋆ Eq ((UInt32.ofBitVec e0Ptr).At sp0) ⋆
        Eq ((UInt32.ofBitVec old4).At (sp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec old24).At (sp0 + 24#32)) ⋆
        fe8At (sp0 + 256#32) s7 ⋆ fe8At (sp0 + 288#32) s8 ⋆ R)
      he0Al (hal 172 (by decide))
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)])
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hsp3']; rfl)
      (by dsimp only [Rest] at hdm11; dsimp only; ecancel))
    fun st4 ⟨hpc4, _, _, hsp4, _, hdm12, hlk4⟩ => ?_
  have hpc350 : st4.ms.pc = pcAt 0#32 0x350 := by
    rw [hpc4, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp4' : st4.ms.data.regs.get .sp = sp0 := by
    rw [hsp4]; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hsp3']
  rcases st4 with ⟨⟨⟨rf4, dm12, csrs4⟩, pc4⟩, tr4⟩
  dsimp only at hpc350 hsp4' hdm12 hlk4
  subst hpc350
  rw [RegFile.get_set_same _ (by decide)] at hlk4
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a3 .x0 (.int64 (-1)))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp4a : (evalAluOps rf4 [(2, .ADDI .a3 .x0 (.int64 (-1)))]).get .sp = sp0 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp4']
  have ha3a : (evalAluOps rf4 [(2, .ADDI .a3 .x0 (.int64 (-1)))]).get .a3 = 0xffffffff#32 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide),
      RegFile.get_x0]; decide
  refine reloc_sw_off (sz := 2) (off := 236) (rs2 := .a3) (rs1 := .sp) (old := mv0)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp4a]; ecancel) (by rw [hsp4a]; exact hal 236 (by decide)) fun dm13 hdm13 => ?_
  rw [hsp4a, ha3a] at hdm13
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a3 .x0 (.int64 20))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  let rf4b := evalAluOps (evalAluOps rf4 [(2, .ADDI .a3 .x0 (.int64 (-1)))])
    [(2, .ADDI .a3 .x0 (.int64 20))]
  have hsp4b : rf4b.get .sp = sp0 := by
    dsimp only [rf4b, evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp4']
  have ha3b : rf4b.get .a3 = 20#32 := by
    dsimp only [rf4b, evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide),
      RegFile.get_x0]; decide
  refine reloc_sw_off (sz := 2) (off := 248) (rs2 := .a3) (rs1 := .sp) (old := remv0)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp4b]; ecancel) (by rw [hsp4b]; exact hal 248 (by decide)) fun dm14 hdm14 => ?_
  rw [hsp4b, ha3b] at hdm14
  have hinv0 : SgRoundInv zFe.val e0.val 0 p256Words9 (zFe.toList ++ [0#32])
      ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ e0 0xffffffff#32 := by
    have hzFeWords : evalWords32 zFe.toList = zFe.val := fe8_evalWords32_toList zFe
    dsimp only [SgRoundInv, mDivstep2N]
    refine ⟨rfl, rfl, evalWords32Int_p256Words9,
      by rw [evalWords32Int_snoc_zero, hzFeWords], by decide,
      by rw [fe8_zero_val]; simp,
      by simp, fun _ => fe8_zero_val⟩
  let RestLoop : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec e0Ptr).At sp0) ⋆
    Eq ((UInt32.ofBitVec old4).At (sp0 + 4#32)) ⋆
    Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 + 12#32)) ⋆
    Eq ((UInt32.ofBitVec old24).At (sp0 + 24#32)) ⋆
    fe8At (sp0 + 256#32) s7 ⋆ fe8At (sp0 + 288#32) s8 ⋆ fe8At e0Ptr e0 ⋆ R
  have hdm14_lp : dm14 =⋆ Eq ((UInt32.ofBitVec oldDsRa).At (sp0 - 16#32)) ⋆
      sgWorkAt sp0 (zFe.toList ++ [0#32]) p256Words9 fns0
        ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ e0 dnFe0
        0xffffffff#32 qv0 rv0 20#32 padv0 ⋆ RestLoop := by
    dsimp only [sgWorkAt, RestLoop]
    rw [hsnoc, hp9Eq]
    ecancel
  refine eventually_trans _ _ _ _
    (sgLoop_spec hzFeLt hspAl 20 (by decide) (by decide) 0 rfl
      (zFe.toList ++ [0#32]) p256Words9 fns0
      ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ e0 dnFe0
      0xffffffff#32 qv0 rv0 padv0 oldDsRa ⟨rf4b, dm14, csrs4⟩ RestLoop _
      hsp4b hfns0 hinv0 hdm14_lp)
    fun st5 ⟨hpc5, hsp5, ⟨gsF, fsF, fnsF, dFeF, eFeF, dnFeF, mvF, qvF, rvF,
      hgsF9, hfsF9, hfnsF9, ⟨hfnFEq, hdnFInv, hdnFZero⟩, hdm15⟩, hlk5⟩ => ?_
  rcases st5 with ⟨⟨⟨rf5, dm15, csrs5⟩, pc5⟩, tr5⟩
  dsimp only at hpc5 hsp5 hdm15 hlk5
  subst hpc5
  refine eventually_trans _ _ _ _
    (safegcdInvP_epilogue_spec hspAl hsp5 hzFeVal hgsF9 hfsF9 hfnsF9 hfnFEq hdnFInv hdnFZero hdm15)
    fun stF ⟨hpF, hspF, hraF, hExF, hlkF⟩ => .done _ ⟨hpF, hspF, hraF, hExF, ?_⟩
  rw [hlkF, hlk5, hlk4, hlk3, hlk2, hlk1, hsp4b, hsp4a, hsp3', hsp1', hsp,
    hrf2''.1, hrf2'.1, BitVec.add_zero]
  dsimp only [safegcdInvPLeak, aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
    BitVec.add_assoc,
    show (68#32 + 4#32 : BitVec 32) = 72#32 by decide,
    show (68#32 + 8#32 : BitVec 32) = 76#32 by decide,
    show (68#32 + 24#32 : BitVec 32) = 92#32 by decide,
    show (68#32 + 28#32 : BitVec 32) = 96#32 by decide]
  rfl

theorem ecdhPureLeakOk_sgRound {sp0 : BitVec 32} {isLast : Bool}
    (hsp : 0x0d40 ≤ sp0.toNat ∧ sp0.toNat + 256 ≤ 0x1000) :
    EcdhPureLeakOk (sgRoundLeak sp0 isLast) := by
  have hsp16 : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ (sp0 - 16#32).toNat < 0x1000 := by
    have hsub : (sp0 - 16#32).toNat = sp0.toNat - 16 := by
      rw [BitVec.toNat_sub_of_le (by change 16 ≤ sp0.toNat; omega)]
      rfl
    omega
  have hst : ∀ k : Nat, k < 256 →
      0x0d30 ≤ (sp0 + BitVec.ofNat 32 k).toNat ∧ (sp0 + BitVec.ofNat 32 k).toNat < 0x1000 :=
    fun k hk => stackOff_in_range (lim := 256) ⟨by omega, hsp.2⟩ hk
  have hrng : ∀ k sz : Nat, k + sz ≤ 256 →
      0x0d30 ≤ (sp0 + BitVec.ofNat 32 k).toNat ∧ (sp0 + BitVec.ofNat 32 k).toNat + sz ≤ 0x1000 :=
    fun k sz hks => stackRange_of_off (lim := 256) ⟨by omega, hsp.2⟩ hks
  unfold sgRoundLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_ecdhDivstepsN hsp16))
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]
                                         decide +kernel) fun a w h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hst 236 (by decide)
        · exact hst 240 (by decide)
        · exact hst 244 (by decide)
        · exact hst 248 (by decide)))
      (ecdhPureLeakOk_sgFg6832 (hrng 104 36 (by decide))))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_sgDe140172 (hrng 204 32 (by decide))))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))) ?_
  cases isLast
  · refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append (EcdhPureLeakOk.append
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                       decide +kernel) (fun _ _ h => by simp at h))
        (ecdhPureLeakOk_sgFg6832 (hrng 32 36 (by decide))))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                       decide +kernel) (fun _ _ h => by simp at h)))
        (ecdhPureLeakOk_sgDe140172 (hrng 172 32 (by decide))))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                       decide +kernel) (fun _ _ h => by simp at h)))
        (ecdhPureLeakOk_copyWLoop (hrng 68 36 (by decide))))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                       decide +kernel) (fun _ _ h => by simp at h)))
        (ecdhPureLeakOk_copy8 (hrng 140 32 (by decide))))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                       decide +kernel) (fun _ _ h => by simp at h))
  · trivial

theorem ecdhPureLeakOk_sgLoop {sp0 : BitVec 32} (n : Nat)
    (hsp : 0x0d40 ≤ sp0.toNat ∧ sp0.toNat + 256 ≤ 0x1000) :
    EcdhPureLeakOk (sgLoopLeak sp0 n) := by
  induction n with
  | zero => trivial
  | succ k ih => exact EcdhPureLeakOk.append (ecdhPureLeakOk_sgRound hsp) ih

theorem ecdhPureLeakOk_safegcdInvP {sp0 inGPtr e0Ptr ra : BitVec 32}
    (hsp : 0x0d40 ≤ sp0.toNat ∧ sp0.toNat + 320 ≤ 0x1000) :
    EcdhPureLeakOk (safegcdInvPLeak sp0 inGPtr e0Ptr ra) := by
  have hst : ∀ k : Nat, k < 320 →
      0x0d30 ≤ (sp0 + BitVec.ofNat 32 k).toNat ∧ (sp0 + BitVec.ofNat 32 k).toNat < 0x1000 :=
    fun k hk => stackOff_in_range (lim := 320) ⟨by omega, hsp.2⟩ hk
  have hrng : ∀ k sz : Nat, k + sz ≤ 320 →
      0x0d30 ≤ (sp0 + BitVec.ofNat 32 k).toNat ∧ (sp0 + BitVec.ofNat 32 k).toNat + sz ≤ 0x1000 :=
    fun k sz hks => stackRange_of_off (lim := 320) ⟨by omega, hsp.2⟩ hks
  unfold safegcdInvPLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_fetch_store
        (by
          dsimp only [fetchPcsOfLeak]
          decide +kernel) fun a w h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hst 12 (by decide)
        · exact ⟨by omega, by omega⟩)
      (ecdhPureLeakOk_feFreezeBody inGPtr))
      (ecdhPureLeakOk_of_noStore
        (by
          dsimp only [fetchPcsOfLeak]
          decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_lazyFoldAdd (hrng 32 32 (by decide))))
      (ecdhPureLeakOk_of_fetch_store
        (by
          dsimp only [fetchPcsOfLeak]
          decide +kernel) fun a w h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact hst 64 (by decide)))
      (ecdhPureLeakOk_zeroWLoop (hrng 68 36 (by decide))))
      (ecdhPureLeakOk_of_fetch_store
        (by
          dsimp only [fetchPcsOfLeak]
          decide +kernel) fun a w h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hst 68 (by decide)
        · exact hst 72 (by decide)
        · exact hst 76 (by decide)
        · exact hst 92 (by decide)
        · exact hst 96 (by decide)))
      (ecdhPureLeakOk_zero8 (hrng 140 32 (by decide))))
      (ecdhPureLeakOk_of_noStore
        (by
          dsimp only [fetchPcsOfLeak]
          decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_copy8 (hrng 172 32 (by decide))))
      (ecdhPureLeakOk_of_fetch_store
        (by
          dsimp only [fetchPcsOfLeak]
          decide +kernel) fun a w h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hst 236 (by decide)
        · exact hst 248 (by decide)))
      (ecdhPureLeakOk_sgLoop 20 ⟨hsp.1, by omega⟩))
      (ecdhPureLeakOk_of_noStore
        (by
          dsimp only [fetchPcsOfLeak]
          decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_copy8 (hrng 256 32 (by decide))))
      (ecdhPureLeakOk_of_noStore
        (by
          dsimp only [fetchPcsOfLeak]
          decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_cnegLazy ⟨by omega, hsp.2⟩ (hrng 256 32 (by decide))))
      (ecdhPureLeakOk_of_noStore
        (by
          dsimp only [fetchPcsOfLeak]
          decide +kernel) (fun _ _ h => by simp at h))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
