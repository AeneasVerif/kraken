/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `ecdsa_ord_cond_sub5`

Proves `ecdsa_ord_cond_sub5_wp` against `ecdsaOrdCondSub5Spec ro`, refining `Ref.ordCondSub5`
and proving canonical `< n256` reduction whenever `limbsVal us < 2 * n256` plus 32B stack wipe.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private def ordSubChain (us ns : List (BitVec 64)) : Nat → List (BitVec 64) × Nat
  | 0 => ([], 0)
  | i + 1 =>
    let (ds, bw) := ordSubChain us ns i
    let (di, bw') := subBorrow64 bw (us.getD i 0#64).toNat (ns.getD i 0#64).toNat
    (ds ++ [BitVec.ofNat 64 di], bw')

private theorem ordSubChain_len (us ns : List (BitVec 64)) :
    ∀ i, (ordSubChain us ns i).1.length = i ∧ (ordSubChain us ns i).2 ≤ 1
  | 0 => ⟨rfl, Nat.zero_le 1⟩
  | i + 1 => by
    have ih := ordSubChain_len us ns i
    dsimp only [ordSubChain, subBorrow64]
    split <;> simp [ih.1]

private theorem ordSubChain_4_eq_sub4 (u0 u1 u2 u3 u4 : BitVec 64) :
    let (ds, bw) := ordSubChain [u0, u1, u2, u3, u4] (limbs64ToBv n256Limbs) 4
    bvToLimbs64 ds = (sub4 [u0.toNat, u1.toNat, u2.toNat, u3.toNat] n256Limbs).1 ∧
    bw = (sub4 [u0.toNat, u1.toNat, u2.toNat, u3.toNat] n256Limbs).2 := by
  have hlt : ∀ {b a y : Nat}, b ≤ 1 → a < 2 ^ 64 → y < 2 ^ 64 →
      (subBorrow64 b a y).1 < 2 ^ 64 := fun hb ha hy => by
    dsimp only [subBorrow64]; split <;> omega
  simp only [ordSubChain, sub4, bvToLimbs64, limbs64ToBv, n256Limbs, limb,
    List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    List.nil_append, List.cons_append]
  have hb : ∀ bw x y, (subBorrow64 bw x y).2 ≤ 1 := fun bw x y => by
    dsimp only [subBorrow64]; split <;> omega
  let b0 := (subBorrow64 0 u0.toNat 0xf3b9cac2fc632551).2
  let b1 := (subBorrow64 b0 u1.toNat 0xbce6faada7179e84).2
  let b2 := (subBorrow64 b1 u2.toNat 0xffffffffffffffff).2
  have h0 := hlt (Nat.zero_le 1) u0.isLt (by decide : 0xf3b9cac2fc632551 < 2 ^ 64)
  have h1 := hlt (hb 0 u0.toNat 0xf3b9cac2fc632551) u1.isLt
    (by decide : 0xbce6faada7179e84 < 2 ^ 64)
  have h2 := hlt (hb b0 u1.toNat 0xbce6faada7179e84) u2.isLt
    (by decide : 0xffffffffffffffff < 2 ^ 64)
  have h3 := hlt (hb b1 u2.toNat 0xffffffffffffffff) u3.isLt
    (by decide : 0xffffffff00000000 < 2 ^ 64)
  dsimp only [b0, b1] at h2 h3
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 0xf3b9cac2fc632551 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 0xbce6faada7179e84 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 0xffffffffffffffff < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 0xffffffff00000000 < 2 ^ 64),
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, and_self]

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_ord_cond_sub5`. -/
public theorem ecdsa_ord_cond_sub5_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, ecdsaOrdCondSub5Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_ord_cond_sub5_body a m Q X := by
  rintro ⟨out4, in5, ⟨⟩⟩ m Q X ⟨hRo, hdisj, us, R, hlen, hm0, hfr, hQ⟩
  rcases us with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  let us : List (BitVec 64) := [u0, u1, u2, u3, u4]
  let ns : List (BitVec 64) := limbs64ToBv n256Limbs
  obtain ⟨pOrd, R_ro, hOrdAddr, _, hOrdMem⟩ := hRo.order
  have hfr_to_br : ∀ (P : Mem 64 → Prop) (ml : Mem 64),
      (P ⋆ R) ml → ml.inter ro.mem = ∅ → BytesReadable ro ml in5 (bytes64 us) := by
    intro P ml hml hmd
    rcases hfr with hram | ⟨_, R_u, hru⟩
    · exact ecdsaFrameReadable_to_bytesReadable hml (Or.inl hram)
    · exact Or.inr ⟨hmd, R_u, hru⟩
  have hzext : ∀ c : Bool, BitVec.ofNat 64 c.toNat = if c then 1#64 else 0#64 := fun c => by
    cases c <;> rfl
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hse4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide
  unfold Func.wpRoInd ecdsa_ord_cond_sub5_body
  refine wpRoInd_sa_z8 32 3 hm0 hdisj fun pD mA hmA hdisjA done hdone => ?_
  obtain ⟨d0, d1, d2, d3, hmD0⟩ := region32_to_array64 hmA
  have hdsLen0 : (ordSubChain us ns 4).1.length = 4 := (ordSubChain_len us ns 4).1
  have hbwFinLe0 : (ordSubChain us ns 4).2 ≤ 1 := (ordSubChain_len us ns 4).2
  generalize hdsDef : (ordSubChain us ns 4).1 = dsTarget at hdsLen0
  generalize hbwDef : (ordSubChain us ns 4).2 = bwFinal at hbwFinLe0
  have hdsLen : dsTarget.length = 4 := hdsLen0
  have hbwFinLe : bwFinal ≤ 1 := hbwFinLe0
  -- Loop 1: subtract n256 into local `d[4]`
  refine wpRoInd_loop_mem (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 (ordSubChain us ns i).2, BitVec.ofNat 64 i, ()))
    (μ := fun i => 4 - i)
    (Inv := fun i ml => i ≤ 4 ∧ ml.inter ro.mem = ∅ ∧
      ∃ cur : List (BitVec 64), cur.length = 4 ∧ cur.take i = (ordSubChain us ns i).1 ∧
        (array64 pD cur ⋆ region out4 32 ⋆ R) ml)
    (hentry := fun J hJ => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hJ 0 mA ⟨Nat.zero_le 4, hdisjA, [d0, d1, d2, d3], rfl, rfl, by fperm hmD0⟩)
    (hbody := fun J i ml ⟨hi, hmd, cur, hcurL, hpref, hml⟩ ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64]
      by_cases hilt : i < 4
      · have hUlt : (BitVec.ofNat 64 i).ult 4#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]; exact hilt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64]
        have hmul8 : BitVec.ofNat 64 i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]
        rw [hmul8]
        have hbU : BytesReadable ro ml in5 (bytes64 us) :=
          hfr_to_br (array64 pD cur ⋆ region out4 32) ml (by fperm hml) hmd
        have hbN : BytesReadable ro ml pOrd (bytes64 ns) := Or.inr ⟨hmd, R_ro, hOrdMem⟩
        refine ⟨us[i]'(by simp [us]; omega),
          load_u64_of_bytesReadable hbU (i := i) (by simp [us]; omega) (by simp [us]), ?_⟩
        refine ⟨pOrd, hOrdAddr, ?_⟩
        rw [show BitVec.ofNat 64 i <<< ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * i)
          from by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]]
        refine ⟨ns[i]'(by simp [ns, limbs64ToBv, n256Limbs]; omega),
          load_u64_of_bytesReadable hbN (i := i) (by simp [ns, limbs64ToBv, n256Limbs]; omega)
            (by decide), ?_⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i32, i64]
        rw [hzext, hzext]
        have hbwLe : (BitVec.ofNat 64 (ordSubChain us ns i).2).toNat ≤ 1 := by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ordSubChain_len us ns i).2 (by decide))]
          exact (ordSubChain_len us ns i).2
        have hbwEq : (BitVec.ofNat 64 (ordSubChain us ns i).2).toNat = (ordSubChain us ns i).2 := by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ordSubChain_len us ns i).2 (by decide))]
        have hstep := bv64_sub_borrow_step (us[i]'(by simp [us]; omega))
          (ns[i]'(by simp [ns, limbs64ToBv, n256Limbs]; omega))
          (BitVec.ofNat 64 (ordSubChain us ns i).2) hbwLe
        have hga : us.getD i 0#64 = us[i]'(by simp [us]; omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
        have hgn : ns.getD i 0#64 = ns[i]'(by simp [ns, limbs64ToBv, n256Limbs]; omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
        let diBv := (us[i]'(by simp [us]; omega) -
          ns[i]'(by simp [ns, limbs64ToBv, n256Limbs]; omega)) -
          BitVec.ofNat 64 (ordSubChain us ns i).2
        have hdiEq : diBv = BitVec.ofNat 64
            (subBorrow64 (ordSubChain us ns i).2 (us.getD i 0#64).toNat (ns.getD i 0#64).toNat).1 :=
              by
          have h1 := congrArg Prod.fst hstep; dsimp only at h1
          apply BitVec.eq_of_toNat_eq
          rw [h1, hbwEq, ← hga, ← hgn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            dsimp only [subBorrow64]; split
            · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (us.getD i 0#64).isLt
            · have := (us.getD i 0#64).isLt; have := (ns.getD i 0#64).isLt; omega)]
        have hbwNext : ((if (us[i]'(by simp [us]; omega)).ult
              (ns[i]'(by simp [ns, limbs64ToBv, n256Limbs]; omega)) then 1#64 else 0#64) |||
            (if ((us[i]'(by simp [us]; omega)) -
              (ns[i]'(by simp [ns, limbs64ToBv, n256Limbs]; omega))).ult
              (BitVec.ofNat 64 (ordSubChain us ns i).2) then 1#64 else 0#64)) =
            BitVec.ofNat 64 (ordSubChain us ns (i + 1)).2 := by
          have h2 := congrArg Prod.snd hstep; dsimp only at h2
          apply BitVec.eq_of_toNat_eq
          rw [h2, hbwEq, ← hga, ← hgn, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ordSubChain_len us ns (i + 1)).2 (by decide))]
          rfl
        obtain ⟨hst, hm'⟩ := array64_store_idx (i := i) (by omega : i < cur.length) diBv
          (by fperm hml : (array64 pD cur ⋆ (region out4 32 ⋆ R)) ml)
        refine ⟨hst, ?_⟩
        have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        rw [hbwNext, hadd1]
        have hpref' : (cur.set i diBv).take (i + 1) = (ordSubChain us ns (i + 1)).1 := by
          rw [List.take_succ_eq_append_getElem (by simp [hcurL]; omega),
            List.take_set_of_le (Nat.le_refl i), hpref, List.getElem_set_self, hdiEq]; rfl
        have hdisj' : (storeMem ml i64 (pD + BitVec.ofNat 64 (8 * i)) diBv).inter ro.mem = ∅ :=
          storeMem_inter_eq_empty_of_disjoint hmd hst
        exact ih (i + 1) (storeMem ml i64 (pD + BitVec.ofNat 64 (8 * i)) diBv) (by omega)
          ⟨by omega, hdisj', cur.set i diBv, by simp [hcurL], hpref', by fperm hm'⟩
      · have hieq : i = 4 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 4).ult 4#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        have hcurEq : cur = dsTarget := by
          rw [← List.take_length (l := cur), hcurL, hpref, hdsDef]
        rw [hcurEq] at hml
        rw [hbwDef]
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i32, i64]
        rw [hse4, show (4#64 : BitVec 64) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * 4) by decide]
        have hbU : BytesReadable ro ml in5 (bytes64 us) :=
          hfr_to_br (array64 pD dsTarget ⋆ region out4 32) ml (by fperm hml) hmd
        refine ⟨u4, load_u64_of_bytesReadable hbU (i :=
          4) (by simp [us]) (by show 8 * 5 < 2 ^ 64; decide), ?_⟩
        rw [hzext]
        let keepBv : BitVec 64 := if u4.ult (BitVec.ofNat 64 bwFinal) then 1#64 else 0#64
        have hkeep01 : keepBv = 0#64 ∨ keepBv = 1#64 := by
          dsimp only [keepBv]; split <;> simp
        let outTarget : List (BitVec 64) :=
          if keepBv = 0#64 then dsTarget else [u0, u1, u2, u3]
        have houtLen : outTarget.length = 4 := by
          dsimp only [outTarget]; split <;> simp [hdsLen]
        obtain ⟨o0, o1, o2, o3, hmOut0⟩ := region32_to_array64 (by fperm hml :
          (region out4 32 ⋆ (array64 pD dsTarget ⋆ R)) ml)
        -- Loop 2: branchless select into `out4` (already unfolded by `dsimp only [wpRoInd]`)
        intro ⟨J2, ⟨⟩⟩ hJ2
        have hLoop2 : ∀ (rem : Nat) (j : Nat) (ml2 : Mem 64),
            rem = 4 - j → j ≤ 4 → ml2.inter ro.mem = ∅ →
            ∀ cur2 : List (BitVec 64), cur2.length = 4 → cur2.take j = outTarget.take j →
              (array64 out4 cur2 ⋆ array64 pD dsTarget ⋆ R) ml2 →
              J2 (BitVec.ofNat 64 j, ()) ml2 := by
          intro rem
          induction rem with
          | zero =>
            intro j ml2 hrem hj hmd2 cur2 hcur2L hpref2 hml2
            have hjeq : j = 4 := by omega
            subst hjeq
            apply hJ2.1
            have hUlt2F : (BitVec.ofNat 64 4).ult 4#64 = false := by decide
            refine ⟨fun ht => absurd (hUlt2F.symm.trans ht) (by decide), fun _ => ?_⟩
            have hcur2Eq : cur2 = outTarget := by
              rw [← List.take_length (l := cur2), hcur2L, hpref2, ← houtLen, List.take_length]
            rw [hcur2Eq] at hml2
            dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32,
              i64]
            rw [hse0, show (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
            have hregD : (region pD 32 ⋆ (array64 out4 outTarget ⋆ R)) ml2 :=
              array64_to_region_sep (xs := dsTarget) (by rw [hdsLen]) (by decide) (by fperm hml2)
            refine ⟨fun _ m3 => (Eq ((List.replicate 32 (0 : UInt8)).At pD) ⋆
                (array64 out4 outTarget ⋆ R)) m3,
              fun g cs xs m_out => (X g cs xs ⋆ region pD 32) m_out,
              hMz _ _ _ _ ⟨array64 out4 outTarget ⋆ R, hregD, fun _ h => h⟩,
              fun ⟨⟩ m3 hm3 => ?_, fun _ _ _ _ hx => hx⟩
            dsimp only at hm3
            have hregD3 : ((array64 out4 outTarget ⋆ R) ⋆ region pD 32) m3 := by
              have h1 := eq_At_to_region_sep (bs := List.replicate 32 0) (n := 32) (by decide) hm3
              fperm h1
            have hbvEq : bvToLimbs64 outTarget = ordCondSub5 (bvToLimbs64 us) := by
              have h4 := ordSubChain_4_eq_sub4 u0 u1 u2 u3 u4
              change bvToLimbs64 (ordSubChain us ns 4).1 =
                (sub4 [u0.toNat, u1.toNat, u2.toNat, u3.toNat] n256Limbs).1 ∧
                (ordSubChain us ns 4).2 =
                (sub4 [u0.toNat, u1.toNat, u2.toNat, u3.toNat] n256Limbs).2 at h4
              rw [hdsDef, hbwDef] at h4
              obtain ⟨hdsEq, hbwEq4⟩ := h4
              unfold ordCondSub5
              simp only [bvToLimbs64, us, List.map, limb, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD]
              rcases hsub : sub4 [u0.toNat, u1.toNat, u2.toNat, u3.toNat] n256Limbs with ⟨dN, w3⟩
              rw [hsub] at hdsEq hbwEq4
              dsimp only at hdsEq hbwEq4 ⊢
              have hkeep_iff : keepBv = 0#64 ↔ (subBorrow64 w3 u4.toNat 0).2 = 0 := by
                dsimp only [keepBv, subBorrow64]
                rw [← hbwEq4, BitVec.ult, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbwFinLe (by decide))]
                by_cases hlt : u4.toNat < bwFinal
                · simp only [hlt, decide_true, ↓reduceIte, show (1#64 = 0#64) ↔ False by decide,
                    show ¬ (0 + bwFinal ≤ u4.toNat) by omega, false_iff]; decide
                · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
                    show 0 + bwFinal ≤ u4.toNat by omega]
              have hdL : Limbs64 4 dN := hdsEq ▸ hdsLen ▸ limbs64_bvToLimbs64 dsTarget
              have huL : Limbs64 4 [u0.toNat, u1.toNat, u2.toNat, u3.toNat] :=
                ⟨rfl, by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;>
                  exact BitVec.isLt _⟩
              rw [select4_eq _ hdL huL]
              by_cases hk0 : keepBv = 0#64
              · have h0 := hkeep_iff.mp hk0
                simp only [outTarget, hk0, ↓reduceIte, h0]
                exact hdsEq
              · have hne0 : (subBorrow64 w3 u4.toNat 0).2 ≠ 0 := fun h => hk0 (hkeep_iff.mpr h)
                simp only [outTarget, hk0, ↓reduceIte, hne0, List.map]
            have hred : limbsVal us < 2 * n256 →
                limbsVal outTarget = limbsVal us % n256 ∧ limbsVal outTarget < n256 := by
              intro hlt2
              have huL5 : Limbs64 5 (bvToLimbs64 us) := limbs64_bvToLimbs64 us
              have hvalU : evalSat (bvToLimbs64 us) = limbsVal us := by
                rw [← evalBv64_eq_evalSat]; simp [evalBv64, limbsVal, us]
              have hvalO : evalSat (bvToLimbs64 outTarget) = limbsVal outTarget := by
                rw [← evalBv64_eq_evalSat]
                rcases hout : outTarget with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;>
                  try (simp [hout] at houtLen; done)
                simp [evalBv64, limbsVal]
              have ⟨_, hm, hl⟩ := ordCondSub5_spec huL5 (hvalU ▸ hlt2)
              rw [← hbvEq, hvalO] at hm hl
              rw [hvalU] at hm
              exact ⟨hm, hl⟩
            exact hdone () m3 (array64 out4 outTarget ⋆ R) hregD3
              fun m4 hm4 => hQ outTarget m4 houtLen hbvEq hred hm4
          | succ rem ih2 =>
            intro j ml2 hrem hj hmd2 cur2 hcur2L hpref2 hml2
            have hjlt : j < 4 := by omega
            apply hJ2.1
            have hUlt2 : (BitVec.ofNat 64 j).ult 4#64 = true := by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]; exact hjlt
            refine ⟨fun _ => ?_, fun hf => absurd (hUlt2.symm.trans hf) (by decide)⟩
            dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64]
            have hmul8 : BitVec.ofNat 64 j * (8 : BitVec 64) = BitVec.ofNat 64 (8 * j) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mul_comm]
            rw [hmul8]
            have hbD : BytesReadable ro ml2 pD (bytes64 dsTarget) := by
              left; exact ⟨array64 out4 cur2 ⋆ R,
                array64_to_bytes_sep (by rw [hdsLen]; decide) (by fperm hml2)⟩
            have hbU2 : BytesReadable ro ml2 in5 (bytes64 us) :=
              hfr_to_br (array64 out4 cur2 ⋆ array64 pD dsTarget) ml2 (by fperm hml2) hmd2
            refine ⟨dsTarget[j]'(by omega),
              load_u64_of_bytesReadable hbD (i := j) (by omega) (by rw [hdsLen]; decide), ?_⟩
            refine ⟨us[j]'(by show j < 5; omega),
              load_u64_of_bytesReadable hbU2 (i := j) (by show j < 5; omega)
                (by show 8 * 5 < 2 ^ 64; decide), ?_⟩
            have hsel' : (dsTarget[j]'(by omega) &&&
                  ~~~((0 : BitVec 64) -
                    (if u4.ult (BitVec.ofNat 64 bwFinal) = true then 1#64 else 0#64)) |||
                us[j]'(by show j < 5; omega) &&&
                  ((0 : BitVec 64) -
                    (if u4.ult (BitVec.ofNat 64 bwFinal) = true then 1#64 else 0#64))) =
                if keepBv = 0#64 then dsTarget[j]'(by omega)
                else us[j]'(by show j < 5; omega) :=
              bv64_mask_select keepBv (dsTarget[j]'(by omega))
                (us[j]'(by show j < 5; omega)) hkeep01
            rw [hsel']
            let wj := if keepBv = 0#64 then dsTarget[j]'(by omega)
              else us[j]'(by show j < 5; omega)
            have hwjEq : wj = outTarget[j]'(by omega) := by
              dsimp only [wj, outTarget]
              by_cases hk0 : keepBv = 0#64
              · simp [hk0]
              · simp only [hk0, ↓reduceIte]
                rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
            obtain ⟨hst2, hm2'⟩ := array64_store_idx (i := j) (by omega : j < cur2.length)
              wj (by fperm hml2 : (array64 out4 cur2 ⋆ (array64 pD dsTarget ⋆ R)) ml2)
            refine ⟨hst2, ?_⟩
            have hadd1 : BitVec.ofNat 64 j + (1 : BitVec 64) = BitVec.ofNat 64 (j + 1) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)]
            rw [hadd1]
            have hpref2' : (cur2.set j wj).take (j + 1) = outTarget.take (j + 1) := by
              rw [List.take_succ_eq_append_getElem (by simp [hcur2L]; omega),
                List.take_succ_eq_append_getElem (by omega : j < outTarget.length),
                List.take_set_of_le (Nat.le_refl j), hpref2, List.getElem_set_self, hwjEq]
            have hdisj2' : (storeMem ml2 i64 (out4 + BitVec.ofNat 64 (8 * j)) wj).inter ro.mem =
              ∅ :=
              storeMem_inter_eq_empty_of_disjoint hmd2 hst2
            exact ih2 (j + 1) (storeMem ml2 i64 (out4 + BitVec.ofNat 64 (8 * j)) wj)
              (by omega) (by omega) hdisj2' (cur2.set j wj) (by simp [hcur2L]) hpref2'
              (by fperm hm2')
        exact hLoop2 4 0 ml rfl (Nat.zero_le 4) hmd [o0, o1, o2, o3] rfl rfl (by fperm hmOut0))

#assert_std3 ecdsa_ord_cond_sub5_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
