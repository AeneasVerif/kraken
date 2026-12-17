/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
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
# FrameCalc WP Proof for `ecdsa_ord_sqr_n_mont`

Proves `ecdsa_ord_sqr_n_mont_wp` against `ecdsaOrdSqrNMontSpec ro` (`rep`-fold Montgomery squaring
mod `n256`, supporting both exact in-place `out4 = a4` and disjoint RAM / `.rodata` input).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem ordMontSqrN_step (a k : Nat) :
    ordMontSqrN (ordMontMul a a) k = ordMontSqrN a (k + 1) := rfl

private theorem ordMontSqrN_succ (k a : Nat) :
    ordMontSqrN a (k + 1) = ordMontMul (ordMontSqrN a k) (ordMontSqrN a k) := by
  induction k generalizing a with
  | zero =>
    change (a * a * n256RInv % n256) % n256 = (a % n256 * (a % n256) * n256RInv) % n256
    rw [Nat.mod_mod, Nat.mul_mod (a * a), Nat.mul_mod (a % n256 * (a % n256)),
      Nat.mul_mod a a, Nat.mul_mod (a % n256) (a % n256), Nat.mod_mod]
  | succ k ih =>
    have h1 : ordMontSqrN a (k + 2) = ordMontSqrN (ordMontSqr a) (k + 1) := by
      simp only [ordMontSqrN]
    have h2 : ordMontSqrN a (k + 1) = ordMontSqrN (ordMontSqr a) k := by
      simp only [ordMontSqrN]
    rw [h1, h2]; exact ih (ordMontSqr a)

private theorem ordMontSqrN_lt {a : Nat} (ha : a < n256) :
    ∀ k, ordMontSqrN a k < n256
  | 0 => by simp only [ordMontSqrN, Nat.mod_eq_of_lt ha]; exact ha
  | k + 1 => by rw [ordMontSqrN_succ]; exact ordMontMul_lt _ _

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_ord_sqr_n_mont`. -/
public theorem ecdsa_ord_sqr_n_mont_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMul : Γ.Has "ecdsa_ord_mul_mont" (ecdsaOrdMulMontSpec ro)) :
    ∀ a m Q X, ecdsaOrdSqrNMontSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_ord_sqr_n_mont_body a m Q X := by
  rintro ⟨out4, a4, rep, ⟨⟩⟩ m Q X ⟨hRo, hdisj, as, R, hasL, hlayout, hQ⟩
  unfold Func.wpRoInd ecdsa_ord_sqr_n_mont_body
  -- Shared loop 2 (`r = 0..rep`): repeated `ecdsa_ord_mul_mont(out4, out4, out4)`
  have hLoop2 : ∀ m1, (array64 out4 as ⋆ R) m1 → m1.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X
        (.group (sig := [[i64]])
          (fun Js => Blocks.cons (fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                        args := (Arg.var p.fst, Arg.var rep, ()) } fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.call (as := [i64, i64, i64]) (bs := []) "ecdsa_ord_mul_mont"
                (Arg.var out4, Arg.var out4, Arg.var out4, ()) fun _ =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p.fst, Arg.imm 1#64, ()) } fun p_2 =>
                Expr.jump Js.fst (Arg.var p_2.fst, ()))
              (Expr.ret ())) Blocks.nil)
          (fun Js => Expr.jump Js.fst (Arg.imm 0#64, ()))) m1 := by
    intro m1 hm1 hd1
    refine wpRoInd_loop_mem (α := Nat) (proj := fun r => (BitVec.ofNat 64 r, ()))
      (μ := fun r => rep.toNat - r)
      (Inv := fun r ml => r ≤ rep.toNat ∧ ml.inter ro.mem = ∅ ∧
        ∃ cur : List (BitVec 64), cur.length = 4 ∧
          (limbsVal as < n256 →
            limbsVal cur = ordMontSqrN (limbsVal as) r ∧ limbsVal cur < n256) ∧
          (array64 out4 cur ⋆ R) ml)
      (hentry := fun J hJ => by
        dsimp only [wpRoInd, vals, Arg.val]
        exact hJ 0 m1 ⟨Nat.zero_le _, hd1, as, hasL,
          fun hlt => ⟨by simp only [ordMontSqrN, Nat.mod_eq_of_lt hlt], hlt⟩, hm1⟩)
      (hbody := fun J r ml ⟨hr, hmd, cur, hcurL, hcurV, hml⟩ ih => by
        dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
          CmpOp.evalBits, i64]
        by_cases hrlt : r < rep.toNat
        · have hUlt : (BitVec.ofNat 64 r).ult rep = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_trans hrlt rep.isLt), decide_eq_true_eq]; exact hrlt
          refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
          have hregOut : (region out4 32 ⋆ R) ml :=
            array64_to_region_sep (xs := cur) (by rw [hcurL]) (by decide) hml
          have hbrOut : BytesReadable ro ml out4 (bytes64 cur) :=
            Or.inl ⟨R, array64_to_bytes_sep (by rw [hcurL]; decide) hml⟩
          obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hml : (R ⋆ array64 out4 cur) ml)
          have hmlAt := array64_to_bytes_sep (xs := cur) (by rw [hcurL]; decide) (by fperm hmREq)
          refine ⟨fun _ ml' => ∃ nxt : List (BitVec 64), nxt.length = 4 ∧
              (limbsVal as < n256 →
                limbsVal nxt = ordMontSqrN (limbsVal as) (r + 1) ∧ limbsVal nxt < n256) ∧
              (array64 out4 nxt ⋆ R) ml' ∧ ml'.inter ro.mem = ∅, X,
            hMul _ _ _ _ ⟨hRo, hmd, cur, cur, Eq mR, hcurL, hcurL,
              array64_to_region_sep (xs := cur) (by rw [hcurL]) (by decide) (by fperm hmREq),
              hbrOut, hbrOut, fun nxt ml' hnxtL _ hnxtM hml' => by
                have hd' : ml'.inter ro.mem = ∅ :=
                  sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, hcurL, hnxtL])
                    hmd hmlAt (array64_to_bytes_sep (by rw [hnxtL]; decide) hml')
                have hml'' := sep_subst_eq_l (by fperm hml' : (Eq mR ⋆ array64 out4 nxt) ml') hmRP
                refine ⟨nxt, hnxtL, fun hasLt => ?_, by fperm hml'', hd'⟩
                obtain ⟨hv, hlt⟩ := hcurV hasLt
                obtain ⟨hvm, hltm⟩ := hnxtM hlt
                rw [hv, ← ordMontSqrN_succ] at hvm
                exact ⟨hvm, hltm⟩⟩,
            fun ⟨⟩ ml' ⟨nxt, hnxtL, hnxtV, hml', hd'⟩ => ?_, fun _ _ _ _ hx => hx⟩
          dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
          have hadd1 : BitVec.ofNat 64 r + 1#64 = BitVec.ofNat 64 (r + 1) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_trans hrlt rep.isLt),
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hrlt rep.isLt)]
          rw [hadd1]
          exact ih (r + 1) ml' (by omega) ⟨by omega, hd', nxt, hnxtL, hnxtV, hml'⟩
        · have hreq : r = rep.toNat := by omega
          have hUltF : (BitVec.ofNat 64 r).ult rep = false := by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hr rep.isLt), decide_eq_false_iff_not]; omega
          refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
          rw [hreq] at hcurV
          exact hQ cur ml hcurL hcurV hml)
  -- Loop 1 (`i = 0..4`): copy `out4[i] = a4[i]` (handles both `out4 = a4` and disjoint!)
  rcases hlayout with ⟨rfl, hmA⟩ | ⟨hmReg, hfr⟩
  · -- In-place `out4 = a4`: each iteration loads `as[i]` and writes back `as[i]`, keeping `as`!
    refine wpRoInd_loop_mem (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
      (μ := fun i => 4 - i)
      (Inv := fun i ml => i ≤ 4 ∧ ml.inter ro.mem = ∅ ∧ (array64 out4 as ⋆ R) ml)
      (hentry := fun J hJ => by dsimp only [wpRoInd, vals, Arg.val]; exact hJ 0 m ⟨Nat.zero_le 4,
        hdisj, hmA⟩)
      (hbody := fun J i ml ⟨hi, hmd, hml⟩ ih => by
        dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
          CmpOp.evalBits, i64]
        by_cases hilt : i < 4
        · have hUlt : (BitVec.ofNat 64 i).ult (4 : BitVec 64) = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              show (4 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]; exact hilt
          refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
          dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
          have hmul8 : BitVec.ofNat 64 i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]
          rw [hmul8]
          have hld := array64_load_idx (ro := ro) (i := i) (by omega) hml
          obtain ⟨hst, hm'⟩ := array64_store_idx (i := i) (by omega) (as[i]'(by omega)) hml
          rw [List.set_getElem_self] at hm'
          have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
          refine ⟨as[i]'(by omega), hld, hst, ?_⟩
          rw [hadd1]
          exact ih (i + 1) _ (by omega) ⟨by omega, storeMem_inter_eq_empty_of_disjoint hmd hst, hm'⟩
        · have hieq : i = 4 := by omega
          have hUltF : (BitVec.ofNat 64 i).ult (4 : BitVec 64) = false := by rw [hieq]; decide
          exact ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => hLoop2 ml hml hmd⟩)
  · -- Disjoint RAM / `.rodata` input: copy `a4[0..4)` into `out4[0..4)`
    obtain ⟨o0, o1, o2, o3, hmOut0⟩ := region32_to_array64 hmReg
    refine wpRoInd_loop_mem (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
      (μ := fun i => 4 - i)
      (Inv := fun i ml => i ≤ 4 ∧ ml.inter ro.mem = ∅ ∧ EcdsaFrameReadable ro ml R a4 (bytes64 as) ∧
        ∃ cur : List (BitVec 64), cur.length = 4 ∧ cur.take i = as.take i ∧
          (array64 out4 cur ⋆ R) ml)
      (hentry := fun J hJ => by
        dsimp only [wpRoInd, vals, Arg.val]
        exact hJ 0 m ⟨Nat.zero_le 4, hdisj, hfr, [o0, o1, o2, o3], rfl, rfl, hmOut0⟩)
      (hbody := fun J i ml ⟨hi, hmd, hfrl, cur, hcurL, hpref, hml⟩ ih => by
        dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
          CmpOp.evalBits, i64]
        by_cases hilt : i < 4
        · have hUlt : (BitVec.ofNat 64 i).ult (4 : BitVec 64) = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              show (4 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]; exact hilt
          refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
          dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
          have hmul8 : BitVec.ofNat 64 i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]
          rw [hmul8]
          have hbrA : BytesReadable ro ml a4 (bytes64 as) :=
            ecdsaFrameReadable_to_bytesReadable (by fperm hml : (_ ⋆ R) ml) hfrl
          have hld := load_u64_of_bytesReadable hbrA (i := i) (by omega) (by rw [hasL]; decide)
          obtain ⟨hst, hm'⟩ := array64_store_idx (i := i) (by omega) (as[i]'(by omega)) hml
          have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
          have hpref' : (cur.set i (as[i]'(by omega))).take (i + 1) = as.take (i + 1) := by
            rw [List.take_succ_eq_append_getElem (by simp [hcurL]; omega),
              List.take_succ_eq_append_getElem (by omega : i < as.length),
              List.take_set_of_le (Nat.le_refl i), hpref, List.getElem_set_self]
          refine ⟨as[i]'(by omega), hld, hst, ?_⟩
          rw [hadd1]
          exact ih (i + 1) _ (by omega) ⟨by omega, storeMem_inter_eq_empty_of_disjoint hmd hst,
            ecdsaFrameReadable_storeMem hst hfrl, cur.set i (as[i]'(by omega)),
            by simp [hcurL], hpref', hm'⟩
        · have hieq : i = 4 := by omega
          have hUltF : (BitVec.ofNat 64 i).ult (4 : BitVec 64) = false := by rw [hieq]; decide
          refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
          have hcurEq : cur = as := by
            rw [← List.take_length (l := cur), hcurL, ← hieq, hpref, hieq, ← hasL, List.take_length]
          rw [hcurEq] at hml
          exact hLoop2 ml hml hmd)

#assert_std3 ecdsa_ord_sqr_n_mont_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
