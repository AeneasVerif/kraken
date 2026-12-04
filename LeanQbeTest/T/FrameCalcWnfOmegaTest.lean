module

import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbeTest.T.FrameCalc.Budget
meta import LeanQbeTest.T.FrameCalc.Budget

/-!
# `wnf_omega` and `wnf` Production-Hardening Tests (FrameCalc V2.5 A1)

Covers:
1. Preservation of existing `wnf` behavior (including Rule N3 keeping atom equalities).
2. `wnf_omega` location variants (`⊢`, `at h`, `at h1 h2`, `at h ⊢`, `at *`) and disequalities.
3. Newly registered `@[wnf]` lemmas and bitwise `natIntervalOf` bounds (`|||`, `^^^`, `&&&`,
   `truncate_eq_setWidth`, `toNat_cast`, `UInt8.toNat_toBitVec`, `UInt8.toNat_ofBitVec`).
4. Representative Vibesat (`XorGaussWp0`, `XorGaussWp2`, `XorGaussWp5`, `Search`) and Kissat
   `BitVec 32`/`64` wrap goals under explicit `fc_budget` limits.
5. `sym =>` + `ftactic => wnf_omega` integration and `<= std3` axiom verification.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCWnfOmegaTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Existing `wnf` Rule N3 preserved + `wnf_omega` locations & atom eq/ne -/

fc_budget 40 in
theorem wnf_n3_preserved (x : BitVec 64) (h : x = 0#64) : x = 0#64 := by
  wnf (strict := true) at h
  exact h

fc_budget 40 in
theorem wnf_default_preserves_or_uint8 (x y : BitVec 32) (b : UInt8)
    (h1 : (x ||| y).toNat = 0) (h2 : b.toBitVec.toNat = 0) :
    (x ||| y).toNat = 0 ∧ b.toBitVec.toNat = 0 := by
  wnf at h1 h2
  exact ⟨h1, h2⟩

fc_budget 150 in
theorem wnf_omega_goal_only (x : BitVec 64) (h : x.toNat + 8 < 2 ^ 64) :
    (x + 8#64).toNat = x.toNat + 8 := by
  wnf_omega

fc_budget 40 in
theorem wnf_omega_at_hyp_atom_eq (x : BitVec 64) (h : x = 0#64) : x.toNat = 0 := by
  wnf_omega at h

fc_budget 150 in
theorem wnf_omega_at_hyp_atom_ne (x : BitVec 64) (h : x ≠ 0#64) : x.toNat ≥ 1 := by
  wnf_omega at h

fc_budget 150 in
theorem wnf_omega_expr_ne (x : BitVec 32) (hx : x.toNat < 100) (h : x + 1#32 ≠ 5#32) :
    x.toNat ≠ 4 := by
  wnf_omega at h

fc_budget 100 in
theorem wnf_omega_neg_eq (a b : BitVec 32) (ha : a.toNat + 1 < 2 ^ 32)
    (h : ¬ (a + 1#32 = b)) : a.toNat + 1 ≠ b.toNat := by
  wnf_omega at h

fc_budget 400 in
theorem wnf_omega_multi_hyps (a b : BitVec 64) (ha : a.toNat + 8 < 2 ^ 64)
    (h1 : a + 8#64 ≤ b) (h2 : a ≠ 0#64) (h3 : b.toNat + 8 < 2 ^ 64) :
    1 ≤ a.toNat ∧ a.toNat + 8 ≤ (b + 8#64).toNat - 8 := by
  wnf_omega at h1 h2 ⊢

fc_budget 300 in
theorem wnf_omega_at_all (a b : BitVec 32) (h1 : a = b) (h2 : a.toNat + 1 < 2 ^ 32) :
    (b + 1#32).toNat = a.toNat + 1 := by
  wnf_omega at *

fc_budget 500 in
theorem wnf_omega_cadd_wrap (a b : BitVec 64) (hcarry : a + b < a) :
    2 ^ 64 ≤ a.toNat + b.toNat := by
  wnf_omega at hcarry

/-! ## 2. New `@[wnf]` lemmas and bitwise interval bounds -/

fc_budget 100 in
theorem bv32_xor_1 (lit : BitVec 32) :
    (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by
  wnf_omega

fc_budget 100 in
theorem bv32_or_1 (lit : BitVec 32) :
    (lit ||| 1#32).toNat = lit.toNat ||| 1 := by
  wnf_omega

fc_budget 100 in
theorem bv8_xor_setWidth32 (a b : BitVec 8) :
    ((a ^^^ b).setWidth 32).toNat = a.toNat ^^^ b.toNat := by
  wnf_omega

fc_budget 100 in
theorem bv8_or_setWidth32 (a b : BitVec 8) :
    ((a ||| b).setWidth 32).toNat = a.toNat ||| b.toNat := by
  wnf_omega

fc_budget 250 in
theorem bv64_and_mask_setWidth32 (x : BitVec 64) :
    ((x &&& 255#64).setWidth 32).toNat = x.toNat &&& 255 := by
  wnf_omega

fc_budget 200 in
theorem bv64_and_left_bound (x y : BitVec 64) (hx : x.toNat < 100) :
    (x &&& y).toNat < 100 := by
  wnf at ⊢
  have hle : x.toNat &&& y.toNat ≤ x.toNat := Nat.and_le_left
  omega

fc_budget 120 in
theorem bv32_truncate_setWidth (x : BitVec 32) (hx : x.toNat < 2 ^ 16) :
    (BitVec.truncate 16 x).setWidth 32 = x := by
  wnf_omega

fc_budget 60 in
theorem bv32_truncate_id (x : BitVec 32) :
    (x.truncate 32).toNat = x.toNat := by
  wnf_omega

fc_budget 100 in
theorem uint8_toBitVec_ofNat (b : UInt8) :
    BitVec.ofNat 32 b.toNat = b.toBitVec.setWidth 32 := by
  wnf_omega

fc_budget 60 in
theorem uint8_ofBitVec_toNat (b : UInt8) :
    (UInt8.ofBitVec (BitVec.ofNat 8 b.toNat)).toNat = b.toNat := by
  wnf_omega

/-! ## 3. Representative Vibesat & Kissat `BitVec 32`/`64` wrap goals -/

fc_budget 250 in
theorem vin1_bv64_add_eq {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  wnf_omega

fc_budget 350 in
theorem vin1_align4_bounds (n : Nat) (hn : 2 * n + 6 < 2 ^ 64) :
    (BitVec.ofNat 64 n * 2 + 3).toNat = 2 * n + 3 := by
  wnf_omega

fc_budget 500 in
theorem vin1_v19_bounds (v12 memBytes : BitVec 64)
    (hle : v12.toNat + 21 ≤ memBytes.toNat) (hlt : memBytes.toNat + 7 < 2 ^ 64) :
    (v12 + (memBytes - v12) / 3).toNat = v12.toNat + (memBytes.toNat - v12.toNat) / 3 := by
  wnf_omega

fc_budget 400 in
theorem vin1_clause_room_ok {outOff v19 sz : Nat}
    (ho_lt : outOff + (2 + sz) * 4 < 2 ^ 64)
    (hsz_lt : 2 + sz < 2 ^ 64)
    (hle : ¬ v19 < (outOff + (2 + sz) % 2 ^ 64 * 4) % 2 ^ 64) :
    outOff + (2 + sz) * 4 ≤ v19 := by
  wnf_omega at hle ⊢

fc_budget 450 in
theorem vin1_finish_ret_ok {memBytes v559 v667 : BitVec 64}
    (hlo : 16384 ≤ v559.toNat) (hge : 64 ≤ v667.toNat)
    (hsum : v559.toNat + v667.toNat ≤ memBytes.toNat) (hlt32 : memBytes.toNat < 2 ^ 32) :
    16384 ≤ (BitVec.setWidth 32 v559).toNat ∧ 64 ≤ (BitVec.setWidth 32 v667).toNat ∧
    (BitVec.setWidth 32 v559).toNat + (BitVec.setWidth 32 v667).toNat ≤ memBytes.toNat := by
  wnf_omega

fc_budget 400 in
theorem vin1_j7_out_eq (outOff : Nat) (a : BitVec 32)
    (h : outOff + (2 + a.toNat) * 4 < 2 ^ 64) :
    BitVec.ofNat 64 outOff + (2 + BitVec.setWidth 64 a) * 4 =
    BitVec.ofNat 64 (outOff + (2 + a.toNat) * 4) := by
  wnf_omega

fc_budget 500 in
theorem vin1_lit32_vals_lt {lit : BitVec 32} {cv mv vlen : Nat}
    (hvals : vlen = 2 * mv) (hcm : cv ≤ mv) (hcv : 2 * cv < 2 ^ 64)
    (hlt : ¬ cv % 2 ^ 64 * BitVec.toNat (2 : BitVec 64) % 2 ^ 64 ≤ lit.toNat) :
    (BitVec.setWidth 64 lit).toNat < vlen := by
  wnf_omega at hlt ⊢

fc_budget 300 in
theorem vin1_finish_sub_div (memBytes v559 : BitVec 64)
    (h : v559.toNat ≤ memBytes.toNat) :
    (2 ^ 64 - v559.toNat + memBytes.toNat) % 2 ^ 64 / 4 =
      (memBytes.toNat - v559.toNat) / 4 ∧
    (memBytes - v559) >>> (2 : Nat) =
      BitVec.ofNat 64 ((memBytes.toNat - v559.toNat) / 4) := by
  wnf_omega

fc_budget 600 in
theorem vin1_finish_jm_hi {memBytes v559 : Nat}
    (hsub_div : (2 ^ 64 - v559 + memBytes) % 2 ^ 64 / 4 = (memBytes - v559) / 4)
    (hc : (4194304 : BitVec 64).toNat < (2 ^ 64 - v559 + memBytes) % 2 ^ 64 / 4) :
    4194304 ≤ (memBytes - v559) / 4 := by
  wnf_omega at hsub_div hc ⊢

fc_budget 650 in
theorem wp2_offT (baseOff b wmemLen : Nat) (t32 : BitVec 32)
    (hRec64 : baseOff + 32 * b + 12 + 4 * t32.toNat + 4 ≤ wmemLen)
    (hw64 : wmemLen < 2 ^ 32) :
    (BitVec.ofNat 64 (baseOff + 32 * b) + 12 + BitVec.setWidth 64 t32 * 4).toNat =
      baseOff + 32 * b + 12 + 4 * t32.toNat := by
  wnf_omega

fc_budget 300 in
theorem wp2_lit_div2 (lit32 : BitVec 32) (cv : Nat)
    (h : ¬ cv ≤ ((lit32 >>> 1#32).setWidth 64).toNat) :
    lit32.toNat < 2 * cv := by
  wnf_omega at h ⊢

fc_budget 350 in
theorem search_hmemBase_eq (base memBase : BitVec 64) (hle : base ≤ memBase) :
    base + BitVec.ofNat 64 (memBase - base).toNat = memBase := by
  wnf_omega at hle ⊢

fc_budget 850 in
theorem search_double_sub (avail' : BitVec 64) (fb nc : Nat)
    (hle2304 : (2304 : BitVec 64) ≤ avail')
    (hge_fb : BitVec.ofNat 64 fb ≤ avail' - 2304#64)
    (hge_cl : BitVec.ofNat 64 nc * 40 + 136 ≤ avail' - 2304#64 - BitVec.ofNat 64 fb)
    (hnc : nc * 40 + 136 < 2 ^ 64) (hfb : fb < 2 ^ 64) :
    nc * 40 + 136 ≤ (avail'.toNat - 2304) - fb := by
  wnf_omega at hle2304 hge_fb hge_cl

fc_budget 600 in
theorem wp5_sIdx (sIdx nSrcs_s : Nat) (sc : BitVec 32)
    (h1 : sc.toNat + 12 + 4 * nSrcs_s + 4 * sIdx < 2 ^ 32) :
    (sc.setWidth 64 + 12#64 + BitVec.ofNat 64 nSrcs_s * 4#64 +
      BitVec.ofNat 64 sIdx * 4#64).toNat =
      sc.toNat + 12 + 4 * nSrcs_s + 4 * sIdx := by
  wnf_omega

fc_budget 100 in
theorem wp5_ult_le (si nSrcs : Nat) (hsi : si < 2 ^ 32) (hn : nSrcs < 2 ^ 32)
    (hc : (BitVec.ofNat 32 si).ult (BitVec.ofNat 32 nSrcs) = true) :
    si < nSrcs := by
  wnf_omega at hc

fc_budget 250 in
theorem kissat_li_shl1_add1 (li : BitVec 64) (mx : Nat)
    (h : li.toNat < 2 * mx) (hmx : 2 * mx < 2 ^ 63) :
    (li <<< (1 : Nat) + 1#64).toNat = 2 * li.toNat + 1 := by
  wnf_omega

/-! ## 4. FrameCalc `sym =>` + `ftactic => wnf_omega` integration -/

def bump_store_expr (p : BitVec 64) (v : BitVec 32) : LeanQbe.T.Expr Val Cont [i32] :=
  .store (t := i32) (.var v) (.var (p + 4#64)) <|
  .ret (.var (v + 1#32), ())

fc_budget 800 in
theorem sym_ftactic_wnf_omega (Γ : Env) (X : XPost) (p : BitVec 64) (v : BitVec 32)
    (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = 8) (hv : v.toNat + 1 < 2 ^ 32)
    (hm : (bytes p bs ⋆ R) m) :
    wp Γ (fun (r : Tup Val [i32]) m' =>
      r.1.toNat = v.toNat + 1 ∧ ∃ bs', (bytes p bs' ⋆ R) m' ∧ bs'.length = 8)
      X (bump_store_expr p v) m := by
  sym =>
  ftactic => unfold bump_store_expr
  fsteps
  ftactic =>
    rename_i pk _ _ _
    refine ⟨?_, pk, ?_, ?_⟩
  · ftactic => wnf_omega
  · framecalc
  · ftactic => omega

/-! ## 5. Axiom check (`<= std3`) -/

open Lean in
#eval show CoreM Unit from do
  let std3 : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let thms : List Name := [
    ``wnf_omega_multi_hyps, ``bv8_xor_setWidth32,
    ``vin1_finish_sub_div, ``search_double_sub, ``sym_ftactic_wnf_omega]
  for thm in thms do
    let axs ← collectAxioms thm
    for ax in axs do
      unless ax ∈ std3 do
        throwError "disallowed axiom {ax} in {thm}"

end FCWnfOmegaTest
