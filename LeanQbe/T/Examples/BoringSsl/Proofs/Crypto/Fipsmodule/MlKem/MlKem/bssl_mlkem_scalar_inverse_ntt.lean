/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.StackHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `bssl_mlkem_scalar_inverse_ntt`

Proves exact FIPS 203 Algorithm 10 (`NTT⁻¹`) equivalence across the stack-allocated `u32 c[256]`
buffer, 7 Gentleman-Sande layers, final `3303` (`128⁻¹ mod 3329`) scaling & Barrett reduction, and
1024-byte stack scrub against `bsslMlkemScalarInverseNttSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem invNttLayer_modEq_congr {a b : Poly} (step off : Nat) (h : polyModEq a b) :
    invNttLayer a step off = invNttLayer b step off := by
  unfold invNttLayer
  apply List.ext_getElem
  · simp
  · intro idx h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hp : idx % (2 * off) < off
    · simp only [hp, ↓reduceIte]
      by_cases hio : idx + off < mlkemN
      · rw [Nat.add_mod, h.2.2 idx h1, h.2.2 (idx + off) hio, ← Nat.add_mod]
      · have ha0 : a.getD (idx + off) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.1]; omega)]; rfl
        have hb0 : b.getD (idx + off) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.2.1]; omega)]; rfl
        rw [ha0, hb0, Nat.add_zero, Nat.add_zero, h.2.2 idx h1]
    · simp only [hp, ↓reduceIte]
      have hio : idx - off < mlkemN := by omega
      have hsub : ∀ (x y : Nat), y < mlkemQ → (x + mlkemQ - y) % mlkemQ =
          (x % mlkemQ + mlkemQ - y) % mlkemQ := fun x y hy => by
        have hx := Nat.div_add_mod x mlkemQ
        have h1 : x + mlkemQ - y = mlkemQ * (x / mlkemQ) + (x % mlkemQ + mlkemQ - y) := by omega
        rw [h1, Nat.mul_add_mod]
      have hlt : b.getD idx 0 % mlkemQ < mlkemQ := Nat.mod_lt _ (by decide)
      rw [h.2.2 idx h1, hsub _ _ hlt, h.2.2 (idx - off) hio, ← hsub _ _ hlt]

private theorem polyModEq_map_mod (f : Poly) (hl : f.length = mlkemN) :
    polyModEq f (f.map (· % mlkemQ)) := by
  refine ⟨hl, by simp [hl], fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hl]; exact hi), Option.map_some, Option.getD_some, Nat.mod_mod]

private def copyPrefix (init src : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then src.getD i 0 else init.getD i 0

private theorem copyPrefix_zero (init src : Poly) (hl : init.length = mlkemN) :
    copyPrefix init src 0 = init := by
  unfold copyPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem copyPrefix_full (init src : Poly) (hl : src.length = mlkemN) :
    copyPrefix init src mlkemN = src := by
  unfold copyPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem copyPrefix_step (init src : Poly) (k : Nat) (hk : k < mlkemN) :
    (copyPrefix init src k).set k (src.getD k 0) = copyPrefix init src (k + 1) := by
  unfold copyPrefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases heq : i = k
    · subst heq; rw [List.getElem_set_self]; simp [show i < i + 1 by omega]
    · rw [List.getElem_set_ne (Ne.symm heq)]; simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · simp [hlt, show ¬ (i < k + 1) by omega]

private theorem c0_ptr4 (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) * (4 : BitVec 64) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) * (4 : BitVec 64) = 0#64 := by decide
  rw [h, BitVec.add_zero]

/-- WP soundness proof for `bssl_mlkem_scalar_inverse_ntt` against
`bsslMlkemScalarInverseNttSpec`. -/
public theorem bssl_mlkem_scalar_inverse_ntt_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLayer : Γ.Has "mlkem_inv_ntt_layer" (mlkemInvNttLayerSpec ro))
    (hRed : Γ.Has "mlkem_reduce" mlkemReduceSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslMlkemScalarInverseNttSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_mlkem_scalar_inverse_ntt_body xs m Q X := by
  rintro ⟨sPtr, ⟨⟩⟩ m Q X ⟨f, R, hfCan, hro, hd0, hm0, hQ⟩
  unfold Func.wpRoInd bssl_mlkem_scalar_inverse_ntt_body
  dsimp only
  have hq : mlkemQ = 3329 := rfl
  have hn : mlkemN = 256 := rfl
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun cPtr bs _ hbsL
    hbsDisj m_all hm_all done hDone => ?_
  obtain ⟨hm_reg0, hd_all⟩ := stackalloc_region_disj hbsL hd0 hbsDisj hm_all
  -- Zero-init loop over 1024-byte stack buffer c[256]
  refine wpRoInd_zero_mem_loop 1024 (by decide) hm_reg0 hd_all fun m0 hm_reg hd_m0 => ?_
  have hm0_sep : (region cPtr 1024 ⋆ (ScalarMem sPtr f ⋆ R)) m0 := by
    rw [sep_iff] at hm_reg ⊢
    obtain ⟨mc, mm, rfl, hdj, hrc, rfl⟩ := hm_reg
    exact ⟨mc, m, rfl, hdj, hrc, hm0⟩
  obtain ⟨cInitWs, hm_a32'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array32 256 cPtr (by decide) _ h) hm0_sep)
  obtain ⟨hcInitL, hm_a32⟩ := sep_pure_l.mp hm_a32'
  let cInit : Poly := cInitWs.map BitVec.toNat
  have hcInitPolyL : cInit.length = mlkemN := by simp [cInit, hcInitL, mlkemN]
  have hcInitEq : polyToBv32 cInit = cInitWs := by
    dsimp only [polyToBv32, cInit]; rw [List.map_map]
    have hid : (BitVec.ofNat 32 ∘ BitVec.toNat) = id := funext fun v => by simp
    rw [hid, List.map_id]
  rw [← hcInitEq] at hm_a32
  -- Loop 1: copy c[i] = static_cast<u32>(s->c[i])
  let Inv1 : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ ml.inter ro.mem = ∅ ∧
    (array (t := i32) cPtr (polyToBv32 (copyPrefix cInit f i.toNat)) ⋆ ScalarMem sPtr f ⋆ R) ml
  refine wpRoInd_loop_inv Inv1 (fun (i, ()) _ => 256 - i.toNat) (fun J1 hJ1 => ?_)
    (fun J1 (i, ()) ml hI1 ih1 => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ1 (0#64, ()) m0 ⟨Nat.zero_le _, hd_m0, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, copyPrefix_zero cInit f hcInitPolyL]
      fperm hm_a32⟩
  · rcases hI1 with ⟨hile, hdl, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : i < 256#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hiLt256 : i.toNat < 256 := hiLt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt256]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hm2 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have hm4 : i * (4 : BitVec 64) = BitVec.ofNat 64 (4 * i.toNat) := by
        have h4n : (4 : BitVec 64).toNat = 4 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h4n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 4 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 4 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have hld := load_scalar_at ro i.toNat (by rw [hfCan.1]; exact hiLt256) (by fperm hml)
      have hfiLt := hfCan.2 i.toNat hiLt256
      have hzw : BitVec.setWidth 32 (BitVec.ofNat 16 (f.getD i.toNat 0)) =
          BitVec.ofNat 32 (f.getD i.toNat 0) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : f.getD i.toNat 0 < 2 ^ 16)]
      have hcurBvL : (polyToBv32 (copyPrefix cInit f i.toNat)).length = 256 := by
        simp [polyToBv32, copyPrefix, mlkemN]
      obtain ⟨hst, hml'⟩ := store_array32_at (xs := polyToBv32 (copyPrefix cInit f i.toNat))
        i.toNat (BitVec.ofNat 32 (f.getD i.toNat 0)) (by rw [hcurBvL]; exact hiLt256)
        (R := ScalarMem sPtr f ⋆ R) (by fperm hml)
      have hsetEq : (polyToBv32 (copyPrefix cInit f i.toNat)).set i.toNat
          (BitVec.ofNat 32 (f.getD i.toNat 0)) =
          polyToBv32 (copyPrefix cInit f (i.toNat + 1)) := by
        rw [← copyPrefix_step cInit f i.toNat hiLt256]; simp [polyToBv32, List.map_set]
      rw [hsetEq] at hml'
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2]; exact hld) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm4]; exact hst) ?_
      dsimp only [Arg.val]; rw [hm4, hzw]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      exact ih1 (i + 1#64, ()) _ hdec ⟨hi1Le, storeMem_inter_eq_empty_of_disjoint hdl hst,
        by rw [hi1Eq]; fperm hml'⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, copyPrefix_full cInit f hfCan.1] at hml
      -- Step 2: 7 Gentleman-Sande inverse NTT layers
      have hstepLayer : ∀ {bound : Nat} {g : Poly} {mg : Mem 64} {step off : BitVec 64}
          {Q' : Post []} {X' : XPost} {k : Tup Val [] → Expr Val Cont []},
          0 < off.toNat → step.toNat ≤ 64 → step.toNat * (2 * off.toNat) = mlkemN →
          mlkemQ ≤ bound → bound ≤ 64 * mlkemQ → polyBound bound g →
          (array (t := i32) cPtr (polyToBv32 g) ⋆ ScalarMem sPtr f ⋆ R) mg →
          mg.inter ro.mem = ∅ →
          (∀ g' mg', polyBound (2 * bound) g' →
            polyModEq g' (invNttLayer g step.toNat off.toNat) →
            (array (t := i32) cPtr (polyToBv32 g') ⋆ ScalarMem sPtr f ⋆ R) mg' →
            mg'.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q' X' (k ()) mg') →
          wpRoInd ro Γ Ψ Q' X'
            (.let_ { sig := [i32], code := .sext 32 64, args :=
              (.imm (0 : BitVec 32), ()) } fun p1 =>
              .let_ { sig := [i64, i64], code := .mul i64, args :=
                (.var p1.1, .imm (4 : BitVec 64), ()) } fun p2 =>
              .let_ { sig := [i64, i64], code := .add i64, args :=
                (.var cPtr, .var p2.1, ()) } fun p3 =>
              .call (as := [i64, i64, i64]) "mlkem_inv_ntt_layer"
                (Arg.var p3.1, Arg.imm step, Arg.imm off, ()) k) mg := by
        intro bound g mg step off Q' X' k hoff hs hpr hql hbu hgb hmg hdg hk
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        refine wpRoInd_call_m hLayer ⟨g, bound, ScalarMem sPtr f ⋆ R, hoff, hs, hpr, hql, hbu, hgb,
          hro, hdg, by dsimp only [Arg.val]; rw [c0_ptr4]; fperm hmg,
          fun g' mg' hb' hmEq' hmg' hdg' => ?_⟩
        dsimp only [Arg.val] at hmg'; rw [c0_ptr4] at hmg'
        exact hk g' mg' hb' hmEq' (by fperm hmg') hdg'
      refine hstepLayer (by decide) (by decide) (by decide) (by decide) (by decide) hfCan hml hdl
        fun f1 m1 hb1 heq1 hm1 hd1 => ?_
      refine hstepLayer (by decide) (by decide) (by decide) (by decide) (by decide) hb1 hm1 hd1
        fun f2 m2 hb2 heq2 hm2 hd2 => ?_
      refine hstepLayer (by decide) (by decide) (by decide) (by decide) (by decide) hb2 hm2 hd2
        fun f3 m3 hb3 heq3 hm3 hd3 => ?_
      refine hstepLayer (by decide) (by decide) (by decide) (by decide) (by decide) hb3 hm3 hd3
        fun f4 m4 hb4 heq4 hm4 hd4 => ?_
      refine hstepLayer (by decide) (by decide) (by decide) (by decide) (by decide) hb4 hm4 hd4
        fun f5 m5 hb5 heq5 hm5 hd5 => ?_
      refine hstepLayer (by decide) (by decide) (by decide) (by decide) (by decide) hb5 hm5 hd5
        fun f6 m6 hb6 heq6 hm6 hd6 => ?_
      refine hstepLayer (by decide) (by decide) (by decide) (by decide) (by decide) hb6 hm6 hd6
        fun f7 m7 hb7 heq7 hm7 hd7 => ?_
      -- Chain congruence across all 7 layers to raw inverse NTT
      let rawInv := invNttLayer (invNttLayer (invNttLayer (invNttLayer (invNttLayer (invNttLayer
        (invNttLayer (f.map (· % mlkemQ)) 64 2) 32 4) 16 8) 8 16) 4 32) 2 64) 1 128
      have hmodRaw : polyModEq f7 rawInv := by
        have c1 : polyModEq f1 (invNttLayer (f.map (· % mlkemQ)) 64 2) := by
          rw [← invNttLayer_modEq_congr 64 2 (polyModEq_map_mod f hfCan.1)]; exact heq1
        have c2 : polyModEq f2 (invNttLayer (invNttLayer (f.map (· % mlkemQ)) 64 2) 32 4) := by
          rw [← invNttLayer_modEq_congr 32 4 c1]; exact heq2
        have c3 : polyModEq f3 (invNttLayer (invNttLayer (invNttLayer (f.map (· % mlkemQ)) 64 2)
            32 4) 16 8) := by rw [← invNttLayer_modEq_congr 16 8 c2]; exact heq3
        have c4 : polyModEq f4 (invNttLayer (invNttLayer (invNttLayer (invNttLayer
            (f.map (· % mlkemQ)) 64 2) 32 4) 16 8) 8 16) := by
          rw [← invNttLayer_modEq_congr 8 16 c3]; exact heq4
        have c5 : polyModEq f5 (invNttLayer (invNttLayer (invNttLayer (invNttLayer (invNttLayer
            (f.map (· % mlkemQ)) 64 2) 32 4) 16 8) 8 16) 4 32) := by
          rw [← invNttLayer_modEq_congr 4 32 c4]; exact heq5
        have c6 : polyModEq f6 (invNttLayer (invNttLayer (invNttLayer (invNttLayer (invNttLayer
            (invNttLayer (f.map (· % mlkemQ)) 64 2) 32 4) 16 8) 8 16) 4 32) 2 64) := by
          rw [← invNttLayer_modEq_congr 2 64 c5]; exact heq6
        dsimp only [rawInv]; rw [← invNttLayer_modEq_congr 1 128 c6]; exact heq7
      -- Loop 3: s->c[i] = mlkem_reduce(c[i] * 3303)
      let target := invNtt f
      have htargetL : target.length = mlkemN := (invNtt_canonical f).1
      let Inv2 : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml2 =>
        i.toNat ≤ 256 ∧ ml2.inter ro.mem = ∅ ∧
        (array (t := i32) cPtr (polyToBv32 f7) ⋆
          ScalarMem sPtr (copyPrefix f target i.toNat) ⋆ R) ml2
      refine wpRoInd_loop_inv Inv2 (fun (i, ()) _ => 256 - i.toNat) (fun J2 hJ2 => ?_)
        (fun J2 (i, ()) ml2 hI2 ih2 => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        exact hJ2 (0#64, ()) m7 ⟨Nat.zero_le _, hd7, by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl, copyPrefix_zero f target hfCan.1]
          exact hm7⟩
      · rcases hI2 with ⟨hile2, hdl2, hml2⟩
        dsimp only [Blocks.get]
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        by_cases hlt2 : i < 256#64
        · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt2
          have hiLt256 : i.toNat < 256 := hiLt
          have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt256]
          refine mlkem_wp_jnz (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
          have hm2 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
            have h2n : (2 : BitVec 64).toNat = 2 := rfl
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i.toNat * 2 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]
          have hm4 : i * (4 : BitVec 64) = BitVec.ofNat 64 (4 * i.toNat) := by
            have h4n : (4 : BitVec 64).toNat = 4 := rfl
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, h4n, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i.toNat * 4 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 4 * i.toNat < 2 ^ 64), Nat.mul_comm]
          have hf7BvL : (polyToBv32 f7).length = 256 := by
            rw [polyToBv32, List.length_map, hb7.1]; rfl
          have hld := load_array32_at ro i.toNat (by rw [hf7BvL]; exact hiLt256) (by fperm hml2)
          have hget : (polyToBv32 f7)[i.toNat]'(by rw [hf7BvL]; exact hiLt256) =
              BitVec.ofNat 32 (f7.getD i.toNat 0) := by
            simp only [polyToBv32, List.getElem_map, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hb7.1]; exact hiLt256), Option.getD_some]
          rw [hget] at hld
          have hf7B : f7.getD i.toNat 0 < 128 * 3329 := by
            have := hb7.2 i.toNat hiLt256; omega
          have h3303 : BitVec.setWidth 32 (BitVec.setWidth 16 (3303 : BitVec 32)) =
              (3303 : BitVec 32) := by decide
          have hprod : (BitVec.ofNat 32 (f7.getD i.toNat 0) * (3303 : BitVec 32)).toNat =
              f7.getD i.toNat 0 * mlkemInv128 := by
            have h3303n : (3303 : BitVec 32).toNat = 3303 := rfl
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat, h3303n,
              Nat.mod_eq_of_lt (by omega : f7.getD i.toNat 0 < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : f7.getD i.toNat 0 * 3303 < 2 ^ 32)]; rfl
          have hvalEq : (f7.getD i.toNat 0 * mlkemInv128) % mlkemQ = target.getD i.toNat 0 := by
            have h1 : target.getD i.toNat 0 = (rawInv.getD i.toNat 0 * mlkemInv128) % mlkemQ := by
              have hrl : rawInv.length = mlkemN := hmodRaw.2.1
              dsimp only [rawInv] at hrl ⊢
              simp only [target, invNtt, List.foldl, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by rw [hrl]; exact hiLt256), Option.map_some,
                Option.getD_some]
            rw [h1, Nat.mul_mod, hmodRaw.2.2 i.toNat hiLt256, ← Nat.mul_mod]
          have hcurL : (copyPrefix f target i.toNat).length = 256 := by simp [copyPrefix, mlkemN]
          obtain ⟨hst, hml2'⟩ := store_scalar_at (f := copyPrefix f target i.toNat) i.toNat
            (target.getD i.toNat 0) (by rw [hcurL]; exact hiLt256)
            (R := array (t := i32) cPtr (polyToBv32 f7) ⋆ R) (by fperm hml2)
          rw [copyPrefix_step f target i.toNat hiLt256] at hml2'
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm4]; exact hld) ?_
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
            exact hp) ?_)
          refine wpRoInd_call_m hRed ?_
          dsimp only [mlkemReduceSpec, vals, Arg.val]; rw [h3303, hprod, hvalEq]
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2]; exact hst) ?_
          dsimp only [Arg.val]; rw [hm2]
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hi1_eq]
          exact ih2 (i + 1#64, ()) _ hdec ⟨hi1Le, storeMem_inter_eq_empty_of_disjoint hdl2 hst,
            by rw [hi1Eq]; fperm hml2'⟩
        · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile2 hlt2
          have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
            (fun _ => ?_)
          rw [hiEq, show (256 : Nat) = mlkemN from rfl, copyPrefix_full f target htargetL] at hml2
          -- Step 4: bssl_memzero_u8(&c[0], 1024) + reclaim 1024-byte stack frame
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          have hf7BvL : (polyToBv32 f7).length = 256 := by
            rw [polyToBv32, List.length_map, hb7.1]; rfl
          have hm_reg2 : (region cPtr 1024 ⋆ (ScalarMem sPtr target ⋆ R)) ml2 :=
            sep_mono (fun _ (h : array (t := i32) cPtr (polyToBv32 f7) _) => by
              have hr := array32_to_region (by rw [hf7BvL]; decide) h; rwa [hf7BvL] at hr)
              (by fperm hml2)
          have hsp2 := sep_inter_empty_split hm_reg2 hdl2
          refine wpRoInd_call_m hZero ⟨fun mf => (ScalarMem sPtr target ⋆ R) mf ∧
            mf.inter ro.mem = ∅,
            by dsimp only [Arg.val]; rw [c0_ptr4]; exact sep_mono (fun _ h => h.1) hsp2,
            fun m8 hm8 => ?_⟩
          dsimp only [Arg.val] at hm8; rw [c0_ptr4] at hm8
          obtain ⟨hm8_plain, hd8⟩ := region_to_At_preserve_inter hm_reg2 hdl2
            (by rw [List.length_replicate]; rfl :
              (List.replicate (1024 : BitVec 64).toNat (0 : UInt8)).length = 1024) hm8
          have hm8_rec : (region cPtr 1024 ⋆ (ScalarMem sPtr target ⋆ R)) m8 :=
            sep_mono (fun _
                (h : Eq ((List.replicate (1024 : BitVec 64).toNat (0 : UInt8)).At cPtr) _) =>
              ⟨List.replicate 1024 0, List.length_replicate, h.symm⟩) hm8_plain
          have hsp8 := sep_inter_empty_split hm8_rec hd8
          rw [sep_iff] at hsp8
          obtain ⟨m_c, m_out, rfl, hdj, ⟨hregC, _⟩, ⟨houtM, hd_out⟩⟩ := hsp8
          have hrec_sw : (region cPtr 1024 ⋆ Eq m_out) (m_c.union m_out) :=
            sep_iff.mpr ⟨m_c, m_out, rfl, hdj, hregC, rfl⟩
          dsimp only [wpRoInd, vals, Arg.val]
          exact hDone () (m_c.union m_out) ⟨m_out, by fperm hrec_sw, hQ m_out houtM hd_out⟩

#assert_std3 bssl_mlkem_scalar_inverse_ntt_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
