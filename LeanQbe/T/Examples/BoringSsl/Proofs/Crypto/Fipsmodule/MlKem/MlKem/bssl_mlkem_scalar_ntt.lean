/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `bssl_mlkem_scalar_ntt`

Proves exact FIPS 203 Algorithm 9 (`NTT`) equivalence across all 7 Cooley-Tukey lazy butterfly
layers + final Barrett reduction, AND proves `bssl_mlkem_scalar_ntt_ct` (`Func.IsCTRo`) showing
the leakage trace depends solely on `sPtr` and is 100% independent of all 256 secret coefficients.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem nttLayer_modEq_congr {a b : Poly} (step off : Nat) (h : polyModEq a b) :
    nttLayer a step off = nttLayer b step off := by
  unfold nttLayer
  apply List.ext_getElem
  · simp
  · intro idx h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hp : idx % (2 * off) < off
    · simp only [hp, ↓reduceIte]
      by_cases hio : idx + off < mlkemN
      · rw [Nat.add_mod, Nat.mul_mod, h.2.2 idx h1, h.2.2 (idx + off) hio, ← Nat.mul_mod,
          ← Nat.add_mod]
      · have ha0 : a.getD (idx + off) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.1]; omega)]; rfl
        have hb0 : b.getD (idx + off) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.2.1]; omega)]; rfl
        rw [ha0, hb0, Nat.mul_zero, Nat.add_zero, Nat.add_zero, h.2.2 idx h1]
    · simp only [hp, ↓reduceIte]
      have hio : idx - off < mlkemN := by omega
      have hsub : ∀ (x y : Nat), y < mlkemQ → (x + mlkemQ - y) % mlkemQ =
          (x % mlkemQ + mlkemQ - y) % mlkemQ := fun x y hy => by
        have hx := Nat.div_add_mod x mlkemQ
        have h1 : x + mlkemQ - y = mlkemQ * (x / mlkemQ) + (x % mlkemQ + mlkemQ - y) := by omega
        rw [h1, Nat.mul_add_mod]
      have hr : (nttRoot (step + idx / (2 * off)) * a.getD idx 0) % mlkemQ =
          (nttRoot (step + idx / (2 * off)) * b.getD idx 0) % mlkemQ := by
        rw [Nat.mul_mod, h.2.2 idx h1, ← Nat.mul_mod]
      have hlt : (nttRoot (step + idx / (2 * off)) * b.getD idx 0) % mlkemQ < mlkemQ :=
        Nat.mod_lt _ (by decide)
      rw [hr, hsub _ _ hlt, h.2.2 (idx - off) hio, ← hsub _ _ hlt]

private theorem polyModEq_map_mod (f : Poly) (hl : f.length = mlkemN) :
    polyModEq f (f.map (· % mlkemQ)) := by
  refine ⟨hl, by simp [hl], fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hl]; exact hi), Option.map_some, Option.getD_some,
    Nat.mod_mod]

private theorem ntt_lt (f : Poly) : ∀ i < mlkemN, (ntt f).getD i 0 < mlkemQ := by
  intro i hi
  unfold ntt
  dsimp only [List.foldl]
  unfold nttLayer
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  split <;> exact Nat.mod_lt _ (by decide)

private def reducePrefix (cur target : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then target.getD i 0 else cur.getD i 0

private theorem reducePrefix_zero (cur target : Poly) (hl : cur.length = mlkemN) :
    reducePrefix cur target 0 = cur := by
  unfold reducePrefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem reducePrefix_full (cur target : Poly) (hl : target.length = mlkemN) :
    reducePrefix cur target mlkemN = target := by
  unfold reducePrefix; apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem reducePrefix_step (cur target : Poly) (k : Nat) (hk : k < mlkemN) :
    (reducePrefix cur target k).set k (target.getD k 0) = reducePrefix cur target (k + 1) := by
  unfold reducePrefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases heq : i = k
    · subst heq; rw [List.getElem_set_self]; simp [show i < i + 1 by omega]
    · rw [List.getElem_set_ne (Ne.symm heq)]; simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · simp [hlt, show ¬ (i < k + 1) by omega]

/-- WP soundness proof for `bssl_mlkem_scalar_ntt` against `bsslMlkemScalarNttSpec`. -/
public theorem bssl_mlkem_scalar_ntt_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLayer : Γ.Has "mlkem_ntt_layer" (mlkemNttLayerSpec ro))
    (hRed : Γ.Has "mlkem_reduce" mlkemReduceSpec) :
    ∀ xs m Q X, bsslMlkemScalarNttSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_mlkem_scalar_ntt_body xs m Q X := by
  rintro ⟨sPtr, ⟨⟩⟩ m Q X ⟨f, R, hfCan, hro, hd0, hm0, hQ⟩
  unfold Func.wpRoInd bssl_mlkem_scalar_ntt_body
  dsimp only
  -- Step 1..7: 7 Cooley-Tukey lazy butterfly layers
  refine wpRoInd_call_m hLayer ⟨f, mlkemQ, R, by decide, by decide, by decide, by decide, hfCan,
    hro, hd0, hm0, fun f1 m1 hb1 hmEq1 hmem1 hd1 => ?_⟩
  refine wpRoInd_call_m hLayer ⟨f1, mlkemQ + 2 * mlkemQ, R, by decide, by decide, by decide,
    by decide, hb1, hro, hd1, hmem1, fun f2 m2 hb2 hmEq2 hmem2 hd2 => ?_⟩
  refine wpRoInd_call_m hLayer ⟨f2, mlkemQ + 2 * mlkemQ + 2 * mlkemQ, R, by decide, by decide,
    by decide, by decide, hb2, hro, hd2, hmem2, fun f3 m3 hb3 hmEq3 hmem3 hd3 => ?_⟩
  refine wpRoInd_call_m hLayer ⟨f3, mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ, R, by decide,
    by decide, by decide, by decide, hb3, hro, hd3, hmem3, fun f4 m4 hb4 hmEq4 hmem4 hd4 => ?_⟩
  refine wpRoInd_call_m hLayer ⟨f4, mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ,
    R, by decide, by decide, by decide, by decide, hb4, hro, hd4, hmem4,
    fun f5 m5 hb5 hmEq5 hmem5 hd5 => ?_⟩
  refine wpRoInd_call_m hLayer ⟨f5,
    mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ, R, by decide,
    by decide, by decide, by decide, hb5, hro, hd5, hmem5, fun f6 m6 hb6 hmEq6 hmem6 hd6 => ?_⟩
  refine wpRoInd_call_m hLayer ⟨f6,
    mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ + 2 * mlkemQ, R,
    by decide, by decide, by decide, by decide, hb6, hro, hd6, hmem6,
    fun f7 m7 hb7 hmEq7 hmem7 hd7 => ?_⟩
  -- Chain congruence across all 7 layers to `ntt f`
  have hmodNtt : polyModEq f7 (ntt f) := by
    have c1 : polyModEq f1 (nttLayer (f.map (· % mlkemQ)) 1 128) := by
      rw [← nttLayer_modEq_congr 1 128 (polyModEq_map_mod f hfCan.1)]; exact hmEq1
    have c2 : polyModEq f2 (nttLayer (nttLayer (f.map (· % mlkemQ)) 1 128) 2 64) := by
      rw [← nttLayer_modEq_congr 2 64 c1]; exact hmEq2
    have c3 : polyModEq f3
        (nttLayer (nttLayer (nttLayer (f.map (· % mlkemQ)) 1 128) 2 64) 4 32) := by
      rw [← nttLayer_modEq_congr 4 32 c2]; exact hmEq3
    have c4 : polyModEq f4
        (nttLayer (nttLayer (nttLayer (nttLayer (f.map (· % mlkemQ)) 1 128) 2 64) 4 32) 8 16) := by
      rw [← nttLayer_modEq_congr 8 16 c3]; exact hmEq4
    have c5 : polyModEq f5
        (nttLayer (nttLayer (nttLayer (nttLayer (nttLayer (f.map (· % mlkemQ)) 1 128) 2 64)
          4 32) 8 16) 16 8) := by
      rw [← nttLayer_modEq_congr 16 8 c4]; exact hmEq5
    have c6 : polyModEq f6
        (nttLayer (nttLayer (nttLayer (nttLayer (nttLayer (nttLayer (f.map (· % mlkemQ)) 1 128)
          2 64) 4 32) 8 16) 16 8) 32 4) := by
      rw [← nttLayer_modEq_congr 32 4 c5]; exact hmEq6
    have c7 : polyModEq f7
        (nttLayer (nttLayer (nttLayer (nttLayer (nttLayer (nttLayer (nttLayer
          (f.map (· % mlkemQ)) 1 128) 2 64) 4 32) 8 16) 16 8) 32 4) 64 2) := by
      rw [← nttLayer_modEq_congr 64 2 c6]; exact hmEq7
    exact c7
  -- Final loop: reduce all 256 coefficients in-place
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ (ScalarMem sPtr (reducePrefix f7 (ntt f) i.toNat) ⋆ R) ml ∧
    ml.inter ro.mem = ∅
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m7 ⟨Nat.zero_le _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, reducePrefix_zero f7 (ntt f) hb7.1]
      exact hmem7, hd7⟩
  · rcases hI with ⟨hile, hml, hdl⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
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
      have hcurL : (reducePrefix f7 (ntt f) i.toNat).length = 256 := by
        simp [reducePrefix, mlkemN]
      have hgetCur : (reducePrefix f7 (ntt f) i.toNat).getD i.toNat 0 = f7.getD i.toNat 0 := by
        simp [reducePrefix, mlkemN, hiLt256]
      have hld := load_scalar_at ro i.toNat (by rw [hcurL]; exact hiLt256) hml
      rw [hgetCur] at hld
      have hf7B : f7.getD i.toNat 0 < 2 ^ 16 := by
        have := hb7.2 i.toNat hiLt256; have hq : mlkemQ = 3329 := rfl; omega
      have h32 : (BitVec.setWidth 32 (BitVec.ofNat 16 (f7.getD i.toNat 0))).toNat =
          f7.getD i.toNat 0 := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf7B,
          Nat.mod_eq_of_lt (by omega : f7.getD i.toNat 0 < 2 ^ 32)]
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i16, i32, i64])
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2]; exact hld) ?_
      refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i16, i32]
      refine wpRoInd_call_m hRed ?_
      dsimp only [mlkemReduceSpec, vals, Arg.val]; rw [h32]
      have hmodEq : f7.getD i.toNat 0 % mlkemQ = (ntt f).getD i.toNat 0 := by
        rw [hmodNtt.2.2 i.toNat hiLt256, Nat.mod_eq_of_lt (ntt_lt f i.toNat hiLt256)]
      rw [hmodEq]
      obtain ⟨hst, hml'⟩ := store_scalar_at i.toNat ((ntt f).getD i.toNat 0)
        (by rw [hcurL]; exact hiLt256) hml
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2]; exact hst) ?_
      dsimp only [Arg.val]; rw [hm2]
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64])
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      rw [reducePrefix_step f7 (ntt f) i.toNat hiLt256] at hml'
      exact ih (i + 1#64, ()) _ hdec ⟨hi1Le, by rw [hi1Eq]; exact hml',
        storeMem_inter_eq_empty_of_disjoint hdl hst⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, reducePrefix_full f7 (ntt f) hmodNtt.2.1] at hml
      exact hQ ml hml hdl

/-- Public-only leakage trace for `bssl_mlkem_scalar_ntt(s)`. -/
public def mlkemScalarNttLeak (sPtr : BitVec 64) : LeakTrace :=
  List.replicate 7 (.call "mlkem_ntt_layer") ++
  (List.range 256).flatMap (fun i =>
    [.branch true, .load i16 (sPtr + BitVec.ofNat 64 (2 * i)),
     .call "mlkem_reduce", .store i16 (sPtr + BitVec.ofNat 64 (2 * i))]) ++
  [.branch false]

/-- `bssl_mlkem_scalar_ntt` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`): trace depends
ONLY on `sPtr`, 100% independent of all 256 secret polynomial coefficients. -/
public theorem bssl_mlkem_scalar_ntt_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace)
    (hLayerCt : ∀ (sPtr step offset : BitVec 64) (f : Poly) (R : Mem 64 → Prop)
      (m : Mem 64) (tr : LeakTrace) (Q : PostG LeakTrace []) (X : XPostG LeakTrace),
      f.length = 256 → m.inter ro.mem = ∅ → (ScalarMem sPtr f ⋆ R) m →
      (∀ m' f', f'.length = 256 → (ScalarMem sPtr f' ⋆ R) m' → m'.inter ro.mem = ∅ → Q () m' tr) →
      Γ.call "mlkem_ntt_layer" [i64, i64, i64] [] (sPtr, step, offset, ()) m tr Q X)
    (hRedCt : ∀ (x : BitVec 32) (m : Mem 64) (tr : LeakTrace)
      (Q : PostG LeakTrace [i16]) (X : XPostG LeakTrace),
      Q (BitVec.ofNat 16 (x.toNat % mlkemQ), ()) m tr →
      Γ.call "mlkem_reduce" [i32] [i16] (x, ()) m tr Q X) :
    Func.IsCTRo ro Γ Ψ bssl_mlkem_scalar_ntt_body
      (Pub := BitVec 64) (Sec := Poly × Mem 64)
      (fun pub _ => (pub, ()))
      (fun _ sec => sec.2)
      (fun pub sec =>
        sec.1.length = 256 ∧ sec.2.inter ro.mem = ∅ ∧ ∃ R, (ScalarMem pub sec.1 ⋆ R) sec.2)
      (fun pub => mlkemScalarNttLeak pub) := by
  intro sPtr ⟨f0, m0⟩ tr₀ ⟨hf0L, hd0, ⟨R, hm0⟩⟩
  unfold Func.wpGenRo bssl_mlkem_scalar_ntt_body
  dsimp only
  refine mlkem_ct_call (hLayerCt _ _ _ f0 R m0 _ _ _ hf0L hd0 hm0 fun m1 f1 hf1L hm1 hd1 => ?_)
  refine mlkem_ct_call (hLayerCt _ _ _ f1 R m1 _ _ _ hf1L hd1 hm1 fun m2 f2 hf2L hm2 hd2 => ?_)
  refine mlkem_ct_call (hLayerCt _ _ _ f2 R m2 _ _ _ hf2L hd2 hm2 fun m3 f3 hf3L hm3 hd3 => ?_)
  refine mlkem_ct_call (hLayerCt _ _ _ f3 R m3 _ _ _ hf3L hd3 hm3 fun m4 f4 hf4L hm4 hd4 => ?_)
  refine mlkem_ct_call (hLayerCt _ _ _ f4 R m4 _ _ _ hf4L hd4 hm4 fun m5 f5 hf5L hm5 hd5 => ?_)
  refine mlkem_ct_call (hLayerCt _ _ _ f5 R m5 _ _ _ hf5L hd5 hm5 fun m6 f6 hf6L hm6 hd6 => ?_)
  refine mlkem_ct_call (hLayerCt _ _ _ f6 R m6 _ _ _ hf6L hd6 hm6 fun m7 f7 hf7L hm7 hd7 => ?_)
  let trPref := tr₀ ++ List.replicate 7 (.call "mlkem_ntt_layer")
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i16 (sPtr + BitVec.ofNat 64 (2 * k)),
     .call "mlkem_reduce", .store i16 (sPtr + BitVec.ofNat 64 (2 * k))]
  let Inv : Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun (i, ()) ml tr =>
    i.toNat ≤ 256 ∧ ml.inter ro.mem = ∅ ∧
    (∃ f : Poly, f.length = 256 ∧ (ScalarMem sPtr f ⋆ R) ml) ∧
    tr = trPref ++ (List.range i.toNat).flatMap stepEv
  refine mlkem_ct_loop_inv Inv (fun (i, ()) _ _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml tr hI ih => ?_)
  · dsimp only [wpGenRo, vals, Arg.val]
    refine hJ (0#64, ()) m7 _ ⟨Nat.zero_le _, hd7, ⟨f7, hf7L, hm7⟩, ?_⟩
    simp [trPref, List.append_assoc]
  · rcases hI with ⟨hile, hdl, ⟨f, hfL, hml⟩, rfl⟩
    dsimp only [Blocks.get]
    refine mlkem_ct_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    refine ⟨by decide, mlkem_ct_jnz (fun hlt => ?_) (fun hge => ?_)⟩
    · have hiLt : i.toNat < 256 := bv_ult_true_lt hlt
      have hm2 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have hld := load_scalar_at ro i.toNat (by rw [hfL]; exact hiLt) hml
      repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i16, i32, i64]; refine ⟨by decide, ?_⟩)
      refine mlkem_ct_load (by dsimp only [Arg.val]; rw [hm2]; exact hld) ?_
      dsimp only [Arg.val]; rw [hm2]
      refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i16, i32]
      refine ⟨by decide, mlkem_ct_call (hRedCt _ _ _ _ _ ?_)⟩
      let newV := (BitVec.setWidth 32 (BitVec.ofNat 16 (f.getD i.toNat 0))).toNat % mlkemQ
      obtain ⟨hst, hml'⟩ := store_scalar_at i.toNat newV (by rw [hfL]; exact hiLt) hml
      refine mlkem_ct_store (by (try dsimp only [Arg.val]); (try rw [hm2]); exact hst) ?_
      (try dsimp only [Arg.val]); (try rw [hm2])
      repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      dsimp only [wpGenRo, vals, Arg.val]
      have hi1 := bv64_add_sext1_toNat (bv_ult_true_lt hlt)
      refine ih (i + BitVec.signExtend 64 (1 : BitVec 32), ()) _ _
        (by dsimp only; rw [hi1]; omega)
        ⟨by omega, storeMem_inter_eq_empty_of_disjoint hdl hst,
          ⟨f.set i.toNat newV, by rw [List.length_set, hfL], hml'⟩, ?_⟩
      dsimp only [Arg.val] at hlt
      rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hlt]
      simp only [stepEv, List.append_assoc, List.cons_append, List.nil_append]
    · have hiEq : i.toNat = 256 := by have h := bv_ult_false_le hge; simp at h; omega
      dsimp only [wpGenRo]; dsimp only [Arg.val] at hge; rw [hiEq, hge]
      simp [mlkemScalarNttLeak, trPref, stepEv, List.append_assoc]

#assert_std3 bssl_mlkem_scalar_ntt_wp
#assert_std3 bssl_mlkem_scalar_ntt_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
