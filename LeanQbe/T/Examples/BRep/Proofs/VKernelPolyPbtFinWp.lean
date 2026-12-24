/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyWfWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyFrameKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 `PolyBoolTotal` Top-Level Polys-to-Shell WP Proof (`48`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proof for:
* `48`: `brep_vk_pbt_polys_to_shell_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Stepping, Framing, & Buffer Unpack/Pack Helpers -/

private theorem pf_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem pf_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem pf_sub_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem pf_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem pf_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem pf_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem pf_udiv_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b ≠ 0#64) (h : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var a, Arg.var b, ())) k) m := ⟨hb, h⟩

private theorem pf_wp_call_dec {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {limPtr limLen numPtr outPtr : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hDec : Γ.Has "brep_vk_decode_pbt_num" brepVkDecodePbtNumSpec)
    (hPost : brepVkDecodePbtNumSpec (limPtr, limLen, numPtr, outPtr, ()) m
      (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vk_decode_pbt_num"
      (Arg.var limPtr, Arg.var limLen, Arg.var numPtr, Arg.var outPtr, ()) k) m := by
  apply wp_call_of_spec; apply hDec; exact hPost

private theorem pf_wp_call_gcd {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hGcd : Γ.Has "brep_vk_gcd_u64" brepVkGcdU64Spec)
    (hK : wp Γ Q X (k (BitVec.ofNat 64 (vkPolyGcdNat a.toNat b.toNat), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vk_gcd_u64"
      (Arg.var a, Arg.var b, ()) k) m := by
  apply wp_call_of_spec; apply hGcd; exact hK

private theorem pf_wp_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.imm b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem pf_wp_cmp_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.var b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem pf_mul_stride (base idx : BitVec 64) (s : BitVec 64) :
    base + idx * s = base + BitVec.ofNat 64 (s.toNat * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem pf_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem pf_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem pf_load_arr {R : Mem 64 → Prop} {p : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (i : Nat) (hi : i < ws.length) (hm : (array64 p ws ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws.getD i 0#64) := by
  have h0 := vkPoly_array64_load hm hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem pf_pbtIn_frame {A : Mem 64 → Prop} {mR m : Mem 64} {pinPtr : BitVec 64}
    {nPolys : Nat} (hm : (A ⋆ Eq mR) m) (h : VkPolyPbtInRoAt pinPtr nPolys mR) :
    VkPolyPbtInRoAt pinPtr nPolys m := by
  rcases h with ⟨lP, vP, plP, poP, lLen, nv, npl, h1, h2, h3, h4,
    k0, k1, k2, k3, k4, k5, k6, k7, hL, hV, hPl, hPo⟩
  exact ⟨lP, vP, plP, poP, lLen, nv, npl, h1, h2, h3, h4,
    vkPoly_load_eq hm k0, vkPoly_load_eq hm k1, vkPoly_load_eq hm k2, vkPoly_load_eq hm k3,
    vkPoly_load_eq hm k4, vkPoly_load_eq hm k5, vkPoly_load_eq hm k6, vkPoly_load_eq hm k7,
    fun i hi => let ⟨w, hw⟩ := hL i hi; ⟨w, vkPoly_load_eq hm hw⟩,
    fun i hi => let ⟨w, hw⟩ := hV i hi; ⟨w, vkPoly_load_eq hm hw⟩,
    fun i hi => let ⟨w, hw⟩ := hPl i hi; ⟨w, vkPoly_load_eq hm hw⟩,
    fun i hi => let ⟨w, hw⟩ := hPo i hi; ⟨w, vkPoly_load_eq hm hw⟩⟩

private theorem pf_u64Ro_of_loads {base : BitVec 64} {n : Nat} {m : Mem 64} (hn : n < 2 ^ 58)
    (h : ∀ i, i < n → ∃ w : BitVec 64, loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some w) :
    ∃ xs : List Nat, xs.length = n ∧ VkPolyU64RoArrayAt base xs m := by
  let f : Nat → Nat := fun i =>
    if hi : i < n then (Classical.choose (h i hi)).toNat else 0
  refine ⟨(List.range n).map f, by simp, by simp [hn], fun i hi => ?_⟩
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, f, hi, ↓reduceDIte]
  have hCh := Classical.choose_spec (h i hi)
  refine ⟨(Classical.choose (h i hi)).isLt, ?_⟩
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem pf_pbtNumRo_of_words {base : BitVec 64} {k : Nat} {m : Mem 64}
    (h0 : ∃ w, loadVal m i64 (base + BitVec.ofNat 64 (8 * k)) = some w)
    (h1 : ∃ w, loadVal m i64 (base + BitVec.ofNat 64 (8 * (k + 1))) = some w)
    (h2 : ∃ w, loadVal m i64 (base + BitVec.ofNat 64 (8 * (k + 2))) = some w)
    (h3 : ∃ w, loadVal m i64 (base + BitVec.ofNat 64 (8 * (k + 3))) = some w) :
    ∃ num : PbtNumModel, VkPolyPbtNumRoAt (base + BitVec.ofNat 64 (8 * k)) num m := by
  rcases h0 with ⟨w0, hw0⟩; rcases h1 with ⟨w1, hw1⟩
  rcases h2 with ⟨w2, hw2⟩; rcases h3 with ⟨w3, hw3⟩
  have hAdd : ∀ c : Nat, base + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * c) =
      base + BitVec.ofNat 64 (8 * (k + c)) := fun c => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat⟩, w0.isLt, w1.isLt, w2.isLt, w3.isLt, ?_, ?_,
    ?_, ?_⟩
  · simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hw0
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, hAdd 1]
    simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hw1
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl, hAdd 2]
    simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hw2
  · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl, hAdd 3]
    simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hw3

private theorem pf_pbt_num4_ro {base idx : BitVec 64} {n : Nat} {m : Mem 64}
    (hIdx : idx.toNat < n)
    (hLds : ∀ i, i < 16 * n →
      ∃ w : BitVec 64, loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some w) :
    ∃ n0 n1 n2 n3 : PbtNumModel,
      VkPolyPbtNumRoAt (base + idx * 128) n0 m ∧
      VkPolyPbtNumRoAt (base + idx * 128 + 32) n1 m ∧
      VkPolyPbtNumRoAt (base + idx * 128 + 64) n2 m ∧
      VkPolyPbtNumRoAt (base + idx * 128 + 96) n3 m := by
  have hB0 : base + idx * 128 = base + BitVec.ofNat 64 (8 * (16 * idx.toNat)) := by
    rw [pf_mul_stride]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    show (128 * idx.toNat) % 2 ^ 64 = (8 * (16 * idx.toNat)) % 2 ^ 64; congr 1; omega
  have hB1 : base + idx * 128 + 32 = base + BitVec.ofNat 64 (8 * (16 * idx.toNat + 4)) := by
    rw [hB0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    show (8 * (16 * idx.toNat) % 2 ^ 64 + 32) % 2 ^ 64 = (8 * (16 * idx.toNat + 4)) % 2 ^ 64; omega
  have hB2 : base + idx * 128 + 64 = base + BitVec.ofNat 64 (8 * (16 * idx.toNat + 8)) := by
    rw [hB0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    show (8 * (16 * idx.toNat) % 2 ^ 64 + 64) % 2 ^ 64 = (8 * (16 * idx.toNat + 8)) % 2 ^ 64; omega
  have hB3 : base + idx * 128 + 96 = base + BitVec.ofNat 64 (8 * (16 * idx.toNat + 12)) := by
    rw [hB0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    show (8 * (16 * idx.toNat) % 2 ^ 64 + 96) % 2 ^ 64 = (8 * (16 * idx.toNat + 12)) % 2 ^ 64; omega
  have ⟨n0, hn0⟩ := pf_pbtNumRo_of_words (k := 16 * idx.toNat)
    (hLds (16 * idx.toNat) (by omega)) (hLds (16 * idx.toNat + 1) (by omega))
    (hLds (16 * idx.toNat + 2) (by omega)) (hLds (16 * idx.toNat + 3) (by omega))
  have ⟨n1, hn1⟩ := pf_pbtNumRo_of_words (k := 16 * idx.toNat + 4)
    (hLds (16 * idx.toNat + 4) (by omega)) (hLds (16 * idx.toNat + 5) (by omega))
    (hLds (16 * idx.toNat + 6) (by omega)) (hLds (16 * idx.toNat + 7) (by omega))
  have ⟨n2, hn2⟩ := pf_pbtNumRo_of_words (k := 16 * idx.toNat + 8)
    (hLds (16 * idx.toNat + 8) (by omega)) (hLds (16 * idx.toNat + 9) (by omega))
    (hLds (16 * idx.toNat + 10) (by omega)) (hLds (16 * idx.toNat + 11) (by omega))
  have ⟨n3, hn3⟩ := pf_pbtNumRo_of_words (k := 16 * idx.toNat + 12)
    (hLds (16 * idx.toNat + 12) (by omega)) (hLds (16 * idx.toNat + 13) (by omega))
    (hLds (16 * idx.toNat + 14) (by omega)) (hLds (16 * idx.toNat + 15) (by omega))
  exact ⟨n0, n1, n2, n3, hB0 ▸ hn0, hB1 ▸ hn1, hB2 ▸ hn2, hB3 ▸ hn3⟩

private theorem pf_cand_split_work {workPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ R) m) :
    (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
      VkPolyWordsBuf (workPtr + 112#64) 1 ⋆ VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R) m := by
  obtain ⟨mC, mR, hu, hdj, ⟨ws, hL, hA⟩, hR⟩ := sep_iff.mp hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hL
  simp only [array64_cons, array64_nil, sep_emp] at hA
  have h104 : workPtr + 96#64 + 8 = workPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
  have h112 : workPtr + 96#64 + 8 + 8 = workPtr + 112#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have h120 : workPtr + 96#64 + 8 + 8 + 8 = workPtr + 120#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [h120, h112, h104] at hA
  obtain ⟨m0, m123, hu0, hd0, hc0, h123⟩ := sep_iff.mp hA
  obtain ⟨m1, m23, hu1, hd1, hc1, h23⟩ := sep_iff.mp h123
  obtain ⟨m2, m3, hu2, hd2, hc2, hc3⟩ := sep_iff.mp h23
  have b0 : VkPolyWordsBuf (workPtr + 96#64) 1 m0 :=
    ⟨[w0], rfl, by simp [array64_cons, array64_nil, sep_emp, hc0]⟩
  have b1 : VkPolyWordsBuf (workPtr + 104#64) 1 m1 :=
    ⟨[w1], rfl, by simp [array64_cons, array64_nil, sep_emp, hc1]⟩
  have b2 : VkPolyWordsBuf (workPtr + 112#64) 1 m2 :=
    ⟨[w2], rfl, by simp [array64_cons, array64_nil, sep_emp, hc2]⟩
  have b3 : VkPolyWordsBuf (workPtr + 120#64) 1 m3 :=
    ⟨[w3], rfl, by simp [array64_cons, array64_nil, sep_emp, hc3]⟩
  have hAll := sep_iff.mpr ⟨mC, mR, hu, hdj,
    sep_iff.mpr ⟨m0, m123, hu0, hd0, b0,
      sep_iff.mpr ⟨m1, m23, hu1, hd1, b1, sep_iff.mpr ⟨m2, m3, hu2, hd2, b2, b3⟩⟩⟩, hR⟩
  fperm hAll

private theorem pf_cand_merge_work {workPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
      VkPolyWordsBuf (workPtr + 112#64) 1 ⋆ VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R) m) :
    ∃ w0 w1 w2 w3 : BitVec 64, (array64 (workPtr + 96#64) [w0, w1, w2, w3] ⋆ R) m := by
  have h0 : (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ (VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
      (VkPolyWordsBuf (workPtr + 112#64) 1 ⋆ (VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R)))) m := by
    fperm hm
  obtain ⟨m0, r0, hu0, hd0, ⟨ws0, hl0, ha0⟩, hr0⟩ := sep_iff.mp h0
  obtain ⟨m1, r1, hu1, hd1, ⟨ws1, hl1, ha1⟩, hr1⟩ := sep_iff.mp hr0
  obtain ⟨m2, r2, hu2, hd2, ⟨ws2, hl2, ha2⟩, hr2⟩ := sep_iff.mp hr1
  obtain ⟨m3, mR, hu3, hd3, ⟨ws3, hl3, ha3⟩, hR⟩ := sep_iff.mp hr2
  rcases ws0 with _ | ⟨w0, _ | _⟩ <;> simp at hl0
  rcases ws1 with _ | ⟨w1, _ | _⟩ <;> simp at hl1
  rcases ws2 with _ | ⟨w2, _ | _⟩ <;> simp at hl2
  rcases ws3 with _ | ⟨w3, _ | _⟩ <;> simp at hl3
  simp only [array64_cons, array64_nil, sep_emp] at ha0 ha1 ha2 ha3
  have h104 : workPtr + 96#64 + 8 = workPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
  have h112 : workPtr + 104#64 + 8 = workPtr + 112#64 := by rw [BitVec.add_assoc]; rfl
  have h120 : workPtr + 112#64 + 8 = workPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
  have hAll := sep_iff.mpr ⟨m0, r0, hu0, hd0, ha0,
    sep_iff.mpr ⟨m1, r1, hu1, hd1, ha1,
      sep_iff.mpr ⟨m2, r2, hu2, hd2, ha2, sep_iff.mpr ⟨m3, mR, hu3, hd3, ha3, hR⟩⟩⟩⟩
  refine ⟨w0, w1, w2, w3, ?_⟩
  simp only [array64_cons, array64_nil, sep_emp, h104, h112, h120]; fperm hAll

private theorem pf_cand_to_buf {p : BitVec 64} {w0 w1 w2 w3 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p [w0, w1, w2, w3] ⋆ R) m) :
    (VkPolyWordsBuf p 4 ⋆ R) m :=
  sep_mono (fun _ h => ⟨[w0, w1, w2, w3], rfl, h⟩) hm

private theorem pf_vertRo_of_array64 {vPtr : BitVec 64} {vWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {vi : Nat} (hvi : 4 * vi + 3 < vWs.length)
    (hm : (array64 vPtr vWs ⋆ R) m) :
    VkPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * vi)) (vkPolyDecVert vWs vi) m := by
  have hL : ∀ k, k < 4 →
      loadVal m i64 (vPtr + BitVec.ofNat 64 (32 * vi) + BitVec.ofNat 64 (8 * k)) =
      some (vWs.getD (4 * vi + k) 0#64) := fun k hk => by
    have h0 := vkPoly_array64_load_off hm (stride := 4) (i := vi) (off := k) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact h0
  refine ⟨vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
    vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _, ?_, ?_, ?_, ?_⟩
  · simpa [vkPolyDecVert, BitVec.ofInt_toInt] using hL 0 (by decide)
  · simpa [vkPolyDecVert, BitVec.ofInt_toInt] using hL 1 (by decide)
  · simpa [vkPolyDecVert, BitVec.ofInt_toInt] using hL 2 (by decide)
  · simpa [vkPolyDecVert, BitVec.ofInt_toInt] using hL 3 (by decide)

private theorem pf_cand_vertRo {p : BitVec 64} {w0 w1 w2 w3 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p [w0, w1, w2, w3] ⋆ R) m) :
    VkPolyVertRoAt p ⟨w0.toInt, w1.toInt, w2.toInt, w3.toInt⟩ m := by
  have h := pf_vertRo_of_array64 (vi := 0) (by simp) hm
  simp only [Nat.mul_zero, BitVec.add_zero, vkPolyDecVert, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some] at h
  exact h

private theorem pf_gcd_gt1_ne0 {a b : BitVec 64}
    (hc : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofNat 64 (vkPolyGcdNat a.toNat b.toNat)) 1#64 = true) :
    BitVec.ofNat 64 (vkPolyGcdNat a.toNat b.toNat) ≠ 0#64 := by
  have h1 := vkPoly_ugt_true hc; rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
  intro h0; rw [h0] at h1; exact Nat.not_lt_zero _ h1

private theorem pf_pair_split {hPtr : BitVec 64} {heWs : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 hPtr heWs ⋆ R) m) :
    (array64 hPtr (heWs.take n) ⋆
      (array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n) ⋆ R)) m := by
  have hSp : array64 hPtr heWs =
      (array64 hPtr (heWs.take n) ⋆
       array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n)) := by
    calc array64 hPtr heWs = array64 hPtr (heWs.take n ++ heWs.drop n) := by
          rw [List.take_append_drop]
      _ = _ := array64_append hPtr _ _
  rw [hSp] at hm; fperm hm

private theorem pf_pair_merge {hPtr : BitVec 64} {heWs wsP : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hL : n ≤ heWs.length) (hPL : wsP.length = n)
    (hm : (array64 hPtr wsP ⋆
      (array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n) ⋆ R)) m) :
    (array64 hPtr (wsP ++ heWs.drop n) ⋆ R) m := by
  have hM : (array64 hPtr wsP ⋆
      array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n)) =
      array64 hPtr (wsP ++ heWs.drop n) := by
    rw [List.length_take_of_le hL, ← hPL]; exact (array64_append hPtr wsP _).symm
  have h : ((array64 hPtr wsP ⋆
      array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n)) ⋆ R) m := by
    fperm hm
  rwa [hM] at h

private theorem pf_ob_caps_ro {workPtr outBufsPtr outHdrPtr : BitVec 64}
    {fvCap auxCap : Nat} {caps : VkPolyCaps} {R : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R) m) :
    loadVal m i64 (outBufsPtr + 24#64) = some (BitVec.ofNat 64 caps.sCap) ∧
    loadVal m i64 (outBufsPtr + 40#64) = some (BitVec.ofNat 64 caps.fCap) ∧
    loadVal m i64 (outBufsPtr + 56#64) = some (BitVec.ofNat 64 caps.lCap) ∧
    caps.sCap < 2 ^ 56 ∧ caps.fCap < 2 ^ 56 ∧ caps.lCap < 2 ^ 56 := by
  have h0 : (VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ R)) m := by fperm hm0
  obtain ⟨mO, mWR, hu, hd, ⟨_, vP, sP, fP, lP, hP, hWs, vWs, sWs, fWs, lWs, heWs,
    _, hSC, hFC, hLC, _, _, _, _, _, _, _, _, hmO⟩, hWR⟩ := sep_iff.mp h0
  have hOb : (array64 outBufsPtr
      [ vP, BitVec.ofNat 64 caps.vCap, sP, BitVec.ofNat 64 caps.sCap
      , fP, BitVec.ofNat 64 caps.fCap, lP, BitVec.ofNat 64 caps.lCap
      , hP, BitVec.ofNat 64 caps.heCap ] ⋆
      (array64 outHdrPtr hWs ⋆ array64 vP vWs ⋆ array64 sP sWs ⋆ array64 fP fWs ⋆
       array64 lP lWs ⋆ array64 hP heWs ⋆ VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ R)) m := by
    have h := sep_iff.mpr ⟨mO, mWR, hu, hd, hmO, hWR⟩; fperm h
  exact ⟨vkPoly_load_arr_idx 3 (by simp) hOb, vkPoly_load_arr_idx 5 (by simp) hOb,
    vkPoly_load_arr_idx 7 (by simp) hOb, hSC, hFC, hLC⟩

private theorem pf_fail_init {workPtr outBufsPtr outHdrPtr : BitVec 64}
    {nPolys fvCap auxCap : Nat} {caps : VkPolyCaps} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Cont [i64]} {rc : BitVec 64}
    (hRc : rc = 3#64 ∨ rc = 5#64) (hNz : nPolys = 0 → rc = 3#64)
    (hm0 : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R) m)
    (hQ : ∀ rc sh' m', (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
        VkPolyShellOutAt outBufsPtr outHdrPtr caps sh' ⋆ R) m' →
      (nPolys = 0 → rc = 3#64) → (rc = 1#64 → VkPolyShellWf sh') → Q (rc, ()) m') :
    Q (rc, ()) m := by
  have h0 : (VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ R)) m := by fperm hm0
  obtain ⟨mO, mWR, hu, hd, ⟨sh0, hO⟩, hWR⟩ := sep_iff.mp h0
  have hP : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps sh0 ⋆ R) m := by
    have := sep_iff.mpr ⟨mO, mWR, hu, hd, hO, hWR⟩; fperm this
  exact hQ rc sh0 m
    (by
      rcases hRc with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl)))
    hP hNz (fun h => by rcases hRc with rfl | rfl <;> cases h)

private theorem pf_unpack_post_cv {pinPtr workPtr outBufsPtr outHdrPtr : BitVec 64}
    {nPolys fvCap auxCap : Nat} {caps : VkPolyCaps} {shV : VkPolyShellModel}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hNvCap : shV.hdr.nVerts ≤ caps.vCap)
    (hRoR : ∀ mR, R mR → VkPolyPbtInRoAt pinPtr nPolys mR)
    (hm1 : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps shV ⋆ R) m1) :
    ∃ (fvPtr auxPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64)
      (midWs hWs1 vWs1 sWs1 fWs1 lWs1 heWs1 fvWs1 : List (BitVec 64)) (mStat : Mem 64),
      fvCap < 2 ^ 56 ∧ auxCap < 2 ^ 56 ∧ midWs.length = 8 ∧
      caps.vCap < 2 ^ 56 ∧ caps.sCap < 2 ^ 56 ∧ caps.fCap < 2 ^ 56 ∧
      caps.lCap < 2 ^ 56 ∧ caps.heCap < 2 ^ 56 ∧
      hWs1.length = 8 ∧ vWs1.length = 4 * caps.vCap ∧ sWs1.length = 8 * caps.sCap ∧
      fWs1.length = 4 * caps.fCap ∧ lWs1.length = 4 * caps.lCap ∧
      heWs1.length = 6 * caps.heCap ∧ fvWs1.length = fvCap ∧
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆
       array64 outBufsPtr
         [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
         , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
         , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 outHdrPtr hWs1 ⋆ array64 vPtr vWs1 ⋆ R) mStat ∧
      (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWs1 ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
       array64 sPtr sWs1 ⋆ array64 fPtr fWs1 ⋆ array64 lPtr lWs1 ⋆ array64 hPtr heWs1 ⋆
       Eq mStat) m1 ∧
      loadVal mStat i64 outBufsPtr = some vPtr ∧
      loadVal mStat i64 (outBufsPtr + 8#64) = some (BitVec.ofNat 64 caps.vCap) ∧
      loadVal mStat i64 (outBufsPtr + 16#64) = some sPtr ∧
      loadVal mStat i64 (outBufsPtr + 32#64) = some fPtr ∧
      loadVal mStat i64 (outBufsPtr + 48#64) = some lPtr ∧
      loadVal mStat i64 (outBufsPtr + 64#64) = some hPtr ∧
      loadVal mStat i64 (outBufsPtr + 72#64) = some (BitVec.ofNat 64 caps.heCap) ∧
      loadVal mStat i64 workPtr = some fvPtr ∧
      loadVal mStat i64 (workPtr + 8#64) = some (BitVec.ofNat 64 fvCap) ∧
      loadVal mStat i64 (workPtr + 16#64) = some auxPtr ∧
      loadVal mStat i64 (workPtr + 24#64) = some (BitVec.ofNat 64 auxCap) ∧
      loadVal mStat i64 outHdrPtr = some (BitVec.ofNat 64 shV.hdr.nVerts) ∧
      VkPolyPbtInRoAt pinPtr nPolys mStat ∧
      (∀ vi, vi < shV.hdr.nVerts →
        VkPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * vi)) (vkPolyDecVert vWs1 vi) mStat) := by
  have hm1S : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      (VkPolyShellOutAt outBufsPtr outHdrPtr caps shV ⋆ R)) m1 := by fperm hm1
  obtain ⟨mW, mOR, hu1, hd1, ⟨fvPtr, auxPtr, tmpWs, hFv56, hAux56, hTL, hmW⟩, hOR⟩ :=
    sep_iff.mp hm1S
  obtain ⟨mO, mR, hu2, hd2, ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs1, vWs1, sWs1, fWs1, lWs1, heWs1,
    hVC, hSC, hFC, hLC, hHC, hhL1, hvL1, hsL1, hfL1, hlL1, hheL1, hShEq, hmO⟩, hR⟩ := sep_iff.mp hOR
  have h1 : array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ++
      tmpWs) = (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
        array64 (workPtr + 32#64) tmpWs) := array64_append workPtr _ _
  have h2 : array64 (workPtr + 32#64) tmpWs =
      (array64 (workPtr + 32#64) (tmpWs.take 8) ⋆ array64 (workPtr + 96#64) (tmpWs.drop 8)) := by
    have hEq := array64_append (workPtr + 32#64) (tmpWs.take 8) (tmpWs.drop 8)
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at hEq
    have h96 : workPtr + 32#64 + BitVec.ofNat 64 (8 * 8) = workPtr + 96#64 := by
      rw [BitVec.add_assoc]; rfl
    rwa [h96] at hEq
  rw [h1, h2] at hmW
  have hWSp : (VkPolyWordsBuf fvPtr fvCap ⋆ (array64 (workPtr + 96#64) (tmpWs.drop 8) ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) (tmpWs.take 8) ⋆ VkPolyWordsBuf auxPtr auxCap))) mW := by fperm hmW
  obtain ⟨mFv, mW2, huFv, hdFv, ⟨fvWs1, hFvL1, hFvA1⟩, hW2⟩ := sep_iff.mp hWSp
  obtain ⟨mC, mW3, huC, hdC, hCA, hW3⟩ := sep_iff.mp hW2
  have hCB : VkPolyWordsBuf (workPtr + 96#64) 4 mC := ⟨tmpWs.drop 8, by simp [hTL], hCA⟩
  let ob := array64 outBufsPtr
    [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
    , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
    , hPtr, BitVec.ofNat 64 caps.heCap ]
  let wHdr := array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap]
  let rStat := wHdr ⋆ array64 (workPtr + 32#64) (tmpWs.take 8) ⋆ ob ⋆ array64 outHdrPtr hWs1 ⋆
    array64 vPtr vWs1 ⋆ R
  obtain ⟨mDyn, mStat, huSt, hdSt, hmDyn, hStat⟩ := sep_iff.mp (by
    have hAll := sep_iff.mpr ⟨mW, mOR, hu1, hd1,
      sep_iff.mpr ⟨mFv, mW2, huFv, hdFv, hFvA1, sep_iff.mpr ⟨mC, mW3, huC, hdC, hCB, hW3⟩⟩,
      sep_iff.mpr ⟨mO, mR, hu2, hd2, hmO, hR⟩⟩
    fperm hAll : ((VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWs1 ⋆
      VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWs1 ⋆ array64 fPtr fWs1 ⋆
      array64 lPtr lWs1 ⋆ array64 hPtr heWs1) ⋆ rStat) m1)
  have hmSt : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWs1 ⋆
      VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWs1 ⋆ array64 fPtr fWs1 ⋆
      array64 lPtr lWs1 ⋆ array64 hPtr heWs1 ⋆ Eq mStat) m1 := by
    have h := sep_iff.mpr ⟨mDyn, mStat, huSt, hdSt, hmDyn, rfl⟩; fperm h
  have hStatOb : (ob ⋆ (wHdr ⋆ array64 (workPtr + 32#64) (tmpWs.take 8) ⋆
      array64 outHdrPtr hWs1 ⋆ array64 vPtr vWs1 ⋆ R)) mStat := by fperm hStat
  have hStatW : (wHdr ⋆ (array64 (workPtr + 32#64) (tmpWs.take 8) ⋆ ob ⋆
      array64 outHdrPtr hWs1 ⋆ array64 vPtr vWs1 ⋆ R)) mStat := by fperm hStat
  have hStatH : (array64 outHdrPtr hWs1 ⋆ (wHdr ⋆ array64 (workPtr + 32#64) (tmpWs.take 8) ⋆ ob ⋆
      array64 vPtr vWs1 ⋆ R)) mStat := by fperm hStat
  have hStatV : (array64 vPtr vWs1 ⋆ (wHdr ⋆ array64 (workPtr + 32#64) (tmpWs.take 8) ⋆ ob ⋆
      array64 outHdrPtr hWs1 ⋆ R)) mStat := by fperm hStat
  have lnvH : loadVal mStat i64 outHdrPtr = some (BitVec.ofNat 64 shV.hdr.nVerts) := by
    have h0 : hWs1[0]'(by omega) = BitVec.ofNat 64 shV.hdr.nVerts := by
      have : shV.hdr.nVerts = (hWs1.getD 0 0#64).toNat := by rw [hShEq]; rfl
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← h0]; exact vkPoly_load_arr_base (by omega) hStatH
  have hPinStat : VkPolyPbtInRoAt pinPtr nPolys mStat := by
    have hR' : ((wHdr ⋆ array64 (workPtr + 32#64) (tmpWs.take 8) ⋆ ob ⋆
        array64 outHdrPtr hWs1 ⋆ array64 vPtr vWs1) ⋆ R) mStat := by fperm hStat
    obtain ⟨ma, mb, hua, hda, _, hmb⟩ := sep_iff.mp hR'
    exact pf_pbtIn_frame (sep_iff.mpr ⟨ma, mb, hua, hda, rfl, rfl⟩) (hRoR mb hmb)
  exact ⟨fvPtr, auxPtr, vPtr, sPtr, fPtr, lPtr, hPtr, tmpWs.take 8, hWs1, vWs1, sWs1, fWs1, lWs1,
    heWs1, fvWs1, mStat, hFv56, hAux56, by simp [hTL], hVC, hSC, hFC, hLC, hHC, hhL1, hvL1, hsL1,
    hfL1, hlL1, hheL1, hFvL1, hStat, hmSt,
    vkPoly_load_arr_base (by simp) hStatOb, vkPoly_load_arr_idx 1 (by simp) hStatOb,
    vkPoly_load_arr_idx 2 (by simp) hStatOb, vkPoly_load_arr_idx 4 (by simp) hStatOb,
    vkPoly_load_arr_idx 6 (by simp) hStatOb, vkPoly_load_arr_idx 8 (by simp) hStatOb,
    vkPoly_load_arr_idx 9 (by simp) hStatOb, vkPoly_load_arr_base (by simp) hStatW,
    vkPoly_load_arr_idx 1 (by simp) hStatW, vkPoly_load_arr_idx 2 (by simp) hStatW,
    vkPoly_load_arr_idx 3 (by simp) hStatW, lnvH, hPinStat,
    fun vi hvi => pf_vertRo_of_array64 (by omega) hStatV⟩

private theorem pf_pack_shell {workPtr outBufsPtr outHdrPtr fvPtr auxPtr vPtr sPtr fPtr lPtr hPtr :
      BitVec 64} {fvCap auxCap : Nat} {caps : VkPolyCaps}
    {midWs fvWs hWs vWs sWs fWs lWs heWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hFv56 : fvCap < 2 ^ 56) (hAux56 : auxCap < 2 ^ 56) (hMidL : midWs.length = 8)
    (hVC : caps.vCap < 2 ^ 56) (hSC : caps.sCap < 2 ^ 56) (hFC : caps.fCap < 2 ^ 56)
    (hLC : caps.lCap < 2 ^ 56) (hHC : caps.heCap < 2 ^ 56)
    (hFvL : fvWs.length = fvCap) (hhL : hWs.length = 8) (hvL : vWs.length = 4 * caps.vCap)
    (hsL : sWs.length = 8 * caps.sCap) (hfL : fWs.length = 4 * caps.fCap)
    (hlL : lWs.length = 4 * caps.lCap) (hheL : heWs.length = 6 * caps.heCap)
    (hm : (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      array64 fvPtr fvWs ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
      array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
      array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
      array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m) :
    (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps
        (vkPolyDecShell hWs vWs sWs fWs lWs heWs) ⋆ R) m := by
  have hSp : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ (array64 fvPtr fvWs ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
       ((array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
         array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R)))) m := by fperm hm
  obtain ⟨mC, m1, huC, hdC, ⟨cWs, hcL, hC⟩, h1⟩ := sep_iff.mp hSp
  obtain ⟨mFv, m2, huFv, hdFv, hFv, h2⟩ := sep_iff.mp h1
  have hAll : ((array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      (array64 (workPtr + 32#64) midWs ⋆ array64 (workPtr + 96#64) cWs)) ⋆
      VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
      ((array64 outBufsPtr
         [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
         , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
         , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
        array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
        array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R)) m := by
    have h2' : (VkPolyWordsBuf fvPtr fvCap ⋆
        (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
         array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
         ((array64 outBufsPtr
            [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
            , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
            , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
           array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
           array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R))) m1 :=
      sep_iff.mpr ⟨mFv, m2, huFv, hdFv, ⟨fvWs, hFvL, hFv⟩, h2⟩
    have h := sep_iff.mpr ⟨mC, m1, huC, hdC, hC, h2'⟩
    fperm h
  have hM1 : (array64 (workPtr + 32#64) midWs ⋆ array64 (workPtr + 96#64) cWs) =
      array64 (workPtr + 32#64) (midWs ++ cWs) := by
    have hEq := array64_append (workPtr + 32#64) midWs cWs
    rw [hMidL] at hEq
    have h96 : workPtr + 32#64 + BitVec.ofNat 64 (8 * 8) = workPtr + 96#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [h96] at hEq; exact hEq.symm
  have hM2 : (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      array64 (workPtr + 32#64) (midWs ++ cWs)) =
      array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ++
        (midWs ++ cWs)) := (array64_append workPtr _ _).symm
  rw [hM1, hM2] at hAll
  have hGrp : ((array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ++
      (midWs ++ cWs)) ⋆ VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap) ⋆
      ((array64 outBufsPtr
         [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
         , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
         , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
        array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
        array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R)) m := by fperm hAll
  obtain ⟨mW, mOR, huW, hdW, hW, hOR⟩ := sep_iff.mp hGrp
  obtain ⟨mO, mR, huO, hdO, hO, hR⟩ := sep_iff.mp hOR
  have hFin : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      (VkPolyShellOutAt outBufsPtr outHdrPtr caps
        (vkPolyDecShell hWs vWs sWs fWs lWs heWs) ⋆ R)) m :=
    sep_iff.mpr ⟨mW, mOR, huW, hdW, ⟨fvPtr, auxPtr, midWs ++ cWs, hFv56, hAux56,
      by simp [hMidL, hcL], hW⟩,
      sep_iff.mpr ⟨mO, mR, huO, hdO, ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs, vWs, sWs, fWs, lWs, heWs,
        hVC, hSC, hFC, hLC, hHC, hhL, hvL, hsL, hfL, hlL, hheL, rfl, hO⟩, hR⟩⟩
  fperm hFin

private theorem pf_hdr_write8 {workPtr outBufsPtr outHdrPtr fvPtr auxPtr vPtr sPtr fPtr lPtr hPtr
      npBv nhBv : BitVec 64} {fvCap auxCap nv : Nat} {caps : VkPolyCaps} {R : Mem 64 → Prop}
    {midWs fvWs hWs1 vWs1 sWs fWs lWs heWs : List (BitVec 64)} {mP : Mem 64}
    (hFv56 : fvCap < 2 ^ 56) (hAux56 : auxCap < 2 ^ 56) (hMidL : midWs.length = 8)
    (hVC : caps.vCap < 2 ^ 56) (hSC : caps.sCap < 2 ^ 56) (hFC : caps.fCap < 2 ^ 56)
    (hLC : caps.lCap < 2 ^ 56) (hHC : caps.heCap < 2 ^ 56)
    (hFvL : fvWs.length = fvCap) (hhL : hWs1.length = 8) (hvL : vWs1.length = 4 * caps.vCap)
    (hsL : sWs.length = 8 * caps.sCap) (hfL : fWs.length = 4 * caps.fCap)
    (hlL : lWs.length = 4 * caps.lCap) (hheL : heWs.length = 6 * caps.heCap)
    (hNvCap : nv ≤ caps.vCap) (hNpS : npBv.toNat ≤ caps.sCap) (hNpF : npBv.toNat ≤ caps.fCap)
    (hNpL : npBv.toNat ≤ caps.lCap) (hNhH : nhBv.toNat ≤ caps.heCap)
    (hmHdr0 : (array64 outHdrPtr hWs1 ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
       array64 fvPtr fvWs ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
       array64 outBufsPtr
         [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
         , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
         , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 vPtr vWs1 ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs ⋆
       array64 hPtr heWs ⋆ R)) mP) :
    let hWsFin := ((((((((hWs1.set 0 (BitVec.ofNat 64 nv)).set 1 npBv).set 2 npBv).set
      3 npBv).set 4 nhBv).set 5 1#64).set 6 1#64).set 7 0#64)
    let shFin := vkPolyDecShell hWsFin vWs1 sWs fWs lWs heWs
    let m1 := storeMem mP i64 outHdrPtr (BitVec.ofNat 64 nv)
    let m2 := storeMem m1 i64 (outHdrPtr + 8#64) npBv
    let m3 := storeMem m2 i64 (outHdrPtr + 16#64) npBv
    let m4 := storeMem m3 i64 (outHdrPtr + 24#64) npBv
    let m5 := storeMem m4 i64 (outHdrPtr + 32#64) nhBv
    let m6 := storeMem m5 i64 (outHdrPtr + 40#64) 1#64
    let m7 := storeMem m6 i64 (outHdrPtr + 48#64) 1#64
    let m8 := storeMem m7 i64 (outHdrPtr + 56#64) 0#64
    storeOk mP i64 outHdrPtr ∧ storeOk m1 i64 (outHdrPtr + 8#64) ∧
    storeOk m2 i64 (outHdrPtr + 16#64) ∧ storeOk m3 i64 (outHdrPtr + 24#64) ∧
    storeOk m4 i64 (outHdrPtr + 32#64) ∧ storeOk m5 i64 (outHdrPtr + 40#64) ∧
    storeOk m6 i64 (outHdrPtr + 48#64) ∧ storeOk m7 i64 (outHdrPtr + 56#64) ∧
    (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps shFin ⋆ R) m8 ∧
    VkPolyShellRoAt outHdrPtr outBufsPtr shFin caps m8 := by
  have ⟨hH0, hm1⟩ := vkPoly_stBase (BitVec.ofNat 64 nv) (by omega) hmHdr0
  have ⟨hH1, hm2⟩ := vkPoly_stIdx 1 npBv (by simp [hhL]) hm1
  have ⟨hH2, hm3⟩ := vkPoly_stIdx 2 npBv (by simp [hhL]) hm2
  have ⟨hH3, hm4⟩ := vkPoly_stIdx 3 npBv (by simp [hhL]) hm3
  have ⟨hH4, hm5⟩ := vkPoly_stIdx 4 nhBv (by simp [hhL]) hm4
  have ⟨hH5, hm6⟩ := vkPoly_stIdx 5 1#64 (by simp [hhL]) hm5
  have ⟨hH6, hm7⟩ := vkPoly_stIdx 6 1#64 (by simp [hhL]) hm6
  have ⟨hH7, hm8⟩ := vkPoly_stIdx 7 0#64 (by simp [hhL]) hm7
  let hWsFin := ((((((((hWs1.set 0 (BitVec.ofNat 64 nv)).set 1 npBv).set 2 npBv).set
    3 npBv).set 4 nhBv).set 5 1#64).set 6 1#64).set 7 0#64)
  let shFin := vkPolyDecShell hWsFin vWs1 sWs fWs lWs heWs
  let m8 := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
    (storeMem mP i64 outHdrPtr (BitVec.ofNat 64 nv))
    i64 (outHdrPtr + 8#64) npBv) i64 (outHdrPtr + 16#64) npBv) i64 (outHdrPtr + 24#64) npBv)
    i64 (outHdrPtr + 32#64) nhBv) i64 (outHdrPtr + 40#64) 1#64)
    i64 (outHdrPtr + 48#64) 1#64) i64 (outHdrPtr + 56#64) 0#64
  have hDec : vkPolyDecHdr hWsFin =
      ⟨nv, npBv.toNat, npBv.toNat, npBv.toNat, nhBv.toNat, 1, 1, 0⟩ := by
    dsimp only [hWsFin]; rw [vkPoly_decHdr_set8 hWs1 hhL, vkPoly_bv64_ofNat_toNat (by omega)]; rfl
  have hmFin : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps shFin ⋆ R) m8 :=
    pf_pack_shell hFv56 hAux56 hMidL hVC hSC hFC hLC hHC hFvL
      (by simp only [hWsFin, List.length_set, hhL]) hvL hsL hfL hlL hheL (by fperm hm8)
  have hOutR : (VkPolyShellOutAt outBufsPtr outHdrPtr caps shFin ⋆
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ R)) m8 := by fperm hmFin
  have hRo := vkPoly_shellOutAt_to_ro hOutR
    (by dsimp only [shFin, vkPolyDecShell]; rw [hDec]; exact hNvCap)
    (by dsimp only [shFin, vkPolyDecShell]; rw [hDec]; exact hNpS)
    (by dsimp only [shFin, vkPolyDecShell]; rw [hDec]; exact hNpF)
    (by dsimp only [shFin, vkPolyDecShell]; rw [hDec]; exact hNpL)
    (by dsimp only [shFin, vkPolyDecShell]; rw [hDec]; exact hNhH)
  exact ⟨hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7, hmFin, hRo⟩

/-! ## 2. 0-Arg `k` Store & Decode Micro-Helpers (Zero Higher-Order Unification) -/

private theorem pf_wp_stSurf_tail4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {pinPtr outBufsPtr sPtr poPtr p spd fidBv : BitVec 64} {sCap : Nat}
    {sWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : sWs.length = 8 * sCap) (hP : p.toNat < sCap)
    (hLs : ∀ ws m0, (array64 sPtr ws ⋆ R) m0 → loadVal m0 i64 (outBufsPtr + 16#64) = some sPtr)
    (hLp : ∀ ws m0, (array64 sPtr ws ⋆ R) m0 → loadVal m0 i64 (pinPtr + 48#64) = some poPtr)
    (hLf : ∀ ws m0, (array64 sPtr ws ⋆ R) m0 → loadVal m0 i64 (poPtr + p * 64 + 32#64) = some fidBv)
    (hm : (array64 sPtr sWs ⋆ R) m)
    (hk : ∀ m',
      (array64 sPtr ((((sWs.set (8 * p.toNat + 4) spd).set (8 * p.toNat + 5) 1#64).set
        (8 * p.toNat + 6) 0#64).set (8 * p.toNat + 7) fidBv) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p4 =>
      Expr.load i64 (Arg.var p4.fst) fun sp4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 64#64, ())) fun q4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp4, Arg.var q4.fst, ())) fun a4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a4.fst, Arg.imm 32#64, ())) fun b4 =>
      Expr.store (t := i64) (Arg.var spd) (Arg.var b4.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p5 =>
      Expr.load i64 (Arg.var p5.fst) fun sp5 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 64#64, ())) fun q5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp5, Arg.var q5.fst, ())) fun a5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a5.fst, Arg.imm 40#64, ())) fun b5 =>
      Expr.store (t := i64) (Arg.imm 1#64) (Arg.var b5.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p6 =>
      Expr.load i64 (Arg.var p6.fst) fun sp6 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 64#64, ())) fun q6 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp6, Arg.var q6.fst, ())) fun a6 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a6.fst, Arg.imm 48#64, ())) fun b6 =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var b6.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p7 =>
      Expr.load i64 (Arg.var p7.fst) fun sp7 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 64#64, ())) fun q7 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp7, Arg.var q7.fst, ())) fun a7 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pinPtr, Arg.imm 48#64, ())) fun po =>
      Expr.load i64 (Arg.var po.fst) fun pop =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 64#64, ())) fun pq =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pop, Arg.var pq.fst, ())) fun pa =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pa.fst, Arg.imm 32#64, ())) fun pb =>
      Expr.load i64 (Arg.var pb.fst) fun fv =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a7.fst, Arg.imm 56#64, ())) fun b7 =>
      Expr.store (t := i64) (Arg.var fv) (Arg.var b7.fst) k)))) m := by
  have ⟨h4, hm4⟩ := vkPoly_stOff p 8 4 spd (by decide) (by omega) hm
  have ⟨h5, hm5⟩ := vkPoly_stOff p 8 5 1#64 (by decide) (by simp [hL]; omega) hm4
  have ⟨h6, hm6⟩ := vkPoly_stOff p 8 6 0#64 (by decide) (by simp [hL]; omega) hm5
  have ⟨h7, hm7⟩ := vkPoly_stOff p 8 7 fidBv (by decide) (by simp [hL]; omega) hm6
  exact ⟨_, hLs _ _ hm, h4, _, hLs _ _ hm4, h5, _, hLs _ _ hm5, h6,
    _, hLs _ _ hm6, _, hLp _ _ hm6, _, hLf _ _ hm6, h7, hk _ hm7⟩

private theorem pf_wp_stFace4_pbt {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {pinPtr outBufsPtr fPtr poPtr p fidBv : BitVec 64} {fCap : Nat}
    {fWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : fWs.length = 4 * fCap) (hP : p.toNat < fCap)
    (hLf : ∀ ws m0, (array64 fPtr ws ⋆ R) m0 → loadVal m0 i64 (outBufsPtr + 32#64) = some fPtr)
    (hLp : ∀ ws m0, (array64 fPtr ws ⋆ R) m0 → loadVal m0 i64 (pinPtr + 48#64) = some poPtr)
    (hLfid : ∀ ws m0, (array64 fPtr ws ⋆ R) m0 →
      loadVal m0 i64 (poPtr + p * 64 + 32#64) = some fidBv)
    (hm : (array64 fPtr fWs ⋆ R) m)
    (hk : ∀ m',
      (array64 fPtr ((((fWs.set (4 * p.toNat) p).set (4 * p.toNat + 1) p).set
        (4 * p.toNat + 2) 1#64).set (4 * p.toNat + 3) fidBv) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 32#64, ())) fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun fp0 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 32#64, ())) fun q0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp0, Arg.var q0.fst, ())) fun a0 =>
      Expr.store (t := i64) (Arg.var p) (Arg.var a0.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 32#64, ())) fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun fp1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 32#64, ())) fun q1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp1, Arg.var q1.fst, ())) fun a1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a1.fst, Arg.imm 8#64, ())) fun b1 =>
      Expr.store (t := i64) (Arg.var p) (Arg.var b1.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 32#64, ())) fun p2 =>
      Expr.load i64 (Arg.var p2.fst) fun fp2 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 32#64, ())) fun q2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp2, Arg.var q2.fst, ())) fun a2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a2.fst, Arg.imm 16#64, ())) fun b2 =>
      Expr.store (t := i64) (Arg.imm 1#64) (Arg.var b2.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 32#64, ())) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun fp3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 32#64, ())) fun q3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp3, Arg.var q3.fst, ())) fun a3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pinPtr, Arg.imm 48#64, ())) fun po =>
      Expr.load i64 (Arg.var po.fst) fun pop =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 64#64, ())) fun pq =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pop, Arg.var pq.fst, ())) fun pa =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pa.fst, Arg.imm 32#64, ())) fun pb =>
      Expr.load i64 (Arg.var pb.fst) fun fv =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a3.fst, Arg.imm 24#64, ())) fun b3 =>
      Expr.store (t := i64) (Arg.var fv) (Arg.var b3.fst) k)))) m := by
  have ⟨h1, hm1⟩ := vkPoly_st0 p 4 p (by decide) (by omega) hm
  have ⟨h2, hm2⟩ := vkPoly_stOff p 4 1 p (by decide) (by simp [hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff p 4 2 1#64 (by decide) (by simp [hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff p 4 3 fidBv (by decide) (by simp [hL]; omega) hm3
  exact ⟨_, hLf _ _ hm, h1, _, hLf _ _ hm1, h2, _, hLf _ _ hm2, h3,
    _, hLf _ _ hm3, _, hLp _ _ hm3, _, hLfid _ _ hm3, h4, hk _ hm4⟩

private theorem pf_wp_stLoop4_pbt {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {outBufsPtr lPtr p nh ll : BitVec 64} {lCap : Nat}
    {lWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : lWs.length = 4 * lCap) (hP : p.toNat < lCap)
    (hLl : ∀ ws m0, (array64 lPtr ws ⋆ R) m0 → loadVal m0 i64 (outBufsPtr + 48#64) = some lPtr)
    (hm : (array64 lPtr lWs ⋆ R) m)
    (hk : ∀ m',
      (array64 lPtr ((((lWs.set (4 * p.toNat) p).set (4 * p.toNat + 1) nh).set
        (4 * p.toNat + 2) ll).set (4 * p.toNat + 3) 0#64) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 48#64, ())) fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun lp0 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 32#64, ())) fun q0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lp0, Arg.var q0.fst, ())) fun a0 =>
      Expr.store (t := i64) (Arg.var p) (Arg.var a0.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 48#64, ())) fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun lp1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 32#64, ())) fun q1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lp1, Arg.var q1.fst, ())) fun a1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a1.fst, Arg.imm 8#64, ())) fun b1 =>
      Expr.store (t := i64) (Arg.var nh) (Arg.var b1.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 48#64, ())) fun p2 =>
      Expr.load i64 (Arg.var p2.fst) fun lp2 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 32#64, ())) fun q2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lp2, Arg.var q2.fst, ())) fun a2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a2.fst, Arg.imm 16#64, ())) fun b2 =>
      Expr.store (t := i64) (Arg.var ll) (Arg.var b2.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 48#64, ())) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun lp3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p, Arg.imm 32#64, ())) fun q3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lp3, Arg.var q3.fst, ())) fun a3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a3.fst, Arg.imm 24#64, ())) fun b3 =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var b3.fst) k)))) m := by
  have ⟨h1, hm1⟩ := vkPoly_st0 p 4 p (by decide) (by omega) hm
  have ⟨h2, hm2⟩ := vkPoly_stOff p 4 1 nh (by decide) (by simp [hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff p 4 2 ll (by decide) (by simp [hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff p 4 3 0#64 (by decide) (by simp [hL]; omega) hm3
  exact ⟨_, hLl _ _ hm, h1, _, hLl _ _ hm1, h2, _, hLl _ _ hm2, h3, _, hLl _ _ hm3, h4, hk _ hm4⟩

private theorem pf_wp_stHe6 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {outBufsPtr workPtr hPtr auxPtr nh ei en ep p v0 v1 : BitVec 64} {heCap : Nat}
    {heWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : heWs.length = 6 * heCap) (hIdx : (nh + ei).toNat < heCap)
    (hLh : ∀ ws m0, (array64 hPtr ws ⋆ R) m0 → loadVal m0 i64 (outBufsPtr + 64#64) = some hPtr)
    (hLa : ∀ ws m0, (array64 hPtr ws ⋆ R) m0 → loadVal m0 i64 (workPtr + 16#64) = some auxPtr)
    (hLv0 : loadVal m i64 (auxPtr + ei * 8#64) = some v0)
    (hLv1 : ∀ ws m0, (array64 hPtr ws ⋆ R) m0 → loadVal m0 i64 (auxPtr + en * 8#64) = some v1)
    (hm : (array64 hPtr heWs ⋆ R) m)
    (hk : ∀ m',
      (array64 hPtr ((((((heWs.set (6 * (nh + ei).toNat) v0).set (6 * (nh + ei).toNat + 1) v1).set
        (6 * (nh + ei).toNat + 2) 0#64).set (6 * (nh + ei).toNat + 3) (nh + en)).set
        (6 * (nh + ei).toNat + 4) (nh + ep)).set (6 * (nh + ei).toNat + 5) p) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun hp0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx0 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx0.fst, Arg.imm 48#64, ())) fun q0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp0, Arg.var q0.fst, ())) fun a0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 16#64, ())) fun ap0 =>
      Expr.load i64 (Arg.var ap0.fst) fun axp0 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ei, Arg.imm 8#64, ())) fun o0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var axp0, Arg.var o0.fst, ())) fun r0 =>
      Expr.load i64 (Arg.var r0.fst) fun vv0 =>
      Expr.store (t := i64) (Arg.var vv0) (Arg.var a0.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun hp1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx1.fst, Arg.imm 48#64, ())) fun q1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp1, Arg.var q1.fst, ())) fun a1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 16#64, ())) fun ap1 =>
      Expr.load i64 (Arg.var ap1.fst) fun axp1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var en, Arg.imm 8#64, ())) fun o1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var axp1, Arg.var o1.fst, ())) fun r1 =>
      Expr.load i64 (Arg.var r1.fst) fun vv1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a1.fst, Arg.imm 8#64, ())) fun b1 =>
      Expr.store (t := i64) (Arg.var vv1) (Arg.var b1.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p2 =>
      Expr.load i64 (Arg.var p2.fst) fun hp2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx2 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx2.fst, Arg.imm 48#64, ())) fun q2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp2, Arg.var q2.fst, ())) fun a2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a2.fst, Arg.imm 16#64, ())) fun b2 =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var b2.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun hp3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx3.fst, Arg.imm 48#64, ())) fun q3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp3, Arg.var q3.fst, ())) fun a3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var en, ())) fun nx =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a3.fst, Arg.imm 24#64, ())) fun b3 =>
      Expr.store (t := i64) (Arg.var nx.fst) (Arg.var b3.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p4 =>
      Expr.load i64 (Arg.var p4.fst) fun hp4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx4.fst, Arg.imm 48#64, ())) fun q4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp4, Arg.var q4.fst, ())) fun a4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ep, ())) fun pv =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a4.fst, Arg.imm 32#64, ())) fun b4 =>
      Expr.store (t := i64) (Arg.var pv.fst) (Arg.var b4.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p5 =>
      Expr.load i64 (Arg.var p5.fst) fun hp5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx5 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx5.fst, Arg.imm 48#64, ())) fun q5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp5, Arg.var q5.fst, ())) fun a5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a5.fst, Arg.imm 40#64, ())) fun b5 =>
      Expr.store (t := i64) (Arg.var p) (Arg.var b5.fst) k)))))) m := by
  have ⟨h1, hm1⟩ := vkPoly_st0 (nh + ei) 6 v0 (by decide) (by omega) hm
  have ⟨h2, hm2⟩ := vkPoly_stOff (nh + ei) 6 1 v1 (by decide)
    (by rw [List.length_set, hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff (nh + ei) 6 2 0#64 (by decide)
    (by rw [List.length_set, List.length_set, hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff (nh + ei) 6 3 (nh + en) (by decide)
    (by rw [List.length_set, List.length_set, List.length_set, hL]; omega) hm3
  have ⟨h5, hm5⟩ := vkPoly_stOff (nh + ei) 6 4 (nh + ep) (by decide)
    (by rw [List.length_set, List.length_set, List.length_set, List.length_set, hL]; omega) hm4
  have ⟨h6, hm6⟩ := vkPoly_stOff (nh + ei) 6 5 p (by decide)
    (by rw [List.length_set, List.length_set, List.length_set, List.length_set,
      List.length_set, hL]; omega) hm5
  exact ⟨_, hLh _ _ hm, _, hLa _ _ hm, _, hLv0, h1,
    _, hLh _ _ hm1, _, hLa _ _ hm1, _, hLv1 _ _ hm1, h2,
    _, hLh _ _ hm2, h3, _, hLh _ _ hm3, h4, _, hLh _ _ hm4, h5, _, hLh _ _ hm5, h6, hk _ hm6⟩

private theorem pf_frame_num {limPtr pN : BitVec 64} {limbs : List Nat} {num : PbtNumModel}
    {mStat mR : Mem 64} {A : Mem 64 → Prop}
    (hLimRo : VkPolyU64RoArrayAt limPtr limbs mStat) (hN : VkPolyPbtNumRoAt pN num mStat)
    (hmR : (A ⋆ Eq mStat) mR) :
    VkPolyU64RoArrayAt limPtr limbs mR ∧ VkPolyPbtNumRoAt pN num mR := by
  refine ⟨⟨hLimRo.1, fun i hi => let ⟨hb, hl⟩ := hLimRo.2 i hi; ⟨hb, vkPoly_load_eq hmR hl⟩⟩, ?_⟩
  rcases hN with ⟨u0, u1, u2, u3, l0, l1, l2, l3⟩
  exact ⟨u0, u1, u2, u3, vkPoly_load_eq hmR l0, vkPoly_load_eq hmR l1,
    vkPoly_load_eq hmR l2, vkPoly_load_eq hmR l3⟩

private theorem pf_remerge_cand {workPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
      VkPolyWordsBuf (workPtr + 112#64) 1 ⋆ VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R) m) :
    (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ R) m := by
  have ⟨_, _, _, _, hA⟩ := pf_cand_merge_work h; exact pf_cand_to_buf hA

private theorem pf_wp_dec4_chk {Γ : Env} {Q : Cont [i64]} {X : XPost} {m mStat : Mem 64}
    {limPtr llenBv hplPtr workPtr : BitVec 64} {limbs : List Nat}
    {n0 n1 n2 n3 : PbtNumModel} {R1 : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hDec : Γ.Has "brep_vk_decode_pbt_num" brepVkDecodePbtNumSpec)
    (hLen : limbs.length = llenBv.toNat)
    (hLimRo : VkPolyU64RoArrayAt limPtr limbs mStat)
    (hn0 : VkPolyPbtNumRoAt hplPtr n0 mStat) (hn1 : VkPolyPbtNumRoAt (hplPtr + 32) n1 mStat)
    (hn2 : VkPolyPbtNumRoAt (hplPtr + 64) n2 mStat) (hn3 : VkPolyPbtNumRoAt (hplPtr + 96) n3 mStat)
    (hm : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ (R1 ⋆ Eq mStat)) m)
    (hErr : ∀ mE, (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ (R1 ⋆ Eq mStat)) mE → Q (6#64, ()) mE)
    (hk : ∀ ca cb cc cd mD,
      (array64 (workPtr + 96#64) [ca, cb, cc, cd] ⋆ (R1 ⋆ Eq mStat)) mD → wp Γ Q X k mD) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 96#64, ())) fun c0 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vk_decode_pbt_num"
        (Arg.var limPtr, Arg.var llenBv, Arg.var hplPtr, Arg.var c0.fst, ()) fun r0 =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i64) (Arg.var r0.fst, Arg.imm 1#64, ())) fun b0 =>
      Expr.jnz (Arg.var b0.fst) (Expr.ret (Arg.imm 6#64, ())) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hplPtr, Arg.imm 32#64, ())) fun h1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 104#64, ())) fun c1 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vk_decode_pbt_num"
        (Arg.var limPtr, Arg.var llenBv, Arg.var h1.fst, Arg.var c1.fst, ()) fun r1 =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i64) (Arg.var r1.fst, Arg.imm 1#64, ())) fun b1 =>
      Expr.jnz (Arg.var b1.fst) (Expr.ret (Arg.imm 6#64, ())) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hplPtr, Arg.imm 64#64, ())) fun h2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 112#64, ())) fun c2 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vk_decode_pbt_num"
        (Arg.var limPtr, Arg.var llenBv, Arg.var h2.fst, Arg.var c2.fst, ()) fun r2 =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i64) (Arg.var r2.fst, Arg.imm 1#64, ())) fun b2 =>
      Expr.jnz (Arg.var b2.fst) (Expr.ret (Arg.imm 6#64, ())) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hplPtr, Arg.imm 96#64, ())) fun h3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 120#64, ())) fun c3 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vk_decode_pbt_num"
        (Arg.var limPtr, Arg.var llenBv, Arg.var h3.fst, Arg.var c3.fst, ()) fun r3 =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i64) (Arg.var r3.fst, Arg.imm 1#64, ())) fun b3 =>
      Expr.jnz (Arg.var b3.fst) (Expr.ret (Arg.imm 6#64, ())) k)))) m := by
  have hmSp := pf_cand_split_work hm
  apply pf_add_vi; apply pf_wp_call_dec hDec
  refine ⟨limbs, n0, (VkPolyWordsBuf (workPtr + 104#64) 1 ⋆ VkPolyWordsBuf (workPtr + 112#64) 1 ⋆
    VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R1) ⋆ Eq mStat, hLen, by fperm hmSp,
    fun _ hmR => pf_frame_num hLimRo hn0 hmR, fun _ mA _ hmA => ?_⟩
  apply pf_wp_cmp_jnz
  · intro _; exact hErr mA (pf_remerge_cand (by fperm hmA))
  intro _; apply pf_add_vi; apply pf_add_vi; apply pf_wp_call_dec hDec
  refine ⟨limbs, n1, (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 112#64) 1 ⋆
    VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R1) ⋆ Eq mStat, hLen, by fperm hmA,
    fun _ hmR => pf_frame_num hLimRo hn1 hmR, fun _ mB _ hmB => ?_⟩
  apply pf_wp_cmp_jnz
  · intro _; exact hErr mB (pf_remerge_cand (by fperm hmB))
  intro _; apply pf_add_vi; apply pf_add_vi; apply pf_wp_call_dec hDec
  refine ⟨limbs, n2, (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
    VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R1) ⋆ Eq mStat, hLen, by fperm hmB,
    fun _ hmR => pf_frame_num hLimRo hn2 hmR, fun _ mC _ hmC => ?_⟩
  apply pf_wp_cmp_jnz
  · intro _; exact hErr mC (pf_remerge_cand (by fperm hmC))
  intro _; apply pf_add_vi; apply pf_add_vi; apply pf_wp_call_dec hDec
  refine ⟨limbs, n3, (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
    VkPolyWordsBuf (workPtr + 112#64) 1 ⋆ R1) ⋆ Eq mStat, hLen, by fperm hmC,
    fun _ hmR => pf_frame_num hLimRo hn3 hmR, fun _ mD _ hmD => ?_⟩
  apply pf_wp_cmp_jnz
  · intro _; exact hErr mD (pf_remerge_cand (by fperm hmD))
  intro _
  have hmD' : (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
      VkPolyWordsBuf (workPtr + 112#64) 1 ⋆ VkPolyWordsBuf (workPtr + 120#64) 1 ⋆
      (R1 ⋆ Eq mStat)) mD := by fperm hmD
  have ⟨ca, cb, cc, cd, hmCand⟩ := pf_cand_merge_work hmD'
  exact hk ca cb cc cd mD hmCand

private theorem pf_pack_err {workPtr outBufsPtr outHdrPtr fvPtr auxPtr vPtr sPtr fPtr lPtr
    hPtr : BitVec 64} {nPolys fvCap auxCap : Nat} {caps : VkPolyCaps}
    {midWs hWs1 vWs1 : List (BitVec 64)} {R : Mem 64 → Prop} {mStat : Mem 64} {Q : Cont [i64]}
    (hNpGe1 : 1 ≤ nPolys) (hFv56 : fvCap < 2 ^ 56) (hAux56 : auxCap < 2 ^ 56)
    (hMidL : midWs.length = 8) (hVC : caps.vCap < 2 ^ 56) (hSC : caps.sCap < 2 ^ 56)
    (hFC : caps.fCap < 2 ^ 56) (hLC : caps.lCap < 2 ^ 56) (hHC : caps.heCap < 2 ^ 56)
    (hhL1 : hWs1.length = 8) (hvL1 : vWs1.length = 4 * caps.vCap)
    (hStat : (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      array64 (workPtr + 32#64) midWs ⋆
      array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
      array64 outHdrPtr hWs1 ⋆ array64 vPtr vWs1 ⋆ R) mStat)
    (hQ : ∀ rc' sh' m', (rc' = 1#64 ∨ rc' = 3#64 ∨ rc' = 5#64 ∨ rc' = 6#64) →
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
        VkPolyShellOutAt outBufsPtr outHdrPtr caps sh' ⋆ R) m' →
      (nPolys = 0 → rc' = 3#64) → (rc' = 1#64 → VkPolyShellWf sh') → Q (rc', ()) m')
    (rc : BitVec 64) (fvWs sWs fWs lWs heWs : List (BitVec 64)) (ml : Mem 64)
    (hRc : rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64)
    (hFvL : fvWs.length = fvCap) (hSL : sWs.length = 8 * caps.sCap)
    (hFL : fWs.length = 4 * caps.fCap) (hLL : lWs.length = 4 * caps.lCap)
    (hHeL : heWs.length = 6 * caps.heCap)
    (hml : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWs ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
      array64 sPtr sWs ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ Eq mStat) ml) :
    Q (rc, ()) ml := by
  have hA := vkPoly_sep_eq_weaken hStat (by fperm hml :
    ((VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWs ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
      array64 sPtr sWs ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ Eq mStat) ml)
  exact hQ rc _ ml (by rcases hRc with rfl | rfl | rfl
                       · exact Or.inr (Or.inl rfl)
                       · exact Or.inr (Or.inr (Or.inl rfl))
                       · exact Or.inr (Or.inr (Or.inr rfl)))
    (pf_pack_shell hFv56 hAux56 hMidL hVC hSC hFC hLC hHC hFvL hhL1 hvL1 hSL hFL hLL hHeL
      (by fperm hA))
    (fun h0 => by omega) (fun h1 => by rcases hRc with rfl | rfl | rfl <;> cases h1)

private theorem pf_np_bounds {nPolys : Nat} {caps : VkPolyCaps}
    (hNp56 : nPolys < 2 ^ 56) (hSC56 : caps.sCap < 2 ^ 56) (hFC56 : caps.fCap < 2 ^ 56)
    (hLC56 : caps.lCap < 2 ^ 56)
    (hcMax : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofNat 64 nPolys) 65536 = false)
    (hcF : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofNat 64 nPolys) (BitVec.ofNat 64 caps.fCap) = false)
    (hcS : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofNat 64 nPolys) (BitVec.ofNat 64 caps.sCap) = false)
    (hcL : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofNat 64 nPolys) (BitVec.ofNat 64 caps.lCap) = false) :
    nPolys ≤ vkPolyMaxCount ∧ nPolys ≤ caps.fCap ∧ nPolys ≤ caps.sCap ∧ nPolys ≤ caps.lCap := by
  have h1 := vkPoly_ugt_false hcMax; rw [vkPoly_bv64_ofNat_toNat (by omega)] at h1
  have h65 : (65536 : BitVec 64).toNat = 65536 := rfl; rw [h65] at h1
  have h2 := vkPoly_ugt_false hcF
  rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at h2
  have h3 := vkPoly_ugt_false hcS
  rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at h3
  have h4 := vkPoly_ugt_false hcL
  rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at h4
  unfold vkPolyMaxCount; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem pf_vc_bounds {vsBv vcBv : BitVec 64} {pNv fvCap : Nat}
    (hv56 : pNv < 2 ^ 56) (hFv56 : fvCap < 2 ^ 56)
    (hcGe3 : liftCmp (fun {_n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 vcBv 3 = false)
    (hcVs : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      vsBv (BitVec.ofNat 64 pNv) = false)
    (hcFit : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      vcBv (BitVec.ofNat 64 pNv - vsBv) = false)
    (hcFv : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      vcBv (BitVec.ofNat 64 fvCap) = false) :
    3 ≤ vcBv.toNat ∧ vsBv.toNat ≤ pNv ∧ vcBv.toNat ≤ pNv - vsBv.toNat ∧ vcBv.toNat ≤ fvCap := by
  have h1 := vkPoly_ult_false hcGe3; rw [show (3 : BitVec 64).toNat = 3 from rfl] at h1
  have h2 := vkPoly_ugt_false hcVs; rw [vkPoly_bv64_ofNat_toNat (by omega)] at h2
  have hSub : (BitVec.ofNat 64 pNv - vsBv).toNat = pNv - vsBv.toNat := by
    rw [vkPoly_bv64_sub_toNat (by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega),
      vkPoly_bv64_ofNat_toNat (by omega)]
  have h3 := vkPoly_ugt_false hcFit; rw [hSub] at h3
  have h4 := vkPoly_ugt_false hcFv; rw [vkPoly_bv64_ofNat_toNat (by omega)] at h4
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem pf_cv_err_rc {rc : BitVec 64} (h : rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) :
    rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64 := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem pf_cand_load_off {workPtr : BitVec 64} {c0 c1 c2 c3 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (i : Nat) (hi : i < 4)
    (hm : (array64 (workPtr + 96#64) [c0, c1, c2, c3] ⋆ R) m) :
    loadVal m i64 (workPtr + BitVec.ofNat 64 (96 + 8 * i)) =
      some ([c0, c1, c2, c3][i]'(by simp; omega)) := by
  have h := vkPoly_load_arr_idx i (by simp; omega) hm
  have hEq : workPtr + 96#64 + BitVec.ofNat 64 (8 * i) =
      workPtr + BitVec.ofNat 64 (96 + 8 * i) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rwa [hEq] at h

private theorem pf_next_wrap {idx n : BitVec 64} (hLt : idx.toNat < n.toNat)
    (hn56 : n.toNat < 2 ^ 56)
    (hNe : liftCmp (fun {_n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 (idx + 1) n = false) :
    (idx + 1).toNat < n.toNat := by
  have hInc := vkPoly_bv64_add1_toNat (x := idx) (by omega)
  have hN : (idx + 1).toNat ≠ n.toNat := fun h => vkPoly_eq_false hNe (BitVec.eq_of_toNat_eq h)
  omega

private theorem pf_load_stride8 {p idx : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : idx.toNat < ws.length) (hm : (array64 p ws ⋆ R) m) :
    loadVal m i64 (p + idx * 8#64) = some (ws.getD idx.toNat 0#64) := by
  rw [pf_mul_stride]; exact pf_load_arr idx.toNat hi hm

private theorem pf_nh_fit {nh ll : BitVec 64} {heCap : Nat} (hnhLe : nh.toNat ≤ heCap)
    (hll56 : ll.toNat < 2 ^ 56) (hHC : heCap < 2 ^ 56)
    (hc3 : liftCmp (fun {_n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 ll 3 = false)
    (hcF : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (nh + ll) (BitVec.ofNat 64 heCap) = false) :
    3 ≤ ll.toNat ∧ (nh + ll).toNat = nh.toNat + ll.toNat ∧ nh.toNat + ll.toNat ≤ heCap := by
  have h3 := vkPoly_ult_false hc3; rw [show (3 : BitVec 64).toNat = 3 from rfl] at h3
  have hA : (nh + ll).toNat = nh.toNat + ll.toNat := vkPoly_bv64_add_toNat (by omega)
  have hF := vkPoly_ugt_false hcF; rw [hA, vkPoly_bv64_ofNat_toNat (by omega)] at hF
  exact ⟨by omega, hA, by omega⟩

private theorem pf_repack_aux {auxPtr : BitVec 64} {auxCap : Nat} {auxWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hL : auxWs.length = auxCap)
    (hm : (array64 auxPtr auxWs ⋆ R) m) : (VkPolyWordsBuf auxPtr auxCap ⋆ R) m :=
  sep_mono (fun _ ha => (⟨auxWs, hL, ha⟩ : VkPolyWordsBuf auxPtr auxCap _)) hm

private theorem pf_wp_dec4_ign {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m mStat : Mem 64}
    {limPtr llenBv hpPtr workPtr : BitVec 64} {limbs : List Nat}
    {n0 n1 n2 n3 : PbtNumModel} {R1 : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hDec : Γ.Has "brep_vk_decode_pbt_num" brepVkDecodePbtNumSpec)
    (hLen : limbs.length = llenBv.toNat)
    (hLimRo : VkPolyU64RoArrayAt limPtr limbs mStat)
    (hn0 : VkPolyPbtNumRoAt hpPtr n0 mStat) (hn1 : VkPolyPbtNumRoAt (hpPtr + 32) n1 mStat)
    (hn2 : VkPolyPbtNumRoAt (hpPtr + 64) n2 mStat) (hn3 : VkPolyPbtNumRoAt (hpPtr + 96) n3 mStat)
    (hm : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ (R1 ⋆ Eq mStat)) m)
    (hk : ∀ vx vy vz vw mW,
      (array64 (workPtr + 96#64) [vx, vy, vz, vw] ⋆ (R1 ⋆ Eq mStat)) mW → wp Γ Q X k mW) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 96#64, ())) fun c0 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vk_decode_pbt_num"
        (Arg.var limPtr, Arg.var llenBv, Arg.var hpPtr, Arg.var c0.fst, ()) fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hpPtr, Arg.imm 32#64, ())) fun h1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 104#64, ())) fun c1 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vk_decode_pbt_num"
        (Arg.var limPtr, Arg.var llenBv, Arg.var h1.fst, Arg.var c1.fst, ()) fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hpPtr, Arg.imm 64#64, ())) fun h2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 112#64, ())) fun c2 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vk_decode_pbt_num"
        (Arg.var limPtr, Arg.var llenBv, Arg.var h2.fst, Arg.var c2.fst, ()) fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hpPtr, Arg.imm 96#64, ())) fun h3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 120#64, ())) fun c3 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vk_decode_pbt_num"
        (Arg.var limPtr, Arg.var llenBv, Arg.var h3.fst, Arg.var c3.fst, ()) fun _ => k) m := by
  have hmSp := pf_cand_split_work hm
  apply pf_add_vi; dsimp only; apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
  refine ⟨limbs, n0, (VkPolyWordsBuf (workPtr + 104#64) 1 ⋆ VkPolyWordsBuf (workPtr + 112#64) 1 ⋆
    VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R1) ⋆ Eq mStat, hLen, by fperm hmSp,
    fun _ hmR => pf_frame_num hLimRo hn0 hmR, fun _ mX _ hmX => ?_⟩
  apply pf_add_vi; dsimp only; apply pf_add_vi; dsimp only
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
  refine ⟨limbs, n1, (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 112#64) 1 ⋆
    VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R1) ⋆ Eq mStat, hLen, by fperm hmX,
    fun _ hmR => pf_frame_num hLimRo hn1 hmR, fun _ mY _ hmY => ?_⟩
  apply pf_add_vi; dsimp only; apply pf_add_vi; dsimp only
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
  refine ⟨limbs, n2, (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
    VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ R1) ⋆ Eq mStat, hLen, by fperm hmY,
    fun _ hmR => pf_frame_num hLimRo hn2 hmR, fun _ mZ _ hmZ => ?_⟩
  apply pf_add_vi; dsimp only; apply pf_add_vi; dsimp only
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
  refine ⟨limbs, n3, (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
    VkPolyWordsBuf (workPtr + 112#64) 1 ⋆ R1) ⋆ Eq mStat, hLen, by fperm hmZ,
    fun _ hmR => pf_frame_num hLimRo hn3 hmR, fun _ mW _ hmW => ?_⟩
  have hmW' : (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
      VkPolyWordsBuf (workPtr + 112#64) 1 ⋆ VkPolyWordsBuf (workPtr + 120#64) 1 ⋆
      (R1 ⋆ Eq mStat)) mW := by fperm hmW
  have ⟨vx, vy, vz, vw, hmCW⟩ := pf_cand_merge_work hmW'
  exact hk vx vy vz vw mW (by fperm hmCW)

private theorem pf_buf4_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyWordsBuf p 4 ⋆ R) m) :
    ∃ w0 w1 w2 w3 : BitVec 64, (array64 p [w0, w1, w2, w3] ⋆ R) m := by
  obtain ⟨mC, mR, hu, hd, ⟨ws, hL, hA⟩, hR⟩ := sep_iff.mp hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hL
  exact ⟨w0, w1, w2, w3, sep_iff.mpr ⟨mC, mR, hu, hd, hA, hR⟩⟩

private theorem pf_num4_ro {base idx : BitVec 64} {n : Nat} {m : Mem 64} (hIdx : idx.toNat < n)
    (hLds : ∀ i, i < 16 * n →
      ∃ w : BitVec 64, loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some w) :
    ∃ nums : Fin 4 → PbtNumModel, VkPolyPbtNum4ModelRoAt (base + idx * 128) nums m := by
  rcases pf_pbt_num4_ro hIdx hLds with ⟨n0, n1, n2, n3, h0, h1, h2, h3⟩
  let nums : Fin 4 → PbtNumModel
    | ⟨0, _⟩ => n0 | ⟨1, _⟩ => n1 | ⟨2, _⟩ => n2 | ⟨3, _⟩ => n3
  refine ⟨nums, fun j => ?_⟩
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩
  · simpa [nums] using h0
  · simpa [nums] using h1
  · simpa [nums] using h2
  · simpa [nums] using h3
  · omega

private theorem pf_wp_p2s_tail {Γ : Env} {Q : Cont [i64]} {X : XPost} {mStat mlP : Mem 64}
    {workPtr outBufsPtr outHdrPtr fvPtr auxPtr vPtr sPtr fPtr lPtr hPtr nh : BitVec 64}
    {nPolys fvCap auxCap nv : Nat} {caps : VkPolyCaps}
    {midWs hWs1 vWs1 fvWsP sWsP fWsP lWsP heWsP : List (BitVec 64)} {R : Mem 64 → Prop}
    (hPairRad : Γ.Has "brep_vk_pair_twins_radial" brepVkPairTwinsRadialSpec)
    (hWf : Γ.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec)
    (hNpGe1 : 1 ≤ nPolys) (hNp56 : nPolys < 2 ^ 56) (hFv56 : fvCap < 2 ^ 56)
    (hAux56 : auxCap < 2 ^ 56) (hMidL : midWs.length = 8)
    (hVC : caps.vCap < 2 ^ 56) (hSC : caps.sCap < 2 ^ 56) (hFC : caps.fCap < 2 ^ 56)
    (hLC : caps.lCap < 2 ^ 56) (hHC : caps.heCap < 2 ^ 56)
    (hFvLP : fvWsP.length = fvCap) (hhL1 : hWs1.length = 8) (hvL1 : vWs1.length = 4 * caps.vCap)
    (hSLP : sWsP.length = 8 * caps.sCap) (hFLP : fWsP.length = 4 * caps.fCap)
    (hLLP : lWsP.length = 4 * caps.lCap) (hHeLP : heWsP.length = 6 * caps.heCap)
    (hNvCap : nv ≤ caps.vCap) (hNpLeS : nPolys ≤ caps.sCap) (hNpLeF : nPolys ≤ caps.fCap)
    (hNpLeL : nPolys ≤ caps.lCap) (hnhLe : nh.toNat ≤ caps.heCap)
    (hStat : (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      array64 (workPtr + 32#64) midWs ⋆
      array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
      array64 outHdrPtr hWs1 ⋆ array64 vPtr vWs1 ⋆ R) mStat)
    (hmP : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsP ⋆
      VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP ⋆ array64 fPtr fWsP ⋆
      array64 lPtr lWsP ⋆ array64 hPtr heWsP ⋆ Eq mStat) mlP)
    (hQ : ∀ rc sh' m', (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
        VkPolyShellOutAt outBufsPtr outHdrPtr caps sh' ⋆ R) m' →
      (nPolys = 0 → rc = 3#64) → (rc = 1#64 → VkPolyShellWf sh') → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vk_pair_twins_radial"
        (Arg.var outBufsPtr, Arg.var workPtr, Arg.var (BitVec.ofNat 64 nv),
         Arg.var (BitVec.ofNat 64 nPolys), Arg.var nh, ()) fun rP =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64) (Arg.var rP.fst, Arg.imm 1#64, ())) fun cP =>
      Expr.jnz (Arg.var cP.fst) (Expr.ret (Arg.var rP.fst, ())) (
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var outHdrPtr) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outHdrPtr, Arg.imm 8#64, ())) fun a1 =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nPolys)) (Arg.var a1.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outHdrPtr, Arg.imm 16#64, ())) fun a2 =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nPolys)) (Arg.var a2.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outHdrPtr, Arg.imm 24#64, ())) fun a3 =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nPolys)) (Arg.var a3.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outHdrPtr, Arg.imm 32#64, ())) fun a4 =>
      Expr.store (t := i64) (Arg.var nh) (Arg.var a4.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outHdrPtr, Arg.imm 40#64, ())) fun a5 =>
      Expr.store (t := i64) (Arg.imm 1#64) (Arg.var a5.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outHdrPtr, Arg.imm 48#64, ())) fun a6 =>
      Expr.store (t := i64) (Arg.imm 1#64) (Arg.var a6.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outHdrPtr, Arg.imm 56#64, ())) fun a7 =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var a7.fst) (
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vk_check_shell_wf"
        (Arg.var outHdrPtr, Arg.var outBufsPtr, ()) fun rW =>
      Expr.ret (Arg.var rW.fst, ()))))))))))) mlP := by
  let rRad := (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsP ⋆
    array64 sPtr sWsP ⋆ array64 fPtr fWsP ⋆ array64 lPtr lWsP) ⋆ Eq mStat
  have hStatW : (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      (array64 (workPtr + 32#64) midWs ⋆ array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 outHdrPtr hWs1 ⋆ array64 vPtr vWs1 ⋆ R)) mStat := by fperm hStat
  have hStatOb : (array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆ array64 outHdrPtr hWs1 ⋆
         array64 vPtr vWs1 ⋆ R)) mStat := by
    fperm hStat
  have hStatV : (array64 vPtr vWs1 ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆ array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆ array64 outHdrPtr hWs1 ⋆ R)) mStat := by
    fperm hStat
  apply wp_call_of_spec; apply hPairRad; dsimp only [vals, Arg.val]
  refine ⟨vPtr, sPtr, fPtr, lPtr, hPtr, auxPtr, vWs1, sWsP, fWsP, lWsP, heWsP, auxCap, caps.heCap,
    rRad, by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega,
    by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega, hnhLe, hHC, hAux56, hHeLP,
    by fperm hmP, fun mR hmR => ?_, fun rcP heWsP' mP hRcP hHeLP' _ hmPair _ _ => ?_⟩
  · have hmS : (array64 sPtr sWsP ⋆ (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsP ⋆
        array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆ Eq mStat)) mR := by fperm hmR
    have hmF : (array64 fPtr fWsP ⋆ (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsP ⋆
        array64 sPtr sWsP ⋆ array64 lPtr lWsP ⋆ Eq mStat)) mR := by fperm hmR
    have hmL : (array64 lPtr lWsP ⋆ (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsP ⋆
        array64 sPtr sWsP ⋆ array64 fPtr fWsP ⋆ Eq mStat)) mR := by fperm hmR
    refine ⟨vkPoly_load_eq hmR (vkPoly_load_arr_idx 2 (by simp) hStatW),
      vkPoly_load_eq hmR (vkPoly_load_arr_idx 3 (by simp) hStatW),
      vkPoly_load_eq hmR (vkPoly_load_arr_base (by simp) hStatOb),
      vkPoly_load_eq hmR (vkPoly_load_arr_idx 2 (by simp) hStatOb),
      vkPoly_load_eq hmR (vkPoly_load_arr_idx 4 (by simp) hStatOb),
      vkPoly_load_eq hmR (vkPoly_load_arr_idx 6 (by simp) hStatOb),
      vkPoly_load_eq hmR (vkPoly_load_arr_idx 8 (by simp) hStatOb),
      by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega,
      by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega,
      by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega,
      by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega,
      fun i hi => by
        rw [vkPoly_bv64_ofNat_toNat (by omega)] at hi
        exact vkPoly_load_eq hmR (pf_load_arr i (by omega) hStatV),
      fun i hi => by
        rw [vkPoly_bv64_ofNat_toNat (by omega)] at hi; exact pf_load_arr i (by omega) hmS,
      fun i hi => by
        rw [vkPoly_bv64_ofNat_toNat (by omega)] at hi; exact pf_load_arr i (by omega) hmF,
      fun i hi => by
        rw [vkPoly_bv64_ofNat_toNat (by omega)] at hi; exact pf_load_arr i (by omega) hmL⟩
  · have hmP' : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsP ⋆
        VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP ⋆ array64 fPtr fWsP ⋆
        array64 lPtr lWsP ⋆ array64 hPtr heWsP' ⋆ Eq mStat) mP := by fperm hmPair
    apply pf_wp_cmp_jnz
    · intro hcNe1
      have hA := vkPoly_sep_eq_weaken hStat (by fperm hmP' :
        ((VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsP ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
          array64 sPtr sWsP ⋆ array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆
          array64 hPtr heWsP') ⋆ Eq mStat) mP)
      exact hQ rcP _ mP
        (by rcases hRcP with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl)))
        (pf_pack_shell hFv56 hAux56 hMidL hVC hSC hFC hLC hHC hFvLP hhL1 hvL1 hSLP hFLP hLLP hHeLP'
          (by fperm hA)) (fun h0 => by omega) (fun h1 => absurd h1 (vkPoly_ne_true hcNe1))
    intro _
    have hmHdr0 : (array64 outHdrPtr hWs1 ⋆
        (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
         array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
         array64 fvPtr fvWsP ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
         array64 outBufsPtr
           [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
           , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
           , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 vPtr vWs1 ⋆ array64 sPtr sWsP ⋆ array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆
         array64 hPtr heWsP' ⋆ R)) mP := by
      have h := vkPoly_sep_eq_weaken hStat (by fperm hmP' :
        ((VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsP ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
          array64 sPtr sWsP ⋆ array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆
          array64 hPtr heWsP') ⋆ Eq mStat) mP)
      fperm h
    have ⟨hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7, hmFinPack, hShRoFin⟩ :=
      pf_hdr_write8 (npBv := BitVec.ofNat 64 nPolys) (nhBv := nh) (nv := nv)
        hFv56 hAux56 hMidL hVC hSC hFC hLC hHC hFvLP hhL1 hvL1 hSLP hFLP hLLP hHeLP'
        hNvCap (by rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact hNpLeS)
        (by rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact hNpLeF)
        (by rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact hNpLeL) hnhLe hmHdr0
    apply vkPoly_wp_store64 hH0; apply pf_add_vi; dsimp only; apply vkPoly_wp_store64 hH1
    apply pf_add_vi; dsimp only; apply vkPoly_wp_store64 hH2; apply pf_add_vi; dsimp only
    apply vkPoly_wp_store64 hH3; apply pf_add_vi; dsimp only; apply vkPoly_wp_store64 hH4
    apply pf_add_vi; dsimp only; apply vkPoly_wp_store64 hH5; apply pf_add_vi; dsimp only
    apply vkPoly_wp_store64 hH6; apply pf_add_vi; dsimp only; apply vkPoly_wp_store64 hH7
    apply wp_call_of_spec; apply hWf; dsimp only [vals, Arg.val]
    refine ⟨_, caps, hShRoFin, fun rcW hRcW hWfIff => ?_⟩
    exact hQ rcW _ _ (by rcases hRcW with rfl | rfl; · exact Or.inl rfl
                         exact Or.inr (Or.inr (Or.inr rfl)))
      hmFinPack (fun h0 => by omega) (fun h1 => (hWfIff.mp h1).1)

private theorem pf_hom4_ro_lift {limPtr pvPtr : BitVec 64} {limbs : List Nat}
    {nums : Fin 4 → PbtNumModel} {P : Mem 64 → Prop} {mStat : Mem 64}
    (hLim : VkPolyU64RoArrayAt limPtr limbs mStat) (hN : VkPolyPbtNum4ModelRoAt pvPtr nums mStat) :
    ∀ mR, (P ⋆ Eq mStat) mR →
      VkPolyU64RoArrayAt limPtr limbs mR ∧ VkPolyPbtNum4ModelRoAt pvPtr nums mR := fun _ hmR =>
  ⟨⟨hLim.1, fun i hi => let ⟨hb, hl⟩ := hLim.2 i hi; ⟨hb, vkPoly_load_eq hmR hl⟩⟩,
   fun j => let ⟨u0, u1, u2, u3, l0, l1, l2, l3⟩ := hN j
     ⟨u0, u1, u2, u3, vkPoly_load_eq hmR l0, vkPoly_load_eq hmR l1,
      vkPoly_load_eq hmR l2, vkPoly_load_eq hmR l3⟩⟩

private theorem pf_hom4_err_rc {rc : BitVec 64} (hRc : rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64)
    (hNe : liftCmp (fun {_} => CmpOp.ne.evalBits) CmpOp.ne.evalBool i64 rc 1 = true) :
    rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64 := by
  rcases hRc with rfl | rfl | rfl
  · exact absurd rfl (vkPoly_ne_true hNe)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ## 3. `54`: `brep_vk_pbt_polys_to_shell_wp` -/

public theorem brep_vk_pbt_polys_to_shell_wp (Γ : Env)
    (hEq : Γ.Has "brep_vk_hom_pt_eq" brepVkHomPtEqSpec)
    (hPairRad : Γ.Has "brep_vk_pair_twins_radial" brepVkPairTwinsRadialSpec)
    (hWf : Γ.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec)
    (hDec4 : Γ.Has "brep_vk_decode_pbt_hom4" brepVkDecodePbtHom4Spec)
    (hColl : Γ.Has "brep_vk_pbt_collect_verts" brepVkPbtCollectVertsSpec)
    (hSplit : Γ.Has "brep_vk_pbt_split_edge" brepVkPbtSplitEdgeSpec) :
    ∀ xs m Q X, brepVkPbtPolysToShellSpec xs m Q X →
      Func.wp Γ brep_vk_pbt_polys_to_shell.body xs m Q X := by
  dsimp only [brep_vk_pbt_polys_to_shell]
  rintro ⟨pinPtr, workPtr, outBufsPtr, outHdrPtr, ⟨⟩⟩ m Q X ⟨nPolys, fvCap, auxCap, caps, R,
    hm0, hRoR, hQ⟩
  have hPinRo0 : VkPolyPbtInRoAt pinPtr nPolys m := by
    obtain ⟨m1, mR, hu, hd, _, hRm⟩ := sep_iff.mp hm0
    exact pf_pbtIn_frame (sep_iff.mpr ⟨m1, mR, hu, hd, rfl, rfl⟩) (hRoR mR hRm)
  have ⟨lsC0, lfC0, llC0, hSC56, hFC56, hLC56⟩ := pf_ob_caps_ro hm0
  rcases hPinRo0 with ⟨_, _, _, _, _, _, _, _, _, _, hNp56, _, _, _, _, _, _, _, lPoN0, _, _, _, _⟩
  dsimp only [Func.wp]
  apply pf_add_vi; apply vkPoly_wp_load64 lPoN0
  apply pf_wp_cmp_jnz; · { intro _; exact pf_fail_init (Or.inl rfl) (fun _ => rfl) hm0 hQ }
  intro hcNpNz
  have hNpGe1 : 1 ≤ nPolys := by
    cases h : nPolys with
    | zero => exact absurd (by subst h; rfl) (vkPoly_eq_false hcNpNz)
    | succ k => exact Nat.succ_pos k
  have hFail5Init : Q (5#64, ()) m := pf_fail_init (Or.inr rfl) (fun h0 => by omega) hm0 hQ
  apply pf_wp_cmp_jnz; · { intro _; exact hFail5Init }
  intro hcNpMax; apply pf_add_vi; apply vkPoly_wp_load64 lfC0
  apply pf_wp_cmp_vv_jnz; · { intro _; exact hFail5Init }
  intro hcNpF; apply pf_add_vi; apply vkPoly_wp_load64 lsC0
  apply pf_wp_cmp_vv_jnz; · { intro _; exact hFail5Init }
  intro hcNpS; apply pf_add_vi; apply vkPoly_wp_load64 llC0
  apply pf_wp_cmp_vv_jnz; · { intro _; exact hFail5Init }
  intro hcNpL
  rcases pf_np_bounds hNp56 hSC56 hFC56 hLC56 hcNpMax hcNpF hcNpS hcNpL with
    ⟨hNpMax, hNpLeF, hNpLeS, hNpLeL⟩
  -- Call `brep_vk_pbt_collect_verts`
  apply wp_call_of_spec; apply hColl
  refine ⟨nPolys, fvCap, auxCap, caps, R, hNpGe1, hNpMax, hm0, hRoR,
    fun rcCv shV m1 hRcCv hm1 hCvOk => ?_⟩
  dsimp only [Arg.val] at hm1
  apply pf_wp_cmp_jnz
  · intro hcNe1
    exact hQ rcCv shV m1 (pf_cv_err_rc hRcCv) hm1 (fun h0 => by omega)
      (fun h1 => absurd h1 (vkPoly_ne_true hcNe1))
  intro hcCv1
  have hNvCap : shV.hdr.nVerts ≤ caps.vCap := hCvOk (vkPoly_ne_false hcCv1)
  rcases pf_unpack_post_cv hNvCap hRoR hm1 with
    ⟨fvPtr, auxPtr, vPtr, sPtr, fPtr, lPtr, hPtr, midWs, hWs1, vWs1, sWs1, fWs1, lWs1, heWs1,
     fvWs1, mStat, hFv56, hAux56, hMidL, hVC, hSC, hFC, hLC, hHC, hhL1, hvL1, hsL1, hfL1, hlL1,
     hheL1, hFvL1, hStat, hmSt1, lvP, lvC, lsP, lfP, llP, lhP, lhC, lfvP, lfvC, lAuxP, lAuxC, lnvH,
     hPinStat, hVRoStat⟩
  rcases hPinStat with ⟨limPtr, pvPtr, plPtr, poPtr, lLen, pNv, pNpl, hl56, hv56, hpl56, _,
    lLimP, lLimL, lPvP, lPvN, lPlP, lPlN, lPoP, _, hLimLds, hPvLds, hPlLds, hPoLds⟩
  rcases pf_u64Ro_of_loads (by omega) hLimLds with ⟨limbs, hLimLen, hLimRo⟩
  have hPackErr := pf_pack_err hNpGe1 hFv56 hAux56 hMidL hVC hSC hFC hLC hHC hhL1 hvL1 hStat hQ
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt1 lnvH)
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt1 lLimP)
  apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt1 lLimL)
  -- Main polygon loop `while (p < np)`
  floop_inv (inv := fun (nh, p, ()) ml => p.toNat ≤ nPolys ∧ nh.toNat ≤ caps.heCap ∧
      ∃ fvWs sWs fWs lWs heWs : List (BitVec 64),
        fvWs.length = fvCap ∧ sWs.length = 8 * caps.sCap ∧ fWs.length = 4 * caps.fCap ∧
        lWs.length = 4 * caps.lCap ∧ heWs.length = 6 * caps.heCap ∧
        (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWs ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
         array64 sPtr sWs ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆
         Eq mStat) ml)
    (μ := fun (_, p, ()) => nPolys - p.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.zero_le _, fvWs1, sWs1, fWs1, lWs1, heWs1,
      hFvL1, hsL1, hfL1, hlL1, hheL1, hmSt1⟩
  rename_i mlP ihP hpLe hnhLe fvWsP sWsP fWsP lWsP heWsP hFvLP hSLP hFLP hLLP hHeLP hmP
  constructor
  · intro hcPLt; dsimp only [Arg.val] at hcPLt
    have hpLt : p.toNat < nPolys := by
      have := vkPoly_ult_true hcPLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    rcases hPoLds (8 * p.toNat) (by omega) with ⟨pidBv, lpid⟩
    rcases hPoLds (8 * p.toNat + 1) (by omega) with ⟨vsBv, lvs⟩
    rcases hPoLds (8 * p.toNat + 2) (by omega) with ⟨vcBv, lvc⟩
    rcases hPoLds (8 * p.toNat + 4) (by omega) with ⟨fidBv, lfid⟩
    rcases hPoLds (8 * p.toNat + 5) (by omega) with ⟨flpBv, lflp⟩
    have hPo0 : poPtr + p * 64 = poPtr + BitVec.ofNat 64 (8 * (8 * p.toNat)) := by
      rw [pf_mul_stride]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      show (64 * p.toNat) % 2 ^ 64 = (8 * (8 * p.toNat)) % 2 ^ 64; congr 1; omega
    have hPoOff : ∀ (c : Nat) (o : BitVec 64), o.toNat = 8 * c →
        poPtr + p * 64 + o = poPtr + BitVec.ofNat 64 (8 * (8 * p.toNat + c)) := fun c o ho => by
      rw [hPo0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho]; omega
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lPoP)
    apply pf_mul_vi; apply pf_add_vv
    apply vkPoly_wp_load64 (vkPoly_load_eq hmP (by rw [hPo0]; exact lpid))
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lPlN)
    apply pf_wp_cmp_vv_jnz
    · intro _; exact hPackErr 6#64 fvWsP sWsP fWsP lWsP heWsP mlP (Or.inr (Or.inr rfl))
        hFvLP hSLP hFLP hLLP hHeLP hmP
    intro hcPidLt
    have hPidLt : pidBv.toNat < pNpl := by
      have := vkPoly_uge_false hcPidLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
    have ⟨plNums, hPl4Ro⟩ := pf_num4_ro hPidLt hPlLds
    let rPl := array64 fvPtr fvWsP ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP ⋆
      array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆ array64 hPtr heWsP
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lPlP)
    apply pf_mul_vi; apply pf_add_vv
    intro Jpm ⟨hJpm, _⟩
    suffices hPm : ∀ pm : BitVec 64, Jpm.1 (pm, ()) mlP by
      apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lPoP)
      apply pf_mul_vi; apply pf_add_vv; apply pf_add_vi
      apply vkPoly_wp_load64 (vkPoly_load_eq hmP (by rw [hPoOff 5 40 rfl]; exact lflp))
      exact ⟨fun _ => hPm 2#64, fun _ => hPm 1#64⟩
    intro pm; apply hJpm; clear hJpm; dsimp only
    apply pf_add_vi; dsimp only
    apply wp_call_of_spec; apply hDec4; dsimp only [vals, Arg.val]
    refine ⟨limbs, plNums, rPl ⋆ Eq mStat, by rw [hLimLen, vkPoly_bv64_ofNat_toNat (by omega)],
      by fperm hmP, pf_hom4_ro_lift hLimRo hPl4Ro, fun rcPl mD hRcPl hmDBuf _ _ => ?_⟩
    apply pf_wp_cmp_jnz
    · intro hcNe1; exact hPackErr rcPl fvWsP sWsP fWsP lWsP heWsP mD (pf_hom4_err_rc hRcPl hcNe1)
        hFvLP hSLP hFLP hLLP hHeLP (by fperm hmDBuf)
    intro _
    have ⟨spa, spb, spc, spd, hmCand⟩ := pf_buf4_unpack hmDBuf
    let rSurf := (array64 (workPtr + 96#64) [spa, spb, spc, spd] ⋆ array64 fvPtr fvWsP ⋆
      VkPolyWordsBuf auxPtr auxCap ⋆ array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆
      array64 hPtr heWsP) ⋆ Eq mStat
    have hmS0 : (array64 sPtr sWsP ⋆ rSurf) mD := by fperm hmCand
    have hLdCand : ∀ {ws m0}, (array64 sPtr ws ⋆ rSurf) m0 →
        loadVal m0 i64 (workPtr + 96#64) = some spa ∧
        loadVal m0 i64 (workPtr + 104#64) = some spb ∧
        loadVal m0 i64 (workPtr + 112#64) = some spc ∧
        loadVal m0 i64 (workPtr + 120#64) = some spd :=
      fun {ws m0} h0 => by
        have hC : (array64 (workPtr + 96#64) [spa, spb, spc, spd] ⋆
            (array64 sPtr ws ⋆ array64 fvPtr fvWsP ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
             array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆ array64 hPtr heWsP ⋆ Eq mStat)) m0 := by
          fperm h0
        exact ⟨pf_cand_load_off 0 (by decide) hC, pf_cand_load_off 1 (by decide) hC,
          pf_cand_load_off 2 (by decide) hC, pf_cand_load_off 3 (by decide) hC⟩
    rcases vkPoly_st0 p 8 0#64 (by decide) (by omega) hmS0 with ⟨hs0, hmS1⟩
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS0 lsP); apply pf_mul_vi
    apply pf_add_vv; apply vkPoly_wp_store64 hs0
    rcases vkPoly_stOff p 8 1 spa (by decide) (by simp [hSLP]; omega) hmS1 with ⟨hs1, hmS2⟩
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS1 lsP); apply pf_mul_vi
    apply pf_add_vv; apply pf_add_vi; apply vkPoly_wp_load64 (hLdCand hmS1).1
    apply pf_add_vi; apply vkPoly_wp_store64 hs1
    rcases vkPoly_stOff p 8 2 spb (by decide) (by simp [hSLP]; omega) hmS2 with ⟨hs2, hmS3⟩
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS2 lsP); apply pf_mul_vi
    apply pf_add_vv; apply pf_add_vi; apply vkPoly_wp_load64 (hLdCand hmS2).2.1
    apply pf_add_vi; apply vkPoly_wp_store64 hs2
    rcases vkPoly_stOff p 8 3 spc (by decide) (by simp [hSLP]; omega) hmS3 with ⟨hs3, hmS4⟩
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS3 lsP); apply pf_mul_vi
    apply pf_add_vv; apply pf_add_vi; apply vkPoly_wp_load64 (hLdCand hmS3).2.2.1
    apply pf_add_vi; apply vkPoly_wp_store64 hs3
    rcases vkPoly_stOff p 8 4 spd (by decide) (by simp [hSLP]; omega) hmS4 with ⟨hs4, hmS5⟩
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS4 lsP); apply pf_mul_vi
    apply pf_add_vv; apply pf_add_vi; apply vkPoly_wp_load64 (hLdCand hmS4).2.2.2
    apply pf_add_vi; apply vkPoly_wp_store64 hs4
    rcases vkPoly_stOff p 8 5 1#64 (by decide) (by simp [hSLP]; omega) hmS5 with ⟨hs5, hmS6⟩
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS5 lsP); apply pf_mul_vi
    apply pf_add_vv; apply pf_add_vi; apply vkPoly_wp_store64 hs5
    rcases vkPoly_stOff p 8 6 0#64 (by decide) (by simp [hSLP]; omega) hmS6 with ⟨hs6, hmS7⟩
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS6 lsP); apply pf_mul_vi
    apply pf_add_vv; apply pf_add_vi; apply vkPoly_wp_store64 hs6
    rcases vkPoly_stOff p 8 7 fidBv (by decide) (by simp [hSLP]; omega) hmS7 with ⟨hs7, hmS8⟩
    apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS7 lsP); apply pf_mul_vi
    apply pf_add_vv; apply pf_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS7 lPoP)
    apply pf_mul_vi; dsimp only; apply pf_add_vv; dsimp only; apply pf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq2 hmS7 (by rw [hPoOff 4 32 rfl]; exact lfid))
    apply pf_add_vi; apply vkPoly_wp_store64 hs7
    let sWsP' := (((((((sWsP.set (8 * p.toNat) 0#64).set (8 * p.toNat + 1) spa).set
      (8 * p.toNat + 2) spb).set (8 * p.toNat + 3) spc).set (8 * p.toNat + 4) spd).set
      (8 * p.toNat + 5) 1#64).set (8 * p.toNat + 6) 0#64).set (8 * p.toNat + 7) fidBv
    have hSL' : sWsP'.length = 8 * caps.sCap := by simp [sWsP', hSLP]
    let mSFin := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem mD
      i64 (sPtr + p * 64) 0#64) i64 (sPtr + p * 64 + 8) spa) i64 (sPtr + p * 64 + 16) spb)
      i64 (sPtr + p * 64 + 24) spc) i64 (sPtr + p * 64 + 32) spd) i64 (sPtr + p * 64 + 40) 1#64)
      i64 (sPtr + p * 64 + 48) 0#64) i64 (sPtr + p * 64 + 56) fidBv
    have hmSFin : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsP ⋆
        VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆ array64 fPtr fWsP ⋆
        array64 lPtr lWsP ⋆ array64 hPtr heWsP ⋆ Eq mStat) mSFin := by
      have h := pf_cand_to_buf (by fperm hmS8 :
        (array64 (workPtr + 96#64) [spa, spb, spc, spd] ⋆
          (array64 fvPtr fvWsP ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆
           array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆ array64 hPtr heWsP ⋆ Eq mStat)) mSFin)
      fperm h
    -- Load `vs`, `vc` and validate bounds
    apply pf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSFin lPoP)
    apply pf_mul_vi; dsimp only; apply pf_add_vv; dsimp only; apply pf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmSFin (by rw [hPoOff 1 8 rfl]; exact lvs))
    apply pf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSFin lPoP)
    apply pf_mul_vi; dsimp only; apply pf_add_vv; dsimp only; apply pf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmSFin (by rw [hPoOff 2 16 rfl]; exact lvc))
    have hErr6S : Q (6#64, ()) mSFin := hPackErr 6#64 fvWsP sWsP' fWsP lWsP heWsP mSFin
      (Or.inr (Or.inr rfl)) hFvLP hSL' hFLP hLLP hHeLP hmSFin
    apply pf_wp_cmp_jnz; · { intro _; exact hErr6S }
    intro hcVcGe3; apply pf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSFin lPvN)
    apply pf_wp_cmp_vv_jnz; · { intro _; exact hErr6S }
    intro hcVsLe; apply pf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSFin lPvN)
    apply pf_sub_vv; dsimp only; apply pf_wp_cmp_vv_jnz; · { intro _; exact hErr6S }
    intro hcVcFit; apply pf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSFin lfvC)
    apply pf_wp_cmp_vv_jnz
    · intro _; exact hPackErr 5#64 fvWsP sWsP' fWsP lWsP heWsP mSFin (Or.inr (Or.inl rfl))
        hFvLP hSL' hFLP hLLP hHeLP hmSFin
    intro hcVcFv
    rcases pf_vc_bounds hv56 hFv56 hcVcGe3 hcVsLe hcVcFit hcVcFv with
      ⟨hVcGe3, hVsLe, hVcFit, hVcLeFv⟩
    -- Sub-loop 1: map poly verts into `work->face_verts[k]` (`< shV.hdr.nVerts`)
    floop_inv (inv := fun (k, ()) mlK => k.toNat ≤ vcBv.toNat ∧
        ∃ fvWsK : List (BitVec 64), fvWsK.length = fvCap ∧
          (∀ j, j < k.toNat → (fvWsK.getD j 0#64).toNat < shV.hdr.nVerts) ∧
          (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsK ⋆
           VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆ array64 fPtr fWsP ⋆
           array64 lPtr lWsP ⋆ array64 hPtr heWsP ⋆ Eq mStat) mlK)
      (μ := fun (k, ()) => vcBv.toNat - k.toNat)
    · fjump
      exact ⟨Nat.zero_le _, fvWsP, hFvLP, fun _ h => False.elim (Nat.not_lt_zero _ h), hmSFin⟩
    rename_i mlK ihK hkLe fvWsK hFvLK hFvOkK hmK
    constructor
    · intro hcKLt; dsimp only [Arg.val] at hcKLt
      have hkLt : k.toNat < vcBv.toNat := vkPoly_ult_true hcKLt
      intro Jsk ⟨hJsk, _⟩
      suffices hSk : ∀ srcK : BitVec 64, srcK.toNat < vcBv.toNat → Jsk.1 (srcK, ()) mlK by
        apply pf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmK lPoP)
        apply pf_mul_vi; dsimp only; apply pf_add_vv; dsimp only; apply pf_add_vi; dsimp only
        apply vkPoly_wp_load64 (vkPoly_load_eq hmK (by rw [hPoOff 5 40 rfl]; exact lflp))
        apply pf_wp_cmp_jnz
        · intro _; apply pf_sub_vi; dsimp only; apply pf_sub_vv; dsimp only
          have hSub1 : (vcBv - 1).toNat = vcBv.toNat - 1 :=
            vkPoly_bv64_sub_toNat (by show 1 ≤ vcBv.toNat; omega)
          have hSub2 : (vcBv - 1 - k).toNat = vcBv.toNat - 1 - k.toNat := by
            rw [vkPoly_bv64_sub_toNat (by omega), hSub1]
          exact hSk (vcBv - 1 - k) (by rw [hSub2]; omega)
        · intro _; exact hSk k hkLt
      intro srcK hSrcLt; apply hJsk; clear hJsk; dsimp only
      have hIdxLt : (vsBv + srcK).toNat < pNv := by rw [vkPoly_bv64_add_toNat (by omega)]; omega
      have ⟨pvNums, hPv4Ro⟩ := pf_num4_ro hIdxLt hPvLds
      apply pf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmK lPvP)
      apply pf_add_vv; dsimp only; apply pf_mul_vi; dsimp only; apply pf_add_vv; dsimp only
      apply pf_add_vi; dsimp only
      apply wp_call_of_spec; apply hDec4; dsimp only [vals, Arg.val]
      refine ⟨limbs, pvNums,
        (array64 fvPtr fvWsK ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆
        array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆ array64 hPtr heWsP) ⋆ Eq mStat,
        by rw [hLimLen, vkPoly_bv64_ofNat_toNat (by omega)], by fperm hmK,
        pf_hom4_ro_lift hLimRo hPv4Ro, fun rcV mW hRcV hmWBuf _ _ => ?_⟩
      apply pf_wp_cmp_jnz
      · intro hcNe1; exact hPackErr rcV fvWsK sWsP' fWsP lWsP heWsP mW
          (pf_hom4_err_rc hRcV hcNe1) hFvLK hSL' hFLP hLLP hHeLP (by fperm hmWBuf)
      intro _
      have ⟨vx, vy, vz, vw, hmCW⟩ := pf_buf4_unpack hmWBuf
      -- Search `vi < n_verts && found_v == n_verts`
      floop_inv (inv := fun (foundV, vi, ()) mlF => mW = mlF ∧ vi.toNat ≤ shV.hdr.nVerts)
        (μ := fun (_, vi, ()) => shV.hdr.nVerts - vi.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _⟩
      rename_i ihF hviLe
      intro JexF ⟨hJexF, _⟩
      suffices hExitF : JexF.1 () mW by
        apply pf_wp_cmp_vv_jnz
        · intro hcViLt
          have hviLt : vi.toNat < shV.hdr.nVerts := by
            have := vkPoly_ult_true hcViLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this
            exact this
          apply pf_wp_cmp_vv_jnz
          · intro _; intro Jfv ⟨hJfv, _⟩
            have hGoF : ∀ fv', Jfv.1 (fv', ()) mW := fun fv' => hJfv _ mW (by
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              exact ihF (fv', vi + 1, ()) mW (pf_inc_dec hviLt (by omega))
                ⟨rfl, pf_inc_le hviLt (by omega)⟩)
            have hVB := pf_mul_stride vPtr vi 32
            apply vkPoly_wp_load64 (vkPoly_load_eq2 hmCW lvP); apply pf_mul_vi; dsimp only
            apply pf_add_vv; dsimp only; apply pf_add_vi; dsimp only
            apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
            refine ⟨vkPolyDecVert vWs1 vi.toNat, ⟨vx.toInt, vy.toInt, vz.toInt, vw.toInt⟩,
              by rw [hVB]; exact vkPoly_vertRo_frame (by fperm hmCW) (hVRoStat vi.toNat hviLt),
              pf_cand_vertRo hmCW, ?_⟩
            apply pf_wp_cmp_jnz; · { intro _; exact hGoF vi }; · { intro _; exact hGoF foundV }
          · intro _; exact hExitF
        · intro _; exact hExitF
      apply hJexF; clear hJexF; dsimp only
      apply pf_wp_cmp_vv_jnz
      · intro _; exact hPackErr 6#64 fvWsK sWsP' fWsP lWsP heWsP mW (Or.inr (Or.inr rfl))
          hFvLK hSL' hFLP hLLP hHeLP (by have := pf_cand_to_buf hmCW; fperm this)
      intro hcFvLt
      have hFvLtNv : foundV.toNat < shV.hdr.nVerts := by
        have := vkPoly_uge_false hcFvLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
      rcases vkPoly_stFlat k foundV (by omega) (by
        have h := pf_cand_to_buf hmCW; fperm h :
        (array64 fvPtr fvWsK ⋆ (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
          VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆ array64 fPtr fWsP ⋆
          array64 lPtr lWsP ⋆ array64 hPtr heWsP ⋆ Eq mStat)) mW) with ⟨hStFv, hmFv⟩
      apply vkPoly_wp_load64 (vkPoly_load_eq2 hmCW lfvP); apply pf_mul_vi; dsimp only
      apply pf_add_vv; dsimp only; apply vkPoly_wp_store64 hStFv
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have hIncK := vkPoly_bv64_add1_toNat (x := k) (by omega)
      refine ihK (k + 1, ()) _ (pf_inc_dec hkLt (by omega))
        ⟨pf_inc_le hkLt (by omega), fvWsK.set k.toNat foundV, by simp [hFvLK], fun j hj => ?_,
         by fperm hmFv⟩
      rw [hIncK] at hj; by_cases heq : j = k.toNat
      · subst heq; rw [vkPoly_getD_set_self _ (by omega)]; exact hFvLtNv
      · rw [vkPoly_getD_set_ne _ (Ne.symm heq)]; exact hFvOkK j (by omega)
    -- Sub-loop 2: split edges via `brep_vk_pbt_split_edge`
    intro hcKGe; dsimp only [Arg.val] at hcKGe
    have hkEq : k.toNat = vcBv.toNat := by have := vkPoly_ult_false hcKGe; omega
    floop_inv (inv := fun (k2, ll, ()) mlE => k2.toNat ≤ vcBv.toNat ∧ ll.toNat ≤ auxCap ∧
        (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsK ⋆
         VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆ array64 fPtr fWsP ⋆
         array64 lPtr lWsP ⋆ array64 hPtr heWsP ⋆ Eq mStat) mlE)
      (μ := fun (k2, _, ()) => vcBv.toNat - k2.toNat)
    · fjump; exact ⟨Nat.zero_le _, Nat.zero_le _, hmK⟩
    rename_i mlE ihE hk2Le hllLe hmE
    constructor
    · intro hcK2Lt; dsimp only [Arg.val] at hcK2Lt
      have hk2Lt : k2.toNat < vcBv.toNat := vkPoly_ult_true hcK2Lt
      apply pf_add_vi; dsimp only
      intro Jkn ⟨hJkn, _⟩
      suffices hKn : ∀ kn : BitVec 64, kn.toNat < vcBv.toNat → Jkn.1 (kn, ()) mlE by
        apply pf_wp_cmp_vv_jnz; · { intro _; exact hKn 0#64 (by show 0 < vcBv.toNat; omega) }
        intro hcNe; exact hKn (k2 + 1) (pf_next_wrap hk2Lt (by omega) hcNe)
      intro kn hknLt; apply hJkn; clear hJkn; dsimp only
      have hLfv : ∀ (idx : BitVec 64), idx.toNat < vcBv.toNat →
          loadVal mlE i64 (fvPtr + idx * 8) = some (fvWsK.getD idx.toNat 0#64) := fun idx hi =>
        pf_load_stride8 (by omega) (by fperm hmE : (array64 fvPtr fvWsK ⋆
          (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆
           array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆ array64 hPtr heWsP ⋆ Eq mStat)) mlE)
      apply vkPoly_wp_load64 (vkPoly_load_eq hmE lfvP); apply pf_mul_vi; dsimp only
      apply pf_add_vv; dsimp only; apply vkPoly_wp_load64 (hLfv k2 hk2Lt)
      apply vkPoly_wp_load64 (vkPoly_load_eq hmE lfvP); apply pf_mul_vi; dsimp only
      apply pf_add_vv; dsimp only; apply vkPoly_wp_load64 (hLfv kn hknLt)
      intro Jll ⟨hJll, _⟩
      suffices hStepE : ∀ ll' ml', ll'.toNat ≤ auxCap →
          (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsK ⋆
           VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆ array64 fPtr fWsP ⋆
           array64 lPtr lWsP ⋆ array64 hPtr heWsP ⋆ Eq mStat) ml' → Jll.1 (ll', ()) ml' by
        apply pf_wp_cmp_vv_jnz
        · intro _
          apply wp_call_of_spec; apply hSplit; dsimp only [vals, Arg.val]
          refine ⟨auxPtr, vPtr, sPtr, fPtr, lPtr, hPtr, auxCap, caps,
            (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsK ⋆
             array64 sPtr sWsP' ⋆ array64 fPtr fWsP ⋆ array64 lPtr lWsP ⋆
             array64 hPtr heWsP) ⋆ Eq mStat,
            by rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact hNvCap,
            by rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact hFvOkK k2.toNat (by omega),
            by rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact hFvOkK kn.toNat (by omega),
            hllLe, hAux56, by fperm hmE, fun mR hmR => ?_, fun retL mS hRet hmS => ?_⟩
          · exact ⟨vkPoly_load_eq hmR lAuxP, vkPoly_load_eq hmR lAuxC, vkPoly_load_eq hmR lvP,
              vkPoly_load_eq hmR lvC, vkPoly_load_eq hmR lsP, vkPoly_load_eq hmR lfP,
              vkPoly_load_eq hmR llP, vkPoly_load_eq hmR lhP, fun vi hvi =>
                ⟨vkPolyDecVert vWs1 vi,
                  vkPoly_vertRo_frame hmR (hVRoStat vi (by
                    rw [vkPoly_bv64_ofNat_toNat (by omega)] at hvi; exact hvi))⟩⟩
          · apply pf_wp_cmp_jnz
            · intro _; exact hPackErr 5#64 fvWsK sWsP' fWsP lWsP heWsP mS (Or.inr (Or.inl rfl))
                hFvLK hSL' hFLP hLLP hHeLP (by fperm hmS)
            intro hcOkL
            refine hStepE retL mS ?_ (by fperm hmS)
            rcases hRet with rfl | hle
            · exact absurd rfl (vkPoly_eq_false hcOkL)
            · exact hle
        · intro _; exact hStepE ll mlE hllLe hmE
      intro ll' ml' hll' hm'; apply hJll; clear hJll; dsimp only
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ihE (k2 + 1, ll', ()) ml' (pf_inc_dec hk2Lt (by omega))
        ⟨pf_inc_le hk2Lt (by omega), hll', hm'⟩
    -- Edge splitting done: check `ll >= 3` and `nh + ll <= heCap`, store face/loop/hes
    intro _; apply pf_wp_cmp_jnz
    · intro _; exact hPackErr 3#64 fvWsK sWsP' fWsP lWsP heWsP mlE (Or.inl rfl)
        hFvLK hSL' hFLP hLLP hHeLP hmE
    intro hcLlGe3; apply pf_add_vv; dsimp only; apply pf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmE lhC); apply pf_wp_cmp_vv_jnz
    · intro _; exact hPackErr 5#64 fvWsK sWsP' fWsP lWsP heWsP mlE (Or.inr (Or.inl rfl))
        hFvLK hSL' hFLP hLLP hHeLP hmE
    intro hcNhFit; dsimp only [Arg.val] at hcLlGe3
    rcases pf_nh_fit hnhLe (by omega) hHC hcLlGe3 hcNhFit with ⟨hLlGe3, hNhAddN, hNhFit⟩
    let rF := (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsK ⋆
      VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆ array64 lPtr lWsP ⋆
      array64 hPtr heWsP) ⋆ Eq mStat
    apply pf_wp_stFace4_pbt (R := rF) hFLP (by omega) (fun _ _ h0 => vkPoly_load_eq2 h0 lfP)
      (fun _ _ h0 => vkPoly_load_eq2 h0 lPoP)
      (fun _ _ h0 => vkPoly_load_eq2 h0 (by rw [hPoOff 4 32#64 rfl]; exact lfid)) (by fperm hmE)
    intro mF1 hmF1
    let fWsP' := (((fWsP.set (4 * p.toNat) p).set (4 * p.toNat + 1) p).set
      (4 * p.toNat + 2) 1#64).set (4 * p.toNat + 3) fidBv
    let rL := (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsK ⋆
      VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆ array64 fPtr fWsP' ⋆
      array64 hPtr heWsP) ⋆ Eq mStat
    apply pf_wp_stLoop4_pbt (R := rL) hLLP (by omega) (fun _ _ h0 => vkPoly_load_eq2 h0 llP)
      (by fperm hmF1)
    intro mL1 hmL1
    let lWsP' := (((lWsP.set (4 * p.toNat) p).set (4 * p.toNat + 1) nh).set
      (4 * p.toNat + 2) ll).set (4 * p.toNat + 3) 0#64
    obtain ⟨mA, mRestA, huA, hdA, ⟨auxWs, hAuxL, hAuxA⟩, hRestA⟩ := sep_iff.mp (by fperm hmL1 :
      (VkPolyWordsBuf auxPtr auxCap ⋆ (array64 hPtr heWsP ⋆
        ((VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsK ⋆ array64 sPtr sWsP' ⋆
          array64 fPtr fWsP' ⋆ array64 lPtr lWsP') ⋆ Eq mStat))) mL1)
    let rHe := (array64 auxPtr auxWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      array64 fvPtr fvWsK ⋆ array64 sPtr sWsP' ⋆ array64 fPtr fWsP' ⋆ array64 lPtr lWsP') ⋆ Eq mStat
    floop_inv (inv := fun (ei, ()) mlH => ei.toNat ≤ ll.toNat ∧
        ∃ heWsH : List (BitVec 64), heWsH.length = 6 * caps.heCap ∧ (array64 hPtr heWsH ⋆ rHe) mlH)
      (μ := fun (ei, ()) => ll.toNat - ei.toNat)
    · fjump; exact ⟨Nat.zero_le _, heWsP, hHeLP, by
        have h := sep_iff.mpr ⟨mA, mRestA, huA, hdA, hAuxA, hRestA⟩; fperm h⟩
    rename_i mlH ihH heiLe heWsH hHeLH hmH
    constructor
    · intro hcEiLt; dsimp only [Arg.val] at hcEiLt
      have heiLt : ei.toNat < ll.toNat := vkPoly_ult_true hcEiLt
      have hNhEiN : (nh + ei).toNat = nh.toNat + ei.toNat := vkPoly_bv64_add_toNat (by omega)
      apply pf_add_vi; dsimp only; intro Jen ⟨hJen, _⟩
      suffices hKen : ∀ en, en.toNat < ll.toNat → Jen.1 (en, ()) mlH by
        apply pf_wp_cmp_vv_jnz; · { intro _; exact hKen 0#64 (by show 0 < ll.toNat; omega) }
        intro hcNeL; exact hKen (ei + 1) (pf_next_wrap heiLt (by omega) hcNeL)
      intro en henLt; apply hJen; clear hJen; dsimp only; apply pf_sub_vi; dsimp only
      intro Jep ⟨hJep, _⟩
      suffices hKep : ∀ ep, Jep.1 (ep, ()) mlH by
        apply pf_wp_cmp_jnz; · { intro _; apply pf_sub_vi; dsimp only; exact hKep _ }
        intro _; exact hKep _
      intro ep; apply hJep; clear hJep; dsimp only
      have hLoadAux : ∀ (idx : BitVec 64) (ws : List (BitVec 64)) (m0 : Mem 64),
          idx.toNat < ll.toNat → (array64 hPtr ws ⋆ rHe) m0 →
          loadVal m0 i64 (auxPtr + idx * 8#64) = some (auxWs.getD idx.toNat 0#64) :=
        fun idx ws m0 hi h0 => pf_load_stride8 (by omega) (by fperm h0 :
          (array64 auxPtr auxWs ⋆ (array64 hPtr ws ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
            array64 fvPtr fvWsK ⋆ array64 sPtr sWsP' ⋆ array64 fPtr fWsP' ⋆
            array64 lPtr lWsP' ⋆ Eq mStat)) m0)
      apply pf_wp_stHe6 (R := rHe) hHeLH (by rw [hNhEiN]; omega)
        (fun _ _ h0 => vkPoly_load_eq2 h0 lhP) (fun _ _ h0 => vkPoly_load_eq2 h0 lAuxP)
        (hLoadAux ei heWsH mlH heiLt hmH) (fun ws m0 h0 => hLoadAux en ws m0 henLt h0) hmH
      intro mlH1 hmH1; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ihH (ei + 1, ()) mlH1 (pf_inc_dec heiLt (by omega))
        ⟨pf_inc_le heiLt (by omega), _, by simp [hHeLH], hmH1⟩
    intro _; apply pf_add_vv; dsimp only
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have hmRep : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsK ⋆
        VkPolyWordsBuf auxPtr auxCap ⋆ array64 sPtr sWsP' ⋆ array64 fPtr fWsP' ⋆
        array64 lPtr lWsP' ⋆ array64 hPtr heWsH ⋆ Eq mStat) mlH := by
      have h := pf_repack_aux hAuxL (by fperm hmH : (array64 auxPtr auxWs ⋆
        (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 fvPtr fvWsK ⋆ array64 sPtr sWsP' ⋆
         array64 fPtr fWsP' ⋆ array64 lPtr lWsP' ⋆ array64 hPtr heWsH ⋆ Eq mStat)) mlH)
      fperm h
    exact ihP (nh + ll, p + 1, ()) mlH (pf_inc_dec hpLt (by omega))
      ⟨pf_inc_le hpLt (by omega), by rw [hNhAddN]; omega, fvWsK, sWsP', fWsP', lWsP', heWsH,
       hFvLK, hSL', by simp [fWsP', hFLP], by simp [lWsP', hLLP], hHeLH, hmRep⟩
  -- Main polygon loop finished: radial-pair twins, write 8-word header, check_shell_wf!
  intro _
  exact pf_wp_p2s_tail hPairRad hWf hNpGe1 hNp56 hFv56 hAux56 hMidL hVC hSC hFC hLC hHC
    hFvLP hhL1 hvL1 hSLP hFLP hLLP hHeLP hNvCap hNpLeS hNpLeF hNpLeL hnhLe hStat hmP hQ

#assert_std3 brep_vk_pbt_polys_to_shell_wp

end LeanQbe.T.Examples.BRep.Proofs
