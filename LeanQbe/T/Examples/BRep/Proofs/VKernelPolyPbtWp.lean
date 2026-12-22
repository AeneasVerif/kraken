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
# FrameCalc V2.10 `PolyBoolTotal` Polys-to-Shell WP Proofs (`45`–`48`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
* `45`: `brep_vk_decode_pbt_num_wp`
* `46`: `brep_vk_pbt_collect_verts_wp`
* `47`: `brep_vk_pbt_split_edge_wp`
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

/-! ## 1. Stepping, Framing, & `VkPolyMatWork` / `VkPolyPbtIn` Helpers -/

private theorem pb_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem pb_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem pb_sub_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem pb_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem pb_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem pb_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem pb_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem pb_udiv_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b ≠ 0#64) (h : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var a, Arg.var b, ())) k) m := ⟨hb, h⟩

private theorem pb_wp_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.imm b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem pb_wp_cmp_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.var b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem pb_wp_cmp_jnz_e {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m)
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.imm b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem pb_wp_cmp_vv_jnz_e {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m)
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.var b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem pb_mul_stride (base idx : BitVec 64) (s : BitVec 64) :
    base + idx * s = base + BitVec.ofNat 64 (s.toNat * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem pb_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem pb_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem pb_load_arr {R : Mem 64 → Prop} {p : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (i : Nat) (hi : i < ws.length) (hm : (array64 p ws ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws.getD i 0#64) := by
  have h0 := vkPoly_array64_load hm hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem pb_pbtIn_frame {A : Mem 64 → Prop} {mR m : Mem 64} {pinPtr : BitVec 64}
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

private theorem pb_u64Ro_of_loads {base : BitVec 64} {n : Nat} {m : Mem 64} (hn : n < 2 ^ 58)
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

private theorem pb_pbtNumRo_of_words {base : BitVec 64} {k : Nat} {m : Mem 64}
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

private theorem pb_cand_split {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyWordsBuf p 4 ⋆ R) m) :
    (VkPolyWordsBuf p 1 ⋆ VkPolyWordsBuf (p + 8#64) 1 ⋆
      VkPolyWordsBuf (p + 16#64) 1 ⋆ VkPolyWordsBuf (p + 24#64) 1 ⋆ R) m := by
  obtain ⟨mC, mR, hu, hdj, ⟨ws, hL, hA⟩, hR⟩ := sep_iff.mp hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hL
  simp only [array64_cons, array64_nil, sep_emp] at hA
  have h8 : p + 8 = p + 8#64 := rfl
  have h16 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h24 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16, h24, h8] at hA
  obtain ⟨m0, m123, hu0, hd0, hc0, h123⟩ := sep_iff.mp hA
  obtain ⟨m1, m23, hu1, hd1, hc1, h23⟩ := sep_iff.mp h123
  obtain ⟨m2, m3, hu2, hd2, hc2, hc3⟩ := sep_iff.mp h23
  have b0 : VkPolyWordsBuf p 1 m0 := ⟨[w0], rfl, by simp [array64_cons, array64_nil, sep_emp, hc0]⟩
  have b1 : VkPolyWordsBuf (p + 8#64) 1 m1 :=
    ⟨[w1], rfl, by simp [array64_cons, array64_nil, sep_emp, hc1]⟩
  have b2 : VkPolyWordsBuf (p + 16#64) 1 m2 :=
    ⟨[w2], rfl, by simp [array64_cons, array64_nil, sep_emp, hc2]⟩
  have b3 : VkPolyWordsBuf (p + 24#64) 1 m3 :=
    ⟨[w3], rfl, by simp [array64_cons, array64_nil, sep_emp, hc3]⟩
  have hAll := sep_iff.mpr ⟨mC, mR, hu, hdj,
    sep_iff.mpr ⟨m0, m123, hu0, hd0, b0,
      sep_iff.mpr ⟨m1, m23, hu1, hd1, b1, sep_iff.mpr ⟨m2, m3, hu2, hd2, b2, b3⟩⟩⟩, hR⟩
  fperm hAll

private theorem pb_cand_merge {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyWordsBuf p 1 ⋆ VkPolyWordsBuf (p + 8#64) 1 ⋆
      VkPolyWordsBuf (p + 16#64) 1 ⋆ VkPolyWordsBuf (p + 24#64) 1 ⋆ R) m) :
    ∃ w0 w1 w2 w3 : BitVec 64, (array64 p [w0, w1, w2, w3] ⋆ R) m := by
  have h0 : (VkPolyWordsBuf p 1 ⋆ (VkPolyWordsBuf (p + 8#64) 1 ⋆
      (VkPolyWordsBuf (p + 16#64) 1 ⋆ (VkPolyWordsBuf (p + 24#64) 1 ⋆ R)))) m := by fperm hm
  obtain ⟨m0, r0, hu0, hd0, ⟨ws0, hl0, ha0⟩, hr0⟩ := sep_iff.mp h0
  obtain ⟨m1, r1, hu1, hd1, ⟨ws1, hl1, ha1⟩, hr1⟩ := sep_iff.mp hr0
  obtain ⟨m2, r2, hu2, hd2, ⟨ws2, hl2, ha2⟩, hr2⟩ := sep_iff.mp hr1
  obtain ⟨m3, mR, hu3, hd3, ⟨ws3, hl3, ha3⟩, hR⟩ := sep_iff.mp hr2
  rcases ws0 with _ | ⟨w0, _ | _⟩ <;> simp at hl0
  rcases ws1 with _ | ⟨w1, _ | _⟩ <;> simp at hl1
  rcases ws2 with _ | ⟨w2, _ | _⟩ <;> simp at hl2
  rcases ws3 with _ | ⟨w3, _ | _⟩ <;> simp at hl3
  simp only [array64_cons, array64_nil, sep_emp] at ha0 ha1 ha2 ha3
  have h16 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h24 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hAll := sep_iff.mpr ⟨m0, r0, hu0, hd0, ha0,
    sep_iff.mpr ⟨m1, r1, hu1, hd1, ha1,
      sep_iff.mpr ⟨m2, r2, hu2, hd2, ha2, sep_iff.mpr ⟨m3, mR, hu3, hd3, ha3, hR⟩⟩⟩⟩
  refine ⟨w0, w1, w2, w3, ?_⟩
  simp only [array64_cons, array64_nil, sep_emp, h16, h24]; fperm hAll

private theorem pb_cand_to_buf {p : BitVec 64} {w0 w1 w2 w3 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p [w0, w1, w2, w3] ⋆ R) m) :
    (VkPolyWordsBuf p 4 ⋆ R) m :=
  sep_mono (fun _ h => ⟨[w0, w1, w2, w3], rfl, h⟩) hm

private theorem pb_vertRo_of_array64 {vPtr : BitVec 64} {vWs : List (BitVec 64)}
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

private theorem pb_cand_vertRo {p : BitVec 64} {w0 w1 w2 w3 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p [w0, w1, w2, w3] ⋆ R) m) :
    VkPolyVertRoAt p ⟨w0.toInt, w1.toInt, w2.toInt, w3.toInt⟩ m := by
  have h := pb_vertRo_of_array64 (vi := 0) (by simp) hm
  simp only [Nat.mul_zero, BitVec.add_zero, vkPolyDecVert, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some] at h
  exact h

private theorem pb_work_split_cand {workPtr : BitVec 64} {fvCap auxCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ R) m) :
    ∃ (fvPtr auxPtr : BitVec 64) (midWs : List (BitVec 64)),
      fvCap < 2 ^ 56 ∧ auxCap < 2 ^ 56 ∧ midWs.length = 8 ∧
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
       VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ R) m := by
  obtain ⟨mW, mR, hu, hdj, ⟨fvPtr, auxPtr, tmpWs, hFv56, hAux56, hTL, hmW⟩, hR⟩ := sep_iff.mp hm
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
  have hAll : (array64 (workPtr + 96#64) (tmpWs.drop 8) ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) (tmpWs.take 8) ⋆ VkPolyWordsBuf fvPtr fvCap ⋆
       VkPolyWordsBuf auxPtr auxCap ⋆ R)) m := by
    have h := sep_iff.mpr ⟨mW, mR, hu, hdj, hmW, hR⟩; fperm h
  obtain ⟨mC, mRest, huC, hdC, hC, hRest⟩ := sep_iff.mp hAll
  have hCB : VkPolyWordsBuf (workPtr + 96#64) 4 mC := ⟨tmpWs.drop 8, by simp [hTL], hC⟩
  have hFin := sep_iff.mpr ⟨mC, mRest, huC, hdC, hCB, hRest⟩
  exact ⟨fvPtr, auxPtr, tmpWs.take 8, hFv56, hAux56, by simp [hTL], by fperm hFin⟩

private theorem pb_work_merge_cand {workPtr fvPtr auxPtr : BitVec 64} {fvCap auxCap : Nat}
    {midWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hFv56 : fvCap < 2 ^ 56) (hAux56 : auxCap < 2 ^ 56) (hMidL : midWs.length = 8)
    (hm : (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ R) m) :
    (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ R) m := by
  have h0 : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf fvPtr fvCap ⋆
       VkPolyWordsBuf auxPtr auxCap ⋆ R)) m := by fperm hm
  obtain ⟨mC, mRest, huC, hdC, ⟨cWs, hcL, hC⟩, hRest⟩ := sep_iff.mp h0
  have hAll := sep_iff.mpr ⟨mC, mRest, huC, hdC, hC, hRest⟩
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
  have h1 : (((array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      (array64 (workPtr + 32#64) midWs ⋆ array64 (workPtr + 96#64) cWs)) ⋆
      VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap) ⋆ R) m := by fperm hAll
  rw [hM1, hM2] at h1
  obtain ⟨mW, mR, hu, hd, hW, hR⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨mW, mR, hu, hd,
    ⟨fvPtr, auxPtr, midWs ++ cWs, hFv56, hAux56, by simp [hMidL, hcL], hW⟩, hR⟩

private theorem pb_gcd_gt1_ne0 {a b : BitVec 64}
    (hc : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofNat 64 (vkPolyGcdNat a.toNat b.toNat)) 1#64 = true) :
    BitVec.ofNat 64 (vkPolyGcdNat a.toNat b.toNat) ≠ 0#64 := by
  have h1 := vkPoly_ugt_true hc; rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
  intro h0; rw [h0] at h1; exact Nat.not_lt_zero _ h1

/-! ## 2. `45`: `brep_vk_decode_pbt_num_wp` -/

public theorem brep_vk_decode_pbt_num_wp (Γ : Env) :
    ∀ xs m Q X, brepVkDecodePbtNumSpec xs m Q X →
      Func.wp Γ brep_vk_decode_pbt_num.body xs m Q X := by
  dsimp only [brep_vk_decode_pbt_num]
  rintro ⟨limbsPtr, llenBv, nPtr, outPtr, ⟨⟩⟩ m Q X ⟨limbs, num, R, hLen, hm0, hRoR, hQ⟩
  have hFail6 : Q (6#64, ()) m := hQ 6#64 m (Or.inr (Or.inr rfl)) hm0
  have hFail5 : Q (5#64, ()) m := hQ 5#64 m (Or.inr (Or.inl rfl)) hm0
  have ⟨hLimbRo, hNumRo⟩ : VkPolyU64RoArrayAt limbsPtr limbs m ∧ VkPolyPbtNumRoAt nPtr num m := by
    obtain ⟨m1, mR, hu, hd, _, hRm⟩ := sep_iff.mp hm0
    have ⟨hL, hN⟩ := hRoR mR hRm
    have hEq : (Eq m1 ⋆ Eq mR) m := sep_iff.mpr ⟨m1, mR, hu, hd, rfl, rfl⟩
    refine ⟨⟨hL.1, fun i hi => let ⟨hb, hl⟩ := hL.2 i hi; ⟨hb, vkPoly_load_eq hEq hl⟩⟩, ?_⟩
    rcases hN with ⟨u0, u1, u2, u3, l0, l1, l2, l3⟩
    exact ⟨u0, u1, u2, u3, vkPoly_load_eq hEq l0, vkPoly_load_eq hEq l1,
      vkPoly_load_eq hEq l2, vkPoly_load_eq hEq l3⟩
  rcases hNumRo with ⟨hOff64, hLen64, hNeg64, _, loff, llen, lneg, _⟩
  dsimp only [Func.wp, brep_vk_decode_pbt_num_body]
  apply vkPoly_wp_load64 loff
  apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 llen
  apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 lneg
  apply pb_wp_cmp_jnz; · (intro _; exact hFail6)
  intro hcLenLe2
  apply pb_wp_cmp_vv_jnz; · (intro _; exact hFail6)
  intro hcOffLe
  apply pb_sub_vv; dsimp only
  apply pb_wp_cmp_vv_jnz; · (intro _; exact hFail6)
  intro hcFit
  apply pb_wp_cmp_jnz; · (intro _; exact hFail6)
  intro _
  have hOffLe : num.off ≤ limbs.length := by
    have := vkPoly_ugt_false hcOffLe; rw [vkPoly_bv64_ofNat_toNat hOff64, ← hLen] at this; omega
  have hSubN : (llenBv - BitVec.ofNat 64 num.off).toNat = limbs.length - num.off := by
    rw [vkPoly_bv64_sub_toNat (by rw [vkPoly_bv64_ofNat_toNat hOff64]; omega),
      vkPoly_bv64_ofNat_toNat hOff64, hLen]
  have hFit : num.len ≤ limbs.length - num.off := by
    have := vkPoly_ugt_false hcFit; rw [vkPoly_bv64_ofNat_toNat hLen64, hSubN] at this; omega
  have hOffB : limbsPtr + BitVec.ofNat 64 num.off * 8 =
      limbsPtr + BitVec.ofNat 64 (8 * num.off) := by
    rw [pb_mul_stride, vkPoly_bv64_ofNat_toNat hOff64]; rfl
  intro Jmag ⟨hJmag, _⟩
  suffices hMag : ∀ mag : BitVec 64, Jmag.1 (mag, ()) m by
    apply pb_wp_cmp_jnz
    · intro hcL1
      have hL1 : num.len = 1 := by
        have h := congrArg BitVec.toNat (vkPoly_eq_true hcL1)
        rw [vkPoly_bv64_ofNat_toNat hLen64] at h; exact h
      have ⟨_, l0⟩ := hLimbRo.2 num.off (by omega)
      apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only
      apply vkPoly_wp_load64 (by rw [hOffB]; exact l0)
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact hMag _
    intro _
    intro Jmag2 ⟨hJmag2, _⟩
    have hM2 : ∀ mag : BitVec 64, Jmag2.1 (mag, ()) m := fun mag => hJmag2 _ m (hMag mag)
    apply pb_wp_cmp_jnz
    · intro hcL2
      have hL2 : num.len = 2 := by
        have h := congrArg BitVec.toNat (vkPoly_eq_true hcL2)
        rw [vkPoly_bv64_ofNat_toNat hLen64] at h; exact h
      have ⟨_, l0⟩ := hLimbRo.2 num.off (by omega)
      have ⟨_, l1⟩ := hLimbRo.2 (num.off + 1) (by omega)
      have hOff1B : limbsPtr + (BitVec.ofNat 64 num.off + 1) * 8 =
          limbsPtr + BitVec.ofNat 64 (8 * (num.off + 1)) := by
        rw [pb_mul_stride, vkPoly_bv64_add1_toNat (by rw [vkPoly_bv64_ofNat_toNat hOff64]; omega),
          vkPoly_bv64_ofNat_toNat hOff64]; rfl
      apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only
      apply vkPoly_wp_load64 (by rw [hOffB]; exact l0)
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply pb_add_vi; dsimp only; apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only
      apply vkPoly_wp_load64 (by rw [hOff1B]; exact l1)
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact hM2 _
    · intro _; exact hM2 0#64
  intro mag; apply hJmag; clear hJmag; dsimp only
  apply pb_wp_cmp_jnz; · (intro _; exact hFail5)
  intro _
  intro Jsv ⟨hJsv, _⟩
  suffices hSv : ∀ sv : BitVec 64, Jsv.1 (sv, ()) m by
    apply pb_wp_cmp_jnz
    · intro _; apply pb_sub_iv; dsimp only; exact hSv _
    · intro _; exact hSv _
  intro sv; apply hJsv; clear hJsv; dsimp only
  obtain ⟨mO, mR, hu, hd, ⟨ws, hWL, hA⟩, hR⟩ := sep_iff.mp hm0
  have ⟨hSt, hm1⟩ := vkPoly_stBase sv (by omega) (sep_iff.mpr ⟨mO, mR, hu, hd, hA, hR⟩)
  apply vkPoly_wp_store64 hSt
  exact hQ 1#64 _ (Or.inl rfl) (sep_mono (fun _ h => ⟨ws.set 0 sv, by simp [hWL], h⟩) hm1)

#assert_std3 brep_vk_decode_pbt_num_wp

/-! ## 3. `46`: `brep_vk_pbt_collect_verts_wp` -/

private theorem pb_cv_unpack {pinPtr workPtr outBufsPtr outHdrPtr : BitVec 64}
    {nPolys fvCap auxCap : Nat} {caps : VkPolyCaps} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkPolyPbtInRoAt pinPtr nPolys mR) :
    ∃ (fvPtr auxPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64)
      (midWs hWs vWs sWs fWs lWs heWs : List (BitVec 64)) (mStat : Mem 64),
      fvCap < 2 ^ 56 ∧ auxCap < 2 ^ 56 ∧ midWs.length = 8 ∧
      caps.vCap < 2 ^ 56 ∧ caps.sCap < 2 ^ 56 ∧ caps.fCap < 2 ^ 56 ∧
      caps.lCap < 2 ^ 56 ∧ caps.heCap < 2 ^ 56 ∧
      hWs.length = 8 ∧ vWs.length = 4 * caps.vCap ∧ sWs.length = 8 * caps.sCap ∧
      fWs.length = 4 * caps.fCap ∧ lWs.length = 4 * caps.lCap ∧ heWs.length = 6 * caps.heCap ∧
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf fvPtr fvCap ⋆
       VkPolyWordsBuf auxPtr auxCap ⋆
       array64 outBufsPtr
         [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
         , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
         , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 outHdrPtr hWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
       array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) mStat ∧
      (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWs ⋆ Eq mStat) m ∧
      loadVal mStat i64 outBufsPtr = some vPtr ∧
      loadVal mStat i64 (outBufsPtr + 8#64) = some (BitVec.ofNat 64 caps.vCap) ∧
      VkPolyPbtInRoAt pinPtr nPolys mStat := by
  have ⟨fvPtr, auxPtr, midWs, hFv56, hAux56, hMidL, hm1⟩ := pb_work_split_cand (by fperm hm :
    (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      (VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R)) m)
  have hm2 : (VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
       VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ R)) m := by fperm hm1
  obtain ⟨mO, mWR, huO, hdO, ⟨_, vPtr, sPtr, fPtr, lPtr, hPtr, hWs, vWs, sWs, fWs, lWs, heWs,
    hVC, hSC, hFC, hLC, hHC, hhL, hvL, hsL, hfL, hlL, hheL, _, hmO⟩, hWR⟩ := sep_iff.mp hm2
  let ob := array64 outBufsPtr
    [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
    , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
    , hPtr, BitVec.ofNat 64 caps.heCap ]
  let rStat := array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
    array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
    ob ⋆ array64 outHdrPtr hWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs ⋆
    array64 hPtr heWs ⋆ R
  obtain ⟨mDyn, mStat, huS, hdS, hmDyn, hStat⟩ := sep_iff.mp (by
    have h := sep_iff.mpr ⟨mO, mWR, huO, hdO, hmO, hWR⟩; fperm h :
    ((VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWs) ⋆ rStat) m)
  have hmSt : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWs ⋆ Eq mStat) m := by
    have h := sep_iff.mpr ⟨mDyn, mStat, huS, hdS, hmDyn, rfl⟩; fperm h
  have hStatOb : (ob ⋆ (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr,
      BitVec.ofNat 64 auxCap] ⋆ array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf fvPtr fvCap ⋆
      VkPolyWordsBuf auxPtr auxCap ⋆ array64 outHdrPtr hWs ⋆ array64 sPtr sWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) mStat := by fperm hStat
  have hPinStat : VkPolyPbtInRoAt pinPtr nPolys mStat := by
    have hR : ((array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
        array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf fvPtr fvCap ⋆
        VkPolyWordsBuf auxPtr auxCap ⋆ ob ⋆ array64 outHdrPtr hWs ⋆ array64 sPtr sWs ⋆
        array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R) mStat := by fperm hStat
    obtain ⟨ma, mb, hua, hda, _, hmb⟩ := sep_iff.mp hR
    exact pb_pbtIn_frame (sep_iff.mpr ⟨ma, mb, hua, hda, rfl, rfl⟩) (hRoR mb hmb)
  exact ⟨fvPtr, auxPtr, vPtr, sPtr, fPtr, lPtr, hPtr, midWs, hWs, vWs, sWs, fWs, lWs, heWs,
    mStat, hFv56, hAux56, hMidL, hVC, hSC, hFC, hLC, hHC, hhL, hvL, hsL, hfL, hlL, hheL,
    hStat, hmSt, vkPoly_load_arr_base (by simp) hStatOb, vkPoly_load_arr_idx 1 (by simp) hStatOb,
    hPinStat⟩

private theorem pb_cv_pack {workPtr outBufsPtr outHdrPtr fvPtr auxPtr vPtr sPtr fPtr lPtr hPtr :
      BitVec 64} {fvCap auxCap : Nat} {caps : VkPolyCaps}
    {midWs hWs vWs sWs fWs lWs heWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hFv56 : fvCap < 2 ^ 56) (hAux56 : auxCap < 2 ^ 56) (hMidL : midWs.length = 8)
    (hVC : caps.vCap < 2 ^ 56) (hSC : caps.sCap < 2 ^ 56) (hFC : caps.fCap < 2 ^ 56)
    (hLC : caps.lCap < 2 ^ 56) (hHC : caps.heCap < 2 ^ 56)
    (hhL : hWs.length = 8) (hvL : vWs.length = 4 * caps.vCap) (hsL : sWs.length = 8 * caps.sCap)
    (hfL : fWs.length = 4 * caps.fCap) (hlL : lWs.length = 4 * caps.lCap)
    (hheL : heWs.length = 6 * caps.heCap)
    (hm : (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
      array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
      array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
      array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m) :
    (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps
        (vkPolyDecShell hWs vWs sWs fWs lWs heWs) ⋆ R) m := by
  have h1 := pb_work_merge_cand hFv56 hAux56 hMidL (by fperm hm :
    (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
     array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
     VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
     ((array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
       array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R)) m)
  obtain ⟨mW, mOR, hu, hd, hW, hOR⟩ := sep_iff.mp h1
  obtain ⟨mO, mR, hu2, hd2, hO, hR⟩ := sep_iff.mp hOR
  have hOut : VkPolyShellOutAt outBufsPtr outHdrPtr caps
      (vkPolyDecShell hWs vWs sWs fWs lWs heWs) mO :=
    ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs, vWs, sWs, fWs, lWs, heWs,
      hVC, hSC, hFC, hLC, hHC, hhL, hvL, hsL, hfL, hlL, hheL, rfl, hO⟩
  have hFin : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      (VkPolyShellOutAt outBufsPtr outHdrPtr caps
        (vkPolyDecShell hWs vWs sWs fWs lWs heWs) ⋆ R)) m :=
    sep_iff.mpr ⟨mW, mOR, hu, hd, hW, sep_iff.mpr ⟨mO, mR, hu2, hd2, hOut, hR⟩⟩
  fperm hFin

public theorem brep_vk_pbt_collect_verts_wp (Γ : Env)
    (hDec : Γ.Has "brep_vk_decode_pbt_num" brepVkDecodePbtNumSpec)
    (hGcd : Γ.Has "brep_vk_gcd_u64" brepVkGcdU64Spec)
    (hEq : Γ.Has "brep_vk_hom_pt_eq" brepVkHomPtEqSpec) :
    ∀ xs m Q X, brepVkPbtCollectVertsSpec xs m Q X →
      Func.wp Γ brep_vk_pbt_collect_verts.body xs m Q X := by
  dsimp only [brep_vk_pbt_collect_verts]
  rintro ⟨pinPtr, workPtr, outBufsPtr, outHdrPtr, ⟨⟩⟩ m Q X
    ⟨nPolys, fvCap, auxCap, caps, R, hNpGe1, hNpMax, hm0, hRoR, hQ⟩
  unfold vkPolyMaxCount at hNpMax
  have ⟨fvPtr, auxPtr, vPtr, sPtr, fPtr, lPtr, hPtr, midWs, hWs0, vWs0, sWs0, fWs0, lWs0, heWs0,
    mStat, hFv56, hAux56, hMidL, hVC, hSC, hFC, hLC, hHC, hhL0, hvL0, hsL0, hfL0, hlL0, hheL0,
    hStat, hmSt0, lvP, lvC, hPinStat⟩ := pb_cv_unpack hm0 hRoR
  rcases hPinStat with ⟨limPtr, pvPtr, _, poPtr, lLen, pNv, _, hl56, hv56, _, hNp56,
    lLimP, lLimL, lPvP, lPvN, _, _, lPoP, lPoN, hLimLds, hPvLds, _, hPoLds⟩
  have ⟨limbs, hLimLen, hLimRo⟩ := pb_u64Ro_of_loads (by omega) hLimLds
  have hPackErr : ∀ (rc : BitVec 64) (vWs : List (BitVec 64)) (ml : Mem 64),
      (rc = 5#64 ∨ rc = 6#64) → vWs.length = 4 * caps.vCap →
      (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWs ⋆ Eq mStat) ml → Q (rc, ()) ml := by
    intro rc vWs ml hRc hvL hml
    have hA := vkPoly_sep_eq_weaken hStat (by fperm hml :
      ((VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWs) ⋆ Eq mStat) ml)
    exact hQ rc _ ml (by rcases hRc with rfl | rfl; · exact Or.inr (Or.inl rfl)
                         exact Or.inr (Or.inr rfl))
      (pb_cv_pack hFv56 hAux56 hMidL hVC hSC hFC hLC hHC hhL0 hvL hsL0 hfL0 hlL0 hheL0
        (by fperm hA))
      (fun h => by rcases hRc with rfl | rfl <;> cases h)
  dsimp only [Func.wp, brep_vk_pbt_collect_verts_body]
  apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lPoN)
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lLimP)
  apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lLimL)
  -- Outer loop `while (p < np)`
  floop_inv (inv := fun (nv, p, ()) ml => p.toNat ≤ nPolys ∧ nv.toNat ≤ caps.vCap ∧
      ∃ vWs : List (BitVec 64), vWs.length = 4 * caps.vCap ∧
        (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWs ⋆ Eq mStat) ml)
    (μ := fun (_, p, ()) => nPolys - p.toNat)
  · fjump; exact ⟨Nat.zero_le _, Nat.zero_le _, vWs0, hvL0, hmSt0⟩
  rename_i mlP ihP hpLe hnvLe vWsP hvLP hmP
  constructor
  · intro hcPLt; dsimp only [Arg.val] at hcPLt
    have hpLt : p.toNat < nPolys := by
      have := vkPoly_ult_true hcPLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have ⟨vsBv, lvs⟩ := hPoLds (8 * p.toNat + 1) (by omega)
    have ⟨vcBv, lvc⟩ := hPoLds (8 * p.toNat + 2) (by omega)
    have hPo1 : poPtr + p * 64 + 8 = poPtr + BitVec.ofNat 64 (8 * (8 * p.toNat + 1)) := by
      rw [pb_mul_stride, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      show (64 * p.toNat % 2 ^ 64 + 8) % 2 ^ 64 = (8 * (8 * p.toNat + 1)) % 2 ^ 64; omega
    have hPo2 : poPtr + p * 64 + 16 = poPtr + BitVec.ofNat 64 (8 * (8 * p.toNat + 2)) := by
      rw [pb_mul_stride, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      show (64 * p.toNat % 2 ^ 64 + 16) % 2 ^ 64 = (8 * (8 * p.toNat + 2)) % 2 ^ 64; omega
    apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lPoP)
    apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmP (by rw [hPo1]; exact lvs))
    apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lPoP)
    apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmP (by rw [hPo2]; exact lvc))
    apply pb_wp_cmp_jnz; · (intro _; exact hPackErr 6#64 vWsP mlP (Or.inr rfl) hvLP hmP)
    intro _
    apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lPvN)
    apply pb_wp_cmp_vv_jnz; · (intro _; exact hPackErr 6#64 vWsP mlP (Or.inr rfl) hvLP hmP)
    intro hcVsLe
    apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lPvN)
    apply pb_sub_vv; dsimp only
    apply pb_wp_cmp_vv_jnz; · (intro _; exact hPackErr 6#64 vWsP mlP (Or.inr rfl) hvLP hmP)
    intro hcVcFit
    have hVsLe : vsBv.toNat ≤ pNv := by
      have := vkPoly_ugt_false hcVsLe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
    have hSubNv : (BitVec.ofNat 64 pNv - vsBv).toNat = pNv - vsBv.toNat := by
      rw [vkPoly_bv64_sub_toNat (by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega),
        vkPoly_bv64_ofNat_toNat (by omega)]
    have hVcFit : vcBv.toNat ≤ pNv - vsBv.toNat := by
      have := vkPoly_ugt_false hcVcFit; rw [hSubNv] at this; omega
    -- Inner loop `while (k < vc)`
    floop_inv (inv := fun (nvK, k, ()) mlK => k.toNat ≤ vcBv.toNat ∧ nvK.toNat ≤ caps.vCap ∧
        ∃ vWsK : List (BitVec 64), vWsK.length = 4 * caps.vCap ∧
          (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsK ⋆ Eq mStat) mlK)
      (μ := fun (_, k, ()) => vcBv.toNat - k.toNat)
    · fjump; exact ⟨Nat.zero_le _, hnvLe, vWsP, hvLP, hmP⟩
    rename_i mlK ihK hkLe hnvKLe vWsK hvLK hmK
    constructor
    · intro hcKLt; dsimp only [Arg.val] at hcKLt
      have hkLt : k.toNat < vcBv.toNat := vkPoly_ult_true hcKLt
      have hIdxLt : (vsBv + k).toNat < pNv := by
        rw [vkPoly_bv64_add_toNat (by omega)]; omega
      let idxN := (vsBv + k).toNat
      have hHpB : pvPtr + (vsBv + k) * 128 = pvPtr + BitVec.ofNat 64 (8 * (16 * idxN)) := by
        rw [pb_mul_stride]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, idxN]
        show (128 * (vsBv + k).toNat) % 2 ^ 64 = (8 * (16 * (vsBv + k).toNat)) % 2 ^ 64
        congr 1; omega
      have hSlot1 : pvPtr + (vsBv + k) * 128 + 32 =
          pvPtr + BitVec.ofNat 64 (8 * (16 * idxN + 4)) := by
        rw [hHpB, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        show (8 * (16 * idxN) % 2 ^ 64 + 32) % 2 ^ 64 = (8 * (16 * idxN + 4)) % 2 ^ 64; omega
      have hSlot2 : pvPtr + (vsBv + k) * 128 + 64 =
          pvPtr + BitVec.ofNat 64 (8 * (16 * idxN + 8)) := by
        rw [hHpB, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        show (8 * (16 * idxN) % 2 ^ 64 + 64) % 2 ^ 64 = (8 * (16 * idxN + 8)) % 2 ^ 64; omega
      have hSlot3 : pvPtr + (vsBv + k) * 128 + 96 =
          pvPtr + BitVec.ofNat 64 (8 * (16 * idxN + 12)) := by
        rw [hHpB, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        show (8 * (16 * idxN) % 2 ^ 64 + 96) % 2 ^ 64 = (8 * (16 * idxN + 12)) % 2 ^ 64; omega
      have ⟨numX, hNumX⟩ := pb_pbtNumRo_of_words (k := 16 * idxN)
        (hPvLds (16 * idxN) (by omega)) (hPvLds (16 * idxN + 1) (by omega))
        (hPvLds (16 * idxN + 2) (by omega)) (hPvLds (16 * idxN + 3) (by omega))
      have ⟨numY, hNumY⟩ := pb_pbtNumRo_of_words (k := 16 * idxN + 4)
        (hPvLds (16 * idxN + 4) (by omega)) (hPvLds (16 * idxN + 5) (by omega))
        (hPvLds (16 * idxN + 6) (by omega)) (hPvLds (16 * idxN + 7) (by omega))
      have ⟨numZ, hNumZ⟩ := pb_pbtNumRo_of_words (k := 16 * idxN + 8)
        (hPvLds (16 * idxN + 8) (by omega)) (hPvLds (16 * idxN + 9) (by omega))
        (hPvLds (16 * idxN + 10) (by omega)) (hPvLds (16 * idxN + 11) (by omega))
      have ⟨numW, hNumW⟩ := pb_pbtNumRo_of_words (k := 16 * idxN + 12)
        (hPvLds (16 * idxN + 12) (by omega)) (hPvLds (16 * idxN + 13) (by omega))
        (hPvLds (16 * idxN + 14) (by omega)) (hPvLds (16 * idxN + 15) (by omega))
      have hC104 : workPtr + 96#64 + 8#64 = workPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
      have hC112 : workPtr + 96#64 + 16#64 = workPtr + 112#64 := by rw [BitVec.add_assoc]; rfl
      have hC120 : workPtr + 96#64 + 24#64 = workPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
      have hmSp := pb_cand_split (by fperm hmK :
        (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ (array64 vPtr vWsK ⋆ Eq mStat)) mlK)
      rw [hC104, hC112, hC120] at hmSp
      have hFrameNum : ∀ (pN : BitVec 64) (num : PbtNumModel) (A : Mem 64 → Prop),
          VkPolyPbtNumRoAt pN num mStat →
          ∀ mR, (A ⋆ Eq mStat) mR → VkPolyU64RoArrayAt limPtr limbs mR ∧
            VkPolyPbtNumRoAt pN num mR := fun pN num A hN mR hmR => by
        refine ⟨⟨hLimRo.1, fun i hi => let ⟨hb, hl⟩ := hLimRo.2 i hi
          ⟨hb, vkPoly_load_eq hmR hl⟩⟩, ?_⟩
        rcases hN with ⟨u0, u1, u2, u3, l0, l1, l2, l3⟩
        exact ⟨u0, u1, u2, u3, vkPoly_load_eq hmR l0, vkPoly_load_eq hmR l1,
          vkPoly_load_eq hmR l2, vkPoly_load_eq hmR l3⟩
      have hMerge4 : ∀ m', (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆
          VkPolyWordsBuf (workPtr + 104#64) 1 ⋆ VkPolyWordsBuf (workPtr + 112#64) 1 ⋆
          VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ array64 vPtr vWsK ⋆ Eq mStat) m' →
          ∃ w0 w1 w2 w3, (array64 (workPtr + 96#64) [w0, w1, w2, w3] ⋆
            (array64 vPtr vWsK ⋆ Eq mStat)) m' := fun m' h => by
        rw [← hC104, ← hC112, ← hC120] at h
        exact pb_cand_merge (by fperm h)
      have hReMerge : ∀ m', (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆
          VkPolyWordsBuf (workPtr + 104#64) 1 ⋆ VkPolyWordsBuf (workPtr + 112#64) 1 ⋆
          VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ array64 vPtr vWsK ⋆ Eq mStat) m' →
          (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsK ⋆ Eq mStat) m' := fun m' h => by
        have ⟨w0, w1, w2, w3, hA⟩ := hMerge4 m' h
        have hB := pb_cand_to_buf hA; fperm hB
      apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmK lPvP)
      apply pb_add_vv; dsimp only; apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only
      -- Decode `x, y, z, w` into `work->cand_tmp.{x,y,z,w}`
      apply pb_add_vi; dsimp only
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine ⟨limbs, numX,
        (VkPolyWordsBuf (workPtr + 104#64) 1 ⋆ VkPolyWordsBuf (workPtr + 112#64) 1 ⋆
          VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ array64 vPtr vWsK) ⋆ Eq mStat,
        by rw [hLimLen, vkPoly_bv64_ofNat_toNat (by omega)], by fperm hmSp,
        fun mR hmR => hFrameNum _ numX _ (by rw [hHpB]; exact hNumX) mR hmR,
        fun rcX mX _ hmX => ?_⟩
      apply pb_wp_cmp_jnz
      · intro _; exact hPackErr 6#64 vWsK mX (Or.inr rfl) hvLK (hReMerge mX (by fperm hmX))
      intro _
      apply pb_add_vi; dsimp only; apply pb_add_vi; dsimp only
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine ⟨limbs, numY,
        (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 112#64) 1 ⋆
          VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ array64 vPtr vWsK) ⋆ Eq mStat,
        by rw [hLimLen, vkPoly_bv64_ofNat_toNat (by omega)], by fperm hmX,
        fun mR hmR => hFrameNum _ numY _ (by rw [hSlot1]; exact hNumY) mR hmR,
        fun rcY mY _ hmY => ?_⟩
      apply pb_wp_cmp_jnz
      · intro _; exact hPackErr 6#64 vWsK mY (Or.inr rfl) hvLK (hReMerge mY (by fperm hmY))
      intro _
      apply pb_add_vi; dsimp only; apply pb_add_vi; dsimp only
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine ⟨limbs, numZ,
        (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
          VkPolyWordsBuf (workPtr + 120#64) 1 ⋆ array64 vPtr vWsK) ⋆ Eq mStat,
        by rw [hLimLen, vkPoly_bv64_ofNat_toNat (by omega)], by fperm hmY,
        fun mR hmR => hFrameNum _ numZ _ (by rw [hSlot2]; exact hNumZ) mR hmR,
        fun rcZ mZ _ hmZ => ?_⟩
      apply pb_wp_cmp_jnz
      · intro _; exact hPackErr 6#64 vWsK mZ (Or.inr rfl) hvLK (hReMerge mZ (by fperm hmZ))
      intro _
      apply pb_add_vi; dsimp only; apply pb_add_vi; dsimp only
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine ⟨limbs, numW,
        (VkPolyWordsBuf (workPtr + 96#64) 1 ⋆ VkPolyWordsBuf (workPtr + 104#64) 1 ⋆
          VkPolyWordsBuf (workPtr + 112#64) 1 ⋆ array64 vPtr vWsK) ⋆ Eq mStat,
        by rw [hLimLen, vkPoly_bv64_ofNat_toNat (by omega)], by fperm hmZ,
        fun mR hmR => hFrameNum _ numW _ (by rw [hSlot3]; exact hNumW) mR hmR,
        fun rcW mW _ hmW => ?_⟩
      apply pb_wp_cmp_jnz
      · intro _; exact hPackErr 6#64 vWsK mW (Or.inr rfl) hvLK (hReMerge mW (by fperm hmW))
      intro _
      have ⟨cx, cy, cz, cw, hmCand⟩ := hMerge4 mW (by fperm hmW)
      have hC0 : loadVal mW i64 (workPtr + 96#64) = some cx :=
        vkPoly_load_arr_base (by simp) hmCand
      have hC1 : loadVal mW i64 (workPtr + 104#64) = some cy := by
        have h := vkPoly_load_arr_idx 1 (by simp) hmCand; rwa [hC104] at h
      have hC2 : loadVal mW i64 (workPtr + 112#64) = some cz := by
        have h := vkPoly_load_arr_idx 2 (by simp) hmCand; rwa [hC112] at h
      have hC3 : loadVal mW i64 (workPtr + 120#64) = some cw := by
        have h := vkPoly_load_arr_idx 3 (by simp) hmCand; rwa [hC120] at h
      apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 hC0
      apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 hC1
      apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 hC2
      apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 hC3
      apply pb_wp_cmp_jnz
      · intro _; exact hPackErr 6#64 vWsK mW (Or.inr rfl) hvLK
          (by have := pb_cand_to_buf hmCand; fperm this)
      intro _
      intro Jax ⟨hJax, _⟩; suffices h : ∀ ax, Jax.1 (ax, ()) mW from ⟨fun _ => h _, fun _ => h _⟩
      intro ax; apply hJax; clear hJax
      intro Jay ⟨hJay, _⟩; suffices h : ∀ ay, Jay.1 (ay, ()) mW from ⟨fun _ => h _, fun _ => h _⟩
      intro ay; apply hJay; clear hJay
      intro Jaz ⟨hJaz, _⟩; suffices h : ∀ az, Jaz.1 (az, ()) mW from ⟨fun _ => h _, fun _ => h _⟩
      intro az; apply hJaz; clear hJaz
      apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
      apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
      apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
      intro Jg ⟨hJg, _⟩
      suffices hGg : ∀ a1 b1 c1 d1 : BitVec 64, Jg.1 (a1, b1, c1, d1, ()) mW by
        apply pb_wp_cmp_jnz
        · intro hcG1; have hgNe0 := pb_gcd_gt1_ne0 hcG1
          apply pb_udiv_vv hgNe0; dsimp only; apply pb_udiv_vv hgNe0; dsimp only
          apply pb_udiv_vv hgNe0; dsimp only; apply pb_udiv_vv hgNe0; dsimp only
          exact hGg _ _ _ _
        · intro _; exact hGg _ _ _ _
      intro a1 b1 c1 d1; apply hJg; clear hJg; dsimp only
      have hCap5W : Q (5#64, ()) mW :=
        hPackErr 5#64 vWsK mW (Or.inl rfl) hvLK (by have := pb_cand_to_buf hmCand; fperm this)
      apply pb_wp_cmp_jnz; · (intro _; exact hCap5W)
      intro _; apply pb_wp_cmp_jnz; · (intro _; exact hCap5W)
      intro _; apply pb_wp_cmp_jnz; · (intro _; exact hCap5W)
      intro _; apply pb_wp_cmp_jnz; · (intro _; exact hCap5W)
      intro _; apply pb_wp_cmp_jnz; · (intro _; exact hCap5W)
      intro _
      -- Store reduced `(x, y, z, w)` into `work->cand_tmp`
      intro Jsx ⟨hJsx, _⟩
      suffices hSx : ∀ cx' m1, (array64 (workPtr + 96#64) [cx', cy, cz, cw] ⋆
          (array64 vPtr vWsK ⋆ Eq mStat)) m1 → Jsx.1 () m1 by
        apply pb_wp_cmp_jnz
        · intro _; apply pb_sub_iv; dsimp only; apply pb_add_vi; dsimp only
          have ⟨hs, hm1⟩ := vkPoly_stBase ((0 : BitVec 64) - a1) (by simp) hmCand
          apply vkPoly_wp_store64 hs; exact hSx _ _ hm1
        · intro _; apply pb_add_vi; dsimp only
          have ⟨hs, hm1⟩ := vkPoly_stBase a1 (by simp) hmCand
          apply vkPoly_wp_store64 hs; exact hSx _ _ hm1
      intro cx' m1 hm1; apply hJsx; clear hJsx
      intro Jsy ⟨hJsy, _⟩
      suffices hSy : ∀ cy' m2, (array64 (workPtr + 96#64) [cx', cy', cz, cw] ⋆
          (array64 vPtr vWsK ⋆ Eq mStat)) m2 → Jsy.1 () m2 by
        apply pb_wp_cmp_jnz
        · intro _; apply pb_sub_iv; dsimp only; apply pb_add_vi; dsimp only
          have ⟨hs, hm2⟩ := vkPoly_stIdx 1 ((0 : BitVec 64) - b1) (by simp) hm1
          rw [hC104] at hs hm2; apply vkPoly_wp_store64 hs; exact hSy _ _ hm2
        · intro _; apply pb_add_vi; dsimp only
          have ⟨hs, hm2⟩ := vkPoly_stIdx 1 b1 (by simp) hm1
          rw [hC104] at hs hm2; apply vkPoly_wp_store64 hs; exact hSy _ _ hm2
      intro cy' m2 hm2; apply hJsy; clear hJsy
      intro Jsz ⟨hJsz, _⟩
      suffices hSz : ∀ cz' m3, (array64 (workPtr + 96#64) [cx', cy', cz', cw] ⋆
          (array64 vPtr vWsK ⋆ Eq mStat)) m3 → Jsz.1 () m3 by
        apply pb_wp_cmp_jnz
        · intro _; apply pb_sub_iv; dsimp only; apply pb_add_vi; dsimp only
          have ⟨hs, hm3⟩ := vkPoly_stIdx 2 ((0 : BitVec 64) - c1) (by simp) hm2
          rw [hC112] at hs hm3; apply vkPoly_wp_store64 hs; exact hSz _ _ hm3
        · intro _; apply pb_add_vi; dsimp only
          have ⟨hs, hm3⟩ := vkPoly_stIdx 2 c1 (by simp) hm2
          rw [hC112] at hs hm3; apply vkPoly_wp_store64 hs; exact hSz _ _ hm3
      intro cz' m3 hm3; apply hJsz; clear hJsz; dsimp only
      have ⟨hsW, hm4⟩ := vkPoly_stIdx 3 d1 (by simp) hm3
      rw [hC120] at hsW hm4
      apply pb_add_vi; dsimp only; apply vkPoly_wp_store64 hsW
      let m4 := storeMem m3 i64 (workPtr + 120#64) d1
      -- Dedup loop `while (vi < n_verts && dup == 0)`
      floop_inv (inv := fun (dup, vi, ()) mlD => m4 = mlD ∧ vi.toNat ≤ nvK.toNat)
        (μ := fun (_, vi, ()) => nvK.toNat - vi.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _⟩
      rename_i ihD hviLe
      intro JexD ⟨hJexD, _⟩
      suffices hExitD : JexD.1 () m4 by
        apply pb_wp_cmp_vv_jnz
        · intro hcViLt
          have hviLt : vi.toNat < nvK.toNat := vkPoly_ult_true hcViLt
          apply pb_wp_cmp_jnz
          · intro _
            intro Jdp ⟨hJdp, _⟩
            have hGoD : ∀ d', Jdp.1 (d', ()) m4 := fun d' => hJdp _ m4 (by
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              exact ihD (d', vi + 1, ()) m4 (pb_inc_dec hviLt (by omega))
                ⟨rfl, pb_inc_le hviLt (by omega)⟩)
            have hVB := pb_mul_stride vPtr vi 32
            apply vkPoly_wp_load64 (vkPoly_load_eq2 hm4 lvP); apply pb_mul_vi; dsimp only
            apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
            apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
            refine ⟨vkPolyDecVert vWsK vi.toNat, ⟨cx'.toInt, cy'.toInt, cz'.toInt, d1.toInt⟩,
              by rw [hVB]; exact pb_vertRo_of_array64 (by omega) (by fperm hm4),
              pb_cand_vertRo hm4, ?_⟩
            apply pb_wp_cmp_jnz
            · intro _; exact hGoD 1#64
            · intro _; exact hGoD dup
          · intro _; exact hExitD
        · intro _; exact hExitD
      apply hJexD; clear hJexD; dsimp only
      -- `if (dup == 0)` append reduced vertex to `out_bufs->verts[nvK]`
      intro Jnv ⟨hJnv, _⟩
      suffices hStepK : ∀ nv' vWs' ml', nv'.toNat ≤ caps.vCap → vWs'.length = 4 * caps.vCap →
          (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWs' ⋆ Eq mStat) ml' →
          Jnv.1 (nv', ()) ml' by
        apply pb_wp_cmp_jnz
        · intro _
          apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hm4 lvC)
          apply pb_wp_cmp_vv_jnz
          · intro _; exact hPackErr 5#64 vWsK m4 (Or.inl rfl) hvLK
              (by have := pb_cand_to_buf hm4; fperm this)
          intro hcFitV
          have hnvLtC : nvK.toNat < caps.vCap := by
            have := vkPoly_uge_false hcFitV; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
          have hmV : (array64 vPtr vWsK ⋆
              (array64 (workPtr + 96#64) [cx', cy', cz', d1] ⋆ Eq mStat)) m4 := by fperm hm4
          have ⟨hSv0, hmV1⟩ := vkPoly_st0 nvK 4 cx' (by decide) (by omega) hmV
          have ⟨hSv1, hmV2⟩ := vkPoly_stOff nvK 4 1 cy' (by decide) (by simp [hvLK]; omega) hmV1
          have ⟨hSv2, hmV3⟩ := vkPoly_stOff nvK 4 2 cz' (by decide) (by simp [hvLK]; omega) hmV2
          have ⟨hSv3, hmV4⟩ := vkPoly_stOff nvK 4 3 d1 (by decide) (by simp [hvLK]; omega) hmV3
          have hRdC : ∀ {ws m0}, (array64 vPtr ws ⋆
              (array64 (workPtr + 96#64) [cx', cy', cz', d1] ⋆ Eq mStat)) m0 →
              loadVal m0 i64 outBufsPtr = some vPtr ∧
              loadVal m0 i64 (workPtr + 96#64) = some cx' ∧
              loadVal m0 i64 (workPtr + 104#64) = some cy' ∧
              loadVal m0 i64 (workPtr + 112#64) = some cz' ∧
              loadVal m0 i64 (workPtr + 120#64) = some d1 := by
            intro ws m0 h0
            have hC : (array64 (workPtr + 96#64) [cx', cy', cz', d1] ⋆
                (array64 vPtr ws ⋆ Eq mStat)) m0 := by fperm h0
            exact ⟨vkPoly_load_eq2 h0 lvP, vkPoly_load_arr_base (by simp) hC,
              by have h := vkPoly_load_arr_idx 1 (by simp) hC; rwa [hC104] at h,
              by have h := vkPoly_load_arr_idx 2 (by simp) hC; rwa [hC112] at h,
              by have h := vkPoly_load_arr_idx 3 (by simp) hC; rwa [hC120] at h⟩
          apply vkPoly_wp_load64 (hRdC hmV).1; apply pb_mul_vi; dsimp only; apply pb_add_vv
          dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (hRdC hmV).2.1
          apply vkPoly_wp_store64 hSv0
          apply vkPoly_wp_load64 (hRdC hmV1).1; apply pb_mul_vi; dsimp only; apply pb_add_vv
          dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (hRdC hmV1).2.2.1
          apply pb_add_vi; dsimp only; apply vkPoly_wp_store64 hSv1
          apply vkPoly_wp_load64 (hRdC hmV2).1; apply pb_mul_vi; dsimp only; apply pb_add_vv
          dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (hRdC hmV2).2.2.2.1
          apply pb_add_vi; dsimp only; apply vkPoly_wp_store64 hSv2
          apply vkPoly_wp_load64 (hRdC hmV3).1; apply pb_mul_vi; dsimp only; apply pb_add_vv
          dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (hRdC hmV3).2.2.2.2
          apply pb_add_vi; dsimp only; apply vkPoly_wp_store64 hSv3
          apply pb_add_vi; dsimp only
          let vWsK' := (((vWsK.set (4 * nvK.toNat) cx').set (4 * nvK.toNat + 1) cy').set
            (4 * nvK.toNat + 2) cz').set (4 * nvK.toNat + 3) d1
          exact hStepK (nvK + 1) vWsK' _ (pb_inc_le hnvLtC (by omega)) (by simp [vWsK', hvLK])
            (by have := pb_cand_to_buf (by fperm hmV4 :
              (array64 (workPtr + 96#64) [cx', cy', cz', d1] ⋆ (array64 vPtr vWsK' ⋆ Eq mStat)) _)
                fperm this)
        · intro _; exact hStepK nvK vWsK m4 hnvKLe hvLK (by have := pb_cand_to_buf hm4; fperm this)
      intro nv' vWs' ml' hnv' hvL' hm'; apply hJnv; clear hJnv; dsimp only
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ihK (nv', k + 1, ()) ml' (pb_inc_dec hkLt (by omega))
        ⟨pb_inc_le hkLt (by omega), hnv', vWs', hvL', hm'⟩
    intro _; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    exact ihP (nvK, p + 1, ()) mlK (pb_inc_dec hpLt (by omega))
      ⟨pb_inc_le hpLt (by omega), hnvKLe, vWsK, hvLK, hmK⟩
  -- Outer loop finished: write `out_hdr->n_verts = nv` and return `1#64`
  intro _
  have hmUnp : (array64 outHdrPtr hWs0 ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       array64 (workPtr + 32#64) midWs ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
       VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
       array64 outBufsPtr
         [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
         , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
         , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 vPtr vWsP ⋆ array64 sPtr sWs0 ⋆ array64 fPtr fWs0 ⋆
       array64 lPtr lWs0 ⋆ array64 hPtr heWs0 ⋆ R)) mlP := by
    have h := vkPoly_sep_eq_weaken hStat (by fperm hmP :
      ((VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsP) ⋆ Eq mStat) mlP)
    fperm h
  have ⟨hStH, hmFin⟩ := vkPoly_stBase nv (by omega) hmUnp
  apply vkPoly_wp_store64 hStH
  refine hQ 1#64 (vkPolyDecShell (hWs0.set 0 nv) vWsP sWs0 fWs0 lWs0 heWs0) _ (Or.inl rfl)
    (pb_cv_pack hFv56 hAux56 hMidL hVC hSC hFC hLC hHC (by simp [hhL0]) hvLP hsL0 hfL0 hlL0
      hheL0 (by fperm hmFin)) (fun _ => ?_)
  dsimp only [vkPolyDecShell, vkPolyDecHdr]; rw [vkPoly_getD_set_self hWs0 (by omega)]; exact hnvLe

#assert_std3 brep_vk_pbt_collect_verts_wp

/-! ## 4. `47`: `brep_vk_pbt_split_edge_wp` -/

public theorem brep_vk_pbt_split_edge_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vk_mul128_hi" brepVkMul128HiSpec) :
    ∀ xs m Q X, brepVkPbtSplitEdgeSpec xs m Q X →
      Func.wp Γ brep_vk_pbt_split_edge.body xs m Q X := by
  dsimp only [brep_vk_pbt_split_edge]
  rintro ⟨workPtr, outBufsPtr, nvBv, vaBv, vbBv, loopLenBv, ⟨⟩⟩ m Q X
    ⟨auxPtr, vPtr, sPtr, fPtr, lPtr, hPtr, auxCap, caps, R,
     hNvCap, hVaLt, hVbLt, hLlLe, hAux56, hm0, hRoR, hQ⟩
  obtain ⟨mA, mStat, hu0, hd0, ⟨auxWs0, hAuxL0, hAuxA0⟩, hRm0⟩ := sep_iff.mp hm0
  have hmSt0 : (array64 auxPtr auxWs0 ⋆ Eq mStat) m :=
    sep_iff.mpr ⟨mA, mStat, hu0, hd0, hAuxA0, rfl⟩
  have ⟨lAuxP, lAuxC, lvP, _, _, _, _, _, hVRoStat⟩ := hRoR mStat hRm0
  have hPack : ∀ auxWs ml, auxWs.length = auxCap → (array64 auxPtr auxWs ⋆ Eq mStat) ml →
      (VkPolyWordsBuf auxPtr auxCap ⋆ R) ml := fun auxWs ml hL hml =>
    sep_mono (fun _ h => ⟨auxWs, hL, h⟩) (vkPoly_sep_eq_weaken hRm0 hml)
  have hLdV : ∀ (idx : BitVec 64), idx.toNat < nvBv.toNat →
      ∃ vx vy vz vw : BitVec 64,
        loadVal mStat i64 (vPtr + idx * 32) = some vx ∧
        loadVal mStat i64 (vPtr + idx * 32 + 8) = some vy ∧
        loadVal mStat i64 (vPtr + idx * 32 + 16) = some vz ∧
        loadVal mStat i64 (vPtr + idx * 32 + 24) = some vw := fun idx hi => by
    have ⟨v, _, _, _, _, lx, ly, lz, lw⟩ := hVRoStat idx.toNat hi
    have hB := pb_mul_stride vPtr idx 32
    exact ⟨_, _, _, _, by rw [hB]; exact lx, by rw [hB]; exact ly,
      by rw [hB]; exact lz, by rw [hB]; exact lw⟩
  dsimp only [Func.wp, brep_vk_pbt_split_edge_body]
  apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lAuxC)
  apply pb_wp_cmp_vv_jnz
  · intro _; exact hQ 0xFFFFFFFFFFFFFFFF#64 m (Or.inl rfl) (hPack auxWs0 m hAuxL0 hmSt0)
  intro hcFit0
  have hLlLt : loopLenBv.toNat < auxCap := by
    have := vkPoly_uge_false hcFit0; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have ⟨hSt0, hm1⟩ := vkPoly_stFlat loopLenBv vaBv (by omega) hmSt0
  apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lAuxP)
  apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only; apply vkPoly_wp_store64 hSt0
  apply pb_add_vi; dsimp only; apply pb_add_vi; dsimp only
  let insStart := loopLenBv + 1
  have hInsN : insStart.toNat = loopLenBv.toNat + 1 := vkPoly_bv64_add1_toNat (by omega)
  have ⟨vax, vay, vaz, vaw, lvax, lvay, lvaz, lvaw⟩ := hLdV vaBv hVaLt
  have ⟨vbx, vby, vbz, vbw, lvbx, lvby, lvbz, lvbw⟩ := hLdV vbBv hVbLt
  apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
  dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvaw)
  apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
  dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvbw)
  apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
  dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvbx); apply pb_mul_vv; dsimp only
  apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
  dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvax); apply pb_mul_vv; dsimp only
  apply pb_sub_vv; dsimp only
  apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
  dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvby)
  apply pb_mul_vv; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvP); apply pb_mul_vi
  dsimp only; apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
  apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvay); apply pb_mul_vv; dsimp only
  apply pb_sub_vv; dsimp only
  apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
  dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvbz)
  apply pb_mul_vv; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvP); apply pb_mul_vi
  dsimp only; apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
  apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvaz); apply pb_mul_vv; dsimp only
  apply pb_sub_vv; dsimp only
  -- Loop 1: collect strict-interior T-junction vertices `while (vi < n_verts)`
  floop_inv (inv := fun (ll, vi, ()) ml => vi.toNat ≤ nvBv.toNat ∧
      insStart.toNat ≤ ll.toNat ∧ ll.toNat ≤ auxCap ∧
      ∃ auxWs : List (BitVec 64), auxWs.length = auxCap ∧
        (∀ t, insStart.toNat ≤ t → t < ll.toNat → (auxWs.getD t 0#64).toNat < nvBv.toNat) ∧
        (array64 auxPtr auxWs ⋆ Eq mStat) ml)
    (μ := fun (_, vi, ()) => nvBv.toNat - vi.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.le_refl _, by rw [hInsN]; omega, auxWs0.set loopLenBv.toNat vaBv,
      by simp [hAuxL0], fun _ h1 h2 => False.elim (by dsimp only [insStart] at h1; omega), hm1⟩
  rename_i mlV ihV hviLe hInsLe hLlLeV auxWsV hAuxLV hAuxOkV hmV
  constructor
  · intro hcViLt; dsimp only [Arg.val] at hcViLt
    have hviLt : vi.toNat < nvBv.toNat := vkPoly_ult_true hcViLt
    intro Jll ⟨hJll, _⟩
    suffices hStepV : ∀ ll' auxWs' ml', insStart.toNat ≤ ll'.toNat → ll'.toNat ≤ auxCap →
        auxWs'.length = auxCap →
        (∀ t, insStart.toNat ≤ t → t < ll'.toNat → (auxWs'.getD t 0#64).toNat < nvBv.toNat) →
        (array64 auxPtr auxWs' ⋆ Eq mStat) ml' → Jll.1 (ll', ()) ml' by
      have hSkip : Jll.1 (ll, ()) mlV := hStepV ll auxWsV mlV hInsLe hLlLeV hAuxLV hAuxOkV hmV
      apply pb_wp_cmp_vv_jnz_e; · { intro _; exact hSkip }
      intro _; apply pb_wp_cmp_vv_jnz_e; · { intro _; exact hSkip }
      intro _
      have ⟨vmx, vmy, vmz, vmw, lvmx, lvmy, lvmz, lvmw⟩ := hLdV vi hviLt
      apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
      dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvmw)
      apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
      dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvmx); apply pb_mul_vv; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
      dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvax); apply pb_mul_vv; dsimp only
      apply pb_sub_vv; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
      dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvmy)
      apply pb_mul_vv; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvP); apply pb_mul_vi
      dsimp only; apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvay); apply pb_mul_vv; dsimp only
      apply pb_sub_vv; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
      dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvmz)
      apply pb_mul_vv; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvP); apply pb_mul_vi
      dsimp only; apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq hmV lvaz); apply pb_mul_vv; dsimp only
      apply pb_sub_vv; dsimp only
      -- 6-part collinearity check (wrapped in nested join group `Jll2`)
      intro Jll2 ⟨hJll2, _⟩
      have hStepV2 : ∀ ll' auxWs' ml', insStart.toNat ≤ ll'.toNat → ll'.toNat ≤ auxCap →
          auxWs'.length = auxCap →
          (∀ t, insStart.toNat ≤ t → t < ll'.toNat → (auxWs'.getD t 0#64).toNat < nvBv.toNat) →
          (array64 auxPtr auxWs' ⋆ Eq mStat) ml' → Jll2.1 (ll', ()) ml' :=
        fun ll' a' m' h1 h2 h3 h4 hm' => hJll2 _ m' (hStepV ll' a' m' h1 h2 h3 h4 hm')
      have hSkip2 : Jll2.1 (ll, ()) mlV := hStepV2 ll auxWsV mlV hInsLe hLlLeV hAuxLV hAuxOkV hmV
      apply pb_mul_vv; dsimp only; apply pb_mul_vv; dsimp only
      apply pb_wp_cmp_vv_jnz_e; · { intro _; exact hSkip2 }
      intro _; apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply pb_wp_cmp_vv_jnz_e; · { intro _; exact hSkip2 }
      intro _; apply pb_mul_vv; dsimp only; apply pb_mul_vv; dsimp only
      apply pb_wp_cmp_vv_jnz_e; · { intro _; exact hSkip2 }
      intro _; apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply pb_wp_cmp_vv_jnz_e; · { intro _; exact hSkip2 }
      intro _; apply pb_mul_vv; dsimp only; apply pb_mul_vv; dsimp only
      apply pb_wp_cmp_vv_jnz_e; · { intro _; exact hSkip2 }
      intro _; apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply pb_wp_cmp_vv_jnz_e; · { intro _; exact hSkip2 }
      intro _
      -- Compute `(num_l, num_h, den_l, den_h)`
      intro Jnd ⟨hJnd, _⟩
      suffices hNd : ∀ nl nh dl dh : BitVec 64, Jnd.1 (nl, nh, dl, dh, ()) mlV by
        apply pb_wp_cmp_jnz
        · intro _; apply pb_mul_vv; dsimp only; apply wp_call_of_spec; apply hMulHi
          dsimp only [brepVkMul128HiSpec, vals, Arg.val]; apply pb_mul_vv; dsimp only
          apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
          exact hNd _ _ _ _
        intro _; intro Jnd2 ⟨hJnd2, _⟩
        have hNd2 : ∀ nl nh dl dh, Jnd2.1 (nl, nh, dl, dh, ()) mlV := fun a b c d =>
          hJnd2 _ mlV (hNd a b c d)
        apply pb_wp_cmp_jnz
        · intro _; apply pb_mul_vv; dsimp only; apply wp_call_of_spec; apply hMulHi
          dsimp only [brepVkMul128HiSpec, vals, Arg.val]; apply pb_mul_vv; dsimp only
          apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
          exact hNd2 _ _ _ _
        · intro _; apply pb_mul_vv; dsimp only; apply wp_call_of_spec; apply hMulHi
          dsimp only [brepVkMul128HiSpec, vals, Arg.val]; apply pb_mul_vv; dsimp only
          apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
          exact hNd2 _ _ _ _
      intro nl nh dl dh; apply hJnd; clear hJnd
      -- `strict_in`
      intro Jsi ⟨hJsi, _⟩
      suffices hSi : ∀ si : BitVec 64, Jsi.1 (si, ()) mlV by
        intro Jth1 ⟨hJth1, _⟩
        have hT1 : Jth1.1 () mlV := hJth1 () mlV (by
          intro Jsi1 ⟨hJsi1, _⟩
          have hS1 : ∀ x, Jsi1.1 (x, ()) mlV := fun x => hJsi1 _ mlV (hSi x)
          intro Jth2 ⟨hJth2, _⟩
          have hT2 : Jth2.1 () mlV := hJth2 () mlV (by
            exact ⟨fun _ => hS1 1#64, fun _ => ⟨fun _ => ⟨fun _ => hS1 1#64, fun _ => hS1 0#64⟩,
              fun _ => hS1 0#64⟩⟩)
          exact ⟨fun _ => hT2, fun _ => ⟨fun _ => ⟨fun _ => hT2, fun _ => hS1 0#64⟩,
            fun _ => hS1 0#64⟩⟩)
        refine ⟨fun _ => hT1, fun _ => ?_⟩
        intro Je1 ⟨hJe1, _⟩
        have hE1 : Je1.1 () mlV := hJe1 () mlV (by
          intro Jsi2 ⟨hJsi2, _⟩
          have hS2 : ∀ x, Jsi2.1 (x, ()) mlV := fun x => hJsi2 _ mlV (hSi x)
          refine ⟨fun _ => ?_, fun _ => hS2 0#64⟩
          intro Jsi3 ⟨hJsi3, _⟩
          have hS3 : ∀ x, Jsi3.1 (x, ()) mlV := fun x => hJsi3 _ mlV (hS2 x)
          exact ⟨fun _ => ⟨fun _ => hS3 1#64, fun _ => ⟨fun _ => ⟨fun _ => hS3 1#64,
            fun _ => hS3 0#64⟩, fun _ => hS3 0#64⟩⟩, fun _ => hS3 0#64⟩)
        exact ⟨fun _ => ⟨fun _ => hT1, fun _ => hE1⟩, fun _ => hE1⟩
      intro si; apply hJsi; clear hJsi; dsimp only
      intro Jll3 ⟨hJll3, _⟩
      have hStepV3 : ∀ ll' auxWs' ml', insStart.toNat ≤ ll'.toNat → ll'.toNat ≤ auxCap →
          auxWs'.length = auxCap →
          (∀ t, insStart.toNat ≤ t → t < ll'.toNat → (auxWs'.getD t 0#64).toNat < nvBv.toNat) →
          (array64 auxPtr auxWs' ⋆ Eq mStat) ml' → Jll3.1 (ll', ()) ml' :=
        fun ll' a' m' h1 h2 h3 h4 hm' => hJll3 _ m' (hStepV2 ll' a' m' h1 h2 h3 h4 hm')
      apply pb_wp_cmp_jnz_e
      · intro _; exact hStepV3 ll auxWsV mlV hInsLe hLlLeV hAuxLV hAuxOkV hmV
      intro _; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lAuxC)
      apply pb_wp_cmp_vv_jnz
      · intro _; exact hQ 0xFFFFFFFFFFFFFFFF#64 mlV (Or.inl rfl) (hPack auxWsV mlV hAuxLV hmV)
      intro hcFitL
      have hLlLtA : ll.toNat < auxCap := by
        have := vkPoly_uge_false hcFitL; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
      have ⟨hStL, hmVL⟩ := vkPoly_stFlat ll vi (by omega) hmV
      apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lAuxP)
      apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only; apply vkPoly_wp_store64 hStL
      apply pb_add_vi; dsimp only
      have hIncL := vkPoly_bv64_add1_toNat (x := ll) (by omega)
      refine hStepV3 (ll + 1) (auxWsV.set ll.toNat vi) _ (by omega) (by omega) (by simp [hAuxLV])
        (fun t ht1 ht2 => ?_) hmVL
      rw [hIncL] at ht2; by_cases heq : t = ll.toNat
      · subst heq; rw [vkPoly_getD_set_self _ (by omega)]; exact hviLt
      · rw [vkPoly_getD_set_ne _ (Ne.symm heq)]; exact hAuxOkV t ht1 (by omega)
    intro ll' auxWs' ml' h1 h2 h3 h4 hm'; apply hJll; clear hJll; dsimp only
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    exact ihV (ll', vi + 1, ()) ml' (pb_inc_dec hviLt (by omega))
      ⟨pb_inc_le hviLt (by omega), h1, h2, auxWs', h3, h4, hm'⟩
  -- Loop 2: insertion sort `si = ins_start + 1; while (si < ll)`
  intro _; apply pb_add_vi; dsimp only
  floop_inv (inv := fun (si, ()) mlS =>
      insStart.toNat ≤ si.toNat ∧ (si.toNat ≤ ll.toNat ∨ ll.toNat = insStart.toNat) ∧
      ∃ auxWsS : List (BitVec 64), auxWsS.length = auxCap ∧
        (∀ t, insStart.toNat ≤ t → t < ll.toNat → (auxWsS.getD t 0#64).toNat < nvBv.toNat) ∧
        (array64 auxPtr auxWsS ⋆ Eq mStat) mlS)
    (μ := fun (si, ()) => ll.toNat - si.toNat)
  · fjump
    have hIns1 := vkPoly_bv64_add1_toNat (x := insStart) (by rw [hInsN]; omega)
    exact ⟨by rw [hIns1]; omega, by rw [hIns1]; omega, auxWsV, hAuxLV, hAuxOkV, hmV⟩
  rename_i mlS ihS hSiGe hSiLe auxWsS hAuxLS hAuxOkS hmS
  constructor
  · intro hcSiLt; dsimp only [Arg.val] at hcSiLt
    have hSiLt : si.toNat < ll.toNat := vkPoly_ult_true hcSiLt
    have hLKey : loadVal mlS i64 (auxPtr + si * 8) = some (auxWsS.getD si.toNat 0#64) := by
      rw [pb_mul_stride]; exact pb_load_arr si.toNat (by omega) hmS
    let key := auxWsS.getD si.toNat 0#64
    have hKeyLt : key.toNat < nvBv.toNat := hAuxOkS si.toNat hSiGe hSiLt
    apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmS lAuxP)
    apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only; apply vkPoly_wp_load64 hLKey
    floop_inv (inv := fun (pos, mv, ()) mlI => (mv = 0#64 ∨ mv = 1#64) ∧
        insStart.toNat ≤ pos.toNat ∧ pos.toNat ≤ si.toNat ∧
        ∃ auxWsI : List (BitVec 64), auxWsI.length = auxCap ∧
          (∀ t, insStart.toNat ≤ t → t < ll.toNat → (auxWsI.getD t 0#64).toNat < nvBv.toNat) ∧
          (array64 auxPtr auxWsI ⋆ Eq mStat) mlI)
      (μ := fun (pos, mv, ()) => pos.toNat + mv.toNat)
    · fjump; exact ⟨Or.inr rfl, hSiGe, Nat.le_refl _, auxWsS, hAuxLS, hAuxOkS, hmS⟩
    rename_i mlI ihI hMv01 hPosGe hPosLe auxWsI hAuxLI hAuxOkI hmI
    intro JexI ⟨hJexI, _⟩
    suffices hExitI : JexI.1 () mlI by
      apply pb_wp_cmp_vv_jnz_e; · { intro _; exact hExitI }
      intro hcPosGt
      have hPosGt : insStart.toNat < pos.toNat := by
        have := vkPoly_ugt_true hcPosGt; dsimp only at this; exact this
      apply pb_wp_cmp_jnz_e; · { intro _; exact hExitI }
      intro hcMvNe0
      have hMv1 : mv = 1#64 := by
        rcases hMv01 with rfl | rfl
        · exact absurd rfl (vkPoly_ne_true hcMvNe0)
        · rfl
      have hPos1N : (pos - 1).toNat = pos.toNat - 1 :=
        vkPoly_bv64_sub_toNat (by show 1 ≤ pos.toNat; omega)
      have hLPv : loadVal mlI i64 (auxPtr + (pos - 1) * 8) =
          some (auxWsI.getD (pos.toNat - 1) 0#64) := by
        rw [pb_mul_stride, hPos1N]; exact pb_load_arr (pos.toNat - 1) (by rw [hAuxLI]; omega) hmI
      let pvId := auxWsI.getD (pos.toNat - 1) 0#64
      have hPvLt : pvId.toNat < nvBv.toNat :=
        hAuxOkI (pos.toNat - 1) (by dsimp only [insStart] at hPosGt ⊢; omega) (by omega)
      have ⟨vkx, vky, vkz, vkw, lvkx, lvky, lvkz, lvkw⟩ := hLdV key hKeyLt
      have ⟨vpx, vpy, vpz, vpw, lvpx, lvpy, lvpz, lvpw⟩ := hLdV pvId hPvLt
      apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lAuxP)
      apply pb_sub_vi; dsimp only; apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only
      apply vkPoly_wp_load64 hLPv
      apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
      dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvkw)
      apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvP); apply pb_mul_vi; dsimp only; apply pb_add_vv
      dsimp only; apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvpw)
      intro Jcmp ⟨hJcmp, _⟩
      suffices hCmp : ∀ cmp : BitVec 64, Jcmp.1 (cmp, ()) mlI by
        apply pb_wp_cmp_jnz
        · intro _
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvP); apply pb_mul_vi; dsimp only
          apply pb_add_vv; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvkx)
          apply pb_mul_vv; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvP)
          apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvpx); apply pb_mul_vv; dsimp only
          apply pb_sub_vv; dsimp only
          intro Js1 ⟨hJs1, _⟩; suffices h : ∀ c, Js1.1 (c, ()) mlI from ⟨fun _ => h _, fun _ => h _⟩
          intro c; apply hJs1; clear hJs1; exact hCmp c
        intro _; intro Jcmp2 ⟨hJcmp2, _⟩
        have hCmp2 : ∀ c, Jcmp2.1 (c, ()) mlI := fun c => hJcmp2 _ mlI (hCmp c)
        apply pb_wp_cmp_jnz
        · intro _
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvP); apply pb_mul_vi; dsimp only
          apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvky); apply pb_mul_vv; dsimp only
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvP); apply pb_mul_vi; dsimp only
          apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvpy); apply pb_mul_vv; dsimp only
          apply pb_sub_vv; dsimp only
          intro Js2 ⟨hJs2, _⟩; suffices h : ∀ c, Js2.1 (c, ()) mlI from ⟨fun _ => h _, fun _ => h _⟩
          intro c; apply hJs2; clear hJs2; exact hCmp2 c
        · intro _
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvP); apply pb_mul_vi; dsimp only
          apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvkz); apply pb_mul_vv; dsimp only
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvP); apply pb_mul_vi; dsimp only
          apply pb_add_vv; dsimp only; apply pb_add_vi; dsimp only
          apply vkPoly_wp_load64 (vkPoly_load_eq hmI lvpz); apply pb_mul_vv; dsimp only
          apply pb_sub_vv; dsimp only
          intro Js3 ⟨hJs3, _⟩; suffices h : ∀ c, Js3.1 (c, ()) mlI from ⟨fun _ => h _, fun _ => h _⟩
          intro c; apply hJs3; clear hJs3; exact hCmp2 c
      intro cmp; apply hJcmp; clear hJcmp; dsimp only
      intro Jst ⟨hJst, _⟩
      apply pb_wp_cmp_jnz
      · intro _
        have ⟨hStP, hmIP⟩ := vkPoly_stFlat pos pvId (by omega) hmI
        apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lAuxP)
        apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only; apply vkPoly_wp_store64 hStP
        apply pb_sub_vi; dsimp only; apply hJst
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ihI (pos - 1, mv, ()) _ (by dsimp only; rw [hPos1N]; omega)
          ⟨hMv01, by dsimp only; rw [hPos1N]; omega, by dsimp only; rw [hPos1N]; omega,
            auxWsI.set pos.toNat pvId, by simp [hAuxLI], fun t ht1 ht2 => ?_, hmIP⟩
        by_cases heq : t = pos.toNat
        · subst heq; rw [vkPoly_getD_set_self _ (by omega)]; exact hPvLt
        · rw [vkPoly_getD_set_ne _ (Ne.symm heq)]; exact hAuxOkI t ht1 ht2
      · intro _; apply hJst; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ihI (pos, 0#64, ()) mlI
          (by rw [hMv1]; show pos.toNat + 0 < pos.toNat + 1; omega)
          ⟨Or.inl rfl, hPosGe, hPosLe, auxWsI, hAuxLI, hAuxOkI, hmI⟩
    apply hJexI; clear hJexI; dsimp only
    have ⟨hStK, hmIK⟩ := vkPoly_stFlat pos key (by omega) hmI
    apply pb_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lAuxP)
    apply pb_mul_vi; dsimp only; apply pb_add_vv; dsimp only; apply vkPoly_wp_store64 hStK
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have hIncSi := vkPoly_bv64_add1_toNat (x := si) (by omega)
    refine ihS (si + 1, ()) _ (pb_inc_dec hSiLt (by omega))
      ⟨by rw [hIncSi]; omega, Or.inl (pb_inc_le hSiLt (by omega)), auxWsI.set pos.toNat key,
       by simp [hAuxLI], fun t ht1 ht2 => ?_, hmIK⟩
    by_cases heq : t = pos.toNat
    · subst heq; rw [vkPoly_getD_set_self _ (by omega)]; exact hKeyLt
    · rw [vkPoly_getD_set_ne _ (Ne.symm heq)]; exact hAuxOkI t ht1 ht2
  intro _; exact hQ ll mlS (Or.inr hLlLeV) (hPack auxWsS mlS hAuxLS hmS)

#assert_std3 brep_vk_pbt_split_edge_wp

end LeanQbe.T.Examples.BRep.Proofs
