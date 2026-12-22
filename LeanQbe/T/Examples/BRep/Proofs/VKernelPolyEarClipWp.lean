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
# FrameCalc V2.10 Multi-Hole Ear-Clipping Entrypoint WP Proof (`25`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proof for:
* `25`: `brep_vk_bridge_and_earclip_face_wp`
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

/-! ## 1. Pure-GPR Step, Framing, & Orient2D/Tri2 Helpers -/

private theorem ec_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ec_jnz_e {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (he : c.val = false → wp Γ Q X e m) (ht : c.val = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.jnz c t e) m := ⟨ht, he⟩

private theorem ec_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem ec_sub_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ec_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ec_mul_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem ec_sext32_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0#32, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val]
  have heq : (0#32 : BitVec 32).signExtend 64 = 0#64 := by decide
  rw [heq]; exact h

private theorem ec_sext32_1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (1#64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1#32, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val]
  have heq : (1#32 : BitVec 32).signExtend 64 = 1#64 := by decide
  rw [heq]; exact h

private theorem ec_sext32_2 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (2#64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 2#32, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val]
  have heq : (2#32 : BitVec 32).signExtend 64 = 2#64 := by decide
  rw [heq]; exact h

private theorem ec_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem ec_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem ec_load_pt2_u {m : Mem 64} {base i : BitVec 64} {pts : List VkPolyPt2Model}
    (hRo : VkPolyPt2RoArrayAt base pts m) (hi : i.toNat < pts.length) :
    loadVal m i64 (base + i * 16) = some (BitVec.ofInt 64 (pts[i.toNat]'hi).u) := by
  change loadVal m i64 (base + i * 16#64) = _
  rw [vkPoly_bv64_mul_stride base i 16 (by decide)]; exact (hRo.2 i.toNat hi).2.2.1

private theorem ec_load_pt2_v {m : Mem 64} {base i : BitVec 64} {pts : List VkPolyPt2Model}
    (hRo : VkPolyPt2RoArrayAt base pts m) (hi : i.toNat < pts.length) :
    loadVal m i64 (base + i * 16 + 8) = some (BitVec.ofInt 64 (pts[i.toNat]'hi).v) := by
  change loadVal m i64 (base + i * 16#64 + 8#64) = _
  rw [vkPoly_bv64_mul_stride base i 16 (by decide)]; exact (hRo.2 i.toNat hi).2.2.2

private theorem ec_pt2_frame {A : Mem 64 → Prop} {mR m : Mem 64} {base : BitVec 64}
    {pts : List VkPolyPt2Model} (hm : (A ⋆ Eq mR) m) (h : VkPolyPt2RoArrayAt base pts mR) :
    VkPolyPt2RoArrayAt base pts m :=
  ⟨h.1, fun i hi => by
    have ⟨h1, h2, l1, l2⟩ := h.2 i hi
    exact ⟨h1, h2, vkPoly_load_eq hm l1, vkPoly_load_eq hm l2⟩⟩

private theorem ec_decTri2_set3 (ws : List (BitVec 64)) {i : Nat} (hi : 3 * i + 2 < ws.length)
    (w0 w1 w2 : BitVec 64) :
    let ws' := ((ws.set (3 * i) w0).set (3 * i + 1) w1).set (3 * i + 2) w2
    vkPolyDecTri2 ws' i = ⟨w0.toNat, w1.toNat, w2.toNat⟩ ∧
    ∀ k, k ≠ i → vkPolyDecTri2 ws' k = vkPolyDecTri2 ws k := by
  refine ⟨?_, fun k hne => ?_⟩
  · unfold vkPolyDecTri2
    simp only [vkPoly_getD_set_self, vkPoly_getD_set_ne, List.length_set,
      show 3 * i + 2 ≠ 3 * i by omega, show 3 * i + 1 ≠ 3 * i by omega,
      show 3 * i + 2 ≠ 3 * i + 1 by omega, show 3 * i < ws.length by omega,
      show 3 * i + 1 < ws.length by omega, hi, ne_eq, not_false_eq_true]
  · unfold vkPolyDecTri2
    simp only [vkPoly_getD_set_ne, show 3 * i + 2 ≠ 3 * k by omega,
      show 3 * i + 1 ≠ 3 * k by omega, show 3 * i ≠ 3 * k by omega,
      show 3 * i + 2 ≠ 3 * k + 1 by omega, show 3 * i + 1 ≠ 3 * k + 1 by omega,
      show 3 * i ≠ 3 * k + 1 by omega, show 3 * i + 2 ≠ 3 * k + 2 by omega,
      show 3 * i + 1 ≠ 3 * k + 2 by omega, show 3 * i ≠ 3 * k + 2 by omega,
      ne_eq, not_false_eq_true]

private theorem ec_orient2d_bv64 {a b c : VkPolyPt2Model}
    (ha : a.Bounded) (hb : b.Bounded) (hc : c.Bounded) :
    let bv := BitVec.ofInt 64 (vkPolyOrient2d
      ⟨(BitVec.ofInt 64 a.u).toInt, (BitVec.ofInt 64 a.v).toInt⟩
      ⟨(BitVec.ofInt 64 b.u).toInt, (BitVec.ofInt 64 b.v).toInt⟩
      ⟨(BitVec.ofInt 64 c.u).toInt, (BitVec.ofInt 64 c.v).toInt⟩)
    bv.toInt = vkPolyOrient2d a b c ∧
    -(2 ^ 39 : Int) ≤ vkPolyOrient2d a b c ∧ vkPolyOrient2d a b c ≤ 2 ^ 39 := by
  rcases ha with ⟨au1, au2, av1, av2⟩
  rcases hb with ⟨bu1, bu2, bv1, bv2⟩
  rcases hc with ⟨cu1, cu2, cv1, cv2⟩
  unfold vkPolyCoordBound at au1 au2 av1 av2 bu1 bu2 bv1 bv2 cu1 cu2 cv1 cv2
  have hm1 : (b.u - a.u).natAbs * (c.v - a.v).natAbs ≤ 524288 * 524288 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : (b.v - a.v).natAbs * (c.u - a.u).natAbs ≤ 524288 * 524288 :=
    Nat.mul_le_mul (by omega) (by omega)
  have he1 := Int.natAbs_mul (b.u - a.u) (c.v - a.v)
  have he2 := Int.natAbs_mul (b.v - a.v) (c.u - a.u)
  have hB : -(2 ^ 39 : Int) ≤ vkPolyOrient2d a b c ∧ vkPolyOrient2d a b c ≤ 2 ^ 39 := by
    unfold vkPolyOrient2d; omega
  refine ⟨?_, hB.1, hB.2⟩
  rw [vkPoly_bv64_ofInt_toInt (v := a.u) ⟨by omega, by omega⟩,
    vkPoly_bv64_ofInt_toInt (v := a.v) ⟨by omega, by omega⟩,
    vkPoly_bv64_ofInt_toInt (v := b.u) ⟨by omega, by omega⟩,
    vkPoly_bv64_ofInt_toInt (v := b.v) ⟨by omega, by omega⟩,
    vkPoly_bv64_ofInt_toInt (v := c.u) ⟨by omega, by omega⟩,
    vkPoly_bv64_ofInt_toInt (v := c.v) ⟨by omega, by omega⟩]
  change (BitVec.ofInt 64 (vkPolyOrient2d a b c)).toInt = vkPolyOrient2d a b c
  exact vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩

private theorem ec_trisArea2_step {pts : List VkPolyPt2Model} {tWs : List (BitVec 64)} {n : Nat}
    (hi : 3 * n + 2 < tWs.length) (ia ib ic : BitVec 64) :
    let tWs' := ((tWs.set (3 * n) ia).set (3 * n + 1) ib).set (3 * n + 2) ic
    vkPolyTrisArea2 pts ((List.range (n + 1)).map (vkPolyDecTri2 tWs')) =
      vkPolyTrisArea2 pts ((List.range n).map (vkPolyDecTri2 tWs)) +
        vkPolyOrient2d (pts.getD ia.toNat default) (pts.getD ib.toNat default)
          (pts.getD ic.toNat default) := by
  dsimp only
  have ⟨hSelf, hOth⟩ := ec_decTri2_set3 tWs hi ia ib ic
  have hPref : (List.range n).map (vkPolyDecTri2 (((tWs.set (3 * n) ia).set (3 * n + 1) ib).set
      (3 * n + 2) ic)) = (List.range n).map (vkPolyDecTri2 tWs) := by
    apply List.map_congr_left
    intro k hk; rw [List.mem_range] at hk; exact hOth k (by omega)
  unfold vkPolyTrisArea2
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, hPref, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, hSelf]

private theorem ec_pack_out {outPtr rPtr hoPtr hrPtr tPtr : BitVec 64}
    {rCap hCap tCap nt pad : Nat} {a2 : Int}
    {rWs hoWs hrWs tWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hRC56 : rCap < 2 ^ 56) (hHC56 : hCap < 2 ^ 56) (hTC56 : tCap < 2 ^ 56)
    (hNtLe : nt ≤ tCap) (hA2I : vkPolyInI64 a2) (hPad64 : pad < 2 ^ 64)
    (hrL : rWs.length = rCap) (hhoL : hoWs.length = hCap) (hhrL : hrWs.length = hCap)
    (htL : tWs.length = 3 * tCap)
    (hm : (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
      , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
      array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R) m) :
    (VkPolyEarOutAt outPtr rCap hCap tCap ((List.range nt).map (vkPolyDecTri2 tWs)) a2 ⋆ R) m := by
  obtain ⟨mO, mR, hu, hdj, hO, hR⟩ := sep_iff.mp (by fperm hm :
    ((array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
      , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
      array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs) ⋆ R) m)
  exact sep_iff.mpr ⟨mO, mR, hu, hdj,
    ⟨rPtr, hoPtr, hrPtr, tPtr, rWs, hoWs, hrWs, tWs, pad,
     hRC56, hHC56, hTC56, by simp; exact hNtLe, hA2I, hPad64, hrL, hhoL, hhrL, htL,
     by simp, by simpa using hO⟩, hR⟩

private theorem ec_reframe_rt {outPtr ptsPtr lpsPtr rPtr hoPtr hrPtr tPtr : BitVec 64}
    {pts : List VkPolyPt2Model} {loops : List VkPolyLoop2Model}
    {rCap hCap tCap nt pad : Nat} {a2 : Int}
    {rWs hoWs hrWs tWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
      , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
      array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkPolyPt2RoArrayAt ptsPtr pts mR ∧ VkPolyLoop2RoArrayAt lpsPtr loops mR) :
    ∃ mR, (array64 rPtr rWs ⋆ (array64 tPtr tWs ⋆ Eq mR)) m ∧
      loadVal mR i64 outPtr = some rPtr ∧
      loadVal mR i64 (outPtr + 40#64) = some tPtr ∧
      VkPolyPt2RoArrayAt ptsPtr pts mR ∧
      ∀ rWs' tWs' m', (array64 rPtr rWs' ⋆ (array64 tPtr tWs' ⋆ Eq mR)) m' →
        (array64 outPtr
          [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
          , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
          , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
         array64 rPtr rWs' ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆
         array64 tPtr tWs' ⋆ R) m' := by
  let hdr := array64 outPtr
    [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
    , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
    , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ]
  obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
    ((array64 rPtr rWs ⋆ array64 tPtr tWs) ⋆
      (hdr ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ R)) m)
  obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
    ((hdr ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs) ⋆ R) mR)
  have hh : (hdr ⋆ (array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ R)) mR := by fperm hR
  exact ⟨mR, by have := sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩; fperm this,
    by simpa [BitVec.add_zero] using vkPoly_array64_load hh (idx := 0) (by simp),
    by simpa using vkPoly_array64_load hh (idx := 5) (by simp),
    ec_pt2_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0).1,
    fun _ _ _ h' => by have := vkPoly_sep_eq_weaken hR (by fperm h'); fperm this⟩

private theorem ec_store_hdr {outPtr rPtr hoPtr hrPtr tPtr : BitVec 64}
    {rCap hCap tCap nt0 pad0 : Nat} {a20 : Int} {ntBv a2Bv : BitVec 64}
    {rWs hoWs hrWs tWs : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    (hm : (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt0
      , BitVec.ofInt 64 a20, BitVec.ofNat 64 pad0 ] ⋆
      array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R) ml) :
    let m1 := storeMem ml i64 (outPtr + BitVec.ofNat 64 (8 * 7)) ntBv
    let m2 := storeMem m1 i64 (outPtr + BitVec.ofNat 64 (8 * 8)) a2Bv
    let m3 := storeMem m2 i64 (outPtr + BitVec.ofNat 64 (8 * 9)) 0#64
    storeOk ml i64 (outPtr + BitVec.ofNat 64 (8 * 7)) ∧
    storeOk m1 i64 (outPtr + BitVec.ofNat 64 (8 * 8)) ∧
    storeOk m2 i64 (outPtr + BitVec.ofNat 64 (8 * 9)) ∧
    (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 ntBv.toNat
      , BitVec.ofInt 64 a2Bv.toInt, BitVec.ofNat 64 0 ] ⋆
      array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R) m3 := by
  have hm0 : (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt0
      , BitVec.ofInt 64 a20, BitVec.ofNat 64 pad0 ] ⋆
      (array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R)) ml := by
    fperm hm
  have ⟨hO1, hm1⟩ := vkPoly_stIdx 7 ntBv (by simp) hm0
  have ⟨hO2, hm2⟩ := vkPoly_stIdx 8 a2Bv (by simp) hm1
  have ⟨hO3, hm3⟩ := vkPoly_stIdx 9 0#64 (by simp) hm2
  simp only [List.set] at hm3
  refine ⟨hO1, hO2, hO3, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
  fperm hm3

private def EcTrisOk (pts : List VkPolyPt2Model) (tWs : List (BitVec 64)) (n : Nat) : Prop :=
  ∀ k, k < n →
    let t := vkPolyDecTri2 tWs k
    t.i0 < pts.length ∧ t.i1 < pts.length ∧ t.i2 < pts.length ∧
    0 < vkPolyOrient2d (pts.getD t.i0 default) (pts.getD t.i1 default) (pts.getD t.i2 default)

private theorem ec_tris_step {pts : List VkPolyPt2Model} {tWs : List (BitVec 64)}
    {tCap : Nat} {nTris accA2 ia ib ic : BitVec 64}
    (htL : tWs.length = 3 * tCap) (hnLt : nTris.toNat < tCap) (hnMax : nTris.toNat ≤ 4224)
    (hia : ia.toNat < pts.length) (hib : ib.toNat < pts.length) (hic : ic.toNat < pts.length)
    (hBndA : (pts[ia.toNat]'hia).Bounded) (hBndB : (pts[ib.toNat]'hib).Bounded)
    (hBndC : (pts[ic.toNat]'hic).Bounded)
    (hPos : 0 < vkPolyOrient2d (pts[ia.toNat]'hia) (pts[ib.toNat]'hib) (pts[ic.toNat]'hic))
    (hTOk : EcTrisOk pts tWs nTris.toNat)
    (hAccEq : accA2.toInt = vkPolyTrisArea2 pts ((List.range nTris.toNat).map (vkPolyDecTri2 tWs)))
    (hAccB1 : -(nTris.toNat * 2 ^ 39 : Int) ≤ accA2.toInt)
    (hAccB2 : accA2.toInt ≤ nTris.toNat * 2 ^ 39) :
    let oriBv := BitVec.ofInt 64 (vkPolyOrient2d
      ⟨(BitVec.ofInt 64 (pts[ia.toNat]'hia).u).toInt,
       (BitVec.ofInt 64 (pts[ia.toNat]'hia).v).toInt⟩
      ⟨(BitVec.ofInt 64 (pts[ib.toNat]'hib).u).toInt,
       (BitVec.ofInt 64 (pts[ib.toNat]'hib).v).toInt⟩
      ⟨(BitVec.ofInt 64 (pts[ic.toNat]'hic).u).toInt,
       (BitVec.ofInt 64 (pts[ic.toNat]'hic).v).toInt⟩)
    let tWs' := ((tWs.set (3 * nTris.toNat) ia).set (3 * nTris.toNat + 1) ib).set
      (3 * nTris.toNat + 2) ic
    EcTrisOk pts tWs' (nTris + 1).toNat ∧
    (accA2 + oriBv).toInt =
      vkPolyTrisArea2 pts ((List.range (nTris + 1).toNat).map (vkPolyDecTri2 tWs')) ∧
    -((nTris + 1).toNat * 2 ^ 39 : Int) ≤ (accA2 + oriBv).toInt ∧
    (accA2 + oriBv).toInt ≤ (nTris + 1).toNat * 2 ^ 39 := by
  dsimp only
  have ⟨hOriEq, hOriB1, hOriB2⟩ := ec_orient2d_bv64 hBndA hBndB hBndC
  have hNtInc : (nTris + 1).toNat = nTris.toNat + 1 :=
    vkPoly_bv64_add1_toNat (x := nTris) (by omega)
  let oriBv : BitVec 64 := BitVec.ofInt 64 (vkPolyOrient2d
    ⟨(BitVec.ofInt 64 (pts[ia.toNat]'hia).u).toInt,
     (BitVec.ofInt 64 (pts[ia.toNat]'hia).v).toInt⟩
    ⟨(BitVec.ofInt 64 (pts[ib.toNat]'hib).u).toInt,
     (BitVec.ofInt 64 (pts[ib.toNat]'hib).v).toInt⟩
    ⟨(BitVec.ofInt 64 (pts[ic.toNat]'hic).u).toInt,
     (BitVec.ofInt 64 (pts[ic.toNat]'hic).v).toInt⟩)
  have hAdd : (accA2 + oriBv).toInt = accA2.toInt +
      vkPolyOrient2d (pts[ia.toNat]'hia) (pts[ib.toNat]'hib) (pts[ic.toNat]'hic) := by
    rw [BitVec.toInt_add, show oriBv.toInt = _ from hOriEq,
      Int.bmod_eq_of_le (by omega) (by omega)]
  have ⟨hSelf, hOth⟩ := ec_decTri2_set3 tWs (i := nTris.toNat) (by omega) ia ib ic
  refine ⟨?_, ?_,
    by rw [hNtInc]; change -((nTris.toNat + 1 : Nat) * 2 ^ 39 : Int) ≤ (accA2 + oriBv).toInt
       rw [hAdd]; omega,
    by rw [hNtInc]; change (accA2 + oriBv).toInt ≤ (nTris.toNat + 1 : Nat) * 2 ^ 39
       rw [hAdd]; omega⟩
  · intro j hj; rw [hNtInc] at hj
    by_cases hlt : j < nTris.toNat
    · dsimp only; rw [hOth j (by omega)]; exact hTOk j hlt
    · have hjEq : j = nTris.toNat := by omega
      subst hjEq; dsimp only; rw [hSelf]
      exact ⟨hia, hib, hic, by
        rw [vkPoly_getD_eq pts hia, vkPoly_getD_eq pts hib, vkPoly_getD_eq pts hic]; exact hPos⟩
  · change (accA2 + oriBv).toInt = _
    rw [hNtInc, hAdd, ec_trisArea2_step (by omega) ia ib ic, ← hAccEq,
      vkPoly_getD_eq pts hia, vkPoly_getD_eq pts hib, vkPoly_getD_eq pts hic]

/-! ## 2. `25`: `brep_vk_bridge_and_earclip_face_wp` -/

private theorem ec_ld_ring {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {R : Mem 64 → Prop}
    {base i : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hi : i.toNat < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : wp Γ Q X (k (ws[i.toNat]'hi)) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i, Arg.imm 8#64, ())) fun p =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var base, Arg.var p.fst, ())) fun p2 =>
        Expr.load i64 (Arg.var p2.fst) k) m :=
  ⟨ws[i.toNat]'hi, vkPoly_load_arr_flat i hi hm, hk⟩

private theorem ec_ld_pt2_uv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i : BitVec 64} {pts : List VkPolyPt2Model}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hRo : VkPolyPt2RoArrayAt base pts m) (hi : i.toNat < pts.length)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (pts[i.toNat]'hi).u)
      (BitVec.ofInt 64 (pts[i.toNat]'hi).v)) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i, Arg.imm 16#64, ())) fun p =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var base, Arg.var p.fst, ())) fun p2 =>
        Expr.load i64 (Arg.var p2.fst) fun u =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i, Arg.imm 16#64, ())) fun p3 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var base, Arg.var p3.fst, ())) fun p4 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p4.fst, Arg.imm 8#64, ())) fun p5 =>
                Expr.load i64 (Arg.var p5.fst) fun v => k u v) m :=
  ⟨_, ec_load_pt2_u hRo hi, _, ec_load_pt2_v hRo hi, hk⟩

private theorem ec_st_tri3 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {A : Mem 64 → Prop} {mR m : Mem 64} {outPtr tPtr nTris ia ib ic : BitVec 64}
    {tWs : List (BitVec 64)} {k : Expr Val Cont rs}
    (hi : 3 * nTris.toNat + 2 < tWs.length)
    (hm : (A ⋆ (array64 tPtr tWs ⋆ Eq mR)) m)
    (hOutT : loadVal mR i64 (outPtr + 40#64) = some tPtr)
    (hk : ∀ m', (A ⋆ (array64 tPtr (((tWs.set (3 * nTris.toNat) ia).set
        (3 * nTris.toNat + 1) ib).set (3 * nTris.toNat + 2) ic) ⋆ Eq mR)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 40#64, ())) fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun t0 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nTris, Arg.imm 24#64, ())) fun p1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var t0, Arg.var p1.fst, ())) fun p2 =>
            Expr.store (t := i64) (Arg.var ia) (Arg.var p2.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 40#64, ())) fun p3 =>
                Expr.load i64 (Arg.var p3.fst) fun t1 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nTris, Arg.imm 24#64, ())) fun p4 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var t1, Arg.var p4.fst, ())) fun p5 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p5.fst, Arg.imm 8#64, ()))
                        fun p6 =>
                        Expr.store (t := i64) (Arg.var ib) (Arg.var p6.fst)
                          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 40#64, ()))
                            fun p7 =>
                            Expr.load i64 (Arg.var p7.fst) fun t2 =>
                              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nTris, Arg.imm 24#64, ()))
                                fun p8 =>
                                Expr.let_ (Op.mk (OpCode.add i64)
                                  (Arg.var t2, Arg.var p8.fst, ())) fun p9 =>
                                  Expr.let_ (Op.mk (OpCode.add i64)
                                    (Arg.var p9.fst, Arg.imm 16#64, ())) fun p10 =>
                                    Expr.store (t := i64) (Arg.var ic) (Arg.var p10.fst)
                                      k))) m := by
  have ⟨hT0, hmT1⟩ := vkPoly_st0 nTris 3 ia (by decide) (by omega) (vkPoly_sep_swap hm)
  have ⟨hT1, hmT2⟩ := vkPoly_stOff nTris 3 1 ib (by decide) (by simp; omega) hmT1
  have ⟨hT2, hmT3⟩ := vkPoly_stOff nTris 3 2 ic (by decide) (by simp; omega) hmT2
  exact ⟨_, vkPoly_load_eq2 hm hOutT, hT0, _, vkPoly_load_eq2 (vkPoly_sep_swap hmT1) hOutT, hT1,
    _, vkPoly_load_eq2 (vkPoly_sep_swap hmT2) hOutT, hT2, hk _ (vkPoly_sep_swap hmT3)⟩

private theorem ec_slot_caps {outPtr : BitVec 64} {rCap hCap tCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmSlots : (VkPolyEarOutSlots outPtr rCap hCap tCap ⋆ R) m) :
    rCap < 2 ^ 56 ∧ hCap < 2 ^ 56 ∧ tCap < 2 ^ 56 ∧
    loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 rCap) ∧
    loadVal m i64 (outPtr + 32#64) = some (BitVec.ofNat 64 hCap) ∧
    loadVal m i64 (outPtr + 48#64) = some (BitVec.ofNat 64 tCap) ∧
    ∃ tris0 a20, (VkPolyEarOutAt outPtr rCap hCap tCap tris0 a20 ⋆ R) m := by
  obtain ⟨mSl, mR0, hu0, hdj0, ⟨tris0, a20, hOut0⟩, hRm0⟩ := sep_iff.mp hmSlots
  have hAt : (VkPolyEarOutAt outPtr rCap hCap tCap tris0 a20 ⋆ R) m :=
    sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hOut0, hRm0⟩
  rcases hOut0 with ⟨rPtr0, hoPtr0, hrPtr0, tPtr0, rWs0, hoWs0, hrWs0, tWs0, pad0,
    hRC56, hHC56, hTC56, _, _, _, _, _, _, _, _, hOutSep0⟩
  have hmOutAt0 : (array64 outPtr
      [ rPtr0, BitVec.ofNat 64 rCap, hoPtr0, hrPtr0, BitVec.ofNat 64 hCap
      , tPtr0, BitVec.ofNat 64 tCap, BitVec.ofNat 64 tris0.length
      , BitVec.ofInt 64 a20, BitVec.ofNat 64 pad0 ] ⋆
      (array64 rPtr0 rWs0 ⋆ array64 hoPtr0 hoWs0 ⋆ array64 hrPtr0 hrWs0 ⋆
        array64 tPtr0 tWs0 ⋆ R)) m := by
    have h1 : ((array64 outPtr
        [ rPtr0, BitVec.ofNat 64 rCap, hoPtr0, hrPtr0, BitVec.ofNat 64 hCap
        , tPtr0, BitVec.ofNat 64 tCap, BitVec.ofNat 64 tris0.length
        , BitVec.ofInt 64 a20, BitVec.ofNat 64 pad0 ] ⋆
        array64 rPtr0 rWs0 ⋆ array64 hoPtr0 hoWs0 ⋆ array64 hrPtr0 hrWs0 ⋆
        array64 tPtr0 tWs0) ⋆ R) m := sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hOutSep0, hRm0⟩
    fperm h1
  exact ⟨hRC56, hHC56, hTC56,
    by simpa using vkPoly_array64_load hmOutAt0 (idx := 1) (by simp),
    by simpa using vkPoly_array64_load hmOutAt0 (idx := 4) (by simp),
    by simpa using vkPoly_array64_load hmOutAt0 (idx := 6) (by simp),
    tris0, a20, hAt⟩

private theorem ec_load_expA2 {outPtr rPtr hoPtr hrPtr tPtr : BitVec 64}
    {rCap hCap tCap nt1 pad1 : Nat} {expA2 : Int}
    {rWs1 hoWs1 hrWs1 tWs1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm1 : (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt1
      , BitVec.ofInt 64 expA2, BitVec.ofNat 64 pad1 ] ⋆
      array64 rPtr rWs1 ⋆ array64 hoPtr hoWs1 ⋆ array64 hrPtr hrWs1 ⋆
      array64 tPtr tWs1 ⋆ R) m1) :
    loadVal m1 i64 (outPtr + 64#64) = some (BitVec.ofInt 64 expA2) := by
  have h1 : (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt1
      , BitVec.ofInt 64 expA2, BitVec.ofNat 64 pad1 ] ⋆
      (array64 rPtr rWs1 ⋆ array64 hoPtr hoWs1 ⋆ array64 hrPtr hrWs1 ⋆
        array64 tPtr tWs1 ⋆ R)) m1 := by fperm hm1
  simpa using vkPoly_array64_load h1 (idx := 8) (by simp)

public theorem brep_vk_bridge_and_earclip_face_wp (Γ : Env)
    (hPrep : Γ.Has "brep_vk_ear_prep_holes" brepVkEarPrepHolesSpec)
    (hBridgeAll : Γ.Has "brep_vk_ear_bridge_all" brepVkEarBridgeAllSpec)
    (hOri : Γ.Has "brep_vk_orient2d" brepVkOrient2dSpec) :
    ∀ xs m Q X, brepVkBridgeAndEarclipFaceSpec xs m Q X →
      Func.wp Γ brep_vk_bridge_and_earclip_face.body xs m Q X := by
  dsimp only [brep_vk_bridge_and_earclip_face]
  rintro ⟨ptsPtr, npBv, lpsPtr, nlBv, outPtr, ⟨⟩⟩ m Q X
    ⟨pts, loops, rCap, hCap, tCap, R, hNpEq, hNlEq, hmSlots, hRoR, hQ⟩
  have ⟨hRC560, hHC560, hTC560, hLrCap, hLhCap, hLtCap, tris0, a20, hAt0⟩ := ec_slot_caps hmSlots
  have hFail6M : Q (6#64, ()) m :=
    hQ 6#64 tris0 a20 m (Or.inr (Or.inr (Or.inr rfl))) hAt0 (fun h => absurd h (by decide))
  have hFail5M : Q (5#64, ()) m :=
    hQ 5#64 tris0 a20 m (Or.inr (Or.inr (Or.inl rfl))) hAt0 (fun h => absurd h (by decide))
  dsimp only [Func.wp, brep_vk_bridge_and_earclip_face_body]
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6M)
  intro hcNlNe0; apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6M)
  intro hcNlLe; apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6M)
  intro hcNpGe3; apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6M)
  intro hcNpLe
  have hNlGe1 : 1 ≤ loops.length := by
    cases Nat.eq_zero_or_pos nlBv.toNat with
    | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) (vkPoly_eq_false hcNlNe0) | inr hp => omega
  have hNlMax : loops.length ≤ vkPolyMaxEarLoops := by
    have h := vkPoly_ugt_false hcNlLe; rw [show (64 : BitVec 64).toNat = 64 from rfl] at h
    change loops.length ≤ 64; omega
  have hNpGe3 : 3 ≤ pts.length := by
    have h := vkPoly_ult_false hcNpGe3; rw [show (3 : BitVec 64).toNat = 3 from rfl] at h; omega
  have hNpMax : pts.length ≤ vkPolyMaxEarPts := by
    have h := vkPoly_ugt_false hcNpLe; rw [show (4096 : BitVec 64).toNat = 4096 from rfl] at h
    change pts.length ≤ 4096; omega
  have hNl64 : loops.length ≤ 64 := hNlMax; have hNp4096 : pts.length ≤ 4096 := hNpMax
  apply ec_sub_vi; dsimp only; apply ec_mul_iv; dsimp only; apply ec_add_vv; dsimp only
  apply ec_sub_vi; dsimp only
  have hNeedRN : (npBv + (2 : BitVec 64) * (nlBv - (1 : BitVec 64))).toNat =
      pts.length + 2 * (loops.length - 1) := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl; have h2 : (2 : BitVec 64).toNat = 2 := rfl
    have hSub : (nlBv - (1 : BitVec 64)).toNat = loops.length - 1 := by
      rw [vkPoly_bv64_sub_toNat (by omega), h1]; omega
    have hMul : ((2 : BitVec 64) * (nlBv - (1 : BitVec 64))).toNat = 2 * (loops.length - 1) := by
      rw [vkPoly_bv64_mul_toNat (by rw [h2, hSub]; omega), h2, hSub]
    rw [vkPoly_bv64_add_toNat (by omega), hMul]; omega
  have hNeedTN : ((npBv + (2 : BitVec 64) * (nlBv - (1 : BitVec 64))) - (2 : BitVec 64)).toNat =
      pts.length + 2 * (loops.length - 1) - 2 := by
    rw [vkPoly_bv64_sub_toNat (by rw [show (2 : BitVec 64).toNat = 2 from rfl, hNeedRN]; omega),
      hNeedRN]; rfl
  have hF5 : ∀ {c : Bool} {e : Expr Val Cont [i64]}, (c = false → wp Γ Q X e m) →
      wp Γ Q X (Expr.jnz (Arg.var c) (Expr.ret (Arg.imm 5#64, ())) e) m := fun he =>
    ⟨fun _ => hFail5M, he⟩
  apply ec_add_vi; dsimp only; apply vkPoly_wp_load64 hLrCap; apply vkPoly_wp_let
  dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]; apply hF5; intro hcRCap
  apply ec_add_vi; dsimp only; apply vkPoly_wp_load64 hLtCap; apply vkPoly_wp_let
  dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]; apply hF5; intro hcTCap
  apply ec_add_vi; dsimp only; apply vkPoly_wp_load64 hLhCap; apply vkPoly_wp_let
  dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]; apply hF5; intro hcHCap
  have hRCapOk : pts.length + 2 * (loops.length - 1) ≤ rCap := by
    have h := vkPoly_ult_false hcRCap; rw [vkPoly_bv64_ofNat_toNat (by omega), hNeedRN] at h; omega
  have hTCapOk : pts.length + 2 * (loops.length - 1) - 2 ≤ tCap := by
    have h := vkPoly_ult_false hcTCap; rw [vkPoly_bv64_ofNat_toNat (by omega), hNeedTN] at h; omega
  have hHCapOk : loops.length ≤ hCap := by
    have h := vkPoly_ult_false hcHCap; rw [vkPoly_bv64_ofNat_toNat (by omega)] at h; omega
  apply wp_call_of_spec; apply hPrep; dsimp only [vals, Arg.val]
  refine ⟨pts, loops, rCap, hCap, tCap, R, hNpEq, hNlEq, hNlGe1, hNlMax, hNpGe3, hNpMax, hHCapOk,
    hmSlots, hRoR, fun rcP rPtr hoPtr hrPtr tPtr rWs1 hoWs1 hrWs1 tWs1 nt1 pad1 expA2 m1
      hrcP hRC56 hHC56 hTC56 hNtLe1 hExpI hPad1 hrL1 hhoL1 hhrL1 htL1 hm1 hPrepOk => ?_⟩
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro hcPNe1
    have hrc36 : rcP = 1#64 ∨ rcP = 3#64 ∨ rcP = 5#64 ∨ rcP = 6#64 := by
      rcases hrcP with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    exact hQ rcP _ expA2 m1 hrc36
      (ec_pack_out hRC56 hHC56 hTC56 hNtLe1 hExpI hPad1 hrL1 hhoL1 hhrL1 htL1 hm1)
      (fun h => absurd h (vkPoly_ne_true hcPNe1))
  intro hcPEq1
  have ⟨hInWf, hExpEq, _, hHoHr1, hSum1, hHo01⟩ := hPrepOk (vkPoly_ne_false hcPEq1)
  have hAllBnd : ∀ k (hk : k < pts.length), (pts[k]'hk).Bounded := hInWf.2.2.2.2.1
  apply ec_add_vi; dsimp only; apply vkPoly_wp_load64 (ec_load_expA2 hm1)
  apply wp_call_of_spec; apply hBridgeAll; dsimp only [vals, Arg.val]
  refine ⟨pts, loops, rPtr, hoPtr, hrPtr, tPtr, rCap, hCap, tCap, nt1, pad1, expA2,
    rWs1, hoWs1, hrWs1, tWs1, R, hNlEq, hInWf, hRCapOk, hHCapOk, hRC56, hHC56, hTC56,
    hNtLe1, hExpI, hPad1, hrL1, hhoL1, hhrL1, htL1, hHoHr1, hSum1, hHo01, hm1, hRoR,
    fun rlen0 rWs2 m2 hrL2 hm2 hBrOk => ?_⟩
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro _
    exact hQ 3#64 _ expA2 m2 (Or.inr (Or.inl rfl))
      (ec_pack_out hRC56 hHC56 hTC56 hNtLe1 hExpI hPad1 hrL2 hhoL1 hhrL1 htL1 hm2)
      (fun h => absurd h (by decide))
  intro hcRlenEq
  have hRlen0Eq : rlen0.toNat = pts.length + 2 * (loops.length - 1) := by
    have := congrArg BitVec.toNat (vkPoly_ne_false hcRlenEq); rwa [hNeedRN] at this
  have hR2Ok : ∀ k, k < rlen0.toNat → (rWs2.getD k 0#64).toNat < pts.length := by
    rcases hBrOk with rfl | ⟨_, hOk⟩
    · simp at hRlen0Eq; omega
    · exact hOk
  obtain ⟨mR1, hmRT0, hOutR1, hOutT1, hPts1, hBack1⟩ := ec_reframe_rt hm2 hRoR
  apply vkPoly_ld_sep2 hmRT0 hOutR1
  -- Outer ear-clip loop (`while (rlen > 3)`)
  floop_inv
    (inv := fun (rlen, nTris, accA2, ()) ml =>
      3 ≤ rlen.toNat ∧ rlen.toNat + nTris.toNat = pts.length + 2 * (loops.length - 1) ∧
      ∃ rWs tWs : List (BitVec 64), rWs.length = rCap ∧ tWs.length = 3 * tCap ∧
        (array64 rPtr rWs ⋆ (array64 tPtr tWs ⋆ Eq mR1)) ml ∧
        (∀ k, k < rlen.toNat → (rWs.getD k 0#64).toNat < pts.length) ∧
        EcTrisOk pts tWs nTris.toNat ∧
        accA2.toInt = vkPolyTrisArea2 pts ((List.range nTris.toNat).map (vkPolyDecTri2 tWs)) ∧
        -(nTris.toNat * 2 ^ 39 : Int) ≤ accA2.toInt ∧ accA2.toInt ≤ nTris.toNat * 2 ^ 39)
    (μ := fun (rlen, _, _, ()) => rlen.toNat)
  · fjump; exact ⟨by omega, by simp [hRlen0Eq], rWs2, tWs1, hrL2, htL1, hmRT0, hR2Ok,
      fun _ h => False.elim (Nat.not_lt_zero _ h), rfl, by simp, by simp⟩
  rename_i mlO ihO hrlenGe3 hSumRN rWsO tWsO hrLO htLO hmlO hROk hTOk hAccEq hAccB1 hAccB2
  have hFail3 : ∀ rWs' tWs' ml', rWs'.length = rCap → tWs'.length = 3 * tCap →
      (array64 rPtr rWs' ⋆ (array64 tPtr tWs' ⋆ Eq mR1)) ml' → Q (3#64, ()) ml' :=
    fun rWs' tWs' ml' hr' ht' hm' =>
      hQ 3#64 _ expA2 ml' (Or.inr (Or.inl rfl))
        (ec_pack_out hRC56 hHC56 hTC56 hNtLe1 hExpI hPad1 hr' hhoL1 hhrL1 ht'
          (hBack1 rWs' tWs' ml' hm'))
        (fun h => absurd h (by decide))
  constructor
  · intro hcGt3
    dsimp only [Arg.val] at hcGt3
    have hrlenGt3 : 3 < rlen.toNat := by
      have := vkPoly_ugt_true hcGt3
      rw [show (3 : BitVec 64).toNat = 3 from rfl] at this; exact this
    floop_inv
      (inv := fun (rlen', nTris', accA2', clipped, k, ()) ml =>
        3 ≤ rlen'.toNat ∧ rlen'.toNat + nTris'.toNat = pts.length + 2 * (loops.length - 1) ∧
        (clipped = 0#64 → rlen = rlen' ∧ k.toNat ≤ rlen.toNat) ∧
        (clipped ≠ 0#64 → rlen'.toNat < rlen.toNat) ∧
        ∃ rWs tWs : List (BitVec 64), rWs.length = rCap ∧ tWs.length = 3 * tCap ∧
          (array64 rPtr rWs ⋆ (array64 tPtr tWs ⋆ Eq mR1)) ml ∧
          (∀ j, j < rlen'.toNat → (rWs.getD j 0#64).toNat < pts.length) ∧
          EcTrisOk pts tWs nTris'.toNat ∧
          accA2'.toInt = vkPolyTrisArea2 pts ((List.range nTris'.toNat).map (vkPolyDecTri2 tWs)) ∧
          -(nTris'.toNat * 2 ^ 39 : Int) ≤ accA2'.toInt ∧ accA2'.toInt ≤ nTris'.toNat * 2 ^ 39)
      (μ := fun (_, _, _, clipped, k, ()) =>
        if clipped = 0#64 then (rlen.toNat - k.toNat) + 1 else 0)
    · fjump; exact ⟨by omega, hSumRN, fun _ => ⟨rfl, Nat.zero_le _⟩, fun h => absurd rfl h,
        rWsO, tWsO, hrLO, htLO, hmlO, hROk, hTOk, hAccEq, hAccB1, hAccB2⟩
    rename_i mlK ihK hrlen'Ge3 hSum' hClip0 hClip1 rWsK tWsK hrLK htLK hmlK hROkK hTOkK hAccEqK
      hAccB1K hAccB2K
    apply wp_join_group (ts := []) (P := fun _ ml' => mlK = ml')
    · rintro _JexK ⟨⟩ ml' rfl
      simp only [Blocks.get]
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      constructor
      · intro _; exact hFail3 rWsK tWsK mlK hrLK htLK hmlK
      · intro hcClNe0
        apply ihO (rlen', nTris', accA2', ()) mlK (hClip1 (vkPoly_eq_false hcClNe0))
        exact ⟨hrlen'Ge3, hSum', rWsK, tWsK, hrLK, htLK, hmlK, hROkK, hTOkK, hAccEqK,
          hAccB1K, hAccB2K⟩
    · intro JexK hJexK
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply ec_jnz_e; · (intro _; exact hJexK () mlK rfl)
      intro hcKLt
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply ec_jnz_e; · (intro _; exact hJexK () mlK rfl)
      intro hcClEq0
      have hCl0 : clipped = 0#64 := vkPoly_eq_true hcClEq0
      have ⟨hrEq, hkLe⟩ := hClip0 hCl0; subst hrEq; subst hCl0
      have hkLt : k.toNat < rlen.toNat := vkPoly_ult_true hcKLt
      apply ec_sub_vi; dsimp only
      apply wp_join_group (ts := [i64])
        (P := fun (kp, ()) ml' => mlK = ml' ∧ kp.toNat < rlen.toNat)
      · rintro _Jkp ⟨kp, ⟨⟩⟩ ml' ⟨rfl, hkpLt⟩
        simp only [Blocks.get]
        apply ec_add_vi; dsimp only
        apply wp_join_group (ts := [i64])
          (P := fun (kn, ()) ml' => mlK = ml' ∧ kn.toNat < rlen.toNat)
        · rintro _Jkn ⟨kn, ⟨⟩⟩ ml' ⟨rfl, hknLt⟩
          simp only [Blocks.get]
          have hIaEq : rWsK[kp.toNat]'(by omega) = rWsK.getD kp.toNat 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hIbEq : rWsK[k.toNat]'(by omega) = rWsK.getD k.toNat 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hIcEq : rWsK[kn.toNat]'(by omega) = rWsK.getD kn.toNat 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hIaLt : (rWsK[kp.toNat]'(by omega)).toNat < pts.length := by
            rw [hIaEq]; exact hROkK _ hkpLt
          have hIbLt : (rWsK[k.toNat]'(by omega)).toNat < pts.length := by
            rw [hIbEq]; exact hROkK _ hkLt
          have hIcLt : (rWsK[kn.toNat]'(by omega)).toNat < pts.length := by
            rw [hIcEq]; exact hROkK _ hknLt
          have hPtsK := ec_pt2_frame (A := array64 rPtr rWsK ⋆ array64 tPtr tWsK)
            (by fperm hmlK) hPts1
          apply ec_ld_ring (by omega) hmlK
          apply ec_ld_ring (by omega) hmlK
          apply ec_ld_ring (by omega) hmlK
          apply ec_ld_pt2_uv hPtsK hIaLt
          apply ec_ld_pt2_uv hPtsK hIbLt
          apply ec_ld_pt2_uv hPtsK hIcLt
          apply wp_call_of_spec; apply hOri; dsimp only [brepVkOrient2dSpec, vals, Arg.val]
          have ⟨hA2Exact, _, _⟩ := ec_orient2d_bv64 (hAllBnd _ hIaLt)
            (hAllBnd _ hIbLt) (hAllBnd _ hIcLt)
          apply wp_join_group (ts := [i64, i64, i64, i64])
            (P := fun (rl', nt', a2', cl', ()) ml' =>
              3 ≤ rl'.toNat ∧ rl'.toNat + nt'.toNat = pts.length + 2 * (loops.length - 1) ∧
              (cl' = 0#64 → rlen = rl') ∧ (cl' ≠ 0#64 → rl'.toNat < rlen.toNat) ∧
              ∃ rWs tWs : List (BitVec 64), rWs.length = rCap ∧ tWs.length = 3 * tCap ∧
                (array64 rPtr rWs ⋆ (array64 tPtr tWs ⋆ Eq mR1)) ml' ∧
                (∀ j, j < rl'.toNat → (rWs.getD j 0#64).toNat < pts.length) ∧
                EcTrisOk pts tWs nt'.toNat ∧
                a2'.toInt = vkPolyTrisArea2 pts ((List.range nt'.toNat).map (vkPolyDecTri2 tWs)) ∧
                -(nt'.toNat * 2 ^ 39 : Int) ≤ a2'.toInt ∧ a2'.toInt ≤ nt'.toNat * 2 ^ 39)
          · rintro _Ja2 ⟨rl', nt', a2', cl', ⟨⟩⟩ ml'
              ⟨h1, h2, h3, h4, rWs', tWs', hr', ht', hml', hR', hT', hA', hB1', hB2'⟩
            simp only [Blocks.get]
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            apply ihK (rl', nt', a2', cl', k + 1, ()) ml'
              (by dsimp only; by_cases hc : cl' = 0#64
                  · simp only [hc, ↓reduceIte]; have := ec_inc_dec hkLt (by omega); omega
                  · simp only [hc, ↓reduceIte]; omega)
            dsimp only
            exact ⟨h1, h2, fun hc => ⟨h3 hc, ec_inc_le hkLt (by omega)⟩, h4,
              rWs', tWs', hr', ht', hml', hR', hT', hA', hB1', hB2'⟩
          · intro Ja2 hJa2
            have hNoClip : Ja2 (rlen, nTris', accA2', 0#64, ()) mlK :=
              hJa2 _ mlK ⟨hrlen'Ge3, hSum', fun _ => rfl, fun h => absurd rfl h,
                rWsK, tWsK, hrLK, htLK, hmlK, hROkK, hTOkK, hAccEqK, hAccB1K, hAccB2K⟩
            apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            apply ec_jnz_e; · (intro _; exact hNoClip)
            intro hcA2Pos
            have hA2Pos : 0 < vkPolyOrient2d (pts[(rWsK[kp.toNat]'(by omega)).toNat]'hIaLt)
                (pts[(rWsK[k.toNat]'(by omega)).toNat]'hIbLt)
                (pts[(rWsK[kn.toNat]'(by omega)).toNat]'hIcLt) := by
              have h := vkPoly_sgt_true hcA2Pos
              rw [show (0 : BitVec 64).toInt = 0 from rfl, hA2Exact] at h; exact h
            floop_inv
              (inv := fun (ok, j, ()) ml => mlK = ml ∧ j.toNat ≤ rlen.toNat)
              (μ := fun (ok, j, ()) => if ok = 0#64 then 0 else (rlen.toNat - j.toNat) + 1)
            · fjump; exact ⟨rfl, Nat.zero_le _⟩
            rename_i ihJ hjLe
            apply wp_join_group (ts := []) (P := fun _ ml' => mlK = ml')
            · rintro _JexJ ⟨⟩ ml' rfl
              simp only [Blocks.get]
              intro JsO ⟨hJsO, _⟩
              have hNoClip' : JsO.1 (rlen, nTris', accA2', 0#64, ()) mlK := hJsO _ mlK hNoClip
              apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              apply ec_jnz_e; · (intro _; exact hNoClip')
              intro _
              apply ec_st_tri3 (by omega) hmlK hOutT1; intro mT3 hmT3s
              apply ec_add_vi; dsimp only; apply ec_add_vv; dsimp only
              floop_inv
                (inv := fun (sh, ()) ml =>
                  k.toNat ≤ sh.toNat ∧ sh.toNat < rlen.toNat ∧
                  ∃ rWsS : List (BitVec 64), rWsS.length = rCap ∧
                    (array64 rPtr rWsS ⋆ (array64 tPtr
                      (((tWsK.set (3 * nTris'.toNat) (rWsK[kp.toNat]'(by omega))).set
                        (3 * nTris'.toNat + 1) (rWsK[k.toNat]'(by omega))).set
                        (3 * nTris'.toNat + 2) (rWsK[kn.toNat]'(by omega))) ⋆ Eq mR1)) ml ∧
                    ∀ j, j < rlen.toNat → (rWsS.getD j 0#64).toNat < pts.length)
                (μ := fun (sh, ()) => rlen.toNat - sh.toNat)
              · fjump; exact ⟨Nat.le_refl _, hkLt, rWsK, hrLK, hmT3s, hROkK⟩
              rename_i mlSh ihSh hshGe hshLt rWsSh hrLSh hmlSh hRShOk
              constructor
              · intro hcShLt
                dsimp only [lift2, Arg.val] at hcShLt
                have hsh1N : (sh + (1 : BitVec 64)).toNat = sh.toNat + 1 :=
                  vkPoly_bv64_add1_toNat (x := sh) (by omega)
                have hsh1Lt : sh.toNat + 1 < rlen.toNat := by
                  have := vkPoly_ult_true hcShLt; omega
                dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                have ⟨hO, hm'⟩ := vkPoly_stFlat sh (rWsSh[(sh + (1 : BitVec 64)).toNat]'(by omega))
                  (by omega) hmlSh
                refine ⟨_, vkPoly_load_arr_flat (sh + (1 : BitVec 64)) (by omega) hmlSh, hO, ?_⟩
                apply ihSh (sh + 1, ()) _ (ec_inc_dec hshLt (by omega))
                dsimp only
                have hValOk :
                    (rWsSh[(sh + (1 : BitVec 64)).toNat]'(by omega)).toNat < pts.length := by
                  have h0 := hRShOk (sh.toNat + 1) hsh1Lt
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some] at h0
                  have hEqE : rWsSh[(sh + (1 : BitVec 64)).toNat]'(by omega) =
                      rWsSh[sh.toNat + 1]'(by omega) := by congr 1
                  rw [hEqE]; exact h0
                refine ⟨by omega, by omega, _, by simp [hrLSh], hm', fun j hj => ?_⟩
                by_cases hEq : j = sh.toNat
                · subst hEq; rw [vkPoly_getD_set_self rWsSh (by omega)]; exact hValOk
                · rw [vkPoly_getD_set_ne rWsSh (Ne.symm hEq)]; exact hRShOk j hj
              intro _
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              have hRlSub : (rlen - (1 : BitVec 64)).toNat = rlen.toNat - 1 := by
                rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)]
                rfl
              have hNtInc : (nTris' + (1 : BitVec 64)).toNat = nTris'.toNat + 1 :=
                vkPoly_bv64_add1_toNat (x := nTris') (by omega)
              have ⟨hT', hA', hB1', hB2'⟩ := ec_tris_step htLK (by omega) (by omega) hIaLt hIbLt
                hIcLt (hAllBnd _ hIaLt) (hAllBnd _ hIbLt) (hAllBnd _ hIcLt) hA2Pos hTOkK hAccEqK
                hAccB1K hAccB2K
              apply hJsO _ mlSh
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              exact hJa2 _ mlSh ⟨by omega, by omega, fun h => absurd h (by decide),
                fun _ => by omega, rWsSh, _, hrLSh, by simp [htLK], hmlSh,
                fun j hj => hRShOk j (by omega), hT', hA', hB1', hB2'⟩
            · intro JexJ hJexJ
              apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              apply ec_jnz_e; · (intro _; exact hJexJ () mlK rfl)
              intro hcJLt
              apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              apply ec_jnz_e; · (intro _; exact hJexJ () mlK rfl)
              intro hcOkNe0
              have hjLt : j.toNat < rlen.toNat := vkPoly_ult_true hcJLt
              have hOkNe0 : ok ≠ 0#64 := vkPoly_ne_true hcOkNe0
              have hIdEq : rWsK[j.toNat]'(by omega) = rWsK.getD j.toNat 0#64 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                  Option.getD_some]
              have hIdLt : (rWsK[j.toNat]'(by omega)).toNat < pts.length := by
                rw [hIdEq]; exact hROkK _ hjLt
              apply wp_join_group (ts := [i64]) (P := fun _ ml' => mlK = ml')
              · rintro _Jok ⟨ok', ⟨⟩⟩ ml' rfl
                simp only [Blocks.get]
                dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                apply ihJ (ok', j + 1, ()) mlK
                  (by dsimp only; by_cases h0 : ok' = 0#64
                      · simp only [hOkNe0, h0, ↓reduceIte]; omega
                      · simp only [hOkNe0, h0, ↓reduceIte]
                        have := ec_inc_dec hjLt (by omega); omega)
                exact ⟨rfl, ec_inc_le hjLt (by omega)⟩
              · intro Jok hJok
                have hDoneJ : ∀ v : BitVec 64, Jok (v, ()) mlK := fun v => hJok _ mlK rfl
                apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                apply ec_jnz_e; · (intro _; exact hDoneJ ok)
                intro _; apply vkPoly_wp_let
                dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                apply ec_jnz_e; · (intro _; exact hDoneJ ok)
                intro _; apply vkPoly_wp_let
                dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                apply ec_jnz_e; · (intro _; exact hDoneJ ok)
                intro _
                apply ec_ld_ring (by omega) hmlK
                apply ec_ld_pt2_uv hPtsK hIdLt
                intro JsN ⟨hJsN, _⟩
                have hDoneJ' : ∀ v : BitVec 64, JsN.1 (v, ()) mlK := fun v => hJsN _ mlK (hDoneJ v)
                apply wp_join_group (ts := []) (P := fun _ ml' => mlK = ml')
                · rintro _Jnd1 ⟨⟩ ml' rfl; simp only [Blocks.get]
                  apply wp_join_group (ts := []) (P := fun _ ml' => mlK = ml')
                  · rintro _Jnd2 ⟨⟩ ml' rfl; simp only [Blocks.get]
                    apply wp_join_group (ts := []) (P := fun _ ml' => mlK = ml')
                    · rintro _Jnd3 ⟨⟩ ml' rfl; simp only [Blocks.get]
                      intro JsO2 ⟨hJsO2, _⟩
                      have hDoneJ'' : ∀ v : BitVec 64, JsO2.1 (v, ()) mlK :=
                        fun v => hJsO2 _ mlK (hDoneJ' v)
                      apply wp_call_of_spec; apply hOri
                      dsimp only [brepVkOrient2dSpec, vals, Arg.val]
                      apply vkPoly_wp_let
                      dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                      apply ec_jnz_e; · (intro _; exact hDoneJ'' ok)
                      intro _; apply wp_call_of_spec; apply hOri
                      dsimp only [brepVkOrient2dSpec, vals, Arg.val]
                      apply vkPoly_wp_let
                      dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                      apply ec_jnz_e; · (intro _; exact hDoneJ'' ok)
                      intro _; apply wp_call_of_spec; apply hOri
                      dsimp only [brepVkOrient2dSpec, vals, Arg.val]
                      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                      exact ⟨fun _ => hDoneJ'' 0#64, fun _ => hDoneJ'' ok⟩
                    · intro Jnd3 hJnd3
                      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                      exact ⟨fun _ => ⟨fun _ => hDoneJ' ok, fun _ => hJnd3 () mlK rfl⟩,
                        fun _ => hJnd3 () mlK rfl⟩
                  · intro Jnd2 hJnd2
                    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                    exact ⟨fun _ => ⟨fun _ => hDoneJ' ok, fun _ => hJnd2 () mlK rfl⟩,
                      fun _ => hJnd2 () mlK rfl⟩
                · intro Jnd1 hJnd1; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                  exact ⟨fun _ => ⟨fun _ => hDoneJ' ok, fun _ => hJnd1 () mlK rfl⟩,
                    fun _ => hJnd1 () mlK rfl⟩
        · intro Jkn hJkn; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          exact ⟨fun _ => hJkn _ mlK ⟨rfl, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega⟩,
            fun hcNe => by
              have hInc := vkPoly_bv64_add1_toNat (x := k) (by omega)
              have hne : (k + 1).toNat ≠ rlen.toNat := fun h =>
                vkPoly_eq_false hcNe (BitVec.eq_of_toNat_eq h)
              exact hJkn _ mlK ⟨rfl, by omega⟩⟩
      · intro Jkp hJkp; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        constructor
        · intro hcGt0
          have hPos : 0 < k.toNat := by
            have := vkPoly_ugt_true hcGt0
            rw [show (0 : BitVec 64).toNat = 0 from rfl] at this; exact this
          have hSub : (k - (1 : BitVec 64)).toNat = k.toNat - 1 := by
            rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)]; rfl
          exact hJkp _ mlK ⟨rfl, by omega⟩
        · intro _
          have hSub : (rlen - (1 : BitVec 64)).toNat = rlen.toNat - 1 := by
            rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)]; rfl
          exact hJkp _ mlK ⟨rfl, by omega⟩
  intro hcLe3; dsimp only [Arg.val] at hcLe3
  have hrlenEq3 : rlen.toNat = 3 := by
    have := vkPoly_ugt_false hcLe3; rw [show (3 : BitVec 64).toNat = 3 from rfl] at this; omega
  have hR0Lt : (rWsO[0]'(by omega)).toNat < pts.length := by
    have := hROk 0 (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  have hR1Lt : (rWsO[1]'(by omega)).toNat < pts.length := by
    have := hROk 1 (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  have hR2Lt : (rWsO[2]'(by omega)).toNat < pts.length := by
    have := hROk 2 (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  have hPtsO := ec_pt2_frame (A := array64 rPtr rWsO ⋆ array64 tPtr tWsO) (by fperm hmlO) hPts1
  apply ec_sext32_0; dsimp only; apply ec_ld_ring (by simp; omega) hmlO
  apply ec_sext32_1; dsimp only; apply ec_ld_ring (by simp; omega) hmlO
  apply ec_sext32_2; dsimp only; apply ec_ld_ring (by simp; omega) hmlO
  apply ec_ld_pt2_uv hPtsO hR0Lt; apply ec_ld_pt2_uv hPtsO hR1Lt; apply ec_ld_pt2_uv hPtsO hR2Lt
  apply wp_call_of_spec; apply hOri; dsimp only [brepVkOrient2dSpec, vals, Arg.val]
  have ⟨hLastExact, _, _⟩ := ec_orient2d_bv64 (hAllBnd _ hR0Lt) (hAllBnd _ hR1Lt) (hAllBnd _ hR2Lt)
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail3 rWsO tWsO mlO hrLO htLO hmlO)
  intro hcLastPos
  have hLastPos : 0 < vkPolyOrient2d (pts[(rWsO[0]'(by omega)).toNat]'hR0Lt)
      (pts[(rWsO[1]'(by omega)).toNat]'hR1Lt) (pts[(rWsO[2]'(by omega)).toNat]'hR2Lt) := by
    have h := vkPoly_sle_false hcLastPos; change (0 : Int) < _ at h; rw [← hLastExact]; exact h
  apply ec_st_tri3 (by omega) hmlO hOutT1; intro mT3 hmT3s
  apply ec_add_vi; dsimp only; apply ec_add_vv; dsimp only
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail3 rWsO _ _ hrLO (by simp [htLO]) hmT3s)
  intro hcAreaEq
  let lastBv : BitVec 64 := BitVec.ofInt 64 (vkPolyOrient2d
    ⟨(BitVec.ofInt 64 (pts[(rWsO[0]'(by omega)).toNat]'hR0Lt).u).toInt,
     (BitVec.ofInt 64 (pts[(rWsO[0]'(by omega)).toNat]'hR0Lt).v).toInt⟩
    ⟨(BitVec.ofInt 64 (pts[(rWsO[1]'(by omega)).toNat]'hR1Lt).u).toInt,
     (BitVec.ofInt 64 (pts[(rWsO[1]'(by omega)).toNat]'hR1Lt).v).toInt⟩
    ⟨(BitVec.ofInt 64 (pts[(rWsO[2]'(by omega)).toNat]'hR2Lt).u).toInt,
     (BitVec.ofInt 64 (pts[(rWsO[2]'(by omega)).toNat]'hR2Lt).v).toInt⟩)
  have ⟨hSt7, hSt8, hSt9, hmFinal⟩ := ec_store_hdr (ntBv := nTris + 1)
    (a2Bv := accA2 + lastBv) (hBack1 rWsO _ _ hmT3s)
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  have hNtFinal : (nTris + (1 : BitVec 64)).toNat = pts.length + 2 * (loops.length - 1) - 2 := by
    rw [vkPoly_bv64_add1_toNat (x := nTris) (by omega)]; omega
  have ⟨hTFinal, hAccFinal, _, _⟩ := ec_tris_step htLO (by omega) (by omega) hR0Lt hR1Lt hR2Lt
    (hAllBnd _ hR0Lt) (hAllBnd _ hR1Lt) (hAllBnd _ hR2Lt) hLastPos hTOk hAccEq hAccB1 hAccB2
  have hAccExp : (accA2 + lastBv).toInt = vkPolyLoopsTotalArea2 pts loops := by
    have := congrArg BitVec.toInt (vkPoly_ne_false hcAreaEq)
    rw [vkPoly_bv64_ofInt_toInt hExpI, hExpEq] at this; exact this
  refine ⟨hSt7, hSt8, hSt9, hQ 1#64 _ _ _ (Or.inl rfl)
    (ec_pack_out hRC56 hHC56 hTC56 (by omega) (vkPoly_bv64_toInt_inRange _)
      (by decide) hrLO hhoL1 hhrL1 (by simp [htLO]) hmFinal) (fun _ => ⟨hInWf, ?_⟩)⟩
  refine ⟨by simp only [List.length_map, List.length_range]; exact hNtFinal, ?_, hAccFinal, hAccExp⟩
  intro t ht; rw [List.mem_map] at ht; obtain ⟨k, hk, rfl⟩ := ht
  rw [List.mem_range] at hk; exact hTFinal k hk

#assert_std3 brep_vk_bridge_and_earclip_face_wp

end LeanQbe.T.Examples.BRep.Proofs
